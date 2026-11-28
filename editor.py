import base64,bisect,copy,difflib,hashlib,json,os,re,shutil,sys,time
from pathlib import Path
from contextlib import nullcontext
from tempfile import NamedTemporaryFile
COALESCE_SEC = 30 * 60  # consecutive saves by the same human within 30 min merge into one version
JOURNAL_TAIL = 8 << 20  # bytes of edits.jsonl searched for the text an agent started from
COMMENT_LIMIT = 4000  # UTF-16 units, matching the browser's textarea maxlength
NOTE_LIMIT = 32000
CLAUDE_STATUS = re.compile(r"^\s*(done|working on it)\b", re.I)
SLIDE_ATTR = re.compile(r'''\sdata-(?:slide|s)=(?:"([\w-]+)"|'([\w-]+)')''')
TRAILING_STYLE = re.compile(r'(?<=>)(\s*<style\b[^>]*>.*?</style>)\s*$', re.S | re.I)
PAGE_NUMBER = re.compile(r'(<span class="pg">)\d+(</span>)')
IMAGE = re.compile(r"data:(image/[\w.+-]+);base64,[A-Za-z0-9+/=]+")
IMAGE_URL = re.compile(r"/collab-img/([0-9a-f]{16})")
DISK_CHANGED = "The file changed on disk just now. Try again."
# notes of versions that rewrite the document: aligned by slide ID and never merged with later saves
SLIDE_CHANGE = ("moved slide ", "deleted slide ", "restored slide ", "undid v", "redid v")
UNDO_NOTE = re.compile(r"(undid|redid) v(\d+)\b")

# ---------- storage ----------
def sdir(f):
    d = f.parent / ".collab" / f.name
    d.mkdir(parents=True, exist_ok=True)
    return d

def lock(f):
    return nullcontext()

_loaded = {}  # path -> (sha1 of its bytes, parsed JSON); versions.json is parsed again only when it changes

def load(f, name, default):
    p = sdir(f) / name
    if not p.exists():
        return default
    raw = p.read_bytes()
    digest = hashlib.sha1(raw).digest()
    if _loaded.get(p, (None,))[0] != digest:
        _loaded[p] = (digest, json.loads(raw))
    return copy.deepcopy(_loaded[p][1])

def store(f, name, obj):
    p = sdir(f) / name
    tmp = p.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, ensure_ascii=False, indent=1))
    os.replace(tmp, p)

def now():
    return time.time()

def add_version(f, text, author, note="", coalesce=False, ts=None):
    vs = load(f, "versions.json", [])
    if vs and vs[-1]["text"] == text:
        return vs
    # Keep every changed snapshot even when the review UI combines rapid saves.
    # Seed existing versions once so the pre-edit text survives the first coalesce.
    journal = sdir(f) / "edits.jsonl"
    initial = not journal.exists() or journal.stat().st_size == 0
    entries = [{"ts": v["ts"], "author": v["author"], "note": v.get("note", ""), "text": v["text"]} for v in vs] if initial else []
    t = ts or now()
    entries.append({"ts": t, "author": author, "note": note, "text": text})
    with journal.open("a") as out:
        for entry in entries:
            out.write(json.dumps(entry, ensure_ascii=False) + "\n")
    if (coalesce and len(vs) > 1 and vs[-1]["author"] == author
            and not vs[-1].get("note", "").startswith(SLIDE_CHANGE)
            and now() - vs[-1].get("start", vs[-1]["ts"]) < COALESCE_SEC):
        vs[-1].update(text=text, ts=t)
    else:
        vs.append({"v": len(vs), "ts": t, "start": t, "author": author, "note": note, "text": text})
    store(f, "versions.json", vs)
    return vs

def sync_disk(f):
    """Record unrecorded disk edits. Call under lock. A file written from an older text is merged
    with the saves made since, so it never replaces them; afterwards the disk holds vs[-1]."""
    while True:
        vs = load(f, "versions.json", [])
        disk = f.read_text()
        if not vs:
            return add_version(f, disk, "Base", "initial")
        latest = vs[-1]["text"]
        if latest == disk:
            return vs
        old, k = edited_from(f, vs, disk)
        if old == latest:
            return add_version(f, disk, "External", "changed on disk without commit")
        merged, conflicts = merge3(old, latest, disk)
        if write_atomic(f, merged, disk):
            break
    note = f"edited from v{k}, an older text; merged with newer saves"
    if conflicts:
        kept = keep_refused(f, disk, "External")
        note += f"; {len(conflicts)} block(s) changed words saved since, the newer text stays (written file: refused/{kept.name})"
        print(json.dumps({"event": "refused", "file": str(kept), "blocks": len(conflicts)}), file=sys.stderr, flush=True)
    return add_version(f, merged, "External", note)

def commit(f, author, note, base=None):
    """Record the file on disk as author's version. Call under lock. Returns (error, versions)."""
    vs = load(f, "versions.json", [])
    disk = f.read_text()
    if not vs or vs[-1]["text"] == disk:
        return "", add_version(f, disk, author, note)
    n, latest = len(vs) - 1, vs[-1]["text"]
    old, k = edited_from(f, vs, disk, base)
    if old == latest:
        return "", add_version(f, disk, author, note)
    merged, conflicts = merge3(old, latest, disk) if base is not None else (None, None)
    if merged is not None and not conflicts:
        if not write_atomic(f, merged, disk):
            return f"refused: {f.name} changed again during the commit. Run commit again.", vs
        return "", add_version(f, merged, author, (note + "; " if note else "") + f"edited from v{k}, merged with newer saves")
    kept = keep_refused(f, disk, author)
    write_atomic(f, latest, disk)
    if conflicts:
        where = "; ".join(re.sub(r"<[^>]+>|\s+", " ", b).strip()[:80] for b in conflicts)
        return (f"refused: {len(conflicts)} block(s) you edited were also changed in v{k + 1}..v{n}: {where}\n"
                f"{f.name} is back to v{n} and your file is kept at {kept}. Redo those edits on the current file."), vs
    return (f"refused: {f.name} was edited from v{k}, but v{k + 1}..v{n} were saved since. {f.name} is back to v{n} "
            f"and your file is kept at {kept}.\nTo merge: cp '{kept}' '{f}' && collab.py commit '{f}' --author {author} --base {k}"), vs

def keep_refused(f, text, author):
    d = sdir(f) / "refused"
    d.mkdir(exist_ok=True)
    p = d / f"{time.strftime('%Y%m%d-%H%M%S')}-{re.sub(r'[^\w-]+', '_', author)}{f.suffix}"
    p.write_text(text)
    return p

def snapshots(f, vs):
    """(text, version) for every text the file has held recently, oldest first. Her saves within
    COALESCE_SEC overwrite one version, so the journal holds the in-between texts."""
    out = {v["text"]: (v["ts"], k) for k, v in enumerate(vs)}
    journal = sdir(f) / "edits.jsonl"
    if journal.exists():
        with journal.open("rb") as h:
            size = h.seek(0, 2)
            h.seek(max(0, size - JOURNAL_TAIL))
            lines = h.read().split(b"\n")[1 if size > JOURNAL_TAIL else 0:]
        starts = [v.get("start", v["ts"]) for v in vs]
        for line in lines:
            if line.strip():
                e = json.loads(line)
                out.setdefault(e["text"], (e["ts"], max(bisect.bisect_right(starts, e["ts"]) - 1, 0)))
    return [(text, k) for text, (ts, k) in sorted(out.items(), key=lambda x: x[1][0])]

def edited_from(f, vs, disk, base=None):
    """(text, version) the disk text was most likely made from: among the snapshots (of version base,
    if given) with the fewest changed blocks, the one with the fewest changed words. Ties go to the
    older one, which merges safely."""
    cands = [(t, k) for t, k in snapshots(f, vs) if base is None or k == base] or [(vs[base]["text"], base)]
    blocks = set(paras(disk))
    changed = [len(set(paras(t)) ^ blocks) for t, _ in cands]
    return min((c for c, n in zip(cands, changed) if n == min(changed)), key=lambda c: distance(c[0], disk))

def distance(a, b):
    """Words changed between texts a and b."""
    pa, pb = paras(a), paras(b)
    p, s = trimmed(pa, pb)
    d = 0
    for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, pa[p:len(pa) - s], pb[p:len(pb) - s], autojunk=False).get_opcodes():
        if op == "replace" and i2 - i1 == j2 - j1:
            for x, y in zip(pa[p + i1:p + i2], pb[p + j1:p + j2]):
                d += sum(max(c2 - c1, e2 - e1) for o, c1, c2, e1, e2 in opcodes(toks(x), toks(y)) if o != "equal")
        elif op != "equal":
            d += sum(len(toks(x)) for x in pa[p + i1:p + i2] + pb[p + j1:p + j2])
    return d

def touching(base, a, b):
    """True when the word edits base->a and base->b overlap or are adjacent."""
    bt = toks(base)
    ra, rb = ([(i1, i2) for op, i1, i2, _, _ in opcodes(bt, toks(x)) if op != "equal"] for x in (a, b))
    return any(x1 <= y2 and y1 <= x2 for x1, x2 in ra for y1, y2 in rb)

def merge3(base, ours, theirs):
    """Apply the block changes base->theirs (the written file) to ours (saved since). Where ours
    changed the same words or block, ours stays. Returns (text, blocks of theirs not applied)."""
    b, o, t = paras(base), paras(ours), paras(theirs)
    in_o = {i: k for i, k in align(b, o) if i is not None}
    rows = align(b, t)
    kept = {b[i] for i, j in rows if j is None and in_o[i] is not None and o[in_o[i]] != b[i]}
    out = [[x] for x in o]  # out[k]: what replaces her block k, followed by blocks inserted after it
    head, conflicts = [], [b[i] for i, j in rows if j is None and b[i] in kept]
    anchor = head
    for i, j in rows:
        if i is None:
            if t[j] not in kept and (t[j] not in o or t[j] in b):
                anchor.append(t[j])
            continue
        k = in_o[i]
        if k is not None:
            anchor = out[k]
        if j is not None and t[j] == b[i] or k is None and j is None:
            continue
        if k is None:
            conflicts.append(t[j])
        elif j is None:
            if o[k] == b[i]:
                out[k][0] = None
        elif o[k] == b[i]:
            out[k][0] = t[j]
        elif o[k] != t[j]:
            m = None if touching(b[i], o[k], t[j]) else unpatch(t[j], b[i], o[k])
            if m is None:
                conflicts.append(t[j])
            else:
                out[k][0] = m
    return join([x for x in head + sum(out, []) if x is not None]), conflicts

# ---------- text model ----------
def paras(t):
    return [p.strip("\n") for p in re.split(r"\n\s*\n", t.strip("\n")) if p.strip()]

def join(ps):
    return "\n\n".join(p.rstrip() for p in ps if p.strip()) + "\n"

def toks(s):
    return re.findall(r"\s+|\S+", s)

def slide_id(block):
    tag = re.match(r"^\s*<(?:div|section)\b[^>]*>", block or "", re.I)
    match = SLIDE_ATTR.search(tag[0]) if tag else None
    return (match[1] or match[2]) if match else None

def slide_groups(blocks):
    """Return stable slide IDs and their contiguous block indices, in document order."""
    groups = {}
    for i, block in enumerate(blocks):
        key = slide_id(block)
        if key is None:
            continue
        indices = groups.setdefault(key, [])
        if indices and i != indices[-1] + 1:
            return {}
        indices.append(i)
    return groups

def trimmed(a, b):
    """Lengths of the common prefix and suffix; SequenceMatcher is quadratic on long HTML
    blocks, so only the differing middle goes through it."""
    p = len(os.path.commonprefix([a, b]))
    s = len(os.path.commonprefix([a[p:][::-1], b[p:][::-1]]))
    return p, s

def opcodes(a, b):
    p, s = trimmed(a, b)
    ops = [("equal", 0, p, 0, p)] if p else []
    sm = difflib.SequenceMatcher(None, a[p:len(a) - s], b[p:len(b) - s], autojunk=False)
    ops += [(op, i1 + p, i2 + p, j1 + p, j2 + p) for op, i1, i2, j1, j2 in sm.get_opcodes()]
    if s:
        ops.append(("equal", len(a) - s, len(a), len(b) - s, len(b)))
    return ops

def similarity(a, b, floor):
    """Approximate difflib ratio of a and b (frequent tokens ignored), or 0 when its upper bounds cannot beat floor."""
    p, s = trimmed(a, b)
    same, rest = 2 * (p + s), len(a) + len(b) - 2 * (p + s)
    sm = difflib.SequenceMatcher(None, a[p:len(a) - s], b[p:len(b) - s], autojunk=True)
    for bound in (sm.real_quick_ratio, sm.quick_ratio, sm.ratio):
        r = (same + bound() * rest) / (same + rest)
        if r <= floor:
            return 0.0
    return r

def align(old, new):
    """Rows (oi, ni) with None for missing side."""
    rows = []
    sm = difflib.SequenceMatcher(None, old, new, autojunk=False)
    for op, i1, i2, j1, j2 in sm.get_opcodes():
        if op == "equal":
            rows += [(i1 + k, j1 + k) for k in range(i2 - i1)]
        elif op == "delete":
            rows += [(i, None) for i in range(i1, i2)]
        elif op == "insert":
            rows += [(None, j) for j in range(j1, j2)]
        else:
            oi = i1
            old_toks = {k: toks(old[k]) for k in range(i1, i2)}
            for j in range(j1, j2):
                best, bi, new_toks = 0.3, None, toks(new[j])
                for k in range(oi, i2):
                    r = similarity(old_toks[k], new_toks, best)
                    if r > best:
                        best, bi = r, k
                if bi is None:
                    rows.append((None, j))
                else:
                    rows += [(i, None) for i in range(oi, bi)]
                    rows.append((bi, j))
                    oi = bi + 1
            rows += [(i, None) for i in range(oi, i2)]
    return rows

def align_document(old, new):
    """Match moved slides by ID and keep the current slide order in the editor."""
    before, after = slide_groups(old), slide_groups(new)
    if not before or list(before) == list(after) or (not after and any(slide_id(p) for p in new)):
        return align(old, new)

    def align_indices(old_indices, new_indices):
        return [(old_indices[i] if i is not None else None, new_indices[j] if j is not None else None)
                for i, j in align([old[i] for i in old_indices], [new[j] for j in new_indices])]

    old_other = [i for i, p in enumerate(old) if slide_id(p) is None]
    new_other = [i for i, p in enumerate(new) if slide_id(p) is None]
    layout = align_indices(old_other, new_other)
    pairs = [(i, j) for i, j in layout if j is None]
    current = {j: i for i, j in layout if j is not None}
    for key in after.keys() | before.keys():
        for i, j in align_indices(before.get(key, []), after.get(key, [])):
            if j is None:
                pairs.append((i, None))
            else:
                current[j] = i
    # Put removed blocks before the next surviving block of the same slide if possible.
    positions = {i: j for j, i in current.items() if i is not None}
    removed = {}
    for i, _ in sorted(pairs):
        key = slide_id(old[i])
        target = next((positions[k] for k in before.get(key, []) if k > i and k in positions), len(new))
        removed.setdefault(target, []).append((i, None))
    rows = []
    for j in range(len(new)):
        rows.extend(removed.get(j, []))
        rows.append((current[j], j))
    rows.extend(removed.get(len(new), []))
    return rows

_built = []  # ((author, text), step) per version of the last build; its unchanged prefix is reused
_located = {}  # results of slow block matching against the latest version, which is _located["at"]

def build(vs):
    """Per version: paragraphs, token blame, parent map (new idx -> old idx)."""
    global _built
    keep = 0
    while keep < min(len(vs), len(_built)) and _built[keep][0] == (vs[keep]["author"], vs[keep]["text"]):
        keep += 1
    out = [step for _, step in _built[:keep]]
    for k, v in enumerate(vs[keep:], keep):
        ps = paras(v["text"])
        if k == 0:
            out.append({"ps": ps, "blame": [[None] * len(toks(p)) for p in ps], "parent": {}, "rows": []})
            continue
        prev = out[-1]
        blame, parent = [None] * len(ps), {}
        align_version = align_document if v.get("note", "").startswith(SLIDE_CHANGE) else align
        rows = align_version(prev["ps"], ps)
        for oi, ni in rows:
            if ni is None:
                continue
            nt = toks(ps[ni])
            if oi is None:
                blame[ni] = [v["author"]] * len(nt)
                continue
            parent[ni] = oi
            ob = prev["blame"][oi]
            if prev["ps"][oi] == ps[ni]:
                blame[ni] = ob
                continue
            b = [v["author"]] * len(nt)
            for op, i1, i2, j1, j2 in opcodes(toks(prev["ps"][oi]), nt):
                if op == "equal":
                    b[j1:j2] = ob[i1:i2]
            blame[ni] = b
        out.append({"ps": ps, "blame": blame, "parent": parent, "rows": rows})
    _built = [((v["author"], v["text"]), step) for v, step in zip(vs, out)]
    return out

def segs_push(segs, t, op, a):
    if segs and segs[-1]["op"] == op and segs[-1]["a"] == a:
        segs[-1]["t"] += t
    else:
        segs.append({"t": t, "op": op, "a": a})

def state(f, base=None, me="Xinmeng"):
    with lock(f):
        vs = sync_disk(f)
        cs = load_comments(f, me)
        review = load(f, "review.json", None)
        if review is None:
            # Start reviewing after her last own version; later versions by others are pending.
            review = {"from": max([k for k, v in enumerate(vs) if v["author"] == me] or [0]), "decisions": {}}
            store(f, "review.json", review)
        proposals = [p for p in load(f, "proposed.json", []) if p["status"] == "pending"]
        revision = rev(f)
    n = len(vs) - 1
    base = n - 1 if base is None or not (0 <= base < n) else base
    if n == 0:
        base = 0
    B = build(vs)
    cur, old = B[n], B[base]
    authors_since = {v["author"] for v in vs[base + 1:]}
    del_author = next(iter(authors_since)) if len(authors_since) == 1 else None
    # history per current paragraph
    def hist(ni):
        h, k, i = [], n, ni
        while k >= 0 and i is not None:
            t = B[k]["ps"][i]
            if not h or h[-1]["text"] != t:
                h.append({"v": k, "author": vs[k]["author"], "ts": vs[k]["ts"], "text": t})
            elif h:
                h[-1].update(v=k, author=vs[k]["author"], ts=vs[k]["ts"])  # earliest version with this text
            i = B[k]["parent"].get(i) if k > 0 else None
            k -= 1
        return h
    rows = []
    groups = slide_groups(cur["ps"])
    align_version = align_document if any(v.get("note", "").startswith(SLIDE_CHANGE) for v in vs[base + 1:]) else align
    for oi, ni in align_version(old["ps"], cur["ps"]):
        segs = []
        if ni is None:
            segs_push(segs, old["ps"][oi], "del", del_author)
            rows.append({"i": None, "cur": None, "old": old["ps"][oi], "segs": segs, "hist": [],
                         "slide": slide_id(old["ps"][oi])})
            continue
        nt, nb = toks(cur["ps"][ni]), cur["blame"][ni]
        if oi is None:
            for t, a in zip(nt, nb):
                segs_push(segs, t, "ins", a)
        else:
            ot = toks(old["ps"][oi])
            for op, i1, i2, j1, j2 in opcodes(ot, nt):
                if op in ("delete", "replace"):
                    segs_push(segs, "".join(ot[i1:i2]), "del", del_author)
                if op in ("insert", "replace"):
                    for t, a in zip(nt[j1:j2], nb[j1:j2]):
                        segs_push(segs, t, "ins", a)
                if op == "equal":
                    segs_push(segs, "".join(nt[j1:j2]), "eq", None)
        rows.append({"i": ni, "cur": cur["ps"][ni], "old": None if oi is None else old["ps"][oi],
                     "segs": segs, "hist": hist(ni), "slide": slide_id(cur["ps"][ni])})
    # attach comments to current paragraphs, or to the block of a proposed slide
    for c in cs:
        c["row"] = None
        if c.get("proposal"):
            blocks = next((p["blocks"] for p in proposals if p["id"] == c["proposal"]), [])
            c["row"] = next((i for i, b in enumerate(blocks) if b == c.get("para") or (c.get("quote") and c["quote"] in b)), 0)
            continue
        para = c.get("para", "")
        key = slide_id(para)
        candidates = groups.get(key, []) if key else range(len(cur["ps"]))
        exact = next((i for i in candidates if cur["ps"][i] == para), None)
        if exact is not None:
            c["row"] = exact
            continue
        c["row"] = remembered((n, vs[-1]["ts"]), ("comment", para, c.get("quote")), lambda: closest(cur["ps"], candidates, para, c.get("quote")))
    meta = [{k: v[k] for k in ("v", "ts", "author", "note")} for v in vs]
    done, undone = undo_stack(vs)
    changes = pending_changes(vs, B, review, me)
    first = {}
    for c in changes:
        first.setdefault(c["slide"], c["v"])
    before = {key: [B[v - 1]["ps"][i] for i in slide_groups(B[v - 1]["ps"]).get(key, [])] for key, v in first.items() if key}
    return {"versions": meta, "latest": n, "base": base, "rows": rows, "comments": cs,
            "rev": revision, "kind": "html" if f.suffix.lower() in (".html", ".htm") else "md", "name": f.name,
            "slides": list(groups), "slide_deck": bool(groups or any(slide_groups(b["ps"]) for b in B)),
            "comment_limit": COMMENT_LIMIT, "note_limit": NOTE_LIMIT, "changes": changes, "slides_before": before,
            "pending_blocks": sorted({remembered((n, vs[-1]["ts"]), c["new"], lambda: locate(cur["ps"], c["new"])) for c in changes if c["new"] is not None} - {None}),
            "proposals": proposals, "undo": meta[done[-1]] if done else None, "redo": meta[undone[-1]] if undone else None}

def rev(f):
    d = sdir(f)
    return "-".join(str(int((d / x).stat().st_mtime_ns)) if (d / x).exists() else "0"
                    for x in ("versions.json", "comments.json", "proposed.json", "review.json")) + "-" + str(f.stat().st_mtime_ns)

# ---------- mutations ----------
def norm_ps(s):
    return [p.rstrip() for p in paras(s or "")]

def find_run(ps, i, old_ps):
    """Index where old_ps sits in ps as a consecutive run (prefer i), else None."""
    k = len(old_ps)
    cand = ([i] if isinstance(i, int) else []) + list(range(len(ps)))
    for j in cand:
        if 0 <= j and ps[j:j + k] == old_ps:
            return j
    return None

def edit_para(f, i, old, new, author, insert_after=None):
    """Replace the paragraph(s) the page was editing. The human's text always lands:
    trailing spaces and blank lines typed mid-edit are normalized, and if an agent changed
    the same paragraph meanwhile, her text replaces the closest match (the agent's text
    stays in the version history). Returns (ok, error, stored_text, note)."""
    new_ps = norm_ps(new)
    with lock(f):
        while True:
            note = ""
            vs = sync_disk(f)
            ps = [p.rstrip() for p in paras(vs[-1]["text"])]
            if insert_after is not None:
                ps[insert_after + 1:insert_after + 1] = new_ps
            else:
                old_ps = norm_ps(old)
                # An immediately saved empty draft removed its old run. Retyping
                # inserts at the same paragraph position instead of failing forever.
                j = find_run(ps, i, old_ps) if old_ps else min(max(i if isinstance(i, int) else len(ps), 0), len(ps))
                k = len(old_ps)
                if j is None and old_ps:
                    # someone else changed this paragraph: take the most similar one
                    best, j = 0.0, None
                    target = "\n\n".join(old_ps)
                    key = slide_id(old_ps[0])
                    candidates = slide_groups(ps).get(key, []) if key else range(len(ps))
                    if key and not candidates:
                        return False, "this slide was deleted in another tab", "", ""
                    for x in candidates:
                        r = difflib.SequenceMatcher(None, target, ps[x], autojunk=False).ratio()
                        if r > best:
                            best, j = r, x
                    if best >= 0.5:
                        k, note = 1, "merged over a newer change"
                    else:
                        j = candidates[-1] + 1 if key else min(max(i if isinstance(i, int) else len(ps), 0), len(ps))
                        k, note = 0, "added next to a changed paragraph"
                if j is None:
                    return False, "nothing to save", "", ""
                ps[j:j + k] = new_ps
            text = join(ps)
            if text == vs[-1]["text"]:
                return True, "", "\n\n".join(new_ps), note
            if write_atomic(f, text, vs[-1]["text"]):
                break
        add_version(f, text, author, "edited in page" + (f" ({note})" if note else ""), coalesce=not note)
    return True, "", "\n\n".join(new_ps), note

def deck_error(parts, groups):
    if not groups and any(slide_id(p) for p in parts):
        return "Slide blocks must be contiguous"
    if groups and sum(map(len, groups.values())) != list(groups.values())[-1][-1] - next(iter(groups.values()))[0] + 1:
        return "Keep shared styles and other document blocks outside the slides"
    return ""

def write_slides(f, parts, groups, slides, order, expect):
    """Write the deck with slides (key -> blocks) in order, page numbers renumbered, if the disk
    still holds expect. Call under lock. Returns the text, or None."""
    # Some older decks store shared CSS after the cover's closing tag.
    # Lift it out before moving or removing that slide.
    styles = []
    for blocks in slides.values():
        for i, block in enumerate(blocks):
            style = TRAILING_STYLE.search(block)
            if style:
                css = style[1].strip()
                if css not in parts and css not in styles:
                    styles.append(css)
                blocks[i] = block[:style.start()].rstrip()
    first = min((indices[0] for indices in groups.values()), default=len(parts))
    text = join(parts[:first] + styles + [PAGE_NUMBER.sub(lambda m: f"{m[1]}{n}{m[2]}", p)
                for n, k in enumerate(order, 1) for p in slides[k]]
                + [p for p in parts[first:] if slide_id(p) is None])
    return text if write_atomic(f, text, expect) else None

def write_atomic(f, text, expect=None):
    """Replace f with text in one step; with expect, only while f still holds expect."""
    with NamedTemporaryFile(mode="w", dir=sdir(f), encoding="utf-8", delete=False) as tmp:
        temp = Path(tmp.name)
        try:
            tmp.write(text)
            tmp.close()
            group = f.stat().st_gid
            if temp.stat().st_gid != group:
                os.chown(temp, -1, group)
            shutil.copystat(f, temp)
            os.utime(temp, None)
            if expect is not None and f.read_text() != expect:
                return False
            os.replace(temp, f)
            return True
        finally:
            temp.unlink(missing_ok=True)

def slide_op(f, data, author):
    """Move, delete or restore a whole slide against the current saved order."""
    op, key = data.get("op"), data.get("slide")
    if op not in ("move", "delete", "restore") or not isinstance(key, str):
        return False, "Unknown slide action"
    with lock(f):
        vs = sync_disk(f)
        parts = paras(vs[-1]["text"])
        groups = slide_groups(parts)
        order = list(groups)
        if data.get("expected") != order:
            return False, "Slide order changed. Review the current order and try again."
        error = deck_error(parts, groups)
        if error:
            return False, error
        slides = {k: [parts[i] for i in indices] for k, indices in groups.items()}
        if op == "restore":
            base = data.get("base")
            if key in groups or type(base) is not int or not 0 <= base < len(vs) - 1:
                return False, "That slide version is no longer available"
            previous = paras(vs[base]["text"])
            old_groups = slide_groups(previous)
            if key not in old_groups:
                return False, "That slide version is no longer available"
            later = list(old_groups)[list(old_groups).index(key) + 1:]
            index = next((order.index(k) for k in later if k in order), len(order))
            order.insert(index, key)
            slides[key] = [previous[i] for i in old_groups[key]]
        else:
            if key not in groups:
                return False, "That slide is no longer available"
            if op == "move":
                before = data.get("before")
                if before == key or (before is not None and before not in order):
                    return False, "Choose another slide position"
                order.remove(key)
                order.insert(len(order) if before is None else order.index(before), key)
            else:
                if data.get("blocks") != slides[key]:
                    return False, "This slide changed. Review its latest version before deleting it."
                order.remove(key)

        if order == list(groups):
            return True, ""
        text = write_slides(f, parts, groups, slides, order, vs[-1]["text"])
        if text is None:
            return False, DISK_CHANGED
        note = {"move": "moved", "delete": "deleted", "restore": "restored"}[op] + f" slide {key}"
        if op == "delete" and isinstance(data.get("title"), str):
            note = f"deleted slide {list(groups).index(key) + 1}: {data['title']}"
        add_version(f, text, author, note)
    return True, ""

# ---------- undo and redo, each saved as a new version ----------
def undo_stack(vs):
    """Changes that can be undone (latest last) and undone changes that can be redone (next last)."""
    done, undone = [], []
    for k in range(1, len(vs)):
        if vs[k]["text"] == vs[k - 1]["text"]:
            continue
        m = UNDO_NOTE.match(vs[k].get("note", ""))
        if m and m[1] == "undid" and done and done[-1] == int(m[2]):
            undone.append(done.pop())
        elif m and m[1] == "redid" and undone and undone[-1] == int(m[2]):
            done.append(undone.pop())
        else:
            done.append(k)
            undone.clear()
    return done, undone

def undo_op(f, data, me):
    """Undo version v (the latest change) or redo it (the latest undone change)."""
    op, k = data.get("op"), data.get("v")
    with lock(f):
        vs = sync_disk(f)
        done, undone = undo_stack(vs)
        stack = {"undo": done, "redo": undone}.get(op)
        if not stack or stack[-1] != k:
            return False, "The document changed. Look at the current version and try again.", ""
        text = vs[k - 1 if op == "undo" else k]["text"]
        note = vs[k].get("note") or f"edit by {vs[k]['author']}"
        if not write_atomic(f, text, vs[-1]["text"]):
            return False, DISK_CHANGED, ""
        add_version(f, text, me, f"{'undid' if op == 'undo' else 'redid'} v{k}: {note}")
    return True, "", note

# ---------- review of changes by others ----------
def pending_changes(vs, B, review, me):
    """Block-level changes in versions by others since her review point that she has not decided."""
    out = []
    for k in range(review["from"] + 1, len(vs)):
        if vs[k]["author"] == me:
            continue
        for oi, ni in B[k]["rows"]:
            old = B[k - 1]["ps"][oi] if oi is not None else None
            new = B[k]["ps"][ni] if ni is not None else None
            uid = f"{k}:{oi}:{ni}"
            if old != new and uid not in review["decisions"]:
                out.append({"id": uid, "v": k, "author": vs[k]["author"], "ts": vs[k]["ts"], "note": vs[k].get("note", ""),
                            "old": old, "new": new, "slide": slide_id(new or old)})
    return out

def unpatch(old, new, cur):
    """Undo the word edits that turned old into new inside cur, which may have changed since.
    None when a later edit overlaps one of them."""
    ot, nt, ct = toks(old), toks(new), toks(cur)
    at = {}
    for op, i1, i2, j1, j2 in opcodes(nt, ct):
        if op == "equal":
            at.update({i1 + x: j1 + x for x in range(i2 - i1)})
    edits = []
    for op, i1, i2, j1, j2 in opcodes(ot, nt):
        if op == "equal":
            continue
        if j2 > j1:
            span = [at.get(j) for j in range(j1, j2)]
            if None in span or span != list(range(span[0], span[0] + len(span))):
                return None
            a, b = span[0], span[-1] + 1
        elif at.get(j1 - 1) is not None:
            a = b = at[j1 - 1] + 1
        elif at.get(j1) is not None:
            a = b = at[j1]
        else:
            return None
        edits.append((a, b, ot[i1:i2]))
    for a, b, words in sorted(edits, reverse=True):
        ct[a:b] = words
    return "".join(ct)

def remembered(at, key, compute):
    """compute(), remembered until the latest version (at) changes."""
    global _located
    if _located.get("at") != at:
        _located = {"at": at}
    if key not in _located:
        _located[key] = compute()
    return _located[key]

def closest(ps, candidates, para, quote):
    """Index of the block holding quote, else of the block most like para (a commented block edited since)."""
    best, row = 0.0, None
    for k in candidates:
        if quote and quote in ps[k]:
            return k
        r = difflib.SequenceMatcher(None, para, ps[k], autojunk=False).quick_ratio()
        if r > best:
            best, row = r, k
    return row

def locate(ps, new):
    """Index of block new in ps, or of the block it most likely became since (same slide, similar words)."""
    if new in ps:
        return ps.index(new)
    key = slide_id(new)
    candidates = slide_groups(ps).get(key, []) if key else range(len(ps))
    best, j = max(((similarity(toks(new), toks(ps[x]), 0.5), x) for x in candidates), default=(0, None))
    return j if best else None

def revert_change(ps, before, old, new):
    """ps with one block change undone; before is the version the change was made on. None on conflict."""
    ps = list(ps)
    if new is None:
        if old in ps:
            return ps
        i = before.index(old)
        anchor = next((ps.index(b) + 1 for b in reversed(before[:i]) if b in ps), 0)
        return ps[:anchor] + [old] + ps[anchor:]
    j = locate(ps, new)
    if j is not None and ps[j] == new:
        return ps[:j] + ([] if old is None else [old]) + ps[j + 1:]
    merged = unpatch(old, new, ps[j]) if j is not None and old is not None else None
    return None if merged is None else ps[:j] + [merged] + ps[j + 1:]

def change_op(f, op, data, me):
    """Approve (ids) or reject (one id) changes by others. A rejection is saved as her version."""
    with lock(f):
        vs = sync_disk(f)
        review = load(f, "review.json", {"from": len(vs) - 1, "decisions": {}})
        B = build(vs)
        pending = {c["id"]: c for c in pending_changes(vs, B, review, me)}
        ids = data.get("ids") or [data.get("id")]
        if any(i not in pending for i in ids):
            return False, "That change is no longer pending. Reload to see the current list."
        if op == "reject":
            c = pending[ids[0]]
            ps = revert_change(paras(vs[-1]["text"]), B[c["v"] - 1]["ps"], c["old"], c["new"])
            if ps is None:
                return False, "This block was edited again since that change. Edit it directly in the Deck tab."
            text = join(ps)
            if not write_atomic(f, text, vs[-1]["text"]):
                return False, DISK_CHANGED
            add_version(f, text, me, f"rejected a change by {c['author']} from v{c['v']}" + (f" on slide {c['slide']}" if c["slide"] else ""))
        elif op != "approve":
            return False, "Unknown action"
        for i in ids:
            review["decisions"][i] = {"decision": "approved" if op == "approve" else "rejected", "by": me, "ts": now()}
        store(f, "review.json", review)
    return True, ""

# ---------- proposed slides (outside the deck until she approves) ----------
def with_key(block, key):
    head = re.match(r"^\s*<(?:div|section)\b[^>]*>", block, re.I)[0]
    if SLIDE_ATTR.search(head):
        new = re.sub(r"""(\sdata-(?:slide|s)=)(?:"[\w-]+"|'[\w-]+')""", lambda m: f'{m[1]}"{key}"', head, count=1)
    else:
        new = head[:-1] + f' data-s="{key}">'
    return new + block[len(head):]

def propose(f, html, page, mode, author, note):
    blocks = [b.rstrip() for b in paras(html)]
    if not blocks or not all(re.match(r"^\s*<(?:div|section)\b", b, re.I) for b in blocks):
        sys.exit("the proposed slide must be one or more <div> or <section> blocks separated by blank lines")
    with lock(f):
        vs = sync_disk(f)
        parts = paras(vs[-1]["text"])
        groups = slide_groups(parts)
        order = list(groups)
        if not order:
            sys.exit("this document has no slides (blocks with data-s or data-slide)")
        if not 1 <= page <= len(order) + (mode == "insert"):
            sys.exit(f"page must be 1 to {len(order) + (mode == 'insert')} for {mode}")
        anchor = order[page - 1] if mode == "replace" else (order[page - 2] if page > 1 else None)
        ps = load(f, "proposed.json", [])
        pid = f"P{1 + max([int(p['id'][1:]) for p in ps] or [0])}"
        ps.append({"id": pid, "page": page, "mode": mode, "anchor": anchor, "author": author, "ts": now(),
                   "note": note, "blocks": blocks, "status": "pending",
                   "replaces": [parts[i] for i in groups[anchor]] if mode == "replace" else None})
        store(f, "proposed.json", ps)
    return pid

def slide_edits(old, new):
    """Blocks of the slide that differ from old (page numbers aside), as 'block N: "snippet"'."""
    plain = lambda blocks: [PAGE_NUMBER.sub(r"\1\2", b) for b in blocks]
    snip = lambda b: " ".join(re.sub(r"<[^>]+>", " ", b).split())[:60]
    out = []
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, plain(old), plain(new), autojunk=False).get_opcodes():
        if tag != "equal":
            out += [f'block {j + 1}: "{snip(new[j])}"' for j in range(j1, j2)] or [f'removed: "{snip(old[i])}"' for i in range(i1, i2)]
    return out

def proposal_op(f, op, data, me):
    with lock(f):
        ps = load(f, "proposed.json", [])
        p = next((p for p in ps if p["id"] == data.get("id") and p["status"] == "pending"), None)
        if p is None:
            return False, "This proposed slide is no longer pending"
        if op == "edit":
            i, blocks = data.get("i"), p["blocks"]
            if type(i) is not int or not 0 <= i < len(blocks) or norm_ps(data.get("old")) != norm_ps(blocks[i]):
                return False, "This proposed slide changed in another tab. Reload and try again."
            p.setdefault("original", list(blocks))
            blocks[i:i + 1] = norm_ps(data.get("new"))
        elif op == "reject":
            p.update(status="rejected", decided_by=me, decided_ts=now())
        elif op == "approve":
            if not p["blocks"]:
                return False, "This proposed slide is empty"
            vs = sync_disk(f)
            parts = paras(vs[-1]["text"])
            groups = slide_groups(parts)
            error = deck_error(parts, groups)
            if error:
                return False, error
            order = list(groups)
            slides = {k: [parts[i] for i in indices] for k, indices in groups.items()}
            if p["mode"] == "replace":
                key = p["anchor"]
                if key not in groups:
                    return False, "The slide it would replace is no longer in the deck"
                edits = slide_edits(p["replaces"], slides[key]) if p.get("replaces") else []
                if edits and not data.get("force"):
                    return False, "This slide changed after the proposal was made: " + "; ".join(edits) + ". Approve anyway and drop those changes?", True
            else:
                used = {m[1] or m[2] for v in vs for m in SLIDE_ATTR.finditer(v["text"])}
                own = slide_id(p["blocks"][0])
                numbers = [int(k) for k in used if k.isdigit()]
                key = own if own and own not in used else (str(max(numbers) + 1) if numbers else p["id"].lower())
                at = order.index(p["anchor"]) + 1 if p["anchor"] in groups else (0 if p["anchor"] is None else min(p["page"] - 1, len(order)))
                earlier = {q.get("slide") for q in ps if q["status"] == "approved" and q["mode"] == "insert"
                           and q["anchor"] == p["anchor"] and int(q["id"][1:]) < int(p["id"][1:])}
                while at < len(order) and order[at] in earlier:
                    at += 1
                order.insert(at, key)
            slides[key] = [with_key(b, key) for b in p["blocks"]]
            text = write_slides(f, parts, groups, slides, order, vs[-1]["text"])
            if text is None:
                return False, DISK_CHANGED
            page = order.index(key) + 1
            add_version(f, text, me, f"approved proposed slide {p['id']} by {p['author']} as page {page}")
            p.update(status="approved", decided_by=me, decided_ts=now(), slide=key, approved_page=page)
            cs = load(f, "comments.json", [])
            for c in cs:
                if c.get("proposal") == p["id"]:
                    del c["proposal"]
                    if re.match(r"^\s*<(?:div|section)\b", c.get("para", ""), re.I):
                        c["para"] = with_key(c["para"], key)
            store(f, "comments.json", cs)
        else:
            return False, "Unknown action"
        store(f, "proposed.json", ps)
    return True, ""

def claude_status(reply):
    if re.match(r"^claude\b", reply["author"], re.I):
        match = CLAUDE_STATUS.match(reply["text"])
        return match[1].lower() if match else None


def load_comments(f, owner="Xinmeng"):
    """Close legacy threads with an explicit Done reply. Call under the document lock."""
    cs = load(f, "comments.json", [])
    changed = False
    for c in cs:
        if c["resolved"] or "resolution" in c or c["author"] != owner or c.get("kind") == "note":
            continue
        status = next((s for r in reversed(c["replies"]) if (s := claude_status(r))), None)
        if status == "done":
            c.update(resolved=True, resolution="claude")
            changed = True
    if changed:
        store(f, "comments.json", cs)
    return cs


def comment_op(f, op, data, author, owner="Xinmeng"):
    if op not in ("add", "edit", "delete", "resolve", "reply", "edit_reply", "delete_reply"):
        return None
    with lock(f):
        cs = load_comments(f, owner)
        writer = data.get("author", author)
        draft = data.get("draft")
        if op == "add":
            c = next((c for c in cs if draft and c.get("draft") == draft and c["author"] == writer), None)
        else:
            c = next((c for c in cs if c["id"] == data.get("id")), None)
            if c is None:
                return None
        note = (c.get("kind") if c else data.get("kind")) == "note"
        if op in ("add", "edit", "reply", "edit_reply"):
            limit, label = (NOTE_LIMIT, "note") if note else (COMMENT_LIMIT, "comment")
            text = data.get("text")
            if not isinstance(text, str) or not text.strip():
                raise ValueError(f"Enter a {label} before saving.")
            if len(text.encode("utf-16-le")) > 2 * limit:
                raise ValueError(f"A {label} can contain up to {limit:,} characters.")
        reply = None
        if op == "add":
            if c is None:
                nid = 1 + max([int(c["id"][1:]) for c in cs] or [0])
                c = {"id": f"C{nid}", "author": writer, "ts": now(),
                     "quote": data.get("quote", ""), "para": data.get("para", ""),
                     "text": text, "resolved": False, "replies": []}
                for field in ("proposal", "draft"):
                    if data.get(field):
                        c[field] = data[field]
                if note:
                    c["kind"] = "note"
                cs.append(c)
            elif c["text"] != text:
                c.update(text=text, edited=now())
        elif op == "edit":
            if c["text"] != text:
                c.update(text=text, edited=now())
        elif op == "delete":
            cs.remove(c)
        elif op == "resolve":
            c.update(resolved=bool(data.get("resolved", True)), resolution="manual")
        else:
            replies = c["replies"]
            if op == "reply":
                reply = next((r for r in replies if draft and r.get("draft") == draft and r["author"] == writer), None)
                reply_author = writer
            else:
                k = data.get("k")
                if not isinstance(k, int) or not 0 <= k < len(replies):
                    return None
                reply = replies[k]
                reply_author = reply["author"]
            if op == "delete_reply":
                replies.pop(k)
            else:
                status = claude_status({"author": reply_author, "text": text})
                if c["author"] == owner and not note and re.match(r"^claude\b", reply_author, re.I):
                    if status is None:
                        raise ValueError('Start Claude’s reply with "done" or "working on it".')
                    if status == "done" and (reply is None or claude_status(reply) != "done"):
                        c.update(resolved=True, resolution="claude")
                    elif status == "working on it" and c.get("resolution") == "claude":
                        c.update(resolved=False, resolution="claude")
                if reply is None:
                    reply = {"author": writer, "ts": now(), "text": text}
                    if draft:
                        reply["draft"] = draft
                    replies.append(reply)
                else:
                    reply["text"] = text
        store(f, "comments.json", cs)
    return {"id": c["id"], "last_saved": now()}


def dispatch(path, d):
    f = Path("/briefing/Ellie - Satellite Spectrum Briefing.html")
    me = "Editor"
    if path == "/state":
        if d.get("rev") == rev(f):
            return {"same":True,"last_saved":f.stat().st_mtime}
        return dict(state(f,d.get("base"),me),me=me,last_saved=f.stat().st_mtime)
    if path == "/edit":
        ok, err, stored, note = edit_para(f,d["i"],d["old"],d["new"],me,d.get("insert_after"))
        result = dict(ok=ok,error=err,stored=stored,note=note)
    elif path == "/slide":
        ok, err = slide_op(f,d,me)
        result = dict(ok=ok,error=err)
    elif path == "/undo":
        ok, err, note = undo_op(f,d,me)
        result = dict(ok=ok,error=err,note=note)
    elif path.startswith("/comment/"):
        r = comment_op(f,path.split("/")[-1],d,me,me)
        result = dict(ok=bool(r), **(r or {}))
    else:
        handler = proposal_op if path.startswith("/proposal/") else change_op
        ok, err, *ask = handler(f,path.split("/")[-1],d,me)
        result = dict(ok=ok,error=err,confirm=bool(ask))
    return dict(result,last_saved=f.stat().st_mtime)


def apply_publication(versions,count):
    f = Path("/briefing/Ellie - Satellite Spectrum Briefing.html")
    previous, current = versions[-1-count], versions[-1]
    saved = f.read_text()
    if saved == current["text"]:
        return
    merged = current["text"] if saved == previous["text"] else merge3(previous["text"],saved,current["text"])[0]
    if saved != merged:
        f.write_text(merged)
        add_version(f, merged, "Published briefing", current["note"])
