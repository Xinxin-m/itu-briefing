importScripts('./runtime/pyodide.js');
const root = '/briefing';
const filename = 'Ellie - Satellite Spectrum Briefing.html';
const ready = (async () => {
  const py = await loadPyodide({indexURL:new URL('./runtime/',location.href).href});
  const source = await fetch('./editor.py').then(r=>r.text());
  py.runPython(source);
  py.FS.mkdir(root);
  py.FS.mount(py.FS.filesystems.IDBFS,{},root);
  return py;
})();
const sync = (fs,populate) => new Promise((resolve,reject)=>fs.syncfs(populate,e=>e?reject(e):resolve()));
async function respond({id,path,body}) {
  try {
    const py = await ready;
    const result = await navigator.locks.request('itu-briefing-editor',async () => {
      const fs = py.FS;
      await sync(fs,true);
      if (!fs.analyzePath(root+'/'+filename).exists) {
        const versions = await fetch('./revisions.json').then(r=>r.json());
        const history = root+'/.collab/'+filename;
        fs.mkdirTree(history);
        fs.writeFile(history+'/versions.json',JSON.stringify(versions));
        fs.writeFile(root+'/'+filename,versions.at(-1).text);
        await sync(fs,false);
      }
      py.globals.set('route',path);
      py.globals.set('payload',JSON.stringify(body||{}));
      const value = JSON.parse(py.runPython('json.dumps(dispatch(route,json.loads(payload)))'));
      if (path!='/state'||!value.same) await sync(fs,false);
      return value;
    });
    postMessage({id,result});
  } catch(e) {
    console.error(e);
    postMessage({id,error:String(e)});
  }
}
self.onmessage=e=>respond(e.data);
