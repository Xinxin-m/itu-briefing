const editorWorker = new Worker('./editor-worker.js');
const requests = new Map();
let requestId = 0;
editorWorker.onmessage = ({data}) => {
  const pending = requests.get(data.id);
  if (!pending) return;
  requests.delete(data.id);
  if (data.error) pending.reject(new Error(data.error));
  else pending.resolve(data.result);
};
function editorRequest(path, body) {
  const id = ++requestId;
  return new Promise((resolve,reject) => {
    requests.set(id,{resolve,reject});
    editorWorker.postMessage({id,path,body});
  });
}
