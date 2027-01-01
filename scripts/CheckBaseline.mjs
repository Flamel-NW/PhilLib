// Optional offline provenance check in a Git checkout with local release tags.
// No writes to the frozen files, the working sources or the Git index.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync,mkdirSync,mkdtempSync,readFileSync,writeFileSync} from 'node:fs';
import {basename,join,resolve} from 'node:path';
import {tag,commit,baselinePath,release04,deltaPath,surface,verifyFrozen,checkSurface,extendBaseline} from './Compatibility.mjs';

function rebuild({tag,commit}) {
  const resolved=execFileSync('git',['rev-parse','refs/tags/'+tag+'^{commit}'],{encoding:'utf8'}).trim();
  assert.equal(resolved,commit,'The release tag does not point to the recorded commit');
  const cwd=mkdtempSync(resolve('.lake','baseline-'));
  console.log('Rebuilding',tag,'in',cwd);
  const archive=execFileSync('git',['--no-replace-objects','archive','--format=tar',commit,
    'PhilLib','PhilLib.lean','lakefile.toml','lake-manifest.json','lean-toolchain'],{maxBuffer:32*1024*1024});
  execFileSync('tar',['-xf','-'],{cwd,input:archive});
  mkdirSync(join(cwd,'scripts'));
  copyFileSync('scripts/Index.lean',join(cwd,'scripts','Index.lean'));
  const env={...process.env,PHILLIB_INDEX_ONLY:'1'};
  for (const key of ['LEAN_PATH','LEAN_SRC_PATH','LAKE_HOME','LAKE_PKG_URL_MAP']) delete env[key];
  for (const args of [['build','PhilLib'],['env','lean','scripts/Index.lean']]) {
    execFileSync('lake',args,{cwd,env,stdio:'inherit'});
  }
  const read=p=>readFileSync(join(cwd,p),'utf8');
  const load=k=>JSON.parse(read('.lake/phillib-'+k+'.json'));
  const fresh={tag,commit,...surface(load('api'),load('generated'),load('imports'),read('lean-toolchain').trim())};
  return {cwd,fresh};
}

function compare(cwd,file,inventory) {
  const output=join(cwd,basename(file));
  const text=JSON.stringify(inventory,null,2)+'\n';
  writeFileSync(output,text,{flag:'wx'});
  console.log('Tagged inventory',output);
  assert.ok(text===readFileSync(file,'utf8').replaceAll('\r\n','\n'),
    file+' differs from the tagged inventory');
}

mkdirSync('.lake',{recursive:true});
const {cwd,fresh:base}=rebuild({tag,commit});
verifyFrozen(base);
compare(cwd,baselinePath,base);
console.log('Reproduced the full '+tag+' baseline from '+commit+'.');

const {cwd:next,fresh}=rebuild(release04);
checkSurface(fresh,base);
const delta={...release04,base:base.tag,sha256:createHash('sha256').update(JSON.stringify(fresh)).digest('hex'),
  public:Object.fromEntries(Object.entries(fresh.public).filter(([name])=>!Object.hasOwn(base.public,name)))};
compare(next,deltaPath,delta);
assert.deepEqual(extendBaseline(base,delta),fresh);
console.log('Reproduced the full '+release04.tag+' baseline from '+release04.commit+'.');
