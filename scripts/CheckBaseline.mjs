// Optional offline provenance check in a Git checkout with the local release tag.
// No writes to the frozen file, the working sources or the Git index.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {copyFileSync,mkdirSync,mkdtempSync,readFileSync,writeFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {tag,commit,baselinePath,surface,verifyFrozen} from './Compatibility.mjs';

const resolved=execFileSync('git',['rev-parse','refs/tags/'+tag+'^{commit}'],{encoding:'utf8'}).trim();
assert.equal(resolved,commit,'The release tag does not point to the recorded commit');
mkdirSync('.lake',{recursive:true});
const cwd=mkdtempSync(resolve('.lake','baseline-'));
console.log('Rebuilding the tagged package in',cwd);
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
const output=join(cwd,'api-'+tag+'.json');
const text=JSON.stringify(fresh,null,2)+'\n';
writeFileSync(output,text,{flag:'wx'});
console.log('Tagged inventory',output);
verifyFrozen(fresh);
assert.ok(text===readFileSync(baselinePath,'utf8').replaceAll('\r\n','\n'),
  'The stored baseline differs from the tagged inventory');
console.log('Reproduced the full '+tag+' baseline from '+commit+'.');
