// Rebuild a source-only dependency and its consumer in sibling directories.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {copyFileSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';

const read = path => readFileSync(path,'utf8').replaceAll('\r\n','\n');
const example = 'examples/Downstream';
const toolchain = read('lean-toolchain').trim();
assert.equal(read(join(example,'lean-toolchain')).trim(),toolchain);
assert.deepEqual(JSON.parse(read('lake-manifest.json')).packages,[]);
const locked = JSON.parse(read(join(example,'lake-manifest.json')));
assert.deepEqual(locked.packages.map(p=>[p.type,p.name,p.dir]),[['path','PhilLib','../..']]);

const clients = {
  Foundations: 'PhilLib.Foundations',
  Quantified: 'PhilLib.Logic.Quantified',
  Ethics: 'PhilLib.Ethics',
  Root: 'PhilLib',
  Ties: 'PhilLib.Logic.SelectionMaps',
  Resolutions: 'PhilLib.Language.CounterfactualTies',
  Evidence: 'PhilLib.Epistemology.Conditionalization',
  Fusion: 'PhilLib.Metaphysics.Mereology',
  Reports: 'PhilLib.Language.PartialDesignation'
};
const imports = code => [...code.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
assert.deepEqual(imports(read(join(example,'Downstream.lean'))).sort(),
  Object.keys(clients).map(name=>'Downstream.'+name).sort());
assert.deepEqual(readdirSync(join(example,'Downstream')).filter(f=>f.endsWith('.lean')).sort(),
  Object.keys(clients).map(name=>name+'.lean').sort());
for (const [name,mod] of Object.entries(clients)) {
  const code = read(join(example,'Downstream',name+'.lean'));
  assert.deepEqual(imports(code),[mod],name+' should depend on a single public import');
  assert.match(code,/^example\b/m);
  assert.doesNotMatch(code,/\b(sorry|admit|axiom|unsafe|native_decide)\b/);
}

mkdirSync('.lake',{recursive:true});
const stage = mkdtempSync(resolve('.lake','downstream-'));
const library = join(stage,'PhilLib');
const client = join(stage,'Downstream');
// Avoid exhausting memory on high-core hosts during the cold build.
const env = {...process.env, LEAN_NUM_THREADS:process.env.LEAN_NUM_THREADS || '2',
  LAKE_NO_CACHE:'true', LAKE_CACHE_DIR:join(stage,'.cache')};
for (const name of ['LEAN_PATH','LEAN_SRC_PATH','LAKE_HOME','LAKE_PKG_URL_MAP','LAKE_ARTIFACT_CACHE'])
  delete env[name];

function lake(args,input,expected=0) {
  const run = spawnSync('lake',args,{cwd:client,env,input,encoding:'utf8',windowsHide:true,
    maxBuffer:8*1024*1024});
  if (run.error) throw run.error;
  assert.equal(run.status,expected,'lake '+args.join(' ')+'\n'+run.stdout+run.stderr);
  return run.stdout.trim();
}
function copy(src,dest,path) {
  mkdirSync(dirname(join(dest,path)),{recursive:true});
  copyFileSync(join(src,path),join(dest,path));
}

console.log('Building isolated downstream clients in',stage);
for (const file of ['lean-toolchain','lakefile.toml','lake-manifest.json','PhilLib.lean'])
  copy('.',library,file);
for (const file of readdirSync('PhilLib',{recursive:true}))
  if (file.endsWith('.lean')) copy('.',library,join('PhilLib',file));
for (const file of ['lean-toolchain','Downstream.lean',...Object.keys(clients).map(n=>'Downstream/'+n+'.lean')])
  copy(example,client,file);
const config = read(join(example,'lakefile.toml'));
assert.match(config,/^path = "\.\.\/\.\."$/m);
writeFileSync(join(client,'lakefile.toml'),config.replace(/^path = "\.\.\/\.\."$/m,'path = "../PhilLib"'));
lake(['update']);
locked.packages[0].dir = '../PhilLib';
assert.deepEqual(JSON.parse(read(join(client,'lake-manifest.json'))),locked,
  'Fresh path dependency differs from the checked-in manifest after relocation');
const version = lake(['env','lean','--version']).match(/Lean \(version ([^,]+),/)?.[1];
assert.equal('leanprover/lean4:v'+version,toolchain);
lake(['build']);
for (const [dir,modules] of [[library,['PhilLib']], [client,['Downstream',...Object.keys(clients).map(n=>'Downstream/'+n)]]]) {
  for (const mod of modules) assert.ok(existsSync(join(dir,'.lake','build','lib','lean',mod+'.olean')),
    'Missing fresh build of '+mod);
}

const lean = ['env','lean','-DwarningAsError=true','-DautoImplicit=false','--stdin'];
const snippets = [...read('README.md').matchAll(/^\x60{3}lean\n([\s\S]*?)^\x60{3}/gm)];
assert.ok(snippets.length && snippets.some(m=>m[1].includes('import PhilLib')));
for (const [,code] of snippets) lake(lean,code);

// Require the exact missing name. An import error or an unrelated failure cannot pass.
const boundaries = [
  [clients.Foundations,'PhilLib.Agency.frankfurt'],
  [clients.Quantified,'PhilLib.Mereology.order_alone_insufficient'],
  [clients.Ties,'PhilLib.Credence.cell_agree_iff'],
  [clients.Ties,'PhilLib.Counterfactual.Resolves'],
  [clients.Resolutions,'PhilLib.CK.propTests'],
  [clients.Evidence,'PhilLib.Mereology.exists_fusion_iff_covered'],
  [clients.Fusion,'PhilLib.Language.PartialDesignation.required_transfer_iff'],
  [clients.Reports,'PhilLib.Counterfactual.closest_single_iff']
];
for (const [mod,name] of boundaries) {
  const output = lake([...lean,'--json'],'import '+mod+'\n#check '+name+'\n',1);
  const messages = output.split('\n').map(line=>JSON.parse(line));
  assert.deepEqual(messages.map(m=>[m.severity,m.pos.line,m.data]),
    [['error',2,'Unknown identifier `'+name+'`']]);
}

// Only remove this run's temporary tree. Keep a failed build available for diagnosis.
assert.equal(dirname(stage),resolve('.lake'));
rmSync(stage,{recursive:true});
console.log('Verified %d independent clients, %d README %s and %d import boundaries on Lean %s.',
  Object.keys(clients).length,snippets.length,snippets.length===1?'example':'examples',boundaries.length,version);
