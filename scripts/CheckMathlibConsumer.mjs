// Run after building examples/Mathlib. Only the dependency cache is shared.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';

const root = fileURLToPath(new URL('../', import.meta.url));
const adapter = join(root, 'examples', 'Mathlib');
const cache = join(adapter, '.lake');
const read = file => readFileSync(file, 'utf8').replaceAll('\r\n', '\n');
const manifest = dir => JSON.parse(read(join(dir, 'lake-manifest.json')));
const locked = manifest(adapter);
const toolchain = read(join(adapter, 'lean-toolchain'));
assert.equal(toolchain.trim(), read(join(root, 'lean-toolchain')).trim());
assert.deepEqual(manifest(root).packages, []);
assert.equal(locked.packagesDir, '.lake/packages');
assert.ok(locked.packages.some(p => p.name === 'mathlib' && p.type === 'git'));

const guide = read(join(root, 'docs', 'Mathlib.md'));
const requirement = guide.match(/^\x60{3}toml\n([\s\S]*?)^\x60{3}/m)?.[1];
const path = '../PhilLib/examples/Mathlib';
assert.equal(requirement, '[[require]]\nname = "PhilLibMathlib"\npath = "' + path + '"\n');

const env = {...process.env, LEAN_NUM_THREADS: process.env.LEAN_NUM_THREADS || '1',
  MATHLIB_NO_CACHE_ON_UPDATE: '1', LAKE_NO_CACHE: 'true',
  GIT_ALLOW_PROTOCOL: 'none', GIT_OPTIONAL_LOCKS: '0', GIT_TERMINAL_PROMPT: '0'};
for (const key of ['LEAN_PATH', 'LEAN_SRC_PATH', 'LAKE_HOME', 'LAKE_PKG_URL_MAP', 'LAKE_ARTIFACT_CACHE'])
  delete env[key];

// Lake can change a remote or check out a different revision even without a fetch.
// Refuse a mismatched checkout before giving Lake the shared packages directory.
const packagesDir = join(cache, 'packages');
for (const pkg of locked.packages) {
  if (pkg.name === 'PhilLib') {
    assert.equal(pkg.type, 'path');
    assert.equal(resolve(adapter, pkg.dir), resolve(root));
    continue;
  }
  assert.equal(pkg.type, 'git');
  assert.match(pkg.rev, /^[0-9a-f]{40}$/);
  const cwd = join(packagesDir, pkg.name);
  assert.ok(existsSync(join(cwd, '.git')), 'Build the adapter first. Missing ' + pkg.name);
  const git = (...args) => execFileSync('git', args, {cwd, env, encoding: 'utf8', windowsHide: true}).trim();
  assert.ok(git('remote', 'get-url', 'origin') === pkg.url, 'Unexpected origin for ' + pkg.name);
  assert.equal(git('rev-parse', 'HEAD'), pkg.rev, 'Unexpected revision for ' + pkg.name);
}

const client = mkdtempSync(join(cache, 'consumer-'));
const write = (file, data) => writeFileSync(join(client, file), data);
const lake = (...args) => execFileSync('lake', ['--no-cache', ...args],
  {cwd: client, env, windowsHide: true, stdio: 'inherit'});
try {
  write('lean-toolchain', toolchain);
  write('lakefile.toml', `name = "AdapterConsumer"
defaultTargets = ["AdapterConsumer"]
packagesDir = "../packages"
allowNonModules = true

[leanOptions]
autoImplicit = false
warningAsError = true

${requirement.replace(path, '../..')}
[[lean_lib]]
name = "AdapterConsumer"
`);
  write('AdapterConsumer.lean', `import PhilLibMathlib

open PhilLib.Mereology PhilLibMathlib

-- A specified fusion and its family have exactly the same upper bounds.
example {A : Type} {P : PhilLib.Relation A} (h : Parthood P)
    (s : StrongSupplementation P) (F : A → Prop) (x : Part P h)
    (f : Fusion (fun a b : Part P h => a ≤ b) (fun a => F a.val) x) :
    models (fun u : Part P h => x ≤ u) =
      models (fun u : Part P h => ∀ y, F y → P y u.val) := by
  have fusion := (Part.fusion_iff F x).mpr f
  exact equivalent_iff_eq.mp fun u =>
    (Part.le_iff x u).trans (Fusion.part_iff P fusion h.trans s u.val)
`);

  // Start without a consumer manifest. Lake must discover both local paths
  // and inherit the adapter's exact Git pins, including transitive ones.
  lake('--keep-toolchain', 'update');
  const fresh = manifest(client);
  assert.equal(fresh.name, 'AdapterConsumer');
  assert.equal(resolve(client, fresh.packagesDir), packagesDir);
  assert.equal(fresh.packages.length, locked.packages.length + 1);
  for (const [name, dir, inherited] of [['PhilLibMathlib', adapter, false], ['PhilLib', root, true]]) {
    const pkg = fresh.packages.find(p => p.name === name);
    assert.equal(pkg?.type, 'path', name);
    assert.equal(pkg.inherited, inherited, name);
    assert.equal(pkg.copy, false, name);
    assert.equal(resolve(client, pkg.dir), resolve(dir), name);
  }
  for (const pkg of locked.packages.filter(p => p.type === 'git'))
    assert.deepEqual(fresh.packages.find(p => p.name === pkg.name), {...pkg, inherited: true}, pkg.name);
  lake('build');
  assert.ok(existsSync(join(client, '.lake', 'build', 'lib', 'lean', 'AdapterConsumer.olean')));
  console.log('Verified the independent Mathlib adapter consumer, inherited paths, pins and fusion proof.');
} finally {
  assert.equal(dirname(client), cache);
  rmSync(client, {recursive: true, force: true, maxRetries: 3});
}
