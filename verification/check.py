"""Validate the source inventory, dependency closure, and theorem contracts."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

if not __debug__:
    raise SystemExit('Run Python without optimization to retain lexical self-tests.')

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
NAMES = {'PaperComparator.theorem1_2', 'PaperComparator.corollary1_4',
         'PaperComparator.ahnEnsembleExists'}


def load(name):
    return json.loads((ROOT / name).read_text())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate():
    self_test()
    inventory = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT / name
        require(path.resolve().is_relative_to(ROOT), name)
        require(path.is_file() and not path.is_symlink(), name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, name)
        inventory[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
              if p.is_file() and not any(part in {'.lake', '.git', '__pycache__'}
                                        for part in p.relative_to(ROOT).parts)}
    require(actual == set(inventory) | {'verification/files.sha256'},
            sorted(actual ^ (set(inventory) | {'verification/files.sha256'})))
    require(not (ROOT / '.github').exists(), 'Unexpected automation directory')
    sources = load('verification/lean-sources.json')
    actual_lean = {name for name in actual if name.endswith('.lean')}
    require(actual_lean == set(sources), 'Lean source inventory mismatch')
    holes = []
    modules = set()
    for name, entry in sources.items():
        text = (ROOT / name).read_text()
        require(token_hash(text) == entry['executable_token_sha256'], name)
        if entry.get('module'):
            modules.add(entry['module'])
        for kind, word in spans(text):
            if kind == 'identifier' and word in {'sorry', 'admit', 'sorryAx', 'axiom'}:
                holes.append((name, word))
    require(len(holes) == 3 and all(name == 'comparators/ComparatorChecks/Challenge.lean'
                                  and word == 'sorry' for name, word in holes), holes)
    for name in sources:
        text = ''.join(word if kind != 'comment' else ' '
                       for kind, word in spans((ROOT / name).read_text()))
        for imported in re.findall(r'(?m)^\s*(?:public\s+|meta\s+)*import\s+([^\n]+)', text):
            for module in imported.split():
                if module.startswith(('Mathlib', 'Batteries', 'Aesop', 'Qq', 'Lean', 'Init',
                                      'Lake', 'Std', 'Plausible', 'ProofWidgets', 'ImportGraph',
                                      'LeanSearchClient', 'Cli')):
                    continue
                require(module in modules, f'{name}: missing import {module}')
    external = {p['name']: p for p in load('verification/source.json')['external_packages']}
    for manifest in ROOT.rglob('lake-manifest.json'):
        if '.lake' in manifest.parts:
            continue
        lock = json.loads(manifest.read_text())
        for package in lock['packages']:
            if package['type'] == 'git':
                expected = external.get(package['name'])
                require(expected and package['rev'] == expected['rev']
                        and package['url'] == expected['url'], str(manifest))
            else:
                require(package['type'] == 'path', package)
                require((manifest.parent / package['dir']).resolve().is_relative_to(ROOT), package)
                require((manifest.parent / package['dir']).is_dir(), package)
    for path in [ROOT / 'lakefile.toml', *ROOT.glob('vendor/**/lakefile.toml')]:
        for dependency in tomllib.loads(path.read_text()).get('require', []):
            if 'git' in dependency:
                require(dependency['git'].split('/')[3] in {'leanprover', 'leanprover-community'},
                        str(path))
            if 'path' in dependency:
                resolved = (path.parent / dependency['path']).resolve()
                require(resolved.is_relative_to(ROOT) and resolved.is_dir(), str(path))
    statements = load('verification/statements.json')['statements']
    require({s['declaration'] for s in statements} == NAMES, 'Statement names')
    challenge = (ROOT / 'comparators/ComparatorChecks/Challenge.lean').read_text()
    solution = (ROOT / 'comparators/ComparatorChecks/Solution.lean').read_text()
    for statement in statements:
        name = statement['declaration'].split('.')[-1]
        for text in [challenge, solution]:
            start = re.search(r'(?m)^theorem ' + re.escape(name) + r'\b', text).start()
            signature = text[start:text.index(' :=\n', start)].rstrip()
            require(token_hash(signature) == statement['signature_token_sha256'], name)
    for name in ['main.json', 'main-nanoda.json']:
        config = load('comparators/' + name)
        require(set(config['theorem_names']) == NAMES, name)
        require(set(config['permitted_axioms']) == AXIOMS, name)
        require(not config.get('definition_names'), name)
        require(config['challenge_module'] == 'ComparatorChecks.Challenge'
                and config['solution_module'] == 'ComparatorChecks.Solution', name)
    print(f'PASS: {len(inventory)} files, {len(sources)} Lean sources, import closure, '
          'local companion paths, fixed public pins, and three statement contracts.')


def axiom_log(path):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
                         Path(path).read_text(), re.S)
    found = set()
    for name, raw in reports:
        require({a.strip() for a in raw.split(',') if a.strip()} <= AXIOMS, name)
        found.add(name)
    require(NAMES <= found, 'Missing target axiom report')
    print('PASS: three required transitive axiom reports.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    options = parser.parse_args()
    validate()
    if options.axiom_log:
        axiom_log(options.axiom_log)
