"""Build the read-only Lean viewer and the downloadable research archive."""
from pathlib import Path
from html import escape
import re
from zipfile import ZipFile, ZIP_DEFLATED

BASE = Path(__file__).resolve().parents[1]
FILES = {
    'Optimal': ('§4', 'The shortest possible lap', 'Theorem 3. Every covering lap gives a matching bound. For free wiring without U-turns, an optimal lap attains it.', [
        ('maximum_exists','Maximum matching'),('lower_bound','Lower bound'),
        ('attain','Achieving the bound'),('shortest_lap','Optimality theorem')]),
    'Restricted': ('§5', 'Restricted partners', 'The two-step projection and both directions of the reduction in Theorem 6. The complexity bounds and external hardness result are in the paper.', [
        ('Hamiltonian','Spanning cycle'),('Allowed','Partner lists'),('two_steps','Two train moves'),
        ('lift_cycle','Build a wiring'),('project_cycle','Read a cycle'),('reduction','Equivalence')]),
    'SwitchTracks': ('I', 'Fixed Y switches', 'From a deterministic three-port rule to a construction for every positive even size.', [
        ('covers_iff', 'Which arrivals are forced?'), ('length_eq_two_mul', 'Length of a lap'),
        ('any_start', 'Starting anywhere'), ('no_bipartite', 'A forbidden layout'),
        ('threeLoops_ok', 'Two examples'), ('exists_iff', 'Existence criterion')]),
    'Game': ('I', 'Puzzle solutions', 'The three final matchings and their periods are checked directly. Move counts are verified separately by the Python enumerator.', [
        ('Level2', 'Two switches'), ('Level4','Four switches'), ('Level6','Six switches')]),
    'HigherSwitches': ('II', 'More than three ports', 'An obstruction for fixed fans and a construction for two switches of every positive even degree.', [
        ('entry_required','Forced entrances'), ('merge_obstruction','A collision'),
        ('impossible','Fixed fans'), ('works','Paired switches'), ('four_ports','Four ports')]),
    'Criterion': ('III', 'Free wiring', 'The no-U-turn theorem and the certificate test for arbitrary rules. The numerical U-turn bound in Paper III has a written proof.', [
        ('necessary','Necessity'), ('sufficient','Sufficiency'), ('finite_iff','Numerical criterion'),
        ('word','Itinerary test from Paper II'), ('solvable_iff_word','Certificate equivalence')]),
}
HEAD = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Lean proofs · One Lap</title><link rel="icon" href="mark.svg"><link rel="stylesheet" href="style.css"></head>
<body><header class="wrap mast"><a class="brand" href="index.html"><img alt="" width="39" height="39" src="mark.svg">One Lap</a><nav aria-label="Main"><a href="index.html#play">Play</a><a href="index.html#papers">Papers</a><a href="index.html#lean">Proofs</a><a href="https://github.com/aplassard/one-lap" class="git">GitHub ↗</a></nav></header>
<main class="wrap library"><div class="eyebrow">Lean 4.19.0 / Standard library</div>
<h1>Proof explorer</h1>
<p>Choose a chapter or jump to a declaration. The line numbers match the downloadable source files.</p>
<div class="paper-links filebar">"""
def render():
    buf = [HEAD, '<a href="papers/networks.pdf">Research paper ↗</a>']
    for name, (_, title, *_) in FILES.items():
        buf.append(f'<a href="#{name}">{title}</a>')
    buf.append('<a href="one-lap-research.zip" download>Download project ↓</a></div>')
    for name, (num, title, desc, jumps) in FILES.items():
        lines = (BASE/'lean'/f'{name}.lean').read_text().splitlines()
        ids = {}
        for token, _ in jumps:
            key = 'def links ' if token=='word' else token
            line = next((i for i,s in enumerate(lines) if key in s and
                        re.match(r'^(namespace |theorem |def |@\[simp\] theorem )',s)), None)
            if line is None:
                raise ValueError(token)
            ids[line] = name + '-' + token
        label = 'Research paper ' if num.startswith('§') else 'Introductory note '
        buf.append(f'<section class="file" id="{name}"><div class="eyebrow">{label}{num}</div><h2>{title}</h2><p>{desc}</p><div class="paper-links">')
        for token, label in jumps:
            buf.append(f'<a href="#{name}-{token}">{label}</a>')
        buf.append(f'</div><div class="codebar"><strong>{name}.lean</strong><a href="lean/{name}.lean" download>Download ↓</a></div>')
        buf.append(f'<pre aria-label="Source of {name}.lean" class="source"><code>')
        comment = False
        for i, s in enumerate(lines):
            attr = f' id="{ids[i]}"' if i in ids else ''
            if '/-' in s:
                comment=True
            if s.strip().startswith('--') or comment:
                s = '<span class="comment">'+escape(s)+'</span>'
            else:
                s = re.sub(r'\b(namespace|import|def|by|theorem|where|open|inductive|structure|variable|end|private|lemma|deriving|abbrev)\b',r'<b>\1</b>',escape(s))
            if '-/' in s:
                comment=False
            buf.append(f'<span class="ln"{attr} data-line="{i+1}">{s or " "}</span>')
        buf.append('</code></pre><div class="paper-links"><a href="#top">Back to chapters ↑</a></div></section>')
    buf.append('</main></body></html>')
    (BASE/'proofs.html').write_text(''.join(buf),encoding='utf-8')


def files():
    for folder in ('lean','papers','tools'):
        for p in sorted((BASE/folder).iterdir()):
            if p.is_file() and p.suffix in ('.lean','.py','.cpp','.csv','.tex','.toml','.json','.pdf',''):
                yield p
    yield BASE/'RESEARCH.md'


def bundle():
    with ZipFile(BASE/'one-lap-research.zip','w',ZIP_DEFLATED) as z:
        for path in files():
            z.write(path,Path('one-lap')/path.relative_to(BASE))


if __name__ == '__main__':
    render()
    bundle()
