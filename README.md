# One Lap

Can a toy train visit every track in one repeating lap while every switch stays fixed?

[Play One Lap](https://aplassard.github.io/one-lap/) · [Read the research paper](papers/networks.pdf) · [Try Figure 3](https://aplassard.github.io/one-lap/#restricted) · [Browse Lean proofs](https://aplassard.github.io/one-lap/proofs.html) · [Reproduce the results](RESEARCH.md)

## Deterministic Switching Networks

Andrew Plassard · 20 December 2026 · Independent preprint with AI assistance

- **Free wiring.** A linear-time algorithm decides feasibility and builds a witness, including for switches that allow U-turns.
- **Shortest lap.** In feasible instances without U-turns, the minimum traversal count equals the number of ports minus the maximum matching size of the undirected routing graph. An optimal wiring can be built in linear time.
- **Restricted wiring.** With at most two allowed partners per port, feasibility is NP-complete even for Y switches with fixed stems. Complete bipartite permission blocks admit an Euler-tour solution and exact count.

The [paper source](papers/networks.tex) is standalone LaTeX. Lean 4 checks the no-U-turn criterion, the shortest-lap result and the equivalence underlying the hardness reduction. See [RESEARCH.md](RESEARCH.md) for the precise verification scope, three introductory notes, experiments and solver commands. The [research archive](one-lap-research.zip) bundles all papers, Lean files, research tools, result tables and the guide.

## Play

Open [index.html](index.html) in a browser. No services, tracking, sign-in or network requests are required. Each switch sends its centre port to the upper branch and both branches to the centre. Select two numbered ends on different tracks to swap their partners. The solid route shows a periodic orbit that covers the largest number of physical tracks. Crossings are bridges. Select **Hint** for an optimal next move from the current position. The three starting boards have par 1, 2 and 4.

The second puzzle, Figure 3, keeps the stems fixed. Choose a permission pattern, switch complete groups of arm connections and watch the cycle decomposition change.

## Publish on GitHub Pages

The project is buildless. Commit this directory's contents, including the generated proof viewer, papers, research ZIP and fonts. For a separate repository choose **Settings → Pages → Deploy from a branch**, the publishing branch, and **/(root)**. For an existing site with branch publication, put this project under a new subdirectory of the published tree. The URLs are relative, so the main site can stay in place. Check any existing deployment rules first. See [GitHub's Pages documentation](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site).

## Rebuild

- Run `make serve` to preview at [localhost](http://127.0.0.1:8040/). The static files also open directly from disk.
- Run `make check` with Lean 4.19.0 and Python 3.10+ to check the Lean project, solution witnesses, Python tests, puzzle minima, research archive and internal links.
- Run `make papers` with pdfLaTeX to rebuild the papers after changing their sources.
- Run `make site` after changes to proofs, papers or tools. It regenerates the source viewer and research ZIP from the files in this directory. It requires only Python. The browser uses the local files directly.
- Run `python3 tools/puzzles.py --write` after editing the puzzle certificates. The corresponding board rules and tie-breaking in yard.js should be kept in sync.

The subsetted DM Sans and Fraunces font files are distributed with their SIL Open Font Licenses in [fonts](fonts/).
