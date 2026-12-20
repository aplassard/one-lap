# One Lap

Can a toy train visit every track in one repeating lap while every switch stays fixed?

This project by Andrew Plassard is a static site containing a playable puzzle, three original preprints in PDF and LaTeX, a Lean 4 source viewer, and reproducible experiments. See [RESEARCH.md](RESEARCH.md) for the theorem map, verification boundaries and commands. The papers are independent working drafts with an AI assistance disclosure.

## Play

Open [index.html](index.html) in a browser. No services, tracking, sign-in or network requests are required. Each switch sends its centre port to the upper branch and both branches to the centre. Select two numbered ends on different tracks to swap their partners. The solid route shows a periodic orbit that covers the largest number of physical tracks. Crossings are bridges. Select **Hint** for an optimal next move from the current position. The three starting boards have par 1, 2 and 4.

## Publish on GitHub Pages

The project is buildless. Commit this directory's contents, including the generated proof viewer, papers, research ZIP and fonts. For a separate repository choose **Settings → Pages → Deploy from a branch**, the publishing branch, and **/(root)**. For an existing site with branch publication, put this project under a new subdirectory of the published tree. The URLs are relative, so the main site can stay in place. Check any existing deployment rules first. See [GitHub's Pages documentation](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site).

## Rebuild

- Run `make serve` to preview at [localhost](http://127.0.0.1:8040/). The static files also open directly from disk.
- Run `make check` with Lean 4.19.0 and Python 3.10+ to check the Lean project, solution witnesses, Python tests, puzzle minima, research archive and internal links.
- Run `make papers` with pdfLaTeX to rebuild the papers after changing their sources.
- Run `make site` after changes to proofs, papers or tools. It regenerates the source viewer and research ZIP from the files in this directory. It requires only Python. The browser uses the local files directly.
- Run `python3 tools/puzzles.py --write` after editing the puzzle certificates. The corresponding board rules and tie-breaking in yard.js should be kept in sync.

The subsetted DM Sans and Fraunces font files are distributed with their SIL Open Font Licenses in [fonts](fonts/).
