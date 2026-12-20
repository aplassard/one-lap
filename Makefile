.PHONY: check site papers serve

check:
	cd lean && lake build
	cd lean && lake env lean -DwarningAsError=true AuditY.lean
	cd lean && lake env lean -DwarningAsError=true AuditPorts.lean
	cd lean && lake env lean -DwarningAsError=true Audit.lean
	cd lean && lake env lean -DwarningAsError=true AuditResearch.lean
	cd lean && lake env lean -DwarningAsError=true Game.lean
	python3 -m unittest discover -s tools -v
	python3 tools/puzzles.py
	python3 scripts/check_site.py

site:
	python3 scripts/build.py

papers:
	cd papers && for f in *.tex; do pdflatex -halt-on-error "$$f" && pdflatex -halt-on-error "$$f" || exit 1; done

serve:
	python3 -m http.server 8040 --bind 127.0.0.1
