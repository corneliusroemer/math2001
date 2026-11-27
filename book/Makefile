SPHINXBUILD ?= sphinx-build
SOURCEDIR    = source
BUILDDIR     = _build

.PHONY: html latexpdf check clean

html:
	$(SPHINXBUILD) -b html $(SOURCEDIR) $(BUILDDIR)/html

latexpdf:
	$(SPHINXBUILD) -M latexpdf $(SOURCEDIR) $(BUILDDIR)

# rebuild and diff every section against the published ../html
check:
	python tools/check_all.py

clean:
	rm -rf $(BUILDDIR)
