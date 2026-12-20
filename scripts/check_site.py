"""Check relative links, fragments, research archive contents and viewer source."""
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit
from zipfile import ZipFile
import re
from build import BASE, files


class Page(HTMLParser):
    def __init__(self, p):
        super().__init__()
        self.ids, self.links = set(), []
        self.feed(p.read_text(encoding='utf-8'))

    def handle_starttag(self, tag, attrs):
        attr = dict(attrs)
        if 'id' in attr:
            assert attr['id'] not in self.ids, attr['id']
            self.ids.add(attr['id'])
        for key in ('src', 'href'):
            if key in attr:
                self.links.append(attr[key])


pages = {p: Page(p) for p in BASE.glob('*.html')}
for p, page in pages.items():
    for raw in page.links:
        link = urlsplit(raw)
        if link.scheme:
            continue
        dest = (p.parent/link.path).resolve() if link.path else p
        assert dest.is_relative_to(BASE) and dest.is_file(), raw
        if link.fragment and link.fragment != 'top':
            if dest.suffix == '.pdf':
                assert re.fullmatch(r'page=[1-9][0-9]*',link.fragment), raw
            else:
                assert link.fragment in pages[dest].ids, raw
for font in re.findall(r'url\((fonts/[^)]+)\)', (BASE/'style.css').read_text()):
    assert (BASE/font).is_file()
with ZipFile(BASE/'one-lap-research.zip') as archive:
    assert archive.testzip() is None
    for item in files():
        assert archive.read('one-lap/'+item.relative_to(BASE).as_posix()) == item.read_bytes(), item
print('Local pages, links, section anchors, fonts and research archive checked.')
