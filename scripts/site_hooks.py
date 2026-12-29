"""MkDocs hooks of the documentation site (mkdocs.yml).

* `gh:PATH` in a link becomes the file on GitHub; the build fails if PATH does not exist.
* `{{fig:NAME}}` is replaced by site/figures/NAME.svg, inline, so that it follows the light and dark theme.
* `{{readers-guide}}` is replaced by docs/readers-guide.md without its title, with its links rewritten.
"""
import os
import re

from mkdocs.exceptions import PluginError

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BLOB = "https://github.com/jxi24/DISFact/blob/main/"


def _read(path):
    with open(os.path.join(ROOT, path), encoding="utf-8") as f:
        return f.read()


def on_page_markdown(markdown, page, **_):
    if "{{readers-guide}}" in markdown:
        text = _read("docs/readers-guide.md").split("\n", 1)[1]
        text = re.sub(r"\]\(\.\./", "](gh:", text)
        text = re.sub(r"^\$\$$(.*?)^\$\$$", r"\\[\1\\]", text, flags=re.M | re.S)
        markdown = markdown.replace("{{readers-guide}}", text)

    def link(m):
        path = m.group(1)
        if not os.path.exists(os.path.join(ROOT, path.split("#")[0])):
            raise PluginError(f"{page.file.src_path}: gh:{path} does not exist")
        return "](" + BLOB + path + ")"

    return re.sub(r"\]\(gh:([^)\s]+)\)", link, markdown)


def on_page_content(html, page, **_):
    def fig(m):
        return re.sub(r"\n\s*", "", _read(f"site/figures/{m.group(1)}.svg"))

    return re.sub(r"\{\{fig:([\w-]+)\}\}", fig, html)
