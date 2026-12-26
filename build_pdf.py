#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson.
# Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
"""Build POmegaInCIC.tex and POmegaInCIC.pdf from POmegaInCIC.md.

Adapted from the lrsodincic PDF pipeline:

  1. lift the `# ...` title and Abstract/Scope paragraphs into \\title and `abstract`;
  2. pandoc the body, demoting headings by one so `##` Parts become \\section;
  3. render fenced code with `listings` in the shared `leanbox` style;
  4. reuse scripts/tex_preamble_arxiv.tex, plus glyphs this note uses that the
     original arxiv paper does not;
  5. compile with latexmk.

The generated `.tex` lives in this directory. `POmegaInCIC.tex` is git-ignored;
`POmegaInCIC.pdf` is the committed deliverable.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE / "POmegaInCIC.md"
LEAN = HERE / "POmegaInCIC.lean"
OUT_TEX = HERE / "POmegaInCIC.tex"
OUT_PDF = HERE / "POmegaInCIC.pdf"
PREAMBLE = HERE / "scripts" / "tex_preamble_arxiv.tex"

AUTHOR = "Lars Warren Ericson"
COMPANY = "Catskills Research Company"
GITHUB_URL = r"https://github.com/catskillsresearch/pomegaincic"
ORCID = "0000-0001-8299-9361"
EMAIL = "lars.ericson@catskillsresearch.com"

# Glyphs used here but absent from the arxiv preamble's `literate` table
# (listings) and `\newunicodechar` declarations (prose).
EXTRA_LITERATE = r"""    {ï}{{\"{i}}}1
    {δ}{{\ensuremath{\delta}}}1
    {ζ}{{\ensuremath{\zeta}}}1
    {η}{{\ensuremath{\eta}}}1
    {ᵈ}{{\textsuperscript{d}}}1
    {ᵒ}{{\textsuperscript{o}}}1
    {∖}{{\ensuremath{\setminus}}}1
    {≡}{{\ensuremath{\equiv}}}1
    {⋯}{{\ensuremath{\cdots}}}1
    {⟺}{{\ensuremath{\Longleftrightarrow}}}2
    {𝒫}{{\ensuremath{\mathcal{P}}}}1
    {𝒰}{{\ensuremath{\mathcal{U}}}}1
    {½}{{\ensuremath{\tfrac{1}{2}}}}1
    {∣}{{\ensuremath{\mid}}}1
    {⊈}{{\ensuremath{\nsubseteq}}}1
    {◃}{{\ensuremath{\triangleleft}}}1
    {…}{{\ldots}}1
"""

EXTRA_UNICODECHAR = r"""
% --- Glyphs specific to this document ---
\newunicodechar{ï}{\"{i}}
\newunicodechar{δ}{\ensuremath{\delta}}
\newunicodechar{ζ}{\ensuremath{\zeta}}
\newunicodechar{η}{\ensuremath{\eta}}
\newunicodechar{ᵈ}{\textsuperscript{d}}
\newunicodechar{ᵒ}{\textsuperscript{o}}
\newunicodechar{∖}{\ensuremath{\setminus}}
\newunicodechar{≡}{\ensuremath{\equiv}}
\newunicodechar{⋃}{\ensuremath{\bigcup}}
\newunicodechar{⋯}{\ensuremath{\cdots}}
\newunicodechar{⦃}{\textbraceleft\textbraceleft}
\newunicodechar{⦄}{\textbraceright\textbraceright}
\newunicodechar{𝒫}{\ensuremath{\mathcal{P}}}
\newunicodechar{𝒰}{\ensuremath{\mathcal{U}}}
\newunicodechar{½}{\ensuremath{\tfrac{1}{2}}}
\newunicodechar{∣}{\ensuremath{\mid}}
\newunicodechar{⊈}{\ensuremath{\nsubseteq}}
\newunicodechar{◃}{\ensuremath{\triangleleft}}
\newunicodechar{²}{\textsuperscript{2}}
\newunicodechar{¹}{\textsuperscript{1}}
"""


FENCE_RE = re.compile(r"^```([^\n]*)\n(.*?)^```[ \t]*$", re.M | re.S)
PLACEHOLDER = "POMEGACODEBLOCK{}ENDBLOCK"
LEAN_LANGS = {"lean", "lean4"}


def extract_fences(md: str) -> tuple[str, list[tuple[str, str]]]:
    """Pull fenced code out before pandoc sees it.

    Code goes straight into `lstlisting`, so the leanbox `literate` table renders
    the Lean glyphs and pandoc never gets a chance to escape them. Lean fences
    (` ```lean `) are tagged so `splice_fences` can turn on Lean 4 highlighting.
    """
    blocks: list[tuple[str, str]] = []

    def take(match: re.Match[str]) -> str:
        lang = match.group(1).strip().lower()
        blocks.append((lang, match.group(2).rstrip("\n")))
        return PLACEHOLDER.format(len(blocks) - 1)

    return FENCE_RE.sub(take, md), blocks


def listing_options(lang: str) -> str:
    if lang in LEAN_LANGS:
        return "[language=Lean4]"
    return ""


def splice_fences(latex: str, blocks: list[tuple[str, str]]) -> str:
    for i, (lang, code) in enumerate(blocks):
        listing = (
            "\\begin{lstlisting}"
            + listing_options(lang)
            + "\n"
            + code
            + "\n\\end{lstlisting}"
        )
        token = PLACEHOLDER.format(i)
        if token not in latex:
            raise RuntimeError(f"code placeholder {i} vanished during conversion")
        latex = latex.replace(token, listing)
    return latex


def pandoc(markdown: str, shift: bool) -> str:
    cmd = [
        "pandoc",
        "-f",
        "markdown+tex_math_dollars+raw_tex+smart",
        "-t",
        "latex",
        "--wrap=preserve",
    ]
    if shift:
        cmd.append("--shift-heading-level-by=-1")
    proc = subprocess.run(cmd, input=markdown, text=True, capture_output=True, check=False)
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        raise RuntimeError("pandoc failed")
    return proc.stdout


def split_front_matter(md: str) -> tuple[str, str, str]:
    """Return (title_md, abstract_md, body_md)."""
    lines = md.splitlines()
    title = ""
    front: list[str] = []
    body_start = 0
    for i, line in enumerate(lines):
        if line.startswith("# ") and not title:
            title = line[2:].strip()
            continue
        if line.strip() == "---":
            body_start = i + 1
            break
        front.append(line)
    abstract = "\n".join(front).strip()
    # Inside an `abstract` environment the run-in "Abstract." label is redundant.
    abstract = re.sub(r"^\*\*Abstract\.\*\*\s*", "", abstract)
    body = "\n".join(lines[body_start:]).lstrip("\n")
    return title, abstract, body


def break_texttt_paths(latex: str) -> str:
    """Allow line breaks after `/` in \\texttt paths."""

    def fix(match: re.Match[str]) -> str:
        inner = match.group(1)
        if "/" not in inner:
            return match.group(0)
        return "\\texttt{" + inner.replace("/", "/\\allowbreak{}") + "}"

    return re.sub(r"\\texttt\{([^{}]*)\}", fix, latex)


def tidy(latex: str) -> str:
    latex = latex.replace("\\pandocbounded{", "{")
    latex = re.sub(r"\\tightlist\n", "", latex)
    return break_texttt_paths(latex)


def build_preamble() -> str:
    text = PREAMBLE.read_text(encoding="utf-8")
    if "literate=\n" not in text:
        raise RuntimeError("could not find the `literate=` table in the shared preamble")
    text = text.replace("literate=\n", "literate=\n" + EXTRA_LITERATE, 1)
    return text + EXTRA_UNICODECHAR + "\n\\providecommand{\\passthrough}[1]{#1}\n"


def build_title_page(title_tex: str, abstract_tex: str) -> str:
    return "\n".join(
        [
            r"\title{\textbf{" + title_tex + "}}",
            "",
            r"\author[1]{\textbf{" + AUTHOR + "}}",
            r"\affil[1]{ORCID: " + ORCID + "}",
            r"\affil[1]{" + COMPANY + "}",
            r"\affil[1]{\texttt{" + EMAIL + "}}",
            "",
            r"\date{\today}",
            "",
            r"\begin{document}",
            r"\maketitle",
            "",
            r"\begin{center}",
            r"  \small",
            r"  \textbf{Github:} \url{" + GITHUB_URL + r"}",
            r"\end{center}",
            "",
            r"\begin{abstract}",
            abstract_tex,
            r"\end{abstract}",
        ]
    )


def listing_block(path: Path, caption: str) -> str:
    rel = path.relative_to(HERE).as_posix()
    n_lines = len(path.read_text(encoding="utf-8").splitlines())
    return "\n".join(
        [
            f"\\subsection{{\\texttt{{{rel}}}}}",
            "",
            f"{caption} ({n_lines} lines).",
            "",
            r"\lstinputlisting[language=Lean4]{" + rel + "}",
        ]
    )


def build_appendix() -> str:
    return "\n".join(
        [
            r"\appendix",
            r"\section{Complete Lean source}",
            "",
            r"Checked by \texttt{lake build} against Lean 4 with no Mathlib "
            r"dependency. The layer structures are those of Part III; the "
            r"closing sections are the \(\mathrm{Nat} \to \mathrm{Prop}\) "
            r"witness for Layer P and its axiom audit.",
            "",
            listing_block(
                LEAN,
                r"Deep embedding of L/R/S/O/P and the \(P\omega\) witness",
            ),
        ]
    )


def main() -> int:
    title_md, abstract_md, body_md = split_front_matter(SRC.read_text(encoding="utf-8"))

    title_tex = tidy(pandoc(title_md, shift=False)).strip()
    abstract_tex = tidy(pandoc(abstract_md, shift=False)).strip()

    stripped_body, blocks = extract_fences(body_md)
    body_tex = splice_fences(tidy(pandoc(stripped_body, shift=True)), blocks)

    document = "\n".join(
        [
            build_preamble(),
            build_title_page(title_tex, abstract_tex),
            "",
            r"\tableofcontents",
            r"\newpage",
            "",
            body_tex,
            "",
            build_appendix(),
            "",
            r"\end{document}",
            "",
        ]
    )
    OUT_TEX.write_text(document, encoding="utf-8")
    print(f"wrote {OUT_TEX.name} ({OUT_TEX.stat().st_size:,} bytes)")

    proc = subprocess.run(
        ["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", OUT_TEX.name],
        cwd=HERE,
        capture_output=True,
        check=False,
    )
    stdout = proc.stdout.decode("utf-8", errors="replace")
    if proc.returncode != 0 or not OUT_PDF.is_file():
        log = OUT_TEX.with_suffix(".log")
        sys.stderr.write(stdout[-2000:])
        if log.is_file():
            sys.stderr.write("\n--- tail of LaTeX log ---\n")
            sys.stderr.write("\n".join(log.read_text(errors="replace").splitlines()[-40:]))
        return 1

    pages = subprocess.run(
        ["pdfinfo", OUT_PDF.name], cwd=HERE, capture_output=True, text=True, check=False
    ).stdout
    n_pages = next((l.split()[1] for l in pages.splitlines() if l.startswith("Pages:")), "?")
    print(f"wrote {OUT_PDF.name} ({OUT_PDF.stat().st_size:,} bytes, {n_pages} pages)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
