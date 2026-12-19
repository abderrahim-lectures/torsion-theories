# Torsion Theories — An Undergraduate Rewrite

![Front cover](https://github.com/abderrahim-lectures/torsion-theories/raw/main/paper/cover/cover.png)

**An undergraduate rewrite of Jonathan S. Golan's *Torsion Theories* (Pitman Monographs 29, Longman, 1986), in the style and rigor of Rotman's *An Introduction to Homological Algebra*, with a Lean 4 companion.**

Author: Abderrahim Adrabi, Faculty of Sciences and Faculty of Educational Sciences, Mohammed V University in Rabat, Morocco.  
Current version: **v0.7**.  
PDF: [`Torsion-Theories-An-Undergraduate-Rewrite.pdf`](https://github.com/abderrahim-lectures/torsion-theories/blob/main/pdf/Torsion-Theories-An-Undergraduate-Rewrite.pdf)

Supported by [Open Math OS](https://www.openmathmodel.org/).

## The idea of the book

Golan's *Torsion Theories* is the standard monograph on torsion theories and torsion pairs over rings, and it is written for the specialist. This rewrite keeps Golan's nine parts, sixty-one chapters, statements, examples and notation, and adds the step-by-step explanation of Rotman's textbook: every definition is explained, every proof is written out, and every part has exercises with selected answers. The book is in clear B2 US English.

Each Lean block is captioned as a Lean definition, example or proof, starts with a comment naming its kind, carries its imports and opens so it compiles on its own, and has line numbers and comments. Results not yet formalized are listed in the formalization debt of the research workspace.

## Repository layout

| Path | Content |
|---|---|
| [`paper`](https://github.com/abderrahim-lectures/torsion-theories/tree/main/paper) | LaTeX source: [`book.tex`](https://github.com/abderrahim-lectures/torsion-theories/blob/main/paper/book.tex), [`chapters`](https://github.com/abderrahim-lectures/torsion-theories/tree/main/paper/chapters), [`style/bookstyle.sty`](https://github.com/abderrahim-lectures/torsion-theories/blob/main/paper/style/bookstyle.sty), [`cover`](https://github.com/abderrahim-lectures/torsion-theories/tree/main/paper/cover) (three.js + KaTeX front and back covers), [`build.sh`](https://github.com/abderrahim-lectures/torsion-theories/blob/main/paper/build.sh) |
| [`pdf`](https://github.com/abderrahim-lectures/torsion-theories/tree/main/pdf) | the [PDF of the current version](https://github.com/abderrahim-lectures/torsion-theories/blob/main/pdf/Torsion-Theories-An-Undergraduate-Rewrite.pdf) |
| [`lean`](https://github.com/abderrahim-lectures/torsion-theories/tree/main/lean) | Lean 4 companion: `TorsionBook/Chapter1..61/Basic.lean` |
| [`CORRECTIONS.md`](https://github.com/abderrahim-lectures/torsion-theories/blob/main/CORRECTIONS.md) | corrections to Golan's original text |
| [`CONTRIBUTING.md`](https://github.com/abderrahim-lectures/torsion-theories/blob/main/CONTRIBUTING.md) | how to report errors and contribute |
| [`LICENSE`](https://github.com/abderrahim-lectures/torsion-theories/blob/main/LICENSE), [`LICENSE-CODE`](https://github.com/abderrahim-lectures/torsion-theories/blob/main/LICENSE-CODE) | CC BY-SA 4.0 text, Apache-2.0 code |

## Building

**PDF.** In [`paper`](https://github.com/abderrahim-lectures/torsion-theories/tree/main/paper):

```
git clone https://github.com/abderrahim-lectures/torsion-theories.git
cd torsion-theories/paper
bash build.sh
```

It needs LuaLaTeX, Chrome/Chromium with WebGL for the covers, and `pdfunite`.

**Lean.** In [`lean`](https://github.com/abderrahim-lectures/torsion-theories/tree/main/lean): `lake build` (Lean 4 v4.36.0 with Mathlib v4.36.0; `lake-manifest.json` pins the revisions).

## Citing this book

```bibtex
@book{AdrabiTorsionTheories,
  author    = {Adrabi, Abderrahim},
  title     = {Torsion Theories: An Undergraduate Rewrite},
  publisher = {GitHub},
  year      = {2026},
  version   = {v0.7},
  url       = {https://github.com/abderrahim-lectures/torsion-theories}
}
```

## License

The book text, figures and covers are licensed under CC BY-SA 4.0; see [`LICENSE`](https://github.com/abderrahim-lectures/torsion-theories/blob/main/LICENSE). The Lean companion code and scripts are licensed under Apache-2.0; see [`LICENSE-CODE`](https://github.com/abderrahim-lectures/torsion-theories/blob/main/LICENSE-CODE). This is an independent rewrite, not affiliated with or endorsed by the publisher; Golan's original book remains under its copyright.

## Change log

- **v0.7** (2026-12-17): complete notation chapter (Conventions, Core symbols, Standard categories, Lean symbols tables covering every leancode symbol)
- **v0.3** (2026-12-17): original dark teal/gold lattice cover and back cover; archaic words modernized; cover-uniqueness and archaic-word checks
- **v0.2** (2026-12-16): all 61 chapters in nine parts, 201 self-contained Lean blocks (324 declarations), 823-page PDF with front and back covers, 0 overfull boxes, 0 undefined references
- **v0.1** (2026-12-16): scaffold, plan with 61-chapter map, front matter, covers, Lean package
