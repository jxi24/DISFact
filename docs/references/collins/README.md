# Collins, *Foundations of Perturbative QCD*

John Collins, *Foundations of Perturbative QCD*, Cambridge University Press 2011, reissued as Open Access 2023.
© John Collins 2011, 2023. DOI [10.1017/9781009401845](https://doi.org/10.1017/9781009401845).

**Licence:** [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0). `collins-foundations-pqcd.pdf` is the unmodified file
from the publisher. Keep it that way: do not edit it, do not commit modified versions or extracts, no commercial use. A few figures belong to third parties (see
their captions). This licence covers the book only, not the rest of this repository.

## Rule: ask Collins first (project lead, 2026-12-28)

For a question of physics or convention:
1. Look in `NOTES/questions/INDEX.md` and `NOTES/blockers/INDEX.md`. **A decision of the project lead stands, also where it differs from Collins.**
2. Look in Collins (below). If he answers it, follow him and record it with section and equation number in `NOTES/questions/<ID>.md` or in the docstring.
   Check that his conventions are ours before copying a formula (table at the end).
3. Ask the project lead only if Collins leaves it open, contradicts our definitions, or the answer changes a hypothesis, a main theorem or an approved
   definition. That always needs the project lead, also when Collins is clear. Quote what Collins says and where.

## How to read it cheaply

`scripts/collins.sh` (needs `pdftotext`) works on a local text copy that is not committed:

    scripts/collins.sh grep "K gluon"      # hits with printed page numbers
    scripts/collins.sh eq 11.20            # pages where equation (11.20) is set
    scripts/collins.sh page 412 [413]      # text of printed pages

Printed page = PDF page − 15. Formulas are garbled in the text: for signs, factors, hats and tildes look at the page itself
(PDF page = printed page + 15). Never read the whole book.

## Where to look

| Topic | Section (printed page) | Equations used here |
|---|---|---|
| Renormalization, counterterms, `Z` factors | 3.2, 3.3 (39, 45) | (3.10) `X`; (3.23) `Z₂`; (3.25) `Z₃`; (3.26) `Z̃` |
| Leading regions, power counting | 5.7–5.10 (130–148) | |
| Glauber region: when it is pinched | 5.11 (156) | |
| Parton densities as operators, their Feynman rules | 6.3, 6.10 (174, 201) | (6.31) quark, (6.33) antiquark |
| Light-front quantization | 6.6, 7.2–7.4 (180, 217–227) | |
| Gauge-invariant parton densities, Wilson lines | 7.5, 7.6 (229, 235) | (7.40), (7.41) quark; (7.43), (7.44) gluon; (7.52) gluon vertex |
| Factorization for DIS, ladder method | 8.1, 8.2, 8.9, 8.10 (243, 245, 271, 276) | (8.67) irreducible kernel; (8.83) structure functions |
| Renormalization of parton densities, DGLAP | 8.3, 8.4 (251, 261) | (8.11) |
| One-loop kernels in QCD | 9.4 (286) | (9.11) quark; (9.24), (9.25) gluon |
| One-loop DIS coefficients | 9.6, 9.7, 9.9 (295, 296, 301) | (9.47), (9.52) |
| Higher-order corrections, summary | 9.12 (309) | |
| Subtraction method, region approximators | 10.1, 10.4, 10.6, 10.7 (314, 323, 345, 351) | |
| Regions and factorization for DIS in QCD | 11.2, 11.3 (399, 404) | (11.5) K gluon; (11.12)–(11.17) operator argument |
| Gauge-variant operators, Ward identities | 11.3, 11.4, 11.9 (404, 411, 416) | (11.18), (11.20), (11.23) |
| Drell–Yan, Glauber cancellation | 14.2–14.4 (542–553) | |
| Conventions: vectors, Dirac matrices, group theory, dimensional regularization, plus distributions | App. A.4–A.15 (584–591) | |

## Our conventions that need care when comparing

| Item | Where it is fixed |
|---|---|
| `F̂₂` carries `1/z`, `C₂` is the structure function over `z` | B120, Collins (8.83) |
| Regions, target legs and which graphs count (Q-TLEG) | `NOTES/questions/Q-TLEG.md`, Collins (8.67) |
| Gluon operator with one endpoint `ξP⁺` | B144, Collins (7.52) |
| `S_ε`, MS-bar, bare coupling | Q3, Q8, B20 |
| Vertices all-outgoing, UFO rules; every vertex right of the cut is minus the left one | Q-UFO, B148 |
