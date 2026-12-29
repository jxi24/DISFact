# Verify it yourself

You do not need to read the proof to check it. You need to read the statement, and let Lean check the rest.

## What Lean guarantees

A small program, the kernel, checks each logical step. If the build succeeds **and** the theorem depends only on Lean's three standard axioms, then the conclusion follows from the hypotheses. The second condition matters: an unfinished proof can be marked `sorry`, and the build still succeeds. The axiom list reveals it.

## Build

You need [elan](https://github.com/leanprover/elan), the Lean version manager, and about 10 GB of free disk space. The compiled Mathlib library is downloaded, not built.

```bash
git clone https://github.com/jxi24/DISFact.git
cd DISFact
lake exe cache get
lake build
```

## Check the axioms

Save this as `check.lean` in the project folder:

```lean
import DISFact

#check @DISFact.dis_factorization_oneLoop
#print axioms DISFact.dis_factorization_oneLoop
```

and run

```bash
lake env lean check.lean
```

The last line must list `propext`, `Classical.choice` and `Quot.sound`, and nothing else. If `sorryAx` appears, the proof has a gap. The repository contains the same test for a longer list of results in [`scripts/check_axioms.lean`](gh:scripts/check_axioms.lean).

## Read the statement

What remains for a human is to judge whether the statement says what it should. Read in this order:

1. [`DISFact/Main.lean`](gh:DISFact/Main.lean): the theorem.
2. [`DISFact/Renorm/Hypotheses.lean`](gh:DISFact/Renorm/Hypotheses.lean): H1 and H2.
3. [`DISFact/Graphs/FeynmanRules.lean`](gh:DISFact/Graphs/FeynmanRules.lean): the target and H3, the Feynman rules.
4. [`DISFact/Regions/Hypotheses.lean`](gh:DISFact/Regions/Hypotheses.lean): H4 and H5.
5. The definitions `F`, `pdf`, `coeff` and `conv`. Limits deserve attention: `F` and `pdf` are meaningful because H1 says that the limits exist.

To see the statement or the type of any other name, use `#check`; to see where it is defined, use the [glossary](glossary.md) or search the repository.

## Repeat the numerical checks

The coefficient comparison runs in about a second and needs Python with SciPy:

```bash
python3 scripts/coefficient_literature.py
```

Found a problem? Please [open an issue](https://github.com/jxi24/DISFact/issues). A wrong definition is the most valuable kind of report.
