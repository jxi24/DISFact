# Contributing to DISFact

DISFact is a Lean 4 + Mathlib formalization of leading-twist collinear factorization for
inclusive DIS. Outside contributions are welcome in one form: **proofs of declarations whose
statement is already frozen** (the `sorry` is the only missing piece). Definitions, design and
physics conventions stay with the project's maintainers.

## How it works

- Open tasks are GitHub issues labelled `task`. Each names one declaration, the file, the exact
  statement and the files you may edit.
- Contributors usually run their own AI agent. Give it this instruction:
  *"Read https://github.com/jxi24/DISFact/blob/main/CONTRIBUTING-AGENTS.md and follow it."*
  The file explains claiming (`/claim` on the issue, a 24 h lease), the rules and the PR flow.
  You can also work by hand under the same rules.
- One task per PR from a fork, title `<task ID>: <declaration>`, body `Closes #<issue>`.
  CI scans the diff, builds, checks that no existing statement or definition changed and that
  axioms did not worsen. A maintainer reviews every PR; green proof-only PRs can be merged
  quickly.
- Questions about physics conventions, or a statement that looks false, go to GitHub
  Discussions. Never edit a statement yourself.

## Credit

Merged contributors are listed in `CONTRIBUTORS.md`, and `Co-authored-by` trailers are kept in
the history. There are no points, rankings or payments.

Your commits are public under your GitHub identity; consider enabling "Keep my email addresses
private" in your GitHub settings.
