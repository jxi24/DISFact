---
title: Project status
---
# Project status

Live counts, read from the `main` branch and GitHub each hour. A count of proved lemmas says how much is written, not how much is left. What is left at one loop is described under [limits and open problems](scope.md).

<div class="facts" markdown="0">
<div><b class="k-ok" id="f-proved">…</b>proved lemmas</div>
<div><b class="k-def" id="f-def">…</b>definitions</div>
<div><b class="k-todo" id="f-sorry">…</b>statements without proof (<code>sorry</code>)</div>
<div><b class="k-pend" id="f-todo">…</b>definitions marked incomplete</div>
</div>
<p id="asof">Loading…</p>

## One-loop milestones

The [one-loop proof](https://github.com/jxi24/DISFact/pull/372) covers quark and antiquark channels under the stated hypotheses. The [gluon channel](scope.md#the-gluon-channel) is a separate milestone. Progress on its operator and graph calculations counts toward the totals below, even while those routines remain outside the main proof.

## By part of the proof

Each bar is one folder of the Lean code. Widths are shares of its items.

<div id="bars" markdown="0"></div>
<div class="legend" markdown="0"><span style="--c:var(--ok)">proved</span><span style="--c:var(--def)">definition</span><span style="--c:var(--todo)">without proof</span><span style="--c:var(--pend)">incomplete definition</span></div>

## Unfinished proofs and definitions

<div markdown="0"><table><thead><tr><th>Label</th><th>State</th><th>Note</th></tr></thead><tbody id="open"></tbody></table></div>

## Open blockers

<div markdown="0"><table><thead><tr><th>Label</th><th>Summary</th></tr></thead><tbody id="blk"></tbody></table></div>

## Open pull requests

<div markdown="0"><table><thead><tr><th>PR</th><th>Title</th><th>CI</th></tr></thead><tbody id="prs"></tbody></table></div>

## Recently merged

<div markdown="0"><table><thead><tr><th>PR</th><th>Title</th><th>Date</th></tr></thead><tbody id="merged"></tbody></table></div>

<script src="../assets/status.js"></script>
