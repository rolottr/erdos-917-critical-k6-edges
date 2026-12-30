# Erdős 917(ii) — Conditional edge bounds for six-critical graphs

**Partial result · v0.1.0**

Nicolas Fernando Martini <nmartini.dev@gmail.com>

[Erdős problem 917(ii)](https://www.erdosproblems.com/917) asks whether
$f_6(n)\sim n^2/4$. We prove two conditional upper bounds in Lean 4 and
reduce the conjecture to an upper bound outside those cases. **The unrestricted
upper bound remains open.** The finite computations are independent of the proofs.

## Statement and results

We follow [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjectures/ErdosProblems/917.lean#L46-L65).
A six-critical graph has chromatic number six, and deleting any vertex or
any edge lowers that number. This excludes isolated vertices, which the
edge-only formulation allows. The function `Erdos917.f 6 n` takes the supremum
in the natural numbers of the edge counts on `Fin n`, giving zero for an
empty family.

Let $G$ have $n$ vertices, maximum degree $\Delta$ and $e(G)$ unordered edges.
Write $e(X)$ for the number of edges within $X$.

* **Restricted sets.** For each $x\in R$, suppose some edge $xy$ with
  $y\notin R$ can be deleted so that a proper five-coloring uses at most two
  colors on $R\setminus\{x\}$. The coloring and the edge may depend on $x$.
  If $\Delta\le |R|+g$, then `Shore.restricted_bound` gives
  $4e(G)\le n^2+(2g+6)n$. A common neighborhood of an odd cycle is one
  example covered by `Shore.anchored_bound`.
* **Balanced matched parts.** Suppose $U,W,S$ partition the vertices,
  $|U|=|W|\ge3$, every edge between $U$ and $W$ is present and each of
  $U,W$ has a perfect matching. For any positive integer $L$,
  `Shore.matched_bound` gives

  $$4Le(G)\le Ln^2+4L(e(U)+e(W)+e(S))+8L|S|+8n(n+(L+3)^2).$$

  Thus taking $L$ of order $\sqrt n$ gives the quarter coefficient if all
  three internal counts are subquadratic. The Lean quantity `Shore.edges G X X`
  counts each internal edge twice.
* **Local estimates.** `Shore.degree_pivot`, `Shore.split_palette` and
  `Shore.pivot_cost` bound missing edges under additional matching,
  neighborhood and coloring hypotheses. [Proof notes](ARGUMENT.md) explain
  the role of noncut vertices in each argument.

The [reduction](reduction/proof.lean.in) uses the **Conrules** lower
construction. `Erdos917.construction_matches` identifies the two maxima by
reflexivity. `Erdos917.lower_all` gives $n^2+57\le 4f_6(n)+6n$ for $n\ge11$.
`Erdos917.upper_iff` equates the target with the eventual bound
$4e(G)\le(1+\varepsilon)n^2$ for every $\varepsilon>0$.
`Erdos917.reduced_iff` proves `Target917 ↔ Remaining`. In `Remaining` one
only has to treat graphs for which every applicable error term above exceeds
the allowed slack, with $g=\max(0,\Delta-|R|)$ and every positive $L$.
There is no proof here that these graphs satisfy the bound.

## Reproduce the checks

On Linux with elan, Git, Bash, GNU coreutils, Python 3.12 and g++ with
C++20 support, run the following from the repository root. Allow network
access for the pinned sources, Lean toolchain and Mathlib cache.

```sh
./verify.sh
```

1. Verify `SHA256SUMS`. [The generator](reduction/prepare.py) checks Git
   blob IDs before extracting the upstream criticality definitions, `f` and
   the exact type expression of [part (ii)](https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjectures/ErdosProblems/917.lean#L119-L121).
   It names the proposition `Erdos917.Target917`, omitting upstream attributes
   and theorem bodies. This checks an extracted statement. No full upstream
   import or independent statement comparison by a Lean comparator is claimed.
2. Build `Shore` and the generated `Reduction` from a clean local build
   directory on Lean and Mathlib v4.36.0. The dependency revisions are checked
   against `lake-manifest.json`. Run the toolchain's `leanchecker` separately
   for each module with one thread. Dependencies are trusted at their pins.
3. Run `#print axioms` on all 117 explicit named theorems and lemmas in
   these modules. Only `propext`, `Classical.choice` and `Quot.sound` are
   permitted. Module-style and deprecation warnings can appear on this toolchain.
4. Run [Gate-0](checks/README.md), including planted faults and an independent
   C++/Python comparison. To repeat only the finite tests, run `python3 checks/gate.py`.

For the structural bounds alone, `lake build Shore` needs no generated source.
The generator assembles `Reduction.lean` locally from the pinned files in
[PRIOR_WORK.md](PRIOR_WORK.md) and checks its SHA-256 digest. The generated
file is ignored by Git. This project distributes its own sources under
[Apache-2.0](LICENSE). The external sources retain their respective terms.
