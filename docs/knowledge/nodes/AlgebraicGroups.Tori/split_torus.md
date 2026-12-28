---
id: tori.split_torus
title: Split Torus
kind: definition
status: admitted
primary_topic: AlgebraicGroups.Tori
topics:
- AlgebraicGroups.Tori
uses:
- tori.algebraic_tori
- tori.torus_definition
lean:
  modules:
  - LanglandsLean.AlgebraicGroups.Tori.SplitTorus
  declarations:
  - Langlands.Tori.SplitTorus
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701; Definition 4.1, pp. 709-710
  - artifact: springer-linear-algebraic-groups
    locator: Section 13.2
    format: section
    note: Split tori and the triviality of the Galois action.
verification:
  definition: accepted
  proof: not_applicable
  alignment: pending
generality:
  reviewed: true
  prompt: "Is splitness characterized both by an isomorphism over k and by the Galois module?"
  verdict: "Yes. Both characterizations are recorded and their equivalence follows from the classification of tori by Galois lattices."
tags:
- torus
- split
- definition
- AlgebraicGroups.Tori
---

# Split Torus

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710. This is standard algebraic background for the split algebraic torus used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

A torus $`T`$ over $`k`$ is **split** if
$`T \cong \mathbb{G}_{m,k}^{\thinspace n}`$ over $`k`$ itself. Equivalently,
the $`\Theta`$-action on $`X^*(T)`$ (equivalently on $`X_*(T)`$) is
trivial; equivalently, every character of $`T_{k_s}`$ is defined over
$`k`$.

For a split torus the character and cocharacter lattices are plain
lattices $`\mathbb{Z}^n`$ with trivial Galois action, and
$`T(k) \cong (k^\times)^n`$; more canonically
$`T(k) = X_*(T) \otimes_{\mathbb{Z}} k^\times`$ via
$`\lambda \otimes x \mapsto \lambda(x)`$.

The earlier edition records the additional comparisons in [Torus.lean](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGroups/Tori/Torus.lean). The statements `IsSplitTorusAlgebra.isTorusAlgebra`, `isSplitTorusAlgebra_addMonoidAlgebra`, `isTorusAlgebra_addMonoidAlgebra` are unproved there.
