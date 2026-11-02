---
id: unitary_shimura.petite_positivity_transfer
title: Transfer of Positivity on Petite Compact Types
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.distinguished_unitarity_criterion
- unitary_shimura.multiplicity_weyl_action
- unitary_shimura.petite_weyl_constituents
- unitary_shimura.associated_linear_group
- unitary_shimura.weyl_operator_comparison
- unitary_shimura.petite_intertwining_formula
- unitary_shimura.hermitian_quotient
- unitary_shimura.rank_one_weyl_operator
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 13.18, Corollary 13.19, Proposition 13.21, and Corollary
      13.22, pp. 740-741
generality:
  reviewed: true
  prompt: "Does positivity transfer require classical type or only the equality of Weyl constituents?"
  verdict: "Only equality of the specified Weyl constituents and the petite intertwining formula are required. The parameters remain real dominant and Hermitian."
tags:
- unitary-shimura
- abptv
---

# Transfer of Positivity on Petite Compact Types

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Proposition 13.18](https://doi.org/10.1090/S0894-0347-06-00530-3), [Corollary 13.19](https://doi.org/10.1090/S0894-0347-06-00530-3), [Proposition 13.21](https://doi.org/10.1090/S0894-0347-06-00530-3), and [Corollary 13.22](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 740-741. This entry collects the comparison and positivity implications used to transfer unitarity from the nonlinear group to the associated linear group.

Use the [[node:unitary_shimura.associated_linear_group|associated linear group]]
\(G^\sharp\), the comparison \(D^t=(d\Psi)^t\), and the
[[node:unitary_shimura.multiplicity_weyl_action|Weyl representations on compact multiplicity spaces]].
Write \(\Sigma_{\widetilde K}(\widetilde G,\widetilde\delta)\) for the
irreducible petite compact types containing \(\widetilde\delta\), and
\(\Sigma_W(\widetilde G,\widetilde\delta)\) for their irreducible Weyl
constituents. Use the analogous notation \(\Sigma_{K^\sharp}(G^\sharp,1)\)
and \(\Sigma_W(G^\sharp,1)\) for the linear group.

For a Hermitian distinguished factor, normalize its invariant form to be
positive on its pseudospherical compact type. The representation is
**positive on a set of compact types** if that form is positive
semidefinite on each corresponding isotypic component.

The normalized operators on petite multiplicity spaces are given by the
[[node:unitary_shimura.petite_intertwining_formula|petite intertwining formula]],
using the same chosen reduced expression for the Weyl element on both
sides of the comparison.

**Proposition ([ABPTV, Proposition 13.21](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Assume
\[
\Sigma_W(\widetilde G,\widetilde\delta)=\Sigma_W(G^\sharp,1).
\]
Let \(\nu\) be real dominant and satisfy \(w_0\nu=-\nu\), and put
\(\nu^\sharp=D^t\nu\). Then
\(J_{\widetilde G}(\widetilde\delta,\nu)\) is positive on
\(\Sigma_{\widetilde K}(\widetilde G,\widetilde\delta)\) if and only if
\(J_{G^\sharp}(1,\nu^\sharp)\) is positive on
\(\Sigma_{K^\sharp}(G^\sharp,1)\).

**Proof.** The Weyl equivariance of \(D^t\) gives
\(w_0\nu^\sharp=-\nu^\sharp\), and its positive coroot multipliers preserve
dominance. Thus both distinguished factors are Hermitian by the
[[node:unitary_shimura.distinguished_unitarity_criterion|long-intertwiner criterion]].
The petite intertwining formula and the
[[node:unitary_shimura.weyl_operator_comparison|comparison of Weyl operators]]
identify the operators defining the forms on a given irreducible Weyl
constituent. The comparison is through a unitary equivalence of finite
Weyl representations, which preserves positive semidefiniteness.

Every finite-dimensional complex representation of a finite group is a
direct sum of irreducible representations. The Weyl operators preserve
each such summand, and their restrictions depend only on the corresponding
Weyl representation. Hence positivity on all the compact multiplicity
spaces is equivalent to positivity on all their irreducible Weyl
constituents. The assumed equality of constituent sets gives the asserted
equivalence. The
[[node:unitary_shimura.hermitian_quotient|radical quotient comparison]]
identifies this condition with positivity on the corresponding isotypic
components of the distinguished factors, including singular parameters.
\(\square\)

**Remark.** This proposition transfers positivity on a specified family of
compact types. It does not assert that the family detects unitarity on
either group.
