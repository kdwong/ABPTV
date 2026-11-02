---
id: unitary_shimura.pseudospherical_extension
title: Extension of pseudospherical types to the compact group
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.root_rotation_structure
- unitary_shimura.pseudospherical_types
- unitary_shimura.pseudospherical_weyl_invariance
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, pp. 716-718
generality:
  reviewed: true
  prompt: Are all source restrictions retained, without claiming these geometric or analytic assertions follow from the spectral definitions?
  verdict: The original statement and its source proof discussion are retained; no Lean witness is supplied.
verification: {}
---

# Extension of pseudospherical types to the compact group

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Proposition 5.2](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 716-718. This is the paper's existence and uniqueness of the pseudospherical compact extension, with its restriction and multiplicity assertions.

**Proposition ([ABPTV, Proposition 5.2](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Suppose that $G$ is the split real form of a simple simply connected algebraic group and that $\widetilde G$ is its connected nontrivial double cover. Then every irreducible pseudospherical representation \(\widetilde\delta\) of \(\widetilde M\) extends to a unique irreducible pseudospherical representation \(\mu_0=\mu(\widetilde\delta)\) of \(\widetilde K\). Restriction and extension give mutually inverse bijections on isomorphism classes.

**Proof.** On an eigenspace of \(\widetilde\delta(\widetilde m_\alpha)\) with eigenvalue \(1\), \(i\), or \(-i\), the operator \(d\mu_0(Z_\alpha)\) is forced to have eigenvalue \(0\), \(i/2\), or \(-i/2\), respectively. Indeed, exponentiation gives the specified eigenvalue of \(\widetilde m_\alpha\), and the level bound excludes every other logarithm. The elements \(Z_\alpha\), with one root chosen from each pair \(\{\alpha,-\alpha\}\), span \(\mathfrak k\). This proves uniqueness.

Existence requires that these operators respect the Lie brackets and have the required periods. ABPTV verifies the bracket relations by restriction to the root subgroups of types \(A_1\times A_1\), \(A_2\), \(B_2\), and \(G_2\), using the explicit compact representations in Tables 1 and 2. The proof on pp. 717-718 then constructs a maximal torus from strongly orthogonal roots. On its covering product of circles, the prescribed half-integral weights exponentiate; the representation of \(\widetilde M\) shows that the kernel of this product map acts trivially. The representation therefore descends to the maximal torus and integrates to \(\widetilde K\). These rank-two and period calculations are the existence argument, rather than consequences of the eigenvalue prescription alone. \(\square\)

This remains a separate theorem goal. The written proof discussion does not constitute a completed Lean proof. Formalization of the spectral definitions does not establish this assertion.
