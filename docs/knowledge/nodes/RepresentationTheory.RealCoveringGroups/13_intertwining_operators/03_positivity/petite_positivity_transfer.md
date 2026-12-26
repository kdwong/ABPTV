---
id: unitary_shimura.petite_positivity_transfer
title: Transfer of Positivity on Petite Compact Types
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.distinguished_unitarity_criterion
- unitary_shimura.unitarity_detection
- unitary_shimura.petite_type_sets
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.normalizer_type_correspondence
- unitary_shimura.weyl_operator_comparison
- unitary_shimura.petite_intertwining_formula
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperatorPositivity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetitePositivityTransfer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPetitePositivityTransfer
  declarations:
  - Langlands.RealCoveringGroups.weylWordOperator_intertwining
  - Langlands.RealCoveringGroups.nonnegative_of_irreducible_embeddings
  - Langlands.RealCoveringGroups.ordinary_intertwiner_intertwining
  - Langlands.RealCoveringGroups.ordinary_nonnegative_iff_of_constituents
  - Langlands.RealCoveringGroups.petiteWeylConstituents_occurrence_iff
  - Langlands.RealCoveringGroups.petite_positivity_transfer
  - Langlands.RealCoveringGroups.petiteWeylConstituents_eq_imp_occurrence_iff
  - Langlands.RealCoveringGroups.original_petite_positivity_transfer
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 13.21, p. 741
generality:
  reviewed: true
  prompt: Does equality of constituent sets suffice without equality of multiplicities?
  verdict: Yes. Semisimplicity and naturality prove positivity transfer without an isometric identification. Zero eigenvalues and common removable values are included. Theorem 13.10 and (13.12) are explicitly accepted hypotheses.
tags:
- unitary-shimura
- abptv
---

# Transfer of Positivity on Petite Compact Types

**Accepted hypotheses.** [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) is assumed without a Lean proof, as
authorized by the owner on 20 November 2026. The assumption includes the
identification of the normalized invariant form on the distinguished
constituent with the form induced by the ordinary long intertwiner,
also at reducibility parameters. Equation (13.12), the factorization of
normalized standard intertwiners, retains the accepted status used for
[[result:13.19]]. Neither assertion is introduced as a custom axiom.

Use the associated linear group \(G^\ell\) and the parameter comparison
\(D^t=(d\Psi)^t\) of [[result:7.1]]. Identify the two Weyl groups through
the prescribed isomorphism. For each petite compact representation \(\mu\)
containing the inducing type, let
\[
E_\mu=\operatorname{Hom}_{\widetilde M}(V_\mu,V_{\mu_0}).
\]
Its Weyl representation is the existing representation of [[node:unitary_shimura.compact_multiplicity_weyl_action|Definition 10.5]].
The positive definite compact-invariant forms induce the positive
definite form on \(E_\mu\). The sets \(\Sigma_{\widetilde K}\),
\(\Sigma_{K^\ell}\), and \(\Sigma_W\) are those of [Definition 10.7](https://doi.org/10.1090/S0894-0347-06-00530-3).
Nonnegativity on a compact family means nonnegativity of the normalized
invariant form on every corresponding isotypic subspace, as in
[[result:13.11]].
The invariant Hermitian forms are normalized to be positive definite on
the distinguished pseudospherical compact types. An ordinary value of a
meromorphic family means the value of a specified holomorphic representative
at a point where that representative is defined.

**Lemma.** Let \(W\) be finite. On each member of two families of
finite-dimensional complex \(W\)-representations, prescribe a symmetric
operator. Suppose every equivariant linear map within or between the
families intertwines their operators. If the families have the same sets
of irreducible constituents, their operators are simultaneously positive
semidefinite.

**Proof.** Suppose the second family has nonnegative operators, and fix a
member \(E\) of the first family. For each irreducible subrepresentation
\(S\subset E\), choose an equivariant projection \(p:E\to S\) by
Maschke's theorem. Naturality for the projection followed by inclusion
shows that \(T_E\) preserves \(S\). Equality of constituent sets gives an
injective equivariant map \(f:S\to F\) for some member \(F\) of the
second family. Naturality for \(fp\) gives \(fT_S=T_Ff\).

If \(a<0\) and \(T_Sv=av\), then
\(0\leq\langle fv,T_Ffv\rangle=a\lVert fv\rVert^2\). Thus \(fv=0\),
and injectivity gives \(v=0\). Consequently \(T_S-a\) is bijective.
Every irreducible subrepresentation therefore lies in the range of
\(T_E-a\). Such subrepresentations span \(E\), so \(T_E-a\) is
surjective and hence injective. Thus \(T_E\) has no negative eigenvalue.
The spectral theorem proves positive semidefiniteness. Interchanging
the families proves the converse. \(\square\)

**Proposition 13.21, under the accepted hypotheses.** Suppose
\[
\Sigma_W(\widetilde G,\widetilde\delta)=\Sigma_W(G^\ell,1).
\]
Let \(\nu\) be real dominant and Hermitian, and put
\(\nu^\ell=D^t\nu\). Then \(J(\widetilde\delta,\nu)\) is nonnegative
on \(\Sigma_{\widetilde K}(\widetilde G,\widetilde\delta)\) if and
only if \(J(\nu^\ell)\) is nonnegative on
\(\Sigma_{K^\ell}(G^\ell,1)\).

**Proof.** Apply the proved covering and linear cases of [[result:13.19]]
to the original compact multiplicity spaces, using the same reduced
expression of the long Weyl element. Membership in the original petite
family supplies the level bounds required by those theorems.
[[result:13.7]] identifies their Weyl products under the prescribed
parameter comparison. An equivariant map commutes with each simple
factor, because that factor is a linear combination of the identity
and a Weyl action. It therefore commutes with their ordered product.

The intertwining identities extend to every common ordinary value.
Indeed, on \(t\mapsto t\nu\) every denominator is \(1+ta\), hence
nonzero on a punctured neighborhood of \(t=1\). Apply any linear
functional to the identity and pass to the limit at one. Continuity
and uniqueness of limits prove the identity at the ordinary value.
Linear functionals separate the finite-dimensional spaces.

By the assumed [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) the ordinary long operators are symmetric,
and their nonnegativity is precisely nonnegativity of the normalized
forms on the corresponding compact isotypic components of the
distinguished constituents. Apply the lemma to these operators.
Zero eigenvalues are allowed throughout, including at reducibility
parameters. This completes the proof. \(\square\)

The original compact multiplicities and the existing constituent sets
occur literally in `original_petite_positivity_transfer`. Its proof
explicitly calls `compact_petite_intertwiner_product` and
`linear_petite_intertwiner_product`, the formalized results of 13.19.
The hypotheses `h13_10` and `h13_10'` state the accepted form
identifications. The hypotheses `hfactor` and `hfactor'` state (13.12).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/03_positivity/petite_positivity_transfer.md) includes supplementary proofs for this entry.
