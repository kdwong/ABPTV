---
id: unitary_shimura.compact_cartan_root_spaces
title: Ordinary root spaces of the represented compact Cartan
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_cartan_pullback
  - unitary_shimura.highest_weight_spectral_comparison
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanRootSpaces
  declarations:
    - Langlands.RealCoveringGroups.isSemisimple_ad_of_injective_into_cartan
    - Langlands.RealCoveringGroups.rootSpace_eq_weightSpace_of_injective_into_cartan
    - Langlands.RealCoveringGroups.rootSpace_complexified_comap_eq_weightSpace
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary root spaces of the represented compact Cartan

Let \(\mathfrak u\) and \(\mathfrak g\) be complex Lie algebras, with
\(\mathfrak g\) finite-dimensional and with nondegenerate Killing form.
Let \(\mathfrak b\subseteq\mathfrak g\) be a Cartan subalgebra, and let
\(d:\mathfrak u\to\mathfrak g\) be an injective Lie homomorphism.

**Lemma.** For every \(X\in\mathfrak u\) with \(dX\in\mathfrak b\),
the endomorphism \(\operatorname{ad}X\) of \(\mathfrak u\) is semisimple.

**Proof.** The ambient Cartan theorem makes
\(\operatorname{ad}(dX)\) semisimple. Its invariant subspace
\(d(\mathfrak u)\) therefore has semisimple restricted action.
The injective homomorphism identifies this restriction with
\(\operatorname{ad}X\), proving the assertion. \(\square\)

For a nilpotent subalgebra \(\mathfrak h\subseteq\mathfrak u\) and
a function \(\alpha:\mathfrak h\to\mathbb C\), write
\(\mathfrak u^{\mathrm{gen}}_\alpha\) for the simultaneous generalized
adjoint weight space. Its vectors \(Y\) satisfy, for each
\(H\in\mathfrak h\),
\[
(\operatorname{ad}H-\alpha(H)\operatorname{id})^nY=0
\quad\text{for some integer }n\geq0.
\]
Write \(\mathfrak u_\alpha\) for the ordinary weight space, whose
vectors satisfy \([H,Y]=\alpha(H)Y\) for every \(H\in\mathfrak h\).

**Proposition.** If \(d(\mathfrak h)\subseteq\mathfrak b\), then
\[
\mathfrak u^{\mathrm{gen}}_\alpha=\mathfrak u_\alpha
\qquad(\alpha:\mathfrak h\to\mathbb C).
\]

**Proof.** By the lemma, every \(\operatorname{ad}H\), for
\(H\in\mathfrak h\), is semisimple. Its maximal generalized
\(\alpha(H)\)-eigenspace equals its ordinary eigenspace.
Intersecting these equalities over \(H\in\mathfrak h\) gives the
assertion. \(\square\)

**Corollary.** Let \(d:\mathfrak u\to\mathfrak g\) instead be an
injective homomorphism of real Lie algebras, where \(\mathfrak g\) is
finite-dimensional and has nondegenerate Killing form. Let
\(\mathfrak b\subseteq\mathfrak g\) be a real Cartan subalgebra.
Then the generalized adjoint root spaces relative to
\((d^{-1}\mathfrak b)_{\mathbb C}\) in \(\mathfrak u_{\mathbb C}\)
are their ordinary weight spaces.

**Proof.** Complexification preserves the nondegenerate Killing form,
the Cartan property, and injectivity of \(d\). The actual complexified
map carries \((d^{-1}\mathfrak b)_{\mathbb C}\) into
\(\mathfrak b_{\mathbb C}\). The inverse image is nilpotent because
it embeds into \(\mathfrak b\), and its complexification is nilpotent.
The proposition applies to these original complexified maps and
subalgebras. \(\square\)
