---
id: unitary_shimura.strongly_orthogonal_rotations
title: Commutation of rotations for strongly orthogonal roots
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- root_data.strong_orthogonality
- unitary_shimura.semisimple_root_normalization
- unitary_shimura.pseudospherical_quarter_transport
- unitary_shimura.compact_rotation_product_periods
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, pp. 716-718
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.StronglyOrthogonalRotations
  declarations:
  - Langlands.RealCoveringGroups.sl2Hom_injective_of_ne_zero
  - Langlands.RealCoveringGroups.lie_eq_zero_of_stronglyOrthogonal_rootSpaces
  - Langlands.RealCoveringGroups.normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal
  - Langlands.RealCoveringGroups.map_sl2Diagonal_eq_lieGroupExp
  - Langlands.RealCoveringGroups.normalizedRootRotations_commute_of_stronglyOrthogonal
verification:
  alignment: pending
---

# Commutation of rotations for strongly orthogonal roots

Use [[node:root_data.strong_orthogonality|strong orthogonality of roots]]
in the sense of the root-data definition.

**Lemma.** Every nonzero real Lie homomorphism from
$`\mathfrak{sl}_2(\mathbb R)`$ is injective.

**Proof.** The images of the standard generators form an
$`\mathfrak{sl}_2`$-triple by the
[[node:unitary_shimura.semisimple_root_normalization|root normalization lemma]].
The three members of the triple are linearly independent because they
are nonzero eigenvectors of the bracket with the diagonal member,
with respective eigenvalues $`0,2,-2`$. Since the standard generators
form a basis, the homomorphism is injective. $`\square`$

**Lemma.** In a real semisimple Lie algebra with a split Cartan
subalgebra, let $`\alpha`$ and $`\beta`$ be strongly orthogonal roots.
Then each root space for $`\pm\alpha`$ commutes with each root space
for $`\pm\beta`$.

**Proof.** The bracket of vectors of weights $`\gamma,\eta`$ has
weight $`\gamma+\eta`$ if it is nonzero. For
$`\gamma\in\lbrace\alpha,-\alpha\rbrace`$ and $`\eta\in\lbrace\beta,-\beta\rbrace`$,
the sum is nonzero and is absent from the root system by strong
orthogonality. Hence the bracket is zero. $`\square`$

**Proposition.** Retain the hypotheses on the normalized semisimple root
family and the faithful smooth linear realization of $`G`$ in the
[[node:unitary_shimura.pseudospherical_quarter_transport|quarter-rotation comparison]].
Write $`\phi_\alpha`$ for the normalized rank-one Lie homomorphism,
$`f_\alpha`$ for its integration, and $`\gamma_\alpha`$ for the lifted compact
rotation. For strongly orthogonal roots $`\alpha`$ and $`\beta`$, write
$`Z_\alpha=\phi_\alpha(E-F)`$, where $`E,F,H`$ are the standard generators
of $`\mathfrak{sl}_2(\mathbb R)`$. Then

$$
[Z_\alpha,Z_\beta]=[Z_\alpha,\phi_\beta(H)]=0.
$$

For all $`s,t\in\mathbb R`$, the elements $`\gamma_\alpha(s)`$ and
$`\gamma_\beta(t)`$ commute. Moreover, $`f_\alpha(R(s))`$ and
$`f_\beta(A(t))`$ commute, where $`R`$ and $`A`$ are the rotation and positive
diagonal curves of the
[[node:unitary_shimura.compact_rotation_product_periods|period calculation]].

**Proof.** The vectors $`\phi_\alpha(E)`$ and $`\phi_\alpha(F)`$ lie in the
root spaces for $`\alpha`$ and $`-\alpha`$, respectively, and the analogous
assertion holds for $`\beta`$. The four brackets of a vector from the
first pair with a vector from the second pair vanish by the preceding
lemma. The root-string theorem gives
$`\alpha(\beta^\vee)=0`$. Since $`\phi_\beta(H)=\beta^\vee`$, the root
space equations show that both $`\phi_\alpha(E)`$ and $`\phi_\alpha(F)`$
commute with $`\phi_\beta(H)`$.

The projected rotation and diagonal curves are the one-parameter
subgroups with the indicated tangent generators. The bracket identities
give commutation of their exponentials in the faithful realization of
$`G`$. For fixed $`s`$, the curves $`t\mapsto\gamma_\beta(t)`$ and
$`t\mapsto\gamma_\alpha(s)\gamma_\beta(t)\gamma_\alpha(s)^{-1}`$ are lifts
of the same projected curve and agree at $`t=0`$. Uniqueness of lifts
gives the asserted commutation in the cover. $`\square`$
