---
id: unitary_shimura.associated_cartan_differential
title: The Differential of the Associated Cartan Map
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.associated_linear_group
  - unitary_shimura.associated_root_datum_and_cartan_image
  - tori.cocharacter_differential
  - unitary_shimura.imaginary_parameter_centralizer
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanDifferential
  declarations:
    - Langlands.RealCoveringGroups.cocharacterTangent
    - Langlands.RealCoveringGroups.cartanMapDifferential
    - Langlands.RealCoveringGroups.cartanParameterPullback
    - Langlands.RealCoveringGroups.exists_cartanParameterPullback_equiv
    - Langlands.RealCoveringGroups.im_cartanParameterPullback_eq_zero_iff
    - Langlands.RealCoveringGroups.associatedCartanDifferential_retained
    - Langlands.RealCoveringGroups.associatedCartanDifferential_dual
    - Langlands.RealCoveringGroups.exists_associatedCartanDifferential_equiv_retained
    - Langlands.RealCoveringGroups.exists_associatedCartanDifferential_equiv_dual
    - Langlands.RealCoveringGroups.characterDifferential
    - Langlands.RealCoveringGroups.characterDifferential_comp_eq_of_pow
    - Langlands.RealCoveringGroups.map_characterDifferential_kernels_of_pow
    - Langlands.RealCoveringGroups.purelyImaginary_cartanParameterPullback_on_rootKernels_iff
    - Langlands.RealCoveringGroups.map_corootTangent_span_of_scale
    - Langlands.RealCoveringGroups.associatedRootCharacter_pullback_retained
    - Langlands.RealCoveringGroups.associatedRootCharacter_pullback_dual
    - Langlands.RealCoveringGroups.associatedRootKernels_map_retained
    - Langlands.RealCoveringGroups.associatedRootKernels_map_dual
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 6.3 and Conjecture 7.1, pp. 720 and 723
tags:
  - unitary-shimura
  - abptv
---

# The Differential of the Associated Cartan Map

Let \(A^\sharp\) and \(A\) be the split tori of the associated and original
root datum realizations in [[node:unitary_shimura.associated_linear_group]].
Write \(\Psi:A^\sharp\to A\) for the algebraic torus homomorphism specified
on cocharacters by the lattice map of
[[node:unitary_shimura.associated_root_datum_and_cartan_image]]. For an
algebraic cocharacter \(c\), write \(H_c\) for the image of \(1\) under
the differential at \(1\) of \(c:\mathbb R^\times\to A(\mathbb R)\).

**Proposition.** Let \(c^\sharp_\alpha\) and \(c_\alpha\) be the
corresponding algebraic coroots. Then
\[
 d\Psi(H_{c^\sharp_\alpha})=m_\alpha H_{c_\alpha},
\]
where \(m_\alpha=2\) for the retained root datum and
\(m_\alpha=2\|\alpha\|^2/\|\alpha_{\mathrm{long}}\|^2\) for the dual root
datum. In the dual case, \(m_\alpha\) belongs to \(\{1,2\}\).
Consequently, for every complex-valued real-linear functional \(\nu\) on
\(\operatorname{Lie}(A(\mathbb R))\), the imaginary part of \(\nu\circ d\Psi\)
vanishes at \(H_{c^\sharp_\alpha}\) if and only if the imaginary part of
\(\nu\) vanishes at \(H_{c_\alpha}\).

**Proof.** The chain rule gives \(d\Psi(H_c)=H_{\Psi\circ c}\).
The cocharacter prescribed for \(\Psi\circ c^\sharp_\alpha\) is
\(m_\alpha c_\alpha\) by the coroot formula for the associated lattice map.
The cocharacter of a sum of lattice vectors is the pointwise product of
their cocharacters. Indeed, composing with a character gives the power
of the multiplicative coordinate with exponent the sum of the two
pairings, and characters separate morphisms into a split torus.
Differentiation of multiplication at \((1,1)\) adds the tangent vectors.
Thus \(H_{m_\alpha c_\alpha}=m_\alpha H_{c_\alpha}\). Applying \(\nu\)
and taking imaginary parts gives the claimed equivalence since
\(m_\alpha\ne0\). \(\square\)

**Proposition.** The differential \(d\Psi\) is an isomorphism of real
vector spaces. Its transpose is an isomorphism of the spaces of complex-valued
parameters.

**Proof.** Let \(K\) be the original coroot lattice and let \(L\) be the
associated cocharacter lattice. The lattice homomorphism \(\psi:L\to K\)
is injective because its rational extension is invertible. For every original
coroot \(c\), the associated coroot maps to \(c\) or \(2c\), so \(2c\) lies in
the image of \(\psi\). As the coroots generate \(K\), it follows that
\(2K\subseteq\psi(L)\). The rule \(k\mapsto\psi^{-1}(2k)\) defines a lattice
homomorphism \(K\to L\) and hence a homomorphism \(\Phi:A\to A^\sharp\).
On both lattices the corresponding composites are multiplication by two.
Algebraic torus homomorphisms between the specified realizations are determined
by their cocharacters. Indeed, two such homomorphisms with the same cocharacter
map pull each character back to characters with identical pairings against
every cocharacter. The pairing is perfect and the characters separate morphisms
into the target. Therefore the composites of \(\Phi\) and \(\Psi\) are the
squaring endomorphisms. Their differentials are twice the respective identity
maps. The chain rule gives \((d\Psi)^{-1}=\tfrac12d\Phi\), and precomposition
by \((d\Psi)^{-1}\) gives the inverse of the transpose. \(\square\)

**Proposition.** If \(\chi_\alpha\) and \(\chi^\sharp_\alpha\) denote the
corresponding algebraic root characters, then
\(\chi_\alpha\circ\Psi=(\chi^\sharp_\alpha)^{m_\alpha}\), with the same
integer \(m_\alpha\) as in the coroot formula. In particular,
\((d\chi_\alpha)\circ d\Psi=m_\alpha\,d\chi^\sharp_\alpha\).

**Proof.** Pair the pulled-back character with each cocharacter of
\(A^\sharp\). In the retained case the lattice map is twice the identity.
In the dual case, symmetry of the pairing \((x,y)\mapsto\langle x,\Gamma y\rangle\)
and the identity \(\Gamma\alpha=\tfrac{m_\alpha}{2}\alpha^\vee\) give
\(\langle\alpha,2\Gamma y\rangle=m_\alpha\langle y,\alpha^\vee\rangle\).
Perfectness of the pairing gives the character identity. The differential
of the power map on \(\mathbb R^\times\) at the identity multiplies by
\(m_\alpha\), which gives the second formula. For any subset of roots, the
invertible differential therefore identifies the two common kernels.
Consequently, the real part of a parameter vanishes on one common kernel
if and only if the real part of its pullback vanishes on the other.
The differential also identifies the corresponding coroot spans, since
each coroot tangent is carried to a nonzero scalar multiple of its
counterpart. \(\square\)
