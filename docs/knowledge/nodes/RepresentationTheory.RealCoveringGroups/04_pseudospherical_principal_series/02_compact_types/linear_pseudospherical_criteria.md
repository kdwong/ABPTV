---
id: unitary_shimura.linear_pseudospherical_criteria
title: Linear compact types and finite-index unitarity criteria
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_type_level
  - unitary_shimura.periodic_compact_spectrum
  - unitary_shimura.compact_rotation_generation
  - unitary_shimura.cartan_fixed_differential
  - unitary_shimura.invariant_hermitian_forms
  - unitary_shimura.joint_action_algebra
  - unitary_shimura.normalized_principal_series
  - unitary_shimura.compact_adjoint_conjugacy
  - unitary_shimura.compact_cover_connectedness
  - unitary_shimura.root_endpoint_and_weyl_comparisons
  - unitary_shimura.self_centralizing_compact_root_span
  - unitary_shimura.compact_rotation_product_periods
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPseudosphericalTypes
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanComponents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearCartanEndpointGeneration
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearCartanEndpoints
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearPseudosphericalTypes
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteIndexUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteIndexSemisimplicity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupInductionRestriction
  declarations:
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_half_iff_trivial_on_identityComponent
    - Langlands.RealCoveringGroups.exists_compactIdentity_lieAdjoint_mem_of_splitCartan
    - Langlands.RealCoveringGroups.exists_compactIdentity_mul_lieAdjoint_preserves_cartan
    - Langlands.RealCoveringGroups.exists_compactCartan_mem_connectedComponent_of_normalizer_generators
    - Langlands.RealCoveringGroups.exists_original_compactCartan_mem_connectedComponent
    - Langlands.RealCoveringGroups.exists_identityComponent_mul_preimage_of_coveringMap
    - Langlands.RealCoveringGroups.mem_linearRootEndpointSubgroup_of_cartan_sign
    - Langlands.RealCoveringGroups.original_compactCartan_connectedComponent_eq_coroot_endpoints
    - Langlands.RealCoveringGroups.original_linear_pseudospherical_types
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_half_iff_of_span
    - Langlands.RealCoveringGroups.existsUnique_character_comp_iff_trivial_on_generators
    - Langlands.RealCoveringGroups.existsUnique_character_comp_iff_no_neg_one
    - Langlands.RealCoveringGroups.existsUnique_componentCharacter_of_irreducible
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_half_iff_trivial_on_fixedCompactIdentityComponent
    - Langlands.RealCoveringGroups.isUnitarizable_of_finiteIndex_equivariant_map
    - Langlands.RealCoveringGroups.isUnitarizable_iff_of_finiteIndex_equivariant_summand
    - Langlands.RealCoveringGroups.isUnitarizable_comp_iff_of_surjective
    - Langlands.RealCoveringGroups.isUnitarizable_iff_of_finiteIndex_invariant_subspace
    - Langlands.RealCoveringGroups.isSemisimpleModule_of_finiteIndex_normalizing_action
    - Langlands.RealCoveringGroups.exists_finite_simple_decomposition_of_finiteIndex
    - Langlands.RealCoveringGroups.isSimpleModule_jointAction_of_normal_finiteIndex_of_finrank_invariants_eq_one
    - Langlands.RealCoveringGroups.normalizedInducingRepresentation_comp_of_trivial_cartan
    - Langlands.RealCoveringGroups.mem_kFiniteVectors_comp_subtype_iff
    - Langlands.RealCoveringGroups.finiteIndex_comap_openSubgroup
    - Langlands.RealCoveringGroups.bijective_homLieDifferential_openSubgroup
    - Langlands.RealCoveringGroups.exists_equiv_smoothFiniteCoinduced_openSubgroup
    - Langlands.RealCoveringGroups.exists_equiv_differentiatedInduction_openSubgroup
    - Langlands.RealCoveringGroups.exists_equiv_normalizedPrincipalSeries_openSubgroup
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Lemmas 4.19–4.20, pp. 714–715
---

# Linear compact types and finite-index unitarity criteria

**Lemma.** Let \(G\) be a real Lie group with a faithful smooth matrix
realization in which the involution \(\theta\) acts by inverse transpose.
Suppose its fixed subgroup \(K\) is compact. Let \(\mathfrak a\) be a
subalgebra of \(\operatorname{Lie}(G)\) negated by the differential of
\(\theta\), and suppose \(\mathfrak a\) is the centralizer of some
\(H\in\mathfrak a\). For every vector \(X\) negated by the differential
of \(\theta\), there exists \(u\in K^0\) with
\(\operatorname{Ad}(u)X\in\mathfrak a\).

**Proof.** The trace pairing in the given realization is invariant
and negative definite on \(\operatorname{Lie}(K)\), whose matrices
are skew-symmetric. Apply the
[[node:unitary_shimura.compact_adjoint_conjugacy|compact conjugacy proposition]]
to \(H\) and \(X\) over \(K^0\). It gives \(u\in K^0\) for which
\([H,\operatorname{Ad}(u)X]=0\). The centralizer hypothesis gives the
assertion. \(\square\)

**Proposition.** Let \(H=\mathbf H(\mathbb R)\), where \(\mathbf H\)
is a connected split reductive real algebraic group. Let \(\theta\)
be a Cartan involution with compact fixed subgroup \(K_H\), and let
\(A_H\) be the original split Cartan on which \(\theta\) acts by
inversion. Put \(M_H=K_H\cap A_H\). With the normalized root rotations,
every component of \(H\) meets \(M_H\). Consequently \(M_H\to H/H^0\)
is surjective and \(H/H^0\) is finite abelian. The kernel of
\(K_H\to H/H^0\) is \(K_H^0\).

**Proof.** Write \(\mathfrak a_H=\operatorname{Lie}(A_H)\). Choose
\(X\in\mathfrak a_H\) with Lie algebra centralizer \(\mathfrak a_H\).
Fix \(k\in K_H\). In a faithful inverse-transpose realization, the
trace pairing is invariant and negative definite on the fixed Lie
algebra. The
[[node:unitary_shimura.compact_adjoint_conjugacy|compact conjugacy proposition]]
applied over \(K_H^0\) gives \(u\in K_H^0\) such that
\([X,\operatorname{Ad}(uk)X]=0\). Thus \(\operatorname{Ad}(uk)X\)
belongs to \(\mathfrak a_H\). Since \(\mathfrak a_H\) is abelian,
\(\operatorname{Ad}((uk)^{-1})\mathfrak a_H\subseteq\mathfrak a_H\).
The dimensions are equal. Preservation of the Lie algebra in both
directions implies preservation of the original split torus by
algebraic conjugation, so \(uk\in N_{K_H}(A_H)\).

The [[node:unitary_shimura.root_endpoint_and_weyl_comparisons|normalizer quotient theorem]]
gives generators for \(N_{K_H}(A_H)/M_H\) represented by the normalized
quarter rotations. These lie in \(K_H^0\), since each lies on a rotation
curve from the identity. Every element of \(N_{K_H}(A_H)\) therefore
differs from an element of \(M_H\) by a product of elements of
\(K_H^0\). By the [[node:unitary_shimura.compact_cover_connectedness|polar retraction]],
every component of \(H\) meets \(K_H\), and \(K_H\cap H^0=K_H^0\).
Hence every component meets \(M_H\). The component quotient is
abelian as an image of \(M_H\), and it is finite because it is
discrete and is the continuous image of the compact group \(K_H\).
\(\square\)

**Corollary.** Let $p:\widetilde K_H\to K_H$ be a covering
homomorphism and put $\widetilde M_H=p^{-1}(M_H)$. Then
$\widetilde K_H=\widetilde K_H^\circ\widetilde M_H$.

**Proof.** The kernel comparison identifies the components of $K_H$
with those of $H$. Hence $M_H$ meets every component of $K_H$.
Given $x\in\widetilde K_H$, choose $m\in M_H$ in the component of
$p(x)$. The point $p(x)m^{-1}$ can be joined to the identity by a path
in $K_H$. Lift this path from the identity of $\widetilde K_H$ and let
$u$ be its endpoint. Then $u\in\widetilde K_H^\circ$ and
$p(u^{-1}x)=m$, giving the asserted factorization. $\square$

**Proposition.** Let \(K\) be a Lie group and let a family of smooth
one-parameter subgroups with period \(2\pi\) generate \(K^0\), the identity
component of \(K\). A smooth finite-dimensional complex representation
of \(K\) has level at most one half relative to the family if and only
if it is trivial on \(K^0\). In a finite-dimensional Lie group,
a finite family with tangent generators spanning \(\operatorname{Lie}(K)\)
satisfies the generation condition.

For the fixed subgroup of a Cartan involution on a reductive real Lie
group, assume the split Cartan comparison and the injective differential
of the fixed-subgroup inclusion. If the rotations have projected tangent
generators equal to the normalized compact root generators, they satisfy
the spanning condition.

If \(p:M\to C\) is a surjective group homomorphism and its kernel is
generated by a family \((m_i)\), a character of \(M\) factors uniquely
through \(C\) if and only if it is trivial on every \(m_i\).
When each \(m_i^2=1\), this is equivalent to excluding the value
\(-1\) on every \(m_i\).

**Proof.** By the \(2\pi\) period, the imaginary differentials have
integral eigenvalues. A level bound of one half forces all these
eigenvalues to be zero. Periodicity gives a decomposition into
eigenspaces, and the orbit equation then shows that each rotation
acts trivially. Thus \(K^0\) acts trivially. Conversely, the orbit
curves are constant for a representation trivial on \(K^0\), so their
differentials vanish. The spanning assertion is the
[[node:unitary_shimura.compact_rotation_generation|generation theorem for the compact curves]].
In the fixed-subgroup setting, the normalized root generators span the
fixed Lie subalgebra. The image of the subgroup differential is this
subalgebra, so injectivity transfers the span to the Lie algebra of the
fixed subgroup.
The character assertion follows from the universal property of the
quotient by the kernel. \(\square\)

**Corollary.** Let $q:K\to C$ be a surjective group homomorphism with
$C$ abelian. Every finite-dimensional irreducible complex representation
of $K$ that is trivial on $\ker q$ has dimension one and is the pullback
of a unique character of $C$.

**Proof.** The action descends to $C$ by the universal property of the
quotient. Every action operator commutes with the representation, so
it is scalar by Schur's lemma. Every line is invariant under scalar
operators, and irreducibility gives dimension one. Surjectivity gives
uniqueness of the character. $\square$

**Proposition.** Let $K$ be the compact fixed subgroup of a Cartan
involution on a split reductive real Lie group with a faithful
finite-dimensional representation. Assume the normalized root curves
$\gamma_\alpha$ and the corresponding rank-one homomorphisms
$f_\alpha:\operatorname{SL}_2(\mathbb R)\to G$ are defined. Suppose
$m\in K^\circ$ centralizes every positive diagonal curve of the
$f_\alpha$. Suppose that its adjoint action on the compact root
generators has signs determined by membership of the roots in an
additive subgroup of the split Cartan dual. Then $m$ belongs to the
subgroup generated by the $\gamma_\alpha(\pi)$.

**Proof.** The fixed Lie algebra lies in the derived ideal. The
negative Killing form of that ideal restricts to a positive definite
invariant form on the fixed Lie algebra. Thus $m$ has a logarithm
$X\in\operatorname{Lie}(K)$, and $\operatorname{Ad}(m)X=X$.
The [[node:unitary_shimura.self_centralizing_compact_root_span|compact root centralizer proposition]]
gives a span of fixed compact root generators that is its own
centralizer in $\operatorname{Lie}(K)^{\operatorname{Ad}(m)}$. Compact
adjoint conjugacy in the centralizer of $m$ moves $X$ into that span.
The selected generators commute, so exponentiating expresses $m$ as a
product of the selected rotations. Each selected rotation commutes with
the diagonal curves belonging to the other selected roots. The
[[node:unitary_shimura.compact_rotation_product_periods|diagonal centralization criterion]]
then gives membership in the subgroup generated by the rotations at
$\pi$. $\square$

**Corollary.** For the original group $H$ and compact Cartan $M_H$,
the kernel of $M_H\to H/H^\circ$ is generated by
$\alpha^\vee(-1)$ as $\alpha$ ranges over the roots of the split Cartan.

**Proof.** The inverse image of $K_H$ in the split torus is compact,
since the torus inclusion is closed. Its points have square one.
The original coroot differential identifies the positive diagonal
curves with curves in the split torus, and identifies each rotation
at $\pi$ with $\alpha^\vee(-1)$. Every $m\in M_H\cap H^\circ$
therefore commutes with the positive diagonal curves. The
[[node:unitary_shimura.root_endpoint_and_weyl_comparisons|algebraic root-sign comparison]]
gives the sign condition for the preceding proposition. The kernel
comparison gives $m\in K_H^\circ$, so the preceding proposition
expresses $m$ as a product of coroot endpoints. Conversely, each
endpoint belongs to $M_H$ and lies on a rotation curve from the
identity. Hence each endpoint belongs to $M_H\cap H^\circ$. $\square$

For a group \(K\) acting by automorphisms on a Lie algebra \(\mathfrak g\),
actions of \(K\) and \(\mathfrak g\) on a complex vector space \(V\) are
compatible if \(k(Xv)=(\operatorname{Ad}(k)X)(kv)\) for all \(k\in K\),
\(X\in\mathfrak g\), and \(v\in V\). The pair is irreducible if \(V\ne0\)
and its only subspaces invariant under both actions are \(0\) and \(V\).
A pair for a real Lie algebra is unitarizable if it admits a positive definite
Hermitian form invariant under the group action and infinitesimally invariant
under the Lie algebra action.

**Proposition.** Let \(H\) be a finite-index subgroup of \(K\). Let
\(V\) carry irreducible compatible actions of \(K\) and a real Lie
algebra \(\mathfrak g\). Suppose that its restriction has a nonzero
equivariant map \(P:V\to W\) into a unitarizable pair of
\((\mathfrak g,H)\)-actions. Then \(V\) is unitarizable.
If \(W\) is supplied as a nonzero equivariant summand, with both
inclusion and projection intertwining the two actions, unitarity
of \(V\) is equivalent to unitarity of \(W\).

**Proof.** Pull the form on \(W\) back through each map
\(v\mapsto P(k^{-1}v)\), and sum over the left cosets \(kH\).
The summands are independent of the representatives by equivariance
and invariance under \(H\). The sum is \(K\)-invariant because left
translation permutes the cosets. Compatibility of the two actions
gives infinitesimal invariance of every summand. A vector has zero
self-pairing for the sum exactly when \(P(k^{-1}v)=0\) for every
\(k\in K\). The intersection of these kernels is invariant under
both actions and is proper because \(P\ne0\). It is therefore zero
by irreducibility. Conversely, pull an invariant positive definite
form on \(V\) back along the inclusion of \(W\). \(\square\)

**Proposition.** Let \(V\) carry irreducible compatible actions of a group \(K\) and a complex Lie algebra \(\mathfrak g\). If \(H\) is a subgroup of finite index in \(K\), then the restriction to \((\mathfrak g,H)\) is a finite direct sum of irreducible pairs of actions.

**Proof.** When \(H\) is normal, let \(A\) be the complex subalgebra of \(\operatorname{End}_{\mathbb C}(V)\) generated by the restricted actions. Conjugation by \(K\) preserves \(A\). For a nonzero vector \(v\), the \(A\)-span of its \(K\)-orbit is \(V\) by irreducibility. For representatives \(k_i\) of the cosets \(k_iH\), this span is generated over \(A\) by the \(k_i v\), since \(k_i h v=(k_i h k_i^{-1})k_i v\) for \(h\in H\). In particular \(V\) is finitely generated over \(A\), so it has a maximal proper \(A\)-submodule \(P\). Its translates are maximal proper \(A\)-submodules, indexed by a finite coset space. Their intersection is zero by irreducibility under the full pair of actions. Thus \(V\) embeds into the finite product of the simple quotients by these translates and is semisimple over \(A\).

For arbitrary \(H\), apply this argument to its normal core \(N=\bigcap_{k\in K}kHk^{-1}\), which has finite index. Any \((\mathfrak g,H)\)-invariant subspace admits a \((\mathfrak g,N)\)-equivariant projection onto it. Averaging the conjugates of the projection over \(H/N\) gives a \((\mathfrak g,H)\)-equivariant projection onto the same subspace. Thus the restriction to \(H\) is semisimple. It is finitely generated over the algebra of the restricted actions, because the corresponding algebra for \(N\) is contained in it. The decomposition therefore has finitely many summands. \(\square\)

**Corollary.** Suppose \(H\) is normal in \(K\) and \(\dim_{\mathbb C}V^H=1\), where \(V^H\) is the space of vectors fixed by \(H\). Then the restriction to \((\mathfrak g,H)\) is irreducible.

**Proof.** Write \(A\) for the algebra of the restricted actions, and choose \(0\ne v\in V^H\). Since \(K\) preserves the line \(V^H\) and normalizes \(A\), it preserves \(Av\). Irreducibility gives \(Av=V\). Let \(P\) be an \(A\)-submodule. By semisimplicity write \(V=P\oplus Q\) with \(Q\) an \(A\)-submodule. The projection onto \(P\) is \(H\)-equivariant, so it sends \(v\) to a scalar multiple of \(v\). If the scalar is zero, then \(v\in Q\), hence \(Q=V\) and \(P=0\). Otherwise \(v\in P\), hence \(P=V\). \(\square\)

**Corollary.** Suppose the complex Lie algebra in the preceding proposition is the complexification of a real Lie algebra and the action of \(K\) preserves this real Lie algebra. Then \(V\) is unitarizable if and only if any given nonzero invariant subspace of its finite-index restriction is unitarizable for the restricted group and real Lie algebra actions.

**Proof.** A complex subspace invariant under the real Lie algebra action is invariant under its complexification. Semisimplicity therefore furnishes an equivariant projection onto the given subspace. The unitarity equivalence follows from the invariant form construction above. \(\square\)

**Proposition.** Pullback along a surjective homomorphism of the groups preserves and reflects unitarizability when the two real Lie algebra actions are identified.

**Proof.** A form is invariant under the pullback group action precisely when it is invariant under the original action, by surjectivity. The infinitesimal invariance condition is the same for the two actions. \(\square\)

On an inducing subgroup on which the restricted finite Cartan action is trivial, the normalized inducing action is the scalar exponential factor times the identity. The split logarithm restricts by composition with the inclusion, so the formula retains the original parameter and the same half-sum of positive roots.

**Proposition.** Let \(G\) be a real Lie group, let \(S\) be an open subgroup, and let \(B,K\) be subgroups of \(G\) with \(K\) compact. Suppose \(G=BS\). For a finite-dimensional complex representation \(\sigma\) of \(B\), restriction identifies the smooth \(K\)-finite functions on \(G\) satisfying \(f(bg)=\sigma(b)f(g)\) with the smooth \(K\cap S\)-finite functions on \(S\) satisfying the corresponding equivariance for \(\sigma|_{B\cap S}\). This identification preserves the action of \(K\cap S\) and the complexified Lie algebra actions under \(\operatorname{Lie}(S)\simeq\operatorname{Lie}(G)\). If \(\sigma\) is the normalized inducing action attached to a finite Cartan character that is trivial on the Cartan image of \(B\cap S\), the latter space is the spherical principal series at the same parameter.

**Proof.** The inverse to restriction extends a function \(u\) on \(S\) by \(f(bs)=\sigma(b)u(s)\). If \(bs=b's'\), then \(b^{-1}b'=ss'^{-1}\in B\cap S\), and equivariance makes the formula independent of the factorization. The formula on each open translate \(bS\) is smooth because it is the composition of inverse translation, \(u\), and the fixed linear map \(\sigma(b)\). Since \(K\cap S\) is open in the compact group \(K\), it has finite index. The span of the finitely many translates of a finite-dimensional \((K\cap S)\)-invariant space is a finite-dimensional \(K\)-invariant space, so the finite-vector conditions agree. Restriction commutes with right translation by \(K\cap S\). The chain rule for right translation along the inclusion \(S\hookrightarrow G\) gives the Lie algebra identity. The differential of the inclusion is invertible because \(S\) is open. The preceding comparison of inducing actions gives the last assertion. \(\square\)

The Type I assertion and the comparison of the distinguished constituents in the original groups remain separate from these results.
