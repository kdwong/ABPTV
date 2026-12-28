---
id: unitary_shimura.real_points_lie_structure
title: Real-point Lie structures and the tangent comparison
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.real_points_smooth_closed_embedding
- linear_algebraic_groups.lie_algebra_of_algebraic_group
- affine_group_schemes.real_points_topology
- affine_group_schemes.real_points_closed_immersion
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, pp. 701-702; Definition 4.1 and the notation preceding (4.3),
      pp. 709-710
  - artifact: milne-lie-algebraic-groups-2013
    locator: Chapter III, Theorem 2.1, p. 158
generality:
  reviewed: true
  prompt: Is this an explicit existence or comparison assertion, rather than a consequence supplied by a conditional definition?
  verdict: The general real-point comparison is verified, including the boundaryless Lie structure, smooth closed embeddings, and the natural Lie algebra isomorphism at the identity. The connectedness and Killing-form assertions in the specialized theorem remain outstanding.
verification: {}
---

# Real-point Lie structures and the tangent comparison

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, pp. 701-702; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3) and the notation preceding (4.3), pp. 709-710. The paper uses the standard Lie structure on real points and the corresponding Lie algebras. This entry states the algebraic-to-analytic comparisons needed to justify that background; it is not a separately numbered theorem of ABPTV.

**Proposition (general real-point comparison).** Let $`\mathbf H`$ be a smooth affine algebraic group over $`\mathbb R`$, without a connectedness assumption. Its original group $`H=\mathbf H(\mathbb R)`$, with the [[node:affine_group_schemes.real_points_topology|regular-function topology]], has its canonical finite-dimensional real Lie-group structure. There is a natural isomorphism

$$
\mathrm{Lie}(H)\simeq\mathrm{Lie}(\mathbf H)
$$

of real Lie algebras. Every homomorphism of smooth affine real algebraic groups induces a smooth homomorphism of their real Lie groups, and the differential agrees with its algebraic differential. A closed immersion induces a smooth closed embedding on real points.

**Proof.** Apply the canonical functor from smooth real algebraic varieties to real analytic manifolds to the multiplication, identity, and inversion of $`\mathbf H`$. This gives the original point group its Lie structure and the ordinary topology of real algebraic points, which equals the regular-function topology in the affine case. Write $`C=\mathbb R[\mathbf H]`$ and choose a standard étale neighbourhood of the identity in a localization $`C_b`$ of $`C`$, with polynomial coordinates $`z_1,\ldots,z_n`$. A point over the dual numbers $`\mathbb R[\varepsilon]/(\varepsilon^2)`$ reducing to the identity extends uniquely to $`C_b`$ because the constant coefficient of its value on $`b`$ is nonzero. Write its value on $`z_i`$ as $`z_i(1)+\varepsilon v_i`$. The ordinary tangent vector with coordinate components $`v_i`$ determines a point over the dual numbers by taking the value and the directional derivative of each regular function. The coordinate identities $`z_i=a_i/b^{m_i}`$ show by the product rule that this point has the prescribed value $`z_i(1)+\varepsilon v_i`$ on each $`z_i`$. Formal unramifiedness of the étale algebra over the polynomial algebra implies equality of the two lifts, since the reductions and the polynomial coordinate values agree. Taking infinitesimal coefficients identifies these points with real derivations of $`C`$ into $`\mathbb R`$, where $`C`$ acts by evaluation at the identity.

Differentiating pullback of regular functions gives compatibility with differentials. To compare the brackets, write $`d_v`$ for the algebraic derivation associated to a tangent vector $`v`$ at the identity, and let $`X_v`$ be the corresponding smooth left-invariant vector field on $`H`$. For a regular function $`a\in C`$, write $`a_{\mathbb R}`$ for its evaluation on $`H`$. If $`\Delta(a)=\sum_i b_i\otimes c_i`$, then for $`g,h\in H`$ one has $`a_{\mathbb R}(gh)=\sum_i b_i(g)c_i(h)`$. Differentiation with respect to $`h`$ at the identity in the direction $`v`$ gives

$$
X_v(a_{\mathbb R})(g)=\sum_i b_i(g)d_v(c_i)=(L_{d_v}a)_{\mathbb R}(g),
$$

where $`L_{d_v}`$ is the [[node:linear_algebraic_groups.lie_algebra_of_algebraic_group|algebraic left-invariant derivation]]. Applying this identity twice and subtracting gives $`[X_v,X_w](a_{\mathbb R})=([L_{d_v},L_{d_w}]a)_{\mathbb R}`$ for every tangent vector $`w`$ at the identity. Evaluation at the identity gives $`d_{[v,w]}=[d_v,d_w]`$.

A closed immersion is a closed topological embedding by [[node:affine_group_schemes.real_points_closed_immersion|the real-point closed-immersion theorem]]. Its algebraic differential is injective, so the induced smooth map is an immersion and hence a smooth closed embedding. For the canonical functor and its compatibility with Lie algebras, see [Milne, Chapter III, Theorem 2.1](https://www.jmilne.org/math/CourseNotes/LAG.pdf). $`\square`$

**Formal proof status.** The [[node:unitary_shimura.real_points_smooth_closed_embedding|proved Lie structure and closed-embedding theorem]] establishes the boundaryless Lie structure `realPoints_lieGroup`. The structure uses the regular-function topology. Its chart at the identity is supplied by `exists_realPointChart_with_tangentCoordinates`, and compatibility of the translated charts follows from analyticity of their transition maps. The declarations `contMDiff_realPointsMap` and `realPointsMap_smoothClosedEmbedding` verify smoothness of the original real-point homomorphisms and the smooth closed-embedding conclusion, respectively. These conclusions give the real-point comparison needed to construct the Lie structure of the original fixed subgroup in Section 4.

For a real point $`p`$, the map `realPointTangent` associates to an ordinary tangent vector at $`p`$ a point over the dual numbers reducing to $`p`$. Its evaluation on a regular function has constant coefficient equal to the value at $`p`$ and infinitesimal coefficient equal to the directional derivative. At the identity, the counit is evaluation at the identity point. The declaration `realPointTangentLieEquiv` identifies the real-point tangent Lie algebra with the derivations of the coordinate algebra at the counit, equipped with the bracket induced by commutators of left-invariant derivations. The declarations `realPointTangentLieEquiv_apply` and `realPointTangentLieEquiv_natural` give the directional-derivative formula and its compatibility with the differentials of algebraic group homomorphisms.

Let $`\mathbf G`$ satisfy the split simply connected almost-simple real algebraic group condition of [[node:unitary_shimura.notation|the notation definition]], and equip $`G=\mathbf G(\mathbb R)`$ with its regular-function topology.

**Theorem goal.** This same point group admits a compatible finite-dimensional real Lie-group structure. Its tangent Lie algebra is naturally isomorphic to the real Lie algebra of $`\mathbf G`$. Its Killing form is nondegenerate, and the group $`G`$ is connected.

Compatibility requires the given topology and group law, and smoothness of maps on real points induced by algebraic group homomorphisms. No different point group may be substituted for $`G`$.

The real-point Lie structure and the natural Lie algebra isomorphism follow from the general comparison. The connectedness and Killing-form assertions remain outstanding.
