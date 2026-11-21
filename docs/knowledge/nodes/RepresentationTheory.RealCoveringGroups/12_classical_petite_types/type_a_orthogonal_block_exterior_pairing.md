---
id: unitary_shimura.type_a_orthogonal_block_exterior_pairing
title: The exterior pairing for an orthogonal coordinate block
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_exterior_block_occurrence
- unitary_shimura.compact_coinduction_exactness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockExteriorPairing
  declarations:
  - Langlands.RealCoveringGroups.typeAExteriorBlockPairing
  - Langlands.RealCoveringGroups.typeAExteriorBlockPairing_invariant
  - Langlands.RealCoveringGroups.typeAExteriorBlockPairing_coordinatePairWedge
  - Langlands.RealCoveringGroups.typeAExteriorBlockPairing_coordinatePairWedge_ne_zero_of_second
  - Langlands.RealCoveringGroups.exists_typeAOrthogonalExteriorOrbit_smooth_intertwiner_of_pairing_ne_zero
  - Langlands.RealCoveringGroups.exists_typeAOrthogonalExteriorOrbit_smooth_intertwiner_of_splitPairs
verification:
  alignment: pending
---

# The exterior pairing for an orthogonal coordinate block

Let $A$ be a coordinate subset, and let $P_A$ be the projection on
its coordinate span. The symmetric complex bilinear form
$B_A(u,v)=(P_Au)^{\mathsf T}v$ induces a functional $l_A$ on the
tensor square of the $d$th exterior power, defined by
$$
l_A\bigl((u_1\wedge\cdots\wedge u_d)\otimes
             (v_1\wedge\cdots\wedge v_d)\bigr)
  = \det\bigl(B_A(u_j,v_i)\bigr)_{i,j=1}^d.
$$

**Proposition.** The functional $l_A$ is invariant under the
orthogonal subgroup preserving the coordinate block $A$ and its
complement. If $(a_i,b_i)$ are disjoint coordinate pairs with
$a_i\in A$ and $b_i\notin A$ for every $i$, then
$$
l_A(w\otimes w)=1,\qquad
w=\bigwedge_{i=1}^d(e_{a_i}+c_i e_{b_i}),
$$
for every choice of complex coefficients $c_i$.

**Proof.** An element of the block subgroup commutes with $P_A$
and preserves the coordinate bilinear form. It therefore preserves
$B_A$. By the determinant formula it preserves $l_A$ on pairs of
decomposable exterior tensors, which span the tensor square.
For the specified $w$, the matrix of pairings is the identity since
$P_A(e_{a_i}+c_i e_{b_i})=e_{a_i}$ and $a_i=b_j$ is impossible.
Taking the determinant gives the claimed value. $\square$

**Corollary.** If every $b_i$ belongs to $A$, every $a_i$ lies
outside $A$, and $c_i^2=-1$ for all $i$, then $l_A(w\otimes w)\ne0$.

**Proof.** Write $e_{a_i}+c_ie_{b_i}=c_i(e_{b_i}-c_ie_{a_i})$.
The newly ordered pairs satisfy the proposition. The original
tensor is the new tensor multiplied by $(\prod_i c_i)^2$, which is
nonzero. $\square$

**Corollary.** If $l_A(w\otimes w)\ne0$,
the orthogonal orbit span of $w\otimes w$ admits a nonzero
intertwiner into the smooth compact-finite functions on the
orthogonal Grassmannian for the block $A$.

**Proof.** The restriction of $l_A$ to the orbit span is invariant
under the block subgroup and is nonzero on the generator.
Frobenius reciprocity sends it to a nonzero intertwiner, with
image given by the coefficient functions of $l_A$. These
functions are smooth by smoothness of the exterior tensor action.
They are compact-finite because the orbit span is finite-dimensional.
$\square$
