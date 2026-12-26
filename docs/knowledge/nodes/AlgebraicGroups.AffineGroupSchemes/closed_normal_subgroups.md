---
id: affine_group_schemes.closed_normal_subgroups
title: Closed and normal subgroup schemes
kind: definition
status: formalized
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.points_functor_definition
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Are closedness and normality defined on the actual subgroup scheme over
    an arbitrary base?
  verdict: Closedness concerns the inclusion morphism of schemes. Normality is required
    on every test-scheme point group; no finite-type or smoothness hypothesis is imposed.
tags:
- subgroup-schemes
- functor-of-points
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup
  - LanglandsLean.AlgebraicGeometry.FixedSubgroupSmoothness
  declarations:
  - Langlands.AlgebraicGeometry.subgroupSchemePoints
  - Langlands.AlgebraicGeometry.IsClosedSubgroupScheme
  - Langlands.AlgebraicGeometry.IsNormalSubgroupScheme
  - Langlands.AlgebraicGeometry.mem_subgroupSchemePoints_iff
  - Langlands.AlgebraicGeometry.subgroupSchemePoints_injective
  - Langlands.AlgebraicGeometry.subgroupSchemePoints_mono
  - Langlands.AlgebraicGeometry.subgroupSchemePoints_top
  - Langlands.AlgebraicGeometry.subgroupSchemePoints_bot
  - Langlands.AlgebraicGeometry.isClosedSubgroupScheme_top
  - Langlands.AlgebraicGeometry.isNormalSubgroupScheme_top
  - Langlands.AlgebraicGeometry.isNormalSubgroupScheme_bot
  - Langlands.AlgebraicGeometry.baseChangeSubgroup
  - Langlands.AlgebraicGeometry.baseChangeSubgroupIso
  - Langlands.AlgebraicGeometry.mem_subgroupSchemePoints_equalizer_iff
  - Langlands.AlgebraicGeometry.isClosedSubgroupScheme_equalizer
  - Langlands.AlgebraicGeometry.smooth_equalizerSubobject_of_involutive
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 1.1, p. 702, and Definition 4.1, pp. 709-710
---

# Closed and normal subgroup schemes

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 1.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 702, and [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710. This is standard algebraic background for the algebraic subgroups and normal-subgroup conditions used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $`S`$ be a scheme, let $`G`$ be a group scheme over $`S`$, and let
$`i:H\hookrightarrow G`$ be a subgroup scheme. Subgroup schemes are understood
as subobjects in the existing category of group objects over $`S`$.
For each $`S`$-scheme $`T`$, write

$$
G(T)=\mathrm{Hom}_S(T,G),\qquad H(T)=\mathrm{Hom}_S(T,H),
$$

with their group laws induced by the group-scheme operations. Identify

$$
H(T)\subseteq G(T)
$$

for the image of the injective homomorphism induced by $`i`$ on the
[[node:affine_group_schemes.points_functor_definition|functor of points]].

**Definition.** The subgroup scheme $`H`$ is **closed** if the underlying
morphism $`i`$ of schemes is a closed immersion. The subgroup scheme $`H`$ is
**normal** if $`H(T)`$ is a normal subgroup of $`G(T)`$ for every $`S`$-scheme $`T`$.

**Proposition.** The inclusion of a subgroup scheme induces an injective
homomorphism on every point group. If $`H\subseteq J`$ are subgroup schemes
of $`G`$, then $`H(T)\subseteq J(T)`$ for every $`T`$. The trivial and whole
subgroup schemes give the trivial and whole point subgroups, respectively.
The whole subgroup scheme is closed and normal; the trivial subgroup
scheme is normal.

**Proof.** A subobject is represented by a monomorphism of group objects.
The forgetful functor to schemes over $`S`$ preserves these monomorphisms,
so the Yoneda functor induces injective maps on all represented point
groups. An inclusion $`H\subseteq J`$ gives a factorization of the
inclusion into $`G`$, so the image of $`H(T)`$ is contained in that of $`J(T)`$.
The initial group object is the trivial group scheme over $`S`$, and its
point group is trivial. The inclusion of the whole group is an isomorphism,
and hence a closed immersion. The trivial and whole subgroups of any group
are normal. $`\square`$

**Construction.** For a morphism $`f:S'\to S`$, base change of a subgroup
scheme is obtained by applying the existing pullback functor on group
objects to its inclusion. This functor preserves monomorphisms, and hence
the resulting inclusion defines a subobject of the actual base-changed
group scheme. Preservation follows from preservation of pullbacks and
the fact that the forgetful functor from group objects creates pullbacks.
No assertion about preservation of closedness or normality is included
in this construction.
The chosen representative of this subobject is canonically isomorphic,
as a group object, to the actual pullback of the original subgroup object.
This is the existing representative isomorphism for the subobject of the
base-changed inclusion.

**Proposition (equalizer subgroups).** Let $`G`$ and $`J`$ be group schemes over $`S`$, and let $`f,g:G\to J`$ be homomorphisms over $`S`$. Their equalizer $`E=\mathrm{Eq}(f,g)`$ is a subgroup scheme of $`G`$. For every $`S`$-scheme $`T`$, its point subgroup is

$$
E(T)=\lbrace x\in G(T):f_T(x)=g_T(x)\rbrace.
$$

If $`J\to S`$ is separated, then $`E\hookrightarrow G`$ is a closed immersion.

**Proof.** The forgetful functor from group schemes to schemes over $`S`$ preserves equalizers. The equalizer universal property therefore identifies factorization through $`E`$ with the equality $`f_T(x)=g_T(x)`$ on every test scheme. Its underlying inclusion is the pullback of the diagonal $`J\to J\times_S J`$ along $`(f,g)`$. The diagonal is a closed immersion when $`J\to S`$ is separated, and closed immersions are preserved by base change. $`\square`$

**Proposition (smooth fixed subgroup of an involution).** Let $`G`$ be a
smooth affine group scheme over $`\mathbb R`$, and let $`\theta:G\to G`$
be a group homomorphism such that $`\theta^2=\mathrm{id}_G`$.
Then the original equalizer $`E=\mathrm{Eq}(\theta,\mathrm{id}_G)`$
is smooth over $`\mathbb R`$.

**Proof.** Put $`A=\mathcal O(G)`$ and $`\sigma=\theta^*`$. The equalizer
is affine by the closed-immersion assertion. Its coordinate algebra is
$`A/J`$, where $`J`$ is the ideal generated by $`\sigma(a)-a`$ for $`a\in A`$.
Indeed, a morphism to $`G`$ from an affine test scheme factors through the
equalizer precisely when its pullback kills all these differences.

To verify formal smoothness, let $`B`$ be a commutative real algebra, let
$`I\subset B`$ satisfy $`I^2=0`$, and let $`f:A/J\to B/I`$ be an algebra
homomorphism. Formal smoothness of $`A`$ gives a lift $`u:A\to B`$ of the
composite with $`A\to A/J`$. Then $`u(\sigma a)-u(a)\in I`$ for all $`a\in A`$.
Define $`v(a)=(u(a)+u(\sigma a))/2`$. This map is unital and real linear,
and

$$
v(ab)-v(a)v(b)=\tfrac14
  \bigl(u(\sigma a)-u(a)\bigr)\bigl(u(\sigma b)-u(b)\bigr)=0.
$$

The involution identity gives $`v\circ\sigma=v`$. Hence $`v`$ factors
through $`A/J`$, and its reduction modulo $`I`$ gives $`f`$. This proves formal
smoothness of $`A/J`$. The quotient is of finite presentation over
$`\mathbb R`$ because $`A`$ is of finite type and $`\mathbb R`$ is a field.
Therefore $`E`$ is smooth. This completes the proof. $`\square`$
