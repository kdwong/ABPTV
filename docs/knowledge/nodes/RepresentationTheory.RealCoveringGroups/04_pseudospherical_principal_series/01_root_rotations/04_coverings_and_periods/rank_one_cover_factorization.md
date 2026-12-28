---
id: unitary_shimura.rank_one_cover_factorization
title: Lifting and factorization of rank-one covering homomorphisms
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.central_double_cover_definition
- unitary_shimura.normalized_root_rotations
- unitary_shimura.metaplectic_roots
- unitary_shimura.connected_rank_one_rotation_period
- unitary_shimura.one_parameter_subgroups
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 4.4, p. 710; metaplectic square discussion following (4.7), p. 711
  - artifact: abptv-unitary-shimura-2007
    locator: Rank-one integration discussion following (4.3), p. 710
generality:
  reviewed: true
  prompt: Are all hypotheses and proper constituent restrictions explicit, without assuming the desired normalized root family?
  verdict: The lifted group homomorphism is constructed uniquely for a given actual continuous linear rank-one homomorphism,
    using the constructed connected source cover. For finite-dimensional Hausdorff boundaryless real Lie groups,
    the existing smooth double-cover hypotheses imply that the original projection is a local diffeomorphism;
    the rank-one lift of a given smooth base homomorphism is therefore smooth. The explicit local-diffeomorphism
    formulations remain available in greater generality. The smooth lifting theorem also applies to any prescribed connected smooth source double cover, by its proved identification with the constructed cover. Existence of the initial linear root homomorphism
    and its differential comparison are not asserted.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverFactorization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverHomomorphism
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
  declarations:
  - Langlands.RealCoveringGroups.doubleCover_factors_iff
  - Langlands.RealCoveringGroups.contMDiff_iff_comp_of_surjective_isLocalDiffeomorph
  - Langlands.RealCoveringGroups.doubleCover_smooth_factors_iff
  - Langlands.RealCoveringGroups.doubleCover_kernel_image
  - Langlands.RealCoveringGroups.doubleCover_kernel_image_eq_z_iff
  - Langlands.RealCoveringGroups.doubleCover_image_sq
  - Langlands.RealCoveringGroups.isMetaplecticRankOneMap_iff_ne_one
  - Langlands.RealCoveringGroups.isMetaplecticRankOneMap_iff_eq_kernel
  - Langlands.RealCoveringGroups.isMetaplecticRankOneMap_iff_image_sq_eq_kernel
  - Langlands.RealCoveringGroups.existsUnique_rankOneCoverLift
  - Langlands.RealCoveringGroups.existsUnique_smooth_rankOneCoverLift
  - Langlands.RealCoveringGroups.contMDiffAt_of_comp_of_injective_mfderiv
  - Langlands.RealCoveringGroups.isLocalDiffeomorph_of_finite_ker
  - Langlands.RealCoveringGroups.IsLieGroupDoubleCover.isLocalDiffeomorph
  - Langlands.RealCoveringGroups.IsLieGroupDoubleCover.bijective_mfderiv
  - Langlands.RealCoveringGroups.IsLieGroupDoubleCover.mfderiv_map_lie
  - Langlands.RealCoveringGroups.doubleCoverDifferential
  - Langlands.RealCoveringGroups.IsLieGroupDoubleCover.existsUnique_smooth_rankOneCoverLift
---
# Lifting and factorization of rank-one covering homomorphisms

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 4.4](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 710; metaplectic square discussion following (4.7), p. 711. The rank-one integration discussion following (4.3), p. 710, also uses the lifted homomorphism. The first theorem below constructs that lift for a given actual continuous homomorphism from the linear special linear group. The second theorem proves the factorization criteria used to relate the paper's nonfactorization definition to a kernel image. The initial linear root homomorphism remains a hypothesis. The local-diffeomorphism property needed for smooth lifting is proved below from the existing smooth double-cover hypotheses for finite-dimensional Hausdorff real Lie groups without boundary.

Let $`S=\mathrm{SL}_2(\mathbb R)`$ be the original real matrix group, and let $`q:Q\to S`$ be the [[node:unitary_shimura.connected_rank_one_rotation_period|constructed connected topological double cover]]. Let $`p:E\to G`$ be a topological central double cover, with distinguished nonidentity kernel element $`\epsilon`$, and let $`f:S\to G`$ be a continuous group homomorphism.

**Theorem (lifting).** There exists exactly one continuous group homomorphism $`F:Q\to E`$ such that

$$
p\circ F=f\circ q.
$$

If the groups carry specified smooth structures, $`f`$ is smooth, and $`p`$ is a local diffeomorphism for those structures, the homomorphism $`F`$ is smooth for the constructed smooth structure on $`Q`$.

**Proof.** Let $`P:V\to S`$ be the simply connected covering homomorphism used in the construction of $`Q`$, and let $`r(t)\in V`$ denote its lifted rotation. The continuous map $`f\circ P`$ has a unique lift $`L:V\to E`$ with $`L(1)=1`$. The maps $`(v,w)\mapsto L(vw)`$ and $`(v,w)\mapsto L(v)L(w)`$ have the same projection through $`p`$ and agree at $`(1,1)`$. Covering uniqueness on the connected space $`V\times V`$ therefore proves that $`L`$ is a group homomorphism.

Since $`P(r(2\pi))=1`$, the element $`L(r(2\pi))`$ lies in $`\lbrace1,\epsilon\rbrace`$. Consequently,

$$
L(r(4\pi))=L(r(2\pi))^2=1.
$$

Thus $`L`$ vanishes on the subgroup $`D=\langle r(4\pi)\rangle`$ and descends to a homomorphism $`F:V/D=Q\to E`$. The quotient property proves continuity, and the commuting diagram follows from $`p\circ L=f\circ P`$. Any other continuous homomorphism satisfying the same diagram is another lift of $`f\circ q`$ agreeing with $`F`$ at the identity. Connectedness of $`Q`$ and covering uniqueness imply equality. For the smooth assertion, the composite $`p\circ F=f\circ q`$ is smooth. At each point of $`Q`$, continuity of $`F`$ permits restriction to a neighborhood on which $`F`$ is the composite of $`p\circ F`$ with a smooth local inverse of $`p`$. Hence $`F`$ is smooth. $`\square`$


Let $`q:U\to S`$ be Ma's existing central double cover, with distinguished kernel element $`z_q`$, and let $`F:U\to E`$ be a group homomorphism.

**Theorem (factorization).** The map $`F`$ factors through $`q`$ as a group homomorphism if and only if $`F(z_q)=1`$. If $`q`$ is a covering map and $`F`$ is continuous, the same criterion gives a continuous factor. If the actual groups have compatible Lie structures, $`q`$ is surjective and a local diffeomorphism, and $`F`$ is smooth, the criterion gives a smooth factor.

Suppose $`p:E\to G`$ is the original target double cover and $`p\circ F=f\circ q`$. Then $`F(z_q)`$ is either $`1`$ or the original target kernel element $`\epsilon`$. Failure of smooth factorization is equivalent to $`F(z_q)=\epsilon`$ under the preceding smooth-descent hypotheses. For an actual element $`r\in U`$ satisfying $`r^2=z_q`$, this yields $`(F(r))^2=\epsilon`$ in the nonfactoring case and $`(F(r))^2=1`$ in the factoring case.

**Proof.** The two-element kernel criterion gives algebraic descent. The quotient-map property gives continuous descent. Actual local inverses give smooth descent. Apply the commuting diagram to $`z_q`$, then the target cover's two-element kernel description. Finally apply $`F`$ to $`r^2=z_q`$. $`\square`$

The lifting theorem constructs the target-cover homomorphism from a given linear homomorphism. The following proposition proves the required local-diffeomorphism property for the specified smooth covering projection in the finite-dimensional Hausdorff boundaryless setting. Existence of the initial linear root homomorphism and its differential comparison remain separate assertions.

## Smoothness of the given covering projection

**Source in ABPTV.** The following standard Lie-group assertion justifies the smooth covering convention in [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709–710, and the integration discussion on p. 710. It is not a separately numbered theorem in ABPTV. Both groups retain their specified smooth structures.

**Proposition.** Let $`G`$ and $`D`$ be finite-dimensional Hausdorff real Lie groups without boundary. Let $`f:G\to D`$ be a smooth group homomorphism with finite kernel. If $`f`$ is a covering map, then $`f`$ is a local diffeomorphism. Consequently, the projection of any smooth central double cover of such groups is a local diffeomorphism for the specified smooth structures.

**Proof.** By [[node:unitary_shimura.one_parameter_subgroups|injectivity of the differential for a finite kernel]], $`df_1`$ is injective. We first record the following local consequence of the inverse function theorem. Suppose that $`F`$ is smooth near $`a`$ in a finite-dimensional real vector space, and $`dF_a`$ is injective. Choose a linear left inverse $`L`$ of $`dF_a`$. The derivative of $`L\circ F`$ at $`a`$ is the identity, so $`L\circ F`$ has a smooth local inverse $`k`$. If $`g`$ is continuous near $`x`$, $`g(x)=a`$, and $`F\circ g`$ is smooth near $`x`$, then

$$
g=k\circ L\circ F\circ g
$$

near $`x`$. Thus $`g`$ is smooth near $`x`$. Applying this argument in the given charts proves the corresponding assertion for smooth manifolds.

Let $`s`$ be a continuous local inverse of $`f`$, and let $`y`$ belong to the open domain of $`s`$. Put $`a=s(y)`$ and $`g(z)=a^{-1}s(z)`$. Then $`g(y)=1`$ and

$$
f(g(z))=f(a)^{-1}z
$$

throughout that domain. The right-hand side is smooth. The preceding local argument at $`1`$ proves that $`g`$ is smooth near $`y`$, and hence $`s(z)=a g(z)`$ is smooth near $`y`$. Every continuous local inverse of the covering projection is therefore smooth. The double-cover assertion follows because its kernel consists of the two prescribed elements. This completes the proof. $`\square`$


**Corollary (smooth lifting for the given double cover).** Let $`G`$ and $`E`$ be finite-dimensional Hausdorff real Lie groups without boundary, and let $`p:E\to G`$ be a smooth central double cover. Let $`q:Q\to\mathrm{SL}_2(\mathbb R)`$ denote the constructed connected smooth double cover. For every smooth group homomorphism $`f:\mathrm{SL}_2(\mathbb R)\to G`$, there exists exactly one smooth group homomorphism $`F:Q\to E`$ such that

$$
p\circ F=f\circ q.
$$

**Proof.** The proposition shows that $`p`$ is a local diffeomorphism for its specified smooth structures. Apply the lifting theorem to $`f`$ and $`p`$. This completes the proof. $`\square`$

**Proposition (differential of the covering projection).** Let $`p:E\to G`$ be a smooth central double cover of finite-dimensional Hausdorff real Lie groups without boundary. For every $`x\in E`$, the actual differential

$$
dp_x:T_xE\longrightarrow T_{p(x)}G
$$

is a linear isomorphism. At the identity, it is an isomorphism of Lie algebras

$$
dp_1:\mathrm{Lie}(E)\xrightarrow{\sim}\mathrm{Lie}(G),
$$

where both Lie brackets are defined by the brackets of the actual left-invariant vector fields.

**Proof.** The preceding proposition makes $`p`$ a local diffeomorphism, so its differential is a linear isomorphism at every point. If $`v\in T_1E`$, write $`X_v`$ for the left-invariant vector field with value $`v`$ at the identity. Differentiating $`p(xy)=p(x)p(y)`$ gives

$$
dp_x(X_v(x))=X_{dp_1(v)}(p(x)).
$$

Thus the pullback of $`X_{dp_1(v)}`$ through $`p`$ is $`X_v`$. Pullback through a local diffeomorphism commutes with the bracket of vector fields. Applying this identity to $`v,w\in T_1E`$ and evaluating at the identity gives

$$
dp_1([v,w])=[dp_1(v),dp_1(w)].
$$

Together with the already proved bijectivity, this establishes the Lie algebra isomorphism. This completes the proof. $`\square`$

**Lemma (smooth cancellation).** Let $`M,N,Q`$ be real manifolds, with $`M`$ modeled on a Banach space and $`N`$ on a finite-dimensional real vector space. Suppose that $`M`$ and $`Q`$ have no boundary. Let $`f:M\to N`$ and $`g:Q\to M`$ be maps, and let $`x\in Q`$. Suppose that $`f`$ is smooth at $`g(x)`$, $`df_{g(x)}`$ is injective, $`g`$ is continuous at $`x`$, and $`f\circ g`$ is smooth at $`x`$. Then $`g`$ is smooth at $`x`$.

**Proof.** Express both maps in the given charts. The injective differential of the coordinate expression of $`f`$ admits a continuous linear left inverse, since its target is finite-dimensional. The inverse-function argument in the proof of the preceding covering-projection proposition then applies. Boundarylessness permits the ordinary derivative and inverse function theorem in neighborhoods of the coordinate points. This proves smoothness of the coordinate expression of $`g`$, and hence of $`g`$ itself. This completes the proof. $`\square`$


## An arbitrary connected source cover

Let $`q:U\to\mathrm{SL}_2(\mathbb R)`$ be any connected smooth central double
cover, let $`p:V\to G`$ be any smooth central double cover of finite-dimensional
Hausdorff real Lie groups, and let $`f:\mathrm{SL}_2(\mathbb R)\to G`$ be a smooth
homomorphism.

**Theorem.** There exists a unique smooth homomorphism $`F:U\to V`$ such that
$`p\circ F=f\circ q`$.

**Proof.** Let $`q_0:Q\to\mathrm{SL}_2(\mathbb R)`$ be the constructed connected
smooth double cover. The preceding lifting theorem, applied to the identity
homomorphism, gives a smooth homomorphism $`e:Q\to U`$ with $`q\circ e=q_0`$.
Uniqueness of the identity-based lifted rotation implies that $`e`$ carries the
rotation at $`2\pi`$ in $`Q`$ to the rotation at $`2\pi`$ in $`U`$. These rotations are
the respective nonidentity kernel elements. It follows that $`e`$ is injective:
an element of its kernel lies in the two-element kernel of $`q_0`$, and cannot
be its nonidentity element. Surjectivity of $`q_0`$ and the equality of the two
kernel images imply that $`e`$ is surjective.

Since $`q`$ and $`q_0`$ are covering maps, the continuous map $`e`$ is a local
homeomorphism. Its inverse is therefore continuous. The identity
$`q_0\circ e^{-1}=q`$ and the smooth local inverses of $`q_0`$ show that $`e^{-1}`$
is smooth. The preceding theorem supplies the unique smooth homomorphism
$`F_0:Q\to V`$ with $`p\circ F_0=f\circ q_0`$. Set $`F=F_0\circ e^{-1}`$.
The required identity follows. Any two continuous lifts agree at the identity;
connectedness of $`U`$ and covering uniqueness imply that they are equal.
This completes the proof. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_root_rotations/04_coverings_and_periods/rank_one_cover_factorization.md) includes supplementary proofs for this entry.
