---
id: unitary_shimura.normalized_induction_stages
title: The Normalizing Character in Induction in Stages
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_coinduction_exactness
- unitary_shimura.normalized_principal_series
- unitary_shimura.parabolic_compact_differential
- unitary_shimura.cocharacter_conjugation
- unitary_shimura.central_double_cover_definition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInductionStages
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactIntersection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicFiltrationGeometry
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SmoothCompactRestrictionAlong
  declarations:
  - Langlands.RealCoveringGroups.scalarCharacterTwist
  - Langlands.RealCoveringGroups.exists_originalLevi_inducing_data_at_exponential
  - Langlands.RealCoveringGroups.exists_originalStandardParabolic_levi_retraction
  - Langlands.RealCoveringGroups.subgroupComapSubtypeInfEquiv
  - Langlands.RealCoveringGroups.exists_equiv_smoothCompactRestrictionAlong
  - Langlands.RealCoveringGroups.exists_equiv_smoothCompactRestriction_piSubgroups
  - Langlands.RealCoveringGroups.exists_inducedCompactOrbit_of_restriction_equiv
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, normalized induction in stages before equation (8.2)
---

# The Normalizing Character in Induction in Stages

**Scope.** The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/normalized_induction_stages.md) proves transitivity for equivariant
functions and its compatibility with the normalizing characters. We retain
the character twist, the Levi retraction, the inducing action and the compact
restriction maps. The unitarity equivalences (8.2)(a) and (8.3)(a) of
[ABPTV, Section 8](https://doi.org/10.1090/S0894-0347-06-00530-3) remain hypotheses.

Let $`\mathrm{Ind}_j(\sigma)`$ denote the space of functions $`f:G\to V`$ satisfying
$`f(j(b)g)=\sigma(b)f(g)`$, for a homomorphism $`j:B\to G`$ and a complex representation
$`\sigma`$ of $`B`$ on $`V`$. The action of $`G`$ is right translation. For Lie groups and normed coefficients its smooth $`K`$-finite part
consists of the smooth functions whose right translates by $`K`$ span a finite-dimensional space.

**Proposition (evaluation in stages).** Let $`\phi:B\to P`$ and $`\psi:P\to G`$ be homomorphisms,
and let $`\chi:P\to\mathbb C^\times`$ be a character. Evaluation at the inner identity gives a
$`G`$-isomorphism

$$
\mathrm{Ind}_\psi\bigl(\chi\otimes\mathrm{Ind}_\phi(\sigma)\bigr)
 \simeq \mathrm{Ind}_{\psi\phi}\bigl((\chi\phi)\otimes\sigma\bigr).
$$

If $`P,G`$ are real Lie groups, $`V`$ is normed, and $`\psi`$ and $`\chi^{-1}`$ are smooth, the
isomorphism identifies joint smoothness on $`P\times G`$ with smoothness on $`G`$. It identifies
the finite orbit spans for every subgroup of $`G`$.

**Proof.** The two inverse maps are $`f(g)=F(g)(1)`$ and
$`F(g)(p)=\chi(p)^{-1}f(\psi(p)g)`$. Substitution gives the two equivariance relations.
The formulas commute with right translation, and smoothness follows from evaluation and
composition. $`\square`$

**Corollary (normalization).** Let $`\ell_B:B\to\mathfrak a`$ be the split logarithm and let
$`S,T`$ be disjoint sets of positive roots. Put $`\rho_D=\frac12\sum_{\alpha\in D}\alpha`$
for either set. The normalized coefficient for $`S\cup T`$ equals the coefficient for $`S`$
multiplied by $`\exp(\rho_T\circ\ell_B)`$. If this character is $`\chi\phi`$, the preceding
proposition gives normalized induction in stages. For a dominant imaginary parameter the
Levi roots $`S`$ are the positive roots on whose coroots it vanishes. The complementary
set $`T`$ consists of all roots with strictly positive imaginary coroot value.

**Proof.** Additivity of the half-sum and the exponential addition law give the coefficient
identity. Each positive coroot is a nonnegative combination of simple coroots. Under
dominance its value vanishes exactly when its support consists of vanishing simple coroots.
Every negative coroot has nonpositive value. This proves the root partition. $`\square`$

**Proposition (Levi retraction).** Let $`p:P\to L`$ have a homomorphic section $`s:L\to P`$,
let $`\ker p\subseteq B\subseteq P`$, and set $`D=s^{-1}(B)`$. For a homomorphism $`j:P\to G`$,
a representation $`\sigma`$ of $`D`$, and a character $`\chi`$ of $`P`$, induction from $`B`$ to $`G`$
with coefficient $`\chi|_B\otimes(\sigma\circ p|_B)`$ is isomorphic to induction along $`j`$
of $`\chi\otimes(\mathrm{Ind}_D^L(\sigma)\circ p)`$. For corresponding functions,

$$
 f(j(x)g)=\chi(x)F(g)(p(x))\qquad(x\in P,\space g\in G).
$$

**Proof.** The relation $`x\thinspace s(p(x))^{-1}\in\ker p`$ gives $`B=p^{-1}(D)`$. Pullback by
$`p`$ identifies the inner induced functions on $`L`$ with those on $`P`$. Apply evaluation
in stages. $`\square`$

**Lemma (descent of the inducing coefficient).** Suppose a homomorphism $`q:B\to D`$ has a homomorphic section
$`i`$, $`m:B\to M`$ is a homomorphism trivial on $`\ker q`$, and $`r:B\to T_0`$ is a Cartan retraction with
$`\ker q\subseteq\ker r\subseteq\ker\ell_B`$. Suppose each $`r(b)`$ equals $`r(ka(X))`$ for
a compact Cartan element $`k`$ and a split element $`a(X)`$ with $`\ell_B(k)=0`$ and
$`\ell_B(a(X))=X`$. If a character $`\chi_B`$ is trivial on the compact Cartan and on $`\ker r`$,
and $`\chi_B(a(X))=e^{\rho_T(X)}`$, the coefficient for $`S\cup T`$ is the pullback of the
coefficient for $`S`$ formed with $`m i,\ell_B i`$, twisted by $`\chi_B`$.

**Proof.** Since $`i(q(b))b^{-1}\in\ker q`$, both $`m`$ and $`\ell_B`$ descend through $`q`$.
Since $`ka(X)b^{-1}\in\ker r`$, one has $`\chi_B(b)=e^{\rho_T(X)}`$ and $`\ell_B(b)=X`$.
The normalization corollary applies. A continuous $`m`$ with discrete target is trivial
on every connected subgroup containing the identity. $`\square`$

**Proposition (compact realization).** Suppose $`j:B\to G`$, $`u:K\to G`$, $`r:C\to B`$ and
$`i:C\to K`$ satisfy $`jr=ui`$, and every pair $`(b,k)`$ with $`j(b)=u(k)`$ is $`(r(c),i(c))`$
for some $`c\in C`$. Suppose $`B,G,K`$ are real Lie groups, $`u`$ is smooth, and smooth maps
$`b_0:G\to B`$, $`k_0:G\to K`$ give $`g=j(b_0(g))u(k_0(g))`$. For a smooth finite-dimensional
complex representation $`\sigma`$ of $`B`$, restriction by $`u`$ identifies the smooth $`K`$-finite
part of $`\mathrm{Ind}_j(\sigma)`$ with the smooth locally finite part of
$`\mathrm{Ind}_i(\sigma r)`$. Here smooth local finiteness means that each vector belongs
to a finite-dimensional invariant subspace on which the group acts smoothly.

**Proof.** Extend $`w`$ by $`f(j(b)u(k))=\sigma(b)w(k)`$. Two factorizations differ by a pair
$`(r(c),i(c))`$, so equivariance makes the values equal. The chosen smooth factors exhibit a
smooth inverse to restriction. Both maps intertwine the compact action. For finite-dimensional
coefficients a smooth function with finite orbit span belongs to its smooth locally finite
part. $`\square`$

**Corollary (compact induction in stages).** For $`M\xrightarrow{i}C\xrightarrow{j}K`$ with
$`C,K`$ Lie groups and $`j`$ smooth, smooth locally finite induction in two stages agrees with
induction along $`ji`$. An equivariant isomorphism $`a`$ of the inner coefficient with its smooth
locally finite realization gives the comparison $`v\mapsto[k\mapsto a(v(k))(1)]`$.

**Proof.** Apply the evaluation formula with $`\chi=1`$. For the inverse, the inner value at
$`k`$ is the evaluation at the identity of a $`K`$-translate. Evaluation intertwines the
restricted $`C`$-action, so it sends each finite smooth $`K`$-subrepresentation to a finite
smooth $`C`$-subrepresentation. Applying $`a`$ and $`a^{-1}`$ pointwise proves the last assertion.
For a finite product the compact intersection is $`\prod_i(B_i\cap K_i)`$ by coordinatewise
equality. Under a surjection of inducing groups with pulled-back action and coefficient, the
equivariance conditions on compact functions coincide. $`\square`$

**Proposition (restriction to a Levi subgroup).** Let $`B,L\subseteq P\subseteq G`$ and
$`P\cap K\subseteq L`$. Put $`B_L=B\cap L`$ and $`K_L=L\cap K`$. Suppose the ambient maps $`b,k`$
are smooth, $`g=b(g)k(g)`$ with values in $`B,K`$, and the inclusions of $`L,B_L,K_L`$ have the
compatible finite-dimensional Lie structures and subgroup topologies. If $`B_L,K_L`$ are immersed
in $`G`$, the restrictions to $`L`$ are smooth factor maps into $`B_L,K_L`$. This also holds for
smooth inclusions with injective differential. One has $`B_L\cap K_L=B\cap K`$.

**Proof.** For $`l\in L`$, $`k(l)=b(l)^{-1}l\in P\cap K\subseteq L`$, hence $`b(l)\in B_L`$.
The restrictions are continuous into the subgroup topologies and smooth in immersion charts.
The constant rank theorem gives those charts under the differential hypothesis. The equality
of compact intersections follows from $`B\cap K\subseteq P\cap K`$. The subgroup of $`L`$ lying
over $`B`$ carries the Lie charts transported from $`B\cap L`$ by their canonical homeomorphism.
Its inclusion into $`L`$ is a continuous homomorphism of real Lie groups, hence smooth. $`\square`$

**Corollary.** Suppose $`G`$ is Hausdorff, $`L`$ is closed, $`K`$ is compact, and
$`m:B\to B\cap K`$ is a continuous retraction with finite range and contractible kernel.
Suppose also that $`m(b(g))=1`$, that $`\ell_B`$ is smooth and zero on $`B\cap K`$, and that the
Levi retraction is given by specialization of conjugation by a cocharacter of the split
torus in $`B`$. Then the restricted inducing data satisfy the same identities on $`L`$,
and the kernel of $`m|_{B_L}`$ is contractible, simply connected and locally path connected.

**Proof.** Let $`b\in B`$. The cocharacter conjugation curve of $`b`$ extends to the affine
line because $`b\in P`$. At every nonzero real parameter its value lies in $`B`$, so it
factors through the closed immersion of $`B`$ on the entire affine line. The real curve
is continuous because its evaluation under every regular function is polynomial.
Consequently its image under $`m`$ is constant. The values at $`0`$ and $`1`$ are $`p(b)`$
and $`b`$, respectively, so $`p(b)\in B_L`$ and $`m(p(b))=m(b)`$. Since $`p`$ fixes $`B_L`$, it
restricts to a retraction of $`\ker m`$ onto the Levi kernel. The Levi kernel is therefore
contractible. It is open in $`B_L`$ because $`B\cap K`$ is discrete, so it is locally path
connected. The equality of compact intersections identifies the finite Cartan groups.
$`\square`$

**Lemma (passage to a covering group).** Let $`q:\widetilde G\to G`$ be a topological central
double cover of Hausdorff groups. Let $`\widetilde p:q^{-1}(P)\to q^{-1}(L)`$ and $`p:P\to L`$
be compatible continuous Levi retractions. Projection identifies $`\ker\widetilde p`$
homeomorphically with $`\ker p`$.

**Proof.** For $`x\in\ker p`$, send $`x`$ to $`\widetilde x\thinspace\widetilde p(\widetilde x)^{-1}`$ for
any lift $`\widetilde x`$. The retraction fixes $`\ker q\subseteq q^{-1}(L)`$, so the expression
is independent of the lift. It is continuous on evenly covered neighborhoods and is inverse
to projection on the kernels. For $`B=p^{-1}(D)`$, restricting the domain to $`B`$ and the target
to $`D`$ leaves the same kernel with the subgroup topology. Thus the normalized covering Borel
has the pulled-back logarithm and compatible finite Cartan retraction, with the asserted kernel
properties under the preceding hypotheses. $`\square`$

**Corollary (identity component of a factor).** Let $`H`$ be a finite-dimensional real Lie group with the smooth Borel and compact factorizations above. The pullbacks of these two groups
to the identity component are open subgroups. If the normalized Borel factor lies in the
connected retraction kernel, the factors restrict to the identity component and the inducing
kernel is preserved. In the induced charts the Borel inclusion is a local diffeomorphism.

**Proof.** For $`g`$ in the identity component the compact factor is $`b(g)^{-1}g`$ in that component.
The Borel tangent isomorphism preserves the Borel differential image and, by the chain rule,
the surjectivity and positive-root trace formula for the logarithmic differential. A connected
kernel of finite index gives finitely many components. $`\square`$

**Proposition (differentiated comparison).** In the Levi retraction proposition suppose $`j,p,\chi`$
are smooth. Let $`L=DK_L`$ and let $`s_K:K_L\to P`$ satisfy $`p(s_K(k))=k`$ and $`\chi(s_K(k))=1`$.
Suppose $`f`$ in the single induction and $`w`$ in the Levi induction are smooth and
$`f(j(s_K(k)))=w(k)`$ for $`k\in K_L`$. If $`d\pi_G,d\pi_L`$ differentiate right translation, then
for every $`Y\in\mathrm{Lie}(P)`$ and $`k\in K_L`$,

$$
 (d\pi_G(dj(Y))f)(j(s_K(k)))=(d\pi_L(dp(Y))w)(k)+d\chi(Y)w(k).
$$

The values on $`K_L`$ determine the resulting Levi inducing function on all of $`L`$.

**Proof.** Write $`f(g)=F(g)(1)`$ by evaluation in stages. The hypotheses imply $`F(1)=w`$ on
$`K_L`$, hence on $`L`$ by $`D`$-equivariance. Thus $`f(j(x))=\chi(x)w(p(x))`$. Substitute
$`x=s_K(k)y`$ and differentiate in $`y`$ at $`1`$. The product rule gives the formula. $`\square`$

**Corollary.** In the compact Levi comparison suppose the inducing character is trivial on
$`K_L`$, and the smooth factorizations and inducing actions required on $`G,L`$ hold. The
isomorphism $`E`$ from iterated compact induction to the ambient smooth $`K`$-finite representation
satisfies $`(Ev)(k)=v(k)(1)`$. Transport its differentiated ambient action by $`E`$, writing
$`A(X)=E^{-1}d\pi_G(X)E`$. Then $`A`$ is covariant under $`K`$, agrees on compact directions with the
compact differential, and

$$
 (A(dj(Y))v)(1)=d\pi_L(dp(Y))v(1)+d\chi(Y)v(1).
$$

**Proof.** The common compact intersection has equal inducing coefficients. Compact restriction
and compact induction in stages therefore give $`E`$ with its stated evaluation. Conjugation
gives covariance, and differentiating on each finite smooth $`K`$-subrepresentation identifies
the compact differential. By compact equivariance, $`(Ev)(j(s_K(k)))=v(1)(k)`$, and the same
identity holds for $`A(dj(Y))v`$. Apply the preceding proposition and extend by $`D`$-equivariance.
In particular a compact Frobenius vector $`k\mapsto a(\mu(k)v)`$ attached to a compact type
$`\mu`$ and a Cartan intertwiner $`a`$ extends to an ambient function with identity value $`a(v)`$.
[Evaluation in stages](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/coinduced_transitivity.md). $`\square`$

The reference edition records the separate assertions. [originalLeviRetraction_ker_le_borelRadical](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalParabolicKernelInBorel.lean#L39).

The reference edition gives the corresponding [Lie structure on the inverse image](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviSubgroupLieStructure.lean#L21).

The following proofs are preserved in the earlier Lean edition.

- [`CoveringLeviRetractionKernel.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CoveringLeviRetractionKernel.lean#L20)
- [`ImaginaryLeviPositiveRoots.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ImaginaryLeviPositiveRoots.lean#L19)
- [`LeviBorelCompactIntersection.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviBorelCompactIntersection.lean)
- [`LeviBorelProjectionKernel.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviBorelProjectionKernel.lean#L13)

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedInductionStages.lean#L212) includes supplementary proofs for this entry.
