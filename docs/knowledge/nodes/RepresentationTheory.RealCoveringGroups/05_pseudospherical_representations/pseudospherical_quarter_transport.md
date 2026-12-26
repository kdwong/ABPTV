---
id: unitary_shimura.pseudospherical_quarter_transport
title: Transport of the prescribed action by quarter rotations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.pseudospherical_endpoint_relations
- unitary_shimura.root_endpoint_and_weyl_comparisons
- unitary_shimura.semisimple_root_normalization
- unitary_shimura.transported_root_rotations
- unitary_shimura.compact_rotation_generation
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.pseudospherical_types
- unitary_shimura.finite_representation_graph_integration
- unitary_shimura.lie_group_exponential
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, pp. 716-718
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactLieAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalEndpointIntegration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalQuarterTransport
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizedTransport
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalIntegratedRotations
  declarations:
  - Langlands.RealCoveringGroups.finiteRepresentationDifferential_mul_of_curve_intertwines
  - Langlands.RealCoveringGroups.mul_rotation_of_endpointOperator
  - Langlands.RealCoveringGroups.quarter_rotation_mul_eq_of_projected_conj
  - Langlands.RealCoveringGroups.differential_eq_endpointOperator_of_conjugate_curves
  - Langlands.RealCoveringGroups.pseudospherical_rotation_agreement_of_simple_roots
  - Langlands.RealCoveringGroups.prescribedRootElements_sq_eq_one_or_kernel
  - Langlands.RealCoveringGroups.normalizedQuarterRotation_conj_eq_or_reverse
  - Langlands.RealCoveringGroups.normalized_pseudospherical_rotation_agreement_of_simple_roots
  - Langlands.RealCoveringGroups.exists_integrated_normalized_pseudospherical_rotations
verification:
  alignment: pending
---

# Transport of the prescribed action by quarter rotations

Let $`p:\widehat K\to K`$ be a covering homomorphism of real Lie groups
and let $`j:M\to K`$ be an injective group homomorphism. Let $`\delta`$ and
$`\mu`$ be representations of $`M`$ and $`\widehat K`$, respectively, on a
finite-dimensional complex space $`V`$. Assume that $`\mu`$ is smooth. For
$`m\in M`$ write

$$
D(m)=\tfrac14\bigl(\delta(m)-\delta(m^{-1})\bigr).
$$

Fix $`z\in M`$ with $`\delta(z)=-1`$, where scalars denote scalar operators.

**Lemma.** Let $`\gamma:\mathbb R\to\widehat K`$ be a smooth one-parameter
subgroup with tangent $`Z=\gamma'(0)`$, and put $`r=p\circ\gamma`$. Let
$`m,n\in M`$ satisfy $`j(m)=r(\pi)`$ and $`m^2\in\lbrace1,z\rbrace`$, and assume that
$`\delta(m)`$ has no eigenvalue $`-1`$ and that $`d\mu(Z)=D(m)`$. If
$`j(n)r(t)j(n)^{-1}=r(\epsilon t)`$ for all $`t`$ and some
$`\epsilon\in\lbrace1,-1\rbrace`$, then

$$
\delta(n)\mu(\gamma(t))=\mu(\gamma(\epsilon t))\delta(n)
\qquad(t\in\mathbb R).
$$

In particular, if $`y\in M`$ satisfies
$`j(y)=r(\pi/2)j(n)r(\pi/2)^{-1}`$, then

$$
\mu(\gamma(\pi/2))\delta(n)=\delta(y)\mu(\gamma(\pi/2)).
$$

**Proof.** Evaluation at $`\pi`$ gives $`nmn^{-1}=m^\epsilon`$ by
injectivity of $`j`$. Hence $`\delta(n)D(m)\delta(n)^{-1}=\epsilon D(m)`$.
By the [[node:unitary_shimura.pseudospherical_endpoint_relations|endpoint calculation]],
the eigenspaces of $`D(m)`$ span $`V`$. For an eigenvector $`v`$ of eigenvalue
$`a`$, the vector $`\delta(n)v`$ has eigenvalue $`\epsilon a`$, so the scalar
orbit equation gives the asserted equality on $`v`$ and hence on $`V`$.

Put $`u=r(\pi/2)`$ and $`U=\mu(\gamma(\pi/2))`$. If $`\epsilon=1`$, then $`u`$
commutes with $`j(n)`$, so $`y=n`$, and $`U`$ commutes with $`\delta(n)`$. If
$`\epsilon=-1`$, then $`j(n)u^{-1}=uj(n)`$, so
$`uj(n)u^{-1}=u^2j(n)=j(mn)`$. The corresponding operator identity is
$`\delta(n)U^{-1}=U\delta(n)`$, so $`U\delta(n)U^{-1}=U^2\delta(n)`$.
The endpoint calculation gives $`U^2=\delta(m)`$, and injectivity of $`j`$
gives $`y=mn`$. $`\square`$

**Proposition.** Let $`I`$ index a finite reduced crystallographic root
system, with base indexed by $`J\subseteq I`$. Write $`s_k i`$ for the
reflection of root $`i`$ in root $`k`$. For each $`i\in I`$, let
$`\gamma_i:\mathbb R\to\widehat K`$ be a smooth one-parameter subgroup
with tangent $`Z_i=\gamma_i'(0)`$, write $`r_i=p\circ\gamma_i`$, and choose
$`m_i\in M`$ with $`j(m_i)=r_i(\pi)`$. Suppose $`m_i^2\in\lbrace1,z\rbrace`$ and
$`\delta(m_i)`$ has no eigenvalue $`-1`$ for every $`i`$. Assume the following
relations among the projected curves.

- For every $`k\in J`$ and $`n\in M`$, conjugation by $`j(n)`$ takes $`r_k(t)`$
  to $`r_k(\epsilon t)`$ for some sign $`\epsilon`$ independent of $`t`$.
- For each $`i\in I`$, the curves $`r_i`$ and $`r_{s_i i}`$ agree up to reversal
  of the parameter.
- For every $`k\in J`$ and $`i\in I`$, conjugation by $`r_k(\pi/2)`$ takes
  $`r_i(t)`$ to $`r_{s_k i}(\epsilon t)`$ for some sign $`\epsilon`$
  independent of $`t`$.

If $`d\mu(Z_i)=D(m_i)`$ for every $`i\in J`$, then for every $`i\in I`$ one has
$`d\mu(Z_i)=D(m_i)`$, $`\mu(\gamma_i(\pi))=\delta(m_i)`$, and every
eigenvalue of $`\mathrm i\thinspace d\mu(Z_i)`$ has absolute value at most $`1/2`$.

**Proof.** Suppose $`d\mu(Z_i)=D(m_i)`$ and put $`l=s_k i`$ for
$`k\in J`$. Put $`g=\gamma_k(\pi/2)`$. The projected curves
$`p(g\gamma_i(t)g^{-1})`$ and $`p(\gamma_l(\epsilon t))`$ agree. Since both
lifted curves start at the identity, uniqueness of lifting gives
$`g\gamma_i(t)g^{-1}=\gamma_l(\epsilon t)`$ for all $`t`$. Evaluation at
$`t=\pi`$ gives $`p(g)j(m_i)p(g)^{-1}=j(m_l^\epsilon)`$. The first
conjugation law and the lemma, applied to the $`k`$-th rotation and to
$`n=m_i`$, show that $`\mu(g)`$ intertwines $`\delta(m_i)`$ with
$`\delta(m_l^\epsilon)`$. It therefore intertwines $`D(m_i)`$ with
$`\epsilon D(m_l)`$, since the same equality holds for the inverses of
the endpoint operators.

Differentiating the equality
$`\mu(\gamma_l(\epsilon t))\mu(g)=\mu(g)\mu(\gamma_i(t))`$ at zero gives
$`\epsilon d\mu(Z_l)\mu(g)=\mu(g)d\mu(Z_i)`$. Substitution and
invertibility of $`\mu(g)`$ give $`d\mu(Z_l)=D(m_l)`$. The sign change
$`i\mapsto s_i i`$ has the same proof with $`g=1`$ and with equality of
the projected endpoints in place of the lemma. Induction by simple
reflections and negation gives $`d\mu(Z_i)=D(m_i)`$ for every $`i`$.
The endpoint and level assertions follow from the endpoint calculation.
$`\square`$

**Corollary.** Let $`G`$ be a finite-dimensional real Lie group with a split
Cartan subalgebra $`\mathfrak a`$ and nonsingular Killing form. Suppose that
$`G`$ admits a faithful smooth representation in the units of a real
Banach algebra, that the Cartan involution negates $`\mathfrak a`$, and
that the intersection of the Borel subgroup with its image under that
involution is abelian. Let $`\widetilde G\to G`$ be a double cover with a
[[node:unitary_shimura.pseudospherical_types|normalized root family]]
$`(\phi_\alpha,\gamma_\alpha)`$, and assume that
each $`\phi_\alpha`$ integrates to a smooth homomorphism
$`f_\alpha:\mathrm{SL}_2(\mathbb R)\to G`$. Denote the compact and Cartan
subgroups of the cover by $`\widetilde K`$ and $`\widetilde M`$, and write
$`\widetilde m_\alpha=\gamma_\alpha(\pi)\in\widetilde M`$.

Let $`q:\widehat K\to\widetilde K`$ be a covering homomorphism and let
$`\widehat\gamma_\alpha`$ be smooth one-parameter subgroups lifting
$`\gamma_\alpha`$ through $`q`$. Fix a base of the root system of
$`(\mathrm{Lie}(G),\mathfrak a)`$. Let $`\delta`$ be a genuine pseudospherical
representation of $`\widetilde M`$ on $`V`$ and let $`\mu`$ be a smooth
representation of $`\widehat K`$ on the same finite-dimensional space.
If $`d\mu(\widehat\gamma_\alpha'(0))=D(\widetilde m_\alpha)`$ for every
simple root $`\alpha`$, then the equality holds at every root.
Moreover $`\mu(\widehat\gamma_\alpha(\pi))=\delta(\widetilde m_\alpha)`$,
and every eigenvalue of $`\mathrm i\thinspace d\mu(\widehat\gamma_\alpha'(0))`$ has
absolute value at most $`1/2`$.

**Proof.** The [[node:unitary_shimura.semisimple_root_normalization|coroot identity]]
identifies $`\phi_\beta(\mathrm{diag}(1,-1))`$ with $`\beta^\vee`$.
By the [[node:unitary_shimura.transported_root_rotations|adjoint formula]],
the projection of $`\gamma_\beta(\pi/2)`$ therefore acts on $`\mathfrak a`$
by the reflection $`s_\beta^\vee`$. Since
$`(s_\beta\alpha)(s_\beta^\vee H)=\alpha(H)`$ for every
$`H\in\mathfrak a`$, signed conjugation carries $`\gamma_\alpha`$ to
$`\gamma_{s_\beta\alpha}`$ up to reversal of the parameter. Taking
$`\beta=\alpha`$ gives the relation for opposite roots, since every
one-parameter subgroup commutes with its own quarter rotation.
Conjugation by each element of $`\widetilde M`$ preserves or reverses
each normalized rotation by the Cartan conjugation law.

The image of $`\widetilde m_\alpha`$ in $`G`$ is $`f_\alpha(-I_2)`$, so
$`\widetilde m_\alpha^2`$ lies in the kernel of $`\widetilde G\to G`$.
Genuineness specifies the action of the nonidentity kernel element, and
pseudosphericity excludes the eigenvalue $`-1`$ at every endpoint.
Apply the proposition with $`p=q`$ and $`j`$ the inclusion of
$`\widetilde M`$ in $`\widetilde K`$. $`\square`$

**Corollary.** Retain the normalized semisimple hypotheses of the preceding
corollary and suppose that $`\widetilde K`$ is connected. Let
$`D_0:\mathrm{Lie}(\widetilde K)\to\mathrm{End}_{\mathbb C}(V)`$ be
a homomorphism of real Lie algebras such that
$`D_0(\gamma_\alpha'(0))=D(\widetilde m_\alpha)`$ for every simple root $`\alpha`$.
In the connected graph integration of the Lie algebra action, the rotations
lift to smooth one-parameter subgroups $`\widehat\gamma_\alpha`$ of period
$`4\pi`$. The integrated representation $`\mu`$ satisfies

$$
\mu(\widehat\gamma_\alpha(\pi))=\delta(\widetilde m_\alpha),\qquad
d\mu(\widehat\gamma_\alpha'(0))
=\tfrac14\bigl(\delta(\widetilde m_\alpha)-\delta(\widetilde m_\alpha^{-1})\bigr)
$$

for every root $`\alpha`$, and the level is at most $`1/2`$ on each lifted rotation.

**Proof.** Let $`q:L\to\widetilde K`$ and $`R:L\to\mathrm{GL}(V)`$ be
the projections of the
[[node:unitary_shimura.finite_representation_graph_integration|connected graph integration]].
Define $`\widehat\gamma_\alpha(t)=\exp_L(t\thinspace(dq_1)^{-1}\gamma_\alpha'(0))`$.
Naturality of the exponential gives $`q\circ\widehat\gamma_\alpha=\gamma_\alpha`$.
The graph relation gives the required simple-root differential agreement,
so the preceding corollary gives the endpoint identities and bounds for
all roots. The square of $`\widetilde m_\alpha`$ lies in the double-cover
kernel, so $`\widetilde m_\alpha^4=1`$. Consequently both $`q`$ and $`R`$ send
$`\widehat\gamma_\alpha(\pi)^4`$ to the identity. Their pair is injective,
so $`\widehat\gamma_\alpha(4\pi)=1`$. $`\square`$
