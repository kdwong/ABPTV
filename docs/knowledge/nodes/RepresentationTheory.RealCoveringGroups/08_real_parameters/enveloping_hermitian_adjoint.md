---
id: unitary_shimura.enveloping_hermitian_adjoint
title: The Adjoint Involution and Infinitesimal Characters
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.invariant_hermitian_forms
- unitary_shimura.infinitesimal_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexEnvelopingAdjoint
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingHermitianInfinitesimalCharacter
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AdjointHarishChandraTransport
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AdjointOppositeHarishChandra
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterCovariance
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraProjectionCovariance
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOppositeCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AdjointNormalizedInfinitesimalCharacter
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactWeylInfinitesimalCovariance
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringWeylReflectionRepresentatives
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalHermitianParameterOrbit
  declarations:
  - Langlands.RealCoveringGroups.complexificationConjugation
  - Langlands.RealCoveringGroups.complexificationConjugation_tmul
  - Langlands.RealCoveringGroups.complexificationConjugation_smul
  - Langlands.RealCoveringGroups.complexificationConjugation_involutive
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_add
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_neg
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_mul
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_ι
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_algebraMap
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_involutive
  - Langlands.RealCoveringGroups.complexEnvelopingCenterAdjoint
  - Langlands.RealCoveringGroups.complexEnvelopingCenterAdjoint_coe
  - Langlands.RealCoveringGroups.complexEnvelopingCenterAdjoint_algebraMap
  - Langlands.RealCoveringGroups.complexEnvelopingCenterAdjoint_involutive
  - Langlands.RealCoveringGroups.adjointInfinitesimalCharacter
  - Langlands.RealCoveringGroups.adjointInfinitesimalCharacter_apply
  - Langlands.RealCoveringGroups.adjointInfinitesimalCharacter_involutive
  - Langlands.RealCoveringGroups.sesquilinearPairing_envelopingAdjoint
  - Langlands.RealCoveringGroups.infinitesimalCharacter_eq_adjoint_of_invariantPairing
  - Langlands.RealCoveringGroups.infinitesimalCharacter_eq_adjoint_of_unitarizable
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_zero
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_one
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_sub
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_smul
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_mem_rightSpan_of_mem_leftSpan
  - Langlands.RealCoveringGroups.complexificationConjugation_complexificationLieHom
  - Langlands.RealCoveringGroups.complexEnvelopingAdjoint_envelopingMap
  - Langlands.RealCoveringGroups.adjointCartanLieCharacter
  - Langlands.RealCoveringGroups.adjointCartanLieCharacter_one_tmul
  - Langlands.RealCoveringGroups.lift_adjointCartanLieCharacter
  - Langlands.RealCoveringGroups.adjointEnvelopingProjection
  - Langlands.RealCoveringGroups.adjointEnvelopingProjection_right_congruence
  - Langlands.RealCoveringGroups.adjointInfinitesimalCharacter_eq_lift_adjointProjection
  - Langlands.RealCoveringGroups.adjointInfinitesimalCharacter_opposite_split_chamber
  - Langlands.RealCoveringGroups.infinitesimalCharacter_eq_of_covariantLieAutomorphism
  - Langlands.RealCoveringGroups.envelopingCenterMapOfLieEquiv_coe
  - Langlands.RealCoveringGroups.envelopingCenterMapOfLieEquiv_symm_apply
  - Langlands.RealCoveringGroups.infinitesimalCharacter_comp_envelopingCenterMap
  - Langlands.RealCoveringGroups.harishChandraProjection_comp_envelopingCenterMap
  - Langlands.RealCoveringGroups.lift_comp_envelopingMapEquiv
  - Langlands.RealCoveringGroups.positiveRootSubalgebra_mapsTo_opposite_of_weyl
  - Langlands.RealCoveringGroups.halfSum_comp_coweightEquiv_opposite
  - Langlands.RealCoveringGroups.normalizedInfinitesimalCharacter_eq_negConj_of_unitarizable
  - Langlands.RealCoveringGroups.exists_covariant_compact_weyl_automorphism
  - Langlands.RealCoveringGroups.exists_covering_reflection_representatives_of_projected
  - Langlands.RealCoveringGroups.original_normalizedParameter_mem_weylOrbit_negConj_of_unitarizable
---

**Proposition (the adjoint on the enveloping algebra).** Let $\mathfrak l$ be a real Lie algebra,
put $\mathfrak g=\mathfrak l_{\mathbb C}$, $A=U(\mathfrak g)$, and $Z=Z(A)$. Write $X\mapsto\bar X$
for conjugation relative to $\mathfrak l$ and $\iota:\mathfrak g\to A$ for the canonical map. There
is a unique conjugate-linear algebra anti-involution $\dagger$ satisfying
$\iota(X)^\dagger=-\iota(\bar X)$. It preserves $Z$. For a complex algebra character $\chi$ of $Z$,
its adjoint is the character $\chi^\dagger(z)=\overline{\chi(z^\dagger)}$.

**Proof.** The indicated map on generators is a complex Lie homomorphism to the opposite algebra
with conjugated complex scalars. The universal property gives the anti-homomorphism. Its square
fixes the scalars and Lie generators, hence is the identity. It carries central elements to central
elements. On the commutative center the two conjugations in $\chi^\dagger$ give a complex algebra
homomorphism. $\square$

**Proposition.** Suppose $\mathfrak g$-modules $V,W$ have infinitesimal characters $\chi,\psi$ and a
nonzero pairing $b:V\times W\to\mathbb C$, conjugate-linear in the first variable and linear in the
second. If $b(Xv,w)+b(v,Xw)=0$ for all $X\in\mathfrak l$, then $\psi=\chi^\dagger$. In particular,
$\chi=\chi^\dagger$ for a nonzero unitarizable module. Moreover, if $T$ is an invertible linear
operator on a nonzero module with character $\chi$ and $T(Xv)=f(X)T(v)$ for a complex Lie
automorphism $f$, then $\chi\circ U(f)|_Z=\chi$.

**Proof.** Sesquilinearity gives $b(uv,w)=b(v,u^\dagger w)$ on scalars and Lie generators. Reversal
of products extends the formula to $A$. At $u=z^\dagger$ it gives
$\chi^\dagger(z)b(v,w)=\psi(z)b(v,w)$, and a nonzero value of $b$ permits cancellation. Apply this
to the invariant inner product for the unitary assertion. The intertwining identity likewise extends
multiplicatively to $A$. On a central element $z$ it yields $\chi(z)T(v)=\chi(U(f)z)T(v)$, which
proves the last assertion. $\square$

**Proposition (the adjoint of a central projection).** Let $F:U(\mathfrak a)\to A$ be induced by the
complexification of a real Lie homomorphism $\mathfrak a_0\to\mathfrak l$, where $\mathfrak
a=(\mathfrak a_0)_{\mathbb C}$. For a conjugation-stable complex Lie subalgebra $\mathfrak
n\subseteq\mathfrak g$, put $S_\ell=\operatorname{span}_{\mathbb C}\{\iota(X)u:X\in\mathfrak n,\
u\in A\}$ and $S_r=\operatorname{span}_{\mathbb C}\{u\iota(X):X\in\mathfrak n,\ u\in A\}$. Let
$p:Z\to U(\mathfrak a)$ be a complex algebra homomorphism with $z-F(p(z))\in S_\ell$ for every $z$.
Then $p^\dagger(z)=p(z^\dagger)^\dagger$ defines a complex algebra homomorphism with
$z-F(p^\dagger(z))\in S_r$. For a Lie character $\lambda:\mathfrak a\to\mathbb C$, let
$\operatorname{ev}_\lambda$ be its enveloping extension and put
$\lambda^\dagger(X)=-\overline{\lambda(\bar X)}$. Then
$$
(\operatorname{ev}_\lambda\circ p)^\dagger=\operatorname{ev}_{\lambda^\dagger}\circ p^\dagger .
$$

**Proof.** The maps $F$ and $\dagger$ commute on real Lie generators, hence everywhere. Reversal of
products sends $S_\ell$ to $S_r$. Apply $\dagger$ to the congruence for $z^\dagger$. The two
adjoints in $p^\dagger$ reverse multiplication twice and conjugate scalars twice. The equality
$\operatorname{ev}_{\lambda^\dagger}(u)=\overline{\operatorname{ev}_\lambda(u^\dagger)}$ holds on
scalars and generators and extends by multiplicativity. Evaluation on $p^\dagger(z)$ gives the
claim. $\square$

**Corollary.** Let $\mathfrak l$ be finite-dimensional and semisimple,
and let $\mathfrak a_0$ be a split Cartan subalgebra. Choose
$H\in\mathfrak a_0$ such that $\alpha(H)\ne 0$ for every root $\alpha$.
Take the positive roots to be those with $\alpha(H)>0$. Write $p_H$
for the Harish–Chandra projection characterized by the congruence
with $S_\ell$ for the sum of the positive root spaces, and define
$p_{-H}$ with the opposite positive roots. For every complex Lie character
$\lambda$ of $\mathfrak a=\mathbb C\otimes_{\mathbb R}\mathfrak a_0$,
$$
(\operatorname{ev}_\lambda\circ p_H)^\dagger
   =\operatorname{ev}_{\lambda^\dagger}\circ p_{-H},
\qquad
\lambda^\dagger(X)=-\overline{\lambda(X)}
\quad(X\in\mathfrak a_0).
$$

**Proof.** The positive root sum for $H$ is the complexification of the
real positive root sum. Thus the preceding proposition applies to the
inclusion of $\mathfrak a_0$ and to $p_H$. The congruence for
$p_H^\dagger$ has the positive generators for $H$ on the right.
The triangular characterization of $p_{-H}$ permits the positive
generators for $-H$ on the left and the negative generators for $-H$
on the right. Both $p_H^\dagger$ and $p_{-H}$ satisfy this
characterization. Uniqueness gives $p_H^\dagger=p_{-H}$, and the
evaluation identity yields the result. $\square$

**Proposition.** Let $\mathfrak g$ be a finite-dimensional complex
semisimple Lie algebra with Cartan subalgebra $\mathfrak h$. For
$H\in\mathfrak h$ with $\operatorname{Re}\alpha(H)\ne 0$ for every
root $\alpha$, let $\mathfrak n_H$ be the sum of the root spaces for
which $\operatorname{Re}\alpha(H)>0$, and let $\rho_H$ be half the sum
of their roots. Suppose that the action $e$ on $\mathfrak h$ of a Weyl
element carries $H$ to the opposite chamber. Then
$\rho_H\circ e=-\rho_H$. If a Lie automorphism $f$ of $\mathfrak g$
restricts to $e$, it carries $\mathfrak n_H$ into $\mathfrak n_{-H}$,
and the projections defined by the two positive systems satisfy
$$
p_{-H}\circ U(f)|_Z = U(e)\circ p_H .
$$

**Proof.** The map $\alpha\mapsto-\alpha\circ e$ permutes the
positive roots for $H$, so summing yields $\rho_H\circ e=-\rho_H$.
For a root $\alpha$ positive at $H$, the automorphism $f$ carries
$\mathfrak g_\alpha$ into $\mathfrak g_{\alpha\circ e^{-1}}$ by the
root-space bracket equation. The root $\alpha\circ e^{-1}$ is
positive at $eH$, hence positive at $-H$. It follows that $U(f)$
carries the left-generator span for $H$ into that for $-H$.
The inclusions of $U(\mathfrak h)$ into $U(\mathfrak g)$ commute with
the maps induced by $e$ and $f$. Thus $U(e)\circ p_H\circ U(f^{-1})|_Z$
satisfies the defining congruence of $p_{-H}$. Uniqueness of that
projection proves the displayed identity. $\square$

**Corollary.** Let $\mathfrak l$ be finite-dimensional split semisimple
with split Cartan $\mathfrak a_0$, and choose the positive roots using
a regular $H\in\mathfrak a_0$. For a real-linear parameter
$\nu\colon\mathfrak a_0\to\mathbb C$, write $\chi_\nu$ for the
character obtained by evaluating $p_H$ at the complex-linear
extension of $\nu+\rho_H$. Suppose a nonzero unitarizable module $V$
has infinitesimal character $\chi_\nu$. Suppose further that every
Weyl action $e$ on the complexified Cartan is realized by a Lie
automorphism $f$ and a linear automorphism $T$ of $V$ with
$T(Xv)=f(X)T(v)$. Then $\chi_\nu=\chi_{-\overline\nu}$.

**Proof.** Choose a Weyl element carrying the chamber of $H$ to
its opposite. Let $e$ and $f$ be as in the preceding proposition.
Adjoint invariance and covariance of $\chi_\nu$ give
$\chi_\nu=\chi_\nu^\dagger\circ U(f)|_Z$. The opposite-chamber
evaluation of $\chi_\nu^\dagger$ has weight
$-\overline\nu-\rho_H$ on the real Cartan. The preceding projection
identity transports this evaluation to $p_H$ by precomposing the
complex-linear weight with $e$. Since $\rho_H\circ e=-\rho_H$, the
transported weight is the Weyl transform of the complex-linear
extension of $-\overline\nu$ plus $\rho_H$. Weyl invariance of
normalized Harish–Chandra evaluation now gives
$\chi_\nu=\chi_{-\overline\nu}$. $\square$

For a Harish–Chandra module, representatives of the real root
reflections in the compact group give the automorphisms in the
preceding corollary. Their products realize every Weyl action
on the complexified Cartan. For a representative $k$, the required
$f$ is the complexified adjoint of $k$, and $T$ is the action of $k$
on the module. Compatibility of the Lie and compact actions
gives the intertwining identity.

**Proposition.** Let $q\colon\widetilde G\to G$ be a smooth covering
homomorphism with differential $r$ at the identity. Let $\mathfrak a_0$
be a split Cartan of the semisimple real Lie algebra of $G$, and let
$\widetilde{\mathfrak a}_0=r^{-1}(\mathfrak a_0)$. Suppose that
every root reflection on $\mathfrak a_0$ is realized by the projection
of an element of a subgroup $\widetilde K\subseteq\widetilde G$.
Then every root reflection on $\widetilde{\mathfrak a}_0$ is realized
by an element of $\widetilde K$.

**Proof.** Each root on $\widetilde{\mathfrak a}_0$ is the pullback
of a root on $\mathfrak a_0$, and $r$ carries its coroot to the
corresponding coroot downstairs. Choose an element $k$ whose
projection realizes the reflection downstairs. For each
$X\in\widetilde{\mathfrak a}_0$, the identity
$r(\operatorname{Ad}(k)X)=\operatorname{Ad}(q(k))r(X)$
and the coroot correspondence give the reflected vector after
applying $r$. Injectivity of $r$ gives the reflection formula
upstairs. $\square$

**Corollary.** Suppose a nonzero unitarizable Harish–Chandra module has
the infinitesimal character of the original normalized parameter
$\nu$ in the inducing Cartan coordinates. Suppose that the compact
group realizes the root reflections of the split Cartan. Then
$\nu=w\cdot(-\overline\nu)$ for some element $w$ of the original
Weyl group.

**Proof.** In the original coordinates the evaluating weight restricts
to $\nu+\rho_H$, with $\rho_H$ real on the real Cartan. The corresponding
weight for $-\overline\nu$ is the complex-linear extension of
$-\overline\nu+\rho_H$. The compact Weyl representatives implement
the Weyl actions on the Cartan, so the two evaluating weights give
equal central characters by the same-chamber comparison above.
The [[node:unitary_shimura.infinitesimal_character|classification of normalized infinitesimal characters]]
in the original inducing coordinates gives the stated Weyl relation.
$\square$
