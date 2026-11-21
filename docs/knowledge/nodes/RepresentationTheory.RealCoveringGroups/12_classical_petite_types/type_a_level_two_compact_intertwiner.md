---
id: unitary_shimura.type_a_level_two_compact_intertwiner
title: Rank-one invertibility on spherical compact multiplicities
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.linear_pseudospherical_criteria
- unitary_shimura.type_a_rank_one_level_two_kernel
- unitary_shimura.type_a_real_compact_rank_one_kernel
- unitary_shimura.type_a_real_sine_moments
- unitary_shimura.periodic_compact_spectrum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeALevelTwoCompactIntertwiner
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAContinuousCompactIntertwiner
  declarations:
  - Langlands.RealCoveringGroups.realSineKernel_normalized_integral_of_periodicLevelTwo
  - Langlands.RealCoveringGroups.compact_realSineKernel_normalized_comp_eval_of_levelTwo
  - Langlands.RealCoveringGroups.exists_continuousOn_compact_realSineKernel_normalized
  - Langlands.RealCoveringGroups.exists_compact_evenSineKernel_intertwiner_bijective_on_level_two
  - Langlands.RealCoveringGroups.exists_compact_realSineKernel_intertwiner_bijective_on_level_two
verification:
  alignment: pending
---

# Rank-one invertibility on spherical compact multiplicities

**Proposition.** Let $K$ be a real Lie group, $C$ a subgroup, and
$r\colon\mathbb R\to K$ a smooth one-parameter subgroup satisfying
$r(2\pi)=1$. Suppose $r(\pi)\in C$ and each element of $C$ conjugates
$r(t)$ either to $r(t)$ for all $t$ or to $r(-t)$ for all $t$.
Let $P$ consist of the smooth complex-valued functions on
$C\backslash K$ whose right translates span a finite-dimensional
space. Let $V$ be a finite-dimensional
smooth representation of $K$ in which the rotation weights of $r$
lie in $[-2,2]$. For each integer $n>0$ the compact convolution
$$
(Tf)(u)=\int_0^\pi \sin(t)^{2n} f(r(t)u)\,dt
$$
induces an automorphism of $\operatorname{Hom}_K(V,P)$ by composition.

**Proof.** Let $\ell_f(v)=f(v)(1)$ for $f\in\operatorname{Hom}_K(V,P)$.
Equivariance gives $f(v)(k)=\ell_f(kv)$. In particular $f$ is
determined by $\ell_f$ and the multiplicity space is finite-dimensional.
If $T\circ f=0$, then for a rotation weight vector $v$ of weight $k$,
$$
0=(T(f(v)))(1)=\ell_f(v)\int_0^\pi\sin(t)^{2n}\exp(\mathrm i kt)\,dt.
$$
Periodicity implies that the weights are integers and that the
corresponding eigenspaces span $V$. At odd weights $\ell_f(v)=0$
since $r(\pi)$ acts as $-1$ on $v$ and fixes $\ell_f$.
For weights $0,2,-2$, the displayed integral is respectively the
positive mass and $-n/(n+1)$ times the mass. Thus $\ell_f$ vanishes
identically and $f=0$. Injectivity implies surjectivity on the
finite-dimensional multiplicity space. $\square$

**Proposition.** Let $r$ and $V$ be as above, and let
$\ell\colon V\to\mathbb C$ be a linear functional invariant under
$r(\pi)$. For $v\in V$ and $\nu>0$, put
$F_v(t)=\ell(r(t)v)$. The normalized sine integral at $v$ is
$(F_v(0)+\nu F_v(\pi/2))/(1+\nu)$.

**Proof.** The rotation eigenspaces span $V$ and have integral weights.
Because $\ell$ is fixed by $r(\pi)$, it annihilates the two odd weights.
The remaining weights are $0,2,-2$. Apply the normalized sine moment
formula to $F_v$. $\square$

**Corollary.** In the preceding compact realization, for
$f\in\operatorname{Hom}_K(V,P)$ and $v\in V$, the operator normalized
by its spherical scalar satisfies
$$
J(\nu-1)^{-1}(T_\nu f(v))(1)
=\frac{f(v)(1)+\nu f(v)(r(\pi/2))}{1+\nu},
\qquad \nu>0.
$$

**Proof.** Evaluation gives the functional $\ell_f$ above. It is fixed
by $r(\pi)$, and equivariance identifies $\ell_f(r(t)v)$ with
$f(v)(r(t))$. Apply the proposition. $\square$

**Corollary.** On $W=\operatorname{Hom}_K(V,P)$, let $L_1$ be the
map obtained from the sine integral at coroot value one by dividing
by its spherical mass. There is a continuous family $L_s$, $s\geq0$,
of endomorphisms of $W$, with $L_0=I$, which agrees for $s>0$ with
the normalized sine integral at $s$.

**Proof.** Set
$$
L_s=\frac{(1-s)I+2sL_1}{1+s}.
$$
The preceding evaluation identity gives this formula for the
normalized sine integral, since a compact intertwining map is
determined by its evaluations at the identity. Its coefficients
in any basis of $W$ are continuous on $[0,\infty)$, and insertion
of $s=0$ gives the identity. $\square$

**Proposition.** Under the same hypotheses on $K$, $C$, $r$, $P$, and
$V$, let $\nu>0$ with $\nu\ne1$. The convolution
$$
(Tf)(u)=\int_0^\pi \sin(t)^{\nu-1}f(r(t)u)\,dt
$$
induces an automorphism of $\operatorname{Hom}_K(V,P)$
by composition.

**Proof.** The integrability and compact equivariance of $T$ follow
from the real compact rank-one comparison. The preceding proof uses
only the nonvanishing of the coefficients at $0,2,-2$. These
coefficients are $J(\nu-1)$ and $(1-\nu)J(\nu-1)/(1+\nu)$, with the
latter value occurring at both nonzero weights. Since $\nu\ne1$ and
$J(\nu-1)>0$, the same evaluation argument proves the assertion.
$\square$
