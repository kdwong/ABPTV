---
id: unitary_shimura.type_a_original_level_two_intertwiner
title: Level-two multiplicities in the original scalar principal series
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_level_two_compact_intertwiner
- unitary_shimura.linear_pseudospherical_criteria
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalLevelTwoIntertwiner
  declarations:
  - Langlands.RealCoveringGroups.original_principalSeries_level_two_bijective_of_compact_integral
  - Langlands.RealCoveringGroups.original_principalSeries_level_two_bijective_of_real_compact_integral
verification:
  alignment: pending
---

# Level-two multiplicities in the original scalar principal series

**Proposition.** Let $P_\nu$ and $P_\eta$ be the two normalized
scalar principal series for the same original Borel and compact
subgroups, with the smooth factorization and inducing hypotheses of
the common compact realization. Let $r$ be a smooth one-parameter
subgroup of the compact group $K$ with $r(2\pi)=1$. Suppose
$r(\pi)$ belongs to the inducing intersection $B\cap K$ and that
each element of this intersection conjugates $r(t)$ to $r(t)$
or $r(-t)$ for all $t$. Let $V$ be a smooth finite-dimensional
representation of $K$ whose rotation weights have absolute value at
most two. If $T:P_\nu\to P_\eta$ is a $K$-intertwiner whose
values on $K$ satisfy
$$
(Tf)(u)=\int_0^\pi \sin(t)^{2n}f(r(t)u)\,dt
\qquad(u\in K)
$$
for some integer $n>0$, then postcomposition by $T$ is a bijection
from $\operatorname{Hom}_K(V,P_\nu)$ to
$\operatorname{Hom}_K(V,P_\eta)$.

**Proof.** Restriction to $K$ identifies both normalized principal
series with the same compact inducing representation. The pointwise
formula identifies the transported map with the compact convolution,
since the two maps have the same values at every $u\in K$.
The compact convolution induces a bijection on the corresponding
space of equivariant maps from $V$. Transporting this bijection by
the two restriction equivalences gives the claim. $\square$

**Proposition.** Under the same hypotheses on the original scalar
principal series, suppose the compact formula for $T$ has the kernel
$\sin(t)^{s-1}$ for $s>0$ and $s\ne1$. Postcomposition by $T$ gives a
bijection from $\operatorname{Hom}_K(V,P_\nu)$ to
$\operatorname{Hom}_K(V,P_\eta)$.

**Proof.** The real compact rank-one multiplicity comparison supplies
the compact bijection. The two principal series have the same common
compact realization, through which the preceding proof transports
that bijection. $\square$
