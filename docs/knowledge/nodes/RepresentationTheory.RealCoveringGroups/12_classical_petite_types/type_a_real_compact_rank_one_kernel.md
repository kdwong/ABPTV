---
id: unitary_shimura.type_a_real_compact_rank_one_kernel
title: The compact rank-one operator at positive real parameters
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_real_sine_moments
- unitary_shimura.pseudospherical_rank_one_weight_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARealCompactRankOneIntertwiner
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneKernelDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalSeriesCompactKernel
  declarations:
  - Langlands.RealCoveringGroups.exists_compact_realSineKernel_intertwiner
  - Langlands.RealCoveringGroups.original_principalSeries_realSineKernel_cartan_and_upper
  - Langlands.RealCoveringGroups.exists_original_principalSeries_real_compact_kernel
verification:
  alignment: pending
---

# The compact rank-one operator at positive real parameters

**Proposition.** Let $K$ be the smooth compact group of the inducing realization, let $C$ be its inducing intersection, and let $r:\mathbb R\to K$ be a continuous rotation homomorphism. Suppose that $r(\pi)\in C$ and that conjugation by each element of $C$ either preserves $r(t)$ for all $t$ or replaces it by $r(-t)$ for all $t$. For every $\nu>0$, the integral
$$
(Tf)(u)=\int_0^\pi\sin(t)^{\nu-1} f(r(t)u)\,dt
$$
defines a $K$-intertwiner on the smooth compact-finite functions on $C\backslash K$. It acts on the constant line by the strictly positive scalar $J(\nu-1)$.

**Proof.** The compact-finite convolution construction applies to an integrable kernel. On each finite-dimensional orbit, its integral at the identity is a linear functional on that orbit. Its translates therefore give a smooth function with finite-dimensional orbit. To prove left $C$-invariance, commute a preserving element past $r(t)$. A reversing element gives $r(-t)$ in the integral. Since the functions are left $C$-invariant and $r(\pi)\in C$, the function of $t$ in that integral is unchanged on replacing $-t$ by $\pi-t$. The substitution $t\mapsto\pi-t$ preserves the sine kernel. Thus the reflected integral equals the original integral. Right translation commutes with the defining integral, and evaluation on a constant gives the stated scalar. $\square$

**Corollary.** Under the original common compact realization of the normalized scalar principal series, the same integral defines a compact intertwiner between the two original inducing spaces. At every compact argument it has the stated integral formula on the original functions. It multiplies the normalized spherical vector by $J(\nu-1)$.

**Proof.** Compose original restriction at the source parameter with the integral and inverse original restriction at the target parameter. The restriction equivalences preserve literal values at compact arguments. The spherical vectors restrict to the constant function of value one, and the compact operator has the stated value on it. $\square$

**Proposition.** In the original normalized scalar principal series, suppose that the normalized inducing differential on the selected rank-one Cartan generator $H$ is $\nu+1$, where $\nu>0$. Use the corresponding rotation $r$ and positive-root generator $E$. Write $F(t)=f(r(t))$ and let $d\pi$ denote the differentiated action. Then
$$
\begin{aligned}
\int_0^\pi \sin(t)^{\nu-1}(d\pi(H)f)(r(t))\,dt
  &=-(\nu-1)\int_0^\pi \sin(t)^{\nu-1}F(t)\,dt,\\
\int_0^\pi \sin(t)^{\nu-1}(d\pi(E)f)(r(t))\,dt&=0.
\end{aligned}
$$

**Proof.** The original rank-one adjoint formulas express the two right derivatives in terms of the left derivatives of $f$ on $H$, $E$, and the compact generator. These derivatives on the rotation orbit are, respectively, $(\nu+1)F(t)$, zero, and $F'(t)$. The upper-root logarithm vanishes. Substitution gives the Cartan and positive-root covariance integrands of the real sine kernel, yielding the two formulas. $\square$
