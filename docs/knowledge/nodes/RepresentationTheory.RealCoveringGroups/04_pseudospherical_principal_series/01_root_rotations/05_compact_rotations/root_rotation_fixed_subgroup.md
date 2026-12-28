---
id: unitary_shimura.root_rotation_fixed_subgroup
title: Constructed root rotations in the original Cartan-fixed subgroup
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.lie_group_exponential
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.affine_rank_one_integration
- unitary_shimura.ambient_cartan_root_normalization
- unitary_shimura.normalized_root_rotation_sign
- unitary_shimura.cartan_fixed_differential
- unitary_shimura.normalized_root_rotation_existence
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.semisimple_root_normalization
generality:
  reviewed: true
  prompt: Is membership in the original fixed subgroup proved for the constructed rank-one maps and original covering curve, without assuming that membership or supplying a replacement compact group?
  verdict: The subgroup is the original equalizer and its covering preimage is Ma's original subgroup. Normalization, integration, the lift, the curve, periods and representation spectra are conclusions. The subgroup-valued corollary retains its prescribed original Lie structure and smooth projection. The additional positive-form corollary derives central radical from positivity of the actual derived Cartan form and constructs the subgroup-valued rotation and spectra. The ambient splitting Cartan, its algebraic identification and the algebraic coroot comparison remain explicit.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: The Cartan-intertwining normalization and sign discussion following (4.3), p. 710; the root rotation, exponential and endpoint inversion in (4.6), p. 711; the period discussion following (4.7), p. 711; the paragraph preceding Remark 4.10, p. 712
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedRootRotations
  declarations:
  - Langlands.RealCoveringGroups.map_sl2Rotation_eq_lieGroupExp_normalizedRootGenerator
  - Langlands.RealCoveringGroups.map_sl2Rotation_mem_cartanFixedSubgroup
---

# Constructed root rotations in the original Cartan-fixed subgroup

**Source in ABPTV.** This is the fixed-subgroup membership implicit in the normalization following (4.3), p. 710, and in the exponential formula (4.6), p. 711. It is not a separately numbered theorem of the paper. Membership in the smaller subgroup $`M`$ requires the additional coroot comparison.

Let $`G`$ be a finite-dimensional Hausdorff real Lie group and let $`\theta:G\to G`$ be a smooth group automorphism with smooth inverse. Put $`K=G^\theta=\lbrace g\in G:\theta(g)=g\rbrace`$. Let

$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
r(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix},\qquad
\tau(X)=-X^{\mathsf T}.
$$

Suppose that $`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$ is a Lie algebra homomorphism satisfying

$$
\varphi(\tau X)=d\theta_1(\varphi(X))\qquad(X\in\mathfrak{sl}_2(\mathbb R)),
$$

and that the smooth homomorphism $`\Phi:\mathrm{SL}_2(\mathbb R)\to G`$ has full differential $`\varphi`$, under the original tangent identification. Put $`Z=\varphi(J)`$.

**Theorem.** For every $`t\in\mathbb R`$,

$$
\Phi(r(t))=\exp_G(tZ)\in K.
$$

Let $`p:\widetilde G\to G`$ and $`q:\widetilde S\to\mathrm{SL}_2(\mathbb R)`$ be the actual double covers, let $`\widetilde r`$ be the identity-based lift of $`r`$, and let $`F:\widetilde S\to\widetilde G`$ satisfy $`pF=\Phi q`$. Then

$$
F(\widetilde r(t))\in p^{-1}(K)\qquad(t\in\mathbb R).
$$

**Proof.** The existing exponential characterization of smooth one-parameter subgroups and the full differential of $`\Phi`$ give $`\Phi(r(t))=\exp_G(t\varphi(J))`$. Since $`\tau(J)=J`$, the intertwining identity gives $`d\theta_1(Z)=Z`$. Naturality of the actual exponential therefore gives

$$
\theta(\exp_G(tZ))=\exp_G(t\thinspace d\theta_1(Z))=\exp_G(tZ).
$$

This proves membership in the original $`K`$. The equation $`pF=\Phi q`$, evaluated on the original lifted rotation, gives $`p(F(\widetilde r(t)))=\Phi(r(t))\in K`$, which proves membership in the original inverse-image subgroup. $`\square`$

**Corollary.** Use the original affine real algebraic group with its regular-function topology and compatible finite-dimensional boundaryless Lie structure. Suppose that its actual tangent Lie algebra has central radical and a splitting Cartan $`\mathfrak a`$, and impose the Cartan-involution and negation hypotheses of [[node:unitary_shimura.ambient_cartan_root_normalization|the ambient-Cartan normalization theorem]]. For every root of the original $`\mathfrak a`$, the normalized Lie homomorphism, its smooth integration $`\Phi`$, and the smooth covering lift $`F`$ can be constructed. The curve $`\gamma(t)=F(\widetilde r(t))`$ is a smooth one-parameter subgroup in the original total cover and satisfies

$$
\gamma(t)\in p^{-1}(K),\qquad
dp_1(\gamma'(0))=Z,\qquad
\gamma(t)=\exp_{\widetilde G}(t\gamma'(0)),
$$

and the already proved four-pi period, two-pi kernel image, endpoint square and metaplectic alternatives. Neither a normalized map, a covering lift, a curve, nor fixed-subgroup membership is assumed.

**Proof.** Construct the normalized maps from the original ambient Cartan, and apply the smooth covering-lift theorem to the constructed integration. Apply the theorem to their actual projection equation. Differentiating that equation gives the projected-generator identity. The exponential identity follows from smooth one-parameter uniqueness in the original total group. The period and square identities are those of the actual source rotation and its covering homomorphism. $`\square`$

The preceding corollary asserts smoothness in the original total cover. The final corollary proves smoothness in the original inverse-image subgroup for its prescribed compatible Lie structure. Existence of that subgroup Lie structure, compactness of $`K`$, identification with the algebraic Cartan and coroot, and endpoint membership in the original $`M`$ retain their own hypotheses and proofs.

**Corollary (sign uniqueness).** Put

$$
E=\begin{pmatrix}0&1\\0&0\end{pmatrix}.
$$

Under the same ambient-Cartan hypotheses, suppose that $`\varphi,\psi:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$ are nonzero, that their images of $`E`$ lie in the ordinary $`\alpha`$-weight space, and that both intertwine $`\tau`$ with $`d\theta_1`$. Let $`\gamma,\delta:\mathbb R\to\widetilde G`$ be smooth one-parameter subgroups whose projected derivatives at zero are respectively $`\varphi(J)`$ and $`\psi(J)`$. Then either

$$
\delta(t)=\gamma(t)\quad(t\in\mathbb R),\qquad
\delta(\pi)=\gamma(\pi),
$$

or

$$
\delta(t)=\gamma(-t)\quad(t\in\mathbb R),\qquad
\delta(\pi)=\gamma(\pi)^{-1}.
$$

**Proof.** The ambient-root normalization theorem gives $`\psi(J)=\varphi(J)`$ or $`\psi(J)=-\varphi(J)`$. The original double-cover projection has finite kernel, so its differential at the identity is injective. Equality of the projected generators therefore gives equality of the actual generators in the total covering group. [[node:unitary_shimura.normalized_root_rotation_sign|Uniqueness of one-parameter subgroups and its sign consequence]] gives equality or parameter reversal of the two curves. Finally $`\gamma(-t)=\gamma(t)^{-1}`$, by the one-parameter subgroup law. $`\square`$


**Corollary (the original covering subgroup and its representations).** Retain the hypotheses of the original-group construction above, using the constructed connected double cover $`q:\widetilde S\to\mathrm{SL}_2(\mathbb R)`$. Put $`\widetilde K=p^{-1}(K)`$. Suppose that this original subgroup, with its inherited topology, has its prescribed finite-dimensional Hausdorff real Lie structure without boundary, and that the original homomorphism $`p_K=p|_{\widetilde K}:\widetilde K\to G`$ is smooth. Then the normalized maps $`\varphi,\Phi,F`$ can be constructed together with a smooth one-parameter subgroup $`\gamma:\mathbb R\to\widetilde K`$ satisfying

$$
\iota(\gamma(t))=F(\widetilde r(t)),\qquad
 d(p_K)_1(\gamma'(0))=\varphi(J),\qquad
\gamma(t)=\exp_{\widetilde K}(t\gamma'(0)),
$$

where $`\iota:\widetilde K\hookrightarrow\widetilde G`$ is the original inclusion. One has $`\gamma(4\pi)=1`$; its image in $`\widetilde G`$ at $`\pi`$ has square $`F(z_{\widetilde S})`$, where $`z_{\widetilde S}`$ is the nonidentity kernel element of the original connected source double cover. This square is $`z_{\widetilde G}`$ precisely when $`F`$ is metaplectic. If $`F`$ is nonmetaplectic, then $`\gamma(2\pi)=1`$. Every other normalized choice for the same ambient root gives $`\gamma(t)`$ or $`\gamma(-t)`$.

For every smooth finite-dimensional complex representation $`\mu`$ of this original $`\widetilde K`$, every eigenvalue of $`i\thinspace d\mu(\gamma'(0))`$ has the form $`n/2`$, with $`n\in\mathbb Z`$. If $`F`$ is nonmetaplectic, every such eigenvalue is an integer. Here $`i=\sqrt{-1}`$.

**Proof.** [[node:unitary_shimura.cartan_fixed_differential|The original fixed-subgroup differential theorem]] identifies the range of $`d(p_K)_1`$ with the fixed subspace of $`d\theta_1`$. The Cartan-intertwining identity puts $`\varphi(J)`$ in that range. [[node:unitary_shimura.normalized_root_rotation_existence|Normalized one-parameter existence]] therefore constructs $`\gamma`$ in the prescribed original subgroup. The full differential of $`\Phi`$ and one-parameter uniqueness identify the projected curve with $`\Phi(r(t))`$. Uniqueness of the identity-based lift through the original covering projection then gives $`\iota(\gamma(t))=F(\widetilde r(t))`$. The original source-cover identities give the stated periods and square alternatives. The same finite-kernel differential injectivity used in the sign corollary gives the sign alternatives for $`\gamma`$. Finally [[node:unitary_shimura.periodic_compact_spectrum|the periodic representation theorem]], applied to the proved four-pi period and to the two-pi period in the nonmetaplectic case, gives the asserted half-integral and integral eigenvalues. $`\square`$

**Corollary (derived Cartan positivity).** Let $`G`$ be the original
real-point group of a real affine algebraic group, with its regular-function
topology and a compatible finite-dimensional Lie structure without boundary.
Let $`p:\widetilde G\to G`$ be a smooth central double cover. Let
$`\theta`$ be a smooth involutive automorphism with smooth inverse, and
let $`\mathfrak a`$ be a splitting Cartan subalgebra of
$`\mathfrak g=\mathrm{Lie}(G)`$, with
$`d\theta_1(h)=-h`$ for every $`h\in\mathfrak a`$. Put
$`D=[\mathfrak g,\mathfrak g]`$, and write $`B_D`$ for its intrinsic
Killing form. Suppose

$$
X\longmapsto-B_D(X,d\theta_1(X))\qquad(X\in D)
$$

is positive definite. Put $`\widetilde K=p^{-1}(G^\theta)`$, and suppose
this original subgroup has a prescribed compatible finite-dimensional
boundaryless Lie structure for which $`p_K=p|_{\widetilde K}`$ is smooth.
Fix a finite-dimensional complex vector space $`V`$.
Let $`q:\widetilde S\to\mathrm{SL}_2(\mathbb R)`$ be the connected
double cover. For a root $`\alpha`$ of $`(\mathfrak g,\mathfrak a)`$, put

$$
\mathfrak g_\alpha=\lbrace X\in\mathfrak g:[h,X]=\alpha(h)X
\text{ for all }h\in\mathfrak a\rbrace.
$$

For every root $`\alpha`$ of $`(\mathfrak g,\mathfrak a)`$, there
exist a nonzero Lie homomorphism
$`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$, a smooth integration
$`\Phi:\mathrm{SL}_2(\mathbb R)\to G`$, a smooth homomorphism
$`F:\widetilde S\to\widetilde G`$, and a
smooth one-parameter subgroup $`c:\mathbb R\to\widetilde K`$ such that

$$
\varphi(E)\in\mathfrak g_\alpha,\qquad
\varphi(\tau X)=d\theta_1(\varphi(X)),\qquad
d\Phi_1=\varphi,\qquad pF=\Phi q,
$$

and

$$
d(p_K)_1(c'(0))=\varphi(J).
$$

For every smooth representation $`\mu:\widetilde K\to\mathrm{GL}_{\mathbb C}(V)`$,

$$
\mathrm{Spec}(i\thinspace d\mu_1(c'(0)))\subseteq\tfrac12\mathbb Z.
$$

If $`F`$ factors smoothly through $`q`$, this spectrum is contained
in $`\mathbb Z`$.

**Proof.** The
[[node:unitary_shimura.semisimple_root_normalization|derived Cartan-form theorem]]
gives $`\mathrm{rad}(\mathfrak g)=Z(\mathfrak g)`$. The actual
differential of the involutive automorphism $`\theta`$ is involutive,
by the manifold chain rule. Its restriction to $`D`$, together with the
stated positivity, is therefore a Cartan involution of $`D`$. The
preceding original-subgroup construction and its representation theorem
apply. $`\square`$

This corollary derives central radical from the stated positive form.
The identification of the original algebraic Cartan, roots and coroot
differential remains separate.

The earlier Lean edition contains supporting arguments in [`AffineCartanRootRotations.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AffineCartanRootRotations.lean), [`AffineCompactRootRotations.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AffineCompactRootRotations.lean) and [`PositiveCartanRootRotations.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PositiveCartanRootRotations.lean#L87).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_root_rotations/05_compact_rotations/root_rotation_fixed_subgroup.md) includes supplementary proofs for this entry.
