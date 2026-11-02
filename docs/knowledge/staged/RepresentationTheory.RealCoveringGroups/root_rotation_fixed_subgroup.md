---
id: unitary_shimura.root_rotation_fixed_subgroup
title: Constructed root rotations in the original Cartan-fixed subgroup
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.lie_group_exponential
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.affine_rank_one_integration
- unitary_shimura.ambient_cartan_root_normalization
generality:
  reviewed: true
  prompt: Is membership in the original fixed subgroup proved for the constructed rank-one maps and original covering curve, without assuming that membership or supplying a replacement compact group?
  verdict: The subgroup is the original equalizer of the given automorphism and the identity, and its covering preimage is Ma's original preimage subgroup. Smoothness is asserted in the original total covering group; no subgroup manifold structure or compactness theorem is inferred from membership alone.
verification: {}
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: The Cartan-intertwining normalization following (4.3), p. 710; the root rotation and exponential in (4.6), p. 711
---

# Constructed root rotations in the original Cartan-fixed subgroup

**Source in ABPTV.** This is the fixed-subgroup membership implicit in the normalization following (4.3), p. 710, and in the exponential formula (4.6), p. 711. It is not a separately numbered theorem of the paper. Membership in the smaller subgroup \(M\) requires the additional coroot comparison.

Let \(G\) be a finite-dimensional Hausdorff real Lie group and let \(\theta:G\to G\) be a smooth group automorphism with smooth inverse. Put \(K=G^\theta=\{g\in G:\theta(g)=g\}\). Let
\[
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
r(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix},\qquad
\tau(X)=-X^{\mathsf T}.
\]
Suppose that \(\varphi:\mathfrak{sl}_2(\mathbb R)\to\operatorname{Lie}(G)\) is a Lie algebra homomorphism satisfying
\[
\varphi(\tau X)=d\theta_1(\varphi(X))\qquad(X\in\mathfrak{sl}_2(\mathbb R)),
\]
and that the smooth homomorphism \(\Phi:\mathrm{SL}_2(\mathbb R)\to G\) has full differential \(\varphi\), under the original tangent identification. Put \(Z=\varphi(J)\).

**Theorem.** For every \(t\in\mathbb R\),
\[
\Phi(r(t))=\exp_G(tZ)\in K.
\]
Let \(p:\widetilde G\to G\) and \(q:\widetilde S\to\mathrm{SL}_2(\mathbb R)\) be the actual double covers, let \(\widetilde r\) be the identity-based lift of \(r\), and let \(F:\widetilde S\to\widetilde G\) satisfy \(pF=\Phi q\). Then
\[
F(\widetilde r(t))\in p^{-1}(K)\qquad(t\in\mathbb R).
\]

**Proof.** The existing exponential characterization of smooth one-parameter subgroups and the full differential of \(\Phi\) give \(\Phi(r(t))=\exp_G(t\varphi(J))\). Since \(\tau(J)=J\), the intertwining identity gives \(d\theta_1(Z)=Z\). Naturality of the actual exponential therefore gives
\[
\theta(\exp_G(tZ))=\exp_G(t\,d\theta_1(Z))=\exp_G(tZ).
\]
This proves membership in the original \(K\). The equation \(pF=\Phi q\), evaluated on the original lifted rotation, gives \(p(F(\widetilde r(t)))=\Phi(r(t))\in K\), which proves membership in the original inverse-image subgroup. \(\square\)

**Corollary.** Use the original affine real algebraic group with its regular-function topology and compatible finite-dimensional boundaryless Lie structure. Suppose that its actual tangent Lie algebra has central radical and a splitting Cartan \(\mathfrak a\), and impose the Cartan-involution and negation hypotheses of the ambient-Cartan normalization theorem. For every root of the original \(\mathfrak a\), the normalized Lie homomorphism, its smooth integration \(\Phi\), and the smooth covering lift \(F\) can be constructed. The curve \(\gamma(t)=F(\widetilde r(t))\) is a smooth one-parameter subgroup in the original total cover and satisfies
\[
\gamma(t)\in p^{-1}(K),\qquad
dp_1(\gamma'(0))=Z,\qquad
\gamma(t)=\exp_{\widetilde G}(t\gamma'(0)),
\]
and the already proved four-pi period, two-pi kernel image, endpoint square and metaplectic alternatives. Neither a normalized map, a covering lift, a curve, nor fixed-subgroup membership is assumed.

**Proof.** Construct the normalized maps from the original ambient Cartan, and apply the smooth covering-lift theorem to the constructed integration. Apply the theorem to their actual projection equation. Differentiating that equation gives the projected-generator identity. The exponential identity follows from smooth one-parameter uniqueness in the original total group. The period and square identities are those of the actual source rotation and its covering homomorphism. \(\square\)

The corollary asserts smoothness in the original total cover. Smoothness in a specified Lie structure on \(p^{-1}(K)\), compactness of \(K\), identification with the algebraic Cartan and coroot, and endpoint membership in the original \(M\) retain their own hypotheses and proofs.
