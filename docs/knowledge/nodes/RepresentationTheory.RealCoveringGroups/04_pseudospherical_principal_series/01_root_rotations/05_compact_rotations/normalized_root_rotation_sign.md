---
id: unitary_shimura.normalized_root_rotation_sign
title: Existence and sign uniqueness of normalized root rotations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_root_rotation_existence
- unitary_shimura.semisimple_root_normalization
- unitary_shimura.normalized_root_rotations
- unitary_shimura.lie_group_exponential
- unitary_shimura.cartan_fixed_differential
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Sign discussion following (4.3), p. 710, and following (4.6), p. 711
generality:
  reviewed: true
  prompt: Are both normalized objects constructed using the original covered fixed subgroup and actual differential, with all remaining derived-Cartan hypotheses explicit?
  verdict: The generic curve comparison uses equality or opposition of actual projected generators. The derived-Cartan construction permits a nonzero ambient center, derives the original covered fixed-subgroup differential range, and constructs both the homomorphism and curve. Central radical, the supplied splitting derived Cartan, and the actual Cartan differential hypotheses remain explicit. No algebraic Cartan identification, group integration, period, or endpoint membership is inferred.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationSign
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRootFamilyComparison
  declarations:
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.eq_of_generator_eq
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.reverse_of_generator_eq_neg
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.eq_or_reverse_of_generator_eq_or_eq_neg
  - Langlands.RealCoveringGroups.rootCoverElement_eq_or_inv_of_eq_or_reverse
  - Langlands.RealCoveringGroups.isPseudosphericalMType_iff_of_normalizedRootFamilies
---

# Existence and sign uniqueness of normalized root rotations

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Sign discussion following (4.3), p. 710, and following (4.6), p. 711. The paper states the sign ambiguity of the generator and the consequent inversion of its prescribed element. This entry proves the intervening equality or parameter reversal of the entire one-parameter subgroup.

Let $`C`$ and $`G`$ be Hausdorff real Lie groups without boundary, with complete real normed model spaces. Let $`i:C\to G`$ be a smooth group homomorphism with finite kernel. Put

$$
J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right).
$$

Let $`\varphi,\psi:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$ be Lie homomorphisms, and let $`\gamma,\delta:\mathbb R\to C`$ be their normalized compact rotations; thus the curves are smooth one-parameter subgroups satisfying

$$
d(i\circ\gamma)_0(1)=\varphi(J),\qquad
d(i\circ\delta)_0(1)=\psi(J).
$$

**Theorem.** If $`\psi(J)=\varphi(J)`$, then $`\delta=\gamma`$. If $`\psi(J)=-\varphi(J)`$, then $`\delta(t)=\gamma(-t)`$ for every $`t\in\mathbb R`$.

**Corollary.** Suppose that $`C`$ is compact, that $`\mathrm{Lie}(G)`$ is finite dimensional with nondegenerate Killing form, and that $`\mathfrak a\subseteq\mathrm{Lie}(G)`$ is a Cartan subalgebra whose adjoint action on $`\mathrm{Lie}(G)`$ is triangularizable over $`\mathbb R`$. Let $`\theta`$ be an actual smooth group automorphism with smooth inverse, and suppose $`d\theta_1(A)=-A`$ for every $`A\in\mathfrak a`$. For a fixed root $`\alpha`$, let $`\varphi`$ and $`\psi`$ satisfy the existing normalized-root-homomorphism definition for the same $`\mathfrak a,i,\theta,\alpha`$. Then their normalized compact rotations are equal or differ by reversal of the parameter. This corollary retains the semisimple Killing-form hypothesis; it does not assert the general reductive comparison.

**Corollary.** For the original covering group and the prescribed endpoint $`\widetilde m_\alpha=\gamma(\pi)`$, whenever the endpoint memberships needed to regard both prescribed elements as elements of the inverse image of $`M`$ hold, the corresponding prescribed elements are equal or inverse.

**Proof.** The actual differential of $`i`$ is injective. Equal projected generators therefore give equal compact tangent generators, and uniqueness of smooth one-parameter subgroups gives equality of curves. Reversing the parameter negates the actual derivative. Apply the same uniqueness theorem to the reversed curve in the second case. The existing semisimple theorem gives the two alternatives for the projected generators. Finally, $`\gamma(-\pi)=\gamma(\pi)^{-1}`$ by the one-parameter subgroup law. $`\square`$

**Theorem (existence and sign uniqueness from semisimple Cartan hypotheses).** Let $`C`$ be a compact Hausdorff real Lie group without boundary and with complete normed model space. Let $`G`$ be a finite-dimensional Hausdorff real Lie group without boundary, with nondegenerate Killing form. Let $`i:C\to G`$ be a smooth homomorphism with finite kernel. Let $`\mathfrak a\subseteq\mathrm{Lie}(G)`$ be a Cartan subalgebra whose adjoint action is triangularizable over $`\mathbb R`$. Let $`\theta`$ be a smooth Cartan involution of $`G`$. Assume that $`d\theta_1(A)=-A`$ for every $`A\in\mathfrak a`$, and that

$$
\mathrm{im}(di_1)=\mathrm{Lie}(G)^{d\theta_1}.
$$

Here the superscript denotes the fixed subspace. For every root $`\alpha`$ of $`\mathfrak a`$, there exist a normalized homomorphism $`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$ and a normalized compact rotation $`\gamma:\mathbb R\to C`$ such that $`\varphi(H)=\alpha^\vee`$, where $`H=\mathrm{diag}(1,-1)`$ and $`\alpha^\vee`$ is the canonical Lie algebra coroot. For this $`\varphi`$ the curve $`\gamma`$ is unique. If $`X=d\gamma_0(1)`$, then

$$
\gamma(t)=\exp_C(tX)\qquad(t\in\mathbb R).
$$

For every other normalized homomorphism $`\psi`$ for the same root and every corresponding normalized rotation $`\delta`$, either $`\delta=\gamma`$ or $`\delta(t)=\gamma(-t)`$ for all real $`t`$. In particular, $`\delta(\pi)`$ equals $`\gamma(\pi)`$ or its inverse.

**Proof.** The semisimple normalization theorem constructs $`\varphi`$ and identifies $`\varphi(H)`$ with the canonical coroot. The differential-range hypothesis places $`\varphi(J)`$ in the image of $`di_1`$. The normalized-rotation existence theorem therefore constructs the unique curve $`\gamma`$. The one-parameter characterization of the Lie-group exponential gives the displayed formula. The preceding sign theorem compares every other pair $`(\psi,\delta)`$ with $`(\varphi,\gamma)`$. Evaluation at $`\pi`$ and the identity $`\gamma(-\pi)=\gamma(\pi)^{-1}`$ give the last assertion. $`\square`$

Neither a normalized homomorphism nor a compact rotation is assumed in this existence statement. Rank-one group integration, periods, and membership of the endpoint in the inverse image of $`M`$ remain separate assertions.

## Root rotations in the original covered fixed subgroup

**Source in ABPTV.** The normalization and sign assertion follow the discussion after (4.3), p. 710, and the exponential formula and inversion assertion follow (4.6), p. 711 of [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3). The theorem below permits a nonzero center in the ambient Lie algebra. Its explicit derived-Cartan hypotheses are not a substitute for identifying the Cartan and roots attached to the algebraic group in [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3).

Let $`G`$ be a finite-dimensional Hausdorff real Lie group without boundary, and let $`\mathfrak g=\mathrm{Lie}(G)`$ carry its usual tangent Lie bracket. Suppose that the solvable radical of $`\mathfrak g`$ equals its center. Put $`\mathfrak d=[\mathfrak g,\mathfrak g]`$. The [[node:unitary_shimura.semisimple_root_normalization|derived-ideal normalization theorem]] proves that the intrinsic Killing form $`B_{\mathfrak d}`$ is nondegenerate.

Let $`\mathfrak b`$ be a Cartan subalgebra of $`\mathfrak d`$ whose adjoint action on $`\mathfrak d`$ is triangularizable over $`\mathbb R`$. Let $`\theta`$ be a smooth automorphism of $`G`$ with smooth inverse, and write $`\vartheta=d\theta_1`$. Suppose that its restriction $`\vartheta_{\mathfrak d}`$ to $`\mathfrak d`$ is involutive, that the form

$$
(X,Y)\longmapsto-B_{\mathfrak d}(X,\vartheta_{\mathfrak d}Y)
$$

is positive definite, and that $`\vartheta_{\mathfrak d}(H)=-H`$ for every $`H\in\mathfrak b`$.

Let $`p:\widetilde G\to G`$ be Ma's central double cover, with $`\widetilde G`$ Hausdorff and $`p`$ a covering map. Set

$$
K=G^\theta,\qquad \widetilde K=p^{-1}(K),\qquad
 i=p|_{\widetilde K}:\widetilde K\to G.
$$

Retain the inherited topology on $`\widetilde K`$. Suppose that $`\widetilde K`$ is supplied with a finite-dimensional real Lie group structure without boundary for which $`i`$ is smooth. For a root $`\alpha`$ of $`\mathfrak b`$ in $`\mathfrak d`$, let $`H_\alpha\in\mathfrak b`$ be its canonical Lie algebra coroot. Put

$$
H=\mathrm{diag}(1,-1),\qquad
E_+=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
\tau(X)=-X^{\mathsf T}.
$$

The $`\alpha`$-eigenspace in the ambient algebra means

$$
\mathfrak g_\alpha=\lbrace X\in\mathfrak g:[A,X]=\alpha(A)X
\text{ for every }A\in\mathfrak b\rbrace,
$$

where $`\mathfrak b\subseteq\mathfrak d\subseteq\mathfrak g`$ uses the original inclusions.

**Theorem.** For every root $`\alpha`$ as above, there exist a Lie homomorphism $`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$ and a smooth one-parameter subgroup $`\gamma:\mathbb R\to\widetilde K`$ such that

$$
\varphi\ne0,\qquad \varphi(H)=H_\alpha,\qquad
\varphi(E_+)\in\mathfrak g_\alpha,\qquad
\varphi\circ\tau=\vartheta\circ\varphi,\qquad
 d(i\circ\gamma)_0(1)=\varphi(J).
$$

For this $`\varphi`$, the subgroup $`\gamma`$ is uniquely determined by these smooth one-parameter and projected-derivative conditions. If $`X=d\gamma_0(1)`$, then

$$
\gamma(t)=\exp_{\widetilde K}(tX)\qquad(t\in\mathbb R).
$$

If $`\psi:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$ is any nonzero Lie homomorphism satisfying $`\psi(E_+)\in\mathfrak g_\alpha`$ and $`\psi\circ\tau=\vartheta\circ\psi`$, and if $`\delta:\mathbb R\to\widetilde K`$ is a smooth one-parameter subgroup with $`d(i\circ\delta)_0(1)=\psi(J)`$, then

$$
\delta=\gamma\quad\text{or}\quad\delta(t)=\gamma(-t)\text{ for every }t\in\mathbb R.
$$

Consequently, $`\delta(\pi)=\gamma(\pi)`$ or $`\delta(\pi)=\gamma(\pi)^{-1}`$.

**Proof.** Apply the derived-ideal normalization theorem to obtain $`\varphi`$ with the stated nonzero, coroot, eigenspace and intertwining properties. Since $`\tau(J)=J`$, the vector $`\varphi(J)`$ is fixed by $`\vartheta`$. By the [[node:unitary_shimura.cartan_fixed_differential|differential-range theorem for the original covered fixed subgroup]],

$$
\mathrm{im}(di_1)=\mathfrak g^\vartheta.
$$

The kernel of $`i`$ is the original finite covering kernel. The projected-generator existence theorem therefore constructs the unique smooth one-parameter subgroup $`\gamma`$ with projected generator $`\varphi(J)`$. The characterization of the Lie-group exponential gives the asserted exponential formula.

For another pair $`(\psi,\delta)`$, the derived-ideal sign theorem gives $`\psi(J)=\varphi(J)`$ or $`\psi(J)=-\varphi(J)`$. Apply the already proved equality-or-reversal theorem for actual normalized rotations. Finally, $`\gamma(-\pi)=\gamma(\pi)^{-1}`$ by the one-parameter subgroup law. This completes the proof. $`\square`$

The theorem supplies both the Lie homomorphism and the actual curve, and derives the differential-range condition. The algebraic Cartan comparison, rank-one group integration, periods and membership of the endpoint in the inverse image of $`M`$ remain separate assertions.

**Proposition.** Fix the original Borel subgroup, the Cartan involution,
and the double cover. Suppose the involution acts by negation on the Lie
algebra of the split Cartan. Then any two normalized families for these
data define the same pseudospherical representations of the covered
Cartan.

**Proof.** The inclusion of the real Borel–Cartan intersection determines
the same Lie subalgebra for either choice of Lie charts. With that
identification, the two normalized generators for any given root agree
up to sign. The identity homomorphism between the Lie charts on the
covered compact group is smooth, so the rotation comparison applies
in a common chart. The prescribed endpoints are therefore equal or
inverse. For any complex representation $`delta`$ and group element
$`m`$, multiplication by the inverse operator gives
$`delta(m)v=-v`$ if and only if $`delta(m^{-1})v=-v`$. The two families
impose the same spectral condition for every root. $`square`$

The earlier Lean edition contains supporting arguments in [`ReductiveRootRotations.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ReductiveRootRotations.lean#L79) and [`SemisimpleRootRotations.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SemisimpleRootRotations.lean#L54).
