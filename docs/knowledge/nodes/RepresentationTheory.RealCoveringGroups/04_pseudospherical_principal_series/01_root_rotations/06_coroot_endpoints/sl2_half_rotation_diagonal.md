---
id: unitary_shimura.sl2_half_rotation_diagonal
title: The half-rotation and diagonal exponentials in rank-one representations
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.sl2_compact_generator_period
- unitary_shimura.normalized_root_homomorphisms
- unitary_shimura.linear_rank_one_integration
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.one_parameter_subgroups
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: The diagonal coroot identity preceding (4.7), and the comparison of the rotation endpoint with the coroot at minus one, p. 711
generality:
  reviewed: true
  prompt: Does the half-rotation identity hold for every finite-dimensional complex representation of the original real matrix Lie algebra, without a parity, irreducibility or diagonalizability assumption?
  verdict: The generators, representation and exponential are the existing objects. The zero representation is included. Algebraic coroot existence and the comparison with its actual differential remain separate assertions.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2HalfRotationDiagonal
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneHalfRotation
  declarations:
  - Langlands.RealCoveringGroups.exp_pi_sub_eq_exp_pi_I_smul
  - Langlands.RealCoveringGroups.exp_pi_sl2_compactGenerator_eq_exp_pi_I_sl2H
  - Langlands.RealCoveringGroups.smoothRepresentation_map_neg_one_eq_exp_pi_I_diagonal
---

# The half-rotation and diagonal exponentials in rank-one representations

**Source in ABPTV.** This is a representation-theoretic ingredient of the diagonal comparison preceding (4.7) and of its evaluation at minus one, p. 711. It is not a separately numbered result of ABPTV.

Let $`V`$ be a finite-dimensional complex normed vector space. Equip $`\mathrm{End}_{\mathbb C}(V)`$ with its usual composition product and commutator bracket. Let $`\rho:\mathfrak{sl}_2(\mathbb R)\to\mathrm{End}_{\mathbb C}(V)`$ be a real Lie algebra homomorphism. Put

$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad J=E-F.
$$

**Lemma.** The endomorphism exponentials satisfy

$$
\exp\bigl(\pi\rho(J)\bigr)=\exp\bigl(i\pi\rho(H)\bigr).
$$

More generally, for any $`h,e,f\in\mathrm{End}_{\mathbb C}(V)`$ satisfying $`[e,f]=h`$, $`[h,e]=2e`$, and $`[h,f]=-2f`$, one has $`\exp(\pi(e-f))=\exp(i\pi h)`$.

**Proof.** Write $`h=\rho(H)`$, $`e=\rho(E)`$, and $`f=\rho(F)`$. If $`h=0`$, the rank-one relations imply $`e=f=0`$, and both exponentials are the identity. Suppose that $`h\ne0`$, and put $`a=\tfrac{i}{2}(e+f)`$, $`k=-i(e-f)`$. The rank-one relations give $`[a,h]=k`$ and $`[a,k]=-h`$. Differentiating the conjugate exponential gives

$$
\exp(ta)h\exp(-ta)=\cos(t)h+\sin(t)k\qquad(t\in\mathbb R).
$$

Thus $`S=\exp(\tfrac\pi2a)`$ satisfies $`Sh=kS`$. The Cartan eigenspaces span $`V`$. The operators $`e`$ and $`f`$ shift their weights by $`2`$ and $`-2`$, respectively. Consequently $`P=\exp(i\pi h)`$ commutes with $`e`$, $`f`$, $`a`$, and $`S`$, since $`\exp(i\pi(\lambda+2))=\exp(i\pi\lambda)`$. Exponentiating $`Sh=kS`$ gives $`SP=\exp(i\pi k)S=\exp(\pi(e-f))S`$. Since $`S`$ is invertible and commutes with $`P`$, the stated identity follows. $`\square`$

The lemma identifies the half-rotation in a representation. It does not infer algebraicity of a smooth diagonal map or identify an unspecified cocharacter with the original algebraic coroot.


**Corollary.** Let $`G`$ be a finite-dimensional Hausdorff real Lie group without boundary, let $`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$ be a Lie algebra homomorphism, and let $`\Phi:\mathrm{SL}_2(\mathbb R)\to G`$ be a smooth homomorphism with differential $`\varphi`$. For every smooth finite-dimensional complex representation $`R:G\to\mathrm{GL}_{\mathbb C}(V)`$,

$$
R(\Phi(-I))=\exp\bigl(i\pi\thinspace dR_1(\varphi(H))\bigr)
$$

as endomorphisms of the original $`V`$.

**Proof.** The actual universal rotation and the image of the original matrix rotation under $`\Phi`$ have the same derivative $`\varphi(J)`$, so one-parameter uniqueness identifies their images in $`G`$. The existing representation-exponential theorem, evaluated at $`\pi`$, gives $`R(\Phi(-I))=\exp(\pi\thinspace dR_1(\varphi(J)))`$. Apply the lemma to the original real Lie algebra homomorphism $`dR_1\circ\varphi`$. $`\square`$
