---
id: unitary_shimura.lattice_radical
title: "The radical of an even lattice modulo two"
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_cover_pairing
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LatticeRadical
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LatticeCoverCenter
  declarations:
    - Langlands.RealCoveringGroups.modTwoModule
    - Langlands.RealCoveringGroups.modTwoBilinForm
    - Langlands.RealCoveringGroups.modTwoBilinForm_mk
    - Langlands.RealCoveringGroups.modTwoBilinForm_unique
    - Langlands.RealCoveringGroups.modTwoModule_finite
    - Langlands.RealCoveringGroups.modTwoBilinForm_isAlt
    - Langlands.RealCoveringGroups.mk_mem_modTwoBilinForm_ker
    - Langlands.RealCoveringGroups.rationalization_injective
    - Langlands.RealCoveringGroups.half_tmul_mem_dualSubmodule_iff
    - Langlands.RealCoveringGroups.tmul_mem_two_smul_dualSubmodule_iff
    - Langlands.RealCoveringGroups.mk_mem_modTwoBilinForm_ker_iff_dual
    - Langlands.RealCoveringGroups.two_smul_le_comap_inter_dualSubmodule
    - Langlands.RealCoveringGroups.modTwoBilinForm_ker_eq
    - Langlands.RealCoveringGroups.map_center_eq_modTwoBilinForm_ker
    - Langlands.RealCoveringGroups.map_center_eq_lattice_inter_dual
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 3.8 and equation (3.9), p. 708; commutator formula (3.3), p. 707
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The original even-lattice statement and conditional center formula have checked Lean proofs. The radical identity is proved for an arbitrary integral bilinear form on the original quotient; freeness identifies L with its rational image, finite generation gives finite dimension, and evenness gives alternation. The actual covering-Cartan commutator formula remains a separate hypothesis."
tags:
  - unitary-shimura
  - abptv
---

# The radical of an even lattice modulo two

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Lemma 3.8](https://doi.org/10.1090/S0894-0347-06-00530-3) and equation (3.9), p. 708; commutator formula (3.3), p. 707. The abstract even-lattice lemma isolates the lattice calculation used in [ABPTV, Lemma 3.8](https://doi.org/10.1090/S0894-0347-06-00530-3). Its application to the actual covering group additionally needs (3.3); the general lattice statement alone is not the full covering-group assertion.

## Definitions

An **even lattice** is a finite free \(\mathbb Z\)-module \(L\) equipped
with a symmetric bilinear form \(B:L\times L\to\mathbb Z\) such that
\(B(x,x)\in2\mathbb Z\) for every \(x\in L\). Set
\(L_{\mathbb Q}=\mathbb Q\otimes_{\mathbb Z}L\), and let
\(B_{\mathbb Q}\) denote the \(\mathbb Q\)-bilinear extension of \(B\).
Identify \(L\) with its image under the injective homomorphism
\(x\mapsto1\otimes x\). The **integral dual** is the subgroup
\[
L^*=\{v\in L_{\mathbb Q}:B_{\mathbb Q}(v,y)\in\mathbb Z
       \text{ for every }y\in L\}.
\]
Write \(2L=\{2x:x\in L\}\), \(2L^*=\{2v:v\in L^*\}\), and
\(\overline x=x+2L\). The quotient \(L/2L\) is an
\(\mathbb F_2=\mathbb Z/2\mathbb Z\)-vector space with scalar
multiplication induced by integer multiplication. For a bilinear form
\(b:V\times V\to\mathbb F_2\), its **left radical** is
\[
\operatorname{rad}(b)=\{v\in V:b(v,w)=0\text{ for every }w\in V\}.
\]
For a symmetric form, the left and right radicals coincide.

## Lemma

Let \((L,B)\) be an even lattice, and suppose that \(B_{\mathbb Q}\)
is nondegenerate. There is a unique bilinear form
\(\overline B:(L/2L)\times(L/2L)\to\mathbb F_2\) satisfying
\[
\overline B(\overline x,\overline y)=B(x,y)\bmod2
\qquad(x,y\in L).
\]
The form \(\overline B\) is alternating, and
\[
\operatorname{rad}(\overline B)=(L\cap2L^*)/2L,
\]
where the right-hand side is regarded as a subspace of \(L/2L\) through
the map induced by inclusion.

*Proof.* For all \(x,y,a,b\in L\), bilinearity gives
\[
B(x+2a,y+2b)-B(x,y)=2B(a,y)+2B(x,b)+4B(a,b).
\]
Consequently the displayed formula for \(\overline B\) is independent
of the representatives. It defines a bilinear form, and uniqueness
follows because every class has a representative in \(L\). Since
\(B(x,x)\) is even for every \(x\), the form is alternating.

For every \(x\in L\),
\[
\begin{aligned}
\overline x\in\operatorname{rad}(\overline B)
&\iff B(x,y)\in2\mathbb Z\quad\text{for every }y\in L\\
&\iff B_{\mathbb Q}(x/2,y)\in\mathbb Z
       \quad\text{for every }y\in L\\
&\iff x/2\in L^*\\
&\iff x\in2L^*.
\end{aligned}
\]
Moreover, integrality of \(B\) implies \(L\subseteq L^*\), so
\(2L\subseteq L\cap2L^*\). Thus the quotient on the right is defined,
its inclusion in \(L/2L\) is injective, and the preceding equivalences
identify its image with the radical. \(\square\)

## Corollary

Under the hypotheses of the lemma, let
\(p:E\twoheadrightarrow L/2L\) be a group homomorphism with central
kernel \(\{1,\epsilon\}\), where \(\epsilon\ne1\) and
\(\epsilon^2=1\). Suppose that for every \(x,y\in L\) and every
\(a,b\in E\) with \(p(a)=\overline x\) and
\(p(b)=\overline y\),
\[
[a,b]=\epsilon^{B(x,y)},\qquad [a,b]=aba^{-1}b^{-1}.
\]
Then, writing \(Z(E)=\{a\in E:ab=ba\text{ for every }b\in E\}\),
\[
p(Z(E))=\operatorname{rad}(\overline B)=(L\cap2L^*)/2L.
\]

*Proof.* By
[[node:unitary_shimura.central_cover_pairing|the commutator-pairing lemma]],
the image \(p(Z(E))\) consists of the classes \(\overline x\) for
which \(\epsilon^{B(x,y)}=1\) for every \(y\in L\). Since
\(\epsilon\) has order two, this condition is equivalent to
\(B(x,y)\in2\mathbb Z\) for every \(y\). The lemma therefore gives
both equalities. \(\square\)

## Remarks

The radical identity and the assertion about the center hold for every
integral bilinear form, with the left radical as defined above. Evenness
is needed for alternation. Symmetry and nondegeneracy are retained in the
lemma to match the stated lattice setting.

The source is [ABPTV, Lemma 3.8](https://doi.org/10.1090/S0894-0347-06-00530-3) and equation (3.9), p. 708.
For the coroot lattice, \(L^*=\Gamma(P)\) in the notation of
[[node:unitary_shimura.associated_linear_group|the associated linear group]].
The identification with the actual covering group also requires the
commutator formula (3.3), attributed there to Matsumoto; it does not follow
from the lattice lemma alone.
