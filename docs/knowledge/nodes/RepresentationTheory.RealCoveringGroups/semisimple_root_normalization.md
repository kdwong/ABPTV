---
id: unitary_shimura.semisimple_root_normalization
title: Cartan-compatible root homomorphisms in the semisimple setting
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_root_homomorphisms
- unitary_shimura.cartan_involutions
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.3) and the following normalization and uniqueness discussion,
      p. 710
generality:
  reviewed: true
  prompt: Are all hypotheses and proper constituent restrictions explicit, without assuming the desired normalized root family?
  verdict: The statement retains its exact stated scope and is not a witness for the full reductive root-rotation theorem.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
  declarations:
  - Langlands.RealCoveringGroups.sl2HomOfTriple
  - Langlands.RealCoveringGroups.sl2HomOfTriple_H
  - Langlands.RealCoveringGroups.sl2HomOfTriple_E
  - Langlands.RealCoveringGroups.sl2HomOfTriple_F
  - Langlands.RealCoveringGroups.exists_cartan_root_sl2Hom
  - Langlands.RealCoveringGroups.cartan_root_hom_H_eq_coroot
  - Langlands.RealCoveringGroups.cartan_root_generator_eq_or_eq_neg
  - Langlands.RealCoveringGroups.normalizedRootHom_H_eq_coroot
  - Langlands.RealCoveringGroups.normalizedRootGenerator_eq_or_eq_neg
  - Langlands.RealCoveringGroups.exists_normalizedRootHom
  - Langlands.RealCoveringGroups.weightSpace_le_derivedSeries
  - Langlands.RealCoveringGroups.sl2_derivedSeries_one_eq_top
  - Langlands.RealCoveringGroups.sl2Hom_mem_derivedSeries
  - Langlands.RealCoveringGroups.rootSpace_le_derivedSeries
  - Langlands.RealCoveringGroups.sl2HomDerived
  - Langlands.RealCoveringGroups.sl2HomDerived_incl
  - Langlands.RealCoveringGroups.sl2HomDerived_eq_iff
  - Langlands.RealCoveringGroups.sl2HomDerived_ne_zero_iff
  - Langlands.RealCoveringGroups.derivedLieEquiv
  - Langlands.RealCoveringGroups.derivedLieEquiv_involutive
  - Langlands.RealCoveringGroups.sl2HomDerived_cartan_iff
  - Langlands.RealCoveringGroups.isKilling_ideal_of_disjoint_center
  - Langlands.RealCoveringGroups.derivedSeries_le_of_center_sup_eq_top
  - Langlands.RealCoveringGroups.derivedSeries_disjoint_center_of_complemented
  - Langlands.RealCoveringGroups.isKilling_derivedSeries_of_complemented
  - Langlands.RealCoveringGroups.isCompl_center_derivedSeries
  - Langlands.RealCoveringGroups.isKilling_derivedSeries
  - Langlands.RealCoveringGroups.exists_derived_cartan_root_sl2Hom
  - Langlands.RealCoveringGroups.derived_cartan_root_generator_eq_or_eq_neg
---

# Cartan-compatible root homomorphisms in the semisimple setting

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Equation (4.3) and the following normalization and uniqueness discussion, p. 710. This constituent proves the stated semisimple splitting-Cartan case, using root triples and Cartan positivity. The paper refers to [V4, Section 4.3.6]. The extension to its full reductive setting is not asserted by this constituent.

Let $L$ be a finite-dimensional real Lie algebra with nondegenerate Killing form, $\mathfrak a$ a splitting Cartan subalgebra, and $\vartheta$ a Cartan Lie involution satisfying $\vartheta(A)=-A$ for every $A\in\mathfrak a$. In $\mathfrak{sl}_2(\mathbb R)$ put
$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad J=E-F.
$$
For each root $\alpha$, write $h_\alpha$ for the canonical coroot of the root system of $(L,\mathfrak a)$, and put
$$
L_\alpha=\{x\in L:[A,x]=\alpha(A)x\text{ for every }A\in\mathfrak a\}.
$$

**Theorem.** For every nonzero root $\alpha$, there exists a nonzero Lie homomorphism $\varphi:\mathfrak{sl}_2(\mathbb R)\to L$ such that
$$
\varphi(E)\in L_\alpha,\qquad
\varphi(-X^{\mathsf T})=\vartheta(\varphi(X))\quad
(X\in\mathfrak{sl}_2(\mathbb R)).
$$
Every nonzero homomorphism satisfying these two conditions has $\varphi(H)=h_\alpha$. For any two such homomorphisms $\varphi$ and $\psi$, one has $\psi(J)=\varphi(J)$ or $\psi(J)=-\varphi(J)$.

For the actual tangent Lie algebra of a Lie group and the actual compact map $i:C\to G$, existence in the earlier normalized-homomorphism predicate follows if $i$ is smooth and its actual differential range is the fixed Lie subalgebra of the actual Cartan differential.

**Proof.** Start with the existing root sl2 triple. The opposite root space is one dimensional. Cartan positivity makes the scalar comparing $\vartheta(e)$ with $f$ negative; rescale by the positive square root of its negative to obtain $f=-\vartheta(e)$. The matrix basis $H,E,F$ defines the required Lie homomorphism. For two maps, one-dimensionality gives a scalar comparing their positive root vectors; intertwining compares their negative root vectors by the same scalar. The canonical-coroot and bracket identities force its square to be one. The global compact-range equality gives the compact membership condition. $\square$

These hypotheses are explicit. General reductive groups with a nonzero center require a separate derived-algebra comparison; this theorem does not replace that missing comparison.


## Reduction to the derived Lie algebra

The following auxiliary assertions justify the passage to the derived Lie algebra in the normalization argument following [ABPTV (4.3)](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 710. They are background results, not separately numbered assertions in ABPTV. The elementary reductions do not identify the Lie algebra of a reductive algebraic group. The reductive decomposition is established below.

**Definition.** For a Lie algebra $L$ over a field $k$, its derived ideal is
$$
D(L)=[L,L]=\operatorname{span}_k\{[x,y]:x,y\in L\}.
$$
For a Lie subalgebra $\mathfrak a\subseteq L$ and a function $\chi:\mathfrak a\to k$, put
$$
L_\chi^{\mathrm{eig}}=\{x\in L:[h,x]=\chi(h)x\text{ for every }h\in\mathfrak a\}.
$$
If $\mathfrak a$ is nilpotent, its generalized root space is
$$
L_\chi^{\mathrm{gen}}=\{x\in L:\text{ for every }h\in\mathfrak a\text{ there exists }n\geq0\text{ with }(\operatorname{ad}(h)-\chi(h)\operatorname{id})^n x=0\}.
$$
These are the simultaneous eigenspaces and generalized root spaces for the adjoint action restricted to $\mathfrak a$.

**Proposition.** If $\chi\neq0$, then $L_\chi^{\mathrm{eig}}\subseteq D(L)$. If $\mathfrak a$ is nilpotent, then also $L_\chi^{\mathrm{gen}}\subseteq D(L)$.

**Proof.** Choose $h\in\mathfrak a$ with $\chi(h)\neq0$. For a simultaneous eigenvector $x$, the identity $\chi(h)x=[h,x]$ proves the first assertion. For the second, let $T=\operatorname{ad}(h)-\chi(h)\operatorname{id}$ and suppose $T^n x=0$. Induction on $n$ proves that $x\in D(L)$. The assertion is immediate when $n=0$. Otherwise, the induction hypothesis gives $Tx\in D(L)$, and
$$
\chi(h)x=[h,x]-Tx\in D(L).
$$
Since $\chi(h)\neq0$, it follows that $x\in D(L)$. $\square$

**Proposition.** The real Lie algebra $\mathfrak{sl}_2(\mathbb R)$ equals its derived ideal. Consequently, every Lie homomorphism $\varphi:\mathfrak{sl}_2(\mathbb R)\to L$ has a unique factorization through the inclusion $D(L)\hookrightarrow L$. Denote the resulting homomorphism by $\varphi_D$. Then $\varphi_D\neq0$ if and only if $\varphi\neq0$.

Every Lie automorphism $\vartheta$ of $L$ restricts to an automorphism $\vartheta_D$ of $D(L)$. If $\vartheta$ is involutive, then $\vartheta_D$ is involutive. Moreover,
$$
\varphi_D(-X^{\mathsf T})=\vartheta_D\varphi_D(X)\quad\text{for every }X
$$
if and only if
$$
\varphi(-X^{\mathsf T})=\vartheta\varphi(X)\quad\text{for every }X.
$$

**Proof.** The standard relations give $H=[E,F]$, $E=\frac12[H,E]$, and $F=-\frac12[H,F]$. Since $H,E,F$ span the trace-zero matrices, the first assertion follows. A Lie homomorphism maps a derived ideal into the derived ideal of its codomain. Thus the factorization is obtained by restricting the codomain of $\varphi$, and uniqueness and the nonvanishing equivalence follow from injectivity of the inclusion. The same preservation statement applied to $\vartheta$ and $\vartheta^{-1}$ gives the restricted automorphism. Involutivity and the intertwining equivalence follow by applying the injective inclusion. $\square$

**Proposition.** Let $k$ have characteristic zero, let $L$ be a finite-dimensional Lie algebra over $k$, and suppose its solvable radical equals its center $Z(L)$. If $I$ is an ideal of $L$ such that $I\cap Z(L)=0$, then the intrinsic Killing form of $I$ is nondegenerate.

**Proof.** Write $B_L$ for the Killing form of $L$, and let $I^\perp$ be the orthogonal complement of $I$ with respect to $B_L$. Invariance of $B_L$ implies that $I^\perp$ is an ideal. Put $J=I\cap I^\perp$. For $x\in J$ and $y\in[J,J]\subseteq I$, symmetry gives $B_L(x,y)=B_L(y,x)=0$. Cartan's criterion for solvability, in its ideal form, shows that $J$ is solvable. Therefore
$$
J\subseteq\operatorname{rad}(L)=Z(L).
$$
Since $J\subseteq I$ and $I\cap Z(L)=0$, one has $J=0$. The intrinsic Killing form of an ideal is the restriction of the ambient Killing form: the quotient $L/I$ is annihilated by the adjoint action of $I$, so the traces agree. Its radical is consequently $I\cap I^\perp=0$. $\square$

For $I=D(L)$, this proposition reduces nondegeneracy to $D(L)\cap Z(L)=0$. The reductive decomposition theorem below proves that disjointness from central radical alone. The comparison of the relevant Cartan subalgebras and the passage from the algebraic group to its actual tangent Lie algebra remain separate assertions.


**Proposition.** Let $L$ be a Lie algebra over a field $k$. If $I$ is an ideal and $Z(L)+I=L$, then $D(L)\subseteq I$. Consequently, if every ideal of $L$ has an ideal complement, then $D(L)\cap Z(L)=0$. If in addition $k$ has characteristic zero, $L$ is finite dimensional, and its solvable radical equals its center, then the intrinsic Killing form of $D(L)$ is nondegenerate.

Here an *ideal complement* to an ideal $J$ means an ideal $I$ satisfying $J\cap I=0$ and $J+I=L$. Thus the complement hypothesis is precisely complete reducibility of the adjoint representation; equivalently, the lattice of Lie ideals of $L$ is complemented.

**Proof.** Write $x=z+i$ with $z\in Z(L)$ and $i\in I$. For every $y\in L$, one has $[x,y]=[i,y]\in I$. Since such brackets span $D(L)$, the first assertion follows. Choose an ideal complement $I$ to $Z(L)$. Then $D(L)\subseteq I$, so
$$
D(L)\cap Z(L)\subseteq I\cap Z(L)=0.
$$
The preceding proposition, applied to $I=D(L)$, proves the final assertion. $\square$

The preceding proposition is a conditional implication. The following theorem proves the required decomposition directly from the central-radical hypothesis. Identifying the actual tangent Lie algebra from the supplied algebraic group and making the Cartan and real-point comparisons remain separate assertions.


**Theorem (reductive decomposition).** Let $k$ be a field of characteristic zero, and let $L$ be a finite-dimensional Lie algebra over $k$ whose solvable radical equals its center. Then
$$
L=Z(L)\oplus D(L),
$$
and the intrinsic Killing form of $D(L)$ is nondegenerate. No complementary-ideal hypothesis is required.

**Proof.** We first prove that a central ideal $I$ has an ideal complement whenever $Q=L/I$ has nondegenerate Killing form. Let $\rho$ be the action of $Q$ on $L$ induced by the adjoint action. Choose a basis $(b_i)$ of $Q$ and its Killing-dual basis $(b^i)$, and define its Casimir operator on $L$ by
$$
C=\sum_i\rho(b_i)\rho(b^i).
$$
Invariance of the Killing form implies that $C$ commutes with the adjoint action. Its action on the adjoint module of $Q$ is the identity: pairing $\sum_i[b_i,[b^i,x]]$ with any $y\in Q$ gives $\operatorname{tr}(\operatorname{ad}x\operatorname{ad}y)$ by Killing invariance and the dual-basis trace formula, hence gives the Killing pairing of $x$ and $y$. Nondegeneracy proves the identity.

Write $q:L\to Q$ for the quotient map. Naturality of the Casimir gives $qC=q$, and centrality of $I$ gives $C(I)=0$. Thus $x-Cx\in I$ for every $x\in L$, and $C^2=C$. The image $J=C(L)$ is an ideal, $I+J=L$, and $I\cap J=0$. Hence $L=I\oplus J$.

For $I=Z(L)$, Cartan's criterion applied to the quotient by the solvable radical gives the nondegeneracy of the Killing form of $Q$. Choose the complement $J$ just constructed. Centrality gives $D(L)\subseteq J$. Moreover, $J\simeq Q$, so $J$ has nondegenerate Killing form and is perfect in characteristic zero. Consequently $J=[J,J]\subseteq D(L)$. Therefore $J=D(L)$, proving both assertions. $\square$

**Theorem.** Let $L$ be a finite-dimensional real Lie algebra whose solvable radical equals its center. Put $D=D(L)$ and let $\iota:D\hookrightarrow L$ denote the inclusion. Let $\mathfrak b\subseteq D$ be a splitting Cartan subalgebra, and let $\vartheta$ be a Lie automorphism of $L$. Suppose the restricted automorphism $\vartheta_D$ is a Cartan involution of $D$ and satisfies $\vartheta_D(h)=-h$ for all $h\in\mathfrak b$.

For each root $\alpha$ of $(D,\mathfrak b)$, let $h_\alpha\in\mathfrak b$ be its canonical coroot. Then there exists a nonzero homomorphism $\varphi:\mathfrak{sl}_2(\mathbb R)\to L$ such that
$$
\varphi(H)=\iota(h_\alpha),\qquad
[\iota(h),\varphi(E)]=\alpha(h)\varphi(E)\quad(h\in\mathfrak b),\qquad
\varphi(-X^{\mathsf T})=\vartheta\varphi(X)\quad(X\in\mathfrak{sl}_2(\mathbb R)).
$$
For any two nonzero homomorphisms $\varphi,\psi$ satisfying the displayed root-eigenvector and intertwining conditions, one has $\psi(J)=\varphi(J)$ or $\psi(J)=-\varphi(J)$.

**Proof.** The reductive decomposition theorem gives the nondegeneracy of the intrinsic Killing form of $D$. Apply the semisimple normalization theorem to $D$, $\mathfrak b$, and $\vartheta_D$, and compose the resulting homomorphism with $\iota$. The inclusion is injective and preserves brackets, so nonvanishing, the coroot identity, the eigenvector equations, and intertwining all hold in $L$.

Conversely, every homomorphism from $\mathfrak{sl}_2(\mathbb R)$ to $L$ factors uniquely through $D$. Injectivity of $\iota$ shows that the eigenvector equations and intertwining identity hold for the restricted homomorphisms. Applying semisimple sign uniqueness in $D$ and then $\iota$ proves the assertion. $\square$

The roots in this theorem are the actual roots of the supplied Cartan subalgebra of $D$. Their identification with the roots of the algebraic split torus, and the construction of that Cartan subalgebra from the original group, are not assumed to have been proved.
