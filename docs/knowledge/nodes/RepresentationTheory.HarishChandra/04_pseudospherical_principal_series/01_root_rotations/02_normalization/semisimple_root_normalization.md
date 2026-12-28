---
id: unitary_shimura.semisimple_root_normalization
title: Cartan-compatible root homomorphisms in the semisimple setting
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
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
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SemisimpleRootNormalization
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ReductiveRootNormalization
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedCartanRadical
  declarations:
  - Langlands.RealCoveringGroups.sl2HomOfTriple
  - Langlands.RealCoveringGroups.sl2HomOfTriple_H
  - Langlands.RealCoveringGroups.sl2HomOfTriple_E
  - Langlands.RealCoveringGroups.sl2HomOfTriple_F
  - Langlands.RealCoveringGroups.sl2Hom_imageTriple
  - Langlands.RealCoveringGroups.cartan_root_hom_F_mem_rootSpace
  - Langlands.RealCoveringGroups.exists_cartan_root_sl2Hom
  - Langlands.RealCoveringGroups.cartan_root_hom_H_eq_coroot
  - Langlands.RealCoveringGroups.cartan_root_generator_eq_or_eq_neg
  - Langlands.RealCoveringGroups.exists_normalizedRootGenerator_eq_or_eq_neg_of_sl2Triple
  - Langlands.RealCoveringGroups.normalizedRootHom_H_eq_coroot
  - Langlands.RealCoveringGroups.sl2_derivedSeries_one_eq_top
  - Langlands.RealCoveringGroups.sl2Hom_mem_derivedSeries
  - Langlands.RealCoveringGroups.rootSpace_le_derivedSeries
  - Langlands.RealCoveringGroups.sl2HomDerived
  - Langlands.RealCoveringGroups.sl2HomDerived_incl
  - Langlands.RealCoveringGroups.sl2HomDerived_ne_zero_iff
  - Langlands.RealCoveringGroups.derivedLieEquiv
  - Langlands.RealCoveringGroups.derivedLieEquiv_involutive
  - Langlands.RealCoveringGroups.sl2HomDerived_cartan_iff
  - Langlands.RealCoveringGroups.isKilling_ideal_of_disjoint_center
  - Langlands.RealCoveringGroups.exists_derived_cartan_root_sl2Hom
  - Langlands.RealCoveringGroups.derived_cartan_root_generator_eq_or_eq_neg
  - Langlands.RealCoveringGroups.hasCentralRadical_of_hasTrivialRadical_derivedSeries
  - Langlands.RealCoveringGroups.isKilling_of_posDef_cartanForm
  - Langlands.RealCoveringGroups.hasCentralRadical_of_posDef_derived_cartanForm
---

# Cartan-compatible root homomorphisms in the semisimple setting

## Semisimple normalization

Let $`L`$ be a finite-dimensional real Lie algebra with nondegenerate Killing form $`B_L`$, and let $`\mathfrak a`$ be a splitting Cartan subalgebra. A *Cartan involution* is an involutive Lie automorphism $`\vartheta`$ for which $`(x,y)\mapsto-B_L(x,\vartheta y)`$ is positive definite. Suppose $`\vartheta(h)=-h`$ for every $`h\in\mathfrak a`$. Put

$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad J=E-F.
$$

For a root $`\alpha`$, write

$$
L_\alpha=\lbrace x\in L:[h,x]=\alpha(h)x\text{ for every }h\in\mathfrak a\rbrace,
$$

and let $`h_\alpha`$ be its canonical coroot, characterized by
$`h_\alpha\in[L_\alpha,L_{-\alpha}]`$ and $`\alpha(h_\alpha)=2`$.

**Theorem (semisimple normalization).** For every nonzero root $`\alpha`$, there exists a nonzero Lie homomorphism $`\varphi:\mathfrak{sl}_2(\mathbb R)\to L`$ satisfying

$$
\varphi(E)\in L_\alpha,\qquad
\varphi(-X^{\mathsf T})=\vartheta(\varphi(X))
\quad(X\in\mathfrak{sl}_2(\mathbb R)).
$$

Every nonzero homomorphism satisfying these conditions has $`\varphi(H)=h_\alpha`$. For any two such homomorphisms $`\varphi,\psi`$, either $`\psi(J)=\varphi(J)`$ or $`\psi(J)=-\varphi(J)`$.

**Proof.** The root-space theorem gives an $`\mathfrak{sl}_2`$-triple $`(h_\alpha,e,f)`$ with $`e\in L_\alpha`$ and $`f\in L_{-\alpha}`$. The identity $`\vartheta|_{\mathfrak a}=-1`$ implies $`\vartheta(L_\alpha)=L_{-\alpha}`$. Since the root spaces are one dimensional, write $`\vartheta(e)=af`$ with $`a\in\mathbb R^\times`$. Killing invariance gives

$$
2B_L(e,f)=B_L(h_\alpha,h_\alpha)>0.
$$

The inequality follows from Cartan positivity and $`\vartheta(h_\alpha)=-h_\alpha`$. Cartan positivity also gives $`-aB_L(e,f)>0`$, so $`a<0`$. Put $`s=\sqrt{-a}`$, $`e'=s^{-1}e`$, and $`f'=sf`$. Then $`(h_\alpha,e',f')`$ is an $`\mathfrak{sl}_2`$-triple and $`f'=-\vartheta(e')`$. The map sending $`(H,E,F)`$ to this triple preserves brackets and intertwines the two involutions on a basis. It is the required homomorphism.

Now let $`\varphi`$ be any nonzero homomorphism satisfying the conditions. Its three standard images satisfy the $`\mathfrak{sl}_2`$ relations, and $`\varphi(E)\ne0`$: otherwise $`\varphi(H)=[\varphi(E),\varphi(F)]=0`$, then $`\varphi(F)=-\tfrac12[\varphi(H),\varphi(F)]=0`$, contradicting $`\varphi\ne0`$. Also $`\varphi(F)=-\vartheta(\varphi(E))\in L_{-\alpha}`$. Write $`\varphi(E)=re`$ and $`\varphi(F)=tf`$. Then $`\varphi(H)=rt h_\alpha`$, and $`[\varphi(H),\varphi(E)]=2\varphi(E)`$ gives $`rt=1`$. Thus $`\varphi(H)=h_\alpha`$.

For two such maps, write $`\psi(E)=c\varphi(E)`$ with $`c\ne0`$. Intertwining gives $`\psi(F)=c\varphi(F)`$. Taking brackets yields $`h_\alpha=c^2h_\alpha`$, so $`c=1`$ or $`c=-1`$. Consequently $`\psi(J)=c\varphi(J)`$. $`\square`$

**Corollary.** Suppose $`L=\mathrm{Lie}(G)`$, where $`G`$ is a real Lie group, and $`i:C\to G`$ is a smooth Lie group homomorphism satisfying $`\mathrm{range}(di_1)=L^\vartheta`$. Every homomorphism constructed in the theorem satisfies $`\varphi(J)\in\mathrm{range}(di_1)`$.

**Proof.** Negative transpose fixes $`J`$, so intertwining gives $`\vartheta(\varphi(J))=\varphi(J)`$. Apply the equality of the differential range with the fixed subalgebra. $`\square`$

**Lemma.** Suppose that $`\vartheta`$ is an involution negating the split
Cartan subalgebra $`\mathfrak a`$ of a finite-dimensional semisimple real Lie
algebra. Let $`(H,X,Y)`$ be an $`\mathfrak{sl}_2`$-triple with $`H\in\mathfrak a`$
and $`\vartheta X=-Y`$. If the eigenspace of $`\mathrm{ad}H`$ for the
eigenvalue $`2`$ is one-dimensional, then $`X-Y=\pm Z_\alpha`$ for a split
root $`\alpha`$, where $`Z_\alpha`$ is the prescribed normalized generator.

**Proof.** Since $`\mathfrak a`$ commutes with $`H`$, it preserves the line
$`\mathbb R X`$. The character of its Lie algebra action on that line is
a linear functional $`\alpha`$ with $`\alpha(H)=2`$. Thus $`\alpha`$ is a
split root and $`X`$ is a root vector. Since $`\vartheta^2=1`$,
$`\vartheta Y=-X`$. The homomorphism carrying the standard triple to
$`(H,X,Y)`$ therefore satisfies the normalization conditions for $`\alpha`$.
The sign comparison gives $`X-Y=\pm Z_\alpha`$. $`\square`$

## The derived ideal

For a Lie algebra $`L`$ over a field $`k`$, put

$$
D(L)=[L,L]=\mathrm{span}_k\lbrace[x,y]:x,y\in L\rbrace.
$$

For a Lie subalgebra $`\mathfrak a\subseteq L`$ and a function $`\chi:\mathfrak a\to k`$, define

$$
L_\chi^{\mathrm{eig}}=\lbrace x\in L:[h,x]=\chi(h)x\text{ for every }h\in\mathfrak a\rbrace.
$$

If $`\mathfrak a`$ is nilpotent, define its generalized root space by

$$
L_\chi^{\mathrm{gen}}=\lbrace x\in L:\text{for every }h\in\mathfrak a\text{ there exists }n\geq0
\text{ such that }(\mathrm{ad}(h)-\chi(h)\mathrm{id})^nx=0\rbrace.
$$

**Lemma (nonzero weights).** If $`\chi\ne0`$, then $`L_\chi^{\mathrm{eig}}\subseteq D(L)`$. If $`\mathfrak a`$ is nilpotent, then $`L_\chi^{\mathrm{gen}}\subseteq D(L)`$ as well.

**Proof.** Choose $`h`$ with $`\chi(h)\ne0`$. For an eigenvector $`x`$, the equation $`\chi(h)x=[h,x]`$ proves the claim. For a generalized root vector, pass to $`L/D(L)`$, on which $`\mathrm{ad}(h)`$ acts trivially. If $`(\mathrm{ad}(h)-\chi(h)\mathrm{id})^nx=0`$, its image in the quotient satisfies $`(-\chi(h))^n\overline x=0`$. Since the scalar is nonzero, $`\overline x=0`$. $`\square`$

**Lemma (factorization).** Every real Lie homomorphism $`\varphi:\mathfrak{sl}_2(\mathbb R)\to L`$ factors uniquely through $`D(L)\hookrightarrow L`$. The resulting homomorphism $`\varphi_D`$ is nonzero if and only if $`\varphi`$ is nonzero. Every Lie automorphism $`\vartheta`$ of $`L`$ restricts to an automorphism $`\vartheta_D`$ of $`D(L)`$; involutivity is preserved. Moreover, $`\varphi_D`$ intertwines negative transpose and $`\vartheta_D`$ if and only if $`\varphi`$ intertwines negative transpose and $`\vartheta`$.

**Proof.** The identities $`H=[E,F]`$, $`E=\frac12[H,E]`$, and $`F=-\frac12[H,F]`$ show that $`\mathfrak{sl}_2(\mathbb R)`$ equals its derived ideal. Lie homomorphisms preserve derived ideals, which gives the factorization. Apply the same preservation statement to $`\vartheta`$ and its inverse to obtain $`\vartheta_D`$. All remaining assertions follow from injectivity of the inclusion $`D(L)\hookrightarrow L`$. $`\square`$

## Reductive decomposition

Write $`Z(L)`$ for the center and $`\mathrm{rad}(L)`$ for the solvable radical, the largest solvable ideal. An *ideal complement* of an ideal $`I`$ is an ideal $`J`$ such that $`L=I\oplus J`$.

**Lemma (Killing forms of ideals).** Let $`k`$ have characteristic zero, let $`L`$ be finite dimensional, and suppose $`\mathrm{rad}(L)=Z(L)`$. If an ideal $`I`$ satisfies $`I\cap Z(L)=0`$, its intrinsic Killing form is nondegenerate.

**Proof.** Let $`I^\perp`$ be the orthogonal complement of $`I`$ for the Killing form $`B_L`$. Invariance makes $`I^\perp`$ an ideal. Cartan's solvability criterion, applied to $`I\cap I^\perp`$, shows that this ideal is solvable, hence contained in $`Z(L)`$. It is therefore zero. The adjoint action of $`I`$ on $`L/I`$ is trivial, so the intrinsic Killing form of $`I`$ is $`B_L|_{I\times I}`$. Its radical is $`I\cap I^\perp=0`$. $`\square`$

**Lemma (ideal complements).** Let $`L`$ be a Lie algebra over any field. If $`I`$ is an ideal with $`Z(L)+I=L`$, then $`D(L)\subseteq I`$. In particular, if every ideal has an ideal complement, then $`D(L)\cap Z(L)=0`$. Under the additional hypotheses of the preceding lemma, the intrinsic Killing form of $`D(L)`$ is nondegenerate.

**Proof.** Writing $`x=z+i`$ gives $`[x,y]=[i,y]\in I`$. The brackets span $`D(L)`$, so $`D(L)\subseteq I`$. Choose a complement to $`Z(L)`$ for the second assertion and apply the preceding lemma for the third. $`\square`$

**Theorem (reductive decomposition).** Let $`k`$ have characteristic zero and let $`L`$ be finite dimensional with $`\mathrm{rad}(L)=Z(L)`$. Then

$$
L=Z(L)\oplus D(L),
$$

and the intrinsic Killing form of $`D(L)`$ is nondegenerate.

**Proof.** Set $`Q=L/Z(L)`$ and write $`q:L\to Q`$ for the quotient map. The Lie algebra $`Q`$ is semisimple, so its Killing form is nondegenerate. Centrality gives a representation $`\rho`$ of $`Q`$ on $`L`$ induced by the adjoint action. For a basis $`(b_i)`$ of $`Q`$ and its Killing-dual basis $`(b^i)`$, put

$$
C=\sum_i\rho(b_i)\rho(b^i).
$$

Killing invariance implies that $`C`$ commutes with the adjoint action. The corresponding operator on the adjoint representation of $`Q`$ is the identity: pairing $`\sum_i[b_i,[b^i,x]]`$ with $`y`$ gives $`\mathrm{tr}(\mathrm{ad}x\mathrm{ad}y)`$ by invariance and the dual-basis trace formula. Nondegeneracy proves the assertion.

It follows that $`qC=q`$; centrality also gives $`C(Z(L))=0`$. Hence $`x-Cx\in Z(L)`$ and $`C^2=C`$. Its image $`I=C(L)`$ is an ideal complement of $`Z(L)`$. Thus $`D(L)\subseteq I`$ by the preceding lemma. Since $`I\simeq Q`$ is semisimple, it is perfect, whence $`I=[I,I]\subseteq D(L)`$. Therefore $`I=D(L)`$, and its Killing form is nondegenerate. $`\square`$

The two assertions are [`TauCeti.isCompl_center_derivedSeries` and
`TauCeti.isKilling_derivedSeries`](../../../../../../../lean/vendor/lie-integration/TauCeti/Algebra/Lie/Reductive/Basic.lean#L448).

## Normalization in the derived Cartan subalgebra

**Theorem (derived normalization).** Let $`L`$ be a finite-dimensional real Lie algebra with $`\mathrm{rad}(L)=Z(L)`$. Put $`D=D(L)`$ and let $`\iota:D\hookrightarrow L`$ be the inclusion. Let $`\mathfrak b`$ be a splitting Cartan subalgebra of $`D`$, and let $`\vartheta`$ be a Lie automorphism of $`L`$ whose restriction $`\vartheta_D`$ is a Cartan involution satisfying $`\vartheta_D(h)=-h`$ for all $`h\in\mathfrak b`$.

For every nonzero root $`\alpha`$ of $`(D,\mathfrak b)`$, with canonical coroot $`h_\alpha`$, there exists a nonzero Lie homomorphism $`\varphi:\mathfrak{sl}_2(\mathbb R)\to L`$ satisfying

$$
\varphi(H)=\iota(h_\alpha),\qquad
[\iota(h),\varphi(E)]=\alpha(h)\varphi(E)\quad(h\in\mathfrak b),\qquad
\varphi(-X^{\mathsf T})=\vartheta(\varphi(X))\quad(X\in\mathfrak{sl}_2(\mathbb R)).
$$

Every nonzero homomorphism satisfying the root-eigenvector and intertwining conditions has this value on $`H`$. For two such homomorphisms $`\varphi,\psi`$, either $`\psi(J)=\varphi(J)`$ or $`\psi(J)=-\varphi(J)`$.

**Proof.** The reductive decomposition theorem makes the intrinsic Killing form of $`D`$ nondegenerate. Apply semisimple normalization to $`(D,\mathfrak b,\vartheta_D)`$ and compose with $`\iota`$. Conversely, the factorization lemma sends any homomorphism under consideration to $`D`$ and preserves its hypotheses. The canonical-coroot and sign assertions follow from semisimple normalization and injectivity of $`\iota`$. $`\square`$

The roots in this statement belong to the supplied Cartan subalgebra of $`D`$. Application to the original algebraic roots requires the separate comparisons in Section 4.

## Central radical from the derived Cartan form

**Proposition.** Let $`L`$ be a finite-dimensional Lie algebra over any field and put $`D=D(L)`$. If $`\mathrm{rad}(D)=0`$, then $`\mathrm{rad}(L)=Z(L)`$.

**Proof.** Put $`R=\mathrm{rad}(L)`$. The ideal $`R\cap D`$ of $`D`$ is solvable, so it is zero. For $`x\in R`$ and $`y\in L`$, the bracket $`[y,x]`$ belongs to both $`R`$ and $`D`$, hence vanishes. Thus $`R\subseteq Z(L)`$. The reverse inclusion follows because the center is an abelian ideal. $`\square`$

**Proposition.** Let $`L`$ be a finite-dimensional real Lie algebra with Killing form $`B_L`$, and let $`\vartheta`$ be a Lie automorphism. If $`-B_L(X,\vartheta X)>0`$ for every nonzero $`X`$, then $`B_L`$ is nondegenerate.

**Proof.** An element in the radical of $`B_L`$ satisfies $`B_L(X,\vartheta X)=0`$ and therefore vanishes. Symmetry gives nondegeneracy. $`\square`$

**Corollary.** Let $`L`$ be a finite-dimensional real Lie algebra, let $`\vartheta`$ be a Lie automorphism, and let $`B_D`$ be the intrinsic Killing form of $`D=D(L)`$. If $`-B_D(X,\vartheta_DX)>0`$ for every nonzero $`X\in D`$, then $`\mathrm{rad}(L)=Z(L)`$.

**Proof.** The preceding proposition makes $`B_D`$ nondegenerate. Cartan's criterion gives $`\mathrm{rad}(D)=0`$, and the first proposition gives the conclusion. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_root_rotations/02_normalization/semisimple_root_normalization.md) includes supplementary proofs for this entry.
