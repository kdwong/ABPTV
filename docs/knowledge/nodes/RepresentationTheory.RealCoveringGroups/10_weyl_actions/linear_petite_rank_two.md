---
id: unitary_shimura.linear_petite_rank_two
title: The level-two bound for compact rotations in type A₂
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.finite_representation_lie_differential
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Supporting calculation for Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactA2Level
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPetiteRotation
  declarations:
  - Langlands.RealCoveringGroups.eq_zero_of_compactA2_squared_eigenvalues
  - Langlands.RealCoveringGroups.imaginaryDifferential_sq_apply_of_quarterRotation_neg
  - Langlands.RealCoveringGroups.eq_zero_of_compactA2_quarterRotations_neg
verification:
  alignment: pending
---

# The level-two bound for compact rotations in type $`A_2`$

**Lemma.** Let $`K`$ be a finite-dimensional real Lie group and $`\rho`$ a smooth finite-dimensional complex representation of $`K`$. Let $`\alpha,\beta\colon\mathbb R\to K`$ be smooth one-parameter subgroups of period $`2\pi`$, with tangent generators $`X,Y\in\mathrm{Lie}(K)`$. Assume that $`[X,[X,Y]]=-Y`$ and $`[Y,[X,Y]]=X`$. Suppose that the eigenvalues of $`i\thinspace d\rho(X)`$ and $`i\thinspace d\rho(Y)`$ have absolute value at most $`2`$. Then $`\rho(\alpha(\pi/2))`$ and $`\rho(\beta(\pi/2))`$ have no common nonzero $`(-1)`$-eigenvector.

**Proof.** For either rotation $`\gamma`$, let $`D`$ be its infinitesimal action and put $`Q=\rho(\gamma(\pi/2))`$. Periodicity implies that $`iD`$ is diagonalizable with integral eigenvalues. Its spectrum is contained in $`\lbrace-2,-1,0,1,2\rbrace`$, and $`Q`$ has eigenvalue $`\exp(-\pi i m/2)`$ on the $`m`$-eigenspace. Thus $`Qv=-v`$ implies $`(iD)^2v=4v`$. Equivalently, the identity on the five eigenspaces is

$$
2(iD)^2=3\mathrm{id}+Q^2-2Q-2Q^{-1}.
$$

Put $`A=i\thinspace d\rho(X)`$ and $`B=d\rho(Y)`$. The bracket relations give $`[A,[A,B]]=B`$ and $`[B,[A,B]]=A`$. Define $`R=B+[A,B]`$ and $`L=B-[A,B]`$. Then

$$
[A,R]=R,\qquad [A,L]=-L,\qquad [R,L]=-2A,\qquad R+L=2B.
$$

Suppose that $`A^2v=4v`$ and $`B^2v=-4v`$. Write $`v=v_++v_-`$, where $`v_+=(Av+2v)/4`$ and $`v_-=(2v-Av)/4`$ have $`A`$-eigenvalues $`2`$ and $`-2`$, respectively. Since $`R`$ raises and $`L`$ lowers the eigenvalue by one, $`Rv_+=0`$ and $`Lv_-=0`$. The commutator gives $`RLv_+=-4v_+`$ and $`LRv_-=-4v_-`$. Squaring $`R+L=2B`$ yields

$$
L^2v_++R^2v_-=4(B^2+\mathrm{id})v=-12v.
$$

The left side lies in the zero eigenspace of $`A`$, so $`Av=0`$. Together with $`A^2v=4v`$ this gives $`v=0`$. The two quarter-rotation conditions imply the squared-action conditions by the first part of the proof. $`\square`$

**Lemma.** Let $`e,f,u,v`$ be elements of a Lie ring with $`[e,v]=[f,u]=0`$. Suppose that $`[e,[e,u]]`$, $`[f,[f,v]]`$, $`[u,[u,e]]`$, and $`[v,[v,f]]`$ vanish. Suppose also that $`[e,f]`$ acts by $`-1`$ on $`u`$ and by $`1`$ on $`v`$, while $`[u,v]`$ acts by $`-1`$ on $`e`$ and by $`1`$ on $`f`$. Then $`X=e-f`$ and $`Y=u-v`$ satisfy $`[X,[X,Y]]=-Y`$ and $`[Y,[X,Y]]=X`$.

**Proof.** The Jacobi identity gives $`[f,[e,u]]=u`$ and $`[e,[f,v]]=v`$. The vanishing relations give $`[X,Y]=[e,u]+[f,v]`$. Bracketing this equality with $`X`$ gives $`-u+v=-Y`$. Interchanging the pairs gives $`[Y,[Y,X]]=-X`$, and skew-symmetry gives the second identity. $`\square`$

**Remark.** The application to the original compact normalizer requires identification of these Lie algebra elements and their quarter rotations with the prescribed root vectors and representatives.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactA2Level.lean#L46) includes supplementary proofs for this entry.
