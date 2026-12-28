---
id: unitary_shimura.type_a_orthogonal_block_borel
title: Spanning by the orthogonal block Lie algebra and the Borel
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_isotropic_root_spaces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockBorel
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicCoordinates
  declarations:
  - Langlands.RealCoveringGroups.orthogonalPairingMatrixCentralizer
  - Langlands.RealCoveringGroups.orthogonalPairingBlockExchange
  - Langlands.RealCoveringGroups.orthogonalPairingMonomialMatrix
  - Langlands.RealCoveringGroups.mul_orthogonalPairingMonomialMatrix_apply
  - Langlands.RealCoveringGroups.orthogonalPairingMatrixCentralizer_sup_borel
verification:
  alignment: pending
---

# Spanning by the orthogonal block Lie algebra and the Borel

Let $`J`$ be a finite coordinate set and let $`i\mapsto i^*`$ be an
involution. The paired orthogonal Lie algebra $`\mathfrak g`$ consists
of the complex matrices $`X`$ such that $`X_{j^*,i^*}=-X_{ij}`$.
Fix real heights $`h_i`$ with $`h_{i^*}=-h_i`$ and a real number $`t`$.
Let $`\sigma`$ interchange the coordinates in each pair with $`|h_i|>t`$
and fix the other coordinates. For scalars $`s_i`$ satisfying
$`s_i s_{\sigma(i)}=1`$ and $`s_{i^*}=s_{\sigma(i)}`$, and with $`s_i=-1`$
whenever $`|h_i|\le t`$, let $`D`$ send $`e_i`$ to $`s_i e_{\sigma(i)}`$.
Write $`\mathfrak c_D`$ for the centralizer of $`D`$ in $`\mathfrak g`$ and
$`\mathfrak b`$ for the subalgebra of $`X\in\mathfrak g`$ whose entries
$`X_{ij}`$ vanish when $`h_i<h_j`$.

**Proposition.** The vector-space sum $`\mathfrak c_D+\mathfrak b`$
equals $`\mathfrak g`$.

**Proof.** Conjugation by $`D`$ is an involution preserving
$`\mathfrak g`$. Its fixed space is $`\mathfrak c_D`$. Let $`X\in\mathfrak g`$.
Right multiplication satisfies $`(XD)_{ij}=X_{i,\sigma(j)}s_j`$.
Let $`U`$ retain the entries of $`X`$ for which both coordinates have
absolute height at most $`t`$. Let $`Y`$ retain the entries of $`X`$ with
$`h_i<h_j`$ and with at least one coordinate of absolute height greater
than $`t`$. Each of these conditions is invariant under
$`(i,j)\mapsto(j^*,i^*)`$, so $`U`$ and $`Y`$ lie in $`\mathfrak g`$.
Since $`D`$ acts by $`-1`$ on the coordinates of absolute height at most
$`t`$, it commutes with $`U`$. The matrix $`N=U+Y+DYD`$ commutes with $`D`$.
If $`h_i<h_j`$ and both absolute heights exceed $`t`$, then exchanging
both signs reverses the inequality. If exactly one absolute height
exceeds $`t`$, then this height has greater absolute value and changing
its sign reverses the inequality. It follows that $`DYD`$ has no entry
where $`h_i<h_j`$, and hence that $`N_{ij}=X_{ij}`$ whenever $`h_i<h_j`$.
Thus $`X=N+(X-N)`$ with $`N\in\mathfrak c_D`$ and $`X-N\in\mathfrak b`$.
$`\square`$

**Proposition.** In the standard paired coordinates in even or odd
dimension, let $`A`$ consist of the first real coordinates of the
planes selected by the absolute height threshold. Let $`S`$ be the
diagonal involution acting by $`1`$ on $`A`$ and by $`-1`$ on the remaining
coordinates. The isotropic change of basis that diagonalizes the
imaginary plane generators carries the centralizer of $`S`$ in the
standard skew-symmetric Lie algebra to $`\mathfrak c_D`$. Consequently
the centralizer of $`S`$ and the pullback of $`\mathfrak b`$ span the
standard skew-symmetric Lie algebra.

**Proof.** Let $`P`$ be the isotropic change of basis. For a selected
plane, the two columns of $`P`$ are $`x+iy`$ and $`(x-iy)/2`$. Applying
$`S`$ exchanges these columns with respective factors $`2`$ and $`1/2`$.
On the other columns $`S`$ acts by $`-1`$. Thus $`SP=PD`$ for the monomial
matrix $`D`$ of the first proposition. If $`XP=PY`$, invertibility of
$`P`$ gives $`XS=SX`$ if and only if $`YD=DY`$. The spanning assertion
therefore follows by applying the first proposition and transporting
the two subspaces across $`P`$. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/type_a_orthogonal_block_borel.md) includes supplementary proofs for this entry.
