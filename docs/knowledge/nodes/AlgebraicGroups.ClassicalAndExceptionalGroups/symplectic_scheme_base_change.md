---
id: classical_and_exceptional_groups.symplectic_scheme_base_change
title: Scalar extension of the symplectic scheme
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.symplectic_affine_chart
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeBaseChange
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.symplecticCoordinateBaseChange
  - Langlands.ClassicalAndExceptionalGroups.symplecticCoordinateBaseChange_upperLeftDeterminant
  - Langlands.ClassicalAndExceptionalGroups.symplecticSchemeBaseChangeIso
verification:
  alignment: pending
---

# Scalar extension of the symplectic scheme

**Proposition.** Let $`R`$ be a commutative ring, let $`T`$ be a
commutative $`R`$-algebra, and let $`r\geq0`$. Write $`S_R`$ and $`S_T`$ for
the symplectic coordinate algebras over the respective base rings.
There is a $`T`$-algebra isomorphism

$$
T\otimes_R S_R \simeq S_T
$$

sending the extended universal matrix to the universal matrix over
$`T`$. In particular, the isomorphism preserves the determinant of the
upper-left block. The induced isomorphism on spectra identifies the
underlying scheme of $`\mathrm{Sp}_{2r,T}`$ with the pullback of
the underlying scheme of $`\mathrm{Sp}_{2r,R}`$ along
$`\mathrm{Spec}T\to\mathrm{Spec}R`$.

**Proof.** Write $`X_R`$ and $`X_T`$ for the universal matrices. Evaluation
at $`X_T`$ defines an $`R`$-algebra homomorphism from $`S_R`$ to $`S_T`$.
It extends uniquely to a $`T`$-algebra homomorphism
$`T\otimes_R S_R\to S_T`$. Conversely, extending the entries of $`X_R`$
to $`T\otimes_R S_R`$ gives a symplectic matrix over that $`T`$-algebra.
Evaluation at this matrix defines a homomorphism
$`S_T\to T\otimes_R S_R`$. The compositions fix $`X_T`$ and the image of
$`X_R`$, respectively. The coordinate algebra homomorphisms are
determined by these entries and the scalar structure maps, so the
compositions are the respective identities. Determinants commute with
the entrywise maps. The assertion about the underlying schemes
follows from the description of affine fiber products by tensor
products. $`\square`$
