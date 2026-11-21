---
id: unitary_shimura.type_a_orthogonal_grassmann_restriction
title: Restriction of real Grassmannian functions to the special orthogonal group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_block_subgroup
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.linear_pseudospherical_criteria
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannRestriction
  declarations:
  - Langlands.RealCoveringGroups.typeAOrthogonalBlock_factor_specialOrthogonal
  - Langlands.RealCoveringGroups.typeARestrictOrthogonalGrassmannFunctions
  - Langlands.RealCoveringGroups.typeARestrictOrthogonalGrassmannFunctions_injective
  - Langlands.RealCoveringGroups.exists_typeAOrthogonalGrassmannExtension
  - Langlands.RealCoveringGroups.typeARestrictOrthogonalGrassmannFunctions_surjective
  - Langlands.RealCoveringGroups.exists_typeAOrthogonalGrassmannCompactFiniteExtension
  - Langlands.RealCoveringGroups.exists_typeASpecialOrthogonalGrassmannIntertwiner_of_restriction
verification:
  alignment: pending
---

# Restriction of real Grassmannian functions to the special orthogonal group

Let $K=\operatorname O(n)$, where $n\ge1$, and let $K_A$ be the
orthogonal subgroup preserving a coordinate block and its orthogonal
complement. Write $K^0=\operatorname{SO}(n)$.

**Proposition.** The product $K_AK^0$ equals $K$. Restriction of
complex functions from $K$ to $K^0$ defines an injective map from
the functions on $K_A\backslash K$ to the functions on
$(K_A\cap K^0)\backslash K^0$, equivariant for right translation
by $K^0$.

**Proof.** A coordinate reflection belongs to $K_A$ because it
is diagonal. Its determinant is $-1$. Every determinant-$-1$
matrix is therefore a product of this reflection and a matrix of
determinant $1$, proving the factorization. Restriction preserves
left invariance under $K_A\cap K^0$ and commutes with right
translation. The factorization and left invariance under $K_A$
determine the value of a function at every element of $K$ from its
values on $K^0$. $\square$

**Proposition.** The restriction map is surjective, and a smooth
function on the special orthogonal quotient has a smooth extension
in the orthogonal Cayley atlas.

**Proof.** For a function $f$ on $(K_A\cap K^0)\backslash K^0$ define
its extension at $g\in K$ to be $f(s)$ for any factorization $g=bs$
with $b\in K_A$ and $s\in K^0$. If $bs=b's'$, then
$ss'^{-1}=b^{-1}b'\in K_A\cap K^0$, so the extension is well-defined.
Left multiplication by a block element alters only the first factor.
At $s\in K^0$ the factorization $s=1s$ gives back $f(s)$.
Choose the special orthogonal factor by translating the determinant
components to the determinant kernel. This factor depends smoothly
on $g$ in the orthogonal Cayley atlas. Its composition with a smooth
$f$ therefore yields a smooth extension. $\square$

**Corollary.** A smooth compact-finite function on the special
orthogonal quotient extends to a smooth compact-finite function on
the orthogonal quotient.

**Proof.** The inverse of restriction is equivariant for the special
orthogonal group, so the extended function generates a
finite-dimensional representation of this group. The special
orthogonal subgroup has finite index in the orthogonal group.
The span of the orthogonal translates is the sum of the translates
of that finite-dimensional representation by coset representatives.
It is therefore finite-dimensional. Smoothness follows from the
proposition. $\square$

**Corollary.** If an irreducible orthogonal type occurs in the
functions on $K_A\backslash K$, each of its special orthogonal
subrepresentations occurs in the restricted function representation.

**Proof.** The original nonzero intertwiner is injective by
irreducibility. Compose the inclusion of the special orthogonal
subrepresentation with this intertwiner and with restriction of
the functions. The composite is injective. $\square$
