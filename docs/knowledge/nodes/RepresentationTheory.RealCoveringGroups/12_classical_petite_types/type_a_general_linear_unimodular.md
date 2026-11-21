---
id: unitary_shimura.type_a_general_linear_unimodular
title: Unimodularity of the real general linear group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cocharacter_conjugation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearUnimodular
  declarations:
  - Langlands.RealCoveringGroups.modularCharacter_continuousMulEquiv
  - Langlands.RealCoveringGroups.modularCharacter_typeAGeneralLinear_eq_one
verification:
  alignment: pending
---

# Unimodularity of the real general linear group

**Proposition.** For every finite index set $J$, the modular
character of $\operatorname{GL}(J,\mathbb R)$ is identically one.

**Proof.** A topological group isomorphism carries a left Haar
measure to a left Haar measure and commutes with right translation
by corresponding elements. Consequently it preserves the modular
character. The inverse-transpose automorphism of the general linear
group sends every diagonal element to its inverse. For a
transvection $I+cE_{ij}$ with $i\ne j$, conjugation by the diagonal
matrix with entry $-1$ at $i$ and entry $1$ elsewhere yields
$I-cE_{ij}$, the inverse transvection. In both cases the modular
character equals its value on the inverse, hence its square is
one. Each value is positive, so the modular character is one on
these elements. Invertible diagonal matrices and transvections
generate the general linear group, and the modular character is
multiplicative. $\square$
