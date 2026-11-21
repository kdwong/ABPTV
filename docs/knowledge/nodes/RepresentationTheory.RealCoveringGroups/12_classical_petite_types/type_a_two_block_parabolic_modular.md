---
id: unitary_shimura.type_a_two_block_parabolic_modular
title: The half-modular character on the two-block Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_general_linear_unimodular
- unitary_shimura.type_a_two_block_radical_conjugation
- unitary_shimura.type_a_parabolic_lie_group
- unitary_shimura.normalized_parabolic_inducing_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockParabolicModular
  declarations:
  - Langlands.RealCoveringGroups.modularCharacter_typeATwoBlockLeviSection
  - Langlands.RealCoveringGroups.halfModularCharacter_typeATwoBlockLeviSection
  - Langlands.RealCoveringGroups.modularCharacter_typeATwoBlockRadical_eq_one
  - Langlands.RealCoveringGroups.halfModularCharacter_typeATwoBlockParabolic
verification:
  alignment: pending
---

# The half-modular character on the two-block Levi

**Proposition.** Let $P$ be the original real parabolic for the
two-block decomposition $J=J_1\sqcup J_2$, with cocharacter weights
one and zero, respectively. Write $s(a,d)$ for the element of the
Levi section whose diagonal blocks are $a$ and $d$. In the convention
where $\Delta_P(g)$ is the scalar by which right translation by $g$
pushes forward a left Haar measure, one has
$$
\Delta_P(s(a,d))
=\left|(\det a)^{|J_2|}(\det d^{-1})^{|J_1|}\right|.
$$
The value of the half-modular character on $s(a,d)$ is the positive
square root of the displayed scalar, equivalently
$$
\exp\!\left(\tfrac12\bigl(|J_2|\log|\det a|
                      -|J_1|\log|\det d|\bigr)\right).
$$
Both characters are trivial on the kernel of the Levi projection.
Hence their values on an arbitrary element of $P$ are given by the
same formulas at its diagonal blocks.

**Proof.** Split multiplication identifies the parabolic with the
product of its normal subgroup and the Levi. The split extension
formula expresses $\Delta_P(s(a,d))$ as the product of the Haar
factor for conjugation on the normal subgroup and the modular
character of the pair $(a,d)$ on the Levi. The latter factor is
one because the Levi is the product of two unimodular general
linear groups. The normal subgroup is the additive real vector
space of rectangular matrices, and conjugation acts on it by
the linear automorphism $X\mapsto aXd^{-1}$. The change of variables
formula makes its Haar factor the absolute determinant of this
linear automorphism. Substitution of the determinant computed in
the rectangular basis gives the stated formula. The exponential
expression follows by taking real logarithms of the positive
square root. Conjugation by $s(-I,I)$ sends each radical element
$u(X)$ to its inverse $u(-X)$. Thus its positive modular character
value equals its inverse and is one. Finally every parabolic
element is a product of a kernel element and its Levi projection.
$\square$
