---
id: unitary_shimura.type_a_two_block_parabolic_radical
title: The rectangular matrix group in the original parabolic kernel
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_two_block_levi
- unitary_shimura.type_a_parabolic_levi_retraction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockParabolicRadical
  declarations:
  - Langlands.RealCoveringGroups.typeATwoBlockParabolicRadicalEquiv
verification:
  alignment: pending
---

# The rectangular matrix group in the original parabolic kernel

**Proposition.** For two blocks with the cocharacter weights one and
zero, let $N_m$ be the kernel of the original Levi projection. With
the notation of the block comparison, the map
$$
\operatorname{Mat}_{J_1,J_2}(\mathbb R)\longrightarrow N_m,\qquad
X\longmapsto e^{-1}\begin{pmatrix}1&X\\0&1\end{pmatrix}e
$$
is a topological group isomorphism, where the rectangular matrix
space is additive. The inverse is the original upper-right
submatrix.

**Proof.** Multiplication of two displayed block matrices adds their
upper-right blocks, and their inverses negate those blocks. The
Levi projection retains the diagonal blocks, so its value on such
a matrix is the identity. Conversely, in the kernel of that
projection the diagonal blocks are identities, and the lower-left
block vanishes by the parabolic condition. The block construction
and the inverse extraction are continuous in the inherited matrix
topologies. $\square$
