---
id: unitary_shimura.type_a_two_block_levi
title: The two general linear factors of the real matrix Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_parabolic_levi_retraction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLevi
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLeviTopology
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLeviSubgroups
  declarations:
  - Langlands.RealCoveringGroups.typeATwoBlockWeights
  - Langlands.RealCoveringGroups.typeATwoBlockLeviMulEquiv
  - Langlands.RealCoveringGroups.typeATwoBlockLeviMulEquiv_submatrix
  - Langlands.RealCoveringGroups.typeATwoBlockLeviMulEquiv_mem_orthogonal_iff
  - Langlands.RealCoveringGroups.typeATwoBlockLeviHomeomorph
  - Langlands.RealCoveringGroups.typeATwoBlockLeviCompactEquiv
  - Langlands.RealCoveringGroups.antitone_typeATwoBlockWeights
  - Langlands.RealCoveringGroups.typeATwoBlockLeviMulEquiv_mem_borel_iff
  - Langlands.RealCoveringGroups.typeATwoBlockLeviBorelEquiv
verification:
  alignment: pending
---

# The two general linear factors of the real matrix Levi

**Proposition.** Let $e:J\simeq J_1\sqcup J_2$ be an equivalence
of finite coordinate sets, with $J$ linearly ordered. Let $m$ have
weight one on the first block and weight zero on the second,
and let $L_m$ be the matrix Levi subgroup for $m$. The correspondence
$$
\operatorname{GL}(J_1,\mathbb R)\times\operatorname{GL}(J_2,\mathbb R)
\longrightarrow L_m,\qquad (a,d)\longmapsto
e^{-1}\begin{pmatrix}a&0\\0&d\end{pmatrix}e
$$
is an isomorphism of groups. Taking the two original diagonal
submatrices gives the inverse. The isomorphism carries
$\operatorname O(J_1)\times\operatorname O(J_2)$ onto
$L_m\cap\operatorname O(J)$.

**Proof.** The block diagonal matrix construction is multiplicative,
as is reindexing by $e$. Its outputs have no entries joining distinct
cocharacter weights. The diagonal blocks recover the two factors,
so the map is injective. Conversely, for a matrix in $L_m$, the
two opposite triangular conditions make the off-diagonal blocks
vanish after reindexing by $e$. Invertibility of this block diagonal
matrix implies invertibility of both diagonal blocks. The pair of
these diagonal blocks maps to the given matrix. The product of the
block diagonal matrix with its transpose is block diagonal with
diagonal blocks $aa^t$ and $dd^t$. Hence the matrix is orthogonal
exactly when both blocks are orthogonal. $\square$

**Corollary.** The matrix block isomorphism is a homeomorphism for
the inherited matrix topologies on the general linear groups and on
the Levi subgroup.

**Proof.** Taking the underlying invertible matrix gives an embedding
of the general linear group into the space of real matrices.
Formation and reindexing of the block diagonal matrix and extraction of
each diagonal submatrix are continuous on matrix spaces. The two
matrix formulas therefore give continuity in both directions. $\square$

**Corollary.** Equip the two blocks with their induced orders. Then
the block isomorphism restricts to a topological group isomorphism
from the product of their upper triangular subgroups onto the
intersection of the original upper triangular subgroup with $L_m$.
Its restriction from the product of the two orthogonal groups onto
the orthogonal subgroup of $L_m$ is also a topological group
isomorphism. If every coordinate in the first block precedes every
coordinate in the second, the cocharacter weights are antitone.

**Proof.** For a block diagonal matrix, upper triangularity is
equivalent to upper triangularity in both diagonal blocks with their
induced orders. Orthogonality is equivalent to orthogonality in both
blocks by the proposition. Restriction of the homeomorphism gives
the two topological isomorphisms. The final assertion follows from
the order of the two constant weights. $\square$
