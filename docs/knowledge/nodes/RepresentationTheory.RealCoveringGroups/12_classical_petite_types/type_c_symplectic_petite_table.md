---
id: unitary_shimura.type_c_symplectic_petite_table
title: Petite compact types of the linear symplectic group
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_phase_highest_weights
- unitary_shimura.type_c_spherical_phase_weights
- unitary_shimura.type_c_prescribed_root_rotations
- unitary_shimura.type_c_exterior_tensor_weyl
- unitary_shimura.type_c_mixed_exterior_tensor
- unitary_shimura.type_c_compact_root_weights
- unitary_shimura.compact_multiplicity_summands
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Remark 12.3 and Lemma 12.4, p. 732
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCSymplecticPetiteTable
  declarations:
  - Langlands.RealCoveringGroups.symplectic_petite_table_and_spherical_detection
verification:
  alignment: pending
---

# Petite compact types of the linear symplectic group

Let $G=\operatorname{Sp}(2n,\mathbb R)$, let $K=G\cap\operatorname O(2n)$,
and let $M=K\cap A$, where $A$ is the diagonal split Cartan subgroup.
Write $\tau_m$ for the irreducible compact representation of highest
weight $m$ in the usual $U(n)$ weight coordinates. The spherical
multiplicity of $\tau_m$ is $\operatorname{Hom}_M(\tau_m,\mathbb C)$
with its action of $N_K(A)/M$.

**Lemma.** For each admissible $k$ the following compact types are
petite and have the indicated spherical multiplicity representations.

| Highest weight $m$ | Weyl representation | Range |
| --- | --- | --- |
| $(2^k,0^{n-k})$ | $((n-k),(k))$ | $0\leq k\leq n$ |
| $(0^{n-k},(-2)^k)$ | $((n-k),(k))$ | $0\leq k\leq n$ |
| $(1^k,0^{n-2k},(-1)^k)$ | $(n-k,k)$ inflated from $S_n$ | $0\leq 2k\leq n$ |

Here $a^j$ denotes $j$ repetitions of $a$. In the first two rows the Weyl
representation is the signed permutation representation on $k$-element
subsets, in which a coordinate sign acts by $-1$ precisely when its
coordinate belongs to the subset. In the third row with $k>0$, the
two-row representation is the kernel of the subset deletion map from
degree $k$ to degree $k-1$. In degree zero the representation is trivial.

**Proof.** Use the diagonal symplectic realization. The
[[node:unitary_shimura.type_c_prescribed_root_rotations|normalized root calculation]]
expresses each compact generator as a difference of opposite root
matrices with reciprocal coefficients. The
[[node:unitary_shimura.type_c_spherical_phase_weights|coordinate phase and difference rotations]]
give the compact complexification used in the
[[node:unitary_shimura.type_c_phase_highest_weights|highest-weight calculation]].
In these coordinates the imaginary phase tangents are the diagonal
matrix units and the positive compact root spaces are strictly upper
triangular.

Write $V=\mathbb C^n$ for the defining action of $U(n)$. The two signed
rows use the exterior tensor
squares of $V$ and its conjugate, respectively. Both have level at most
two, since the individual exterior weights on a normalized compact root
rotation have absolute value at most one. Their $M$-fixed spaces have
bases $e_S\otimes e_S$ indexed by $k$-element subsets $S$. On either
space a monomial representative acts by the induced permutation of
subsets and the product of the squares of the column phases in the
subset. These squares are real signs, so both normalizer actions are the
same signed subset representation. The representation is irreducible
and self-dual.

In the positive row take the initial $k$ coordinates of the exterior
basis, and in the negative row take the final $k$. The corresponding
diagonal tensor is fixed by $M$ and has the stated weight. Every weight
of the positive square has coordinates between $0$ and $2$. For $i<j$,
a positive root shift of the decreasing weight of the diagonal tensor
either raises a coordinate $2$ or lowers a coordinate $0$. Both violate
these bounds. For the negative square, the analogous shift either
raises a coordinate $0$ or lowers a coordinate $-2$. Thus these
diagonal tensors are highest-weight vectors.

For the balanced row in positive degree, take the kernel of contraction
on $\bigwedge^k V\otimes\bigwedge^k\overline V$. This kernel has level at
most two. Its spherical multiplicity is the irreducible inflated
two-row module, by the mixed exterior calculation. The tensor indexed
by the disjoint positive and negative supports of the specified weight
is a highest-weight vector $v$ in the kernel. Pair each positive index
$i$ with a negative index $j$. If the pair has yet to be lowered, the
current vector $x$ is annihilated by $E_{ij}$ and has
$(E_{ii}-E_{jj})x=2x$. Therefore
$$E_{ij}E_{ji}x=2x,$$
so $E_{ji}x$ is nonzero. It has zero weight on both coordinates of the
pair. The lowering operator commutes with the raising operators and
diagonal elements of all other pairs. Induction gives a nonzero
zero-weight vector in every compact Lie submodule containing $v$.
The diagonal coordinate half-turns generate $M$, so a zero-weight
vector is $M$-fixed. In degree zero all three compact weights are zero
and the signed subset module on the empty subset is trivial.

In each case the ambient compact representation is semisimple. Since
its spherical multiplicity is irreducible, projection onto an
irreducible compact summand induces an isomorphism of spherical
multiplicities for some summand. The kernel of this projection contains
no nonzero $M$-fixed vector. Indeed, an $M$-fixed vector in the kernel
would be separated from zero by an invariant linear functional,
obtained by averaging a functional over $M$. Every invariant functional
factors through the projection, by the isomorphism of spherical
multiplicities. This is a contradiction. In the signed rows, the
highest-weight vector is itself fixed. In the mixed row, its image
cannot vanish either, since the kernel is a compact Lie submodule and
would otherwise contain the nonzero fixed vector just constructed.
Consequently the projected highest-weight vector identifies the
summand with the specified compact type by uniqueness of the irreducible
representation of the connected compact group with that highest weight.
The level bound is inherited
from the ambient compact representation, and its nonzero spherical
multiplicity gives occurrence of the trivial character of $M$.

$\square$
