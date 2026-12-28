---
id: unitary_shimura.type_c_symplectic_petite_table
title: Petite compact types of the linear symplectic group
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.semisimple_split_summands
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
  - Langlands.RealCoveringGroups.exists_symplecticEven_petite_with_signedSubset_phaseBounds
  - Langlands.RealCoveringGroups.exists_symplecticBalanced_petite_with_twoRow_phaseBounds
  - Langlands.RealCoveringGroups.exists_symplecticZero_petite_with_trivialWeyl
verification:
  alignment: pending
---

# Petite compact types of the linear symplectic group

Let $`G=\mathrm{Sp}(2n,\mathbb R)`$, let $`K=G\cap\mathrm{O}(2n)`$,
and let $`M=K\cap A`$, where $`A`$ is the diagonal split Cartan subgroup.
Write $`\tau_m`$ for the irreducible compact representation of highest
weight $`m`$ in the usual $`U(n)`$ weight coordinates. The spherical
multiplicity of $`\tau_m`$ is $`\mathrm{Hom}_M(\tau_m,\mathbb C)`$
with its action of $`N_K(A)/M`$.

**Lemma.** For each admissible $`k`$ the following compact types are
petite and have the indicated spherical multiplicity representations.

| Highest weight $`m`$ | Weyl representation | Range |
| --- | --- | --- |
| $`(2^k,0^{n-k})`$ | $`((n-k),(k))`$ | $`0\leq k\leq n`$ |
| $`(0^{n-k},(-2)^k)`$ | $`((n-k),(k))`$ | $`0\leq k\leq n`$ |
| $`(1^k,0^{n-2k},(-1)^k)`$ | $`(n-k,k)`$ inflated from $`S_n`$ | $`0\leq 2k\leq n`$ |

Here $`a^j`$ denotes $`j`$ repetitions of $`a`$. In the first two rows the Weyl
representation is the signed permutation representation on $`k`$-element
subsets, in which a coordinate sign acts by $`-1`$ precisely when its
coordinate belongs to the subset. In the third row with $`k>0`$, the
two-row representation is the kernel of the subset deletion map from
degree $`k`$ to degree $`k-1`$. In degree zero the representation is trivial.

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

Write $`V=\mathbb C^n`$ for the defining action of $`U(n)`$. The two signed
rows use the exterior tensor
squares of $`V`$ and its conjugate, respectively. Both have level at most
two, since the individual exterior weights on a normalized compact root
rotation have absolute value at most one. Their $`M`$-fixed spaces have
bases $`e_S\otimes e_S`$ indexed by $`k`$-element subsets $`S`$. On either
space a monomial representative acts by the induced permutation of
subsets and the product of the squares of the column phases in the
subset. These squares are real signs, so both normalizer actions are the
same signed subset representation. The representation is irreducible
and self-dual.

In the positive row take the initial $`k`$ coordinates of the exterior
basis, and in the negative row take the final $`k`$. The corresponding
diagonal tensor is fixed by $`M`$ and has the stated weight. Every weight
of the positive square has coordinates between $`0`$ and $`2`$. For $`i<j`$,
a positive root shift of the decreasing weight of the diagonal tensor
either raises a coordinate $`2`$ or lowers a coordinate $`0`$. Both violate
these bounds. For the negative square, the analogous shift either
raises a coordinate $`0`$ or lowers a coordinate $`-2`$. Thus these
diagonal tensors are highest-weight vectors.

For the balanced row in positive degree, take the kernel of contraction
on $`\bigwedge^k V\otimes\bigwedge^k\overline V`$. This kernel has level at
most two. Its spherical multiplicity is the irreducible inflated
two-row module, by the mixed exterior calculation. The tensor indexed
by the disjoint positive and negative supports of the specified weight
is a nonzero highest-weight vector in the kernel. In degree zero all
three compact weights are zero and the signed subset module on the
empty subset is trivial.

In each case the ambient compact representation is semisimple. By
[[node:unitary_shimura.semisimple_split_summands|the split summand proposition]],
choose a split irreducible compact summand and a projection $`p`$ for
which the projected highest-weight vector is nonzero. Differentiating
the intertwining identity shows that this vector has the same highest
weight. In the signed rows the original highest-weight vector is
$`M`$-fixed, and so is its image under $`p`$. In the balanced row the weight
has total zero. The [[node:unitary_shimura.type_c_phase_highest_weights|total-zero matrix-weight lemma]] gives a nonzero zero-weight vector
in the chosen summand. Since the coordinate half-turns generate $`M`$,
this vector is $`M`$-fixed.

The chosen summand therefore has nonzero spherical multiplicity.
The split-intertwiner correspondence identifies this multiplicity with
the entire irreducible spherical multiplicity of the ambient
representation. The compact level bound is inherited through the
inclusion of the summand. Its nonzero fixed vector gives occurrence
of the trivial character of $`M`$, so the summand is petite. Finally,
highest-weight uniqueness identifies the summand with the displayed
compact type $`\tau_m`$.

$`\square`$
