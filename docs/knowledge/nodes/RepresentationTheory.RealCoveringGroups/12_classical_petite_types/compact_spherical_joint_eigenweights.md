---
id: unitary_shimura.compact_spherical_joint_eigenweights
title: Addition and realization of spherical differential weights
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.parabolic_compact_differential
- unitary_shimura.compact_coinduction_exactness
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
- unitary_shimura.linear_pseudospherical_criteria
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactSphericalJointEigenweights
  declarations:
  - Langlands.RealCoveringGroups.compactSphericalJointEigenweights
  - Langlands.RealCoveringGroups.exists_smoothIrreducibleCoinduced_of_mem_compactSphericalJointEigenweights
verification:
  alignment: pending
---

# Addition and realization of spherical differential weights

Let $K$ be a compact Lie group, let $C$ be a group, and let $i:C\to K$
be a homomorphism. Fix a family $(X_a)_{a\in A}$ of elements of the
complexified Lie algebra of $K$. A family $(\lambda_a)_{a\in A}$ of
complex scalars is called spherical for this family if there are a
smooth finite-dimensional complex representation $V$ of $K$, a
vector $v\in V$, and a linear functional $l$ invariant under $i(C)$
such that $X_av=\lambda_av$ for every $a$ and $l(v)\ne0$.

**Proposition.** The spherical families form an additive submonoid of
$\mathbb C^A$. Each spherical family is realized by a joint eigenvector
in a finite-dimensional irreducible subrepresentation of the smooth
compact-finite functions on $i(C)\backslash K$. The joint eigenvector
has nonzero evaluation at the identity.

**Proof.** The trivial representation realizes zero. For two spherical
families take the tensor product of their representations, vectors,
and linear functionals. The differential on the tensor product acts
by the sum of the two differential actions, and the product functional
has nonzero evaluation on the tensor of the vectors.

For realization, decompose the finite-dimensional representation into
irreducible summands. At least one projection of $v$ has nonzero value
under $l$ restricted to that summand. Since the projections commute with
the differential, this projection has the same joint eigenvalues.
Frobenius reciprocity sends the restricted functional to a nonzero
intertwiner into the smooth compact-finite functions. This intertwiner
is injective by irreducibility. Its value on the projected vector
evaluates at the identity to the value of the functional there.
$\square$
