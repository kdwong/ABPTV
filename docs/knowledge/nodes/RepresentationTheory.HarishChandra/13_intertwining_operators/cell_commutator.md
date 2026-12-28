---
id: unitary_shimura.cell_commutator
title: Weights of multilinear images of inverse root powers
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cell_action
- unitary_shimura.inverse_commutator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellCommutator
  declarations:
  - Langlands.RealCoveringGroups.Bruhat.IsCellMap.weight
  - Langlands.RealCoveringGroups.Bruhat.IsCellMap.inverse_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Weights of multilinear images of inverse root powers

**Lemma.** Use the notation of the preceding definition and suppose $`J`$ satisfies the cell action identity. If $`[h_i,z_i]=a_i z_i`$ and $`[h,u]=b u`$, then $`j(f)=J(z,u,f)`$ satisfies

$$
 Bj(f)-j(C f)\equiv (c+b+\sum_i a_i)j(f)\pmod L
 \qquad(f\in F_0).
$$

In particular if $`[h_i,e_i]=a_i e_i`$ with $`e_i`$ invertible, $`z_i=e_i^{-1-k_i}`$ and $`[h,u]=-d u`$, the scalar is $`c-d-\sum_i (1+k_i)a_i`$.

**Proof.** Substitute the commutator identities in the cell action identity. Multilinearity extracts each scalar in its respective factor. Apply the preceding inverse-power lemma in each separate algebra for the second assertion. $`\square`$
