---
id: unitary_shimura.spherical_petite_realization
title: Realization from an irreducible spherical multiplicity
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_multiplicity_summands
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
- unitary_shimura.smooth_compact_component_coinduction
- unitary_shimura.spherical_multiplicity_dual_invariants
- unitary_shimura.petite_type_sets
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRealization
  declarations:
  - Langlands.RealCoveringGroups.exists_petiteCompactType_of_irreducible_sphericalMultiplicity
  - Langlands.RealCoveringGroups.weylTypeMk_mem_sphericalPetiteWeylConstituents_of_level
  - Langlands.RealCoveringGroups.exists_smooth_bounded_summand_of_normalizerSphericalEmbedding
verification:
  alignment: pending
---

# Realization from an irreducible spherical multiplicity

**Proposition.** Let $`K`$ be a compact Hausdorff real Lie group
contained in a group $`G`$, let $`A\leq G`$, and suppose that
$`M=A\cap K`$ is finite. Put $`W=N_K(A)/M`$. Fix a family $`(Z_\alpha)`$
in the Lie algebra of $`K`$. Let $`V`$ be a smooth finite-dimensional
complex $`K`$-representation of level at most two relative to this
family. If $`\mathrm{Hom}_M(V,\mathbb C)`$ is equivalent to an
irreducible $`W`$-representation $`\sigma`$, then there exists a petite
compact type $`U`$ containing the trivial character of $`M`$ such that
$`\mathrm{Hom}_M(U,\mathbb C)\simeq\sigma`$ as $`W`$-representations.
In particular, the class of $`\sigma`$ belongs to the corresponding
spherical petite Weyl constituent set.

**Proof.** Compact complete reducibility follows from the
[[node:unitary_shimura.smooth_locally_finite_intertwiner_lifting|equivariant lifting lemma]]. The
summand comparison yields an irreducible summand $`U`$ with the stated
multiplicity and with the same upper bound on the level. Choose a
nonzero $`M`$-invariant linear functional $`f`$ on $`U`$ and a vector $`v`$
such that $`f(v)\neq 0`$. Its average over $`M`$ is fixed by $`M`$ and has
the same value under $`f`$. This nonzero fixed vector embeds the
trivial character into $`U`$. The level bound and this embedding give
membership in the petite compact-type set. The multiplicity
equivalence gives membership in the petite Weyl constituent set.
$`\square`$

**Corollary.** An irreducible Weyl representation which embeds into the spherical multiplicity of a smooth compact representation of level at most two occurs in the spherical petite constituent set.

**Proof.** The embedding detects an irreducible compact summand by the [[node:unitary_shimura.compact_multiplicity_summands|summand comparison]]. This summand is smooth and inherits the level bound. Its nonzero spherical functional gives a fixed vector by averaging over the finite compact Cartan intersection. $`\square`$

**Proposition.** Let $`V`$ be a smooth finite-dimensional representation of a compact Hausdorff real Lie group $`K`$. Let $`N\leq K`$ and let $`M`$ be normal in $`N`$. If an irreducible representation $`T`$ of $`N/M`$ embeds in $`\mathrm{Hom}_M(V,\mathbb C)`$, then $`T`$ embeds in $`\mathrm{Hom}_M(S,\mathbb C)`$ for a smooth irreducible summand $`S`$ of $`V`$. For every family of Lie algebra elements and every bound for the level of $`V`$ on that family, the same bound holds for $`S`$.

**Proof.** Compact complete reducibility and the [[node:unitary_shimura.compact_multiplicity_summands|summand comparison]] give $`S`$ and the embedding of $`T`$. The compact inclusion of $`S`$ into $`V`$ identifies the former with a smooth subrepresentation. It intertwines the imaginary differentials, so each eigenvalue on $`S`$ also occurs on $`V`$. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalPetiteRealization.lean#L107) includes supplementary proofs for this entry.
