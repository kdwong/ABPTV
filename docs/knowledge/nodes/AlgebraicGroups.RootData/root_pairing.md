---
id: root_data.root_pairing
title: Root Pairings (Unified Framework)
kind: definition
status: formalized
primary_topic: AlgebraicGroups.RootData
topics:
- AlgebraicGroups.RootData
uses: []
lean:
  repository: mathlib
  modules:
  - Mathlib.LinearAlgebra.RootSystem.Defs
  declarations:
  - RootPairing
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Root Pairings (Unified Framework)

A **root pairing** is Mathlib4's unified generalisation that subsumes both abstract
root systems (over $`\mathbb{R}`$) and root data (over $`\mathbb{Z}`$) under a
single algebraic framework.

## Definition (Mathlib: `Mathlib.LinearAlgebra.RootSystem.Defs`)

A **root pairing** `RootPairing ι R M N` consists of:

- An index type `ι` (ranging over the roots);
- A commutative ring `R`;
- An `R`-module `M` (the **weight space**) and an `R`-module `N` (the **coweight space**),
  equipped with a perfect bilinear pairing $`\langle -, - \rangle : M \times N \to R`$;
- An injective map `root : ι ↪ M` (the **roots**);
- An injective map `coroot : ι ↪ N` (the **coroots**);
- For each index `i`, a **reflection permutation** `reflectionPerm i : ι ≃ ι`.

satisfying the following axioms:

- **(Normalisation)** $`\langle \mathrm{root}(i),\thinspace \mathrm{coroot}(i) \rangle = 2`$ for
  all `i : ι`;
- **(Reflection stability)** For each `i`, the induced permutation of roots satisfies
  $`\mathrm{root}(\mathrm{reflectionPerm}(i)(j)) = s_i(\mathrm{root}(j))`$, where the
  reflection $`s_i : M \to M`$ is defined by

  $`\displaystyle s_i(x) \thickspace=\thickspace x - \langle x,\thinspace \mathrm{coroot}(i) \rangle \cdot \mathrm{root}(i).`$

- **(Coroot reflection stability)** The same permutation satisfies

  $`\displaystyle \mathrm{coroot}(r_i(j)) =\mathrm{coroot}(j)-\langle\mathrm{root}(i),\mathrm{coroot}(j)\rangle \mathrm{coroot}(i),`$

  where $`r_i=\mathrm{reflectionPerm}(i)`$.

## Special cases

- **`RootSystem`**: A root pairing whose roots span $`M`$ and whose coroots span $`N`$.
  Finiteness, crystallographicity, and reducedness are separate conditions;
  see [[node:root_data.root_systems|root systems]].
- **`RootDatum`**: A root pairing over $`R = \mathbb{Z}`$ where `M` and `N` are finitely
  generated free $`\mathbb{Z}`$-modules (i.e.\ free abelian groups of finite rank) with a
  perfect $`\mathbb{Z}`$-bilinear pairing. This captures the algebraic-geometry notion of a
  root datum as in the Chevalley classification.

## Key Mathlib results

- Equality of root pairings requires agreement of the perfect pairing,
  the root and coroot families, and the reflection permutations.
  The normalization $`\langle\alpha_i,\alpha_i^\vee\rangle=2`$ alone
  does not determine a coroot.
- Constructing a root pairing requires both reflection identities above
  for the same permutation of the common index set.
- **Coxeter weights**: The quantity

  $`\displaystyle \mathrm{coxeterWeight}(i, j) \thickspace=\thickspace \langle \mathrm{root}(i),\thinspace \mathrm{coroot}(j) \rangle \cdot \langle \mathrm{root}(j),\thinspace \mathrm{coroot}(i) \rangle`$

  is defined as `RootPairing.coxeterWeight`. For a finite crystallographic
  pairing over a characteristic-zero field, its integral value belongs to
  $`\lbrace0,1,2,3,4\rbrace`$; see `RootPairing.coxeterWeightIn_mem_set_of_isCrystallographic`.

## Motivation for the unified framework

The `RootPairing` framework allows Mathlib to prove theorems about root systems and root
data simultaneously, without duplicating proofs. The two classical objects differ only in:

| | `RootSystem` | `RootDatum` |
|---|---|---|
| Base ring | Any (often $`\mathbb{R}`$) | $`\mathbb{Z}`$ |
| Extra axiom | Roots span $`M`$ and coroots span $`N`$ | Free finitely generated modules |
| Classical source | Bourbaki root systems | Chevalley/Tits root data |

## References

- Mathlib4 source: `Mathlib.LinearAlgebra.RootSystem.Defs`
- Bourbaki, *Groupes et Algèbres de Lie* IV–VI.
- Conrad, *Reductive Group Schemes* (2014), §1.

## Related nodes

**Formal proof status.** The root-pairing definition is formalized by the
existing Mathlib declaration. This status concerns the definition; the
related root-system and root-datum assertions have their own entries.

- [[node:root_data.root_systems|Root Systems]]
- [[node:root_data.root_data|Root Data]]
- [[node:root_data.crystallographic_and_reduced|Crystallographic and Reduced Root Systems]]
