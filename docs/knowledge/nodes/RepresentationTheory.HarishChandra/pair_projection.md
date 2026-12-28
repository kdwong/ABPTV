---
id: harish_chandra.pair_projection
title: A surjection of pairs preserving the compact group
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_action
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairProjection
  declarations:
  - Langlands.HarishChandra.IsPairProjection
  - Langlands.HarishChandra.IsPairProjection.compatible
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A surjection of pairs preserving the compact group

**Definition.** A projection of pairs $`(\mathfrak g_1,K)`$ onto
$`(\mathfrak g,K)`$ is a surjective Lie homomorphism $`r`$ preserving
the adjoint $`K`$-action and the compact Lie algebra embedding, with
the same algebraic group structure on $`K`$.

**Proposition.** If $`\lambda`$ is a $`K`$-invariant character of
$`\mathfrak g_1`$ vanishing on $`\mathfrak k`$, inflation followed
by scalar twist carries algebraic pair modules to algebraic pair
modules.

**Proof.** Rationality concerns the unchanged compact action.
Covariance follows from the equivariance of $`r`$ and invariance of
$`\lambda`$. On compact directions $`r`$ induces the identity and
$`\lambda`$ vanishes, giving the prescribed differential. $`\square`$
