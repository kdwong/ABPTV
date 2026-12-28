---
id: harish_chandra.generation_from_truncation
title: Finite generation of a contragredient pair by one ordinary quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.truncation_length
- harish_chandra.joint_generation
- harish_chandra.compact_chains
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.GenerationFromTruncation
  declarations:
  - Langlands.HarishChandra.Jacquet.HasBoundedExponents.finite_pair
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation of a contragredient pair by one ordinary quotient

**Theorem.** Let $`D,V`$ be admissible algebraic modules with
$`D\simeq V^\vee`$. Assume the integral Iwasawa hypotheses with
finite-dimensional nilpotent $`\mathfrak u`$. If $`D`$ has
uniform ordinary exponent bounds and $`D/\mathfrak uD`$ is
finite dimensional, then both $`D`$ and $`V`$ are finitely
generated over $`U(\mathfrak g)`$.

**Proof.** The length theorem gives both chain conditions
on $`D`$. The descending chain condition on $`D`$ transfers to
$`V^\vee`$ and hence gives the ascending chain condition on $`V`$.
The finite generation lemma applies to both modules.
$`\square`$
