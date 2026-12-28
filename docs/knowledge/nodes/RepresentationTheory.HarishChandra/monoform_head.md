---
id: harish_chandra.monoform_head
title: The simple quotient detected by a monoform contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.maximal_submodule
- harish_chandra.dual_quotients
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.MonoformHead
  declarations:
  - Langlands.HarishChandra.greatest_of_dual_monoform
  - Langlands.HarishChandra.head_of_dual_monoform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The simple quotient detected by a monoform contragredient

**Theorem.** If the finite contragredient of an algebraic
$`(\mathfrak g,K)`$-module $`V`$ is monoform, any surjection $`q`$ from
$`V`$ onto an irreducible module $`J`$ has greatest proper kernel and

$$
   \mathrm{Hom}_{\mathfrak g,K}(C,J)=0
   \quad\text{for every proper submodule } C\subset V .
$$

If $`V`$ is finitely generated over $`U(\mathfrak g)`$, such a simple
quotient exists in the category of algebraic pair modules.

**Proof.** A nonzero morphism $`C\to J`$ is surjective, contrary to
[[node:harish_chandra.dual_quotients|the exclusion of common
quotients]]. In particular $`q|_C=0`$. Hence every proper submodule
is contained in $`\ker q`$ and this kernel is proper. For existence
note that $`V\ne0`$ since its finite dual is nonzero. Apply
[[node:harish_chandra.maximal_submodule|existence of a maximal proper
submodule]] and take its quotient in the category of pair modules.
$`\square`$
