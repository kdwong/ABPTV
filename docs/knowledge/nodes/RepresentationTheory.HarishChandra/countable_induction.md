---
id: harish_chandra.countable_induction
title: Countable dimension under compact evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.countable_span
- harish_chandra.countable_sections
- harish_chandra.standard_finiteness
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.countable_of_evaluation
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.countable
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Countable dimension under compact evaluation

**Proposition.** Suppose $`V`$ is a rational pair module with compact Levi evaluation to an irreducible rational Levi module $`E`$. If the compact translates of evaluation separate vectors of $`V`$, then $`V`$ is countably spanned.

**Proof.** A nonzero vector of $`E`$ generates $`E`$ as a pair module, hence its finite compact span generates $`E`$ over the enveloping algebra. Thus $`E`$ is countably spanned. Compact evaluation embeds $`V`$ into the regular sections by separation. Take a linear left inverse of this embedding and apply it to a countable spanning set of the regular sections. $`\square`$
