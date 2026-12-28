---
id: harish_chandra.radical_extremal
title: The radical and socle under uniqueness of the extremal submodules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_socle
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.RadicalExtremal
  declarations:
  - Langlands.HarishChandra.GK.radical_eq
  - Langlands.HarishChandra.GK.socle_eq
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The radical and socle under uniqueness of the extremal submodules

**Lemma.** If $`B`$ is the greatest proper submodule of a pair module
$`X`$, then $`\mathrm{rad}X=B`$. If $`C`$ is its least nonzero
submodule, then $`\mathrm{soc}X=C`$.

**Proof.** The greatest proper submodule is maximal proper.
Every maximal proper submodule is contained in it and hence is
equal to it. Thus their intersection is $`B`$. Dually every minimal
nonzero submodule contains $`C`$, which is itself minimal nonzero,
so their sum is $`C`$. $`\square`$
