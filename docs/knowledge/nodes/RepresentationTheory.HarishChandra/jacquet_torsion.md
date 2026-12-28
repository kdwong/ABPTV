---
id: harish_chandra.jacquet_torsion
title: Minimal Jacquet functionals and separation on a larger parabolic
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTorsion
  declarations:
  - Langlands.HarishChandra.Jacquet.torsion
  - Langlands.HarishChandra.Jacquet.mem_torsion
  - Langlands.HarishChandra.Jacquet.power_union
  - Langlands.HarishChandra.Jacquet.torsion_separates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Minimal Jacquet functionals and separation on a larger parabolic

**Definition.** Let $`D`$ be a complex vector space acted on by a family
$`N_0`$ of endomorphisms. Its space of torsion functionals is

$$
J^*_{N_0}(D)=\lbrace f\in D^*:f(N_0^kD)=0\text{ for some }k\ge0\rbrace.
$$

**Proposition.** Suppose $`N_0=N\cup M`$, each member of $`M`$ preserves
$`ND`$, and the $`M`$-adic filtration on $`D/ND`$ is separated, that is
$`\bigcap_k (ND+M^kD)=ND`$. Then the elements of $`J^*_{N_0}(D)`$
which vanish on $`ND`$ separate $`D/ND`$.

**Proof.** Induction on $`k`$ gives $`(N\cup M)^kD\subset ND+M^kD`$.
Indeed a leftmost factor in $`N`$ gives a vector in $`ND`$.
A leftmost factor in $`M`$ preserves $`ND`$ and increases the power of $`M`$.
If $`v\notin ND`$, separation gives $`k`$ with $`v\notin ND+M^kD`$.
A linear functional vanishing on this latter subspace and nonzero
on $`v`$ belongs to $`J^*_{N_0}(D)`$. $`\square`$
