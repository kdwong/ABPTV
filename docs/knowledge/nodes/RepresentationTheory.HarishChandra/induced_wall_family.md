---
id: harish_chandra.induced_wall_family
title: One-variable dependence through an arbitrary outer induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_family
- harish_chandra.compact_induced_map
- harish_chandra.gallery_value
- harish_chandra.compact_pairing
- harish_chandra.regular_evaluation
- harish_chandra.simple_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.InducedWallFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.induced_wall_family_at
  - Langlands.HarishChandra.Parabolic.induced_wall_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# One-variable dependence through an arbitrary outer induction

**Theorem.** Let the two outer compact realizations have the same admissible compact space and outer twist. Assume their inducing modules vary only in the normalized coordinate $`\ell_i`$. Suppose that the inner source is generically simple and let $`T`$ be any nonzero inner line specialization at $`\ell_i(x)`$. Let $`r`$ and $`q`$ be the outer evaluations at the source and target. Then there is a nonzero gallery value $`U`$ for $`\lbrace i\rbrace`$ satisfying $`qU=Tr`$. In particular a gallery value exists.

**Proof.** Denote the two outer evaluations by $`r,q`$. Represent the inner family by $`F(t)`$ with nonzero value at $`\ell_i(x)`$ and injective off a countable set. Compact reciprocity uniquely defines $`B(t)`$ by $`qB(t)=F(t)r`$. Thus $`B`$ is independent of every other parameter. Surjectivity of $`r`$ proves nonvanishing at the indicated point. Separation by translates of $`r`$ gives injectivity of $`B`$ wherever $`F`$ is injective. Admissibility makes an injective compact endomorphism bijective. The regularity of $`B`$ follows by testing on $`q`$ and the covariance follows by parabolic reciprocity. $`\square`$
