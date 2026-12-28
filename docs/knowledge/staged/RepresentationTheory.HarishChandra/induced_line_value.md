---
id: harish_chandra.induced_line_value
title: An adjacent normalized operator determines its inner normalization
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induced_wall_family
- harish_chandra.gallery_value
- harish_chandra.line_value
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.InducedLineValue
  declarations:
  - Langlands.HarishChandra.Parabolic.induced_line_value
---

# An adjacent normalized operator determines its inner normalization

**Proposition.** Let $`r,q`$ be the two evaluations in a common
outer compact induction. Suppose the inner families depend on
the one wall coordinate $`\alpha_i`$ and the source is generically
irreducible on this line. Suppose a nonzero regular inner line
specialization exists. Let $`U`$ be a nonzero outer intertwiner
spanning the space of regular specializations along a direction
$`w`$ with $`\alpha_j(w)=1`$ for all walls. Then there is exactly
one nonzero regular inner line specialization $`T`$ such that

$$
 qU=Tr .
$$

**Proof.** Choose a nonzero inner line value $`T_0`$. The preceding
induction result gives a nonzero gallery value $`U_0`$ with
$`qU_0=T_0r`$. This gallery value is regular along $`w`$, hence
$`U_0=cU`$ with $`c\ne0`$. Put $`T=c^{-1}T_0`$. Regular line values
are closed under scalar multiplication, and $`qU=Tr`$. The
evaluation $`r`$ is onto, so the identity determines $`T`$ uniquely.
$`\square`$
