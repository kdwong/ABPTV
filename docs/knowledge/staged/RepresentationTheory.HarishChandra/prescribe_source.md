---
id: harish_chandra.prescribe_source
title: Normalization by a prescribed family from the initial chamber
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.system_rescaling
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeSource
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.prescribe_source
---

# Normalization by a prescribed family from the initial chamber

**Theorem.** Suppose $`D`$ is a standard rational system and $`s`$
an initial chamber. For each chamber $`i`$ let $`B_i:I_s\to I_i`$ be a
nonzero regular value, with $`B_s=1`$. There is a standard rational
system $`T`$ with $`T_{si}=B_i`$. For all $`i\leq j`$ and every regular
value $`U:I_i\to I_j`$ one has

$$
U B_i=B_j\quad\Longleftrightarrow\quad U=T_{ij}.
$$

**Proof.** Write $`B_i=c_iD_{si}`$ using the regular line theorem.
Then $`c_i\ne0`$ and $`c_s=1`$. The maps $`T_{ij}=c_jD_{ij}/c_i`$
form a standard system by scalar rescaling. Its product law gives
$`T_{ij}B_i=B_j`$. Every other regular value is a scalar multiple of
$`T_{ij}`$. Equality after composition with $`B_i`$ forces that scalar
to be $`1`$ because $`B_j\ne0`$. $`\square`$
