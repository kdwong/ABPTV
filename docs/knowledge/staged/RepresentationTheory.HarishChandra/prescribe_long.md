---
id: harish_chandra.prescribe_long
title: A prescribed long operator and all its initial factors
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.prescribe_source
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeLong
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.prescribe_long
---

# A prescribed long operator and all its initial factors

**Corollary.** Let $`s`$ be an initial chamber and $`t`$ any
chamber for a standard system $`D`$. Suppose the full intertwining
space from $`s`$ to $`t`$ is spanned by $`D_{st}`$. Let $`U`$ be any
nonzero intertwiner in this space, subject to $`U=1`$ if $`s=t`$.
There exists a standard system $`T`$ with $`T_{st}=U`$ and
$`T_{si}=D_{si}`$ for $`i\ne t`$. For $`i\leq j`$ the operator $`T_{ij}`$
is the unique regular value $`V`$ with $`V T_{si}=T_{sj}`$.

**Proof.** Write $`U=aD_{st}`$. The scalar $`a`$ is nonzero. Put
$`c_t=a`$ and $`c_i=1`$ for the other chambers. All the values
$`B_i=c_iD_{si}`$ are regular and nonzero. The hypothesis in the
case $`s=t`$ ensures $`B_s=1`$. Apply the preceding theorem. $`\square`$
