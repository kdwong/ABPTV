---
id: harish_chandra.prescribe_transport
title: A prescribed operator in any equivalent realization
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.prescribe_endpoints
- harish_chandra.standard_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeTransport
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.prescribe_transport
---

# A prescribed operator in any equivalent realization

**Corollary.** Keep the hypotheses of the theorem on a prescribed
long operator. Choose arbitrary isomorphisms $`a_i:I_i\to X_i`$. Let
$`U:X_s\to X_t`$ be nonzero, with $`Ua_s=a_t`$ if $`s=t`$. Then there
is a standard system with transported operators $`T_{ij}:X_i\to X_j`$
such that $`T_{st}=U`$. These operators satisfy the identity and
composition laws, and they are nonzero on increasing intervals.

**Proof.** Apply the preceding normalization to $`a_t^{-1}Ua_s`$.
Transport by the $`a_i`$. The intermediate isomorphisms cancel in
each composition. $`\square`$
