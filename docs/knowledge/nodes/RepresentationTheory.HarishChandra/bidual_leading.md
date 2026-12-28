---
id: harish_chandra.bidual_leading
title: Ordinary eigenforms on induction of the bidual
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.bidual_evaluation
- harish_chandra.leading_quotient
- harish_chandra.induced_cokernel
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.BidualLeading
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.bidual_leading
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary eigenforms on induction of the bidual

**Lemma.** For normalized induction from an admissible module, factorization of ordinary eigenforms through evaluation for any set of generators and any lower ray implies the corresponding factorization after passage to the finite bidual of the inducing module.

**Proof.** The canonical bidual isomorphism induces a surjection by exactness of induction. Naturality of evaluation and injectivity of the bidual map show that the evaluation kernel maps onto the evaluation kernel. Pull back ordinary eigenforms. $`\square`$
