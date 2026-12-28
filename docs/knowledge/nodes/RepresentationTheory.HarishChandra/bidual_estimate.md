---
id: harish_chandra.bidual_estimate
title: The ordinary exponent bound and biduality of the inducing module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.bidual_evaluation
- harish_chandra.induced_cokernel
- harish_chandra.jacquet_estimate
- harish_chandra.dual_evaluation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.BidualEstimate
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.bidual_estimate
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The ordinary exponent bound and biduality of the inducing module

**Proposition.** For an admissible inducing module $`E`$ and a compatible character $`\nu`$, the polynomial estimate on the evaluation kernel of the normalized parabolic induction passes to the induction of $`E^{\vee\vee}`$ with the twice dualized character.

**Proof.** The character is unchanged. Induce the canonical evaluation map from $`E`$ to its bidual. The induced map is surjective by exactness of induction. The evaluation law and injectivity of the Levi map show that the evaluation kernel maps onto the new evaluation kernel. The same annihilating polynomial therefore works on the new module. $`\square`$
