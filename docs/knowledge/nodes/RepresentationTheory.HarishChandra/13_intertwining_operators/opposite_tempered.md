---
id: unitary_shimura.opposite_tempered
title: Temperedness for the opposite minimal nilradical in the Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_transport
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.OppositeTempered
  declarations:
  - Langlands.RealCoveringGroups.HasTemperedExponents.opposite
---

# Temperedness for the opposite minimal nilradical in the Levi

**Proposition.** Let $k$ belong to the compact Levi group. Suppose that $\operatorname{Ad}(k)$ carries the first set of nilradical generators into the span of the second and that $\operatorname{Ad}(k)H_y=H'_{Dy}$ for split coordinates related as in the transport proposition. The exponent condition in the first orientation implies the condition in the second.

**Proof.** Apply the transport proposition to the invertible linear action of $k$. Covariance intertwines the split actions, and the inclusion of spans gives the inclusion of nilradical images. $\square$
