---
id: unitary_shimura.inducing_family
title: The canonical character family of a Cartan chamber
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.inducing_metric
- unitary_shimura.split_levi_fixed
- harish_chandra.complex_split_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingFamily
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.inducing_properties
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.inducing_family
---

# The canonical character family of a Cartan chamber

**Theorem.** Suppose the real compact Levi is Zariski dense
in its complexification and embeds in the ambient compact real
form. The elements $`J_P(\mu)`$ are central in the Levi algebra,
are fixed by the full compact Levi and are orthogonal to the
ambient compact algebra. Consequently their complex linear
extension is a split family of inducing directions.

**Proof.** By the coroot formula these directions vanish on the
simple Levi roots. Centrality and compact invariance follow from
the corresponding results for the face. Orthogonality follows
from the noncompact Cartan summand. The three identities extend
by complex linearity. $`\square`$
