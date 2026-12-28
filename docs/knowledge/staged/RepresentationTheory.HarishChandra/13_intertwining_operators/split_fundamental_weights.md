---
id: unitary_shimura.split_fundamental_weights
title: Fundamental weights and their Killing duals
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_metric
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SplitFundamentalWeights
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.split_fundamental_weights
---

# Fundamental weights and their Killing duals

**Proposition.** Write $`L(x)=-H(x)`$ for the negative of the
real split embedding of a Cartan chamber. There are dominant
weights $`\omega_i`$ and real directions $`d_i`$, indexed by the
simple restricted roots, satisfying

$$
\langle\omega_i,\alpha_j^\vee\rangle=\delta_{ij},\qquad
B(L(d_i),L(x))=x(\omega_i)
$$

for every $`i,j`$ and every real direction $`x`$, where $`B`$ denotes
the Killing form of the ambient Lie algebra.

**Proof.** Take the basis dual to the simple coroot basis under the
perfect root pairing. Its elements are dominant since the entries
of the identity matrix are nonnegative. Apply the metric duality
of the chamber to each of these weights. The two signs in the
Killing pairing cancel. $`\square`$
