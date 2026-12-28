---
id: unitary_shimura.radical_killing
title: Killing orthogonality from the sign of the restricted weights
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan
- unitary_shimura.restricted_interior
- unitary_shimura.restricted_perturbation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalKilling
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.radical_killing
---

# Killing orthogonality from the sign of the restricted weights

**Lemma.** Let $`A`$ denote the split embedding and let $`D`$ consist of
vectors of strictly positive restricted weights. If $`W`$ centralizes the
image of $`A`$, then $`\kappa(W,V)=0`$ for all $`V\in\langle D\rangle_{\mathbb C}`$.

**Proof.** Fix $`y`$ in the open chamber. For $`V\in D`$ write
$`[A(y),V]=cV`$ with $`c>0`$. Invariance gives
$`c\kappa(W,V)=\kappa([W,A(y)],V)=0`$. Extend by linearity. $`\square`$
