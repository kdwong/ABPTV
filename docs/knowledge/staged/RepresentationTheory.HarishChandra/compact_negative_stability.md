---
id: harish_chandra.compact_negative_stability
title: Stability of the negative eigenspace
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_wall_rank
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactNegativeStability
  declarations:
  - Langlands.HarishChandra.Parabolic.compact_negative_stability
---

# Stability of the negative eigenspace

**Proposition.** Let $`(\mathfrak g,K)`$ be a complex
Harish-Chandra pair with reductive Lie algebra. Let $`\theta`$ be a
complex linear involutive Lie automorphism with fixed subalgebra
$`\mathfrak k`$. Write $`\mathfrak p`$ for its negative eigenspace and
assume $`\mathfrak p\subseteq[\mathfrak g,\mathfrak g]`$. Then
$`\mathfrak g=\mathfrak k+\mathfrak p`$,
$`[\mathfrak p,\mathfrak p]\subseteq\mathfrak k`$ and
$`\mathrm{Ad}(K)\mathfrak p\subseteq\mathfrak p`$.

**Proof.** The two projections are $`(1\pm\theta)/2`$. The bracket
of two negative eigenvectors is fixed by $`\theta`$. Let $`B`$ denote
the Killing form. The two eigenspaces are orthogonal since $`\theta`$
preserves $`B`$. For $`v\in\mathfrak p`$ and $`k\in K`$ put
$`w=\mathrm{Ad}(k)v`$. Then $`w`$ belongs to the derived algebra
and is orthogonal to $`\mathfrak k`$, by equivariance of the embedding
and invariance of $`B`$. In the decomposition $`w=u+y`$ with
$`u\in\mathfrak k`$ and $`y\in\mathfrak p`$, the vector $`u`$ is in
the derived algebra and orthogonal to both summands. The restriction
of $`B`$ to the derived algebra is nondegenerate. Thus $`u=0`$. $`\square`$
