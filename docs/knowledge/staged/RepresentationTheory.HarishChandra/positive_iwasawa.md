---
id: harish_chandra.positive_iwasawa
title: Iwasawa data from the positive eigenspaces of an integral grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_centre
- harish_chandra.integral_split_pairs
- harish_chandra.split_semisimplicity
- harish_chandra.cartan_wall_rank
- harish_chandra.positive_brackets
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveIwasawa
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.positive_iwasawa
---

# Iwasawa data from the positive eigenspaces of an integral grading

**Theorem.** Let $`D\colon V\to\mathfrak g`$ be real linear with commuting image and simultaneous real adjoint weights, and set $`\mathfrak a_{\mathbb C}=\mathrm{span}_{\mathbb C}D(V)`$. Assume $`\theta`$ is a Lie algebra involution fixing precisely $`\mathfrak k`$ and negating $`D(V)`$. Let $`H\in\mathfrak a_{\mathbb C}`$ have integral positive eigenvalues. Suppose that the image of a Lie homomorphism $`i`$ is the positive part $`\mathfrak n_H`$, that $`\mathfrak g=\mathfrak a_{\mathbb C}+\mathfrak n_H+\mathfrak k`$, and that $`K`$ fixes the $`\theta`$-negative part of the centre pointwise. Then $`i,\mathfrak a_{\mathbb C},H`$ and a suitable finite set of positive weight vectors satisfy the infinitesimal Iwasawa conditions. Moreover $`\mathfrak a_{\mathbb C}`$ normalizes $`\mathfrak n_H`$.

**Proof.** The central and paired vector conditions are the two preceding lemmas. The split space is abelian and acts semisimply by the weight decomposition. Its elements are Killing orthogonal to the compact algebra by the involution and to the radical because they commute with $`H`$. For such an element $`A`$, the Jacobi identity shows that $`\mathrm{ad}A`$ preserves every eigenspace of $`\mathrm{ad}H`$. This proves the last assertion. $`\square`$
