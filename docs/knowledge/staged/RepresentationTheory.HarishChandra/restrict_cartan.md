---
id: harish_chandra.restrict_cartan
title: The involution on a Levi and its Cartan decomposition
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RestrictCartan
  declarations:
  - Langlands.HarishChandra.Parabolic.restrict_cartan
  - Langlands.HarishChandra.Parabolic.cartan_components
---

# The involution on a Levi and its Cartan decomposition

**Lemma.** Suppose $`e:(\mathfrak l,H)\hookrightarrow (\mathfrak g,K)`$ identifies $`\mathfrak l`$ with the centralizer
of $`A`$ and identifies $`\mathrm{Lie}H`$ with the compact
intersection. Let $`\theta`$ be an involution of $`\mathfrak g`$
whose fixed algebra is $`\mathfrak k`$ and such that $`\theta A=-A`$.
It restricts to an involution $`\phi`$ on $`\mathfrak l`$ whose
fixed algebra is $`\mathrm{Lie}H`$. Every such involution
on a pair gives a decomposition into the compact algebra and
the negative eigenspace, with the bracket of two elements of
the latter in the compact algebra.

**Proof.** The centralizers of $`A`$ and $`-A`$ coincide. Pull
$`\theta`$ back to this subalgebra by injectivity of $`e`$.
The fixed algebra assertion follows from the compact intersection.
The projections $`(1+\phi)/2`$ and $`(1-\phi)/2`$ give the stated
decomposition, and $`\phi`$ fixes the bracket of two negative
eigenvectors. $`\square`$
