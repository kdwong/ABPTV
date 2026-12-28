---
id: harish_chandra.cartan_centre
title: The centre in the infinitesimal Iwasawa decomposition
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.iwasawa_grading
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanCentre
  declarations:
  - Langlands.HarishChandra.Osborne.cartan_centre
---

# The centre in the infinitesimal Iwasawa decomposition

**Lemma.** Let $`\theta`$ be a Lie algebra involution of $`\mathfrak g`$ with fixed algebra $`\mathfrak k`$. Suppose that the compact algebraic group acts trivially on the $`\theta`$-negative part of the centre. Then the centre is contained in $`\mathfrak k+\mathfrak g^K`$.

**Proof.** If $`Z`$ is central, so is $`\theta Z`$, since $`\theta`$ is a Lie algebra automorphism. Now $`Z+\theta Z`$ is compact, and $`Z-\theta Z`$ is central and $`\theta`$-negative, hence fixed by the group. Add and divide by two. $`\square`$
