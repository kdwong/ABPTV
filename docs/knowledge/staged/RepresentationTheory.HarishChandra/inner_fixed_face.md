---
id: harish_chandra.inner_fixed_face
title: An inner automorphism fixing a real dominant element fixes its entire face
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inner_fixed_cartan
- harish_chandra.inner_dominant_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerFixedFace
  declarations:
  - Langlands.HarishChandra.Jacquet.inner_fix_face
---

# An inner automorphism fixing a real dominant element fixes its entire face

## Statement

Let $`\mathfrak t`$ be a Cartan subalgebra of a finite dimensional complex semisimple Lie algebra $`\mathfrak s`$. Fix a base $`\Delta`$ of its roots. Let $`H,Y\in\mathfrak t`$ have real root values, with $`H`$ dominant. Suppose that every root vanishing at $`H`$ vanishes at $`Y`$. Every inner automorphism $`u`$ of $`\mathfrak s`$ that fixes $`H`$ fixes $`Y`$.

## Proof

**Proof.** By the preceding result, $`Z=uY`$ lies in $`\mathfrak t`$, has real root values, and satisfies the same vanishing relations. Choose $`c\in\mathbb R`$ such that for every $`\alpha\in\Delta`$ with $`\alpha(H)>0`$ one has

$$
  c\geq \max\lbrace-\alpha(Y)/\alpha(H),-\alpha(Z)/\alpha(H)\rbrace.
$$

Such a number exists since $`\Delta`$ is finite. Then $`cH+Y`$ and $`cH+Z`$ lie in the closed dominant chamber. Since $`u(cH+Y)=cH+Z`$, uniqueness of the dominant member of an inner orbit implies $`cH+Y=cH+Z`$. Thus $`uY=Y`$. $`\square`$
