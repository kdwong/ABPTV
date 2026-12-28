---
id: harish_chandra.positive_part
title: The positive summand of an inner grading
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart
  declarations:
  - Langlands.HarishChandra.Parabolic.positivePart
---

# The positive summand of an inner grading

**Definition.** Let $`\mathfrak g`$ be a complex Lie algebra. For
each $`A\in\mathfrak g`$ define

$$
\mathfrak n(A)=
\mathrm{span}_{\mathbb C}\lbrace X\in\mathfrak g:
[A,X]=rX\text{ for some }r\in\mathbb R_{>0}\rbrace.
$$

The definition makes sense without any diagonalizability hypothesis.
