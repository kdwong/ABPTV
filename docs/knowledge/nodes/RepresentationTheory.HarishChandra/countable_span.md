---
id: harish_chandra.countable_span
title: A countable spanning set of a Harish-Chandra module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lie_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableSpan
  declarations:
  - Langlands.HarishChandra.countable_span
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A countable spanning set of a Harish-Chandra module

**Lemma.** Every finitely generated module over the enveloping
algebra of a finite dimensional complex Lie algebra has a countable
complex spanning set.

**Proof.** Choose finitely many module generators and a finite
basis of the Lie algebra. Apply all words in this basis to the
generators. This is a countable set whose span is Lie stable and
contains all the generators. $`\square`$
