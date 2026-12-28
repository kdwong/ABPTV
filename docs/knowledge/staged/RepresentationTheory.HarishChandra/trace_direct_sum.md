---
id: harish_chandra.trace_direct_sum
title: Trace additivity for a direct sum of embedded invariant spaces
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.TraceDirectSum
  declarations:
  - Langlands.HarishChandra.Parabolic.trace_direct_sum
---

# Trace additivity for a direct sum of embedded invariant spaces

**Lemma.** Suppose $`j:V\to L`$, $`k:W\to L`$, $`m:U\to L`$ are
injective linear maps from finite-dimensional spaces, with
$`mU=jV\oplus kW`$. Suppose the three embeddings intertwine
endomorphisms $`A,B,C`$ with the same endomorphism of $`L`$.
Then $`\mathrm{tr}\thinspace C=\mathrm{tr}\thinspace A+\mathrm{tr}B`$.

**Proof.** The maps determine an isomorphism
$`e:V\oplus W\to U`$ with $`me(v,w)=jv+kw`$.
The intertwining identities give $`Ce=e(A\oplus B)`$ after
composition with $`m`$. Cancel $`m`$ and use invariance of
trace under conjugation and the direct sum formula. $`\square`$
