---
id: harish_chandra.invariant_majorant
title: A regular invariant majorant off the compact stabilizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_real_form
- harish_chandra.compact_majorant
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.InvariantMajorant
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.invariant_majorant
---

# A regular invariant majorant off the compact stabilizer

**Lemma.** Suppose $`F`$ is continuous and real on the compact
form $`U`$ of $`K`$ and strictly positive on $`T\subseteq U`$.
Let $`z\in K`$. At every point $`u\in U\setminus T`$ suppose
there is a regular function $`p`$ invariant under left multiplication
by $`z`$, vanishing at $`1`$, real and nonnegative on $`U`$ and
strictly positive at $`u`$. Then there is a function $`P`$ with
these invariance, vanishing and nonnegativity properties such
that $`F+P>0`$ throughout $`U`$.

**Proof.** Apply the compact majorant lemma on $`\lbrace F\le0\rbrace`$ to
$`-F`$ and the restrictions of the given regular functions.
Take the corresponding sum of their natural multiples.
Nonnegativity also gives strict positivity of $`F+P`$ where
$`F>0`$. $`\square`$
