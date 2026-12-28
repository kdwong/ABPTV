---
id: harish_chandra.radical_trace_sum
title: Half traces for a parabolic and a minimal parabolic
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_roots
- harish_chandra.trace_direct_sum
- harish_chandra.nilradical_half_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalTraceSum
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.radical_range
  - Langlands.HarishChandra.Parabolic.Opposite.minimal_half_trace
---

# Half traces for a parabolic and a minimal parabolic

**Lemma.** Let $`\mathfrak p=\mathfrak l\oplus\mathfrak n`$
belong to an opposite pair for a central grading element of
$`\mathfrak l`$. The image of $`\mathfrak n`$ is the span of the
positive homogeneous nilradical directions.

**Proof.** Each positive homogeneous direction belongs to the
image of the kernel of the Levi projection. The grading condition
on the opposite pair says that the corresponding vectors span
that kernel. $`\square`$

**Proposition.** Let $`\mathfrak u`$ be spanned by the positive
homogeneous nilradical directions together with the image of
a set $`N\subset\mathfrak l`$. Suppose that $`Z\in\mathfrak l`$
also belongs to a second Levi whose parabolic has nilradical
$`\mathfrak u`$. Suppose that the adjoint action of $`Z`$ on
$`\langle N\rangle`$ has half trace $`c`$. Then

$$
 \rho_{\mathfrak u}(Z)=\rho_{\mathfrak n}(Z)+c,
$$

where $`\rho_{\mathfrak v}`$ denotes half the trace of the
adjoint action on $`\mathfrak v`$.

**Proof.** By the lemma, $`\mathfrak u`$ is the sum of the
images of $`\mathfrak n`$ and $`\langle N\rangle`$. The Levi
projection annihilates the first summand and restricts to the
identity on the second. The sum is therefore direct. Both summands
are invariant under $`\mathrm{ad}Z`$. The asserted identity
follows by additivity of the trace. $`\square`$
