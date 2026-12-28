---
id: harish_chandra.complex_span_parts
title: Real and imaginary parts in a complex span
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_linear_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexSpanParts
  declarations:
  - Langlands.HarishChandra.complex_span_parts
---

# Real and imaginary parts in a complex span

**Lemma.** Let $`L:V\to W`$ be a real linear map into a complex
vector space. Every element of the complex span of $`L(V)`$
has the form $`L(x)+iL(y)`$ for $`x,y\in V`$.

**Proof.** On a generator write the complex coefficient as
$`a+ib`$ with $`a,b`$ real and use real linearity. In a finite sum
add the two families of arguments separately. $`\square`$
