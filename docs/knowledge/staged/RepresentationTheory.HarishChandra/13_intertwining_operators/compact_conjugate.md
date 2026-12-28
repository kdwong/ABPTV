---
id: unitary_shimura.compact_conjugate
title: Complex conjugation on the compact real form
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactConjugate
  declarations:
  - Langlands.RealCoveringGroups.IsCompactRealForm.conjugate
---

# Complex conjugation on the compact real form

**Lemma.** Let $`r:C\to K`$ be a compact real form whose smooth representative functions are restrictions of regular functions on $`K`$. For every regular $`f`$ on $`K`$, there is a regular $`g`$ satisfying $`g(r(c))=\overline{f(r(c))}`$ for every $`c\in C`$.

**Proof.** Write $`\Delta f=\sum_i u_i\otimes v_i`$ for the coproduct. Each right translate of the indicated conjugate is a linear combination of the functions $`c\mapsto\overline{u_i(r(c))}`$. They span a finite-dimensional space. The conjugate function is smooth because complex conjugation is real linear and continuous. The representative function property now applies. $`\square`$
