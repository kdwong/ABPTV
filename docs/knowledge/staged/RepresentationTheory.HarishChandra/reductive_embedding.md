---
id: harish_chandra.reductive_embedding
title: A Killing form criterion for a reductive subalgebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.solvable_trace
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ReductiveEmbedding
  declarations:
  - Langlands.HarishChandra.reductive_embedding
---

# A Killing form criterion for a reductive subalgebra

**Proposition.** Let $`j:\mathfrak h\hookrightarrow\mathfrak g`$
be an embedding of complex Lie algebras with $`\mathfrak g`$
finite-dimensional reductive. Assume that if a vector of
$`j(\mathfrak h)`$ is Killing orthogonal to $`j(\mathfrak h)`$, it is
Killing orthogonal to $`\mathfrak g`$. Then $`\mathfrak h`$ is reductive.

**Proof.** For $`Z`$ in the solvable radical of $`\mathfrak h`$,
the trace identity applied to $`\mathrm{ad}_{\mathfrak g} \circ j`$ gives $`\kappa_{\mathfrak g}(j[X,Z],jY)=0`$ for
all $`X,Y\in\mathfrak h`$. By hypothesis $`j[X,Z]`$ is orthogonal
to $`\mathfrak g`$. It belongs to the derived algebra and must
therefore vanish. Injectivity of $`j`$ gives $`[X,Z]=0`$. The
radical equals the centre. $`\square`$
