---
id: harish_chandra.subpair
title: Restriction to a closed compact group and a stable Lie subalgebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.group_embedding_properties
- harish_chandra.compact_differentiation
- harish_chandra.regular_action
- harish_chandra.compact_compatibility
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subpair
  declarations:
  - Langlands.HarishChandra.GroupEmbedding.subpair
---

# Restriction to a closed compact group and a stable Lie subalgebra

**Theorem.** Let $`(\mathfrak g,K)`$ be a Harish-Chandra pair,
let $`j:H\hookrightarrow K`$ be a closed embedding of a reductive
group, and let $`\mathfrak l\subset\mathfrak g`$ be an
$`H`$-stable Lie subalgebra. Assume that $`dj`$ identifies the
Lie algebra of $`H`$ with the intersection of $`\mathfrak l`$
and $`\mathfrak k`$. Then $`(\mathfrak l,H)`$ is a Harish-Chandra
pair, and the two inclusions give a closed embedding of pairs
having this same full compact Lie intersection.

**Proof.** Restrict the adjoint action along $`j`$ and to
$`\mathfrak l`$. The resulting action is rational. Embed the
Lie algebra of $`H`$ using $`dj`$. A conjugate of an embedded
tangent vector belongs to the intersection by stability.
Lift it along $`dj`$. Each regular function of $`H`$ lifts from $`K`$,
so the conjugation law for its derivative follows from the
corresponding identity for $`K`$. For the differential of the
adjoint action, extend a linear form from $`\mathfrak l`$ to
$`\mathfrak g`$ and pull its matrix coefficient back by $`j`$.
This gives the adjoint bracket in $`\mathfrak l`$. $`\square`$
