---
id: harish_chandra.relative_levi
title: The Levi pair of an unoriented wall
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLevi
  declarations:
  - Langlands.HarishChandra.Parabolic.RelativeLevi
---

# The Levi pair of an unoriented wall

**Definition.** Let $`e_0:(\mathfrak m,C)\hookrightarrow (\mathfrak g,K)`$ be a closed embedding of pairs, let $`V`$ be a
real vector space, let $`J:V\to\mathfrak m`$ be real linear, and let
$`f\in V^*`$. A Levi pair of this wall consists of a pair
$`(\mathfrak l,H)`$ with both $`\mathfrak l`$ and $`\mathrm{Lie}H`$
reductive, and closed embeddings $`n:(\mathfrak m,C)\hookrightarrow (\mathfrak l,H)`$ and $`j:(\mathfrak l,H)\hookrightarrow(\mathfrak g,K)`$
whose composite agrees with $`e_0`$ on groups and Lie algebras.
They satisfy

$$
j(\mathfrak l)=\mathfrak z_{\mathfrak g}(e_0 J(\ker f)),
\qquad
j(\mathrm{Lie}H)=j(\mathfrak l)\cap\mathfrak k.
$$

We require that $`H`$ fix $`nJ(\ker f)`$ pointwise.
This condition includes any disconnected components of $`H`$.
