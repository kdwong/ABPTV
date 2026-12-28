---
id: harish_chandra.graph_seminorm
title: The graph seminorm of the opposite directions
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.resolvent_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.GraphSeminorm
  declarations:
  - Langlands.HarishChandra.Jacquet.graphSeminorm
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The graph seminorm of the opposite directions

**Definition.** For a seminorm $`p`$ on a complex vector space $`V`$ and a finite family of endomorphisms $`B_i`$, let the graph seminorm be $`P(v)=p(v)+\sum_i p(B_iv)`$.
