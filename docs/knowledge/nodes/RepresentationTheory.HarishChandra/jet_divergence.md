---
id: harish_chandra.jet_divergence
title: Contraction and divergence in a basis
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_diagonal
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetDivergence
  declarations:
  - Langlands.HarishChandra.Jet.contract_coordinates
  - Langlands.HarishChandra.Jet.contract_transpose
  - Langlands.HarishChandra.Jet.contract_trace
  - Langlands.HarishChandra.Jet.contract_ad
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Contraction and divergence in a basis

Let $e_i$ be a basis with coordinate forms $f_i$, let
$b:\mathfrak u^*\to U$ be linear and let $y$ be an endomorphism
of $\mathfrak u$.

**Lemma.** For any $S:\mathfrak u\to\operatorname{End}(U)$ linear,
$$
 \sum_i S_{e_i} b(f_i\circ y)=\sum_i S_{y e_i} b(f_i),
 \qquad \sum_i f_i(y e_i)=\operatorname{tr} y.
$$
If $\operatorname{tr}(\operatorname{ad}X)=0$ for every $X$, then
$\sum_i b(f_i\circ\operatorname{ad}e_i)=0$.

**Proof.** Expand $f_i\circ y$ in the dual basis and exchange the
two sums. The trace formula is the diagonal sum in the given basis.
The last identity follows from the trace formula since
$\sum_i f_i([e_i,X])=-\operatorname{tr}(\operatorname{ad}X)$.
$\square$
