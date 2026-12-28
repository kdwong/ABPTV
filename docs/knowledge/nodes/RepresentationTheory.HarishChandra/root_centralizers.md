---
id: harish_chandra.root_centralizers
title: Inclusion of centralizers from vanishing of roots
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_weight_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootCentralizers
  declarations:
  - Langlands.HarishChandra.Jacquet.root_centralizer_mono
---

# Inclusion of centralizers from vanishing of roots

**Lemma.** Let $\mathfrak t$ be a Cartan subalgebra of a
complex semisimple Lie algebra $\mathfrak s$, and $X,Y\in\mathfrak t$.
If every root vanishing on $X$ also vanishes on $Y$, then
$\mathfrak z_{\mathfrak s}(X)\subseteq\mathfrak z_{\mathfrak s}(Y)$.

**Proof.** The image of $\operatorname{ad}Y$ lies in the sum
of the nonzero eigenspaces of $\operatorname{ad}X$, by the
root space decomposition and the vanishing hypothesis. Since
the two adjoint actions commute, the image under $\operatorname{ad}Y$
of a vector in the kernel of $\operatorname{ad}X$ also belongs
to that kernel. The sum of the nonzero eigenspaces is disjoint
from the kernel. $\square$
