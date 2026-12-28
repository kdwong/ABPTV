---
id: harish_chandra.real_cartan_eigenvalue
title: Reality of split eigenvalues in the ambient algebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.root_centralizers
- harish_chandra.cartan_weight_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealCartanEigenvalue
  declarations:
  - Langlands.HarishChandra.Jacquet.real_cartan_eigenvalue
---

# Reality of split eigenvalues in the ambient algebra

**Lemma.** Let $`j:\mathfrak s\to\mathfrak g`$ be a homomorphism
from a complex semisimple Lie algebra such that
$`\mathfrak g=j\mathfrak s+\mathfrak z_{\mathfrak g}(j\mathfrak s)`$.
Let $`H`$ belong to a Cartan subalgebra of $`\mathfrak s`$ on which
every absolute root has real value at $`H`$. Then every eigenvalue of
$`\mathrm{ad}jH`$ on $`\mathfrak g`$ is real.

**Proof.** The root space decomposition places the image of
$`\mathfrak s`$ in the sum of the real eigenspaces. This sum also
contains the centralizer of $`j\mathfrak s`$, where the eigenvalue is
zero. Independence of the eigenspaces gives the assertion. $`\square`$
