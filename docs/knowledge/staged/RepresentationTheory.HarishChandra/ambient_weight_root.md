---
id: harish_chandra.ambient_weight_root
title: Nonzero simultaneous Cartan weights in the ambient algebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ambient_cartan_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientWeightRoot
  declarations:
  - Langlands.HarishChandra.Jacquet.ambient_weight_root
---

# Nonzero simultaneous Cartan weights in the ambient algebra

**Lemma.** Let $`j\colon\mathfrak s\hookrightarrow\mathfrak g`$ embed a complex semisimple Lie algebra such that $`\mathfrak g`$ is the sum of $`j(\mathfrak s)`$ and its centralizer. Let $`\mathfrak t`$ be a Cartan subalgebra of $`\mathfrak s`$. For every nonzero simultaneous weight vector $`X`$ of $`j(\mathfrak t)`$ in $`\mathfrak g`$ with weight $`\beta\ne0`$, there exists a root $`\alpha`$ of $`(\mathfrak s,\mathfrak t)`$ with $`\alpha(H)=\beta(H)`$ for all $`H\in\mathfrak t`$.

**Proof.** Write $`X=jY+Z`$ with $`Z`$ centralizing $`j(\mathfrak s)`$, and choose $`H`$ with $`\beta(H)\ne0`$. Then $`\beta(H)X=j[H,Y]`$, so $`X`$ belongs to the image of $`j`$. Its inverse image is a nonzero weight vector of weight $`\beta`$ for the adjoint action of $`\mathfrak t`$ on $`\mathfrak s`$. Thus $`\beta`$ is a root. $`\square`$
