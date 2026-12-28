---
id: harish_chandra.central_decomposition
title: Decomposition of an arbitrary irreducible admissible module
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_restriction
- harish_chandra.jacquet_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralDecomposition
  declarations:
  - Langlands.HarishChandra.IsCentralSplitting.decomposition
---

# Decomposition of an arbitrary irreducible admissible module

**Proposition.** Given a central splitting $`r,j`$ and an irreducible admissible module $`(\tau,d_1)`$ for the larger pair, the restriction $`(\tau,d_1j)`$ is an irreducible admissible module for the smaller pair. There exists a compatible character $`\chi`$ of the larger algebra, vanishing on $`j\mathfrak g`$, such that

$$
 d_1(X)=d_1(jrX)+\chi(X)1 .
$$

**Proof.** Choose $`v\ne0`$ and a linear functional $`f`$ with $`f(v)=1`$. Set $`\chi(X)=f(d_1(\epsilon X)v)`$, with $`\epsilon=1-jr`$. This is a compatible character by the lemma on the central projection. By Schur's lemma each $`d_1(\epsilon X)`$ acts by a scalar, since $`\epsilon X`$ is central and fixed by the compact group. Evaluation on $`v`$ shows that the scalar is $`\chi(X)`$. The formula follows by linearity. Irreducibility follows by the restriction lemma and admissibility by equality of the compact representations. $`\square`$
