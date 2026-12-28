---
id: harish_chandra.convolution_points
title: Convolution and multiplication of complex points
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
- reductive_groups.rational_subgroup_closure
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.ConvolutionPoints
  declarations:
  - Langlands.HarishChandra.convolutionPoints
  - Langlands.HarishChandra.pullPoints
---

# Convolution and multiplication of complex points

**Definition.** For a commutative complex Hopf algebra $`A`$, the
complex points are the complex algebra maps $`A\to\mathbb C`$ with
multiplication $`(p*q)(f)=(p\otimes q)(\Delta f)`$. For the coordinate
algebra of a complex affine group $`G`$, the identification of $`G`$
with these points is evaluation. A homomorphism of commutative
Hopf algebras induces a homomorphism on points by precomposition.

**Verification.** The multiplication law for evaluation is the
given comultiplication identity on regular functions. Preservation
of the counit and comultiplication gives preservation of the identity
and multiplication under precomposition. $`\square`$
