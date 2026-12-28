---
id: harish_chandra.standard_endpoints
title: Kernel, image and normalization on the prescribed end modules
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.prescribe_endpoints
- harish_chandra.transfer_line
- harish_chandra.radical_extremal
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardEndpoints
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.end_modules
---

# Kernel, image and normalization on the prescribed end modules

**Proposition.** Let $`D`$ be a standard system with initial
chamber $`s`$. Suppose that $`D_{st}`$ has greatest proper kernel
and least nonzero image and spans the space of homomorphisms
between the two end modules. Identify these modules with $`I,O`$
by equivariant isomorphisms $`\alpha,\beta`$. There is a nonzero
morphism $`I\to O`$. Every such morphism $`T`$ has greatest proper
kernel $`\mathrm{rad}I`$, least nonzero image
$`\mathrm{soc}O`$, and irreducible image, and spans
$`\mathrm{Hom}(I,O)`$. If $`s=t`$, require
$`T\alpha=\beta`$ for the following final assertion. There is
a standard system $`F`$ on the same family with
$`\beta F_{st}\alpha^{-1}=T`$.

**Proof.** Conjugate $`D_{st}`$ by the two isomorphisms.
Nonvanishing follows from surjectivity of $`\alpha`$ and
injectivity of $`\beta`$. Transfer of the line of homomorphisms
preserves the two extremal properties. A greatest proper
submodule is the radical, and a least nonzero submodule is the
socle and is irreducible. Prescribe $`T`$ as the long value by
the normalization theorem for the two end realizations. $`\square`$
