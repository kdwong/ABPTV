---
id: harish_chandra.proper_maps
title: The kernel from vanishing on all proper submodules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.simple_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ProperMaps
  declarations:
  - Langlands.HarishChandra.kernel_of_proper_vanishing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The kernel from vanishing on all proper submodules

Let $`T:V\to W`$ be a nonzero morphism and suppose that for
every proper submodule $`C\subset V`$ all morphisms $`C\to W`$
vanish. Then $`\ker T`$ is the greatest proper submodule of
$`V`$, the image of $`T`$ is irreducible, and there is no
nonzero morphism from a proper submodule to this image.

**Proof.** Restrict $`T`$ to each proper submodule. Its vanishing
there proves the kernel assertion, which implies simplicity of
the quotient. For the last assertion compose with inclusion in
$`W`$. $`\square`$
