---
id: harish_chandra.cartan_refinement
title: A complex Cartan refinement of a minimal nilradical
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.triangular_refinement
- unitary_shimura.infinitesimal_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanRefinement
  declarations:
  - Langlands.HarishChandra.Jacquet.IsCartanRefinement
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A complex Cartan refinement of a minimal nilradical

**Definition.** Let $`j:\mathfrak s\to\mathfrak g`$ be a homomorphism, $`\mathfrak t`$ a Cartan subalgebra of the complex semisimple algebra $`\mathfrak s`$ and $`B:I\to\mathfrak t`$ a family of elements. A Cartan refinement for $`i:\mathfrak u\to\mathfrak g`$ is given by $`\Delta\in\mathfrak t`$ for which all roots have nonzero real part on $`\Delta`$. Write $`\mathfrak n^+`$ for the sum of the positive root spaces. We require $`i\mathfrak u\subseteq j\mathfrak n^+`$, stability of $`i\mathfrak u`$ under $`j\mathfrak t+j\mathfrak n^+`$, and $`[jB(y),j\mathfrak n^+]\subseteq i\mathfrak u`$ for every $`y\in I`$.
