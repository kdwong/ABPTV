---
id: harish_chandra.split_list
title: A finite list of simultaneous ordinary weights off a countable set
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_family
- harish_chandra.refined_ordinary
- harish_chandra.compact_slope
- harish_chandra.persistent_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SplitList
  declarations:
  - Langlands.HarishChandra.Jacquet.IsCartanRefinement.split_list
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A finite list of simultaneous ordinary weights off a countable set

**Theorem.** In the setting of a Cartan refinement assume that the family on a countably spanned fixed compact representation has a scalar action of the derived centre and is finitely generated over $`U(\mathfrak u)`$ at each point of an uncountable set $`D`$. Suppose a single affine Cartan weight $`\psi+z\zeta`$ occurs throughout $`D`$ on forms annihilating the positive algebra. There is a finite list of affine split weights that contains every simultaneous ordinary weight after deleting a countable subset of $`D`$. Each retained weight occurs on an uncountable subset of $`D`$, and its slope is the restriction of a complex Weyl translate of $`\zeta`$ vanishing on the compact part of the Cartan.

**Proof.** Apply the finite affine Cartan list and discard all its members which occur on a countable subset, together with their loci. Each remaining Cartan slope vanishes on the compact Cartan elements by the compact slope lemma. Every simultaneous ordinary split weight can be refined to a full Cartan weight and so is the restriction of a retained entry. Conversely each occurrence of the full Cartan weight gives an occurrence of its restriction because $`i\mathfrak u\subseteq j\mathfrak n^+`$. $`\square`$
