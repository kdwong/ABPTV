---
id: harish_chandra.affine_split
title: Affine split exponents with vanishing compact slope
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_list
- harish_chandra.factor_sections
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineSplit
  declarations:
  - Langlands.HarishChandra.Jacquet.IsCartanRefinement.affine_split
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Affine split exponents with vanishing compact slope

**Theorem.** Let $`D`$ be uncountable and let $`V`$ be countably spanned. Suppose that for every $`z\in D`$ the action is finitely generated over the enveloping algebra of the given minimal nilradical, and the derived centre acts by scalars. Suppose a single affine Cartan weight $`\psi+z\zeta`$ occurs on forms annihilating $`j\mathfrak n^+ V`$ at every such parameter. Let a property of a parameter and a family of split weights hold at each $`z\in D`$ for some simultaneous ordinary eigenform. Then there are a fixed function $`c`$ on the split directions and a complex Weyl element $`w`$ such that $`w\zeta`$ vanishes on the compact part of the Cartan, and the property holds for $`c+z(w\zeta)|_{\mathfrak a}`$ on an uncountable subset.

**Proof.** Apply the finite list of ordinary split weights on the complement of the countable exceptional set. Choose a listed entry satisfying the property at each parameter. One entry occurs uncountably often, and the corresponding Cartan slope vanishes on every compact Cartan element. $`\square`$
