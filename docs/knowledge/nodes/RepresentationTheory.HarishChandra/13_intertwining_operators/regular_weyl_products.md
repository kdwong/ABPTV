---
id: unitary_shimura.regular_weyl_products
title: Regular Weyl products and the relative longest element
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.regular_string
- unitary_shimura.weyl_products
- unitary_shimura.opposite_chambers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RegularWeylProducts
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.regular_weyl_product
  - Langlands.RealCoveringGroups.StandardIntegral.regular_long_product
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular Weyl products and the relative longest element

**Theorem.** Let $`D`$ be a standard system for the relative chambers
of a positive parameter $`\xi`$. Suppose that $`w_0=1`$,
$`w_{i+1}=v_iw_i`$, $`\ell(w_n)=\sum_{i<n}\ell(v_i)`$ and that each
$`w_i`$ carries the simple Levi roots to simple roots. Let $`Q_i`$
be the corresponding chambers. Choose a nonzero regular
specialization on each step. Their product is nonzero and is a
unique nonzero scalar multiple of $`D(Q_n,Q_0)`$.

If $`w_n`$ inverts exactly the positive roots outside the Levi,
the initial and final chambers have respectively no separating
wall and all separating walls. The product then has the same
kernel and image as the normalized long operator.

**Proof.** Length additivity gives increasing inversion sets, hence
increasing sets of separating walls. Apply the theorem on regular
strings. In the last case the identity and opposite chamber
criteria identify the endpoints. $`\square`$
