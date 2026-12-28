---
id: unitary_shimura.weyl_inclusion
title: The order on chambers and length-additive Weyl products
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_chambers
- unitary_shimura.weyl_products
- unitary_shimura.nested_inversions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylInclusion
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_inclusion
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_length_iff
---

# The order on chambers and length-additive Weyl products

**Proposition.** For a fixed standard Levi and a dominant
parameter with precisely this simple zero set, the order on
relative chambers by inclusion of separating walls corresponds
to inclusion of the inversion sets of the admissible Weyl elements.
Suppose $`u_0=1`$, $`u_{i+1}=v_i u_i`$ and $`u_i`$ represents the
chamber $`Q_i`$. Then

$$
  \ell(u_n)=\sum_{i<n}\ell(v_i)
  \quad\Longleftrightarrow\quad
  Q_i\le Q_{i+1}\quad(0\le i<n).
$$

**Proof.** Every admissible element preserves positivity of the
positive Levi roots. Every other positive root defines one of the
relative walls, whose membership is precisely the inversion
condition. When different roots give the same wall they have
the same condition. This proves the order assertion. Apply the
two implications between nesting and length additivity.
$`\square`$
