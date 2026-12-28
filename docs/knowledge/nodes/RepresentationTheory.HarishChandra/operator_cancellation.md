---
id: harish_chandra.operator_cancellation
title: Cancellation through a nonzero specialized composite
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.operator_value
- harish_chandra.regular_at_point
- harish_chandra.regular_minors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OperatorCancellation
  declarations:
  - Langlands.HarishChandra.HasOperatorValue.cancel_composite
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Cancellation through a nonzero specialized composite

Suppose $`F_z:V\to W`$, $`G_z:V\to Z`$ have regular operator
values $`F,G`$ at $`x`$, with $`G\ne0`$. Suppose $`B_z:W\to Z`$
satisfies $`B_zF_z=G_z`$. Let $`E_z:W\to Z`$ have value $`E`$
at $`x`$ with $`EF=G`$. Assume that at each generic parameter
the two maps $`B_z,E_z`$ are simultaneous morphisms between
simple modules, with the usual rationality and finite
multiplicity hypotheses on the compact spaces. Then $`B_z`$
has regular value $`E`$.

**Proof.** Choose $`v,f`$ with $`f(Gv)\ne0`$. The vanishing of
two by two minors gives

$$
 f(E_z F_zv)\thinspace b(B_z w)=f(G_z v)\thinspace b(E_z w)
$$

for all $`w,b`$. The first factor on the left has regular
value $`f(Gv)\ne0`$. Cancel this factor in the regular value
equations. No inverse for $`F`$ is required. $`\square`$
