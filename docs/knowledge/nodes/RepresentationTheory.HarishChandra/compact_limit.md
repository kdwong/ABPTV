---
id: harish_chandra.compact_limit
title: Irreducibility of the action at infinity
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_generation
- harish_chandra.regular_action
- harish_chandra.simple_at_infinity
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactLimit
  declarations:
  - Langlands.HarishChandra.Parabolic.irreducible_at_infinity
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Irreducibility of the action at infinity

Let $`V`$ be a nonzero space of regular compact sections with
evaluation $`q`$ having separating translates. Suppose the inducing
module $`(E,\tau,d)`$ for the Levi pair $`(\mathfrak l,H)`$ is simple.
Assume each member of the family on $`V`$ includes the compact
operators. Assume the operators at infinity evaluated at zero
include every multiplier by a regular left $`H`$-invariant function.
Assume also that for each $`Y\in\mathfrak l`$ there is such a limiting
operator $`T_Y`$ with $`q T_Y=(d(Y)+c_Y)q`$ for some scalar $`c_Y`$.

**Proposition.** The limiting action is irreducible.

**Proof.** Any invariant space $`W`$ is compact stable. Hence $`q(W)`$
is stable under $`H`$, and the operators $`T_Y`$ give stability under
$`\mathfrak l`$. If $`q(W)=0`$, separation gives $`W=0`$. Otherwise
simplicity on the Levi gives $`q(W)=E`$. Reductivity of $`H`$ and
the multiplier hypothesis give $`W=V`$ by the lemma on generation
from one fiber. $`\square`$
