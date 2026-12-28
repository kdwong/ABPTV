---
id: harish_chandra.symbol_lift
title: First order lifts of compact multipliers
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.polynomial_operators
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.SymbolLift
  declarations:
  - Langlands.HarishChandra.IsSymbolLift
  - Langlands.HarishChandra.IsSymbolLift.constant
  - Langlands.HarishChandra.IsSymbolLift.add
  - Langlands.HarishChandra.IsSymbolLift.smul
  - Langlands.HarishChandra.IsSymbolLift.mul
  - Langlands.HarishChandra.IsSymbolLift.unique
  - Langlands.HarishChandra.IsSymbolLift.difference
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# First order lifts of compact multipliers

Let $`\rho`$ be the compact action on $`V`$, $`q:V\to E`$ a linear
map, and $`\pi_z`$ a family of actions on $`V`$.

**Definition.** A lift of a scalar function $`f`$ on $`K`$ consists
of an endomorphism $`A`$ of $`V`$ and $`B\in\mathcal D(V)`$ such that
$`q\rho(k)A=f(k)q\rho(k)`$ and $`A+tB(t)`$ belongs to
$`\mathcal D_\infty(\pi)`$.

**Lemma.** Constants admit lifts. Lifts are closed under sums,
scalar multiples and products. If compact translates of $`q`$
separate vectors, two lifts of the same function have the same
constant term and the difference of their corrections belongs
to $`\mathcal D_\infty(\pi)`$.

**Proof.** For a product use

$$
 (A+tB)(C+tD)=AC+t(AD+B(C+tD)).
$$

The other operations act termwise. For a common symbol,
$`q\rho(k)(A-C)=0`$ for all $`k`$, so $`A=C`$ by separation.
For $`t\ne0`$ subtract the two lifts and divide by $`t`$. The
difference of the two corrections belongs to $`\mathcal D(V)`$,
which proves the last assertion. $`\square`$
