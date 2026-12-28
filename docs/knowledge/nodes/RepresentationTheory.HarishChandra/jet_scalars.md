---
id: harish_chandra.jet_scalars
title: Scalar multipliers at evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_multipliers
- harish_chandra.symbol_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetScalars
  declarations:
  - Langlands.HarishChandra.Jet.derivatives
  - Langlands.HarishChandra.Jet.multipliers
  - Langlands.HarishChandra.Jet.scalar
  - Langlands.HarishChandra.Jet.commute
  - Langlands.HarishChandra.Jet.linear_symbol
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Scalar multipliers at evaluation

Let $`D`$ be a representation of $`\mathfrak g`$ on $`V`$ and
$`q:V\to E`$ a linear map. For a family of compact directions $`j(Z)`$,
let $`R`$ be the subspace of all $`A\in\mathrm{End}(V)`$ such
that $`qA`$ and all $`q\mathrm{ad}(D_{j(Z_m)})\cdots \mathrm{ad}(D_{j(Z_1)})A`$ are scalar multiples of $`q`$.

**Lemma.** Suppose every $`X\in\mathfrak g`$ can be written
$`Y+j(Z)`$ with $`qD_Y=B_Y q`$ for some $`B_Y`$. Then $`R`$ is stable
under commutation with $`D_X`$. If $`qM_X`$ is scalar times $`q`$ and
$`[D_{j(Z)},M_X]=M_{[j(Z),X]}`$ for all $`X,Z`$, then all $`M_X`$ belong to $`R`$.

**Proof.** For $`A\in R`$ the commutator with a compact derivative
is in $`R`$ by definition. At order zero, $`q[D_Y,A]=0`$ by the
scalar property. This proves the required assertion for $`X`$ at
order zero. Now use

$$
 [D_{j(Z)},[D_X,A]]
 =[D_{[j(Z),X]},A]+[D_X,[D_{j(Z)},A]]
$$

and induction on the remaining compact derivatives. The statement
for $`M`$ follows directly by induction on their number. $`\square`$
