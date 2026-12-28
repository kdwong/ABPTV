---
id: unitary_shimura.parabolic_strings
title: Minimal strings for a common Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.parabolic_integrals
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicStrings
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.nested_of_minimal
  - Langlands.RealCoveringGroups.StandardIntegral.string
  - Langlands.RealCoveringGroups.StandardIntegral.minimal_string
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Minimal strings for a common Levi

**Definition.** Fix a Levi subgroup $`L`$ and an initial parabolic $`P_0`$ with Levi $`L`$.
For each parabolic $`Q`$ with Levi $`L`$, let $`C(Q)`$ be the set of root
hyperplanes in the split centre of $`L`$ separating $`P_0`$ from $`Q`$.
A string $`P_0,\ldots,P_r`$ of successively adjacent parabolics is minimal
if $`r=|C(P_r)|`$. For maps $`A_{Q,P}\colon V_P\to V_Q`$ put $`T_0=1`$ and
$`T_{i+1}=A_{P_{i+1},P_i}T_i`$.

**Lemma.** Let $`C_0,\ldots,C_r`$ be finite sets with $`C_0=\varnothing`$,
$`|C_{i+1}\setminus C_i|\leq 1`$ for $`i<r`$, and $`|C_r|=r`$.
Then $`|C_i|=i`$ for $`0\leq i\leq r`$ and $`C_i\subseteq C_{i+1}`$ for $`i<r`$.

**Proof.** We have $`|C_{i+1}|\leq |C_i|+1`$. Thus $`|C_i|\leq i`$ and
equality at the last step forces equality at every step. Since
$`|C_{i+1}|=|C_{i+1}\setminus C_i|+|C_{i+1}\cap C_i|`$, the intersection
has cardinality $`|C_i|`$. This proves the inclusion. $`\square`$

**Theorem.** Assume the integral formula in
[[node:unitary_shimura.parabolic_integrals|the composition theorem]]
in faithful realizations whenever $`C(P)\subseteq C(Q)`$. Assume the
measure of the identity step is the point mass at $`1`$, and the product
measure formula holds for $`(P_0,P,Q)`$ whenever $`C(P)\subseteq C(Q)`$.
For any minimal string one has

$$
 A_{P_r,P_0}=T_r=A_{P_r,P_{r-1}}\cdots A_{P_1,P_0}.
$$

**Proof.** Adjacent chambers differ in the sign of precisely one wall.
The lemma applies to $`C_i=C(P_i)`$, giving the inclusions required at each
step. The point mass formula gives $`A_{P_0,P_0}=1`$. If $`A_{P_i,P_0}=T_i`$,
the composition theorem yields $`A_{P_{i+1},P_0}=A_{P_{i+1},P_i}T_i=T_{i+1}`$.
The assertion follows by induction. $`\square`$

The common Levi is arbitrary. See Knapp and Stein,
[*Intertwining operators for semisimple groups, II*, §7, 7.6(iii) and 7.7](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=37).
