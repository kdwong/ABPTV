---
id: harish_chandra.preserves_divisibility
title: Cancellation modulo a principal ideal at a point
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.PreservesDivisibility
  declarations:
  - Langlands.HarishChandra.PreservesDivisibility
  - Langlands.HarishChandra.PreservesDivisibility.of_ne
  - Langlands.HarishChandra.PreservesDivisibility.mul
  - Langlands.HarishChandra.PreservesDivisibility.pow
  - Langlands.HarishChandra.PreservesDivisibility.congr
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Cancellation modulo a principal ideal at a point

**Definition.** In a complex algebra $`R`$ of functions, $`d\in R`$ preserves divisibility by $`p`$ at $`x`$ if $`df=pg`$ in $`R`$ implies $`af=pb`$ for some $`a,b\in R`$ with $`a(x)\ne0`$.

**Lemma.** This property holds if $`d(x)\ne0`$ and is closed under multiplication, powers, and equality of functions.

**Proof.** In the first case take $`a=d`$. If $`d_1d_2 f=pg`$ then $`a_1d_2 f=pb_1`$ with $`a_1(x)\ne0`$. Applying the second cancellation to $`d_2(a_1f)`$ gives $`a_2a_1f=pb_2`$ with $`a_2(x)\ne0`$. Powers follow by induction and equality by substitution. $`\square`$
