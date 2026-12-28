---
id: harish_chandra.formal_equation
title: Infinitesimal equivariance after linear specialization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.formal_hom
- harish_chandra.shift_independent
- harish_chandra.sequence_operator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalEquation
  declarations:
  - Langlands.HarishChandra.Formal.specialized_equation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal equivariance after linear specialization

Let $`F`$ be a formal morphism between two affine families.
Suppose $`\varphi`$ is a linear form on sequences satisfying
$`\varphi(c)=z\varphi(Lc)`$ for every scalar matrix coefficient
sequence of $`F`$. Define $`T`$ by applying $`\varphi`$ to these
sequences.

**Lemma.** The operator $`T`$ intertwines the two actions at $`z`$.

**Proof.** Fix $`X,v,f`$ and put

$$
 c(n)=f(F_n D_0(X)v-C_0(X)F_n v).
$$

The analogous sequence for the slopes equals $`-Lc`$ by the
formal equations, including the leading equation at zero.
By linearity the assumed relation holds for $`c`$. The scalar
test of the difference at $`z`$ is therefore $`\varphi(c)-z\varphi(Lc)=0`$.
The algebraic dual separates points. $`\square`$
