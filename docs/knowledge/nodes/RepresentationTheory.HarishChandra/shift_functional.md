---
id: harish_chandra.shift_functional
title: Linear specialization outside a countable set
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.shift_independent
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.ShiftFunctional
  declarations:
  - Langlands.HarishChandra.Formal.countable_parameters
  - Langlands.HarishChandra.Formal.specializing_functional
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Linear specialization outside a countable set

Let $`U`$ be the span of a countable set of complex sequences.
Fix $`d`$ with $`d_0\ne0`$.

**Proposition.** Outside a countable set of $`z`$ there exists a
linear functional $`\varphi`$ on the space of all sequences with
$`\varphi(d)=1`$ and $`\varphi(c)=z\varphi(Lc)`$ for every $`c\in U`$.

**Proof.** By independence of the solutions of $`(1-zL)c=d`$,
any finite dimensional subspace contains solutions for at most
finitely many $`z`$. The span $`U`$ is the countable union of the spans
of finite subsets of a countable set. Thus $`d\notin (1-zL)U`$
outside a countable set. A linear form on the quotient taking
the class of $`d`$ to one suffices. $`\square`$
