---
id: harish_chandra.shift_independent
title: Independence of the solutions of the shift equation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.formal_hom
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.ShiftIndependent
  declarations:
  - Langlands.HarishChandra.Formal.shift
  - Langlands.HarishChandra.Formal.solution
  - Langlands.HarishChandra.Formal.eq_solution
  - Langlands.HarishChandra.Formal.independent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Independence of the solutions of the shift equation

For a complex sequence $`c`$ put $`Lc=(0,c_0,c_1,\ldots)`$.
Fix $`d`$ with $`d_0\ne0`$.

**Lemma.** For each $`z\in\mathbb C`$ the unique solution $`c_z`$
of $`(1-zL)c_z=d`$ is given by $`c_z(0)=d_0`$ and
$`c_z(n+1)=d_{n+1}+z c_z(n)`$. This family is linearly independent.

**Proof.** The equation determines the solution term by term.
A finite relation $`\sum a_z c_z=0`$ gives $`\sum a_z=0`$ by the
zeroth coordinate. At $`n+1`$ it therefore gives
$`\sum z a_z c_z(n)=0`$. Subtract $`z_0`$ times the initial
relation for one of the parameters $`z_0`$. Induction on the number
of terms gives $`a_z=0`$ for $`z\ne z_0`$, and then $`a_{z_0}=0`$
as well. $`\square`$
