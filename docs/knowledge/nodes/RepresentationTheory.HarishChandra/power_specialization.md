---
id: harish_chandra.power_specialization
title: Specialization of nilradical powers at arbitrary parameters
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.uniform_jet_order
- harish_chandra.parameter_denominator
- harish_chandra.affine_sections_lie
- harish_chandra.countable_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.PowerSpecialization
  declarations:
  - Langlands.HarishChandra.Jacquet.power_specialization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Specialization of nilradical powers at arbitrary parameters

**Theorem.** Let $`\mathfrak u`$ be a finite-dimensional nilpotent complex Lie algebra with an affine family $`\sigma_z`$ of actions on $`V`$. Suppose the action at zero is finitely generated. Assume that an affine family $`B_z`$ grades a fixed spanning family of $`\mathfrak u`$ with fixed weights in a finite set bounded below by $`\epsilon>0`$. For every $`j\ge0`$ there exists $`d\ge0`$ such that for every vector polynomial $`f`$ which satisfies $`f(z)\in\mathfrak u_z^d V`$ at uncountably many complex parameters, one has $`f(0)\in\mathfrak u_0^j V`$.

**Proof.** Let $`W=V[z]`$ with the induced Lie action and let $`T`$ act by multiplication by $`z`$. The hypotheses on the special fibre give countable spanning of $`V`$ and hence of $`W`$. Choose $`d`$ by the uniform order theorem. The image of $`L=\mathfrak u^d W`$ under evaluation at $`z`$ equals $`\mathfrak u_z^d V`$ since evaluation is surjective and equivariant. Consequently $`f\in L+(T-z)W`$ at uncountably many parameters. The denominator lemma gives $`T^my\in L`$ with $`y(0)=f(0)`$. The uniform order theorem gives the assertion. $`\square`$
