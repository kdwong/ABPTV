---
id: harish_chandra.uniform_jet_order
title: A specialization order independent of the denominator
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.spanning_grading
- harish_chandra.jet_polynomial
- harish_chandra.jet_generation
- harish_chandra.depth_of_embedding
- harish_chandra.finite_coinvariants
- harish_chandra.finite_quotient_spectrum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.UniformJetOrder
  declarations:
  - Langlands.HarishChandra.Jacquet.uniform_jet_order
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A specialization order independent of the denominator

**Theorem.** Let $`W`$ be a module for the finite-dimensional nilpotent Lie algebra $`\mathfrak u`$, with a positive grading operator $`B`$. Let $`T`$ be injective and commute with $`B`$ and $`\mathfrak u`$. Let $`e:W\to V`$ identify $`V`$ with $`W/TW`$ equivariantly, including the grading. Suppose $`V`$ is finitely generated over $`U(\mathfrak u)`$. For each $`j`$ there is a $`d`$ such that, for every $`m`$ and $`y\in W`$,

$$
 T^m y\in\mathfrak u^d W\quad\Longrightarrow\quad e y\in\mathfrak u^j V .
$$

**Proof.** Take nonzero polynomials annihilating the grading on $`V/\mathfrak uV`$ and $`V/\mathfrak u^j V`$. Let $`b`$ bound the real parts of the roots of the first from below and $`c`$ those of the second from above. Choose $`d`$ with $`c<b+d\epsilon`$, where the grading weights are at least $`\epsilon>0`$. In $`W/T^{m+1}W`$ the first polynomial raised to the power $`m+1`$ annihilates the ordinary quotient. Its roots obey the same lower bound. The Taylor quotient is finitely generated. Apply the uniform intersection theorem to the embedding $`e w\mapsto T^m w\bmod T^{m+1}W`$. This gives the desired order for every $`m`$. $`\square`$
