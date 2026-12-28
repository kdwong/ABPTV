---
id: harish_chandra.central_inducing_character
title: One central character for every inducing parabolic
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_parabolic_part
- harish_chandra.central_part
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CentralInducingCharacter
  declarations:
  - Langlands.HarishChandra.Parabolic.central_inducing_character
---

# One central character for every inducing parabolic

**Proposition.** Let $`r,s`$ be compatible central projections of the ambient and Levi algebras with sections $`j,n`$ as in the preceding lemma. Suppose that each parabolic in a family admits the projection of that lemma and that the corresponding parabolic downstairs admits a positive grading with an opposite. Let $`\chi`$ be a character of the enlarged Levi algebra vanishing on $`n(\mathfrak l)`$. For every family of Levi characters $`\nu_{1,z}`$ there are ambient characters $`c_z`$, invariant under $`K`$ and zero on $`\mathfrak k`$, such that on every parabolic with Levi projection $`r_i`$,

$$
 c_z|_{\mathfrak p_{1,i}}=(\chi+\nu_{1,z}-\nu_{1,z}\circ n\circ s)\circ r_i.
$$

**Proof.** Choose a linear left inverse $`t`$ of the enlarged Levi embedding $`e_1`$. Use the character $`(\chi+\nu_{1,z})t(1-jr)`$. Every bracket and every compact direction belongs to the kernel of $`1-jr`$, whose values are fixed by $`K`$. On the $`i`$th parabolic, the preceding lemma identifies $`1-jr`$ with $`e_1(1-ns)r_i`$. The assertion follows from $`te_1=1`$ and $`\chi n=0`$. $`\square`$
