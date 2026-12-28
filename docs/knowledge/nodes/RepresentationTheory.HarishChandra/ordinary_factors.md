---
id: harish_chandra.ordinary_factors
title: Annihilation by a finite list of possible exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_factors
- harish_chandra.ordinary_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryFactors
  declarations:
  - Langlands.HarishChandra.Jacquet.ordinary_factors
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Annihilation by a finite list of possible exponents

**Lemma.** Let $`B`$ preserve $`U\subseteq V`$ with $`V/U`$ finite dimensional. If every eigenvalue of $`B`$ on $`V/U`$ belongs to $`\lbrace a_i+zb_i:i\in I\rbrace`$, there exists a finite list $`L`$ in $`I`$ such that $`P_L(z,B)V\subseteq U`$.

**Proof.** Factor the minimal polynomial on the quotient over $`\mathbb C`$. Each root is detected by a nonzero eigenform annihilating $`U`$. For each occurrence of a root, choose an index realizing that value. The product differs from the minimal polynomial by at most an invertible scalar. $`\square`$
