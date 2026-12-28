---
id: harish_chandra.osborne_products
title: A criterion for the vanishing of a degree
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_piece_action
- harish_chandra.osborne_degree
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneProducts
  declarations:
  - Langlands.HarishChandra.Osborne.filtration_words
  - Langlands.HarishChandra.Osborne.word_piece
  - Langlands.HarishChandra.Osborne.degree_of_products
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A criterion for the vanishing of a degree

**Lemma.** Modulo $`R_n`$, the space $`F_n`$ is spanned by products $`X_1\cdots X_n v`$ with $`v\in W`$. The class of this product is $`s(X_1)\cdots s(X_n)\iota_0(v)`$. Consequently, if all symbol products of length $`n`$ kill $`\iota_0(W)`$, then $`F_n=R_n`$.

**Proof.** Let $`L`$ contain $`R_{n+1}`$ and all words of length $`n+1`$ on $`W`$. It contains $`F_n`$. For each $`X`$, the inverse image of $`L`$ under $`\sigma(X)`$ contains $`R_n`$ and all words of length $`n`$ on $`W`$. Induction shows $`F_n`$ belongs to this inverse image, starting at $`F_0=W`$. Therefore $`F_{n+1}\subseteq L`$. Applying the action formula in a single degree successively gives the identity for a word. The kernel formula gives the final assertion. $`\square`$
