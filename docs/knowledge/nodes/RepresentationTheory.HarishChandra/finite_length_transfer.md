---
id: harish_chandra.finite_length_transfer
title: Generation at specialization by the compact types of a finite length fiber
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_sections
- harish_chandra.comparison_ideal
- harish_chandra.finite_local_units
- harish_chandra.finite_saturation
- harish_chandra.compressed_transfer
- harish_chandra.compact_generators
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteLengthTransfer
  declarations:
  - Langlands.HarishChandra.finite_length_transfer
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generation at specialization by the compact types of a finite length fiber

**Theorem.** Let $`\pi_z,\tau_z`$ be joint actions of $`(\mathfrak g,K)`$ on the same admissible rational compact module $`V`$ for a reductive $`K`$. Let each family of representing operators preserve sections with coefficients in a function algebra $`R`$. Suppose the two representations are isomorphic for $`z`$ in a set $`S`$ determining evaluation at $`x`$, and $`\pi_x`$ has finite length. If $`\tau_x`$ is an algebraic pair module, it is finitely generated over $`U(\mathfrak g)`$.

**Proof.** Choose a finite set $`F`$ for the local unit lemma for $`\pi_x`$. For each $`v\in F`$ take a central compact projection fixing $`v`$ and of finite rank. Suppose $`W`$ is a $`\tau_x`$-submodule containing the images of all these projections. Form the comparison ideal for $`W`$. Each projection gives a constant pair of operators in this ideal since the generic isomorphisms intertwine the compact group. Given $`u\in V`$, take another central compact projection $`p`$ onto a finite-dimensional $`U`$ containing $`u`$. By the local unit lemma some paired endomorphisms $`A,B`$ as in the comparison ideal have $`A(x)`$ equal to the identity on $`U`$. Compression gives $`pB(x)U=U`$. Since $`B(x)V\subset W`$ and central compact projections preserve $`W`$, it follows that $`u\in W`$. Thus the original finite collection of compact submodules generates the entire representation. $`\square`$
