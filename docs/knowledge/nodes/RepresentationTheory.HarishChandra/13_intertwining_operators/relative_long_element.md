---
id: unitary_shimura.relative_long_element
title: Inversions of the long element relative to a Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.block_inversions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeLongElement
  declarations:
  - Langlands.RealCoveringGroups.relative_long_element
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Inversions of the long element relative to a Levi

Let $`\xi`$ lie in the closed dominant chamber of a finite reduced
crystallographic root system. Write $`W_L`$ for the stabilizer
of $`\xi`$. There are longest elements $`w_G`$ and $`w_L`$ in $`W`$ and
$`W_L`$. The product $`w^L=w_G w_L`$ inverts precisely the positive
roots $`\alpha`$ for which $`\langle\xi,\alpha^\vee\rangle>0`$.
Moreover $`\ell(w^L)+\ell(w_L)=\ell(w_G)`$.

**Proof.** The longest stabilizer element inverts precisely the
positive roots pairing to zero. It is an involution. Multiplication
on the left by $`w_G`$ complements its inversions among the positive
roots, which proves both identities. $`\square`$
