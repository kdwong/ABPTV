---
id: harish_chandra.inner_dominant_bound
title: An extremal value on the closed chamber
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inner_weights
- harish_chandra.cartan_height_element
- unitary_shimura.infinitesimal_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerDominantBound
  declarations:
  - Langlands.HarishChandra.Jacquet.inner_dominant_bound
---

# An extremal value on the closed chamber

**Proposition.** Let $`\mathfrak t\subset\mathfrak s`$ be a Cartan
subalgebra of a finite-dimensional complex semisimple Lie algebra,
and let $`B`$ be a base of its roots. Suppose that $`H,H'\in\mathfrak t`$
are inner-conjugate and $`\mathrm{Re}\alpha(H')\geq 0`$
for each $`\alpha\in B`$. Then for every dominant integral weight
$`\chi`$ one has $`\mathrm{Re}\chi(H)\leq\mathrm{Re}\chi(H')`$.

**Proof.** Form the finite-dimensional nonzero highest-weight
quotient of the Verma module of highest weight $`\chi`$ for the
positive system specified by $`H_B`$. Its weights are of the form
$`\chi+\beta_1+\cdots+\beta_d`$ with all $`\beta_i`$ negative.
Every positive root is a nonnegative integral sum of simple roots,
so the real parts of all these weight values on $`H'`$ are at most
$`\mathrm{Re}\chi(H')`$. The value $`\chi(H)`$ is an eigenvalue
of $`H`$, hence also of $`H'`$ by inner conjugacy. $`\square`$
