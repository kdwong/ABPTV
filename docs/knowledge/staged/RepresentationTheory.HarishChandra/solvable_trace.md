---
id: harish_chandra.solvable_trace
title: The trace form and a solvable ideal
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.SolvableTrace
  declarations:
  - Langlands.HarishChandra.solvable_trace
---

# The trace form and a solvable ideal

**Lemma.** Let $`\mathfrak r`$ be a solvable ideal of a complex
Lie algebra $`\mathfrak h`$. Let $`\pi`$ be a representation on a
finite-dimensional complex vector space $`V`$. For all $`X,Y\in \mathfrak h`$ and $`Z\in\mathfrak r`$,

$$
\mathrm{tr}_V\big(\pi([X,Z])\pi(Y)\big)=0.
$$

**Proof.** We prove nilpotence of the product by induction on
$`\dim V`$. The assertion is immediate in dimension zero.
Otherwise Lie's theorem for $`\mathfrak r`$ gives a nonzero
common weight space $`W`$. The weight space of an ideal is
invariant under $`\mathfrak h`$ in characteristic zero.
On $`W`$ the action of $`Z`$ is scalar. Hence $`\pi([X,Z])\pi(Y)`$
annihilates $`W`$. The induced product on $`V/W`$ is nilpotent by
induction. One additional power therefore annihilates $`V`$.
Nilpotence implies the stated trace identity. $`\square`$
