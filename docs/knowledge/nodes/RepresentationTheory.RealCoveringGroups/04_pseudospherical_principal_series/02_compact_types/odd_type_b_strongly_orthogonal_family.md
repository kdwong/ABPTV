---
id: unitary_shimura.odd_type_b_strongly_orthogonal_family
title: A strongly orthogonal spanning family in odd type B
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - root_data.odd_type_b_root_family
  - unitary_shimura.self_centralizing_compact_root_span
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OddTypeBStronglyOrthogonal
  declarations:
    - Langlands.RealCoveringGroups.exists_stronglyOrthogonal_family_with_short_of_rootSetB_odd
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A strongly orthogonal spanning family in odd type B

Let $`\mathfrak g`$ be a finite-dimensional semisimple real Lie algebra
with split Cartan subalgebra $`\mathfrak a`$. Suppose that its original
split root set has the standard B coordinate description relative to
an orthogonal basis of $`\mathfrak a^*`$ indexed by
$`(J\times\lbrace0,1\rbrace)\sqcup\lbrace*\rbrace`$, with $`J`$ finite and nonempty.
Orthogonality and squared root lengths are measured by the canonical
positive root form.

**Proposition.** There is a finite strongly orthogonal family $`S`$
of the original split roots containing the strictly short root
$`s=e_*`$. Its common root kernel in $`\mathfrak a`$ is zero, and
every split root has the same squared length as a member of $`S`$.

**Proof.** Use the coordinate family consisting of the sum and difference
on each coordinate pair and the single remaining basis vector. Its
members are orthogonal, and all members except $`s`$ have maximal
length. Among any two distinct members, at least one has maximal
length. An orthogonal root is strongly orthogonal to a root of maximal
length, so the family is strongly orthogonal. The family spans
$`\mathfrak a^*`$; hence a vector in its common root kernel is
annihilated by every linear functional and is zero. The coordinate
family theorem supplies the selected short root and both length
representatives. $`\square`$
