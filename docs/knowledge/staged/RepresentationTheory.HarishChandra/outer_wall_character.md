---
id: harish_chandra.outer_wall_character
title: The character on the wall Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_character_invariance
- harish_chandra.wall_square
- harish_chandra.split_family_twist
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.OuterWallCharacter
  declarations:
  - Langlands.HarishChandra.Parabolic.WallDirection.outer_character
---

# The character on the wall Levi

**Proposition.** In a transverse split direction $`b`$ let $`d=nb`$,
$`r=p/q`$, and let $`A`$ be a split family in $`G`$. Suppose the
inclusion $`M\subset G`$ factors through $`L`$, the inner parabolics
are opposite with grading $`b`$, $`\mathfrak l`$ is reductive and
the compact group of $`L`$ fixes $`nA(z)-\lambda(z)d`$ for all $`z`$. Then for
every complex parameter $`z`$,

$$
 \eta_z(X)=\kappa_G(enA(z),eX)-\lambda(z)\kappa_L(n(rb),X)
$$

is a Lie character of $`\mathfrak l`$, invariant under its compact
group and zero on $`\mathfrak k_L`$.

**Proof.** Invariance of the Killing forms, centrality of $`A(z)`$
in $`\mathfrak m`$ and centrality of $`b`$ in the same algebra imply
that both terms vanish on $`[d,\mathfrak l]`$ and
$`n[\mathfrak m,\mathfrak m]`$. Both vanish on the compact algebra
by orthogonality. Their difference vanishes at $`d`$ by the ratio
of the two Killing squares. The preceding functional lemma gives
vanishing on the whole derived ideal. Thus the difference is a
Lie character. The preceding lemma on the central wall directions
gives invariance under each component.
$`\square`$
