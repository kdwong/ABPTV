---
id: harish_chandra.minimal_wall_grading
title: The minimal wall associated to conjugate gradings
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.minimal_wall_levi
- harish_chandra.wall_levi_restriction
- harish_chandra.graded_conjugation
- harish_chandra.lift_radical_brackets
- harish_chandra.cartan_wall_rank
- harish_chandra.complex_split_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWallGrading
  declarations:
  - Langlands.HarishChandra.Parabolic.minimal_wall_grading
---

# The minimal wall associated to conjugate gradings

**Proposition.** Let $`e:(\mathfrak m,C)\hookrightarrow (\mathfrak g,K)`$ be a reductive Levi pair with split summand
$`Y(v,w)=Jv+\mathrm iJw`$ for a real linear $`J:V\to\mathfrak m`$.
Write $`Z=eY`$. Assume $`\theta`$ fixes the compact algebra and
negates $`Z`$. Suppose a splitting $`A`$ has an opposite with
grading $`Jx`$ and the given minimal nilradical has image the
positive subspace for $`eJx`$. Let $`B`$ have grading $`Jy`$
whose Lie centralizer is the same Levi. Suppose that $`k\in K`$
induces the transformation $`s`$ on $`Z`$, sends $`eJx`$ to $`eJy`$
and belongs to the compact image of a wall Levi of $`A,B`$
for the parameter map $`J_{\mathbb C}`$. Then these splittings
give a minimal wall for $`s`$ with half trace
$`r(v,w)=\tfrac12\mathrm{tr}_{\ker r_A} \mathrm{ad}(A.t(Y(v,w)))`$, where $`A.t`$ is the Levi section.

**Proof.** Conjugation identifies the two parabolic projections
by [[node:harish_chandra.graded_conjugation|graded conjugation]].
The positive part in the projection graph at Levi component
zero gives both inclusions for the prescribed nilradical.
The grading acts surjectively on it by the bracket lemma for
opposite splittings. The Killing orthogonality follows from
the two signs of $`\theta`$. The span of the split summand is
contained in $`\mathrm{im}J_{\mathbb C}`$ since $`Y(v,w)`$
is the image of $`1\otimes v+\mathrm i\otimes w`$. Restrict
the wall to this span. The image of the compact group is
unchanged, so it still contains $`k`$. $`\square`$
