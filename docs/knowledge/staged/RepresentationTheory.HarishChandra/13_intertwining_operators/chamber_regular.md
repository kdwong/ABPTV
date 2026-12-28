---
id: unitary_shimura.chamber_regular
title: The regular centralizer in the noncompact summand
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_presentation
- unitary_shimura.chamber_involution
- unitary_shimura.graded_minimal_radical
- unitary_shimura.minimal_split_sum
- harish_chandra.fixed_minimal_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberRegular
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.chamber_regular
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.chamber_regular
---

# The regular centralizer in the noncompact summand

**Theorem.** Let $`C`$ be a Cartan presentation for which one interior
direction grades the minimal nilradical positively. Suppose that
$`\theta`$ is a Lie automorphism fixing the compact Lie algebra
pointwise and reversing the real split directions. Let
$`L(x)=-H(x)`$ and $`\mathfrak a_{\mathbb C}`$ be the complex span
of the image of $`L`$. Then the fixed space of $`\theta`$ is the
compact Lie algebra, the span $`\mathfrak a_{\mathbb C}`$ is in its
negative eigenspace and for every interior $`x`$,

$$
\ker(\theta+1)\cap\mathfrak z_{\mathfrak g}(L(x))=
\mathfrak a_{\mathbb C}.
$$

**Proof.** Fix an arbitrary interior direction $`x`$. The minimal
nilradical is spanned by weight vectors of positive weight on $`H(x)`$,
by the single-grading criterion. The split subspace is abelian and
$`\theta`$ is negative there by linearity. Apply the lemma on fixed
points in the minimal sum to $`D=\mathrm{ad}\thinspace H(x)`$. The
identity $`\theta D=-D\theta`$ follows from bracket preservation.
This gives the reverse inclusion and identifies the fixed space.
An interior point exists by hypothesis. $`\square`$
