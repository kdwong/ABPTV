---
id: harish_chandra.exist_graded_opposite
title: Existence of opposite splittings of a prescribed grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_splitting
- harish_chandra.graded_opposition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ExistGradedOpposite
  declarations:
  - Langlands.HarishChandra.Parabolic.exists_graded
  - Langlands.HarishChandra.Parabolic.exists_graded_opposite
---

# Existence of opposite splittings of a prescribed grading

**Theorem.** Let $`e:(\mathfrak l,H)\hookrightarrow(\mathfrak g,K)`$
be a closed embedding of pairs. Let $`a\in\mathfrak l^H`$ be
central and suppose $`\mathrm{ad}(e(a))`$ is diagonalizable
with real eigenvalues and kernel $`e(\mathfrak l)`$. Assume
$`e(\mathfrak l)\cap\mathfrak k=e(\mathrm{Lie}H)`$ and
let $`\theta`$ be an involution with fixed algebra $`\mathfrak k`$
and $`\theta e(a)=-e(a)`$. There is a splitting graded by $`a`$
on a Lie subalgebra of $`\mathfrak g`$. In fact there are two
opposite splittings on Lie subalgebras of $`\mathfrak g`$ graded
respectively by $`a`$ and $`-a`$.

**Proof.** The construction of the compact sum gives a subalgebra
and retraction with the asserted graph. Apply the same construction
to $`-a`$, which changes the signs of the eigenvalues and leaves
the kernel unchanged. The result on opposite graphs now gives
opposition. $`\square`$
