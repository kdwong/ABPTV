---
id: unitary_shimura.levi_opposition
title: Opposition on the simple roots of a Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.opposite_chambers
- unitary_shimura.simple_levi_transport
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviOpposition
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.levi_opposition
---

# Opposition on the simple roots of a Levi

**Lemma.** Let $`\xi`$ be dominant with set $`J`$ of simple roots
having zero coroot pairing. There is a longest element $`w`$ of
the stabilizer of $`\xi`$. It satisfies $`w^2=1`$, and there is an
involution $`\pi`$ of $`J`$ with

$$
  w\alpha_i=-\alpha_{\pi(i)}\qquad(i\in J).
$$

**Proof.** The longest element of the stabilizer reverses exactly
the positive roots of zero pairing and is an involution. Hence
$`-w`$ preserves the positive roots of zero pairing, and the same
holds for their coroots. Suppose that the image of a simple
Levi coroot is not simple. It is the sum of two positive coroots.
Both have zero pairing by dominance. Applying $`-w`$ again decomposes
the original simple coroot into two positive coroots, which is
impossible. Thus $`-w`$ permutes the simple Levi coroots, and
therefore the corresponding roots. Its square is the identity.
$`\square`$
