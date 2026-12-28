---
id: unitary_shimura.opposite_presentation
title: One Cartan presentation determines an opposite presentation
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.transport_presentation
- unitary_shimura.chamber_regular
- unitary_shimura.chamber_involution
- harish_chandra.restrict_cartan
- harish_chandra.opposite_cartan_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.OppositePresentation
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.opposite
---

# One Cartan presentation determines an opposite presentation

**Theorem.** Let $`A,B`$ be opposite splittings for a
Harish-Chandra pair with reductive Lie algebra. Let $`C`$ be a
Cartan presentation for $`A`$ in which some interior split
direction grades the minimal nilradical positively. Let
$`\theta`$ be a complex Lie involution fixing the compact Lie
algebra pointwise and reversing the real split coordinates.
There is a Cartan presentation for $`B`$ whose real split
coordinates are the negatives of those of $`C`$ and whose minimal
nilradical is the image of the original minimal nilradical
under $`\theta`$. The same interior point grades the new minimal
nilradical positively in the new coordinates.

**Proof.** The regular centralizer theorem gives the fixed
Lie algebra of $`\theta`$. Its negative eigenspace lies in the
derived ideal, so the involution commutes with the compact
group. Since $`a`$ is a real split direction, $`\theta e(a)=-e(a)`$.
Restrict $`\theta`$ to the centralizer of $`e(a)`$ and use the
compact intersection of the parabolic to obtain the involution
$`\phi`$ of the Levi. Apply the transport proposition. Injectivity
of $`e`$ gives $`\phi H_0(v,0)=-H_0(v,0)`$ for every $`v`$.
A nonzero eigenvector for the transported grading has a nonzero
preimage in the original nilradical with the same eigenvalue.
This proves the last assertion. $`\square`$
