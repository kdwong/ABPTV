---
id: harish_chandra.wall_character_invariance
title: Compact invariance of the outer character from the wall directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_direction
- harish_chandra.wall_functional
- harish_chandra.derived_killing
- harish_chandra.osborne_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallCharacterInvariance
  declarations:
  - Langlands.HarishChandra.Parabolic.WallDirection.character_invariance
---

# Compact invariance of the outer character from the wall directions

**Lemma.** Write $`d=nb`$ for the transverse direction in the
reductive Lie algebra $`\mathfrak l`$. Assume that the compact group
of $`L`$ fixes $`nD(z)-\alpha(z)d`$. Suppose a linear form $`F`$ on
$`\mathfrak l`$ vanishes on the derived algebra and satisfies

$$
 F(X)=\kappa_G(jnD(z),jX)-c\thinspace\kappa_L(n(rb),X)
$$

for complex numbers $`c,r`$. Then $`F`$ is invariant under the compact
group of $`L`$.

**Proof.** The compact action preserves the centre and the derived
algebra, which sum to $`\mathfrak l`$. On the centre the second
term vanishes. The pairing $`\kappa_G(jd,jX)`$ also vanishes there
because $`d`$ is derived and $`X`$ centralizes $`\mathfrak l`$.
Consequently the restriction is the pairing with
$`j(nD(z)-\alpha(z)d)`$. The compact invariance of the ambient Killing
form gives the assertion. $`\square`$
