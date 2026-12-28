---
id: unitary_shimura.split_standard_modules
title: The standard operators on the complexified split parameter space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_standard_modules
- unitary_shimura.complex_walls
- harish_chandra.wall_levi_stage
- harish_chandra.complex_split_family
- harish_chandra.split_family_twist
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.SplitStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.split_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The standard operators on the complexified split parameter space

**Theorem.** Let $`E`$ be an irreducible admissible inducing module satisfying the ordinary tempered inequalities in the two minimal chambers, as in the theorem on standard operators in restricted Iwasawa coordinates. Retain the Cartan and Iwasawa hypotheses of that theorem. Let $`U`$ be the space annihilating the Levi coroots, $`\xi\in U`$ strictly positive off the Levi and $`a:U\to\mathfrak m`$ a real linear split family. Suppose $`a(\xi)`$ grades the two opposite parabolics with compact stabilizer $`K_M`$. Use the normalized trace identities for the character

$$
\nu_\xi(X)=\nu_0(X)+\kappa_G(a(\xi),X),
$$

where $`\nu_0`$ is any fixed compatible character. Suppose the parabolics in all relative chambers admit opposite splittings and that at each increasing adjacent pair one has the larger Levi at that wall for $`a_{\mathbb C}`$.

For $`\nu_z(X)=\nu_0(X)+\kappa_G(a_{\mathbb C}(z),X)`$ there is a rational system of standard operators in the compact realization, regular and nonzero at $`1\otimes\xi`$ on the increasing intervals. Every admissible length-additive product is the corresponding operator. The long operator has greatest proper kernel equal to the radical and least nonzero image equal to the opposite socle, identifies the simple head with this socle, and spans the homomorphisms between the two opposite inductions. Every simple quotient has a unique isomorphism to the image commuting with the quotient maps.

**Proof.** The complex linear extension is central, invariant under the compact Levi and orthogonal to the compact algebra. Hence the twists are compatible, affine and have the prescribed grading slope. Extend the wall equations by scalar extension. Apply the theorem on inducing characters at each relative wall, then the theorem on standard operators in restricted Iwasawa coordinates. $`\square`$
