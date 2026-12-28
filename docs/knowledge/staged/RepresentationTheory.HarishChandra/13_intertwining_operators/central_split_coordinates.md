---
id: unitary_shimura.central_split_coordinates
title: The negative centre of the inducing Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.root_levi_centre
- unitary_shimura.chamber_regular
- unitary_shimura.inducing_metric
- harish_chandra.complex_span_parts
- harish_chandra.graded_semisimple
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CentralSplitCoordinates
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.central_vanishing
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.central_split_coordinates
---

# The negative centre of the inducing Levi

**Theorem.** Let $`e`$ be the Levi embedding of opposite
parabolics of degree $`a`$ with the indicated Cartan refinement.
Suppose that the minimal nilradical is positively graded by an
interior point and that the Cartan involution fixes the compact
Lie algebra and reverses the real split directions.
For every $`X\in\mathfrak z(\mathfrak m)`$ with
$`\theta e(X)=-e(X)`$ there are real relative parameters $`\mu,\nu`$
such that

$$
X=J(\mu)+iJ(\nu).
$$

**Proof.** Since all split directions lie in the Levi, $`e(X)`$
commutes with each. In the negative eigenspace, the centralizer
of an interior element is the complex split space. Hence
$`X=H(x)+iH(y)`$ for real split coordinates $`x,y`$.

We claim that in any such expression for a central $`X`$, both
$`x`$ and $`y`$ vanish on the Levi simple roots. Each such root
$`\alpha`$ occurs on a nonzero absolute root vector. This vector
commutes with $`e(a)`$ and so lies in $`e(\mathfrak m)`$. The action
of $`e(X)`$ on the vector has eigenvalue $`x(\alpha)+iy(\alpha)`$,
which must be zero. Both parts vanish. By the metric identity
the preimages of $`x,y`$ under the inverse Killing identification
annihilate the Levi simple coroots. These are the required
relative parameters. $`\square`$
