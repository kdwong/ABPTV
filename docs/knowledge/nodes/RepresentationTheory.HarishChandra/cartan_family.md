---
id: harish_chandra.cartan_family
title: A finite affine list of Cartan weights
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_orbit
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.CartanFamily
  declarations:
  - Langlands.HarishChandra.Jacquet.cartan_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A finite affine list of Cartan weights

**Proposition.** Consider a family $`\sigma_z`$ of representations of a complex semisimple Lie algebra on $`V`$ for $`z\in D\subseteq\mathbb C`$, with scalar central action at each parameter. Suppose that at every $`z`$ there is a nonzero linear form annihilating the positive algebra applied to $`V`$ with Cartan weight $`\psi+z\zeta`$. Every other weight of such a form belongs to the finite list

$$
 \rho+w(\psi-\rho)+z\thinspace w\zeta,\qquad w\in W_{\mathbb C}.
$$

**Proof.** Apply the Cartan orbit comparison at each $`z`$ and use linearity of the Weyl action. $`\square`$
