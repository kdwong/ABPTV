---
id: unitary_shimura.fundamental_projection
title: Projection to the complexified split Cartan by fundamental weights
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.FundamentalProjection
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.fundamental_projection
---

# Projection to the complexified split Cartan by fundamental weights

**Proposition.** Let $`\alpha_i^\vee`$ be the simple coroots and $`\omega_i`$
the fundamental weights, so that $`\alpha_j^\vee(\omega_i)=\delta_{ij}`$.
Write $`\kappa`$ for the Killing form. Let $`A`$ be the split embedding, and
choose $`d_i`$ such that $`\kappa(A(d_i),A(y))=y(\omega_i)`$ for all real
split directions $`y`$. Then each vector $`W`$ in the complex span of these
directions satisfies

$$
 W=\sum_i\kappa(A(d_i),W)A(\alpha_i^\vee).
$$

**Proof.** The simple coroots are a basis of the space of real split
directions, by perfectness of the pairing and the basis theorem for
the dual root system. Evaluation at $`\omega_i`$ gives the $`i`$-th coefficient
in that basis. Apply $`A`$ and extend by complex linearity. $`\square`$
