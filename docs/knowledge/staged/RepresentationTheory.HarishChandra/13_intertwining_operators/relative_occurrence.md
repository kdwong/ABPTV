---
id: unitary_shimura.relative_occurrence
title: Every relative wall occurs in the adjoint representation
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.all_coroot_metric
- unitary_shimura.ambient_multiplicities
- unitary_shimura.relative_walls
- unitary_shimura.inducing_direction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeOccurrence
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.relative_occurrence
---

# Every relative wall occurs in the adjoint representation

**Proposition.** In the split Cartan coordinates of a Cartan
refinement, let $`r`$ be any normalized relative form for $`\xi`$.
There exist $`X\ne0`$ and $`c\in\mathbb R^\times`$ such that

$$
[e(J(\mu)),X]=c r(\mu)X
$$

for every real relative parameter $`\mu`$.

**Proof.** Write $`r`$ as the normalization of a root $`\alpha`$
whose coroot has positive pairing with $`\xi`$. The root is Weyl
conjugate to a simple root. Each simple root occurs, and
the simultaneous weight multiplicities are Weyl invariant.
Thus a nonzero split root vector exists for $`\alpha`$. Evaluate
its weight on the inducing family. By the metric identity its
coefficient on $`r`$ equals
$`2\langle\xi,\alpha^\vee\rangle/d_\alpha>0`$. $`\square`$
