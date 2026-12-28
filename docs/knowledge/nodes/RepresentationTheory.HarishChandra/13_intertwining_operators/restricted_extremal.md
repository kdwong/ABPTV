---
id: unitary_shimura.restricted_extremal
title: The extremal pair for a restricted root decomposition
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_coroot
- harish_chandra.adjoint_extremal
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedExtremal
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.restricted_extremal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The extremal pair for a restricted root decomposition

**Proposition.** Assume the projection, grading, kernel and
opposite subspace conditions of [[node:harish_chandra.adjoint_extremal]].
Let the $`v_j`$ be vectors of roots $`-c_j\alpha_j`$ and $`H_i`$ the negatives
of the simple coroots. Assume the totals of the $`c_j`$ at each
positive indivisible root agree with the Weyl-invariant restricted
multiplicities, counting doubled roots twice, and that the totals
at negative roots vanish. If the simple multiplicities are positive,
there is an extremal pair.

**Proof.** In the diagonal entry belonging to $`v_j`$, the action
of $`H_i`$ is multiplication by $`c_j\langle\alpha_j,\alpha_i^\vee\rangle`$.
By [[node:unitary_shimura.restricted_coroot]] the trace is $`2m_i>0`$.
Apply [[node:harish_chandra.adjoint_extremal]]. $`\square`$
