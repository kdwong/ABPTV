---
id: harish_chandra.least_space_bound
title: The least compact weight seen by finite evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.least_eigenvalue
- harish_chandra.adapted_actions
- harish_chandra.restricted_laplacian
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.LeastSpaceBound
  declarations:
  - Langlands.HarishChandra.Casimir.IsCompactForm.least_space_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The least compact weight seen by finite evaluation

**Proposition.** Let $`V`$ be an algebraic pair module with the compact form conditions and adapted directions $`Z_i,X_i`$. Let $`q_m`$ be a finite family of real linear forms on $`V`$ whose compact translates separate points. Suppose

$$
 q_m (X_i v)-q_m (Z_i v)=\sum_l e_{iml}q_l(v)
$$

with constants independent of $`v`$. Let $`W\subseteq U`$ be finite-dimensional compact submodules with $`W\ne0`$ and $`X_iW\subseteq U`$. Assume that $`C_Z`$ has eigenvalue $`c\ge1`$ on all of $`W`$ and that no smaller real eigenvalue occurs on $`U`$. Then the bound of [[node:harish_chandra.least_eigenvalue|the least eigenvalue theorem]] holds with the stated row bounds on the same constants.

**Proof.** Restrict $`Z_i`$ to $`W`$ and $`U`$, and $`X_i`$ to a map from $`W`$ to $`U`$. Use compact differentiation to identify the restrictions and the compact form conditions to take inner products on the two real duals. The adapted action identities give both bracket relations. The given relations on $`q_m`$ hold after restriction, and at least one $`q_m`$ is nonzero on $`W`$ by compact stability and separation. Apply the least eigenvalue theorem. $`\square`$
