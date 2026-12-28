---
id: unitary_shimura.split_coroot_dual
title: The split Killing form on a restricted coroot
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SplitCorootDual
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.splitPull_reflection
  - Langlands.RealCoveringGroups.StandardIntegral.split_coroot_dual
---

# The split Killing form on a restricted coroot

**Lemma.** Let $`Z:X^*\to\mathfrak t`$ be real linear and
$`\kappa`$ a complex bilinear form on $`\mathfrak t`$. Suppose that
the induced form on $`X^*`$ is invariant under the reflection
$`s_i`$ attached to the root $`\alpha_i`$. Put
$`H_i=Z(\alpha_i^\vee)`$. Then

$$
 2\kappa(H_i,Z(y))=\kappa(H_i,H_i)y(\alpha_i)
 \qquad (y\in X^*).
$$

**Proof.** On the dual space the reflection is
$`y\mapsto y-y(\alpha_i)\alpha_i^\vee`$, as one sees by
evaluation on any vector. In particular the reflection
negates $`\alpha_i^\vee`$. Substitution in the invariance
identity gives
$`\kappa(H_i,Z(y))=-\kappa(H_i,Z(y))+y(\alpha_i)\kappa(H_i,H_i)`$,
which proves the assertion. $`\square`$
