---
id: unitary_shimura.restricted_lines
title: The two lines in the adjoint tensor power
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_iwasawa
- unitary_shimura.restricted_perturbation
- unitary_shimura.restricted_extremal
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedLines
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa.extremal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The two lines in the adjoint tensor power

**Proposition.** For the preceding Iwasawa coordinates and every
strictly positive $`x`$, the adjoint tensor power construction gives
an extremal pair for $`N`$, $`H_i=-A(\alpha_i^\vee)`$, $`A(x)`$ and $`X_j`$.

**Proof.** Every vector of $`N`$ has nonzero weight for $`A(x)`$.
The kernel of $`p`$ is stable under $`N`$, $`A(x)`$ and the $`H_i`$.
The $`f_j`$ are eigenvectors of $`A(x)`$ and $`H_i`$, of respective weights
$`-c_jx(\alpha(j))`$ and $`c_j\langle\alpha(j),\alpha_i^\vee\rangle`$.
Their span is stable under all $`X_j`$. The determinant formula with
restricted multiplicities therefore applies. $`\square`$
