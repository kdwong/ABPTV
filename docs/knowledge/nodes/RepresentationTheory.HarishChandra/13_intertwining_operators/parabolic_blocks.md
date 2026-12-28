---
id: unitary_shimura.parabolic_blocks
title: Factorization with intermediate parabolics at block endpoints
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.block_inversions
- unitary_shimura.parabolic_strings
- unitary_shimura.parabolic_integrals
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicBlocks
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.increasing_string
  - Langlands.RealCoveringGroups.StandardIntegral.block_string
  - Langlands.RealCoveringGroups.StandardIntegral.integral_blocks
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Factorization with intermediate parabolics at block endpoints

**Theorem.** Let $`C_i`$ be the sets of walls separating the parabolics indexed by $`i`$ from a fixed initial parabolic. Suppose operators $`A_{j\mid i}:V_i\to V_j`$ satisfy $`A_{i\mid i}=1`$ and

$$
 A_{k\mid i}=A_{k\mid j}A_{j\mid i}
 \quad\text{if}\quad C_i\subseteq C_j\subseteq C_k.
$$

Their composition along every increasing string is the direct operator. In particular suppose $`w_0=1`$, $`w_{j+1}=v_jw_j`$ and $`\ell(w_n)=\sum_{j<n}\ell(v_j)`$ in the ambient Weyl group. Let $`i_j`$ index the parabolic at the $`j`$th partial product in a common Levi realization. Assume that a fixed representative root $`\alpha_t`$ of each wall $`t`$ satisfies

$$
 t\in C_{i_j}\quad\Longleftrightarrow\quad
 \alpha_t\in\mathrm{Inv}(w_j)\qquad(0\le j\le n).
$$

Then $`A_{i_n\mid i_0}=A_{i_n\mid i_{n-1}}\cdots A_{i_1\mid i_0}`$. This holds for the convergent standard integrals with separating target realizations, unit mass on the identity intervals and compatible product measures on increasing triples.

**Proof.** For an increasing string, apply the given identity successively, starting with the identity operator. The block hypothesis implies inclusion of the wall sets by [[node:unitary_shimura.block_inversions|inclusion of inversions]]. For integrals, the identity interval is immediate and the triple identity follows by [[node:unitary_shimura.parabolic_integrals|Fubini's theorem]]. $`\square`$
