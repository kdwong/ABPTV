---
id: unitary_shimura.minimal_expansion
title: The two projections in the linear Iwasawa formula
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.minimal_complement
- unitary_shimura.fundamental_projection
- unitary_shimura.radical_killing
- harish_chandra.complement_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.MinimalExpansion
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.minimal_expansion
---

# The two projections in the linear Iwasawa formula

**Theorem.** Suppose that the split directions of the minimal refinement
are given by $`A`$ and that $`D`$ spans the minimal nilradical, with strictly
positive restricted weights for $`A`$. Suppose that the $`Z_j`$ form a compact
basis and the $`\omega_i`$ are fundamental weights. Set
$`U=\langle D\rangle_{\mathbb C}+\langle A(y)\rangle_{\mathbb C}`$.
Then there exist forms $`r_j`$ characterized by

$$
 X+\sum_j c_jZ_j\in U\quad\Longleftrightarrow\quad (\forall j)\space r_j(X)=c_j.
$$

For every $`X`$ there is a vector $`V\in\langle D\rangle_{\mathbb C}`$ with

$$
 X=V+\sum_i\kappa(A(d_i),X)A(\alpha_i^\vee)-\sum_jr_j(X)Z_j.
$$

Here the $`d_i`$ correspond to $`\omega_i`$ under the Killing form on the
real split Cartan.

**Proof.** Apply the proposition on complementary coordinates to the
compact summand. Write $`X+\sum_jr_j(X)Z_j=V+W`$ with $`W`$ in the
complexified split Cartan. Each $`A(d_i)`$ is orthogonal to $`V`$ by the
restricted weight computation and to each $`Z_j`$ by the Cartan
decomposition. Thus $`\kappa(A(d_i),W)=\kappa(A(d_i),X)`$.
The simple coroot expansion of $`W`$ gives the assertion. $`\square`$
