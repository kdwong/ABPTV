---
id: unitary_shimura.standard_long_root_families
title: Self-centralizing long-root families in standard coordinates
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - root_data.spanning_orthogonal_long_families
  - unitary_shimura.spanning_strongly_orthogonal_roots
  - unitary_shimura.self_centralizing_compact_root_span
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardLongRootFamilies
  declarations:
    - Langlands.RealCoveringGroups.exists_selfCentralizing_maximal_family_of_rootSetC
    - Langlands.RealCoveringGroups.exists_selfCentralizing_maximal_family_of_rootSetB_even
    - Langlands.RealCoveringGroups.exists_selfCentralizing_maximal_family_of_rootSetF4
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Self-centralizing long-root families in standard coordinates

Let $`\mathfrak g`$ be a finite-dimensional semisimple real Lie algebra,
let $`\mathfrak a`$ be a split Cartan subalgebra, and let
$`\vartheta`$ be an automorphism negating $`\mathfrak a`$. Fix the
original normalized root homomorphisms
$`\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$, with
nonzero upper root vector of root $`\alpha`$, intertwining negative
transpose with $`\vartheta`$. Put
$`Z_\alpha=\varphi_\alpha(E-F)`$. Write $`B`$ for the canonical
positive root form on $`\mathfrak a^*`$.

**Proposition.** Suppose that there is a finite basis $`(e_i)`$ of
$`\mathfrak a^*`$ such that $`B(e_i,e_j)=c\delta_{ij}`$, with
$`c>0`$. Suppose that the original split root set is one of the
following standard coordinate sets:

- $`R_C(e)`$;
- $`R_B(e)`$, with the basis indexed by $`J\times\lbrace0,1\rbrace`$;
- $`R_{F_4}(e)`$, with four basis vectors.

There exists a finite family $`S`$ of the original split roots such that
the members of $`S`$ are strongly orthogonal and have maximal squared
root length, their common kernel in $`\mathfrak a`$ is zero, and

$$
\lbrace X\in\mathfrak g^\vartheta:[Z_\alpha,X]=0\text{ for all }\alpha\in S\rbrace
=\mathrm{span}_{\mathbb R}\lbrace Z_\alpha:\alpha\in S\rbrace.
$$

**Proof.** The coordinate family theorem constructs an orthogonal
family $`S`$ of maximal-length roots spanning $`\mathfrak a^*`$.
Orthogonal maximal-length roots are strongly orthogonal: the squared
length of their sum or difference is twice the maximal squared length,
so neither vector is a root. A vector annihilated by all members of
$`S`$ is annihilated by every linear functional on $`\mathfrak a`$,
and is therefore zero. Apply the spanning strongly orthogonal family
theorem to conclude that the full centralizer of the normalized
generators is their span. Restriction to the fixed Lie algebra gives
the assertion. $`\square`$
