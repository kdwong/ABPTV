---
id: unitary_shimura.original_petite_weyl_constituents
title: Petite Weyl constituents on the original nonlinear cover
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.petite_type_sets
- unitary_shimura.petite_weyl_definition
- unitary_shimura.multiplicity_weyl_action
- unitary_shimura.type_b_genuine_petite_table
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 12.11, p. 736
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveredPetiteConstituents
  declarations:
  - Langlands.RealCoveringGroups.originalCovered_proposition1211
  - Langlands.RealCoveringGroups.originalCovered_proposition1211_for_normalized_family
verification:
  alignment: aligned
---

# Petite Weyl constituents on the original nonlinear cover

**Definitions and notation.** Let $`G`$ be a split simply connected almost
simple real algebraic group of classical or simply laced type, and let
$`p:\widetilde G\to G(\mathbb R)`$ be the connected nonlinear double cover
of [[result:1.1]]. Fix a Cartan involution and a compatible split
Cartan subgroup $`A`$ as in [[result:4.1]]. Write $`K`$ for the fixed
maximal compact subgroup, $`\widetilde A=p^{-1}(A)`$,
$`\widetilde K=p^{-1}(K)`$, and
$`\widetilde M=\widetilde A\cap\widetilde K`$. Put
$`W=N_{\widetilde K}(\widetilde A)/\widetilde M`$.

An inducing representation is genuine and pseudospherical in the sense of
[[result:4.9]], part (1). A petite compact type is an irreducible smooth
finite-dimensional complex representation of $`\widetilde K`$ satisfying
the spectral bound of [[result:4.9]], part (2). For an irreducible genuine
pseudospherical inducing representation $`\delta`$, let $`\mu_0`$ be its
unique pseudospherical compact extension, supplied by [[result:5.2]].
For each petite compact type
$`\mu`$ on $`V_\mu`$, the multiplicity space is

$$
V_\mu[\delta]=\mathrm{Hom}_{\widetilde M}(V_\mu,F_\delta).
$$

The action of [[result:10.5]] is induced by
$`g\cdot f=\mu_0(g)\circ f\circ\mu(g^{-1})`$ on the compact normalizer.
Let $`\Sigma_W(\widetilde G,\delta)`$ denote the set of irreducible
constituent classes of these multiplicity spaces, as in [[result:10.7]].
Let $`\mathcal P(W)`$ denote the set of irreducible petite Weyl
representation classes, with petiteness defined by
[[node:unitary_shimura.petite_weyl_definition|Definition 9.1]].

**Proposition.** For every irreducible genuine
pseudospherical inducing representation $`\delta`$,

$$
\Sigma_W(\widetilde G,\delta)=\mathcal P(W).
$$

**Proof.** If $`G`$ is simply laced, [[result:11.1]] gives both occurrence
and exhaustion for the prescribed inducing representation. Types $`A`$
and $`D`$ are included in this case. In type $`C`$, [[result:12.5]] gives
the same two assertions.

Suppose that $`G`$ has type $`B_r`$, where $`r\geq 2`$, and fix $`\delta`$.
By [[result:12.10]], the first row of Table 6 supplies the inflated
two-row Specht representations corresponding to the partitions
$`(r-k,k)`$, for every integer $`k`$ with $`0\leq 2k\leq r`$. In particular,
the trivial representation occurs. Consider the signed-subset families
of [[result:9.2]], indexed by integers $`d`$ with $`0\leq d\leq r`$.
If $`r=2m`$, the two exterior rows, with the half-spin signs prescribed
by $`\delta`$, supply degrees $`k`$ and $`r+1-k`$ for $`1\leq k\leq m`$.
These degrees cover $`1,\ldots,r`$. If $`r=2m+1`$, the ordinary exterior
rows supply degrees $`k`$ and $`r+1-k`$ for $`1\leq k\leq m`$, and the
middle Hodge rows supply degree $`m+1`$. Degree zero is the trivial
representation already obtained from the first row. Thus every member
of both families occurs for the fixed inducing type $`\delta`$.

By [[result:9.2]], these families are precisely the irreducible petite
Weyl representations. The exhaustion assertion of [[result:12.10]]
excludes additional constituents. The rank-one case has type $`A_1`$
and is covered by the simply laced argument. This proves the equality.
$`\square`$

**Verification.** The preceding versions of
`originalCovered_proposition1211` and
`originalCovered_proposition1211_for_normalized_family` were checked on
21 November 2026. The revised type $`B`$ deduction,
`exists_original_typeB_petiteWeylConstituents`, derives the equality directly
from [Lemma 12.10](https://doi.org/10.1090/S0894-0347-06-00530-3) and retains the Weyl identification determined by the
original quarter turns. On 26 November 2026, the full Lean build passed.
The types and selected defining expressions of 23 declarations agree by
definitional equality with their preserved originals; these declarations
depend only on `propext`, `Classical.choice`, and `Quot.sound`.
