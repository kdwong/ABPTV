---
id: affine_group_schemes.affine_etale_differentials
title: Étaleness detected by absolute differentials
kind: theorem
status: proved
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.AffineEtaleDifferentials
  declarations:
  - Langlands.AlgebraicGeometry.formallyEtale_of_bijective_mapBaseChange
verification:
  alignment: pending
---

# Étaleness detected by absolute differentials

**Proposition.** Let $`k\to A\to B`$ be a tower of commutative algebras,
with $`B`$ formally smooth over $`k`$. If the natural map
$`B\otimes_A\Omega_{A/k}\to\Omega_{B/k}`$ is an isomorphism, then $`B`$
is formally étale over $`A`$.

**Proof.** In the Jacobi–Zariski sequence,

$$
H_1(L_{B/k})\longrightarrow H_1(L_{B/A})
\longrightarrow B\otimes_A\Omega_{A/k}
\longrightarrow\Omega_{B/k}\longrightarrow\Omega_{B/A}
\longrightarrow0,
$$

the first term vanishes by formal smoothness. Injectivity of the
comparison of absolute differentials therefore forces
$`H_1(L_{B/A})=0`$. Surjectivity forces $`\Omega_{B/A}=0`$.
These two vanishing assertions give formal étaleness.
$`\square`$
