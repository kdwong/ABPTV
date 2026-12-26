---
id: unitary_shimura.algebraic_hom_etale
title: Étaleness from the real differential
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.hopf_cotangent
- unitary_shimura.real_points_lie_structure
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicHomEtale
  declarations:
  - Langlands.RealCoveringGroups.etale_of_bijective_mfderiv_realPointsMap_one
verification:
  alignment: pending
---

# Étaleness from the real differential

**Proposition.** Let $`f\colon G\to H`$ be a homomorphism of smooth affine
algebraic groups over $`\mathbb R`$. If the differential at the identity
of $`G(\mathbb R)\to H(\mathbb R)`$ is bijective, then $`f`$ is étale.

**Proof.** Write $`A=\mathbb R[H]`$ and $`B=\mathbb R[G]`$. The canonical
Hopf algebra structures make pullback of regular functions a Hopf
algebra map $`f^*\colon A\to B`$. Give $`\mathbb R`$ its coefficient action
via the counit of each algebra. The real tangent comparison identifies
the differential with precomposition by $`f^*`$ on derivations into
$`\mathbb R`$. This precomposition is bijective by hypothesis. The
cotangent criterion therefore gives formal étaleness of $`B`$ over $`A`$.
Smoothness of $`G`$ over $`\mathbb R`$ gives finite presentation of $`B`$
over $`\mathbb R`$, and $`A`$ is of finite type over $`\mathbb R`$ by
smoothness of $`H`$. Hence $`B`$ is of finite presentation over $`A`$.
Thus $`B`$ is étale over $`A`$, so $`f`$ is étale. $`\square`$
