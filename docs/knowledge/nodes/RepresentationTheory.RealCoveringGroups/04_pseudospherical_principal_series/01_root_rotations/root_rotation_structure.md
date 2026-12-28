---
id: unitary_shimura.root_rotation_structure
title: 'Root rotations: four separate results'
kind: topic
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.algebraic_root_homomorphisms
- unitary_shimura.compact_root_rotation_construction
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.periodic_compact_spectrum
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.3) and the following discussion, p. 710; equations (4.6)-(4.7) and subsequent rotation
      discussion, p. 711; paragraph preceding Remark 4.10, p. 712
generality:
  reviewed: true
  prompt: Are all six assertions of the former combined theorem assigned to separately stated results?
  verdict: Theorems I and II and the period and spectral results III and IV are proved under their unchanged hypotheses. This entry records their order, dependencies, and coverage of the six former conclusions. It makes no additional theorem claim. The original reductive scope is retained.
verification:
  definition: accepted
  proof: not_applicable
---

# Root rotations: four separate results

The root-rotation assertions are divided into four results. This entry records their order and dependencies. Each construction theorem has its own statement and completion criterion; the period and spectral results use existing proved statements.

- I. [[node:unitary_shimura.algebraic_root_homomorphisms]]
- II. [[node:unitary_shimura.compact_root_rotation_construction]]
- III. [[node:unitary_shimura.integrated_root_rotation_periods]]
- IV. [[node:unitary_shimura.periodic_compact_spectrum]]

For applications to every original algebraic root, I supplies the normalized maps, II supplies the compact rotation, and III and IV give its periods and spectra. In the earlier edition, Theorem II is proved independently of I for the normalized maps and original coroot differential identity already assumed in its statement. The general period theorem III is likewise proved for supplied maps, and the general spectral theorem IV for supplied periodic curves.

## Coverage of the former combined statement

| Former assertion | Result now containing it |
|---|---|
| 1. The normalized Lie homomorphism and original coroot differential | I |
| 2. Unique smooth integration, covering lift, and all-parameter diagonal identity | I |
| 3. Smooth compact rotation, exponential identity, and prescribed endpoint in the original covering Cartan intersection | II |
| 4. Sign ambiguity, parameter reversal, and inversion of the prescribed endpoint | II |
| 5. Four-pi and two-pi periods, endpoint squares, and exact order four in the metaplectic case | III |
| 6. Half-integral and integral infinitesimal spectra | IV |

All four results concern the original split reductive group, its original torus and coroots, and its specified smooth double cover. No assertion is obtained by assuming the existence of the root family whose construction is at issue. Theorem II assumes the normalized maps constructed in I; III accepts those integrated maps and the identified curve; IV accepts the resulting smooth curve and its proved periods.

The nonmetaplectic endpoint has square one, with no claim of exact order two. For example, the rank-one map into $`\mathrm{PGL}_2(\mathbb R)`$ kills $`-I`$. In the metaplectic case the endpoint has exact order four because its square is the nonidentity covering-kernel element.

## Relation to ABPTV

Theorem I concerns equation (4.3), the integration discussion on p. 710, and the diagonal coroot identity preceding (4.7), p. 711. Theorem II concerns the normalization and sign discussion and equation (4.6), pp. 710–711. Result III concerns the period and order discussion following (4.7), p. 711. Result IV concerns the subsequent spectral discussion on p. 712.

These labels distinguish the four results in this blueprint; they are not theorem numbers assigned by ABPTV. The existing normalization, integration, covering, coroot-comparison, and subgroup lemmas retain their individual hypotheses and proofs.
