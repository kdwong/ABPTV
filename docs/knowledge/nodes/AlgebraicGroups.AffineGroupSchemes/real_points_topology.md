---
id: affine_group_schemes.real_points_topology
title: "The topology on real points defined by regular functions"
kind: proposition
status: proved
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
  - AlgebraicGroups.AffineGroupSchemes
uses:
  - affine_group_schemes.points_functor_definition
  - affine_group_schemes.points_form_group
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGeometry.RealPoints
  declarations:
    - Langlands.AlgebraicGeometry.realPointsEvaluation
    - Langlands.AlgebraicGeometry.realPointsTopology
    - Langlands.AlgebraicGeometry.continuous_realPointsEvaluation
    - Langlands.AlgebraicGeometry.continuous_realPoints_iff
    - Langlands.AlgebraicGeometry.realPointsEvaluation_injective
    - Langlands.AlgebraicGeometry.realPoints_t2Space
    - Langlands.AlgebraicGeometry.realPointsEvaluation_postcomp
    - Langlands.AlgebraicGeometry.continuous_realPoints_postcomp
    - Langlands.AlgebraicGeometry.continuous_realPoints_inv
    - Langlands.AlgebraicGeometry.realPointsMap
    - Langlands.AlgebraicGeometry.realPointsMap_apply
    - Langlands.AlgebraicGeometry.realPointsEvaluation_map
    - Langlands.AlgebraicGeometry.continuous_realPointsMap
    - Langlands.AlgebraicGeometry.continuous_realPoints_mul
    - Langlands.AlgebraicGeometry.realPoints_isTopologicalGroup
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Is the topology defined on the existing real-points carrier without choosing an embedding or confusing it with the Zariski topology?"
  verdict: "The existing functor-of-points carrier is retained. The topology is induced by all global regular functions with values in the usual real field; affineness is required only for point separation."
tags:
  - real-points
  - topology
  - affine-group-schemes
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, pp. 701-702, and Definition 4.1, p. 709
---

# The topology on real points defined by regular functions

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, pp. 701-702, and [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 709. This is standard algebraic background for the usual topology on the real-points groups used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $`\mathbf G`$ be a group scheme over $`\mathbb R`$. Its real points are the
group

$$
G(\mathbb R)=\mathrm{Hom}_{\mathbb R}(\mathrm{Spec}\mathbb R,\mathbf G).
$$

For $`f\in\Gamma(\mathbf G,\mathcal O_{\mathbf G})`$ and $`p\in G(\mathbb R)`$,
define $`f(p)`$ by pulling $`f`$ back along $`p`$ and using the canonical
identification $`\Gamma(\mathrm{Spec}\mathbb R,\mathcal O)=\mathbb R`$.

**Definition.** Equip $`G(\mathbb R)`$ with the topology induced by

$$
p\longmapsto (f\longmapsto f(p))
\quad\text{in}\quad
\mathbb R^{\Gamma(\mathbf G,\mathcal O_{\mathbf G})},
$$

where the latter space has the product of the usual real topologies.

**Proposition.** Every regular-function evaluation is continuous. For every
topological space $`X`$ and every map $`u:X\to G(\mathbb R)`$, the map $`u`$ is
continuous if and only if $`x\mapsto f(u(x))`$ is continuous for every global
regular function $`f`$. If $`\mathbf G`$ is affine, these functions separate
real points and the resulting space is Hausdorff. Every morphism over
$`\mathbb R`$ between group schemes induces a continuous map on real points.
If the morphism preserves the group operations, the induced map is a group
homomorphism. In particular, inversion in $`G(\mathbb R)`$ is continuous.
If $`\mathbf G`$ is affine, multiplication is jointly continuous, so that
$`G(\mathbb R)`$ is a Hausdorff topological group.

**Proof.** The first two assertions follow from the induced topology and
the universal property of the product topology. For affine $`\mathbf G`$,
a morphism to $`\mathbf G`$ is determined by its map on global sections.
Consequently, equal evaluations imply equal real points. The evaluation
map is therefore injective into a Hausdorff product, which proves the
Hausdorff assertion. For a morphism $`\varphi:\mathbf G\to\mathbf H`$,
evaluation of $`f`$ at $`\varphi(p)`$ equals evaluation of $`\varphi^*f`$ at $`p`$.
The continuity criterion proves continuity, and the group-object
homomorphism property proves preservation of multiplication. Apply the
continuity assertion to the inversion morphism to obtain continuity of
inversion. To prove joint continuity for affine $`\mathbf G`$, use its
isomorphism with the spectrum of a commutative real Hopf algebra. In these
coordinates the value of a regular function on a product is obtained by
applying the two point evaluations to its comultiplication. Every element
of the tensor product is a finite sum of pure tensors, so this value is
a finite sum of products of continuous evaluations. Multiplication is
therefore continuous. The group-scheme isomorphism and its inverse induce
continuous maps on real points, so joint continuity holds on the original
real-points carrier. $`\square`$

The assertions above do not identify this topology with a Lie-group
structure. Comparison with finite affine coordinates and construction of
a compatible real manifold structure remain separate assertions.
