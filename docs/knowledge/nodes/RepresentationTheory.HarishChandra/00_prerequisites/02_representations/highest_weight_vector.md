---
id: unitary_shimura.highest_weight_vector
title: Highest-weight vectors
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.HighestWeightVector
  declarations:
    - Langlands.RealCoveringGroups.IsHighestWeightVector
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Highest-weight vectors

Let $`V`$ be a complex representation of a complex Lie algebra
$`\mathfrak l`$. Fix a Cartan subalgebra $`\mathfrak h`$, a choice
of positive roots, and the corresponding positive root subalgebra
$`\mathfrak n_+`$. For $`\lambda\in\mathfrak h^*`$, let

$$
V_\lambda=\lbrace v\in V:Hv=\lambda(H)v\text{ for every }H\in\mathfrak h\rbrace.
$$

**Definition.** A vector $`v\in V`$ is a highest-weight vector of
weight $`\lambda`$ if

$$
v\ne0,\qquad v\in V_\lambda,\qquad
Xv=0\quad\text{for every }X\in\mathfrak n_+.
$$

The same three conditions are meaningful relative to any specified
pair of Lie subalgebras $`(\mathfrak h,\mathfrak n_+)`$. The
definition does not assert that $`v`$ generates $`V`$, and does not
impose a conclusion about the other weights.
