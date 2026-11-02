---
id: unitary_shimura.metaplectic_roots
title: Metaplectic roots and rank-one covering homomorphisms
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_root_homomorphisms
- unitary_shimura.central_double_cover_definition
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Integration paragraph following (4.3) and Definition 4.4, p. 710
generality:
  reviewed: true
  prompt: Is metaplecticity the failure of the actual normalized rank-one homomorphism to factor through the linear group?
  verdict: This retains the source definition. It is not replaced by an order condition, and construction and comparison assertions remain unproved.
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverFactorization
  declarations:
  - Langlands.RealCoveringGroups.IsMetaplecticRankOneMap
---

# Metaplectic roots and rank-one covering homomorphisms

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Integration paragraph following (4.3) and [Definition 4.4](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 710. Metaplecticity means that the lifted rank-one homomorphism does not factor through the linear special linear group. The maps are specified in this definition; their existence belongs to the separate root-rotation theorem.

Fix a normalized rank-one homomorphism $\varphi_\alpha$ as in
[[node:unitary_shimura.normalized_root_homomorphisms|the rank-one definition]].
Let $q:U\to\operatorname{SL}_2(\mathbb R)$ be its specified connected
nontrivial smooth central double cover. Suppose that the actual integrated
rank-one maps $\Phi_\alpha:\operatorname{SL}_2(\mathbb R)\to G$ and
$\widetilde\Phi_\alpha:U\to\widetilde G$ satisfy
$p\circ\widetilde\Phi_\alpha=\Phi_\alpha\circ q$ and the actual
normalized differential comparison. Explicitly, require
$d\Phi_{\alpha,1}=\varphi_\alpha$ under the standard matrix
identification
$\operatorname{Lie}(\operatorname{SL}_2(\mathbb R))=\mathfrak{sl}_2(\mathbb R)$.
Formal construction of that identification and of these maps is part of
the separate root-rotation theorem goal.

**Definition.** The root $\alpha$ is **metaplectic** if there is no
smooth group homomorphism $\Psi:\operatorname{SL}_2(\mathbb R)\to\widetilde G$
with $\widetilde\Phi_\alpha=\Psi\circ q$.

The construction of these actual rank-one maps and their compatible
manifold structures is not supplied by this definition. The comparison
with the prescribed root rotation and its period is retained in
[[node:unitary_shimura.root_rotation_structure|the root-rotation theorem goal]].
