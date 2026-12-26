---
id: unitary_shimura.pseudospherical_types
title: Pseudospherical and Petite Compact Types
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.normalized_root_homomorphisms
- unitary_shimura.normalized_root_rotations
- unitary_shimura.compact_representation_differential
- unitary_shimura.compact_type_level
- unitary_shimura.root_element_spectral_lemmas
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 4.9(1)-(3), p. 711; Remark 4.10, p. 712
generality:
  reviewed: true
  prompt: Do the definitions retain general reductive scope, actual normalized root choices, irreducibility without an added genuineness assumption, and the actual compact representation differential?
  verdict: The definitions are conditional on specified compatible structures on the original groups and actual subgroups. They do not require a nondegenerate Killing form on the whole reductive Lie algebra. Geometric existence, integration, period, classification and extension assertions are separate staged goals.
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
  declarations:
  - Langlands.RealCoveringGroups.IsNormalizedRootFamily
  - Langlands.RealCoveringGroups.compactRootVectors
  - Langlands.RealCoveringGroups.prescribedRootElements
  - Langlands.RealCoveringGroups.IsPseudosphericalMType
  - Langlands.RealCoveringGroups.IsPseudosphericalCompactType
  - Langlands.RealCoveringGroups.IsFineCompactType
  - Langlands.RealCoveringGroups.IsPetiteCompactType
  - Langlands.RealCoveringGroups.IsPseudosphericalCompactType.isFine
  - Langlands.RealCoveringGroups.IsFineCompactType.isPetite
  - Langlands.RealCoveringGroups.IsPseudosphericalRepresentation
tags:
- unitary-shimura
- abptv
---

# Pseudospherical and Petite Compact Types

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 4.9(1)](https://doi.org/10.1090/S0894-0347-06-00530-3)-(3), p. 711; [Remark 4.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 712. These are the paper's definitions of pseudospherical, fine, petite, and level-bounded types. The prescribed elements are those of (4.6). Genuineness is a separate condition and is not imposed by [ABPTV, Definition 4.9](https://doi.org/10.1090/S0894-0347-06-00530-3) itself.

Use the actual groups, points, and subgroup conventions of
[[node:unitary_shimura.notation|the notation entry]]. Here $`G`$ may be any
split real form of a connected reductive algebraic group, and the given
central double cover $`p:\widetilde G\to G`$ may be the trivial cover.
The definitions below require no genuineness assumption. A genuine
representation of the trivial cover $`G\times\lbrace\pm1\rbrace`$ may be identified
with a representation of $`G`$.

All compatible smooth structures and normalized choices in this entry
are supplied on the same actual carriers. The entry does not construct
them from algebraic hypotheses.

Fix the actual Borel point subgroup $`B`$, smooth involution $`\theta`$,
$`K=G^\theta`$, $`A=B\cap\theta(B)`$, and $`M=A\cap K`$. Put
$`\widetilde K=p^{-1}(K)`$ and $`\widetilde M=p^{-1}(M)`$, and require
$`\widetilde K`$ to have its specified compact real Lie-group structure.
The compact map $`i:\widetilde K\to G`$ is the original covering projection
composed with the actual subgroup inclusion. Let $`\mathfrak a`$ be a
Cartan Lie subalgebra identified with the range of the actual differential
of $`A\hookrightarrow G`$, with triangularizable adjoint action over
$`\mathbb R`$. The index set is its existing set of nonzero Lie roots.

**Definition.** A **normalized root family** consists of actual Lie
homomorphisms $`\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to \mathrm{Lie}(G)`$ satisfying
[[node:unitary_shimura.normalized_root_homomorphisms|rank-one normalization]],
together with
[[node:unitary_shimura.normalized_root_rotations|normalized compact root rotations]]
$`\gamma_\alpha:\mathbb R\to\widetilde K`$. Thus each curve is smooth,
$`\gamma_\alpha(0)=1`$, it carries addition into multiplication, and

$$
d(i\circ\gamma_\alpha)_0(1)=
\varphi_\alpha\negthinspace\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$

Require the actual membership $`\gamma_\alpha(\pi)\in\widetilde M`$.
Define

$$
\widetilde Z_\alpha=d\gamma_{\alpha,0}(1)
\in\mathrm{Lie}(\widetilde K),
\qquad
\widetilde m_\alpha=\gamma_\alpha(\pi)\in\widetilde M.
$$

These values are determined by the specified normalized curves; the
other covering-fiber lift is not an interchangeable input.
The canonical-coroot, integration, sign-uniqueness, exponential and period
identifications remain the
[[node:unitary_shimura.root_rotation_structure|root-rotation results]].

**Definition (ABPTV 4.9(1)).** A complex representation
$`\widetilde\delta`$ of $`\widetilde M`$ is a **pseudospherical
$`\widetilde M`$-type** if it is irreducible and $`-1`$ is not an eigenvalue of
$`\widetilde\delta(\widetilde m_\alpha)`$ for any root $`\alpha`$.

**Definition (ABPTV 4.9(2)).** For $`c\in\mathbb R`$, a smooth irreducible
finite-dimensional complex compact type $`\mu`$ has **level at most $`c`$**
if $`c\geq0`$ and

$$
|\lambda|\leq c
\quad\text{for every root $\alpha$ and every complex eigenvalue $\lambda$
of }d\mu(i\widetilde Z_\alpha).
$$

The differential is the
[[node:unitary_shimura.compact_representation_differential|actual orbit differential]],
extended complex linearly to
$`\mathbb C\otimes_{\mathbb R}\mathrm{Lie}(\widetilde K)`$.
In particular, its imaginary-root operator is its value at
$`i\otimes\widetilde Z_\alpha`$. The predicates are on the existing
isomorphism classes of compact representations, through the proved
[[node:unitary_shimura.compact_type_level|spectral-level descent]].

A compact type is **pseudospherical**, **fine**, or **petite** when its
level is at most $`1/2`$, $`1`$, or $`2`$, respectively.

**Definition (ABPTV 4.9(3)).** A complex representation of
$`\widetilde G`$ is **pseudospherical** if its restriction to the actual
subgroup $`\widetilde K`$ contains a pseudospherical compact type.
Here containment means the existence of an injective complex-linear
intertwiner from a smooth irreducible finite-dimensional representative
into this actual restriction.

**Proposition.** Every pseudospherical compact type is fine, and every
fine compact type is petite. The compact-type condition is independent
of each sign choice $`\widetilde Z_\alpha\mapsto-\widetilde Z_\alpha`$.
Reversing a normalized root rotation replaces its prescribed root
element by its inverse; exclusion of $`-1`$ is unchanged by this replacement.

**Proof.** The bounds are monotone. The actual imaginary differential
changes sign when its tangent argument changes sign, so its eigenvalues
are negated without changing their absolute values. The reversed
one-parameter subgroup has inverse endpoint. For every group
representation, the $`-1`$ eigenvalue condition is the same for an element
and its inverse, by the
[[node:unitary_shimura.root_element_spectral_lemmas|root-element spectral lemma]].
$`\square`$

The source's other assertions retain separate entries:
[[node:unitary_shimura.metaplectic_roots|metaplecticity by nonfactorization]],
[[node:unitary_shimura.pseudospherical_weyl_invariance|root-length classification,
centrality and Weyl invariance]],
[[node:unitary_shimura.pseudospherical_extension|extension to the compact group]],
[[node:unitary_shimura.pseudospherical_central_character_exceptions|exceptional
global central characters]], and
[[node:unitary_shimura.linear_pseudospherical_types|possibly disconnected linear
groups and their principal series]].
None of these geometric or analytic assertions follows merely from the
conditional definitions above.
