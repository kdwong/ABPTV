---
id: unitary_shimura.long_root_compact_adjoint
title: The bracket comparison for roots of maximal length
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_positive_root_basis
- unitary_shimura.self_centralizing_compact_root_span
- unitary_shimura.pseudospherical_quarter_equivariance
- unitary_shimura.lie_group_exponential
- unitary_shimura.one_parameter_subgroups
- unitary_shimura.pseudospherical_conditional_compact_extension
- unitary_shimura.compact_rotation_generation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, p. 717
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalLongRootBracket
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.ExponentialAdjointCubic
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupAdjointCubic
  declarations:
  - Langlands.RealCoveringGroups.long_root_compact_adjoint_cubic
  - Langlands.RealCoveringGroups.exp_conj_eq_of_adjoint_cubic
  - Langlands.RealCoveringGroups.unitsLieAlgebraEquiv_lieAdjoint
  - Langlands.RealCoveringGroups.lieAdjoint_lieGroupExp_smul_eq_iff
  - Langlands.RealCoveringGroups.lieAdjoint_lieGroupExp_smul_eq_of_cubic
  - Langlands.RealCoveringGroups.lieAdjoint_lieGroupExp_smul_eq_iff_of_finite_ker
  - Langlands.RealCoveringGroups.lieAdjoint_lieGroupExp_smul_eq_of_cubic_of_finite_ker
  - Langlands.RealCoveringGroups.normalizedRotation_project_eq_lieGroupExp
  - Langlands.RealCoveringGroups.lieAdjoint_normalizedRotation_eq_of_scaled_cubic
  - Langlands.RealCoveringGroups.lieAdjoint_normalizedRotation_eq_of_rootLength_max
  - Langlands.RealCoveringGroups.pseudosphericalLinearAction_map_lie_of_rootLength_max
verification:
  alignment: pending
---

# The bracket comparison for roots of maximal length

**Lemma.** Retain the semisimple hypotheses of the
[[node:unitary_shimura.compact_positive_root_basis|compact root basis theorem]].
Measure the squared length of a root $`\beta`$ by $`B(\beta,\beta)`$,
where $`B`$ is a Weyl-invariant symmetric bilinear form which is positive
on each root and takes integral values on pairs of roots. Suppose
that $`\alpha`$ has maximal length. Write $`Z_\alpha`$ for its normalized
compact generator in the ambient Lie algebra. Then on the fixed
Lie subalgebra of the Cartan involution $`\vartheta`$ one has

$$
(\mathrm{ad}Z_\alpha)^3=-\mathrm{ad}Z_\alpha.
$$

**Proof.** Apply the
[[node:unitary_shimura.self_centralizing_compact_root_span|relative maximal-length calculation]]
with $`U=\mathfrak a^*`$, where $`\mathfrak a`$ is the split Cartan.
For $`\beta\ne\pm\alpha`$, either $`Z_\beta`$ commutes with $`Z_\alpha`$
or $`(\mathrm{ad}Z_\alpha)^2Z_\beta=-Z_\beta`$. The generators
at $`\alpha`$ and $`-\alpha`$ are multiples of $`Z_\alpha`$ and commute
with it. Thus $`(\mathrm{ad}Z_\alpha)^3+\mathrm{ad}Z_\alpha`$
vanishes on every normalized compact generator. These generators
span the fixed Lie subalgebra. $`\square`$

**Lemma.** Let $`A`$ be a real Banach algebra with identity. For $`Y\in A`$
write $`T(X)=YX-XY`$. If $`T^3X=-TX`$, then for every $`t\in\mathbb R`$
one has

$$
e^{tY}Xe^{-tY}=X+\sin(t)TX+(1-\cos(t))T^2X.
$$

**Proof.** The right-hand side is a curve $`F(t)`$ with $`F(0)=X`$.
The cubic identity gives $`F'(t)=YF(t)-F(t)Y`$. Differentiating
$`e^{-tY}F(t)e^{tY}`$ therefore gives zero. Evaluating this constant
curve at zero gives the assertion. $`\square`$

**Proposition.** Retain the normalized group and representation
hypotheses of the
[[node:unitary_shimura.pseudospherical_quarter_equivariance|quarter-rotation comparison]].
Write $`z_\alpha=\gamma_\alpha'(0)`$ for the lifted compact tangent.
For every root $`\alpha`$ of maximal length and every
$`X\in\mathrm{Lie}(\widetilde K)`$,

$$
D([z_\alpha,X])=[D(z_\alpha),D(X)].
$$

If all roots have the same length, $`D`$ is a real Lie algebra
homomorphism.

**Proof.** The differential of the compact covering projection sends
the lifted tangent $`z_\alpha`$ to $`Z_\alpha`$ and has image the fixed
Lie subalgebra. The faithful smooth realization has injective
differential. Under the tangent identification for the group of
units of its normed algebra, the adjoint action is algebra
conjugation. Naturality of the exponential and the preceding two
lemmas give the sine and cosine formula for
$`\mathrm{Ad}(\gamma_\alpha(t))`$ on the compact Lie algebra.
At $`t=\pm\pi/2`$ this gives, with
$`Q_\alpha=\mathrm{Ad}(\gamma_\alpha(\pi/2))`$,

$$
(Q_\alpha-Q_\alpha^{-1})X=2[z_\alpha,X].
$$

If the endpoint square is the nonidentity covering element, the
quarter-rotation commutator formula now gives the required bracket
identity. If the endpoint is involutive, $`D`$ is invariant under
$`Q_\alpha`$, hence also under its inverse. The displayed identity
then gives $`D([z_\alpha,X])=0`$, which is the required identity since
$`D(z_\alpha)=0`$. When all roots have the same length, the bracket
identity holds for every positive-root basis element in the first
argument, so it holds on the entire compact Lie algebra by
bilinearity. $`\square`$

**Corollary.** Suppose that all roots have the same length and that
$`\widetilde K`$ is connected. Let $`\delta`$ be an irreducible
pseudospherical representation of $`\widetilde M`$ on a
finite-dimensional complex vector space $`V`$. Assume that the
lifted endpoints generate $`\widetilde M`$ and that some finite
family of pairwise strongly orthogonal roots generates a rotation
subgroup whose inclusion induces a surjection on fundamental groups.
There is a unique smooth irreducible representation of $`\widetilde K`$
on $`V`$ that restricts to $`\delta`$ and has level at most $`1/2`$.

**Proof.** For a genuine $`\delta`$, the proposition supplies the
prescribed Lie algebra action. The
[[node:unitary_shimura.pseudospherical_conditional_compact_extension|compact extension theorem]]
then applies to the chosen strongly orthogonal family. For a
nongenuine $`\delta`$, the endpoint generation hypothesis gives the
trivial extension by the same comparison theorem. The normalized
rotations have period $`4\pi`$. The
[[node:unitary_shimura.compact_rotation_generation|uniqueness theorem]]
therefore applies to any two smooth extensions of the stated level.
$`\square`$

**Lemma.** Let $`G`$ be a finite-dimensional real Lie group, let $`A`$
be a real Banach algebra with identity, and let
$`\rho:G\to A^\times`$ be a smooth homomorphism with finite kernel.
Identify the Lie algebra of $`A^\times`$ with $`A`$, and write
$`d\rho:\mathfrak g\to A`$ for the resulting differential. For all
$`Z,X,U\in\mathfrak g`$ and $`t\in\mathbb R`$,

$$
\mathrm{Ad}(\exp(tZ))X=U
\quad\Longleftrightarrow\quad
e^{t,d\rho(Z)}d\rho(X)e^{-t,d\rho(Z)}=d\rho(U).
$$

If $`(\mathrm{ad}Z)^3X=-[Z,X]`$, then

$$
\mathrm{Ad}(\exp(tZ))X
=X+\sin(t)[Z,X]+(1-\cos(t))[Z,[Z,X]].
$$

**Proof.** The differential $`d\rho`$ is injective. Indeed, for any
$`V`$ in its kernel, naturality of the exponential places the connected
one-parameter subgroup $`\exp(\mathbb RV)`$ in the finite kernel of
$`\rho`$. This subgroup is trivial, so differentiating gives $`V=0`$.
Naturality of the adjoint action and exponential identifies
$`d\rho(\mathrm{Ad}(\exp(tZ))X)`$ with the displayed algebra
conjugation, proving the equivalence. The cubic relation is preserved by
$`d\rho`$, so the earlier Banach-algebra identity gives the asserted
sine and cosine formula. Injectivity of $`d\rho`$ completes the proof.
$`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/long_root_compact_adjoint.md) includes supplementary proofs for this entry.
