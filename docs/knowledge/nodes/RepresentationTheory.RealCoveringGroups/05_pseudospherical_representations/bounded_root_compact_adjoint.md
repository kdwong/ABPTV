---
id: unitary_shimura.bounded_root_compact_adjoint
title: The bracket comparison outside type G₂
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.long_root_compact_adjoint
- unitary_shimura.pseudospherical_linear_action
- unitary_shimura.pseudospherical_quarter_equivariance
- unitary_shimura.root_endpoint_and_weyl_comparisons
- unitary_shimura.pseudospherical_conditional_compact_extension
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, p. 717
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.BoundedRootCompactAdjoint
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalBoundedRootBracket
  declarations:
  - Langlands.RealCoveringGroups.bounded_root_compact_adjoint_on_upper
  - Langlands.RealCoveringGroups.bounded_root_compact_adjoint_on_generator
  - Langlands.RealCoveringGroups.lieAdjoint_prescribedRootElement_upper_eq_sign_of_isNotG2
  - Langlands.RealCoveringGroups.prescribedRootElements_conj_eq_ite_even_of_isNotG2
  - Langlands.RealCoveringGroups.pseudosphericalLinearAction_map_lie_of_involutive_endpoint_of_isNotG2
  - Langlands.RealCoveringGroups.exists_lieHom_agreeing_with_endpoints_of_isNotG2
verification:
  alignment: pending
---

# The bracket comparison outside type $`G_2`$

**Lemma.** Retain the semisimple hypotheses of the
[[node:unitary_shimura.long_root_compact_adjoint|maximal-length bracket comparison]].
Assume that the root system is irreducible and has type other than $`G_2`$, so every
Cartan integer lies in $`\lbrace0,\pm1,\pm2\rbrace`$. For roots $`\alpha,\beta`$,
write $`e_\beta`$ for the normalized upper root vector, $`Z_\beta`$ for the
normalized compact root generator, and $`n=\langle\beta,\alpha^\vee\rangle`$.
Put $`T=\mathrm{ad}Z_\alpha`$. For $`v=e_\beta`$ and for $`v=Z_\beta`$,
one has

$$
T^3v=-4Tv \quad\text{if }n\text{ is even},\qquad
T^2v=-v \quad\text{if }n\text{ is odd}.
$$

**Proof.** Let $`E=\mathrm{ad}e_\alpha`$ and
$`F=\mathrm{ad}f_\alpha`$ for the normalized triple, so $`T=E-F`$
and $`[E,F]e_\beta=ne_\beta`$. Suppose first that $`v=e_\beta`$ and
$`n\geq0`$. If $`n=0`$, the weight bounds give $`E^2v=F^2v=0`$ and
$`EFv=FEv`$. The vectors $`Ev`$ and $`Fv`$ have weights $`2`$ and $`-2`$,
respectively, and the commutator relation gives
$`EFEv=2Ev`$ and $`FEFv=2Fv`$. Thus
$`T^3v=-2T(EFv)=-4Tv`$.
If $`n=1`$, then $`Ev=F^2v=0`$ by the weight bounds and $`EFv=v`$ by the
commutator relation. Hence $`T^2v=-v`$.
If $`n=2`$, then $`Ev=F^3v=0`$. These vanishings hold also when an
intermediate vector lies in the zero-weight space, since the final
weights in question are outside the allowed interval. The
commutator relation yields $`EFv=2v`$ and $`EF^2v=2Fv`$. It follows that
$`T^2v=F^2v-2v`$ and $`T^3v=4Fv=-4Tv`$.

The Cartan involution exchanges opposite weights and fixes $`Z_\alpha`$.
Applying it gives the asserted identities for $`e_\beta`$ at negative
weights. The identities pass to $`Z_\beta=e_\beta+\vartheta(e_\beta)`$
because $`T`$ commutes with $`\vartheta`$. $`\square`$

**Proposition.** Retain the normalized group and representation
hypotheses of the
[[node:unitary_shimura.pseudospherical_quarter_equivariance|quarter-rotation comparison]].
Assume that the root system is irreducible and has type other than $`G_2`$.
Then the prescribed real linear action $`D`$ on
$`\mathrm{Lie}(\widetilde K)`$ is a Lie algebra homomorphism.

**Proof.** Write $`z_\alpha=\gamma_\alpha'(0)`$,
$`m_\alpha=\gamma_\alpha(\pi)`$, and
$`Q_\alpha=\mathrm{Ad}(\gamma_\alpha(\pi/2))`$. The projected
normalized rotation is the exponential of $`tZ_\alpha`$. Apply the sine
and cosine formula to $`T`$ on odd-weight vectors and to $`T/2`$ on
even-weight vectors. At $`t=\pi`$ for the original rotation this gives
the eigenvalue $`(-1)^n`$ on the $`\beta`$ root line. The
[[node:unitary_shimura.root_endpoint_and_weyl_comparisons|endpoint conjugation theorem]]
therefore gives

$$
m_\alpha m_\beta m_\alpha^{-1}
=m_\beta^{\thinspace(-1)^{\langle\beta,\alpha^\vee\rangle}}.
$$

By the shorter-root square criterion, if $`\alpha`$ has less than
maximal length, then $`m_\alpha^2=1`$. The quarter-rotation comparison
gives $`D(z_\alpha)=0`$ and $`DQ_\alpha=D`$ in this case.

Fix $`\beta`$, put $`X=z_\beta`$ and $`Y=[z_\alpha,X]`$, and write
$`S=\mathrm{ad}z_\alpha`$. The differential of the covering
projection is injective and sends $`z_\alpha`$ to $`Z_\alpha`$, so the
preceding lemma applies to $`S`$ and $`X`$. If $`n`$ is even, it gives
$`S^2Y=-4Y`$. The sine and cosine formula applied to $`S/2`$ at $`\pi`$
gives $`Q_\alpha Y=-Y`$. If $`n`$ is odd, it gives $`S^2X=-X`$, whence
$`Q_\alpha X=Y`$ and $`Q_\alpha^{-1}X=-Y`$. In each case $`DQ_\alpha=D`$
implies $`D(Y)=-D(Y)`$, so $`D(Y)=0=[D(z_\alpha),D(X)]`$.

The maximal-length comparison supplies the same bracket identity for
each maximal-length $`\alpha`$. The positive-root tangents form a basis,
so bilinearity gives the bracket identity for all pairs of vectors.
$`\square`$

**Corollary.** Retain the normalized semisimple hypotheses of the
proposition, and suppose that $`\widetilde K`$ is connected. Assume that
the lifted endpoints generate $`\widetilde M`$ and that there exists a
finite family of pairwise strongly orthogonal roots whose lifted
rotation subgroup has inclusion inducing a surjection on fundamental
groups. Every finite-dimensional irreducible pseudospherical
representation of $`\widetilde M`$ has a unique smooth irreducible
extension to $`\widetilde K`$ on its representation space of level at most
$`1/2`$.

**Proof.** The proposition gives the prescribed Lie algebra action
for every genuine pseudospherical type. The
[[node:unitary_shimura.pseudospherical_conditional_compact_extension|compact extension and uniqueness theorem]]
then applies to each genuine or nongenuine type. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalBoundedRootBracket.lean#L287) includes supplementary proofs for this entry.
