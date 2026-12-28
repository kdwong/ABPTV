---
id: unitary_shimura.spherical_hermitian_uniqueness
title: Uniqueness of an invariant form normalized on the spherical line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.invariant_hermitian_forms
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.SphericalHermitianUniqueness
  declarations:
  - Langlands.RealCoveringGroups.invariantHermitianForm_eq_of_spherical_normalization
  - Langlands.RealCoveringGroups.sphericalHermitianForm_pos_def_of_isUnitarizable
verification:
  alignment: pending
---

# Uniqueness of an invariant form normalized on the spherical line

**Proposition.** Let $`K`$ be a group, let $`\mathfrak g`$ be a real Lie algebra,
and let $`V`$ be a complex vector space with a semisimple representation $`\rho`$
of $`K`$ and a real Lie algebra homomorphism
$`\sigma\colon\mathfrak g\to\mathrm{End}_{\mathbb C}(V)`$.
Suppose that $`0`$ and $`V`$ are the only subspaces stable under both actions
and that $`V^K=\mathbb C v_0`$ with $`v_0\ne 0`$. Two
[[node:unitary_shimura.invariant_hermitian_forms|invariant Hermitian forms]]
on $`V`$ which agree at $`(v_0,v_0)`$ coincide.

**Proof.** Let $`h`$ be their difference. The functional
$`\ell=h(v_0,\thinspace\cdot)`$ is $`K`$-invariant. If $`\ell\ne 0`$, it is a surjection
onto the trivial representation. Semisimplicity gives a $`K`$-equivariant
section. Its value at $`1`$ belongs to $`V^K`$, whereas $`\ell`$ vanishes on
$`V^K`$. This is a contradiction. Thus $`v_0`$ belongs to the radical of $`h`$.
The identities

$$
h(\rho(k)x,y)=h(x,\rho(k^{-1})y),\qquad
h(\sigma(X)x,y)=-h(x,\sigma(X)y)
$$

show that the radical is stable under both actions. It is therefore all
of $`V`$, and $`h=0`$. $`\square`$

**Corollary.** Under the hypotheses of the proposition, suppose that $`V`$
is unitarizable and that an invariant Hermitian form $`b`$ takes a positive
value at $`(v_0,v_0)`$. Then $`b`$ is positive definite.

**Proof.** Let $`c`$ be a positive definite invariant Hermitian form.
Replace $`c`$ by $`b(v_0,v_0)c/c(v_0,v_0)`$. The scalar is positive, and the
rescaled form has the same value as $`b`$ on $`(v_0,v_0)`$. The proposition
identifies $`b`$ with the rescaled form. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/02_invariant_forms/spherical_hermitian_uniqueness.md) includes supplementary proofs for this entry.
