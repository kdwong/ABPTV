---
id: unitary_shimura.complex_split_coordinates
title: Linearity of the split inclusion from restriction of simple roots
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_transport
- unitary_shimura.restricted_simple_expansion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexSplitCoordinates
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.complex_split_coordinates
---

# Linearity of the split inclusion from restriction of simple roots

**Lemma.** Let $`X`$ be a real vector space and $`\mathfrak t`$
a complex Cartan subalgebra of a semisimple Lie algebra.
Let $`Z:X^*\times X^*\to\mathfrak t`$ be a map such that for
each complex simple root $`\beta`$ there is $`v_\beta\in X`$
with

$$
 \beta(Z(y,z))=y(v_\beta)+\mathrm i z(v_\beta)
 \qquad(y,z\in X^*).
$$

Then $`y\mapsto Z(y,0)`$ is real linear and
$`Z(y,z)=Z(y,0)+\mathrm i Z(z,0)`$. Every root is real on
$`Z(y,0)`$.

**Proof.** All three vector identities for addition,
scalar multiplication and complex extension hold after
evaluation by each simple root. They therefore hold
in $`\mathfrak t`$, since the simple roots form a basis
of its dual. Reality on simple roots implies reality on
every root. $`\square`$
