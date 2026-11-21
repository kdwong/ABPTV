---
id: unitary_shimura.spherical_hermitian_uniqueness
title: Uniqueness of an invariant form normalized on the spherical line
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.hermitian_quotient
- unitary_shimura.linear_pseudospherical_criteria
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalHermitianUniqueness
  declarations:
  - Langlands.RealCoveringGroups.invariantHermitianForm_eq_of_spherical_normalization
  - Langlands.RealCoveringGroups.sphericalHermitianForm_invariant_of_fixed_vector
  - Langlands.RealCoveringGroups.isInvariantHermitianForm_of_normal_spherical_restriction
  - Langlands.RealCoveringGroups.sphericalHermitianForm_pos_def_of_isUnitarizable
verification:
  alignment: pending
---

# Uniqueness of an invariant form normalized on the spherical line

**Proposition.** Let $K$ be a compact Lie group and let $V$ be a complex
vector space with a smooth, locally finite action of $K$ and an action of
a real Lie algebra $\mathfrak g$. Suppose that the only subspaces
stable under both actions are $0$ and $V$, and that
$V^K=\mathbb C v_0$ for a nonzero vector $v_0$.
If two invariant Hermitian forms agree on $(v_0,v_0)$, then they
coincide on $V$.

**Proof.** Let $b$ be their difference. The linear functional
$b(v_0,\,\cdot)$ is $K$-invariant. For any $w\in V$, average the orbit
of $w$ in a finite-dimensional smooth $K$-subrepresentation containing
$w$. The average lies in $\mathbb C v_0$ and has the same value under
every $K$-invariant linear functional as $w$. Since $b(v_0,v_0)=0$,
it follows that $b(v_0,w)=0$. The radical of $b$ therefore contains
$v_0$. Invariance makes the radical stable under both actions, so
joint irreducibility implies that it is all of $V$. $\square$

**Corollary.** Under the hypotheses of the proposition, let $T$ be a
complex linear endomorphism fixing $v_0$. Suppose that for each operator
$A$ from the compact action there is another operator $A'$ from that
action with $TA=A'T$, and that the same property holds for the Lie
algebra action. Then every invariant Hermitian form $b$ satisfies
$b(Tx,Ty)=b(x,y)$ for all $x,y\in V$.

**Proof.** The form $(x,y)\mapsto b(Tx,Ty)$ is invariant under each
action by the stated identities. It agrees with $b$ on $(v_0,v_0)$,
so the proposition applies. $\square$

**Corollary.** Let $H$ be a compact Lie group and a normal subgroup
of a group $K$. Let $V$ be a complex representation of $K$ and let a
real Lie algebra $\mathfrak g$ act on $V$. Assume the hypotheses of
the proposition for the restricted $H$-action. Suppose that $K$ fixes
the generator $v_0$ and that for every $k\in K$, conjugation by its
action on $V$ maps the image of $\mathfrak g$ into itself in the algebra of
endomorphisms of $V$. Then every Hermitian form invariant under $H$
and $\mathfrak g$ is invariant under $K$ and $\mathfrak g$.

**Proof.** For any $k\in K$, take $T$ to be its action on $V$. The
normality of $H$ provides the compact intertwining identities and the
conjugation hypothesis provides the infinitesimal ones. Since $T$ fixes
$v_0$, the preceding corollary gives invariance under $T$. $\square$

**Corollary.** Under the hypotheses of the proposition, suppose that $V$
is unitarizable and that an invariant Hermitian form $b$ takes a positive
value at $(v_0,v_0)$. Then $b$ is positive definite.

**Proof.** Let $c$ be a positive definite invariant Hermitian form.
Replace $c$ by $b(v_0,v_0)c/c(v_0,v_0)$. The scalar is positive, and the
rescaled form has the same value as $b$ on $(v_0,v_0)$. The proposition
identifies $b$ with the rescaled form. $\square$
