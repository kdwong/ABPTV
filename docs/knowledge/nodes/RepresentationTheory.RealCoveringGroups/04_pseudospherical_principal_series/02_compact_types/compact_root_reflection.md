---
id: unitary_shimura.compact_root_reflection
title: Compact-root reflections in the original identity component
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_root_triple
  - unitary_shimura.long_root_compact_adjoint
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootReflection
  declarations:
    - Langlands.RealCoveringGroups.exists_identityComponent_compact_root_reflection
    - Langlands.RealCoveringGroups.exists_identityComponent_compact_root_reflection_of_fixed_range
    - Langlands.RealCoveringGroups.exists_compact_root_reflections_with_positive_functional
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact-root reflections in the original identity component

Let \(K\) be a finite-dimensional real Lie group admitting a smooth
homomorphism with finite kernel into the unit group of a complete
normed real algebra. Put \(\mathfrak u=\operatorname{Lie}(K)\).
Let \(\mathfrak t\subseteq\mathfrak u\) be a real Lie subalgebra
whose complexification \(\mathfrak a\) is a Cartan, and suppose its
generalized adjoint root spaces are ordinary weight spaces.

Fix a nonzero root \(\alpha\). Suppose that
\(H\in\mathfrak a\), \(u,v\in\mathfrak u\),
\(E=u+iv\), and \(F=-u+iv\) form a normalized root triple:
\[
[H,E]=2E,\quad[H,F]=-2F,\quad[E,F]=H\ne0,
\quad \alpha(H)=2.
\]
The vectors \(E,F\) have ordinary weights \(\alpha,-\alpha\),
respectively.

**Proposition.** There exists \(g\in K^0\) such that
\[
\operatorname{Ad}(g)X=X-\alpha(X)H\qquad(X\in\mathfrak a),
\qquad \operatorname{Ad}(g)\mathfrak a=\mathfrak a.
\]

**Proof.** Take \(g=\exp_K(\pi u)\). The path
\(t\mapsto\exp_K(tu)\) puts this element in \(K^0\).
Since \(u=(E-F)/2\), the normalized brackets give, for
\(X\in\mathfrak a\),
\[
(\operatorname{ad}u)^3X=-\operatorname{ad}u(X),\qquad
X+2(\operatorname{ad}u)^2X=X-\alpha(X)H.
\]
The actual cubic adjoint exponential formula at \(\pi\) proves the
reflection identity, first on real Cartan vectors and then by complex
linearity. Its right side belongs to \(\mathfrak a\), and
\(\alpha(H)=2\) makes this map an involution. Thus its image is
exactly \(\mathfrak a\). \(\square\)

**Corollary.** Under the original semisimple fixed-Cartan hypotheses of
the normalized compact-root triple theorem, each compact Lie algebra
root has such a representative in the original identity component.
The same constructed coroot \(H\) has the positive pairing identity
with the actual ambient Killing pullback supplied by that theorem.

**Proof.** Apply the normalized triple theorem to each original compact
root and then apply the proposition to those same root vectors and
the original finite-kernel realization. \(\square\)

**Corollary (Common positive functional).** Under the same original
fixed-Cartan hypotheses, let \((\alpha_j)_{j\in J}\) be a family of
compact roots. Suppose \(H_0\in\mathfrak t_{\mathbb C}\) satisfies
\(\operatorname{Re}\alpha_j(H_0)>0\) for every \(j\in J\).
The coroots and original reflection representatives can be chosen
simultaneously, together with one real linear functional \(q\), so
that \(q(H_{\alpha_j})>0\) for every \(j\in J\).

**Proof.** Let \(B\) be the actual ambient Killing pullback and put
\(q(X)=\operatorname{Re}B_{\mathbb C}(H_0,X)\). The preceding
corollary supplies \(s_j>0\) with
\(B_{\mathbb C}(X,H_{\alpha_j})=s_j\alpha_j(X)\). Therefore
\[
q(H_{\alpha_j})=s_j\operatorname{Re}\alpha_j(H_0)>0.
\]
The reflection identities and normalizer equalities are those of the
same chosen coroots and group elements. \(\square\)
