---
id: harish_chandra.pair_induction
title: Algebraic induction and Frobenius reciprocity
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.PairInduction
  declarations:
  - Langlands.HarishChandra.PairInduction.evaluation
  - Langlands.HarishChandra.PairInduction.evaluation_translate
  - Langlands.HarishChandra.PairInduction.eq_zero_of_evaluation
  - Langlands.HarishChandra.PairInduction.lift
  - Langlands.HarishChandra.PairInduction.evaluation_lift
  - Langlands.HarishChandra.PairInduction.space
  - Langlands.HarishChandra.PairInduction.induced
  - Langlands.HarishChandra.PairInduction.frobenius
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic induction and Frobenius reciprocity

**Definition.** Let \((\mathfrak p,H)\to(\mathfrak g,K)\) be a morphism of
Harish-Chandra pairs. The algebraically induced module \(I(E)\) of a
\((\mathfrak p,H)\)-module \(E\) is the value at \(E\) of the right adjoint
to restriction. For ordinary normalized parabolic induction, the action
on \(E\) includes inflation from the Levi and the half trace of the
adjoint action on the nilradical.

**Proposition.** Write \(B\) and \(D\) for the free monoids on
\(H\sqcup\mathfrak p\) and \(K\sqcup\mathfrak g\), respectively, and
\(j:B\to D\) for the induced homomorphism. In the space of functions
\(f:D\to E\) satisfying \(f(j(b)d)=b f(d)\), take the subspace on which
all right translates satisfy the relations of the ambient pair, including
rationality and the differential relation. The resulting representation is
an algebraic pair module. For every algebraic pair module \(V\), evaluation
at \(1\) induces a linear isomorphism
\[
 \operatorname{Hom}_{\mathfrak g,K}(V,I(E))
 \simeq\operatorname{Hom}_{\mathfrak p,H}(V,E).
\]
In particular this construction realizes the right adjoint. No finiteness
condition is imposed on \(E\).

**Proof.** The stated subspace is stable by associativity. The relations
descend to the restricted action by a linear retraction of the inclusion.
Given a morphism \(b:V\to E\) of the smaller pair, the map
\(v\mapsto[d\mapsto b(dv)]\) intertwines right translation. Each of its
values and all translates satisfy the ambient relations since these hold
in \(V\) and are preserved by equivariant linear maps. Evaluation at
\(1\) recovers \(b\). Conversely equivariance recovers every value from
the value at \(1\). Both constructions commute with precomposition and
postcomposition. \(\square\)
