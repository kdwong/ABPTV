---
id: harish_chandra.simple_image
title: The simple image of a homomorphism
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
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.SimpleImage
  declarations:
  - Langlands.HarishChandra.ker_eq_of_simple_quotient
  - Langlands.HarishChandra.irreducible_range
  - Langlands.HarishChandra.equiv_range_of_simple_quotient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The simple image of a homomorphism

**Theorem.** Suppose \(T:V\to W\) is a homomorphism of complex
representations of a monoid and that its kernel is the greatest proper
subrepresentation of \(V\). Then its image is irreducible. Every surjective
homomorphism \(q:V\to Z\) with irreducible target has kernel \(\ker T\).
There is a unique equivariant isomorphism \(Z\to\operatorname{im}T\)
sending \(qv\) to \(Tv\). In particular this applies to all the
simultaneous actions of an algebraic pair.

**Proof.** The image is nonzero. The inverse image of any proper
subrepresentation of the image is proper and therefore contained
in \(\ker T\). It follows that the subrepresentation is zero.
For an irreducible quotient the kernel of \(q\) is maximal, so it is
equal to \(\ker T\). The first isomorphism theorem gives the asserted
map. Surjectivity of \(q\) proves uniqueness and reduces equivariance
to that of \(q\) and \(T\). \(\square\)
