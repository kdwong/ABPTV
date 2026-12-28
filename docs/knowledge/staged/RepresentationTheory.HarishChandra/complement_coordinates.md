---
id: harish_chandra.complement_coordinates
title: Signed coordinates from a complementary subspace
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.negative_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.ComplementCoordinates
  declarations:
  - Langlands.HarishChandra.complement_coordinates
  - Langlands.HarishChandra.negative_coordinates_dual
---

# Signed coordinates from a complementary subspace

**Proposition.** Let $`V`$ be a complex vector space, $`U\subset V`$ a subspace and
$`(Z_j)_{j\in J}`$ a finite basis of a complement to $`U`$. There exist linear
forms $`r_j`$ characterized by the equivalence

$$
 X+\sum_j c_jZ_j\in U\quad\Longleftrightarrow\quad
 r_j(X)=c_j\quad(j\in J).
$$

If $`T_i+Z_i\in U`$ for every $`i`$, then $`r_j(T_i)=\delta_{ij}`$.

**Proof.** Decompose $`X`$ in the given direct sum and negate the coefficients
of its second component. A linear combination of the $`Z_j`$ lying in $`U`$
is zero by disjointness, so its coefficients vanish by independence.
The assertion follows from the lemma on signed coordinates. For $`X=T_i`$
the $`i`$-th unit vector satisfies the defining relation. $`\square`$
