---
id: harish_chandra.lifted_grading
title: Lifting a homogeneous spanning family through a Lie homomorphism
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.spanning_grading
- harish_chandra.iwasawa_grading
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LiftedGrading
  declarations:
  - Langlands.HarishChandra.Jacquet.lifted_grading
  - Langlands.HarishChandra.Jacquet.height_directions
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Lifting a homogeneous spanning family through a Lie homomorphism

**Lemma.** Let $`i:\mathfrak u\to\mathfrak g`$ be a Lie algebra
homomorphism with finite-dimensional domain. Suppose its image is
spanned by eigenvectors of $`\mathrm{ad}A`$ with real eigenvalues
at least $`c`$. There exist a spanning subset $`R`$ of $`\mathfrak u`$
and a finite set $`S\subset[c,\infty)`$ such that each $`Y\in R`$
admits $`s\in S`$ satisfying

$$
 [\sigma_z(A),\sigma_z(iY)]=s\sigma_z(iY)
$$

for every member of any family of Lie algebra representations
$`\sigma_z`$ of $`\mathfrak g`$. For an Iwasawa height one may take
$`c=1`$.

**Proof.** The preimages of the given homogeneous vectors together
with $`\ker i`$ span the domain. Choose a finite spanning subset.
Assign weight $`c`$ to vectors in the kernel and the corresponding
eigenvalue to each other member. Apply the representation to the
bracket identity. The Iwasawa height has positive integral weights
on its prescribed generating vectors. $`\square`$
