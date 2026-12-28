---
id: unitary_shimura.split_levi_fixed
title: The compact Levi fixes every split direction in its centre
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_centre
- unitary_shimura.split_face_maximum
- unitary_shimura.split_orthogonality
- harish_chandra.adjoint_density
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitLeviFixed
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.fixed
---

# The compact Levi fixes every split direction in its centre

**Theorem.** Let $`H`$ be the compact Levi group, with a Zariski
dense real subgroup mapping into the compact real form of $`K`$.
Suppose the grading is central in the Levi algebra and fixed by
$`H`$. Identify the split inclusion for the opposite chamber with
$`y\mapsto-H_y`$ in the ambient algebra. If $`y`$ vanishes on the
simple Levi roots, then $`\mathrm{Ad}(h)H_y=H_y`$ for every
$`h\in H`$.

**Proof.** By density it suffices to treat a real compact
element $`h`$. This element fixes the point of the face given by the
grading. Thus the difference of the translate of the split direction
and the original direction has zero fundamental weight coordinates.
Both vectors belong to the noncompact summand of the Cartan
decomposition. Both belong to the derived ideal since the split
element lies in the semisimple ideal and the compact action
preserves this ideal. Both centralize the whole split Cartan by
centrality in the Levi and equivariance of the Levi inclusion.
Consequently their difference vanishes by separation using the
Iwasawa decomposition. Injectivity of the Levi inclusion gives
the assertion. $`\square`$
