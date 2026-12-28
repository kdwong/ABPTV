---
id: harish_chandra.lift_compact_basis
title: Lifting and rescaling real compact directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.change_compact_directions
- harish_chandra.regular_frame_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.LiftCompactBasis
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.lift_compact_basis
  - Langlands.HarishChandra.Jacquet.CompactRealForm.scaled_orthogonal
---

# Lifting and rescaling real compact directions

**Lemma.** Let $`M`$ be a compact real form with directions $`z_j`$ in the Lie algebra of $`K`$. Write $`\iota`$ for the compact embedding into $`\mathfrak g`$. Suppose that the vectors $`Z_i`$ span the same real subspace as the $`\iota z_j`$. Then there are directions $`u_i`$ with $`\iota u_i=Z_i`$, and for every $`t>0`$ one obtains a compact real form with directions $`tu_i`$. If the compact action on $`Z_i`$ is given by complex orthogonal matrices, the same matrices describe the action on $`\iota(tu_i)`$.

**Proof.** Lift the $`Z_i`$ through the real restriction of $`\iota`$. By injectivity the $`u_i`$ span the same real subspace as the $`z_j`$. This is unchanged upon multiplication by $`t>0`$. Apply the change of directions theorem. The final assertion follows from linearity. $`\square`$
