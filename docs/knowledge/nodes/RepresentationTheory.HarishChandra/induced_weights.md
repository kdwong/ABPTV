---
id: harish_chandra.induced_weights
title: Ordinary weights on a grading line of parabolic inductions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ordinary_weight
- harish_chandra.grading_line
- harish_chandra.derived_centre
- harish_chandra.evaluation_cartan
- harish_chandra.split_list
- harish_chandra.compact_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.InducedWeights
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.induced_weights_on
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.induced_weights
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary weights on a grading line of parabolic inductions

**Theorem.** Suppose normalized induction is taken on a grading line from an irreducible admissible Levi module whose minimal coinvariants are nonzero. Suppose a Cartan refinement has Cartan and positive algebra in the parabolic. Assume the ambient algebra and compact group satisfy the conditions on the derived algebra in the scalar centre lemma. Assume finite generation over the minimal nilradical at every parameter. For every uncountable set of parameters there is an uncountable subset of nonzero parameters on which all ordinary split weights belong to one finite affine list. Each occurring entry occurs uncountably often. Its slope is obtained by restriction of a complex Weyl translate of the inducing slope which vanishes on the compact part of the Cartan.

**Proof.** Evaluation supplies one affine Cartan weight for the whole family. From the given uncountable set exclude zero and the countable set on which the induction is reducible. Admissibility follows from compact reciprocity, so the derived enveloping centre acts by scalars on the remaining fibres. The compact realization is countably spanned. Apply the finite list theorem and forget the restriction on the set of parameters when asserting uncountable occurrence of each retained entry. $`\square`$
