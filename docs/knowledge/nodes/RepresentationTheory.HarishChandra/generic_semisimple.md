---
id: harish_chandra.generic_semisimple
title: A semisimple spectral direction for generic irreducibility
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_induction
- harish_chandra.killing_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericSemisimple
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.generic_semisimple
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A semisimple spectral direction for generic irreducibility

Let $`a`$ centralize the Levi algebra and let its adjoint action be
semisimple. Assume the Killing form paired with $`a`$ extends the
direction of the spectral line by zero on the compact algebra and
the nilradical. Suppose that the centered compact orbit coordinates
generate the regular functions on $`H\backslash K`$.

**Theorem.** For an irreducible admissible inducing module and a
common compact realization of normalized induction, all members on the line except possibly a countable
set are irreducible.

**Proof.** The ambient Lie algebra is assumed reductive. Hence
each centered Levi coordinate belongs to the square of the
augmentation ideal by quadratic vanishing for the Killing form.
Apply the criterion for generic irreducibility from the compact
orbit. $`\square`$
