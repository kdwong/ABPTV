---
id: unitary_shimura.presentation_chamber
title: Construction of every simple wall of a Cartan presentation
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_presentation
- unitary_shimura.cartan_chamber
- unitary_shimura.chamber_involution
- unitary_shimura.chamber_regular
- unitary_shimura.minimal_positive_space
- unitary_shimura.minimal_relative_weights
- unitary_shimura.presentation_reflections
- unitary_shimura.minimal_wall_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PresentationChamber
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.chamber
---

# Construction of every simple wall of a Cartan presentation

**Theorem.** Let $`C`$ be a Cartan presentation with
$`\mathfrak g`$ reductive. Write $`D(v)=eH_0(v,0)`$.
Assume that some interior split direction acts on the given
minimal radical with strictly positive eigenvalues.
Let $`U`$ be a compact real form with tangent generators spanning
$`\mathfrak k`$. Suppose $`\theta`$ is a complex Lie involution
fixing $`\mathfrak k`$ pointwise and negating $`D`$.
Assume a conjugate-linear Lie involution fixes these generators
and every $`\mathrm{Ad}(u)D(v)`$ for $`u\in U`$.

There exists a Cartan chamber with underlying presentation
exactly $`C`$. Thus all simple wall Levis can be supplied
simultaneously, with one initial half trace.

**Proof.** The split coordinates are real linear, their image
is abelian, and they belong to the derived ideal by the
semisimple inclusion. The regular centralizer theorem for
the noncompact summand gives both $`\mathfrak g^\theta=\mathfrak k`$
and the required maximality of the split summand.
The positive restricted roots index all nonzero weight lines
by [[node:unitary_shimura.minimal_relative_weights]].
The initial radical is the whole positive subspace by
[[node:unitary_shimura.minimal_positive_space]].
The simple reflection lemma supplies the sign conditions and
occurrence of the simple roots. The representatives are part
of the Cartan presentation. Apply
[[node:unitary_shimura.minimal_wall_family|the common minimal parabolic theorem]]
and use complex linearity to identify both real and imaginary
coordinates with the original ones. Adjoin the resulting half
trace and wall Levis, retaining all the initial choices.
$`\square`$
