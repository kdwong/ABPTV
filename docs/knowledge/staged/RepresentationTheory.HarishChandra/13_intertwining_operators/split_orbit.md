---
id: unitary_shimura.split_orbit
title: Compact conjugacy on the real split Cartan subspace
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.inner_dominant_cartan
- unitary_shimura.regular_to_interior
- unitary_shimura.ambient_representatives
- unitary_shimura.chamber_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitOrbit
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.dominant_conjugates
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.split_orbit
---

# Compact conjugacy on the real split Cartan subspace

**Proposition.** Write $`H(x)`$ for the embedded split element of
a real direction $`x`$ in a Cartan chamber. If $`H(x)`$ and $`H(y)`$
are conjugate by $`K`$ and $`x,y`$ are in the same closed positive
chamber, then $`x=y`$. In general, there exists an element $`w`$ of the
restricted Weyl group with $`y=x\circ w`$.

**Proof.** Choose a compatible absolute base. Each absolute simple
root is zero or nonnegative on the closed restricted chamber. On the
semisimple ideal the compact conjugation is inner. The uniqueness
theorem for the absolute chamber gives equality of the absolute Cartan
elements. Each restricted simple root occurs as an absolute root
restriction and the restricted simple roots form a basis. Thus $`x=y`$.

For arbitrary $`x,y`$ choose $`u,v`$ carrying them into the closed
positive chamber. Representatives in $`K`$ show that the translated
elements remain conjugate. The first assertion gives
$`x\circ u=y\circ v`$, whence $`y=x\circ(uv^{-1})`$. $`\square`$
