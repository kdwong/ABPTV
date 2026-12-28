---
id: unitary_shimura.complex_walls
title: The complexified relative wall forms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.relative_walls
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ComplexWalls
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.complexWall
  - Langlands.RealCoveringGroups.StandardIntegral.complexWall_tmul
  - Langlands.RealCoveringGroups.StandardIntegral.complexWall_injective
  - Langlands.RealCoveringGroups.StandardIntegral.complexWall_one
  - Langlands.RealCoveringGroups.StandardIntegral.wall_extension
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The complexified relative wall forms

**Definition.** For $`L`$ the real Levi parameter space, complexify a real form $`\ell`$ by $`\ell_{\mathbb C}(z\otimes y)=z\ell(y)`$.

**Lemma.** The normalized relative wall forms remain distinct upon complexification and take value one on $`1\otimes\xi`$. More generally, suppose that $`j:L\to\Omega`$ and that complex-linear forms on $`\Omega`$ restrict along $`j`$ to the given normalized real forms. Then the complex forms remain distinct and have value one on $`j(\xi)`$.

**Proof.** Extend scalars and use the canonical isomorphism $`\mathbb C\otimes_{\mathbb R}\mathbb R\simeq\mathbb C`$. Evaluation on $`1\otimes y`$, or on $`j(y)`$, recovers the original forms, including their values at $`\xi`$. $`\square`$
