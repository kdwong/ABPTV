---
id: harish_chandra.cartan_orbit
title: Cartan weights of ordinary forms with scalar centre
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.infinitesimal_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.CartanOrbit
  declarations:
  - Langlands.HarishChandra.Jacquet.cartan_orbit
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Cartan weights of ordinary forms with scalar centre

**Proposition.** Let $`\mathfrak s`$ be a finite-dimensional complex semisimple Lie algebra, $`\mathfrak t`$ a Cartan subalgebra, and $`\mathfrak n^+`$ the sum of the root spaces positive for the real part of a regular grading. Write $`\rho`$ for the corresponding half sum of positive roots. Let $`V`$ be an $`\mathfrak s`$-module on which the centre of $`U(\mathfrak s)`$ acts by scalars. Suppose $`f,f'`$ are nonzero linear forms annihilating $`\mathfrak n^+V`$ and satisfying $`f(Xv)=\lambda(X)f(v)`$ and $`f'(Xv)=\lambda'(X)f'(v)`$ for $`X\in\mathfrak t`$. Then $`\lambda-\rho=w(\lambda'-\rho)`$ for an element $`w`$ of the complex Weyl group.

**Proof.** Write $`p`$ for the opposite Harish–Chandra projection. For every central $`z`$ the difference $`z-p(z)`$ belongs to $`\mathfrak n^+ U(\mathfrak s)`$. Evaluation by $`f`$ and $`f'`$ gives the common scalar by evaluating $`p(z)`$ at $`\lambda`$ and $`\lambda'`$ respectively. The shifted projection has image the Weyl invariants, which separate Weyl orbits. $`\square`$
