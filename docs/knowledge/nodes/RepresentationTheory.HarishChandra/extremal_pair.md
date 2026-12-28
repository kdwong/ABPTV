---
id: harish_chandra.extremal_pair
title: A finite-dimensional vector and covector for the determinant weight
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.iwasawa_expansion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.ExtremalPair
  declarations:
  - Langlands.HarishChandra.Jacquet.ExtremalPair
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A finite-dimensional vector and covector for the determinant weight

**Definition.** Choose a finite-dimensional algebraic $`(\mathfrak g,K)`$-module $`W`$ with $`w\in W`$ and $`l\in W^*`$ satisfying $`l(w)=1`$. Require $`l`$ to vanish on $`NW`$ and to be a simultaneous eigenform of the $`H_i`$, of weight $`\eta`$ with $`\mathrm{Re}\eta_i>0`$. Require $`a`$ to have the same eigenvalue on $`w`$ and on $`l`$ by precomposition, and require each $`X_j`$ to preserve the line $`\mathbb Cw`$.
