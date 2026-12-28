---
id: harish_chandra.reverse_pairing
title: Opposite comparison on the whole restricted dual
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.joint_graded_pairing
- harish_chandra.minimal_pairings
- harish_chandra.boundary_pairing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.ReversePairing
  declarations:
  - Langlands.HarishChandra.Jacquet.HasReversePairing
  - Langlands.HarishChandra.Jacquet.HasReversePairing.ordinary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Opposite comparison on the whole restricted dual

**Definition.** Let $`X`$ be an algebraic $`(\mathfrak g,K)`$-module. Give $`M,N\subseteq\mathfrak g`$ spanning families $`L,R`$ of their respective linear spans. Suppose $`-a,-b`$ on $`L`$ and $`a,b`$ on $`R`$ satisfy the conditions for a positive perturbation. A reverse pairing is a bilinear pairing on the locally finite completions

$$
 J_{R,b}(X^\vee)\times J_{L,-b}(X)\longrightarrow\mathbb C
$$

nondegenerate on the left, intertwining the actions of $`a,-a`$ and $`b,-b`$, respectively. We require finite dimensionality of the two ordinary spaces $`X^\vee/NX^\vee`$ and $`X/MX`$.

**Proposition.** If such families and a reverse pairing exist, every weight $`\chi`$ of $`a`$ on $`X^\vee/NX^\vee`$ gives a weight of $`-a`$ on $`X/MX`$ in $`\chi-\mathbb R_{\ge 0}`$.

**Proof.** Powers of the two radicals depend only upon their linear spans. Apply the invariance of the locally finite parts under positive perturbation and then the comparison at the boundary, with $`X^\vee`$ in the first argument. $`\square`$
