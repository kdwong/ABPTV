---
id: harish_chandra.refined_bounds
title: Ordinary bounds from scalarity of covariant traces
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.refined_coordinates
- harish_chandra.central_matrix
- harish_chandra.covariant_blocks
- harish_chandra.bounded_by_traces
- harish_chandra.joint_diagonal
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.RefinedBounds
  declarations:
  - Langlands.HarishChandra.Osborne.IsRegularRefinement.bounded
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary bounds from scalarity of covariant traces

**Theorem.** Let $`V`$ be an admissible algebraic module for a reductive Harish-Chandra pair. Assume an infinitesimal Iwasawa decomposition with a regular refinement of its integral grading. If all positive trace powers of covariant matrices act by scalars, then the real parts of all ordinary exponents of all submodules of $`V`$ are uniformly bounded.

**Proof.** The centralizer of the refining element acts by commuting semisimple adjoint operators, so it has a joint eigenbasis on $`\mathfrak g`$. Adjoin to the corresponding derived matrix a diagonal block for the finite compact-stable spanning set of the centre. The result satisfies the trace, spanning and commutation hypotheses of the theorem on bounds by traces. $`\square`$
