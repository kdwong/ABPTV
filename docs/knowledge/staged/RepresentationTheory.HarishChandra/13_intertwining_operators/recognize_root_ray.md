---
id: unitary_shimura.recognize_root_ray
title: Recognition of a positive root ray by its zero hyperplane
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_perturbation
- unitary_shimura.restricted_interior
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RecognizeRootRay
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.recognize_root_ray
---

# Recognition of a positive root ray by its zero hyperplane

**Lemma.** Let $`f`$ be a real linear functional on the space of
split directions. Suppose $`f(x)\ne0`$ whenever $`x`$ is nonzero on all
roots, and $`f(\delta)>0`$ for an interior $`\delta`$. Then there are a
positive root $`\alpha`$ and $`c>0`$ such that $`f(x)=c\thinspace x(\alpha)`$ for
all $`x`$.

**Proof.** The kernel of $`f`$ is covered by the finitely many root
hyperplanes. A vector space over an infinite field is never a finite
union of proper linear subspaces. Therefore some root vanishes
identically on $`\ker f`$. Replace the root by its negative if necessary
so it is positive. For any $`x`$ apply its vanishing to
$`f(\delta)x-f(x)\delta`$. This gives the assertion with
$`c=f(\delta)/\delta(\alpha)>0`$. $`\square`$
