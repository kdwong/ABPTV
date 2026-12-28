---
id: harish_chandra.joint_chains
title: Chain conditions from finite generation and restricted duality
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.serre
- harish_chandra.dual_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.JointChains
  declarations:
  - Langlands.HarishChandra.joint_noetherian
  - Langlands.HarishChandra.joint_artinian
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Chain conditions from finite generation and restricted duality

**Proposition.** Suppose $`\mathfrak g`$ is finite dimensional. A representation of the joint action which is finitely generated over $`U(\mathfrak g)`$ satisfies the ascending chain condition on joint submodules. An algebraic $`(\mathfrak g,K)`$-module whose restricted dual is finitely generated over $`U(\mathfrak g)`$ satisfies the descending chain condition on joint submodules.

**Proof.** Each joint submodule is a $`U(\mathfrak g)`$-submodule. Apply the Noetherian theorem for $`U(\mathfrak g)`$. For the second statement take the annihilator in the restricted dual. It is a joint submodule, and a proper inclusion yields a strict reverse inclusion since restricted dual forms separate each vector outside the smaller space. $`\square`$
