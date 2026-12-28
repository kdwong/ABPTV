---
id: harish_chandra.hermitian_dual
title: An invariant form identifies a simple module with its conjugate contragredient
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hermitian_finite_dual
- harish_chandra.dual_simplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDual
  declarations:
  - Langlands.HarishChandra.contragredient_of_sesquilinear
---

# An invariant form identifies a simple module with its conjugate contragredient

**Proposition.** Let $`(\rho,d)`$ be a simple admissible module, and let $`B`$ be a nonzero sesquilinear form, conjugate linear in its first variable, invariant under a Zariski dense subgroup of $`K`$. Suppose the operators $`d(X)`$ for $`X`$ in a complex spanning set of the Lie algebra are skew adjoint for $`B`$. Then the conjugate-linear map $`T:V\to V^\vee`$ given by $`Tv=B(v,-)`$ is surjective, and $`T d(X)=d^\vee(X)T`$ for each such $`X`$.

**Proof.** The preceding proposition gives the map and compact stability of its range. Skew adjointness gives the indicated identities and hence stability of the range under the entire Lie algebra. This range is nonzero, so simplicity of the admissible contragredient implies surjectivity. $`\square`$
