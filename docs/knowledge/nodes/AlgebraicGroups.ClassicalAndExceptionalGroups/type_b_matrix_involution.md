---
id: classical_and_exceptional_groups.type_b_matrix_involution
title: The involution on the split odd orthogonal algebra
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.type_b_matrix_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixInvolution
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.typeBMatrixInvolution_apply_diagonal
  - Langlands.ClassicalAndExceptionalGroups.typeBMatrixFaithfulLieHom_involution
verification:
  alignment: pending
---

# The involution on the split odd orthogonal algebra

**Proposition.** In the realization of the
[[node:classical_and_exceptional_groups.type_b_matrix_cartan|split odd orthogonal algebra]],
let $`p^*`$ denote the index opposite to $`p`$ and let $`s_p`$ be the value of the
defining form on the pair of basis vectors with indices $`p,p^*`$. The map
$`\theta(X)_{pq}=X_{p^*q^*}`$ is an involutive Lie automorphism. It negates
the diagonal Cartan, and there is a faithful real matrix representation
$`\rho`$ in which $`\rho(\theta X)=-\rho(X)^{\mathsf T}`$.

**Proof.** Simultaneous permutation of rows and columns preserves matrix
multiplication and preserves the defining skew-adjoint equation because
$`s_p=s_{p^*}`$. The permutation squares to the identity. It exchanges the
diagonal entries $`h_i`$ and $`-h_i`$ and fixes the zero entry.

Put $`u_p=\sqrt{s_p}`$ and $`\rho(X)_{pq}=u_p X_{pq}/u_q`$. The factors for each
intermediate index cancel in matrix multiplication, so this change of
basis is a faithful Lie representation. The skew-adjoint equation reads
$`s_pX_{p^*q^*}=-s_qX_{qp}`$. Dividing by $`u_pu_q`$ gives the asserted
negative transpose. $`\square`$
