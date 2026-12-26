---
id: unitary_shimura.type_a_matrix_central_radical
title: Centrality of the radical of the full real matrix Lie algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_matrix_diagonal_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCentralRadical
  declarations:
  - Langlands.RealCoveringGroups.typeAMatrix_hasCentralRadical_of_lieEquiv
verification:
  alignment: pending
---

# Centrality of the radical of the full real matrix Lie algebra

**Proposition.** Every finite-dimensional real Lie algebra isomorphic
to the full matrix Lie algebra on a finite-dimensional real
coordinate space has central solvable radical.

**Proof.** Identify the Lie algebra with the full matrix algebra.
For distinct $`i,j`$, a Lie ideal containing $`E_{ij}`$ contains
$`H=E_{ii}-E_{jj}`$ by bracketing with $`E_{ji}`$. It then contains
$`E_{ji}`$ by bracketing $`H`$ with $`E_{ji}`$. Since

$$
[E_{ij},E_{ji}]=H,\qquad [H,E_{ij}]=2E_{ij},\qquad
[H,E_{ji}]=-2E_{ji},
$$

all three matrices belong to every term of the ideal's derived
series. Such an ideal is therefore not solvable.

Let $`X`$ belong to the solvable radical. For distinct $`i,j`$ put
$`Y=[E_{ii},[E_{jj},X]]`$. The formula for the bracket with a diagonal
matrix gives $`Y+[E_{ii},Y]=-2X_{ij}E_{ij}`$. If $`X_{ij}`$ were nonzero,
the radical would contain $`E_{ij}`$, contrary to solvability. Thus $`X`$
is diagonal. For distinct $`i,j`$ the bracket
$`[X,E_{ij}]=(X_{ii}-X_{jj})E_{ij}`$ belongs to the radical, so its
coefficient vanishes. All diagonal entries of $`X`$ are equal, and
the diagonal bracket formula implies that $`X`$ is central. $`\square`$
