---
id: unitary_shimura.central_cover_pairing
title: "The commutator pairing of a double cover of an abelian group"
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CommutatorPairing
  declarations:
    - Langlands.RealCoveringGroups.commutator_eq_of_proj_eq
    - Langlands.RealCoveringGroups.commutatorPairing
    - Langlands.RealCoveringGroups.commutatorPairing_apply_proj
    - Langlands.RealCoveringGroups.commutatorPairing_mul_left
    - Langlands.RealCoveringGroups.commutatorPairing_mul_right
    - Langlands.RealCoveringGroups.commutatorRadical
    - Langlands.RealCoveringGroups.map_center_eq_commutatorRadical
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Paragraph preceding equation (2.3), and equation (2.3), p. 706
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The full Lean specification has been independently reviewed against all clauses, with no additional finiteness or topological assumptions."
tags:
  - unitary-shimura
  - abptv
---

# The commutator pairing of a double cover of an abelian group

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Paragraph preceding equation (2.3), and equation (2.3), p. 706. The paper defines the commutator using arbitrary lifts and identifies the inverse image of its radical with the center. This entry makes the lift-independence and pairing identities explicit.

Let $`p:\widetilde H\twoheadrightarrow H`$ be a surjective group
homomorphism with central kernel $`C=\lbrace1,\epsilon\rbrace`$ of order two,
and suppose $`H`$ is abelian. For $`x,y\in H`$, choose lifts
$`\widetilde x,\widetilde y`$, and put

$$
b(x,y)=[\widetilde x,\widetilde y]
=\widetilde x\widetilde y\widetilde x^{-1}\widetilde y^{-1}\in C.
$$

This expression is independent of the lifts. It is multiplicative in each
argument and alternating, meaning $`b(x,x)=1`$ for all $`x\in H`$.
Its radical, defined by
$`\mathrm{rad}(b)=\lbrace x:b(x,y)=1\text{ for all }y\in H\rbrace`$, satisfies

$$
p(Z(\widetilde H))=\mathrm{rad}(b).
$$

No finiteness or topological assumption is required.

*Proof.* The commutator belongs to the kernel because its image in the
abelian quotient is the identity. Replacing a lift by its product with a
central element of $`C`$ does not change the commutator. All commutators
of $`\widetilde H`$ are central, so the usual commutator identities give
$`[uv,w]=[u,w][v,w]`$ and $`[u,vw]=[u,v][u,w]`$.
They establish multiplicativity; $`[u,u]=1`$ establishes alternation.
A lift of $`x`$ belongs to $`Z(\widetilde H)`$ exactly when it commutes
with every lift of every $`y\in H`$. Surjectivity identifies this condition
with the defining condition for the radical. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/02_central_characters/central_cover_pairing.md) includes supplementary proofs for this entry.
