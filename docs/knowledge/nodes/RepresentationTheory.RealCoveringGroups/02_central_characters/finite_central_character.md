---
id: unitary_shimura.finite_central_character
title: "Genuine irreducible representations of a finite central double cover"
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_cover_pairing
  - unitary_shimura.genuine_character_support
  - unitary_shimura.genuine_central_character_uniqueness
  - unitary_shimura.central_character_existence
  - unitary_shimura.induced_central_character
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.FiniteDimension
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteClassification
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterClasses
  declarations:
    - Langlands.RealCoveringGroups.centralCharacterEquiv
    - Langlands.RealCoveringGroups.centralCharacterEquiv_hasCentralCharacter
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 2.2, p. 706
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The full finite-group statement is proved and independently aligned, including uniqueness among arbitrary irreducible complex representations. The broader Lie-group case is excluded explicitly."
tags:
  - unitary-shimura
  - abptv
---

# Genuine irreducible representations of a finite central double cover

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Proposition 2.2](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 706. This is the finite-group specialization. ABPTV allows an abelian Lie group with finite component group; the present checked theorem does not assert that full Lie-group generality.

Let $`p:\widetilde H\twoheadrightarrow H`$ be a central double cover
of finite groups with $`H`$ abelian. Put $`Z=Z(\widetilde H)`$.
For every character $`\chi:Z\to\mathbb C^\times`$ with
$`\chi(\epsilon)=-1`$, there is exactly one isomorphism class of
irreducible complex representations $`\pi_\chi`$ on which each
$`z\in Z`$ acts by the scalar $`\chi(z)`$. If
$`d=\dim\pi_\chi`$, then

$$
d^2=[\widetilde H:Z],\qquad
\mathrm{Ind}_{Z}^{\widetilde H}(\chi)\simeq\pi_\chi^{\oplus d}.
$$

*Proof.* Every irreducible complex representation of a finite group is
finite-dimensional: the translates of any nonzero vector span a nonzero
invariant subspace, which is the whole representation by irreducibility,
and there are only finitely many translates.
The induced representation is nonzero and is completely reducible
by Maschke's theorem. Each irreducible constituent has central character
$`\chi`$. If $`g\notin Z`$, there is an $`h`$ with
$`hgh^{-1}=\epsilon g`$, because a nontrivial commutator lies in the
two-element kernel. The character of a genuine representation is invariant
under conjugation and changes sign under multiplication by $`\epsilon`$.
It therefore vanishes at $`g`$.
An irreducible representation with central character $`\chi`$ and
dimension $`e`$ has character $`e\chi`$ on $`Z`$ and zero elsewhere.
For two such irreducible characters with dimensions $`e_1,e_2`$, their
inner product is $`|Z|e_1e_2/|\widetilde H|>0`$, since the one-dimensional
character $`\chi`$ of a finite group has absolute value one. Character orthogonality implies
that the representations are isomorphic. Self-orthogonality gives
$`d^2=|\widetilde H|/|Z|`$. Finally the induced representation has
dimension $`[\widetilde H:Z]=d^2`$, so its multiplicity is $`d`$.
$`\square`$

**Scope.** This is the finite-group specialization of [ABPTV, Proposition 2.2](https://doi.org/10.1090/S0894-0347-06-00530-3),
p. 706, sufficient for $`\widetilde M`$. [ABPTV, Proposition 2.2](https://doi.org/10.1090/S0894-0347-06-00530-3) also treats covers
of abelian Lie groups with finite component group. That additional assertion
requires a separate reduction to a finite projective representation.

**Corollary (isomorphism classes).** Let $`S`$ be a set of characters of $`Z`$ taking the value $`-1`$ at $`\epsilon`$. Let $`P`$ be a property of finite-dimensional complex representations of $`\widetilde H`$ such that $`P(\pi)`$ holds if and only if $`\pi`$ is irreducible and has central character belonging to $`S`$. Form the full subcategory whose objects satisfy $`P`$, with the usual intertwining maps as morphisms. The map assigning a representation its central character induces a bijection from the isomorphism classes of this subcategory onto $`S`$.

**Proof.** Schur's lemma gives the unique central character of every irreducible object. An isomorphism preserves its scalar action, so the map is defined on isomorphism classes. Existence in the preceding proposition gives surjectivity. Two objects with the same central character are genuine by the condition on $`S`$, and the uniqueness assertion of the proposition gives an isomorphism between them. This proves injectivity. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/FiniteClassification.lean#L120) includes supplementary proofs for this entry.
