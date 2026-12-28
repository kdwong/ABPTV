---
id: unitary_shimura.abelian_covering_central_character
title: "Genuine irreducible representations of a double cover of an abelian Lie group"
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_cover_pairing
  - unitary_shimura.finite_central_character
  - unitary_shimura.smooth_locally_finite
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.OpenCentre
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCentralCharacter
  declarations:
    - Langlands.RealCoveringGroups.smooth_abelian_covering_central_character_spec
    - Langlands.RealCoveringGroups.existsUnique_smooth_genuine_central_character
    - Langlands.RealCoveringGroups.smoothCentralCharacterEquiv
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 2.2, p. 706
tags:
  - unitary-shimura
  - abptv
---

# Genuine irreducible representations of a double cover of an abelian Lie group

Let $`H`$ be an abelian Lie group with finitely many connected components. Let $`p:E\to H`$ be a central double cover with kernel $`\lbrace1,\epsilon\rbrace`$, and put $`Z=Z(E)`$. A smooth complex representation of $`E`$ is called locally finite if each vector lies in a finite-dimensional $`E`$-invariant subspace on which the action is smooth.

**Proposition.** For each smooth character $`\chi:Z\to\mathbb C^\times`$ satisfying $`\chi(\epsilon)=-1`$, there is a unique isomorphism class of irreducible smooth genuine representations $`\pi_\chi`$ with central character $`\chi`$. Every irreducible smooth locally finite genuine representation is finite-dimensional and has a unique such character. The central character induces a bijection on isomorphism classes. If $`d=\dim\pi_\chi`$, then

$$
d^2=[E:Z],\qquad \mathrm{Ind}_Z^E\chi\simeq\pi_\chi^{\oplus d}.
$$

**Proof.** For fixed $`g\in E`$, the commutator with $`g`$ descends along $`p`$ to a continuous map $`H\to\lbrace1,\epsilon\rbrace`$. It is trivial on $`H^0`$, so $`p^{-1}(H^0)\subseteq Z`$. The identity component of $`H`$ is open and has finite index. Hence $`Z`$ is open and has finite index in $`E`$.

An irreducible smooth locally finite representation is finite-dimensional because any finite-dimensional invariant subspace containing a nonzero vector is the entire space. In the case of the abelian group $`Z`$, Schur's lemma then makes every element act by a scalar, so the representation is one-dimensional. Thus the smooth genuine characters are precisely the parameters for the irreducible genuine representations of $`Z`$ in this category.

The scalar action of $`Z`$ makes the conjugation action on spaces of linear maps factor through $`E/Z`$. Averaging over $`E/Z`$ gives the equivariant projection and the intertwining dimension formula of the finite-index central character argument. These give existence, uniqueness, the dimension formula, and the decomposition of the algebraic induced representation. The central character of a finite-dimensional irreducible representation exists by Schur's lemma. Its smoothness follows by evaluating a nonzero orbit vector against a linear functional taking the value $`1`$ on that vector. Conversely, a finite-dimensional representation with smooth central character has smooth orbit maps, since on each open coset of $`Z`$ each orbit map is a fixed vector multiplied by a translate of $`\chi`$. The uniqueness of the central character and of the representation with that character gives the bijection.

An algebraically coinduced function satisfies $`f(zg)=\chi(z)f(g)`$ for all $`z\in Z`$ and $`g\in E`$. This formula makes the function smooth on each open coset. The quotient $`E/Z`$ is finite, so the coinduced space is finite-dimensional and induction agrees with coinduction. The algebraic induced decomposition therefore holds in the smooth induced representation. $`\square`$
