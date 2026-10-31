---
id: unitary_shimura.genuine_character_support
title: "The character of a genuine representation vanishes outside the center"
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_cover_pairing
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuineCharacter
  declarations:
    - Langlands.RealCoveringGroups.character_eq_zero_of_not_mem_center
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Are group finiteness and irreducibility unnecessary for character vanishing?"
  verdict: "Yes. The checked theorem requires only an algebraic double cover of an abelian group and a genuine finite-dimensional complex representation."
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: "Proof of Proposition 2.2, first paragraph, p. 706"
tags:
  - unitary-shimura
  - abptv
---

# The character of a genuine representation vanishes outside the center

Let \(p:E\twoheadrightarrow G\) be a central double cover with
\(\ker p=\{1,\epsilon\}\), and suppose that \(G\) is abelian.
Let \(V\) be a finite-dimensional complex vector space and let
\(\rho:E\to\operatorname{GL}(V)\) be genuine, meaning that
\(\rho(\epsilon)=-\operatorname{id}_V\). Define its character by
\(\theta_\rho(g)=\operatorname{tr}(\rho(g))\).
Then \(\theta_\rho(g)=0\) for every \(g\notin Z(E)\).
Neither finiteness of \(E\) nor irreducibility of \(\rho\) is required.

**Proof.** If \(g\notin Z(E)\), choose \(h\in E\) such that
\(hg\ne gh\). Since \(G\) is abelian, \(hgh^{-1}\) and \(g\)
have the same image under \(p\). The two-element kernel therefore gives
\(hgh^{-1}=g\) or \(hgh^{-1}=\epsilon g\). The first equality would
imply \(hg=gh\), so the second holds. Invariance of trace under conjugacy
and genuineness give
\[
\theta_\rho(g)=\theta_\rho(hgh^{-1})
=\theta_\rho(\epsilon g)=-\theta_\rho(g).
\]
It follows that \(2\theta_\rho(g)=0\), and hence
\(\theta_\rho(g)=0\). \(\square\)
