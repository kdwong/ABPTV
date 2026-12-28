---
id: harish_chandra.osborne_iwasawa
title: Osborne's lemma for an infinitesimal Iwasawa decomposition
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.good_filtration
- harish_chandra.osborne_orthogonal
- harish_chandra.joint_diagonal
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneIwasawa
  declarations:
  - Langlands.HarishChandra.Osborne.good_iwasawa
  - Langlands.HarishChandra.Osborne.finite_iwasawa
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Osborne's lemma for an infinitesimal Iwasawa decomposition

**Theorem.** Let $`V`$ be a Harish-Chandra module for a reductive algebraic pair. Suppose

$$
 \mathfrak g=i(\mathfrak u)+\mathfrak k+\mathfrak a,
$$

where $`\mathfrak a`$ is abelian, consists of adjoint-semisimple elements, and is Killing orthogonal to $`i(\mathfrak u)+\mathfrak k`$. Suppose the centre of $`\mathfrak g`$ is contained in $`L=i(\mathfrak u)+\mathfrak k+\mathfrak g^K`$. Then there is a finite-dimensional generating space $`W`$ and a degree $`N`$ such that $`F_N=R_N`$ as in [[node:harish_chandra.good_filtration|the associated graded condition]]. In particular $`V`$ is finitely generated over $`U(\mathfrak u)`$.

**Proof.** The radical of the Killing form is contained in the solvable radical, which is the centre by reductivity. Take a common eigenbasis for the adjoint actions of elements of $`\mathfrak a`$. For $`X`$ orthogonal to $`L`$ write $`X=Y+A`$ with $`Y\in i(\mathfrak u)+\mathfrak k`$ and $`A\in\mathfrak a`$. Then $`Y`$ is orthogonal to $`i(\mathfrak u)+\mathfrak k`$ by subtraction and to $`\mathfrak a`$ by symmetry. Thus $`Y`$ is central. It follows that $`\mathrm{ad}X=\mathrm{ad}A`$ is diagonal in the fixed basis. Apply the Killing orthogonal criterion. $`\square`$
