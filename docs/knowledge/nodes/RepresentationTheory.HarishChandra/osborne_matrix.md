---
id: harish_chandra.osborne_matrix
title: The action of powers of matrices of Lie algebra elements
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_piece_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneMatrix
  declarations:
  - Langlands.HarishChandra.Osborne.matrix_piece
  - Langlands.HarishChandra.Osborne.trace_piece
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The action of powers of matrices of Lie algebra elements

**Lemma.** Let $`A=(a_{ij})`$ be a square matrix of elements of $`\mathfrak g`$ with finite index set. Let $`D=(\sigma(a_{ij}))`$ and $`M=(s(a_{ij}))`$. Then for $`v\in W`$, every entry of $`D^n`$ takes $`v`$ into $`F_n`$ and

$$
 \iota_n((D^n)_{ij}v)=(M^n)_{ij}\thinspace\iota_0(v).
$$

In particular if $`n>0`$, $`M`$ is diagonal, and $`\mathrm{tr}(D^n)W\subseteq W`$, then $`\sum_i s(a_{ii})^n`$ kills $`\iota_0(W)`$.

**Proof.** For $`n=0`$ the statement is the identity matrix formula. For the induction step expand $`(D^{n+1})_{ij}`$ using $`D D^n`$ and use the single degree formula on each summand. On summing the diagonal entries one obtains $`\iota_n(\mathrm{tr}(D^n)v)=\mathrm{tr}(M^n)\iota_0(v)`$. The left side vanishes since $`W\subseteq R_n`$ for $`n>0`$. For diagonal $`M`$ its trace of degree $`n`$ is the indicated power sum. $`\square`$
