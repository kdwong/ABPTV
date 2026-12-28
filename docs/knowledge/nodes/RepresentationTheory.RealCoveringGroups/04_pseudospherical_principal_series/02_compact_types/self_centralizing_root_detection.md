---
id: unitary_shimura.self_centralizing_root_detection
title: Detection of roots by a self-centralizing family of maximal-length roots
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.self_centralizing_compact_root_span
  - unitary_shimura.strongly_orthogonal_rotations
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SelectedShortRootPlane
  declarations:
    - Langlands.RealCoveringGroups.exists_nonorthogonal_member_of_selfCentralizing_maximal_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Detection of roots by a self-centralizing family of maximal-length roots

Let $`\mathfrak g`$ be a finite-dimensional split semisimple real Lie
algebra, let $`\mathfrak a`$ be a split Cartan subalgebra, and let
$`R\subseteq\mathfrak a^*`$ be its root system. Let $`\vartheta`$
be a Lie algebra automorphism whose restriction to $`\mathfrak a`$
is minus the identity. For each $`\xi\in R`$, let
$`\phi_\xi:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$ be a
nonzero Lie algebra homomorphism satisfying
$`\phi_\xi(E)\in\mathfrak g_\xi`$ and
$`\vartheta\phi_\xi(X)=\phi_\xi(-X^{\mathsf T})`$.
Write $`H_\xi=\phi_\xi(H)=\xi^\vee`$ and
$`Z_\xi=\phi_\xi(E-F)`$, where $`(H,E,F)`$ is the standard
$`\mathfrak{sl}_2`$-triple. Set
$`\mathfrak k=\lbrace X\in\mathfrak g:\vartheta X=X\rbrace`$.

**Proposition.** Let $`S\subseteq R`$ be a finite family of roots
of maximal length. Suppose that every $`X\in\mathfrak k`$
commuting with all $`Z_j`$, $`j\in S`$, belongs to
$`\mathrm{span}_{\mathbb R}\lbrace Z_j:j\in S\rbrace`$. For each
$`\xi\in R`$, there exists $`j\in S`$ such that
$`\langle\xi,j^\vee\rangle\ne0`$.

**Proof.** Suppose, for the sake of contradiction, that
$`\langle\xi,j^\vee\rangle=0`$ for every $`j\in S`$.
Maximality of the length of $`j`$ implies that $`j`$ and
$`\xi`$ are strongly orthogonal. The corresponding root-space
relations imply

$$
[Z_j,Z_\xi]=0,\qquad [Z_j,H_\xi]=0
\quad(j\in S).
$$

The normalization gives $`Z_\xi\in\mathfrak k`$, so the
hypothesis implies that $`Z_\xi`$ belongs to the span of the
$`Z_j`$. Consequently $`[H_\xi,Z_\xi]=0`$. The
$`\mathfrak{sl}_2`$-relations give

$$
[H_\xi,[H_\xi,Z_\xi]]=4Z_\xi.
$$

It follows that $`Z_\xi=0`$, contrary to the nonvanishing of
the normalized compact root generator. This completes the proof.
