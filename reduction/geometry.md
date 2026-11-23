# Geometric Lie theory in the ABPTV formalization

## Scope of dependence

At the reference revision the two declaration modules for Theorems 1.4 and 1.5 import 38 and 23 ABPTV-specific modules, respectively, counting the module itself. Their union consists of 49 modules and 8,181 physical lines. The import computation follows all project imports, including the shared foundations, before restricting the count to ABPTV-specific source. None of the 48 modules whose final name contains `Geometric` belongs to this union. These 48 modules comprise 12,062 lines. There are also 246 modules with `Cartan` in their final name, comprising 49,256 lines. The two classifications overlap. [Module inventory](baseline/modules.tsv).

The scope expands when one includes all numbered assertions. There are 81 distinct modules containing the assigned witnesses to the 56 numbered entries with a principal witness. Their import closure contains 1,762 ABPTV library modules, including 36 of the 48 geometric modules just described. Lemma 4.20 itself cites the comparisons with prescribed Cartan and torus maps. Its hypotheses and conclusions retain the actual geometric groups. The formal statement of Theorem 1.5 takes the conclusion of the orthogonal restriction comparison as an argument. Thus a computation starting with Theorem 1.5 alone does not measure the mathematical cost of establishing each premise. [Numbered statements and witnesses](baseline/numbered-entries.json).

## Positive roots of an imaginary parameter

**Proposition.** Let $\mathfrak g$ be a finite-dimensional real Lie algebra with nondegenerate Killing form $B$. Let $\mathfrak a$ be a Cartan subalgebra whose adjoint action on $\mathfrak g$ is triangularizable over $\mathbb R$. For $\nu\in\operatorname{Hom}_{\mathbb R}(\mathfrak a,\mathbb C)$, define $H_\nu\in\mathfrak a$ by $B(H_\nu,X)=\operatorname{Im}\nu(X)$ for every $X\in\mathfrak a$. Suppose that $D\colon\mathfrak g\to\mathfrak{gl}_n(\mathbb R)$ is a faithful representation and $D(H_\nu)=\operatorname{diag}(w_1,\ldots,w_n)$. Write $H_\alpha$ for the coroot of $\alpha$ and $\mathfrak g_\alpha$ for its generalized root space. Then
$$
\{X\in\mathfrak g \mid D(X)_{ij}=0\text{ whenever }w_i\le w_j\}
=\sum_{\operatorname{Im}\nu(H_\alpha)>0}\mathfrak g_\alpha .
$$

**Proof.** Apply the established diagonal-Cartan theorem to $H_\nu$. It identifies the space on the left with the sum over $\alpha(H_\nu)>0$. For each nonzero root $\alpha$, the established coroot comparison gives $\alpha(H_\nu)>0$ if and only if $\operatorname{Im}\nu(H_\alpha)>0$. Substitution in the indexing set gives the assertion. $\square$

The specialized proof previously constructed a Cartan-stable subspace, decomposed it into generalized weight spaces, and checked matrix entries anew. The replacement uses the existing diagonal theorem and a reindexing of the same supremum of subspaces. The file loses 72 lines. All three original declarations in this module have identical kernel expressions for their types and identical transitive axiom lists. [Kernel comparisons](verification/positive-roots/comparison.json).

## Further repeated constructions

- **The derived Cartan.** Restriction identifies the nonzero roots of a reductive Lie algebra with the roots of the Cartan in its derived ideal. The induced isomorphism on their span transports the canonical root system of the derived ideal. There are parallel proofs over $\mathbb R$ and a field of characteristic zero. Specialization to $\mathbb R$ retains the ideal inclusion, normalized coroots and evaluation formula. The real theorem concerning the diagonal element of an $\mathfrak{sl}_2$ homomorphism is a separate assertion.
- **Conjugacy of Cartan involutions.** For two Cartan involutions of a Killing ideal, the positive square root of their product is realized by an ambient adjoint exponential. The proof with the additional fixed-space conclusion supplies the required conjugator in the theorem without that conclusion. The analogous reductive deduction must also retain the action on the centre and the hypothesis that the centre and derived ideal span the Lie algebra.
- **Compact and noncompact imaginary roots.** The two normalizations of an $\mathfrak{sl}_2$ triple share computations in the complexified Lie algebra. The compact case gives the negative of the conjugate opposite root vector. The noncompact case gives the conjugate. Any common theorem must carry this sign through the Killing-form normalization and the bracket.
- **Complementary series on geometric covers.** The versions with a prescribed positive Cartan map require that the specified tangent isomorphism carry the two Cartans and their positive systems to each other. The unconstrained version constructs the needed Cartan and chamber conjugations. Projecting from a theorem for a prescribed map requires first proving those hypotheses for the given map.

[Comparison of repeated proofs](baseline/repeated-bodies.tsv) · [Repeated source passages](baseline/repeated-passages.tsv).
