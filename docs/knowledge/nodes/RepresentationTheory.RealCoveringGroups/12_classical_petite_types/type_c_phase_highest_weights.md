---
id: unitary_shimura.type_c_phase_highest_weights
title: Highest-weight prerequisites for the symplectic compact table
kind: lemma
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_spherical_phase_weights
- unitary_shimura.type_c_phase_weyl_action
- unitary_shimura.highest_weight_lowering
- unitary_shimura.finite_representation_irreducibility
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedPhaseWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPhaseHighestWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMixedExteriorHighestWeight
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactLieComplexification
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential
  declarations:
  - Langlands.RealCoveringGroups.matrix_diagonalWeight_total_eq
  - Langlands.RealCoveringGroups.exists_matrix_zeroWeight_of_total_zero
  - Langlands.RealCoveringGroups.typeC_phaseWeight_entries_of_sum_eq_zero
  - Langlands.RealCoveringGroups.typeC_phaseWeight_card_supports_of_sum_eq_zero
  - Langlands.RealCoveringGroups.matrixStrictLower_sup_upperTriangular
  - Langlands.RealCoveringGroups.matrixUpperTriangular_lie_of_diagonalWeight
  - Langlands.RealCoveringGroups.matrixSingle_lie_of_diagonalWeight
  - Langlands.RealCoveringGroups.exists_complexificationEquiv_of_skewHermitian_matrix_generators
  - Langlands.RealCoveringGroups.typeCConjugateComplexMatrix
  - Langlands.RealCoveringGroups.typeCConjugateComplexMatrix_entry
  - Langlands.RealCoveringGroups.exists_typeC_conjugateComplexLieDifferential
  - Langlands.RealCoveringGroups.typeC_conjugateComplexLieDifferential_skewHermitian
  - Langlands.RealCoveringGroups.exists_typeC_actualCompactLieComplexification
verification:
  lean: pending
  mathematical: pending
  alignment: pending
---

# Highest-weight prerequisites for the symplectic compact table

**Lemma.** Let $`m`$ be a nonzero integer tuple whose entries are all zero or two. Let $`i\ne j`$ satisfy $`m_i\ge m_j`$, and let $`w=m+e_i-e_j`$, where $`e_i`$ is the $`i`$th coordinate vector. Then $`w`$ fails at least one of the inequalities $`|w_k|\le 2`$ and $`|w_k-w_l|\le 2`$.

**Proof.** If $`m_i=2`$, then $`w_i=3`$. If $`m_i=0`$, then $`m_j=0`$, so $`w_j=-1`$. Since $`m\ne 0`$, there is a coordinate $`k`$ outside $`\lbrace i,j\rbrace`$ with $`m_k=2`$. Then $`w_k-w_j=3`$. $`\square`$

**Lemma.** Let $`D\colon\mathfrak u\to\mathfrak{gl}_n(\mathbb C)`$ be an injective real Lie homomorphism with skew-Hermitian image. Suppose that for every $`i`$ there is $`Z_i`$ with $`D(Z_i)=-iE_{ii}`$, and for every distinct $`i,j`$ the image contains $`E_{ij}-E_{ji}`$ and $`i(E_{ij}+E_{ji})`$. The complex extension of $`D`$ is an isomorphism and sends $`i\otimes Z_i`$ to $`E_{ii}`$.

**Proof.** For $`X,Y\in\mathfrak u`$, if $`D(X)+iD(Y)=0`$, taking the conjugate transpose gives $`-D(X)+iD(Y)=0`$. Thus both images vanish, and injectivity gives $`X=Y=0`$. The given matrices span all matrix units over $`\mathbb C`$, so the complex extension is surjective. Its value at $`i\otimes Z_i`$ is $`i(-iE_{ii})=E_{ii}`$. $`\square`$

**Proposition.** Assume that the real matrix entries of the compact symplectic matrix subgroup are smooth and that the coordinate phases and short difference rotations are smooth. The actual complexified compact Lie algebra admits an isomorphism to $`\mathfrak{gl}_n(\mathbb C)`$ sending the imaginary phase tangent $`i\otimes Z_j`$ to $`E_{jj}`$.

**Proof.** Write a real symplectic vector as $`(x,y)`$ and use the complex coordinate $`x-iy`$. The resulting faithful complex matrix action is smooth by the entry hypothesis. Its Lie differential $`D`$ is injective, by the finite-kernel criterion for smooth Lie group homomorphisms. The matrix action sends inverses to conjugate transposes. Differentiating this identity on the exponential curve of any tangent $`X`$ gives $`D(X)^*=-D(X)`$. The coordinate phase gives $`D(Z_j)=-iE_{jj}`$. A short difference rotation in the $`i,j`$ coordinates has tangent with image $`E_{ij}-E_{ji}`$. Conjugating its reverse by the $`i`$th coordinate quarter turn gives a smooth curve with tangent image $`i(E_{ij}+E_{ji})`$. The preceding lemma now gives the isomorphism. $`\square`$

**Lemma.** Let $`m`$ be an integral tuple satisfying $`|m_i|\leq 2`$ and $`|m_i-m_j|\leq 2`$ for all $`i,j`$. If $`\sum_i m_i=0`$, then every entry belongs to $`\lbrace-1,0,1\rbrace`$ and the numbers of entries equal to $`1`$ and $`-1`$ coincide.

**Proof.** If an entry equals $`2`$, every entry is nonnegative, and the sum is at least $`2`$. If an entry equals $`-2`$, apply the preceding argument to $`-m`$. The absolute-value bound now gives the three possible entries. The sum is the number of entries equal to $`1`$ minus the number equal to $`-1`$. $`\square`$

**Lemma.** Let $`W`$ be an irreducible complex $`\mathfrak{gl}_n(\mathbb C)`$-module. If nonzero vectors $`v,w`$ have integral diagonal weights $`m,m'`$, respectively, then $`\sum_i m_i=\sum_i m'_i`$.

**Proof.** The identity matrix is central and acts on $`v`$ by $`\sum_i m_i`$. The existing central-element form of Schur's lemma implies that it acts by this scalar on all of $`W`$. Its action on $`w`$ is also $`\sum_i m'_i`$. Since $`w\ne0`$, these scalars coincide. $`\square`$

**Proposition.** Let $`W`$ be a finite-dimensional complex $`\mathfrak{gl}_n(\mathbb C)`$-module containing a nonzero vector of integral diagonal weight. Suppose every occurring integral diagonal weight $`m`$ satisfies $`|m_i|\leq2`$, $`|m_i-m_j|\leq2`$, and $`\sum_i m_i=0`$. Then $`W`$ contains a highest-weight vector of weight $`(1^k,0^{n-2k},(-1)^k)`$ for some integer $`k`$ with $`0\leq2k\leq n`$.

**Proof.** Choose strictly decreasing real numbers $`a_i`$ and maximize $`\sum_i a_i m_i`$ among the occurring integral weights. The coordinate bounds make this set finite, and the occurrence hypothesis makes it nonempty. If $`E_{ij}`$ with $`i<j`$ acts nontrivially on a vector at the maximum, the resulting weight increases the sum by $`a_i-a_j`$, a contradiction. The primitive-vector theorem for the matrix $`\mathfrak{sl}_2`$ triple gives $`m_i-m_j\geq0`$ for $`i<j`$. The coordinate lemma for total-zero tuples gives entries in $`\lbrace-1,0,1\rbrace`$ with equally many $`1`$ and $`-1`$ entries. Their antitone order gives the displayed form. $`\square`$

For an $`\mathfrak{sl}_2`$-triple $`(h,e,f)`$, a **primitive vector of weight $`\lambda`$** is a nonzero vector $`x`$ satisfying $`hx=\lambda x`$ and $`ex=0`$.

**Lemma.** Let $`r`$ be a nonnegative integer, let $`W`$ be a finite-dimensional complex $`\mathfrak{gl}_r(\mathbb C)`$-module, and let $`U\subseteq W`$ be a Lie submodule. Write $`E_{ij}`$ for the matrix units. Suppose there are $`v\in U\setminus\lbrace0\rbrace`$ and integers $`m_i`$ such that $`E_{ii}v=m_iv`$ for every $`i`$ and $`\sum_i m_i=0`$. Then $`U`$ contains a nonzero vector annihilated by every $`E_{ii}`$.

**Proof.** Among the integral diagonal weights of total zero occurring in $`U`$, choose one minimizing the nonnegative integer $`\sum_i\max(m_i,0)`$. Such a weight exists by the hypothesis and the well-ordering of the nonnegative integers. Choose a nonzero vector $`x`$ of this weight in $`U`$. If the weight is nonzero, its total zero gives indices $`i,j`$ with $`m_i>0>m_j`$. The vector $`E_{ji}x`$ is nonzero: otherwise $`x`$ would be a primitive vector of weight $`m_j-m_i<0`$ for the reversed $`\mathfrak{sl}_2`$ triple $`(E_{jj}-E_{ii},E_{ji},E_{ij})`$, contradicting the finite-dimensional primitive-weight theorem. The commutator formula for matrix units shows that $`E_{ji}x`$ has weight $`m-e_i+e_j`$, where $`e_i`$ is the $`i`$th coordinate vector. This weight still has total zero, and its sum of positive coordinates is smaller by one. This contradicts minimality. Hence the chosen weight is zero. $`\square`$

For irreducible $`\mathfrak{gl}_n(\mathbb C)`$-modules, two highest-weight vectors with the same diagonal weight determine isomorphic modules. Indeed, their upper triangular actions agree on the two lines, and a strictly decreasing real diagonal gives a grading element to which the [[node:unitary_shimura.highest_weight_lowering|highest-weight uniqueness proposition]] applies.

For smooth irreducible representations of the connected compact subgroup, a highest-weight isomorphism for the transported complexified actions also intertwines the real orbit differentials. The group intertwining theorem therefore gives an equivalence of the original compact representations.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCPhaseHighestWeights.lean#L44) includes supplementary proofs for this entry.
