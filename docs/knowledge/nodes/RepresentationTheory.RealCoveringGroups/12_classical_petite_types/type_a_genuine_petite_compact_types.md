---
id: unitary_shimura.type_a_genuine_petite_compact_types
title: Genuine petite compact types of the special linear double cover
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.semisimple_split_summands
- unitary_shimura.original_cartan_commutator
- unitary_shimura.pseudospherical_cartan_compact_extension
- unitary_shimura.petite_symmetric_group
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.genuine_petite_compact_parametrization
- unitary_shimura.two_row_polytabloids
- unitary_shimura.two_row_deletion_self_dual
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 12.2
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteClassification
  declarations:
  - Langlands.RealCoveringGroups.exists_typeA_genuine_petite_compact_classification
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Genuine petite types for the special linear double cover

Let $`n\geq 2`$ and let $`p\colon\widetilde G\to\mathrm{SL}(n,\mathbb R)`$ be the connected double cover. Let $`\widetilde K=p^{-1}(\mathrm{SO}(n))`$ and let $`\widetilde M`$ be the inverse image of the determinant-one diagonal sign subgroup. Write $`z`$ for the nonidentity element of $`\ker p`$. A representation is genuine if $`z`$ acts by $`-1`$. For each ordered pair $`\alpha`$ of distinct coordinates, let $`Z_\alpha`$ be the infinitesimal generator of the identity-based lift of the corresponding coordinate-plane rotation. A compact type $`\mu`$ is petite if every eigenvalue of each $`d\mu(\mathrm iZ_\alpha)`$ has absolute value at most two. An inducing type is pseudospherical if no lifted coordinate-plane half-turn has eigenvalue $`-1`$. These are the conditions of [[result:4.9]] for the standard diagonal split Cartan.

**Lemma.** Set $`r=\lfloor n/2\rfloor`$. For odd $`n`$, let $`\widetilde\delta`$ be the restriction of the spin representation to $`\widetilde M`$. For even $`n`$, let $`\widetilde\delta_\epsilon`$ be the restriction of the half-spin representation of last-coordinate sign $`\epsilon\in\lbrace1,-1\rbrace`$. These are precisely the genuine pseudospherical types of $`\widetilde M`$, up to isomorphism. Over each specified inducing type the genuine petite compact types are indexed by $`0\leq k\leq r`$. The type indexed by $`k`$ has highest weight with $`k`$ coordinates of absolute value $`3/2`$ followed by $`r-k`$ coordinates of absolute value $`1/2`$. In odd dimension all coordinates are positive. In even dimension the first $`r-1`$ coordinates are positive and the last has sign $`(-1)^k\epsilon`$. In the convention of [[result:10.5]] the Weyl multiplicity representation is the Specht representation $`S^{(n-k,k)}`$.

**Proof.** A full coordinate-plane rotation generates the fundamental group of $`\mathrm{SL}(n,\mathbb R)`$. Indeed, polar decomposition retracts this group onto $`\mathrm{SO}(n)`$. In dimension two the assertion follows from $`\mathrm{SO}(2)\simeq S^1`$, and in dimension three it follows from the quaternion double cover of $`\mathrm{SO}(3)`$, on which a full rotation lifts from $`1`$ to $`-1`$. For $`m\geq 4`$, the fibration $`\mathrm{SO}(m-1)\to\mathrm{SO}(m)\to S^{m-1}`$ induces an isomorphism on fundamental groups because $`\pi_1(S^{m-1})=\pi_2(S^{m-1})=0`$. All coordinate planes are conjugate up to orientation, which proves the assertion. Since $`p`$ is a connected double cover, the lift of a full rotation through the identity ends at $`z`$.

For $`1\leq j\leq r`$, let $`\gamma_j(t)`$ be the lift through the identity of the rotation through $`t`$ in the ordered coordinate plane $`(2j-1,2j)`$. Put $`q_j=\gamma_j(\pi/2)`$, $`a_j=\gamma_j(\pi)`$, and $`Z_j=\gamma_j'(0)`$. Use the Cartan coordinates in which the $`j`$th coordinate of a weight is its value on $`H_j=\mathrm iZ_j`$. With $`e_j`$ denoting the coordinate functional dual to $`H_j`$, the positive roots are $`e_i-e_j`$ and $`e_i+e_j`$ for $`i<j`$, and also $`e_i`$ in odd dimension. In dimension two the positive root set is empty. Uniqueness of based lifts gives $`a_j^2=\gamma_j(2\pi)=z`$. The lifts of the disjoint rotations commute, since the commutator of their lifts is continuous with values in the discrete covering kernel and is the identity at $`(0,0)`$.

For diagonal sign matrices $`d`$ and $`d'`$, write $`I(d)`$ for the set of negative coordinates of $`d`$. The endpoint commutator formula of [[result:3.10]] gives $`[\widetilde d,\widetilde d']=z^{|I(d)\cap I(d')|}`$ for all lifts $`\widetilde d,\widetilde d'`$. Indeed, for sign matrices supported on two coordinates the exponent is the type $`A`$ root pairing modulo two. Those matrices generate the determinant-one sign subgroup, and the commutator in its central extension is multiplicative in both arguments. Consequently a central element of $`\widetilde M`$ projects to a sign matrix having equal signs on every pair of coordinates. For odd $`n`$ the centre is $`\lbrace1,z\rbrace`$. For even $`n`$ it is generated by $`z`$ and $`a_1\cdots a_r`$, the latter projecting to $`-I`$. The square of $`a_1\cdots a_r`$ is $`z^r`$.

All genuine irreducible types of $`\widetilde M`$ are pseudospherical, since every root endpoint squares to $`z`$. Let $`e_-=(1-z)/2`$ in the complex group algebra of $`\widetilde M`$. Each noncentral conjugacy class is of the form $`\lbrace g,zg\rbrace`$ because the quotient by $`\langle z\rangle`$ is abelian. Its class sum vanishes on multiplication by $`e_-`$. Since class sums span the centre of the group algebra, the centre of the semisimple algebra $`e_-\mathbb C[\widetilde M]`$ is $`e_-\mathbb C[Z(\widetilde M)]`$. Its simple modules are therefore indexed by the characters of $`Z(\widetilde M)`$ taking the value $`-1`$ on $`z`$. This gives one type in odd dimension. In even dimension the relation $`(a_1\cdots a_r)^2=z^r`$ gives the two character values $`(-\mathrm i)^r\epsilon`$, with $`\epsilon\in\lbrace1,-1\rbrace`$.

Let $`F`$ be a representative of one of these inducing types. By [[result:5.2]] its pseudospherical extension to $`\widetilde K`$ has level at most $`1/2`$. Its joint weights for the $`H_j`$ have coordinates $`\eta_j/2`$ with $`\eta_j\in\lbrace1,-1\rbrace`$, since $`\gamma_j(2\pi)=z`$ and all $`\gamma_j`$ commute. In even dimension the product of the signs is fixed, since on a vector of joint weight $`\eta/2`$ the central element $`a_1\cdots a_r`$ of $`\widetilde M`$ acts by $`(-\mathrm i)^r\prod_j\eta_j`$. Conjugation by determinant-one diagonal signs reverses any prescribed set of planes in odd dimension and any prescribed even number of planes in even dimension. In the odd case one adjusts the unpaired coordinate to obtain determinant one. The corresponding conjugations on the cover reverse the lifted rotations, by uniqueness of the lifts through the identity. Thus every sign pattern occurs in odd dimension, and every pattern with the prescribed sign product occurs in even dimension. The lexicographically maximal weight is $`(1/2,\ldots,1/2)`$ in odd dimension and $`(1/2,\ldots,1/2,\epsilon/2)`$ in the even case with sign product $`\epsilon`$. A lexicographically maximal weight vector is annihilated by the positive root spaces, since each positive root has positive first nonzero coordinate. These are the spin and half-spin highest weights. This identifies the inducing types and their signs.

By [[result:11.1]] and the type $`A`$ case of [[result:9.2]], the compact types over $`F`$ are in bijection with the two-row Specht modules $`E_k=S^{(n-k,k)}`$ for $`0\leq k\leq r`$. Use the realization of $`E_k`$ in the permutation module on $`k`$-element subsets of $`\lbrace1,\ldots,n\rbrace`$ by two-row polytabloids. This realization is self-dual. The tensor description in [[result:11.1]] therefore identifies the space of the corresponding compact type with $`F\otimes E_k`$, with the restriction to the compact normalizer given by the action of the pseudospherical extension on $`F`$ and the Weyl action on $`E_k`$. The Weyl image of $`q_j`$ is the transposition $`s_j=(2j-1,2j)`$. On $`F`$ put $`A_j=\mathrm i\mu_0(a_j)`$, where $`\mu_0`$ denotes the pseudospherical extension. If $`v`$ has joint weight $`\eta/2`$ in $`F`$, then $`A_jv=\eta_jv`$.

The quarter-rotation identity on the tensor representation gives

$$
2\thinspace d\mu(H_j)= A_j\otimes(2E_k(s_j)-1).
$$

Indeed, the quarter operator on $`F`$ is $`(1+\mu_0(a_j))/\sqrt2`$. The quarter operator on the tensor product is this operator tensored with $`E_k(s_j)`$. On the joint eigenspace for $`A_j`$ and $`E_k(s_j)`$ with respective eigenvalues $`\eta,s\in\lbrace1,-1\rbrace`$, its scalar is $`s\exp(-\mathrm i\pi\eta/4)`$. The relation $`\gamma_j(2\pi)=z`$ and the petite bound give the four possible eigenvalues $`\lbrace1,-1,3,-3\rbrace`$ for $`2\thinspace d\mu(H_j)`$. The map $`d\mapsto\exp(-\mathrm i\pi d/4)`$ is injective on these four values. The value corresponding to $`s\exp(-\mathrm i\pi\eta/4)`$ is $`\eta(2s-1)`$, which proves the identity. The infinitesimal operators for the disjoint planes commute.

We claim that a joint weight of $`F\otimes E_k`$ has at most $`k`$ coordinates of absolute value $`3/2`$. Embed $`F\otimes E_k`$ in the space of $`F`$-valued functions on the $`k`$-element subsets. If $`x`$ is a nonzero joint weight vector, select a subset $`U`$ with $`x(U)\ne 0`$. Whenever $`s_jU=U`$, the displayed identity at $`U`$ reduces to $`2\lambda_j x(U)=A_jx(U)`$, where $`\lambda`$ is the weight of $`x`$. Since $`A_j^2=1`$, such a coordinate must have absolute value $`1/2`$. Thus each large coordinate requires $`U`$ to contain exactly one of the two entries of the corresponding pair. The pairs are disjoint and $`|U|=k`$, which proves the claim.

The polytabloid with columns $`(2j-1,2j)`$ for $`1\leq j\leq k`$ is a nonzero vector $`f_k\in E_k`$. For $`j\leq k`$, interchanging the two entries of the $`j`$th column negates the polytabloid. For $`j>k`$, the transposition fixes every subset in the support and fixes the polytabloid. In degree zero take the basis vector indexed by the empty subset. It follows that $`v\otimes f_k`$, where $`v`$ has weight $`\eta/2`$ in $`F`$, has coordinates $`-3\eta_j/2`$ for $`j\leq k`$ and $`\eta_j/2`$ for $`j>k`$. In odd dimension we may make all these coordinates positive. In even dimension we may make the first $`r-1`$ coordinates positive and the last of sign $`(-1)^k\epsilon`$, since the product of the required signs of $`\eta`$ is then $`\epsilon`$.

In even dimension the central element $`a_1\cdots a_r`$ acts by the same scalar in $`F\otimes E_k`$ as it does in $`F`$, since it lies in $`\widetilde M`$. On any joint weight $`\lambda`$ it acts by $`(-\mathrm i)^r(-1)^t\prod_j\mathrm{sgn}(\lambda_j)`$, where $`t`$ is the number of coordinates of absolute value $`3/2`$. This follows by evaluating $`\exp(-\mathrm i\pi\lambda_j)`$ in each coordinate. Hence $`\prod_j\mathrm{sgn}(\lambda_j)=(-1)^t\epsilon`$.

The constructed weight is maximal in the lexicographic order on all $`r`$ coordinates in odd dimension and on the first $`r-1`$ coordinates in even dimension. Indeed, among the coordinates being compared, each of the first $`k`$ attains the greatest possible value $`3/2`$. If an index greater than $`k`$ is being compared and the first $`k`$ coordinates agree, the bound on the number of large coordinates makes $`1/2`$ the greatest possible value at that index. In either parity the first nonzero coordinate of every positive root occurs among the coordinates being compared and is positive. Consequently no positive root can raise the constructed weight, and its vector is a highest-weight vector. The multiplicity statement and exhaustion follow from the bijection. $`\square`$
