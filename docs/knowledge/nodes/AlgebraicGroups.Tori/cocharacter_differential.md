---
id: tori.cocharacter_differential
title: Algebraic cocharacters are determined by their real differential
kind: theorem
status: proved
primary_topic: AlgebraicGroups.Tori
topics:
- AlgebraicGroups.Tori
uses:
- tori.cocharacter_real_points
- unitary_shimura.one_parameter_subgroups
- affine_group_schemes.real_points_topology
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 4, p. 711, the diagonal cocharacter identity preceding equation (4.7)
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.Tori.CocharacterDifferential
  - LanglandsLean.AlgebraicGroups.Tori.CocharacterSmoothRealPoints
  - LanglandsLean.AlgebraicGroups.Tori.RealUnitExponential
  declarations:
  - Langlands.Tori.gmPoint_mul
  - Langlands.Tori.gmPoint_one
  - Langlands.Tori.gmRealPointHom
  - Langlands.Tori.cocharacterRealMap
  - Langlands.Tori.cocharacterRealMap_apply
  - Langlands.Tori.cocharacter_ext_of_mfderiv_eq
  - Langlands.Tori.cocharacter_ext_of_mfderiv_apply_eq
  - Langlands.Tori.continuous_cocharacterRealMap
  - Langlands.Tori.contMDiff_cocharacterRealMap
  - Langlands.Tori.mfderiv_real_exp_unit_zero
  - Langlands.Tori.mfderiv_comp_real_exp_unit_zero
---

# Algebraic cocharacters are determined by their real differential

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 4, p. 711, identifies the restriction of the algebraic rank-one homomorphism to the diagonal torus with the coroot cocharacter before equation (4.7). The theorem below supplies an auxiliary uniqueness argument for actual algebraic cocharacters. It is not separately stated in ABPTV and does not construct an algebraic rank-one homomorphism.

**Lemma.** For each commutative $`\mathbb R`$-algebra $`A`$, the assignment $`x\mapsto[x]`$ of [[node:tori.cocharacter_real_points|Laurent evaluation]] is a homomorphism $`A^\times\to\mathbb G_{m,\mathbb R}(A)`$.

**Proof.** For every $`n\in\mathbb Z`$, the comultiplication sends $`T^n`$ to $`T^n\otimes T^n`$. Hence the product of the two points $`[x]`$ and $`[y]`$ evaluates $`T^n`$ at $`x^ny^n=(xy)^n`$. The monomials span the Laurent polynomial algebra. The counit is evaluation at $`1`$. This proves both identities. $`\square`$

**Definition.** Let $`H`$ be an affine real group scheme and equip $`H(\mathbb R)`$ with a Hausdorff real Lie group structure without boundary. Give $`\mathbb R^\times`$ its usual Lie group structure. For a cocharacter $`\lambda\colon\mathbb G_{m,\mathbb R}\to H`$, put $`\lambda_{\mathbb R}(x)=\lambda\circ[x]`$. This is a group homomorphism by the lemma and functoriality of points.

**Theorem.** Let $`\lambda,\mu\colon\mathbb G_{m,\mathbb R}\to H`$ be cocharacters. Suppose their actual real-point maps $`\lambda_{\mathbb R}`$ and $`\mu_{\mathbb R}`$ are smooth for the specified Lie group structures. If

$$
d\lambda_{\mathbb R}|_1=d\mu_{\mathbb R}|_1,
$$

then $`\lambda=\mu`$. In particular, $`\lambda(-1)=\mu(-1)`$.

It is sufficient to assume equality of the two differentials on the tangent vector $`1\in T_1\mathbb R^\times=\mathbb R`$.

**Proof.** The curves $`t\mapsto\lambda_{\mathbb R}(e^t)`$ and $`t\mapsto\mu_{\mathbb R}(e^t)`$ are smooth one-parameter subgroups by the preceding lemma. The chain rule and the assumed equality of differentials imply that their tangent vectors at zero agree. Uniqueness of smooth one-parameter subgroups implies equality of the curves. Every positive real number is $`e^t`$ for some real $`t`$, so the cocharacters agree at every positive real point. Apply the algebraic separation theorem of [[node:tori.cocharacter_real_points|cocharacters are determined by their positive real values]] to obtain equality as morphisms of group schemes, and evaluate at $`-1`$. Finally, a real linear map with domain $`\mathbb R`$ is determined by its value at $`1`$, which proves the last assertion. $`\square`$

**Lemma (the canonical real-point topology).** Let $`G`$ be the original real group scheme and equip $`G(\mathbb R)`$ with its existing regular-function topology. For every algebraic cocharacter $`\lambda:\mathbb G_{m,\mathbb R}\to G`$, the actual homomorphism $`\lambda_{\mathbb R}:\mathbb R^\times\to G(\mathbb R)`$ is continuous. If this same point group carries a prescribed finite-dimensional real Lie structure compatible with that topology, then $`\lambda_{\mathbb R}`$ is smooth for the prescribed structure.

**Proof.** For every global regular function $`r`$ on $`G`$, its pullback along $`\lambda`$ is a real Laurent polynomial $`p`$, and evaluation of $`r`$ at $`\lambda_{\mathbb R}(x)`$ equals $`p(x)`$. The latter is continuous on $`\mathbb R^\times`$: integer powers are continuous on the original unit group, and sums and products preserve continuity. The defining universal property of the regular-function topology therefore gives continuity of $`\lambda_{\mathbb R}`$. Every continuous homomorphism between finite-dimensional real Lie groups is smooth. Apply that theorem to this actual homomorphism and the prescribed Lie structure. $`\square`$

**Remark.** The uniqueness theorem above permits any specified target Lie topology and retains its stated smoothness hypotheses. The lemma supplies those hypotheses for the original regular-function topology; it does not construct a Lie structure from topology alone.

**Exponential-parameter lemma.** Give $`\mathbb R^\times`$ its original
real-unit manifold structure, and let $`e(t)=e^t`$, regarded as a unit.
Then $`de_0(1)=1`$. For every real manifold $`N`$ and every smooth map
$`f:\mathbb R^\times\to N`$, the actual manifold differentials satisfy

$$
d(f\circ e)_0(1)=df_1(1).
$$

The source unit chart is the original inclusion in $`\mathbb R`$, so its
derivative calculation is that of the ordinary real exponential. The
second assertion is the chain rule with this actual derivative.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/AlgebraicGroups.Tori/cocharacter_differential.md) includes supplementary proofs for this entry.
