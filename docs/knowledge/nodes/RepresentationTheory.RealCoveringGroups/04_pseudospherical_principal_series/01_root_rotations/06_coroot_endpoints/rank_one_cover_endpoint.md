---
id: unitary_shimura.rank_one_cover_endpoint
title: Identification of prescribed root endpoints by covering lifts
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.rank_one_cover_factorization
- unitary_shimura.normalized_root_rotations
- unitary_shimura.one_parameter_subgroups
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.6) and the equality with the image of the source rotation
      following (4.7), p. 711
generality:
  reviewed: true
  prompt: Are all hypotheses and proper constituent restrictions explicit, without assuming the desired normalized root family?
  verdict: The statement retains its exact stated scope and is not a witness for the full reductive root-rotation theorem.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverEndpoint
  declarations:
  - Langlands.RealCoveringGroups.rootRotation_eq_rankOneImage
  - Langlands.RealCoveringGroups.rootRotation_eq_rankOneImage_of_mfderiv_eq
---

# Identification of prescribed root endpoints by covering lifts

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Equation (4.6) and the equality with the image of the source rotation following (4.7), p. 711. This auxiliary covering-lift theorem identifies the prescribed endpoints from actual curve or differential comparisons. It retains the endpoint membership needed to form the prescribed element and does not establish the algebraic-coroot comparison.

Let $`p:E\to G`$ be the original central double cover, suppose that $`p`$ is a covering map, and denote its distinguished nonidentity kernel element by $`\epsilon`$. Let $`q:U\to S`$ be the given central double cover with distinguished kernel element $`z_q`$. Let $`F:U\to E`$ and $`f:S\to G`$ be group homomorphisms satisfying $`p\circ F=f\circ q`$, with $`F`$ continuous. Fix a subgroup $`K\subseteq G`$. Let $`\eta:\mathbb R\to U`$ and $`\gamma:\mathbb R\to p^{-1}(K)`$ be actual continuous curves based at the identity. Suppose the actual base-curve identity is

$$
p(\gamma(t))=f(q(\eta(t)))\quad(t\in\mathbb R).
$$

For the assertion about the prescribed root element, fix a subgroup $`M\subseteq G`$ and assume the actual membership $`\gamma(\pi)\in p^{-1}(M)`$.

**Theorem.** One has $`\gamma(t)=F(\eta(t))`$ in the original total group for every $`t`$. Thus the existing prescribed root element has underlying value $`F(\eta(\pi))`$. If $`(\eta(\pi))^2=z_q`$, its square is $`F(z_q)`$, which is either $`1`$ or $`\epsilon`$. Under the explicit smooth-descent hypotheses of [[node:unitary_shimura.rank_one_cover_factorization|the factorization theorem]], the square equals $`\epsilon`$ in the smoothly nonfactoring case and $`1`$ in the smoothly factoring case.

**Proof.** The two curves have the same projection and the same initial point. Covering-lift uniqueness on connected $`\mathbb R`$ proves equality. Evaluation at $`\pi`$ and the homomorphism identity prove the square formula. $`\square`$

**Theorem.** Suppose, alternatively, that $`G`$ is a Hausdorff real Lie group without boundary, that the projected curves $`p\circ\gamma`$ and $`f\circ q\circ\eta`$ are smooth one-parameter subgroups, and that their actual derivatives at zero agree. Then the same conclusions hold without assuming the base-curve identity.

**Proof.** Uniqueness of smooth one-parameter subgroups gives equality of the projected curves from equality of their actual tangent generators. Apply the preceding theorem. $`\square`$

The endpoint equality is a conclusion, not an assumption. The base-curve identity, the source period, and the existence of the rank-one maps must still be established in the full root-rotation theorem.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_root_rotations/06_coroot_endpoints/rank_one_cover_endpoint.md) includes supplementary proofs for this entry.
