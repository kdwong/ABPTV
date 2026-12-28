---
id: unitary_shimura.normalized_root_homomorphisms
title: Normalized rank-one Lie homomorphisms
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.lie_group_differential
- unitary_shimura.notation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.3) and the following normalization discussion, p. 710
generality:
  reviewed: true
  prompt: Are the actual maps and the stated assumptions retained without asserting unproved geometric comparisons?
  verdict: The statement is restricted to its explicit conditional scope; existence, integration and period assertions are not inferred.
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.NormalizedRootHomomorphisms
  declarations:
  - Langlands.RealCoveringGroups.sl2H
  - Langlands.RealCoveringGroups.sl2E
  - Langlands.RealCoveringGroups.sl2F
  - Langlands.RealCoveringGroups.sl2CompactGenerator
  - Langlands.RealCoveringGroups.sl2NegativeTranspose
  - Langlands.RealCoveringGroups.sl2_isSl2Triple
  - Langlands.RealCoveringGroups.sl2NegativeTranspose_E
  - Langlands.RealCoveringGroups.sl2NegativeTranspose_F
  - Langlands.RealCoveringGroups.sl2NegativeTranspose_compactGenerator
  - Langlands.RealCoveringGroups.normalizedRootGenerator
  - Langlands.RealCoveringGroups.normalizedRootGenerator_eq
  - Langlands.RealCoveringGroups.normalizedRootGenerator_ne_zero
  - Langlands.RealCoveringGroups.IsNormalizedRootHom
  - Langlands.RealCoveringGroups.normalizedRootGenerator_cartan_fixed
  - Langlands.RealCoveringGroups.normalizedRootGenerator_mem_compact
---

# Normalized rank-one Lie homomorphisms

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Equation (4.3) and the following normalization discussion, p. 710. This is the normalized rank-one Lie homomorphism used to define the compact generator. ABPTV refers to [V4, Section 4.3.6] for the normalization; existence and sign comparison are separate theorems.

Use the existing matrix Lie algebra $`\mathfrak{sl}_2(\mathbb R)`$. Write

$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\quad J=E-F,
$$

and let $`\tau(X)=-X^{\mathsf T}`$.

Let $`G`$ be a real Lie group and $`C`$ a compact real Lie group. Let $`i:C\to G`$ be the actual smooth group homomorphism, and let $`\mathfrak a`$ be a specified Cartan Lie subalgebra of $`\mathrm{Lie}(G)`$. Fix an actual nonzero root $`\alpha`$ and the actual Lie automorphism induced by a smooth automorphism $`\theta`$ of $`G`$ with smooth inverse. In the ABPTV application, these are the specified split Cartan subalgebra and Cartan involution.

**Definition.** A rank-one Lie homomorphism $`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$ is normalized for these choices if it is nonzero, $`\varphi(H)\in\mathfrak a`$, $`\varphi(E)`$ lies in the actual simultaneous root eigenspace for $`\alpha`$, $`\varphi(J)\in\mathrm{range}(di)`$, and $`\varphi\circ\tau=d\theta\circ\varphi`$.

Put $`Z_\alpha=\varphi(J)`$.

**Proposition.** The standard matrices satisfy $`[H,E]=2E`$,
$`[H,F]=-2F`$, $`[E,F]=H`$, and $`\tau(J)=J`$. For a normalized
$`\varphi`$, the vector $`Z_\alpha`$ is nonzero, is fixed by $`d\theta`$,
and belongs to the prescribed compact differential range.

**Proof.** The matrix identities follow by multiplication and transpose.
Intertwining and $`\tau(J)=J`$ give $`d\theta(Z_\alpha)=Z_\alpha`$;
range membership is a defining condition. If $`\varphi(J)=0`$, then
$`\varphi(E)=\varphi(F)`$ and hence $`\varphi(H)=0`$. The relation
$`[H,E]=2E`$ gives $`2\varphi(E)=0`$, so both $`\varphi(E)`$ and
$`\varphi(F)`$ vanish. Since $`H,E,F`$ span $`\mathfrak{sl}_2(\mathbb R)`$,
this would give $`\varphi=0`$, a contradiction. $`\square`$

No existence or uniqueness of such homomorphisms, and no whole-ambient Killing-form hypothesis, is asserted. The canonical-coroot identification is a separate comparison theorem where that coroot construction is available.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedRootHomomorphisms.lean#L105) includes supplementary proofs for this entry.
