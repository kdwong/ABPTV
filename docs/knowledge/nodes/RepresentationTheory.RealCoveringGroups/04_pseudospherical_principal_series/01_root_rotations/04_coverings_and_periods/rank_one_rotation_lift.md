---
id: unitary_shimura.rank_one_rotation_lift
title: The actual rank-one rotation and its lifted four-pi period
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.central_double_cover_definition
- unitary_shimura.normalized_root_homomorphisms
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Source rotation elements in the discussion following (4.7), p. 711
generality:
  reviewed: true
  prompt: Are the actual matrix curve and its covering lift constructed, without assuming a source curve or its period?
  verdict: The continuous rotation and its identity-based lift through the given actual topological double cover are constructed. The four-pi period follows from the two-element kernel. The nonidentity value at two pi in a connected nontrivial cover and smooth differential comparisons are not inferred.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneRotationLift
  declarations:
  - Langlands.RealCoveringGroups.sl2Rotation
  - Langlands.RealCoveringGroups.sl2Rotation_zero
  - Langlands.RealCoveringGroups.sl2Rotation_add
  - Langlands.RealCoveringGroups.sl2Rotation_pi
  - Langlands.RealCoveringGroups.sl2Rotation_two_pi
  - Langlands.RealCoveringGroups.continuous_sl2Rotation
  - Langlands.RealCoveringGroups.sl2Rotation_hasDerivAt_zero
  - Langlands.RealCoveringGroups.exists_unique_sl2Rotation_lift
  - Langlands.RealCoveringGroups.sl2RotationLift
  - Langlands.RealCoveringGroups.sl2RotationLift_zero
  - Langlands.RealCoveringGroups.sl2RotationLift_proj
  - Langlands.RealCoveringGroups.sl2RotationLift_add
  - Langlands.RealCoveringGroups.sl2RotationLift_two_pi
  - Langlands.RealCoveringGroups.sl2RotationLift_four_pi
---

# The actual rank-one rotation and its lifted four-pi period

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Source rotation elements in the discussion following (4.7), p. 711. The paper uses the lifts of the matrix rotation through the nontrivial double cover. This auxiliary construction proves the actual lift and its four-pi period for a given topological double cover; existence of the covering group is separate.

For $`t\in\mathbb R`$, put

$$
R(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}
\in\mathrm{SL}_2(\mathbb R).
$$

The special linear group has its existing matrix topology. Let $`q:U\to\mathrm{SL}_2(\mathbb R)`$ be an actual topological central double cover, with distinguished nonidentity kernel element $`z_q`$. The total group $`U`$ has its given topological group structure.

**Theorem.** The map $`R`$ is continuous and satisfies $`R(0)=1`$, $`R(s+t)=R(s)R(t)`$ for every $`s,t\in\mathbb R`$, and $`R(\pi)=-I`$, $`R(2\pi)=I`$. There exists a unique continuous curve $`\eta:\mathbb R\to U`$ satisfying $`\eta(0)=1`$ and $`q(\eta(t))=R(t)`$ for every $`t`$. Moreover,

$$
\eta(s+t)=\eta(s)\eta(t)\quad(s,t\in\mathbb R),\qquad
\eta(2\pi)\in\lbrace1,z_q\rbrace,\qquad \eta(4\pi)=1.
$$

**Theorem.** As a curve in the existing real normed matrix space, $`R`$ is differentiable at zero with derivative

$$
J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right),
$$

the underlying matrix of the existing normalized compact generator. This is an ambient matrix derivative; it does not identify the manifold tangent space of the special linear group.

**Proof.** The determinant and subgroup identities follow from the trigonometric identities. The simply connected real line admits a unique identity-based lift through the actual covering projection. For each fixed $`s`$, the two curves $`t\mapsto\eta(s+t)`$ and $`t\mapsto\eta(s)\eta(t)`$ have the same projection and the same initial value. Covering-lift uniqueness proves the subgroup law. Since $`R(2\pi)=1`$, the two-element kernel description gives the alternative at $`2\pi`$. Both possible values have square one, so the subgroup law gives $`\eta(4\pi)=1`$. Differentiating the four real matrix entries at zero, using $`\cos'=-\sin`$ and $`\sin'=\cos`$, gives the displayed matrix $`J`$. $`\square`$

The equality $`\eta(2\pi)=z_q`$ for the specified connected nontrivial rank-one cover requires a further topological argument. This theorem does not construct a smooth structure on the special linear group or integrate an arbitrary normalized root Lie homomorphism.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RankOneRotationLift.lean#L177) includes supplementary proofs for this entry.
