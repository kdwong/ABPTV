import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupExponential

/-! # Locating a central kernel by conjugating its logarithms -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E F H H' L K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [Group L] [TopologicalSpace L] [ChartedSpace H L] [LieGroup I ∞ L]
  [BoundarylessManifold I L] [T2Space L]
  [Group K] [TopologicalSpace K] [ChartedSpace H' K] [LieGroup J ∞ K]

local notation "𝔩" => GroupLieAlgebra I L
local notation "𝔨" => GroupLieAlgebra J K

set_option backward.isDefEq.respectTransparency false in
/-- Suppose a smooth surjective homomorphism has injective differential and
central kernel, and the source exponential is surjective. If the image of a
subspace under the differential meets every adjoint orbit of the target,
any subgroup containing its exponentials contains the kernel.

Blueprint: unitary_shimura.central_kernel_in_exponential_subgroup
-/
theorem ker_le_of_adjoint_orbits_meet_differential_subspace
    (q : L →* K) (hq : ContMDiff I J ∞ q) (hqSurj : Function.Surjective q)
    (hcentral : q.ker ≤ Subgroup.center L)
    (hd : Function.Injective (LieGroups.homLieDifferential (I := I) (J := J) q))
    (hexp : Function.Surjective (lieGroupExp (I := I) (G := L)))
    (W : Submodule ℝ 𝔩) (R : Subgroup L)
    (hW : ∀ X ∈ W, lieGroupExp (I := I) X ∈ R)
    (horbit : ∀ Y : 𝔨, ∃ k : K, LieGroups.lieAdjoint (I := J) k Y ∈
      W.map (LieGroups.homLieDifferential (I := I) (J := J) q).toLinearMap) :
    q.ker ≤ R := by
  intro x hx
  let d := LieGroups.homLieDifferential (I := I) (J := J) q
  obtain ⟨X, rfl⟩ := hexp x
  obtain ⟨k, hk⟩ := horbit (d X)
  obtain ⟨l, hl⟩ := hqSurj k
  obtain ⟨Z, hZ, hdZ⟩ := Submodule.mem_map.mp hk
  have he : Z = LieGroups.lieAdjoint (I := I) l X := by
    apply hd
    change d Z = d (LieGroups.lieAdjoint (I := I) l X)
    rw [LieGroups.homLieDifferential_adjoint q hq l X, hl]
    exact hdZ
  have hconj := lieGroupExp_naturality (MulAut.conj l).toMonoidHom
    (LieGroups.contMDiff_conjugation (I := I) l) X
  change l * lieGroupExp (I := I) X * l⁻¹ =
    lieGroupExp (I := I) (LieGroups.lieAdjoint (I := I) l X) at hconj
  have hcomm : l * lieGroupExp (I := I) X = lieGroupExp (I := I) X * l :=
    Subgroup.mem_center_iff.mp (hcentral hx) l
  rw [hcomm, mul_inv_cancel_right, ← he] at hconj
  exact hconj.symm ▸ hW Z hZ

end Langlands.RealCoveringGroups
