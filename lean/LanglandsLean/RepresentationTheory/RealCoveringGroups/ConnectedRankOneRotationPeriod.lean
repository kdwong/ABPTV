import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneRotationLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2IwasawaCoordinates
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The two-pi rotation in a connected rank-one double cover

The identity-based rotation lift is the actual curve already constructed
through Ma's given topological double cover. Its two-pi value is proved
nonidentity by constructing a global continuous section under the contrary
assumption. The section uses the actual Iwasawa coordinates and lifts of
the actual diagonal and unipotent curves. Covering-lift uniqueness on the
connected original total group rules out that section.

No source period, monodromy calculation, or covering classification is
assumed. Existence of the connected double cover and integration of a
normalized root Lie homomorphism remain separate assertions.

## Conversion glossary

The existing `AddCircle (2 * Real.pi)` and its existing homeomorphism to
`Circle` are used only to descend the actual rotation lift in the
contradiction argument. The special linear group remains Ma's original
`RealSL 2` with its existing topology. No coordinate product replaces it.

The home node is `unitary_shimura.connected_rank_one_rotation_period`, in
`RepresentationTheory.RealCoveringGroups`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- A nontrivial double covering with connected total space has no global
continuous section. The assertion follows from uniqueness of covering lifts.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem doubleCover_not_exists_continuous_section
    {S U : Type*} [Group S] [Group U] [TopologicalSpace S] [TopologicalSpace U]
    [PreconnectedSpace U]
    (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (hq : IsCoveringMap (q.proj : U → S)) :
    ¬ ∃ s : C(S, U), (q.proj : U → S) ∘ s = id := by
  rintro ⟨s, hs⟩
  have heq : (id : U → U) = fun u : U ↦ s (q.proj u) := by
    apply hq.eq_of_comp_eq continuous_id (s.continuous.comp hq.continuous)
      (a := s 1)
    · funext u
      change q.proj u = q.proj (s (q.proj u))
      exact (congrFun hs (q.proj u)).symm
    · change s 1 = s (q.proj (s 1))
      have hs1 : q.proj (s 1) = 1 := congrFun hs 1
      rw [hs1]
  have hz := congrFun heq q.z
  have h1 := congrFun heq 1
  change q.z = s (q.proj q.z) at hz
  change (1 : U) = s (q.proj 1) at h1
  rw [q.proj_z] at hz
  rw [map_one] at h1
  exact q.z_ne_one (hz.trans h1.symm)

private instance connectedRankOneTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {U : Type*} [Group U] [TopologicalSpace U]

private def connectedRankOneCircleLift
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2))
    (hperiod : sl2RotationLift q hq (2 * Real.pi) = 1) : C(Circle, U) :=
  ⟨AddCircle.liftIco (2 * Real.pi) 0 (sl2RotationLift q hq) ∘
      AddCircle.homeomorphCircle'.symm,
    (AddCircle.liftIco_zero_continuous
      ((sl2RotationLift_zero q hq).trans hperiod.symm)
      (sl2RotationLift q hq).continuous.continuousOn).comp
      AddCircle.homeomorphCircle'.symm.continuous⟩

private theorem connectedRankOneRepresentative_exp (z : Circle) :
    Circle.exp (AddCircle.equivIco (2 * Real.pi) 0
      (AddCircle.homeomorphCircle'.symm z)) = z := by
  change AddCircle.homeomorphCircle'
    ((AddCircle.equivIco (2 * Real.pi) 0
      (AddCircle.homeomorphCircle'.symm z) : ℝ) : AddCircle (2 * Real.pi)) = z
  rw [AddCircle.coe_equivIco]
  exact AddCircle.homeomorphCircle'.apply_symm_apply z

private theorem connectedRankOneCircleLift_proj
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2))
    (hperiod : sl2RotationLift q hq (2 * Real.pi) = 1) (z : Circle) :
    q.proj (connectedRankOneCircleLift q hq hperiod z) = sl2CircleRotation z := by
  let θ : ℝ := AddCircle.equivIco (2 * Real.pi) 0 (AddCircle.homeomorphCircle'.symm z)
  have he : Circle.exp θ = z := connectedRankOneRepresentative_exp z
  change q.proj (sl2RotationLift q hq θ) = sl2CircleRotation z
  rw [sl2RotationLift_proj, ← sl2CircleRotation_exp, he]

variable [IsTopologicalGroup U] [ConnectedSpace U]

/-- In the actual connected double cover, the constructed rotation at two pi
is the original distinguished kernel element. The nonidentity conclusion is
proved using actual Iwasawa coordinates and covering-lift uniqueness.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2RotationLift_two_pi_eq_z
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) :
    sl2RotationLift q hq (2 * Real.pi) = q.z := by
  apply (sl2RotationLift_two_pi q hq).resolve_left
  intro hperiod
  obtain ⟨liftA, ⟨_, hA⟩, _⟩ := hq.existsUnique_continuousMap_lifts
    ⟨sl2Diagonal, continuous_sl2Diagonal⟩ 0 1
    (by simp only [map_one, ContinuousMap.coe_mk, sl2Diagonal_zero])
  obtain ⟨liftN, ⟨_, hN⟩, _⟩ := hq.existsUnique_continuousMap_lifts
    ⟨sl2Unipotent, continuous_sl2Unipotent⟩ 0 1
    (by simp only [map_one, ContinuousMap.coe_mk, sl2Unipotent_zero])
  let s : C(RealCoveringGroup.RealSL 2, U) :=
    ⟨fun g ↦ connectedRankOneCircleLift q hq hperiod (sl2IwasawaAngle g) *
        liftA (sl2IwasawaLogRadius g) * liftN (sl2IwasawaUnipotentParameter g),
      (((connectedRankOneCircleLift q hq hperiod).continuous.comp
        continuous_sl2IwasawaAngle).mul
        (liftA.continuous.comp continuous_sl2IwasawaLogRadius)).mul
        (liftN.continuous.comp continuous_sl2IwasawaUnipotentParameter)⟩
  apply doubleCover_not_exists_continuous_section q hq
  refine ⟨s, ?_⟩
  funext g
  change q.proj (connectedRankOneCircleLift q hq hperiod (sl2IwasawaAngle g) *
    liftA (sl2IwasawaLogRadius g) * liftN (sl2IwasawaUnipotentParameter g)) = g
  rw [map_mul, map_mul, connectedRankOneCircleLift_proj]
  have hAg : q.proj (liftA (sl2IwasawaLogRadius g)) =
      sl2Diagonal (sl2IwasawaLogRadius g) := congrFun hA _
  have hNg : q.proj (liftN (sl2IwasawaUnipotentParameter g)) =
      sl2Unipotent (sl2IwasawaUnipotentParameter g) := congrFun hN _
  rw [hAg, hNg]
  exact (sl2_iwasawa_decomposition g).symm

/-- The actual rotation at pi has square equal to the original nonidentity
kernel element of the connected rank-one double cover.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2RotationLift_pi_sq
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) :
    (sl2RotationLift q hq Real.pi) ^ 2 = q.z := by
  calc
    (sl2RotationLift q hq Real.pi) ^ 2 = sl2RotationLift q hq (Real.pi + Real.pi) := by
      rw [pow_two, sl2RotationLift_add]
    _ = sl2RotationLift q hq (2 * Real.pi) := by congr 1; ring
    _ = q.z := sl2RotationLift_two_pi_eq_z q hq

/-- The actual pi rotation in the connected rank-one double cover has fourth
power one, as a consequence of its proved kernel square.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2RotationLift_pi_pow_four
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) :
    (sl2RotationLift q hq Real.pi) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sl2RotationLift_pi_sq]
  simpa only [pow_two] using q.z_mul_z

end Langlands.RealCoveringGroups
