import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups

/-! # Retraction to the inverse image of the compact subgroup -/

namespace Langlands.RealCoveringGroups

variable {G E : Type*} [Group G] [Group E]
  [TopologicalSpace G] [TopologicalSpace E] [IsTopologicalGroup E]
  (C : RealCoveringGroup.AlgebraicDoubleCover G E)
  (hp : IsCoveringMap (C.proj : E → G))

include hp

/-- Squaring in the covering group descends to a continuous lift of the
square map on the base.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_continuous_lift_sq :
    ∃ s : G → E, Continuous s ∧ ∀ x : E, s (C.proj x) = x ^ 2 := by
  classical
  let r (g : G) : E := (C.surjective g).choose
  let s (g : G) := r g ^ 2
  have hs (x : E) : s (C.proj x) = x ^ 2 := by
    have hr := (C.surjective (C.proj x)).choose_spec
    rcases (C.same_fibre_iff (r (C.proj x)) x).mp hr with h | h
    · exact congrArg (fun z : E ↦ z ^ 2) h
    · change r (C.proj x) ^ 2 = x ^ 2
      rw [h, (show Commute C.z x from C.z_central x).mul_pow, pow_two C.z, C.z_mul_z, one_mul]
  refine ⟨s, (hp.isQuotientMap C.surjective).continuous_iff.mpr ?_, hs⟩
  have he : s ∘ C.proj = fun x : E ↦ x ^ 2 := funext hs
  rw [he]
  exact continuous_id.pow 2

/-- If the positive polar factor is the square of a continuous choice of
its positive square root, the polar retraction lifts to the double cover.
In particular, the inverse image of the compact subgroup is connected
when the covering group is connected.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem connectedSpace_cover_preimage_of_square_polar_factor [ConnectedSpace E]
    (K : Subgroup G) (d : G → G) (hd : Continuous d)
    (hpolar : ∀ g, g * (d g ^ 2)⁻¹ ∈ K) (hK : ∀ g ∈ K, d g = 1) :
    ConnectedSpace (C.preimage K) := by
  obtain ⟨s, hs, hs'⟩ := exists_continuous_lift_sq C hp
  have hsproj (g : G) : C.proj (s g) = g ^ 2 := by
    obtain ⟨x, rfl⟩ := C.surjective g
    rw [hs', map_pow]
  have hsone : s 1 = 1 := by
    simpa only [map_one, one_pow] using hs' 1
  let r₀ (x : E) : E := x * (s (d (C.proj x)))⁻¹
  have hr₀ (x : E) : r₀ x ∈ C.preimage K := by
    change C.proj (r₀ x) ∈ K
    simp only [r₀, map_mul, map_inv, hsproj]
    exact hpolar _
  let r (x : E) : C.preimage K := ⟨r₀ x, hr₀ x⟩
  have hr : Continuous r :=
    (continuous_id.mul ((hs.comp (hd.comp hp.continuous)).inv)).subtype_mk _
  have hsurj : Function.Surjective r := by
    intro x
    refine ⟨x.val, Subtype.ext ?_⟩
    change x.val * (s (d (C.proj x.val)))⁻¹ = x.val
    rw [hK _ x.property, hsone, inv_one, mul_one]
  exact hsurj.connectedSpace hr

end Langlands.RealCoveringGroups
