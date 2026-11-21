import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverConstruction
import LieGroups.CoveringGroup

/-! The rank-one comparison with the real special linear group of degree two. -/

noncomputable section

open Matrix RealCoveringGroup

namespace Langlands.RealCoveringGroups

/-- A central element of the real special linear group of degree two
is either of its two scalar matrices. -/
theorem realSL2_mem_center_cases {g : RealSL 2}
    (hg : g ∈ Subgroup.center (RealSL 2)) : g = 1 ∨ g = -1 := by
  obtain ⟨a, ha, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  have hs : a ^ 2 = 1 := by simpa only [Fintype.card_fin] using ha
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · left
    apply Subtype.ext
    rw [← he]
    ext i j
    simp [Matrix.scalar_apply, Matrix.one_apply]
  · right
    apply Subtype.ext
    rw [← he]
    ext i j
    change (Matrix.scalar (Fin 2) (-1 : ℝ)) i j = (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, hij]

/-- A local homeomorphism homomorphism from the real special linear
group of degree two to a connected group is an isomorphism if it
does not kill the nonidentity scalar. -/
theorem exists_realSL2_mulHomeomorph_of_local_of_neg_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]
    [ConnectedSpace (RealSL 2)] [IsTopologicalGroup (RealSL 2)]
    (f : RealSL 2 →* G) (hf : IsLocalHomeomorph (f : RealSL 2 → G))
    (hz : f (-1) ≠ 1) : ∃ e : RealSL 2 ≃ₜ* G, e.toMonoidHom = f := by
  have hs : Function.Surjective f := LieGroups.surjective_hom_of_isLocalHomeomorph f hf
  have hcov : IsCoveringMap (f : RealSL 2 → G) :=
    LieGroups.isCoveringMap_hom_of_isLocalHomeomorph f hf hs
  have hcent := LieGroups.ker_le_center_of_isCoveringMap f hcov
  have hi : Function.Injective f := by
    apply (f.ker_eq_bot_iff).mp
    apply bot_unique
    intro x hx
    rcases realSL2_mem_center_cases (hcent hx) with rfl | rfl
    · exact Subgroup.one_mem _
    · exact (hz hx).elim
  let e := MulEquiv.ofBijective f ⟨hi, hs⟩
  have he : Continuous e.symm := by
    apply continuous_def.mpr
    intro s hs'
    change IsOpen (e.toEquiv.symm ⁻¹' s)
    rw [← e.toEquiv.image_eq_preimage_symm]
    exact hf.isOpenMap s hs'
  exact ⟨⟨e, hf.continuous, he⟩, rfl⟩

end Langlands.RealCoveringGroups

