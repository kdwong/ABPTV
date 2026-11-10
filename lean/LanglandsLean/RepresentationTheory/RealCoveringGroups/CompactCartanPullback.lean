import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LieGroups.HomomorphismLieAlgebra

/-!
# Ambient Cartan comparisons on the represented subgroup

Home node: unitary_shimura.compact_cartan_pullback.
The real subalgebra is the existing comap by the actual differential.
The tested directions are its existing complexification intersected
with the inverse image of the original ambient tested set.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

/-- Complexification preserves injectivity of the original real-linear map.

Blueprint: unitary_shimura.compact_cartan_pullback
-/
theorem injective_complexification_of_injective
    {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (f : U →ₗ[ℝ] V) (hf : Function.Injective f) :
    Function.Injective (f.baseChange ℂ) := by
  intro z w h
  have hp (p : ℂ →ₗ[ℝ] ℝ) : complexificationPart p z = complexificationPart p w := by
    apply hf
    simpa only [complexificationPart_baseChange] using congrArg (complexificationPart p) h
  rw [complexification_eq_parts z, complexification_eq_parts w, hp Complex.reLm, hp Complex.imLm]

/-- Complexification commutes with the actual inverse image of a real
Lie subalgebra.

Blueprint: unitary_shimura.compact_cartan_pullback
-/
theorem mem_complexified_comap_iff
    {U V : Type*} [LieRing U] [LieAlgebra ℝ U] [LieRing V] [LieAlgebra ℝ V]
    (f : U →ₗ⁅ℝ⁆ V) (b : LieSubalgebra ℝ V) (z : ℂ ⊗[ℝ] U) :
    f.toLinearMap.baseChange ℂ z ∈ complexifiedLieSubalgebra b ↔
      z ∈ complexifiedLieSubalgebra (b.comap f) := by
  simp only [mem_complexifiedLieSubalgebra_iff, complexificationPart_baseChange,
    LieSubalgebra.mem_comap, LieHom.coe_toLinearMap]

/-- An injective real Lie homomorphism pulls a nilpotent subalgebra back
to a subalgebra with nilpotent complexification.

Blueprint: unitary_shimura.compact_cartan_pullback
-/
theorem isNilpotent_complexified_comap_of_injective
    {U V : Type*} [LieRing U] [LieAlgebra ℝ U] [LieRing V] [LieAlgebra ℝ V]
    (f : U →ₗ⁅ℝ⁆ V) (hf : Function.Injective f)
    (b : LieSubalgebra ℝ V) [LieRing.IsNilpotent b] :
    LieRing.IsNilpotent (complexifiedLieSubalgebra (b.comap f)) := by
  let q : b.comap f →ₗ⁅ℝ⁆ b :=
    { toFun x := ⟨f x, x.property⟩
      map_add' x y := Subtype.ext (f.map_add (x : U) (y : U))
      map_smul' r x := Subtype.ext (f.map_smul r (x : U))
      map_lie' {x y} := Subtype.ext (f.map_lie (x : U) (y : U)) }
  have hq : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    apply hf
    exact congrArg (fun z : b ↦ (z : V)) h
  let : LieRing.IsNilpotent (b.comap f) := hq.lieAlgebra_isNilpotent
  unfold complexifiedLieSubalgebra
  exact LieHom.isNilpotent_range _

local instance compactCartanPullbackRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EK HK EG HG K G J : Type*}
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [T2Space K]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]

local instance compactCartanPullbackCompleteSource : CompleteSpace EK :=
  FiniteDimensional.complete ℝ EK
local instance compactCartanPullbackCompleteTarget : CompleteSpace EG :=
  FiniteDimensional.complete ℝ EG

/-- Both ambient adjoint comparisons lift through the original finite-kernel
homomorphism to the canonical comap in the represented group. The converse
supplies all tested lifts; no separate range hypothesis is imposed.

Blueprint: unitary_shimura.compact_cartan_pullback
-/
theorem adjoint_comparisons_on_complexified_comap
    (f : K →* G) [Finite f.ker] (hf : ContMDiff IK IG ∞ f)
    (b : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [LieRing.IsNilpotent b]
    (Z : J → GroupLieAlgebra IK K) (D : Set (ℂ ⊗[ℝ] GroupLieAlgebra IG G))
    (hD : D ⊆ complexifiedLieSubalgebra b)
    (hforward : ∀ j, ∃ H ∈ D, ∃ k : K,
      H = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (f k))
        (Complex.I ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) f (Z j)) ∨
      H = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (f k))
        (Complex.I ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) f (Z j)))
    (hconverse : ∀ H ∈ D, ∃ j, ∃ k : K,
      H = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (f k))
        (Complex.I ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) f (Z j)) ∨
      H = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (f k))
        (Complex.I ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) f (Z j))) :
    let d := LieGroups.homLieHom f hf
    let a := b.comap d
    let A := complexifiedLieSubalgebra a
    let c := d.toLinearMap.baseChange ℂ
    let D₀ : Set A := {X | c (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) ∈ D}
    Function.Injective c ∧ LieRing.IsNilpotent A ∧
      (∀ H ∈ D, ∃ X ∈ D₀, c (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) = H) ∧
      (∀ j, ∃ X ∈ D₀, ∃ k : K,
        (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k)
            (Complex.I ⊗ₜ[ℝ] Z j) ∨
        (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k)
            (Complex.I ⊗ₜ[ℝ] Z j)) ∧
      ∀ X ∈ D₀, ∃ j, ∃ k : K,
        (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k)
            (Complex.I ⊗ₜ[ℝ] Z j) ∨
        (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k)
            (Complex.I ⊗ₜ[ℝ] Z j) := by
  intro d a A c D₀
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker f hf
  have hci : Function.Injective c := injective_complexification_of_injective d.toLinearMap hdi
  have hnil : LieRing.IsNilpotent A := isNilpotent_complexified_comap_of_injective d hdi b
  have hctmul (s : ℂ) (X : GroupLieAlgebra IK K) :
      c (s ⊗ₜ[ℝ] X) = s ⊗ₜ[ℝ] d X := by
    change d.toLinearMap.baseChange ℂ (s ⊗ₜ[ℝ] X) = s ⊗ₜ[ℝ] d X
    rw [LinearMap.baseChange_tmul]
    rfl
  have hnat (k : K) (z : ℂ ⊗[ℝ] GroupLieAlgebra IK K) :
      c (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k) z) =
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (f k)) (c z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s X =>
      rw [complexificationLieEquiv_tmul, hctmul, hctmul, complexificationLieEquiv_tmul]
      congr 1
      exact LieGroups.homLieDifferential_adjoint f hf k X
    | add z w hz hw => simp only [map_add, hz, hw]
  have hmk (H : ℂ ⊗[ℝ] GroupLieAlgebra IG G) (hH : H ∈ D)
      (w : ℂ ⊗[ℝ] GroupLieAlgebra IK K) (hew : c w = H) :
      ∃ X ∈ D₀, c (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) = H ∧ (X : _) = w := by
    have hw : w ∈ A :=
      (mem_complexified_comap_iff d b w).mp (hew.symm ▸ hD hH)
    let X : A := ⟨w, hw⟩
    refine ⟨X, ?_, hew, rfl⟩
    change c w ∈ D
    rw [hew]
    exact hH
  have hlift (H : ℂ ⊗[ℝ] GroupLieAlgebra IG G) (hH : H ∈ D) (j : J) (k : K)
      (he : H = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (f k))
          (Complex.I ⊗ₜ[ℝ] d (Z j)) ∨
        H = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (f k))
          (Complex.I ⊗ₜ[ℝ] d (Z j))) :
      ∃ X ∈ D₀, c (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) = H ∧
        ((X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k)
            (Complex.I ⊗ₜ[ℝ] Z j) ∨
        (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k)
            (Complex.I ⊗ₜ[ℝ] Z j)) := by
    rcases he with he | he
    · obtain ⟨X, hX, hcX, hXw⟩ := hmk H hH
        (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k)
          (Complex.I ⊗ₜ[ℝ] Z j)) (by
            rw [hnat, hctmul]
            exact he.symm)
      exact ⟨X, hX, hcX, Or.inl hXw⟩
    · obtain ⟨X, hX, hcX, hXw⟩ := hmk H hH
        (-complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k)
          (Complex.I ⊗ₜ[ℝ] Z j)) (by
            rw [map_neg, hnat, hctmul]
            exact he.symm)
      exact ⟨X, hX, hcX, Or.inr hXw⟩
  refine ⟨hci, hnil, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨j, k, he⟩ := hconverse H hH
    obtain ⟨X, hX, hcX, _⟩ := hlift H hH j k he
    exact ⟨X, hX, hcX⟩
  · intro j
    obtain ⟨H, hH, k, he⟩ := hforward j
    obtain ⟨X, hX, _, heX⟩ := hlift H hH j k he
    exact ⟨X, hX, k, heX⟩
  · intro X hX
    obtain ⟨j, k, he⟩ := hconverse (c (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K)) hX
    refine ⟨j, k, ?_⟩
    rcases he with he | he
    · left
      apply hci
      rw [hnat, hctmul]
      exact he
    · right
      apply hci
      rw [map_neg, hnat, hctmul]
      exact he

end Langlands.RealCoveringGroups
