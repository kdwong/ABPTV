import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCentralImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedWeylReflection

/-! # Spherical petite types for the type C compact comparison -/

noncomputable section

open Matrix LieAlgebra LieModule LieGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G V S K V₀ V₁ V₂ D C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace S]
  {J : ModelWithCorners ℝ V S} [Group K] [TopologicalSpace K] [ChartedSpace S K]
  [LieGroup J ∞ K] [CompactSpace K]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [Group D] [TopologicalSpace D] [Group C] [TopologicalSpace C]

local notation "𝔤" => GroupLieAlgebra I G
local instance : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ E)
local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

variable {n : ℕ}
local notation "Idx" => Fin (n + 1)
local notation "Mat" => Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℝ
local notation "Sp" => (Matrix.symplecticGroup Idx ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp Idx ℝ
local notation "Kₘ" => symplecticOrthogonalSubgroup Idx
local notation "Aₘ" => symplecticDiagonalMatrixSubgroup Idx

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The prescribed matrix exponential comparison gives both spherical
petite assertions for the other compact image. The same isomorphism of
Weyl quotients transports the prescribed quarter-turn representatives.

Blueprint: unitary_shimura.type_c_spherical_multiplicity_from_table
-/
theorem exists_typeC_sphericalPetite_of_compactComparison
    [ConnectedSpace ↥Kₘ] [IsTopologicalGroup ↥Kₘ]
    [ChartedSpace V₂ ↥Kₘ] [LieGroup 𝓘(ℝ, V₂) ∞ ↥Kₘ] [CompactSpace ↥Kₘ]
    (hEntry : ∀ p q, ContMDiff 𝓘(ℝ, V₂) 𝓘(ℝ, ℝ) ∞ (fun g : Kₘ ↦ g.val.val p q))
    (p : D →* C) (F : D →* Sp) (A : Subgroup C) (K₀ : Subgroup C) (L : Subgroup D)
    (hp : A ≤ p.range) (hF : Aₘ ≤ F.range) (hA : A.comap p = (Aₘ).comap F)
    (hpc : p.ker ≤ Subgroup.center D) (hFc : F.ker ≤ Subgroup.center D)
    (hK₀ : L.map p = K₀) (hKₘ : L.map F = Kₘ)
    [ChartedSpace V₀ L] [LieGroup 𝓘(ℝ, V₀) ∞ L] [CompactSpace L]
    [ChartedSpace V₁ K₀] [LieGroup 𝓘(ℝ, V₁) ∞ K₀] [CompactSpace K₀]
    (p₀ : L →* K₀) (hp₀ : ∀ x : L, (p₀ x).val = p x.val)
    (hd₀ : IsLocalDiffeomorph 𝓘(ℝ, V₀) 𝓘(ℝ, V₁) ∞ p₀)
    (F₀ : L →* Kₘ) (hF₀ : ∀ x : L, (F₀ x).val = F x.val)
    (hdₘ : IsLocalDiffeomorph 𝓘(ℝ, V₀) 𝓘(ℝ, V₂) ∞ F₀)
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤] (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : Mat).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := J) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → L) (hγ₀ : ∀ α, γ α 0 = 1)
    (hγ : ∀ α, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V₀) ∞ (γ α))
    (hExp : ∀ α t, (F₀ (γ α t)).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : Mat))) :
    let Q := IsKilling.rootSystem a
    let N₀ := K₀ ⊓ Subgroup.normalizer (A : Set C)
    let β (α : a.root) := p₀ ∘ γ α
    let Z₀ (α : a.root) := rootCompactGenerator (I := 𝓘(ℝ, V₁)) (β α) (by simp [β, hγ₀ α])
    ∃ (w : N₀ ⧸ A.subgroupOf N₀ ≃* Q.weylGroup) (B : Q.Base)
        (v : a.root → N₀),
      (∀ α, (v α).val = (β α (Real.pi / 2)).val) ∧
      (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q α) ∧
      SphericalPetiteClassification Q B A K₀ Z₀ w := by
  classical
  intro Q N₀ β Z₀
  let η (α : a.root) := F₀ ∘ γ α
  have hη (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V₂) ∞ (η α) :=
    hdₘ.contMDiff.comp (hγ α)
  obtain ⟨w, B, _, hquarter, heq, hind⟩ :=
    exists_typeC_sphericalPetite_eq_WeylPetite_and_individual_of_matrix_exponential
      hEntry b d a hdiag θ hθ hθi hneg φ hφ η hExp hη
  let Z (α : a.root) := rootCompactGenerator (I := 𝓘(ℝ, V₀)) (γ α) (hγ₀ α)
  let Zₘ (α : a.root) := rootCompactGenerator (I := 𝓘(ℝ, V₂)) (η α)
    (symplecticCompactMatrixExponential_zero (η α) _ (hExp α))
  let Nₘ := Kₘ ⊓ Subgroup.normalizer (Aₘ : Set Sp)
  have hclass : SphericalPetiteClassification Q B Aₘ Kₘ Zₘ w := ⟨heq, hind⟩
  have hDZ₀ : (fun α ↦ homLieDifferential (I := 𝓘(ℝ, V₀)) (J := 𝓘(ℝ, V₁)) p₀ (Z α)) = Z₀ :=
    funext fun α ↦ (rootCompactGenerator_comp_monoidHom p₀ hd₀.contMDiff (γ α) (hγ α) (hγ₀ α)).symm
  have hDZₘ : (fun α ↦ homLieDifferential (I := 𝓘(ℝ, V₀)) (J := 𝓘(ℝ, V₂)) F₀ (Z α)) = Zₘ :=
    funext fun α ↦ (rootCompactGenerator_comp_monoidHom F₀ hdₘ.contMDiff (γ α) (hγ α) (hγ₀ α)).symm
  obtain ⟨q, hq, htransfer⟩ := exists_sphericalPetiteClassification_iff_of_common_central_cover
    Q B p F A Aₘ hp hF hA hpc hFc L K₀ Kₘ hK₀ hKₘ p₀ hp₀ hd₀ F₀ hF₀ hdₘ Z
  have htransfer' := htransfer w
  change SphericalPetiteClassification Q B A K₀ _ (q.trans w) ↔
    SphericalPetiteClassification Q B Aₘ Kₘ _ w at htransfer'
  rw [hDZ₀, hDZₘ] at htransfer'
  choose y hy hw using hquarter
  have hy' (α : a.root) : F (γ α (Real.pi / 2)).val = (y α : Nₘ).val :=
    (hF₀ _).symm.trans (congrArg Subtype.val (hy α).symm)
  have hnₘ : Subgroup.normalizer ((Aₘ).comap F : Set D) =
      (Subgroup.normalizer (Aₘ : Set Sp)).comap F :=
    (Subgroup.comap_normalizer_eq_of_le_range hF).symm
  have hn₀ : Subgroup.normalizer (A.comap p : Set D) =
      (Subgroup.normalizer (A : Set C)).comap p :=
    (Subgroup.comap_normalizer_eq_of_le_range hp).symm
  have hnorm (α : a.root) : (γ α (Real.pi / 2)).val ∈
      Subgroup.normalizer (A.comap p : Set D) := by
    rw [hA, hnₘ, Subgroup.mem_comap, hy' α]
    exact (y α).property.2
  let z (α : a.root) : ↥(L ⊓ Subgroup.normalizer (A.comap p : Set D)) :=
    ⟨(γ α (Real.pi / 2)).val, (γ α (Real.pi / 2)).property, hnorm α⟩
  let v (α : a.root) : N₀ :=
    ⟨(β α (Real.pi / 2)).val, (β α (Real.pi / 2)).property, by
      change (p₀ (γ α (Real.pi / 2))).val ∈ Subgroup.normalizer (A : Set C)
      rw [hp₀]
      change (γ α (Real.pi / 2)).val ∈ (Subgroup.normalizer (A : Set C)).comap p
      rw [← hn₀]
      exact hnorm α⟩
  refine ⟨q.trans w, B, v, fun _ ↦ rfl, fun α ↦ ?_, htransfer'.mpr hclass⟩
  rw [MulEquiv.trans_apply, hq (z α) (v α) (y α) (hp₀ _).symm (hy' α)]
  exact hw α

end Langlands.RealCoveringGroups
