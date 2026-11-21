import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBReferenceRootCompactProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalProjectedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups

/-! The compact product in the paired coordinates of the original
covered group of type B. -/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal LieModule Matrix Module RootPairing RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan

variable {V E X H G L R : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] {I : ModelWithCorners ℝ V X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace H]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]

local notation "𝔤" => GroupLieAlgebra I G
local notation "J[" m "]" => Fin (m + 1)
local notation "T[" m "]" => Unit ⊕ J[m]
local notation "M[" m "]" => Matrix (T[m] ⊕ J[m]) (T[m] ⊕ J[m]) ℝ
local notation "SO[" J "]" => Matrix.specialOrthogonalGroup J ℝ

local instance typeBOriginalProductSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance typeBOriginalProductTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ V)

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7500000 in
/-- The compact product comparison for the given normalized root family.
The short reference root is chosen to have nontrivial projection in the
original group. The other two reference roots are long by their weights. -/
theorem exists_typeB_coverCompact_product_of_original_coordinates
    {m : ℕ} (hm : 1 ≤ m) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB J[m] ℝ)]
    (C : AlgebraicDoubleCover G E) (hC : IsCoveringMap (C.proj : E → G))
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    {IK : ModelWithCorners ℝ H H}
    [ChartedSpace H (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
    [PathConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (γ : a.root → ℝ → C.preimage (cartanFixedSubgroup θ))
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := IK) a
      (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) θ hs hi α (φ α))
    (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := IK)
      (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) (φ α) (γ α))
    (f : G →* M[m]ˣ) (hf : ContMDiff I 𝓘(ℝ, M[m]) ∞ f)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T[m] J[m] ℝ)
    (hd : ∀ v, matrixGroupLieDifferential f hf v = (d v : M[m]))
    (hθd : ∀ v, (d (mulAutDifferential θ hs hi v) : M[m]) = -(d v : M[m])ᵀ)
    (x : a ≃ₗ[ℝ] (J[m] → ℝ))
    (hx : ∀ v : a, (d (v : 𝔤) : M[m]) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x v))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x v))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J[m] ℝ)).root)
    (hu : ∀ (α : a.root) (v : a), α.1 v = (u α).1 (typeBDiagonalLinearEquiv (-(x v))))
    (c : cartanFixedSubgroup θ →* (SO[T[m]] × SO[J[m]]))
    (hc : IsCoveringMap (c : _ → _)) (hcs : Function.Surjective c)
    (hblock : ∀ k : cartanFixedSubgroup θ, (f (k : G) : M[m]) = orthogonalProductBlockMatrix (c k))
    (CL : AlgebraicDoubleCover SO[T[m]] L) (CR : AlgebraicDoubleCover SO[J[m]] R)
    (hL : IsCoveringMap (CL.proj : L → _)) (hR : IsCoveringMap (CR.proj : R → _))
    (α₀ : a.root) (j₀ : J[m]) (hα₀ : ∀ v : a, α₀.1 v = x v j₀)
    (hshort : C.proj (γ α₀ Real.pi : E) ≠ 1)
    (hper : ∀ α,
      let B := (IsKilling.rootSystem a).posRootForm ℤ
      let M := ∀ β, B.rootLength β ≤ B.rootLength α
      (M → (γ α (2 * Real.pi) : E) = C.z) ∧ (¬ M → (γ α (2 * Real.pi) : E) = 1)) :
    let D := preimageCover C (cartanFixedSubgroup θ)
    ∃ e : (L × R) ≃ₜ* C.preimage (cartanFixedSubgroup θ),
      (∀ k, c (D.proj (e k)) = (CL.proj k.1, CR.proj k.2)) ∧
      e (CL.z, 1) = γ α₀ Real.pi ∧ e (CL.z, CR.z) = D.z := by
  classical
  intro D
  let p := c.comp D.proj
  have hps : Function.Surjective p := hcs.comp D.surjective
  have hp : IsCoveringMap (p : C.preimage (cartanFixedSubgroup θ) → _) :=
    LieGroups.isCoveringMap_hom_of_isLocalHomeomorph p
      (hc.isLocalHomeomorph.comp (preimage_proj_isCoveringMap C _ hC).isLocalHomeomorph) hps
  have hz : D.proj D.z = 1 := (D.kernel_iff D.z).mpr (Or.inr rfl)
  have hshort' : D.proj (γ α₀ Real.pi) ≠ 1 := fun h ↦ hshort (congrArg Subtype.val h)
  let Q := IsKilling.rootSystem a
  obtain ⟨b, hb, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x u hu
  have hα₀' : Q.root α₀ = b j₀ := LinearMap.ext (fun v ↦ (hα₀ v).trans (hb j₀ v).symm)
  have hother : ∃ j₁ : J[m], j₀ ≠ j₁ := by
    let : Nontrivial J[m] := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    exact exists_ne j₀ |>.imp (fun _ h ↦ Ne.symm h)
  obtain ⟨j₁, hj₁⟩ := hother
  obtain ⟨q₀, hq₀, hq₁⟩ := exists_typeA_planeIndexEquiv j₀ j₁ hj₁
  let idG := MonoidHom.id G
  have hid (v : 𝔤) : LieGroups.homLieDifferential (I := I) (J := I) idG v = v :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := I) (G := G)) v
  have hidS : Function.Surjective (LieGroups.homLieDifferential (I := I) (J := I) idG) :=
    fun v ↦ ⟨v, hid v⟩
  have hDf (v : 𝔤) : matrixGroupLieDifferential f hf v =
      (d (LieGroups.homLieDifferential (I := I) (J := I) idG v) : M[m]) := by
    rw [hid, hd]
  obtain ⟨e, e', q, hlong, β₀, hβ₀, hβproj⟩ := exists_typeB_referenceCompactCurves_with_weights
    (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) a θ hs hi ha
    φ hφ γ hγ d hθd x hx u hu q₀ idG contMDiff_id Function.injective_id hidS f hf hDf
    (fun α t ↦ C.proj (γ α t : E)) (fun _ _ ↦ rfl)
    (fun α t ↦ p (γ α t)) (fun α t ↦ hblock (D.proj (γ α t)))
  have hβ : β₀ = α₀ := by
    apply Subtype.ext
    ext v
    rw [hβ₀, hq₀, hα₀]
  subst β₀
  refine exists_typeB_coverCompact_product_from_reference_roots hm CL CR hL hR
    p hp hps D.proj D.z D.z_ne_one D.z_mul_z hz Q b hroots γ
    (fun α ↦ (hγ α).1.continuous) (fun α ↦ (hγ α).2.1)
    (fun α ↦ (hγ α).2.2.1) ?_ α₀ j₀ hα₀' hshort' e e' q ?_ ?_
  · intro α
    exact ⟨fun h ↦ Subtype.ext ((hper α).1 h), fun h ↦ Subtype.ext ((hper α).2 h)⟩
  · rcases hβproj with h | h
    · exact ⟨1, Or.inl rfl, fun t ↦ by simpa [orthogonalDoubledPlaneRotation] using h t⟩
    · exact ⟨-1, Or.inr rfl, fun t ↦ by simpa [orthogonalDoubledPlaneRotation] using h t⟩
  · intro δ hδ
    obtain ⟨α, ⟨s, hs, he⟩, hproj⟩ := hlong δ hδ
    refine ⟨α, ⟨j₀, j₁, hj₁, s, hs, ?_⟩, ?_⟩
    · apply LinearMap.ext
      intro v
      change α.1 v = _
      simpa only [hq₀, hq₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hb] using he v
    · rcases hproj with h | h
      · exact ⟨1, Or.inl rfl, fun t ↦ by simpa [orthogonalPairedPlaneRotation] using h t⟩
      · exact ⟨-1, Or.inr rfl, fun t ↦ by simpa [orthogonalPairedPlaneRotation] using h t⟩

end Langlands.RealCoveringGroups

