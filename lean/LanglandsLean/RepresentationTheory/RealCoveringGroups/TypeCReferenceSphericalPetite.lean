import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticReferenceIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticDiagonalExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalGraphCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalSphericalIdentity

/-! # Spherical petite types on the symplectic reference group -/

noncomputable section

open LieAlgebra LieModule LieGroups Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_symplecticDiagonalCartan isTriangularizable_symplecticDiagonalCartan

variable {E V W G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {n : ℕ}

local notation "I" => 𝓘(ℝ, E)
local notation "Iₖ" => 𝓘(ℝ, V)
local notation "𝔤" => GroupLieAlgebra I G
local notation "J" => Fin (n + 1)
local notation "M" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J ℝ
local notation "Aₘ" => symplecticDiagonalMatrixSubgroup J
local notation "Kₘ" => symplecticOrthogonalSubgroup J
local notation "I₀" => 𝓘(ℝ, W)

local instance (priority := 2000) typeCReferenceMatrixTopology : TopologicalSpace M :=
  let m : NormedAddCommGroup M := inferInstance
  m.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance typeCReferenceMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _
local instance typeCReferenceFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)
local instance typeCReferenceKilling : IsKilling ℝ 𝔰𝔭 := isKilling_sp

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7800000 in
/-- The symplectic reference realization with its actual diagonal and
compact subgroups has both spherical assertions for the prescribed
family and realizes every prescribed quarter-turn class.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_typeCReference_sphericalPetite_with_quarter_turns
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f) (hfi : Function.Injective f)
    (hSp : ∀ g, (f g : M) ∈ Matrix.symplecticGroup J ℝ)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hd : ∀ X, (d X : M) = matrixGroupLieDifferential f hf X)
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ)
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup Iₖ ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)] [ConnectedSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff Iₖ I ∞ (cartanFixedSubgroup θ).subtype)
    [ChartedSpace W Kₘ] [LieGroup I₀ ∞ Kₘ]
    (c : ↥(cartanFixedSubgroup θ) ≃* Kₘ)
    (hc : ContMDiff Iₖ I₀ ∞ c) (hci : ContMDiff I₀ Iₖ ∞ c.symm)
    (hcval : ∀ k, (f k.val : M) = (c k).val.val) :
    let a := symplecticDiagonalCartan.comap d.toLieHom
    let : IsKilling ℝ 𝔤 := d.symm.isKilling
    let : a.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv d symplecticDiagonalCartan
    let : IsTriangularizable ℝ a 𝔤 := isTriangularizable_comap_lieEquiv d symplecticDiagonalCartan
    let K := cartanFixedSubgroup θ
    let A := Subgroup.centralizer (exponentialSubgroup («M» := I) a.toSubmodule : Set G)
    Finite ↥(A ⊓ K) ∧
    (∀ H : a, mulAutDifferential θ hs hi (H : 𝔤) = -(H : 𝔤)) ∧
    ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤),
      (∀ α, IsNormalizedRootHom (IG := I) (IC := Iₖ) a K.subtype θ hs hi α (φ α)) →
      ∀ (γ : a.root → ℝ → K)
        (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := Iₖ) K.subtype (φ α) (γ α)),
        let N := K ⊓ Subgroup.normalizer (A : Set G)
        let P := IsKilling.rootSystem a
        let Z := fun α ↦ rootCompactGenerator («I» := Iₖ) (γ α) (hγ α).2.1
        ∃ (b : P.Base) (w : N ⧸ A.subgroupOf N ≃* P.weylGroup) (v : a.root → N),
          (∀ α, (v α).val = (γ α (Real.pi / 2)).val) ∧
          (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx P α) ∧
          SphericalPetiteClassification P b A K Z w := by
  classical
  intro a _ _ _ K A
  letI : CompactSpace Kₘ := c.surjective.compactSpace hc.continuous
  letI : ConnectedSpace Kₘ := c.surjective.connectedSpace hc.continuous
  letI : IsTopologicalGroup ↥Kₘ := topologicalGroup_of_lieGroup I₀ ∞
  let F : G →* Sp :=
    { toFun := fun x ↦ ⟨(f x : M), hSp x⟩
      map_one' := Subtype.ext (congrArg Units.val f.map_one)
      map_mul' := fun x y ↦ Subtype.ext (congrArg Units.val (f.map_mul x y)) }
  have hFi : Function.Injective F := fun x y h ↦ hfi (Units.ext (congrArg Subtype.val h))
  have hCompact (k : K) : F k.val = (c k).val := Subtype.ext (hcval k)
  have hdiag (X : 𝔤) : X ∈ a ↔ (d X : M).IsDiag := Iff.rfl
  have hneg (H : a) : mulAutDifferential θ hs hi (H : 𝔤) = -(H : 𝔤) := by
    apply d.injective
    apply Subtype.ext
    have hT : (d (H : 𝔤) : M)ᵀ = (d (H : 𝔤) : M) := by
      rw [← ((hdiag H.val).mp H.property).diagonal_diag, Matrix.diagonal_transpose]
    change (d (mulAutDifferential θ hs hi (H : 𝔤)) : M) = (d (-(H : 𝔤)) : M)
    rw [hθd, hT, map_neg] <;> rfl
  let p := MonoidHom.id G
  have hp (X : 𝔤) : homLieDifferential («I» := I) («J» := I) p X = X :=
    DFunLike.congr_fun (homLieDifferential_id («I» := I) (G := G)) X
  have hps : Function.Surjective (homLieDifferential («I» := I) («J» := I) p) :=
    fun X ↦ ⟨X, hp X⟩
  have hA : A.comap p = (Aₘ).comap F := by
    have heq := symplecticGraph_comap_diagonal_eq_comap_expCentralizer
      p contMDiff_id hps f hf F (fun _ ↦ rfl) d
      (fun X ↦ (hd X).symm.trans (congrArg (fun Y ↦ (d Y : M)) (hp X).symm)) a hdiag
    have ha : (a.toSubmodule : Set 𝔤) = (a : Set 𝔤) := rfl
    simpa only [A, exponentialSubgroup, ha, Subgroup.centralizer_closure] using heq.symm
  have hExp (X : 𝔤) : (f (lieGroupExp («I» := I) X) : M) = NormedSpace.exp (d X : M) := by
    rw [lieGroupExp_naturality f hf, units_val_lieGroupExp]
    exact congrArg (fun Y : M ↦ NormedSpace.exp Y) (hd X).symm
  have hF : Aₘ ≤ F.range := by
    intro x hx
    obtain ⟨k, H, _, _, h⟩ := exists_compactSymplectic_mul_exp_of_mem_diagonal x hx
    refine ⟨(c.symm k).val * lieGroupExp («I» := I) (d.symm H), ?_⟩
    apply Subtype.ext
    rw [F.map_mul]
    change (F (c.symm k).val : M) * (f (lieGroupExp («I» := I) (d.symm H)) : M) = (x : M)
    rw [hCompact, c.apply_symm_apply, hExp, d.apply_symm_apply]
    exact h.symm
  have hKₘ : K.map F = Kₘ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [show F y = (c ⟨y, hy⟩).val from hCompact ⟨y, hy⟩]
      exact (c ⟨y, hy⟩).property
    · intro hx
      let k : Kₘ := ⟨x, hx⟩
      exact ⟨(c.symm k).val, (c.symm k).property,
        (hCompact (c.symm k)).trans (congrArg Subtype.val (c.apply_symm_apply k))⟩
  letI : Finite ↥(Aₘ ⊓ Kₘ) := finite_typeCCompactCartanIntersection
  have hfinite : Finite ↥(A ⊓ K) := by
    have hAc : A = (Aₘ).comap F := by simpa only [p, Subgroup.comap_id] using hA
    let j (x : ↥(A ⊓ K)) : ↥(Aₘ ⊓ Kₘ) := by
      refine ⟨F x.val, ?_, ?_⟩
      · change x.val ∈ (Aₘ).comap F
        rw [← hAc]
        exact x.property.1
      · rw [← hKₘ]
        exact ⟨x.val, x.property.2, rfl⟩
    exact Finite.of_injective j (fun x y h ↦ Subtype.ext (hFi (congrArg Subtype.val h)))
  refine ⟨hfinite, hneg, ?_⟩
  intro φ hφ γ hγ N P Z
  let c₀ : K ≃ₘ⟮Iₖ, I₀⟯ ↥Kₘ :=
    { toEquiv := c.toEquiv, contMDiff_toFun := hc, contMDiff_invFun := hci }
  let p₀ := MonoidHom.id ↥K
  have hp₀ : IsLocalDiffeomorph Iₖ Iₖ ∞ p₀ := (Diffeomorph.refl Iₖ ↥K ∞).isLocalDiffeomorph
  have hpker : p.ker ≤ Subgroup.center G := by
    rw [p.ker_eq_bot_iff.mpr Function.injective_id]
    exact bot_le
  have hFker : F.ker ≤ Subgroup.center G := by
    rw [F.ker_eq_bot_iff.mpr hFi]
    exact bot_le
  have hγExp (α : a.root) (t : ℝ) : (c (γ α t)).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : M)) := by
    have h := oneParameter_eq_lieGroupExp (hK.comp (hγ α).1)
      (show K.subtype (γ α 0) = 1 by rw [(hγ α).2.1, map_one])
      (fun s t ↦ (congrArg K.subtype ((hγ α).2.2.1 s t)).trans (map_mul K.subtype _ _)) t
    change (γ α t).val = lieGroupExp («I» := I)
      (t • mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ K.subtype (γ α s)) 0 (1 : ℝ)) at h
    rw [(hγ α).2.2.2] at h
    rw [← hcval, h, hExp]
    simp only [map_smul] <;> rfl
  obtain ⟨w, b, v, hv, hw, hclass⟩ := exists_typeC_sphericalPetite_of_compactComparison
    (n := n) («I» := I) («J» := Iₖ) contMDiff_symplecticOrthogonalSubgroup_entry p F A K K
    (fun x _ ↦ ⟨x, rfl⟩) hF hA hpker hFker (Subgroup.map_id K) hKₘ
    p₀ (fun _ ↦ rfl) hp₀ c.toMonoidHom (fun k ↦ (hCompact k).symm) c₀.isLocalDiffeomorph
    K.subtype d a hdiag θ hs hi hneg φ hφ γ (fun α ↦ (hγ α).2.1) (fun α ↦ (hγ α).1) hγExp
  exact ⟨b, w, v, hv, hw, hclass⟩

end Langlands.RealCoveringGroups
