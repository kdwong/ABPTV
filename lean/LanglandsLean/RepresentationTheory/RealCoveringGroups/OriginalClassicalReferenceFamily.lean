import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimplePetiteReference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRootPairingEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductSphericalPetiteClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSimplePetiteReference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductivePetiteReferenceCartan

/-! # The full classical reference with the original normalized family -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open LieAlgebra LieModule LieGroups RootPairing
open scoped ContDiff Manifold

set_option quotPrecheck false in
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _) : Subgroup _)
set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ (A).subgroupOf (N[A, K])

variable (T : SemisimplePetiteReference)

local notation "I" => 𝓘(ℝ, T.E)
local notation "J" => 𝓘(ℝ, T.V)
local notation "𝔱" => GroupLieAlgebra I T.G
local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- Transport the given normalized family to the exact semisimple
reference group and express both assertions on the source root pairing.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_semisimpleReference_sphericalPetite_of_prescribed_roots
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D] [IsKilling ℝ D]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
    (u : D ≃ₗ⁅ℝ⁆ 𝔱) (hu : a.map u.toLieHom = T.cartan)
    (ξ : D ≃ₗ⁅ℝ⁆ D)
    (hξ : ∀ X, u (ξ X) = mulAutDifferential T.θ T.smooth T.smoothInv (u X))
    (φ : a.root → 𝔰 →ₗ⁅ℝ⁆ D) (hn : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace D (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ξ (φ α X)) :
    let P := IsKilling.rootSystem a
    ∃ (γ : a.root → ℝ → T.K)
      (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := J) T.K.subtype
        (u.toLieHom.comp (φ α)) (γ α))
      (b : P.Base) (w : W[T.A, T.K] ≃* P.weylGroup) (v : a.root → N[T.A, T.K]),
      (∀ α, (v α).val = (γ α (Real.pi / 2)).val) ∧
      (∀ α, w (QuotientGroup.mk (v α)) = weylGroup.ofIdx P α) ∧
      SphericalPetiteClassification («I» := J) P b T.A T.K
        (fun α ↦ rootCompactGenerator («I» := J) (γ α) (hγ α).2.1) w := by
  classical
  intro P
  letI : FiniteDimensional ℝ 𝔱 := inferInstanceAs (FiniteDimensional ℝ T.E)
  let Q := IsKilling.rootSystem T.cartan
  let f := u.ofSubalgebras a T.cartan hu
  let c := f.symm.toLinearEquiv
  obtain ⟨e, _, hspace, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv a T.cartan u hu
  have hc (Y : T.cartan) : u (c Y : D) = (Y : 𝔱) :=
    congrArg Subtype.val (f.apply_symm_apply Y)
  have heval (α : a.root) (Y : T.cartan) : (e.indexEquiv α).1 Y = α.1 (c Y) := by
    obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
    have hY := (hspace α X).mpr hX
    have huX : u X ≠ 0 := fun h ↦ hXne (u.injective (h.trans u.map_zero.symm))
    apply smul_left_injective ℝ huX
    have h₁ : ⁅(Y : 𝔱), u X⁆ = (e.indexEquiv α).1 Y • u X :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hY Y
    calc
      (e.indexEquiv α).1 Y • u X = ⁅(Y : 𝔱), u X⁆ := h₁.symm
      _ = ⁅u (c Y : D), u X⁆ := congrArg (fun U : 𝔱 ↦ ⁅U, u X⁆) (hc Y).symm
      _ = u ⁅(c Y : D), X⁆ := (u.map_lie (c Y : D) X).symm
      _ = u (α.1 (c Y) • X) :=
        congrArg u (IsKilling.lie_eq_smul_of_mem_rootSpace hX (c Y))
      _ = α.1 (c Y) • u X := u.toLinearEquiv.map_smul (α.1 (c Y)) X
  obtain ⟨hψ, η, hη, _⟩ := exists_reference_normalizedRootRotations u ξ T.θ T.smooth T.smoothInv
    hξ T.K T.fixed T.smoothK a T.cartan c hc e.indexEquiv heval φ hn hH hE hτ
  obtain ⟨b₀, w₀, v₀, hv₀, hw₀, hclass⟩ := T.spherical _ hψ η hη
  let d := RootPairing.Equiv.symm P Q e
  let w := w₀.trans d.weylGroupEquiv
  let γ (α : a.root) := η (e.indexEquiv α)
  have hγ (α : a.root) : IsNormalizedRootRotation (IG := I) (IK := J) T.K.subtype
      (u.toLieHom.comp (φ α)) (γ α) := by
    simpa only [γ, e.indexEquiv.symm_apply_apply] using hη (e.indexEquiv α)
  let v := v₀ ∘ e.indexEquiv
  let b := b₀.map d
  let Z (β : T.cartan.root) := rootCompactGenerator («I» := J) (η β) (hη β).2.1
  have hcomp : SphericalPetiteClassification («I» := J) P b T.A T.K Z w :=
    (sphericalPetiteClassification_iff_of_rootPairingEquiv d b₀ T.A T.K Z w₀).mp hclass
  refine ⟨γ, hγ, b, w, v, fun α ↦ hv₀ (e.indexEquiv α), ?_, ?_⟩
  · intro α
    change d.weylGroupEquiv (w₀ (QuotientGroup.mk (v₀ (e.indexEquiv α)))) = _
    rw [hw₀, d.weylGroupEquiv_ofIdx]
    exact congrArg (weylGroup.ofIdx P) (e.indexEquiv.symm_apply_apply α)
  · change SphericalPetiteClassification («I» := J) P b T.A T.K (Z ∘ e.indexEquiv) w
    exact (sphericalPetiteClassification_reindex_iff («I» := J) P b T.A T.K Z w
      e.indexEquiv e.indexEquiv.surjective).mpr hcomp

end

open LieAlgebra LieModule LieGroups Matrix RootPairing
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup

attribute [local instance] finiteDimensionalGroupLieAlgebra

local instance (priority := 2000) originalClassicalReferenceMatrixTopology
    {i : Type*} [Fintype i] [DecidableEq i] : TopologicalSpace (Matrix i i ℝ) :=
  let m : NormedAddCommGroup (Matrix i i ℝ) := inferInstance
  m.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance originalClassicalReferenceMatrixComplete
    {i : Type*} [Fintype i] [DecidableEq i] : CompleteSpace (Matrix i i ℝ) :=
  FiniteDimensional.complete ℝ _

set_option quotPrecheck false in
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _) : Subgroup _)
set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ (A).subgroupOf (N[A, K])
local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ

set_option maxHeartbeats 1500000 in
/-- The classification for a prescribed family of root rotations, including the Weyl
classes of its quarter turns. -/
def HasPrescribedSphericalPetiteClassification
    {H W rootIndex R X Y : Type*}
    [Group H] [TopologicalSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Fintype R] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing R ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (A K : Subgroup H) [ChartedSpace W K] [LieGroup 𝓘(ℝ, W) ∞ K] [CompactSpace K]
    (rootOf : rootIndex → R) (rotation : rootIndex → ℝ → K) (h₀ : ∀ i, rotation i 0 = 1) : Prop :=
  ∃ (Δ : P.Base) (w : W[A, K] ≃* P.weylGroup) (v : rootIndex → ↥(N[A, K])),
    (∀ i, (v i).val = (rotation i (Real.pi / 2)).val) ∧
    (∀ i, w (QuotientGroup.mk (v i)) = weylGroup.ofIdx P (rootOf i)) ∧
    SphericalPetiteClassification (I := 𝓘(ℝ, W)) P Δ A K
      (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, W)) (rotation i) (h₀ i)) w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12500000 in
/-- The full classical reference matches the original tangent Lie algebra,
Cartan and involution. Its spherical assertions use the prescribed original
root generators, transported by this same full tangent isomorphism.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_classical_reductive_reference_of_prescribed_roots
    {G E V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm) (hinv : Function.Involutive θ)
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    {r : ℕ} (R : G →* (Matrix (Fin r) (Fin r) ℝ)ˣ)
    (hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin r) (Fin r) ℝ) ∞ R)
    (hRi : Function.Injective R)
    (hRθ : ∀ x, (R (θ x) : Matrix (Fin r) (Fin r) ℝ) =
      (↑((R x)⁻¹) : Matrix (Fin r) (Fin r) ℝ)ᵀ)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : GroupLieAlgebra 𝓘(ℝ, E) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, E) G))
    (hAb : ∀ X Y : a, ⁅(X : GroupLieAlgebra 𝓘(ℝ, E) G),
      (Y : GroupLieAlgebra 𝓘(ℝ, E) G)⁆ = 0)
    (φ : a.root → 𝔰 →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ α, IsNormalizedRootHom (IC := 𝓘(ℝ, V)) a (cartanFixedSubgroup θ).subtype
      θ hs hi α (φ α)) :
    let 𝔤 := GroupLieAlgebra 𝓘(ℝ, E) G
    let D := derivedSeries ℝ 𝔤 1
    let aD := a.comap D.incl
    let : IsKilling ℝ D := isKilling_derivedSeries
    let : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
    let : IsTriangularizable ℝ aD D := Langlands.RootData.isTriangularizable_comap_ideal a D
    let P := IsKilling.rootSystem aD
    let n := Module.finrank ℝ (center ℝ 𝔤)
    let Z := Multiplicative (Fin n → ℝ)
    HasClassicalSimpleCartanTypes aD →
    ∃ T : SemisimplePetiteReference,
      let H := Z × T.G
      let M := 𝓘(ℝ, (Fin n → ℝ) × T.E)
      let J := 𝓘(ℝ, T.V)
      let : ChartedSpace ((Fin n → ℝ) × T.E) H :=
        inferInstanceAs (ChartedSpace (ModelProd (Fin n → ℝ) T.E) H)
      let : LieGroup M ∞ H :=
        (show M = (𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, T.E) from modelWithCornersSelf_prod).symm ▸
          inferInstanceAs (LieGroup ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, T.E)) ∞ H)
      let 𝔥 := GroupLieAlgebra M H
      let τ := (splitCenterInvolution (Fin n → ℝ)).prodCongr T.θ
      let A' := T.A.comap (MonoidHom.snd Z T.G)
      let K' := (⊥ : Subgroup Z).prod T.K
      ∃ (L : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥) (b : LieSubalgebra ℝ 𝔥)
        (hτ : ContMDiff M M ∞ τ) (hτi : ContMDiff M M ∞ τ.symm),
        HasCentralRadical ℝ 𝔥 ∧ b.IsCartanSubalgebra ∧
        (∀ X : b, mulAutDifferential τ hτ hτi (X : 𝔥) = -(X : 𝔥)) ∧
        (∀ X, X ∈ a ↔ L X ∈ b) ∧
        (∀ X, L (mulAutDifferential θ hs hi X) = mulAutDifferential τ hτ hτi (L X)) ∧
        cartanFixedSubgroup τ = K' ∧
        A' = Subgroup.centralizer (exponentialSubgroup (M := M) b.toSubmodule : Set H) ∧
        ∃ (m : ℕ) (Q : H →* (Matrix (Fin m) (Fin m) ℝ)ˣ),
          ContMDiff M 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ) ∞ Q ∧ Function.Injective Q ∧
          (∀ x, (Q (τ x) : Matrix (Fin m) (Fin m) ℝ) = (↑((Q x)⁻¹) : Matrix (Fin m) (Fin m) ℝ)ᵀ) ∧
          ∃ (s : ChartedSpace T.V K'),
            letI := s
            ∃ (hKL : LieGroup J ∞ K') (hKc : CompactSpace K') (hKn : ConnectedSpace K'),
              letI := hKL
              letI := hKc
              letI := hKn
              ContMDiff J M ∞ K'.subtype ∧
              ∃ (q : a.root ≃ aD.root) (η : a.root → ℝ → K') (hη₀ : ∀ α, η α 0 = 1),
                (∀ α (X : aD), (q α).1 X = α.1 ⟨X.val.val, X.property⟩) ∧
                (∀ α, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η α)) ∧ (∀ α s t, η α (s + t) = η α s * η α t) ∧
                (∀ α, mfderiv 𝓘(ℝ, ℝ) M (fun t ↦ K'.subtype (η α t)) 0 (1 : ℝ) =
                  L (normalizedRootGenerator (φ α))) ∧
                HasPrescribedSphericalPetiteClassification (W := T.V) P A' K' q.toFun η hη₀ := by
  classical
  intro 𝔤 D aD _ _ _ P n Z hClassical
  obtain ⟨T, ⟨u₀⟩⟩ := exists_semisimplePetiteReference_of_classicalTypes aD hClassical
  refine ⟨T, ?_⟩
  intro H M J _ _ 𝔥 τ A' K'
  let VZ := Fin n → ℝ
  let 𝔷 := GroupLieAlgebra 𝓘(ℝ, VZ) Z
  let 𝔱 := GroupLieAlgebra 𝓘(ℝ, T.E) T.G
  letI : IsTopologicalGroup H := topologicalGroup_of_lieGroup M ∞
  obtain ⟨d, b, hτ, hτi, hd, hb, hbCartan, hbSplit, hbAb, hbNeg, hbInv, hK', hA', m, Q,
    hQ, hQi, hQτ⟩ := exists_reductivePetiteReference_cartan n T
  letI := hbCartan
  letI := hbSplit
  letI : IsLieAbelian 𝔷 := realVectorGroup_isLieAbelian VZ
  let ζ := mulAutDifferential θ hs hi
  let ζ' := mulAutDifferential τ hτ hτi
  let eZ : center ℝ 𝔤 ≃ₗ[ℝ] 𝔷 := LinearEquiv.ofFinrankEq _ _ (by
    change n = Module.finrank ℝ (Fin n → ℝ)
    rw [Module.finrank_fin_fun])
  let uZ : center ℝ 𝔤 ≃ₗ⁅ℝ⁆ 𝔷 :=
    { eZ with
      map_lie' := by
        intro X Y
        change eZ ⁅X, Y⁆ = ⁅eZ X, eZ Y⁆
        rw [trivial_lie_zero (center ℝ 𝔤) (center ℝ 𝔤), map_zero, trivial_lie_zero 𝔷 𝔷] }
  obtain ⟨f, _, _, _, _⟩ := exists_reductiveLieEquiv_center_derived_of_splitCartan a ζ ha
  let bare := d.trans ((lieEquivProdCongr uZ u₀).symm.trans f)
  have hPos : (cartanForm (derivedLieEquiv ζ')).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_group τ hτ hτi Q hQi hQ.continuous hQτ
  have hRad : HasCentralRadical ℝ 𝔥 := hasCentralRadical_of_posDef_derived_cartanForm ζ' hPos
  obtain ⟨_, _, F, _, _, _, hFθ, hF⟩ := exists_original_localLieEquiv_matching_cartan
    θ hs hi hinv R hR hRi hRθ ζ' (mfderiv_one_involutive τ hτ hbInv) hPos
    b a hbNeg ha hbAb hAb bare
  let L := F.symm
  have hL (X : 𝔤) : X ∈ a ↔ L X ∈ b := by
    rw [← hF]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      change F.symm (F Y) ∈ b
      rw [F.symm_apply_apply]
      exact hY
    · intro hX
      exact ⟨L X, hX, F.apply_symm_apply X⟩
  have hLθ (X : 𝔤) : L (ζ X) = ζ' (L X) := by
    apply F.injective
    change F (F.symm (ζ X)) = F (ζ' (F.symm X))
    rw [hFθ, F.apply_symm_apply, F.apply_symm_apply]
  obtain ⟨u, hu, huCartan⟩ := exists_derivedLieEquiv_snd_of_splitCenter a T.cartan (L.trans d)
    (fun X ↦ (hL X).trans (hb (L X)))
  let ξ := derivedLieEquiv ζ
  have hξ (X : D) : u (ξ X) = mulAutDifferential T.θ T.smooth T.smoothInv (u X) := by
    have h₁ := congrArg (fun Y : 𝔥 ↦ (d Y).2) (hLθ (X : 𝔤))
    change ((L.trans d) (ξ X : D).val).2 = (d (ζ' (L (X : 𝔤)))).2 at h₁
    rw [hu (ξ X)] at h₁
    let Mₚ := (𝓘(ℝ, VZ)).prod 𝓘(ℝ, T.E)
    have hM : M = Mₚ := modelWithCornersSelf_prod
    have h₂ := congrArg Prod.snd
      (homLieDifferential_prodCongr (splitCenterInvolution VZ) T.θ
        (contMDiff_splitCenterInvolution VZ) T.smooth
        (show GroupLieAlgebra Mₚ H from L (X : 𝔤)))
    rw [groupLieAlgebraProdEquiv_apply] at h₂
    have h₃ : (L (X : 𝔤)).2 = u X := by
      have h : (d (L (X : 𝔤))).2 = u X := congrArg Prod.snd (hu X)
      rw [hd] at h
      exact h
    change (mfderiv Mₚ Mₚ τ 1 (L (X : 𝔤))).2 =
      mulAutDifferential T.θ T.smooth T.smoothInv (L (X : 𝔤)).2 at h₂
    rw [← hM] at h₂
    rw [h₃] at h₂
    refine h₁.trans ?_
    rw [hd]
    change (mulAutDifferential τ hτ hτi (L (X : 𝔤))).2 = _
    rw [mulAutDifferential_apply]
    exact h₂
  obtain ⟨q, hq⟩ := exists_rootEquiv_derivedCartan a
  let φD (β : aD.root) := sl2HomDerived (φ (q.symm β))
  have hφD (β : aD.root) : φD β ≠ 0 := (sl2HomDerived_ne_zero_iff _).mpr (hφ (q.symm β)).2.1
  have hH (β : aD.root) : φD β sl2H ∈ aD := (hφ (q.symm β)).2.2.1
  have hE (β : aD.root) : φD β sl2E ∈ weightSpace D (β.1 : aD → ℝ) := by
    apply (mem_weightSpace _ _).mpr
    intro H
    apply Subtype.ext
    have h := (mem_weightSpace _ _).mp (hφ (q.symm β)).2.2.2.1 ⟨H.val.val, H.property⟩
    have hr := hq (q.symm β) H
    rw [q.apply_symm_apply] at hr
    change ⁅H.val.val, φ (q.symm β) sl2E⁆ = β.1 H • φ (q.symm β) sl2E
    rw [hr]
    exact h
  have hT (β : aD.root) (X : 𝔰) : φD β (sl2NegativeTranspose X) = ξ (φD β X) :=
    (sl2HomDerived_cartan_iff ζ (φ (q.symm β))).mpr (hφ (q.symm β)).2.2.2.2.2 X
  obtain ⟨γD, hγD, Δ, w, vD, hvD, hwD, hcD⟩ :=
    exists_semisimpleReference_sphericalPetite_of_prescribed_roots T aD u huCartan ξ hξ φD hφD hH hE hT
  obtain ⟨hKc, hKn, s, hKL, hK, ηD, hη₀, hηs, hηm, _, hηd, w', vD', hv', hw', hc'⟩ :=
    exists_reductiveReference_sphericalPetite_of_semisimple n T P Δ γD (fun β ↦ (hγD β).1)
      (fun β ↦ (hγD β).2.1) (fun β ↦ (hγD β).2.2.1) w vD hvD hwD hcD
  letI : ChartedSpace T.V K' := s
  letI : LieGroup J ∞ K' := hKL
  letI : CompactSpace K' := hKc
  let generators (β : aD.root) : GroupLieAlgebra J K' := rootCompactGenerator (I := J) (ηD β) (hη₀ β)
  have hclass : SphericalPetiteClassification (I := J) P Δ A' K' (generators ∘ q) w' :=
    (sphericalPetiteClassification_reindex_iff (I := J) P Δ A' K' generators w' q q.surjective).mpr hc'
  refine ⟨L, b, hτ, hτi, hRad, hbCartan, hbNeg, hL, hLθ, hK', hA', m, Q, hQ, hQi, hQτ,
    s, hKL, hKc, hKn, hK, q, ηD ∘ q, fun α ↦ hη₀ (q α), hq, fun α ↦ hηs (q α),
    fun α ↦ hηm (q α), ?_, Δ, w', vD' ∘ q, fun α ↦ hv' (q α), fun α ↦ hw' (q α), hclass⟩
  intro α
  apply d.injective
  change d (mfderiv 𝓘(ℝ, ℝ) M (fun t ↦ K'.subtype (ηD (q α) t)) 0 (1 : ℝ)) =
    d (L (normalizedRootGenerator (φ α)))
  rw [hd, hηd (q α)]
  have hγ := (hγD (q α)).2.2.2
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, T.E) (fun t ↦ T.K.subtype (γD (q α) t)) 0 (1 : ℝ) =
    u (φD (q α) sl2CompactGenerator) at hγ
  rw [hγ]
  let X := φD (q α) sl2CompactGenerator
  have hgen : (X : 𝔤) = normalizedRootGenerator (φ α) := by
    change φ (q.symm (q α)) sl2CompactGenerator = φ α sl2CompactGenerator
    rw [q.symm_apply_apply]
  have hu' : d (L (X : 𝔤)) = (0, u X) := hu X
  exact hu'.symm.trans (congrArg (fun Y : 𝔤 ↦ d (L Y)) hgen)

end Langlands.RealCoveringGroups
