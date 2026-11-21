import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteForward
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRestrictionIntertwining
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityIrreducibility


/-! # Parametrization of genuine petite compact types -/

noncomputable section

open scoped ContDiff Manifold TensorProduct
open LieAlgebra LieModule CategoryTheory

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [IK.Boundaryless] [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]] [ConnectedSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] [(IsKilling.rootSystem a).IsNotG2]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ γ)

open RootPairing

local notation "Kₜ" => K̃[C, θ]
local notation "Q" => IsKilling.rootSystem a
local notation "𝔨" => GroupLieAlgebra IK Kₜ

open scoped MonoidAlgebra
set_option quotPrecheck false

local notation "Ac" => C.preimage (borelThetaIntersection θ B)
local notation "Mc" => C.preimage (compactCartanIntersection θ B)
local notation "N" => Kₜ ⊓ Subgroup.normalizer (Ac : Set E)
local notation "D" => (Ac).subgroupOf N
local notation "iM" => coveredCartanInclusion hR
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ Kₜ)

local instance petiteParametrizationRealModule {H : Type*} [Group H] (V : FDRep ℂ H) :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance petiteParametrizationScalarTower {H : Type*} [Group H] (V : FDRep ℂ H) :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4300000 in
set_option synthInstance.maxHeartbeats 60000 in
/-- The tensor restriction relation determines the bijection on genuine
petite compact classes and gives the Cartan and contravariant Weyl actions.

Blueprint: unitary_shimura.genuine_petite_compact_parametrization
-/
theorem exists_genuine_petite_compact_type_equiv
    [Finite Mc] [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra IG G)]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (Kₜ).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : G →* Rˣ) (hρ : ContMDiff IG 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (form : (Q).RootPositiveForm ℤ) (hlen : ∀ α β, form.rootLength α = form.rootLength β)
    (b : (Q).Base)
    (hZ : ∀ α, γ α (2 * Real.pi) = (preimageCover C (cartanFixedSubgroup θ)).z)
    (q : a.root → ↥N) (hq : ∀ α, iN (q α) = γ α (Real.pi / 2))
    (hqgen : Subgroup.closure (Set.range q) = ⊤)
    (w : ↥N ⧸ D ≃* (Q).weylGroup)
    (hw : ∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α)
    (hHalf : ∀ (δ : FDRep ℂ Mc), IsPseudosphericalMType hR δ.ρ →
      ∃ (μ₀ : Representation ℂ Kₜ δ) (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀),
        μ₀.comp iM = δ.ρ ∧ HasRepresentationLevelAtMost _ μ₀ hs (compactRootVectors hR) (1 / 2)) :
    let P : ObjectProperty (FDRep ℂ Kₜ) := fun μ ↦
      (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ.ρ ∧
      Representation.IsIrreducible μ.ρ ∧
      ∃ hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ,
        HasRepresentationLevelAtMost _ μ.ρ hs (compactRootVectors hR) 2
    let A := genuinePseudosphericalCartanRepresentations hR
    let W : ObjectProperty (FDRep ℂ (Q).weylGroup) := fun σ ↦
      Representation.IsIrreducible σ.ρ ∧ IsPetiteWeylRepresentation Q b σ.ρ
    let T (μ : P.FullSubcategory) (δ : A.FullSubcategory) (σ : W.FullSubcategory) :=
      ∃ (μ₀ : Representation ℂ Kₜ δ.obj)
        (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀),
        μ₀.comp iM = δ.obj.ρ ∧
        HasRepresentationLevelAtMost _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) ∧
        Nonempty (Representation.Equiv
          (normalizerTensorRepresentation D (μ₀.comp iN) ((Representation.dual σ.obj.ρ).comp w.toMonoidHom))
          (μ.obj.ρ.comp iN))
    ∃ e : Quotient (isIsomorphicSetoid P.FullSubcategory) ≃
        Quotient (isIsomorphicSetoid A.FullSubcategory) × Quotient (isIsomorphicSetoid W.FullSubcategory),
      (∀ μ, ∃ δ σ, T μ δ σ) ∧ (∀ δ σ, ∃ μ, T μ δ σ) ∧
      ∀ (μ : P.FullSubcategory) (δ : A.FullSubcategory) (σ : W.FullSubcategory)
        (μ₀ : Representation ℂ Kₜ δ.obj) (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
        (hδ : μ₀.comp iM = δ.obj.ρ),
        HasRepresentationLevelAtMost _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) →
        Nonempty (Representation.Equiv
          (normalizerTensorRepresentation D (μ₀.comp iN) ((Representation.dual σ.obj.ρ).comp w.toMonoidHom))
          (μ.obj.ρ.comp iN)) →
        e (Quotient.mk _ μ) = (Quotient.mk _ δ, Quotient.mk _ σ) ∧
        IsIsotypicOfType ℂ[Mc] (Representation.asModule (μ.obj.ρ.comp iM))
          (Representation.asModule δ.obj.ρ) ∧
        Nonempty ((compactMultiplicityRepresentation (A := Ac) (K := Kₜ) (μ := μ.obj.ρ) hδ).Equiv
          (σ.obj.ρ.comp w.toMonoidHom)) := by
  classical
  intro P A W T
  let : Finite ↥(Ac ⊓ Kₜ) := inferInstanceAs (Finite Mc)
  let : HasCentralRadical ℝ (GroupLieAlgebra IG G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  let d : D ≃* Mc := (normalizerCartanIntersectionEquiv Ac Kₜ).trans
    (MulEquiv.subgroupCongr (inf_comm Kₜ Ac))
  let : Finite D := Finite.of_equiv Mc d.symm.toEquiv
  let hγ (i : a.root) := (hR.2.2.2.2.2 i).2.1
  have hperiod (i : a.root) : γ i (4 * Real.pi) = 1 :=
    IsNormalizedRootRotation.four_pi_of_integrates C hp _ (hγ i) hi (f i) (hf i) (hdf i)
  have hgen : Subgroup.closure (Set.range fun p : a.root × ℝ ↦ γ p.1 p.2) = ⊤ := by
    rw [closure_compactRootRotations_eq_connectedComponentOfOne hR hp hi ha]
    apply SetLike.coe_injective
    exact PreconnectedSpace.connectedComponent_eq_univ _
  have hlen' (i j : a.root) :
      form.form ((Q).root i) ((Q).root i) = form.form ((Q).root j) ((Q).root j) := by
    rw [← form.algebraMap_rootLength, ← form.algebraMap_rootLength, hlen]
  have hdual {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (σ : Representation ℂ (Q).weylGroup V) :
      IsPetiteWeylRepresentation Q b σ.dual ↔ IsPetiteWeylRepresentation Q b σ :=
    isPetiteWeylRepresentation_dual_iff_of_equal_rootLengths Q form.toInvariantForm hlen' b σ
  have hT₁ (μ : P.FullSubcategory) : ∃ δ σ, T μ δ σ := by
    obtain ⟨hg, hiμ, hs, hlev⟩ := μ.property
    obtain ⟨_, δ, σ, hδp, hδg, hσ, hσp, _, μ₀, hs₀, hδ, hlev₀, ⟨e⟩, _⟩ :=
      exists_petite_normalizerTensor_equiv_of_petite hR hp hi ha ρ hρ hρi form hlen b hZ
        hperiod q hq w hw hHalf μ.obj hs hg hiμ hlev
    let π := Representation.dual σ.ρ
    let hd := (nonempty_representation_equiv_doubleDual σ.ρ).some
    let hd' := (nonempty_representationEquiv_comp_mulEquiv_iff w σ.ρ (Representation.dual π)).mpr ⟨hd⟩
    exact ⟨⟨δ, hδp, hδg⟩, ⟨FDRep.of π, (irreducible_dual_iff σ.ρ).mpr hσ, (hdual σ.ρ).mpr hσp⟩,
      μ₀, hs₀, hδ, hlev₀, ⟨(normalizerTensorEquiv D (μ₀.comp iN) hd'.some.symm).trans e⟩⟩
  have hresD {δ : A.FullSubcategory} (μ₀ : Representation ℂ Kₜ δ.obj)
      (hδ : μ₀.comp iM = δ.obj.ρ) :
      (μ₀.comp iN).comp (D).subtype = δ.obj.ρ.comp d.toMonoidHom := by rw [← hδ]; rfl
  have hirrD {δ : A.FullSubcategory} (μ₀ : Representation ℂ Kₜ δ.obj)
      (hδ : μ₀.comp iM = δ.obj.ρ) :
      Representation.IsIrreducible ((μ₀.comp iN).comp (D).subtype) := by
    rw [hresD μ₀ hδ]
    exact (irreducible_comp_surjective_iff _ d.surjective δ.obj.ρ).mpr δ.property.1.1
  have hT₂ (δ : A.FullSubcategory) (σ : W.FullSubcategory) : ∃ μ, T μ δ σ := by
    obtain ⟨μ₀, hs₀, hδ, hlev₀⟩ := hHalf δ.obj δ.property.1
    have hg₀ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ₀ :=
      fun v ↦ (DFunLike.congr_fun (DFunLike.congr_fun hδ _) v).trans (δ.property.2 v)
    let π := Representation.dual σ.obj.ρ
    let π' := π.comp w.toMonoidHom
    let : Representation.IsIrreducible π := (irreducible_dual_iff σ.obj.ρ).mpr σ.property.1
    let : Representation.IsIrreducible π' :=
      (irreducible_comp_surjective_iff _ w.surjective π).mpr inferInstance
    let : Representation.IsIrreducible ((μ₀.comp iN).comp (D).subtype) := hirrD μ₀ hδ
    let j : ↥N →* Kₜ := iN
    have hj : Function.Injective j := fun _ _ h ↦ Subtype.ext
      (congrArg (fun k : Kₜ ↦ (k : E)) h)
    obtain ⟨μ, ⟨hs, hμ, hg, hl⟩, _⟩ :=
      existsUnique_petite_normalizerTensor_extension hR hp hi hCartan ha ρ hρ hρi f hf hdf
        form hlen b hZ D j hj q hq hqgen w hw π ((hdual σ.obj.ρ).mpr σ.property.2) μ₀ hs₀ hg₀ hlev₀
    have hI : Representation.IsIrreducible (μ.comp iN) := by
      rw [hμ]
      exact normalizerTensorRepresentation_irreducible D (μ₀.comp iN) π'
    let : Representation.IsIrreducible (μ.comp iN) := hI
    have hI' : Representation.IsIrreducible μ := isIrreducible_of_restriction μ iN
    refine ⟨⟨FDRep.of μ, hg, hI', hs, hl⟩, μ₀, hs₀, hδ, hlev₀, ?_⟩
    refine ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ _) ?_⟩
    intro n
    change LinearMap.id.comp (normalizerTensorRepresentation D (μ₀.comp iN) π' n) =
      (μ.comp iN) n ∘ₗ LinearMap.id
    simpa only [LinearMap.id_comp, LinearMap.comp_id] using (DFunLike.congr_fun hμ n).symm
  have hIso {μ μ' : P.FullSubcategory} {δ δ' : A.FullSubcategory} {σ σ' : W.FullSubcategory} :
      T μ δ σ → T μ' δ' σ' →
      (Nonempty (μ ≅ μ') ↔ Nonempty (δ ≅ δ') ∧ Nonempty (σ ≅ σ')) := by
    rintro ⟨μ₀, hs₀, hδ, hl₀, ⟨t⟩⟩ ⟨μ₀', hs₀', hδ', hl₀', ⟨t'⟩⟩
    let π := (Representation.dual σ.obj.ρ).comp w.toMonoidHom
    let π' := (Representation.dual σ'.obj.ρ).comp w.toMonoidHom
    let : Representation.IsIrreducible ((μ₀.comp iN).comp (D).subtype) := hirrD μ₀ hδ
    let : Representation.IsIrreducible ((μ₀'.comp iN).comp (D).subtype) := hirrD μ₀' hδ'
    have hLift (e : Representation.Equiv δ.obj.ρ δ'.obj.ρ) :
        Nonempty (Representation.Equiv (μ₀.comp iN) (μ₀'.comp iN)) := by
      have e' : Nonempty (Representation.Equiv (μ₀.comp iM) (μ₀'.comp iM)) := by
        rw [hδ, hδ']
        exact ⟨e⟩
      obtain ⟨a₀⟩ := (nonempty_pseudospherical_compact_equiv_iff hR hp hi ha hperiod _ _
        μ₀ μ₀' hs₀ hs₀' hl₀ hl₀').mpr e'
      exact ⟨Representation.Equiv.mk a₀.toLinearEquiv
        (fun n ↦ a₀.toIntertwiningMap.isIntertwining' (iN n))⟩
    constructor
    · rintro ⟨e⟩
      let eK := representationEquivOfFDRepIso (P.ι.mapIso e)
      let eN : Representation.Equiv (μ.obj.ρ.comp iN) (μ'.obj.ρ.comp iN) :=
        Representation.Equiv.mk eK.toLinearEquiv
        (fun n ↦ eK.toIntertwiningMap.isIntertwining' (iN n))
      let eT := (t.trans eN).trans t'.symm
      let : Representation.IsIrreducible (Representation.dual σ'.obj.ρ) :=
        (irreducible_dual_iff σ'.obj.ρ).mpr σ'.property.1
      let : Nontrivial (Representation.asModule (Representation.dual σ'.obj.ρ)) :=
        IsSimpleModule.nontrivial ℂ[(Q).weylGroup] _
      let : Nontrivial (Module.Dual ℂ (σ'.obj : Type)) :=
        (Representation.asModuleEquiv (Representation.dual σ'.obj.ρ)).symm.toEquiv.nontrivial
      have eD := nonempty_cartanEquiv_of_normalizerTensor_equiv D (μ₀.comp iN) (μ₀'.comp iN) π π' eT
      rw [hresD μ₀ hδ, hresD μ₀' hδ'] at eD
      obtain ⟨eδ⟩ := (nonempty_representationEquiv_comp_mulEquiv_iff d δ.obj.ρ δ'.obj.ρ).mp eD
      obtain ⟨m⟩ := hLift eδ
      obtain ⟨s⟩ := nonempty_normalizerTensor_equiv_of_cartanEquiv D m π
      obtain ⟨eπ⟩ := (normalizerTensor_equiv_iff D (μ₀'.comp iN) π π').mp ⟨s.symm.trans eT⟩
      obtain ⟨eσ⟩ := (nonempty_representationEquiv_comp_mulEquiv_iff w _ _).mp ⟨eπ⟩
      let eσ' := (nonempty_dual_representationEquiv eσ).some
      let a₁ := (nonempty_representation_equiv_doubleDual σ.obj.ρ).some
      let a₂ := (nonempty_representation_equiv_doubleDual σ'.obj.ρ).some
      exact ⟨⟨A.isoMk (fdRepIsoOfRepresentationEquiv eδ)⟩,
        ⟨W.isoMk (fdRepIsoOfRepresentationEquiv (a₁.trans (eσ'.symm.trans a₂.symm)))⟩⟩
    · rintro ⟨⟨eδ⟩, ⟨eσ⟩⟩
      obtain ⟨m⟩ := hLift (representationEquivOfFDRepIso (A.ι.mapIso eδ))
      obtain ⟨s⟩ := nonempty_normalizerTensor_equiv_of_cartanEquiv D m π
      let eW := (nonempty_dual_representationEquiv
        (representationEquivOfFDRepIso (W.ι.mapIso eσ))).some.symm
      let eπ := (nonempty_representationEquiv_comp_mulEquiv_iff w _ _).mpr ⟨eW⟩
      let eN := t.symm.trans (s.trans ((normalizerTensorEquiv D (μ₀'.comp iN) eπ.some).trans t'))
      have hgZ (χ : P.FullSubcategory) (α : a.root) : χ.obj.ρ (γ α (2 * Real.pi)) = -1 := by
        rw [hZ]
        exact LinearMap.ext χ.property.1
      have hq' (α : a.root) (v : μ.obj) :
          eN (μ.obj.ρ (γ α (Real.pi / 2)) v) = μ'.obj.ρ (γ α (Real.pi / 2)) (eN v) := by
        rw [← hq]
        exact eN.toIntertwiningMap.isIntertwining _ _ (q α) v
      have H := intertwines_of_genuine_petite_quarter_rotations _ _ μ.obj.ρ μ'.obj.ρ
        μ.property.2.2.choose μ'.property.2.2.choose γ (fun i ↦ (hγ i).1)
        (fun i ↦ (hγ i).2.1) (fun i ↦ (hγ i).2.2.1) hperiod (hgZ μ) (hgZ μ')
        μ.property.2.2.choose_spec.2 μ'.property.2.2.choose_spec.2 hgen eN.toLinearEquiv.toLinearMap hq'
      let eK : Representation.Equiv μ.obj.ρ μ'.obj.ρ :=
        Representation.Equiv.mk eN.toLinearEquiv (fun g ↦ LinearMap.ext (H g))
      exact ⟨P.isoMk (fdRepIsoOfRepresentationEquiv eK)⟩
  obtain ⟨e, he⟩ := exists_quotientEquiv_of_class_relation
    (isIsomorphicSetoid P.FullSubcategory) (isIsomorphicSetoid A.FullSubcategory)
    (isIsomorphicSetoid W.FullSubcategory) T hT₁ hT₂ hIso
  refine ⟨e, hT₁, hT₂, ?_⟩
  intro μ δ σ μ₀ hs₀ hδ hlev₀ h
  refine ⟨he μ δ σ ⟨μ₀, hs₀, hδ, hlev₀, h⟩, ?_, ?_⟩
  · let : Representation.IsIrreducible δ.obj.ρ := δ.property.1.1
    obtain ⟨t⟩ := h
    have hdi (m : Mc) : iN ((D).subtype (d.symm m)) = iM m := by
      apply Subtype.ext
      exact congrArg (fun x : Mc ↦ (x : E)) (d.apply_symm_apply m)
    exact isotypic_of_normalizerTensor_equiv_comp_denominator D d iN iM hdi δ.obj.ρ μ₀ hδ _ μ.obj.ρ t
  · let : Representation.IsIrreducible δ.obj.ρ := δ.property.1.1
    obtain ⟨t⟩ := h
    have hm := nonempty_compactMultiplicity_equiv_dual_of_tensor hδ _ t
    obtain ⟨m⟩ := hm
    obtain ⟨e'⟩ := nonempty_dual_comp_mulEquiv_equiv w σ.obj.ρ
    exact ⟨m.trans e'⟩

end Langlands.RealCoveringGroups



