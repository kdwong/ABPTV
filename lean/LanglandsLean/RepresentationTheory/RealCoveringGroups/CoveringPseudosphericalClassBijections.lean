import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalHarishChandraClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedOccurrenceClasses

/-! # Class bijections for the normalized pseudospherical family -/

noncomputable section

open CategoryTheory LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Classical Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

local instance coveringPseudosphericalClassesRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance coveringPseudosphericalClassesFiniteLie {F D : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group D] [TopologicalSpace D] [ChartedSpace F D] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, F) D) :=
  inferInstanceAs (FiniteDimensional ℝ F)

local instance classFDRepRealModule {D : Type*} [Group D] (V : FDRep ℂ D) : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance classFDRepScalarTower {D : Type*} [Group D] (V : FDRep ℂ D) : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

local instance classFDRepNorm {D : Type*} [Group D] (V : FDRep ℂ D) : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V (Fin (Module.finrank ℂ V) → ℂ)
    (Module.finBasis ℂ V).equivFun.toAddMonoidHom
    (Module.finBasis ℂ V).equivFun.injective

local instance classFDRepComplexNormedSpace {D : Type*} [Group D] (V : FDRep ℂ D) : NormedSpace ℂ V :=
  NormedSpace.induced ℂ V (Fin (Module.finrank ℂ V) → ℂ)
    (Module.finBasis ℂ V).equivFun.toLinearMap

local instance classFDRepRealNormedSpace {D : Type*} [Group D] (V : FDRep ℂ D) : NormedSpace ℝ V :=
  NormedSpace.induced ℝ V (Fin (Module.finrank ℂ V) → ℂ)
    ((Module.finBasis ℂ V).equivFun.toLinearMap.restrictScalars ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5200000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Restriction and compact-type occurrence give the canonical bijections
of the genuine pseudospherical classes. The constituent attached to a
Cartan class is the distinguished quotient of its normalized induction.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_covering_pseudospherical_class_bijections
    {EG EE EB EK ET G A : Type*} {E : Type u}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [T2Space E] [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [LieAlgebra.IsSimple ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, EG)) (IE := 𝓘(ℝ, EE)) C)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ) (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    [ChartedSpace EB (C.preimage B)] [LieGroup 𝓘(ℝ, EB) ∞ (C.preimage B)]
    [ChartedSpace EK (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
    [Finite (C.preimage (compactCartanIntersection θ B))]
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EE) ∞ (C.preimage B).subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EE) ∞ (C.preimage (cartanFixedSubgroup θ)).subtype)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    (hcartan : IsCartanInvolution (mulAutDifferential θ hs hsi))
    (hneg : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → C.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hgenM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    (hcomm : ∀ x y : borelThetaIntersection θ B, Commute (x : G) (y : G))
    {n : ℕ} (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hRs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R)
    (hRi : Function.Injective R)
    (hRθ : ∀ x, (R (θ x) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((R x)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
      ⁅(H : GroupLieAlgebra 𝓘(ℝ, EG) G), X⁆ = 0 ↔ X ∈ a)
    (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (C.proj.comp (C.preimage B).subtype)).toLinearMap.range = a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (c : a ≃ₗ[ℝ] A) (m : C.preimage B →* C.preimage (compactCartanIntersection θ B))
    (hm : Continuous m) (logA : C.preimage B →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : C.preimage B ↦ (logA x).toAdd))
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) (C.preimage B))
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun x : C.preimage B ↦ (logA x).toAdd) 1 Y =
        c ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y, hY⟩)
    (hret : ∀ x : C.preimage (compactCartanIntersection θ B), m (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_left)) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_left))) = 1)
    (b : E → C.preimage B) (k : E → C.preimage (cartanFixedSubgroup θ))
    (hb : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EB) ∞ b) (hk : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EK) ∞ k)
    (hprod : ∀ x, (b x : E) * (k x : E) = x) :
    let K := cartanFixedSubgroup θ
    let Khat := C.preimage K
    let Bhat := C.preimage B
    let g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EE) E
    let Z := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
    let : IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) := hR.2.2.2.2.1
    let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a c
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let Q := genuinePseudosphericalCompactRepresentations hR
    let D := genuinePseudosphericalCartanRepresentations hR
    let res := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
    ∃ (χ : (A →ₗ[ℝ] ℂ) → (Z →ₐ[ℂ] ℂ))
      (r : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃
        Quotient (isIsomorphicSetoid D.FullSubcategory)),
      (∀ ν ν', χ ν = χ ν' ↔ ∃ w : (IsKilling.rootSystem a).weylGroup, ν = w • ν') ∧
      (∀ a₀ : Q.FullSubcategory, ∃ hd : D (res.obj a₀.obj),
        r (Quotient.mk _ a₀) = Quotient.mk _ ⟨res.obj a₀.obj, hd⟩) ∧
      ∀ ν : A →ₗ[ℝ] ℂ,
        let JProp : JointRepresentation.{u} Khat g → Prop :=
          genuineHarishChandraRepresentationsContainingCompactType C K EK Q (χ ν)
        ∃ e : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃
            JointRepresentation.IsomorphismClasses JProp,
          (∀ (a₀ : Q.FullSubcategory) (X : {X // JProp X}),
            e (Quotient.mk _ a₀) = Quotient.mk _ X ↔ X.1.ContainsCompactType a₀.obj) ∧
          ∀ d₀ : D.FullSubcategory,
            ∃ (μ : Representation ℂ Khat d₀.obj) (hμ : Q (FDRep.of μ)),
              μ.comp (coveredCartanInclusion hR) = d₀.obj.ρ ∧
              r (Quotient.mk _ ⟨FDRep.of μ, hμ⟩) = Quotient.mk _ d₀ ∧
              let P := normalizedPrincipalSeries 𝓘(ℝ, EE) Bhat Khat m logA d₀.obj.ρ roots ν
              let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
              let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) Bhat Khat m logA d₀.obj.ρ roots ν
              ∃ (hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) μ P.toRepresentation d)
                (hJP : JProp (distinguishedJointRepresentation (V := P.toSubmodule) hJ)),
                (r.symm.trans e) (Quotient.mk _ d₀) =
                  Quotient.mk _ ⟨distinguishedJointRepresentation (V := P.toSubmodule) hJ, hJP⟩ := by
  classical
  intro K Khat Bhat g Z htri hAction roots Q D res
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, EE) ∞
  let : HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hj : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (C.proj.comp Khat.subtype) := hC.2.comp hK
  have hperiod (α : a.root) : rot α (4 * Real.pi) = 1 :=
    IsNormalizedRootRotation.four_pi_of_integrates C hC.1 K
      (hR.2.2.2.2.2 α).2.1 hj (f α) (hf α) (hdf α)
  obtain ⟨χ, horbit, hFamily⟩ := exists_covering_pseudospherical_family
    C hC B θ hs hsi hB hK a hcartan hneg φ rot hR f hf hdf hgenM hcomm
    R hRs hRi hRθ H hH hreg hBimage c m hm logA hlog hlogCartan hret hlogM b k hb hk hprod
  obtain ⟨r, hr⟩ := exists_genuine_pseudosphericalRestrictionEquiv hR hC.1 hj hneg hperiod (by
    intro d₀ hd
    obtain ⟨μ, hμ, hres, hirr, _, hlevel, _⟩ := hFamily d₀ d₀.ρ hd.1 hd.2
    exact ⟨μ, hμ, hres, hirr, hlevel⟩)
  have hCartanClass (a₀ : Q.FullSubcategory) (d₀ : D.FullSubcategory)
      (i : Representation.Equiv (a₀.obj.ρ.comp (coveredCartanInclusion hR)) d₀.obj.ρ) :
      r (Quotient.mk _ a₀) = Quotient.mk _ d₀ := by
    obtain ⟨hd, h⟩ := hr a₀
    have iso : res.obj a₀.obj ≅ d₀.obj :=
      fdRepIsoOfRepresentationEquiv (π := res.obj a₀.obj) (σ := d₀.obj) i
    exact h.trans (Quotient.sound ⟨D.isoMk iso⟩)
  refine ⟨χ, r, horbit, hr, ?_⟩
  intro ν JProp
  have hChosen (d₀ : D.FullSubcategory) :=
    hFamily d₀.obj d₀.obj.ρ d₀.property.1 d₀.property.2
  have hRelation (d₀ : D.FullSubcategory) :
      ∃ (a₀ : Q.FullSubcategory) (X : {X // JProp X}),
        r (Quotient.mk _ a₀) = Quotient.mk _ d₀ ∧ X.1.ContainsCompactType a₀.obj ∧
        (∀ Y : {X // JProp X}, Y.1.ContainsCompactType a₀.obj → X.1.IsIsomorphic Y.1) ∧
        ∀ t : Q.FullSubcategory, X.1.ContainsCompactType t.obj →
          r (Quotient.mk _ t) = Quotient.mk _ d₀ := by
    obtain ⟨μ, hμ, hres, hirr, hg, hlevel, hJ⟩ := hChosen d₀
    obtain ⟨hJ, hJprop, hRecover, hUniq⟩ := hJ ν
    let a₀ : Q.FullSubcategory := ⟨FDRep.of μ, ⟨hμ, hirr, hlevel⟩, hg⟩
    let X := distinguishedJointRepresentation hJ
    have ha₀ : X.ContainsCompactType a₀.obj := hJprop.2.2.2.2
    have hX : JProp X :=
      ⟨hJprop.1, hJprop.2.1, hJprop.2.2.1, hJprop.2.2.2.1, a₀, ha₀⟩
    let i : Representation.Equiv (μ.comp (coveredCartanInclusion hR)) d₀.obj.ρ :=
      Representation.Equiv.mk (LinearEquiv.refl ℂ d₀.obj) (by rw [hres]; exact fun _ ↦ rfl)
    refine ⟨a₀, ⟨X, hX⟩, hCartanClass a₀ d₀ i, ha₀, ?_, ?_⟩
    · intro Y hYa
      exact hUniq Y.1 Y.property.1 Y.property.2.1 Y.property.2.2.2.1 hYa
    · intro t hXt
      have ht := genuinePseudosphericalCompactRepresentations_restrict
        hR hC.1 hj hneg hperiod t.obj t.property
      obtain ⟨i⟩ := hRecover t.obj t.property.1.choose ht.1.1 hXt
      exact hCartanClass t d₀ i
  obtain ⟨e, he, heCartan⟩ := exists_distinguishedOccurrence_class_equiv Q D JProp r
    (fun X ↦ X.property.2.2.2.2) hRelation
  refine ⟨e, he, ?_⟩
  intro d₀
  obtain ⟨μ, hμ, hres, hirr, hg, hlevel, hJ⟩ := hChosen d₀
  obtain ⟨hJ, hJprop, _, _⟩ := hJ ν
  let a₀ : Q.FullSubcategory := ⟨FDRep.of μ, ⟨hμ, hirr, hlevel⟩, hg⟩
  let X := distinguishedJointRepresentation hJ
  have ha₀ : X.ContainsCompactType a₀.obj := hJprop.2.2.2.2
  have hX : JProp X := ⟨hJprop.1, hJprop.2.1, hJprop.2.2.1, hJprop.2.2.2.1, a₀, ha₀⟩
  let i : Representation.Equiv (μ.comp (coveredCartanInclusion hR)) d₀.obj.ρ :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ d₀.obj) (by rw [hres]; exact fun _ ↦ rfl)
  have hd₀ := hCartanClass a₀ d₀ i
  exact ⟨μ, a₀.property, hres, hd₀, hJ, hX, (heCartan d₀ a₀ ⟨X, hX⟩ hd₀).mpr ha₀⟩

end Langlands.RealCoveringGroups
