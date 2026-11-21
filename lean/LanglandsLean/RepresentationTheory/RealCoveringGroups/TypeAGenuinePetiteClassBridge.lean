import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteDiagonal

/-! # Proposition 11.1 with the subgroups in matrix coordinates -/

noncomputable section

open Matrix LieAlgebra LieModule RootPairing CategoryTheory
open scoped ContDiff Manifold Matrix.Norms.Operator  MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

open scoped SpecialLinearCofactor

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E : Type*}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]

local notation "J" => Fin (n + 1)
local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "Mat" => Matrix J J ℝ
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "𝔤" j => GroupLieAlgebra (Iₗ j) G
local notation "Sₒ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥Sₒ)
local notation "Vₐ" => (Fin n → ℝ)
local notation "Iₐ" => 𝓘(ℝ, Vₐ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "θ" => typeAInverseTranspose («J» := J)
local notation "B" => specialLinearUpperTriangularSubgroup J
local notation "ρ" => (Matrix.SpecialLinearGroup.toGL : G →* Matˣ)

local instance typeAPetiteBridgeRegularity (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
local instance typeAPetiteBridgeTangentFinite (j : J) : FiniteDimensional ℝ (𝔤 j) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(S j))
set_option backward.isDefEq.respectTransparency false in
local instance typeAPetiteBridgeLinearComplete (j : J) : CompleteSpace ↥(S j) :=
  FiniteDimensional.complete ℝ _
local instance typeAPetiteBridgeMatrixComplete : CompleteSpace Mat := FiniteDimensional.complete ℝ _
local instance typeAPetiteBridgeCartanComplete : CompleteSpace Vₐ := FiniteDimensional.complete ℝ _

local instance typeAPetiteBridgeRealModule {H : Type*} [Group H] (Y : FDRep ℂ H) : Module ℝ Y :=
  Module.restrictScalars ℝ ℂ Y
local instance typeAPetiteBridgeScalarTower {H : Type*} [Group H] (Y : FDRep ℂ H) : IsScalarTower ℝ ℂ Y :=
  IsScalarTower.restrictScalars ℝ ℂ Y

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E)
  (K₀ A₀ : Subgroup (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ))
  [ChartedSpace ↥(LieAlgebra.Orthogonal.so (Fin (n + 1)) ℝ).toSubmodule (C.preimage K₀)]
  [LieGroup 𝓘(ℝ, ↥(LieAlgebra.Orthogonal.so (Fin (n + 1)) ℝ).toSubmodule) ∞ (C.preimage K₀)]
  [CompactSpace (C.preimage K₀)] [ConnectedSpace (C.preimage K₀)]
  [ChartedSpace (Fin n → ℝ) A₀] [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ A₀]

local notation "Kc" => C.preimage K₀
local notation "Ac" => C.preimage A₀
local notation "Mc" => C.preimage (A₀ ⊓ K₀)
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "D" => (Ac).subgroupOf N
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ Kc)
local notation "iM" => Subgroup.inclusion (show Mc ≤ Kc from fun _ h ↦ h.2)
local notation "πK" => C.proj.comp (C.preimage K₀).subtype

set_option backward.isDefEq.respectTransparency false in
/-- The compact class correspondence with the inducing representations
specified by an object property of the category of finite Cartan representations. -/
private def typeAPetiteClassCorrespondence (j : J) [IsKilling ℝ (𝔤 j)]
    (a : LieSubalgebra ℝ (𝔤 j)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (𝔤 j)]
    (Z : a.root → GroupLieAlgebra Iₒ Kc) (b : (IsKilling.rootSystem a).Base)
    (w : (↥N ⧸ D) ≃* (IsKilling.rootSystem a).weylGroup)
    (selected : ObjectProperty (FDRep ℂ Mc)) : Prop :=
    let Q := IsKilling.rootSystem a
    let P : ObjectProperty (FDRep ℂ Kc) := fun μ ↦
      (preimageCover C K₀).IsGenuine μ.ρ ∧ Representation.IsIrreducible μ.ρ ∧
      ∃ hs : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ.ρ,
        HasRepresentationLevelAtMost _ μ.ρ hs Z 2
    let W : ObjectProperty (FDRep ℂ Q.weylGroup) := fun σ ↦
      Representation.IsIrreducible σ.ρ ∧ IsPetiteWeylRepresentation Q b σ.ρ
    let T (μ : P.FullSubcategory) (δ : selected.FullSubcategory) (σ : W.FullSubcategory) :=
      ∃ (μ₀ : Representation ℂ Kc δ.obj)
        (hs₀ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ₀),
        μ₀.comp iM = δ.obj.ρ ∧ HasRepresentationLevelAtMost _ μ₀ hs₀ Z (1 / 2) ∧
        Nonempty (Representation.Equiv
          (normalizerTensorRepresentation D (μ₀.comp iN) ((Representation.dual σ.obj.ρ).comp w.toMonoidHom))
          (μ.obj.ρ.comp iN))
    ∃ e : Quotient (isIsomorphicSetoid P.FullSubcategory) ≃
        Quotient (isIsomorphicSetoid selected.FullSubcategory) × Quotient (isIsomorphicSetoid W.FullSubcategory),
      (∀ μ, ∃ δ σ, T μ δ σ) ∧ (∀ δ σ, ∃ μ, T μ δ σ) ∧
      ∀ (μ : P.FullSubcategory) (δ : selected.FullSubcategory) (σ : W.FullSubcategory)
        (μ₀ : Representation ℂ Kc δ.obj)
        (hs₀ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ₀)
        (hδ : μ₀.comp iM = δ.obj.ρ),
        HasRepresentationLevelAtMost _ μ₀ hs₀ Z (1 / 2) →
        Nonempty (Representation.Equiv
          (normalizerTensorRepresentation D (μ₀.comp iN) ((Representation.dual σ.obj.ρ).comp w.toMonoidHom))
          (μ.obj.ρ.comp iN)) →
        e (Quotient.mk _ μ) = (Quotient.mk _ δ, Quotient.mk _ σ) ∧
        IsIsotypicOfType ℂ[Mc] (Representation.asModule (μ.obj.ρ.comp iM))
          (Representation.asModule δ.obj.ρ) ∧
        Nonempty ((compactMultiplicityRepresentation (A := Ac) (K := Kc) (μ := μ.obj.ρ) hδ).Equiv
          (σ.obj.ρ.comp w.toMonoidHom))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 30000 in
/-- The specialization of the petite correspondence to subgroups that
have been identified with the actual matrix Cartan and compact
subgroup. All inducing classes here are genuine irreducible types,
since the root endpoints are metaplectic. -/
theorem typeA_petite_classes_of_matrix_root_family
    (j : J) [IsKilling ℝ (𝔤 j)]
    (a : LieSubalgebra ℝ (𝔤 j)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (𝔤 j)]
    [(IsKilling.rootSystem a).IsIrreducible]
    (hK₀ : K₀ = cartanFixedSubgroup θ)
    (hA₀ : A₀ = borelThetaIntersection θ B)
    (hA : IsSubgroupLieAlgebra (I := Iₗ j) (IS := Iₐ) A₀ a)
    (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G))
    [hFinite : Finite Mc]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff Iₒ (Iₗ j) ∞ πK)
    (hCartan : IsCartanInvolution (mulAutDifferential θ (contMDiff_typeAInverseTranspose j)
      (contMDiff_typeAInverseTranspose_symm j)))
    (ha : ∀ X : a, mulAutDifferential θ (contMDiff_typeAInverseTranspose j)
      (contMDiff_typeAInverseTranspose_symm j) X.val = -X.val)
    (hρ : ContMDiff (Iₗ j) 𝓘(ℝ, Mat) ∞ ρ) (hρi : Function.Injective ρ)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤 j)
    (γ : a.root → ℝ → Kc)
    (hφ : ∀ α, IsNormalizedRootHom (IG := Iₗ j) (IC := Iₒ) a πK θ
      (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) α (φ α))
    (hγ : ∀ α, IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₒ) πK (φ α) (γ α))
    (hZ : ∀ α, γ α (2 * Real.pi) = (preimageCover C K₀).z)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff I₂ (Iₗ j) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra I₂ (RealCoveringGroup.RealSL 2)),
      mfderiv I₂ (Iₗ j) (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (m : a.root → Mc) (hm : ∀ α, (m α : E) = (γ α Real.pi : E))
    (hmgen : Subgroup.closure (Set.range m) = ⊤)
    (q : a.root → ↥N) (hq : ∀ α, (q α : E) = (γ α (Real.pi / 2) : E))
    (hqgen : Subgroup.closure (Set.range q) = ⊤)
    (b : (IsKilling.rootSystem a).Base)
    (form : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (hlen : ∀ α β, form.rootLength α = form.rootLength β)
    [(IsKilling.rootSystem a).IsNotG2]
    (w : (↥N ⧸ D) ≃* (IsKilling.rootSystem a).weylGroup)
    (hw : ∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx (IsKilling.rootSystem a) α) :
    typeAPetiteClassCorrespondence C K₀ A₀ j a
      (fun α ↦ rootCompactGenerator (I := Iₒ) (γ α) (hγ α).2.1) b w
      (fun δ ↦ Representation.IsIrreducible δ.ρ ∧ (preimageCover C (A₀ ⊓ K₀)).IsGenuine δ.ρ) := by
  classical
  subst K₀
  subst A₀
  letI : Finite (C.preimage (compactCartanIntersection θ B)) := hFinite
  let hR : IsNormalizedRootFamily (IG := Iₗ j) (IK := Iₒ) (IA := Iₐ)
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ
      (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) a φ γ :=
    ⟨rfl, rfl, (θ).left_inv, hA, inferInstance, fun α ↦ ⟨hφ α, hγ α, hm α ▸ (m α).property⟩⟩
  have he (α : a.root) : prescribedRootElements hR α = m α := Subtype.ext (hm α).symm
  have hmgen' : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ := by
    rw [funext he]
    exact hmgen
  have hhalf (δ : FDRep ℂ (C.preimage (compactCartanIntersection θ B)))
      (hδ : IsPseudosphericalMType hR δ.ρ) :
      ∃ (μ₀ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) δ)
        (hs₀ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ₀),
        μ₀.comp (coveredCartanInclusion hR) = δ.ρ ∧
        HasRepresentationLevelAtMost _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) := by
    obtain ⟨μ₀, ⟨hs, hres, _, hlev⟩, _⟩ :=
      existsUnique_pseudospherical_compact_extension_of_irreducible_cartan
        (IG := Iₗ j) (IK := Iₒ) (IA := Iₐ) hR hp hi ha ρ hρ
        hρi b f hf hdf hAcomm δ.ρ hδ hCartan (inferInstance : Module.Finite ℂ δ)
        (Module.finBasis ℂ δ).equivFun hmgen'
    exact ⟨μ₀, hs, hres, hlev⟩
  have hP := genuinePetiteCompactParametrization_of_normalizedRootFamily
    (IG := Iₗ j) (IK := Iₒ) (IA := Iₐ) hR hp hi hCartan ha
    ρ hρ hρi f hf hdf form hlen b hZ q (fun α ↦ Subtype.ext (hq α)) hqgen w hw hhalf
  have hA' : genuinePseudosphericalCartanRepresentations hR =
      (fun δ : FDRep ℂ (C.preimage (compactCartanIntersection θ B)) ↦ Representation.IsIrreducible δ.ρ ∧
        (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ.ρ) := by
    funext δ
    apply propext
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2⟩
    · rintro ⟨hirr, hg⟩
      refine ⟨⟨hirr, fun α h ↦ ?_⟩, hg⟩
      obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp h)
      let mα := prescribedRootElements hR α
      let Cₘ := preimageCover C (compactCartanIntersection θ B)
      have hs : mα ^ 2 = Cₘ.z := by
        apply Subtype.ext
        have hγ' := (hγ α).2.2.1 Real.pi Real.pi
        rw [← two_mul, hZ] at hγ'
        exact congrArg (fun g : C.preimage (cartanFixedSubgroup θ) ↦ (g : E))
          (hγ'.trans (pow_two _).symm).symm
      have hx' : δ.ρ mα x = -x := by
        simpa only [neg_one_smul] using (Module.End.mem_eigenspace_iff.mp hx)
      have hb : δ.ρ mα (δ.ρ mα x) = -x := by
        have H : δ.ρ Cₘ.z x = -x := hg x
        rw [← hs, map_pow, pow_two] at H
        exact H
      have he : δ.ρ mα (δ.ρ mα x) = x := by rw [hx', map_neg, hx', neg_neg]
      exact hx₀ (by
        have ht : (2 : ℂ) • x = 0 := by
          rw [two_smul, ← eq_neg_iff_add_eq_zero]
          exact he.symm.trans hb
        exact (smul_eq_zero.mp ht).resolve_left (by norm_num))
  let correspondence := typeAPetiteClassCorrespondence C (cartanFixedSubgroup θ)
    (borelThetaIntersection θ B) j a (compactRootVectors hR) b w
  have hOriginal : correspondence (genuinePseudosphericalCartanRepresentations hR) := hP
  exact (congrArg correspondence hA').mp hOriginal

end Langlands.RealCoveringGroups
