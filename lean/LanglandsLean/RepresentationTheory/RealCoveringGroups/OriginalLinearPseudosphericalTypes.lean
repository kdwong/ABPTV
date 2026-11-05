import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearCartanEndpoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPseudosphericalTypes

/-! # Pseudospherical compact types of the original split linear group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure

local notation "RR" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "Chart" X:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (SR ⟶ Grp.X X)

variable (G : Grp (Over (Spec RR))) (P : Subobject G)
  [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
  [IsAffine (Subobject.underlying.obj P).X.left] [Smooth (Subobject.underlying.obj P).X.hom]
  (θ : MulAut (SR ⟶ G.X))

local notation "T" => (P : Grp (Over (Spec RR)))
local notation "j" => P.arrow.hom.hom
local notation "KC" => cartanFixedSubgroup θ
local notation "MC" => (KC ⊓ subgroupSchemePoints G P SR)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The pseudospherical types of the original split linear group are
exactly the characters of its component group, pulled back to the compact
Cartan and the compact fixed subgroup, respectively.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_linear_pseudospherical_types
    {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (cartanFixedSubgroup θ)]
    [LieGroup IK ∞ (cartanFixedSubgroup θ)] [BoundarylessManifold IK (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hK : ContMDiff IK (Chart G) ∞ (KC).subtype)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (eA : Tangent T ≃ₗ[ℝ] a)
    (heA : let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      ∀ v, (eA v : Tangent G) =
        LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : Tangent G) = -(x : Tangent G))
    (hab : ∀ x y : a, ⁅(x : Tangent G), (y : Tangent G)⁆ = 0)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
    (rot : a.root → ℝ → KC)
    (hφ : ∀ i : a.root, IsNormalizedRootHom (C := ↥KC) (IG := Chart G) (IC := IK)
      a (KC).subtype θ hs hi i (φ i))
    (hr : ∀ i, IsNormalizedRootRotation (K := ↥KC) (IG := Chart G) (IK := IK)
      (KC).subtype (φ i) (rot i))
    (f : a.root → RealCoveringGroup.RealSL 2 →* (SR ⟶ G.X))
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f i))
    (hdf : ∀ i (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f i) 1 v = φ i (sl2TangentLieEquiv v))
    (χ : a.root → CharacterGroup RR T)
    (hχ : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ i, χ i ≠ (0 : T ⟶ 𝔾ₘ RR) ∧ IsAlgebraicAdjointWeight G.X.left
        (T).X.left (j).left (χ i) (φ i sl2E))
    (hχall : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ ξ : CharacterGroup RR T, ξ ≠ (0 : T ⟶ 𝔾ₘ RR) →
        (∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T).X.left (j).left ξ X) →
          ∃ i, χ i = ξ)
    (hdχ : ∀ i v, characterTangentFunctional T (χ i) v = i.1 (eA v))
    (c : a.root → CocharacterGroup RR T)
    (hdc : ∀ i, mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c i ≫ P.arrow))
      (1 : ℝˣ) (1 : ℝ) = φ i sl2H) :
    let : IsTopologicalGroup (SR ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
    let : IsTopologicalGroup ↥KC := topologicalGroup_of_lieGroup IK ∞
    let G₀ := Subgroup.connectedComponentOfOne (SR ⟶ G.X)
    let : G₀.Normal := connectedComponentOfOne_normal _
    let Q := (SR ⟶ G.X) ⧸ G₀
    let q := QuotientGroup.mk' G₀
    let qM := q.comp (MC).subtype
    let qK := q.comp (KC).subtype
    Function.Surjective qM ∧ Function.Surjective qK ∧ Finite Q ∧
      qK.ker = Subgroup.connectedComponentOfOne ↥KC ∧
      ∃ m : a.root → ↥MC,
        (∀ i, (m i : SR ⟶ G.X) = cocharacterRealMap (c i ≫ P.arrow) (-1)) ∧
        (∀ δ : ↥MC →* ℂˣ,
          ((∀ i, (δ (m i) : ℂ) ≠ -1) ↔ ∀ i, δ (m i) = 1) ∧
          ((∀ i, δ (m i) = 1) ↔ ∀ x ∈ qM.ker, δ x = 1) ∧
          ((∀ i, (δ (m i) : ℂ) ≠ -1) ↔ ∃! charQ : Q →* ℂˣ, charQ.comp qM = δ)) ∧
        ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
          (hV : Module.Finite ℂ V) (ρ : Representation ℂ ↥KC V) [Representation.IsIrreducible ρ]
          (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ),
          let L := HasRepresentationLevelAtMost hV ρ hρ
            (fun i ↦ rootCompactGenerator (rot i) (hr i).2.1) (1 / 2)
          (L ↔ ∀ k ∈ Subgroup.connectedComponentOfOne ↥KC, ρ k = 1) ∧
            (L ↔ Module.finrank ℂ V = 1 ∧ ∃! charQ : Q →* ℂˣ,
              ∀ k v, ρ k v = (charQ (qK k) : ℂ) • v) := by
  let : IsTopologicalGroup (SR ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsTopologicalGroup ↥KC := topologicalGroup_of_lieGroup IK ∞
  let : Smooth (G.X.left ↘ Spec RR) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec RR) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  obtain ⟨dθ, hdθ, hInv, hPos, hRad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hreal hc
  let : HasCentralRadical ℝ (Tangent G) := hRad
  have hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi)) := by
    rw [show mulAutDifferential θ hs hi = dθ from LieEquiv.ext fun x ↦ (hdθ x).symm]
    exact ⟨hInv, hPos⟩
  obtain ⟨_, hqM, hqK, hQ, hComm, hkerK⟩ :=
    exists_original_compactCartan_mem_connectedComponent G P θ hP hT ϑ hϑ hreal hc hs hi
      a eA heA ha hab φ rot hφ hr f hf hdf χ hχ hχall hdχ
  let G₀ := Subgroup.connectedComponentOfOne (SR ⟶ G.X)
  let : G₀.Normal := connectedComponentOfOne_normal _
  let Q := (SR ⟶ G.X) ⧸ G₀
  let q := QuotientGroup.mk' G₀
  let qM := q.comp (MC).subtype
  let qK := q.comp (KC).subtype
  let i : ↥MC →* ↥KC := Subgroup.inclusion inf_le_left
  obtain ⟨m, hm, hgen, hsq⟩ := original_compactCartan_connectedComponent_eq_coroot_endpoints
    G P θ hP.1 hT hs hi hK hCartan a ha eA φ (fun k ↦ (hφ k).2.1)
    (fun k ↦ (hφ k).2.2.2.1) (fun k ↦ (hφ k).2.2.2.2.2) rot hr f hf hdf
    χ (fun k ↦ (hχ k).2) hdχ c hdc
  have hkerM : qM.ker = Subgroup.closure (Set.range m) := by
    calc
      qM.ker = qK.ker.comap i := by ext x; rfl
      _ = _ := by rw [hkerK, hgen]
  have htriv (δ : ↥MC →* ℂˣ) :
      (∀ k, δ (m k) = 1) ↔ ∀ x ∈ qM.ker, δ x = 1 := by
    rw [hkerM]
    exact ⟨fun h x hx ↦ (Subgroup.closure_le δ.ker).mpr (by
      rintro _ ⟨k, rfl⟩
      exact h k) hx, fun h k ↦ h _ (Subgroup.subset_closure ⟨k, rfl⟩)⟩
  refine ⟨hqM, hqK, hQ, hkerK, m, hm, ?_, ?_⟩
  · intro δ
    have hχ₀ := existsUnique_character_comp_iff_no_neg_one qM hqM m hkerM.symm
      (fun k ↦ hsq (m k)) δ
    exact ⟨hχ₀.symm.trans (existsUnique_character_comp_iff_trivial_on_generators
      qM hqM m hkerM.symm δ), htriv δ, hχ₀.symm⟩
  · intro V _ _ _ _ hV ρ hI hρ
    dsimp only
    let : Module.Finite ℂ V := hV
    let : Finite (KC).subtype.ker := by
      rw [(KC).subtype.ker_eq_bot_iff.mpr Subtype.val_injective]
      infer_instance
    have hdi := injective_mfderiv_of_finite_ker (KC).subtype hK
    have hperiod (k : a.root) : rot k (2 * Real.pi) = 1 := by
      apply Subtype.ext
      have he := congrFun ((hr k).project_eq_map_sl2Rotation hK (f k) (hf k) (hdf k)) (2 * Real.pi)
      rw [sl2Rotation_two_pi, map_one] at he
      exact he
    have hlevel := hasRepresentationLevelAtMost_half_iff_trivial_on_fixedCompactIdentityComponent
      θ a hs hi hK hdi ha φ (fun k ↦ (hφ k).2.1) (fun k ↦ (hφ k).2.2.2.1)
      (fun k ↦ (hφ k).2.2.2.2.2) rot (fun k ↦ (hr k).1) (fun k ↦ (hr k).2.1)
      (fun k ↦ (hr k).2.2.1) hperiod (fun k ↦ (hr k).mfderiv_rootCompactGenerator hK) hV ρ hρ
    refine ⟨hlevel, hlevel.trans ?_⟩
    constructor
    · intro ht
      apply existsUnique_componentCharacter_of_irreducible qK hqK hComm ρ
      rw [hkerK]
      exact ht
    · rintro ⟨_, charQ, hη, _⟩ k hk
      have hk' : qK k = 1 := MonoidHom.mem_ker.mp (hkerK.symm ▸ hk)
      ext v
      rw [hη k v, hk', map_one, Units.val_one, one_smul, Module.End.one_apply]

end Langlands.RealCoveringGroups
