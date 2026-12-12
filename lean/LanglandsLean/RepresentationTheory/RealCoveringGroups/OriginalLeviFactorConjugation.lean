import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import LanglandsLean.AlgebraicGroups.RootData.SplitCartanLieBasis
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth

/-! # Ambient conjugation on the original simply connected Levi factor -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.RootData
open LieAlgebra LieGroups LieModule RealCoveringGroup
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "RP" G:arg => (pt ⟶ (Grp.X G))
local notation "F" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, F G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

attribute [local instance] RealGroupPoints.over RealGroupPoints.groupObject RealGroupPoints.topology
local instance factorConjSmooth (G : Grp (Over S)) [Smooth G.X.hom] :
    Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
local instance factorConjConnected (G : Grp (Over S)) [GeometricallyConnected G.X.hom] :
    GeometricallyConnected (G.X.left ↘ S) := inferInstanceAs (GeometricallyConnected G.X.hom)
local instance factorConjAlgebraicGroup (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] :
    IsAlgebraicGroup G.X.left S := by
  let : IsAffineHom (G.X.left ↘ S) := isAffineHom_of_isAffine _
  infer_instance
attribute [local instance] RealGroupPoints.charts RealGroupPoints.lieGroup RealGroupPoints.hausdorff
local instance factorConjFiniteDimensional (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] :
    FiniteDimensional ℝ (Tangent G) := inferInstanceAs (FiniteDimensional ℝ (F G))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- If ambient conjugation preserves the differential image of the simply
connected simple factor, it is induced by a continuous automorphism of the
factor on its connected real points.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLeviFactor_conjugation_of_adjoint_range
    (H G : Grp (Over S)) [IsAffine H.X.left] [Smooth H.X.hom]
    [GeometricallyConnected H.X.hom] [ConnectedSpace (RP H)]
    [IsAffine G.X.left] [Smooth G.X.hom]
    (hH : IsAlgebraicallySimplyConnected ℝ H.X.left)
    (hcen : LieAlgebra.center ℝ (Tangent H) = ⊥)
    (f : H ⟶ G) (g : RP G) :
    let d := homLieHom (I := Chart H) (J := Chart G) (realGroupHom f) (realGroupHom_smooth f)
    Function.Injective d →
    (∀ x : Tangent H, lieAdjointEquiv (I := Chart G) g (d x) ∈ d.range) →
    ∃ a : RP H ≃ₜ* RP H, ∀ x, realGroupHom f (a x) = g * realGroupHom f x * g⁻¹ := by
  intro d hdi hd
  let r := lieAdjointEquiv (I := Chart G) g
  let j := LieEquiv.ofInjective d hdi
  let b : Tangent H →ₗ⁅ℝ⁆ d.range :=
    { toFun := fun x ↦ ⟨r (d x), hd x⟩
      map_add' := fun x y ↦ Subtype.ext ((r.toLieHom.comp d).map_add x y)
      map_smul' := fun s x ↦ Subtype.ext ((r.toLieHom.comp d).map_smul s x)
      map_lie' := fun {x y} ↦ Subtype.ext ((r.toLieHom.comp d).map_lie x y) }
  let t := j.symm.toLieHom.comp b
  have ht (x : Tangent H) : d (t x) = r (d x) :=
    congrArg Subtype.val (j.apply_symm_apply (b x))
  have hti : Function.Injective t := fun x y h ↦ hdi (r.injective
    ((ht x).symm.trans ((congrArg d h).trans (ht y))))
  let v := LieEquiv.ofBijective t ⟨hti, LinearMap.surjective_of_injective (f := t.toLinearMap) hti⟩
  obtain ⟨φ, _, hφ, hdφ⟩ := exists_etale_centralIsogeny_with_tangentLieEquiv H H hH v hcen
  let : φ.hom.hom.left.IsOver S := ⟨Over.w φ.hom.hom⟩
  let : IsMonHom (φ.hom.hom.left.asOver S) := inferInstanceAs (IsMonHom φ.hom.hom)
  let : IsIso φ.hom.hom.left := hH H.X.left φ.hom.hom.left hφ
  let : IsIso ((Over.forget S).map φ.hom.hom) := ‹IsIso φ.hom.hom.left›
  let : IsIso φ.hom.hom := isIso_of_reflects_iso φ.hom.hom (Over.forget S)
  let e : H ≅ H := Grp.mkIso' (asIso φ.hom.hom)
  let a : RP H ≃ₜ* RP H :=
    { toMulEquiv := ((yonedaGrp.mapIso e).app (Opposite.op (specOver ℝ ℝ))).groupIsoToMulEquiv
      continuous_toFun := (realGroupHom_smooth φ).continuous
      continuous_invFun := (realGroupHom_smooth e.inv).continuous }
  let c := (MulAut.conj g).toMonoidHom
  have hc : ContMDiff (Chart G) (Chart G) ∞ c := contMDiff_conjugation g
  have hf := realGroupHom_smooth f
  have hs := realGroupHom_smooth φ
  have he : (realGroupHom f).comp (realGroupHom φ) = c.comp (realGroupHom f) := by
    apply hom_eq_of_homLieDifferential_eq (I := Chart H) (J := Chart G)
      ((realGroupHom f).comp (realGroupHom φ)) (c.comp (realGroupHom f))
      (hf.comp hs) (hc.comp hf)
    rw [homLieDifferential_comp _ _ hs hf, homLieDifferential_comp _ _ hf hc]
    ext x
    change d (homLieDifferential (I := Chart H) (J := Chart H) (realGroupHom φ) x) =
      r (d x)
    rw [hdφ x]
    exact ht x
  exact ⟨a, fun x ↦ DFunLike.congr_fun he x⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- When the original simple-factor homomorphism identifies its simple
root vectors with the corresponding ambient root vectors, every
element centralizing the split torus acts on the factor over ambient
conjugation.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLeviFactor_conjugation_of_simpleRoots
    (H G T : Grp (Over S)) [IsAffine H.X.left] [Smooth H.X.hom]
    [GeometricallyConnected H.X.hom] [ConnectedSpace (RP H)]
    [IsAffine G.X.left] [Smooth G.X.hom] [IsAffine T.X.left] [Smooth T.X.hom]
    [IsKilling ℝ (Tangent H)] [IsKilling ℝ (Tangent G)]
    (hH : IsAlgebraicallySimplyConnected ℝ H.X.left)
    (f : H ⟶ G) (g : RP G) (j : T ⟶ G) (hg : ∀ t : RP T, Commute g (realGroupHom j t))
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (hj : (homLieDifferential (I := Chart T) (J := Chart G) (realGroupHom j)).toLinearMap.range =
      a.toSubmodule)
    (b : LieSubalgebra ℝ (Tangent H)) [b.IsCartanSubalgebra]
    [IsTriangularizable ℝ b (Tangent H)] (Δ : (IsKilling.rootSystem b).Base)
    (ψ : Δ.support → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent H) (hψ : ∀ i, ψ i ≠ 0)
    (hE : ∀ i, ψ i sl2E ∈ rootSpace b (i.val.val : b → ℝ))
    (hF : ∀ i, ψ i sl2F ∈ rootSpace b (-i.val.val : Weight ℝ b (Tangent H)))
    (s : Δ.support → a.root) :
    let d := homLieHom (I := Chart H) (J := Chart G) (realGroupHom f) (realGroupHom_smooth f)
    Function.Injective d →
    (∀ i, d (ψ i sl2E) ∈ rootSpace a ((s i).val : a → ℝ)) →
    (∀ i, d (ψ i sl2F) ∈ rootSpace a (-(s i).val : Weight ℝ a (Tangent G))) →
    ∃ α : RP H ≃ₜ* RP H, ∀ x, realGroupHom f (α x) = g * realGroupHom f x * g⁻¹ := by
  intro d hdi hdE hdF
  let r := lieAdjointEquiv (I := Chart G) g
  let c := (MulAut.conj g).toMonoidHom
  have hc : ContMDiff (Chart G) (Chart G) ∞ c := contMDiff_conjugation g
  have hcj : c.comp (realGroupHom j) = realGroupHom j := by
    apply MonoidHom.ext
    intro t
    change g * realGroupHom j t * g⁻¹ = realGroupHom j t
    rw [(hg t).eq, mul_assoc, mul_inv_cancel, mul_one]
  have hfix (X : a) : r (X : Tangent G) = (X : Tangent G) := by
    obtain ⟨Y, hY⟩ := (show (X : Tangent G) ∈
      (homLieDifferential (I := Chart T) (J := Chart G) (realGroupHom j)).toLinearMap.range by
        rw [hj]
        exact X.property)
    have h := homLieDifferential_comp (realGroupHom j) c (realGroupHom_smooth j) hc
    rw [hcj] at h
    rw [← hY]
    exact (DFunLike.congr_fun h Y).symm
  have hline (χ : Weight ℝ a (Tangent G)) (hχ : χ.IsNonZero)
      (x : Tangent H) (hx : x ≠ 0) (hxχ : d x ∈ rootSpace a χ) : r (d x) ∈ d.range := by
    have hdx : d x ≠ 0 := fun hz ↦ hx (hdi (hz.trans d.map_zero.symm))
    have hrx : r (d x) ∈ rootSpace a χ := by
      apply (mem_lieRootSpace_iff a χ _).mpr
      intro Y
      calc
        ⁅(Y : Tangent G), r (d x)⁆ = r ⁅(Y : Tangent G), d x⁆ := by
          rw [r.map_lie, hfix Y]
        _ = r (χ Y • d x) := congrArg r ((mem_lieRootSpace_iff a χ _).mp hxχ Y)
        _ = χ Y • r (d x) := r.map_smul _ _
    have hspan : (rootSpace a χ).toSubmodule = ℝ ∙ d x :=
      eq_span_singleton_of_mem_of_finrank_eq_one (IsKilling.finrank_rootSpace_eq_one χ hχ) hxχ hdx
    change r (d x) ∈ (rootSpace a χ).toSubmodule at hrx
    rw [hspan] at hrx
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hrx
    exact ⟨z • x, (d.map_smul z x).trans hz⟩
  let positiveRoot := fun i ↦ ψ i sl2E
  let negativeRoot := fun i ↦ ψ i sl2F
  have ht (i : Δ.support) : IsSl2Triple ((IsKilling.rootSystem b).coroot i : Tangent H)
      (positiveRoot i) (negativeRoot i) := by
    have h := sl2Hom_imageTriple (ψ i) (hψ i)
    have hH' := h.h_eq_coroot (b.isNonZero_coe_root i.val) (hE i) (hF i)
    rw [hH'] at h
    exact h
  let Q := d.range.comap (r.toLieHom.comp d)
  have hQ : LieSubalgebra.lieSpan ℝ _ (Set.range positiveRoot ∪ Set.range negativeRoot) ≤ Q := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hline (s i).val (a.isNonZero_coe_root (s i)) (positiveRoot i) (ht i).e_ne_zero (hdE i)
    · exact hline (-(s i).val) (a.isNonZero_coe_root (s i)).neg
        (negativeRoot i) (ht i).f_ne_zero (hdF i)
  rw [lieSpan_simpleRootVectors_eq_top Δ positiveRoot negativeRoot ht hE hF] at hQ
  exact exists_originalLeviFactor_conjugation_of_adjoint_range H G hH
    (center_eq_bot ℝ _) f g hdi (fun x ↦ hQ (show x ∈ (⊤ : LieSubalgebra ℝ _) from trivial))

end Langlands.RealCoveringGroups
