import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactSignMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLatticeCommutator
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualCocharacterSignMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactImageFromSignNaturality

/-! # Original compact image without a target root-datum realization -/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj commutatorElement Classical
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual algebraic coroot lifts and original endpoints suffice for the compact
image. No integral saturation of the target cocharacter lattice is assumed. -/
theorem actual_compact_image_of_root_endpoints
    {I J X Y X' Y' E : Type*}
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    [AddCommGroup X'] [AddCommGroup Y'] [Module.Free ℤ Y'] [Module.Finite ℤ Y']
    [Group E] (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem] [P.IsCrystallographic]
    (long : I) (t : I → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    {D' : RootDatum J X' Y'} {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}
    [IsCommMonObj (Torus T).X]
    (κ : P.corootSpan ℤ →ₗ[ℤ] Additive (𝔾ₘ R ⟶ Torus T))
    (d' : SplitRealRootDatum D' G' T')
    (f : Torus T' ⟶ Torus T) (ψ : Y' →ₗ[ℤ] P.corootSpan ℤ)
    (hf : ∀ y, d'.cocharacter y ≫ f = (κ (ψ y)).toMul)
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ integralNormalizedCorootForm P long t ht x y)
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) E)
    (M : Subgroup (pt ⟶ G.X)) (m : I → C.preimage M)
    (hm : Subgroup.closure (Set.range m) = ⊤)
    (hproj : ∀ i, C.proj (m i : E) =
      ((yonedaGrp.map T.arrow).app (op pt)).hom
        (cocharacterRealMap (κ (P.corootSpanMem ℤ i)).toMul (-1)))
    (metaplectic : I → Prop) (hmeta : ∀ i, metaplectic i ↔ ¬ (2 : ℤ) ∣ t i)
    (hcomm : ∀ i j, ⁅m i, m j⁆ =
      if metaplectic i ∧ metaplectic j then
        (preimageCover C M).z ^ P.pairingIn ℤ i j else 1)
    (M' : Subgroup (pt ⟶ (Torus T').X)) (hM' : ∀ p, p ∈ M' ↔ p ^ 2 = 1) :
    ∃ q : Multiplicative (P.corootSpan ℤ) →* M,
      (∀ x, (q x : pt ⟶ G.X) =
        ((yonedaGrp.map T.arrow).app (op pt)).hom (actualCocharacterSignHom (Torus T) κ x)) ∧
      Function.Surjective q ∧
      M'.map (((yonedaGrp.map T.arrow).app (op pt)).hom.comp
        ((yonedaGrp.map f).app (op pt)).hom) =
        (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype) := by
  let j := ((yonedaGrp.map T.arrow).app (op pt)).hom
  let qa := j.comp (actualCocharacterSignHom (Torus T) κ)
  obtain ⟨q, hqval, hq⟩ := exists_surjective_latticeSignMap_of_endpoint_generation
    C M qa (P.corootSpanMem ℤ) (closure_range_corootSpanMem_eq_top P) m hm
    (fun i ↦ (hproj i).symm)
  refine ⟨q, hqval, hq, ?_⟩
  let : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun a b ↦ by
      obtain ⟨x, rfl⟩ := hq a
      obtain ⟨y, rfl⟩ := hq b
      rw [← map_mul, ← map_mul, mul_comm] }
  have hqm (i : I) : (preimageCover C M).proj (m i) =
      q (Multiplicative.ofAdd (P.corootSpanMem ℤ i)) := by
    apply Subtype.ext
    exact (hproj i).trans (hqval _).symm
  have hnat (x : Y') : (j.comp ((yonedaGrp.map f).app (op pt)).hom)
      (d'.cocharacterSignHom (Multiplicative.ofAdd x)) =
      (q (Multiplicative.ofAdd (ψ x)) : pt ⟶ G.X) := by
    rw [hqval]
    apply congrArg j
    change (gmRealPoint (-1) ≫ (d'.cocharacter x).hom.hom) ≫ f.hom.hom =
      gmRealPoint (-1) ≫ (κ (ψ x)).toMul.hom.hom
    rw [Category.assoc]
    exact congrArg (fun c : 𝔾ₘ R ⟶ Torus T ↦ gmRealPoint (-1) ≫ c.hom.hom) (hf x)
  have hsource : M' = d'.cocharacterSignHom.range := by
    ext p
    rw [hM', d'.mem_range_cocharacterSignHom_iff]
  rw [hsource]
  exact map_sign_range_eq_center_of_naturality ψ (integralNormalizedCorootForm P long t ht)
    hψ M q hq d'.cocharacterSignHom (j.comp ((yonedaGrp.map f).app (op pt)).hom)
    hnat (preimageCover C M)
    (commutatorElement_lattice_of_root_endpoints P long t ht (preimageCover C M)
      q m hqm metaplectic hmeta hcomm)
end Langlands.RealCoveringGroups

