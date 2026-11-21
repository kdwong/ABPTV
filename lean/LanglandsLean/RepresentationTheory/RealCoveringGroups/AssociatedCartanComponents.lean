import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootIndexComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCorootUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCompactCartanKernel

/-! # Coroot endpoints in the identity component of a realized split group

The coroots of a split root datum agree with the normalized algebraic
coroots by uniqueness. Their values at minus one generate the intersection
of the compact Cartan with the real identity component.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure

local notation "R" => CommRingCat.of ℝ
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- In a realized split root datum, the coroot signs generate exactly the
intersection of the compact Cartan with the identity component. -/
theorem SplitRealRootDatum.compactCartan_connectedComponent_eq_coroot_signs
    {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {D : RootDatum I X Y} {G : Grp (Over (Spec R))} {T : Subobject G}
    (d : SplitRealRootDatum D G T)
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B : Subgroup (pt ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G T pt)
    (M : Subgroup (pt ⟶ (Torus T).X)) (hM : ∀ p, p ∈ M ↔ p ^ 2 = 1) :
    let : IsTopologicalGroup (pt ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
    let J := ((yonedaGrp.map T.arrow).app (op pt)).hom
    let m (i : I) : M := ⟨d.cocharacterSignHom (Multiplicative.ofAdd (D.coroot i)),
      (hM _).mpr ((d.mem_range_cocharacterSignHom_iff _).mp ⟨_, rfl⟩)⟩
    (Subgroup.connectedComponentOfOne (pt ⟶ G.X)).comap (J.comp M.subtype) =
      Subgroup.closure (Set.range m) := by
  let : IsTopologicalGroup (pt ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : Smooth (G.X.left ↘ Spec R) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec R) := inferInstanceAs (GeometricallyConnected G.X.hom)
  let : IsClosedImmersion T.arrow.hom.hom.left := d.maximal.1
  let : IsAffine (Torus T).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth (Torus T).X.hom := d.split.smooth
  obtain ⟨nK, cK, hLK, hcomp, hs, hi, hK, a, ha, htri, eA, heA, hneg, hab, φ, rot, f,
    χ, c, hφ, hr, hf, hdf, hχ, hχall, hχd, hcoroot, hdc⟩ :=
    exists_original_splitLinear_root_data G T θ d.maximal d.split ϑ hϑ hθ hc B hA
  let := cK
  let := hLK
  let := hcomp
  let := ha
  let := htri
  let K := cartanFixedSubgroup θ
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup IK ∞
  obtain ⟨dθ, hdθ, hInv, hPos, hRad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hθ hc
  let : HasCentralRadical ℝ (GroupLieAlgebra (Chart G) (pt ⟶ G.X)) := hRad
  have hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi)) := by
    rw [show mulAutDifferential θ hs hi = dθ from LieEquiv.ext fun x ↦ (hdθ x).symm]
    exact ⟨hInv, hPos⟩
  obtain ⟨_, _, _, _, _, hkerK⟩ := exists_original_compactCartan_mem_connectedComponent
    G T θ d.maximal d.split ϑ hϑ hθ hc hs hi a eA heA hneg hab φ rot hφ hr f hf hdf χ hχ hχall hχd
  obtain ⟨m₀, hm₀, hgen, _⟩ := original_compactCartan_connectedComponent_eq_coroot_endpoints
    G T θ d.maximal.1 d.split hs hi hK hCartan a hneg eA φ (fun i ↦ (hφ i).2.1)
    (fun i ↦ (hφ i).2.2.2.1) (fun i ↦ (hφ i).2.2.2.2.2)
    rot hr f hf hdf χ (fun i ↦ (hχ i).2) hχd c hdc
  let : T.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
  have hχ' (α : a.root) : χ α ≠ (0 : Torus T ⟶ 𝔾ₘ R) ∧
      ∃ v, v ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (Torus T).X.left
        T.arrow.hom.hom.left (χ α) v :=
    ⟨(hχ α).1, φ α sl2E, (sl2Hom_imageTriple (φ α) (hφ α).2.1).e_ne_zero, (hχ α).2⟩
  obtain ⟨r, hrχ⟩ := d.exists_rootIndexEquiv a eA χ hχ' hχall hχd
  have hrc (i : I) : d.cocharacter (D.coroot i) = c (r i) := by
    have hci : IsAlgebraicCoroot T.arrow (χ (r i)) (d.cocharacter (D.coroot i)) := by
      rw [hrχ]
      exact d.coroot i
    exact algebraicCoroot_eq_of_geometricMaximality G T d.maximal d.split
      ϑ hϑ θ hθ B hA hc (χ (r i)) (hχ' (r i)) _ _ hci (hcoroot (r i))
  let J := ((yonedaGrp.map T.arrow).app (op pt)).hom
  have hJi : Function.Injective J := subgroupSchemePoints_injective G T pt
  let N := K ⊓ subgroupSchemePoints G T pt
  have hMN : M.map J = N := by
    have hC := (cartanInvolution_inverts_splitCartan G T d.maximal.1 d.split ϑ hϑ θ hθ B hA).2
    ext x
    change x ∈ M.map J ↔ x ∈ K ⊓ subgroupSchemePoints G T pt
    rw [inf_comm, ← hA]
    change x ∈ M.map J ↔ x ∈ compactCartanIntersection θ B
    rw [hC, hA]
    change x ∈ M.map J ↔ x ∈ J.range ∧ x ^ 2 = 1
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, by rw [← map_pow, (hM y).mp hy, map_one]⟩
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, (hM y).mpr (hJi (by rw [map_pow, hy, map_one])), rfl⟩
  let j : M →* N := (J.comp M.subtype).codRestrict N fun x ↦
    hMN ▸ (show J x.val ∈ M.map J from ⟨x.val, x.property, rfl⟩)
  have hji : Function.Injective j := fun x y h ↦
    Subtype.ext (hJi (congrArg Subtype.val h))
  have hjs : Function.Surjective j := by
    intro y
    obtain ⟨x, hx, he⟩ := (show y.val ∈ M.map J from hMN.symm ▸ y.property)
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let m (i : I) : M := ⟨d.cocharacterSignHom (Multiplicative.ofAdd (D.coroot i)),
    (hM _).mpr ((d.mem_range_cocharacterSignHom_iff _).mp ⟨_, rfl⟩)⟩
  have hm (i : I) : j (m i) = m₀ (r i) := by
    apply Subtype.ext
    change J (cocharacterRealMap (d.cocharacter (D.coroot i)) (-1)) = _
    rw [hrc, hm₀]
    change (gmRealPoint (-1) ≫ (c (r i)).hom.hom) ≫ T.arrow.hom.hom =
      gmRealPoint (-1) ≫ ((c (r i)).hom.hom ≫ T.arrow.hom.hom)
    exact Category.assoc _ _ _
  let G₀ := Subgroup.connectedComponentOfOne (pt ⟶ G.X)
  let : G₀.Normal := connectedComponentOfOne_normal _
  have hN : G₀.comap N.subtype = Subgroup.closure (Set.range m₀) := by
    calc
      _ = ((QuotientGroup.mk' G₀).comp K.subtype).ker.comap
          (Subgroup.inclusion (show N ≤ K from inf_le_left)) := by
        ext x
        change x.val ∈ G₀ ↔ (↑x.val : (pt ⟶ G.X) ⧸ G₀) = 1
        exact (QuotientGroup.eq_one_iff x.val).symm
      _ = _ := by rw [hkerK, hgen]
  change G₀.comap (J.comp M.subtype) = Subgroup.closure (Set.range m)
  apply Subgroup.map_injective hji
  change ((G₀.comap N.subtype).comap j).map j = _
  rw [Subgroup.map_comap_eq_self_of_surjective hjs, hN, MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨m (r.symm α), ⟨r.symm α, rfl⟩, by rw [hm, r.apply_symm_apply]⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨r i, (hm i).symm⟩

local instance associatedComponentsLatticeFree {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : Submodule ℤ V) [Module.Finite ℤ L] : Module.Free ℤ L := by
  let : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  exact Module.free_of_finite_type_torsion_free'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- For the retained datum, the kernel of the associated map on the compact
Cartan is its intersection with the identity component of the associated
real group. -/
theorem associated_compactCartan_ker_eq_connectedComponent_retained
    {I X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem] [P.IsCrystallographic]
    {G G' : Grp (Over (Spec R))} {T : Subobject G} {T' : Subobject G'}
    (d : SplitRealRootDatum (rootDatumOnCoweightLattice P (P.corootSpan ℤ)
      (corootSpan_le_integralCoweightLattice P) le_rfl) G T)
    (d' : SplitRealRootDatum (associatedRootDatum P) G' T')
    (f : Torus T' ⟶ Torus T)
    (hf : ∀ y, d'.cocharacter y ≫ f = d.cocharacter
      (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (P.corootSpan ℤ) y))
    (ϑ : G' ⟶ G') (hϑ : ϑ ≫ ϑ = 𝟙 G') (θ : MulAut (pt ⟶ G'.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G'.X.left ℂ) (complexPointsTopology G'.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G'.X.left Complex.conjAe.toAlgHom z})
    (B : Subgroup (pt ⟶ G'.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G' T' pt) :
    let : IsAffineHom G'.X.hom := d'.algebraic.2.1
    let : IsAffine G'.X.left := isAffine_of_isAffineHom G'.X.hom
    let : Smooth G'.X.hom := d'.algebraic.1
    let : IsTopologicalGroup (pt ⟶ G'.X) := topologicalGroup_of_lieGroup (Chart G') ∞
    let M' := d'.cocharacterSignHom.range
    ((((yonedaGrp.map f).app (op pt)).hom).comp M'.subtype).ker =
      (Subgroup.connectedComponentOfOne (pt ⟶ G'.X)).comap
        ((((yonedaGrp.map T'.arrow).app (op pt)).hom).comp M'.subtype) := by
  let : IsAffineHom G'.X.hom := d'.algebraic.2.1
  let : IsAffine G'.X.left := isAffine_of_isAffineHom G'.X.hom
  let : Smooth G'.X.hom := d'.algebraic.1
  let : GeometricallyConnected G'.X.hom := d'.algebraic.2.2.2
  let : IsTopologicalGroup (pt ⟶ G'.X) := topologicalGroup_of_lieGroup (Chart G') ∞
  let M' := d'.cocharacterSignHom.range
  let hM' := d'.mem_range_cocharacterSignHom_iff
  exact (associated_compactCartan_ker_retained P d f M' hM' d' hf).trans
    (d'.compactCartan_connectedComponent_eq_coroot_signs ϑ hϑ θ hθ hc B hA M' hM').symm

end Langlands.RealCoveringGroups
