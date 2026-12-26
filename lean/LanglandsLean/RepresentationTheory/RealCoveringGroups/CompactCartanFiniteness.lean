import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation

/-!
# Finiteness of the original compact Cartan intersection

The original split torus is a closed subgroup scheme and its real points
are the original Borel intersection. If the original fixed subgroup is
compact, its inverse image on the torus is compact by the closed-immersion
theorem. The split-torus result gives finiteness and the square-one assertion
on the original subgroup. This is the finiteness part of Comparison A1.1.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Topology
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

local instance (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) := ⟨G.X.hom⟩

local instance (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) := G.grp

local instance (G : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ G.X) :=
  realPointsTopology G.X.left

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 100000 in
/-- The intersection of the original closed split torus with a compact
subgroup is finite and consists of points of square one.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem compact_inter_original_splitTorus_finite_and_sq_eq_one
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hT : Langlands.Tori.IsSplitTorus ℝ (P : Grp _))
    (K : Subgroup (S ⟶ G.X)) [CompactSpace K] :
    let M := subgroupSchemePoints G P S ⊓ K
    Finite M ∧ ∀ x : M, x ^ 2 = 1 := by
  intro M
  let T : Grp (Over (Spec R)) := P
  let f : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  let q : T.X.left.asOver (Spec R) ⟶ G.X.left.asOver (Spec R) := P.arrow.hom.hom
  let : IsClosedImmersion q.left := hP
  have hf : IsClosedEmbedding f := by
    change @IsClosedEmbedding _ _ (realPointsTopology T.X.left) (realPointsTopology G.X.left)
      (fun p : points ℝ T.X.left ℝ ↦ p ≫ q)
    exact isClosedEmbedding_realPoints_closedImmersion q
  let H := K.comap f
  have hk : IsCompact (K : Set (S ⟶ G.X)) := isCompact_iff_compactSpace.mpr inferInstance
  have hc : CompactSpace H := isCompact_iff_compactSpace.mp (hf.isProperMap.isCompact_preimage hk)
  obtain ⟨hfin, hsq⟩ := @Langlands.Tori.compactSubgroup_finite_and_sq_eq_one T hT H hc
  have heq : H.map f = M := by
    change (K.comap f).map f = _
    rw [Subgroup.map_comap_eq]
    rfl
  let : Group ↥M := M.toGroup
  let : Group ↥(H.map f) := (H.map f).toGroup
  let : Group ↥H := H.toGroup
  let e : ↥(H.map f) ≃* ↥M := MulEquiv.subgroupCongr heq
  let F : H →* M := e.toMonoidHom.comp (f.subgroupMap H)
  have hF : Function.Surjective F := e.surjective.comp (f.subgroupMap_surjective H)
  refine ⟨Finite.of_surjective F hF, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hF x
  rw [← map_pow, hsq, map_one]

set_option backward.isDefEq.respectTransparency false in
/-- The original compact Cartan intersection is finite and consists of
points of square one when the original Borel intersection is the real-point
subgroup of a closed split torus and the original fixed subgroup is compact. -/
theorem compactCartanIntersection_finite_and_sq_eq_one
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hT : Langlands.Tori.IsSplitTorus ℝ (P : Grp _))
    (θ : MulAut (S ⟶ G.X)) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)] :
    Finite (compactCartanIntersection θ B) ∧
      ∀ x : compactCartanIntersection θ B, x ^ 2 = 1 := by
  let K := cartanFixedSubgroup θ
  let M := subgroupSchemePoints G P S ⊓ K
  let : Group ↥M := M.toGroup
  let : Group ↥(compactCartanIntersection θ B) := (compactCartanIntersection θ B).toGroup
  let e : compactCartanIntersection θ B ≃* ↥M :=
    MulEquiv.subgroupCongr (congrArg (fun a : Subgroup (S ⟶ G.X) ↦ a ⊓ K) hA)
  obtain ⟨hfin, hsq⟩ := compact_inter_original_splitTorus_finite_and_sq_eq_one G P hP hT K
  let := hfin
  refine ⟨Finite.of_injective e e.injective, fun x ↦ e.injective ?_⟩
  rw [map_pow, map_one, hsq]

set_option backward.isDefEq.respectTransparency false in
/-- The original algebraic involution acts by inversion on the original closed split
Cartan, whose real points are the specified Borel intersection. Consequently its
intersection with the compact fixed subgroup consists exactly of its two-torsion.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem cartanInvolution_inverts_splitCartan
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hT : Langlands.Tori.IsSplitTorus ℝ (P : Grp _))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)] :
    P.arrow.hom.hom ≫ ϑ.hom.hom = (P.arrow.hom.hom)⁻¹ ∧
      ∀ x, x ∈ compactCartanIntersection θ B ↔
        x ∈ borelThetaIntersection θ B ∧ x ^ 2 = 1 := by
  let T : Grp (Over (Spec R)) := P
  let i : T.X ⟶ G.X := P.arrow.hom.hom
  let f : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  let A := borelThetaIntersection θ B
  have hrange : A = f.range := hA
  have hθ : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hstable {x} (hx : x ∈ A) : θ x ∈ A := by
    have hm : θ x ∈ A.map θ.toMonoidHom := ⟨x, hx, rfl⟩
    rwa [borelThetaIntersection_map θ B hθ] at hm
  have hcomm {x y} (hx : x ∈ A) (hy : y ∈ A) : Commute x y := by
    rw [hrange] at hx hy
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact (show Commute p q from Langlands.Tori.realPoints_mul_comm T hT p q).map f
  have hmem (p : S ⟶ T.X) : f p ∈ A := by
    rw [hrange]
    exact ⟨p, rfl⟩
  obtain ⟨_, hM⟩ := compactCartanIntersection_finite_and_sq_eq_one G P hP hT θ B hA
  have hsq (p : S ⟶ T.X) : (f p * θ (f p)) ^ 2 = 1 := by
    have hfix : θ (f p * θ (f p)) = f p * θ (f p) := by
      rw [map_mul, hθ]
      exact (hcomm (hmem p) (hstable (hmem p))).eq.symm
    let x : compactCartanIntersection θ B :=
      ⟨_, (mem_compactCartanIntersection θ B _).mpr
        ⟨A.mul_mem (hmem p) (hstable (hmem p)), hfix⟩⟩
    exact congrArg (fun y : compactCartanIntersection θ B ↦ (y : S ⟶ G.X)) (hM x)
  let n : T.X ⟶ G.X := i * (i ≫ ϑ.hom.hom)
  have hn_apply (p : S ⟶ T.X) : p ≫ n = f p * θ (f p) := by
    change p ≫ (i * (i ≫ ϑ.hom.hom)) = _
    rw [MonObj.comp_mul, ← Category.assoc]
    change f p * (f p ≫ ϑ.hom.hom) = _
    rw [← hreal]
  have hn : n = 1 := by
    apply Langlands.Tori.eq_of_comp_squareRealPoints T hT
    intro p
    rw [hn_apply, MonObj.comp_one, map_pow, map_pow,
      ← (hcomm (hmem p) (hstable (hmem p))).mul_pow, hsq]
  have hinv : i ≫ ϑ.hom.hom = i⁻¹ := eq_inv_of_mul_eq_one_right hn
  refine ⟨hinv, fun x ↦ ?_⟩
  have hpoint (hx : x ∈ A) : θ x = x⁻¹ := by
    rw [hrange] at hx
    obtain ⟨p, rfl⟩ := hx
    change θ (p ≫ i) = (p ≫ i)⁻¹
    rw [hreal, Category.assoc, hinv, GrpObj.comp_inv]
  rw [mem_compactCartanIntersection]
  refine and_congr_right fun hx ↦ ?_
  rw [hpoint hx, pow_two]
  constructor
  · intro h
    exact (congrArg (x * ·) h.symm).trans (mul_inv_cancel x)
  · intro h
    exact (eq_inv_of_mul_eq_one_right h).symm

set_option backward.isDefEq.respectTransparency false in
/-- In a basis of its split Cartan's character lattice the original compact
Cartan intersection is the product of the corresponding real sign groups.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem compactCartanIntersection_mulEquiv_signs
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) {L : Type} [AddCommGroup L] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ L)
    (e : (P : Grp (Over (Spec R))) ≅
      { X := diagGroupOver R L, grp := diagGroupOver.instGrpObj R L })
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)] :
    Nonempty (compactCartanIntersection θ B ≃* (Fin r → rootsOfUnity 2 ℝ)) := by
  let : Module.Free ℤ L := Module.Free.of_basis b
  let : Module.Finite ℤ L := Module.Finite.of_basis b
  have hT : Langlands.Tori.IsSplitTorus ℝ (P : Grp _) :=
    ⟨FGModuleCat.of ℤ L, inferInstance, ⟨e⟩⟩
  let T : Grp (Over (Spec R)) := P
  let f : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  let M := compactCartanIntersection θ B
  let H := M.comap f
  have hfi : Function.Injective f := by
    have : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map P.arrow))
    intro p q hpq
    exact (cancel_mono P.arrow.hom.hom).mp hpq
  have hrange : borelThetaIntersection θ B = f.range := hA
  have hM := (cartanInvolution_inverts_splitCartan G P hP hT ϑ hϑ θ hreal B hA).2
  have hH (p : S ⟶ T.X) : p ∈ H ↔ p ^ 2 = 1 := by
    change f p ∈ compactCartanIntersection θ B ↔ p ^ 2 = 1
    rw [hM, hrange]
    constructor
    · intro hp
      apply hfi
      rw [map_pow, map_one]
      exact hp.2
    · intro hp
      exact ⟨⟨p, rfl⟩, by simpa only [map_pow, map_one] using congrArg f hp⟩
  have hbij : Function.Bijective (f.subgroupComap M) := by
    refine ⟨fun p q hpq ↦ Subtype.ext (hfi (congrArg Subtype.val hpq)), ?_⟩
    intro x
    have hx : x.val ∈ f.range := hrange ▸ ((hM x.val).mp x.property).1
    obtain ⟨p, hp⟩ := hx
    exact ⟨⟨p, by change f p ∈ M; exact hp.symm ▸ x.property⟩, Subtype.ext hp⟩
  exact ⟨(MulEquiv.ofBijective (f.subgroupComap M) hbij).symm.trans
    (Langlands.Tori.realPoints_subgroup_mulEquiv_signs T b e H hH)⟩

/-- The original compact Cartan intersection has order two to the rank
of the split torus.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem natCard_compactCartanIntersection_eq_two_pow
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) {L : Type} [AddCommGroup L] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ L)
    (e : (P : Grp (Over (Spec R))) ≅
      { X := diagGroupOver R L, grp := diagGroupOver.instGrpObj R L })
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)] :
    Nat.card (compactCartanIntersection θ B) = 2 ^ r := by
  obtain ⟨eM⟩ := compactCartanIntersection_mulEquiv_signs G P hP b e ϑ hϑ θ hreal B hA
  have hsign : Nat.card (rootsOfUnity 2 ℝ) = 2 := by
    let z : rootsOfUnity 2 ℝ := ⟨-1, (mem_rootsOfUnity' 2 (-1 : ℝˣ)).mpr (by simp)⟩
    refine Nat.card_eq_two_iff.mpr ⟨1, z, ?_, ?_⟩
    · intro h
      have he := congrArg (fun x : rootsOfUnity 2 ℝ ↦ ((x : ℝˣ) : ℝ)) h
      change (1 : ℝ) = -1 at he
      norm_num at he
    · ext x
      have hx : ((x : ℝˣ) : ℝ) ^ 2 = 1 := (mem_rootsOfUnity' 2 (x : ℝˣ)).mp x.property
      refine iff_of_true ?_ (Set.mem_univ x)
      rcases sq_eq_one_iff.mp hx with h | h
      · exact Or.inl (Subtype.ext (Units.ext h))
      · exact Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext (Units.ext h)))
  rw [Nat.card_congr eM.toEquiv, Nat.card_fun, hsign, Nat.card_fin]

/-- The inverse image of a finite subgroup under the original double
covering projection is finite.

Blueprint: unitary_shimura.covering_subgroups
-/
theorem finite_preimage_of_finite {G E : Type*} [Group G] [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (H : Subgroup G) [Finite H] :
    Finite (C.preimage H) := by
  let f := C.proj.subgroupComap H
  let : Finite C.proj.ker := proj_ker_finite C
  have hk : Finite f.ker :=
    Finite.of_injective (fun x : f.ker ↦ (⟨(x.val : E), by
      exact congrArg (fun z : H ↦ (z : G)) x.property⟩ : C.proj.ker))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : C.proj.ker ↦ (z : E)) h)))
  exact f.finite_iff_finite_ker_range.mpr ⟨hk, inferInstance⟩

end Langlands.RealCoveringGroups
