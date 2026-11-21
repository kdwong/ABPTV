import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentIsogeny
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorCoverComparison

/-! # The pullback cover on the real points of a Levi factor -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieGroups LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open RealCoveringGroup
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ Grp.X G)
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

attribute [local instance] originalComponentIsogenyOver originalComponentIsogenyGrp
  originalComponentIsogenyTopology originalComponentIsogenySmooth
  originalComponentIsogenyConnected
  originalComponentIsogenyAlgebraicGroup originalComponentIsogenyCharts
  originalComponentIsogenyLieGroup originalComponentIsogenyT2
  originalComponentIsogenyRegularity originalComponentIsogenyTopologicalGroup

local instance (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom] :
    FiniteDimensional ℝ (Tangent G) :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- For the real points of an algebraic factor map with the prescribed
simple rank-one maps and Cartan entries, the full-rotation formulas give
the connected and split alternatives for the pullback.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLeviFactor_doubleCover_classification
    (G H : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] [IsAffine H.X.left] [Smooth H.X.hom]
    [IsKilling ℝ (Tangent G)] [IsSimple ℝ (Tangent G)]
    [IsKilling ℝ (Tangent H)] [IsSimple ℝ (Tangent H)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (b : LieSubalgebra ℝ (Tangent H)) [b.IsCartanSubalgebra]
    [IsTriangularizable ℝ b (Tangent H)]
    (Δ : (IsKilling.rootSystem a).Base) (ΔH : (IsKilling.rootSystem b).Base)
    {E : Type*} (sH : E ≃ ΔH.support) (t : E ↪ Δ.support)
    (hE : Nonempty E)
    (hpair : ∀ i j : E, (IsKilling.rootSystem b).pairing (sH i) (sH j) =
      (IsKilling.rootSystem a).pairing (t i) (t j))
    {V W : Type} [Group V] [Group W] [TopologicalSpace V] [TopologicalSpace W]
    [IsTopologicalGroup V] [IsTopologicalGroup W] [T2Space V] [T2Space W] [ConnectedSpace W]
    (C : AlgebraicDoubleCover (RP G) V) (D : AlgebraicDoubleCover (RP H) W)
    (f : H ⟶ G) (hC : IsTopologicalDoubleCover C) (hD : IsTopologicalDoubleCover D)
    (p : a.root → RealSL 2 →* RP G) (hp : ∀ i, Continuous (p i))
    (q : b.root → RealSL 2 →* RP H) (hq : ∀ i, Continuous (q i))
    (hcompat : ∀ i : E, (realGroupHom f).comp (q (sH i)) = p (t i))
    (hambient : let P := IsKilling.rootSystem a
      let B := P.posRootForm ℤ
      ∀ i, let loop := rankOneRotationLoop (p i) (hp i)
        hC.liftPath loop 1 (loop.source.trans C.proj.map_one.symm) 1 = 1 ↔
          ¬ (P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i))
    (hsource : let Q := IsKilling.rootSystem b
      let B := Q.posRootForm ℤ
      ∀ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
        [T2Space F] [ConnectedSpace F]
        (D' : AlgebraicDoubleCover (RP H) F) (hD' : IsCoveringMap (D'.proj : F → RP H)),
        (∃ i, Q.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i) ∧ ∀ i,
          let loop := rankOneRotationLoop (q i) (hq i)
          hD'.liftPath loop 1 (loop.source.trans D'.proj.map_one.symm) 1 = 1 ↔
            ¬ (Q.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i)) :
    let P := IsKilling.rootSystem a
    let Q := IsKilling.rootSystem b
    let B := P.posRootForm ℤ
    let B' := Q.posRootForm ℤ
    let g := realGroupHom f
    let C' := doubleCoverPullback C g
    let covered := ∃ i : E, P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength (t i)
    (covered ↔ PathConnectedSpace (doubleCoverPullbackSubgroup C g)) ∧
    (covered → (∃ e : doubleCoverPullbackSubgroup C g ≃ₜ* W,
      (∀ x, D.proj (e x) = C'.proj x) ∧ e C'.z = D.z) ∧
      ∀ i : E, (Q.IsG2 ∨ ∀ j, B'.rootLength j ≤ B'.rootLength (sH i)) ↔
        (P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength (t i))) ∧
    (¬ covered → ∃ sectionHom : RP H →* doubleCoverPullbackSubgroup C g,
      Continuous sectionHom ∧ C'.proj.comp sectionHom = MonoidHom.id (RP H)) := by
  classical
  intro P Q B B' g C' covered
  let : ConnectedSpace (RP H) := D.surjective.connectedSpace hD.continuous
  let : LocallyPathConnectedSpace (RP H) :=
    ChartedSpace.locallyPathConnectedSpace (Model H) (RP H)
  let : PathConnectedSpace (RP H) := PathConnectedSpace.of_locallyPathConnectedSpace
  let : Nonempty b.root := Nonempty.map (fun i : E ↦ (sH i).val) hE
  let s := sH.symm.toEmbedding.trans t
  have hs (i j : ΔH.support) : Q.pairingIn ℤ i j = P.pairingIn ℤ (s i) (s j) := by
    apply Int.cast_injective (α := ℝ)
    change algebraMap ℤ ℝ (Q.pairingIn ℤ i j) = algebraMap ℤ ℝ (P.pairingIn ℤ (s i) (s j))
    rw [Q.algebraMap_pairingIn, P.algebraMap_pairingIn]
    simpa only [s, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
      using hpair (sH.symm i) (sH.symm j)
  have he (i : ΔH.support) : g.comp (q i) = p (s i) := by
    simpa only [s, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
      using hcompat (sH.symm i)
  have h := leviFactor_doubleCover_classification P Q Δ ΔH s hs B B' C D g hC
    (realGroupHom_smooth f).continuous hD q hq p hp he hambient hsource
  have hc : covered ↔ ∃ i : ΔH.support, P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength (s i) := by
    exact sH.exists_congr fun i ↦ by simp [s]
  exact ⟨hc.trans h.1, fun hcov ↦
    ⟨(h.2.1 (hc.mp hcov)).1, fun i ↦ by simpa [s] using (h.2.1 (hc.mp hcov)).2 (sH i)⟩,
    fun hn ↦ h.2.2 (fun hcov ↦ hn (hc.mpr hcov))⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The étale central isogeny onto the original algebraic Levi factor
has a connected pullback precisely for a component containing an ambient
metaplectic simple root. The rank-one families satisfy the full-rotation
formulas of the original split Cartans.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLevi_componentIsogeny_with_cover
    (G A H : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] [IsAffine A.X.left] [Smooth A.X.hom]
    [IsAffine H.X.left] [Smooth H.X.hom] [GeometricallyConnected H.X.hom]
    (hH : IsAlgebraicallySimplyConnected ℝ H.X.left)
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A)
    [IsKilling ℝ (Tangent G)] [IsSimple ℝ (Tangent G)]
    [IsKilling ℝ (Tangent H)] [IsSimple ℝ (Tangent H)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom j)).toLinearMap.range =
      a.toSubmodule) (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom]
    (hL : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)))
    (θ : Tangent G ≃ₗ⁅ℝ⁆ Tangent G) (hθ : IsCartanInvolution θ)
    (hθa : ∀ x : a, θ (x : Tangent G) = -(x : Tangent G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G) (hφ : ∀ α, φ α ≠ 0)
    (hφE : ∀ α, φ α sl2E ∈ weightSpace (Tangent G) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (p : a.root → RealSL 2 →* RP G)
    (hp : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (p α))
    (hdp : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      homLieDifferential (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := Chart G) (p α) X =
        φ α (sl2TangentLieEquiv X))
    (Δ : (IsKilling.rootSystem a).Base)
    (hdom : ∀ i ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot i.1)).im)
    (b : LieSubalgebra ℝ (Tangent H)) [b.IsCartanSubalgebra]
    [IsTriangularizable ℝ b (Tangent H)] (ΔH : (IsKilling.rootSystem b).Base)
    (ψ : b.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent H) (hψ : ∀ k, ψ k ≠ 0)
    (hψE : ∀ k, ψ k sl2E ∈ weightSpace (Tangent H) (k.val : b → ℝ))
    (hψF : ∀ k, ψ k sl2F ∈ rootSpace b (-k.val : Weight ℝ b (Tangent H)))
    (q : b.root → RealSL 2 →* RP H)
    (hq : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart H) ∞ (q α))
    (hdq : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      homLieDifferential (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := Chart H) (q α) X =
        ψ α (sl2TangentLieEquiv X))
    {V W : Type} [Group V] [Group W] [TopologicalSpace V] [TopologicalSpace W]
    [IsTopologicalGroup V] [IsTopologicalGroup W] [T2Space V] [T2Space W] [ConnectedSpace W]
    (C : AlgebraicDoubleCover (RP G) V) (D : AlgebraicDoubleCover (RP H) W)
    (hC : IsTopologicalDoubleCover C) (hD : IsTopologicalDoubleCover D)
    (hambient : let P := IsKilling.rootSystem a
      let B := P.posRootForm ℤ
      ∀ i, let loop := rankOneRotationLoop (p i) (hp i).continuous
        hC.liftPath loop 1 (loop.source.trans C.proj.map_one.symm) 1 = 1 ↔
          ¬ (P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i))
    (hsource : let Q := IsKilling.rootSystem b
      let B := Q.posRootForm ℤ
      ∀ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
        [T2Space F] [ConnectedSpace F]
        (D' : AlgebraicDoubleCover (RP H) F) (hD' : IsCoveringMap (D'.proj : F → RP H)),
        (∃ i, Q.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i) ∧ (∀ i,
          let loop := rankOneRotationLoop (q i) (hq i).continuous
          hD'.liftPath loop 1 (loop.source.trans D'.proj.map_one.symm) 1 = 1 ↔
            ¬ (Q.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i))) :
    let P := IsKilling.rootSystem a
    let Q := IsKilling.rootSystem b
    let T : Set a.root := {k ∈ Δ.support | (ν (IsKilling.coroot k.1)).im = 0}
    ∀ i : T,
      let E : Set T := {k | Relation.EqvGen (fun x y : T ↦ x ≠ y ∧ P.pairing x y ≠ 0) i k}
      ∀ sH : E ≃ ΔH.support,
      (∀ k l : E, Q.pairing (sH k) (sH l) = P.pairing k.val.val l.val.val) →
      let M := (L : Grp (Over (Spec R)))
      ∃ (I : LieIdeal ℝ (derivedSeries ℝ (Tangent M) 1))
        (J : Grp (Over (Spec R))) (iJ : J ⟶ M) (f : H ⟶ J),
        IsAtom I ∧ IsClosedImmersion iJ.hom.hom.left ∧
        IsAffine J.X.left ∧ Smooth J.X.hom ∧ GeometricallyConnected J.X.hom ∧
        letI : f.hom.hom.left.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
        letI : IsMonHom (f.hom.hom.left.asOver (Spec R)) :=
          inferInstanceAs (IsMonHom f.hom.hom)
        Etale f.hom.hom.left ∧ IsCentralIsogeny («S» := Spec R) f.hom.hom.left ∧
        Function.Injective (homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom (f ≫ iJ))) ∧
        (homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom (f ≫ iJ))).toLinearMap.range =
          I.toSubmodule.map (derivedSeries ℝ (Tangent M) 1).incl.toLinearMap ∧
        (∀ j : T, φ j.val sl2E ∈
          (I.toSubmodule.map (derivedSeries ℝ (Tangent M) 1).incl.toLinearMap).map
            (homLieDifferential (I := Chart M) (J := Chart G) (realGroupHom L.arrow)).toLinearMap ↔
          j ∈ E) ∧
        (Subgroup.connectedComponentOfOne (RP H)).map (realGroupHom (f ≫ iJ)) =
          lieSubalgebraSubgroup (I.toLieSubalgebra.map (derivedSeries ℝ (Tangent M) 1).incl) ∧
        let g := realGroupHom ((f ≫ iJ) ≫ L.arrow)
        (∀ k : E, g.comp (q (sH k)) = p k.val.val) ∧
        let C' := doubleCoverPullback C g
        let B := P.posRootForm ℤ
        let B' := Q.posRootForm ℤ
        let covered := ∃ k : E, P.IsG2 ∨ ∀ l, B.rootLength l ≤ B.rootLength k.val.val
        (covered ↔ PathConnectedSpace (doubleCoverPullbackSubgroup C g)) ∧
        (covered → (∃ e : doubleCoverPullbackSubgroup C g ≃ₜ* W,
          (∀ x, D.proj (e x) = C'.proj x) ∧ e C'.z = D.z) ∧
          ∀ k : E, (Q.IsG2 ∨ ∀ l, B'.rootLength l ≤ B'.rootLength (sH k)) ↔
            (P.IsG2 ∨ ∀ l, B.rootLength l ≤ B.rootLength k.val.val)) ∧
        (¬ covered → ∃ sectionHom : RP H →* doubleCoverPullbackSubgroup C g,
          Continuous sectionHom ∧ C'.proj.comp sectionHom = MonoidHom.id (RP H)) := by
  intro P Q T i E sH hpair M
  obtain ⟨I, J, iJ, f, hI, hiJ, hJa, hJs, hJc, hf, hfc, hdfi, hdfr, hclass, hconn, hcomp⟩ :=
    exists_originalLevi_componentIsogeny G A H hH j hA a ha ν L hL θ hθ hθa
      φ hφ hφE hτ p hp hdp Δ hdom b ΔH
      (fun k ↦ ψ k) (fun k ↦ hψ k)
      (fun k ↦ weightSpace_le_genWeightSpace (Tangent H) _ (hψE k)) (fun k ↦ hψF k)
      (fun k ↦ q k) (fun k ↦ hq k) (fun k ↦ hdq k) i sH hpair
  let t : E ↪ Δ.support :=
    ⟨fun k ↦ ⟨k.val.val, k.val.property.1⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun k : Δ.support ↦ k.val) h))⟩
  refine ⟨I, J, iJ, f, hI, hiJ, hJa, hJs, hJc, hf, hfc, hdfi, hdfr, hclass, hconn, hcomp, ?_⟩
  exact originalLeviFactor_doubleCover_classification G H a b Δ ΔH sH t
    ⟨⟨i, Relation.EqvGen.refl i⟩⟩ hpair C D ((f ≫ iJ) ≫ L.arrow) hC hD
    p (fun k ↦ (hp k).continuous) q (fun k ↦ (hq k).continuous) hcomp hambient hsource

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The differential of the original Levi factor map sends the simple
coroots of the source Cartan to the matched ambient coroots. The pullback
of the ambient parameter to that Cartan is real if all these coroot
values are real.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLeviFactor_realParameter
    (G H : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] [IsAffine H.X.left] [Smooth H.X.hom]
    [IsKilling ℝ (Tangent G)] [IsKilling ℝ (Tangent H)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (b : LieSubalgebra ℝ (Tangent H)) [b.IsCartanSubalgebra]
    [IsTriangularizable ℝ b (Tangent H)]
    (Δ : (IsKilling.rootSystem b).Base) (j : Δ.support → a.root)
    (g : H ⟶ G) (p : a.root → RealSL 2 →* RP G) (q : b.root → RealSL 2 →* RP H)
    (hp : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (p i))
    (hq : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart H) ∞ (q i))
    (hmap : ∀ i : Δ.support, (realGroupHom g).comp (q i) = p (j i))
    (hpH : ∀ i,
      homLieDifferential (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := Chart G) (p i)
        (sl2TangentLieEquiv.symm sl2H) = (IsKilling.coroot i.1 : Tangent G))
    (hqH : ∀ i,
      homLieDifferential (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := Chart H) (q i)
        (sl2TangentLieEquiv.symm sl2H) = (IsKilling.coroot i.1 : Tangent H))
    (ν : a →ₗ[ℝ] ℂ) (hν : ∀ i, (ν (IsKilling.coroot (j i).1)).im = 0) :
    ∃ d : b →ₗ[ℝ] a,
      (∀ x : b, (d x : Tangent G) =
        homLieDifferential (I := Chart H) (J := Chart G) (realGroupHom g) (x : Tangent H)) ∧
      (∀ i : Δ.support, d (IsKilling.coroot i.val.1) = IsKilling.coroot (j i).1) ∧
      ∀ x : b, (ν (d x)).im = 0 := by
  classical
  let P := IsKilling.rootSystem b
  let basis := Δ.toCoweightBasis
  let d := basis.constr ℝ (fun i ↦ IsKilling.coroot (j i).1)
  have hd (i : Δ.support) : d (P.coroot i) = IsKilling.coroot (j i).1 := by
    rw [← Δ.toCoweightBasis_apply i]
    exact basis.constr_basis ℝ _ i
  have hdg (i : Δ.support) :
      homLieDifferential (I := Chart H) (J := Chart G) (realGroupHom g)
        (P.coroot i : Tangent H) = (IsKilling.coroot (j i).1 : Tangent G) := by
    change homLieDifferential (I := Chart H) (J := Chart G) (realGroupHom g)
      (IsKilling.coroot i.val.1 : Tangent H) = _
    rw [← hqH i.val, ← ContinuousLinearMap.comp_apply,
      ← homLieDifferential_comp (q i) (realGroupHom g) (hq i) (realGroupHom_smooth g), hmap]
    exact hpH (j i)
  refine ⟨d, ?_, hd, ?_⟩
  · have he : a.toSubmodule.subtype.comp d =
        (homLieDifferential (I := Chart H) (J := Chart G) (realGroupHom g)).toLinearMap.comp
          b.toSubmodule.subtype := by
      apply basis.ext
      intro i
      change (d (basis i) : Tangent G) =
        homLieDifferential (I := Chart H) (J := Chart G) (realGroupHom g) (basis i : Tangent H)
      rw [show basis i = P.coroot i from Δ.toCoweightBasis_apply i, hd i, hdg i]
    intro x
    exact DFunLike.congr_fun he x
  · have he : Complex.imLm.comp (ν.comp d) = 0 := by
      apply basis.ext
      intro i
      change (ν (d (basis i))).im = 0
      rw [show basis i = P.coroot i from Δ.toCoweightBasis_apply i, hd i]
      exact hν i
    intro x
    exact DFunLike.congr_fun he x

end Langlands.RealCoveringGroups
