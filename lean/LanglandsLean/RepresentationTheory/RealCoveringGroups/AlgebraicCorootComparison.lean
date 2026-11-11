import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineRootIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRankOneCocharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction

/-!
# Algebraic coroots and their real Lie differentials

Under the Cartan and root identifications, a cocharacter of the original torus
satisfies the normalized algebraic conjugation identity. That identity
characterizes the algebraic coroot, and its differential is the canonical
coroot of the derived Lie algebra.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension Q) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)

variable {A G : Scheme} [A.Over (Spec R)] [G.Over (Spec R)]
  [GrpObj (A.asOver (Spec R))] [IsAlgebraicGroup G (Spec R)]
  [IsAffine A] [Smooth (A ↘ Spec R)] [Smooth (G ↘ Spec R)]

local notation "T" => Grp.mk (A.asOver (Spec R))
local notation "B" => Grp.mk (G.asOver (Spec R))

local instance : IsAffine G := isAffine_of_isAffineHom (G ↘ Spec R)

local instance corootPointTopology (Q : Scheme) [Q.Over (Spec R)]
    [GrpObj (Q.asOver (Spec R))] : TopologicalSpace (points ℝ Q ℝ) := realPointsTopology Q

local instance corootPointCharts (Q : Scheme) [Q.Over (Spec R)]
    [GrpObj (Q.asOver (Spec R))] [IsAffine Q] [Smooth (Q ↘ Spec R)] :
    ChartedSpace (Model Q) (points ℝ Q ℝ) := realPointsChartedSpace Q

local instance corootPointLieGroup (Q : Scheme) [Q.Over (Spec R)]
    [GrpObj (Q.asOver (Spec R))] [IsAffine Q] [Smooth (Q ↘ Spec R)] :
    LieGroup (Chart Q) ∞ (points ℝ Q ℝ) := realPoints_lieGroup Q

local instance corootPointMinSmoothness (Q : Scheme) [Q.Over (Spec R)]
    [GrpObj (Q.asOver (Spec R))] [IsAffine Q] [Smooth (Q ↘ Spec R)] :
    LieGroup (Chart Q) (minSmoothness ℝ 3) (points ℝ Q ℝ) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local notation "𝔞₀" => GroupLieAlgebra (Chart A) (points ℝ A ℝ)
local notation "𝔤" => GroupLieAlgebra (Chart G) (points ℝ G ℝ)
local notation "D" => derivedSeries ℝ 𝔤 1

variable [HasCentralRadical ℝ (GroupLieAlgebra (Chart G) (points ℝ G ℝ))]

local instance : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ (Model G)
  infer_instance

local instance : IsKilling ℝ D := isKilling_derivedSeries

variable (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart G) (points ℝ G ℝ)))
  [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra (Chart G) (points ℝ G ℝ))]

local notation "b" => a.comap (LieIdeal.incl D)

local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
local instance : IsTriangularizable ℝ b D := Langlands.RootData.isTriangularizable_comap_ideal a D

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reflection in the original torus is induced by a real point
centralizing the root kernel. Its normalized algebraic cocharacter is
unique, and its ambient differential is the canonical derived coroot.

Blueprint: unitary_shimura.algebraic_coroot_differential
-/
theorem exists_algebraic_coroot_with_differential
    (hA : IsSplitTorus ℝ T) (i : T ⟶ B) [IsClosedImmersion i.hom.hom.left]
    (e : 𝔞₀ ≃ₗ[ℝ] a)
    (he : let j : points ℝ A ℝ →* points ℝ G ℝ := ((yonedaGrp.map i).app (op S)).hom
          ∀ v : 𝔞₀, (e v : 𝔤) = LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j v)
    (θ : MulAut (points ℝ G ℝ))
    (hθ : ContMDiff (Chart G) (Chart G) ∞ θ) (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (ha : ∀ x : a, mulAutDifferential θ hθ hθi (x : 𝔤) = -(x : 𝔤))
    (α : CharacterGroup R T) (αLie : a.root)
    (hα : ∀ v : 𝔞₀, @Eq ℝ (αLie.1 (e v))
      (mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : points ℝ A ℝ) v)) :
    ∃ β : (b).root, (∀ x : b, β.1 x = αLie.1 ⟨x.1.1, x.2⟩) ∧
      ∃ (n : points ℝ G ℝ) (s : T ≅ T),
        s.hom ≠ 𝟙 T ∧
        s.hom.hom.hom ≫ i.hom.hom = i.hom.hom ≫ conjugationByRealPoint G n ∧
        (∀ {X : Over (Spec R)} (p : X ⟶ (T).X),
          p ≫ α.hom.hom = (1 : X ⟶ (𝔾ₘ R).X) →
          (p ≫ i.hom.hom) ≫ conjugationByRealPoint G n = p ≫ i.hom.hom) ∧
        let P (d : CocharacterGroup R T) : Prop :=
          (d.hom.hom ≫ α.hom.hom = (𝟙 (multiplicativeGroup R)) ^ 2) ∧
            s.hom.hom.hom = (𝟙 (T).X) * (α.hom.hom ≫ d.hom.hom)⁻¹
        (∃! d, P d) ∧ ∀ d, P d →
          @Eq (Model G)
            (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (d ≫ i)) (1 : ℝˣ) (1 : ℝ))
            ((IsKilling.coroot β.1 : D) : 𝔤) := by
  let θLie : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤 := mulAutDifferential (I := Chart G) θ hθ hθi
  have hrank := exists_ambient_cartan_root_sl2Hom (L := 𝔤) a θLie hCartan ha αLie
  obtain ⟨β, hβ, φ, _, hH, _, _⟩ := hrank
  obtain ⟨rootFromReflection, hroot, n, hn⟩ := exists_ambient_cartan_root_reflection_of_algebraicGroup
    G (I := Chart G) a θ hθ hθi hCartan ha αLie
  have hrootEq : rootFromReflection = β :=
    Subtype.ext (Weight.ext fun x ↦ (hroot x).trans (hβ x).symm)
  subst rootFromReflection
  let Hβ : b := IsKilling.coroot β.1
  let Hₐ : a := ⟨Hβ.1.1, Hβ.2⟩
  let H : 𝔞₀ := e.symm Hₐ
  have hHₐ : e H = Hₐ := e.apply_symm_apply Hₐ
  have hdiag : (e H : 𝔤) = φ sl2H :=
    (congrArg (fun x : a ↦ (x : 𝔤)) hHₐ).trans hH.symm
  obtain ⟨c, hc⟩ := exists_cocharacter_of_ambient_rankOne A G i φ H
    ((he H).symm.trans hdiag)
  have htwo : @Eq ℝ
      (mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : points ℝ A ℝ) H) 2 := by
    rw [← hα H, hHₐ, ← hβ Hβ]
    exact IsKilling.root_apply_coroot ((b).isNonZero_coe_root β)
  have hn' (x : a) : LieGroups.lieAdjoint (I := Chart G) n x = (x : 𝔤) -
      (mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : points ℝ A ℝ) (e.symm x) : ℝ) •
        (e H : 𝔤) := by
    rw [← hα (e.symm x), e.apply_symm_apply, hHₐ]
    exact hn x
  have hAffineA : IsAffine (T).X.left := (inferInstance : IsAffine A)
  have hAffineG : IsAffine (B).X.left := (inferInstance : IsAffine G)
  have hSmoothA : Smooth (A ↘ Spec R) := inferInstance
  have hSmoothG : Smooth (G ↘ Spec R) := inferInstance
  have hi : IsClosedImmersion i.hom.hom.left := inferInstance
  obtain ⟨hpair, s, hnon, hsn, hs, _⟩ :=
    @algebraic_coroot_identities_of_tangent_reflection T B hAffineA hAffineG hSmoothA hSmoothG
      hA i hi a e he α c n H htwo hc hn'
  let j : points ℝ A ℝ →* points ℝ G ℝ := ((yonedaGrp.map i).app (op S)).hom
  let f : A ⟶ G := i.hom.hom.left
  let : f.IsOver (Spec R) := ⟨Over.w i.hom.hom⟩
  let : IsMonHom (f.asOver (Spec R)) := by
    change IsMonHom i.hom.hom
    infer_instance
  have hj : ContMDiff (Chart A) (Chart G) ∞ j := contMDiff_realPointsMap A f
  have hcSmooth : ContMDiff 𝓘(ℝ, ℝ) (Chart A) ∞ (cocharacterRealMap c) :=
    contMDiff_cocharacterRealMap A c
  have hcomp : (cocharacterRealMap (c ≫ i) : ℝˣ → points ℝ G ℝ) =
      j ∘ cocharacterRealMap c := by
    funext t
    change gmRealPoint t ≫ (c ≫ i).hom.hom = (gmRealPoint t ≫ c.hom.hom) ≫ i.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]
  have hchain := mfderiv_comp_apply_of_eq (1 : ℝˣ) (hj.mdifferentiableAt (by simp))
    (hcSmooth.mdifferentiableAt (by simp)) (map_one (cocharacterRealMap c)) (1 : ℝ)
  have hd : @Eq (Model G)
      (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ i)) (1 : ℝˣ) (1 : ℝ))
      ((IsKilling.coroot β.1 : D) : 𝔤) :=
    (congrArg (fun q : ℝˣ → points ℝ G ℝ ↦
      (mfderiv 𝓘(ℝ, ℝ) (Chart G) q (1 : ℝˣ) (1 : ℝ) : Model G)) hcomp).trans
      (hchain.trans ((congrArg (fun v : Model A ↦
        (mfderiv (Chart A) (Chart G) j (1 : points ℝ A ℝ) v : Model G)) hc).trans
        ((he H).symm.trans (congrArg (fun x : a ↦ (x : 𝔤)) hHₐ))))
  have hu (d : CocharacterGroup R T)
      (hformula : s.hom.hom.hom = (𝟙 (T).X) * (α.hom.hom ≫ d.hom.hom)⁻¹) : d = c :=
    (@cocharacter_eq_of_fixed_reflection_formula T hAffineA s.hom α c d hpair hs hformula).symm
  refine ⟨β, hβ, n, s, hnon, hsn, ?_, ⟨c, ⟨hpair, hs⟩, ?_⟩, ?_⟩
  · intro X p hp
    exact @conjugationByRealPoint_fixes_character_kernel T B
      hAffineA hAffineG hSmoothA hSmoothG i s.hom n α c hsn hs X p hp
  · intro d hd'
    exact hu d hd'.2
  · intro d hd'
    rw [hu d hd'.2]
    exact hd

end Langlands.RealCoveringGroups
