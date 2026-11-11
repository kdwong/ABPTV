import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCorootComparison
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The algebraic root reflection and the original coroot

The root reflection is the nonidentity torus action of a normalizer representative
centralizing the identity component of the scheme-theoretic root kernel.

The home entry is `unitary_shimura.algebraic_coroot_differential`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori TopologicalSpace
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ContDiff Manifold MonoidalCategory

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

/-- In a Noetherian space, the complement of a connected component is a finite
union of irreducible components. -/
private theorem isOpen_connectedComponent_of_noetherian {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] (x : X) : IsOpen (connectedComponent x) := by
  let C := {V ∈ irreducibleComponents X | Disjoint V (connectedComponent x)}
  have hC : C.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h ↦ h.1
  have he : (connectedComponent x)ᶜ = ⋃ V ∈ C, V := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion]
    refine ⟨fun hy ↦ ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
      Set.disjoint_left.mpr fun z hz hz' ↦ ?_⟩, mem_irreducibleComponent⟩,
      fun ⟨V, hV, hy⟩ hy' ↦ Set.disjoint_left.mp hV.2 hy hy'⟩
    apply hy
    have hirr : IsIrreducible (irreducibleComponent y) :=
      (irreducibleComponent_mem_irreducibleComponents y).1
    have hs := hirr.isConnected.isPreconnected.subset_connectedComponent hz
    rw [← connectedComponent_eq hz'] at hs
    exact hs mem_irreducibleComponent
  have hclosed : IsClosed ((connectedComponent x)ᶜ) := by
    rw [he]
    exact hC.isClosed_biUnion fun V hV ↦ isClosed_of_mem_irreducibleComponents V hV.1
  exact isClosed_compl_iff.mp hclosed

section Kernel

variable {T : Grp (Over (Spec R))} (α : CharacterGroup R T)

local instance kernelTorusOver : T.X.left.Over (Spec R) := ⟨T.X.hom⟩
local instance kernelTorusGroup : GrpObj (T.X.left.asOver (Spec R)) := T.grp
local notation "P" => equalizerSubobject α (0 : T ⟶ 𝔾ₘ R)
local notation "K" => Subobject.underlying.obj (P)

private theorem isClosedImmersion_characterKernel :
    IsClosedImmersion (P).arrow.hom.hom.left := by
  let : IsSeparated (𝔾ₘ R).X.hom := by
    let : IsAffine (𝔾ₘ R).X.left := by
      change IsAffine (Spec (.of (LaurentPolynomial ℝ)))
      infer_instance
    let : IsAffineHom (𝔾ₘ R).X.hom := isAffineHom_of_isAffine _
    infer_instance
  exact isClosedSubgroupScheme_equalizer T α (0 : T ⟶ 𝔾ₘ R)

private theorem noetherianSpace_characterKernel [IsAffine T.X.left]
    [LocallyOfFiniteType T.X.hom] : NoetherianSpace (K).X.left := by
  let i := (P).arrow.hom.hom.left
  let : IsClosedImmersion i := isClosedImmersion_characterKernel α
  let : IsAffine (K).X.left := isAffine_of_isAffineHom i
  let : LocallyOfFiniteType (i ≫ T.X.hom) := inferInstance
  let : LocallyOfFiniteType (K).X.hom := (Over.w (P).arrow.hom.hom) ▸ ‹_›
  have hbase : IsLocallyNoetherian (Spec R) :=
    isLocallyNoetherian_Spec.mpr (inferInstanceAs (IsNoetherianRing ℝ))
  let : IsLocallyNoetherian (K).X.left :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ (K).X.hom ‹_› hbase
  let : IsNoetherian (K).X.left := {}
  infer_instance

/-- The identity component of the scheme-theoretic kernel of the character
is the open subscheme on the connected component of its identity point.

Blueprint: unitary_shimura.algebraic_coroot_differential
-/
def characterKernelIdentityComponent [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] :
    (K).X.left.Opens :=
  let : NoetherianSpace (K).X.left := noetherianSpace_characterKernel α
  ⟨connectedComponent ((1 : S ⟶ (K).X).left (default : Spec R)),
    isOpen_connectedComponent_of_noetherian _⟩

/-- The original inclusion of the identity component of the character kernel.

Blueprint: unitary_shimura.algebraic_coroot_differential
-/
def characterKernelIdentityComponentι [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] :
    (characterKernelIdentityComponent α : Scheme) ⟶ T.X.left :=
  (characterKernelIdentityComponent α).ι ≫ (P).arrow.hom.hom.left

private theorem continuous_realPoint_image (Y : Scheme) [Y.Over (Spec R)]
    [GrpObj (Y.asOver (Spec R))] [IsAffine Y] :
    let : TopologicalSpace (points ℝ Y ℝ) := realPointsTopology Y
    Continuous (fun p : points ℝ Y ℝ ↦ p.left (default : Spec R)) := by
  let : TopologicalSpace (points ℝ Y ℝ) := realPointsTopology Y
  apply (isBasis_basicOpen Y).continuous_iff.mpr
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  have hpre : (fun p : points ℝ Y ℝ ↦ p.left (default : Spec R)) ⁻¹'
      (Y.basicOpen f : Set Y) = {p | realPointsEvaluation Y p f ≠ 0} := by
    ext p
    have hp : p.left (default : Spec R) ∈ Y.basicOpen f ↔
        (default : Spec R) ∈ (Spec R).basicOpen (p.left.appTop f) := by
      exact (congrArg (fun U : (Spec R).Opens ↦ (default : Spec R) ∈ U)
        (Scheme.preimage_basicOpen_top p.left f)).to_iff
    refine hp.trans ?_
    have hb : (Spec R).basicOpen (p.left.appTop f) =
        PrimeSpectrum.basicOpen ((Scheme.ΓSpecIso R).hom (p.left.appTop f)) := by
      let g : Γ(Spec R, ⊤) := p.left.appTop f
      have h := (Scheme.toSpecΓ_preimage_basicOpen (Spec R) g).symm
      have hΓ := congrArg (fun φ : Spec R ⟶ Spec Γ(Spec R, ⊤) ↦
        φ ⁻¹ᵁ PrimeSpectrum.basicOpen g) (SpecMap_ΓSpecIso_hom R)
      exact h.trans (hΓ.symm.trans (SpecMap_preimage_basicOpen _ _))
    rw [hb]
    change (Scheme.ΓSpecIso R).hom (p.left.appTop f) ∉ (⊥ : Ideal ℝ) ↔ _
    simp only [Ideal.mem_bot, realPointsEvaluation, Set.mem_ofPred_eq]
  exact hpre.symm ▸ isOpen_ne_fun (continuous_realPointsEvaluation Y f) continuous_const

private theorem comp_eq_of_curve_through_characterKernel
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom]
    (s : T ⟶ T) (hfix : characterKernelIdentityComponentι α ≫ s.hom.hom.left =
      characterKernelIdentityComponentι α)
    (curve : ℝ → (S ⟶ T.X))
    (hcurve : @Continuous _ _ inferInstance (realPointsTopology T.X.left) curve)
    (hcurve0 : curve 0 = 1) (hker : ∀ t, curve t ≫ α.hom.hom = (1 : S ⟶ (𝔾ₘ R).X))
    (t : ℝ) : curve t ≫ s.hom.hom = curve t := by
  let : (K).X.left.Over (Spec R) := ⟨(K).X.hom⟩
  let : GrpObj ((K).X.left.asOver (Spec R)) := (K).grp
  let : TopologicalSpace (S ⟶ T.X) := realPointsTopology T.X.left
  let : TopologicalSpace (S ⟶ (K).X) := realPointsTopology (K).X.left
  let k : (K).X ⟶ T.X := (P).arrow.hom.hom
  let : IsClosedImmersion k.left := isClosedImmersion_characterKernel α
  let : IsAffine (K).X.left := isAffine_of_isAffineHom k.left
  have hfactor (u : ℝ) : ∃ p : S ⟶ (K).X, p ≫ k = curve u := by
    apply (mem_subgroupSchemePoints_iff T P S (curve u)).mp
    apply (mem_subgroupSchemePoints_equalizer_iff T α (0 : T ⟶ 𝔾ₘ R) S (curve u)).mpr
    rw [hker u]
    change _ = curve u ≫ (toUnit _ ≫ η)
    rw [comp_toUnit_assoc]
    rfl
  choose q hq using hfactor
  let k' : (K).X.left.asOver (Spec R) ⟶ T.X.left.asOver (Spec R) :=
    Over.homMk k.left (Over.w k)
  let : IsClosedImmersion k'.left := ‹IsClosedImmersion k.left›
  have hki := isEmbedding_realPoints_closedImmersion (H := (K).X.left) (G := T.X.left) k'
  change Topology.IsEmbedding (fun p : S ⟶ (K).X ↦ p ≫ k) at hki
  have hqc : Continuous q := hki.continuous_iff.mpr (by
    change Continuous (fun u : ℝ ↦ q u ≫ k)
    rw [funext hq]
    exact hcurve)
  have hq0 : q 0 = 1 := hki.injective (by
    rw [hq, hcurve0, MonObj.one_comp])
  let p (u : ℝ) : (K).X.left := (q u).left (default : Spec R)
  have hpc' : Continuous (fun x : S ⟶ (K).X ↦ x.left (default : Spec R)) :=
    continuous_realPoint_image (K).X.left
  have hpc : Continuous p := hpc'.comp hqc
  have hp0 : p 0 = ((1 : S ⟶ (K).X).left (default : Spec R)) := by
    simp only [p, hq0]
  have hC := (isPreconnected_range hpc).subset_connectedComponent
    (show ((1 : S ⟶ (K).X).left (default : Spec R)) ∈ Set.range p from ⟨0, hp0⟩)
  let U := characterKernelIdentityComponent α
  have hrange : Set.range (q t).left ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have hpoint : Subsingleton (S).left := by
      change Subsingleton (PrimeSpectrum ℝ)
      infer_instance
    have hx : x = (default : Spec R) := @Subsingleton.elim _ hpoint _ _
    subst x
    exact ⟨⟨p t, hC ⟨t, rfl⟩⟩, rfl⟩
  let qU := IsOpenImmersion.lift U.ι (q t).left hrange
  have hqU : qU ≫ U.ι = (q t).left := IsOpenImmersion.lift_fac U.ι (q t).left hrange
  have hcurveU : (curve t).left = qU ≫ characterKernelIdentityComponentι α := by
    change (curve t).left = qU ≫ U.ι ≫ k.left
    rw [← Category.assoc, hqU, ← Over.comp_left, hq]
  apply Over.OverMorphism.ext
  change (curve t).left ≫ s.hom.hom.left = (curve t).left
  rw [hcurveU, Category.assoc, hfix]
end Kernel

section AlgebraicReflection

variable {T G : Grp (Over (Spec R))} [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom]

local instance reflectionAmbientOver : G.X.left.Over (Spec R) := ⟨G.X.hom⟩
local instance reflectionAmbientGroup : GrpObj (G.X.left.asOver (Spec R)) := G.grp

/-- The algebraic reflection in a root is the nonidentity action on the torus
by a real normalizer element centralizing the identity component of the root kernel.

Blueprint: unitary_shimura.algebraic_coroot_differential
-/
def IsAlgebraicRootReflection (i : T ⟶ G) (α : CharacterGroup R T) (s : T ≅ T) : Prop :=
  s.hom ≠ 𝟙 T ∧ ∃ n : S ⟶ G.X,
    s.hom.hom.hom ≫ i.hom.hom = i.hom.hom ≫ conjugationByRealPoint G.X.left n ∧
    characterKernelIdentityComponentι α ≫ i.hom.hom.left ≫
      (conjugationByRealPoint G.X.left n).left =
        characterKernelIdentityComponentι α ≫ i.hom.hom.left

/-- The algebraic coroot is the cocharacter of pairing two whose reflection
formula gives the algebraic root reflection on the original torus.

Blueprint: unitary_shimura.algebraic_coroot_differential
-/
def IsAlgebraicCoroot (i : T ⟶ G) (α : CharacterGroup R T)
    (c : CocharacterGroup R T) : Prop :=
  c.hom.hom ≫ α.hom.hom = (𝟙 (multiplicativeGroup R)) ^ 2 ∧
    ∃ s : T ≅ T, IsAlgebraicRootReflection i α s ∧
      s.hom.hom.hom = (𝟙 T.X) * (α.hom.hom ≫ c.hom.hom)⁻¹

private theorem isAlgebraicRootReflection_of_fixes_kernel
    (i : T ⟶ G) (α : CharacterGroup R T) (s : T ≅ T)
    (hs : s.hom ≠ 𝟙 T) (n : S ⟶ G.X)
    (hn : s.hom.hom.hom ≫ i.hom.hom = i.hom.hom ≫ conjugationByRealPoint G.X.left n)
    (hker : ∀ {Y : Over (Spec R)} (p : Y ⟶ T.X),
      p ≫ α.hom.hom = (1 : Y ⟶ (𝔾ₘ R).X) →
      (p ≫ i.hom.hom) ≫ conjugationByRealPoint G.X.left n = p ≫ i.hom.hom) :
    IsAlgebraicRootReflection i α s := by
  refine ⟨hs, n, hn, ?_⟩
  let P := equalizerSubobject α (0 : T ⟶ 𝔾ₘ R)
  let k := P.arrow.hom.hom
  have hk : k ≫ α.hom.hom = (1 : _ ⟶ (𝔾ₘ R).X) := by
    have h := congrArg (fun f : (P : Grp _) ⟶ 𝔾ₘ R ↦ f.hom.hom)
      (equalizerSubobject_arrow_comp α (0 : T ⟶ 𝔾ₘ R))
    change k ≫ α.hom.hom = k ≫ (toUnit _ ≫ η) at h
    rw [comp_toUnit_assoc] at h
    exact h
  let Q : Grp (Over (Spec R)) := Subobject.underlying.obj P
  let u := (characterKernelIdentityComponent α).ι
  let f : T.X.left ⟶ G.X.left := i.hom.hom.left
  let c : G.X.left ⟶ G.X.left := (conjugationByRealPoint G.X.left n).left
  have h : (k.left ≫ f) ≫ c = k.left ≫ f :=
    congrArg Over.Hom.left (hker k hk)
  change (u ≫ k.left) ≫ f ≫ c = (u ≫ k.left) ≫ f
  exact (Category.assoc u k.left (f ≫ c)).trans
    ((congrArg (fun v : Q.X.left ⟶ G.X.left ↦ u ≫ v)
      ((Category.assoc k.left f c).symm.trans h)).trans (Category.assoc u k.left f).symm)

end AlgebraicReflection

section OriginalCoroot

local notation "Model" Q:arg => (Fin (realPointsDimension Q) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)

variable {A G : Scheme} [A.Over (Spec R)] [G.Over (Spec R)]
  [GrpObj (A.asOver (Spec R))] [IsAlgebraicGroup G (Spec R)]
  [IsAffine A] [Smooth (A ↘ Spec R)] [Smooth (G ↘ Spec R)]

local notation "T" => Grp.mk (A.asOver (Spec R))
local notation "B" => Grp.mk (G.asOver (Spec R))

local instance originalCorootAmbientAffine : IsAffine G := isAffine_of_isAffineHom (G ↘ Spec R)

local instance originalCorootPointTopology (Q : Scheme) [Q.Over (Spec R)]
    [GrpObj (Q.asOver (Spec R))] : TopologicalSpace (points ℝ Q ℝ) := realPointsTopology Q

local instance originalCorootPointCharts (Q : Scheme) [Q.Over (Spec R)]
    [GrpObj (Q.asOver (Spec R))] [IsAffine Q] [Smooth (Q ↘ Spec R)] :
    ChartedSpace (Model Q) (points ℝ Q ℝ) := realPointsChartedSpace Q

local instance originalCorootPointLieGroup (Q : Scheme) [Q.Over (Spec R)]
    [GrpObj (Q.asOver (Spec R))] [IsAffine Q] [Smooth (Q ↘ Spec R)] :
    LieGroup (Chart Q) ∞ (points ℝ Q ℝ) := realPoints_lieGroup Q

local instance originalCorootPointMinSmoothness (Q : Scheme) [Q.Over (Spec R)]
    [GrpObj (Q.asOver (Spec R))] [IsAffine Q] [Smooth (Q ↘ Spec R)] :
    LieGroup (Chart Q) (minSmoothness ℝ 3) (points ℝ Q ℝ) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local notation "𝔞₀" => GroupLieAlgebra (Chart A) (points ℝ A ℝ)
local notation "𝔤" => GroupLieAlgebra (Chart G) (points ℝ G ℝ)
local notation "D" => derivedSeries ℝ 𝔤 1

variable [HasCentralRadical ℝ (GroupLieAlgebra (Chart G) (points ℝ G ℝ))]

local instance originalCorootAmbientFiniteDimensional : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ (Model G)
  infer_instance

local instance originalCorootDerivedKilling : IsKilling ℝ D := isKilling_derivedSeries

variable (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart G) (points ℝ G ℝ)))
  [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra (Chart G) (points ℝ G ℝ))]

local notation "b" => a.comap (LieIdeal.incl D)

local instance originalCorootDerivedCartan : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
local instance originalCorootDerivedTriangularizable : IsTriangularizable ℝ b D := Langlands.RootData.isTriangularizable_comap_ideal a D

local instance originalCorootTorusFiniteType : LocallyOfFiniteType (T).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (A ↘ Spec R))

local instance originalCorootTorusAffine : IsAffine (T).X.left := inferInstanceAs (IsAffine A)
local instance originalCorootTorusSmooth : Smooth (T).X.hom := inferInstanceAs (Smooth (A ↘ Spec R))
local instance originalCorootTorusStructureSmooth : Smooth ((T).X.left ↘ Spec R) := inferInstanceAs (Smooth (A ↘ Spec R))
local instance originalCorootAmbientStructureSmooth : Smooth ((B).X.left ↘ Spec R) := inferInstanceAs (Smooth (G ↘ Spec R))
local instance originalCorootAmbientSmooth : Smooth (B).X.hom := inferInstanceAs (Smooth (G ↘ Spec R))

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem algebraicRootReflection_mfderiv
    (hA : IsSplitTorus ℝ T) (i : T ⟶ B) [IsClosedImmersion i.hom.hom.left]
    (e : 𝔞₀ ≃ₗ[ℝ] a)
    (he : let j : points ℝ A ℝ →* points ℝ G ℝ := ((yonedaGrp.map i).app (op S)).hom
          ∀ v : 𝔞₀, (e v : 𝔤) = LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j v)
    (α : CharacterGroup R T) (β : (b).root)
    (hβ : ∀ x : b, @Eq ℝ (β.1 x)
      (mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) 1 (e.symm ⟨x.1.1, x.2⟩)))
    (s : T ≅ T) (hs : IsAlgebraicRootReflection i α s) :
    let r : points ℝ A ℝ →* points ℝ A ℝ := ((yonedaGrp.map s.hom).app (op S)).hom
    ∀ v : 𝔞₀, (e (LieGroups.homLieDifferential (I := Chart A) (J := Chart A) r v) : 𝔤) =
      (e v : 𝔤) -
        (mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) 1 v : ℝ) •
          ((IsKilling.coroot β.1 : D) : 𝔤) := by
  obtain ⟨hsn, n, hn, hcentral⟩ := hs
  let j : points ℝ A ℝ →* points ℝ G ℝ := ((yonedaGrp.map i).app (op S)).hom
  let r : points ℝ A ℝ →* points ℝ A ℝ := ((yonedaGrp.map s.hom).app (op S)).hom
  let c := (MulAut.conj n).toMonoidHom
  let dj := LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j
  let dr := LieGroups.homLieDifferential (I := Chart A) (J := Chart A) r
  let ad := LieGroups.lieAdjointEquiv (I := Chart G) n
  let f : A ⟶ G := i.hom.hom.left
  let fₛ : A ⟶ A := s.hom.hom.hom.left
  let : f.IsOver (Spec R) := ⟨Over.w i.hom.hom⟩
  let : fₛ.IsOver (Spec R) := ⟨Over.w s.hom.hom.hom⟩
  let : IsMonHom (f.asOver (Spec R)) := inferInstanceAs (IsMonHom i.hom.hom)
  let : IsMonHom (fₛ.asOver (Spec R)) := inferInstanceAs (IsMonHom s.hom.hom.hom)
  have hj : ContMDiff (Chart A) (Chart G) ∞ j := contMDiff_realPointsMap A f
  have hr : ContMDiff (Chart A) (Chart A) ∞ r := contMDiff_realPointsMap A fₛ
  have hc : ContMDiff (Chart G) (Chart G) ∞ c := LieGroups.contMDiff_conjugation n
  have hp : j.comp r = c.comp j := by
    apply MonoidHom.ext
    intro p
    change (p ≫ s.hom.hom.hom) ≫ i.hom.hom = MulAut.conj n (p ≫ i.hom.hom)
    rw [Category.assoc, hn, ← Category.assoc]
    exact realPoint_comp_conjugationByRealPoint G n (p ≫ i.hom.hom)
  have hdiff : dj.comp dr = (LieGroups.lieAdjoint (I := Chart G) n).comp dj := by
    rw [← LieGroups.homLieDifferential_comp r j hr hj, hp,
      LieGroups.homLieDifferential_comp j c hj hc]
    rfl
  have hact (v : 𝔞₀) : (e (dr v) : 𝔤) = ad (e v : 𝔤) := by
    have hv := DFunLike.congr_fun hdiff v
    change dj (dr v) = ad (dj v) at hv
    rw [he, he]
    exact hv
  let k := characterKernelIdentityComponentι α
  have hfix : k ≫ fₛ = k := by
    apply (cancel_mono f).mp
    have h := congrArg (fun u : (T).X ⟶ (B).X ↦ u.left) hn
    change fₛ ≫ f = f ≫ (conjugationByRealPoint G n).left at h
    change k ≫ f ≫ (conjugationByRealPoint G n).left = k ≫ f at hcentral
    rw [Category.assoc, h]
    exact hcentral
  let : T2Space (points ℝ A ℝ) := realPoints_t2Space A
  let α₀ := characterRealUnitHom T α
  let dα := mfderiv (Chart A) 𝓘(ℝ, ℝ) α₀ (1 : points ℝ A ℝ)
  have hα₀ : ContMDiff (Chart A) 𝓘(ℝ, ℝ) ∞ α₀ :=
    @contMDiff_characterRealUnit T (inferInstanceAs (IsAffine A))
      (inferInstanceAs (Smooth (A ↘ Spec R))) α
  have hdr (v : 𝔞₀) (hv : @Eq ℝ (dα v) 0) : dr v = v := by
    let curve : ℝ → points ℝ A ℝ := fun t ↦ lieGroupExp (I := Chart A) (t • v)
    have hcurve : ContMDiff 𝓘(ℝ, ℝ) (Chart A) ∞ curve := contMDiff_lieGroupExp_smul v
    have hcurve0 : curve 0 = 1 := by simp only [curve, zero_smul, lieGroupExp_zero]
    have hker (t : ℝ) : curve t ≫ α.hom.hom = (1 : S ⟶ (𝔾ₘ R).X) := by
      have hval : α₀ (curve t) = 1 := by
        change α₀ (lieGroupExp (I := Chart A) (t • v)) = 1
        rw [lieGroupExp_naturality α₀ hα₀, map_smul]
        change lieGroupExp (I := 𝓘(ℝ, ℝ)) (t • (dα v : ℝ)) = 1
        rw [hv, smul_zero, lieGroupExp_zero]
      change characterRealUnit α (curve t) = 1 at hval
      exact (gmRealPoint_characterRealUnit α (curve t)).symm.trans
        ((congrArg gmRealPoint hval).trans gmRealPoint_one)
    have hcurver : (r : points ℝ A ℝ → points ℝ A ℝ) ∘ curve = curve :=
      funext (comp_eq_of_curve_through_characterKernel α s.hom hfix curve hcurve.continuous hcurve0 hker)
    have hc := mfderiv_comp_apply_of_eq (0 : ℝ)
      (hr.mdifferentiableAt (x := (1 : points ℝ A ℝ)) (by simp))
      (hcurve.mdifferentiableAt (by simp)) hcurve0 (1 : ℝ)
    have hdcurve : mfderiv 𝓘(ℝ, ℝ) (Chart A) curve 0 (1 : ℝ) = v := mfderiv_lieGroupExp_smul_zero v
    rw [hcurver, hdcurve] at hc
    exact hc.symm
  let χ : a →ₗ[ℝ] ℝ := dα.toLinearMap.comp e.symm.toLinearMap
  have hpres (x : a) : ad (x : 𝔤) ∈ a := by
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [← hact]
    exact (e (dr v)).property
  have hker (x : a) (hx : χ x = 0) : ad (x : 𝔤) = (x : 𝔤) := by
    obtain ⟨v, rfl⟩ := e.surjective x
    change @Eq ℝ (dα (e.symm (e v))) 0 at hx
    rw [e.symm_apply_apply] at hx
    rw [← hact, hdr v hx]
  rcases lieEquiv_restrict_eq_id_or_reflection_of_fixes_root_ker a β χ hβ ad hpres hker with
    hid | hrefl
  · exfalso
    apply hsn
    apply @splitTorusHom_eq_of_mfderiv_eq T T
      (inferInstanceAs (IsAffine A)) (inferInstanceAs (IsAffine A))
      (inferInstanceAs (Smooth (A ↘ Spec R))) (inferInstanceAs (Smooth (A ↘ Spec R))) hA
    change dr = LieGroups.homLieDifferential (I := Chart A) (J := Chart A) (MonoidHom.id _)
    rw [LieGroups.homLieDifferential_id]
    apply ContinuousLinearMap.ext
    intro v
    exact e.injective (Subtype.ext ((hact v).trans (hid (e v))))
  · dsimp only
    intro v
    change (e (dr v) : 𝔤) = _
    rw [hact, hrefl (e v)]
    change _ - dα (e.symm (e v)) • _ = _
    rw [e.symm_apply_apply]
    rfl

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The algebraic reflection on the original torus and its coroot are unique.
The differential of that algebraic coroot, composed with the original inclusion,
is the canonical coroot of the actual derived Lie algebra.

Blueprint: unitary_shimura.algebraic_coroot_differential
-/
theorem existsUnique_algebraicCoroot_and_mfderiv_eq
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
      (∃! s, IsAlgebraicRootReflection i α s) ∧
      (∃! c, IsAlgebraicCoroot i α c) ∧
      ∀ c, IsAlgebraicCoroot i α c →
        @Eq (Model G)
          (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ i)) (1 : ℝˣ) (1 : ℝ))
          ((IsKilling.coroot β.1 : D) : 𝔤) := by
  obtain ⟨β, hβ, n, s, hnon, hn, hker, ⟨c, hc, hcu⟩, hd⟩ :=
    exists_algebraic_coroot_with_differential a hA i e he θ hθ hθi hCartan ha α αLie hα
  have hs := isAlgebraicRootReflection_of_fixes_kernel i α s hnon n hn hker
  have hβ' (x : b) : @Eq ℝ (β.1 x)
      (mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) 1 (e.symm ⟨x.1.1, x.2⟩)) := by
    rw [hβ, ← hα, e.apply_symm_apply]
  have hu (t : T ≅ T) (ht : IsAlgebraicRootReflection i α t) : t = s := by
    apply Iso.ext
    apply @splitTorusHom_eq_of_mfderiv_eq T T
      (inferInstanceAs (IsAffine A)) (inferInstanceAs (IsAffine A))
      (inferInstanceAs (Smooth (A ↘ Spec R))) (inferInstanceAs (Smooth (A ↘ Spec R))) hA
    apply ContinuousLinearMap.ext
    intro v
    apply e.injective
    apply Subtype.ext
    exact (algebraicRootReflection_mfderiv a hA i e he α β hβ' t ht v).trans
      (algebraicRootReflection_mfderiv a hA i e he α β hβ' s hs v).symm
  have hnorm (d : CocharacterGroup R T) (h : IsAlgebraicCoroot i α d) :
      (d.hom.hom ≫ α.hom.hom = (𝟙 (multiplicativeGroup R)) ^ 2) ∧
        s.hom.hom.hom = (𝟙 (T).X) * (α.hom.hom ≫ d.hom.hom)⁻¹ := by
    obtain ⟨hpair, t, ht, hf⟩ := h
    exact ⟨hpair, hu t ht ▸ hf⟩
  refine ⟨β, hβ, ⟨s, hs, hu⟩, ⟨c, ⟨hc.1, s, hs, hc.2⟩, ?_⟩, ?_⟩
  · intro d h
    exact hcu d (hnorm d h)
  · intro d h
    exact hd d (hnorm d h)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same coroot comparison with the derived root expressed as a nonzero weight.

Blueprint: unitary_shimura.algebraic_coroot_differential
-/
theorem existsUnique_algebraicCoroot_and_mfderiv_eq_with_nonzero_weight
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
    ∃ β : Weight ℝ b D, β.IsNonZero ∧ (∀ x : b, β x = αLie.1 ⟨x.1.1, x.2⟩) ∧
      (∃! s, IsAlgebraicRootReflection i α s) ∧
      (∃! c, IsAlgebraicCoroot i α c) ∧
      ∀ c, IsAlgebraicCoroot i α c →
        @Eq (Model G)
          (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ i)) (1 : ℝˣ) (1 : ℝ))
          ((IsKilling.coroot β : D) : 𝔤) := by
  obtain ⟨β, hβ, hs, hc, hd⟩ :=
    existsUnique_algebraicCoroot_and_mfderiv_eq a hA i e he θ hθ hθi hCartan ha α αLie hα
  exact ⟨β.1, (b).isNonZero_coe_root β, hβ, hs, hc, hd⟩

end OriginalCoroot

end Langlands.RealCoveringGroups
