import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoveredProductGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizerMultiplicityData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRootFamilyCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinProductCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualNormalizerMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactNormalizerImage

/-!
# The original covering Cartan and its full compact normalizer

The denominator is the actual intersection of the actual covering Cartan
with its actual compact normalizer. All equivalences preserve inclusions,
the original short half-turn, and the original covering element. The
signed Weyl identification is compared on every prescribed root quarter.

Full unverified draft; see original-cartan-normalizer-application-proof.md.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal
  LieModule Matrix Module RealCoveringGroup Representation
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.RootData
  Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold MonoidAlgebra Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open DoubleCoverDifference

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

section CartanIntersection

variable {G E : Type*} [Group G] [Group E]

/-- The actual normalizer denominator is the actual covered compact
Cartan intersection, through the original subgroup inclusions. -/
def typeBOriginalCoveredCartanDenominatorEquiv
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G) :
    (C.preimage A).subgroupOf
      (C.preimage K ⊓ Subgroup.normalizer (C.preimage A)) ≃*
      C.preimage (A ⊓ K) :=
  (normalizerCartanIntersectionEquiv (C.preimage A) (C.preimage K)).trans
    (MulEquiv.subgroupCongr (by
      ext x
      change C.proj x ∈ K ∧ C.proj x ∈ A ↔ C.proj x ∈ A ∧ C.proj x ∈ K
      exact and_comm))

@[simp] theorem typeBOriginalCoveredCartanDenominatorEquiv_val
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (d : (C.preimage A).subgroupOf
      (C.preimage K ⊓ Subgroup.normalizer (C.preimage A))) :
    (typeBOriginalCoveredCartanDenominatorEquiv C A K d : E) = d.val.val := rfl

end CartanIntersection

section GeneralCartanComparison

set_option backward.isDefEq.respectTransparency false

variable {J : Type} {G E L R : Type*} [Fintype J] [LinearOrder J] [Nonempty J]
  [Group G] [Group E] [Group L] [Group R]
local notation "T" => Unit ⊕ J
local notation "Mat" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "emb" => (Function.Embedding.inr : J ↪ T)
local notation "Nₘ" => orthogonalProductSplitNormalizer emb
local notation "Dₘ" => (diagonalSignsToSpecialOrthogonal («ι» := J)).range
variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L)
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
local notation "Nₚ" => (Nₘ).comap (CL.proj.prodMap CR.proj)
local notation "wₚ" => typeBSpinProductWeylAction CL CR
local notation "Dₚ" => (wₚ).ker
local notation "Pᶜ" => ↥(fiberProduct (G := ↥Dₘ)
  (doubleCoverPullback CL (specialOrthogonalFixExtraLine.comp (Dₘ).subtype))
  (preimageCover CR Dₘ))

theorem exists_typeBOriginalCoveredCartanNormalizerComparison_general
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (f : G →* Matˣ)
    (hA : ∀ g : G, g ∈ A ↔ (f g : Mat) ∈ orthogonalSplitCartanMatrices emb)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal emb t)
    (c : K →* (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ ×
      Matrix.specialOrthogonalGroup J ℝ))
    (e : L × R ≃* C.preimage K)
    (hblock : ∀ k : K, (f k.val : Mat) = orthogonalProductBlockMatrix (c k))
    (he : ∀ x : L × R, c ((preimageCover C K).proj (e x)) =
      (CL.proj x.1, CR.proj x.2)) :
    let N := C.preimage K ⊓ Subgroup.normalizer (C.preimage A)
    let D := (C.preimage A).subgroupOf N
    ∃ (d : N ≃* Nₚ) (u : N ⧸ D ≃* SignedPermutation J)
      (m : C.preimage (A ⊓ K) ≃* Pᶜ),
      (∀ g : N, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
      (Dₚ).comap d.toMonoidHom = D ∧
      (∀ g : N, u (QuotientGroup.mk g) = wₚ (d g)) ∧
      ∀ h : C.preimage (A ⊓ K),
        ((m h).val.1.val.2, (m h).val.2.val) = e.symm ⟨h.val, h.property.2⟩ := by
  classical
  intro N D
  obtain ⟨d, u, hd, hker, hu⟩ := exists_typeB_originalNormalizerComparison_of_compactProduct_general
    C A K f hA hdir CL CR c e hblock he
  change (Dₚ).comap d.toMonoidHom = D at hker
  have hmap : D.map d.toMonoidHom = Dₚ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change d x ∈ Dₚ
      exact (show x ∈ (Dₚ).comap d.toMonoidHom by rw [hker]; exact hx)
    · intro hy
      obtain ⟨x, rfl⟩ := d.surjective y
      have hx : x ∈ D := by rw [← hker]; exact hy
      exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
  let dD : D ≃* Dₚ := (d.subgroupMap D).trans (MulEquiv.subgroupCongr hmap)
  let iD := typeBOriginalCoveredCartanDenominatorEquiv C A K
  let m := iD.symm.trans (dD.trans (typeBSpinProductCartanEquiv CL CR))
  exact ⟨d, u, m, hd, hker, hu, fun h ↦ hd (iD.symm h)⟩

end GeneralCartanComparison

section CompactProduct

variable {J G E L R : Type} [Fintype J] [LinearOrder J] [Nonempty J]
  [Group G] [Group E] [Group L] [Group R]

local notation "T" => Unit ⊕ J
local notation "Mat" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "emb" => (Function.Embedding.inr : J ↪ T)
local notation "Nₘ" => orthogonalProductSplitNormalizer emb
local notation "Dₘ" => (diagonalSignsToSpecialOrthogonal («ι» := J)).range

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L)
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)

local notation "Nₚ" => (Nₘ).comap (CL.proj.prodMap CR.proj)
local notation "wₚ" => typeBSpinProductWeylAction CL CR
local notation "Dₚ" => (wₚ).ker
local notation "b" => ((specialOrthogonalFixExtraLine («J» := J)).comp (Dₘ).subtype)
local notation "Pᶜ" => ↥(fiberProduct (G := ↥Dₘ)
  (doubleCoverPullback (H := ↥Dₘ) CL b) (preimageCover CR Dₘ))

/-- The underlying left and right compact values determine an element
of the already defined Cartan fibre product. -/
theorem typeBSpinProductCartan_pair_injective :
    Function.Injective (fun x : Pᶜ ↦ (x.val.1.val.2, x.val.2.val)) := by
  intro x y h
  apply (typeBSpinProductCartanEquiv CL CR).symm.injective
  exact Subtype.ext (Subtype.ext h)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- On the actual covering groups, the compact product comparison
constructs the normalizer comparison, its exact denominator, and the
Cartan fibre-product comparison simultaneously. -/
theorem exists_typeBOriginalCoveredCartanNormalizerComparison
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (f : G →* Matˣ)
    (hA : ∀ g : G, g ∈ A ↔ (f g : Mat) ∈ orthogonalSplitCartanMatrices emb)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal emb t)
    (c : K →* (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ ×
      Matrix.specialOrthogonalGroup J ℝ))
    (e : L × R ≃* C.preimage K)
    (hblock : ∀ k : K, (f k.val : Mat) = orthogonalProductBlockMatrix (c k))
    (he : ∀ x : L × R, c ((preimageCover C K).proj (e x)) =
      (CL.proj x.1, CR.proj x.2)) :
    let N := C.preimage K ⊓ Subgroup.normalizer (C.preimage A)
    let D := (C.preimage A).subgroupOf N
    ∃ (d : N ≃* Nₚ) (u : N ⧸ D ≃* SignedPermutation J)
      (m : C.preimage (A ⊓ K) ≃* Pᶜ),
      (∀ g : N, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
      (Dₚ).comap d.toMonoidHom = D ∧
      (∀ g : N, u (QuotientGroup.mk g) = wₚ (d g)) ∧
      ∀ h : C.preimage (A ⊓ K),
        ((m h).val.1.val.2, (m h).val.2.val) = e.symm ⟨h.val, h.property.2⟩ :=
  exists_typeBOriginalCoveredCartanNormalizerComparison_general CL CR C A K f hA hdir c e hblock he

set_option backward.isDefEq.respectTransparency false in
/-- The right projection on the literal original Cartan is surjective.
Its kernel consists of the identity and its prescribed short endpoint,
and the original covering element projects to the right covering element. -/
theorem typeBOriginalCoveredCartan_rightProjection_data
    (C : AlgebraicDoubleCover G E) (M : Subgroup G)
    (m : C.preimage M ≃* Pᶜ) (s : C.preimage M)
    (hs : m s = typeBSpinCartanShort CL CR)
    (hz : m (preimageCover C M).z = typeBSpinCartanDiagonal CL CR) :
    ∃ q : C.preimage M →* CR.preimage Dₘ,
      Function.Surjective q ∧ (∀ x, (q x : R) = (m x).val.2.val) ∧
      (∀ x, q x = 1 ↔ x = 1 ∨ x = s) ∧
      q (preimageCover C M).z = (preimageCover CR Dₘ).z := by
  let q := (typeBSpinCartanRight CL CR).comp m.toMonoidHom
  refine ⟨q, (typeBSpinCartanRight_surjective CL CR).comp m.surjective, fun _ ↦ rfl, ?_, ?_⟩
  · intro x
    change typeBSpinCartanRight CL CR (m x) = 1 ↔ x = 1 ∨ x = s
    rw [typeBSpinCartanRight_kernel_iff]
    constructor
    · rintro (H | H)
      · exact Or.inl (m.injective (H.trans m.map_one.symm))
      · exact Or.inr (m.injective (H.trans hs.symm))
    · rintro (rfl | rfl)
      · exact Or.inl m.map_one
      · exact Or.inr hs
  · change typeBSpinCartanRight CL CR (m (preimageCover C M).z) = _
    rw [hz]
    rfl

end CompactProduct

section PrescribedQuarters

attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan

variable {n : ℕ} {EG HG EK HK G E L R : Type}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [Group L] [Group R]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Mat" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "𝔤" => GroupLieAlgebra IG G
local notation "emb" => (Function.Embedding.inr : J ↪ T)
local notation "Nₘ" => orthogonalProductSplitNormalizer emb
local notation "wₘ" => orthogonalProductSplitWeylAction emb

local instance originalCoveredQuarterFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance originalCoveredQuarterRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
  [ChartedSpace HK (C.preimage K)] [LieGroup IK ∞ (C.preimage K)]
  [CompactSpace (C.preimage K)]

local notation "K̃" => C.preimage K
local notation "N" => (K̃ ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E)
local notation "D" => (C.preimage A).subgroupOf N

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The actual signed quotient obtained from the compact product sends
every prescribed lifted quarter-turn to its original root reflection.
The matrix argument is made on the original ambient group, whose identity
map is injective; no injectivity of the double cover is assumed. -/
theorem exists_typeBOriginalCoveredQuarter_reflection_comparison
    [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB J ℝ)]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (f : G →* Matˣ) (hf : ContMDiff IG 𝓘(ℝ, Mat) ∞ f)
    (d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (x₀ : a ≃ₗ[ℝ] (J → ℝ))
    (hd₀ : ∀ X, matrixGroupLieDifferential f hf X = (d₀ X : Mat))
    (hx : ∀ X : a, (d₀ (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb (x₀ X))
        (orthogonalProductSplitDiagonal emb (x₀ X))ᵀ 0)
    (u₀ : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hu₀ : ∀ (α : a.root) (X : a), α.1 X = (u₀ α).1 (typeBDiagonalLinearEquiv (-(x₀ X))))
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a
      (C.proj.comp (K̃).subtype) θ hs hi α (φ α))
    (rot : a.root → ℝ → K̃)
    (hr : ∀ α, IsNormalizedRootRotation (IG := IG) («IK» := IK)
      (C.proj.comp (K̃).subtype) (φ α) (rot α))
    (hA : ∀ g : G, g ∈ A ↔ (f g : Mat) ∈ orthogonalSplitCartanMatrices emb)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal emb t)
    (c : K →* (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
    (hcs : Function.Surjective c)
    (hblock : ∀ k : K, (f k.val : Mat) = orthogonalProductBlockMatrix (c k))
    (e : L × R ≃* K̃)
    (he : ∀ k : L × R, c ((preimageCover C K).proj (e k)) =
      (CL.proj k.1, CR.proj k.2))
    (d : N ≃* (Nₘ).comap (CL.proj.prodMap CR.proj))
    (u : N ⧸ D ≃* SignedPermutation J)
    (hd : ∀ g : N, (d g).val = e.symm ⟨g.val, g.property.1⟩)
    (hu : ∀ g : N, u (QuotientGroup.mk g) = typeBSpinProductWeylAction CL CR (d g)) :
    ∃ (w : SignedPermutation J ≃* (IsKilling.rootSystem a).weylGroup) (v : a.root → N),
      (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
      ∀ α, (u.trans w) (QuotientGroup.mk (v α)) =
        RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α := by
  classical
  let L₀ := (K).subtype.range ⊓ Subgroup.normalizer (A : Set G)
  obtain ⟨_, q, _, _, _, hq⟩ := exists_orthogonalProductCompactWeylEquiv_of_range_preimage
    A emb f hA hdir (K).subtype Subtype.val_injective c hcs hblock wₘ
    typeB_splitWeylAction_mem_ker_iff_cartan
  let q₀ := q.trans typeB_splitWeylEquiv
  have hq₀ (g : L₀) (v : Nₘ) (k : K)
      (hg : (K).subtype k = g.val) (hk : c k = v.val) :
      q₀ (QuotientGroup.mk g) = wₘ v := by
    rw [show q₀ = q.trans typeB_splitWeylEquiv from rfl, MulEquiv.trans_apply,
      hq g v k hg hk]
    rfl
  let idG := MonoidHom.id G
  have hid (X : 𝔤) : LieGroups.homLieDifferential (I := IG) («J» := IG) idG X = X :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := IG) (G := G)) X
  have hids : Function.Surjective (LieGroups.homLieDifferential (I := IG) («J» := IG) idG) :=
    fun X ↦ ⟨X, hid X⟩
  have hdf (X : 𝔤) : matrixGroupLieDifferential f hf X =
      (d₀ (LieGroups.homLieDifferential (I := IG) («J» := IG) idG X) : Mat) := by
    rw [hid, hd₀]
  let k (α : a.root) : K := (preimageCover C K).proj (rot α (Real.pi / 2))
  obtain ⟨w, v₀, hv₀, hw₀⟩ := exists_typeB_prescribedQuarter_weylEquiv_of_projection
    (C.proj.comp (K̃).subtype) a θ hs hi ha φ hφ rot hr d₀ x₀ hx u₀ hu₀
    idG contMDiff_id Function.injective_id hids f hf hdf A hA hdir
    (K).subtype c hblock k (fun _ ↦ rfl) q₀ hq₀
  have hn (α : a.root) : C.proj ((rot α (Real.pi / 2)) : E) ∈ Subgroup.normalizer A := by
    change (K).subtype (k α) ∈ Subgroup.normalizer A
    rw [← hv₀ α]
    exact (v₀ α).property.2
  let v (α : a.root) : N :=
    ⟨(rot α (Real.pi / 2)).val, (rot α (Real.pi / 2)).property,
      (A.le_normalizer_comap C.proj) (hn α)⟩
  have hnₘ (α : a.root) : c (k α) ∈ Nₘ :=
    (mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer_of_preimage emb A f hA hdir
      (k α).val (c (k α)) (hblock (k α))).mp (hn α)
  let n₀ (α : a.root) : Nₘ := ⟨c (k α), hnₘ α⟩
  have hdw (α : a.root) : typeBSpinProductWeylAction CL CR (d (v α)) = wₘ (n₀ α) := by
    change wₘ ((CL.proj.prodMap CR.proj).subgroupComap Nₘ (d (v α))) = wₘ (n₀ α)
    apply congrArg wₘ
    apply Subtype.ext
    change (CL.proj.prodMap CR.proj) (d (v α)).val = c (k α)
    rw [hd]
    have H := he (e.symm (rot α (Real.pi / 2)))
    rw [e.apply_symm_apply] at H
    exact H.symm
  refine ⟨w, v, fun _ ↦ rfl, ?_⟩
  intro α
  change w (u (QuotientGroup.mk (v α))) = _
  rw [hu, hdw]
  have H := hq₀ (v₀ α) (n₀ α) (k α) (hv₀ α).symm rfl
  exact (congrArg w H).symm.trans (hw₀ α)

end PrescribedQuarters

end Langlands.RealCoveringGroups
