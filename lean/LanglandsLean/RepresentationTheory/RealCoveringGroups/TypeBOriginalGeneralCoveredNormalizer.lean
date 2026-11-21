import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoveredCartanComparisons
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizerMultiplicityData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductCartanKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover

/-! The compact normalizer and its Cartan under the type B
compact product equivalence. -/

noncomputable section

open Matrix RealCoveringGroup CliffordAlgebra
open Langlands.ClassicalAndExceptionalGroups

namespace Langlands.RealCoveringGroups

open DoubleCoverDifference

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section GeneralNormalizer

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {J : Type} {E L R : Type*} [Fintype J] [LinearOrder J] [Nonempty J]
  [Group E] [Group L] [Group R]

local notation "P" => (Unit ⊕ J)
local notation "T" => (P ⊕ J)
local notation "M" => Matrix T T ℝ
local notation "S" => ((Matrix.specialOrthogonalGroup P ℝ : Type) ×
  (Matrix.specialOrthogonalGroup J ℝ : Type))
local notation "i" => (Function.Embedding.inr : J ↪ (Unit ⊕ J))
local notation "Nₘ" => orthogonalProductSplitNormalizer i
local notation "wₘ" => orthogonalProductSplitWeylAction i

set_option maxHeartbeats 2200000 in
/-- The Weyl quotient is represented by the matrix signed action on the
inverse image of the matrix normalizer in the product of the two
covering compact factors. -/
theorem exists_typeBSpin_coveredNormalizerComparison_general
    (A K : Subgroup E) (f : E →* Mˣ)
    (hA : ∀ z : E, z ∈ A ↔ (f z : M) ∈ orthogonalSplitCartanMatrices i)
    (hdir : ∀ t : J → ℝ, ∃ z : A, (f z.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal i t)
    (c : L × R →* S) (hc : Function.Surjective c) (e : L × R ≃* K)
    (he : ∀ x : L × R, (f (e x).val : M) = orthogonalProductBlockMatrix (c x)) :
    let N := K ⊓ Subgroup.normalizer (A : Set E)
    let Q := (Nₘ).comap c
    let w := (wₘ).comp (c.subgroupComap Nₘ)
    ∃ (d : N ≃* Q) (u : (N ⧸ A.subgroupOf N) ≃* SignedPermutation J),
      (∀ g : N, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
      w.ker.comap d.toMonoidHom = A.subgroupOf N ∧
      ∀ g : N, u (QuotientGroup.mk g) = w (d g) := by
  classical
  intro N Q w
  let k : N →* K := Subgroup.inclusion inf_le_left
  let p : K →* S := c.comp e.symm.toMonoidHom
  have hp : Function.Surjective p := hc.comp e.symm.surjective
  have hb (g : K) : (f g.val : M) = orthogonalProductBlockMatrix (p g) := by
    simpa only [show p g = c (e.symm g) from rfl, e.apply_symm_apply] using he (e.symm g)
  obtain ⟨b, hbs, hbval, hbker, _⟩ :=
    exists_orthogonalProductNormalizerProjection_of_preimage A K i f hA hdir p hp hb wₘ
      typeB_splitWeylAction_mem_ker_iff_cartan
  let a : N →* L × R := e.symm.toMonoidHom.comp k
  have ha (g : N) : a g ∈ Q := by
    change c (a g) ∈ Nₘ
    have hg : (b g).val = c (a g) := hbval g
    rw [← hg]
    exact (b g).property
  let d₀ : N →* Q := a.codRestrict Q ha
  have hd₀i : Function.Injective d₀ := by
    intro g g' hg
    apply Subtype.ext
    exact congrArg (fun y : K ↦ y.val) (e.symm.injective (congrArg Subtype.val hg))
  have hd₀s : Function.Surjective d₀ := by
    intro x
    have hx := x.property
    have hN : (e x.val).val ∈ Subgroup.normalizer (A : Set E) := by
      apply (mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer_of_preimage
        i A f hA hdir (e x.val).val (c x.val) (he x.val)).mpr
      exact hx
    let g : N := ⟨(e x.val).val, (e x.val).property, hN⟩
    exact ⟨g, Subtype.ext (e.symm_apply_apply x.val)⟩
  let d : N ≃* Q := MulEquiv.ofBijective d₀ ⟨hd₀i, hd₀s⟩
  have hwd (g : N) : w (d g) = wₘ (b g) :=
    congrArg wₘ (Subtype.ext (hbval g).symm)
  have heker : w.ker.comap d.toMonoidHom = A.subgroupOf N := by
    rw [← hbker]
    ext g
    change w (d g) = 1 ↔ wₘ (b g) = 1
    rw [hwd]
  let v := (wₘ).comp b
  have hvker : v.ker = A.subgroupOf N := hbker
  let u := (QuotientGroup.quotientMulEquivOfEq hvker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective v (typeB_splitWeylAction_surjective.comp hbs))
  refine ⟨d, u, fun _ ↦ rfl, heker, fun g ↦ ?_⟩
  rw [hwd]
  rfl

set_option maxHeartbeats 2200000 in
/-- The compact product comparison for a covering group identifies the
actual compact normalizer, its Cartan subgroup, and the signed Weyl action. -/
theorem exists_typeB_originalNormalizerComparison_of_compactProduct_general
    {G : Type*} [Group G] (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (A K : Subgroup G) (f : G →* Mˣ)
    (hA : ∀ z : G, z ∈ A ↔ (f z : M) ∈ orthogonalSplitCartanMatrices i)
    (hdir : ∀ t : J → ℝ, ∃ z : A,
      (f z.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal i t)
    (CL : RealCoveringGroup.AlgebraicDoubleCover
      (Matrix.specialOrthogonalGroup P ℝ) L)
    (CR : RealCoveringGroup.AlgebraicDoubleCover
      (Matrix.specialOrthogonalGroup J ℝ) R)
    (c : K →* S) (e : L × R ≃* C.preimage K)
    (hblock : ∀ k : K, (f k.val : M) = orthogonalProductBlockMatrix (c k))
    (he : ∀ x : L × R, c ((preimageCover C K).proj (e x)) =
      (CL.proj x.1, CR.proj x.2)) :
    let N := C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E)
    let Q := (Nₘ).comap (CL.proj.prodMap CR.proj)
    let w := (wₘ).comp ((CL.proj.prodMap CR.proj).subgroupComap Nₘ)
    ∃ (d : N ≃* Q) (u : (N ⧸ (C.preimage A).subgroupOf N) ≃* SignedPermutation J),
      (∀ g : N, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
      w.ker.comap d.toMonoidHom = (C.preimage A).subgroupOf N ∧
      ∀ g : N, u (QuotientGroup.mk g) = w (d g) := by
  have hcoverA (z : E) : z ∈ C.preimage A ↔
      ((f.comp C.proj) z : M) ∈ orthogonalSplitCartanMatrices i := hA (C.proj z)
  have hcoverdir (t : J → ℝ) : ∃ z : C.preimage A,
      ((f.comp C.proj) z.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal i t := by
    obtain ⟨z, hz⟩ := hdir t
    obtain ⟨y, hy⟩ := C.surjective z.val
    refine ⟨⟨y, ?_⟩, ?_⟩
    · change C.proj y ∈ A
      rw [hy]
      exact z.property
    · simpa only [MonoidHom.comp_apply, hy] using hz
  have hcoverblock (x : L × R) :
      ((f.comp C.proj) (e x).val : M) =
        orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) x) := by
    change (f (((preimageCover C K).proj (e x)) : G) : M) = _
    rw [hblock, he]
    rfl
  have hs : Function.Surjective (CL.proj.prodMap CR.proj) := by
    rintro ⟨l, r⟩
    obtain ⟨x, hx⟩ := CL.surjective l
    obtain ⟨y, hy⟩ := CR.surjective r
    exact ⟨(x, y), Prod.ext hx hy⟩
  exact exists_typeBSpin_coveredNormalizerComparison_general (C.preimage A) (C.preimage K)
    (f.comp C.proj) hcoverA hcoverdir (CL.proj.prodMap CR.proj)
    hs e hcoverblock

end GeneralNormalizer

section GeneralCartanComparison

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

section GeneralNormalizerProjection

variable {J : Type} {L R H : Type*} [Fintype J] [LinearOrder J] [Nonempty J]
  [Group L] [Group R] [Group H]
local notation "P" => Unit ⊕ J
local notation "i" => (Function.Embedding.inr : J ↪ P)
local notation "N" => orthogonalProductSplitNormalizer i
local notation "w" => orthogonalProductSplitWeylAction i

theorem typeBCoveredNormalizerMatrixProjection_surjective_general
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L) (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj))) :
    Function.Surjective ((((CL.proj.prodMap CR.proj).subgroupComap N).comp d.toMonoidHom)) := by
  intro y
  obtain ⟨l, hl⟩ := CL.surjective y.val.1
  obtain ⟨r, hr⟩ := CR.surjective y.val.2
  have hpair : (CL.proj.prodMap CR.proj) (l, r) = y.val := Prod.ext hl hr
  let x : (N).comap (CL.proj.prodMap CR.proj) := ⟨(l, r), by
    change (CL.proj.prodMap CR.proj) (l, r) ∈ N
    rw [hpair]
    exact y.property⟩
  refine ⟨d.symm x, ?_⟩
  apply Subtype.ext
  change (CL.proj.prodMap CR.proj) (d (d.symm x)).val = y.val
  rw [d.apply_symm_apply]
  exact hpair

/-- The original Cartan maps onto the matrix Cartan, with the Cartan
subgroup specified by the kernel equality in the original comparison. -/
theorem typeBCoveredNormalizerMatrixProjection_map_cartan_general
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L) (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj)))
    (A : Subgroup H)
    (hA : (((w).comp ((CL.proj.prodMap CR.proj).subgroupComap N)).ker).comap
      d.toMonoidHom = A) :
    A.map ((((CL.proj.prodMap CR.proj).subgroupComap N).comp d.toMonoidHom)) = (w).ker := by
  let t := (((CL.proj.prodMap CR.proj).subgroupComap N).comp d.toMonoidHom)
  have hiff (x : H) : x ∈ A ↔ w (t x) = 1 := by
    rw [← hA]
    rfl
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hiff x).mp hx
  · intro hy
    obtain ⟨x, hx⟩ := typeBCoveredNormalizerMatrixProjection_surjective_general CL CR d y
    refine Subgroup.mem_map.mpr ⟨x, (hiff x).mpr ?_, hx⟩
    exact (congrArg (fun y : N ↦ (w) y) hx).trans hy

local notation "a" => fun _ : J ↦ (-1 : ℝ)
local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ a

theorem typeBCoveredNormalizerRightSpin_vector_general
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L) (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj))) (eR : R ≃* spinGroup Qᵣ)
    (heR : ∀ r : R, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qᵣ (eR r) : Module.End ℝ (J → ℝ))) (g : H) :
    (complexCoordinateSpinIsometry a ((eR.toMonoidHom.comp ((MonoidHom.snd L R).comp
      (((N).comap (CL.proj.prodMap CR.proj)).subtype.comp d.toMonoidHom))) g)).toLinearMap =
      ((algebraMap ℝ ℂ).mapMatrix
        ((((CL.proj.prodMap CR.proj).subgroupComap N).comp d.toMonoidHom) g).val.2.val).toLin' := by
  change complexCoordinateSpinLinear a (eR (d g).val.2) =
    ((algebraMap ℝ ℂ).mapMatrix (CR.proj (d g).val.2).val).toLin'
  exact complexCoordinateSpinLinear_eq_matrix a _ _ (heR _)

end GeneralNormalizerProjection

end Langlands.RealCoveringGroups
