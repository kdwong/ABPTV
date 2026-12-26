import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalMultiplicityTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCompactProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalOrthogonalSplitCartan

/-! # The compact normalizer in the original type B identity component -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix

variable {G K J T W : Type*} [Group G] [Group K] [Group W]
  [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The compact normalizer quotient for the image of the compact inclusion
is identified by projecting the original compact representatives.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalProductCompactWeylEquiv_of_range_preimage
    (A : Subgroup G) (e : J ↪ T) (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hmem : ∀ x : G, x ∈ A ↔
      (f x : Matrix (T ⊕ J) (T ⊕ J) ℝ) ∈ orthogonalSplitCartanMatrices e)
    (hdir : ∀ t : J → ℝ, ∃ a : A,
      (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ).toBlocks₁₂ = orthogonalProductSplitDiagonal e t)
    (j : K →* G) (hj : Function.Injective j)
    (c : K →* (SO[T] × SO[J])) (hc : Function.Surjective c)
    (hblock : ∀ k : K, (f (j k) : Matrix (T ⊕ J) (T ⊕ J) ℝ) =
      orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W)
    (hwker : ∀ n, w n = 1 ↔
      orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e) :
    let L := j.range ⊓ Subgroup.normalizer (A : Set G)
    let N := orthogonalProductSplitNormalizer e
    ∃ (c' : j.range →* (SO[T] × SO[J]))
      (q : L ⧸ A.subgroupOf L ≃* N ⧸ w.ker),
      Function.Surjective c' ∧ (∀ k : K, c' (j.rangeRestrict k) = c k) ∧
      (∀ a : j.range, (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) =
        orthogonalProductBlockMatrix (c' a)) ∧
      ∀ (g : L) (n : N) (k : K), j k = g.val → c k = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n := by
  intro L N
  let E : K ≃* j.range := MulEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h ↦ hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let c' := c.comp E.symm.toMonoidHom
  have hc' : Function.Surjective c' := hc.comp E.symm.surjective
  have hbc' (a : j.range) : (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) =
      orthogonalProductBlockMatrix (c' a) := by
    have h : j (E.symm a) = a.val := congrArg Subtype.val (E.apply_symm_apply a)
    exact h ▸ hblock (E.symm a)
  obtain ⟨q, hq, _⟩ :=
    exists_orthogonalProductSphericalMultiplicityEquiv_of_preimage (X := ℂ)
      A j.range e f hmem hdir c' hc' hbc' w hwker
  have he (k : K) : c' (j.rangeRestrict k) = c k :=
    congrArg c (E.symm_apply_apply k)
  refine ⟨c', q, hc', he, hbc', ?_⟩
  intro g n k hg hn
  apply hq g n
  have hk : j.rangeRestrict k = Subgroup.inclusion inf_le_left g := Subtype.ext hg
  rw [← hk, he, hn]

end

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

open scoped SpecialOrthogonalCayley

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure LieRing.ofAssociativeRing openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)
local notation "SO[" J "]" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
set_option quotPrecheck false in
local notation "𝔬[" J "]" => (LieAlgebra.Orthogonal.so J ℝ).toSubmodule

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (IG G) (Sℝ ⟶ G.X)
attribute [local instance] RealGroupPoints.topologicalGroup finiteDimensionalGroupLieAlgebra
local instance (priority := 2000) originalTypeBNormalizerMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6400000 in
/-- The actual split torus and compact identity component in the original
type B realization give the signed permutation Weyl quotient. The
quotient isomorphism is specified on compact normalizer representatives.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_typeBCompactWeylEquiv_on_originalIdentityComponent
    (θ : MulAut (Sℝ ⟶ G.X)) (hs : ContMDiff (IG G) (IG G) ∞ θ)
    (hi : ContMDiff (IG G) (IG G) ∞ θ.symm)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (IG G) ∞ (cartanFixedSubgroup θ).subtype)
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    {r : ℕ} (hr : 0 < r) :
    let J := Fin r
    let T := Unit ⊕ J
    let M := Matrix (T ⊕ J) (T ⊕ J) ℝ
    let B := indefiniteDiagonal T J ℝ
    let e : J ↪ T := Function.Embedding.inr
    let T₀ := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T₀.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T₀.X.hom := hT.smooth
    let t : (Sℝ ⟶ T₀.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let K₀ := Subgroup.connectedComponentOfOne K
    let : Fact (IsOpen (K₀ : Set K)) := ⟨isOpen_connectedComponent⟩
    let A := (subgroupSchemePoints G P Sℝ).comap C.subtype
    let di := LieGroups.homLieDifferential (I := IG G) (J := IG G) C.subtype
    ∀ (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤],
      (LieGroups.homLieDifferential (I := IG T₀) (J := IG G) t).toLinearMap.range = a.toSubmodule →
      ∀ (f : C →* Mˣ) (hf : ContMDiff (IG G) 𝓘(ℝ, M) ∞ f)
        (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ)),
        (∀ g : C, (f g : M)ᵀ * B * (f g : M) = B ∧ (f g : M).det = 1) →
        (∀ X, matrixGroupLieDifferential f hf X = (d (di X) : M)) →
        (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) →
        (∀ X : a, (d (X : 𝔤) : M) =
          Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e (x X))
            (orthogonalProductSplitDiagonal e (x X))ᵀ 0) →
        ∃ (j : K₀ →* C) (c : K₀ →* (SO[T] × SO[J])),
          Function.Injective j ∧ ContMDiff 𝓘(ℝ, V) (IG G) ∞ j ∧
          (∀ k : K₀, (j k).val = k.val.val) ∧
          IsLocalDiffeomorph 𝓘(ℝ, V)
            (ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[T]) 𝓘(ℝ, ↥𝔬[J])) ∞ c ∧
          Function.Surjective c ∧ c.ker ≤ Subgroup.center K₀ ∧
          (∀ k : K₀, (f (j k) : M) = orthogonalProductBlockMatrix (c k)) ∧
          (∀ g : C, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices e) ∧
          (∀ b : J → ℝ, ∃ g : A, (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal e b) ∧
          let L := j.range ⊓ Subgroup.normalizer (A : Set C)
          ∃ q : L ⧸ A.subgroupOf L ≃* SignedPermutation J,
            ∀ (g : L) (n : orthogonalProductSplitNormalizer e) (k : K₀),
              j k = g.val → c k = n.val →
              q (QuotientGroup.mk g) = orthogonalProductSplitWeylAction e n := by
  classical
  intro J T M B e T₀ _ _ _ t K _ _ C _ _ K₀ _ A di a _ _ ht f hf d x hform hd hneg hx
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (IG G) (IG G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let : Finite C.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  have hCb : Function.Bijective di := (hC.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  let : Subsingleton { i : T // i ∉ Set.range e } := ⟨by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact (hb ⟨b, rfl⟩).elim
    · exact (ha ⟨a, rfl⟩).elim
    · exact (ha ⟨a, rfl⟩).elim⟩
  let : Nonempty J := ⟨⟨0, hr⟩⟩
  obtain ⟨hmem, hdir⟩ := originalSplitTorus_orthogonal_preimage_and_directions
    G P hP hT C.subtype hC.contMDiff hCb e d f hf (fun g ↦ (hform g).1)
    (fun g ↦ (hform g).2) hd a ht x hx
  obtain ⟨j, c, hji, hj, hjv, hlocal, hcs, hck, hb⟩ :=
    exists_typeBCompactProductCover_on_originalIdentityComponent G θ hs hi hK r f hf d
      (fun g ↦ (hform g).1) hd hneg
  let w := orthogonalProductSplitWeylAction e
  have hwker (n : orthogonalProductSplitNormalizer e) :
      w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e :=
    typeB_splitWeylAction_mem_ker_iff_cartan n
  obtain ⟨_, q, _, _, _, hq⟩ :=
    exists_orthogonalProductCompactWeylEquiv_of_range_preimage
      A e f hmem hdir j hji c hcs hb w hwker
  refine ⟨j, c, hji, hj, hjv, hlocal, hcs, hck, hb, hmem, hdir,
    q.trans typeB_splitWeylEquiv, ?_⟩
  intro g n k hg hn
  rw [MulEquiv.trans_apply, hq g n k hg hn]
  rfl

end Langlands.RealCoveringGroups
