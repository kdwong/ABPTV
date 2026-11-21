import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorInducingData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import Mathlib.Logic.Equiv.Option

/-! # Subgroup inverse images for the Levi product with its split centre -/

noncomputable section

open LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance splitCenterProductRegularity : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The covering and its subgroup inverse images pass from the binary split
centre product to the same product indexed by the centre and the simple
factors. The individual coordinate homomorphisms are preserved.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_indexed_splitCenter_cover_of_binary
    {ι G : Type*} [DecidableEq ι] [Group G] [TopologicalSpace G]
    {H : Option ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (p : (H none × (∀ i, H (some i))) →* G)
    (hp : Function.Surjective p) (hcover : IsCoveringMap (p : _ → G))
    (B K : Subgroup G) (D C : ∀ i, Subgroup (H i))
    (hB : B.comap p = (D none).prod (Subgroup.pi Set.univ (fun i ↦ D (some i))))
    (hK : K.comap p = (C none).prod (Subgroup.pi Set.univ (fun i ↦ C (some i)))) :
    ∃ q : (∀ i, H i) →* G,
      Function.Surjective q ∧ IsCoveringMap (q : _ → G) ∧
      B.comap q = Subgroup.pi Set.univ D ∧ K.comap q = Subgroup.pi Set.univ C ∧
      (∀ z : H none, q (Pi.mulSingle none z) = p (z, 1)) ∧
      (∀ i (x : H (some i)), q (Pi.mulSingle (some i) x) = p (1, Pi.mulSingle i x)) := by
  let e : (∀ j, H j) ≃* H none × (∀ i, H (some i)) :=
    { Equiv.piOptionEquivProd with map_mul' := fun _ _ ↦ rfl }
  let t : (∀ j, H j) ≃ₜ H none × (∀ i, H (some i)) :=
    { e.toEquiv with
      continuous_toFun := (continuous_apply none).prodMk
        (continuous_pi fun i ↦ continuous_apply (some i))
      continuous_invFun := continuous_pi (fun j ↦ by
        cases j with
        | none => exact continuous_fst
        | some i => exact (continuous_apply i).comp continuous_snd) }
  let q := p.comp e.toMonoidHom
  have hsplit (W : ∀ j, Subgroup (H j)) (x : ∀ j, H j) :
      e x ∈ (W none).prod (Subgroup.pi Set.univ (fun i ↦ W (some i))) ↔
        x ∈ Subgroup.pi Set.univ W := by
    constructor
    · intro hx j _
      cases j with
      | none => exact hx.1
      | some i => exact hx.2 i (Set.mem_univ i)
    · intro hx
      exact ⟨hx none (Set.mem_univ _), fun i hi ↦ hx (some i) hi⟩
  refine ⟨q, hp.comp e.surjective, hcover.comp_homeomorph t, ?_, ?_, ?_, ?_⟩
  · ext x
    change e x ∈ B.comap p ↔ x ∈ Subgroup.pi Set.univ D
    rw [hB]
    exact hsplit D x
  · ext x
    change e x ∈ K.comap p ↔ x ∈ Subgroup.pi Set.univ C
    rw [hK]
    exact hsplit C x
  · intro z
    change p (e (Pi.mulSingle none z)) = p (z, 1)
    apply congrArg p
    apply Prod.ext
    · exact Pi.mulSingle_eq_same (M := H) none z
    · funext i
      exact Pi.mulSingle_eq_of_ne (M := H) (show some i ≠ none by simp) z
  · intro i x
    change p (e (Pi.mulSingle (some i) x)) = p (1, Pi.mulSingle i x)
    apply congrArg p
    apply Prod.ext
    · exact Pi.mulSingle_eq_of_ne (M := H) (show none ≠ some i by simp) x
    · funext j
      change Pi.mulSingle (M := H) (some i) x (some j) =
        Pi.mulSingle (M := fun k ↦ H (some k)) i x j
      by_cases hij : j = i
      · subst j
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne (M := H) (fun h ↦ hij (Option.some.inj h)),
          Pi.mulSingle_eq_of_ne (M := fun k ↦ H (some k)) hij]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- For a fixed product onto the Levi identity component, the Borel and
compact preimages are the stated products. The central coordinate is
unrestricted in the Borel and trivial in the compact subgroup.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem comap_inducing_and_compact_eq_of_splitCenter_factor_product
    {ι G : Type*} {Z : Type u} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
    [ConnectedSpace Z] [IsMulTorsionFree Z]
    {H : ι → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (p : (Z × (∀ i, H i)) →* Subgroup.connectedComponentOfOne G)
    (hp : Continuous p) (hps : Function.Surjective p)
    (hfinite : Finite p.ker) (hcentral : p.ker ≤ Subgroup.center (Z × (∀ i, H i)))
    (B K : Subgroup G) [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (D C U A : ∀ i, Subgroup (H i)) [∀ i, ConnectedSpace (U i)] [∀ i, ConnectedSpace (A i)]
    (hUC : ∀ i (x : H i), ∃ u : U i, ∃ k : C i, (u : H i) * (k : H i) = x)
    (hUD : ∀ i, U i ≤ D i)
    (hZ : ∀ z : Z, (p (z, 1) : G) ∈ B)
    (hU : ∀ i (x : U i), (p (1, Pi.mulSingle i (x : H i)) : G) ∈ B)
    (hC : ∀ i (x : C i), (p (1, Pi.mulSingle i (x : H i)) : G) ∈ K)
    (hcent : ∀ i, Subgroup.center (H i) ≤ C i)
    (hfactor : ∀ i, D i ⊓ C i = Subgroup.centralizer (A i : Set (H i)) ⊓ C i) :
    let S := Subgroup.connectedComponentOfOne G
    let Aprod := (⊤ : Subgroup Z).prod (Subgroup.pi Set.univ A)
    B ⊓ K = Subgroup.centralizer ((S.subtype.comp p) '' (Aprod : Set (Z × (∀ i, H i)))) ⊓ K →
    (B.comap S.subtype).comap p = (⊤ : Subgroup Z).prod (Subgroup.pi Set.univ D) ∧
      (K.comap S.subtype).comap p = (⊥ : Subgroup Z).prod (Subgroup.pi Set.univ C) := by
  intro S Aprod hM
  let F (j : Option ι) := j.elim Z H
  let (j : Option ι) : Group (F j) := by cases j <;> dsimp [F] <;> infer_instance
  let (j : Option ι) : TopologicalSpace (F j) := by cases j <;> dsimp [F] <;> infer_instance
  let (j : Option ι) : IsTopologicalGroup (F j) := by cases j <;> dsimp [F] <;> infer_instance
  let (j : Option ι) : T2Space (F j) := by cases j <;> dsimp [F] <;> infer_instance
  let e : (∀ j, F j) ≃* Z × (∀ i, H i) :=
    { Equiv.piOptionEquivProd with map_mul' := fun _ _ ↦ rfl }
  have he : Continuous e := (continuous_apply (none : Option ι)).prodMk
    (continuous_pi fun i ↦ continuous_apply (some i))
  let q := p.comp e.toMonoidHom
  let D' (j : Option ι) : Subgroup (F j) := Option.casesOn j ⊤ D
  let C' (j : Option ι) : Subgroup (F j) := Option.casesOn j ⊥ C
  let U' (j : Option ι) : Subgroup (F j) := Option.casesOn j ⊤ U
  let A' (j : Option ι) : Subgroup (F j) := Option.casesOn j ⊤ A
  let (j : Option ι) : ConnectedSpace ↥(U' j) := by
    cases j with
    | none => exact isConnected_iff_connectedSpace.mp (isConnected_univ : IsConnected (Set.univ : Set Z))
    | some i => exact (inferInstance : ConnectedSpace ↥(U i))
  let (j : Option ι) : ConnectedSpace ↥(A' j) := by
    cases j with
    | none => exact isConnected_iff_connectedSpace.mp (isConnected_univ : IsConnected (Set.univ : Set Z))
    | some i => exact (inferInstance : ConnectedSpace ↥(A i))
  let : IsMulTorsionFree (F none) := inferInstanceAs (IsMulTorsionFree Z)
  have hsplit (W : ∀ j, Subgroup (F j)) (x : ∀ j, F j) :
      x ∈ Subgroup.pi Set.univ W ↔
        e x ∈ (W none).prod (Subgroup.pi Set.univ (fun i ↦ W (some i))) := by
    constructor
    · intro hx
      exact ⟨hx none (Set.mem_univ _), fun i hi ↦ hx (some i) hi⟩
    · intro hx j _
      cases j with
      | none => exact hx.1
      | some i => exact hx.2 i (Set.mem_univ i)
  have hAmap : e '' (Subgroup.pi Set.univ A' : Set (∀ j, F j)) = (Aprod : Set (Z × (∀ i, H i))) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hsplit A' y).mp hy
    · intro hx
      obtain ⟨y, rfl⟩ := e.surjective x
      exact ⟨y, (hsplit A' y).mpr hx, rfl⟩
  have hM' : B ⊓ K = Subgroup.centralizer
      ((S.subtype.comp q) '' (Subgroup.pi Set.univ A' : Set (∀ j, F j))) ⊓ K := by
    have hImage : (S.subtype.comp q) '' (Subgroup.pi Set.univ A' : Set (∀ j, F j)) =
        (S.subtype.comp p) '' (Aprod : Set (Z × (∀ i, H i))) := by
      calc
        _ = (S.subtype.comp p) '' (e '' (Subgroup.pi Set.univ A' : Set (∀ j, F j))) :=
          (Set.image_image (S.subtype.comp p) e _).symm
        _ = _ := congrArg (fun t : Set (Z × (∀ i, H i)) ↦ (S.subtype.comp p) '' t) hAmap
    rw [hImage]
    exact hM
  have hnone (z : Z) : e (Pi.mulSingle (M := F) none z) = (z, 1) := by
    apply Prod.ext
    · exact Pi.mulSingle_eq_same (M := F) none z
    · funext i
      exact Pi.mulSingle_eq_of_ne (M := F) (show some i ≠ none by simp) z
  have hsome (i : ι) (x : H i) : e (Pi.mulSingle (M := F) (some i) x) = (1, Pi.mulSingle i x) := by
    apply Prod.ext
    · exact Pi.mulSingle_eq_of_ne (M := F) (show none ≠ some i by simp) x
    · funext j
      change Pi.mulSingle (M := F) (some i) x (some j) = Pi.mulSingle (M := H) i x j
      by_cases hij : j = i
      · subst j
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne (M := F) (fun h ↦ hij (Option.some.inj h)),
          Pi.mulSingle_eq_of_ne (M := H) hij]
  have hUC' (j : Option ι) (x : F j) : ∃ u : U' j, ∃ k : C' j, (u : F j) * (k : F j) = x := by
    cases j with
    | none => exact ⟨⟨x, Subgroup.mem_top x⟩, 1, mul_one x⟩
    | some i => exact hUC i x
  have hUD' (j : Option ι) : U' j ≤ D' j := by
    cases j with
    | none => exact le_rfl
    | some i => exact hUD i
  have hU' (j : Option ι) (x : U' j) : (q (Pi.mulSingle j (x : F j)) : G) ∈ B := by
    cases j with
    | none =>
      change (p (e (Pi.mulSingle (M := F) none x.val)) : G) ∈ B
      rw [hnone]
      exact hZ x.val
    | some i =>
      change (p (e (Pi.mulSingle (M := F) (some i) x.val)) : G) ∈ B
      rw [hsome]
      exact hU i x
  have hC' (j : Option ι) (x : C' j) : (q (Pi.mulSingle j (x : F j)) : G) ∈ K := by
    cases j with
    | none =>
      change (p (e (Pi.mulSingle (M := F) none x.val)) : G) ∈ K
      rw [hnone, show x.val = 1 from x.property]
      change (p (1 : Z × (∀ i, H i)) : G) ∈ K
      rw [map_one]
      exact K.one_mem
    | some i =>
      change (p (e (Pi.mulSingle (M := F) (some i) x.val)) : G) ∈ K
      rw [hsome]
      exact hC i x
  have hc' (j : Option ι) (hj : j ≠ none) : Subgroup.center (F j) ≤ C' j := by
    cases j with
    | none => exact (hj rfl).elim
    | some i => exact hcent i
  have hfactor' (j : Option ι) : D' j ⊓ C' j = Subgroup.centralizer (A' j).carrier ⊓ C' j := by
    cases j with
    | none =>
      change (⊤ : Subgroup Z) ⊓ ⊥ = Subgroup.centralizer ((⊤ : Subgroup Z) : Set Z) ⊓ ⊥
      simp
    | some i => exact hfactor i
  let : Finite p.ker := hfinite
  let jKer : q.ker → p.ker := fun x ↦ ⟨e (x : ∀ j, F j), x.property⟩
  have hfin : Finite q.ker := Finite.of_injective jKer
    (fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)))
  have hqcent : q.ker ≤ Subgroup.center (∀ j, F j) := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply e.injective
    rw [map_mul, map_mul]
    exact (Subgroup.mem_center_iff.mp (hcentral (show e x ∈ p.ker from hx))) (e y)
  have hD' := factorBorel_images_of_positive_factor_product (S.subtype.comp q)
    B K D' C' U' A' hUC' hUD' hU' hC' hfactor' hM'
  obtain ⟨hBq, hKq⟩ := comap_inducing_and_compact_eq_of_identityComponent_factor_product
    q (hp.comp he) (hps.comp e.surjective) hfin hqcent B K m hm hret D' C' U' A'
    hUC' hUD' hD' hC' none hc' hfactor' hM'
  constructor
  · ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    change y ∈ (B.comap S.subtype).comap q ↔ e y ∈ _
    rw [hBq]
    exact hsplit D' y
  · ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    change y ∈ (K.comap S.subtype).comap q ↔ e y ∈ _
    rw [hKq]
    exact hsplit C' y

set_option backward.isDefEq.respectTransparency false in
/-- The image of the split Cartan product is the join of the central
image and the images of the simple coordinates of the same product.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem map_splitCenter_factorProduct_eq_sup
    {ι G Z : Type*} [Fintype ι] [DecidableEq ι] [Group G] [Group Z]
    {H : ι → Type*} [∀ i, Group (H i)]
    (p : (Z × (∀ i, H i)) →* G) (A : ∀ i, Subgroup (H i)) :
    let left := p.comp (MonoidHom.inl Z (∀ i, H i))
    let right := p.comp (MonoidHom.inr Z (∀ i, H i))
    let f (i : ι) := right.comp (MonoidHom.mulSingle H i)
    ((⊤ : Subgroup Z).prod (Subgroup.pi Set.univ A)).map p =
      left.range ⊔ ⨆ i, (A i).map (f i) := by
  intro left right f
  have hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y) :=
    fun _ _ h x y ↦ (Pi.mulSingle_commute h x y).map right
  have hr : MonoidHom.noncommPiCoprod f hc = right := by
    apply MonoidHom.pi_ext
    intro i x
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    rfl
  have hπ : (Subgroup.pi Set.univ A).map right = ⨆ i, (A i).map (f i) := by
    rw [← hr, map_pi_noncommPiCoprod_eq_iSup]
  rw [← hπ]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨⟨z, x⟩, hx, rfl⟩
    have hz : left z ∈ left.range := ⟨z, rfl⟩
    have hx' : right x ∈ (Subgroup.pi Set.univ A).map right := ⟨x, hx.2, rfl⟩
    have he : p (z, x) = left z * right x := by
      change p (z, x) = p (z, 1) * p (1, x)
      rw [← map_mul]
      simp
    rw [he]
    have hleft : left.range ≤ left.range ⊔ (Subgroup.pi Set.univ A).map right := le_sup_left
    have hright : (Subgroup.pi Set.univ A).map right ≤ left.range ⊔ (Subgroup.pi Set.univ A).map right :=
      le_sup_right
    exact (left.range ⊔ (Subgroup.pi Set.univ A).map right).mul_mem
      (hleft hz) (hright hx')
  · rintro _ ⟨z, rfl⟩
    exact ⟨(z, 1), ⟨Subgroup.mem_top _, (Subgroup.pi Set.univ A).one_mem⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(1, x), ⟨Subgroup.mem_top _, hx⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- When the differentials of the coordinate homomorphisms span the
split Cartan, the given Levi product takes the central group and the
factor split Cartans onto the ambient split Cartan exponential subgroup.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem map_splitCenter_factorExponentialSubgroups_eq_of_differential
    {ι G Z E EZ R : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [CompleteSpace EZ] [FiniteDimensional ℝ EZ]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] [ConnectedSpace Z]
    [ChartedSpace EZ Z] [LieGroup 𝓘(ℝ, EZ) ∞ Z]
    {H F : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, T2Space (H i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup 𝓘(ℝ, F i) ∞ (H i)]
    (p : (Z × (∀ i, H i)) →* G)
    (r : G →* Rˣ) (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R) ∞ r) (hri : Function.Injective r)
    (W : ∀ i, Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, F i) (H i)))
    (a : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0) :
    let left := p.comp (MonoidHom.inl Z (∀ i, H i))
    let right := p.comp (MonoidHom.inr Z (∀ i, H i))
    let f (i : ι) := right.comp (MonoidHom.mulSingle H i)
    ∀ (hl : ContMDiff 𝓘(ℝ, EZ) 𝓘(ℝ, E) ∞ left)
      (hf : ∀ i, ContMDiff 𝓘(ℝ, F i) 𝓘(ℝ, E) ∞ (f i)),
    let V₀ := (homLieHom left hl).toLinearMap.range
    let V (i : ι) := (W i).map (homLieHom (f i) (hf i)).toLinearMap
    V₀ ⊔ (⨆ i, V i) = a →
    ((⊤ : Subgroup Z).prod (Subgroup.pi Set.univ
      (fun i ↦ exponentialSubgroup (M := 𝓘(ℝ, F i)) (W i)))).map p =
        exponentialSubgroup (M := 𝓘(ℝ, E)) a := by
  intro left right f hl hf V₀ V hsum
  let U (k : Option ι) := k.elim V₀ V
  have hU : (⨆ k, U k) = a := (iSup_option_elim V₀ V).trans hsum
  have hcomm : Pairwise fun i j ↦ ∀ X ∈ U i, ∀ Y ∈ U j, ⁅X, Y⁆ = 0 := by
    intro i j _ X hX Y hY
    exact ha X (hU ▸ le_iSup U i hX) Y (hU ▸ le_iSup U j hY)
  let s := MonoidHom.id G
  have hs : IsCoveringMap (s : G → G) :=
    isCoveringMap_hom_of_isLocalHomeomorph s (Homeomorph.refl G).isLocalHomeomorph Function.surjective_id
  have hExp := (exponentialSubgroup_iSup_of_pairwise_lie_eq_zero s hs contMDiff_id r hr hri U hcomm).2
  rw [hU, iSup_option] at hExp
  have hTop : Subgroup.connectedComponentOfOne Z = ⊤ := by
    ext x
    change x ∈ connectedComponent (1 : Z) ↔ x ∈ (⊤ : Subgroup Z)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    simp
  have hl' : left.range = exponentialSubgroup (M := 𝓘(ℝ, E)) V₀ := by
    have h := map_connectedComponentOfOne_eq_exponentialSubgroup left hl
    rw [hTop] at h
    have he : (⊤ : Subgroup Z).map left = left.range := by
      ext x
      exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subgroup.mem_top _, hy⟩⟩
    exact he.symm.trans h
  have hF (i : ι) : (exponentialSubgroup (M := 𝓘(ℝ, F i)) (W i)).map (f i) =
      exponentialSubgroup (M := 𝓘(ℝ, E)) (V i) :=
    map_exponentialSubgroup_eq_of_differential (f i) (hf i) (W i)
  rw [map_splitCenter_factorProduct_eq_sup]
  change left.range ⊔ (⨆ i, (exponentialSubgroup (M := 𝓘(ℝ, F i)) (W i)).map (f i)) = _
  rw [hl']
  simp only [hF]
  exact hExp

local notation "Chart" E:arg => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup in
/-- The original positive–compact factorizations on the full simple
factors give the exact Borel and compact inverse images on the fixed
binary covering. The Cartan exponential subgroup used to identify the
compact intersections is the image of the product of the central
group and the original factor Cartan exponentials.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem originalLinearLevi_product_preimages_of_factor_cartans
    {ι G E EZ R : Type*} {Z : Type u} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
    [ConnectedSpace Z] [IsMulTorsionFree Z]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [CompleteSpace EZ] [FiniteDimensional ℝ EZ]
    [ChartedSpace EZ Z] [LieGroup (Chart EZ) ∞ Z]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {H : ι → Type u} {F : ι → Type*}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    (B K : Subgroup G) [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (B_H K_H : ∀ i, Subgroup (H i))
    (mH : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
    [∀ i, SimplyConnectedSpace (mH i).ker] [∀ i, LocallyPathConnectedSpace (mH i).ker]
    (bH : ∀ i, H i → B_H i) (kH : ∀ i, H i → K_H i)
    (hBK : ∀ i (x : H i), (bH i x : H i) * (kH i x : H i) = x ∧ mH i (bH i x) = 1)
    (r : G →* Rˣ) (hr : ContMDiff (Chart E) (Chart R) ∞ r) (hri : Function.Injective r)
    (a : Submodule ℝ (GroupLieAlgebra (Chart E) G))
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0)
    (hM : B ⊓ K = Subgroup.centralizer (exponentialSubgroup (M := Chart E) a : Set G) ⊓ K) :
    let S := Subgroup.connectedComponentOfOne G
    let T i := Subgroup.connectedComponentOfOne (H i)
    let : ∀ i, LocallyConnectedSpace (H i) := fun i ↦ ChartedSpace.locallyConnectedSpace (F i) (H i)
    let : ∀ i, Fact (IsOpen (T i : Set (H i))) := fun _ ↦ ⟨isOpen_connectedComponent⟩
    let D i := (B_H i).comap (T i).subtype
    let C i := (K_H i).comap (T i).subtype
    let U i := ((mH i).ker.map (B_H i).subtype).comap (T i).subtype
    ∀ (aF : ∀ i, Submodule ℝ (GroupLieAlgebra (Chart (F i)) (T i))),
    (∀ i, D i ⊓ C i = Subgroup.centralizer
      (exponentialSubgroup (M := Chart (F i)) (aF i) : Set (T i)) ⊓ C i) →
    (∀ i, Subgroup.center (T i) ≤ C i) →
    ∀ (p : (Z × (∀ i, T i)) →* S), IsCoveringMap (p : _ → S) →
    Function.Surjective p → Finite p.ker → p.ker ≤ Subgroup.center (Z × (∀ i, T i)) →
    (∀ z : Z, (p (z, 1) : G) ∈ B) →
    (∀ i (x : U i), (p (1, Pi.mulSingle i (x : T i)) : G) ∈ B) →
    (∀ i (x : C i), (p (1, Pi.mulSingle i (x : T i)) : G) ∈ K) →
    let q := S.subtype.comp p
    let gZ := q.comp (MonoidHom.inl Z (∀ i, T i))
    let gF i := (q.comp (MonoidHom.inr Z (∀ i, T i))).comp (MonoidHom.mulSingle (fun i ↦ ↥(T i)) i)
    ∀ (hgZ : ContMDiff (Chart EZ) (Chart E) ∞ gZ)
      (hgF : ∀ i, ContMDiff (Chart (F i)) (Chart E) ∞ (gF i)),
      (homLieHom gZ hgZ).toLinearMap.range ⊔
        (⨆ i, (aF i).map (homLieHom (gF i) (hgF i)).toLinearMap) = a →
      (B.comap S.subtype).comap p = (⊤ : Subgroup Z).prod (Subgroup.pi Set.univ D) ∧
        (K.comap S.subtype).comap p = (⊥ : Subgroup Z).prod (Subgroup.pi Set.univ C) := by
  intro S T hLC hOpen D C U aF hMF hcent p hcover hp hfin hcentral hZ hpos hC q gZ gF hgZ hgF hspan
  let := hLC
  let := hOpen
  let A i := exponentialSubgroup (M := Chart (F i)) (aF i)
  let (i : ι) : ConnectedSpace (A i) := isConnected_iff_connectedSpace.mp
    (isPathConnected_exponentialSubgroup (M := Chart (F i)) (aF i)).isConnected
  have hF (i : ι) := connectedFactor_positive_factorization_of_original_retraction
    (B_H i) (K_H i) (mH i) (bH i) (kH i) (hBK i)
  let (i : ι) : SimplyConnectedSpace (U i) := (hF i).1
  let (i : ι) : ConnectedSpace (U i) := inferInstance
  have hExp := map_splitCenter_factorExponentialSubgroups_eq_of_differential
    q r hr hri aF a ha hgZ hgF hspan
  have hSet : q '' ((⊤ : Subgroup Z).prod (Subgroup.pi Set.univ A) : Set (Z × (∀ i, T i))) =
      (exponentialSubgroup (M := Chart E) a : Set G) :=
    congrArg (fun Q : Subgroup G ↦ (Q : Set G)) hExp
  refine comap_inducing_and_compact_eq_of_splitCenter_factor_product
    p hcover.continuous hp hfin hcentral B K m hm hret D C U A (fun i ↦ (hF i).2.2.2.2)
      (fun i ↦ (hF i).2.2.2.1) hZ hpos hC hcent hMF ?_
  change B ⊓ K = Subgroup.centralizer (q '' _) ⊓ K
  rw [hSet]
  exact hM

end Langlands.RealCoveringGroups
