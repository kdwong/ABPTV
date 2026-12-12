import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveFactorTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupDifferentialImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorInducingData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LieGroups.CoveringGroup
import LieGroups.GraphIntegrationLocalDiffeomorph
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # The exponential subgroups of the simple factors of a reductive cover -/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
/-- Injective maps onto independent summands spanning the target have
a bijective sum on the finite product of their domains.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem bijective_sum_of_independent_ranges
    {ι R V : Type*} [Fintype ι] [Ring R] [AddCommGroup V] [Module R V]
    {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    (f : ∀ i, U i →ₗ[R] V) (hf : ∀ i, Function.Injective (f i))
    (hind : iSupIndep fun i ↦ (f i).range) (hsup : (⨆ i, (f i).range) = ⊤) :
    Function.Bijective (fun v : ∀ i, U i ↦ ∑ i, f i (v i)) := by
  classical
  let e := LinearEquiv.piCongrRight fun i ↦ LinearEquiv.ofInjective (f i) (hf i)
  let p : (Π₀ i, (f i).range) ≃ₗ[R] (∀ i, (f i).range) := DFinsupp.linearEquivFunOnFintype
  let g := e ≪≫ₗ p.symm ≪≫ₗ hind.linearEquiv hsup
  have he (v : ∀ i, U i) : g v = ∑ i, f i (v i) := by
    change DFinsupp.lsum ℕ (fun i ↦ (f i).range.subtype) (p.symm (e v)) = _
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply,
      DFinsupp.sum_eq_sum_fintype _ (fun _ ↦ rfl)]
    rfl
  exact (funext he : (g : (∀ i, U i) → V) = _) ▸ g.bijective

/-- A local homeomorphism from a connected topological group has open
image equal to the identity component. The restriction to that component
is a covering homomorphism.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_covering_connectedComponent_of_isLocalHomeomorph
    {P G : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [ConnectedSpace P]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : P →* G) (hf : IsLocalHomeomorph (f : P → G)) :
    let S := Subgroup.connectedComponentOfOne G
    ∃ q : P →* S, S.subtype.comp q = f ∧ IsOpen (S : Set G) ∧
      Function.Surjective q ∧ IsCoveringMap (q : P → S) := by
  intro S
  have hopen : IsOpen (f.range : Set G) := by
    change IsOpen (Set.range f)
    rw [← Set.image_univ]
    exact hf.isOpenMap _ isOpen_univ
  have hRange : f.range = S := SetLike.coe_injective <|
    Set.Subset.antisymm
      ((isPreconnected_range hf.continuous).subset_connectedComponent f.range.one_mem)
      (IsClopen.connectedComponent_subset ⟨f.range.isClosed_of_isOpen hopen, hopen⟩ f.range.one_mem)
  let q : P →* S := f.codRestrict S fun x ↦ by rw [← hRange]; exact ⟨x, rfl⟩
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := (show (y : G) ∈ f.range from hRange.symm ▸ y.property)
    exact ⟨x, Subtype.ext hx⟩
  have hS : IsOpen (S : Set G) := hRange ▸ hopen
  have hcomp : IsLocalHomeomorph ((Subtype.val : S → G) ∘ q) := hf
  have hloc : IsLocalHomeomorph (q : P → S) :=
    IsLocalHomeomorph.of_comp hcomp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (hf.continuous.subtype_mk _)
  exact ⟨q, rfl, hS, hq, LieGroups.isCoveringMap_hom_of_isLocalHomeomorph q hloc hq⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- Multiplication of the split centre and the connected simple factors
covers the identity component of the linear Levi. The direct sum of the
simple ideals gives the local homeomorphism. The Cartan descriptions
determine the Borel and compact inverse images.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_levi_product_of_base_simpleIdeals
    {ι E G A : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [T2Space G] [IsTopologicalGroup G]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart E) G)]
    {E' G' : Option ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, Group (G' i)] [∀ i, TopologicalSpace (G' i)] [∀ i, IsTopologicalGroup (G' i)]
    [∀ i, ChartedSpace (E' i) (G' i)] [∀ i, LieGroup (Chart (E' i)) ∞ (G' i)]
    [∀ i, T2Space (G' i)] [∀ i, ConnectedSpace (G' i)] [IsMulTorsionFree (G' none)]
    (r : G →* Aˣ) (hr : ContMDiff (Chart E) (Chart A) ∞ r) (hri : Function.Injective r)
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (GroupLieAlgebra (Chart E) G) 1) // IsAtom I})
    (f : ∀ i, G' i →* G) (hf : ∀ i, ContMDiff (Chart (E' i)) (Chart E) ∞ (f i))
    (hci : Function.Injective (f none))
    (hfin : ∀ i ≠ none, Finite (Subgroup.center (G' i)))
    (B K : Subgroup G) [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    (D C : ∀ i, Subgroup (G' i))
    (mD : ∀ i, D i →* ↥(D i ⊓ C i)) [∀ i, ConnectedSpace (mD i).ker]
    (bD : ∀ i, G' i → D i) (kD : ∀ i, G' i → C i)
    (hBK : ∀ i (x : G' i), (bD i x : G' i) * (kD i x : G' i) = x ∧ mD i (bD i x) = 1)
    (hB : ∀ i, D i ≤ B.comap (f i)) (hC : ∀ i, C i ≤ K.comap (f i))
    (hcent : ∀ i ≠ none, Subgroup.center (G' i) ≤ C i)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G))
    (b : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra (Chart (E' i)) (G' i)))
    [∀ i, (b i).IsCartanSubalgebra]
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0) :
    let S := Subgroup.connectedComponentOfOne G
    let L := GroupLieAlgebra (Chart E) G
    let dL := derivedSeries ℝ L 1
    let df (i : Option ι) := LieGroups.homLieHom (f i) (hf i)
    let V (i : Option ι) := (df i).toLinearMap.range
    let Aᵢ (i : Option ι) := exponentialSubgroup (M := Chart (E' i)) (b i).toSubmodule
    let A₀ := exponentialSubgroup (M := Chart E) a.toSubmodule
    (∀ i, Function.Injective (df i)) →
    (∀ i, V i = i.elim (center ℝ L).toSubmodule
      (fun k ↦ (j k).val.toSubmodule.map dL.incl.toLinearMap)) →
    (∀ i X, X ∈ b i → df i X ∈ a) →
    (∀ i, D i ⊓ C i = Subgroup.centralizer (Aᵢ i : Set (G' i)) ⊓ C i) →
    B ⊓ K = Subgroup.centralizer (A₀ : Set G) ⊓ K →
    ∃ (hc : Pairwise fun i k ↦ ∀ x y, Commute (f i x) (f k y))
      (q : (∀ i, G' i) →* S),
      S.subtype.comp q = MonoidHom.noncommPiCoprod f hc ∧
      IsOpen (S : Set G) ∧ Function.Surjective q ∧ IsCoveringMap (q : (∀ i, G' i) → S) ∧
      Finite q.ker ∧ q.ker ≤ Subgroup.center (∀ i, G' i) ∧
      (Subgroup.pi Set.univ Aᵢ).map (S.subtype.comp q) = A₀ ∧
      (B.comap S.subtype).comap q = Subgroup.pi Set.univ D ∧
      (K.comap S.subtype).comap q = Subgroup.pi Set.univ C := by
  classical
  intro S L dL d V A' A₀ hdi hV hb hfactor hM
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  have hsum := factorIdeal_comap_direct_sum (LieEquiv.refl : L ≃ₗ⁅ℝ⁆ L) j
  dsimp only at hsum
  simp only [show (LieEquiv.refl : L ≃ₗ⁅ℝ⁆ L).toLinearEquiv.toLinearMap = LinearMap.id from rfl,
    Submodule.comap_id] at hsum
  obtain ⟨hind, hsup, hcomm⟩ : iSupIndep V ∧ (⨆ i, V i) = ⊤ ∧
      Pairwise (fun i k ↦ ∀ X ∈ V i, ∀ Y ∈ V k, ⁅X, Y⁆ = 0) := by
    rw [funext hV]
    exact hsum
  have hCartan := iSup_map_cartans_eq_of_pairwise_commuting_ranges
    d hdi a b ha hb hsup hcomm
  let W₀ := a.toSubmodule
  let W (i : Option ι) := (b i).toSubmodule
  let expG := lieGroupExp (I := Chart E) (G := G)
  let U₁ (i : Option ι) := exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G) (V i)
  have hU (i : Option ι) : (f i).range = U₁ i := by
    have ht : Subgroup.connectedComponentOfOne (G' i) = ⊤ := by
      ext x
      change x ∈ connectedComponent (1 : G' i) ↔ x ∈ (⊤ : Subgroup (G' i))
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      simp
    rw [(f i).range_eq_map, ← ht]
    exact map_connectedComponentOfOne_eq_exponentialSubgroup (f i) (hf i)
  have hc : Pairwise (fun i j ↦ ∀ x y, Commute (f i x) (f j y)) := by
    intro i j hij x y
    have hle : U₁ i ≤ Subgroup.centralizer (U₁ j : Set G) := by
      change Subgroup.closure (expG '' (V i : Set L)) ≤ _
      rw [Subgroup.closure_le]
      rintro _ ⟨X, hX, rfl⟩
      change expG X ∈ Subgroup.centralizer (Subgroup.closure (expG '' (V j : Set L)) : Set G)
      rw [Subgroup.centralizer_closure]
      refine Subgroup.mem_centralizer_iff.mpr ?_
      rintro _ ⟨Y, hY, rfl⟩
      have hxy := hcomm hij X hX Y hY
      have hyx : ⁅Y, X⁆ = 0 := by rw [← lie_skew Y X, hxy, neg_zero]
      rw [← lieGroupExp_add_of_lie_eq_zero r hr hri Y X hyx,
        ← lieGroupExp_add_of_lie_eq_zero r hr hri X Y hxy, add_comm]
    have hx : f i x ∈ U₁ i := hU i ▸ (show f i x ∈ (f i).range from ⟨x, rfl⟩)
    have hy : f j y ∈ U₁ j := hU j ▸ (show f j y ∈ (f j).range from ⟨y, rfl⟩)
    exact ((Subgroup.mem_centralizer_iff.mp (hle hx)) (f j y) hy).symm
  let mult := MonoidHom.noncommPiCoprod f hc
  let L₀ (i : Option ι) := GroupLieAlgebra 𝓘(ℝ, E' i) (G' i)
  let exp₀ (i : Option ι) := lieGroupExp (I := 𝓘(ℝ, E' i)) (G := G' i)
  have hExp (v : ∀ i, L₀ i) :
      mult (fun i ↦ exp₀ i (v i)) = expG (∑ i, d i (v i)) := by
    have ht (t : Finset (Option ι)) : expG (∑ i ∈ t, d i (v i)) =
        t.noncommProd (fun i ↦ f i (exp₀ i (v i))) (fun i _ j _ h ↦ hc h _ _) := by
      induction t using Finset.induction_on with
      | empty => simp [expG, lieGroupExp_zero]
      | insert i t hit ih =>
        simp only [Finset.sum_insert hit, Finset.noncommProd_insert_of_notMem _ _ _ _ hit]
        have hz : ⁅d i (v i), ∑ j ∈ t, d j (v j)⁆ = 0 := by
          rw [lie_sum t (fun j ↦ (d j (v j) : L)) (d i (v i) : L)]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          exact hcomm (show i ≠ j from fun h ↦ hit (h.symm ▸ hj))
            _ ⟨v i, rfl⟩ _ ⟨v j, rfl⟩
        have hnat : f i (exp₀ i (v i)) = expG (d i (v i)) :=
          lieGroupExp_naturality (f i) (hf i) (v i)
        exact (lieGroupExp_add_of_lie_eq_zero r hr hri _ _ hz).trans (congrArg₂ (· * ·) hnat.symm ih)
    exact (ht Finset.univ).symm
  have hloc : IsLocalHomeomorph (mult : (∀ i, G' i) → G) := by
    let (i : Option ι) : FiniteDimensional ℝ (L₀ i) := inferInstanceAs (FiniteDimensional ℝ (E' i))
    let s : (∀ i, L₀ i) →ₗ[ℝ] L := ∑ i, (d i).toLinearMap.comp (LinearMap.proj i)
    have hs (v : ∀ i, L₀ i) : s v = ∑ i, d i (v i) :=
      LinearMap.sum_apply Finset.univ _ v
    have hbij : Function.Bijective s := (funext hs).symm ▸
      bijective_sum_of_independent_ranges (fun i ↦ (d i).toLinearMap) hdi hind hsup
    let e := (LinearEquiv.ofBijective s hbij).toContinuousLinearEquiv
    choose Ψ hΨ₀ hΨ₁ hΨ using fun i : Option ι ↦
      exists_lieGroupExp_localHomeomorph (I := 𝓘(ℝ, E' i)) (G := G' i)
    obtain ⟨Φ, hΦ₀, _, hΦ⟩ := exists_lieGroupExp_localHomeomorph (I := 𝓘(ℝ, E)) (G := G)
    let P := OpenPartialHomeomorph.pi Ψ
    have hP₀ : (0 : ∀ i, L₀ i) ∈ P.source := fun i _ ↦ hΨ₀ i
    have hP₁ : P (0 : ∀ i, L₀ i) = (1 : ∀ i, G' i) := funext hΨ₁
    let Ω := (P.symm.transHomeomorph e.toHomeomorph).trans Φ
    apply LieGroups.isLocalHomeomorph_hom_of_at_one mult Ω
    · have h₁ : (1 : ∀ i, G' i) ∈ P.target := hP₁ ▸ P.map_source hP₀
      have hz : P.symm (1 : ∀ i, G' i) = 0 := hP₁ ▸ P.left_inv hP₀
      exact ⟨h₁, by change e (P.symm 1) ∈ Φ.source; rwa [hz, map_zero]⟩
    · intro x hx
      have hsx : x ∈ P.target := hx.1
      let v := P.symm x
      have htx : e v ∈ Φ.source := hx.2
      have hv : v ∈ P.source := P.map_target hsx
      have hx' : (fun i ↦ exp₀ i (v i)) = x :=
        funext fun i ↦ (hΨ i (hv i (Set.mem_univ i))).trans (congrFun (P.right_inv hsx) i)
      change mult x = Φ (e v)
      exact (congrArg mult hx'.symm).trans ((hExp v).trans
        ((congrArg expG (hs v).symm).trans (hΦ htx)))
  obtain ⟨q, hq, hS, hqs, hcover⟩ :=
    exists_covering_connectedComponent_of_isLocalHomeomorph mult hloc
  have hker : q.ker = mult.ker :=
    (MonoidHom.ker_comp_of_injective q S.subtype Subtype.val_injective).symm.trans
      (congrArg MonoidHom.ker hq)
  have hqcent := LieGroups.ker_le_center_of_isCoveringMap q hcover
  have hmcent : mult.ker ≤ Subgroup.center (∀ i, G' i) := hker ▸ hqcent
  have hfinite : Finite mult.ker := finite_ker_noncommPiCoprod_of_central f hc none hci hfin hmcent
  have hcoord (i : Option ι) (x : G' i) : (q (Pi.mulSingle i x) : G) = f i x :=
    (DFunLike.congr_fun hq (Pi.mulSingle i x)).trans (MonoidHom.noncommPiCoprod_mulSingle _ _ _)
  have hmap : (Subgroup.pi Set.univ A').map (S.subtype.comp q) = A₀ := by
    rw [hq]
    apply le_antisymm
    · change (Subgroup.pi Set.univ A').map (MonoidHom.noncommPiCoprod f hc) ≤ A₀
      rw [map_pi_noncommPiCoprod_eq_iSup]
      refine iSup_le fun i ↦ ?_
      rw [map_exponentialSubgroup_eq_of_differential (f i) (hf i) (W i)]
      exact Subgroup.closure_mono (Set.image_mono ((le_iSup _ i).trans_eq hCartan))
    · change Subgroup.closure (expG '' (W₀ : Set L)) ≤ _
      rw [Subgroup.closure_le]
      rintro _ ⟨X, hX, rfl⟩
      have hx : X ∈ ⨆ i, (W i).map (d i).toLinearMap := hCartan.symm ▸ hX
      have hx' : X ∈ ⨆ i ∈ (Finset.univ : Finset (Option ι)), (W i).map (d i).toLinearMap := by
        simpa using hx
      obtain ⟨Y, hY⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ X).mp hx'
      choose v hv hdv using fun i ↦ Submodule.mem_map.mp (Y i).property
      refine ⟨fun i ↦ exp₀ i (v i), fun i _ ↦ Subgroup.subset_closure ⟨v i, hv i, rfl⟩, ?_⟩
      have hvi (i : Option ι) : d i (v i) = (Y i : L) := hdv i
      exact (hExp v).trans (congrArg expG (by simpa only [hvi] using hY))
  let (i : Option ι) : ConnectedSpace (A' i) := isConnected_iff_connectedSpace.mp
    (isPathConnected_exponentialSubgroup (M := 𝓘(ℝ, E' i)) (W i)).isConnected
  have hM' : B ⊓ K = Subgroup.centralizer
      ((S.subtype.comp q) '' (Subgroup.pi Set.univ A' : Set (∀ i, G' i))) ⊓ K := by
    change B ⊓ K = Subgroup.centralizer (↑((Subgroup.pi Set.univ A').map (S.subtype.comp q))) ⊓ K
    rw [hmap]
    exact hM
  let : Finite (S.subtype.comp q).ker := by
    rw [MonoidHom.ker_comp_of_injective q S.subtype Subtype.val_injective]
    exact hker.symm ▸ hfinite
  have hcenter : (S.subtype.comp q).ker ≤ Subgroup.center (∀ i, G' i) := by
    rw [MonoidHom.ker_comp_of_injective q S.subtype Subtype.val_injective]
    exact hqcent
  let U (i : Option ι) := (mD i).ker.map (D i).subtype
  let (i : Option ι) : ConnectedSpace (U i) := inducing_retraction_kernel_image_connected (D i) (mD i)
  have hUD (i : Option ι) : U i ≤ D i := Subgroup.map_subtype_le _
  have hUC (i : Option ι) (x : G' i) : ∃ u : U i, ∃ k : C i, (u : G' i) * (k : G' i) = x :=
    ⟨⟨bD i x, bD i x, (hBK i x).2, rfl⟩, kD i x, (hBK i x).1⟩
  have hpre := comap_inducing_and_compact_eq_of_positive_factor_product (S.subtype.comp q)
    (continuous_subtype_val.comp hcover.continuous) B K m hm hret D C U A' hUC hUD
    (fun i x ↦ Eq.mpr (congrArg (· ∈ B) (hcoord i x)) (hB i (hUD i x.property)))
    (fun i x ↦ Eq.mpr (congrArg (· ∈ K) (hcoord i x)) (hC i x.property))
    none hcent hcenter hfactor hM'
  exact ⟨hc, q, hq, hS, hqs, hcover, hker.symm ▸ hfinite, hqcent, hmap, hpre⟩

end Langlands.RealCoveringGroups
