import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveFactorTangent

/-! # Covering multiplication for the centre and simple factors of a Levi -/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- For the centre and connected simple factors of a Levi, their
prescribed ranges on the base determine the independence, spanning,
commutation, and Cartan sum identities in the covering group. This
gives the common product covering and the specified subgroup
inverse images under the inducing and compact factor hypotheses.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_levi_covering_product_of_base_simpleIdeals
    {ι E F G H A : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [T2Space G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup (Chart F) ∞ H] [T2Space H]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart F) H)]
    {E' G' : Option ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, Group (G' i)] [∀ i, TopologicalSpace (G' i)] [∀ i, IsTopologicalGroup (G' i)]
    [∀ i, ChartedSpace (E' i) (G' i)] [∀ i, LieGroup (Chart (E' i)) ∞ (G' i)]
    [∀ i, T2Space (G' i)] [∀ i, ConnectedSpace (G' i)] [IsMulTorsionFree (G' none)]
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hd : IsLocalDiffeomorph (Chart E) (Chart F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff (Chart F) (Chart A) ∞ r) (hri : Function.Injective r)
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (GroupLieAlgebra (Chart F) H) 1) // IsAtom I})
    (f : ∀ i, G' i →* G) (hf : ∀ i, ContMDiff (Chart (E' i)) (Chart E) ∞ (f i))
    (hk : ∀ i, Finite (f i).ker) (hci : Function.Injective (f none))
    (hfin : ∀ i ≠ none, Finite (Subgroup.center (G' i)))
    (B K : Subgroup G) [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (D C U : ∀ i, Subgroup (G' i)) [∀ i, ConnectedSpace (U i)]
    (hUC : ∀ i (x : G' i), ∃ u : U i, ∃ k : C i, (u : G' i) * (k : G' i) = x)
    (hUD : ∀ i, U i ≤ D i)
    (hU : ∀ i (x : U i), f i x ∈ B) (hC : ∀ i (x : C i), f i x ∈ K)
    (hcent : ∀ i ≠ none, Subgroup.center (G' i) ≤ C i)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G))
    (b : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra (Chart (E' i)) (G' i)))
    [∀ i, (b i).IsCartanSubalgebra]
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0) :
    let S := Subgroup.connectedComponentOfOne G
    let L := GroupLieAlgebra (Chart F) H
    let dL := derivedSeries ℝ L 1
    let dp := LieGroups.homLieDifferential (I := Chart E) (J := Chart F) p
    let df (i : Option ι) := LieGroups.homLieHom (f i) (hf i)
    let V (i : Option ι) := (df i).toLinearMap.range
    let Aᵢ (i : Option ι) := exponentialSubgroup (M := Chart (E' i)) (b i).toSubmodule
    let A₀ := exponentialSubgroup (M := Chart E) a.toSubmodule
    (∀ i, Function.Injective (df i)) →
    (∀ i, V i = (i.elim (center ℝ L).toSubmodule
      (fun k ↦ (j k).val.toSubmodule.map dL.incl.toLinearMap)).comap dp.toLinearMap) →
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
  intro S L dL dp df V Aᵢ A₀ hdi hV hb hfactor hM
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ F)
  obtain ⟨e, _, he, _, _⟩ := exists_real_complex_lieEquiv_of_localDiffeomorph
    (Chart E) (Chart F) p hd
  have hep : e.toLinearEquiv.toLinearMap = dp.toLinearMap := LinearMap.ext he
  have hV' : V = fun i ↦ (i.elim (center ℝ L).toSubmodule
      (fun k ↦ (j k).val.toSubmodule.map dL.incl.toLinearMap)).comap e.toLinearEquiv.toLinearMap := by
    funext i
    rw [hep]
    exact hV i
  have hT : iSupIndep V ∧ (⨆ i, V i) = ⊤ ∧
      Pairwise (fun i k ↦ ∀ X ∈ V i, ∀ Y ∈ V k, ⁅X, Y⁆ = 0) :=
    hV'.symm ▸ factorIdeal_comap_direct_sum e j
  have hCartan := iSup_map_cartans_eq_of_pairwise_commuting_ranges
    df hdi a b ha hb hT.2.1 hT.2.2
  exact exists_levi_covering_product_with_inducing_and_compact_preimages
    p hp hd.contMDiff r hr hri f hf hk none hci hfin B K m hm hret D C U
    hUC hUD hU hC hcent a.toSubmodule (fun i ↦ (b i).toSubmodule)
    hdi hT.1 hT.2.1 hT.2.2 hCartan hfactor hM

end Langlands.RealCoveringGroups
