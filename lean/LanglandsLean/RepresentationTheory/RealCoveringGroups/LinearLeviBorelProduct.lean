import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveLeviCoveringProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorInducingData

/-! # The covering multiplication of the connected linear Levi factors -/

noncomputable section

open LieAlgebra LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- The specified connected linear factors, with the centre indexed by
`none`, multiply onto the identity component of the Levi. The multiplication
has finite central kernel, and the inverse images of the inducing and
compact subgroups are the respective products of the given subgroups.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_linearLevi_product_of_borel_factorizations
    {ι E L A : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [ChartedSpace E L] [LieGroup (Chart E) ∞ L]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart E) L)]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (r : L →* Aˣ) (hr : ContMDiff (Chart E) (Chart A) ∞ r) (hri : Function.Injective r)
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (GroupLieAlgebra (Chart E) L) 1) // IsAtom I})
    {F H : Option ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    [∀ i, T2Space (H i)] [∀ i, ConnectedSpace (H i)] [IsMulTorsionFree (H none)]
    (g : ∀ i, H i →* L) (hg : ∀ i, ContMDiff (Chart (F i)) (Chart E) ∞ (g i))
    (hgfin : ∀ i, Finite (g i).ker) (hg0 : Function.Injective (g none))
    (hfin : ∀ i ≠ none, Finite (Subgroup.center (H i)))
    (B K : Subgroup L) [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z, m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (D C : ∀ i, Subgroup (H i))
    (mF : ∀ i, D i →* ↥(D i ⊓ C i))
    [∀ i, SimplyConnectedSpace (mF i).ker] [∀ i, LocallyPathConnectedSpace (mF i).ker]
    (bF : ∀ i, H i → D i) (kF : ∀ i, H i → C i)
    (hBK : ∀ i (x : H i), (bF i x : H i) * (kF i x : H i) = x ∧ mF i (bF i x) = 1)
    (hB : ∀ i, ((mF i).ker.map (D i).subtype).map (g i) ≤ B)
    (hK : ∀ i, (C i).map (g i) ≤ K)
    (hcent : ∀ i ≠ none, Subgroup.center (H i) ≤ C i)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) L))
    (aF : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra (Chart (F i)) (H i)))
    [∀ i, (aF i).IsCartanSubalgebra]
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0) :
    let 𝔩 := GroupLieAlgebra (Chart E) L
    let 𝔩' := derivedSeries ℝ 𝔩 1
    let d (i : Option ι) := homLieHom (g i) (hg i)
    let S := Subgroup.connectedComponentOfOne L
    (∀ i, Function.Injective (d i)) →
    (∀ i, (d i).toLinearMap.range = i.elim (center ℝ 𝔩).toSubmodule
      (fun k ↦ (j k).val.toSubmodule.map 𝔩'.incl.toLinearMap)) →
    (∀ i, aF i ≤ a.comap (d i)) →
    (∀ i, D i ⊓ C i = Subgroup.centralizer
      (exponentialSubgroup (M := Chart (F i)) (aF i).toSubmodule : Set (H i)) ⊓ C i) →
    B ⊓ K = Subgroup.centralizer (exponentialSubgroup (M := Chart E) a.toSubmodule : Set L) ⊓ K →
    ∃ (hc : Pairwise fun i k ↦ ∀ x y, Commute (g i x) (g k y))
      (q : (∀ i, H i) →* S),
      S.subtype.comp q = MonoidHom.noncommPiCoprod g hc ∧
      IsOpen (S : Set L) ∧ Function.Surjective q ∧ IsCoveringMap (q : (∀ i, H i) → S) ∧
      Finite q.ker ∧ q.ker ≤ Subgroup.center (∀ i, H i) ∧
      (Subgroup.pi Set.univ fun i ↦ exponentialSubgroup (M := Chart (F i)) (aF i).toSubmodule).map
        (S.subtype.comp q) = exponentialSubgroup (M := Chart E) a.toSubmodule ∧
      (B.comap S.subtype).comap q = Subgroup.pi Set.univ D ∧
      (K.comap S.subtype).comap q = Subgroup.pi Set.univ C := by
  intro 𝔩 𝔩' d S hdi hd haF hM hM₀
  let U (i : Option ι) := (mF i).ker.map (D i).subtype
  have hU (i : Option ι) := inducing_retraction_kernel_image_topology (D i) (mF i)
  let (i : Option ι) : SimplyConnectedSpace (U i) := (hU i).1
  let (i : Option ι) : ConnectedSpace (U i) := inferInstance
  have hUC (i : Option ι) (x : H i) : ∃ u : U i, ∃ k : C i, (u : H i) * (k : H i) = x :=
    ⟨⟨bF i x, bF i x, (hBK i x).2, rfl⟩, kF i x, (hBK i x).1⟩
  have hgU (i : Option ι) (x : U i) : g i x ∈ B := hB i ⟨x, x.property, rfl⟩
  have hgC (i : Option ι) (x : C i) : g i x ∈ K := hK i ⟨x, x.property, rfl⟩
  let p := MonoidHom.id L
  have hp : IsCoveringMap (p : L → L) :=
    isCoveringMap_hom_of_isLocalHomeomorph p (Homeomorph.refl L).isLocalHomeomorph
      Function.surjective_id
  have hpd : IsLocalDiffeomorph (Chart E) (Chart E) ∞ p :=
    (Diffeomorph.refl (Chart E) L ∞).isLocalDiffeomorph
  refine exists_levi_covering_product_of_base_simpleIdeals p hp hpd r hr hri j g hg hgfin hg0
    hfin B K m hm hret D C U hUC (fun i ↦ (hU i).2.2) hgU hgC hcent a aF ha hdi ?_
    (fun i _ hx ↦ haF i hx) hM hM₀
  intro i
  change (d i).toLinearMap.range = (i.elim (center ℝ 𝔩).toSubmodule
    (fun k ↦ (j k).val.toSubmodule.map 𝔩'.incl.toLinearMap)).comap
      (homLieDifferential (I := Chart E) (J := Chart E) (MonoidHom.id L)).toLinearMap
  rw [hd i]
  rw [homLieDifferential_id]
  rfl

end Langlands.RealCoveringGroups
