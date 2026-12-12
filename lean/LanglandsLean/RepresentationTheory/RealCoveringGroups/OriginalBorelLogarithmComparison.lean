import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# The original Borel logarithms from their actual Cartan differentials

The original Borel Lie image is the original Cartan plus its positive
generalized root spaces. The actual vector-character differentials
vanish on those root spaces, so comparison on the full original Cartan
gives the literal original logarithm identity on every component.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule Topology
open scoped ContDiff Manifold Function

namespace Langlands.RealCoveringGroups


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The original smooth logarithms agree in their original full Cartan
coordinates if their actual differentials agree on the original Cartan.
Vanishing on every positive generalized root space is derived in the
proof from the original character and actual Borel inclusion.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem originalBorel_vectorCharacters_eq_of_cartan_differentials
    {EB HB B L V W : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB)
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B] [T2Space B]
    [Finite (B ⧸ Subgroup.connectedComponentOfOne B)]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (j : GroupLieAlgebra IB B →ₗ⁅ℝ⁆ L) (hj : Function.Injective j)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (H : a)
    (himage : j.toLinearMap.range = a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.1 H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (f : B →* Multiplicative V) (g : B →* Multiplicative W)
    (hf : ContMDiff IB 𝓘(ℝ, V) ∞ (fun x ↦ (f x).toAdd))
    (hg : ContMDiff IB 𝓘(ℝ, W) ∞ (fun x ↦ (g x).toAdd))
    (e : W ≃L[ℝ] V)
    (hcartan : ∀ X : GroupLieAlgebra IB B, j X ∈ a →
      mfderiv IB 𝓘(ℝ, V) (fun x ↦ (f x).toAdd) 1 X =
        e (mfderiv IB 𝓘(ℝ, W) (fun x ↦ (g x).toAdd) 1 X)) :
    ∀ b : B, (f b).toAdd = e (g b).toAdd := by
  let D₁ : GroupLieAlgebra IB B →L[ℝ] V := mfderiv IB 𝓘(ℝ, V) (fun x ↦ (f x).toAdd) 1
  let D₂ : GroupLieAlgebra IB B →L[ℝ] W := mfderiv IB 𝓘(ℝ, W) (fun x ↦ (g x).toAdd) 1
  let D : GroupLieAlgebra IB B →ₗ[ℝ] V :=
    (D₁ - e.toContinuousLinearMap.comp D₂).toLinearMap
  have hD (X Y : GroupLieAlgebra IB B) : D ⁅X, Y⁆ = 0 := by
    change D₁ ⁅X, Y⁆ - e (D₂ ⁅X, Y⁆) = 0
    rw [show D₁ ⁅X, Y⁆ = 0 from vectorCharacter_mfderiv_bracket_eq_zero IB f hf X Y,
      show D₂ ⁅X, Y⁆ = 0 from vectorCharacter_mfderiv_bracket_eq_zero IB g hg X Y, map_zero, sub_zero]
  let N : Submodule ℝ L :=
    ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule
  have hrange : j.toLinearMap.range = a.toSubmodule ⊔ N := himage
  apply smooth_vectorCharacter_coordinates_eq_of_mfderiv_eq IB f g hf hg e
  ext X
  apply sub_eq_zero.mp
  change D X = 0
  have hX : j X ∈ a.toSubmodule ⊔ N := hrange ▸ LinearMap.mem_range_self j.toLinearMap X
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hX
  obtain ⟨U, hU⟩ := (hrange.symm ▸ Submodule.mem_sup_left (T := N) hx)
  obtain ⟨V, hV⟩ := (hrange.symm ▸ Submodule.mem_sup_right (S := a.toSubmodule) hy)
  have huv : U + V = X := hj ((j.map_add U V).trans ((congrArg₂ (· + ·) hU hV).trans hxy))
  rw [← huv, map_add,
    show D U = 0 from sub_eq_zero.mpr (hcartan U (hU.symm ▸ hx)),
    linearCharacter_eq_zero_of_ambient_positive_root_sum j hj D hD a H himage V (hV.symm ▸ hy),
    add_zero]


set_option backward.isDefEq.respectTransparency false in
/-- The logarithm pulls back along a factor homomorphism in the stated
Cartan coordinates. The coordinate map need not be surjective.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem originalBorel_vectorCharacter_pullback_eq_of_cartan
    {E H G F J B L V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace H G] [LieGroup I ∞ G] [BoundarylessManifold I G] [T2Space G]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace J]
    (IB : ModelWithCorners ℝ F J)
    [Group B] [TopologicalSpace B] [ChartedSpace J B] [LieGroup IB ∞ B]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (j : GroupLieAlgebra I G →ₗ⁅ℝ⁆ L) (hj : Function.Injective j)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (X₀ : a)
    (himage : j.toLinearMap.range = a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.1 X₀}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (p : G →* B) (hp : ContMDiff I IB ∞ p)
    (ℓ : B →* Multiplicative V) (ℓ₀ : G →* Multiplicative W)
    (hℓ : ContMDiff IB 𝓘(ℝ, V) ∞ (fun b ↦ (ℓ b).toAdd))
    (hℓ₀ : ContMDiff I 𝓘(ℝ, W) ∞ (fun b ↦ (ℓ₀ b).toAdd))
    (d : W →L[ℝ] V)
    (hcartan : ∀ X : GroupLieAlgebra I G, j X ∈ a →
      mfderiv IB 𝓘(ℝ, V) (fun b ↦ (ℓ b).toAdd) 1
          (LieGroups.homLieDifferential (I := I) (J := IB) p X) =
        d (mfderiv I 𝓘(ℝ, W) (fun b ↦ (ℓ₀ b).toAdd) 1 X)) :
    ∀ b : G, (ℓ (p b)).toAdd = d (ℓ₀ b).toAdd := by
  let c := d.toLinearMap.toAddMonoidHom.toMultiplicative
  let f := ℓ.comp p
  let g := c.comp ℓ₀
  have hf : ContMDiff I 𝓘(ℝ, V) ∞ (fun b ↦ (f b).toAdd) := hℓ.comp hp
  have hg : ContMDiff I 𝓘(ℝ, V) ∞ (fun b ↦ (g b).toAdd) :=
    d.contDiff.contMDiff.comp hℓ₀
  apply originalBorel_vectorCharacters_eq_of_cartan_differentials I
    j hj a X₀ himage f g hf hg (ContinuousLinearEquiv.refl ℝ V)
  intro X hX
  change mfderiv I 𝓘(ℝ, V) ((fun b ↦ (ℓ b).toAdd) ∘ p) 1 X =
    mfderiv I 𝓘(ℝ, V) (d ∘ (fun b ↦ (ℓ₀ b).toAdd)) 1 X
  have hleft :
      mfderiv I 𝓘(ℝ, V) ((fun b ↦ (ℓ b).toAdd) ∘ p) 1 X =
        mfderiv IB 𝓘(ℝ, V) (fun b ↦ (ℓ b).toAdd) 1
          (LieGroups.homLieDifferential (I := I) (J := IB) p X) :=
    mfderiv_comp_apply_of_eq _ (hℓ.mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp)) p.map_one X
  have hright : mfderiv I 𝓘(ℝ, V) (d ∘ (fun b ↦ (ℓ₀ b).toAdd)) 1 X =
      d (mfderiv I 𝓘(ℝ, W) (fun b ↦ (ℓ₀ b).toAdd) 1 X) := by
    exact congrArg (fun D : E →L[ℝ] V ↦ D X)
      (d.hasFDerivAt.hasMFDerivAt.comp (1 : G)
        (hℓ₀.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  exact hleft.trans ((hcartan X hX).trans hright.symm)

/-- The logarithm differential is surjective if it gives the full
Cartan coordinates on the inverse image of the Cartan.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem surjective_mfderiv_of_cartan_coordinates
    {E H G L V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [AddCommGroup L] [Module ℝ L] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : GroupLieAlgebra I G →ₗ[ℝ] L) (a : Submodule ℝ L)
    (ha : a ≤ j.range) (c : a ≃ₗ[ℝ] V) (ℓ : G →* Multiplicative V)
    (hcartan : ∀ (X : GroupLieAlgebra I G) (hX : j X ∈ a),
      mfderiv I 𝓘(ℝ, V) (fun g ↦ (ℓ g).toAdd) 1 X = c ⟨j X, hX⟩) :
    Function.Surjective (mfderiv I 𝓘(ℝ, V) (fun g ↦ (ℓ g).toAdd) 1) := by
  intro v
  obtain ⟨z, rfl⟩ := c.surjective v
  obtain ⟨X, hX⟩ := ha z.property
  have hjX : j X ∈ a := hX.symm ▸ z.property
  exact ⟨X, (hcartan X hjX).trans (congrArg c (Subtype.ext hX))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Under multiplication of a commuting family of factor homomorphisms,
the value of a vector character is the sum of its factor values.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem vectorCharacter_noncommPiCoprod_toAdd
    {ι B V : Type*} [Fintype ι] [Group B] [AddCommGroup V]
    {B₀ : ι → Type*} [∀ i, Group (B₀ i)]
    (p : ∀ i, B₀ i →* B) (hc : Pairwise fun i j ↦ ∀ x y, Commute (p i x) (p j y))
    (ℓ : B →* Multiplicative V) (b : ∀ i, B₀ i) :
    (ℓ (MonoidHom.noncommPiCoprod p hc b)).toAdd = ∑ i, (ℓ (p i (b i))).toAdd := by
  let f (i : ι) := p i (b i)
  let h : ((Finset.univ : Finset ι) : Set ι).Pairwise (Commute on f) :=
    fun i _ j _ hij ↦ hc hij _ _
  have hm := Finset.map_noncommProd Finset.univ f h ℓ
  change (ℓ (Finset.univ.noncommProd f h)).toAdd = _
  rw [hm, Finset.noncommProd_eq_prod]
  exact toAdd_prod _ _

/-- The compact Cartan retractions commute with a factor homomorphism
when its compact restriction is prescribed and the source retraction
kernel is connected.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem compactCartanRetraction_comp_eq_of_connected_ker
    {B B₀ M M₀ : Type*} [Group B] [Group B₀] [Group M] [Group M₀]
    [TopologicalSpace B] [TopologicalSpace B₀] [TopologicalSpace M] [DiscreteTopology M]
    (m : B →* M) (m₀ : B₀ →* M₀) [ConnectedSpace m₀.ker]
    (i₀ : M₀ →* B₀) (hret : m₀.comp i₀ = MonoidHom.id M₀)
    (p : B₀ →* B) (hp : Continuous p) (hm : Continuous m)
    (pM : M₀ →* M) (hM : (m.comp p).comp i₀ = pM) :
    m.comp p = pM.comp m₀ := by
  let f := m.comp p
  have hker (x : m₀.ker) : f x = 1 := by
    let g := f.comp m₀.ker.subtype
    have hg : Continuous g := (hm.comp hp).comp continuous_subtype_val
    exact (TotallyDisconnectedSpace.eq_of_continuous g hg x 1).trans (map_one g)
  ext b
  let s : m₀.ker := ⟨b * (i₀ (m₀ b))⁻¹, by
    change m₀ (b * (i₀ (m₀ b))⁻¹) = 1
    rw [map_mul, map_inv, show m₀ (i₀ (m₀ b)) = m₀ b from DFunLike.congr_fun hret _, mul_inv_cancel]⟩
  have hb : (s : B₀) * i₀ (m₀ b) = b := by simp [s]
  change f b = pM (m₀ b)
  calc
    f b = f ((s : B₀) * i₀ (m₀ b)) := congrArg f hb.symm
    _ = f (i₀ (m₀ b)) := by rw [map_mul, hker, one_mul]
    _ = pM (m₀ b) := DFunLike.congr_fun hM (m₀ b)

end Langlands.RealCoveringGroups
