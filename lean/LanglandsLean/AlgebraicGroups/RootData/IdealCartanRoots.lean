import LanglandsLean.AlgebraicGroups.RootData.LieRootSystem
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanIdealDecomposition

/-!
# Original roots and coroots under complementary-ideal inclusion

Home node: root_data.ideal_cartan_roots.
All Cartans are intersections with the prescribed original Cartan.
The root spaces and coroots are compared through the original inclusion.
Draft: verification is deferred until the complete proof is written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module LieAlgebra LieModule
open scoped Classical

namespace Langlands.RootData

variable {F L : Type*} [Field F] [CharZero F] [LieRing L]
  [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsSemisimple F L]
  [IsKilling F L]
  (b : LieSubalgebra F L) [b.IsCartanSubalgebra] [IsTriangularizable F b L]
  (I J : LieIdeal F L) (hIJ : IsCompl I.toSubmodule J.toSubmodule)
  [IsKilling F I]

/-- The roots of the Cartan in an original ideal extend to actual ambient
roots, with unchanged root spaces and canonical Lie coroots under inclusion.

Blueprint: root_data.ideal_cartan_roots
-/
theorem exists_rootEmbedding_of_complementary_ideal :
    let bI := b.comap I.incl
    let : bI.IsCartanSubalgebra :=
      Langlands.RealCoveringGroups.isCartanSubalgebra_comap_of_complementary_ideal b I J hIJ
    let : IsTriangularizable F bI I := isTriangularizable_comap_ideal b I
    ∃ (π : b →ₗ[F] bI) (r : bI.root ↪ b.root),
      (∀ H : bI, π ⟨H.1.1, H.2⟩ = H) ∧
      (∀ (α : bI.root) (H : b), (r α).1 H = α.1 (π H)) ∧
      (∀ α : bI.root, (rootSpace b ((r α).1 : b → F) : Set L) =
        ((↑) : I → L) '' (rootSpace bI (α.1 : bI → F) : Set I)) ∧
      ∀ α : bI.root,
        ((IsKilling.coroot (r α).1 : b) : L) =
          (((IsKilling.coroot α.1 : bI) : I) : L) := by
  classical
  dsimp only
  let bI := b.comap I.incl
  let : bI.IsCartanSubalgebra :=
    Langlands.RealCoveringGroups.isCartanSubalgebra_comap_of_complementary_ideal b I J hIJ
  let : IsTriangularizable F bI I := isTriangularizable_comap_ideal b I
  obtain ⟨e, _, he⟩ :=
    Langlands.RealCoveringGroups.exists_lieEquiv_prod_of_isCompl_ideals I J hIJ
  let p := (LieHom.fst F I J).comp e.symm.toLieHom
  let q := (LieHom.snd F I J).comp e.symm.toLieHom
  have hpI (X : I) : p (X : L) = X := by
    have heI : e (X, 0) = (X : L) := by simp [he]
    change (e.symm (X : L)).1 = X
    rw [← heI, e.symm_apply_apply]
  have hpJ (X : J) : p (X : L) = 0 := by
    have heJ : e (0, X) = (X : L) := by simp [he]
    change (e.symm (X : L)).1 = 0
    rw [← heJ, e.symm_apply_apply]
  have hsum (X : L) : (p X : L) + (q X : L) = X := by
    change ((e.symm X).1 : L) + ((e.symm X).2 : L) = X
    rw [← he, e.apply_symm_apply]
  have hp (H : b) : (p (H : L) : L) ∈ b := by
    obtain ⟨Y, hY, Z, _, hH⟩ :=
      Langlands.RealCoveringGroups.exists_mem_cartan_ideals_add b I J hIJ H H.property
    have hpH : p (H : L) = Y := by
      calc
        p (H : L) = p ((Y : L) + (Z : L)) := congrArg p hH
        _ = p (Y : L) + p (Z : L) := p.map_add (Y : L) (Z : L)
        _ = Y := by rw [hpI, hpJ, add_zero]
    rw [hpH]
    exact hY
  let π : b →ₗ[F] bI :=
    { toFun := fun H ↦ ⟨p (H : L), hp H⟩
      map_add' := fun H K ↦ Subtype.ext (p.map_add (H : L) (K : L))
      map_smul' := fun a H ↦ Subtype.ext (p.map_smul a (H : L)) }
  have hπ (H : bI) : π ⟨H.1.1, H.2⟩ = H := Subtype.ext (hpI H.1)
  have hcomm (X : I) (Y : J) : ⁅(Y : L), (X : L)⁆ = 0 := by
    apply hIJ.disjoint.le_bot
    exact ⟨I.lie_mem X.property,
      lie_mem_left F L J Y X Y.property⟩
  have hmem (χ : bI → F) (X : I) :
      X ∈ rootSpace bI χ ↔ (X : L) ∈ rootSpace b (fun H ↦ χ (π H)) := by
    rw [mem_lieRootSpace_iff bI χ X, mem_lieRootSpace_iff b _ (X : L)]
    constructor
    · intro hX H
      have hi := congrArg (fun Y : I ↦ (Y : L)) (hX (π H))
      change ⁅(p (H : L) : L), (X : L)⁆ = χ (π H) • (X : L) at hi
      rw [← hsum (H : L), add_lie, hcomm, add_zero]
      exact hi
    · intro hX H
      apply Subtype.ext
      change ⁅((H : I) : L), (X : L)⁆ = χ H • (X : L)
      simpa only [hπ] using hX (⟨H.1.1, H.2⟩ : b)
  have hroot (α : bI.root) :
      ∃ β : b.root, ∀ H : b, β.1 H = α.1 (π H) := by
    have hn : genWeightSpace L (fun H : b ↦ α.1 (π H)) ≠ ⊥ := by
      obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
      intro hz
      have hX' := (hmem (α.1 : bI → F) X).mp hX
      change (X : L) ∈ genWeightSpace L (fun H : b ↦ α.1 (π H)) at hX'
      rw [hz] at hX'
      exact hXne (Subtype.ext hX')
    let β : Weight F b L := ⟨fun H ↦ α.1 (π H), hn⟩
    have hβ : β.IsNonZero := by
      intro hz
      apply bI.isNonZero_coe_root α
      funext H
      have h := congrFun hz (⟨H.1.1, H.2⟩ : b)
      simpa only [β, Weight.coe_weight_mk, hπ, Pi.zero_apply] using h
    exact ⟨⟨β, by simpa only [LieSubalgebra.root, Finset.mem_filter,
      Finset.mem_univ, true_and] using hβ⟩, fun _ ↦ rfl⟩
  choose r hr using hroot
  have hinj : Function.Injective r := by
    intro α β hαβ
    apply Subtype.ext
    apply Weight.ext
    intro H
    have h := congrArg (fun γ : b.root ↦ γ.1 (⟨H.1.1, H.2⟩ : b)) hαβ
    simpa only [hr, hπ] using h
  refine ⟨π, ⟨r, hinj⟩, hπ, hr, ?_, ?_⟩
  · intro α
    ext X
    constructor
    · intro hX
      obtain ⟨Y, hY, hYne⟩ := α.1.exists_ne_zero
      have hY' : (Y : L) ∈ rootSpace b ((r α).1 : b → F) := by
        simpa only [show ((r α).1 : b → F) = fun H ↦ α.1 (π H) by
          funext H; exact hr α H] using (hmem (α.1 : bI → F) Y).mp hY
      have hYL : (Y : L) ≠ 0 := fun h ↦ hYne (Subtype.ext h)
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨(Y : L), hY'⟩
        (fun hz ↦ hYL (congrArg
          (fun Z : rootSpace b ((r α).1 : b → F) ↦ (Z : L)) hz))).mp
          (IsKilling.finrank_rootSpace_eq_one (r α).1 (b.isNonZero_coe_root (r α)))
            (⟨X, hX⟩ : rootSpace b ((r α).1 : b → F))
      refine ⟨c • Y, (rootSpace bI (α.1 : bI → F)).smul_mem c hY, ?_⟩
      exact congrArg (fun Z : rootSpace b ((r α).1 : b → F) ↦ (Z : L)) hc
    · rintro ⟨Y, hY, rfl⟩
      change (Y : L) ∈ rootSpace b ((r α).1 : b → F)
      rw [show ((r α).1 : b → F) = fun H ↦ α.1 (π H) by
        funext H; exact hr α H]
      exact (hmem (α.1 : bI → F) Y).mp hY
  · intro α
    obtain ⟨H, X, Y, ht, hX, hY⟩ :=
      IsKilling.exists_isSl2Triple_of_weight_isNonZero (bI.isNonZero_coe_root α)
    have ht' : IsSl2Triple (H : L) (X : L) (Y : L) := by
      refine ⟨fun hz ↦ ht.h_ne_zero (Subtype.ext hz), ?_, ?_, ?_⟩
      · exact congrArg (fun Z : I ↦ (Z : L)) ht.lie_e_f
      · exact congrArg (fun Z : I ↦ (Z : L)) ht.lie_h_e_nsmul
      · exact congrArg (fun Z : I ↦ (Z : L)) ht.lie_h_f_nsmul
    have hX' : (X : L) ∈ rootSpace b ((r α).1 : b → F) := by
      simpa only [show ((r α).1 : b → F) = fun K ↦ α.1 (π K) by
        funext K; exact hr α K] using (hmem (α.1 : bI → F) X).mp hX
    have hY' : (Y : L) ∈ rootSpace b (-((r α).1 : b → F)) := by
      rw [show (-((r α).1 : b → F)) = fun K ↦ (-α.1) (π K) by
        funext K
        change -(r α).1 K = -(α.1 (π K))
        exact congrArg Neg.neg (hr α K)]
      exact (hmem (-α.1 : bI → F) Y).mp hY
    have hcor := ht'.h_eq_coroot (b.isNonZero_coe_root (r α)) hX' hY'
    have hcorI := ht.h_eq_coroot (bI.isNonZero_coe_root α) hX hY
    exact hcor.symm.trans (congrArg (fun Z : I ↦ (Z : L)) hcorI)

end Langlands.RootData
