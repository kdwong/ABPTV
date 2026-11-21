import LanglandsLean.AlgebraicGroups.RootData.ClassicalRootDatumCoordinates
import Mathlib.LinearAlgebra.RootSystem.Hom
import Mathlib.LinearAlgebra.RootSystem.Finite.G2

/-!
# Recognizing type C from the classical coordinate roots

An equivalence of weight spaces carrying the root set onto the standard
type C root set also carries the coroot pairing. The standard base then
transports to the given root system.
-/

noncomputable section

open Module Set

namespace Langlands.RootData

/-- A root system with the standard type C root set has a base of type C
whose ordered simple roots have the usual coordinates in the given basis.

Blueprint: root_data.recognize_type_c_root_set
-/
theorem exists_based_hasCartanType_C_of_rootSetC
    {ι V N : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ V N) [P.IsRootSystem] [P.IsCrystallographic]
    {n : ℕ} (e : Basis (Fin n) ℝ V) (he : range P.root = rootSetC e) :
    IsEmpty P.EmbeddedG2 ∧ ∃ (b : P.Base) (s : b.support ≃ Fin n),
      (∀ i j, b.cartanMatrix i j = CartanMatrix.C n (s i) (s j)) ∧
      ∀ i : b.support, P.root i =
        if ((s i : Fin n) : ℕ) + 1 < n then e (s i) - e (Order.succ (s i))
          else e (s i) + e (s i) := by
  classical
  let Q := TauCeti.DynkinType.typeCSimplyConnectedRootDatum n
  let hQ := TauCeti.DynkinType.toLinearMap_typeCSimplyConnectedRootDatum (n := n)
  let Q' := TauCeti.rootPairingBaseChange ℝ Q hQ
  obtain ⟨e', he', hsimple⟩ := exists_based_rootSetC_typeC_coordinateBaseChange n
  let f := e.equiv e' (Equiv.refl (Fin n))
  have hf : f '' range P.root = range Q'.root := by
    rw [he, show range Q'.root = rootSetC e' from he']
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩
      · exact Or.inl ⟨i, ε, hε, by simp [f]⟩
      · exact Or.inr ⟨i, j, hij, ε, η, hε, hη, by simp [f]⟩
    · rintro (⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩)
      · exact ⟨(2 * ε) • e i, Or.inl ⟨i, ε, hε, rfl⟩, by simp [f]⟩
      · exact ⟨ε • e i + η • e j, Or.inr ⟨i, j, hij, ε, η, hε, hη, rfl⟩, by simp [f]⟩
  let ef := f.toEquiv.subtypeEquiv (p := fun x ↦ x ∈ range P.root)
    (q := fun x ↦ x ∈ range Q'.root) (fun x ↦ by
      change x ∈ range P.root ↔ f x ∈ range Q'.root
      rw [← hf]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ f.injective hxy ▸ hy⟩)
  let ep := Equiv.ofInjective P.root P.root.injective
  let eq := Equiv.ofInjective Q'.root Q'.root.injective
  let ei := ep.trans (ef.trans eq.symm)
  have hei (i : ι) : f (P.root i) = Q'.root (ei i) := by
    exact (congrArg Subtype.val (eq.apply_symm_apply (ef (ep i)))).symm
  let b := TauCeti.DynkinType.typeCSimplyConnectedBase n
  have hb₀ := TauCeti.DynkinType.hasCartanType_typeCSimplyConnectedRootDatum n
  let : Q'.IsRootSystem := isRootSystem_coordinateBaseChange_of_card_support ℝ Q hQ b
    (hb₀.card_support.trans (by simp [TauCeti.DynkinType.rank]))
  let E := RootPairing.Equiv.mk' P Q' f ei hei
  have hG2 : IsEmpty P.EmbeddedG2 := by
    refine ⟨fun S ↦ ?_⟩
    let i := S.long
    let j := S.short
    have hpair := congrArg (fun g : Module.Dual ℝ V ↦ g (P.root i))
      (RootPairing.Hom.weight_coweight_transpose_apply P Q' (Q'.coroot (ei j)) E.toHom)
    change Q'.toLinearMap (E.weightMap (P.root i)) (Q'.coroot (E.indexEquiv j)) =
      P.toLinearMap (P.root i) (E.coweightMap (Q'.coroot (E.indexEquiv j))) at hpair
    rw [RootPairing.Hom.root_weightMap_apply, RootPairing.Hom.coroot_coweightMap_apply,
      E.indexEquiv.symm_apply_apply, RootPairing.root_coroot_eq_pairing,
      RootPairing.root_coroot_eq_pairing] at hpair
    change Q'.pairing (ei i) (ei j) = P.pairing i j at hpair
    rw [TauCeti.pairing_rootPairingBaseChange, ← P.algebraMap_pairingIn ℤ i j,
      S.pairingIn_long_short] at hpair
    have hq := FaithfulSMul.algebraMap_injective ℤ ℝ hpair
    have hle := TauCeti.DynkinType.abs_pairing_typeCSimplyConnectedRootDatum_le_two (ei i) (ei j)
    change |Q.pairing (ei i) (ei j)| ≤ 2 at hle
    rw [hq] at hle
    norm_num at hle
  let b' := TauCeti.rootPairingBaseChangeBase ℝ Q hQ b
  let E' := E.symm P Q'
  let B := b'.map E'
  have hmem (i : Fin (2 * n ^ 2)) : i ∈ b'.support ↔ (i : ℕ) < n := by
    simpa only [b', b, TauCeti.support_rootPairingBaseChangeBase] using
      (TauCeti.DynkinType.mem_support_typeCSimplyConnectedBase (k := i))
  let r : b'.support ≃ Fin n :=
    { toFun := fun i ↦ ⟨i.val.val, (hmem i).mp i.property⟩
      invFun := fun i ↦ ⟨TauCeti.DynkinType.typeCSimpleIndex n i, (hmem _).mpr (by simp)⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by simp))
      right_inv := fun i ↦ Fin.ext (by simp) }
  let s : B.support ≃ Fin n := (b'.supportMapEquiv E').symm.trans r
  refine ⟨hG2, B, s, ?_, ?_⟩
  · intro i j
    let i' := (b'.supportMapEquiv E').symm i
    let j' := (b'.supportMapEquiv E').symm j
    have hi : i'.val = TauCeti.DynkinType.typeCSimpleIndex n (s i) := by
      exact congrArg Subtype.val (r.symm_apply_apply i').symm
    have hj : j'.val = TauCeti.DynkinType.typeCSimpleIndex n (s j) := by
      exact congrArg Subtype.val (r.symm_apply_apply j').symm
    have hcart : b'.cartanMatrix i' j' = CartanMatrix.C n (s i) (s j) := by
      apply FaithfulSMul.algebraMap_injective ℤ ℝ
      rw [RootPairing.Base.cartanMatrix, b'.algebraMap_cartanMatrixIn_apply ℤ,
        TauCeti.pairing_rootPairingBaseChange,
        hi, hj, TauCeti.DynkinType.pairing_typeCSimpleIndex]
    change (b'.map E').cartanMatrix i j = _
    rw [b'.map_equiv_cartanMatrix E', Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hcart
  · intro i
    let i' := (b'.supportMapEquiv E').symm i
    have hi : i'.val = TauCeti.DynkinType.typeCSimpleIndex n (s i) := by
      exact congrArg Subtype.val (r.symm_apply_apply i').symm
    apply f.injective
    have hei' : ei i = i'.val := by
      have he'' := congrArg Subtype.val ((b'.supportMapEquiv E').apply_symm_apply i)
      change ei.symm i'.val = i.val at he''
      rw [← he'', ei.apply_symm_apply]
    rw [hei i, hei', hi, hsimple]
    split_ifs <;> simp [f]

/-- A root system with the standard type C root set has a base of type C.

Blueprint: root_data.recognize_type_c_root_set
-/
theorem exists_hasCartanType_C_of_rootSetC
    {ι V N : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ V N) [P.IsRootSystem] [P.IsCrystallographic]
    {n : ℕ} (e : Basis (Fin n) ℝ V) (he : range P.root = rootSetC e) :
    ∃ b : P.Base, TauCeti.HasCartanType P b (.C n) := by
  obtain ⟨_, b, s, hs, _⟩ := exists_based_hasCartanType_C_of_rootSetC P e he
  exact ⟨b, ⟨s, hs⟩⟩

end Langlands.RootData
