import LanglandsLean.AlgebraicGroups.RootData.CartanRootPairingTransport

/-!
# Original Cartan root pairings under Lie isomorphism

Home node: root_data.lie_equiv_cartan_roots.
The original Cartan map, root spaces and coroots are retained across the
canonical equivalence between an original ideal and its original image.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Module LieAlgebra LieModule

namespace Langlands.RootData

variable {F L₁ L₂ : Type*} [Field F] [CharZero F]
  [LieRing L₁] [LieAlgebra F L₁] [FiniteDimensional F L₁] [IsKilling F L₁]
  [LieRing L₂] [LieAlgebra F L₂] [FiniteDimensional F L₂] [IsKilling F L₂]

/-- An original Lie isomorphism preserves the Cartan property.

Blueprint: root_data.lie_equiv_cartan_roots
-/
theorem isCartanSubalgebra_map_of_lieEquiv
    (a : LieSubalgebra F L₁) [a.IsCartanSubalgebra] (c : L₁ ≃ₗ⁅F⁆ L₂) :
    (a.map c.toLieHom).IsCartanSubalgebra := by
  let b := a.map c.toLieHom
  let e := a.equivMapOfInjective (f := c.toLieHom) c.injective
  refine ⟨(Equiv.lieModule_isNilpotent_iff e e.toLinearEquiv
    (fun X Y ↦ (e.map_lie X Y).symm)).mp
      (inferInstance : LieRing.IsNilpotent a), le_antisymm ?_ b.le_normalizer⟩
  intro X hX
  have hpre : c.symm X ∈ a.normalizer := by
    apply (a.mem_normalizer_iff _).mpr
    intro Y hY
    have hY' : c Y ∈ b := ⟨Y, hY, rfl⟩
    obtain ⟨Z, hZ, h⟩ := (b.mem_normalizer_iff X).mp hX (c Y) hY'
    change c Z = ⁅X, c Y⁆ at h
    have h' : c Z = c ⁅c.symm X, Y⁆ := by
      rw [c.map_lie, c.apply_symm_apply]
      exact h
    exact c.injective h' ▸ hZ
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hpre
  exact ⟨c.symm X, hpre, c.apply_symm_apply _⟩

/-- An original Lie isomorphism preserves splitting of a prescribed Cartan.

Blueprint: root_data.lie_equiv_cartan_roots
-/
theorem isTriangularizable_map_of_lieEquiv
    (a : LieSubalgebra F L₁) [IsTriangularizable F a L₁] (c : L₁ ≃ₗ⁅F⁆ L₂) :
    IsTriangularizable F (a.map c.toLieHom) L₂ := by
  let b := a.map c.toLieHom
  let e := a.equivMapOfInjective (f := c.toLieHom) c.injective
  constructor
  intro H
  let U : a := e.symm H
  let f₀ := LieModule.toEnd F a L₁ U
  let f₁ := LieModule.toEnd F b L₂ H
  have hHU : c (U : L₁) = (H : L₂) :=
    congrArg Subtype.val (e.apply_symm_apply H)
  have hstep (μ : F) (X : L₁) :
      c ((f₀ - μ • (1 : Module.End F L₁)) X) =
        (f₁ - μ • (1 : Module.End F L₂)) (c X) := by
    change c (⁅(U : L₁), X⁆ - μ • X) = ⁅(H : L₂), c X⁆ - μ • c X
    rw [map_sub, map_smul, c.map_lie, hHU]
  have hpow (μ : F) (n : ℕ) (X : L₁) :
      c (((f₀ - μ • (1 : Module.End F L₁)) ^ n) X) =
        ((f₁ - μ • (1 : Module.End F L₂)) ^ n) (c X) := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hstep, hn]
  have hmax (μ : F) : (f₀.maxGenEigenspace μ).map c.toLinearMap = f₁.maxGenEigenspace μ := by
    ext Y
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace f₀ μ X).mp hX
      apply (Module.End.mem_maxGenEigenspace f₁ μ (c X)).mpr
      exact ⟨n, (hpow μ n X).symm.trans (by rw [hn, map_zero])⟩
    · intro hY
      obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace f₁ μ Y).mp hY
      refine ⟨c.symm Y, (Module.End.mem_maxGenEigenspace f₀ μ (c.symm Y)).mpr ?_,
        c.apply_symm_apply Y⟩
      refine ⟨n, c.injective ?_⟩
      change c (((f₀ - μ • (1 : Module.End F L₁)) ^ n) (c.symm Y)) = c 0
      rw [hpow, c.apply_symm_apply, hn, map_zero]
  have htop : (⨆ μ, f₁.maxGenEigenspace μ) = (⊤ : Submodule F L₂) := by
    calc
      (⨆ μ, f₁.maxGenEigenspace μ) =
          (⨆ μ, f₀.maxGenEigenspace μ).map c.toLinearMap := by
        rw [Submodule.map_iSup]
        simp_rw [hmax]
      _ = (⊤ : Submodule F L₁).map c.toLinearMap := by
        rw [IsTriangularizable.maxGenEigenspace_eq_top U]
      _ = ⊤ := by
        rw [Submodule.map_top]
        exact LinearMap.range_eq_top.mpr c.surjective
  exact htop

private theorem transported_cartan_root
    (a : LieSubalgebra F L₁) [a.IsCartanSubalgebra] [IsTriangularizable F a L₁]
    (b : LieSubalgebra F L₂) [b.IsCartanSubalgebra] [IsTriangularizable F b L₂]
    (c : L₁ ≃ₗ⁅F⁆ L₂) (hmap : a.map c.toLieHom = b) (α : a.root) :
    ∃ β : b.root,
      (∀ H : a, β.1 (c.ofSubalgebras a b hmap H) = α.1 H) ∧
      ((IsKilling.coroot β.1 : b) : L₂) = c ((IsKilling.coroot α.1 : a) : L₁) := by
  classical
  let e := c.ofSubalgebras a b hmap
  let χ : b → F := fun H ↦ α.1 (e.symm H)
  obtain ⟨H, X, Y, ht, hX, hY⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (a.isNonZero_coe_root α)
  have hmem (μ : a → F) (Z : L₁) (hZ : Z ∈ rootSpace a μ) :
      c Z ∈ rootSpace b (fun H ↦ μ (e.symm H)) := by
    apply weightSpace_le_genWeightSpace L₂ _
    apply (mem_weightSpace _ _).mpr
    intro H
    obtain ⟨U, rfl⟩ := e.surjective H
    change ⁅c (U : L₁), c Z⁆ = μ (e.symm (e U)) • c Z
    have hv := IsKilling.lie_eq_smul_of_mem_rootSpace hZ U
    change ⁅(U : L₁), Z⁆ = μ U • Z at hv
    rw [e.symm_apply_apply, ← c.map_lie, hv, map_smul]
  have hX' : c X ∈ rootSpace b χ := hmem _ X hX
  have hY' : c Y ∈ rootSpace b (-χ) := by
    have hneg : (fun U : b ↦ (-(α.1 : a → F)) (e.symm U)) = -χ := by
      funext U
      rfl
    exact hneg ▸ hmem (-(α.1 : a → F)) Y hY
  have hXne : c X ≠ 0 := fun h ↦ ht.e_ne_zero (c.injective (h.trans c.map_zero.symm))
  let w : Weight F b L₂ := ⟨χ, fun h ↦ hXne (by simpa only [h, LieSubmodule.mem_bot] using hX')⟩
  have hw : w.IsNonZero := by
    intro h
    apply a.isNonZero_coe_root α
    funext U
    have hz := congrFun h (e U)
    simpa only [w, Weight.coe_weight_mk, χ, e.symm_apply_apply, Pi.zero_apply] using hz
  let β : b.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have ht' : IsSl2Triple (c H) (c X) (c Y) := by
    refine ⟨fun hz ↦ ht.h_ne_zero (c.injective (hz.trans c.map_zero.symm)), ?_, ?_, ?_⟩
    · rw [← c.map_lie, ht.lie_e_f]
    · rw [← c.map_lie, ht.lie_h_e_nsmul, map_nsmul]
    · rw [← c.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]
  refine ⟨β, fun U ↦ congrArg (fun W : a ↦ α.1 W) (e.symm_apply_apply U), ?_⟩
  exact (ht'.h_eq_coroot hw hX' hY').symm.trans
    (congrArg c (ht.h_eq_coroot (a.isNonZero_coe_root α) hX hY))

/-- An original Lie isomorphism transports original Cartan root pairings,
coroots, root spaces and canonical root lengths.

Blueprint: root_data.lie_equiv_cartan_roots
-/
theorem exists_rootPairingEquiv_of_lieEquiv
    (a : LieSubalgebra F L₁) [a.IsCartanSubalgebra] [IsTriangularizable F a L₁]
    (b : LieSubalgebra F L₂) [b.IsCartanSubalgebra] [IsTriangularizable F b L₂]
    (c : L₁ ≃ₗ⁅F⁆ L₂) (hmap : a.map c.toLieHom = b) :
    ∃ E : (IsKilling.rootSystem a).Equiv (IsKilling.rootSystem b),
      (∀ α : a.root, ((IsKilling.coroot (E.indexEquiv α).1 : b) : L₂) =
        c ((IsKilling.coroot α.1 : a) : L₁)) ∧
      (∀ α : a.root, ∀ X : L₁,
        c X ∈ rootSpace b ((E.indexEquiv α).1 : b → F) ↔
          X ∈ rootSpace a (α.1 : a → F)) ∧
      ∀ α : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
        ((IsKilling.rootSystem b).posRootForm ℤ).rootLength (E.indexEquiv α) := by
  classical
  let e := c.ofSubalgebras a b hmap
  choose f hval hcor using transported_cartan_root a b c hmap
  have hinj : Function.Injective f := by
    intro α β h
    apply Subtype.ext
    apply Weight.ext
    intro H
    rw [← hval α H, h, hval]
  have hsurj : Function.Surjective f := by
    intro β
    obtain ⟨X, hX, hXne⟩ := β.1.exists_ne_zero
    let χ : a → F := fun H ↦ β.1 (e H)
    have hpre : c.symm X ∈ rootSpace a χ := by
      apply weightSpace_le_genWeightSpace L₁ _
      apply (mem_weightSpace _ _).mpr
      intro H
      apply c.injective
      change c ⁅(H : L₁), c.symm X⁆ = c (χ H • c.symm X)
      rw [c.map_lie, map_smul, c.apply_symm_apply]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hX (e H)
    have hpreNe : c.symm X ≠ 0 := fun h ↦ hXne
      (c.symm.injective (h.trans c.symm.map_zero.symm))
    let w : Weight F a L₁ := ⟨χ, fun h ↦ hpreNe
      (by simpa only [h, LieSubmodule.mem_bot] using hpre)⟩
    have hw : w.IsNonZero := by
      intro h
      apply b.isNonZero_coe_root β
      funext H
      obtain ⟨U, rfl⟩ := e.surjective H
      exact congrFun h U
    let α : a.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    refine ⟨α, Subtype.ext (Weight.ext fun H ↦ ?_)⟩
    obtain ⟨U, rfl⟩ := e.surjective H
    exact hval α U
  let fE := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hspace (α : a.root) (X : L₁) :
      c X ∈ rootSpace b ((fE α).1 : b → F) ↔ X ∈ rootSpace a (α.1 : a → F) := by
    constructor
    · intro hX
      apply weightSpace_le_genWeightSpace L₁ _
      apply (mem_weightSpace _ _).mpr
      intro H
      apply c.injective
      change c ⁅(H : L₁), X⁆ = c (α.1 H • X)
      rw [c.map_lie, map_smul, ← hval α H]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hX (e H)
    · intro hX
      apply weightSpace_le_genWeightSpace L₂ _
      apply (mem_weightSpace _ _).mpr
      intro H
      obtain ⟨U, rfl⟩ := e.surjective H
      change ⁅c (U : L₁), c X⁆ = (f α).1 (e U) • c X
      have hv := IsKilling.lie_eq_smul_of_mem_rootSpace hX U
      change ⁅(U : L₁), X⁆ = α.1 U • X at hv
      rw [← c.map_lie, hval, hv, map_smul]
  have hcor' (α : a.root) : e (IsKilling.coroot α.1) = IsKilling.coroot (fE α).1 :=
    Subtype.ext (hcor α).symm
  let E : (IsKilling.rootSystem a).Equiv (IsKilling.rootSystem b) :=
    { weightMap := e.toLinearEquiv.symm.dualMap.toLinearMap
      coweightMap := e.toLinearEquiv.symm.toLinearMap
      indexEquiv := fE
      weight_coweight_transpose := by ext H μ; rfl
      root_weightMap := by
        funext α
        ext H
        change α.1 (e.symm H) = (f α).1 H
        have hv : (f α).1 (e (e.symm H)) = α.1 (e.symm H) := hval α (e.symm H)
        rw [e.apply_symm_apply] at hv
        exact hv.symm
      coroot_coweightMap := by
        funext β
        change e.symm (IsKilling.coroot β.1) = IsKilling.coroot (fE.symm β).1
        apply e.injective
        change e (e.symm (IsKilling.coroot β.1)) = e (IsKilling.coroot (fE.symm β).1)
        rw [e.apply_symm_apply, hcor', fE.apply_symm_apply]
      bijective_weightMap := e.toLinearEquiv.symm.dualMap.bijective
      bijective_coweightMap := e.toLinearEquiv.symm.bijective }
  refine ⟨E, hcor, hspace, ?_⟩
  intro α
  let P := IsKilling.rootSystem a
  let Q := IsKilling.rootSystem b
  have hpair (u v : a.root) : P.pairingIn ℤ u v = Q.pairingIn ℤ (fE u) (fE v) := by
    apply FaithfulSMul.algebraMap_injective ℤ F
    rw [P.algebraMap_pairingIn ℤ u v, Q.algebraMap_pairingIn ℤ (fE u) (fE v)]
    change u.1 (IsKilling.coroot v.1) = (fE u).1 (IsKilling.coroot (fE v).1)
    rw [← hcor' v]
    exact (hval u (IsKilling.coroot v.1)).symm
  change (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ α) (P.rootSpanMem ℤ α) =
    (Q.posRootForm ℤ).posForm (Q.rootSpanMem ℤ (fE α)) (Q.rootSpanMem ℤ (fE α))
  rw [P.posRootForm_posForm_apply_apply, Q.posRootForm_posForm_apply_apply]
  simp only [RootPairing.coroot'In_rootSpanMem_eq_pairingIn]
  exact Fintype.sum_equiv fE _ _ (fun β ↦ by rw [hpair])

end Langlands.RootData
