module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Adams, Jean-Philippe Bernardy,
   Lorenzo Perticone, Jeremy Pope, "A Graded Modal Type Theory for Pulse Schedules",
   arXiv:2510.03130, https://arxiv.org/abs/2510.03130. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03130.CtxUnitCompat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Derivation Coherence for Denotational Semantics

This module proves that the denotational interpretation `interpDeriv` is independent of the choice
of typing derivation (`interpDeriv_coherence`). Using `Deriv.nonUnit_grade_unique` from
`UnitGrade.lean` and the canonical context compatibility isomorphism `ctxUnitCompatIso` from
`CtxUnitCompat.lean`, we prove `interpDeriv_coherence_general` by strong induction on the sum of
derivation sizes and specialize to identical contexts to obtain `interpDeriv_coherence`.

## Main results

- `interpDeriv_coherence_general`: coherence of `interpDeriv` across `CtxUnitRel`-related contexts.
- `interpDeriv_coherence`: derivation independence `interpDeriv M D₁ = interpDeriv M D₂`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

/-! ### Helper identities for unit-like scrutinees in `letPair` and `letBox` -/

private lemma unitLike_shift_pair_δ (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {s : Term chip} {A B : Ty chip} (d : ℤ)
    (Ds : Deriv chip Γ s (.tensor A B)) (hAB : IsUnitLike (.tensor A B))
    (hShU : ∀ e ∈ shiftCtx d Γ, IsUnitLike e.2.2) :
    (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interpDeriv M Ds) ≫
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B) =
      (ctxUnitIso M (shiftCtx d Γ) hShU).hom ≫
      (λ_ (𝟙_ M.Obj)).inv ≫
      ((Functor.LaxMonoidal.ε (M.act d) ≫
          (M.act d).map (unitIso M A (isUnitLike_tensor_iff.mp hAB).1).inv) ⊗ₘ
        (Functor.LaxMonoidal.ε (M.act d) ≫
          (M.act d).map (unitIso M B (isUnitLike_tensor_iff.mp hAB).2).inv)) := by
  have hA := (isUnitLike_tensor_iff.mp hAB).1
  have hB := (isUnitLike_tensor_iff.mp hAB).2
  rw [unitLike_interpDeriv M Ds hAB, unitIso_tensor_inv, (M.act d).map_comp, (M.act d).map_comp]
  have hεμ : (λ_ (𝟙_ M.Obj)).inv ≫
      (Functor.LaxMonoidal.ε (M.act d) ⊗ₘ Functor.LaxMonoidal.ε (M.act d)) =
      Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (λ_ (𝟙_ M.Obj)).inv ≫
      Functor.OplaxMonoidal.δ (M.act d) (𝟙_ M.Obj) (𝟙_ M.Obj) := by
    apply (cancel_mono (Functor.LaxMonoidal.μ (M.act d) (𝟙_ M.Obj) (𝟙_ M.Obj) ≫
      (M.act d).map (λ_ (𝟙_ M.Obj)).hom ≫ Functor.OplaxMonoidal.η (M.act d))).mp
    rw [Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (Functor.OplaxMonoidal.δ _ _ _), Functor.Monoidal.δ_μ, Category.id_comp,
      ← Category.assoc ((M.act d).map (λ_ _).inv), ← (M.act d).map_comp, Iso.inv_hom_id,
      (M.act d).map_id, Category.id_comp, Functor.Monoidal.ε_η,
      monoidal_μ_leftUnitor_η (M.act d), ← Category.assoc (_ ⊗ₘ _),
      tensorHom_comp_tensorHom, Functor.Monoidal.ε_η, id_tensorHom_id, Category.id_comp,
      Iso.inv_hom_id]
  have hSh : (ctxShiftIso M d Γ).hom ≫ (M.act d).map (ctxUnitIso M Γ (Ds.ctxUnitLike hAB)).hom =
      (ctxUnitIso M (shiftCtx d Γ) hShU).hom ≫ Functor.LaxMonoidal.ε (M.act d) := by
    rw [← ctxUnitIso_shift M d Γ (Ds.ctxUnitLike hAB), Category.assoc, Category.assoc,
      Functor.Monoidal.η_ε, Category.comp_id]
  calc (ctxShiftIso M d Γ).hom ≫
        ((M.act d).map (ctxUnitIso M Γ (Ds.ctxUnitLike hAB)).hom ≫
          (M.act d).map (λ_ (𝟙_ M.Obj)).inv ≫
          (M.act d).map ((unitIso M A hA).inv ⊗ₘ (unitIso M B hB).inv)) ≫
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B)
      = ((ctxShiftIso M d Γ).hom ≫ (M.act d).map (ctxUnitIso M Γ (Ds.ctxUnitLike hAB)).hom) ≫
        (M.act d).map (λ_ (𝟙_ M.Obj)).inv ≫
        ((M.act d).map ((unitIso M A hA).inv ⊗ₘ (unitIso M B hB).inv) ≫
          Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B)) := by
        simp only [Category.assoc]
    _ = (ctxUnitIso M (shiftCtx d Γ) hShU).hom ≫
        (Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (λ_ (𝟙_ M.Obj)).inv ≫
          Functor.OplaxMonoidal.δ (M.act d) (𝟙_ M.Obj) (𝟙_ M.Obj)) ≫
        ((M.act d).map (unitIso M A hA).inv ⊗ₘ (M.act d).map (unitIso M B hB).inv) := by
        rw [hSh, oplax_δ_natural]; simp only [Category.assoc]
    _ = (ctxUnitIso M (shiftCtx d Γ) hShU).hom ≫ (λ_ (𝟙_ M.Obj)).inv ≫
        ((Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (unitIso M A hA).inv) ⊗ₘ
          (Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (unitIso M B hB).inv)) := by
        rw [← hεμ, Category.assoc, tensorHom_comp_tensorHom]

private lemma unitLike_shift_box_actMul (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {s : Term chip} {A : Ty chip} (d e : ℤ)
    (Ds : Deriv chip Γ s (.box d A)) (hA : IsUnitLike A)
    (hShU : ∀ entry ∈ shiftCtx (e - d) Γ, IsUnitLike entry.2.2) :
    (ctxShiftIso M (e - d) Γ).hom ≫ (M.act (e - d)).map (interpDeriv M Ds) ≫
        (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A) =
      (ctxUnitIso M (shiftCtx (e - d) Γ) hShU).hom ≫
      Functor.LaxMonoidal.ε (M.act e) ≫ (M.act e).map (unitIso M A hA).inv := by
  have hBoxA : IsUnitLike (.box d A) := isUnitLike_box_iff.mpr hA
  rw [unitLike_interpDeriv M Ds hBoxA, unitIso_box_inv, (M.act (e - d)).map_comp,
    (M.act (e - d)).map_comp]
  have hnat := (M.actMulEq (sub_add_cancel e d)).hom.naturality (unitIso M A hA).inv
  dsimp only [Functor.comp_map] at hnat
  have hSh : (ctxShiftIso M (e - d) Γ).hom ≫
        (M.act (e - d)).map (ctxUnitIso M Γ (Ds.ctxUnitLike hBoxA)).hom =
      (ctxUnitIso M (shiftCtx (e - d) Γ) hShU).hom ≫
      Functor.LaxMonoidal.ε (M.act (e - d)) := by
    rw [← ctxUnitIso_shift M (e - d) Γ (Ds.ctxUnitLike hBoxA), Category.assoc, Category.assoc,
      Functor.Monoidal.η_ε, Category.comp_id]
  calc (ctxShiftIso M (e - d) Γ).hom ≫
        ((M.act (e - d)).map (ctxUnitIso M Γ (Ds.ctxUnitLike hBoxA)).hom ≫
          (M.act (e - d)).map (Functor.LaxMonoidal.ε (M.act d)) ≫
          (M.act (e - d)).map ((M.act d).map (unitIso M A hA).inv)) ≫
        (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A)
      = ((ctxShiftIso M (e - d) Γ).hom ≫
          (M.act (e - d)).map (ctxUnitIso M Γ (Ds.ctxUnitLike hBoxA)).hom) ≫
        (M.act (e - d)).map (Functor.LaxMonoidal.ε (M.act d)) ≫
        ((M.act (e - d)).map ((M.act d).map (unitIso M A hA).inv) ≫
          (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A)) := by
        simp only [Category.assoc]
    _ = (ctxUnitIso M (shiftCtx (e - d) Γ) hShU).hom ≫
        (Functor.LaxMonoidal.ε (M.act (e - d)) ≫
          (M.act (e - d)).map (Functor.LaxMonoidal.ε (M.act d)) ≫
          (M.actMulEq (sub_add_cancel e d)).hom.app (𝟙_ M.Obj)) ≫
        (M.act e).map (unitIso M A hA).inv := by
        rw [hSh, hnat]; simp only [Category.assoc]
    _ = (ctxUnitIso M (shiftCtx (e - d) Γ) hShU).hom ≫
        Functor.LaxMonoidal.ε (M.act e) ≫ (M.act e).map (unitIso M A hA).inv := by
        rw [M.actMulEq_hom_unit (sub_add_cancel e d)]

/-! ### Generalized derivation coherence and `interpDeriv_coherence` -/

private lemma interpDeriv_coherence_aux (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ n : ℕ, ∀ {Γ₁ Γ₂ : Ctx chip} {t : Term chip} {A : Ty chip}
      (D₁ : Deriv chip Γ₁ t A) (D₂ : Deriv chip Γ₂ t A),
      D₁.size + D₂.size ≤ n →
      ∀ (hr : CtxUnitRel Γ₁ Γ₂),
      interpDeriv M D₁ = (ctxUnitCompatIso M D₁.ctxValid D₂.ctxValid hr).hom ≫ interpDeriv M D₂
  | 0, _, _, _, _, D₁, _, hsz, _ => by
    have : 1 ≤ D₁.size := by cases D₁ <;> simp
    omega
  | n + 1, _, _, _, _, D₁, D₂, hsz, hr =>
    match D₁, D₂, hsz, hr with
    | @Deriv.exchange _ Γ₁a Γ₁b x y d e A' B' _ _ D₁', D₂, hsz, hr => by
      have hp : (Γ₁a ++ (y, e, B') :: (x, d, A') :: Γ₁b).Perm
          (Γ₁a ++ (x, d, A') :: (y, e, B') :: Γ₁b) :=
        (List.Perm.swap (x, d, A') (y, e, B') Γ₁b).append_left Γ₁a
      have hr' : CtxUnitRel (Γ₁a ++ (x, d, A') :: (y, e, B') :: Γ₁b) _ :=
        ctxUnitRel_trans (ctxUnitRel_of_perm hp.symm D₁'.ctxValid) hr
      rw [interpDeriv_exchange,
        interpDeriv_coherence_aux M n D₁' D₂ (by simp at hsz; omega) hr',
        ← Category.assoc,
        ← ctxUnitCompatIso_of_perm M (Deriv.exchange D₁').ctxValid D₁'.ctxValid hp,
        ctxUnitCompatIso_trans]
    | D₁, @Deriv.exchange _ Γ₂a Γ₂b x y d e A' B' _ _ D₂', hsz, hr => by
      have hp : (Γ₂a ++ (y, e, B') :: (x, d, A') :: Γ₂b).Perm
          (Γ₂a ++ (x, d, A') :: (y, e, B') :: Γ₂b) :=
        (List.Perm.swap (x, d, A') (y, e, B') Γ₂b).append_left Γ₂a
      have hr' := ctxUnitRel_trans hr (ctxUnitRel_of_perm hp (Deriv.exchange D₂').ctxValid)
      rw [interpDeriv_exchange, ← Category.assoc,
        ← ctxUnitCompatIso_of_perm M (Deriv.exchange D₂').ctxValid D₂'.ctxValid hp,
        ctxUnitCompatIso_trans]
      exact interpDeriv_coherence_aux M n D₁ D₂' (by simp at hsz; omega) hr'
    | .var _ _, .var _ _, _, _ => by
      rw [ctxUnitCompatIso_refl, Category.id_comp]
    | .unit, .unit, _, _ => by
      rw [ctxUnitCompatIso_refl, Category.id_comp]
    | @Deriv.letUnit _ Γ₁ Δ₁ _ _ _ d₁ Ds₁ Dt₁ hv₁,
      @Deriv.letUnit _ Γ₂ Δ₂ _ _ _ d₂ Ds₂ Dt₂ hv₂, hsz, hr => by
      have hfv_s : ctxVarSet (shiftCtx d₁ Γ₁) = ctxVarSet (shiftCtx d₂ Γ₂) := by
        rw [ctxVarSet_shiftCtx, ctxVarSet_shiftCtx, ← Ds₁.fvSet_eq_ctxVarSet,
          Ds₂.fvSet_eq_ctxVarSet]
      have hfv_t : ctxVarSet Δ₁ = ctxVarSet Δ₂ := by
        rw [← Dt₁.fvSet_eq_ctxVarSet, Dt₂.fvSet_eq_ctxVarSet]
      have hr_s := ctxUnitRel_split_left hr hv₁ hv₂ hfv_s
      have hr_t := ctxUnitRel_split_right hr hv₁ hv₂ hfv_t
      have hSh1u : ∀ entry ∈ shiftCtx d₁ Γ₁, IsUnitLike entry.2.2 := fun entry he ↦ by
        rcases List.mem_map.mp he with ⟨⟨v, k, T⟩, hm, rfl⟩
        exact Ds₁.ctxUnitLike isUnitLike_unit (v, k, T) hm
      have hSh2u : ∀ entry ∈ shiftCtx d₂ Γ₂, IsUnitLike entry.2.2 := fun entry he ↦ by
        rcases List.mem_map.mp he with ⟨⟨v, k, T⟩, hm, rfl⟩
        exact Ds₂.ctxUnitLike isUnitLike_unit (v, k, T) hm
      rw [interpDeriv_letUnit, interpDeriv_letUnit,
        unitLike_interpDeriv M Ds₁ isUnitLike_unit, unitLike_interpDeriv M Ds₂ isUnitLike_unit,
        unitIso_unit_inv, Category.comp_id, Category.comp_id,
        ctxUnitIso_shift M d₁ Γ₁ (Ds₁.ctxUnitLike isUnitLike_unit),
        ctxUnitIso_shift M d₂ Γ₂ (Ds₂.ctxUnitLike isUnitLike_unit),
        interpDeriv_coherence_aux M n Dt₁ Dt₂ (by simp at hsz; omega) hr_t]
      calc (interpCtxAppendIso M (shiftCtx d₁ Γ₁) Δ₁).hom ≫
            ((ctxUnitIso M (shiftCtx d₁ Γ₁) hSh1u).hom ▷ interpCtx M Δ₁) ≫
            (λ_ (interpCtx M Δ₁)).hom ≫
            (ctxUnitCompatIso M Dt₁.ctxValid Dt₂.ctxValid hr_t).hom ≫ interpDeriv M Dt₂
          = (interpCtxAppendIso M (shiftCtx d₁ Γ₁) Δ₁).hom ≫
            (((ctxUnitCompatIso M (ctxValid_append_iff.mp hv₁).1
                  (ctxValid_append_iff.mp hv₂).1 hr_s).hom ≫
                (ctxUnitIso M (shiftCtx d₂ Γ₂) hSh2u).hom) ⊗ₘ
              (ctxUnitCompatIso M Dt₁.ctxValid Dt₂.ctxValid hr_t).hom) ≫
            (λ_ (interpCtx M Δ₂)).hom ≫ interpDeriv M Dt₂ := by
            rw [← ctxUnitCompatIso_unit_hom M (ctxValid_append_iff.mp hv₁).1
                (ctxValid_append_iff.mp hv₂).1 hr_s hSh1u hSh2u,
              ← Category.assoc (λ_ _).hom, ← MonoidalCategory.leftUnitor_naturality,
              ← Category.assoc (_ ▷ _), ← tensorHom_id, ← id_tensorHom,
              ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom,
              Category.comp_id, Category.id_comp]
            simp only [Category.assoc]
        _ = ((interpCtxAppendIso M (shiftCtx d₁ Γ₁) Δ₁).hom ≫
              ((ctxUnitCompatIso M (ctxValid_append_iff.mp hv₁).1
                  (ctxValid_append_iff.mp hv₂).1 hr_s).hom ⊗ₘ
                (ctxUnitCompatIso M Dt₁.ctxValid Dt₂.ctxValid hr_t).hom)) ≫
            ((ctxUnitIso M (shiftCtx d₂ Γ₂) hSh2u).hom ▷ interpCtx M Δ₂) ≫
            (λ_ (interpCtx M Δ₂)).hom ≫ interpDeriv M Dt₂ := by
            rw [← Category.comp_id (ctxUnitCompatIso M Dt₁.ctxValid Dt₂.ctxValid hr_t).hom,
              ← tensorHom_comp_tensorHom, tensorHom_id]
            simp only [Category.assoc, Category.comp_id]
        _ = (ctxUnitCompatIso M hv₁ hv₂ hr).hom ≫
            (interpCtxAppendIso M (shiftCtx d₂ Γ₂) Δ₂).hom ≫
            ((ctxUnitIso M (shiftCtx d₂ Γ₂) hSh2u).hom ▷ interpCtx M Δ₂) ≫
            (λ_ (interpCtx M Δ₂)).hom ≫ interpDeriv M Dt₂ := by
            rw [← ctxUnitCompatIso_append M hv₁ hv₂ hr_s hr_t, Category.assoc]
    | .gate g Γs₁ _ Ds₁ hv₁, .gate _ Γs₂ _ Ds₂ hv₂, hsz, hr => by
      let d : ℤ := -(chip.duration g : ℤ)
      have hfv : ∀ i, ctxVarSet (shiftCtx d (Γs₁ i)) = ctxVarSet (shiftCtx d (Γs₂ i)) :=
        fun i ↦ by
          rw [ctxVarSet_shiftCtx, ctxVarSet_shiftCtx, ← (Ds₁ i).fvSet_eq_ctxVarSet,
            (Ds₂ i).fvSet_eq_ctxVarSet]
      have hrs_sh : ∀ i, CtxUnitRel (shiftCtx d (Γs₁ i)) (shiftCtx d (Γs₂ i)) :=
        fun i ↦ ctxUnitRel_split_concat hr hv₁ hv₂ hfv i
      have hrs : ∀ i, CtxUnitRel (Γs₁ i) (Γs₂ i) := fun i ↦ ctxUnitRel_of_shift (hrs_sh i)
      have hvs1 : ∀ i, CtxValid (shiftCtx d (Γs₁ i)) :=
        fun i ↦ (ctxValid_shiftCtx_iff d (Γs₁ i)).mpr (Ds₁ i).ctxValid
      have hvs2 : ∀ i, CtxValid (shiftCtx d (Γs₂ i)) :=
        fun i ↦ (ctxValid_shiftCtx_iff d (Γs₂ i)).mpr (Ds₂ i).ctxValid
      rw [interpDeriv_gate, interpDeriv_gate]
      dsimp only
      have hFun : tensorHomFn (fun i ↦ (ctxShiftIso M d (Γs₁ i)).hom ≫
            (M.act d).map (interpDeriv M (Ds₁ i))) =
          tensorHomFn (fun i ↦ (ctxUnitCompatIso M (hvs1 i) (hvs2 i) (hrs_sh i)).hom) ≫
          tensorHomFn (fun i ↦ (ctxShiftIso M d (Γs₂ i)).hom ≫
            (M.act d).map (interpDeriv M (Ds₂ i))) := by
        rw [← tensorHomFn_comp]
        congr 1; funext i
        have hle1 : (Ds₁ i).size ≤ ∑ j, (Ds₁ j).size :=
          Finset.single_le_sum (f := fun j ↦ (Ds₁ j).size) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
        have hle2 : (Ds₂ i).size ≤ ∑ j, (Ds₂ j).size :=
          Finset.single_le_sum (f := fun j ↦ (Ds₂ j).size) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
        rw [interpDeriv_coherence_aux M n (Ds₁ i) (Ds₂ i)
            (by simp at hsz; omega) (hrs i),
          (M.act d).map_comp, ← Category.assoc,
          ← ctxUnitCompatIso_shift M d (Ds₁ i).ctxValid (Ds₂ i).ctxValid (hrs i), Category.assoc]
      dsimp only [d] at hFun
      rw [hFun, ← Category.assoc (ctxConcatIso M _).hom, ← Category.assoc (ctxConcatIso M _).hom,
        ← ctxUnitCompatIso_concat M hv₁ hv₂ hvs1 hvs2 hrs_sh]
      simp only [Category.assoc]
    | @Deriv.pair _ Γ₁ Δ₁ _ _ _ _ Ds₁ Dt₁ hv₁,
      @Deriv.pair _ Γ₂ Δ₂ _ _ _ _ Ds₂ Dt₂ hv₂, hsz, hr => by
      have hfv_s : ctxVarSet Γ₁ = ctxVarSet Γ₂ := by
        rw [← Ds₁.fvSet_eq_ctxVarSet, Ds₂.fvSet_eq_ctxVarSet]
      have hfv_t : ctxVarSet Δ₁ = ctxVarSet Δ₂ := by
        rw [← Dt₁.fvSet_eq_ctxVarSet, Dt₂.fvSet_eq_ctxVarSet]
      have hr_s := ctxUnitRel_split_left hr hv₁ hv₂ hfv_s
      have hr_t := ctxUnitRel_split_right hr hv₁ hv₂ hfv_t
      rw [interpDeriv_pair, interpDeriv_pair,
        interpDeriv_coherence_aux M n Ds₁ Ds₂ (by simp at hsz; omega) hr_s,
        interpDeriv_coherence_aux M n Dt₁ Dt₂ (by simp at hsz; omega) hr_t,
        ← tensorHom_comp_tensorHom, ← Category.assoc,
        ← ctxUnitCompatIso_append M hv₁ hv₂ hr_s hr_t, Category.assoc]
    | @Deriv.letPair _ Γ₁ Δ₁ _ t A₁' B₁' _ d₁ x₁ y₁ hxy₁ hx₁ hy₁ hxΔ₁ hyΔ₁ Ds₁ Dt₁ hv₁,
      @Deriv.letPair _ Γ₂ Δ₂ _ _ A₂' B₂' _ d₂ x₂ y₂ hxy₂ hx₂ hy₂ hxΔ₂ hyΔ₂ Ds₂ Dt₂ hv₂,
      hsz, hr => by
      have hfv_s : ctxVarSet Γ₁ = ctxVarSet Γ₂ := by
        rw [← Ds₁.fvSet_eq_ctxVarSet, Ds₂.fvSet_eq_ctxVarSet]
      have hfv_sh : ctxVarSet (shiftCtx d₁ Γ₁) = ctxVarSet (shiftCtx d₂ Γ₂) := by
        rw [ctxVarSet_shiftCtx, ctxVarSet_shiftCtx, hfv_s]
      have hfv_t : ctxVarSet Δ₁ = ctxVarSet Δ₂ := by
        rw [← fvSet_eq_ctxVarSet_letPair hx₁ hy₁ hxΔ₁ hyΔ₁ Dt₁,
          fvSet_eq_ctxVarSet_letPair hx₂ hy₂ hxΔ₂ hyΔ₂ Dt₂]
      have hr_sh := ctxUnitRel_split_left hr hv₁ hv₂ hfv_sh
      have hr_t := ctxUnitRel_split_right hr hv₁ hv₂ hfv_t
      have hsame_s := ctxSameTypes_split_left (ctxUnitRel_sameTypes hr) hv₁ hv₂ hfv_s
      have hAB : Ty.tensor A₁' B₁' = Ty.tensor A₂' B₂' :=
        HasType.type_unique ⟨Ds₁⟩ ⟨Ds₂⟩ hsame_s
      injection hAB with hAeq hBeq; subst hAeq; subst hBeq
      have hx₁Δ₂ : x₁ ∉ ctxVars Δ₂ := by
        rw [← mem_ctxVarSet_iff, ← hfv_t, mem_ctxVarSet_iff]; exact hxΔ₁
      have hy₁Δ₂ : y₁ ∉ ctxVars Δ₂ := by
        rw [← mem_ctxVarSet_iff, ← hfv_t, mem_ctxVarSet_iff]; exact hyΔ₁
      rcases mkPairPerm hxy₁ hxy₂ hx₁ hy₁ hx₂ hy₂ hx₁Δ₂ hy₁Δ₂ hxΔ₂ hyΔ₂ with
        ⟨σ, hσx, hσy, hσt, hσΔ⟩
      have hCtx2 : renameCtx σ ((x₂, d₂, A₁') :: (y₂, d₂, B₁') :: Δ₂) =
          (x₁, d₂, A₁') :: (y₁, d₂, B₁') :: Δ₂ := by
        rw [renameCtx_cons, renameCtx_cons, hσx, hσy, hσΔ]
      have hTerm2 : Term.rename σ (Term.open2 t (.fvar x₂) (.fvar y₂)) =
          Term.open2 t (.fvar x₁) (.fvar y₁) := by
        simpa [hσt, hσx, hσy] using Term.rename_open2 σ t (.fvar x₂) (.fvar y₂)
      let Dt₂' : Deriv chip ((x₁, d₂, A₁') :: (y₁, d₂, B₁') :: Δ₂)
          (Term.open2 t (.fvar x₁) (.fvar y₁)) _ :=
        castDeriv hCtx2 hTerm2 (renameDeriv σ Dt₂)
      have hDt2'_eq : interpDeriv M Dt₂' =
          (interpDeriv M Dt₂ : interpCtx M ((x₂, d₂, A₁') :: (y₂, d₂, B₁') :: Δ₂) ⟶ _) := by
        dsimp only [Dt₂']
        rw [interpDeriv_castDeriv, interpDeriv_renameDeriv, ← Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.id_comp]
      have hsame_dt : HasType.CtxSameTypes ((x₁, d₁, A₁') :: (y₁, d₁, B₁') :: Δ₁)
          ((x₁, d₂, A₁') :: (y₁, d₂, B₁') :: Δ₂) := by
        intro v T
        by_cases hvx : v = x₁
        · subst hvx
          have h1 : ∀ d', (v, d', T) ∉ Δ₁ := fun d' hm ↦
            hxΔ₁ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
          have h2 : ∀ d', (v, d', T) ∉ Δ₂ := fun d' hm ↦
            hx₁Δ₂ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
          simp [h1, h2, hxy₁]
        · by_cases hvy : v = y₁
          · subst hvy
            have h1 : ∀ d', (v, d', T) ∉ Δ₁ := fun d' hm ↦
              hyΔ₁ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
            have h2 : ∀ d', (v, d', T) ∉ Δ₂ := fun d' hm ↦
              hy₁Δ₂ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
            simp [h1, h2, Ne.symm hxy₁]
          · simpa [List.mem_cons, hvx, hvy] using ctxUnitRel_sameTypes hr_t v T
      have hr_dt : CtxUnitRel ((x₁, d₁, A₁') :: (y₁, d₁, B₁') :: Δ₁)
          ((x₁, d₂, A₁') :: (y₁, d₂, B₁') :: Δ₂) :=
        Deriv.nonUnit_grade_unique Dt₁ Dt₂' hsame_dt
      have hsz' : Dt₁.size + Dt₂'.size ≤ n := by
        have hEqSz : Dt₂'.size = Dt₂.size :=
          (size_castDeriv hCtx2 hTerm2 (renameDeriv σ Dt₂)).trans (size_renameDeriv σ Dt₂)
        simp at hsz; omega
      have hIHt : interpDeriv M Dt₁ =
          (ctxUnitCompatIso M Dt₁.ctxValid Dt₂'.ctxValid hr_dt).hom ≫
            (interpDeriv M Dt₂ : interpCtx M ((x₂, d₂, A₁') :: (y₂, d₂, B₁') :: Δ₂) ⟶ _) := by
        rw [← hDt2'_eq]; exact interpDeriv_coherence_aux M n Dt₁ Dt₂' hsz' hr_dt
      rw [ctxUnitCompatIso_cons, ctxUnitCompatIso_cons] at hIHt
      rw [interpDeriv_letPair, interpDeriv_letPair, hIHt]
      by_cases hU : IsUnitLike (Ty.tensor A₁' B₁')
      · have hA' := (isUnitLike_tensor_iff.mp hU).1
        have hB' := (isUnitLike_tensor_iff.mp hU).2
        have hSh1u : ∀ entry ∈ shiftCtx d₁ Γ₁, IsUnitLike entry.2.2 := fun entry he ↦ by
          rcases List.mem_map.mp he with ⟨⟨v, k, T⟩, hm, rfl⟩
          exact Ds₁.ctxUnitLike hU (v, k, T) hm
        have hSh2u : ∀ entry ∈ shiftCtx d₂ Γ₂, IsUnitLike entry.2.2 := fun entry he ↦ by
          rcases List.mem_map.mp he with ⟨⟨v, k, T⟩, hm, rfl⟩
          exact Ds₂.ctxUnitLike hU (v, k, T) hm
        have hEx := ctxUnitRel_head_compat hr_dt
        have hEy := ctxUnitRel_head_compat (ctxUnitRel_of_cons hr_dt
          (ctxValid_cons_iff.mp Dt₁.ctxValid).1 (ctxValid_cons_iff.mp Dt₂'.ctxValid).1)
        have hLeft : ((ctxShiftIso M d₁ Γ₁).hom ≫ (M.act d₁).map (interpDeriv M Ds₁) ≫
              Functor.OplaxMonoidal.δ (M.act d₁) (interpTy M A₁') (interpTy M B₁')) ≫
            ((entryUnitIso M hEx).hom ⊗ₘ (entryUnitIso M hEy).hom) =
            (ctxUnitCompatIso M (ctxValid_append_iff.mp hv₁).1
              (ctxValid_append_iff.mp hv₂).1 hr_sh).hom ≫
            (ctxShiftIso M d₂ Γ₂).hom ≫ (M.act d₂).map (interpDeriv M Ds₂) ≫
              Functor.OplaxMonoidal.δ (M.act d₂) (interpTy M A₁') (interpTy M B₁') := by
          rw [unitLike_shift_pair_δ M d₁ Ds₁ hU hSh1u, unitLike_shift_pair_δ M d₂ Ds₂ hU hSh2u,
            entryUnitIso_of_unitLike M hEx hA', entryUnitIso_of_unitLike M hEy hB',
            ← ctxUnitCompatIso_unit_hom M (ctxValid_append_iff.mp hv₁).1
              (ctxValid_append_iff.mp hv₂).1 hr_sh hSh1u hSh2u]
          simp only [Category.assoc]
          congr 2; congr 1
          rw [tensorHom_comp_tensorHom]
          congr 1
          · simp only [Category.assoc]
            rw [← Category.assoc ((M.act d₁).map (unitIso M A₁' hA').inv),
              ← (M.act d₁).map_comp, Iso.inv_hom_id, (M.act d₁).map_id, Category.id_comp,
              ← Category.assoc (Functor.LaxMonoidal.ε _), Functor.Monoidal.ε_η, Category.id_comp]
          · simp only [Category.assoc]
            rw [← Category.assoc ((M.act d₁).map (unitIso M B₁' hB').inv),
              ← (M.act d₁).map_comp, Iso.inv_hom_id, (M.act d₁).map_id, Category.id_comp,
              ← Category.assoc (Functor.LaxMonoidal.ε _), Functor.Monoidal.ε_η, Category.id_comp]
        rw [← Category.assoc (α_ _ _ _).hom, ← MonoidalCategory.associator_naturality,
          ← Category.assoc (_ ▷ _), ← tensorHom_id, ← Category.assoc (_ ⊗ₘ _),
          tensorHom_comp_tensorHom, Category.id_comp, hLeft,
          ← Category.comp_id (ctxUnitCompatIso M _ _ hr_t).hom,
          ← tensorHom_comp_tensorHom, tensorHom_id]
        simp only [Category.assoc]
        rw [← Category.assoc (interpCtxAppendIso M (shiftCtx d₁ Γ₁) Δ₁).hom,
          ← ctxUnitCompatIso_append M hv₁ hv₂ hr_sh hr_t]
        simp only [Category.assoc]
      · have hd : d₁ = d₂ := by
          rw [isUnitLike_tensor_iff, not_and_or] at hU
          rcases hU with hA' | hB'
          · exact (hr_dt.2 x₁ d₁ d₂ A₁' A₁' List.mem_cons_self List.mem_cons_self).2 hA'
          · exact (hr_dt.2 y₁ d₁ d₂ B₁' B₁'
              (List.mem_cons_of_mem _ List.mem_cons_self)
              (List.mem_cons_of_mem _ List.mem_cons_self)).2 hB'
        subst hd
        have hr_s : CtxUnitRel Γ₁ Γ₂ := ctxUnitRel_of_shift hr_sh
        rw [entryUnitIso_refl, entryUnitIso_refl,
          interpDeriv_coherence_aux M n Ds₁ Ds₂ (by simp at hsz; omega) hr_s,
          (M.act d₁).map_comp, ← Category.assoc (ctxShiftIso M d₁ Γ₁).hom,
          ← Category.assoc (ctxShiftIso M d₁ Γ₁).hom,
          ← ctxUnitCompatIso_shift M d₁ Ds₁.ctxValid Ds₂.ctxValid hr_s,
          ← Category.assoc (α_ _ _ _).hom, ← MonoidalCategory.associator_naturality,
          id_tensorHom_id, ← Category.assoc (_ ▷ _), ← tensorHom_id, ← Category.assoc (_ ⊗ₘ _),
          tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
          Category.assoc (ctxUnitCompatIso M _ _ hr_sh).hom,
          Category.assoc (ctxUnitCompatIso M _ _ hr_sh).hom,
          ← Category.comp_id (ctxUnitCompatIso M _ _ hr_t).hom,
          ← tensorHom_comp_tensorHom, tensorHom_id]
        simp only [Category.assoc]
        rw [← Category.assoc (interpCtxAppendIso M (shiftCtx d₁ Γ₁) Δ₁).hom,
          ← ctxUnitCompatIso_append M hv₁ hv₂ hr_sh hr_t]
        simp only [Category.assoc]
    | @Deriv.box _ _ _ _ d Dt₁, @Deriv.box _ _ _ _ _ Dt₂, hsz, hr => by
      have hr' := ctxUnitRel_of_shift hr
      rw [interpDeriv_box, interpDeriv_box,
        interpDeriv_coherence_aux M n Dt₁ Dt₂ (by simp at hsz; omega) hr',
        (M.act d).map_comp, ← Category.assoc,
        ← ctxUnitCompatIso_shift M d Dt₁.ctxValid Dt₂.ctxValid hr', Category.assoc]
    | @Deriv.letBox _ Γ₁ Δ₁ _ t A₁' _ d e₁ x₁ hx₁ hxΔ₁ Ds₁ Dt₁ hv₁,
      @Deriv.letBox _ Γ₂ Δ₂ _ _ A₂' _ _ e₂ x₂ hx₂ hxΔ₂ Ds₂ Dt₂ hv₂, hsz, hr => by
      have hfv_s : ctxVarSet Γ₁ = ctxVarSet Γ₂ := by
        rw [← Ds₁.fvSet_eq_ctxVarSet, Ds₂.fvSet_eq_ctxVarSet]
      have hfv_sh : ctxVarSet (shiftCtx (e₁ - d) Γ₁) = ctxVarSet (shiftCtx (e₂ - d) Γ₂) := by
        rw [ctxVarSet_shiftCtx, ctxVarSet_shiftCtx, hfv_s]
      have hfv_t : ctxVarSet Δ₁ = ctxVarSet Δ₂ := by
        rw [← fvSet_eq_ctxVarSet_letBox hx₁ hxΔ₁ Dt₁,
          fvSet_eq_ctxVarSet_letBox hx₂ hxΔ₂ Dt₂]
      have hr_sh := ctxUnitRel_split_left hr hv₁ hv₂ hfv_sh
      have hr_t := ctxUnitRel_split_right hr hv₁ hv₂ hfv_t
      have hsame_s := ctxSameTypes_split_left (ctxUnitRel_sameTypes hr) hv₁ hv₂ hfv_s
      have hBox : Ty.box d A₁' = Ty.box d A₂' := HasType.type_unique ⟨Ds₁⟩ ⟨Ds₂⟩ hsame_s
      injection hBox with _ hAeq; subst hAeq
      have hx₁Δ₂ : x₁ ∉ ctxVars Δ₂ := by
        rw [← mem_ctxVarSet_iff, ← hfv_t, mem_ctxVarSet_iff]; exact hxΔ₁
      let σ : Equiv.Perm Var := Equiv.swap x₂ x₁
      have hσt : Term.rename σ t = t := Term.rename_eq_self fun v hv ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx₂ (h ▸ hv)) (fun h ↦ hx₁ (h ▸ hv))
      have hσΔ : renameCtx σ Δ₂ = Δ₂ := renameCtx_eq_self fun v hv ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxΔ₂ (h ▸ hv)) (fun h ↦ hx₁Δ₂ (h ▸ hv))
      have hCtx2 : renameCtx σ ((x₂, e₂, A₁') :: Δ₂) = (x₁, e₂, A₁') :: Δ₂ := by
        rw [renameCtx_cons, Equiv.swap_apply_left, hσΔ]
      have hTerm2 : Term.rename σ (Term.open1 t (.fvar x₂)) = Term.open1 t (.fvar x₁) := by
        simpa [hσt, σ, Equiv.swap_apply_left] using
          Term.rename_open1 σ t (.fvar x₂)
      let Dt₂' : Deriv chip ((x₁, e₂, A₁') :: Δ₂) (Term.open1 t (.fvar x₁)) _ :=
        castDeriv hCtx2 hTerm2 (renameDeriv σ Dt₂)
      have hDt2'_eq : interpDeriv M Dt₂' =
          (interpDeriv M Dt₂ : interpCtx M ((x₂, e₂, A₁') :: Δ₂) ⟶ _) := by
        dsimp only [Dt₂']
        rw [interpDeriv_castDeriv, interpDeriv_renameDeriv, ← Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.id_comp]
      have hsame_dt : HasType.CtxSameTypes ((x₁, e₁, A₁') :: Δ₁) ((x₁, e₂, A₁') :: Δ₂) := by
        intro v T
        by_cases hvx : v = x₁
        · subst hvx
          have h1 : ∀ g', (v, g', T) ∉ Δ₁ := fun g' hm ↦
            hxΔ₁ (List.mem_map.mpr ⟨(v, g', T), hm, rfl⟩)
          have h2 : ∀ g', (v, g', T) ∉ Δ₂ := fun g' hm ↦
            hx₁Δ₂ (List.mem_map.mpr ⟨(v, g', T), hm, rfl⟩)
          simp [h1, h2]
        · simpa [List.mem_cons, hvx] using ctxUnitRel_sameTypes hr_t v T
      have hr_dt : CtxUnitRel ((x₁, e₁, A₁') :: Δ₁) ((x₁, e₂, A₁') :: Δ₂) :=
        Deriv.nonUnit_grade_unique Dt₁ Dt₂' hsame_dt
      have hsz' : Dt₁.size + Dt₂'.size ≤ n := by
        have hEqSz : Dt₂'.size = Dt₂.size :=
          (size_castDeriv hCtx2 hTerm2 (renameDeriv σ Dt₂)).trans (size_renameDeriv σ Dt₂)
        simp at hsz; omega
      have hIHt : interpDeriv M Dt₁ =
          (ctxUnitCompatIso M Dt₁.ctxValid Dt₂'.ctxValid hr_dt).hom ≫
            (interpDeriv M Dt₂ : interpCtx M ((x₂, e₂, A₁') :: Δ₂) ⟶ _) := by
        rw [← hDt2'_eq]; exact interpDeriv_coherence_aux M n Dt₁ Dt₂' hsz' hr_dt
      rw [ctxUnitCompatIso_cons] at hIHt
      rw [interpDeriv_letBox, interpDeriv_letBox, hIHt]
      by_cases hU : IsUnitLike A₁'
      · have hBoxU : IsUnitLike (.box d A₁') := isUnitLike_box_iff.mpr hU
        have hSh1u : ∀ entry ∈ shiftCtx (e₁ - d) Γ₁, IsUnitLike entry.2.2 := fun entry he ↦ by
          rcases List.mem_map.mp he with ⟨⟨v, k, T⟩, hm, rfl⟩
          exact Ds₁.ctxUnitLike hBoxU (v, k, T) hm
        have hSh2u : ∀ entry ∈ shiftCtx (e₂ - d) Γ₂, IsUnitLike entry.2.2 := fun entry he ↦ by
          rcases List.mem_map.mp he with ⟨⟨v, k, T⟩, hm, rfl⟩
          exact Ds₂.ctxUnitLike hBoxU (v, k, T) hm
        have hEx := ctxUnitRel_head_compat hr_dt
        have hLeft : ((ctxShiftIso M (e₁ - d) Γ₁).hom ≫ (M.act (e₁ - d)).map (interpDeriv M Ds₁) ≫
              (M.actMulEq (sub_add_cancel e₁ d)).hom.app (interpTy M A₁')) ≫
            (entryUnitIso M hEx).hom =
            (ctxUnitCompatIso M (ctxValid_append_iff.mp hv₁).1
              (ctxValid_append_iff.mp hv₂).1 hr_sh).hom ≫
            (ctxShiftIso M (e₂ - d) Γ₂).hom ≫ (M.act (e₂ - d)).map (interpDeriv M Ds₂) ≫
              (M.actMulEq (sub_add_cancel e₂ d)).hom.app (interpTy M A₁') := by
          rw [unitLike_shift_box_actMul M d e₁ Ds₁ hU hSh1u,
            unitLike_shift_box_actMul M d e₂ Ds₂ hU hSh2u,
            entryUnitIso_of_unitLike M hEx hU,
            ← ctxUnitCompatIso_unit_hom M (ctxValid_append_iff.mp hv₁).1
              (ctxValid_append_iff.mp hv₂).1 hr_sh hSh1u hSh2u]
          simp only [Category.assoc]
          congr 2
          rw [← Category.assoc ((M.act e₁).map (unitIso M A₁' hU).inv), ← (M.act e₁).map_comp,
            Iso.inv_hom_id, (M.act e₁).map_id, Category.id_comp,
            ← Category.assoc (Functor.LaxMonoidal.ε _), Functor.Monoidal.ε_η, Category.id_comp]
        rw [← Category.assoc (_ ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom,
          Category.id_comp, hLeft, ← Category.comp_id (ctxUnitCompatIso M _ _ hr_t).hom,
          ← tensorHom_comp_tensorHom, tensorHom_id]
        simp only [Category.assoc]
        rw [← Category.assoc (interpCtxAppendIso M (shiftCtx (e₁ - d) Γ₁) Δ₁).hom,
          ← ctxUnitCompatIso_append M hv₁ hv₂ hr_sh hr_t]
        simp only [Category.assoc]
      · have he : e₁ = e₂ :=
          (hr_dt.2 x₁ e₁ e₂ A₁' A₁' List.mem_cons_self List.mem_cons_self).2 hU
        subst he
        have hr_s : CtxUnitRel Γ₁ Γ₂ := ctxUnitRel_of_shift hr_sh
        rw [entryUnitIso_refl,
          interpDeriv_coherence_aux M n Ds₁ Ds₂ (by simp at hsz; omega) hr_s,
          (M.act (e₁ - d)).map_comp, ← Category.assoc (ctxShiftIso M (e₁ - d) Γ₁).hom,
          ← Category.assoc (ctxShiftIso M (e₁ - d) Γ₁).hom,
          ← ctxUnitCompatIso_shift M (e₁ - d) Ds₁.ctxValid Ds₂.ctxValid hr_s,
          ← Category.assoc (_ ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom,
          Category.comp_id, Category.id_comp,
          Category.assoc (ctxUnitCompatIso M _ _ hr_sh).hom,
          Category.assoc (ctxUnitCompatIso M _ _ hr_sh).hom,
          ← Category.comp_id (ctxUnitCompatIso M _ _ hr_t).hom,
          ← tensorHom_comp_tensorHom, tensorHom_id]
        simp only [Category.assoc]
        rw [← Category.assoc (interpCtxAppendIso M (shiftCtx (e₁ - d) Γ₁) Δ₁).hom,
          ← ctxUnitCompatIso_append M hv₁ hv₂ hr_sh hr_t]
        simp only [Category.assoc]

/-- Generalized derivation coherence: two derivations of the same term under `CtxUnitRel`-related
contexts have interpretations intertwined by `ctxUnitCompatIso`. -/
theorem interpDeriv_coherence_general (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Γ₂ : Ctx chip} {t : Term chip} {A : Ty chip}
    (D₁ : Deriv chip Γ₁ t A) (D₂ : Deriv chip Γ₂ t A)
    (hr : CtxUnitRel Γ₁ Γ₂) :
    interpDeriv M D₁ = (ctxUnitCompatIso M D₁.ctxValid D₂.ctxValid hr).hom ≫ interpDeriv M D₂ :=
  interpDeriv_coherence_aux M (D₁.size + D₂.size) D₁ D₂ le_rfl hr

/-- Derivation independence of denotational semantics: any two typing derivations `D₁, D₂` of
`Γ ⊢ t : A` have identical interpretations in every quantum-chip model `M`. -/
theorem interpDeriv_coherence (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (D₁ D₂ : Deriv chip Γ t A) :
    interpDeriv M D₁ = interpDeriv M D₂ := by
  rw [interpDeriv_coherence_general M D₁ D₂ (ctxUnitRel_refl Γ D₁.ctxValid),
    ctxUnitCompatIso_refl, Category.id_comp]

end Papers.arxiv_2510_03130
