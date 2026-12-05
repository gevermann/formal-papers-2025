module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.HilbertProof
public import Papers.arxiv_2512_05772.Semantics
import Mathlib.Data.Finset.Card

/-!
# Soundness of the Sentence-Level Hilbert Calculi (`G∞`, `G₀`, `G_m`)

This module proves semantic evaluation lemmas for `liftRaw`, `substVar0`, and constant updates,
followed by soundness of `GProv` for all three modes:

## Main results

- `gProv_std_sound`: `GProv .std (ofGFormula φ) → Valid V φ` for every Gödel set `V`.
- `gProv_iso0_sound`: `IsIsolatedIn V 0 → GProv .iso0 (ofGFormula φ) → Valid V φ`.
- `gProv_fin_sound`: `GProv (.fin m) (ofGFormula φ) → Valid (VFin m hm) φ`.
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

section RawSemantics

private theorem fin_snoc_cons {M : Type*} {d : ℕ} (u₀ : M) (xs : Fin d → M) (u : M) :
    Fin.snoc (α := fun _ ↦ M) (Fin.cons (α := fun _ ↦ M) u₀ xs) u =
      Fin.cons (α := fun _ ↦ M) u₀ (Fin.snoc (α := fun _ ↦ M) xs u) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [Fin.snoc_last]
    · simp only [Fin.cons_succ]
      rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]

private theorem realizeTerm_liftTerm {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d : ℕ} (u₀ : M) (xs : Fin d → M) :
    ∀ (t : RawGTerm) (ht : t.varBound ≤ d) (ht' : (liftTerm t).varBound ≤ d + 1),
      I.realizeTerm (Sum.elim Empty.elim (Fin.cons (α := fun _ ↦ M) u₀ xs))
          (toGTerm (liftTerm t) (d + 1) ht') =
        I.realizeTerm (Sum.elim Empty.elim xs) (toGTerm t d ht)
  | .var i, ht, ht' => by
    have hi : i < d := by rw [RawGTerm.varBound_var] at ht; omega
    simp only [liftTerm_var, toGTerm_var, GInterp.realizeTerm_var, Sum.elim_inr]
    exact Fin.cons_succ (α := fun _ ↦ M) u₀ xs ⟨i, hi⟩
  | .func f args, ht, ht' => by
    simp only [liftTerm_func, toGTerm_func, GInterp.realizeTerm_func]
    have hfun : ∀ (m : ℕ) (hm : m = args.length) (ys : Fin m → M) (zs : Fin args.length → M),
        (∀ i : Fin m, ys i = zs (i.cast hm)) →
        I.funMap (n := m) f ys = I.funMap (n := args.length) f zs := by
      intro m hm ys zs h; subst hm; congr 1; exact funext h
    refine hfun _ (List.length_map _) _ _ fun i ↦ ?_
    simp only [List.getElem_map]
    exact realizeTerm_liftTerm I u₀ xs args[i.1]
      (le_trans (RawGTerm.mem_le_varBound_func (List.getElem_mem (by simpa using i.2))) ht) _
termination_by t _ _ => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem (by simpa using i.2))
  simp only [RawGTerm.func.sizeOf_spec]; omega

private theorem eval_liftRaw {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (u₀ : M) :
    ∀ {d : ℕ} (xs : Fin d → M) (φ : RawGFormula)
      (hφ : φ.varBound ≤ d) (hφ' : (liftRaw φ).varBound ≤ d + 1),
      I.eval Empty.elim (Fin.cons (α := fun _ ↦ M) u₀ xs) (toGFormula (liftRaw φ) (d + 1) hφ') =
        I.eval Empty.elim xs (toGFormula φ d hφ)
  | _, _, .bot, _, _ => by simp [GInterp.eval_bot]
  | d, xs, .rel R args, hφ, hφ' => by
    simp only [liftRaw_rel, toGFormula_rel, GInterp.eval_rel]
    have hrel : ∀ (m : ℕ) (hm : m = args.length) (ys : Fin m → M) (zs : Fin args.length → M),
        (∀ i : Fin m, ys i = zs (i.cast hm)) →
        I.relMap (n := m) R ys = I.relMap (n := args.length) R zs := by
      intro m hm ys zs h; subst hm; congr 1; exact funext h
    refine hrel _ (List.length_map _) _ _ fun i ↦ ?_
    simp only [List.getElem_map]
    exact realizeTerm_liftTerm I u₀ xs args[i.1]
      (le_trans (mem_le_foldr_max (List.getElem_mem (by simpa using i.2)))
        (RawGFormula.varBound_rel R args ▸ hφ)) _
  | d, xs, .and a b, hφ, hφ' => by
    simp only [liftRaw_and, toGFormula_and, GInterp.eval_and]
    rw [eval_liftRaw I u₀ xs a _ _, eval_liftRaw I u₀ xs b _ _]
  | d, xs, .or a b, hφ, hφ' => by
    simp only [liftRaw_or, toGFormula_or, GInterp.eval_or]
    rw [eval_liftRaw I u₀ xs a _ _, eval_liftRaw I u₀ xs b _ _]
  | d, xs, .imp a b, hφ, hφ' => by
    simp only [liftRaw_imp, toGFormula_imp, GInterp.eval_imp]
    rw [eval_liftRaw I u₀ xs a _ _, eval_liftRaw I u₀ xs b _ _]
  | d, xs, .all a, hφ, hφ' => by
    simp only [liftRaw_all, toGFormula_all, GInterp.eval_all]
    congr 1; ext v; simp only [Set.mem_range]
    refine exists_congr fun u ↦ ?_
    rw [fin_snoc_cons u₀ xs u, eval_liftRaw I u₀ (Fin.snoc xs u) a _ _]
  | d, xs, .ex a, hφ, hφ' => by
    simp only [liftRaw_ex, toGFormula_ex, GInterp.eval_ex]
    congr 1; ext v; simp only [Set.mem_range]
    refine exists_congr fun u ↦ ?_
    rw [fin_snoc_cons u₀ xs u, eval_liftRaw I u₀ (Fin.snoc xs u) a _ _]

private theorem realizeTerm_closed_eq {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d : ℕ} (xs : Fin d → M) :
    ∀ (t : RawGTerm) (ht0 : t.varBound ≤ 0) (htd : t.varBound ≤ d),
      I.realizeTerm (Sum.elim Empty.elim xs) (toGTerm t d htd) =
        I.realizeTerm (Sum.elim Empty.elim Fin.elim0) (toGTerm t 0 ht0)
  | .var i, ht0, _ => by simp at ht0
  | .func f args, ht0, htd => by
    simp only [toGTerm_func, GInterp.realizeTerm_func]
    congr 1; funext i
    exact realizeTerm_closed_eq I xs args[i.1]
      (le_trans (RawGTerm.mem_le_varBound_func (List.getElem_mem i.2)) ht0) _
termination_by t _ _ => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem i.2)
  simp only [RawGTerm.func.sizeOf_spec]; omega

private theorem realizeTerm_substTermVar0 {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {t : RawGTerm} (ht : t.varBound = 0) {d : ℕ} (xs : Fin d → M) :
    ∀ (u : RawGTerm) (hu : u.varBound ≤ d + 1) (hu' : (substTermVar0 t u).varBound ≤ d),
      I.realizeTerm (Sum.elim Empty.elim xs) (toGTerm (substTermVar0 t u) d hu') =
        I.realizeTerm
          (Sum.elim Empty.elim
            (Fin.cons (α := fun _ ↦ M)
              (I.realizeTerm (Sum.elim Empty.elim Fin.elim0) (toGTerm t 0 (le_of_eq ht))) xs))
          (toGTerm u (d + 1) hu)
  | .var 0, hu, hu' => by
    have htd : t.varBound ≤ d := by rw [ht]; exact Nat.zero_le d
    simp only [substTermVar0_zero, toGTerm_var, GInterp.realizeTerm_var, Sum.elim_inr]
    exact realizeTerm_closed_eq I xs t (le_of_eq ht) htd
  | .var (i + 1), hu, hu' => by
    have hi : i < d := by rw [RawGTerm.varBound_var] at hu; omega
    simp only [substTermVar0_succ, toGTerm_var, GInterp.realizeTerm_var, Sum.elim_inr]
    exact (Fin.cons_succ (α := fun _ ↦ M) _ xs ⟨i, hi⟩).symm
  | .func f args, hu, hu' => by
    simp only [substTermVar0_func, toGTerm_func, GInterp.realizeTerm_func]
    have hfun : ∀ (m : ℕ) (hm : m = args.length) (ys : Fin m → M) (zs : Fin args.length → M),
        (∀ i : Fin m, ys i = zs (i.cast hm)) →
        I.funMap (n := m) f ys = I.funMap (n := args.length) f zs := by
      intro m hm ys zs h; subst hm; congr 1; exact funext h
    refine hfun _ (List.length_map _) _ _ fun i ↦ ?_
    simp only [List.getElem_map]
    exact realizeTerm_substTermVar0 I ht xs args[i.1]
      (le_trans (RawGTerm.mem_le_varBound_func (List.getElem_mem (by simpa using i.2))) hu) _
termination_by u _ _ => sizeOf u
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem (by simpa using i.2))
  simp only [RawGTerm.func.sizeOf_spec]; omega

private theorem eval_substVar0 {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {t : RawGTerm} (ht : t.varBound = 0) :
    ∀ {d : ℕ} (xs : Fin d → M) (φ : RawGFormula)
      (hφ : φ.varBound ≤ d + 1) (hφ' : (substVar0 t φ).varBound ≤ d),
      I.eval Empty.elim xs (toGFormula (substVar0 t φ) d hφ') =
        I.eval Empty.elim
          (Fin.cons (α := fun _ ↦ M)
            (I.realizeTerm (Sum.elim Empty.elim Fin.elim0) (toGTerm t 0 (le_of_eq ht))) xs)
          (toGFormula φ (d + 1) hφ)
  | _, _, .bot, _, _ => by simp [GInterp.eval_bot]
  | d, xs, .rel R args, hφ, hφ' => by
    simp only [substVar0_rel, toGFormula_rel, GInterp.eval_rel]
    have hrel : ∀ (m : ℕ) (hm : m = args.length) (ys : Fin m → M) (zs : Fin args.length → M),
        (∀ i : Fin m, ys i = zs (i.cast hm)) →
        I.relMap (n := m) R ys = I.relMap (n := args.length) R zs := by
      intro m hm ys zs h; subst hm; congr 1; exact funext h
    refine hrel _ (List.length_map _) _ _ fun i ↦ ?_
    simp only [List.getElem_map]
    exact realizeTerm_substTermVar0 I ht xs args[i.1]
      (le_trans (mem_le_foldr_max (List.getElem_mem (by simpa using i.2)))
        (RawGFormula.varBound_rel R args ▸ hφ)) _
  | d, xs, .and a b, hφ, hφ' => by
    simp only [substVar0_and, toGFormula_and, GInterp.eval_and]
    rw [eval_substVar0 I ht xs a _ _, eval_substVar0 I ht xs b _ _]
  | d, xs, .or a b, hφ, hφ' => by
    simp only [substVar0_or, toGFormula_or, GInterp.eval_or]
    rw [eval_substVar0 I ht xs a _ _, eval_substVar0 I ht xs b _ _]
  | d, xs, .imp a b, hφ, hφ' => by
    simp only [substVar0_imp, toGFormula_imp, GInterp.eval_imp]
    rw [eval_substVar0 I ht xs a _ _, eval_substVar0 I ht xs b _ _]
  | d, xs, .all a, hφ, hφ' => by
    simp only [substVar0_all, toGFormula_all, GInterp.eval_all]
    congr 1; ext v; simp only [Set.mem_range]
    refine exists_congr fun u ↦ ?_
    rw [fin_snoc_cons _ xs u, eval_substVar0 I ht (Fin.snoc xs u) a _ _]
  | d, xs, .ex a, hφ, hφ' => by
    simp only [substVar0_ex, toGFormula_ex, GInterp.eval_ex]
    congr 1; ext v; simp only [Set.mem_range]
    refine exists_congr fun u ↦ ?_
    rw [fin_snoc_cons _ xs u, eval_substVar0 I ht (Fin.snoc xs u) a _ _]

private def updateConst {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (c : ℕ) (u₀ : M) :
    GInterp stdLang V M where
  funMap {l} f ys :=
    match l with
    | 0 => if f = c then u₀ else I.funMap f ys
    | _ + 1 => I.funMap f ys
  relMap := I.relMap
  relMap_mem := I.relMap_mem

private theorem realizeTerm_updateConst {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (c : ℕ) (u₀ : M) {d : ℕ} (xs : Fin d → M) :
    ∀ (t : RawGTerm) (ht : t.varBound ≤ d), c ∉ rawTermConsts t →
      (updateConst I c u₀).realizeTerm (Sum.elim Empty.elim xs) (toGTerm t d ht) =
        I.realizeTerm (Sum.elim Empty.elim xs) (toGTerm t d ht)
  | .var i, ht, _ => by simp [toGTerm_var, GInterp.realizeTerm_var]
  | .func f [], ht, hc => by
    rw [rawTermConsts_func_nil, List.mem_singleton] at hc
    simp only [toGTerm_func, GInterp.realizeTerm_func, List.length_nil, updateConst, Ne.symm hc,
      ↓reduceIte]
    congr 1; funext i; exact Fin.elim0 i
  | .func f (a :: ts), ht, hc => by
    rw [rawTermConsts_func_cons, List.mem_append, not_or] at hc
    simp only [toGTerm_func, GInterp.realizeTerm_func, List.length_cons, updateConst]
    congr 1; funext i
    refine realizeTerm_updateConst I c u₀ xs (a :: ts)[i.1] _ ?_
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => exact hc.1
    | succ j =>
      intro hmem
      apply hc.2
      rw [List.mem_flatten]
      exact ⟨rawTermConsts ts[j],
        List.mem_map.mpr ⟨ts[j], List.getElem_mem (by simpa using hidx), rfl⟩, hmem⟩
termination_by t _ _ => sizeOf t
decreasing_by
  have hmem : (a :: ts)[i.1]'(by simpa [List.length_cons] using i.2) ∈ a :: ts :=
    List.getElem_mem (by simpa [List.length_cons] using i.2)
  have := List.sizeOf_lt_of_mem hmem
  simp only [RawGTerm.func.sizeOf_spec]; omega

private theorem eval_updateConst {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (c : ℕ) (u₀ : M) :
    ∀ {d : ℕ} (xs : Fin d → M) (φ : RawGFormula) (hφ : φ.varBound ≤ d),
      c ∉ rawConsts φ →
      (updateConst I c u₀).eval Empty.elim xs (toGFormula φ d hφ) =
        I.eval Empty.elim xs (toGFormula φ d hφ)
  | _, _, .bot, _, _ => by simp [GInterp.eval_bot]
  | d, xs, .rel R args, hφ, hc => by
    simp only [toGFormula_rel, GInterp.eval_rel, updateConst]
    congr 1; funext i
    refine realizeTerm_updateConst I c u₀ xs args[i.1] _ fun hmem ↦ hc ?_
    simp only [rawConsts_rel, List.mem_flatten, List.mem_map]
    exact ⟨rawTermConsts args[i.1], ⟨args[i.1], List.getElem_mem i.2, rfl⟩, hmem⟩
  | d, xs, .and a b, hφ, hc => by
    simp only [rawConsts_and, List.mem_append, not_or] at hc
    simp only [toGFormula_and, GInterp.eval_and]
    rw [eval_updateConst I c u₀ xs a _ hc.1, eval_updateConst I c u₀ xs b _ hc.2]
  | d, xs, .or a b, hφ, hc => by
    simp only [rawConsts_or, List.mem_append, not_or] at hc
    simp only [toGFormula_or, GInterp.eval_or]
    rw [eval_updateConst I c u₀ xs a _ hc.1, eval_updateConst I c u₀ xs b _ hc.2]
  | d, xs, .imp a b, hφ, hc => by
    simp only [rawConsts_imp, List.mem_append, not_or] at hc
    simp only [toGFormula_imp, GInterp.eval_imp]
    rw [eval_updateConst I c u₀ xs a _ hc.1, eval_updateConst I c u₀ xs b _ hc.2]
  | d, xs, .all a, hφ, hc => by
    simp only [rawConsts_all] at hc
    simp only [toGFormula_all, GInterp.eval_all]
    congr 1; ext v; simp only [Set.mem_range]
    exact exists_congr fun u ↦ by rw [eval_updateConst I c u₀ (Fin.snoc xs u) a _ hc]
  | d, xs, .ex a, hφ, hc => by
    simp only [rawConsts_ex] at hc
    simp only [toGFormula_ex, GInterp.eval_ex]
    congr 1; ext v; simp only [Set.mem_range]
    exact exists_congr fun u ↦ by rw [eval_updateConst I c u₀ (Fin.snoc xs u) a _ hc]

end RawSemantics

section Soundness

private theorem gImp_le_one {a b : ℝ} (hb : b ≤ 1) : goedelImp a b ≤ 1 := by
  by_cases h : a ≤ b
  · rw [goedelImp_of_le h]
  · rw [goedelImp_of_gt (not_le.mp h)]; exact hb

private theorem gImp_one_left {a : ℝ} (ha : a ≤ 1) : goedelImp 1 a = a := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · exact goedelImp_of_le le_rfl
  · exact goedelImp_of_gt hlt

private theorem gImp_mem {V : GoedelSet} {a b : ℝ} (hb : b ∈ V) : goedelImp a b ∈ V := by
  by_cases h : a ≤ b
  · rw [goedelImp_of_le h]; exact V.one_mem
  · rw [goedelImp_of_gt (not_le.mp h)]; exact hb

private theorem gProv_sound_core {mode : ProvMode} {V : GoedelSet}
    (hiso_sound : ∀ (ψ : RawGFormula), mode = .iso0 → ψ.varBound ≤ 1 →
      ∀ hφ : (RawGFormula.imp (.all (.imp (.imp ψ .bot) .bot))
        (.imp (.imp (.all ψ) .bot) .bot)).varBound ≤ 0,
        Valid V (toGFormula _ 0 hφ))
    (hfin_sound : ∀ (m : ℕ) (as : List RawGFormula), mode = .fin m → as.length = m - 1 →
      (∀ a ∈ as, a.varBound = 0) → ∀ hφ : (finAxAux .bot as).varBound ≤ 0,
        Valid V (toGFormula (finAxAux .bot as) 0 hφ))
    {φ : RawGFormula} (h : GProv mode φ) :
    Valid V (toGFormula φ 0 (le_of_eq (gProv_varBound h))) := by
  induction h with
  | axK hA hB =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, GInterp.eval_imp]
    set a := I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hA))
    set b := I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hB))
    by_cases hba : b ≤ a
    · rw [goedelImp_of_le hba, goedelImp_of_le (I.eval_le_one _ _ _)]
    · rw [goedelImp_of_gt (not_le.mp hba), goedelImp_of_le le_rfl]
  | axS hA hB hC =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, GInterp.eval_imp]
    set a := I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hA))
    set b := I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hB))
    set c := I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hC))
    have hc1 : c ≤ 1 := I.eval_le_one _ _ _
    have hb1 : b ≤ 1 := I.eval_le_one _ _ _
    by_cases hbc : b ≤ c
    · rw [goedelImp_of_le hbc, goedelImp_of_le (I.eval_le_one _ _ _),
        gImp_one_left (gImp_le_one (gImp_le_one hc1))]
      by_cases hab : a ≤ b
      · rw [goedelImp_of_le hab, goedelImp_of_le (le_trans hab hbc), goedelImp_of_le le_rfl]
      · rw [goedelImp_of_gt (not_le.mp hab)]
        by_cases hac : a ≤ c
        · rw [goedelImp_of_le hac, goedelImp_of_le hb1]
        · rw [goedelImp_of_gt (not_le.mp hac), goedelImp_of_le hbc]
    · have hcb := not_le.mp hbc
      rw [goedelImp_of_gt hcb]
      by_cases hab : a ≤ b
      · rw [goedelImp_of_le hab]
        by_cases hac : a ≤ c
        · rw [goedelImp_of_le hac, goedelImp_of_le le_rfl, goedelImp_of_le le_rfl]
        · rw [goedelImp_of_gt (not_le.mp hac), gImp_one_left hc1, goedelImp_of_le le_rfl]
      · have hba := not_le.mp hab
        rw [goedelImp_of_gt hba, goedelImp_of_gt (lt_trans hcb hba), goedelImp_of_gt hcb,
          goedelImp_of_le le_rfl]
  | axBot hA =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_bot, GInterp.eval_imp,
      GInterp.eval_bot]
    exact goedelImp_of_le (I.eval_nonneg _ _ _)
  | axAndE1 hA hB =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_and, GInterp.eval_imp,
      GInterp.eval_and]
    exact goedelImp_of_le (min_le_left _ _)
  | axAndE2 hA hB =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_and, GInterp.eval_imp,
      GInterp.eval_and]
    exact goedelImp_of_le (min_le_right _ _)
  | axAndI hA hB =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_and, GInterp.eval_imp,
      GInterp.eval_and]
    set a := I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hA))
    set b := I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hB))
    by_cases hab : a ≤ b
    · rw [min_eq_left hab]
      by_cases hba : b ≤ a
      · rw [goedelImp_of_le hba, goedelImp_of_le (I.eval_le_one _ _ _)]
      · rw [goedelImp_of_gt (not_le.mp hba), goedelImp_of_le le_rfl]
    · rw [min_eq_right (le_of_lt (not_le.mp hab)), goedelImp_of_le le_rfl,
        goedelImp_of_le (I.eval_le_one _ _ _)]
  | axOrI1 hA hB =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_or, GInterp.eval_imp,
      GInterp.eval_or]
    exact goedelImp_of_le (le_max_left _ _)
  | axOrI2 hA hB =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_or, GInterp.eval_imp,
      GInterp.eval_or]
    exact goedelImp_of_le (le_max_right _ _)
  | axOrE hA hB hC =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_or, GInterp.eval_imp,
      GInterp.eval_or]
    set a := I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hA))
    set b := I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hB))
    set c := I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hC))
    have hc1 : c ≤ 1 := I.eval_le_one _ _ _
    by_cases hac : a ≤ c
    · rw [goedelImp_of_le hac, gImp_one_left (gImp_le_one (gImp_le_one hc1))]
      by_cases hbc : b ≤ c
      · rw [goedelImp_of_le hbc, goedelImp_of_le (max_le hac hbc), goedelImp_of_le le_rfl]
      · have hcb := not_le.mp hbc
        rw [goedelImp_of_gt hcb, goedelImp_of_gt (lt_of_lt_of_le hcb (le_max_right a b)),
          goedelImp_of_le le_rfl]
    · have hca := not_le.mp hac
      rw [goedelImp_of_gt hca, goedelImp_of_gt (lt_of_lt_of_le hca (le_max_left a b))]
      by_cases hbc : b ≤ c
      · rw [goedelImp_of_le hbc, gImp_one_left hc1, goedelImp_of_le le_rfl]
      · rw [goedelImp_of_gt (not_le.mp hbc), goedelImp_of_le le_rfl, goedelImp_of_le hc1]
  | axLin hA hB =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_or, toGFormula_imp, GInterp.eval_or,
      GInterp.eval_imp]
    rcases le_total (I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hA)))
        (I.eval Empty.elim Fin.elim0 (toGFormula _ 0 (le_of_eq hB))) with h | h
    · rw [goedelImp_of_le h, max_eq_left (gImp_le_one (I.eval_le_one _ _ _))]
    · rw [goedelImp_of_le h, max_eq_right (gImp_le_one (I.eval_le_one _ _ _))]
  | @axAllE ψ t hψ ht =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_all, GInterp.eval_imp,
      GInterp.eval_all]
    rw [eval_substVar0 I ht Fin.elim0 ψ hψ _]
    have hcons : Fin.cons (α := fun _ ↦ M) (I.realizeTerm (Sum.elim Empty.elim Fin.elim0)
        (toGTerm t 0 (le_of_eq ht))) Fin.elim0 =
        Fin.snoc (α := fun _ ↦ M) Fin.elim0 (I.realizeTerm (Sum.elim Empty.elim Fin.elim0)
          (toGTerm t 0 (le_of_eq ht))) := by
      funext i; fin_cases i; rfl
    rw [hcons]
    exact goedelImp_of_le (csInf_le (V.bddBelow_range fun u ↦ I.eval_mem _ _ _) ⟨_, rfl⟩)
  | @axExI ψ t hψ ht =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_ex, GInterp.eval_imp,
      GInterp.eval_ex]
    rw [eval_substVar0 I ht Fin.elim0 ψ hψ _]
    have hcons : Fin.cons (α := fun _ ↦ M) (I.realizeTerm (Sum.elim Empty.elim Fin.elim0)
        (toGTerm t 0 (le_of_eq ht))) Fin.elim0 =
        Fin.snoc (α := fun _ ↦ M) Fin.elim0 (I.realizeTerm (Sum.elim Empty.elim Fin.elim0)
          (toGTerm t 0 (le_of_eq ht))) := by
      funext i; fin_cases i; rfl
    rw [hcons]
    exact goedelImp_of_le (le_csSup (V.bddAbove_range fun u ↦ I.eval_mem _ _ _) ⟨_, rfl⟩)
  | @axAllImp A ψ hA hψ =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_all, GInterp.eval_imp,
      GInterp.eval_all]
    have hliftA : (liftRaw A).varBound ≤ 1 := by have := varBound_liftRaw A; omega
    have hfn : (fun u : M ↦ goedelImp
        (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula (liftRaw A) 1 hliftA))
        (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ))) =
        fun u : M ↦ goedelImp
          (I.eval Empty.elim Fin.elim0 (toGFormula A 0 (le_of_eq hA)))
          (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ)) := by
      funext u
      have hsc : Fin.snoc (α := fun _ ↦ M) (Fin.elim0 : Fin 0 → M) u =
          Fin.cons (α := fun _ ↦ M) u Fin.elim0 := by
        funext i; fin_cases i; rfl
      rw [hsc, eval_liftRaw I u Fin.elim0 A (le_of_eq hA) hliftA]
    rw [hfn]
    set a := I.eval Empty.elim Fin.elim0 (toGFormula A 0 (le_of_eq hA))
    set b := sInf (Set.range fun u : M ↦
      I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ))
    have hbb_l : BddBelow (Set.range fun u : M ↦
        goedelImp a (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ))) :=
      V.bddBelow_range fun u ↦ gImp_mem (I.eval_mem _ _ _)
    by_cases hab : a ≤ b
    · rw [goedelImp_of_le hab]
      exact goedelImp_of_le (le_trans (csInf_le hbb_l ⟨Classical.arbitrary M, rfl⟩)
        (gImp_le_one (I.eval_le_one _ _ _)))
    · have hba := not_le.mp hab
      rw [goedelImp_of_gt hba]
      refine goedelImp_of_le (le_csInf (Set.range_nonempty _) ?_)
      rintro _ ⟨u, rfl⟩
      by_cases hau : a ≤ I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ)
      · obtain ⟨_, ⟨w, rfl⟩, hw⟩ :=
          (csInf_lt_iff (V.bddBelow_range fun z ↦ I.eval_mem _ _ _) (Set.range_nonempty _)).mp hba
        have hcw := csInf_le hbb_l ⟨w, rfl⟩
        dsimp only at hcw hw
        rw [goedelImp_of_gt hw] at hcw
        exact le_trans hcw (le_trans (le_of_lt hw) hau)
      · have hle := csInf_le hbb_l ⟨u, rfl⟩
        dsimp only at hle
        rw [goedelImp_of_gt (not_le.mp hau)] at hle
        exact hle
  | @axExImp A ψ hA hψ =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_all, toGFormula_ex,
      GInterp.eval_imp, GInterp.eval_all, GInterp.eval_ex]
    have hliftA : (liftRaw A).varBound ≤ 1 := by have := varBound_liftRaw A; omega
    have hfn : (fun u : M ↦ goedelImp
        (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ))
        (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula (liftRaw A) 1 hliftA))) =
        fun u : M ↦ goedelImp
          (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ))
          (I.eval Empty.elim Fin.elim0 (toGFormula A 0 (le_of_eq hA))) := by
      funext u
      have hsc : Fin.snoc (α := fun _ ↦ M) (Fin.elim0 : Fin 0 → M) u =
          Fin.cons (α := fun _ ↦ M) u Fin.elim0 := by
        funext i; fin_cases i; rfl
      rw [hsc, eval_liftRaw I u Fin.elim0 A (le_of_eq hA) hliftA]
    rw [hfn]
    set a := I.eval Empty.elim Fin.elim0 (toGFormula A 0 (le_of_eq hA))
    set s := sSup (Set.range fun u : M ↦
      I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ))
    have hbb_l : BddBelow (Set.range fun u : M ↦
        goedelImp (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ)) a) :=
      V.bddBelow_range fun u ↦ gImp_mem (I.eval_mem _ _ _)
    by_cases hsa : s ≤ a
    · rw [goedelImp_of_le hsa]
      exact goedelImp_of_le (le_trans (csInf_le hbb_l ⟨Classical.arbitrary M, rfl⟩)
        (gImp_le_one (I.eval_le_one _ _ _)))
    · have has := not_le.mp hsa
      rw [goedelImp_of_gt has]
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
        (lt_csSup_iff (V.bddAbove_range fun w ↦ I.eval_mem _ _ _) (Set.range_nonempty _)).mp has
      refine goedelImp_of_le ?_
      have hle := csInf_le hbb_l ⟨u, rfl⟩
      dsimp only at hle hu
      rwa [goedelImp_of_gt hu] at hle
  | @axQS A ψ hA hψ =>
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_all, toGFormula_or,
      GInterp.eval_imp, GInterp.eval_all, GInterp.eval_or]
    have hliftA : (liftRaw A).varBound ≤ 1 := by have := varBound_liftRaw A; omega
    have hfn : (fun u : M ↦ max
        (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ))
        (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula (liftRaw A) 1 hliftA))) =
        fun u : M ↦ max
          (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ))
          (I.eval Empty.elim Fin.elim0 (toGFormula A 0 (le_of_eq hA))) := by
      funext u
      have hsc : Fin.snoc (α := fun _ ↦ M) (Fin.elim0 : Fin 0 → M) u =
          Fin.cons (α := fun _ ↦ M) u Fin.elim0 := by
        funext i; fin_cases i; rfl
      rw [hsc, eval_liftRaw I u Fin.elim0 A (le_of_eq hA) hliftA]
    rw [hfn]
    set a := I.eval Empty.elim Fin.elim0 (toGFormula A 0 (le_of_eq hA))
    set b := sInf (Set.range fun u : M ↦
      I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ))
    have hbb_l : BddBelow (Set.range fun u : M ↦
        max (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ)) a) :=
      V.bddBelow_range fun u ↦ by
        rcases le_total (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ)) a with h | h
        · rw [max_eq_right h]; exact I.eval_mem _ _ _
        · rw [max_eq_left h]; exact I.eval_mem _ _ _
    refine goedelImp_of_le ?_
    by_contra hlt
    push Not at hlt
    have hb_lt : b < sInf (Set.range fun u : M ↦
        max (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ)) a) :=
      lt_of_le_of_lt (le_max_left b a) hlt
    have ha_lt : a < sInf (Set.range fun u : M ↦
        max (I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ)) a) :=
      lt_of_le_of_lt (le_max_right b a) hlt
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
      (csInf_lt_iff (V.bddBelow_range fun w ↦ I.eval_mem _ _ _) (Set.range_nonempty _)).mp hb_lt
    have hle := csInf_le hbb_l ⟨u, rfl⟩
    have hmax_lt := max_lt hu ha_lt
    linarith
  | @axIso0 ψ hmode hψ => exact hiso_sound ψ hmode hψ _
  | @axFin m as hmode hlen has => exact hfin_sound m as hmode hlen has _
  | @mp A B h1 h2 ih1 ih2 =>
    rw [valid_iff] at ih1 ih2 ⊢
    intro M _ I
    have hv1 := ih1 M I
    have hv2 := ih2 M I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, GInterp.eval_imp] at hv1
    rw [GInterp.evalSentence_eq] at hv2 ⊢
    rw [hv2] at hv1
    have hB0 : B.varBound ≤ 0 := by have := gProv_varBound h1; simp at this; omega
    by_cases hle : (1 : ℝ) ≤ I.eval Empty.elim Fin.elim0 (toGFormula B 0 hB0)
    · exact le_antisymm (I.eval_le_one _ _ _) hle
    · rw [goedelImp_of_gt (not_le.mp hle)] at hv1; exact hv1
  | @constGen ψ c hψ hc h1 ih =>
    rw [valid_iff] at ih ⊢
    intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_all, GInterp.eval_all]
    apply le_antisymm
    · exact le_trans (csInf_le (V.bddBelow_range fun u ↦ I.eval_mem _ _ _)
        ⟨Classical.arbitrary M, rfl⟩) (I.eval_le_one _ _ _)
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u₀, rfl⟩
      have hval := ih M (updateConst I c u₀)
      rw [GInterp.evalSentence_eq,
        eval_substVar0 (updateConst I c u₀) (RawGTerm.varBound_func_nil c) Fin.elim0 ψ hψ _] at hval
      have hrc : (updateConst I c u₀).realizeTerm (Sum.elim Empty.elim Fin.elim0)
          (toGTerm (.func c []) 0 (le_of_eq (RawGTerm.varBound_func_nil c))) = u₀ := by
        simp [updateConst, toGTerm_func, GInterp.realizeTerm_func]
      have hcons : Fin.cons (α := fun _ ↦ M) u₀ Fin.elim0 =
          Fin.snoc (α := fun _ ↦ M) Fin.elim0 u₀ := by
        funext i; fin_cases i; rfl
      rw [hrc, hcons, eval_updateConst I c u₀ (Fin.snoc Fin.elim0 u₀) ψ hψ hc] at hval
      exact le_of_eq hval.symm

/-- Soundness of `G∞` (`ProvMode.std`) for every Gödel set `V`. -/
theorem gProv_std_sound (V : GoedelSet) {φ : GSentence stdLang}
    (h : GProv .std (ofGFormula φ)) : Valid V φ := by
  have h1 := gProv_sound_core (V := V) (fun _ hm ↦ by cases hm) (fun _ _ hm ↦ by cases hm) h
  simpa [toGFormula_ofGFormula] using h1

/-- Soundness of `G₀` (`ProvMode.iso0`) for every Gödel set `V` in which `0` is isolated. -/
theorem gProv_iso0_sound {V : GoedelSet} (hiso : IsIsolatedIn V 0) {φ : GSentence stdLang}
    (h : GProv .iso0 (ofGFormula φ)) : Valid V φ := by
  obtain ⟨δ, hδ, hV_iso⟩ := (isIsolatedIn_zero_iff V).mp hiso
  have h1 := gProv_sound_core (V := V) (fun ψ _ hψ hχ ↦ by
    rw [valid_iff]; intro M _ I
    simp only [GInterp.evalSentence_eq, toGFormula_imp, toGFormula_all, toGFormula_bot,
      GInterp.eval_imp, GInterp.eval_all, GInterp.eval_bot]
    set a := sInf (Set.range fun u : M ↦
      I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ))
    by_cases ha0 : a = 0
    · have hltδ : a < δ := by linarith
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
        (csInf_lt_iff (V.bddBelow_range fun w ↦ I.eval_mem _ _ _) (Set.range_nonempty _)).mp hltδ
      have hu0 : I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ) = 0 := by
        by_contra hne
        have hpos : 0 < I.eval Empty.elim (Fin.snoc Fin.elim0 u) (toGFormula ψ 1 hψ) :=
          lt_of_le_of_ne (I.eval_nonneg _ _ _) (Ne.symm hne)
        linarith [hV_iso _ (I.eval_mem _ _ _) hpos]
      let g : M → ℝ := fun w ↦
        goedelImp (goedelImp (I.eval Empty.elim (Fin.snoc Fin.elim0 w) (toGFormula ψ 1 hψ)) 0) 0
      have hle := csInf_le (V.bddBelow_range (f := g) fun w ↦ gImp_mem V.zero_mem) ⟨u, rfl⟩
      have h0le : sInf (Set.range g) ≤ 0 := by
        simpa [g, hu0, goedelImp_of_le le_rfl,
          goedelImp_of_gt (by norm_num : (0 : ℝ) < 1)] using hle
      have hnn : 0 ≤ goedelImp (goedelImp a 0) 0 := V.nonneg (gImp_mem V.zero_mem)
      exact goedelImp_of_le (le_trans h0le hnn)
    · have hapos : 0 < a := lt_of_le_of_ne
        (by
          simpa [a, GInterp.eval_all] using
            I.eval_nonneg Empty.elim Fin.elim0 (toGFormula ψ 1 hψ).all)
        (Ne.symm ha0)
      rw [goedelImp_of_gt hapos, goedelImp_of_le le_rfl]
      let g : M → ℝ := fun w ↦
        goedelImp (goedelImp (I.eval Empty.elim (Fin.snoc Fin.elim0 w) (toGFormula ψ 1 hψ)) 0) 0
      exact goedelImp_of_le (le_trans
        (csInf_le (V.bddBelow_range (f := g) fun w ↦ gImp_mem V.zero_mem)
          ⟨Classical.arbitrary M, rfl⟩)
        (gImp_le_one (by norm_num))))
    (fun _ _ hm ↦ by cases hm) h
  simpa [toGFormula_ofGFormula] using h1

private theorem getLastD_eq_getElem_of_ne_nil {α : Type*} :
    ∀ (l : List α) (d : α) (hl : l ≠ []), l.getLastD d = l[l.length - 1]'(by
      cases l with
      | nil => exact (hl rfl).elim
      | cons _ _ => simp)
  | [], _, hl => (hl rfl).elim
  | [a], _, _ => by simp
  | a :: b :: cs, d, _ => by
    have ih := getLastD_eq_getElem_of_ne_nil (b :: cs) a (List.cons_ne_nil b cs)
    simpa only [List.getLastD_cons, List.length_cons, Nat.add_sub_cancel,
      List.getElem_cons_succ] using ih

private theorem eval_finAxAux_lt_one_iff {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) :
    ∀ (prev : RawGFormula) (hp : prev.varBound = 0) (as : List RawGFormula)
      (has : ∀ a ∈ as, a.varBound = 0) (hax : (finAxAux prev as).varBound ≤ 0),
      I.eval Empty.elim Fin.elim0 (toGFormula (finAxAux prev as) 0 hax) < 1 ↔
        (∀ i : Fin as.length,
          I.eval Empty.elim Fin.elim0
            (toGFormula (if i.1 = 0 then prev else as[i.1 - 1]) 0 (by
              split_ifs
              · exact le_of_eq hp
              · exact le_of_eq (has _ (List.getElem_mem (by omega))))) <
          I.eval Empty.elim Fin.elim0
            (toGFormula as[i.1] 0 (le_of_eq (has _ (List.getElem_mem i.2))))) ∧
        I.eval Empty.elim Fin.elim0
          (toGFormula (as.getLastD prev) 0 (by
            cases as with
            | nil => exact le_of_eq hp
            | cons b bs =>
              have hmem : (b :: bs).getLastD prev ∈ b :: bs := by
                rw [getLastD_eq_getElem_of_ne_nil (b :: bs) prev (List.cons_ne_nil b bs)]
                exact List.getElem_mem _
              exact le_of_eq (has _ hmem))) < 1
  | prev, hp, [], _, hax => by simp [finAxAux_nil]
  | prev, hp, a :: rest, has, hax => by
    have ha0 : a.varBound = 0 := has a (by simp)
    have hrest : ∀ b ∈ rest, b.varBound = 0 := fun b hb ↦ has b (by simp [hb])
    simp only [finAxAux_cons, toGFormula_or, toGFormula_imp, GInterp.eval_or, GInterp.eval_imp,
      max_lt_iff]
    rw [eval_finAxAux_lt_one_iff I a ha0 rest hrest _]
    have hlt_imp : goedelImp
        (I.eval Empty.elim Fin.elim0 (toGFormula a 0 (le_of_eq ha0)))
        (I.eval Empty.elim Fin.elim0 (toGFormula prev 0 (le_of_eq hp))) < 1 ↔
        I.eval Empty.elim Fin.elim0 (toGFormula prev 0 (le_of_eq hp)) <
          I.eval Empty.elim Fin.elim0 (toGFormula a 0 (le_of_eq ha0)) := by
      by_cases hle : I.eval Empty.elim Fin.elim0 (toGFormula a 0 (le_of_eq ha0)) ≤
          I.eval Empty.elim Fin.elim0 (toGFormula prev 0 (le_of_eq hp))
      · rw [goedelImp_of_le hle]; constructor <;> intro h <;> linarith
      · have hgt := not_le.mp hle
        rw [goedelImp_of_gt hgt]
        exact ⟨fun _ ↦ hgt, fun _ ↦ lt_of_lt_of_le hgt (I.eval_le_one _ _ _)⟩
    rw [hlt_imp]
    constructor
    · rintro ⟨h0, hsteps, hlast⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using h0
        · have hj := hsteps j
          rcases j with ⟨idx, hidx⟩
          cases idx with
          | zero => simpa using hj
          | succ k => simpa using hj
      · cases rest with
        | nil => simpa using hlast
        | cons b bs =>
          simp only [List.getLastD_cons] at hlast ⊢
          exact hlast
    · rintro ⟨hall, hlast⟩
      refine ⟨by simpa using hall 0, fun j ↦ ?_, ?_⟩
      · have hj := hall j.succ
        rcases j with ⟨idx, hidx⟩
        cases idx with
        | zero => simpa using hj
        | succ k => simpa using hj
      · cases rest with
        | nil => simpa using hlast
        | cons b bs =>
          simp only [List.getLastD_cons] at hlast ⊢
          exact hlast

/-- Soundness of `G_m` (`ProvMode.fin m`) for `VFin m hm` (`2 ≤ m`). -/
theorem gProv_fin_sound {m : ℕ} (hm : 2 ≤ m) {φ : GSentence stdLang}
    (h : GProv (.fin m) (ofGFormula φ)) : Valid (VFin m hm) φ := by
  have h1 := gProv_sound_core (V := VFin m hm) (fun _ hmode ↦ by cases hmode)
    (fun m' as hmode hlen has hχ ↦ by
      cases hmode
      rw [valid_iff]; intro M _ I
      by_contra hne
      have hlt : I.eval Empty.elim Fin.elim0 (toGFormula (finAxAux .bot as) 0 hχ) < 1 :=
        lt_of_le_of_ne (I.eval_le_one _ _ _) (by simpa [GInterp.evalSentence_eq] using hne)
      rcases (eval_finAxAux_lt_one_iff I .bot RawGFormula.varBound_bot as has hχ).mp hlt with
        ⟨hsteps, hlast⟩
      let chain : Fin (m + 1) → ℝ := fun i ↦
        if h0 : i.1 = 0 then 0
        else if hm' : i.1 < m then
          I.eval Empty.elim Fin.elim0
            (toGFormula (as[i.1 - 1]'(by omega)) 0 (le_of_eq (has _ (List.getElem_mem (by omega)))))
        else 1
      have hchain_mem : ∀ i : Fin (m + 1), chain i ∈ VFin m hm := by
        intro i; dsimp only [chain]
        split_ifs
        · exact (VFin m hm).zero_mem
        · exact I.eval_mem _ _ _
        · exact (VFin m hm).one_mem
      have hchain_step : ∀ i : Fin m, chain i.castSucc < chain i.succ := by
        intro i
        dsimp only [chain]
        by_cases hi0 : i.1 = 0
        · have h1m : 1 < m := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, Nat.add_sub_cancel, h1m]
          have h0 := hsteps ⟨0, by omega⟩
          simpa [GInterp.eval_bot] using h0
        · by_cases hi_last : i.1 + 1 < m
          · have hilt : i.1 < m := i.2
            simp only [Fin.val_castSucc, Fin.val_succ, hi0, hilt, hi_last, ↓reduceDIte,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
            have hs := hsteps ⟨i.1, by omega⟩
            simpa [hi0] using hs
          · have hi_eq : i.1 = m - 1 := by omega
            have hilt : i.1 < m := i.2
            simp only [Fin.val_castSucc, Fin.val_succ, hi0, hilt, hi_last, ↓reduceDIte,
              Nat.add_eq_zero_iff, one_ne_zero, and_false]
            have hne_as : as ≠ [] := by intro h; simp [h] at hlen; omega
            have hlast_eq : as.getLastD .bot = as[i.1 - 1]'(by omega) := by
              rw [getLastD_eq_getElem_of_ne_nil as .bot hne_as]
              congr 1; omega
            have hlast' := hlast
            simp only [hlast_eq] at hlast'
            exact hlast'
      have hchain_strict : StrictMono chain := by
        intro a b hab
        have hstep_nat : ∀ d : ℕ, ∀ (k : ℕ) (hk : k + d < m + 1),
            0 < d → chain ⟨k, by omega⟩ < chain ⟨k + d, hk⟩ := by
          intro d
          induction d with
          | zero => intro _ _ h0; omega
          | succ d ih =>
            intro k hk _
            by_cases hd0 : d = 0
            · subst hd0; exact hchain_step ⟨k, by omega⟩
            · exact lt_trans (ih k (by omega) (by omega)) (hchain_step ⟨k + d, by omega⟩)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
        have hlt_ab := hstep_nat (d + 1) a.1 (by omega) (by omega)
        have hb_eq : (⟨a.1 + (d + 1), by omega⟩ : Fin (m + 1)) = b := Fin.ext (by dsimp; omega)
        simpa [hb_eq] using hlt_ab
      have hfin_V : (VFin m hm).carrier.Finite := by
        have hsub : (VFin m hm).carrier ⊆
            insert (1 : ℝ) ((fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) '' Set.Iio (m - 1)) := by
          intro x hx
          rcases mem_VFin_iff.mp hx with rfl | ⟨k, hk, rfl⟩
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩
        exact ((Set.finite_Iio (m - 1)).image _).insert 1 |>.subset hsub
      have hcard_le : (VFin m hm).carrier.ncard ≤ m := by
        have hsub : (VFin m hm).carrier ⊆
            insert (1 : ℝ) ((fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) '' Set.Iio (m - 1)) := by
          intro x hx
          rcases mem_VFin_iff.mp hx with rfl | ⟨k, hk, rfl⟩
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩
        have h1 : (VFin m hm).carrier.ncard ≤
            (insert (1 : ℝ) ((fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) '' Set.Iio (m - 1))).ncard :=
          Set.ncard_le_ncard hsub (((Set.finite_Iio (m - 1)).image _).insert 1)
        have h2 : (insert (1 : ℝ)
            ((fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) '' Set.Iio (m - 1))).ncard ≤
            ((fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) '' Set.Iio (m - 1)).ncard + 1 :=
          Set.ncard_insert_le _ _
        have h3 : ((fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) '' Set.Iio (m - 1)).ncard ≤
            (Set.Iio (m - 1)).ncard := Set.ncard_image_le (Set.finite_Iio (m - 1))
        have h4 : (Set.Iio (m - 1)).ncard = m - 1 := by
          rw [show Set.Iio (m - 1) = (Finset.range (m - 1) : Set ℕ) by ext; simp,
            Set.ncard_coe_finset, Finset.card_range]
        omega
      have hinj_le : m + 1 ≤ (VFin m hm).carrier.ncard := by
        have hrange_sub : Set.range chain ⊆ (VFin m hm).carrier := by
          rintro _ ⟨i, rfl⟩; exact hchain_mem i
        have hcard_range : (Set.range chain).ncard = m + 1 := by
          rw [Set.ncard_range_of_injective hchain_strict.injective, Nat.card_fin]
        rw [← hcard_range]
        exact Set.ncard_le_ncard hrange_sub hfin_V
      omega) h
  simpa [toGFormula_ofGFormula] using h1

end Soundness

end Papers.arxiv_2512_05772
