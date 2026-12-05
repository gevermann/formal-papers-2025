/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.ModIP
public import Papers.arxiv_2501_04859.MultiChoiceILP
public import Papers.arxiv_2501_04859.MultiChoiceILPSlack
public import Papers.arxiv_2501_04859.MultiChoiceILPDP
public import Papers.arxiv_2501_04859.ConfigILP
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of the High-Multiplicity Configuration ILP Solver (`main.tex:545-595`)

This module proves the exact soundness and completeness of `solveRawHMPartitionPad`:
* `Papers.arxiv_2501_04859.solveRawHMPartitionPad_spec`: when `pad` exceeds the configuration
  enumeration and Multi-Choice ILP DP bounds, `solveRawHMPartitionPad` returns a feasible
  multiplicity matrix iff the `HMPartitionInstance` is feasible.
-/

public section

namespace Papers.arxiv_2501_04859

private theorem list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (d : α) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Helper: partition of `Fin m` into fibers by `machineTypeOf` yields exact sums over
`decodeConfigSol`. -/
private theorem decodeConfigSol_correct (I : HMPartitionInstance) (ka : Fin I.d)
    (hcap : I.pMax ^ 2 * (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card ≤
      I.mult ka) (pad : ℕ) {yL : List ℕ}
    (hy_feas : (hmConfigILP I ka hcap pad).IsFeasibleLe fun j => yL.getD j.val 0) :
    let mat := decodeConfigSol (List.ofFn I.p) (List.ofFn I.T) I.pMax ka.val pad yL
    mat.length = I.m ∧
    (∀ row ∈ mat, row.length = I.d) ∧
    I.IsHMModIPRelax ka (fun i k => (mat.getD i []).getD k.val 0) := by
  let thresh := I.pMax ^ 4
  let a := I.p ka
  let psL := List.ofFn I.p
  let TsL := List.ofFn I.T
  let smallCfgs := rawSmallConfigsPad psL thresh pad
  let bigCfgs := rawBigConfigsPad I.d a pad
  let allCfgs := smallCfgs ++ bigCfgs
  let parts := (smallCfgs.map fun cfg => dotNat psL cfg) ++
    (bigCfgs.map fun cfg => thresh + dotNat psL cfg % a)
  let cfgILP := hmConfigILP I ka hcap pad
  have ha_get : psL.getD ka.val 1 = a := by
    rw [list_getD_eq_getElem psL (by simp [psL, ka.isLt]) 1]; simp [psL, a]
  have hcfg_len : ∀ cfg ∈ allCfgs, cfg.length = I.d := by
    intro cfg hcfg
    rcases List.mem_append.mp hcfg with hsm | hbg
    · rcases List.mem_map.mp (List.mem_filter.mp hsm).1 with ⟨code, _, rfl⟩
      rw [decodeDigitsIter_eq, decodeDigits_length]
      exact List.length_ofFn
    · rcases List.mem_map.mp hbg with ⟨code, _, rfl⟩
      rw [decodeDigitsIter_eq, decodeDigits_length]
  obtain ⟨hAy, hparts_y⟩ := (cfgILP.isFeasibleLe_iff _).mp hy_feas
  have hparts_y' := (cfgILP.satisfiesParts_iff _).mp hparts_y
  have hparts_len : parts.length = allCfgs.length := by simp [parts, allCfgs]
  have hparts_get : ∀ v : Fin cfgILP.n, parts.getD v.val (thresh + a) = (cfgILP.part v).val := by
    intro v
    have hv_lt : v.val < parts.length := by rw [hparts_len]; exact v.isLt
    rw [list_getD_eq_getElem parts hv_lt (thresh + a), hmConfigILP_part_val]
    dsimp only [parts, smallCfgs, bigCfgs, allCfgs, psL, thresh, a]
    by_cases hvs : v.val < (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad).length
    · rw [List.getElem_append_left (by simp [hvs])]
      simp [hvs, List.getElem_append_left hvs]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [hvs, List.getElem_append_right (Nat.le_of_not_lt hvs)]
  have htarget_eq : ∀ q : Fin cfgILP.numParts,
      cfgILP.target q = (TsL.filter fun t => machineTypeOf thresh a t == q.val).length := by
    intro q
    rw [hmConfigILP_target]
    dsimp only [thresh, a, TsL]
    by_cases hqt : q.val < I.pMax ^ 4
    · simp only [hqt, ↓reduceIte]
      congr 1
      refine List.filter_congr fun t _ => ?_
      by_cases ht : t < I.pMax ^ 4
      · simp [machineTypeOf_of_lt ht]
      · rw [machineTypeOf_of_ge (Nat.le_of_not_lt ht), Bool.eq_iff_iff]
        simp only [beq_iff_eq]
        omega
    · simp only [hqt, ↓reduceIte]
      congr 1
      refine List.filter_congr fun t _ => ?_
      by_cases ht : t < I.pMax ^ 4
      · rw [machineTypeOf_of_lt ht, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        omega
      · have hge : I.pMax ^ 4 ≤ t := Nat.le_of_not_lt ht
        rw [machineTypeOf_of_ge hge, Bool.eq_iff_iff]
        simp only [hge, decide_true, Bool.true_and, beq_iff_eq]
        omega
  have hy_le_m : ∀ v : Fin cfgILP.n, yL.getD v.val 0 ≤ I.m := by
    intro v
    have hle_t : yL.getD v.val 0 ≤ cfgILP.target (cfgILP.part v) := by
      rw [← hparts_y' (cfgILP.part v)]
      exact Finset.single_le_sum (f := fun j : Fin cfgILP.n => yL.getD j.val 0)
        (fun _ _ => Nat.zero_le _)
        ((Finset.mem_filter (s := Finset.univ)
          (p := fun j : Fin cfgILP.n => cfgILP.part j = cfgILP.part v)).mpr
            ⟨Finset.mem_univ v, rfl⟩)
    rw [htarget_eq] at hle_t
    exact hle_t.trans ((List.length_filter_le _ _).trans (by simp [TsL]))
  -- Define `cfgsOfType q` for each `q : Fin cfgILP.numParts`
  let cfgsOfType : ℕ → List (List ℕ) := fun τ =>
    ((List.range allCfgs.length).filter fun v => parts.getD v (thresh + a) == τ).flatMap fun v =>
      List.replicate (min I.m (yL.getD v 0)) (allCfgs.getD v (List.replicate I.d 0))
  have hcfgsOfType_len : ∀ q : Fin cfgILP.numParts,
      (cfgsOfType q.val).length = cfgILP.target q := by
    intro q
    dsimp only [cfgsOfType]
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← hparts_y' q, Finset.sum_filter]
    have hmap_ofFn :
        (((List.range allCfgs.length).filter fun v => parts.getD v (thresh + a) == q.val).map
            fun v => min I.m (yL.getD v 0)).sum =
          (List.ofFn fun v : Fin cfgILP.n =>
            if cfgILP.part v = q then yL.getD v.val 0 else 0).sum := by
      have hgen : ∀ (l : List (Fin cfgILP.n)),
          ((l.filter fun v => parts.getD v.val (thresh + a) == q.val).map
              fun v => min I.m (yL.getD v.val 0)).sum =
            (l.map fun v => if cfgILP.part v = q then yL.getD v.val 0 else 0).sum := by
        intro l
        induction l with
        | nil => simp
        | cons v rest ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons, hparts_get v]
          by_cases hvq : cfgILP.part v = q
          · simp only [hvq, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
              Nat.min_eq_right (hy_le_m v), ih]
          · have h0 : ((cfgILP.part v).val == q.val) = false := by
              rw [beq_eq_false_iff_ne]; intro heq; exact hvq (Fin.ext heq)
            simp only [hvq, h0, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
      have hrange : List.range allCfgs.length = (List.finRange cfgILP.n).map Fin.val := by
        refine List.ext_getElem (by simp [cfgILP, hmConfigILP_n, allCfgs, smallCfgs, bigCfgs,
          psL, thresh, a]) fun i h1 h2 => by simp
      have hfilt_map :
          (((List.finRange cfgILP.n).map Fin.val).filter fun v =>
              parts.getD v (thresh + a) == q.val).map (fun v => min I.m (yL.getD v 0)) =
            ((List.finRange cfgILP.n).filter fun v =>
              parts.getD v.val (thresh + a) == q.val).map (fun v => min I.m (yL.getD v.val 0)) := by
        rw [List.filter_map, List.map_map]
        rfl
      rw [hrange, hfilt_map, hgen (List.finRange cfgILP.n)]
      congr 1
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    rw [hmap_ofFn, List.sum_ofFn]
  have hcfgsOfType_mem : ∀ (q : Fin cfgILP.numParts) (cfg : List ℕ),
      cfg ∈ cfgsOfType q.val →
        cfg ∈ allCfgs ∧
        (q.val < thresh → dotNat psL cfg = q.val) ∧
        (thresh ≤ q.val → dotNat psL cfg % a = q.val - thresh) := by
    intro q cfg hcfg
    rcases List.mem_flatMap.mp hcfg with ⟨v, hvF, hrep⟩
    have hv_lt : v < allCfgs.length := List.mem_range.mp (List.mem_filter.mp hvF).1
    have hv_part : parts.getD v (thresh + a) = q.val := by
      simpa using (List.mem_filter.mp hvF).2
    have hcfg_eq : cfg = allCfgs[v] := by
      rw [(List.mem_replicate.mp hrep).2, list_getD_eq_getElem allCfgs hv_lt]
    rw [hcfg_eq]
    have hpart_v := hparts_get ⟨v, hv_lt⟩
    rw [hv_part, hmConfigILP_part_val] at hpart_v
    refine ⟨List.getElem_mem hv_lt, fun hlt => ?_, fun hge => ?_⟩
    · dsimp only [allCfgs, smallCfgs, bigCfgs, psL, thresh, a] at hpart_v hlt ⊢
      by_cases hvs : v < (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad).length
      · simp only [hvs, ↓reduceIte] at hpart_v; exact hpart_v.symm
      · simp only [hvs, ↓reduceIte] at hpart_v; omega
    · dsimp only [allCfgs, smallCfgs, bigCfgs, psL, thresh, a] at hpart_v hge ⊢
      by_cases hvs : v < (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad).length
      · simp only [hvs, ↓reduceIte] at hpart_v
        have hmem_s : (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad ++
            rawBigConfigsPad I.d (I.p ka) pad)[v] ∈
            rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad := by
          rw [List.getElem_append_left hvs]; exact List.getElem_mem hvs
        have hdot_lt : dotNat (List.ofFn I.p)
            (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad ++
              rawBigConfigsPad I.d (I.p ka) pad)[v] < I.pMax ^ 4 :=
          dotNat_lt_of_mem_rawSmallConfigsPad hmem_s
        omega
      · simp only [hvs, ↓reduceIte] at hpart_v; omega
  -- Helper: sum of `f cfg` over `cfgsOfType q` equals `∑_{v : part v = q} y v * f (allCfgs[v])`
  have hsum_cfgsOfType : ∀ (q : Fin cfgILP.numParts) (f : List ℕ → ℕ),
      ((cfgsOfType q.val).map f).sum =
        ∑ v : Fin cfgILP.n with cfgILP.part v = q,
          f allCfgs[v.val] * yL.getD v.val 0 := by
    intro q f
    dsimp only [cfgsOfType]
    have hmap_flat : ∀ (l : List ℕ) (g : ℕ → List (List ℕ)),
        ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
      intro l g
      induction l with
      | nil => simp
      | cons x t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [hmap_flat]
    have hinner : ∀ v : ℕ,
        ((List.replicate (min I.m (yL.getD v 0))
          (allCfgs.getD v (List.replicate I.d 0))).map f).sum =
          f (allCfgs.getD v (List.replicate I.d 0)) * min I.m (yL.getD v 0) := fun v => by
      rw [List.map_replicate, List.sum_replicate, smul_eq_mul, mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_filter]
    have hrange : List.range allCfgs.length = (List.finRange cfgILP.n).map Fin.val := by
      refine List.ext_getElem (by
        simp [cfgILP, hmConfigILP_n, allCfgs, smallCfgs, bigCfgs, psL, thresh, a])
        fun i h1 h2 => by simp
    have hfilt_map :
        (((List.finRange cfgILP.n).map Fin.val).filter fun v =>
            parts.getD v (thresh + a) == q.val).map
          (fun v => f (allCfgs.getD v (List.replicate I.d 0)) * min I.m (yL.getD v 0)) =
        ((List.finRange cfgILP.n).filter fun v =>
            parts.getD v.val (thresh + a) == q.val).map
          (fun v => f (allCfgs.getD v.val (List.replicate I.d 0)) * min I.m (yL.getD v.val 0)) := by
      rw [List.filter_map, List.map_map]; rfl
    rw [hrange, hfilt_map]
    have hgen : ∀ (l : List (Fin cfgILP.n)),
        ((l.filter fun v => parts.getD v.val (thresh + a) == q.val).map
            fun v => f (allCfgs.getD v.val (List.replicate I.d 0)) *
              min I.m (yL.getD v.val 0)).sum =
          (l.map fun v =>
            if cfgILP.part v = q then f allCfgs[v.val] * yL.getD v.val 0 else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons v rest ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons, hparts_get v]
        by_cases hvq : cfgILP.part v = q
        · simp only [hvq, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
            Nat.min_eq_right (hy_le_m v), ih]
          rw [list_getD_eq_getElem allCfgs v.isLt (List.replicate I.d 0)]
          rfl
        · have h0 : ((cfgILP.part v).val == q.val) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hvq (Fin.ext heq)
          simp only [hvq, h0, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
    rw [hgen (List.finRange cfgILP.n)]
    have hofFn : (List.finRange cfgILP.n).map
        (fun v => if cfgILP.part v = q then f allCfgs[v.val] * yL.getD v.val 0 else 0) =
        List.ofFn (fun v : Fin cfgILP.n =>
          if cfgILP.part v = q then f allCfgs[v.val] * yL.getD v.val 0 else 0) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    rw [hofFn, List.sum_ofFn]
  -- Now relate the decoded matrix rows to `cfgsOfType` via the bijection `(i ↦ (type i, rank i))`.
  let typeOf : Fin I.m → Fin cfgILP.numParts := fun i =>
    ⟨machineTypeOf thresh a (I.T i), by
      rw [hmConfigILP_numParts]
      dsimp only [thresh, a]
      by_cases hTi : I.T i < I.pMax ^ 4
      · rw [machineTypeOf_of_lt hTi]; omega
      · rw [machineTypeOf_of_ge (Nat.le_of_not_lt hTi)]
        have := Nat.mod_lt (I.T i) (I.hp ka); omega⟩
  let rankOf : Fin I.m → ℕ := fun i =>
    ((TsL.take i.val).filter fun t => machineTypeOf thresh a t == (typeOf i).val).length
  have hrank_eq_card : ∀ i : Fin I.m,
      rankOf i = (Finset.univ.filter fun i' : Fin I.m =>
        i'.val < i.val ∧ typeOf i' = typeOf i).card := by
    intro i
    dsimp only [rankOf]
    have htake : TsL.take i.val = List.ofFn fun s : Fin i.val => I.T ⟨s.val, by omega⟩ := by
      refine List.ext_getElem (by simp [TsL]) fun s h1 h2 => by
        simp [TsL]
    rw [htake, filter_length_ofFn]
    refine Finset.card_bij (fun s _ => (⟨s.val, by omega⟩ : Fin I.m)) ?_ ?_ ?_
    · intro s hs
      have hpred := (Finset.mem_filter.mp hs).2
      simp only [beq_iff_eq] at hpred
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt, Fin.ext hpred⟩
    · intro s₁ _ s₂ _ h; exact Fin.ext (congrArg (Fin.val (n := I.m)) h)
    · intro i' hi'
      obtain ⟨hilt, hteq⟩ := (Finset.mem_filter.mp hi').2
      refine ⟨⟨i'.val, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      simp only [beq_iff_eq]
      exact congrArg Fin.val hteq
  have hrank_lt : ∀ i : Fin I.m, rankOf i < cfgILP.target (typeOf i) := by
    intro i
    rw [hrank_eq_card i, htarget_eq (typeOf i), filter_length_ofFn]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun i' hi' => ?_, fun heq => ?_⟩
    · have hteq := (Finset.mem_filter.mp hi').2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [beq_iff_eq]; exact congrArg Fin.val hteq⟩
    · have hmem : i ∈ Finset.univ.filter fun i' : Fin I.m =>
          (machineTypeOf thresh a (I.T i') == (typeOf i).val) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [typeOf]⟩
      rw [← heq] at hmem
      have := (Finset.mem_filter.mp hmem).2.1
      omega
  have hrank_bij : ∀ q : Fin cfgILP.numParts,
      ∀ (f : List ℕ → ℕ),
        (∑ i : Fin I.m with typeOf i = q,
            f ((cfgsOfType q.val).getD (rankOf i) (List.replicate I.d 0))) =
          ((cfgsOfType q.val).map f).sum := by
    intro q f
    have hlen_q : (cfgsOfType q.val).length = cfgILP.target q := hcfgsOfType_len q
    have hsum_range :
        ((cfgsOfType q.val).map f).sum =
          ∑ r : Fin (cfgILP.target q), f ((cfgsOfType q.val)[r.val]'(by omega)) := by
      have hlist : (cfgsOfType q.val).map f =
          List.ofFn fun r : Fin (cfgILP.target q) => f ((cfgsOfType q.val)[r.val]'(by omega)) := by
        refine List.ext_getElem (by simp [hlen_q]) fun r h1 h2 => by simp
      rw [hlist, List.sum_ofFn]
    rw [hsum_range]
    refine Finset.sum_bij
      (fun i hi => (⟨rankOf i, by
        have hq : typeOf i = q := (Finset.mem_filter.mp hi).2
        rw [← hq]; exact hrank_lt i⟩ : Fin (cfgILP.target q)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have hq1 : typeOf i₁ = q := (Finset.mem_filter.mp hi₁).2
      have hq2 : typeOf i₂ = q := (Finset.mem_filter.mp hi₂).2
      have hr_eq : rankOf i₁ = rankOf i₂ := congrArg Fin.val heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hss :
            (Finset.univ.filter fun i' : Fin I.m => i'.val < i₁.val ∧ typeOf i' = typeOf i₁) ⊂
            (Finset.univ.filter fun i' : Fin I.m => i'.val < i₂.val ∧ typeOf i' = typeOf i₂) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i' hi' => ?_, fun h => ?_⟩
          · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi').2
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.lt_trans h1 hlt, h2.trans (hq1.trans hq2.symm)⟩
          · have hm : i₁ ∈ Finset.univ.filter fun i' : Fin I.m =>
                i'.val < i₂.val ∧ typeOf i' = typeOf i₂ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hq1.trans hq2.symm⟩
            rw [← h] at hm
            exact (lt_irrefl i₁.val) (Finset.mem_filter.mp hm).2.1
        have hlt_c := Finset.card_lt_card hss
        rw [← hrank_eq_card i₁, ← hrank_eq_card i₂] at hlt_c
        omega
      · have hss :
            (Finset.univ.filter fun i' : Fin I.m => i'.val < i₂.val ∧ typeOf i' = typeOf i₂) ⊂
            (Finset.univ.filter fun i' : Fin I.m => i'.val < i₁.val ∧ typeOf i' = typeOf i₁) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i' hi' => ?_, fun h => ?_⟩
          · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi').2
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.lt_trans h1 hgt, h2.trans (hq2.trans hq1.symm)⟩
          · have hm : i₂ ∈ Finset.univ.filter fun i' : Fin I.m =>
                i'.val < i₁.val ∧ typeOf i' = typeOf i₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hq2.trans hq1.symm⟩
            rw [← h] at hm
            exact (lt_irrefl i₂.val) (Finset.mem_filter.mp hm).2.1
        have hlt_c := Finset.card_lt_card hss
        rw [← hrank_eq_card i₁, ← hrank_eq_card i₂] at hlt_c
        omega
    · intro r _
      -- Injective map from fiber of size `cfgILP.target q` into `Fin (cfgILP.target q)` is surj.
      let fib := Finset.univ.filter fun i : Fin I.m => typeOf i = q
      have hfib_card : fib.card = cfgILP.target q := by
        dsimp only [fib]
        rw [htarget_eq q, filter_length_ofFn]
        exact congrArg Finset.card (by ext i; simp [Fin.ext_iff, typeOf])
      let g : Fin I.m → Fin (cfgILP.target q) := fun i =>
        if h : typeOf i = q then ⟨rankOf i, by rw [← h]; exact hrank_lt i⟩ else r
      have hinj : Set.InjOn g fib := by
        intro i₁ hi₁ i₂ hi₂ heq
        have hq1 : typeOf i₁ = q := (Finset.mem_filter.mp hi₁).2
        have hq2 : typeOf i₂ = q := (Finset.mem_filter.mp hi₂).2
        have hr_eq : rankOf i₁ = rankOf i₂ := by
          have := congrArg Fin.val heq
          simpa [g, hq1, hq2] using this
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hss :
              (Finset.univ.filter fun i' : Fin I.m => i'.val < i₁.val ∧ typeOf i' = typeOf i₁) ⊂
              (Finset.univ.filter fun i' : Fin I.m => i'.val < i₂.val ∧ typeOf i' = typeOf i₂) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i' hi' => ?_, fun h => ?_⟩
            · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi').2
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Nat.lt_trans h1 hlt, h2.trans (hq1.trans hq2.symm)⟩
            · have hm : i₁ ∈ Finset.univ.filter fun i' : Fin I.m =>
                  i'.val < i₂.val ∧ typeOf i' = typeOf i₂ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hq1.trans hq2.symm⟩
              rw [← h] at hm; exact (lt_irrefl i₁.val) (Finset.mem_filter.mp hm).2.1
          have hlt_c := Finset.card_lt_card hss
          rw [← hrank_eq_card i₁, ← hrank_eq_card i₂] at hlt_c; omega
        · have hss :
              (Finset.univ.filter fun i' : Fin I.m => i'.val < i₂.val ∧ typeOf i' = typeOf i₂) ⊂
              (Finset.univ.filter fun i' : Fin I.m => i'.val < i₁.val ∧ typeOf i' = typeOf i₁) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i' hi' => ?_, fun h => ?_⟩
            · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi').2
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Nat.lt_trans h1 hgt, h2.trans (hq2.trans hq1.symm)⟩
            · have hm : i₂ ∈ Finset.univ.filter fun i' : Fin I.m =>
                  i'.val < i₁.val ∧ typeOf i' = typeOf i₁ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hq2.trans hq1.symm⟩
              rw [← h] at hm; exact (lt_irrefl i₂.val) (Finset.mem_filter.mp hm).2.1
          have hlt_c := Finset.card_lt_card hss
          rw [← hrank_eq_card i₁, ← hrank_eq_card i₂] at hlt_c; omega
      have himg : fib.image g = Finset.univ :=
        Finset.eq_univ_of_card _
          (by rw [Finset.card_image_of_injOn hinj, hfib_card, Fintype.card_fin])
      have hr_mem : r ∈ fib.image g := by rw [himg]; exact Finset.mem_univ r
      rcases Finset.mem_image.mp hr_mem with ⟨i, hi_fib, hgi⟩
      have hqi : typeOf i = q := (Finset.mem_filter.mp hi_fib).2
      refine ⟨i, hi_fib, ?_⟩
      simpa [g, hqi] using hgi
    · intro i hi
      have hqi : typeOf i = q := (Finset.mem_filter.mp hi).2
      have hlt : rankOf i < (cfgsOfType q.val).length := by
        rw [hlen_q, ← hqi]; exact hrank_lt i
      rw [list_getD_eq_getElem (cfgsOfType q.val) hlt (List.replicate I.d 0)]
  -- Conclude all properties of `mat = decodeConfigSol ...`
  intro mat
  have hmat_len : mat.length = I.m := by
    dsimp only [mat]; rw [decodeConfigSol_length, List.length_ofFn]
  have hmat_row : ∀ i : Fin I.m,
      mat.getD i.val [] = (cfgsOfType (typeOf i).val).getD (rankOf i) (List.replicate I.d 0) := by
    intro i
    dsimp only [mat]
    rw [decodeConfigSol_eq_map]
    rw [list_getD_eq_getElem _ (by simp [i.isLt]) []]
    simp only [List.length_ofFn, List.getElem_map, List.getElem_range]
    have ha_get' : (List.ofFn I.p).getD ka.val 1 = I.p ka := ha_get
    rw [ha_get', list_getD_eq_getElem (List.ofFn I.T) (by simp [i.isLt]) 0]
    simp only [List.getElem_ofFn, Fin.eta]
    rfl
  have hmat_row_mem : ∀ i : Fin I.m, mat.getD i.val [] ∈ cfgsOfType (typeOf i).val := by
    intro i
    rw [hmat_row i]
    have hlt : rankOf i < (cfgsOfType (typeOf i).val).length := by
      rw [hcfgsOfType_len (typeOf i)]; exact hrank_lt i
    rw [list_getD_eq_getElem _ hlt (List.replicate I.d 0)]
    exact List.getElem_mem hlt
  have hmat_dot : ∀ i : Fin I.m,
      matLoad I.p (fun i k => (mat.getD i.val []).getD k.val 0) i =
        dotNat psL (mat.getD i.val []) := by
    intro i
    have hlen_i : (mat.getD i.val []).length = I.d :=
      hcfg_len _ (hcfgsOfType_mem (typeOf i) _ (hmat_row_mem i)).1
    have hofFn : mat.getD i.val [] =
        List.ofFn fun k : Fin I.d => (mat.getD i.val []).getD k.val 0 := by
      refine List.ext_getElem (by rw [List.length_ofFn]; exact hlen_i) fun k hk1 hk2 => ?_
      simp only [List.getElem_ofFn]
      rw [list_getD_eq_getElem _ hk1 0]
    rw [matLoad_eq]
    conv_rhs => rw [hofFn]
    dsimp only [psL]
    exact (dotNat_ofFn I.p fun k => (mat.getD i.val []).getD k.val 0).symm
  refine ⟨hmat_len, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro row hrow
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hrow
    have hi : idx < I.m := by simpa [hmat_len] using hidx_lt
    have hget : mat[idx]'hidx_lt = mat.getD idx [] := (list_getD_eq_getElem mat hidx_lt []).symm
    rw [hget]
    exact hcfg_len _ (hcfgsOfType_mem (typeOf ⟨idx, hi⟩) _ (hmat_row_mem ⟨idx, hi⟩)).1
  · intro i hTi
    rw [hmat_dot i]
    have ht_eq : (typeOf i).val = I.T i := machineTypeOf_of_lt hTi
    have ht_lt : (typeOf i).val < thresh := ht_eq ▸ hTi
    have h1 := (hcfgsOfType_mem (typeOf i) _ (hmat_row_mem i)).2.1 ht_lt
    rwa [ht_eq] at h1
  · intro i hTi
    rw [hmat_dot i]
    have ht_eq : (typeOf i).val = thresh + I.T i % a := machineTypeOf_of_ge hTi
    have ht_ge : thresh ≤ (typeOf i).val := by rw [ht_eq]; omega
    have h1 := (hcfgsOfType_mem (typeOf i) _ (hmat_row_mem i)).2.2 ht_ge
    have hsub : (typeOf i).val - thresh = I.T i % a := by rw [ht_eq]; omega
    rw [hsub] at h1
    exact h1
  · -- Small pivot count bound (row `I.d` of `cfgILP`)
    have hrow_d := hAy ⟨I.d, Nat.lt_succ_self I.d⟩
    rw [cfgILP.evalA_eq] at hrow_d
    have hsum_sm :
        (∑ i : Fin I.m with I.T i < thresh, (mat.getD i.val []).getD ka.val 0) =
          ∑ v : Fin cfgILP.n,
            (if v.val < smallCfgs.length then allCfgs[v.val].getD ka.val 0 else 0) *
              yL.getD v.val 0 := by
      have hfib :
          (∑ i : Fin I.m with I.T i < thresh, (mat.getD i.val []).getD ka.val 0) =
            ∑ q : Fin cfgILP.numParts with q.val < thresh,
              ∑ i : Fin I.m with typeOf i = q, (mat.getD i.val []).getD ka.val 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := typeOf)]
        · refine Finset.sum_congr rfl fun q hq => Finset.sum_congr ?_ fun _ _ => rfl
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hteq
          have hqlt := (Finset.mem_filter.mp hq).2
          rw [← hteq] at hqlt
          by_cases h : I.T i < thresh
          · exact h
          · have hge := machineTypeOf_of_ge (a := a) (Nat.le_of_not_lt h)
            change machineTypeOf thresh a (I.T i) < thresh at hqlt
            omega
        · intro i hi
          have hTi := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change machineTypeOf thresh a (I.T i) < thresh
            rw [machineTypeOf_of_lt hTi]; exact hTi⟩
      rw [hfib]
      have hrew : ∀ q : Fin cfgILP.numParts,
          ∑ i : Fin I.m with typeOf i = q, (mat.getD i.val []).getD ka.val 0 =
            ∑ v : Fin cfgILP.n with cfgILP.part v = q,
              allCfgs[v.val].getD ka.val 0 * yL.getD v.val 0 := fun q => by
        have h1 : ∑ i : Fin I.m with typeOf i = q, (mat.getD i.val []).getD ka.val 0 =
            ∑ i : Fin I.m with typeOf i = q,
              ((cfgsOfType q.val).getD (rankOf i) (List.replicate I.d 0)).getD ka.val 0 :=
          Finset.sum_congr rfl fun i hi => by
            rw [hmat_row i, (Finset.mem_filter.mp hi).2]
        rw [h1, hrank_bij q (fun cfg => cfg.getD ka.val 0), hsum_cfgsOfType q]
      simp_rw [hrew]
      rw [← Finset.sum_fiberwise Finset.univ cfgILP.part]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hqt : q.val < thresh
      · simp only [hqt, ↓reduceIte]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hpv : cfgILP.part v = q := (Finset.mem_filter.mp hv).2
        have hvs : v.val < smallCfgs.length := by
          by_contra hnot
          have hval : (cfgILP.part v).val = thresh + dotNat psL allCfgs[v.val] % a := by
            rw [hmConfigILP_part_val]
            dsimp only [smallCfgs, bigCfgs, allCfgs, psL, thresh, a] at hnot ⊢
            simp [hnot]
          rw [hpv] at hval; omega
        simp [hvs]
      · simp only [hqt, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun v hv => ?_
        have hpv : cfgILP.part v = q := (Finset.mem_filter.mp hv).2
        have hnot : ¬ v.val < smallCfgs.length := by
          intro hvs
          have hmem : allCfgs[v.val] ∈ smallCfgs := by
            rw [List.getElem_append_left hvs]; exact List.getElem_mem hvs
          have hdot : dotNat psL allCfgs[v.val] < thresh :=
            dotNat_lt_of_mem_rawSmallConfigsPad hmem
          have hval : (cfgILP.part v).val = dotNat psL allCfgs[v.val] := by
            rw [hmConfigILP_part_val]
            dsimp only [smallCfgs, bigCfgs, allCfgs, psL, thresh, a] at hvs ⊢
            simp [hvs]
          rw [hpv] at hval; omega
        simp [hnot]
    have hint : ((∑ i : Fin I.m with I.T i < thresh, (mat.getD i.val []).getD ka.val 0 : ℕ) : ℤ) ≤
        ((I.mult ka - I.pMax ^ 2 *
          (Finset.univ.filter fun i : Fin I.m => thresh ≤ I.T i).card : ℕ) : ℤ) := by
      rw [hsum_sm]
      push_cast
      have heqA :
          ∑ v : Fin cfgILP.n,
              (if v.val < smallCfgs.length then (allCfgs[v.val].getD ka.val 0 : ℤ) else 0) *
                (yL.getD v.val 0 : ℤ) =
            ∑ v : Fin cfgILP.n, cfgILP.A ⟨I.d, Nat.lt_succ_self I.d⟩ v * (yL.getD v.val 0 : ℤ) := by
        have hA_d : ∀ v : Fin cfgILP.n,
            cfgILP.A ⟨I.d, Nat.lt_succ_self I.d⟩ v =
              if v.val < smallCfgs.length then (allCfgs[v.val].getD ka.val 0 : ℤ) else 0 :=
          fun v => by
            rw [hmConfigILP_A]
            simp only [Nat.lt_irrefl, ↓reduceIte]
            rfl
        refine Finset.sum_congr rfl fun v _ => by rw [hA_d v]
      rw [heqA]
      rw [hmConfigILP_b] at hrow_d
      simpa [thresh] using hrow_d
    have hnat : (∑ i : Fin I.m with I.T i < thresh, (mat.getD i.val []).getD ka.val 0) ≤
        I.mult ka - I.pMax ^ 2 * (Finset.univ.filter fun i : Fin I.m => thresh ≤ I.T i).card :=
      Int.ofNat_le.mp hint
    dsimp only [thresh] at hnat
    omega
  · -- Per-size capacity bound (row `k` of `cfgILP`)
    intro k
    have hrow_k := hAy ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    rw [cfgILP.evalA_eq] at hrow_k
    have hsum_k :
        (∑ i : Fin I.m, (mat.getD i.val []).getD k.val 0) =
          ∑ v : Fin cfgILP.n, allCfgs[v.val].getD k.val 0 * yL.getD v.val 0 := by
      rw [← Finset.sum_fiberwise Finset.univ typeOf, ← Finset.sum_fiberwise Finset.univ cfgILP.part]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : ∑ i : Fin I.m with typeOf i = q, (mat.getD i.val []).getD k.val 0 =
          ∑ i : Fin I.m with typeOf i = q,
            ((cfgsOfType q.val).getD (rankOf i) (List.replicate I.d 0)).getD k.val 0 :=
        Finset.sum_congr rfl fun i hi => by
          rw [hmat_row i, (Finset.mem_filter.mp hi).2]
      rw [h1, hrank_bij q (fun cfg => cfg.getD k.val 0), hsum_cfgsOfType q]
    have hint : ((∑ i : Fin I.m, (mat.getD i.val []).getD k.val 0 : ℕ) : ℤ) ≤ (I.mult k : ℤ) := by
      rw [hsum_k]
      push_cast
      have heqA :
          ∑ v : Fin cfgILP.n, (allCfgs[v.val].getD k.val 0 : ℤ) * (yL.getD v.val 0 : ℤ) =
            ∑ v : Fin cfgILP.n, cfgILP.A ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ v *
              (yL.getD v.val 0 : ℤ) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hmConfigILP_A]
        simp [k.isLt, allCfgs, smallCfgs, bigCfgs, psL, thresh, a]
      rw [heqA]
      rw [hmConfigILP_b] at hrow_k
      simpa [k.isLt] using hrow_k
    exact Int.ofNat_le.mp hint

/-- Completeness direction: any bounded `IsHMModIPRelax` solution yields a feasible solution to
`hmConfigILP I ka hcap pad` once `pad ≥ I.pMax ^ (4 * I.d)`. -/
private theorem hmConfigILP_feasible_of_relax (I : HMPartitionInstance) (ka : Fin I.d)
    {x : Fin I.m → Fin I.d → ℕ} (hx : I.IsHMModIPRelax ka x)
    {pad : ℕ} (hpad_cfg : (I.pMax ^ 4) ^ I.d ≤ pad) :
    have hcap : I.pMax ^ 2 * (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card ≤
        I.mult ka := by have := hx.small_pivot_le; omega
    ∃ y : Fin (hmConfigILP I ka hcap pad).n → ℕ, (hmConfigILP I ka hcap pad).IsFeasibleLe y := by
  intro hcap
  obtain ⟨hx', hsm_lt, hbg_lt⟩ := I.relax_bounded hx
  set x' : Fin I.m → Fin I.d → ℕ := fun i k =>
    if I.T i < I.pMax ^ 4 then x i k else x i k % I.p ka
  let thresh := I.pMax ^ 4
  let a := I.p ka
  let psL := List.ofFn I.p
  let smallCfgs := rawSmallConfigsPad psL thresh pad
  let bigCfgs := rawBigConfigsPad I.d a pad
  let allCfgs := smallCfgs ++ bigCfgs
  let cfgILP := hmConfigILP I ka hcap pad
  have ha_le_thresh : a ≤ thresh :=
    (I.le_pMax ka).trans (Nat.le_self_pow (by decide : 4 ≠ 0) I.pMax)
  have hpad_big : a ^ I.d ≤ pad := (Nat.pow_le_pow_left ha_le_thresh I.d).trans hpad_cfg
  -- For each machine `i`, locate its configuration index `varOf i : Fin cfgILP.n`
  have hex_var : ∀ i : Fin I.m,
      ∃ v : Fin cfgILP.n,
        allCfgs[v.val] = List.ofFn (x' i) ∧
        (v.val < smallCfgs.length ↔ I.T i < thresh) ∧
        (cfgILP.part v).val = machineTypeOf thresh a (I.T i) := by
    intro i
    by_cases hTi : I.T i < thresh
    · let rowL := List.ofFn (x' i)
      let code := encodeDigits thresh rowL
      have hrow_lt : ∀ u ∈ rowL, u < thresh := by
        intro u hu
        rcases List.mem_ofFn.mp hu with ⟨k, rfl⟩
        exact hsm_lt i hTi k
      have hcode_lt : code < thresh ^ I.d := by
        simpa [rowL] using encodeDigits_lt hrow_lt
      have hdec : decodeDigitsIter psL.length thresh code = rowL := by
        simp only [psL, List.length_ofFn]
        rw [decodeDigitsIter_eq]
        have h := decodeDigits_encodeDigits hrow_lt
        simpa [rowL, code] using h
      have hdot : dotNat psL rowL = I.T i := by
        rw [dotNat_ofFn, ← matLoad_eq]; exact hx'.small_eq i hTi
      have hmem_s : rowL ∈ smallCfgs := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨code, ?_, hdec⟩, by simp [hdot, hTi]⟩
        rw [List.mem_range, show psL.length = I.d from List.length_ofFn, Nat.min_eq_right hpad_cfg]
        exact hcode_lt
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_s
      let v : Fin cfgILP.n := ⟨idx, Nat.lt_of_lt_of_le hidx_lt (by
        rw [hmConfigILP_n]; simp [smallCfgs, psL, thresh])⟩
      refine ⟨v, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hidx_lt]; exact hidx_eq
      · simp [v, hidx_lt, hTi]
      · rw [hmConfigILP_part_val, machineTypeOf_of_lt hTi]
        dsimp only [allCfgs, smallCfgs, bigCfgs, psL, thresh, a, v] at hidx_lt hidx_eq hdot ⊢
        simp only [hidx_lt, ↓reduceIte]
        rw [List.getElem_append_left hidx_lt, hidx_eq, hdot]
    · have hge : thresh ≤ I.T i := Nat.le_of_not_lt hTi
      let rowL := List.ofFn (x' i)
      let code := encodeDigits a rowL
      have hrow_lt : ∀ u ∈ rowL, u < a := by
        intro u hu
        rcases List.mem_ofFn.mp hu with ⟨k, rfl⟩
        exact hbg_lt i hge k
      have hcode_lt : code < a ^ I.d := by
        simpa [rowL] using encodeDigits_lt hrow_lt
      have hdec : decodeDigitsIter I.d a code = rowL := by
        rw [decodeDigitsIter_eq]
        have h := decodeDigits_encodeDigits hrow_lt
        simpa [rowL, code] using h
      have hdot : dotNat psL rowL % a = I.T i % a := by
        rw [dotNat_ofFn, ← matLoad_eq]; exact hx'.big_modEq i hge
      have hmem_b : rowL ∈ bigCfgs := by
        refine List.mem_map.mpr ⟨code, ?_, hdec⟩
        rw [List.mem_range, Nat.min_eq_right hpad_big]; exact hcode_lt
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_b
      let v : Fin cfgILP.n := ⟨smallCfgs.length + idx, by
        rw [hmConfigILP_n, List.length_append]
        dsimp only [smallCfgs, bigCfgs, psL, thresh, a] at hidx_lt ⊢
        omega⟩
      refine ⟨v, ?_, ?_, ?_⟩
      · dsimp only [v]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa using hidx_eq
      · simp [v, hTi]
      · rw [hmConfigILP_part_val, machineTypeOf_of_ge hge]
        dsimp only [allCfgs, smallCfgs, bigCfgs, psL, thresh, a, v] at hidx_lt hidx_eq hdot ⊢
        have hnot : ¬ (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad).length + idx <
            (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad).length := by omega
        simp only [hnot, ↓reduceIte]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [hidx_eq] using hdot
  choose varOf hvar_eq hvar_sm hvar_part using hex_var
  let y : Fin cfgILP.n → ℕ := fun v => (Finset.univ.filter fun i : Fin I.m => varOf i = v).card
  refine ⟨y, (cfgILP.isFeasibleLe_iff y).mpr
    ⟨fun r => ?_, (cfgILP.satisfiesParts_iff y).mpr fun q => ?_⟩⟩
  · -- Linear inequalities `A y ≤ b`
    rw [cfgILP.evalA_eq]
    have hsum_fiber : ∀ (f : Fin cfgILP.n → ℤ),
        ∑ v : Fin cfgILP.n, f v * (y v : ℤ) = ∑ i : Fin I.m, f (varOf i) := by
      intro f
      rw [← Finset.sum_fiberwise Finset.univ varOf (fun i => f (varOf i))]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hconst : ∑ i : Fin I.m with varOf i = v, f (varOf i) =
          ∑ _i : Fin I.m with varOf _i = v, f v :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_fiber (cfgILP.A r)]
    have hA_apply : ∀ (r : Fin cfgILP.d) (j : Fin cfgILP.n),
        cfgILP.A r j =
          if r.val < I.d then (allCfgs[j.val].getD r.val 0 : ℤ)
          else if j.val < smallCfgs.length then (allCfgs[j.val].getD ka.val 0 : ℤ) else 0 :=
      fun _ _ => rfl
    by_cases hrd : r.val < I.d
    · have hterm : ∀ i : Fin I.m, cfgILP.A r (varOf i) = (x' i ⟨r.val, hrd⟩ : ℤ) := fun i => by
        rw [hA_apply r (varOf i)]
        simp only [hrd, ↓reduceIte, hvar_eq i]
        rw [list_getD_eq_getElem (List.ofFn (x' i)) (by simp [hrd]) 0]; simp
      simp_rw [hterm]
      have hcast : ∑ i : Fin I.m, (x' i ⟨r.val, hrd⟩ : ℤ) =
          ((∑ i : Fin I.m, x' i ⟨r.val, hrd⟩ : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, hmConfigILP_b]
      simpa [hrd] using Int.ofNat_le.mpr (hx'.col_le ⟨r.val, hrd⟩)
    · have hterm : ∀ i : Fin I.m, cfgILP.A r (varOf i) =
          if I.T i < thresh then (x' i ka : ℤ) else 0 := fun i => by
        rw [hA_apply r (varOf i)]
        simp only [hrd, ↓reduceIte, hvar_eq i]
        by_cases hTi : I.T i < thresh
        · have hvs : (varOf i).val < smallCfgs.length := (hvar_sm i).mpr hTi
          simp only [hvs, hTi, ↓reduceIte]
          rw [list_getD_eq_getElem (List.ofFn (x' i)) (by simp [ka.isLt]) 0]; simp
        · have hnot : ¬ (varOf i).val < smallCfgs.length := fun h => hTi ((hvar_sm i).mp h)
          simp [hnot, hTi]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hcast : ∑ i : Fin I.m with I.T i < thresh, (x' i ka : ℤ) =
          ((∑ i : Fin I.m with I.T i < thresh, x' i ka : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast]
      have hle : (∑ i : Fin I.m with I.T i < thresh, x' i ka) ≤
          I.mult ka - I.pMax ^ 2 * (Finset.univ.filter fun i : Fin I.m => thresh ≤ I.T i).card := by
        have := hx'.small_pivot_le; dsimp only [thresh]; omega
      rw [hmConfigILP_b]
      simpa [hrd, thresh] using Int.ofNat_le.mpr hle
  · -- Partition constraints `∑_{v : part v = q} y v = target q`
    have hsum_y : ∑ v : Fin cfgILP.n with cfgILP.part v = q, y v =
        (Finset.univ.filter fun i : Fin I.m => cfgILP.part (varOf i) = q).card := by
      dsimp only [y]
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp
      · intro v₁ _ v₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum_y]
    have htarget : cfgILP.target q =
        (Finset.univ.filter fun i : Fin I.m => machineTypeOf thresh a (I.T i) = q.val).card := by
      have hq_lt : q.val < I.pMax ^ 4 + I.p ka := q.isLt
      rw [hmConfigILP_target]
      dsimp only [thresh, a]
      rw [filter_length_ofFn, filter_length_ofFn]
      split_ifs with hqt
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
        by_cases hTi : I.T i < I.pMax ^ 4
        · simp [machineTypeOf_of_lt hTi]
        · rw [machineTypeOf_of_ge (Nat.le_of_not_lt hTi)]; omega
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq]
        by_cases hTi : I.T i < I.pMax ^ 4
        · rw [machineTypeOf_of_lt hTi]; omega
        · have hge : I.pMax ^ 4 ≤ I.T i := Nat.le_of_not_lt hTi
          rw [machineTypeOf_of_ge hge]
          simp only [hge, true_and]; omega
    rw [htarget]
    congr 1
    ext i
    simp [Fin.ext_iff, hvar_part i]

private theorem rawLiftRelaxToModIP_eq_fin (I : HMPartitionInstance) (ka : Fin I.d)
    {x : Fin I.m → Fin I.d → ℕ} (hx : I.IsHMModIPRelax ka x) :
    let xL := List.ofFn fun i => List.ofFn fun k => x i k
    let lifted := rawLiftRelaxToModIP (List.ofFn I.mult) (List.ofFn I.T) I.pMax xL
    ∃ x' : Fin I.m → Fin I.d → ℕ,
      lifted = (List.ofFn fun i => List.ofFn fun k => x' i k) ∧
      (∀ k : Fin I.d, ∑ i : Fin I.m, x' i k = I.mult k) ∧
      IsModIPMatrix I.p I.pMax I.T ka x' := by
  intro xL lifted
  let thresh := I.pMax ^ 4
  have hrems : ∀ k : Fin I.d,
      ((List.range I.d).map fun r =>
        (List.ofFn I.mult).getD r 0 - (xL.map fun row => row.getD r 0).sum).getD k.val 0 =
      I.mult k - ∑ i : Fin I.m, x i k := by
    intro k
    rw [list_getD_eq_getElem _ (by simp [k.isLt]) 0]
    simp only [List.getElem_map, List.getElem_range]
    rw [list_getD_eq_getElem (List.ofFn I.mult) (by simp [k.isLt]) 0]
    simp only [List.getElem_ofFn]
    have hmap : (xL.map fun row => row.getD k.val 0) = List.ofFn fun i : Fin I.m => x i k := by
      refine List.ext_getElem (by simp [xL]) fun i hi1 hi2 => ?_
      have hi : i < I.m := by simpa using hi2
      simp only [List.getElem_map, List.getElem_ofFn, xL]
      rw [list_getD_eq_getElem (List.ofFn fun k' => x ⟨i, hi⟩ k') (by simp [k.isLt]) 0]; simp
    rw [hmap, List.sum_ofFn]
  dsimp only [lifted]
  rw [rawLiftRelaxToModIP_eq_match]
  simp only [List.length_ofFn]
  cases hfind : (List.range I.m).find? fun i => decide (thresh ≤ (List.ofFn I.T).getD i 0) with
  | none =>
    have hnoBig : ∀ i : Fin I.m, I.T i < thresh := by
      intro i
      have hnot := List.find?_eq_none.mp hfind i.val (List.mem_range.mpr i.isLt)
      rw [list_getD_eq_getElem (List.ofFn I.T) (by simp [i.isLt]) 0] at hnot
      simpa using hnot
    obtain ⟨hcol, hmod⟩ := (I.relax_to_modIP hx).1 hnoBig
    exact ⟨x, rfl, hcol, hmod⟩
  | some i₀ =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hi₀_lt : i₀ < I.m := List.mem_range.mp hmem
    have hpred := List.find?_some hfind
    rw [list_getD_eq_getElem (List.ofFn I.T) (by simp [hi₀_lt]) 0] at hpred
    have hi₀_big : thresh ≤ I.T ⟨i₀, hi₀_lt⟩ := by simpa using hpred
    obtain ⟨hcol, hmod⟩ := (I.relax_to_modIP hx).2 ⟨i₀, hi₀_lt⟩ hi₀_big
    refine ⟨fun i k => x i k + if i = ⟨i₀, hi₀_lt⟩ then I.mult k - ∑ i', x i' k else 0,
      ?_, hcol, hmod⟩
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi : i < I.m := by simpa using hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [list_getD_eq_getElem xL (by simp [xL, hi]) (List.replicate I.d 0)]
    simp only [xL, List.getElem_ofFn]
    by_cases heq : i = i₀
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      have hk : k < I.d := by simpa using hk2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [list_getD_eq_getElem (List.ofFn fun k => x ⟨i₀, hi₀_lt⟩ k) (by simp [hk]) 0,
        hrems ⟨k, hk⟩]
      simp
    · have hfne : (⟨i, hi⟩ : Fin I.m) ≠ ⟨i₀, hi₀_lt⟩ := fun h => heq (congrArg Fin.val h)
      simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte, hfne, add_zero]

/-- **Correctness of `solveRawHMPartitionPad` (`main.tex:545-595`, `628-635`)**:
Whenever `pad` exceeds both the configuration enumeration bound `(pMax ^ 4) ^ d` and the reduced
Multi-Choice ILP state-space and target bounds of every pivot, `solveRawHMPartitionPad` returns:
- `some mat` with `mat.length = I.m`, `(∀ row ∈ mat, row.length = I.d)`, and
  `I.IsFeasibleMatrix (fun i k => (mat.getD i.val []).getD k.val 0)` iff `I` is feasible,
- `none` iff `I` has no feasible assignment matrix. -/
theorem solveRawHMPartitionPad_spec (I : HMPartitionInstance) {pad : ℕ}
    (hpad_cfg : (I.pMax ^ 4) ^ I.d ≤ pad)
    (hpad_W : (8 * (I.d + 1) * I.pMax ^ 4 * (I.pMax ^ 4 + I.pMax + I.d + 1) + 1) ^ (I.d + 1) ≤ pad)
    (hpad_T : I.m + 2 * (I.d + 1) * I.m * I.pMax ^ 4 ≤ pad) :
    match solveRawHMPartitionPad (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.T) pad with
    | some mat =>
      mat.length = I.m ∧
      (∀ row ∈ mat, row.length = I.d) ∧
      I.IsFeasibleMatrix (fun i k => (mat.getD i.val []).getD k.val 0)
    | none => ∀ x : Fin I.m → Fin I.d → ℕ, ¬ I.IsFeasibleMatrix x := by
  have hpMax_eq : (List.ofFn I.p).foldl max 0 = I.pMax := by
    have hgen : ∀ (l : List ℕ) (acc : ℕ),
        (∀ x ∈ l, x ≤ l.foldl max acc) ∧ acc ≤ l.foldl max acc ∧
        ∀ M, acc ≤ M → (∀ x ∈ l, x ≤ M) → l.foldl max acc ≤ M := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨fun _ h => by simp at h, le_refl _, fun _ h _ => h⟩
      | cons a t ih =>
        intro acc
        obtain ⟨h1, h2, h3⟩ := ih (max acc a)
        refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) h2, fun M hacc hM => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | ht
          · exact le_trans (le_max_right _ _) h2
          · exact h1 x ht
        · exact h3 M (max_le hacc (hM a (by simp))) (fun x hx => hM x (by simp [hx]))
    obtain ⟨h1, _, h3⟩ := hgen (List.ofFn I.p) 0
    rw [I.pMax_eq]
    exact le_antisymm
      (h3 _ (Nat.zero_le _) fun x hx => by
        rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
        exact Finset.le_sup (f := I.p) (Finset.mem_univ k))
      (Finset.sup_le fun k _ => h1 (I.p k) (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hsum_eq : dotNat (List.ofFn I.p) (List.ofFn I.mult) = (List.ofFn I.T).sum := by
    rw [dotNat_ofFn, List.sum_ofFn, ← I.hsum]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hne_p : (List.ofFn I.p).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h
    have := congrArg List.length h; simp at this; have := I.hd; omega
  have hne_T : (List.ofFn I.T).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h
    have := congrArg List.length h; simp at this; have := I.hm; omega
  have hpMax_ne : (I.pMax == 0) = false := by
    rw [beq_eq_false_iff_ne]; exact I.pMax_pos.ne'
  -- Parameter bounds for `hmConfigILP I ka hcap pad`
  have hpad_ilp : ∀ (ka : Fin I.d)
      (hcap : I.pMax ^ 2 * (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card ≤
        I.mult ka),
      let C := hmConfigILP I ka hcap pad
      (8 * C.reduceLeToEq.d * C.reduceLeToEq.Δ * C.reduceLeToEq.numParts + 1) ^ C.reduceLeToEq.d ≤
        pad ∧ C.reduceLeToEq.totalTarget ≤ pad := by
    intro ka hcap C
    obtain ⟨hd', hΔ', hP', _, ht'⟩ := C.reduceLeToEq_params
    have hCd : C.d = I.d + 1 := rfl
    have hCΔ : C.Δ = I.pMax ^ 4 := rfl
    have hCP : C.numParts = I.pMax ^ 4 + I.p ka := rfl
    have hΔ_max : max C.Δ 1 = I.pMax ^ 4 := by
      rw [hCΔ]; exact Nat.max_eq_left (Nat.one_le_pow 4 I.pMax I.pMax_pos)
    have hCt : C.totalTarget = I.m := by
      rw [C.totalTarget_eq]
      have hT : ∀ q : Fin C.numParts,
          C.target q = (Finset.univ.filter fun i : Fin I.m =>
            machineTypeOf (I.pMax ^ 4) (I.p ka) (I.T i) = q.val).card := by
        intro q
        rw [hmConfigILP_target]
        rw [filter_length_ofFn, filter_length_ofFn]
        split_ifs with hqt
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
          by_cases hTi : I.T i < I.pMax ^ 4
          · simp [machineTypeOf_of_lt hTi]
          · rw [machineTypeOf_of_ge (Nat.le_of_not_lt hTi)]; omega
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq]
          by_cases hTi : I.T i < I.pMax ^ 4
          · rw [machineTypeOf_of_lt hTi]; omega
          · have hge : I.pMax ^ 4 ≤ I.T i := Nat.le_of_not_lt hTi
            rw [machineTypeOf_of_ge hge]
            simp only [hge, true_and]; omega
      simp_rw [hT]
      let f : Fin I.m → Fin C.numParts := fun i =>
        ⟨machineTypeOf (I.pMax ^ 4) (I.p ka) (I.T i), by
          rw [hCP]
          by_cases hTi : I.T i < I.pMax ^ 4
          · rw [machineTypeOf_of_lt hTi]; omega
          · rw [machineTypeOf_of_ge (Nat.le_of_not_lt hTi)]
            have := Nat.mod_lt (I.T i) (I.hp ka); omega⟩
      have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa [f, Fin.ext_iff] using hcard.symm
    constructor
    · have hbase : 8 * C.reduceLeToEq.d * C.reduceLeToEq.Δ * C.reduceLeToEq.numParts + 1 ≤
          8 * (I.d + 1) * I.pMax ^ 4 * (I.pMax ^ 4 + I.pMax + I.d + 1) + 1 := by
        have h1 : C.reduceLeToEq.d ≤ I.d + 1 := hCd ▸ hd'
        have h2 : C.reduceLeToEq.Δ = I.pMax ^ 4 := hΔ'.trans hΔ_max
        have h3 : C.reduceLeToEq.numParts ≤ I.pMax ^ 4 + I.pMax + I.d + 1 := by
          have := I.le_pMax ka; rw [hCP, hCd] at hP'; omega
        rw [h2]
        have hm1 : 8 * C.reduceLeToEq.d * I.pMax ^ 4 ≤ 8 * (I.d + 1) * I.pMax ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h1)
        exact Nat.add_le_add_right (Nat.mul_le_mul hm1 h3) 1
      calc (8 * C.reduceLeToEq.d * C.reduceLeToEq.Δ *
            C.reduceLeToEq.numParts + 1) ^ C.reduceLeToEq.d
          ≤ (8 * (I.d + 1) * I.pMax ^ 4 * (I.pMax ^ 4 + I.pMax + I.d + 1) + 1) ^
              C.reduceLeToEq.d := Nat.pow_le_pow_left hbase _
        _ ≤ (8 * (I.d + 1) * I.pMax ^ 4 * (I.pMax ^ 4 + I.pMax + I.d + 1) + 1) ^ (I.d + 1) :=
            Nat.pow_le_pow_right (by omega) (hCd ▸ hd')
        _ ≤ pad := hpad_W
    · calc C.reduceLeToEq.totalTarget
          ≤ C.totalTarget + 2 * C.d * C.totalTarget * max C.Δ 1 := ht'
        _ = I.m + 2 * (I.d + 1) * I.m * I.pMax ^ 4 := by rw [hCt, hCd, hΔ_max]
        _ ≤ pad := hpad_T
  have hpad_thresh : I.pMax ^ 4 ≤ pad :=
    (Nat.le_self_pow I.hd.ne' (I.pMax ^ 4)).trans hpad_cfg
  -- Per-pivot soundness and completeness
  have hpivot_sound : ∀ (ka : Fin I.d) (mat : List (List ℕ)),
      solveRawHMPartitionPivotPad (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.T)
          I.pMax ka.val pad = some mat →
        mat.length = I.m ∧ (∀ row ∈ mat, row.length = I.d) ∧
        I.IsFeasibleMatrix (fun i k => (mat.getD i.val []).getD k.val 0) := by
    intro ka mat hsome
    rw [solveRawHMPartitionPivotPad_eq_match] at hsome
    by_cases hcap : I.pMax ^ 2 *
        (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card ≤ I.mult ka
    · rw [rawBuildConfigMCILPPad_eq_toRaw I ka hcap pad hpad_thresh] at hsome
      dsimp only at hsome
      obtain ⟨hW, hT⟩ := hpad_ilp ka hcap
      have hspec := solveRawMCILPLePad_spec (hmConfigILP I ka hcap pad) hW hT
      cases hsol : solveRawMCILPLePad (hmConfigILP I ka hcap pad).toRaw pad with
      | none => rw [hsol] at hsome; exact absurd hsome (by simp)
      | some yL =>
        rw [hsol] at hsome hspec
        obtain ⟨_, hy_opt⟩ := hspec
        have hy_feas := ((hmConfigILP I ka hcap pad).isOptimalLe_iff _).mp hy_opt |>.1
        obtain ⟨hdec_len, hdec_row, hdec_relax⟩ :=
          decodeConfigSol_correct I ka hcap pad hy_feas
        set xDec := decodeConfigSol (List.ofFn I.p) (List.ofFn I.T) I.pMax ka.val pad yL
        have hxDec_ofFn : xDec = List.ofFn fun i : Fin I.m =>
            List.ofFn fun k : Fin I.d => (xDec.getD i.val []).getD k.val 0 := by
          refine List.ext_getElem (by simp [hdec_len]) fun i hi1 hi2 => ?_
          have hi : i < I.m := by simpa using hi2
          rw [List.getElem_ofFn]
          have hrow_len : xDec[i].length = I.d := hdec_row _ (List.getElem_mem hi1)
          refine List.ext_getElem (by simp [hrow_len]) fun k hk1 hk2 => ?_
          rw [List.getElem_ofFn]
          dsimp only
          rw [list_getD_eq_getElem xDec hi1 [], list_getD_eq_getElem (xDec[i]'hi1) hk1 0]
        obtain ⟨xMod, hxMod_eq, hxMod_col, hxMod_is⟩ :=
          rawLiftRelaxToModIP_eq_fin I ka hdec_relax
        rw [← hxDec_ofFn] at hxMod_eq
        simp only [Option.some.injEq] at hsome
        rw [← hsome, hxMod_eq, rawModIPMatrixToPartition_eq_fin]
        obtain ⟨hz_col, hz_load⟩ :=
          finModIPToPartitionMatrix_correct I.hp I.le_pMax I.d_le_pMax hxMod_is
        set z := finModIPToPartitionMatrix I.p I.pMax I.T ka xMod
        refine ⟨by simp, ?_, (I.isFeasibleMatrix_iff _).mpr ⟨?_, ?_⟩⟩
        · intro row hrow
          rcases List.mem_ofFn.mp hrow with ⟨i, rfl⟩
          simp
        · intro k
          have hmat_eq : (fun i : Fin I.m =>
              ((List.ofFn fun i' => List.ofFn fun k' => z i' k').getD i.val []).getD k.val 0) =
              fun i => z i k := by
            ext i
            rw [list_getD_eq_getElem _ (by simp [i.isLt]) []]
            simp only [List.getElem_ofFn]
            rw [list_getD_eq_getElem _ (by simp [k.isLt]) 0]; simp
          rw [hmat_eq, hz_col k, hxMod_col k]
        · intro i
          have hrow_eq : (fun k : Fin I.d =>
              ((List.ofFn fun i' => List.ofFn fun k' => z i' k').getD i.val []).getD k.val 0) =
              fun k => z i k := by
            ext k
            rw [list_getD_eq_getElem _ (by simp [i.isLt]) []]
            simp only [List.getElem_ofFn]
            rw [list_getD_eq_getElem _ (by simp [k.isLt]) 0]; simp
          rw [matLoad_eq, ← hz_load i, matLoad_eq]
          exact Finset.sum_congr rfl fun k _ => by rw [congrFun hrow_eq k]
    · have hnone : rawBuildConfigMCILPPad (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.T)
          I.pMax ka.val pad = none := by
        apply rawBuildConfigMCILPPad_of_lt
        have hm : (List.ofFn I.mult).getD ka.val 0 = I.mult ka := by
          rw [list_getD_eq_getElem (List.ofFn I.mult) (by simp [ka.isLt]) 0]; simp
        have hnb : ((List.ofFn I.T).filter fun t => decide (I.pMax ^ 4 ≤ t)).length =
            (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card := by
          rw [filter_length_ofFn]; simp
        rw [hm, hnb]
        exact Nat.lt_of_not_le hcap
      rw [hnone] at hsome
      exact absurd hsome (by simp)
  have hpivot_complete : ∀ (ka : Fin I.d) (x : Fin I.m → Fin I.d → ℕ),
      I.IsHMModIPRelax ka x →
      (solveRawHMPartitionPivotPad (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.T)
        I.pMax ka.val pad).isSome = true := by
    intro ka x hx
    have hcap : I.pMax ^ 2 *
        (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card ≤ I.mult ka := by
      have := hx.small_pivot_le; omega
    obtain ⟨y, hy⟩ := hmConfigILP_feasible_of_relax I ka hx hpad_cfg
    obtain ⟨hW, hT⟩ := hpad_ilp ka hcap
    have hspec := solveRawMCILPLePad_spec (hmConfigILP I ka hcap pad) hW hT
    rw [solveRawHMPartitionPivotPad_eq_match,
      rawBuildConfigMCILPPad_eq_toRaw I ka hcap pad hpad_thresh]
    dsimp only
    cases hsol : solveRawMCILPLePad (hmConfigILP I ka hcap pad).toRaw pad with
    | none => rw [hsol] at hspec; exact absurd hy (hspec y)
    | some yL => rfl
  -- Analyze the fold over `ka ∈ List.range I.d`
  let tryPiv := fun ka =>
    solveRawHMPartitionPivotPad (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.T) I.pMax ka pad
  have hfold_spec : ∀ (ls : List ℕ) (acc : Option (List (List ℕ))),
      (∀ ka ∈ ls, ka < I.d) →
      (∀ mat, acc = some mat →
        mat.length = I.m ∧ (∀ row ∈ mat, row.length = I.d) ∧
        I.IsFeasibleMatrix (fun i k => (mat.getD i.val []).getD k.val 0)) →
      let res := ls.foldl (fun a ka => match a with | some m => some m | none => tryPiv ka) acc
      (∀ mat, res = some mat →
        mat.length = I.m ∧ (∀ row ∈ mat, row.length = I.d) ∧
        I.IsFeasibleMatrix (fun i k => (mat.getD i.val []).getD k.val 0)) ∧
      (res = none → ∀ ka ∈ ls, tryPiv ka = none) := by
    intro ls
    induction ls with
    | nil => intro acc _ hacc; exact ⟨hacc, fun _ _ h => by simp at h⟩
    | cons ka rest ih =>
      intro acc hls hacc
      have hka_lt : ka < I.d := hls ka (by simp)
      cases acc with
      | some m0 =>
        have hconst : ∀ (l : List ℕ),
            l.foldl (fun a k => match a with | some m => some m | none => tryPiv k) (some m0) =
              some m0 := by
          intro l; induction l with | nil => rfl | cons _ t iht => exact iht
        exact ⟨fun mat hm => by rw [List.foldl_cons, hconst] at hm; exact hacc mat hm,
          fun h => by rw [List.foldl_cons, hconst] at h; exact absurd h (by simp)⟩
      | none =>
        simp only [List.foldl_cons]
        cases htry : tryPiv ka with
        | some mat0 =>
          have hconst : ∀ (l : List ℕ),
              l.foldl (fun a k => match a with | some m => some m | none => tryPiv k) (some mat0) =
                some mat0 := by
            intro l; induction l with | nil => rfl | cons _ t iht => exact iht
          rw [hconst]
          exact ⟨fun mat hm => Option.some.inj hm ▸ hpivot_sound ⟨ka, hka_lt⟩ mat0 htry,
            fun h => absurd h (by simp)⟩
        | none =>
          obtain ⟨hs, hc⟩ := ih none (fun k hk => hls k (by simp [hk])) (fun _ h => by simp at h)
          refine ⟨hs, fun hnone k hk => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hrest
          · exact htry
          · exact hc hnone k hrest
  have hmain_eq :
      solveRawHMPartitionPad (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.T) pad =
        (List.range I.d).foldl
          (fun a ka => match a with | some m => some m | none => tryPiv ka) none := by
    rw [solveRawHMPartitionPad_eq_ite]
    simp only [hne_p, hne_T, hsum_eq, hpMax_eq, hpMax_ne, Bool.false_eq_true, ↓reduceIte,
      bne_self_eq_false, Bool.or_self, List.length_ofFn, tryPiv]
    rfl
  rw [hmain_eq]
  obtain ⟨hs, hc⟩ := hfold_spec (List.range I.d) none (fun _ h => List.mem_range.mp h)
    (fun _ h => by simp at h)
  cases hres : (List.range I.d).foldl
      (fun a ka => match a with | some m => some m | none => tryPiv ka) none with
  | some mat => exact hs mat hres
  | none =>
    intro x hx
    obtain ⟨ka, hka⟩ := I.exists_pivot_relax hx
    have hsome := hpivot_complete ka x hka
    have hnone := hc hres ka.val (List.mem_range.mpr ka.isLt)
    dsimp only [tryPiv] at hnone
    rw [hnone] at hsome
    exact absurd hsome (by simp)


end Papers.arxiv_2501_04859
