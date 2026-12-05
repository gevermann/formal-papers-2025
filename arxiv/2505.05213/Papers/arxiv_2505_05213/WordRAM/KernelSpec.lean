module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.KernelProg
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Time
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Kernelization Specification and Theorem 1 (`arXiv:2505.05213`, Theorem 1)

This module proves the end-to-end Word-RAM functional correctness and `O(n + m)` time bound for
`kernelProg`, culminating in **Theorem 1** (`\label{thm:kernel}`, `main.tex:513-517`):

* `kernelProg_spec_and_cost`: `kernelProg ()` outputs the exact CSR encoding `(kernelMap I).encode`
  at `outBase I.numVerts (2 * I.numEdges)` within `≤ 90 * (I.numVerts + 2 * I.numEdges + 1)`
  memory operations.
* `thm_kernel_wordRAM`: a single uniform flat Word-RAM program computes `kernelMap` in
  `O(n + m)` time at every fitting word width `w ≥ logWidth 2 I.size`, producing an equivalent
  instance for both BEVS and BEOVS with `≤ 6k` CISs and `≤ 6k(k + 1)` vertices for all `k ≥ 1`
  (and `≤ max (6k) 4` CISs / `≤ max (6k(k + 1)) 4` vertices for all `k : ℕ`, with `≤ 6k` /
  `≤ 6k(k + 1)` on every yes-instance even at `k = 0`).
* `thm_kernel_uniformPolyTime`: `UniformComputableListInPolyTime` certificate for `kernelMap`.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### Helper Lemmas on Sorted Lists and Filtered Adjacency Lists -/

private theorem eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | a :: _, [], _, _, h => absurd ((h a).mp (List.mem_cons_self ..)) List.not_mem_nil
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    have hab : a = b := by
      have ha : a ∈ b :: t₂ := (h a).mp (List.mem_cons_self ..)
      have hb : b ∈ a :: t₁ := (h b).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · have := (List.pairwise_cons.mp h₁).1 b hb'
          have := (List.pairwise_cons.mp h₂).1 a ha'
          omega
    subst hab
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
      fun x => ?_
    have hx := h x
    simp only [List.mem_cons] at hx
    constructor
    · intro hx1
      have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h₁).1 x hx1)
      exact (hx.mp (Or.inr hx1)).resolve_left hne
    · intro hx2
      have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h₂).1 x hx2)
      exact (hx.mpr (Or.inr hx2)).resolve_left hne

private theorem take_finRange_succ {n i : ℕ} (hi : i < n) :
    (List.finRange n).take (i + 1) = (List.finRange n).take i ++ [⟨i, hi⟩] := by
  have hlen : i < (List.finRange n).length := by simp [hi]
  rw [List.take_succ_eq_append_getElem hlen]
  simp

private theorem writeTrivialNoProg_spec (base : ℕ) (s : Memory.State) :
    memoryCost (writeTrivialNoProg base) s ≤ 16 ∧
    (Memory.spec 0).clientResult s (writeTrivialNoProg base) = base ∧
    outputList ((Memory.spec 0).clientState s (writeTrivialNoProg base)).mem base =
      trivialNoInstance.encode := by
  obtain ⟨hc, hr, hlen, hget⟩ := writeTrivialNoProg_eval base s
  refine ⟨by omega, hr, ?_⟩
  rw [encode_trivialNoInstance, outputList_eq_iff]
  exact ⟨hlen, fun ⟨i, hi⟩ => hget i hi⟩

private theorem assignId_loop_spec (n tm baseV len cur0 : ℕ)
    (hlen : baseV + len ≤ n) (hcur0 : cur0 ≤ baseV) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s
      (iterate assignIdStep ((n, tm), baseV) len (0, cur0))
    let s' := (Memory.spec 0).clientState s
      (iterate assignIdStep ((n, tm), baseV) len (0, cur0))
    let kept := (List.finRange len).filter fun j =>
      s.mem (keepVtxBase n tm + (baseV + j.1)) == 1
    memoryCost (iterate assignIdStep ((n, tm), baseV) len (0, cur0)) s ≤ 2 * len ∧
    res = (len, cur0 + kept.length) ∧
    (∀ a, (a < newIdBase n tm + baseV ∨ newIdBase n tm + (baseV + len) ≤ a) →
      s'.mem a = s.mem a) ∧
    (∀ (i : ℕ) (hi : i < kept.length),
      s'.mem (newIdBase n tm + (baseV + (kept[i]).1)) = cur0 + i) := by
  intro res s' kept
  have hcost_step : ∀ (p : ℕ × ℕ) (t : Memory.State),
      memoryCost (assignIdStep (((n, tm), baseV), p)) t ≤ 2 :=
    memoryCost_assignIdStep_le n tm baseV
  have hcost := memoryCost_iterate_le_of assignIdStep 2 ((n, tm), baseV) hcost_step len (0, cur0) s
  have hinv := iterate_invariant_of assignIdStep ((n, tm), baseV)
    (fun rem (p : ℕ × ℕ) t =>
      p.1 + rem = len ∧
      p.2 = cur0 + (((List.finRange len).take p.1).filter fun j =>
        s.mem (keepVtxBase n tm + (baseV + j.1)) == 1).length ∧
      (∀ a, (a < newIdBase n tm + baseV ∨ newIdBase n tm + (baseV + len) ≤ a) →
        t.mem a = s.mem a) ∧
      (∀ (i : ℕ) (hi : i < (((List.finRange len).take p.1).filter fun j =>
          s.mem (keepVtxBase n tm + (baseV + j.1)) == 1).length),
        t.mem (newIdBase n tm + (baseV +
          ((((List.finRange len).take p.1).filter fun j =>
            s.mem (keepVtxBase n tm + (baseV + j.1)) == 1)[i]).1)) = cur0 + i))
    (fun rem ⟨idx, cur⟩ t ⟨hsum, hcur, hfr, hmap⟩ => by
      dsimp only at hsum hcur hmap
      have hidx_lt : idx < len := by omega
      have hbi_lt : baseV + idx < n := by omega
      have hpref_len : (((List.finRange len).take idx).filter fun j =>
          s.mem (keepVtxBase n tm + (baseV + j.1)) == 1).length ≤ idx := by
        have h1 := List.length_filter_le (fun j : Fin len =>
          s.mem (keepVtxBase n tm + (baseV + j.1)) == 1) ((List.finRange len).take idx)
        have h2 : ((List.finRange len).take idx).length = idx := by simp; omega
        omega
      have hcur_lt : cur < n := by omega
      have hkv_eq : t.mem (keepVtxBase n tm + (baseV + idx)) =
          s.mem (keepVtxBase n tm + (baseV + idx)) :=
        hfr _ (Or.inl (by simp only [keepVtxBase_offset, newIdBase_offset]; omega))
      have htake_s : ((List.finRange len).take (idx + 1)).filter
          (fun j => s.mem (keepVtxBase n tm + (baseV + j.1)) == 1) =
          (((List.finRange len).take idx).filter
            (fun j => s.mem (keepVtxBase n tm + (baseV + j.1)) == 1)) ++
          ([⟨idx, hidx_lt⟩].filter
            (fun j => s.mem (keepVtxBase n tm + (baseV + j.1)) == 1)) := by
        rw [take_finRange_succ hidx_lt, List.filter_append]
      by_cases hkv : s.mem (keepVtxBase n tm + (baseV + idx)) = 1
      · obtain ⟨hr_s, hs_s⟩ := assignIdStep_eval_keep (hkv_eq.trans hkv) hbi_lt hcur_lt
        rw [hr_s, hs_s]
        have htail : [⟨idx, hidx_lt⟩].filter
            (fun j : Fin len => s.mem (keepVtxBase n tm + (baseV + j.1)) == 1) =
            [⟨idx, hidx_lt⟩] := by simp [hkv]
        dsimp only
        rw [htake_s, htail]
        refine ⟨by omega, by simp [hcur]; omega, fun a ha => ?_, fun i hi => ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact hfr a ha
        · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hi
          by_cases hi' : i < (((List.finRange len).take idx).filter
              (fun j => s.mem (keepVtxBase n tm + (baseV + j.1)) == 1)).length
          · rw [List.getElem_append_left hi']
            have hmem := List.mem_filter.mp (List.getElem_mem hi')
            have hlt_idx : ((((List.finRange len).take idx).filter
                (fun j => s.mem (keepVtxBase n tm + (baseV + j.1)) == 1))[i]).1 < idx := by
              have hmem_t := hmem.1
              obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem_t
              simp only [List.length_take, List.length_finRange,
                min_eq_left (le_of_lt hidx_lt)] at hk
              rw [List.getElem_take, List.getElem_finRange] at hget
              have hval_eq : ((((List.finRange len).take idx).filter
                  (fun j => s.mem (keepVtxBase n tm + (baseV + j.1)) == 1))[i]).1 = k :=
                congrArg Fin.val hget.symm
              omega
            rw [Function.update_of_ne (by omega)]
            exact hmap i hi'
          · have hi_eq : i = (((List.finRange len).take idx).filter
                (fun j => s.mem (keepVtxBase n tm + (baseV + j.1)) == 1)).length := by omega
            subst hi_eq
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_cons_zero, Function.update_self, hcur]
      · obtain ⟨hr_s, hs_s⟩ := assignIdStep_eval_skip (by rw [hkv_eq]; exact hkv)
        rw [hr_s, hs_s]
        have htail : [⟨idx, hidx_lt⟩].filter
            (fun j : Fin len => s.mem (keepVtxBase n tm + (baseV + j.1)) == 1) = [] := by
          simp [hkv]
        dsimp only
        rw [htake_s, htail, List.append_nil]
        exact ⟨by omega, hcur, hfr, hmap⟩)
    (n := len) (a := (0, cur0)) (s := s)
    ⟨Nat.zero_add _, by simp, fun _ _ => rfl, fun _ h => by simp at h⟩
  obtain ⟨hsum, hcur, hfr, hmap⟩ := hinv
  have hres1 : res.1 = len := by omega
  have htake_all : (List.finRange len).take res.1 = List.finRange len := by
    rw [hres1]; exact List.take_of_length_le (by simp)
  rw [htake_all] at hcur hmap
  exact ⟨hcost, Prod.ext hres1 hcur, hfr, hmap⟩

/-! ### Main Specification and Cost Bound for `kernelProg` -/

/-- End-to-end Word-RAM functional specification and linear-time `memoryCost` bound for
`kernelProg ()` on every `BipartiteInstance`. -/
theorem kernelProg_spec_and_cost (I : BipartiteInstance) :
    let _ := I.decAdj
    let s₀ := Memory.State.init I.encode
    let res := (Memory.spec 0).clientResult s₀ (kernelProg ())
    let s' := (Memory.spec 0).clientState s₀ (kernelProg ())
    memoryCost (kernelProg ()) s₀ ≤ 100 * (I.numVerts + 2 * I.numEdges + 1) ∧
    res = outBase I.numVerts (2 * I.numEdges) ∧
    outputList s'.mem res = (kernelMap I).encode ∧
    res + (kernelMap I).encode.length < kernelWorkspace I.numVerts (2 * I.numEdges) := by
  intro _ s₀ res s'
  have htm_eq : twoM I.G = 2 * I.numEdges := twoM_eq_two_mul_edgeCount I.hbip
  have hn_eq : I.numVerts = I.n₁ + I.n₂ := rfl
  rw [hn_eq, ← htm_eq]
  have hcsr0 : CSRLoaded I.G I.k s₀ := csrLoaded_init I.G I.k
  set kCap := min I.k (I.n₁ + I.n₂)
  set sAl := (Memory.spec 0).clientState s₀ (Memory.alloc (kernelScratch (I.n₁ + I.n₂) (twoM I.G)))
  have hsAl_pre : ∀ a < initFrontier (I.n₁ + I.n₂) (twoM I.G), sAl.mem a = s₀.mem a :=
    fun a ha => by
    have hfr : s₀.frontier = initFrontier (I.n₁ + I.n₂) (twoM I.G) := by
      dsimp only [s₀]; rw [← I.numVerts_eq]; exact I.init_frontier_eq
    exact Memory.mem_step_of_lt_frontier s₀ (.alloc _) (hfr.symm ▸ ha) (by simp)
  have hsAl_csr : CSRLoaded I.G I.k sAl := csrLoaded_of_agree hcsr0 hsAl_pre
  obtain ⟨hc_red, _, _, hfr_red⟩ :=
    reduceProg_spec_and_cost (G := I.G) (k := I.k) (kCap := kCap) hsAl_csr
  set redRes := kernelReduceResult I
  set sRed := kernelReduceState I
  have hsAl_def : (Memory.spec 0).clientState s₀
      (Memory.alloc (kernelScratch (I.n₁ + I.n₂) (twoM I.G))) = sAl := rfl
  have hredRes_eq : (Memory.spec 0).clientResult sAl (reduceProg ((I.n₁ + I.n₂, twoM I.G), kCap)) =
      redRes := rfl
  have hsRed_eq : (Memory.spec 0).clientState sAl (reduceProg ((I.n₁ + I.n₂, twoM I.G), kCap)) =
      sRed := rfl
  have hsRed_csr : CSRLoaded I.G I.k sRed :=
    csrLoaded_of_agree hsAl_csr fun a ha => hfr_red a (Or.inl ha)
  have hcore_unfold :=
    kernelProg_eval hcsr0.1 hcsr0.2.1 hcsr0.2.2.1 hcsr0.2.2.2.1
  by_cases hgt : 6 * kCap < redRes.2
  · obtain ⟨hc_tr, hr_tr, hout_tr⟩ :=
      writeTrivialNoProg_spec (outBase (I.n₁ + I.n₂) (twoM I.G)) sRed
    have hkm : kernelMap I = trivialNoInstance := kernelMap_of_gt I hgt
    obtain ⟨hres_c, hs'_c, hc_c⟩ :=
      kernelCore_gt_eval (k := I.k) (kCap := kCap) (s := s₀) hgt
    have hres_val : res = outBase (I.n₁ + I.n₂) (twoM I.G) := by
      dsimp only [res]; rw [hcore_unfold.1, hres_c]; exact hr_tr
    have hs'_val : s' = (Memory.spec 0).clientState sRed
        (writeTrivialNoProg (outBase (I.n₁ + I.n₂) (twoM I.G))) := by
      dsimp only [s']; rw [hcore_unfold.2.1, hs'_c, hsAl_def, hsRed_eq]
    have hcost_val : memoryCost (kernelProg ()) s₀ ≤ 100 * (I.n₁ + I.n₂ + twoM I.G + 1) := by
      rw [hcore_unfold.2.2, hc_c, hsAl_def, hsRed_eq]
      simp only [kernelScratch_offset]
      omega
    refine ⟨hcost_val, hres_val, ?_, ?_⟩
    · rw [hres_val, hs'_val, hkm]; exact hout_tr
    · rw [hres_val, hkm, encode_trivialNoInstance]
      simp only [outBase_offset, kernelWorkspace_offset, List.length_cons,
        List.length_nil]
      omega
  · have hkm := kernelMap_of_le I hgt
    set n₁' := (keptLeftList I.G sRed).length
    set n₂' := (keptRightList I.G sRed).length
    set G' := kernelReducedGraph I.G sRed
    let _ : DecidableRel G'.Adj := decAdjKernelReducedGraph I.G sRed
    have hn₁'_le : n₁' ≤ I.n₁ := length_keptLeftList_le I.G sRed
    have hn₂'_le : n₂' ≤ I.n₂ := length_keptRightList_le I.G sRed
    -- Step A: assign compact IDs for left and right parts
    obtain ⟨hc_id1, hr_id1, hfr_id1, hmap_id1⟩ :=
      assignId_loop_spec (I.n₁ + I.n₂) (twoM I.G) 0 I.n₁ 0 (by omega) le_rfl sRed
    set s1 := (Memory.spec 0).clientState sRed
      (iterate assignIdStep ((I.n₁ + I.n₂, twoM I.G), 0) I.n₁ (0, 0))
    have hs1_kv : ∀ v < I.n₁ + I.n₂,
        s1.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + v) =
          sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + v) := fun v hv =>
      hfr_id1 _ (Or.inl (by simp only [keepVtxBase_offset, newIdBase_offset]; omega))
    obtain ⟨hc_id2, hr_id2, hfr_id2, hmap_id2⟩ :=
      assignId_loop_spec (I.n₁ + I.n₂) (twoM I.G) I.n₁ I.n₂ n₁' le_rfl hn₁'_le s1
    set s2 := (Memory.spec 0).clientState s1
      (iterate assignIdStep ((I.n₁ + I.n₂, twoM I.G), I.n₁) I.n₂ (0, n₁'))
    have hkeptR_eq : ((List.finRange I.n₂).filter fun j =>
          s1.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + (I.n₁ + j.1)) == 1) =
        keptRightList I.G sRed := by
      rw [keptRightList_eq_filter]
      congr 1; funext j; rw [hs1_kv (I.n₁ + j.1) (by omega)]
    rw [hkeptR_eq] at hr_id2 hmap_id2
    have hkeptL_eq : ((List.finRange I.n₁).filter fun j =>
          sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + (0 + j.1)) == 1) =
        keptLeftList I.G sRed := by
      rw [keptLeftList_eq_filter]; congr 1; funext j; simp
    rw [hkeptL_eq] at hr_id1 hmap_id1
    have hs2_pre : ∀ a < newIdBase (I.n₁ + I.n₂) (twoM I.G), s2.mem a = sRed.mem a := fun a ha =>
      (hfr_id2 a (Or.inl (by omega))).trans (hfr_id1 a (Or.inl (by omega)))
    have hs2_csr : CSRLoaded I.G I.k s2 :=
      csrLoaded_of_agree hsRed_csr fun a ha =>
        hs2_pre a (by simp only [newIdBase_offset] at ha ⊢; omega)
    -- Monotone embedding `oldIdx : Fin (n₁' + n₂') → Fin (I.n₁ + I.n₂)`
    let oldIdx : Fin (n₁' + n₂') → Fin (I.n₁ + I.n₂) := fun x =>
      if hx : x.1 < n₁' then ⟨((keptLeftList I.G sRed)[x.1]).1, by omega⟩
      else ⟨I.n₁ + ((keptRightList I.G sRed)[x.1 - n₁']).1, by omega⟩
    have hold_strict : ∀ x y : Fin (n₁' + n₂'), x.1 < y.1 → (oldIdx x).1 < (oldIdx y).1 := by
      intro x y hxy
      have hx_lt := x.2
      have hy_lt := y.2
      dsimp only [oldIdx]
      by_cases hx : x.1 < n₁' <;> by_cases hy : y.1 < n₁'
      · simp only [hx, hy, ↓reduceDIte]
        exact keptLeftList_strictMono I.G sRed hx hy hxy
      · simp only [hx, hy, ↓reduceDIte]
        have h1 : ((keptLeftList I.G sRed)[x.1]'hx).1 < I.n₁ :=
          ((keptLeftList I.G sRed)[x.1]'hx).2
        omega
      · omega
      · simp only [hx, hy, ↓reduceDIte]
        have h1 : ((keptRightList I.G sRed)[x.1 - n₁']'(by omega)).1 <
            ((keptRightList I.G sRed)[y.1 - n₁']'(by omega)).1 :=
          keptRightList_strictMono I.G sRed (by omega) (by omega) (by omega)
        omega
    have hold_kv : ∀ x : Fin (n₁' + n₂'),
        sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + (oldIdx x).1) = 1 := fun x => by
      dsimp only [oldIdx]
      split_ifs with hx
      · exact (mem_keptLeftList_iff I.G sRed _).mp (List.getElem_mem hx)
      · exact (mem_keptRightList_iff I.G sRed _).mp (List.getElem_mem (show x.1 -
        n₁' < n₂' by omega))
    have hold_surj : ∀ v : Fin (I.n₁ + I.n₂),
        sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + v.1) = 1 →
        ∃ x : Fin (n₁' + n₂'), oldIdx x = v := fun v hv => by
      by_cases hL : v.1 < I.n₁
      · have hmem : (⟨v.1, hL⟩ : Fin I.n₁) ∈ keptLeftList I.G sRed :=
          (mem_keptLeftList_iff I.G sRed _).mpr hv
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
        have hi' : i < n₁' := hi
        refine ⟨⟨i, by omega⟩, Fin.ext ?_⟩
        simp only [oldIdx, hi', ↓reduceDIte]
        exact congrArg Fin.val hget
      · have hmem : (⟨v.1 - I.n₁, by omega⟩ : Fin I.n₂) ∈ keptRightList I.G sRed := by
          rw [mem_keptRightList_iff]; change sRed.mem (_ + (I.n₁ + (v.1 - I.n₁))) = 1
          rwa [Nat.add_sub_of_le (by omega)]
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
        refine ⟨⟨n₁' + j, by omega⟩, Fin.ext ?_⟩
        simp only [oldIdx, show ¬(n₁' + j < n₁') by omega, ↓reduceDIte,
          show n₁' + j - n₁' = j by omega]
        have hval := congrArg Fin.val hget
        dsimp only at hval ⊢; omega
    have hold_newId : ∀ x : Fin (n₁' + n₂'),
        s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + (oldIdx x).1) = x.1 := fun x => by
      dsimp only [oldIdx]
      split_ifs with hx
      · have h1 := hmap_id1 x.1 hx
        simp only [Nat.zero_add] at h1
        have hfr2 := hfr_id2 (newIdBase (I.n₁ + I.n₂) (twoM I.G) + ((keptLeftList I.G sRed)[x.1]).1)
          (Or.inl (by have := ((keptLeftList I.G sRed)[x.1]).2; omega))
        exact hfr2.trans h1
      · have h2 := hmap_id2 (x.1 - n₁') (by omega)
        dsimp only at h2 ⊢; omega
    have hold_adj : ∀ x y : Fin (n₁' + n₂'),
        G'.Adj (toSum x) (toSum y) ↔ I.G.Adj (toSum (oldIdx x)) (toSum (oldIdx y)) := by
      intro x y
      have hx2 := x.2
      have hy2 := y.2
      rw [kernelReducedGraph_adj_iff]
      by_cases hx : x.1 < n₁' <;> by_cases hy : y.1 < n₁'
      · have hxL : ((keptLeftList I.G sRed)[x.1]'hx).1 < I.n₁ := ((keptLeftList I.G sRed)[x.1]'hx).2
        have hyL : ((keptLeftList I.G sRed)[y.1]'hy).1 < I.n₁ := ((keptLeftList I.G sRed)[y.1]'hy).2
        rw [toSum_of_lt x hx, toSum_of_lt y hy,
          toSum_of_lt (oldIdx x) (by simp [oldIdx, hx]),
          toSum_of_lt (oldIdx y) (by simp [oldIdx, hy])]
        simp only [Sum.map_inl, oldIdx, hx, hy, ↓reduceDIte]
      · have hxL : ((keptLeftList I.G sRed)[x.1]'hx).1 < I.n₁ := ((keptLeftList I.G sRed)[x.1]'hx).2
        have hyR : I.n₁ ≤ (oldIdx y).1 := by simp only [oldIdx, hy, ↓reduceDIte]; omega
        rw [toSum_of_lt x hx, toSum_of_ge y (by omega),
          toSum_of_lt (oldIdx x) (by simp [oldIdx, hx]),
          toSum_of_ge (oldIdx y) hyR]
        simp only [Sum.map_inl, Sum.map_inr, oldIdx, hx, hy, ↓reduceDIte, Nat.add_sub_cancel_left]
      · have hxR : I.n₁ ≤ (oldIdx x).1 := by simp only [oldIdx, hx, ↓reduceDIte]; omega
        have hyL : ((keptLeftList I.G sRed)[y.1]'hy).1 < I.n₁ := ((keptLeftList I.G sRed)[y.1]'hy).2
        rw [toSum_of_ge x (by omega), toSum_of_lt y hy,
          toSum_of_ge (oldIdx x) hxR,
          toSum_of_lt (oldIdx y) (by simp [oldIdx, hy])]
        simp only [Sum.map_inl, Sum.map_inr, oldIdx, hx, hy, ↓reduceDIte, Nat.add_sub_cancel_left]
      · have hxR : I.n₁ ≤ (oldIdx x).1 := by simp only [oldIdx, hx, ↓reduceDIte]; omega
        have hyR : I.n₁ ≤ (oldIdx y).1 := by simp only [oldIdx, hy, ↓reduceDIte]; omega
        rw [toSum_of_ge x (by omega), toSum_of_ge y (by omega),
          toSum_of_ge (oldIdx x) hxR, toSum_of_ge (oldIdx y) hyR]
        simp only [Sum.map_inr, oldIdx, hx, hy, ↓reduceDIte, Nat.add_sub_cancel_left]
    -- Magic filtered adjacency list equality
    have hadj_filter : ∀ x : Fin (n₁' + n₂'),
        ((adjList I.G (oldIdx x)).filter fun u =>
            sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + u.1) == 1).map
          (fun u => s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + u.1)) =
        (adjList G' x).map Fin.val := by
      intro x
      refine eq_of_pairwise_lt_of_mem_iff ?_ ?_ ?_
      · have hpw_raw : (adjList I.G (oldIdx x)).Pairwise (fun a b : Fin (I.n₁ +
        I.n₂) => a.1 < b.1) :=
          (List.pairwise_lt_finRange (I.n₁ + I.n₂)).filter _
        have hpw_filt := hpw_raw.filter (fun u =>
          sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + u.1) == 1)
        rw [List.pairwise_map]
        refine hpw_filt.imp_of_mem fun {a b} ha hb hab => ?_
        have ha_kv : sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + a.1) = 1 := by
          simpa using (List.mem_filter.mp ha).2
        have hb_kv : sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + b.1) = 1 := by
          simpa using (List.mem_filter.mp hb).2
        obtain ⟨xa, rfl⟩ := hold_surj a ha_kv
        obtain ⟨xb, rfl⟩ := hold_surj b hb_kv
        rw [hold_newId xa, hold_newId xb]
        by_contra hge
        have hle : xb.1 ≤ xa.1 := by omega
        rcases eq_or_lt_of_le hle with heq | hlt
        · have : xa = xb := Fin.ext heq.symm; rw [this] at hab; omega
        · have := hold_strict xb xa hlt; omega
      · have hpw' : (adjList G' x).Pairwise (fun a b : Fin (n₁' + n₂') => a.1 < b.1) :=
          (List.pairwise_lt_finRange (n₁' + n₂')).filter _
        simpa [List.pairwise_map] using hpw'
      · intro a
        simp only [List.mem_map, List.mem_filter, beq_iff_eq, mem_adjList_iff]
        constructor
        · rintro ⟨u, ⟨hadj_u, hkv_u⟩, rfl⟩
          obtain ⟨y, rfl⟩ := hold_surj u hkv_u
          exact ⟨y, (hold_adj x y).mpr hadj_u, (hold_newId y).symm⟩
        · rintro ⟨y, hadj_y, rfl⟩
          exact ⟨oldIdx y, ⟨(hold_adj x y).mp hadj_y, hold_kv y⟩, hold_newId y⟩
    -- Step B: neighbor emission loop for a single kept vertex `x`
    have hemit_nbr : ∀ (x : Fin (n₁' + n₂')) (ec0 : ℕ) (t : Memory.State),
        ec0 + (adjList G' x).length ≤ twoM I.G →
        (∀ a < outBase (I.n₁ + I.n₂) (twoM I.G), t.mem a = s2.mem a) →
        let resE := (Memory.spec 0).clientResult t
          (iterate emitNbrStep (((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'), csrOff I.G (oldIdx x).1)
            (adjList I.G (oldIdx x)).length (0, ec0))
        let t' := (Memory.spec 0).clientState t
          (iterate emitNbrStep (((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'), csrOff I.G (oldIdx x).1)
            (adjList I.G (oldIdx x)).length (0, ec0))
        memoryCost
            (iterate emitNbrStep (((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'), csrOff I.G (oldIdx x).1)
              (adjList I.G (oldIdx x)).length (0, ec0)) t ≤
          4 * (adjList I.G (oldIdx x)).length ∧
        resE = ((adjList I.G (oldIdx x)).length, ec0 + (adjList G' x).length) ∧
        (∀ a, (a < outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + ec0 ∨
            outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + (ec0 + (adjList G' x).length) ≤
              a) →
          t'.mem a = t.mem a) ∧
        (∀ (k_i : ℕ) (hk_i : k_i < (adjList G' x).length),
          t'.mem (outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + (ec0 + k_i)) =
            ((adjList G' x)[k_i]).1) := by
      intro x ec0 t hec_le ht_lo resE t'
      have hc_step : ∀ (p : ℕ × ℕ) (u : Memory.State),
          memoryCost (emitNbrStep ((((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'),
            csrOff I.G (oldIdx x).1), p)) u ≤ 4 :=
        memoryCost_emitNbrStep_le (I.n₁ + I.n₂) (twoM I.G) (n₁' + n₂') (csrOff I.G (oldIdx x).1)
      have hcost_n := memoryCost_iterate_le_of emitNbrStep 4
        (((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'), csrOff I.G (oldIdx x).1) hc_step
        (adjList I.G (oldIdx x)).length (0, ec0) t
      have hfilt_len_le : ∀ j, (((adjList I.G (oldIdx x)).take j).filter fun u =>
            sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + u.1) == 1).length ≤
          (adjList G' x).length := fun j => by
        have hlen_all : ((adjList I.G (oldIdx x)).filter fun u =>
            sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + u.1) == 1).length =
            (adjList G' x).length := by
          have := congrArg List.length (hadj_filter x)
          simpa using this
        rw [← hlen_all]
        have hsub : List.Sublist (((adjList I.G (oldIdx x)).take j).filter
            (fun u => sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + u.1) == 1))
            ((adjList I.G (oldIdx x)).filter
              (fun u => sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + u.1) == 1)) :=
          (List.take_sublist j _).filter _
        exact hsub.length_le
      have hinv_n := iterate_invariant_of emitNbrStep
        (((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'), csrOff I.G (oldIdx x).1)
        (fun rem (p : ℕ × ℕ) u =>
          p.1 + rem = (adjList I.G (oldIdx x)).length ∧
          p.2 = ec0 + ((((adjList I.G (oldIdx x)).take p.1).filter fun z =>
            sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + z.1) == 1).map
              (fun z => s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + z.1))).length ∧
          (∀ a, (a < outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + ec0 ∨
              outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') +
                (ec0 + (adjList G' x).length) ≤ a) → u.mem a = t.mem a) ∧
          (∀ (k_i : ℕ) (hk_i : k_i < ((((adjList I.G (oldIdx x)).take p.1).filter fun z =>
              sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + z.1) == 1).map
                (fun z => s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + z.1))).length),
            u.mem (outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + (ec0 + k_i)) =
              ((((adjList I.G (oldIdx x)).take p.1).filter fun z =>
                sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + z.1) == 1).map
                  (fun z => s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + z.1)))[k_i]))
        (fun rem ⟨j, ec⟩ u ⟨hsum, hec, hfr, hvals⟩ => by
          dsimp only at hsum hec hvals
          have hj_lt : j < (adjList I.G (oldIdx x)).length := by omega
          have hoff_lt : csrOff I.G (oldIdx x).1 + j < twoM I.G := by
            have := csrOff_add_deg_le I.G (oldIdx x); omega
          have hu_lo : ∀ a < outBase (I.n₁ + I.n₂) (twoM I.G), u.mem a = s2.mem a := fun a ha =>
            (hfr a (Or.inl (by omega))).trans (ht_lo a ha)
          set z := (adjList I.G (oldIdx x))[j]
          have htake_s : ((adjList I.G (oldIdx x)).take (j + 1)) =
              (adjList I.G (oldIdx x)).take j ++ [z] := List.take_succ_eq_append_getElem hj_lt
          have hpref_len_j : ((((adjList I.G (oldIdx x)).take j).filter fun z =>
              sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + z.1) == 1).map
                (fun z => s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + z.1))).length =
              (((adjList I.G (oldIdx x)).take j).filter fun z =>
                sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + z.1) == 1).length := by simp
          have hrem_strict : ∀ hkv_z : sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + z.1) = 1,
              ec < ec0 + (adjList G' x).length := fun hkv_z => by
            have hle_j1 := hfilt_len_le (j + 1)
            rw [htake_s, List.filter_append, List.length_append] at hle_j1
            have h1 : ([z].filter fun w =>
                sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + w.1) == 1).length = 1 := by
              simp [hkv_z]
            rw [h1] at hle_j1
            omega
          have hedge_eq : u.mem (edgeBase (I.n₁ + I.n₂) + csrOff I.G (oldIdx x).1 + j) = z.1 := by
            rw [hu_lo _ (by
              simp only [outBase_offset]
              simp only [edgeBase_offset, initFrontier_offset]; omega)]
            exact hs2_csr.2.2.2.2.2 (oldIdx x) j hj_lt
          have hkv_u : u.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + z.1) =
              sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + z.1) :=
            (hu_lo _ (by
              have := z.2; simp only [keepVtxBase_offset, outBase_offset]
              omega)).trans
              (hs2_pre _ (by have := z.2; simp only [keepVtxBase_offset, newIdBase_offset]; omega))
          by_cases hkv_z : sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + z.1) = 1
          · have hec_lt_end : ec < ec0 + (adjList G' x).length := hrem_strict hkv_z
            have hec_lt_tm : ec < twoM I.G := by omega
            obtain ⟨hr_s, hs_s⟩ :=
              emitNbrStep_eval_keep (n' := n₁' + n₂') hedge_eq z.2 (by omega) hec_lt_tm
                (hkv_u.trans hkv_z)
            rw [hr_s, hs_s, hu_lo _ (by
              have := z.2; simp only [newIdBase_offset, outBase_offset]; omega)]
            dsimp only
            rw [htake_s, List.filter_append, List.map_append]
            have htail : ([z].filter fun w =>
                sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + w.1) == 1).map
                  (fun w => s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + w.1)) =
                [s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + z.1)] := by simp [hkv_z]
            rw [htail]
            refine ⟨by omega, by simp [hec]; omega, fun a ha => ?_, fun k_i hk_i => ?_⟩
            · rw [Function.update_of_ne (by omega)]; exact hfr a ha
            · simp only [List.length_append, List.length_cons, List.length_nil,
              Nat.zero_add] at hk_i
              by_cases hki' : k_i < ((((adjList I.G (oldIdx x)).take j).filter fun w =>
                  sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + w.1) == 1).map
                    (fun w => s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + w.1))).length
              · rw [List.getElem_append_left hki', Function.update_of_ne (by omega)]
                exact hvals k_i hki'
              · have hkeq : k_i = ((((adjList I.G (oldIdx x)).take j).filter fun w =>
                    sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + w.1) == 1).map
                      (fun w => s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + w.1))).length := by
                  omega
                subst hkeq
                rw [List.getElem_append_right le_rfl]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                rw [show outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + (ec0 + _) =
                    outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + ec by omega,
                  Function.update_self]
          · have htail : ([z].filter fun w =>
                sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + w.1) == 1).map
                  (fun w => s2.mem (newIdBase (I.n₁ + I.n₂) (twoM I.G) + w.1)) = [] := by
              simp [hkv_z]
            obtain ⟨hr_s, hs_s⟩ :=
              emitNbrStep_eval_skip hedge_eq (by rw [hkv_u]; exact hkv_z)
            rw [hr_s, hs_s]
            dsimp only; rw [htake_s, List.filter_append, List.map_append, htail, List.append_nil]
            exact ⟨by omega, hec, hfr, hvals⟩)
        (n := (adjList I.G (oldIdx x)).length) (a := (0, ec0)) (s := t)
        ⟨Nat.zero_add _, by simp, fun _ _ => rfl, fun _ h => by simp at h⟩
      obtain ⟨hsum, hec, hfr, hvals⟩ := hinv_n
      have hres1 : resE.1 = (adjList I.G (oldIdx x)).length := by omega
      have htake_all : (adjList I.G (oldIdx x)).take resE.1 = adjList I.G (oldIdx x) := by
        rw [hres1]; exact List.take_of_length_le le_rfl
      rw [htake_all, hadj_filter x] at hec hvals
      simp only [List.length_map] at hec hvals
      refine ⟨hcost_n, Prod.ext hres1 hec, hfr, fun k_i hk_i => ?_⟩
      simpa using hvals k_i hk_i
    -- Bound on `twoM G' ≤ twoM I.G`
    have htwoM_le : twoM G' ≤ twoM I.G := by
      have hdeg_le : ∀ x : Fin (n₁' + n₂'), (adjList G' x).length ≤
        (adjList I.G (oldIdx x)).length :=
        fun x => by
          have := congrArg List.length (hadj_filter x)
          simp only [List.length_map] at this
          rw [← this]
          exact List.length_filter_le _ _
      have hinj : Function.Injective oldIdx := fun a b hab => by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt'
        · have := hold_strict a b hlt; rw [hab] at this; omega
        · have := hold_strict b a hgt'; rw [hab] at this; omega
      have hsum_le : ∑ x : Fin (n₁' + n₂'), (adjList G' x).length ≤
          ∑ x : Fin (n₁' + n₂'), (adjList I.G (oldIdx x)).length :=
        Finset.sum_le_sum fun x _ => hdeg_le x
      have hsub : ∑ x : Fin (n₁' + n₂'), (adjList I.G (oldIdx x)).length ≤
          ∑ v : Fin (I.n₁ + I.n₂), (adjList I.G v).length := by
        rw [← Finset.sum_image (f := fun v : Fin (I.n₁ + I.n₂) => (adjList I.G v).length)
          (fun a _ b _ h => hinj h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [twoM_eq_sum_deg G', twoM_eq_sum_deg I.G]
      exact hsum_le.trans hsub
    -- Step C: vertex emission loop over `v = 0 .. n - 1`
    have hemit_vtx_loop : ∀ m v vOut ec (t : Memory.State)
        (hsum : v + m = I.n₁ + I.n₂),
        vOut ≤ n₁' + n₂' →
        (∀ x : Fin (n₁' + n₂'), (oldIdx x).1 < v ↔ x.1 < vOut) →
        ec = csrOff G' vOut →
        (∀ a < outBase (I.n₁ + I.n₂) (twoM I.G), t.mem a = s2.mem a) →
        (∀ x < vOut, t.mem (outBase (I.n₁ + I.n₂) (twoM I.G) + 5 + x) = csrOff G' x) →
        (∀ e < ec, ∃ he : e < (csrEdges G').length,
          t.mem (outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + e) = (csrEdges G')[e]) →
        let rV := (Memory.spec 0).clientResult t
          (iterate emitVtxStep ((I.n₁ + I.n₂, twoM I.G), n₁' + n₂') m (v, (vOut, ec)))
        let tV := (Memory.spec 0).clientState t
          (iterate emitVtxStep ((I.n₁ + I.n₂, twoM I.G), n₁' + n₂') m (v, (vOut, ec)))
        memoryCost
            (iterate emitVtxStep ((I.n₁ + I.n₂, twoM I.G), n₁' + n₂') m (v, (vOut, ec))) t ≤
          4 * m + 4 * ∑ j : Fin m, (adjList I.G ⟨v + j.1, by have := j.2; omega⟩).length ∧
        rV = (I.n₁ + I.n₂, (n₁' + n₂', twoM G')) ∧
        (∀ a < outBase (I.n₁ + I.n₂) (twoM I.G), tV.mem a = s2.mem a) ∧
        (∀ x < n₁' + n₂', tV.mem (outBase (I.n₁ + I.n₂) (twoM I.G) + 5 + x) = csrOff G' x) ∧
        (∀ (e : ℕ) (he : e < twoM G'),
          tV.mem (outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + e) =
            (csrEdges G')[e]'(by rw [length_csrEdges]; exact he)) := by
      intro m
      induction m with
      | zero =>
        intro v vOut ec t hsum hvOut hord hec hlo hoff hedg
        have hv_eq : v = I.n₁ + I.n₂ := by omega
        have hvOut_eq : vOut = n₁' + n₂' := by
          by_contra hne
          have hlt : vOut < n₁' + n₂' := by omega
          have h1 : (oldIdx ⟨vOut, hlt⟩).1 < I.n₁ + I.n₂ := (oldIdx ⟨vOut, hlt⟩).2
          have h2 : vOut < vOut := (hord ⟨vOut, hlt⟩).mp (by omega)
          omega
        subst hvOut_eq
        have hec_eq : ec = twoM G' := hec.trans (csrOff_end G')
        refine ⟨by simp [iterate], ?_, hlo, hoff, fun e he => ?_⟩
        · dsimp only [iterate]; rw [clientResult_pure, hv_eq, hec_eq]
        · obtain ⟨_, hval⟩ := hedg e (by omega)
          exact hval
      | succ m ih =>
        intro v vOut ec t hsum hvOut hord hec hlo hoff hedg
        have hv_lt : v < I.n₁ + I.n₂ := by omega
        have hec_le_tm : ec ≤ twoM I.G := by
          have := csrOff_mono G' hvOut
          rw [csrOff_end] at this; omega
        have hkv_eq : t.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + v) =
            sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + v) :=
          (hlo _ (by simp only [keepVtxBase_offset, outBase_offset]; omega)).trans
            (hs2_pre _ (by simp only [keepVtxBase_offset, newIdBase_offset]; omega))
        by_cases hkv : sRed.mem (keepVtxBase (I.n₁ + I.n₂) (twoM I.G) + v) = 1
        · obtain ⟨x, hx_eq⟩ := hold_surj ⟨v, hv_lt⟩ hkv
          have hxv : (oldIdx x).1 = v := congrArg Fin.val hx_eq
          have hx_ge : vOut ≤ x.1 := by
            by_contra hlt
            have := (hord x).mpr (by omega)
            omega
          have hx_eq_vOut : x.1 = vOut := by
            by_contra hne
            have hlt : vOut < x.1 := by omega
            have hvOut_lt' : vOut < n₁' + n₂' := lt_trans hlt x.2
            have h1 : (oldIdx ⟨vOut, hvOut_lt'⟩).1 < (oldIdx x).1 :=
              hold_strict ⟨vOut, hvOut_lt'⟩ x hlt
            have h2 : vOut < vOut := (hord ⟨vOut, hvOut_lt'⟩).mp (by omega)
            omega
          have hvOut_lt : vOut < n₁' + n₂' := by omega
          have hx_fin : x = ⟨vOut, hvOut_lt⟩ := Fin.ext hx_eq_vOut
          set t1 := (Memory.spec 0).clientState t
            (Memory.write (outBase (I.n₁ + I.n₂) (twoM I.G) + 5 + vOut) ec)
          have ht1_def : t1 = ⟨Function.update t.mem (outBase (I.n₁ + I.n₂) (twoM I.G) + 5 + vOut)
              ec, t.frontier⟩ := clientState_write 0 t _ _
          have ht1_lo : ∀ a < outBase (I.n₁ + I.n₂) (twoM I.G), t1.mem a = s2.mem a :=
            fun a ha => by
            rw [ht1_def]; dsimp only
            rw [Function.update_of_ne (by omega)]; exact hlo a ha
          have hoff0 : t1.mem (offBase + v) = csrOff I.G v :=
            (ht1_lo _ (by
              simp only [outBase_offset]
              simp only [offBase_offset, initFrontier_offset]; omega)).trans
              (hs2_csr.2.2.2.2.1 v (by omega))
          have hoff1 : t1.mem (offBase + (v + 1)) = csrOff I.G (v + 1) :=
            (ht1_lo _ (by
              simp only [outBase_offset]
              simp only [offBase_offset, initFrontier_offset]; omega)).trans
              (hs2_csr.2.2.2.2.1 (v + 1) (by omega))
          have hdiff : csrOff I.G (v + 1) - csrOff I.G v = (adjList I.G ⟨v, hv_lt⟩).length := by
            rw [csrOff_succ I.G hv_lt]; omega
          have hoff_le : csrOff I.G v ≤ csrOff I.G (v + 1) ∧ csrOff I.G (v + 1) ≤ twoM I.G := by
            rw [csrOff_succ I.G hv_lt]
            exact ⟨Nat.le_add_right _ _, csrOff_add_deg_le I.G ⟨v, hv_lt⟩⟩
          have hec_next_le : ec + (adjList G' x).length ≤ twoM I.G := by
            have h1 := csrOff_add_deg_le G' x
            rw [hx_eq_vOut] at h1
            omega
          obtain ⟨hc_n, hr_n, hfr_n, hvals_n⟩ := hemit_nbr x ec t1 hec_next_le ht1_lo
          rw [hxv] at hc_n hr_n
          have hsub_eq : csrOff I.G (v + 1) - csrOff I.G v = (adjList I.G (oldIdx x)).length := by
            rw [hdiff, hx_eq]
          obtain ⟨hstep_res0, hstep_st0, hc1_0⟩ :=
            emitVtxStep_eval_keep (hkv_eq.trans hkv) hv_lt hvOut_lt (by omega) hec_le_tm
              t1 rfl hoff0 hoff1 hoff_le
          have hstep_res : (Memory.spec 0).clientResult t
              (emitVtxStep (((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'), (v, (vOut, ec)))) =
              (v + 1, (vOut + 1, ec + (adjList G' x).length)) := by
            rw [hstep_res0, hsub_eq, hr_n]
          set t' := (Memory.spec 0).clientState t
            (emitVtxStep (((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'), (v, (vOut, ec))))
          have ht'_eq : t' = (Memory.spec 0).clientState t1
              (iterate emitNbrStep (((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'), csrOff I.G (oldIdx x).1)
                (adjList I.G (oldIdx x)).length (0, ec)) := by
            rw [hstep_st0, hsub_eq, hxv]
          have hc1 : memoryCost
              (emitVtxStep (((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'), (v, (vOut, ec)))) t ≤
              4 + 4 * (adjList I.G ⟨v, hv_lt⟩).length := by
            rw [hc1_0, hdiff]
            rw [hx_eq] at hc_n
            omega
          have hord' : ∀ y : Fin (n₁' + n₂'), (oldIdx y).1 < v + 1 ↔ y.1 < vOut + 1 := fun y => by
            constructor
            · intro hlt
              by_cases hyv : (oldIdx y).1 = v
              · have : y = x := by
                  by_contra hne
                  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h1 | h2
                  · have := hold_strict y x h1; omega
                  · have := hold_strict x y h2; omega
                rw [this, hx_eq_vOut]; omega
              · have := (hord y).mp (by omega); omega
            · intro hlt
              by_cases hyv : y.1 = vOut
              · have : y = x := Fin.ext (hyv.trans hx_eq_vOut.symm)
                rw [this, hxv]; omega
              · have := (hord y).mpr (by omega); omega
          have hec' : ec + (adjList G' x).length = csrOff G' (vOut + 1) := by
            rw [hx_fin, hec, csrOff_succ G' hvOut_lt]
          have hlo' : ∀ a < outBase (I.n₁ + I.n₂) (twoM I.G), t'.mem a = s2.mem a := fun a ha => by
            rw [ht'_eq, hfr_n a (Or.inl (by omega))]; exact ht1_lo a ha
          have hoff' : ∀ y < vOut + 1,
              t'.mem (outBase (I.n₁ + I.n₂) (twoM I.G) + 5 + y) = csrOff G' y := fun y hy => by
            rw [ht'_eq, hfr_n _ (Or.inl (by omega)), ht1_def]; dsimp only
            by_cases hyv : y = vOut
            · subst hyv; rw [Function.update_self]; exact hec
            · rw [Function.update_of_ne (by omega)]; exact hoff y (by omega)
          have hedg' : ∀ e < ec + (adjList G' x).length, ∃ he : e < (csrEdges G').length,
              t'.mem (outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + e) =
                (csrEdges G')[e] := fun e he => by
            have he_len : e < (csrEdges G').length := by
              rw [length_csrEdges]
              have := csrOff_add_deg_le G' x; rw [hx_eq_vOut] at this; omega
            refine ⟨he_len, ?_⟩
            by_cases he_old : e < ec
            · rw [ht'_eq, hfr_n _ (Or.inl (by omega)), ht1_def]; dsimp only
              rw [Function.update_of_ne (by omega)]
              obtain ⟨_, hval⟩ := hedg e he_old
              exact hval
            · set k_i := e - ec
              have hki_lt : k_i < (adjList G' x).length := by omega
              rw [ht'_eq, show outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + e =
                  outBase (I.n₁ + I.n₂) (twoM I.G) + 6 + (n₁' + n₂') + (ec + k_i) by omega,
                hvals_n k_i hki_lt]
              have hcsr_e := getElem_csrEdges G' x k_i hki_lt
              have he_eq : csrOff G' x.1 + k_i = e := by rw [hx_eq_vOut]; omega
              simpa [he_eq] using hcsr_e.symm
          obtain ⟨hcm, hrm, hlom, hoffm, hedgm⟩ :=
            ih (v + 1) (vOut + 1) (ec + (adjList G' x).length) t' (by omega) (by omega) hord' hec'
              hlo' hoff' hedg'
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [iterate]
            rw [memoryCost_bind', hstep_res, Fin.sum_univ_succ]
            have hsum_eq : ∑ j : Fin m, (adjList I.G ⟨v + 1 + j.1, by omega⟩).length =
                ∑ j : Fin m, (adjList I.G ⟨v + j.succ.1, by omega⟩).length :=
              Finset.sum_congr rfl fun j _ => by
                congr 2; ext; simp [Fin.val_succ]; omega
            have hzero_eq : (⟨v + (0 : Fin (m + 1)).1, by omega⟩ : Fin (I.n₁ + I.n₂)) =
                ⟨v, hv_lt⟩ := Fin.ext (Nat.add_zero v)
            rw [hzero_eq, ← hsum_eq]
            dsimp only [t'] at hcm
            omega
          · dsimp only [iterate]; rw [clientResult_bind, hstep_res]; exact hrm
          · dsimp only [iterate]; rw [clientState_bind, hstep_res]; exact hlom
          · dsimp only [iterate]; rw [clientState_bind, hstep_res]; exact hoffm
          · dsimp only [iterate]; rw [clientState_bind, hstep_res]; exact hedgm
        · obtain ⟨hstep_res, hstep_st, hc1_0⟩ :=
            emitVtxStep_eval_skip (n' := n₁' + n₂') (vOut := vOut) (ec := ec)
              (by rw [hkv_eq]; exact hkv)
          have hc1 : memoryCost
              (emitVtxStep (((I.n₁ + I.n₂, twoM I.G), n₁' + n₂'), (v, (vOut, ec)))) t ≤
              4 + 4 * (adjList I.G ⟨v, hv_lt⟩).length := by omega
          have hord' : ∀ y : Fin (n₁' + n₂'), (oldIdx y).1 < v + 1 ↔ y.1 < vOut := fun y => by
            have hne : (oldIdx y).1 ≠ v := fun heq => hkv (heq ▸ hold_kv y)
            constructor
            · intro hlt; exact (hord y).mp (by omega)
            · intro hlt; have := (hord y).mpr hlt; omega
          obtain ⟨hcm, hrm, hlom, hoffm, hedgm⟩ :=
            ih (v + 1) vOut ec t (by omega) hvOut hord' hec hlo hoff hedg
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [iterate]
            rw [memoryCost_bind', hstep_res, hstep_st, Fin.sum_univ_succ]
            have hsum_eq : ∑ j : Fin m, (adjList I.G ⟨v + 1 + j.1, by omega⟩).length =
                ∑ j : Fin m, (adjList I.G ⟨v + j.succ.1, by omega⟩).length :=
              Finset.sum_congr rfl fun j _ => by
                congr 2; ext; simp [Fin.val_succ]; omega
            have hzero_eq : (⟨v + (0 : Fin (m + 1)).1, by omega⟩ : Fin (I.n₁ + I.n₂)) =
                ⟨v, hv_lt⟩ := Fin.ext (Nat.add_zero v)
            rw [hzero_eq, ← hsum_eq]
            omega
          · dsimp only [iterate]; rw [clientResult_bind, hstep_res, hstep_st]; exact hrm
          · dsimp only [iterate]; rw [clientState_bind, hstep_res, hstep_st]; exact hlom
          · dsimp only [iterate]; rw [clientState_bind, hstep_res, hstep_st]; exact hoffm
          · dsimp only [iterate]; rw [clientState_bind, hstep_res, hstep_st]; exact hedgm
    obtain ⟨hc_em_raw, hr_em, _, hoff_em, hedg_em⟩ :=
      hemit_vtx_loop (I.n₁ + I.n₂) 0 0 0 s2 (Nat.zero_add _) (Nat.zero_le _)
        (fun x => by simp) (csrOff_zero G').symm (fun _ _ => rfl)
        (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
    have hsum_all_deg : ∑ j : Fin (I.n₁ + I.n₂), (adjList I.G ⟨0 + j.1, by omega⟩).length =
        twoM I.G := by
      rw [twoM_eq_sum_deg]
      exact Finset.sum_congr rfl fun j _ => by congr 2; ext; simp
    rw [hsum_all_deg] at hc_em_raw
    set s3 := (Memory.spec 0).clientState s2
      (iterate emitVtxStep ((I.n₁ + I.n₂, twoM I.G), n₁' + n₂') (I.n₁ + I.n₂) (0, (0, 0)))
    have hr_id1' : (Memory.spec 0).clientResult sRed
        (iterate assignIdStep ((I.n₁ + I.n₂, twoM I.G), 0) I.n₁ (0, 0)) = (I.n₁, n₁') := by
      simpa [n₁'] using hr_id1
    have hr_id2' : (Memory.spec 0).clientResult s1
        (iterate assignIdStep ((I.n₁ + I.n₂, twoM I.G), I.n₁) I.n₂ (0, n₁')) =
        (I.n₂, n₁' + n₂') := hr_id2
    obtain ⟨hres_c, hs'_c, hc_c⟩ :=
      kernelCore_le_eval (k := I.k) (kCap := kCap) (s := s₀) sAl sRed s1 s2 s3
        rfl rfl hgt hr_id1' rfl hr_id2' rfl (by omega) hr_em rfl htwoM_le
    have hres_val : res = outBase (I.n₁ + I.n₂) (twoM I.G) := by
      dsimp only [res]; rw [hcore_unfold.1, hres_c]
    have hs'_val : s' = (Memory.spec 0).clientState s3 (do
          Memory.write (outBase (I.n₁ + I.n₂) (twoM I.G) + 5 + (n₁' + n₂')) (twoM G')
          Memory.write (outBase (I.n₁ + I.n₂) (twoM I.G)) (5 + (n₁' + n₂') + twoM G')
          Memory.write (outBase (I.n₁ + I.n₂) (twoM I.G) + 1) n₁'
          Memory.write (outBase (I.n₁ + I.n₂) (twoM I.G) + 2) n₂'
          Memory.write (outBase (I.n₁ + I.n₂) (twoM I.G) + 3) I.k
          Memory.write (outBase (I.n₁ + I.n₂) (twoM I.G) + 4) (twoM G')
          pure (outBase (I.n₁ + I.n₂) (twoM I.G))) := by
      dsimp only [s']; rw [hcore_unfold.2.1, hs'_c]
    have hcost_val : memoryCost (kernelProg ()) s₀ ≤ 100 * (I.n₁ + I.n₂ + twoM I.G + 1) := by
      rw [hcore_unfold.2.2, hc_c]
      simp only [kernelScratch_offset]
      omega
    have hout_val : outputList s'.mem (outBase (I.n₁ + I.n₂) (twoM I.G)) =
      (kernelMap I).encode := by
      rw [hkm, hs'_val]
      change outputList _ (outBase (I.n₁ + I.n₂) (twoM I.G)) = encodeInput G' I.k
      rw [outputList_eq_iff]
      set ob := outBase (I.n₁ + I.n₂) (twoM I.G)
      refine ⟨?_, fun ⟨i, hi⟩ => ?_⟩
      · simp only [client_simps, length_encodeInput]
        repeat rw [clientState_write]
        dsimp only
        rw [Function.update_of_ne (by omega : ob ≠ ob + 4),
          Function.update_of_ne (by omega : ob ≠ ob + 3),
          Function.update_of_ne (by omega : ob ≠ ob + 2),
          Function.update_of_ne (by omega : ob ≠ ob + 1),
          Function.update_self]
      · dsimp only at hi
        rw [length_encodeInput] at hi
        change ((Memory.spec 0).clientState s3 _).mem (ob + 1 + i) = (encodeInput G' I.k)[i]
        simp only [client_simps]
        repeat rw [clientState_write]
        dsimp only
        by_cases hi0 : i = 0
        · subst hi0
          rw [Function.update_of_ne (by omega : ob + 1 + 0 ≠ ob + 4),
            Function.update_of_ne (by omega : ob + 1 + 0 ≠ ob + 3),
            Function.update_of_ne (by omega : ob + 1 + 0 ≠ ob + 2),
            show ob + 1 + 0 = ob + 1 by omega, Function.update_self,
            getElem_encodeInput_zero G' I.k]
        · by_cases hi1 : i = 1
          · subst hi1
            rw [Function.update_of_ne (by omega : ob + 1 + 1 ≠ ob + 4),
              Function.update_of_ne (by omega : ob + 1 + 1 ≠ ob + 3),
              show ob + 1 + 1 = ob + 2 by omega, Function.update_self,
              getElem_encodeInput_one G' I.k]
          · by_cases hi2 : i = 2
            · subst hi2
              rw [Function.update_of_ne (by omega : ob + 1 + 2 ≠ ob + 4),
                show ob + 1 + 2 = ob + 3 by omega, Function.update_self,
                getElem_encodeInput_two G' I.k]
            · by_cases hi3 : i = 3
              · subst hi3
                rw [show ob + 1 + 3 = ob + 4 by omega, Function.update_self,
                  getElem_encodeInput_three G' I.k]
              · by_cases hioff : i < 4 + (n₁' + n₂' + 1)
                · set u := i - 4
                  have hu_le : u ≤ n₁' + n₂' := by omega
                  have hget_off : (encodeInput G' I.k)[i] = csrOff G' u := by
                    have hiu : i = 4 + u := by omega
                    simpa [hiu] using getElem_encodeInput_off G' I.k u hu_le
                      (by rw [length_encodeInput]; omega)
                  rw [hget_off]
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega)]
                  by_cases hu_end : u = n₁' + n₂'
                  · rw [hu_end, csrOff_end G', show ob + 1 + i = ob + 5 + (n₁' + n₂') by omega,
                      Function.update_self]
                  · rw [Function.update_of_ne (by omega), show ob + 1 + i = ob + 5 + u by omega]
                    exact hoff_em u (by omega)
                · set e := i - (4 + (n₁' + n₂' + 1))
                  have he_lt : e < twoM G' := by dsimp only [e]; omega
                  have hget_edg : (encodeInput G' I.k)[i] =
                      (csrEdges G')[e]'(by rw [length_csrEdges]; exact he_lt) := by
                    have hie : i = 5 + (n₁' + n₂') + e := by omega
                    simpa [hie] using getElem_encodeInput_edge G' I.k e he_lt
                      (by rw [length_encodeInput]; omega)
                  rw [hget_edg]
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    show ob + 1 + i = ob + 6 + (n₁' + n₂') + e by omega]
                  exact hedg_em e he_lt
    refine ⟨hcost_val, hres_val, hres_val ▸ hout_val, ?_⟩
    rw [hres_val, hkm]
    change outBase (I.n₁ + I.n₂) (twoM I.G) + (encodeInput G' I.k).length <
      kernelWorkspace (I.n₁ + I.n₂) (twoM I.G)
    rw [length_encodeInput]
    simp only [outBase_offset, kernelWorkspace_offset]
    omega

/-! ### Theorem 1 (`\label{thm:kernel}`, `main.tex:513-517`) -/

/-- **Theorem 1 (`\label{thm:kernel}`, `main.tex:513-517`)**: there is a single uniform Word-RAM
program over `Basis.exact` computing `kernelMap` in `O(n + m)` time at every fitting word width
`w ≥ logWidth 2 I.size`, producing an equivalent instance `(kernelMap I)` for both BEVS and BEOVS
with `(kernelMap I).k ≤ I.k` and:
* for all `1 ≤ I.k`: at most `6 * I.k` CISs and at most `6 * I.k * (I.k + 1)` vertices;
* for all `I.k : ℕ`: at most `max (6 * I.k) 4` CISs and at most `max (6 * I.k * (I.k + 1)) 4`
  vertices, and on every yes-instance at most `6 * I.k` CISs and `6 * I.k * (I.k + 1)` vertices
  even at `I.k = 0`. -/
theorem thm_kernel_wordRAM :
    ∃ (r C : ℕ) (prog : Program .exact r), 0 < C ∧
      prog.ComputesListInTime (fun _ => BipartiteInstance.encode)
        (fun I _ => C * (I.numVerts + I.numEdges + 1))
        (fun I w => logWidth 2 I.size ≤ w)
        (fun I => (kernelMap I).encode) ∧
      InputAdmissible (fun _ => BipartiteInstance.encode)
        (fun I w => logWidth 2 I.size ≤ w) ∧
      (∀ I : BipartiteInstance,
        (kernelMap I).k ≤ I.k ∧
        (∀ mode, IsYesInstance mode (kernelMap I).G (kernelMap I).k ↔
          IsYesInstance mode I.G I.k) ∧
        (1 ≤ I.k →
          Nat.card (CIS (kernelMap I).G) ≤ 6 * I.k ∧
          (kernelMap I).numVerts ≤ 6 * I.k * (I.k + 1)) ∧
        Nat.card (CIS (kernelMap I).G) ≤ max (6 * I.k) 4 ∧
        (kernelMap I).numVerts ≤ max (6 * I.k * (I.k + 1)) 4 ∧
        (∀ mode, IsYesInstance mode I.G I.k →
          Nat.card (CIS (kernelMap I).G) ≤ 6 * I.k ∧
          (kernelMap I).numVerts ≤ 6 * I.k * (I.k + 1))) := by
  obtain ⟨r, C₀, pc, prog, frontier, _, hprog⟩ :=
    kernelProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨r, 202 * C₀ + 2, prog, by omega, ?_,
    inputAdmissible_of_widthIndependent BipartiteInstance.encode _, fun I =>
      ⟨kernelMap_k_le I, kernelMap_equiv_and_bounds I⟩⟩
  intro I w hw hin
  let _ := I.decAdj
  have htm_eq : twoM I.G = 2 * I.numEdges := twoM_eq_two_mul_edgeCount I.hbip
  have hfit_ws : Fits w (kernelWorkspace (I.n₁ + I.n₂) (twoM I.G)) := by
    have hlt := kernelWorkspace_lt_sq (I.n₁ + I.n₂) (twoM I.G)
    have hsize : 5 + (I.n₁ + I.n₂) + twoM I.G = I.size := by
      rw [I.size_eq, I.numVerts_eq]; omega
    rw [hsize] at hlt
    exact (fits_of_lt_pow hlt).mono hw
  have hlen_fit : Fits w (I.encode.length + 1) := by
    rw [I.length_encode]
    exact hfit_ws.of_le (by
      rw [I.size_eq, I.numVerts_eq, kernelWorkspace_offset, initFrontier_offset]; omega)
  have hk_fit : Fits w I.k := hin.2 I.k I.k_mem_encode
  have hcsr0 := csrLoaded_init I.G I.k
  have hsafe : (Memory.State.init I.encode).frontier =
        initFrontier ((Memory.State.init I.encode).mem 1 + (Memory.State.init I.encode).mem 2)
          ((Memory.State.init I.encode).mem 4) ∧
      Fits w (kernelWorkspace
        ((Memory.State.init I.encode).mem 1 + (Memory.State.init I.encode).mem 2)
        ((Memory.State.init I.encode).mem 4)) := by
    have hfr0 := I.init_frontier_eq
    rw [I.numVerts_eq, I.encode_eq] at hfr0
    rw [I.encode_eq]
    rw [hcsr0.1, hcsr0.2.1, hcsr0.2.2.2.1]
    exact ⟨hfr0, hfit_ws⟩
  have hv := validHistory_kernelProg (G := I.G) hfit_ws hk_fit
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () I.encode (fun j => Fin.elim0 j) (Nat.zero_le _) hlen_fit hin hsafe hv
  rw [clientResult_width w (kernelProg ())] at hhalt
  rw [clientState_width w (kernelProg ())] at hmem
  obtain ⟨hmc, hres_eq, hout_eq, hfit_out⟩ := kernelProg_spec_and_cost I
  set outPtr := (Memory.spec 0).clientResult (Memory.State.init I.encode) (kernelProg ())
  have hword_eq : WordEncoding.encode (α := ℕ) outPtr 0 = outPtr := rfl
  rw [hword_eq] at hhalt
  have hymem : y.mem =
      ((Memory.spec 0).clientState (Memory.State.init I.encode) (kernelProg ())).mem :=
    congrArg Memory.State.mem hmem
  have hsteps : steps + 1 ≤ (202 * C₀ + 2) * (I.numVerts + I.numEdges + 1) := by
    have hmc' : memoryCost (kernelProg ()) (Memory.State.init I.encode) ≤
        200 * (I.numVerts + I.numEdges + 1) := by omega
    calc steps + 1
        ≤ C₀ * (memoryCost (kernelProg ()) (Memory.State.init I.encode) + 0 + 1) + 1 := hbound
      _ ≤ C₀ * (200 * (I.numVerts + I.numEdges + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C₀ (by omega)) 1
      _ ≤ (202 * C₀ + 2) * (I.numVerts + I.numEdges + 1) := by nlinarith
  refine ⟨steps + 1, ⟨⟨pc, y⟩, steps, outPtr, hruns, hhalt, ?_, ?_, rfl⟩, hsteps⟩
  · rw [hymem]; exact hout_eq
  · dsimp only
    exact hfit_ws.of_le (by
      rw [← htm_eq, I.numVerts_eq] at hfit_out; omega)

/-- Uniform polynomial-time list-computation certificate (`UniformComputableListInPolyTime`) for
`kernelMap`. -/
theorem thm_kernel_uniformPolyTime :
    UniformComputableListInPolyTime .exact
      (fun I => (kernelMap I).encode)
      (fun _ => BipartiteInstance.encode)
      BipartiteInstance.size := by
  obtain ⟨r, C, prog, _, hcomp, hadm, _⟩ := thm_kernel_wordRAM
  refine ⟨fun s => C * (s + 1),
    Cslib.polynomiallyBounded_iff_le.2 ⟨C, 1, fun s => by simp⟩,
    2, by decide, r, prog, ?_, hadm⟩
  exact hcomp.mono (fun I _ => Nat.mul_le_mul_left C (by
    rw [I.size_eq]; omega)) (fun _ _ h => h)

end Papers.arxiv_2505_05213
