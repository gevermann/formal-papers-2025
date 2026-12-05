module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "On
   Repetitive Finite Automata with Translucent Words", arXiv:2507.15315,
   https://arxiv.org/abs/2507.15315, DOI: https://doi.org/10.4204/EPTCS.422.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15315.Defs
public import Papers.arxiv_2507_15315.EncodedRDFAwtw
public import Papers.arxiv_2507_15315.EncodedPCP

import Mathlib.Tactic.Ring

/-!
# PCP Reduction Soundness and Completeness for `RDFAwtw`s

Proves the homomorphic projection invariants, soundness, and completeness of the binary-PCP
reduction `pcpToFinRDFAwtw` (`A_{(f, g)}`, `main.tex:845-895`) used in `Undecidability.lean` to
establish Theorem `ThmUndec` and Corollaries `CorUndec2`–`CorUndec5`.
-/

public section

namespace Papers.arxiv_2507_15315

open Cslib.PostCorrespondence
open scoped Computability

/-! ### Projections and homomorphic invariants for `A_P` and `A'_P` -/

/-- Projection `π_a` extracting unprimed binary letters (`0 ↦ false`, `1 ↦ true`). -/
@[expose] def projUnprimed : List ℕ → List Bool
  | [] => []
  | 0 :: t => false :: projUnprimed t
  | 1 :: t => true :: projUnprimed t
  | _ :: t => projUnprimed t

/-- Projection `π'` extracting primed binary letters (`2 ↦ false`, `3 ↦ true`). -/
@[expose] def projPrimed : List ℕ → List Bool
  | [] => []
  | 2 :: t => false :: projPrimed t
  | 3 :: t => true :: projPrimed t
  | _ :: t => projPrimed t

/-- Projection extracting domino-index letters `x_i = 4 + i` (`i < m`). -/
@[expose] def projSigma (m : ℕ) : List ℕ → List (Fin m)
  | [] => []
  | c :: t =>
    if h : 4 ≤ c ∧ c - 4 < m then ⟨c - 4, h.2⟩ :: projSigma m t else projSigma m t

theorem projUnprimed_append (u v : List ℕ) :
    projUnprimed (u ++ v) = projUnprimed u ++ projUnprimed v := by
  induction u with
  | nil => rfl
  | cons c t ih =>
    match c with
    | 0 => simp [projUnprimed, ih]
    | 1 => simp [projUnprimed, ih]
    | _ + 2 => simp [projUnprimed, ih]

theorem projPrimed_append (u v : List ℕ) :
    projPrimed (u ++ v) = projPrimed u ++ projPrimed v := by
  induction u with
  | nil => rfl
  | cons c t ih =>
    match c with
    | 0 => simp [projPrimed, ih]
    | 1 => simp [projPrimed, ih]
    | 2 => simp [projPrimed, ih]
    | 3 => simp [projPrimed, ih]
    | _ + 4 => simp [projPrimed, ih]

theorem projSigma_append (m : ℕ) (u v : List ℕ) :
    projSigma m (u ++ v) = projSigma m u ++ projSigma m v := by
  induction u with
  | nil => rfl
  | cons c t ih =>
    simp only [List.cons_append, projSigma]
    split_ifs <;> simp [ih]

theorem projUnprimed_eq_nil_of_forall_ge_two {u : List ℕ} (h : ∀ c ∈ u, 2 ≤ c) :
    projUnprimed u = [] := by
  induction u with
  | nil => rfl
  | cons c t ih =>
    have hc : 2 ≤ c := h c List.mem_cons_self
    have ht : projUnprimed t = [] := ih fun x hx ↦ h x (List.mem_cons_of_mem c hx)
    match c with
    | 0 => omega
    | 1 => omega
    | _ + 2 => simp [projUnprimed, ht]

theorem projPrimed_eq_nil_of_forall_ne_two_three {u : List ℕ}
    (h : ∀ c ∈ u, c ≠ 2 ∧ c ≠ 3) : projPrimed u = [] := by
  induction u with
  | nil => rfl
  | cons c t ih =>
    have hc := h c List.mem_cons_self
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem c hx)
    match c with
    | 0 => simp [projPrimed, ht]
    | 1 => simp [projPrimed, ht]
    | 2 => exact absurd rfl hc.1
    | 3 => exact absurd rfl hc.2
    | _ + 4 => simp [projPrimed, ht]

theorem projSigma_eq_nil_of_forall_lt_four {m : ℕ} {u : List ℕ} (h : ∀ c ∈ u, c < 4) :
    projSigma m u = [] := by
  induction u with
  | nil => rfl
  | cons c t ih =>
    have hc := h c List.mem_cons_self
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem c hx)
    simp only [projSigma, show ¬(4 ≤ c ∧ c - 4 < m) by omega, ↓reduceDIte, ht]

theorem projUnprimed_nil : projUnprimed [] = [] := rfl

theorem projPrimed_nil : projPrimed [] = [] := rfl

theorem projSigma_nil (m : ℕ) : projSigma m [] = [] := rfl

theorem projSigma_cons_of_mem {m c : ℕ} (t : List ℕ) (h : 4 ≤ c ∧ c - 4 < m) :
    projSigma m (c :: t) = ⟨c - 4, h.2⟩ :: projSigma m t := by
  simp only [projSigma, h, and_self, ↓reduceDIte]

theorem projSigma_cons_of_not_mem {m c : ℕ} (t : List ℕ) (h : ¬ (4 ≤ c ∧ c - 4 < m)) :
    projSigma m (c :: t) = projSigma m t := by
  simp only [projSigma, h, ↓reduceDIte]

/-- Language over `Fin n` induced by a list of raw `List ℕ` words. -/
@[expose] def langOfNatList (n : ℕ) (L : List (List ℕ)) : Language (Fin n) :=
  { u : List (Fin n) | u.map Fin.val ∈ L }

theorem toRNFAwtw_tau_eq_langOfNatList (M : FinRDFAwtw) (q : Fin M.raw.numStates) :
    M.toRNFAwtw.tau q = langOfNatList M.raw.numLetters (M.raw.tau.getD q.1 []) := rfl

theorem projUnprimed_eq_projPrimed_of_kstar {n : ℕ} {w : List (Fin n)} {L : List (List ℕ)}
    (hL : ∀ g ∈ L, projUnprimed g = projPrimed g)
    (hw : w ∈ (langOfNatList n L)∗) :
    projUnprimed (w.map Fin.val) = projPrimed (w.map Fin.val) := by
  rcases Language.mem_kstar.mp hw with ⟨S, rfl, hS⟩
  clear hw
  induction S with
  | nil => simp [projUnprimed, projPrimed]
  | cons x S' ih =>
    have hx : x.map Fin.val ∈ L := hS x List.mem_cons_self
    rw [List.flatten_cons, List.map_append, projUnprimed_append, projPrimed_append,
      hL _ hx, ih fun y hy ↦ hS y (List.mem_cons_of_mem x hy)]

private theorem list_drop_eq_getD_cons {l : List Bool} {j : ℕ} (hj : j < l.length) :
    l.drop j = l.getD j false :: l.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]

private theorem list_drop_eq_singleton_getD {l : List Bool} {j : ℕ} (hj : j < l.length)
    (hlast : ¬ j + 1 < l.length) : l.drop j = [l.getD j false] := by
  rw [list_drop_eq_getD_cons hj, List.drop_of_length_le (by omega)]

private theorem list_mem_kstar_of_singletons {α : Type*} {L : Language α} :
    ∀ {l : List α}, (∀ y ∈ l, [y] ∈ L) → l ∈ L∗
  | [], _ => Language.nil_mem_kstar L
  | y :: _, h =>
    append_mem_kstar (mem_kstar_of_mem (h y List.mem_cons_self))
      (list_mem_kstar_of_singletons fun a ha ↦ h a (List.mem_cons_of_mem y ha))

/-- Remaining expected top suffix for state `q` of `A_P` (or `A'_P`). -/
@[expose] def pcpRemTop (P : List (Domino Bool)) (B q : ℕ) : List Bool :=
  if q < 3 then []
  else
    let k := q - 3
    let block := k / B
    let j := k % B
    let i := block / 2
    let isBot := block % 2
    if i < P.length ∧ isBot = 0 then (P.getD i ⟨[], []⟩).top.drop j else []

/-- Remaining expected bottom suffix for state `q` of `A_P` (or `A'_P`). -/
@[expose] def pcpRemBot (P : List (Domino Bool)) (B q : ℕ) : List Bool :=
  if q < 3 then []
  else
    let k := q - 3
    let block := k / B
    let j := k % B
    let i := block / 2
    let isBot := block % 2
    if i < P.length then
      if isBot = 0 then (P.getD i ⟨[], []⟩).bottom
      else (P.getD i ⟨[], []⟩).bottom.drop j
    else []

theorem pcpRemTop_of_lt_three (P : List (Domino Bool)) (B : ℕ) {q : ℕ} (hq : q < 3) :
    pcpRemTop P B q = [] := by
  simp [pcpRemTop, hq]

theorem pcpRemBot_of_lt_three (P : List (Domino Bool)) (B : ℕ) {q : ℕ} (hq : q < 3) :
    pcpRemBot P B q = [] := by
  simp [pcpRemBot, hq]

theorem pcpRemTop_of_q3 (P : List (Domino Bool)) :
    pcpRemTop P (pcpStride P) (3 + 2 * P.length * pcpStride P) = [] := by
  unfold pcpRemTop
  have hge : ¬ (3 + 2 * P.length * pcpStride P < 3) := by omega
  have hdiv : (3 + 2 * P.length * pcpStride P - 3) / pcpStride P = 2 * P.length := by
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (pcpStride_pos P)]
  have hi : ¬ ((3 + 2 * P.length * pcpStride P - 3) / pcpStride P / 2 < P.length) := by
    rw [hdiv]; omega
  simp only [hge, hi, false_and, ↓reduceIte]

theorem pcpRemBot_of_q3 (P : List (Domino Bool)) :
    pcpRemBot P (pcpStride P) (3 + 2 * P.length * pcpStride P) = [] := by
  unfold pcpRemBot
  have hge : ¬ (3 + 2 * P.length * pcpStride P < 3) := by omega
  have hdiv : (3 + 2 * P.length * pcpStride P - 3) / pcpStride P = 2 * P.length := by
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (pcpStride_pos P)]
  have hi : ¬ ((3 + 2 * P.length * pcpStride P - 3) / pcpStride P / 2 < P.length) := by
    rw [hdiv]; omega
  simp only [hge, hi, ↓reduceIte]

theorem pcp_block_decode {B i j : ℕ} (hB : 0 < B) (hj : j < B) :
    let p := 3 + (2 * i) * B + j
    let q := 3 + (2 * i + 1) * B + j
    ((p - 3) / B / 2 = i ∧ (p - 3) / B % 2 = 0 ∧ (p - 3) % B = j) ∧
    ((q - 3) / B / 2 = i ∧ (q - 3) / B % 2 = 1 ∧ (q - 3) % B = j) := by
  dsimp only
  have hp0 : 3 + 2 * i * B + j - 3 = j + B * (2 * i) := by
    rw [Nat.add_assoc 3, Nat.add_sub_cancel_left]; ring
  have hq0 : 3 + (2 * i + 1) * B + j - 3 = j + B * (2 * i + 1) := by
    rw [Nat.add_assoc 3, Nat.add_sub_cancel_left]; ring
  have hp1 : (3 + 2 * i * B + j - 3) / B = 2 * i := by
    rw [hp0, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hj, zero_add]
  have hp2 : (3 + 2 * i * B + j - 3) % B = j := by
    rw [hp0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hq1 : (3 + (2 * i + 1) * B + j - 3) / B = 2 * i + 1 := by
    rw [hq0, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hj, zero_add]
  have hq2 : (3 + (2 * i + 1) * B + j - 3) % B = j := by
    rw [hq0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  refine ⟨⟨?_, ?_, hp2⟩, ⟨?_, ?_, hq2⟩⟩ <;> [rw [hp1]; rw [hp1]; rw [hq1]; rw [hq1]] <;> omega

private theorem pcpRem_afterTop {P : List (Domino Bool)} {i : ℕ} (hi : i < P.length) :
    pcpRemTop P (pcpStride P) (pcpAfterTop (pcpStride P) i (P.getD i ⟨[], []⟩)) = [] ∧
    pcpRemBot P (pcpStride P) (pcpAfterTop (pcpStride P) i (P.getD i ⟨[], []⟩)) =
      (P.getD i ⟨[], []⟩).bottom := by
  by_cases hbot : (P.getD i ⟨[], []⟩).bottom.length = 0
  · rw [pcpAfterTop_of_nil hbot]
    have hnil : (P.getD i ⟨[], []⟩).bottom = [] := List.eq_nil_of_length_eq_zero hbot
    rw [hnil]; simp [pcpRemTop, pcpRemBot]
  · rw [pcpAfterTop_of_pos (by omega)]
    have hdec := (pcp_block_decode (i := i) (j := 0) (pcpStride_pos P) (pcpStride_pos P)).2
    have hge : ¬ (3 + (2 * i + 1) * pcpStride P < 3) := by omega
    have hd1 : (3 + (2 * i + 1) * pcpStride P - 3) / pcpStride P / 2 = i := by
      simpa using hdec.1
    have hd2 : (3 + (2 * i + 1) * pcpStride P - 3) / pcpStride P % 2 = 1 := by
      simpa using hdec.2.1
    have hd3 : (3 + (2 * i + 1) * pcpStride P - 3) % pcpStride P = 0 := by simp
    simp only [pcpRemTop, pcpRemBot, hge, ↓reduceIte, hd1, hd2, hd3, hi, one_ne_zero, and_false,
      List.drop_zero, and_self]

private theorem pcpRem_startDom {P : List (Domino Bool)} {i : ℕ} (hi : i < P.length) :
    pcpRemTop P (pcpStride P) (pcpStartDom (pcpStride P) i (P.getD i ⟨[], []⟩)) =
      (P.getD i ⟨[], []⟩).top ∧
    pcpRemBot P (pcpStride P) (pcpStartDom (pcpStride P) i (P.getD i ⟨[], []⟩)) =
      (P.getD i ⟨[], []⟩).bottom := by
  by_cases htop : (P.getD i ⟨[], []⟩).top.length = 0
  · rw [pcpStartDom_of_nil htop]
    have hnil : (P.getD i ⟨[], []⟩).top = [] := List.eq_nil_of_length_eq_zero htop
    rw [hnil]; exact pcpRem_afterTop hi
  · rw [pcpStartDom_of_pos (by omega)]
    have hdec := (pcp_block_decode (i := i) (j := 0) (pcpStride_pos P) (pcpStride_pos P)).1
    have hge : ¬ (3 + 2 * i * pcpStride P < 3) := by omega
    have hd1 : (3 + 2 * i * pcpStride P - 3) / pcpStride P / 2 = i := by
      simpa using hdec.1
    have hd2 : (3 + 2 * i * pcpStride P - 3) / pcpStride P % 2 = 0 := by
      simpa using hdec.2.1
    have hd3 : (3 + 2 * i * pcpStride P - 3) % pcpStride P = 0 := by simp
    simp only [pcpRemTop, pcpRemBot, hge, ↓reduceIte, hd1, hd2, hd3, hi, and_self,
      List.drop_zero]

/-- Single read-step invariant shared by `A_P` and `A'_P`. -/
theorem pcp_core_read_step_sound {P : List (Domino Bool)} {n : ℕ}
    {q q' : ℕ} {u v : List (Fin n)} {c : Fin n}
    (hq_pos : q ≠ 0)
    (hu : u ∈ (langOfNatList n (pcpTauRow P (pcpStride P) q))∗)
    (hdelta : pcpDeltaCell P (pcpStride P) q c.1 = some q')
    (ihTop : projUnprimed ((u ++ v).map Fin.val) =
      pcpRemTop P (pcpStride P) q' ++ tops ((projSigma P.length ((u ++ v).map Fin.val)).map P.get))
    (ihBot : projPrimed ((u ++ v).map Fin.val) =
      pcpRemBot P (pcpStride P) q' ++
        bottoms ((projSigma P.length ((u ++ v).map Fin.val)).map P.get)) :
    projUnprimed ((u ++ c :: v).map Fin.val) =
      pcpRemTop P (pcpStride P) q ++
        tops ((projSigma P.length ((u ++ c :: v).map Fin.val)).map P.get) ∧
    projPrimed ((u ++ c :: v).map Fin.val) =
      pcpRemBot P (pcpStride P) q ++
        bottoms ((projSigma P.length ((u ++ c :: v).map Fin.val)).map P.get) := by
  have hB : 0 < pcpStride P := pcpStride_pos P
  rcases pcpDeltaCell_eq_some_cases hq_pos hdelta with
    ⟨hq3, h4, hi, hq'eq⟩ | ⟨hq3, hi, hbot, htop, hc_top, hq'eq⟩ |
      ⟨hq3, hi, hbot, hbotlen, hc_bot, hq'eq⟩
  · have htau0 : pcpTauRow P (pcpStride P) q = [] := pcpTauRow_of_pos_lt_three P _ hq_pos hq3
    have hu0 : u = [] := by
      rcases Language.mem_kstar.mp hu with ⟨S, rfl, hS⟩
      cases S with
      | nil => rfl
      | cons x _ =>
        have hx : x.map Fin.val ∈ pcpTauRow P (pcpStride P) q := hS x List.mem_cons_self
        rw [htau0] at hx; cases hx
    subst hu0
    rw [List.nil_append] at ihTop ihBot ⊢
    obtain ⟨hremT, hremB⟩ := pcpRem_startDom hi
    rw [hq'eq, hremT] at ihTop
    rw [hq'eq, hremB] at ihBot
    have hc_unp : projUnprimed (c.1 :: v.map Fin.val) = projUnprimed (v.map Fin.val) := by
      match hcv : c.1 with | 0 | 1 => omega | _ + 2 => rfl
    have hc_prm : projPrimed (c.1 :: v.map Fin.val) = projPrimed (v.map Fin.val) := by
      match hcv : c.1 with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl
    have hc_sig : projSigma P.length (c.1 :: v.map Fin.val) =
        ⟨c.1 - 4, hi⟩ :: projSigma P.length (v.map Fin.val) :=
      projSigma_cons_of_mem _ ⟨h4, hi⟩
    have hget : P.get ⟨c.1 - 4, hi⟩ = P.getD (c.1 - 4) ⟨[], []⟩ := by
      simp [List.getD_eq_getElem?_getD, hi]
    simp only [List.map_cons, hc_unp, hc_prm, hc_sig, tops_cons, bottoms_cons,
      hget, pcpRemTop, pcpRemBot, hq3, ↓reduceIte, List.nil_append]
    exact ⟨ihTop, ihBot⟩
  · have htau_u : ∀ x ∈ u.map Fin.val, 2 ≤ x := by
      rcases Language.mem_kstar.mp hu with ⟨S, rfl, hS⟩
      intro x hx
      rw [List.map_flatten, List.mem_flatten] at hx
      rcases hx with ⟨y, hy, hxy⟩
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      have hz' : z.map Fin.val ∈ pcpTauRow P (pcpStride P) q := hS z hz
      rw [pcpTauRow_top P _ hq_pos hq3 hi hbot htop] at hz'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hz'
      rcases hz' with (h1 | h2) | ⟨r, _, hr⟩
      · rw [h1] at hxy; simp at hxy; omega
      · rw [h2] at hxy; simp at hxy; omega
      · rw [← hr] at hxy; simp at hxy; omega
    have hu_unp : projUnprimed (u.map Fin.val) = [] :=
      projUnprimed_eq_nil_of_forall_ge_two htau_u
    let i := (q - 3) / pcpStride P / 2
    let j := (q - 3) % pcpStride P
    have hi' : i < P.length := hi
    have htop' : j < (P.getD i ⟨[], []⟩).top.length := htop
    have hremT : pcpRemTop P (pcpStride P) q = (P.getD i ⟨[], []⟩).top.drop j := by
      unfold pcpRemTop; simp [hq3, hi, hbot, i, j]
    have hremB : pcpRemBot P (pcpStride P) q = (P.getD i ⟨[], []⟩).bottom := by
      unfold pcpRemBot; simp [hq3, hi, hbot, i]
    have hc_lt2 : c.1 < 2 := by split_ifs at hc_top <;> omega
    have hc_unp : projUnprimed [c.1] = [(P.getD i ⟨[], []⟩).top.getD j false] := by
      dsimp only [i, j]
      cases hbit : (P.getD ((q - 3) / pcpStride P / 2) ⟨[], []⟩).top.getD
          ((q - 3) % pcpStride P) false <;>
        rw [hbit] at hc_top <;> simp [hc_top, projUnprimed]
    have hc_prm : projPrimed [c.1] = [] := by
      match hcv : c.1 with | 0 | 1 => rfl | _ + 2 => omega
    have hc_sig : projSigma P.length [c.1] = [] :=
      projSigma_cons_of_not_mem _ (by omega)
    by_cases htop1 : j + 1 < (P.getD i ⟨[], []⟩).top.length
    · have hq'_eq : q' = 3 + (2 * i) * pcpStride P + (j + 1) := by
        simpa only [i, j, htop1, ↓reduceIte] using hq'eq
      have hdec := (pcp_block_decode (i := i) (j := j + 1) hB
        (lt_trans htop1 (lt_pcpStride_top hi'))).1
      have hge' : ¬(3 + 2 * i * pcpStride P + (j + 1) < 3) := by omega
      have hremT' : pcpRemTop P (pcpStride P) q' = (P.getD i ⟨[], []⟩).top.drop (j + 1) := by
        rw [hq'_eq]; unfold pcpRemTop
        simp only [hge', ↓reduceIte, hdec.1, hdec.2.1, hdec.2.2, hi', and_self]
      have hremB' : pcpRemBot P (pcpStride P) q' = (P.getD i ⟨[], []⟩).bottom := by
        rw [hq'_eq]; unfold pcpRemBot
        simp only [hge', ↓reduceIte, hdec.1, hdec.2.1, hi']
      have hdrop := list_drop_eq_getD_cons htop'
      simp only [List.map_append, List.map_cons, projUnprimed_append, projPrimed_append,
        projSigma_append, hu_unp, List.nil_append] at ihTop ihBot ⊢
      rw [show c.1 :: v.map Fin.val = [c.1] ++ v.map Fin.val from rfl,
        projUnprimed_append, projPrimed_append, projSigma_append, hc_unp, hc_prm, hc_sig,
        List.nil_append]
      rw [hremT'] at ihTop
      rw [hremB'] at ihBot
      rw [hremT, hremB, hdrop, ihTop]
      exact ⟨rfl, ihBot⟩
    · have hq'_eq : q' = pcpAfterTop (pcpStride P) i (P.getD i ⟨[], []⟩) := by
        simpa only [i, j, htop1, ↓reduceIte] using hq'eq
      obtain ⟨hremT', hremB'⟩ := pcpRem_afterTop hi'
      rw [hq'_eq, hremT', List.nil_append] at ihTop
      rw [hq'_eq, hremB'] at ihBot
      have hdrop := list_drop_eq_singleton_getD htop' htop1
      simp only [List.map_append, List.map_cons, projUnprimed_append, projPrimed_append,
        projSigma_append, hu_unp, List.nil_append] at ihTop ihBot ⊢
      rw [show c.1 :: v.map Fin.val = [c.1] ++ v.map Fin.val from rfl,
        projUnprimed_append, projPrimed_append, projSigma_append, hc_unp, hc_prm, hc_sig,
        List.nil_append]
      rw [hremT, hremB, hdrop, ihTop]
      exact ⟨rfl, ihBot⟩
  · have htau_u : ∀ x ∈ u.map Fin.val, x ≠ 2 ∧ x ≠ 3 := by
      rcases Language.mem_kstar.mp hu with ⟨S, rfl, hS⟩
      intro x hx
      rw [List.map_flatten, List.mem_flatten] at hx
      rcases hx with ⟨y, hy, hxy⟩
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      have hz' : z.map Fin.val ∈ pcpTauRow P (pcpStride P) q := hS z hz
      rw [pcpTauRow_bot P _ hq_pos hq3 hi hbot hbotlen] at hz'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hz'
      rcases hz' with (h1 | h2) | ⟨r, _, hr⟩
      · rw [h1] at hxy; simp at hxy; omega
      · rw [h2] at hxy; simp at hxy; omega
      · rw [← hr] at hxy; simp at hxy; omega
    have hu_prm : projPrimed (u.map Fin.val) = [] :=
      projPrimed_eq_nil_of_forall_ne_two_three htau_u
    let i := (q - 3) / pcpStride P / 2
    let j := (q - 3) % pcpStride P
    have hi' : i < P.length := hi
    have hbotlen' : j < (P.getD i ⟨[], []⟩).bottom.length := hbotlen
    have hremT : pcpRemTop P (pcpStride P) q = [] := by unfold pcpRemTop; simp [hq3, hbot]
    have hremB : pcpRemBot P (pcpStride P) q = (P.getD i ⟨[], []⟩).bottom.drop j := by
      unfold pcpRemBot; simp [hq3, hi, hbot, i, j]
    have hc_23 : c.1 = 2 ∨ c.1 = 3 := by split_ifs at hc_bot <;> omega
    have hc_prm : projPrimed [c.1] = [(P.getD i ⟨[], []⟩).bottom.getD j false] := by
      dsimp only [i, j]
      cases hbit : (P.getD ((q - 3) / pcpStride P / 2) ⟨[], []⟩).bottom.getD
          ((q - 3) % pcpStride P) false <;>
        rw [hbit] at hc_bot <;> simp [hc_bot, projPrimed]
    have hc_unp : projUnprimed [c.1] = [] := by
      rcases hc_23 with h | h <;> simp [h, projUnprimed]
    have hc_sig : projSigma P.length [c.1] = [] :=
      projSigma_cons_of_not_mem _ (by omega)
    by_cases hbot1 : j + 1 < (P.getD i ⟨[], []⟩).bottom.length
    · have hq'_eq : q' = 3 + (2 * i + 1) * pcpStride P + (j + 1) := by
        simpa only [i, j, hbot1, ↓reduceIte] using hq'eq
      have hdec := (pcp_block_decode (i := i) (j := j + 1) hB
        (lt_trans hbot1 (lt_pcpStride_bottom hi'))).2
      have hge' : ¬(3 + (2 * i + 1) * pcpStride P + (j + 1) < 3) := by omega
      have hremT' : pcpRemTop P (pcpStride P) q' = [] := by
        rw [hq'_eq]; unfold pcpRemTop
        simp only [hge', ↓reduceIte, hdec.2.1, one_ne_zero, and_false]
      have hremB' : pcpRemBot P (pcpStride P) q' =
          (P.getD i ⟨[], []⟩).bottom.drop (j + 1) := by
        rw [hq'_eq]; unfold pcpRemBot
        simp only [hge', ↓reduceIte, hdec.1, hdec.2.1, hdec.2.2, hi', one_ne_zero]
      have hdrop := list_drop_eq_getD_cons hbotlen'
      simp only [List.map_append, List.map_cons, projUnprimed_append, projPrimed_append,
        projSigma_append, hu_prm, List.nil_append] at ihTop ihBot ⊢
      rw [show c.1 :: v.map Fin.val = [c.1] ++ v.map Fin.val from rfl,
        projUnprimed_append, projPrimed_append, projSigma_append, hc_unp, hc_prm, hc_sig,
        List.nil_append]
      rw [hremT', List.nil_append] at ihTop
      rw [hremB'] at ihBot
      rw [hremT, hremB, hdrop, List.nil_append, ihBot]
      exact ⟨ihTop, rfl⟩
    · have hq'_eq : q' = 2 := by simpa only [i, j, hbot1, ↓reduceIte] using hq'eq
      have hremT' : pcpRemTop P (pcpStride P) q' = [] := by rw [hq'_eq]; simp [pcpRemTop]
      have hremB' : pcpRemBot P (pcpStride P) q' = [] := by rw [hq'_eq]; simp [pcpRemBot]
      have hdrop := list_drop_eq_singleton_getD hbotlen' hbot1
      simp only [List.map_append, List.map_cons, projUnprimed_append, projPrimed_append,
        projSigma_append, hu_prm, List.nil_append] at ihTop ihBot ⊢
      rw [show c.1 :: v.map Fin.val = [c.1] ++ v.map Fin.val from rfl,
        projUnprimed_append, projPrimed_append, projSigma_append, hc_unp, hc_prm, hc_sig,
        List.nil_append]
      rw [hremT', List.nil_append] at ihTop
      rw [hremB', List.nil_append] at ihBot
      rw [hremT, hremB, hdrop, List.nil_append, ihBot]
      exact ⟨ihTop, rfl⟩

/-- Exact soundness invariant for `pcpToFinRDFAwtw P`: every accepted word `w` has a nonempty
domino-index projection `is = projSigma P.length (w.map Fin.val)` solving `P`, with
`projUnprimed (w.map Fin.val) = tops (is.map P.get)`. -/
theorem pcpToFinRDFAwtw_sound (P : List (Domino Bool))
    {w : List (Fin (pcpToFinRDFAwtw P).raw.numLetters)}
    (hw : w ∈ (pcpToFinRDFAwtw P).language) :
    let is := projSigma P.length (w.map Fin.val)
    is ≠ [] ∧
    projUnprimed (w.map Fin.val) = tops (is.map P.get) ∧
    projPrimed (w.map Fin.val) = bottoms (is.map P.get) ∧
    tops (is.map P.get) = bottoms (is.map P.get) := by
  let M := pcpToFinRDFAwtw P
  let A := M.toRNFAwtw
  let B := pcpStride P
  have hsteps_inv : ∀ (t : ℕ) (q : Fin M.raw.numStates) (x : List (Fin M.raw.numLetters)),
      q.1 ≠ 0 → A.StepsN t (.state q x) .accept →
      projUnprimed (x.map Fin.val) =
        pcpRemTop P B q.1 ++ tops ((projSigma P.length (x.map Fin.val)).map P.get) ∧
      projPrimed (x.map Fin.val) =
        pcpRemBot P B q.1 ++ bottoms ((projSigma P.length (x.map Fin.val)).map P.get) := by
    intro t
    induction t with
    | zero => intro q x _ h; rw [RNFAwtw.stepsN_zero_iff] at h; cases h
    | succ t ih =>
      intro q x hq0 h
      rw [RNFAwtw.stepsN_succ_iff] at h
      rcases h with ⟨cfg, hstep, ht⟩
      cases hstep with
      | @read _ q' _ u v c hx hu hq' =>
        subst hx
        have hq_lt : q.1 < 3 + 2 * P.length * B := q.2
        have hc_lt : c.1 < P.length + 4 := c.2
        have htau_eq : M.raw.tau.getD q.1 [] = pcpTauRow P B q.1 :=
          pcpToFinRDFAwtw_tau_getD P hq_lt
        have hdelta_eq : (M.raw.delta.getD q.1 []).getD c.1 none = pcpDeltaCell P B q.1 c.1 :=
          pcpToFinRDFAwtw_delta_getD P hq_lt hc_lt
        have hcell : pcpDeltaCell P B q.1 c.1 = some q'.1 := by
          rw [M.toRNFAwtw_delta, hdelta_eq] at hq'
          cases hcd : pcpDeltaCell P B q.1 c.1 with
          | none => rw [hcd] at hq'; exact hq'.elim
          | some r => rw [hcd] at hq'; exact congrArg some hq'.symm
        obtain ⟨ihT, ihB⟩ := ih q' (u ++ v) (pcpDeltaCell_ne_zero hcell) ht
        have hu' : u ∈ (langOfNatList M.raw.numLetters (pcpTauRow P B q.1))∗ := by
          rwa [toRNFAwtw_tau_eq_langOfNatList, htau_eq] at hu
        exact pcp_core_read_step_sound hq0 hu' hcell ihT ihB
      | rejectRead _ _ _ _ =>
        cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t, ht⟩)
      | acceptSentinel hx_ks hacc =>
        have hq_lt : q.1 < 3 + 2 * P.length * B := q.2
        have hsent_eq : M.raw.sentinel.getD q.1 .reject = pcpSentinelCell q.1 :=
          pcpToFinRDFAwtw_sentinel_getD P hq_lt
        have hq2 : q.1 = 2 := by
          rw [M.toRNFAwtw_sentinel, hsent_eq] at hacc
          by_cases h2 : q.1 = 2
          · exact h2
          · rw [pcpSentinelCell_other hq0 h2] at hacc; cases hacc
        have htau0 : M.raw.tau.getD q.1 [] = [] := by
          rw [pcpToFinRDFAwtw_tau_getD P hq_lt, hq2,
            pcpTauRow_of_pos_lt_three P _ (by omega) (by omega)]
        have hx0 : x = [] := by
          rcases Language.mem_kstar.mp hx_ks with ⟨S, rfl, hS⟩
          cases S with
          | nil => rfl
          | cons y _ =>
            have hy : y.map Fin.val ∈ M.raw.tau.getD q.1 [] := hS y List.mem_cons_self
            rw [htau0] at hy; cases hy
        subst hx0
        simp [hq2, pcpRemTop, pcpRemBot, projUnprimed, projPrimed, projSigma]
      | rejectSentinel _ _ =>
        cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t, ht⟩)
      | gotoSentinel _ hgoto _ =>
        have hq_lt : q.1 < 3 + 2 * P.length * B := q.2
        have hsent_eq : M.raw.sentinel.getD q.1 .reject = pcpSentinelCell q.1 :=
          pcpToFinRDFAwtw_sentinel_getD P hq_lt
        rw [M.toRNFAwtw_sentinel, hsent_eq] at hgoto
        by_cases h2 : q.1 = 2
        · rw [h2, pcpSentinelCell_two] at hgoto; cases hgoto
        · rw [pcpSentinelCell_other hq0 h2] at hgoto; cases hgoto
  rw [FinRDFAwtw.mem_language_iff] at hw
  rcases (RNFAwtw.mem_language_iff A).mp hw with ⟨q₀, hq₀, hst⟩
  have hq₀_eq : q₀ = ⟨0, M.valid.1⟩ := hq₀
  subst hq₀_eq
  rw [RNFAwtw.steps_iff_exists_stepsN] at hst
  rcases hst with ⟨t, ht⟩
  cases t with
  | zero => rw [RNFAwtw.stepsN_zero_iff] at ht; cases ht
  | succ t₁ =>
    rw [RNFAwtw.stepsN_succ_iff] at ht
    rcases ht with ⟨cfg₁, hs₁, ht₁⟩
    cases hs₁ with
    | @read _ _ _ _ _ c _ _ hq' =>
      have hc_lt : c.1 < P.length + 4 := c.2
      rw [M.toRNFAwtw_delta, pcpToFinRDFAwtw_delta_getD P (by dsimp only; omega) hc_lt,
        pcpDeltaCell_zero] at hq'
      exact hq'.elim
    | rejectRead _ _ _ _ =>
      cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t₁, ht₁⟩)
    | acceptSentinel _ hacc =>
      rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtw_sentinel_getD P (by dsimp only; omega),
        pcpSentinelCell_zero] at hacc
      cases hacc
    | rejectSentinel _ _ =>
      cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t₁, ht₁⟩)
    | @gotoSentinel _ q₁ _ _ hw_ks hgoto hq₁ =>
      have hq₁1 : q₁.1 = 1 := by
        rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtw_sentinel_getD P (by dsimp only; omega),
          pcpSentinelCell_zero] at hgoto
        cases hgoto; exact hq₁
      have hproj_eq : projUnprimed (w.map Fin.val) = projPrimed (w.map Fin.val) := by
        have htau0 : M.raw.tau.getD 0 [] = pcpTauRow P B 0 :=
          pcpToFinRDFAwtw_tau_getD P (by omega)
        refine projUnprimed_eq_projPrimed_of_kstar (L := pcpTauRow P B 0) ?_ ?_
        · intro g hg
          rw [pcpTauRow_zero] at hg
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
            List.mem_range] at hg
          rcases hg with (rfl | rfl) | ⟨r, _, rfl⟩
          · rfl
          · rfl
          · rw [Nat.add_comm 4 r]; rfl
        · rwa [toRNFAwtw_tau_eq_langOfNatList, htau0] at hw_ks
      obtain ⟨hT, hB_inv⟩ := hsteps_inv t₁ q₁ w (by omega) ht₁
      simp only [hq₁1, pcpRemTop, pcpRemBot, show (1 : ℕ) < 3 by omega, ↓reduceIte,
        List.nil_append] at hT hB_inv
      have hsig_ne : projSigma P.length (w.map Fin.val) ≠ [] := by
        cases t₁ with
        | zero => rw [RNFAwtw.stepsN_zero_iff] at ht₁; cases ht₁
        | succ t₂ =>
          rw [RNFAwtw.stepsN_succ_iff] at ht₁
          rcases ht₁ with ⟨cfg₂, hs₂, ht₂⟩
          cases hs₂ with
          | @read _ _ _ u v c hw_eq hu hq₂ =>
            have hc_lt : c.1 < P.length + 4 := c.2
            have htau1 : M.raw.tau.getD q₁.1 [] = [] := by
              rw [pcpToFinRDFAwtw_tau_getD P (by omega), hq₁1,
                pcpTauRow_of_pos_lt_three P _ (by omega) (by omega)]
            have hu0 : u = [] := by
              rcases Language.mem_kstar.mp hu with ⟨S, rfl, hS⟩
              cases S with
              | nil => rfl
              | cons y _ =>
                have hy : y.map Fin.val ∈ M.raw.tau.getD q₁.1 [] := hS y List.mem_cons_self
                rw [htau1] at hy; cases hy
            subst hu0
            have h4 : 4 ≤ c.1 ∧ c.1 - 4 < P.length := by
              rw [M.toRNFAwtw_delta, pcpToFinRDFAwtw_delta_getD P (by omega) hc_lt, hq₁1] at hq₂
              by_contra hnot
              rw [pcpDeltaCell_of_pos_lt_three_none P _ (by omega) (by omega) hnot] at hq₂
              exact hq₂.elim
            rw [hw_eq, List.nil_append, List.map_cons, projSigma_cons_of_mem _ h4]
            exact List.cons_ne_nil _ _
          | rejectRead _ _ _ _ =>
            cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t₂, ht₂⟩)
          | acceptSentinel _ hacc =>
            rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtw_sentinel_getD P (by omega), hq₁1,
              pcpSentinelCell_other (by omega) (by omega)] at hacc
            cases hacc
          | rejectSentinel _ _ =>
            cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t₂, ht₂⟩)
          | gotoSentinel _ hgoto _ =>
            rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtw_sentinel_getD P (by omega), hq₁1,
              pcpSentinelCell_other (by omega) (by omega)] at hgoto
            cases hgoto
      exact ⟨hsig_ne, hT, hB_inv, hT.symm.trans (hproj_eq.trans hB_inv)⟩

/-! ### Completeness of `pcpToFinRDFAwtw`: every PCP solution yields accepted words -/

/-- Encode `is : List (Fin m)` into `Σ`-letters `x_i = 4 + i`. -/
@[expose] def encodeSigma {m n : ℕ} (hn : m + 4 ≤ n) (is : List (Fin m)) : List (Fin n) :=
  is.map fun i ↦ ⟨4 + i.1, by omega⟩

/-- Encode `bs : List Bool` via `ψ₂` (`false ↦ [0, 2]`, `true ↦ [1, 3]`). -/
@[expose] def encodePsi2 {n : ℕ} (hn : 4 ≤ n) : List Bool → List (Fin n)
  | [] => []
  | false :: t => ⟨0, by omega⟩ :: ⟨2, by omega⟩ :: encodePsi2 hn t
  | true :: t => ⟨1, by omega⟩ :: ⟨3, by omega⟩ :: encodePsi2 hn t

theorem encodeSigma_nil {m n : ℕ} (hn : m + 4 ≤ n) : encodeSigma hn [] = [] := rfl

theorem encodeSigma_cons {m n : ℕ} (hn : m + 4 ≤ n) (i : Fin m) (t : List (Fin m)) :
    encodeSigma hn (i :: t) = ⟨4 + i.1, by omega⟩ :: encodeSigma hn t := rfl

theorem encodeSigma_append {m n : ℕ} (hn : m + 4 ≤ n) (is js : List (Fin m)) :
    encodeSigma hn (is ++ js) = encodeSigma hn is ++ encodeSigma hn js :=
  List.map_append

theorem encodeSigma_mem_ge_four {m n : ℕ} (hn : m + 4 ≤ n) (is : List (Fin m)) :
    ∀ c ∈ encodeSigma hn is, 4 ≤ c.1 := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨r, _, rfl⟩
  dsimp only; omega

theorem encodeSigma_map_lift {m n₁ n₂ : ℕ} (h₁ : m + 4 ≤ n₁) (h₂ : m + 4 ≤ n₂)
    (f : Fin n₁ → Fin n₂) (hf : ∀ c, (f c).1 = c.1) (is : List (Fin m)) :
    (encodeSigma h₁ is).map f = encodeSigma h₂ is := by
  induction is with
  | nil => rfl
  | cons i t ih =>
    simp only [encodeSigma, List.map_cons, List.cons.injEq]
    exact ⟨Fin.ext (hf _), ih⟩

theorem projSigma_encodeSigma {m n : ℕ} (h : m + 4 ≤ n) (js : List (Fin m)) :
    projSigma m ((encodeSigma h js).map Fin.val) = js := by
  induction js with
  | nil => rfl
  | cons i t ih =>
    rcases i with ⟨i, hi⟩
    have hcond : 4 ≤ 4 + i ∧ 4 + i - 4 < m := ⟨by omega, by omega⟩
    change projSigma m ((4 + i) :: (encodeSigma h t).map Fin.val) = ⟨i, hi⟩ :: t
    rw [projSigma_cons_of_mem _ hcond]
    simp only [Nat.add_sub_cancel_left, ih]

theorem encodePsi2_nil {n : ℕ} (hn : 4 ≤ n) : encodePsi2 hn [] = [] := rfl

theorem encodePsi2_cons_false {n : ℕ} (hn : 4 ≤ n) (t : List Bool) :
    encodePsi2 hn (false :: t) = ⟨0, by omega⟩ :: ⟨2, by omega⟩ :: encodePsi2 hn t := rfl

theorem encodePsi2_cons_true {n : ℕ} (hn : 4 ≤ n) (t : List Bool) :
    encodePsi2 hn (true :: t) = ⟨1, by omega⟩ :: ⟨3, by omega⟩ :: encodePsi2 hn t := rfl

theorem encodePsi2_append {n : ℕ} (hn : 4 ≤ n) (u v : List Bool) :
    encodePsi2 hn (u ++ v) = encodePsi2 hn u ++ encodePsi2 hn v := by
  induction u with
  | nil => rfl
  | cons b t ih => cases b <;> simp [encodePsi2, ih]

theorem encodePsi2_map_lift {n₁ n₂ : ℕ} (h₁ : 4 ≤ n₁) (h₂ : 4 ≤ n₂)
    (f : Fin n₁ → Fin n₂) (hf : ∀ c, (f c).1 = c.1) (bs : List Bool) :
    (encodePsi2 h₁ bs).map f = encodePsi2 h₂ bs := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp only [encodePsi2, List.map_cons, List.cons.injEq] <;>
      exact ⟨Fin.ext (hf _), Fin.ext (hf _), ih⟩

theorem projUnprimed_encodePsi2 {n : ℕ} (hn : 4 ≤ n) (bs : List Bool) :
    projUnprimed ((encodePsi2 hn bs).map Fin.val) = bs := by
  induction bs with
  | nil => rfl
  | cons b t ih => cases b <;> simp [encodePsi2, projUnprimed, ih]

theorem projPrimed_encodePsi2 {n : ℕ} (hn : 4 ≤ n) (bs : List Bool) :
    projPrimed ((encodePsi2 hn bs).map Fin.val) = bs := by
  induction bs with
  | nil => rfl
  | cons b t ih => cases b <;> simp [encodePsi2, projPrimed, ih]

theorem encodePsi2_lt_four {n : ℕ} (hn : 4 ≤ n) (bs : List Bool) :
    ∀ c ∈ encodePsi2 hn bs, c.1 < 4 := by
  induction bs with
  | nil => simp [encodePsi2]
  | cons b t ih =>
    cases b with
    | false =>
      intro c hc
      simp only [encodePsi2, List.mem_cons] at hc
      rcases hc with rfl | rfl | h
      · dsimp only; omega
      · dsimp only; omega
      · exact ih c h
    | true =>
      intro c hc
      simp only [encodePsi2, List.mem_cons] at hc
      rcases hc with rfl | rfl | h
      · dsimp only; omega
      · dsimp only; omega
      · exact ih c h

private theorem exists_first_pred {α : Type*} (p : α → Prop) :
    ∀ {l : List α}, (∃ x ∈ l, p x) → ∃ u x v, l = u ++ x :: v ∧ p x ∧ ∀ y ∈ u, ¬ p y := by
  classical
  intro l
  induction l with
  | nil => rintro ⟨_, h, _⟩; cases h
  | cons a t ih =>
    intro hex
    by_cases ha : p a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have hex' : ∃ x ∈ t, p x := by
        rcases hex with ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact absurd hpx ha
        · exact ⟨x, hxt, hpx⟩
      obtain ⟨u, x, v, rfl, hpx, hno⟩ := ih hex'
      refine ⟨a :: u, x, v, rfl, hpx, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyu
      · exact ha
      · exact hno y hyu

/-- Completeness for a single `pState` chain in `A_P`. -/
private theorem pcp_run_pState (P : List (Domino Bool)) (i : Fin P.length) :
    let M := pcpToFinRDFAwtw P
    let A := M.toRNFAwtw
    let B := pcpStride P
    let d := P.getD i.1 ⟨[], []⟩
    ∀ (k j : ℕ), j + k = d.top.length →
      ∀ (X z : List (Fin M.raw.numLetters)),
        (∀ c ∈ X, 4 ≤ c.1) →
        (∀ c ∈ z, c.1 < 4) →
        ∀ (u v : List Bool),
          projUnprimed (z.map Fin.val) = d.top.drop j ++ u →
          projPrimed (z.map Fin.val) = v →
          ∃ z', (∀ c ∈ z', c.1 < 4) ∧
            projUnprimed (z'.map Fin.val) = u ∧
            projPrimed (z'.map Fin.val) = v ∧
            A.Steps
              (.state ⟨if j < d.top.length then 3 + (2 * i.1) * B + j
                else pcpAfterTop B i.1 d, by
                  split_ifs with hlt
                  · exact (pcp_state_bound i.2 (lt_trans hlt (lt_pcpStride_top i.2))).1
                  · exact pcpAfterTop_lt i.2⟩ (X ++ z))
              (.state ⟨pcpAfterTop B i.1 d, pcpAfterTop_lt i.2⟩ (X ++ z')) := by
  intro M A B d k
  induction k with
  | zero =>
    intro j hj X z hX hz u v hunp hprm
    have hge : ¬ (j < d.top.length) := by omega
    rw [List.drop_of_length_le (by omega), List.nil_append] at hunp
    refine ⟨z, hz, hunp, hprm, ?_⟩
    simp only [hge, ↓reduceIte]
    exact A.steps_refl _
  | succ k ih =>
    intro j hj X z hX hz u v hunp hprm
    have hj_lt : j < d.top.length := by omega
    have hdrop : d.top.drop j = d.top.getD j false :: d.top.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj_lt]; simp [List.getD_eq_getElem?_getD, hj_lt]
    have hex : ∃ c ∈ z, c.1 < 2 := by
      by_contra hno
      have hno' : ∀ c ∈ z, 2 ≤ c.1 := fun c hc ↦ Nat.le_of_not_lt fun hlt ↦ hno ⟨c, hc, hlt⟩
      have hnil := projUnprimed_eq_nil_of_forall_ge_two (u := z.map Fin.val) fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact hno' c hc
      rw [hnil, hdrop] at hunp; cases hunp
    obtain ⟨z₁, c, z₂, hz_eq, hc2, hno⟩ :=
      exists_first_pred (fun c : Fin M.raw.numLetters ↦ c.1 < 2) hex
    have hz₁_unp : projUnprimed (z₁.map Fin.val) = [] :=
      projUnprimed_eq_nil_of_forall_ge_two fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        have := hno y hy; omega
    have hbit : c.1 = if d.top.getD j false then 1 else 0 := by
      rw [hz_eq, List.map_append, List.map_cons, projUnprimed_append, hz₁_unp, List.nil_append,
        hdrop, List.cons_append] at hunp
      match hcv : c.1 with
      | 0 => simp only [hcv, projUnprimed, List.cons.injEq] at hunp; rw [← hunp.1]; rfl
      | 1 => simp only [hcv, projUnprimed, List.cons.injEq] at hunp; rw [← hunp.1]; rfl
      | _ + 2 => omega
    have hunp' : projUnprimed ((z₁ ++ z₂).map Fin.val) = d.top.drop (j + 1) ++ u := by
      rw [hz_eq, List.map_append, List.map_cons, projUnprimed_append, hz₁_unp, List.nil_append,
        hdrop, List.cons_append] at hunp
      rw [List.map_append, projUnprimed_append, hz₁_unp, List.nil_append]
      match hcv : c.1 with
      | 0 => simp only [hcv, projUnprimed, List.cons.injEq] at hunp; exact hunp.2
      | 1 => simp only [hcv, projUnprimed, List.cons.injEq] at hunp; exact hunp.2
      | _ + 2 => omega
    have hprm' : projPrimed ((z₁ ++ z₂).map Fin.val) = v := by
      rw [hz_eq, List.map_append, List.map_cons, projPrimed_append] at hprm
      rw [List.map_append, projPrimed_append]
      have hc_prm : projPrimed (c.1 :: z₂.map Fin.val) = projPrimed (z₂.map Fin.val) := by
        match hcv : c.1 with | 0 | 1 => rfl | _ + 2 => omega
      rwa [hc_prm] at hprm
    have hz'_lt : ∀ y ∈ z₁ ++ z₂, y.1 < 4 := fun y hy ↦ by
      rcases List.mem_append.mp hy with h1 | h2
      · exact hz y (hz_eq ▸ List.mem_append_left _ h1)
      · exact hz y (hz_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem c h2))
    have hq_lt : 3 + (2 * i.1) * B + j < 3 + 2 * P.length * B :=
      (pcp_state_bound i.2 (lt_trans hj_lt (lt_pcpStride_top i.2))).1
    let q : Fin M.raw.numStates := ⟨3 + (2 * i.1) * B + j, hq_lt⟩
    let qNext : Fin M.raw.numStates :=
      ⟨if j + 1 < d.top.length then 3 + (2 * i.1) * B + (j + 1) else pcpAfterTop B i.1 d, by
        split_ifs with hlt
        · exact (pcp_state_bound i.2 (lt_trans hlt (lt_pcpStride_top i.2))).1
        · exact pcpAfterTop_lt i.2⟩
    have hdec := (pcp_block_decode (i := i.1) (j := j) (pcpStride_pos P)
      (lt_trans hj_lt (lt_pcpStride_top i.2))).1
    have htau_ks : X ++ z₁ ∈ (A.tau q)∗ := by
      have htau_q : M.raw.tau.getD q.1 [] =
          [[2], [3]] ++ (List.range P.length).map fun r ↦ [4 + r] := by
        dsimp only [q]
        rw [pcpToFinRDFAwtw_tau_getD P hq_lt,
          pcpTauRow_top P _ (by omega) (by omega) (by simpa only [B, hdec.1] using i.2)
            hdec.2.1 (by simpa only [B, hdec.1, hdec.2.2] using hj_lt)]
      refine list_mem_kstar_of_singletons fun y hy ↦ ?_
      change [y.1] ∈ M.raw.tau.getD q.1 []
      rw [htau_q]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range]
      rcases List.mem_append.mp hy with h1 | h2
      · have hy4 := hX y h1
        have hylt : y.1 < P.length + 4 := y.2
        exact Or.inr ⟨y.1 - 4, by omega, by congr 1; omega⟩
      · have hy4 := hz y (hz_eq ▸ List.mem_append_left _ h2)
        have hyn2 := hno y h2
        have : y.1 = 2 ∨ y.1 = 3 := by omega
        rcases this with h | h
        · exact Or.inl (Or.inl (by simp [h]))
        · exact Or.inl (Or.inr (by simp [h]))
    have hqNext_mem : qNext ∈ A.delta q c := by
      have hc_lt : c.1 < P.length + 4 := c.2
      rw [M.toRNFAwtw_delta]
      have hcell : (M.raw.delta.getD q.1 []).getD c.1 none = some qNext.1 := by
        dsimp only [q, qNext]
        rw [pcpToFinRDFAwtw_delta_getD P hq_lt hc_lt]
        have htop_cell := pcpDeltaCell_top_some P (pcpStride P)
          (q := 3 + (2 * i.1) * pcpStride P + j) (c := c.1)
          (by omega) (by omega) (by simpa only [hdec.1] using i.2) hdec.2.1
          (by simpa only [hdec.1, hdec.2.2, d] using hj_lt)
          (by simpa only [hdec.1, hdec.2.2, d] using hbit)
        simpa only [hdec.1, hdec.2.2, B, d] using htop_cell
      rw [hcell]; rfl
    have hstep : A.Step (.state q (X ++ z)) (.state qNext (X ++ (z₁ ++ z₂))) := by
      have hw : X ++ z = (X ++ z₁) ++ c :: z₂ := by rw [hz_eq, List.append_assoc]
      have hres : (X ++ z₁) ++ z₂ = X ++ (z₁ ++ z₂) := List.append_assoc X z₁ z₂
      rw [← hres]
      exact RNFAwtw.Step.read hw htau_ks hqNext_mem
    obtain ⟨z', hz', hunp'', hprm'', hrest⟩ := ih (j + 1) (by omega) X (z₁ ++ z₂) hX hz'_lt u v
      hunp' hprm'
    refine ⟨z', hz', hunp'', hprm'', ?_⟩
    simp only [hj_lt, ↓reduceIte]
    exact A.steps_head hstep hrest

/-- Completeness for a single `qState` chain in `A_P`. -/
private theorem pcp_run_qState (P : List (Domino Bool)) (i : Fin P.length) :
    let M := pcpToFinRDFAwtw P
    let A := M.toRNFAwtw
    let B := pcpStride P
    let d := P.getD i.1 ⟨[], []⟩
    ∀ (k j : ℕ), j + k = d.bottom.length →
      ∀ (X z : List (Fin M.raw.numLetters)),
        (∀ c ∈ X, 4 ≤ c.1) →
        (∀ c ∈ z, c.1 < 4) →
        ∀ (u v : List Bool),
          projUnprimed (z.map Fin.val) = u →
          projPrimed (z.map Fin.val) = d.bottom.drop j ++ v →
          ∃ z', (∀ c ∈ z', c.1 < 4) ∧
            projUnprimed (z'.map Fin.val) = u ∧
            projPrimed (z'.map Fin.val) = v ∧
            A.Steps
              (.state ⟨if j < d.bottom.length then 3 + (2 * i.1 + 1) * B + j else 2, by
                  split_ifs with hlt
                  · exact (pcp_state_bound i.2 (lt_trans hlt (lt_pcpStride_bottom i.2))).2
                  · rw [pcpToFinRDFAwtw_numStates]; omega⟩ (X ++ z))
              (.state ⟨2, by rw [pcpToFinRDFAwtw_numStates]; omega⟩ (X ++ z')) := by
  intro M A B d k
  induction k with
  | zero =>
    intro j hj X z hX hz u v hunp hprm
    have hge : ¬ (j < d.bottom.length) := by omega
    rw [List.drop_of_length_le (by omega), List.nil_append] at hprm
    refine ⟨z, hz, hunp, hprm, ?_⟩
    simp only [hge, ↓reduceIte]
    exact A.steps_refl _
  | succ k ih =>
    intro j hj X z hX hz u v hunp hprm
    have hj_lt : j < d.bottom.length := by omega
    have hdrop : d.bottom.drop j = d.bottom.getD j false :: d.bottom.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj_lt]; simp [List.getD_eq_getElem?_getD, hj_lt]
    have hex : ∃ c ∈ z, c.1 = 2 ∨ c.1 = 3 := by
      by_contra hno
      have hno' : ∀ c ∈ z, c.1 ≠ 2 ∧ c.1 ≠ 3 :=
        fun c hc ↦ ⟨fun h ↦ hno ⟨c, hc, Or.inl h⟩, fun h ↦ hno ⟨c, hc, Or.inr h⟩⟩
      have hnil := projPrimed_eq_nil_of_forall_ne_two_three (u := z.map Fin.val) fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact hno' c hc
      rw [hnil, hdrop] at hprm; cases hprm
    obtain ⟨z₁, c, z₂, hz_eq, hc23, hno⟩ :=
      exists_first_pred (fun c : Fin M.raw.numLetters ↦ c.1 = 2 ∨ c.1 = 3) hex
    have hz₁_prm : projPrimed (z₁.map Fin.val) = [] :=
      projPrimed_eq_nil_of_forall_ne_two_three fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact ⟨fun h ↦ hno y hy (Or.inl h), fun h ↦ hno y hy (Or.inr h)⟩
    have hbit : c.1 = if d.bottom.getD j false then 3 else 2 := by
      rw [hz_eq, List.map_append, List.map_cons, projPrimed_append, hz₁_prm, List.nil_append,
        hdrop, List.cons_append] at hprm
      rcases hc23 with hcv | hcv
      · simp only [hcv, projPrimed, List.cons.injEq] at hprm; rw [hcv, ← hprm.1]; rfl
      · simp only [hcv, projPrimed, List.cons.injEq] at hprm; rw [hcv, ← hprm.1]; rfl
    have hprm' : projPrimed ((z₁ ++ z₂).map Fin.val) = d.bottom.drop (j + 1) ++ v := by
      rw [hz_eq, List.map_append, List.map_cons, projPrimed_append, hz₁_prm, List.nil_append,
        hdrop, List.cons_append] at hprm
      rw [List.map_append, projPrimed_append, hz₁_prm, List.nil_append]
      rcases hc23 with hcv | hcv <;> simp only [hcv, projPrimed, List.cons.injEq] at hprm <;>
        exact hprm.2
    have hunp' : projUnprimed ((z₁ ++ z₂).map Fin.val) = u := by
      rw [hz_eq, List.map_append, List.map_cons, projUnprimed_append] at hunp
      rw [List.map_append, projUnprimed_append]
      have hc_unp : projUnprimed (c.1 :: z₂.map Fin.val) = projUnprimed (z₂.map Fin.val) := by
        rcases hc23 with hcv | hcv <;> simp [hcv, projUnprimed]
      rwa [hc_unp] at hunp
    have hz'_lt : ∀ y ∈ z₁ ++ z₂, y.1 < 4 := fun y hy ↦ by
      rcases List.mem_append.mp hy with h1 | h2
      · exact hz y (hz_eq ▸ List.mem_append_left _ h1)
      · exact hz y (hz_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem c h2))
    have hq_lt : 3 + (2 * i.1 + 1) * B + j < 3 + 2 * P.length * B :=
      (pcp_state_bound i.2 (lt_trans hj_lt (lt_pcpStride_bottom i.2))).2
    let q : Fin M.raw.numStates := ⟨3 + (2 * i.1 + 1) * B + j, hq_lt⟩
    let qNext : Fin M.raw.numStates :=
      ⟨if j + 1 < d.bottom.length then 3 + (2 * i.1 + 1) * B + (j + 1) else 2, by
        split_ifs with hlt
        · exact (pcp_state_bound i.2 (lt_trans hlt (lt_pcpStride_bottom i.2))).2
        · rw [pcpToFinRDFAwtw_numStates]; omega⟩
    have hdec := (pcp_block_decode (i := i.1) (j := j) (pcpStride_pos P)
      (lt_trans hj_lt (lt_pcpStride_bottom i.2))).2
    have htau_ks : X ++ z₁ ∈ (A.tau q)∗ := by
      have htau_q : M.raw.tau.getD q.1 [] =
          [[0], [1]] ++ (List.range P.length).map fun r ↦ [4 + r] := by
        dsimp only [q]
        rw [pcpToFinRDFAwtw_tau_getD P hq_lt,
          pcpTauRow_bot P _ (by omega) (by omega) (by simpa only [B, hdec.1] using i.2)
            (by rw [hdec.2.1]; decide) (by simpa only [B, hdec.1, hdec.2.2] using hj_lt)]
      refine list_mem_kstar_of_singletons fun y hy ↦ ?_
      change [y.1] ∈ M.raw.tau.getD q.1 []
      rw [htau_q]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range]
      rcases List.mem_append.mp hy with h1 | h2
      · have hy4 := hX y h1
        have hylt : y.1 < P.length + 4 := y.2
        exact Or.inr ⟨y.1 - 4, by omega, by congr 1; omega⟩
      · have hy4 := hz y (hz_eq ▸ List.mem_append_left _ h2)
        have hyn2 : y.1 ≠ 2 := fun h ↦ hno y h2 (Or.inl h)
        have hyn3 : y.1 ≠ 3 := fun h ↦ hno y h2 (Or.inr h)
        have : y.1 = 0 ∨ y.1 = 1 := by omega
        rcases this with h | h
        · exact Or.inl (Or.inl (by simp [h]))
        · exact Or.inl (Or.inr (by simp [h]))
    have hqNext_mem : qNext ∈ A.delta q c := by
      have hc_lt : c.1 < P.length + 4 := c.2
      rw [M.toRNFAwtw_delta]
      have hcell : (M.raw.delta.getD q.1 []).getD c.1 none = some qNext.1 := by
        dsimp only [q, qNext]
        rw [pcpToFinRDFAwtw_delta_getD P hq_lt hc_lt]
        have hbot_cell := pcpDeltaCell_bot_some P (pcpStride P)
          (q := 3 + (2 * i.1 + 1) * pcpStride P + j) (c := c.1)
          (by omega) (by omega) (by simpa only [hdec.1] using i.2) (by rw [hdec.2.1]; decide)
          (by simpa only [hdec.1, hdec.2.2, d] using hj_lt)
          (by simpa only [hdec.1, hdec.2.2, d] using hbit)
        simpa only [hdec.1, hdec.2.2, B, d] using hbot_cell
      rw [hcell]; rfl
    have hstep : A.Step (.state q (X ++ z)) (.state qNext (X ++ (z₁ ++ z₂))) := by
      have hw : X ++ z = (X ++ z₁) ++ c :: z₂ := by rw [hz_eq, List.append_assoc]
      have hres : (X ++ z₁) ++ z₂ = X ++ (z₁ ++ z₂) := List.append_assoc X z₁ z₂
      rw [← hres]
      exact RNFAwtw.Step.read hw htau_ks hqNext_mem
    obtain ⟨z', hz', hunp'', hprm'', hrest⟩ := ih (j + 1) (by omega) X (z₁ ++ z₂) hX hz'_lt u v
      hunp' hprm'
    refine ⟨z', hz', hunp'', hprm'', ?_⟩
    simp only [hj_lt, ↓reduceIte]
    exact A.steps_head hstep hrest

/-- Complete run from `q₁` to `q₂ []` on `encodeSigma is ++ encodePsi2 (tops (is.map P.get))`
for any nonempty solution `is` of `P`. -/
theorem pcp_run_solution_to_q2 (P : List (Domino Bool))
    {is : List (Fin P.length)} (hne : is ≠ [])
    (hsol : tops (is.map P.get) = bottoms (is.map P.get)) :
    let M := pcpToFinRDFAwtw P
    let A := M.toRNFAwtw
    let w : List (Fin M.raw.numLetters) :=
      encodeSigma (by rw [pcpToFinRDFAwtw_numLetters]) is ++
      encodePsi2 (by rw [pcpToFinRDFAwtw_numLetters]; omega) (tops (is.map P.get))
    A.Steps (.state ⟨1, by rw [pcpToFinRDFAwtw_numStates]; omega⟩ w)
      (.state ⟨2, by rw [pcpToFinRDFAwtw_numStates]; omega⟩ []) := by
  intro M A w
  let B := pcpStride P
  have hdom : ∀ (qstart : Fin M.raw.numStates), (qstart.1 = 1 ∨ qstart.1 = 2) →
      ∀ (i : Fin P.length) (X z : List (Fin M.raw.numLetters)),
        (∀ c ∈ X, 4 ≤ c.1) → (∀ c ∈ z, c.1 < 4) →
        ∀ (u v : List Bool),
          projUnprimed (z.map Fin.val) = (P.get i).top ++ u →
          projPrimed (z.map Fin.val) = (P.get i).bottom ++ v →
          ∃ z', (∀ c ∈ z', c.1 < 4) ∧
            projUnprimed (z'.map Fin.val) = u ∧
            projPrimed (z'.map Fin.val) = v ∧
            A.Steps (.state qstart (⟨4 + i.1, by rw [pcpToFinRDFAwtw_numLetters]; omega⟩ ::
              (X ++ z)))
              (.state ⟨2, by rw [pcpToFinRDFAwtw_numStates]; omega⟩ (X ++ z')) := by
    intro qstart hqs i X z hX hz u v hunp hprm
    have hget : P.getD i.1 ⟨[], []⟩ = P.get i := by
      simp [List.getD_eq_getElem?_getD, i.2]
    let d := P.getD i.1 ⟨[], []⟩
    let qAfter : Fin M.raw.numStates := ⟨pcpAfterTop B i.1 d, pcpAfterTop_lt i.2⟩
    let qStart : Fin M.raw.numStates := ⟨pcpStartDom B i.1 d, pcpStartDom_lt i.2⟩
    have hstep0 : A.Step
        (.state qstart (⟨4 + i.1, by rw [pcpToFinRDFAwtw_numLetters]; omega⟩ :: (X ++ z)))
        (.state qStart (X ++ z)) := by
      have hmem : qStart ∈ A.delta qstart
          ⟨4 + i.1, by rw [pcpToFinRDFAwtw_numLetters]; omega⟩ := by
        have hqs_lt : qstart.1 < 3 + 2 * P.length * pcpStride P := qstart.2
        rw [M.toRNFAwtw_delta]
        have hcell : (M.raw.delta.getD qstart.1 []).getD (4 + i.1) none = some qStart.1 := by
          dsimp only [qStart]
          rw [pcpToFinRDFAwtw_delta_getD P hqs_lt (by omega),
            pcpDeltaCell_of_pos_lt_three_some P _ (by omega) (by omega) (by omega) (by omega)]
          simp only [Nat.add_sub_cancel_left, B, d]
        rw [hcell]; rfl
      exact RNFAwtw.Step.read (u := []) rfl (Language.nil_mem_kstar _) hmem
    obtain ⟨z₁, hz₁, hunp₁, hprm₁, hrun₁⟩ := pcp_run_pState P i d.top.length 0 (zero_add _) X z
      hX hz u ((P.get i).bottom ++ v) (by simpa [d, hget] using hunp) hprm
    obtain ⟨z₂, hz₂, hunp₂, hprm₂, hrun₂⟩ := pcp_run_qState P i d.bottom.length 0 (zero_add _) X z₁
      hX hz₁ u v hunp₁ (by simpa [d, hget] using hprm₁)
    refine ⟨z₂, hz₂, hunp₂, hprm₂, ?_⟩
    have hrun₁' : A.Steps (.state qStart (X ++ z)) (.state qAfter (X ++ z₁)) := by
      have hstart_eq : qStart =
          ⟨if 0 < d.top.length then 3 + (2 * i.1) * B + 0 else pcpAfterTop B i.1 d, by
            split_ifs with hlt
            · exact (pcp_state_bound i.2 (lt_trans hlt (lt_pcpStride_top i.2))).1
            · exact pcpAfterTop_lt i.2⟩ :=
        Fin.ext (pcpStartDom_eq_ite_pos B i.1 d)
      exact Eq.ndrec (motive := fun q ↦ A.Steps (.state q (X ++ z)) (.state qAfter (X ++ z₁)))
        hrun₁ hstart_eq.symm
    have hrun₂' : A.Steps (.state qAfter (X ++ z₁))
        (.state ⟨2, by rw [pcpToFinRDFAwtw_numStates]; omega⟩ (X ++ z₂)) := by
      have hafter_eq : qAfter =
          ⟨if 0 < d.bottom.length then 3 + (2 * i.1 + 1) * B + 0 else 2, by
            split_ifs with hlt
            · exact (pcp_state_bound i.2 (lt_trans hlt (lt_pcpStride_bottom i.2))).2
            · rw [pcpToFinRDFAwtw_numStates]; omega⟩ :=
        Fin.ext (pcpAfterTop_eq_ite_pos B i.1 d)
      exact Eq.ndrec (motive := fun q ↦ A.Steps (.state q (X ++ z₁))
          (.state ⟨2, by rw [pcpToFinRDFAwtw_numStates]; omega⟩ (X ++ z₂)))
        hrun₂ hafter_eq.symm
    exact A.steps_head hstep0 (A.steps_trans hrun₁' hrun₂')
  have hchain : ∀ (js : List (Fin P.length)) (z : List (Fin M.raw.numLetters)),
      (∀ c ∈ z, c.1 < 4) →
      projUnprimed (z.map Fin.val) = tops (js.map P.get) →
      projPrimed (z.map Fin.val) = bottoms (js.map P.get) →
      A.Steps (.state ⟨2, by rw [pcpToFinRDFAwtw_numStates]; omega⟩
        (encodeSigma (by rw [pcpToFinRDFAwtw_numLetters]) js ++ z))
        (.state ⟨2, by rw [pcpToFinRDFAwtw_numStates]; omega⟩ []) := by
    intro js
    induction js with
    | nil =>
      intro z hz hunp hprm
      have hz0 : z = [] := by
        cases z with
        | nil => rfl
        | cons c t =>
          have hc := hz c List.mem_cons_self
          match hcv : c.1 with
          | 0 | 1 => simp [hcv, projUnprimed] at hunp
          | 2 | 3 => simp [hcv, projPrimed] at hprm
          | _ + 4 => omega
      subst hz0
      exact A.steps_refl _
    | cons i js' ih =>
      intro z hz hunp hprm
      have hX : ∀ c ∈ encodeSigma (n := M.raw.numLetters)
          (by rw [pcpToFinRDFAwtw_numLetters]) js', 4 ≤ c.1 :=
        encodeSigma_mem_ge_four _ js'
      obtain ⟨z', hz', hunp', hprm', hst⟩ :=
        hdom ⟨2, by rw [pcpToFinRDFAwtw_numStates]; omega⟩
          (Or.inr rfl) i (encodeSigma (by rw [pcpToFinRDFAwtw_numLetters]) js') z hX hz
          (tops (js'.map P.get)) (bottoms (js'.map P.get))
          (by simpa [tops_cons] using hunp) (by simpa [bottoms_cons] using hprm)
      exact A.steps_trans hst (ih z' hz' hunp' hprm')
  cases is with
  | nil => exact absurd rfl hne
  | cons i₀ is' =>
    have hX : ∀ c ∈ encodeSigma (n := M.raw.numLetters)
        (by rw [pcpToFinRDFAwtw_numLetters]) is', 4 ≤ c.1 :=
      encodeSigma_mem_ge_four _ is'
    let z0 := encodePsi2 (n := M.raw.numLetters) (by rw [pcpToFinRDFAwtw_numLetters]; omega)
      (tops ((i₀ :: is').map P.get))
    have hz0 : ∀ c ∈ z0, c.1 < 4 := encodePsi2_lt_four _ _
    have hunp0 : projUnprimed (z0.map Fin.val) = (P.get i₀).top ++ tops (is'.map P.get) := by
      rw [projUnprimed_encodePsi2]; simp [tops_cons]
    have hprm0 : projPrimed (z0.map Fin.val) = (P.get i₀).bottom ++ bottoms (is'.map P.get) := by
      rw [projPrimed_encodePsi2, hsol]; simp [bottoms_cons]
    obtain ⟨z₁, hz₁, hunp₁, hprm₁, hst₁⟩ :=
      hdom ⟨1, by rw [pcpToFinRDFAwtw_numStates]; omega⟩
        (Or.inl rfl) i₀ (encodeSigma (by rw [pcpToFinRDFAwtw_numLetters]) is') z0 hX hz0
        (tops (is'.map P.get)) (bottoms (is'.map P.get)) hunp0 hprm0
    exact A.steps_trans hst₁ (hchain is' z₁ hz₁ hunp₁ hprm₁)

/-- Every nonempty PCP solution `is` yields the accepted word
`encodeSigma is ++ encodePsi2 (tops (is.map P.get)) ∈ L(A_P)`. -/
theorem pcp_solution_word_mem (P : List (Domino Bool))
    {is : List (Fin P.length)} (hne : is ≠ [])
    (hsol : tops (is.map P.get) = bottoms (is.map P.get)) :
    encodeSigma (n := (pcpToFinRDFAwtw P).raw.numLetters)
      (by rw [pcpToFinRDFAwtw_numLetters]) is ++
    encodePsi2 (n := (pcpToFinRDFAwtw P).raw.numLetters)
      (by rw [pcpToFinRDFAwtw_numLetters]; omega) (tops (is.map P.get)) ∈
      (pcpToFinRDFAwtw P).language := by
  let M := pcpToFinRDFAwtw P
  let A := M.toRNFAwtw
  let w : List (Fin M.raw.numLetters) :=
    encodeSigma (by rw [pcpToFinRDFAwtw_numLetters]) is ++
    encodePsi2 (by rw [pcpToFinRDFAwtw_numLetters]; omega) (tops (is.map P.get))
  rw [FinRDFAwtw.mem_language_iff, RNFAwtw.mem_language_iff]
  refine ⟨⟨0, M.valid.1⟩, rfl, ?_⟩
  have htau0 : M.raw.tau.getD 0 [] =
      [[0, 2], [1, 3]] ++ (List.range P.length).map fun r ↦ [4 + r] := by
    rw [pcpToFinRDFAwtw_tau_getD P (by omega), pcpTauRow_zero]
  have hw_ks : w ∈ (A.tau ⟨0, M.valid.1⟩)∗ := by
    have hsig : ∀ js : List (Fin P.length),
        encodeSigma (n := M.raw.numLetters) (by rw [pcpToFinRDFAwtw_numLetters]) js ∈
          (A.tau ⟨0, M.valid.1⟩)∗ := by
      intro js
      induction js with
      | nil => exact Language.nil_mem_kstar _
      | cons i t ih =>
        have hi_mem : [⟨4 + i.1, by rw [pcpToFinRDFAwtw_numLetters]; omega⟩] ∈
            A.tau ⟨0, M.valid.1⟩ := by
          change [4 + i.1] ∈ M.raw.tau.getD 0 []
          rw [htau0]
          simp only [List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨i.1, i.2, rfl⟩
        exact append_mem_kstar (mem_kstar_of_mem hi_mem) ih
    have hpsi : ∀ bs : List Bool, encodePsi2 (n := M.raw.numLetters)
        (by rw [pcpToFinRDFAwtw_numLetters]; omega) bs ∈ (A.tau ⟨0, M.valid.1⟩)∗ := by
      intro bs
      induction bs with
      | nil => exact Language.nil_mem_kstar _
      | cons b t ih =>
        cases b
        · have h02 : [⟨0, by rw [pcpToFinRDFAwtw_numLetters]; omega⟩,
              ⟨2, by rw [pcpToFinRDFAwtw_numLetters]; omega⟩] ∈ A.tau ⟨0, M.valid.1⟩ := by
            change [0, 2] ∈ M.raw.tau.getD 0 []
            rw [htau0]; simp
          exact append_mem_kstar (mem_kstar_of_mem h02) ih
        · have h13 : [⟨1, by rw [pcpToFinRDFAwtw_numLetters]; omega⟩,
              ⟨3, by rw [pcpToFinRDFAwtw_numLetters]; omega⟩] ∈ A.tau ⟨0, M.valid.1⟩ := by
            change [1, 3] ∈ M.raw.tau.getD 0 []
            rw [htau0]; simp
          exact append_mem_kstar (mem_kstar_of_mem h13) ih
    exact append_mem_kstar (hsig is) (hpsi _)
  have hgoto0 : A.Step (.state ⟨0, M.valid.1⟩ w)
      (.state ⟨1, by rw [pcpToFinRDFAwtw_numStates]; omega⟩ w) := by
    refine RNFAwtw.Step.gotoSentinel (S := { q₂ | q₂.1 = 1 }) hw_ks ?_ rfl
    rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtw_sentinel_getD P (by dsimp only; omega),
      pcpSentinelCell_zero]
  have hacc2 : A.Step (.state ⟨2, by rw [pcpToFinRDFAwtw_numStates]; omega⟩ []) .accept := by
    refine RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) ?_
    rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtw_sentinel_getD P (by dsimp only; omega),
      pcpSentinelCell_two]
  exact A.steps_head hgoto0
    (A.steps_trans (pcp_run_solution_to_q2 P hne hsol) (A.steps_single hacc2))

/-- Repeating any nonempty PCP solution `k + 1` times yields another nonempty PCP solution. -/
theorem pcp_repeat_solution {P : List (Domino Bool)} {is : List (Fin P.length)}
    (hne : is ≠ []) (hsol : tops (is.map P.get) = bottoms (is.map P.get)) (k : ℕ) :
    let js := (List.replicate (k + 1) is).flatten
    js ≠ [] ∧
    tops (js.map P.get) = bottoms (js.map P.get) ∧
    (k + 1) * is.length = js.length := by
  induction k with
  | zero =>
    simp [hne, hsol]
  | succ k ih =>
    rcases ih with ⟨ih_ne, ih_sol, ih_len⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.replicate_succ, List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro h; exact absurd h hne
    · rw [List.replicate_succ (n := k + 1), List.flatten_cons, List.map_append, tops_append,
        bottoms_append, hsol, ih_sol]
    · rw [List.replicate_succ (n := k + 1), List.flatten_cons, List.length_append, ← ih_len,
        Nat.succ_mul, Nat.add_comm]

end Papers.arxiv_2507_15315
