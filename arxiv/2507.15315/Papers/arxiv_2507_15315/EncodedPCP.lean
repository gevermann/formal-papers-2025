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
public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Mathlib.Computability.Primrec.List

import Mathlib.Tactic.Linarith

/-!
# Primitive Recursive PCP-to-`RDFAwtw` Encodings

Constructs the finite `RDFAwtw`s `A_{(f,g)}` (`pcpToFinRDFAwtw`), its regularity-reduction wrapper
(`pcpToFinRDFAwtwReg`), and `A'_{(f,g)}` (`pcpToFinRDFAwtwBounded`) from binary PCP instances
`P : List (Cslib.PostCorrespondence.Domino Bool)` (`main.tex:845-882, 910-934, 950-981`), proves
validity and primitive recursiveness, and exposes semantic projection lemmas for downstream proofs.
-/

public section

namespace Papers.arxiv_2507_15315

open Cslib.PostCorrespondence
open scoped Computability

/-! ### PCP-to-`RDFAwtw` construction (`main.tex:845-882` and `950-981`) -/

/-- Stride `B` exceeding the length of every top and bottom word in `P`. -/
def pcpStride (P : List (Domino Bool)) : ℕ :=
  1 + (P.map fun d ↦ d.top.length + d.bottom.length).sum

theorem pcpStride_pos (P : List (Domino Bool)) : 0 < pcpStride P := by
  rw [pcpStride]; omega

theorem lt_pcpStride_top {P : List (Domino Bool)} {i : ℕ} (hi : i < P.length) :
    (P.getD i ⟨[], []⟩).top.length < pcpStride P := by
  rw [pcpStride]
  have hmem : (P.getD i ⟨[], []⟩).top.length + (P.getD i ⟨[], []⟩).bottom.length ∈
      P.map fun d ↦ d.top.length + d.bottom.length := by
    refine List.mem_map.mpr ⟨P[i], List.getElem_mem hi, ?_⟩
    simp [List.getD_eq_getElem?_getD, hi]
  have hle := List.le_sum_of_mem hmem
  omega

theorem lt_pcpStride_bottom {P : List (Domino Bool)} {i : ℕ} (hi : i < P.length) :
    (P.getD i ⟨[], []⟩).bottom.length < pcpStride P := by
  rw [pcpStride]
  have hmem : (P.getD i ⟨[], []⟩).top.length + (P.getD i ⟨[], []⟩).bottom.length ∈
      P.map fun d ↦ d.top.length + d.bottom.length := by
    refine List.mem_map.mpr ⟨P[i], List.getElem_mem hi, ?_⟩
    simp [List.getD_eq_getElem?_getD, hi]
  have hle := List.le_sum_of_mem hmem
  omega

/-- State entered after finishing the top word of domino `i`. -/
@[expose] def pcpAfterTop (B i : ℕ) (d : Domino Bool) : ℕ :=
  if d.bottom.length = 0 then 2 else 3 + (2 * i + 1) * B

/-- State entered upon reading domino-index letter `x_i = 4 + i`. -/
@[expose] def pcpStartDom (B i : ℕ) (d : Domino Bool) : ℕ :=
  if d.top.length = 0 then pcpAfterTop B i d else 3 + (2 * i) * B

/-- Translucent word list `τ(q)` for state `q` of `A_P` (`main.tex:852-856`). -/
@[expose] def pcpTauRow (P : List (Domino Bool)) (B q : ℕ) : List (List ℕ) :=
  if q = 0 then
    [[0, 2], [1, 3]] ++ (List.range P.length).map fun r ↦ [4 + r]
  else if q < 3 then
    []
  else
    let k := q - 3
    let block := k / B
    let j := k % B
    let i := block / 2
    let isBot := block % 2
    let d := P.getD i ⟨[], []⟩
    if i < P.length then
      if isBot = 0 then
        if j < d.top.length then
          [[2], [3]] ++ (List.range P.length).map fun r ↦ [4 + r]
        else []
      else
        if j < d.bottom.length then
          [[0], [1]] ++ (List.range P.length).map fun r ↦ [4 + r]
        else []
    else []

/-- Transition cell `δ(q, c)` for `A_P` (`main.tex:857-882`). -/
@[expose] def pcpDeltaCell (P : List (Domino Bool)) (B q c : ℕ) : Option ℕ :=
  if q = 0 then
    none
  else if q < 3 then
    if 4 ≤ c then
      let i := c - 4
      if i < P.length then some (pcpStartDom B i (P.getD i ⟨[], []⟩)) else none
    else none
  else
    let k := q - 3
    let block := k / B
    let j := k % B
    let i := block / 2
    let isBot := block % 2
    let d := P.getD i ⟨[], []⟩
    if i < P.length then
      if isBot = 0 then
        if j < d.top.length then
          if c = (if d.top.getD j false then 1 else 0) then
            some (if j + 1 < d.top.length then 3 + (2 * i) * B + (j + 1) else pcpAfterTop B i d)
          else none
        else none
      else
        if j < d.bottom.length then
          if c = (if d.bottom.getD j false then 3 else 2) then
            some (if j + 1 < d.bottom.length then 3 + (2 * i + 1) * B + (j + 1) else 2)
          else none
        else none
    else none

/-- Sentinel cell `δ(q, ◁)` for `A_P` (`main.tex:857, 880`). -/
@[expose] def pcpSentinelCell (q : ℕ) : DetSentinel ℕ :=
  if q = 0 then .goto 1 else if q = 2 then .accept else .reject

/-- Raw `RDFAwtw` constructed from a binary PCP instance `P` (`main.tex:845-882`). -/
@[expose] def pcpToRaw (P : List (Domino Bool)) : RawRDFAwtw :=
  let B := pcpStride P
  let numStates := 3 + 2 * P.length * B
  let numLetters := P.length + 4
  { numStates := numStates
    numLetters := numLetters
    tau := (List.range numStates).map (pcpTauRow P B)
    delta := (List.range numStates).map fun q ↦ (List.range numLetters).map (pcpDeltaCell P B q)
    sentinel := (List.range numStates).map pcpSentinelCell }

theorem pcp_state_bound {P : List (Domino Bool)} {i j : ℕ}
    (hi : i < P.length) (hj : j < pcpStride P) :
    3 + (2 * i) * pcpStride P + j < 3 + 2 * P.length * pcpStride P ∧
    3 + (2 * i + 1) * pcpStride P + j < 3 + 2 * P.length * pcpStride P := by
  have h1 : (2 * i + 1 + 1) * pcpStride P ≤ 2 * P.length * pcpStride P :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (2 * i + 1) * pcpStride P + j < (2 * i + 1 + 1) * pcpStride P := by
    conv_rhs => rw [Nat.add_mul, one_mul]
    omega
  have h3 : (2 * i) * pcpStride P ≤ (2 * i + 1) * pcpStride P :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem pcpAfterTop_lt {P : List (Domino Bool)} {i : ℕ} (hi : i < P.length) :
    pcpAfterTop (pcpStride P) i (P.getD i ⟨[], []⟩) < 3 + 2 * P.length * pcpStride P := by
  unfold pcpAfterTop
  split_ifs
  · omega
  · have := (pcp_state_bound hi (pcpStride_pos P)).2
    omega

theorem pcpStartDom_lt {P : List (Domino Bool)} {i : ℕ} (hi : i < P.length) :
    pcpStartDom (pcpStride P) i (P.getD i ⟨[], []⟩) < 3 + 2 * P.length * pcpStride P := by
  unfold pcpStartDom
  split_ifs
  · exact pcpAfterTop_lt hi
  · have := (pcp_state_bound hi (pcpStride_pos P)).1
    omega

private theorem pcpTauList_prefixFree {m : ℕ} {a b : List ℕ}
    (ha : a ≠ []) (hb : b ≠ [])
    (ha_head : ∀ c r, a = c :: r → c < 4)
    (hb_head : ∀ c r, b = c :: r → c < 4)
    (hab : a.head? ≠ b.head?) :
    let L := [a, b] ++ (List.range m).map fun r ↦ [4 + r]
    ∀ w ∈ L, w ≠ [] ∧ (∀ w' ∈ L, w <+: w' → w = w') := by
  intro L w hw
  have hhead : ∀ x ∈ L, ∀ y ∈ L, x.head? = y.head? → x = y := by
    intro x hx y hy hEq
    simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hx hy
    rcases hx with (hxa | hxb) | ⟨r₁, _, rfl⟩
    · rw [hxa] at hEq ⊢
      rcases hy with (hya | hyb) | ⟨r₂, _, rfl⟩
      · rw [hya]
      · rw [hyb] at hEq; exact absurd hEq hab
      · cases a with
        | nil => exact absurd rfl ha
        | cons c t =>
          have hc := ha_head c t rfl
          simp only [List.head?_cons, Option.some.injEq] at hEq; omega
    · rw [hxb] at hEq ⊢
      rcases hy with (hya | hyb) | ⟨r₂, _, rfl⟩
      · rw [hya] at hEq; exact absurd hEq.symm hab
      · rw [hyb]
      · cases b with
        | nil => exact absurd rfl hb
        | cons c t =>
          have hc := hb_head c t rfl
          simp only [List.head?_cons, Option.some.injEq] at hEq; omega
    · rcases hy with (hya | hyb) | ⟨r₂, _, rfl⟩
      · rw [hya] at hEq
        cases a with
        | nil => exact absurd rfl ha
        | cons c t =>
          have hc := ha_head c t rfl
          simp only [List.head?_cons, Option.some.injEq] at hEq; omega
      · rw [hyb] at hEq
        cases b with
        | nil => exact absurd rfl hb
        | cons c t =>
          have hc := hb_head c t rfl
          simp only [List.head?_cons, Option.some.injEq] at hEq; omega
      · simp only [List.head?_cons, Option.some.injEq] at hEq
        congr 1
  have hne : w ≠ [] := by
    simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hw
    rcases hw with (rfl | rfl) | ⟨_, _, rfl⟩
    · exact ha
    · exact hb
    · exact List.cons_ne_nil _ _
  refine ⟨hne, fun w' hw' hp ↦ ?_⟩
  cases w with
  | nil => exact absurd rfl hne
  | cons c t =>
    rcases hp with ⟨s, rfl⟩
    exact hhead (c :: t) hw ((c :: t) ++ s) hw' rfl

theorem pcpToRaw_valid (P : List (Domino Bool)) : (pcpToRaw P).Valid := by
  let B := pcpStride P
  refine ⟨by simp [pcpToRaw], by simp [pcpToRaw], by simp [pcpToRaw], by simp [pcpToRaw],
    ?_, ?_, ?_⟩
  · intro row hrow
    simp only [pcpToRaw, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨q, hq, rfl⟩
    refine ⟨by simp [pcpToRaw], fun o ho q' hq' ↦ ?_⟩
    simp only [pcpToRaw]
    simp only [List.mem_map, List.mem_range] at ho
    rcases ho with ⟨c, hc, hcell⟩
    rw [hq'] at hcell
    unfold pcpDeltaCell at hcell
    by_cases h0 : q = 0
    · simp only [h0, ↓reduceIte] at hcell; cases hcell
    · simp only [h0, ↓reduceIte] at hcell
      by_cases h3 : q < 3
      · simp only [h3, ↓reduceIte] at hcell
        by_cases h4 : 4 ≤ c
        · simp only [h4, ↓reduceIte] at hcell
          by_cases hi : c - 4 < P.length
          · simp only [hi, ↓reduceIte, Option.some.injEq] at hcell
            subst hcell
            exact pcpStartDom_lt hi
          · simp only [hi, ↓reduceIte] at hcell; cases hcell
        · simp only [h4, ↓reduceIte] at hcell; cases hcell
      · simp only [h3, ↓reduceIte] at hcell
        by_cases hi : (q - 3) / pcpStride P / 2 < P.length
        · simp only [hi, ↓reduceIte] at hcell
          by_cases hbot : (q - 3) / pcpStride P % 2 = 0
          · simp only [hbot, ↓reduceIte] at hcell
            by_cases htop : (q - 3) % pcpStride P <
                (P.getD ((q - 3) / pcpStride P / 2) ⟨[], []⟩).top.length
            · simp only [htop, ↓reduceIte] at hcell
              by_cases hc1 : c = if (P.getD ((q - 3) / pcpStride P / 2) ⟨[], []⟩).top.getD
                  ((q - 3) % pcpStride P) false then 1 else 0
              · simp only [hc1, ↓reduceIte, Option.some.injEq] at hcell
                subst hcell
                split_ifs with htop1
                · exact (pcp_state_bound hi (lt_trans htop1 (lt_pcpStride_top hi))).1
                · exact pcpAfterTop_lt hi
              · simp only [hc1, ↓reduceIte] at hcell; cases hcell
            · simp only [htop, ↓reduceIte] at hcell; cases hcell
          · simp only [hbot, ↓reduceIte] at hcell
            by_cases hbotlen : (q - 3) % pcpStride P <
                (P.getD ((q - 3) / pcpStride P / 2) ⟨[], []⟩).bottom.length
            · simp only [hbotlen, ↓reduceIte] at hcell
              by_cases hc2 : c = if (P.getD ((q - 3) / pcpStride P / 2) ⟨[], []⟩).bottom.getD
                  ((q - 3) % pcpStride P) false then 3 else 2
              · simp only [hc2, ↓reduceIte, Option.some.injEq] at hcell
                subst hcell
                split_ifs with hbot1
                · exact (pcp_state_bound hi (lt_trans hbot1 (lt_pcpStride_bottom hi))).2
                · omega
              · simp only [hc2, ↓reduceIte] at hcell; cases hcell
            · simp only [hbotlen, ↓reduceIte] at hcell; cases hcell
        · simp only [hi, ↓reduceIte] at hcell; cases hcell
  · intro s hs q' hq'
    simp only [pcpToRaw, List.mem_map, List.mem_range] at hs
    rcases hs with ⟨q, _, hcell⟩
    rw [hq'] at hcell
    simp only [pcpToRaw]
    unfold pcpSentinelCell at hcell
    split_ifs at hcell
    · cases hcell; omega
  · intro q hq w hw
    have hq' : q < 3 + 2 * P.length * pcpStride P := by simpa [pcpToRaw] using hq
    have htau_eq : (pcpToRaw P).tau.getD q [] = pcpTauRow P (pcpStride P) q := by
      simp [pcpToRaw, List.getD_eq_getElem?_getD, hq']
    have hdelta_eq : ∀ c < P.length + 4,
        ((pcpToRaw P).delta.getD q []).getD c none = pcpDeltaCell P (pcpStride P) q c := by
      intro c hc
      simp [pcpToRaw, List.getD_eq_getElem?_getD, hq', hc]
    rw [htau_eq] at hw ⊢
    unfold pcpTauRow at hw ⊢
    by_cases hq0 : q = 0
    · simp only [hq0, ↓reduceIte] at hw ⊢
      have hpf := pcpTauList_prefixFree (m := P.length) (a := [0, 2]) (b := [1, 3])
        (by decide) (by decide) (fun c r h ↦ by cases h; omega)
        (fun c r h ↦ by cases h; omega) (by decide) w hw
      refine ⟨hpf.1, ?_, hpf.2, ?_⟩
      · intro c hc
        simp only [pcpToRaw]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          List.mem_range] at hw
        rcases hw with (rfl | rfl) | ⟨r, hr, rfl⟩ <;> simp at hc <;> omega
      · intro c r hw_eq
        have hc : c < P.length + 4 := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
            List.mem_range] at hw
          rcases hw with (rfl | rfl) | ⟨r', hr', rfl⟩ <;> cases hw_eq <;> omega
        rw [← hq0, hdelta_eq c hc]
        simp only [pcpDeltaCell, hq0, ↓reduceIte]
    · simp only [hq0, ↓reduceIte] at hw ⊢
      by_cases hq3 : q < 3
      · simp only [hq3, ↓reduceIte] at hw; cases hw
      · simp only [hq3, ↓reduceIte] at hw ⊢
        by_cases hi : (q - 3) / pcpStride P / 2 < P.length
        · simp only [hi, ↓reduceIte] at hw ⊢
          by_cases hbot : (q - 3) / pcpStride P % 2 = 0
          · simp only [hbot, ↓reduceIte] at hw ⊢
            by_cases htop : (q - 3) % pcpStride P <
                (P.getD ((q - 3) / pcpStride P / 2) ⟨[], []⟩).top.length
            · simp only [htop, ↓reduceIte] at hw ⊢
              have hpf := pcpTauList_prefixFree (m := P.length) (a := [2]) (b := [3])
                (by decide) (by decide) (fun c r h ↦ by cases h; omega)
                (fun c r h ↦ by cases h; omega) (by decide) w hw
              refine ⟨hpf.1, ?_, hpf.2, ?_⟩
              · intro c hc
                simp only [pcpToRaw]
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
                  List.mem_range] at hw
                rcases hw with (rfl | rfl) | ⟨r, hr, rfl⟩ <;> simp at hc <;> omega
              · intro c r hw_eq
                have hc_ge : 2 ≤ c ∧ c < P.length + 4 := by
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                    List.mem_map, List.mem_range] at hw
                  rcases hw with (rfl | rfl) | ⟨r', hr', rfl⟩ <;> cases hw_eq <;> omega
                rw [hdelta_eq c hc_ge.2]
                unfold pcpDeltaCell
                simp only [hq0, hq3, ↓reduceIte, hi, hbot, htop]
                split_ifs <;> first | omega | rfl
            · simp only [htop, ↓reduceIte] at hw; cases hw
          · simp only [hbot, ↓reduceIte] at hw ⊢
            by_cases hbotlen : (q - 3) % pcpStride P <
                (P.getD ((q - 3) / pcpStride P / 2) ⟨[], []⟩).bottom.length
            · simp only [hbotlen, ↓reduceIte] at hw ⊢
              have hpf := pcpTauList_prefixFree (m := P.length) (a := [0]) (b := [1])
                (by decide) (by decide) (fun c r h ↦ by cases h; omega)
                (fun c r h ↦ by cases h; omega) (by decide) w hw
              refine ⟨hpf.1, ?_, hpf.2, ?_⟩
              · intro c hc
                simp only [pcpToRaw]
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
                  List.mem_range] at hw
                rcases hw with (rfl | rfl) | ⟨r, hr, rfl⟩ <;> simp at hc <;> omega
              · intro c r hw_eq
                have hc_ne : (c ≠ 2 ∧ c ≠ 3) ∧ c < P.length + 4 := by
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                    List.mem_map, List.mem_range] at hw
                  rcases hw with (rfl | rfl) | ⟨r', hr', rfl⟩ <;> cases hw_eq <;> omega
                rw [hdelta_eq c hc_ne.2]
                unfold pcpDeltaCell
                simp only [hq0, hq3, ↓reduceIte, hi, hbot, hbotlen]
                split_ifs <;> first | omega | rfl
            · simp only [hbotlen, ↓reduceIte] at hw; cases hw
        · simp only [hi, ↓reduceIte] at hw; cases hw

/-- Valid `FinRDFAwtw` constructed from a binary PCP instance `P` (`main.tex:845-882`). -/
@[expose] def pcpToFinRDFAwtw (P : List (Domino Bool)) : FinRDFAwtw :=
  ⟨pcpToRaw P, pcpToRaw_valid P⟩

/-! ### Primitive recursiveness of `pcpToFinRDFAwtw` -/

private theorem primrec_pcpStride : Primrec pcpStride := by
  unfold pcpStride
  refine Primrec.nat_add.comp (Primrec.const 1) ?_
  refine Primrec.list_sum ?_
  refine Primrec.list_map Primrec.id ?_
  exact Primrec.nat_add.comp
    (Primrec.list_length.comp (Domino.primrec_top.comp Primrec.snd))
    (Primrec.list_length.comp (Domino.primrec_bottom.comp Primrec.snd))

private theorem primrec_pcpAfterTop :
    Primrec fun p : (ℕ × ℕ) × Domino Bool ↦ pcpAfterTop p.1.1 p.1.2 p.2 := by
  unfold pcpAfterTop
  refine Primrec.ite
    (Primrec.eq.comp (Primrec.list_length.comp (Domino.primrec_bottom.comp Primrec.snd))
      (Primrec.const 0))
    (Primrec.const 2) ?_
  exact Primrec.nat_add.comp (Primrec.const 3)
    (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst))
        (Primrec.const 1))
      (Primrec.fst.comp Primrec.fst))

private theorem primrec_pcpStartDom :
    Primrec fun p : (ℕ × ℕ) × Domino Bool ↦ pcpStartDom p.1.1 p.1.2 p.2 := by
  unfold pcpStartDom
  refine Primrec.ite
    (Primrec.eq.comp (Primrec.list_length.comp (Domino.primrec_top.comp Primrec.snd))
      (Primrec.const 0))
    primrec_pcpAfterTop ?_
  exact Primrec.nat_add.comp (Primrec.const 3)
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.fst))

private theorem primrec_sigmaTau :
    Primrec fun P : List (Domino Bool) ↦ (List.range P.length).map fun r ↦ [4 + r] :=
  Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
    (Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.const 4) Primrec.snd)
      (Primrec.const []))

private theorem primrec_pcpTauRow :
    Primrec₂ fun (P : List (Domino Bool)) (q : ℕ) ↦ pcpTauRow P (pcpStride P) q := by
  let hP : Primrec fun p : List (Domino Bool) × ℕ ↦ p.1 := Primrec.fst
  let hq : Primrec fun p : List (Domino Bool) × ℕ ↦ p.2 := Primrec.snd
  let hB : Primrec fun p : List (Domino Bool) × ℕ ↦ pcpStride p.1 := primrec_pcpStride.comp hP
  let hk : Primrec fun p : List (Domino Bool) × ℕ ↦ p.2 - 3 :=
    Primrec.nat_sub.comp hq (Primrec.const 3)
  let hblk : Primrec fun p : List (Domino Bool) × ℕ ↦ (p.2 - 3) / pcpStride p.1 :=
    Primrec.nat_div.comp hk hB
  let hj : Primrec fun p : List (Domino Bool) × ℕ ↦ (p.2 - 3) % pcpStride p.1 :=
    Primrec.nat_mod.comp hk hB
  let hi : Primrec fun p : List (Domino Bool) × ℕ ↦ (p.2 - 3) / pcpStride p.1 / 2 :=
    Primrec.nat_div.comp hblk (Primrec.const 2)
  let hisBot : Primrec fun p : List (Domino Bool) × ℕ ↦ (p.2 - 3) / pcpStride p.1 % 2 :=
    Primrec.nat_mod.comp hblk (Primrec.const 2)
  let hd : Primrec fun p : List (Domino Bool) × ℕ ↦
      p.1.getD ((p.2 - 3) / pcpStride p.1 / 2) ⟨[], []⟩ :=
    (Primrec.list_getD ⟨[], []⟩).comp hP hi
  let hsig : Primrec fun p : List (Domino Bool) × ℕ ↦
      (List.range p.1.length).map fun r ↦ [4 + r] := primrec_sigmaTau.comp hP
  unfold pcpTauRow
  refine Primrec.ite (Primrec.eq.comp hq (Primrec.const 0))
    (Primrec.list_append.comp (Primrec.const [[0, 2], [1, 3]]) hsig) ?_
  refine Primrec.ite (Primrec.nat_lt.comp hq (Primrec.const 3)) (Primrec.const []) ?_
  refine Primrec.ite (Primrec.nat_lt.comp hi (Primrec.list_length.comp hP)) ?_ (Primrec.const [])
  refine Primrec.ite (Primrec.eq.comp hisBot (Primrec.const 0)) ?_ ?_
  · exact Primrec.ite
      (Primrec.nat_lt.comp hj (Primrec.list_length.comp (Domino.primrec_top.comp hd)))
      (Primrec.list_append.comp (Primrec.const [[2], [3]]) hsig) (Primrec.const [])
  · exact Primrec.ite
      (Primrec.nat_lt.comp hj (Primrec.list_length.comp (Domino.primrec_bottom.comp hd)))
      (Primrec.list_append.comp (Primrec.const [[0], [1]]) hsig) (Primrec.const [])

private theorem primrec_pcpDeltaCell :
    Primrec₂ fun (p : List (Domino Bool) × ℕ) (c : ℕ) ↦
      pcpDeltaCell p.1 (pcpStride p.1) p.2 c := by
  let hP : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  let hq : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  let hc : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ x.2 := Primrec.snd
  let hB : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ pcpStride x.1.1 :=
    primrec_pcpStride.comp hP
  let hk : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ x.1.2 - 3 :=
    Primrec.nat_sub.comp hq (Primrec.const 3)
  let hblk : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ (x.1.2 - 3) / pcpStride x.1.1 :=
    Primrec.nat_div.comp hk hB
  let hj : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ (x.1.2 - 3) % pcpStride x.1.1 :=
    Primrec.nat_mod.comp hk hB
  let hi : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ (x.1.2 - 3) / pcpStride x.1.1 / 2 :=
    Primrec.nat_div.comp hblk (Primrec.const 2)
  let hisBot : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ (x.1.2 - 3) / pcpStride x.1.1 % 2 :=
    Primrec.nat_mod.comp hblk (Primrec.const 2)
  let hd : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦
      x.1.1.getD ((x.1.2 - 3) / pcpStride x.1.1 / 2) ⟨[], []⟩ :=
    (Primrec.list_getD ⟨[], []⟩).comp hP hi
  unfold pcpDeltaCell
  refine Primrec.ite (Primrec.eq.comp hq (Primrec.const 0)) (Primrec.const none) ?_
  refine Primrec.ite (Primrec.nat_lt.comp hq (Primrec.const 3)) ?_ ?_
  · let hi4 : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ x.2 - 4 :=
      Primrec.nat_sub.comp hc (Primrec.const 4)
    refine Primrec.ite (Primrec.nat_le.comp (Primrec.const 4) hc) ?_ (Primrec.const none)
    refine Primrec.ite (Primrec.nat_lt.comp hi4 (Primrec.list_length.comp hP)) ?_
      (Primrec.const none)
    exact Primrec.option_some.comp
      (primrec_pcpStartDom.comp
        (Primrec.pair (Primrec.pair hB hi4) ((Primrec.list_getD ⟨[], []⟩).comp hP hi4)))
  · refine Primrec.ite (Primrec.nat_lt.comp hi (Primrec.list_length.comp hP)) ?_
      (Primrec.const none)
    refine Primrec.ite (Primrec.eq.comp hisBot (Primrec.const 0)) ?_ ?_
    · refine Primrec.ite
        (Primrec.nat_lt.comp hj (Primrec.list_length.comp (Domino.primrec_top.comp hd))) ?_
        (Primrec.const none)
      have hbit : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦
          if (x.1.1.getD ((x.1.2 - 3) / pcpStride x.1.1 / 2) ⟨[], []⟩).top.getD
            ((x.1.2 - 3) % pcpStride x.1.1) false then 1 else 0 :=
        Primrec.ite
          (Primrec.eq.comp ((Primrec.list_getD false).comp (Domino.primrec_top.comp hd) hj)
            (Primrec.const true))
          (Primrec.const 1) (Primrec.const 0)
      refine Primrec.ite (Primrec.eq.comp hc hbit) ?_ (Primrec.const none)
      refine Primrec.option_some.comp ?_
      refine Primrec.ite
        (Primrec.nat_lt.comp (Primrec.nat_add.comp hj (Primrec.const 1))
          (Primrec.list_length.comp (Domino.primrec_top.comp hd)))
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 3)
            (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hi) hB))
          (Primrec.nat_add.comp hj (Primrec.const 1)))
        (primrec_pcpAfterTop.comp (Primrec.pair (Primrec.pair hB hi) hd))
    · refine Primrec.ite
        (Primrec.nat_lt.comp hj (Primrec.list_length.comp (Domino.primrec_bottom.comp hd))) ?_
        (Primrec.const none)
      have hbit : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦
          if (x.1.1.getD ((x.1.2 - 3) / pcpStride x.1.1 / 2) ⟨[], []⟩).bottom.getD
            ((x.1.2 - 3) % pcpStride x.1.1) false then 3 else 2 :=
        Primrec.ite
          (Primrec.eq.comp ((Primrec.list_getD false).comp (Domino.primrec_bottom.comp hd) hj)
            (Primrec.const true))
          (Primrec.const 3) (Primrec.const 2)
      refine Primrec.ite (Primrec.eq.comp hc hbit) ?_ (Primrec.const none)
      refine Primrec.option_some.comp ?_
      exact Primrec.ite
        (Primrec.nat_lt.comp (Primrec.nat_add.comp hj (Primrec.const 1))
          (Primrec.list_length.comp (Domino.primrec_bottom.comp hd)))
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 3)
            (Primrec.nat_mul.comp
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hi) (Primrec.const 1))
              hB))
          (Primrec.nat_add.comp hj (Primrec.const 1)))
        (Primrec.const 2)

private theorem primrec_pcpSentinelCell : Primrec pcpSentinelCell :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const (DetSentinel.goto 1))
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const DetSentinel.accept)
      (Primrec.const DetSentinel.reject))

theorem primrec_pcpToFinRDFAwtw : Primrec pcpToFinRDFAwtw := by
  apply FinRDFAwtw.primrec_of_raw
  have hQ : Primrec fun P : List (Domino Bool) ↦ 3 + 2 * P.length * pcpStride P :=
    Primrec.nat_add.comp (Primrec.const 3)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length)
        primrec_pcpStride)
  have hA : Primrec fun P : List (Domino Bool) ↦ P.length + 4 :=
    Primrec.nat_add.comp Primrec.list_length (Primrec.const 4)
  have hT : Primrec fun P : List (Domino Bool) ↦
      (List.range (3 + 2 * P.length * pcpStride P)).map (pcpTauRow P (pcpStride P)) :=
    Primrec.list_map (Primrec.list_range.comp hQ) primrec_pcpTauRow
  have hD : Primrec fun P : List (Domino Bool) ↦
      (List.range (3 + 2 * P.length * pcpStride P)).map fun q ↦
        (List.range (P.length + 4)).map (pcpDeltaCell P (pcpStride P) q) :=
    Primrec.list_map (Primrec.list_range.comp hQ)
      (Primrec.list_map (Primrec.list_range.comp (hA.comp Primrec.fst)) primrec_pcpDeltaCell)
  have hS : Primrec fun P : List (Domino Bool) ↦
      (List.range (3 + 2 * P.length * pcpStride P)).map pcpSentinelCell :=
    Primrec.list_map (Primrec.list_range.comp hQ) (primrec_pcpSentinelCell.comp Primrec.snd)
  exact primrec_raw_mk hQ hA hT hD hS

/-! ### Regularity reduction wrapper (handles empty-domino edge case cleanly) -/

/-- Reduction for Corollary `CorUndec4` (Regularity): if `P` contains an empty domino `(ε, ε)`
(hence is trivially solvable), output a fixed non-regular `RDFAwtw` (`pcpToFinRDFAwtw [⟨[false],
[false]⟩]`); otherwise output `pcpToFinRDFAwtw P`. -/
@[expose] def pcpToFinRDFAwtwReg (P : List (Domino Bool)) : FinRDFAwtw :=
  if P.any fun d ↦ d.top.isEmpty && d.bottom.isEmpty then
    pcpToFinRDFAwtw [⟨[false], [false]⟩]
  else
    pcpToFinRDFAwtw P

theorem primrec_pcpToFinRDFAwtwReg : Primrec pcpToFinRDFAwtwReg := by
  unfold pcpToFinRDFAwtwReg
  have hany : Primrec fun P : List (Domino Bool) ↦
      P.any fun d ↦ d.top.isEmpty && d.bottom.isEmpty := by
    refine Primrec.list_any Primrec.id ?_
    have h1 : Primrec fun p : List (Domino Bool) × Domino Bool ↦ p.2.top.isEmpty :=
      (Primrec.eq.decide.comp (Primrec.list_length.comp (Domino.primrec_top.comp Primrec.snd))
        (Primrec.const 0)).of_eq fun ⟨_, d⟩ ↦ by cases d.top <;> rfl
    have h2 : Primrec fun p : List (Domino Bool) × Domino Bool ↦ p.2.bottom.isEmpty :=
      (Primrec.eq.decide.comp (Primrec.list_length.comp (Domino.primrec_bottom.comp Primrec.snd))
        (Primrec.const 0)).of_eq fun ⟨_, d⟩ ↦ by cases d.bottom <;> rfl
    exact Primrec.and.comp h1 h2
  exact Primrec.ite (Primrec.eq.comp hany (Primrec.const true))
    (Primrec.const (pcpToFinRDFAwtw [⟨[false], [false]⟩])) primrec_pcpToFinRDFAwtw

/-! ### Boundedness reduction `A'_{(f,g)}` (`main.tex:950-981`) -/

/-- Translucent word list `τ'(q)` for `A'_P` (appends `c = m+4, d = m+5` to `τ'(q₀)` and adds
state `q₃ = 3 + 2 * m * B` with `τ'(q₃) = ∅`). -/
@[expose] def pcpBoundedTauRow (P : List (Domino Bool)) (B q : ℕ) : List (List ℕ) :=
  if q = 0 then
    pcpTauRow P B 0 ++ [[P.length + 4], [P.length + 5]]
  else if q < 3 + 2 * P.length * B then
    pcpTauRow P B q
  else []

/-- Transition cell `δ'(q, c)` for `A'_P` (`main.tex:965-970`). -/
@[expose] def pcpBoundedDeltaCell (P : List (Domino Bool)) (B q c : ℕ) : Option ℕ :=
  let q3 := 3 + 2 * P.length * B
  if q = 2 then
    if P.length + 4 ≤ c then some q3 else pcpDeltaCell P B 2 c
  else if q = q3 then
    if P.length + 4 ≤ c then some q3 else none
  else
    if c < P.length + 4 then pcpDeltaCell P B q c else none

/-- Sentinel cell `δ'(q, ◁)` for `A'_P` (`main.tex:966, 968`). -/
@[expose] def pcpBoundedSentinelCell (q3 q : ℕ) : DetSentinel ℕ :=
  if q = 0 then .goto 1
  else if q = 2 then .goto q3
  else if q = q3 then .accept
  else .reject

/-- Raw `RDFAwtw` `A'_P` constructed for Corollary `CorUndec5` (`main.tex:950-981`). -/
@[expose] def pcpToRawBounded (P : List (Domino Bool)) : RawRDFAwtw :=
  let B := pcpStride P
  let q3 := 3 + 2 * P.length * B
  let numStates := q3 + 1
  let numLetters := P.length + 6
  { numStates := numStates
    numLetters := numLetters
    tau := (List.range numStates).map (pcpBoundedTauRow P B)
    delta := (List.range numStates).map fun q ↦
      (List.range numLetters).map (pcpBoundedDeltaCell P B q)
    sentinel := (List.range numStates).map (pcpBoundedSentinelCell q3) }

theorem pcpToRawBounded_valid (P : List (Domino Bool)) : (pcpToRawBounded P).Valid := by
  have hbase := pcpToRaw_valid P
  let B := pcpStride P
  refine ⟨by simp [pcpToRawBounded], by simp [pcpToRawBounded], by simp [pcpToRawBounded],
    by simp [pcpToRawBounded], ?_, ?_, ?_⟩
  · intro row hrow
    simp only [pcpToRawBounded, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨q, hq, rfl⟩
    refine ⟨by simp [pcpToRawBounded], fun o ho q' hq' ↦ ?_⟩
    simp only [pcpToRawBounded]
    simp only [List.mem_map, List.mem_range] at ho
    rcases ho with ⟨c, hc, hcell⟩
    rw [hq'] at hcell
    unfold pcpBoundedDeltaCell at hcell
    dsimp only at hcell
    by_cases h2 : q = 2
    · simp only [h2, ↓reduceIte] at hcell
      by_cases hc2 : P.length + 4 ≤ c
      · simp only [hc2, ↓reduceIte, Option.some.injEq] at hcell; subst hcell; omega
      · simp only [hc2, ↓reduceIte] at hcell
        have hrow2 : (List.range (P.length + 4)).map (pcpDeltaCell P B 2) ∈ (pcpToRaw P).delta := by
          simp only [pcpToRaw, List.mem_map, List.mem_range]
          exact ⟨2, by omega, rfl⟩
        have ho2 : some q' ∈ (List.range (P.length + 4)).map (pcpDeltaCell P B 2) :=
          List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), hcell⟩
        have hlt := (hbase.2.2.2.2.1 _ hrow2).2 (some q') ho2 q' rfl
        simp only [pcpToRaw] at hlt
        omega
    · simp only [h2, ↓reduceIte] at hcell
      by_cases hq3 : q = 3 + 2 * P.length * pcpStride P
      · simp only [hq3, ↓reduceIte] at hcell
        split_ifs at hcell with hc3
        simp only [Option.some.injEq] at hcell; subst hcell; omega
      · simp only [hq3, ↓reduceIte] at hcell
        by_cases hc4 : c < P.length + 4
        · simp only [hc4, ↓reduceIte] at hcell
          have hrowq : (List.range (P.length + 4)).map (pcpDeltaCell P B q) ∈
              (pcpToRaw P).delta := by
            simp only [pcpToRaw, List.mem_map, List.mem_range]
            exact ⟨q, by omega, rfl⟩
          have hoq : some q' ∈ (List.range (P.length + 4)).map (pcpDeltaCell P B q) :=
            List.mem_map.mpr ⟨c, List.mem_range.mpr hc4, hcell⟩
          have hlt := (hbase.2.2.2.2.1 _ hrowq).2 (some q') hoq q' rfl
          simp only [pcpToRaw] at hlt
          omega
        · simp only [hc4, ↓reduceIte] at hcell; cases hcell
  · intro s hs q' hq'
    simp only [pcpToRawBounded, List.mem_map, List.mem_range] at hs
    rcases hs with ⟨q, _, hcell⟩
    rw [hq'] at hcell
    simp only [pcpToRawBounded]
    unfold pcpBoundedSentinelCell at hcell
    split_ifs at hcell <;> cases hcell <;> omega
  · intro q hq w hw
    have hq' : q < 3 + 2 * P.length * pcpStride P + 1 := by simpa [pcpToRawBounded] using hq
    have htau_eq : (pcpToRawBounded P).tau.getD q [] = pcpBoundedTauRow P (pcpStride P) q := by
      simp [pcpToRawBounded, List.getD_eq_getElem?_getD, hq']
    have hdelta_eq : ∀ c < P.length + 6,
        ((pcpToRawBounded P).delta.getD q []).getD c none =
          pcpBoundedDeltaCell P (pcpStride P) q c := by
      intro c hc
      simp [pcpToRawBounded, List.getD_eq_getElem?_getD, hq', hc]
    rw [htau_eq] at hw ⊢
    unfold pcpBoundedTauRow at hw ⊢
    by_cases hq0 : q = 0
    · simp only [hq0, ↓reduceIte] at hw ⊢
      -- `q = 0`: `tau = [[0, 2], [1, 3]] ++ [4..m+3] ++ [[m+4], [m+5]]`, all distinct heads.
      have hlist : pcpTauRow P (pcpStride P) 0 ++ [[P.length + 4], [P.length + 5]] =
          [[0, 2], [1, 3]] ++ (List.range (P.length + 2)).map fun r ↦ [4 + r] := by
        simp only [pcpTauRow, ↓reduceIte, List.range_succ, List.map_append, List.map_cons,
          List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
        have h1 : P.length + 4 = 4 + P.length := by omega
        have h2 : P.length + 5 = 4 + (P.length + 1) := by omega
        rw [h1, h2]
      rw [hlist] at hw ⊢
      have hpf := pcpTauList_prefixFree (m := P.length + 2) (a := [0, 2]) (b := [1, 3])
        (by decide) (by decide) (fun c r h ↦ by cases h; omega)
        (fun c r h ↦ by cases h; omega) (by decide) w hw
      refine ⟨hpf.1, ?_, hpf.2, ?_⟩
      · intro c hc
        simp only [pcpToRawBounded]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          List.mem_range] at hw
        rcases hw with (rfl | rfl) | ⟨r, hr, rfl⟩ <;> simp at hc <;> omega
      · intro c r hw_eq
        have hc : c < P.length + 6 := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
            List.mem_range] at hw
          rcases hw with (rfl | rfl) | ⟨r', hr', rfl⟩ <;> cases hw_eq <;> omega
        rw [← hq0, hdelta_eq c hc]
        unfold pcpBoundedDeltaCell
        dsimp only
        have hq2 : q ≠ 2 := by omega
        have hqq3 : q ≠ 3 + 2 * P.length * pcpStride P := by omega
        simp only [hq2, hqq3, ↓reduceIte]
        split_ifs
        · simp only [pcpDeltaCell, hq0, ↓reduceIte]
        · rfl
    · simp only [hq0, ↓reduceIte] at hw ⊢
      by_cases hq_lt : q < 3 + 2 * P.length * pcpStride P
      · simp only [hq_lt, ↓reduceIte] at hw ⊢
        have hbase_q := hbase.2.2.2.2.2.2 q (by simpa [pcpToRaw] using hq_lt) w (by
          simpa [pcpToRaw, List.getD_eq_getElem?_getD, hq_lt] using hw)
        refine ⟨hbase_q.1, fun c hc ↦ ?_, ?_, ?_⟩
        · have hlt := hbase_q.2.1 c hc
          simp only [pcpToRaw] at hlt
          simp only [pcpToRawBounded]; omega
        · intro w' hw' hp
          exact hbase_q.2.2.1 w' (by simpa [pcpToRaw, List.getD_eq_getElem?_getD, hq_lt] using hw')
            hp
        · intro c r hw_eq
          have hc : c < P.length + 4 := by
            have := hbase_q.2.1 c (hw_eq ▸ List.mem_cons_self)
            simpa [pcpToRaw] using this
          rw [hdelta_eq c (by omega)]
          have hdisj := hbase_q.2.2.2 c r hw_eq
          simp only [pcpToRaw, List.getD_eq_getElem?_getD, hq_lt, hc, List.getElem?_map,
            List.getElem?_range, Option.map_some, Option.getD_some] at hdisj
          unfold pcpBoundedDeltaCell
          dsimp only
          have hq2 : q ≠ 2 := by
            intro h2; subst h2
            simp [pcpTauRow] at hw
          have hqq3 : q ≠ 3 + 2 * P.length * pcpStride P := by omega
          simp only [hq2, hqq3, hc, ↓reduceIte]
          exact hdisj
      · simp only [hq_lt, ↓reduceIte] at hw; cases hw

/-- Valid `FinRDFAwtw` `A'_P` constructed for Corollary `CorUndec5` (`main.tex:950-981`). -/
@[expose] def pcpToFinRDFAwtwBounded (P : List (Domino Bool)) : FinRDFAwtw :=
  ⟨pcpToRawBounded P, pcpToRawBounded_valid P⟩

theorem primrec_pcpToFinRDFAwtwBounded : Primrec pcpToFinRDFAwtwBounded := by
  apply FinRDFAwtw.primrec_of_raw
  have hq3 : Primrec fun P : List (Domino Bool) ↦ 3 + 2 * P.length * pcpStride P :=
    Primrec.nat_add.comp (Primrec.const 3)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length)
        primrec_pcpStride)
  have hQ : Primrec fun P : List (Domino Bool) ↦ 3 + 2 * P.length * pcpStride P + 1 :=
    Primrec.nat_add.comp hq3 (Primrec.const 1)
  have hA : Primrec fun P : List (Domino Bool) ↦ P.length + 6 :=
    Primrec.nat_add.comp Primrec.list_length (Primrec.const 6)
  have hT : Primrec fun P : List (Domino Bool) ↦
      (List.range (3 + 2 * P.length * pcpStride P + 1)).map
        (pcpBoundedTauRow P (pcpStride P)) := by
    refine Primrec.list_map (Primrec.list_range.comp hQ) ?_
    unfold pcpBoundedTauRow
    have hcd : Primrec fun P : List (Domino Bool) ↦ [[P.length + 4], [P.length + 5]] :=
      Primrec.list_cons.comp
        (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.list_length (Primrec.const 4))
          (Primrec.const []))
        (Primrec.list_cons.comp
          (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.list_length (Primrec.const 5))
            (Primrec.const []))
          (Primrec.const []))
    refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.list_append.comp (primrec_pcpTauRow.comp Primrec.fst (Primrec.const 0))
        (hcd.comp Primrec.fst)) ?_
    exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd (hq3.comp Primrec.fst))
      primrec_pcpTauRow (Primrec.const [])
  have hD : Primrec fun P : List (Domino Bool) ↦
      (List.range (3 + 2 * P.length * pcpStride P + 1)).map fun q ↦
        (List.range (P.length + 6)).map (pcpBoundedDeltaCell P (pcpStride P) q) := by
    refine Primrec.list_map (Primrec.list_range.comp hQ) ?_
    refine Primrec.list_map (Primrec.list_range.comp (hA.comp Primrec.fst)) ?_
    unfold pcpBoundedDeltaCell
    let hP : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ x.1.1 := Primrec.fst.comp Primrec.fst
    let hq : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ x.1.2 := Primrec.snd.comp Primrec.fst
    let hc : Primrec fun x : (List (Domino Bool) × ℕ) × ℕ ↦ x.2 := Primrec.snd
    let hq3' := hq3.comp hP
    let hm4 := Primrec.nat_add.comp (Primrec.list_length.comp hP) (Primrec.const 4)
    refine Primrec.ite (Primrec.eq.comp hq (Primrec.const 2))
      (Primrec.ite (Primrec.nat_le.comp hm4 hc) (Primrec.option_some.comp hq3')
        (primrec_pcpDeltaCell.comp (Primrec.pair hP (Primrec.const 2)) hc)) ?_
    refine Primrec.ite (Primrec.eq.comp hq hq3')
      (Primrec.ite (Primrec.nat_le.comp hm4 hc) (Primrec.option_some.comp hq3')
        (Primrec.const none)) ?_
    exact Primrec.ite (Primrec.nat_lt.comp hc hm4) primrec_pcpDeltaCell (Primrec.const none)
  have hS : Primrec fun P : List (Domino Bool) ↦
      (List.range (3 + 2 * P.length * pcpStride P + 1)).map
        (pcpBoundedSentinelCell (3 + 2 * P.length * pcpStride P)) := by
    refine Primrec.list_map (Primrec.list_range.comp hQ) ?_
    unfold pcpBoundedSentinelCell
    refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.const (DetSentinel.goto 1)) ?_
    refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2))
      (primrec_detSentinel_goto.comp (hq3.comp Primrec.fst)) ?_
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (hq3.comp Primrec.fst))
      (Primrec.const DetSentinel.accept) (Primrec.const DetSentinel.reject)
  exact primrec_raw_mk hQ hA hT hD hS

/-! ### Semantic projection and characterization API for PCP encodings -/

theorem pcpAfterTop_of_nil {B i : ℕ} {d : Domino Bool} (h : d.bottom.length = 0) :
    pcpAfterTop B i d = 2 := by
  simp [pcpAfterTop, h]

theorem pcpAfterTop_of_pos {B i : ℕ} {d : Domino Bool} (h : 0 < d.bottom.length) :
    pcpAfterTop B i d = 3 + (2 * i + 1) * B := by
  simp [pcpAfterTop, show d.bottom.length ≠ 0 by omega]

theorem pcpAfterTop_eq_ite_pos (B i : ℕ) (d : Domino Bool) :
    pcpAfterTop B i d = if 0 < d.bottom.length then 3 + (2 * i + 1) * B + 0 else 2 := by
  unfold pcpAfterTop; split_ifs <;> omega

theorem pcpStartDom_of_nil {B i : ℕ} {d : Domino Bool} (h : d.top.length = 0) :
    pcpStartDom B i d = pcpAfterTop B i d := by
  simp [pcpStartDom, h]

theorem pcpStartDom_of_pos {B i : ℕ} {d : Domino Bool} (h : 0 < d.top.length) :
    pcpStartDom B i d = 3 + (2 * i) * B := by
  simp [pcpStartDom, show d.top.length ≠ 0 by omega]

theorem pcpStartDom_eq_ite_pos (B i : ℕ) (d : Domino Bool) :
    pcpStartDom B i d = if 0 < d.top.length then 3 + (2 * i) * B + 0 else pcpAfterTop B i d := by
  unfold pcpStartDom; split_ifs <;> omega

theorem pcpTauRow_zero (P : List (Domino Bool)) (B : ℕ) :
    pcpTauRow P B 0 = [[0, 2], [1, 3]] ++ (List.range P.length).map fun r ↦ [4 + r] := by
  simp [pcpTauRow]

theorem pcpTauRow_of_pos_lt_three (P : List (Domino Bool)) (B : ℕ) {q : ℕ}
    (hq0 : q ≠ 0) (hq3 : q < 3) : pcpTauRow P B q = [] := by
  simp [pcpTauRow, hq0, hq3]

theorem pcpTauRow_top (P : List (Domino Bool)) (B : ℕ) {q : ℕ}
    (hq0 : q ≠ 0) (hq3 : ¬ q < 3) (hi : (q - 3) / B / 2 < P.length)
    (hbot : (q - 3) / B % 2 = 0)
    (htop : (q - 3) % B < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).top.length) :
    pcpTauRow P B q = [[2], [3]] ++ (List.range P.length).map fun r ↦ [4 + r] := by
  simp only [pcpTauRow, hq0, hq3, hi, hbot, htop, ↓reduceIte]

theorem pcpTauRow_bot (P : List (Domino Bool)) (B : ℕ) {q : ℕ}
    (hq0 : q ≠ 0) (hq3 : ¬ q < 3) (hi : (q - 3) / B / 2 < P.length)
    (hbot : (q - 3) / B % 2 ≠ 0)
    (hbotlen : (q - 3) % B < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).bottom.length) :
    pcpTauRow P B q = [[0], [1]] ++ (List.range P.length).map fun r ↦ [4 + r] := by
  simp only [pcpTauRow, hq0, hq3, hi, hbot, hbotlen, ↓reduceIte]

theorem pcpDeltaCell_zero (P : List (Domino Bool)) (B c : ℕ) :
    pcpDeltaCell P B 0 c = none := by
  simp [pcpDeltaCell]

theorem pcpDeltaCell_of_pos_lt_three_some (P : List (Domino Bool)) (B : ℕ) {q c : ℕ}
    (hq0 : q ≠ 0) (hq3 : q < 3) (h4 : 4 ≤ c) (hi : c - 4 < P.length) :
    pcpDeltaCell P B q c = some (pcpStartDom B (c - 4) (P.getD (c - 4) ⟨[], []⟩)) := by
  simp only [pcpDeltaCell, hq0, hq3, h4, hi, ↓reduceIte]

theorem pcpDeltaCell_of_pos_lt_three_none (P : List (Domino Bool)) (B : ℕ) {q c : ℕ}
    (hq0 : q ≠ 0) (hq3 : q < 3) (h : ¬ (4 ≤ c ∧ c - 4 < P.length)) :
    pcpDeltaCell P B q c = none := by
  unfold pcpDeltaCell
  simp only [hq0, hq3, ↓reduceIte]
  by_cases h4 : 4 ≤ c
  · have hi : ¬ (c - 4 < P.length) := fun hi ↦ h ⟨h4, hi⟩
    simp [h4, hi]
  · simp [h4]

theorem pcpDeltaCell_top_some (P : List (Domino Bool)) (B : ℕ) {q c : ℕ}
    (hq0 : q ≠ 0) (hq3 : ¬ q < 3)
    (hi : (q - 3) / B / 2 < P.length) (hbot : (q - 3) / B % 2 = 0)
    (htop : (q - 3) % B < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).top.length)
    (hc : c = if (P.getD ((q - 3) / B / 2) ⟨[], []⟩).top.getD ((q - 3) % B) false then 1 else 0) :
    let i := (q - 3) / B / 2
    let j := (q - 3) % B
    let d := P.getD i ⟨[], []⟩
    pcpDeltaCell P B q c =
      some (if j + 1 < d.top.length then 3 + (2 * i) * B + (j + 1) else pcpAfterTop B i d) := by
  simp only [pcpDeltaCell, hq0, hq3, hi, hbot, htop, hc, ↓reduceIte]

theorem pcpDeltaCell_bot_some (P : List (Domino Bool)) (B : ℕ) {q c : ℕ}
    (hq0 : q ≠ 0) (hq3 : ¬ q < 3)
    (hi : (q - 3) / B / 2 < P.length) (hbot : (q - 3) / B % 2 ≠ 0)
    (hbotlen : (q - 3) % B < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).bottom.length)
    (hc : c =
      if (P.getD ((q - 3) / B / 2) ⟨[], []⟩).bottom.getD ((q - 3) % B) false then 3 else 2) :
    let i := (q - 3) / B / 2
    let j := (q - 3) % B
    let d := P.getD i ⟨[], []⟩
    pcpDeltaCell P B q c =
      some (if j + 1 < d.bottom.length then 3 + (2 * i + 1) * B + (j + 1) else 2) := by
  simp only [pcpDeltaCell, hq0, hq3, hi, hbot, hbotlen, hc, ↓reduceIte]

theorem pcpDeltaCell_ne_zero {P : List (Domino Bool)} {B q c r : ℕ}
    (h : pcpDeltaCell P B q c = some r) : r ≠ 0 := by
  unfold pcpDeltaCell at h
  by_cases hq0 : q = 0
  · simp only [hq0, ↓reduceIte] at h; cases h
  · simp only [hq0, ↓reduceIte] at h
    by_cases hq3 : q < 3
    · simp only [hq3, ↓reduceIte] at h
      by_cases h4 : 4 ≤ c
      · simp only [h4, ↓reduceIte] at h
        by_cases hi : c - 4 < P.length
        · simp only [hi, ↓reduceIte, Option.some.injEq] at h
          subst h; unfold pcpStartDom pcpAfterTop; split_ifs <;> omega
        · simp only [hi, ↓reduceIte] at h; cases h
      · simp only [h4, ↓reduceIte] at h; cases h
    · simp only [hq3, ↓reduceIte] at h
      by_cases hi : (q - 3) / B / 2 < P.length
      · simp only [hi, ↓reduceIte] at h
        by_cases hbot : (q - 3) / B % 2 = 0
        · simp only [hbot, ↓reduceIte] at h
          by_cases htop : (q - 3) % B < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).top.length
          · simp only [htop, ↓reduceIte] at h
            by_cases hc : c = if (P.getD ((q - 3) / B / 2) ⟨[], []⟩).top.getD
                ((q - 3) % B) false then 1 else 0
            · simp only [hc, ↓reduceIte, Option.some.injEq] at h
              subst h; unfold pcpAfterTop; split_ifs <;> omega
            · simp only [hc, ↓reduceIte] at h; cases h
          · simp only [htop, ↓reduceIte] at h; cases h
        · simp only [hbot, ↓reduceIte] at h
          by_cases hbotlen : (q - 3) % B < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).bottom.length
          · simp only [hbotlen, ↓reduceIte] at h
            by_cases hc : c = if (P.getD ((q - 3) / B / 2) ⟨[], []⟩).bottom.getD
                ((q - 3) % B) false then 3 else 2
            · simp only [hc, ↓reduceIte, Option.some.injEq] at h
              subst h; split_ifs <;> omega
            · simp only [hc, ↓reduceIte] at h; cases h
          · simp only [hbotlen, ↓reduceIte] at h; cases h
      · simp only [hi, ↓reduceIte] at h; cases h

/-- Case decomposition for `pcpDeltaCell P B q c = some q'` when `q ≠ 0`. -/
theorem pcpDeltaCell_eq_some_cases {P : List (Domino Bool)} {B q c q' : ℕ}
    (hq0 : q ≠ 0) (h : pcpDeltaCell P B q c = some q') :
    (q < 3 ∧ 4 ≤ c ∧ c - 4 < P.length ∧
      q' = pcpStartDom B (c - 4) (P.getD (c - 4) ⟨[], []⟩)) ∨
    (¬ q < 3 ∧ (q - 3) / B / 2 < P.length ∧ (q - 3) / B % 2 = 0 ∧
      (q - 3) % B < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).top.length ∧
      c = (if (P.getD ((q - 3) / B / 2) ⟨[], []⟩).top.getD ((q - 3) % B) false then 1 else 0) ∧
      q' = if (q - 3) % B + 1 < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).top.length
           then 3 + (2 * ((q - 3) / B / 2)) * B + ((q - 3) % B + 1)
           else pcpAfterTop B ((q - 3) / B / 2) (P.getD ((q - 3) / B / 2) ⟨[], []⟩)) ∨
    (¬ q < 3 ∧ (q - 3) / B / 2 < P.length ∧ (q - 3) / B % 2 ≠ 0 ∧
      (q - 3) % B < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).bottom.length ∧
      c = (if (P.getD ((q - 3) / B / 2) ⟨[], []⟩).bottom.getD ((q - 3) % B) false then 3 else 2) ∧
      q' = if (q - 3) % B + 1 < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).bottom.length
           then 3 + (2 * ((q - 3) / B / 2) + 1) * B + ((q - 3) % B + 1)
           else 2) := by
  unfold pcpDeltaCell at h
  simp only [hq0, ↓reduceIte] at h
  by_cases hq3 : q < 3
  · simp only [hq3, ↓reduceIte] at h
    by_cases h4 : 4 ≤ c
    · simp only [h4, ↓reduceIte] at h
      by_cases hi : c - 4 < P.length
      · simp only [hi, ↓reduceIte, Option.some.injEq] at h
        exact Or.inl ⟨hq3, h4, hi, h.symm⟩
      · simp only [hi, ↓reduceIte] at h; cases h
    · simp only [h4, ↓reduceIte] at h; cases h
  · simp only [hq3, ↓reduceIte] at h
    by_cases hi : (q - 3) / B / 2 < P.length
    · simp only [hi, ↓reduceIte] at h
      by_cases hbot : (q - 3) / B % 2 = 0
      · simp only [hbot, ↓reduceIte] at h
        by_cases htop : (q - 3) % B < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).top.length
        · simp only [htop, ↓reduceIte] at h
          by_cases hc : c = if (P.getD ((q - 3) / B / 2) ⟨[], []⟩).top.getD
              ((q - 3) % B) false then 1 else 0
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            exact Or.inr (Or.inl ⟨hq3, hi, hbot, htop, hc, h.symm⟩)
          · simp only [hc, ↓reduceIte] at h; cases h
        · simp only [htop, ↓reduceIte] at h; cases h
      · simp only [hbot, ↓reduceIte] at h
        by_cases hbotlen : (q - 3) % B < (P.getD ((q - 3) / B / 2) ⟨[], []⟩).bottom.length
        · simp only [hbotlen, ↓reduceIte] at h
          by_cases hc : c = if (P.getD ((q - 3) / B / 2) ⟨[], []⟩).bottom.getD
              ((q - 3) % B) false then 3 else 2
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            exact Or.inr (Or.inr ⟨hq3, hi, hbot, hbotlen, hc, h.symm⟩)
          · simp only [hc, ↓reduceIte] at h; cases h
        · simp only [hbotlen, ↓reduceIte] at h; cases h
    · simp only [hi, ↓reduceIte] at h; cases h

theorem pcpSentinelCell_zero : pcpSentinelCell 0 = .goto 1 := rfl

theorem pcpSentinelCell_two : pcpSentinelCell 2 = .accept := rfl

theorem pcpSentinelCell_other {q : ℕ} (h0 : q ≠ 0) (h2 : q ≠ 2) :
    pcpSentinelCell q = .reject := by
  simp [pcpSentinelCell, h0, h2]

theorem pcpToFinRDFAwtw_numStates (P : List (Domino Bool)) :
    (pcpToFinRDFAwtw P).raw.numStates = 3 + 2 * P.length * pcpStride P := rfl

theorem pcpToFinRDFAwtw_numLetters (P : List (Domino Bool)) :
    (pcpToFinRDFAwtw P).raw.numLetters = P.length + 4 := rfl

theorem pcpToFinRDFAwtw_tau_getD (P : List (Domino Bool)) {q : ℕ}
    (hq : q < 3 + 2 * P.length * pcpStride P) :
    (pcpToFinRDFAwtw P).raw.tau.getD q [] = pcpTauRow P (pcpStride P) q := by
  simp [pcpToFinRDFAwtw, pcpToRaw, List.getD_eq_getElem?_getD, hq]

theorem pcpToFinRDFAwtw_delta_getD (P : List (Domino Bool)) {q c : ℕ}
    (hq : q < 3 + 2 * P.length * pcpStride P) (hc : c < P.length + 4) :
    ((pcpToFinRDFAwtw P).raw.delta.getD q []).getD c none = pcpDeltaCell P (pcpStride P) q c := by
  simp [pcpToFinRDFAwtw, pcpToRaw, List.getD_eq_getElem?_getD, hq, hc]

theorem pcpToFinRDFAwtw_sentinel_getD (P : List (Domino Bool)) {q : ℕ}
    (hq : q < 3 + 2 * P.length * pcpStride P) :
    (pcpToFinRDFAwtw P).raw.sentinel.getD q .reject = pcpSentinelCell q := by
  simp [pcpToFinRDFAwtw, pcpToRaw, List.getD_eq_getElem?_getD, hq]

theorem pcpToFinRDFAwtwReg_of_any {P : List (Domino Bool)}
    (h : (P.any fun d ↦ d.top.isEmpty && d.bottom.isEmpty) = true) :
    pcpToFinRDFAwtwReg P = pcpToFinRDFAwtw [⟨[false], [false]⟩] := by
  simp [pcpToFinRDFAwtwReg, h]

theorem pcpToFinRDFAwtwReg_of_not_any {P : List (Domino Bool)}
    (h : ¬ (P.any fun d ↦ d.top.isEmpty && d.bottom.isEmpty) = true) :
    pcpToFinRDFAwtwReg P = pcpToFinRDFAwtw P := by
  simp [pcpToFinRDFAwtwReg, h]

theorem pcpBoundedTauRow_zero (P : List (Domino Bool)) (B : ℕ) :
    pcpBoundedTauRow P B 0 = pcpTauRow P B 0 ++ [[P.length + 4], [P.length + 5]] := by
  simp [pcpBoundedTauRow]

theorem pcpBoundedTauRow_of_pos_lt (P : List (Domino Bool)) (B : ℕ) {q : ℕ}
    (hq0 : q ≠ 0) (hq_lt : q < 3 + 2 * P.length * B) :
    pcpBoundedTauRow P B q = pcpTauRow P B q := by
  simp [pcpBoundedTauRow, hq0, hq_lt]

theorem pcpBoundedTauRow_of_ge (P : List (Domino Bool)) (B : ℕ) {q : ℕ}
    (hq_ge : 3 + 2 * P.length * B ≤ q) :
    pcpBoundedTauRow P B q = [] := by
  simp [pcpBoundedTauRow, show q ≠ 0 by omega, show ¬ q < 3 + 2 * P.length * B by omega]

theorem pcpBoundedDeltaCell_two_ge (P : List (Domino Bool)) (B : ℕ) {c : ℕ}
    (hc : P.length + 4 ≤ c) :
    pcpBoundedDeltaCell P B 2 c = some (3 + 2 * P.length * B) := by
  simp [pcpBoundedDeltaCell, hc]

theorem pcpBoundedDeltaCell_two_lt (P : List (Domino Bool)) (B : ℕ) {c : ℕ}
    (hc : c < P.length + 4) :
    pcpBoundedDeltaCell P B 2 c = pcpDeltaCell P B 2 c := by
  simp [pcpBoundedDeltaCell, show ¬ P.length + 4 ≤ c by omega]

theorem pcpBoundedDeltaCell_q3_ge (P : List (Domino Bool)) (B : ℕ) {c : ℕ}
    (hc : P.length + 4 ≤ c) :
    pcpBoundedDeltaCell P B (3 + 2 * P.length * B) c = some (3 + 2 * P.length * B) := by
  simp [pcpBoundedDeltaCell, show 3 + 2 * P.length * B ≠ 2 by omega, hc]

theorem pcpBoundedDeltaCell_q3_lt (P : List (Domino Bool)) (B : ℕ) {c : ℕ}
    (hc : c < P.length + 4) :
    pcpBoundedDeltaCell P B (3 + 2 * P.length * B) c = none := by
  simp [pcpBoundedDeltaCell, show 3 + 2 * P.length * B ≠ 2 by omega,
    show ¬ P.length + 4 ≤ c by omega]

theorem pcpBoundedDeltaCell_other_lt (P : List (Domino Bool)) (B : ℕ) {q c : ℕ}
    (hq2 : q ≠ 2) (hqq3 : q ≠ 3 + 2 * P.length * B) (hc : c < P.length + 4) :
    pcpBoundedDeltaCell P B q c = pcpDeltaCell P B q c := by
  simp [pcpBoundedDeltaCell, hq2, hqq3, hc]

theorem pcpBoundedDeltaCell_other_ge (P : List (Domino Bool)) (B : ℕ) {q c : ℕ}
    (hq2 : q ≠ 2) (hqq3 : q ≠ 3 + 2 * P.length * B) (hc : P.length + 4 ≤ c) :
    pcpBoundedDeltaCell P B q c = none := by
  simp [pcpBoundedDeltaCell, hq2, hqq3, show ¬ c < P.length + 4 by omega]

theorem pcpBoundedSentinelCell_zero (q3 : ℕ) : pcpBoundedSentinelCell q3 0 = .goto 1 := rfl

theorem pcpBoundedSentinelCell_two (q3 : ℕ) : pcpBoundedSentinelCell q3 2 = .goto q3 := rfl

theorem pcpBoundedSentinelCell_q3 {q3 : ℕ} (h0 : q3 ≠ 0) (h2 : q3 ≠ 2) :
    pcpBoundedSentinelCell q3 q3 = .accept := by
  simp [pcpBoundedSentinelCell, h0, h2]

theorem pcpBoundedSentinelCell_other {q3 q : ℕ} (h0 : q ≠ 0) (h2 : q ≠ 2) (h3 : q ≠ q3) :
    pcpBoundedSentinelCell q3 q = .reject := by
  simp [pcpBoundedSentinelCell, h0, h2, h3]

theorem pcpToFinRDFAwtwBounded_numStates (P : List (Domino Bool)) :
    (pcpToFinRDFAwtwBounded P).raw.numStates = 3 + 2 * P.length * pcpStride P + 1 := rfl

theorem pcpToFinRDFAwtwBounded_numLetters (P : List (Domino Bool)) :
    (pcpToFinRDFAwtwBounded P).raw.numLetters = P.length + 6 := rfl

theorem pcpToFinRDFAwtwBounded_tau_getD (P : List (Domino Bool)) {q : ℕ}
    (hq : q < 3 + 2 * P.length * pcpStride P + 1) :
    (pcpToFinRDFAwtwBounded P).raw.tau.getD q [] = pcpBoundedTauRow P (pcpStride P) q := by
  simp [pcpToFinRDFAwtwBounded, pcpToRawBounded, List.getD_eq_getElem?_getD, hq]

theorem pcpToFinRDFAwtwBounded_delta_getD (P : List (Domino Bool)) {q c : ℕ}
    (hq : q < 3 + 2 * P.length * pcpStride P + 1) (hc : c < P.length + 6) :
    ((pcpToFinRDFAwtwBounded P).raw.delta.getD q []).getD c none =
      pcpBoundedDeltaCell P (pcpStride P) q c := by
  simp [pcpToFinRDFAwtwBounded, pcpToRawBounded, List.getD_eq_getElem?_getD, hq, hc]

theorem pcpToFinRDFAwtwBounded_sentinel_getD (P : List (Domino Bool)) {q : ℕ}
    (hq : q < 3 + 2 * P.length * pcpStride P + 1) :
    (pcpToFinRDFAwtwBounded P).raw.sentinel.getD q .reject =
      pcpBoundedSentinelCell (3 + 2 * P.length * pcpStride P) q := by
  simp [pcpToFinRDFAwtwBounded, pcpToRawBounded, List.getD_eq_getElem?_getD, hq]

end Papers.arxiv_2507_15315
