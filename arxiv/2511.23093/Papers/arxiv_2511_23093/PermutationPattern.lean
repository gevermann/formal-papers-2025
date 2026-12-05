module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2511_23093.Defs
public import Papers.arxiv_2511_23093.PermutationPatternDefs
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_23093.PermutationPatternForward

/-!
# NP-Completeness of Permutation Pattern Matching

Completes the formal proof that **Permutation Pattern Matching** (Bose, Buss, and Lubiw, WADS 1993
/ IPL 1998) is `NP`-complete under `Cslib.Complexity.NPComplete`, strictly under standard Lean
axioms via the 2D Grid-Lock reduction from `Cslib.Complexity.ThreeSAT`.

## Main results

* `polyTimeReducible_ThreeSAT_PermutationPatternMatching`:
  `PolyTimeReducible encCNF encPermPatternInstance ThreeSAT PermutationPatternMatching`.
* `permutationPatternMatching_npHard`: `NPHard encPermPatternInstance PermutationPatternMatching`.
* `permutationPatternMatching_npComplete`:
  `NPComplete encPermPatternInstance PermutationPatternMatching`.
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

namespace GridLock

private theorem getElem_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi : i < l₁.length) : l₁[i] = l₂[i]'(h ▸ hi) := by
  subst h; rfl

/-- **Grid-Lock Lemma**: Every non-wall point of `patternYs V C` in `x`-strip `r` and `y`-strip `s`
(with `r + 2 ≤ s` and `s < K`) maps to a non-wall point of `textYs φ vars V C` in `x`-strip `r`
and `y`-strip `s`. -/
private theorem gridLock_cell {φ : CNF ℕ} {vars : List ℕ} {V C : ℕ}
    {f : Fin (patternYs V C).length → Fin (textYs φ vars V C).length}
    (hf_mono : StrictMono f)
    (hf_ord : ∀ i j : Fin (patternYs V C).length,
      (patternYs V C)[i] < (patternYs V C)[j] ↔
      (textYs φ vars V C)[f i] < (textYs φ vars V C)[f j])
    {r s : ℕ} (hr : r < 2 * V + 2 * C + 2) (hs : s < 2 * V + 2 * C + 2) (hrs : r + 2 ≤ s)
    {p : Fin (patternYs V C).length}
    (hpx_lo : wStartP V C r + wallSize V C ≤ p.val) (hpx_hi : p.val < wStartP V C (r + 1))
    (hpy_lo : stripBase V C s ≤ (patternYs V C)[p])
    (hpy_hi : (patternYs V C)[p] < (s + 1) * stride V C) :
    wStartT φ vars V C r + wallSize V C ≤ (f p).val ∧
      (f p).val < wStartT φ vars V C (r + 1) ∧
      (textYs φ vars V C)[f p] ∈ textStripYs φ vars V C r ∧
      stripBase V C s ≤ (textYs φ vars V C)[f p] ∧
      (textYs φ vars V C)[f p] < (s + 1) * stride V C := by
  let K := 2 * V + 2 * C + 2
  let B := wallSize V C
  let M := stride V C
  have hB : 0 < B := wallSize_pos V C
  have hmonoP : ∀ a b, a ≤ b → wStartP V C a ≤ wStartP V C b := by
    intro a b hab
    induction b with
    | zero => simp [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.le_of_lt_succ hlt)) (by rw [wStartP_succ]; omega)
  have hmonoT : ∀ a b, a ≤ b → wStartT φ vars V C a ≤ wStartT φ vars V C b := by
    intro a b hab
    induction b with
    | zero => simp [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.le_of_lt_succ hlt)) (by rw [wStartT_succ]; omega)
  have hP_len := length_patternYs V C
  have hT_len := length_textYs φ vars V C
  -- Helper indices for wall endpoints in `P`:
  let wEndP (t : ℕ) (ht : t ≤ K) : Fin (patternYs V C).length :=
    ⟨wStartP V C t + (B - 1), by have := hmonoP t K ht; dsimp only [K, B] at *; omega⟩
  let wBegP (t : ℕ) (ht : t ≤ K) : Fin (patternYs V C).length :=
    ⟨wStartP V C t, by have := hmonoP t K ht; dsimp only [K, B] at *; omega⟩
  -- X-wall bounds:
  have hid_all : ∀ i : Fin (patternYs V C).length, i.val ≤ (f i).val := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val :=
        hf_mono (show (⟨k, by omega⟩ : Fin _) < ⟨k + 1, hk⟩ from by simp [Fin.lt_def])
      have hk_le : k ≤ (f ⟨k, by omega⟩).val := ih (by omega)
      change k + 1 ≤ (f ⟨k + 1, hk⟩).val
      omega
  have hx_lo : wStartT φ vars V C r ≤ (f (wEndP r (le_of_lt hr))).val := by
    have hid := hid_all (wEndP r (le_of_lt hr))
    have h1 := wStartP_ge V C r
    have h2 := wStartT_le φ vars V C r (le_of_lt hr)
    dsimp only [wEndP, B] at hid ⊢; rw [Nat.succ_mul] at h2; omega
  have hx_hi : (f (wBegP (r + 1) (by omega))).val < wStartT φ vars V C (r + 1) + B := by
    have htail : (patternYs V C).length - (wBegP (r + 1) (by omega)).val ≤
        (textYs φ vars V C).length - (f (wBegP (r + 1) (by omega))).val := by
      -- For `StrictMono f`, `f (n - 1 - d) ≤ m - 1 - d`!
      have haux : ∀ d : ℕ, ∀ i : Fin (patternYs V C).length,
          i.val + d < (patternYs V C).length → (f i).val + d < (textYs φ vars V C).length := by
        intro d
        induction d with
        | zero => intro i _; exact (f i).isLt
        | succ d ih =>
          intro i hi
          have hlt := hf_mono (show i < ⟨i.val + 1, by omega⟩ from by simp [Fin.lt_def])
          have := ih ⟨i.val + 1, by omega⟩ (by dsimp; omega)
          omega
      have := haux ((patternYs V C).length - 1 - (wBegP (r + 1) (by omega)).val)
        (wBegP (r + 1) (by omega)) (by
          dsimp [wBegP]; have := hmonoP (r + 1) K (by omega); dsimp only [K, B] at *; omega)
      dsimp [wBegP] at this ⊢; omega
    have h1 := length_patternYs_sub_wStartP_ge V C (r + 1) (by omega)
    have h2 := length_textYs_sub_wEndT_lt φ vars V C (r + 1) (by omega)
    dsimp [wBegP, B] at htail ⊢; omega
  have hfx_lo : wStartT φ vars V C r < (f p).val :=
    lt_of_le_of_lt hx_lo (hf_mono (show wEndP r (le_of_lt hr) < p from by
      simp [Fin.lt_def, wEndP, B]; omega))
  have hfx_hi : (f p).val < wStartT φ vars V C (r + 1) + B :=
    lt_trans (hf_mono (show p < wBegP (r + 1) (by omega) from by
      simp [Fin.lt_def, wBegP]; omega)) hx_hi
  -- Y-wall bounds:
  have hy_lo : s * M ≤ (textYs φ vars V C)[f (wEndP s (le_of_lt hs))] := by
    by_contra hlt
    have hlt' : (textYs φ vars V C)[f (wEndP s (le_of_lt hs))] < s * M := Nat.lt_of_not_ge hlt
    have hP_card := card_patternYs_y_le V C s (le_of_lt hs)
    have hT_card := card_textYs_y_lt φ vars V C s
    have hval_eq : (patternYs V C)[wEndP s (le_of_lt hs)] = s * M + (B - 1) := by
      simp only [Fin.getElem_fin, wEndP, B, M]
      exact getElem_patternYs_wall (le_of_lt hs) (by omega)
    have hle : (Finset.univ.filter fun i : Fin (patternYs V C).length =>
        (patternYs V C)[i] ≤ s * M + (B - 1)).card ≤
        (Finset.univ.filter fun k : Fin (textYs φ vars V C).length =>
          (textYs φ vars V C)[k] < s * M).card := by
      refine Finset.card_le_card_of_injOn f (fun i hi => ?_)
        (fun i _ j _ h => hf_mono.injective h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hval_eq] at hi
      rcases lt_or_eq_of_le hi with h | heq
      · exact lt_trans ((hf_ord i _).mp h) hlt'
      · have hieq : i = wEndP s (le_of_lt hs) :=
          Fin.ext ((nodup_patternYs V C).getElem_inj_iff.mp heq)
        exact hieq ▸ hlt'
    dsimp only [B, M] at hle; omega
  have hy_hi : (textYs φ vars V C)[f (wBegP (s + 1) (by omega))] < (s + 1) * M + B := by
    by_contra hge
    have hge' : (s + 1) * M + B ≤ (textYs φ vars V C)[f (wBegP (s + 1) (by omega))] :=
      Nat.le_of_not_lt hge
    have hP_card := card_patternYs_y_ge V C (s + 1) (by omega)
    have hT_card := card_textYs_y_ge φ vars V C (s + 1) (by omega)
    have hval_eq : (patternYs V C)[wBegP (s + 1) (by omega)] = (s + 1) * M := by
      simp only [Fin.getElem_fin, wBegP, M]
      simpa using getElem_patternYs_wall (V := V) (C := C) (t := s + 1) (k := 0) (by omega) hB
    have hle : (Finset.univ.filter fun i : Fin (patternYs V C).length =>
        (s + 1) * M ≤ (patternYs V C)[i]).card ≤
        (Finset.univ.filter fun k : Fin (textYs φ vars V C).length =>
          (s + 1) * M + B ≤ (textYs φ vars V C)[k]).card := by
      refine Finset.card_le_card_of_injOn f (fun i hi => ?_)
        (fun i _ j _ h => hf_mono.injective h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hval_eq] at hi
      rcases lt_or_eq_of_le hi with h | heq
      · exact le_of_lt (lt_of_le_of_lt hge' ((hf_ord _ i).mp h))
      · have hieq : i = wBegP (s + 1) (by omega) :=
          Fin.ext ((nodup_patternYs V C).getElem_inj_iff.mp heq.symm)
        exact hieq ▸ hge'
    dsimp only [B, M] at hle; omega
  have hpy_end : (patternYs V C)[wEndP s (le_of_lt hs)] < (patternYs V C)[p] := by
    simp only [Fin.getElem_fin, wEndP, B] at hpy_lo ⊢
    rw [getElem_patternYs_wall (le_of_lt hs) (by omega)]
    rw [stripBase_eq] at hpy_lo; dsimp only [B, M] at *; omega
  have hpy_beg : (patternYs V C)[p] < (patternYs V C)[wBegP (s + 1) (by omega)] := by
    have hval : (patternYs V C)[wBegP (s + 1) (by omega)] = (s + 1) * M := by
      simp only [Fin.getElem_fin, wBegP, M]
      simpa using getElem_patternYs_wall (V := V) (C := C) (t := s + 1) (k := 0) (by omega) hB
    dsimp only [M] at hval; omega
  have hfy_lo : s * M < (textYs φ vars V C)[f p] :=
    lt_of_le_of_lt hy_lo ((hf_ord _ _).mp hpy_end)
  have hfy_hi : (textYs φ vars V C)[f p] < (s + 1) * M + B :=
    lt_trans ((hf_ord _ _).mp hpy_beg) hy_hi
  -- Classify `f p` in `textYs`! It CANNOT be a wall element because `r + 2 ≤ s`.
  dsimp only [K, B, M] at *
  rcases classify_textYs_index φ vars V C (f p) with
    ⟨t, ht, htx_lo, htx_hi, htw⟩ | ⟨t, ht, htx_lo, htx_hi, hts⟩
  · exfalso
    obtain ⟨hty_lo, hty_hi⟩ := mem_wallYs_bounds htw
    have htr : t = r ∨ t = r + 1 := by
      by_contra hnot
      push Not at hnot
      rcases lt_or_gt_of_ne hnot.1 with hlt | hgt
      · have := hmonoT (t + 1) r (by omega); have := wStartT_succ φ vars V C t; omega
      · have hge2 : r + 2 ≤ t := by omega
        have hstep := wStartT_succ φ vars V C (r + 1)
        have hstep2 : wStartT φ vars V C (r + 1 + 1) ≤ wStartT φ vars V C t :=
          hmonoT (r + 2) t hge2
        omega
    have hts' : t = s ∨ t = s + 1 := by
      by_contra hnot
      push Not at hnot
      have hpos := stride_pos V C
      rcases lt_or_gt_of_ne hnot.1 with hlt | hgt
      · have : (t + 1) * stride V C ≤ s * stride V C := Nat.mul_le_mul_right _ (by omega)
        have hwl := wallSize_lt_stride V C
        rw [Nat.succ_mul] at this; omega
      · have hge2 : s + 2 ≤ t := by omega
        have : (s + 2) * stride V C ≤ t * stride V C := Nat.mul_le_mul_right _ hge2
        have hwl := wallSize_lt_stride V C
        have hmul : (s + 2) * stride V C = (s + 1) * stride V C + stride V C := by ring
        omega
    omega
  · -- `f p` is in `textStripYs φ vars V C t`!
    have htr : t = r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hmonoT (t + 1) r (by omega); omega
      · have := hmonoT (r + 1) t (by omega); omega
    subst htr
    have hmod_ge := (mem_textStripYs_div_mod hts).1
    have hdiv_eq : (textYs φ vars V C)[f p] / stride V C = s := by
      have hdm := Nat.div_add_mod (textYs φ vars V C)[f p] (stride V C)
      rw [Nat.mul_comm] at hdm
      have hpos := stride_pos V C
      have hlt_m := Nat.mod_lt (textYs φ vars V C)[f p] hpos
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((textYs φ vars V C)[f p] / stride V C + 1) * stride V C ≤ s * stride V C :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      · have : (s + 1) * stride V C ≤ ((textYs φ vars V C)[f p] / stride V C) * stride V C :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    have hdm := Nat.div_add_mod (textYs φ vars V C)[f p] (stride V C)
    rw [Nat.mul_comm] at hdm
    have hlt_m := Nat.mod_lt (textYs φ vars V C)[f p] (stride_pos V C)
    rw [hdiv_eq] at hdm
    refine ⟨htx_lo, htx_hi, hts, ?_, ?_⟩
    · rw [stripBase_eq]; omega
    · rw [Nat.succ_mul]; omega

private theorem getElem_of_idx_eq {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(h ▸ hi) := by
  subst h; rfl

private theorem pair_in_six_lanes {V a b c d₁ d₂ : ℕ} (hd1 : d₁ < 6) (hd2 : d₂ < 6)
    (h12 : d₁ < d₂) (hlt : b < a)
    (h1 : a = [c + 2 * V + 1, c, c + (2 * V + 2) + 2 * V + 1, c + (2 * V + 2),
      c + 2 * (2 * V + 2) + 2 * V + 1, c + 2 * (2 * V + 2)][d₁]'hd1)
    (h2 : b = [c + 2 * V + 1, c, c + (2 * V + 2) + 2 * V + 1, c + (2 * V + 2),
      c + 2 * (2 * V + 2) + 2 * V + 1, c + 2 * (2 * V + 2)][d₂]'hd2) :
    ∃ mj < 3, a = c + mj * (2 * V + 2) + 2 * V + 1 ∧ b = c + mj * (2 * V + 2) := by
  rcases (by omega : d₁ = 0 ∨ d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3 ∨ d₁ = 4 ∨ d₁ = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : d₂ = 0 ∨ d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 3 ∨ d₂ = 4 ∨ d₂ = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2 <;> try omega
  · exact ⟨0, by omega, by simpa [Nat.zero_mul] using h1, by simpa [Nat.zero_mul] using h2⟩
  · exact ⟨1, by omega, by simpa [Nat.one_mul] using h1, by simpa [Nat.one_mul] using h2⟩
  · exact ⟨2, by omega, by simpa using h1, by simpa using h2⟩

/-- Extract variable truth assignments and incidence constraints from a Grid-Lock embedding. -/
private theorem gridLock_varChoice {φ : CNF ℕ} {vars : List ℕ} {V C : ℕ}
    {f : Fin (patternYs V C).length → Fin (textYs φ vars V C).length}
    (hf_mono : StrictMono f)
    (hf_ord : ∀ i j : Fin (patternYs V C).length,
      (patternYs V C)[i] < (patternYs V C)[j] ↔
      (textYs φ vars V C)[f i] < (textYs φ vars V C)[f j]) :
    ∀ i (hi : i < V),
      ∃ bi : Bool,
        let aIdx : Fin (patternYs V C).length := ⟨wStartP V C i + wallSize V C, by
          have := wStartP_mono (V := V) (C := C) (by omega : i + 1 ≤ 2 * V + 2 * C + 2)
          have := wStartP_succ V C i
          have hlen : (patternStripYs V C i).length = C + 2 := by simp [patternStripYs_eq_ite, hi]
          have := length_patternYs V C; omega⟩
        let bIdx : Fin (patternYs V C).length := ⟨wStartP V C i + wallSize V C + (C + 1), by
          have := wStartP_mono (V := V) (C := C) (by omega : i + 1 ≤ 2 * V + 2 * C + 2)
          have := wStartP_succ V C i
          have hlen : (patternStripYs V C i).length = C + 2 := by simp [patternStripYs_eq_ite, hi]
          have := length_patternYs V C; omega⟩
        (textYs φ vars V C)[f aIdx] = stripBase V C (V + C + 2 + i) + (if bi then 3 else 1) ∧
        (textYs φ vars V C)[f bIdx] = stripBase V C (V + C + 2 + i) + (if bi then 2 else 0) ∧
        ∀ p : Fin (patternYs V C).length, aIdx < p → p < bIdx →
          (textYs φ vars V C)[f p] ∈
            (List.range C).flatMap fun j =>
              [0, 1, 2].flatMap fun mv =>
                if clauseAllowed φ vars i j mv bi then
                  [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * i +
                    (if bi then 2 else 1)]
                else [] := by
    let K := 2 * V + 2 * C + 2
    let B := wallSize V C
    let M := stride V C
    have hmonoP : ∀ a b, a ≤ b → wStartP V C a ≤ wStartP V C b := fun _ _ h =>
      wStartP_mono (V := V) (C := C) h
    have hPL := length_patternYs V C
    intro i hi
    have hlenP : (patternStripYs V C i).length = C + 2 := by simp [patternStripYs_eq_ite, hi]
    let aIdx : Fin (patternYs V C).length := ⟨wStartP V C i + B, by
      have := hmonoP (i + 1) K (by dsimp only [K]; omega)
      have := wStartP_succ V C i; dsimp only [K, B] at *; omega⟩
    let bIdx : Fin (patternYs V C).length := ⟨wStartP V C i + B + (C + 1), by
      have := hmonoP (i + 1) K (by dsimp only [K]; omega)
      have := wStartP_succ V C i; dsimp only [K, B] at *; omega⟩
    have haVal : (patternYs V C)[aIdx] = stripBase V C (V + C + 2 + i) + 1 := by
      have := getElem_patternYs_strip (V := V) (C := C) (t := i) (k := 0) (by omega) (by omega)
      simpa [aIdx, B, patternStripYs_eq_ite, hi] using this
    have hbVal : (patternYs V C)[bIdx] = stripBase V C (V + C + 2 + i) := by
      have := getElem_patternYs_strip (V := V) (C := C) (t := i) (k := C + 1)
        (by omega) (by omega)
      simpa [bIdx, B, patternStripYs_eq_ite, hi, List.getElem_append_right] using this
    have hga := gridLock_cell hf_mono hf_ord (r := i) (s := V + C + 2 + i)
      (by omega) (by omega) (by omega) (p := aIdx) (le_rfl)
      (by rw [wStartP_succ]; dsimp [aIdx, B]; omega)
      (by rw [haVal]; omega)
      (by rw [haVal]; have := stripBase_add_bounds (V := V) (C := C) (s := V + C + 2 + i)
            (off := 1) (by rw [stripCap_eq]; omega); omega)
    have hgb := gridLock_cell hf_mono hf_ord (r := i) (s := V + C + 2 + i)
      (by omega) (by omega) (by omega) (p := bIdx) (by dsimp [bIdx]; omega)
      (by rw [wStartP_succ]; dsimp [bIdx, B]; omega)
      (by rw [hbVal])
      (by rw [hbVal]; have := stripBase_add_bounds (V := V) (C := C) (s := V + C + 2 + i)
            (off := 0) (by rw [stripCap_eq]; omega); omega)
    -- In `textStripYs ... i`, the ONLY elements with `y ∈ [stripBase s_i, (s_i + 1) * M)` are the
    -- 4 variable points at offsets `1, 0, 3, 2` (in strict `x`-order)!
    have hfa_lt_fb : (f aIdx).val < (f bIdx).val :=
      hf_mono (by simp [Fin.lt_def, aIdx, bIdx])
    have hfa_gt_fb : (textYs φ vars V C)[f bIdx] < (textYs φ vars V C)[f aIdx] :=
      (hf_ord _ _).mp (by rw [haVal, hbVal]; omega)
    -- Inspect `textStripYs φ vars V C i` directly using its append structure!
    set S_F := (List.range C).flatMap fun j =>
      [0, 1, 2].flatMap fun mv =>
        if clauseAllowed φ vars i j mv false then
          [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * i + 1]
        else []
    set S_T := (List.range C).flatMap fun j =>
      [0, 1, 2].flatMap fun mv =>
        if clauseAllowed φ vars i j mv true then
          [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * i + 2]
        else []
    have hTS_eq : textStripYs φ vars V C i =
        [stripBase V C (V + C + 2 + i) + 1] ++ S_F ++ [stripBase V C (V + C + 2 + i)] ++
        [stripBase V C (V + C + 2 + i) + 3] ++ S_T ++ [stripBase V C (V + C + 2 + i) + 2] := by
      simp [textStripYs_eq_ite, hi, S_F, S_T]
    have hSF_div : ∀ y ∈ S_F, 2 * V + C + 2 ≤ y / M := by
      intro y hy
      simp only [S_F, List.mem_flatMap, List.mem_range] at hy
      obtain ⟨j, hj, mv, hmv, hmem⟩ := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmv
      split_ifs at hmem
      · simp only [List.mem_singleton] at hmem
        have hoff : mv * (2 * V + 2) + 2 * i + 1 < stripCap V := by
          rcases hmv with rfl | rfl | rfl <;> rw [stripCap_eq] <;> omega
        have hrew : y = stripBase V C (2 * V + C + 2 + j) + (mv * (2 * V + 2) + 2 * i + 1) := by
          omega
        rw [hrew, (stripBase_add_div_mod (C := C) hoff).1]; omega
      · simp at hmem
    have hST_div : ∀ y ∈ S_T, 2 * V + C + 2 ≤ y / M := by
      intro y hy
      simp only [S_T, List.mem_flatMap, List.mem_range] at hy
      obtain ⟨j, hj, mv, hmv, hmem⟩ := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmv
      split_ifs at hmem
      · simp only [List.mem_singleton] at hmem
        have hoff : mv * (2 * V + 2) + 2 * i + 2 < stripCap V := by
          rcases hmv with rfl | rfl | rfl <;> rw [stripCap_eq] <;> omega
        have hrew : y = stripBase V C (2 * V + C + 2 + j) + (mv * (2 * V + 2) + 2 * i + 2) := by
          omega
        rw [hrew, (stripBase_add_div_mod (C := C) hoff).1]; omega
      · simp at hmem
    -- Relate index in `textYs` inside strip `i` to index in `textStripYs ... i`!
    have hidx_strip : ∀ (k : Fin (textYs φ vars V C).length)
        (hlo : wStartT φ vars V C i + B ≤ k.val) (hhi : k.val < wStartT φ vars V C (i + 1)),
        (textYs φ vars V C)[k] =
          (textStripYs φ vars V C i)[k.val - (wStartT φ vars V C i + B)]'(by
            have := wStartT_succ φ vars V C i; dsimp only [B] at *; omega) := by
      intro k hlo hhi
      have hsplit : List.range K =
          List.range i ++ [i] ++ (List.range (K - i - 1)).map (i + 1 + ·) := by
        have h1 : K = i + 1 + (K - i - 1) := by omega
        conv_lhs => rw [h1, List.range_add, List.range_succ]
      have hpref :
          (((List.range i).flatMap fun r => wallYs V C r ++ textStripYs φ vars V C r)).length =
          wStartT φ vars V C i := by simp [wStartT_eq_sum, List.length_flatMap]
      have hwl := length_wallYs V C i
      have hlist : textYs φ vars V C =
          ((List.range i).flatMap fun r => wallYs V C r ++ textStripYs φ vars V C r) ++
            (wallYs V C i ++ (textStripYs φ vars V C i ++
              (((List.range (K - i - 1)).map (i + 1 + ·)).flatMap
                  (fun r => wallYs V C r ++ textStripYs φ vars V C r) ++
                wallYs V C K))) := by
        simp only [textYs_eq_append, K, hsplit, List.flatMap_append, List.flatMap_singleton,
          List.append_assoc]
      simp only [Fin.getElem_fin]
      rw [getElem_of_list_eq hlist,
        List.getElem_append_right (by rw [hpref]; dsimp only [B] at hlo; omega),
        List.getElem_append_right (by rw [hpref, hwl]; dsimp only [B] at hlo; omega),
        List.getElem_append_left (by
          rw [hpref, hwl]; have := wStartT_succ φ vars V C i; dsimp only [B] at *; omega)]
      congr 1; rw [hpref, hwl]; dsimp only [B]; omega
    have h4pts : ∀ (k : Fin (textYs φ vars V C).length),
        wStartT φ vars V C i + B ≤ k.val → k.val < wStartT φ vars V C (i + 1) →
        stripBase V C (V + C + 2 + i) ≤ (textYs φ vars V C)[k] →
        (textYs φ vars V C)[k] < (V + C + 2 + i + 1) * M →
        (k.val = wStartT φ vars V C i + B ∧
          (textYs φ vars V C)[k] = stripBase V C (V + C + 2 + i) + 1) ∨
        (k.val = wStartT φ vars V C i + B + 1 + S_F.length ∧
          (textYs φ vars V C)[k] = stripBase V C (V + C + 2 + i)) ∨
        (k.val = wStartT φ vars V C i + B + 1 + S_F.length + 1 ∧
          (textYs φ vars V C)[k] = stripBase V C (V + C + 2 + i) + 3) ∨
        (k.val = wStartT φ vars V C i + B + 1 + S_F.length + 2 + S_T.length ∧
          (textYs φ vars V C)[k] = stripBase V C (V + C + 2 + i) + 2) := by
      intro k hlo hhi hylo hyhi
      have hdiv_s : (textYs φ vars V C)[k] / M = V + C + 2 + i := by
        have hdm := Nat.div_add_mod (textYs φ vars V C)[k] (stride V C)
        rw [Nat.mul_comm] at hdm
        have hlt_m := Nat.mod_lt (textYs φ vars V C)[k] (stride_pos V C)
        rw [stripBase_eq] at hylo
        dsimp only [M] at hyhi ⊢
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : ((textYs φ vars V C)[k] / stride V C + 1) * stride V C ≤
              (V + C + 2 + i) * stride V C :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        · have : (V + C + 2 + i + 1) * stride V C ≤
              ((textYs φ vars V C)[k] / stride V C) * stride V C :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      have heq := hidx_strip k hlo hhi
      set d := k.val - (wStartT φ vars V C i + B)
      have hd_lt : d < (textStripYs φ vars V C i).length := by
        have := wStartT_succ φ vars V C i; dsimp only [B] at *; omega
      have hk_eq : k.val = wStartT φ vars V C i + B + d := by omega
      rw [getElem_of_list_eq hTS_eq] at heq
      rw [hTS_eq] at hd_lt
      change (textYs φ vars V C)[k] = _[d]'hd_lt at heq
      -- Case-split on `d` across the 6 segments of `hTS_eq`!
      by_cases hd0 : d = 0
      · left; refine ⟨by omega, ?_⟩
        rw [heq]
        simp only [hd0, List.append_assoc, List.cons_append, List.getElem_cons_zero]
      · by_cases hd1 : d < 1 + S_F.length
        · exfalso
          have hmem : (textYs φ vars V C)[k] ∈ S_F := by
            rw [heq]
            have hget : ([stripBase V C (V + C + 2 + i) + 1] ++ S_F ++
                [stripBase V C (V + C + 2 + i)] ++ [stripBase V C (V + C + 2 + i) + 3] ++
                S_T ++ [stripBase V C (V + C + 2 + i) + 2])[d]'hd_lt =
                S_F[d - 1]'(by omega) := by
              rw [List.getElem_append_left
                    (by simp only [List.length_append, List.length_singleton]; omega),
                List.getElem_append_left
                    (by simp only [List.length_append, List.length_singleton]; omega),
                List.getElem_append_left
                    (by simp only [List.length_append, List.length_singleton]; omega),
                List.getElem_append_left
                    (by simp only [List.length_append, List.length_singleton]; omega),
                List.getElem_append_right (by simp only [List.length_singleton]; omega)]
              exact getElem_of_idx_eq (by simp only [List.length_singleton]) _
            rw [hget]; exact List.getElem_mem (by omega)
          have := hSF_div _ hmem; omega
        · by_cases hd2 : d = 1 + S_F.length
          · right; left; refine ⟨by omega, ?_⟩
            rw [heq]
            have hsub2 : d - ([stripBase V C (V + C + 2 + i) + 1] ++ S_F).length = 0 := by
              simp only [List.length_append, List.length_singleton]; omega
            rw [List.getElem_append_left
                  (by simp only [List.length_append, List.length_singleton]; omega),
              List.getElem_append_left
                  (by simp only [List.length_append, List.length_singleton]; omega),
              List.getElem_append_left
                  (by simp only [List.length_append, List.length_singleton]; omega),
              List.getElem_append_right
                  (by simp only [List.length_append, List.length_singleton]; omega)]
            simp only [hsub2, List.getElem_singleton]
          · by_cases hd3 : d = 1 + S_F.length + 1
            · right; right; left; refine ⟨by omega, ?_⟩
              rw [heq]
              have hsub3 : d - ([stripBase V C (V + C + 2 + i) + 1] ++ S_F ++
                  [stripBase V C (V + C + 2 + i)]).length = 0 := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [List.getElem_append_left
                    (by simp only [List.length_append, List.length_singleton]; omega),
                List.getElem_append_left
                    (by simp only [List.length_append, List.length_singleton]; omega),
                List.getElem_append_right
                    (by simp only [List.length_append, List.length_singleton]; omega)]
              simp only [hsub3, List.getElem_singleton]
            · by_cases hd4 : d < 1 + S_F.length + 2 + S_T.length
              · exfalso
                have hmem : (textYs φ vars V C)[k] ∈ S_T := by
                  rw [heq]
                  have hget : ([stripBase V C (V + C + 2 + i) + 1] ++ S_F ++
                      [stripBase V C (V + C + 2 + i)] ++ [stripBase V C (V + C + 2 + i) + 3] ++
                      S_T ++ [stripBase V C (V + C + 2 + i) + 2])[d]'hd_lt =
                      S_T[d - (1 + S_F.length + 2)]'(by omega) := by
                    rw [List.getElem_append_left
                          (by simp only [List.length_append, List.length_singleton]; omega),
                      List.getElem_append_right
                          (by simp only [List.length_append, List.length_singleton]; omega)]
                    exact getElem_of_idx_eq
                      (by simp only [List.length_append, List.length_singleton]) _
                  rw [hget]; exact List.getElem_mem (by omega)
                have := hST_div _ hmem; omega
              · right; right; right
                have hd5 : d = 1 + S_F.length + 2 + S_T.length := by
                  simp only [List.length_append, List.length_singleton] at hd_lt; omega
                refine ⟨by omega, ?_⟩
                rw [heq]
                rw [List.getElem_append_right
                  (by simp only [List.length_append, List.length_singleton]; omega)]
                have hsub0 : d -
                    ([stripBase V C (V + C + 2 + i) + 1] ++ S_F ++
                      [stripBase V C (V + C + 2 + i)] ++ [stripBase V C (V + C + 2 + i) + 3] ++
                      S_T).length = 0 := by
                  simp only [List.length_append, List.length_singleton]; omega
                simp only [hsub0, List.getElem_singleton]
    have hca := h4pts (f aIdx) hga.1 hga.2.1 hga.2.2.2.1 hga.2.2.2.2
    have hcb := h4pts (f bIdx) hgb.1 hgb.2.1 hgb.2.2.2.1 hgb.2.2.2.2
    -- Only `(F^-, F^+)` (case `bi = false`) and `(T^-, T^+)` (case `bi = true`) satisfy both!
    rcases hca with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases hcb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      try omega
    · -- `bi = false`:
      refine ⟨false, by simpa using ha2, by simpa using hb2, fun p hap hpb => ?_⟩
      have hap' : aIdx < p := hap
      have hpb' : p < bIdx := hpb
      have hlo : wStartT φ vars V C i + B + 1 ≤ (f p).val := by
        have := hf_mono hap'; omega
      have hhi : (f p).val < wStartT φ vars V C i + B + 1 + S_F.length := by
        have := hf_mono hpb'; omega
      have heq := hidx_strip (f p) (by omega) (by
        have := wStartT_succ φ vars V C i
        rw [hTS_eq] at this
        simp only [List.length_append, List.length_singleton] at this
        dsimp only [B] at *; omega)
      change (textYs φ vars V C)[f p] ∈ S_F
      rw [heq, getElem_of_list_eq hTS_eq]
      have hget : ([stripBase V C (V + C + 2 + i) + 1] ++ S_F ++
          [stripBase V C (V + C + 2 + i)] ++ [stripBase V C (V + C + 2 + i) + 3] ++
          S_T ++ [stripBase V C (V + C + 2 + i) + 2])[(f p).val - (wStartT φ vars V C i + B)]'(by
            simp only [List.length_append, List.length_singleton]; omega) =
          S_F[(f p).val - (wStartT φ vars V C i + B) - 1]'(by omega) := by
        rw [List.getElem_append_left
              (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem_append_left
              (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem_append_left
              (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem_append_left
              (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem_append_right (by simp only [List.length_singleton]; omega)]
        exact getElem_of_idx_eq (by simp only [List.length_singleton]) _
      rw [hget]; exact List.getElem_mem (by omega)
    · -- `bi = true`:
      refine ⟨true, by simpa using ha2, by simpa using hb2, fun p hap hpb => ?_⟩
      have hap' : aIdx < p := hap
      have hpb' : p < bIdx := hpb
      have hlo : wStartT φ vars V C i + B + 1 + S_F.length + 2 ≤ (f p).val := by
        have := hf_mono hap'; omega
      have hhi : (f p).val < wStartT φ vars V C i + B + 1 + S_F.length + 2 + S_T.length := by
        have := hf_mono hpb'; omega
      have heq := hidx_strip (f p) (by omega) (by
        have := wStartT_succ φ vars V C i
        rw [hTS_eq] at this
        simp only [List.length_append, List.length_singleton] at this
        dsimp only [B] at *; omega)
      change (textYs φ vars V C)[f p] ∈ S_T
      rw [heq, getElem_of_list_eq hTS_eq]
      have hget : ([stripBase V C (V + C + 2 + i) + 1] ++ S_F ++
          [stripBase V C (V + C + 2 + i)] ++ [stripBase V C (V + C + 2 + i) + 3] ++
          S_T ++ [stripBase V C (V + C + 2 + i) + 2])[(f p).val - (wStartT φ vars V C i + B)]'(by
            simp only [List.length_append, List.length_singleton]; omega) =
          S_T[(f p).val - (wStartT φ vars V C i + B) - (1 + S_F.length + 2)]'(by omega) := by
        rw [List.getElem_append_left
              (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem_append_right
              (by simp only [List.length_append, List.length_singleton]; omega)]
        exact getElem_of_idx_eq
          (by simp only [List.length_append, List.length_singleton]) _
      rw [hget]; exact List.getElem_mem (by omega)

/-- Extract clause lane selections from a Grid-Lock embedding. -/
private theorem gridLock_clauseChoice {φ : CNF ℕ} {vars : List ℕ} {V C : ℕ}
    {f : Fin (patternYs V C).length → Fin (textYs φ vars V C).length}
    (hf_mono : StrictMono f)
    (hf_ord : ∀ i j : Fin (patternYs V C).length,
      (patternYs V C)[i] < (patternYs V C)[j] ↔
      (textYs φ vars V C)[f i] < (textYs φ vars V C)[f j]) :
    ∀ j (hj : j < C),
      ∃ mj < 3,
        let uIdx : Fin (patternYs V C).length := ⟨wStartP V C (V + j) + wallSize V C, by
          have := wStartP_mono (V := V) (C := C) (by omega : V + j + 1 ≤ 2 * V + 2 * C + 2)
          have := wStartP_succ V C (V + j)
          have hlen : (patternStripYs V C (V + j)).length = 2 := by
            simp [patternStripYs_eq_ite, show ¬(V + j < V) by omega, show V + j < V + C by omega]
          have := length_patternYs V C; omega⟩
        let vIdx : Fin (patternYs V C).length := ⟨wStartP V C (V + j) + wallSize V C + 1, by
          have := wStartP_mono (V := V) (C := C) (by omega : V + j + 1 ≤ 2 * V + 2 * C + 2)
          have := wStartP_succ V C (V + j)
          have hlen : (patternStripYs V C (V + j)).length = 2 := by
            simp [patternStripYs_eq_ite, show ¬(V + j < V) by omega, show V + j < V + C by omega]
          have := length_patternYs V C; omega⟩
        (textYs φ vars V C)[f uIdx] =
          stripBase V C (2 * V + C + 2 + j) + mj * (2 * V + 2) + 2 * V + 1 ∧
        (textYs φ vars V C)[f vIdx] = stripBase V C (2 * V + C + 2 + j) + mj * (2 * V + 2) := by
    let K := 2 * V + 2 * C + 2
    let B := wallSize V C
    let M := stride V C
    have hmonoP : ∀ a b, a ≤ b → wStartP V C a ≤ wStartP V C b := fun _ _ h =>
      wStartP_mono (V := V) (C := C) h
    have hPL := length_patternYs V C
    intro j hj
    have hnotV : ¬(V + j < V) := by omega
    have hltVC : V + j < V + C := by omega
    have hlenP : (patternStripYs V C (V + j)).length = 2 := by
      simp [patternStripYs_eq_ite, hnotV, hltVC]
    let uIdx : Fin (patternYs V C).length := ⟨wStartP V C (V + j) + B, by
      have := hmonoP (V + j + 1) K (by dsimp only [K]; omega)
      have := wStartP_succ V C (V + j); dsimp only [K, B] at *; omega⟩
    let vIdx : Fin (patternYs V C).length := ⟨wStartP V C (V + j) + B + 1, by
      have := hmonoP (V + j + 1) K (by dsimp only [K]; omega)
      have := wStartP_succ V C (V + j); dsimp only [K, B] at *; omega⟩
    have huVal : (patternYs V C)[uIdx] = stripBase V C (2 * V + C + 2 + j) + 2 * V + 1 := by
      have := getElem_patternYs_strip (V := V) (C := C) (t := V + j) (k := 0) (by omega) (by omega)
      simpa [uIdx, B, patternStripYs_eq_ite, hnotV, hltVC] using this
    have hvVal : (patternYs V C)[vIdx] = stripBase V C (2 * V + C + 2 + j) := by
      have := getElem_patternYs_strip (V := V) (C := C) (t := V + j) (k := 1) (by omega) (by omega)
      simpa [vIdx, B, patternStripYs_eq_ite, hnotV, hltVC] using this
    have hgu := gridLock_cell hf_mono hf_ord (r := V + j) (s := 2 * V + C + 2 + j)
      (by omega) (by omega) (by omega) (p := uIdx) (le_rfl)
      (by rw [wStartP_succ]; dsimp [uIdx, B]; omega)
      (by rw [huVal]; omega)
      (by rw [huVal]; have := stripBase_add_bounds (V := V) (C := C) (s := 2 * V + C + 2 + j)
            (off := 2 * V + 1) (by rw [stripCap_eq]; omega); omega)
    have hgv := gridLock_cell hf_mono hf_ord (r := V + j) (s := 2 * V + C + 2 + j)
      (by omega) (by omega) (by omega) (p := vIdx) (by dsimp [vIdx]; omega)
      (by rw [wStartP_succ]; dsimp [vIdx, B]; omega)
      (by rw [hvVal])
      (by rw [hvVal]; have := stripBase_add_bounds (V := V) (C := C) (s := 2 * V + C + 2 + j)
            (off := 0) (by rw [stripCap_eq]; omega); omega)
    have hfu_lt_fv : (f uIdx).val < (f vIdx).val := hf_mono (by simp [Fin.lt_def, uIdx, vIdx])
    have hfu_gt_fv : (textYs φ vars V C)[f vIdx] < (textYs φ vars V C)[f uIdx] :=
      (hf_ord _ _).mp (by rw [huVal, hvVal]; omega)
    -- `textStripYs ... (V + j)` has exact length 6: `[L0-, L0+, L1-, L1+, L2-, L2+]`.
    have hidx_strip : ∀ (k : Fin (textYs φ vars V C).length)
        (hlo : wStartT φ vars V C (V + j) + B ≤ k.val)
        (hhi : k.val < wStartT φ vars V C (V + j + 1)),
        (textYs φ vars V C)[k] =
          (textStripYs φ vars V C (V + j))[k.val - (wStartT φ vars V C (V + j) + B)]'(by
            have := wStartT_succ φ vars V C (V + j); dsimp only [B] at *; omega) := by
      intro k hlo hhi
      have hsplit : List.range K =
          List.range (V + j) ++ [V + j] ++ (List.range (K - (V + j) - 1)).map (V + j + 1 + ·) := by
        have h1 : K = V + j + 1 + (K - (V + j) - 1) := by omega
        conv_lhs => rw [h1, List.range_add, List.range_succ]
      have hpref : (((List.range (V + j)).flatMap fun r =>
          wallYs V C r ++ textStripYs φ vars V C r)).length = wStartT φ vars V C (V + j) := by
        simp [wStartT_eq_sum, List.length_flatMap]
      have hwl := length_wallYs V C (V + j)
      have hlist : textYs φ vars V C =
          ((List.range (V + j)).flatMap fun r => wallYs V C r ++ textStripYs φ vars V C r) ++
            (wallYs V C (V + j) ++ (textStripYs φ vars V C (V + j) ++
              (((List.range (K - (V + j) - 1)).map (V + j + 1 + ·)).flatMap
                  (fun r => wallYs V C r ++ textStripYs φ vars V C r) ++
                wallYs V C K))) := by
        simp only [textYs_eq_append, K, hsplit, List.flatMap_append, List.flatMap_singleton,
          List.append_assoc]
      simp only [Fin.getElem_fin]
      rw [getElem_of_list_eq hlist,
        List.getElem_append_right (by rw [hpref]; dsimp only [B] at hlo; omega),
        List.getElem_append_right (by rw [hpref, hwl]; dsimp only [B] at hlo; omega),
        List.getElem_append_left (by
          rw [hpref, hwl]; have := wStartT_succ φ vars V C (V + j); dsimp only [B] at *; omega)]
      congr 1; rw [hpref, hwl]; dsimp only [B]; omega
    have hTS_eq : textStripYs φ vars V C (V + j) =
        [stripBase V C (2 * V + C + 2 + j) + 2 * V + 1,
         stripBase V C (2 * V + C + 2 + j),
         stripBase V C (2 * V + C + 2 + j) + (2 * V + 2) + 2 * V + 1,
         stripBase V C (2 * V + C + 2 + j) + (2 * V + 2),
         stripBase V C (2 * V + C + 2 + j) + 2 * (2 * V + 2) + 2 * V + 1,
         stripBase V C (2 * V + C + 2 + j) + 2 * (2 * V + 2)] := by
      simp [textStripYs_eq_ite, hnotV, hltVC, List.flatMap_cons, List.flatMap_nil]
    have hlenT6 : (textStripYs φ vars V C (V + j)).length = 6 := by rw [hTS_eq]; rfl
    set d₁ := (f uIdx).val - (wStartT φ vars V C (V + j) + B)
    set d₂ := (f vIdx).val - (wStartT φ vars V C (V + j) + B)
    have hd1 : d₁ < 6 := by have := wStartT_succ φ vars V C (V + j); dsimp only [B] at *; omega
    have hd2 : d₂ < 6 := by have := wStartT_succ φ vars V C (V + j); dsimp only [B] at *; omega
    have hd12 : d₁ < d₂ := by omega
    have heq1 := hidx_strip (f uIdx) hgu.1 hgu.2.1
    have heq2 := hidx_strip (f vIdx) hgv.1 hgv.2.1
    rw [getElem_of_list_eq hTS_eq] at heq1 heq2
    change (textYs φ vars V C)[f uIdx] = _[d₁]'hd1 at heq1
    change (textYs φ vars V C)[f vIdx] = _[d₂]'hd2 at heq2
    -- Only `(d₁, d₂) ∈ {(0, 1), (2, 3), (4, 5)}` satisfy `T[f vIdx] < T[f uIdx]`!
    exact pair_in_six_lanes hd1 hd2 hd12 hfu_gt_fv heq1 heq2

/-- Arithmetic lane matching for Grid-Lock incidence points. -/
private theorem gridLock_match_lane {V C i j j' mv' mj : ℕ} {bi : Bool}
    (hi : i < V) (hmj : mj < 3) (hmv' : mv' = 0 ∨ mv' = 1 ∨ mv' = 2)
    (hlt_hi : stripBase V C (2 * V + C + 2 + j') + mv' * (2 * V + 2) + 2 * i +
        (if bi then 2 else 1) <
      stripBase V C (2 * V + C + 2 + j) + mj * (2 * V + 2) + 2 * V + 1)
    (hlt_lo : stripBase V C (2 * V + C + 2 + j) + mj * (2 * V + 2) <
      stripBase V C (2 * V + C + 2 + j') + mv' * (2 * V + 2) + 2 * i +
        (if bi then 2 else 1)) :
    j' = j ∧ mv' = mj := by
  have h21 : (if bi then 2 else 1) ≤ 2 := by cases bi <;> decide
  have hm2 : mj * (2 * V + 2) ≤ 2 * (2 * V + 2) := Nat.mul_le_mul_right _ (by omega)
  have hoff1 : mv' * (2 * V + 2) + 2 * i + (if bi then 2 else 1) < stripCap V := by
    rcases hmv' with rfl | rfl | rfl <;> rw [stripCap_eq] <;> omega
  have hoff2 : mj * (2 * V + 2) + 2 * V + 1 < stripCap V := by rw [stripCap_eq]; omega
  have hoff3 : mj * (2 * V + 2) < stripCap V := by rw [stripCap_eq]; omega
  have hd1 := (stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + j') hoff1).1
  have hd2 := (stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + j) hoff2).1
  have hd3 := (stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + j) hoff3).1
  have hdiv_le1 : (stripBase V C (2 * V + C + 2 + j') +
      (mv' * (2 * V + 2) + 2 * i + (if bi then 2 else 1))) / stride V C ≤
      (stripBase V C (2 * V + C + 2 + j) + (mj * (2 * V + 2) + 2 * V + 1)) / stride V C :=
    Nat.div_le_div_right (by omega)
  have hdiv_le2 : (stripBase V C (2 * V + C + 2 + j) + mj * (2 * V + 2)) / stride V C ≤
      (stripBase V C (2 * V + C + 2 + j') +
        (mv' * (2 * V + 2) + 2 * i + (if bi then 2 else 1))) / stride V C :=
    Nat.div_le_div_right (by omega)
  rw [hd1, hd2] at hdiv_le1; rw [hd1, hd3] at hdiv_le2
  have hjj : j' = j := by omega
  subst hjj
  refine ⟨rfl, ?_⟩
  by_contra hne_m
  rcases lt_or_gt_of_ne hne_m with hlt_m | hgt_m
  · have : (mv' + 1) * (2 * V + 2) ≤ mj * (2 * V + 2) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  · have : (mj + 1) * (2 * V + 2) ≤ mv' * (2 * V + 2) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega

/-- Reverse direction: `PermContains` implies `φ.Satisfiable`. -/
private theorem satisfiable_of_permContains {φ : CNF ℕ}
    (hne : ∀ c ∈ φ, c ≠ [])
    (hperm : PermContains (rankList (patternYs (distinctVars φ).length φ.length))
      (rankList (textYs φ (distinctVars φ) (distinctVars φ).length φ.length))) :
    φ.Satisfiable := by
  set vars := distinctVars φ
  set V := vars.length
  set C := φ.length
  set K := 2 * V + 2 * C + 2
  set B := wallSize V C
  set M := stride V C
  obtain ⟨f₀, hf₀_mono, hf₀_ord⟩ := hperm
  have hP_len : (rankList (patternYs V C)).length = (patternYs V C).length := length_rankList _
  have hT_len : (rankList (textYs φ vars V C)).length = (textYs φ vars V C).length :=
    length_rankList _
  let f : Fin (patternYs V C).length → Fin (textYs φ vars V C).length :=
    fun i => (f₀ (i.cast hP_len.symm)).cast hT_len
  have hf_mono : StrictMono f := fun i j hij => hf₀_mono hij
  have hf_ord : ∀ i j : Fin (patternYs V C).length,
      (patternYs V C)[i] < (patternYs V C)[j] ↔
      (textYs φ vars V C)[f i] < (textYs φ vars V C)[f j] := by
    intro i j
    have h1 := rankList_lt_iff (ys := patternYs V C) (i := i) (j := j)
    have h2 := rankList_lt_iff (ys := textYs φ vars V C) (i := f i) (j := f j)
    have h3' := hf₀_ord (i.cast hP_len.symm) (j.cast hP_len.symm)
    simp only [Fin.getElem_fin] at h3' ⊢
    rw [← h1, ← h2]
    simpa only [f, Fin.val_cast] using h3'
  have hmonoP : ∀ a b, a ≤ b → wStartP V C a ≤ wStartP V C b := fun _ _ h =>
    wStartP_mono (V := V) (C := C) h
  have hPL := length_patternYs V C
  have hvar_choice := gridLock_varChoice hf_mono hf_ord
  have hclause_choice := gridLock_clauseChoice hf_mono hf_ord
  -- Assemble the satisfying assignment `σ`!
  classical
  let bVal : ℕ → Bool := fun i => if h : i < V then (hvar_choice i h).choose else false
  let mVal : ℕ → ℕ := fun j => if h : j < C then (hclause_choice j h).choose else 0
  let σ : ℕ → Bool := fun v => if v ∈ vars then bVal (vars.idxOf v) else false
  refine ⟨σ, ?_⟩
  simp only [CNF.eval, List.all_eq_true]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  have hjC : j < C := hj
  have hm_lt : mVal j < 3 := by
    simp only [mVal, hjC, ↓reduceDIte]; exact (hclause_choice j hjC).choose_spec.1
  let lit := litAt (φ.getD j []) (mVal j)
  have hlit_mem : lit ∈ φ[j] := by
    change litAt (φ.getD j []) (mVal j) ∈ φ[j]
    rw [List.getD_eq_getElem _ _ hj]
    exact litAt_mem (hne φ[j] hc) (mVal j)
  have hlit_var : lit.1 ∈ vars :=
    mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[j], hc, ⟨lit.2, hlit_mem⟩⟩)
  set i := vars.idxOf lit.1
  have hi : i < V := List.idxOf_lt_length_iff.mpr hlit_var
  -- Use `p_{i, j}` in cell `(i, c_j)` to prove `clauseAllowed φ vars i j (mVal j) (bVal i) = true`!
  have hallow : clauseAllowed φ vars i j (mVal j) (bVal i) = true := by
    have hspecV := (hvar_choice i hi).choose_spec
    have hspecC := (hclause_choice j hjC).choose_spec.2
    have hbi : (hvar_choice i hi).choose = bVal i := by simp [bVal, hi]
    have hmj : (hclause_choice j hjC).choose = mVal j := by simp [mVal, hjC]
    rw [hbi] at hspecV; rw [hmj] at hspecC
    have hlenP_i : (patternStripYs V C i).length = C + 2 := by simp [patternStripYs_eq_ite, hi]
    let pIdx : Fin (patternYs V C).length := ⟨wStartP V C i + B + 1 + j, by
      have := hmonoP (i + 1) K (by dsimp only [K]; omega)
      have := wStartP_succ V C i; dsimp only [K, B] at *; omega⟩
    have hpVal : (patternYs V C)[pIdx] = stripBase V C (2 * V + C + 2 + j) + 2 * i + 1 := by
      have h1 := getElem_patternYs_strip (V := V) (C := C) (t := i) (k := j + 1)
        (by omega) (by omega)
      have hsub : (patternStripYs V C i)[j + 1]'(by omega) =
          stripBase V C (2 * V + C + 2 + j) + 2 * i + 1 := by
        simp only [patternStripYs_eq_ite]
        simp only [hi, ↓reduceIte, List.singleton_append]
        rw [List.getElem_append_left (by simp [List.length_cons, hjC]),
          List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      have hidx : pIdx.val = wStartP V C i + wallSize V C + (j + 1) := by
        dsimp only [pIdx, B]; omega
      have hcong : (patternYs V C)[pIdx.val]'pIdx.isLt =
          (patternYs V C)[wStartP V C i + wallSize V C + (j + 1)]'(by
            have := hmonoP (i + 1) K (by dsimp only [K]; omega)
            have := wStartP_succ V C i; dsimp only [K, B] at *; omega) :=
        getElem_of_idx_eq hidx pIdx.isLt
      simp only [Fin.getElem_fin]
      exact hcong.trans (h1.trans hsub)
    have hmem_inc := hspecV.2.2 pIdx (by simp only [pIdx, B, Fin.lt_def]; omega)
      (by simp only [pIdx, B, Fin.lt_def]; omega)
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hmem_inc
    obtain ⟨j', hj', mv', hmv', hmem'⟩ := hmem_inc
    by_cases hal : clauseAllowed φ vars i j' mv' (bVal i) = true
    · simp only [hal, ↓reduceIte, List.mem_singleton] at hmem'
      -- Match `y`-values against `v_j` and `u_j`!
      let uIdx : Fin (patternYs V C).length := ⟨wStartP V C (V + j) + B, by
        have := hmonoP (V + j + 1) K (by dsimp only [K]; omega)
        have := wStartP_succ V C (V + j)
        have hlen : (patternStripYs V C (V + j)).length = 2 := by
          simp [patternStripYs_eq_ite, show ¬(V + j < V) by omega, show V + j < V + C by omega]
        dsimp only [K, B] at *; omega⟩
      let vIdx : Fin (patternYs V C).length := ⟨wStartP V C (V + j) + B + 1, by
        have := hmonoP (V + j + 1) K (by dsimp only [K]; omega)
        have := wStartP_succ V C (V + j)
        have hlen : (patternStripYs V C (V + j)).length = 2 := by
          simp [patternStripYs_eq_ite, show ¬(V + j < V) by omega, show V + j < V + C by omega]
        dsimp only [K, B] at *; omega⟩
      have huVal : (patternYs V C)[uIdx] = stripBase V C (2 * V + C + 2 + j) + 2 * V + 1 := by
        have := getElem_patternYs_strip (V := V) (C := C) (t := V + j) (k := 0)
          (by omega) (by simp [patternStripYs_eq_ite, show ¬(V + j < V) by omega, show V + j < V +
            C by omega])
        simpa [uIdx, B, patternStripYs_eq_ite, show ¬(V + j < V) by omega,
          show V + j < V + C by omega] using this
      have hvVal : (patternYs V C)[vIdx] = stripBase V C (2 * V + C + 2 + j) := by
        have := getElem_patternYs_strip (V := V) (C := C) (t := V + j) (k := 1)
          (by omega) (by simp [patternStripYs_eq_ite, show ¬(V + j < V) by omega, show V + j < V +
            C by omega])
        simpa [vIdx, B, patternStripYs_eq_ite, show ¬(V + j < V) by omega,
          show V + j < V + C by omega] using this
      have hlt_hi : (textYs φ vars V C)[f pIdx] < (textYs φ vars V C)[f uIdx] :=
        (hf_ord _ _).mp (by rw [hpVal, huVal]; omega)
      have hlt_lo : (textYs φ vars V C)[f vIdx] < (textYs φ vars V C)[f pIdx] :=
        (hf_ord _ _).mp (by rw [hpVal, hvVal]; omega)
      rw [hmem', hspecC.1] at hlt_hi
      rw [hmem', hspecC.2] at hlt_lo
      obtain ⟨hjj, hmv_eq⟩ := gridLock_match_lane hi hm_lt hmv' hlt_hi hlt_lo
      rw [hjj, hmv_eq] at hal
      exact hal
    · simp only [hal, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hmem'
  -- Deduce `lit.eval σ = true` from `hallow`!
  simp only [Clause.eval, List.any_eq_true]
  refine ⟨lit, hlit_mem, ?_⟩
  rw [clauseAllowed_eq_not] at hallow
  change !(decide (vars.idxOf lit.1 = i) && decide (lit.2 = !bVal i)) = true at hallow
  simp only [i, decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at hallow
  simp only [Literal.eval, beq_iff_eq, σ, hlit_var, ↓reduceIte]
  cases h1 : bVal (vars.idxOf lit.1) <;> cases h2 : lit.2 <;> simp_all

/-- Correctness of the 2D Grid-Lock reduction `threeSATToPermPattern`. -/
theorem mem_permutationPatternMatching_threeSATToPermPattern_iff (φ : CNF ℕ) :
    threeSATToPermPattern φ ∈ PermutationPatternMatching ↔ φ ∈ ThreeSAT := by
  rw [threeSATToPermPattern_eq_ite]
  by_cases hbad : ((!(φ.all fun c => decide (c.length ≤ 3)) || φ.any List.isEmpty) = true)
  · simp only [hbad, ↓reduceIte]
    constructor
    · rintro ⟨_, _, f, hf, hord⟩
      have h10 := (hord ⟨1, by decide⟩ ⟨0, by decide⟩).mp (by decide)
      have hlt := hf (show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide)
      have hf0 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val := hlt
      have hf1 : (f ⟨1, by decide⟩).val < 2 := (f ⟨1, by decide⟩).isLt
      have h0eq : f ⟨0, by decide⟩ = ⟨0, by decide⟩ := Fin.ext (by dsimp only at *; omega)
      have h1eq : f ⟨1, by decide⟩ = ⟨1, by decide⟩ := Fin.ext (by dsimp only at *; omega)
      simp only [h0eq, h1eq] at h10
      simp at h10
    · intro ⟨h3, ⟨σ, hσ⟩⟩
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq,
        List.any_eq_true, List.isEmpty_iff] at hbad
      rcases hbad with ⟨c, hc, hlen⟩ | ⟨c, hc, rfl⟩
      · exact absurd (h3 c hc) hlen
      · simp only [CNF.eval, List.all_eq_true] at hσ
        have := hσ [] hc; simp [Clause.eval] at this
  · simp only [hbad]
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, not_or, not_not,
      List.all_eq_true, decide_eq_true_eq, List.any_eq_true, List.isEmpty_iff,
      not_exists, not_and] at hbad
    obtain ⟨h3, hne⟩ := hbad
    by_cases hemp : φ.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hnil : φ = [] := List.isEmpty_iff.mp hemp
      subst hnil
      refine ⟨fun _ => ⟨fun _ h => by simp at h, ⟨fun _ => false, by simp [CNF.eval]⟩⟩,
        fun _ => ⟨by simp [isPermList_iff], by simp [isPermList_iff], ⟨fun i => i, fun _ _ h => h,
          fun _ _ => Iff.rfl⟩⟩⟩
    · simp only [hemp]
      set vars := distinctVars φ
      set V := vars.length
      set C := φ.length
      constructor
      · rintro ⟨_, _, hpc⟩
        exact ⟨h3, satisfiable_of_permContains hne hpc⟩
      · rintro ⟨_, hsat⟩
        exact ⟨isPermList_rankList (nodup_patternYs V C),
          isPermList_rankList (nodup_textYs φ vars V C),
          permContains_of_satisfiable h3 hne hsat⟩

/-! #### Polynomial-time computability of `threeSATToPermPattern` -/

@[fun_prop]
private theorem computableInPolyTime_distinctVars :
    ComputableInPolyTime distinctVars encCNF (encList encNat) := by
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars) encCNF (encList encNat) :=
    CNF.computableInPolyTime_vars encNat
  have hfn : distinctVars = fun φ =>
      selectDistinct φ.vars (List.replicate φ.vars.length true) :=
    funext distinctVars_eq_selectDistinct
  rw [hfn]
  have hrep : ComputableInPolyTime (fun φ : CNF ℕ => List.replicate φ.vars.length true)
      encCNF encBits :=
    (of_eq (f := fun n => List.replicate n true) (encIn := encUnary) (encOut := encBits)
      fun _ => rfl).comp ((length_list encNat).comp hvars)
  exact (computableInPolyTime_selectDistinct encNat).comp (hvars.prod hrep)

@[fun_prop]
private theorem computableInPolyTime_clauseAllowed :
    ComputableInPolyTime
      (fun q : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ × Bool =>
        clauseAllowed q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
        (encPair encUnary encBool)) encBool := by
  simp only [clauseAllowed_eq_not, litAt_eq_getD]
  have hclause : ComputableInPolyTime
      (fun q : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ × Bool => q.1.1.1.1.getD q.1.2 [])
      (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
        (encPair encUnary encBool)) (encList (encPair encNat encBool)) := by
    change ComputableInPolyTime _
      (encPair (encPair (encPair (encPair (encList (encList (encPair encNat encBool)))
        (encList encNat)) encUnary) encUnary) (encPair encUnary encBool))
      (encList (encPair encNat encBool))
    fun_prop
  have hlit : ComputableInPolyTime
      (fun q : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ × Bool =>
        (q.1.1.1.1.getD q.1.2 []).getD q.2.1 ((q.1.1.1.1.getD q.1.2 []).headD (0, false)))
      (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
        (encPair encUnary encBool)) (encPair encNat encBool) := by
    have hhead : ComputableInPolyTime
        (fun q : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ × Bool =>
          (q.1.1.1.1.getD q.1.2 []).headD (0, false))
        (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
          (encPair encUnary encBool)) (encPair encNat encBool) :=
      (headD (0, false)).comp hclause
    exact (optionGetDWithInput (getElem? hclause ((fst _ _).comp (snd _ _))) hhead).of_enc_eq
      fun _ => by simp [List.getD_eq_getElem?_getD]
  have hidx : ComputableInPolyTime
      (fun q : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ × Bool =>
        q.1.1.1.2.idxOf ((q.1.1.1.1.getD q.1.2 []).getD q.2.1
          ((q.1.1.1.1.getD q.1.2 []).headD (0, false))).1)
      (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
        (encPair encUnary encBool)) encUnary := by
    have hv : ComputableInPolyTime
        (fun q : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ × Bool =>
          ((q.1.1.1.1.getD q.1.2 []).getD q.2.1
            ((q.1.1.1.1.getD q.1.2 []).headD (0, false))).1)
        (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
          (encPair encUnary encBool)) encNat :=
      (fst encNat encBool).comp hlit
    have hlist : ComputableInPolyTime
        (fun q : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ × Bool => q.1.1.1.2)
        (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
          (encPair encUnary encBool)) (encList encNat) :=
      (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    exact idxOfWithInput hlist hv
  have h1 : ComputableInPolyTime
      (fun q : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ × Bool =>
        decide (q.1.1.1.2.idxOf ((q.1.1.1.1.getD q.1.2 []).getD q.2.1
          ((q.1.1.1.1.getD q.1.2 []).headD (0, false))).1 = q.1.1.2))
      (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
        (encPair encUnary encBool)) encBool :=
    (unary_beq hidx ((snd _ _).comp ((fst _ _).comp (fst _ _)))).of_enc_eq
      fun _ => by simp [beq_eq_decide]
  have h2 : ComputableInPolyTime
      (fun q : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ × Bool =>
        decide (((q.1.1.1.1.getD q.1.2 []).getD q.2.1
          ((q.1.1.1.1.getD q.1.2 []).headD (0, false))).2 = !q.2.2))
      (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
        (encPair encUnary encBool)) encBool :=
    (((snd encNat encBool).comp hlit).beq
      (bool_not.comp ((snd _ _).comp (snd _ _)))).of_enc_eq fun _ => by simp [beq_eq_decide]
  exact bool_not.comp (bool_and' h1 h2)

private theorem computableInPolyTime_wallSize :
    ComputableInPolyTime (fun p : ℕ × ℕ => wallSize p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  simp only [wallSize_eq]
  fun_prop

private theorem computableInPolyTime_stride :
    ComputableInPolyTime (fun p : ℕ × ℕ => stride p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  simp only [stride_eq, stripCap_eq]
  exact unary_add' computableInPolyTime_wallSize (by fun_prop)

private theorem computableInPolyTime_stripBase :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stripBase p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  simp only [stripBase_eq]
  exact unary_add'
    (unary_mul' (snd _ _) (computableInPolyTime_stride.comp' (fst _ _)))
    (computableInPolyTime_wallSize.comp' (fst _ _))

@[fun_prop]
private theorem computableInPolyTime_wallYs :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => wallYs p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encNat) := by
  simp only [wallYs_eq_map]
  have hrange : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => List.range (wallSize p.1.1 p.1.2))
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) :=
    range.comp' (computableInPolyTime_wallSize.comp' (fst _ _))
  have hval : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 * stride q.1.1.1 q.1.1.2 + q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
    unary_to_binary.comp' (unary_add'
      (unary_mul' ((snd _ _).comp' (fst _ _))
        (computableInPolyTime_stride.comp' ((fst _ _).comp' (fst _ _))))
      (snd _ _))
  exact mapWithInput hrange hval

private theorem computableInPolyTime_patternStripYs :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => patternStripYs p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encNat) := by
  simp only [patternStripYs_eq_ite]
  let E := encPair (encPair encUnary encUnary) encUnary
  have hV : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) E encUnary :=
    (fst _ _).comp' (fst _ _)
  have hC : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) E encUnary :=
    (snd _ _).comp' (fst _ _)
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) E encUnary := snd _ _
  have hlt1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (p.2 < p.1.1)) E encBool :=
    unary_lt' ht hV
  have hlt2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (p.2 < p.1.1 + p.1.2))
      E encBool :=
    unary_lt' ht (unary_add' hV hC)
  have hbaseV : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => stripBase p.1.1 p.1.2 (p.1.1 + p.1.2 + 2 + p.2)) E encUnary := by
    have h := computableInPolyTime_stripBase.comp'
      ((fst _ _).prod (unary_add' (unary_add' (unary_add' hV hC) (const 2)) ht))
    convert h using 1
  have hb1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        [stripBase p.1.1 p.1.2 (p.1.1 + p.1.2 + 2 + p.2) + 1] ++
        ((List.range p.1.2).map fun j =>
          stripBase p.1.1 p.1.2 (2 * p.1.1 + p.1.2 + 2 + j) + 2 * p.2 + 1) ++
        [stripBase p.1.1 p.1.2 (p.1.1 + p.1.2 + 2 + p.2)])
      E (encList encNat) := by
    have hhead : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => [stripBase p.1.1 p.1.2 (p.1.1 + p.1.2 + 2 + p.2) + 1])
        E (encList encNat) :=
      (unary_to_binary.comp' (unary_add' hbaseV (const 1))).cons' (const [])
    have hlast : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => [stripBase p.1.1 p.1.2 (p.1.1 + p.1.2 + 2 + p.2)])
        E (encList encNat) :=
      (unary_to_binary.comp' hbaseV).cons' (const [])
    have hmid : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ =>
          (List.range p.1.2).map fun j =>
            stripBase p.1.1 p.1.2 (2 * p.1.1 + p.1.2 + 2 + j) + 2 * p.2 + 1)
        E (encList encNat) := by
      have hV' := hV.comp' (fst E encUnary)
      have hC' := hC.comp' (fst E encUnary)
      have ht' := ht.comp' (fst E encUnary)
      have hj' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2)
          (encPair E encUnary) encUnary := snd _ _
      have hsb : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
            stripBase q.1.1.1 q.1.1.2 (2 * q.1.1.1 + q.1.1.2 + 2 + q.2))
          (encPair E encUnary) encUnary := by
        have h := computableInPolyTime_stripBase.comp'
          (((fst _ _).comp' (fst _ _)).prod
            (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hV') hC') (const 2)) hj'))
        convert h using 1
      exact mapWithInput (range.comp' hC)
        (unary_to_binary.comp' (unary_add' (unary_add' hsb (unary_mul' (const 2) ht')) (const 1)))
    exact (hhead.listAppend' hmid).listAppend' hlast
  have hb2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        [stripBase p.1.1 p.1.2 (2 * p.1.1 + p.1.2 + 2 + (p.2 - p.1.1)) + 2 * p.1.1 + 1,
         stripBase p.1.1 p.1.2 (2 * p.1.1 + p.1.2 + 2 + (p.2 - p.1.1))])
      E (encList encNat) := by
    have hsb2 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => stripBase p.1.1 p.1.2 (2 * p.1.1 + p.1.2 + 2 + (p.2 - p.1.1)))
        E encUnary := by
      have h := computableInPolyTime_stripBase.comp'
        ((fst _ _).prod
          (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hV) hC) (const 2))
            (unary_sub' ht hV)))
      convert h using 1
    exact (unary_to_binary.comp' (unary_add' (unary_add' hsb2 (unary_mul' (const 2) hV))
      (const 1))).cons' ((unary_to_binary.comp' hsb2).cons' (const []))
  exact (hlt1.ite hb1 (hlt2.ite hb2 (const []))).of_enc_eq fun p =>
    congrArg (encList encNat) (by simp only [decide_eq_true_eq])

private theorem computableInPolyTime_textStripYs :
    ComputableInPolyTime
      (fun p : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
        textStripYs p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary)
      (encList encNat) := by
  simp only [textStripYs_eq_ite]
  let E := encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary
  let T := (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ
  have hφ : ComputableInPolyTime (fun p : T => p.1.1.1.1) E encCNF :=
    (fst _ _).comp' ((fst _ _).comp' ((fst _ _).comp' (fst _ _)))
  have hvars : ComputableInPolyTime (fun p : T => p.1.1.1.2) E (encList encNat) :=
    (snd _ _).comp' ((fst _ _).comp' ((fst _ _).comp' (fst _ _)))
  have hV : ComputableInPolyTime (fun p : T => p.1.1.2) E encUnary :=
    (snd _ _).comp' ((fst _ _).comp' (fst _ _))
  have hC : ComputableInPolyTime (fun p : T => p.1.2) E encUnary :=
    (snd _ _).comp' (fst _ _)
  have ht : ComputableInPolyTime (fun p : T => p.2) E encUnary := snd _ _
  have hVC : ComputableInPolyTime (fun p : T => (p.1.1.2, p.1.2)) E (encPair encUnary encUnary) :=
    hV.prod hC
  have hlt1 : ComputableInPolyTime (fun p : T => decide (p.2 < p.1.1.2)) E encBool :=
    unary_lt' ht hV
  have hlt2 : ComputableInPolyTime (fun p : T => decide (p.2 < p.1.1.2 + p.1.2)) E encBool :=
    unary_lt' ht (unary_add' hV hC)
  have hbaseV : ComputableInPolyTime
      (fun p : T => stripBase p.1.1.2 p.1.2 (p.1.1.2 + p.1.2 + 2 + p.2)) E encUnary := by
    have h := computableInPolyTime_stripBase.comp'
      (hVC.prod (unary_add' (unary_add' (unary_add' hV hC) (const 2)) ht))
    convert h using 1
  have hmid : ∀ b : Bool,
      ComputableInPolyTime
        (fun p : T =>
          (List.range p.1.2).flatMap fun j =>
            [0, 1, 2].flatMap fun m =>
              if clauseAllowed p.1.1.1.1 p.1.1.1.2 p.2 j m b then
                [stripBase p.1.1.2 p.1.2 (2 * p.1.1.2 + p.1.2 + 2 + j) +
                  m * (2 * p.1.1.2 + 2) + 2 * p.2 + (if b then 2 else 1)]
              else []) E (encList encNat) := by
    intro b
    refine flatMapWithInput (range.comp' hC) ?_
    refine flatMapConst [0, 1, 2] fun m _ => ?_
    have hφ' := hφ.comp' (fst E encUnary)
    have hvars' := hvars.comp' (fst E encUnary)
    have hV' := hV.comp' (fst E encUnary)
    have hC' := hC.comp' (fst E encUnary)
    have ht' := ht.comp' (fst E encUnary)
    have hVC' := hVC.comp' (fst E encUnary)
    have hj' : ComputableInPolyTime (fun q : T × ℕ => q.2) (encPair E encUnary) encUnary :=
      snd _ _
    have hca : ComputableInPolyTime
        (fun q : T × ℕ => clauseAllowed q.1.1.1.1.1 q.1.1.1.1.2 q.1.2 q.2 m b)
        (encPair E encUnary) encBool := by
      have h := computableInPolyTime_clauseAllowed.comp'
        (((((hφ'.prod hvars').prod ht').prod hj').prod ((const m).prod (const b))))
      convert h using 1
    have hsb : ComputableInPolyTime
        (fun q : T × ℕ => stripBase q.1.1.1.2 q.1.1.2 (2 * q.1.1.1.2 + q.1.1.2 + 2 + q.2))
        (encPair E encUnary) encUnary := by
      have h := computableInPolyTime_stripBase.comp'
        (hVC'.prod
          (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hV') hC') (const 2)) hj'))
      convert h using 1
    have hval : ComputableInPolyTime
        (fun q : T × ℕ =>
          stripBase q.1.1.1.2 q.1.1.2 (2 * q.1.1.1.2 + q.1.1.2 + 2 + q.2) +
            m * (2 * q.1.1.1.2 + 2) + 2 * q.1.2 + (if b then 2 else 1))
        (encPair E encUnary) encNat :=
      unary_to_binary.comp'
        (unary_add'
          (unary_add'
            (unary_add' hsb
              (unary_mul' (const m) (unary_add' (unary_mul' (const 2) hV') (const 2))))
            (unary_mul' (const 2) ht'))
          (const (if b then 2 else 1)))
    exact hca.ite (hval.cons' (const [])) (const [])
  have hb1 : ComputableInPolyTime
      (fun p : T =>
        [stripBase p.1.1.2 p.1.2 (p.1.1.2 + p.1.2 + 2 + p.2) + 1] ++
        ((List.range p.1.2).flatMap fun j =>
          [0, 1, 2].flatMap fun m =>
            if clauseAllowed p.1.1.1.1 p.1.1.1.2 p.2 j m false then
              [stripBase p.1.1.2 p.1.2 (2 * p.1.1.2 + p.1.2 + 2 + j) +
                m * (2 * p.1.1.2 + 2) + 2 * p.2 + 1]
            else []) ++
        [stripBase p.1.1.2 p.1.2 (p.1.1.2 + p.1.2 + 2 + p.2)] ++
        [stripBase p.1.1.2 p.1.2 (p.1.1.2 + p.1.2 + 2 + p.2) + 3] ++
        ((List.range p.1.2).flatMap fun j =>
          [0, 1, 2].flatMap fun m =>
            if clauseAllowed p.1.1.1.1 p.1.1.1.2 p.2 j m true then
              [stripBase p.1.1.2 p.1.2 (2 * p.1.1.2 + p.1.2 + 2 + j) +
                m * (2 * p.1.1.2 + 2) + 2 * p.2 + 2]
            else []) ++
        [stripBase p.1.1.2 p.1.2 (p.1.1.2 + p.1.2 + 2 + p.2) + 2])
      E (encList encNat) := by
    have hs1 : ComputableInPolyTime
        (fun p : T => [stripBase p.1.1.2 p.1.2 (p.1.1.2 + p.1.2 + 2 + p.2) + 1])
        E (encList encNat) :=
      (unary_to_binary.comp' (unary_add' hbaseV (const 1))).cons' (const [])
    have hs0 : ComputableInPolyTime
        (fun p : T => [stripBase p.1.1.2 p.1.2 (p.1.1.2 + p.1.2 + 2 + p.2)])
        E (encList encNat) :=
      (unary_to_binary.comp' hbaseV).cons' (const [])
    have hs3 : ComputableInPolyTime
        (fun p : T => [stripBase p.1.1.2 p.1.2 (p.1.1.2 + p.1.2 + 2 + p.2) + 3])
        E (encList encNat) :=
      (unary_to_binary.comp' (unary_add' hbaseV (const 3))).cons' (const [])
    have hs2 : ComputableInPolyTime
        (fun p : T => [stripBase p.1.1.2 p.1.2 (p.1.1.2 + p.1.2 + 2 + p.2) + 2])
        E (encList encNat) :=
      (unary_to_binary.comp' (unary_add' hbaseV (const 2))).cons' (const [])
    exact (((((hs1.listAppend' (hmid false)).listAppend' hs0).listAppend' hs3).listAppend'
      (hmid true)).listAppend' hs2)
  have hb2 : ComputableInPolyTime
      (fun p : T =>
        [0, 1, 2].flatMap fun m =>
          [stripBase p.1.1.2 p.1.2 (2 * p.1.1.2 + p.1.2 + 2 + (p.2 - p.1.1.2)) +
            m * (2 * p.1.1.2 + 2) + 2 * p.1.1.2 + 1,
           stripBase p.1.1.2 p.1.2 (2 * p.1.1.2 + p.1.2 + 2 + (p.2 - p.1.1.2)) +
            m * (2 * p.1.1.2 + 2)]) E (encList encNat) := by
    have hsb2 : ComputableInPolyTime
        (fun p : T => stripBase p.1.1.2 p.1.2 (2 * p.1.1.2 + p.1.2 + 2 + (p.2 - p.1.1.2)))
        E encUnary := by
      have h := computableInPolyTime_stripBase.comp'
        (hVC.prod
          (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hV) hC) (const 2))
            (unary_sub' ht hV)))
      convert h using 1
    refine flatMapConst [0, 1, 2] fun m _ => ?_
    have hmterm : ComputableInPolyTime
        (fun p : T => stripBase p.1.1.2 p.1.2 (2 * p.1.1.2 + p.1.2 + 2 + (p.2 - p.1.1.2)) +
          m * (2 * p.1.1.2 + 2)) E encUnary :=
      unary_add' hsb2 (unary_mul' (const m) (unary_add' (unary_mul' (const 2) hV) (const 2)))
    exact (unary_to_binary.comp' (unary_add' (unary_add' hmterm (unary_mul' (const 2) hV))
      (const 1))).cons' ((unary_to_binary.comp' hmterm).cons' (const []))
  exact (hlt1.ite hb1 (hlt2.ite hb2 (const []))).of_enc_eq fun p =>
    congrArg (encList encNat) (by simp only [decide_eq_true_eq])

/-- `threeSATToPermPattern` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATToPermPattern :
    ComputableInPolyTime threeSATToPermPattern encCNF encPermPatternInstance := by
  have hfn : threeSATToPermPattern = fun φ =>
      if !(φ.all fun c => decide (c.length ≤ 3)) || φ.any List.isEmpty then ⟨[1, 0], [0, 1]⟩
      else if φ.isEmpty then ⟨[0], [0]⟩
      else ⟨rankList (patternYs (distinctVars φ).length φ.length),
        rankList (textYs φ (distinctVars φ) (distinctVars φ).length φ.length)⟩ :=
    funext threeSATToPermPattern_eq_ite
  rw [hfn]
  have hbad : ComputableInPolyTime
      (fun φ : CNF ℕ => !(φ.all fun c => decide (c.length ≤ 3)) || φ.any List.isEmpty)
      encCNF encBool := by
    have h1 : ComputableInPolyTime (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3))
        encCNF encBool := by
      have hlen : ComputableInPolyTime
          (fun p : CNF ℕ × Clause ℕ => decide (p.2.length ≤ 3))
          (encPair encCNF (encList (encPair encNat encBool))) encBool :=
        unary_le' ((length_list _).comp' (snd _ _)) (const 3)
      exact allWithInput (by unfold encCNF; exact id') hlen
    have h2 : ComputableInPolyTime (fun φ : CNF ℕ => φ.any List.isEmpty) encCNF encBool := by
      unfold encCNF; fun_prop
    exact bool_or' (bool_not.comp' h1) h2
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool := by
    unfold encCNF; fun_prop
  have hpat : ComputableInPolyTime
      (fun φ : CNF ℕ => rankList (patternYs (distinctVars φ).length φ.length))
      encCNF (encList encNat) := by
    have hVC : ComputableInPolyTime (fun φ : CNF ℕ => ((distinctVars φ).length, φ.length))
        encCNF (encPair encUnary encUnary) :=
      ((length_list encNat).comp' computableInPolyTime_distinctVars).prod
        ((length_list _).comp' (by unfold encCNF; exact id'))
    have hpYs : ComputableInPolyTime (fun p : ℕ × ℕ => patternYs p.1 p.2)
        (encPair encUnary encUnary) (encList encNat) := by
      simp only [patternYs_eq_append]
      have hK : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1 + 2 * p.2 + 2)
          (encPair encUnary encUnary) encUnary :=
        unary_add'
          (unary_add' (unary_mul' (const 2) (fst _ _)) (unary_mul' (const 2) (snd _ _)))
          (const 2)
      have hfm : ComputableInPolyTime
          (fun p : ℕ × ℕ => (List.range (2 * p.1 + 2 * p.2 + 2)).flatMap fun t =>
            wallYs p.1 p.2 t ++ patternStripYs p.1 p.2 t)
          (encPair encUnary encUnary) (encList encNat) :=
        flatMapWithInput (range.comp' hK)
          (computableInPolyTime_wallYs.listAppend' computableInPolyTime_patternStripYs)
      have htail : ComputableInPolyTime
          (fun p : ℕ × ℕ => wallYs p.1 p.2 (2 * p.1 + 2 * p.2 + 2))
          (encPair encUnary encUnary) (encList encNat) := by
        have h := computableInPolyTime_wallYs.comp' (id'.prod hK)
        convert h using 1
      exact hfm.listAppend' htail
    have hpatYs : ComputableInPolyTime
        (fun φ : CNF ℕ => patternYs (distinctVars φ).length φ.length)
        encCNF (encList encNat) := by
      have h := hpYs.comp' hVC
      convert h using 1
    exact computableInPolyTime_rankList.comp' hpatYs
  have htxt : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        rankList (textYs φ (distinctVars φ) (distinctVars φ).length φ.length))
      encCNF (encList encNat) := by
    have hbase : ComputableInPolyTime
        (fun φ : CNF ℕ => (((φ, distinctVars φ), (distinctVars φ).length), φ.length))
        encCNF (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) :=
      ((id'.prod computableInPolyTime_distinctVars).prod
        ((length_list encNat).comp' computableInPolyTime_distinctVars)).prod
        ((length_list _).comp' (by unfold encCNF; exact id'))
    have htYs : ComputableInPolyTime
        (fun q : ((CNF ℕ × List ℕ) × ℕ) × ℕ => textYs q.1.1.1 q.1.1.2 q.1.2 q.2)
        (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
        (encList encNat) := by
      simp only [textYs_eq_append]
      let E4 := encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary
      have hV4 : ComputableInPolyTime (fun q : ((CNF ℕ × List ℕ) × ℕ) × ℕ => q.1.2) E4 encUnary :=
        (snd _ _).comp' (fst _ _)
      have hC4 : ComputableInPolyTime (fun q : ((CNF ℕ × List ℕ) × ℕ) × ℕ => q.2) E4 encUnary :=
        snd _ _
      have hK4 : ComputableInPolyTime
          (fun q : ((CNF ℕ × List ℕ) × ℕ) × ℕ => 2 * q.1.2 + 2 * q.2 + 2) E4 encUnary :=
        unary_add' (unary_add' (unary_mul' (const 2) hV4) (unary_mul' (const 2) hC4)) (const 2)
      have hwall5 : ComputableInPolyTime
          (fun p : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × ℕ => wallYs p.1.1.2 p.1.2 p.2)
          (encPair E4 encUnary) (encList encNat) := by
        have h := computableInPolyTime_wallYs.comp'
          (((hV4.prod hC4).comp' (fst _ _)).prod (snd _ _))
        convert h using 1
      have hfm : ComputableInPolyTime
          (fun q : ((CNF ℕ × List ℕ) × ℕ) × ℕ =>
            (List.range (2 * q.1.2 + 2 * q.2 + 2)).flatMap fun t =>
              wallYs q.1.2 q.2 t ++ textStripYs q.1.1.1 q.1.1.2 q.1.2 q.2 t)
          E4 (encList encNat) :=
        flatMapWithInput (range.comp' hK4) (hwall5.listAppend' computableInPolyTime_textStripYs)
      have htail : ComputableInPolyTime
          (fun q : ((CNF ℕ × List ℕ) × ℕ) × ℕ => wallYs q.1.2 q.2 (2 * q.1.2 + 2 * q.2 + 2))
          E4 (encList encNat) := by
        have h := computableInPolyTime_wallYs.comp' ((hV4.prod hC4).prod hK4)
        convert h using 1
      exact hfm.listAppend' htail
    have htxtYs : ComputableInPolyTime
        (fun φ : CNF ℕ => textYs φ (distinctVars φ) (distinctVars φ).length φ.length)
        encCNF (encList encNat) := by
      have h := htYs.comp' hbase
      convert h using 1
    exact computableInPolyTime_rankList.comp' htxtYs
  exact hbad.ite (const (⟨[1, 0], [0, 1]⟩ : PermPatternInstance))
    (hemp.ite (const (⟨[0], [0]⟩ : PermPatternInstance))
      (encPermPatternInstance_mk_polyTime hpat htxt))

end GridLock

/-- `ThreeSAT` reduces in polynomial time to `PermutationPatternMatching`. -/
theorem polyTimeReducible_ThreeSAT_PermutationPatternMatching :
    PolyTimeReducible encCNF encPermPatternInstance ThreeSAT PermutationPatternMatching :=
  ⟨GridLock.threeSATToPermPattern, GridLock.computableInPolyTime_threeSATToPermPattern,
    fun φ => (GridLock.mem_permutationPatternMatching_threeSATToPermPattern_iff φ).symm⟩

/-- `PermutationPatternMatching` is `NP`-hard. -/
theorem permutationPatternMatching_npHard :
    NPHard encPermPatternInstance PermutationPatternMatching :=
  ThreeSAT_npHard.trans polyTimeReducible_ThreeSAT_PermutationPatternMatching

/-- **Bose–Buss–Lubiw (1993/1998)**: `PermutationPatternMatching` is `NP`-complete. -/
theorem permutationPatternMatching_npComplete :
    NPComplete encPermPatternInstance PermutationPatternMatching :=
  ⟨permutationPatternMatching_mem_NP, permutationPatternMatching_npHard⟩

end Papers.arxiv_2511_23093
