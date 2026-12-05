module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert Fokkink, Gandhar Joshi,
   "Anti-recurrence sequences", arXiv:2506.13337, https://arxiv.org/abs/2506.13337. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.PeriodDoubling
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2506_13337.Construction
public import Papers.arxiv_2506_13337.Defs
public import TauCeti.Computability.AutomaticSequence
public import TauCeti.Computability.DFAO

import PaperLib.Computability.AutomaticSequence.UniformMorphism
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.ReadingDirection

/-!
# Explicit DFAOs and Automaticity for Small Linear Forms

This module formalizes the explicit automatic characterizations, Kimberling bounds, and block
structure for the small-dimension anti-recurrence sequences in Sections 1, 2, and 4 of Robbert
Fokkink and Gandhar Joshi, *Anti-recurrence sequences* (`arXiv:2506.13337`, lines 142–167,
352–667, and 949–971).

All sequences follow the paper's 0-based automatic-sequence indexing convention: `antiRecSeq a n`
corresponds to $A_{n+1}$, and `BSubseq 2 (nonAntiRecSeq a) j n` corresponds to $B_{n+1}^{j+1}$.
All results are proved under standard Lean axioms.

## Main declarations

- `zaslavsky_antiFibonacci`, `antiFibonacci_diff_pair`, `isAutomatic_antiFibonacci`:
  Zaslavsky's period-doubling formula, Hofstadter's difference pairs `(6, 4)`
  and `(5, 5)`, and 2-automaticity of the shifted anti-Fibonacci sequence
  `![1, 1]`.
- `antiPellDFAO`, `antiPellB1DFAO`, `antiPellB2DFAO`, `antiPell_eq_dfao`,
  `antiPell_bSubseq_zero_eq_dfao`, `antiPell_bSubseq_one_eq_dfao`,
  `antiPell_kimberling_bounds`, `isAutomatic_antiPell`, `isAutomatic_antiPell_bSubseq_zero`,
  `isAutomatic_antiPell_bSubseq_one`: the 3-state, 5-state, and 4-state MSD 3-DFAOs, exact
  identities, Kimberling bounds, and 3-automaticity for the anti-Pell sequence
  `![1, 2]` (Section 2, Theorem 4).
- `antiJacobsthalDFAO`, `antiJacobsthal_eq_dfao`, `antiJacobsthal_not_three_dvd`,
  `antiJacobsthal_kimberling_bounds`, `isAutomatic_antiJacobsthal`,
  `isAutomatic_antiJacobsthal_bSubseq_zero`, `isAutomatic_antiJacobsthal_bSubseq_one`: the
  4-state MSD 3-DFAO, non-divisibility by 3, Kimberling bounds, and
  3-automaticity for the anti-Jacobsthal sequence `![2, 1]` (Section 2, Theorem 5).
- `rustyThreeDFAO`, `rustyThree_eq_dfao`, `rustyThree_four_mul`, `isAutomatic_rustyThree`: the
  6-state MSD 4-DFAO, arithmetic progression $A_{4n+1} = 7 + 36n$, and 4-automaticity for the
  3-rusty sequence `![1, 3]` (Section 4, Fig. `\label{fig:a13}`).

## Source correspondence

- `\label{eq:0}` and `\label{eq:H}` (`antirecurrence.tex`,
  lines 142–167): `zaslavsky_antiFibonacci`, `antiFibonacci_eq`, `antiFibonacci_bSubseq_zero_eq`,
  `antiFibonacci_bSubseq_one_eq`, `antiFibonacci_two_mul`, `antiFibonacci_two_mul_add_one`,
  `antiFibonacci_diff_pair`, `isAutomatic_antiFibonacci`.
- Section 2, Theorem 4 (`\label{eq:2}`, Fig. `\label{fig:2}` `SeqC.png`, Fig. `\label{fig:3}`
  `a12B1.png` and `a12B2.png`, lines 352–537): `antiPellDFAO`, `antiPellB1DFAO`,
  `antiPellB2DFAO`, `antiPell_eq_dfao`, `antiPell_three_mul`, `antiPell_bSubseq_zero_eq`,
  `antiPell_bSubseq_one_eq`, `antiPell_bSubseq_zero_eq_dfao`, `antiPell_bSubseq_one_eq_dfao`,
  `antiPell_kimberling_bounds`, `isAutomatic_antiPell`, `isAutomatic_antiPell_bSubseq_zero`,
  `isAutomatic_antiPell_bSubseq_one`.
- Section 2, Theorem 5 (`\label{eq:2a}`, Fig. `\label{fig:2a}` `a21.png`, lines 539–667):
  `antiJacobsthalDFAO`, `antiJacobsthal_eq_dfao`, `antiJacobsthal_three_mul`,
  `antiJacobsthal_not_three_dvd`, `antiJacobsthal_bSubseq_zero_eq`,
  `antiJacobsthal_bSubseq_one_eq`, `antiJacobsthal_kimberling_bounds`,
  `isAutomatic_antiJacobsthal`, `isAutomatic_antiJacobsthal_bSubseq_zero`,
  `isAutomatic_antiJacobsthal_bSubseq_one`.
- Section 4 (`\label{fig:a13}` `S13new.png`, lines 949–955): `rustyThreeDFAO`,
  `rustyThree_eq_dfao`, `rustyThree_four_mul`, `rustyThree_bSubseq_zero_eq`,
  `rustyThree_bSubseq_one_eq`, `isAutomatic_rustyThree`.

## Formalization Notes

The caption of Fig. `\label{fig:a13}` (`antirecurrence.tex`, line 968) writes $A_n - 9n - 4$
instead of $A_{n+1} - 9n - 4$ (matching the 0-based DFAO input convention where $n = 0$ outputs
$3 = A_1 - 4$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_13337

/-! ### Shared block-partition and DFAO-evaluation helpers -/

section Helpers

private lemma interleave_two_mul (f g : ℕ → ℕ) (n : ℕ) :
    (if (n * 2) % 2 = 0 then f (n * 2 / 2) else g (n * 2 / 2)) = f n := by
  split_ifs with h
  · rw [Nat.mul_div_cancel n (by decide)]
  · exfalso; omega

private lemma interleave_two_mul_add_one (f g : ℕ → ℕ) (n : ℕ) :
    (if (n * 2 + 1) % 2 = 0 then f ((n * 2 + 1) / 2) else g ((n * 2 + 1) / 2)) = g n := by
  split_ifs with h
  · exfalso; omega
  · rw [show (n * 2 + 1) / 2 = n by omega]

private lemma areComplementary_of_block_partition
    {S T : ℕ} (hT : 1 ≤ T) (hST : 2 * T + 1 = S) {A' B1' B2' : ℕ → ℕ}
    (hA_mem : ∀ q, S * q + 1 ≤ A' q ∧ A' q ≤ S * (q + 1))
    (hB_mono : ∀ q,
      S * q + 1 ≤ B1' (T * q) ∧
      (∀ r < T, B1' (T * q + r) < B2' (T * q + r)) ∧
      (∀ r, r + 1 < T → B2' (T * q + r) < B1' (T * q + (r + 1))) ∧
      B2' (T * q + (T - 1)) ≤ S * (q + 1))
    (hcov : ∀ q m, S * q + 1 ≤ m → m ≤ S * (q + 1) →
      m = A' q ∨ ∃ r < T, m = B1' (T * q + r) ∨ m = B2' (T * q + r)) :
    AreComplementary A' (fun i ↦ if i % 2 = 0 then B1' (i / 2) else B2' (i / 2)) := by
  let B' : ℕ → ℕ := fun i ↦ if i % 2 = 0 then B1' (i / 2) else B2' (i / 2)
  have hB1_step : ∀ n, B1' n < B2' n := fun n ↦ by
    have h := (hB_mono (n / T)).2.1 (n % T) (Nat.mod_lt n hT)
    rwa [Nat.div_add_mod] at h
  have hB2_step : ∀ n, B2' n < B1' (n + 1) := fun n ↦ by
    let q := n / T
    let r := n % T
    have hnr : n = T * q + r := (Nat.div_add_mod n T).symm
    have hr : r < T := Nat.mod_lt n hT
    by_cases hr1 : r + 1 < T
    · have h := (hB_mono q).2.2.1 r hr1
      rwa [show T * q + (r + 1) = n + 1 by omega, ← hnr] at h
    · have hr_eq : r = T - 1 := by omega
      have h1 := (hB_mono q).2.2.2
      have h2 := (hB_mono (q + 1)).1
      rw [← hr_eq, ← hnr] at h1
      rw [show T * (q + 1) = n + 1 by rw [Nat.mul_add, mul_one]; omega] at h2
      omega
  have hA_mono : StrictMono A' := strictMono_nat_of_lt_succ fun q ↦ by
    have h1 := (hA_mem q).2
    have h2 := (hA_mem (q + 1)).1
    omega
  have hB_strict : StrictMono B' := strictMono_nat_of_lt_succ fun i ↦ by
    dsimp only [B']
    split_ifs with h1 h2 h2
    · exfalso; omega
    · rw [show (i + 1) / 2 = i / 2 by omega]
      exact hB1_step (i / 2)
    · rw [show (i + 1) / 2 = i / 2 + 1 by omega]
      exact hB2_step (i / 2)
    · exfalso; omega
  have hB_bounds : ∀ q i, i < 2 * T →
      S * q + 1 ≤ B' (2 * T * q + i) ∧ B' (2 * T * q + i) ≤ S * (q + 1) := by
    intro q i hi
    have hlo : B1' (T * q) ≤ B' (2 * T * q + i) := by
      have hev : B' (2 * T * q) = B1' (T * q) := by
        have heq : 2 * T * q = 2 * (T * q) := by ring
        dsimp only [B']
        rw [heq]
        split_ifs with h
        · rw [Nat.mul_div_right _ (by decide)]
        · exfalso; omega
      rw [← hev]
      exact hB_strict.monotone (by omega)
    have hhi : B' (2 * T * q + i) ≤ B2' (T * q + (T - 1)) := by
      have hlast : B' (2 * T * q + (2 * T - 1)) = B2' (T * q + (T - 1)) := by
        have heq : 2 * T * q + (2 * T - 1) = 1 + 2 * (T * q + (T - 1)) := by
          have hsub : 2 * T - 1 = 1 + 2 * (T - 1) := by omega
          rw [hsub]; ring
        dsimp only [B']
        rw [heq]
        split_ifs with h
        · exfalso; omega
        · rw [Nat.add_mul_div_left _ _ (by decide), show 1 / 2 = 0 by decide, Nat.zero_add]
      rw [← hlast]
      exact hB_strict.monotone (by omega)
    have hm1 := (hB_mono q).1
    have hm2 := (hB_mono q).2.2.2
    omega
  have hA1 : ∀ n, 1 ≤ A' n := fun n ↦ by have := (hA_mem n).1; omega
  have hB1 : ∀ n, 1 ≤ B' n := fun n ↦ by
    have h := (hB_bounds (n / (2 * T)) (n % (2 * T)) (Nat.mod_lt n (by omega))).1
    rw [Nat.div_add_mod] at h
    omega
  let I : ℕ → Finset ℕ := fun q ↦ Finset.Icc (S * q + 1) (S * (q + 1))
  let Bset : ℕ → Finset ℕ := fun q ↦ (Finset.range (2 * T)).image (fun i ↦ B' (2 * T * q + i))
  have hBset_card : ∀ q, (Bset q).card = 2 * T := by
    intro q
    dsimp only [Bset]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i _ j _ hij
    have hEq := hB_strict.injective hij
    omega
  have hI_card : ∀ q, (I q).card = 2 * T + 1 := by
    intro q
    dsimp only [I]
    rw [Nat.card_Icc, Nat.mul_add, mul_one]
    omega
  have hcov_fin : ∀ q, I q ⊆ insert (A' q) (Bset q) := by
    intro q m hm
    rw [Finset.mem_Icc] at hm
    rcases hcov q m hm.1 hm.2 with rfl | ⟨r, hr, hrm | hrm⟩
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨2 * r, Finset.mem_range.mpr (by omega), ?_⟩)
      have heq : 2 * T * q + 2 * r = 2 * (T * q + r) := by ring
      dsimp only [B']
      rw [heq]
      split_ifs with h
      · rw [Nat.mul_div_right _ (by decide), hrm]
      · exfalso; omega
    · refine Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨2 * r + 1, Finset.mem_range.mpr (by omega), ?_⟩)
      have heq : 2 * T * q + (2 * r + 1) = 1 + 2 * (T * q + r) := by ring
      dsimp only [B']
      rw [heq]
      split_ifs with h
      · exfalso; omega
      · rw [Nat.add_mul_div_left _ _ (by decide), show 1 / 2 = 0 by decide, Nat.zero_add, hrm]
  have hA_notMem : ∀ q, A' q ∉ Bset q := by
    intro q hmem
    have hsub : I q ⊆ Bset q := by
      intro x hx
      rcases Finset.mem_insert.mp (hcov_fin q hx) with rfl | hx'
      · exact hmem
      · exact hx'
    have hle := Finset.card_le_card hsub
    rw [hI_card q, hBset_card q] at hle
    omega
  refine AreComplementary.intro hA_mono hB_strict hA1 hB1 ?_ ?_
  · rw [Set.disjoint_left]
    rintro x ⟨q₁, rfl⟩ ⟨n, hn⟩
    change B' n = A' q₁ at hn
    let q₂ := n / (2 * T)
    let i := n % (2 * T)
    have hni : 2 * T * q₂ + i = n := Nat.div_add_mod n (2 * T)
    have h1 := hA_mem q₁
    have h2 := hB_bounds q₂ i (Nat.mod_lt n (by omega))
    rw [hni, hn] at h2
    have hq : q₁ = q₂ := by
      have h12 : S * q₁ + 1 ≤ S * (q₂ + 1) := by omega
      have h21 : S * q₂ + 1 ≤ S * (q₁ + 1) := by omega
      nlinarith
    subst hq
    apply hA_notMem q₂
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.mod_lt n (by omega)), ?_⟩
    rw [hni, hn]
  · ext m
    simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨q, rfl⟩ | ⟨n, rfl⟩)
      · exact hA1 q
      · exact hB1 n
    · intro hm
      let q := (m - 1) / S
      have hm1 : S * q + 1 ≤ m := by
        have := Nat.mul_div_le (m - 1) S
        dsimp only [q]
        omega
      have hm2 : m ≤ S * (q + 1) := by
        have hlt := Nat.lt_mul_div_succ (m - 1) (by omega : 0 < S)
        rw [Nat.mul_add, mul_one] at hlt ⊢
        dsimp only [q]
        omega
      have hmem := hcov_fin q (Finset.mem_Icc.mpr ⟨hm1, hm2⟩)
      rcases Finset.mem_insert.mp hmem with hm_eq | hmemB
      · exact Or.inl ⟨q, hm_eq.symm⟩
      · rw [Finset.mem_image] at hmemB
        rcases hmemB with ⟨i, _, hi_eq⟩
        exact Or.inr ⟨2 * T * q + i, hi_eq⟩

private lemma areComplementary_of_finite_offsets
    {S T : ℕ} [NeZero T] (hT : 1 ≤ T) (hST : 2 * T + 1 = S)
    {σ : Type*} (state : ℕ → σ) {A' B1' B2' : ℕ → ℕ}
    (offA : σ → ℕ) (offB1 offB2 : σ → Fin T → ℕ)
    (hA_eq : ∀ q, A' q = S * q + offA (state q))
    (hB1_eq : ∀ q (r : Fin T), B1' (T * q + r.1) = S * q + offB1 (state q) r)
    (hB2_eq : ∀ q (r : Fin T), B2' (T * q + r.1) = S * q + offB2 (state q) r)
    (hA_mem : ∀ s, 1 ≤ offA s ∧ offA s ≤ S)
    (hB_mono : ∀ s,
      1 ≤ offB1 s 0 ∧
      (∀ r : Fin T, offB1 s r < offB2 s r) ∧
      (∀ r : Fin T, (hr : r.1 + 1 < T) → offB2 s r < offB1 s ⟨r.1 + 1, hr⟩) ∧
      offB2 s ⟨T - 1, by omega⟩ ≤ S)
    (hcov : ∀ s (c : Fin S),
      c.1 + 1 = offA s ∨ ∃ r : Fin T, c.1 + 1 = offB1 s r ∨ c.1 + 1 = offB2 s r) :
    AreComplementary A' (fun i ↦ if i % 2 = 0 then B1' (i / 2) else B2' (i / 2)) := by
  refine areComplementary_of_block_partition hT hST ?_ ?_ ?_
  · intro q
    rw [hA_eq q]
    have h := hA_mem (state q)
    rw [Nat.mul_add, mul_one]
    omega
  · intro q
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hb := hB1_eq q 0
      simp only [Fin.val_zero, Nat.add_zero] at hb
      rw [hb]
      have := (hB_mono (state q)).1
      omega
    · intro r hr
      have hb1 := hB1_eq q ⟨r, hr⟩
      have hb2 := hB2_eq q ⟨r, hr⟩
      have := (hB_mono (state q)).2.1 ⟨r, hr⟩
      dsimp only at hb1 hb2
      omega
    · intro r hr
      have hb2 := hB2_eq q ⟨r, by omega⟩
      have hb1 := hB1_eq q ⟨r + 1, hr⟩
      have hstep := (hB_mono (state q)).2.2.1 ⟨r, by omega⟩ hr
      dsimp only at hstep hb2 hb1
      omega
    · have hb2 := hB2_eq q ⟨T - 1, by omega⟩
      have := (hB_mono (state q)).2.2.2
      dsimp only at hb2
      rw [Nat.mul_add, mul_one]
      omega
  · intro q m hm1 hm2
    have hlt : m - (S * q + 1) < S := by
      rw [Nat.mul_add, mul_one] at hm2
      omega
    have hcov' := hcov (state q) ⟨m - (S * q + 1), hlt⟩
    dsimp only at hcov'
    rcases hcov' with hA | ⟨r, hB1 | hB2⟩
    · left; rw [hA_eq q]; omega
    · right; exact ⟨r.1, r.2, Or.inl (by rw [hB1_eq q r]; omega)⟩
    · right; exact ⟨r.1, r.2, Or.inr (by rw [hB2_eq q r]; omega)⟩

private lemma evalFrom_eq_of_step {α σ Δ₁ Δ₂ : Type*}
    {M₁ : TauCeti.DFAO α σ Δ₁} {M₂ : TauCeti.DFAO α σ Δ₂}
    (hstep : ∀ q a, M₁.step q a = M₂.step q a) (q : σ) (w : List α) :
    M₁.evalFrom q w = M₂.evalFrom q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih => simp [TauCeti.DFAO.evalFrom_cons, hstep, ih]

private lemma dfao_eval_zero {k : ℕ} [NeZero k] {σ Δ : Type*} (M : TauCeti.DFAO (Fin k) σ Δ) :
    M.eval (((Nat.digits k 0).map (Fin.ofNat k)).reverse) = M.start := by
  simp [TauCeti.DFAO.eval_nil]

private lemma dfao_eval_mul_add {k : ℕ} [NeZero k] (hk : 2 ≤ k) {σ Δ : Type*}
    (M : TauCeti.DFAO (Fin k) σ Δ) (h0 : M.step M.start 0 = M.start)
    (q : ℕ) (d : Fin k) :
    M.eval (((Nat.digits k (k * q + d.1)).map (Fin.ofNat k)).reverse) =
      M.step (M.eval (((Nat.digits k q).map (Fin.ofNat k)).reverse)) d := by
  let φ : TauCeti.UniformMorphism k σ := ⟨M.step⟩
  have hφ : φ.IsProlongable M.start := (φ.isProlongable_iff M.start).mpr h0
  have heval : ∀ n, M.eval (((Nat.digits k n).map (Fin.ofNat k)).reverse) =
      φ.fixedPoint M.start n := fun n ↦ by
    rw [← φ.eval_toDFAO_digits_reverse M.start id n, TauCeti.DFAO.eval_eq_evalFrom,
      TauCeti.DFAO.eval_eq_evalFrom, φ.toDFAO_start]
    exact evalFrom_eq_of_step (fun q a ↦ (φ.toDFAO_step M.start id ▸ rfl)) M.start _
  rw [heval (k * q + d.1), heval q]
  exact hφ.fixedPoint_mul_add hk d q

end Helpers

/-! ### Section 1: Zaslavsky's anti-Fibonacci formula and Hofstadter's difference pairs -/

section AntiFibonacci

private noncomputable def antiFibA (n : ℕ) : ℕ :=
  5 * n + 3 + if TauCeti.periodDoubling n then 1 else 0

private noncomputable def antiFibB1 (n : ℕ) : ℕ :=
  5 * (n / 2) + if n % 2 = 0 then 1 else if TauCeti.periodDoubling (n / 2) then 3 else 4

private noncomputable def antiFibB2 (n : ℕ) : ℕ :=
  5 * (n / 2) + if n % 2 = 0 then 2 else 5

private noncomputable def antiFibB (i : ℕ) : ℕ :=
  if i % 2 = 0 then antiFibB1 (i / 2) else antiFibB2 (i / 2)

private lemma isAntiRecurrence_antiFib :
    IsAntiRecurrence (![1, 1] : Fin 2 → ℕ) antiFibA antiFibB := by
  have hcomp : AreComplementary antiFibA antiFibB := by
    refine areComplementary_of_block_partition (S := 5) (T := 2) (by decide) (by decide)
      (fun q ↦ ?_) (fun q ↦ ?_) (fun q m hm1 hm2 ↦ ?_)
    · dsimp only [antiFibA]
      split_ifs <;> omega
    · refine ⟨?_, fun r hr ↦ ?_, fun r hr ↦ ?_, ?_⟩
      · dsimp only [antiFibB1]
        split_ifs with h <;> omega
      · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · dsimp only [antiFibB1, antiFibB2]; split_ifs <;> omega
        · dsimp only [antiFibB1, antiFibB2]; split_ifs <;> omega
      · obtain rfl : r = 0 := by omega
        dsimp only [antiFibB1, antiFibB2]
        rw [show (2 * q + 1) / 2 = q by omega]
        split_ifs <;> omega
      · dsimp only [antiFibB2]; split_ifs with h <;> omega
    · have hA : antiFibA q = 5 * q + if TauCeti.periodDoubling q then 4 else 3 := by
        dsimp only [antiFibA]; split_ifs <;> omega
      have hb00 : antiFibB1 (2 * q + 0) = 5 * q + 1 := by
        dsimp only [antiFibB1]; split_ifs <;> omega
      have hb01 : antiFibB2 (2 * q + 0) = 5 * q + 2 := by
        dsimp only [antiFibB2]; split_ifs <;> omega
      have hb10 : antiFibB1 (2 * q + 1) =
          5 * q + if TauCeti.periodDoubling q then 3 else 4 := by
        dsimp only [antiFibB1]
        rw [show (2 * q + 1) / 2 = q by omega]
        split_ifs with h <;> omega
      have hb11 : antiFibB2 (2 * q + 1) = 5 * q + 5 := by
        dsimp only [antiFibB2]; split_ifs <;> omega
      rcases (by omega : m = 5 * q + 1 ∨ m = 5 * q + 2 ∨ m = 5 * q + 3 ∨
          m = 5 * q + 4 ∨ m = 5 * q + 5) with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨0, by omega, Or.inl hb00.symm⟩
      · exact Or.inr ⟨0, by omega, Or.inr hb01.symm⟩
      · cases hpd : TauCeti.periodDoubling q
        · exact Or.inl (by simp [hA, hpd])
        · exact Or.inr ⟨1, by omega, Or.inl (by simp [hb10, hpd])⟩
      · cases hpd : TauCeti.periodDoubling q
        · exact Or.inr ⟨1, by omega, Or.inl (by simp [hb10, hpd])⟩
        · exact Or.inl (by simp [hA, hpd])
      · exact Or.inr ⟨1, by omega, Or.inr hb11.symm⟩
  refine IsAntiRecurrence.intro hcomp fun n ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, Nat.add_zero, one_mul]
  dsimp only [antiFibB]
  rw [interleave_two_mul, interleave_two_mul_add_one]
  rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · obtain rfl : n = 2 * q := by omega
    dsimp only [antiFibA, antiFibB1, antiFibB2]
    rw [TauCeti.periodDoubling_two_mul q, show (2 * q) / 2 = q by omega]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  · obtain rfl : n = 2 * q + 1 := by omega
    dsimp only [antiFibA, antiFibB1, antiFibB2]
    rw [TauCeti.periodDoubling_two_mul_add_one q, show (2 * q + 1) / 2 = q by omega]
    cases TauCeti.periodDoubling q <;> split_ifs <;> simp_all <;> omega

private lemma antiFib_unique :
    antiFibA = antiRecSeq (![1, 1] : Fin 2 → ℕ) ∧
      antiFibB = nonAntiRecSeq (![1, 1] : Fin 2 → ℕ) :=
  antiRecSeq_unique (by decide : 2 ≤ 2) (by decide) isAntiRecurrence_antiFib

/-- Explicit formula for the anti-Fibonacci sequence in terms of `TauCeti.periodDoubling`. -/
theorem antiFibonacci_eq (n : ℕ) :
    antiRecSeq (![1, 1] : Fin 2 → ℕ) n =
      5 * n + 3 + if TauCeti.periodDoubling n then 1 else 0 :=
  (congrFun antiFib_unique.1 n).symm

/-- Zaslavsky's anti-Fibonacci identity: for every `n : ℕ`,
$A_{n+1} - 5(n + 1) + 2 = \mathtt{PD}_n$. -/
theorem zaslavsky_antiFibonacci (n : ℕ) :
    (antiRecSeq (![1, 1] : Fin 2 → ℕ) n : ℤ) - 5 * (n + 1) + 2 =
      if TauCeti.periodDoubling n then 1 else 0 := by
  rw [antiFibonacci_eq n]
  split_ifs <;> push_cast <;> omega

/-- Explicit formula for the first non-anti-Fibonacci subsequence $B_{n+1}^1$. -/
theorem antiFibonacci_bSubseq_zero_eq (n : ℕ) :
    BSubseq 2 (nonAntiRecSeq (![1, 1] : Fin 2 → ℕ)) 0 n =
      5 * (n / 2) + if n % 2 = 0 then 1 else if TauCeti.periodDoubling (n / 2) then 3 else 4 := by
  rw [bSubseq_def, ← antiFib_unique.2]
  dsimp only [antiFibB]
  rw [Fin.val_zero, Nat.add_zero, interleave_two_mul]
  rfl

/-- Explicit formula for the second non-anti-Fibonacci subsequence $B_{n+1}^2$. -/
theorem antiFibonacci_bSubseq_one_eq (n : ℕ) :
    BSubseq 2 (nonAntiRecSeq (![1, 1] : Fin 2 → ℕ)) 1 n =
      5 * (n / 2) + if n % 2 = 0 then 2 else 5 := by
  rw [bSubseq_def, ← antiFib_unique.2]
  dsimp only [antiFibB]
  rw [Fin.val_one, interleave_two_mul_add_one]
  rfl

/-- Even-indexed anti-Fibonacci terms satisfy $A_{2q+1} = 10q + 3$. -/
theorem antiFibonacci_two_mul (q : ℕ) :
    antiRecSeq (![1, 1] : Fin 2 → ℕ) (2 * q) = 10 * q + 3 := by
  rw [antiFibonacci_eq, TauCeti.periodDoubling_two_mul]
  simp; omega

/-- Odd-indexed anti-Fibonacci terms satisfy $A_{2q+2} = 10q + 8$ if $\mathtt{PD}_q = 1$,
and $10q + 9$ if $\mathtt{PD}_q = 0$. -/
theorem antiFibonacci_two_mul_add_one (q : ℕ) :
    antiRecSeq (![1, 1] : Fin 2 → ℕ) (2 * q + 1) =
      if TauCeti.periodDoubling q then 10 * q + 8 else 10 * q + 9 := by
  rw [antiFibonacci_eq, TauCeti.periodDoubling_two_mul_add_one]
  cases hpd : TauCeti.periodDoubling q <;> simp <;> omega

/-- Hofstadter's difference-pair observation: consecutive pairs of first
differences of the anti-Fibonacci sequence are `(6, 4)` when `!periodDoubling q` and `(5, 5)`
when `periodDoubling q`. -/
theorem antiFibonacci_diff_pair (q : ℕ) :
    (antiRecSeq (![1, 1] : Fin 2 → ℕ) (2 * q + 1) - antiRecSeq (![1, 1] : Fin 2 → ℕ) (2 * q),
        antiRecSeq (![1, 1] : Fin 2 → ℕ) (2 * q + 2) -
          antiRecSeq (![1, 1] : Fin 2 → ℕ) (2 * q + 1)) =
      if !TauCeti.periodDoubling q then (6, 4) else (5, 5) := by
  have h2q := antiFibonacci_two_mul q
  have h2q1 := antiFibonacci_two_mul_add_one q
  have h2q2 : antiRecSeq (![1, 1] : Fin 2 → ℕ) (2 * q + 2) = 10 * (q + 1) + 3 := by
    rw [show 2 * q + 2 = 2 * (q + 1) by omega]
    exact antiFibonacci_two_mul (q + 1)
  cases hpd : TauCeti.periodDoubling q <;> simp [h2q, h2q1, h2q2, hpd] <;> omega

/-- The shifted anti-Fibonacci sequence $n \mapsto A_{n+1} - 5(n + 1)$ is 2-automatic. -/
theorem isAutomatic_antiFibonacci :
    TauCeti.IsAutomatic 2
      (fun n : ℕ ↦ (antiRecSeq (![1, 1] : Fin 2 → ℕ) n : ℤ) - 5 * (n + 1)) := by
  have heq : (fun n : ℕ ↦ (antiRecSeq (![1, 1] : Fin 2 → ℕ) n : ℤ) - 5 * (n + 1)) =
      fun n ↦ if TauCeti.periodDoubling n then (-1 : ℤ) else -2 := by
    ext n
    have hz := zaslavsky_antiFibonacci n
    split_ifs at hz ⊢ <;> omega
  rw [heq]
  exact TauCeti.isAutomatic_ite_periodDoubling (-2 : ℤ) (-1 : ℤ)

end AntiFibonacci

/-! ### Section 2 (Theorem 4): Anti-Pell numbers (`a = ![1, 2]`) -/

section AntiPell

/-- The 3-state MSD 3-DFAO for $A_{n+1} - 7n - 4$ of the anti-Pell sequence `![1, 2]`
(Section 2, Fig. `\label{fig:2}`, `SeqC.png`). -/
def antiPellDFAO : TauCeti.DFAO (Fin 3) (Fin 3) ℕ where
  step := ![![0, 1, 2], ![0, 2, 2], ![0, 1, 0]]
  start := 0
  output := ![1, 0, 2]

/-- Definitional unfolding of `antiPellDFAO`. -/
theorem antiPellDFAO_def :
    antiPellDFAO =
      { step := ![![0, 1, 2], ![0, 2, 2], ![0, 1, 0]]
        start := 0
        output := ![1, 0, 2] } :=
  (rfl)

/-- Initial state of `antiPellDFAO`. -/
@[simp]
theorem antiPellDFAO_start : antiPellDFAO.start = 0 :=
  (rfl)

/-- Transition function of `antiPellDFAO`. -/
theorem antiPellDFAO_step (q d : Fin 3) :
    antiPellDFAO.step q d =
      (![![0, 1, 2], ![0, 2, 2], ![0, 1, 0]] : Fin 3 → Fin 3 → Fin 3) q d :=
  (rfl)

/-- Output function of `antiPellDFAO`. -/
theorem antiPellDFAO_output (q : Fin 3) :
    antiPellDFAO.output q = (![1, 0, 2] : Fin 3 → ℕ) q :=
  (rfl)

/-- The 5-state MSD 3-DFAO for $3 B_{n+1}^1 - 7n - 1$ of the non-anti-Pell sequence `B^1`
(Section 2, Fig. `\label{fig:3}` left, `a12B1.png`). -/
def antiPellB1DFAO : TauCeti.DFAO (Fin 3) (Fin 5) ℕ where
  step := ![![0, 1, 4], ![0, 2, 4], ![0, 1, 3], ![0, 1, 4], ![0, 1, 3]]
  start := 0
  output := ![2, 1, 1, 0, 3]

/-- Definitional unfolding of `antiPellB1DFAO`. -/
theorem antiPellB1DFAO_def :
    antiPellB1DFAO =
      { step := ![![0, 1, 4], ![0, 2, 4], ![0, 1, 3], ![0, 1, 4], ![0, 1, 3]]
        start := 0
        output := ![2, 1, 1, 0, 3] } :=
  (rfl)

/-- Initial state of `antiPellB1DFAO`. -/
@[simp]
theorem antiPellB1DFAO_start : antiPellB1DFAO.start = 0 :=
  (rfl)

/-- Transition function of `antiPellB1DFAO`. -/
theorem antiPellB1DFAO_step (q : Fin 5) (d : Fin 3) :
    antiPellB1DFAO.step q d =
      (![![0, 1, 4], ![0, 2, 4], ![0, 1, 3], ![0, 1, 4], ![0, 1, 3]] :
        Fin 5 → Fin 3 → Fin 5) q d :=
  (rfl)

/-- Output function of `antiPellB1DFAO`. -/
theorem antiPellB1DFAO_output (q : Fin 5) :
    antiPellB1DFAO.output q = (![2, 1, 1, 0, 3] : Fin 5 → ℕ) q :=
  (rfl)

/-- The 4-state MSD 3-DFAO for $3 B_{n+1}^2 - 7n - 5$ of the non-anti-Pell sequence `B^2`
(Section 2, Fig. `\label{fig:3}` right, `a12B2.png`). -/
def antiPellB2DFAO : TauCeti.DFAO (Fin 3) (Fin 4) ℕ where
  step := ![![0, 1, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 3]]
  start := 0
  output := ![1, 0, 3, 2]

/-- Definitional unfolding of `antiPellB2DFAO`. -/
theorem antiPellB2DFAO_def :
    antiPellB2DFAO =
      { step := ![![0, 1, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 3]]
        start := 0
        output := ![1, 0, 3, 2] } :=
  (rfl)

/-- Initial state of `antiPellB2DFAO`. -/
@[simp]
theorem antiPellB2DFAO_start : antiPellB2DFAO.start = 0 :=
  (rfl)

/-- Transition function of `antiPellB2DFAO`. -/
theorem antiPellB2DFAO_step (q : Fin 4) (d : Fin 3) :
    antiPellB2DFAO.step q d =
      (![![0, 1, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 3]] : Fin 4 → Fin 3 → Fin 4) q d :=
  (rfl)

/-- Output function of `antiPellB2DFAO`. -/
theorem antiPellB2DFAO_output (q : Fin 4) :
    antiPellB2DFAO.output q = (![1, 0, 3, 2] : Fin 4 → ℕ) q :=
  (rfl)

private def antiPellState (n : ℕ) : Fin 3 :=
  antiPellDFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)

private lemma antiPellState_mul_add (q : ℕ) (d : Fin 3) :
    antiPellState (3 * q + d.1) = antiPellDFAO.step (antiPellState q) d :=
  dfao_eval_mul_add (by decide : 2 ≤ 3) antiPellDFAO (by rfl) q d

private def antiPellA (n : ℕ) : ℕ :=
  7 * n + 4 + antiPellDFAO.output (antiPellState n)

private def antiPellB2 (n : ℕ) : ℕ :=
  (antiPellA n + 2) / 3

private def antiPellB1 (n : ℕ) : ℕ :=
  antiPellA n - 2 * antiPellB2 n

private def antiPellB (i : ℕ) : ℕ :=
  if i % 2 = 0 then antiPellB1 (i / 2) else antiPellB2 (i / 2)

private def antiPellOffA (s : Fin 3) : ℕ :=
  4 + antiPellDFAO.output s

private def antiPellOffB2 (s d : Fin 3) : ℕ :=
  (7 * d.1 + 6 + antiPellDFAO.output (antiPellDFAO.step s d)) / 3

private def antiPellOffB1 (s d : Fin 3) : ℕ :=
  7 * d.1 + 4 + antiPellDFAO.output (antiPellDFAO.step s d) - 2 * antiPellOffB2 s d

private lemma antiPellA_eq_off (q : ℕ) :
    antiPellA q = 7 * q + antiPellOffA (antiPellState q) := by
  dsimp only [antiPellA, antiPellOffA]; omega

private lemma antiPellB2_mul_add_eq (q : ℕ) (d : Fin 3) :
    antiPellB2 (3 * q + d.1) = 7 * q + antiPellOffB2 (antiPellState q) d := by
  dsimp only [antiPellB2, antiPellA, antiPellOffB2]
  rw [antiPellState_mul_add q d,
    show 7 * (3 * q + d.1) + 4 + antiPellDFAO.output (antiPellDFAO.step (antiPellState q) d) + 2 =
      (7 * d.1 + 6 + antiPellDFAO.output (antiPellDFAO.step (antiPellState q) d)) + 3 * (7 * q) by
      ring,
    Nat.add_mul_div_left _ _ (by decide)]
  omega

private lemma antiPellB1_mul_add_eq (q : ℕ) (d : Fin 3) :
    antiPellB1 (3 * q + d.1) = 7 * q + antiPellOffB1 (antiPellState q) d := by
  dsimp only [antiPellB1, antiPellA, antiPellOffB1]
  rw [antiPellState_mul_add q d]
  have h2 := antiPellB2_mul_add_eq q d
  have hle : 2 * antiPellOffB2 (antiPellState q) d ≤
      7 * d.1 + 4 + antiPellDFAO.output (antiPellDFAO.step (antiPellState q) d) := by
    have hchk : ∀ (s d : Fin 3),
        2 * antiPellOffB2 s d ≤ 7 * d.1 + 4 + antiPellDFAO.output (antiPellDFAO.step s d) := by
      decide
    exact hchk (antiPellState q) d
  rw [h2]
  omega

private lemma isAntiRecurrence_antiPell :
    IsAntiRecurrence (![1, 2] : Fin 2 → ℕ) antiPellA antiPellB := by
  have hcomp : AreComplementary antiPellA antiPellB := by
    refine areComplementary_of_finite_offsets (S := 7) (T := 3) (by decide) (by decide)
      antiPellState antiPellOffA antiPellOffB1 antiPellOffB2
      antiPellA_eq_off antiPellB1_mul_add_eq antiPellB2_mul_add_eq ?_ ?_ ?_
    · decide
    · decide
    · decide
  refine IsAntiRecurrence.intro hcomp fun n ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, Nat.add_zero, one_mul]
  dsimp only [antiPellB]
  rw [interleave_two_mul, interleave_two_mul_add_one]
  dsimp only [antiPellB1, antiPellB2]
  have hge : 4 ≤ antiPellA n := by dsimp only [antiPellA]; omega
  omega

private lemma antiPell_unique :
    antiPellA = antiRecSeq (![1, 2] : Fin 2 → ℕ) ∧
      antiPellB = nonAntiRecSeq (![1, 2] : Fin 2 → ℕ) :=
  antiRecSeq_unique (by decide : 2 ≤ 2) (by decide) isAntiRecurrence_antiPell

/-- Exact 3-DFAO formula for the anti-Pell sequence `antiRecSeq ![1, 2]` (Theorem 4). -/
theorem antiPell_eq_dfao (n : ℕ) :
    antiRecSeq (![1, 2] : Fin 2 → ℕ) n =
      7 * n + 4 +
        antiPellDFAO.output (antiPellDFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)) :=
  (congrFun antiPell_unique.1 n).symm

/-- Every `3 * n`-indexed anti-Pell term lies on the arithmetic progression $5 + 21n$. -/
theorem antiPell_three_mul (n : ℕ) :
    antiRecSeq (![1, 2] : Fin 2 → ℕ) (3 * n) = 5 + 21 * n := by
  rw [antiPell_eq_dfao]
  have hst : antiPellState (3 * n) = antiPellDFAO.step (antiPellState n) 0 :=
    antiPellState_mul_add n 0
  have hout : antiPellDFAO.output (antiPellState (3 * n)) = 1 := by
    rw [hst]
    generalize antiPellState n = s
    fin_cases s <;> rfl
  change 7 * (3 * n) + 4 + antiPellDFAO.output (antiPellState (3 * n)) = 5 + 21 * n
  rw [hout]
  omega

/-- Formula $B_{n+1}^2 = \lfloor (A_{n+1} + 2) / 3 \rfloor$ for the second non-anti-Pell
subsequence. -/
theorem antiPell_bSubseq_one_eq (n : ℕ) :
    BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 1 n =
      (antiRecSeq (![1, 2] : Fin 2 → ℕ) n + 2) / 3 := by
  rw [bSubseq_def, ← antiPell_unique.2, ← antiPell_unique.1]
  dsimp only [antiPellB]
  rw [Fin.val_one, interleave_two_mul_add_one]
  rfl

/-- Formula $B_{n+1}^1 = A_{n+1} - 2 B_{n+1}^2$ for the first non-anti-Pell subsequence. -/
theorem antiPell_bSubseq_zero_eq (n : ℕ) :
    BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 0 n =
      antiRecSeq (![1, 2] : Fin 2 → ℕ) n -
        2 * BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 1 n := by
  rw [antiPell_bSubseq_one_eq, bSubseq_def, ← antiPell_unique.2, ← antiPell_unique.1]
  dsimp only [antiPellB]
  rw [Fin.val_zero, Nat.add_zero, interleave_two_mul]
  rfl

private def antiPellB1State (n : ℕ) : Fin 5 :=
  antiPellB1DFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)

private def antiPellB2State (n : ℕ) : Fin 4 :=
  antiPellB2DFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)

private def b1Map (s m : Fin 3) : Fin 5 :=
  match s, m with
  | 0, 0 => 0
  | 1, _ => 1
  | 2, 1 => 2
  | 0, 2 => 3
  | 2, 2 => 4
  | _, _ => 0

private def b2Map (s m : Fin 3) : Fin 4 :=
  match s, m with
  | 0, 0 => 0
  | 1, _ => 1
  | 2, 1 => 2
  | 0, 2 => 3
  | 2, 2 => 3
  | _, _ => 0

private def validPellPair (s m : Fin 3) : Bool :=
  (s == 0 && (m == 0 || m == 2)) || (s == 1 && m == 1) || (s == 2 && (m == 1 || m == 2))

private lemma pellMap_step (s m d : Fin 3) (h : validPellPair s m = true) :
    antiPellB1DFAO.step (b1Map s m) d = b1Map (antiPellDFAO.step s d) d ∧
      antiPellB2DFAO.step (b2Map s m) d = b2Map (antiPellDFAO.step s d) d ∧
      validPellPair (antiPellDFAO.step s d) d = true := by
  revert s m d h; decide

private lemma antiPellB1_and_B2_states (n : ℕ) :
    antiPellB1State n = b1Map (antiPellState n) ⟨n % 3, Nat.mod_lt n (by decide)⟩ ∧
      antiPellB2State n = b2Map (antiPellState n) ⟨n % 3, Nat.mod_lt n (by decide)⟩ ∧
      validPellPair (antiPellState n) ⟨n % 3, Nat.mod_lt n (by decide)⟩ = true := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · have hA0 : antiPellState 0 = 0 := dfao_eval_zero antiPellDFAO
      have h10 : antiPellB1State 0 = 0 := dfao_eval_zero antiPellB1DFAO
      have h20 : antiPellB2State 0 = 0 := dfao_eval_zero antiPellB2DFAO
      rw [hA0, h10, h20]
      decide
    · let q := n / 3
      let r : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩
      have hq_lt : q < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
      have hqr : n = 3 * q + r.1 := (Nat.div_add_mod n 3).symm
      obtain ⟨ih1, ih2, ihv⟩ := ih q hq_lt
      have hsA : antiPellState n = antiPellDFAO.step (antiPellState q) r := by
        rw [hqr]; exact antiPellState_mul_add q r
      have hsB1 : antiPellB1State n = antiPellB1DFAO.step (antiPellB1State q) r := by
        rw [hqr]; exact dfao_eval_mul_add (by decide : 2 ≤ 3) antiPellB1DFAO (by rfl) q r
      have hsB2 : antiPellB2State n = antiPellB2DFAO.step (antiPellB2State q) r := by
        rw [hqr]; exact dfao_eval_mul_add (by decide : 2 ≤ 3) antiPellB2DFAO (by rfl) q r
      obtain ⟨st1, st2, stv⟩ := pellMap_step (antiPellState q) ⟨q % 3, _⟩ r ihv
      rw [hsA, hsB1, hsB2, ih1, ih2]
      exact ⟨st1, st2, stv⟩

private lemma antiPell_bSubseq_dfao_aux (n : ℕ) :
    3 * antiPellB1 n = 7 * n + 1 + antiPellB1DFAO.output (antiPellB1State n) ∧
      3 * antiPellB2 n = 7 * n + 5 + antiPellB2DFAO.output (antiPellB2State n) := by
  obtain ⟨h1, h2, _⟩ := antiPellB1_and_B2_states n
  let q := n / 3
  let r : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩
  have hqr : n = 3 * q + r.1 := (Nat.div_add_mod n 3).symm
  have hsA : antiPellState n = antiPellDFAO.step (antiPellState q) r := by
    rw [hqr]; exact antiPellState_mul_add q r
  have hB1 : antiPellB1 n = 7 * q + antiPellOffB1 (antiPellState q) r := by
    rw [hqr]; exact antiPellB1_mul_add_eq q r
  have hB2 : antiPellB2 n = 7 * q + antiPellOffB2 (antiPellState q) r := by
    rw [hqr]; exact antiPellB2_mul_add_eq q r
  have hchk1 : 3 * antiPellOffB1 (antiPellState q) r =
      7 * r.1 + 1 + antiPellB1DFAO.output (b1Map (antiPellDFAO.step (antiPellState q) r) r) := by
    have hchk : ∀ (s r : Fin 3),
        3 * antiPellOffB1 s r =
          7 * r.1 + 1 + antiPellB1DFAO.output (b1Map (antiPellDFAO.step s r) r) := by
      decide
    exact hchk (antiPellState q) r
  have hchk2 : 3 * antiPellOffB2 (antiPellState q) r =
      7 * r.1 + 5 + antiPellB2DFAO.output (b2Map (antiPellDFAO.step (antiPellState q) r) r) := by
    have hchk : ∀ (s r : Fin 3),
        3 * antiPellOffB2 s r =
          7 * r.1 + 5 + antiPellB2DFAO.output (b2Map (antiPellDFAO.step s r) r) := by
      decide
    exact hchk (antiPellState q) r
  rw [h1, h2, hsA, hB1, hB2]
  dsimp only [r] at hqr hchk1 hchk2 ⊢
  omega

/-- Exact 5-state MSD 3-DFAO formula for `3 * B^1_{n+1}` of the anti-Pell sequence. -/
theorem antiPell_bSubseq_zero_eq_dfao (n : ℕ) :
    3 * BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 0 n =
      7 * n + 1 +
        antiPellB1DFAO.output
          (antiPellB1DFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)) := by
  rw [bSubseq_def, ← antiPell_unique.2]
  dsimp only [antiPellB]
  rw [Fin.val_zero, Nat.add_zero, interleave_two_mul]
  exact (antiPell_bSubseq_dfao_aux n).1

/-- Exact 4-state MSD 3-DFAO formula for `3 * B^2_{n+1}` of the anti-Pell sequence. -/
theorem antiPell_bSubseq_one_eq_dfao (n : ℕ) :
    3 * BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 1 n =
      7 * n + 5 +
        antiPellB2DFAO.output
          (antiPellB2DFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)) := by
  rw [bSubseq_def, ← antiPell_unique.2]
  dsimp only [antiPellB]
  rw [Fin.val_one, interleave_two_mul_add_one]
  exact (antiPell_bSubseq_dfao_aux n).2

/-- Kimberling's bounds (`\label{eq:2}`, Theorem 4) for the anti-Pell sequence and its
complementary subsequences. -/
theorem antiPell_kimberling_bounds (n : ℕ) :
    (0 ≤ (antiRecSeq (![1, 2] : Fin 2 → ℕ) n : ℤ) - 7 * (n + 1) + 3 ∧
      (antiRecSeq (![1, 2] : Fin 2 → ℕ) n : ℤ) - 7 * (n + 1) + 3 ≤ 2) ∧
    (0 ≤ 3 * (BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 0 n : ℤ) - 7 * (n + 1) + 6 ∧
      3 * (BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 0 n : ℤ) - 7 * (n + 1) + 6 ≤ 3) ∧
    (0 ≤ 3 * (BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 1 n : ℤ) - 7 * (n + 1) + 2 ∧
      3 * (BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 1 n : ℤ) - 7 * (n + 1) + 2 ≤ 3) := by
  have hA := antiPell_eq_dfao n
  have hB1 := antiPell_bSubseq_zero_eq_dfao n
  have hB2 := antiPell_bSubseq_one_eq_dfao n
  have h0 : antiPellDFAO.output (antiPellState n) ≤ 2 := by
    generalize antiPellState n = s; fin_cases s <;> decide
  have h1 : antiPellB1DFAO.output (antiPellB1State n) ≤ 3 := by
    generalize antiPellB1State n = s; fin_cases s <;> decide
  have h2 : antiPellB2DFAO.output (antiPellB2State n) ≤ 3 := by
    generalize antiPellB2State n = s; fin_cases s <;> decide
  dsimp only [antiPellState] at h0
  dsimp only [antiPellB1State] at h1
  dsimp only [antiPellB2State] at h2
  zify at hA hB1 hB2 h0 h1 h2 ⊢
  omega

/-- The shifted anti-Pell sequence $n \mapsto A_{n+1} - 7(n + 1)$ is 3-automatic. -/
theorem isAutomatic_antiPell :
    TauCeti.IsAutomatic 3
      (fun n : ℕ ↦ (antiRecSeq (![1, 2] : Fin 2 → ℕ) n : ℤ) - 7 * (n + 1)) := by
  rw [TauCeti.isAutomatic_iff_exists_dfao_reverse]
  refine ⟨Fin 3, inferInstance, antiPellDFAO.mapOutput (fun x ↦ (x : ℤ) - 3), fun n ↦ ?_⟩
  simp only [TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.mapOutput_output]
  have h := antiPell_eq_dfao n
  omega

/-- The shifted first non-anti-Pell subsequence $n \mapsto 3 B_{n+1}^1 - 7(n + 1)$ is
3-automatic. -/
theorem isAutomatic_antiPell_bSubseq_zero :
    TauCeti.IsAutomatic 3
      (fun n : ℕ ↦
        3 * (BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 0 n : ℤ) - 7 * (n + 1)) := by
  rw [TauCeti.isAutomatic_iff_exists_dfao_reverse]
  refine ⟨Fin 5, inferInstance, antiPellB1DFAO.mapOutput (fun x ↦ (x : ℤ) - 6), fun n ↦ ?_⟩
  simp only [TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.mapOutput_output]
  have h := antiPell_bSubseq_zero_eq_dfao n
  omega

/-- The shifted second non-anti-Pell subsequence $n \mapsto 3 B_{n+1}^2 - 7(n + 1)$ is
3-automatic. -/
theorem isAutomatic_antiPell_bSubseq_one :
    TauCeti.IsAutomatic 3
      (fun n : ℕ ↦
        3 * (BSubseq 2 (nonAntiRecSeq (![1, 2] : Fin 2 → ℕ)) 1 n : ℤ) - 7 * (n + 1)) := by
  rw [TauCeti.isAutomatic_iff_exists_dfao_reverse]
  refine ⟨Fin 4, inferInstance, antiPellB2DFAO.mapOutput (fun x ↦ (x : ℤ) - 2), fun n ↦ ?_⟩
  simp only [TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.mapOutput_output]
  have h := antiPell_bSubseq_one_eq_dfao n
  omega

end AntiPell

/-! ### Section 2 (Theorem 5): Anti-Jacobsthal numbers (`a = ![2, 1]`) -/

section AntiJacobsthal

/-- The 4-state MSD 3-DFAO for $A_{n+1} - 7n - 3$ of the anti-Jacobsthal sequence `![2, 1]`
(Section 2, Fig. `\label{fig:2a}`, `a21.png`). -/
def antiJacobsthalDFAO : TauCeti.DFAO (Fin 3) (Fin 4) ℕ where
  step := ![![0, 0, 1], ![0, 2, 1], ![0, 3, 1], ![0, 2, 2]]
  start := 0
  output := ![1, 2, 0, 3]

/-- Definitional unfolding of `antiJacobsthalDFAO`. -/
theorem antiJacobsthalDFAO_def :
    antiJacobsthalDFAO =
      { step := ![![0, 0, 1], ![0, 2, 1], ![0, 3, 1], ![0, 2, 2]]
        start := 0
        output := ![1, 2, 0, 3] } :=
  (rfl)

/-- Initial state of `antiJacobsthalDFAO`. -/
@[simp]
theorem antiJacobsthalDFAO_start : antiJacobsthalDFAO.start = 0 :=
  (rfl)

/-- Transition function of `antiJacobsthalDFAO`. -/
theorem antiJacobsthalDFAO_step (q : Fin 4) (d : Fin 3) :
    antiJacobsthalDFAO.step q d =
      (![![0, 0, 1], ![0, 2, 1], ![0, 3, 1], ![0, 2, 2]] : Fin 4 → Fin 3 → Fin 4) q d :=
  (rfl)

/-- Output function of `antiJacobsthalDFAO`. -/
theorem antiJacobsthalDFAO_output (q : Fin 4) :
    antiJacobsthalDFAO.output q = (![1, 2, 0, 3] : Fin 4 → ℕ) q :=
  (rfl)

private def antiJacState (n : ℕ) : Fin 4 :=
  antiJacobsthalDFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)

private lemma antiJacState_mul_add (q : ℕ) (d : Fin 3) :
    antiJacState (3 * q + d.1) = antiJacobsthalDFAO.step (antiJacState q) d :=
  dfao_eval_mul_add (by decide : 2 ≤ 3) antiJacobsthalDFAO (by rfl) q d

private def antiJacA (n : ℕ) : ℕ :=
  7 * n + 3 + antiJacobsthalDFAO.output (antiJacState n)

private def antiJacB1 (n : ℕ) : ℕ :=
  antiJacA n / 3

private def antiJacB2 (n : ℕ) : ℕ :=
  antiJacA n - 2 * antiJacB1 n

private def antiJacB (i : ℕ) : ℕ :=
  if i % 2 = 0 then antiJacB1 (i / 2) else antiJacB2 (i / 2)

private def antiJacOffA (s : Fin 4) : ℕ :=
  3 + antiJacobsthalDFAO.output s

private def antiJacOffB1 (s : Fin 4) (d : Fin 3) : ℕ :=
  (7 * d.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step s d)) / 3

private def antiJacOffB2 (s : Fin 4) (d : Fin 3) : ℕ :=
  7 * d.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step s d) - 2 * antiJacOffB1 s d

private lemma antiJacA_eq_off (q : ℕ) :
    antiJacA q = 7 * q + antiJacOffA (antiJacState q) := by
  dsimp only [antiJacA, antiJacOffA]; omega

private lemma antiJacB1_mul_add_eq (q : ℕ) (d : Fin 3) :
    antiJacB1 (3 * q + d.1) = 7 * q + antiJacOffB1 (antiJacState q) d := by
  dsimp only [antiJacB1, antiJacA, antiJacOffB1]
  rw [antiJacState_mul_add q d,
    show 7 * (3 * q + d.1) + 3 +
        antiJacobsthalDFAO.output (antiJacobsthalDFAO.step (antiJacState q) d) =
      (7 * d.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step (antiJacState q) d)) +
        3 * (7 * q) by ring,
    Nat.add_mul_div_left _ _ (by decide)]
  omega

private lemma antiJacB2_mul_add_eq (q : ℕ) (d : Fin 3) :
    antiJacB2 (3 * q + d.1) = 7 * q + antiJacOffB2 (antiJacState q) d := by
  dsimp only [antiJacB2, antiJacA, antiJacOffB2]
  rw [antiJacState_mul_add q d]
  have h1 := antiJacB1_mul_add_eq q d
  have hle : 2 * antiJacOffB1 (antiJacState q) d ≤
      7 * d.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step (antiJacState q) d) := by
    have hchk : ∀ (s : Fin 4) (d : Fin 3),
        2 * antiJacOffB1 s d ≤
          7 * d.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step s d) := by
      decide
    exact hchk (antiJacState q) d
  rw [h1]
  omega

private lemma isAntiRecurrence_antiJac :
    IsAntiRecurrence (![2, 1] : Fin 2 → ℕ) antiJacA antiJacB := by
  have hcomp : AreComplementary antiJacA antiJacB := by
    refine areComplementary_of_finite_offsets (S := 7) (T := 3) (by decide) (by decide)
      antiJacState antiJacOffA antiJacOffB1 antiJacOffB2
      antiJacA_eq_off antiJacB1_mul_add_eq antiJacB2_mul_add_eq ?_ ?_ ?_
    · decide
    · decide
    · decide
  refine IsAntiRecurrence.intro hcomp fun n ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, Nat.add_zero, one_mul]
  dsimp only [antiJacB]
  rw [interleave_two_mul, interleave_two_mul_add_one]
  dsimp only [antiJacB1, antiJacB2]
  omega

private lemma antiJac_unique :
    antiJacA = antiRecSeq (![2, 1] : Fin 2 → ℕ) ∧
      antiJacB = nonAntiRecSeq (![2, 1] : Fin 2 → ℕ) :=
  antiRecSeq_unique (by decide : 2 ≤ 2) (by decide) isAntiRecurrence_antiJac

/-- Exact 4-state MSD 3-DFAO formula for the anti-Jacobsthal sequence `antiRecSeq ![2, 1]`
(Theorem 5). -/
theorem antiJacobsthal_eq_dfao (n : ℕ) :
    antiRecSeq (![2, 1] : Fin 2 → ℕ) n =
      7 * n + 3 +
        antiJacobsthalDFAO.output
          (antiJacobsthalDFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)) :=
  (congrFun antiJac_unique.1 n).symm

/-- Every `3 * n`-indexed anti-Jacobsthal term lies on the arithmetic progression $4 + 21n$. -/
theorem antiJacobsthal_three_mul (n : ℕ) :
    antiRecSeq (![2, 1] : Fin 2 → ℕ) (3 * n) = 4 + 21 * n := by
  rw [antiJacobsthal_eq_dfao]
  have hst : antiJacState (3 * n) = antiJacobsthalDFAO.step (antiJacState n) 0 :=
    antiJacState_mul_add n 0
  have hout : antiJacobsthalDFAO.output (antiJacState (3 * n)) = 1 := by
    rw [hst]
    generalize antiJacState n = s
    fin_cases s <;> rfl
  change 7 * (3 * n) + 3 + antiJacobsthalDFAO.output (antiJacState (3 * n)) = 4 + 21 * n
  rw [hout]
  omega

/-- No anti-Jacobsthal term is divisible by `3`. -/
theorem antiJacobsthal_not_three_dvd (n : ℕ) :
    ¬ 3 ∣ antiRecSeq (![2, 1] : Fin 2 → ℕ) n := by
  rw [← antiJac_unique.1]
  let q := n / 3
  let r : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩
  have hqr : n = 3 * q + r.1 := (Nat.div_add_mod n 3).symm
  rw [hqr]
  dsimp only [antiJacA]
  rw [antiJacState_mul_add q r]
  have hmod :
      (7 * r.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step (antiJacState q) r)) %
          3 ≠ 0 := by
    have hchk : ∀ (s : Fin 4) (r : Fin 3),
        (7 * r.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step s r)) % 3 ≠ 0 := by
      decide
    exact hchk (antiJacState q) r
  omega

/-- Formula $B_{n+1}^1 = \lfloor A_{n+1} / 3 \rfloor$ for the first non-anti-Jacobsthal
subsequence. -/
theorem antiJacobsthal_bSubseq_zero_eq (n : ℕ) :
    BSubseq 2 (nonAntiRecSeq (![2, 1] : Fin 2 → ℕ)) 0 n =
      antiRecSeq (![2, 1] : Fin 2 → ℕ) n / 3 := by
  rw [bSubseq_def, ← antiJac_unique.2, ← antiJac_unique.1]
  dsimp only [antiJacB]
  rw [Fin.val_zero, Nat.add_zero, interleave_two_mul]
  rfl

/-- Formula $B_{n+1}^2 = A_{n+1} - 2 B_{n+1}^1$ for the second non-anti-Jacobsthal
subsequence. -/
theorem antiJacobsthal_bSubseq_one_eq (n : ℕ) :
    BSubseq 2 (nonAntiRecSeq (![2, 1] : Fin 2 → ℕ)) 1 n =
      antiRecSeq (![2, 1] : Fin 2 → ℕ) n -
        2 * BSubseq 2 (nonAntiRecSeq (![2, 1] : Fin 2 → ℕ)) 0 n := by
  rw [antiJacobsthal_bSubseq_zero_eq, bSubseq_def, ← antiJac_unique.2, ← antiJac_unique.1]
  dsimp only [antiJacB]
  rw [Fin.val_one, interleave_two_mul_add_one]
  rfl

/-- Kimberling's bounds (`\label{eq:2a}`, Theorem 5) for the anti-Jacobsthal sequence and its
complementary subsequences. -/
theorem antiJacobsthal_kimberling_bounds (n : ℕ) :
    (0 ≤ (antiRecSeq (![2, 1] : Fin 2 → ℕ) n : ℤ) - 7 * (n + 1) + 4 ∧
      (antiRecSeq (![2, 1] : Fin 2 → ℕ) n : ℤ) - 7 * (n + 1) + 4 ≤ 3) ∧
    (0 ≤ 3 * (BSubseq 2 (nonAntiRecSeq (![2, 1] : Fin 2 → ℕ)) 0 n : ℤ) - 7 * (n + 1) + 6 ∧
      3 * (BSubseq 2 (nonAntiRecSeq (![2, 1] : Fin 2 → ℕ)) 0 n : ℤ) - 7 * (n + 1) + 6 ≤ 4) ∧
    (0 ≤ 3 * (BSubseq 2 (nonAntiRecSeq (![2, 1] : Fin 2 → ℕ)) 1 n : ℤ) - 7 * (n + 1) + 2 ∧
      3 * (BSubseq 2 (nonAntiRecSeq (![2, 1] : Fin 2 → ℕ)) 1 n : ℤ) - 7 * (n + 1) + 2 ≤ 3) := by
  rw [antiJacobsthal_bSubseq_one_eq, antiJacobsthal_bSubseq_zero_eq, ← antiJac_unique.1]
  let q := n / 3
  let r : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩
  have hqr : n = 3 * q + r.1 := (Nat.div_add_mod n 3).symm
  rw [hqr]
  have hA : antiJacA (3 * q + r.1) =
      21 * q + 7 * r.1 + 3 +
        antiJacobsthalDFAO.output (antiJacobsthalDFAO.step (antiJacState q) r) := by
    dsimp only [antiJacA]; rw [antiJacState_mul_add q r]; omega
  have hB1 : antiJacA (3 * q + r.1) / 3 = 7 * q + antiJacOffB1 (antiJacState q) r :=
    antiJacB1_mul_add_eq q r
  have hB2 : antiJacA (3 * q + r.1) - 2 * (antiJacA (3 * q + r.1) / 3) =
      7 * q + antiJacOffB2 (antiJacState q) r :=
    antiJacB2_mul_add_eq q r
  have hbnds :
      (0 ≤ (7 * r.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step (antiJacState q) r) :
          ℤ) - 7 * (r.1 + 1) + 4 ∧
        (7 * r.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step (antiJacState q) r) :
          ℤ) - 7 * (r.1 + 1) + 4 ≤ 3) ∧
      (0 ≤ 3 * (antiJacOffB1 (antiJacState q) r : ℤ) - 7 * (r.1 + 1) + 6 ∧
        3 * (antiJacOffB1 (antiJacState q) r : ℤ) - 7 * (r.1 + 1) + 6 ≤ 4) ∧
      (0 ≤ 3 * (antiJacOffB2 (antiJacState q) r : ℤ) - 7 * (r.1 + 1) + 2 ∧
        3 * (antiJacOffB2 (antiJacState q) r : ℤ) - 7 * (r.1 + 1) + 2 ≤ 3) := by
    have hchk : ∀ (s : Fin 4) (r : Fin 3),
        (0 ≤ (7 * r.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step s r) : ℤ) -
            7 * (r.1 + 1) + 4 ∧
          (7 * r.1 + 3 + antiJacobsthalDFAO.output (antiJacobsthalDFAO.step s r) : ℤ) -
            7 * (r.1 + 1) + 4 ≤ 3) ∧
        (0 ≤ 3 * (antiJacOffB1 s r : ℤ) - 7 * (r.1 + 1) + 6 ∧
          3 * (antiJacOffB1 s r : ℤ) - 7 * (r.1 + 1) + 6 ≤ 4) ∧
        (0 ≤ 3 * (antiJacOffB2 s r : ℤ) - 7 * (r.1 + 1) + 2 ∧
          3 * (antiJacOffB2 s r : ℤ) - 7 * (r.1 + 1) + 2 ≤ 3) := by
      decide
    exact hchk (antiJacState q) r
  rw [hB2, hB1, hA]
  omega

private def modThreeDFAO : TauCeti.DFAO (Fin 3) (Fin 3) ℕ where
  step _ d := d
  start := 0
  output q := q.1

private lemma modThreeDFAO_eq (n : ℕ) :
    modThreeDFAO.output (modThreeDFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)) =
      n % 3 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [dfao_eval_zero]; rfl
  · let q := n / 3
    let r : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩
    have hqr : n = 3 * q + r.1 := (Nat.div_add_mod n 3).symm
    conv_lhs => rw [hqr]
    rw [dfao_eval_mul_add (by decide : 2 ≤ 3) modThreeDFAO (by rfl) q r]
    rfl

/-- The shifted anti-Jacobsthal sequence $n \mapsto A_{n+1} - 7(n + 1)$ is 3-automatic. -/
theorem isAutomatic_antiJacobsthal :
    TauCeti.IsAutomatic 3
      (fun n : ℕ ↦ (antiRecSeq (![2, 1] : Fin 2 → ℕ) n : ℤ) - 7 * (n + 1)) := by
  rw [TauCeti.isAutomatic_iff_exists_dfao_reverse]
  refine ⟨Fin 4, inferInstance, antiJacobsthalDFAO.mapOutput (fun x ↦ (x : ℤ) - 4), fun n ↦ ?_⟩
  simp only [TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.mapOutput_output]
  have h := antiJacobsthal_eq_dfao n
  omega

/-- The shifted first non-anti-Jacobsthal subsequence $n \mapsto 3 B_{n+1}^1 - 7(n + 1)$ is
3-automatic. -/
theorem isAutomatic_antiJacobsthal_bSubseq_zero :
    TauCeti.IsAutomatic 3
      (fun n : ℕ ↦
        3 * (BSubseq 2 (nonAntiRecSeq (![2, 1] : Fin 2 → ℕ)) 0 n : ℤ) - 7 * (n + 1)) := by
  rw [TauCeti.isAutomatic_iff_exists_dfao_reverse]
  refine ⟨Fin 4 × Fin 3, inferInstance,
    (antiJacobsthalDFAO.prod modThreeDFAO).mapOutput
      (fun p ↦ (p.1 : ℤ) - 4 - (((p.2 + p.1) % 3 : ℕ) : ℤ)), fun n ↦ ?_⟩
  simp only [TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.mapOutput_output,
    TauCeti.DFAO.eval_prod, TauCeti.DFAO.prod_output]
  rw [antiJacobsthal_bSubseq_zero_eq, antiJacobsthal_eq_dfao, modThreeDFAO_eq]
  change 3 * ((7 * n + 3 + antiJacobsthalDFAO.output (antiJacState n)) / 3 : ℤ) -
      7 * (n + 1) =
    (antiJacobsthalDFAO.output (antiJacState n) : ℤ) - 4 -
      (((n % 3 + antiJacobsthalDFAO.output (antiJacState n)) % 3 : ℕ) : ℤ)
  omega

/-- The shifted second non-anti-Jacobsthal subsequence $n \mapsto 3 B_{n+1}^2 - 7(n + 1)$ is
3-automatic. -/
theorem isAutomatic_antiJacobsthal_bSubseq_one :
    TauCeti.IsAutomatic 3
      (fun n : ℕ ↦
        3 * (BSubseq 2 (nonAntiRecSeq (![2, 1] : Fin 2 → ℕ)) 1 n : ℤ) - 7 * (n + 1)) := by
  rw [TauCeti.isAutomatic_iff_exists_dfao_reverse]
  refine ⟨Fin 4 × Fin 3, inferInstance,
    (antiJacobsthalDFAO.prod modThreeDFAO).mapOutput
      (fun p ↦ (p.1 : ℤ) - 4 + 2 * (((p.2 + p.1) % 3 : ℕ) : ℤ)), fun n ↦ ?_⟩
  simp only [TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.mapOutput_output,
    TauCeti.DFAO.eval_prod, TauCeti.DFAO.prod_output]
  rw [antiJacobsthal_bSubseq_one_eq, antiJacobsthal_bSubseq_zero_eq, antiJacobsthal_eq_dfao,
    modThreeDFAO_eq]
  change 3 * ((7 * n + 3 + antiJacobsthalDFAO.output (antiJacState n) -
      2 * ((7 * n + 3 + antiJacobsthalDFAO.output (antiJacState n)) / 3) : ℕ) : ℤ) -
      7 * (n + 1) =
    (antiJacobsthalDFAO.output (antiJacState n) : ℤ) - 4 +
      2 * (((n % 3 + antiJacobsthalDFAO.output (antiJacState n)) % 3 : ℕ) : ℤ)
  omega

end AntiJacobsthal

/-! ### Section 4: The 3-rusty sequence (`a = ![1, 3]`) -/

section RustyThree

/-- The 6-state MSD 4-DFAO for $A_{n+1} - 9n - 4$ of the 3-rusty sequence `![1, 3]`
(Section 4, Fig. `\label{fig:a13}`, `S13new.png`). -/
def rustyThreeDFAO : TauCeti.DFAO (Fin 4) (Fin 6) ℕ where
  step := ![![0, 1, 2, 3], ![0, 1, 3, 3], ![0, 1, 4, 3], ![0, 1, 2, 0],
    ![0, 1, 2, 5], ![0, 4, 4, 3]]
  start := 0
  output := ![3, 2, 1, 4, 5, 0]

/-- Definitional unfolding of `rustyThreeDFAO`. -/
theorem rustyThreeDFAO_def :
    rustyThreeDFAO =
      { step := ![![0, 1, 2, 3], ![0, 1, 3, 3], ![0, 1, 4, 3], ![0, 1, 2, 0],
          ![0, 1, 2, 5], ![0, 4, 4, 3]]
        start := 0
        output := ![3, 2, 1, 4, 5, 0] } :=
  (rfl)

/-- Initial state of `rustyThreeDFAO`. -/
@[simp]
theorem rustyThreeDFAO_start : rustyThreeDFAO.start = 0 :=
  (rfl)

/-- Transition function of `rustyThreeDFAO`. -/
theorem rustyThreeDFAO_step (q : Fin 6) (d : Fin 4) :
    rustyThreeDFAO.step q d =
      (![![0, 1, 2, 3], ![0, 1, 3, 3], ![0, 1, 4, 3], ![0, 1, 2, 0],
          ![0, 1, 2, 5], ![0, 4, 4, 3]] : Fin 6 → Fin 4 → Fin 6) q d :=
  (rfl)

/-- Output function of `rustyThreeDFAO`. -/
theorem rustyThreeDFAO_output (q : Fin 6) :
    rustyThreeDFAO.output q = (![3, 2, 1, 4, 5, 0] : Fin 6 → ℕ) q :=
  (rfl)

private def rustyThreeState (n : ℕ) : Fin 6 :=
  rustyThreeDFAO.eval (((Nat.digits 4 n).map (Fin.ofNat 4)).reverse)

private lemma rustyThreeState_mul_add (q : ℕ) (d : Fin 4) :
    rustyThreeState (4 * q + d.1) = rustyThreeDFAO.step (rustyThreeState q) d :=
  dfao_eval_mul_add (by decide : 2 ≤ 4) rustyThreeDFAO (by rfl) q d

private def rustyThreeA (n : ℕ) : ℕ :=
  9 * n + 4 + rustyThreeDFAO.output (rustyThreeState n)

private def rustyThreeB2 (n : ℕ) : ℕ :=
  (rustyThreeA n + 2) / 4

private def rustyThreeB1 (n : ℕ) : ℕ :=
  rustyThreeA n - 3 * rustyThreeB2 n

private def rustyThreeB (i : ℕ) : ℕ :=
  if i % 2 = 0 then rustyThreeB1 (i / 2) else rustyThreeB2 (i / 2)

private def rustyThreeOffA (s : Fin 6) : ℕ :=
  4 + rustyThreeDFAO.output s

private def rustyThreeOffB2 (s : Fin 6) (d : Fin 4) : ℕ :=
  (9 * d.1 + 6 + rustyThreeDFAO.output (rustyThreeDFAO.step s d)) / 4

private def rustyThreeOffB1 (s : Fin 6) (d : Fin 4) : ℕ :=
  9 * d.1 + 4 + rustyThreeDFAO.output (rustyThreeDFAO.step s d) - 3 * rustyThreeOffB2 s d

private lemma rustyThreeA_eq_off (q : ℕ) :
    rustyThreeA q = 9 * q + rustyThreeOffA (rustyThreeState q) := by
  dsimp only [rustyThreeA, rustyThreeOffA]; omega

private lemma rustyThreeB2_mul_add_eq (q : ℕ) (d : Fin 4) :
    rustyThreeB2 (4 * q + d.1) = 9 * q + rustyThreeOffB2 (rustyThreeState q) d := by
  dsimp only [rustyThreeB2, rustyThreeA, rustyThreeOffB2]
  rw [rustyThreeState_mul_add q d,
    show 9 * (4 * q + d.1) + 4 +
        rustyThreeDFAO.output (rustyThreeDFAO.step (rustyThreeState q) d) + 2 =
      (9 * d.1 + 6 + rustyThreeDFAO.output (rustyThreeDFAO.step (rustyThreeState q) d)) +
        4 * (9 * q) by ring,
    Nat.add_mul_div_left _ _ (by decide)]
  omega

private lemma rustyThreeB1_mul_add_eq (q : ℕ) (d : Fin 4) :
    rustyThreeB1 (4 * q + d.1) = 9 * q + rustyThreeOffB1 (rustyThreeState q) d := by
  dsimp only [rustyThreeB1, rustyThreeA, rustyThreeOffB1]
  rw [rustyThreeState_mul_add q d]
  have h2 := rustyThreeB2_mul_add_eq q d
  have hle : 3 * rustyThreeOffB2 (rustyThreeState q) d ≤
      9 * d.1 + 4 + rustyThreeDFAO.output (rustyThreeDFAO.step (rustyThreeState q) d) := by
    have hchk : ∀ (s : Fin 6) (d : Fin 4),
        3 * rustyThreeOffB2 s d ≤
          9 * d.1 + 4 + rustyThreeDFAO.output (rustyThreeDFAO.step s d) := by
      decide
    exact hchk (rustyThreeState q) d
  rw [h2]
  omega

private lemma isAntiRecurrence_rustyThree :
    IsAntiRecurrence (![1, 3] : Fin 2 → ℕ) rustyThreeA rustyThreeB := by
  have hcomp : AreComplementary rustyThreeA rustyThreeB := by
    refine areComplementary_of_finite_offsets (S := 9) (T := 4) (by decide) (by decide)
      rustyThreeState rustyThreeOffA rustyThreeOffB1 rustyThreeOffB2
      rustyThreeA_eq_off rustyThreeB1_mul_add_eq rustyThreeB2_mul_add_eq ?_ ?_ ?_
    · decide
    · decide
    · decide
  refine IsAntiRecurrence.intro hcomp fun n ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, Nat.add_zero, one_mul]
  dsimp only [rustyThreeB]
  rw [interleave_two_mul, interleave_two_mul_add_one]
  dsimp only [rustyThreeB1, rustyThreeB2]
  have hge : 4 ≤ rustyThreeA n := by dsimp only [rustyThreeA]; omega
  omega

private lemma rustyThree_unique :
    rustyThreeA = antiRecSeq (![1, 3] : Fin 2 → ℕ) ∧
      rustyThreeB = nonAntiRecSeq (![1, 3] : Fin 2 → ℕ) :=
  antiRecSeq_unique (by decide : 2 ≤ 2) (by decide) isAntiRecurrence_rustyThree

/-- Exact 6-state MSD 4-DFAO formula for the 3-rusty sequence `antiRecSeq ![1, 3]`. -/
theorem rustyThree_eq_dfao (n : ℕ) :
    antiRecSeq (![1, 3] : Fin 2 → ℕ) n =
      9 * n + 4 +
        rustyThreeDFAO.output
          (rustyThreeDFAO.eval (((Nat.digits 4 n).map (Fin.ofNat 4)).reverse)) :=
  (congrFun rustyThree_unique.1 n).symm

/-- Every `4 * n`-indexed 3-rusty term lies on the arithmetic progression $7 + 36n$. -/
theorem rustyThree_four_mul (n : ℕ) :
    antiRecSeq (![1, 3] : Fin 2 → ℕ) (4 * n) = 7 + 36 * n := by
  rw [rustyThree_eq_dfao]
  have hst : rustyThreeState (4 * n) = rustyThreeDFAO.step (rustyThreeState n) 0 :=
    rustyThreeState_mul_add n 0
  have hout : rustyThreeDFAO.output (rustyThreeState (4 * n)) = 3 := by
    rw [hst]
    generalize rustyThreeState n = s
    fin_cases s <;> rfl
  change 9 * (4 * n) + 4 + rustyThreeDFAO.output (rustyThreeState (4 * n)) = 7 + 36 * n
  rw [hout]
  omega

/-- Formula $B_{n+1}^2 = \lfloor (A_{n+1} + 2) / 4 \rfloor$ for the second non-3-rusty
subsequence. -/
theorem rustyThree_bSubseq_one_eq (n : ℕ) :
    BSubseq 2 (nonAntiRecSeq (![1, 3] : Fin 2 → ℕ)) 1 n =
      (antiRecSeq (![1, 3] : Fin 2 → ℕ) n + 2) / 4 := by
  rw [bSubseq_def, ← rustyThree_unique.2, ← rustyThree_unique.1]
  dsimp only [rustyThreeB]
  rw [Fin.val_one, interleave_two_mul_add_one]
  rfl

/-- Formula $B_{n+1}^1 = A_{n+1} - 3 B_{n+1}^2$ for the first non-3-rusty subsequence. -/
theorem rustyThree_bSubseq_zero_eq (n : ℕ) :
    BSubseq 2 (nonAntiRecSeq (![1, 3] : Fin 2 → ℕ)) 0 n =
      antiRecSeq (![1, 3] : Fin 2 → ℕ) n -
        3 * BSubseq 2 (nonAntiRecSeq (![1, 3] : Fin 2 → ℕ)) 1 n := by
  rw [rustyThree_bSubseq_one_eq, bSubseq_def, ← rustyThree_unique.2, ← rustyThree_unique.1]
  dsimp only [rustyThreeB]
  rw [Fin.val_zero, Nat.add_zero, interleave_two_mul]
  rfl

/-- The shifted 3-rusty sequence $n \mapsto A_{n+1} - 9(n + 1)$ is 4-automatic. -/
theorem isAutomatic_rustyThree :
    TauCeti.IsAutomatic 4
      (fun n : ℕ ↦ (antiRecSeq (![1, 3] : Fin 2 → ℕ) n : ℤ) - 9 * (n + 1)) := by
  rw [TauCeti.isAutomatic_iff_exists_dfao_reverse]
  refine ⟨Fin 6, inferInstance, rustyThreeDFAO.mapOutput (fun x ↦ (x : ℤ) - 5), fun n ↦ ?_⟩
  simp only [TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.mapOutput_output]
  have h := rustyThree_eq_dfao n
  omega

end RustyThree

end Papers.arxiv_2506_13337
