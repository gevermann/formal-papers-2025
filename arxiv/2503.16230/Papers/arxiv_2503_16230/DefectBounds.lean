module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.ModulatedLaplace

import Mathlib.Analysis.PSeries

/-!
# Periodic Laplace Bounds, Defect Excess, and Integral Decay Estimates

This module develops periodic closed forms (`perF`, `perQUnit`, `totalLaplace_periodic`), uniform
`L^∞` Laplace bounds on modulated block prefixes (`maxLaplace_modulatedPrefix_le`), two-segment and
three-segment algebraic decoupling error bounds (`twoSeg_excess_bound`, `threeSeg_open_bound`),
and the power-law Laplace integral decay estimate `O(L ^ (-p))` (`laplace_decay_integral_bound`).

## Main declarations

* `perF`, `perQUnit`: normalized unit-cell forward polynomial and quadratic interaction energy per
  `2h`-period.
* `maxLaplace`, `maxLaplace_le_length`, `maxLaplace_periodic_le`, `maxLaplace_append_le`,
  `maxLaplace_modulatedPrefix_le`: uniform bounds on `|laplaceF|` and `|laplaceB|` independent of
  periodic block counts.
* `defectExcess`, `twoSeg_excess_bound`, `threeSeg_open_bound`: two-segment and three-segment
  exponentially small remainder bounds in terms of periodic segment lengths.
* `exp_div_one_sub_mono`, `laplace_decay_integral_bound`: general `O(L ^ (-p))` bound for Laplace
  integrals with geometric decay factor `exp (-α L) / (1 - exp (-α L))`.

## Source correspondence

* Compiled lines 412–529 and 567–592 of `BraCar.tex`
  (`arXiv:2503.16230v1`): periodic block summation and exponential-kernel error estimates in Lemma
  3.3 and Lemma 3.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

open MeasureTheory ProbabilityTheory Set

/-! ### Periodic segment identities -/

/-- Normalized single-block forward Laplace polynomial
`laplaceF (replicate h true) α / (1 + e^{-αh})`. -/
noncomputable def perF (h : ℕ) (α : ℝ) : ℝ :=
  laplaceF (List.replicate h true) α / (1 + Real.exp (-α * (h : ℕ)))

/-- Unfolding lemma for `perF`. -/
theorem perF_def (h : ℕ) (α : ℝ) :
    perF h α = laplaceF (List.replicate h true) α / (1 + Real.exp (-α * (h : ℕ))) := by rfl

/-- Nonnegativity and upper bound `0 ≤ perF h α ≤ h` for `0 ≤ α`. -/
theorem perF_bounds (h : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ perF h α ∧ perF h α ≤ h := by
  have hrep : 0 ≤ laplaceF (List.replicate h true) α ∧
      laplaceF (List.replicate h true) α ≤ h := by
    induction h with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, laplaceF_cons, isingSpin_true, Nat.cast_succ]
      have hexp1 : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact ⟨add_nonneg zero_le_one (mul_nonneg (Real.exp_pos _).le ih.1),
        by linarith [mul_le_mul hexp1 ih.2 ih.1 zero_le_one]⟩
  have hden : 1 ≤ 1 + Real.exp (-α * (h : ℕ)) := by linarith [Real.exp_pos (-α * (h : ℕ))]
  rw [perF_def]
  exact ⟨div_nonneg hrep.1 (by positivity),
    (div_le_div_of_nonneg_left hrep.1 zero_lt_one hden).trans (by linarith [hrep.2])⟩

/-- Closed-form forward Laplace polynomial for an even number `M` of alternating `h`-blocks. -/
theorem laplaceF_periodic (h : ℕ) {M : ℕ} (hM : Even M) (α : ℝ) :
    laplaceF (blocksBools true (List.replicate M h)) α =
      perF h α * (1 - Real.exp (-α * (M * h : ℕ))) := by
  obtain ⟨k, rfl⟩ := hM
  rw [show k + k = 2 * k by ring]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show List.replicate (2 * (k + 1)) h = [h, h] ++ List.replicate (2 * k) h by
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, List.replicate_add]; rfl, blocksBools_append]
    simp only [List.length_cons, List.length_nil, show Even 2 from ⟨1, rfl⟩, ↓reduceIte,
      laplaceF_append, blocksBools_length]
    have hhh : laplaceF (blocksBools true [h, h]) α =
        perF h α * (1 - Real.exp (-α * (2 * h : ℕ))) := by
      have hrep_f : List.replicate h false = (List.replicate h true).map (! ·) := by simp
      simp only [blocksBools_cons, Bool.not_true, Bool.not_false, blocksBools_nil,
        List.append_nil, laplaceF_append, List.length_replicate, hrep_f, laplaceF_map_not]
      rw [perF_def]
      have hden : 1 + Real.exp (-α * (h : ℕ)) ≠ 0 := by positivity
      rw [show Real.exp (-α * (2 * h : ℕ)) = Real.exp (-α * (h : ℕ)) ^ 2 by
        rw [← Real.exp_nat_mul]; push_cast; congr 1; ring]
      field_simp [hden]; ring
    have hexp_mul : Real.exp (-α * (2 * h : ℕ)) * Real.exp (-α * (2 * k * h : ℕ)) =
        Real.exp (-α * (2 * (k + 1) * h : ℕ)) := by rw [← Real.exp_add]; push_cast; congr 1; ring
    rw [hhh, show ([h, h] : List ℕ).sum = 2 * h by simp; ring, ih, ← hexp_mul]; ring

/-- Closed-form backward Laplace polynomial for an even number `M` of alternating `h`-blocks. -/
theorem laplaceB_periodic (h : ℕ) {M : ℕ} (hM : Even M) (α : ℝ) :
    laplaceB (blocksBools true (List.replicate M h)) α =
      -perF h α * (1 - Real.exp (-α * (M * h : ℕ))) := by
  have hr := congrArg List.reverse (blocksBools_reverse true (List.replicate M h))
  simp only [List.reverse_replicate, List.length_replicate, hM, ↓reduceIte,
    List.reverse_reverse, Bool.not_true] at hr
  have hnot := blocksBools_not true (List.replicate M h)
  simp only [Bool.not_true] at hnot
  rw [laplaceB_def, hr, hnot, laplaceF_map_not, laplaceF_periodic h hM]; ring

/-- Unit-period Laplace quadratic energy per pair of alternating `h`-blocks. -/
noncomputable def perQUnit (h : ℕ) (α : ℝ) : ℝ :=
  openQ (blocksBools true [h, h]) α -
    Real.exp (-α) * perF h α ^ 2 * (1 - Real.exp (-α * (2 * h : ℕ)))

/-- Unfolding lemma for `perQUnit`. -/
theorem perQUnit_def (h : ℕ) (α : ℝ) :
    perQUnit h α = openQ (blocksBools true [h, h]) α -
      Real.exp (-α) * perF h α ^ 2 * (1 - Real.exp (-α * (2 * h : ℕ))) := by rfl

/-- Closed-form open-chain quadratic Laplace form on `2 * k` alternating `h`-blocks. -/
theorem openQ_periodic (h k : ℕ) (α : ℝ) :
    openQ (blocksBools true (List.replicate (2 * k) h)) α =
      (k : ℝ) * perQUnit h α +
        Real.exp (-α) * perF h α ^ 2 * (1 - Real.exp (-α * (2 * k * h : ℕ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show List.replicate (2 * (k + 1)) h = [h, h] ++ List.replicate (2 * k) h by
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, List.replicate_add]; rfl, blocksBools_append]
    simp only [List.length_cons, List.length_nil, show Even 2 from ⟨1, rfl⟩, ↓reduceIte,
      openQ_append]
    have hb2 : laplaceB (blocksBools true [h, h]) α =
        -perF h α * (1 - Real.exp (-α * (2 * h : ℕ))) := laplaceB_periodic h (M := 2) ⟨1, rfl⟩ α
    have hf2k := laplaceF_periodic h (M := 2 * k) ⟨k, by ring⟩ α
    have hexp_mul : Real.exp (-α * (2 * h : ℕ)) * Real.exp (-α * (2 * k * h : ℕ)) =
        Real.exp (-α * (2 * (k + 1) * h : ℕ)) := by rw [← Real.exp_add]; push_cast; congr 1; ring
    rw [ih, hb2, hf2k, Nat.cast_succ, ← hexp_mul, perQUnit_def]; ring

/-- Closed-form total periodic Laplace kernel on `2 * k` alternating `h`-blocks (`0 < h, k`). -/
theorem totalLaplace_periodic {h k : ℕ} (hh : 0 < h) (hk : 0 < k) {α : ℝ} (hα : 0 < α) :
    totalLaplace (blocksBools true (List.replicate (2 * k) h)) α = (k : ℝ) * perQUnit h α := by
  have hev : Even (2 * k) := ⟨k, by ring⟩
  have hlen : (blocksBools true (List.replicate (2 * k) h)).length = 2 * k * h := by
    rw [blocksBools_length, List.sum_replicate, smul_eq_mul]
  have hpos : (0 : ℝ) < α * (2 * k * h : ℕ) := mul_pos hα (Nat.cast_pos.mpr (by positivity))
  have h1m : 1 - Real.exp (-α * (2 * k * h : ℕ)) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr hpos)).ne'
  rw [totalLaplace_def, hlen, openQ_periodic, laplaceB_periodic h hev, laplaceF_periodic h hev]
  field_simp [h1m]; ring

/-! ### Uniform Laplace bounds on modulated block prefixes -/

/-- Maximum modulus of the forward and backward Laplace polynomials of a spin list `S`. -/
noncomputable def maxLaplace (S : List Bool) (α : ℝ) : ℝ :=
  max |laplaceF S α| |laplaceB S α|

/-- Unfolding lemma for `maxLaplace`. -/
theorem maxLaplace_def (S : List Bool) (α : ℝ) :
    maxLaplace S α = max |laplaceF S α| |laplaceB S α| := by rfl

/-- Trivial length bound `maxLaplace S α ≤ S.length` for `0 ≤ α`. -/
theorem maxLaplace_le_length (S : List Bool) {α : ℝ} (hα : 0 ≤ α) :
    maxLaplace S α ≤ S.length := by
  have hf : ∀ L : List Bool, |laplaceF L α| ≤ L.length := fun L ↦ by
    induction L with
    | nil => simp
    | cons b xs ih =>
      simp only [laplaceF_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hexp1 : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [abs_add_le (isingSpin b) (Real.exp (-α) * laplaceF xs α), abs_isingSpin b,
        show |Real.exp (-α) * laplaceF xs α| = Real.exp (-α) * |laplaceF xs α| by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)],
        mul_le_mul hexp1 ih (abs_nonneg _) zero_le_one]
  rw [maxLaplace_def]
  exact max_le (hf S) (by simpa [laplaceB_def] using hf S.reverse)

/-- Periodicity-independent bound `maxLaplace ≤ h` for any even run of `h`-blocks. -/
theorem maxLaplace_periodic_le (h : ℕ) {M : ℕ} (hM : Even M) {α : ℝ} (hα : 0 ≤ α) :
    maxLaplace (blocksBools true (List.replicate M h)) α ≤ h := by
  obtain ⟨hp0, hple⟩ := perF_bounds h hα
  have hexp1 : Real.exp (-α * (M * h : ℕ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith [mul_nonneg hα (Nat.cast_nonneg (M * h))])
  have h1m0 : 0 ≤ 1 - Real.exp (-α * (M * h : ℕ)) := by linarith
  have h1m1 : 1 - Real.exp (-α * (M * h : ℕ)) ≤ 1 := by linarith [Real.exp_pos (-α * (M * h : ℕ))]
  have hprod : perF h α * (1 - Real.exp (-α * (M * h : ℕ))) ≤ h :=
    (mul_le_mul hple h1m1 h1m0 (Nat.cast_nonneg _)).trans (mul_one (h : ℝ)).le
  rw [maxLaplace_def]
  refine max_le ?_ ?_
  · rw [laplaceF_periodic h hM, abs_of_nonneg (mul_nonneg hp0 h1m0)]; exact hprod
  · rw [laplaceB_periodic h hM, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hp0 h1m0)]; exact hprod

/-- Subadditivity of `maxLaplace` under spin-list concatenation for `0 ≤ α`. -/
theorem maxLaplace_append_le (S₁ S₂ : List Bool) {α : ℝ} (hα : 0 ≤ α) :
    maxLaplace (S₁ ++ S₂) α ≤ maxLaplace S₁ α + maxLaplace S₂ α := by
  have hf : ∀ A B : List Bool, |laplaceF (A ++ B) α| ≤ |laplaceF A α| + |laplaceF B α| := by
    intro A B; rw [laplaceF_append]
    have hexp1 : Real.exp (-α * (A.length : ℕ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (by linarith [mul_nonneg hα (Nat.cast_nonneg A.length)])
    have hmul : Real.exp (-α * (A.length : ℕ)) * |laplaceF B α| ≤ |laplaceF B α| :=
      mul_le_of_le_one_left (abs_nonneg _) hexp1
    linarith [abs_add_le (laplaceF A α) (Real.exp (-α * (A.length : ℕ)) * laplaceF B α),
      show |Real.exp (-α * (A.length : ℕ)) * laplaceF B α| =
        Real.exp (-α * (A.length : ℕ)) * |laplaceF B α| by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]]
  rw [maxLaplace_def, maxLaplace_def, maxLaplace_def]
  refine max_le ((hf S₁ S₂).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  have hb : |laplaceB (S₁ ++ S₂) α| ≤ |laplaceB S₂ α| + |laplaceB S₁ α| := by
    simpa [laplaceB_def, List.reverse_append] using hf S₂.reverse S₁.reverse
  linarith [le_max_right |laplaceF S₁ α| |laplaceB S₁ α|,
    le_max_right |laplaceF S₂ α| |laplaceB S₂ α|]

private theorem maxLaplace_modulatedBlocks_acc_le (h : ℕ) {defects : List (List ℕ)}
    {periodicCounts : List ℕ} (hlen : defects.length = periodicCounts.length)
    (hD : ∀ D ∈ defects, Even D.length ∧ ∀ b ∈ D, 0 < b)
    (hM : ∀ M ∈ periodicCounts, Even M) {accM : ℕ} (hacc : Even accM) {α : ℝ} (hα : 0 ≤ α) :
    maxLaplace (blocksBools true (List.replicate accM h) ++
      blocksBools true (modulatedBlocks h defects periodicCounts)) α ≤
      ((defects.map List.sum).sum : ℝ) + (((defects.map List.sum).sum + 1 : ℕ) : ℝ) * h := by
  induction defects generalizing periodicCounts accM with
  | nil =>
    cases periodicCounts with
    | nil => simpa using maxLaplace_periodic_le h hacc hα
    | cons _ _ => simp at hlen
  | cons D ds ih =>
    cases periodicCounts with
    | nil => simp at hlen
    | cons M ms =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hDeven, hDpos⟩ := hD D (List.mem_cons_self ..)
      have hMeven : Even M := hM M (List.mem_cons_self ..)
      have hD_ds : ∀ D' ∈ ds, Even D'.length ∧ ∀ b ∈ D', 0 < b :=
        fun D' hD' ↦ hD D' (List.mem_cons_of_mem _ hD')
      have hM_ms : ∀ M' ∈ ms, Even M' := fun M' hM' ↦ hM M' (List.mem_cons_of_mem _ hM')
      have hevDM : Even (D ++ List.replicate M h).length := by
        rw [List.length_append, List.length_replicate]; exact hDeven.add hMeven
      have hcons : blocksBools true (modulatedBlocks h (D :: ds) (M :: ms)) =
          blocksBools true D ++ blocksBools true (List.replicate M h) ++
            blocksBools true (modulatedBlocks h ds ms) := by
        rw [modulatedBlocks_cons, blocksBools_append]; simp only [hevDM, ↓reduceIte]
        rw [blocksBools_append]; simp only [hDeven, ↓reduceIte]
      by_cases hDnil : D = []
      · subst hDnil
        have hmerge : blocksBools true (List.replicate accM h) ++
            blocksBools true (modulatedBlocks h ([] :: ds) (M :: ms)) =
            blocksBools true (List.replicate (accM + M) h) ++
              blocksBools true (modulatedBlocks h ds ms) := by
          rw [hcons, blocksBools_nil, List.nil_append, ← List.append_assoc]
          congr 1; rw [List.replicate_add, blocksBools_append]; simp [hacc]
        rw [hmerge]; simpa using ih hlen hD_ds hM_ms (hacc.add hMeven)
      · have hDsum_pos : 1 ≤ D.sum := by
          cases D with
          | nil => exact (hDnil rfl).elim
          | cons b _ => have := hDpos b (List.mem_cons_self ..); simp only [List.sum_cons]; omega
        have hih := ih hlen hD_ds hM_ms hMeven
        have hacc_le := maxLaplace_periodic_le h hacc hα
        have hD_le : maxLaplace (blocksBools true D) α ≤ D.sum := by
          simpa using maxLaplace_le_length (blocksBools true D) hα
        let Stail := blocksBools true (List.replicate M h) ++
          blocksBools true (modulatedBlocks h ds ms)
        rw [show blocksBools true (List.replicate accM h) ++
            blocksBools true (modulatedBlocks h (D :: ds) (M :: ms)) =
            blocksBools true (List.replicate accM h) ++ blocksBools true D ++ Stail by
          rw [hcons]; simp [Stail, List.append_assoc]]
        have htri : maxLaplace (blocksBools true (List.replicate accM h) ++
            blocksBools true D ++ Stail) α ≤ (h : ℝ) + D.sum + maxLaplace Stail α := by
          linarith [maxLaplace_append_le
            (blocksBools true (List.replicate accM h) ++ blocksBools true D) Stail hα,
            maxLaplace_append_le (blocksBools true (List.replicate accM h))
              (blocksBools true D) hα]
        have h1 : (1 : ℝ) ≤ D.sum := Nat.one_le_cast.mpr hDsum_pos
        have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
        have hcast1 : ((ds.map List.sum).sum + 1 : ℕ) = ((ds.map List.sum).sum : ℝ) + 1 := by
          push_cast; ring
        have hcast2 : (((D :: ds).map List.sum).sum : ℝ) =
            (D.sum : ℝ) + ((ds.map List.sum).sum : ℝ) := by
          rw [List.map_cons, List.sum_cons, Nat.cast_add]
        have hcast3 : (((D :: ds).map List.sum).sum + 1 : ℕ) =
            ((D.sum : ℝ) + ((ds.map List.sum).sum : ℝ) + 1) := by
          rw [Nat.cast_add, Nat.cast_one, hcast2]
        rw [hcast1] at hih; rw [hcast2, hcast3]; nlinarith

/-- Uniform `maxLaplace` bound on a modulated `h`-periodic prefix `modulatedBlocks ... ++ D_end`
depending only on `h` and the total defect size bound `D₀`. -/
theorem maxLaplace_modulatedPrefix_le (h D₀ : ℕ) {initDefects : List (List ℕ)}
    {initCounts : List ℕ} {D_end : List ℕ} (hlen : initDefects.length = initCounts.length)
    (hD : ∀ D ∈ initDefects, Even D.length ∧ ∀ b ∈ D, 0 < b)
    (hM : ∀ M ∈ initCounts, Even M)
    (hsum : (initDefects.map List.sum).sum + D_end.sum ≤ D₀) {α : ℝ} (hα : 0 ≤ α) :
    maxLaplace (blocksBools true (modulatedBlocks h initDefects initCounts ++ D_end)) α ≤
      (D₀ : ℝ) + ((D₀ + 1 : ℕ) : ℝ) * h := by
  have hev_init := modulatedBlocks_even_length h (fun D hD' ↦ (hD D hD').1) hM
  have hW : blocksBools true (modulatedBlocks h initDefects initCounts ++ D_end) =
      blocksBools true (modulatedBlocks h initDefects initCounts) ++ blocksBools true D_end := by
    rw [blocksBools_append]; simp only [hev_init, ↓reduceIte]
  have hinit := maxLaplace_modulatedBlocks_acc_le h hlen hD hM (accM := 0) ⟨0, rfl⟩ hα
  simp only [List.replicate_zero, blocksBools_nil, List.nil_append] at hinit
  have hDend : maxLaplace (blocksBools true D_end) α ≤ D_end.sum := by
    simpa using maxLaplace_le_length (blocksBools true D_end) hα
  have hsum_r : ((initDefects.map List.sum).sum : ℝ) + D_end.sum ≤ D₀ := by exact_mod_cast hsum
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  rw [hW]
  have htri := maxLaplace_append_le
    (blocksBools true (modulatedBlocks h initDefects initCounts)) (blocksBools true D_end) hα
  have hcast1 : (((initDefects.map List.sum).sum + 1 : ℕ) : ℝ) =
      ((initDefects.map List.sum).sum : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((D₀ + 1 : ℕ) : ℝ) = (D₀ : ℝ) + 1 := by push_cast; ring
  rw [hcast1] at hinit; rw [hcast2]; nlinarith

/-! ### Asymptotic defect excess and Laplace decay integral bound -/

/-- Asymptotic boundary interaction excess of a finite segment `W` adjacent to a semi-infinite
`h`-periodic chain. -/
noncomputable def defectExcess (h : ℕ) (W : List Bool) (α : ℝ) : ℝ :=
  Real.exp (-α) * perF h α ^ 2 * (1 - Real.exp (-α * (W.length : ℕ))) +
    Real.exp (-α) * perF h α * (laplaceB W α - laplaceF W α)

/-- Unfolding lemma for `defectExcess`. -/
theorem defectExcess_def (h : ℕ) (W : List Bool) (α : ℝ) :
    defectExcess h W α =
      Real.exp (-α) * perF h α ^ 2 * (1 - Real.exp (-α * (W.length : ℕ))) +
        Real.exp (-α) * perF h α * (laplaceB W α - laplaceF W α) := by rfl

private theorem twoSeg_alg_bound {H B e Φ PW BW z x : ℝ} (hH0 : 0 ≤ H) (hB0 : 0 ≤ B)
    (he0 : 0 < e) (hΦ0 : 0 ≤ Φ) (hΦH : Φ ≤ H) (hPW : |PW| ≤ B) (hBW : |BW| ≤ B)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hx0 : 0 < x) (hx1 : x < 1) :
    |(e * Φ ^ 2 * (1 - x) + e * BW * (Φ * (1 - x)) +
        e / (1 - z * x) * (-Φ * (1 - x) + x * BW) * (PW + z * (Φ * (1 - x)))) -
      (e * Φ ^ 2 * (1 - z) + e * Φ * (BW - PW))| ≤
      3 * (B + H) ^ 2 * (e * x / (1 - x)) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have h1mzx : 0 < 1 - z * x := by linarith [mul_le_of_le_one_left hx0.le hz1]
  have hid : (e * Φ ^ 2 * (1 - x) + e * BW * (Φ * (1 - x)) +
      e / (1 - z * x) * (-Φ * (1 - x) + x * BW) * (PW + z * (Φ * (1 - x)))) -
      (e * Φ ^ 2 * (1 - z) + e * Φ * (BW - PW)) =
      e * x * (-(1 - z) ^ 2 * Φ ^ 2 + (1 - z) * Φ * (PW - BW) + BW * PW) /
        (1 - z * x) := by
    have hinv : (1 - z * x) * (1 - z * x)⁻¹ = 1 := mul_inv_cancel₀ h1mzx.ne'
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc (e * Φ ^ 2 * (1 - x) + e * BW * (Φ * (1 - x)) +
          e * (1 - z * x)⁻¹ * (-Φ * (1 - x) + x * BW) * (PW + z * (Φ * (1 - x)))) -
          (e * Φ ^ 2 * (1 - z) + e * Φ * (BW - PW))
        = (e * Φ ^ 2 * (1 - x) + e * BW * (Φ * (1 - x)) -
            (e * Φ ^ 2 * (1 - z) + e * Φ * (BW - PW))) * ((1 - z * x) * (1 - z * x)⁻¹) +
            (e * (-Φ * (1 - x) + x * BW) * (PW + z * (Φ * (1 - x)))) * (1 - z * x)⁻¹ := by
          rw [hinv]; ring
      _ = ((e * Φ ^ 2 * (1 - x) + e * BW * (Φ * (1 - x)) -
              (e * Φ ^ 2 * (1 - z) + e * Φ * (BW - PW))) * (1 - z * x) +
            e * (-Φ * (1 - x) + x * BW) * (PW + z * (Φ * (1 - x)))) * (1 - z * x)⁻¹ := by
          ring
      _ = _ := by congr 1; ring
  have h1mz0 : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have h1mz1 : 1 - z ≤ 1 := by linarith
  have h1mz_sq : (1 - z) ^ 2 ≤ 1 := by nlinarith
  have hΦ2 : Φ ^ 2 ≤ H ^ 2 := by nlinarith
  have ht1 : |-(1 - z) ^ 2 * Φ ^ 2| ≤ H ^ 2 := by
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg (1 - z)) (sq_nonneg Φ))]
    exact (mul_le_of_le_one_left (sq_nonneg Φ) h1mz_sq).trans hΦ2
  have ht2 : |(1 - z) * Φ * (PW - BW)| ≤ 2 * H * B := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg h1mz0 hΦ0)]
    have hd : |PW - BW| ≤ 2 * B := by linarith [abs_sub PW BW]
    calc (1 - z) * Φ * |PW - BW| ≤ 1 * H * (2 * B) :=
          mul_le_mul (mul_le_mul h1mz1 hΦH hΦ0 zero_le_one) hd (abs_nonneg _) (by positivity)
      _ = 2 * H * B := by ring
  have ht3 : |BW * PW| ≤ B ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hBW hPW (abs_nonneg _) hB0
  have hnum : |-(1 - z) ^ 2 * Φ ^ 2 + (1 - z) * Φ * (PW - BW) + BW * PW| ≤
      3 * (B + H) ^ 2 := by
    have htri : |-(1 - z) ^ 2 * Φ ^ 2 + (1 - z) * Φ * (PW - BW) + BW * PW| ≤
        |-(1 - z) ^ 2 * Φ ^ 2| + |(1 - z) * Φ * (PW - BW)| + |BW * PW| := by
      linarith [abs_add_le (-(1 - z) ^ 2 * Φ ^ 2 + (1 - z) * Φ * (PW - BW)) (BW * PW),
        abs_add_le (-(1 - z) ^ 2 * Φ ^ 2) ((1 - z) * Φ * (PW - BW))]
    nlinarith [sq_nonneg (B + H)]
  rw [hid, abs_div, abs_mul, abs_mul, abs_of_pos he0, abs_of_pos hx0, abs_of_pos h1mzx]
  calc e * x * |-(1 - z) ^ 2 * Φ ^ 2 + (1 - z) * Φ * (PW - BW) + BW * PW| / (1 - z * x)
      ≤ e * x * (3 * (B + H) ^ 2) / (1 - x) := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hnum (by positivity)) h1mx
          (by linarith [mul_le_of_le_one_left hx0.le hz1])
    _ = 3 * (B + H) ^ 2 * (e * x / (1 - x)) := by ring

/-- Two-segment error estimate comparing `totalLaplace (W ++ V)` against `openQ W`, the periodic
bulk term, and `defectExcess h W`. -/
theorem twoSeg_excess_bound {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (W : List Bool)
    {B : ℝ} (hB : 0 ≤ B) {α : ℝ} (hα : 0 < α) (hW : maxLaplace W α ≤ B) :
    let V := blocksBools true (List.replicate (2 * k) h)
    let x := Real.exp (-α * (2 * k * h : ℕ))
    |totalLaplace (W ++ V) α - openQ W α - (k : ℝ) * perQUnit h α - defectExcess h W α| ≤
      3 * (B + h) ^ 2 * (Real.exp (-α) * x / (1 - x)) := by
  dsimp only
  have hev : Even (2 * k) := ⟨k, by ring⟩
  have hVlen : (blocksBools true (List.replicate (2 * k) h)).length = 2 * k * h := by
    rw [blocksBools_length, List.sum_replicate, smul_eq_mul]
  have hexp_WV : Real.exp (-α * ((W ++ blocksBools true (List.replicate (2 * k) h)).length : ℕ)) =
      Real.exp (-α * (W.length : ℕ)) * Real.exp (-α * (2 * k * h : ℕ)) := by
    rw [List.length_append, hVlen, Nat.cast_add, mul_add, Real.exp_add]
  rw [totalLaplace_def, defectExcess_def, openQ_append, laplaceF_append, laplaceB_append,
    openQ_periodic, laplaceF_periodic h hev, laplaceB_periodic h hev, hexp_WV, hVlen]
  rw [show ∀ o q a b c d : ℝ, (o + (q + a) + b + c) - o - q - d = (a + b + c) - d from
    fun _ _ _ _ _ _ ↦ by ring]
  obtain ⟨hΦ0, hΦh⟩ := perF_bounds h hα.le
  rw [maxLaplace_def] at hW
  exact twoSeg_alg_bound (Nat.cast_nonneg h) hB (Real.exp_pos _) hΦ0 hΦh
    ((le_max_left _ _).trans hW) ((le_max_right _ _).trans hW) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hα.le (Nat.cast_nonneg W.length)]))
    (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by
      rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hα (Nat.cast_pos.mpr (by positivity)))))

private theorem threeSeg_open_alg_bound {H BA_bd BU_bd e Φ PA BA PU BU zA zU x₁ : ℝ}
    (hH0 : 0 ≤ H) (hBA0 : 0 ≤ BA_bd) (hBU0 : 0 ≤ BU_bd) (he0 : 0 < e)
    (hΦ0 : 0 ≤ Φ) (hΦH : Φ ≤ H) (hBA : |BA| ≤ BA_bd) (hPU : |PU| ≤ BU_bd)
    (hzA0 : 0 ≤ zA) (hzA1 : zA ≤ 1) (hzU0 : 0 ≤ zU) (hzU1 : zU ≤ 1) (hx₁0 : 0 < x₁) :
    |(e * Φ ^ 2 * (1 - x₁) + e * BA * (Φ * (1 - x₁)) + e * (-Φ * (1 - x₁) + x₁ * BA) * PU +
        (e * Φ ^ 2 * (1 - zA * x₁ * zU) +
          e * Φ * ((BU + zU * (-Φ * (1 - x₁) + x₁ * BA)) -
            (PA + zA * (Φ * (1 - x₁)) + zA * x₁ * PU)))) -
      (e * Φ ^ 2 * (1 - zA) + e * Φ * (BA - PA)) -
      (e * Φ ^ 2 * (1 - zU) + e * Φ * (BU - PU))| ≤
      2 * (BA_bd + BU_bd + H) ^ 2 * (e * x₁) := by
  have hid : (e * Φ ^ 2 * (1 - x₁) + e * BA * (Φ * (1 - x₁)) +
      e * (-Φ * (1 - x₁) + x₁ * BA) * PU +
      (e * Φ ^ 2 * (1 - zA * x₁ * zU) +
        e * Φ * ((BU + zU * (-Φ * (1 - x₁) + x₁ * BA)) -
          (PA + zA * (Φ * (1 - x₁)) + zA * x₁ * PU)))) -
      (e * Φ ^ 2 * (1 - zA) + e * Φ * (BA - PA)) -
      (e * Φ ^ 2 * (1 - zU) + e * Φ * (BU - PU)) =
      e * x₁ * (-(1 - zA * (1 - zU)) * Φ ^ 2 - BA * Φ + (Φ + BA) * PU +
        zU * Φ * (Φ + BA) - zA * Φ * PU) := by ring
  have h1mz0 : 0 ≤ 1 - zA * (1 - zU) := by
    have : zA * (1 - zU) ≤ 1 * 1 := mul_le_mul hzA1 (by linarith) (by linarith) zero_le_one
    linarith
  have h1mz1 : 1 - zA * (1 - zU) ≤ 1 := by
    have : 0 ≤ zA * (1 - zU) := mul_nonneg hzA0 (by linarith)
    linarith
  have hΦ2 : Φ ^ 2 ≤ H ^ 2 := by nlinarith
  have hΦBA : |Φ + BA| ≤ H + BA_bd := by linarith [abs_add_le Φ BA, abs_of_nonneg hΦ0]
  have ht1 : |-(1 - zA * (1 - zU)) * Φ ^ 2| ≤ H ^ 2 := by
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg h1mz0 (sq_nonneg Φ))]
    exact (mul_le_of_le_one_left (sq_nonneg Φ) h1mz1).trans hΦ2
  have ht2 : |-BA * Φ| ≤ BA_bd * H := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hΦ0]; exact mul_le_mul hBA hΦH hΦ0 hBA0
  have ht3 : |(Φ + BA) * PU| ≤ (H + BA_bd) * BU_bd := by
    rw [abs_mul]; exact mul_le_mul hΦBA hPU (abs_nonneg _) (by linarith)
  have ht4 : |zU * Φ * (Φ + BA)| ≤ H * (H + BA_bd) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hzU0 hΦ0)]
    exact mul_le_mul ((mul_le_of_le_one_left hΦ0 hzU1).trans hΦH) hΦBA (abs_nonneg _) hH0
  have ht5 : |-zA * Φ * PU| ≤ H * BU_bd := by
    rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hzA0 hΦ0)]
    exact mul_le_mul ((mul_le_of_le_one_left hΦ0 hzA1).trans hΦH) hPU (abs_nonneg _) hH0
  have hnum : |-(1 - zA * (1 - zU)) * Φ ^ 2 - BA * Φ + (Φ + BA) * PU +
      zU * Φ * (Φ + BA) - zA * Φ * PU| ≤ 2 * (BA_bd + BU_bd + H) ^ 2 := by
    have htri : |-(1 - zA * (1 - zU)) * Φ ^ 2 - BA * Φ + (Φ + BA) * PU +
        zU * Φ * (Φ + BA) - zA * Φ * PU| ≤
        |-(1 - zA * (1 - zU)) * Φ ^ 2| + |-BA * Φ| + |(Φ + BA) * PU| +
          |zU * Φ * (Φ + BA)| + |-zA * Φ * PU| := by
      have hrew : -(1 - zA * (1 - zU)) * Φ ^ 2 - BA * Φ + (Φ + BA) * PU +
          zU * Φ * (Φ + BA) - zA * Φ * PU =
          (-(1 - zA * (1 - zU)) * Φ ^ 2) + (-BA * Φ) + ((Φ + BA) * PU) +
            (zU * Φ * (Φ + BA)) + (-zA * Φ * PU) := by ring
      rw [hrew]
      linarith [abs_add_le (-(1 - zA * (1 - zU)) * Φ ^ 2 + (-BA * Φ) + (Φ + BA) * PU +
          zU * Φ * (Φ + BA)) (-zA * Φ * PU),
        abs_add_le (-(1 - zA * (1 - zU)) * Φ ^ 2 + (-BA * Φ) + (Φ + BA) * PU) (zU * Φ * (Φ + BA)),
        abs_add_le (-(1 - zA * (1 - zU)) * Φ ^ 2 + (-BA * Φ)) ((Φ + BA) * PU),
        abs_add_le (-(1 - zA * (1 - zU)) * Φ ^ 2) (-BA * Φ)]
    nlinarith
  rw [hid, abs_mul, abs_mul, abs_of_pos he0, abs_of_pos hx₁0]
  calc e * x₁ * |-(1 - zA * (1 - zU)) * Φ ^ 2 - BA * Φ + (Φ + BA) * PU +
        zU * Φ * (Φ + BA) - zA * Φ * PU|
      ≤ e * x₁ * (2 * (BA_bd + BU_bd + H) ^ 2) :=
        mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = 2 * (BA_bd + BU_bd + H) ^ 2 * (e * x₁) := by ring

/-- Three-segment open-chain interaction estimate comparing `openQ (A ++ V₁ ++ U)` against the
isolated open chains and boundary defect excesses. -/
theorem threeSeg_open_bound {h k₁ : ℕ} (A U : List Bool) {B_A B_U : ℝ}
    (hBA0 : 0 ≤ B_A) (hBU0 : 0 ≤ B_U) {α : ℝ} (hα : 0 < α)
    (hA : maxLaplace A α ≤ B_A) (hU : maxLaplace U α ≤ B_U) :
    let V₁ := blocksBools true (List.replicate (2 * k₁) h)
    let x₁ := Real.exp (-α * (2 * k₁ * h : ℕ))
    |(openQ (A ++ V₁ ++ U) α - openQ A α - openQ U α - (k₁ : ℝ) * perQUnit h α +
        defectExcess h (A ++ V₁ ++ U) α) - (defectExcess h A α + defectExcess h U α)| ≤
      2 * (B_A + B_U + h) ^ 2 * (Real.exp (-α) * x₁) := by
  dsimp only
  let V₁ := blocksBools true (List.replicate (2 * k₁) h)
  have hev₁ : Even (2 * k₁) := ⟨k₁, by ring⟩
  have hV₁len : V₁.length = 2 * k₁ * h := by
    dsimp only [V₁]; rw [blocksBools_length, List.sum_replicate, smul_eq_mul]
  have hexp_AV1U : Real.exp (-α * ((A ++ V₁ ++ U).length : ℕ)) =
      Real.exp (-α * (A.length : ℕ)) * Real.exp (-α * (2 * k₁ * h : ℕ)) *
        Real.exp (-α * (U.length : ℕ)) := by
    simp only [List.length_append, hV₁len, Nat.cast_add, mul_add, Real.exp_add]
  have hexp_AV1 : Real.exp (-α * ((A ++ V₁).length : ℕ)) =
      Real.exp (-α * (A.length : ℕ)) * Real.exp (-α * (2 * k₁ * h : ℕ)) := by
    simp only [List.length_append, hV₁len, Nat.cast_add, mul_add, Real.exp_add]
  have hopen : openQ (A ++ V₁ ++ U) α =
      openQ A α + openQ V₁ α + Real.exp (-α) * laplaceB A α * laplaceF V₁ α + openQ U α +
        Real.exp (-α) * (laplaceB V₁ α + Real.exp (-α * (V₁.length : ℕ)) * laplaceB A α) *
          laplaceF U α := by
    rw [openQ_append (A ++ V₁) U, openQ_append A V₁, laplaceB_append A V₁]
  have hlapF : laplaceF (A ++ V₁ ++ U) α =
      laplaceF A α + Real.exp (-α * (A.length : ℕ)) * laplaceF V₁ α +
        Real.exp (-α * ((A ++ V₁).length : ℕ)) * laplaceF U α := by
    rw [laplaceF_append (A ++ V₁) U, laplaceF_append A V₁]
  have hlapB : laplaceB (A ++ V₁ ++ U) α =
      laplaceB U α + Real.exp (-α * (U.length : ℕ)) *
        (laplaceB V₁ α + Real.exp (-α * (V₁.length : ℕ)) * laplaceB A α) := by
    rw [laplaceB_append (A ++ V₁) U, laplaceB_append A V₁]
  rw [defectExcess_def, defectExcess_def, defectExcess_def, hopen, hlapF, hlapB,
    show openQ V₁ α = (k₁ : ℝ) * perQUnit h α +
      Real.exp (-α) * perF h α ^ 2 * (1 - Real.exp (-α * (2 * k₁ * h : ℕ))) from
      openQ_periodic h k₁ α,
    show laplaceF V₁ α = perF h α * (1 - Real.exp (-α * (2 * k₁ * h : ℕ))) from
      laplaceF_periodic h hev₁ α,
    show laplaceB V₁ α = -perF h α * (1 - Real.exp (-α * (2 * k₁ * h : ℕ))) from
      laplaceB_periodic h hev₁ α,
    hexp_AV1U, hexp_AV1, hV₁len]
  obtain ⟨hΦ0, hΦh⟩ := perF_bounds h hα.le
  rw [maxLaplace_def] at hA hU
  refine (Eq.le (congrArg abs (by ring))).trans
    (threeSeg_open_alg_bound (H := (h : ℝ)) (BA_bd := B_A) (BU_bd := B_U)
      (e := Real.exp (-α)) (Φ := perF h α) (PA := laplaceF A α) (BA := laplaceB A α)
      (PU := laplaceF U α) (BU := laplaceB U α) (zA := Real.exp (-α * (A.length : ℕ)))
      (zU := Real.exp (-α * (U.length : ℕ))) (x₁ := Real.exp (-α * (2 * k₁ * h : ℕ)))
      (Nat.cast_nonneg h) hBA0 hBU0 (Real.exp_pos _) hΦ0 hΦh
      ((le_max_right _ _).trans hA) ((le_max_left _ _).trans hU)
      (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hα.le (Nat.cast_nonneg A.length)]))
      (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hα.le (Nat.cast_nonneg U.length)]))
      (Real.exp_pos _))

/-- Monotonicity of `x ↦ x / (1 - x)` on `[0, 1)`. -/
theorem exp_div_one_sub_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    x / (1 - x) ≤ y / (1 - y) := by
  have h1my : 0 < 1 - y := sub_pos.mpr hy1
  exact div_le_div₀ (hx0.trans hxy) hxy h1my (by linarith)

/-- Power-law decay `O(L ^ (-p))` for Laplace integrals whose integrands obey an exponential
geometric bound `K * exp (-α) * exp (-α L) / (1 - exp (-α L))`. -/
theorem laplace_decay_integral_bound {p : ℝ} (hp : 1 < p) {L K : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun α : ℝ ↦ α ^ (p - 1) * f α) (Ioi 0))
    (hbound : ∀ α : ℝ, 0 < α →
      |f α| ≤ K * (Real.exp (-α) * Real.exp (-α * L) / (1 - Real.exp (-α * L)))) :
    |(2 / Real.Gamma p) * ∫ α : ℝ in Ioi 0, α ^ (p - 1) * f α| ≤
      2 * K * (∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p)) * L ^ (-p) := by
  let g : ℝ → ℝ := fun α ↦
    K * (α ^ (p - 1) * Real.exp (-α * (1 + L)) / (1 - Real.exp (-α * L)))
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrableOn_rpow_exp_div_one_sub hp (by positivity) hL).const_mul K
  have hnorm_le : ∀ α ∈ Ioi (0 : ℝ), ‖α ^ (p - 1) * f α‖ ≤ g α := by
    intro α (hα : 0 < α)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hα _)]
    have hexp : Real.exp (-α) * Real.exp (-α * L) = Real.exp (-α * (1 + L)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc α ^ (p - 1) * |f α|
        ≤ α ^ (p - 1) * (K * (Real.exp (-α) * Real.exp (-α * L) / (1 - Real.exp (-α * L)))) :=
          mul_le_mul_of_nonneg_left (hbound α hα) (Real.rpow_nonneg hα.le _)
      _ = g α := by dsimp [g]; rw [hexp]; ring
  have hint_le : |∫ α : ℝ in Ioi 0, α ^ (p - 1) * f α| ≤ ∫ α : ℝ in Ioi 0, g α := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hf.norm hg_int measurableSet_Ioi hnorm_le)
  have hg_val : (∫ α : ℝ in Ioi 0, g α) =
      K * (Real.Gamma p * ∑' k : ℕ, 1 / (1 + L + k * L) ^ p) := by
    dsimp only [g]; rw [integral_const_mul]; congr 1
    have ht := tsum_inv_add_mul_eq_integral hp (d := 1 + L) (N := L) (by positivity) hL
    have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [ht, mul_inv_cancel_left₀ hG]
  have hzeta_sum : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ p)) :=
    ((Real.summable_one_div_nat_add_rpow 1 p).mpr hp).congr fun _ ↦ by
      rw [abs_of_pos (by positivity)]
  have hterm_le : ∀ k : ℕ, 1 / (1 + L + k * L) ^ p ≤ L ^ (-p) * (1 / ((k + 1 : ℝ) ^ p)) := by
    intro k
    calc 1 / (1 + L + k * L) ^ p
        ≤ 1 / ((k + 1 : ℝ) * L) ^ p := one_div_le_one_div_of_le
          (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
      _ = L ^ (-p) * (1 / ((k + 1 : ℝ) ^ p)) := by
          rw [Real.mul_rpow (by positivity) hL.le, Real.rpow_neg hL.le]; field_simp
  have hprog_sum : Summable (fun k : ℕ ↦ 1 / (1 + L + k * L) ^ p) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le (hzeta_sum.mul_left (L ^ (-p)))
  have htsum_le : (∑' k : ℕ, 1 / (1 + L + k * L) ^ p) ≤
      L ^ (-p) * ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p) := by
    rw [← tsum_mul_left]; exact hprog_sum.tsum_le_tsum hterm_le (hzeta_sum.mul_left (L ^ (-p)))
  have hGpos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos (by linarith)
  rw [abs_mul, abs_of_pos (div_pos zero_lt_two hGpos)]
  calc (2 / Real.Gamma p) * |∫ α : ℝ in Ioi 0, α ^ (p - 1) * f α|
      ≤ (2 / Real.Gamma p) * ∫ α : ℝ in Ioi 0, g α :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 2 * K * ∑' k : ℕ, 1 / (1 + L + k * L) ^ p := by rw [hg_val]; field_simp [hGpos.ne']
    _ ≤ 2 * K * (L ^ (-p) * ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p)) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = 2 * K * (∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p)) * L ^ (-p) := by ring

end Papers.arxiv_2503_16230

end
