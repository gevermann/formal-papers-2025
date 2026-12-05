module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20618.BlockLowerBounds

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Sequential Offset Rademacher Lower Bounds (Theorem 1)

Formalization of Theorem 1 (`\label{thm: offset-lower-bound-2}`, `natarajan.tex:220-226`, proof
Appendix A.5 `L620-679`) for `arXiv:2509.20618v1`:

- **Finite-`n` Theorem 1 (`thm: offset-lower-bound-2`)**:
  `nonseqOffsetRademacher_lower_of_hasNonseqRealGappedDimGe` proves
  `((d : ℝ) - 1) / 50 - 4 ≤ expectedNonseqOffsetRademacher F C μ x` under `4 * d / α^2 ≤ n` and
  `β ≤ α / (20 * n * C)`.
- **Asymptotic Theorem 1 (`0 < p`)**: `ENat`-witness form
  `tildeOmegaNat_nonseqOffsetRademacher_of_enat` and `TildeOmegaScale` form
  `tildeOmegaNat_nonseqOffsetRademacher`.

## Main declarations

- `Papers.arxiv_2509_20618.nonseqOffsetRademacher_lower_of_hasNonseqRealGappedDimGe`
- `Papers.arxiv_2509_20618.tildeOmegaNat_nonseqOffsetRademacher_of_enat`
- `Papers.arxiv_2509_20618.tildeOmegaNat_nonseqOffsetRademacher`

## Source correspondence

- `natarajan.tex` (`arXiv:2509.20618v1`):
  `\label{thm: offset-lower-bound-2}` (`L220-226`, proof Appendix A.5 `L620-679`).

## Formalization Notes

Theorem 1 (`\label{thm: offset-lower-bound-2}`, `natarajan.tex:221`) is stated for `p ≥ 0`, which
fails at `p = 0`; accordingly `tildeOmegaNat_nonseqOffsetRademacher` requires `0 < p`. See
`Theorem1Counterexample.lean` for `thm1_p_eq_zero_counterexample`.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset ProbabilityTheory Real Set

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-! ### 1. Theorem 1 (`thm: offset-lower-bound-2`): Non-Sequential Offset Lower Bound -/

section NonseqLowerBound

private def cumBlockStart {d : ℕ} (k : Fin d → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cumBlockStart k m + if h : m < d then k ⟨m, h⟩ else 0

private lemma cumBlockStart_mono {d : ℕ} (k : Fin d → ℕ) : Monotone (cumBlockStart k) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma cumBlockStart_succ_lt {d : ℕ} (k : Fin d → ℕ) {m : ℕ} (hm : m < d) :
    cumBlockStart k (m + 1) = cumBlockStart k m + k ⟨m, hm⟩ := by
  simp [cumBlockStart, hm]

private lemma cumBlockStart_eq_sum {d : ℕ} (k : Fin d → ℕ) :
    cumBlockStart k d = ∑ t : Fin d, k t := by
  suffices h : ∀ m ≤ d, cumBlockStart k m = ∑ t : Fin d, if t.val < m then k t else 0 from by
    simpa using h d le_rfl
  intro m hm
  induction m with
  | zero => simp [cumBlockStart]
  | succ m ih =>
    have hmd : m < d := hm
    rw [cumBlockStart_succ_lt k hmd, ih (Nat.le_of_succ_le hm)]
    have hsingle : k ⟨m, hmd⟩ = ∑ t : Fin d, if t = ⟨m, hmd⟩ then k t else 0 := by simp
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t.val < m
    · have hne : t ≠ ⟨m, hmd⟩ := Fin.ne_of_val_ne (Nat.ne_of_lt ht)
      simp [ht, hne, Nat.lt_succ_of_lt ht]
    · by_cases heq : t = ⟨m, hmd⟩
      · subst heq; simp
      · have hval_ne : t.val ≠ m := fun h ↦ heq (Fin.ext h)
        have hm_le : m ≤ t.val := Nat.le_of_not_lt ht
        have hm1_le : m + 1 ≤ t.val := Nat.lt_of_le_of_ne hm_le (Ne.symm hval_ne)
        have hnot : ¬ t.val < m + 1 := Nat.not_lt_of_ge hm1_le
        simp [ht, heq, hnot]

private def blockOfIdx {d : ℕ} (hd : 1 ≤ d) (k : Fin d → ℕ) (r : ℕ) : Fin d :=
  let _ := Classical.propDecidable
  if h : ∃ t : Fin d, t.val < d - 1 ∧ cumBlockStart k t.val ≤ r ∧
      r < cumBlockStart k (t.val + 1)
  then h.choose else ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

private lemma blockOfIdx_block {d : ℕ} (hd : 1 ≤ d) {k : Fin d → ℕ} {t : Fin d}
    (ht : t.val < d - 1) {j : ℕ} (hj : j < k t) :
    blockOfIdx hd k (cumBlockStart k t.val + j) = t := by
  classical
  let r := cumBlockStart k t.val + j
  have hex : ∃ u : Fin d, u.val < d - 1 ∧ cumBlockStart k u.val ≤ r ∧
      r < cumBlockStart k (u.val + 1) :=
    ⟨t, ht, Nat.le_add_right _ _,
      by rw [cumBlockStart_succ_lt k t.isLt]; exact Nat.add_lt_add_left hj _⟩
  dsimp [blockOfIdx]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hu_lt, hu_lo, hu_hi⟩ := hex.choose_spec
  by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h) : hex.choose.val ≠ t.val) with hlt | hgt
  · have h1 : cumBlockStart k (hex.choose.val + 1) ≤ cumBlockStart k t.val :=
      cumBlockStart_mono k hlt
    omega
  · have h1 : cumBlockStart k (t.val + 1) ≤ cumBlockStart k hex.choose.val :=
      cumBlockStart_mono k hgt
    have h2 := cumBlockStart_succ_lt k t.isLt
    have h3 : (⟨t.val, t.isLt⟩ : Fin d) = t := Fin.eta t t.isLt
    rw [h3] at h2
    omega

private lemma blockOfIdx_tail {d : ℕ} (hd : 1 ≤ d) {k : Fin d → ℕ} {r : ℕ}
    (hr : cumBlockStart k (d - 1) ≤ r) :
    blockOfIdx hd k r = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  classical
  dsimp [blockOfIdx]
  split_ifs with hex
  · obtain ⟨u, hu_lt, _, hu_hi⟩ := hex
    have hle : cumBlockStart k (u.val + 1) ≤ cumBlockStart k (d - 1) := cumBlockStart_mono k hu_lt
    omega
  · rfl

/-- **Finite-Sample Non-Sequential Offset Lower Bound**: if `C ≥ 2`, `α ∈ (0, 2]`, `1 ≤ d`,
`1 ≤ n`, `β ≤ α / (20 * n * C)`, `4 * d / α^2 ≤ n`, and
`HasNonseqRealGappedDimGe (fun a b ↦ |a - b|) F α β d`, then there exist `μ : Fin n → [-1, 1]`
and `x : Fin n → X` with `((d : ℝ) - 1) / 50 - 4 ≤ expectedNonseqOffsetRademacher F C μ x`. -/
theorem nonseqOffsetRademacher_lower_of_hasNonseqRealGappedDimGe {X : Type*} {F : Set (X → ℝ)}
    {C α β : ℝ} (hC : 2 ≤ C) (hα : 0 < α) (hα2 : α ≤ 2) {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hβ : β ≤ α / (20 * (n : ℝ) * C)) (hbudget : (4 : ℝ) * (d : ℝ) / α ^ 2 ≤ (n : ℝ))
    (hshat : HasNonseqRealGappedDimGe (fun a b ↦ |a - b|) F α β d) :
    ∃ (μ : Fin n → ℝ) (x : Fin n → X),
      (∀ r, μ r ∈ Set.Icc (-1 : ℝ) 1) ∧
      ((d : ℝ) - 1) / 50 - 4 ≤ expectedNonseqOffsetRademacher F C μ x := by
  classical
  obtain ⟨xTil, hxTil⟩ := hasNonseqRealGappedDimGe_iff.mp hshat
  obtain ⟨_, s, hsI, hsα, hreal⟩ := nonseqRealGappedShatters_iff.mp hxTil
  let sLo : Fin d → ℝ := fun t ↦ min (s t).1 (s t).2
  let sHi : Fin d → ℝ := fun t ↦ max (s t).1 (s t).2
  let flip : Fin d → Bool := fun t ↦ decide ((s t).2 < (s t).1)
  have hsLo_Icc : ∀ t, sLo t ∈ Set.Icc (-1 : ℝ) 1 := fun t ↦
    ⟨le_min (hsI t).1.1 (hsI t).2.1, min_le_of_left_le (hsI t).1.2⟩
  have hsHi_Icc : ∀ t, sHi t ∈ Set.Icc (-1 : ℝ) 1 := fun t ↦
    ⟨le_max_of_le_left (hsI t).1.1, max_le (hsI t).1.2 (hsI t).2.2⟩
  let gap : Fin d → ℝ := fun t ↦ sHi t - sLo t
  have hgap_eq : ∀ t, gap t = |(s t).2 - (s t).1| := fun t ↦ by
    dsimp [gap, sHi, sLo]; rcases le_total (s t).1 (s t).2 with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  have hgap_ge : ∀ t, α ≤ gap t := fun t ↦ (hsα t).trans_eq (hgap_eq t).symm
  have hgap_le : ∀ t, gap t ≤ 2 := fun t ↦ by dsimp [gap]; linarith [(hsLo_Icc t).1, (hsHi_Icc t).2]
  let muTil : Fin d → ℝ := fun t ↦ (sLo t + sHi t) / 2
  have hmuTil_Icc : ∀ t, muTil t ∈ Set.Icc (-1 : ℝ) 1 := fun t ↦
    ⟨by dsimp [muTil]; linarith [(hsLo_Icc t).1, (hsHi_Icc t).1],
     by dsimp [muTil]; linarith [(hsLo_Icc t).2, (hsHi_Icc t).2]⟩
  let k : Fin d → ℕ := fun t ↦ max (Nat.floor (1 / (gap t) ^ 2)) 1
  have hk_props : ∀ t, 1 ≤ k t ∧ (k t : ℝ) ≤ 4 / α ^ 2 ∧ 1 / (2 * (gap t) ^ 2) ≤ (k t : ℝ) ∧
      (k t : ℝ) ≤ 4 / (gap t) ^ 2 ∧ 1 / Real.sqrt 2 ≤ Real.sqrt (k t : ℝ) * gap t ∧
      Real.sqrt (k t : ℝ) * gap t ≤ 2 :=
    fun t ↦ rademacherBlockLen_bounds hα (hgap_ge t) (hgap_le t)
  have hsum_k_le_n : cumBlockStart k d ≤ n := by
    rw [cumBlockStart_eq_sum]
    have hreal_le : ((∑ t : Fin d, k t : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc ∑ t : Fin d, (k t : ℝ)
          ≤ ∑ _t : Fin d, 4 / α ^ 2 := Finset.sum_le_sum fun t _ ↦ (hk_props t).2.1
        _ = 4 * (d : ℝ) / α ^ 2 := by simp; ring
        _ ≤ n := hbudget
    exact_mod_cast hreal_le
  have hcum_le_n : ∀ m ≤ d, cumBlockStart k m ≤ n := fun m hm ↦
    (cumBlockStart_mono k hm).trans hsum_k_le_n
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let x : Fin n → X := fun r ↦ xTil (blockOfIdx hd k r.val)
  let μ : Fin n → ℝ := fun r ↦
    if (blockOfIdx hd k r.val).val < d - 1 then muTil (blockOfIdx hd k r.val) else sHi last
  refine ⟨μ, x, fun r ↦ by dsimp [μ]; split_ifs; exacts [hmuTil_Icc _, hsHi_Icc _], ?_⟩
  let blockEps : ∀ t : Fin d, (Fin n → Bool) → Fin (k t) → Bool := fun t ε j ↦
    ε ⟨cumBlockStart k t.val + j.val, by
      have h1 : cumBlockStart k t.val + k ⟨t.val, t.isLt⟩ = cumBlockStart k (t.val + 1) :=
        (cumBlockStart_succ_lt k t.isLt).symm
      have h1' : cumBlockStart k t.val + k t = cumBlockStart k (t.val + 1) := by
        simpa [Fin.eta] using h1
      have h2 : cumBlockStart k (t.val + 1) ≤ n := hcum_le_n (t.val + 1) t.isLt
      have hj : j.val < k t := j.isLt
      omega⟩
  let hhat : Fin d → (Fin n → Bool) → ℝ := fun t ε ↦
    (∑ j : Fin (k t), rademacherPM (blockEps t ε j)) / (k t : ℝ)
  have hpt : ∀ ε : Fin n → Bool,
      ∑ t : Fin (d - 1), (k ⟨t.val, by omega⟩ : ℝ) *
        (C * |hhat ⟨t.val, by omega⟩ ε| * (9 / 10) * (gap ⟨t.val, by omega⟩ / 2) -
          (121 / 100) * (gap ⟨t.val, by omega⟩ / 2) ^ 2) - 4 ≤
      nonseqOffsetRademacher F C μ x ε := fun ε ↦ by
    let bTil : Fin d → Bool := fun t ↦ if t.val < d - 1 then decide (0 ≤ hhat t ε) else true
    let epsTil : Fin d → Bool := fun t ↦ if flip t then !(bTil t) else bTil t
    obtain ⟨f, hfF, hfclose⟩ := hreal epsTil
    have hclose' : ∀ t : Fin d, |f (xTil t) - (if bTil t then sHi t else sLo t)| ≤ β := fun t ↦ by
      have hf_match : (if epsTil t then (s t).2 else (s t).1) =
          if bTil t then sHi t else sLo t := by
        dsimp [epsTil, flip, sLo, sHi]
        rcases lt_trichotomy (s t).2 (s t).1 with hlt | heq | hgt
        · simp [hlt, min_eq_right hlt.le, max_eq_left hlt.le]; cases bTil t <;> rfl
        · simp [heq]
        · have hnot : ¬ (s t).2 < (s t).1 := not_lt.mpr hgt.le
          simp [hnot, min_eq_left hgt.le, max_eq_right hgt.le]
      simpa [hf_match] using hfclose t
    have htail_bound : ∀ r : Fin n, cumBlockStart k (d - 1) ≤ r.val →
        (-4 : ℝ) / (n : ℝ) ≤
          C * rademacherPM (ε r) * (f (x r) - μ r) - (f (x r) - μ r) ^ 2 := fun r hr ↦ by
      have hblk := blockOfIdx_tail hd hr
      have hx_eq : x r = xTil last := by simp [x, hblk, last]
      have hμ_eq : μ r = sHi last := by dsimp [μ]; rw [hblk]; simp [last]
      have hb_eq : bTil last = true := by simp [bTil, last]
      have hdel : |f (x r) - μ r| ≤ α / (20 * (n : ℝ) * C) := by
        rw [hx_eq, hμ_eq]
        have hc := hclose' last
        rw [hb_eq] at hc
        simp only [↓reduceIte] at hc
        exact hc.trans hβ
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hC_ne : C ≠ 0 := by linarith
      have hdel1 : |f (x r) - μ r| ≤ 1 / (10 * (n : ℝ) * C) := by
        refine hdel.trans ?_
        have h1 : α / (20 * (n : ℝ) * C) ≤ 2 / (20 * (n : ℝ) * C) :=
          div_le_div_of_nonneg_right hα2 (by positivity)
        have h2 : 2 / (20 * (n : ℝ) * C) = 1 / (10 * (n : ℝ) * C) := by ring
        exact h1.trans_eq h2
      have hC_del : C * |f (x r) - μ r| ≤ 1 / (10 * (n : ℝ)) := by
        refine (mul_le_mul_of_nonneg_left hdel1 (by linarith)).trans_eq ?_
        field_simp [hC_ne, hn_pos.ne']
      have hdel_sq : (f (x r) - μ r) ^ 2 ≤ 1 / (n : ℝ) := by
        have h1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h1 : |f (x r) - μ r| ≤ 1 := by
          refine hdel1.trans (div_le_one_of_le₀ ?_ (by positivity))
          have : (2 : ℝ) ≤ C := hC
          nlinarith
        have h2 : |f (x r) - μ r| ≤ 1 / (n : ℝ) := by
          refine hdel1.trans (div_le_div_of_nonneg_left zero_le_one hn_pos ?_)
          have : (2 : ℝ) ≤ C := hC
          nlinarith
        calc (f (x r) - μ r) ^ 2 = |f (x r) - μ r| * |f (x r) - μ r| := by
              rw [sq, ← abs_mul, abs_mul_self]
          _ ≤ 1 * (1 / (n : ℝ)) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 / (n : ℝ) := one_mul _
      have hlin_abs : |C * rademacherPM (ε r) * (f (x r) - μ r)| = C * |f (x r) - μ r| := by
        rw [abs_mul, abs_mul, rademacherPM_abs, mul_one, abs_of_nonneg (by linarith)]
      have hlin_lb : -(1 / (10 * (n : ℝ))) ≤ C * rademacherPM (ε r) * (f (x r) - μ r) := by
        linarith [(abs_le.mp (hlin_abs ▸ hC_del)).1]
      have h4 : -(4 : ℝ) / (n : ℝ) ≤ -(1 / (10 * (n : ℝ))) - 1 / (n : ℝ) := by
        rw [show -(4 : ℝ) / (n : ℝ) = -4 * (1 / (n : ℝ)) by ring,
          show -(1 / (10 * (n : ℝ))) - 1 / (n : ℝ) = -(11 / 10) * (1 / (n : ℝ)) by ring]
        gcongr; norm_num
      linarith
    let term : Fin n → ℝ := fun r ↦ C * rademacherPM (ε r) * (f (x r) - μ r) - (f (x r) - μ r) ^ 2
    let tailFin : Finset (Fin n) := Finset.univ.filter fun r ↦ cumBlockStart k (d - 1) ≤ r.val
    let blkFin : Fin (d - 1) → Finset (Fin n) := fun t ↦ Finset.univ.filter fun r ↦
      cumBlockStart k t.val ≤ r.val ∧ r.val < cumBlockStart k (t.val + 1)
    have hdisj : Set.Pairwise (Finset.univ : Finset (Fin (d - 1))) (fun t₁ t₂ ↦
        Disjoint (blkFin t₁) (blkFin t₂)) := fun t₁ _ t₂ _ hne ↦
      Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ by
        obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hr₁).2
        obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hr₂).2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hle : cumBlockStart k (t₁.val + 1) ≤ cumBlockStart k t₂.val :=
            cumBlockStart_mono k hlt
          omega
        · have hle : cumBlockStart k (t₂.val + 1) ≤ cumBlockStart k t₁.val :=
            cumBlockStart_mono k hgt
          omega
    have hdisj_tail : ∀ t ∈ (Finset.univ : Finset (Fin (d - 1))), Disjoint (blkFin t) tailFin :=
      fun t _ ↦ Finset.disjoint_left.mpr fun r hrB hrT ↦ by
        obtain ⟨_, hrb⟩ := (Finset.mem_filter.mp hrB).2
        have hrt := (Finset.mem_filter.mp hrT).2
        have hle : cumBlockStart k (t.val + 1) ≤ cumBlockStart k (d - 1) :=
          cumBlockStart_mono k t.isLt
        omega
    have hcover : Finset.univ = (Finset.univ.biUnion blkFin) ∪ tailFin := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        true_and, true_iff, blkFin, tailFin]
      by_cases hr : cumBlockStart k (d - 1) ≤ r.val
      · exact Or.inr hr
      · left
        have hlt : r.val < cumBlockStart k (d - 1) := not_le.mp hr
        have h0 : 0 < d - 1 := by
          by_contra hzero; have hle0 : d - 1 = 0 := by omega
          rw [hle0] at hlt; simp [cumBlockStart] at hlt
        have hex : ∃ m : ℕ, m < d - 1 ∧ r.val < cumBlockStart k (m + 1) :=
          ⟨(d - 1) - 1, by omega, by rwa [Nat.sub_add_cancel h0]⟩
        let m := Nat.find hex
        have hm_spec := Nat.find_spec hex
        have hm_lo : cumBlockStart k m ≤ r.val := by
          by_contra! hlt'
          rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · rw [hm0, cumBlockStart] at hlt'; exact absurd hlt' (Nat.not_lt_zero _)
          · have hlt'' : r.val < cumBlockStart k ((m - 1) + 1) := by
              rw [Nat.sub_add_cancel hmpos]; exact hlt'
            exact Nat.find_min hex (Nat.sub_lt hmpos zero_lt_one) ⟨by omega, hlt''⟩
        exact ⟨⟨m, hm_spec.1⟩, hm_lo, hm_spec.2⟩
    have hsum_split : ∑ r : Fin n, term r =
        (∑ t : Fin (d - 1), ∑ r ∈ blkFin t, term r) + ∑ r ∈ tailFin, term r := by
      conv_lhs => rw [hcover]
      have hdisjU : Disjoint (Finset.univ.biUnion blkFin) tailFin :=
        Finset.disjoint_left.mpr fun r hrU hrT ↦ by
          obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp hrU
          exact Finset.disjoint_left.mp (hdisj_tail t ht) hrt hrT
      rw [Finset.sum_union hdisjU,
        Finset.sum_biUnion (fun t₁ ht₁ t₂ ht₂ hne ↦ hdisj ht₁ ht₂ hne)]
    have htail_sum : (-4 : ℝ) ≤ ∑ r ∈ tailFin, term r := by
      have hcard : (tailFin.card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_le_univ tailFin).trans_eq (Fintype.card_fin n)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hneg_div : -(4 : ℝ) / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num)
        hn_pos.le
      calc (-4 : ℝ) = (n : ℝ) * (-(4 : ℝ) / (n : ℝ)) := by
            field_simp [hn_pos.ne']
        _ ≤ (tailFin.card : ℝ) * (-(4 : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonpos_right hcard hneg_div
        _ = ∑ _r ∈ tailFin, (-(4 : ℝ) / (n : ℝ)) := by simp [mul_comm]
        _ ≤ ∑ r ∈ tailFin, term r :=
            Finset.sum_le_sum fun r hr ↦ htail_bound r (Finset.mem_filter.mp hr).2
    have hblk_sum : ∀ t : Fin (d - 1), (k ⟨t.val, by omega⟩ : ℝ) *
          (C * |hhat ⟨t.val, by omega⟩ ε| * (9 / 10) * (gap ⟨t.val, by omega⟩ / 2) -
            (121 / 100) * (gap ⟨t.val, by omega⟩ / 2) ^ 2) ≤ ∑ r ∈ blkFin t, term r := fun t ↦ by
      let td : Fin d := ⟨t.val, by omega⟩
      let ι : Fin (k td) → Fin n := fun j ↦ ⟨cumBlockStart k td.val + j.val, by
        have h1 : cumBlockStart k td.val + k ⟨td.val, td.isLt⟩ = cumBlockStart k (td.val + 1) :=
          (cumBlockStart_succ_lt k td.isLt).symm
        have h2 : cumBlockStart k (td.val + 1) ≤ n := hcum_le_n (td.val + 1) td.isLt
        have hj : j.val < k td := j.isLt
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by simpa [td] using h1.le.trans h2)⟩
      have hbij : ∑ r ∈ blkFin t, term r = ∑ j : Fin (k td), term (ι j) := by
        refine (Finset.sum_bij (fun j _ ↦ ι j) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
        · intro j _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, ?_⟩
          dsimp [ι]
          rw [cumBlockStart_succ_lt k td.isLt]
          exact Nat.add_lt_add_left j.isLt _
        · intro j₁ _ j₂ _ hEq
          exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [ι] at this; omega)
        · intro r hr; obtain ⟨hr_lo, hr_hi⟩ := (Finset.mem_filter.mp hr).2
          have htd_val : td.val = t.val := rfl
          have hr_lo' : cumBlockStart k td.val ≤ r.val := by rwa [htd_val]
          have hr_hi' : r.val < cumBlockStart k (td.val + 1) := by rwa [htd_val]
          rw [cumBlockStart_succ_lt k td.isLt] at hr_hi'
          have hsub_lt : r.val - cumBlockStart k td.val < k td := by
            have hktd : k ⟨td.val, td.isLt⟩ = k td := rfl
            omega
          refine ⟨⟨r.val - cumBlockStart k td.val, hsub_lt⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp [ι]; omega
      rw [hbij]
      have hterm_j : ∀ j : Fin (k td), term (ι j) = C * rademacherPM (blockEps td ε j) *
          (f (xTil td) - muTil td) - (f (xTil td) - muTil td) ^ 2 := fun j ↦ by
        have hblk := blockOfIdx_block hd t.isLt j.isLt
        have hx_eq : x (ι j) = xTil td := by simp [x, ι, td, hblk]
        have hμ_eq : μ (ι j) = muTil td := by
          dsimp [μ, ι, td]
          rw [hblk, ite_eq_left_iff.mpr fun h ↦ False.elim (h t.isLt)]
        simp only [term, blockEps, ι, hx_eq, hμ_eq]
      simp_rw [hterm_j]
      have hβ_td : β ≤ gap td / 20 := by
        refine hβ.trans ?_
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hle1 : α ≤ gap td := hgap_ge td
        have hden : (40 : ℝ) ≤ 20 * (n : ℝ) * C := by nlinarith
        calc α / (20 * (n : ℝ) * C) ≤ α / 40 := by gcongr
          _ ≤ gap td / 20 := by linarith
      have hclose_td : |f (xTil td) -
          (if 0 ≤ (∑ j : Fin (k td), rademacherPM (blockEps td ε j)) / (k td : ℝ)
            then sHi td else sLo td)| ≤ β := by
        have hb_eq : bTil td = decide (0 ≤ hhat td ε) := ite_eq_left_iff.mpr fun h ↦
          False.elim (h t.isLt)
        have hc := hclose' td
        rw [hb_eq] at hc
        simpa [hhat] using hc
      exact rademacherBlock_pointwise_lower (by linarith) (lt_of_lt_of_le hα (hgap_ge td))
        hβ_td rfl rfl (hk_props td).1 (blockEps td ε) hclose_td
    have htot := add_le_add (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hblk_sum t)
      htail_sum
    rw [← hsum_split] at htot
    exact htot.trans (le_nonseqOffsetRademacher C μ x ε hfF)
  rw [expectedNonseqOffsetRademacher_def]
  have hsum_avg : ((d : ℝ) - 1) / 50 - 4 ≤
      (∑ ε : Fin n → Bool, (∑ t : Fin (d - 1), (k ⟨t.val, by omega⟩ : ℝ) *
        (C * |hhat ⟨t.val, by omega⟩ ε| * (9 / 10) * (gap ⟨t.val, by omega⟩ / 2) -
          (121 / 100) * (gap ⟨t.val, by omega⟩ / 2) ^ 2) - 4)) / (2 : ℝ) ^ n := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    conv_rhs => rw [sub_div, mul_div_cancel_left₀ 4 h2]
    refine sub_le_sub_right ?_ 4
    have hcomm : (∑ ε : Fin n → Bool, ∑ t : Fin (d - 1), (k ⟨t.val, by omega⟩ : ℝ) *
        (C * |hhat ⟨t.val, by omega⟩ ε| * (9 / 10) * (gap ⟨t.val, by omega⟩ / 2) -
          (121 / 100) * (gap ⟨t.val, by omega⟩ / 2) ^ 2)) / (2 : ℝ) ^ n =
        ∑ t : Fin (d - 1), (∑ ε : Fin n → Bool, (k ⟨t.val, by omega⟩ : ℝ) *
          (C * |hhat ⟨t.val, by omega⟩ ε| * (9 / 10) * (gap ⟨t.val, by omega⟩ / 2) -
            (121 / 100) * (gap ⟨t.val, by omega⟩ / 2) ^ 2)) / (2 : ℝ) ^ n := by
      have h1 : (∑ ε : Fin n → Bool, ∑ t : Fin (d - 1), (k ⟨t.val, by omega⟩ : ℝ) *
          (C * |hhat ⟨t.val, by omega⟩ ε| * (9 / 10) * (gap ⟨t.val, by omega⟩ / 2) -
            (121 / 100) * (gap ⟨t.val, by omega⟩ / 2) ^ 2)) =
          ∑ t : Fin (d - 1), ∑ ε : Fin n → Bool, (k ⟨t.val, by omega⟩ : ℝ) *
            (C * |hhat ⟨t.val, by omega⟩ ε| * (9 / 10) * (gap ⟨t.val, by omega⟩ / 2) -
              (121 / 100) * (gap ⟨t.val, by omega⟩ / 2) ^ 2) := Finset.sum_comm
      rw [h1, Finset.sum_div]
    rw [hcomm]
    have hblk_avg : ∀ t : Fin (d - 1), (1 : ℝ) / 50 ≤ (∑ ε : Fin n → Bool,
        (k ⟨t.val, by omega⟩ : ℝ) * (C * |hhat ⟨t.val, by omega⟩ ε| * (9 / 10) *
          (gap ⟨t.val, by omega⟩ / 2) - (121 / 100) * (gap ⟨t.val, by omega⟩ / 2) ^ 2)) /
        (2 : ℝ) ^ n := fun t ↦ by
      let td : Fin d := ⟨t.val, by omega⟩
      have hmk : cumBlockStart k td.val + k td ≤ n :=
        (cumBlockStart_succ_lt k td.isLt) ▸ hcum_le_n (td.val + 1) td.isLt
      have hm := avg_finBool_block_marginal hmk fun δ : Fin (k td) → Bool ↦ (k td : ℝ) *
        (C * |(∑ j : Fin (k td), rademacherPM (δ j)) / (k td : ℝ)| * (9 / 10) * (gap td / 2) -
          (121 / 100) * (gap td / 2) ^ 2)
      rw [hm]
      exact rademacherBlock_avg_drift hC (hk_props td).1 (hk_props td).2.2.2.2.1
        (hk_props td).2.2.2.2.2
    calc ((d : ℝ) - 1) / 50 = ∑ _t : Fin (d - 1), (1 : ℝ) / 50 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub hd, Nat.cast_one]
          ring
      _ ≤ _ := Finset.sum_le_sum fun t _ ↦ hblk_avg t
  exact hsum_avg.trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun ε _ ↦ hpt ε) (by positivity))

/-- **Asymptotic Non-Sequential Offset Lower Bound (`ENat`-Witness Form for `0 < p`)**: for
`F ⊆ [-1, 1]^X`, `C ≥ 2`, and `0 < p`, if there exist `α₀ ∈ (0, 2]` and `c, r > 0` such that for
all `1 ≤ n` and `α ∈ (0, α₀]` with `α ^ (-p) ≤ n` there is `d : ℕ` satisfying
`c * α ^ (-p) / (Real.log (2 * Real.exp 1 * n / α)) ^ r ≤ d` and
`(d : ℕ∞) ≤ nonseqRealGappedDim (fun a b ↦ |a - b|) F α (α / (20 * n * C))`, then the supremum
of `expectedNonseqOffsetRademacher F C μ x` over `x : Fin n → X` and `μ : Fin n → [-1, 1]` is
`TildeOmegaNat · (p / (p + 2))`. -/
theorem tildeOmegaNat_nonseqOffsetRademacher_of_enat {X : Type*} {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {C p : ℝ} (hC : 2 ≤ C) (hp : 0 < p)
    (hdim : ∃ α₀ ∈ Set.Ioc (0 : ℝ) 2, ∃ c > 0, ∃ r > (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₀, α ^ (-p) ≤ (n : ℝ) →
        ∃ d : ℕ, c * α ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r ≤ (d : ℝ) ∧
          (d : ℕ∞) ≤ nonseqRealGappedDim (fun a b ↦ |a - b|) F α (α / (20 * (n : ℝ) * C))) :
    TildeOmegaNat (fun n ↦ sSup { v : ℝ | ∃ (x : Fin n → X) (μ : Fin n → ℝ),
      (∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedNonseqOffsetRademacher F C μ x })
      (p / (p + 2)) := by
  obtain ⟨α₀, ⟨hα₀_pos, hα₀_le2⟩, c₁, hc₁, r₁, hr₁, hdim_spec⟩ := hdim
  let G : ℕ → ℝ := fun n ↦ sSup { v : ℝ | ∃ (x : Fin n → X) (μ : Fin n → ℝ),
    (∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedNonseqOffsetRademacher F C μ x }
  have hpair : ∃ (f₀ f₁ : X → ℝ) (x₀ : X) (δ : ℝ),
      f₀ ∈ F ∧ f₁ ∈ F ∧ 0 < δ ∧ δ ≤ |f₁ x₀ - f₀ x₀| := by
    let n₁ : ℕ := Nat.ceil (α₀ ^ (-p)) + 1
    have hn₁ : 1 ≤ n₁ := by omega
    obtain ⟨d₁, hd₁_lo, hd₁_dim⟩ := hdim_spec n₁ hn₁ α₀ ⟨hα₀_pos, le_rfl⟩
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    have hlog_pos : 0 < Real.log (2 * Real.exp 1 * (n₁ : ℝ) / α₀) := by
      have hexp2 := two_lt_exp_one
      have hn1R : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
      exact Real.log_pos ((lt_div_iff₀ hα₀_pos).mpr (by nlinarith))
    have hd₁_posR : (0 : ℝ) < d₁ := lt_of_lt_of_le (by positivity) hd₁_lo
    have hd₁_pos : 1 ≤ d₁ := by
      by_contra hlt; have h0 : d₁ = 0 := by omega
      rw [h0, Nat.cast_zero] at hd₁_posR; exact lt_irrefl _ hd₁_posR
    have hshat₁ : HasNonseqRealGappedDimGe (fun a b ↦ |a - b|) F α₀ (α₀ / (20 * (n₁ : ℝ) * C)) 1 :=
      (natCast_le_nonseqRealGappedDim_iff le_rfl).mp ((Nat.cast_le.mpr hd₁_pos).trans hd₁_dim)
    rw [hasNonseqRealGappedDimGe_iff] at hshat₁
    obtain ⟨x₁, hx₁⟩ := hshat₁
    obtain ⟨_, s₁, _, hs₁α, hreal₁⟩ := nonseqRealGappedShatters_iff.mp hx₁
    obtain ⟨f₀, hf₀, hf₀c⟩ := hreal₁ (fun _ ↦ false)
    obtain ⟨f₁, hf₁, hf₁c⟩ := hreal₁ (fun _ ↦ true)
    have h0 : |f₀ (x₁ 0) - (s₁ 0).1| ≤ α₀ / (20 * (n₁ : ℝ) * C) := by simpa using hf₀c 0
    have h1 : |f₁ (x₁ 0) - (s₁ 0).2| ≤ α₀ / (20 * (n₁ : ℝ) * C) := by simpa using hf₁c 0
    have hβ_le : α₀ / (20 * (n₁ : ℝ) * C) ≤ α₀ / 40 := by
      refine div_le_div_of_nonneg_left hα₀_pos.le (by norm_num) ?_
      have hn1R : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
      nlinarith
    have htri : |(s₁ 0).2 - (s₁ 0).1| ≤
        |(s₁ 0).2 - f₁ (x₁ 0)| + |f₁ (x₁ 0) - f₀ (x₁ 0)| + |f₀ (x₁ 0) - (s₁ 0).1| := by
      have h12 := abs_sub_le (s₁ 0).2 (f₁ (x₁ 0)) (f₀ (x₁ 0))
      have h23 := abs_sub_le (s₁ 0).2 (f₀ (x₁ 0)) (s₁ 0).1
      linarith
    rw [abs_sub_comm (s₁ 0).2 (f₁ (x₁ 0))] at htri
    exact ⟨f₀, f₁, x₁ 0, α₀ / 2, hf₀, hf₁, by positivity, by linarith [hs₁α 0]⟩
  obtain ⟨f₀, f₁, x₀, δ, hf₀, hf₁, hδ, hgap⟩ := hpair
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < G n := fun n hn ↦ by
    obtain ⟨μ, x, hμ, hpos⟩ :=
      expectedNonseqOffsetRademacher_pos_of_pair hFbdd hC hn hf₀ hf₁ hδ hgap
    exact lt_of_lt_of_le hpos
      (le_csSup (bddAbove_expectedNonseqOffsetRademacher_set F C n) ⟨x, μ, hμ, rfl⟩)
  refine tildeOmegaNat_of_enat_block_bound G
    (fun α n ↦ nonseqRealGappedDim (fun a b ↦ |a - b|) F α (α / (20 * (n : ℝ) * C))) hp hpos
    ⟨α₀, ⟨hα₀_pos, hα₀_le2⟩, c₁, hc₁, r₁, hr₁, hdim_spec⟩
    fun α hα d n hd hn hbudget hdim_d ↦ ?_
  have hshat_d := (natCast_le_nonseqRealGappedDim_iff hd).mp hdim_d
  obtain ⟨μ, x, hμ, hlow⟩ := nonseqOffsetRademacher_lower_of_hasNonseqRealGappedDimGe
    hC hα.1 hα.2 hd hn le_rfl hbudget hshat_d
  exact hlow.trans (le_csSup (bddAbove_expectedNonseqOffsetRademacher_set F C n) ⟨x, μ, hμ, rfl⟩)

/-- **Asymptotic Non-Sequential Offset Lower Bound (`TildeOmegaScale` Form for `0 < p`)**: if
`F ⊆ [-1, 1]^X`, `C ≥ 2`, `0 < p`, and
`(nonseqRealGappedDim (fun a b ↦ |a - b|) F α (α / (20 * n * C))).toNat` is
`TildeOmegaScale · p`, then the supremum of `expectedNonseqOffsetRademacher F C μ x` over
`x : Fin n → X` and `μ : Fin n → [-1, 1]` is `TildeOmegaNat · (p / (p + 2))`. -/
theorem tildeOmegaNat_nonseqOffsetRademacher {X : Type*} {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {C p : ℝ} (hC : 2 ≤ C) (hp : 0 < p)
    (hdim : TildeOmegaScale (fun α n ↦
      ((nonseqRealGappedDim (fun a b ↦ |a - b|) F α (α / (20 * (n : ℝ) * C))).toNat : ℝ)) p) :
    TildeOmegaNat (fun n ↦ sSup { v : ℝ | ∃ (x : Fin n → X) (μ : Fin n → ℝ),
      (∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedNonseqOffsetRademacher F C μ x })
      (p / (p + 2)) := by
  obtain ⟨α₀, hα₀, c, hc, r, hr, hspec⟩ := tildeOmegaScale_iff.mp hdim
  refine tildeOmegaNat_nonseqOffsetRademacher_of_enat hFbdd hC hp ⟨α₀, hα₀, c, hc, r, hr, ?_⟩
  intro n hn α hα _
  exact ⟨(nonseqRealGappedDim (fun a b ↦ |a - b|) F α (α / (20 * (n : ℝ) * C))).toNat,
    hspec n hn α hα, ENat.natCast_toNat_le_self _⟩

end NonseqLowerBound

end Papers.arxiv_2509_20618
