module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Xu, Wenhai Lai, Kaiming Shen,
   "Intelligent Surface Assisted Radar Stealth Against Unauthorized ISAC", arXiv:2501.15536
   (v1), https://arxiv.org/abs/2501.15536v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Insert
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unit-Circle Summands and Annular-Disk Closest-Point Geometry

This module develops two self-contained complex-geometry pillars under standard Lean axioms for
intelligent-surface phase-shift synthesis and closed-form beamforming optimization:

1. **Unit-modulus complex summands covering closed disks**: Explicit construction of `N`
   unit-modulus complex numbers (`‖ψ i‖ = 1`) summing to any prescribed target `u : ℂ` inside the
   closed disk `‖u‖ ≤ N` for all `N ≥ 2`, treating even and odd `N` separately, together with a
   formal counterexample (`paperOddUnitSummands_three_one_ne`) showing that dividing the first
   `N - 1` summands by `N` instead of `N - 1` fails to sum to `u`.
2. **Closest-point projection onto annular-lune regions in `ℂ`**: Compactness of the annular-lune
   feasible set `{ν : ℂ | ‖ν‖ ≤ R₁ ∧ ‖ν - z₀‖ ≥ R₂}` and existence of a global minimizer of
   `fun x ↦ ‖x - c‖ ^ 2` among the seven explicit geometric candidates.

## Main declarations
- `Papers.arxiv_2501_15536.evenUnitSummands`:
  Pairwise unit-modulus decomposition on `Fin (2 * k)`.
- `Papers.arxiv_2501_15536.evenUnitSummands_norm`,
  `Papers.arxiv_2501_15536.evenUnitSummands_sum`: Unit-modulus and sum identities for even `N`.
- `Papers.arxiv_2501_15536.unitSummands`: General `N`-element unit-modulus decomposition.
- `Papers.arxiv_2501_15536.unitSummands_norm`,
  `Papers.arxiv_2501_15536.unitSummands_sum`: Unit-modulus and sum identities for all `N ≥ 2`.
- `Papers.arxiv_2501_15536.paperOddUnitSummands`,
  `Papers.arxiv_2501_15536.paperOddUnitSummands_three_one_ne`,
  `Papers.arxiv_2501_15536.paperOddUnitSummands_three_one_norm`: Unadjusted odd-`N` formula and
  counterexample at `N = 3`, `u = 1`.
- `Papers.arxiv_2501_15536.annularLuneSet`,
  `Papers.arxiv_2501_15536.mem_annularLuneSet_iff`,
  `Papers.arxiv_2501_15536.isCompact_annularLuneSet`: Annular-lune region and its compactness.
- `Papers.arxiv_2501_15536.geomCand1` .. `Papers.arxiv_2501_15536.geomCand7`,
  `Papers.arxiv_2501_15536.geomCandidateSet`: Seven geometric candidate points.
- `Papers.arxiv_2501_15536.exists_circle_perturbation`,
  `Papers.arxiv_2501_15536.exists_geomCand_isMinOn`: Perturbation lemma and optimality theorem.

## Source correspondence
- Section on proposed algorithm (feasible-region characterization for the reflected channel):
  formalized by `evenUnitSummands`, `unitSummands`, and their norm/sum theorems.
- Section on proposed algorithm (geometric candidate set for the quadratic program):
  formalized by `annularLuneSet`, `geomCand1` through `geomCand7`, `geomCandidateSet`, and
  `exists_geomCand_isMinOn`.

## Formalization Notes
- In the odd-`N` phase-shift reconstruction proof of `arXiv:2501.15536v1`, the first `N - 1`
  summands divide `2 * uBar` by `N` instead of `N - 1` (and use `arccos (1 / (2 * ‖u‖))`), so the
  `N` summands fail to sum to `u`; formalized at `N = 3`, `u = 1` in
  `paperOddUnitSummands_three_one_ne`.
- The prose before the candidate list refers to "6 candidates" while immediately listing seven
  distinct candidate expressions; `geomCandidateSet` includes all seven candidates.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_15536

/-! ### Pillar A: Unit-Modulus Complex Summands Covering Closed Disks -/

/-- Pairwise unit-modulus complex summands on `Fin (2 * k)` targeting `u : ℂ`. -/
def evenUnitSummands (k : ℕ) (u : ℂ) : Fin (2 * k) → ℂ :=
  let w : ℂ :=
    Complex.exp (↑(u.arg + Real.arccos (‖u‖ / (2 * (k : ℝ)))) * Complex.I)
  fun i ↦ if i.val % 2 = 0 then w else (2 : ℂ) * u / (2 * (k : ℂ)) - w

private lemma sum_fin_two_mul_alternating {M : Type*} [AddCommMonoid M] (k : ℕ) (a b : M) :
    (∑ i : Fin (2 * k), if i.val % 2 = 0 then a else b) = k • (a + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hEq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hcast :
        (∑ i : Fin (2 * (k + 1)), if i.val % 2 = 0 then a else b) =
          ∑ j : Fin ((2 * k + 1) + 1), if j.val % 2 = 0 then a else b :=
      Fintype.sum_equiv (finCongr hEq) _ _ fun _ ↦ rfl
    rw [hcast, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h1 : ∀ j : Fin (2 * k),
        (if j.castSucc.castSucc.val % 2 = 0 then a else b) =
          if j.val % 2 = 0 then a else b := fun _ ↦ rfl
    have h2 : (Fin.last (2 * k)).castSucc.val % 2 = 0 := by simp
    have h3 : ¬ ((Fin.last (2 * k + 1)).val % 2 = 0) := by simp
    simp only [h1, ih, h2, ↓reduceIte, h3]
    rw [succ_nsmul]
    abel

/-- Every coordinate of `evenUnitSummands k u` has modulus `1` when `0 < k` and `‖u‖ ≤ 2 * k`. -/
theorem evenUnitSummands_norm {k : ℕ} {u : ℂ} (hk : 0 < k) (hu : ‖u‖ ≤ 2 * (k : ℝ))
    (i : Fin (2 * k)) : ‖evenUnitSummands k u i‖ = 1 := by
  let t : ℝ := ‖u‖ / (2 * (k : ℝ))
  let θ : ℝ := Real.arccos t
  let w : ℂ := Complex.exp (↑(u.arg + θ) * Complex.I)
  change ‖if i.val % 2 = 0 then w else (2 : ℂ) * u / (2 * (k : ℂ)) - w‖ = 1
  split_ifs with hi
  · exact Complex.norm_exp_ofReal_mul_I (u.arg + θ)
  · have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := div_le_one_of_le₀ hu hk_pos.le
    have hcos : Real.cos θ = t := Real.cos_arccos (by linarith) ht1
    let e : ℂ := Complex.exp (↑u.arg * Complex.I)
    have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I u.arg
    have hu_eq : u = ↑‖u‖ * e := (Complex.norm_mul_exp_arg_mul_I u).symm
    have hw_eq : w = e * Complex.exp (↑θ * Complex.I) := by
      dsimp [w, e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hquot : (2 : ℂ) * u / (2 * (k : ℂ)) = ↑(2 * t) * e := by
      rw [hu_eq]
      dsimp [t]
      push_cast
      field_simp
    have hdiff : (2 : ℂ) * u / (2 * (k : ℂ)) - w = e * Complex.exp (↑(-θ) * Complex.I) := by
      rw [hquot, hw_eq, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg,
        Real.sin_neg, hcos]
      push_cast
      ring
    rw [hdiff, norm_mul, he_norm, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The entries of `evenUnitSummands k u` sum to `u` when `0 < k` and `‖u‖ ≤ 2 * k`. -/
theorem evenUnitSummands_sum {k : ℕ} {u : ℂ} (hk : 0 < k) (_hu : ‖u‖ ≤ 2 * (k : ℝ)) :
    ∑ i : Fin (2 * k), evenUnitSummands k u i = u := by
  let w : ℂ :=
    Complex.exp (↑(u.arg + Real.arccos (‖u‖ / (2 * (k : ℝ)))) * Complex.I)
  change (∑ i : Fin (2 * k), if i.val % 2 = 0 then w else (2 : ℂ) * u / (2 * (k : ℂ)) - w) = u
  rw [sum_fin_two_mul_alternating]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [nsmul_eq_mul]
  field_simp
  ring

/-- General `N`-element unit-modulus decomposition of `u : ℂ` inside the closed disk of radius
`N`. -/
def unitSummands (N : ℕ) (u : ℂ) : Fin N → ℂ :=
  if h0 : N = 0 then
    fun i ↦ Fin.elim0 (h0 ▸ i)
  else if heven : N % 2 = 0 then
    fun i ↦ evenUnitSummands (N / 2) u ⟨i.val, by omega⟩
  else
    let k := N / 2
    let ψLast : ℂ := if ‖u‖ ≤ ((2 * k - 1 : ℕ) : ℝ) then 1 else u / ↑‖u‖
    fun i ↦
      if hi : i.val < 2 * k then
        evenUnitSummands k (u - ψLast) ⟨i.val, hi⟩
      else
        ψLast

private lemma odd_last_norm {k : ℕ} (hk : 0 < k) (u : ℂ) :
    ‖if ‖u‖ ≤ ((2 * k - 1 : ℕ) : ℝ) then (1 : ℂ) else u / ↑‖u‖‖ = 1 := by
  split_ifs with hle
  · exact norm_one
  · have h2k : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hu_pos : 0 < ‖u‖ := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, div_self hu_pos.ne']

private lemma odd_sub_last_norm {k : ℕ} (hk : 0 < k) {u : ℂ} (hu : ‖u‖ ≤ 2 * (k : ℝ) + 1) :
    ‖u - (if ‖u‖ ≤ ((2 * k - 1 : ℕ) : ℝ) then (1 : ℂ) else u / ↑‖u‖)‖ ≤ 2 * (k : ℝ) := by
  have h2k : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  split_ifs with hle
  · calc
      ‖u - 1‖ ≤ ‖u‖ + ‖(1 : ℂ)‖ := norm_sub_le u 1
      _ = ‖u‖ + 1 := by rw [norm_one]
      _ ≤ 2 * (k : ℝ) := by linarith
  · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hu_gt : 1 < ‖u‖ := by linarith
    have hu_pos : 0 < ‖u‖ := by linarith
    have huc_ne : (↑‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hfact : u - u / ↑‖u‖ = ↑(‖u‖ - 1) * (u / ↑‖u‖) := by
      push_cast
      field_simp
    rw [hfact, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu_pos.le, div_self hu_pos.ne',
      mul_one]
    linarith

/-- Every coordinate of `unitSummands N u` has modulus `1` when `2 ≤ N` and `‖u‖ ≤ N`. -/
theorem unitSummands_norm {N : ℕ} {u : ℂ} (hN : 2 ≤ N) (hu : ‖u‖ ≤ (N : ℝ)) (i : Fin N) :
    ‖unitSummands N u i‖ = 1 := by
  have h0 : N ≠ 0 := by omega
  by_cases heven : N % 2 = 0
  · simp only [unitSummands, h0, ↓reduceDIte, heven]
    have hk : 0 < N / 2 := by omega
    have hN_eq : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N = 2 * (N / 2))
    exact evenUnitSummands_norm hk (by linarith) ⟨i.val, by omega⟩
  · simp only [unitSummands, h0, ↓reduceDIte, heven]
    have hk : 0 < N / 2 := by omega
    have hN_eq : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : N = 2 * (N / 2) + 1)
    have hsub : ‖u - (if ‖u‖ ≤ ((2 * (N / 2) - 1 : ℕ) : ℝ) then (1 : ℂ) else u / ↑‖u‖)‖ ≤
        2 * ((N / 2 : ℕ) : ℝ) :=
      odd_sub_last_norm hk (by linarith)
    by_cases hi : i.val < 2 * (N / 2)
    · simp only [hi, ↓reduceDIte]
      exact evenUnitSummands_norm hk hsub ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]
      exact odd_last_norm hk u

/-- The entries of `unitSummands N u` sum to `u` when `2 ≤ N` and `‖u‖ ≤ N`. -/
theorem unitSummands_sum {N : ℕ} {u : ℂ} (hN : 2 ≤ N) (hu : ‖u‖ ≤ (N : ℝ)) :
    ∑ i : Fin N, unitSummands N u i = u := by
  have h0 : N ≠ 0 := by omega
  by_cases heven : N % 2 = 0
  · simp only [unitSummands, h0, ↓reduceDIte, heven]
    have hk : 0 < N / 2 := by omega
    have hEq : N = 2 * (N / 2) := by omega
    have hN_eq : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hEq
    have hcast :
        (∑ i : Fin N, evenUnitSummands (N / 2) u ⟨i.val, by omega⟩) =
          ∑ j : Fin (2 * (N / 2)), evenUnitSummands (N / 2) u j :=
      Fintype.sum_equiv (finCongr hEq) _ _ fun _ ↦ rfl
    rw [hcast]
    exact evenUnitSummands_sum hk (by linarith)
  · simp only [unitSummands, h0, ↓reduceDIte, heven]
    set k := N / 2
    set ψLast : ℂ := if ‖u‖ ≤ ((2 * k - 1 : ℕ) : ℝ) then 1 else u / ↑‖u‖
    have hk : 0 < k := by omega
    have hEq : N = 2 * k + 1 := by omega
    have hN_eq : (N : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hEq
    have hsub : ‖u - ψLast‖ ≤ 2 * (k : ℝ) := odd_sub_last_norm hk (by linarith)
    have hcast :
        (∑ i : Fin N,
          if hi : i.val < 2 * k then evenUnitSummands k (u - ψLast) ⟨i.val, hi⟩ else ψLast) =
          ∑ j : Fin (2 * k + 1),
            if hj : j.val < 2 * k then evenUnitSummands k (u - ψLast) ⟨j.val, hj⟩ else ψLast :=
      Fintype.sum_equiv (finCongr hEq) _ _ fun _ ↦ rfl
    rw [hcast, Fin.sum_univ_castSucc]
    have hfront : ∀ j : Fin (2 * k),
        (if hj : j.castSucc.val < 2 * k then
          evenUnitSummands k (u - ψLast) ⟨j.castSucc.val, hj⟩ else ψLast) =
          evenUnitSummands k (u - ψLast) j := by
      intro j
      simp [Fin.val_castSucc, j.isLt]
    have hlast : ¬ ((Fin.last (2 * k)).val < 2 * k) := by simp
    simp only [hfront, hlast, ↓reduceDIte]
    rw [evenUnitSummands_sum hk hsub, sub_add_cancel]

/-- The unadjusted odd-`N` phase-shift formula from the source paper's proof, dividing the first
`N - 1` summands by `N` instead of `N - 1` and using `Real.arccos (1 / (2 * ‖u‖))`. -/
def paperOddUnitSummands (N : ℕ) (u : ℂ) : Fin N → ℂ :=
  if h0 : N = 0 then
    fun i ↦ Fin.elim0 (h0 ▸ i)
  else if heven : N % 2 = 0 then
    fun i ↦ evenUnitSummands (N / 2) u ⟨i.val, by omega⟩
  else
    let k := N / 2
    let ψLast : ℂ :=
      if ‖u‖ ≤ ((N - 1 : ℕ) : ℝ) then
        Complex.exp (↑(u.arg + Real.arccos (1 / (2 * ‖u‖))) * Complex.I)
      else
        Complex.exp (↑u.arg * Complex.I)
    let uBar : ℂ := u - ψLast
    let wBar : ℂ :=
      Complex.exp (↑(uBar.arg + Real.arccos (‖uBar‖ / (N : ℝ))) * Complex.I)
    fun i ↦
      if i.val < 2 * k then
        if i.val % 2 = 0 then wBar else (2 : ℂ) * uBar / (N : ℂ) - wBar
      else
        ψLast

/-- Formal counterexample at `N = 3`, `u = 1` showing that `‖(1 : ℂ)‖ ≤ 3` holds yet the sum of
`paperOddUnitSummands 3 1` is not equal to `1`. -/
theorem paperOddUnitSummands_three_one_ne :
    ‖(1 : ℂ)‖ ≤ (3 : ℝ) ∧ ∑ i : Fin 3, paperOddUnitSummands 3 1 i ≠ 1 := by
  refine ⟨by norm_num, ?_⟩
  simp only [paperOddUnitSummands, OfNat.ofNat_ne_zero, ↓reduceDIte]
  norm_num [Fin.sum_univ_three]
  intro hsum
  have hψ : Complex.exp (↑(Real.arccos (1 / 2)) * Complex.I) = 1 := by
    linear_combination 3 * hsum
  have hre : (Complex.exp (↑(Real.arccos (1 / 2)) * Complex.I)).re = 1 / 2 := by
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos (by norm_num) (by norm_num)]
  have hre1 := congrArg Complex.re hψ
  rw [hre, Complex.one_re] at hre1
  norm_num at hre1

/-- Every coordinate of `paperOddUnitSummands 3 1` has unit modulus, confirming that the
counterexample produces valid unit-modulus phase shifts whose sum nonetheless fails to equal
`1`. -/
theorem paperOddUnitSummands_three_one_norm (i : Fin 3) :
    ‖paperOddUnitSummands 3 1 i‖ = 1 := by
  simp only [paperOddUnitSummands, OfNat.ofNat_ne_zero, ↓reduceDIte]
  norm_num
  set ψLast : ℂ := Complex.exp (↑(Real.arccos (1 / 2)) * Complex.I)
  have hψ_norm : ‖ψLast‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hψ_sq : ψLast.re ^ 2 + ψLast.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq ψLast
    rw [Complex.normSq_apply, hψ_norm, one_pow] at h
    linarith
  have hψ_re : ψLast.re = 1 / 2 := by
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos (by norm_num) (by norm_num)]
  have huBar_norm : ‖1 - ψLast‖ = 1 := by
    have hsq : ‖1 - ψLast‖ ^ 2 = 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  rw [huBar_norm]
  set θ : ℝ := Real.arccos (1 / 3)
  let wBar : ℂ := Complex.exp (↑((1 - ψLast).arg + θ) * Complex.I)
  have hwBar_norm : ‖wBar‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hodd_norm : ‖(2 : ℂ) * (1 - ψLast) / 3 - wBar‖ = 1 := by
    let e : ℂ := Complex.exp (↑(1 - ψLast).arg * Complex.I)
    have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hu_eq : 1 - ψLast = e := by
      have h := Complex.norm_mul_exp_arg_mul_I (1 - ψLast)
      rw [huBar_norm, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hw_eq : wBar = e * Complex.exp (↑θ * Complex.I) := by
      dsimp [wBar, e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hfactor : (2 : ℂ) * (1 - ψLast) / 3 - wBar =
        e * (↑(2 / 3 : ℝ) - Complex.exp (↑θ * Complex.I)) := by
      rw [hu_eq, hw_eq]
      push_cast
      ring
    have hcos : Real.cos θ = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hrem_sq : ‖(↑(2 / 3 : ℝ) : ℂ) - Complex.exp (↑θ * Complex.I)‖ ^ 2 = 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rw [hcos] at htrig ⊢
      linarith
    have hrem_norm : ‖(↑(2 / 3 : ℝ) : ℂ) - Complex.exp (↑θ * Complex.I)‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hrem_sq
    rw [hfactor, norm_mul, he_norm, hrem_norm, mul_one]
  fin_cases i
  · simpa [wBar] using hwBar_norm
  · simpa [wBar] using hodd_norm
  · simpa using hψ_norm

/-! ### Pillar B: Closest-Point Projection onto Annular-Lune Regions in `ℂ` -/

/-- Annular-lune feasible region `{ν : ℂ | ‖ν‖ ≤ R₁ ∧ ‖ν - z₀‖ ≥ R₂}` in the complex plane. -/
def annularLuneSet (z₀ : ℂ) (R₁ R₂ : ℝ) : Set ℂ :=
  {ν : ℂ | ‖ν‖ ≤ R₁ ∧ ‖ν - z₀‖ ≥ R₂}

/-- Membership characterization for `annularLuneSet`. -/
@[simp, grind =]
theorem mem_annularLuneSet_iff (z₀ : ℂ) (R₁ R₂ : ℝ) (ν : ℂ) :
    ν ∈ annularLuneSet z₀ R₁ R₂ ↔ ‖ν‖ ≤ R₁ ∧ R₂ ≤ ‖ν - z₀‖ :=
  Iff.rfl

/-- First geometric candidate: the unconstrained center `c`. -/
def geomCand1 (c _z₀ : ℂ) (_R₁ _R₂ : ℝ) : ℂ := c

/-- Second geometric candidate: first intersection point of the circles `‖ν‖ = R₁` and
`‖ν - z₀‖ = R₂`. -/
def geomCand2 (_c z₀ : ℂ) (R₁ R₂ : ℝ) : ℂ :=
  R₁ * Complex.exp (↑((-z₀).arg +
    Real.arccos ((R₂ ^ 2 - R₁ ^ 2 - ‖z₀‖ ^ 2) / (2 * R₁ * ‖z₀‖))) * Complex.I)

/-- Third geometric candidate: second intersection point of the circles `‖ν‖ = R₁` and
`‖ν - z₀‖ = R₂`. -/
def geomCand3 (_c z₀ : ℂ) (R₁ R₂ : ℝ) : ℂ :=
  R₁ * Complex.exp (↑((-z₀).arg -
    Real.arccos ((R₂ ^ 2 - R₁ ^ 2 - ‖z₀‖ ^ 2) / (2 * R₁ * ‖z₀‖))) * Complex.I)

/-- Fourth geometric candidate: near intersection of the ray from `z₀` toward `c` with the circle
`‖ν - z₀‖ = R₂`. -/
def geomCand4 (c z₀ : ℂ) (_R₁ R₂ : ℝ) : ℂ :=
  z₀ + R₂ * Complex.exp (↑(c - z₀).arg * Complex.I)

/-- Fifth geometric candidate: far intersection of the line through `z₀` and `c` with the circle
`‖ν - z₀‖ = R₂`. -/
def geomCand5 (c z₀ : ℂ) (_R₁ R₂ : ℝ) : ℂ :=
  z₀ - R₂ * Complex.exp (↑(c - z₀).arg * Complex.I)

/-- Sixth geometric candidate: near intersection of the ray from `0` toward `c` with the circle
`‖ν‖ = R₁`. -/
def geomCand6 (c _z₀ : ℂ) (R₁ _R₂ : ℝ) : ℂ :=
  R₁ * Complex.exp (↑c.arg * Complex.I)

/-- Seventh geometric candidate: far intersection of the line through `0` and `c` with the circle
`‖ν‖ = R₁`. -/
def geomCand7 (c _z₀ : ℂ) (R₁ _R₂ : ℝ) : ℂ :=
  -R₁ * Complex.exp (↑c.arg * Complex.I)

/-- Finite set of the seven geometric candidate points for projecting `c` onto
`annularLuneSet z₀ R₁ R₂`. -/
def geomCandidateSet (c z₀ : ℂ) (R₁ R₂ : ℝ) : Finset ℂ :=
  {geomCand1 c z₀ R₁ R₂, geomCand2 c z₀ R₁ R₂, geomCand3 c z₀ R₁ R₂,
   geomCand4 c z₀ R₁ R₂, geomCand5 c z₀ R₁ R₂, geomCand6 c z₀ R₁ R₂,
   geomCand7 c z₀ R₁ R₂}

/-- Definitional unfolding of `geomCand1`. -/
theorem geomCand1_def (c z₀ : ℂ) (R₁ R₂ : ℝ) : geomCand1 c z₀ R₁ R₂ = c :=
  rfl

/-- Definitional unfolding of `geomCand2`. -/
theorem geomCand2_def (c z₀ : ℂ) (R₁ R₂ : ℝ) :
    geomCand2 c z₀ R₁ R₂ =
      R₁ * Complex.exp (↑((-z₀).arg +
        Real.arccos ((R₂ ^ 2 - R₁ ^ 2 - ‖z₀‖ ^ 2) / (2 * R₁ * ‖z₀‖))) * Complex.I) :=
  rfl

/-- Definitional unfolding of `geomCand3`. -/
theorem geomCand3_def (c z₀ : ℂ) (R₁ R₂ : ℝ) :
    geomCand3 c z₀ R₁ R₂ =
      R₁ * Complex.exp (↑((-z₀).arg -
        Real.arccos ((R₂ ^ 2 - R₁ ^ 2 - ‖z₀‖ ^ 2) / (2 * R₁ * ‖z₀‖))) * Complex.I) :=
  rfl

/-- Definitional unfolding of `geomCand4`. -/
theorem geomCand4_def (c z₀ : ℂ) (R₁ R₂ : ℝ) :
    geomCand4 c z₀ R₁ R₂ = z₀ + R₂ * Complex.exp (↑(c - z₀).arg * Complex.I) :=
  rfl

/-- Definitional unfolding of `geomCand5`. -/
theorem geomCand5_def (c z₀ : ℂ) (R₁ R₂ : ℝ) :
    geomCand5 c z₀ R₁ R₂ = z₀ - R₂ * Complex.exp (↑(c - z₀).arg * Complex.I) :=
  rfl

/-- Definitional unfolding of `geomCand6`. -/
theorem geomCand6_def (c z₀ : ℂ) (R₁ R₂ : ℝ) :
    geomCand6 c z₀ R₁ R₂ = R₁ * Complex.exp (↑c.arg * Complex.I) :=
  rfl

/-- Definitional unfolding of `geomCand7`. -/
theorem geomCand7_def (c z₀ : ℂ) (R₁ R₂ : ℝ) :
    geomCand7 c z₀ R₁ R₂ = -R₁ * Complex.exp (↑c.arg * Complex.I) :=
  rfl

/-- Definitional unfolding of `geomCandidateSet`. -/
theorem geomCandidateSet_def (c z₀ : ℂ) (R₁ R₂ : ℝ) :
    geomCandidateSet c z₀ R₁ R₂ =
      {geomCand1 c z₀ R₁ R₂, geomCand2 c z₀ R₁ R₂, geomCand3 c z₀ R₁ R₂,
       geomCand4 c z₀ R₁ R₂, geomCand5 c z₀ R₁ R₂, geomCand6 c z₀ R₁ R₂,
       geomCand7 c z₀ R₁ R₂} :=
  rfl

/-- Membership characterization for `geomCandidateSet`. -/
@[simp, grind =]
theorem mem_geomCandidateSet_iff (c z₀ : ℂ) (R₁ R₂ : ℝ) (ν : ℂ) :
    ν ∈ geomCandidateSet c z₀ R₁ R₂ ↔
      ν = geomCand1 c z₀ R₁ R₂ ∨ ν = geomCand2 c z₀ R₁ R₂ ∨ ν = geomCand3 c z₀ R₁ R₂ ∨
        ν = geomCand4 c z₀ R₁ R₂ ∨ ν = geomCand5 c z₀ R₁ R₂ ∨ ν = geomCand6 c z₀ R₁ R₂ ∨
        ν = geomCand7 c z₀ R₁ R₂ := by
  simp [geomCandidateSet_def]

/-- The annular-lune feasible region `annularLuneSet z₀ R₁ R₂` is compact in `ℂ`. -/
theorem isCompact_annularLuneSet (z₀ : ℂ) (R₁ R₂ : ℝ) :
    IsCompact (annularLuneSet z₀ R₁ R₂) := by
  have hclosed : IsClosed {ν : ℂ | R₂ ≤ ‖ν - z₀‖} :=
    isClosed_Ici.preimage (continuous_id.sub continuous_const).norm
  have heq : annularLuneSet z₀ R₁ R₂ =
      Metric.closedBall (0 : ℂ) R₁ ∩ {ν : ℂ | R₂ ≤ ‖ν - z₀‖} := by
    ext ν
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact (isCompact_closedBall (0 : ℂ) R₁).inter_right hclosed

private lemma re_sq_add_im_sq_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    u.re ^ 2 + u.im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq u
  rw [Complex.normSq_apply, hu, one_pow] at h
  linarith

private lemma norm_sq_circle_target_eq {center target u w : ℂ} {R d : ℝ}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (htarget : target - center = ↑d * w) :
    ‖(center + ↑R * u) - target‖ ^ 2 = (R - d) ^ 2 + R * d * ‖u - w‖ ^ 2 := by
  have hdiff : (center + ↑R * u) - target = ↑R * u - ↑d * w := by
    rw [← htarget]
    ring
  rw [hdiff]
  have hu_sq := re_sq_add_im_sq_eq_one hu
  have hw_sq := re_sq_add_im_sq_eq_one hw
  have h1 : ‖(↑R : ℂ) * u - ↑d * w‖ ^ 2 =
      (R * u.re - d * w.re) ^ 2 + (R * u.im - d * w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have h2 : ‖u - w‖ ^ 2 = (u.re - w.re) ^ 2 + (u.im - w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [h1, h2]
  linear_combination (R ^ 2 - R * d) * hu_sq + (d ^ 2 - R * d) * hw_sq

private lemma exists_unit_circle_closer {u₀ w : ℂ} {η : ℝ}
    (hη : 0 < η) (hu₀ : ‖u₀‖ = 1) (hw : ‖w‖ = 1) (hne : u₀ ≠ w) :
    ∃ δ : ℝ, |δ| ≤ η ∧ ‖u₀ * Complex.exp (↑δ * Complex.I) - w‖ ^ 2 < ‖u₀ - w‖ ^ 2 := by
  let c : ℝ := u₀.re * w.re + u₀.im * w.im
  let s : ℝ := u₀.im * w.re - u₀.re * w.im
  have hu₀_sq := re_sq_add_im_sq_eq_one hu₀
  have hw_sq := re_sq_add_im_sq_eq_one hw
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    calc
      (u₀.re * w.re + u₀.im * w.im) ^ 2 + (u₀.im * w.re - u₀.re * w.im) ^ 2
        = (u₀.re ^ 2 + u₀.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by ring
      _ = 1 := by rw [hu₀_sq, hw_sq, mul_one]
  have hu₀w_sq : ‖u₀ - w‖ ^ 2 = 2 - 2 * c := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    dsimp [c]
    linear_combination hu₀_sq + hw_sq
  have hc_lt : c < 1 := by
    have hpos : 0 < ‖u₀ - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    linarith
  have hrot : ∀ δ : ℝ, ‖u₀ * Complex.exp (↑δ * Complex.I) - w‖ ^ 2 =
      ‖u₀ - w‖ ^ 2 + 4 * Real.sin (δ / 2) * (c * Real.sin (δ / 2) + s * Real.cos (δ / 2)) := by
    intro δ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have htrig : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
    have hhalf_cos : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have h := Real.cos_two_mul (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at h
      have h1 := Real.cos_sq_add_sin_sq (δ / 2)
      linarith
    have hhalf_sin : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
      have h := Real.sin_two_mul (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at h
      exact h
    rw [hu₀w_sq]
    dsimp [c, s]
    linear_combination
      (Real.cos δ ^ 2 + Real.sin δ ^ 2) * hu₀_sq + htrig + hw_sq - 2 * c * hhalf_cos +
        2 * s * hhalf_sin
  by_cases hs : s = 0
  · have hc_neg : c = -1 := by
      have h1 : (c - 1) * (c + 1) = 0 := by
        rw [show (c - 1) * (c + 1) = (c ^ 2 + s ^ 2 - 1) - s ^ 2 by ring, hcs_sq, hs]
        ring
      rcases mul_eq_zero.mp h1 with h | h <;> linarith
    refine ⟨min η (1 / 2), ?_, ?_⟩
    · rw [abs_of_pos (lt_min hη (by norm_num))]
      exact min_le_left _ _
    · rw [hrot, hs, hc_neg]
      set δ := min η (1 / 2)
      have hδ_pos : 0 < δ := lt_min hη (by norm_num)
      have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hsin_pos : 0 < Real.sin (δ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      nlinarith [sq_pos_of_pos hsin_pos]
  · set t : ℝ := min η (min (1 / 2) (|s| / 2))
    have ht_pos : 0 < t := lt_min hη (lt_min (by norm_num) (half_pos (abs_pos.mpr hs)))
    have ht_η : t ≤ η := min_le_left _ _
    have ht_half : t ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have ht_s : t ≤ |s| / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    set δ : ℝ := if 0 < s then -t else t
    have hδ_abs : |δ| = t := by
      by_cases hs_pos : 0 < s
      · simp [δ, hs_pos, abs_of_pos ht_pos]
      · simp [δ, hs_pos, abs_of_pos ht_pos]
    refine ⟨δ, hδ_abs ▸ ht_η, ?_⟩
    rw [hrot]
    have hsin_abs : |Real.sin (δ / 2)| ≤ |δ / 2| := by
      simpa using Real.abs_sin_sub_sin_le (δ / 2) 0
    have hδ2_abs : |δ / 2| = t / 2 := by
      rw [abs_div, hδ_abs, abs_of_pos (by norm_num)]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hcos_pos : 0 < Real.cos (δ / 2) := by
      apply Real.cos_pos_of_mem_Ioo
      have h1 : -(t / 2) ≤ δ / 2 := by
        have := neg_abs_le (δ / 2)
        linarith
      have h2 : δ / 2 ≤ t / 2 := by
        have := le_abs_self (δ / 2)
        linarith
      constructor <;> linarith
    have hcos_gt : 1 / 2 < Real.cos (δ / 2) := by
      have h1 : Real.cos (δ / 2) ^ 2 + Real.sin (δ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (δ / 2)
      have hsin_q : |Real.sin (δ / 2)| ≤ 1 / 4 := by linarith
      have h2 : Real.sin (δ / 2) ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (δ / 2))]) hsin_q
      nlinarith
    have hc_abs : |c| ≤ 1 := by
      have h1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hcs_lt : |c * Real.sin (δ / 2)| < |s| * Real.cos (δ / 2) := by
      rw [abs_mul]
      have h1 : |c| * |Real.sin (δ / 2)| ≤ 1 * (t / 2) :=
        mul_le_mul hc_abs (by linarith) (abs_nonneg _) (by norm_num)
      have h2 : t / 2 ≤ |s| / 4 := by linarith
      have h3 : |s| / 4 < |s| / 2 := by linarith [abs_pos.mpr hs]
      have h4 : |s| / 2 < |s| * Real.cos (δ / 2) := by nlinarith [abs_pos.mpr hs]
      linarith
    by_cases hs_pos : 0 < s
    · have hδ_eq : δ = -t := by simp [δ, hs_pos]
      have hsin_neg : Real.sin (δ / 2) < 0 := by
        rw [hδ_eq]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      have hlin_pos : 0 < c * Real.sin (δ / 2) + s * Real.cos (δ / 2) := by
        rw [abs_of_pos hs_pos] at hcs_lt
        linarith [neg_abs_le (c * Real.sin (δ / 2))]
      have hprod : 4 * Real.sin (δ / 2) * (c * Real.sin (δ / 2) + s * Real.cos (δ / 2)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hlin_pos
      linarith
    · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs
      have hδ_eq : δ = t := by simp [δ, hs_pos]
      have hsin_pos : 0 < Real.sin (δ / 2) := by
        rw [hδ_eq]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hlin_neg : c * Real.sin (δ / 2) + s * Real.cos (δ / 2) < 0 := by
        rw [abs_of_neg hs_neg] at hcs_lt
        linarith [le_abs_self (c * Real.sin (δ / 2))]
      have hprod : 4 * Real.sin (δ / 2) * (c * Real.sin (δ / 2) + s * Real.cos (δ / 2)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hlin_neg
      linarith

/-- Circle perturbation lemma: for any point `x₀` on the circle `‖x - center‖ = R` (`R > 0`)
and any `target ≠ center` not collinear with `x₀` in the same direction from `center`, there
exists `x₁` on the circle within distance `ε` of `x₀` that is strictly closer to `target`. -/
theorem exists_circle_perturbation {center target x₀ : ℂ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hx₀ : ‖x₀ - center‖ = R) (htarget : target ≠ center)
    (hne : x₀ ≠ center + R * Complex.exp (↑(target - center).arg * Complex.I)) :
    ∃ x₁ : ℂ, ‖x₁ - center‖ = R ∧ ‖x₁ - x₀‖ < ε ∧ ‖x₁ - target‖ < ‖x₀ - target‖ := by
  let u₀ : ℂ := (x₀ - center) / R
  let w : ℂ := Complex.exp (↑(target - center).arg * Complex.I)
  let d : ℝ := ‖target - center‖
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_div, hx₀, Complex.norm_real, Real.norm_of_nonneg hR.le, div_self hR.ne']
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hx₀_eq : x₀ = center + ↑R * u₀ := by
    dsimp [u₀]
    field_simp
    ring
  have hu₀_ne : u₀ ≠ w := by
    intro h
    apply hne
    rw [hx₀_eq, h]
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr htarget)
  have htarget_eq : target - center = ↑d * w :=
    (Complex.norm_mul_exp_arg_mul_I (target - center)).symm
  obtain ⟨δ, hδ_le, hcloser⟩ :=
    exists_unit_circle_closer (div_pos hε (by positivity : 0 < 2 * R)) hu₀_norm hw_norm hu₀_ne
  let u₁ : ℂ := u₀ * Complex.exp (↑δ * Complex.I)
  have hu₁_norm : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_mul, hu₀_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨center + ↑R * u₁, ?_, ?_, ?_⟩
  · simp [hu₁_norm, abs_of_pos hR]
  · have hdiff : (center + ↑R * u₁) - x₀ = ↑R * u₀ * (Complex.exp (↑δ * Complex.I) - 1) := by
      rw [hx₀_eq]
      dsimp [u₁]
      ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, hu₀_norm,
      mul_one]
    have hexp_le : ‖Complex.exp (↑δ * Complex.I) - 1‖ ≤ |δ| := by
      simpa [mul_comm, Real.norm_eq_abs] using
        Real.norm_exp_I_mul_ofReal_sub_one_le (x := δ)
    have hlt : R * |δ| < ε := by
      have h1 : R * |δ| ≤ R * (ε / (2 * R)) := mul_le_mul_of_nonneg_left hδ_le hR.le
      have h2 : R * (ε / (2 * R)) = ε / 2 := by field_simp
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp_le hR.le) hlt
  · have hsq1 := norm_sq_circle_target_eq hu₁_norm hw_norm htarget_eq (R := R)
    have hsq0 := norm_sq_circle_target_eq hu₀_norm hw_norm htarget_eq (R := R)
    rw [← hx₀_eq] at hsq0
    have hRd : 0 < R * d := mul_pos hR hd_pos
    have hsq_lt : ‖(center + ↑R * u₁) - target‖ ^ 2 < ‖x₀ - target‖ ^ 2 := by
      rw [hsq1, hsq0]
      nlinarith
    exact (abs_lt_of_sq_lt_sq' hsq_lt (norm_nonneg _)).2

private lemma exists_on_circle_of_le_of_le (center x₀ x₁ : ℂ) (R y : ℝ)
    (hR : 0 ≤ R) (hx₀ : ‖x₀ - center‖ = R) (hx₁ : ‖x₁ - center‖ = R)
    {f : ℂ → ℝ} (hf : Continuous f) (hy₀ : f x₀ ≤ y) (hy₁ : y ≤ f x₁) :
    ∃ x : ℂ, ‖x - center‖ = R ∧ f x = y := by
  by_cases hR0 : R = 0
  · have hx₀' : x₀ = center := sub_eq_zero.mp (norm_eq_zero.mp (hx₀.trans hR0))
    have hx₁' : x₁ = center := sub_eq_zero.mp (norm_eq_zero.mp (hx₁.trans hR0))
    rw [hx₀'] at hy₀
    rw [hx₁'] at hy₁
    exact ⟨center, by simp [hR0], le_antisymm hy₀ hy₁⟩
  · let θ₀ : ℝ := (x₀ - center).arg
    let θ₁ : ℝ := (x₁ - center).arg
    let γ : ℝ → ℂ := fun θ ↦ center + ↑R * Complex.exp (↑θ * Complex.I)
    have hγ_cont : Continuous γ :=
      continuous_const.add
        (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul
          continuous_const)))
    have hγ_norm : ∀ θ : ℝ, ‖γ θ - center‖ = R := by
      intro θ
      simp [γ, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hR]
    have hγ₀ : γ θ₀ = x₀ := by
      dsimp [γ, θ₀]
      rw [← hx₀, Complex.norm_mul_exp_arg_mul_I]
      ring
    have hγ₁ : γ θ₁ = x₁ := by
      dsimp [γ, θ₁]
      rw [← hx₁, Complex.norm_mul_exp_arg_mul_I]
      ring
    rcases le_total θ₀ θ₁ with hθ | hθ
    · obtain ⟨θ, _, hθy⟩ := intermediate_value_Icc hθ (hf.comp hγ_cont).continuousOn
        ⟨by simpa [hγ₀] using hy₀, by simpa [hγ₁] using hy₁⟩
      exact ⟨γ θ, hγ_norm θ, hθy⟩
    · obtain ⟨θ, _, hθy⟩ := intermediate_value_Icc' hθ (hf.comp hγ_cont).continuousOn
        ⟨by simpa [hγ₀] using hy₀, by simpa [hγ₁] using hy₁⟩
      exact ⟨γ θ, hγ_norm θ, hθy⟩

private lemma exists_geomCand_of_two_circles {c z₀ νStar ν' : ℂ} {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (_hR₂ : 0 ≤ R₂) (h1 : ‖ν'‖ = R₁) (h2 : ‖ν' - z₀‖ = R₂)
    (hobj : ‖ν' - c‖ ^ 2 ≤ ‖νStar - c‖ ^ 2) :
    ∃ ν ∈ geomCandidateSet c z₀ R₁ R₂,
      ν ∈ annularLuneSet z₀ R₁ R₂ ∧ ‖ν - c‖ ^ 2 ≤ ‖νStar - c‖ ^ 2 := by
  by_cases hR₁0 : R₁ = 0
  · have hν'0 : ν' = 0 := norm_eq_zero.mp (h1.trans hR₁0)
    have hcand2 : geomCand2 c z₀ R₁ R₂ = 0 := by simp [geomCand2, hR₁0]
    refine ⟨geomCand2 c z₀ R₁ R₂, ?_, ?_, ?_⟩
    · simp [geomCandidateSet]
    · rw [hcand2, ← hν'0, mem_annularLuneSet_iff]
      exact ⟨h1.le, h2.ge⟩
    · rw [hcand2, ← hν'0]
      exact hobj
  · have hR₁_pos : 0 < R₁ := lt_of_le_of_ne hR₁ (Ne.symm hR₁0)
    by_cases hz₀ : z₀ = 0
    · have hR_eq : R₂ = R₁ := by
        rw [← h2, hz₀, sub_zero, h1]
      refine ⟨geomCand6 c z₀ R₁ R₂, ?_, ?_, ?_⟩
      · simp [geomCandidateSet]
      · rw [mem_annularLuneSet_iff, hz₀, sub_zero, hR_eq]
        have hnorm6 : ‖geomCand6 c 0 R₁ R₁‖ = R₁ := by
          simp [geomCand6, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR₁_pos]
        rw [hnorm6]
        exact ⟨le_rfl, le_rfl⟩
      · have hdiff6 : geomCand6 c z₀ R₁ R₂ - c =
            ↑(R₁ - ‖c‖) * Complex.exp (↑c.arg * Complex.I) := by
          dsimp [geomCand6]
          rw [Complex.ofReal_sub, sub_mul, Complex.norm_mul_exp_arg_mul_I]
        have hnorm_diff6 : ‖geomCand6 c z₀ R₁ R₂ - c‖ = |R₁ - ‖c‖| := by
          rw [hdiff6, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hle : ‖geomCand6 c z₀ R₁ R₂ - c‖ ≤ ‖ν' - c‖ := by
          rw [hnorm_diff6, ← h1]
          exact abs_norm_sub_norm_le ν' c
        have hsq : ‖geomCand6 c z₀ R₁ R₂ - c‖ ^ 2 ≤ ‖ν' - c‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (geomCand6 c z₀ R₁ R₂ - c), norm_nonneg (ν' - c)]) hle
        exact le_trans hsq hobj
    · have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
      let α : ℝ := ν'.arg
      let β : ℝ := (-z₀).arg
      have hν'_eq : ν' = ↑R₁ * Complex.exp (↑α * Complex.I) := by
        dsimp [α]
        rw [← h1, Complex.norm_mul_exp_arg_mul_I]
      have hz₀_eq : -z₀ = ↑‖z₀‖ * Complex.exp (↑β * Complex.I) := by
        dsimp [β]
        rw [← norm_neg z₀, Complex.norm_mul_exp_arg_mul_I]
      have hsub_eq : ν' - z₀ =
          Complex.exp (↑β * Complex.I) *
            (↑R₁ * Complex.exp (↑(α - β) * Complex.I) + ↑‖z₀‖) := by
        rw [sub_eq_add_neg, hν'_eq, hz₀_eq]
        have hexp : Complex.exp (↑α * Complex.I) =
            Complex.exp (↑β * Complex.I) * Complex.exp (↑(α - β) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp]
        ring
      have hR₂_sq : R₂ ^ 2 = R₁ ^ 2 + ‖z₀‖ ^ 2 + 2 * R₁ * ‖z₀‖ * Real.cos (α - β) := by
        rw [← h2, hsub_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, sub_zero, zero_mul, add_zero]
        have h1 := Real.cos_sq_add_sin_sq (α - β)
        linear_combination R₁ ^ 2 * h1
      let q : ℝ := (R₂ ^ 2 - R₁ ^ 2 - ‖z₀‖ ^ 2) / (2 * R₁ * ‖z₀‖)
      have hdenom : 2 * R₁ * ‖z₀‖ ≠ 0 := by positivity
      have hcos_eq : Real.cos (α - β) = q := by
        dsimp [q]
        field_simp
        linarith
      have hq_ge : -1 ≤ q := hcos_eq ▸ Real.neg_one_le_cos (α - β)
      have hq_le : q ≤ 1 := hcos_eq ▸ Real.cos_le_one (α - β)
      let γ : ℝ := Real.arccos q
      have hcos_γ : Real.cos (α - β) = Real.cos γ := by
        rw [hcos_eq, Real.cos_arccos hq_ge hq_le]
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos_γ
      · have hcand2 : ν' = geomCand2 c z₀ R₁ R₂ := by
          dsimp [geomCand2]
          change ν' = ↑R₁ * Complex.exp (↑(β + γ) * Complex.I)
          rw [hν'_eq]
          congr 1
          have hexp_eq : ↑α * Complex.I =
              ↑(β + γ) * Complex.I + ↑(-k) * (2 * ↑Real.pi * Complex.I) := by
            push_cast
            have hk' : (γ : ℂ) = 2 * (k : ℂ) * ↑Real.pi + ((α : ℂ) - (β : ℂ)) := by
              exact_mod_cast hk
            rw [hk']
            ring
          rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        refine ⟨geomCand2 c z₀ R₁ R₂, ?_, ?_, ?_⟩
        · simp [geomCandidateSet]
        · rw [← hcand2, mem_annularLuneSet_iff]
          exact ⟨h1.le, h2.ge⟩
        · rw [← hcand2]
          exact hobj
      · have hcand3 : ν' = geomCand3 c z₀ R₁ R₂ := by
          dsimp [geomCand3]
          change ν' = ↑R₁ * Complex.exp (↑(β - γ) * Complex.I)
          rw [hν'_eq]
          congr 1
          have hexp_eq : ↑α * Complex.I =
              ↑(β - γ) * Complex.I + ↑k * (2 * ↑Real.pi * Complex.I) := by
            push_cast
            have hk' : (γ : ℂ) = 2 * (k : ℂ) * ↑Real.pi - ((α : ℂ) - (β : ℂ)) := by
              exact_mod_cast hk
            rw [hk']
            ring
          rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        refine ⟨geomCand3 c z₀ R₁ R₂, ?_, ?_, ?_⟩
        · simp [geomCandidateSet]
        · rw [← hcand3, mem_annularLuneSet_iff]
          exact ⟨h1.le, h2.ge⟩
        · rw [← hcand3]
          exact hobj

/-- For any `c z₀ : ℂ` and `R₁ R₂ ≥ 0` such that `annularLuneSet z₀ R₁ R₂` is nonempty, at least
one of the seven geometric candidates in `geomCandidateSet c z₀ R₁ R₂` belongs to
`annularLuneSet z₀ R₁ R₂` and minimizes `fun x ↦ ‖x - c‖ ^ 2` over `annularLuneSet z₀ R₁ R₂`. -/
theorem exists_geomCand_isMinOn (c z₀ : ℂ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hne : (annularLuneSet z₀ R₁ R₂).Nonempty) :
    ∃ ν ∈ geomCandidateSet c z₀ R₁ R₂,
      ν ∈ annularLuneSet z₀ R₁ R₂ ∧ IsMinOn (fun x ↦ ‖x - c‖ ^ 2) (annularLuneSet z₀ R₁ R₂) ν := by
  have hcont : ContinuousOn (fun x : ℂ ↦ ‖x - c‖ ^ 2) (annularLuneSet z₀ R₁ R₂) :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  obtain ⟨νStar, hνStar_mem, hνStar_min⟩ :=
    (isCompact_annularLuneSet z₀ R₁ R₂).exists_isMinOn hne hcont
  suffices h : ∃ ν ∈ geomCandidateSet c z₀ R₁ R₂,
      ν ∈ annularLuneSet z₀ R₁ R₂ ∧ ‖ν - c‖ ^ 2 ≤ ‖νStar - c‖ ^ 2 by
    obtain ⟨ν, hcand, hmem, hle⟩ := h
    refine ⟨ν, hcand, hmem, ?_⟩
    intro x hx
    exact le_trans hle (hνStar_min hx)
  by_cases hc_mem : c ∈ annularLuneSet z₀ R₁ R₂
  · refine ⟨geomCand1 c z₀ R₁ R₂, ?_, hc_mem, ?_⟩
    · simp [geomCandidateSet]
    · simp [geomCand1]
  · have hνStar_ne_c : νStar ≠ c := by
      intro h
      rw [h] at hνStar_mem
      exact hc_mem hνStar_mem
    have h1_le : ‖νStar‖ ≤ R₁ := (mem_annularLuneSet_iff z₀ R₁ R₂ νStar).mp hνStar_mem |>.1
    have h2_ge : R₂ ≤ ‖νStar - z₀‖ := (mem_annularLuneSet_iff z₀ R₁ R₂ νStar).mp hνStar_mem |>.2
    have hbdry : ‖νStar‖ = R₁ ∨ ‖νStar - z₀‖ = R₂ := by
      by_contra hnot
      push Not at hnot
      have h1_lt : ‖νStar‖ < R₁ := lt_of_le_of_ne h1_le hnot.1
      have h2_gt : R₂ < ‖νStar - z₀‖ := lt_of_le_of_ne h2_ge (Ne.symm hnot.2)
      have hd_pos : 0 < ‖c - νStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hνStar_ne_c.symm)
      let t : ℝ :=
        min (1 / 2) (min ((R₁ - ‖νStar‖) / (2 * ‖c - νStar‖))
          ((‖νStar - z₀‖ - R₂) / (2 * ‖c - νStar‖)))
      have ht_pos : 0 < t :=
        lt_min (by norm_num) (lt_min (div_pos (by linarith) (by positivity))
          (div_pos (by linarith) (by positivity)))
      have ht_half : t ≤ 1 / 2 := min_le_left _ _
      have ht1 : t * ‖c - νStar‖ < R₁ - ‖νStar‖ := by
        have h1 : t ≤ (R₁ - ‖νStar‖) / (2 * ‖c - νStar‖) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 : t * ‖c - νStar‖ ≤ (R₁ - ‖νStar‖) / 2 := by
          calc
            t * ‖c - νStar‖ ≤ ((R₁ - ‖νStar‖) / (2 * ‖c - νStar‖)) * ‖c - νStar‖ :=
              mul_le_mul_of_nonneg_right h1 hd_pos.le
            _ = (R₁ - ‖νStar‖) / 2 := by field_simp
        linarith
      have ht2 : t * ‖c - νStar‖ < ‖νStar - z₀‖ - R₂ := by
        have h1 : t ≤ (‖νStar - z₀‖ - R₂) / (2 * ‖c - νStar‖) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 : t * ‖c - νStar‖ ≤ (‖νStar - z₀‖ - R₂) / 2 := by
          calc
            t * ‖c - νStar‖ ≤ ((‖νStar - z₀‖ - R₂) / (2 * ‖c - νStar‖)) * ‖c - νStar‖ :=
              mul_le_mul_of_nonneg_right h1 hd_pos.le
            _ = (‖νStar - z₀‖ - R₂) / 2 := by field_simp
        linarith
      let x : ℂ := νStar + ↑t * (c - νStar)
      have hx_mem : x ∈ annularLuneSet z₀ R₁ R₂ := by
        rw [mem_annularLuneSet_iff]
        constructor
        · calc
            ‖x‖ ≤ ‖νStar‖ + ‖↑t * (c - νStar)‖ := norm_add_le _ _
            _ = ‖νStar‖ + t * ‖c - νStar‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
            _ ≤ R₁ := by linarith
        · have hsub : νStar - z₀ = (x - z₀) - ↑t * (c - νStar) := by
            dsimp [x]
            ring
          have htri : ‖νStar - z₀‖ ≤ ‖x - z₀‖ + t * ‖c - νStar‖ := by
            calc
              ‖νStar - z₀‖ = ‖(x - z₀) - ↑t * (c - νStar)‖ := by rw [hsub]
              _ ≤ ‖x - z₀‖ + ‖↑t * (c - νStar)‖ := norm_sub_le _ _
              _ = ‖x - z₀‖ + t * ‖c - νStar‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
          linarith
      have hx_diff : x - c = ↑(1 - t) * (νStar - c) := by
        dsimp [x]
        push_cast
        ring
      have hx_norm : ‖x - c‖ < ‖νStar - c‖ := by
        rw [hx_diff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hνStar_ne_c)]
      have hx_sq : ‖x - c‖ ^ 2 < ‖νStar - c‖ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (x - c), norm_nonneg (νStar - c)]) hx_norm
      have hmin_x : ‖νStar - c‖ ^ 2 ≤ ‖x - c‖ ^ 2 := hνStar_min hx_mem
      linarith
    rcases hbdry with h1_eq | h2_eq
    · by_cases h2_eq : ‖νStar - z₀‖ = R₂
      · exact exists_geomCand_of_two_circles hR₁ hR₂ h1_eq h2_eq le_rfl
      · have h2_gt : R₂ < ‖νStar - z₀‖ := lt_of_le_of_ne h2_ge (Ne.symm h2_eq)
        by_cases hc0 : c = 0
        · let w₆ : ℂ := geomCand6 c z₀ R₁ R₂
          have hw₆_norm : ‖w₆‖ = R₁ := by
            simp [w₆, geomCand6, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hR₁]
          have hw₆_obj : ‖w₆ - c‖ ^ 2 = ‖νStar - c‖ ^ 2 := by
            rw [hc0, sub_zero, sub_zero, hw₆_norm, h1_eq]
          by_cases hw₆_mem : R₂ ≤ ‖w₆ - z₀‖
          · refine ⟨w₆, ?_, ?_, hw₆_obj.le⟩
            · simp [w₆, geomCandidateSet]
            · rw [mem_annularLuneSet_iff]
              exact ⟨hw₆_norm.le, hw₆_mem⟩
          · have hw₆_lt : ‖w₆ - z₀‖ < R₂ := not_le.mp hw₆_mem
            obtain ⟨ν', hν'1, hν'2⟩ := exists_on_circle_of_le_of_le 0 w₆ νStar R₁ R₂ hR₁
              (by simpa [sub_zero] using hw₆_norm) (by simpa [sub_zero] using h1_eq)
              (continuous_id.sub continuous_const).norm hw₆_lt.le h2_gt.le
            rw [sub_zero] at hν'1
            have hν'_obj : ‖ν' - c‖ ^ 2 ≤ ‖νStar - c‖ ^ 2 := by
              rw [hc0, sub_zero, sub_zero, hν'1, h1_eq]
            exact exists_geomCand_of_two_circles hR₁ hR₂ hν'1 hν'2 hν'_obj
        · have hcand6 : νStar = geomCand6 c z₀ R₁ R₂ := by
            by_cases hR₁0 : R₁ = 0
            · have h0 : νStar = 0 := norm_eq_zero.mp (h1_eq.trans hR₁0)
              simp [geomCand6, hR₁0, h0]
            · have hR₁_pos : 0 < R₁ := lt_of_le_of_ne hR₁ (Ne.symm hR₁0)
              by_contra hne6
              obtain ⟨x₁, hx₁_norm, hx₁_close, hx₁_closer⟩ :=
                exists_circle_perturbation hR₁_pos (by linarith : 0 < ‖νStar - z₀‖ - R₂)
                  (by simpa [sub_zero] using h1_eq) hc0 (by simpa [geomCand6] using hne6)
              rw [sub_zero] at hx₁_norm
              have hx₁_mem : x₁ ∈ annularLuneSet z₀ R₁ R₂ := by
                rw [mem_annularLuneSet_iff]
                refine ⟨hx₁_norm.le, ?_⟩
                have htri : ‖νStar - z₀‖ ≤ ‖x₁ - z₀‖ + ‖x₁ - νStar‖ := by
                  calc
                    ‖νStar - z₀‖ = ‖(x₁ - z₀) - (x₁ - νStar)‖ := by ring_nf
                    _ ≤ ‖x₁ - z₀‖ + ‖x₁ - νStar‖ := norm_sub_le _ _
                linarith
              have hx₁_sq : ‖x₁ - c‖ ^ 2 < ‖νStar - c‖ ^ 2 :=
                sq_lt_sq' (by linarith [norm_nonneg (x₁ - c), norm_nonneg (νStar - c)]) hx₁_closer
              have hmin_x₁ : ‖νStar - c‖ ^ 2 ≤ ‖x₁ - c‖ ^ 2 := hνStar_min hx₁_mem
              linarith
          refine ⟨geomCand6 c z₀ R₁ R₂, ?_, ?_, ?_⟩
          · simp [geomCandidateSet]
          · rw [← hcand6]
            exact hνStar_mem
          · rw [← hcand6]
    · by_cases h1_eq : ‖νStar‖ = R₁
      · exact exists_geomCand_of_two_circles hR₁ hR₂ h1_eq h2_eq le_rfl
      · have h1_lt : ‖νStar‖ < R₁ := lt_of_le_of_ne h1_le h1_eq
        by_cases hcz₀ : c = z₀
        · let w₄ : ℂ := geomCand4 c z₀ R₁ R₂
          have hw₄_norm : ‖w₄ - z₀‖ = R₂ := by
            simp [w₄, geomCand4, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hR₂]
          have hw₄_obj : ‖w₄ - c‖ ^ 2 = ‖νStar - c‖ ^ 2 := by
            rw [hcz₀, hw₄_norm, h2_eq]
          by_cases hw₄_mem : ‖w₄‖ ≤ R₁
          · refine ⟨w₄, ?_, ?_, hw₄_obj.le⟩
            · simp [w₄, geomCandidateSet]
            · rw [mem_annularLuneSet_iff]
              exact ⟨hw₄_mem, hw₄_norm.ge⟩
          · have hw₄_gt : R₁ < ‖w₄‖ := not_le.mp hw₄_mem
            obtain ⟨ν', hν'2, hν'1⟩ := exists_on_circle_of_le_of_le z₀ νStar w₄ R₂ R₁ hR₂
              h2_eq hw₄_norm continuous_norm h1_lt.le hw₄_gt.le
            have hν'_obj : ‖ν' - c‖ ^ 2 ≤ ‖νStar - c‖ ^ 2 := by
              rw [hcz₀, hν'2, h2_eq]
            exact exists_geomCand_of_two_circles hR₁ hR₂ hν'1 hν'2 hν'_obj
        · have hcand4 : νStar = geomCand4 c z₀ R₁ R₂ := by
            by_cases hR₂0 : R₂ = 0
            · have h0 : νStar = z₀ := sub_eq_zero.mp (norm_eq_zero.mp (h2_eq.trans hR₂0))
              simp [geomCand4, hR₂0, h0]
            · have hR₂_pos : 0 < R₂ := lt_of_le_of_ne hR₂ (Ne.symm hR₂0)
              by_contra hne4
              obtain ⟨x₁, hx₁_norm, hx₁_close, hx₁_closer⟩ :=
                exists_circle_perturbation hR₂_pos (by linarith : 0 < R₁ - ‖νStar‖)
                  h2_eq hcz₀ hne4
              have hx₁_mem : x₁ ∈ annularLuneSet z₀ R₁ R₂ := by
                rw [mem_annularLuneSet_iff]
                refine ⟨?_, hx₁_norm.ge⟩
                calc
                  ‖x₁‖ = ‖νStar + (x₁ - νStar)‖ := by ring_nf
                  _ ≤ ‖νStar‖ + ‖x₁ - νStar‖ := norm_add_le _ _
                  _ ≤ R₁ := by linarith
              have hx₁_sq : ‖x₁ - c‖ ^ 2 < ‖νStar - c‖ ^ 2 :=
                sq_lt_sq' (by linarith [norm_nonneg (x₁ - c), norm_nonneg (νStar - c)]) hx₁_closer
              have hmin_x₁ : ‖νStar - c‖ ^ 2 ≤ ‖x₁ - c‖ ^ 2 := hνStar_min hx₁_mem
              linarith
          refine ⟨geomCand4 c z₀ R₁ R₂, ?_, ?_, ?_⟩
          · simp [geomCandidateSet]
          · rw [← hcand4]
            exact hνStar_mem
          · rw [← hcand4]

end Papers.arxiv_2501_15536
