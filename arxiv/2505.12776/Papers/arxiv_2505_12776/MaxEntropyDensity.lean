module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, "Independent Set Enumeration in
   King Graphs by Tensor Network Contractions", arXiv:2505.12776 (arXiv:2505.12776v2),
   https://arxiv.org/abs/2505.12776v2. Original paper copyright (c) 2025 Kai Liang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12776.FreeEnergy
public import Papers.arxiv_2505_12776.MaxIndepSet
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Entropy Density, Peak Free Energy, and Quadratic Log-Interpolation

Formalization of Section 3.2 of Kai Liang,
*Independent Set Enumeration in King Graphs by Tensor Network Contractions* (`arXiv:2505.12776v2`).

## Main declarations

- `Papers.arxiv_2505_12776.maxCountArg`,
  `Papers.arxiv_2505_12776.maxNIndepCount`,
  `Papers.arxiv_2505_12776.hatKappa`,
  `Papers.arxiv_2505_12776.four_mul_kingIndepCount_le`,
  `Papers.arxiv_2505_12776.not_paper_bound_of_odd`,
  `Papers.arxiv_2505_12776.tendsto_hatKappa`:
  maximizing vertex count `c_{m \times n}`, peak count `\hat{N}_{m \times n}`, normalized peak
  entropy `\hat{\kappa}_{m \times n}`, repaired pigeonhole lower bound vs. odd-board counterexample,
  and two-dimensional convergence `\lim_{m, n \to \infty} \hat{\kappa}_{m \times n} = \kappa`.
- `Papers.arxiv_2505_12776.interpMaxArg`,
  `Papers.arxiv_2505_12776.maxEntropyDensity`,
  `Papers.arxiv_2505_12776.interpQuad`,
  `Papers.arxiv_2505_12776.interpQuad_spec`,
  `Papers.arxiv_2505_12776.floor_interpMaxArg_add_half_eq_of_strict`,
  `Papers.arxiv_2505_12776.ceil_interpMaxArg_sub_half_eq`,
  `Papers.arxiv_2505_12776.floor_interpMaxArg_1_19_add_half_ne`:
  quadratic log-interpolated maximizer `\bar{c}_{m \times n}`, maximum entropy density
  `\rho_{m \times n}`, repaired ceiling-rounding identity `c_{m \times n} = \lceil
  \bar{c}_{m \times n} - 1 / 2 \rceil`, conditional floor-rounding under strict right descent,
  and the `(1, 19)` counterexample to unconditional floor-rounding.

## Source correspondence

- Section 3.2 (`O4_til.tex`): `c_{m \times n}`, `\hat{N}_{m \times n}`, quadratic interpolation
  `\bar{c}_{m \times n}`, `\rho_{m \times n}`, `\hat{\kappa}_{m \times n}`, and Proposition 3.1
  (`\lim_{m, n \to \infty} \hat{\kappa}_{m \times n} = \kappa`).

## Formalization Notes

- `O4_til.tex:697` (Section 3.2): `c_{m \times n} = \lfloor \bar{c}_{m \times n} + 1/2 \rfloor`
  fails at `(m, n) = (1, 19)` where `c_{1 \times 19} = 5` and `\bar{c}_{1 \times 19} = 11/2` so
  `\lfloor \bar{c}_{1 \times 19} + 1/2 \rfloor = 6` (`floor_interpMaxArg_1_19_add_half_ne`);
  repaired unconditionally by `\lceil \bar{c}_{m \times n} - 1/2 \rceil = c_{m \times n}`
  (`ceil_interpMaxArg_sub_half_eq`).
- `O4_til.tex:801` (Section 3.2, proof of Proposition 3.1): the intermediate inequality
  `N_{m \times n} / (\lfloor (m + 1) / 2 \rfloor \lfloor (n + 1) / 2 \rfloor + 1) \ge`
  `4 N_{m \times n} / ((m + 1)(n + 1))` fails for every odd `m, n \ge 1` (`not_paper_bound_of_odd`),
  and is repaired with `(m + 1)(n + 1) + 4` in the denominator (`four_mul_kingIndepCount_le`).
-/

@[expose] public section

namespace Papers.arxiv_2505_12776

open Finset

/-! ### Maximizing Vertex Count and Peak Average Free Energy -/

section PeakFreeEnergy

/-- The smallest vertex count `c_{m \times n}` maximizing `N_{m \times n, c}`. -/
def maxCountArg (m n : ℕ) : ℕ :=
  ((Finset.range (m * n + 1)).filter fun c ↦
      kingNIndepCount m n c = (Finset.range (m * n + 1)).sup (kingNIndepCount m n)).min'
    (by
      obtain ⟨c, hcMem, hcSup⟩ := Finset.exists_mem_eq_sup (Finset.range (m * n + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (kingNIndepCount m n)
      exact ⟨c, Finset.mem_filter.mpr ⟨hcMem, hcSup.symm⟩⟩)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.maxCountArg`. -/
theorem maxCountArg_def (m n : ℕ) :
    maxCountArg m n =
      ((Finset.range (m * n + 1)).filter fun c ↦
          kingNIndepCount m n c = (Finset.range (m * n + 1)).sup (kingNIndepCount m n)).min'
        (by
          obtain ⟨c, hcMem, hcSup⟩ := Finset.exists_mem_eq_sup (Finset.range (m * n + 1))
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (kingNIndepCount m n)
          exact ⟨c, Finset.mem_filter.mpr ⟨hcMem, hcSup.symm⟩⟩) := rfl

/-- Maximum vertex-restricted independent set count
`\hat{N}_{m \times n} = N_{m \times n, c_{m \times n}}`. -/
def maxNIndepCount (m n : ℕ) : ℕ := kingNIndepCount m n (maxCountArg m n)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.maxNIndepCount`. -/
theorem maxNIndepCount_def (m n : ℕ) :
    maxNIndepCount m n = kingNIndepCount m n (maxCountArg m n) := rfl

private lemma maxKingIndepNum_le_mul (m n : ℕ) : maxKingIndepNum m n ≤ m * n := by
  rw [maxKingIndepNum_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma maxCountArg_mem_filter (m n : ℕ) :
    maxCountArg m n ∈ (Finset.range (m * n + 1)).filter fun c ↦
      kingNIndepCount m n c = (Finset.range (m * n + 1)).sup (kingNIndepCount m n) := by
  rw [maxCountArg_def]; exact Finset.min'_mem _ _

private lemma maxNIndepCount_eq_sup (m n : ℕ) :
    maxNIndepCount m n = (Finset.range (m * n + 1)).sup (kingNIndepCount m n) := by
  rw [maxNIndepCount_def]; exact (Finset.mem_filter.mp (maxCountArg_mem_filter m n)).2

/-- Every vertex-count enumeration `N_{m \times n, c}` is bounded above by
`\hat{N}_{m \times n}`. -/
theorem kingNIndepCount_le_maxNIndepCount (m n c : ℕ) :
    kingNIndepCount m n c ≤ maxNIndepCount m n := by
  by_cases h : c < m * n + 1
  · rw [maxNIndepCount_eq_sup]; exact Finset.le_sup (Finset.mem_range.mpr h)
  · rw [kingNIndepCount_eq_zero_of_gt (lt_of_le_of_lt (maxKingIndepNum_le_mul m n) (by omega))]
    exact Nat.zero_le _

/-- Every maximizing count `c_{m \times n}` satisfies `c_{m \times n} \le maxKingIndepNum m n`. -/
theorem maxCountArg_le_maxKingIndepNum (m n : ℕ) : maxCountArg m n ≤ maxKingIndepNum m n := by
  rw [← kingNIndepCount_ne_zero_iff]
  have hle := (kingNIndepCount_pos_of_le (m := m) (n := n) (Nat.zero_le _)).trans
    (kingNIndepCount_le_maxNIndepCount m n 0)
  rw [maxNIndepCount_def] at hle; omega

/-- Strict submaximality below `c_{m \times n}`: for `c < c_{m \times n}`,
`N_{m \times n, c} < \hat{N}_{m \times n}`. -/
theorem lt_maxNIndepCount_of_lt_maxCountArg {m n c : ℕ} (hc : c < maxCountArg m n) :
    kingNIndepCount m n c < maxNIndepCount m n := by
  refine lt_of_le_of_ne (kingNIndepCount_le_maxNIndepCount m n c) fun hEq ↦ ?_
  have hmem := Finset.mem_filter.mp (maxCountArg_mem_filter m n)
  have hc_mem : c ∈ (Finset.range (m * n + 1)).filter fun k ↦
      kingNIndepCount m n k = (Finset.range (m * n + 1)).sup (kingNIndepCount m n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hc (Finset.mem_range.mp hmem.1)),
      hEq.trans (maxNIndepCount_eq_sup m n)⟩
  have hle := Finset.min'_le _ c hc_mem; rw [← maxCountArg_def] at hle; omega

/-- Positivity of `\hat{N}_{m \times n}`: `1 \le \hat{N}_{m \times n}`. -/
theorem maxNIndepCount_pos (m n : ℕ) : 1 ≤ maxNIndepCount m n :=
  (kingNIndepCount_pos_of_le (Nat.zero_le _)).trans (kingNIndepCount_le_maxNIndepCount m n 0)

private lemma kingNIndepCount_le_kingIndepCount (m n c : ℕ) :
    kingNIndepCount m n c ≤ kingIndepCount m n := by
  rw [kingNIndepCount_def, kingIndepCount_def]
  exact Finset.card_le_card fun S hS ↦ mem_kingIndepSets_iff.mpr (mem_kingNIndepSets_iff.mp hS).1

/-- Pigeonhole upper bound relating total and maximum vertex-restricted counts:
`N_{m \times n} \le (maxKingIndepNum m n + 1) * \hat{N}_{m \times n}`. -/
theorem kingIndepCount_le_maxKingIndepNum_add_one_mul_maxNIndepCount (m n : ℕ) :
    kingIndepCount m n ≤ (maxKingIndepNum m n + 1) * maxNIndepCount m n := by
  rw [kingIndepCount_eq_sum_range]
  have hsub : Finset.range (maxKingIndepNum m n + 1) ⊆ Finset.range (m * n + 1) := by
    intro c hc; rw [Finset.mem_range] at hc ⊢
    exact lt_of_lt_of_le hc (Nat.add_le_add_right (maxKingIndepNum_le_mul m n) 1)
  rw [← Finset.sum_subset hsub]
  · exact (Finset.sum_le_sum fun c _ ↦ kingNIndepCount_le_maxNIndepCount m n c).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
  · intro c _ hcNot; rw [Finset.mem_range, not_lt] at hcNot
    exact kingNIndepCount_eq_zero_of_gt hcNot

/-- Repaired pigeonhole lower bound on `\hat{N}_{m \times n}`:
`4 * N_{m \times n} \le ((m + 1) * (n + 1) + 4) * \hat{N}_{m \times n}`. -/
theorem four_mul_kingIndepCount_le (m n : ℕ) :
    4 * kingIndepCount m n ≤ ((m + 1) * (n + 1) + 4) * maxNIndepCount m n := by
  have hbound : 4 * (maxKingIndepNum m n + 1) ≤ (m + 1) * (n + 1) + 4 := by
    rw [maxKingIndepNum_def]
    calc 4 * (((m + 1) / 2) * ((n + 1) / 2) + 1)
          = (2 * ((m + 1) / 2)) * (2 * ((n + 1) / 2)) + 4 := by ring
      _ ≤ (m + 1) * (n + 1) + 4 := Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 4
  exact (Nat.mul_le_mul_left 4
    (kingIndepCount_le_maxKingIndepNum_add_one_mul_maxNIndepCount m n)).trans
    ((Nat.mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ hbound))

/-- On every board with odd dimensions `m` and `n`, the unpadded quotient
`N_{m \times n} / (maxKingIndepNum m n + 1)` is strictly smaller than
`4 * N_{m \times n} / ((m + 1)(n + 1))`. -/
theorem not_paper_bound_of_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    (kingIndepCount m n : ℝ) / ((maxKingIndepNum m n : ℝ) + 1) <
      4 * (kingIndepCount m n : ℝ) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
  obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := hn
  have hmax : maxKingIndepNum (2 * a + 1) (2 * b + 1) = (a + 1) * (b + 1) := by
    rw [maxKingIndepNum_def, show (2 * a + 1 + 1) / 2 = a + 1 by omega,
      show (2 * b + 1 + 1) / 2 = b + 1 by omega]
  have hN_pos : (0 : ℝ) < kingIndepCount (2 * a + 1) (2 * b + 1) := by
    exact_mod_cast kingIndepCount_pos (2 * a + 1) (2 * b + 1)
  have hmul : (((2 * a + 1 : ℕ) : ℝ) + 1) * (((2 * b + 1 : ℕ) : ℝ) + 1) <
      4 * ((maxKingIndepNum (2 * a + 1) (2 * b + 1) : ℝ) + 1) := by
    rw [hmax]; push_cast; linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Normalized logarithmic peak count
`\hat{\kappa}_{m \times n} = \ln \hat{N}_{m \times n} / (m n)`. -/
noncomputable def hatKappa (m n : ℕ) : ℝ := Real.log (maxNIndepCount m n) / ((m : ℝ) * n)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.hatKappa`. -/
theorem hatKappa_def (m n : ℕ) :
    hatKappa m n = Real.log (maxNIndepCount m n) / ((m : ℝ) * n) := rfl

private lemma tendsto_log_add_one_div :
    Filter.Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / (m : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  refine (h1.comp h2).congr' ?_
  filter_upwards with m; simp only [Function.comp_apply, pow_one, one_mul]; ring_nf

/-- Two-dimensional convergence of the peak normalized logarithmic count `\hat{\kappa}_{m \times n}`
to the average free energy `\kappa`: `\lim_{m, n \to \infty} \hat{\kappa}_{m \times n} = \kappa`. -/
theorem tendsto_hatKappa :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ hatKappa p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds kappa) := by
  let g : ℕ × ℕ → ℝ := fun p ↦
    kappaRect p.1 p.2 - (Real.log ((p.1 : ℝ) + 1) / (p.1 : ℝ)) * (1 / (p.2 : ℝ)) -
      (1 / (p.1 : ℝ)) * (Real.log ((p.2 : ℝ) + 1) / (p.2 : ℝ))
  have hg : Filter.Tendsto g (Filter.atTop ×ˢ Filter.atTop) (nhds kappa) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [g] using (tendsto_kappaRect.sub
      ((tendsto_log_add_one_div.comp (Filter.tendsto_fst :
          Filter.Tendsto (fun p : ℕ × ℕ ↦ p.1) _ _)).mul
        (hinv.comp (Filter.tendsto_snd : Filter.Tendsto (fun p : ℕ × ℕ ↦ p.2) _ _)))).sub
      ((hinv.comp (Filter.tendsto_fst : Filter.Tendsto (fun p : ℕ × ℕ ↦ p.1) _ _)).mul
        (tendsto_log_add_one_div.comp (Filter.tendsto_snd :
          Filter.Tendsto (fun p : ℕ × ℕ ↦ p.2) _ _)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_kappaRect ?_ ?_
  · filter_upwards [(Filter.eventually_ge_atTop 1).prod_mk (Filter.eventually_ge_atTop 1)] with p hp
    have hm_pos : (0 : ℝ) < p.1 := by exact_mod_cast hp.1
    have hn_pos : (0 : ℝ) < p.2 := by exact_mod_cast hp.2
    have hmax_le : maxKingIndepNum p.1 p.2 + 1 ≤ (p.1 + 1) * (p.2 + 1) := by
      rw [maxKingIndepNum_def]
      calc ((p.1 + 1) / 2) * ((p.2 + 1) / 2) + 1 ≤ p.1 * p.2 + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
        _ ≤ (p.1 + 1) * (p.2 + 1) := by nlinarith
    have hcnt := (kingIndepCount_le_maxKingIndepNum_add_one_mul_maxNIndepCount p.1 p.2).trans
      (Nat.mul_le_mul_right _ hmax_le)
    have hN_pos : (0 : ℝ) < kingIndepCount p.1 p.2 := by exact_mod_cast kingIndepCount_pos p.1 p.2
    have hhat : (maxNIndepCount p.1 p.2 : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (maxNIndepCount_pos p.1 p.2)
    have hcntR : (kingIndepCount p.1 p.2 : ℝ) ≤
        ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * (maxNIndepCount p.1 p.2 : ℝ) := by exact_mod_cast hcnt
    have hlog_le : Real.log (kingIndepCount p.1 p.2) ≤ Real.log ((p.1 : ℝ) + 1) +
        Real.log ((p.2 : ℝ) + 1) + Real.log (maxNIndepCount p.1 p.2) := by
      refine (Real.log_le_log hN_pos hcntR).trans_eq ?_
      rw [Real.log_mul (mul_ne_zero (by positivity) (by positivity)) hhat,
        Real.log_mul (by positivity) (by positivity)]
    dsimp [g]; rw [kappaRect_def, hatKappa_def]
    rw [show Real.log (kingIndepCount p.1 p.2) / ((p.1 : ℝ) * p.2) -
          Real.log ((p.1 : ℝ) + 1) / (p.1 : ℝ) * (1 / (p.2 : ℝ)) -
          (1 / (p.1 : ℝ)) * (Real.log ((p.2 : ℝ) + 1) / (p.2 : ℝ)) =
          (Real.log (kingIndepCount p.1 p.2) - Real.log ((p.1 : ℝ) + 1) -
            Real.log ((p.2 : ℝ) + 1)) / ((p.1 : ℝ) * p.2) by
        field_simp [hm_pos.ne', hn_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [(Filter.eventually_ge_atTop 1).prod_mk (Filter.eventually_ge_atTop 1)] with p hp
    have hhat_pos : (0 : ℝ) < maxNIndepCount p.1 p.2 := by
      exact_mod_cast maxNIndepCount_pos p.1 p.2
    have hle : (maxNIndepCount p.1 p.2 : ℝ) ≤ kingIndepCount p.1 p.2 := by
      rw [maxNIndepCount_def]
      exact_mod_cast kingNIndepCount_le_kingIndepCount p.1 p.2 (maxCountArg p.1 p.2)
    rw [hatKappa_def, kappaRect_def]
    exact div_le_div_of_nonneg_right (Real.log_le_log hhat_pos hle) (by positivity)

end PeakFreeEnergy

/-! ### Quadratic Log-Interpolation and Rounding Identities -/

section QuadraticInterpolation

/-- Quadratic-interpolated maximizer `\bar{c}_{m \times n}` of `\ln N_{m \times n, c}` across the
three-point stencil `{c - 1, c, c + 1}` around `c = maxCountArg m n` when `1 \le c` and
`1 \le N_{m \times n, c + 1}` (so all three logarithmic counts are finite), falling back to `c`
on boundary stencils. -/
noncomputable def interpMaxArg (m n : ℕ) : ℝ :=
  let c := maxCountArg m n
  let ym := Real.log (kingNIndepCount m n (c - 1))
  let y0 := Real.log (kingNIndepCount m n c)
  let yp := Real.log (kingNIndepCount m n (c + 1))
  if 1 ≤ c ∧ 1 ≤ kingNIndepCount m n (c + 1) ∧ 2 * y0 - ym - yp ≠ 0 then
    (c : ℝ) + (yp - ym) / (2 * (2 * y0 - ym - yp))
  else (c : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.interpMaxArg`. -/
theorem interpMaxArg_def (m n : ℕ) :
    interpMaxArg m n =
      let c := maxCountArg m n
      let ym := Real.log (kingNIndepCount m n (c - 1))
      let y0 := Real.log (kingNIndepCount m n c)
      let yp := Real.log (kingNIndepCount m n (c + 1))
      if 1 ≤ c ∧ 1 ≤ kingNIndepCount m n (c + 1) ∧ 2 * y0 - ym - yp ≠ 0 then
        (c : ℝ) + (yp - ym) / (2 * (2 * y0 - ym - yp))
      else (c : ℝ) := rfl

/-- Interpolation-adjusted maximum entropy density
`\rho_{m \times n} = \bar{c}_{m \times n} / (m n)`. -/
noncomputable def maxEntropyDensity (m n : ℕ) : ℝ := interpMaxArg m n / ((m : ℝ) * n)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.maxEntropyDensity`. -/
theorem maxEntropyDensity_def (m n : ℕ) :
    maxEntropyDensity m n = interpMaxArg m n / ((m : ℝ) * n) := rfl

/-- Quadratic interpolating polynomial passing through `(c - 1, \ln N_{m \times n, c - 1})`,
`(c, \ln N_{m \times n, c})`, and `(c + 1, \ln N_{m \times n, c + 1})` where
`c = maxCountArg m n`. -/
noncomputable def interpQuad (m n : ℕ) (x : ℝ) : ℝ :=
  let c := maxCountArg m n
  let ym := Real.log (kingNIndepCount m n (c - 1))
  let y0 := Real.log (kingNIndepCount m n c)
  let yp := Real.log (kingNIndepCount m n (c + 1))
  y0 + ((yp - ym) / 2) * (x - c) + ((ym + yp - 2 * y0) / 2) * (x - c) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2505_12776.interpQuad`. -/
theorem interpQuad_def (m n : ℕ) (x : ℝ) :
    interpQuad m n x =
      let c := maxCountArg m n
      let ym := Real.log (kingNIndepCount m n (c - 1))
      let y0 := Real.log (kingNIndepCount m n c)
      let yp := Real.log (kingNIndepCount m n (c + 1))
      y0 + ((yp - ym) / 2) * (x - c) + ((ym + yp - 2 * y0) / 2) * (x - c) ^ 2 := rfl

private lemma kingNIndepCount_pred_maxCountArg_pos (m n : ℕ) :
    1 ≤ kingNIndepCount m n (maxCountArg m n - 1) :=
  kingNIndepCount_pos_of_le ((Nat.sub_le _ _).trans (maxCountArg_le_maxKingIndepNum m n))

private lemma quad_vertex_le (y0 ym yp t : ℝ) (hd : 0 < 2 * y0 - ym - yp) :
    y0 + ((yp - ym) / 2) * t + ((ym + yp - 2 * y0) / 2) * t ^ 2 ≤
      y0 + ((yp - ym) / 2) * ((yp - ym) / (2 * (2 * y0 - ym - yp))) +
        ((ym + yp - 2 * y0) / 2) * ((yp - ym) / (2 * (2 * y0 - ym - yp))) ^ 2 := by
  let d := 2 * y0 - ym - yp; let t0 := (yp - ym) / (2 * d)
  have h1 : (yp - ym) / 2 = d * t0 := by dsimp [d, t0]; have hd' : d ≠ 0 := hd.ne'; field_simp
  have h2 : (ym + yp - 2 * y0) / 2 = -(d / 2) := by dsimp [d]; ring
  have hdiff : (y0 + ((yp - ym) / 2) * t0 + ((ym + yp - 2 * y0) / 2) * t0 ^ 2) -
      (y0 + ((yp - ym) / 2) * t + ((ym + yp - 2 * y0) / 2) * t ^ 2) =
      (d / 2) * (t - t0) ^ 2 := by rw [h1, h2]; ring
  have hnonneg : 0 ≤ (d / 2) * (t - t0) ^ 2 := by have : 0 < d := hd; positivity
  linarith

private lemma interpMaxArg_stencil_bounds {m n : ℕ} (hc : 1 ≤ maxCountArg m n)
    (hp : 1 ≤ kingNIndepCount m n (maxCountArg m n + 1)) :
    let c := maxCountArg m n
    let ym := Real.log (kingNIndepCount m n (c - 1))
    let y0 := Real.log (kingNIndepCount m n c)
    let yp := Real.log (kingNIndepCount m n (c + 1))
    0 < 2 * y0 - ym - yp ∧
      (c : ℝ) - 1 / 2 < interpMaxArg m n ∧
      interpMaxArg m n ≤ (c : ℝ) + 1 / 2 ∧
      (kingNIndepCount m n (c + 1) < kingNIndepCount m n c →
        interpMaxArg m n < (c : ℝ) + 1 / 2) := by
  let c := maxCountArg m n
  let Nm := kingNIndepCount m n (c - 1)
  let N0 := kingNIndepCount m n c
  let Np := kingNIndepCount m n (c + 1)
  let ym := Real.log Nm; let y0 := Real.log N0; let yp := Real.log Np
  have hNm : 1 ≤ Nm := kingNIndepCount_pred_maxCountArg_pos m n
  have hlt_m : Nm < N0 := lt_maxNIndepCount_of_lt_maxCountArg (by dsimp [c]; omega)
  have hle_p : Np ≤ N0 := kingNIndepCount_le_maxNIndepCount m n (c + 1)
  have hym_lt : ym < y0 := Real.log_lt_log (by exact_mod_cast hNm) (by exact_mod_cast hlt_m)
  have hyp_le : yp ≤ y0 := Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hle_p)
  have hd_pos : 0 < 2 * y0 - ym - yp := by linarith
  have hinterp : interpMaxArg m n = (c : ℝ) + (yp - ym) / (2 * (2 * y0 - ym - yp)) := by
    rw [interpMaxArg_def]; dsimp only; split_ifs with h
    · rfl
    · exfalso; exact h ⟨hc, hp, hd_pos.ne'⟩
  have hlow : -1 / 2 < (yp - ym) / (2 * (2 * y0 - ym - yp)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hhigh : (yp - ym) / (2 * (2 * y0 - ym - yp)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨hd_pos, by rw [hinterp]; linarith, by rw [hinterp]; linarith, fun hstrict ↦ ?_⟩
  have hyp_lt : yp < y0 := Real.log_lt_log (by exact_mod_cast hp) (by exact_mod_cast hstrict)
  have hhigh_lt : (yp - ym) / (2 * (2 * y0 - ym - yp)) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  rw [hinterp]; linarith

/-- Whenever `1 \le c_{m \times n}` and `1 \le N_{m \times n, c_{m \times n} + 1}` (so all three
stencil counts are positive), `interpQuad m n` interpolates `\ln N_{m \times n, \cdot}` at
`c - 1, c, c + 1` and attains its global maximum at `interpMaxArg m n`. -/
theorem interpQuad_spec {m n : ℕ} (hc : 1 ≤ maxCountArg m n)
    (hp : 1 ≤ kingNIndepCount m n (maxCountArg m n + 1)) :
    interpQuad m n ((maxCountArg m n : ℝ) - 1) =
      Real.log (kingNIndepCount m n (maxCountArg m n - 1)) ∧
    interpQuad m n (maxCountArg m n : ℝ) = Real.log (kingNIndepCount m n (maxCountArg m n)) ∧
    interpQuad m n ((maxCountArg m n : ℝ) + 1) =
      Real.log (kingNIndepCount m n (maxCountArg m n + 1)) ∧
    ∀ x : ℝ, interpQuad m n x ≤ interpQuad m n (interpMaxArg m n) := by
  refine ⟨by rw [interpQuad_def]; ring, by rw [interpQuad_def]; ring,
    by rw [interpQuad_def]; ring, fun x ↦ ?_⟩
  have hd : 0 < 2 * Real.log (kingNIndepCount m n (maxCountArg m n)) -
      Real.log (kingNIndepCount m n (maxCountArg m n - 1)) -
      Real.log (kingNIndepCount m n (maxCountArg m n + 1)) :=
    (interpMaxArg_stencil_bounds hc hp).1
  have hinterp : interpMaxArg m n = (maxCountArg m n : ℝ) +
      (Real.log (kingNIndepCount m n (maxCountArg m n + 1)) -
        Real.log (kingNIndepCount m n (maxCountArg m n - 1))) /
      (2 * (2 * Real.log (kingNIndepCount m n (maxCountArg m n)) -
        Real.log (kingNIndepCount m n (maxCountArg m n - 1)) -
        Real.log (kingNIndepCount m n (maxCountArg m n + 1)))) := by
    rw [interpMaxArg_def]; dsimp only; split_ifs with h
    · rfl
    · exfalso; exact h ⟨hc, hp, hd.ne'⟩
  rw [interpQuad_def, interpQuad_def]; dsimp only
  rw [hinterp, add_sub_cancel_left]
  exact quad_vertex_le _ _ _ (x - maxCountArg m n) hd

/-- Under strict descent on the right (`N_{m \times n, c + 1} < N_{m \times n, c}`), floor-rounding
`\lfloor \bar{c}_{m \times n} + 1 / 2 \rfloor` recovers `c_{m \times n}`. -/
theorem floor_interpMaxArg_add_half_eq_of_strict {m n : ℕ}
    (hstrict :
      kingNIndepCount m n (maxCountArg m n + 1) < kingNIndepCount m n (maxCountArg m n)) :
    ⌊interpMaxArg m n + 1 / 2⌋ = (maxCountArg m n : ℤ) := by
  by_cases hst : 1 ≤ maxCountArg m n ∧ 1 ≤ kingNIndepCount m n (maxCountArg m n + 1)
  · obtain ⟨_, hlow, _, hhigh⟩ := interpMaxArg_stencil_bounds hst.1 hst.2
    have hlt := hhigh hstrict
    exact le_antisymm (by rw [Int.floor_le_iff]; push_cast; linarith)
      (by rw [Int.le_floor]; push_cast; linarith)
  · have hval : interpMaxArg m n = (maxCountArg m n : ℝ) := by
      rw [interpMaxArg_def]; dsimp only; split_ifs with h
      · exfalso; exact hst ⟨h.1, h.2.1⟩
      · rfl
    rw [hval]
    exact le_antisymm (by rw [Int.floor_le_iff]; push_cast; linarith)
      (by rw [Int.le_floor]; push_cast; linarith)

/-- Repaired unconditional ceiling-rounding identity: for every `m` and `n`,
`\lceil \bar{c}_{m \times n} - 1 / 2 \rceil = c_{m \times n}`. -/
theorem ceil_interpMaxArg_sub_half_eq (m n : ℕ) :
    ⌈interpMaxArg m n - 1 / 2⌉ = (maxCountArg m n : ℤ) := by
  by_cases hst : 1 ≤ maxCountArg m n ∧ 1 ≤ kingNIndepCount m n (maxCountArg m n + 1)
  · obtain ⟨_, hlow, hhigh, _⟩ := interpMaxArg_stencil_bounds hst.1 hst.2
    exact le_antisymm (by rw [Int.ceil_le]; push_cast; linarith)
      (by rw [Int.le_ceil_iff]; push_cast; linarith)
  · have hval : interpMaxArg m n = (maxCountArg m n : ℝ) := by
      rw [interpMaxArg_def]; dsimp only; split_ifs with h
      · exfalso; exact hst ⟨h.1, h.2.1⟩
      · rfl
    rw [hval]
    exact le_antisymm (by rw [Int.ceil_le]; push_cast; linarith)
      (by rw [Int.le_ceil_iff]; push_cast; linarith)

private lemma maxCountArg_eq_of_spec {m n c₀ : ℕ}
    (hle : ∀ c, kingNIndepCount m n c ≤ kingNIndepCount m n c₀)
    (hlt : ∀ c < c₀, kingNIndepCount m n c < kingNIndepCount m n c₀) :
    maxCountArg m n = c₀ := by
  rcases lt_trichotomy (maxCountArg m n) c₀ with h1 | h2 | h3
  · have hstrict := hlt (maxCountArg m n) h1; rw [← maxNIndepCount_def] at hstrict
    exact absurd (kingNIndepCount_le_maxNIndepCount m n c₀) (not_le_of_gt hstrict)
  · exact h2
  · have hstrict := lt_maxNIndepCount_of_lt_maxCountArg h3; rw [maxNIndepCount_def] at hstrict
    exact absurd (hle (maxCountArg m n)) (not_le_of_gt hstrict)

/-- For `(m, n) = (1, 19)`, the smallest maximizing vertex count is `c_{1 \times 19} = 5`. -/
theorem maxCountArg_1_19 : maxCountArg 1 19 = 5 := by
  apply maxCountArg_eq_of_spec
  · intro c; rw [kingNIndepCount_one_left, kingNIndepCount_one_left]
    by_cases hc : c ≤ 20
    · exact (by decide : ∀ k ∈ Finset.range 21, Nat.choose (20 - k) k ≤ Nat.choose (20 - 5) 5)
        c (Finset.mem_range.mpr (by omega))
    · rw [show 19 + 1 - c = 0 by omega,
        show Nat.choose 0 c = 0 by cases c with | zero => omega | succ c' => simp]
      exact Nat.zero_le _
  · intro c hc; rw [kingNIndepCount_one_left, kingNIndepCount_one_left]
    exact (by decide : ∀ k ∈ Finset.range 5, Nat.choose (20 - k) k < Nat.choose (20 - 5) 5)
      c (Finset.mem_range.mpr hc)

/-- Exact interpolated maximizer at `(m, n) = (1, 19)`: `\bar{c}_{1 \times 19} = 11 / 2`. -/
theorem interpMaxArg_1_19 : interpMaxArg 1 19 = 11 / 2 := by
  rw [interpMaxArg_def, maxCountArg_1_19]; dsimp only
  rw [show kingNIndepCount 1 19 4 = 1820 by rw [kingNIndepCount_one_left]; decide,
    show kingNIndepCount 1 19 5 = 3003 by rw [kingNIndepCount_one_left]; decide,
    show kingNIndepCount 1 19 6 = 3003 by rw [kingNIndepCount_one_left]; decide]
  push_cast
  have hdiff : Real.log 3003 - Real.log 1820 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num)))
  split_ifs with h
  · have hden : 2 * Real.log 3003 - Real.log 1820 - Real.log 3003 =
        Real.log 3003 - Real.log 1820 := by ring
    rw [hden]; field_simp; ring
  · exact absurd ⟨trivial, trivial, fun h0 ↦ hdiff (by linarith)⟩ h

/-- Counterexample to unconditional floor-rounding at `(m, n) = (1, 19)`:
`1 \le c_{1 \times 19}`, `1 \le N_{1 \times 19, c_{1 \times 19} + 1}`, yet
`\lfloor \bar{c}_{1 \times 19} + 1 / 2 \rfloor = 6 \ne 5 = c_{1 \times 19}`. -/
theorem floor_interpMaxArg_1_19_add_half_ne :
    1 ≤ maxCountArg 1 19 ∧
      1 ≤ kingNIndepCount 1 19 (maxCountArg 1 19 + 1) ∧
      ⌊interpMaxArg 1 19 + 1 / 2⌋ = 6 ∧
      ⌊interpMaxArg 1 19 + 1 / 2⌋ ≠ (maxCountArg 1 19 : ℤ) := by
  have hc : 1 ≤ maxCountArg 1 19 := by rw [maxCountArg_1_19]; omega
  have hp : 1 ≤ kingNIndepCount 1 19 (maxCountArg 1 19 + 1) := by
    rw [maxCountArg_1_19, kingNIndepCount_one_left]; decide
  refine ⟨hc, hp, ?_, ?_⟩ <;> rw [interpMaxArg_1_19]
  · rw [show (11 / 2 : ℝ) + 1 / 2 = ((6 : ℤ) : ℝ) by norm_num]; exact Int.floor_intCast 6
  · rw [maxCountArg_1_19, show (11 / 2 : ℝ) + 1 / 2 = ((6 : ℤ) : ℝ) by norm_num,
      Int.floor_intCast]
    decide

end QuadraticInterpolation

end Papers.arxiv_2505_12776
