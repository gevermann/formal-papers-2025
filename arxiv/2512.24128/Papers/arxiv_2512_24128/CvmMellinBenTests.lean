module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Zipf.Cdf

import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Cramér–von Mises, Meintanis Mellin, and Betsch–Ebner–Nestmann Competitor Tests

Formalization of three competitor goodness-of-fit test statistics and structural identities from
Section 3 of Bruno Ebner and Daniel Hlubinka, *"A goodness-of-fit test for
the Zeta distribution with unknown parameter"*, `arXiv:2512.24128v1`:

* **Henze (1996) discrete Cramér–von Mises tests**: `empiricalCdfNat`, `empiricalPmfNat`,
  `cvmApproxStat` ($C_n^a$), `cvmEmpiricalStat` ($C_n^e$), finite-sum collapse
  (`cvmEmpiricalStat_eq_sum_Icc`), and nonnegativity (`cvmEmpiricalStat_nonneg`).
* **Meintanis (2009) Mellin-transform test**: `empiricalMellin` ($M_n(t)$), `meintanisStat`
  ($Z_{n,\beta}$), `Set.Ioi 0` integrability (`meintanis_integrableOn_Ioi`), squared-difference
  form (`meintanisStat_eq_integral_sq`), and population Mellin identity
  (`integral_rpow_neg_zipfMeasure`).
* **Betsch–Ebner–Nestmann (2022) characterization test**: `benEmpiricalTransform` ($e_n(k)$),
  `benStat` ($S_{\mathrm{BEN}}$), all-`1 < s` characterization identity
  (`integral_ben_identity_zipfMeasure`), series form (`benStat_eq_tsum`), and zero criteria.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2512_24128

/-! ### Empirical Distribution Function, Empirical PMF, and Henze (1996) Statistics -/

section Henze

/-- The empirical cumulative distribution function $\widehat{F}_n(k) = n^{-1} \sum_{j=1}^n
\mathbf{1}\{X_j \le k\}$ evaluated at $k \in \mathbb{N}$. Totalized to $0$ when $n = 0$. -/
noncomputable def empiricalCdfNat (n : ℕ) (X : Fin n → ℕ) (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, if X j ≤ k then 1 else 0

/-- Unfolding identity for `Papers.arxiv_2512_24128.empiricalCdfNat`. -/
lemma empiricalCdfNat_def (n : ℕ) (X : Fin n → ℕ) (k : ℕ) :
    empiricalCdfNat n X k = (n : ℝ)⁻¹ * ∑ j : Fin n, if X j ≤ k then 1 else 0 :=
  rfl

@[simp]
lemma empiricalCdfNat_zero (X : Fin 0 → ℕ) (k : ℕ) : empiricalCdfNat 0 X k = 0 := by
  simp [empiricalCdfNat_def]

/-- The empirical probability mass function $\widehat{F}_n(k) - \widehat{F}_n(k - 1) =
n^{-1} \sum_{j=1}^n \mathbf{1}\{X_j = k\}$ evaluated at $k \in \mathbb{N}$. Totalized to $0$ when
$n = 0$. -/
noncomputable def empiricalPmfNat (n : ℕ) (X : Fin n → ℕ) (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, if X j = k then 1 else 0

/-- Unfolding identity for `Papers.arxiv_2512_24128.empiricalPmfNat`. -/
lemma empiricalPmfNat_def (n : ℕ) (X : Fin n → ℕ) (k : ℕ) :
    empiricalPmfNat n X k = (n : ℝ)⁻¹ * ∑ j : Fin n, if X j = k then 1 else 0 :=
  rfl

@[simp]
lemma empiricalPmfNat_zero (X : Fin 0 → ℕ) (k : ℕ) : empiricalPmfNat 0 X k = 0 := by
  simp [empiricalPmfNat_def]

/-- Nonnegativity of `Papers.arxiv_2512_24128.empiricalCdfNat`. -/
theorem empiricalCdfNat_nonneg (n : ℕ) (X : Fin n → ℕ) (k : ℕ) :
    0 ≤ empiricalCdfNat n X k := by
  rw [empiricalCdfNat_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Upper bound `empiricalCdfNat n X k ≤ 1` for every sample and threshold. -/
theorem empiricalCdfNat_le_one (n : ℕ) (X : Fin n → ℕ) (k : ℕ) :
    empiricalCdfNat n X k ≤ 1 := by
  rw [empiricalCdfNat_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsum : (∑ j : Fin n, if X j ≤ k then (1 : ℝ) else 0) ≤ n := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
        (fun j _ ↦ show (if X j ≤ k then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num)
    calc (n : ℝ)⁻¹ * ∑ j : Fin n, (if X j ≤ k then (1 : ℝ) else 0)
        ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

/-- Monotonicity of `Papers.arxiv_2512_24128.empiricalCdfNat` in the cutoff `k`. -/
theorem empiricalCdfNat_mono (n : ℕ) (X : Fin n → ℕ) : Monotone (empiricalCdfNat n X) := by
  intro a b hab
  rw [empiricalCdfNat_def, empiricalCdfNat_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h₁.trans hab) h₂
  · exact zero_le_one
  · exact le_rfl

/-- Nonnegativity of `Papers.arxiv_2512_24128.empiricalPmfNat`. -/
theorem empiricalPmfNat_nonneg (n : ℕ) (X : Fin n → ℕ) (k : ℕ) :
    0 ≤ empiricalPmfNat n X k := by
  rw [empiricalPmfNat_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Above the sample maximum `Finset.univ.sup X`, the empirical PMF vanishes identically. -/
theorem empiricalPmfNat_eq_zero_of_sup_lt {n : ℕ} {X : Fin n → ℕ} {k : ℕ}
    (hk : Finset.univ.sup X < k) : empiricalPmfNat n X k = 0 := by
  rw [empiricalPmfNat_def]
  have hsum : (∑ j : Fin n, if X j = k then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hlt : X j < k := lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) hk
    simp [hlt.ne]
  rw [hsum, mul_zero]

/-- For every `k ≥ 1`, the step difference `empiricalCdfNat n X k - empiricalCdfNat n X (k - 1)`
equals `empiricalPmfNat n X k`. -/
theorem empiricalCdfNat_sub_pred {n : ℕ} {X : Fin n → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    empiricalCdfNat n X k - empiricalCdfNat n X (k - 1) = empiricalPmfNat n X k := by
  rw [empiricalCdfNat_def, empiricalCdfNat_def, empiricalPmfNat_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h1 h2 h3 <;> first | omega | norm_num

/-- For a nonempty sample (`0 < n`), `empiricalCdfNat n X k = 1` whenever `Finset.univ.sup X ≤ k`.
-/
theorem empiricalCdfNat_eq_one_of_sup_le {n : ℕ} (hn : 0 < n) {X : Fin n → ℕ} {k : ℕ}
    (hk : Finset.univ.sup X ≤ k) : empiricalCdfNat n X k = 1 := by
  rw [empiricalCdfNat_def]
  have hsum : (∑ j : Fin n, if X j ≤ k then (1 : ℝ) else 0) = n := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (if X j ≤ k then (1 : ℝ) else 0) = 1 := fun j _ ↦
      ite_eq_left ((Finset.le_sup (Finset.mem_univ j)).trans hk)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Henze's (1996) approximate Cramér–von Mises statistic
$C_n^a = n \sum_{k=1}^{\ell} (\widehat{F}_n(k) - F(k; \widehat{s}_n))^2
\mathbb{P}[X = k; \widehat{s}_n] + R(\ell)$
for the Zeta distribution with estimated parameter `s_hat`, truncation `l`, and remainder `R`. -/
noncomputable def cvmApproxStat (l : ℕ) (R s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) : ℝ :=
  (n : ℝ) * ∑ k ∈ Finset.Icc 1 l,
    (empiricalCdfNat n X k - (zipfMeasure s_hat).real (Set.Iic k)) ^ 2 * zipfWeightReal s_hat k + R

/-- Unfolding identity for `Papers.arxiv_2512_24128.cvmApproxStat`. -/
lemma cvmApproxStat_def (l : ℕ) (R s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    cvmApproxStat l R s_hat n X =
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 l,
        (empiricalCdfNat n X k - (zipfMeasure s_hat).real (Set.Iic k)) ^ 2 *
          zipfWeightReal s_hat k + R :=
  rfl

/-- Explicit Riemann-zeta expansion of `Papers.arxiv_2512_24128.cvmApproxStat` for `1 < s_hat`,
rewriting the theoretical CDF via `TauCeti.Probability.zipfMeasure_real_Iic`. -/
theorem cvmApproxStat_eq {l : ℕ} {R s_hat : ℝ} (hs : 1 < s_hat) (n : ℕ) (X : Fin n → ℕ) :
    cvmApproxStat l R s_hat n X =
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 l,
        (empiricalCdfNat n X k -
          ∑ j ∈ Finset.Iic k, (j : ℝ) ^ (-s_hat) / (riemannZeta s_hat).re) ^ 2 *
          ((k : ℝ) ^ (-s_hat) / (riemannZeta s_hat).re) + R := by
  rw [cvmApproxStat_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zipfMeasure_real_Iic hs k, zipfWeightReal_def]

/-- Henze's (1996) empirical-weight Cramér–von Mises statistic
$C_n^e = n \sum_{k=1}^{\infty} (\widehat{F}_n(k) - F(k; \widehat{s}_n))^2
(\widehat{F}_n(k) - \widehat{F}_n(k - 1))$. -/
noncomputable def cvmEmpiricalStat (s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) : ℝ :=
  (n : ℝ) * ∑' k : ℕ, if 1 ≤ k then
    (empiricalCdfNat n X k - (zipfMeasure s_hat).real (Set.Iic k)) ^ 2 *
      (empiricalCdfNat n X k - empiricalCdfNat n X (k - 1))
    else 0

/-- Unfolding identity for `Papers.arxiv_2512_24128.cvmEmpiricalStat`. -/
lemma cvmEmpiricalStat_def (s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    cvmEmpiricalStat s_hat n X =
      (n : ℝ) * ∑' k : ℕ, if 1 ≤ k then
        (empiricalCdfNat n X k - (zipfMeasure s_hat).real (Set.Iic k)) ^ 2 *
          (empiricalCdfNat n X k - empiricalCdfNat n X (k - 1))
        else 0 :=
  rfl

@[simp]
lemma cvmEmpiricalStat_zero (s_hat : ℝ) (X : Fin 0 → ℕ) :
    cvmEmpiricalStat s_hat 0 X = 0 := by
  simp [cvmEmpiricalStat_def]

/-- Exact finite-sum reduction of `Papers.arxiv_2512_24128.cvmEmpiricalStat`: all summands with
`k > Finset.univ.sup X` vanish, so `C_n^e` equals a finite sum over
`Finset.Icc 1 (Finset.univ.sup X)` with at most `M = max X_i` nonzero terms. -/
theorem cvmEmpiricalStat_eq_sum_Icc (s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    cvmEmpiricalStat s_hat n X =
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 (Finset.univ.sup X),
        (empiricalCdfNat n X k - (zipfMeasure s_hat).real (Set.Iic k)) ^ 2 *
          empiricalPmfNat n X k := by
  rw [cvmEmpiricalStat_def]
  congr 1
  rw [tsum_eq_sum (s := Finset.Icc 1 (Finset.univ.sup X))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    simp only [hk1, ↓reduceIte, empiricalCdfNat_sub_pred hk1]
  · intro k hk
    by_cases hk1 : 1 ≤ k
    · have hgt : Finset.univ.sup X < k := by
        rw [Finset.mem_Icc, not_and, not_le] at hk
        exact hk hk1
      simp only [hk1, ↓reduceIte, empiricalCdfNat_sub_pred hk1,
        empiricalPmfNat_eq_zero_of_sup_lt hgt, mul_zero]
    · simp only [hk1, ↓reduceIte]

/-- Nonnegativity of Henze's empirical-weight Cramér–von Mises statistic `cvmEmpiricalStat`. -/
theorem cvmEmpiricalStat_nonneg (s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    0 ≤ cvmEmpiricalStat s_hat n X := by
  rw [cvmEmpiricalStat_eq_sum_Icc]
  exact mul_nonneg (Nat.cast_nonneg n)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (empiricalPmfNat_nonneg n X k))

end Henze

/-! ### Meintanis (2009) Mellin-Transform Goodness-of-Fit Test -/

section Meintanis

/-- Empirical Mellin transform $M_n(t) = n^{-1} \sum_{j=1}^n X_j^{-t}$ for $t \ge 0$. Totalized
to $0$ when $n = 0$. -/
noncomputable def empiricalMellin (n : ℕ) (X : Fin n → ℕ) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, (X j : ℝ) ^ (-t)

/-- Unfolding identity for `Papers.arxiv_2512_24128.empiricalMellin`. -/
lemma empiricalMellin_def (n : ℕ) (X : Fin n → ℕ) (t : ℝ) :
    empiricalMellin n X t = (n : ℝ)⁻¹ * ∑ j : Fin n, (X j : ℝ) ^ (-t) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2512_24128.empiricalMellin`. -/
theorem empiricalMellin_nonneg (n : ℕ) (X : Fin n → ℕ) (t : ℝ) :
    0 ≤ empiricalMellin n X t := by
  rw [empiricalMellin_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Unit upper bound `empiricalMellin n X t ≤ 1` for every `0 ≤ t`, sample size `n`, and
sequence `X : Fin n → ℕ`. -/
theorem empiricalMellin_le_one {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (X : Fin n → ℕ) :
    empiricalMellin n X t ≤ 1 := by
  rw [empiricalMellin_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hterm (j : Fin n) : (X j : ℝ) ^ (-t) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (X j) with hx | hx
      · rw [hx, Nat.cast_zero]
        rcases eq_or_lt_of_le ht with rfl | htp
        · simp
        · rw [Real.zero_rpow (neg_ne_zero.mpr htp.ne')]
          exact zero_le_one
      · have hx1 : (1 : ℝ) ≤ X j := by exact_mod_cast hx
        exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr ht)
    have hsum : ∑ j : Fin n, (X j : ℝ) ^ (-t) ≤ n := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ ↦ hterm j
    calc (n : ℝ)⁻¹ * ∑ j : Fin n, (X j : ℝ) ^ (-t)
        ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

/-- Continuity of `empiricalMellin n X` on `Set.Ioi 0`. -/
theorem continuousOn_empiricalMellin_Ioi (n : ℕ) (X : Fin n → ℕ) :
    ContinuousOn (empiricalMellin n X) (Set.Ioi 0) := by
  have hsum (s : Finset (Fin n)) :
      ContinuousOn (fun t : ℝ ↦ ∑ j ∈ s, (X j : ℝ) ^ (-t)) (Set.Ioi 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      refine ContinuousOn.add ?_ ih
      rcases Nat.eq_zero_or_pos (X a) with hx | hx
      · refine ContinuousOn.congr (f := fun _ : ℝ ↦ (0 : ℝ)) continuousOn_const fun t ht ↦ ?_
        have htp : 0 < t := ht
        simp [hx, Real.zero_rpow (neg_ne_zero.mpr htp.ne')]
      · exact (continuous_const.rpow (continuous_neg : Continuous fun t : ℝ ↦ -t)
          fun _ ↦ Or.inl (Nat.cast_ne_zero.mpr hx.ne')).continuousOn
  exact continuousOn_const.mul (hsum Finset.univ)

/-- Meintanis (2009) Mellin-transform goodness-of-fit test statistic
$Z_{n,\beta} = n \int_0^\infty \bigl[\zeta^2(\widehat{s}_n) M_n^2(t) + \zeta^2(\widehat{s}_n + t)
- 2 \zeta(\widehat{s}_n) \zeta(\widehat{s}_n + t) M_n(t)\bigr] e^{-\beta t}\,\mathrm{d}t$. -/
noncomputable def meintanisStat (β s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) : ℝ :=
  (n : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
    (((riemannZeta (s_hat : ℂ)).re) ^ 2 * (empiricalMellin n X t) ^ 2
      + ((riemannZeta ((s_hat + t : ℝ) : ℂ)).re) ^ 2
      - 2 * (riemannZeta (s_hat : ℂ)).re * (riemannZeta ((s_hat + t : ℝ) : ℂ)).re *
          empiricalMellin n X t) *
      Real.exp (-β * t)

/-- Unfolding identity for `Papers.arxiv_2512_24128.meintanisStat`. -/
lemma meintanisStat_def (β s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    meintanisStat β s_hat n X =
      (n : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
        (((riemannZeta (s_hat : ℂ)).re) ^ 2 * (empiricalMellin n X t) ^ 2
          + ((riemannZeta ((s_hat + t : ℝ) : ℂ)).re) ^ 2
          - 2 * (riemannZeta (s_hat : ℂ)).re * (riemannZeta ((s_hat + t : ℝ) : ℂ)).re *
              empiricalMellin n X t) *
          Real.exp (-β * t) :=
  rfl

@[simp]
lemma meintanisStat_zero (β s_hat : ℝ) (X : Fin 0 → ℕ) :
    meintanisStat β s_hat 0 X = 0 := by
  simp [meintanisStat_def]

/-- Integrability on `Set.Ioi 0` of the Meintanis (2009) integrand whenever `0 < β` and
`1 < s_hat`. -/
theorem meintanis_integrableOn_Ioi {β s_hat : ℝ} (hβ : 0 < β) (hs : 1 < s_hat)
    (n : ℕ) (X : Fin n → ℕ) :
    IntegrableOn (fun t : ℝ ↦
      (((riemannZeta (s_hat : ℂ)).re) ^ 2 * (empiricalMellin n X t) ^ 2
        + ((riemannZeta ((s_hat + t : ℝ) : ℂ)).re) ^ 2
        - 2 * (riemannZeta (s_hat : ℂ)).re * (riemannZeta ((s_hat + t : ℝ) : ℂ)).re *
            empiricalMellin n X t) *
        Real.exp (-β * t)) (Set.Ioi 0) := by
  let Z : ℝ := (riemannZeta (s_hat : ℂ)).re
  have hZpos : 0 < Z := riemannZeta_re_pos_of_one_lt hs
  let f : ℝ → ℝ := fun t ↦
    (Z * empiricalMellin n X t - (riemannZeta ((s_hat + t : ℝ) : ℂ)).re) ^ 2 * Real.exp (-β * t)
  rw [show (fun t : ℝ ↦
      (Z ^ 2 * (empiricalMellin n X t) ^ 2 + ((riemannZeta ((s_hat + t : ℝ) : ℂ)).re) ^ 2 -
        2 * Z * (riemannZeta ((s_hat + t : ℝ) : ℂ)).re * empiricalMellin n X t) *
        Real.exp (-β * t)) = f from funext fun t ↦ by dsimp only [f]; ring]
  have hzeta_cont :
      ContinuousOn (fun t : ℝ ↦ (riemannZeta ((s_hat + t : ℝ) : ℂ)).re) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have hne : ((s_hat + t : ℝ) : ℂ) ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    exact (Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ ((s_hat + u : ℝ) : ℂ))
        (differentiableAt_riemannZeta hne).continuousAt (by fun_prop))).continuousWithinAt
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    (((continuousOn_const.mul (continuousOn_empiricalMellin_Ioi n X)).sub hzeta_cont).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hbound : IntegrableOn (fun t : ℝ ↦ Z ^ 2 * Real.exp (-β * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hβ) 0).const_mul (Z ^ 2)
  refine hbound.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hst : 1 < s_hat + t := by linarith
  have hζt_pos : 0 < (riemannZeta ((s_hat + t : ℝ) : ℂ)).re := riemannZeta_re_pos_of_one_lt hst
  have hζt_le : (riemannZeta ((s_hat + t : ℝ) : ℂ)).re ≤ Z :=
    hasSum_le (fun k ↦ Real.rpow_le_rpow_of_exponent_le
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith))
      (hasSum_nat_add_one_rpow_neg_riemannZeta_re hst)
      (hasSum_nat_add_one_rpow_neg_riemannZeta_re hs)
  have hM0 : 0 ≤ empiricalMellin n X t := empiricalMellin_nonneg n X t
  have hM1 : empiricalMellin n X t ≤ 1 := empiricalMellin_le_one ht.le n X
  have hprod0 : 0 ≤ Z * empiricalMellin n X t := mul_nonneg hZpos.le hM0
  have hprod1 : Z * empiricalMellin n X t ≤ Z := mul_le_of_le_one_right hZpos.le hM1
  have habs : |Z * empiricalMellin n X t - (riemannZeta ((s_hat + t : ℝ) : ℂ)).re| ≤ Z :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : (Z * empiricalMellin n X t - (riemannZeta ((s_hat + t : ℝ) : ℂ)).re) ^ 2 ≤ Z ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_pos hZpos] using habs)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
  exact mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)

/-- Squared-difference integral representation of `Papers.arxiv_2512_24128.meintanisStat`. -/
theorem meintanisStat_eq_integral_sq (β s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    meintanisStat β s_hat n X =
      (n : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
        ((riemannZeta (s_hat : ℂ)).re * empiricalMellin n X t -
          (riemannZeta ((s_hat + t : ℝ) : ℂ)).re) ^ 2 * Real.exp (-β * t) := by
  rw [meintanisStat_def]
  congr 2
  ext t
  ring

/-- Nonnegativity of `Papers.arxiv_2512_24128.meintanisStat`. -/
theorem meintanisStat_nonneg (β s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    0 ≤ meintanisStat β s_hat n X := by
  rw [meintanisStat_eq_integral_sq]
  exact mul_nonneg (Nat.cast_nonneg n)
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))

/-- Integrability of the inverse power $k \mapsto k^{-t}$ under `TauCeti.Probability.zipfMeasure s`
whenever `1 < s` and `0 ≤ t`. -/
theorem integrable_rpow_neg_zipfMeasure {s t : ℝ} (hs : 1 < s) (ht : 0 ≤ t) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ (-t)) (zipfMeasure s) := by
  rw [zipfMeasure_eq_sum_dirac hs, integrable_sum_dirac_iff (zipfWeight_ne_top s)]
  refine (hasSum_zipfWeightReal hs).summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) fun k ↦ ?_
  rw [zipfWeight_toReal hs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
  refine mul_le_of_le_one_right (zipfWeightReal_nonneg hs k) ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases eq_or_lt_of_le ht with rfl | htp
    · simp
    · simp [Real.zero_rpow (neg_ne_zero.mpr htp.ne')]
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (neg_nonpos.mpr ht)

/-- Theoretical Mellin transform $\mathbb{E}_{X \sim \mathrm{Zeta}(s)}[X^{-t}] =
\zeta(s + t) / \zeta(s)$ for `1 < s` and `0 ≤ t`. -/
theorem integral_rpow_neg_zipfMeasure {s t : ℝ} (hs : 1 < s) (ht : 0 ≤ t) :
    ∫ k : ℕ, (k : ℝ) ^ (-t) ∂zipfMeasure s =
      (riemannZeta ((s + t : ℝ) : ℂ)).re / (riemannZeta (s : ℂ)).re := by
  rw [zipfMeasure_eq_sum_dirac hs, integral_sum_dirac (zipfWeight_ne_top s)]
  simp_rw [smul_eq_mul, zipfWeight_toReal hs, zipfWeightReal_def]
  have hterm (k : ℕ) :
      ((k : ℝ) ^ (-s) / (riemannZeta s).re) * (k : ℝ) ^ (-t) =
        (k : ℝ) ^ (-(s + t)) / (riemannZeta s).re := by
    rw [div_mul_eq_mul_div]
    congr 1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hs0 : -s ≠ 0 := by linarith
      have hst0 : -(s + t) ≠ 0 := by linarith
      rw [Nat.cast_zero, Real.zero_rpow hs0, zero_mul, Real.zero_rpow hst0]
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [← Real.rpow_add hkpos]
      ring_nf
  simp_rw [hterm, tsum_div_const]
  rw [(hasSum_nat_rpow_neg_riemannZeta_re (by linarith : 1 < s + t)).tsum_eq]

end Meintanis

/-! ### Betsch–Ebner–Nestmann (2022) Characterization Test -/

section BetschEbnerNestmann

/-- Empirical Stein characterization transform
$e_n(k; \widehat{s}_n) = n^{-1} \sum_{j=1}^n \bigl(1 - (X_j / (X_j + 1))^{\widehat{s}_n}\bigr)
\mathbf{1}\{X_j \ge k\}$. Totalized to $0$ when $n = 0$. -/
noncomputable def benEmpiricalTransform (n : ℕ) (s_hat : ℝ) (X : Fin n → ℕ) (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, if k ≤ X j then 1 - ((X j : ℝ) / ((X j : ℝ) + 1)) ^ s_hat else 0

/-- Unfolding identity for `Papers.arxiv_2512_24128.benEmpiricalTransform`. -/
lemma benEmpiricalTransform_def (n : ℕ) (s_hat : ℝ) (X : Fin n → ℕ) (k : ℕ) :
    benEmpiricalTransform n s_hat X k =
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        if k ≤ X j then 1 - ((X j : ℝ) / ((X j : ℝ) + 1)) ^ s_hat else 0 :=
  rfl

/-- Above the sample maximum `Finset.univ.sup X`, `benEmpiricalTransform` vanishes identically. -/
theorem benEmpiricalTransform_eq_zero_of_sup_lt {n : ℕ} (s_hat : ℝ) {X : Fin n → ℕ} {k : ℕ}
    (hk : Finset.univ.sup X < k) : benEmpiricalTransform n s_hat X k = 0 := by
  rw [benEmpiricalTransform_def]
  have hsum :
      (∑ j : Fin n, if k ≤ X j then 1 - ((X j : ℝ) / ((X j : ℝ) + 1)) ^ s_hat else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ (k ≤ X j) := not_le.mpr (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) hk)
    simp [hnot]
  rw [hsum, mul_zero]

/-- Betsch–Ebner–Nestmann (2022) characterization test statistic
$S_{\mathrm{BEN}}(\widehat{s}_n) = \sum_{k=1}^{M_n} (e_n(k; \widehat{s}_n) - \rho_n(k))^2$
where $M_n = \max_{1 \le j \le n} X_j$. -/
noncomputable def benStat (n : ℕ) (s_hat : ℝ) (X : Fin n → ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Finset.univ.sup X),
    (benEmpiricalTransform n s_hat X k - empiricalPmfNat n X k) ^ 2

/-- Unfolding identity for `Papers.arxiv_2512_24128.benStat`. -/
lemma benStat_def (n : ℕ) (s_hat : ℝ) (X : Fin n → ℕ) :
    benStat n s_hat X =
      ∑ k ∈ Finset.Icc 1 (Finset.univ.sup X),
        (benEmpiricalTransform n s_hat X k - empiricalPmfNat n X k) ^ 2 :=
  rfl

@[simp]
lemma benStat_zero (s_hat : ℝ) (X : Fin 0 → ℕ) : benStat 0 s_hat X = 0 := by
  simp [benStat_def]

/-- Integrability of the Betsch–Ebner–Nestmann characterization integrand under `zipfMeasure s` for
all `1 < s` and `k : ℕ`. -/
theorem integrable_ben_zipfMeasure {s : ℝ} (hs : 1 < s) (k : ℕ) :
    Integrable (fun x : ℕ ↦ if k ≤ x then 1 - ((x : ℝ) / ((x : ℝ) + 1)) ^ s else 0)
      (zipfMeasure s) := by
  rw [zipfMeasure_eq_sum_dirac hs, integrable_sum_dirac_iff (zipfWeight_ne_top s)]
  refine (hasSum_zipfWeightReal hs).summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) fun x ↦ ?_
  rw [zipfWeight_toReal hs]
  refine mul_le_of_le_one_right (zipfWeightReal_nonneg hs x) ?_
  by_cases hx : k ≤ x
  · rw [ite_eq_left hx]
    have h0 : 0 ≤ (x : ℝ) / ((x : ℝ) + 1) := by positivity
    have h1 : (x : ℝ) / ((x : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hr0 : 0 ≤ ((x : ℝ) / ((x : ℝ) + 1)) ^ s := Real.rpow_nonneg h0 s
    have hr1 : ((x : ℝ) / ((x : ℝ) + 1)) ^ s ≤ 1 := Real.rpow_le_one h0 h1 (by linarith)
    rw [Real.norm_of_nonneg (by linarith)]; linarith
  · simp [hx]

/-- Rigorous proof of the Betsch–Ebner–Nestmann (2022) Stein characterization identity
$\mathbb{P}(X = k) = \mathbb{E}\bigl[(1 - (X / (X + 1))^s) \mathbf{1}\{X \ge k\}\bigr]$
for `TauCeti.Probability.zipfMeasure s` across the **entire** parameter range `1 < s` and all
`1 ≤ k` (establishing Remark 3.1 of the source paper rigorously even in the heavy-tailed regime
`1 < s ≤ 2` where the first moment is infinite). -/
theorem integral_ben_identity_zipfMeasure {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) :
    (zipfMeasure s).real {k} =
      ∫ x, (if k ≤ x then 1 - ((x : ℝ) / ((x : ℝ) + 1)) ^ s else 0) ∂zipfMeasure s := by
  symm
  rw [zipfMeasure_real_singleton hs k, zipfMeasure_eq_sum_dirac hs,
    integral_sum_dirac (zipfWeight_ne_top s)]
  simp_rw [smul_eq_mul, zipfWeight_toReal hs]
  let f : ℕ → ℝ := fun x ↦
    zipfWeightReal s x * if k ≤ x then 1 - ((x : ℝ) / ((x : ℝ) + 1)) ^ s else 0
  change ∑' x : ℕ, f x = zipfWeightReal s k
  have hshift (m : ℕ) : f (m + k) = zipfWeightReal s (m + k) - zipfWeightReal s (m + 1 + k) := by
    have hm : k ≤ m + k := Nat.le_add_left k m
    have hpos : (0 : ℝ) < (m + k : ℕ) := Nat.cast_pos.mpr (hk.trans hm)
    have hpos1 : (0 : ℝ) < ((m + k : ℕ) : ℝ) + 1 := by positivity
    dsimp only [f]
    rw [ite_eq_left hm]
    simp_rw [zipfWeightReal_def]
    have hmul : ((m + k : ℕ) : ℝ) ^ (-s) *
        (((m + k : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) + 1)) ^ s =
        (((m + k : ℕ) : ℝ) + 1) ^ (-s) := by
      rw [Real.div_rpow hpos.le hpos1.le s, Real.rpow_neg hpos.le, Real.rpow_neg hpos1.le]
      have hne : ((m + k : ℕ) : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hpos s).ne'
      field_simp [hne]
    have hcast : ((m + 1 + k : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, mul_sub, mul_one, div_mul_eq_mul_div, hmul]
  have hnonneg (m : ℕ) : 0 ≤ zipfWeightReal s (m + k) - zipfWeightReal s (m + 1 + k) := by
    rw [sub_nonneg, zipfWeightReal_def, zipfWeightReal_def]
    refine div_le_div_of_nonneg_right ?_ (riemannZeta_re_pos_of_one_lt hs).le
    have hpos : (0 : ℝ) < (m + k : ℕ) := Nat.cast_pos.mpr (hk.trans (Nat.le_add_left k m))
    have hle : ((m + k : ℕ) : ℝ) ≤ ((m + 1 + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + k ≤ m + 1 + k)
    exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
  have htend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      (zipfWeightReal s (m + k) - zipfWeightReal s (m + 1 + k))) atTop
      (𝓝 (zipfWeightReal s k)) := by
    have hsum_eq (N : ℕ) : ∑ m ∈ Finset.range N,
        (zipfWeightReal s (m + k) - zipfWeightReal s (m + 1 + k)) =
        zipfWeightReal s k - zipfWeightReal s (N + k) := by
      simpa only [zero_add, Nat.succ_eq_add_one, add_right_comm] using
        Finset.sum_range_sub' (fun m ↦ zipfWeightReal s (m + k)) N
    simp_rw [hsum_eq]
    have hzero : Tendsto (fun N : ℕ ↦ zipfWeightReal s (N + k)) atTop (𝓝 0) :=
      (hasSum_zipfWeightReal hs).summable.tendsto_atTop_zero.comp (tendsto_add_atTop_nat k)
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  have hhas_shift : HasSum (fun m : ℕ ↦ f (m + k)) (zipfWeightReal s k) := by
    simp_rw [hshift]
    exact (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr htend
  have hprefix : ∑ i ∈ Finset.range k, f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [f, not_le.mpr (Finset.mem_range.mp hi)]
  have hhas : HasSum f (zipfWeightReal s k) := by
    rw [← hasSum_nat_add_iff' k, hprefix, sub_zero]
    exact hhas_shift
  rw [hhas.tsum_eq]

/-- Infinite-series equivalence for `Papers.arxiv_2512_24128.benStat`: all terms with
`k > max X_j` vanish, so `benStat` equals the full sum over `1 ≤ k`. -/
theorem benStat_eq_tsum (n : ℕ) (s_hat : ℝ) (X : Fin n → ℕ) :
    benStat n s_hat X =
      ∑' k : ℕ, if 1 ≤ k then
        (benEmpiricalTransform n s_hat X k - empiricalPmfNat n X k) ^ 2 else 0 := by
  rw [benStat_def, tsum_eq_sum (s := Finset.Icc 1 (Finset.univ.sup X))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [(Finset.mem_Icc.mp hk).1, ↓reduceIte]
  · intro k hk
    by_cases hk1 : 1 ≤ k
    · have hgt : Finset.univ.sup X < k := by
        rw [Finset.mem_Icc, not_and, not_le] at hk
        exact hk hk1
      simp only [hk1, ↓reduceIte, benEmpiricalTransform_eq_zero_of_sup_lt s_hat hgt,
        empiricalPmfNat_eq_zero_of_sup_lt hgt, sub_self, sq_eq_zero_iff]
    · simp only [hk1, ↓reduceIte]

/-- Nonnegativity of `Papers.arxiv_2512_24128.benStat`. -/
theorem benStat_nonneg (n : ℕ) (s_hat : ℝ) (X : Fin n → ℕ) :
    0 ≤ benStat n s_hat X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero characterization of `Papers.arxiv_2512_24128.benStat` on
`Finset.Icc 1 (Finset.univ.sup X)`. -/
theorem benStat_eq_zero_iff (n : ℕ) (s_hat : ℝ) (X : Fin n → ℕ) :
    benStat n s_hat X = 0 ↔
      ∀ k ∈ Finset.Icc 1 (Finset.univ.sup X),
        benEmpiricalTransform n s_hat X k = empiricalPmfNat n X k := by
  rw [benStat_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h k hk ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h k hk)), fun h k hk ↦ ?_⟩
  rw [h k hk, sub_self, sq_eq_zero_iff]

/-- Zero characterization of `Papers.arxiv_2512_24128.benStat` over all positive integers
`1 ≤ k`. -/
theorem benStat_eq_zero_iff_forall (n : ℕ) (s_hat : ℝ) (X : Fin n → ℕ) :
    benStat n s_hat X = 0 ↔
      ∀ k : ℕ, 1 ≤ k → benEmpiricalTransform n s_hat X k = empiricalPmfNat n X k := by
  rw [benStat_eq_zero_iff]
  refine ⟨fun h k hk1 ↦ ?_, fun h k hk ↦ h k (Finset.mem_Icc.mp hk).1⟩
  by_cases hle : k ≤ Finset.univ.sup X
  · exact h k (Finset.mem_Icc.mpr ⟨hk1, hle⟩)
  · have hgt : Finset.univ.sup X < k := not_le.mp hle
    rw [benEmpiricalTransform_eq_zero_of_sup_lt s_hat hgt, empiricalPmfNat_eq_zero_of_sup_lt hgt]

end BetschEbnerNestmann

end Papers.arxiv_2512_24128
