module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2502_09432.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Generalized $q$-Standard Deviation (GSTD), Duality, and Gradient

This module formalizes the $L_p$ generalized standard deviation $\sigma_q(v)$ from
`arXiv:2502.09432` (Table 2, Property `rs:noisValCorr`, and Proposition `rs:kappa`).

## Main definitions

- `gstdMean`: a minimizer $\omega_q(v) \in \arg\min_{w \in \mathbb{R}} \|v - w\mathbf{1}\|_q$.
- `balancedGrad`: the normalized balanced gradient vector $u_q(v)$ from Property `rs:noisValCorr`.

## Main results

- `dotProduct_le_lpNorm_mul`: finite-dimensional Hölder inequality for `lpNorm`.
- `gstd_top`, `gstd_two`, `gstd_one_antitone`: exact closed forms for
  $\sigma_\infty, \sigma_2, \sigma_1$ (Table 2).
- `gstd_eq_sSup_pertDirSet`: repaired duality identity
  $\sigma_q(v) = \max_{k \in \mathcal{K}_p} \langle k, v \rangle$ for all Hölder conjugates
  $p, q \in [1, \infty]$ (Proposition `rs:kappa`), paired with `gstd_literal_min_counterexample`
  refuting the literal $\min$ written at `main.tex:925`.
- `balancedGrad_sum_zero`, `balancedGrad_lpNorm_eq_one`, `balancedGrad_dot_eq_gstd`,
  `hasFDerivAt_gstd`: full verification of Property `rs:noisValCorr` for $1 < q < \infty$ and
  $\sigma_q(v) > 0$.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_09432

section HolderAndGstdBasic

variable {ι S : Type*}

/-- Every Hölder conjugate pair `(p, q)` in `ℝ≥0∞` satisfies `1 ≤ p`. -/
theorem one_le_left_of_holderConjugate {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) : 1 ≤ p := by
  have hinv : p⁻¹ ≤ 1 := le_trans le_self_add (le_of_eq hpq.inv_add_inv_eq_one)
  by_contra hlt
  push Not at hlt
  have hgt : 1 < p⁻¹ := by simpa using ENNReal.inv_lt_inv.mpr hlt
  exact not_lt_of_ge hinv hgt

/-- Every Hölder conjugate pair `(p, q)` in `ℝ≥0∞` satisfies `1 ≤ q`. -/
theorem one_le_right_of_holderConjugate {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) : 1 ≤ q :=
  one_le_left_of_holderConjugate hpq.symm

/-- Finite-dimensional Hölder inequality: `|u ⬝ᵥ v| ≤ lpNorm p u * lpNorm q v` for all Hölder
conjugates `p, q ∈ [1, ∞]`. -/
theorem abs_dotProduct_le_lpNorm_mul [Fintype ι] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (u v : ι → ℝ) : |u ⬝ᵥ v| ≤ lpNorm p u * lpNorm q v := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hq1 : Fact (1 ≤ q) := ⟨one_le_right_of_holderConjugate hpq⟩
  by_cases hp_one : p = 1
  · subst hp_one
    have hq_top : q = ∞ := by
      have h := hpq.inv_add_inv_eq_one
      simp only [inv_one] at h
      have : q⁻¹ = 0 := by
        by_contra hne
        have hpos : 0 < q⁻¹ := pos_iff_ne_zero.mpr hne
        have hgt : (1 : ℝ≥0∞) < 1 + q⁻¹ := by
          simpa using ENNReal.add_lt_add_left (a := (1 : ℝ≥0∞)) ENNReal.one_ne_top hpos
        exact ne_of_gt hgt h
      exact ENNReal.inv_eq_zero.mp this
    subst hq_top
    rw [lpNorm_one]
    calc |u ⬝ᵥ v|
        = |∑ i, u i * v i| := rfl
      _ ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |u i| * lpNorm ∞ v := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le_lpNorm v i) (abs_nonneg _)
      _ = (∑ i, |u i|) * lpNorm ∞ v := (Finset.sum_mul _ _ _).symm
  · by_cases hp_top : p = ∞
    · subst hp_top
      have hq_one : q = 1 := by
        have h := hpq.inv_add_inv_eq_one
        simp only [ENNReal.inv_top, zero_add] at h
        exact ENNReal.inv_eq_one.mp h
      subst hq_one
      rw [lpNorm_one, mul_comm]
      calc |u ⬝ᵥ v|
          = |∑ i, u i * v i| := rfl
        _ ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |v i| * lpNorm ∞ u := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (abs_le_lpNorm u i) (abs_nonneg _)
        _ = (∑ i, |v i|) * lpNorm ∞ u := (Finset.sum_mul _ _ _).symm
    · have hp_gt1 : 1 < p := lt_of_le_of_ne hp1.out (Ne.symm hp_one)
      have hq_top : q ≠ ∞ := by
        intro hq
        subst hq
        have h := hpq.inv_add_inv_eq_one
        simp only [ENNReal.inv_top, add_zero] at h
        exact hp_one (ENNReal.inv_eq_one.mp h)
      have hpr_gt1 : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt1
      have hqr_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hq1.out)) hq_top
      have hpr_pos : 0 < p.toReal := lt_trans zero_lt_one hpr_gt1
      have hconj : p.toReal.HolderConjugate q.toReal := by
        rw [Real.holderConjugate_iff]
        refine ⟨hpr_gt1, ?_⟩
        have h := congr_arg ENNReal.toReal hpq.inv_add_inv_eq_one
        have hp_inv_ne : p⁻¹ ≠ ∞ := by
          rw [ENNReal.inv_ne_top]
          exact ne_of_gt (lt_of_lt_of_le zero_lt_one hp1.out)
        have hq_inv_ne : q⁻¹ ≠ ∞ := by
          rw [ENNReal.inv_ne_top]
          exact ne_of_gt (lt_of_lt_of_le zero_lt_one hq1.out)
        rw [ENNReal.toReal_add hp_inv_ne hq_inv_ne, ENNReal.toReal_inv, ENNReal.toReal_inv,
          ENNReal.toReal_one] at h
        exact h
      rw [lpNorm_eq_sum hpr_pos, lpNorm_eq_sum hqr_pos]
      calc |u ⬝ᵥ v|
          = |∑ i, u i * v i| := rfl
        _ ≤ ∑ i, |u i| * |v i| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            refine Finset.sum_le_sum fun i _ ↦ by rw [abs_mul]
        _ ≤ (∑ i : ι, |(|u i|)| ^ p.toReal) ^ (1 / p.toReal) *
              (∑ i : ι, |(|v i|)| ^ q.toReal) ^ (1 / q.toReal) :=
            Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ |u i|) (fun i ↦ |v i|) hconj
        _ = (∑ i, |u i| ^ p.toReal) ^ (1 / p.toReal) *
              (∑ i, |v i| ^ q.toReal) ^ (1 / q.toReal) := by simp only [abs_abs]

/-- Finite-dimensional Hölder inequality (signed): `u ⬝ᵥ v ≤ lpNorm p u * lpNorm q v`. -/
theorem dotProduct_le_lpNorm_mul [Fintype ι] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (u v : ι → ℝ) : u ⬝ᵥ v ≤ lpNorm p u * lpNorm q v :=
  le_trans (le_abs_self _) (abs_dotProduct_le_lpNorm_mul hpq u v)

/-- The GSTD `σ_q(v)` is always nonnegative for `1 ≤ q`. -/
theorem gstd_nonneg [Fintype S] (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : S → ℝ) : 0 ≤ gstd q v := by
  rw [gstd_eq_sInf]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨w, rfl⟩
  exact lpNorm_nonneg q _

/-- Upper bound `σ_q(v) ≤ ‖v - w 1‖_q` for every scalar shift `w : ℝ`. -/
theorem gstd_le [Fintype S] (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : S → ℝ) (w : ℝ) :
    gstd q v ≤ lpNorm q (fun s ↦ v s - w) := by
  rw [gstd_eq_sInf]
  refine csInf_le ⟨0, ?_⟩ ⟨w, rfl⟩
  rintro _ ⟨u, rfl⟩
  exact lpNorm_nonneg q _

/-- Existence of a `q`-mean minimizer `ω_q(v)` attaining `σ_q(v)` for nonempty `S` and `1 ≤ q`. -/
theorem gstd_exists_minimizer [Fintype S] [Nonempty S] (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : S → ℝ) :
    ∃ w : ℝ, lpNorm q (fun s ↦ v s - w) = gstd q v := by
  classical
  let s₀ : S := Classical.arbitrary S
  let R : ℝ := lpNorm q v
  let K : Set ℝ := Set.Icc (v s₀ - R) (v s₀ + R)
  have hK_ne : K.Nonempty := ⟨v s₀, by
    have hR : 0 ≤ R := lpNorm_nonneg q v
    exact ⟨by linarith, by linarith⟩⟩
  have hcont : Continuous (fun w : ℝ ↦ lpNorm q (fun s ↦ v s - w)) :=
    (continuous_lpNorm q).comp (continuous_pi fun s ↦ continuous_const.sub continuous_id)
  obtain ⟨w₀, hw₀K, hw₀min⟩ := isCompact_Icc.exists_isMinOn hK_ne hcont.continuousOn
  refine ⟨w₀, le_antisymm ?_ (gstd_le q v w₀)⟩
  rw [gstd_eq_sInf]
  refine le_csInf ⟨lpNorm q (fun s ↦ v s - 0), 0, rfl⟩ ?_
  rintro _ ⟨w, rfl⟩
  by_cases hwK : w ∈ K
  · exact hw₀min hwK
  · have hw0 : (0 : ℝ) ∈ K := by
      have h0 : |v s₀| ≤ R := abs_le_lpNorm v s₀
      have habs := abs_le.mp h0
      exact ⟨by linarith, by linarith⟩
    have hle0 : lpNorm q (fun s ↦ v s - w₀) ≤ R := by
      have h := hw₀min hw0
      have hsub : (fun s ↦ v s - 0) = v := by ext s; simp
      simpa [R, hsub] using h
    have hgt : R < |v s₀ - w| := by
      simp only [K, Set.mem_Icc, not_and_or, not_le] at hwK
      rcases hwK with h | h
      · have : v s₀ - w > R := by linarith
        exact lt_of_lt_of_le this (le_abs_self _)
      · have : -(v s₀ - w) > R := by linarith
        exact lt_of_lt_of_le this (neg_le_abs _)
    exact le_trans hle0 (le_trans (le_of_lt hgt) (abs_le_lpNorm (fun s ↦ v s - w) s₀))

/-- A chosen `q`-mean minimizer `ω_q(v) ∈ argmin_{w ∈ ℝ} ‖v - w 1‖_q`. -/
noncomputable def gstdMean [Fintype S] [Nonempty S] (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : S → ℝ) : ℝ :=
  (gstd_exists_minimizer q v).choose

/-- Defining property of `gstdMean`: `‖v - ω_q(v) 1‖_q = σ_q(v)`. -/
theorem lpNorm_sub_gstdMean [Fintype S] [Nonempty S] (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : S → ℝ) :
    lpNorm q (fun s ↦ v s - gstdMean q v) = gstd q v :=
  (gstd_exists_minimizer q v).choose_spec

/-- Shift invariance of GSTD: `σ_q(v + c 1) = σ_q(v)`. -/
theorem gstd_add_const [Fintype S] (q : ℝ≥0∞) (v : S → ℝ) (c : ℝ) :
    gstd q (fun s ↦ v s + c) = gstd q v := by
  rw [gstd_eq_sInf, gstd_eq_sInf]
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w - c, ?_⟩
    congr 1
    ext s
    ring
  · rintro ⟨w, rfl⟩
    refine ⟨w + c, ?_⟩
    congr 1
    ext s
    ring

/-- Positive homogeneity of GSTD: `σ_q(c • v) = |c| * σ_q(v)`. -/
theorem gstd_smul [Fintype S] [Nonempty S] (q : ℝ≥0∞) [Fact (1 ≤ q)] (c : ℝ) (v : S → ℝ) :
    gstd q (c • v) = |c| * gstd q v := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, abs_zero, zero_mul]
    apply le_antisymm
    · have h0 : (fun _ : S ↦ (0 : ℝ) - 0) = (0 : S → ℝ) := by ext; simp
      calc gstd q (0 : S → ℝ) ≤ lpNorm q (fun _ : S ↦ (0 : ℝ) - 0) := gstd_le q 0 0
        _ = 0 := by rw [h0, lpNorm_zero]
    · exact gstd_nonneg q 0
  · apply le_antisymm
    · calc gstd q (c • v)
          ≤ lpNorm q (fun s ↦ c * v s - c * gstdMean q v) := gstd_le q (c • v) (c * gstdMean q v)
        _ = lpNorm q (c • fun s ↦ v s - gstdMean q v) := by
            congr 1; ext s; simp only [Pi.smul_apply, smul_eq_mul]; ring
        _ = |c| * gstd q v := by rw [lpNorm_smul, lpNorm_sub_gstdMean]
    · have h1 : gstd q v ≤ |c|⁻¹ * gstd q (c • v) := by
        calc gstd q v
            ≤ lpNorm q (fun s ↦ v s - c⁻¹ * gstdMean q (c • v)) :=
              gstd_le q v (c⁻¹ * gstdMean q (c • v))
          _ = lpNorm q (c⁻¹ • fun s ↦ (c • v) s - gstdMean q (c • v)) := by
              congr 1; ext s; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
          _ = |c|⁻¹ * gstd q (c • v) := by
              rw [lpNorm_smul, abs_inv, lpNorm_sub_gstdMean]
      have hpos : 0 < |c| := abs_pos.mpr hc
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul] at hmul

/-- Subadditivity of GSTD: `σ_q(u + v) ≤ σ_q(u) + σ_q(v)`. -/
theorem gstd_add_le [Fintype S] [Nonempty S] (q : ℝ≥0∞) [Fact (1 ≤ q)] (u v : S → ℝ) :
    gstd q (u + v) ≤ gstd q u + gstd q v := by
  calc gstd q (u + v)
      ≤ lpNorm q (fun s ↦ (u s + v s) - (gstdMean q u + gstdMean q v)) :=
        gstd_le q (u + v) (gstdMean q u + gstdMean q v)
    _ = lpNorm q ((fun s ↦ u s - gstdMean q u) + (fun s ↦ v s - gstdMean q v)) := by
        congr 1; ext s; simp only [Pi.add_apply]; ring
    _ ≤ lpNorm q (fun s ↦ u s - gstdMean q u) + lpNorm q (fun s ↦ v s - gstdMean q v) :=
        lpNorm_add_le _ _
    _ = gstd q u + gstd q v := by rw [lpNorm_sub_gstdMean, lpNorm_sub_gstdMean]

/-- GSTD is 1-Lipschitz with respect to `lpNorm q`: `|σ_q(u) - σ_q(v)| ≤ ‖u - v‖_q`. -/
theorem abs_gstd_sub_le [Fintype S] [Nonempty S] (q : ℝ≥0∞) [Fact (1 ≤ q)] (u v : S → ℝ) :
    |gstd q u - gstd q v| ≤ lpNorm q (u - v) := by
  have h1 : gstd q u - gstd q v ≤ lpNorm q (u - v) := by
    have h := gstd_add_le q (u - v) v
    rw [sub_add_cancel] at h
    have hle := gstd_le q (u - v) 0
    rw [show (fun s ↦ (u - v) s - 0) = u - v from by ext s; simp] at hle
    linarith
  have h2 : gstd q v - gstd q u ≤ lpNorm q (u - v) := by
    have h := gstd_add_le q (v - u) u
    rw [sub_add_cancel] at h
    have hle0 := gstd_le q (v - u) 0
    rw [show (fun s ↦ (v - u) s - 0) = v - u from by ext s; simp] at hle0
    have hle : gstd q (v - u) ≤ lpNorm q (u - v) := by
      calc gstd q (v - u) ≤ lpNorm q (v - u) := hle0
        _ = lpNorm q (-(u - v)) := by congr 1; ext s; simp
        _ = lpNorm q (u - v) := lpNorm_neg q _
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Continuity of `v ↦ σ_q(v)` on `S → ℝ`. -/
@[fun_prop]
theorem continuous_gstd [Fintype S] [Nonempty S] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Continuous (gstd (S := S) q) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont0 : ContinuousAt (fun u : S → ℝ ↦ lpNorm q (u - v)) v :=
    ((continuous_lpNorm q).comp (continuous_id.sub continuous_const)).continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ, hδ, hball⟩ := hcont0 ε hε
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have h0 := hball hu
  simp only [Real.dist_eq, sub_self, lpNorm_zero, sub_zero, abs_of_nonneg (lpNorm_nonneg q _)] at h0
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_gstd_sub_le q u v) h0

/-- `σ_q(v) = 0` if and only if `v` is constant. -/
theorem gstd_eq_zero_iff [Fintype S] [Nonempty S] (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : S → ℝ) :
    gstd q v = 0 ↔ ∃ c : ℝ, ∀ s, v s = c := by
  constructor
  · intro h
    refine ⟨gstdMean q v, fun s ↦ ?_⟩
    have hnorm : lpNorm q (fun t ↦ v t - gstdMean q v) = 0 := by
      rw [lpNorm_sub_gstdMean, h]
    have hfun : (fun t ↦ v t - gstdMean q v) = 0 := lpNorm_eq_zero_iff.mp hnorm
    exact sub_eq_zero.mp (congr_fun hfun s)
  · rintro ⟨c, hc⟩
    apply le_antisymm
    · calc gstd q v ≤ lpNorm q (fun s ↦ v s - c) := gstd_le q v c
        _ = lpNorm q (0 : S → ℝ) := by congr 1; ext s; simp [hc s]
        _ = 0 := lpNorm_zero q
    · exact gstd_nonneg q v

end HolderAndGstdBasic

section Table2ClosedForms

variable {S : Type*}

/-- **Table 2 (`tb:kappa`, $p = \infty$):**
`σ_∞(v) = (max_s v(s) - min_s v(s)) / 2`. -/
theorem gstd_top [Fintype S] [Nonempty S] (v : S → ℝ) :
    gstd ∞ v = (Finset.univ.sup' Finset.univ_nonempty v -
      Finset.univ.inf' Finset.univ_nonempty v) / 2 := by
  let M := Finset.univ.sup' Finset.univ_nonempty v
  let m := Finset.univ.inf' Finset.univ_nonempty v
  have hleM : ∀ s, v s ≤ M := fun s ↦ Finset.le_sup' v (Finset.mem_univ s)
  have hmle : ∀ s, m ≤ v s := fun s ↦ Finset.inf'_le v (Finset.mem_univ s)
  obtain ⟨sM, _, hsM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  obtain ⟨sm, _, hsm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  apply le_antisymm
  · calc gstd ∞ v
        ≤ lpNorm ∞ (fun s ↦ v s - (M + m) / 2) := gstd_le ∞ v ((M + m) / 2)
      _ = ⨆ s, |v s - (M + m) / 2| := lpNorm_top _
      _ ≤ (M - m) / 2 := by
          refine ciSup_le fun s ↦ abs_le.mpr ⟨?_, ?_⟩ <;> linarith [hleM s, hmle s]
  · rw [gstd_eq_sInf]
    refine le_csInf ⟨lpNorm ∞ (fun s ↦ v s - 0), 0, rfl⟩ ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    have h1 : M - w ≤ lpNorm ∞ (fun s ↦ v s - w) := by
      calc M - w = v sM - w := by dsimp only [M]; rw [hsM]
        _ ≤ |v sM - w| := le_abs_self _
        _ ≤ lpNorm ∞ (fun s ↦ v s - w) := abs_le_lpNorm (fun s ↦ v s - w) sM
    have h2 : w - m ≤ lpNorm ∞ (fun s ↦ v s - w) := by
      calc w - m = -(v sm - w) := by dsimp only [m]; rw [hsm]; ring
        _ ≤ |v sm - w| := neg_le_abs _
        _ ≤ lpNorm ∞ (fun s ↦ v s - w) := abs_le_lpNorm (fun s ↦ v s - w) sm
    linarith

/-- **Table 2 (`tb:kappa`, $p = 2$):**
`σ_2(v) = √(∑ s, (v(s) - mean(v))²)`. -/
theorem gstd_two [Fintype S] [Nonempty S] (v : S → ℝ) :
    gstd 2 v = √(∑ s : S, (v s - (∑ t : S, v t) / Fintype.card S) ^ 2) := by
  let S_card : ℝ := (Fintype.card S : ℝ)
  have hSpos : 0 < S_card := Nat.cast_pos.mpr Fintype.card_pos
  have hSne : S_card ≠ 0 := ne_of_gt hSpos
  let vbar : ℝ := (∑ t : S, v t) / S_card
  have hsum_center : ∑ s : S, (v s - vbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [vbar, S_card]
    field_simp
    ring
  have hdecomp : ∀ w : ℝ,
      ∑ s : S, (v s - w) ^ 2 = ∑ s : S, (v s - vbar) ^ 2 + S_card * (vbar - w) ^ 2 := by
    intro w
    have hpt : ∀ s : S, (v s - w) ^ 2 =
        (v s - vbar) ^ 2 + 2 * (vbar - w) * (v s - vbar) + (vbar - w) ^ 2 := fun s ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_center, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  apply le_antisymm
  · calc gstd 2 v ≤ lpNorm 2 (fun s ↦ v s - vbar) := gstd_le 2 v vbar
      _ = √(∑ s : S, |v s - vbar| ^ 2) := lpNorm_two _
      _ = √(∑ s : S, (v s - vbar) ^ 2) := by simp only [sq_abs]
  · rw [gstd_eq_sInf]
    refine le_csInf ⟨lpNorm 2 (fun s ↦ v s - 0), 0, rfl⟩ ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    rw [lpNorm_two]
    simp only [sq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [hdecomp w]
    nlinarith [sq_nonneg (vbar - w)]

/-- **Table 2 (`tb:kappa`, $p = 1$):** For sorted (antitone) `v : Fin n → ℝ`,
`σ_1(v) = ∑_{i < (n + 1) / 2} v(i) - ∑_{n / 2 ≤ i} v(i)`. -/
theorem gstd_one_antitone {n : ℕ} [NeZero n] {v : Fin n → ℝ} (hv : Antitone v) :
    gstd 1 v = (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2), v i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val), v i) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let mIdx : Fin n := ⟨n / 2, Nat.div_lt_self hn_pos (by omega)⟩
  let topSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2)
  let botSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (n + 1) / 2 ≤ i.val)
  let topSet' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2)
  let botSet' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val)
  have hdiff_eq : (∑ i ∈ topSet', v i) - (∑ i ∈ botSet', v i) =
      (∑ i ∈ topSet, v i) - (∑ i ∈ botSet, v i) := by
    by_cases heven : Even n
    · obtain ⟨k, rfl⟩ := heven
      have h1 : topSet' = topSet := by
        ext i; simp only [topSet', topSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have h2 : botSet' = botSet := by
        ext i; simp only [botSet', botSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [h1, h2]
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven
      have h1 : topSet' = insert mIdx topSet := by
        ext i
        simp only [topSet', topSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.ext_iff, mIdx]
        omega
      have h2 : botSet' = insert mIdx botSet := by
        ext i
        simp only [botSet', botSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.ext_iff, mIdx]
        omega
      have hm1 : mIdx ∉ topSet := by simp [topSet, mIdx]
      have hm2 : mIdx ∉ botSet := by
        simp only [botSet, Finset.mem_filter, Finset.mem_univ, true_and, mIdx]; omega
      rw [h1, h2, Finset.sum_insert hm1, Finset.sum_insert hm2]
      ring
  rw [hdiff_eq]
  have hbij : ∑ i ∈ botSet, v i = ∑ i ∈ topSet, v ⟨n - 1 - i.val, by omega⟩ := by
    refine Finset.sum_nbij (fun i : Fin n ↦ ⟨n - 1 - i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [botSet, topSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i _ j _ hij
      simp only [Fin.mk.injEq] at hij
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_coe, topSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨n - 1 - j.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, botSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega
    · intro i _
      congr 1; ext; dsimp; omega
  apply le_antisymm
  · calc gstd 1 v
        ≤ lpNorm 1 (fun i ↦ v i - v mIdx) := gstd_le 1 v (v mIdx)
      _ = ∑ i : Fin n, |v i - v mIdx| := lpNorm_one _
      _ = (∑ i ∈ topSet, v i) - (∑ i ∈ botSet, v i) := by
          have hcard : topSet.card = botSet.card := by
            refine Finset.card_bij (fun i _ ↦ (⟨n - 1 - i.val, by omega⟩ : Fin n)) ?_ ?_ ?_
            · intro i hi
              simp only [topSet, botSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              omega
            · intro i _ j _ hij
              simp only [Fin.mk.injEq] at hij
              exact Fin.ext (by omega)
            · intro j hj
              simp only [botSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨⟨n - 1 - j.val, by omega⟩, ?_, ?_⟩
              · simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
              · ext; dsimp; omega
          have hpart : ∀ i : Fin n,
              |v i - v mIdx| =
                (if i ∈ topSet then v i - v mIdx else 0) +
                (if i ∈ botSet then v mIdx - v i else 0) := by
            intro i
            by_cases h1 : i.val < n / 2
            · have hi1 : i ∈ topSet := by simp [topSet, h1]
              have hi2 : i ∉ botSet := by
                simp only [botSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
              have hge : v mIdx ≤ v i := hv (show i ≤ mIdx from le_of_lt h1)
              simp [hi1, hi2, abs_of_nonneg (sub_nonneg.mpr hge)]
            · by_cases h2 : (n + 1) / 2 ≤ i.val
              · have hi1 : i ∉ topSet := by simp [topSet, h1]
                have hi2 : i ∈ botSet := by simp [botSet, h2]
                have hle : v i ≤ v mIdx := hv (show mIdx ≤ i from by
                  change n / 2 ≤ i.val; omega)
                simp only [hi1, hi2, ↓reduceIte, zero_add]
                rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
              · have heq : i = mIdx := Fin.ext (by dsimp [mIdx]; omega)
                simp [heq]
          simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
          ring
  · rw [gstd_eq_sInf]
    refine le_csInf ⟨lpNorm 1 (fun i ↦ v i - 0), 0, rfl⟩ ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    rw [lpNorm_one]
    have hdisj : Disjoint topSet botSet := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [topSet, botSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hsub : topSet ∪ botSet ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le : ∑ i ∈ topSet, |v i - w| + ∑ i ∈ botSet, |v i - w| ≤ ∑ i : Fin n, |v i - w| := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    have hbot_abs : ∑ i ∈ botSet, |v i - w| =
        ∑ i ∈ topSet, |v ⟨n - 1 - i.val, by omega⟩ - w| := by
      refine Finset.sum_nbij (fun i : Fin n ↦ ⟨n - 1 - i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [botSet, topSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      · intro i _ j _ hij
        simp only [Fin.mk.injEq] at hij
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_coe, topSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨n - 1 - j.val, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, botSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
      · intro i _
        congr 3; ext; dsimp; omega
    calc (∑ i ∈ topSet, v i) - (∑ i ∈ botSet, v i)
        = ∑ i ∈ topSet, (v i - v ⟨n - 1 - i.val, by omega⟩) := by
            rw [hbij, Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ topSet, (|v i - w| + |v ⟨n - 1 - i.val, by omega⟩ - w|) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 : v i - w ≤ |v i - w| := le_abs_self _
            have h2 : w - v ⟨n - 1 - i.val, by omega⟩ ≤ |v ⟨n - 1 - i.val, by omega⟩ - w| := by
              simpa [neg_sub] using neg_le_abs (v ⟨n - 1 - i.val, by omega⟩ - w)
            linarith
      _ = ∑ i ∈ topSet, |v i - w| + ∑ i ∈ botSet, |v i - w| := by
            rw [Finset.sum_add_distrib, ← hbot_abs]
      _ ≤ ∑ i : Fin n, |v i - w| := hsum_le

end Table2ClosedForms

section GstdDualityAndGradient

variable {S : Type*}

/-- Sign function taking values in `{-1, 0, 1}`. -/
private noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private lemma abs_realSign_mul_rpow (x r : ℝ) (hr : 0 < r) :
    |realSign x * |x| ^ r| = |x| ^ r := by
  unfold realSign
  split_ifs with h1 h2
  · simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r)]
  · simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r)]
  · have hx : x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [hx, Real.zero_rpow (ne_of_gt hr)]

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ q) (q * realSign x * |x| ^ (q - 1)) x := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  by_cases hpos : 0 < x
  · have hev : (fun y : ℝ ↦ |y| ^ q) =ᶠ[nhds x] (fun y : ℝ ↦ y ^ q) := by
      filter_upwards [lt_mem_nhds hpos] with y hy
      rw [abs_of_pos hy]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ q) (q * x ^ (q - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))
    have hsign : realSign x = 1 := by simp [realSign, hpos]
    simpa [hsign, abs_of_pos hpos, mul_one] using hd.congr_of_eventuallyEq hev
  · by_cases hneg : x < 0
    · have hev : (fun y : ℝ ↦ |y| ^ q) =ᶠ[nhds x] (fun y : ℝ ↦ (-y) ^ q) := by
        filter_upwards [gt_mem_nhds hneg] with y hy
        rw [abs_of_neg hy]
      have hneg_pos : 0 < -x := neg_pos.mpr hneg
      have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ q) (q * (-x) ^ (q - 1)) (-x) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hneg_pos))
      have hd2 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := hasDerivAt_neg x
      have hd := hd1.comp x hd2
      have hsign : realSign x = -1 := by simp [realSign, hpos, hneg]
      have hval : q * (-x) ^ (q - 1) * (-1) = q * realSign x * |x| ^ (q - 1) := by
        rw [hsign, abs_of_neg hneg]; ring
      exact (hval ▸ hd).congr_of_eventuallyEq hev
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hx0
      have hderiv0 : q * realSign 0 * |(0 : ℝ)| ^ (q - 1) = 0 := by
        simp [realSign, Real.zero_rpow (ne_of_gt hq1)]
      rw [hderiv0, hasDerivAt_iff_tendsto_slope_zero]
      have hcont : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (q - 1))
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        have h := ((continuous_abs.rpow_const fun _ ↦ Or.inr (le_of_lt hq1)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
        simpa [Real.zero_rpow (ne_of_gt hq1)] using h
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t| ^ (q - 1)) ?_ hcont
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      have htabs : 0 < |t| := abs_pos.mpr ht0
      simp only [zero_add, abs_zero, Real.zero_rpow hq0, sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) q)]
      calc |t|⁻¹ * |t| ^ q
          = |t| ^ (-1 : ℝ) * |t| ^ q := by rw [Real.rpow_neg_one]
        _ = |t| ^ ((-1 : ℝ) + q) := (Real.rpow_add htabs (-1) q).symm
        _ = |t| ^ (q - 1) := by ring_nf
        _ ≤ |t| ^ (q - 1) := le_rfl

/-- Normalized balanced gradient vector `u_q(v)` from Property `rs:noisValCorr` (`main.tex:836`):
`u_q(v)(s) = sign(v(s) - ω_q(v)) |v(s) - ω_q(v)|^{q-1} / σ_q(v)^{q-1}`. -/
noncomputable def balancedGrad [Fintype S] [Nonempty S] (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : S → ℝ) :
    S → ℝ :=
  fun s ↦ realSign (v s - gstdMean q v) *
    |v s - gstdMean q v| ^ (q.toReal - 1) / gstd q v ^ (q.toReal - 1)

private lemma sum_sign_abs_rpow_sub_gstdMean_eq_zero [Fintype S] [Nonempty S]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ∞) (v : S → ℝ) :
    ∑ s : S, realSign (v s - gstdMean q v) * |v s - gstdMean q v| ^ (q.toReal - 1) = 0 := by
  have hqr_gt1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1
  have hqr_pos : 0 < q.toReal := lt_trans zero_lt_one hqr_gt1
  let f : ℝ → ℝ := fun w ↦ ∑ s : S, |v s - w| ^ q.toReal
  have hmin : IsLocalMin f (gstdMean q v) := by
    refine Filter.Eventually.of_forall fun w ↦ ?_
    change f (gstdMean q v) ≤ f w
    have hle : lpNorm q (fun s ↦ v s - gstdMean q v) ≤ lpNorm q (fun s ↦ v s - w) := by
      rw [lpNorm_sub_gstdMean]
      exact gstd_le q v w
    rw [lpNorm_eq_sum hqr_pos, lpNorm_eq_sum hqr_pos] at hle
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hle (le_of_lt hqr_pos)
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel (ne_of_gt hqr_pos), Real.rpow_one, Real.rpow_one] at hpow
    exact hpow
  have hderiv : HasDerivAt f
      (∑ s : S, -(q.toReal * realSign (v s - gstdMean q v) *
        |v s - gstdMean q v| ^ (q.toReal - 1))) (gstdMean q v) := by
    have hterm : ∀ s : S, HasDerivAt (fun w : ℝ ↦ |v s - w| ^ q.toReal)
        (-(q.toReal * realSign (v s - gstdMean q v) *
          |v s - gstdMean q v| ^ (q.toReal - 1))) (gstdMean q v) := by
      intro s
      have hsub : HasDerivAt (fun w : ℝ ↦ v s - w) (-1) (gstdMean q v) := by
        simpa using (hasDerivAt_const (gstdMean q v) (v s)).fun_sub (hasDerivAt_id (gstdMean q v))
      have hc := (hasDerivAt_abs_rpow hqr_gt1 (v s - gstdMean q v)).comp (gstdMean q v) hsub
      have hfun : ((fun y : ℝ ↦ |y| ^ q.toReal) ∘ fun w : ℝ ↦ v s - w) =
          fun w : ℝ ↦ |v s - w| ^ q.toReal := rfl
      rw [hfun, mul_neg_one] at hc
      exact hc
    simpa [f] using HasDerivAt.fun_sum (u := Finset.univ) fun s _ ↦ hterm s
  have hzero := hmin.hasDerivAt_eq_zero hderiv
  have hfactor : ∑ s : S, -(q.toReal * realSign (v s - gstdMean q v) *
      |v s - gstdMean q v| ^ (q.toReal - 1)) =
      -q.toReal * ∑ s : S, realSign (v s - gstdMean q v) *
        |v s - gstdMean q v| ^ (q.toReal - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hfactor] at hzero
  have hqne : -q.toReal ≠ 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left hqne

/-- For `1 < q < ∞`, the balanced gradient `u_q(v)` has zero sum (`⟨u, 1⟩ = 0`). -/
theorem balancedGrad_sum_zero [Fintype S] [Nonempty S] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq_top : q ≠ ∞) (v : S → ℝ) :
    ∑ s : S, balancedGrad q v s = 0 := by
  unfold balancedGrad
  rw [← Finset.sum_div, sum_sign_abs_rpow_sub_gstdMean_eq_zero hq1 hq_top v, zero_div]

/-- For Hölder conjugates `1 < p, q < ∞` and `σ_q(v) > 0`, `‖u_q(v)‖_p = 1`. -/
theorem balancedGrad_lpNorm_eq_one [Fintype S] [Nonempty S] {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (hq1 : 1 < q) (hq_top : q ≠ ∞) {v : S → ℝ}
    (hv : 0 < gstd q v) :
    lpNorm p (balancedGrad q v) = 1 := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hqr_gt1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1
  have hqr_pos : 0 < q.toReal := lt_trans zero_lt_one hqr_gt1
  have hp_top : p ≠ ∞ := by
    intro hpt
    subst hpt
    have h := hpq.inv_add_inv_eq_one
    simp only [ENNReal.inv_top, zero_add] at h
    exact ne_of_gt hq1 (ENNReal.inv_eq_one.mp h)
  have hpr_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1.out)) hp_top
  have hconj : q.toReal.HolderConjugate p.toReal := by
    rw [Real.holderConjugate_iff]
    refine ⟨hqr_gt1, ?_⟩
    have h := congr_arg ENNReal.toReal hpq.inv_add_inv_eq_one
    have hp_inv_ne : p⁻¹ ≠ ∞ := by
      rw [ENNReal.inv_ne_top]; exact ne_of_gt (lt_of_lt_of_le zero_lt_one hp1.out)
    have hq_inv_ne : q⁻¹ ≠ ∞ := by
      rw [ENNReal.inv_ne_top]; exact ne_of_gt (lt_trans zero_lt_one hq1)
    rw [ENNReal.toReal_add hp_inv_ne hq_inv_ne, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_one] at h
    linarith
  have hexp : (q.toReal - 1) * p.toReal = q.toReal := hconj.sub_one_mul_conj
  have hsum_q : ∑ s : S, |v s - gstdMean q v| ^ q.toReal = gstd q v ^ q.toReal := by
    have h := lpNorm_sub_gstdMean q v
    rw [lpNorm_eq_sum hqr_pos] at h
    have hpow := congr_arg (fun x : ℝ ↦ x ^ q.toReal) h
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel (ne_of_gt hqr_pos), Real.rpow_one] at hpow
    exact hpow
  rw [lpNorm_eq_sum hpr_pos]
  have hsum_p : ∑ s : S, |balancedGrad q v s| ^ p.toReal = 1 := by
    have hden_pos : 0 < gstd q v ^ (q.toReal - 1) := Real.rpow_pos_of_pos hv _
    have hterm : ∀ s : S, |balancedGrad q v s| ^ p.toReal =
        |v s - gstdMean q v| ^ q.toReal / gstd q v ^ q.toReal := by
      intro s
      unfold balancedGrad
      rw [abs_div, abs_of_pos hden_pos, abs_realSign_mul_rpow _ _ (by linarith),
        Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (le_of_lt hden_pos),
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (le_of_lt hv), hexp]
    simp_rw [hterm]
    rw [← Finset.sum_div, hsum_q, div_self (ne_of_gt (Real.rpow_pos_of_pos hv _))]
  rw [hsum_p, Real.one_rpow]

/-- **Property `rs:noisValCorr` (correlation identity, `main.tex:842`):**
`⟨u_q(v), v⟩ = σ_q(v)` for `1 < q < ∞` and `σ_q(v) > 0`. -/
theorem balancedGrad_dot_eq_gstd [Fintype S] [Nonempty S] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq_top : q ≠ ∞) {v : S → ℝ} (hv : 0 < gstd q v) :
    balancedGrad q v ⬝ᵥ v = gstd q v := by
  have hqr_gt1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1
  have hqr_pos : 0 < q.toReal := lt_trans zero_lt_one hqr_gt1
  have hsum_q : ∑ s : S, |v s - gstdMean q v| ^ q.toReal = gstd q v ^ q.toReal := by
    have h := lpNorm_sub_gstdMean q v
    rw [lpNorm_eq_sum hqr_pos] at h
    have hpow := congr_arg (fun x : ℝ ↦ x ^ q.toReal) h
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel (ne_of_gt hqr_pos), Real.rpow_one] at hpow
    exact hpow
  have hzero := balancedGrad_sum_zero hq1 hq_top v
  have hshift : balancedGrad q v ⬝ᵥ v =
      ∑ s : S, balancedGrad q v s * (v s - gstdMean q v) := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul,
      sub_zero]
  rw [hshift]
  have hterm : ∀ s : S, balancedGrad q v s * (v s - gstdMean q v) =
      |v s - gstdMean q v| ^ q.toReal / gstd q v ^ (q.toReal - 1) := by
    intro s
    unfold balancedGrad
    by_cases h0 : v s - gstdMean q v = 0
    · simp [h0, Real.zero_rpow (ne_of_gt hqr_pos)]
    · have habs_pos : 0 < |v s - gstdMean q v| := abs_pos.mpr h0
      have hrw : realSign (v s - gstdMean q v) * |v s - gstdMean q v| ^ (q.toReal - 1) *
          (v s - gstdMean q v) = |v s - gstdMean q v| ^ q.toReal := by
        calc realSign (v s - gstdMean q v) * |v s - gstdMean q v| ^ (q.toReal - 1) *
              (v s - gstdMean q v)
            = (realSign (v s - gstdMean q v) * (v s - gstdMean q v)) *
                |v s - gstdMean q v| ^ (q.toReal - 1) := by ring
          _ = |v s - gstdMean q v| * |v s - gstdMean q v| ^ (q.toReal - 1) := by
              congr 1
              unfold realSign
              split_ifs with h1 h2
              · rw [one_mul, abs_of_pos h1]
              · rw [abs_of_neg h2]; ring
              · exfalso; exact h0 (le_antisymm (not_lt.mp h1) (not_lt.mp h2))
          _ = |v s - gstdMean q v| ^ (1 : ℝ) * |v s - gstdMean q v| ^ (q.toReal - 1) := by
              rw [Real.rpow_one]
          _ = |v s - gstdMean q v| ^ q.toReal := by
              rw [← Real.rpow_add habs_pos]; ring_nf
      rw [div_mul_eq_mul_div, hrw]
  simp_rw [hterm]
  rw [← Finset.sum_div, hsum_q, ← Real.rpow_sub hv]
  have : q.toReal - (q.toReal - 1) = 1 := by ring
  rw [this, Real.rpow_one]

/-- Attainment of the dual maximizer in Proposition `rs:kappa` (`main.tex:923–928`) for all Hölder
conjugates `p, q ∈ [1, ∞]`: there exists `k ∈ K_p` with `⟨k, v⟩ = σ_q(v)`. -/
theorem gstd_exists_dual_maximizer [Fintype S] [Nonempty S] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (v : S → ℝ) :
    ∃ k ∈ pertDirSet p, k ⬝ᵥ v = gstd q v := by
  classical
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hq1 : Fact (1 ≤ q) := ⟨one_le_right_of_holderConjugate hpq⟩
  by_cases hp_one : p = 1
  · subst hp_one
    have hq_top : q = ∞ := by
      have h := hpq.inv_add_inv_eq_one
      simp only [inv_one] at h
      by_contra hne
      have hpos : 0 < q⁻¹ := pos_iff_ne_zero.mpr (by rw [ne_eq, ENNReal.inv_eq_zero]; exact hne)
      have hgt : (1 : ℝ≥0∞) < 1 + q⁻¹ := by
        simpa using ENNReal.add_lt_add_left (a := (1 : ℝ≥0∞)) ENNReal.one_ne_top hpos
      exact ne_of_gt hgt h
    subst hq_top
    obtain ⟨sM, _, hsM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    obtain ⟨sm, _, hsm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
    by_cases heq : sM = sm
    · refine ⟨0, mem_pertDirSet.mpr ⟨by simp, by simp⟩, ?_⟩
      rw [gstd_top, hsM, hsm, heq]
      simp
    · let k : S → ℝ := fun s ↦ (if s = sM then (1 / 2 : ℝ) else 0) -
        (if s = sm then (1 / 2 : ℝ) else 0)
      refine ⟨k, mem_pertDirSet.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [lpNorm_one]
        have hpt : ∀ s : S, |k s| = (if s = sM then (1 / 2 : ℝ) else 0) +
            (if s = sm then (1 / 2 : ℝ) else 0) := by
          intro s
          by_cases h1 : s = sM
          · subst h1; simp [k, heq]
          · by_cases h2 : s = sm
            · subst h2; simp [k, h1]
            · simp [k, h1, h2]
        simp_rw [hpt]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        norm_num
      · simp only [k, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          sub_self]
      · rw [gstd_top, hsM, hsm]
        simp only [dotProduct, k, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
  · by_cases hp_top : p = ∞
    · subst hp_top
      have hq_one : q = 1 := by
        have h := hpq.inv_add_inv_eq_one
        simp only [ENNReal.inv_top, zero_add] at h
        exact ENNReal.inv_eq_one.mp h
      subst hq_one
      let n := Fintype.card S
      have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
      let e0 : Fin n ≃ S := (Fintype.equivFin S).symm
      let σ := Tuple.sort (fun i : Fin n ↦ -(v (e0 i)))
      let e : Fin n ≃ S := σ.trans e0
      have hv_anti : Antitone (v ∘ e) := by
        intro i j hij
        have h := Tuple.monotone_sort (fun t : Fin n ↦ -(v (e0 t))) hij
        simp only [Function.comp_apply, e, Equiv.trans_apply] at h ⊢
        linarith
      let kFin : Fin n → ℝ := fun i ↦
        if i.val < n / 2 then 1 else if (n + 1) / 2 ≤ i.val then -1 else 0
      let k : S → ℝ := kFin ∘ e.symm
      have hk_norm : lpNorm ∞ k ≤ 1 := by
        rw [lpNorm_top]
        refine ciSup_le fun s ↦ ?_
        simp only [k, Function.comp_apply, kFin]
        split_ifs <;> norm_num
      have hk_sum : ∑ s : S, k s = 0 := by
        have hsum : ∑ s : S, k s = ∑ i : Fin n, kFin i :=
          Fintype.sum_equiv e.symm k kFin fun _ ↦ rfl
        rw [hsum]
        let topSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2)
        let botSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (n + 1) / 2 ≤ i.val)
        have hcard : topSet.card = botSet.card := by
          refine Finset.card_bij (fun i _ ↦ (⟨n - 1 - i.val, by omega⟩ : Fin n)) ?_ ?_ ?_
          · intro i hi
            simp only [topSet, botSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            omega
          · intro i _ j _ hij
            simp only [Fin.mk.injEq] at hij
            exact Fin.ext (by omega)
          · intro j hj
            simp only [botSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨n - 1 - j.val, by omega⟩, ?_, ?_⟩
            · simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · ext; dsimp; omega
        have hpt : ∀ i : Fin n, kFin i =
            (if i ∈ topSet then (1 : ℝ) else 0) - (if i ∈ botSet then (1 : ℝ) else 0) := by
          intro i
          by_cases h1 : i.val < n / 2
          · have hi1 : i ∈ topSet := by simp [topSet, h1]
            have hi2 : i ∉ botSet := by
              simp only [botSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            simp [kFin, h1, hi1, hi2]
          · by_cases h2 : (n + 1) / 2 ≤ i.val
            · have hi1 : i ∉ topSet := by simp [topSet, h1]
              have hi2 : i ∈ botSet := by simp [botSet, h2]
              simp [kFin, h1, h2, hi1, hi2]
            · have hi1 : i ∉ topSet := by simp [topSet, h1]
              have hi2 : i ∉ botSet := by simp [botSet, h2]
              simp [kFin, h1, h2, hi1, hi2]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one, hcard, sub_self]
      have hgstd_eq : gstd 1 v = gstd 1 (v ∘ e) := by
        rw [gstd_eq_sInf, gstd_eq_sInf]
        congr 1
        ext r
        simp only [Set.mem_range]
        constructor
        · rintro ⟨w, rfl⟩
          refine ⟨w, ?_⟩
          rw [lpNorm_one, lpNorm_one]
          exact Fintype.sum_equiv e (fun i ↦ |(v ∘ e) i - w|) (fun s ↦ |v s - w|) fun _ ↦ rfl
        · rintro ⟨w, rfl⟩
          refine ⟨w, ?_⟩
          rw [lpNorm_one, lpNorm_one]
          exact (Fintype.sum_equiv e (fun i ↦ |(v ∘ e) i - w|) (fun s ↦ |v s - w|)
            fun _ ↦ rfl).symm
      refine ⟨k, mem_pertDirSet.mpr ⟨hk_norm, hk_sum⟩, ?_⟩
      rw [hgstd_eq, gstd_one_antitone hv_anti]
      have hdot : k ⬝ᵥ v = ∑ i : Fin n, kFin i * (v ∘ e) i := by
        simp only [dotProduct, k, Function.comp_apply]
        exact Fintype.sum_equiv e.symm (fun s ↦ kFin (e.symm s) * v s)
          (fun i ↦ kFin i * v (e i)) fun s ↦ by simp
      rw [hdot]
      let topSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2)
      let botSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (n + 1) / 2 ≤ i.val)
      let topSet' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2)
      let botSet' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val)
      have hpt : ∀ i : Fin n, kFin i * (v ∘ e) i =
          (if i ∈ topSet then (v ∘ e) i else 0) - (if i ∈ botSet then (v ∘ e) i else 0) := by
        intro i
        by_cases h1 : i.val < n / 2
        · have hi1 : i ∈ topSet := by simp [topSet, h1]
          have hi2 : i ∉ botSet := by
            simp only [botSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          simp [kFin, h1, hi1, hi2]
        · by_cases h2 : (n + 1) / 2 ≤ i.val
          · have hi1 : i ∉ topSet := by simp [topSet, h1]
            have hi2 : i ∈ botSet := by simp [botSet, h2]
            simp [kFin, h1, h2, hi1, hi2]
          · have hi1 : i ∉ topSet := by simp [topSet, h1]
            have hi2 : i ∉ botSet := by simp [botSet, h2]
            simp [kFin, h1, h2, hi1, hi2]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      change (∑ x ∈ topSet, (v ∘ e) x) - (∑ x ∈ botSet, (v ∘ e) x) =
        (∑ x ∈ topSet', (v ∘ e) x) - (∑ x ∈ botSet', (v ∘ e) x)
      by_cases heven : Even n
      · obtain ⟨m, hm⟩ := heven
        have h1 : topSet' = topSet := by
          ext i; simp only [topSet', topSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have h2 : botSet' = botSet := by
          ext i; simp only [botSet', botSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [h1, h2]
      · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
        let mIdx : Fin n := ⟨n / 2, Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne n)) (by omega)⟩
        have h1 : topSet' = insert mIdx topSet := by
          ext i
          simp only [topSet', topSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.ext_iff, mIdx]
          omega
        have h2 : botSet' = insert mIdx botSet := by
          ext i
          simp only [botSet', botSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.ext_iff, mIdx]
          omega
        have hm1 : mIdx ∉ topSet := by simp [topSet, mIdx]
        have hm2 : mIdx ∉ botSet := by
          simp only [botSet, Finset.mem_filter, Finset.mem_univ, true_and, mIdx]; omega
        rw [h1, h2, Finset.sum_insert hm1, Finset.sum_insert hm2]
        ring
    · have hq_top : q ≠ ∞ := by
        intro hq
        subst hq
        have h := hpq.inv_add_inv_eq_one
        simp only [ENNReal.inv_top, add_zero] at h
        exact hp_one (ENNReal.inv_eq_one.mp h)
      have hq_gt1 : 1 < q := by
        refine lt_of_le_of_ne hq1.out ?_
        intro hq
        have h := hpq.inv_add_inv_eq_one
        rw [← hq, inv_one] at h
        have : p⁻¹ = 0 := by
          by_contra hne
          have hpos : 0 < p⁻¹ := pos_iff_ne_zero.mpr hne
          have hgt : (1 : ℝ≥0∞) < p⁻¹ + 1 := by
            simpa [add_comm] using ENNReal.add_lt_add_left (a := (1 : ℝ≥0∞)) ENNReal.one_ne_top hpos
          exact ne_of_gt hgt h
        exact hp_top (ENNReal.inv_eq_zero.mp this)
      by_cases hv0 : gstd q v = 0
      · refine ⟨0, mem_pertDirSet.mpr ⟨by simp, by simp⟩, ?_⟩
        simp [hv0]
      · have hv_pos : 0 < gstd q v := lt_of_le_of_ne (gstd_nonneg q v) (Ne.symm hv0)
        refine ⟨balancedGrad q v, mem_pertDirSet.mpr
          ⟨le_of_eq (balancedGrad_lpNorm_eq_one hpq hq_gt1 hq_top hv_pos),
            balancedGrad_sum_zero hq_gt1 hq_top v⟩,
          balancedGrad_dot_eq_gstd hq_gt1 hq_top hv_pos⟩

/-- Upper bound `k ⬝ᵥ v ≤ σ_q(v)` for every `k ∈ K_p`. -/
theorem dotProduct_le_gstd_of_mem_pertDirSet [Fintype S] [Nonempty S] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {k : S → ℝ} (hk : k ∈ pertDirSet p) (v : S → ℝ) :
    k ⬝ᵥ v ≤ gstd q v := by
  have hq1 : Fact (1 ≤ q) := ⟨one_le_right_of_holderConjugate hpq⟩
  obtain ⟨hkn, hks⟩ := mem_pertDirSet.mp hk
  have hshift : k ⬝ᵥ v = k ⬝ᵥ (fun s ↦ v s - gstdMean q v) := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hks, zero_mul,
      sub_zero]
  rw [hshift]
  calc k ⬝ᵥ (fun s ↦ v s - gstdMean q v)
      ≤ lpNorm p k * lpNorm q (fun s ↦ v s - gstdMean q v) :=
        dotProduct_le_lpNorm_mul hpq _ _
    _ ≤ 1 * gstd q v := by
        rw [lpNorm_sub_gstdMean]
        exact mul_le_mul_of_nonneg_right hkn (gstd_nonneg q v)
    _ = gstd q v := one_mul _

/-- **Proposition `rs:kappa` (repaired, `main.tex:923–928`):**
For any Hölder conjugates `p, q ∈ [1, ∞]` and nonempty finite state space `S`,
`σ_q(v) = max_{‖k‖_p ≤ 1, 1ᵀ k = 0} kᵀ v`. -/
theorem gstd_eq_sSup_pertDirSet [Fintype S] [Nonempty S] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (v : S → ℝ) :
    gstd q v = sSup ((fun k ↦ k ⬝ᵥ v) '' pertDirSet p) := by
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := gstd_exists_dual_maximizer hpq v
  have hbdd : BddAbove ((fun k ↦ k ⬝ᵥ v) '' pertDirSet p) := by
    refine ⟨gstd q v, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact dotProduct_le_gstd_of_mem_pertDirSet hpq hk v
  apply le_antisymm
  · rw [← hk₀_eq]
    exact le_csSup hbdd ⟨k₀, hk₀_mem, rfl⟩
  · refine csSup_le ⟨k₀ ⬝ᵥ v, k₀, hk₀_mem, rfl⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    exact dotProduct_le_gstd_of_mem_pertDirSet hpq hk v

/-- **Counterexample to the literal `min` in Proposition `rs:kappa` (`main.tex:925`):**
On `S = Fin 2`, `p = q = 2`, and `v = ![1, 0]`, `σ_2(v) = √2 / 2 > 0`, whereas
`inf_{k ∈ K_2} kᵀ v ≤ -1/2 < 0`, so `σ_2(v) ≠ inf_{k ∈ K_2} kᵀ v`. -/
theorem gstd_literal_min_counterexample :
    ∃ (v : Fin 2 → ℝ),
      0 < gstd 2 v ∧
      sInf ((fun k ↦ k ⬝ᵥ v) '' pertDirSet 2) < 0 ∧
      gstd 2 v ≠ sInf ((fun k ↦ k ⬝ᵥ v) '' pertDirSet 2) := by
  let v : Fin 2 → ℝ := ![1, 0]
  have hv_pos : 0 < gstd 2 v := by
    rw [gstd_two]
    have hsum : ∑ s : Fin 2, (v s - (∑ t : Fin 2, v t) / Fintype.card (Fin 2)) ^ 2 = 1 / 2 := by
      simp [v, Fin.sum_univ_two]
      norm_num
    rw [hsum]
    positivity
  let k : Fin 2 → ℝ := ![-(1 / 2 : ℝ), (1 / 2 : ℝ)]
  have hk_mem : k ∈ pertDirSet 2 := mem_pertDirSet.mpr ⟨by
    rw [lpNorm_two]
    have hsq : ∑ i : Fin 2, |k i| ^ 2 = 1 / 2 := by
      simp [k, Fin.sum_univ_two]
      norm_num
    rw [hsq]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩, by
    simp [k, Fin.sum_univ_two]⟩
  have hkv : k ⬝ᵥ v = -(1 / 2 : ℝ) := by
    simp [dotProduct, k, v, Fin.sum_univ_two]
  have h2 : (2 : ℝ≥0∞).HolderConjugate 2 := by
    rw [ENNReal.holderConjugate_iff, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hbdd : BddBelow ((fun u ↦ u ⬝ᵥ v) '' pertDirSet 2) := by
    refine ⟨-(lpNorm 2 v), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hun, _⟩ := mem_pertDirSet.mp hu
    have h := abs_dotProduct_le_lpNorm_mul h2 u v
    have hle : |u ⬝ᵥ v| ≤ lpNorm 2 v := le_trans h (by
      simpa using mul_le_mul_of_nonneg_right hun (lpNorm_nonneg 2 v))
    linarith [(abs_le.mp hle).1]
  have hinf_neg : sInf ((fun u ↦ u ⬝ᵥ v) '' pertDirSet 2) < 0 := by
    have hle : sInf ((fun u ↦ u ⬝ᵥ v) '' pertDirSet 2) ≤ k ⬝ᵥ v :=
      csInf_le hbdd ⟨k, hk_mem, rfl⟩
    linarith
  exact ⟨v, hv_pos, hinf_neg, ne_of_gt (lt_trans hinf_neg hv_pos)⟩

/-- Continuous linear functional `h ↦ u ⬝ᵥ h` on `S → ℝ`. -/
noncomputable def dotLinearMap [Fintype S] (u : S → ℝ) : (S → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun h : S → ℝ ↦ u ⬝ᵥ h
       map_add' := fun h₁ h₂ ↦ by simp [dotProduct_add]
       map_smul' := fun c h ↦ by simp [dotProduct_smul] } : (S → ℝ) →ₗ[ℝ] ℝ)

/-- Evaluation of `dotLinearMap`. -/
@[simp]
theorem dotLinearMap_apply [Fintype S] (u h : S → ℝ) : dotLinearMap u h = u ⬝ᵥ h := by
  rfl

/-- **Property `rs:noisValCorr` (Fréchet gradient, `main.tex:842`):**
For `1 < q < ∞` and `σ_q(v) > 0`, `v ↦ σ_q(v)` is Fréchet differentiable at `v` with gradient
`u_q(v) = balancedGrad q v`. -/
theorem hasFDerivAt_gstd [Fintype S] [Nonempty S] {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (hq1 : 1 < q) (hq_top : q ≠ ∞) {v : S → ℝ}
    (hv : 0 < gstd q v) :
    HasFDerivAt (gstd q) (dotLinearMap (balancedGrad q v)) v := by
  have hqr_gt1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1
  have hqr_pos : 0 < q.toReal := lt_trans zero_lt_one hqr_gt1
  let w : ℝ := gstdMean q v
  let u : S → ℝ := balancedGrad q v
  let L : (S → ℝ) →L[ℝ] ℝ := dotLinearMap u
  let g : (S → ℝ) → ℝ := fun x ↦ lpNorm q (fun s ↦ x s - w)
  have hu_mem : u ∈ pertDirSet p := mem_pertDirSet.mpr
    ⟨le_of_eq (balancedGrad_lpNorm_eq_one hpq hq1 hq_top hv), balancedGrad_sum_zero hq1 hq_top v⟩
  have hgv : g v = gstd q v := lpNorm_sub_gstdMean q v
  have hg_fderiv : HasFDerivAt g L v := by
    let F : (S → ℝ) → ℝ := fun x ↦ ∑ s : S, |x s - w| ^ q.toReal
    have hFv_eq : F v = gstd q v ^ q.toReal := by
      have h := hgv
      simp only [g, lpNorm_eq_sum hqr_pos] at h
      have hpow := congr_arg (fun z : ℝ ↦ z ^ q.toReal) h
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel (ne_of_gt hqr_pos), Real.rpow_one] at hpow
      exact hpow
    have hFv_pos : 0 < F v := by rw [hFv_eq]; exact Real.rpow_pos_of_pos hv _
    have hF_fderiv : HasFDerivAt F
        (∑ s : S, (q.toReal * realSign (v s - w) * |v s - w| ^ (q.toReal - 1)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s)) v := by
      have hterm : ∀ s : S, HasFDerivAt (fun x : S → ℝ ↦ |x s - w| ^ q.toReal)
          ((q.toReal * realSign (v s - w) * |v s - w| ^ (q.toReal - 1)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s)) v := by
        intro s
        have hproj : HasFDerivAt (fun x : S → ℝ ↦ x s - w)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s) v := by
          simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s).hasFDerivAt.fun_sub
            (hasFDerivAt_const w v)
        exact (hasDerivAt_abs_rpow hqr_gt1 (v s - w)).comp_hasFDerivAt v hproj
      simpa [F] using HasFDerivAt.fun_sum (u := Finset.univ) fun s _ ↦ hterm s
    have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (1 / q.toReal))
        ((1 / q.toReal) * F v ^ (1 / q.toReal - 1)) (F v) :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hFv_pos))
    have hcomp : HasFDerivAt (fun x : S → ℝ ↦ (F x) ^ (1 / q.toReal))
        (((1 / q.toReal) * F v ^ (1 / q.toReal - 1)) •
          (∑ s : S, (q.toReal * realSign (v s - w) * |v s - w| ^ (q.toReal - 1)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s))) v :=
      hrpow_deriv.comp_hasFDerivAt v hF_fderiv
    have hg_eq : g = fun x : S → ℝ ↦ (F x) ^ (1 / q.toReal) := by
      ext x; simp [g, F, lpNorm_eq_sum hqr_pos]
    have hL_eq : ((1 / q.toReal) * F v ^ (1 / q.toReal - 1)) •
        (∑ s : S, (q.toReal * realSign (v s - w) * |v s - w| ^ (q.toReal - 1)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s)) = L := by
      ext h
      simp only [smul_apply, sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, L, dotLinearMap_apply, dotProduct, u,
        balancedGrad, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hFv_eq, ← Real.rpow_mul (le_of_lt hv)]
      have hexp : q.toReal * (1 / q.toReal - 1) = -(q.toReal - 1) := by
        have hqne : q.toReal ≠ 0 := ne_of_gt hqr_pos
        field_simp
        ring
      rw [hexp, Real.rpow_neg (le_of_lt hv)]
      have hqne : q.toReal ≠ 0 := ne_of_gt hqr_pos
      field_simp
    rw [hg_eq, ← hL_eq]
    exact hcomp
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hg_fderiv ⊢
  rw [Asymptotics.isLittleO_iff] at hg_fderiv ⊢
  intro c hc
  filter_upwards [hg_fderiv hc] with h hh
  have hlow : 0 ≤ gstd q (v + h) - gstd q v - L h := by
    have hge : u ⬝ᵥ (v + h) ≤ gstd q (v + h) :=
      dotProduct_le_gstd_of_mem_pertDirSet hpq hu_mem (v + h)
    have hdot_add : u ⬝ᵥ (v + h) = gstd q v + L h := by
      rw [dotProduct_add, balancedGrad_dot_eq_gstd hq1 hq_top hv]
      rfl
    linarith
  have hup : gstd q (v + h) - gstd q v - L h ≤ g (v + h) - g v - L h := by
    have hle : gstd q (v + h) ≤ g (v + h) := gstd_le q (v + h) w
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hlow]
  exact le_trans hup (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hh))

end GstdDualityAndGradient

end Papers.arxiv_2502_09432
