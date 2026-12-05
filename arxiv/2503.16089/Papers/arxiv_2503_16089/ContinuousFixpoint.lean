module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Haslebacher, Jonas Lill, Patrick
   Schnider, Simon Weber, "Query-Efficient Fixpoints of $\ell_p$-Contractions",
   arXiv:2503.16089, https://arxiv.org/abs/2503.16089, DOI:
   https://doi.org/10.46298/theoretics.26.17. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.DeterministicOracle
public import Papers.arxiv_2503_16089.Centerpoint
public import Papers.arxiv_2503_16089.ContractionStep
public import Papers.arxiv_2503_16089.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2503_16089.CenterpointTightness

/-!
# Query-Efficient Continuous $\ell_p$-Contraction Algorithm

Formalization of Theorem 4.2 of *Query-Efficient Fixpoints of
$\ell_p$-Contractions* (Haslebacher, Lill, Schnider, Weber, TheoretiCS 2026): a black-box
oracle algorithm `continuousFixpointAlg d p eps lam` depending solely on `(d, p, eps, lam)` that
finds an $\epsilon$-approximate fixpoint of any $\ell_p$-contraction $f : [0, 1]^d \to [0, 1]^d$
($1 \le p \le \infty$) in at most $O(d^2 \max(1, \log(1/\epsilon) + \log(1/(1 - \lambda))))$
queries to $f$.

## Main declarations

* `Papers.arxiv_2503_16089.topRedExp`,
  `Papers.arxiv_2503_16089.isCubeLpContraction_topRedExp_of_top`: black-box finite-exponent
  reduction from $p = \infty$ depending only on `(d, lam)`.
* `Papers.arxiv_2503_16089.continuousCenterpointSteps`,
  `Papers.arxiv_2503_16089.pow_continuousCenterpointSteps_lt_cube_ball_bound`,
  `Papers.arxiv_2503_16089.pow_continuousCenterpointSteps_lt_ball_volume`,
  `Papers.arxiv_2503_16089.volume_real_unitCube_inter_lpClosedBall_ge`: query budget and
  cube-ball lower bounds.
* `Papers.arxiv_2503_16089.continuousCenterpointStep`,
  `Papers.arxiv_2503_16089.continuousCenterpointAlg`,
  `Papers.arxiv_2503_16089.iterContractionAlg`,
  `Papers.arxiv_2503_16089.continuousFinitePAlg`,
  `Papers.arxiv_2503_16089.continuousFixpointAlg`: oracle algorithms via `Cslib.OracleComp` and
  `Cslib.OracleComp.iterate`.
* `Papers.arxiv_2503_16089.continuousCenterpointAlg_isCubeLpApproxFixpoint`,
  `Papers.arxiv_2503_16089.continuousCenterpointAlg_queries_le`,
  `Papers.arxiv_2503_16089.continuousFixpointAlg_isCubeLpApproxFixpoint`,
  `Papers.arxiv_2503_16089.continuousFixpointAlg_queries_le`,
  `Papers.arxiv_2503_16089.exists_continuousFixpointAlg_query_bound`,
  `Papers.arxiv_2503_16089.exists_continuousFixpointAlg_query_bound_of_small`,
  the `ε ≤ 1` counterexample
  `not_exists_continuousFixpointAlg_query_bound_of_small_without_eps_le_one`,
  `Papers.arxiv_2503_16089.coupledWitnessMap`,
  `Papers.arxiv_2503_16089.continuousFixpoint_intended_domain_witness`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2503.16089`), Section 4.1
(`\label{thm:mainContinuous}`, lines 519–554).
-/

public section

noncomputable section

open Filter MeasureTheory Set PaperLib.QueryComplexity
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2503_16089

/-! ### 1. Black-Box Exponent Reduction from $p = \infty$ -/

section TopReduction

/-- Black-box finite exponent $p' \in [1, \infty)$ depending only on `(d, lam)`, reducing
$\ell_\infty$-contraction with factor `lam` to $\ell_{p'}$-contraction with factor `(1 + lam)/2`. -/
def topRedExp (d : ℕ) (lam : ℝ) : ℝ≥0∞ :=
  if d ≤ 1 ∨ lam ≤ 0 then 1
  else ENNReal.ofReal (max 1 (Real.log d / Real.log ((1 + lam) / (2 * lam))))

lemma topRedExp_def (d : ℕ) (lam : ℝ) :
    topRedExp d lam =
      if d ≤ 1 ∨ lam ≤ 0 then 1
      else ENNReal.ofReal (max 1 (Real.log d / Real.log ((1 + lam) / (2 * lam)))) := by rfl

/-- `topRedExp d lam` satisfies `1 ≤ topRedExp d lam`. -/
lemma one_le_topRedExp (d : ℕ) (lam : ℝ) : 1 ≤ topRedExp d lam := by
  rw [topRedExp_def]; split_ifs
  · exact le_rfl
  · exact ENNReal.one_le_ofReal.mpr (le_max_left 1 _)

/-- `topRedExp d lam` is finite (`topRedExp d lam ≠ ⊤`). -/
lemma topRedExp_ne_top (d : ℕ) (lam : ℝ) : topRedExp d lam ≠ ⊤ := by
  rw [topRedExp_def]; split_ifs
  · exact ENNReal.one_ne_top
  · exact ENNReal.ofReal_ne_top

/-- Every $\ell_\infty$-contraction map `f` on `unitCube d` with factor `lam` is an
$\ell_{p'}$-contraction with factor `(1 + lam) / 2` for `p' = topRedExp d lam`. -/
theorem isCubeLpContraction_topRedExp_of_top {d : ℕ} {lam : ℝ} {f : unitCube d → unitCube d}
    (hf : IsCubeLpContraction ⊤ lam f) :
    IsCubeLpContraction (topRedExp d lam) ((1 + lam) / 2) f := by
  rw [isCubeLpContraction_iff] at hf ⊢
  have hhalf0 : 0 ≤ (1 + lam) / 2 := by linarith [hf.1]
  refine ⟨hhalf0, by linarith [hf.2.1], fun x y ↦ ?_⟩
  rw [topRedExp_def]
  by_cases hd1 : d ≤ 1
  · simp only [hd1, true_or, ↓reduceIte]
    have hnorm : ∀ z : EuclideanSpace ℝ (Fin d), lpNorm 1 z = lpNorm ⊤ z := fun z ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with rfl | rfl
      · have hz0 : z = 0 := Subsingleton.elim z 0; subst hz0; simp [lpNorm_zero]
      · rw [lpNorm_one_eq_sum_abs, lpNorm_top_eq_sup' Nat.one_pos]; simp
    rw [hnorm, hnorm]
    exact (hf.2.2 x y).trans (mul_le_mul_of_nonneg_right (by linarith [hf.2.1]) (lpNorm_nonneg ⊤ _))
  · by_cases hlam_le : lam ≤ 0
    · simp only [hlam_le, or_true, ↓reduceIte]
      have h0 : lpNorm ⊤ ((f x).1 - (f y).1) = 0 := le_antisymm
        (by have h := hf.2.2 x y; rwa [le_antisymm hlam_le hf.1, zero_mul] at h) (lpNorm_nonneg ⊤ _)
      rw [sub_eq_zero.mp ((lpNorm_eq_zero_iff le_top).mp h0), sub_self, lpNorm_zero]
      exact mul_nonneg hhalf0 (lpNorm_nonneg 1 _)
    · simp only [hd1, hlam_le, or_self, ↓reduceIte]
      have hd2 : 2 ≤ d := Nat.lt_of_not_ge hd1
      have hlam_pos : 0 < lam := lt_of_not_ge hlam_le
      let c : ℝ := (1 + lam) / (2 * lam)
      have hc_gt1 : 1 < c := (one_lt_div (by positivity)).mpr (by linarith [hf.2.1])
      have hlogd : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd2)
      have hlogc : 0 < Real.log c := Real.log_pos hc_gt1
      let pReal : ℝ := max 1 (Real.log d / Real.log c)
      let p : ℝ≥0∞ := ENNReal.ofReal pReal
      have hp : 1 ≤ p := ENNReal.one_le_ofReal.mpr (le_max_left _ _)
      have hp_toReal : p.toReal = pReal :=
        ENNReal.toReal_ofReal (zero_lt_one.trans_le (le_max_left _ _)).le
      have hrpow_le : (d : ℝ) ^ (1 / p.toReal) ≤ c := by
        rw [hp_toReal, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < d),
          ← Real.exp_log (zero_lt_one.trans hc_gt1)]
        apply Real.exp_le_exp.mpr
        calc Real.log d * (1 / pReal) = Real.log d / pReal := mul_one_div _ _
          _ ≤ Real.log d / (Real.log d / Real.log c) :=
              div_le_div_of_nonneg_left hlogd.le (div_pos hlogd hlogc) (le_max_right _ _)
          _ = Real.log c := by field_simp [hlogd.ne', hlogc.ne']
      have hfactor : (d : ℝ) ^ (1 / p.toReal) * lam ≤ (1 + lam) / 2 :=
        (mul_le_mul_of_nonneg_right hrpow_le hlam_pos.le).trans_eq
          (by dsimp only [c]; field_simp [hlam_pos.ne'])
      calc lpNorm p ((f x).1 - (f y).1)
          ≤ (d : ℝ) ^ (1 / p.toReal) * lpNorm ⊤ ((f x).1 - (f y).1) :=
            lpNorm_le_rpow_mul_lpNorm_top hp ENNReal.ofReal_ne_top _
        _ ≤ (d : ℝ) ^ (1 / p.toReal) * (lam * lpNorm ⊤ (x.1 - y.1)) := by
            gcongr; exact hf.2.2 x y
        _ = ((d : ℝ) ^ (1 / p.toReal) * lam) * lpNorm ⊤ (x.1 - y.1) := by ring
        _ ≤ ((1 + lam) / 2) * lpNorm ⊤ (x.1 - y.1) := by gcongr; exact lpNorm_nonneg ⊤ _
        _ ≤ ((1 + lam) / 2) * lpNorm p (x.1 - y.1) := by gcongr; exact lpNorm_top_le_lpNorm hp _

end TopReduction

/-! ### 2. Cube-Ball Volume Lower Bound and Query Budget -/

section VolumeAndBudget

/-- Query budget for the continuous cutting-plane algorithm:
$K = d \cdot (d \cdot (\lfloor \log_2 d \rfloor +
\lceil \max(0, \log_2(4 / (\epsilon (1 - \lambda)))) \rceil + 2) + 1)$. -/
def continuousCenterpointSteps (d : ℕ) (eps lam : ℝ) : ℕ :=
  let L : ℕ := Nat.log 2 d + Nat.ceil (max 0 (Real.logb 2 (4 / (eps * (1 - lam))))) + 2
  d * (d * L + 1)

lemma continuousCenterpointSteps_def (d : ℕ) (eps lam : ℝ) :
    continuousCenterpointSteps d eps lam =
      d * (d * (Nat.log 2 d +
        Nat.ceil (max 0 (Real.logb 2 (4 / (eps * (1 - lam))))) + 2) + 1) := by rfl

private lemma ratio_pow_le_half (d : ℕ) (hd : 0 < d) :
    ((d : ℝ) / ((d : ℝ) + 1)) ^ d ≤ 1 / 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbern : (2 : ℝ) ≤ (1 + 1 / (d : ℝ)) ^ d := by
    have h0 : (-2 : ℝ) ≤ 1 / (d : ℝ) := le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ 1 / d)
    have h := one_add_mul_le_pow h0 d
    have hid : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
    linarith
  rw [show (1 + 1 / (d : ℝ)) ^ d = ((d : ℝ) + 1) ^ d / (d : ℝ) ^ d by
    rw [← div_pow, add_div, div_self hd_pos.ne']] at hbern
  have hmul : 2 * (d : ℝ) ^ d ≤ ((d : ℝ) + 1) ^ d := (le_div_iff₀ (pow_pos hd_pos d)).mp hbern
  rw [div_pow, div_le_div_iff₀ (pow_pos (by positivity) d) two_pos]; linarith

private lemma nat_factorial_le_pow (d : ℕ) : d.factorial ≤ d ^ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.le_refl _) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

private lemma inv_two_pow_ceil_lt_fixpointBallRadius {eps lam : ℝ} (heps : 0 < eps)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    1 / (2 ^ Nat.ceil (max 0 (Real.logb 2 (4 / (eps * (1 - lam))))) : ℝ) <
      fixpointBallRadius eps lam := by
  have h1msub : 0 < 1 - lam := sub_pos.mpr hlam1
  let m : ℕ := Nat.ceil (max 0 (Real.logb 2 (4 / (eps * (1 - lam)))))
  have hpow_ge : 4 / (eps * (1 - lam)) ≤ (2 ^ m : ℝ) := by
    simpa [Real.rpow_natCast] using
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp
        ((le_max_right 0 _).trans (Nat.le_ceil _))
  have hquarter : 1 / (2 ^ m : ℝ) ≤ eps * (1 - lam) / 4 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ m) (by norm_num)]
    linarith [(div_le_iff₀ (by positivity : 0 < eps * (1 - lam))).mp hpow_ge]
  rw [fixpointBallRadius_def]
  exact hquarter.trans_lt (by
    calc eps * (1 - lam) / 4 < eps * (1 - lam) / (2 + 2 * lam) :=
          div_lt_div_of_pos_left (mul_pos heps h1msub) (by linarith) (by linarith)
      _ = (eps - eps * lam) / (2 + 2 * lam) := by ring)

/-- `(d / (d + 1))^K` is strictly smaller than `(min 1 (fixpointBallRadius eps lam / d))^d`. -/
theorem pow_continuousCenterpointSteps_lt_cube_ball_bound {d : ℕ} (hd : 0 < d)
    {eps lam : ℝ} (heps : 0 < eps) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ((d : ℝ) / ((d : ℝ) + 1)) ^ (continuousCenterpointSteps d eps lam) <
      (min 1 (fixpointBallRadius eps lam / (d : ℝ))) ^ d := by
  rw [continuousCenterpointSteps_def]
  let m : ℕ := Nat.ceil (max 0 (Real.logb 2 (4 / (eps * (1 - lam)))))
  let L : ℕ := Nat.log 2 d + m + 2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hinv_lt := inv_two_pow_ceil_lt_fixpointBallRadius heps hlam0 hlam1
  have hd_lt_pow : (d : ℝ) < (2 ^ (Nat.log 2 d + 1) : ℝ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hmin_gt : 1 / (2 ^ (Nat.log 2 d + m + 1) : ℝ) <
      min 1 (fixpointBallRadius eps lam / (d : ℝ)) := by
    refine lt_min ?_ ?_
    · rw [div_lt_one (by positivity)]
      exact_mod_cast (by linarith [Nat.le_self_pow (by omega : Nat.log 2 d + m + 1 ≠ 0) 2] :
        1 < 2 ^ (Nat.log 2 d + m + 1))
    · rw [show (2 ^ (Nat.log 2 d + m + 1) : ℝ) = (2 ^ m : ℝ) * (2 ^ (Nat.log 2 d + 1) : ℝ) by
        rw [show Nat.log 2 d + m + 1 = m + (Nat.log 2 d + 1) by omega, pow_add], ← div_div]
      calc (1 / (2 ^ m : ℝ)) / (2 ^ (Nat.log 2 d + 1) : ℝ)
          < fixpointBallRadius eps lam / (2 ^ (Nat.log 2 d + 1) : ℝ) :=
            div_lt_div_of_pos_right hinv_lt (by positivity)
        _ < fixpointBallRadius eps lam / (d : ℝ) :=
            div_lt_div_of_pos_left (fixpointBallRadius_pos heps hlam1 hlam0) hd_pos hd_lt_pow
  have hpow_gt : 1 / (2 ^ (d * (Nat.log 2 d + m + 1)) : ℝ) <
      (min 1 (fixpointBallRadius eps lam / (d : ℝ))) ^ d := by
    simpa only [one_div, inv_pow, ← pow_mul, mul_comm (Nat.log 2 d + m + 1) d] using
      pow_lt_pow_left₀ hmin_gt (by positivity) hd.ne'
  have hcut_le : ((d : ℝ) / ((d : ℝ) + 1)) ^ (d * (d * L + 1)) ≤ 1 / (2 ^ (d * L + 1) : ℝ) := by
    rw [pow_mul]
    calc (((d : ℝ) / ((d : ℝ) + 1)) ^ d) ^ (d * L + 1)
        ≤ (1 / 2 : ℝ) ^ (d * L + 1) := pow_le_pow_left₀ (by positivity) (ratio_pow_le_half d hd) _
      _ = 1 / (2 ^ (d * L + 1) : ℝ) := by rw [one_div, inv_pow, one_div]
  have h2_lt : 1 / (2 ^ (d * L + 1) : ℝ) < 1 / (2 ^ (d * (Nat.log 2 d + m + 1)) : ℝ) := by
    rw [one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by dsimp only [L]; nlinarith)
  exact (hcut_le.trans_lt h2_lt).trans hpow_gt

/-- `(d / (d + 1))^K` is strictly smaller than `(2^d / d!) * (fixpointBallRadius eps lam)^d`. -/
theorem pow_continuousCenterpointSteps_lt_ball_volume {d : ℕ} (hd : 0 < d)
    {eps lam : ℝ} (heps : 0 < eps) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ((d : ℝ) / ((d : ℝ) + 1)) ^ (continuousCenterpointSteps d eps lam) <
      (2 : ℝ) ^ d / (d.factorial : ℝ) * (fixpointBallRadius eps lam) ^ d := by
  have hcube := pow_continuousCenterpointSteps_lt_cube_ball_bound hd heps hlam0 hlam1
  have hr_pos : 0 < fixpointBallRadius eps lam := fixpointBallRadius_pos heps hlam1 hlam0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hfac_le : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast nat_factorial_le_pow d
  have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by norm_num)
  refine hcube.trans_le ?_
  rcases le_or_gt (1 : ℝ) (fixpointBallRadius eps lam / (d : ℝ)) with hge | hlt
  · rw [min_eq_left hge, one_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    have hd_le_r : (d : ℝ) ≤ fixpointBallRadius eps lam := by
      simpa using (le_div_iff₀ hd_pos).mp hge
    simpa only [one_mul] using mul_le_mul h2_ge
      (hfac_le.trans (pow_le_pow_left₀ hd_pos.le hd_le_r d)) (by positivity) (by positivity)
  · rw [min_eq_right hlt.le, div_pow]
    calc (fixpointBallRadius eps lam) ^ d / (d : ℝ) ^ d
        ≤ (fixpointBallRadius eps lam) ^ d / (d.factorial : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg hr_pos.le d) (by positivity) hfac_le
      _ ≤ (2 : ℝ) ^ d * (fixpointBallRadius eps lam) ^ d / (d.factorial : ℝ) := by
          gcongr; exact le_mul_of_one_le_left (pow_nonneg hr_pos.le d) h2_ge
      _ = (2 : ℝ) ^ d / (d.factorial : ℝ) * (fixpointBallRadius eps lam) ^ d := by ring

/-- Lower bound on `volume.real (unitCube d ∩ lpClosedBall p x.1 r)` via the homothetic cube
`(1 - δ) • x.1 + δ • unitCube d` with `δ = min 1 (r / d)`. -/
theorem volume_real_unitCube_inter_lpClosedBall_ge {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (hd : 0 < d) (x : unitCube d) {r : ℝ} (hr : 0 < r) :
    (min 1 (r / (d : ℝ))) ^ d ≤
      MeasureTheory.volume.real (unitCube d ∩ lpClosedBall p x.1 r) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let δ : ℝ := min 1 (r / (d : ℝ))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hr hd_pos)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ (1 - δ) • x.1 + δ • z
  have hsub : φ '' unitCube d ⊆ unitCube d ∩ lpClosedBall p x.1 r := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(convex_unitCube d) x.2 hz (sub_nonneg.mpr (min_le_left _ _)) hδ_pos.le (by ring), ?_⟩
    rw [mem_lpClosedBall_iff, show φ z - x.1 = δ • (z - x.1) by dsimp only [φ]; module,
      lpNorm_smul hp, abs_of_pos hδ_pos]
    exact (mul_le_mul_of_nonneg_left (lpNorm_sub_le_of_mem_unitCube hp hz x.2) hδ_pos.le).trans
      ((le_div_iff₀ hd_pos).mp (min_le_right _ _))
  have hvol_img : MeasureTheory.volume (φ '' unitCube d) = ENNReal.ofReal (δ ^ d) := by
    have himg : φ '' unitCube d =
        (fun y : EuclideanSpace ℝ (Fin d) ↦ y + (1 - δ) • x.1) '' (δ • unitCube d) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set]
      exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨δ • z, ⟨z, hz, rfl⟩, by dsimp only [φ] at h; rw [← h]; abel⟩,
        fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, hz, by dsimp only [φ]; rw [← h]; abel⟩⟩
    rw [himg, image_add_right, MeasureTheory.measure_preimage_add_right,
      MeasureTheory.Measure.addHaar_smul_of_nonneg volume hδ_pos.le,
      finrank_euclideanSpace_fin, volume_unitCube d, mul_one]
  have hmeas_lt : MeasureTheory.volume (unitCube d ∩ lpClosedBall p x.1 r) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt
      (by rw [volume_unitCube d]; exact ENNReal.one_lt_top)
  rw [MeasureTheory.measureReal_def]
  calc δ ^ d = (ENNReal.ofReal (δ ^ d)).toReal :=
        (ENNReal.toReal_ofReal (pow_nonneg hδ_pos.le d)).symm
    _ = (MeasureTheory.volume (φ '' unitCube d)).toReal := by rw [hvol_img]
    _ ≤ (MeasureTheory.volume (unitCube d ∩ lpClosedBall p x.1 r)).toReal :=
        ENNReal.toReal_mono hmeas_lt.ne (measure_mono hsub)

end VolumeAndBudget

/-! ### 3. Cutting-Plane and Picard Oracle Algorithms -/

section Algorithms

private lemma iterContraction_eq_iterate {d : ℕ} (f : unitCube d → unitCube d)
    (x₀ : unitCube d) (n : ℕ) : f^[n] x₀ = iterContraction f x₀ n := by
  induction n with
  | zero => rw [Function.iterate_zero, id_eq, iterContraction_zero]
  | succ _ ih => rw [Function.iterate_succ_apply', iterContraction_succ, ih]

/-- One step of the continuous centerpoint cutting-plane algorithm on state
`(M, found?) : Set (EuclideanSpace ℝ (Fin d)) × Option (unitCube d)`. -/
def continuousCenterpointStep (d : ℕ) (p : ℝ≥0∞) (eps : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) × Option (unitCube d) →
      Cslib.OracleComp (fun _ : unitCube d ↦ unitCube d)
        (Set (EuclideanSpace ℝ (Fin d)) × Option (unitCube d))
  | (M, some x) => pure (M, some x)
  | (M, none) =>
    let c : unitCube d :=
      Classical.epsilon fun z : unitCube d ↦
        IsMassCenterpoint p (MeasureTheory.volume.restrict M) z.1
    (fun y : unitCube d ↦
      if lpNorm p (c.1 - y.1) ≤ eps then (M, some c)
      else (M \ bisectorHalfspace p c.1 y.1, none)) <$>
      Cslib.OracleComp.query (spec := fun _ : unitCube d ↦ unitCube d) c

lemma continuousCenterpointStep_def (d : ℕ) (p : ℝ≥0∞) (eps : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d)) × Option (unitCube d)) :
    continuousCenterpointStep d p eps s =
      match s with
      | (M, some x) => pure (M, some x)
      | (M, none) =>
        let c : unitCube d :=
          Classical.epsilon fun z : unitCube d ↦
            IsMassCenterpoint p (MeasureTheory.volume.restrict M) z.1
        (fun y : unitCube d ↦
          if lpNorm p (c.1 - y.1) ≤ eps then (M, some c)
          else (M \ bisectorHalfspace p c.1 y.1, none)) <$>
          Cslib.OracleComp.query (spec := fun _ : unitCube d ↦ unitCube d) c := by
  cases s with
  | mk _ found => cases found <;> rfl

/-- Continuous centerpoint cutting-plane oracle algorithm running for
`continuousCenterpointSteps d eps lam` iterations from `(unitCube d, none)`. -/
def continuousCenterpointAlg (d : ℕ) (p : ℝ≥0∞) (eps lam : ℝ) :
    Cslib.OracleComp (fun _ : unitCube d ↦ unitCube d) (unitCube d) :=
  (fun s ↦ s.2.getD ⟨0, zero_mem_unitCube d⟩) <$>
    Cslib.OracleComp.iterate (continuousCenterpointSteps d eps lam)
      (continuousCenterpointStep d p eps) (unitCube d, none)

lemma continuousCenterpointAlg_def (d : ℕ) (p : ℝ≥0∞) (eps lam : ℝ) :
    continuousCenterpointAlg d p eps lam =
      (fun s ↦ s.2.getD ⟨0, zero_mem_unitCube d⟩) <$>
        Cslib.OracleComp.iterate (continuousCenterpointSteps d eps lam)
          (continuousCenterpointStep d p eps) (unitCube d, none) := by rfl

/-- `continuousCenterpointAlg` issues at most `continuousCenterpointSteps d eps lam` queries. -/
theorem continuousCenterpointAlg_queries_le (d : ℕ) (p : ℝ≥0∞) (eps lam : ℝ)
    (f : unitCube d → unitCube d) :
    queryCount f (continuousCenterpointAlg d p eps lam) ≤
      continuousCenterpointSteps d eps lam := by
  rw [continuousCenterpointAlg_def, queryCount_map]
  refine (queryCount_iterate_le f _ _ _ (b := 1) fun acc ↦ ?_).trans_eq (Nat.mul_one _)
  rcases acc with ⟨M, _ | x⟩ <;> rw [continuousCenterpointStep_def]
  · simp only [queryCount_map, queryCount_query, le_rfl]
  · simp only [queryCount_pure, Nat.zero_le]

private lemma continuousCenterpointStep_invariant {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {eps lam : ℝ} (heps : 0 < eps) {f : unitCube d → unitCube d}
    (hf : IsCubeLpContraction p lam f) {k : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d)) × Option (unitCube d)}
    (hs : MeasurableSet s.1 ∧ s.1 ⊆ unitCube d ∧
      (∀ x, s.2 = some x → IsCubeLpApproxFixpoint p eps f x) ∧
      (s.2 = none → unitCube d ∩ lpClosedBall p (cubeFixedPoint hp hf).1
          (fixpointBallRadius eps lam) ⊆ s.1 ∧
        MeasureTheory.volume.real s.1 ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ k)) :
    let s' := evalDet f (continuousCenterpointStep d p eps s)
    MeasurableSet s'.1 ∧ s'.1 ⊆ unitCube d ∧
      (∀ x, s'.2 = some x → IsCubeLpApproxFixpoint p eps f x) ∧
      (s'.2 = none → unitCube d ∩ lpClosedBall p (cubeFixedPoint hp hf).1
          (fixpointBallRadius eps lam) ⊆ s'.1 ∧
        MeasureTheory.volume.real s'.1 ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ (k + 1)) := by
  let xStar : unitCube d := cubeFixedPoint hp hf
  let r : ℝ := fixpointBallRadius eps lam
  have hr_pos : 0 < r := fixpointBallRadius_pos heps hf.2.1 hf.1
  rcases s with ⟨M, found?⟩
  obtain ⟨hM_meas, hM_sub, hsome, hnone⟩ := hs
  rcases found? with _ | x
  · obtain ⟨hball_sub, hvol_le⟩ := hnone rfl
    have hM_lt : MeasureTheory.volume M < ⊤ :=
      (measure_mono hM_sub).trans_lt (by rw [volume_unitCube d]; exact ENNReal.one_lt_top)
    have hM_pos : 0 < MeasureTheory.volume.real M :=
      (pow_pos (lt_min zero_lt_one (div_pos hr_pos (Nat.cast_pos.mpr hd))) d).trans_le
        ((volume_real_unitCube_inter_lpClosedBall_ge hp hd xStar hr_pos).trans
          (MeasureTheory.measureReal_mono hball_sub hM_lt.ne))
    let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) := MeasureTheory.volume.restrict M
    have hμ : IsMassDistribution μ := isMassDistribution_volume_restrict_of_lt_top hM_lt
    have hμ_pos : 0 < μ.real Set.univ := by
      dsimp only [μ]; rwa [MeasureTheory.measureReal_def, Measure.restrict_apply_univ,
        ← MeasureTheory.measureReal_def]
    have hμ_supp : μ (unitCube d)ᶜ = 0 := by
      dsimp only [μ]; rw [Measure.restrict_apply (measurableSet_unitCube d).compl]
      have hem : (unitCube d)ᶜ ∩ M = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ ↦ hz1 (hM_sub hz2)
      rw [hem, measure_empty]
    obtain ⟨c₀, hc₀_cube, hc₀⟩ := exists_mem_unitCube_isMassCenterpoint hp hp_top hμ hμ_pos hμ_supp
    have hex : ∃ z : unitCube d, IsMassCenterpoint p μ z.1 := ⟨⟨c₀, hc₀_cube⟩, hc₀⟩
    let c : unitCube d := Classical.epsilon fun z : unitCube d ↦ IsMassCenterpoint p μ z.1
    have hc : IsMassCenterpoint p μ c.1 := Classical.epsilon_spec hex
    have hstep_eq : evalDet f (continuousCenterpointStep d p eps (M, none)) =
        if lpNorm p (c.1 - (f c).1) ≤ eps then (M, some c)
        else (M \ bisectorHalfspace p c.1 (f c).1, none) := by
      rw [continuousCenterpointStep_def]
      simp only [evalDet_map, evalDet_query]; rfl
    dsimp only; rw [hstep_eq]
    by_cases happrox : lpNorm p (c.1 - (f c).1) ≤ eps
    · simp only [happrox, ↓reduceIte]
      refine ⟨hM_meas, hM_sub, fun y hy ↦ ?_, fun h ↦ by simp at h⟩
      rw [← Option.some.inj hy]; exact isCubeLpApproxFixpoint_iff.mpr happrox
    · simp only [happrox, ↓reduceIte]
      let H : Set (EuclideanSpace ℝ (Fin d)) := bisectorHalfspace p c.1 (f c).1
      have hH_meas : MeasurableSet H := measurableSet_bisectorHalfspace hp c.1 (f c).1
      refine ⟨hM_meas.diff hH_meas, Set.sdiff_subset.trans hM_sub,
        fun _ h ↦ by simp at h, fun _ ↦ ⟨fun z hz ↦ ⟨hball_sub hz, ?_⟩, ?_⟩⟩
      · exact Set.disjoint_left.mp (lpClosedBall_fixedPoint_disjoint_bisectorHalfspace hp hf
          (by rw [isCubeLpApproxFixpoint_iff]; exact happrox)) hz.2
      · have hc_ne : c.1 - (f c).1 ≠ 0 := fun h0 ↦ happrox (by rw [h0, lpNorm_zero]; exact heps.le)
        let t : ℝ := ‖c.1 - (f c).1‖
        have ht_pos : 0 < t := norm_pos_iff.mpr hc_ne
        let v : EuclideanSpace ℝ (Fin d) := t⁻¹ • (c.1 - (f c).1)
        have hv_sph : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [mem_sphere_zero_iff_norm]; dsimp only [v]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos),
            inv_mul_cancel₀ ht_pos.ne']
        have hlim_sub : limitHalfspace p c.1 v ⊆ H := by
          have hfc_eq : c.1 - t • v = (f c).1 := by
            dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; abel
          dsimp only [H]; rw [← hfc_eq]
          exact limitHalfspace_subset_bisectorHalfspace p c.1 v ht_pos
        have : IsFiniteMeasure μ := hμ.isFiniteMeasure
        have hmass_le : (1 / ((d : ℝ) + 1)) * MeasureTheory.volume.real M ≤
            MeasureTheory.volume.real (M ∩ H) := by
          have h1 := (isMassCenterpoint_iff.mp hc v hv_sph).trans
            (MeasureTheory.measureReal_mono hlim_sub)
          have h3 : μ.real H = MeasureTheory.volume.real (M ∩ H) := by
            dsimp only [μ]; rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
              Measure.restrict_apply hH_meas, Set.inter_comm H M]
          have h4 : μ.real Set.univ = MeasureTheory.volume.real M := by
            dsimp only [μ]; rw [MeasureTheory.measureReal_def, Measure.restrict_apply_univ,
              ← MeasureTheory.measureReal_def]
          rwa [h3, h4] at h1
        have hdiff_eq : MeasureTheory.volume.real (M \ H) =
            MeasureTheory.volume.real M - MeasureTheory.volume.real (M ∩ H) := by
          have hmeas := MeasureTheory.measure_union (μ := MeasureTheory.volume)
            ((Set.disjoint_left (s := M \ H) (t := M ∩ H)).mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2)
            (hM_meas.inter hH_meas)
          rw [Set.sdiff_union_inter M H] at hmeas
          have hreal := congrArg ENNReal.toReal hmeas
          rw [ENNReal.toReal_add ((measure_mono Set.sdiff_subset).trans_lt hM_lt).ne
            ((measure_mono Set.inter_subset_left).trans_lt hM_lt).ne] at hreal
          simp only [← MeasureTheory.measureReal_def] at hreal; linarith
        have hden : (d : ℝ) + 1 ≠ 0 := by positivity
        calc MeasureTheory.volume.real (M \ H)
            = MeasureTheory.volume.real M - MeasureTheory.volume.real (M ∩ H) := hdiff_eq
          _ ≤ MeasureTheory.volume.real M -
                (1 / ((d : ℝ) + 1)) * MeasureTheory.volume.real M := by linarith
          _ = ((d : ℝ) / ((d : ℝ) + 1)) * MeasureTheory.volume.real M := by
              field_simp [hden]; ring
          _ ≤ ((d : ℝ) / ((d : ℝ) + 1)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ k :=
              mul_le_mul_of_nonneg_left hvol_le (by positivity)
          _ = ((d : ℝ) / ((d : ℝ) + 1)) ^ (k + 1) := by rw [pow_succ']
  · dsimp only; rw [continuousCenterpointStep_def, evalDet_pure]
    exact ⟨hM_meas, hM_sub, hsome, fun h ↦ by simp at h⟩

/-- For `0 < d`, `1 ≤ p < ⊤`, `0 < eps`, and any $\ell_p$-contraction `f`,
`continuousCenterpointAlg d p eps lam` outputs an $\epsilon$-approximate fixpoint of `f`. -/
theorem continuousCenterpointAlg_isCubeLpApproxFixpoint {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {eps lam : ℝ} (heps : 0 < eps) {f : unitCube d → unitCube d}
    (hf : IsCubeLpContraction p lam f) :
    IsCubeLpApproxFixpoint p eps f (evalDet f (continuousCenterpointAlg d p eps lam)) := by
  let stepFn : Set (EuclideanSpace ℝ (Fin d)) × Option (unitCube d) →
      Set (EuclideanSpace ℝ (Fin d)) × Option (unitCube d) :=
    fun acc ↦ evalDet f (continuousCenterpointStep d p eps acc)
  have hInv : ∀ k : ℕ,
      let s := stepFn^[k] (unitCube d, none)
      MeasurableSet s.1 ∧ s.1 ⊆ unitCube d ∧
        (∀ x, s.2 = some x → IsCubeLpApproxFixpoint p eps f x) ∧
        (s.2 = none → unitCube d ∩ lpClosedBall p (cubeFixedPoint hp hf).1
            (fixpointBallRadius eps lam) ⊆ s.1 ∧
          MeasureTheory.volume.real s.1 ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [Function.iterate_zero, id_eq]
      refine ⟨measurableSet_unitCube d, Subset.rfl, fun _ h ↦ by simp at h, fun _ ↦
        ⟨Set.inter_subset_left, ?_⟩⟩
      rw [pow_zero, MeasureTheory.measureReal_def, volume_unitCube d, ENNReal.toReal_one]
    | succ _ ih =>
      rw [Function.iterate_succ_apply']
      exact continuousCenterpointStep_invariant hd hp hp_top heps hf ih
  let K : ℕ := continuousCenterpointSteps d eps lam
  have hInvK := hInv K
  rcases hrun : stepFn^[K] (unitCube d, none) with ⟨M_K, found_K?⟩
  rw [hrun] at hInvK
  have hfound : ∃ x : unitCube d, found_K? = some x := by
    cases found_K? with
    | none =>
      exfalso
      obtain ⟨hball, hvol_le⟩ := hInvK.2.2.2 rfl
      have hM_lt : MeasureTheory.volume M_K < ⊤ :=
        (measure_mono hInvK.2.1).trans_lt (by rw [volume_unitCube d]; exact ENNReal.one_lt_top)
      have h1 := volume_real_unitCube_inter_lpClosedBall_ge hp hd (cubeFixedPoint hp hf)
        (fixpointBallRadius_pos heps hf.2.1 hf.1)
      have h2 := MeasureTheory.measureReal_mono hball hM_lt.ne
      have hlt := pow_continuousCenterpointSteps_lt_cube_ball_bound hd heps hf.1 hf.2.1
      linarith
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hfound
  have halg_run : evalDet f (continuousCenterpointAlg d p eps lam) = x := by
    rw [continuousCenterpointAlg_def, evalDet_map, evalDet_iterate]
    change (stepFn^[K] (unitCube d, none)).2.getD ⟨0, zero_mem_unitCube d⟩ = x
    rw [hrun, hx]; rfl
  rw [halg_run]; exact hInvK.2.2.1 x hx

/-- Picard iteration oracle algorithm performing `N` oracle queries from `0 ∈ unitCube d`. -/
def iterContractionAlg (d N : ℕ) :
    Cslib.OracleComp (fun _ : unitCube d ↦ unitCube d) (unitCube d) :=
  Cslib.OracleComp.iterate N
    (fun acc ↦ Cslib.OracleComp.query (spec := fun _ : unitCube d ↦ unitCube d) acc)
    ⟨0, zero_mem_unitCube d⟩

lemma iterContractionAlg_def (d N : ℕ) :
    iterContractionAlg d N =
      Cslib.OracleComp.iterate N
        (fun acc ↦ Cslib.OracleComp.query (spec := fun _ : unitCube d ↦ unitCube d) acc)
        ⟨0, zero_mem_unitCube d⟩ := by rfl

/-- Evaluating `iterContractionAlg d N` against `f` equals `iterContraction f 0 N`. -/
lemma iterContractionAlg_run (d N : ℕ) (f : unitCube d → unitCube d) :
    evalDet f (iterContractionAlg d N) = iterContraction f ⟨0, zero_mem_unitCube d⟩ N := by
  rw [iterContractionAlg_def, evalDet_iterate]
  simp_rw [evalDet_query]
  exact iterContraction_eq_iterate f ⟨0, zero_mem_unitCube d⟩ N

/-- `iterContractionAlg d N` issues at most `N` oracle queries on any `f`. -/
lemma iterContractionAlg_queries_le (d N : ℕ) (f : unitCube d → unitCube d) :
    queryCount f (iterContractionAlg d N) ≤ N := by
  rw [iterContractionAlg_def]
  exact (queryCount_iterate_le f _ _ _ (b := 1) fun _ ↦ by
    rw [queryCount_query]).trans_eq (Nat.mul_one N)

private lemma isCubeLpApproxFixpoint_iterContraction_mono {p : ℝ≥0∞} {lam eps : ℝ} {d : ℕ}
    {f : unitCube d → unitCube d} (hf : IsCubeLpContraction p lam f) {x₀ : unitCube d}
    {m n : ℕ} (hmn : m ≤ n) (hm : IsCubeLpApproxFixpoint p eps f (iterContraction f x₀ m)) :
    IsCubeLpApproxFixpoint p eps f (iterContraction f x₀ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [← Nat.add_assoc, iterContraction_succ]
    rw [isCubeLpApproxFixpoint_iff] at ih ⊢
    calc lpNorm p ((f (iterContraction f x₀ (m + k))).1 -
            (f (f (iterContraction f x₀ (m + k)))).1)
        ≤ lam * lpNorm p ((iterContraction f x₀ (m + k)).1 -
            (f (iterContraction f x₀ (m + k))).1) := hf.2.2 _ _
      _ ≤ 1 * lpNorm p ((iterContraction f x₀ (m + k)).1 -
            (f (iterContraction f x₀ (m + k))).1) :=
          mul_le_mul_of_nonneg_right hf.2.1.le (lpNorm_nonneg p _)
      _ ≤ eps := by rwa [one_mul]

private lemma iterContraction_mul_ceil_isCubeLpApproxFixpoint {p : ℝ≥0∞} (hp : 1 ≤ p)
    {lam eps : ℝ} {d : ℕ} (hd : 0 < d) (heps : 0 < eps)
    {f : unitCube d → unitCube d} (hf : IsCubeLpContraction p lam f) (x₀ : unitCube d) :
    IsCubeLpApproxFixpoint p eps f (iterContraction f x₀
      (Nat.ceil (1 / (1 - lam)) * Nat.ceil (Real.logb 2 ((d : ℝ) / eps)))) := by
  let m : ℕ := Nat.ceil (1 / (1 - lam))
  let k : ℕ := Nat.ceil (Real.logb 2 ((d : ℝ) / eps))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1msub : 0 < 1 - lam := sub_pos.mpr hf.2.1
  have hm_ge1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by positivity : 0 < 1 / (1 - lam))
  have hm_pow : lam ^ m ≤ 1 / 2 := by
    rcases hf.1.eq_or_lt with hlam0 | _
    · rw [← hlam0, zero_pow (Nat.succ_le_iff.mp hm_ge1).ne']; norm_num
    · have hm_ge2 : 2 ≤ m := by
        refine Nat.lt_of_not_ge fun hm1 ↦ ?_
        have hle : 1 / (1 - lam) ≤ (m : ℝ) := Nat.le_ceil _
        rw [le_antisymm hm1 hm_ge1, Nat.cast_one, div_le_one h1msub] at hle; linarith
      have hlam_le : lam ≤ ((m - 1 : ℕ) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1) := by
        have hceil : 1 / (1 - lam) ≤ (m : ℝ) := Nat.le_ceil _
        have h1m : 1 / (m : ℝ) ≤ 1 - lam :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < m)).mpr
            (by simpa [mul_comm] using (div_le_iff₀ h1msub).mp hceil)
        have hm_eq : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hm_ge1
        rw [hm_eq, show (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 by linarith]
        have hdiv : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by field_simp
        linarith
      have hsplit : (((m - 1 : ℕ) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1)) ^ m =
          (((m - 1 : ℕ) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1)) ^ (m - 1) *
            (((m - 1 : ℕ) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1)) := by
        nth_rw 3 [← Nat.sub_add_cancel hm_ge1]
        rw [pow_succ]
      calc lam ^ m ≤ (((m - 1 : ℕ) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1)) ^ m :=
            pow_le_pow_left₀ hf.1 hlam_le m
        _ = (((m - 1 : ℕ) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1)) ^ (m - 1) *
              (((m - 1 : ℕ) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1)) := hsplit
        _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul (ratio_pow_le_half (m - 1) (by omega))
            (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity) (by norm_num)
        _ = 1 / 2 := mul_one _
  have hpow_2k : (d : ℝ) / eps ≤ (2 ^ k : ℝ) := by
    simpa [Real.rpow_natCast] using (Real.logb_le_iff_le_rpow
      (by norm_num : (1 : ℝ) < 2) (div_pos hd_pos heps)).mp (Nat.le_ceil _)
  have hpow_mk : lam ^ (m * k) ≤ eps / (d : ℝ) := by
    calc lam ^ (m * k) = (lam ^ m) ^ k := pow_mul lam m k
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (pow_nonneg hf.1 m) hm_pow k
      _ = 1 / (2 ^ k : ℝ) := by rw [one_div, inv_pow, one_div]
      _ ≤ eps / (d : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hd_pos]
          linarith [(div_le_iff₀ heps).mp hpow_2k]
  rw [isCubeLpApproxFixpoint_iff]
  calc lpNorm p ((iterContraction f x₀ (m * k)).1 - (f (iterContraction f x₀ (m * k))).1)
      ≤ lam ^ (m * k) * d := lpNorm_sub_iterContraction_le hp hf x₀ (m * k)
    _ ≤ (eps / (d : ℝ)) * d := by gcongr
    _ = eps := div_mul_cancel₀ eps hd_pos.ne'

/-- Unified finite-$p$ black-box algorithm dispatching among trivial cube bound, Picard iteration,
and the centerpoint cutting-plane loop. -/
def continuousFinitePAlg (d : ℕ) (p : ℝ≥0∞) (eps lam : ℝ) :
    Cslib.OracleComp (fun _ : unitCube d ↦ unitCube d) (unitCube d) :=
  if (d : ℝ) ≤ eps then pure ⟨0, zero_mem_unitCube d⟩
  else if max (1 / eps) (1 / (1 - lam)) ≤ (d : ℝ) then
    iterContractionAlg d (4 * d * (Nat.log 2 d + 2))
  else if 1 / (eps * (1 - lam)) ≤ (d : ℝ) then
    iterContractionAlg d (Nat.ceil (1 / (1 - lam)) * Nat.ceil (Real.logb 2 ((d : ℝ) / eps)))
  else continuousCenterpointAlg d p eps lam

lemma continuousFinitePAlg_def (d : ℕ) (p : ℝ≥0∞) (eps lam : ℝ) :
    continuousFinitePAlg d p eps lam =
      if (d : ℝ) ≤ eps then pure ⟨0, zero_mem_unitCube d⟩
      else if max (1 / eps) (1 / (1 - lam)) ≤ (d : ℝ) then
        iterContractionAlg d (4 * d * (Nat.log 2 d + 2))
      else if 1 / (eps * (1 - lam)) ≤ (d : ℝ) then
        iterContractionAlg d (Nat.ceil (1 / (1 - lam)) * Nat.ceil (Real.logb 2 ((d : ℝ) / eps)))
      else continuousCenterpointAlg d p eps lam := by rfl

/-- Black-box oracle algorithm `continuousFixpointAlg d p eps lam` solving continuous
$\ell_p$-contraction fixpoints for all $d \in \mathbb{N}$, $1 \le p \le \infty$, $\epsilon > 0$,
and $\lambda \in [0, 1)$, depending exclusively on `(d, p, eps, lam)` and never on `f`. -/
def continuousFixpointAlg (d : ℕ) (p : ℝ≥0∞) (eps lam : ℝ) :
    Cslib.OracleComp (fun _ : unitCube d ↦ unitCube d) (unitCube d) :=
  if d = 0 then pure ⟨0, zero_mem_unitCube d⟩
  else if p = ⊤ then continuousFinitePAlg d (topRedExp d lam) eps ((1 + lam) / 2)
  else continuousFinitePAlg d p eps lam

lemma continuousFixpointAlg_def (d : ℕ) (p : ℝ≥0∞) (eps lam : ℝ) :
    continuousFixpointAlg d p eps lam =
      if d = 0 then pure ⟨0, zero_mem_unitCube d⟩
      else if p = ⊤ then continuousFinitePAlg d (topRedExp d lam) eps ((1 + lam) / 2)
      else continuousFinitePAlg d p eps lam := by rfl

/-- At `d = 0`, `continuousFixpointAlg` makes `0` queries on any map `f`. -/
lemma continuousFixpointAlg_queries_zero (p : ℝ≥0∞) (eps lam : ℝ) (f : unitCube 0 → unitCube 0) :
    queryCount f (continuousFixpointAlg 0 p eps lam) = 0 := by
  rw [continuousFixpointAlg_def]
  simp only [↓reduceIte, queryCount_pure]

end Algorithms

/-! ### 4. Complexity Bounds and Main Theorems -/

section MainTheorems

private lemma half_le_log_two : 1 / 2 ≤ Real.log 2 := by
  have h : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [one_div, Real.log_inv] at h; linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  calc Real.log 2 ≤ Real.log (Real.exp 1) :=
        Real.log_le_log zero_lt_two (by linarith [Real.add_one_lt_exp (one_ne_zero)])
    _ = 1 := Real.log_exp 1

private lemma mul_ceil_iter_le {d : ℕ} (hd : 0 < d) {eps lam' : ℝ} (heps : 0 < eps)
    (heps_lt : eps < (d : ℝ)) (hlam'0 : 0 ≤ lam') (hlam'1 : lam' < 1)
    (hprod : 1 / (eps * (1 - lam')) ≤ (d : ℝ)) :
    (Nat.ceil (1 / (1 - lam')) : ℝ) * (Nat.ceil (Real.logb 2 ((d : ℝ) / eps)) : ℝ) ≤
      4 * (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1msub : 0 < 1 - lam' := sub_pos.mpr hlam'1
  have hm_le : (Nat.ceil (1 / (1 - lam')) : ℝ) ≤ 2 / (1 - lam') := by
    have h1 : 1 ≤ 1 / (1 - lam') := (one_le_div h1msub).mpr (by linarith : 1 - lam' ≤ 1)
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (1 - lam'))
    linarith [show 1 / (1 - lam') + 1 ≤ 2 / (1 - lam') by
      rw [show (2 : ℝ) / (1 - lam') = 1 / (1 - lam') + 1 / (1 - lam') by ring]; linarith]
  have hk_le : (Nat.ceil (Real.logb 2 ((d : ℝ) / eps)) : ℝ) ≤ 2 * ((d : ℝ) / eps) := by
    have hx : 1 < (d : ℝ) / eps := (one_lt_div heps).mpr heps_lt
    have hceil := Nat.ceil_lt_add_one (Real.logb_pos (by norm_num : (1 : ℝ) < 2) hx).le
    have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hd_pos heps)
    have hlog_nn : 0 ≤ Real.log ((d : ℝ) / eps) := Real.log_nonneg hx.le
    have hlogb_le : Real.logb 2 ((d : ℝ) / eps) ≤ 2 * ((d : ℝ) / eps - 1) := by
      rw [Real.logb]
      calc Real.log ((d : ℝ) / eps) / Real.log 2
          ≤ Real.log ((d : ℝ) / eps) / (1 / 2) :=
            div_le_div_of_nonneg_left hlog_nn (by norm_num) half_le_log_two
        _ = 2 * Real.log ((d : ℝ) / eps) := by ring
        _ ≤ 2 * ((d : ℝ) / eps - 1) := by linarith
    linarith
  calc (Nat.ceil (1 / (1 - lam')) : ℝ) * (Nat.ceil (Real.logb 2 ((d : ℝ) / eps)) : ℝ)
      ≤ (2 / (1 - lam')) * (2 * ((d : ℝ) / eps)) :=
        mul_le_mul hm_le hk_le (Nat.cast_nonneg _) (by positivity)
    _ = 4 * (d : ℝ) * (1 / (eps * (1 - lam'))) := by field_simp [h1msub.ne', heps.ne']; norm_num
    _ ≤ 4 * (d : ℝ) * (d : ℝ) := by gcongr
    _ = 4 * (d : ℝ) ^ 2 := by ring

private lemma continuousCenterpointSteps_le_of_lt {d : ℕ} (hd : 0 < d) {eps lam lam' : ℝ}
    (heps : 0 < eps) (hlam1 : lam < 1) (hlam' : lam' = lam ∨ lam' = (1 + lam) / 2)
    (hd_lt : (d : ℝ) < 1 / (eps * (1 - lam'))) :
    (continuousCenterpointSteps d eps lam' : ℝ) ≤
      256 * (d : ℝ) ^ 2 * max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1msub : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1msub'_ge : (1 - lam) / 2 ≤ 1 - lam' := by rcases hlam' with rfl | rfl <;> linarith
  have h1msub' : 0 < 1 - lam' := lt_of_lt_of_le (half_pos h1msub) h1msub'_ge
  let M : ℝ := max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_sum : Real.log (1 / (eps * (1 - lam))) ≤ M := by
    rw [show 1 / (eps * (1 - lam)) = (1 / eps) * (1 / (1 - lam)) by field_simp,
      Real.log_mul (one_div_pos.mpr heps).ne' (one_div_pos.mpr h1msub).ne']
    exact le_max_right _ _
  have hprod_le : 1 / (eps * (1 - lam')) ≤ 2 / (eps * (1 - lam)) := by
    rw [div_le_div_iff₀ (mul_pos heps h1msub') (mul_pos heps h1msub)]
    calc 1 * (eps * (1 - lam)) = eps * (2 * ((1 - lam) / 2)) := by ring
      _ ≤ eps * (2 * (1 - lam')) := by gcongr
      _ = 2 * (eps * (1 - lam')) := by ring
  have hlogd_le : Real.log (d : ℝ) ≤ 2 * M := by
    have hlog_lt := Real.log_le_log hd_pos (hd_lt.trans_le hprod_le).le
    rw [show 2 / (eps * (1 - lam)) = 2 * (1 / (eps * (1 - lam))) by ring,
      Real.log_mul two_ne_zero (by positivity)] at hlog_lt
    linarith [log_two_le_one]
  have hnatlog_le : (Nat.log 2 d : ℝ) ≤ 4 * M := by
    have hlog : (Nat.log 2 d : ℝ) * Real.log 2 ≤ Real.log d := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 hd.ne')
    have hhalf := half_le_log_two
    have hnn : (0 : ℝ) ≤ Nat.log 2 d := Nat.cast_nonneg _
    calc (Nat.log 2 d : ℝ) = (Nat.log 2 d : ℝ) * (2 * (1 / 2)) := by ring
      _ ≤ (Nat.log 2 d : ℝ) * (2 * Real.log 2) := by gcongr
      _ = 2 * ((Nat.log 2 d : ℝ) * Real.log 2) := by ring
      _ ≤ 2 * Real.log d := by gcongr
      _ ≤ 2 * (2 * M) := by gcongr
      _ = 4 * M := by ring
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) half_le_log_two
  have hlogb_le : Real.logb 2 (4 / (eps * (1 - lam'))) ≤ 5 * M := by
    have h4_le : 4 / (eps * (1 - lam')) ≤ 8 * (1 / (eps * (1 - lam))) := by
      calc 4 / (eps * (1 - lam')) = 4 * (1 / (eps * (1 - lam'))) := by ring
        _ ≤ 4 * (2 / (eps * (1 - lam))) := by gcongr
        _ = 8 * (1 / (eps * (1 - lam))) := by ring
    have hlog4_le : Real.log (4 / (eps * (1 - lam'))) ≤ 3 * Real.log 2 + M := by
      have h1 := Real.log_le_log (by positivity : 0 < 4 / (eps * (1 - lam'))) h4_le
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow, Nat.cast_ofNat] at h1
      linarith
    rw [Real.logb]
    calc Real.log (4 / (eps * (1 - lam'))) / Real.log 2
        ≤ (3 * Real.log 2 + M) / Real.log 2 := div_le_div_of_nonneg_right hlog4_le hlog2_pos.le
      _ = 3 + M / Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ 3 + M / (1 / 2) := by gcongr; exact half_le_log_two
      _ = 3 + 2 * M := by ring
      _ ≤ 5 * M := by linarith
  have hceil_le : (Nat.ceil (max 0 (Real.logb 2 (4 / (eps * (1 - lam'))))) : ℝ) ≤ 6 * M := by
    have hlt := Nat.ceil_lt_add_one (le_max_left 0 (Real.logb 2 (4 / (eps * (1 - lam')))))
    have hmax := max_le (by positivity) hlogb_le
    linarith
  rw [continuousCenterpointSteps_def]; push_cast
  have hL : (Nat.log 2 d : ℝ) +
      (Nat.ceil (max 0 (Real.logb 2 (4 / (eps * (1 - lam'))))) : ℝ) + 2 ≤ 12 * M := by linarith
  have hdm : (1 : ℝ) ≤ (d : ℝ) * M :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) hM1
  have h1 : (d : ℝ) * ((Nat.log 2 d : ℝ) +
      (Nat.ceil (max 0 (Real.logb 2 (4 / (eps * (1 - lam'))))) : ℝ) + 2) + 1 ≤
      13 * (d : ℝ) * M := by
    calc (d : ℝ) * ((Nat.log 2 d : ℝ) +
          (Nat.ceil (max 0 (Real.logb 2 (4 / (eps * (1 - lam'))))) : ℝ) + 2) + 1
        ≤ (d : ℝ) * (12 * M) + (d : ℝ) * M :=
          add_le_add (mul_le_mul_of_nonneg_left hL hd_pos.le) hdm
      _ = 13 * (d : ℝ) * M := by ring
  calc (d : ℝ) * ((d : ℝ) * ((Nat.log 2 d : ℝ) +
        (Nat.ceil (max 0 (Real.logb 2 (4 / (eps * (1 - lam'))))) : ℝ) + 2) + 1)
      ≤ (d : ℝ) * (13 * (d : ℝ) * M) := by gcongr
    _ = 13 * (d : ℝ) ^ 2 * M := by ring
    _ ≤ 256 * (d : ℝ) ^ 2 * M := by gcongr; norm_num

private lemma continuousFinitePAlg_isCubeLpApproxFixpoint {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {eps lam : ℝ} (heps : 0 < eps) {f : unitCube d → unitCube d}
    (hf : IsCubeLpContraction p lam f) :
    IsCubeLpApproxFixpoint p eps f (evalDet f (continuousFinitePAlg d p eps lam)) := by
  rw [continuousFinitePAlg_def]
  by_cases hde : (d : ℝ) ≤ eps
  · simp only [hde, ↓reduceIte, evalDet_pure, isCubeLpApproxFixpoint_iff]
    exact (lpNorm_sub_le_of_mem_unitCube hp (zero_mem_unitCube d) (f _).2).trans hde
  · simp only [hde, ↓reduceIte]
    by_cases hmax : max (1 / eps) (1 / (1 - lam)) ≤ (d : ℝ)
    · simp only [hmax, ↓reduceIte, iterContractionAlg_run]
      obtain ⟨N, hN_le, hfix⟩ :=
        exists_iterContraction_isCubeLpApproxFixpoint hp hd heps hf hmax ⟨0, zero_mem_unitCube d⟩
      exact isCubeLpApproxFixpoint_iterContraction_mono hf hN_le hfix
    · simp only [hmax, ↓reduceIte]
      by_cases hprod : 1 / (eps * (1 - lam)) ≤ (d : ℝ)
      · simp only [hprod, ↓reduceIte, iterContractionAlg_run]
        exact iterContraction_mul_ceil_isCubeLpApproxFixpoint hp hd heps hf _
      · simp only [hprod, ↓reduceIte]
        exact continuousCenterpointAlg_isCubeLpApproxFixpoint hd hp hp_top heps hf

private lemma continuousFinitePAlg_queries_le {d : ℕ} (hd : 0 < d) (p : ℝ≥0∞) {eps lam lam' : ℝ}
    (heps : 0 < eps) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam' : lam' = lam ∨ lam' = (1 + lam) / 2) (f : unitCube d → unitCube d) :
    (queryCount f (continuousFinitePAlg d p eps lam') : ℝ) ≤
      256 * (d : ℝ) ^ 2 * max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by
  have hlam'0 : 0 ≤ lam' := by rcases hlam' with rfl | rfl <;> linarith
  have hlam'1 : lam' < 1 := by rcases hlam' with rfl | rfl <;> linarith
  let M : ℝ := max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam)))
  have hM1 : 1 ≤ M := le_max_left _ _
  rw [continuousFinitePAlg_def]
  by_cases hde : (d : ℝ) ≤ eps
  · simp only [hde, ↓reduceIte, queryCount_pure, Nat.cast_zero]; positivity
  · simp only [hde, ↓reduceIte]
    by_cases hmax : max (1 / eps) (1 / (1 - lam')) ≤ (d : ℝ)
    · simp only [hmax, ↓reduceIte]
      have hq : (queryCount f (iterContractionAlg d (4 * d * (Nat.log 2 d + 2))) : ℝ) ≤
          ((4 * d * (Nat.log 2 d + 2) : ℕ) : ℝ) := by
        exact_mod_cast iterContractionAlg_queries_le d _ f
      have hlog_lt : Nat.log 2 d < d :=
        (Nat.log_lt_iff_lt_pow (by norm_num) hd.ne').mpr Nat.lt_two_pow_self
      have hN_le : ((4 * d * (Nat.log 2 d + 2) : ℕ) : ℝ) ≤ 8 * (d : ℝ) ^ 2 := by
        exact_mod_cast show 4 * d * (Nat.log 2 d + 2) ≤ 8 * d ^ 2 by
          calc 4 * d * (Nat.log 2 d + 2) ≤ 4 * d * (2 * d) := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * d ^ 2 := by ring
      calc (queryCount f (iterContractionAlg d (4 * d * (Nat.log 2 d + 2))) : ℝ)
          ≤ 8 * (d : ℝ) ^ 2 := hq.trans hN_le
        _ ≤ 256 * (d : ℝ) ^ 2 * 1 := by linarith [show 0 ≤ (d : ℝ) ^ 2 by positivity]
        _ ≤ 256 * (d : ℝ) ^ 2 * M := mul_le_mul_of_nonneg_left hM1 (by positivity)
    · simp only [hmax, ↓reduceIte]
      by_cases hprod : 1 / (eps * (1 - lam')) ≤ (d : ℝ)
      · simp only [hprod, ↓reduceIte]
        have hq : (queryCount f (iterContractionAlg d
              (Nat.ceil (1 / (1 - lam')) * Nat.ceil (Real.logb 2 ((d : ℝ) / eps)))) : ℝ) ≤
            (Nat.ceil (1 / (1 - lam')) : ℝ) * (Nat.ceil (Real.logb 2 ((d : ℝ) / eps)) : ℝ) := by
          exact_mod_cast iterContractionAlg_queries_le d _ f
        have hmk := mul_ceil_iter_le hd heps (lt_of_not_ge hde) hlam'0 hlam'1 hprod
        calc (queryCount f (iterContractionAlg d _) : ℝ)
            ≤ 4 * (d : ℝ) ^ 2 := hq.trans hmk
          _ ≤ 256 * (d : ℝ) ^ 2 * 1 := by linarith [show 0 ≤ (d : ℝ) ^ 2 by positivity]
          _ ≤ 256 * (d : ℝ) ^ 2 * M := mul_le_mul_of_nonneg_left hM1 (by positivity)
      · simp only [hprod, ↓reduceIte]
        have hq : (queryCount f (continuousCenterpointAlg d p eps lam') : ℝ) ≤
            (continuousCenterpointSteps d eps lam' : ℝ) := by
          exact_mod_cast continuousCenterpointAlg_queries_le d p eps lam' f
        exact hq.trans
          (continuousCenterpointSteps_le_of_lt hd heps hlam1 hlam' (lt_of_not_ge hprod))

/-- Correctness of `continuousFixpointAlg`: for all `d : ℕ`, `1 ≤ p`, `0 < eps`, and any
$\ell_p$-contraction `f : unitCube d → unitCube d`, `evalDet f (continuousFixpointAlg d p eps lam)`
is an $\epsilon$-approximate fixpoint of `f`. -/
theorem continuousFixpointAlg_isCubeLpApproxFixpoint {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {eps lam : ℝ} (heps : 0 < eps) {f : unitCube d → unitCube d}
    (hf : IsCubeLpContraction p lam f) :
    IsCubeLpApproxFixpoint p eps f (evalDet f (continuousFixpointAlg d p eps lam)) := by
  rw [continuousFixpointAlg_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [↓reduceIte, evalDet_pure, isCubeLpApproxFixpoint_iff]
    rw [← Subsingleton.elim (⟨0, zero_mem_unitCube 0⟩ : unitCube 0) (f ⟨0, zero_mem_unitCube 0⟩),
      sub_self, lpNorm_zero]
    exact heps.le
  · simp only [hd.ne', ↓reduceIte]
    by_cases hp_top : p = ⊤
    · subst hp_top; simp only [↓reduceIte]
      exact isCubeLpApproxFixpoint_top_of_le (one_le_topRedExp d lam)
        (continuousFinitePAlg_isCubeLpApproxFixpoint hd (one_le_topRedExp d lam)
          (topRedExp_ne_top d lam) heps (isCubeLpContraction_topRedExp_of_top hf))
    · simp only [hp_top, ↓reduceIte]
      exact continuousFinitePAlg_isCubeLpApproxFixpoint hd hp hp_top heps hf

/-- Query upper bound for `continuousFixpointAlg`: for all `d : ℕ`, `p : ℝ≥0∞`, `0 < eps`,
`0 ≤ lam < 1`, and `f`, `queryCount f (continuousFixpointAlg d p eps lam)` is at most
`256 * d^2 * max 1 (log(1/eps) + log(1/(1 - lam)))`. -/
theorem continuousFixpointAlg_queries_le (d : ℕ) (p : ℝ≥0∞) {eps lam : ℝ} (heps : 0 < eps)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (f : unitCube d → unitCube d) :
    (queryCount f (continuousFixpointAlg d p eps lam) : ℝ) ≤
      256 * (d : ℝ) ^ 2 * max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by
  rw [continuousFixpointAlg_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [↓reduceIte, queryCount_pure, Nat.cast_zero]; simp
  · simp only [hd.ne', ↓reduceIte]
    by_cases hp_top : p = ⊤
    · simp only [hp_top, ↓reduceIte]
      exact continuousFinitePAlg_queries_le hd (topRedExp d lam) heps hlam0 hlam1 (Or.inr rfl) f
    · simp only [hp_top, ↓reduceIte]
      exact continuousFinitePAlg_queries_le hd p heps hlam0 hlam1 (Or.inl rfl) f

/-- Main continuous query-complexity theorem: there exists `C > 0`
such that for all `d : ℕ`, `1 ≤ p`, `0 < eps`, `0 ≤ lam < 1`, a single black-box algorithm `alg`
depending only on `(d, p, eps, lam)` finds an $\epsilon$-approximate fixpoint of every
$\ell_p$-contraction `f : unitCube d → unitCube d` in at most
`C * d^2 * max 1 (log(1/eps) + log(1/(1 - lam)))` queries. -/
theorem exists_continuousFixpointAlg_query_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (p : ℝ≥0∞) (_ : 1 ≤ p) (eps lam : ℝ)
        (_ : 0 < eps) (_ : 0 ≤ lam) (_ : lam < 1),
        ∃ alg : Cslib.OracleComp (fun _ : unitCube d ↦ unitCube d) (unitCube d),
          ∀ f : unitCube d → unitCube d, IsCubeLpContraction p lam f →
            IsCubeLpApproxFixpoint p eps f (evalDet f alg) ∧
              (queryCount f alg : ℝ) ≤
                C * (d : ℝ) ^ 2 * max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) :=
  ⟨256, by norm_num, fun d p hp eps lam heps hlam0 hlam1 ↦
    ⟨continuousFixpointAlg d p eps lam, fun f hf ↦
      ⟨continuousFixpointAlg_isCubeLpApproxFixpoint hp heps hf,
        continuousFixpointAlg_queries_le d p heps hlam0 hlam1 f⟩⟩⟩

/-- Small-parameter form of the continuous query-complexity theorem: when `eps ≤ 1` and
`eps ≤ 1 / 2 ∨ 1 / 2 ≤ lam`, the `max 1` floor drops to the exact bound
`C * d^2 * (log(1/eps) + log(1/(1 - lam)))` (with `0` queries at `d = 0`). -/
theorem exists_continuousFixpointAlg_query_bound_of_small :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (p : ℝ≥0∞) (_ : 1 ≤ p) (eps lam : ℝ)
        (_ : 0 < eps) (_ : eps ≤ 1) (_ : 0 ≤ lam) (_ : lam < 1),
        (eps ≤ 1 / 2 ∨ 1 / 2 ≤ lam) →
        ∃ alg : Cslib.OracleComp (fun _ : unitCube d ↦ unitCube d) (unitCube d),
          ∀ f : unitCube d → unitCube d, IsCubeLpContraction p lam f →
            IsCubeLpApproxFixpoint p eps f (evalDet f alg) ∧
              (d = 0 → queryCount f alg = 0) ∧
              (queryCount f alg : ℝ) ≤
                C * (d : ℝ) ^ 2 * (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by
  refine ⟨512, by norm_num, fun d p hp eps lam heps heps1 hlam0 hlam1 hsmall ↦
    ⟨continuousFixpointAlg d p eps lam, fun f hf ↦ ?_⟩⟩
  have h1msub : 0 < 1 - lam := sub_pos.mpr hlam1
  have hlog_eps : 0 ≤ Real.log (1 / eps) := Real.log_nonneg ((one_le_div heps).mpr heps1)
  have hlog_lam : 0 ≤ Real.log (1 / (1 - lam)) :=
    Real.log_nonneg ((one_le_div h1msub).mpr (by linarith))
  have hsum_ge : 1 / 2 ≤ Real.log (1 / eps) + Real.log (1 / (1 - lam)) := by
    have hlog2 := half_le_log_two
    rcases hsmall with heps_half | hlam_half
    · linarith [Real.log_le_log two_pos ((le_div_iff₀ heps).mpr (by linarith : 2 * eps ≤ 1))]
    · linarith [Real.log_le_log two_pos
        ((le_div_iff₀ h1msub).mpr (by linarith : 2 * (1 - lam) ≤ 1))]
  have hmax_le : max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) ≤
      2 * (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := max_le (by linarith) (by linarith)
  refine ⟨continuousFixpointAlg_isCubeLpApproxFixpoint hp heps hf,
    fun hd0 ↦ by subst hd0; exact continuousFixpointAlg_queries_zero p eps lam f, ?_⟩
  calc (queryCount f (continuousFixpointAlg d p eps lam) : ℝ)
      ≤ 256 * (d : ℝ) ^ 2 * max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) :=
        continuousFixpointAlg_queries_le d p heps hlam0 hlam1 f
    _ ≤ 256 * (d : ℝ) ^ 2 * (2 * (Real.log (1 / eps) + Real.log (1 / (1 - lam)))) := by gcongr
    _ = 512 * (d : ℝ) ^ 2 * (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by ring

/-- Necessity of `eps ≤ 1` in `exists_continuousFixpointAlg_query_bound_of_small`: without
`eps ≤ 1`, at `d = 5, p = 1, eps = 2, lam = 1 / 2`, `log(1/2) + log 2 = 0` while every correct
oracle algorithm makes at least `1` query on some `1/2`-contraction. -/
theorem not_exists_continuousFixpointAlg_query_bound_of_small_without_eps_le_one :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (p : ℝ≥0∞) (_ : 1 ≤ p) (eps lam : ℝ)
        (_ : 0 < eps) (_ : 0 ≤ lam) (_ : lam < 1),
        (eps ≤ 1 / 2 ∨ 1 / 2 ≤ lam) →
        ∃ alg : Cslib.OracleComp (fun _ : unitCube d ↦ unitCube d) (unitCube d),
          ∀ f : unitCube d → unitCube d, IsCubeLpContraction p lam f →
            IsCubeLpApproxFixpoint p eps f (evalDet f alg) ∧
              (queryCount f alg : ℝ) ≤
                C * (d : ℝ) ^ 2 * (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by
  rintro ⟨C, _, hbound⟩
  obtain ⟨alg, halg⟩ := hbound 5 1 le_rfl 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr le_rfl)
  have hlog0 : Real.log (1 / (2 : ℝ)) + Real.log (1 / (1 - (1 / 2 : ℝ))) = 0 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div_one_div, one_div, Real.log_inv]; ring
  have hq0 : ∀ f : unitCube 5 → unitCube 5, IsCubeLpContraction 1 (1 / 2) f →
      queryCount f alg = 0 := fun f hf ↦ by
    have hle := (halg f hf).2; rw [hlog0, mul_zero] at hle
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
  let zf : unitCube 5 → unitCube 5 := fun _ ↦ ⟨0, zero_mem_unitCube 5⟩
  have hzf : IsCubeLpContraction 1 (1 / 2) zf :=
    isCubeLpContraction_iff.mpr ⟨by norm_num, by norm_num, fun _ _ ↦ by
      rw [sub_self, lpNorm_zero]; exact mul_nonneg (by norm_num) (lpNorm_nonneg 1 _)⟩
  let x₀ : unitCube 5 := evalDet zf alg
  let y₀ : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 fun i : Fin 5 ↦ if x₀.1.ofLp i ≤ 1 / 2 then (1 : ℝ) else 0
  let fconst : unitCube 5 → unitCube 5 := fun _ ↦ ⟨y₀, mem_unitCube_iff.mpr fun i ↦ by
    dsimp only [y₀]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩⟩
  have hfconst : IsCubeLpContraction 1 (1 / 2) fconst :=
    isCubeLpContraction_iff.mpr ⟨by norm_num, by norm_num, fun _ _ ↦ by
      rw [sub_self, lpNorm_zero]; exact mul_nonneg (by norm_num) (lpNorm_nonneg 1 _)⟩
  have happrox := (halg fconst hfconst).1
  rw [isCubeLpApproxFixpoint_iff,
    ← evalDet_eq_of_queryCount_eq_zero (oracle₂ := fconst) (hq0 zf hzf)] at happrox
  have hsum : (5 : ℝ) / 2 ≤ lpNorm 1 (x₀.1 - (fconst x₀).1) := by
    rw [lpNorm_one_eq_sum_abs]
    have hterm : ∀ i : Fin 5, (1 : ℝ) / 2 ≤ |(x₀.1 - (fconst x₀).1).ofLp i| := fun i ↦ by
      have hxi := mem_unitCube_iff.mp x₀.2 i
      change (1 : ℝ) / 2 ≤ |x₀.1.ofLp i - y₀.ofLp i|; dsimp only [y₀]
      split_ifs with hle
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [sub_zero, abs_of_nonneg hxi.1]; linarith
    calc (5 : ℝ) / 2 = ∑ _i : Fin 5, (1 : ℝ) / 2 := by norm_num
      _ ≤ ∑ i : Fin 5, |(x₀.1 - (fconst x₀).1).ofLp i| := Finset.sum_le_sum fun i _ ↦ hterm i
  linarith

end MainTheorems

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

/-- Explicit coupled non-constant contraction map on `unitCube 2`:
`coupledWitnessMap (x₀, x₁) = (1 / 4 + x₁ / 4, 1 / 3 + x₀ / 4)`. -/
def coupledWitnessMap (x : unitCube 2) : unitCube 2 :=
  ⟨WithLp.toLp 2 ![1 / 4 + x.1.ofLp 1 / 4, 1 / 3 + x.1.ofLp 0 / 4], by
    rw [mem_unitCube_iff]; intro i
    have h0 := mem_unitCube_iff.mp x.2 0; have h1 := mem_unitCube_iff.mp x.2 1
    fin_cases i
    · exact ⟨by change 0 ≤ 1 / 4 + x.1.ofLp 1 / 4; linarith [h1.1],
        by change 1 / 4 + x.1.ofLp 1 / 4 ≤ 1; linarith [h1.2]⟩
    · exact ⟨by change 0 ≤ 1 / 3 + x.1.ofLp 0 / 4; linarith [h0.1],
        by change 1 / 3 + x.1.ofLp 0 / 4 ≤ 1; linarith [h0.2]⟩⟩

lemma coupledWitnessMap_def (x : unitCube 2) :
    (coupledWitnessMap x).1 =
      WithLp.toLp 2 ![1 / 4 + x.1.ofLp 1 / 4, 1 / 3 + x.1.ofLp 0 / 4] := by rfl

private lemma coupledWitnessMap_isCubeLpContraction {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsCubeLpContraction p (1 / 2) coupledWitnessMap := by
  rw [isCubeLpContraction_iff]
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  have hsub : ∀ i : Fin 2, ((coupledWitnessMap x).1 - (coupledWitnessMap y).1).ofLp i =
      (1 / 4 : ℝ) * (x.1 - y.1).ofLp (Equiv.swap 0 1 i) := fun i ↦ by
    fin_cases i
    · change (1 / 4 + x.1.ofLp 1 / 4) - (1 / 4 + y.1.ofLp 1 / 4) =
        (1 / 4 : ℝ) * (x.1 - y.1).ofLp (Equiv.swap (0 : Fin 2) 1 0)
      rw [Equiv.swap_apply_left]; change _ = (1 / 4 : ℝ) * (x.1.ofLp 1 - y.1.ofLp 1); ring
    · change (1 / 3 + x.1.ofLp 0 / 4) - (1 / 3 + y.1.ofLp 0 / 4) =
        (1 / 4 : ℝ) * (x.1 - y.1).ofLp (Equiv.swap (0 : Fin 2) 1 1)
      rw [Equiv.swap_apply_right]; change _ = (1 / 4 : ℝ) * (x.1.ofLp 0 - y.1.ofLp 0); ring
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [lpNorm_top_eq_sup' (by norm_num), lpNorm_top_eq_sup' (by norm_num)]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [hsub i, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hle := Finset.le_sup' (fun j : Fin 2 ↦ |(x.1 - y.1).ofLp j|)
      (Finset.mem_univ (Equiv.swap 0 1 i))
    have hnn : 0 ≤ |(x.1 - y.1).ofLp (Equiv.swap 0 1 i)| := abs_nonneg _
    calc (1 / 4 : ℝ) * |(x.1 - y.1).ofLp (Equiv.swap 0 1 i)|
        ≤ (1 / 2 : ℝ) * |(x.1 - y.1).ofLp (Equiv.swap 0 1 i)| := by linarith
      _ ≤ (1 / 2 : ℝ) * Finset.univ.sup' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
            (fun j : Fin 2 ↦ |(x.1 - y.1).ofLp j|) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    have hpow_le : lpNorm p ((coupledWitnessMap x).1 - (coupledWitnessMap y).1) ^ p.toReal ≤
        ((1 / 2 : ℝ) * lpNorm p (x.1 - y.1)) ^ p.toReal := by
      rw [lpNorm_rpow_eq_sum hp hp_top, Real.mul_rpow (by norm_num) (lpNorm_nonneg p _),
        lpNorm_rpow_eq_sum hp hp_top]
      have hsum_eq : ∑ i : Fin 2, |((coupledWitnessMap x).1 - (coupledWitnessMap y).1).ofLp i| ^
          p.toReal = (1 / 4 : ℝ) ^ p.toReal * ∑ j : Fin 2, |(x.1 - y.1).ofLp j| ^ p.toReal := by
        calc ∑ i : Fin 2, |((coupledWitnessMap x).1 - (coupledWitnessMap y).1).ofLp i| ^ p.toReal
            = ∑ i : Fin 2, (1 / 4 : ℝ) ^ p.toReal *
                |(x.1 - y.1).ofLp (Equiv.swap 0 1 i)| ^ p.toReal := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hsub i, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
                Real.mul_rpow (by norm_num) (abs_nonneg _)]
          _ = (1 / 4 : ℝ) ^ p.toReal * ∑ j : Fin 2, |(x.1 - y.1).ofLp j| ^ p.toReal := by
              rw [← Finset.mul_sum]; congr 1
              exact Equiv.sum_comp (Equiv.swap 0 1) (fun j ↦ |(x.1 - y.1).ofLp j| ^ p.toReal)
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by norm_num) (by norm_num) hp_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    exact (Real.rpow_le_rpow_iff (lpNorm_nonneg p _)
      (mul_nonneg (by norm_num) (lpNorm_nonneg p _)) hp_pos).mp hpow_le

/-- Intended-domain joint non-vacuity witness for `continuousFixpointAlg` and
`exists_continuousFixpointAlg_query_bound`:
`coupledWitnessMap` on `unitCube 2` is non-constant and coupled, satisfies both
`IsCubeLpContraction 3 (1 / 2)` and `IsCubeLpContraction ⊤ (1 / 2)`, and running
`continuousFixpointAlg 2 p (1 / 4) (1 / 2)` returns `(1 / 4)`-approximate fixpoints within the
query bound. -/
theorem continuousFixpoint_intended_domain_witness :
    let f := coupledWitnessMap
    let z0 : unitCube 2 := ⟨0, zero_mem_unitCube 2⟩
    let z1 : unitCube 2 := ⟨WithLp.toLp 2 ![1, 0], by
      rw [mem_unitCube_iff]; intro i; fin_cases i <;> simp⟩
    let z2 : unitCube 2 := ⟨WithLp.toLp 2 ![0, 1], by
      rw [mem_unitCube_iff]; intro i; fin_cases i <;> simp⟩
    f z0 ≠ f z1 ∧ f z0 ≠ f z2 ∧
      IsCubeLpContraction 3 (1 / 2) f ∧
      IsCubeLpContraction ⊤ (1 / 2) f ∧
      IsCubeLpApproxFixpoint 3 (1 / 4) f (evalDet f (continuousFixpointAlg 2 3 (1 / 4) (1 / 2))) ∧
      (queryCount f (continuousFixpointAlg 2 3 (1 / 4) (1 / 2)) : ℝ) ≤
        256 * (2 : ℝ) ^ 2 * (Real.log (1 / (1 / 4 : ℝ)) + Real.log (1 / (1 - (1 / 2 : ℝ)))) ∧
      IsCubeLpApproxFixpoint ⊤ (1 / 4) f (evalDet f (continuousFixpointAlg 2 ⊤ (1 / 4) (1 / 2))) ∧
      (queryCount f (continuousFixpointAlg 2 ⊤ (1 / 4) (1 / 2)) : ℝ) ≤
        256 * (2 : ℝ) ^ 2 * (Real.log (1 / (1 / 4 : ℝ)) + Real.log (1 / (1 - (1 / 2 : ℝ)))) := by
  intro f z0 z1 z2
  have hf3 : IsCubeLpContraction 3 (1 / 2) f :=
    coupledWitnessMap_isCubeLpContraction (by norm_num : (1 : ℝ≥0∞) ≤ 3)
  have hfTop : IsCubeLpContraction ⊤ (1 / 2) f := coupledWitnessMap_isCubeLpContraction le_top
  have hne1 : f z0 ≠ f z1 := fun heq ↦ by
    have hcoord := congrArg (fun u : unitCube 2 ↦ u.1.ofLp 1) heq
    change (1 / 3 + (0 : ℝ) / 4 : ℝ) = 1 / 3 + (1 : ℝ) / 4 at hcoord
    norm_num at hcoord
  have hne2 : f z0 ≠ f z2 := fun heq ↦ by
    have hcoord := congrArg (fun u : unitCube 2 ↦ u.1.ofLp 0) heq
    change (1 / 4 + (0 : ℝ) / 4 : ℝ) = 1 / 4 + (1 : ℝ) / 4 at hcoord
    norm_num at hcoord
  have hmax_le : max 1 (Real.log (1 / (1 / 4 : ℝ)) + Real.log (1 / (1 - (1 / 2 : ℝ)))) ≤
      Real.log (1 / (1 / 4 : ℝ)) + Real.log (1 / (1 - (1 / 2 : ℝ))) := by
    have hlog2 := half_le_log_two
    rw [show (1 / (1 / 4 : ℝ)) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat,
      show 1 / (1 - (1 / 2 : ℝ)) = 2 by norm_num]
    exact max_le (by linarith) le_rfl
  exact ⟨hne1, hne2, hf3, hfTop,
    continuousFixpointAlg_isCubeLpApproxFixpoint (by norm_num) (by norm_num) hf3,
    (continuousFixpointAlg_queries_le 2 3 (by norm_num) (by norm_num) (by norm_num) f).trans
      (mul_le_mul_of_nonneg_left hmax_le (by positivity)),
    continuousFixpointAlg_isCubeLpApproxFixpoint le_top (by norm_num) hfTop,
    (continuousFixpointAlg_queries_le 2 ⊤ (by norm_num) (by norm_num) (by norm_num) f).trans
      (mul_le_mul_of_nonneg_left hmax_le (by positivity))⟩

end NonVacuity

end Papers.arxiv_2503_16089
