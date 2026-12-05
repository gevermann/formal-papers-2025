module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Continuous Functions by a Modified Meyer-König and
   Zeller-Type Operator", arXiv:2506.14392, https://arxiv.org/abs/2506.14392. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14392.Defs
public import Papers.arxiv_2506_14392.Transform
public import Papers.arxiv_2506_14392.BaskakovBasis
public import Papers.arxiv_2506_14392.MKZBasic
public import Papers.arxiv_2506_14392.MKZSobolev
public import Papers.arxiv_2506_14392.MKZOperators

/-!
# Section 5 and Direct Inequality (Theorem 1.1)

Proves the auxiliary bounds on `\lambda(n)` and `\theta(n)`, the operator norm bound
`\|\widetilde{M}_n\| \le \sqrt{6}` (Lemma 5.1, eqs. (5.1)–(5.3)), the telescoping representation
eq. (5.5) and Jackson-type inequality `\|\widetilde{M}_n f - f\| \le n^{-2} \|\widetilde{D}^2 f\|`
(Lemma 5.2), and the direct approximation theorem `\|\widetilde{M}_n f - f\| \le
(\sqrt{6} + 1) K(f, 1/n^2)` (Theorem 1.1) of Gadjev, Parvanov, and Uluchev (`arXiv:2506.14392`).
-/

namespace Papers.arxiv_2506_14392

public section

open Filter MeasureTheory Topology

/-! ### 1. Auxiliary Bounds for `\lambda(n)` and `\theta(n)` -/

private theorem hasSum_telescope_inv_pow {p : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c) {n : ℕ}
    (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => c / (((k + n : ℕ) : ℝ) ^ p) - c / (((k + n + 1 : ℕ) : ℝ) ^ p))
      (c / ((n : ℝ) ^ p)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ m : ℕ,
        ∑ k ∈ Finset.range m,
          (c / (((k + n : ℕ) : ℝ) ^ p) - c / (((k + n + 1 : ℕ) : ℝ) ^ p)) =
        c / ((n : ℝ) ^ p) - c / (((m + n : ℕ) : ℝ) ^ p) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hpow : Tendsto (fun m : ℕ => (((m + n : ℕ) : ℝ) ^ p)) atTop atTop := by
      have hlin : Tendsto (fun m : ℕ => ((m + n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n)
      exact (tendsto_pow_atTop (by omega : p ≠ 0)).comp hlin
    have htend : Tendsto (fun m : ℕ => c / (((m + n : ℕ) : ℝ) ^ p)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow
    have hsub := (tendsto_const_nhds (x := c / ((n : ℝ) ^ p))).sub htend
    rw [sub_zero] at hsub
    exact hsub.congr fun m => (hsum m).symm
  · intro k
    rw [sub_nonneg]
    have hpos : (0 : ℝ) < (((k + n : ℕ) : ℝ) ^ p) := by
      have : (0 : ℝ) < ((k + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    refine div_le_div_of_nonneg_left hc hpos ?_
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) p

/-- Summability of the tail series defining `\lambda(n)` for `n ≥ 1`. -/
theorem summable_lambdaSeq {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℕ => (1 : ℝ) / (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1) ^ 2)) := by
  have hdom := hasSum_telescope_inv_pow (p := 1) le_rfl (c := (n : ℝ)⁻¹) (by positivity) hn
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom.summable
  have hkn : (0 : ℝ) < ((k + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn1 : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 1 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have htele : (n : ℝ)⁻¹ / (((k + n : ℕ) : ℝ) ^ 1) - (n : ℝ)⁻¹ / (((k + n + 1 : ℕ) : ℝ) ^ 1) =
      1 / ((n : ℝ) * ((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1)) := by
    push_cast; field_simp [hn_pos.ne', hkn.ne', hkn1.ne']; ring
  rw [htele]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hle : (n : ℝ) ≤ ((k + n : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod : (n : ℝ) * (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1)) ≤
      (((k + n : ℕ) : ℝ) + 1) * (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hle (by positivity)
  linarith

/-- Upper bound `\lambda(n) ≤ 1 / n^2` for `n ≥ 1` (used in Lemma 5.2 and Theorem 1.2). -/
theorem lambdaSeq_le_inv_sq {n : ℕ} (hn : 1 ≤ n) :
    lambdaSeq n ≤ 1 / (n : ℝ) ^ 2 := by
  have hdom := hasSum_telescope_inv_pow (p := 1) le_rfl (c := (n : ℝ)⁻¹) (by positivity) hn
  rw [lambdaSeq_def]
  have hle : (∑' k : ℕ, (1 : ℝ) / (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1) ^ 2)) ≤
      ∑' k : ℕ, ((n : ℝ)⁻¹ / (((k + n : ℕ) : ℝ) ^ 1) -
        (n : ℝ)⁻¹ / (((k + n + 1 : ℕ) : ℝ) ^ 1)) := by
    refine (summable_lambdaSeq hn).tsum_le_tsum (fun k => ?_) hdom.summable
    have hkn : (0 : ℝ) < ((k + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkn1 : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have htele : (n : ℝ)⁻¹ / (((k + n : ℕ) : ℝ) ^ 1) - (n : ℝ)⁻¹ / (((k + n + 1 : ℕ) : ℝ) ^ 1) =
        1 / ((n : ℝ) * ((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1)) := by
      push_cast; field_simp [hn_pos.ne', hkn.ne', hkn1.ne']; ring
    rw [htele]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hle' : (n : ℝ) ≤ ((k + n : ℕ) : ℝ) + 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hprod : (n : ℝ) * (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1)) ≤
        (((k + n : ℕ) : ℝ) + 1) * (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hle' (by positivity)
    linarith
  rw [hdom.tsum_eq] at hle
  have hsq : (n : ℝ)⁻¹ / ((n : ℝ) ^ 1) = 1 / (n : ℝ) ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  rwa [hsq] at hle

/-- Lower bound `1 / (3 n^2) ≤ \lambda(n)` for `n ≥ 1` (used in Theorem 1.2). -/
theorem inv_three_mul_sq_le_lambdaSeq {n : ℕ} (hn : 1 ≤ n) :
    1 / (3 * (n : ℝ) ^ 2) ≤ lambdaSeq n := by
  have hlow := hasSum_telescope_inv_pow (p := 2) (by omega) (c := (1 / 3 : ℝ)) (by norm_num) hn
  rw [lambdaSeq_def]
  have hle : (∑' k : ℕ, ((1 / 3 : ℝ) / (((k + n : ℕ) : ℝ) ^ 2) -
        (1 / 3 : ℝ) / (((k + n + 1 : ℕ) : ℝ) ^ 2))) ≤
      ∑' k : ℕ, (1 : ℝ) / (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1) ^ 2) := by
    refine hlow.summable.tsum_le_tsum (fun k => ?_) (summable_lambdaSeq hn)
    have hkn : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + n by omega)
    have hkn_pos : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by linarith
    have hkn1 : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 1 := by linarith
    have hdiff : (1 / 3 : ℝ) / (((k + n : ℕ) : ℝ) ^ 2) -
        (1 / 3 : ℝ) / (((k + n + 1 : ℕ) : ℝ) ^ 2) =
        (2 * ((k + n : ℕ) : ℝ) + 1) /
          (3 * ((k + n : ℕ) : ℝ) ^ 2 * (((k + n : ℕ) : ℝ) + 1) ^ 2) := by
      push_cast; field_simp [hkn_pos.ne', hkn1.ne']; ring
    have hrhs : (1 : ℝ) / (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1) ^ 2) =
        (3 * ((k + n : ℕ) : ℝ)) /
          (3 * ((k + n : ℕ) : ℝ) ^ 2 * (((k + n : ℕ) : ℝ) + 1) ^ 2) := by
      field_simp [hkn_pos.ne', hkn1.ne']
    rw [hdiff, hrhs]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [hlow.tsum_eq] at hle
  have hval : (1 / 3 : ℝ) / (n : ℝ) ^ 2 = 1 / (3 * (n : ℝ) ^ 2) := by ring
  rwa [hval] at hle

/-- Summability of the tail series defining `\theta(n)` for `n ≥ 1`. -/
theorem summable_thetaSeq {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℕ => (1 : ℝ) / (((k + n : ℕ) : ℝ) ^ 2 * (((k + n : ℕ) : ℝ) + 1) ^ 2)) := by
  have hdom := hasSum_telescope_inv_pow (p := 3) (by omega) (c := (1 / 3 : ℝ)) (by norm_num) hn
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom.summable
  have hkn : (0 : ℝ) < ((k + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn1 : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 1 := by linarith
  have htele : (1 / 3 : ℝ) / (((k + n : ℕ) : ℝ) ^ 3) -
      (1 / 3 : ℝ) / (((k + n + 1 : ℕ) : ℝ) ^ 3) =
      (3 * ((k + n : ℕ) : ℝ) ^ 2 + 3 * ((k + n : ℕ) : ℝ) + 1) /
        (3 * ((k + n : ℕ) : ℝ) ^ 3 * (((k + n : ℕ) : ℝ) + 1) ^ 3) := by
    push_cast; field_simp [hkn.ne', hkn1.ne']; ring
  have hlhs : (1 : ℝ) / (((k + n : ℕ) : ℝ) ^ 2 * (((k + n : ℕ) : ℝ) + 1) ^ 2) =
      (3 * ((k + n : ℕ) : ℝ) ^ 2 + 3 * ((k + n : ℕ) : ℝ)) /
        (3 * ((k + n : ℕ) : ℝ) ^ 3 * (((k + n : ℕ) : ℝ) + 1) ^ 3) := by
    field_simp [hkn.ne', hkn1.ne']
  rw [htele, hlhs]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Upper bound `\theta(n) ≤ 4 / (9 n^3)` for `n ≥ 1` (used in Theorem 1.2). -/
theorem thetaSeq_le {n : ℕ} (hn : 1 ≤ n) :
    thetaSeq n ≤ 4 / (9 * (n : ℝ) ^ 3) := by
  have hdom := hasSum_telescope_inv_pow (p := 3) (by omega) (c := (1 / 3 : ℝ)) (by norm_num) hn
  rw [thetaSeq_def]
  have hle : (∑' k : ℕ, (1 : ℝ) / (((k + n : ℕ) : ℝ) ^ 2 * (((k + n : ℕ) : ℝ) + 1) ^ 2)) ≤
      ∑' k : ℕ, ((1 / 3 : ℝ) / (((k + n : ℕ) : ℝ) ^ 3) -
        (1 / 3 : ℝ) / (((k + n + 1 : ℕ) : ℝ) ^ 3)) := by
    refine (summable_thetaSeq hn).tsum_le_tsum (fun k => ?_) hdom.summable
    have hkn : (0 : ℝ) < ((k + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkn1 : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 1 := by linarith
    have htele : (1 / 3 : ℝ) / (((k + n : ℕ) : ℝ) ^ 3) -
        (1 / 3 : ℝ) / (((k + n + 1 : ℕ) : ℝ) ^ 3) =
        (3 * ((k + n : ℕ) : ℝ) ^ 2 + 3 * ((k + n : ℕ) : ℝ) + 1) /
          (3 * ((k + n : ℕ) : ℝ) ^ 3 * (((k + n : ℕ) : ℝ) + 1) ^ 3) := by
      push_cast; field_simp [hkn.ne', hkn1.ne']; ring
    have hlhs : (1 : ℝ) / (((k + n : ℕ) : ℝ) ^ 2 * (((k + n : ℕ) : ℝ) + 1) ^ 2) =
        (3 * ((k + n : ℕ) : ℝ) ^ 2 + 3 * ((k + n : ℕ) : ℝ)) /
          (3 * ((k + n : ℕ) : ℝ) ^ 3 * (((k + n : ℕ) : ℝ) + 1) ^ 3) := by
      field_simp [hkn.ne', hkn1.ne']
    rw [htele, hlhs]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [hdom.tsum_eq] at hle
  have h39 : (1 / 3 : ℝ) / (n : ℝ) ^ 3 ≤ 4 / (9 * (n : ℝ) ^ 3) := by
    have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    rw [div_div]
    have h1 : (1 : ℝ) / (3 * (n : ℝ) ^ 3) = 3 / (9 * (n : ℝ) ^ 3) := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact hle.trans h39

/-! ### 2. Lemma 5.1: Operator Norm Estimate `\|\widetilde{M}_n\| \le \sqrt{6}` -/

/-- Coefficient estimate `|v_{n,k}(\mathcal{T}^{-1} f)| ≤ ((n + k) / n) ‖f‖` for `f ∈ C[0, 1)`. -/
theorem abs_baskakovGSCoeff_transformTInv_le {n k : ℕ} (hn : 1 ≤ n) (f : CB01) :
    |baskakovGSCoeff n k (transformTInv (extendIco f))| ≤
      (((n : ℝ) + (k : ℝ)) / (n : ℝ)) * ‖f‖ := by
  rw [baskakovGSCoeff_transformTInv hn, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + (k : ℝ)) / (n : ℝ))]
  exact mul_le_mul_of_nonneg_left
    (abs_mkzDurrmeyerCoeff_le_of_bdd hn (intervalIntegrable_extendIco f)
      (fun t _ => abs_extendIco_le f t))
    (by positivity)

/-- Weighted Baskakov bound eq. (5.2)–(5.3): for `n ≥ 2`, `f ∈ C[0, 1)`, and `x ≥ 0`,
`|w(x) \widetilde{V}_n(\mathcal{T}^{-1} f, x)| ≤ \sqrt{6} ‖f‖`. -/
theorem abs_weightW_mul_modBaskakovGSOp_le {n : ℕ} (hn : 2 ≤ n) (f : CB01) {x : ℝ}
    (hx : 0 ≤ x) :
    |weightW x * modBaskakovGSOp n (transformTInv (extendIco f)) x| ≤ Real.sqrt 6 * ‖f‖ := by
  have hn1 : 1 ≤ n := by omega
  have hw_nn : 0 ≤ weightW x := by rw [weightW_apply]; positivity
  have hsum_dom : Summable (fun k : ℕ =>
      ‖f‖ * ((((n : ℝ) + k) / (n : ℝ)) * |modBaskakovBasis n k x|)) :=
    (summable_abs_modBaskakovBasis hn1 hx).mul_left ‖f‖
  have hsum_abs : Summable (fun k : ℕ =>
      |baskakovGSCoeff n k (transformTInv (extendIco f)) * modBaskakovBasis n k x|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hsum_dom
    rw [abs_mul]
    calc |baskakovGSCoeff n k (transformTInv (extendIco f))| * |modBaskakovBasis n k x|
        ≤ ((((n : ℝ) + k) / (n : ℝ)) * ‖f‖) * |modBaskakovBasis n k x| :=
          mul_le_mul_of_nonneg_right (abs_baskakovGSCoeff_transformTInv_le hn1 f) (abs_nonneg _)
      _ = ‖f‖ * ((((n : ℝ) + k) / (n : ℝ)) * |modBaskakovBasis n k x|) := by ring
  have hsum_norm : Summable (fun k : ℕ =>
      ‖baskakovGSCoeff n k (transformTInv (extendIco f)) * modBaskakovBasis n k x‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  rw [abs_mul, abs_of_nonneg hw_nn, modBaskakovGSOp_def]
  calc weightW x * |∑' k : ℕ,
          baskakovGSCoeff n k (transformTInv (extendIco f)) * modBaskakovBasis n k x|
      ≤ weightW x * ∑' k : ℕ,
          |baskakovGSCoeff n k (transformTInv (extendIco f)) * modBaskakovBasis n k x| :=
        mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm) hw_nn
    _ ≤ weightW x * ∑' k : ℕ,
          ‖f‖ * ((((n : ℝ) + k) / (n : ℝ)) * |modBaskakovBasis n k x|) := by
        refine mul_le_mul_of_nonneg_left (hsum_abs.tsum_le_tsum (fun k => ?_) hsum_dom) hw_nn
        rw [abs_mul]
        calc |baskakovGSCoeff n k (transformTInv (extendIco f))| * |modBaskakovBasis n k x|
            ≤ ((((n : ℝ) + k) / (n : ℝ)) * ‖f‖) * |modBaskakovBasis n k x| :=
              mul_le_mul_of_nonneg_right
                (abs_baskakovGSCoeff_transformTInv_le hn1 f) (abs_nonneg _)
          _ = ‖f‖ * ((((n : ℝ) + k) / (n : ℝ)) * |modBaskakovBasis n k x|) := by ring
    _ = (weightW x * ∑' k : ℕ, (((n : ℝ) + k) / (n : ℝ)) * |modBaskakovBasis n k x|) * ‖f‖ := by
        rw [tsum_mul_left]; ring
    _ ≤ Real.sqrt 6 * ‖f‖ :=
        mul_le_mul_of_nonneg_right (weightW_mul_tsum_abs_modBaskakovBasis_le hn hx) (norm_nonneg f)

/-- Lemma 5.1 (pointwise): `|\widetilde{M}_n(f, x)| ≤ \sqrt{6} ‖f‖` for `n ≥ 2`, `f ∈ C[0, 1)`,
and `x ∈ [0, 1)`. -/
theorem abs_modMKZGSOp_le {n : ℕ} (hn : 2 ≤ n) (f : CB01) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |modMKZGSOp n (extendIco f) x| ≤ Real.sqrt 6 * ‖f‖ := by
  have hn1 : 1 ≤ n := by omega
  rw [modMKZGSOp_eq_transformT_modBaskakovGSOp hn1 (extendIco f) hx,
    transformT_eq_weightW_mul hx.2.ne]
  exact abs_weightW_mul_modBaskakovGSOp_le hn f (sigmaMap_mem_Ici hx)

/-- Lemma 5.1, eq. (5.1) (norm bound): `‖\widetilde{M}_n f‖ ≤ \sqrt{6} ‖f‖` for `n ≥ 2` and
`f ∈ C[0, 1)`. -/
theorem norm_modMKZGSCLM_apply_le {n : ℕ} (hn : 2 ≤ n) (f : CB01) :
    ‖modMKZGSCLM n (by omega) f‖ ≤ Real.sqrt 6 * ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  rw [Real.norm_eq_abs, modMKZGSCLM_apply]
  exact abs_modMKZGSOp_le hn f x.2

/-- Lemma 5.1, eq. (5.1) (operator norm): `‖\widetilde{M}_n‖ ≤ \sqrt{6}` for `n ≥ 2`. -/
theorem norm_modMKZGSCLM_le {n : ℕ} (hn : 2 ≤ n) :
    ‖modMKZGSCLM n (by omega)‖ ≤ Real.sqrt 6 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_modMKZGSCLM_apply_le hn)

/-! ### 3. Telescoping Identity (5.5) and Lemma 5.2 (Jackson-Type Inequality) -/

/-- One-step difference identity for Lemma 5.2:
`\widetilde{M}_k f - \widetilde{M}_{k+1} f = -(1 / (k (k + 1)^2)) \widetilde{D} M_k \widetilde{D} f`
for `k ≥ 1`, `f ∈ W^2_0(\varphi)[0, 1)`, and `x ∈ [0, 1)`. -/
theorem modMKZGSOp_sub_succ {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : InW2PhiZero f) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    modMKZGSOp k f x - modMKZGSOp (k + 1) f x =
      -(1 / ((k : ℝ) * ((k : ℝ) + 1) ^ 2)) * wD (mkzGSOp k (wD f)) x := by
  have hfp := ((inW2PhiZero_iff f).mp hf).1
  have hf_int := w2Phi_intervalIntegrable hfp
  have hwD_int := intervalIntegrable_of_memLp_top_Ico ((inW2Phi_iff f).mp hfp).2.2.2
  have h1 := modMKZGSOp_eq_mkzGSOp_sub_wD hk hf_int hx
  have h2 := modMKZGSOp_eq_mkzGSOp_sub_wD (by omega : 1 ≤ k + 1) hf_int hx
  have h3 := mkzGSOp_sub_succ_of_integrable hk hf_int hx
  have h4 := wD_mkzGSOp_eq hf hk hx
  have h5 := wD_mkzGSOp_eq hf (by omega : 1 ≤ k + 1) hx
  have h6 := mkzGSOp_sub_succ_of_integrable hk hwD_int hx
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [h1, h2]
  have hstep1 : mkzGSOp k f x - (k : ℝ)⁻¹ * wD (mkzGSOp k f) x -
      (mkzGSOp (k + 1) f x - ((k + 1 : ℕ) : ℝ)⁻¹ * wD (mkzGSOp (k + 1) f) x) =
      (mkzGSOp k f x - mkzGSOp (k + 1) f x) - (k : ℝ)⁻¹ * wD (mkzGSOp k f) x +
      ((k + 1 : ℕ) : ℝ)⁻¹ * wD (mkzGSOp (k + 1) f) x := by ring
  rw [hstep1, h3]
  have hstep2 : (1 / ((k : ℝ) * ((k : ℝ) + 1))) * wD (mkzGSOp k f) x -
      (k : ℝ)⁻¹ * wD (mkzGSOp k f) x + ((k + 1 : ℕ) : ℝ)⁻¹ * wD (mkzGSOp (k + 1) f) x =
      -((k : ℝ) + 1)⁻¹ * (wD (mkzGSOp k f) x - wD (mkzGSOp (k + 1) f) x) := by
    push_cast; field_simp [hk0, hk1]; ring
  rw [hstep2, h4, h5, h6]
  field_simp [hk0, hk1]

/-- Telescoping series identity eq. (5.5): for `n ≥ 1`, `f ∈ W^2_0(\varphi)[0, 1)` with
`\widetilde{D} f ∈ W^2(\varphi)[0, 1)`, and `x ∈ [0, 1)`,
`\widetilde{M}_n(f, x) - f(x) = -\sum_{k=n}^∞ (1 / (k (k + 1)^2)) M_k(\widetilde{D}^2 f, x)`. -/
theorem modMKZGSOp_sub_eq_neg_tsum {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : InW2PhiZero f)
    (hwd : InW2Phi (wD f)) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    modMKZGSOp n f x - f x =
      -∑' j : ℕ, (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        mkzGSOp (j + n) (wD (wD f)) x := by
  have hfp := ((inW2PhiZero_iff f).mp hf).1
  have hterm_eq : ∀ j : ℕ,
      wD (mkzGSOp (j + n) (wD f)) x = mkzGSOp (j + n) (wD (wD f)) x := fun j =>
    wD_mkzGSOp_eq_of_inW2Phi hwd (by omega) hx
  have hterm_bdd : ∀ j : ℕ,
      |mkzGSOp (j + n) (wD (wD f)) x| ≤ essSupIco (wD (wD f)) := fun j => by
    rw [← hterm_eq j]; exact abs_wD_mkzGSOp_le hwd (by omega) hx
  have hsum_dom : Summable (fun j : ℕ =>
      (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) * essSupIco (wD (wD f))) :=
    (summable_lambdaSeq hn).mul_right _
  have hsum : Summable (fun j : ℕ =>
      (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        mkzGSOp (j + n) (wD (wD f)) x) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ =>
      (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) * essSupIco (wD (wD f)))
      hsum_dom fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hterm_bdd j) (by positivity)
  have hpart : ∀ m : ℕ,
      -∑ j ∈ Finset.range m,
        (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
          mkzGSOp (j + n) (wD (wD f)) x =
      modMKZGSOp n f x - modMKZGSOp (m + n) f x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, neg_add, ih]
      have hstep := modMKZGSOp_sub_succ (k := m + n) (by omega) hf hx
      rw [hterm_eq m] at hstep
      have hmn : m + n + 1 = m + 1 + n := by omega
      rw [hmn] at hstep
      linarith
  have ht1 : Tendsto (fun m : ℕ =>
      -∑ j ∈ Finset.range m,
        (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
          mkzGSOp (j + n) (wD (wD f)) x) atTop
      (𝓝 (-∑' j : ℕ, (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        mkzGSOp (j + n) (wD (wD f)) x)) :=
    hsum.hasSum.tendsto_sum_nat.neg
  have ht2 : Tendsto (fun m : ℕ => modMKZGSOp n f x - modMKZGSOp (m + n) f x) atTop
      (𝓝 (modMKZGSOp n f x - f x)) := by
    have hdiff : Tendsto (fun m : ℕ => modMKZGSOp (m + n) f x - f x) atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun m : ℕ => (2 / ((m + n : ℕ) : ℝ)) * essSupIco (wD f)) ?_ ?_
      · filter_upwards with m
        rw [Real.norm_eq_abs]
        exact abs_modMKZGSOp_sub_le hfp (by omega) hx
      · have hlin : Tendsto (fun m : ℕ => ((m + n : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n)
        simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hlin).mul_const
          (essSupIco (wD f))
    have hlim : Tendsto (fun m : ℕ => modMKZGSOp (m + n) f x) atTop (𝓝 (f x)) := by
      simpa using hdiff.add_const (f x)
    exact tendsto_const_nhds.sub hlim
  exact tendsto_nhds_unique ht2 (ht1.congr hpart)

/-- Lemma 5.2 (pointwise): For `n ≥ 1`, `f ∈ W^2_0(\varphi)[0, 1)`, `\widetilde{D} f ∈
W^2(\varphi)[0, 1)`, and `x ∈ [0, 1)`,
`|\widetilde{M}_n(f, x) - f(x)| ≤ (1 / n^2) ‖\widetilde{D}^2 f‖_{L_∞[0, 1)}`. -/
theorem abs_modMKZGSOp_sub_le_inv_sq {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : InW2PhiZero f)
    (hwd : InW2Phi (wD f)) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |modMKZGSOp n f x - f x| ≤ (1 / (n : ℝ) ^ 2) * essSupIco (wD (wD f)) := by
  rw [modMKZGSOp_sub_eq_neg_tsum hn hf hwd hx, abs_neg]
  have hterm_bdd : ∀ j : ℕ,
      |mkzGSOp (j + n) (wD (wD f)) x| ≤ essSupIco (wD (wD f)) := fun j => by
    rw [← wD_mkzGSOp_eq_of_inW2Phi hwd (by omega) hx]
    exact abs_wD_mkzGSOp_le hwd (by omega) hx
  have hsum_dom : Summable (fun j : ℕ =>
      (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) * essSupIco (wD (wD f))) :=
    (summable_lambdaSeq hn).mul_right _
  have hsum_abs : Summable (fun j : ℕ =>
      |(1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        mkzGSOp (j + n) (wD (wD f)) x|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hsum_dom
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hterm_bdd j) (by positivity)
  have hsum_norm : Summable (fun j : ℕ =>
      ‖(1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        mkzGSOp (j + n) (wD (wD f)) x‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  calc |∑' j : ℕ, (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
          mkzGSOp (j + n) (wD (wD f)) x|
      ≤ ∑' j : ℕ, |(1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
          mkzGSOp (j + n) (wD (wD f)) x| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℕ, (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
          essSupIco (wD (wD f)) :=
        hsum_abs.tsum_le_tsum (fun j => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hterm_bdd j) (by positivity)) hsum_dom
    _ = lambdaSeq n * essSupIco (wD (wD f)) := by rw [tsum_mul_right, lambdaSeq_def]
    _ ≤ (1 / (n : ℝ) ^ 2) * essSupIco (wD (wD f)) :=
        mul_le_mul_of_nonneg_right (lambdaSeq_le_inv_sq hn) (essSupIco_nonneg _)

/-- Lemma 5.2 (uniform norm): `‖\widetilde{M}_n f - f‖_{[0, 1)} ≤ (1 / n^2) ‖\widetilde{D}^2 f‖`
for `n ≥ 1`, `f ∈ W^2_0(\varphi)[0, 1)`, and `\widetilde{D} f ∈ W^2(\varphi)[0, 1)`. -/
theorem supNormIco_modMKZGSOp_sub_le {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : InW2PhiZero f)
    (hwd : InW2Phi (wD f)) :
    supNormIco (fun x => modMKZGSOp n f x - f x) ≤ (1 / (n : ℝ) ^ 2) * essSupIco (wD (wD f)) := by
  rw [supNormIco_def]
  exact ciSup_le fun x => abs_modMKZGSOp_sub_le_inv_sq hn hf hwd x.2

/-- Lemma 5.2 (`CB01` form): `‖\widetilde{M}_n g - g‖ ≤ (1 / n^2) ‖\widetilde{D}^2 g‖` for
`n ≥ 1`, `g ∈ C[0, 1)` with `g ∈ W^2_0(\varphi)[0, 1)` and `\widetilde{D} g ∈
W^2(\varphi)[0, 1)`. -/
theorem norm_modMKZGSCLM_sub_le {n : ℕ} (hn : 1 ≤ n) (g : CB01)
    (hg : InW2PhiZero (extendIco g)) (hg_wd : InW2Phi (wD (extendIco g))) :
    ‖modMKZGSCLM n hn g - g‖ ≤ (1 / (n : ℝ) ^ 2) * essSupIco (wD (wD (extendIco g))) := by
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg (by positivity) (essSupIco_nonneg _))).mpr fun x => ?_
  change ‖modMKZGSCLM n hn g x - g x‖ ≤ _
  rw [Real.norm_eq_abs, modMKZGSCLM_apply, ← extendIco_of_mem g x.2]
  exact abs_modMKZGSOp_sub_le_inv_sq hn hg hg_wd x.2

/-! ### 4. K-Functional Properties and Theorem 1.1 (Direct Inequality) -/

private theorem inW2PhiZero_zero_bcf : InW2PhiZero (extendIco (0 : CB01)) := by
  have hzero : extendIco (0 : CB01) = fun _ : ℝ => (0 : ℝ) := by
    ext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · rw [extendIco_of_mem _ hx]; rfl
    · rw [extendIco_of_not_mem _ hx]
  have hwD0 : wD (fun _ : ℝ => (0 : ℝ)) = fun _ : ℝ => (0 : ℝ) := by
    ext x; simp [wD_apply]
  rw [hzero]
  refine (inW2PhiZero_iff _).mpr ⟨(inW2Phi_iff _).mpr ⟨continuousOn_const, ?_, ?_, ?_⟩, ?_⟩
  · rw [locallyAbsolutelyContinuousOn_iff]
    intro a b _ _
    exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · rw [locallyAbsolutelyContinuousOn_iff]
    intro a b _ _
    have hd : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by ext x; simp
    rw [hd]
    exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · rw [hwD0]; exact MemLp.zero
  · rw [hwD0]; exact tendsto_const_nhds

private theorem inW2Phi_wD_zero_bcf : InW2Phi (wD (extendIco (0 : CB01))) := by
  have hzero : extendIco (0 : CB01) = fun _ : ℝ => (0 : ℝ) := by
    ext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · rw [extendIco_of_mem _ hx]; rfl
    · rw [extendIco_of_not_mem _ hx]
  have hwD0 : wD (extendIco (0 : CB01)) = fun _ : ℝ => (0 : ℝ) := by
    rw [hzero]; ext x; simp [wD_apply]
  rw [hwD0]
  have h0 := (inW2PhiZero_iff _).mp inW2PhiZero_zero_bcf
  rw [hzero] at h0
  exact h0.1

/-- The K-functional set is bounded below by `0` for `t ≥ 0`. -/
theorem kFunctional_bddBelow (f : CB01) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow { r : ℝ | ∃ g : CB01,
      InW2PhiZero (extendIco g) ∧ InW2Phi (wD (extendIco g)) ∧
      r = ‖f - g‖ + t * essSupIco (wD (wD (extendIco g))) } := by
  refine ⟨0, ?_⟩
  rintro r ⟨g, _, _, rfl⟩
  have h1 : 0 ≤ ‖f - g‖ := norm_nonneg _
  have h2 : 0 ≤ t * essSupIco (wD (wD (extendIco g))) :=
    mul_nonneg ht (essSupIco_nonneg _)
  linarith

/-- Nonnegativity `0 ≤ K(f, t)` for `f ∈ C[0, 1)` and `t ≥ 0`. -/
theorem kFunctional_nonneg (f : CB01) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kFunctional f t := by
  rw [kFunctional_def]
  refine le_csInf ⟨‖f - 0‖ + t * essSupIco (wD (wD (extendIco (0 : CB01)))),
      0, inW2PhiZero_zero_bcf, inW2Phi_wD_zero_bcf, rfl⟩ ?_
  rintro r ⟨g, _, _, rfl⟩
  have h1 : 0 ≤ ‖f - g‖ := norm_nonneg _
  have h2 : 0 ≤ t * essSupIco (wD (wD (extendIco g))) :=
    mul_nonneg ht (essSupIco_nonneg _)
  linarith

/-- Upper bound `K(f, t) ≤ ‖f - g‖ + t ‖\widetilde{D}^2 g‖` for any admissible `g ∈ C[0, 1)`. -/
theorem kFunctional_le (f g : CB01) {t : ℝ} (ht : 0 ≤ t)
    (hg : InW2PhiZero (extendIco g)) (hg_wd : InW2Phi (wD (extendIco g))) :
    kFunctional f t ≤ ‖f - g‖ + t * essSupIco (wD (wD (extendIco g))) := by
  rw [kFunctional_def]
  exact csInf_le (kFunctional_bddBelow f ht) ⟨g, hg, hg_wd, rfl⟩

/-- Equivalence of `kFunctional f t` with the infimum over all functions `g : ℝ → ℝ` satisfying
`g ∈ W^2_0(\varphi)[0, 1)`, `\widetilde{D} g ∈ W^2(\varphi)[0, 1)`, and `‖f - g‖_{[0, 1)} < ∞`
(eq. (1.6)). -/
theorem kFunctional_eq_sInf_general (f : CB01) (t : ℝ) :
    kFunctional f t =
      sInf { r : ℝ | ∃ g : ℝ → ℝ,
        InW2PhiZero g ∧ InW2Phi (wD g) ∧
        BddAbove (Set.range fun x : Set.Ico (0 : ℝ) 1 => |extendIco f x.1 - g x.1|) ∧
        r = supNormIco (fun x => extendIco f x - g x) + t * essSupIco (wD (wD g)) } := by
  rw [kFunctional_def]
  refine congrArg sInf (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨g, hg, hg_wd, rfl⟩
    refine ⟨extendIco g, hg, hg_wd, ⟨‖f - g‖, ?_⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rw [← extendIco_sub]
      exact abs_extendIco_le (f - g) x.1
    · have hnorm : ‖f - g‖ = supNormIco (fun x => extendIco f x - extendIco g x) := by
        rw [← supNormIco_extendIco (f - g), supNormIco_def, supNormIco_def]
        congr 1; ext x; rw [extendIco_sub]
      rw [hnorm]
  · rintro ⟨g, hg, hg_wd, ⟨M, hM⟩, rfl⟩
    have hg_raw := ((inW2PhiZero_iff g).mp hg).1
    have hg_cont : ContinuousOn g (Set.Ico (0 : ℝ) 1) := (inW2Phi_iff g).mp hg_raw |>.1
    have hg_bdd : ∀ x ∈ Set.Ico (0 : ℝ) 1, |g x| ≤ M + ‖f‖ := fun x hx => by
      have h1 : |extendIco f x - g x| ≤ M := hM ⟨⟨x, hx⟩, rfl⟩
      have h2 : |extendIco f x| ≤ ‖f‖ := abs_extendIco_le f x
      have h3 : |g x| ≤ |extendIco f x| + |extendIco f x - g x| := by
        have := abs_sub (extendIco f x) (extendIco f x - g x)
        simpa [sub_sub_cancel] using this
      linarith
    let gb : CB01 := BoundedContinuousFunction.mkOfBound
      ⟨fun x : Set.Ico (0 : ℝ) 1 => g x.1, continuousOn_iff_continuous_domRestrict.mp hg_cont⟩
      (2 * (M + ‖f‖)) (fun x y => by
        rw [Real.dist_eq]
        calc |g x.1 - g y.1| ≤ |g x.1| + |g y.1| := abs_sub _ _
          _ ≤ (M + ‖f‖) + (M + ‖f‖) := add_le_add (hg_bdd x.1 x.2) (hg_bdd y.1 y.2)
          _ = 2 * (M + ‖f‖) := by ring)
    have hcongr : ∀ x ∈ Set.Ico (0 : ℝ) 1, extendIco gb x = g x := fun x hx => by
      rw [extendIco_of_mem gb hx]; rfl
    have hgb_w20 : InW2PhiZero (extendIco gb) :=
      inW2PhiZero_congr_Ico (fun x hx => (hcongr x hx).symm) hg
    have hwD_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, wD (extendIco gb) x = wD g x := fun x hx => by
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · simp [wD_apply, phiWeight_apply]
      · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
        have hev : extendIco gb =ᶠ[𝓝 x] g := by
          filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
          exact hcongr t (Set.Ioo_subset_Ico_self ht)
        rw [wD_apply, wD_apply, Filter.EventuallyEq.deriv_eq (by
          filter_upwards [hev.eventuallyEq_nhds] with t ht; exact ht.deriv_eq)]
    have hwD_deriv_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (wD (extendIco gb)) x = deriv (wD g) x := fun x hx =>
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact hwD_eq t (Set.Ioo_subset_Ico_self ht))
    have hwD2_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        wD (wD (extendIco gb)) x = wD (wD g) x := fun x hx => by
      rw [wD_apply, wD_apply, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht; exact hwD_deriv_eq t ht)]
    have hwd_raw := (inW2Phi_iff (wD g)).mp hg_wd
    have hgb_wd : InW2Phi (wD (extendIco gb)) := by
      refine (inW2Phi_iff _).mpr ⟨hwd_raw.1.congr (fun x hx => hwD_eq x hx), ?_, ?_, ?_⟩
      · rw [locallyAbsolutelyContinuousOn_iff]
        intro a b hab hsub
        exact (locallyAbsolutelyContinuousOn_iff.mp hwd_raw.2.1 hab hsub).congr fun x hx => by
          rw [Set.uIcc_of_le hab] at hx
          exact (hwD_eq x (Set.Ioo_subset_Ico_self (hsub hx))).symm
      · rw [locallyAbsolutelyContinuousOn_iff]
        intro a b hab hsub
        exact (locallyAbsolutelyContinuousOn_iff.mp hwd_raw.2.2.1 hab hsub).congr fun x hx => by
          rw [Set.uIcc_of_le hab] at hx
          exact (hwD_deriv_eq x (hsub hx)).symm
      · refine hwd_raw.2.2.2.ae_eq ?_
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (hwD2_eq x hx).symm
    have hnorm : ‖f - gb‖ = supNormIco (fun x => extendIco f x - g x) := by
      rw [← supNormIco_extendIco (f - gb), supNormIco_def, supNormIco_def]
      congr 1; ext x; rw [extendIco_sub, hcongr x.1 x.2]
    have hess : essSupIco (wD (wD (extendIco gb))) = essSupIco (wD (wD g)) := by
      rw [essSupIco_def, essSupIco_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hwD2_eq x hx
    exact ⟨gb, hgb_w20, hgb_wd, by rw [hnorm, hess]⟩

/-- Theorem 1.1 (Direct Inequality): If `n ≥ 2` and `f ∈ C[0, 1)`, then
`‖\widetilde{M}_n f - f‖ ≤ (\sqrt{6} + 1) K(f, 1 / n^2)`. -/
theorem theorem_1_1 {n : ℕ} (hn : 2 ≤ n) (f : CB01) :
    ‖modMKZGSCLM n (by omega) f - f‖ ≤ (Real.sqrt 6 + 1) * kFunctional f (1 / (n : ℝ) ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  have hc_pos : 0 < Real.sqrt 6 + 1 := by positivity
  rw [kFunctional_def]
  have hne : ({ r : ℝ | ∃ g : CB01,
      InW2PhiZero (extendIco g) ∧ InW2Phi (wD (extendIco g)) ∧
      r = ‖f - g‖ + (1 / (n : ℝ) ^ 2) * essSupIco (wD (wD (extendIco g))) }).Nonempty :=
    ⟨‖f - 0‖ + (1 / (n : ℝ) ^ 2) * essSupIco (wD (wD (extendIco (0 : CB01)))),
      0, inW2PhiZero_zero_bcf, inW2Phi_wD_zero_bcf, rfl⟩
  rw [← div_le_iff₀' hc_pos]
  refine le_csInf hne ?_
  rintro r ⟨g, hg, hg_wd, rfl⟩
  rw [div_le_iff₀' hc_pos]
  have hsplit : modMKZGSCLM n hn1 f - f =
      modMKZGSCLM n hn1 (f - g) + (modMKZGSCLM n hn1 g - g) + (g - f) := by
    rw [map_sub]; abel
  have h1 : ‖modMKZGSCLM n hn1 (f - g)‖ ≤ Real.sqrt 6 * ‖f - g‖ :=
    norm_modMKZGSCLM_apply_le hn (f - g)
  have h2 : ‖modMKZGSCLM n hn1 g - g‖ ≤ (1 / (n : ℝ) ^ 2) * essSupIco (wD (wD (extendIco g))) :=
    norm_modMKZGSCLM_sub_le hn1 g hg hg_wd
  have h3 : ‖g - f‖ = ‖f - g‖ := norm_sub_rev g f
  have htri : ‖modMKZGSCLM n hn1 f - f‖ ≤
      ‖modMKZGSCLM n hn1 (f - g)‖ + ‖modMKZGSCLM n hn1 g - g‖ + ‖g - f‖ := by
    rw [hsplit]
    linarith [norm_add_le (modMKZGSCLM n hn1 (f - g) + (modMKZGSCLM n hn1 g - g)) (g - f),
      norm_add_le (modMKZGSCLM n hn1 (f - g)) (modMKZGSCLM n hn1 g - g)]
  have hnn_wd : 0 ≤ (1 / (n : ℝ) ^ 2) * essSupIco (wD (wD (extendIco g))) := by
    exact mul_nonneg (by positivity) (essSupIco_nonneg _)
  have hsqrt_nn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  nlinarith

end

end Papers.arxiv_2506_14392
