module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22943.Curves

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Smooth Equivalence Obstruction for Higher-Order Cusps

Formalization of the smooth equivalence obstruction for cusps of order `(n, n + 1)` with `n ≥ 4`
from Section 1, Example 1 of Alexey Remizov, *A Note on the Legendre Transformation*
(`arXiv:2512.22943v3`, `Legendre.tex`, lines 112–114), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22943.not_smooth_equiv_cuspOrder_ge_four`: for every `n ≥ 4`, the curve
  `(t^n, t^(n + 1) + t^(n + 3))` has a cusp of order `n` at `0` yet is not smoothly equivalent to
  the normal form `(τ^n, τ^(n + 1))`.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`, Section 1, Example 1, lines 112–114): failure of smooth
  equivalence to `(τ^n, τ^(n + 1))` for cusps of order `n ≥ 4`.

## Formalization Notes

None in Section 1.
-/

public section

noncomputable section

open Filter Topology
open scoped Asymptotics

namespace Papers.arxiv_2512_22943

private lemma norm_fin2_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma eq_zero_of_mul_pow_isLittleO {c : ℝ} {k : ℕ}
    (ho : (fun t : ℝ ↦ c * t ^ k) =o[𝓝 0] (fun t : ℝ ↦ t ^ k)) : c = 0 := by
  by_contra hne
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (ho.bound (half_pos (abs_pos.mpr hne)))
  have hs := hr (y := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow] at hs
  have hpow : 0 < |r / 2| ^ k := pow_pos (abs_pos.mpr (half_pos hr_pos).ne') k
  nlinarith [abs_pos.mpr hne]

private lemma contDiffAt_two_sub_fderiv_isBigO {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) :
    (fun p ↦ f p - f 0 - fderiv ℝ f 0 p) =O[𝓝 0] (fun p ↦ ‖p‖ ^ 2) := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right (m := 1) (by norm_num)
  let M : ℝ := ‖fderiv ℝ (fderiv ℝ f) 0‖ + 1
  have hM : 0 ≤ M := by positivity
  have hev : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      DifferentiableAt ℝ f q ∧ DifferentiableAt ℝ (fderiv ℝ f) q ∧
        ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ M :=
    ((hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)).and
      (((hf1.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by simp)).and
        (((hf1.fderiv_right (m := 0) (by norm_num)).continuousAt.norm.tendsto.eventually
          (Iio_mem_nhds (lt_add_one ‖fderiv ℝ (fderiv ℝ f) 0‖))).mono fun _ h ↦ h.le))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hr_pos] with p hp
  have hp_lt : ‖p‖ < r := by simpa [dist_zero_right] using hp
  have hball_sub : ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖p‖, dist q 0 < r :=
    fun q hq ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hq
      rw [dist_zero_right]; exact hq.trans_lt hp_lt
  have hfd_bound : ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖p‖,
      ‖fderiv ℝ f q - fderiv ℝ f 0‖ ≤ M * ‖p‖ := fun q hq ↦ by
    have hle := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2))
        ‖p‖).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hr (hball_sub x hx)).2.1) (fun x hx ↦ (hr (hball_sub x hx)).2.2)
      (Metric.mem_closedBall_self (norm_nonneg p)) hq
    rw [sub_zero] at hle; rw [Metric.mem_closedBall, dist_zero_right] at hq
    exact hle.trans (mul_le_mul_of_nonneg_left hq hM)
  have hmain := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      ‖p‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx ↦ (hr (hball_sub x hx)).1) hfd_bound
    (Metric.mem_closedBall_self (norm_nonneg p))
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
  rw [sub_zero] at hmain
  calc ‖f p - f 0 - fderiv ℝ f 0 p‖ ≤ M * ‖p‖ * ‖p‖ := hmain
    _ = M * ‖‖p‖ ^ 2‖ := by rw [Real.norm_of_nonneg (sq_nonneg _), sq]; ring

private lemma poly_isLittleO_pow_eq_zero {d₀ d₁ d₂ : ℝ} {k : ℕ}
    (ho : (fun t : ℝ ↦ d₀ * t ^ k + d₁ * t ^ (k + 1) + d₂ * t ^ (k + 2)) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ (k + 2))) : d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 := by
  have hk1 : (fun t : ℝ ↦ d₁ * t ^ (k + 1)) =o[𝓝 0] (fun t ↦ t ^ k) :=
    (Asymptotics.isLittleO_pow_pow (by omega : k < k + 1)).const_mul_left d₁
  have hk2 : (fun t : ℝ ↦ d₂ * t ^ (k + 2)) =o[𝓝 0] (fun t ↦ t ^ k) :=
    (Asymptotics.isLittleO_pow_pow (by omega : k < k + 2)).const_mul_left d₂
  have hd0 : d₀ = 0 := eq_zero_of_mul_pow_isLittleO (by
    simpa using ((ho.trans (Asymptotics.isLittleO_pow_pow (by omega : k < k + 2))).sub hk2).sub hk1)
  simp only [hd0, zero_mul, zero_add] at ho
  have hk2' : (fun t : ℝ ↦ d₂ * t ^ (k + 2)) =o[𝓝 0] (fun t ↦ t ^ (k + 1)) :=
    (Asymptotics.isLittleO_pow_pow (by omega : k + 1 < k + 2)).const_mul_left d₂
  have hd1 : d₁ = 0 := eq_zero_of_mul_pow_isLittleO (by
    simpa using (ho.trans (Asymptotics.isLittleO_pow_pow (by omega : k + 1 < k + 2))).sub hk2')
  simp only [hd1, zero_mul, zero_add] at ho
  exact ⟨hd0, hd1, eq_zero_of_mul_pow_isLittleO ho⟩

private lemma pow_sub_taylor_isLittleO {τ : ℝ → ℝ} (hτ : ContDiffAt ℝ 3 τ 0) (hτ0 : τ 0 = 0) :
    let P : ℝ → ℝ := fun t ↦ deriv τ 0 * t + (iteratedDeriv 2 τ 0 / 2) * t ^ 2 +
      (iteratedDeriv 3 τ 0 / 6) * t ^ 3
    ∀ m : ℕ, 1 ≤ m → (fun t ↦ τ t ^ m - P t ^ m) =o[𝓝 0] (fun t ↦ t ^ (m + 2)) := by
  intro P m hm
  obtain ⟨u, hu, hτu⟩ := hτ.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hu
  have htay := taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr_pos) (hτu.mono hr)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hr_pos)] at htay
  have hP_eq : ∀ t : ℝ, taylorWithinEval τ 3 (Metric.ball 0 r) 0 t = P t := fun t ↦ by
    rw [taylor_within_apply]
    have hid : ∀ k ≤ 3, iteratedDerivWithin k τ (Metric.ball 0 r) 0 = iteratedDeriv k τ 0 :=
      fun k hk ↦ iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hτ.of_le (by exact_mod_cast hk)) (Metric.mem_ball_self hr_pos)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      sub_zero, smul_eq_mul, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      hid 0 (by decide), iteratedDeriv_zero, hτ0, Nat.factorial_one, pow_one,
      hid 1 (by decide), iteratedDeriv_one, hid 2 (by decide), hid 3 (by decide)]
    norm_num [Nat.factorial]; ring
  have hdiff_o : (fun t ↦ τ t - P t) =o[𝓝 0] (fun t ↦ t ^ 3) :=
    htay.congr' (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [hP_eq t])
      (Filter.Eventually.of_forall fun t ↦ by simp)
  have hP_O : P =O[𝓝 0] (fun t : ℝ ↦ t) :=
    (((Asymptotics.isBigO_refl (fun t : ℝ ↦ t) _).const_mul_left (deriv τ 0)).add
      ((Asymptotics.isLittleO_pow_id (by decide : 1 < 2)).const_mul_left _).isBigO).add
      ((Asymptotics.isLittleO_pow_id (by decide : 1 < 3)).const_mul_left _).isBigO
  have hτ_O : τ =O[𝓝 0] (fun t : ℝ ↦ t) := by
    simpa using (hdiff_o.trans (Asymptotics.isLittleO_pow_id (by decide : 1 < 3))).isBigO.add hP_O
  have hsum_O : (fun t ↦ ∑ j ∈ Finset.range m, τ t ^ j * P t ^ (m - 1 - j)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (m - 1)) := by
    refine Asymptotics.IsBigO.fun_sum fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    exact ((hτ_O.pow j).mul (hP_O.pow (m - 1 - j))).congr' (g₂ := fun t : ℝ ↦ t ^ (m - 1))
      (EventuallyEq.refl (𝓝 (0 : ℝ)) (fun t : ℝ ↦ τ t ^ j * P t ^ (m - 1 - j)))
      (Filter.Eventually.of_forall fun t : ℝ ↦ by
        dsimp only; rw [← pow_add, show j + (m - 1 - j) = m - 1 by omega])
  have hsub_pow : ∀ (x y : ℝ) (m : ℕ),
      x ^ m - y ^ m = (x - y) * ∑ j ∈ Finset.range m, x ^ j * y ^ (m - 1 - j) := by
    intro x y m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
      have hshift : ∑ j ∈ Finset.range m, x ^ j * y ^ (m - j) =
          y * ∑ j ∈ Finset.range m, x ^ j * y ^ (m - 1 - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < m := Finset.mem_range.mp hj
        rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ']; ring
      rw [hshift, ← mul_assoc, mul_comm (x - y) y, mul_assoc, ← ih]; ring
  refine (hdiff_o.mul_isBigO hsum_O).congr'
    (Filter.Eventually.of_forall fun t ↦ (hsub_pow (τ t) (P t) m).symm)
    (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [← pow_add, show 3 + (m - 1) = m + 2 by omega])

private lemma taylor_pow_expand_three {c₁ c₂ c₃ : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (fun t : ℝ ↦ (c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) ^ m -
        (c₁ ^ m * t ^ m + (m : ℝ) * c₁ ^ (m - 1) * c₂ * t ^ (m + 1) +
          ((m : ℝ) * c₁ ^ (m - 1) * c₃ +
            (Nat.choose m 2 : ℝ) * c₁ ^ (m - 2) * c₂ ^ 2) * t ^ (m + 2))) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ (m + 2)) := by
  let Q : ℝ → ℝ := fun t ↦ c₂ + c₃ * t
  have hQ_O : Q =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (|c₂| + |c₃|) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht1 : |t| ≤ 1 := (by simpa [Real.dist_eq] using ht : |t| < 1).le
    rw [Real.norm_eq_abs, norm_one, mul_one]
    calc |c₂ + c₃ * t| ≤ |c₂| + |c₃| * |t| := by simpa [abs_mul] using abs_add_le c₂ (c₃ * t)
      _ ≤ |c₂| + |c₃| * 1 := by gcongr
      _ = |c₂| + |c₃| := by simp only [mul_one]
  have htail_o : (fun t : ℝ ↦ ∑ k ∈ Finset.Ico 3 (m + 1),
      c₁ ^ (m - k) * (t * Q t) ^ k * Nat.choose m k) =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    refine Asymptotics.IsLittleO.fun_sum fun k hk ↦ ?_
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    have htQ_k : (fun t : ℝ ↦ (t * Q t) ^ k) =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) :=
      ((Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by omega : 2 < k)).mul_isBigO
        (by simpa using hQ_O.pow k : (fun t : ℝ ↦ Q t ^ k) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)))).congr'
        (Filter.Eventually.of_forall fun t ↦ (mul_pow t (Q t) k).symm)
        (Filter.Eventually.of_forall fun t ↦ mul_one _)
    simpa only [mul_assoc, mul_comm (c₁ ^ (m - k)), mul_left_comm] using
      (htQ_k.const_mul_left (c₁ ^ (m - k) * Nat.choose m k))
  have hrem2_o : (fun t : ℝ ↦ (Nat.choose m 2 : ℝ) * c₁ ^ (m - 2) *
      (2 * c₂ * c₃ * t ^ 3 + c₃ ^ 2 * t ^ 4)) =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) :=
    (((Asymptotics.isLittleO_pow_pow (by decide : 2 < 3)).const_mul_left _).add
      ((Asymptotics.isLittleO_pow_pow (by decide : 2 < 4)).const_mul_left _)).const_mul_left _
  refine ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ m) (𝓝 0)).mul_isLittleO
    (htail_o.add hrem2_o)).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    (Filter.Eventually.of_forall fun t ↦ (pow_add t m 2).symm)
  dsimp only
  rw [show c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 = t * (t * Q t + c₁) by dsimp [Q]; ring, mul_pow,
    add_pow]
  have hsdiff : Finset.range (m + 1) \ Finset.range 3 = Finset.Ico 3 (m + 1) := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
    constructor <;> intro h <;> omega
  have hsplit : ∑ k ∈ Finset.range (m + 1), (t * Q t) ^ k * c₁ ^ (m - k) * Nat.choose m k =
      c₁ ^ m + (m : ℝ) * c₁ ^ (m - 1) * (t * Q t) +
        (Nat.choose m 2 : ℝ) * c₁ ^ (m - 2) * (t * Q t) ^ 2 +
        ∑ k ∈ Finset.Ico 3 (m + 1), c₁ ^ (m - k) * (t * Q t) ^ k * Nat.choose m k := by
    rw [← Finset.sum_sdiff (Finset.range_mono (Nat.succ_le_succ hm)), hsdiff, add_comm]
    congr 1
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.sub_zero, pow_zero, pow_one, Nat.cast_one, zero_add,
        one_mul, mul_one]; ring
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]; dsimp [Q]; ring

/-- For `n ≥ 4`, the curve `(t^n, t^(n+1) + t^(n+3))` has a cusp of order `n` at `0`, yet is not
smoothly equivalent to the normal form `(τ^n, τ^(n+1))`. -/
theorem not_smooth_equiv_cuspOrder_ge_four {n : ℕ} (hn : 4 ≤ n) :
    HasCuspOrderAt (planarCurve (· ^ n) (fun t ↦ t ^ (n + 1) + t ^ (n + 3))) n 0 ∧
      ¬ ∃ (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (τ : ℝ → ℝ),
          ContDiffAt ℝ (n + 3) Φ 0 ∧ Φ 0 = 0 ∧
          ContDiffAt ℝ (n + 3) τ 0 ∧ τ 0 = 0 ∧ deriv τ 0 ≠ 0 ∧
          ∀ᶠ t in 𝓝 (0 : ℝ),
            Φ (planarCurve (· ^ n) (fun t ↦ t ^ (n + 1) + t ^ (n + 3)) t) =
              !₂[τ t ^ n, τ t ^ (n + 1)] := by
  set γ := planarCurve (· ^ n) (fun t ↦ t ^ (n + 1) + t ^ (n + 3))
  refine ⟨?_, ?_⟩
  · rw [hasCuspOrderAt_planarCurve_iff]
    refine ⟨1, 1, mul_ne_zero one_ne_zero one_ne_zero, by simp, ?_⟩
    rw [show (fun s : ℝ ↦ (0 + s) ^ (n + 1) + (0 + s) ^ (n + 3) - 1 * s ^ (n + 1)) =
        fun s : ℝ ↦ s ^ (n + 3) from funext fun s ↦ by ring]
    exact Asymptotics.isLittleO_pow_pow (by omega : n + 1 < n + 3)
  · rintro ⟨Φ, τ, hΦ, hΦ0, hτ, hτ0, hτ', hev⟩
    have hΦ2 : ContDiffAt ℝ 2 Φ 0 := hΦ.of_le (by norm_cast; omega)
    have hτ3 : ContDiffAt ℝ 3 τ 0 := hτ.of_le (by norm_cast; omega)
    have hγ_O : γ =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ n) := by
      refine Asymptotics.IsBigO.of_bound 3 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      have ht1 : |t| ≤ 1 := (by simpa [Real.dist_eq] using ht : |t| < 1).le
      have ht_n1 : |t| ^ (n + 1) ≤ |t| ^ n := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) n) ht1
      have ht_n3 : |t| ^ (n + 3) ≤ |t| ^ n := by
        rw [pow_add]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) n)
          (pow_le_one₀ (abs_nonneg t) ht1)
      have habs : |t ^ (n + 1) + t ^ (n + 3)| ≤ 2 * |t| ^ n := by
        calc |t ^ (n + 1) + t ^ (n + 3)| ≤ |t ^ (n + 1)| + |t ^ (n + 3)| := abs_add_le _ _
          _ = |t| ^ (n + 1) + |t| ^ (n + 3) := by simp [abs_pow]
          _ ≤ 2 * |t| ^ n := by linarith
      have hsq : ‖γ t‖ ^ 2 ≤ (3 * |t| ^ n) ^ 2 := by
        rw [norm_fin2_sq]; dsimp [γ]
        rw [planarCurve_apply_zero, planarCurve_apply_one, ← sq_abs (t ^ n),
          ← sq_abs (t ^ (n + 1) + t ^ (n + 3)), abs_pow]
        nlinarith [sq_nonneg (|t| ^ n), abs_nonneg (t ^ (n + 1) + t ^ (n + 3))]
      simpa [Real.norm_eq_abs, abs_pow] using
        show ‖γ t‖ ≤ 3 * |t| ^ n by nlinarith [norm_nonneg (γ t), pow_nonneg (abs_nonneg t) n]
    have hγ2_o : (fun t : ℝ ↦ ‖γ t‖ ^ 2) =o[𝓝 0] (fun t : ℝ ↦ t ^ (n + 3)) :=
      (((hγ_O.norm_left).pow 2).congr' (Filter.Eventually.of_forall fun t ↦ by simp)
        (Filter.Eventually.of_forall fun t ↦ by
          simp only [← pow_mul, mul_comm n 2])).trans_isLittleO
        (Asymptotics.isLittleO_pow_pow (by omega : n + 3 < 2 * n))
    have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h0 : γ 0 = 0 := by ext i; fin_cases i <;> simp [γ, show n ≠ 0 by omega]
      rw [← h0, show γ = fun t : ℝ ↦ (t ^ n) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (t ^ (n + 1) + t ^ (n + 3)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 from funext fun t ↦ by
        ext i; fin_cases i <;> simp [γ, EuclideanSpace.basisFun_apply]]
      exact ((((continuous_pow n).smul continuous_const).add (((continuous_pow (n + 1)).add
        (continuous_pow (n + 3))).smul continuous_const)).continuousAt.tendsto)
    have hΦ_coord : ∀ i : Fin 2, (fun t ↦ Φ (γ t) i -
        (fderiv ℝ (fun x ↦ Φ x i) 0 !₂[1, 0] * t ^ n +
          fderiv ℝ (fun x ↦ Φ x i) 0 !₂[0, 1] * (t ^ (n + 1) + t ^ (n + 3)))) =o[𝓝 0]
        (fun t : ℝ ↦ t ^ (n + 3)) := fun i ↦ by
      have ho := contDiffAt_two_sub_fderiv_isBigO
        ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp 0 hΦ2)
      have h0i : Φ 0 i = 0 := by rw [hΦ0]; simp
      refine ((ho.comp_tendsto hγ_tend).trans_isLittleO hγ2_o).congr'
        (Filter.Eventually.of_forall fun t ↦ ?_) (EventuallyEq.refl _ _)
      have hγs : γ t = t ^ n • !₂[1, 0] + (t ^ (n + 1) + t ^ (n + 3)) • !₂[0, 1] := by
        ext j; fin_cases j <;> simp [γ]
      simp only [Function.comp_def, PiLp.proj_apply, h0i, sub_zero]
      rw [hγs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    let a₀ : ℝ := fderiv ℝ (fun x ↦ Φ x 0) 0 !₂[1, 0]
    let b₀ : ℝ := fderiv ℝ (fun x ↦ Φ x 0) 0 !₂[0, 1]
    let a₁ : ℝ := fderiv ℝ (fun x ↦ Φ x 1) 0 !₂[1, 0]
    let b₁ : ℝ := fderiv ℝ (fun x ↦ Φ x 1) 0 !₂[0, 1]
    let c₁ := deriv τ 0
    let c₂ := iteratedDeriv 2 τ 0 / 2
    let c₃ := iteratedDeriv 3 τ 0 / 6
    let P : ℝ → ℝ := fun t ↦ c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3
    have hτ_pow := pow_sub_taylor_isLittleO hτ3 hτ0
    have hτn1_o : (fun t ↦ τ t ^ (n + 1) - P t ^ (n + 1)) =o[𝓝 0] (fun t ↦ t ^ (n + 3)) := by
      simpa [show (n + 1) + 2 = n + 3 by omega] using hτ_pow (n + 1) (by omega)
    have hτn_o : (fun t ↦ τ t ^ n - P t ^ n) =o[𝓝 0] (fun t ↦ t ^ (n + 2)) := hτ_pow n (by omega)
    have hev1 : (fun t ↦ τ t ^ (n + 1)) =ᶠ[𝓝 0] (fun t ↦ Φ (γ t) 1) :=
      hev.mono fun _ ht ↦
        Eq.symm (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ht)
    have hev0 : (fun t ↦ τ t ^ n) =ᶠ[𝓝 0] (fun t ↦ Φ (γ t) 0) :=
      hev.mono fun _ ht ↦
        Eq.symm (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ht)
    have hP_n1_o : (fun t ↦ P t ^ (n + 1) - (a₁ * t ^ n + b₁ * (t ^ (n + 1) + t ^ (n + 3))))
        =o[𝓝 0] (fun t ↦ t ^ (n + 3)) := by
      have h1 : (fun t ↦ τ t ^ (n + 1) - (a₁ * t ^ n + b₁ * (t ^ (n + 1) + t ^ (n + 3))))
          =o[𝓝 0] (fun t ↦ t ^ (n + 3)) :=
        (hΦ_coord 1).congr' (hev1.mono fun t ht ↦ by dsimp only [a₁, b₁] at ht ⊢; rw [← ht])
          (EventuallyEq.refl _ _)
      refine (h1.sub hτn1_o).congr' (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
        (EventuallyEq.refl _ _)
    have hpoly1 : (fun t : ℝ ↦ (-a₁) * t ^ n + (c₁ ^ (n + 1) - b₁) * t ^ (n + 1) +
        ((n + 1 : ℝ) * c₁ ^ n * c₂) * t ^ (n + 2) +
        (((n + 1 : ℝ) * c₁ ^ n * c₃ + (Nat.choose (n + 1) 2 : ℝ) * c₁ ^ (n - 1) * c₂ ^ 2 -
          b₁) * t ^ (n + 3))) =o[𝓝 0] (fun t : ℝ ↦ t ^ (n + 3)) := by
      refine (hP_n1_o.sub
        (taylor_pow_expand_three (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (m := n + 1) (by omega))).congr'
        (Filter.Eventually.of_forall fun t ↦ ?_) (EventuallyEq.refl _ _)
      simp only [Nat.add_sub_cancel, show (n + 1) + 1 = n + 2 by omega,
        show (n + 1) + 2 = n + 3 by omega, show n + 1 - 2 = n - 1 by omega, Nat.cast_add,
        Nat.cast_one]
      ring
    have hpoly1_n2 : (fun t : ℝ ↦ (-a₁) * t ^ n + (c₁ ^ (n + 1) - b₁) * t ^ (n + 1) +
        ((n + 1 : ℝ) * c₁ ^ n * c₂) * t ^ (n + 2)) =o[𝓝 0] (fun t : ℝ ↦ t ^ (n + 2)) := by
      have ho_sub : (fun t : ℝ ↦ (((n + 1 : ℝ) * c₁ ^ n * c₃ +
          (Nat.choose (n + 1) 2 : ℝ) * c₁ ^ (n - 1) * c₂ ^ 2 - b₁) * t ^ (n + 3))) =o[𝓝 0]
          (fun t : ℝ ↦ t ^ (n + 2)) :=
        (Asymptotics.isLittleO_pow_pow (by omega : n + 2 < n + 3)).const_mul_left _
      simpa using (hpoly1.trans (Asymptotics.isLittleO_pow_pow (by omega : n + 2 < n + 3))).sub
        ho_sub
    obtain ⟨ha1, hb1, hc2_eq⟩ := poly_isLittleO_pow_eq_zero hpoly1_n2
    have hb1_eq : b₁ = c₁ ^ (n + 1) := by linarith
    have hc_kill : ∀ m : ℕ, ∀ x : ℝ, (m : ℝ) ≠ 0 → (m : ℝ) * c₁ ^ (m - 1) * x = 0 → x = 0 :=
      fun m x hm0 hmx ↦ by
        rcases mul_eq_zero.mp hmx with h | h
        · rcases mul_eq_zero.mp h with h' | h'
          · exact absurd h' hm0
          · exact absurd (eq_zero_of_pow_eq_zero h') hτ'
        · exact h
    have hc2_zero : c₂ = 0 := hc_kill (n + 1) c₂ (by positivity) (by simpa using hc2_eq)
    simp only [ha1, hb1_eq, hc2_zero, zero_mul, zero_add, sub_self, mul_zero, add_zero] at hpoly1
    have hc3_eq := eq_zero_of_mul_pow_isLittleO hpoly1
    have hc3_ne : c₃ ≠ 0 := fun hc30 ↦ by
      simp only [hc30, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_sub, neg_eq_zero] at hc3_eq
      exact hτ' (eq_zero_of_pow_eq_zero hc3_eq)
    have hP_n_o : (fun t ↦ P t ^ n - (a₀ * t ^ n + b₀ * t ^ (n + 1))) =o[𝓝 0]
        (fun t : ℝ ↦ t ^ (n + 2)) := by
      have hΦ0_o2 := (hΦ_coord 0).trans (Asymptotics.isLittleO_pow_pow (by omega : n + 2 < n + 3))
      have hb₀_o : (fun t : ℝ ↦ b₀ * t ^ (n + 3)) =o[𝓝 0] (fun t : ℝ ↦ t ^ (n + 2)) :=
        (Asymptotics.isLittleO_pow_pow (by omega : n + 2 < n + 3)).const_mul_left b₀
      have h0 : (fun t ↦ τ t ^ n - (a₀ * t ^ n + b₀ * (t ^ (n + 1) + t ^ (n + 3))))
          =o[𝓝 0] (fun t ↦ t ^ (n + 2)) :=
        hΦ0_o2.congr' (hev0.mono fun t ht ↦ by dsimp only [a₀, b₀] at ht ⊢; rw [← ht])
          (EventuallyEq.refl _ _)
      exact ((h0.sub hτn_o).add hb₀_o).congr' (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; ring) (EventuallyEq.refl _ _)
    have hpoly0 : (fun t : ℝ ↦ (c₁ ^ n - a₀) * t ^ n + (-b₀) * t ^ (n + 1) +
        ((n : ℝ) * c₁ ^ (n - 1) * c₃) * t ^ (n + 2)) =o[𝓝 0] (fun t : ℝ ↦ t ^ (n + 2)) := by
      refine (hP_n_o.sub
        (taylor_pow_expand_three (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (m := n) (by omega))).congr'
        (Filter.Eventually.of_forall fun t ↦ ?_) (EventuallyEq.refl _ _)
      dsimp only [P]; rw [hc2_zero]; ring
    obtain ⟨-, -, hc3_zero⟩ := poly_isLittleO_pow_eq_zero hpoly0
    exact hc3_ne (hc_kill n c₃ (by positivity) hc3_zero)

end Papers.arxiv_2512_22943

end
