module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.PassBandBounds
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lower Envelope $\zeta_\theta(k)$ and Pass-Band Infimum (Corollary 2)

Formalization of the lower envelope $\zeta_\theta(k)$, off-pass-band decay, the repaired pass-band
infimum and $\liminf$ in Corollary 2, tangency of $T_n(\theta, \cdot)$ to $\zeta_\theta$, and the
counterexample $\theta = 1/2$, $k = \arccos(2/5)$ in `main.tex:729-772` of `arXiv:2503.23837v1`
under standard Lean axioms (`main.tex`, Subsection 4.2).
-/

public section
namespace Papers.arxiv_2503_23837
open Filter Topology Polynomial Polynomial.Chebyshev
private lemma abs_cos_sub_cos_le_abs_sub (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one t)
    convex_univ trivial trivial (x := y) (y := x)
  simpa [Real.norm_eq_abs] using h
private lemma abs_sin_sub_sin_le_abs_sub (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Real.hasDerivAt_sin t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one t)
    convex_univ trivial trivial (x := y) (y := x)
  simpa [Real.norm_eq_abs] using h
private lemma abs_eval_U_eq_abs_eval_abs (m : ℕ) (α : ℝ) :
    |(U ℝ (m : ℤ)).eval α| = |(U ℝ (m : ℤ)).eval (|α|)| := by
  rcases le_total 0 α with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0]; have hev := U_eval_neg ℝ m (-α); rw [neg_neg] at hev
    rw [hev, abs_mul, ← Int.cast_abs, Int.abs_negOnePow, Int.cast_one, one_mul]
private lemma abs_eval_U_ge_succ_of_one_le_abs {α : ℝ} (hα : 1 ≤ |α|) (m : ℕ) :
    (m : ℝ) + 1 ≤ |(U ℝ (m : ℤ)).eval α| := by
  suffices hpos : ∀ x : ℝ, 1 ≤ x → (m : ℝ) + 1 ≤ (U ℝ (m : ℤ)).eval x by
    rw [abs_eval_U_eq_abs_eval_abs]; have := hpos |α| hα; rwa [abs_of_nonneg (by linarith)]
  intro x hx
  have hstep : ∀ k : ℕ, 1 ≤ (U ℝ ((k + 1 : ℕ) : ℤ)).eval x - (U ℝ (k : ℤ)).eval x ∧
      1 ≤ (U ℝ (k : ℤ)).eval x := by
    intro k; induction k with
    | zero => simp only [zero_add, Nat.cast_one, U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Nat.cast_zero, U_zero, Polynomial.eval_one]; exact ⟨by linarith, le_rfl⟩
    | succ k ih =>
      have hrec : (U ℝ ((k + 2 : ℕ) : ℤ)).eval x =
          2 * x * (U ℝ ((k + 1 : ℕ) : ℤ)).eval x - (U ℝ (k : ℤ)).eval x := by
        rw [show ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 by omega, U_add_one,
          show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]; simp
      refine ⟨?_, by linarith [ih.1, ih.2]⟩
      rw [show (U ℝ ((k + 2 : ℕ) : ℤ)).eval x - (U ℝ ((k + 1 : ℕ) : ℤ)).eval x =
          (2 * x - 2) * (U ℝ ((k + 1 : ℕ) : ℤ)).eval x +
            ((U ℝ ((k + 1 : ℕ) : ℤ)).eval x - (U ℝ (k : ℤ)).eval x) by rw [hrec]; ring]
      nlinarith [ih.1, ih.2]
  induction m with
  | zero => simp [U_zero]
  | succ k ih => have hst := (hstep k).1; push_cast at hst ⊢; linarith

private lemma exp_growth_U_of_one_lt_abs {α : ℝ} (hα : 1 < |α|) :
    ∃ ρ > 1, ∀ m : ℕ, ρ ^ m ≤ |(U ℝ (m : ℤ)).eval α| := by
  set t : ℝ := min ((|α| - 1) / 2) 1; have ht_pos : 0 < t := lt_min (by linarith) zero_lt_one
  have ht_half : 1 + 2 * t ≤ |α| := by linarith [min_le_left ((|α| - 1) / 2) 1]
  set ρ : ℝ := 1 + t; have hρ_pos : 0 < ρ := by linarith
  have hquad : 1 ≤ 2 * |α| * ρ - ρ ^ 2 := by
    have : 2 * (1 + 2 * t) * ρ - ρ ^ 2 = 1 + 4 * t + 3 * t ^ 2 := by dsimp [ρ]; ring
    nlinarith [sq_nonneg t]
  refine ⟨ρ, by linarith, fun m => ?_⟩; rw [abs_eval_U_eq_abs_eval_abs]
  have hind : ∀ k : ℕ, ρ ^ k ≤ (U ℝ (k : ℤ)).eval (|α|) ∧
      ρ * (U ℝ (k : ℤ)).eval (|α|) ≤ (U ℝ ((k + 1 : ℕ) : ℤ)).eval (|α|) := by
    intro k; induction k with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, U_zero, Polynomial.eval_one, mul_one, zero_add,
        Nat.cast_one, U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      exact ⟨le_rfl, by linarith⟩
    | succ k ih =>
      obtain ⟨hpow_k, hstep_k⟩ := ih
      have hUk1_pos : 0 < (U ℝ ((k + 1 : ℕ) : ℤ)).eval (|α|) :=
        lt_of_lt_of_le (mul_pos hρ_pos (lt_of_lt_of_le (pow_pos hρ_pos k) hpow_k)) hstep_k
      refine ⟨?_, ?_⟩
      · rw [pow_succ']; exact le_trans (mul_le_mul_of_nonneg_left hpow_k (le_of_lt hρ_pos)) hstep_k
      · have hrec : (U ℝ ((k + 2 : ℕ) : ℤ)).eval (|α|) =
            2 * |α| * (U ℝ ((k + 1 : ℕ) : ℤ)).eval (|α|) - (U ℝ (k : ℤ)).eval (|α|) := by
          rw [show ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 by omega, U_add_one,
            show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]; simp
        rw [hrec]
        have h1 : 1 * (U ℝ ((k + 1 : ℕ) : ℤ)).eval (|α|) ≤
            (2 * |α| * ρ - ρ ^ 2) * (U ℝ ((k + 1 : ℕ) : ℤ)).eval (|α|) :=
          mul_le_mul_of_nonneg_right hquad (le_of_lt hUk1_pos)
        exact le_of_mul_le_mul_left (by linarith) hρ_pos
  have hUk_nn : 0 ≤ (U ℝ (m : ℤ)).eval (|α|) := le_trans (pow_nonneg (le_of_lt hρ_pos) m) (hind m).1
  rw [abs_of_nonneg hUk_nn]; exact (hind m).1

/-- The lower envelope $\zeta_\theta(k) = 1 - \frac{(\theta^2 - 1)^2}{(\theta^2 + 1)^2 \sin^2 k}$
of $\{T_n(\theta, k)\}_{n \ge 1}$ on $I_\theta \subset (0, \pi)$ (`main.tex:751, 771`). -/
@[expose] noncomputable def lowerEnvelope (θ k : ℝ) : ℝ :=
  1 - (θ ^ 2 - 1) ^ 2 / ((θ ^ 2 + 1) ^ 2 * (Real.sin k) ^ 2)
theorem lowerEnvelope_def (θ k : ℝ) :
    lowerEnvelope θ k = 1 - (θ ^ 2 - 1) ^ 2 / ((θ ^ 2 + 1) ^ 2 * (Real.sin k) ^ 2) := rfl

private lemma passBand_sin_form {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {k : ℝ} (hk : k ∈ passBand θ) :
    let φ := Real.arccos (((θ ^ 2 + 1) / (2 * θ)) * Real.cos k)
    let s2 := (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)
    0 < Real.sin φ ∧ lowerEnvelope θ k = (1 + s2 / (Real.sin φ) ^ 2)⁻¹ ∧
    ∀ n : ℕ, 1 ≤ n →
      transmissionProb θ k n = (1 + s2 * (Real.sin ((n : ℝ) * φ) / Real.sin φ) ^ 2)⁻¹ := by
  have hk_ioo := passBand_subset_Ioo_zero_pi hθ0 hθ1 hk
  have hsin_k_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk_ioo.1 hk_ioo.2
  set α : ℝ := ((θ ^ 2 + 1) / (2 * θ)) * Real.cos k
  have habs_α : |α| < 1 := by
    dsimp [α]; rw [abs_mul, abs_of_pos (by positivity : 0 < (θ ^ 2 + 1) / (2 * θ))]
    exact (mem_passBand_iff hθ0 hθ1 ⟨le_of_lt hk_ioo.1, le_of_lt hk_ioo.2⟩).mp hk
  set φ : ℝ := Real.arccos α
  have hcosφ : Real.cos φ = α :=
    Real.cos_arccos (le_of_lt (abs_lt.mp habs_α).1) (le_of_lt (abs_lt.mp habs_α).2)
  have hsinφ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi
    (Real.arccos_pos.mpr (abs_lt.mp habs_α).2) (Real.arccos_lt_pi.mpr (abs_lt.mp habs_α).1)
  have hsinφ_sq : (Real.sin φ) ^ 2 = 1 - α ^ 2 := by
    rw [← hcosφ]; linarith [Real.sin_sq_add_cos_sq φ]
  have h1_sub_α2 : 1 - α ^ 2 =
      ((θ ^ 2 + 1) ^ 2 * (Real.sin k) ^ 2 - (θ ^ 2 - 1) ^ 2) / (4 * θ ^ 2) := by
    dsimp [α]; rw [mul_pow, div_pow, show (Real.cos k) ^ 2 = 1 - (Real.sin k) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq k]]; field_simp [ne_of_gt hθ0]; ring
  have hd2 : (θ ^ 2 + 1) ^ 2 * (Real.sin k) ^ 2 - (θ ^ 2 - 1) ^ 2 ≠ 0 := by
    intro h0; have : (Real.sin φ) ^ 2 = 0 := by rw [hsinφ_sq, h1_sub_α2, h0, zero_div]
    linarith [sq_pos_of_pos hsinφ_pos]
  refine ⟨hsinφ_pos, ?_, fun n hn => ?_⟩
  · rw [lowerEnvelope_def, hsinφ_sq, h1_sub_α2,
      div_div_div_cancel_right₀ (by positivity : 4 * θ ^ 2 ≠ 0),
      show (1 - θ ^ 2) ^ 2 = (θ ^ 2 - 1) ^ 2 by ring, one_add_div hd2, inv_div,
      one_sub_div (by positivity : (θ ^ 2 + 1) ^ 2 * (Real.sin k) ^ 2 ≠ 0)]; ring
  · rw [thm3_chebyshev_transmissionProb (ne_of_gt hθ0) k hn,
      show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega,
      show (1 + θ ^ 2) / (2 * θ) * Real.cos k = α by dsimp [α]; ring]
    have hU := U_real_cos (n := ((n - 1 : ℕ) : ℤ)) (θ := φ); rw [hcosφ] at hU
    have harg : ((((n - 1 : ℕ) : ℤ) : ℝ) + 1) * φ = (n : ℝ) * φ := by
      have : (((n - 1 : ℕ) : ℤ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [this]
    rw [show (U ℝ ((n - 1 : ℕ) : ℤ)).eval α = Real.sin ((n : ℝ) * φ) / Real.sin φ by
      rw [eq_div_iff (ne_of_gt hsinφ_pos), hU, harg]]

/-- Sharp lower bound $\zeta_\theta(k) \le T_n(\theta, k)$ for all $n \ge 1$, $\theta \in (0, 1)$,
and $k \in (0, \pi)$ (`main.tex:751, 771`). -/
theorem lowerEnvelope_le_transmissionProb
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    {n : ℕ} (hn : 1 ≤ n) : lowerEnvelope θ k ≤ transmissionProb θ k n := by
  by_cases hband : k ∈ passBand θ
  · obtain ⟨hsinφ_pos, henv, hprob⟩ := passBand_sin_form hθ0 hθ1 hband; rw [henv, hprob n hn]
    apply inv_anti₀ (by positivity)
    have hdiv : (Real.sin ((n : ℝ) * Real.arccos (((θ ^ 2 + 1) / (2 * θ)) * Real.cos k)) /
        Real.sin (Real.arccos (((θ ^ 2 + 1) / (2 * θ)) * Real.cos k))) ^ 2 ≤
        1 / (Real.sin (Real.arccos (((θ ^ 2 + 1) / (2 * θ)) * Real.cos k))) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2))
    rw [mul_one_div] at hmul; linarith
  · have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
    have hα_ge1 : 1 ≤ ((θ ^ 2 + 1) / (2 * θ)) * |Real.cos k| := by
      by_contra hlt; push Not at hlt
      exact hband ((mem_passBand_iff hθ0 hθ1 ⟨le_of_lt hk.1, le_of_lt hk.2⟩).mpr hlt)
    have hsq_ge1 : 1 ≤ (((θ ^ 2 + 1) / (2 * θ)) * |Real.cos k|) ^ 2 := by nlinarith
    rw [mul_pow, sq_abs, show (Real.cos k) ^ 2 = 1 - (Real.sin k) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq k]] at hsq_ge1
    have hle_env : lowerEnvelope θ k ≤ 0 := by
      rw [lowerEnvelope_def, sub_nonpos, le_div_iff₀ (by positivity), div_pow, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < (2 * θ) ^ 2)] at *; nlinarith
    exact le_trans hle_env (le_of_lt (transmissionProb_pos (ne_of_gt hθ0) k n))

/-! ### Corollary 2: Off-pass-band decay, repaired infimum, and $\liminf$ -/

/-- Corollary 2 (off-pass-band case, `main.tex:752, 768`): for $\theta \in (0, 1)$ and
$k \in [0, \pi) \setminus I_\theta$, $\inf_{n \ge 1} T_n(\theta, k) = 0$ and
$\lim_{n \to \infty} T_n(\theta, k) = 0$, decaying exponentially when
$\frac{\theta^2 + 1}{2\theta}|\cos k| > 1$. -/
theorem cor2_off_passBand {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {k : ℝ} (hk : k ∈ Set.Ico 0 Real.pi \ passBand θ) :
    sInf (Set.range fun n : ℕ+ => transmissionProb θ k n) = 0 ∧
    Tendsto (fun n : ℕ => transmissionProb θ k n) atTop (nhds 0) ∧
    (1 < ((θ ^ 2 + 1) / (2 * θ)) * |Real.cos k| →
      ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n → transmissionProb θ k n ≤ C * r ^ n) := by
  have hα_ge1 : 1 ≤ ((θ ^ 2 + 1) / (2 * θ)) * |Real.cos k| := by
    by_contra hlt; push Not at hlt
    exact hk.2 ((mem_passBand_iff hθ0 hθ1 ⟨hk.1.1, le_of_lt hk.1.2⟩).mpr hlt)
  set α : ℝ := (1 + θ ^ 2) / (2 * θ) * Real.cos k
  have habs_α : 1 ≤ |α| := by
    dsimp [α]; rw [abs_mul, abs_of_pos (by positivity : 0 < (1 + θ ^ 2) / (2 * θ))]
    convert hα_ge1 using 2; ring
  set s2 : ℝ := (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)
  have hs2_pos : 0 < s2 := by
    dsimp [s2]; have : (1 - θ ^ 2) ^ 2 > 0 := sq_pos_of_ne_zero (by nlinarith); positivity
  have hquad_ub : ∀ n : ℕ, 1 ≤ n → transmissionProb θ k n ≤ 1 / (s2 * (n : ℝ) ^ 2) := by
    intro n hn; rw [thm3_chebyshev_transmissionProb (ne_of_gt hθ0) k hn,
      show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega]
    have hU_lb := abs_eval_U_ge_succ_of_one_le_abs habs_α (n - 1)
    rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast (by omega : n - 1 + 1 = n)] at hU_lb
    have hU_sq : (n : ℝ) ^ 2 ≤ ((U ℝ ((n - 1 : ℕ) : ℤ)).eval α) ^ 2 := by
      nlinarith [sq_abs ((U ℝ ((n - 1 : ℕ) : ℤ)).eval α), show (0 : ℝ) < (n : ℝ) by positivity]
    simpa [one_div] using inv_anti₀ (by positivity)
      (by nlinarith : s2 * (n : ℝ) ^ 2 ≤ 1 + s2 * ((U ℝ ((n - 1 : ℕ) : ℤ)).eval α) ^ 2)
  have hsInf : sInf (Set.range fun n : ℕ+ => transmissionProb θ k n) = 0 := by
    have hnonneg : ∀ y ∈ Set.range (fun n : ℕ+ => transmissionProb θ k n), 0 ≤ y := by
      rintro _ ⟨n, rfl⟩; exact le_of_lt (transmissionProb_pos (ne_of_gt hθ0) k n)
    have hne : (Set.range fun n : ℕ+ => transmissionProb θ k n).Nonempty := ⟨_, ⟨1, rfl⟩⟩
    apply le_antisymm _ (le_csInf hne hnonneg); rw [Real.sInf_le_iff ⟨0, hnonneg⟩ hne]
    intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / (s2 * (ε / 2)))
    let n : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩; refine ⟨transmissionProb θ k n, ⟨n, rfl⟩, ?_⟩
    have h1 := hquad_ub n n.pos
    have hN1 : (N : ℝ) ≤ ((n : ℕ) : ℝ) ^ 2 := by dsimp [n]; push_cast; nlinarith
    have h2 : 1 / (s2 * ((n : ℕ) : ℝ) ^ 2) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ (by positivity)] at hN
      have := mul_le_mul_of_nonneg_right hN1
        (le_of_lt (mul_pos hs2_pos (by positivity : 0 < ε / 2)))
      nlinarith
    linarith
  have htend : Tendsto (fun n : ℕ => transmissionProb θ k n) atTop (nhds 0) := by
    have hlim_ub : Tendsto (fun n : ℕ => 1 / (s2 * (n : ℝ) ^ 2)) atTop (nhds 0) := by
      simpa [sq, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
            tendsto_natCast_atTop_atTop).const_mul_atTop hs2_pos)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
      (Eventually.of_forall fun n => le_of_lt (transmissionProb_pos (ne_of_gt hθ0) k n))
      (eventually_atTop.mpr ⟨1, hquad_ub⟩)
  refine ⟨hsInf, htend, fun hstrict => ?_⟩
  have habs_gt : 1 < |α| := by
    dsimp [α]; rw [abs_mul, abs_of_pos (by positivity : 0 < (1 + θ ^ 2) / (2 * θ))]
    convert hstrict using 2; ring
  obtain ⟨ρ, hρ_gt, hρ_pow⟩ := exp_growth_U_of_one_lt_abs habs_gt
  have hρ_pos : 0 < ρ := by linarith
  set r : ℝ := (ρ ^ 2)⁻¹
  refine ⟨s2⁻¹ * ρ ^ 2, by positivity, r, ⟨by positivity, inv_lt_one_of_one_lt₀ (by nlinarith)⟩,
    fun n hn => ?_⟩
  rw [thm3_chebyshev_transmissionProb (ne_of_gt hθ0) k hn,
    show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega]
  have hU_lb := hρ_pow (n - 1)
  have hU_sq : (ρ ^ (n - 1)) ^ 2 ≤ ((U ℝ ((n - 1 : ℕ) : ℤ)).eval α) ^ 2 := by
    nlinarith [sq_abs ((U ℝ ((n - 1 : ℕ) : ℤ)).eval α), pow_nonneg (le_of_lt hρ_pos) (n - 1)]
  calc (1 + s2 * ((U ℝ ((n - 1 : ℕ) : ℤ)).eval α) ^ 2)⁻¹
      ≤ (s2 * (ρ ^ (n - 1)) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    _ = (s2⁻¹ * ρ ^ 2) * r ^ n := by
        dsimp [r]; rw [mul_inv, inv_pow, ← pow_mul, mul_comm (n - 1) 2, ← pow_mul,
          show 2 * n = 2 * (n - 1) + 2 by omega, pow_add]
        field_simp [show s2 ≠ 0 by positivity, show ρ ≠ 0 by positivity]

private lemma dirichlet_pigeonhole_multiple (α : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ M ∧ ∃ m : ℤ, |(d : ℝ) * α - (m : ℝ)| < 1 / (M : ℝ) := by
  have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
  let f : ℕ → ℕ := fun j => Nat.floor (Int.fract ((j : ℝ) * α) * (M : ℝ))
  have hf_maps : Set.MapsTo f (Finset.range (M + 1)) (Finset.range M) := by
    intro j _; rw [Finset.mem_coe, Finset.mem_range]
    apply (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (le_of_lt hM_real))).mpr
    have := Int.fract_lt_one ((j : ℝ) * α); nlinarith
  obtain ⟨j₁, hj₁, j₂, hj₂, hjne, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (Finset.range M).card < (Finset.range (M + 1)).card) hf_maps
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ hj₂ j₁ hj₁ hjne.symm hfeq.symm (by omega)
  rw [Finset.mem_range] at hj₂; set d : ℕ := j₂ - j₁
  set m : ℤ := ⌊(j₂ : ℝ) * α⌋ - ⌊(j₁ : ℝ) * α⌋; refine ⟨d, by omega, by omega, m, ?_⟩
  have hδ_eq : (d : ℝ) * α - (m : ℝ) = Int.fract ((j₂ : ℝ) * α) - Int.fract ((j₁ : ℝ) * α) := by
    have hdR : (d : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := by exact_mod_cast (Nat.cast_sub (le_of_lt hlt))
    dsimp [m]; rw [Int.fract, Int.fract]; push_cast; rw [hdR]; ring
  have hfl1 := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((j₁ : ℝ) * α)) (le_of_lt hM_real))
  have hfl2 := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((j₂ : ℝ) * α)) (le_of_lt hM_real))
  have hlt1 := Nat.lt_floor_add_one (Int.fract ((j₁ : ℝ) * α) * (M : ℝ))
  have hlt2 := Nat.lt_floor_add_one (Int.fract ((j₂ : ℝ) * α) * (M : ℝ))
  have hfeqR : (Nat.floor (Int.fract ((j₁ : ℝ) * α) * (M : ℝ)) : ℝ) =
      (Nat.floor (Int.fract ((j₂ : ℝ) * α) * (M : ℝ)) : ℝ) := by exact_mod_cast hfeq
  rw [hδ_eq, abs_lt]
  exact ⟨by rw [neg_lt, lt_div_iff₀ hM_real]; linarith, by rw [lt_div_iff₀ hM_real]; linarith⟩

private lemma exists_pnat_abs_cos_mul_lt_of_irrational {φ η : ℝ}
    (hirr : Irrational (φ / Real.pi)) (hη : 0 < η) : ∃ n : ℕ+, |Real.cos ((n : ℝ) * φ)| < η := by
  set α : ℝ := φ / Real.pi; obtain ⟨M, hM⟩ := exists_nat_gt (Real.pi / η)
  have hM_pos : 1 ≤ M := by
    by_contra h0; have hM0 : M = 0 := by omega
    subst hM0; simp at hM; linarith [div_pos Real.pi_pos hη]
  have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
  obtain ⟨d, hd_pos, _, m, hδ_abs_lt⟩ := dirichlet_pigeonhole_multiple α hM_pos
  set δ : ℝ := (d : ℝ) * α - (m : ℝ)
  have hδ_ne : δ ≠ 0 := by
    intro h0; have heq : (d : ℝ) * α = (m : ℝ) := sub_eq_zero.mp h0
    have hrat : α = ((m : ℚ) / (d : ℚ) : ℚ) := by
      push_cast; rw [eq_div_iff (by positivity : (d : ℝ) ≠ 0)]; linarith
    exact hirr ⟨(m : ℚ) / (d : ℚ), hrat.symm⟩
  have hδ_abs_pos : 0 < |δ| := abs_pos.mpr hδ_ne; set r : ℕ := Nat.floor (1 / (2 * |δ|)) + 1
  have hr_gt : 1 / 2 < (r : ℝ) * |δ| := by
    have hlt_r := Nat.lt_floor_add_one (1 / (2 * |δ|)); rw [div_lt_iff₀ (by positivity)] at hlt_r
    rw [show (r : ℝ) = (Nat.floor (1 / (2 * |δ|)) : ℝ) + 1 by dsimp [r]; push_cast; ring]; linarith
  have hr_lt : (r : ℝ) * |δ| < 1 / 2 + 1 / (M : ℝ) := by
    have hle_r := Nat.floor_le (by positivity : 0 ≤ 1 / (2 * |δ|))
    rw [le_div_iff₀ (by positivity)] at hle_r
    rw [show (r : ℝ) = (Nat.floor (1 / (2 * |δ|)) : ℝ) + 1 by dsimp [r]; push_cast; ring]; nlinarith
  let n : ℕ+ := ⟨r * d, Nat.mul_pos (Nat.succ_pos _) hd_pos⟩; refine ⟨n, ?_⟩
  rw [div_lt_iff₀ hη] at hM
  have hbound : Real.pi * (1 / (M : ℝ)) < η := by rw [mul_one_div, div_lt_iff₀ hM_real]; linarith
  have hφα : φ = α * Real.pi := (div_eq_iff (ne_of_gt Real.pi_pos)).mp rfl
  set z : ℤ := if 0 ≤ δ then (r : ℤ) * m else (r : ℤ) * m - 1
  have happrox : |(n : ℝ) * φ - ((z : ℝ) * Real.pi + Real.pi / 2)| < η := by
    have hscale : ∀ u : ℝ, |u| < 1 / (M : ℝ) → |Real.pi * u| < η := fun u hu => by
      rw [abs_mul, abs_of_pos Real.pi_pos, ← lt_div_iff₀' Real.pi_pos, abs_lt]; rw [abs_lt] at hu
      exact ⟨by rw [neg_lt, lt_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_pos],
        by rw [lt_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_pos]⟩
    rcases le_total 0 δ with hδ0 | hδ0
    · rw [abs_of_nonneg hδ0] at hr_gt hr_lt
      rw [show (n : ℝ) * φ - ((z : ℝ) * Real.pi + Real.pi / 2) =
          Real.pi * ((r : ℝ) * δ - 1 / 2) by
        dsimp [z, n, δ]; rw [ite_eq_left_iff.mpr fun h => absurd hδ0 h]; push_cast; rw [hφα]; ring]
      exact hscale _ (abs_lt.mpr ⟨by linarith, by linarith⟩)
    · rw [abs_of_nonpos hδ0] at hr_gt hr_lt
      rw [show (n : ℝ) * φ - ((z : ℝ) * Real.pi + Real.pi / 2) =
          Real.pi * ((r : ℝ) * δ + 1 / 2) by
        dsimp [z, n, δ]
        rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr (lt_of_le_of_ne hδ0 hδ_ne))]
        push_cast; rw [hφα]; ring]
      exact hscale _ (abs_lt.mpr ⟨by linarith, by linarith⟩)
  calc |Real.cos ((n : ℝ) * φ)|
      = |Real.cos ((n : ℝ) * φ) - Real.cos ((z : ℝ) * Real.pi + Real.pi / 2)| := by
        rw [Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero, sub_zero]
    _ ≤ |(n : ℝ) * φ - ((z : ℝ) * Real.pi + Real.pi / 2)| := abs_cos_sub_cos_le_abs_sub _ _
    _ < η := happrox

/-- Corollary 2 (repaired pass-band infimum, `main.tex:751`): for $\theta \in (0, 1)$ and
$k \in I_\theta$, let $\phi = \arccos\bigl(\frac{\theta^2 + 1}{2\theta}\cos k\bigr)$. Whenever
$\phi / \pi$ is irrational or $\phi = \pi p / q$ in lowest terms ($\gcd(p, q) = 1$) with even
denominator $q$, we have $\inf_{n \ge 1} T_n(\theta, k) = \zeta_\theta(k)$. -/
theorem cor2_even_or_irrational {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {k : ℝ} (hk : k ∈ passBand θ)
    (hφ : let φ := Real.arccos (((θ ^ 2 + 1) / (2 * θ)) * Real.cos k)
      Irrational (φ / Real.pi) ∨
      ∃ p q : ℕ, 0 < q ∧ Even q ∧ Nat.Coprime p q ∧ φ = Real.pi * (p : ℝ) / (q : ℝ)) :
    sInf (Set.range fun n : ℕ+ => transmissionProb θ k n) = lowerEnvelope θ k := by
  have hlb : ∀ y ∈ Set.range (fun n : ℕ+ => transmissionProb θ k n), lowerEnvelope θ k ≤ y := by
    rintro _ ⟨n, rfl⟩
    exact lowerEnvelope_le_transmissionProb hθ0 hθ1 (passBand_subset_Ioo_zero_pi hθ0 hθ1 hk) n.pos
  have hne : (Set.range fun n : ℕ+ => transmissionProb θ k n).Nonempty := ⟨_, ⟨1, rfl⟩⟩
  apply le_antisymm _ (le_csInf hne hlb); rw [Real.sInf_le_iff ⟨lowerEnvelope θ k, hlb⟩ hne]
  intro ε hε; obtain ⟨hsinφ_pos, henv, hprob⟩ := passBand_sin_form hθ0 hθ1 hk
  set φ : ℝ := Real.arccos (((θ ^ 2 + 1) / (2 * θ)) * Real.cos k)
  set s2 : ℝ := (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)
  have hs2_pos : 0 < s2 := by
    dsimp [s2]; have : (1 - θ ^ 2) ^ 2 > 0 := sq_pos_of_ne_zero (by nlinarith); positivity
  have hex_cos : ∃ n : ℕ+, (Real.cos ((n : ℝ) * φ)) ^ 2 < ε * (Real.sin φ) ^ 2 / s2 := by
    dsimp only at hφ; rcases hφ with hirr | ⟨p, q, hq_pos, ⟨m, hq_eq⟩, hcop, hφ_eq⟩
    · set η : ℝ := Real.sqrt (ε * (Real.sin φ) ^ 2 / s2)
      have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
      obtain ⟨n, hn⟩ := exists_pnat_abs_cos_mul_lt_of_irrational hirr hη_pos; refine ⟨n, ?_⟩
      calc (Real.cos ((n : ℝ) * φ)) ^ 2 = |Real.cos ((n : ℝ) * φ)| ^ 2 := (sq_abs _).symm
        _ < η ^ 2 := sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hη_pos]; exact hn)
        _ = ε * (Real.sin φ) ^ 2 / s2 := Real.sq_sqrt (by positivity)
    · have hm_pos : 0 < m := by omega
      have hp_odd : Odd p := by
        rw [Nat.odd_iff]; by_contra hev
        have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd (by omega) ⟨m, by omega⟩
        rw [hcop.gcd_eq_one] at h2g; omega
      let n : ℕ+ := ⟨m, hm_pos⟩; refine ⟨n, ?_⟩
      have harg : (n : ℝ) * φ = (p : ℝ) * (Real.pi / 2) := by
        dsimp [n]; rw [hφ_eq, hq_eq]; push_cast; field_simp [show (m : ℝ) ≠ 0 by positivity]; ring
      have hcos0 : Real.cos ((n : ℝ) * φ) = 0 := by
        rw [harg]; rcases hp_odd with ⟨t, rfl⟩; push_cast
        rw [show ((2 * (t : ℝ) + 1) * (Real.pi / 2)) = (t : ℝ) * Real.pi + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
      rw [hcos0]; norm_num; positivity
  obtain ⟨n, hn_cos⟩ := hex_cos; refine ⟨transmissionProb θ k n, ⟨n, rfl⟩, ?_⟩
  rw [hprob n n.pos, henv]
  set A : ℝ := 1 + s2 * (Real.sin ((n : ℝ) * φ) / Real.sin φ) ^ 2
  set B : ℝ := 1 + s2 / (Real.sin φ) ^ 2
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hdiff : A⁻¹ - B⁻¹ ≤ s2 * (Real.cos ((n : ℝ) * φ)) ^ 2 / (Real.sin φ) ^ 2 := by
    have h1 : B - A = s2 * (Real.cos ((n : ℝ) * φ)) ^ 2 / (Real.sin φ) ^ 2 := by
      have hsc : (Real.sin ((n : ℝ) * φ)) ^ 2 = 1 - (Real.cos ((n : ℝ) * φ)) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * φ)]
      dsimp [A, B]; rw [div_pow, hsc]; field_simp [ne_of_gt hsinφ_pos]; ring
    rw [show A⁻¹ - B⁻¹ = (B - A) / (A * B) by field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos], h1]
    apply div_le_self (by positivity)
    have hA1 : 1 ≤ A := by
      dsimp [A]; linarith [show 0 ≤ s2 * (Real.sin ((n : ℝ) * φ) / Real.sin φ) ^ 2 by positivity]
    have hB1 : 1 ≤ B := by dsimp [B]; linarith [show 0 ≤ s2 / (Real.sin φ) ^ 2 by positivity]
    nlinarith
  have hlt_ε : s2 * (Real.cos ((n : ℝ) * φ)) ^ 2 / (Real.sin φ) ^ 2 < ε := by
    rw [div_lt_iff₀ (by positivity)]; rw [lt_div_iff₀ hs2_pos] at hn_cos; linarith
  linarith

/-- Corollary 2 ($\liminf$ equality, `main.tex:730`): for $\theta \in (0, 1)$ and $k \in I_\theta$,
$\liminf_{n \to \infty} T_n(\theta, k) = \inf_{n \ge 1} T_n(\theta, k)$. -/
theorem cor2_liminf_eq_sInf {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {k : ℝ} (hk : k ∈ passBand θ) :
    Filter.liminf (fun n : ℕ => transmissionProb θ k n) atTop =
      sInf (Set.range fun n : ℕ+ => transmissionProb θ k n) := by
  obtain ⟨hsinφ_pos, _, hprob⟩ := passBand_sin_form hθ0 hθ1 hk
  set φ : ℝ := Real.arccos (((θ ^ 2 + 1) / (2 * θ)) * Real.cos k)
  set s2 : ℝ := (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)
  have hs2_pos : 0 < s2 := by
    dsimp [s2]; have : (1 - θ ^ 2) ^ 2 > 0 := sq_pos_of_ne_zero (by nlinarith); positivity
  set L : ℝ := sInf (Set.range fun n : ℕ+ => transmissionProb θ k n)
  have hbd : BddBelow (Set.range fun n : ℕ+ => transmissionProb θ k n) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact le_of_lt (transmissionProb_pos (ne_of_gt hθ0) k m)⟩
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb =>
      Filter.liminf_le_of_frequently_le (Filter.frequently_atTop.mpr fun N => ?_)
        (Filter.isBoundedUnder_of ⟨0, fun n => le_of_lt (transmissionProb_pos (ne_of_gt hθ0) k n)⟩)
    set ε : ℝ := b - L; have hε : 0 < ε := by linarith
    obtain ⟨_, ⟨n₀, rfl⟩, hn₀⟩ := (csInf_lt_iff hbd ⟨_, ⟨1, rfl⟩⟩).mp (by linarith : L < L + ε / 2)
    set K : ℝ := 2 * s2 / (Real.sin φ) ^ 2; have hK_pos : 0 < K := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (((N : ℝ) + 1) * (2 * Real.pi) * K / (ε / 2))
    have hM_pos : 1 ≤ M := by
      by_contra h0; have hM0 : M = 0 := by omega
      subst hM0; simp at hM
      linarith [show 0 < ((N : ℝ) + 1) * (2 * Real.pi) * K / (ε / 2) by positivity]
    have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
    obtain ⟨d, hd_pos, _, z, hz⟩ := dirichlet_pigeonhole_multiple (φ / (2 * Real.pi)) hM_pos
    have hNd : N + 1 ≤ (N + 1) * d := Nat.le_mul_of_pos_right (N + 1) hd_pos
    let n : ℕ := (n₀ : ℕ) + (N + 1) * d; refine ⟨n, by dsimp [n]; omega, ?_⟩
    have hstep : |transmissionProb θ k n - transmissionProb θ k n₀| < ε / 2 := by
      rw [hprob n (by dsimp [n]; omega), hprob n₀ n₀.pos]
      set u : ℝ := Real.sin ((n : ℝ) * φ) / Real.sin φ
      set v : ℝ := Real.sin (((n₀ : ℕ) : ℝ) * φ) / Real.sin φ
      have h1u : 1 ≤ 1 + s2 * u ^ 2 := by linarith [show 0 ≤ s2 * u ^ 2 by positivity]
      have h1v : 1 ≤ 1 + s2 * v ^ 2 := by linarith [show 0 ≤ s2 * v ^ 2 by positivity]
      rw [show (1 + s2 * u ^ 2)⁻¹ - (1 + s2 * v ^ 2)⁻¹ =
          s2 * (v + u) * (v - u) / ((1 + s2 * u ^ 2) * (1 + s2 * v ^ 2)) by
        field_simp [ne_of_gt (by linarith : 0 < 1 + s2 * u ^ 2),
          ne_of_gt (by linarith : 0 < 1 + s2 * v ^ 2)]; ring,
        abs_div, abs_of_pos (by positivity : 0 < (1 + s2 * u ^ 2) * (1 + s2 * v ^ 2))]
      set Δ : ℝ := ((N : ℝ) + 1) * (2 * Real.pi) * ((d : ℝ) * (φ / (2 * Real.pi)) - (z : ℝ))
      have hnum_le : |s2 * (v + u) * (v - u)| ≤ K * |Δ| := by
        rw [abs_mul, abs_mul, abs_of_pos hs2_pos]
        have huv : |v + u| ≤ 2 / Real.sin φ := by
          have hsin_div : ∀ x : ℝ, |Real.sin x / Real.sin φ| ≤ 1 / Real.sin φ := fun x => by
            rw [abs_div, abs_of_pos hsinφ_pos]
            exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (le_of_lt hsinφ_pos)
          have hv : |v| ≤ 1 / Real.sin φ := hsin_div _
          have hu : |u| ≤ 1 / Real.sin φ := hsin_div _
          linarith [abs_add_le v u, show 1 / Real.sin φ + 1 / Real.sin φ = 2 / Real.sin φ by ring]
        have hvu : |v - u| ≤ |Δ| / Real.sin φ := by
          dsimp [v, u]; rw [← sub_div, abs_div, abs_of_pos hsinφ_pos]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hsinφ_pos)
          rw [show Real.sin ((n : ℝ) * φ) =
              Real.sin ((n : ℝ) * φ - (((N + 1 : ℕ) : ℤ) * z : ℤ) * (2 * Real.pi)) from
            (Real.sin_sub_int_mul_two_pi _ _).symm]
          refine le_trans (abs_sin_sub_sin_le_abs_sub _ _) ?_
          rw [abs_sub_comm, show ((n : ℝ) * φ - (((N + 1 : ℕ) : ℤ) * z : ℤ) * (2 * Real.pi)) -
              ((n₀ : ℕ) : ℝ) * φ = Δ by
            dsimp [n, Δ]; push_cast; field_simp [show (2 : ℝ) * Real.pi ≠ 0 by positivity]; ring]
        calc s2 * |v + u| * |v - u| ≤ s2 * (2 / Real.sin φ) * (|Δ| / Real.sin φ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left huv (le_of_lt hs2_pos)) hvu
                (abs_nonneg _) (by positivity)
          _ = K * |Δ| := by dsimp [K]; ring
      have harg_small : K * |Δ| < ε / 2 := by
        dsimp [Δ]; rw [abs_mul, abs_of_pos (by positivity : 0 < ((N : ℝ) + 1) * (2 * Real.pi))]
        have h1 : K * (((N : ℝ) + 1) * (2 * Real.pi) *
            |(d : ℝ) * (φ / (2 * Real.pi)) - (z : ℝ)|) <
            K * (((N : ℝ) + 1) * (2 * Real.pi) * (1 / (M : ℝ))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hz (by positivity)) hK_pos
        rw [div_lt_iff₀ (by positivity)] at hM
        have h2 : K * (((N : ℝ) + 1) * (2 * Real.pi) * (1 / (M : ℝ))) < ε / 2 := by
          rw [mul_one_div, ← mul_div_assoc, div_lt_iff₀ hM_real]
          linarith [show ((N : ℝ) + 1) * (2 * Real.pi) * K =
            K * (((N : ℝ) + 1) * (2 * Real.pi)) by ring]
        linarith
      calc |s2 * (v + u) * (v - u)| / ((1 + s2 * u ^ 2) * (1 + s2 * v ^ 2))
          ≤ |s2 * (v + u) * (v - u)| / 1 :=
            div_le_div₀ (abs_nonneg _) le_rfl zero_lt_one (by nlinarith)
        _ < ε / 2 := by rw [div_one]; exact lt_of_le_of_lt hnum_le harg_small
    linarith [(abs_lt.mp hstep).2]
  · refine Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop (x := 1) fun n =>
        transmissionProb_le_one (ne_of_gt hθ0) k n)
      (eventually_atTop.mpr ⟨1, fun n hn => csInf_le hbd ⟨⟨n, hn⟩, rfl⟩⟩)

/-- Tangency to the lower envelope (`main.tex:771`): for $k_0 \in I_\theta$ with
$\cos(n\phi(k_0)) = 0$ ($\phi(k) = \arccos\bigl(\frac{\theta^2 + 1}{2\theta}\cos k\bigr)$),
$T_n(\theta, k_0) = \zeta_\theta(k_0)$ and $\partial_k T_n(\theta, k_0) = \zeta_\theta'(k_0)$. -/
theorem lowerEnvelope_tangent_of_cos_eq_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ∈ passBand θ) {n : ℕ} (hn : 1 ≤ n)
    (hcos : Real.cos ((n : ℝ) * Real.arccos (((θ ^ 2 + 1) / (2 * θ)) * Real.cos k₀)) = 0) :
    transmissionProb θ k₀ n = lowerEnvelope θ k₀ ∧
    deriv (fun k => transmissionProb θ k n) k₀ = deriv (lowerEnvelope θ) k₀ := by
  have hk₀_ioo := passBand_subset_Ioo_zero_pi hθ0 hθ1 hk₀
  obtain ⟨_, henv, hprob⟩ := passBand_sin_form hθ0 hθ1 hk₀
  set φ := Real.arccos (((θ ^ 2 + 1) / (2 * θ)) * Real.cos k₀)
  have htouch : transmissionProb θ k₀ n = lowerEnvelope θ k₀ := by
    rw [hprob n hn, henv]
    have hsin_sq : (Real.sin ((n : ℝ) * φ)) ^ 2 = 1 := by
      have h1 := Real.sin_sq_add_cos_sq ((n : ℝ) * φ); rw [hcos] at h1; linarith
    rw [div_pow, hsin_sq, one_div, ← div_eq_mul_inv]
  refine ⟨htouch, ?_⟩
  have hmin : IsLocalMin (fun k => transmissionProb θ k n - lowerEnvelope θ k) k₀ := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨Set.Ioo 0 Real.pi, isOpen_Ioo.mem_nhds hk₀_ioo, fun k hk => ?_⟩
    rw [htouch, sub_self]; linarith [lowerEnvelope_le_transmissionProb hθ0 hθ1 hk hn]
  have hdiff_T : DifferentiableAt ℝ (fun k => transmissionProb θ k n) k₀ := by
    have heq : (fun k => transmissionProb θ k n) = fun k => (1 + ((1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)) *
          ((U ℝ ((n : ℤ) - 1)).eval ((1 + θ ^ 2) / (2 * θ) * Real.cos k)) ^ 2)⁻¹ :=
      funext fun k => thm3_chebyshev_transmissionProb (ne_of_gt hθ0) k hn
    have hpoly : ∀ (p : ℝ[X]) (x : ℝ), DifferentiableAt ℝ (fun t => p.eval t) x := by
      intro p; induction p using Polynomial.induction_on' with
      | add p q ihp ihq => intro x; simpa only [Polynomial.eval_add] using (ihp x).fun_add (ihq x)
      | monomial k a => intro x; induction k with
        | zero => simp [differentiableAt_const]
        | succ k ihk =>
          simpa only [Polynomial.eval_monomial, pow_succ, ← mul_assoc, id_eq] using
            ihk.fun_mul differentiableAt_id
    have hinner : DifferentiableAt ℝ
        (fun k => (U ℝ ((n : ℤ) - 1)).eval ((1 + θ ^ 2) / (2 * θ) * Real.cos k)) k₀ :=
      (hpoly _ _).comp k₀ ((Real.differentiable_cos (x := k₀)).const_mul _)
    rw [heq]; refine DifferentiableAt.inv ?_ (by positivity)
    simpa only [sq] using ((hinner.fun_mul hinner).const_mul _).const_add _
  have hdiff_env : DifferentiableAt ℝ (lowerEnvelope θ) k₀ := by
    have hsin_ne := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hk₀_ioo.1 hk₀_ioo.2)
    have hsin_d := Real.differentiable_sin (x := k₀)
    unfold lowerEnvelope; simpa only [sq] using (differentiableAt_const 1).fun_sub
      ((differentiableAt_const _).fun_div ((hsin_d.fun_mul hsin_d).const_mul _) (by positivity))
  have hderiv0 := hmin.deriv_eq_zero
  rw [show (fun k => transmissionProb θ k n - lowerEnvelope θ k) =
      (fun k => transmissionProb θ k n) - lowerEnvelope θ from rfl,
    deriv_sub hdiff_T hdiff_env] at hderiv0; linarith

/-- Counterexample to the unrestricted pass-band claim in Corollary 2 (`main.tex:751`): at
$\theta = 1/2$, $k = \arccos(2/5) \in I_{1/2}$ ($\phi = \pi/3$, $q = 3$),
$\inf_{n \ge 1} T_n(1/2, k) = 16/25 > 4/7 = \zeta_{1/2}(k)$. -/
theorem cor2_odd_denom_counterexample :
    let θ : ℝ := 1 / 2; let k : ℝ := Real.arccos (2 / 5)
    k ∈ passBand θ ∧ sInf (Set.range fun n : ℕ+ => transmissionProb θ k n) = 16 / 25 ∧
    lowerEnvelope θ k = 4 / 7 ∧
    lowerEnvelope θ k < sInf (Set.range fun n : ℕ+ => transmissionProb θ k n) := by
  intro θ k
  have hcos_k : Real.cos k = 2 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin_k_sq : (Real.sin k) ^ 2 = 21 / 25 := by
    have := Real.sin_sq_add_cos_sq k; rw [hcos_k] at this; linarith
  have hband : k ∈ passBand θ := by
    rw [mem_passBand_iff (by dsimp [θ]; norm_num) (by dsimp [θ]; norm_num)
      ⟨le_of_lt (Real.arccos_pos.mpr (by norm_num)),
       le_of_lt (Real.arccos_lt_pi.mpr (by norm_num))⟩, hcos_k]; dsimp [θ]; norm_num
  have henv : lowerEnvelope θ k = 4 / 7 := by rw [lowerEnvelope_def, hsin_k_sq]; dsimp [θ]; norm_num
  have hprob_n : ∀ n : ℕ+, transmissionProb θ k n =
      (1 + (9 / 16) * ((U ℝ ((n : ℤ) - 1)).eval (1 / 2)) ^ 2)⁻¹ := by
    intro n; rw [thm3_chebyshev_transmissionProb (by dsimp [θ]; norm_num) k n.pos, hcos_k,
      show (1 + θ ^ 2) / (2 * θ) * (2 / 5) = 1 / 2 by dsimp [θ]; norm_num,
      show (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2) = 9 / 16 by dsimp [θ]; norm_num]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hU_le : ∀ n : ℕ+, ((U ℝ ((n : ℤ) - 1)).eval (1 / 2)) ^ 2 ≤ 1 := by
    intro n; have hU := U_real_cos (n := (n : ℤ) - 1) (θ := Real.pi / 3)
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at hU
    have hsq : ((U ℝ ((n : ℤ) - 1)).eval (1 / 2)) ^ 2 * (3 / 4) =
        (Real.sin ((n : ℝ) * (Real.pi / 3))) ^ 2 := by
      have harg : (((((n : ℕ) : ℤ) - 1 : ℤ) : ℝ) + 1) * (Real.pi / 3) =
          (n : ℝ) * (Real.pi / 3) := by push_cast; ring
      calc ((U ℝ ((n : ℤ) - 1)).eval (1 / 2)) ^ 2 * (3 / 4)
          = ((U ℝ ((n : ℤ) - 1)).eval (1 / 2) * (Real.sqrt 3 / 2)) ^ 2 := by nlinarith
        _ = (Real.sin ((n : ℝ) * (Real.pi / 3))) ^ 2 := by rw [hU, harg]
    have hsin_le : (Real.sin ((n : ℝ) * (Real.pi / 3))) ^ 2 ≤ 3 / 4 := by
      set q := (n : ℕ) / 3
      have hmod : ∃ r ∈ ({0, 1, 2} : Finset ℕ), (n : ℕ) = 3 * q + r :=
        ⟨(n : ℕ) % 3, by simp; omega, by omega⟩
      rcases hmod with ⟨r, hr, hnr⟩
      have hq : ((n : ℕ) : ℝ) = 3 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hnr
      rw [show (n : ℝ) * (Real.pi / 3) = (r : ℝ) * (Real.pi / 3) + (q : ℝ) * Real.pi by
        rw [hq]; ring, Real.sin_add_nat_mul_pi]
      fin_cases hr
      · simp; norm_num
      · rw [Nat.cast_one, one_mul, Real.sin_pi_div_three, mul_pow, ← pow_mul, mul_comm q 2,
          pow_mul, div_pow, h3]; norm_num
      · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
          Real.sin_pi_sub, Real.sin_pi_div_three, mul_pow, ← pow_mul, mul_comm q 2, pow_mul,
          div_pow, h3]; norm_num
    linarith
  have h16_25 : sInf (Set.range fun n : ℕ+ => transmissionProb θ k n) = 16 / 25 := by
    apply le_antisymm
    · refine csInf_le ⟨0, fun y hy => by
        rcases hy with ⟨n, rfl⟩
        exact le_of_lt (transmissionProb_pos (by dsimp [θ]; norm_num) k (n : ℕ))⟩ ⟨1, ?_⟩
      dsimp only; rw [hprob_n 1]
      simp only [PNat.val_ofNat, Nat.cast_one, sub_self, U_zero, Polynomial.eval_one]; norm_num
    · refine le_csInf ⟨_, ⟨1, rfl⟩⟩ ?_; rintro _ ⟨n, rfl⟩; dsimp only; rw [hprob_n n]
      have hU := hU_le n
      have hden : 0 < 1 + (9 / 16) * ((U ℝ ((n : ℤ) - 1)).eval (1 / 2)) ^ 2 := by positivity
      have hinv := inv_anti₀ hden
        (by linarith : 1 + (9 / 16) * ((U ℝ ((n : ℤ) - 1)).eval (1 / 2)) ^ 2 ≤ 25 / 16)
      norm_num at hinv; exact hinv
  refine ⟨hband, h16_25, henv, ?_⟩; rw [henv, h16_25]; norm_num

/-- Direct refutation of the unrestricted pass-band claim in Corollary 2 (`main.tex:747-755`):
it is false that for every $\theta \in (0, 1)$ and every $k \in I_\theta$,
$\inf_{n \ge 1} T_n(\theta, k) = \zeta_\theta(k)$. -/
theorem cor2_refutation :
    ¬ (∀ θ : ℝ, θ ∈ Set.Ioo 0 1 → ∀ k ∈ passBand θ,
      sInf (Set.range fun n : ℕ+ => transmissionProb θ k n) = lowerEnvelope θ k) := by
  intro hall
  obtain ⟨hband, _, _, hlt⟩ := cor2_odd_denom_counterexample
  have heq := hall (1 / 2) ⟨by norm_num, by norm_num⟩ (Real.arccos (2 / 5)) hband
  linarith

/-- Non-vacuity witness for the repaired Corollary 2 (`cor2_even_or_irrational`) at
$\theta = 1 / 2 \in (0, 1)$ and $k = \pi / 2 \in I_{1/2}$ ($\phi = \pi / 2$, $q = 2$ even). -/
theorem cor2_even_or_irrational_witness :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
    Real.pi / 2 ∈ passBand (1 / 2 : ℝ) ∧
    sInf (Set.range fun n : ℕ+ => transmissionProb (1 / 2) (Real.pi / 2) n) =
      lowerEnvelope (1 / 2) (Real.pi / 2) ∧
    lowerEnvelope (1 / 2) (Real.pi / 2) = 16 / 25 := by
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hband : Real.pi / 2 ∈ passBand (1 / 2 : ℝ) := pi_div_two_mem_passBand hθ0
  have hφ : ∃ p q : ℕ, 0 < q ∧ Even q ∧ Nat.Coprime p q ∧
      Real.arccos ((((1 / 2 : ℝ) ^ 2 + 1) / (2 * (1 / 2 : ℝ))) * Real.cos (Real.pi / 2)) =
        Real.pi * (p : ℝ) / (q : ℝ) := by
    refine ⟨1, 2, by norm_num, ⟨1, rfl⟩, by norm_num, ?_⟩
    rw [Real.cos_pi_div_two, mul_zero, Real.arccos_zero]
    norm_num
  have hinf := cor2_even_or_irrational hθ0 hθ1 hband (Or.inr hφ)
  have henv : lowerEnvelope (1 / 2) (Real.pi / 2) = 16 / 25 := by
    rw [lowerEnvelope_def, Real.sin_pi_div_two]; norm_num
  exact ⟨⟨hθ0, hθ1⟩, hband, hinf, henv⟩

end Papers.arxiv_2503_23837
