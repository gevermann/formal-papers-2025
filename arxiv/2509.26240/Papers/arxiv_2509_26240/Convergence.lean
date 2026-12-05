module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichao Cao, Shangzhi Zeng, Jin Zhang, "A
   Single-Loop Gradient Algorithm for Pessimistic Bilevel Optimization via Smooth
   Approximation", arXiv:2509.26240, https://arxiv.org/abs/2509.26240. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2509_26240.Algorithm
public import Papers.arxiv_2509_26240.Asymptotic

import PaperLib.Optimization.Minimax.DanskinEnvelope
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Merit-Function Descent, Non-Asymptotic Rates, and Approximate Stationarity of SiPBA

Convergence analysis of the Single-loop Pessimistic Bilevel Algorithm (SiPBA) on real Hilbert
spaces from Cao, Zeng, and Zhang (`arXiv:2509.26240`), proved under standard Lean axioms.

## Main declarations

- `IsSipbaPowerSchedule`, `sipbaAlpha`, `sipbaBeta`, `sipbaSigma`, `sipbaRho`, `meritWeight`,
  `isSipbaPowerSchedule_canonical`: Power-law parameter and merit-weight schedules.
- `sipbaMerit`, `sipbaMerit_nonneg`, `sipbaRatioThreshold`, `sipbaRatioThreshold_pos`,
  `bddBelow_pboValue_of_isBounded`: Dynamic merit function `V_k`, explicit contraction threshold
  on `β₀ / σ₀`, and automatic lower boundedness of `φ` on bounded convex `X`.
- `sipbaMerit_descent_of_ratio_lt`, `exists_ratio_sipbaMerit_descent`: Eventual merit-function
  descent with summable perturbation sequence `ζ_k`.
- `exists_subseq_sipba_stationary`, `sipba_convergence_of_ratio_lt`,
  `exists_ratio_sipba_convergence`: Non-asymptotic `O(1 / K^{1-2s})` and `O(1 / K^{1-6p-7q})`
  best-iterate rates, `liminf = 0` limits, and joint stationary subsequence extraction.
- `sipba_subseq_approx_stationary_of_ratio_lt`, `exists_ratio_sipba_subseq_approx_stationary`:
  Approximate `(ε, ε̃)`-Fréchet stationarity of `φ` along a SiPBA subsequence when `E₂` is
  finite-dimensional and `φ` is lower semicontinuous on `X`.

## Source correspondence and errata

- `neurips_2025.tex` lines 349–410; `appendix.tex`
  lines 962–1206. In `\label{prop4.1}`, `0 < s` follows from `0 < p, q`, `4p + 4q < t`, and
  `t + 4p + 2q < s`, and `0 < q` suffices without `q < 1`; in `\label{thm1}` and `\label{thm2}`,
  `0 < s`, `p < 1`, and `q < 1` follow from `0 < p, q` and `8p + 8q ≤ s < 1 / 2`.
- Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2509_26240

open Set Filter Topology Optimization GameTheory Asymptotics
open scoped InnerProductSpace

/-! ### Power-law parameter schedules and dynamic merit function -/

/-- Power-law step-size, regularization, and penalty parameter schedule for SiPBA:
all parameters are strictly positive at every iteration `k : ℕ`, and for all `k ≥ 1`,
`α_k = α₀ k^{-s}`, `β_k = β₀ k^{-2p-q}`, `σ_k = σ₀ k^{-q}`, and `ρ_k = ρ₀ k^p`. -/
def IsSipbaPowerSchedule (α β ρ σ : ℕ → ℝ) (α₀ β₀ ρ₀ σ₀ s p q : ℝ) : Prop :=
  (∀ k : ℕ, 0 < α k ∧ 0 < β k ∧ 0 < ρ k ∧ 0 < σ k) ∧
    ∀ k : ℕ, 1 ≤ k → α k = α₀ * (k : ℝ) ^ (-s) ∧ β k = β₀ * (k : ℝ) ^ (-2 * p - q) ∧
      σ k = σ₀ * (k : ℝ) ^ (-q) ∧ ρ k = ρ₀ * (k : ℝ) ^ p
theorem isSipbaPowerSchedule_def (α β ρ σ : ℕ → ℝ) (α₀ β₀ ρ₀ σ₀ s p q : ℝ) :
    IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q =
      ((∀ k : ℕ, 0 < α k ∧ 0 < β k ∧ 0 < ρ k ∧ 0 < σ k) ∧
        ∀ k : ℕ, 1 ≤ k → α k = α₀ * (k : ℝ) ^ (-s) ∧ β k = β₀ * (k : ℝ) ^ (-2 * p - q) ∧
          σ k = σ₀ * (k : ℝ) ^ (-q) ∧ ρ k = ρ₀ * (k : ℝ) ^ p) := rfl
@[simp, grind =] theorem isSipbaPowerSchedule_iff {α β ρ σ : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q : ℝ} :
    IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q ↔
      (∀ k : ℕ, 0 < α k ∧ 0 < β k ∧ 0 < ρ k ∧ 0 < σ k) ∧
        ∀ k : ℕ, 1 ≤ k → α k = α₀ * (k : ℝ) ^ (-s) ∧ β k = β₀ * (k : ℝ) ^ (-2 * p - q) ∧
          σ k = σ₀ * (k : ℝ) ^ (-q) ∧ ρ k = ρ₀ * (k : ℝ) ^ p := Iff.rfl

/-- Canonical outer step-size schedule `α_k = α₀ (max k 1)^{-s}`. -/
noncomputable def sipbaAlpha (α₀ s : ℝ) (k : ℕ) : ℝ := α₀ * ((max k 1 : ℕ) : ℝ) ^ (-s)
theorem sipbaAlpha_def (α₀ s : ℝ) : sipbaAlpha α₀ s = fun k ↦ α₀ * ((max k 1 : ℕ) : ℝ) ^ (-s) := rfl
@[simp, grind =] theorem sipbaAlpha_apply (α₀ s : ℝ) (k : ℕ) :
    sipbaAlpha α₀ s k = α₀ * ((max k 1 : ℕ) : ℝ) ^ (-s) := rfl
/-- Canonical inner step-size schedule `β_k = β₀ (max k 1)^{-2p-q}`. -/
noncomputable def sipbaBeta (β₀ p q : ℝ) (k : ℕ) : ℝ := β₀ * ((max k 1 : ℕ) : ℝ) ^ (-2 * p - q)
theorem sipbaBeta_def (β₀ p q : ℝ) :
    sipbaBeta β₀ p q = fun k ↦ β₀ * ((max k 1 : ℕ) : ℝ) ^ (-2 * p - q) := rfl
@[simp, grind =] theorem sipbaBeta_apply (β₀ p q : ℝ) (k : ℕ) :
    sipbaBeta β₀ p q k = β₀ * ((max k 1 : ℕ) : ℝ) ^ (-2 * p - q) := rfl
/-- Canonical regularization schedule `σ_k = σ₀ (max k 1)^{-q}`. -/
noncomputable def sipbaSigma (σ₀ q : ℝ) (k : ℕ) : ℝ := σ₀ * ((max k 1 : ℕ) : ℝ) ^ (-q)
theorem sipbaSigma_def (σ₀ q : ℝ) : sipbaSigma σ₀ q = fun k ↦ σ₀ * ((max k 1 : ℕ) : ℝ) ^ (-q) := rfl
@[simp, grind =] theorem sipbaSigma_apply (σ₀ q : ℝ) (k : ℕ) :
    sipbaSigma σ₀ q k = σ₀ * ((max k 1 : ℕ) : ℝ) ^ (-q) := rfl
/-- Canonical penalty schedule `ρ_k = ρ₀ (max k 1)^p`. -/
noncomputable def sipbaRho (ρ₀ p : ℝ) (k : ℕ) : ℝ := ρ₀ * ((max k 1 : ℕ) : ℝ) ^ p
theorem sipbaRho_def (ρ₀ p : ℝ) : sipbaRho ρ₀ p = fun k ↦ ρ₀ * ((max k 1 : ℕ) : ℝ) ^ p := rfl
@[simp, grind =] theorem sipbaRho_apply (ρ₀ p : ℝ) (k : ℕ) :
    sipbaRho ρ₀ p k = ρ₀ * ((max k 1 : ℕ) : ℝ) ^ p := rfl
/-- Canonical power-law merit weight `(max k 1)^{-r}`, equal to `k^{-r}` for all `k ≥ 1`. -/
noncomputable def meritWeight (r : ℝ) (k : ℕ) : ℝ := ((max k 1 : ℕ) : ℝ) ^ (-r)
theorem meritWeight_def (r : ℝ) : meritWeight r = fun k : ℕ ↦ ((max k 1 : ℕ) : ℝ) ^ (-r) := rfl
@[simp, grind =] theorem meritWeight_apply (r : ℝ) (k : ℕ) :
    meritWeight r k = ((max k 1 : ℕ) : ℝ) ^ (-r) := rfl
/-- For `k ≥ 1`, `meritWeight r k` agrees with `(k : ℝ) ^ (-r)`. -/
theorem meritWeight_of_one_le (r : ℝ) {k : ℕ} (hk : 1 ≤ k) : meritWeight r k = (k : ℝ) ^ (-r) := by
  rw [meritWeight_apply, max_eq_left hk]
/-- Strict positivity of `meritWeight r k` for all `k : ℕ`. -/
theorem meritWeight_pos (r : ℝ) (k : ℕ) : 0 < meritWeight r k :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1))) (-r)

/-- The canonical concrete schedules `(sipbaAlpha, sipbaBeta, sipbaRho, sipbaSigma)` satisfy
`IsSipbaPowerSchedule` whenever `α₀, β₀, ρ₀, σ₀ > 0`. -/
theorem isSipbaPowerSchedule_canonical {α₀ β₀ ρ₀ σ₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) (s p q : ℝ) :
    IsSipbaPowerSchedule (sipbaAlpha α₀ s) (sipbaBeta β₀ p q) (sipbaRho ρ₀ p) (sipbaSigma σ₀ q)
      α₀ β₀ ρ₀ σ₀ s p q := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ by simp [max_eq_left hk]⟩
  have hm : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1))
  exact ⟨mul_pos hα₀ (Real.rpow_pos_of_pos hm _), mul_pos hβ₀ (Real.rpow_pos_of_pos hm _),
    mul_pos hρ₀ (Real.rpow_pos_of_pos hm _), mul_pos hσ₀ (Real.rpow_pos_of_pos hm _)⟩

/-- Dynamic merit function `V_k = a_k (φ_{ρ_k,σ_k}(x^k) - φLow) + b_k ‖(y^k, z^k) - u*_k(x^k)‖²`. -/
noncomputable def sipbaMerit {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ a b : ℕ → ℝ) (φLow : ℝ)
    (xSeq : ℕ → E₁) (ySeq zSeq : ℕ → E₂) (k : ℕ) : ℝ :=
  a k * (smoothPhi F f Y (ρ k) (σ k) (xSeq k) - φLow) +
    b k * ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2
theorem sipbaMerit_def {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ a b : ℕ → ℝ) (φLow : ℝ)
    (xSeq : ℕ → E₁) (ySeq zSeq : ℕ → E₂) :
    sipbaMerit F f Y ρ σ a b φLow xSeq ySeq zSeq = fun k ↦
      a k * (smoothPhi F f Y (ρ k) (σ k) (xSeq k) - φLow) +
        b k * ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2 := rfl
@[simp, grind =] theorem sipbaMerit_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ a b : ℕ → ℝ) (φLow : ℝ)
    (xSeq : ℕ → E₁) (ySeq zSeq : ℕ → E₂) (k : ℕ) :
    sipbaMerit F f Y ρ σ a b φLow xSeq ySeq zSeq k =
      a k * (smoothPhi F f Y (ρ k) (σ k) (xSeq k) - φLow) +
        b k * ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2 := rfl
/-- Nonnegativity of `sipbaMerit` when `a_k, b_k ≥ 0` and `φLow ≤ φ_{ρ_k,σ_k}(x^k)`. -/
theorem sipbaMerit_nonneg {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {F f : E₁ → E₂ → ℝ} {Y : Set E₂} {ρ σ a b : ℕ → ℝ} {φLow : ℝ} {xSeq : ℕ → E₁}
    {ySeq zSeq : ℕ → E₂} {k : ℕ} (ha : 0 ≤ a k) (hb : 0 ≤ b k)
    (hφ : φLow ≤ smoothPhi F f Y (ρ k) (σ k) (xSeq k)) :
    0 ≤ sipbaMerit F f Y ρ σ a b φLow xSeq ySeq zSeq k :=
  add_nonneg (mul_nonneg ha (sub_nonneg.mpr hφ)) (mul_nonneg hb (sq_nonneg _))

/-- Explicit upper threshold `1 / (L_F + ρ₀ L_f + 2 μ)²` on `β₀ / σ₀` for inner contraction. -/
noncomputable def sipbaRatioThreshold (L_F L_f ρ₀ μ : ℝ) : ℝ := 1 / (L_F + ρ₀ * L_f + 2 * μ) ^ 2
theorem sipbaRatioThreshold_def (L_F L_f ρ₀ μ : ℝ) :
    sipbaRatioThreshold L_F L_f ρ₀ μ = 1 / (L_F + ρ₀ * L_f + 2 * μ) ^ 2 := rfl
/-- Strict positivity of `sipbaRatioThreshold` when `L_F, L_f ≥ 0` and `ρ₀, μ > 0`. -/
theorem sipbaRatioThreshold_pos {L_F L_f ρ₀ μ : ℝ} (hLF : 0 ≤ L_F) (hLf : 0 ≤ L_f)
    (hρ₀ : 0 < ρ₀) (hμ : 0 < μ) : 0 < sipbaRatioThreshold L_F L_f ρ₀ μ :=
  div_pos one_pos (sq_pos_of_pos (by linarith [mul_nonneg hρ₀.le hLf]))

/-! ### Power-law calculus and series estimates -/

section PowerLawAndSeriesHelpers

private lemma rpow_anti {x y r : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hr : r ≤ 0) : y ^ r ≤ x ^ r := by
  rw [show r = -(-r) by ring, Real.rpow_neg (hx.trans_le hxy).le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx (-r)) (Real.rpow_le_rpow hx.le hxy (neg_nonneg.mpr hr))
private lemma mul_rpow {x c₁ c₂ a b d : ℝ} (hx : 0 < x) (he : a + b = d) :
    (c₁ * x ^ a) * (c₂ * x ^ b) = (c₁ * c₂) * x ^ d := by
  rw [mul_mul_mul_comm, ← Real.rpow_add hx, he]
private lemma rpow_mul_rpow {x c a b d : ℝ} (hx : 0 < x) (he : a + b = d) :
    x ^ a * (c * x ^ b) = c * x ^ d := by rw [mul_left_comm, ← Real.rpow_add hx, he]
private lemma rpow_sq {x r : ℝ} (hx : 0 ≤ x) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_natCast (x ^ r) 2, ← Real.rpow_mul hx]; congr 1; push_cast; ring
private lemma rpow_mvt {x a : ℝ} (hx : 0 < x) :
    ∃ c ∈ Ioo x (x + 1), (x + 1) ^ a - x ^ a = a * c ^ (a - 1) := by
  have hd : ∀ u ∈ Icc x (x + 1), HasDerivAt (fun u : ℝ ↦ u ^ a) (a * u ^ (a - 1)) u :=
    fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hx hu.1).ne')
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ a)
    (fun u : ℝ ↦ a * u ^ (a - 1)) (lt_add_one x)
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt) fun u hu ↦ hd u (Ioo_subset_Icc_self hu)
  rw [add_sub_cancel_left, div_one] at hsl; exact ⟨c, hc, hsl.symm⟩
private lemma rpow_add_one_sub {x p : ℝ} (hx : 0 < x) (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ (x + 1) ^ p - x ^ p ∧ (x + 1) ^ p - x ^ p ≤ p * x ^ (p - 1) := by
  obtain ⟨c, hc, heq⟩ := rpow_mvt (a := p) hx
  exact ⟨sub_nonneg.mpr (Real.rpow_le_rpow hx.le (by linarith) hp.le),
    heq ▸ mul_le_mul_of_nonneg_left (rpow_anti hx hc.1.le (by linarith)) hp.le⟩
private lemma rpow_neg_sub {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    0 ≤ x ^ (-q) - (x + 1) ^ (-q) ∧ x ^ (-q) - (x + 1) ^ (-q) ≤ q * x ^ (-q - 1) := by
  obtain ⟨c, hc, heq⟩ := rpow_mvt (a := -q) hx
  refine ⟨sub_nonneg.mpr (rpow_anti hx (by linarith) (by linarith)), ?_⟩
  rw [show x ^ (-q) - (x + 1) ^ (-q) = q * c ^ (-q - 1) by linarith]
  exact mul_le_mul_of_nonneg_left (rpow_anti hx hc.1.le (by linarith)) hq.le
private lemma tendsto_rpow_neg {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-r)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
private lemma sched_tendsto_rho {α β ρ σ : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q : ℝ}
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q) (hρ₀ : 0 < ρ₀) (hp : 0 < p) :
    Tendsto ρ atTop atTop :=
  (Tendsto.const_mul_atTop hρ₀ ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)).congr'
    ((eventually_ge_atTop 1).mono fun k hk ↦ (hSched.2 k hk).2.2.2.symm)
private lemma sched_tendsto_sigma {α β ρ σ : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q : ℝ}
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q) (hq : 0 < q) :
    Tendsto σ atTop (𝓝 0) :=
  (by simpa only [mul_zero] using (tendsto_rpow_neg hq).const_mul σ₀ :
    Tendsto (fun k : ℕ ↦ σ₀ * (k : ℝ) ^ (-q)) atTop (𝓝 0)).congr'
    ((eventually_ge_atTop 1).mono fun k hk ↦ (hSched.2 k hk).2.2.1.symm)
private lemma inv_beta_sigma_sq {α β ρ σ : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q : ℝ}
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q) (hp : 0 < p) (hq : 0 < q)
    {k : ℕ} (hk1 : 1 ≤ k) :
    1 + 2 / (β k * σ k) ≤ (1 + 2 / (β₀ * σ₀)) * (k : ℝ) ^ (2 * p + 2 * q) ∧
      1 / σ k ^ 2 = (1 / σ₀ ^ 2) * (k : ℝ) ^ (2 * q) := by
  obtain ⟨_, hβk, hσk, _⟩ := hSched.2 k hk1
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_one
  have hβσ : β k * σ k = β₀ * σ₀ * (k : ℝ) ^ (-(2 * p + 2 * q)) := by
    rw [hβk, hσk, mul_rpow hk_pos (by ring : -2 * p - q + -q = -(2 * p + 2 * q))]
  refine ⟨?_, by rw [hσk, mul_pow, rpow_sq hk_pos.le, show 2 * -q = -(2 * q) by ring,
    Real.rpow_neg hk_pos.le, div_mul_eq_div_div, div_inv_eq_mul]⟩
  rw [hβσ, Real.rpow_neg hk_pos.le, div_mul_eq_div_div, div_inv_eq_mul, add_mul, one_mul]
  exact add_le_add (Real.one_le_rpow hk_one (by linarith)) le_rfl
private lemma beta_lt_contraction {α β ρ σ : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q L_F L_f μ : ℝ}
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q) (hLF : 0 ≤ L_F) (hLf : 0 ≤ L_f)
    (hμ : 0 < μ) (hσ₀ : 0 < σ₀) (hρ₀ : 0 < ρ₀) (hp : 0 < p)
    (hratio : β₀ / σ₀ < sipbaRatioThreshold L_F L_f ρ₀ μ) {k : ℕ} (hk : 1 ≤ k) (hσμ : σ k ≤ μ) :
    β k < min (σ k) μ / (L_F + ρ k * L_f + 2 * σ k) ^ 2 := by
  obtain ⟨_, hβk, hσk, hρk⟩ := hSched.2 k hk
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_one
  have hkp_ge : (1 : ℝ) ≤ (k : ℝ) ^ p := Real.one_le_rpow hk_one hp.le
  have hM₀_pos : 0 < L_F + ρ₀ * L_f + 2 * μ := by linarith [mul_nonneg hρ₀.le hLf]
  have hMk_pos : 0 < L_F + ρ k * L_f + 2 * σ k := by
    linarith [mul_nonneg (hSched.1 k).2.2.1.le hLf, (hSched.1 k).2.2.2]
  have hlin_le : L_F + ρ k * L_f + 2 * σ k ≤ (L_F + ρ₀ * L_f + 2 * μ) * (k : ℝ) ^ p := by
    rw [hρk]; nlinarith [mul_nonneg hρ₀.le hLf]
  have hsq_le :
      (L_F + ρ k * L_f + 2 * σ k) ^ 2 ≤ (L_F + ρ₀ * L_f + 2 * μ) ^ 2 * (k : ℝ) ^ (2 * p) := by
    simpa only [mul_pow, rpow_sq hk_pos.le] using pow_le_pow_left₀ hMk_pos.le hlin_le 2
  rw [sipbaRatioThreshold_def, div_lt_div_iff₀ hσ₀ (sq_pos_of_pos hM₀_pos), one_mul] at hratio
  rw [min_eq_left hσμ, lt_div_iff₀ (sq_pos_of_pos hMk_pos)]
  refine (mul_le_mul_of_nonneg_left hsq_le (hSched.1 k).2.1.le).trans_lt ?_
  rw [hβk, hσk, mul_rpow hk_pos (by ring : -2 * p - q + 2 * p = -q)]
  exact mul_lt_mul_of_pos_right hratio (Real.rpow_pos_of_pos hk_pos (-q))
private noncomputable def meritPerturbRaw (a b β ρ σ : ℕ → ℝ) (μ My Mf Mgf : ℝ) (k : ℕ) : ℝ :=
  a k * (σ k - σ (k + 1)) * (My ^ 2 / 2) + 2 * a k * (ρ (k + 1) - ρ k) * Mf +
    2 * b k * (1 + 2 / (β k * min (σ k) μ)) *
      (8 * (ρ (k + 1) - ρ k) ^ 2 / min (σ k) μ ^ 2 * Mgf ^ 2 +
        18 * (σ k - σ (k + 1)) ^ 2 / min (σ k) μ ^ 2 * My ^ 2)
private lemma summable_meritPerturb {α β ρ σ a b : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q t μ My Mf Mgf : ℝ}
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q) (hβ₀ : 0 < β₀) (hσ₀ : 0 < σ₀)
    (hρ₀ : 0 < ρ₀) (hμ : 0 < μ) (hp : 0 < p) (hq : 0 < q) (hst : t + 4 * p + 2 * q < s)
    (ht : 4 * p + 4 * q < t) (hp1 : p < 1) (ha : ∀ k, 1 ≤ k → a k = (k : ℝ) ^ (-s))
    (hb : ∀ k, 1 ≤ k → b k = (k : ℝ) ^ (-t)) (hMf : 0 ≤ Mf) {K₀ : ℕ}
    (hK₀ : ∀ k ≥ K₀, 1 ≤ k ∧ σ k ≤ μ) :
    let ζ : ℕ → ℝ := fun k ↦ if K₀ ≤ k then meritPerturbRaw a b β ρ σ μ My Mf Mgf k else 0
    (∀ k, 0 ≤ ζ k) ∧ Summable ζ := by
  intro ζ; have hs : 0 < s := by linarith
  set C₁ := σ₀ * q * (My ^ 2 / 2); set C₂ := 2 * ρ₀ * p * Mf
  set C₃ := 2 * (1 + 2 / (β₀ * σ₀)) * (8 * (ρ₀ * p) ^ 2 / σ₀ ^ 2 * Mgf ^ 2)
  set C₄ := 2 * (1 + 2 / (β₀ * σ₀)) * (18 * (σ₀ * q) ^ 2 / σ₀ ^ 2 * My ^ 2)
  set U : ℕ → ℝ := fun k ↦ C₁ * (k : ℝ) ^ (-q - 1) + C₂ * (k : ℝ) ^ (-s + p - 1) +
    C₃ * (k : ℝ) ^ (-t + 4 * p + 4 * q - 2) + C₄ * (k : ℝ) ^ (-t + 2 * p + 2 * q - 2)
  have hU_sum : Summable U := ((((Real.summable_nat_rpow.mpr (by linarith)).mul_left C₁).add
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left C₂)).add
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left C₃)).add
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left C₄)
  have hbound : ∀ k : ℕ, 0 ≤ ζ k ∧ ζ k ≤ U k := fun k ↦ by
    by_cases hkK : K₀ ≤ k
    · obtain ⟨hk1, hσμ⟩ := hK₀ k hkK; have hk_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_one
      obtain ⟨_, _, hσk, hρk⟩ := hSched.2 k hk1
      obtain ⟨_, _, hσk1, hρk1⟩ := hSched.2 (k + 1) (by omega)
      have hak := ha k hk1; have hbk := hb k hk1
      have hp_m := rpow_add_one_sub hk_pos hp hp1; have hq_m := rpow_neg_sub hk_pos hq
      have hdρ : 0 ≤ ρ (k + 1) - ρ k ∧ ρ (k + 1) - ρ k ≤ ρ₀ * p * (k : ℝ) ^ (p - 1) := by
        rw [hρk1, hρk, Nat.cast_add, Nat.cast_one, ← mul_sub, mul_assoc]
        exact ⟨mul_nonneg hρ₀.le hp_m.1, mul_le_mul_of_nonneg_left hp_m.2 hρ₀.le⟩
      have hdσ : 0 ≤ σ k - σ (k + 1) ∧ σ k - σ (k + 1) ≤ σ₀ * q * (k : ℝ) ^ (-q - 1) := by
        rw [hσk1, hσk, Nat.cast_add, Nat.cast_one, ← mul_sub, mul_assoc]
        exact ⟨mul_nonneg hσ₀.le hq_m.1, mul_le_mul_of_nonneg_left hq_m.2 hσ₀.le⟩
      have hak_le1 : a k ≤ 1 := hak ▸ (rpow_anti zero_lt_one hk_one
        (by linarith)).trans_eq (Real.one_rpow (-s))
      have hζ_eq : ζ k = meritPerturbRaw a b β ρ σ μ My Mf Mgf k :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hkK)
      have hζ_nn : 0 ≤ ζ k := by
        rw [hζ_eq, meritPerturbRaw]; have hak_pos : 0 < a k := hak ▸ Real.rpow_pos_of_pos hk_pos _
        have hbk_pos : 0 < b k := hbk ▸ Real.rpow_pos_of_pos hk_pos _
        have hβ_p := (hSched.1 k).2.1; have hσB : 0 < min (σ k) μ := lt_min (hSched.1 k).2.2.2 hμ
        have h1 := hdρ.1; have h2 := hdσ.1; positivity
      have ht1 : a k * (σ k - σ (k + 1)) * (My ^ 2 / 2) ≤ C₁ * (k : ℝ) ^ (-q - 1) :=
        (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hdσ.1 hak_le1).trans hdσ.2)
          (by positivity : 0 ≤ My ^ 2 / 2)).trans_eq (by dsimp only [C₁]; ring)
      have ht2 : 2 * a k * (ρ (k + 1) - ρ k) * Mf ≤ C₂ * (k : ℝ) ^ (-s + p - 1) := by
        have h1 : a k * (ρ (k + 1) - ρ k) ≤ ρ₀ * p * (k : ℝ) ^ (-s + p - 1) := by
          rw [hak]; exact (mul_le_mul_of_nonneg_left hdρ.2 (Real.rpow_nonneg hk_pos.le _)).trans_eq
            (rpow_mul_rpow hk_pos (by ring))
        exact (le_of_eq (by ring : 2 * a k * (ρ (k + 1) - ρ k) * Mf =
          2 * Mf * (a k * (ρ (k + 1) - ρ k)))).trans
          ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by dsimp only [C₂]; ring))
      obtain ⟨hinv_βσ, hinv_σ2⟩ := inv_beta_sigma_sq hSched hp hq hk1
      have hdρ_sq : (ρ (k + 1) - ρ k) ^ 2 ≤ (ρ₀ * p) ^ 2 * (k : ℝ) ^ (2 * p - 2) := by
        simpa only [mul_pow, rpow_sq hk_pos.le, show 2 * (p - 1) = 2 * p - 2 by ring] using
          pow_le_pow_left₀ hdρ.1 hdρ.2 2
      have hdσ_sq : (σ k - σ (k + 1)) ^ 2 ≤ (σ₀ * q) ^ 2 * (k : ℝ) ^ (-2 * q - 2) := by
        simpa only [mul_pow, rpow_sq hk_pos.le, show 2 * (-q - 1) = -2 * q - 2 by ring] using
          pow_le_pow_left₀ hdσ.1 hdσ.2 2
      have hpref : b k * (1 + 2 / (β k * σ k)) * (1 / σ k ^ 2) ≤
          (1 + 2 / (β₀ * σ₀)) * (1 / σ₀ ^ 2) * (k : ℝ) ^ (-t + 2 * p + 4 * q) := by
        rw [hbk, hinv_σ2]; refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv_βσ (Real.rpow_nonneg hk_pos.le _))
          (by positivity : 0 ≤ 1 / σ₀ ^ 2 * (k : ℝ) ^ (2 * q))).trans_eq ?_
        rw [mul_assoc, mul_rpow hk_pos (rfl : 2 * p + 2 * q + 2 * q = _),
          rpow_mul_rpow hk_pos (by ring : -t + (2 * p + 2 * q + 2 * q) = -t + 2 * p + 4 * q)]
      have ht34 : 2 * b k * (1 + 2 / (β k * min (σ k) μ)) *
          (8 * (ρ (k + 1) - ρ k) ^ 2 / min (σ k) μ ^ 2 * Mgf ^ 2 +
            18 * (σ k - σ (k + 1)) ^ 2 / min (σ k) μ ^ 2 * My ^ 2) ≤
          C₃ * (k : ℝ) ^ (-t + 4 * p + 4 * q - 2) + C₄ * (k : ℝ) ^ (-t + 2 * p + 2 * q - 2) := by
        rw [min_eq_left hσμ]
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hpref zero_le_two)
          (add_le_add (mul_le_mul_of_nonneg_left hdρ_sq (by positivity : 0 ≤ 8 * Mgf ^ 2))
            (mul_le_mul_of_nonneg_left hdσ_sq (by positivity : 0 ≤ 18 * My ^ 2)))
          (by positivity) (by positivity)
        refine (le_of_eq (by ring)).trans (hmul.trans_eq ?_)
        rw [show 2 * ((1 + 2 / (β₀ * σ₀)) * (1 / σ₀ ^ 2) * (k : ℝ) ^ (-t + 2 * p + 4 * q)) *
            (8 * Mgf ^ 2 * ((ρ₀ * p) ^ 2 * (k : ℝ) ^ (2 * p - 2)) +
              18 * My ^ 2 * ((σ₀ * q) ^ 2 * (k : ℝ) ^ (-2 * q - 2))) =
            C₃ * ((k : ℝ) ^ (-t + 2 * p + 4 * q) * (k : ℝ) ^ (2 * p - 2)) +
              C₄ * ((k : ℝ) ^ (-t + 2 * p + 4 * q) * (k : ℝ) ^ (-2 * q - 2)) by
              dsimp only [C₃, C₄]; ring,
          ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos,
          show -t + 2 * p + 4 * q + (2 * p - 2) = -t + 4 * p + 4 * q - 2 by ring,
          show -t + 2 * p + 4 * q + (-2 * q - 2) = -t + 2 * p + 2 * q - 2 by ring]
      refine ⟨hζ_nn, ?_⟩; rw [hζ_eq, meritPerturbRaw]; dsimp only [U]; linarith
    · rw [show ζ k = 0 from ite_eq_right_iff.mpr fun h ↦ False.elim (hkK h)]
      exact ⟨le_rfl, by dsimp only [U, C₁, C₂, C₃, C₄]; positivity⟩
  exact ⟨fun k ↦ (hbound k).1,
    Summable.of_nonneg_of_le (fun k ↦ (hbound k).1) (fun k ↦ (hbound k).2) hU_sum⟩

private lemma eventually_merit_coeffs_le {α β ρ σ a b : ℕ → ℝ}
    {α₀ β₀ ρ₀ σ₀ s p q t L_F L_f μ : ℝ} (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q)
    (hLF : 0 ≤ L_F) (hLf : 0 ≤ L_f) (hμ : 0 < μ) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hσ₀ : 0 < σ₀)
    (hρ₀ : 0 < ρ₀) (hp : 0 < p) (hq : 0 < q) (hst : t + 4 * p + 2 * q < s) (ht : 4 * p + 4 * q < t)
    (ha : ∀ k, 1 ≤ k → a k = (k : ℝ) ^ (-s)) (hb : ∀ k, 1 ≤ k → b k = (k : ℝ) ^ (-t)) :
    ∀ᶠ k in atTop, 1 ≤ k ∧ σ k ≤ μ ∧
      a k * ((α k / 2) * (L_F + 2 * ρ k * L_f) ^ 2 * (1 - min (σ k) μ * β k)) -
          (1 / 2) * (b k * β k * min (σ k) μ) ≤ -(1 / 4) * (b k * β k * min (σ k) μ) ∧
      -a k * (1 / (2 * α k) - smoothPhiLipConst L_F L_f (ρ k) (σ k) μ / 2) +
          b k * (2 * (1 + 2 / (β k * min (σ k) μ)) *
            ((L_F + 2 * ρ k * L_f) ^ 2 / min (σ k) μ ^ 2)) ≤ -(a k / (4 * α k)) := by
  have hσ_lim := sched_tendsto_sigma hSched hq
  set Cu := α₀ * (L_F + 2 * ρ₀ * L_f) ^ 2 / (β₀ * σ₀)
  have hCu_lim : Tendsto (fun k : ℕ ↦ Cu * (k : ℝ) ^ (-(s - (t + 4 * p + 2 * q)))) atTop (𝓝 0) :=
    by simpa only [mul_zero] using
         (tendsto_rpow_neg (by linarith : 0 < s - (t + 4 * p + 2 * q))).const_mul Cu
  set Cx₁ := α₀ * ((L_F + 2 * ρ₀ * L_f) * (L_F + 2 * ρ₀ * L_f + μ) / (2 * σ₀))
  set Cx₂ := 2 * α₀ * (1 + 2 / (β₀ * σ₀)) * ((L_F + 2 * ρ₀ * L_f) ^ 2 / σ₀ ^ 2)
  have hCx_lim : Tendsto (fun k : ℕ ↦
      Cx₁ * (k : ℝ) ^ (-(s - 2 * p - q)) + Cx₂ * (k : ℝ) ^ (-(t - 4 * p - 4 * q))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_rpow_neg (by linarith : 0 < s - 2 * p - q)).const_mul Cx₁).add
        ((tendsto_rpow_neg (by linarith : 0 < t - 4 * p - 4 * q)).const_mul Cx₂)
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hσ_lim).2 μ hμ,
    (tendsto_order.mp hCu_lim).2 (1 / 2) (by norm_num),
    (tendsto_order.mp hCx_lim).2 (1 / 4) (by norm_num)] with k hk1 hσμ_lt hCu_lt hCx_lt
  have hσμ : σ k ≤ μ := hσμ_lt.le; refine ⟨hk1, hσμ, ?_, ?_⟩
  all_goals
    have hk_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_one
    obtain ⟨hαk, hβk, hσk, hρk⟩ := hSched.2 k hk1
    have hak := ha k hk1; have hbk := hb k hk1
    have hak_pos : 0 < a k := hak ▸ Real.rpow_pos_of_pos hk_pos (-s)
    have hkp_ge : (1 : ℝ) ≤ (k : ℝ) ^ p := Real.one_le_rpow hk_one hp.le
    have hLx_le : L_F + 2 * ρ k * L_f ≤ (L_F + 2 * ρ₀ * L_f) * (k : ℝ) ^ p := by
      rw [hρk]; nlinarith [mul_nonneg hρ₀.le hLf]
    have hLx_nn : 0 ≤ L_F + 2 * ρ k * L_f := by linarith [mul_nonneg (hSched.1 k).2.2.1.le hLf]
    have hLx_sq : (L_F + 2 * ρ k * L_f) ^ 2 ≤ (L_F + 2 * ρ₀ * L_f) ^ 2 * (k : ℝ) ^ (2 * p) := by
      simpa only [mul_pow, rpow_sq hk_pos.le] using pow_le_pow_left₀ hLx_nn hLx_le 2
    rw [min_eq_left hσμ]
  · have hak_le1 : a k ≤ 1 := hak ▸ (rpow_anti zero_lt_one hk_one
      (by linarith)).trans_eq (Real.one_rpow (-s))
    have h1 : a k * ((α k / 2) * (L_F + 2 * ρ k * L_f) ^ 2 * (1 - σ k * β k)) ≤
        (α k / 2) * (L_F + 2 * ρ k * L_f) ^ 2 := by
      have hα_nn := (hSched.1 k).1.le
      have h1m : 1 - σ k * β k ≤ 1 := by linarith [mul_pos (hSched.1 k).2.2.2 (hSched.1 k).2.1]
      rcases le_total 0 (1 - σ k * β k) with hs | hs
      · exact (mul_le_of_le_one_left (by positivity) hak_le1).trans
          (mul_le_of_le_one_right (by positivity) h1m)
      · exact (mul_nonpos_of_nonneg_of_nonpos hak_pos.le
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)).trans (by positivity)
    have h2 : (α k / 2) * (L_F + 2 * ρ k * L_f) ^ 2 ≤
        (1 / 2) * (α₀ * (L_F + 2 * ρ₀ * L_f) ^ 2 * (k : ℝ) ^ (-s + 2 * p)) := by
      rw [hαk]; refine (mul_le_mul_of_nonneg_left hLx_sq (by positivity)).trans_eq ?_
      rw [show (α₀ * (k : ℝ) ^ (-s) / 2) * ((L_F + 2 * ρ₀ * L_f) ^ 2 * (k : ℝ) ^ (2 * p)) =
        (1 / 2) * (α₀ * (k : ℝ) ^ (-s) * ((L_F + 2 * ρ₀ * L_f) ^ 2 * (k : ℝ) ^ (2 * p))) by ring,
        mul_rpow hk_pos (rfl : -s + 2 * p = _)]
    have hbβσ : b k * β k * σ k = β₀ * σ₀ * (k : ℝ) ^ (-t - 2 * p - 2 * q) := by
      rw [hbk, hβk, hσk, rpow_mul_rpow hk_pos (rfl : -t + (-2 * p - q) = _),
        mul_rpow hk_pos (by ring : -t + (-2 * p - q) + -q = -t - 2 * p - 2 * q)]
    have h3 : α₀ * (L_F + 2 * ρ₀ * L_f) ^ 2 * (k : ℝ) ^ (-s + 2 * p) ≤
        (1 / 2) * (b k * β k * σ k) := by
      rw [hbβσ, show α₀ * (L_F + 2 * ρ₀ * L_f) ^ 2 * (k : ℝ) ^ (-s + 2 * p) =
          (Cu * (k : ℝ) ^ (-(s - (t + 4 * p + 2 * q)))) *
            (β₀ * σ₀ * (k : ℝ) ^ (-t - 2 * p - 2 * q)) by
          rw [mul_rpow hk_pos (by ring : -(s - (t + 4 * p + 2 * q)) + (-t - 2 * p - 2 * q) =
            -s + 2 * p)]; dsimp only [Cu]
          rw [div_mul_cancel₀ _ (mul_pos hβ₀ hσ₀).ne']]
      exact mul_le_mul_of_nonneg_right hCu_lt.le (by positivity)
    linarith [h1.trans h2]
  · have hα_pos := (hSched.1 k).1
    have hLφ_le : α k * (smoothPhiLipConst L_F L_f (ρ k) (σ k) μ / 2) ≤
        Cx₁ * (k : ℝ) ^ (-(s - 2 * p - q)) := by
      rw [smoothPhiLipConst_def, min_eq_left hσμ]
      have h2_le : L_F + 2 * ρ k * L_f + σ k ≤ (L_F + 2 * ρ₀ * L_f + μ) * (k : ℝ) ^ p := by
        linarith [hLx_le, hσμ.trans (le_mul_of_one_le_right hμ.le hkp_ge)]
      have hnum_le : (L_F + 2 * ρ k * L_f) * (L_F + 2 * ρ k * L_f + σ k) ≤
          (L_F + 2 * ρ₀ * L_f) * (L_F + 2 * ρ₀ * L_f + μ) * (k : ℝ) ^ (2 * p) := by
        refine (mul_le_mul hLx_le h2_le (by linarith [(hSched.1 k).2.2.2.le])
          (mul_nonneg (by linarith [mul_nonneg hρ₀.le hLf]) (by positivity))).trans_eq ?_
        rw [mul_rpow hk_pos (by ring : p + p = 2 * p)]
      have hdiv_σ : 1 / σ k = (1 / σ₀) * (k : ℝ) ^ q := by
        rw [hσk, Real.rpow_neg hk_pos.le, div_mul_eq_div_div, div_inv_eq_mul]
      refine (le_of_eq (by ring : α k * ((L_F + 2 * ρ k * L_f) *
          (L_F + 2 * ρ k * L_f + σ k) / σ k / 2) =
        (α k / 2) * (1 / σ k) * ((L_F + 2 * ρ k * L_f) * (L_F + 2 * ρ k * L_f + σ k)))).trans
        ((mul_le_mul_of_nonneg_left hnum_le (by positivity [(hSched.1 k).2.2.2.le])).trans_eq ?_)
      rw [hαk, hdiv_σ, show α₀ * (k : ℝ) ^ (-s) / 2 * (1 / σ₀ * (k : ℝ) ^ q) =
        (α₀ / (2 * σ₀)) * ((k : ℝ) ^ (-s) * (k : ℝ) ^ q) by ring, ← Real.rpow_add hk_pos,
        mul_rpow hk_pos (by ring : -s + q + 2 * p = -(s - 2 * p - q))]
      dsimp only [Cx₁]; ring
    have hba_eq : b k * α k / a k = α₀ * (k : ℝ) ^ (-t) := by
      rw [hbk, hαk, hak]; field_simp [(Real.rpow_pos_of_pos hk_pos (-s)).ne']
    obtain ⟨hinv_βσ, hinv_σ2⟩ := inv_beta_sigma_sq hSched hp hq hk1
    have hterm2_le : (b k * α k / a k) *
        (2 * (1 + 2 / (β k * σ k)) * ((L_F + 2 * ρ k * L_f) ^ 2 / σ k ^ 2)) ≤
        Cx₂ * (k : ℝ) ^ (-(t - 4 * p - 4 * q)) := by
      rw [hba_eq, div_eq_mul_one_div ((L_F + 2 * ρ k * L_f) ^ 2), hinv_σ2]
      have hprod := mul_le_mul hinv_βσ
        (mul_le_mul_of_nonneg_right hLx_sq (by positivity : 0 ≤ (1 / σ₀ ^ 2) * (k : ℝ) ^ (2 * q)))
        (by positivity) (by positivity)
      refine (le_of_eq (by ring : α₀ * (k : ℝ) ^ (-t) * (2 * (1 + 2 / (β k * σ k)) *
          ((L_F + 2 * ρ k * L_f) ^ 2 * (1 / σ₀ ^ 2 * (k : ℝ) ^ (2 * q)))) =
        (2 * α₀ * (k : ℝ) ^ (-t)) * ((1 + 2 / (β k * σ k)) *
          ((L_F + 2 * ρ k * L_f) ^ 2 * (1 / σ₀ ^ 2 * (k : ℝ) ^ (2 * q)))))).trans
        ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq ?_)
      rw [mul_rpow hk_pos (rfl : 2 * p + 2 * q = _),
        mul_rpow hk_pos (by ring : 2 * p + 2 * q + (2 * p + 2 * q) = 4 * p + 4 * q),
        mul_rpow hk_pos (by ring : -t + (4 * p + 4 * q) = -(t - 4 * p - 4 * q))]
      dsimp only [Cx₂]; ring
    have hm := mul_le_mul_of_nonneg_left ((add_le_add hLφ_le hterm2_le).trans hCx_lt.le)
      (div_pos hak_pos hα_pos).le
    have hrew : (a k / α k) * (α k * (smoothPhiLipConst L_F L_f (ρ k) (σ k) μ / 2) +
        (b k * α k / a k) *
          (2 * (1 + 2 / (β k * σ k)) * ((L_F + 2 * ρ k * L_f) ^ 2 / σ k ^ 2))) =
        a k * (smoothPhiLipConst L_F L_f (ρ k) (σ k) μ / 2) +
          b k * (2 * (1 + 2 / (β k * σ k)) * ((L_F + 2 * ρ k * L_f) ^ 2 / σ k ^ 2)) := by
      field_simp [hα_pos.ne', hak_pos.ne']
    have hhalf : a k * (1 / (2 * α k)) - (a k / α k) * (1 / 4) = a k / (4 * α k) := by
      field_simp [hα_pos.ne']; ring
    linarith

private lemma shift_rho_sigma {α β ρ σ : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q : ℝ}
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q)
    (hσ₀ : 0 < σ₀) (hρ₀ : 0 < ρ₀) (hp : 0 < p) (hq : 0 < q) :
    (∀ n, 0 < ρ (n + 1)) ∧ (∀ n, 0 < σ (n + 1)) ∧
      (∀ n, σ (n + 2) ≤ σ (n + 1)) ∧ (∀ n, ρ (n + 1) ≤ ρ (n + 2)) := by
  refine ⟨fun n ↦ (hSched.1 (n + 1)).2.2.1, fun n ↦ (hSched.1 (n + 1)).2.2.2, fun n ↦ ?_,
    fun n ↦ ?_⟩
  · rw [(hSched.2 (n + 2) (by omega)).2.2.1, (hSched.2 (n + 1) (by omega)).2.2.1]
    exact mul_le_mul_of_nonneg_left
      (rpow_anti (by positivity) (by norm_cast; omega) (by linarith)) hσ₀.le
  · rw [(hSched.2 (n + 1) (by omega)).2.2.2, (hSched.2 (n + 2) (by omega)).2.2.2]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by norm_cast; omega) hp.le)
      hρ₀.le

private lemma summable_of_descent {V D ζ : ℕ → ℝ} {K₀ : ℕ}
    (hV_nn : ∀ k, 0 ≤ V k) (hD_nn : ∀ k, 0 ≤ D k) (hζ_nn : ∀ k, 0 ≤ ζ k) (hζ_sum : Summable ζ)
    (hstep : ∀ k ≥ K₀, V (k + 1) - V k ≤ -D k + ζ k) : Summable D := by
  rw [← summable_nat_add_iff K₀]
  have hζ' : Summable (fun n ↦ ζ (n + K₀)) := (summable_nat_add_iff K₀).mpr hζ_sum
  refine summable_of_sum_range_le (c := V K₀ + ∑' n, ζ (n + K₀)) (fun _ ↦ hD_nn _) fun N ↦ ?_
  have htel : ∑ n ∈ Finset.range N, D (n + K₀) ≤
      V K₀ - V (N + K₀) + ∑ n ∈ Finset.range N, ζ (n + K₀) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.succ_add]
      linarith [hstep (m + K₀) (Nat.le_add_left K₀ m)]
  linarith [hV_nn (N + K₀), hζ'.sum_le_tsum (Finset.range N) (fun _ _ ↦ hζ_nn _)]

private lemma sInf_rate_of_summable {u : ℕ → ℝ} {r : ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hr : 0 < r)
    (hr1 : r < 1) (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-r) * u k)) :
    (∃ C > 0, ∀ K ≥ 2, sInf (u '' Ioo 0 K) ≤ C / (K : ℝ) ^ (1 - r)) ∧
      (fun K : ℕ ↦ sInf (u '' Ioo 0 K)) =O[atTop] (fun K : ℕ ↦ 1 / (K : ℝ) ^ (1 - r)) := by
  have hterm_nn : ∀ k : ℕ, 0 ≤ (k : ℝ) ^ (-r) * u k :=
    fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (hu_nn k)
  set S := ∑' k : ℕ, (k : ℝ) ^ (-r) * u k; set C := 2 * S + 1
  have hS_nn : 0 ≤ S := tsum_nonneg hterm_nn; have hC_pos : 0 < C := by positivity
  have hrate : ∀ K ≥ 2, 0 ≤ sInf (u '' Ioo 0 K) ∧ sInf (u '' Ioo 0 K) ≤ C / (K : ℝ) ^ (1 - r) :=
    fun K hK ↦ by
      set m := sInf (u '' Ioo 0 K)
      have hbdd : BddBelow (u '' Ioo 0 K) := ⟨0, by rintro _ ⟨k, _, rfl⟩; exact hu_nn k⟩
      have hm_nn : 0 ≤ m := le_csInf ⟨u 1, 1, ⟨by omega, by omega⟩, rfl⟩
        (by rintro _ ⟨k, _, rfl⟩; exact hu_nn k)
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle_sum : ((K : ℝ) - 1) * ((K : ℝ) ^ (-r) * m) ≤ S := by
        rw [show (K : ℝ) - 1 = ((Finset.Ico 1 K).card : ℝ) by
          rw [Nat.card_Ico, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one],
          ← nsmul_eq_mul, ← Finset.sum_const]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
          (hsum.sum_le_tsum (Finset.Ico 1 K) fun j _ ↦ hterm_nn j)
        rw [Finset.mem_Ico] at hk
        exact mul_le_mul (rpow_anti (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hk.2.le)
          (by linarith)) (csInf_le hbdd ⟨k, ⟨by omega, hk.2⟩, rfl⟩) hm_nn
          (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      have hK_half : (1 / 2) * (K : ℝ) ≤ (K : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ (K : ℝ) from Nat.ofNat_le_cast.mpr hK]
      have hrpow_id : (K : ℝ) * (K : ℝ) ^ (-r) = (K : ℝ) ^ (1 - r) := by
        rw [sub_eq_add_neg, Real.rpow_add hK_pos, Real.rpow_one]
      have hm_mul : (1 / 2) * ((K : ℝ) ^ (1 - r) * m) ≤ S :=
        (le_of_eq (by rw [← hrpow_id]; ring)).trans
          ((mul_le_mul_of_nonneg_right hK_half (by positivity)).trans hle_sum)
      exact ⟨hm_nn, (le_div_iff₀ (Real.rpow_pos_of_pos hK_pos _)).mpr
        (by rw [mul_comm]; dsimp only [C]; linarith)⟩
  refine ⟨⟨C, hC_pos, fun K hK ↦ (hrate K hK).2⟩,
    Asymptotics.isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨2, fun K hK ↦ ?_⟩⟩⟩
  rw [Real.norm_of_nonneg (hrate K hK).1, Real.norm_of_nonneg (by positivity), mul_one_div]
  exact (hrate K hK).2

private lemma exists_subseq_zero_of_summable {J : ℕ → ℝ} {γ : ℝ} (hJ_nn : ∀ k, 0 ≤ J k)
    (hγ1 : γ < 1) (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-γ) * J k)) :
    ∃ kj : ℕ → ℕ, StrictMono kj ∧ Tendsto (fun j ↦ J (kj j)) atTop (𝓝 0) := by
  have hfreq : ∀ δ > 0, ∃ᶠ k in atTop, J k < δ := fun δ hδ ↦ by
    by_contra hnot; rw [Filter.not_frequently] at hnot
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hnot.mono fun _ hk ↦ not_lt.mp hk)
    have hdom : Summable (fun n : ℕ ↦ ((n + N : ℕ) : ℝ) ^ (-γ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (fun n ↦ (le_div_iff₀ hδ).mpr (by
          linarith [mul_le_mul_of_nonneg_left (hN (n + N) (Nat.le_add_left N n))
            (Real.rpow_nonneg (Nat.cast_nonneg (n + N)) (-γ))]))
        (((summable_nat_add_iff N).mpr hsum).div_const δ)
    exact (Real.summable_nat_rpow.mp ((summable_nat_add_iff N).mp hdom)).not_ge (by linarith)
  have hex : ∀ (j n : ℕ), ∃ k ≥ n, J k < 1 / ((j : ℝ) + 1) := fun j n ↦
    Filter.frequently_atTop.mp (hfreq _ (by positivity)) n
  let kj : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
    (fun j prev ↦ Classical.choose (hex (j + 1) (prev + 1)))
  refine ⟨kj, strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex (j + 1) (kj j + 1))).1,
    squeeze_zero (fun j ↦ hJ_nn (kj j)) (fun j ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  cases j with
  | zero => exact (Classical.choose_spec (hex 0 0)).2.le
  | succ m => exact (Classical.choose_spec (hex (m + 1) (kj m + 1))).2.le

private lemma liminf_ereal_eq_zero_of_subseq {R : ℕ → ℝ} (hR_nn : ∀ k, 0 ≤ R k)
    {kj : ℕ → ℕ} (hkj : StrictMono kj) (hlim : Tendsto (fun j ↦ R (kj j)) atTop (𝓝 0)) :
    Filter.liminf (fun k ↦ (R k : EReal)) atTop = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← forall_gt_iff_le]; intro c hc
    obtain ⟨z, hz_pos, hz_lt⟩ := exists_between hc
    induction z using EReal.rec with
    | bot => exact (not_lt_bot hz_pos).elim
    | coe a =>
      obtain ⟨N, hN⟩ :=
        eventually_atTop.mp ((tendsto_order.mp hlim).2 a (EReal.coe_lt_coe_iff.mp hz_pos))
      exact (liminf_le_of_frequently_le' (u := fun k ↦ (R k : EReal))
        (Filter.frequently_atTop.mpr fun n ↦
          ⟨kj (max n N), (le_max_left n N).trans (hkj.id_le _),
            EReal.coe_le_coe_iff.mpr (hN _ (le_max_right n N)).le⟩)).trans_lt hz_lt
    | top => exact (not_top_lt hz_lt).elim
  · rw [le_liminf_iff]; intro c hc
    exact Eventually.of_forall fun k ↦ hc.trans_le (EReal.coe_le_coe_iff.mpr (hR_nn k))

end PowerLawAndSeriesHelpers

/-! ### Merit-function descent, non-asymptotic rates, and subsequence approximate stationarity -/

section SipbaAnalysis

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}

/-- Automatic lower boundedness of the pessimistic value function `φ` on bounded convex `X`. -/
theorem bddBelow_pboValue_of_isBounded (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) : BddBelow ((pboValue F f Y) '' X) := by
  by_cases hX_ne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX_ne; obtain ⟨y₀, hy₀_sol⟩ := hf.sol_nonempty x₀ hx₀
    obtain ⟨D, hD_bdd, hD_inter⟩ := hf.sol_bdd_intersect X Subset.rfl hX_bdd
    obtain ⟨R_X, hR_X⟩ := hX_bdd.subset_closedBall x₀
    obtain ⟨R_D, hR_D⟩ := hD_bdd.subset_closedBall y₀
    set G := gradient (uncurryLp F); set p₀ := WithLp.toLp 2 (x₀, y₀)
    have hp₀ : p₀ ∈ prodSetLp X Y := ⟨hx₀, hy₀_sol.1⟩
    set R := max R_X 0 + max R_D 0; have hR_nn : 0 ≤ R := by positivity
    have hlg : PaperLib.Optimization.IsLipschitzGradOn L_F (uncurryLp F) G (prodSetLp X Y) :=
      PaperLib.Optimization.isLipschitzGradOn_iff.mpr
        ⟨hF.L_nonneg, fun q _ ↦ hasFDerivAt_uncurryLp hF.contDiff q, hF.grad_lip⟩
    refine ⟨F x₀ y₀ - ‖G p₀‖ * R - L_F / 2 * R ^ 2, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨yHat, hyHat_sol, hyHat_D⟩ := hD_inter x hx
    set p := WithLp.toLp 2 (x, yHat); have hp : p ∈ prodSetLp X Y := ⟨hx, hyHat_sol.1⟩
    have hdX := (Metric.mem_closedBall.mp (hR_X hx)).trans (le_max_left R_X 0)
    have hdD := (Metric.mem_closedBall.mp (hR_D hyHat_D)).trans (le_max_left R_D 0)
    rw [dist_eq_norm] at hdX hdD
    have hdp : ‖p - p₀‖ ≤ R := (norm_toLp_prod_le (x - x₀) (yHat - y₀)).trans (add_le_add hdX hdD)
    have hqs := hlg.abs_sub_sub_inner_le (Optimization.convex_prodSetLp hX_conv hY_conv) hp₀ hp
    change |F x yHat - F x₀ y₀ - ⟪G p₀, p - p₀⟫_ℝ| ≤ L_F / 2 * ‖p - p₀‖ ^ 2 at hqs
    have hcs := (abs_real_inner_le_norm (G p₀) (p - p₀)).trans
      (mul_le_mul_of_nonneg_left hdp (norm_nonneg _))
    linarith [neg_le_of_abs_le hqs, neg_le_of_abs_le hcs,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdp 2)
        (by linarith [hF.L_nonneg] : 0 ≤ L_F / 2), eval_le_pboValue hY_cl hF hf hx hyHat_sol]
  · exact ⟨0, by rintro _ ⟨x, hx, _⟩; exact False.elim (hX_ne ⟨x, hx⟩)⟩

/-- Eventual dynamic merit-function descent for SiPBA under power-law parameter schedules when
`β₀ / σ₀ < sipbaRatioThreshold L_F L_f ρ₀ μ`. -/
theorem sipbaMerit_descent_of_ratio_lt {α β ρ σ a b : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q t φLow : ℝ}
    {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hσ₀ : 0 < σ₀) (hρ₀ : 0 < ρ₀) (hp : 0 < p) (hq : 0 < q) (hst : t + 4 * p + 2 * q < s)
    (ht : 4 * p + 4 * q < t) (hp1 : p < 1) (hratio : β₀ / σ₀ < sipbaRatioThreshold L_F L_f ρ₀ μ)
    (ha : ∀ k, 1 ≤ k → a k = (k : ℝ) ^ (-s)) (hb : ∀ k, 1 ≤ k → b k = (k : ℝ) ^ (-t))
    (hφLow : ∀ k, φLow ≤ smoothPhi F f Y (ρ k) (σ k) (xSeq k)) :
    ∃ ζ : ℕ → ℝ, (∀ k, 0 ≤ ζ k) ∧ Summable ζ ∧ ∀ᶠ k in atTop,
      sipbaMerit F f Y ρ σ a b φLow xSeq ySeq zSeq (k + 1) -
          sipbaMerit F f Y ρ σ a b φLow xSeq ySeq zSeq k ≤
        -(a k / (4 * α k)) * ‖xSeq (k + 1) - xSeq k‖ ^ 2 -
          (1 / 4) * (b k * β k * min (σ k) μ) *
            ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2 + ζ k := by
  have hX_cl := hX_comp.isClosed; have hX_bdd := hX_comp.isBounded
  set ρ' : ℕ → ℝ := fun n ↦ ρ (n + 1); set σ' : ℕ → ℝ := fun n ↦ σ (n + 1)
  have hSeq' := hSeq.shift hX_cl hX_conv hY_cl hY_conv 1
  obtain ⟨hρ'_pos, hσ'_pos, hσ'_anti, hρ'_mono⟩ := shift_rho_sigma hSched hσ₀ hρ₀ hp hq
  set My := saddleBoundMy X Y F f ρ' σ'; set Mf := saddleBoundMf X Y F f ρ' σ'
  set Mgf := saddleBoundMgradF X Y F f ρ' σ'
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (eventually_merit_coeffs_le hSched hF.L_nonneg
    hf.L_nonneg hF.mu_pos hα₀ hβ₀ hσ₀ hρ₀ hp hq hst ht ha hb)
  obtain ⟨hζ_nn, hζ_sum⟩ := summable_meritPerturb (My := My) (Mgf := Mgf) hSched hβ₀ hσ₀ hρ₀
    hF.mu_pos hp hq hst ht hp1 ha hb (saddleBoundMf_nonneg X Y F f ρ' σ')
    (fun k hk ↦ ⟨(hK₀ k hk).1, (hK₀ k hk).2.1⟩)
  refine ⟨_, hζ_nn, hζ_sum, eventually_atTop.mpr ⟨K₀, fun k hkK ↦ ?_⟩⟩
  obtain ⟨hk1, hσμ, hu_coeff, hx_coeff⟩ := hK₀ k hkK
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hkK)]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  have hβ_lt := beta_lt_contraction hSched hF.L_nonneg hf.L_nonneg hF.mu_pos hσ₀ hρ₀ hp hratio
    hk1 hσμ
  have hval := sipba_value_step hX_cl hX_conv hX_bdd hY_cl hY_conv hF hf hSeq'
    hρ'_pos hσ'_pos hσ'_anti (hρ'_mono n) (hSched.1 (n + 1)).1 (hSched.1 (n + 1)).2.1 hβ_lt
  have htrk := sipba_tracking_error_step hX_cl hX_conv hX_bdd hY_cl hY_conv hF hf hSeq'
    hρ'_pos hσ'_pos hσ'_anti (hρ'_mono n) (hSched.1 (n + 1)).2.1 hβ_lt
  set k := n + 1; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hak_nn : 0 ≤ a k := by rw [ha k hk1]; positivity
  have hbk_nn : 0 ≤ b k := by rw [hb k hk1]; positivity
  have ha_anti : a (k + 1) ≤ a k := ha (k + 1) (by omega) ▸ ha k hk1 ▸
    rpow_anti hk_pos (by norm_cast; omega) (by linarith)
  have hb_anti : b (k + 1) ≤ b k := hb (k + 1) (by omega) ▸ hb k hk1 ▸
    rpow_anti hk_pos (by norm_cast; omega) (by linarith)
  set φ_k := smoothPhi F f Y (ρ k) (σ k) (xSeq k)
  set φ_n := smoothPhi F f Y (ρ (k + 1)) (σ (k + 1)) (xSeq (k + 1))
  set dx_sq := ‖xSeq (k + 1) - xSeq k‖ ^ 2
  set du_k := ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2
  set du_n := ‖WithLp.toLp 2 (ySeq (k + 1), zSeq (k + 1)) -
    uStar F f Y (ρ (k + 1)) (σ (k + 1)) (xSeq (k + 1))‖ ^ 2
  have hV_step : sipbaMerit F f Y ρ σ a b φLow xSeq ySeq zSeq (k + 1) -
      sipbaMerit F f Y ρ σ a b φLow xSeq ySeq zSeq k ≤ a k * (φ_n - φ_k) + b k * (du_n - du_k) := by
    rw [sipbaMerit_apply, sipbaMerit_apply]
    change a (k + 1) * (φ_n - φLow) + b (k + 1) * du_n - (a k * (φ_k - φLow) + b k * du_k) ≤ _
    linarith [mul_le_mul_of_nonneg_right ha_anti (sub_nonneg.mpr (hφLow (k + 1))),
      mul_le_mul_of_nonneg_right hb_anti (by dsimp only [du_n]; positivity : 0 ≤ du_n)]
  rw [meritPerturbRaw]
  change _ ≤ -(a k / (4 * α k)) * dx_sq - (1 / 4) * (b k * β k * min (σ k) μ) * du_k + _
  change φ_n - φ_k + _ * dx_sq ≤ _ at hval; change du_n - du_k ≤ _ at htrk
  linarith [mul_le_mul_of_nonneg_left hval hak_nn, mul_le_mul_of_nonneg_left htrk hbk_nn,
    mul_le_mul_of_nonneg_right hx_coeff (sq_nonneg ‖xSeq (k + 1) - xSeq k‖),
    mul_le_mul_of_nonneg_right hu_coeff
      (sq_nonneg ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖)]

/-- Existential small-ratio wrapper for `sipbaMerit_descent_of_ratio_lt`. -/
theorem exists_ratio_sipbaMerit_descent {ρ₀ : ℝ} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) (hρ₀ : 0 < ρ₀) :
    ∃ δ > 0, ∀ {α β ρ σ a b : ℕ → ℝ} {α₀ β₀ σ₀ s p q t φLow : ℝ} {xSeq : ℕ → E₁}
      {ySeq zSeq : ℕ → E₂},
      IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq → IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q →
      0 < α₀ → 0 < β₀ → 0 < σ₀ → 0 < p → 0 < q → t + 4 * p + 2 * q < s → 4 * p + 4 * q < t →
      p < 1 → β₀ / σ₀ < δ → (∀ k, 1 ≤ k → a k = (k : ℝ) ^ (-s)) →
      (∀ k, 1 ≤ k → b k = (k : ℝ) ^ (-t)) → (∀ k, φLow ≤ smoothPhi F f Y (ρ k) (σ k) (xSeq k)) →
      ∃ ζ : ℕ → ℝ, (∀ k, 0 ≤ ζ k) ∧ Summable ζ ∧ ∀ᶠ k in atTop,
        sipbaMerit F f Y ρ σ a b φLow xSeq ySeq zSeq (k + 1) -
            sipbaMerit F f Y ρ σ a b φLow xSeq ySeq zSeq k ≤
          -(a k / (4 * α k)) * ‖xSeq (k + 1) - xSeq k‖ ^ 2 -
            (1 / 4) * (b k * β k * min (σ k) μ) *
              ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2 + ζ k :=
  ⟨sipbaRatioThreshold L_F L_f ρ₀ μ, sipbaRatioThreshold_pos hF.L_nonneg hf.L_nonneg hρ₀ hF.mu_pos,
    fun hSeq hSched hα₀ hβ₀ hσ₀ hp hq hst ht hp1 hratio ha hb hφLow ↦
      sipbaMerit_descent_of_ratio_lt hX_comp hX_conv hY_cl hY_conv hF hf hSeq hSched
        hα₀ hβ₀ hσ₀ hρ₀ hp hq hst ht hp1 hratio ha hb hφLow⟩

private lemma merit_summable_and_proj {α β ρ σ : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q : ℝ}
    {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q)
    (hbdd : BddBelow ((pboValue F f Y) '' X))
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hσ₀ : 0 < σ₀) (hρ₀ : 0 < ρ₀) (hs_half : s < 1 / 2) (hp : 0 < p)
    (hq : 0 < q) (hpq_s : 8 * p + 8 * q ≤ s) (hratio : β₀ / σ₀ < sipbaRatioThreshold L_F L_f ρ₀ μ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 * s) * (‖xSeq (k + 1) - xSeq k‖ ^ 2 / α k ^ 2)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(6 * p + 7 * q)) *
        ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2) ∧
      ∀ᶠ k in atTop, ‖xSeq k - Optimization.metricProj X
          (xSeq k - α k • gradSmoothPhi F f Y (ρ k) (σ k) (xSeq k))‖ / α k ≤
        ‖xSeq (k + 1) - xSeq k‖ / α k + (L_F + 2 * ρ k * L_f) *
          ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ := by
  have hX_cl := hX_comp.isClosed; have hX_bdd := hX_comp.isBounded; have hp1 : p < 1 := by linarith
  set t := 4 * p + 5 * q; set a := meritWeight s; set b := meritWeight t
  have hσ_lim := sched_tendsto_sigma hSched hq
  obtain ⟨φLow, hφLow_all⟩ := exists_lowerBound_smoothPhi_seq hX_conv hX_bdd hY_cl hY_conv hF hf
    (fun k ↦ (hSched.1 k).2.2.1) (fun k ↦ (hSched.1 k).2.2.2) hσ_lim hbdd
  have hφLow : ∀ k, φLow ≤ smoothPhi F f Y (ρ k) (σ k) (xSeq k) :=
    hφLow_all xSeq (fun k ↦ (mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq k).1)
  obtain ⟨ζ, hζ_nn, hζ_sum, hdesc_ev⟩ := sipbaMerit_descent_of_ratio_lt hX_comp hX_conv
    hY_cl hY_conv hF hf hSeq hSched hα₀ hβ₀ hσ₀ hρ₀ hp hq
    (by linarith : t + 4 * p + 2 * q < s) (by linarith : 4 * p + 4 * q < t) hp1 hratio
    (fun _ hk ↦ meritWeight_of_one_le s hk) (fun _ hk ↦ meritWeight_of_one_le t hk) hφLow
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hdesc_ev
  set D : ℕ → ℝ := fun k ↦ (a k / (4 * α k)) * ‖xSeq (k + 1) - xSeq k‖ ^ 2 +
    (1 / 4) * (b k * β k * min (σ k) μ) *
      ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2
  have hD_nn : ∀ k, 0 ≤ D k := fun k ↦ by
    dsimp only [D]; have hα_p := (hSched.1 k).1; have hβ_p := (hSched.1 k).2.1
    have hσ_p := lt_min (hSched.1 k).2.2.2 hF.mu_pos
    have ha_p := meritWeight_pos s k; have hb_p := meritWeight_pos t k; positivity
  have hD_sum : Summable D := summable_of_descent
    (fun k ↦ sipbaMerit_nonneg (meritWeight_pos s k).le (meritWeight_pos t k).le (hφLow k))
    hD_nn hζ_nn hζ_sum (fun k hk ↦ (hK₀ k hk).trans_eq (by dsimp only [D]; ring))
  have hDx_sum :
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 * s) * (‖xSeq (k + 1) - xSeq k‖ ^ 2 / α k ^ 2)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (div_nonneg (sq_nonneg _) (sq_nonneg _))) (fun n ↦ ?_)
      (((summable_nat_add_iff 1).mpr hD_sum).mul_left (4 / α₀))
    set k := n + 1; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hαk := (hSched.2 k (by omega)).1; have hak := meritWeight_of_one_le s (by omega : 1 ≤ k)
    have hrp : (k : ℝ) ^ (-2 * s) = (k : ℝ) ^ (-s) * (k : ℝ) ^ (-s) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hid : (k : ℝ) ^ (-2 * s) * (‖xSeq (k + 1) - xSeq k‖ ^ 2 / α k ^ 2) =
        (4 / α₀) * ((a k / (4 * α k)) * ‖xSeq (k + 1) - xSeq k‖ ^ 2) := by
      change _ = (4 / α₀) * ((meritWeight s k / (4 * α k)) * _)
      rw [hak, hαk, hrp]; field_simp [hα₀.ne', (Real.rpow_pos_of_pos hk_pos (-s)).ne']
    rw [hid]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hβ_p := (hSched.1 k).2.1; have hσ_p := lt_min (hSched.1 k).2.2.2 hF.mu_pos
    have hb_p := meritWeight_pos t k
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((tendsto_order.mp hσ_lim).2 μ hF.mu_pos))
  have hDu_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(6 * p + 7 * q)) *
      ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2) := by
    rw [← summable_nat_add_iff K₁]
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
      (fun n ↦ ?_) (((summable_nat_add_iff K₁).mpr hD_sum).mul_left (4 / (β₀ * σ₀)))
    set k := n + K₁; obtain ⟨hk1, hσμ_lt⟩ := hK₁ k (Nat.le_add_left K₁ n)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    obtain ⟨_, hβk, hσk, _⟩ := hSched.2 k hk1; have hbk := meritWeight_of_one_le t hk1
    have hrp : (k : ℝ) ^ (-(6 * p + 7 * q)) =
        (k : ℝ) ^ (-t) * (k : ℝ) ^ (-2 * p - q) * (k : ℝ) ^ (-q) := by
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; dsimp only [t]; ring
    have hid : (k : ℝ) ^ (-(6 * p + 7 * q)) *
        ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2 =
        (4 / (β₀ * σ₀)) * ((1 / 4) * (b k * β k * min (σ k) μ) *
          ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2) := by
      change _ = (4 / (β₀ * σ₀)) * ((1 / 4) * (meritWeight t k * β k * min (σ k) μ) * _)
      rw [min_eq_left hσμ_lt.le, hbk, hβk, hσk, hrp]; field_simp [hβ₀.ne', hσ₀.ne']
    rw [hid]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hα_p := (hSched.1 k).1; have ha_p := meritWeight_pos s k
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (sq_nonneg _))
  refine ⟨hDx_sum, hDu_sum, eventually_atTop.mpr ⟨K₁, fun k hk ↦ ?_⟩⟩
  obtain ⟨hk1, hσμ_lt⟩ := hK₁ k hk
  have hm_k := mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq k
  have hm_k1 := mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq (k + 1)
  obtain ⟨hα_pos, hβ_pos, hρ_pos, hσ_pos⟩ := hSched.1 k
  have hβ_lt := beta_lt_contraction hSched hF.L_nonneg hf.L_nonneg hF.mu_pos hσ₀ hρ₀ hp hratio
    hk1 hσμ_lt.le
  set gk := gradSmoothPhi F f Y (ρ k) (σ k) (xSeq k)
  set dx := sipbaDirX F f (ρ k) (xSeq k) (ySeq (k + 1)) (zSeq (k + 1))
  set pk := Optimization.metricProj X (xSeq k - α k • gk)
  have hlip := (Optimization.lipschitzWith_one_metricProj X).dist_le_mul
    (xSeq k - α k • dx) (xSeq k - α k • gk)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← sipbaNextX_def, ← hSeq.x_succ k,
    show (xSeq k - α k • dx) - (xSeq k - α k • gk) = α k • (gk - dx) by module,
    norm_smul, Real.norm_of_nonneg hα_pos.le] at hlip
  have htri : ‖xSeq k - pk‖ ≤ ‖xSeq (k + 1) - xSeq k‖ + α k * ‖gk - dx‖ := by
    rw [norm_sub_rev (xSeq (k + 1)) (xSeq k)]
    exact ((congrArg norm (by abel : xSeq k - pk = (xSeq k - xSeq (k + 1)) +
      (xSeq (k + 1) - pk))).trans_le (norm_add_le _ _)).trans (add_le_add le_rfl hlip)
  have hdiv : ‖xSeq k - pk‖ / α k ≤ ‖xSeq (k + 1) - xSeq k‖ / α k + ‖gk - dx‖ :=
    (div_le_div_of_nonneg_right htri hα_pos.le).trans_eq (by field_simp [hα_pos.ne'])
  have hg_dx := norm_gradSmoothPhi_sub_sipbaDirX_le hY_cl hY_conv hF hf hρ_pos hσ_pos
    hm_k.1 hm_k1.2.1 hm_k1.2.2
  have hu_sq := (norm_sipbaU_sub_uStar_sq_le hX_cl hX_conv hY_cl hY_conv hF hf hSeq
    hρ_pos hσ_pos hβ_pos hβ_lt).trans (mul_le_of_le_one_left (sq_nonneg _)
    (by linarith [mul_pos (lt_min hσ_pos hF.mu_pos) hβ_pos]))
  have hu_le : ‖WithLp.toLp 2 (ySeq (k + 1), zSeq (k + 1)) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ≤
      ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (ySeq (k + 1), zSeq (k + 1)) -
      uStar F f Y (ρ k) (σ k) (xSeq k)),
      norm_nonneg (WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k))]
  exact hdiv.trans (add_le_add le_rfl (hg_dx.trans (mul_le_mul_of_nonneg_left hu_le
    (by linarith [hF.L_nonneg, mul_nonneg hρ_pos.le hf.L_nonneg]))))

/-- Extraction of a common strictly increasing subsequence along which the projected-gradient
stationarity residual, the penalty-scaled tracking error, and the unscaled tracking error all
converge to `0`. -/
theorem exists_subseq_sipba_stationary {α β ρ σ : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q : ℝ}
    {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q)
    (hbdd : BddBelow ((pboValue F f Y) '' X))
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hσ₀ : 0 < σ₀) (hρ₀ : 0 < ρ₀) (hs_half : s < 1 / 2) (hp : 0 < p)
    (hq : 0 < q) (hpq_s : 8 * p + 8 * q ≤ s) (hratio : β₀ / σ₀ < sipbaRatioThreshold L_F L_f ρ₀ μ) :
    ∃ kj : ℕ → ℕ, StrictMono kj ∧
      Tendsto (fun j ↦ ‖xSeq (kj j) - Optimization.metricProj X
          (xSeq (kj j) - α (kj j) • gradSmoothPhi F f Y (ρ (kj j)) (σ (kj j)) (xSeq (kj j)))‖ /
        α (kj j)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ (L_F + 2 * ρ (kj j) * L_f) *
        ‖WithLp.toLp 2 (ySeq (kj j), zSeq (kj j)) -
          uStar F f Y (ρ (kj j)) (σ (kj j)) (xSeq (kj j))‖) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ‖WithLp.toLp 2 (ySeq (kj j), zSeq (kj j)) -
        uStar F f Y (ρ (kj j)) (σ (kj j)) (xSeq (kj j))‖) atTop (𝓝 0) := by
  obtain ⟨hDx_sum, hDu_sum, hproj_ev⟩ := merit_summable_and_proj hX_comp hX_conv
    hY_cl hY_conv hF hf hSeq hSched hbdd hα₀ hβ₀ hσ₀ hρ₀ hs_half hp hq hpq_s hratio
  set Dx : ℕ → ℝ := fun k ↦ ‖xSeq (k + 1) - xSeq k‖ ^ 2 / α k ^ 2
  set Du : ℕ → ℝ := fun k ↦ ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2
  set J : ℕ → ℝ := fun k ↦ Dx k + ((L_F + 2 * ρ k * L_f) ^ 2 + 1) * Du k
  set γ := max (2 * s) (8 * p + 7 * q)
  have hJ_nn : ∀ k, 0 ≤ J k := fun k ↦ add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (by positivity) (sq_nonneg _))
  have hJ_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-γ) * J k) := by
    rw [← summable_nat_add_iff 1]; set Cw := (L_F + 2 * ρ₀ * L_f) ^ 2 + 1
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hJ_nn _)) (fun n ↦ ?_)
      (((summable_nat_add_iff 1).mpr hDx_sum).add
        (((summable_nat_add_iff 1).mpr hDu_sum).mul_left Cw))
    set k := n + 1; have hk1 : 1 ≤ k := by omega
    have hk_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_one
    have hkp_ge : (1 : ℝ) ≤ (k : ℝ) ^ p := Real.one_le_rpow hk_one hp.le
    have hkp2_ge : (1 : ℝ) ≤ (k : ℝ) ^ (2 * p) := Real.one_le_rpow hk_one (by linarith)
    have hLx_le : L_F + 2 * ρ k * L_f ≤ (L_F + 2 * ρ₀ * L_f) * (k : ℝ) ^ p := by
      rw [(hSched.2 k hk1).2.2.2]; nlinarith [hF.L_nonneg, mul_nonneg hρ₀.le hf.L_nonneg]
    have hLx_sq : (L_F + 2 * ρ k * L_f) ^ 2 + 1 ≤ Cw * (k : ℝ) ^ (2 * p) := by
      have hsq : (L_F + 2 * ρ k * L_f) ^ 2 ≤ (L_F + 2 * ρ₀ * L_f) ^ 2 * (k : ℝ) ^ (2 * p) := by
        simpa only [mul_pow, rpow_sq hk_pos.le] using pow_le_pow_left₀
          (by linarith [hF.L_nonneg, mul_nonneg (hSched.1 k).2.2.1.le hf.L_nonneg]) hLx_le 2
      dsimp only [Cw]; linarith
    have hr1 : (k : ℝ) ^ (-γ) ≤ (k : ℝ) ^ (-2 * s) :=
      Real.rpow_le_rpow_of_exponent_le hk_one (by linarith [le_max_left (2 * s) (8 * p + 7 * q)])
    have hr2 : (k : ℝ) ^ (-γ) * (k : ℝ) ^ (2 * p) ≤ (k : ℝ) ^ (-(6 * p + 7 * q)) := by
      rw [← Real.rpow_add hk_pos]
      exact Real.rpow_le_rpow_of_exponent_le hk_one
        (by linarith [le_max_right (2 * s) (8 * p + 7 * q)])
    change (k : ℝ) ^ (-γ) * (Dx k + ((L_F + 2 * ρ k * L_f) ^ 2 + 1) * Du k) ≤ _
    rw [mul_add]; refine add_le_add (mul_le_mul_of_nonneg_right hr1 (div_nonneg (sq_nonneg _)
      (sq_nonneg _))) ?_
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLx_sq (sq_nonneg _))
      (Real.rpow_nonneg hk_pos.le _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)) (by positivity))
  obtain ⟨kj, hkj_mono, hJ_lim⟩ := exists_subseq_zero_of_summable hJ_nn
    (max_lt (by linarith) (by linarith)) hJ_sum
  have hsqrt_lim : Tendsto (fun j ↦ Real.sqrt (J (kj j))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hJ_lim
  have h2sqrt_lim : Tendsto (fun j ↦ 2 * Real.sqrt (J (kj j))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsqrt_lim.const_mul 2
  have hJ_parts : ∀ k : ℕ, ‖xSeq (k + 1) - xSeq k‖ / α k ≤ Real.sqrt (J k) ∧
      (L_F + 2 * ρ k * L_f) *
        ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ≤ Real.sqrt (J k) ∧
      ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ≤ Real.sqrt (J k) :=
    fun k ↦ by
      have hDx_nn : 0 ≤ Dx k := div_nonneg (sq_nonneg _) (sq_nonneg _)
      refine ⟨Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_⟩
      · rw [div_pow]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))
      · rw [mul_pow]; exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (sq_nonneg _)).trans (le_add_of_nonneg_left hDx_nn)
      · exact (le_mul_of_one_le_left (sq_nonneg _)
          (le_add_of_nonneg_left (sq_nonneg _))).trans (le_add_of_nonneg_left hDx_nn)
  exact ⟨kj, hkj_mono,
    squeeze_zero' (Eventually.of_forall fun j ↦ div_nonneg (norm_nonneg _) (hSched.1 (kj j)).1.le)
      ((hkj_mono.tendsto_atTop.eventually hproj_ev).mono fun j hj ↦
        hj.trans ((add_le_add (hJ_parts (kj j)).1 (hJ_parts (kj j)).2.1).trans_eq (by ring)))
      h2sqrt_lim,
    squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg
      (by linarith [hF.L_nonneg, mul_nonneg (hSched.1 (kj j)).2.2.1.le hf.L_nonneg])
      (norm_nonneg _)) (Eventually.of_forall fun j ↦ (hJ_parts (kj j)).2.1) hsqrt_lim,
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun j ↦ (hJ_parts (kj j)).2.2) hsqrt_lim⟩

/-- Non-asymptotic best-iterate convergence rates and extended-real `liminf = 0` stationarity and
tracking-error guarantees for SiPBA on general real Hilbert spaces when
`β₀ / σ₀ < sipbaRatioThreshold L_F L_f ρ₀ μ`. -/
theorem sipba_convergence_of_ratio_lt {α β ρ σ : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q : ℝ}
    {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q)
    (hbdd : BddBelow ((pboValue F f Y) '' X))
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hσ₀ : 0 < σ₀) (hρ₀ : 0 < ρ₀) (hs_half : s < 1 / 2) (hp : 0 < p)
    (hq : 0 < q) (hpq_s : 8 * p + 8 * q ≤ s) (hratio : β₀ / σ₀ < sipbaRatioThreshold L_F L_f ρ₀ μ) :
    ((∃ C₁ > 0, ∀ K ≥ 2, sInf ((fun k ↦ ‖xSeq (k + 1) - xSeq k‖ ^ 2 / α k ^ 2) '' Ioo 0 K) ≤
        C₁ / (K : ℝ) ^ (1 - 2 * s)) ∧
      (fun K : ℕ ↦ sInf ((fun k ↦ ‖xSeq (k + 1) - xSeq k‖ ^ 2 / α k ^ 2) '' Ioo 0 K)) =O[atTop]
        (fun K : ℕ ↦ 1 / (K : ℝ) ^ (1 - 2 * s))) ∧
    ((∃ C₂ > 0, ∀ K ≥ 2, sInf ((fun k ↦ ‖WithLp.toLp 2 (ySeq k, zSeq k) -
          uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2) '' Ioo 0 K) ≤ C₂ / (K : ℝ) ^ (1 - 6 * p - 7 * q)) ∧
      (fun K : ℕ ↦ sInf ((fun k ↦ ‖WithLp.toLp 2 (ySeq k, zSeq k) -
        uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2) '' Ioo 0 K)) =O[atTop]
        (fun K : ℕ ↦ 1 / (K : ℝ) ^ (1 - 6 * p - 7 * q))) ∧
    Filter.liminf (fun k ↦ ((‖xSeq k - Optimization.metricProj X
        (xSeq k - α k • gradSmoothPhi F f Y (ρ k) (σ k) (xSeq k))‖ / α k : ℝ) : EReal))
      atTop = 0 ∧
    Filter.liminf (fun k ↦
      ((‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ : ℝ) : EReal))
      atTop = 0 := by
  obtain ⟨hDx_sum, hDu_sum, _⟩ := merit_summable_and_proj hX_comp hX_conv hY_cl hY_conv
    hF hf hSeq hSched hbdd hα₀ hβ₀ hσ₀ hρ₀ hs_half hp hq hpq_s hratio
  obtain ⟨kj, hkj, hRx_lim, _, hRu_lim⟩ := exists_subseq_sipba_stationary hX_comp hX_conv
    hY_cl hY_conv hF hf hSeq hSched hbdd hα₀ hβ₀ hσ₀ hρ₀ hs_half hp hq hpq_s hratio
  have hrate1 := sInf_rate_of_summable (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    (by linarith : 0 < 2 * s) (by linarith : 2 * s < 1) (by simpa only [neg_mul] using hDx_sum)
  have hrate2 := sInf_rate_of_summable (fun _ ↦ sq_nonneg _) (by linarith : 0 < 6 * p + 7 * q)
    (by linarith : 6 * p + 7 * q < 1) hDu_sum
  rw [show 1 - (6 * p + 7 * q) = 1 - 6 * p - 7 * q by ring] at hrate2
  exact ⟨hrate1, hrate2,
    liminf_ereal_eq_zero_of_subseq
      (fun k ↦ div_nonneg (norm_nonneg _) (hSched.1 k).1.le) hkj hRx_lim,
    liminf_ereal_eq_zero_of_subseq (fun _ ↦ norm_nonneg _) hkj hRu_lim⟩

/-- Existential small-ratio wrapper for `sipba_convergence_of_ratio_lt`. -/
theorem exists_ratio_sipba_convergence {ρ₀ : ℝ} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) (hbdd : BddBelow ((pboValue F f Y) '' X)) (hρ₀ : 0 < ρ₀) :
    ∃ δ > 0, ∀ {α β ρ σ : ℕ → ℝ} {α₀ β₀ σ₀ s p q : ℝ} {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂},
      IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq → IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q →
      0 < α₀ → 0 < β₀ → 0 < σ₀ → s < 1 / 2 → 0 < p → 0 < q → 8 * p + 8 * q ≤ s → β₀ / σ₀ < δ →
      ((∃ C₁ > 0, ∀ K ≥ 2, sInf ((fun k ↦ ‖xSeq (k + 1) - xSeq k‖ ^ 2 / α k ^ 2) '' Ioo 0 K) ≤
          C₁ / (K : ℝ) ^ (1 - 2 * s)) ∧
        (fun K : ℕ ↦ sInf ((fun k ↦ ‖xSeq (k + 1) - xSeq k‖ ^ 2 / α k ^ 2) '' Ioo 0 K)) =O[atTop]
          (fun K : ℕ ↦ 1 / (K : ℝ) ^ (1 - 2 * s))) ∧
      ((∃ C₂ > 0, ∀ K ≥ 2, sInf ((fun k ↦ ‖WithLp.toLp 2 (ySeq k, zSeq k) -
            uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2) '' Ioo 0 K) ≤
            C₂ / (K : ℝ) ^ (1 - 6 * p - 7 * q)) ∧
        (fun K : ℕ ↦ sInf ((fun k ↦ ‖WithLp.toLp 2 (ySeq k, zSeq k) -
          uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2) '' Ioo 0 K)) =O[atTop]
          (fun K : ℕ ↦ 1 / (K : ℝ) ^ (1 - 6 * p - 7 * q))) ∧
      Filter.liminf (fun k ↦ ((‖xSeq k - Optimization.metricProj X
          (xSeq k - α k • gradSmoothPhi F f Y (ρ k) (σ k) (xSeq k))‖ / α k : ℝ) : EReal))
        atTop = 0 ∧
      Filter.liminf (fun k ↦
        ((‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ : ℝ) : EReal))
        atTop = 0 :=
  ⟨sipbaRatioThreshold L_F L_f ρ₀ μ, sipbaRatioThreshold_pos hF.L_nonneg hf.L_nonneg hρ₀ hF.mu_pos,
    fun hSeq hSched hα₀ hβ₀ hσ₀ hs_half hp hq hpq_s hratio ↦
      sipba_convergence_of_ratio_lt hX_comp hX_conv hY_cl hY_conv hF hf hSeq hSched hbdd
        hα₀ hβ₀ hσ₀ hρ₀ hs_half hp hq hpq_s hratio⟩

private lemma smoothPhi_sub_ge_inner_sub_sq {ρ σ : ℝ} (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y)
    (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) (hρ : 0 < ρ) (hσ : 0 < σ) {x₀ x : E₁}
    (hx₀ : x₀ ∈ X) (hx : x ∈ X) :
    ⟪gradSmoothPhi F f Y ρ σ x₀, x - x₀⟫_ℝ -
        (3 / 2) * smoothPhiLipConst L_F L_f ρ σ μ * ‖x - x₀‖ ^ 2 ≤
      smoothPhi F f Y ρ σ x - smoothPhi F f Y ρ σ x₀ := by
  have hup := smoothPhi_sub_le_inner_add_sq hX_conv hY_cl hY_conv hF hf hρ hσ hx hx₀
  set g₀ := gradSmoothPhi F f Y ρ σ x₀; set gx := gradSmoothPhi F f Y ρ σ x
  have hsplit : ⟪gx, x₀ - x⟫_ℝ = -⟪g₀, x - x₀⟫_ℝ + ⟪gx - g₀, x₀ - x⟫_ℝ := by
    rw [inner_sub_left, show x₀ - x = -(x - x₀) by abel, inner_neg_right, inner_neg_right]; ring
  have hcs := (real_inner_le_norm (gx - g₀) (x₀ - x)).trans
    (mul_le_mul_of_nonneg_right (norm_gradSmoothPhi_sub_le hY_cl hY_conv hF hf hρ hσ hx₀ hx)
      (norm_nonneg _))
  rw [norm_sub_rev x₀ x] at hcs hup
  linarith [show (smoothPhiLipConst L_F L_f ρ σ μ * ‖x - x₀‖) * ‖x - x₀‖ =
    smoothPhiLipConst L_F L_f ρ σ μ * ‖x - x₀‖ ^ 2 by ring]

private lemma tendsto_alpha_mul_norm_gradSmoothPhi_zero {α β ρ σ : ℕ → ℝ}
    {α₀ β₀ ρ₀ σ₀ s p q : ℝ} {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q) (hσ₀ : 0 < σ₀) (hρ₀ : 0 < ρ₀)
    (hp : 0 < p) (hq : 0 < q) (hpq_s : 8 * p + 8 * q ≤ s) :
    Tendsto (fun k ↦ α k * ‖gradSmoothPhi F f Y (ρ k) (σ k) (xSeq k)‖) atTop (𝓝 0) := by
  have hX_cl := hX_comp.isClosed; have hX_bdd := hX_comp.isBounded
  set ρ' : ℕ → ℝ := fun n ↦ ρ (n + 1); set σ' : ℕ → ℝ := fun n ↦ σ (n + 1)
  obtain ⟨hρ'_pos, hσ'_pos, hσ'_anti, _⟩ := shift_rho_sigma hSched hσ₀ hρ₀ hp hq
  have hσ'_bdd : BddAbove (range σ') :=
    ⟨σ' 0, by rintro _ ⟨n, rfl⟩; exact antitone_nat_of_succ_le hσ'_anti (Nat.zero_le n)⟩
  set My := saddleBoundMy X Y F f ρ' σ'; set Mgf := saddleBoundMgradF X Y F f ρ' σ'
  obtain ⟨R_X, hR_X⟩ := hX_bdd.subset_closedBall (xSeq 0)
  set p₀ := WithLp.toLp 2 (xSeq 0, ySeq 0)
  set CF := ‖gradient (uncurryLp F) p₀‖ + L_F * (max R_X 0 + My + ‖ySeq 0‖)
  have hlim_rhs : Tendsto (fun k : ℕ ↦ α₀ * CF * (k : ℝ) ^ (-s) +
      2 * α₀ * ρ₀ * Mgf * (k : ℝ) ^ (-(s - p))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_rpow_neg (by linarith : 0 < s)).const_mul (α₀ * CF)).add
        ((tendsto_rpow_neg (by linarith : 0 < s - p)).const_mul (2 * α₀ * ρ₀ * Mgf))
  refine squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg (hSched.1 k).1.le (norm_nonneg _))
    ((eventually_ge_atTop 1).mono fun k hk1 ↦ ?_) hlim_rhs
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  set k := n + 1; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxk : xSeq k ∈ X := (mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq k).1
  obtain ⟨hy_le, _⟩ := norm_yStar_zStar_le_saddleBoundMy hX_conv hX_bdd hY_cl hY_conv hF hf
    hρ'_pos hσ'_pos hσ'_bdd n hxk
  obtain ⟨hgf_y, hgf_z, _, _⟩ := norm_grad_yStar_zStar_le_saddleBoundMgradF hX_conv hX_bdd
    hY_cl hY_conv hF hf hρ'_pos hσ'_pos hσ'_bdd n hxk
  obtain ⟨hαk, _, _, hρk⟩ := hSched.2 k hk1; obtain ⟨hα_pos, _, hρ_pos, hσ_pos⟩ := hSched.1 k
  set yk := yStar F f Y (ρ k) (σ k) (xSeq k); set zk := zStar F f Y (ρ k) (σ k) (xSeq k)
  have hdX := (Metric.mem_closedBall.mp (hR_X hxk)).trans (le_max_left R_X 0)
  rw [dist_eq_norm] at hdX
  have hdp : ‖WithLp.toLp 2 (xSeq k, yk) - p₀‖ ≤ max R_X 0 + My + ‖ySeq 0‖ :=
    ((norm_toLp_prod_le (xSeq k - xSeq 0) (yk - ySeq 0)).trans
      (add_le_add hdX ((norm_sub_le yk (ySeq 0)).trans (add_le_add hy_le le_rfl)))).trans_eq
      (by ring)
  have hgF : ‖gradX F (xSeq k) yk‖ ≤ CF := by
    rw [gradX_eq_fst hF.contDiff]
    have hl := hF.grad_lip (WithLp.toLp 2 (xSeq k, yk)) ⟨hxk, yStar_mem hY_cl hY_conv hF hf
      hρ_pos hσ_pos hxk⟩ p₀ ⟨hSeq.1.1, hSeq.1.2.1⟩
    dsimp only [CF]
    linarith [norm_fst_le_norm_lp (gradient (uncurryLp F) (WithLp.toLp 2 (xSeq k, yk))),
      norm_sub_norm_le (gradient (uncurryLp F) (WithLp.toLp 2 (xSeq k, yk)))
        (gradient (uncurryLp F) p₀), mul_le_mul_of_nonneg_left hdp hF.L_nonneg]
  have hgf1 : ‖gradX f (xSeq k) yk‖ ≤ Mgf := by
    rw [gradX_eq_fst hf.contDiff]; exact (norm_fst_le_norm_lp _).trans hgf_y
  have hgf2 : ‖gradX f (xSeq k) zk‖ ≤ Mgf := by
    rw [gradX_eq_fst hf.contDiff]; exact (norm_fst_le_norm_lp _).trans hgf_z
  have hg_le : ‖gradSmoothPhi F f Y (ρ k) (σ k) (xSeq k)‖ ≤ CF + 2 * ρ k * Mgf := by
    rw [gradSmoothPhi_def]
    have htri := (norm_add_le (gradX F (xSeq k) yk - ρ k • gradX f (xSeq k) yk)
      (ρ k • gradX f (xSeq k) zk)).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le] at htri
    linarith [mul_le_mul_of_nonneg_left hgf1 hρ_pos.le, mul_le_mul_of_nonneg_left hgf2 hρ_pos.le]
  refine (mul_le_mul_of_nonneg_left hg_le hα_pos.le).trans_eq ?_
  rw [hαk, hρk, mul_add, mul_assoc α₀ _ CF, mul_comm _ CF, ← mul_assoc,
    show α₀ * (k : ℝ) ^ (-s) * (2 * (ρ₀ * (k : ℝ) ^ p) * Mgf) =
      2 * α₀ * ρ₀ * Mgf * ((k : ℝ) ^ (-s) * (k : ℝ) ^ p) by ring,
    ← Real.rpow_add hk_pos]; congr 3; ring

/-- Approximate `(ε, ε̃)`-Fréchet stationarity of the original pessimistic value function `φ` along
a stationary SiPBA subsequence when `E₂` is finite-dimensional and `φ` is lower semicontinuous on
`X`. -/
theorem sipba_subseq_approx_stationary_of_ratio_lt [FiniteDimensional ℝ E₂]
    {α β ρ σ : ℕ → ℝ} {α₀ β₀ ρ₀ σ₀ s p q : ℝ} {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    (hlsc : LowerSemicontinuousOn (pboValue F f Y) X)
    (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (hSched : IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q)
    (hbdd : BddBelow ((pboValue F f Y) '' X))
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hσ₀ : 0 < σ₀) (hρ₀ : 0 < ρ₀) (hs_half : s < 1 / 2) (hp : 0 < p)
    (hq : 0 < q) (hpq_s : 8 * p + 8 * q ≤ s) (hratio : β₀ / σ₀ < sipbaRatioThreshold L_F L_f ρ₀ μ) :
    ∃ kj : ℕ → ℕ, StrictMono kj ∧
      Tendsto (fun j ↦ ‖xSeq (kj j) - Optimization.metricProj X
          (xSeq (kj j) - α (kj j) • gradSmoothPhi F f Y (ρ (kj j)) (σ (kj j)) (xSeq (kj j)))‖ /
        α (kj j)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ‖WithLp.toLp 2 (ySeq (kj j), zSeq (kj j)) -
        uStar F f Y (ρ (kj j)) (σ (kj j)) (xSeq (kj j))‖) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ εTilde > 0, ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, K < kj j →
        ∃ δ > 0, ∀ x ∈ Metric.ball (xSeq (kj j)) δ ∩ X,
          pboValue F f Y (xSeq (kj j)) - εTilde ≤ pboValue F f Y x + ε * ‖x - xSeq (kj j)‖ := by
  have hX_cl := hX_comp.isClosed
  obtain ⟨kj, hkj, hRx_lim, _, hRu_lim⟩ := exists_subseq_sipba_stationary hX_comp hX_conv
    hY_cl hY_conv hF hf hSeq hSched hbdd hα₀ hβ₀ hσ₀ hρ₀ hs_half hp hq hpq_s hratio
  refine ⟨kj, hkj, hRx_lim, hRu_lim, fun ε hε εTilde hεT ↦ ?_⟩
  have hρ_lim := sched_tendsto_rho hSched hρ₀ hp; have hσ_lim := sched_tendsto_sigma hSched hq
  have hα_lim : Tendsto α atTop (𝓝 0) :=
    (by simpa only [mul_zero] using (tendsto_rpow_neg (by linarith : 0 < s)).const_mul α₀ :
      Tendsto (fun k : ℕ ↦ α₀ * (k : ℝ) ^ (-s)) atTop (𝓝 0)).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ (hSched.2 k hk).1.symm)
  have hαg_sub := (tendsto_alpha_mul_norm_gradSmoothPhi_zero hX_comp hX_conv hY_cl hY_conv
    hF hf hSeq hSched hσ₀ hρ₀ hp hq hpq_s).comp hkj.tendsto_atTop
  set rSeq : ℕ → ℝ := fun j ↦ ‖xSeq (kj j) - Optimization.metricProj X
    (xSeq (kj j) - α (kj j) • gradSmoothPhi F f Y (ρ (kj j)) (σ (kj j)) (xSeq (kj j)))‖ / α (kj j)
  have herr_sub : Tendsto (fun j ↦ (rSeq j +
      ‖gradSmoothPhi F f Y (ρ (kj j)) (σ (kj j)) (xSeq (kj j))‖) * (α (kj j) * rSeq j))
      atTop (𝓝 0) :=
    (by simpa only [Function.comp_def, mul_zero, add_zero] using
      (((hα_lim.comp hkj.tendsto_atTop).mul hRx_lim).mul hRx_lim).add (hαg_sub.mul hRx_lim) :
      Tendsto (fun j ↦ (α (kj j) * rSeq j) * rSeq j +
        (α (kj j) * ‖gradSmoothPhi F f Y (ρ (kj j)) (σ (kj j)) (xSeq (kj j))‖) * rSeq j)
        atTop (𝓝 0)).congr fun _ ↦ by ring
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (((tendsto_order.mp hRx_lim).2 (ε / 2) (half_pos hε)).and
    ((tendsto_order.mp herr_sub).2 (εTilde / 3) (by positivity)))
  obtain ⟨M, _, hM⟩ := exists_norm_upperOpt_le hY_cl hF hf Subset.rfl hX_comp
  have hσM_lim : Tendsto (fun k ↦ (σ k / 2) * M ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div, zero_mul] using (hσ_lim.div_const 2).mul_const (M ^ 2)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
    ((tendsto_order.mp hσM_lim).2 (εTilde / 3) (by positivity))
  obtain ⟨K₃, hK₃⟩ := exists_smoothPhi_le_pboValue_add hY_cl hY_conv hF hf
    (fun k ↦ (hSched.1 k).2.2.2) hρ_lim hσ_lim hlsc hX_comp (by positivity : 0 < εTilde / 3)
  set K := max 1 (max K₂ (max K₃ (kj J₁)))
  refine ⟨K, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun j hjK ↦ ?_⟩
  have hJ₁_lt : J₁ < j := hkj.lt_iff_lt.mp (lt_of_le_of_lt ((le_max_right K₃ (kj J₁)).trans
    ((le_max_right K₂ _).trans (le_max_right 1 _))) hjK)
  have hk_K₂ : K₂ ≤ kj j := ((le_max_left K₂ _).trans (le_max_right 1 _)).trans hjK.le
  have hk_K₃ : K₃ ≤ kj j :=
    ((le_max_left K₃ _).trans ((le_max_right K₂ _).trans (le_max_right 1 _))).trans hjK.le
  obtain ⟨hr_lt, herr_lt⟩ := hJ₁ j hJ₁_lt.le; set k := kj j
  have hxk : xSeq k ∈ X := (mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq k).1
  obtain ⟨hα_pos, _, hρ_pos, hσ_pos⟩ := hSched.1 k
  set gk := gradSmoothPhi F f Y (ρ k) (σ k) (xSeq k)
  set pk := Optimization.metricProj X (xSeq k - α k • gk); set rk := rSeq j
  have hrk_nn : 0 ≤ rk := div_nonneg (norm_nonneg _) hα_pos.le
  have hxp_eq : ‖xSeq k - pk‖ = α k * rk := by
    change ‖xSeq k - pk‖ = α k * (‖xSeq k - pk‖ / α k); exact (mul_div_cancel₀ _ hα_pos.ne').symm
  set Lk := smoothPhiLipConst L_F L_f (ρ k) (σ k) μ
  have hLk_nn : 0 ≤ Lk := by
    dsimp only [Lk]; rw [smoothPhiLipConst_def]
    have hσB : 0 < min (σ k) μ := lt_min hσ_pos hF.mu_pos
    exact div_nonneg (mul_nonneg (by linarith [hF.L_nonneg, mul_nonneg hρ_pos.le hf.L_nonneg])
      (by linarith [hF.L_nonneg, mul_nonneg hρ_pos.le hf.L_nonneg, hσB.le])) hσB.le
  set δ := ε / (3 * Lk + 1)
  refine ⟨δ, div_pos hε (by linarith), fun x ⟨hx_ball, hxX⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball
  have hproj := Optimization.inner_sub_metricProj_le_zero ⟨xSeq k, hxk⟩ hX_cl hX_conv
    (xSeq k - α k • gk) hxX
  rw [show (xSeq k - α k • gk) - pk = (xSeq k - pk) - α k • gk by abel,
    inner_sub_left, real_inner_smul_left] at hproj
  have hcs_p := neg_le_of_abs_le (abs_real_inner_le_norm (xSeq k - pk) (x - pk))
  rw [hxp_eq] at hcs_p
  have hgp : -rk * ‖x - pk‖ ≤ ⟪gk, x - pk⟫_ℝ :=
    le_of_mul_le_mul_left (by linarith : α k * (-rk * ‖x - pk‖) ≤ α k * ⟪gk, x - pk⟫_ℝ) hα_pos
  have hx_pk_le : ‖x - pk‖ ≤ ‖x - xSeq k‖ + α k * rk :=
    ((congrArg norm (by abel : x - pk = (x - xSeq k) + (xSeq k - pk))).trans_le
      (norm_add_le _ _)).trans_eq (by rw [hxp_eq])
  have hg_px := neg_le_of_abs_le (abs_real_inner_le_norm gk (pk - xSeq k))
  rw [norm_sub_rev pk (xSeq k), hxp_eq] at hg_px
  have hg_inner : -rk * ‖x - xSeq k‖ - (rk + ‖gk‖) * (α k * rk) ≤ ⟪gk, x - xSeq k⟫_ℝ := by
    have hsplit : ⟪gk, x - xSeq k⟫_ℝ = ⟪gk, x - pk⟫_ℝ + ⟪gk, pk - xSeq k⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    linarith [mul_le_mul_of_nonneg_left hx_pk_le hrk_nn]
  have h1 : (3 / 2) * Lk * ‖x - xSeq k‖ ≤ ε / 2 :=
    ((mul_le_mul_of_nonneg_right (by linarith : (3 / 2) * Lk ≤ (3 * Lk + 1) / 2)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hx_ball.le (by positivity))).trans_eq
      (by dsimp only [δ]; field_simp [(by linarith : (3 * Lk + 1) ≠ 0)])
  have hquad_le : (3 / 2) * Lk * ‖x - xSeq k‖ ^ 2 ≤ (ε / 2) * ‖x - xSeq k‖ :=
    (le_of_eq (by ring : (3 / 2) * Lk * ‖x - xSeq k‖ ^ 2 =
      ((3 / 2) * Lk * ‖x - xSeq k‖) * ‖x - xSeq k‖)).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hr_mul := mul_le_mul_of_nonneg_right hr_lt.le (norm_nonneg (x - xSeq k))
  have hφk_step := smoothPhi_sub_ge_inner_sub_sq hX_conv hY_cl hY_conv hF hf hρ_pos hσ_pos hxk hxX
  change ⟪gk, x - xSeq k⟫_ℝ - (3 / 2) * Lk * ‖x - xSeq k‖ ^ 2 ≤
    smoothPhi F f Y (ρ k) (σ k) x - smoothPhi F f Y (ρ k) (σ k) (xSeq k) at hφk_step
  have hφ_low : pboValue F f Y (xSeq k) - εTilde / 3 ≤ smoothPhi F f Y (ρ k) (σ k) (xSeq k) := by
    have hlow := pboValue_sub_half_norm_sq_le_smoothPhi hY_cl hY_conv hF hf hρ_pos hσ_pos hxk
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM (xSeq k) hxk) 2)
      (half_pos hσ_pos).le
    linarith [hK₂ k hk_K₂]
  linarith [hK₃ k hk_K₃ x hxX]

/-- Existential small-ratio wrapper for `sipba_subseq_approx_stationary_of_ratio_lt`. -/
theorem exists_ratio_sipba_subseq_approx_stationary [FiniteDimensional ℝ E₂] {ρ₀ : ℝ}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    (hlsc : LowerSemicontinuousOn (pboValue F f Y) X) (hbdd : BddBelow ((pboValue F f Y) '' X))
    (hρ₀ : 0 < ρ₀) :
    ∃ δ > 0, ∀ {α β ρ σ : ℕ → ℝ} {α₀ β₀ σ₀ s p q : ℝ} {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂},
      IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq → IsSipbaPowerSchedule α β ρ σ α₀ β₀ ρ₀ σ₀ s p q →
      0 < α₀ → 0 < β₀ → 0 < σ₀ → s < 1 / 2 → 0 < p → 0 < q → 8 * p + 8 * q ≤ s → β₀ / σ₀ < δ →
      ∃ kj : ℕ → ℕ, StrictMono kj ∧
        Tendsto (fun j ↦ ‖xSeq (kj j) - Optimization.metricProj X
            (xSeq (kj j) - α (kj j) • gradSmoothPhi F f Y (ρ (kj j)) (σ (kj j)) (xSeq (kj j)))‖ /
          α (kj j)) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ ‖WithLp.toLp 2 (ySeq (kj j), zSeq (kj j)) -
          uStar F f Y (ρ (kj j)) (σ (kj j)) (xSeq (kj j))‖) atTop (𝓝 0) ∧
        ∀ ε > 0, ∀ εTilde > 0, ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, K < kj j →
          ∃ δ_j > 0, ∀ x ∈ Metric.ball (xSeq (kj j)) δ_j ∩ X,
            pboValue F f Y (xSeq (kj j)) - εTilde ≤ pboValue F f Y x + ε * ‖x - xSeq (kj j)‖ :=
  ⟨sipbaRatioThreshold L_F L_f ρ₀ μ, sipbaRatioThreshold_pos hF.L_nonneg hf.L_nonneg hρ₀ hF.mu_pos,
    fun hSeq hSched hα₀ hβ₀ hσ₀ hs_half hp hq hpq_s hratio ↦
      sipba_subseq_approx_stationary_of_ratio_lt hX_comp hX_conv hY_cl hY_conv hF hf hlsc
        hSeq hSched hbdd hα₀ hβ₀ hσ₀ hρ₀ hs_half hp hq hpq_s hratio⟩

end SipbaAnalysis

end Papers.arxiv_2509_26240
