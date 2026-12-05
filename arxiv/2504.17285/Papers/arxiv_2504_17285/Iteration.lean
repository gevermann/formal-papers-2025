module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Radial Absorption Iteration Lemma

This module formalizes the multi-term radial absorption iteration inequality used to absorb
concentric-ball energy norms across nested annuli $[s, t] \subseteq [r_0, r_1]$. When a function
$f : \mathbb{R} \to \mathbb{R}$ bounded above on $[r_0, r_1]$ satisfies
$$f(s) \le \theta_0 f(t) + \sum_{i=1}^m \left(\frac{A_i}{(t - s)^{\alpha_i}} + B_i\right)$$
for all $r_0 \le s < t \le r_1$ with $\theta_0 \in [0, 1)$ and $A_i, B_i, \alpha_i \ge 0$,
iterating along $u_k = t - \tau^k (t - s)$ for
$\tau = \left(\frac{1 + \theta_0}{2}\right)^{1 / (1 + \sum_i \alpha_i)}$ yields
$$f(s) \le C(\alpha, \theta_0) \sum_{i=1}^m \left(\frac{A_i}{(t - s)^{\alpha_i}} + B_i\right)$$
with an explicit positive constant $C(\alpha, \theta_0)$ depending only on $\alpha$ and $\theta_0$.
Boundedness from above (`BddAbove (f '' Set.Icc r₀ r₁)`) suffices without requiring non-negativity
of $f$ or positivity of $r_0$.

## Main declarations

- `Papers.«arxiv-2504.17285».iterationConst`: explicit constant $C(\alpha, \theta_0)$ for the
  multi-term radial absorption iteration.
- `Papers.«arxiv-2504.17285».one_le_iterationConst`,
  `Papers.«arxiv-2504.17285».iterationConst_pos`,
  `Papers.«arxiv-2504.17285».iterationConst_nonneg`: lower bound $1 \le C(\alpha, \theta_0)$ and
  positivity.
- `Papers.«arxiv-2504.17285».le_iterationConst_mul_sum_of_step`,
  `Papers.«arxiv-2504.17285».exists_iteration_const`: the multi-term radial absorption iteration
  inequality on $[r_0, r_1]$.
- `Papers.«arxiv-2504.17285».le_of_iteration_three_halves_two`,
  `Papers.«arxiv-2504.17285».le_of_iteration_three_halves_two_zero`,
  `Papers.«arxiv-2504.17285».le_of_monotoneOn_iteration_three_halves_two_zero`: dyadic
  specializations to $[3R/2, 2R]$ evaluated at $s = 3R/2$, $t = 2R$ (where $t - s = R/2$).
- `Papers.«arxiv-2504.17285».not_exists_iteration_const_at_one`: sharpness counterexample showing
  that $\theta_0 < 1$ cannot be relaxed to $\theta_0 = 1$.

## Source correspondence

- `main.tex` (`arXiv:2504.17285v1`), `\label{Lem2.3}`, lines 376–386:
  `iterationConst`, `iterationConst_pos`, `le_iterationConst_mul_sum_of_step`,
  `exists_iteration_const`, `le_of_iteration_three_halves_two`,
  `le_of_iteration_three_halves_two_zero`, `le_of_monotoneOn_iteration_three_halves_two_zero`,
  and `not_exists_iteration_const_at_one`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_17285

open Filter Set Topology

/-- Explicit positive constant $C(\alpha, \theta_0)$ in the multi-term radial absorption iteration
for exponent tuple $\alpha : \mathrm{Fin}\, m \to \mathbb{R}$ and contraction factor
$\theta_0 \in [0, 1)$, defined via the geometric ratio
$\tau = \left(\frac{1 + \theta_0}{2}\right)^{1 / (1 + \sum_i \alpha_i)}$. -/
def iterationConst {m : ℕ} (α : Fin m → ℝ) (θ₀ : ℝ) : ℝ :=
  (1 - ((1 + θ₀) / 2) ^ ((∑ i : Fin m, α i + 1)⁻¹)) ^ (-(∑ i : Fin m, α i)) *
    ((1 + θ₀) / (1 - θ₀))

lemma iterationConst_def {m : ℕ} (α : Fin m → ℝ) (θ₀ : ℝ) :
    iterationConst α θ₀ =
      (1 - ((1 + θ₀) / 2) ^ ((∑ i : Fin m, α i + 1)⁻¹)) ^ (-(∑ i : Fin m, α i)) *
        ((1 + θ₀) / (1 - θ₀)) := by rfl

/-- Geometric subdivision ratio $\tau = \left(\frac{1 + \theta_0}{2}\right)^{1 / (1 + \sum_i
\alpha_i)}$ used internally in the radial absorption iteration. -/
private def iterRatio {m : ℕ} (α : Fin m → ℝ) (θ₀ : ℝ) : ℝ :=
  ((1 + θ₀) / 2) ^ ((∑ i : Fin m, α i + 1)⁻¹)

private lemma iterRatio_spec {m : ℕ} {α : Fin m → ℝ} {θ₀ : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hθ0 : 0 ≤ θ₀) (hθ1 : θ₀ < 1) :
    0 < iterRatio α θ₀ ∧ iterRatio α θ₀ < 1 ∧
      ∀ i : Fin m, (1 + θ₀) / 2 ≤ iterRatio α θ₀ ^ α i := by
  rw [iterRatio]
  set β := ∑ i : Fin m, α i
  set c := (1 + θ₀) / 2 with hc
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun i _ ↦ hα i
  have hβ1 : 0 < β + 1 := by linarith
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hτ0 : 0 < c ^ (β + 1)⁻¹ := Real.rpow_pos_of_pos hc0 _
  have hτ1 : c ^ (β + 1)⁻¹ < 1 := Real.rpow_lt_one hc0.le hc1 (inv_pos.2 hβ1)
  refine ⟨hτ0, hτ1, fun i ↦ ?_⟩
  have hαi : α i ≤ β := Finset.single_le_sum (fun j _ ↦ hα j) (Finset.mem_univ i)
  have hτβ : (c ^ (β + 1)⁻¹) ^ (β + 1) = c := by
    rw [← Real.rpow_mul hc0.le, inv_mul_cancel₀ hβ1.ne', Real.rpow_one]
  exact hτβ.symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1.le (by linarith))

/-- For non-negative exponents $\alpha_i \ge 0$ and $\theta_0 \in [0, 1)$, the iteration constant
satisfies $1 \le C(\alpha, \theta_0)$. -/
theorem one_le_iterationConst {m : ℕ} {α : Fin m → ℝ} {θ₀ : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hθ0 : 0 ≤ θ₀) (hθ1 : θ₀ < 1) :
    1 ≤ iterationConst α θ₀ := by
  obtain ⟨hτ0, hτ1, -⟩ := iterRatio_spec hα hθ0 hθ1
  rw [iterationConst_def, ← iterRatio]
  have hβ0 : 0 ≤ ∑ i : Fin m, α i := Finset.sum_nonneg fun i _ ↦ hα i
  have h1τ : 1 ≤ (1 - iterRatio α θ₀) ^ (-∑ i : Fin m, α i) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.2 hτ1) (by linarith) (by linarith)
  have h1θ : 1 ≤ (1 + θ₀) / (1 - θ₀) := (one_le_div (sub_pos.2 hθ1)).2 (by linarith)
  exact one_le_mul_of_one_le_of_one_le h1τ h1θ

/-- For non-negative exponents $\alpha_i \ge 0$ and $\theta_0 \in [0, 1)$, the iteration constant
$C(\alpha, \theta_0)$ is strictly positive. -/
theorem iterationConst_pos {m : ℕ} {α : Fin m → ℝ} {θ₀ : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hθ0 : 0 ≤ θ₀) (hθ1 : θ₀ < 1) :
    0 < iterationConst α θ₀ :=
  zero_lt_one.trans_le (one_le_iterationConst hα hθ0 hθ1)

/-- For non-negative exponents $\alpha_i \ge 0$ and $\theta_0 \in [0, 1)$, the iteration constant
$C(\alpha, \theta_0)$ is non-negative. -/
theorem iterationConst_nonneg {m : ℕ} {α : Fin m → ℝ} {θ₀ : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hθ0 : 0 ≤ θ₀) (hθ1 : θ₀ < 1) :
    0 ≤ iterationConst α θ₀ :=
  (iterationConst_pos hα hθ0 hθ1).le

/-- Single-step geometric domination for each summand along the geometric subdivision with ratio
$\tau$ when $0 < c \le \tau^{\alpha_i}$, $c \le 1$, and $0 \le \alpha_i \le \beta$. -/
private lemma mul_step_term_le {a b αi β θ₀ c τ d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hαβ : αi ≤ β) (hβ0 : 0 ≤ β) (hθ0 : 0 ≤ θ₀)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hcτ : c ≤ τ ^ αi) (hd : 0 < d)
    (k : ℕ) :
    θ₀ ^ k * (a / (τ ^ k * ((1 - τ) * d)) ^ αi + b) ≤
      (1 - τ) ^ (-β) * (a / d ^ αi + b) * (θ₀ / c) ^ k := by
  have h1τ0 : 0 < 1 - τ := sub_pos.2 hτ1
  have h1τ1 : 1 - τ ≤ 1 := by linarith
  have hgap : (τ ^ k * ((1 - τ) * d)) ^ αi = (τ ^ αi) ^ k * ((1 - τ) ^ αi * d ^ αi) := by
    rw [Real.mul_rpow (pow_nonneg hτ0.le k) (mul_nonneg h1τ0.le hd.le),
      Real.rpow_pow_comm hτ0.le, Real.mul_rpow h1τ0.le hd.le]
  have h1τ_α : ((1 - τ) ^ αi)⁻¹ ≤ (1 - τ) ^ (-β) := by
    rw [← Real.rpow_neg h1τ0.le]
    exact Real.rpow_le_rpow_of_exponent_ge h1τ0 h1τ1 (by linarith)
  have h1τ_β : 1 ≤ (1 - τ) ^ (-β) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1τ0 h1τ1 (by linarith)
  have hq_α : (θ₀ / τ ^ αi) ^ k ≤ (θ₀ / c) ^ k :=
    pow_le_pow_left₀ (div_nonneg hθ0 (Real.rpow_nonneg hτ0.le _))
      (div_le_div_of_nonneg_left hθ0 hc0 hcτ) k
  have hq_θ : θ₀ ^ k ≤ (θ₀ / c) ^ k :=
    pow_le_pow_left₀ hθ0 (by simpa using div_le_div_of_nonneg_left hθ0 hc0 hc1) k
  have hrew : θ₀ ^ k * (a / ((τ ^ αi) ^ k * ((1 - τ) ^ αi * d ^ αi)) + b) =
      (a / d ^ αi) * ((1 - τ) ^ αi)⁻¹ * (θ₀ / τ ^ αi) ^ k + b * 1 * θ₀ ^ k := by
    rw [div_pow]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hgap, hrew]
  have had : 0 ≤ a / d ^ αi := div_nonneg ha (Real.rpow_nonneg hd.le _)
  calc (a / d ^ αi) * ((1 - τ) ^ αi)⁻¹ * (θ₀ / τ ^ αi) ^ k + b * 1 * θ₀ ^ k
      ≤ (a / d ^ αi) * (1 - τ) ^ (-β) * (θ₀ / c) ^ k + b * (1 - τ) ^ (-β) * (θ₀ / c) ^ k := by
        gcongr
    _ = (1 - τ) ^ (-β) * (a / d ^ αi + b) * (θ₀ / c) ^ k := by ring

private lemma sub_pow_mul_sub_mem_Icc {τ r₀ r₁ s t : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hs : r₀ ≤ s) (hst : s ≤ t) (ht : t ≤ r₁) (k : ℕ) :
    t - τ ^ k * (t - s) ∈ Icc r₀ r₁ := by
  have h1 : τ ^ k ≤ 1 := pow_le_one₀ hτ0 hτ1
  have h0 : 0 ≤ τ ^ k * (t - s) := mul_nonneg (pow_nonneg hτ0 k) (sub_nonneg.2 hst)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Finite-$k$ iteration bound along the radii $u_k = t - \tau^k (t - s)$ inside $[s, t]$. -/
private lemma le_pow_mul_add_geom_sum_of_step {m : ℕ} {α A B : Fin m → ℝ} {θ₀ r₀ r₁ s t : ℝ}
    {f : ℝ → ℝ} (hα : ∀ i, 0 ≤ α i) (hθ0 : 0 ≤ θ₀) (hθ1 : θ₀ < 1)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hstep : ∀ s' t', r₀ ≤ s' → s' < t' → t' ≤ r₁ →
      f s' ≤ θ₀ * f t' + ∑ i : Fin m, (A i / (t' - s') ^ α i + B i))
    (hs : r₀ ≤ s) (hst : s < t) (ht : t ≤ r₁) :
    ∀ k : ℕ, f s ≤ θ₀ ^ k * f (t - iterRatio α θ₀ ^ k * (t - s)) +
      (1 - iterRatio α θ₀) ^ (-∑ i : Fin m, α i) *
        (∑ i : Fin m, (A i / (t - s) ^ α i + B i)) *
        ∑ j ∈ Finset.range k, (θ₀ / ((1 + θ₀) / 2)) ^ j := by
  obtain ⟨hτ0, hτ1, hcτ⟩ := iterRatio_spec hα hθ0 hθ1
  set β := ∑ i : Fin m, α i
  set c := (1 + θ₀) / 2 with hc
  set τ := iterRatio α θ₀
  set d := t - s
  have hd : 0 < d := sub_pos.2 hst
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun i _ ↦ hα i
  have hc0 : 0 < c := by linarith
  have hc1 : c ≤ 1 := by linarith
  set u : ℕ → ℝ := fun j ↦ t - τ ^ j * d
  have hu_mem : ∀ j, u j ∈ Icc r₀ r₁ := sub_pow_mul_sub_mem_Icc hτ0.le hτ1.le hs hst.le ht
  have hgap : ∀ j, u (j + 1) - u j = τ ^ j * ((1 - τ) * d) := fun j ↦ by
    simp only [u, pow_succ]; ring
  change ∀ k : ℕ, f s ≤ θ₀ ^ k * f (u k) +
    (1 - τ) ^ (-β) * (∑ i : Fin m, (A i / d ^ α i + B i)) * ∑ j ∈ Finset.range k, (θ₀ / c) ^ j
  intro k
  induction k with
  | zero => simp [u, d]
  | succ k ih =>
    have hlt : u k < u (k + 1) := by
      have hpos : 0 < τ ^ k * ((1 - τ) * d) := mul_pos (pow_pos hτ0 k) (mul_pos (sub_pos.2 hτ1) hd)
      linarith [hgap k]
    have hsk := mul_le_mul_of_nonneg_left
      (hstep (u k) (u (k + 1)) (hu_mem k).1 hlt (hu_mem (k + 1)).2) (pow_nonneg hθ0 k)
    have hsum_step : θ₀ ^ k * ∑ i : Fin m, (A i / (u (k + 1) - u k) ^ α i + B i) ≤
        (1 - τ) ^ (-β) * (∑ i : Fin m, (A i / d ^ α i + B i)) * (θ₀ / c) ^ k := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hgap k]
      exact mul_step_term_le (hA i) (hB i)
        (Finset.single_le_sum (fun j _ ↦ hα j) (Finset.mem_univ i))
        hβ0 hθ0 hc0 hc1 hτ0 hτ1 (hcτ i) hd k
    rw [mul_add, ← mul_assoc, ← pow_succ] at hsk
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- **Multi-term radial absorption iteration inequality.** If $f : \mathbb{R} \to \mathbb{R}$ is
bounded above on $[r_0, r_1]$ and satisfies
$$f(s') \le \theta_0 f(t') + \sum_{i=1}^m \left(\frac{A_i}{(t' - s')^{\alpha_i}} + B_i\right)$$
for all $r_0 \le s' < t' \le r_1$, where $\alpha_i, A_i, B_i \ge 0$ and $\theta_0 \in [0, 1)$, then
$$f(s) \le C(\alpha, \theta_0) \sum_{i=1}^m \left(\frac{A_i}{(t - s)^{\alpha_i}} + B_i\right)$$
for all $r_0 \le s < t \le r_1$, with $C(\alpha, \theta_0) = \text{`iterationConst α θ₀`}$. -/
theorem le_iterationConst_mul_sum_of_step {m : ℕ} {α A B : Fin m → ℝ} {θ₀ r₀ r₁ : ℝ}
    {f : ℝ → ℝ} (hα : ∀ i, 0 ≤ α i) (hθ0 : 0 ≤ θ₀) (hθ1 : θ₀ < 1)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hf : BddAbove (f '' Icc r₀ r₁))
    (hstep : ∀ s' t', r₀ ≤ s' → s' < t' → t' ≤ r₁ →
      f s' ≤ θ₀ * f t' + ∑ i : Fin m, (A i / (t' - s') ^ α i + B i))
    {s t : ℝ} (hs : r₀ ≤ s) (hst : s < t) (ht : t ≤ r₁) :
    f s ≤ iterationConst α θ₀ * ∑ i : Fin m, (A i / (t - s) ^ α i + B i) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨hτ0, hτ1, -⟩ := iterRatio_spec hα hθ0 hθ1
  set c := (1 + θ₀) / 2 with hc
  set τ := iterRatio α θ₀
  set q := θ₀ / c with hq
  set S := ∑ i : Fin m, (A i / (t - s) ^ α i + B i)
  have hd : 0 < t - s := sub_pos.2 hst
  have hc0 : 0 < c := by linarith
  have hq0 : 0 ≤ q := div_nonneg hθ0 hc0.le
  have hq1 : q < 1 := (div_lt_one hc0).2 (by linarith)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
    add_nonneg (div_nonneg (hA i) (Real.rpow_nonneg hd.le _)) (hB i)
  have h1q : (1 - q)⁻¹ = (1 + θ₀) / (1 - θ₀) := by
    have hsub : 1 - q = (1 - θ₀) / (1 + θ₀) := by rw [hq, hc]; field_simp; ring
    rw [hsub, inv_div]
  have hbound : ∀ k : ℕ, f s ≤ θ₀ ^ k * M + iterationConst α θ₀ * S := fun k ↦ by
    have hiter := le_pow_mul_add_geom_sum_of_step hα hθ0 hθ1 hA hB hstep hs hst ht k
    have hu_mem := sub_pow_mul_sub_mem_Icc hτ0.le hτ1.le hs hst.le ht k
    have hfM : θ₀ ^ k * f (t - τ ^ k * (t - s)) ≤ θ₀ ^ k * M :=
      mul_le_mul_of_nonneg_left (hM (mem_image_of_mem f hu_mem)) (pow_nonneg hθ0 k)
    have hgq := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hq0 hq1
    rw [pow_zero, one_div, ← Finset.range_eq_Ico, h1q] at hgq
    have hgeom : (1 - τ) ^ (-∑ i : Fin m, α i) * S * ∑ j ∈ Finset.range k, q ^ j ≤
        iterationConst α θ₀ * S := by
      calc (1 - τ) ^ (-∑ i : Fin m, α i) * S * ∑ j ∈ Finset.range k, q ^ j
          ≤ (1 - τ) ^ (-∑ i : Fin m, α i) * S * ((1 + θ₀) / (1 - θ₀)) :=
            mul_le_mul_of_nonneg_left hgq (mul_nonneg (Real.rpow_nonneg (sub_pos.2 hτ1).le _) hS0)
        _ = iterationConst α θ₀ * S := by rw [iterationConst_def, ← iterRatio]; ring
    exact hiter.trans (add_le_add hfM hgeom)
  have hlim : Tendsto (fun k : ℕ ↦ θ₀ ^ k * M + iterationConst α θ₀ * S) atTop
      (𝓝 (iterationConst α θ₀ * S)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const M).add_const
      (iterationConst α θ₀ * S)
  exact ge_of_tendsto' hlim hbound

/-- Existential form of the multi-term radial absorption iteration inequality: for $\alpha_i \ge 0$
and $\theta_0 \in [0, 1)$, there exists $C > 0$ depending only on $\alpha$ and $\theta_0$ that
absorbs $\theta_0 f(t)$ uniformly across all intervals $[r_0, r_1]$, functions $f$ bounded above on
$[r_0, r_1]$, and non-negative coefficients $A, B$. -/
theorem exists_iteration_const {m : ℕ} {α : Fin m → ℝ} {θ₀ : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hθ0 : 0 ≤ θ₀) (hθ1 : θ₀ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r₀ r₁ : ℝ} {f : ℝ → ℝ} {A B : Fin m → ℝ},
        BddAbove (f '' Icc r₀ r₁) → (∀ i, 0 ≤ A i) → (∀ i, 0 ≤ B i) →
        (∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
          f s ≤ θ₀ * f t + ∑ i : Fin m, (A i / (t - s) ^ α i + B i)) →
        ∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
          f s ≤ C * ∑ i : Fin m, (A i / (t - s) ^ α i + B i) :=
  ⟨iterationConst α θ₀, iterationConst_pos hα hθ0 hθ1,
    fun hf hA hB hstep s t hs hst ht ↦
      le_iterationConst_mul_sum_of_step (s := s) (t := t) hα hθ0 hθ1 hA hB hf hstep hs hst ht⟩

/-- Dyadic specialization of the radial absorption iteration to $[3R/2, 2R]$ evaluated at
$s = 3R/2$ and $t = 2R$ (where $t - s = R/2$), rewriting $(R/2)^{-\alpha_i} = 2^{\alpha_i}
R^{-\alpha_i}$ for $R > 0$. -/
theorem le_of_iteration_three_halves_two {m : ℕ} {α A B : Fin m → ℝ} {θ₀ R : ℝ}
    {f : ℝ → ℝ} (hR : 0 < R) (hα : ∀ i, 0 ≤ α i) (hθ0 : 0 ≤ θ₀) (hθ1 : θ₀ < 1)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hf : BddAbove (f '' Icc (3 * R / 2) (2 * R)))
    (hstep : ∀ s t, 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
      f s ≤ θ₀ * f t + ∑ i : Fin m, (A i / (t - s) ^ α i + B i)) :
    f (3 * R / 2) ≤ iterationConst α θ₀ * ∑ i : Fin m, (A i * 2 ^ α i * R ^ (-α i) + B i) := by
  have h := le_iterationConst_mul_sum_of_step hα hθ0 hθ1 hA hB hf hstep
    le_rfl (show 3 * R / 2 < 2 * R by linarith) le_rfl
  have hsub : 2 * R - 3 * R / 2 = R / 2 := by ring
  refine h.trans_eq (congrArg (iterationConst α θ₀ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [hsub, Real.div_rpow hR.le zero_le_two, div_div_eq_mul_div, div_eq_mul_inv,
    ← Real.rpow_neg hR.le]

/-- Dyadic specialization of the radial absorption iteration on $[3R/2, 2R]$ without constant
additive terms ($B = 0$). -/
theorem le_of_iteration_three_halves_two_zero {m : ℕ} {α A : Fin m → ℝ} {θ₀ R : ℝ}
    {f : ℝ → ℝ} (hR : 0 < R) (hα : ∀ i, 0 ≤ α i) (hθ0 : 0 ≤ θ₀) (hθ1 : θ₀ < 1)
    (hA : ∀ i, 0 ≤ A i) (hf : BddAbove (f '' Icc (3 * R / 2) (2 * R)))
    (hstep : ∀ s t, 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
      f s ≤ θ₀ * f t + ∑ i : Fin m, A i / (t - s) ^ α i) :
    f (3 * R / 2) ≤ iterationConst α θ₀ * ∑ i : Fin m, A i * 2 ^ α i * R ^ (-α i) := by
  have h := le_of_iteration_three_halves_two (B := 0) hR hα hθ0 hθ1 hA (fun _ ↦ le_rfl) hf
    (fun s t hs hst ht ↦ by simpa using hstep s t hs hst ht)
  simpa using h

/-- For a function $f$ monotone on $[R, 2R]$ with $R > 0$, the step estimate on $[3R/2, 2R]$
directly bounds $f(R)$ via $f(R) \le f(3R/2)$ and upper boundedness by $f(2R)$. -/
theorem le_of_monotoneOn_iteration_three_halves_two_zero {m : ℕ} {α A : Fin m → ℝ}
    {θ₀ R : ℝ} {f : ℝ → ℝ} (hR : 0 < R) (hα : ∀ i, 0 ≤ α i)
    (hθ0 : 0 ≤ θ₀) (hθ1 : θ₀ < 1) (hA : ∀ i, 0 ≤ A i)
    (hf_mono : MonotoneOn f (Icc R (2 * R)))
    (hstep : ∀ s t, 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
      f s ≤ θ₀ * f t + ∑ i : Fin m, A i / (t - s) ^ α i) :
    f R ≤ iterationConst α θ₀ * ∑ i : Fin m, A i * 2 ^ α i * R ^ (-α i) := by
  have hf_bdd : BddAbove (f '' Icc (3 * R / 2) (2 * R)) := ⟨f (2 * R), by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hf_mono ⟨by linarith [hρ.1], hρ.2⟩ ⟨by linarith, le_rfl⟩ hρ.2⟩
  have hR_le : f R ≤ f (3 * R / 2) :=
    hf_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  exact hR_le.trans (le_of_iteration_three_halves_two_zero hR hα hθ0 hθ1 hA hf_bdd hstep)

/-- Sharpness of $\theta_0 < 1$: at $\theta_0 = 1$, the constant positive function $f = 1$ on
$[1, 2]$ satisfies non-negativity, boundedness, and the step inequality with $A = 0$ and $B = 0$,
yet no constant $C \in \mathbb{R}$ can bound $f(1)$ by $C$ times the vanishing right-hand sum. -/
theorem not_exists_iteration_const_at_one (m : ℕ) (α : Fin m → ℝ) :
    ¬ ∃ C : ℝ, ∀ (f : ℝ → ℝ) (A B : Fin m → ℝ),
      (∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ f x) → BddAbove (f '' Icc (1 : ℝ) 2) →
      (∀ i, 0 ≤ A i) → (∀ i, 0 ≤ B i) →
      (∀ s t, (1 : ℝ) ≤ s → s < t → t ≤ 2 →
        f s ≤ 1 * f t + ∑ i : Fin m, (A i / (t - s) ^ α i + B i)) →
      f 1 ≤ C * ∑ i : Fin m, (A i / ((2 : ℝ) - 1) ^ α i + B i) := by
  rintro ⟨C, hC⟩
  have h := hC (fun _ ↦ 1) 0 0 (fun _ _ ↦ zero_le_one)
    ⟨1, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ _ _ _ _ ↦ by simp)
  simp only [Pi.zero_apply, zero_div, add_zero, Finset.sum_const_zero, mul_zero] at h
  linarith

end Papers.arxiv_2504_17285

end
end
