module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang
   Deng, "Complexity of normalized stochastic first-order methods with momentum under
   heavy-tailed noise", arXiv:2506.11214 (v2), https://arxiv.org/abs/2506.11214, DOI:
   https://doi.org/10.1287/moor.2025.1081. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11214.AnalyticTools
public import Papers.arxiv_2506_11214.ExtrapolationWeights
public import Papers.arxiv_2506_11214.MomentTools
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multi-Extrapolated Momentum: Variance Reduction, Potential Descent, and Complexity

Higher-order Taylor gradient extrapolation, `α`-th moment estimation-error contraction, Lyapunov
potential descent, schedule bounds, and oracle complexity with known and unknown tail exponent `α`
for Algorithm 2 (`multiExtrapIter`, `multiExtrapPoint`, `multiExtrapDir`) in `arXiv:2506.11214v2`
(`arXiv:2506.11214`, *Complexity of normalized stochastic first-order methods with momentum under
heavy-tailed noise*, Mathematics of Operations Research, DOI `10.1287/moor.2025.1081`), proved
under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2506_11214.multiExtrapPoint_succ_sub_iter`,
  `Papers.arxiv_2506_11214.grad_multiExtrapIter_succ_eq`.
- `Papers.arxiv_2506_11214.condExp_multiExtrapDir_sub_grad_rpow_le`,
  `Papers.arxiv_2506_11214.integral_multiExtrapDir_sub_grad_rpow_le`,
  `Papers.arxiv_2506_11214.condExp_potentialSeq_multiExtrap_succ_le`,
  `Papers.arxiv_2506_11214.integral_potentialSeq_multiExtrap_succ_le`.
- `Papers.arxiv_2506_11214.memKnownPotWeight`, `Papers.arxiv_2506_11214.memUnknownPotWeight`,
  `Papers.arxiv_2506_11214.memKnownSchedule_properties`,
  `Papers.arxiv_2506_11214.memUnknownSchedule_properties`.
- `Papers.arxiv_2506_11214.integral_norm_grad_multiExtrapIter_uniform`,
  `Papers.arxiv_2506_11214.multiExtrap_known_rate_bound`,
  `Papers.arxiv_2506_11214.multiExtrap_known_complexity`,
  `Papers.arxiv_2506_11214.multiExtrap_unknown_rate_bound`,
  `Papers.arxiv_2506_11214.multiExtrap_unknown_complexity`,
  `Papers.arxiv_2506_11214.multiExtrap_unknown_complexity_of_one_le_ratio`.

## References

Read against `main.tex` (`arXiv:2506.11214v2`): Section 3.2,
Theorems 3–4 (lines 372–417) and Section 5.2, Lemmas 10–14 and proofs of Theorems 3–4
(lines 1171–1421).

## Formalization notes

In Theorem 4 (`\label{thm:unknown-rate-mem}`, `main.tex` lines 413–414 and Lemma 3 application at
lines 1415–1418), when `4(3p + 1) M̃_{p,α} / (p ε) < 1`, the logarithm in the first horizon term
is negative before raising to `(3p + 1) / p`. In `multiExtrap_unknown_complexity` the base is
clamped via `max (...) 0` (matching `multiExtrap_unknown_complexity_of_one_le_ratio` when
`1 ≤ 4(3p + 1) M̃_{p,α} / (p ε)`); see `Papers/arxiv_2506_11214/README.md`.
-/

public section
noncomputable section

namespace Papers.arxiv_2506_11214

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient InnerProductSpace Topology

/-! ### Higher-order Taylor extrapolation identity (Lemma 10) -/

/-- Extrapolation displacement identity `z^{k+1,t} - x^k = (1 / γ_{k,t}) • (x^{k+1} - x^k)`. -/
theorem multiExtrapPoint_succ_sub_iter {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k t : ℕ) (ω : Ω) (hγ : γ k t ≠ 0) :
    multiExtrapPoint G x₀ q η γ θ ξ (k + 1) t ω - multiExtrapIter G x₀ q η γ θ ξ k ω =
      (1 / γ k t) •
        (multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω - multiExtrapIter G x₀ q η γ θ ξ k ω) := by
  rw [multiExtrapPoint_succ]
  set x₁ := multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω
  set x₀' := multiExtrapIter G x₀ q η γ θ ξ k ω
  have h : x₁ + ((1 - γ k t) / γ k t) • (x₁ - x₀') - x₀' =
      (1 : ℝ) • (x₁ - x₀') + ((1 - γ k t) / γ k t) • (x₁ - x₀') := by rw [one_smul]; abel
  rw [h, ← add_smul]; congr 1; field_simp [hγ]; ring

/-- Higher-order Taylor gradient extrapolation identity canceling derivatives of order `2..p - 1`
under `VandermondeExtrapCond`. -/
theorem grad_multiExtrapIter_succ_eq {n p : ℕ} {Ω Ξ : Type*}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lₚ : ℝ} (hH : HighOrderSmoothAssumption f p Lₚ)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (hγ_ne : ∀ k, ∀ t ∈ Finset.Icc 1 (p - 1), γ k t ≠ 0)
    (hV : VandermondeExtrapCond (p - 1) γ θ) (k : ℕ) (ω : Ω) :
    ∇ f (multiExtrapIter G x₀ (p - 1) η γ θ ξ (k + 1) ω) =
      (1 - ∑ t ∈ Finset.Icc 1 (p - 1), θ k t) • ∇ f (multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω) +
        (∑ t ∈ Finset.Icc 1 (p - 1),
          θ k t • ∇ f (multiExtrapPoint G x₀ (p - 1) η γ θ ξ (k + 1) t ω)) +
        taylorGradResidual p f (multiExtrapIter G x₀ (p - 1) η γ θ ξ (k + 1) ω)
          (multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω) -
        ∑ t ∈ Finset.Icc 1 (p - 1), θ k t • taylorGradResidual p f
          (multiExtrapPoint G x₀ (p - 1) η γ θ ξ (k + 1) t ω)
          (multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω) := by
  have hp2 := hH.two_le_p
  set xk := multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω
  set xk1 := multiExtrapIter G x₀ (p - 1) η γ θ ξ (k + 1) ω
  set zk1 := fun t ↦ multiExtrapPoint G x₀ (p - 1) η γ θ ξ (k + 1) t ω
  have hIcc : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have htay : ∀ y, taylorGradResidual p f y xk = ∇ f y - ∇ f xk -
      ∑ r ∈ Finset.Icc 2 p, ((Nat.factorial (r - 1) : ℝ)⁻¹) •
        rieszGradDiag r f xk (y - xk) := fun y ↦ by
    rw [taylorGradResidual_def, hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    rw [rieszGradDiag_one]; abel
  have hterm : ∀ t ∈ Finset.Icc 1 (p - 1), θ k t • taylorGradResidual p f (zk1 t) xk =
      θ k t • ∇ f (zk1 t) - θ k t • ∇ f xk - ∑ r ∈ Finset.Icc 2 p, (θ k t / (γ k t) ^ (r - 1)) •
        (((Nat.factorial (r - 1) : ℝ)⁻¹) • rieszGradDiag r f xk (xk1 - xk)) := fun t ht ↦ by
    rw [htay (zk1 t), smul_sub, smul_sub, Finset.smul_sum]; congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrs : r = (r - 1) + 1 := by have := (Finset.mem_Icc.mp hr).1; omega
    rw [multiExtrapPoint_succ_sub_iter G x₀ (p - 1) η γ θ ξ k t ω (hγ_ne k t ht),
      hrs, rieszGradDiag_succ_smul, ← hrs, one_div_pow, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  have hhigh : (∑ t ∈ Finset.Icc 1 (p - 1), ∑ r ∈ Finset.Icc 2 p,
        (θ k t / (γ k t) ^ (r - 1)) •
          (((Nat.factorial (r - 1) : ℝ)⁻¹) • rieszGradDiag r f xk (xk1 - xk))) =
      ∑ r ∈ Finset.Icc 2 p, ((Nat.factorial (r - 1) : ℝ)⁻¹) •
        rieszGradDiag r f xk (xk1 - xk) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_m : r - 1 ∈ Finset.Icc 1 (p - 1) := by have := Finset.mem_Icc.mp hr; simp; omega
    rw [← Finset.sum_smul, vandermondeExtrapCond_iff.mp hV k (r - 1) hr_m, one_smul]
  rw [htay xk1, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hhigh, sub_smul, one_smul]; abel

/-! ### Momentum error recursion & Lyapunov potential descent (Lemmas 11 & 12) -/

private lemma integrable_and_integral_sum {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {g : ι → Ω → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ ∧
      (∫ ω, (∑ i ∈ s, g i ω) ∂μ) = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      have ha := hg a (Finset.mem_insert_self a t)
      have ht := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      exact ⟨ha.add ht.1, by rw [integral_add ha ht.1, ht.2]⟩

section MultiExtrapAnalysis

variable {n p : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ Lₚ σ α : ℝ} {ξ : ℕ → Ω → Ξ}

private lemma integral_le_of_condExp_add_const (hξ : IsIIDSample ξ μ P) {X A : Ω → ℝ} {c : ℝ}
    (hA : Integrable A P) (k : ℕ) (hce : P[X | sampleFiltration ξ k] ≤ᵐ[P] fun ω ↦ A ω + c) :
    (∫ ω, X ω ∂P) ≤ (∫ ω, A ω ∂P) + c := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hAi : Integrable (fun ω ↦ A ω + c) P := hA.add (integrable_const c)
  have h := integral_le_of_condExp_sampleFiltration_le hξ hAi hce
  rwa [integral_add hA (integrable_const c), integral_const, probReal_univ, one_smul] at h

private lemma multiExtrap_residual_sum_rpow_le (hH : HighOrderSmoothAssumption f p Lₚ)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) {γ θ : ℕ → ℕ → ℝ}
    (hγ : ∀ k, ∀ t ∈ Finset.Icc 1 (p - 1), 0 < γ k t ∧ γ k t < 1) {α : ℝ} (hα1 : 1 < α)
    (xk xk1 : EuclideanSpace ℝ (Fin n)) (zk1 : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hstep : ‖xk1 - xk‖ ≤ η k)
    (hzk : ∀ t ∈ Finset.Icc 1 (p - 1), zk1 t - xk = (1 / γ k t) • (xk1 - xk)) :
    ‖taylorGradResidual p f xk1 xk -
        ∑ t ∈ Finset.Icc 1 (p - 1), θ k t • taylorGradResidual p f (zk1 t) xk‖ ^ α ≤
      (p : ℝ) ^ (α - 1) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α * (η k) ^ (α * (p : ℝ)) *
        (1 + ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α / (γ k t) ^ (α * (p : ℝ))) := by
  have hp2 := hH.two_le_p; have hLp := hH.Lₚ_pos; have hα₀ : 0 < α := zero_lt_one.trans hα1
  have hηk := hη k; have hfac : 0 < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr p.factorial_pos
  set q : ℕ := p - 1
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦
    if t = 0 then taylorGradResidual p f xk1 xk else -(θ k t • taylorGradResidual p f (zk1 t) xk)
  have hconv := Optimization.norm_sum_rpow_le (insert 0 (Finset.Icc 1 q)) w hα1.le
  rw [Finset.card_insert_of_notMem (by simp), Nat.card_Icc, show q + 1 - 1 + 1 = p by omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hconv
  have hw1 : ∑ t ∈ Finset.Icc 1 q, w t =
      -∑ t ∈ Finset.Icc 1 q, θ k t • taylorGradResidual p f (zk1 t) xk := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht).1; omega
    simp [w, ht0]
  have hw2 : ∑ t ∈ Finset.Icc 1 q, ‖w t‖ ^ α =
      ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α * ‖taylorGradResidual p f (zk1 t) xk‖ ^ α := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht).1; omega
    simp only [w, ht0, ite_false, norm_neg, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  simp only [w, ite_true] at hconv; rw [hw1, ← sub_eq_add_neg, hw2] at hconv
  set K₀ : ℝ := Lₚ ^ α / (Nat.factorial p : ℝ) ^ α * (η k) ^ (α * (p : ℝ))
  have hres_le : ∀ y {c : ℝ}, 0 < c → ‖y - xk‖ ≤ η k / c →
      ‖taylorGradResidual p f y xk‖ ^ α ≤ K₀ / c ^ (α * (p : ℝ)) := fun y {c} hc hy ↦ by
    have hb := (hH.norm_taylorGradResidual_le xk y).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy p) hLp.le) hfac.le)
    refine (Real.rpow_le_rpow (norm_nonneg _) hb hα₀.le).trans_eq ?_
    rw [div_pow, Real.div_rpow (by positivity) hfac.le, Real.mul_rpow hLp.le (by positivity),
      Real.div_rpow (pow_nonneg hηk.le p) (pow_nonneg hc.le p), ← Real.rpow_natCast (η k) p,
      ← Real.rpow_mul hηk.le, ← Real.rpow_natCast c p, ← Real.rpow_mul hc.le, mul_comm (p : ℝ) α]
    dsimp [K₀]; ring
  have hres0 : ‖taylorGradResidual p f xk1 xk‖ ^ α ≤ K₀ := by
    simpa [Real.one_rpow] using hres_le xk1 zero_lt_one (by simpa using hstep)
  have hrest : ∀ t ∈ Finset.Icc 1 q, |θ k t| ^ α * ‖taylorGradResidual p f (zk1 t) xk‖ ^ α ≤
      K₀ * (|θ k t| ^ α / (γ k t) ^ (α * (p : ℝ))) := fun t ht ↦ by
    have hγt : 0 < γ k t := (hγ k t ht).1
    have hzk' : ‖zk1 t - xk‖ ≤ η k / γ k t := by
      rw [hzk t ht, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hγt.le),
        one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hstep hγt.le
    exact (mul_le_mul_of_nonneg_left (hres_le (zk1 t) hγt hzk') (by positivity)).trans_eq
      (by ring)
  have hR_sum := add_le_add hres0 (Finset.sum_le_sum hrest)
  rw [← Finset.mul_sum, ← mul_one_add] at hR_sum
  exact (hconv.trans (mul_le_mul_of_nonneg_left hR_sum (by positivity))).trans_eq
    (by dsimp [K₀]; ring)

private lemma multiExtrap_noise_integral_le (hB : BasicAssumption f G μ fLow L₁ σ α)
    {p : ℕ} (hp2 : 2 ≤ p) (θ : ℕ → ℕ → ℝ) (k : ℕ) (zk1 : ℕ → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    (∫ z, ‖u + ∑ t ∈ Finset.Icc 1 (p - 1),
        (-θ k t) • (G (zk1 t) z - ∇ f (zk1 t))‖ ^ α ∂μ) ≤
      ‖u‖ ^ α +
        2 * ((p : ℝ) - 1) ^ (α - 1) * σ ^ α * ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α := by
  have : IsProbabilityMeasure μ := hB.isProbabilityMeasure_μ
  have hp_cast : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  set q : ℕ := p - 1
  let V : Ξ → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ ∑ t ∈ Finset.Icc 1 q, (-θ k t) • (G (zk1 t) z - ∇ f (zk1 t))
  obtain ⟨hV_int, hV_sum⟩ := integrable_and_integral_sum (Finset.Icc 1 q)
    (g := fun t z ↦ (-θ k t) • (G (zk1 t) z - ∇ f (zk1 t)))
    fun t _ ↦ (hB.integrable_sub_grad (zk1 t)).smul (-θ k t)
  have hV_zero : ∫ z, V z ∂μ = 0 := by
    dsimp [V]; rw [hV_sum]; exact Finset.sum_eq_zero fun t _ ↦ by
      rw [integral_smul, hB.integral_sub_grad_eq_zero (zk1 t), smul_zero]
  have hV_bd : ∀ z : Ξ, ‖V z‖ ^ α ≤ ((p : ℝ) - 1) ^ (α - 1) *
      ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α * ‖G (zk1 t) z - ∇ f (zk1 t)‖ ^ α := fun z ↦ by
    have hcs := Optimization.norm_sum_rpow_le (Finset.Icc 1 q)
      (fun t ↦ (-θ k t) • (G (zk1 t) z - ∇ f (zk1 t))) hB.one_lt_α.le
    rw [Nat.card_Icc, show q + 1 - 1 = p - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
      at hcs
    refine hcs.trans_eq (congrArg _ (Finset.sum_congr rfl fun t _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_neg, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  obtain ⟨hcm_int, hcm_eq⟩ := integrable_and_integral_sum (Finset.Icc 1 q)
    (g := fun t z ↦ |θ k t| ^ α * ‖G (zk1 t) z - ∇ f (zk1 t)‖ ^ α)
    fun t _ ↦ (hB.integrable_central_moment (zk1 t)).const_mul (|θ k t| ^ α)
  have hV_dom := hcm_int.const_mul (((p : ℝ) - 1) ^ (α - 1))
  have hV_rpow : Integrable (fun z ↦ ‖V z‖ ^ α) μ :=
    hV_dom.mono' ((hV_int.aestronglyMeasurable.norm).aemeasurable.pow_const
      α).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]; exact hV_bd z)
  have hsplit := (integral_norm_add_rpow_le_of_integral_eq_zero hB.one_lt_α hB.α_le_two u
    hV_int hV_zero hV_rpow).2
  have hm := integral_mono hV_rpow hV_dom hV_bd; rw [integral_const_mul, hcm_eq] at hm
  have hV_le : (∫ z, ‖V z‖ ^ α ∂μ) ≤
      ((p : ℝ) - 1) ^ (α - 1) * σ ^ α * ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α :=
    (hm.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
      (integral_const_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hB.central_moment_le (zk1 t)) (by positivity)))
      (Real.rpow_nonneg (by linarith) _))).trans_eq (by rw [← Finset.sum_mul]; ring)
  dsimp only [V] at hV_le; linarith

private lemma multiExtrap_fiber_integral_le (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hH : HighOrderSmoothAssumption f p Lₚ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ θ : ℕ → ℕ → ℝ} (hγ : ∀ k, ∀ t ∈ Finset.Icc 1 (p - 1), 0 < γ k t ∧ γ k t < 1)
    (hS : SumThetaInUnit (p - 1) θ) (k : ℕ)
    (xk xk1 mk : EuclideanSpace ℝ (Fin n)) (zk1 : ℕ → EuclideanSpace ℝ (Fin n))
    (hstep : ‖xk1 - xk‖ ≤ η k)
    (hzk : ∀ t ∈ Finset.Icc 1 (p - 1), zk1 t - xk = (1 / γ k t) • (xk1 - xk))
    (hgid : ∇ f xk1 =
      (1 - ∑ t ∈ Finset.Icc 1 (p - 1), θ k t) • ∇ f xk +
        (∑ t ∈ Finset.Icc 1 (p - 1), θ k t • ∇ f (zk1 t)) +
        taylorGradResidual p f xk1 xk -
        ∑ t ∈ Finset.Icc 1 (p - 1), θ k t • taylorGradResidual p f (zk1 t) xk) :
    (∫ z, ‖(1 - ∑ t ∈ Finset.Icc 1 (p - 1), θ k t) • mk +
        (∑ t ∈ Finset.Icc 1 (p - 1), θ k t • G (zk1 t) z) - ∇ f xk1‖ ^ α ∂μ) ≤
      (1 - ∑ t ∈ Finset.Icc 1 (p - 1), θ k t) * ‖mk - ∇ f xk‖ ^ α +
        3 * (p : ℝ) ^ (α - 1) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α *
          (∑ t ∈ Finset.Icc 1 (p - 1), θ k t) ^ (1 - α) * (η k) ^ (α * (p : ℝ)) *
          (1 + ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α / (γ k t) ^ (α * (p : ℝ))) +
        2 * ((p : ℝ) - 1) ^ (α - 1) * σ ^ α * ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α := by
  have hp2 := hH.two_le_p
  set q : ℕ := p - 1
  set sθ : ℝ := ∑ t ∈ Finset.Icc 1 q, θ k t
  obtain ⟨hsθ_pos, hsθ_lt⟩ := sumThetaInUnit_iff.mp hS k
  set Rtot : EuclideanSpace ℝ (Fin n) := taylorGradResidual p f xk1 xk -
    ∑ t ∈ Finset.Icc 1 q, θ k t • taylorGradResidual p f (zk1 t) xk
  set u : EuclideanSpace ℝ (Fin n) := (1 - sθ) • (∇ f xk - mk) + Rtot
  have hfib : ∀ z : Ξ,
      ‖(1 - sθ) • mk + (∑ t ∈ Finset.Icc 1 q, θ k t • G (zk1 t) z) - ∇ f xk1‖ ^ α =
        ‖u + ∑ t ∈ Finset.Icc 1 q, (-θ k t) • (G (zk1 t) z - ∇ f (zk1 t))‖ ^ α := fun z ↦ by
    rw [← norm_neg]; congr 2
    dsimp only [u, Rtot, sθ, q] at hgid ⊢; rw [hgid]
    simp only [smul_sub, neg_smul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; abel
  simp_rw [hfib]
  have hnoise := multiExtrap_noise_integral_le hB hp2 θ k zk1 u
  have hR_bd := multiExtrap_residual_sum_rpow_le (θ := θ) hH hη hγ hB.one_lt_α xk xk1 zk1 k
    hstep hzk
  have h1 := norm_one_sub_smul_add_rpow_le hB.one_lt_α hB.α_le_two hsθ_pos hsθ_lt.le
    (∇ f xk - mk) Rtot
  rw [norm_sub_rev (∇ f xk) mk] at h1
  have hu_le : ‖u‖ ^ α ≤ (1 - sθ) * ‖mk - ∇ f xk‖ ^ α +
      3 * (p : ℝ) ^ (α - 1) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α * sθ ^ (1 - α) *
        (η k) ^ (α * (p : ℝ)) *
        (1 + ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α / (γ k t) ^ (α * (p : ℝ))) :=
    (h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hR_bd (by positivity)) _)).trans_eq
      (by ring)
  dsimp only [q, sθ] at hnoise hu_le ⊢
  linarith

private lemma condExp_multiExtrapDir_eq_fiber_integral (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ)
    (γ θ : ℕ → ℕ → ℝ) (k : ℕ) :
    P[fun ω ↦ ‖multiExtrapDir G x₀ q η γ θ ξ (k + 1) ω -
          ∇ f (multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω)‖ ^ α |
        sampleFiltration ξ k] =ᵐ[P]
      fun ω ↦ ∫ z, ‖(1 - ∑ t ∈ Finset.Icc 1 q, θ k t) • multiExtrapDir G x₀ q η γ θ ξ k ω +
        (∑ t ∈ Finset.Icc 1 q,
          θ k t • G (multiExtrapPoint G x₀ q η γ θ ξ (k + 1) t ω) z) -
        ∇ f (multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω)‖ ^ α ∂μ := by
  let State :=
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let Y : Ω → State := fun ω ↦ (multiExtrapDir G x₀ q η γ θ ξ k ω,
    multiExtrapIter G x₀ q η γ θ ξ k ω, multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω)
  have hY_meas : Measurable[sampleFiltration ξ k] Y :=
    (measurable_sampleFiltration_multiExtrapDir hB.measurable_G x₀ q η γ θ ξ k).prodMk
      ((measurable_sampleFiltration_multiExtrapIter hB.measurable_G x₀ q η γ θ ξ k).prodMk
        (measurable_sampleFiltration_multiExtrapIter_succ hB.measurable_G x₀ q η γ θ ξ k))
  let sθ : ℝ := ∑ t ∈ Finset.Icc 1 q, θ k t
  let zpt : State → ℕ → EuclideanSpace ℝ (Fin n) :=
    fun y t ↦ y.2.2 + ((1 - γ k t) / γ k t) • (y.2.2 - y.2.1)
  let Φ : State → Ξ → ℝ := fun y z ↦
    ‖(1 - sθ) • y.1 + (∑ t ∈ Finset.Icc 1 q, θ k t • G (zpt y t) z) - ∇ f y.2.2‖ ^ α
  have hzpt_meas : ∀ t : ℕ, Measurable (fun p : State × Ξ ↦ zpt p.1 t) := fun t ↦
    measurable_fst.snd.snd.add
      ((measurable_fst.snd.snd.sub measurable_fst.snd.fst).const_smul ((1 - γ k t) / γ k t))
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    ((((measurable_fst.fst.const_smul (1 - sθ)).add
      (Finset.measurable_sum (Finset.Icc 1 q) fun t _ ↦
        (hB.measurable_G.comp ((hzpt_meas t).prodMk measurable_snd)).const_smul (θ k t))).sub
      (hB.continuous_grad.measurable.comp measurable_fst.snd.snd)).norm).pow_const α
  have hΦ_eq : (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) = fun ω ↦
      ‖multiExtrapDir G x₀ q η γ θ ξ (k + 1) ω -
        ∇ f (multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω)‖ ^ α := by
    ext ω; dsimp only [Φ, zpt, Y, sθ]; simp_rw [← multiExtrapPoint_succ, multiExtrapDir_succ]
  have hInt : Integrable (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) P := by
    rw [hΦ_eq]; exact integrable_multiExtrapDir_sub_grad_rpow hB hξ x₀ q η γ θ (k + 1)
  have hcond := condExp_sampleFiltration_eq_integral hξ hY_meas hΦ_meas hInt
  rw [hΦ_eq] at hcond
  refine hcond.trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Φ, zpt, Y, sθ]; simp_rw [← multiExtrapPoint_succ]

/-- Conditional `α`-th moment contraction for the multi-extrapolated gradient estimator
`multiExtrapDir` given `sampleFiltration ξ k`. -/
theorem condExp_multiExtrapDir_sub_grad_rpow_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hH : HighOrderSmoothAssumption f p Lₚ)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ θ : ℕ → ℕ → ℝ} (hγ : ∀ k, ∀ t ∈ Finset.Icc 1 (p - 1), 0 < γ k t ∧ γ k t < 1)
    (hV : VandermondeExtrapCond (p - 1) γ θ) (hS : SumThetaInUnit (p - 1) θ) (k : ℕ) :
    P[fun ω ↦ ‖multiExtrapDir G x₀ (p - 1) η γ θ ξ (k + 1) ω -
          ∇ f (multiExtrapIter G x₀ (p - 1) η γ θ ξ (k + 1) ω)‖ ^ α |
        sampleFiltration ξ k] ≤ᵐ[P]
      fun ω ↦ (1 - ∑ t ∈ Finset.Icc 1 (p - 1), θ k t) *
          ‖multiExtrapDir G x₀ (p - 1) η γ θ ξ k ω -
            ∇ f (multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω)‖ ^ α +
        3 * (p : ℝ) ^ (α - 1) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α *
          (∑ t ∈ Finset.Icc 1 (p - 1), θ k t) ^ (1 - α) * (η k) ^ (α * (p : ℝ)) *
          (1 + ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α / (γ k t) ^ (α * (p : ℝ))) +
        2 * ((p : ℝ) - 1) ^ (α - 1) * σ ^ α * ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α := by
  filter_upwards [condExp_multiExtrapDir_eq_fiber_integral hB hξ x₀ (p - 1) η γ θ k] with ω hω
  rw [hω]
  have hstep : ‖multiExtrapIter G x₀ (p - 1) η γ θ ξ (k + 1) ω -
      multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω‖ ≤ η k := by
    have hd : multiExtrapIter G x₀ (p - 1) η γ θ ξ (k + 1) ω -
        multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω =
        -(η k • normalizedDir (multiExtrapDir G x₀ (p - 1) η γ θ ξ k ω)) := by
      rw [multiExtrapIter_succ]; abel
    rw [hd, norm_neg, norm_smul, Real.norm_of_nonneg (hη k).le]
    exact mul_le_of_le_one_right (hη k).le (norm_normalizedDir_le_one _)
  exact multiExtrap_fiber_integral_le hB hH hη hγ hS k
    (multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω) (multiExtrapIter G x₀ (p - 1) η γ θ ξ (k + 1) ω)
    (multiExtrapDir G x₀ (p - 1) η γ θ ξ k ω)
    (fun t ↦ multiExtrapPoint G x₀ (p - 1) η γ θ ξ (k + 1) t ω) hstep
    (fun t ht ↦ multiExtrapPoint_succ_sub_iter G x₀ (p - 1) η γ θ ξ k t ω (hγ k t ht).1.ne')
    (grad_multiExtrapIter_succ_eq hH G x₀ η γ θ ξ (fun j t ht ↦ (hγ j t ht).1.ne') hV k ω)

/-- Total-expectation `α`-th moment contraction for `multiExtrapDir`. -/
theorem integral_multiExtrapDir_sub_grad_rpow_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hH : HighOrderSmoothAssumption f p Lₚ)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ θ : ℕ → ℕ → ℝ} (hγ : ∀ k, ∀ t ∈ Finset.Icc 1 (p - 1), 0 < γ k t ∧ γ k t < 1)
    (hV : VandermondeExtrapCond (p - 1) γ θ) (hS : SumThetaInUnit (p - 1) θ) (k : ℕ) :
    (∫ ω, ‖multiExtrapDir G x₀ (p - 1) η γ θ ξ (k + 1) ω -
          ∇ f (multiExtrapIter G x₀ (p - 1) η γ θ ξ (k + 1) ω)‖ ^ α ∂P) ≤
      (1 - ∑ t ∈ Finset.Icc 1 (p - 1), θ k t) *
          (∫ ω, ‖multiExtrapDir G x₀ (p - 1) η γ θ ξ k ω -
            ∇ f (multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω)‖ ^ α ∂P) +
        3 * (p : ℝ) ^ (α - 1) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α *
          (∑ t ∈ Finset.Icc 1 (p - 1), θ k t) ^ (1 - α) * (η k) ^ (α * (p : ℝ)) *
          (1 + ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α / (γ k t) ^ (α * (p : ℝ))) +
        2 * ((p : ℝ) - 1) ^ (α - 1) * σ ^ α * ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α := by
  have hA := (integrable_multiExtrapDir_sub_grad_rpow hB hξ x₀ (p - 1) η γ θ k).const_mul
    (1 - ∑ t ∈ Finset.Icc 1 (p - 1), θ k t)
  have h := integral_le_of_condExp_add_const hξ hA k
    (by simpa only [add_assoc] using
      condExp_multiExtrapDir_sub_grad_rpow_le hB hH hξ x₀ hη hγ hV hS k)
  rw [integral_const_mul] at h; linarith

/-- Conditional expectation descent inequality for the multi-extrapolated Lyapunov potential
`𝒫_k = f(x^k) + p_k ‖m^k - ∇ f(x^k)‖^α`. -/
theorem condExp_potentialSeq_multiExtrap_succ_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hH : HighOrderSmoothAssumption f p Lₚ)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ θ : ℕ → ℕ → ℝ} (hγ : ∀ k, ∀ t ∈ Finset.Icc 1 (p - 1), 0 < γ k t ∧ γ k t < 1)
    (hV : VandermondeExtrapCond (p - 1) γ θ) (hS : SumThetaInUnit (p - 1) θ)
    {pSeq : ℕ → ℝ} (hp_pos : ∀ k, 0 < pSeq k)
    (hp_step : ∀ k, (1 - ∑ t ∈ Finset.Icc 1 (p - 1), θ k t) * pSeq (k + 1) ≤
      (1 - (∑ t ∈ Finset.Icc 1 (p - 1), θ k t) / 10) * pSeq k) (k : ℕ) :
    P[potentialSeq f α pSeq (multiExtrapIter G x₀ (p - 1) η γ θ ξ)
          (multiExtrapDir G x₀ (p - 1) η γ θ ξ) (k + 1) | sampleFiltration ξ k] ≤ᵐ[P]
      fun ω ↦
        potentialSeq f α pSeq (multiExtrapIter G x₀ (p - 1) η γ θ ξ)
          (multiExtrapDir G x₀ (p - 1) η γ θ ξ) k ω -
        η k * ‖∇ f (multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω)‖ + L₁ / 2 * (η k) ^ 2 +
        (α - 1) * (2 * η k) ^ (α / (α - 1)) /
          (α ^ (α / (α - 1)) *
            (pSeq k * (∑ t ∈ Finset.Icc 1 (p - 1), θ k t) / 10) ^ (1 / (α - 1))) +
        3 * (p : ℝ) ^ (α - 1) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α * pSeq (k + 1) *
          (∑ t ∈ Finset.Icc 1 (p - 1), θ k t) ^ (1 - α) * (η k) ^ (α * (p : ℝ)) *
          (1 + ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α / (γ k t) ^ (α * (p : ℝ))) +
        2 * ((p : ℝ) - 1) ^ (α - 1) * σ ^ α * pSeq (k + 1) *
          ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hm_le := sampleFiltration_le hξ k
  have : IsFiniteMeasure (P.trim hm_le) := isFiniteMeasure_trim hm_le
  set q : ℕ := p - 1; set xIter := multiExtrapIter G x₀ q η γ θ ξ
  set mDir := multiExtrapDir G x₀ q η γ θ ξ
  let F₁ : Ω → ℝ := fun ω ↦ f (xIter (k + 1) ω)
  let E₁ : Ω → ℝ := fun ω ↦ ‖mDir (k + 1) ω - ∇ f (xIter (k + 1) ω)‖ ^ α
  have hF₁_int : Integrable F₁ P := integrable_f_multiExtrapIter hB hξ x₀ q η γ θ (k + 1)
  have hE₁_int : Integrable E₁ P :=
    integrable_multiExtrapDir_sub_grad_rpow hB hξ x₀ q η γ θ (k + 1)
  have hF₁_ce : P[F₁ | sampleFiltration ξ k] = F₁ :=
    condExp_of_stronglyMeasurable hm_le (hB.continuous_f.stronglyMeasurable.comp_measurable
      (measurable_sampleFiltration_multiExtrapIter_succ hB.measurable_G x₀ q η γ θ ξ k)) hF₁_int
  rw [show potentialSeq f α pSeq xIter mDir (k + 1) = F₁ + pSeq (k + 1) • E₁ by
    ext ω; simp [potentialSeq_apply, F₁, E₁]]
  filter_upwards [condExp_add hF₁_int (hE₁_int.smul (pSeq (k + 1))) (sampleFiltration ξ k),
    condExp_smul (pSeq (k + 1)) E₁ (sampleFiltration ξ k) (μ := P),
    condExp_multiExtrapDir_sub_grad_rpow_le hB hH hξ x₀ hη hγ hV hS k] with ω hadd hsm hvr_ω
  have hce : P[F₁ + pSeq (k + 1) • E₁ | sampleFiltration ξ k] ω =
      F₁ ω + pSeq (k + 1) * P[E₁ | sampleFiltration ξ k] ω := by
    rw [Pi.add_apply] at hadd; rw [hadd, hF₁_ce, hsm]; rfl
  rw [hce, potentialSeq_apply]
  have hmul_vr := mul_le_mul_of_nonneg_left hvr_ω (hp_pos (k + 1)).le
  have hdesc := hB.apply_sub_normalizedDir_le (xIter k ω) (mDir k ω) (hη k)
  rw [← multiExtrapIter_succ G x₀ q η γ θ ξ k ω, norm_sub_rev (∇ f (xIter k ω)) (mDir k ω)]
    at hdesc
  set e : ℝ := ‖mDir k ω - ∇ f (xIter k ω)‖; have he_nn : 0 ≤ e := norm_nonneg _
  have hp_mul := mul_le_mul_of_nonneg_right (hp_step k) (Real.rpow_nonneg he_nn α)
  have hy := two_mul_mul_le_young hB.one_lt_α (hη k).le
    (div_pos (mul_pos (hp_pos k) (sumThetaInUnit_iff.mp hS k).1) (by norm_num : (0 : ℝ) < 10))
    he_nn
  dsimp only [F₁, E₁, q, xIter, mDir, e] at hdesc hmul_vr hp_mul hy ⊢; linarith

/-- Total-expectation descent inequality for the multi-extrapolated Lyapunov potential. -/
theorem integral_potentialSeq_multiExtrap_succ_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hH : HighOrderSmoothAssumption f p Lₚ)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ θ : ℕ → ℕ → ℝ} (hγ : ∀ k, ∀ t ∈ Finset.Icc 1 (p - 1), 0 < γ k t ∧ γ k t < 1)
    (hV : VandermondeExtrapCond (p - 1) γ θ) (hS : SumThetaInUnit (p - 1) θ)
    {pSeq : ℕ → ℝ} (hp_pos : ∀ k, 0 < pSeq k)
    (hp_step : ∀ k, (1 - ∑ t ∈ Finset.Icc 1 (p - 1), θ k t) * pSeq (k + 1) ≤
      (1 - (∑ t ∈ Finset.Icc 1 (p - 1), θ k t) / 10) * pSeq k) (k : ℕ) :
    (∫ ω, potentialSeq f α pSeq (multiExtrapIter G x₀ (p - 1) η γ θ ξ)
          (multiExtrapDir G x₀ (p - 1) η γ θ ξ) (k + 1) ω ∂P) ≤
      (∫ ω, potentialSeq f α pSeq (multiExtrapIter G x₀ (p - 1) η γ θ ξ)
          (multiExtrapDir G x₀ (p - 1) η γ θ ξ) k ω ∂P) -
        η k * (∫ ω, ‖∇ f (multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω)‖ ∂P) + L₁ / 2 * (η k) ^ 2 +
        (α - 1) * (2 * η k) ^ (α / (α - 1)) /
          (α ^ (α / (α - 1)) *
            (pSeq k * (∑ t ∈ Finset.Icc 1 (p - 1), θ k t) / 10) ^ (1 / (α - 1))) +
        3 * (p : ℝ) ^ (α - 1) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α * pSeq (k + 1) *
          (∑ t ∈ Finset.Icc 1 (p - 1), θ k t) ^ (1 - α) * (η k) ^ (α * (p : ℝ)) *
          (1 + ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α / (γ k t) ^ (α * (p : ℝ))) +
        2 * ((p : ℝ) - 1) ^ (α - 1) * σ ^ α * pSeq (k + 1) *
          ∑ t ∈ Finset.Icc 1 (p - 1), |θ k t| ^ α := by
  have hp_i := integrable_potentialSeq_multiExtrap hB hξ x₀ (p - 1) η γ θ pSeq k
  have hg_i := (integrable_norm_grad_multiExtrapIter hB hξ x₀ (p - 1) η γ θ k).const_mul (η k)
  have hsub : Integrable (fun ω ↦ potentialSeq f α pSeq (multiExtrapIter G x₀ (p - 1) η γ θ ξ)
      (multiExtrapDir G x₀ (p - 1) η γ θ ξ) k ω -
      η k * ‖∇ f (multiExtrapIter G x₀ (p - 1) η γ θ ξ k ω)‖) P := hp_i.sub hg_i
  have h := integral_le_of_condExp_add_const hξ hsub k
    (by simpa only [add_assoc] using
      condExp_potentialSeq_multiExtrap_succ_le hB hH hξ x₀ hη hγ hV hS hp_pos hp_step k)
  rw [integral_sub hp_i hg_i, integral_const_mul] at h; linarith

/-- Uniform-output gradient norm identity `𝔼[‖∇ f(x^{ι_K})‖] = K⁻¹ ∑_{k=0}^{K-1} 𝔼[‖∇ f(x^k)‖]`
for `multiExtrapIter`. -/
theorem integral_norm_grad_multiExtrapIter_uniform
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hξ : IsIIDSample ξ μ P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    {K : ℕ} {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (multiExtrapIter G x₀ q η γ θ ξ (ι_K ω) ω)‖ ∂P) =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖∇ f (multiExtrapIter G x₀ q η γ θ ξ k ω)‖ ∂P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  let ξC : ℕ → (ℕ → Ξ) → Ξ := fun j s ↦ s j
  have hst : ∀ (k : ℕ) (ω : Ω),
      multiExtrapIter G x₀ q η γ θ ξ k ω = multiExtrapIter G x₀ q η γ θ ξC k (fun j ↦ ξ j ω) ∧
        multiExtrapDir G x₀ q η γ θ ξ k ω = multiExtrapDir G x₀ q η γ θ ξC k (fun j ↦ ξ j ω) := by
    intro k; induction k with
    | zero =>
        intro ω
        exact ⟨by rw [multiExtrapIter_zero, multiExtrapIter_zero],
          by rw [multiExtrapDir_zero, multiExtrapDir_zero]⟩
    | succ k ih =>
        intro ω; obtain ⟨hx, hm⟩ := ih ω
        have hx1 : multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω =
            multiExtrapIter G x₀ q η γ θ ξC (k + 1) (fun j ↦ ξ j ω) := by
          rw [multiExtrapIter_succ, multiExtrapIter_succ, hx, hm]
        refine ⟨hx1, ?_⟩; rw [multiExtrapDir_succ, multiExtrapDir_succ, hm]; congr 1
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [multiExtrapPoint_succ, multiExtrapPoint_succ, hx1, hx]
  let ψ : ℕ → (ℕ → Ξ) → ℝ := fun k s ↦ ‖∇ f (multiExtrapIter G x₀ q η γ θ ξC k s)‖
  have hψ_meas : ∀ k < K, Measurable (ψ k) := fun k _ ↦ by
    have hle : sampleFiltration ξC k ≤ MeasurableSpace.pi := by
      rw [sampleFiltration_def]
      exact TauCeti.Probability.blockSigma_le (Set.Iic k) fun i _ ↦ measurable_pi_apply i
    exact (hB.continuous_grad.measurable.comp
      ((measurable_sampleFiltration_multiExtrapIter hB.measurable_G x₀ q η γ θ ξC k).mono
        hle le_rfl)).norm
  have hψ_eq : ∀ k ω, ψ k (fun j ↦ ξ j ω) = ‖∇ f (multiExtrapIter G x₀ q η γ θ ξ k ω)‖ :=
    fun k ω ↦ congrArg (fun x ↦ ‖∇ f x‖) (hst k ω).1.symm
  have hψ_int : ∀ k < K, Integrable (fun ω ↦ ψ k (fun j ↦ ξ j ω)) P := fun k _ ↦ by
    simp_rw [hψ_eq k]; exact integrable_norm_grad_multiExtrapIter hB hξ x₀ q η γ θ k
  simpa only [hψ_eq] using integral_comp_isUniformOutputIndex hξ.measurable hι hψ_meas hψ_int

end MultiExtrapAnalysis

/-! ### Potential weight schedules and Lemmas 13 & 14 -/

/-- Potential weight schedule `p_k` for multi-extrapolated momentum with known `α`. -/
def memKnownPotWeight (p : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 4) ^ (((p : ℝ) * (α - 1) ^ 2 - α + 1) / ((p : ℝ) * (2 * α - 1) + α - 1))

/-- Definitional unfolding of `memKnownPotWeight`. -/
theorem memKnownPotWeight_def (p : ℕ) (α : ℝ) (k : ℕ) : memKnownPotWeight p α k =
    ((k : ℝ) + 4) ^ (((p : ℝ) * (α - 1) ^ 2 - α + 1) / ((p : ℝ) * (2 * α - 1) + α - 1)) := by
  rfl

@[simp, grind =]
theorem memKnownPotWeight_apply (p : ℕ) (α : ℝ) (k : ℕ) : memKnownPotWeight p α k =
    ((k : ℝ) + 4) ^ (((p : ℝ) * (α - 1) ^ 2 - α + 1) / ((p : ℝ) * (2 * α - 1) + α - 1)) := by
  rfl

/-- Potential weight schedule `p_k` for multi-extrapolated momentum with unknown `α`. -/
def memUnknownPotWeight (p : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 4) ^ ((2 * (p : ℝ) * (α - 1) ^ 2 - α) / (3 * (p : ℝ) * α + α))

/-- Definitional unfolding of `memUnknownPotWeight`. -/
theorem memUnknownPotWeight_def (p : ℕ) (α : ℝ) (k : ℕ) :
    memUnknownPotWeight p α k =
      ((k : ℝ) + 4) ^ ((2 * (p : ℝ) * (α - 1) ^ 2 - α) / (3 * (p : ℝ) * α + α)) := by rfl

@[simp, grind =]
theorem memUnknownPotWeight_apply (p : ℕ) (α : ℝ) (k : ℕ) :
    memUnknownPotWeight p α k =
      ((k : ℝ) + 4) ^ ((2 * (p : ℝ) * (α - 1) ^ 2 - α) / (3 * (p : ℝ) * α + α)) := by rfl

private lemma rpow_succ_add_four_div_le {ep : ℝ} (hep : ep ≤ 1 / 3) (k : ℕ) :
    (((k + 1 : ℕ) : ℝ) + 4) ^ ep / ((k : ℝ) + 4) ^ ep ≤ 1 + 1 / (3 * ((k : ℝ) + 4)) := by
  have hk4 : 0 < (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  set τ : ℝ := 1 / ((k : ℝ) + 4)
  have hτ : 0 ≤ τ := by positivity
  have h13 := Real.rpow_le_rpow (by linarith)
    (by nlinarith [sq_nonneg τ] : 1 + τ ≤ (1 + τ / 3) ^ (3 : ℕ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast (1 + τ / 3) 3, ← Real.rpow_mul (by linarith),
    show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h13
  rw [← Real.div_rpow (by positivity) hk4.le ep,
    show (((k + 1 : ℕ) : ℝ) + 4) / ((k : ℝ) + 4) = 1 + τ by
      dsimp [τ]; push_cast; field_simp [hk4.ne']; ring]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hep).trans
    (h13.trans_eq (by dsimp [τ]; field_simp [hk4.ne']))

private lemma potWeight_contraction_of_exponents {q : ℕ} (hq : 1 ≤ q)
    {γBase pSeq : ℕ → ℝ} {eγ ep : ℝ} (hγ : ∀ k : ℕ, 0 < γBase k ∧ γBase k ≤ 1 / 2)
    (hγ_eq : ∀ k : ℕ, γBase k = 1 / ((k : ℝ) + 4) ^ eγ) (heγ : eγ ≤ 1)
    (hp_eq : ∀ k : ℕ, pSeq k = ((k : ℝ) + 4) ^ ep) (hep : ep ≤ 1 / 3) (k : ℕ) :
    (1 - ∑ t ∈ Finset.Icc 1 q, memExtrapTheta q γBase k t) * pSeq (k + 1) ≤
      (1 - (∑ t ∈ Finset.Icc 1 q, memExtrapTheta q γBase k t) / 10) * pSeq k := by
  set sθ : ℝ := ∑ t ∈ Finset.Icc 1 q, memExtrapTheta q γBase k t
  obtain ⟨hsθ_pos, hsθ_lt⟩ := sumThetaInUnit_iff.mp (sumThetaInUnit_memExtrap hq hγ) k
  have hk4 : 0 < (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1_sub : 0 < 1 - sθ := sub_pos.mpr hsθ_lt
  have hpk : 0 < pSeq k := by rw [hp_eq k]; exact Real.rpow_pos_of_pos hk4 ep
  have hrp : pSeq (k + 1) / pSeq k ≤ 1 + 1 / (3 * ((k : ℝ) + 4)) := by
    rw [hp_eq (k + 1), hp_eq k]; exact rpow_succ_add_four_div_le hep k
  have hγ_ge : 1 / ((k : ℝ) + 4) ≤ γBase k := by
    rw [hγ_eq k]; exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hk4 eγ)
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) heγ)
  have hpi_bd : 1 + Real.pi ^ 2 / 6 < 27 / 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hden_pi : 0 < 1 + Real.pi ^ 2 / 6 := by positivity
  have hm : (1 / 3) * (1 / ((k : ℝ) + 4)) ≤ (9 / (10 * (1 + Real.pi ^ 2 / 6))) * γBase k :=
    mul_le_mul (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith) hγ_ge
      (by positivity) (by positivity)
  rw [show (1 : ℝ) / 3 * (1 / ((k : ℝ) + 4)) = 1 / (3 * ((k : ℝ) + 4)) by field_simp [hk4.ne'],
    show 9 / (10 * (1 + Real.pi ^ 2 / 6)) * γBase k =
      (9 / 10) * (γBase k / (1 + Real.pi ^ 2 / 6)) by field_simp [hden_pi.ne']] at hm
  have hst1 : 9 * sθ / 10 ≤ 9 * sθ / (10 * (1 - sθ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hid : 1 + 9 * sθ / (10 * (1 - sθ)) = (1 - sθ / 10) / (1 - sθ) := by
    field_simp [h1_sub.ne']; ring
  have hc : pSeq (k + 1) / pSeq k ≤ (1 - sθ / 10) / (1 - sθ) := by
    linarith [sum_memExtrapTheta_gt hq hγ k]
  rwa [div_le_div_iff₀ hpk h1_sub, mul_comm (pSeq (k + 1))] at hc

private lemma memKnownPotExp_le_third {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    ((p : ℝ) * (α - 1) ^ 2 - α + 1) / ((p : ℝ) * (2 * α - 1) + α - 1) ≤ 1 / 3 := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith [sq_nonneg (α - 1), mul_nonneg (mul_nonneg (by linarith : 0 ≤ (p : ℝ))
    (by linarith : 0 ≤ α - 1)) (by linarith : 0 ≤ 2 - α)]

private lemma memUnknownPotExp_le_third {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    (2 * (p : ℝ) * (α - 1) ^ 2 - α) / (3 * (p : ℝ) * α + α) ≤ 1 / 3 := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ (p : ℝ))
    (add_nonneg (mul_nonneg (by linarith : 0 ≤ 2 - α) (by linarith : 0 ≤ 3 * α - 1))
      (by linarith : 0 ≤ 4 * (α - 1)))]

/-- Vandermonde extrapolation, unit-interval weight sum, and potential weight contraction for the
known-`α` multi-extrapolated schedule. -/
theorem memKnownSchedule_properties {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    VandermondeExtrapCond (p - 1) (memExtrapGamma (memKnownGammaBase p α))
        (memExtrapTheta (p - 1) (memKnownGammaBase p α)) ∧
      SumThetaInUnit (p - 1) (memExtrapTheta (p - 1) (memKnownGammaBase p α)) ∧
      ∀ k : ℕ,
        (1 - ∑ t ∈ Finset.Icc 1 (p - 1), memExtrapTheta (p - 1) (memKnownGammaBase p α) k t) *
            memKnownPotWeight p α (k + 1) ≤
          (1 - (∑ t ∈ Finset.Icc 1 (p - 1), memExtrapTheta (p - 1) (memKnownGammaBase p α) k t) /
              10) * memKnownPotWeight p α k := by
  have hq : 1 ≤ p - 1 := by omega
  have hγ := memKnownGammaBase_bounds hp hα₁ hα₂
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact ⟨vandermondeExtrapCond_memExtrap hq hγ, sumThetaInUnit_memExtrap hq hγ,
    fun k ↦ potWeight_contraction_of_exponents hq hγ (memKnownGammaBase_apply p α)
      ((div_le_one (by nlinarith)).mpr (by nlinarith)) (memKnownPotWeight_apply p α)
      (memKnownPotExp_le_third (by omega) hα₁ hα₂) k⟩

/-- Vandermonde extrapolation, unit-interval weight sum, and potential weight contraction for the
unknown-`α` multi-extrapolated schedule. -/
theorem memUnknownSchedule_properties {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    VandermondeExtrapCond (p - 1) (memExtrapGamma (memUnknownGammaBase p))
        (memExtrapTheta (p - 1) (memUnknownGammaBase p)) ∧
      SumThetaInUnit (p - 1) (memExtrapTheta (p - 1) (memUnknownGammaBase p)) ∧
      ∀ k : ℕ,
        (1 - ∑ t ∈ Finset.Icc 1 (p - 1), memExtrapTheta (p - 1) (memUnknownGammaBase p) k t) *
            memUnknownPotWeight p α (k + 1) ≤
          (1 - (∑ t ∈ Finset.Icc 1 (p - 1), memExtrapTheta (p - 1) (memUnknownGammaBase p) k t) /
              10) * memUnknownPotWeight p α k := by
  have hq : 1 ≤ p - 1 := by omega
  have hγ := memUnknownGammaBase_bounds hp
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact ⟨vandermondeExtrapCond_memExtrap hq hγ, sumThetaInUnit_memExtrap hq hγ,
    fun k ↦ potWeight_contraction_of_exponents hq hγ (memUnknownGammaBase_apply p)
      ((div_le_one (by linarith)).mpr (by nlinarith)) (memUnknownPotWeight_apply p α)
      (memUnknownPotExp_le_third (by omega) hα₁ hα₂) k⟩

/-! ### Telescoping rate analysis and oracle complexity (Theorems 3 & 4) -/

private lemma add_three_rpow_le_two_mul {K : ℕ} (hK : 5 ≤ K) {e : ℝ} (he₀ : 0 ≤ e)
    (he₁ : e ≤ 1) : ((K : ℝ) + 3) ^ e ≤ 2 * (K : ℝ) ^ e := by
  have hK5 : (5 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_pos : 0 < (K : ℝ) := by linarith
  have hr : (((K : ℝ) + 3) / (K : ℝ)) ^ e ≤ 2 :=
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hK_pos).mpr (by linarith)) he₀).trans
      ((Real.rpow_le_rpow_of_exponent_le one_le_two he₁).trans_eq (Real.rpow_one 2))
  rwa [Real.div_rpow (by positivity) hK_pos.le, div_le_iff₀ (Real.rpow_pos_of_pos hK_pos e)] at hr

private lemma half_le_log_two_and_inv_eight_lt_exp_neg_one :
    (1 / 2 : ℝ) ≤ Real.log 2 ∧ (1 / 8 : ℝ) < Real.exp (-1) := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at hh
  have hlog8 : 1 < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  exact ⟨by linarith, by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 8)] using Real.exp_lt_exp.mpr hlog8⟩

private lemma one_le_thirty_young {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    1 ≤ (30 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) := by
  have hm := mul_le_mul (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 30)
    (div_nonneg zero_le_one (sub_pos.mpr hα₁).le)) (one_le_young_alpha_const hα₁ hα₂)
    zero_le_one (by positivity)
  linarith [show (30 : ℝ) ^ (1 / (α - 1)) * ((α - 1) * (2 / α) ^ (α / (α - 1))) =
    (30 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) by ring]

private lemma rate_term_le_of_four_le {M β c K : ℝ} (hM : 4 ≤ M) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hc₀ : 0 < c) (hc₁ : c < 1) (hK₀ : 0 < K)
    (hhor : ((2 * M / (β * c)) * Real.log (2 * M / (β * c))) ^ (1 / β) ≤ K) :
    M * Real.log K / K ^ β ≤ c := by
  have hM_pos : 0 < M := by linarith
  set u : ℝ := β * c / (2 * M)
  have hu₀ : 0 < u := div_pos (mul_pos hβ₀ hc₀) (by positivity)
  have hu₁ : u < Real.exp (-1) := (show u < 1 / 8 by
    dsimp [u]; rw [div_lt_iff₀ (by positivity)]; nlinarith).trans
    half_le_log_two_and_inv_eight_lt_exp_neg_one.2
  have hinv := rpow_neg_mul_log_le (v := K) hβ₀ hβ₁ hu₀ hu₁
    (by rw [← one_div u, one_div_div (β * c) (2 * M)]; exact hhor)
  rw [show 2 * u / β = c / M by dsimp [u]; field_simp [hM_pos.ne', hβ₀.ne']] at hinv
  have hm := mul_le_mul_of_nonneg_left hinv hM_pos.le; rw [mul_div_cancel₀ _ hM_pos.ne'] at hm
  exact (show M * Real.log K / K ^ β = M * (K ^ (-β) * Real.log K) by
    rw [Real.rpow_neg hK₀.le, div_eq_mul_inv]; ring).trans_le hm

private lemma multiExtrap_step_err_le {p : ℕ} (hp2 : 2 ≤ p) {Lₚ σ α : ℝ} (hLp : 0 < Lₚ)
    (hσ : 0 < σ) (hα1 : 1 < α) (hα2 : α ≤ 2) {η γBase pSeq : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hγ : ∀ k : ℕ, 0 < γBase k ∧ γBase k ≤ 1 / 2) (hp_pos : ∀ k, 0 < pSeq k)
    (hp_two : ∀ k, pSeq (k + 1) ≤ 2 * pSeq k) (k : ℕ) :
    let q := p - 1; let γ := memExtrapGamma γBase; let θ := memExtrapTheta q γBase
    let sθ := ∑ t ∈ Finset.Icc 1 q, θ k t
    (α - 1) * (2 * η k) ^ (α / (α - 1)) /
        (α ^ (α / (α - 1)) * (pSeq k * sθ / 10) ^ (1 / (α - 1))) +
      3 * (p : ℝ) ^ (α - 1) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α * pSeq (k + 1) *
        sθ ^ (1 - α) * (η k) ^ (α * (p : ℝ)) *
        (1 + ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α / (γ k t) ^ (α * (p : ℝ))) +
      2 * ((p : ℝ) - 1) ^ (α - 1) * σ ^ α * pSeq (k + 1) * ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α ≤
    (30 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) *
        ((η k) ^ (α / (α - 1)) / (pSeq k * γBase k) ^ (1 / (α - 1))) +
      306 * (p : ℝ) ^ (2 * α * (p : ℝ)) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α *
        (pSeq k * (γBase k) ^ (1 - α * (p : ℝ)) * (η k) ^ (α * (p : ℝ))) +
      64 * ((p : ℝ) - 1) ^ α * σ ^ α * (pSeq k * (γBase k) ^ α) := by
  intro q γ θ sθ
  have hq1 : 1 ≤ q := by omega
  have hp_cast : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hα_pos : 0 < α := zero_lt_one.trans hα1; have hα_sub : 0 < α - 1 := sub_pos.mpr hα1
  have hγ_pos := (hγ k).1; have hγ_le := (hγ k).2; have hpk_pos := hp_pos k; have hηk := hη k
  have hpi3 : 1 + Real.pi ^ 2 / 6 < 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hsθ_ge : γBase k / 3 ≤ sθ :=
    (div_le_div_of_nonneg_left hγ_pos.le (by positivity) hpi3.le).trans
      (sum_memExtrapTheta_gt hq1 hγ k).le
  have hsθ_pos : 0 < sθ := lt_of_lt_of_le (by positivity) hsθ_ge
  have h4α_le : (4 : ℝ) ^ α ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα2).trans_eq (by norm_num)
  have hcard_q : ((Finset.Icc 1 q).card : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.card_Icc, show q + 1 - 1 = p - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hden := Real.rpow_le_rpow (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hsθ_ge hpk_pos.le] :
        pSeq k * γBase k / 30 ≤ pSeq k * sθ / 10) (div_pos zero_lt_one hα_sub).le
    have hnum : (2 * η k) ^ (α / (α - 1)) / α ^ (α / (α - 1)) =
        (2 / α) ^ (α / (α - 1)) * (η k) ^ (α / (α - 1)) := by
      rw [← Real.div_rpow (by positivity) hα_pos.le, show 2 * η k / α = (2 / α) * η k by ring,
        Real.mul_rpow (by positivity) hηk.le]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hden (by positivity))).trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num) (1 / (α - 1)), div_mul_eq_div_div,
      mul_div_assoc (α - 1), hnum, div_div_eq_mul_div]; ring
  · have hsθ_rpow : sθ ^ (1 - α) ≤ 3 * (γBase k) ^ (1 - α) := by
      have h1 : sθ ^ (1 - α) ≤ (γBase k / 3) ^ (1 - α) := by
        rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg hsθ_pos.le,
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hsθ_ge hα_sub.le)
      have h2 : (γBase k / 3) ^ (1 - α) = (3 : ℝ) ^ (α - 1) * (γBase k) ^ (1 - α) := by
        rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg (by positivity),
          Real.div_rpow hγ_pos.le (by norm_num), inv_div, div_eq_mul_inv,
          ← Real.rpow_neg hγ_pos.le]
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
          (Real.rpow_one 3)) (by positivity)))
    set Eγ : ℝ := (γBase k) ^ (α - α * (p : ℝ))
    set Ep : ℝ := (p : ℝ) ^ (2 * α * (p : ℝ) - 2 * α)
    set S_rat : ℝ := ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α / (γ k t) ^ (α * (p : ℝ))
    have hsum_r : S_rat ≤ 16 * ((p : ℝ) - 1) * Eγ * Ep := by
      have hs : S_rat ≤ ∑ _t ∈ Finset.Icc 1 q, 16 * Eγ * Ep := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1
        have ht_le : (t : ℝ) ≤ p := by
          exact_mod_cast ((Finset.mem_Icc.mp ht).2.trans (p.sub_le 1))
        have hnum : |θ k t| ^ α ≤ 16 * (γBase k) ^ α / ((t : ℝ) ^ 2) ^ α := by
          refine (Real.rpow_le_rpow (abs_nonneg _)
            (abs_memExtrapTheta_le hγ k ht) hα_pos.le).trans ?_
          rw [Real.div_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) hγ_pos.le]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4α_le (by positivity))
            (by positivity)
        have ht_exp : (((t : ℝ) ^ 2) ^ (α * (p : ℝ)) / ((t : ℝ) ^ 2) ^ α) ≤ Ep := by
          rw [← Real.rpow_sub (sq_pos_of_pos ht_pos), ← Real.rpow_natCast (t : ℝ) 2,
            ← Real.rpow_mul ht_pos.le, show ((2 : ℕ) : ℝ) * (α * (p : ℝ) - α) =
              2 * α * (p : ℝ) - 2 * α by push_cast; ring]
          exact Real.rpow_le_rpow ht_pos.le ht_le (by nlinarith)
        rw [show (γ k t) ^ (α * (p : ℝ)) =
          (γBase k) ^ (α * (p : ℝ)) / ((t : ℝ) ^ 2) ^ (α * (p : ℝ)) by
            dsimp [γ]; rw [memExtrapGamma_apply, Real.div_rpow hγ_pos.le (by positivity)]]
        refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
        rw [show (16 * (γBase k) ^ α / ((t : ℝ) ^ 2) ^ α) /
          ((γBase k) ^ (α * (p : ℝ)) / ((t : ℝ) ^ 2) ^ (α * (p : ℝ))) =
          16 * Eγ * (((t : ℝ) ^ 2) ^ (α * (p : ℝ)) / ((t : ℝ) ^ 2) ^ α) by
            dsimp [Eγ]; rw [Real.rpow_sub hγ_pos]; field_simp]
        exact mul_le_mul_of_nonneg_left ht_exp (by dsimp [Eγ]; positivity)
      exact hs.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard_q]; ring)
    have h1_plus : 1 + S_rat ≤ 17 * Eγ * (p : ℝ) ^ (2 * α * (p : ℝ) - 2 * α + 1) := by
      have hEγ1 : 1 ≤ Eγ := by
        dsimp [Eγ]
        rw [show α - α * (p : ℝ) = -(α * ((p : ℝ) - 1)) by ring, Real.rpow_neg hγ_pos.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hγ_pos _)).mpr
          ((Real.rpow_le_rpow hγ_pos.le (by linarith) (by nlinarith)).trans_eq (Real.one_rpow _))
      have hEp1 : 1 ≤ Ep := Real.one_le_rpow (by linarith) (by nlinarith)
      have h17 : 1 + S_rat ≤ 17 * ((p : ℝ) * Eγ * Ep) := by
        have : 1 ≤ ((p : ℝ) - 1) * Eγ := by nlinarith
        nlinarith [mul_nonneg (by linarith : 0 ≤ Eγ) (by linarith : 0 ≤ Ep)]
      refine h17.trans_eq ?_
      have hp_pow : (p : ℝ) * Ep = (p : ℝ) ^ (2 * α * (p : ℝ) - 2 * α + 1) := by
        dsimp [Ep]; nth_rw 1 [← Real.rpow_one (p : ℝ)]; rw [← Real.rpow_add (by linarith)]
        congr 1; ring
      rw [← hp_pow]; ring
    have hfac : 0 < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr p.factorial_pos
    have h1_nn : 0 ≤ 1 + S_rat := add_nonneg zero_le_one (Finset.sum_nonneg fun t _ ↦
      div_nonneg (by positivity) (Real.rpow_nonneg
        (by dsimp [γ]; rw [memExtrapGamma_apply]; positivity) _))
    have hpr := mul_le_mul (mul_le_mul (hp_two k) hsθ_rpow (by positivity) (by positivity))
      h1_plus h1_nn (by positivity)
    have hγ_c : (γBase k) ^ (1 - α) * Eγ = (γBase k) ^ (1 - α * (p : ℝ)) := by
      dsimp [Eγ]; rw [← Real.rpow_add hγ_pos]; congr 1; ring
    have hp_c : (p : ℝ) ^ (α - 1) * (p : ℝ) ^ (2 * α * (p : ℝ) - 2 * α + 1) ≤
        (p : ℝ) ^ (2 * α * (p : ℝ)) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    set C₀ : ℝ := 3 * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α * (η k) ^ (α * (p : ℝ))
    have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
    rw [show 3 * (p : ℝ) ^ (α - 1) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α * pSeq (k + 1) *
      sθ ^ (1 - α) * (η k) ^ (α * (p : ℝ)) * (1 + S_rat) =
      C₀ * (p : ℝ) ^ (α - 1) * (pSeq (k + 1) * sθ ^ (1 - α) * (1 + S_rat)) by dsimp [C₀]; ring]
    refine (mul_le_mul_of_nonneg_left hpr (mul_nonneg hC₀_nn (by positivity))).trans ?_
    rw [show C₀ * (p : ℝ) ^ (α - 1) * ((2 * pSeq k) * (3 * (γBase k) ^ (1 - α)) *
      (17 * Eγ * (p : ℝ) ^ (2 * α * (p : ℝ) - 2 * α + 1))) =
      102 * C₀ * pSeq k * (γBase k) ^ (1 - α * (p : ℝ)) *
        ((p : ℝ) ^ (α - 1) * (p : ℝ) ^ (2 * α * (p : ℝ) - 2 * α + 1)) by rw [← hγ_c]; ring]
    exact (mul_le_mul_of_nonneg_left hp_c (by positivity)).trans_eq (by dsimp [C₀]; ring)
  · have hsθ_a : ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α ≤ 16 * ((p : ℝ) - 1) * (γBase k) ^ α := by
      have hs : ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α ≤
          ∑ _t ∈ Finset.Icc 1 q, 16 * (γBase k) ^ α := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr (Finset.mem_Icc.mp ht).1; nlinarith
        have hab := (abs_memExtrapTheta_le hγ k ht).trans
          ((div_le_div_of_nonneg_left (by positivity) zero_lt_one ht1).trans_eq (div_one _))
        exact (Real.rpow_le_rpow (abs_nonneg _) hab hα_pos.le).trans
          ((Real.mul_rpow (by norm_num) hγ_pos.le).le.trans
            (mul_le_mul_of_nonneg_right h4α_le (by positivity)))
      exact hs.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard_q]; ring)
    have hp1 : ((p : ℝ) - 1) ^ (α - 1) * ((p : ℝ) - 1) = ((p : ℝ) - 1) ^ α := by
      nth_rw 2 [← Real.rpow_one ((p : ℝ) - 1)]; rw [← Real.rpow_add (by linarith), sub_add_cancel]
    have hpr := mul_le_mul (hp_two k) hsθ_a (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by positivity)
    rw [show 2 * ((p : ℝ) - 1) ^ (α - 1) * σ ^ α * pSeq (k + 1) *
        ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α =
      (2 * ((p : ℝ) - 1) ^ (α - 1) * σ ^ α) *
        (pSeq (k + 1) * ∑ t ∈ Finset.Icc 1 q, |θ k t| ^ α) by ring]
    exact (mul_le_mul_of_nonneg_left hpr
      (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (by linarith) _)) (by positivity))
      ).trans_eq (by rw [← hp1]; ring)

section ComplexityTheorems

variable {n p : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ Lₚ σ α : ℝ} {ξ : ℕ → Ω → Ξ}

private lemma powerLaw_multiExtrap_rate_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hH : HighOrderSmoothAssumption f p Lₚ)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {η γBase pSeq : ℕ → ℝ} {eη eγ ep δ W : ℝ} {K : ℕ}
    (hη_eq : ∀ k, η k = 1 / ((k : ℝ) + 4) ^ eη) (hγ_eq : ∀ k, γBase k = 1 / ((k : ℝ) + 4) ^ eγ)
    (hp_eq : ∀ k, pSeq k = ((k : ℝ) + 4) ^ ep) (heη_half : 1 ≤ 2 * eη) (heη_le1 : eη ≤ 1)
    (hep_third : ep ≤ 1 / 3) (hγ : ∀ k, 0 < γBase k ∧ γBase k ≤ 1 / 2)
    (hp_step : ∀ k, (1 - ∑ t ∈ Finset.Icc 1 (p - 1), memExtrapTheta (p - 1) γBase k t) *
        pSeq (k + 1) ≤
      (1 - (∑ t ∈ Finset.Icc 1 (p - 1), memExtrapTheta (p - 1) γBase k t) / 10) * pSeq k)
    (he2 : -eη * (α / (α - 1)) - (ep - eγ) * (1 / (α - 1)) = -1 + δ)
    (he3 : ep - eγ * (1 - α * (p : ℝ)) - eη * (α * (p : ℝ)) ≤ -1)
    (he4 : ep - eγ * α = -1 + δ) (hW_nn : 0 ≤ W) (hW : ∀ k < K, ((k : ℝ) + 4) ^ δ ≤ W)
    (hK : 5 ≤ K) {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (multiExtrapIter G x₀ (p - 1) η (memExtrapGamma γBase)
        (memExtrapTheta (p - 1) γBase) ξ (ι_K ω) ω)‖ ∂P) ≤
      (2 / (K : ℝ) ^ (1 - eη)) *
        (2 * (f x₀ - fLow + (4 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ α + L₁ / 2 +
          306 * (p : ℝ) ^ (2 * α * (p : ℝ)) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α +
          ((30 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
            64 * ((p : ℝ) - 1) ^ α * σ ^ α) * W) * Real.log (K : ℝ)) := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hp2 := hH.two_le_p; have hp_cast : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hq : 1 ≤ p - 1 := by omega
  have heη_pos : 0 < eη := by linarith
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by
    rw [hη_eq k]; exact one_div_pos.mpr (Real.rpow_pos_of_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) eη)
  have hη_anti : ∀ {j k}, j ≤ k → η k ≤ η j := fun {j k} hjk ↦ by
    rw [hη_eq k, hη_eq j]
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) eη)
      (Real.rpow_le_rpow (by linarith) (by exact_mod_cast Nat.add_le_add_right hjk 4) heη_pos.le)
  have hp_pos : ∀ k, 0 < pSeq k := fun k ↦ by
    rw [hp_eq k]; exact Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) ep
  have hp_zero : pSeq 0 ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hp_eq 0, Nat.cast_zero, zero_add]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hep_third
  have hp_two : ∀ k, pSeq (k + 1) ≤ 2 * pSeq k := fun k ↦ by
    have hk4 : 0 < (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : 1 / (3 * ((k : ℝ) + 4)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [← div_le_iff₀ (hp_pos k), hp_eq (k + 1), hp_eq k]
    exact (rpow_succ_add_four_div_le hep_third k).trans (by linarith)
  set q := p - 1; set γ := memExtrapGamma γBase; set θ := memExtrapTheta q γBase
  set xIter := multiExtrapIter G x₀ q η γ θ ξ; set mDir := multiExtrapDir G x₀ q η γ θ ξ
  set Cy : ℝ := (30 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1))
  set Cp : ℝ := 306 * (p : ℝ) ^ (2 * α * (p : ℝ)) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α
  set Cσ : ℝ := 64 * ((p : ℝ) - 1) ^ α * σ ^ α
  let P_pot : ℕ → ℝ := fun m ↦ ∫ ω, potentialSeq f α pSeq xIter mDir m ω ∂P
  let g_exp : ℕ → ℝ := fun k ↦ ∫ ω, ‖∇ f (xIter k ω)‖ ∂P
  let B : ℕ → ℝ := fun k ↦ (L₁ / 2) * (η k) ^ 2 +
    Cy * ((η k) ^ (α / (α - 1)) / (pSeq k * γBase k) ^ (1 / (α - 1))) +
    Cp * (pSeq k * (γBase k) ^ (1 - α * (p : ℝ)) * (η k) ^ (α * (p : ℝ))) +
    Cσ * (pSeq k * (γBase k) ^ α)
  have hstep : ∀ k : ℕ, η k * g_exp k ≤ P_pot k - P_pot (k + 1) + B k := fun k ↦ by
    have hpot := integral_potentialSeq_multiExtrap_succ_le hB hH hξ x₀ hη_pos
      (fun j _ ht ↦ memExtrapGamma_mem_Ioo hγ j ht) (vandermondeExtrapCond_memExtrap hq hγ)
      (sumThetaInUnit_memExtrap hq hγ) hp_pos hp_step k
    have herr := multiExtrap_step_err_le hp2 hH.Lₚ_pos hB.σ_pos hB.one_lt_α hB.α_le_two
      hη_pos hγ hp_pos hp_two k
    dsimp only [P_pot, g_exp, B, q, γ, θ, xIter, mDir, Cy, Cp, Cσ] at hpot herr ⊢; linarith
  have hP0 : P_pot 0 ≤ f x₀ + (4 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ α := by
    have he0' : Integrable (fun ω ↦ ‖G x₀ (ξ 0 ω) - ∇ f x₀‖ ^ α) P := by
      simpa [xIter, mDir] using integrable_multiExtrapDir_sub_grad_rpow hB hξ x₀ q η γ θ 0
    dsimp only [P_pot]
    rw [show potentialSeq f α pSeq xIter mDir 0 =
        fun ω ↦ f x₀ + pSeq 0 * ‖G x₀ (ξ 0 ω) - ∇ f x₀‖ ^ α by
          ext ω; simp [potentialSeq_apply, xIter, mDir],
      integral_add (integrable_const (f x₀)) (he0'.const_mul (pSeq 0)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    linarith [mul_le_mul hp_zero (integral_init_central_moment_le hB hξ x₀)
      (integral_nonneg fun _ ↦ by positivity) (by positivity)]
  have hPK : fLow ≤ P_pot K := by
    simpa [P_pot, integral_const, probReal_univ] using integral_mono (integrable_const fLow)
      (integrable_potentialSeq_multiExtrap hB hξ x₀ q η γ θ pSeq K) fun ω ↦ by
        rw [potentialSeq_apply]
        linarith [hB.lower_bound (xIter K ω), mul_nonneg (hp_pos K).le
          (Real.rpow_nonneg (norm_nonneg (mDir K ω - ∇ f (xIter K ω))) α)]
  have hsum_η : η (K - 1) * ∑ k ∈ Finset.range K, g_exp k ≤
      ∑ k ∈ Finset.range K, B k + (P_pot 0 - P_pot K) := by
    rw [Finset.mul_sum]
    have hs1 : ∑ k ∈ Finset.range K, η (K - 1) * g_exp k ≤
        ∑ k ∈ Finset.range K, (P_pot k - P_pot (k + 1) + B k) :=
      Finset.sum_le_sum fun k hk ↦
        (mul_le_mul_of_nonneg_right (hη_anti (by have := Finset.mem_range.mp hk; omega))
          (integral_nonneg fun _ ↦ norm_nonneg _)).trans (hstep k)
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' P_pot K] at hs1
    exact hs1.trans_eq (by ring)
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hηK := hη_pos (K - 1)
  set A : ℝ := f x₀ - fLow + (4 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ α
  rw [integral_norm_grad_multiExtrapIter_uniform hB hξ x₀ q η γ θ hι,
    show (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, g_exp k =
      (1 / ((K : ℝ) * η (K - 1))) * (η (K - 1) * ∑ k ∈ Finset.range K, g_exp k) by
        field_simp [hK_pos.ne', hηK.ne']]
  refine (mul_le_mul_of_nonneg_left (show η (K - 1) * ∑ k ∈ Finset.range K, g_exp k ≤
      A + ∑ k ∈ Finset.range K, B k by dsimp [A]; linarith) (by positivity)).trans ?_
  have hCy_nn : 0 ≤ Cy := zero_le_one.trans (one_le_thirty_young hB.one_lt_α hB.α_le_two)
  have hCp_nn : 0 ≤ Cp := by
    have := hH.Lₚ_pos; have : 0 < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr p.factorial_pos
    dsimp [Cp]; positivity
  have hCσ_nn : 0 ≤ Cσ := by
    have := hB.σ_pos; dsimp [Cσ]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by positivity)
  have hB_le : ∀ k ∈ Finset.range K, B k ≤ (L₁ / 2 + Cp + (Cy + Cσ) * W) * (1 / ((k : ℝ) + 4)) :=
    fun k hk ↦ by
      set t : ℝ := (k : ℝ) + 4
      have ht_pos : 0 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have ht_ge1 : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hη_t : η k = t ^ (-eη) := by rw [hη_eq k, one_div, ← Real.rpow_neg ht_pos.le]
      have hγ_t : γBase k = t ^ (-eγ) := by rw [hγ_eq k, one_div, ← Real.rpow_neg ht_pos.le]
      have ht_W : t ^ (-1 + δ) ≤ W * (1 / t) := by
        rw [Real.rpow_add ht_pos, Real.rpow_neg_one, ← one_div, mul_comm (1 / t)]
        exact mul_le_mul_of_nonneg_right (hW k (Finset.mem_range.mp hk)) (by positivity)
      have h1 : (η k) ^ 2 ≤ 1 / t := by
        rw [hη_t, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le, one_div,
          ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le ht_ge1 (by push_cast; linarith)
      have h2 : (η k) ^ (α / (α - 1)) / (pSeq k * γBase k) ^ (1 / (α - 1)) ≤ W * (1 / t) := by
        rw [hη_t, hp_eq k, hγ_t, ← Real.rpow_add ht_pos, ← sub_eq_add_neg,
          ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le, ← Real.rpow_sub ht_pos, he2]
        exact ht_W
      have h3 : pSeq k * (γBase k) ^ (1 - α * (p : ℝ)) * (η k) ^ (α * (p : ℝ)) ≤ 1 / t := by
        rw [hp_eq k, hγ_t, hη_t, ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
      have h4 : pSeq k * (γBase k) ^ α ≤ W * (1 / t) := by
        rw [hp_eq k, hγ_t, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos,
          show ep + -eγ * α = ep - eγ * α by ring, he4]; exact ht_W
      dsimp [B]
      linarith [mul_le_mul_of_nonneg_left h1 (by have := hB.L₁_pos; positivity : 0 ≤ L₁ / 2),
        mul_le_mul_of_nonneg_left h2 hCy_nn, mul_le_mul_of_nonneg_left h3 hCp_nn,
        mul_le_mul_of_nonneg_left h4 hCσ_nn]
  have hKη_le : 1 / ((K : ℝ) * η (K - 1)) ≤ 2 / (K : ℝ) ^ (1 - eη) := by
    rw [hη_eq (K - 1), show ((K - 1 : ℕ) : ℝ) + 4 = (K : ℝ) + 3 by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring,
      show 1 / ((K : ℝ) * (1 / ((K : ℝ) + 3) ^ eη)) = ((K : ℝ) + 3) ^ eη / (K : ℝ) by
        field_simp [hK_pos.ne']]
    have hpow : (K : ℝ) ^ eη / (K : ℝ) = 1 / (K : ℝ) ^ (1 - eη) := by
      nth_rw 2 [← Real.rpow_one (K : ℝ)]
      rw [← Real.rpow_sub hK_pos, one_div, ← Real.rpow_neg hK_pos.le]; congr 1; ring
    exact (div_le_div_of_nonneg_right (add_three_rpow_le_two_mul hK heη_pos.le heη_le1)
      hK_pos.le).trans_eq (by rw [show 2 * (K : ℝ) ^ eη / (K : ℝ) =
        2 * ((K : ℝ) ^ eη / (K : ℝ)) by ring, hpow]; ring)
  have hA_nn : 0 ≤ A := by
    dsimp [A]; have := hB.lower_bound x₀; have := hB.σ_pos
    linarith [show 0 ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ α by positivity]
  have hs1 := Finset.sum_le_sum hB_le; rw [← Finset.mul_sum] at hs1
  have hs2 := mul_le_mul_of_nonneg_left (sum_range_inv_add_four_le_two_log hK)
    (by have := hB.L₁_pos; positivity : 0 ≤ L₁ / 2 + Cp + (Cy + Cσ) * W)
  have hA_log := le_mul_of_one_le_right hA_nn (by
    linarith [Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ K) : (2 : ℝ) ≤ K),
      half_le_log_two_and_inv_eight_lt_exp_neg_one.1] : 1 ≤ 2 * Real.log (K : ℝ))
  exact mul_le_mul hKη_le (by linarith) (add_nonneg hA_nn (Finset.sum_nonneg fun k _ ↦ by
    dsimp [B]; have := hB.L₁_pos; have := hη_pos k; have := hp_pos k; have := (hγ k).1
    positivity)) (by positivity)

private lemma memComplexity_const_bounds (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hH : HighOrderSmoothAssumption f p Lₚ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    4 ≤ MpAlpha f x₀ p fLow L₁ Lₚ σ α ∧ 0 < MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α ∧
      4 ≤ MpAlphaHat p σ α := by
  have hp_cast : (2 : ℝ) ≤ p := by exact_mod_cast hH.two_le_p
  have := hB.lower_bound x₀; have := hB.L₁_pos; have := hH.Lₚ_pos; have := hB.σ_pos
  have : 0 < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr p.factorial_pos
  have hy := one_le_thirty_young hB.one_lt_α hB.α_le_two
  have h1 : 0 ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ α := by positivity
  have h2 : 0 ≤ 306 * (p : ℝ) ^ (2 * α * (p : ℝ)) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α := by
    positivity
  have h2' : 0 ≤ 306 * (p : ℝ) ^ (2 * (p : ℝ) * α) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α := by
    positivity
  have h3 : 0 ≤ 64 * ((p : ℝ) - 1) ^ α * σ ^ α :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by positivity)
  rw [MpAlpha_def, MpAlphaTilde_def, MpAlphaHat_def]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Pre-inversion stationarity rate bound for multi-extrapolated momentum with known `α`. -/
theorem multiExtrap_known_rate_bound
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hH : HighOrderSmoothAssumption f p Lₚ)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {K : ℕ} (hK : 5 ≤ K) {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (multiExtrapIter G x₀ (p - 1) (memKnownEta p α)
        (memExtrapGamma (memKnownGammaBase p α))
        (memExtrapTheta (p - 1) (memKnownGammaBase p α)) ξ (ι_K ω) ω)‖ ∂P) ≤
      MpAlpha f x₀ p fLow L₁ Lₚ σ α * Real.log (K : ℝ) /
        (K : ℝ) ^ (((p : ℝ) * (α - 1)) / ((p : ℝ) * (2 * α - 1) + α - 1)) := by
  have hp2 := hH.two_le_p; have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hα1 := hB.one_lt_α; have hα2 := hB.α_le_two
  have hD : 0 < (p : ℝ) * (2 * α - 1) + α - 1 := by nlinarith
  refine (powerLaw_multiExtrap_rate_le hB hH hξ x₀ (memKnownEta_apply p α)
    (memKnownGammaBase_apply p α) (memKnownPotWeight_apply p α)
    (by rw [mul_div_assoc', le_div_iff₀ hD]; nlinarith) ((div_le_one hD).mpr (by nlinarith))
    (memKnownPotExp_le_third (by omega) hα1 hα2) (memKnownGammaBase_bounds hp2 hα1 hα2)
    (memKnownSchedule_properties hp2 hα1 hα2).2.2 (δ := 0) (W := 1)
    (by field_simp (disch := nlinarith); ring)
    (le_of_eq (by field_simp (disch := nlinarith); ring))
    (by field_simp (disch := nlinarith); ring) zero_le_one (fun _ _ ↦ by simp) hK hι).trans_eq ?_
  rw [show 1 - ((p : ℝ) * α + α - 1) / ((p : ℝ) * (2 * α - 1) + α - 1) =
    ((p : ℝ) * (α - 1)) / ((p : ℝ) * (2 * α - 1) + α - 1) by
      field_simp (disch := nlinarith); ring, MpAlpha_def]
  ring

/-- Oracle complexity of multi-extrapolated momentum with known tail exponent `α`. -/
theorem multiExtrap_known_complexity
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hH : HighOrderSmoothAssumption f p Lₚ)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {K : ℕ} {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K)
    (hK : max (((2 * ((p : ℝ) * (2 * α - 1) + α - 1) * MpAlpha f x₀ p fLow L₁ Lₚ σ α /
            ((p : ℝ) * (α - 1) * ε)) *
          Real.log (2 * ((p : ℝ) * (2 * α - 1) + α - 1) * MpAlpha f x₀ p fLow L₁ Lₚ σ α /
            ((p : ℝ) * (α - 1) * ε))) ^
          (((p : ℝ) * (2 * α - 1) + α - 1) / ((p : ℝ) * (α - 1)))) 5 ≤ (K : ℝ)) :
    (∫ ω, ‖∇ f (multiExtrapIter G x₀ (p - 1) (memKnownEta p α)
        (memExtrapGamma (memKnownGammaBase p α))
        (memExtrapTheta (p - 1) (memKnownGammaBase p α)) ξ (ι_K ω) ω)‖ ∂P) ≤ ε := by
  have hp_cast : (2 : ℝ) ≤ p := by exact_mod_cast hH.two_le_p
  have hK5 : 5 ≤ K := by exact_mod_cast (le_max_right _ _).trans hK
  set D : ℝ := (p : ℝ) * (2 * α - 1) + α - 1
  have hD : 0 < D := by dsimp [D]; nlinarith [hB.one_lt_α]
  set β : ℝ := ((p : ℝ) * (α - 1)) / D; set M : ℝ := MpAlpha f x₀ p fLow L₁ Lₚ σ α
  refine (multiExtrap_known_rate_bound hB hH hξ x₀ hK5 hι).trans
    (rate_term_le_of_four_le (memComplexity_const_bounds hB hH x₀).1
      (div_pos (mul_pos (by linarith) (sub_pos.mpr hB.one_lt_α)) hD)
      ((div_lt_one hD).mpr (by dsimp [D]; nlinarith [hB.one_lt_α])) hε₀ hε₁
      (by exact_mod_cast (by omega : 0 < K)) ?_)
  rw [show 2 * M / (β * ε) = 2 * D * M / ((p : ℝ) * (α - 1) * ε) by
      dsimp [β]; field_simp [hD.ne'], one_div_div ((p : ℝ) * (α - 1)) D]
  exact (le_max_left _ _).trans hK

/-- Pre-inversion stationarity rate bound for multi-extrapolated momentum with unknown `α`. -/
theorem multiExtrap_unknown_rate_bound
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hH : HighOrderSmoothAssumption f p Lₚ)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {K : ℕ} (hK : 5 ≤ K) {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (multiExtrapIter G x₀ (p - 1) (memUnknownEta p)
        (memExtrapGamma (memUnknownGammaBase p))
        (memExtrapTheta (p - 1) (memUnknownGammaBase p)) ξ (ι_K ω) ω)‖ ∂P) ≤
      MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α * Real.log (K : ℝ) /
          (K : ℝ) ^ ((p : ℝ) / (3 * (p : ℝ) + 1)) +
        MpAlphaHat p σ α * Real.log (K : ℝ) /
          (K : ℝ) ^ ((2 * (p : ℝ) * (α - 1)) / (3 * (p : ℝ) * α + α)) := by
  have hp2 := hH.two_le_p; have hp_cast : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hα1 := hB.one_lt_α; have hα2 := hB.α_le_two
  have hα_pos : 0 < α := zero_lt_one.trans hα1; have hα_ne : α - 1 ≠ 0 := (sub_pos.mpr hα1).ne'
  have hD₁ : 0 < 3 * (p : ℝ) + 1 := by linarith
  have hD₂ : 0 < 3 * (p : ℝ) * α + α := by nlinarith
  have hD₂_eq : 3 * (p : ℝ) * α + α = α * (3 * (p : ℝ) + 1) := by ring
  set δ : ℝ := (p : ℝ) * (2 - α) / (3 * (p : ℝ) * α + α)
  have hδ_nn : 0 ≤ δ := div_nonneg (mul_nonneg (by linarith) (by linarith)) hD₂.le
  have hδ_le1 : δ ≤ 1 := (div_le_one hD₂).mpr (by nlinarith)
  have he3 : (2 * (p : ℝ) * (α - 1) ^ 2 - α) / (3 * (p : ℝ) * α + α) -
      (2 * (p : ℝ) / (3 * (p : ℝ) + 1)) * (1 - α * (p : ℝ)) -
      ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) * (α * (p : ℝ)) ≤ -1 := by
    rw [hD₂_eq, show (2 * (p : ℝ) * (α - 1) ^ 2 - α) / (α * (3 * (p : ℝ) + 1)) -
      (2 * (p : ℝ) / (3 * (p : ℝ) + 1)) * (1 - α * (p : ℝ)) -
      ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) * (α * (p : ℝ)) =
      (-α * (3 * (p : ℝ) + 1) - (p : ℝ) * (α - 1) * (2 - α)) / (α * (3 * (p : ℝ) + 1)) by
        field_simp [hα_pos.ne', hD₁.ne']; ring, div_le_iff₀ (mul_pos hα_pos hD₁)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ (p : ℝ)) (by linarith : 0 ≤ α - 1))
      (by linarith : 0 ≤ 2 - α)]
  have hW : ∀ k < K, ((k : ℝ) + 4) ^ δ ≤ 2 * (K : ℝ) ^ δ := fun k hk ↦ by
    have hk_le : (k : ℝ) + 4 ≤ (K : ℝ) + 3 := by
      linarith [show (k : ℝ) + 1 ≤ K by exact_mod_cast (show k + 1 ≤ K from hk)]
    exact (Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hk_le hδ_nn).trans
      (add_three_rpow_le_two_mul hK hδ_nn hδ_le1)
  refine (powerLaw_multiExtrap_rate_le hB hH hξ x₀ (memUnknownEta_apply p)
    (memUnknownGammaBase_apply p) (memUnknownPotWeight_apply p α)
    (by rw [mul_div_assoc', le_div_iff₀ hD₁]; linarith) ((div_le_one hD₁).mpr (by linarith))
    (memUnknownPotExp_le_third (by omega) hα1 hα2) (memUnknownGammaBase_bounds hp2)
    (memUnknownSchedule_properties hp2 hα1 hα2).2.2 (δ := δ) (W := 2 * (K : ℝ) ^ δ)
    (by dsimp [δ]; rw [hD₂_eq]; field_simp [hα_pos.ne', hD₁.ne', hα_ne]; ring) he3
    (by dsimp [δ]; rw [hD₂_eq]; field_simp [hα_pos.ne', hD₁.ne']; ring) (by positivity) hW hK
    hι).trans_eq ?_
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow2 : (K : ℝ) ^ δ / (K : ℝ) ^ ((p : ℝ) / (3 * (p : ℝ) + 1)) =
      1 / (K : ℝ) ^ ((2 * (p : ℝ) * (α - 1)) / (3 * (p : ℝ) * α + α)) := by
    rw [← Real.rpow_sub hK_pos, one_div, ← Real.rpow_neg hK_pos.le]
    congr 1; dsimp [δ]; rw [hD₂_eq]; field_simp [hα_pos.ne', hD₁.ne']; ring
  rw [show 1 - (2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1) = (p : ℝ) / (3 * (p : ℝ) + 1) by
      field_simp [hD₁.ne']; ring,
    show ∀ a c₁ c₂ n l : ℝ, (2 / a) * (2 * (c₁ + c₂ * (2 * n)) * l) =
      4 * c₁ * l / a + 8 * c₂ * l * (n / a) from fun _ _ _ _ _ ↦ by ring,
    hpow2, MpAlphaTilde_def, MpAlphaHat_def, show 2 * (p : ℝ) * α = 2 * α * (p : ℝ) by ring]
  ring

/-- Oracle complexity of multi-extrapolated momentum with unknown tail exponent `α`, with
nonnegative base clamping `max (...) 0` on the `M̃_{p,α}` term. -/
theorem multiExtrap_unknown_complexity
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hH : HighOrderSmoothAssumption f p Lₚ)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {K : ℕ} {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K)
    (hK : max (max ((max ((4 * (3 * (p : ℝ) + 1) * MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α /
            ((p : ℝ) * ε)) *
          Real.log (4 * (3 * (p : ℝ) + 1) * MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α /
            ((p : ℝ) * ε))) 0) ^ ((3 * (p : ℝ) + 1) / (p : ℝ)))
        (((2 * (3 * (p : ℝ) * α + α) * MpAlphaHat p σ α / ((p : ℝ) * (α - 1) * ε)) *
          Real.log (2 * (3 * (p : ℝ) * α + α) * MpAlphaHat p σ α /
            ((p : ℝ) * (α - 1) * ε))) ^
          ((3 * (p : ℝ) * α + α) / (2 * (p : ℝ) * (α - 1))))) 5 ≤ (K : ℝ)) :
    (∫ ω, ‖∇ f (multiExtrapIter G x₀ (p - 1) (memUnknownEta p)
        (memExtrapGamma (memUnknownGammaBase p))
        (memExtrapTheta (p - 1) (memUnknownGammaBase p)) ξ (ι_K ω) ω)‖ ∂P) ≤ ε := by
  have hp_cast : (2 : ℝ) ≤ p := by exact_mod_cast hH.two_le_p
  have hK5 : 5 ≤ K := by exact_mod_cast (le_max_right _ _).trans hK
  have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hK_pos : 0 < (K : ℝ) := by linarith
  have hK_left := (le_max_left _ _).trans hK
  obtain ⟨_, hM₁, hM₂4⟩ := memComplexity_const_bounds hB hH x₀
  set D₁ : ℝ := 3 * (p : ℝ) + 1; have hD₁ : 0 < D₁ := by dsimp [D₁]; linarith
  set β₁ : ℝ := (p : ℝ) / D₁; set M₁ : ℝ := MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α
  set u₁ : ℝ := (p : ℝ) * ε / (4 * D₁ * M₁)
  have hu₁ : 0 < u₁ := div_pos (by positivity) (by positivity)
  have hinv₁ := rpow_neg_mul_log_le_of_one_le (β := β₁) (div_pos (by linarith) hD₁)
    ((div_lt_one hD₁).mpr (by dsimp [D₁]; linarith)) hu₁ hK_ge1 fun hu_lt ↦ by
      have hgt1 : 1 < 4 * D₁ * M₁ / ((p : ℝ) * ε) := by
        have h1 := one_div_lt_one_div_of_lt hu₁ hu_lt
        rw [one_div_div, one_div, Real.exp_neg, inv_inv] at h1
        exact lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) h1
      have hnn : 0 ≤ (4 * D₁ * M₁ / ((p : ℝ) * ε)) * Real.log (4 * D₁ * M₁ / ((p : ℝ) * ε)) :=
        mul_nonneg (by positivity) (Real.log_nonneg hgt1.le)
      rw [← one_div u₁, one_div_div ((p : ℝ) * ε) (4 * D₁ * M₁), one_div_div (p : ℝ) D₁,
        ← max_eq_left hnn]
      exact (le_max_left _ _).trans hK_left
  rw [show 2 * u₁ / β₁ = ε / (2 * M₁) by
    dsimp [u₁, β₁]; field_simp [hD₁.ne', hM₁.ne', (by linarith : (p : ℝ) ≠ 0)]; ring] at hinv₁
  have hm₁ := mul_le_mul_of_nonneg_left hinv₁ hM₁.le
  rw [show M₁ * (ε / (2 * M₁)) = ε / 2 by field_simp [hM₁.ne']] at hm₁
  have hterm₁ : M₁ * Real.log (K : ℝ) / (K : ℝ) ^ β₁ ≤ ε / 2 :=
    (show M₁ * Real.log (K : ℝ) / (K : ℝ) ^ β₁ = M₁ * ((K : ℝ) ^ (-β₁) * Real.log (K : ℝ)) by
      rw [Real.rpow_neg hK_pos.le, div_eq_mul_inv]; ring).trans_le hm₁
  set D₂ : ℝ := 3 * (p : ℝ) * α + α; have hD₂ : 0 < D₂ := by dsimp [D₂]; nlinarith [hB.one_lt_α]
  set β₂ : ℝ := (2 * (p : ℝ) * (α - 1)) / D₂; set M₂ : ℝ := MpAlphaHat p σ α
  have hterm₂ : M₂ * Real.log (K : ℝ) / (K : ℝ) ^ β₂ ≤ ε / 2 := by
    refine rate_term_le_of_four_le hM₂4
      (div_pos (mul_pos (by linarith) (sub_pos.mpr hB.one_lt_α)) hD₂)
      ((div_lt_one hD₂).mpr (by dsimp [D₂]; nlinarith [hB.one_lt_α]))
      (half_pos hε₀) (by linarith) hK_pos ?_
    rw [show 2 * M₂ / (β₂ * (ε / 2)) = 2 * D₂ * M₂ / ((p : ℝ) * (α - 1) * ε) by
      dsimp [β₂]; field_simp [hD₂.ne'], one_div_div (2 * (p : ℝ) * (α - 1)) D₂]
    exact (le_max_right _ _).trans hK_left
  linarith [multiExtrap_unknown_rate_bound hB hH hξ x₀ hK5 hι]

/-- Unclamped corollary of `multiExtrap_unknown_complexity` in the small-`ε` regime
`1 ≤ 4(3p + 1) M̃_{p,α} / (p ε)`. -/
theorem multiExtrap_unknown_complexity_of_one_le_ratio
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hH : HighOrderSmoothAssumption f p Lₚ)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hratio : 1 ≤ 4 * (3 * (p : ℝ) + 1) * MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α / ((p : ℝ) * ε))
    {K : ℕ} {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K)
    (hK : max (max (((4 * (3 * (p : ℝ) + 1) * MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α /
            ((p : ℝ) * ε)) *
          Real.log (4 * (3 * (p : ℝ) + 1) * MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α /
            ((p : ℝ) * ε))) ^ ((3 * (p : ℝ) + 1) / (p : ℝ)))
        (((2 * (3 * (p : ℝ) * α + α) * MpAlphaHat p σ α / ((p : ℝ) * (α - 1) * ε)) *
          Real.log (2 * (3 * (p : ℝ) * α + α) * MpAlphaHat p σ α /
            ((p : ℝ) * (α - 1) * ε))) ^
          ((3 * (p : ℝ) * α + α) / (2 * (p : ℝ) * (α - 1))))) 5 ≤ (K : ℝ)) :
    (∫ ω, ‖∇ f (multiExtrapIter G x₀ (p - 1) (memUnknownEta p)
        (memExtrapGamma (memUnknownGammaBase p))
        (memExtrapTheta (p - 1) (memUnknownGammaBase p)) ξ (ι_K ω) ω)‖ ∂P) ≤ ε := by
  set R : ℝ := 4 * (3 * (p : ℝ) + 1) * MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α / ((p : ℝ) * ε)
  refine multiExtrap_unknown_complexity hB hH hξ x₀ hε₀ hε₁ hι ?_
  rwa [show 4 * (3 * (p : ℝ) + 1) * MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α / ((p : ℝ) * ε) = R from
    rfl, max_eq_left (mul_nonneg (by linarith) (Real.log_nonneg hratio))]

end ComplexityTheorems

end Papers.arxiv_2506_11214
