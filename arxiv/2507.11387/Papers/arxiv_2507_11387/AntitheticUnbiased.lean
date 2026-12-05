module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences
public import Papers.arxiv_2507_11387.EnergyFourier

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Locally Nonnegative and Antithetic Unbiased-Gradient Repairs

Formalization of Section 7.1.3 unbiased-gradient repairs (`arXiv:2507.11387v1`) under standard
Lean axioms: `energySq_unbiasedGradient_of_nonneg` for locally nonnegative `rawEnergyQuadForm`,
`fourierSq_unbiasedGradient_of_emp` and `fourierSq_unbiasedGradient_lt_two` for `(fourierDiv
(n + α)) ^ 2` (`0 < α < 2` unconditionally for `empiricalMeasureN`), and the `2 < α < 4`
symmetric-antithetic empirical repairs (`antitheticEmpirical_energySq_unbiasedGradient` and
`antitheticEmpirical_fourierSq_unbiasedGradient`) for symmetric `μ` and centered `ν_t` (for
`α > 2`, no i.i.d. `empiricalMeasureN` matches `k ≥ 1` moments almost surely for non-Dirac `μ`),
together with unconditional non-degenerate joint-hypothesis witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_2507_11387

private lemma derivWithin_eqOn_nhds {f g : ℝ → ℝ} {I s : Set ℝ} {θ : ℝ} (hs : s ∈ 𝓝[I] θ)
    (hθ : θ ∈ s) (h : ∀ t ∈ s, f t = g t) : derivWithin f I θ = derivWithin g I θ :=
  Filter.EventuallyEq.derivWithin_eq (eventually_of_mem hs h) (h θ hθ)
private lemma fiber_eq_moments {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) ≤ α)
    (hk' : α < 2 * (k : ℝ) + 2) {μ₀ ρ η : ProbMeasure n} (hρ : ρ ∈ energyMomentFiber n α μ₀)
    (hη : η ∈ energyMomentFiber n α μ₀) : EqualMomentsUpTo k ρ η := by
  simpa only [floor_half_toNat_eq hk hk'] using hρ.2.trans hη.2.symm
private lemma fourierSq_eq_mul_energySq {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) < α)
    (hk' : α < 2 * (k : ℝ) + 2) {ρ η : ProbMeasure n} (hρ : HasRealMoment α ρ)
    (hη : HasRealMoment α η) (heq : EqualMomentsUpTo k ρ η) :
    (fourierDiv ((n : ℝ) + α) ρ η) ^ 2 = energyFourierConst n α * energySq α ρ η := by
  have hc := energyFourierConst_pos (n := n) hk hk'
  have hpos := congrArg (· ^ 2) (higherEnergyFourier_eq hk hk' hρ hη heq)
  rw [mul_pow, sq_sqrt (inv_nonneg.mpr hc.le), energyDiv_sq] at hpos
  rw [hpos, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
private lemma derivWithin_fourierSq_eq {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) < α)
    (hk' : α < 2 * (k : ℝ) + 2) {ρ : ProbMeasure n} {ν : ℝ → ProbMeasure n} {I s : Set ℝ}
    {θ : ℝ} (hs_mem : s ∈ 𝓝[I] θ) (hθs : θ ∈ s) (hρ : HasRealMoment α ρ)
    (hν : ∀ t ∈ s, HasRealMoment α (ν t)) (heq : ∀ t ∈ s, EqualMomentsUpTo k ρ (ν t)) :
    derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + α) ρ (ν t)) ^ 2) I θ =
      energyFourierConst n α * derivWithin (fun t ↦ energySq α ρ (ν t)) I θ := by
  rw [derivWithin_eqOn_nhds hs_mem hθs fun t ht ↦ fourierSq_eq_mul_energySq hk hk' hρ
    (hν t ht) (heq t ht), derivWithin_const_mul_field]
private lemma integral_derivWithin_empQuad_eq {n N M : ℕ} [NeZero M] {α a c : ℝ}
    {μ : ProbMeasure n} {ν : ℝ → ProbMeasure n} {F' : ℝ → EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hθs : θ ∈ s) (hF_diff : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s,
      HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (ν r)) (F' t u) s t)
    (hF'_int : Integrable (F' θ) (μ : Measure _)) (hcross_deriv : HasDerivWithinAt
      (fun t ↦ energyCrossIntegral α μ (ν t)) (∫ u, F' θ u ∂(μ : Measure _)) I θ)
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ)
    (idx : Fin M → Fin N) (φ : Fin M → EuclidVec n → EuclidVec n) (hφm : ∀ k, Measurable (φ k))
    (hφ : ∀ k, MeasurePreserving (φ k) (μ : Measure _) (μ : Measure _))
    (diag : (Fin N → EuclidVec n) → ℝ) (f_x : (Fin N → EuclidVec n) → ℝ → ℝ) (f_μ : ℝ → ℝ)
    (hf_x : ∀ x : Fin N → EuclidVec n, ∀ t ∈ s, f_x x t = a * (2 * ((M : ℝ)⁻¹ * ∑ k : Fin M,
      energyCrossIntegral α (probDirac (φ k (x (idx k)))) (ν t)) - diag x -
      energyCrossIntegral α (ν t) (ν t))) (hf_μ : ∀ t ∈ s, f_μ t = a * (2 *
      energyCrossIntegral α μ (ν t) - c - energyCrossIntegral α (ν t) (ν t))) :
    ∫ x : Fin N → EuclidVec n, derivWithin (f_x x) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) = derivWithin f_μ I θ := by
  by_cases hu : UniqueDiffWithinAt ℝ I θ
  · let μs : Fin N → Measure (EuclidVec n) := fun _ ↦ (μ : Measure _); let Ppi := Measure.pi μs
    let dself := derivWithin (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ
    have hq {f : ℝ → ℝ} {df k : ℝ} (hf : HasDerivWithinAt f df I θ) : HasDerivWithinAt
        (fun t ↦ a * (2 * f t - k - energyCrossIntegral α (ν t) (ν t))) (a * (2 * df - dself))
        I θ := (((hf.const_mul 2).sub (hasDerivWithinAt_const θ I k)).sub
      hself_diff.hasDerivWithinAt).const_mul a |>.congr_deriv (by ring)
    have hae_x : ∀ᵐ x ∂Ppi, derivWithin (f_x x) I θ =
        a * (2 * ((M : ℝ)⁻¹ * ∑ k : Fin M, F' θ (φ k (x (idx k)))) - dself) := by
      filter_upwards [ae_all_iff.mpr fun k ↦ (measurePreserving_eval μs (idx
        k)).quasiMeasurePreserving.ae ((hφ k).quasiMeasurePreserving.ae hF_diff)] with x hx
      rw [derivWithin_eqOn_nhds hs_mem hθs (hf_x x), (hq (by simpa using (HasDerivWithinAt.fun_sum
        fun k _ ↦ (hx k θ hθs).mono_of_mem_nhdsWithin hs_mem).const_mul (M : ℝ)⁻¹)).derivWithin hu]
    have hF'_φ (k : Fin M) : Integrable (fun u ↦ F' θ (φ k u)) (μ : Measure _) :=
      (integrable_map_measure ((hφ k).map_eq.symm ▸ hF'_int.aestronglyMeasurable)
        (hφm k).aemeasurable).mp ((hφ k).map_eq.symm ▸ hF'_int)
    have hint_k (k : Fin M) : Integrable (fun x ↦ F' θ (φ k (x (idx k)))) Ppi :=
      integrable_comp_eval (μ := μs) (i := idx k) (hF'_φ k)
    have hmean_sum : ∫ x, (M : ℝ)⁻¹ * ∑ k : Fin M, F' θ (φ k (x (idx k))) ∂Ppi =
        ∫ u, F' θ u ∂(μ : Measure _) := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k,
        Finset.sum_congr rfl fun k _ ↦ (integral_comp_eval (μ := μs) (i := idx k)
          (hF'_φ k).aestronglyMeasurable).trans ((integral_map (hφm k).aemeasurable
          ((hφ k).map_eq.symm ▸ hF'_int.aestronglyMeasurable)).symm.trans
          (congrArg (∫ u, F' θ u ∂·) (hφ k).map_eq)),
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne M)), one_mul]
    rw [integral_congr_ae hae_x, derivWithin_eqOn_nhds hs_mem hθs hf_μ,
      (hq hcross_deriv).derivWithin hu, integral_const_mul, integral_sub
      (((integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).const_mul _).const_mul 2)
      (integrable_const dself), integral_const_mul, hmean_sum, integral_const, probReal_univ,
      one_smul]
  · simp only [derivWithin_zero_of_not_uniqueDiffWithinAt hu, integral_zero]

/-- Locally nonnegative `rawEnergyQuadForm` yields unbiased gradients for `energySq α`. -/
theorem energySq_unbiasedGradient_of_nonneg {n N : ℕ} [NeZero N] {α : ℝ} (hα : 0 ≤ α)
    {μ : ProbMeasure n} (hμ : HasRealMoment α μ) {ν : ℝ → ProbMeasure n}
    {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s) (hν : ∀ t ∈ s, HasRealMoment α (ν t))
    (hraw_emp : ∀ᵐ x ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))),
      ∀ t ∈ s, 0 ≤ rawEnergyQuadForm α (empiricalMeasureN x) (ν t))
    (hraw_μ : ∀ t ∈ s, 0 ≤ rawEnergyQuadForm α μ (ν t)) (hF_diff : ∀ᵐ u ∂(μ : Measure _),
      ∀ t ∈ s, HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (ν r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (μ : Measure _))
    (h_bound : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (μ : Measure _))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ) :
    ∫ x : Fin N → EuclidVec n, derivWithin (fun t ↦ energySq α (empiricalMeasureN x) (ν t)) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ energySq α μ (ν t)) I θ := by
  rw [integral_congr_ae (hraw_emp.mono fun x hx ↦ derivWithin_eqOn_nhds hs_mem hθs fun t ht ↦ by
      rw [energySq_def, max_eq_left (hx t ht)]), derivWithin_eqOn_nhds hs_mem hθs fun t ht ↦ by
      rw [energySq_def, max_eq_left (hraw_μ t ht)]]
  exact rawEnergyQuadForm_unbiasedGradient hα hμ hs_mem hs_conv hθs hν hF_diff hF'_meas h_bound
    hbound_int hself_diff

/-- Fiber-preserving estimators lift `energySq` unbiased gradients to `(fourierDiv (n + α)) ^ 2`. -/
theorem fourierSq_unbiasedGradient_of_emp {n N k : ℕ} {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2)
    (emp : (Fin N → EuclidVec n) → ProbMeasure n) {μ : ProbMeasure n}
    (hμ : HasRealMoment α μ) {ν : ℝ → ProbMeasure n} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hθs : θ ∈ s) (hν : ∀ t ∈ s, ν t ∈ energyMomentFiber n α μ)
    (hemp : ∀ᵐ x ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))),
      emp x ∈ energyMomentFiber n α μ)
    (hgrad : ∫ x : Fin N → EuclidVec n, derivWithin (fun t ↦ energySq α (emp x) (ν t)) I θ
        ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ energySq α μ (ν t)) I θ) :
    ∫ x : Fin N → EuclidVec n, derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + α)
        (emp x) (ν t)) ^ 2) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + α) μ (ν t)) ^ 2) I θ := by
  have hk_le_α : (k : ℝ) ≤ α := by
    linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hk_eq : Int.toNat (Int.floor (α / 2)) = k := floor_half_toNat_eq hk.le hk'
  have hμ_fib : μ ∈ energyMomentFiber n α μ :=
    mem_energyMomentFiber_iff.mpr
      ⟨hμ, hk_eq.symm ▸ EqualMomentsUpTo.refl k μ (hμ.mono (Nat.cast_nonneg k) hk_le_α)⟩
  have hd_rel {ρ : ProbMeasure n} (hρ : ρ ∈ energyMomentFiber n α μ) :=
    derivWithin_fourierSq_eq hk hk' hs_mem hθs hρ.1 (fun t ht ↦ (hν t ht).1)
      fun t ht ↦ fiber_eq_moments hk.le hk' hρ (hν t ht)
  rw [integral_congr_ae (hemp.mono fun _ hx ↦ hd_rel hx), integral_const_mul,
    hd_rel hμ_fib, hgrad]

/-- For `0 < α < 2`, `(fourierDiv (n + α)) ^ 2` has unbiased `empiricalMeasureN` gradients. -/
theorem fourierSq_unbiasedGradient_lt_two {n N : ℕ} [NeZero N] {α : ℝ} (h0 : 0 < α) (h2 : α < 2)
    {μ : ProbMeasure n} (hμ : HasRealMoment α μ) {ν : ℝ → ProbMeasure n}
    {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s)
    (hν : ∀ t ∈ s, HasRealMoment α (ν t))
    (hF_diff : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s,
      HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (ν r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (μ : Measure _))
    (h_bound : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (μ : Measure _))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ) :
    ∫ x : Fin N → EuclidVec n, derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + α)
        (empiricalMeasureN x) (ν t)) ^ 2) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + α) μ (ν t)) ^ 2) I θ := by
  have hk0 : 2 * ((0 : ℕ) : ℝ) < α := by norm_num; exact h0
  have hk2 : α < 2 * ((0 : ℕ) : ℝ) + 2 := by norm_num; exact h2
  have hk_eq : Int.toNat (Int.floor (α / 2)) = 0 := floor_half_toNat_eq hk0.le hk2
  have hfib {ρ : ProbMeasure n} (hρ : HasRealMoment α ρ) : ρ ∈ energyMomentFiber n α μ :=
    mem_energyMomentFiber_iff.mpr ⟨hρ, hk_eq.symm ▸ equalMomentsUpTo_zero ρ μ⟩
  exact fourierSq_unbiasedGradient_of_emp hk0 hk2 empiricalMeasureN hμ hs_mem hθs
    (fun t ht ↦ hfib (hν t ht))
    (ae_of_all _ fun x ↦ hfib (hasRealMoment_empiricalMeasureN α h0.le x))
    (energySq_unbiasedGradient_of_nonneg h0.le hμ hs_mem hs_conv hθs hν
      (ae_of_all _ fun x t ht ↦ rawEnergyQuadForm_nonneg_of_equalMomentsUpTo hk0 hk2
        (hasRealMoment_empiricalMeasureN α h0.le x) (hν t ht) (equalMomentsUpTo_zero _ _))
      (fun t ht ↦ rawEnergyQuadForm_nonneg_of_equalMomentsUpTo hk0 hk2 hμ (hν t ht)
        (equalMomentsUpTo_zero _ _))
      hF_diff hF'_meas h_bound hbound_int hself_diff)

/-- Antithetic `2N`-point empirical measure `(x₁,…,x_N,-x₁,…,-x_N)` with exact zero mean. -/
def antitheticEmpirical {N n : ℕ} [NeZero N] (x : Fin N → EuclidVec n) : ProbMeasure n :=
  empiricalMeasureN (Fin.append x (fun i ↦ -x i))

/-- Definitional unfolding of `antitheticEmpirical`. -/
theorem antitheticEmpirical_def {N n : ℕ} [NeZero N] (x : Fin N → EuclidVec n) :
    antitheticEmpirical x = empiricalMeasureN (Fin.append x (fun i ↦ -x i)) := by rfl

private lemma hasRealMoment_antitheticEmpirical {N n : ℕ} [NeZero N] (r : ℝ) (hr : 0 ≤ r)
    (x : Fin N → EuclidVec n) : HasRealMoment r (antitheticEmpirical x) :=
  let _ : NeZero (N + N) := ⟨by have := NeZero.ne N; omega⟩
  antitheticEmpirical_def x ▸ hasRealMoment_empiricalMeasureN r hr _

/-- Every antithetic empirical measure has zero first moment (`EqualMomentsUpTo 1` with `δ₀`). -/
theorem antitheticEmpirical_mean_zero {N n : ℕ} [NeZero N] (x : Fin N → EuclidVec n) :
    EqualMomentsUpTo 1 (antitheticEmpirical x) (probDirac 0) := by
  refine ⟨Nat.cast_one (R := ℝ) ▸ hasRealMoment_antitheticEmpirical 1 zero_le_one x,
    hasRealMoment_iff.mpr (probDirac_toMeasure 0 ▸ integrable_dirac eNorm_lt_top),
    fun m hm v ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · simp
  · rw [antitheticEmpirical_def, integral_empiricalMeasureN _ (by fun_prop), probDirac_toMeasure,
      integral_dirac, Fin.sum_univ_add]; simp only [Fin.prod_univ_one, Fin.append_left,
      Fin.append_right, inner_neg_left, Finset.sum_neg_distrib, add_neg_cancel, smul_zero,
      inner_zero_left]

private lemma equalMomentsUpTo_one_of_symm {n : ℕ} {μ : ProbMeasure n} (hμ : HasRealMoment 1 μ)
    (hμ_symm : (μ : Measure (EuclidVec n)).map (-·) = μ) :
    EqualMomentsUpTo 1 μ (probDirac 0) := by
  refine ⟨Nat.cast_one (R := ℝ) ▸ hμ,
    hasRealMoment_iff.mpr (probDirac_toMeasure 0 ▸ integrable_dirac eNorm_lt_top),
    fun m hm v ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · simp
  · have heq : ∫ y, ⟪y, v 0⟫ ∂(μ : Measure _) = -∫ y, ⟪y, v 0⟫ ∂(μ : Measure _) := by
      nth_rw 1 [← hμ_symm]; rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
      simp_rw [inner_neg_left, integral_neg]
    rw [probDirac_toMeasure, integral_dirac]
    simp [show ∫ y, ⟪y, v 0⟫ ∂(μ : Measure _) = 0 by linarith]

/-- Antithetic repair (`2 < α < 4`): `energySq α` unbiasedness for symmetric `μ`, centered `ν`. -/
theorem antitheticEmpirical_energySq_unbiasedGradient {n N : ℕ} [NeZero N] {α : ℝ} (h2 : 2 < α)
    (h4 : α < 4) {μ : ProbMeasure n} (hμ : HasRealMoment α μ)
    (hμ_symm : (μ : Measure (EuclidVec n)).map (-·) = μ) {ν : ℝ → ProbMeasure n}
    {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s) (hν : ∀ t ∈ s, HasRealMoment α (ν t))
    (hν_mean : ∀ t ∈ s, EqualMomentsUpTo 1 (ν t) (probDirac 0)) (hF_diff : ∀ᵐ u ∂(μ : Measure _),
      ∀ t ∈ s, HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (ν r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (μ : Measure _))
    (h_bound : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (μ : Measure _))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ) :
    ∫ x : Fin N → EuclidVec n, derivWithin (fun t ↦ energySq α (antitheticEmpirical x) (ν t)) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ energySq α μ (ν t)) I θ := by
  have hk1 : 2 * ((1 : ℕ) : ℝ) < α := by norm_num; exact h2
  have hk2 : α < 2 * ((1 : ℕ) : ℝ) + 2 := by norm_num; exact h4
  obtain ⟨hF'_int, hcross⟩ := hasDerivWithinAt_energyCrossIntegral_left (by linarith) hμ hs_mem
    hs_conv hθs hν hF_diff hF'_meas h_bound hbound_int
  let idx : Fin (N + N) → Fin N := fun k ↦ if h : (k : ℕ) < N then ⟨k, h⟩ else ⟨k - N, by omega⟩
  let φ : Fin (N + N) → EuclidVec n → EuclidVec n := fun k ↦ if (k : ℕ) < N then id else (-·)
  have : NeZero (N + N) := ⟨by have := NeZero.ne N; omega⟩
  refine integral_derivWithin_empQuad_eq (a := energySign α) (c := energyCrossIntegral α μ μ)
    hs_mem hθs hF_diff hF'_int hcross hself_diff idx φ
    (fun k ↦ by dsimp only [φ]; split_ifs; exacts [measurable_id, measurable_neg])
    (fun k ↦ by dsimp only [φ]; split_ifs; exacts [.id _, ⟨measurable_neg, hμ_symm⟩])
    (fun x ↦ energyCrossIntegral α (antitheticEmpirical x) (antitheticEmpirical x))
    (fun x t ↦ energySq α (antitheticEmpirical x) (ν t)) (fun t ↦ energySq α μ (ν t))
    (fun x t ht ↦ ?_) (fun t ht ↦ by rw [energySq_eq_rawEnergyQuadForm_of_equalMomentsUpTo hk1 hk2
      hμ (hν t ht) ((equalMomentsUpTo_one_of_symm (hμ.mono zero_le_one (by linarith))
        hμ_symm).trans (hν_mean t ht).symm),
      rawEnergyQuadForm_def])
  rw [energySq_eq_rawEnergyQuadForm_of_equalMomentsUpTo hk1 hk2
      (hasRealMoment_antitheticEmpirical α (by linarith) x) (hν t ht)
      ((antitheticEmpirical_mean_zero x).trans (hν_mean t ht).symm), rawEnergyQuadForm_def,
    antitheticEmpirical_def, energyCrossIntegral_empiricalMeasureN_left (by linarith) (hν t ht)]
  congr 5; refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [φ, idx]
  by_cases hk : (k : ℕ) < N
  · simp only [hk, ↓reduceIte, ↓reduceDIte, id_eq]
    conv_lhs => rw [show k = Fin.castAdd N ⟨k, hk⟩ from Fin.ext rfl, Fin.append_left]
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
    conv_lhs =>
      rw [show k = Fin.natAdd N ⟨k - N, by omega⟩ from
        Fin.ext (by rw [Fin.val_natAdd]; dsimp only; omega), Fin.append_right]

/-- Fourier version of `antitheticEmpirical_energySq_unbiasedGradient` (`2 < α < 4`). -/
theorem antitheticEmpirical_fourierSq_unbiasedGradient {n N : ℕ} [NeZero N] {α : ℝ} (h2 : 2 < α)
    (h4 : α < 4) {μ : ProbMeasure n} (hμ : HasRealMoment α μ)
    (hμ_symm : (μ : Measure (EuclidVec n)).map (-·) = μ) {ν : ℝ → ProbMeasure n}
    {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s) (hν : ∀ t ∈ s, HasRealMoment α (ν t))
    (hν_mean : ∀ t ∈ s, EqualMomentsUpTo 1 (ν t) (probDirac 0)) (hF_diff : ∀ᵐ u ∂(μ : Measure _),
      ∀ t ∈ s, HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (ν r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (μ : Measure _))
    (h_bound : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (μ : Measure _))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ) :
    ∫ x : Fin N → EuclidVec n, derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + α)
        (antitheticEmpirical x) (ν t)) ^ 2) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + α) μ (ν t)) ^ 2) I θ := by
  have hk1 : 2 * ((1 : ℕ) : ℝ) < α := by norm_num; exact h2
  have hk2 : α < 2 * ((1 : ℕ) : ℝ) + 2 := by norm_num; exact h4
  have hk_eq : Int.toNat (Int.floor (α / 2)) = 1 := floor_half_toNat_eq hk1.le hk2
  have hμ_mean : EqualMomentsUpTo 1 μ (probDirac 0) :=
    equalMomentsUpTo_one_of_symm (hμ.mono zero_le_one (by linarith)) hμ_symm
  have hν_fib : ∀ t ∈ s, ν t ∈ energyMomentFiber n α μ := fun t ht ↦
    mem_energyMomentFiber_iff.mpr ⟨hν t ht, hk_eq.symm ▸ (hν_mean t ht).trans hμ_mean.symm⟩
  have hemp : ∀ᵐ x ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))),
      antitheticEmpirical x ∈ energyMomentFiber n α μ :=
    ae_of_all _ fun x ↦ mem_energyMomentFiber_iff.mpr
      ⟨hasRealMoment_antitheticEmpirical α (by linarith) x,
        hk_eq.symm ▸ (antitheticEmpirical_mean_zero x).trans hμ_mean.symm⟩
  exact fourierSq_unbiasedGradient_of_emp hk1 hk2 antitheticEmpirical hμ hs_mem hθs hν_fib hemp
    (antitheticEmpirical_energySq_unbiasedGradient h2 h4 hμ hμ_symm hs_mem hs_conv hθs hν
      hν_mean hF_diff hF'_meas h_bound hbound_int hself_diff)

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

private abbrev witnessE0 (n : ℕ) [NeZero n] : EuclidVec n := EuclideanSpace.single 0 1

private abbrev witnessMu (n : ℕ) [NeZero n] : ProbMeasure n :=
  empiricalMeasureN ![-witnessE0 n, witnessE0 n]

private abbrev witnessNu (n : ℕ) [NeZero n] (t : ℝ) : ProbMeasure n :=
  empiricalMeasureN ![-(t • witnessE0 n), t • witnessE0 n]

private lemma witnessE0_norm {n : ℕ} [NeZero n] : ‖witnessE0 n‖ = 1 := by
  simp only [witnessE0, PiLp.norm_single, norm_one]

private lemma witness_energySign_three : energySign 3 = -1 := by
  rw [energySign_def, ite_eq_left_iff.mpr (by norm_num),
    show Int.floor ((3 : ℝ) / 2) = 1 from Int.floor_eq_iff.mpr (by norm_num), zpow_one]

private lemma witnessMu_ne_probDirac {n : ℕ} [NeZero n] (y : EuclidVec n) :
    witnessMu n ≠ probDirac y := by
  intro heq
  have hne : -witnessE0 n ≠ witnessE0 n := fun h ↦ by
    have h0 := congrArg (fun v : EuclidVec n ↦ v 0) h
    simp only [witnessE0, PiLp.neg_apply, PiLp.single_eq_same] at h0
    norm_num at h0
  have hmeas :=
    congrArg (fun ρ : ProbMeasure n ↦ (ρ : Measure (EuclidVec n)) {witnessE0 n}) heq
  rw [empiricalMeasureN_toMeasure, Fin.sum_univ_two, probDirac_toMeasure] at hmeas
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, smul_eq_mul, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply] at hmeas
  by_cases hy : y = witnessE0 n
  · rw [hy] at hmeas
    simp only [hne, ↓reduceIte, zero_add, mul_one] at hmeas
    norm_num [ENNReal.inv_eq_one] at hmeas
  · simp only [hne, hy, ↓reduceIte, zero_add, mul_one] at hmeas
    rw [ENNReal.inv_eq_zero] at hmeas
    exact ENNReal.natCast_ne_top 2 hmeas

private lemma witnessMu_map_neg {n : ℕ} [NeZero n] :
    (witnessMu n : Measure (EuclidVec n)).map (-·) = witnessMu n := by
  rw [empiricalMeasureN_toMeasure, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Measure.map_smul, Measure.map_add, Measure.map_dirac' measurable_neg,
    Measure.map_dirac' measurable_neg, neg_neg, add_comm] <;> fun_prop

private lemma witnessMu_ae_support {n : ℕ} [NeZero n] :
    ∀ᵐ u ∂(witnessMu n : Measure (EuclidVec n)), u = -witnessE0 n ∨ u = witnessE0 n := by
  rw [ae_iff, empiricalMeasureN_toMeasure, Fin.sum_univ_two, smul_apply, add_apply]
  simp

private lemma witnessNu_mean_zero {n : ℕ} [NeZero n] (t : ℝ) :
    EqualMomentsUpTo 1 (witnessNu n t) (probDirac 0) := by
  refine ⟨Nat.cast_one (R := ℝ) ▸ hasRealMoment_empiricalMeasureN 1 zero_le_one _,
    hasRealMoment_iff.mpr (probDirac_toMeasure 0 ▸ integrable_dirac eNorm_lt_top),
    fun m hm v ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · simp only [Fin.prod_univ_zero, integral_const, probReal_univ, one_smul]
  · rw [integral_empiricalMeasureN _ (by fun_prop), probDirac_toMeasure, integral_dirac]
    simp only [Fin.prod_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_neg_left, neg_add_cancel, smul_zero, inner_zero_left]

private lemma witness_cross_dirac_nu_of_pos {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α)
    {u : EuclidVec n} (hu : u = -witnessE0 n ∨ u = witnessE0 n) {t : ℝ} (ht : 1 ≤ t) :
    energyCrossIntegral α (probDirac u) (witnessNu n t) =
      (2 : ℝ)⁻¹ * ((t - 1) ^ α + (t + 1) ^ α) := by
  have he0 := witnessE0_norm (n := n)
  have hνm : HasRealMoment α (witnessNu n t) := hasRealMoment_empiricalMeasureN α hα.le _
  have hsm : StronglyMeasurable (fun y : EuclidVec n ↦ ‖u - y‖ ^ α) :=
    ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const
      α).stronglyMeasurable
  have hsum : ‖u + t • witnessE0 n‖ ^ α + ‖u - t • witnessE0 n‖ ^ α =
      (t - 1) ^ α + (t + 1) ^ α := by
    rcases hu with rfl | rfl
    · rw [show -witnessE0 n + t • witnessE0 n = (t - 1) • witnessE0 n by
          rw [sub_smul, one_smul]; abel,
        show -witnessE0 n - t • witnessE0 n = (-(t + 1)) • witnessE0 n by
          rw [neg_smul, add_smul, one_smul]; abel,
        norm_smul, norm_smul, he0, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg (by linarith)]
    · rw [show witnessE0 n + t • witnessE0 n = (t + 1) • witnessE0 n by
          rw [add_smul, one_smul]; abel,
        show witnessE0 n - t • witnessE0 n = (1 - t) • witnessE0 n by
          rw [sub_smul, one_smul],
        norm_smul, norm_smul, he0, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
        show -(1 - t) = t - 1 by ring]
      exact add_comm _ _
  rw [energyCrossIntegral_probDirac_left hα.le hνm u, integral_empiricalMeasureN _ hsm,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, sub_neg_eq_add]
  rw [hsum]
  norm_num

private lemma witness_cross_dirac_nu {n : ℕ} [NeZero n] {u : EuclidVec n}
    (hu : u = -witnessE0 n ∨ u = witnessE0 n) {t : ℝ} (ht : 1 ≤ t) :
    energyCrossIntegral 3 (probDirac u) (witnessNu n t) = t ^ 3 + 3 * t := by
  have hrpow (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [witness_cross_dirac_nu_of_pos (by norm_num) hu ht, hrpow, hrpow]
  ring

private lemma witness_cross_dirac_nu_one {n : ℕ} [NeZero n] {u : EuclidVec n}
    (hu : u = -witnessE0 n ∨ u = witnessE0 n) {t : ℝ} (ht : 1 ≤ t) :
    energyCrossIntegral 1 (probDirac u) (witnessNu n t) = t := by
  rw [witness_cross_dirac_nu_of_pos zero_lt_one hu ht, Real.rpow_one, Real.rpow_one]
  ring

private lemma witness_cross_nu_self_of_pos {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) :
    energyCrossIntegral α (witnessNu n t) (witnessNu n t) = (2 : ℝ)⁻¹ * (2 * t) ^ α := by
  have he0 := witnessE0_norm (n := n)
  rw [energyCrossIntegral_empiricalMeasureN hα]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero,
    Real.zero_rpow hα.ne', zero_add, add_zero]
  rw [show -(t • witnessE0 n) - t • witnessE0 n = (-(2 * t)) • witnessE0 n by module,
    show t • witnessE0 n - -(t • witnessE0 n) = (2 * t) • witnessE0 n by module,
    norm_smul, norm_smul, he0, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (by linarith)]
  norm_num; ring

private lemma witness_cross_nu_self {n : ℕ} [NeZero n] {t : ℝ} (ht : 0 ≤ t) :
    energyCrossIntegral 3 (witnessNu n t) (witnessNu n t) = 4 * t ^ 3 := by
  have hrpow (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [witness_cross_nu_self_of_pos (by norm_num) ht, hrpow]
  ring

private lemma witness_cross_nu_self_one {n : ℕ} [NeZero n] {t : ℝ} (ht : 0 ≤ t) :
    energyCrossIntegral 1 (witnessNu n t) (witnessNu n t) = t := by
  rw [witness_cross_nu_self_of_pos zero_lt_one ht, Real.rpow_one]
  ring

private lemma witness_cross_mu_self {n : ℕ} [NeZero n] :
    energyCrossIntegral 3 (witnessMu n) (witnessMu n) = 4 := by
  have h1 : witnessMu n = witnessNu n 1 := by simp only [witnessMu, witnessNu, one_smul]
  rw [h1, witness_cross_nu_self zero_le_one]
  norm_num

private lemma witness_cross_mu_self_one {n : ℕ} [NeZero n] :
    energyCrossIntegral 1 (witnessMu n) (witnessMu n) = 1 := by
  have h1 : witnessMu n = witnessNu n 1 := by simp only [witnessMu, witnessNu, one_smul]
  rw [h1, witness_cross_nu_self_one zero_le_one]

private lemma witness_raw_mu_nu {n : ℕ} [NeZero n] {t : ℝ} (ht : 1 ≤ t) :
    rawEnergyQuadForm 3 (witnessMu n) (witnessNu n t) = 2 * t ^ 3 - 6 * t + 4 := by
  have hcross : energyCrossIntegral 3 (witnessMu n) (witnessNu n t) = t ^ 3 + 3 * t := by
    rw [energyCrossIntegral_empiricalMeasureN_left (by norm_num)
      (hasRealMoment_empiricalMeasureN 3 (by norm_num) _), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [witness_cross_dirac_nu (Or.inl rfl) ht, witness_cross_dirac_nu (Or.inr rfl) ht]
    ring
  rw [rawEnergyQuadForm_def, witness_energySign_three, hcross, witness_cross_mu_self,
    witness_cross_nu_self (by linarith)]
  ring

private lemma witness_raw_mu_nu_one {n : ℕ} [NeZero n] {t : ℝ} (ht : 1 ≤ t) :
    rawEnergyQuadForm 1 (witnessMu n) (witnessNu n t) = t - 1 := by
  have hcross : energyCrossIntegral 1 (witnessMu n) (witnessNu n t) = t := by
    rw [energyCrossIntegral_empiricalMeasureN_left zero_le_one
      (hasRealMoment_empiricalMeasureN 1 zero_le_one _), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [witness_cross_dirac_nu_one (Or.inl rfl) ht, witness_cross_dirac_nu_one (Or.inr rfl) ht]
    ring
  rw [rawEnergyQuadForm_def, energySign_one, one_mul, hcross, witness_cross_mu_self_one,
    witness_cross_nu_self_one (by linarith)]
  ring

private lemma witness_energySq_mu_nu {n : ℕ} [NeZero n] {t : ℝ} (ht : 1 ≤ t) :
    energySq 3 (witnessMu n) (witnessNu n t) = 2 * t ^ 3 - 6 * t + 4 := by
  have hnn : 0 ≤ rawEnergyQuadForm 3 (witnessMu n) (witnessNu n t) := by
    rw [witness_raw_mu_nu ht, show 2 * t ^ 3 - 6 * t + 4 = 2 * (t - 1) ^ 2 * (t + 2) by ring]
    have ht2 : 0 ≤ t + 2 := by linarith
    positivity
  rw [energySq_def, max_eq_left hnn, witness_raw_mu_nu ht]

private lemma witness_energySq_mu_nu_one {n : ℕ} [NeZero n] {t : ℝ} (ht : 1 ≤ t) :
    energySq 1 (witnessMu n) (witnessNu n t) = t - 1 := by
  have hnn : 0 ≤ rawEnergyQuadForm 1 (witnessMu n) (witnessNu n t) :=
    rawEnergyQuadForm_nonneg_of_equalMomentsUpTo (k := 0) (by norm_num) (by norm_num)
      (hasRealMoment_empiricalMeasureN 1 zero_le_one _)
      (hasRealMoment_empiricalMeasureN 1 zero_le_one _) (equalMomentsUpTo_zero _ _)
  rw [energySq_def, max_eq_left hnn, witness_raw_mu_nu_one ht]

private lemma witness_hF_diff {n : ℕ} [NeZero n] :
    ∀ᵐ u ∂(witnessMu n : Measure (EuclidVec n)), ∀ t ∈ Set.Ioo (9 : ℝ) 11,
      HasDerivWithinAt (fun r ↦ energyCrossIntegral 3 (probDirac u) (witnessNu n r))
        (3 * t ^ 2 + 3) (Set.Ioo (9 : ℝ) 11) t := by
  filter_upwards [witnessMu_ae_support] with u hu t ht
  have heq : Set.EqOn (fun r ↦ energyCrossIntegral 3 (probDirac u) (witnessNu n r))
      (fun r ↦ r ^ 3 + 3 * r) (Set.Ioo (9 : ℝ) 11) := fun r hr ↦
    witness_cross_dirac_nu hu (by linarith [hr.1])
  have hd : HasDerivWithinAt (fun r : ℝ ↦ r ^ 3 + 3 * r) (3 * t ^ 2 + 3)
      (Set.Ioo (9 : ℝ) 11) t := by
    have h1 := ((hasDerivAt_id t).pow 3).add ((hasDerivAt_id t).const_mul 3)
    exact (h1.congr_deriv (by simp)).hasDerivWithinAt
  exact hd.congr heq (heq ht)

private lemma witness_hF_diff_one {n : ℕ} [NeZero n] :
    ∀ᵐ u ∂(witnessMu n : Measure (EuclidVec n)), ∀ t ∈ Set.Ioo (9 : ℝ) 11,
      HasDerivWithinAt (fun r ↦ energyCrossIntegral 1 (probDirac u) (witnessNu n r))
        1 (Set.Ioo (9 : ℝ) 11) t := by
  filter_upwards [witnessMu_ae_support] with u hu t ht
  have heq : Set.EqOn (fun r ↦ energyCrossIntegral 1 (probDirac u) (witnessNu n r))
      (fun r ↦ r) (Set.Ioo (9 : ℝ) 11) := fun r hr ↦
    witness_cross_dirac_nu_one hu (by linarith [hr.1])
  exact (hasDerivAt_id t).hasDerivWithinAt.congr heq (heq ht)

private lemma witness_hself_diff {n : ℕ} [NeZero n] :
    DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral 3 (witnessNu n t) (witnessNu n t))
      (Set.Ioo (9 : ℝ) 11) 10 := by
  have heq : Set.EqOn (fun t ↦ energyCrossIntegral 3 (witnessNu n t) (witnessNu n t))
      (fun t ↦ 4 * t ^ 3) (Set.Ioo (9 : ℝ) 11) := fun t ht ↦
    witness_cross_nu_self (by linarith [ht.1])
  have hd : DifferentiableWithinAt ℝ (fun t : ℝ ↦ 4 * t ^ 3) (Set.Ioo (9 : ℝ) 11) 10 :=
    ((((hasDerivAt_id (10 : ℝ)).pow 3).const_mul 4).differentiableAt).differentiableWithinAt
  exact hd.congr heq (heq (by norm_num))

private lemma witness_hself_diff_one {n : ℕ} [NeZero n] :
    DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral 1 (witnessNu n t) (witnessNu n t))
      (Set.Ioo (9 : ℝ) 11) 10 := by
  have heq : Set.EqOn (fun t ↦ energyCrossIntegral 1 (witnessNu n t) (witnessNu n t))
      (fun t ↦ t) (Set.Ioo (9 : ℝ) 11) := fun t ht ↦
    witness_cross_nu_self_one (by linarith [ht.1])
  exact (hasDerivAt_id (10 : ℝ)).differentiableAt.differentiableWithinAt.congr heq
    (heq (by norm_num))

private lemma witness_deriv_energySq {n : ℕ} [NeZero n] :
    derivWithin (fun t ↦ energySq 3 (witnessMu n) (witnessNu n t)) (Set.Ioo (9 : ℝ) 11) 10 =
      594 := by
  have heq : Set.EqOn (fun t ↦ energySq 3 (witnessMu n) (witnessNu n t))
      (fun t ↦ 2 * t ^ 3 - 6 * t + 4) (Set.Ioo (9 : ℝ) 11) := fun t ht ↦
    witness_energySq_mu_nu (by linarith [ht.1])
  have hd : HasDerivWithinAt (fun t : ℝ ↦ 2 * t ^ 3 - 6 * t + 4) 594
      (Set.Ioo (9 : ℝ) 11) 10 := by
    have h0 := ((((hasDerivAt_id (10 : ℝ)).pow 3).const_mul 2).sub
      ((hasDerivAt_id (10 : ℝ)).const_mul 6)).add_const 4
    exact (h0.congr_deriv (by norm_num)).hasDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ (Set.Ioo (9 : ℝ) 11) 10 :=
    isOpen_Ioo.uniqueDiffOn 10 (by norm_num)
  exact (hd.congr heq (heq (by norm_num))).derivWithin hu

private lemma witness_deriv_energySq_one {n : ℕ} [NeZero n] :
    derivWithin (fun t ↦ energySq 1 (witnessMu n) (witnessNu n t)) (Set.Ioo (9 : ℝ) 11) 10 =
      1 := by
  have heq : Set.EqOn (fun t ↦ energySq 1 (witnessMu n) (witnessNu n t))
      (fun t ↦ t - 1) (Set.Ioo (9 : ℝ) 11) := fun t ht ↦
    witness_energySq_mu_nu_one (by linarith [ht.1])
  have hd : HasDerivWithinAt (fun t : ℝ ↦ t - 1) 1 (Set.Ioo (9 : ℝ) 11) 10 :=
    ((hasDerivAt_id (10 : ℝ)).sub_const 1).hasDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ (Set.Ioo (9 : ℝ) 11) 10 :=
    isOpen_Ioo.uniqueDiffOn 10 (by norm_num)
  exact (hd.congr heq (heq (by norm_num))).derivWithin hu

private lemma witness_hF_bound {n : ℕ} [NeZero n] :
    ∀ᵐ _ ∂(witnessMu n : Measure (EuclidVec n)), ∀ t ∈ Set.Ioo (9 : ℝ) 11,
      ‖(3 * t ^ 2 + 3 : ℝ)‖ ≤ 3 * (11 : ℝ) ^ 2 + 3 :=
  ae_of_all _ fun _ t ht ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [ht.1, ht.2]

private lemma witness_fourierDiv_pos {n k : ℕ} [NeZero n] {α : ℝ} (hk : 2 * (k : ℝ) < α)
    (hk' : α < 2 * (k : ℝ) + 2) (heq : EqualMomentsUpTo k (witnessMu n) (witnessNu n 10))
    (hpos : 0 < energyDiv α (witnessMu n) (witnessNu n 10)) :
    0 < fourierDiv ((n : ℝ) + α) (witnessMu n) (witnessNu n 10) := by
  have hα0 : 0 ≤ α := (lt_of_le_of_lt (by positivity) hk).le
  have hef := higherEnergyFourier_eq hk hk' (hasRealMoment_empiricalMeasureN α hα0 _)
    (hasRealMoment_empiricalMeasureN α hα0 _) heq
  refine lt_of_le_of_ne' (fourierDiv_nonneg _ _ _) fun h0 ↦ ?_
  rw [h0, mul_zero] at hef
  linarith

/-- Non-degenerate `α = 3`, `N = 2` witness for `energySq_unbiasedGradient_of_nonneg`. -/
theorem exists_nondegenerate_energySq_unbiasedGradient_of_nonneg_witness {n : ℕ} [NeZero n] :
    let e0 : EuclidVec n := EuclideanSpace.single 0 1
    let μ : ProbMeasure n := empiricalMeasureN ![-e0, e0]
    let ν : ℝ → ProbMeasure n := fun t ↦ empiricalMeasureN ![-(t • e0), t • e0]
    let I : Set ℝ := Set.Ioo (9 : ℝ) 11
    ∫ x : Fin 2 → EuclidVec n,
        derivWithin (fun t ↦ energySq 3 (empiricalMeasureN x) (ν t)) I 10
      ∂(Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ energySq 3 μ (ν t)) I 10 ∧
      derivWithin (fun t ↦ energySq 3 μ (ν t)) I 10 = 594 ∧
      0 < energyDiv 3 μ (ν 10) ∧
      ∀ y : EuclidVec n, μ ≠ probDirac y := by
  dsimp only
  have hsupp_pi : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 ↦ (witnessMu n : Measure (EuclidVec n))),
      ∀ i : Fin 2, x i = -witnessE0 n ∨ x i = witnessE0 n :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin 2 ↦ (witnessMu n : Measure (EuclidVec n)))
        i).quasiMeasurePreserving.ae witnessMu_ae_support
  have hraw_emp : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 ↦ (witnessMu n : Measure (EuclidVec n))),
      ∀ t ∈ Set.Ioo (9 : ℝ) 11, 0 ≤ rawEnergyQuadForm 3 (empiricalMeasureN x) (witnessNu n t) := by
    filter_upwards [hsupp_pi] with x hx t ht
    have hcross_x :
        energyCrossIntegral 3 (empiricalMeasureN x) (witnessNu n t) = t ^ 3 + 3 * t := by
      rw [energyCrossIntegral_empiricalMeasureN_left (by norm_num)
        (hasRealMoment_empiricalMeasureN 3 (by norm_num) _), Fin.sum_univ_two,
        witness_cross_dirac_nu (hx 0) (by linarith [ht.1]),
        witness_cross_dirac_nu (hx 1) (by linarith [ht.1])]
      ring
    have hself_x :
        0 ≤ energyCrossIntegral 3 (empiricalMeasureN x) (empiricalMeasureN x) := by
      rw [energyCrossIntegral_def]
      exact integral_nonneg fun p ↦ Real.rpow_nonneg (norm_nonneg _) 3
    have hlow : 0 ≤ 2 * t ^ 3 - 6 * t := by
      have ht0 : 0 < t := by linarith [ht.1]
      have ht2 : 3 < t ^ 2 := by nlinarith [ht.1]
      nlinarith
    rw [rawEnergyQuadForm_def, witness_energySign_three, hcross_x,
      witness_cross_nu_self (by linarith [ht.1])]
    linarith
  have hraw_μ : ∀ t ∈ Set.Ioo (9 : ℝ) 11,
      0 ≤ rawEnergyQuadForm 3 (witnessMu n) (witnessNu n t) := fun t ht ↦ by
    rw [witness_raw_mu_nu (by linarith [ht.1]),
      show 2 * t ^ 3 - 6 * t + 4 = 2 * (t - 1) ^ 2 * (t + 2) by ring]
    have ht2 : 0 ≤ t + 2 := by linarith [ht.1]
    positivity
  have hub := energySq_unbiasedGradient_of_nonneg (n := n) (N := 2) (α := 3) (by norm_num)
    (hasRealMoment_empiricalMeasureN 3 (by norm_num) _) (ν := witnessNu n)
    (F' := fun t _ ↦ 3 * t ^ 2 + 3) (bound := fun _ ↦ 3 * (11 : ℝ) ^ 2 + 3)
    (I := Set.Ioo (9 : ℝ) 11) (s := Set.Ioo (9 : ℝ) 11) (θ := 10) self_mem_nhdsWithin
    (convex_Ioo 9 11) (by norm_num) (fun t _ ↦ hasRealMoment_empiricalMeasureN 3 (by norm_num) _)
    hraw_emp hraw_μ witness_hF_diff aestronglyMeasurable_const witness_hF_bound
    (integrable_const _) witness_hself_diff
  have hpos_e : 0 < energyDiv 3 (witnessMu n) (witnessNu n 10) := by
    rw [energyDiv_def, witness_energySq_mu_nu (by norm_num)]
    exact Real.sqrt_pos.mpr (by norm_num)
  exact ⟨hub, witness_deriv_energySq, hpos_e, witnessMu_ne_probDirac⟩

/-- Non-degenerate `α = 1`, `N = 2` witness for `fourierSq_unbiasedGradient_lt_two`. -/
theorem exists_nondegenerate_fourierSq_lt_two_witness {n : ℕ} [NeZero n] :
    let e0 : EuclidVec n := EuclideanSpace.single 0 1
    let μ : ProbMeasure n := empiricalMeasureN ![-e0, e0]
    let ν : ℝ → ProbMeasure n := fun t ↦ empiricalMeasureN ![-(t • e0), t • e0]
    ∫ x : Fin 2 → EuclidVec n, derivWithin (fun t ↦
          (fourierDiv ((n : ℝ) + 1) (empiricalMeasureN x) (ν t)) ^ 2) (Set.Ioo (9 : ℝ) 11) 10
      ∂(Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + 1) μ (ν t)) ^ 2) (Set.Ioo (9 : ℝ) 11) 10 ∧
      derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + 1) μ (ν t)) ^ 2) (Set.Ioo (9 : ℝ) 11) 10 =
        energyFourierConst n 1 ∧
      0 < energyDiv 1 μ (ν 10) ∧
      0 < fourierDiv ((n : ℝ) + 1) μ (ν 10) ∧
      ∀ y : EuclidVec n, μ ≠ probDirac y := by
  dsimp only
  have hμm : HasRealMoment 1 (witnessMu n) := hasRealMoment_empiricalMeasureN 1 zero_le_one _
  have hνm : ∀ t : ℝ, HasRealMoment 1 (witnessNu n t) := fun t ↦
    hasRealMoment_empiricalMeasureN 1 zero_le_one _
  have hub_f := fourierSq_unbiasedGradient_lt_two (n := n) (N := 2) (α := 1)
    zero_lt_one one_lt_two hμm (ν := witnessNu n) (F' := fun _ _ ↦ 1) (bound := fun _ ↦ 1)
    (I := Set.Ioo (9 : ℝ) 11) (s := Set.Ioo (9 : ℝ) 11) (θ := 10) self_mem_nhdsWithin
    (convex_Ioo 9 11) (by norm_num) (fun t _ ↦ hνm t) witness_hF_diff_one
    aestronglyMeasurable_const (ae_of_all _ fun _ _ _ ↦ by norm_num) (integrable_const _)
    witness_hself_diff_one
  have hderiv_f :
      derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + 1) (witnessMu n) (witnessNu n t)) ^ 2)
        (Set.Ioo (9 : ℝ) 11) 10 = energyFourierConst n 1 := by
    rw [derivWithin_fourierSq_eq (k := 0) (by norm_num) (by norm_num) self_mem_nhdsWithin
        (by norm_num) hμm (fun t _ ↦ hνm t)
        (fun t _ ↦ equalMomentsUpTo_zero (witnessMu n) (witnessNu n t)),
      witness_deriv_energySq_one, mul_one]
  have hpos_e : 0 < energyDiv 1 (witnessMu n) (witnessNu n 10) := by
    rw [energyDiv_def, witness_energySq_mu_nu_one (by norm_num)]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hpos_f := witness_fourierDiv_pos (k := 0) (by norm_num) (by norm_num)
    (equalMomentsUpTo_zero _ _) hpos_e
  exact ⟨hub_f, hderiv_f, hpos_e, hpos_f, witnessMu_ne_probDirac⟩

/-- Unconditional non-degenerate `α = 3`, `N = 2` witness for the antithetic empirical repairs. -/
theorem exists_nondegenerate_antitheticEmpirical_witness {n : ℕ} [NeZero n] :
    let e0 : EuclidVec n := EuclideanSpace.single 0 1
    let μ : ProbMeasure n := empiricalMeasureN ![-e0, e0]
    let ν : ℝ → ProbMeasure n := fun t ↦ empiricalMeasureN ![-(t • e0), t • e0]
    let I : Set ℝ := Set.Ioo (9 : ℝ) 11
    ∫ x : Fin 2 → EuclidVec n,
        derivWithin (fun t ↦ energySq 3 (antitheticEmpirical x) (ν t)) I 10
      ∂(Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ energySq 3 μ (ν t)) I 10 ∧
      ∫ x : Fin 2 → EuclidVec n,
          derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + 3) (antitheticEmpirical x) (ν t)) ^ 2)
            I 10
        ∂(Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec n))) =
        derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + 3) μ (ν t)) ^ 2) I 10 ∧
      derivWithin (fun t ↦ energySq 3 μ (ν t)) I 10 = 594 ∧
      derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + 3) μ (ν t)) ^ 2) I 10 =
        energyFourierConst n 3 * 594 ∧
      0 < energyDiv 3 μ (ν 10) ∧
      0 < fourierDiv ((n : ℝ) + 3) μ (ν 10) ∧
      ∀ y : EuclidVec n, μ ≠ probDirac y := by
  dsimp only
  have hμm : HasRealMoment 3 (witnessMu n) := hasRealMoment_empiricalMeasureN 3 (by norm_num) _
  have hνm : ∀ t : ℝ, HasRealMoment 3 (witnessNu n t) := fun t ↦
    hasRealMoment_empiricalMeasureN 3 (by norm_num) _
  have hμ_mean : EqualMomentsUpTo 1 (witnessMu n) (probDirac 0) := by
    have h1 : witnessMu n = witnessNu n 1 := by simp only [witnessMu, witnessNu, one_smul]
    rw [h1]
    exact witnessNu_mean_zero 1
  have hub_e := antitheticEmpirical_energySq_unbiasedGradient (n := n) (N := 2) (α := 3)
    (by norm_num) (by norm_num) hμm witnessMu_map_neg (ν := witnessNu n)
    (F' := fun t _ ↦ 3 * t ^ 2 + 3) (bound := fun _ ↦ 3 * (11 : ℝ) ^ 2 + 3)
    (I := Set.Ioo (9 : ℝ) 11) (s := Set.Ioo (9 : ℝ) 11) (θ := 10) self_mem_nhdsWithin
    (convex_Ioo 9 11) (by norm_num) (fun t _ ↦ hνm t) (fun t _ ↦ witnessNu_mean_zero t)
    witness_hF_diff aestronglyMeasurable_const witness_hF_bound (integrable_const _)
    witness_hself_diff
  have hub_f := antitheticEmpirical_fourierSq_unbiasedGradient (n := n) (N := 2) (α := 3)
    (by norm_num) (by norm_num) hμm witnessMu_map_neg (ν := witnessNu n)
    (F' := fun t _ ↦ 3 * t ^ 2 + 3) (bound := fun _ ↦ 3 * (11 : ℝ) ^ 2 + 3)
    (I := Set.Ioo (9 : ℝ) 11) (s := Set.Ioo (9 : ℝ) 11) (θ := 10) self_mem_nhdsWithin
    (convex_Ioo 9 11) (by norm_num) (fun t _ ↦ hνm t) (fun t _ ↦ witnessNu_mean_zero t)
    witness_hF_diff aestronglyMeasurable_const witness_hF_bound (integrable_const _)
    witness_hself_diff
  have hderiv_f :
      derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + 3) (witnessMu n) (witnessNu n t)) ^ 2)
        (Set.Ioo (9 : ℝ) 11) 10 = energyFourierConst n 3 * 594 := by
    rw [derivWithin_fourierSq_eq (k := 1) (by norm_num) (by norm_num) self_mem_nhdsWithin
      (by norm_num) hμm (fun t _ ↦ hνm t)
      (fun t _ ↦ hμ_mean.trans (witnessNu_mean_zero t).symm), witness_deriv_energySq]
  have hpos_e : 0 < energyDiv 3 (witnessMu n) (witnessNu n 10) := by
    rw [energyDiv_def, witness_energySq_mu_nu (by norm_num)]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hpos_f := witness_fourierDiv_pos (k := 1) (by norm_num) (by norm_num)
    (hμ_mean.trans (witnessNu_mean_zero 10).symm) hpos_e
  exact ⟨hub_e, hub_f, witness_deriv_energySq, hderiv_f, hpos_e, hpos_f, witnessMu_ne_probDirac⟩

end Witnesses

end Papers.arxiv_2507_11387
