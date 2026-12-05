module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Melchor Hernandez, Davide
   Pastorello, Giacomo De Palma, "Mean-field limit from general mixtures of experts to quantum
   neural networks", arXiv:2501.14660v1, https://arxiv.org/abs/2501.14660, DOI:
   https://doi.org/10.1007/s11005-026-02065-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14660.MixtureOfExperts
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mixture-of-Experts Rescaled Gradient Flow and Mean-Field Drift Lipschitz Regularity

This module establishes the equivalence between the rescaled `N`-particle torus gradient flow of
the empirical mean-squared-error objective and the interacting particle system driven by the
mean-field vector field `moeDrift`, proves the `ℓ¹` Lipschitz estimates for torus-lifted single
experts and their parameter gradients under `ExpertRegularity`, and proves the global `(ℓ¹, W₂)`
Lipschitz continuity of `moeDrift` for `arXiv:2501.14660v1`. All results in this module are
proved under standard Lean axioms.

## Source correspondence

* Section 3 (`gradform1`, `gradeq3`, `gradeq4`, `ourfield`, `gradeq5`):
  `empiricalLossGrad`, `ExpertRegularity.coordPartial_empiricalLoss_lift`,
  `ExpertRegularity.neg_mul_empiricalLossGrad_eq_sum`,
  `ExpertRegularity.neg_mul_empiricalLossGrad_eq_moeDrift`,
  `ExpertRegularity.isParticleSystemStrongSolution_moeDrift_iff_gradFlow`.
* Section 3, Proposition 3.1 (`prop:general`, `okaylipst1`, `okaylipst2`):
  `ExpertRegularity.norm_torusExpertGrad_sub_le`, `ExpertRegularity.abs_torusExpert_sub_le`,
  `ExpertRegularity.lipschitzWith_torusExpert`, `ExpertRegularity.lipschitzWith_torusExpertGrad`.
* Section 3, Theorem 3.1 (`thm:fieldlip`):
  `moeDriftLipschitzConst`, `ExpertRegularity.norm_moeDrift_sub_left_le`,
  `ExpertRegularity.norm_moeDrift_sub_right_le_wassersteinDist_one`,
  `ExpertRegularity.norm_moeDrift_sub_right_le`, `ExpertRegularity.norm_moeDrift_sub_le`,
  `ExpertRegularity.isGloballyLipschitzDrift_moeDrift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14660

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped ENNReal NNReal

/-! ### Rescaled gradient flow of the empirical quadratic loss -/

/-- Directional torus gradient of the empirical quadratic loss `empiricalLoss f data` with respect
to the `i`-th particle parameter on the `d`-dimensional `ℓ¹` torus. -/
noncomputable def empiricalLossGrad {d N n : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (data : Fin n → X × ℝ) (Θ : Fin N → Torus d) (i : Fin N) :
    TangentL1 d :=
  WithLp.toLp 1 fun k ↦ deriv (fun r : ℝ ↦ empiricalLoss f data
    (Function.update Θ i (Θ i + toTorus d (r • WithLp.toLp 1 (Pi.single k 1))))) 0

theorem empiricalLossGrad_def {d N n : ℕ} {X : Type*} :
    (@empiricalLossGrad d N n X) = fun f data Θ i ↦
      WithLp.toLp 1 fun k ↦ deriv (fun r : ℝ ↦ empiricalLoss f data
        (Function.update Θ i (Θ i + toTorus d (r • WithLp.toLp 1 (Pi.single k 1))))) 0 := by rfl

@[simp]
theorem empiricalLossGrad_apply {d N n : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (data : Fin n → X × ℝ)
    (Θ : Fin N → Torus d) (i : Fin N) (k : Fin d) :
    empiricalLossGrad f data Θ i k = deriv (fun r : ℝ ↦ empiricalLoss f data
      (Function.update Θ i (Θ i + toTorus d (r • WithLp.toLp 1 (Pi.single k 1))))) 0 := by rfl

private theorem ofLp_add_smul_single_eq_update {d : ℕ} (v : TangentL1 d) (k : Fin d) (r : ℝ) :
    (↑(v + (r • WithLp.toLp 1 (Pi.single k (1 : ℝ) : Fin d → ℝ) : TangentL1 d)) : Fin d → ℝ) =
      Function.update (↑v : Fin d → ℝ) k (v k + r) := by
  ext j; by_cases hjk : j = k <;> simp [hjk]

/-- Directional derivative of `torusExpert` along the `k`-th coordinate axis on `Torus d` at zero
displacement. -/
theorem ExpertRegularity.hasDerivAt_torusExpert_shift {d : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (θ : Torus d) (k : Fin d) (x : X) :
    HasDerivAt
      (fun r : ℝ ↦ torusExpert f (θ + toTorus d (r • WithLp.toLp 1 (Pi.single k 1))) x)
      (torusExpertGrad f θ x k) 0 := by
  let v : TangentL1 d := liftMinNorm θ
  have hv : toTorus d v = θ := toTorus_liftMinNorm θ
  have hfun : (fun r : ℝ ↦ torusExpert f (θ + toTorus d (r • WithLp.toLp 1 (Pi.single k 1))) x) =
      fun r : ℝ ↦ f (Function.update (↑v : Fin d → ℝ) k (v k + r)) x := by
    ext r; rw [← hv, ← map_add, torusExpert_toTorus (hf.periodic_theta x),
      ofLp_add_smul_single_eq_update]
  rw [hfun, ← hv, torusExpertGrad_toTorus_apply (hf.periodic_theta x)]
  have hbase : HasDerivAt (fun s : ℝ ↦ f (Function.update (↑v : Fin d → ℝ) k s) x)
      (coordPartial (fun z ↦ f z x) k v) ((fun r : ℝ ↦ v k + r) 0) := by
    dsimp only; rw [add_zero, coordPartial_apply]
    exact (hf.differentiable_coord x k v).hasDerivAt
  exact (hbase.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (v k))).congr_deriv (mul_one _)

/-- Directional derivative of `moeOutput` when varying the `i`-th particle along the `k`-th
coordinate axis on `Torus d`. -/
theorem ExpertRegularity.hasDerivAt_moeOutput_shift {d N : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (Θ : Fin N → Torus d) (i : Fin N) (k : Fin d) (x : X) :
    HasDerivAt (fun r : ℝ ↦ moeOutput f
      (Function.update Θ i (Θ i + toTorus d (r • WithLp.toLp 1 (Pi.single k 1)))) x)
      ((N : ℝ)⁻¹ * torusExpertGrad f (Θ i) x k) 0 := by
  simp only [moeOutput_apply]
  have hterms : ∀ m ∈ (Finset.univ : Finset (Fin N)), HasDerivAt
      (fun r : ℝ ↦ torusExpert f
        (Function.update Θ i (Θ i + toTorus d (r • WithLp.toLp 1 (Pi.single k 1))) m) x)
      (if m = i then torusExpertGrad f (Θ i) x k else 0) 0 := fun m _ ↦ by
    by_cases hmi : m = i
    · subst hmi; simp only [Function.update_self, ↓reduceIte]
      exact hf.hasDerivAt_torusExpert_shift (Θ m) k x
    · simp only [Function.update_of_ne hmi, hmi, ↓reduceIte]
      exact hasDerivAt_const 0 (torusExpert f (Θ m) x)
  have hsum := HasDerivAt.fun_sum hterms
  rw [Finset.sum_ite_eq' Finset.univ i] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  exact hsum.const_mul (N : ℝ)⁻¹

/-- Directional derivative of `empiricalLoss` when varying the `i`-th particle along the `k`-th
coordinate axis on `Torus d`. -/
theorem ExpertRegularity.hasDerivAt_empiricalLoss_shift {d N n : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (Θ : Fin N → Torus d) (i : Fin N) (k : Fin d) :
    HasDerivAt (fun r : ℝ ↦ empiricalLoss f data
      (Function.update Θ i (Θ i + toTorus d (r • WithLp.toLp 1 (Pi.single k 1)))))
      ((N : ℝ)⁻¹ * ∑ j : Fin n,
        (moeOutput f Θ (data j).1 - (data j).2) * torusExpertGrad f (Θ i) (data j).1 k) 0 := by
  simp only [empiricalLoss_apply]
  have h0 : Function.update Θ i
      (Θ i + toTorus d ((0 : ℝ) • WithLp.toLp 1 (Pi.single k 1))) = Θ := by simp
  have hterms : ∀ j ∈ (Finset.univ : Finset (Fin n)), HasDerivAt
      (fun r : ℝ ↦ (moeOutput f
        (Function.update Θ i (Θ i + toTorus d (r • WithLp.toLp 1 (Pi.single k 1))))
        (data j).1 - (data j).2) ^ 2)
      (2 * (moeOutput f Θ (data j).1 - (data j).2) *
        ((N : ℝ)⁻¹ * torusExpertGrad f (Θ i) (data j).1 k)) 0 := fun j _ ↦ by
    have hpow := ((hf.hasDerivAt_moeOutput_shift Θ i k (data j).1).sub_const (data j).2).fun_pow 2
    rw [h0] at hpow
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hpow
  refine ((HasDerivAt.fun_sum hterms).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Differentiability at `0` of the one-parameter coordinate variation defining
`empiricalLossGrad`. -/
theorem ExpertRegularity.differentiableAt_empiricalLoss_shift {d N n : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (Θ : Fin N → Torus d) (i : Fin N) (k : Fin d) :
    DifferentiableAt ℝ (fun r : ℝ ↦ empiricalLoss f data
      (Function.update Θ i (Θ i + toTorus d (r • WithLp.toLp 1 (Pi.single k 1))))) 0 :=
  (hf.hasDerivAt_empiricalLoss_shift data Θ i k).differentiableAt

/-- Explicit formula for `empiricalLossGrad` as a `1 / N`-scaled sum of prediction residuals
against single-expert torus gradients. -/
theorem ExpertRegularity.empiricalLossGrad_eq_sum {d N n : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (Θ : Fin N → Torus d) (i : Fin N) :
    empiricalLossGrad f data Θ i = (N : ℝ)⁻¹ • ∑ j : Fin n,
      (moeOutput f Θ (data j).1 - (data j).2) • torusExpertGrad f (Θ i) (data j).1 := by
  ext k; rw [empiricalLossGrad_apply, (hf.hasDerivAt_empiricalLoss_shift data Θ i k).deriv]
  simp [smul_eq_mul]

/-- Rescaled negative empirical-loss gradient expressed as the residual-weighted sum of expert
gradients across the training dataset. -/
theorem ExpertRegularity.neg_mul_empiricalLossGrad_eq_sum {d N n : ℕ} [NeZero N] {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (Θ : Fin N → Torus d) (i : Fin N) :
    -(N : ℝ) • empiricalLossGrad f data Θ i = ∑ j : Fin n,
      ((data j).2 - moeOutput f Θ (data j).1) • torusExpertGrad f (Θ i) (data j).1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [hf.empiricalLossGrad_eq_sum, smul_smul, neg_mul, mul_inv_cancel₀ hN, neg_one_smul,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← neg_smul, neg_sub]

/-- Identification of the rescaled negative empirical-loss gradient `-N • empiricalLossGrad` with
the mean-field drift `moeDrift` evaluated at the empirical particle measure. -/
theorem ExpertRegularity.neg_mul_empiricalLossGrad_eq_moeDrift {d N n : ℕ} [NeZero N] {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (Θ : Fin N → Torus d) (i : Fin N) :
    -(N : ℝ) • empiricalLossGrad f data Θ i =
      moeDrift f data (Θ i, empiricalTorusMeasure Θ) := by
  rw [hf.neg_mul_empiricalLossGrad_eq_sum, moeDrift_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [moeOutput_eq_integral_empirical]

/-- Coordinate partial derivative of the Euclidean-lifted empirical loss along a representative
`v` of `Θ i`, scaled by `-N`, equals the `k`-th component of `moeDrift`. -/
theorem ExpertRegularity.coordPartial_empiricalLoss_lift {d N n : ℕ} [NeZero N] {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (Θ : Fin N → Torus d) (i : Fin N) (k : Fin d)
    {v : TangentL1 d} (hv : toTorus d v = Θ i) :
    -(N : ℝ) * deriv (fun r : ℝ ↦ empiricalLoss f data
      (Function.update Θ i (toTorus d (WithLp.toLp 1 (Function.update (↑v) k r))))) (v k) =
      moeDrift f data (Θ i, empiricalTorusMeasure Θ) k := by
  let g : ℝ → ℝ := fun s ↦ empiricalLoss f data
    (Function.update Θ i (Θ i + toTorus d (s • WithLp.toLp 1 (Pi.single k 1))))
  have hfun : (fun r : ℝ ↦ empiricalLoss f data
      (Function.update Θ i (toTorus d (WithLp.toLp 1 (Function.update (↑v) k r))))) =
      fun r : ℝ ↦ g (r - v k) := by
    ext r; dsimp only [g]; congr 3; rw [← hv, ← map_add]; congr 1
    apply WithLp.ofLp_injective 1; rw [ofLp_add_smul_single_eq_update, add_sub_cancel]
  have hbase := hf.hasDerivAt_empiricalLoss_shift data Θ i k
  have hbase' : HasDerivAt g (empiricalLossGrad f data Θ i k) ((fun r : ℝ ↦ r - v k) (v k)) := by
    dsimp only; rw [sub_self, empiricalLossGrad_apply, hbase.deriv]; exact hbase
  have hcomp : HasDerivAt (fun r : ℝ ↦ g (r - v k)) (empiricalLossGrad f data Θ i k) (v k) :=
    (HasDerivAt.comp (h := fun r : ℝ ↦ r - v k) (v k) hbase'
      ((hasDerivAt_id' (v k)).sub_const (v k))).congr_deriv (mul_one _)
  rw [hfun, hcomp.deriv]
  have hvec := congr_arg (fun w : TangentL1 d ↦ w k)
    (hf.neg_mul_empiricalLossGrad_eq_moeDrift data Θ i)
  simpa only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, neg_mul] using hvec

/-- Equivalence between strong solutions to the interacting `N`-particle system driven by
`moeDrift` and trajectories following the rescaled negative torus gradient flow of `empiricalLoss`
on `[0, T]`. -/
theorem ExpertRegularity.isParticleSystemStrongSolution_moeDrift_iff_gradFlow
    {d N n : ℕ} [NeZero N] {X Ω : Type*} [MeasurableSpace Ω]
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (T : ℝ)
    (Θ₀ : Ω → Fin N → Torus d) (Θ : ℝ → Ω → Fin N → Torus d) :
    IsParticleSystemStrongSolution (moeDrift f data) T Θ₀ Θ ↔
      Θ 0 = Θ₀ ∧
        (∀ t ∈ Icc 0 T, Measurable (Θ t)) ∧
        (∀ ω i, ContinuousOn (fun t ↦ Θ t ω i) (Icc 0 T)) ∧
        ∀ ω i, ∀ t ∈ Icc 0 T,
          HasTorusDerivWithinAt (fun s ↦ Θ s ω i)
            (-(N : ℝ) • empiricalLossGrad f data (Θ t ω) i) (Icc 0 T) t := by
  constructor
  · intro h
    refine ⟨h.init, h.measurable_state, h.continuousOn_traj, fun ω i t ht ↦ ?_⟩
    rw [hf.neg_mul_empiricalLossGrad_eq_moeDrift]
    exact h.hasDeriv ω i t ht
  · rintro ⟨hinit, hmeas, hcont, hderiv⟩
    refine ⟨hinit, hmeas, hcont, fun ω i t ht ↦ ?_⟩
    rw [← hf.neg_mul_empiricalLossGrad_eq_moeDrift]
    exact hderiv ω i t ht

/-! ### `ℓ¹` Lipschitz regularity of single-expert predictors and gradients -/

private theorem abs_sub_le_mul_sum_abs_of_coordPartial_le {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hdiff : ∀ i θ, DifferentiableAt ℝ (fun r ↦ g (Function.update θ i r)) (θ i))
    (hbound : ∀ i θ, |coordPartial g i θ| ≤ M)
    (u w : Fin d → ℝ) :
    |g w - g u| ≤ M * ∑ i : Fin d, |w i - u i| := by
  suffices ∀ (s : Finset (Fin d)) (u w : Fin d → ℝ),
      (∀ k ∉ s, u k = w k) → |g w - g u| ≤ M * ∑ i ∈ s, |w i - u i| from
    this Finset.univ u w (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro u w hall
    obtain rfl : u = w := funext fun k ↦ hall k (Finset.notMem_empty k)
    simp
  | insert k s hk ih =>
    intro u w hall
    let u' : Fin d → ℝ := Function.update u k (w k)
    have hall' : ∀ j ∉ s, u' j = w j := fun j hj ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [u']
      · simp [u', hjk, hall j fun hmem ↦ (Finset.mem_insert.mp hmem).elim hjk hj]
    have htail : |g w - g u'| ≤ M * ∑ i ∈ s, |w i - u i| := by
      refine (ih u' w hall').trans_eq (congr_arg (M * ·) (Finset.sum_congr rfl fun i hi ↦ ?_))
      have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
      simp [u', hik]
    let φ : ℝ → ℝ := fun r ↦ g (Function.update u k r)
    have hφ_deriv : ∀ r ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt φ (coordPartial g k (Function.update u k r)) Set.univ r := by
      intro r _
      let θr : Fin d → ℝ := Function.update u k r
      have hθr : (fun r' ↦ g (Function.update θr k r')) = φ := by ext r'; simp [φ, θr]
      have hd : HasDerivAt φ (coordPartial g k θr) r := by
        rw [coordPartial_apply, ← hθr]
        simpa only [θr, Function.update_self] using (hdiff k θr).hasDerivAt
      exact hd.hasDerivWithinAt
    have hφ_bound : ∀ r ∈ (Set.univ : Set ℝ),
        ‖coordPartial g k (Function.update u k r)‖ ≤ M := fun r _ ↦ by
      rw [Real.norm_eq_abs]; exact hbound k (Function.update u k r)
    have hstep : |g u' - g u| ≤ M * |w k - u k| := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hφ_deriv hφ_bound convex_univ (mem_univ (u k)) (mem_univ (w k))
      have hu_eq : φ (u k) = g u := by simp [φ]
      have hu'_eq : φ (w k) = g u' := rfl
      rwa [hu'_eq, hu_eq, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |g w - g u|
        ≤ |g w - g u'| + |g u' - g u| := abs_sub_le (g w) (g u') (g u)
      _ ≤ M * ∑ i ∈ s, |w i - u i| + M * |w k - u k| := add_le_add htail hstep
      _ = M * ∑ i ∈ insert k s, |w i - u i| := by rw [Finset.sum_insert hk]; ring

private theorem abs_liftPeriodicToTorus_sub_le_of_coordPartial_le {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} {M : ℝ} (hg : IsTwoPiPeriodic g)
    (hdiff : ∀ i θ, DifferentiableAt ℝ (fun r ↦ g (Function.update θ i r)) (θ i))
    (hbound : ∀ i θ, |coordPartial g i θ| ≤ M) (θ θ' : Torus d) :
    |liftPeriodicToTorus g θ - liftPeriodicToTorus g θ'| ≤ M * ‖θ - θ'‖ := by
  let u : TangentL1 d := liftMinNorm θ'
  let δ : TangentL1 d := liftMinNorm (θ - θ')
  have hu : toTorus d u = θ' := toTorus_liftMinNorm θ'
  have huδ : toTorus d (u + δ) = θ := by rw [map_add, hu, toTorus_liftMinNorm, add_sub_cancel]
  have hδ_norm : (∑ i : Fin d, |δ i|) = ‖θ - θ'‖ := by
    rw [← norm_liftMinNorm (θ - θ'), PiLp.norm_eq_of_L1]
    exact Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs (δ i)).symm
  have hlhs : |liftPeriodicToTorus g θ - liftPeriodicToTorus g θ'| = |g (u + δ) - g u| := by
    rw [← huδ, ← hu, hg.liftPeriodicToTorus_toTorus, hg.liftPeriodicToTorus_toTorus,
      WithLp.ofLp_add]
  rw [hlhs]
  refine (abs_sub_le_mul_sum_abs_of_coordPartial_le hdiff hbound u (u + δ)).trans_eq ?_
  rw [← hδ_norm]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- `ℓ¹` Lipschitz bound on the torus-lifted single-expert gradient `torusExpertGrad` with
Lipschitz constant `d * β` under `ExpertRegularity`. -/
theorem ExpertRegularity.norm_torusExpertGrad_sub_le {d : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (θ θ' : Torus d) (x : X) :
    ‖torusExpertGrad f θ x - torusExpertGrad f θ' x‖ ≤ (d : ℝ) * β * ‖θ - θ'‖ := by
  rw [PiLp.norm_eq_of_L1]
  refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ β * ‖θ - θ'‖) fun j _ ↦ ?_).trans_eq
    (by simp [mul_assoc])
  rw [PiLp.sub_apply, Real.norm_eq_abs, torusExpertGrad_apply, torusExpertGrad_apply]
  exact abs_liftPeriodicToTorus_sub_le_of_coordPartial_le ((hf.periodic_theta x).coordPartial j)
    (fun i z ↦ hf.differentiable_partial2 x i j z) (fun i z ↦ hf.abs_partial2_le x i j z) θ θ'

/-- `ℓ¹` Lipschitz bound `|torusExpert f θ x - torusExpert f θ' x| ≤ α * ‖θ - θ'‖` on the
torus-lifted single-expert predictor under `ExpertRegularity`. -/
theorem ExpertRegularity.abs_torusExpert_sub_le {d : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (θ θ' : Torus d) (x : X) :
    |torusExpert f θ x - torusExpert f θ' x| ≤ α * ‖θ - θ'‖ := by
  rw [torusExpert_apply, torusExpert_apply]
  exact abs_liftPeriodicToTorus_sub_le_of_coordPartial_le (hf.periodic_theta x)
    (fun i z ↦ hf.differentiable_coord x i z) (fun i z ↦ hf.abs_partial_le x i z) θ θ'

/-- Metric `LipschitzWith` packaging of `ExpertRegularity.abs_torusExpert_sub_le` on `Torus d`. -/
theorem ExpertRegularity.lipschitzWith_torusExpert {d : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β) (x : X) :
    LipschitzWith ⟨α, hf.α_pos.le⟩ (fun θ : Torus d ↦ torusExpert f θ x) :=
  LipschitzWith.of_dist_le_mul fun θ θ' ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact hf.abs_torusExpert_sub_le θ θ' x

/-- Metric `LipschitzWith` packaging of `ExpertRegularity.norm_torusExpertGrad_sub_le` on
`Torus d`. -/
theorem ExpertRegularity.lipschitzWith_torusExpertGrad {d : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β) (x : X) :
    LipschitzWith ⟨(d : ℝ) * β, mul_nonneg (Nat.cast_nonneg d) hf.β_pos.le⟩
      (fun θ : Torus d ↦ torusExpertGrad f θ x) :=
  LipschitzWith.of_dist_le_mul fun θ θ' ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hf.norm_torusExpertGrad_sub_le θ θ' x

/-! ### Global `(ℓ¹, W₂)` Lipschitz continuity of the mixture-of-experts drift -/

/-- Explicit global Lipschitz constant `max (d * β * n * (A + 1)) (α ^ 2 * d * n)` for the
mixture-of-experts mean-field drift `moeDrift`. -/
noncomputable def moeDriftLipschitzConst (d n : ℕ) (α β A : ℝ) : ℝ :=
  max ((d : ℝ) * β * (n : ℝ) * (A + 1)) (α ^ 2 * (d : ℝ) * (n : ℝ))

theorem moeDriftLipschitzConst_def :
    moeDriftLipschitzConst = fun (d n : ℕ) (α β A : ℝ) ↦
      max ((d : ℝ) * β * (n : ℝ) * (A + 1)) (α ^ 2 * (d : ℝ) * (n : ℝ)) := by rfl

@[simp]
theorem moeDriftLipschitzConst_apply (d n : ℕ) (α β A : ℝ) :
    moeDriftLipschitzConst d n α β A =
      max ((d : ℝ) * β * (n : ℝ) * (A + 1)) (α ^ 2 * (d : ℝ) * (n : ℝ)) := by rfl

/-- Nonnegativity of `moeDriftLipschitzConst`. -/
theorem moeDriftLipschitzConst_nonneg (d n : ℕ) (α β A : ℝ) :
    0 ≤ moeDriftLipschitzConst d n α β A := by
  rw [moeDriftLipschitzConst_apply]
  exact le_max_of_le_right (by positivity)

/-- Strict positivity of `moeDriftLipschitzConst` for `0 < d`, `0 < n`, and `0 < α`. -/
theorem moeDriftLipschitzConst_pos {d n : ℕ} {α : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hα : 0 < α) (β A : ℝ) :
    0 < moeDriftLipschitzConst d n α β A := by
  rw [moeDriftLipschitzConst_apply]
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact lt_max_of_lt_right (by positivity)

private theorem abs_label_sub_integral_torusExpert_le {d n : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (μ : ProbabilityMeasure (Torus d)) (j : Fin n) :
    |(data j).2 - ∫ αbar, torusExpert f αbar (data j).1 ∂(μ : Measure (Torus d))| ≤
      labelBound data + 1 := by
  have hint_le : |∫ αbar, torusExpert f αbar (data j).1 ∂(μ : Measure (Torus d))| ≤ 1 := by
    have hnorm := norm_integral_le_of_norm_le_const (C := 1)
      (f := fun αbar : Torus d ↦ torusExpert f αbar (data j).1) (μ := (μ : Measure (Torus d)))
      (Filter.Eventually.of_forall fun αbar ↦ by
        rw [Real.norm_eq_abs]; exact hf.abs_torusExpert_le_one αbar (data j).1)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm
  exact (abs_sub _ _).trans (add_le_add (abs_label_le_labelBound data j) hint_le)

/-- Spatial `ℓ¹` Lipschitz estimate on `moeDrift` holding the probability measure fixed. -/
theorem ExpertRegularity.norm_moeDrift_sub_left_le {d n : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (z₁ z₂ : Torus d) (μ : ProbabilityMeasure (Torus d)) :
    ‖moeDrift f data (z₁, μ) - moeDrift f data (z₂, μ)‖ ≤
      (d : ℝ) * β * (n : ℝ) * (labelBound data + 1) * ‖z₁ - z₂‖ := by
  rw [moeDrift_apply, moeDrift_apply, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  have hA1 : 0 ≤ labelBound data + 1 := add_nonneg (labelBound_nonneg data) zero_le_one
  refine (Finset.sum_le_sum
    (g := fun _ : Fin n ↦ (labelBound data + 1) * ((d : ℝ) * β * ‖z₁ - z₂‖))
    fun j _ ↦ ?_).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_label_sub_integral_torusExpert_le hf data μ j)
      (hf.norm_torusExpertGrad_sub_le z₁ z₂ (data j).1) (norm_nonneg _) hA1
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Measure-argument `W₁` Lipschitz estimate on `moeDrift` holding the torus point fixed. -/
theorem ExpertRegularity.norm_moeDrift_sub_right_le_wassersteinDist_one {d n : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (z₁ : Torus d) (μ ν : ProbabilityMeasure (Torus d)) :
    ‖moeDrift f data (z₁, μ) - moeDrift f data (z₁, ν)‖ ≤
      α ^ 2 * (d : ℝ) * (n : ℝ) * wassersteinDist 1 μ ν := by
  rw [moeDrift_apply, moeDrift_apply, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul, sub_sub_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have hW_nonneg : 0 ≤ α * wassersteinDist 1 μ ν :=
    mul_nonneg hf.α_pos.le (wassersteinDist_nonneg 1 μ ν)
  refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (α * wassersteinDist 1 μ ν) * ((d : ℝ) * α))
    fun j _ ↦ ?_).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul (abs_integral_sub_integral_le_mul_wassersteinDist_one
      (hf.lipschitzWith_torusExpert (data j).1) μ ν)
      (hf.norm_torusExpertGrad_le z₁ (data j).1) (norm_nonneg _) hW_nonneg
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Measure-argument `W₂` Lipschitz estimate on `moeDrift` holding the torus point fixed. -/
theorem ExpertRegularity.norm_moeDrift_sub_right_le {d n : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (z₁ : Torus d) (μ ν : ProbabilityMeasure (Torus d)) :
    ‖moeDrift f data (z₁, μ) - moeDrift f data (z₁, ν)‖ ≤
      α ^ 2 * (d : ℝ) * (n : ℝ) * wassersteinDist 2 μ ν := by
  refine (hf.norm_moeDrift_sub_right_le_wassersteinDist_one data z₁ μ ν).trans ?_
  have hcoef : 0 ≤ α ^ 2 * (d : ℝ) * (n : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (wassersteinDist_one_le_two μ ν) hcoef

/-- Joint `(ℓ¹, W₂)` Lipschitz bound on the mixture-of-experts mean-field drift `moeDrift` with
explicit constant `moeDriftLipschitzConst d n α β (labelBound data)`. -/
theorem ExpertRegularity.norm_moeDrift_sub_le {d n : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (z₁ z₂ : Torus d) (μ ν : ProbabilityMeasure (Torus d)) :
    ‖moeDrift f data (z₁, μ) - moeDrift f data (z₂, ν)‖ ≤
      moeDriftLipschitzConst d n α β (labelBound data) *
        (‖z₁ - z₂‖ + wassersteinDist 2 μ ν) := by
  let C : ℝ := moeDriftLipschitzConst d n α β (labelBound data)
  have hC_left : (d : ℝ) * β * (n : ℝ) * (labelBound data + 1) ≤ C := by simp [C]
  have hC_right : α ^ 2 * (d : ℝ) * (n : ℝ) ≤ C := by simp [C]
  calc ‖moeDrift f data (z₁, μ) - moeDrift f data (z₂, ν)‖
      ≤ ‖moeDrift f data (z₁, μ) - moeDrift f data (z₂, μ)‖ +
          ‖moeDrift f data (z₂, μ) - moeDrift f data (z₂, ν)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (d : ℝ) * β * (n : ℝ) * (labelBound data + 1) * ‖z₁ - z₂‖ +
          α ^ 2 * (d : ℝ) * (n : ℝ) * wassersteinDist 2 μ ν :=
        add_le_add (hf.norm_moeDrift_sub_left_le data z₁ z₂ μ)
          (hf.norm_moeDrift_sub_right_le data z₂ μ ν)
    _ ≤ C * ‖z₁ - z₂‖ + C * wassersteinDist 2 μ ν :=
        add_le_add (mul_le_mul_of_nonneg_right hC_left (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hC_right (wassersteinDist_nonneg 2 μ ν))
    _ = C * (‖z₁ - z₂‖ + wassersteinDist 2 μ ν) := by ring

/-- Global `(ℓ¹, W₂)` Lipschitz continuity `IsGloballyLipschitzDrift` of the mixture-of-experts
mean-field drift `moeDrift` under `ExpertRegularity`. -/
theorem ExpertRegularity.isGloballyLipschitzDrift_moeDrift {d n : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) :
    IsGloballyLipschitzDrift (moeDrift f data)
      (moeDriftLipschitzConst d n α β (labelBound data)) :=
  isGloballyLipschitzDrift_iff.mpr fun z₁ z₂ μ ν ↦ hf.norm_moeDrift_sub_le data z₁ z₂ μ ν

end Papers.arxiv_2501_14660
