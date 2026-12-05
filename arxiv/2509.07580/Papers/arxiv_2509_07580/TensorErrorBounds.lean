module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Sadok Jerad, Karl Welzel,
   "On Global Rates for Regularization Methods based on Secant Derivative Approximations",
   arXiv:2509.07580, https://arxiv.org/abs/2509.07580. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07580.Defs

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Regularized Subproblem Well-Posedness and Tensor Error Bounds (`arXiv:2509.07580`, Section 2)

Finite-horizon trajectory prefixes `IsARpApproxPrefix`, coercivity and local/global minimizer
optimality for `regularizedModel`, exact second-order stationarity at a zero trial step (`p ≥ 3`),
properties of `extSigma`, and Lemma 2.1 (`pthbound`), proved under standard Lean axioms.

## Source correspondence (`lazytensor.tex`)
- L271–272, L433–438: `exists_isMinOn_regularizedModel`, `bddBelow_range_regularizedModel`,
  `isARpStep_of_isLocalMin`, `exists_isARpStep`, `fderiv_eq_zero_of_isARpStep_zero`,
  `trueNegCurv_eq_zero_of_isARpStep_zero`.
- `\label{sigmakupdate}`, `\label{sigmajnegdef}` (L319–321, L498–501): `sigma_ge_init`, `sigma_pos`,
  `sigma_mono`, `extSigma_pos`, `extSigma_mono`, `extSigma_ge_div_two_pow`,
  `extStepNorm_pow_eq_sub_div_extSigma`, `xiSeq_eq_sum_Icc_extSigma`.
- Lemma 2.1 (`\label{pthbound}`, `\label{condTkapprox}`, `\label{kappaDdef}`, `\label{Tkbound}`,
  `\label{Tkxikrelation}`, L445–505): `kappaD`, `kappaEStep`, `kappaE`, `norm_tensor_sub_le_sum`,
  `norm_tensor_sub_pow_le_sum`, `norm_tensor_sub_pow_le_xiSeq`, `norm_tensor_le_kappaEStep`,
  `norm_tensor_le_kappaE`.

## Formalization notes
1. `\label{kappaDdef}` (L452) omits the exponent $p + 1$ on $\max[\dots]$ (and L475 writes
   $1 + \kappa_C^p$ for $1 + \kappa_C$), whereas raising L475 to power $p + 1$ in L477 yields
   $\max[\dots]^{p + 1}$; `kappaD` includes the $(p + 1)$-st power.
-/

public section

namespace Papers.arxiv_2509_07580

open Filter Finset Matrix Optimization Topology
open scoped RealInnerProductSpace

/-! ### Section 1: Finite-Horizon Trajectory Prefix -/

/-- Finite-horizon prefix up to iteration `K` of Algorithm 1 (`ARp-approx`, `\label{AlgolazyOFFO}`)
coupled with Condition 2.1 (`\label{Conditionpth}`). -/
def IsARpApproxPrefix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℕ → ℝ) (K : ℕ) : Prop :=
  1 ≤ m ∧ 0 < σ₀ ∧ 1 < θ₁ ∧ 1 < θ₂ ∧ 0 ≤ κ_A ∧ 0 ≤ κ_B ∧ 1 ≤ κ_C ∧ σ 0 = σ₀ ∧
    ∀ k ≤ K, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k) ∧ IsTensorApproxStep f p m κ_A κ_B κ_C x s T k

section PrefixAPI
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ} {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
  {x s : ℕ → EuclideanSpace ℝ (Fin n)}
  {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ} {σ : ℕ → ℝ}

theorem isARpApproxPrefix_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℕ → ℝ) (K : ℕ) : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K =
      (1 ≤ m ∧ 0 < σ₀ ∧ 1 < θ₁ ∧ 1 < θ₂ ∧ 0 ≤ κ_A ∧ 0 ≤ κ_B ∧ 1 ≤ κ_C ∧ σ 0 = σ₀ ∧
        ∀ k ≤ K, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
          IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k) ∧
          IsTensorApproxStep f p m κ_A κ_B κ_C x s T k) := by rfl

@[simp, grind =]
theorem isARpApproxPrefix_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℕ → ℝ) (K : ℕ) : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K ↔
      1 ≤ m ∧ 0 < σ₀ ∧ 1 < θ₁ ∧ 1 < θ₂ ∧ 0 ≤ κ_A ∧ 0 ≤ κ_B ∧ 1 ≤ κ_C ∧ σ 0 = σ₀ ∧
        ∀ k ≤ K, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
          IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k) ∧
          IsTensorApproxStep f p m κ_A κ_B κ_C x s T k := by rfl

theorem IsARpApproxTrajectory.isARpApproxPrefix
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (K : ℕ) :
    IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K := by
  rw [isARpApproxTrajectory_def] at h; rcases h with ⟨hm, hσ₀, hθ₁, hθ₂, hA, hB, hC, hσ0, hstep⟩
  exact ⟨hm, hσ₀, hθ₁, hθ₂, hA, hB, hC, hσ0, fun k _ ↦ hstep k⟩

theorem IsARpApproxPrefix.mono {K₁ K₂ : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K₂) (hK : K₁ ≤ K₂) :
    IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K₁ := by
  rcases h with ⟨hm, hσ₀, hθ₁, hθ₂, hA, hB, hC, hσ0, hstep⟩
  exact ⟨hm, hσ₀, hθ₁, hθ₂, hA, hB, hC, hσ0, fun k hk ↦ hstep k (hk.trans hK)⟩
end PrefixAPI

/-! ### Section 2: Model Well-Posedness, Step Existence, and Exact SOSP at Zero Step -/

private lemma minEigenvalue_fin_zero (A : Matrix (Fin 0) (Fin 0) ℝ) :
    Matrix.minEigenvalue A = 0 := by
  rw [Matrix.minEigenvalue_def, show (Set.range fun v : {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} ↦
      v.1 ⬝ᵥ (A *ᵥ v.1)) = ∅ by ext y; simp, Real.sInf_empty]
private lemma abs_inexactTaylorPoly_sub_le_of_one_le_norm {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) (hs : 1 ≤ ‖s‖) : |inexactTaylorPoly f p T x s - f x| ≤
      ((∑ i ∈ Finset.Icc 1 (p - 1), ‖iteratedFDeriv ℝ i f x‖ / (i.factorial : ℝ)) +
          ‖T‖ / (p.factorial : ℝ)) * ‖s‖ ^ p := by
  rw [inexactTaylorPoly_def, highOrderTaylorPoly_def, add_sub_cancel_left, add_assoc,
    add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_; rw [add_mul, Finset.sum_mul]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)) ?_
  · have hip : i ≤ p := by have := Finset.mem_Icc.mp hi; omega
    rw [iteratedDirectionalDeriv_def, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : |iteratedFDeriv ℝ i f x (fun _ ↦ s)| ≤ ‖iteratedFDeriv ℝ i f x‖ * ‖s‖ ^ i := by
      rw [← Real.norm_eq_abs]; exact ((iteratedFDeriv ℝ i f x).le_opNorm _).trans_eq
        (by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs hip) (norm_nonneg _))) (by positivity)).trans_eq (by ring)
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    have hT : |T (fun _ ↦ s)| ≤ ‖T‖ * ‖s‖ ^ p := by
      rw [← Real.norm_eq_abs]; exact (T.le_opNorm _).trans_eq
        (by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq (by ring)

/-- When `1 ≤ p` and `0 < σ`, `regularizedModel f p T σ x` attains a global minimum on `univ`. -/
theorem exists_isMinOn_regularizedModel {n p : ℕ} (hp : 1 ≤ p) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ s : EuclideanSpace ℝ (Fin n), IsMinOn (regularizedModel f p T σ x) Set.univ s := by
  let C : ℝ := (∑ i ∈ Finset.Icc 1 (p - 1), ‖iteratedFDeriv ℝ i f x‖ / (i.factorial : ℝ)) +
    ‖T‖ / (p.factorial : ℝ)
  let a : ℝ := σ / ((p + 1).factorial : ℝ); have ha : 0 < a := by positivity
  let R : ℝ := max 1 ((C + 1) / a); let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B :=
    Metric.mem_closedBall_self (le_trans zero_le_one (le_max_left _ _))
  have hm_cont : Continuous (regularizedModel f p T σ x) := by
    rw [funext (regularizedModel_def f p T σ x)]
    exact (contDiff_inexactTaylorPoly f p T x).continuous.add (by fun_prop)
  obtain ⟨s₀, _, hs₀_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
    ⟨0, h0B⟩ hm_cont.continuousOn
  refine ⟨s₀, fun s _ ↦ ?_⟩; by_cases hsB : s ∈ B
  · exact hs₀_min hsB
  · have hRs : R < ‖s‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hsB
    have hs1 : 1 ≤ ‖s‖ := le_trans (le_max_left _ _) hRs.le
    have ha_gt : C + 1 < ‖s‖ * a := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right _ _) hRs)
    have hpoly := (abs_le.mp (abs_inexactTaylorPoly_sub_le_of_one_le_norm f T x s hs1)).1
    have hm0 := (hs₀_min h0B).trans_eq (regularizedModel_zero_right f hp T σ x)
    change regularizedModel f p T σ x s₀ ≤ regularizedModel f p T σ x s
    rw [regularizedModel_def f p T σ x s, show σ / ((p + 1).factorial : ℝ) = a from rfl, pow_succ']
    nlinarith [one_le_pow₀ hs1 (n := p)]
/-- When `1 ≤ p` and `0 < σ`, `regularizedModel f p T σ x` is bounded below. -/
theorem bddBelow_range_regularizedModel {n p : ℕ} (hp : 1 ≤ p) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow (Set.range (regularizedModel f p T σ x)) := by
  obtain ⟨s₀, hs₀⟩ := exists_isMinOn_regularizedModel hp f T hσ x
  refine ⟨regularizedModel f p T σ x s₀, ?_⟩; rintro _ ⟨s, rfl⟩; exact hs₀ (Set.mem_univ s)
private lemma fderiv_fderiv_norm_rpow_zero {n p : ℕ} (hp : 2 ≤ p) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ ((p + 1 : ℕ) : ℝ))) 0 = 0 := by
  have hq1 : (1 : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p + 1)
  have hf0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ ((p + 1 : ℕ) : ℝ)) 0 = 0 := by
    rw [fderiv_norm_rpow 0 hq1, map_zero, smul_zero]
  refine HasFDerivAt.fderiv (hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_)
  have htend : Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦
      ((p + 1 : ℕ) : ℝ) * ‖h‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow (by omega : p - 1 ≠ 0)] using
      (Continuous.tendsto (f := fun h : EuclideanSpace ℝ (Fin n) ↦
        ((p + 1 : ℕ) : ℝ) * ‖h‖ ^ (p - 1)) (by fun_prop) 0)
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [(Metric.tendsto_nhds.mp htend) c hc] with h hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
  simp only [zero_add, hf0, sub_zero, zero_apply]
  rw [norm_fderiv_norm_id_rpow h hq1, show ((p + 1 : ℕ) : ℝ) - 1 = (p : ℝ) by push_cast; ring,
    Real.rpow_natCast, show ‖h‖ ^ p = ‖h‖ ^ (p - 1) * ‖h‖ by
      rw [← pow_succ, show p - 1 + 1 = p by omega], ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- Any local minimizer `s` of `regularizedModel f p T σ x` satisfying `m_k(s) ≤ m_k(0)` satisfies
`IsARpStep` whenever `2 ≤ p`, `0 < σ`, `1 ≤ θ₁`, and `1 ≤ θ₂`. -/
theorem isARpStep_of_isLocalMin {n p : ℕ} (hp : 2 ≤ p) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ₁ θ₂ σ : ℝ} (hσ : 0 < σ) (hθ₁ : 1 ≤ θ₁) (hθ₂ : 1 ≤ θ₂)
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {x s : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMin (regularizedModel f p T σ x) s)
    (hdec : regularizedModel f p T σ x s ≤ regularizedModel f p T σ x 0) :
    IsARpStep f p θ₁ θ₂ T σ x s := by
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun s' ↦ inexactTaylorPoly f p T x s'
  let q : ℝ := ((p + 1 : ℕ) : ℝ); let Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun s' ↦ ‖s'‖ ^ q
  have hq1 : 1 < q := by change (1 : ℝ) < ((p + 1 : ℕ) : ℝ); exact_mod_cast (by omega : 1 < p + 1)
  have hq2 : (2 : ℝ) < q := by
    change (2 : ℝ) < ((p + 1 : ℕ) : ℝ); exact_mod_cast (by omega : 2 < p + 1)
  let c : ℝ := σ / ((p + 1).factorial : ℝ); have hc : 0 < c := by positivity
  have hm_eq : regularizedModel f p T σ x = fun s' ↦ Φ s' + c * Ψ s' := by
    ext s'; rw [regularizedModel_def]; dsimp only [Φ, Ψ, c, q]; rw [Real.rpow_natCast]
  have hΦ_cd : ContDiff ℝ 2 Φ := (contDiff_inexactTaylorPoly f p T x).of_le le_top
  have hΨ_cd : ContDiff ℝ 2 Ψ := TauCeti.contDiff_norm_rpow_of_lt hq2
  have hm_cd : ContDiff ℝ 2 (fun s' ↦ Φ s' + c * Ψ s') := hΦ_cd.add (contDiff_const.mul hΨ_cd)
  have hmin' : IsLocalMin (fun s' ↦ Φ s' + c * Ψ s') s := hm_eq ▸ hmin
  have hf1_eq : ∀ s', fderiv ℝ (fun w ↦ Φ w + c * Ψ w) s' = fderiv ℝ Φ s' + c • fderiv ℝ Ψ s' :=
    fun s' ↦ (((hΦ_cd.differentiable (by norm_num) s').hasFDerivAt).add
      (((hΨ_cd.differentiable (by norm_num) s').hasFDerivAt).const_mul c)).fderiv
  rw [isARpStep_iff]; refine ⟨hdec, ?_, max_le (by positivity) ?_⟩
  · have hcrit : fderiv ℝ Φ s + c • fderiv ℝ Ψ s = 0 := hf1_eq s ▸ hmin'.fderiv_eq_zero
    rw [eq_neg_of_add_eq_zero_left hcrit, norm_neg, norm_smul, Real.norm_of_nonneg hc.le,
      norm_fderiv_norm_id_rpow s hq1, show q - 1 = (p : ℝ) by simp [q], Real.rpow_natCast]
    have hfac : c * (q * ‖s‖ ^ p) = (σ / (p.factorial : ℝ)) * ‖s‖ ^ p := by
      simp only [c, q, Nat.factorial_succ]; push_cast
      field_simp [(by positivity : (p.factorial : ℝ) ≠ 0), (by positivity : ((p : ℝ) + 1) ≠ 0)]
    exact hfac.le.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)) (by positivity))
  · rcases eq_zero_or_neZero n with rfl | _
    · rw [minEigenvalue_fin_zero, neg_zero]; positivity
    · obtain ⟨v, hv_unit, hv_eq⟩ :=
        Matrix.exists_unit_dotProduct_eq_minEigenvalue (hessianMatrix Φ s)
      let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
      have hu_norm : ‖u‖ = 1 := by
        rw [EuclideanSpace.norm_eq, show ∑ i : Fin n, ‖v i‖ ^ 2 = 1 by
          simpa [dotProduct, pow_two] using hv_unit, Real.sqrt_one]
      have hnonneg : 0 ≤ fderiv ℝ (fderiv ℝ (fun w ↦ Φ w + c * Ψ w)) s u u := by
        let g : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ Φ w + c * Ψ w
        let φ : ℝ → ℝ := fun t ↦ g (s + t • u)
        let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ g (s + t • u) u
        have hline : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s + r • u) u t := fun t ↦ by
          simpa using ((hasDerivAt_id t).smul_const u).const_add s
        have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
          have hd : HasFDerivAt g (fderiv ℝ g (s + t • u)) (s + t • u) :=
            (hm_cd.differentiable (by norm_num) (s + t • u)).hasFDerivAt
          change HasDerivAt (g ∘ fun r : ℝ ↦ s + r • u) (fderiv ℝ g (s + t • u) u) t
          exact hd.comp_hasDerivAt t (hline t)
        have hφ'_deriv : HasDerivAt φ' (fderiv ℝ (fderiv ℝ g) s u u) 0 := by
          have hg1 : DifferentiableAt ℝ (fderiv ℝ g) s :=
            (hm_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero s
          have happ := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp s hg1.hasFDerivAt
          have happ' : HasFDerivAt (⇑(ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ g)
              ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ g) s))
              (s + (0 : ℝ) • u) := by
            simpa using happ
          change HasDerivAt ((⇑(ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ g) ∘
              fun r : ℝ ↦ s + r • u)
            (((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ g) s)) u) 0
          exact happ'.comp_hasDerivAt 0 (hline 0)
        have hφ'_zero : φ' 0 = 0 := by simp [φ', g, hmin'.fderiv_eq_zero]
        have hφ_min : ∀ᶠ t in 𝓝 (0 : ℝ), φ 0 ≤ φ t := by
          have ht : Tendsto (fun r : ℝ ↦ s + r • u) (𝓝 (0 : ℝ)) (𝓝 s) := by
            simpa using (Continuous.tendsto (by fun_prop : Continuous fun r : ℝ ↦ s + r • u) 0)
          simpa [φ] using ht.eventually hmin'
        by_contra hlt
        push Not at hlt
        have hneg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * (φ' t - φ' 0) < 0 :=
          (hφ'_deriv.tendsto_slope_zero.congr (fun t ↦ by simp [smul_eq_mul])).eventually
            (Iio_mem_nhds hlt)
        rw [Metric.eventually_nhds_iff] at hφ_min
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg
        obtain ⟨δ₁, hδ₁, hmin_ball⟩ := hφ_min
        obtain ⟨δ₂, hδ₂, hneg_ball⟩ := hneg
        let t₀ : ℝ := min δ₁ δ₂ / 2
        have ht₀ : 0 < t₀ := by positivity
        have ht₀_lt : t₀ < min δ₁ δ₂ := by
          dsimp only [t₀]
          linarith [lt_min hδ₁ hδ₂]
        have ht₀_min : φ 0 ≤ φ t₀ := hmin_ball (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht₀]
          linarith [ht₀_lt, min_le_left δ₁ δ₂])
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' ht₀
          (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ_deriv t)
        have hξ_neg := hneg_ball (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
          linarith [hξ.2, ht₀_lt, min_le_right δ₁ δ₂]) hξ.1.ne'
        rw [hφ'_zero, sub_zero] at hξ_neg
        have hφ'_neg : φ' ξ < 0 := by
          by_contra hge
          push Not at hge
          exact absurd hξ_neg (not_lt.mpr (mul_nonneg (inv_nonneg.mpr hξ.1.le) hge))
        have hslope_nn : 0 ≤ (φ t₀ - φ 0) / (t₀ - 0) :=
          div_nonneg (sub_nonneg.mpr ht₀_min) (sub_nonneg.mpr ht₀.le)
        linarith
      have hf2_eq : fderiv ℝ (fderiv ℝ (fun w ↦ Φ w + c * Ψ w)) s =
          fderiv ℝ (fderiv ℝ Φ) s + c • fderiv ℝ (fderiv ℝ Ψ) s := by
        rw [funext hf1_eq]
        exact ((((hΦ_cd.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero s).hasFDerivAt).add ((((hΨ_cd.fderiv_right (m := 1)
            (by norm_num)).differentiable one_ne_zero s).hasFDerivAt).const_smul c)).fderiv
      rw [hf2_eq, add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul,
        fderiv_fderiv_eq_dotProduct_mulVec, hv_eq] at hnonneg
      have hΨ_bd : c * fderiv ℝ (fderiv ℝ Ψ) s u u ≤
          (σ / ((p - 1).factorial : ℝ)) * ‖s‖ ^ (p - 1) := by
        by_cases hs : s = 0
        · subst hs; rw [fderiv_fderiv_norm_rpow_zero hp, zero_apply, zero_apply, mul_zero]
          positivity
        · have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
          rw [show fderiv ℝ (fderiv ℝ Ψ) s u u = iteratedFDeriv ℝ 2 Ψ s ![u, u] by
            simp [iteratedFDeriv_two_apply], TauCeti.iteratedFDeriv_two_norm_rpow_apply q hs u u]
          have hinner_u : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
          have hinner_su : ⟪s, u⟫ * ⟪s, u⟫ ≤ ‖s‖ ^ 2 := by
            have habs := abs_real_inner_le_norm s u; rw [hu_norm, mul_one] at habs
            nlinarith [abs_le.mp habs]
          have hqp : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by omega)
          have hrpow_mul : ‖s‖ ^ (q - 4) * (⟪s, u⟫ * ⟪s, u⟫) ≤ ‖s‖ ^ (p - 1) := by
            refine (mul_le_mul_of_nonneg_left hinner_su (Real.rpow_nonneg hsn.le _)).trans_eq ?_
            rw [← Real.rpow_natCast ‖s‖ 2, ← Real.rpow_add hsn, ← Real.rpow_natCast]
            exact congrArg (‖s‖ ^ ·) (by simp only [q]; push_cast; linarith)
          have hrpow2 : ‖s‖ ^ (q - 2) = ‖s‖ ^ (p - 1) := by
            rw [show q - 2 = ((p - 1 : ℕ) : ℝ) by simp only [q]; push_cast; linarith,
              Real.rpow_natCast]
          have hsum_le : q * (q - 2) * ‖s‖ ^ (q - 4) * ⟪s, u⟫ * ⟪s, u⟫ +
              q * ‖s‖ ^ (q - 2) * ⟪u, u⟫ ≤ (q * (q - 1)) * ‖s‖ ^ (p - 1) := by
            rw [hinner_u, mul_one, hrpow2, show q * (q - 2) * ‖s‖ ^ (q - 4) * ⟪s, u⟫ * ⟪s, u⟫ =
              (q * (q - 2)) * (‖s‖ ^ (q - 4) * (⟪s, u⟫ * ⟪s, u⟫)) by ring]
            nlinarith [mul_le_mul_of_nonneg_left hrpow_mul
              (mul_nonneg (by positivity) (by linarith : 0 ≤ q - 2))]
          refine (mul_le_mul_of_nonneg_left hsum_le hc.le).trans_eq ?_
          have hfac2 : ((p + 1).factorial : ℝ) = q * (q - 1) * ((p - 1).factorial : ℝ) := by
            obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
            rw [show r + 2 + 1 = (r + 2) + 1 by omega, Nat.factorial_succ (r + 2),
              show r + 2 - 1 = r + 1 by omega, show r + 2 = (r + 1) + 1 by omega,
              Nat.factorial_succ (r + 1), show q = (r : ℝ) + 3 by simp [q]; ring]
            push_cast; ring
          dsimp only [c]; rw [hfac2]
          field_simp [(by positivity : q ≠ 0), (by linarith : q - 1 ≠ 0),
            (by positivity : ((p - 1).factorial : ℝ) ≠ 0)]
      linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by nlinarith : σ ≤ θ₂ * σ) (Nat.cast_nonneg ((p - 1).factorial)))
        (pow_nonneg (norm_nonneg s) (p - 1))]
/-- For every `2 ≤ p`, `0 < σ`, `1 ≤ θ₁`, and `1 ≤ θ₂`, an acceptable trial step exists. -/
theorem exists_isARpStep {n p : ℕ} (hp : 2 ≤ p) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {θ₁ θ₂ σ : ℝ} (hσ : 0 < σ) (hθ₁ : 1 ≤ θ₁) (hθ₂ : 1 ≤ θ₂)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ∃ s, IsARpStep f p θ₁ θ₂ T σ x s := by
  obtain ⟨s, hs⟩ := exists_isMinOn_regularizedModel (by omega) f T hσ x
  exact ⟨s, isARpStep_of_isLocalMin hp hσ hθ₁ hθ₂ (hs.isLocalMin Filter.univ_mem)
    (hs (Set.mem_univ 0))⟩
private lemma hasFDerivAt_multilinear_diag_zero {n i : ℕ} (hi : 2 ≤ i)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin n) ↦ L (fun _ ↦ s'))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
  have hraw := HasFDerivAt.multilinear_comp (f := L)
    (g := fun (_ : Fin i) (y : EuclideanSpace ℝ (Fin n)) ↦ y)
    (g' := fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (x := 0)
    (fun _ ↦ hasFDerivAt_id 0)
  have heq : (∑ j : Fin i, (L.toContinuousLinearMap (fun _ : Fin i ↦ 0) j) ∘L
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) = 0 := by
    ext u; simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
      zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj0 : j = ⟨0, by omega⟩
    · exact L.map_coord_zero ⟨1, by omega⟩
        (Function.update_of_ne (fun h ↦ by simp [hj0, Fin.ext_iff] at h) _ _)
    · exact L.map_coord_zero ⟨0, by omega⟩ (Function.update_of_ne (Ne.symm hj0) _ _)
  exact heq ▸ hraw
/-- If `s = 0` satisfies `IsARpStep` with `2 ≤ p`, then `fderiv ℝ f x = 0`. -/
theorem fderiv_eq_zero_of_isARpStep_zero {n p : ℕ} (hp : 2 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ₁ θ₂ σ : ℝ}
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hstep : IsARpStep f p θ₁ θ₂ T σ x 0) : fderiv ℝ f x = 0 := by
  rw [isARpStep_iff] at hstep
  have hnorm := hstep.2.1; rw [norm_zero, zero_pow (by omega : p ≠ 0), mul_zero] at hnorm
  have hf0 : fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') 0 = 0 := norm_le_zero_iff.mp hnorm
  have heq : (fun s' ↦ inexactTaylorPoly f p T x s') = fun s' ↦ (f x + fderiv ℝ f x s' +
      ∑ i ∈ Finset.Icc 2 (p - 1), (1 / (i.factorial : ℝ)) * iteratedFDeriv ℝ i f x (fun _ ↦ s')) +
      (1 / (p.factorial : ℝ)) * T (fun _ ↦ s') := by
    ext s'; rw [inexactTaylorPoly_def, highOrderTaylorPoly_def, add_sub_cancel_left,
      show Finset.Icc 1 (p - 1) = insert 1 (Finset.Icc 2 (p - 1)) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.factorial_one, Nat.cast_one, div_one, one_mul,
      iteratedDirectionalDeriv_one]
    simp only [iteratedDirectionalDeriv_def, add_assoc]
  have hd_lin : HasFDerivAt (fun s' ↦ f x + fderiv ℝ f x s') (fderiv ℝ f x) 0 := by
    simpa [zero_add] using
      (hasFDerivAt_const (f x) (0 : EuclideanSpace ℝ (Fin n))).fun_add (fderiv ℝ f x).hasFDerivAt
  have hd_sum : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ Finset.Icc 2 (p - 1),
      (1 / (i.factorial : ℝ)) * iteratedFDeriv ℝ i f x (fun _ ↦ s'))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    simpa using HasFDerivAt.fun_sum fun i hi ↦ (hasFDerivAt_multilinear_diag_zero
      (Finset.mem_Icc.mp hi).1 (iteratedFDeriv ℝ i f x)).const_mul (1 / (i.factorial : ℝ))
  have hd_T : HasFDerivAt (fun s' ↦ (1 / (p.factorial : ℝ)) * T (fun _ ↦ s'))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_multilinear_diag_zero hp T).const_mul (1 / (p.factorial : ℝ))
  have hd_all : HasFDerivAt (fun s' ↦ inexactTaylorPoly f p T x s') (fderiv ℝ f x) 0 := by
    rw [heq]; simpa [add_zero] using (hd_lin.fun_add hd_sum).fun_add hd_T
  rw [← hd_all.fderiv, hf0]
private lemma fderiv_eval_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E →L[ℝ] ℝ} (hF : ∀ y, DifferentiableAt ℝ F y) (y u v : E) :
    fderiv ℝ (fun w ↦ F w v) y u = fderiv ℝ F y u v := by
  have hda := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y (hF y).hasFDerivAt
  change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ v) ∘ F) y u = _; rw [hda.fderiv]; rfl

/-- If `3 ≤ p`, `f` is `C^p`, and `s = 0` satisfies `IsARpStep`, then `trueNegCurv f x = 0`. -/
theorem trueNegCurv_eq_zero_of_isARpStep_zero {n p : ℕ} (hp : 3 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ p f) {θ₁ θ₂ σ : ℝ}
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hstep : IsARpStep f p θ₁ θ₂ T σ x 0) : trueNegCurv f x = 0 := by
  rw [isARpStep_iff] at hstep
  have hcurv := hstep.2.2; rw [norm_zero, zero_pow (by omega : p - 1 ≠ 0), mul_zero] at hcurv
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun s' ↦ highOrderTaylorPoly f (p - 1) x (x + s')
  let gT : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s' ↦ (p.factorial : ℝ)⁻¹ * symmetrizeTensor T (fun _ ↦ s')
  have heq : (fun s' ↦ inexactTaylorPoly f p T x s') = fun s' ↦ g₀ s' + gT s' := by
    ext s'; rw [← inexactTaylorPoly_symmetrizeTensor f p T x s', inexactTaylorPoly_def]
    simp [g₀, gT, one_div]
  have hg₀_cd : ContDiff ℝ ⊤ g₀ :=
    (contDiff_highOrderTaylorPoly f (p - 1) x).comp (contDiff_const.add contDiff_id)
  have hgT_cd : ContDiff ℝ ⊤ gT := contDiff_const.mul
    (((symmetrizeTensor T).contDiff (n := ⊤)).comp (contDiff_pi.mpr fun _ ↦ contDiff_id))
  have hf2_T : fderiv ℝ (fderiv ℝ gT) 0 = 0 := norm_le_zero_iff.mp
    ((norm_fderiv_fderiv_inv_factorial_symmetricDiag_le (by omega)
      (symmetrizeTensor T) (isSymmetricTensor_symmetrizeTensor T) 0).trans_eq
      (by rw [norm_zero, zero_pow (by omega : p - 2 ≠ 0), mul_zero]))
  have hf1_all : fderiv ℝ (fun s' ↦ g₀ s' + gT s') = fun s' ↦ fderiv ℝ g₀ s' + fderiv ℝ gT s' := by
    ext s' u; exact (((hg₀_cd.differentiable (by simp) s').hasFDerivAt.fun_add
      (hgT_cd.differentiable (by simp) s').hasFDerivAt).fderiv) ▸ rfl
  have hf2_all : fderiv ℝ (fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s')) 0 =
      fderiv ℝ (fderiv ℝ g₀) 0 := by
    rw [heq, hf1_all]
    have hd1 := ((hg₀_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero 0).hasFDerivAt
    have hd2 := ((hgT_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero 0).hasFDerivAt
    rw [(hd1.fun_add hd2).fderiv, hf2_T, add_zero]
  have hf_sub : ContDiff ℝ (p - 1 : ℕ) f := hf.of_le (by exact_mod_cast (by omega : p - 1 ≤ p))
  have hf2_g₀ : ∀ u v, fderiv ℝ (fderiv ℝ g₀) 0 u v = fderiv ℝ (fderiv ℝ f) x u v := fun u v ↦ by
    have h1 : fderiv ℝ g₀ =
        fun s' ↦ fderiv ℝ (fun w ↦ highOrderTaylorPoly f (p - 1) x w) (x + s') := by
      ext s' w; rw [fderiv_comp_add_left]
    rw [h1, fderiv_comp_add_left, add_zero, ← fderiv_eval_clm
      (((contDiff_highOrderTaylorPoly f (p - 1) x).fderiv_right (m := 1)
        (by simp)).differentiable one_ne_zero) x u v,
      show (fun w ↦ fderiv ℝ (fun t ↦ highOrderTaylorPoly f (p - 1) x t) w v) =
        fun w ↦ highOrderTaylorPoly (fun t ↦ fderiv ℝ f t v) (p - 2) x w from funext fun w ↦ by
          rw [fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv (by omega) hf_sub w v,
            show p - 1 - 1 = p - 2 by omega],
      fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv (by omega)
        ((hf.fderiv_right (by norm_cast; omega)).clm_apply contDiff_const) x u,
      highOrderTaylorPoly_self, fderiv_eval_clm ((hf.fderiv_right (m := 1)
        (by exact_mod_cast (by omega : 2 ≤ p))).differentiable one_ne_zero) x u v]
  have hhess : hessianMatrix (fun s' ↦ inexactTaylorPoly f p T x s') 0 = hessianMatrix f x := by
    ext i j; simp [hessianMatrix_apply, hf2_all, hf2_g₀]
  rw [hhess, ← trueNegCurv_def] at hcurv; exact le_antisymm hcurv (trueNegCurv_nonneg f x)

/-! ### Section 3: Regularization Monotonicity and Extended Sequence Identities -/

private lemma sum_Icc_sub_nat {α : Type*} [AddCommMonoid α] (k d : ℕ) (g : ℤ → α) :
    ∑ i ∈ Finset.Icc 1 d, g ((k : ℤ) - (i : ℤ)) =
      ∑ j ∈ Finset.Icc ((k : ℤ) - (d : ℤ)) ((k : ℤ) - 1), g j :=
  Finset.sum_nbij' (fun i : ℕ ↦ (k : ℤ) - (i : ℤ)) (fun j : ℤ ↦ ((k : ℤ) - j).toNat)
    (fun i hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun i hi ↦ by have := Finset.mem_Icc.mp hi; omega)
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) (fun _ _ ↦ rfl)

section SigmaBounds
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ} {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
  {x s : ℕ → EuclideanSpace ℝ (Fin n)}
  {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ} {σ : ℕ → ℝ}

theorem IsARpApproxPrefix.sigma_ge_init {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K + 1) :
    σ₀ ≤ σ k := by
  rcases h with ⟨_, hσ₀, _, _, _, _, _, hσ0, hstep⟩
  induction k with
  | zero => exact hσ0.ge
  | succ j ih =>
    have hj : σ₀ ≤ σ j := ih (by omega)
    linarith [(hstep j (by omega)).2.1,
      mul_nonneg (by linarith : 0 ≤ σ j) (pow_nonneg (norm_nonneg (s j)) (p + 1))]
theorem IsARpApproxPrefix.sigma_pos {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K + 1) :
    0 < σ k := by exact lt_of_lt_of_le h.2.1 (h.sigma_ge_init hk)
theorem IsARpApproxPrefix.sigma_mono {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ K + 1) : σ j ≤ σ k := by
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero hjk]
  | succ l ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt; · exact le_rfl
    linarith [ih (by omega) (by omega), (h.2.2.2.2.2.2.2.2 l (by omega)).2.1,
      mul_nonneg (h.sigma_pos (k := l) (by omega)).le (pow_nonneg (norm_nonneg (s l)) (p + 1))]
theorem IsARpApproxPrefix.extSigma_pos {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {j : ℤ} (hj : j ≤ (K : ℤ) + 1) :
    0 < extSigma σ₀ σ j := by
  by_cases hj0 : 0 ≤ j
  · simp only [extSigma_def, hj0, ↓reduceIte]; exact h.sigma_pos (by omega)
  · rw [extSigma_of_neg σ₀ σ (not_le.mp hj0)]; have := h.2.1; positivity
theorem IsARpApproxPrefix.extSigma_mono {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {i j : ℤ} (hij : i ≤ j) (hj : j ≤ (K : ℤ) + 1) : extSigma σ₀ σ i ≤ extSigma σ₀ σ j := by
  have hσ₀ : 0 < σ₀ := h.2.1; by_cases hi0 : 0 ≤ i
  · have hj0 : 0 ≤ j := le_trans hi0 hij
    simp only [extSigma_def, hi0, hj0, ↓reduceIte]; exact h.sigma_mono (by omega) (by omega)
  · rw [extSigma_of_neg σ₀ σ (not_le.mp hi0)]; by_cases hj0 : 0 ≤ j
    · simp only [extSigma_def, hj0, ↓reduceIte]
      exact (div_le_self hσ₀.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans
        (h.sigma_ge_init (by omega))
    · rw [extSigma_of_neg σ₀ σ (not_le.mp hj0)]
      exact div_le_div_of_nonneg_left hσ₀.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
theorem IsARpApproxPrefix.extSigma_ge_div_two_pow {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {j : ℤ} (hj_low : -((2 * m - 1 : ℕ) : ℤ) ≤ j) (hj_up : j ≤ (K : ℤ) + 1) :
    σ₀ / (2 : ℝ) ^ (2 * m - 1) ≤ extSigma σ₀ σ j := by
  have hm : 1 ≤ m := h.1
  simpa [extSigma_of_neg σ₀ σ (by omega : -((2 * m - 1 : ℕ) : ℤ) < 0)] using
    h.extSigma_mono hj_low hj_up
/-- Exact step-ratio identity `extStepNorm s j ^ (p + 1) = (σ_{j+1} - σ_j) / σ_j` for `j ≤ K`. -/
theorem IsARpApproxPrefix.extStepNorm_pow_eq_sub_div_extSigma {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {j : ℤ} (hj : j ≤ (K : ℤ)) :
    extStepNorm s j ^ (p + 1) = (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ j := by
  have hσ₀ : 0 < σ₀ := h.2.1; by_cases hj0 : 0 ≤ j
  · let k : ℕ := j.toNat; have hjk : j = (k : ℤ) := (Int.toNat_of_nonneg hj0).symm
    rw [hjk, extStepNorm_natCast, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      extSigma_natCast, extSigma_natCast, (h.2.2.2.2.2.2.2.2 k (by omega)).2.1,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (h.sigma_pos (k := k) (by omega)).ne']
  · have hj_neg : j < 0 := not_le.mp hj0; rw [extStepNorm_of_neg s hj_neg, one_pow]
    by_cases hj1 : j = -1
    · subst hj1; rw [show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by simp, extSigma_natCast,
        h.2.2.2.2.2.2.2.1, extSigma_of_neg σ₀ σ (by omega : (-1 : ℤ) < 0),
        show (-(-1 : ℤ)).toNat = 1 from rfl, pow_one]; field_simp [hσ₀.ne']; ring
    · rw [extSigma_of_neg σ₀ σ (by omega : j + 1 < 0), extSigma_of_neg σ₀ σ hj_neg]
      let r : ℕ := (-(j + 1)).toNat
      rw [show (-(j + 1)).toNat = r from rfl, show (-j).toNat = r + 1 by omega, pow_succ]
      field_simp [hσ₀.ne', (by positivity : (2 : ℝ) ^ r ≠ 0)]; ring
/-- Reindexing identity expressing `xiSeq m p s k` via `extSigma` differences for `k ≤ K + 1`. -/
theorem IsARpApproxPrefix.xiSeq_eq_sum_Icc_extSigma {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K + 1) :
    xiSeq m p s k = ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
      (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ j := by
  have hm : 1 ≤ m := h.1
  rw [xiSeq_def, sum_Icc_sub_nat k (2 * m - 1) (fun j ↦ extStepNorm s j ^ (p + 1)),
    show (k : ℤ) - ((2 * m - 1 : ℕ) : ℤ) = (k : ℤ) - 2 * (m : ℤ) + 1 by omega]
  exact Finset.sum_congr rfl fun j hj ↦
    h.extStepNorm_pow_eq_sub_div_extSigma (by have := Finset.mem_Icc.mp hj; omega)
theorem IsARpApproxTrajectory.sigma_ge_init
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) : σ₀ ≤ σ k := by
  exact (h.isARpApproxPrefix k).sigma_ge_init (Nat.le_succ k)
theorem IsARpApproxTrajectory.sigma_pos
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) : 0 < σ k := by
  exact (h.isARpApproxPrefix k).sigma_pos (Nat.le_succ k)
theorem IsARpApproxTrajectory.sigma_mono
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) {j k : ℕ} (hjk : j ≤ k) :
    σ j ≤ σ k := by exact (h.isARpApproxPrefix k).sigma_mono hjk (Nat.le_succ k)
theorem IsARpApproxTrajectory.extSigma_pos
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (j : ℤ) :
    0 < extSigma σ₀ σ j := by exact (h.isARpApproxPrefix j.toNat).extSigma_pos (by omega)
theorem IsARpApproxTrajectory.extSigma_mono
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) {i j : ℤ} (hij : i ≤ j) :
    extSigma σ₀ σ i ≤ extSigma σ₀ σ j := by
  exact (h.isARpApproxPrefix j.toNat).extSigma_mono hij (by omega)
theorem IsARpApproxTrajectory.extSigma_ge_div_two_pow
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ)
    {j : ℤ} (hj_low : -((2 * m - 1 : ℕ) : ℤ) ≤ j) :
    σ₀ / (2 : ℝ) ^ (2 * m - 1) ≤ extSigma σ₀ σ j := by
  exact (h.isARpApproxPrefix j.toNat).extSigma_ge_div_two_pow hj_low (by omega)
theorem IsARpApproxTrajectory.extStepNorm_pow_eq_sub_div_extSigma
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (j : ℤ) :
    extStepNorm s j ^ (p + 1) = (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ j := by
  exact (h.isARpApproxPrefix j.toNat).extStepNorm_pow_eq_sub_div_extSigma (by omega)
theorem IsARpApproxTrajectory.xiSeq_eq_sum_Icc_extSigma
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    xiSeq m p s k = ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
      (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ j := by
  exact (h.isARpApproxPrefix k).xiSeq_eq_sum_Icc_extSigma (Nat.le_succ k)
end SigmaBounds

/-! ### Section 4: Tensor Error Bound Analysis (Lemma 2.1, `pthbound`) -/

/-- Repaired tensor error constant $\kappa_D = (2m - 1)^p \max(\kappa_C^{m - 1} \kappa_A,
\frac{L_p}{2}(1 + \kappa_C)\kappa_C^{m - 1})^{p + 1}$ (`\label{kappaDdef}`, L452 & L477). -/
noncomputable def kappaD (p m : ℕ) (L_p κ_A κ_C : ℝ) : ℝ :=
  ((2 * m - 1 : ℕ) : ℝ) ^ p *
    (max (κ_C ^ (m - 1) * κ_A) ((L_p / 2) * (1 + κ_C) * κ_C ^ (m - 1))) ^ (p + 1)
theorem kappaD_def (p m : ℕ) (L_p κ_A κ_C : ℝ) :
    kappaD p m L_p κ_A κ_C = ((2 * m - 1 : ℕ) : ℝ) ^ p *
      (max (κ_C ^ (m - 1) * κ_A) ((L_p / 2) * (1 + κ_C) * κ_C ^ (m - 1))) ^ (p + 1) := by rfl
theorem kappaD_nonneg (p m : ℕ) (L_p : ℝ) {κ_A κ_C : ℝ} (hA : 0 ≤ κ_A) (hC : 0 ≤ κ_C) :
    0 ≤ kappaD p m L_p κ_A κ_C := by
  rw [kappaD_def]
  have : 0 ≤ max (κ_C ^ (m - 1) * κ_A) ((L_p / 2) * (1 + κ_C) * κ_C ^ (m - 1)) :=
    le_trans (by positivity) (le_max_left _ _)
  positivity
/-- Step-dependent tensor norm constant (`\label{Tkbound}`, L456). -/
noncomputable def kappaEStep (m k : ℕ) (κ_B κ_C κ_p : ℝ) : ℝ :=
  κ_C ^ (k % m) * (κ_B + κ_p) + (1 + κ_C) * κ_p * ∑ j ∈ Finset.range m, κ_C ^ j
theorem kappaEStep_def (m k : ℕ) (κ_B κ_C κ_p : ℝ) : kappaEStep m k κ_B κ_C κ_p =
    κ_C ^ (k % m) * (κ_B + κ_p) + (1 + κ_C) * κ_p * ∑ j ∈ Finset.range m, κ_C ^ j := by rfl
/-- Uniform tensor norm constant (`\label{Tkbound}`, L456). -/
noncomputable def kappaE (m : ℕ) (κ_B κ_C κ_p : ℝ) : ℝ :=
  κ_C ^ (m - 1) * (κ_B + κ_p) + (1 + κ_C) * κ_p * ∑ j ∈ Finset.range m, κ_C ^ j
theorem kappaE_def (m : ℕ) (κ_B κ_C κ_p : ℝ) : kappaE m κ_B κ_C κ_p =
    κ_C ^ (m - 1) * (κ_B + κ_p) + (1 + κ_C) * κ_p * ∑ j ∈ Finset.range m, κ_C ^ j := by rfl
theorem kappaE_nonneg (m : ℕ) {κ_B κ_C κ_p : ℝ} (hB : 0 ≤ κ_B) (hC : 0 ≤ κ_C) (hp : 0 ≤ κ_p) :
    0 ≤ kappaE m κ_B κ_C κ_p := by
  rw [kappaE_def]; exact add_nonneg (by positivity)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
theorem kappaEStep_le_kappaE {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {κ_B κ_C κ_p : ℝ}
    (hB : 0 ≤ κ_B) (hC : 1 ≤ κ_C) (hp : 0 ≤ κ_p) :
    kappaEStep m k κ_B κ_C κ_p ≤ kappaE m κ_B κ_C κ_p := by
  rw [kappaEStep_def, kappaE_def]
  have hmod : k % m ≤ m - 1 := by have := Nat.mod_lt k (by omega : 0 < m); omega
  exact add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hmod) (by linarith)) _
theorem hasBoundedPthDeriv_nonneg {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {κ_p : ℝ}
    (hp3 : 3 ≤ p) (h5 : HasBoundedPthDeriv f p κ_p) : 0 ≤ κ_p := by
  rw [hasBoundedPthDeriv_iff] at h5; exact (norm_nonneg _).trans (h5 hp3 0)
private lemma pow_sum_le_card_pow_mul_sum_pow {ι : Type*} (S : Finset ι)
    (p : ℕ) {a : ι → ℝ} (ha : ∀ i ∈ S, 0 ≤ a i) :
    (∑ i ∈ S, a i) ^ (p + 1) ≤ (S.card : ℝ) ^ p * ∑ i ∈ S, a i ^ (p + 1) := by
  by_cases hS : S.Nonempty
  · have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    let w : ι → ℝ := fun _ ↦ (S.card : ℝ)⁻¹
    have hw_sum : ∑ i ∈ S, w i = 1 := by
      simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
    have hmean := Real.pow_arith_mean_le_arith_mean_pow S w a
      (fun _ _ ↦ inv_nonneg.mpr hcard.le) hw_sum ha (p + 1)
    simp only [w, ← Finset.mul_sum, mul_pow] at hmean
    calc (∑ i ∈ S, a i) ^ (p + 1)
        = (S.card : ℝ) ^ (p + 1) * ((S.card : ℝ)⁻¹ ^ (p + 1) * (∑ i ∈ S, a i) ^ (p + 1)) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hcard.ne', one_pow, one_mul]
      _ ≤ (S.card : ℝ) ^ (p + 1) * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, a i ^ (p + 1)) :=
            mul_le_mul_of_nonneg_left hmean (pow_nonneg hcard.le (p + 1))
      _ = (S.card : ℝ) ^ p * ∑ i ∈ S, a i ^ (p + 1) := by
            rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ hcard.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
private lemma mod_block_rec_le {m : ℕ} (hm : 1 ≤ m) (κ_C : ℝ) (hC : 0 ≤ κ_C)
    (u c : ℕ → ℝ) (k : ℕ) (hstep : ∀ j, j % m ≠ 0 → j ≤ k → u j ≤ κ_C * u (j - 1) + c (j - 1)) :
    u k ≤ κ_C ^ (k % m) * u (k - k % m) +
      ∑ l ∈ Finset.range (k % m), κ_C ^ (k % m - 1 - l) * c (k - k % m + l) := by
  let r : ℕ := k % m; let km : ℕ := k - r
  have hr_lt : r < m := Nat.mod_lt k (by omega)
  have hkm_add : km + r = k := Nat.sub_add_cancel (Nat.mod_le k m)
  have hkm_div : km = m * (k / m) := by have := Nat.div_add_mod k m; omega
  suffices hrec : ∀ t ≤ r,
      u (km + t) ≤ κ_C ^ t * u km + ∑ l ∈ Finset.range t, κ_C ^ (t - 1 - l) * c (km + l) by
    simpa [r, km, hkm_add] using hrec r le_rfl
  intro t ht; induction t with | zero => simp | succ t ih =>
    have hj1_mod : (km + (t + 1)) % m ≠ 0 := by
      rw [hkm_div, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : t + 1 < m)]; omega
    have hone := hstep (km + (t + 1)) hj1_mod (by omega)
    rw [show km + (t + 1) - 1 = km + t by omega] at hone
    refine hone.trans ((add_le_add_left (mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_le ht).le)
      hC) (c (km + t))).trans_eq ?_)
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_add,
      ← mul_assoc, ← pow_succ', Finset.mul_sum, show ∑ l ∈ Finset.range t,
        κ_C * (κ_C ^ (t - 1 - l) * c (km + l)) = ∑ l ∈ Finset.range t, κ_C ^ (t - l) * c (km + l)
        from Finset.sum_congr rfl fun l hl ↦ by
          have := Finset.mem_range.mp hl
          rw [← mul_assoc, ← pow_succ', show t - 1 - l + 1 = t - l by omega], add_assoc]

section TensorBounds
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ} {L_p κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
  {x s : ℕ → EuclideanSpace ℝ (Fin n)}
  {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ} {σ : ℕ → ℝ}

/-- Linear tensor error bound (intermediate inequality L475 in the proof of Lemma 2.1). -/
theorem IsARpApproxPrefix.norm_tensor_sub_le_sum {K : ℕ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    ‖T k - iteratedFDeriv ℝ p f (x k)‖ ≤
      max (κ_C ^ (m - 1) * κ_A) ((L_p / 2) * (1 + κ_C) * κ_C ^ (m - 1)) *
        ∑ j ∈ Finset.Icc (max (-(m : ℤ)) ((k : ℤ) - 2 * (m : ℤ) + 1)) ((k : ℤ) - 1),
          extStepNorm s j := by
  rcases h with ⟨hm, _, _, _, hA, _, hC, _, hstep⟩; have hLp : 0 ≤ L_p := hlip.1
  let r : ℕ := k % m; let km : ℕ := k - r; have hr_lt : r < m := Nat.mod_lt k (by omega)
  have hkm_add_int : (km : ℤ) + (r : ℤ) = (k : ℤ) := by
    exact_mod_cast Nat.sub_add_cancel (k.mod_le m)
  have hkm_div : km = m * (k / m) := by have := Nat.div_add_mod k m; omega
  have hkm_mod : km % m = 0 := by rw [hkm_div, Nat.mul_mod_right]
  have hk_bd := mod_block_rec_le hm κ_C (by linarith)
    (fun j ↦ ‖T j - iteratedFDeriv ℝ p f (x j)‖) (fun j ↦ (L_p / 2) * (1 + κ_C) * ‖s j‖) k
    fun j hj_mod hjk ↦ by
      have hj_pos : 1 ≤ j := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hj_mod
      have hupd := (isTensorApproxStep_of_mod_ne_zero hj_mod).mp (hstep j (hjk.trans hk)).2.2.2
      have hx_up : x j = x (j - 1) + s (j - 1) := by
        simpa [Nat.sub_add_cancel hj_pos] using (hstep (j - 1) (by omega)).1
      have htri1 : ‖T j - iteratedFDeriv ℝ p f (x j)‖ ≤
          ‖T j - averagedTensor f p (x (j - 1)) (s (j - 1))‖ +
            ‖averagedTensor f p (x (j - 1)) (s (j - 1)) -
              iteratedFDeriv ℝ p f (x (j - 1) + s (j - 1))‖ :=
        hx_up ▸ norm_sub_le_norm_sub_add_norm_sub _ _ _
      have htri2 : ‖T (j - 1) - averagedTensor f p (x (j - 1)) (s (j - 1))‖ ≤
          ‖T (j - 1) - iteratedFDeriv ℝ p f (x (j - 1))‖ +
            ‖averagedTensor f p (x (j - 1)) (s (j - 1)) - iteratedFDeriv ℝ p f (x (j - 1))‖ := by
        rw [norm_sub_rev (averagedTensor f p (x (j - 1)) (s (j - 1)))]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith [norm_averagedTensor_sub_right_le hf hlip (x (j - 1)) (s (j - 1)),
        mul_le_mul_of_nonneg_left (htri2.trans (add_le_add_right
          (norm_averagedTensor_sub_left_le hf hlip (x (j - 1)) (s (j - 1))) _))
          (by linarith : 0 ≤ κ_C)]
  have hkm_bd := ((isTensorApproxStep_of_mod_eq_zero hkm_mod).mp (hstep km (by omega)).2.2.2).trans
    (min_le_left _ _)
  let M : ℝ := max (κ_C ^ (m - 1) * κ_A) ((L_p / 2) * (1 + κ_C) * κ_C ^ (m - 1))
  have hM1 : κ_C ^ r * ‖T km - iteratedFDeriv ℝ p f (x km)‖ ≤
      M * ∑ i ∈ Finset.Icc 1 m, extStepNorm s ((km : ℤ) - (i : ℤ)) :=
    (mul_le_mul (pow_le_pow_right₀ hC (by omega : r ≤ m - 1)) hkm_bd (norm_nonneg _)
      (by positivity)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.sum_nonneg fun _ _ ↦ extStepNorm_nonneg s _))
  have hM2 : ∑ l ∈ Finset.range r, κ_C ^ (r - 1 - l) * ((L_p / 2) * (1 + κ_C) * ‖s (km + l)‖) ≤
      M * ∑ l ∈ Finset.range r, ‖s (km + l)‖ :=
    (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hC (by omega : r - 1 - l ≤ m - 1)) (by positivity)).trans (by
      rw [show ∑ l ∈ Finset.range r, κ_C ^ (m - 1) * ((L_p / 2) * (1 + κ_C) * ‖s (km + l)‖) =
          ((L_p / 2) * (1 + κ_C) * κ_C ^ (m - 1)) * ∑ l ∈ Finset.range r, ‖s (km + l)‖ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hS2 : ∑ l ∈ Finset.range r, ‖s (km + l)‖ =
      ∑ j ∈ Finset.Icc (km : ℤ) ((k : ℤ) - 1), extStepNorm s j :=
    Finset.sum_nbij' (fun l : ℕ ↦ (km : ℤ) + (l : ℤ)) (fun j : ℤ ↦ (j - (km : ℤ)).toNat)
      (fun l hl ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hl; omega))
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun l hl ↦ by have := Finset.mem_range.mp hl; omega)
      (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) fun l _ ↦ by
        rw [show (km : ℤ) + (l : ℤ) = ((km + l : ℕ) : ℤ) by push_cast; ring, extStepNorm_natCast]
  have hdisj : Disjoint (Finset.Icc ((km : ℤ) - (m : ℤ)) ((km : ℤ) - 1))
      (Finset.Icc (km : ℤ) ((k : ℤ) - 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have := Finset.mem_Icc.mp hj1; have := Finset.mem_Icc.mp hj2; omega
  have hunion : Finset.Icc ((km : ℤ) - (m : ℤ)) ((km : ℤ) - 1) ∪
      Finset.Icc (km : ℤ) ((k : ℤ) - 1) = Finset.Icc ((km : ℤ) - (m : ℤ)) ((k : ℤ) - 1) := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hlow : max (-(m : ℤ)) ((k : ℤ) - 2 * (m : ℤ) + 1) ≤ (km : ℤ) - (m : ℤ) := by
    refine max_le ?_ (by omega); by_cases hkm0 : km = 0
    · omega
    · have hkm_ge : m ≤ km := hkm_div ▸ Nat.le_mul_of_pos_right m
        (Nat.pos_of_ne_zero fun h0 ↦ hkm0 (by rw [hkm_div, h0, mul_zero]))
      omega
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  calc ‖T k - iteratedFDeriv ℝ p f (x k)‖
      ≤ M * ∑ i ∈ Finset.Icc 1 m, extStepNorm s ((km : ℤ) - (i : ℤ)) +
          M * ∑ l ∈ Finset.range r, ‖s (km + l)‖ := hk_bd.trans (add_le_add hM1 hM2)
    _ = M * ∑ j ∈ Finset.Icc ((km : ℤ) - (m : ℤ)) ((k : ℤ) - 1), extStepNorm s j := by
        rw [← mul_add, sum_Icc_sub_nat km m (extStepNorm s), hS2, ← Finset.sum_union hdisj, hunion]
    _ ≤ M * ∑ j ∈ Finset.Icc (max (-(m : ℤ)) ((k : ℤ) - 2 * (m : ℤ) + 1)) ((k : ℤ) - 1),
          extStepNorm s j := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_left hlow) fun _ _ _ ↦ extStepNorm_nonneg s _) hM_nn
/-- Lemma 2.1, Part 1 (`pthbound`, `\label{condTkapprox}`, L448). -/
theorem IsARpApproxPrefix.norm_tensor_sub_pow_le_sum {K : ℕ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    ‖T k - iteratedFDeriv ℝ p f (x k)‖ ^ (p + 1) ≤ kappaD p m L_p κ_A κ_C *
      ∑ j ∈ Finset.Icc (max (-(m : ℤ)) ((k : ℤ) - 2 * (m : ℤ) + 1)) ((k : ℤ) - 1),
        extStepNorm s j ^ (p + 1) := by
  have hm : 1 ≤ m := h.1; have hA : 0 ≤ κ_A := h.2.2.2.2.1; have hC : 1 ≤ κ_C := h.2.2.2.2.2.2.1
  let S := Finset.Icc (max (-(m : ℤ)) ((k : ℤ) - 2 * (m : ℤ) + 1)) ((k : ℤ) - 1)
  have hS_card : S.card ≤ 2 * m - 1 :=
    (Finset.card_le_card (Finset.Icc_subset_Icc_left (le_max_right _ _))).trans_eq (by simp; omega)
  let M : ℝ := max (κ_C ^ (m - 1) * κ_A) ((L_p / 2) * (1 + κ_C) * κ_C ^ (m - 1))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (h.norm_tensor_sub_le_sum hf hlip hk) (p + 1)
  rw [mul_pow] at hpow
  have hconv := pow_sum_le_card_pow_mul_sum_pow S p (fun j _ ↦ extStepNorm_nonneg s j)
  have hcard_pow : (S.card : ℝ) ^ p ≤ ((2 * m - 1 : ℕ) : ℝ) ^ p :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hS_card) p
  calc ‖T k - iteratedFDeriv ℝ p f (x k)‖ ^ (p + 1)
      ≤ M ^ (p + 1) * ((S.card : ℝ) ^ p * ∑ j ∈ S, extStepNorm s j ^ (p + 1)) :=
        hpow.trans (mul_le_mul_of_nonneg_left hconv (pow_nonneg hM_nn _))
    _ ≤ M ^ (p + 1) * (((2 * m - 1 : ℕ) : ℝ) ^ p * ∑ j ∈ S, extStepNorm s j ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_pow
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (extStepNorm_nonneg s _) _)) (pow_nonneg hM_nn _)
    _ = kappaD p m L_p κ_A κ_C * ∑ j ∈ S, extStepNorm s j ^ (p + 1) := by rw [kappaD_def]; ring
/-- Relation `\label{Tkxikrelation}` (L504):
`‖T k - ∇_x^p f(x_k)‖ ^ (p + 1) ≤ κ_D * xiSeq m p s k`. -/
theorem IsARpApproxPrefix.norm_tensor_sub_pow_le_xiSeq {K : ℕ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    ‖T k - iteratedFDeriv ℝ p f (x k)‖ ^ (p + 1) ≤ kappaD p m L_p κ_A κ_C * xiSeq m p s k := by
  have hm : 1 ≤ m := h.1; refine (h.norm_tensor_sub_pow_le_sum hf hlip hk).trans ?_
  rw [xiSeq_def, sum_Icc_sub_nat k (2 * m - 1) (fun j ↦ extStepNorm s j ^ (p + 1)),
    show (k : ℤ) - ((2 * m - 1 : ℕ) : ℤ) = (k : ℤ) - 2 * (m : ℤ) + 1 by omega]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (le_max_right _ _))
      fun _ _ _ ↦ pow_nonneg (extStepNorm_nonneg s _) _)
    (kappaD_nonneg p m L_p h.2.2.2.2.1 (by linarith [h.2.2.2.2.2.2.1]))
/-- Lemma 2.1, Part 2 (`pthbound`, `\label{Tkbound}`, L456):
`‖T k‖ ≤ kappaEStep m k κ_B κ_C κ_p`. -/
theorem IsARpApproxPrefix.norm_tensor_le_kappaEStep (hp3 : 3 ≤ p) {K : ℕ}
    (hf : ContDiff ℝ p f) (h5 : HasBoundedPthDeriv f p κ_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    ‖T k‖ ≤ kappaEStep m k κ_B κ_C κ_p := by
  rcases h with ⟨hm, _, _, _, _, _, hC, _, hstep⟩
  have hκp : 0 ≤ κ_p := hasBoundedPthDeriv_nonneg hp3 h5
  let r : ℕ := k % m; let km : ℕ := k - r; have hr_lt : r < m := Nat.mod_lt k (by omega)
  have hkm_div : km = m * (k / m) := by have := Nat.div_add_mod k m; omega
  have hkm_mod : km % m = 0 := by rw [hkm_div, Nat.mul_mod_right]
  have hkm_bd : ‖T km‖ ≤ κ_B + κ_p := by
    have h1 := ((isTensorApproxStep_of_mod_eq_zero hkm_mod).mp
      (hstep km (by omega)).2.2.2).trans (min_le_right _ _)
    have h5' := h5; rw [hasBoundedPthDeriv_iff] at h5'
    linarith [h5' hp3 (x km), norm_sub_norm_le (T km) (iteratedFDeriv ℝ p f (x km))]
  have hk_bd := mod_block_rec_le hm κ_C (by linarith) (fun j ↦ ‖T j‖)
    (fun _ ↦ (1 + κ_C) * κ_p) k fun j hj_mod hjk ↦ by
      have hupd := (isTensorApproxStep_of_mod_ne_zero hj_mod).mp (hstep j (hjk.trans hk)).2.2.2
      have hav := norm_averagedTensor_le hp3 hf h5 (x (j - 1)) (s (j - 1))
      have htri1 := norm_sub_norm_le (T j) (averagedTensor f p (x (j - 1)) (s (j - 1)))
      have htri2 := norm_sub_le (T (j - 1)) (averagedTensor f p (x (j - 1)) (s (j - 1)))
      linarith [mul_le_mul_of_nonneg_left (htri2.trans (add_le_add_right hav _))
        (by linarith : 0 ≤ κ_C)]
  have hsum_eq : ∑ l ∈ Finset.range r, κ_C ^ (r - 1 - l) * ((1 + κ_C) * κ_p) =
      (1 + κ_C) * κ_p * ∑ j ∈ Finset.range r, κ_C ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_nbij' (fun l ↦ r - 1 - l) (fun j ↦ r - 1 - j)
      (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega))
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun l hl ↦ by have := Finset.mem_range.mp hl; omega)
      (fun j hj ↦ by have := Finset.mem_range.mp hj; omega) (fun _ _ ↦ mul_comm _ _)
  rw [kappaEStep_def]
  exact hk_bd.trans (add_le_add (mul_le_mul_of_nonneg_left hkm_bd (by positivity))
    (hsum_eq.le.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_lt.le)
        fun _ _ _ ↦ by positivity) (by positivity))))
/-- Uniform bound `‖T k‖ ≤ kappaE m κ_B κ_C κ_p` when `3 ≤ p` and Assumption 5 holds. -/
theorem IsARpApproxPrefix.norm_tensor_le_kappaE (hp3 : 3 ≤ p) {K : ℕ}
    (hf : ContDiff ℝ p f) (h5 : HasBoundedPthDeriv f p κ_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    ‖T k‖ ≤ kappaE m κ_B κ_C κ_p := by
  exact (h.norm_tensor_le_kappaEStep hp3 hf h5 hk).trans
    (kappaEStep_le_kappaE h.1 k h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 (hasBoundedPthDeriv_nonneg hp3 h5))
theorem IsARpApproxTrajectory.norm_tensor_sub_le_sum
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    ‖T k - iteratedFDeriv ℝ p f (x k)‖ ≤
      max (κ_C ^ (m - 1) * κ_A) ((L_p / 2) * (1 + κ_C) * κ_C ^ (m - 1)) *
        ∑ j ∈ Finset.Icc (max (-(m : ℤ)) ((k : ℤ) - 2 * (m : ℤ) + 1)) ((k : ℤ) - 1),
          extStepNorm s j := by
  exact (h.isARpApproxPrefix k).norm_tensor_sub_le_sum hf hlip le_rfl
theorem IsARpApproxTrajectory.norm_tensor_sub_pow_le_sum
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    ‖T k - iteratedFDeriv ℝ p f (x k)‖ ^ (p + 1) ≤ kappaD p m L_p κ_A κ_C *
      ∑ j ∈ Finset.Icc (max (-(m : ℤ)) ((k : ℤ) - 2 * (m : ℤ) + 1)) ((k : ℤ) - 1),
        extStepNorm s j ^ (p + 1) := by
  exact (h.isARpApproxPrefix k).norm_tensor_sub_pow_le_sum hf hlip le_rfl
theorem IsARpApproxTrajectory.norm_tensor_sub_pow_le_xiSeq
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    ‖T k - iteratedFDeriv ℝ p f (x k)‖ ^ (p + 1) ≤ kappaD p m L_p κ_A κ_C * xiSeq m p s k := by
  exact (h.isARpApproxPrefix k).norm_tensor_sub_pow_le_xiSeq hf hlip le_rfl
theorem IsARpApproxTrajectory.norm_tensor_le_kappaEStep (hp3 : 3 ≤ p)
    (hf : ContDiff ℝ p f) (h5 : HasBoundedPthDeriv f p κ_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    ‖T k‖ ≤ kappaEStep m k κ_B κ_C κ_p := by
  exact (h.isARpApproxPrefix k).norm_tensor_le_kappaEStep hp3 hf h5 le_rfl
theorem IsARpApproxTrajectory.norm_tensor_le_kappaE (hp3 : 3 ≤ p)
    (hf : ContDiff ℝ p f) (h5 : HasBoundedPthDeriv f p κ_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    ‖T k‖ ≤ kappaE m κ_B κ_C κ_p := by
  exact (h.isARpApproxPrefix k).norm_tensor_le_kappaE hp3 hf h5 le_rfl
end TensorBounds

end Papers.arxiv_2509_07580
