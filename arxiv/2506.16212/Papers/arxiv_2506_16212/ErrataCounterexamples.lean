module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohsan Raza, Nikola Tuneski, "The Third Hankel determinant for inverse coefficients of bounded
turning functions", arXiv:2506.16212 (v1), https://arxiv.org/abs/2506.16212. Original paper
copyright (c) 2025 Mohsan Raza, Nikola Tuneski, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.UnivalentFunctions.BoundedTurning
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Errata Counterexamples and Literal Disproofs for Raza–Tuneski

Formalizes compiling counterexamples and explicit negated-universal disproofs for the two
source discrepancies in Raza–Tuneski (`arXiv:2506.16212v1`): the literal $\mathcal{S}^\ast$
hypothesis typo in Theorem 2.1 (`H31_inverse_bounded_turning.tex:217-223`) and the unrotated
`1 - t₁²` proof-step display, using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_16212.koebeFun_counterexample_boundedTurning_bound`,
  `Papers.arxiv_2506_16212.koebeFun_counterexample_invFunOn_bound`: Koebe counterexamples
  showing `Complex.koebeFun ∈ Complex.IsStarlikeOfOrder 0` and `Complex.IsSchlicht`, yet
  `44 / 135 < ‖H₃(1)(k⁻¹)‖ = 1` for both `Complex.localInvZero` and `Function.invFunOn`.
- `Papers.arxiv_2506_16212.not_forall_isStarlikeOfOrder_zero_norm_taylorHankelDet_localInvZero_le`
  and
  `Papers.arxiv_2506_16212.not_forall_isStarlikeOfOrder_zero_norm_taylorHankelDet_invFunOn_le`:
  explicit negated-universal disproofs refuting the literal $\mathcal{S}^\ast$ statement of
  Theorem 2.1.
- `Papers.arxiv_2506_16212.exists_isNoshiroWarschawski_literal_one_sub_sq_ne`: compiling
  counterexample on a genuine `f ∈ Complex.IsNoshiroWarschawski` showing that the unrotated
  `1 - t₁²` expression in the coefficient expansion disagrees with `8640 * H₃(1)(f⁻¹)` for every
  parameter tuple `(t₁, t₂, t₃, t₄)` witnessing the fourth-order Carathéodory parameterization.

## Source correspondence

In `H31_inverse_bounded_turning.tex` (`arXiv:2506.16212v1`):

- Theorem 2.1 (`\label{th1}`, lines 217–223, literal $\mathcal{S}^\ast$
  refutations):
  `Papers.arxiv_2506_16212.koebeFun_counterexample_boundedTurning_bound`,
  `Papers.arxiv_2506_16212.koebeFun_counterexample_invFunOn_bound`,
  `Papers.arxiv_2506_16212.not_forall_isStarlikeOfOrder_zero_norm_taylorHankelDet_localInvZero_le`
  and
  `Papers.arxiv_2506_16212.not_forall_isStarlikeOfOrder_zero_norm_taylorHankelDet_invFunOn_le`.
- Proof of Theorem 2.1 (unrotated `1 - t₁²` coefficient expansion counterexample):
  `Papers.arxiv_2506_16212.exists_isNoshiroWarschawski_literal_one_sub_sq_ne`.

## Formalization Notes

See `README.md#formalization-notes`: Theorem 2.1's literal $\mathcal{S}^\ast$ statement
hypothesis is refuted via `Complex.koebeFun` (the intended domain is the bounded turning class
$\mathcal{R}$, `Complex.IsNoshiroWarschawski`), and the unrotated `1 - t₁²` proof-step display
is refuted by an explicit Carathéodory witness (the repaired term is `1 - ‖t₁‖ ^ 2`).
-/

public section

namespace Papers.arxiv_2506_16212

open Complex Filter Metric Set Topology

/-! ### Compiling counterexamples for source discrepancies -/

section ErrataCounterexamples

/-- Counterexample showing `Complex.IsStarlikeOfOrder 0` does not satisfy `‖H₃(1)(f⁻¹)‖ ≤ 44 / 135`:
`Complex.koebeFun` belongs to `Complex.IsStarlikeOfOrder 0` and `Complex.IsSchlicht`, yet
`‖taylorHankelDet (localInvZero koebeFun) 3 1‖ = 1 > 44 / 135`. -/
theorem koebeFun_counterexample_boundedTurning_bound :
    IsStarlikeOfOrder 0 koebeFun ∧ IsSchlicht koebeFun ∧
      (44 / 135 : ℝ) < ‖taylorHankelDet (localInvZero koebeFun) 3 1‖ := by
  refine ⟨isStarlikeOfOrder_zero_koebeFun, isSchlicht_koebeFun, ?_⟩
  rw [taylorHankelDet_localInvZero_koebeFun_three_one, norm_one]
  norm_num

/-- Global-inverse version of the Koebe counterexample on `Complex.IsStarlikeOfOrder 0`. -/
theorem koebeFun_counterexample_invFunOn_bound :
    IsStarlikeOfOrder 0 koebeFun ∧ IsSchlicht koebeFun ∧
      (44 / 135 : ℝ) < ‖taylorHankelDet (Function.invFunOn koebeFun (Metric.ball 0 1)) 3 1‖ := by
  refine ⟨isStarlikeOfOrder_zero_koebeFun, isSchlicht_koebeFun, ?_⟩
  rw [isSchlicht_koebeFun.taylorHankelDet_invFunOn_three_one,
    taylorHankelDet_localInvZero_koebeFun_three_one, norm_one]
  norm_num

/-- Negated-universal disproof refuting the literal starlike bound
`‖H₃(1)(localInvZero f)‖ ≤ 44 / 135` over `Complex.IsStarlikeOfOrder 0`. -/
theorem not_forall_isStarlikeOfOrder_zero_norm_taylorHankelDet_localInvZero_le :
    ¬ ∀ f : ℂ → ℂ, IsStarlikeOfOrder 0 f →
      ‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 44 / 135 := by
  intro h
  exact not_le.mpr koebeFun_counterexample_boundedTurning_bound.2.2
    (h koebeFun koebeFun_counterexample_boundedTurning_bound.1)

/-- Negated-universal disproof refuting the literal starlike bound
`‖H₃(1)(Function.invFunOn f (Metric.ball 0 1))‖ ≤ 44 / 135` over `Complex.IsStarlikeOfOrder 0`. -/
theorem not_forall_isStarlikeOfOrder_zero_norm_taylorHankelDet_invFunOn_le :
    ¬ ∀ f : ℂ → ℂ, IsStarlikeOfOrder 0 f →
      ‖taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ ≤ 44 / 135 := by
  intro h
  exact not_le.mpr koebeFun_counterexample_invFunOn_bound.2.2
    (h koebeFun koebeFun_counterexample_invFunOn_bound.1)

private lemma literalCounterexample_psi_spec :
    let ψ : ℂ → ℂ := fun z ↦
      ((1 / 2 : ℂ) * z ^ 2 - (-((1 / 2 : ℂ) * I))) /
        (1 - starRingEnd ℂ (-((1 / 2 : ℂ) * I)) * ((1 / 2 : ℂ) * z ^ 2))
    DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
      Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) ∧
      ψ 0 = (1 / 2 : ℂ) * I ∧
      taylorCoeffZero ψ 1 = 0 ∧
      taylorCoeffZero ψ 2 = 3 / 8 ∧
      taylorCoeffZero ψ 3 = 0 := by
  let a₁ : ℂ := (1 / 2 : ℂ) * I
  let ω₁ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z ^ 2
  let M : ℂ → ℂ := fun w ↦ (w - (-a₁)) / (1 - starRingEnd ℂ (-a₁) * w)
  let ψ : ℂ → ℂ := fun z ↦ M (ω₁ z)
  have ha₁_norm : ‖-a₁‖ < 1 := by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    norm_num
  have hω₁_diff : DifferentiableOn ℂ ω₁ (Metric.ball 0 1) :=
    (differentiableOn_const (1 / 2 : ℂ)).mul (differentiableOn_id.pow 2)
  have hω₁_maps : Set.MapsTo ω₁ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp only [ω₁]
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
  have hM_diff : DifferentiableOn ℂ M (Metric.ball 0 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha₁_norm
  have hM_maps : Set.MapsTo M (Metric.ball 0 1) (Metric.ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha₁_norm
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := hM_diff.comp hω₁_diff hω₁_maps
  have hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := hM_maps.comp hω₁_maps
  have hψ_an : AnalyticAt ℂ ψ 0 :=
    hψ_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hDψ_an : AnalyticAt ℂ (fun z ↦ 1 - (1 / 2 : ℂ) * I * ((1 / 2 : ℂ) * z ^ 2)) 0 := by
    fun_prop
  have hψ_mul_ev :
      (fun z ↦ (1 - (1 / 2 : ℂ) * I * ((1 / 2 : ℂ) * z ^ 2)) * ψ z) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ (1 / 2 : ℂ) * I + (1 / 2 : ℂ) * z ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hnorm : ‖(1 / 2 : ℂ) * I * ((1 / 2 : ℂ) * z ^ 2)‖ < 1 := by
      simp only [norm_mul, norm_pow, Complex.norm_I, mul_one,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
    have hden : 1 - (1 / 2 : ℂ) * I * ((1 / 2 : ℂ) * z ^ 2) ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one hnorm).ne_zero
    have hconj : starRingEnd ℂ (-a₁) = (1 / 2 : ℂ) * I := by
      rw [show -a₁ = (((-(1 / 2 : ℝ) : ℝ) : ℂ) * I) by dsimp only [a₁]; push_cast; ring,
        map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    dsimp only [ψ, M, ω₁]
    rw [sub_neg_eq_add, hconj, add_comm ((1 / 2 : ℂ) * z ^ 2) a₁, mul_div_cancel₀ _ hden]
  have hψ_rec : ∀ n : ℕ, 1 ≤ n →
      taylorCoeffZero ψ n =
        taylorCoeffZero (fun z ↦ (1 / 2 : ℂ) * I + (1 / 2 : ℂ) * z ^ 2) n -
          ∑ k ∈ Finset.Ico 1 (n + 1),
            taylorCoeffZero (fun z ↦ 1 - (1 / 2 : ℂ) * I * ((1 / 2 : ℂ) * z ^ 2)) k *
              taylorCoeffZero ψ (n - k) :=
    fun n _ ↦ taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hDψ_an hψ_an (by simp) hψ_mul_ev n
  have hψ0 : ψ 0 = (1 / 2 : ℂ) * I := by simp [ψ, M, ω₁, a₁]
  have hN1 : taylorCoeffZero (fun z ↦ (1 / 2 : ℂ) * I + (1 / 2 : ℂ) * z ^ 2) 1 = 0 := by
    rw [taylorCoeffZero_def, iteratedDeriv_const_add (by decide : 0 < 1),
      iteratedDeriv_const_mul_field, iteratedDeriv_pow]; simp
  have hN2 : taylorCoeffZero (fun z ↦ (1 / 2 : ℂ) * I + (1 / 2 : ℂ) * z ^ 2) 2 = 1 / 2 := by
    rw [taylorCoeffZero_def, iteratedDeriv_const_add (by decide : 0 < 2),
      iteratedDeriv_const_mul_field, iteratedDeriv_pow]; simp [Nat.factorial]
  have hN3 : taylorCoeffZero (fun z ↦ (1 / 2 : ℂ) * I + (1 / 2 : ℂ) * z ^ 2) 3 = 0 := by
    rw [taylorCoeffZero_def, iteratedDeriv_const_add (by decide : 0 < 3),
      iteratedDeriv_const_mul_field, iteratedDeriv_pow]; simp
  have hD1 : taylorCoeffZero (fun z ↦ 1 - (1 / 2 : ℂ) * I * ((1 / 2 : ℂ) * z ^ 2)) 1 = 0 := by
    simp only [taylorCoeffZero_def, sub_eq_add_neg]
    rw [iteratedDeriv_const_add (by decide : 0 < 1), iteratedDeriv_fun_neg,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_pow]; simp
  have hD2 : taylorCoeffZero (fun z ↦ 1 - (1 / 2 : ℂ) * I * ((1 / 2 : ℂ) * z ^ 2)) 2 =
      -(1 / 4 : ℂ) * I := by
    simp only [taylorCoeffZero_def, sub_eq_add_neg]
    rw [iteratedDeriv_const_add (by decide : 0 < 2), iteratedDeriv_fun_neg,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    simp [Nat.factorial]; ring
  have hD3 : taylorCoeffZero (fun z ↦ 1 - (1 / 2 : ℂ) * I * ((1 / 2 : ℂ) * z ^ 2)) 3 = 0 := by
    simp only [taylorCoeffZero_def, sub_eq_add_neg]
    rw [iteratedDeriv_const_add (by decide : 0 < 3), iteratedDeriv_fun_neg,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_pow]; simp
  have hψ1 : taylorCoeffZero ψ 1 = 0 := by
    have hr := hψ_rec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, hN1, hD1, zero_mul, sub_zero] at hr
    exact hr
  have hψ2 : taylorCoeffZero ψ 2 = 3 / 8 := by
    have hr := hψ_rec 2 (by decide)
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, taylorCoeffZero_zero, hN2, hD1,
      hD2, hψ0, zero_mul, zero_add] at hr
    rw [hr]; linear_combination (1 / 8 : ℂ) * I_sq
  have hψ3 : taylorCoeffZero ψ 3 = 0 := by
    have hr := hψ_rec 3 (by decide)
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hN3, hD1, hD2, hD3, hψ1, zero_mul, mul_zero, add_zero, sub_zero] at hr
    exact hr
  exact ⟨hψ_diff, hψ_maps, hψ0, hψ1, hψ2, hψ3⟩

private lemma exists_literalOneSubSq_witness :
    ∃ f : ℂ → ℂ, IsNoshiroWarschawski f ∧
      taylorCoeffZero (deriv f) 1 = I ∧
      taylorCoeffZero (deriv f) 2 = -(1 / 2 : ℂ) ∧
      taylorCoeffZero (deriv f) 3 = (3 / 4 : ℂ) - (1 / 4 : ℂ) * I ∧
      taylorCoeffZero (deriv f) 4 = (1 / 8 : ℂ) + (3 / 4 : ℂ) * I := by
  let ψ : ℂ → ℂ := fun z ↦
    ((1 / 2 : ℂ) * z ^ 2 - (-((1 / 2 : ℂ) * I))) /
      (1 - starRingEnd ℂ (-((1 / 2 : ℂ) * I)) * ((1 / 2 : ℂ) * z ^ 2))
  obtain ⟨hψ_diff, hψ_maps, hψ0, hψ1, hψ2, hψ3⟩ := literalCounterexample_psi_spec
  let ω₀ : ℂ → ℂ := fun z ↦ z * ψ z
  have hω₀_diff : DifferentiableOn ℂ ω₀ (Metric.ball 0 1) := differentiableOn_id.mul hψ_diff
  have hω₀_maps : Set.MapsTo ω₀ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    have hm : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp only [ω₀]
    rw [norm_mul]
    nlinarith [norm_nonneg z, norm_nonneg (ψ z)]
  let p : ℂ → ℂ := cayleyCaratheodoryKernel ∘ ω₀
  have hp_car : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_iff.mpr
      ⟨isCaratheodoryOnDisc_cayleyCaratheodoryKernel.comp_mapsTo hω₀_diff hω₀_maps,
        by simp [p, ω₀]⟩
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp_car).1).1
  obtain ⟨F₀, hF₀⟩ := hp_diff.isExactOn_ball
  let f : ℂ → ℂ := fun z ↦ F₀ z - F₀ 0
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (p z) z :=
    fun z hz ↦ (hF₀ z hz).sub_const (F₀ 0)
  have hf_nw : IsNoshiroWarschawski f := by
    rw [isNoshiroWarschawski_iff_deriv_re_pos]
    refine ⟨isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt,
        sub_self _, by rw [(hf_deriv 0 (mem_ball_self one_pos)).deriv,
          (isNormalizedCaratheodory_iff.mp hp_car).2]⟩,
      fun z hz ↦ ?_⟩
    rw [(hf_deriv z hz).deriv]
    exact hp_car.re_pos hz
  have hψ_an : AnalyticAt ℂ ψ 0 :=
    hψ_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hω₀_an : AnalyticAt ℂ ω₀ 0 :=
    hω₀_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hp_an : AnalyticAt ℂ p 0 :=
    hp_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD_an : AnalyticAt ℂ (fun z ↦ 1 - ω₀ z) 0 := analyticAt_const.sub hω₀_an
  have hev_p : (fun z ↦ (1 - ω₀ z) * p z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω₀ z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h1ω : 1 - ω₀ z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω₀_maps hz))).ne_zero
    dsimp only [p, Function.comp_apply]
    rw [cayleyCaratheodoryKernel_apply, mul_div_cancel₀ _ h1ω]
  have hp_rec : ∀ n : ℕ, 1 ≤ n →
      taylorCoeffZero p n =
        taylorCoeffZero ω₀ n +
          ∑ k ∈ Finset.Ico 1 (n + 1), taylorCoeffZero ω₀ k * taylorCoeffZero p (n - k) := by
    intro n hn
    have hr := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hp_an
      (by simp [ω₀]) hev_p n
    have hN : taylorCoeffZero (fun z ↦ 1 + ω₀ z) n = taylorCoeffZero ω₀ n := by
      simp only [taylorCoeffZero_def, iteratedDeriv_const_add hn]
    have hD : ∀ k : ℕ, 1 ≤ k →
        taylorCoeffZero (fun z ↦ 1 - ω₀ z) k = -taylorCoeffZero ω₀ k := fun k hk ↦ by
      simp only [taylorCoeffZero_def, sub_eq_add_neg, iteratedDeriv_const_add hk,
        iteratedDeriv_fun_neg]; ring
    rw [hN] at hr
    rw [hr, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hD k (Finset.mem_Ico.mp hk).1, neg_mul, neg_neg]
  have hω0_shift : ∀ n : ℕ, taylorCoeffZero ω₀ (n + 1) = taylorCoeffZero ψ n :=
    fun n ↦ taylorCoeffZero_id_mul hψ_an n
  have hω0_1 : taylorCoeffZero ω₀ 1 = (1 / 2 : ℂ) * I := by
    rw [hω0_shift 0, taylorCoeffZero_zero]; exact hψ0
  have hω0_2 : taylorCoeffZero ω₀ 2 = 0 := by rw [hω0_shift 1]; exact hψ1
  have hω0_3 : taylorCoeffZero ω₀ 3 = 3 / 8 := by rw [hω0_shift 2]; exact hψ2
  have hω0_4 : taylorCoeffZero ω₀ 4 = 0 := by rw [hω0_shift 3]; exact hψ3
  have hp0 : taylorCoeffZero p 0 = 1 := by
    simp [taylorCoeffZero_zero, (isNormalizedCaratheodory_iff.mp hp_car).2]
  have hp1 : taylorCoeffZero p 1 = I := by
    have hr := hp_rec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, hp0, hω0_1] at hr
    rw [hr]; ring
  have hp2 : taylorCoeffZero p 2 = -(1 / 2 : ℂ) := by
    have hr := hp_rec 2 (by decide)
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hp0, hp1, hω0_1, hω0_2] at hr
    rw [hr]; linear_combination (1 / 2 : ℂ) * I_sq
  have hp3 : taylorCoeffZero p 3 = (3 / 4 : ℂ) - (1 / 4 : ℂ) * I := by
    have hr := hp_rec 3 (by decide)
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self, hp0, hp1,
      hp2, hω0_1, hω0_2, hω0_3] at hr
    rw [hr]; ring
  have hp4 : taylorCoeffZero p 4 = (1 / 8 : ℂ) + (3 / 4 : ℂ) * I := by
    have hr := hp_rec 4 (by decide)
    rw [show Finset.Ico 1 (4 + 1) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hr
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
      show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_self, hp0, hp1, hp2, hp3, hω0_1, hω0_2, hω0_3,
      hω0_4] at hr
    rw [hr]; linear_combination -(1 / 8 : ℂ) * I_sq
  have hev_df : deriv f =ᶠ[𝓝 (0 : ℂ)] p := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact (hf_deriv z hz).deriv
  have hdf_eq : ∀ n : ℕ, taylorCoeffZero (deriv f) n = taylorCoeffZero p n := fun n ↦ by
    simp only [taylorCoeffZero_def, hev_df.iteratedDeriv_eq n]
  exact ⟨f, hf_nw, by rw [hdf_eq 1, hp1], by rw [hdf_eq 2, hp2], by rw [hdf_eq 3, hp3],
    by rw [hdf_eq 4, hp4]⟩

/-- Compiling counterexample to the unrotated `1 - t₁²` display: there exists
`f ∈ Complex.IsNoshiroWarschawski` whose Carathéodory derivative forces
`(t₁, t₂, t₃, t₄) = (I / 2, 0, 1 / 2, 0)` uniquely, at which the literal `1 - t₁²` expression
disagrees with `8640 * taylorHankelDet (localInvZero f) 3 1`. -/
theorem exists_isNoshiroWarschawski_literal_one_sub_sq_ne :
    ∃ f : ℂ → ℂ, IsNoshiroWarschawski f ∧
      ∀ t₁ t₂ t₃ t₄ : ℂ, ‖t₁‖ ≤ 1 → ‖t₂‖ ≤ 1 → ‖t₃‖ ≤ 1 → ‖t₄‖ ≤ 1 →
        taylorCoeffZero (deriv f) 1 = 2 * t₁ →
        taylorCoeffZero (deriv f) 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ →
        taylorCoeffZero (deriv f) 3 =
          2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
            2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
            2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ →
        taylorCoeffZero (deriv f) 4 =
          2 * t₁ ^ 4 +
            2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
              (3 * t₁ ^ 2 + starRingEnd ℂ t₁ ^ 2 * t₂ ^ 2 -
                3 * ((‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ + t₂) * t₂ +
            2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
              (2 * t₁ - 2 * starRingEnd ℂ t₁ * t₂ - starRingEnd ℂ t₂ * t₃) * t₃ +
            2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
              ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) * t₄ →
        8640 * taylorHankelDet (localInvZero f) 3 1 ≠
          208 * t₁ ^ 6 +
            16 * t₂ * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
              (-132 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((50 - 41 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ -
                4 * ((35 * ‖t₁‖ ^ 4 - 61 * ‖t₁‖ ^ 2 + 44 : ℝ) : ℂ) * t₂ ^ 2 +
                9 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3) -
            288 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
              (((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
                2 * ((3 + ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 3 * t₁ ^ 3) * t₃ -
            144 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
              ((1 - t₁ ^ 2) * ((‖t₂‖ ^ 2 + 15 : ℝ) : ℂ) -
                8 * t₁ ^ 2 * starRingEnd ℂ t₂) * t₃ ^ 2 +
            1152 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
              ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) *
              (2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ - t₁ ^ 2) * t₄ := by
  obtain ⟨f, hf_nw, h1, h2, h3, h4⟩ := exists_literalOneSubSq_witness
  have hfA := (isNoshiroWarschawski_iff.mp hf_nw).1
  refine ⟨f, hf_nw, fun t₁ t₂ t₃ t₄ _ _ _ _ hc1 hc2 hc3 hc4 hlit ↦ ?_⟩
  rw [h1] at hc1
  have ht1_eq : t₁ = (1 / 2 : ℂ) * I := by linear_combination -hc1 / 2
  subst ht1_eq
  have hn1 : ‖(1 / 2 : ℂ) * I‖ ^ 2 = (1 / 4 : ℝ) := by
    rw [norm_mul, Complex.norm_I, mul_one, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    norm_num
  rw [h2, hn1] at hc2
  have ht2_eq : t₂ = 0 := by
    push_cast at hc2
    have hsq : ((1 / 2 : ℂ) * I) ^ 2 = -(1 / 4 : ℂ) := by linear_combination (1 / 4 : ℂ) * I_sq
    rw [hsq] at hc2
    linear_combination -hc2 * 2 / 3
  subst ht2_eq
  have hn2 : ‖(0 : ℂ)‖ ^ 2 = 0 := by simp
  rw [h3, hn1, hn2] at hc3
  have ht3_eq : t₃ = 1 / 2 := by
    have hcube : ((1 / 2 : ℂ) * I) ^ 3 = -(1 / 8 : ℂ) * I := by
      calc ((1 / 2 : ℂ) * I) ^ 3 = (1 / 8 : ℂ) * (I ^ 2 * I) := by ring
        _ = -(1 / 8 : ℂ) * I := by rw [I_sq]; ring
    simp only [mul_zero, sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, show ((1 - (1 / 4 : ℝ) : ℝ) : ℂ) = 3 / 4 by norm_num,
      ofReal_one, mul_one] at hc3
    rw [hcube] at hc3
    linear_combination -hc3 * 2 / 3
  subst ht3_eq
  have hn3 : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
  rw [h4, hn1, hn2, hn3] at hc4
  have ht4_eq : t₄ = 0 := by
    have hpow4 : ((1 / 2 : ℂ) * I) ^ 4 = (1 / 16 : ℂ) := by
      calc ((1 / 2 : ℂ) * I) ^ 4 = (1 / 16 : ℂ) * (I ^ 2) ^ 2 := by ring
        _ = 1 / 16 := by rw [I_sq]; ring
    simp only [mul_zero, zero_mul, add_zero, map_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, show ((1 - (1 / 4 : ℝ) : ℝ) : ℂ) = 3 / 4 by norm_num,
      ofReal_one, mul_one] at hc4
    rw [hpow4] at hc4
    linear_combination -hc4 * 8 / 9
  subst ht4_eq
  have ha2 : taylorCoeffZero f 2 = I / 2 := by
    rw [taylorCoeffZero_succ_eq_deriv f 1, h1]; ring
  have ha3 : taylorCoeffZero f 3 = -(1 / 6 : ℂ) := by
    rw [taylorCoeffZero_succ_eq_deriv f 2, h2]; ring
  have ha4 : taylorCoeffZero f 4 = (3 / 16 : ℂ) - (1 / 16 : ℂ) * I := by
    rw [taylorCoeffZero_succ_eq_deriv f 3, h3]; ring
  have ha5 : taylorCoeffZero f 5 = (1 / 40 : ℂ) + (3 / 20 : ℂ) * I := by
    rw [taylorCoeffZero_succ_eq_deriv f 4, h4]; ring
  have hdet_true : 8640 * taylorHankelDet (localInvZero f) 3 1 = -307 + (81 / 2 : ℂ) * I := by
    rw [hfA.taylorHankelDet_localInvZero_three_one, hfA.invTaylorCoeff_two,
      hfA.invTaylorCoeff_three, hfA.invTaylorCoeff_four, hfA.invTaylorCoeff_five,
      ha2, ha3, ha4, ha5]
    ring_nf; simp only [I_sq]; norm_num; ring
  have hlit_val :
      (208 * ((1 / 2 : ℂ) * I) ^ 6 +
        16 * 0 * ((1 - ‖(1 / 2 : ℂ) * I‖ ^ 2 : ℝ) : ℂ) *
          (-132 * ((1 / 2 : ℂ) * I) ^ 4 +
            6 * ((1 / 2 : ℂ) * I) ^ 2 * ((50 - 41 * ‖(1 / 2 : ℂ) * I‖ ^ 2 : ℝ) : ℂ) * 0 -
            4 * ((35 * ‖(1 / 2 : ℂ) * I‖ ^ 4 - 61 * ‖(1 / 2 : ℂ) * I‖ ^ 2 + 44 : ℝ) : ℂ) * 0 ^ 2 +
            9 * starRingEnd ℂ ((1 / 2 : ℂ) * I) ^ 2 *
              ((1 - ‖(1 / 2 : ℂ) * I‖ ^ 2 : ℝ) : ℂ) * 0 ^ 3) -
        288 * ((1 - ‖(1 / 2 : ℂ) * I‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          (((1 - ‖(1 / 2 : ℂ) * I‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ ((1 / 2 : ℂ) * I) * 0 ^ 2 -
            2 * ((3 + ‖(1 / 2 : ℂ) * I‖ ^ 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * I) * 0 +
            3 * ((1 / 2 : ℂ) * I) ^ 3) * (1 / 2) -
        144 * ((1 - ‖(1 / 2 : ℂ) * I‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          ((1 - ((1 / 2 : ℂ) * I) ^ 2) * ((‖(0 : ℂ)‖ ^ 2 + 15 : ℝ) : ℂ) -
            8 * ((1 / 2 : ℂ) * I) ^ 2 * starRingEnd ℂ 0) * (1 / 2) ^ 2 +
        1152 * ((1 - ‖(1 / 2 : ℂ) * I‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          ((1 - ‖(1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          (2 * ((1 - ‖(1 / 2 : ℂ) * I‖ ^ 2 : ℝ) : ℂ) * 0 - ((1 / 2 : ℂ) * I) ^ 2) * 0) =
      -(1019 / 2 : ℂ) + (81 / 2 : ℂ) * I := by
    rw [hn1, hn2, hn3]
    ring_nf; simp only [I_sq]; norm_num; ring
  rw [hdet_true, hlit_val] at hlit
  have hre := congrArg Complex.re hlit
  norm_num at hre

end ErrataCounterexamples

end Papers.arxiv_2506_16212
