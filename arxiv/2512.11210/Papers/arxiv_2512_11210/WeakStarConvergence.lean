module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11210.Assumptions

import all Papers.arxiv_2512_11210.Assumptions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2512_11210.Compactness
import Papers.arxiv_2512_11210.Stability

/-!
# Weak-* Convergence of Mild Solutions for Radon-Measure Initial Data

This module formalizes Section 5, Theorem 3 of `arXiv:2512.11210v1`
(`PM-MFG-v6`) under standard Lean axioms:

* `Papers.arxiv_2512_11210.mildSliceMeasure`: canonical time-$t$ Radon measure
  $m(\cdot, t) \in \mathcal{BM}(\mathbb{T}^d)$ of a mild solution ($m_0$ at $t = 0$, and the
  analytic density `m.slice t` at $t > 0$).
* `Papers.arxiv_2512_11210.tendstoWeakStarBM_ofContinuousDensity`,
  `Papers.arxiv_2512_11210.toPseudomeasure_mildSliceMeasure`: continuity and embedding of the
  slice measure.
* `Papers.arxiv_2512_11210.exists_subseq_mildSolution_limit`: Arzelà–Ascoli subsequence
  compactness and limit passage in the mild formulation.
* `Papers.arxiv_2512_11210.tendsto_mildSolution_of_weakStar_of_small_velocity`: Theorem 3,
  Case 1 — uniform convergence of $v^n \to v^\infty$ on $\mathbb{T}^d \times [0, T]$ and
  pointwise-in-time weak-$\ast$-$\mathcal{BM}(\mathbb{T}^d)$ convergence of $m^n(\cdot, t) \to
  m^\infty(\cdot, t)$ for all $t \in [0, T]$ under small velocity norm.
* `Papers.arxiv_2512_11210.tendsto_mildSolution_of_weakStar_of_small_hamiltonian`: Theorem 3,
  Case 2 — the same convergence under small Hamiltonian constants.

## Source correspondence

* Section `convergenceSection`, Theorem `Main3` (`PM-MFG-v6.tex`, lines 981--1199) of
  `arXiv:2512.11210v1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2512_11210

/-! ### 1. Time-Slice Radon Measures and Analytical Helpers -/

/-- Canonical time-$t$ Radon measure $m(\cdot, t) \in \mathcal{BM}(\mathbb{T}^d)$ associated to
initial datum $\mu_0 \in \mathcal{BM}(\mathbb{T}^d)$ and trajectory
$m \in \mathcal{PM}^\alpha$ ($\alpha > 0$): $\mu_0$ at $t = 0$ and the synthesized density
`m.slice t` at $t > 0$. -/
def mildSliceMeasure {d : ℕ} {T α : ℝ} (hα : 0 < α)
    (μ₀ : BoundedRadonMeasure d) (m : SpaceTimePseudomeasure d T α)
    (t : Set.Icc (0 : ℝ) T) : BoundedRadonMeasure d :=
  if ht : 0 < (t : ℝ) then (m.slice t).toBoundedRadonMeasure (mul_pos hα ht) else μ₀

@[simp] theorem mildSliceMeasure_zero {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    (μ₀ : BoundedRadonMeasure d) (m : SpaceTimePseudomeasure d T α) :
    mildSliceMeasure hα μ₀ m ⟨0, Set.left_mem_Icc.2 hT⟩ = μ₀ := by
  simp [mildSliceMeasure]

@[simp] theorem mildSliceMeasure_of_pos {d : ℕ} {T α : ℝ} (hα : 0 < α)
    (μ₀ : BoundedRadonMeasure d) (m : SpaceTimePseudomeasure d T α)
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < (t : ℝ)) :
    mildSliceMeasure hα μ₀ m t = (m.slice t).toBoundedRadonMeasure (mul_pos hα ht) := by
  simp [mildSliceMeasure, ht]

/-- Whenever `m.sliceZero hT = BoundedRadonMeasure.toPseudomeasure d μ₀`, the canonical
pseudomeasure embedding of `mildSliceMeasure hα μ₀ m t` coincides with `m.slice t` in
$PM^0(\mathbb{T}^d)$ at every $t \in [0, T]$. -/
theorem toPseudomeasure_mildSliceMeasure {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    (μ₀ : BoundedRadonMeasure d) (m : SpaceTimePseudomeasure d T α)
    (hm0 : m.sliceZero hT = BoundedRadonMeasure.toPseudomeasure d μ₀)
    (t : Set.Icc (0 : ℝ) T) :
    BoundedRadonMeasure.toPseudomeasure d (mildSliceMeasure hα μ₀ m t) =
      PseudomeasureSpace.castLE (mul_nonneg hα.le t.2.1) (m.slice t) := by
  by_cases ht : 0 < (t : ℝ)
  · rw [mildSliceMeasure_of_pos hα μ₀ m ht,
      PseudomeasureSpace.toPseudomeasure_toBoundedRadonMeasure]
  · have ht0 : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.2.1
    have hteq : t = ⟨0, Set.left_mem_Icc.2 hT⟩ := Subtype.ext ht0
    subst hteq
    rw [mildSliceMeasure_zero hT hα μ₀ m, ← hm0]
    ext k; simp

/-- Uniform convergence in $C(\mathbb{T}^d, \mathbb{R})$ implies weak-$\ast$ convergence of the
induced absolutely continuous bounded Radon measures. -/
theorem tendstoWeakStarBM_ofContinuousDensity {d : ℕ} {gSeq : ℕ → C(Torus d, ℝ)}
    {g : C(Torus d, ℝ)} (hconv : Tendsto gSeq atTop (𝓝 g)) :
    TendstoWeakStarBM (fun n ↦ BoundedRadonMeasure.ofContinuousDensity d (gSeq n))
      (BoundedRadonMeasure.ofContinuousDensity d g) := by
  rw [tendstoWeakStarBM_iff]; intro φ
  let L : C(Torus d, ℝ) →L[ℝ] ℝ :=
    ((MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ).flip φ).comp
      (BoundedRadonMeasure.ofContinuousDensity d)
  exact (L.continuous.tendsto g).comp hconv

private lemma toBoundedRadonMeasure_eq_ofContinuousDensity {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : PseudomeasureSpace d β) :
    m.toBoundedRadonMeasure hβ =
      BoundedRadonMeasure.ofContinuousDensity d (m.toContinuousMapOfPos hβ) := by
  apply BoundedRadonMeasure.toPseudomeasure_injective d
  rw [PseudomeasureSpace.toPseudomeasure_toBoundedRadonMeasure]
  ext k
  rw [BoundedRadonMeasure.toPseudomeasure_coeff,
    BoundedRadonMeasure.fourierCoeff_ofContinuousDensity,
    PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos, PseudomeasureSpace.castLE_coeff]

private lemma tendsto_atTop_of_subseq {X : Type*} [MetricSpace X] {u : ℕ → X} {a : X}
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ u (ψ (φ k))) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  by_contra h
  rw [Metric.tendsto_atTop] at h; push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  choose! g hg using hfreq
  let ψ : ℕ → ℕ := Nat.rec (g 0) fun _ pk ↦ g (pk + 1)
  have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hg (ψ k + 1)).1
  have hfar (k : ℕ) : ε ≤ dist (u (ψ k)) a := by
    cases k with
    | zero => exact (hg 0).2
    | succ k => exact (hg (ψ k + 1)).2
  obtain ⟨φ, _, hlim⟩ := hsub ψ hψ
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim ε hε
  exact absurd (hK K le_rfl) (not_lt.2 (hfar (φ K)))

private lemma continuous_of_isPowerLipschitz {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {h : E → F} {c p cTilde pTilde : ℝ}
    (hh : IsPowerLipschitz h c p cTilde pTilde) : Continuous h := by
  rcases isPowerLipschitz_iff.1 hh with ⟨_, _, hc', hp', _, hlip⟩
  rw [continuous_iff_continuousAt]; intro v₀
  rw [Metric.continuousAt_iff]; intro ε hε
  let M : ℝ := ‖v₀‖ + 1
  have hM0 : 0 ≤ M := by positivity
  let C : ℝ := cTilde * (2 * M ^ pTilde)
  have hC0 : 0 ≤ C := mul_nonneg hc' (mul_nonneg zero_le_two (Real.rpow_nonneg hM0 _))
  refine ⟨min 1 (ε / (C + 1)), lt_min zero_lt_one (div_pos hε (by linarith only [hC0])),
    fun {v} hv ↦ ?_⟩
  have hv1 : dist v v₀ < 1 := hv.trans_le (min_le_left _ _)
  have hvC : dist v v₀ < ε / (C + 1) := hv.trans_le (min_le_right _ _)
  have hv_le : ‖v‖ ≤ M := by
    rw [dist_eq_norm] at hv1
    have htri : ‖v‖ ≤ ‖v₀‖ + ‖v - v₀‖ := by simpa using norm_add_le v₀ (v - v₀)
    linarith only [htri, hv1]
  have hpow_sum : ‖v‖ ^ pTilde + ‖v₀‖ ^ pTilde ≤ 2 * M ^ pTilde := by
    have h1 : ‖v‖ ^ pTilde ≤ M ^ pTilde := Real.rpow_le_rpow (norm_nonneg v) hv_le hp'
    have h2 : ‖v₀‖ ^ pTilde ≤ M ^ pTilde :=
      Real.rpow_le_rpow (norm_nonneg v₀) (by dsimp [M]; linarith only) hp'
    linarith only [h1, h2]
  rw [dist_eq_norm] at hvC ⊢
  calc ‖h v - h v₀‖
      ≤ cTilde * ‖v - v₀‖ * (‖v‖ ^ pTilde + ‖v₀‖ ^ pTilde) := hlip v v₀
    _ ≤ (cTilde * ‖v - v₀‖) * (2 * M ^ pTilde) :=
        mul_le_mul_of_nonneg_left hpow_sum (mul_nonneg hc' (norm_nonneg _))
    _ = C * ‖v - v₀‖ := by dsimp [C]; ring
    _ ≤ (C + 1) * ‖v - v₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hvC (by linarith only [hC0])
    _ = ε := mul_div_cancel₀ ε (by linarith only [hC0] : C + 1 ≠ 0)

private lemma tendsto_intervalIntegral_of_le_of_dominated {a b B : ℝ} (hab : a ≤ b)
    {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} (hF_cont : ∀ r, Continuous (F r))
    (hbound : ∀ r, ∀ s ∈ Set.Ioc a b, ‖F r s‖ ≤ B)
    (hlim : ∀ s ∈ Set.Ioc a b, Tendsto (fun r ↦ F r s) atTop (𝓝 (f s))) :
    Tendsto (fun r ↦ ∫ s in a..b, F r s) atTop (𝓝 (∫ s in a..b, f s)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun r ↦ (hF_cont r).aestronglyMeasurable)
    (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne))
    (fun r ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hbound r s hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hlim s hs

private lemma continuous_torusFourierCoeff {d : ℕ} (k : Fin d → ℤ) :
    Continuous (fun f : C(Torus d, ℝ) ↦ torusFourierCoeff f k) := by
  rw [Metric.continuous_iff]; intro f ε hε
  refine ⟨ε, hε, fun g hg ↦ ?_⟩
  rw [dist_eq_norm, ← torusFourierCoeff_sub
    (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact (norm_torusFourierCoeff_le_norm (g - f) k).trans_lt (by simpa [dist_eq_norm] using hg)

private lemma continuous_spaceTimeFourierCoeff {d : ℕ} {T : ℝ} (k : Fin d → ℤ)
    (t : Set.Icc (0 : ℝ) T) :
    Continuous (fun f : C(Torus d × Set.Icc (0 : ℝ) T, ℝ) ↦ spaceTimeFourierCoeff f k t) := by
  let evalT : C(Torus d × Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] C(Torus d, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦
          ⟨fun x ↦ f (x, t), f.continuous.comp (continuous_id.prodMk continuous_const)⟩
        map_add' := fun _ _ ↦ by ext x; rfl
        map_smul' := fun _ _ ↦ by ext x; rfl }
      1 fun f ↦ by
        rw [one_mul]; refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x ↦ ?_
        exact f.norm_coe_le_norm (x, t)
  have heq : (fun f : C(Torus d × Set.Icc (0 : ℝ) T, ℝ) ↦ spaceTimeFourierCoeff f k t) =
      fun f ↦ torusFourierCoeff (evalT f) k :=
    funext fun f ↦ spaceTimeFourierCoeff_apply f k t
  rw [heq]
  exact (continuous_torusFourierCoeff k).comp evalT.continuous

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_spaceTimeWienerToCts {d : ℕ} {T β : ℝ} (hβ : 0 ≤ β) :
    Continuous (fun f : SpaceTimeWiener d T β ↦ f.toContinuousMap) := by
  rw [Metric.continuous_iff]; intro f ε hε
  refine ⟨ε, hε, fun g hg ↦ ?_⟩
  rw [dist_eq_norm, ← SpaceTimeWiener.toContinuousMap_sub]
  exact (SpaceTimeWiener.norm_toContinuousMap_le hβ (g - f)).trans_lt
    (by simpa [dist_eq_norm] using hg)

private lemma wiener_toCts_smul {d : ℕ} {β : ℝ} (c : ℝ) (f : WienerSpace d β) :
    (c • f).toContinuousMap = c • f.toContinuousMap := by
  ext x
  rw [ContinuousMap.smul_apply, smul_eq_mul, WienerSpace.coe_toContinuousMap,
    WienerSpace.coe_toContinuousMap, WienerSpace.smul_apply]

/-! ### 2. Single-Mode Global-in-Time Equicontinuity and Limit Construction -/

private lemma norm_exp_neg_sub_le {c t₁ t₂ : ℝ} (hc : 0 ≤ c) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    |Real.exp (-c * t₂) - Real.exp (-c * t₁)| ≤ c * (t₂ - t₁) := by
  have hadd : -c * t₂ = -c * t₁ + -c * (t₂ - t₁) := by ring
  have he : Real.exp (-c * t₂) - Real.exp (-c * t₁) =
      Real.exp (-c * t₁) * (Real.exp (-c * (t₂ - t₁)) - 1) := by
    rw [hadd, Real.exp_add]; ring
  have h1m : |Real.exp (-c * (t₂ - t₁)) - 1| ≤ c * (t₂ - t₁) := by
    rw [show -c * (t₂ - t₁) = -(c * (t₂ - t₁)) by ring]
    have hle1 : Real.exp (-(c * (t₂ - t₁))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sub_nonneg.2 ht])
    have hge := Real.one_sub_le_exp_neg (c * (t₂ - t₁))
    rw [abs_of_nonpos (sub_nonpos.2 hle1)]; linarith
  have hexp1 : Real.exp (-c * t₁) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [he, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-c * t₁) * |Real.exp (-c * (t₂ - t₁)) - 1|
      ≤ 1 * (c * (t₂ - t₁)) := mul_le_mul hexp1 h1m (abs_nonneg _) zero_le_one
    _ = c * (t₂ - t₁) := one_mul _

private lemma norm_duhamelPlus_coeff_sub_global_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (f : VecSpaceTimeWiener d T (α * T))
    (g : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ)
    {t₁ t₂ : Set.Icc (0 : ℝ) T} (ht : (t₁ : ℝ) ≤ (t₂ : ℝ)) :
    ‖(duhamelPlus hT hα0 hα1 f g).coeff k t₂ - (duhamelPlus hT hα0 hα1 f g).coeff k t₁‖ ≤
      ((freqNorm k + T * freqNorm k ^ 3) * ‖f‖ * ‖g‖) * ((t₂ : ℝ) - (t₁ : ℝ)) := by
  let I : ℝ → ℂ := fun s ↦ ∑ n : Fin d, Complex.I * (k n : ℂ) *
    (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k (clampIcc hT s)
  have hI_cont : Continuous I := by
    apply continuous_sum_finset Finset.univ; intro n _
    exact continuous_const.mul
      (((mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k).continuous.comp
        (continuous_clampIcc hT))
  have hI_bound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) : ‖I s‖ ≤ freqNorm k * ‖f‖ * ‖g‖ := by
    dsimp only [I]; rw [clampIcc_of_mem hT hs]
    calc ‖∑ n : Fin d, Complex.I * (k n : ℂ) *
            (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖
        ≤ ∑ n : Fin d, ‖Complex.I * (k n : ℂ) *
            (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖ := norm_sum_le _ _
      _ ≤ ∑ n : Fin d, freqNorm k * (‖f n‖ * ‖g‖) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
          have hpm := ((mulWienerPseudomeasure hT hα0 le_rfl (f n) g).norm_coeff_le_norm hα0 k
            ⟨s, hs⟩).trans (norm_mulWienerPseudomeasure_le hT hα0 le_rfl (f n) g)
          exact mul_le_mul (abs_coord_le_freqNorm k n) hpm (norm_nonneg _) (freqNorm_nonneg k)
      _ = freqNorm k * ‖f‖ * ‖g‖ := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum,
            ← VecSpaceTimeWiener.norm_eq_sum]
  let F : ℝ → ℝ → ℂ := fun t s ↦ (Real.exp (-freqNorm k ^ 2 * (t - s)) : ℂ) * I s
  have hF_int (t a b : ℝ) : IntervalIntegrable (F t) volume a b :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).mul hI_cont).intervalIntegrable
      a b
  rw [duhamelPlus_coeff, duhamelPlus_coeff]
  change ‖(∫ s in (0 : ℝ)..(t₂ : ℝ), F (t₂ : ℝ) s) -
      ∫ s in (0 : ℝ)..(t₁ : ℝ), F (t₁ : ℝ) s‖ ≤ _
  have hsplit : (∫ s in (0 : ℝ)..(t₂ : ℝ), F (t₂ : ℝ) s) =
      (∫ s in (0 : ℝ)..(t₁ : ℝ), F (t₂ : ℝ) s) + ∫ s in (t₁ : ℝ)..(t₂ : ℝ), F (t₂ : ℝ) s :=
    (intervalIntegral.integral_add_adjacent_intervals (hF_int _ _ _) (hF_int _ _ _)).symm
  rw [hsplit, add_sub_right_comm, ← intervalIntegral.integral_sub (hF_int _ _ _) (hF_int _ _ _)]
  have ht0 : 0 ≤ (t₂ : ℝ) - (t₁ : ℝ) := sub_nonneg.2 ht
  have hfk : 0 ≤ freqNorm k := freqNorm_nonneg k
  have hpiece1 : ‖∫ s in (0 : ℝ)..(t₁ : ℝ), (F (t₂ : ℝ) s - F (t₁ : ℝ) s)‖ ≤
      (T * freqNorm k ^ 3 * ‖f‖ * ‖g‖) * ((t₂ : ℝ) - (t₁ : ℝ)) := by
    let B₁ : ℝ := freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)) * (freqNorm k * ‖f‖ * ‖g‖)
    have hint : ‖∫ s in (0 : ℝ)..(t₁ : ℝ), (F (t₂ : ℝ) s - F (t₁ : ℝ) s)‖ ≤
        ∫ s in (0 : ℝ)..(t₁ : ℝ), B₁ := by
      refine intervalIntegral.norm_integral_le_of_norm_le t₁.2.1
        (Filter.Eventually.of_forall fun s hs ↦ ?_) intervalIntegrable_const
      have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t₁.2.2⟩
      have hfac : F (t₂ : ℝ) s - F (t₁ : ℝ) s =
          ((Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - s)) -
            Real.exp (-freqNorm k ^ 2 * ((t₁ : ℝ) - s)) : ℝ) : ℂ) * I s := by
        dsimp only [F]; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp : |Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - s)) -
          Real.exp (-freqNorm k ^ 2 * ((t₁ : ℝ) - s))| ≤
          freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)) := by
        simpa [show ((t₂ : ℝ) - s) - ((t₁ : ℝ) - s) = (t₂ : ℝ) - (t₁ : ℝ) by ring] using
          norm_exp_neg_sub_le (sq_nonneg (freqNorm k)) (sub_nonneg.2 hs.2) (sub_le_sub_right ht s)
      exact mul_le_mul hexp (hI_bound s hs_mem) (norm_nonneg _) (by positivity)
    have heval : ∫ _s in (0 : ℝ)..(t₁ : ℝ), B₁ = B₁ * (t₁ : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    refine (hint.trans_eq heval).trans ?_
    have hB₁0 : 0 ≤ B₁ := by dsimp [B₁]; positivity
    calc B₁ * (t₁ : ℝ)
        ≤ B₁ * T := mul_le_mul_of_nonneg_left t₁.2.2 hB₁0
      _ = (T * freqNorm k ^ 3 * ‖f‖ * ‖g‖) * ((t₂ : ℝ) - (t₁ : ℝ)) := by dsimp [B₁]; ring
  have hpiece2 : ‖∫ s in (t₁ : ℝ)..(t₂ : ℝ), F (t₂ : ℝ) s‖ ≤
      (freqNorm k * ‖f‖ * ‖g‖) * ((t₂ : ℝ) - (t₁ : ℝ)) := by
    let B₂ : ℝ := freqNorm k * ‖f‖ * ‖g‖
    have hint : ‖∫ s in (t₁ : ℝ)..(t₂ : ℝ), F (t₂ : ℝ) s‖ ≤ ∫ _s in (t₁ : ℝ)..(t₂ : ℝ), B₂ := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht
        (Filter.Eventually.of_forall fun s hs ↦ ?_) intervalIntegrable_const
      have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨t₁.2.1.trans hs.1.le, hs.2.trans t₂.2.2⟩
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hexp : Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - s)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (freqNorm k), sub_nonneg.2 hs.2])
      simpa only [one_mul] using mul_le_mul hexp (hI_bound s hs_mem) (norm_nonneg _) zero_le_one
    exact hint.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [B₂]; ring)
  exact (norm_add_le _ _).trans ((add_le_add hpiece1 hpiece2).trans_eq (by ring))

private lemma norm_mildSolution_coeff_sub_global_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {m₀ : PseudomeasureSpace d 0} {v : VecSpaceTimeWiener d T (α * T)}
    {m : SpaceTimePseudomeasure d T α} {Mᵥ M : ℝ}
    (hsol : IsMildSolution hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m)
    (hv : ‖v‖ ≤ Mᵥ) (hm : ‖m‖ ≤ M) (k : Fin d → ℤ) (t₁ t₂ : Set.Icc (0 : ℝ) T) :
    ‖m.coeff k t₁ - m.coeff k t₂‖ ≤
      (freqNorm k ^ 2 * M +
        (freqNorm k + T * freqNorm k ^ 3) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M) *
        |(t₁ : ℝ) - (t₂ : ℝ)| := by
  wlog ht : (t₁ : ℝ) ≤ (t₂ : ℝ) generalizing t₁ t₂
  · rw [norm_sub_rev (m.coeff k t₁), abs_sub_comm (t₁ : ℝ)]
    exact this t₂ t₁ (le_of_not_ge ht)
  rw [norm_sub_rev (m.coeff k t₁), abs_sub_comm (t₁ : ℝ), abs_of_nonneg (sub_nonneg.2 ht)]
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, hpf₂, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, hpg₂, _, _, _, _⟩
  have hMᵥ : 0 ≤ Mᵥ := (norm_nonneg v).trans hv
  have hm₀_norm : ‖m₀‖ ≤ M := by rw [← hsol.sliceZero_eq]; exact (m.norm_sliceZero_le hT).trans hm
  have hM : 0 ≤ M := (norm_nonneg m₀).trans hm₀_norm
  have ht0 : 0 ≤ (t₂ : ℝ) - (t₁ : ℝ) := sub_nonneg.2 ht
  have hpow : 0 ≤ Mᵥ ^ (pf₂ + pg₂) := Real.rpow_nonneg hMᵥ _
  have hfk : 0 ≤ freqNorm k := freqNorm_nonneg k
  have hH₂_norm : ‖nonlocalHamiltonian2 hT hα0 f₂ g₂ v m‖ ≤ cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M :=
    (norm_nonlocalHamiltonian2_le hT hα0 hf₂ hg₂ v m).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg v) hv (add_nonneg hpf₂ hpg₂))
        (mul_nonneg hcf₂ hcg₂)) hm (norm_nonneg m)
      (mul_nonneg (mul_nonneg hcf₂ hcg₂) (Real.rpow_nonneg hMᵥ _))
  have hm_eq : m = forwardHeatPM hT hα0 hα1.le m₀ +
      duhamelPlus hT hα0 hα1 (nonlocalHamiltonian2 hT hα0 f₂ g₂ v m) m := by
    simpa [mfgMap2_def] using hsol.2
  have hsplit : m.coeff k t₂ - m.coeff k t₁ =
      ((forwardHeatPM hT hα0 hα1.le m₀).coeff k t₂ - (forwardHeatPM hT hα0 hα1.le m₀).coeff k t₁) +
      ((duhamelPlus hT hα0 hα1 (nonlocalHamiltonian2 hT hα0 f₂ g₂ v m) m).coeff k t₂ -
        (duhamelPlus hT hα0 hα1 (nonlocalHamiltonian2 hT hα0 f₂ g₂ v m) m).coeff k t₁) := by
    conv_lhs => rw [hm_eq]; simp only [SpaceTimePseudomeasure.add_coeff, ContinuousMap.add_apply]
    ring
  have h1 : ‖(forwardHeatPM hT hα0 hα1.le m₀).coeff k t₂ -
      (forwardHeatPM hT hα0 hα1.le m₀).coeff k t₁‖ ≤
      freqNorm k ^ 2 * M * ((t₂ : ℝ) - (t₁ : ℝ)) := by
    rw [forwardHeatPM_coeff, forwardHeatPM_coeff, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    calc |Real.exp (-freqNorm k ^ 2 * (t₂ : ℝ)) - Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ))| *
          ‖m₀.coeff k‖
        ≤ (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) * M :=
          mul_le_mul (norm_exp_neg_sub_le (sq_nonneg _) t₁.2.1 ht)
            ((m₀.norm_coeff_le_norm le_rfl k).trans hm₀_norm) (norm_nonneg _) (by positivity)
      _ = freqNorm k ^ 2 * M * ((t₂ : ℝ) - (t₁ : ℝ)) := by ring
  have h2 := (norm_duhamelPlus_coeff_sub_global_le hT hα0 hα1
    (nonlocalHamiltonian2 hT hα0 f₂ g₂ v m) m k ht).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hH₂_norm (by positivity)) hm (norm_nonneg m)
      (by positivity)) ht0
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma freqNorm_le_of_not_mem_box {d N : ℕ} {k : Fin d → ℤ}
    (hk : k ∉ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    (N : ℝ) ≤ freqNorm k := by
  simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hk; push Not at hk
  obtain ⟨i, hi⟩ := hk
  have habs : (N : ℤ) < |k i| := by
    rcases lt_or_ge (k i) (-(N : ℤ)) with hlt | hge
    · exact (by omega : (N : ℤ) < -k i).trans_le (neg_le_abs (k i))
    · exact (hi hge).trans_le (le_abs_self (k i))
  exact (by exact_mod_cast habs.le : (N : ℝ) ≤ |(k i : ℝ)|).trans (abs_coord_le_freqNorm k i)

private lemma tendsto_terminalSlice_of_pointwise {d : ℕ} {T α : ℝ} (hT : 0 < T) (hα0 : 0 < α)
    (hα1 : α < 1) {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {m₀Seq : ℕ → PseudomeasureSpace d 0} {vSeq : ℕ → VecSpaceTimeWiener d T (α * T)}
    {mSeq : ℕ → SpaceTimePseudomeasure d T α} {mTilde : SpaceTimePseudomeasure d T α}
    {Mᵥ M : ℝ} (hsol : ∀ r, IsMildSolution hT.le hα0.le hα1 f₁ g₁ f₂ g₂ G (m₀Seq r)
      (vSeq r) (mSeq r))
    (hv : ∀ r, ‖vSeq r‖ ≤ Mᵥ) (hm : ∀ r, ‖mSeq r‖ ≤ M)
    (hmTilde_coeff : ∀ k, Tendsto (fun r ↦ (mSeq r).coeff k ⟨T, Set.right_mem_Icc.2 hT.le⟩)
      atTop (𝓝 (mTilde.coeff k ⟨T, Set.right_mem_Icc.2 hT.le⟩))) :
    Tendsto (fun r ↦ (mSeq r).sliceTerminal hT.le) atTop (𝓝 (mTilde.sliceTerminal hT.le)) := by
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, hpf₂, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, hpg₂, _, _, _, _⟩
  have hMᵥ : 0 ≤ Mᵥ := (norm_nonneg (vSeq 0)).trans (hv 0)
  have hM : 0 ≤ M := (norm_nonneg (mSeq 0)).trans (hm 0)
  let CH₂ : ℝ := cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M
  have hCH₂ : 0 ≤ CH₂ := mul_nonneg (mul_nonneg (mul_nonneg hcf₂ hcg₂) (Real.rpow_nonneg hMᵥ _)) hM
  let tT : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.2 hT.le⟩
  have hmode_bound (r : ℕ) {k : Fin d → ℤ} (hk : k ≠ 0) :
      Real.exp (α * T * freqNorm k) * ‖(mSeq r).coeff k tT‖ ≤
        Real.exp (-(1 - α) * T * freqNorm k) * M + (1 / (freqNorm k - α)) * CH₂ * M := by
    have hm_eq : mSeq r = forwardHeatPM hT.le hα0.le hα1.le (m₀Seq r) +
        duhamelPlus hT.le hα0.le hα1 (nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ (vSeq r) (mSeq r))
          (mSeq r) := by
      simpa [mfgMap2_def] using (hsol r).2
    have hm₀_norm : ‖m₀Seq r‖ ≤ M := by
      rw [← (hsol r).sliceZero_eq]; exact ((mSeq r).norm_sliceZero_le hT.le).trans (hm r)
    have hH₂ : ‖nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ (vSeq r) (mSeq r)‖ ≤ CH₂ :=
      (norm_nonlocalHamiltonian2_le hT.le hα0.le hf₂ hg₂ (vSeq r) (mSeq r)).trans <| mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hv r)
          (add_nonneg hpf₂ hpg₂)) (mul_nonneg hcf₂ hcg₂)) (hm r) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hcf₂ hcg₂) (Real.rpow_nonneg hMᵥ _))
    have h1 : Real.exp (α * T * freqNorm k) *
        ‖(forwardHeatPM hT.le hα0.le hα1.le (m₀Seq r)).coeff k tT‖ ≤
        Real.exp (-(1 - α) * T * freqNorm k) * M := by
      rw [forwardHeatPM_coeff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
      have hk1 : 1 ≤ freqNorm k := one_le_freqNorm_of_ne_zero hk
      have hexp : Real.exp (α * T * freqNorm k + -freqNorm k ^ 2 * T) ≤
          Real.exp (-(1 - α) * T * freqNorm k) := by
        apply Real.exp_le_exp.2
        have hsq : freqNorm k ≤ freqNorm k ^ 2 := by nlinarith
        nlinarith [hT.le]
      exact mul_le_mul hexp (((m₀Seq r).norm_coeff_le_norm le_rfl k).trans hm₀_norm)
        (norm_nonneg _) (Real.exp_nonneg _)
    have h2 : Real.exp (α * T * freqNorm k) *
        ‖(duhamelPlus hT.le hα0.le hα1
          (nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ (vSeq r) (mSeq r)) (mSeq r)).coeff k tT‖ ≤
        (1 / (freqNorm k - α)) * CH₂ * M := by
      refine (exp_mul_norm_duhamelPlus_coeff_le_of_ne_zero hT.le hα0.le hα1 _ _ hk tT).trans ?_
      have hka : 0 ≤ 1 / (freqNorm k - α) :=
        one_div_nonneg.2 (by linarith [one_le_freqNorm_of_ne_zero hk])
      exact mul_le_mul (mul_le_mul_of_nonneg_left hH₂ hka) (hm r) (norm_nonneg _)
        (mul_nonneg hka hCH₂)
    conv_lhs => rw [hm_eq, SpaceTimePseudomeasure.add_coeff, ContinuousMap.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans
      ((mul_add _ _ _).le.trans (add_le_add h1 h2))
  have hlim_bound {k : Fin d → ℤ} (hk : k ≠ 0) :
      Real.exp (α * T * freqNorm k) * ‖mTilde.coeff k tT‖ ≤
        Real.exp (-(1 - α) * T * freqNorm k) * M + (1 / (freqNorm k - α)) * CH₂ * M :=
    le_of_tendsto ((hmTilde_coeff k).norm.const_mul (Real.exp (α * T * freqNorm k)))
      (Filter.Eventually.of_forall fun r ↦ hmode_bound r hk)
  rw [Metric.tendsto_atTop]; intro ε hε
  have htail1 : Tendsto (fun N : ℕ ↦ Real.exp (-(1 - α) * T * (N : ℝ)) * M) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).const_mul_atBot
        (mul_pos (sub_pos.2 hα1) hT))).mul_const M
    rw [zero_mul] at h1
    exact h1.congr fun N ↦ by dsimp only [Function.comp_apply]; ring_nf
  have htail2 : Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) - α)) * CH₂ * M) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ ↦ (N : ℝ) - α) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) - α)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsub
    simpa [zero_mul] using (hinv.mul_const CH₂).mul_const M
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 htail1 (ε / 8) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 htail2 (ε / 8) (by positivity)
  let N : ℕ := max 1 (max N₁ N₂)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left 1 (max N₁ N₂)
  have ht1N : Real.exp (-(1 - α) * T * (N : ℝ)) * M < ε / 8 := by
    have h := hN₁ N ((le_max_left N₁ N₂).trans (le_max_right 1 _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have ht2N : (1 / ((N : ℝ) - α)) * CH₂ * M < ε / 8 := by
    have h := hN₂ N ((le_max_right N₁ N₂).trans (le_max_right 1 _))
    have hnn : 0 ≤ (1 / ((N : ℝ) - α)) * CH₂ * M :=
      mul_nonneg (mul_nonneg (one_div_nonneg.2 (by linarith)) hCH₂) hM
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hlow : ∀ᶠ r in atTop, ∀ k ∈ S,
      Real.exp (α * T * freqNorm k) * ‖(mSeq r).coeff k tT - mTilde.coeff k tT‖ ≤ ε / 2 := by
    rw [Filter.eventually_all_finset]; intro k _
    have ht0 : Tendsto (fun r ↦ Real.exp (α * T * freqNorm k) *
        ‖(mSeq r).coeff k tT - mTilde.coeff k tT‖) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hmTilde_coeff k)).const_mul
        (Real.exp (α * T * freqNorm k)))
    filter_upwards [Metric.tendsto_nhds.1 ht0 (ε / 2) (by positivity)] with r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hr; exact hr.le
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 hlow
  refine ⟨R, fun r hrR ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((PseudomeasureSpace.norm_le_iff (m := (mSeq r).sliceTerminal hT.le -
      mTilde.sliceTerminal hT.le)).2 fun k ↦ ?_).trans_lt (half_lt_self hε)
  rw [PseudomeasureSpace.sub_coeff, SpaceTimePseudomeasure.sliceTerminal_coeff,
    SpaceTimePseudomeasure.sliceTerminal_coeff]
  by_cases hkS : k ∈ S
  · exact hR r hrR k hkS
  · have hNk : (N : ℝ) ≤ freqNorm k := freqNorm_le_of_not_mem_box hkS
    have hk0 : k ≠ 0 := by
      intro hz; subst hz; rw [freqNorm_zero] at hNk; linarith only [hN1, hNk]
    have htail_k : Real.exp (-(1 - α) * T * freqNorm k) * M +
        (1 / (freqNorm k - α)) * CH₂ * M ≤ ε / 4 := by
      have ha : Real.exp (-(1 - α) * T * freqNorm k) * M ≤
          Real.exp (-(1 - α) * T * (N : ℝ)) * M :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by
          have : 0 ≤ (1 - α) * T := mul_nonneg (sub_nonneg.2 hα1.le) hT.le
          nlinarith)) hM
      have hb : (1 / (freqNorm k - α)) * CH₂ * M ≤ (1 / ((N : ℝ) - α)) * CH₂ * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by linarith) (sub_le_sub_right hNk α)) hCH₂) hM
      linarith only [ha, hb, ht1N, ht2N]
    calc Real.exp (α * T * freqNorm k) * ‖(mSeq r).coeff k tT - mTilde.coeff k tT‖
        ≤ Real.exp (α * T * freqNorm k) * ‖(mSeq r).coeff k tT‖ +
          Real.exp (α * T * freqNorm k) * ‖mTilde.coeff k tT‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_nonneg _)
      _ ≤ ε / 4 + ε / 4 := add_le_add ((hmode_bound r hk0).trans htail_k)
          ((hlim_bound hk0).trans htail_k)
      _ = ε / 2 := by ring

private lemma toContinuousMapOfPos_sub {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (m₁ m₂ : PseudomeasureSpace d β) :
    (m₁ - m₂).toContinuousMapOfPos hβ =
      m₁.toContinuousMapOfPos hβ - m₂.toContinuousMapOfPos hβ := by
  apply eq_of_torusFourierCoeff_eq; ext k
  rw [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos, PseudomeasureSpace.sub_coeff,
    ContinuousMap.coe_sub, torusFourierCoeff_sub
      ((m₁.toContinuousMapOfPos hβ).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _))
      ((m₂.toContinuousMapOfPos hβ).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)) k,
    PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos,
    PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos]

private lemma tendsto_spaceTimePairingZero_of_slices {d : ℕ} {T α : ℝ} (hT : 0 < T)
    (hα0 : 0 < α) {uSeq : ℕ → SpaceTimeWiener d T 0} {uLim : SpaceTimeWiener d T 0}
    (hu : Tendsto uSeq atTop (𝓝 uLim))
    {mSeq : ℕ → SpaceTimePseudomeasure d T α} {mLim : SpaceTimePseudomeasure d T α} {M : ℝ}
    (hm : ∀ r, ‖mSeq r‖ ≤ M)
    (hms : ∀ s : Set.Icc (0 : ℝ) T, ∀ hs : 0 < (s : ℝ),
      Tendsto (fun r ↦ ((mSeq r).slice s).toContinuousMapOfPos (mul_pos hα0 hs)) atTop
        (𝓝 ((mLim.slice s).toContinuousMapOfPos (mul_pos hα0 hs))))
    {s : Set.Icc (0 : ℝ) T} (hs : 0 < (s : ℝ)) :
    Tendsto (fun r ↦ spaceTimePairingZero hT.le (uSeq r)
        (SpaceTimePseudomeasure.castLE hT.le hα0.le (mSeq r)) s) atTop
      (𝓝 (spaceTimePairingZero hT.le uLim
        (SpaceTimePseudomeasure.castLE hT.le hα0.le mLim) s)) := by
  have hM : 0 ≤ M := (norm_nonneg (mSeq 0)).trans (hm 0)
  let c₀ : ℕ → ℝ := fun r ↦ spaceTimePairingZero hT.le (uSeq r - uLim)
    (SpaceTimePseudomeasure.castLE hT.le hα0.le (mSeq r)) s
  let d₀ : ℕ → ℝ := fun r ↦ spaceTimePairingZero hT.le uLim
    (SpaceTimePseudomeasure.castLE hT.le hα0.le (mSeq r - mLim)) s
  have hc₀ : Tendsto c₀ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 hu (ε / (M + 1)) (div_pos hε (by linarith only [hM]))
    refine ⟨R, fun r hr ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnorm := ((spaceTimePairingZero hT.le (uSeq r - uLim)
      (SpaceTimePseudomeasure.castLE hT.le hα0.le (mSeq r))).norm_coe_le_norm s).trans <|
      (norm_spaceTimePairingZero_le hT.le _ _).trans <|
        mul_le_mul_of_nonneg_left
          ((SpaceTimePseudomeasure.norm_castLE_le hT.le hα0.le (mSeq r)).trans (hm r))
          (norm_nonneg _)
    have hdist : ‖uSeq r - uLim‖ < ε / (M + 1) := by simpa [dist_eq_norm] using hR r hr
    calc |c₀ r| = ‖c₀ r‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖uSeq r - uLim‖ * M := hnorm
      _ ≤ ‖uSeq r - uLim‖ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hdist (by linarith only [hM])
      _ = ε := div_mul_cancel₀ ε (by linarith only [hM] : M + 1 ≠ 0)
  have hd₀ : Tendsto d₀ atTop (𝓝 0) := by
    have heq (r : ℕ) : d₀ r = ∫ x : Torus d, uLim.slice s x *
        (((mSeq r).slice s).toContinuousMapOfPos (mul_pos hα0 hs) x -
          (mLim.slice s).toContinuousMapOfPos (mul_pos hα0 hs) x) ∂(torusHaar d) := by
      dsimp only [d₀]
      rw [spaceTimePairingZero_apply]
      have hcast : PseudomeasureSpace.castLE (mul_nonneg le_rfl s.2.1)
          ((SpaceTimePseudomeasure.castLE hT.le hα0.le (mSeq r - mLim)).slice s) =
          PseudomeasureSpace.castLE (mul_pos hα0 hs).le ((mSeq r - mLim).slice s) := by
        ext k; simp
      rw [hcast, PseudomeasureSpace.dualPairing_toContinuousMapOfPos (mul_pos hα0 hs)]
      simp only [SpaceTimePseudomeasure.slice_sub, toContinuousMapOfPos_sub,
        ContinuousMap.sub_apply]
    rw [Metric.tendsto_atTop]; intro ε hε
    let U : ℝ := ‖uLim‖ + 1
    have hU : 0 < U := by positivity
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 (hms s hs) (ε / U) (div_pos hε hU)
    refine ⟨R, fun r hr ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, heq r]
    have hdist : ‖((mSeq r).slice s).toContinuousMapOfPos (mul_pos hα0 hs) -
        (mLim.slice s).toContinuousMapOfPos (mul_pos hα0 hs)‖ < ε / U := by
      simpa [dist_eq_norm] using hR r hr
    have hpt (x : Torus d) : ‖uLim.slice s x *
        (((mSeq r).slice s).toContinuousMapOfPos (mul_pos hα0 hs) x -
          (mLim.slice s).toContinuousMapOfPos (mul_pos hα0 hs) x)‖ ≤
        ‖uLim‖ * ‖((mSeq r).slice s).toContinuousMapOfPos (mul_pos hα0 hs) -
          (mLim.slice s).toContinuousMapOfPos (mul_pos hα0 hs)‖ := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul ((WienerSpace.abs_apply_le_norm (uLim.slice s) le_rfl x).trans
        (uLim.norm_slice_le s)) (by
          simpa using (((mSeq r).slice s).toContinuousMapOfPos (mul_pos hα0 hs) -
            (mLim.slice s).toContinuousMapOfPos (mul_pos hα0 hs)).norm_coe_le_norm x)
        (abs_nonneg _) (norm_nonneg uLim)
    have hint := norm_integral_le_of_norm_le_const (μ := torusHaar d)
      (Filter.Eventually.of_forall hpt)
    rw [Measure.real, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at hint
    calc |∫ x : Torus d, uLim.slice s x *
            (((mSeq r).slice s).toContinuousMapOfPos (mul_pos hα0 hs) x -
              (mLim.slice s).toContinuousMapOfPos (mul_pos hα0 hs) x) ∂(torusHaar d)|
        ≤ ‖uLim‖ * ‖((mSeq r).slice s).toContinuousMapOfPos (mul_pos hα0 hs) -
            (mLim.slice s).toContinuousMapOfPos (mul_pos hα0 hs)‖ := hint
      _ ≤ U * ‖((mSeq r).slice s).toContinuousMapOfPos (mul_pos hα0 hs) -
            (mLim.slice s).toContinuousMapOfPos (mul_pos hα0 hs)‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [U]; linarith) (norm_nonneg _)
      _ < U * (ε / U) := mul_lt_mul_of_pos_left hdist hU
      _ = ε := mul_div_cancel₀ ε hU.ne'
  have hsum : Tendsto (fun r ↦ spaceTimePairingZero hT.le uLim
        (SpaceTimePseudomeasure.castLE hT.le hα0.le mLim) s + (c₀ r + d₀ r))
      atTop (𝓝 (spaceTimePairingZero hT.le uLim
        (SpaceTimePseudomeasure.castLE hT.le hα0.le mLim) s + (0 + 0))) :=
    tendsto_const_nhds.add (hc₀.add hd₀)
  rw [add_zero, add_zero] at hsum
  refine hsum.congr fun r ↦ ?_
  dsimp only [c₀, d₀]
  have hsub1 : spaceTimePairingZero hT.le (uSeq r - uLim)
      (SpaceTimePseudomeasure.castLE hT.le hα0.le (mSeq r)) s =
      spaceTimePairingZero hT.le (uSeq r)
        (SpaceTimePseudomeasure.castLE hT.le hα0.le (mSeq r)) s -
        spaceTimePairingZero hT.le uLim
          (SpaceTimePseudomeasure.castLE hT.le hα0.le (mSeq r)) s := by
    rw [map_sub, sub_apply, ContinuousMap.sub_apply]
  have hsub2 : spaceTimePairingZero hT.le uLim
      (SpaceTimePseudomeasure.castLE hT.le hα0.le (mSeq r - mLim)) s =
      spaceTimePairingZero hT.le uLim (SpaceTimePseudomeasure.castLE hT.le hα0.le (mSeq r)) s -
        spaceTimePairingZero hT.le uLim (SpaceTimePseudomeasure.castLE hT.le hα0.le mLim) s := by
    rw [map_sub, map_sub, ContinuousMap.sub_apply]
  rw [hsub1, hsub2]; ring

private lemma mulWienerPM_coeff_eq_torusFourierCoeff_mul {d : ℕ} {T α : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 < α) (w : SpaceTimeWiener d T 0) (m : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) {s : Set.Icc (0 : ℝ) T} (hs : 0 < (s : ℝ)) :
    (mulWienerPseudomeasure (α := 0) (β := 0) hT le_rfl (by simp) w
        (SpaceTimePseudomeasure.castLE hT hα0.le m)).coeff k s =
      torusFourierCoeff ((w.slice s).toContinuousMap *
        (m.slice s).toContinuousMapOfPos (mul_pos hα0 hs)) k := by
  have hm_sum : Summable fun j : Fin d → ℤ ↦
      ‖torusFourierCoeff ((m.slice s).toContinuousMapOfPos (mul_pos hα0 hs)) j‖ := by
    simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using
      ((m.slice s).toWienerSpace (mul_pos hα0 hs)
        (mul_pos hα0 hs)).summable_norm_fourierCoeff le_rfl
  rw [mulWienerPseudomeasure_coeff,
    torusFourierCoeff_mul ((w.slice s).summable_norm_fourierCoeff le_rfl) hm_sum k]
  congr 1 with j
  rw [WienerSpace.coe_toContinuousMap, SpaceTimeWiener.torusFourierCoeff_slice,
    PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos, SpaceTimePseudomeasure.castLE_coeff,
    SpaceTimePseudomeasure.slice_coeff]

private lemma tendsto_slice_of_spaceTimeWiener {d : ℕ} {T : ℝ} {wSeq : ℕ → SpaceTimeWiener d T 0}
    {wLim : SpaceTimeWiener d T 0} (hw : Tendsto wSeq atTop (𝓝 wLim))
    (s : Set.Icc (0 : ℝ) T) :
    Tendsto (fun r ↦ (wSeq r).slice s) atTop (𝓝 (wLim.slice s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 hw ε hε
  refine ⟨R, fun r hr ↦ ?_⟩
  have hsub : (wSeq r).slice s - wLim.slice s = (wSeq r - wLim).slice s := by ext x; simp
  rw [dist_eq_norm, hsub]
  exact ((wSeq r - wLim).norm_slice_le s).trans_lt (by simpa [dist_eq_norm] using hR r hr)

/-- Subsequence compactness and passage to the limit for uniformly bounded mild solutions under
weak-$\ast$ convergence of initial Radon measures: extracts a subsequence converging uniformly in
$v$ on $\mathbb{T}^d \times [0, T]$ and weak-$\ast$ in $\mathcal{BM}(\mathbb{T}^d)$ at every
$t \in [0, T]$ to a mild solution $(v^\infty, m^\infty)$ with initial datum $m_0$. -/
theorem exists_subseq_mildSolution_limit {d : ℕ} {T α : ℝ} (hT : 0 < T) (hα0 : 0 < α)
    (hα1 : α < 1) {f₁ f₂ g₁ : ∀ β : ℝ, VecSpaceTimeWiener d T β → SpaceTimeWiener d T β}
    {g₂ : ∀ β : ℝ, VecSpaceTimeWiener d T β → VecSpaceTimeWiener d T β}
    (hScale : HamiltonianScaleAssumption f₁ f₂ g₁ g₂)
    {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hH : HamiltonianAssumptionAt (f₁ (α * T)) (f₂ (α * T)) (g₁ (α * T)) (g₂ (α * T))
      cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ} (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    {μ₀Seq : ℕ → BoundedRadonMeasure d} {μ₀ : BoundedRadonMeasure d}
    (hμ₀ : TendstoWeakStarBM μ₀Seq μ₀)
    {vSeq : ℕ → VecSpaceTimeWiener d T (α * T)} {mSeq : ℕ → SpaceTimePseudomeasure d T α}
    {Mᵥ M : ℝ}
    (hsol : ∀ n, IsMildSolution hT.le hα0.le hα1 (f₁ (α * T)) (g₁ (α * T))
      (f₂ (α * T)) (g₂ (α * T)) G (BoundedRadonMeasure.toPseudomeasure d (μ₀Seq n))
      (vSeq n) (mSeq n))
    (hv : ∀ n, ‖vSeq n‖ ≤ Mᵥ) (hm : ∀ n, ‖mSeq n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (vTilde : VecSpaceTimeWiener d T (α * T)) (mTilde : SpaceTimePseudomeasure d T α),
        IsMildSolution hT.le hα0.le hα1 (f₁ (α * T)) (g₁ (α * T)) (f₂ (α * T)) (g₂ (α * T)) G
          (BoundedRadonMeasure.toPseudomeasure d μ₀) vTilde mTilde ∧
        ‖vTilde‖ ≤ Mᵥ ∧ ‖mTilde‖ ≤ M ∧
        (∀ i : Fin d, Tendsto (fun r ↦ (vSeq (φ r) i).toContinuousMap) atTop
          (𝓝 (vTilde i).toContinuousMap)) ∧
        (∀ t : Set.Icc (0 : ℝ) T,
          TendstoWeakStarBM (fun r ↦ mildSliceMeasure hα0 (μ₀Seq (φ r)) (mSeq (φ r)) t)
            (mildSliceMeasure hα0 μ₀ mTilde t)) := by
  rcases hH with ⟨hf₁, hg₁, hf₂, hg₂⟩
  have hMᵥ : 0 ≤ Mᵥ := (norm_nonneg (vSeq 0)).trans (hv 0)
  have hM : 0 ≤ M := (norm_nonneg (mSeq 0)).trans (hm 0)
  have hβ : 0 < α * T := mul_pos hα0 hT
  obtain ⟨φ, hφ_mono, ⟨vLim, hv_lim⟩, hm_diag⟩ :=
    exists_subseq_uniform_limit_mildSolution hT hα0 hα1 hf₁ hg₁ hf₂ hg₂ hG hsol hv hm
  let vTilde : VecSpaceTimeWiener d T (α * T) :=
    VecSpaceTimeWiener.ofUniformLimit (fun r ↦ hv (φ r)) hv_lim
  have hvTilde_norm : ‖vTilde‖ ≤ Mᵥ := VecSpaceTimeWiener.norm_ofUniformLimit_le _ _
  have hvTilde_cts (i : Fin d) : (vTilde i).toContinuousMap = vLim i :=
    VecSpaceTimeWiener.toContinuousMap_ofUniformLimit _ _ i
  let m₀PM := BoundedRadonMeasure.toPseudomeasure d μ₀
  let idxOfPos : Set.Icc (0 : ℝ) T → ℕ := fun t ↦ Nat.ceil (T / (t : ℝ))
  have hσPos (j : ℕ) : 0 < T / ((j : ℝ) + 2) := div_pos hT (by positivity)
  have hσLeT (j : ℕ) : T / ((j : ℝ) + 2) ≤ T := div_le_self hT.le (by linarith)
  have hσ_le_t {t : Set.Icc (0 : ℝ) T} (ht : 0 < (t : ℝ)) :
      T / ((idxOfPos t : ℝ) + 2) ≤ (t : ℝ) := by
    have hceil : T / (t : ℝ) ≤ (idxOfPos t : ℝ) := Nat.le_ceil (T / (t : ℝ))
    have hmul : T ≤ (t : ℝ) * ((idxOfPos t : ℝ) + 2) := by
      calc T = (t : ℝ) * (T / (t : ℝ)) := (mul_div_cancel₀ T ht.ne').symm
        _ ≤ (t : ℝ) * ((idxOfPos t : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hceil]) ht.le
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (idxOfPos t : ℝ) + 2)).2 hmul
  choose mLim hmLim using hm_diag
  let mTildeFun : (Fin d → ℤ) → Set.Icc (0 : ℝ) T → ℂ := fun k t ↦
    if ht : 0 < (t : ℝ) then
      torusFourierCoeff
        (fun x ↦ mLim (idxOfPos t) (x, ⟨(t : ℝ), hσ_le_t ht, t.2.2⟩)) k
    else m₀PM.coeff k
  have hm_coeff_lim (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
      Tendsto (fun r ↦ (mSeq (φ r)).coeff k t) atTop (𝓝 (mTildeFun k t)) := by
    dsimp only [mTildeFun]; split_ifs with ht
    · let j := idxOfPos t
      let t' : Set.Icc (T / ((j : ℝ) + 2)) T := ⟨(t : ℝ), hσ_le_t ht, t.2.2⟩
      let sliceOfPos : C(Torus d × Set.Icc (T / ((j : ℝ) + 2)) T, ℝ) → C(Torus d, ℝ) :=
        fun F ↦ ⟨fun x ↦ F (x, t'), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hslice_cts : Continuous sliceOfPos := by
        rw [Metric.continuous_iff]; intro F ε hε; refine ⟨ε, hε, fun G hG ↦ ?_⟩
        rw [dist_eq_norm]
        exact ((ContinuousMap.norm_le _ (norm_nonneg (G - F))).2 fun x ↦
          (G - F).norm_coe_le_norm (x, t')).trans_lt (by simpa [dist_eq_norm] using hG)
      have hlim_slice := ((continuous_torusFourierCoeff k).comp hslice_cts).tendsto (mLim j)
        |>.comp (hmLim j)
      refine hlim_slice.congr fun r ↦ ?_
      change torusFourierCoeff (fun x ↦ (mSeq (φ r)).toContinuousMapOnIcc hα0
        (hσPos j) (hσLeT j) (x, t')) k = (mSeq (φ r)).coeff k t
      have hfun : (fun x : Torus d ↦ (mSeq (φ r)).toContinuousMapOnIcc hα0
          (hσPos j) (hσLeT j) (x, t')) =
          ((mSeq (φ r)).slice t).toContinuousMapOfPos (mul_pos hα0 ht) := by
        ext x
        rw [SpaceTimePseudomeasure.toContinuousMapOnIcc_apply]
      rw [hfun, PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos,
        SpaceTimePseudomeasure.slice_coeff]
    · have ht0 : t = ⟨0, Set.left_mem_Icc.2 hT.le⟩ :=
        Subtype.ext (le_antisymm (le_of_not_gt ht) t.2.1)
      subst ht0
      have hlim0 := (hμ₀.tendsto_fourierCoeff k).comp hφ_mono.tendsto_atTop
      dsimp only [m₀PM]; rw [BoundedRadonMeasure.toPseudomeasure_coeff]
      refine hlim0.congr fun r ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← BoundedRadonMeasure.toPseudomeasure_coeff, ← (hsol (φ r)).sliceZero_eq,
        SpaceTimePseudomeasure.sliceZero_coeff]
  rcases isPowerLipschitz_iff.1 hf₁ with ⟨hcf₁, hpf₁, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₁ with ⟨hcg₁, hpg₁, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, hpf₂, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, hpg₂, _, _, _, _⟩
  have hmTildeFun_cont (k : Fin d → ℤ) : Continuous (mTildeFun k) := by
    let Lk : ℝ := freqNorm k ^ 2 * M +
      (freqNorm k + T * freqNorm k ^ 3) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M
    have hLk : 0 ≤ Lk := by
      have hfk : 0 ≤ freqNorm k := freqNorm_nonneg k
      have : 0 ≤ Mᵥ ^ (pf₂ + pg₂) := Real.rpow_nonneg hMᵥ _
      dsimp [Lk]; positivity
    have hlip (t₁ t₂ : Set.Icc (0 : ℝ) T) :
        ‖mTildeFun k t₁ - mTildeFun k t₂‖ ≤ Lk * |(t₁ : ℝ) - (t₂ : ℝ)| :=
      le_of_tendsto ((hm_coeff_lim k t₁).sub (hm_coeff_lim k t₂)).norm
        (Filter.Eventually.of_forall fun r ↦
          norm_mildSolution_coeff_sub_global_le hT.le hα0.le hα1 hf₂ hg₂ (hsol (φ r))
            (hv (φ r)) (hm (φ r)) k t₁ t₂)
    rw [Metric.continuous_iff]; intro t₁ ε hε
    refine ⟨ε / (Lk + 1), div_pos hε (by linarith only [hLk]), fun t₂ ht₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at ht₂
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖mTildeFun k t₁ - mTildeFun k t₂‖
        ≤ Lk * |(t₁ : ℝ) - (t₂ : ℝ)| := hlip t₁ t₂
      _ ≤ (Lk + 1) * |(t₁ : ℝ) - (t₂ : ℝ)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (Lk + 1) * (ε / (Lk + 1)) := by
          rw [abs_sub_comm]; exact mul_lt_mul_of_pos_left ht₂ (by linarith only [hLk])
      _ = ε := mul_div_cancel₀ ε (by linarith only [hLk] : Lk + 1 ≠ 0)
  let mTildeCoeff : (Fin d → ℤ) → C(Set.Icc (0 : ℝ) T, ℂ) := fun k ↦
    ⟨mTildeFun k, hmTildeFun_cont k⟩
  have hmTilde_conj (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
      mTildeCoeff (-k) t = conj (mTildeCoeff k t) :=
    tendsto_nhds_unique (hm_coeff_lim (-k) t) <|
      (Complex.continuous_conj.tendsto _).comp (hm_coeff_lim k t) |>.congr fun r ↦
        ((mSeq (φ r)).conj_coeff k t).symm
  have hmTilde_bdd (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
      Real.exp (α * (t : ℝ) * freqNorm k) * ‖mTildeCoeff k t‖ ≤ M :=
    le_of_tendsto ((hm_coeff_lim k t).norm.const_mul (Real.exp (α * (t : ℝ) * freqNorm k)))
      (Filter.Eventually.of_forall fun r ↦
        ((mSeq (φ r)).exp_mul_norm_coeff_le_norm k t).trans (hm (φ r)))
  let mTilde : SpaceTimePseudomeasure d T α :=
    SpaceTimePseudomeasure.ofPointwiseBound mTildeCoeff hmTilde_conj hM hmTilde_bdd
  have hmTilde_norm : ‖mTilde‖ ≤ M :=
    (SpaceTimePseudomeasure.norm_le_iff hM).2 fun k t ↦ by
      rw [SpaceTimePseudomeasure.ofPointwiseBound_coeff]; exact hmTilde_bdd k t
  have hmTilde_zero : mTilde.sliceZero hT.le = m₀PM := by
    ext k
    rw [SpaceTimePseudomeasure.sliceZero_coeff, SpaceTimePseudomeasure.ofPointwiseBound_coeff]
    change mTildeFun k ⟨0, Set.left_mem_Icc.2 hT.le⟩ = _
    simp [mTildeFun]
  have hmTilde_slice_eq (s : Set.Icc (0 : ℝ) T) (hs : 0 < (s : ℝ)) :
      (mTilde.slice s).toContinuousMapOfPos (mul_pos hα0 hs) =
        ⟨fun x ↦ mLim (idxOfPos s) (x, ⟨(s : ℝ), hσ_le_t hs, s.2.2⟩),
          (mLim (idxOfPos s)).continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
    apply eq_of_torusFourierCoeff_eq; ext k
    rw [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos,
      SpaceTimePseudomeasure.slice_coeff, SpaceTimePseudomeasure.ofPointwiseBound_coeff]
    change mTildeFun k s = _
    dsimp only [mTildeFun]; simp [hs]
  have hm_slice_lim (s : Set.Icc (0 : ℝ) T) (hs : 0 < (s : ℝ)) :
      Tendsto (fun r ↦ ((mSeq (φ r)).slice s).toContinuousMapOfPos (mul_pos hα0 hs)) atTop
        (𝓝 ((mTilde.slice s).toContinuousMapOfPos (mul_pos hα0 hs))) := by
    rw [hmTilde_slice_eq s hs]
    let j := idxOfPos s
    let s' : Set.Icc (T / ((j : ℝ) + 2)) T := ⟨(s : ℝ), hσ_le_t hs, s.2.2⟩
    let sliceOfPos : C(Torus d × Set.Icc (T / ((j : ℝ) + 2)) T, ℝ) → C(Torus d, ℝ) :=
      fun F ↦ ⟨fun x ↦ F (x, s'), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hslice_cts : Continuous sliceOfPos := by
      rw [Metric.continuous_iff]; intro F ε hε; refine ⟨ε, hε, fun G hG ↦ ?_⟩
      rw [dist_eq_norm]
      exact ((ContinuousMap.norm_le _ (norm_nonneg (G - F))).2 fun x ↦
        (G - F).norm_coe_le_norm (x, s')).trans_lt (by simpa [dist_eq_norm] using hG)
    refine ((hslice_cts.tendsto (mLim j)).comp (hmLim j)).congr fun r ↦ ?_
    ext x; dsimp only [Function.comp_apply, sliceOfPos, ContinuousMap.coe_mk]
    rw [SpaceTimePseudomeasure.toContinuousMapOnIcc_apply]
  have hmTerm_lim : Tendsto (fun r ↦ (mSeq (φ r)).sliceTerminal hT.le) atTop
      (𝓝 (mTilde.sliceTerminal hT.le)) :=
    tendsto_terminalSlice_of_pointwise hT hα0 hα1 hf₂ hg₂ (fun r ↦ hsol (φ r))
      (fun r ↦ hv (φ r)) (fun r ↦ hm (φ r)) fun k ↦ by
        rw [SpaceTimePseudomeasure.ofPointwiseBound_coeff]; exact hm_coeff_lim k _
  have hv_zero_lim : Tendsto (fun r ↦ VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r))) atTop
      (𝓝 (VecSpaceTimeWiener.castLE hβ.le vTilde)) :=
    VecSpaceTimeWiener.tendsto_castLE_ofUniformLimit hβ (fun r ↦ hv (φ r)) hv_lim
  rcases hScale with ⟨hcast, hLip⟩
  rcases hLip 0 ⟨le_rfl, zero_lt_one⟩ with ⟨⟨_, _, _, _, hf₁0⟩, ⟨_, _, _, _, hg₁0⟩,
    ⟨_, _, _, _, hf₂0⟩, ⟨_, _, _, _, hg₂0⟩⟩
  rw [zero_mul] at hf₁0 hg₁0 hf₂0 hg₂0
  have hf₁_lim : Tendsto (fun r ↦ f₁ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r)))) atTop
      (𝓝 (f₁ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde))) :=
    (continuous_of_isPowerLipschitz hf₁0).tendsto _ |>.comp hv_zero_lim
  have hg₁_lim : Tendsto (fun r ↦ g₁ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r)))) atTop
      (𝓝 (g₁ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde))) :=
    (continuous_of_isPowerLipschitz hg₁0).tendsto _ |>.comp hv_zero_lim
  have hf₂_lim : Tendsto (fun r ↦ f₂ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r)))) atTop
      (𝓝 (f₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde))) :=
    (continuous_of_isPowerLipschitz hf₂0).tendsto _ |>.comp hv_zero_lim
  have hg₂_lim : Tendsto (fun r ↦ g₂ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r)))) atTop
      (𝓝 (g₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde))) :=
    (continuous_of_isPowerLipschitz hg₂0).tendsto _ |>.comp hv_zero_lim
  have hf₁_cast (v : VecSpaceTimeWiener d T (α * T)) :
      SpaceTimeWiener.castLE hβ.le (f₁ (α * T) v) = f₁ 0 (VecSpaceTimeWiener.castLE hβ.le v) :=
    (hcast hβ.le v).1
  have hf₂_cast (v : VecSpaceTimeWiener d T (α * T)) :
      SpaceTimeWiener.castLE hβ.le (f₂ (α * T) v) = f₂ 0 (VecSpaceTimeWiener.castLE hβ.le v) :=
    (hcast hβ.le v).2.1
  have hg₁_cast (v : VecSpaceTimeWiener d T (α * T)) :
      SpaceTimeWiener.castLE hβ.le (g₁ (α * T) v) = g₁ 0 (VecSpaceTimeWiener.castLE hβ.le v) :=
    (hcast hβ.le v).2.2.1
  have hg₂_cast (v : VecSpaceTimeWiener d T (α * T)) :
      VecSpaceTimeWiener.castLE hβ.le (g₂ (α * T) v) = g₂ 0 (VecSpaceTimeWiener.castLE hβ.le v) :=
    (hcast hβ.le v).2.2.2
  have hp1_lim (s : Set.Icc (0 : ℝ) T) (hs : 0 < (s : ℝ)) :
      Tendsto (fun r ↦ spaceTimePairing hT.le hα0.le (f₁ (α * T) (vSeq (φ r))) (mSeq (φ r)) s)
        atTop (𝓝 (spaceTimePairing hT.le hα0.le (f₁ (α * T) vTilde) mTilde s)) := by
    have heq := tendsto_spaceTimePairingZero_of_slices hT hα0 hf₁_lim (fun r ↦ hm (φ r))
      hm_slice_lim hs
    have hlim_eq : spaceTimePairing hT.le hα0.le (f₁ (α * T) vTilde) mTilde s =
        spaceTimePairingZero hT.le (f₁ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde))
          (SpaceTimePseudomeasure.castLE hT.le hα0.le mTilde) s := by
      rw [spaceTimePairing_eq_zero_castLE hT.le hα0.le, hf₁_cast]
    rw [hlim_eq]
    refine heq.congr fun r ↦ ?_
    rw [spaceTimePairing_eq_zero_castLE hT.le hα0.le, hf₁_cast]
  have hp2_lim (s : Set.Icc (0 : ℝ) T) (hs : 0 < (s : ℝ)) :
      Tendsto (fun r ↦ spaceTimePairing hT.le hα0.le (f₂ (α * T) (vSeq (φ r))) (mSeq (φ r)) s)
        atTop (𝓝 (spaceTimePairing hT.le hα0.le (f₂ (α * T) vTilde) mTilde s)) := by
    have heq := tendsto_spaceTimePairingZero_of_slices hT hα0 hf₂_lim (fun r ↦ hm (φ r))
      hm_slice_lim hs
    have hlim_eq : spaceTimePairing hT.le hα0.le (f₂ (α * T) vTilde) mTilde s =
        spaceTimePairingZero hT.le (f₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde))
          (SpaceTimePseudomeasure.castLE hT.le hα0.le mTilde) s := by
      rw [spaceTimePairing_eq_zero_castLE hT.le hα0.le, hf₂_cast]
    rw [hlim_eq]
    refine heq.congr fun r ↦ ?_
    rw [spaceTimePairing_eq_zero_castLE hT.le hα0.le, hf₂_cast]
  have hmTilde_fp : mTilde = mfgMap2 hT.le hα0.le hα1 (f₂ (α * T)) (g₂ (α * T)) m₀PM
      vTilde mTilde := by
    ext k t
    have hlhs : Tendsto (fun r ↦ (mSeq (φ r)).coeff k t) atTop (𝓝 (mTilde.coeff k t)) := by
      rw [SpaceTimePseudomeasure.ofPointwiseBound_coeff]
      exact hm_coeff_lim k t
    have hrhs_heat : Tendsto (fun r ↦
        (forwardHeatPM hT.le hα0.le hα1.le
          (BoundedRadonMeasure.toPseudomeasure d (μ₀Seq (φ r)))).coeff k t)
        atTop (𝓝 ((forwardHeatPM hT.le hα0.le hα1.le m₀PM).coeff k t)) := by
      simp_rw [forwardHeatPM_coeff, BoundedRadonMeasure.toPseudomeasure_coeff]
      dsimp only [m₀PM]; rw [BoundedRadonMeasure.toPseudomeasure_coeff]
      exact tendsto_const_nhds.mul ((hμ₀.tendsto_fourierCoeff k).comp hφ_mono.tendsto_atTop)
    have hrhs_duhamel : Tendsto (fun r ↦
        (duhamelPlus hT.le hα0.le hα1 (nonlocalHamiltonian2 hT.le hα0.le
          (f₂ (α * T)) (g₂ (α * T)) (vSeq (φ r)) (mSeq (φ r))) (mSeq (φ r))).coeff k t)
        atTop (𝓝 ((duhamelPlus hT.le hα0.le hα1 (nonlocalHamiltonian2 hT.le hα0.le
          (f₂ (α * T)) (g₂ (α * T)) vTilde mTilde) mTilde).coeff k t)) := by
      simp_rw [duhamelPlus_coeff]
      by_cases ht0 : (t : ℝ) = 0
      · simp [ht0]
      · let CH₂ : ℝ := cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M
        have hCH₂ : 0 ≤ CH₂ :=
          mul_nonneg (mul_nonneg (mul_nonneg hcf₂ hcg₂) (Real.rpow_nonneg hMᵥ _)) hM
        refine tendsto_intervalIntegral_of_le_of_dominated (B := freqNorm k * CH₂ * M) t.2.1
          (fun r ↦ ?_) (fun r s hs ↦ ?_) fun s hs ↦ ?_
        · refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).mul ?_
          apply continuous_sum_finset; intro n _
          exact continuous_const.mul
            (((mulWienerPseudomeasure hT.le hα0.le le_rfl _ _).coeff k).continuous.comp
              (continuous_clampIcc hT.le))
        · have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
          rw [clampIcc_of_mem hT.le hs_mem, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_nonneg _)]
          have hexp : Real.exp (-freqNorm k ^ 2 * ((t : ℝ) - s)) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (freqNorm k), sub_nonneg.2 hs.2])
          let H₂r := nonlocalHamiltonian2 hT.le hα0.le (f₂ (α * T)) (g₂ (α * T))
            (vSeq (φ r)) (mSeq (φ r))
          have hH₂ : ‖H₂r‖ ≤ CH₂ :=
            (norm_nonlocalHamiltonian2_le hT.le hα0.le hf₂ hg₂ _ _).trans <| mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hv (φ r))
                (add_nonneg hpf₂ hpg₂)) (mul_nonneg hcf₂ hcg₂)) (hm (φ r)) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hcf₂ hcg₂) (Real.rpow_nonneg hMᵥ _))
          have hsum_le : ‖∑ n : Fin d, Complex.I * (k n : ℂ) *
              (mulWienerPseudomeasure hT.le hα0.le le_rfl (H₂r n) (mSeq (φ r))).coeff k
                ⟨s, hs_mem⟩‖ ≤ freqNorm k * CH₂ * M := by
            calc ‖∑ n : Fin d, _‖
                ≤ ∑ n : Fin d, ‖Complex.I * (k n : ℂ) *
                    (mulWienerPseudomeasure hT.le hα0.le le_rfl (H₂r n) (mSeq (φ r))).coeff k
                      ⟨s, hs_mem⟩‖ := norm_sum_le _ _
              _ ≤ ∑ n : Fin d, freqNorm k * (‖H₂r n‖ * M) := by
                  refine Finset.sum_le_sum fun n _ ↦ ?_
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
                  have hpm := ((mulWienerPseudomeasure hT.le hα0.le le_rfl (H₂r n)
                    (mSeq (φ r))).norm_coeff_le_norm hα0.le k ⟨s, hs_mem⟩).trans
                    ((norm_mulWienerPseudomeasure_le hT.le hα0.le le_rfl (H₂r n)
                      (mSeq (φ r))).trans (mul_le_mul_of_nonneg_left (hm (φ r)) (norm_nonneg _)))
                  exact mul_le_mul (abs_coord_le_freqNorm k n) hpm
                    (norm_nonneg _) (freqNorm_nonneg k)
              _ = freqNorm k * ‖H₂r‖ * M := by
                  simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum,
                    ← VecSpaceTimeWiener.norm_eq_sum]
              _ ≤ freqNorm k * CH₂ * M := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hH₂ (freqNorm_nonneg k)) hM
          exact (mul_le_mul hexp hsum_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
          let sI : Set.Icc (0 : ℝ) T := ⟨s, hs_mem⟩
          have hs_pos : 0 < (sI : ℝ) := hs.1
          rw [clampIcc_of_mem hT.le hs_mem]
          refine tendsto_const_nhds.mul (tendsto_sum_finset Finset.univ fun n _ ↦
            tendsto_const_nhds.mul ?_)
          have hmul_eq (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
              (mulWienerPseudomeasure hT.le hα0.le le_rfl
                (nonlocalHamiltonian2 hT.le hα0.le (f₂ (α * T)) (g₂ (α * T)) v m n) m).coeff k
                  ⟨s, hs_mem⟩ =
                torusFourierCoeff
                  ((spaceTimePairing hT.le hα0.le (f₂ (α * T) v) m sI •
                    ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le v) n).slice sI)).toContinuousMap *
                    (m.slice sI).toContinuousMapOfPos (mul_pos hα0 hs_pos)) k := by
            have hcastW : SpaceTimeWiener.castLE hβ.le
                (nonlocalHamiltonian2 hT.le hα0.le (f₂ (α * T)) (g₂ (α * T)) v m n) =
                SpaceTimeWiener.timeSMul (spaceTimePairing hT.le hα0.le (f₂ (α * T) v) m)
                  (g₂ 0 (VecSpaceTimeWiener.castLE hβ.le v) n) := by
              rw [← hg₂_cast v]; ext p; simp [nonlocalHamiltonian2_coord_apply]
            have hsliceW : (SpaceTimeWiener.castLE hβ.le
                (nonlocalHamiltonian2 hT.le hα0.le (f₂ (α * T)) (g₂ (α * T)) v m n)).slice sI =
                spaceTimePairing hT.le hα0.le (f₂ (α * T) v) m sI •
                  ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le v) n).slice sI) := by
              rw [hcastW]; ext x; simp
            have hmw : (mulWienerPseudomeasure hT.le hα0.le le_rfl
                (nonlocalHamiltonian2 hT.le hα0.le (f₂ (α * T)) (g₂ (α * T)) v m n) m).coeff k
                  ⟨s, hs_mem⟩ =
                (mulWienerPseudomeasure (α := 0) (β := 0) hT.le le_rfl (by simp)
                  (SpaceTimeWiener.castLE hβ.le
                    (nonlocalHamiltonian2 hT.le hα0.le (f₂ (α * T)) (g₂ (α * T)) v m n))
                  (SpaceTimePseudomeasure.castLE hT.le hα0.le m)).coeff k sI := by
              rw [mulWienerPseudomeasure_coeff, mulWienerPseudomeasure_coeff]
              dsimp only [sI]; congr 1 with j; simp
            rw [hmw, mulWienerPM_coeff_eq_torusFourierCoeff_mul hT.le hα0 _ m k hs_pos, hsliceW]
          simp_rw [hmul_eq]
          have hg₂n_lim : Tendsto (fun r ↦
              ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r))) n).slice sI).toContinuousMap)
              atTop (𝓝 ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde) n).slice
                sI).toContinuousMap) := by
            have hg₂n_coord : Tendsto (fun r ↦
                g₂ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r))) n) atTop
                (𝓝 (g₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde) n)) := by
              rw [Metric.tendsto_atTop] at hg₂_lim ⊢; intro ε hε
              obtain ⟨R, hR⟩ := hg₂_lim ε hε
              refine ⟨R, fun r hr ↦ ?_⟩
              rw [dist_eq_norm, ← PiLp.sub_apply]
              exact (VecSpaceTimeWiener.norm_apply_le _ n).trans_lt
                (by simpa [dist_eq_norm] using hR r hr)
            have hcoord : Tendsto (fun r ↦
                (g₂ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r))) n).slice sI) atTop
                (𝓝 ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde) n).slice sI)) :=
              tendsto_slice_of_spaceTimeWiener hg₂n_coord sI
            rw [Metric.tendsto_atTop] at hcoord ⊢; intro ε hε
            obtain ⟨R, hR⟩ := hcoord ε hε
            refine ⟨R, fun r hr ↦ ?_⟩
            have hsub_cts :
                ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r))) n).slice sI).toContinuousMap -
                  ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde) n).slice sI).toContinuousMap =
                ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r))) n).slice sI -
                  (g₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde) n).slice sI).toContinuousMap := by
              ext x; simp
            rw [dist_eq_norm, hsub_cts]
            exact (WienerSpace.norm_toContinuousMap_le _ le_rfl).trans_lt
              (by simpa [dist_eq_norm] using hR r hr)
          have hprod : Tendsto (fun r ↦
              ((spaceTimePairing hT.le hα0.le (f₂ (α * T) (vSeq (φ r))) (mSeq (φ r)) sI •
                ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r))) n).slice
                  sI)).toContinuousMap *
                ((mSeq (φ r)).slice sI).toContinuousMapOfPos (mul_pos hα0 hs_pos))) atTop
              (𝓝 ((spaceTimePairing hT.le hα0.le (f₂ (α * T) vTilde) mTilde sI •
                ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde) n).slice sI)).toContinuousMap *
                (mTilde.slice sI).toContinuousMapOfPos (mul_pos hα0 hs_pos))) := by
            have hsmul : Tendsto (fun r ↦
                spaceTimePairing hT.le hα0.le (f₂ (α * T) (vSeq (φ r))) (mSeq (φ r)) sI •
                  ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r))) n).slice
                    sI).toContinuousMap)
                atTop (𝓝 (spaceTimePairing hT.le hα0.le (f₂ (α * T) vTilde) mTilde sI •
                  ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde) n).slice
                    sI).toContinuousMap)) :=
              (hp2_lim sI hs_pos).smul hg₂n_lim
            have hsmul' : Tendsto (fun r ↦
                (spaceTimePairing hT.le hα0.le (f₂ (α * T) (vSeq (φ r))) (mSeq (φ r)) sI •
                  ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r))) n).slice
                    sI)).toContinuousMap)
                atTop (𝓝 (spaceTimePairing hT.le hα0.le (f₂ (α * T) vTilde) mTilde sI •
                  ((g₂ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde) n).slice
                    sI)).toContinuousMap) := by
              simpa only [wiener_toCts_smul] using hsmul
            exact hsmul'.mul (hm_slice_lim sI hs_pos)
          exact ((continuous_torusFourierCoeff k).tendsto _).comp hprod
    have hrhs_all := hrhs_heat.add hrhs_duhamel
    refine tendsto_nhds_unique hlhs (hrhs_all.congr fun r ↦ ?_)
    rw [← ContinuousMap.add_apply, ← SpaceTimePseudomeasure.add_coeff, ← mfgMap2_def,
      ← (hsol (φ r)).2]
  have hvTilde_fp : vTilde = mfgMap1 hT.le hα0.le hα1 (f₁ (α * T)) (g₁ (α * T))
      (f₂ (α * T)) (g₂ (α * T)) G m₀PM vTilde mTilde := by
    ext i p
    suffices hcoord : vTilde i = mfgMap1 hT.le hα0.le hα1 (f₁ (α * T)) (g₁ (α * T))
        (f₂ (α * T)) (g₂ (α * T)) G m₀PM vTilde mTilde i from DFunLike.congr_fun hcoord p
    apply SpaceTimeWiener.ext_fourierCoeff; intro k; ext t
    have hlhs : Tendsto (fun r ↦
        spaceTimeFourierCoeff (vSeq (φ r) i).toContinuousMap k t) atTop
        (𝓝 (spaceTimeFourierCoeff (vTilde i).toContinuousMap k t)) := by
      rw [hvTilde_cts i]
      exact ((continuous_spaceTimeFourierCoeff k t).tendsto (vLim i)).comp (hv_lim i)
    have hrhs_grad : Tendsto (fun r ↦ spaceTimeFourierCoeff
        (backwardHeatGrad hT.le hβ.le
          (G (terminalDist hT.le hα0.le hα1 (f₂ (α * T)) (g₂ (α * T))
            (BoundedRadonMeasure.toPseudomeasure d (μ₀Seq (φ r)))
            (vSeq (φ r)) (mSeq (φ r)))) i).toContinuousMap
        k t) atTop (𝓝 (spaceTimeFourierCoeff
        (backwardHeatGrad hT.le hβ.le (G (terminalDist hT.le hα0.le hα1 (f₂ (α * T)) (g₂ (α * T))
          m₀PM vTilde mTilde)) i).toContinuousMap k t)) := by
      rcases payoffAssumption_iff.1 hG with ⟨_, ⟨_, hΨ₂_mono, hΨ₂_nonneg⟩, _, hcTildeG0, _, hG_lip⟩
      have hG_lim : Tendsto (fun r ↦ G ((mSeq (φ r)).sliceTerminal hT.le)) atTop
          (𝓝 (G (mTilde.sliceTerminal hT.le))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let KG : ℝ := cTildeG * Ψ₂ (2 * M) + 1
        have hKG : 0 < KG := by
          dsimp [KG]; linarith [mul_nonneg hcTildeG0 (hΨ₂_nonneg (2 * M) (by positivity))]
        obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 hmTerm_lim (ε / KG) (div_pos hε hKG)
        refine ⟨R, fun r hr ↦ ?_⟩
        have h1 : ‖(mSeq (φ r)).sliceTerminal hT.le‖ ≤ M :=
          ((mSeq (φ r)).norm_sliceTerminal_le hT.le).trans (hm (φ r))
        have h2 : ‖mTilde.sliceTerminal hT.le‖ ≤ M :=
          (mTilde.norm_sliceTerminal_le hT.le).trans hmTilde_norm
        have hΨ₂_le : Ψ₂ (‖(mSeq (φ r)).sliceTerminal hT.le‖ + ‖mTilde.sliceTerminal hT.le‖) ≤
            Ψ₂ (2 * M) :=
          hΨ₂_mono (Set.mem_Ici.2 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
            (Set.mem_Ici.2 (by positivity)) (by linarith only [h1, h2])
        have hdist : ‖(mSeq (φ r)).sliceTerminal hT.le - mTilde.sliceTerminal hT.le‖ < ε / KG := by
          simpa [dist_eq_norm] using hR r hr
        rw [dist_eq_norm]
        calc ‖G ((mSeq (φ r)).sliceTerminal hT.le) - G (mTilde.sliceTerminal hT.le)‖
            ≤ cTildeG * ‖(mSeq (φ r)).sliceTerminal hT.le - mTilde.sliceTerminal hT.le‖ *
                Ψ₂ (‖(mSeq (φ r)).sliceTerminal hT.le‖ + ‖mTilde.sliceTerminal hT.le‖) :=
              hG_lip _ _
          _ ≤ (cTildeG * Ψ₂ (2 * M)) *
                ‖(mSeq (φ r)).sliceTerminal hT.le - mTilde.sliceTerminal hT.le‖ := by
              rw [mul_right_comm]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hΨ₂_le hcTildeG0) (norm_nonneg _)
          _ ≤ KG * ‖(mSeq (φ r)).sliceTerminal hT.le - mTilde.sliceTerminal hT.le‖ :=
              mul_le_mul_of_nonneg_right (by dsimp [KG]; linarith) (norm_nonneg _)
          _ < KG * (ε / KG) := mul_lt_mul_of_pos_left hdist hKG
          _ = ε := mul_div_cancel₀ ε hKG.ne'
      have hb_lim : Tendsto (fun r ↦
          (backwardHeatGrad hT.le hβ.le
            (G ((mSeq (φ r)).sliceTerminal hT.le)) i).toContinuousMap)
          atTop (𝓝 (backwardHeatGrad hT.le hβ.le
            (G (mTilde.sliceTerminal hT.le)) i).toContinuousMap) := by
        have hbg_cts : Continuous (fun g : WienerC1Space d (α * T) ↦
            backwardHeatGrad hT.le hβ.le g i) := by
          rw [Metric.continuous_iff]; intro a ε hε
          refine ⟨ε / (Real.sqrt d + 1), div_pos hε (by positivity), fun b hb ↦ ?_⟩
          have hsub_eq : backwardHeatGrad hT.le hβ.le b i - backwardHeatGrad hT.le hβ.le a i =
              backwardHeatGrad hT.le hβ.le (b - a) i := by
            symm; rw [map_sub, PiLp.sub_apply]
          rw [dist_eq_norm, hsub_eq]
          have h1 : ‖backwardHeatGrad hT.le hβ.le (b - a) i‖ ≤
              (Real.sqrt d + 1) * ‖b - a‖ := by
            have h2 := (VecSpaceTimeWiener.norm_apply_le _ i).trans
              (norm_backwardHeatGrad_le hT.le hβ.le (b - a))
            have h3 : Real.sqrt d * ‖b - a‖ ≤ (Real.sqrt d + 1) * ‖b - a‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            exact h2.trans h3
          rw [dist_eq_norm] at hb
          exact h1.trans_lt ((mul_lt_mul_of_pos_left hb (by positivity)).trans_eq
            (mul_div_cancel₀ ε (by positivity)))
        exact ((continuous_spaceTimeWienerToCts hβ.le).comp hbg_cts).tendsto _ |>.comp hG_lim
      have hfin := ((continuous_spaceTimeFourierCoeff k t).tendsto _).comp hb_lim
      have hlim_td : terminalDist hT.le hα0.le hα1 (f₂ (α * T)) (g₂ (α * T))
          m₀PM vTilde mTilde = mTilde.sliceTerminal hT.le := by
        rw [← sliceTerminal_mfgMap2, ← hmTilde_fp]
      rw [← hlim_td] at hfin
      exact hfin.congr fun r ↦ by
        dsimp only [Function.comp_apply]
        rw [(hsol (φ r)).terminalDist_eq_sliceTerminal]
    have hrhs_duhamel : Tendsto (fun r ↦ spaceTimeFourierCoeff
        (duhamelMinus hT.le hα0.le (nonlocalHamiltonian1 hT.le hα0.le
          (f₁ (α * T)) (g₁ (α * T)) (vSeq (φ r)) (mSeq (φ r))) i).toContinuousMap k t)
        atTop (𝓝 (spaceTimeFourierCoeff
        (duhamelMinus hT.le hα0.le (nonlocalHamiltonian1 hT.le hα0.le
          (f₁ (α * T)) (g₁ (α * T)) vTilde mTilde) i).toContinuousMap k t)) := by
      simp_rw [spaceTimeFourierCoeff_duhamelMinus_apply]
      apply Tendsto.neg
      by_cases htT : (t : ℝ) = T
      · simp [htT]
      · let CH₁ : ℝ := cf₁ * cg₁ * Mᵥ ^ (pf₁ + pg₁) * M
        have hCH₁ : 0 ≤ CH₁ :=
          mul_nonneg (mul_nonneg (mul_nonneg hcf₁ hcg₁) (Real.rpow_nonneg hMᵥ _)) hM
        refine tendsto_intervalIntegral_of_le_of_dominated (B := freqNorm k * CH₁) t.2.2
          (fun r ↦ ?_) (fun r s hs ↦ ?_) fun s hs ↦ ?_
        · refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const)))).mul
            (continuous_const.mul ((spaceTimeFourierCoeff
              (nonlocalHamiltonian1 hT.le hα0.le (f₁ (α * T)) (g₁ (α * T))
                (vSeq (φ r)) (mSeq (φ r))).toContinuousMap k).continuous.comp
              (continuous_clampIcc hT.le)))
        · have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨t.2.1.trans hs.1.le, hs.2⟩
          rw [clampIcc_of_mem hT.le hs_mem, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_nonneg _), norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_intCast]
          have hexp : Real.exp (-freqNorm k ^ 2 * ((s : ℝ) - (t : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (freqNorm k), sub_nonneg.2 hs.1.le])
          have hH₁ : ‖nonlocalHamiltonian1 hT.le hα0.le (f₁ (α * T)) (g₁ (α * T))
              (vSeq (φ r)) (mSeq (φ r))‖ ≤ CH₁ :=
            (norm_nonlocalHamiltonian1_le hT.le hα0.le hf₁ hg₁ _ _).trans <| mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hv (φ r))
                (add_nonneg hpf₁ hpg₁)) (mul_nonneg hcf₁ hcg₁)) (hm (φ r)) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hcf₁ hcg₁) (Real.rpow_nonneg hMᵥ _))
          have hfc : ‖spaceTimeFourierCoeff (nonlocalHamiltonian1 hT.le hα0.le (f₁ (α * T))
              (g₁ (α * T)) (vSeq (φ r)) (mSeq (φ r))).toContinuousMap k ⟨s, hs_mem⟩‖ ≤ CH₁ :=
            ((spaceTimeFourierCoeff _ k).norm_coe_le_norm ⟨s, hs_mem⟩).trans <|
              (norm_spaceTimeFourierCoeff_le _ k).trans
                ((SpaceTimeWiener.norm_toContinuousMap_le hβ.le _).trans hH₁)
          calc Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) * (|(k i : ℝ)| *
                ‖spaceTimeFourierCoeff _ k ⟨s, hs_mem⟩‖)
              ≤ 1 * (freqNorm k * CH₁) := mul_le_mul hexp
                  (mul_le_mul (abs_coord_le_freqNorm k i) hfc (norm_nonneg _) (freqNorm_nonneg k))
                  (by positivity) zero_le_one
            _ = freqNorm k * CH₁ := one_mul _
        · have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨t.2.1.trans hs.1.le, hs.2⟩
          have hs_pos : 0 < (⟨s, hs_mem⟩ : Set.Icc (0 : ℝ) T).1 := lt_of_le_of_lt t.2.1 hs.1
          rw [clampIcc_of_mem hT.le hs_mem]
          have hfc_eq (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
              spaceTimeFourierCoeff (nonlocalHamiltonian1 hT.le hα0.le (f₁ (α * T)) (g₁ (α * T))
                v m).toContinuousMap k ⟨s, hs_mem⟩ =
                (spaceTimePairing hT.le hα0.le (f₁ (α * T) v) m ⟨s, hs_mem⟩ : ℂ) *
                  spaceTimeFourierCoeff (g₁ 0 (VecSpaceTimeWiener.castLE hβ.le v)).toContinuousMap
                    k ⟨s, hs_mem⟩ := by
            have hcast : SpaceTimeWiener.castLE hβ.le (nonlocalHamiltonian1 hT.le hα0.le
                (f₁ (α * T)) (g₁ (α * T)) v m) =
                SpaceTimeWiener.timeSMul (spaceTimePairing hT.le hα0.le (f₁ (α * T) v) m)
                  (g₁ 0 (VecSpaceTimeWiener.castLE hβ.le v)) := by
              rw [← hg₁_cast v]; ext q; simp [nonlocalHamiltonian1_apply]
            have hcoeff_eq : spaceTimeFourierCoeff (nonlocalHamiltonian1 hT.le hα0.le
                (f₁ (α * T)) (g₁ (α * T)) v m).toContinuousMap k ⟨s, hs_mem⟩ =
                spaceTimeFourierCoeff (SpaceTimeWiener.castLE hβ.le
                  (nonlocalHamiltonian1 hT.le hα0.le (f₁ (α * T)) (g₁ (α * T)) v m)).toContinuousMap
                  k ⟨s, hs_mem⟩ := by
              rw [spaceTimeFourierCoeff_apply, spaceTimeFourierCoeff_apply]
              congr 1; ext x; simp
            rw [hcoeff_eq, hcast, SpaceTimeWiener.spaceTimeFourierCoeff_timeSMul]
          simp_rw [hfc_eq]
          have hg₁_c : Tendsto (fun r ↦ spaceTimeFourierCoeff
              (g₁ 0 (VecSpaceTimeWiener.castLE hβ.le (vSeq (φ r)))).toContinuousMap k
                ⟨s, hs_mem⟩) atTop
              (𝓝 (spaceTimeFourierCoeff
                (g₁ 0 (VecSpaceTimeWiener.castLE hβ.le vTilde)).toContinuousMap k ⟨s, hs_mem⟩)) :=
            ((continuous_spaceTimeFourierCoeff k ⟨s, hs_mem⟩).comp
              (continuous_spaceTimeWienerToCts le_rfl)).tendsto _ |>.comp hg₁_lim
          exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
            (((Complex.continuous_ofReal.tendsto _).comp
              (hp1_lim ⟨s, hs_mem⟩ hs_pos)).mul hg₁_c))
    rw [mfgMap1_def, PiLp.add_apply, SpaceTimeWiener.toContinuousMap_add,
      spaceTimeFourierCoeff_add, ContinuousMap.add_apply]
    have hrhs_all := hrhs_grad.add hrhs_duhamel
    refine tendsto_nhds_unique hlhs (hrhs_all.congr fun r ↦ ?_)
    have hcoord := congrArg (fun w : VecSpaceTimeWiener d T (α * T) ↦
      spaceTimeFourierCoeff (w i).toContinuousMap k t) (hsol (φ r)).1
    rw [mfgMap1_def, PiLp.add_apply, SpaceTimeWiener.toContinuousMap_add,
      spaceTimeFourierCoeff_add, ContinuousMap.add_apply] at hcoord
    exact hcoord.symm
  refine ⟨φ, hφ_mono, vTilde, mTilde, ⟨hvTilde_fp, hmTilde_fp⟩, hvTilde_norm, hmTilde_norm,
    fun i ↦ ?_, fun t ↦ ?_⟩
  · rw [hvTilde_cts i]; exact hv_lim i
  · by_cases ht : 0 < (t : ℝ)
    · refine tendstoWeakStarBM_iff.2 fun χ ↦ ?_
      have h1 := tendstoWeakStarBM_iff.1
        (tendstoWeakStarBM_ofContinuousDensity (hm_slice_lim t ht)) χ
      rw [mildSliceMeasure_of_pos hα0 μ₀ mTilde ht,
        toBoundedRadonMeasure_eq_ofContinuousDensity (mul_pos hα0 ht) (mTilde.slice t)]
      refine h1.congr fun r ↦ ?_
      rw [mildSliceMeasure_of_pos hα0 (μ₀Seq (φ r)) (mSeq (φ r)) ht,
        toBoundedRadonMeasure_eq_ofContinuousDensity (mul_pos hα0 ht) ((mSeq (φ r)).slice t)]
    · have ht0 : t = ⟨0, Set.left_mem_Icc.2 hT.le⟩ :=
        Subtype.ext (le_antisymm (le_of_not_gt ht) t.2.1)
      subst ht0
      simp only [mildSliceMeasure_zero hT.le hα0]
      exact tendstoWeakStarBM_iff.2 fun ψ ↦
        ((tendstoWeakStarBM_iff.1 hμ₀ ψ).comp hφ_mono.tendsto_atTop)

/-! ### 3. Theorem 3: Weak-* Convergence of Mild Solutions -/

/-- **Theorem 3, Case 1** (`\label{Main3}`, `arXiv:2512.11210v1`): under small velocity norms
$\|v^n\|_{(\mathcal{B}_{\alpha T})^d}, \|v^\infty\|_{(\mathcal{B}_{\alpha T})^d} \le \varepsilon$
and uniform pseudomeasure bounds $\|m^n\|_{\mathcal{PM}^\alpha}, \|m^\infty\|_{\mathcal{PM}^\alpha}
\le M$, weak-$\ast$ convergence $m_0^n \rightharpoonup^* m_0$ in $\mathcal{BM}(\mathbb{T}^d)$
implies uniform convergence $v^n \to v^\infty$ on $\mathbb{T}^d \times [0, T]$ and weak-$\ast$
convergence $m^n(\cdot, t) \rightharpoonup^* m^\infty(\cdot, t)$ in $\mathcal{BM}(\mathbb{T}^d)$
at every time $t \in [0, T]$. -/
theorem tendsto_mildSolution_of_weakStar_of_small_velocity {d : ℕ} {T α : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    {f₁ f₂ g₁ : ∀ β : ℝ, VecSpaceTimeWiener d T β → SpaceTimeWiener d T β}
    {g₂ : ∀ β : ℝ, VecSpaceTimeWiener d T β → VecSpaceTimeWiener d T β}
    (hScale : HamiltonianScaleAssumption f₁ f₂ g₁ g₂)
    {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hH : HamiltonianAssumptionAt (f₁ (α * T)) (f₂ (α * T)) (g₁ (α * T)) (g₂ (α * T))
      cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂')
    (hp1 : 0 < pf₁ + pg₁) (hp2 : 0 < pf₁ + pg₁') (hp3 : 0 < pf₁' + pg₁)
    (hp4 : 0 < pf₂ + pg₂) (hp5 : 0 < pf₂ + pg₂') (hp6 : 0 < pf₂' + pg₂)
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ} (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    {M : ℝ} (hM : 0 < M) :
    ∃ ε > 0, ∀ (μ₀Seq : ℕ → BoundedRadonMeasure d) (μ₀ : BoundedRadonMeasure d),
      TendstoWeakStarBM μ₀Seq μ₀ →
      ∀ (vSeq : ℕ → VecSpaceTimeWiener d T (α * T)) (mSeq : ℕ → SpaceTimePseudomeasure d T α)
        (vInf : VecSpaceTimeWiener d T (α * T)) (mInf : SpaceTimePseudomeasure d T α),
        (∀ n, IsMildSolution hT.le hα0.le hα1 (f₁ (α * T)) (g₁ (α * T))
          (f₂ (α * T)) (g₂ (α * T)) G (BoundedRadonMeasure.toPseudomeasure d (μ₀Seq n))
          (vSeq n) (mSeq n)) →
        IsMildSolution hT.le hα0.le hα1 (f₁ (α * T)) (g₁ (α * T))
          (f₂ (α * T)) (g₂ (α * T)) G (BoundedRadonMeasure.toPseudomeasure d μ₀)
          vInf mInf →
        (∀ n, ‖mSeq n‖ ≤ M) → ‖mInf‖ ≤ M → (∀ n, ‖vSeq n‖ ≤ ε) → ‖vInf‖ ≤ ε →
        (∀ i : Fin d,
          Tendsto (fun n ↦ (vSeq n i).toContinuousMap) atTop (𝓝 (vInf i).toContinuousMap)) ∧
        (∀ t : Set.Icc (0 : ℝ) T,
          TendstoWeakStarBM (fun n ↦ mildSliceMeasure hα0 (μ₀Seq n) (mSeq n) t)
            (mildSliceMeasure hα0 μ₀ mInf t)) := by
  obtain ⟨ε, hε, huniq⟩ := mildSolution_unique_of_small_velocity d hT hα0.le hα1 hH
    hp1 hp2 hp3 hp4 hp5 hp6 hG hM
  refine ⟨ε, hε, fun μ₀Seq μ₀ hμ₀ vSeq mSeq vInf mInf hsol hsol_inf hm hm_inf hv hv_inf ↦ ?_⟩
  have hsub (ψ : ℕ → ℕ) (hψ : StrictMono ψ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i : Fin d, Tendsto (fun r ↦ (vSeq (ψ (φ r)) i).toContinuousMap) atTop
        (𝓝 (vInf i).toContinuousMap)) ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        TendstoWeakStarBM (fun r ↦ mildSliceMeasure hα0 (μ₀Seq (ψ (φ r))) (mSeq (ψ (φ r))) t)
          (mildSliceMeasure hα0 μ₀ mInf t)) := by
    obtain ⟨φ, hφ_mono, vTilde, mTilde, hsol_tilde, hvTilde, hmTilde, hv_conv, hm_conv⟩ :=
      exists_subseq_mildSolution_limit hT hα0 hα1 hScale hH hG
        (tendstoWeakStarBM_iff.2 fun χ ↦ (tendstoWeakStarBM_iff.1 hμ₀ χ).comp hψ.tendsto_atTop)
        (fun n ↦ hsol (ψ n)) (fun n ↦ hv (ψ n)) (fun n ↦ hm (ψ n))
    obtain ⟨rfl, rfl⟩ := huniq (BoundedRadonMeasure.toPseudomeasure d μ₀) vTilde vInf mTilde mInf
      hsol_tilde hsol_inf hmTilde hm_inf hvTilde hv_inf
    exact ⟨φ, hφ_mono, hv_conv, hm_conv⟩
  refine ⟨fun i ↦ tendsto_atTop_of_subseq fun ψ hψ ↦ ?_,
    fun t ↦ tendstoWeakStarBM_iff.2 fun χ ↦ tendsto_atTop_of_subseq fun ψ hψ ↦ ?_⟩
  · obtain ⟨φ, hφ_mono, hv_conv, _⟩ := hsub ψ hψ
    exact ⟨φ, hφ_mono, hv_conv i⟩
  · obtain ⟨φ, hφ_mono, _, hm_conv⟩ := hsub ψ hψ
    exact ⟨φ, hφ_mono, tendstoWeakStarBM_iff.1 (hm_conv t) χ⟩

/-- **Theorem 3, Case 2** (`\label{Main3}`, `arXiv:2512.11210v1`): under uniform bounds
$\|v^n\|_{(\mathcal{B}_{\alpha T})^d}, \|v^\infty\|_{(\mathcal{B}_{\alpha T})^d},
\|m^n\|_{\mathcal{PM}^\alpha}, \|m^\infty\|_{\mathcal{PM}^\alpha} \le M$ and smallness of the
Hamiltonian constants, weak-$\ast$ convergence $m_0^n \rightharpoonup^* m_0$ in
$\mathcal{BM}(\mathbb{T}^d)$ implies uniform convergence $v^n \to v^\infty$ on
$\mathbb{T}^d \times [0, T]$ and weak-$\ast$ convergence $m^n(\cdot, t) \rightharpoonup^*
m^\infty(\cdot, t)$ in $\mathcal{BM}(\mathbb{T}^d)$ at every time $t \in [0, T]$. -/
theorem tendsto_mildSolution_of_weakStar_of_small_hamiltonian {d : ℕ} {T α : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) {pf₁ pf₁' pg₁ pg₁' pf₂ pf₂' pg₂ pg₂' : ℝ}
    (hpf₁ : 0 ≤ pf₁) (hpf₁' : 0 ≤ pf₁') (hpg₁ : 0 ≤ pg₁) (hpg₁' : 0 ≤ pg₁')
    (hpf₂ : 0 ≤ pf₂) (hpf₂' : 0 ≤ pf₂') (hpg₂ : 0 ≤ pg₂) (hpg₂' : 0 ≤ pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ} (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    {M : ℝ} (hM : 0 < M) :
    ∃ δ > 0,
      ∀ (f₁ f₂ g₁ : ∀ β : ℝ, VecSpaceTimeWiener d T β → SpaceTimeWiener d T β)
        (g₂ : ∀ β : ℝ, VecSpaceTimeWiener d T β → VecSpaceTimeWiener d T β)
        (cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' : ℝ),
        HamiltonianScaleAssumption f₁ f₂ g₁ g₂ →
        HamiltonianAssumptionAt (f₁ (α * T)) (f₂ (α * T)) (g₁ (α * T)) (g₂ (α * T))
          cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' →
        cf₁ * cg₁ + cf₁' * cg₁ + cf₁ * cg₁' + cf₂ * cg₂ + cf₂' * cg₂ + cf₂ * cg₂' < δ →
        ∀ (μ₀Seq : ℕ → BoundedRadonMeasure d) (μ₀ : BoundedRadonMeasure d),
          TendstoWeakStarBM μ₀Seq μ₀ →
          ∀ (vSeq : ℕ → VecSpaceTimeWiener d T (α * T))
            (mSeq : ℕ → SpaceTimePseudomeasure d T α)
            (vInf : VecSpaceTimeWiener d T (α * T)) (mInf : SpaceTimePseudomeasure d T α),
            (∀ n, IsMildSolution hT.le hα0.le hα1 (f₁ (α * T)) (g₁ (α * T))
              (f₂ (α * T)) (g₂ (α * T)) G (BoundedRadonMeasure.toPseudomeasure d (μ₀Seq n))
              (vSeq n) (mSeq n)) →
            IsMildSolution hT.le hα0.le hα1 (f₁ (α * T)) (g₁ (α * T))
              (f₂ (α * T)) (g₂ (α * T)) G (BoundedRadonMeasure.toPseudomeasure d μ₀)
              vInf mInf →
            (∀ n, ‖vSeq n‖ ≤ M) → ‖vInf‖ ≤ M → (∀ n, ‖mSeq n‖ ≤ M) → ‖mInf‖ ≤ M →
            (∀ i : Fin d,
              Tendsto (fun n ↦ (vSeq n i).toContinuousMap) atTop
                (𝓝 (vInf i).toContinuousMap)) ∧
            (∀ t : Set.Icc (0 : ℝ) T,
              TendstoWeakStarBM (fun n ↦ mildSliceMeasure hα0 (μ₀Seq n) (mSeq n) t)
                (mildSliceMeasure hα0 μ₀ mInf t)) := by
  obtain ⟨δ, hδ, huniq⟩ := mildSolution_unique_of_small_hamiltonian d hT hα0.le hα1
    hpf₁ hpf₁' hpg₁ hpg₁' hpf₂ hpf₂' hpg₂ hpg₂' hG hM
  refine ⟨δ, hδ, fun f₁ f₂ g₁ g₂ cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' hScale hH hlt
    μ₀Seq μ₀ hμ₀ vSeq mSeq vInf mInf hsol hsol_inf hv hv_inf hm hm_inf ↦ ?_⟩
  have hsub (ψ : ℕ → ℕ) (hψ : StrictMono ψ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i : Fin d, Tendsto (fun r ↦ (vSeq (ψ (φ r)) i).toContinuousMap) atTop
        (𝓝 (vInf i).toContinuousMap)) ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        TendstoWeakStarBM (fun r ↦ mildSliceMeasure hα0 (μ₀Seq (ψ (φ r))) (mSeq (ψ (φ r))) t)
          (mildSliceMeasure hα0 μ₀ mInf t)) := by
    obtain ⟨φ, hφ_mono, vTilde, mTilde, hsol_tilde, hvTilde, hmTilde, hv_conv, hm_conv⟩ :=
      exists_subseq_mildSolution_limit hT hα0 hα1 hScale hH hG
        (tendstoWeakStarBM_iff.2 fun χ ↦ (tendstoWeakStarBM_iff.1 hμ₀ χ).comp hψ.tendsto_atTop)
        (fun n ↦ hsol (ψ n)) (fun n ↦ hv (ψ n)) (fun n ↦ hm (ψ n))
    obtain ⟨rfl, rfl⟩ := huniq (f₁ (α * T)) (f₂ (α * T)) (g₁ (α * T)) (g₂ (α * T))
      cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' hH hlt (BoundedRadonMeasure.toPseudomeasure d μ₀)
      vTilde vInf mTilde mInf hsol_tilde hsol_inf hvTilde hv_inf hmTilde hm_inf
    exact ⟨φ, hφ_mono, hv_conv, hm_conv⟩
  refine ⟨fun i ↦ tendsto_atTop_of_subseq fun ψ hψ ↦ ?_,
    fun t ↦ tendstoWeakStarBM_iff.2 fun χ ↦ tendsto_atTop_of_subseq fun ψ hψ ↦ ?_⟩
  · obtain ⟨φ, hφ_mono, hv_conv, _⟩ := hsub ψ hψ
    exact ⟨φ, hφ_mono, hv_conv i⟩
  · obtain ⟨φ, hφ_mono, _, hm_conv⟩ := hsub ψ hψ
    exact ⟨φ, hφ_mono, tendstoWeakStarBM_iff.1 (hm_conv t) χ⟩

end Papers.arxiv_2512_11210
