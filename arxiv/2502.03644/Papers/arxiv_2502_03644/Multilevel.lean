module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred J. Hickernell, Nathan Kirk, Aleksei G.
   Sorokin, "Quasi-Monte Carlo Methods: What, Why, and How?", arXiv:2502.03644,
   https://arxiv.org/abs/2502.03644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Papers.arxiv_2502_03644.Discrepancy
public import Papers.arxiv_2502_03644.Keister

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control Variates and Multilevel Quasi-Monte Carlo Methods

Formalization of Sections 7.2 ("Control Variates") and 7.3 ("Multilevel Methods") of Fred J.
Hickernell, Nathan Kirk, and Aleksei G. Sorokin, *Quasi-Monte Carlo Methods: What, Why, and How?*
(`arXiv:2502.03644`), proved under standard Lean axioms.

## Main declarations

* **Control variates (Section 7.2)**: `integral_sub_controlVariate`,
  `rkhsCubatureError_sub_controlVariate`, `abs_rkhsCubatureError_sub_controlVariate_le`,
  `controlVariate_improves_rkhsBound`,
  `integral_cubatureMean_sub_controlVariate_uniformCubeSeqMeasure`,
  `meanSquaredError_cubatureMean_sub_controlVariate`,
  `sqrt_meanSquaredError_cubatureMean_sub_controlVariate`.
* **Coordinate projections & telescoping (Section 7.3)**: `restrictCoords`,
  `measurePreserving_restrictCoords`, `integrable_comp_restrictCoords`,
  `integral_comp_restrictCoords`, `mlLevelDiff`, `integrable_mlLevelDiff`,
  `integral_multilevel_telescoping`, `integral_sum_mlLevelDiff_eq`.
* **MLQMC estimator, cost & RKHS bound**: `mlqmcEstimator`, `mlqmcEstimator_eq_sum_cubatureMean`,
  `mlqmcEstimator_split`, `mlqmcCost`, `mlqmcCost_nonneg`, `mlLevelV`, `mlLevelV_nonneg`,
  `abs_sub_mlqmcEstimator_le`.
* **Optimal allocation & cost optimization**: `mlOptimalAllocation`, `mlOptimalCost`,
  `mlOptimalAllocation_pos`, `sum_div_mlOptimalAllocation`, `mlqmcCost_mlOptimalAllocation`,
  `mlOptimalCost_le_of_err_le`, `one_le_ceil_mlOptimalAllocation`,
  `mlOptimalAllocation_ceil_err_le`, `mlOptimalAllocation_ceil_cost_le`,
  `abs_sub_mlqmcEstimator_le_eps`.
* **Geometric scaling regimes & erratum**: `mlOptimalCost_le_geom_sum`,
  `mlOptimalCost_le_geom_closedForm`, `mlOptimalCost_le_favorable`, `levelOne_cost_le`,
  `le_mlOptimalCost_last`, `mlOptimalCost_ge_unfavorable`, `tendsto_unfavorable_cost_atTop`,
  `erratum_ml_unfavorable_cost_counterexample`, `tendsto_erratum_unfavorable_cost_zero`.

## Source correspondence

`HickernellMCQMC2024_QMCTutorialarxiv.tex` (`arXiv:2502.03644`):
* Section 7.2: control-variate integral invariance, RKHS error reduction, and i.i.d. RMSE.
* Section 7.3 (`\label{sec:multi}`, `\eqref{eq:MLmuhat}`, `\eqref{eq:MLcostdef}`,
  `\eqref{eq:MLerrbd}`, `\eqref{eq:MLcost}`): telescoping expectation, multilevel QMC estimator,
  cost, RKHS error bound, Cauchy–Schwarz optimal allocation, ceiling rounding, and geometric
  scaling regimes ($r > d_1$ and $r < d_1$).

## Formalization Notes

* Section 7.3 (`\label{sec:multi}` in `arXiv:2502.03644`): for $r < d_1$, evaluating
  $V_L C_L / \varepsilon$ at $C_L = \alpha d_1^L$ and $V_L = \beta r^{-L}$ yields
  $\alpha \beta (d_1 / r)^L / \varepsilon$ (`mlOptimalCost_ge_unfavorable`,
  `tendsto_unfavorable_cost_atTop`), whereas the source prints
  $\alpha \beta (d_1 / r)^{-L} \varepsilon$, which disagrees at explicit parameters
  (`erratum_ml_unfavorable_cost_counterexample`) and tends to $0$ as $L \to \infty$
  (`tendsto_erratum_unfavorable_cost_zero`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2502_03644

/-! ### 1. Control Variates -/

/-- Subtracting an integrable zero-mean control variate preserves the uniform-cube integral. -/
theorem integral_sub_controlVariate {d : ℕ} {f fCtrl : (Fin d → ℝ) → ℝ}
    (hf : Integrable f (uniformCubeMeasure d)) (hctrl : Integrable fCtrl (uniformCubeMeasure d))
    (hzero : ∫ x, fCtrl x ∂uniformCubeMeasure d = 0) :
    ∫ x, (f x - fCtrl x) ∂uniformCubeMeasure d = ∫ x, f x ∂uniformCubeMeasure d := by
  rw [integral_sub hf hctrl, hzero, sub_zero]

section RKHSControlVariate

variable {d n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H (Fin d → ℝ) ℝ]

/-- Subtracting a zero-mean RKHS control variate rewrites the cubature error of
$\hat{\mu}_n(f - f_{\mathrm{ctrl}})$ as `rkhsCubatureErrorCLM hμ P (f - fCtrl)`. -/
theorem rkhsCubatureError_sub_controlVariate (hμ : H) (P : Fin n → Fin d → ℝ) (f fCtrl : H)
    (hzero : ⟪fCtrl, hμ⟫_ℝ = 0) :
    ⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, (f (P i) - fCtrl (P i)) =
      rkhsCubatureErrorCLM hμ P (f - fCtrl) := by
  rw [rkhsCubatureErrorCLM_apply, inner_sub_left, hzero, sub_zero]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by simp [RKHS.coe_sub]

/-- Worst-case RKHS cubature error bound for the control-variate estimator ($n \ge 1$). -/
theorem abs_rkhsCubatureError_sub_controlVariate_le (hn : 1 ≤ n) {hμ oneH : H}
    (hone : ∀ x, oneH x = 1) (hμ_one : ⟪oneH, hμ⟫_ℝ = 1) (P : Fin n → Fin d → ℝ) (f fCtrl : H)
    (hzero : ⟪fCtrl, hμ⟫_ℝ = 0) :
    |⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, (f (P i) - fCtrl (P i))| ≤
      rkhsDiscrepancy hμ P * rkhsVariation oneH (f - fCtrl) := by
  rw [rkhsCubatureError_sub_controlVariate hμ P f fCtrl hzero, rkhsCubatureErrorCLM_apply]
  exact abs_rkhsCubatureError_le_discrepancy_mul_variation hn hone hμ_one P (f - fCtrl)

/-- Strictly reducing the RKHS variation strictly improves the worst-case RKHS error bound. -/
theorem controlVariate_improves_rkhsBound {hμ oneH : H} {P : Fin n → Fin d → ℝ} {f fCtrl : H}
    (hdisc : 0 < rkhsDiscrepancy hμ P)
    (hvar : rkhsVariation oneH (f - fCtrl) < rkhsVariation oneH f) :
    rkhsDiscrepancy hμ P * rkhsVariation oneH (f - fCtrl) <
      rkhsDiscrepancy hμ P * rkhsVariation oneH f :=
  mul_lt_mul_of_pos_left hvar hdisc

end RKHSControlVariate

/-- Unbiasedness of the $n$-node i.i.d. control-variate sample mean for $n \ge 1$. -/
theorem integral_cubatureMean_sub_controlVariate_uniformCubeSeqMeasure {d n : ℕ} (hn : 1 ≤ n)
    {f fCtrl : (Fin d → ℝ) → ℝ} (hf : Integrable f (uniformCubeMeasure d))
    (hctrl : Integrable fCtrl (uniformCubeMeasure d))
    (hzero : ∫ x, fCtrl x ∂uniformCubeMeasure d = 0) :
    ∫ ω, cubatureMean n (fun x ↦ f x - fCtrl x) ω ∂uniformCubeSeqMeasure d =
      ∫ x, f x ∂uniformCubeMeasure d := by
  have hsub : Integrable (fun x ↦ f x - fCtrl x) (uniformCubeMeasure d) := hf.sub hctrl
  rw [integral_cubatureMean_uniformCubeSeqMeasure hn hsub,
    integral_sub_controlVariate hf hctrl hzero]

/-- Mean squared error of the $n$-node i.i.d. control-variate sample mean. -/
theorem meanSquaredError_cubatureMean_sub_controlVariate {d n : ℕ} (hn : 1 ≤ n)
    {f fCtrl : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (uniformCubeMeasure d))
    (hctrl : MemLp fCtrl 2 (uniformCubeMeasure d))
    (hzero : ∫ x, fCtrl x ∂uniformCubeMeasure d = 0) :
    meanSquaredError (fun ω ↦ cubatureMean n (fun x ↦ f x - fCtrl x) ω)
        (∫ x, f x ∂uniformCubeMeasure d) (uniformCubeSeqMeasure d) =
      variance (fun x ↦ f x - fCtrl x) (uniformCubeMeasure d) / (n : ℝ) := by
  rw [← integral_sub_controlVariate (hf.integrable one_le_two) (hctrl.integrable one_le_two) hzero]
  exact meanSquaredError_cubatureMean_uniformCubeSeqMeasure hn (hf.sub hctrl)

/-- Root mean squared error of the $n$-node i.i.d. control-variate sample mean. -/
theorem sqrt_meanSquaredError_cubatureMean_sub_controlVariate {d n : ℕ} (hn : 1 ≤ n)
    {f fCtrl : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (uniformCubeMeasure d))
    (hctrl : MemLp fCtrl 2 (uniformCubeMeasure d))
    (hzero : ∫ x, fCtrl x ∂uniformCubeMeasure d = 0) :
    √(meanSquaredError (fun ω ↦ cubatureMean n (fun x ↦ f x - fCtrl x) ω)
        (∫ x, f x ∂uniformCubeMeasure d) (uniformCubeSeqMeasure d)) =
      √(variance (fun x ↦ f x - fCtrl x) (uniformCubeMeasure d)) / √(n : ℝ) := by
  rw [← integral_sub_controlVariate (hf.integrable one_le_two) (hctrl.integrable one_le_two) hzero]
  exact sqrt_meanSquaredError_cubatureMean_uniformCubeSeqMeasure hn (hf.sub hctrl)

/-! ### 2. Multilevel Coordinate Projections and Telescoping Integral -/

/-- Prefix coordinate projection $\mathbb{R}^{d_2} \to \mathbb{R}^{d_1}$ for $d_1 \le d_2$. -/
def restrictCoords {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (x : Fin d₂ → ℝ) : Fin d₁ → ℝ :=
  fun j ↦ x (Fin.castLE h j)

theorem restrictCoords_def {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (x : Fin d₂ → ℝ) :
    restrictCoords h x = fun j ↦ x (Fin.castLE h j) := by rfl

@[simp, grind =] theorem restrictCoords_apply {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (x : Fin d₂ → ℝ)
    (j : Fin d₁) : restrictCoords h x j = x (Fin.castLE h j) := by rfl

/-- Restricting to the same dimension is the identity map. -/
theorem restrictCoords_self {d : ℕ} (h : d ≤ d) (x : Fin d → ℝ) : restrictCoords h x = x := by
  ext j; rfl

/-- Composition law for nested prefix coordinate projections. -/
theorem restrictCoords_comp {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃) (x : Fin d₃ → ℝ) :
    restrictCoords h₁₂ (restrictCoords h₂₃ x) = restrictCoords (h₁₂.trans h₂₃) x := by
  ext j; rfl

/-- Prefix coordinate projection `restrictCoords h` is Borel measurable. -/
theorem measurable_restrictCoords {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : Measurable (restrictCoords h) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE h j)

/-- Prefix coordinate projection preserves `uniformCubeMeasure`. -/
theorem measurePreserving_restrictCoords {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    MeasurePreserving (restrictCoords h) (uniformCubeMeasure d₂) (uniformCubeMeasure d₁) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  refine ⟨measurable_restrictCoords h, ?_⟩
  rw [uniformCubeMeasure_def d₁]; refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_restrictCoords h) (MeasurableSet.univ_pi hs)]
  let t : Fin d₂ → Set ℝ := fun i ↦ if hi : i.val < d₁ then s ⟨i.val, hi⟩ else Set.univ
  have hpre : restrictCoords h ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, restrictCoords_apply, t]
    refine ⟨fun hx i ↦ ?_, fun hx j ↦ by simpa [Fin.val_castLE, j.isLt] using hx (Fin.castLE h j)⟩
    split_ifs with hi
    · exact hx ⟨i.val, hi⟩
    · trivial
  rw [hpre, uniformCubeMeasure_def d₂, Measure.pi_pi,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE h)))]
  · rw [Finset.prod_image (fun a _ b _ hab ↦ Fin.castLE_injective h hab)]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [t, j.isLt]
  · intro i _ hi
    have hnot : ¬i.val < d₁ := fun hlt ↦
      hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [t, hnot]

/-- Pulling back an integrable function along `restrictCoords h` preserves integrability. -/
theorem integrable_comp_restrictCoords {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {g : (Fin d₁ → ℝ) → ℝ}
    (hg : Integrable g (uniformCubeMeasure d₁)) :
    Integrable (fun x ↦ g (restrictCoords h x)) (uniformCubeMeasure d₂) :=
  (measurePreserving_restrictCoords h).integrable_comp_of_integrable hg

/-- Change of variables along `restrictCoords h` preserves uniform-cube expectations. -/
theorem integral_comp_restrictCoords {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {g : (Fin d₁ → ℝ) → ℝ}
    (hg : Integrable g (uniformCubeMeasure d₁)) :
    ∫ x, g (restrictCoords h x) ∂uniformCubeMeasure d₂ = ∫ y, g y ∂uniformCubeMeasure d₁ := by
  have hmp := measurePreserving_restrictCoords h
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)]

/-- Multilevel level-$l$ correction integrand: $f_0$ at $l = 0$ and
$x \mapsto f_{l + 1}(x) - f_l(\mathrm{restrictCoords}(x))$ at $l + 1$. -/
def mlLevelDiff {dims : ℕ → ℕ} (hmono : Monotone dims)
    (f : ∀ l, (Fin (dims l) → ℝ) → ℝ) : ∀ l, (Fin (dims l) → ℝ) → ℝ
  | 0 => f 0
  | l + 1 => fun x ↦ f (l + 1) x - f l (restrictCoords (hmono (Nat.le_succ l)) x)

@[simp, grind =] theorem mlLevelDiff_zero {dims : ℕ → ℕ} (hmono : Monotone dims)
    (f : ∀ l, (Fin (dims l) → ℝ) → ℝ) (x : Fin (dims 0) → ℝ) :
    mlLevelDiff hmono f 0 x = f 0 x := by rfl

@[simp, grind =] theorem mlLevelDiff_succ {dims : ℕ → ℕ} (hmono : Monotone dims)
    (f : ∀ l, (Fin (dims l) → ℝ) → ℝ) (l : ℕ) (x : Fin (dims (l + 1)) → ℝ) :
    mlLevelDiff hmono f (l + 1) x =
      f (l + 1) x - f l (restrictCoords (hmono (Nat.le_succ l)) x) := by rfl

/-- Evaluation of `mlLevelDiff` at any positive level $l > 0$. -/
theorem mlLevelDiff_of_pos {dims : ℕ → ℕ} (hmono : Monotone dims)
    (f : ∀ l, (Fin (dims l) → ℝ) → ℝ) {l : ℕ} (hl : 0 < l) (x : Fin (dims l) → ℝ) :
    mlLevelDiff hmono f l x = f l x - f (l - 1) (restrictCoords (hmono (Nat.sub_le l 1)) x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'; rfl

/-- Integrability of every multilevel level correction `mlLevelDiff hmono f l` for $l < L$. -/
theorem integrable_mlLevelDiff {L l : ℕ} {dims : ℕ → ℕ} (hmono : Monotone dims)
    {f : ∀ k, (Fin (dims k) → ℝ) → ℝ}
    (hint : ∀ k < L, Integrable (f k) (uniformCubeMeasure (dims k))) (hl : l < L) :
    Integrable (mlLevelDiff hmono f l) (uniformCubeMeasure (dims l)) := by
  cases l with
  | zero => exact hint 0 hl
  | succ k =>
    exact (hint (k + 1) hl).sub
      (integrable_comp_restrictCoords (hmono (Nat.le_succ k)) (hint k (by omega)))

/-- Split multilevel telescoping integral identity on nested uniform hypercubes, derived from
`ProbabilityTheory.integral_mlmcLevelDiff_telescoping` on $[0, 1]^{d_{L-1}}$. -/
theorem integral_multilevel_telescoping {L : ℕ} (hL : 1 ≤ L) {dims : ℕ → ℕ} (hmono : Monotone dims)
    {f : ∀ l, (Fin (dims l) → ℝ) → ℝ}
    (hint : ∀ l < L, Integrable (f l) (uniformCubeMeasure (dims l))) :
    ∫ x, f (L - 1) x ∂uniformCubeMeasure (dims (L - 1)) =
      (∫ x, f 0 x ∂uniformCubeMeasure (dims 0)) +
        ∑ l ∈ Finset.Ico 1 L, ∫ x,
          (f l x - f (l - 1) (restrictCoords (hmono (Nat.sub_le l 1)) x))
            ∂uniformCubeMeasure (dims l) := by
  let qHat : ℕ → (Fin (dims (L - 1)) → ℝ) → ℝ := fun l x ↦
    if hl : l < L then f l (restrictCoords (hmono (by omega : l ≤ L - 1)) x) else 0
  have hqEq : ∀ l (hl : l < L),
      qHat l = fun x ↦ f l (restrictCoords (hmono (by omega : l ≤ L - 1)) x) := fun l hl ↦
    funext fun x ↦ by simp [qHat, hl]
  have htel := ProbabilityTheory.integral_mlmcLevelDiff_telescoping hL fun l hl ↦
    (hqEq l hl) ▸ integrable_comp_restrictCoords (hmono (by omega : l ≤ L - 1)) (hint l hl)
  have htop : (∫ x, qHat (L - 1) x ∂uniformCubeMeasure (dims (L - 1))) =
      ∫ x, f (L - 1) x ∂uniformCubeMeasure (dims (L - 1)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [qHat, show L - 1 < L by omega, restrictCoords_self])
  have hbot : (∫ x, qHat 0 x ∂uniformCubeMeasure (dims (L - 1))) =
      ∫ x, f 0 x ∂uniformCubeMeasure (dims 0) :=
    (hqEq 0 (by omega)) ▸ integral_comp_restrictCoords (hmono (by omega : 0 ≤ L - 1))
      (hint 0 (by omega))
  rw [htop, hbot] at htel; rw [htel]; congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Ico] at hl; have hlt : l < L := hl.2; have hlt' : l - 1 < L := by omega
  have hdiff_eq : (fun x ↦ qHat l x - qHat (l - 1) x) =
      fun x ↦ (fun y ↦ f l y - f (l - 1) (restrictCoords (hmono (Nat.sub_le l 1)) y))
        (restrictCoords (hmono (by omega : l ≤ L - 1)) x) :=
    funext fun x ↦ by simp only [qHat, dite_eq_left hlt, dite_eq_left hlt', restrictCoords_comp]
  rw [hdiff_eq]
  exact integral_comp_restrictCoords (hmono (by omega : l ≤ L - 1))
    ((hint l hlt).sub (integrable_comp_restrictCoords (hmono (Nat.sub_le l 1)) (hint (l - 1) hlt')))

/-- Unified sum form of multilevel integral telescoping over `Finset.range L`. -/
theorem integral_sum_mlLevelDiff_eq {L : ℕ} (hL : 1 ≤ L) {dims : ℕ → ℕ} (hmono : Monotone dims)
    {f : ∀ l, (Fin (dims l) → ℝ) → ℝ}
    (hint : ∀ l < L, Integrable (f l) (uniformCubeMeasure (dims l))) :
    ∫ x, f (L - 1) x ∂uniformCubeMeasure (dims (L - 1)) =
      ∑ l ∈ Finset.range L, ∫ x, mlLevelDiff hmono f l x ∂uniformCubeMeasure (dims l) := by
  rw [integral_multilevel_telescoping hL hmono hint, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < L)]
  simp only [mlLevelDiff_zero, add_right_inj]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Ico] at hl
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (mlLevelDiff_of_pos hmono f (by omega) x).symm)

/-! ### 3. Multilevel QMC Estimator, Cost, and Worst-Case RKHS Error Bound -/

/-- The $L$-level multilevel QMC estimator built on `ProbabilityTheory.mlmcEstimator`. -/
noncomputable def mlqmcEstimator (L : ℕ) {dims : ℕ → ℕ} (hmono : Monotone dims)
    (f : ∀ l, (Fin (dims l) → ℝ) → ℝ) (n : ℕ → ℕ) (P : ∀ l, ℕ → Fin (dims l) → ℝ) : ℝ :=
  ProbabilityTheory.mlmcEstimator L n (fun l i ↦ mlLevelDiff hmono f l (P l i))

theorem mlqmcEstimator_def (L : ℕ) {dims : ℕ → ℕ} (hmono : Monotone dims)
    (f : ∀ l, (Fin (dims l) → ℝ) → ℝ) (n : ℕ → ℕ) (P : ∀ l, ℕ → Fin (dims l) → ℝ) :
    mlqmcEstimator L hmono f n P =
      ProbabilityTheory.mlmcEstimator L n (fun l i ↦ mlLevelDiff hmono f l (P l i)) := by rfl

/-- `mlqmcEstimator` equals the sum of levelwise `cubatureMean` sample means of `mlLevelDiff`. -/
theorem mlqmcEstimator_eq_sum_cubatureMean (L : ℕ) {dims : ℕ → ℕ} (hmono : Monotone dims)
    (f : ∀ l, (Fin (dims l) → ℝ) → ℝ) (n : ℕ → ℕ) (P : ∀ l, ℕ → Fin (dims l) → ℝ) :
    mlqmcEstimator L hmono f n P =
      ∑ l ∈ Finset.range L, cubatureMean (n l) (mlLevelDiff hmono f l) (P l) := by
  rw [mlqmcEstimator_def, ProbabilityTheory.mlmcEstimator_def]
  exact Finset.sum_congr rfl fun _ _ ↦ (cubatureMean_def ..).symm

/-- Split representation of `mlqmcEstimator` separating level $0$ from $1 \le l < L$. -/
theorem mlqmcEstimator_split {L : ℕ} (hL : 1 ≤ L) {dims : ℕ → ℕ} (hmono : Monotone dims)
    (f : ∀ l, (Fin (dims l) → ℝ) → ℝ) (n : ℕ → ℕ) (P : ∀ l, ℕ → Fin (dims l) → ℝ) :
    mlqmcEstimator L hmono f n P =
      ((n 0 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n 0), f 0 (P 0 i)) +
        ∑ l ∈ Finset.Ico 1 L, (n l : ℝ)⁻¹ * ∑ i ∈ Finset.range (n l),
          (f l (P l i) - f (l - 1) (restrictCoords (hmono (Nat.sub_le l 1)) (P l i))) := by
  rw [mlqmcEstimator_def, ProbabilityTheory.mlmcEstimator_apply, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < L)]
  simp only [mlLevelDiff_zero, add_right_inj]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Ico] at hl; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mlLevelDiff_of_pos hmono f (by omega) (P l i)

/-- Total computational cost $\sum_{l=0}^{L-1} n_l C_l$ of an $L$-level estimator. -/
noncomputable def mlqmcCost (L : ℕ) (n C : ℕ → ℝ) : ℝ := ∑ l ∈ Finset.range L, n l * C l

theorem mlqmcCost_def (L : ℕ) (n C : ℕ → ℝ) :
    mlqmcCost L n C = ∑ l ∈ Finset.range L, n l * C l := by rfl

/-- Nonnegativity of `mlqmcCost` for nonnegative sample counts and per-sample costs. -/
theorem mlqmcCost_nonneg {L : ℕ} {n C : ℕ → ℝ} (hn : ∀ l < L, 0 ≤ n l) (hC : ∀ l < L, 0 ≤ C l) :
    0 ≤ mlqmcCost L n C :=
  Finset.sum_nonneg fun l hl ↦
    mul_nonneg (hn l (Finset.mem_range.mp hl)) (hC l (Finset.mem_range.mp hl))

section LevelFactor

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H (Fin d → ℝ) ℝ]

/-- Level-$l$ RKHS error-rate factor $V_l = n_l \, \mathrm{disc}(P_l) \, \mathrm{var}(g_l)$. -/
noncomputable def mlLevelV (hμ oneH g : H) (n : ℕ) (P : Fin n → Fin d → ℝ) : ℝ :=
  (n : ℝ) * rkhsDiscrepancy hμ P * rkhsVariation oneH g

theorem mlLevelV_def (hμ oneH g : H) (n : ℕ) (P : Fin n → Fin d → ℝ) :
    mlLevelV hμ oneH g n P = (n : ℝ) * rkhsDiscrepancy hμ P * rkhsVariation oneH g := by rfl

/-- Nonnegativity of the level error factor `mlLevelV`. -/
theorem mlLevelV_nonneg (hμ oneH g : H) (n : ℕ) (P : Fin n → Fin d → ℝ) :
    0 ≤ mlLevelV hμ oneH g n P :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (rkhsDiscrepancy_nonneg hμ P))
    (rkhsVariation_nonneg oneH g)

/-- Dividing `mlLevelV` by $n \ge 1$ recovers the product of RKHS discrepancy and variation. -/
theorem mlLevelV_div {n : ℕ} (hn : 1 ≤ n) (hμ oneH g : H) (P : Fin n → Fin d → ℝ) :
    mlLevelV hμ oneH g n P / (n : ℝ) = rkhsDiscrepancy hμ P * rkhsVariation oneH g := by
  rw [mlLevelV_def, mul_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

end LevelFactor

/-- Worst-case multilevel RKHS cubature error bound $\le \sum_{l=0}^{L-1} V_l / n_l$. -/
theorem abs_sub_mlqmcEstimator_le {L : ℕ} (hL : 1 ≤ L) {dims : ℕ → ℕ} (hmono : Monotone dims)
    {f : ∀ l, (Fin (dims l) → ℝ) → ℝ}
    (hint : ∀ l < L, Integrable (f l) (uniformCubeMeasure (dims l)))
    {n : ℕ → ℕ} (hn : ∀ l < L, 1 ≤ n l) (P : ∀ l, Fin (n l) → Fin (dims l) → ℝ)
    {H : ℕ → Type*} [∀ l, NormedAddCommGroup (H l)] [∀ l, InnerProductSpace ℝ (H l)]
    [∀ l, RKHS ℝ (H l) (Fin (dims l) → ℝ) ℝ] (hμ oneH g : ∀ l, H l)
    (hone : ∀ l < L, ∀ x, oneH l x = 1) (hμ_one : ∀ l < L, ⟪oneH l, hμ l⟫_ℝ = 1)
    (hg_eq : ∀ l < L, ∀ x, g l x = mlLevelDiff hmono f l x)
    (hg_mean : ∀ l < L, ⟪g l, hμ l⟫_ℝ = ∫ x, mlLevelDiff hmono f l x ∂uniformCubeMeasure (dims l)) :
    |∫ x, f (L - 1) x ∂uniformCubeMeasure (dims (L - 1)) -
        mlqmcEstimator L hmono f n (fun l i ↦ if hi : i < n l then P l ⟨i, hi⟩ else 0)| ≤
      ∑ l ∈ Finset.range L, mlLevelV (hμ l) (oneH l) (g l) (n l) (P l) / (n l : ℝ) := by
  rw [integral_sum_mlLevelDiff_eq hL hmono hint, mlqmcEstimator_eq_sum_cubatureMean,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
  have hl' : l < L := Finset.mem_range.mp hl
  have hmean_eq : cubatureMean (n l) (mlLevelDiff hmono f l)
      (fun i ↦ if hi : i < n l then P l ⟨i, hi⟩ else 0) =
      (n l : ℝ)⁻¹ * ∑ i : Fin (n l), g l (P l i) := by
    rw [cubatureMean_apply, ← Fin.sum_univ_eq_sum_range]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt, hg_eq l hl'])
  rw [← hg_mean l hl', hmean_eq, mlLevelV_div (hn l hl')]
  exact abs_rkhsCubatureError_le_discrepancy_mul_variation
    (hn l hl') (hone l hl') (hμ_one l hl') (P l) (g l)

/-! ### 4. Optimal Sample Allocation and Cost Optimization -/

/-- Continuous optimal level-$l$ sample allocation
$n_l = \sqrt{V_l} (\sum_{k=0}^{L-1} \sqrt{V_k C_k}) / (\varepsilon \sqrt{C_l})$. -/
noncomputable def mlOptimalAllocation (L : ℕ) (V C : ℕ → ℝ) (ε : ℝ) (l : ℕ) : ℝ :=
  (√(V l) * ∑ k ∈ Finset.range L, √(V k * C k)) / (ε * √(C l))

theorem mlOptimalAllocation_def (L : ℕ) (V C : ℕ → ℝ) (ε : ℝ) (l : ℕ) :
    mlOptimalAllocation L V C ε l =
      (√(V l) * ∑ k ∈ Finset.range L, √(V k * C k)) / (ε * √(C l)) := by rfl

/-- Optimal continuous multilevel cost $(\sum_{l=0}^{L-1} \sqrt{V_l C_l})^2 / \varepsilon$. -/
noncomputable def mlOptimalCost (L : ℕ) (V C : ℕ → ℝ) (ε : ℝ) : ℝ :=
  (∑ l ∈ Finset.range L, √(V l * C l)) ^ 2 / ε

theorem mlOptimalCost_def (L : ℕ) (V C : ℕ → ℝ) (ε : ℝ) :
    mlOptimalCost L V C ε = (∑ l ∈ Finset.range L, √(V l * C l)) ^ 2 / ε := by rfl

/-- Nonnegativity of `mlOptimalCost` for $\varepsilon \ge 0$. -/
theorem mlOptimalCost_nonneg (L : ℕ) (V C : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ mlOptimalCost L V C ε := div_nonneg (sq_nonneg _) hε

section OptimalAllocation

variable {L : ℕ} {V C : ℕ → ℝ} {ε : ℝ}

/-- Strict positivity of `mlOptimalAllocation` at every level $l < L$. -/
theorem mlOptimalAllocation_pos (hε : 0 < ε) (hV : ∀ l < L, 0 < V l) (hC : ∀ l < L, 0 < C l) :
    ∀ l < L, 0 < mlOptimalAllocation L V C ε l := fun l hl ↦
  div_pos (mul_pos (Real.sqrt_pos.mpr (hV l hl))
    (Finset.sum_pos (fun k hk ↦ Real.sqrt_pos.mpr
      (mul_pos (hV k (Finset.mem_range.mp hk)) (hC k (Finset.mem_range.mp hk))))
      ⟨l, Finset.mem_range.mpr hl⟩))
    (mul_pos hε (Real.sqrt_pos.mpr (hC l hl)))

/-- Exact saturation of the multilevel error budget: $\sum_{l=0}^{L-1} V_l / n_l = \varepsilon$. -/
theorem sum_div_mlOptimalAllocation (hL : 1 ≤ L) (hε : 0 < ε) (hV : ∀ l < L, 0 < V l)
    (hC : ∀ l < L, 0 < C l) :
    ∑ l ∈ Finset.range L, V l / mlOptimalAllocation L V C ε l = ε := by
  set S : ℝ := ∑ k ∈ Finset.range L, √(V k * C k)
  have hS : 0 < S := Finset.sum_pos (fun k hk ↦ Real.sqrt_pos.mpr
    (mul_pos (hV k (Finset.mem_range.mp hk)) (hC k (Finset.mem_range.mp hk))))
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hterm : ∀ l ∈ Finset.range L,
      V l / mlOptimalAllocation L V C ε l = √(V l * C l) * ε / S := fun l hl ↦ by
    have hl' : l < L := Finset.mem_range.mp hl
    rw [mlOptimalAllocation_def, Real.sqrt_mul (hV l hl').le]
    change V l / ((√(V l) * S) / (ε * √(C l))) = √(V l) * √(C l) * ε / S
    field_simp [hε.ne', (Real.sqrt_pos.mpr (hV l hl')).ne',
      (Real.sqrt_pos.mpr (hC l hl')).ne', hS.ne']
    rw [Real.sq_sqrt (hV l hl').le]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ ε hS.ne'

/-- Evaluating `mlqmcCost` at `mlOptimalAllocation` yields `mlOptimalCost`. -/
theorem mlqmcCost_mlOptimalAllocation (hε : 0 < ε) (hV : ∀ l < L, 0 ≤ V l)
    (hC : ∀ l < L, 0 < C l) :
    mlqmcCost L (mlOptimalAllocation L V C ε) C = mlOptimalCost L V C ε := by
  set S : ℝ := ∑ k ∈ Finset.range L, √(V k * C k)
  have hterm : ∀ l ∈ Finset.range L,
      mlOptimalAllocation L V C ε l * C l = √(V l * C l) * S / ε := fun l hl ↦ by
    have hl' : l < L := Finset.mem_range.mp hl
    rw [mlOptimalAllocation_def, Real.sqrt_mul (hV l hl')]
    change (√(V l) * S) / (ε * √(C l)) * C l = √(V l) * √(C l) * S / ε
    field_simp [hε.ne', (Real.sqrt_pos.mpr (hC l hl')).ne']
    rw [Real.sq_sqrt (hC l hl').le]
  rw [mlqmcCost_def, Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul,
    mlOptimalCost_def, sq]

/-- Cauchy–Schwarz optimality: any positive allocation satisfying $\sum V_l / n_l \le \varepsilon$
has cost at least `mlOptimalCost L V C ε`. -/
theorem mlOptimalCost_le_of_err_le {n : ℕ → ℝ} (hε : 0 < ε) (hV : ∀ l < L, 0 ≤ V l)
    (hC : ∀ l < L, 0 ≤ C l) (hn : ∀ l < L, 0 < n l)
    (herr : ∑ l ∈ Finset.range L, V l / n l ≤ ε) :
    mlOptimalCost L V C ε ≤ mlqmcCost L n C := by
  rw [mlOptimalCost_def, div_le_iff₀ hε]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L)
    (fun l ↦ √(V l / n l)) (fun l ↦ √(n l * C l))
  have hlhs : ∑ l ∈ Finset.range L, √(V l / n l) * √(n l * C l) =
      ∑ l ∈ Finset.range L, √(V l * C l) := Finset.sum_congr rfl fun l hl ↦ by
    have hl' : l < L := Finset.mem_range.mp hl
    rw [← Real.sqrt_mul (div_nonneg (hV l hl') (hn l hl').le),
      show (V l / n l) * (n l * C l) = V l * C l by field_simp [(hn l hl').ne']]
  have hr1 : ∑ l ∈ Finset.range L, √(V l / n l) ^ 2 = ∑ l ∈ Finset.range L, V l / n l :=
    Finset.sum_congr rfl fun l hl ↦
      Real.sq_sqrt (div_nonneg (hV l (Finset.mem_range.mp hl)) (hn l (Finset.mem_range.mp hl)).le)
  have hr2 : ∑ l ∈ Finset.range L, √(n l * C l) ^ 2 = mlqmcCost L n C :=
    Finset.sum_congr rfl fun l hl ↦
      Real.sq_sqrt (mul_nonneg (hn l (Finset.mem_range.mp hl)).le (hC l (Finset.mem_range.mp hl)))
  rw [hlhs, hr1, hr2] at hcs
  exact hcs.trans ((mul_le_mul_of_nonneg_right herr
    (mlqmcCost_nonneg (fun l hl ↦ (hn l hl).le) hC)).trans_eq (mul_comm _ _))

/-- Ceiling rounding of `mlOptimalAllocation` gives at least one sample at every level $l < L$. -/
theorem one_le_ceil_mlOptimalAllocation (hε : 0 < ε) (hV : ∀ l < L, 0 < V l)
    (hC : ∀ l < L, 0 < C l) : ∀ l < L, 1 ≤ ⌈mlOptimalAllocation L V C ε l⌉₊ := fun l hl ↦
  Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mlOptimalAllocation_pos hε hV hC l hl))

/-- Ceiling-rounded integer sample allocations satisfy the error budget $\le \varepsilon$. -/
theorem mlOptimalAllocation_ceil_err_le (hL : 1 ≤ L) (hε : 0 < ε) (hV : ∀ l < L, 0 < V l)
    (hC : ∀ l < L, 0 < C l) :
    ∑ l ∈ Finset.range L, V l / (⌈mlOptimalAllocation L V C ε l⌉₊ : ℝ) ≤ ε :=
  (Finset.sum_le_sum fun l hl ↦
    div_le_div_of_nonneg_left (hV l (Finset.mem_range.mp hl)).le
      (mlOptimalAllocation_pos hε hV hC l (Finset.mem_range.mp hl)) (Nat.le_ceil _)).trans_eq
    (sum_div_mlOptimalAllocation hL hε hV hC)

/-- Ceiling-rounded integer allocations exceed `mlOptimalCost` by at most $\sum_{l<L} C_l$. -/
theorem mlOptimalAllocation_ceil_cost_le (hε : 0 < ε) (hV : ∀ l < L, 0 ≤ V l)
    (hC : ∀ l < L, 0 < C l) :
    mlqmcCost L (fun l ↦ (⌈mlOptimalAllocation L V C ε l⌉₊ : ℝ)) C ≤
      mlOptimalCost L V C ε + ∑ l ∈ Finset.range L, C l := by
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range L, √(V k * C k) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  rw [← mlqmcCost_mlOptimalAllocation hε hV hC, mlqmcCost_def, mlqmcCost_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hnn : 0 ≤ mlOptimalAllocation L V C ε l :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsum_nn) (mul_nonneg hε.le (Real.sqrt_nonneg _))
  linarith [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hnn).le
    (hC l (Finset.mem_range.mp hl)).le]

end OptimalAllocation

/-- Combining the RKHS error bound with ceiling-rounded optimal sample allocations achieves
worst-case multilevel cubature error at most $\varepsilon$. -/
theorem abs_sub_mlqmcEstimator_le_eps {L : ℕ} (hL : 1 ≤ L) {dims : ℕ → ℕ} (hmono : Monotone dims)
    {f : ∀ l, (Fin (dims l) → ℝ) → ℝ}
    (hint : ∀ l < L, Integrable (f l) (uniformCubeMeasure (dims l)))
    {V C : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) (hV : ∀ l < L, 0 < V l) (hC : ∀ l < L, 0 < C l)
    (P : ∀ l, Fin ⌈mlOptimalAllocation L V C ε l⌉₊ → Fin (dims l) → ℝ)
    {H : ℕ → Type*} [∀ l, NormedAddCommGroup (H l)] [∀ l, InnerProductSpace ℝ (H l)]
    [∀ l, RKHS ℝ (H l) (Fin (dims l) → ℝ) ℝ] (hμ oneH g : ∀ l, H l)
    (hone : ∀ l < L, ∀ x, oneH l x = 1) (hμ_one : ∀ l < L, ⟪oneH l, hμ l⟫_ℝ = 1)
    (hg_eq : ∀ l < L, ∀ x, g l x = mlLevelDiff hmono f l x)
    (hg_mean : ∀ l < L, ⟪g l, hμ l⟫_ℝ = ∫ x, mlLevelDiff hmono f l x ∂uniformCubeMeasure (dims l))
    (hVbd : ∀ l < L, mlLevelV (hμ l) (oneH l) (g l) ⌈mlOptimalAllocation L V C ε l⌉₊ (P l) ≤ V l) :
    |∫ x, f (L - 1) x ∂uniformCubeMeasure (dims (L - 1)) -
        mlqmcEstimator L hmono f (fun l ↦ ⌈mlOptimalAllocation L V C ε l⌉₊)
          (fun l i ↦ if hi : i < ⌈mlOptimalAllocation L V C ε l⌉₊ then P l ⟨i, hi⟩ else 0)| ≤
      ε :=
  (abs_sub_mlqmcEstimator_le hL hmono hint (one_le_ceil_mlOptimalAllocation hε hV hC) P
    hμ oneH g hone hμ_one hg_eq hg_mean).trans
    ((Finset.sum_le_sum fun l hl ↦
      div_le_div_of_nonneg_right (hVbd l (Finset.mem_range.mp hl)) (Nat.cast_nonneg _)).trans
      (mlOptimalAllocation_ceil_err_le hL hε hV hC))

/-! ### 5. Geometric Cost/Variation Scaling Regimes and Section 7.3 Erratum -/

private lemma geom_sum_succ_eq {q : ℝ} (hq : q ≠ 1) (L : ℕ) :
    ∑ l ∈ Finset.range L, q ^ (l + 1) = (q - q ^ (L + 1)) / (1 - q) := by
  rw [eq_div_iff (sub_ne_zero.mpr hq.symm)]
  calc
    (∑ l ∈ Finset.range L, q ^ (l + 1)) * (1 - q)
      = q * ((∑ l ∈ Finset.range L, q ^ l) * (1 - q)) := by
        rw [← mul_assoc, Finset.mul_sum]; simp_rw [pow_succ']
    _ = q * (1 - q ^ L) := by rw [geom_sum_mul_neg]
    _ = q - q ^ (L + 1) := by rw [pow_succ']; ring

section GeometricScaling

variable {L : ℕ} {V C : ℕ → ℝ} {α β d₁ r ε : ℝ}

/-- Geometric-series upper bound on `mlOptimalCost` when $C_l \le \alpha d_1^{l+1}$ and
$V_l \le \beta r^{-(l+1)}$. -/
theorem mlOptimalCost_le_geom_sum (hα : 0 ≤ α) (hβ : 0 ≤ β) (hd₁ : 0 ≤ d₁) (hr : 0 < r)
    (hε : 0 < ε) (hV0 : ∀ l < L, 0 ≤ V l) (hC0 : ∀ l < L, 0 ≤ C l)
    (hC : ∀ l < L, C l ≤ α * d₁ ^ (l + 1)) (hV : ∀ l < L, V l ≤ β * r ^ (-(l + 1 : ℤ))) :
    mlOptimalCost L V C ε ≤ α * β * (∑ l ∈ Finset.range L, √(d₁ / r) ^ (l + 1)) ^ 2 / ε := by
  have hterm : ∀ l ∈ Finset.range L, √(V l * C l) ≤ √(α * β) * √(d₁ / r) ^ (l + 1) := by
    intro l hl; have hl' : l < L := Finset.mem_range.mp hl
    have hVC : V l * C l ≤ α * β * (d₁ / r) ^ (l + 1) :=
      (mul_le_mul (hV l hl') (hC l hl') (hC0 l hl')
        (mul_nonneg hβ (zpow_nonneg hr.le _))).trans_eq (by
        rw [zpow_neg, show (l + 1 : ℤ) = ((l + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
          div_pow, div_eq_mul_inv]; ring)
    have hsq : √(V l * C l) ^ 2 ≤ (√(α * β) * √(d₁ / r) ^ (l + 1)) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg (hV0 l hl') (hC0 l hl')), mul_pow,
        Real.sq_sqrt (mul_nonneg hα hβ), ← pow_mul, mul_comm (l + 1) 2, pow_mul,
        Real.sq_sqrt (div_nonneg hd₁ hr.le)]
      exact hVC
    nlinarith [Real.sqrt_nonneg (V l * C l),
      mul_nonneg (Real.sqrt_nonneg (α * β)) (pow_nonneg (Real.sqrt_nonneg (d₁ / r)) (l + 1))]
  have hsum : ∑ l ∈ Finset.range L, √(V l * C l) ≤
      √(α * β) * ∑ l ∈ Finset.range L, √(d₁ / r) ^ (l + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  rw [mlOptimalCost_def]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (mul_nonneg hα hβ)])) hε.le

/-- Closed-form geometric-series upper bound on `mlOptimalCost` when $d_1 \ne r$. -/
theorem mlOptimalCost_le_geom_closedForm (hα : 0 ≤ α) (hβ : 0 ≤ β) (hd₁ : 0 ≤ d₁) (hr : 0 < r)
    (hne : d₁ ≠ r) (hε : 0 < ε) (hV0 : ∀ l < L, 0 ≤ V l) (hC0 : ∀ l < L, 0 ≤ C l)
    (hC : ∀ l < L, C l ≤ α * d₁ ^ (l + 1)) (hV : ∀ l < L, V l ≤ β * r ^ (-(l + 1 : ℤ))) :
    mlOptimalCost L V C ε ≤
      α * β * (√(d₁ / r) - √(d₁ / r) ^ (L + 1)) ^ 2 / (ε * (1 - √(d₁ / r)) ^ 2) := by
  have hq_ne : √(d₁ / r) ≠ 1 := fun hq ↦ hne ((div_eq_one_iff_eq hr.ne').mp (by
    have := congrArg (· ^ 2) hq; simpa [Real.sq_sqrt (div_nonneg hd₁ hr.le)] using this))
  refine (mlOptimalCost_le_geom_sum hα hβ hd₁ hr hε hV0 hC0 hC hV).trans_eq ?_
  rw [geom_sum_succ_eq hq_ne L, div_pow]
  field_simp [hε.ne', pow_ne_zero 2 (sub_ne_zero.mpr hq_ne.symm)]

/-- Favorable regime ($r > d_1$): $L$-independent cost upper bound. -/
theorem mlOptimalCost_le_favorable (hα : 0 ≤ α) (hβ : 0 ≤ β) (hd₁ : 0 ≤ d₁) (hr : d₁ < r)
    (hε : 0 < ε) (hV0 : ∀ l < L, 0 ≤ V l) (hC0 : ∀ l < L, 0 ≤ C l)
    (hC : ∀ l < L, C l ≤ α * d₁ ^ (l + 1)) (hV : ∀ l < L, V l ≤ β * r ^ (-(l + 1 : ℤ))) :
    mlOptimalCost L V C ε ≤ α * β * d₁ / (r * ε * (1 - √(d₁ / r)) ^ 2) := by
  have hrpos : 0 < r := hd₁.trans_lt hr
  set q : ℝ := √(d₁ / r); have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_lt : q < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using (div_lt_one hrpos).mpr hr
  have hq_pow : q ^ (L + 1) ≤ q := by
    rw [pow_succ']; exact mul_le_of_le_one_right hq_nn (pow_le_one₀ hq_nn hq_lt.le)
  have hsub_sq : (q - q ^ (L + 1)) ^ 2 ≤ d₁ / r :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hq_pow) (sub_le_self q (pow_nonneg hq_nn _)) 2).trans_eq
      (Real.sq_sqrt (div_nonneg hd₁ hrpos.le))
  refine (mlOptimalCost_le_geom_closedForm hα hβ hd₁ hrpos hr.ne hε hV0 hC0 hC hV).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_sq (mul_nonneg hα hβ))
    (mul_pos hε (sq_pos_of_pos (sub_pos.mpr hq_lt))).le).trans_eq ?_
  field_simp [hrpos.ne', hε.ne', (sub_pos.mpr hq_lt).ne']

/-- Level-$1$ cost bound $V_1 C_1 / \varepsilon \le \alpha \beta d_1 / (r \varepsilon)$. -/
theorem levelOne_cost_le (hβ : 0 ≤ β) (hr : 0 < r) (hε : 0 < ε) (hC0 : 0 ≤ C 0)
    (hC : C 0 ≤ α * d₁) (hV : V 0 ≤ β * r⁻¹) : V 0 * C 0 / ε ≤ α * β * d₁ / (r * ε) := by
  have hmul : V 0 * C 0 ≤ α * β * d₁ / r :=
    (mul_le_mul hV hC hC0 (mul_nonneg hβ (inv_nonneg.mpr hr.le))).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  exact (div_le_div_of_nonneg_right hmul hε.le).trans_eq (div_div _ _ _)

/-- Lower bound of `mlOptimalCost` by the finest-level contribution $V_{L-1} C_{L-1} / \varepsilon$.
-/
theorem le_mlOptimalCost_last (hL : 1 ≤ L) (hε : 0 < ε) (hV : ∀ l < L, 0 ≤ V l)
    (hC : ∀ l < L, 0 ≤ C l) : V (L - 1) * C (L - 1) / ε ≤ mlOptimalCost L V C ε := by
  have hlast : L - 1 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
  have hsq : V (L - 1) * C (L - 1) ≤ (∑ l ∈ Finset.range L, √(V l * C l)) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Finset.single_le_sum (f := fun l ↦ √(V l * C l)) (fun _ _ ↦ Real.sqrt_nonneg _) hlast) 2
    rwa [Real.sq_sqrt (mul_nonneg (hV (L - 1) (by omega)) (hC (L - 1) (by omega)))] at h
  rw [mlOptimalCost_def]; exact div_le_div_of_nonneg_right hsq hε.le

/-- Unfavorable regime ($r < d_1$): optimal cost lower bound
$\alpha \beta (d_1 / r)^L / \varepsilon$. -/
theorem mlOptimalCost_ge_unfavorable (hL : 1 ≤ L) (hr : 0 < r) (hε : 0 < ε)
    (hV0 : ∀ l < L, 0 ≤ V l) (hC0 : ∀ l < L, 0 ≤ C l) (hC : C (L - 1) = α * d₁ ^ L)
    (hV : V (L - 1) = β * r ^ (-(L : ℤ))) :
    α * β * (d₁ / r) ^ L / ε ≤ mlOptimalCost L V C ε := by
  refine (le_of_eq ?_).trans (le_mlOptimalCost_last hL hε hV0 hC0)
  rw [hV, hC, zpow_neg, zpow_natCast, div_pow]; field_simp [hr.ne', hε.ne']

/-- Divergence to $+\infty$ of the unfavorable-regime lower bound
$\alpha \beta (d_1 / r)^L / \varepsilon$ as $L \to \infty$ for $0 < r < d_1$. -/
theorem tendsto_unfavorable_cost_atTop (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) (hrd : r < d₁)
    (hε : 0 < ε) : Tendsto (fun L : ℕ ↦ α * β * (d₁ / r) ^ L / ε) atTop atTop := by
  rw [show (fun L : ℕ ↦ α * β * (d₁ / r) ^ L / ε) = fun L ↦ (α * β / ε) * (d₁ / r) ^ L from
    funext fun _ ↦ by ring]
  exact (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).mpr hrd)).const_mul_atTop
    (div_pos (mul_pos hα hβ) hε)

end GeometricScaling

/-- Counterexample showing that the sign-inverted expression
$\alpha \beta (d_1 / r)^{-L} \varepsilon$ disagrees with $V_L C_L / \varepsilon$: at
$\alpha = \beta = 1$, $d_1 = 2$, $r = 1$, $L = 1$, $\varepsilon = 1/2$, we have
$V_1 C_1 / \varepsilon = \mathrm{cost} = \alpha \beta (d_1 / r)^1 / \varepsilon = 4$, whereas
$\alpha \beta (d_1 / r)^{-1} \varepsilon = 1/4 \ne 4$. -/
theorem erratum_ml_unfavorable_cost_counterexample :
    let α : ℝ := 1; let β : ℝ := 1; let d₁ : ℝ := 2; let r : ℝ := 1; let ε : ℝ := 1 / 2
    let C : ℕ → ℝ := fun l ↦ α * d₁ ^ (l + 1)
    let V : ℕ → ℝ := fun l ↦ β * r ^ (-(l + 1 : ℤ))
    r < d₁ ∧ V 0 * C 0 / ε = 4 ∧ mlOptimalCost 1 V C ε = 4 ∧
      α * β * (d₁ / r) ^ (1 : ℕ) / ε = 4 ∧
      α * β * (d₁ / r) ^ (-(1 : ℤ)) * ε = 1 / 4 ∧
      α * β * (d₁ / r) ^ (-(1 : ℤ)) * ε ≠ V 0 * C 0 / ε := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩
  simp only [mlOptimalCost_def, Finset.range_one, Finset.sum_singleton]; norm_num

/-- In the unfavorable regime $0 < r < d_1$, the sign-inverted expression
$\alpha \beta (d_1 / r)^{-L} \varepsilon$ tends to $0$ as $L \to \infty$ instead of diverging
exponentially. -/
theorem tendsto_erratum_unfavorable_cost_zero {α β d₁ r ε : ℝ} (hr : 0 < r) (hrd : r < d₁) :
    Tendsto (fun L : ℕ ↦ α * β * (d₁ / r) ^ (-(L : ℤ)) * ε) atTop (𝓝 0) := by
  have hd₁ : 0 < d₁ := hr.trans hrd
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hd₁.le)
    ((div_lt_one hd₁).mpr hrd)
  rw [show (fun L : ℕ ↦ α * β * (d₁ / r) ^ (-(L : ℤ)) * ε) =
      fun L ↦ (α * β * ε) * (r / d₁) ^ L from
    funext fun L ↦ by rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]; ring]
  simpa using hpow.const_mul (α * β * ε)

end Papers.arxiv_2502_03644
