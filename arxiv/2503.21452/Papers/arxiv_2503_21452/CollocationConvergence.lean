module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Byankin, Aleksandr Tynda, Denis
   Sidorov, Aliona Dreglea, "Numerical solution of locally loaded Volterra integral equations",
   arXiv:2503.21452, https://arxiv.org/abs/2503.21452. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21452.CollocationMesh
public import Papers.arxiv_2503_21452.ExistenceUniqueness

import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Volterra Stability, Load-Matrix Convergence, and Quadratic Error Bounds

This module establishes the well-posedness, uniform inverse stability, continuous convergence, and
quadratic $\mathcal{O}(h^2) = \mathcal{O}(N_h^{-2})$ error estimate for the composite midpoint
piecewise-linear collocation method for linear locally loaded Volterra integral equations under
standard Lean axioms, corresponding to Section 3 of Byankin, Tynda, Sidorov, and Dreglea
(`arXiv:2503.21452`):

* **Discrete Volterra matrix and Bielecki stability** (`discreteVolterraMatrix`,
  `bielecki_discreteVolterra_bound`, `exists_pos_discreteVolterra_uniform_stability`):
  lower-triangular block $L_h$ and step-size-uniform sup-norm inverse stability.
* **Discrete load-matrix reduction and convergence** (`discreteLoadMatrix`,
  `collocationMatrix_mulVec_eq_iff_discreteLoadMatrix`,
  `det_collocationMatrix_ne_zero_iff_det_discreteLoadMatrix_ne_zero`,
  `tendsto_discreteVolterraMatrix_consistency`, `tendsto_discreteLoadMatrix_normalizedLoadMatrix`,
  `exists_pos_collocationMatrix_uniform_stability`): Schur reduction to the $(m - 1) \times (m - 1)$
  discrete load matrix, uniform $C^0$ consistency, convergence to `normalizedLoadMatrix`, and
  uniform stability of `collocationMatrix`.
* **Collocation solution and error bounds** (`collocationSol`, `collocationApprox`,
  `exists_pos_collocation_solvable_and_tendsto`, `exists_quadrature_truncation_le_sq`,
  `exists_pos_collocationApprox_error_le_sq`): unconditional $C^0$ solvability and convergence under
  continuous data, and $\mathcal{O}(h^2) = \mathcal{O}(N_h^{-2})$ error bounds under $C^2$ data.

## Main declarations

* `Papers.arxiv_2503_21452.discreteVolterraMatrix`,
  `Papers.arxiv_2503_21452.bielecki_discreteVolterra_bound`,
  `Papers.arxiv_2503_21452.exists_pos_discreteVolterra_uniform_stability`,
  `Papers.arxiv_2503_21452.discreteLoadMatrix`,
  `Papers.arxiv_2503_21452.collocationMatrix_mulVec_eq_iff_discreteLoadMatrix`,
  `Papers.arxiv_2503_21452.det_collocationMatrix_ne_zero_iff_det_discreteLoadMatrix_ne_zero`,
  `Papers.arxiv_2503_21452.tendsto_discreteVolterraMatrix_consistency`,
  `Papers.arxiv_2503_21452.tendsto_discreteLoadMatrix_normalizedLoadMatrix`,
  `Papers.arxiv_2503_21452.exists_pos_collocationMatrix_uniform_stability`,
  `Papers.arxiv_2503_21452.collocationSol`, `Papers.arxiv_2503_21452.collocationApprox`,
  `Papers.arxiv_2503_21452.exists_pos_collocation_solvable_and_tendsto`,
  `Papers.arxiv_2503_21452.exists_quadrature_truncation_le_sq`,
  `Papers.arxiv_2503_21452.exists_pos_collocationApprox_error_le_sq`.

## Source correspondence

* Section 3 (`\label{eqv3:5}`–`\label{eqv3:7}` in `template.tex`):
  `discreteVolterraMatrix`, `discreteLoadMatrix`,
  `collocationMatrix_mulVec_eq_iff_discreteLoadMatrix`, `collocationSol`, `collocationApprox`,
  `exists_pos_collocation_solvable_and_tendsto`, `exists_quadrature_truncation_le_sq`,
  `exists_pos_collocationApprox_error_le_sq`.

## Formalization Notes

* Section 3 of `arXiv:2503.21452` states `\label{eqv3:7}` without specifying smoothness beyond
  continuity; `exists_pos_collocation_solvable_and_tendsto` proves uniform $C^0$ convergence under
  continuity alone, and `exists_pos_collocationApprox_error_le_sq` proves the $\mathcal{O}(h^2) =
  \mathcal{O}(N_h^{-2})$ bound under explicit $C^2$ data hypotheses.
-/

@[expose] public section

open Set Filter MeasureTheory Matrix intervalIntegral
open scoped Nat Topology Interval ContDiff

namespace Papers.arxiv_2503_21452

/-! ### 1. Discrete Lower-Triangular Volterra Matrix and Bielecki Uniform Stability -/

/-- The load-free `(N_h + 1) × (N_h + 1)` discrete Volterra collocation matrix `L_h`, obtained by
setting the load weights `a` to `0` in `collocationMatrix`. -/
noncomputable def discreteVolterraMatrix {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    Matrix (Fin (totalPanels tGrid h + 1)) (Fin (totalPanels tGrid h + 1)) ℝ :=
  collocationMatrix tGrid h a₀ 0 K lam

/-- Definitional equation for `discreteVolterraMatrix`. -/
theorem discreteVolterraMatrix_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    discreteVolterraMatrix tGrid h a₀ K lam = collocationMatrix tGrid h a₀ 0 K lam := rfl

/-- Entrywise formula for `discreteVolterraMatrix`. -/
@[grind =]
theorem discreteVolterraMatrix_apply {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) (i q : Fin (totalPanels tGrid h + 1)) :
    discreteVolterraMatrix tGrid h a₀ K lam i q =
      (if q = i then a₀ (meshNode tGrid h i) else 0) -
        ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
          quadWeight tGrid h K lam i p *
            ((if q = p.castSucc then 1 else 0) + (if q = p.succ then 1 else 0)) := by
  rw [discreteVolterraMatrix_def, collocationMatrix_apply]; simp

/-- Matrix-vector action of `discreteVolterraMatrix`. -/
@[simp, grind =]
theorem discreteVolterraMatrix_mulVec_apply {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (i : Fin (totalPanels tGrid h + 1)) :
    (discreteVolterraMatrix tGrid h a₀ K lam *ᵥ v) i =
      a₀ (meshNode tGrid h i) * v i -
        ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
          quadWeight tGrid h K lam i p * (v p.castSucc + v p.succ) := by
  rw [discreteVolterraMatrix_def, collocationMatrix_mulVec_apply]; simp

/-- Strict lower-triangularity of `discreteVolterraMatrix`: all entries strictly above the main
diagonal (`i < q`) vanish. -/
theorem discreteVolterraMatrix_apply_of_lt {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    {i q : Fin (totalPanels tGrid h + 1)} (hiq : i < q) :
    discreteVolterraMatrix tGrid h a₀ K lam i q = 0 := by
  rw [discreteVolterraMatrix_apply]
  have hzero : (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
      quadWeight tGrid h K lam i p *
        ((if q = p.castSucc then 1 else 0) + (if q = p.succ then 1 else 0))) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      have hp_lt : p.1 < i.1 := (Finset.mem_filter.mp hp).2
      have hq_gt : i.1 < q.1 := hiq
      have hne1 : q ≠ p.castSucc := fun heq ↦ by
        have := congrArg Fin.val heq; simp [Fin.val_castSucc] at this; omega
      have hne2 : q ≠ p.succ := fun heq ↦ by
        have := congrArg Fin.val heq; simp [Fin.val_succ] at this; omega
      simp [hne1, hne2]
  simp [hiq.ne', hzero]

/-- Lower-triangular block characterization of `discreteVolterraMatrix` via `OrderDual.toDual`. -/
theorem blockTriangular_discreteVolterraMatrix {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    Matrix.BlockTriangular (discreteVolterraMatrix tGrid h a₀ K lam) OrderDual.toDual :=
  fun _ _ hlt ↦
    discreteVolterraMatrix_apply_of_lt tGrid h a₀ K lam (OrderDual.toDual_lt_toDual.mp hlt)

/-- Row-`0` diagonal entry of `discreteVolterraMatrix`. -/
@[simp, grind =]
theorem discreteVolterraMatrix_diag_zero {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    discreteVolterraMatrix tGrid h a₀ K lam 0 0 = a₀ (meshNode tGrid h 0) := by
  simp [discreteVolterraMatrix_apply]

/-- Diagonal entry of `discreteVolterraMatrix` at `i = r.succ`. -/
@[simp, grind =]
theorem discreteVolterraMatrix_diag_succ {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) (r : Fin (totalPanels tGrid h)) :
    discreteVolterraMatrix tGrid h a₀ K lam r.succ r.succ =
      a₀ (meshNode tGrid h r.succ) - quadWeight tGrid h K lam r.succ r := by
  have hsum : (∑ p : Fin (totalPanels tGrid h) with p.1 < r.succ.1,
      quadWeight tGrid h K lam r.succ p *
        ((if r.succ = p.castSucc then 1 else 0) + (if r.succ = p.succ then 1 else 0))) =
      quadWeight tGrid h K lam r.succ r := by
    rw [Finset.sum_eq_single r]
    · simp [show r.succ ≠ r.castSucc from fun heq ↦ by
        have := congrArg Fin.val heq; simp [Fin.val_succ, Fin.val_castSucc] at this]
    · intro p hp hpr
      have hp_lt : p.1 < r.1 + 1 := by simpa [Fin.val_succ] using (Finset.mem_filter.mp hp).2
      have hne1 : r.succ ≠ p.castSucc := fun heq ↦ by
        have := congrArg Fin.val heq; simp [Fin.val_succ, Fin.val_castSucc] at this; omega
      have hne2 : r.succ ≠ p.succ := fun heq ↦ hpr (Fin.ext (by
        have := congrArg Fin.val heq; simp [Fin.val_succ] at this; exact this.symm))
      simp [hne1, hne2]
    · intro hnot; exact absurd (by simp [Fin.val_succ] :
        r ∈ ({p : Fin (totalPanels tGrid h) | p.1 < r.succ.1} : Finset _)) hnot
  rw [discreteVolterraMatrix_apply, hsum]; simp

private lemma sum_intervalIntegral_meshNode_conv {m : ℕ} {tGrid : Fin (m + 1) → ℝ}
    (htGrid : StrictMono tGrid) (h : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (tGrid 0) (tGrid (Fin.last m)))) :
    ∀ r : ℕ, (hr : r ≤ totalPanels tGrid h) →
      (∫ s in (tGrid 0)..(meshNode tGrid h ⟨r, Nat.lt_succ_of_le hr⟩), g s) =
        ∑ p : Fin (totalPanels tGrid h) with p.1 < r,
          ∫ s in (meshNode tGrid h p.castSucc)..(meshNode tGrid h p.succ), g s
  | 0, _ => by simp
  | r + 1, hr => by
    have hr' : r ≤ totalPanels tGrid h := Nat.le_of_succ_le hr
    let p₀ : Fin (totalPanels tGrid h) := ⟨r, hr⟩
    have hp₀_cast : p₀.castSucc = ⟨r, Nat.lt_succ_of_le hr'⟩ := Fin.ext rfl
    have hp₀_succ : p₀.succ = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := Fin.ext rfl
    have hmem0 : tGrid 0 ∈ Icc (tGrid 0) (tGrid (Fin.last m)) :=
      meshNode_zero tGrid h ▸ meshNode_mem_Icc htGrid h 0
    have hint1 : IntervalIntegrable g volume (tGrid 0) (meshNode tGrid h p₀.castSucc) :=
      (hg.mono (uIcc_subset_Icc hmem0
        (meshNode_mem_Icc htGrid h p₀.castSucc))).intervalIntegrable
    have hint2 : IntervalIntegrable g volume (meshNode tGrid h p₀.castSucc)
        (meshNode tGrid h p₀.succ) :=
      (hg.mono (uIcc_subset_Icc (meshNode_mem_Icc htGrid h p₀.castSucc)
        (meshNode_mem_Icc htGrid h p₀.succ))).intervalIntegrable
    rw [← hp₀_succ, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      hp₀_cast, sum_intervalIntegral_meshNode_conv htGrid h hg r hr']
    have hfilter : ({p : Fin (totalPanels tGrid h) | p.1 < r + 1} :
        Finset (Fin (totalPanels tGrid h))) =
        insert p₀ ({p : Fin (totalPanels tGrid h) | p.1 < r} :
          Finset (Fin (totalPanels tGrid h))) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hp; rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt) <;> [simp [p₀]; omega]
    rw [hfilter, Finset.sum_insert (by simp [p₀]), hp₀_cast, add_comm]

private lemma integral_meshNode_eq_sum_panels {m : ℕ} {tGrid : Fin (m + 1) → ℝ}
    (htGrid : StrictMono tGrid) (h : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (tGrid 0) (tGrid (Fin.last m))))
    (i : Fin (totalPanels tGrid h + 1)) :
    (∫ s in (tGrid 0)..(meshNode tGrid h i), g s) =
      ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
        ∫ s in (meshNode tGrid h p.castSucc)..(meshNode tGrid h p.succ), g s := by
  have hi_le : i.1 ≤ totalPanels tGrid h := Nat.le_of_lt_succ i.isLt
  have hsplit := sum_intervalIntegral_meshNode_conv htGrid h hg i.1 hi_le
  rwa [show (⟨i.1, Nat.lt_succ_of_le hi_le⟩ : Fin (totalPanels tGrid h + 1)) = i from Fin.ext rfl]
    at hsplit

private lemma sum_panel_lengths_le {m : ℕ} {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    (h : ℝ) (i : Fin (totalPanels tGrid h + 1)) :
    (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
        (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc)) ≤
      tGrid (Fin.last m) - tGrid 0 := by
  have hsum := integral_meshNode_eq_sum_panels htGrid h (g := fun _ ↦ (1 : ℝ)) continuousOn_const i
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hsum
  rw [← hsum]; exact sub_le_sub_right (meshNode_mem_Icc htGrid h i).2 _

private lemma sum_bielecki_weights_le {m : ℕ} {tGrid : Fin (m + 1) → ℝ}
    (htGrid : StrictMono tGrid) {h γ : ℝ} (hh : 0 < h) (hγ : 0 < γ)
    (i : Fin (totalPanels tGrid h + 1)) :
    (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
        (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc) *
          Real.exp (-γ * (meshNode tGrid h i - meshNode tGrid h p.succ))) ≤
      Real.exp (γ * h) / γ := by
  let τ := meshNode tGrid h
  have hpanel_le : ∀ p : Fin (totalPanels tGrid h),
      (τ p.succ - τ p.castSucc) * Real.exp (-γ * (τ i - τ p.succ)) ≤
        Real.exp (γ * h) * ∫ s in (τ p.castSucc)..(τ p.succ), Real.exp (-γ * (τ i - s)) := by
    intro p
    have hstep := meshNode_succ_sub_castSucc_le tGrid hh p
    have hint1 : IntervalIntegrable (fun _ ↦ Real.exp (-γ * (τ i - τ p.succ)))
        volume (τ p.castSucc) (τ p.succ) := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun s ↦ Real.exp (γ * h) * Real.exp (-γ * (τ i - s)))
        volume (τ p.castSucc) (τ p.succ) :=
      (by fun_prop : Continuous fun s ↦ Real.exp (γ * h) * Real.exp (-γ * (τ i - s)))
        |>.intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on
      (strictMono_meshNode htGrid h p.castSucc_lt_succ).le hint1 hint2 fun s hs ↦ by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hs_diff : τ p.succ - s ≤ h := by linarith [hs.1, hstep]
        nlinarith [hγ.le]
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  calc (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
          (τ p.succ - τ p.castSucc) * Real.exp (-γ * (τ i - τ p.succ)))
      ≤ Real.exp (γ * h) * ∫ s in (tGrid 0)..(τ i), Real.exp (-γ * (τ i - s)) := by
        rw [integral_meshNode_eq_sum_panels htGrid h
          (by fun_prop : Continuous fun s ↦ Real.exp (-γ * (τ i - s))).continuousOn i,
          Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ ↦ hpanel_le p
    _ ≤ Real.exp (γ * h) * (1 / γ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-γ * (τ i - x)) / γ)
            (Real.exp (-γ * (τ i - s))) s := fun s ↦ by
          have hd1 := ((hasDerivAt_const s (τ i)).sub (hasDerivAt_id s)).const_mul (-γ)
          rw [show (-γ) * (0 - 1) = γ by ring] at hd1
          simpa [mul_div_cancel_right₀ _ hγ.ne'] using hd1.exp.div_const γ
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
          ((by fun_prop : Continuous fun s ↦ Real.exp (-γ * (τ i - s))).intervalIntegrable _ _)]
        simp only [sub_self, mul_zero, Real.exp_zero]
        linarith [div_pos (Real.exp_pos (-γ * (τ i - tGrid 0))) hγ]
    _ = Real.exp (γ * h) / γ := by ring

/-- **Explicit discrete Bielecki sup-norm stability estimate.** Under lower bound
`α₀ ≤ |a₀ t|` (`0 < α₀`), kernel bound `|K t s| ≤ M_K`, Bielecki exponent
`γ = (4 * |lam| * M_K + 1) / α₀`, and `Real.exp (γ * h) ≤ 2` (`0 < h`), every vector `v` satisfies
`|v i| ≤ (2 * Real.exp (γ * (T - t₀)) / α₀) * ‖discreteVolterraMatrix tGrid h a₀ K lam *ᵥ v‖`.
-/
theorem bielecki_discreteVolterra_bound {m : ℕ}
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    {a₀ : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (lam : ℝ)
    {α₀ M_K : ℝ} (hα₀ : 0 < α₀) (hMK : 0 ≤ M_K)
    (ha₀_lb : ∀ t ∈ Icc (tGrid 0) (tGrid (Fin.last m)), α₀ ≤ |a₀ t|)
    (hK_ub : ∀ t ∈ Icc (tGrid 0) (tGrid (Fin.last m)),
      ∀ s ∈ Icc (tGrid 0) (tGrid (Fin.last m)), |K t s| ≤ M_K)
    {h : ℝ} (hh : 0 < h)
    (hexp : Real.exp (((4 * |lam| * M_K + 1) / α₀) * h) ≤ 2)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) (i : Fin (totalPanels tGrid h + 1)) :
    |v i| ≤
      (2 * Real.exp (((4 * |lam| * M_K + 1) / α₀) * (tGrid (Fin.last m) - tGrid 0)) / α₀) *
        ‖discreteVolterraMatrix tGrid h a₀ K lam *ᵥ v‖ := by
  let t₀ := tGrid 0; let T := tGrid (Fin.last m)
  let γ : ℝ := (4 * |lam| * M_K + 1) / α₀
  have hγ : 0 < γ := div_pos (by positivity) hα₀
  let τ := meshNode tGrid h
  let w := discreteVolterraMatrix tGrid h a₀ K lam *ᵥ v
  let weight : Fin (totalPanels tGrid h + 1) → ℝ := fun j ↦ |v j| * Real.exp (-γ * (τ j - t₀))
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ weight Finset.univ_nonempty
  set B : ℝ := weight i₀
  have hB_nonneg : 0 ≤ B := mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have ha₀_i₀ : α₀ * |v i₀| ≤ |a₀ (τ i₀) * v i₀| :=
    (mul_le_mul_of_nonneg_right (ha₀_lb (τ i₀) (meshNode_mem_Icc htGrid h i₀))
      (abs_nonneg _)).trans_eq (abs_mul _ _).symm
  have htri : |a₀ (τ i₀) * v i₀| ≤ |w i₀| +
      ∑ p : Fin (totalPanels tGrid h) with p.1 < i₀.1,
        |quadWeight tGrid h K lam i₀ p * (v p.castSucc + v p.succ)| := by
    have hrow := discreteVolterraMatrix_mulVec_apply tGrid h a₀ K lam v i₀
    rw [show a₀ (τ i₀) * v i₀ = w i₀ + ∑ p : Fin (totalPanels tGrid h) with p.1 < i₀.1,
        quadWeight tGrid h K lam i₀ p * (v p.castSucc + v p.succ) by
      dsimp only [w]; rw [hrow]; ring]
    refine (abs_add_le _ _).trans ?_; gcongr; exact Finset.abs_sum_le_sum_abs _ _
  have hterm_quad : ∀ p : Fin (totalPanels tGrid h),
      |quadWeight tGrid h K lam i₀ p| * Real.exp (-γ * (τ i₀ - t₀)) * |v p.castSucc + v p.succ| ≤
        |lam| * M_K * B * (τ p.succ - τ p.castSucc) * Real.exp (-γ * (τ i₀ - τ p.succ)) := by
    intro p
    have hp_lt : τ p.castSucc < τ p.succ := strictMono_meshNode htGrid h p.castSucc_lt_succ
    have hm_mem : (τ p.castSucc + τ p.succ) / 2 ∈ Icc t₀ T :=
      ⟨by linarith [(meshNode_mem_Icc htGrid h p.castSucc).1, hp_lt],
        by linarith [(meshNode_mem_Icc htGrid h p.succ).2, hp_lt]⟩
    have hJ_le :
        |quadWeight tGrid h K lam i₀ p| ≤ (|lam| / 2) * (τ p.succ - τ p.castSucc) * M_K := by
      rw [quadWeight_def, abs_mul, abs_mul, abs_div,
        show |(2 : ℝ)| = 2 by norm_num, abs_of_pos (sub_pos.mpr hp_lt)]
      exact mul_le_mul_of_nonneg_left
        (hK_ub (τ i₀) (meshNode_mem_Icc htGrid h i₀) _ hm_mem) (by positivity)
    have h0 : |v p.castSucc| * Real.exp (-γ * (τ i₀ - t₀)) ≤
        B * Real.exp (-γ * (τ i₀ - τ p.succ)) := by
      rw [show Real.exp (-γ * (τ i₀ - t₀)) = Real.exp (-γ * (τ p.castSucc - t₀)) *
          Real.exp (-γ * (τ i₀ - τ p.castSucc)) by rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hi₀_max p.castSucc (Finset.mem_univ _))
        (Real.exp_nonneg _)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hγ.le, hp_lt])) hB_nonneg)
    have h1 : |v p.succ| * Real.exp (-γ * (τ i₀ - t₀)) ≤
        B * Real.exp (-γ * (τ i₀ - τ p.succ)) := by
      rw [show Real.exp (-γ * (τ i₀ - t₀)) = Real.exp (-γ * (τ p.succ - t₀)) *
          Real.exp (-γ * (τ i₀ - τ p.succ)) by rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hi₀_max p.succ (Finset.mem_univ _)) (Real.exp_nonneg _)
    have hvsum : |v p.castSucc + v p.succ| * Real.exp (-γ * (τ i₀ - t₀)) ≤
        2 * B * Real.exp (-γ * (τ i₀ - τ p.succ)) :=
      (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_nonneg _)).trans (by linarith)
    calc |quadWeight tGrid h K lam i₀ p| * Real.exp (-γ * (τ i₀ - t₀)) * |v p.castSucc + v p.succ|
        = |quadWeight tGrid h K lam i₀ p| *
            (|v p.castSucc + v p.succ| * Real.exp (-γ * (τ i₀ - t₀))) := by ring
      _ ≤ ((|lam| / 2) * (τ p.succ - τ p.castSucc) * M_K) *
            (2 * B * Real.exp (-γ * (τ i₀ - τ p.succ))) :=
          mul_le_mul hJ_le hvsum (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (by positivity)
      _ = |lam| * M_K * B * (τ p.succ - τ p.castSucc) * Real.exp (-γ * (τ i₀ - τ p.succ)) := by
          ring
  have hw_le : |w i₀| * Real.exp (-γ * (τ i₀ - t₀)) ≤ ‖w‖ :=
    (mul_le_mul (Real.norm_eq_abs (w i₀) ▸ norm_le_pi_norm w i₀)
      (Real.exp_le_one_iff.mpr (by nlinarith [hγ.le, (meshNode_mem_Icc htGrid h i₀).1]))
      (Real.exp_nonneg _) (norm_nonneg w)).trans_eq (mul_one _)
  have hsum_le : (∑ p : Fin (totalPanels tGrid h) with p.1 < i₀.1,
        |quadWeight tGrid h K lam i₀ p * (v p.castSucc + v p.succ)|) *
          Real.exp (-γ * (τ i₀ - t₀)) ≤ (α₀ / 2) * B := by
    calc (∑ p : Fin (totalPanels tGrid h) with p.1 < i₀.1,
            |quadWeight tGrid h K lam i₀ p * (v p.castSucc + v p.succ)|) *
            Real.exp (-γ * (τ i₀ - t₀))
        = ∑ p : Fin (totalPanels tGrid h) with p.1 < i₀.1,
            |quadWeight tGrid h K lam i₀ p| * Real.exp (-γ * (τ i₀ - t₀)) *
              |v p.castSucc + v p.succ| := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by rw [abs_mul]; ring
      _ ≤ |lam| * M_K * B * ∑ p : Fin (totalPanels tGrid h) with p.1 < i₀.1,
            (τ p.succ - τ p.castSucc) * Real.exp (-γ * (τ i₀ - τ p.succ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦ (hterm_quad p).trans_eq (by ring)
      _ ≤ |lam| * M_K * B * (2 / γ) := mul_le_mul_of_nonneg_left
          ((sum_bielecki_weights_le htGrid hh hγ i₀).trans
            (div_le_div_of_nonneg_right hexp hγ.le)) (by positivity)
      _ ≤ (α₀ / 2) * B := by
          rw [show |lam| * M_K * B * (2 / γ) = (2 * |lam| * M_K / γ) * B by ring]
          refine mul_le_mul_of_nonneg_right ?_ hB_nonneg
          rw [div_le_div_iff₀ hγ two_pos]
          calc 2 * |lam| * M_K * 2 ≤ 4 * |lam| * M_K + 1 := by linarith
            _ = α₀ * γ := by dsimp only [γ]; field_simp [hα₀.ne']
  have hB_bound : B ≤ (2 / α₀) * ‖w‖ := by
    have h1 : α₀ * B ≤ ‖w‖ + (α₀ / 2) * B := by
      calc α₀ * B = (α₀ * |v i₀|) * Real.exp (-γ * (τ i₀ - t₀)) := by simp only [B, weight]; ring
        _ ≤ (|w i₀| + ∑ p : Fin (totalPanels tGrid h) with p.1 < i₀.1,
              |quadWeight tGrid h K lam i₀ p * (v p.castSucc + v p.succ)|) *
              Real.exp (-γ * (τ i₀ - t₀)) :=
            mul_le_mul_of_nonneg_right (ha₀_i₀.trans htri) (Real.exp_nonneg _)
        _ ≤ ‖w‖ + (α₀ / 2) * B := by rw [add_mul]; exact add_le_add hw_le hsum_le
    calc B = (α₀ / 2)⁻¹ * ((α₀ / 2) * B) := by field_simp [hα₀.ne']
      _ ≤ (α₀ / 2)⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 / α₀) * ‖w‖ := by ring
  calc |v i| = weight i * Real.exp (γ * (τ i - t₀)) := by
        simp only [weight]; rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ B * Real.exp (γ * (T - t₀)) := mul_le_mul (hi₀_max i (Finset.mem_univ _))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (meshNode_mem_Icc htGrid h i).2 t₀) hγ.le))
        (Real.exp_nonneg _) hB_nonneg
    _ ≤ (2 * Real.exp (γ * (T - t₀)) / α₀) * ‖w‖ :=
        (mul_le_mul_of_nonneg_right hB_bound (Real.exp_nonneg _)).trans_eq (by ring)

private lemma ker_eq_bot_of_norm_le_mul {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {C : ℝ}
    (hstab : ∀ v : Fin k → ℝ, ‖v‖ ≤ C * ‖A *ᵥ v‖) :
    LinearMap.ker A.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  have hle := hstab v; rw [hv, norm_zero, mul_zero] at hle; exact norm_le_zero_iff.mp hle

private lemma det_ne_zero_of_ker_eq_bot {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hker : LinearMap.ker A.mulVecLin = ⊥) :
    A.det ≠ 0 := by
  intro hdet; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne ((Submodule.eq_bot_iff _).mp hker v (LinearMap.mem_ker.mpr hv0))

/-- **Discrete Bielecki uniform stability for `discreteVolterraMatrix`.** When `a₀` is continuous
and nonvanishing on `[t₀, T]` and `K` is jointly continuous on `[t₀, T]^2`, there exist `h_vol > 0`
and `C_vol > 0` such that for every step `0 < h ≤ h_vol`:
1. `‖v‖ ≤ C_vol * ‖discreteVolterraMatrix tGrid h a₀ K lam *ᵥ v‖` for all nodal vectors `v`,
2. `LinearMap.ker (discreteVolterraMatrix tGrid h a₀ K lam).mulVecLin = ⊥`,
3. `(discreteVolterraMatrix tGrid h a₀ K lam).det ≠ 0`, and
4. `IsUnit (discreteVolterraMatrix tGrid h a₀ K lam)`. -/
theorem exists_pos_discreteVolterra_uniform_stability {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc (tGrid 0) (tGrid (Fin.last m))))
    (ha₀_ne : ∀ t ∈ Icc (tGrid 0) (tGrid (Fin.last m)), a₀ t ≠ 0)
    {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry
      (Icc (tGrid 0) (tGrid (Fin.last m)) ×ˢ Icc (tGrid 0) (tGrid (Fin.last m))))
    (lam : ℝ) :
    ∃ h_vol > 0, ∃ C_vol > 0, ∀ {h : ℝ}, 0 < h → h ≤ h_vol →
      (∀ v : Fin (totalPanels tGrid h + 1) → ℝ,
        ‖v‖ ≤ C_vol * ‖discreteVolterraMatrix tGrid h a₀ K lam *ᵥ v‖) ∧
      LinearMap.ker (discreteVolterraMatrix tGrid h a₀ K lam).mulVecLin = ⊥ ∧
      (discreteVolterraMatrix tGrid h a₀ K lam).det ≠ 0 ∧
      IsUnit (discreteVolterraMatrix tGrid h a₀ K lam) := by
  let t₀ := tGrid 0; let T := tGrid (Fin.last m)
  have ht₀T : t₀ < T := htGrid (by change 0 < m; exact hm)
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₀, left_mem_Icc.mpr ht₀T.le⟩ (ContinuousOn.abs ha₀)
  let α₀ : ℝ := |a₀ t_min|
  have hα₀ : 0 < α₀ := abs_pos.mpr (ha₀_ne t_min ht_min_mem)
  obtain ⟨M_K, hK_bdd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  have hMK : 0 ≤ M_K := (norm_nonneg _).trans
    (hK_bdd (t₀, t₀) ⟨left_mem_Icc.mpr ht₀T.le, left_mem_Icc.mpr ht₀T.le⟩)
  let γ : ℝ := (4 * |lam| * M_K + 1) / α₀
  have hγ : 0 < γ := div_pos (by positivity) hα₀
  let h_vol : ℝ := Real.log 2 / γ
  let C_vol : ℝ := 2 * Real.exp (γ * (T - t₀)) / α₀
  have hC_vol : 0 < C_vol := div_pos (mul_pos two_pos (Real.exp_pos _)) hα₀
  refine ⟨h_vol, div_pos (Real.log_pos one_lt_two) hγ, C_vol, hC_vol, fun {h} hh hle ↦ ?_⟩
  have hexp : Real.exp (γ * h) ≤ 2 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hγ.le)).trans_eq
      (by rw [mul_div_cancel₀ _ hγ.ne', Real.exp_log two_pos])
  have hstab : ∀ v : Fin (totalPanels tGrid h + 1) → ℝ,
      ‖v‖ ≤ C_vol * ‖discreteVolterraMatrix tGrid h a₀ K lam *ᵥ v‖ := fun v ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC_vol.le (norm_nonneg _))).mpr fun i ↦
      Real.norm_eq_abs _ ▸ bielecki_discreteVolterra_bound htGrid lam hα₀ hMK
        (fun t ht ↦ ht_min_le ht)
        (fun t ht s hs ↦ by simpa [Real.norm_eq_abs] using hK_bdd (t, s) ⟨ht, hs⟩) hh hexp v i
  have hker := ker_eq_bot_of_norm_le_mul hstab
  have hdet := det_ne_zero_of_ker_eq_bot hker
  exact ⟨hstab, hker, hdet, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)⟩

/-! ### 2. Discrete Load Matrix Reduction and Convergence to `normalizedLoadMatrix` -/

/-- The `(m - 1) × (m - 1)` discrete load matrix
`I + [((L_h)⁻¹ *ᵥ a_j(τ))_{ν_r}]_{r, j}` obtained by inverting the lower-triangular discrete
Volterra matrix `L_h` on each load column. -/
noncomputable def discreteLoadMatrix {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
  1 + Matrix.of fun r j ↦
    (((discreteVolterraMatrix tGrid h a₀ K lam)⁻¹ *ᵥ collocationRHS tGrid h (a j))
      (interiorLoadIdx tGrid h r))

/-- Definitional equation for `discreteLoadMatrix`. -/
theorem discreteLoadMatrix_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    discreteLoadMatrix tGrid h a₀ a K lam =
      1 + Matrix.of fun r j ↦
        (((discreteVolterraMatrix tGrid h a₀ K lam)⁻¹ *ᵥ collocationRHS tGrid h (a j))
          (interiorLoadIdx tGrid h r)) := rfl

/-- Entrywise formula for `discreteLoadMatrix`. -/
@[grind =]
theorem discreteLoadMatrix_apply {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (r j : Fin (m - 1)) :
    discreteLoadMatrix tGrid h a₀ a K lam r j =
      (if r = j then 1 else 0) +
        (((discreteVolterraMatrix tGrid h a₀ K lam)⁻¹ *ᵥ collocationRHS tGrid h (a j))
          (interiorLoadIdx tGrid h r)) := by
  simp [discreteLoadMatrix_def, Matrix.one_apply]

/-- Coordinatewise matrix-vector action of `discreteLoadMatrix`. -/
theorem discreteLoadMatrix_mulVec_apply {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (c : Fin (m - 1) → ℝ) (r : Fin (m - 1)) :
    (discreteLoadMatrix tGrid h a₀ a K lam *ᵥ c) r =
      c r + ∑ j : Fin (m - 1),
        (((discreteVolterraMatrix tGrid h a₀ K lam)⁻¹ *ᵥ collocationRHS tGrid h (a j))
          (interiorLoadIdx tGrid h r)) * c j := by
  rw [discreteLoadMatrix_def, Matrix.add_mulVec, Pi.add_apply, Matrix.one_mulVec]; rfl

/-- Exact decomposition splitting `collocationMatrix *ᵥ v` into `discreteVolterraMatrix *ᵥ v` plus
the load-column linear combination. -/
theorem collocationMatrix_mulVec_eq_discreteVolterraMatrix_mulVec_add {m : ℕ}
    (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (v : Fin (totalPanels tGrid h + 1) → ℝ) :
    collocationMatrix tGrid h a₀ a K lam *ᵥ v =
      discreteVolterraMatrix tGrid h a₀ K lam *ᵥ v +
        ∑ j : Fin (m - 1), v (interiorLoadIdx tGrid h j) • collocationRHS tGrid h (a j) := by
  ext i
  rw [collocationMatrix_mulVec_apply, Pi.add_apply, discreteVolterraMatrix_mulVec_apply,
    Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, collocationRHS_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ mul_comm _ (a j _)]; ring

/-- **Exact algebraic Schur reduction of the collocation SLAE.** Whenever
`IsUnit (discreteVolterraMatrix tGrid h a₀ K lam)`, solving
`collocationMatrix ... *ᵥ v = w` is equivalent to solving the `(m - 1) × (m - 1)` discrete load
system for `fun j ↦ v (interiorLoadIdx tGrid h j)` and reconstructing
`v = L_h⁻¹ *ᵥ w - ∑ j, v (ν_j) • (L_h⁻¹ *ᵥ a_j(τ))`. -/
theorem collocationMatrix_mulVec_eq_iff_discreteLoadMatrix {m : ℕ}
    (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (hL : IsUnit (discreteVolterraMatrix tGrid h a₀ K lam))
    (v w : Fin (totalPanels tGrid h + 1) → ℝ) :
    collocationMatrix tGrid h a₀ a K lam *ᵥ v = w ↔
      discreteLoadMatrix tGrid h a₀ a K lam *ᵥ (fun j ↦ v (interiorLoadIdx tGrid h j)) =
          (fun r ↦
            ((discreteVolterraMatrix tGrid h a₀ K lam)⁻¹ *ᵥ w) (interiorLoadIdx tGrid h r)) ∧
        v = (discreteVolterraMatrix tGrid h a₀ K lam)⁻¹ *ᵥ w -
          ∑ j : Fin (m - 1),
            v (interiorLoadIdx tGrid h j) •
              ((discreteVolterraMatrix tGrid h a₀ K lam)⁻¹ *ᵥ collocationRHS tGrid h (a j)) := by
  let L := discreteVolterraMatrix tGrid h a₀ K lam
  let b : Fin (m - 1) → Fin (totalPanels tGrid h + 1) → ℝ :=
    fun j ↦ L⁻¹ *ᵥ collocationRHS tGrid h (a j)
  let F := L⁻¹ *ᵥ w
  have hunit : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hL_mul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hunit
  have hLinv_apply : ∀ u : Fin (totalPanels tGrid h + 1) → ℝ, L *ᵥ u = w ↔ u = F := fun u ↦ by
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · calc u = (L⁻¹ * L) *ᵥ u := by rw [Matrix.nonsing_inv_mul L hunit, Matrix.one_mulVec]
        _ = L⁻¹ *ᵥ (L *ᵥ u) := (Matrix.mulVec_mulVec u L⁻¹ L).symm
        _ = F := by rw [hu]
    · subst hu; rw [Matrix.mulVec_mulVec, hL_mul_inv, Matrix.one_mulVec]
  have hsum_mul : L *ᵥ (∑ j : Fin (m - 1), v (interiorLoadIdx tGrid h j) • b j) =
      ∑ j : Fin (m - 1), v (interiorLoadIdx tGrid h j) • collocationRHS tGrid h (a j) := by
    change L.mulVecLin _ = _; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Matrix.mulVecLin_apply]
    congr 1; dsimp only [b]; rw [Matrix.mulVec_mulVec, hL_mul_inv, Matrix.one_mulVec]
  have hrecon_iff : collocationMatrix tGrid h a₀ a K lam *ᵥ v = w ↔
      v = F - ∑ j : Fin (m - 1), v (interiorLoadIdx tGrid h j) • b j := by
    rw [collocationMatrix_mulVec_eq_discreteVolterraMatrix_mulVec_add,
      show (L *ᵥ v + ∑ j : Fin (m - 1), v (interiorLoadIdx tGrid h j) •
          collocationRHS tGrid h (a j) = w) ↔
        (L *ᵥ (v + ∑ j : Fin (m - 1), v (interiorLoadIdx tGrid h j) • b j) = w) by
          rw [Matrix.mulVec_add, hsum_mul], hLinv_apply]
    exact ⟨fun hv ↦ eq_sub_of_add_eq hv, fun hv ↦ add_eq_of_eq_sub hv⟩
  rw [hrecon_iff]
  refine ⟨fun hv ↦ ⟨?_, hv⟩, fun ⟨_, hv⟩ ↦ hv⟩
  ext r; rw [discreteLoadMatrix_mulVec_apply]
  have hr := congrFun hv (interiorLoadIdx tGrid h r)
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
  rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (b j _) (v _)]; linarith

/-- Determinant nonvanishing equivalence between the full collocation matrix and the reduced
`(m - 1) × (m - 1)` discrete load matrix whenever `IsUnit (discreteVolterraMatrix ...)`. -/
theorem det_collocationMatrix_ne_zero_iff_det_discreteLoadMatrix_ne_zero {m : ℕ}
    (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (hL : IsUnit (discreteVolterraMatrix tGrid h a₀ K lam)) :
    (collocationMatrix tGrid h a₀ a K lam).det ≠ 0 ↔
      (discreteLoadMatrix tGrid h a₀ a K lam).det ≠ 0 := by
  let A := collocationMatrix tGrid h a₀ a K lam
  let D := discreteLoadMatrix tGrid h a₀ a K lam
  let L := discreteVolterraMatrix tGrid h a₀ K lam
  have hiff := fun v : Fin (totalPanels tGrid h + 1) → ℝ ↦
    collocationMatrix_mulVec_eq_iff_discreteLoadMatrix tGrid h a₀ a K lam hL v 0
  simp only [Matrix.mulVec_zero, Pi.zero_apply, zero_sub] at hiff
  constructor
  · intro hdet hD0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hD0
    let v : Fin (totalPanels tGrid h + 1) → ℝ :=
      -∑ j : Fin (m - 1), c j • (L⁻¹ *ᵥ collocationRHS tGrid h (a j))
    have hv_load : ∀ r : Fin (m - 1), v (interiorLoadIdx tGrid h r) = c r := fun r ↦ by
      have hcr := congrFun hc0 r
      rw [discreteLoadMatrix_mulVec_apply, Pi.zero_apply] at hcr
      dsimp only [v]; simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (c j) _]; linarith
    have hv_eq : v = -∑ j : Fin (m - 1),
        v (interiorLoadIdx tGrid h j) • (L⁻¹ *ᵥ collocationRHS tGrid h (a j)) := by
      change -∑ j : Fin (m - 1), c j • (L⁻¹ *ᵥ collocationRHS tGrid h (a j)) = _
      simp_rw [hv_load]
    have hv0 : v = 0 := by
      by_contra hv_ne
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, (hiff v).mpr
        ⟨by rwa [show (fun j ↦ v (interiorLoadIdx tGrid h j)) = c from funext hv_load], hv_eq⟩⟩)
    apply hc_ne; ext r; rw [← hv_load r, hv0, Pi.zero_apply, Pi.zero_apply]
  · intro hD_ne hA0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA0
    obtain ⟨hc0, hv_eq⟩ := (hiff v).mp hv0
    have hc_zero : (fun j ↦ v (interiorLoadIdx tGrid h j)) = 0 := by
      by_contra hc_ne; exact hD_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hc_ne, hc0⟩)
    apply hv_ne; rw [hv_eq]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [congrFun hc_zero j, Pi.zero_apply, zero_smul],
      neg_zero]

/-- **Uniform midpoint-collocation consistency on continuous functions.** For any
`u : C(Set.Icc t₀ T, ℝ)`, as `h → 0⁺`, `discreteVolterraMatrix tGrid h a₀ K lam` applied to the
nodal sample `fun q ↦ u ⟨τ_q, ...⟩` converges uniformly across all mesh nodes `i` to
`a₀(τ_i) u(τ_i) - lam * ∫ s in t₀..τ_i, K(τ_i, s) u(s)`. -/
theorem tendsto_discreteVolterraMatrix_consistency {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) (a₀ : ℝ → ℝ)
    {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry
      (Icc (tGrid 0) (tGrid (Fin.last m)) ×ˢ Icc (tGrid 0) (tGrid (Fin.last m))))
    (lam : ℝ) (u : C(Icc (tGrid 0) (tGrid (Fin.last m)), ℝ)) :
    ∀ ε > 0, ∃ δ > 0, ∀ {h : ℝ}, 0 < h → h < δ →
      ∀ i : Fin (totalPanels tGrid h + 1),
        |(discreteVolterraMatrix tGrid h a₀ K lam *ᵥ
            (fun q ↦ u ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩)) i -
          (a₀ (meshNode tGrid h i) * u ⟨meshNode tGrid h i, meshNode_mem_Icc htGrid h i⟩ -
            lam * ∫ s in (tGrid 0)..(meshNode tGrid h i),
              K (meshNode tGrid h i) s *
                IccExtend (htGrid (by change 0 < m; exact hm)).le u s)| < ε := by
  let t₀ := tGrid 0; let T := tGrid (Fin.last m)
  have ht₀T_lt : t₀ < T := htGrid (by change 0 < m; exact hm)
  have ht₀T : t₀ ≤ T := ht₀T_lt.le
  obtain ⟨M_K, hK_bdd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  have hMK : 0 ≤ M_K := (norm_nonneg _).trans
    (hK_bdd (t₀, t₀) ⟨left_mem_Icc.mpr ht₀T, left_mem_Icc.mpr ht₀T⟩)
  intro ε hε
  let denom : ℝ := 2 * (|lam| + 1) * (T - t₀) * (‖u‖ + M_K + 1)
  have hdenom_pos : 0 < denom := by have : 0 < T - t₀ := sub_pos.mpr ht₀T_lt; positivity
  let η : ℝ := ε / denom
  have hη : 0 < η := div_pos hε hdenom_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK) η hη
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous u.continuous) η hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {h} hh hh_lt i ↦ ?_⟩
  let τ := meshNode tGrid h
  let uVec : Fin (totalPanels tGrid h + 1) → ℝ := fun q ↦ u ⟨τ q, meshNode_mem_Icc htGrid h q⟩
  have hτi_mem : τ i ∈ Icc t₀ T := meshNode_mem_Icc htGrid h i
  have hg_cont : ContinuousOn (fun s ↦ K (τ i) s * IccExtend ht₀T u s) (Icc t₀ T) :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hτi_mem, hs⟩).mul
      (continuousOn_iccExtend ht₀T u)
  let errInt : Fin (totalPanels tGrid h) → ℝ := fun p ↦
    ∫ s in (τ p.castSucc)..(τ p.succ),
      (K (τ i) s * IccExtend ht₀T u s -
        K (τ i) ((τ p.castSucc + τ p.succ) / 2) * ((uVec p.castSucc + uVec p.succ) / 2))
  have hdiff_eq :
      (discreteVolterraMatrix tGrid h a₀ K lam *ᵥ uVec) i -
        (a₀ (τ i) * u ⟨τ i, hτi_mem⟩ -
          lam * ∫ s in t₀..(τ i), K (τ i) s * IccExtend ht₀T u s) =
      lam * ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1, errInt p := by
    have hquad_rewrite :
        (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
          quadWeight tGrid h K lam i p * (uVec p.castSucc + uVec p.succ)) =
        lam * ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
          ∫ _ in (τ p.castSucc)..(τ p.succ),
            K (τ i) ((τ p.castSucc + τ p.succ) / 2) * ((uVec p.castSucc + uVec p.succ) / 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, quadWeight_def]; ring
    have hsum_congr : (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
          ((∫ s in (τ p.castSucc)..(τ p.succ), K (τ i) s * IccExtend ht₀T u s) -
            (∫ _ in (τ p.castSucc)..(τ p.succ),
              K (τ i) ((τ p.castSucc + τ p.succ) / 2) * ((uVec p.castSucc + uVec p.succ) / 2)))) =
        ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1, errInt p :=
      Finset.sum_congr rfl fun p _ ↦ (intervalIntegral.integral_sub
        (hg_cont.mono (uIcc_subset_Icc (meshNode_mem_Icc htGrid h p.castSucc)
          (meshNode_mem_Icc htGrid h p.succ))).intervalIntegrable
        intervalIntegrable_const).symm
    have hring : ∀ A B C : ℝ, (A - lam * B) - (A - lam * C) = lam * (C - B) := fun _ _ _ ↦ by ring
    rw [discreteVolterraMatrix_mulVec_apply, hquad_rewrite,
      integral_meshNode_eq_sum_panels htGrid h hg_cont i]
    change (a₀ (τ i) * u ⟨τ i, hτi_mem⟩ - lam * _) - _ = _
    rw [hring, ← Finset.sum_sub_distrib, hsum_congr]
  have hpanel_bound : ∀ p : Fin (totalPanels tGrid h),
      |errInt p| ≤ η * (‖u‖ + M_K) * (τ p.succ - τ p.castSucc) := by
    intro p
    have hp_lt : τ p.castSucc < τ p.succ := strictMono_meshNode htGrid h p.castSucc_lt_succ
    have hstep_lt : τ p.succ - τ p.castSucc < h := meshNode_succ_sub_castSucc_lt tGrid hh p
    have hp0_mem := meshNode_mem_Icc htGrid h p.castSucc
    have hp1_mem := meshNode_mem_Icc htGrid h p.succ
    have hm_mem : (τ p.castSucc + τ p.succ) / 2 ∈ Icc t₀ T :=
      ⟨by linarith [hp0_mem.1, hp_lt], by linarith [hp1_mem.2, hp_lt]⟩
    have hpt : ∀ s ∈ uIoc (τ p.castSucc) (τ p.succ),
        ‖K (τ i) s * IccExtend ht₀T u s -
          K (τ i) ((τ p.castSucc + τ p.succ) / 2) *
            ((uVec p.castSucc + uVec p.succ) / 2)‖ ≤ η * (‖u‖ + M_K) := by
      intro s hs
      have hs_icc : s ∈ Icc (τ p.castSucc) (τ p.succ) := (uIcc_of_le hp_lt.le) ▸ uIoc_subset_uIcc hs
      have hs_mem : s ∈ Icc t₀ T := ⟨hp0_mem.1.trans hs_icc.1, hs_icc.2.trans hp1_mem.2⟩
      have hK_diff : |K (τ i) s - K (τ i) ((τ p.castSucc + τ p.succ) / 2)| < η := by
        refine Real.dist_eq _ _ ▸ hδ₁ (τ i, s) ⟨hτi_mem, hs_mem⟩
          (τ i, (τ p.castSucc + τ p.succ) / 2) ⟨hτi_mem, hm_mem⟩ ?_
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        have hmid : |s - (τ p.castSucc + τ p.succ) / 2| ≤ (τ p.succ - τ p.castSucc) / 2 :=
          abs_le.mpr ⟨by linarith [hs_icc.1, hs_icc.2], by linarith [hs_icc.1, hs_icc.2]⟩
        exact hmid.trans_lt (by linarith [hh_lt.trans_le (min_le_left δ₁ δ₂)])
      have hu0 : |u ⟨s, hs_mem⟩ - uVec p.castSucc| < η :=
        hδ₂ (by rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_icc.1)]
                exact (by linarith [hs_icc.2] : s - τ p.castSucc < h).trans
                  (hh_lt.trans_le (min_le_right δ₁ δ₂)))
      have hu1 : |u ⟨s, hs_mem⟩ - uVec p.succ| < η :=
        hδ₂ (by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
                  abs_of_nonneg (sub_nonneg.mpr hs_icc.2)]
                exact (by linarith [hs_icc.1] : τ p.succ - s < h).trans
                  (hh_lt.trans_le (min_le_right δ₁ δ₂)))
      have hid : K (τ i) s * IccExtend ht₀T u s -
          K (τ i) ((τ p.castSucc + τ p.succ) / 2) * ((uVec p.castSucc + uVec p.succ) / 2) =
          (K (τ i) s - K (τ i) ((τ p.castSucc + τ p.succ) / 2)) * u ⟨s, hs_mem⟩ +
            K (τ i) ((τ p.castSucc + τ p.succ) / 2) *
              (((u ⟨s, hs_mem⟩ - uVec p.castSucc) + (u ⟨s, hs_mem⟩ - uVec p.succ)) / 2) := by
        rw [IccExtend_of_mem ht₀T u hs_mem]; ring
      rw [Real.norm_eq_abs, hid]
      have hu_avg : |((u ⟨s, hs_mem⟩ - uVec p.castSucc) +
          (u ⟨s, hs_mem⟩ - uVec p.succ)) / 2| ≤ η := by
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        linarith [(abs_add_le _ _).trans (add_le_add hu0.le hu1.le)]
      have hKm : |K (τ i) ((τ p.castSucc + τ p.succ) / 2)| ≤ M_K := by
        simpa [Real.norm_eq_abs] using hK_bdd (τ i, (τ p.castSucc + τ p.succ) / 2) ⟨hτi_mem, hm_mem⟩
      calc |(_ * _) + (_ * _)| ≤ |_ * _| + |_ * _| := abs_add_le _ _
        _ ≤ η * ‖u‖ + M_K * η := by
            rw [abs_mul, abs_mul]
            exact add_le_add
              (mul_le_mul hK_diff.le (abs_apply_le_norm u ⟨s, hs_mem⟩) (abs_nonneg _) hη.le)
              (mul_le_mul hKm hu_avg (abs_nonneg _) hMK)
        _ = η * (‖u‖ + M_K) := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [abs_of_pos (sub_pos.mpr hp_lt)] at hnorm
  have hsum_err : |∑ p : Fin (totalPanels tGrid h) with p.1 < i.1, errInt p| ≤
      η * (‖u‖ + M_K) * (T - t₀) :=
    calc |∑ p : Fin (totalPanels tGrid h) with p.1 < i.1, errInt p|
        ≤ η * (‖u‖ + M_K) * ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
            (τ p.succ - τ p.castSucc) := by
          rw [Finset.mul_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
            (hpanel_bound p).trans_eq (by ring))
      _ ≤ η * (‖u‖ + M_K) * (T - t₀) :=
          mul_le_mul_of_nonneg_left (sum_panel_lengths_le htGrid h i) (by positivity)
  rw [hdiff_eq, abs_mul]
  calc |lam| * |∑ p : Fin (totalPanels tGrid h) with p.1 < i.1, errInt p|
      ≤ |lam| * (η * (‖u‖ + M_K) * (T - t₀)) := mul_le_mul_of_nonneg_left hsum_err (abs_nonneg _)
    _ ≤ (|lam| + 1) * (η * (‖u‖ + M_K + 1) * (T - t₀)) := mul_le_mul (by linarith)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hη.le)
          (sub_nonneg.mpr ht₀T)) (by positivity) (by positivity)
    _ = ε / 2 := by dsimp only [η, denom]; field_simp [hdenom_pos.ne']
    _ < ε := half_lt_self hε

/-- **Entrywise convergence `discreteLoadMatrix → normalizedLoadMatrix`.** Under continuous
nonvanishing `a₀`, continuous `a j`, and continuous `K`, every entry `(r, j)` of
`discreteLoadMatrix tGrid h a₀ a K lam` converges uniformly to the corresponding entry of
`normalizedLoadMatrix (tGrid 0) (interiorLoadNodes tGrid) a₀ a K lam` as `h → 0⁺`. -/
theorem tendsto_discreteLoadMatrix_normalizedLoadMatrix {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc (tGrid 0) (tGrid (Fin.last m))))
    (ha₀_ne : ∀ t ∈ Icc (tGrid 0) (tGrid (Fin.last m)), a₀ t ≠ 0)
    {a : Fin (m - 1) → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc (tGrid 0) (tGrid (Fin.last m))))
    {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry
      (Icc (tGrid 0) (tGrid (Fin.last m)) ×ˢ Icc (tGrid 0) (tGrid (Fin.last m))))
    (lam : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ {h : ℝ}, 0 < h → h < δ → ∀ r j : Fin (m - 1),
      |discreteLoadMatrix tGrid h a₀ a K lam r j -
        normalizedLoadMatrix (tGrid 0) (interiorLoadNodes tGrid) a₀ a K lam r j| < ε := by
  let t₀ := tGrid 0; let T := tGrid (Fin.last m)
  have ht₀T : t₀ ≤ T := (htGrid (by change 0 < m; exact hm)).le
  obtain ⟨h_vol, hh_vol, C_vol, hC_vol, hvol⟩ :=
    exists_pos_discreteVolterra_uniform_stability hm htGrid ha₀ ha₀_ne hK lam
  have hK_div := continuousOn_kernel_div_a0 hK ha₀ ha₀_ne
  intro ε hε
  let ε' : ℝ := ε / (2 * C_vol)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have hbasis_conv : ∀ j : Fin (m - 1), ∃ δ_j > 0, ∀ {h : ℝ}, 0 < h → h < δ_j →
      h ≤ h_vol → ∀ r : Fin (m - 1),
        |discreteLoadMatrix tGrid h a₀ a K lam r j -
          normalizedLoadMatrix t₀ (interiorLoadNodes tGrid) a₀ a K lam r j| < ε := by
    intro j
    have ha_div := continuousOn_div_a0 (ha j) ha₀ ha₀_ne
    let u_j : C(Icc t₀ T, ℝ) :=
      restrictIcc (continuousOn_resolventTransform ht₀T hK_div ha_div lam)
    have hu_eq : ∀ t : Icc t₀ T,
        a₀ t.1 * u_j t - lam * (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T u_j s) = a j t.1 := by
      intro t
      have hres := (sub_lam_integral_eq_iff_resolventTransform ht₀T hK_div ha_div lam u_j).mpr
        (fun s ↦ by simp [u_j]) t
      have hrew : (fun s ↦ K t.1 s / a₀ t.1 * IccExtend ht₀T u_j s) =
          fun s ↦ (a₀ t.1)⁻¹ * (K t.1 s * IccExtend ht₀T u_j s) := by
        ext s; rw [div_eq_mul_inv]; ring
      rw [hrew, intervalIntegral.integral_const_mul, div_eq_inv_mul] at hres
      have hmul := congrArg (a₀ t.1 * ·) hres
      field_simp [ha₀_ne t.1 t.2] at hmul; linarith
    obtain ⟨δ_j, hδ_j, hcons⟩ :=
      tendsto_discreteVolterraMatrix_consistency hm htGrid a₀ hK lam u_j ε' hε'
    refine ⟨δ_j, hδ_j, fun {h} hh hh_lt hh_vol r ↦ ?_⟩
    obtain ⟨hstab_v, _, _, hunitL⟩ := hvol hh hh_vol
    let L := discreteVolterraMatrix tGrid h a₀ K lam
    let b_h := L⁻¹ *ᵥ collocationRHS tGrid h (a j)
    let uVec : Fin (totalPanels tGrid h + 1) → ℝ :=
      fun q ↦ u_j ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩
    have hL_mul_b : L *ᵥ b_h = collocationRHS tGrid h (a j) := by
      dsimp only [b_h]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hunitL), Matrix.one_mulVec]
    have hres_norm : ‖L *ᵥ (uVec - b_h)‖ ≤ ε' := by
      refine (pi_norm_le_iff_of_nonneg hε'.le).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, Matrix.mulVec_sub, Pi.sub_apply, hL_mul_b, collocationRHS_apply,
        ← hu_eq ⟨meshNode tGrid h i, meshNode_mem_Icc htGrid h i⟩]
      exact (hcons hh hh_lt i).le
    have hdiff_r :
        |b_h (interiorLoadIdx tGrid h r) - uVec (interiorLoadIdx tGrid h r)| ≤ ε / 2 := by
      have hdiff_norm : ‖uVec - b_h‖ ≤ ε / 2 :=
        ((hstab_v (uVec - b_h)).trans (mul_le_mul_of_nonneg_left hres_norm hC_vol.le)).trans_eq
          (by dsimp only [ε']; field_simp [hC_vol.ne'])
      rw [abs_sub_comm]
      exact (Real.norm_eq_abs ((uVec - b_h) _) ▸
        norm_le_pi_norm (uVec - b_h) (interiorLoadIdx tGrid h r)).trans hdiff_norm
    have heq_entry : discreteLoadMatrix tGrid h a₀ a K lam r j -
        normalizedLoadMatrix t₀ (interiorLoadNodes tGrid) a₀ a K lam r j =
        b_h (interiorLoadIdx tGrid h r) - uVec (interiorLoadIdx tGrid h r) := by
      rw [discreteLoadMatrix_apply, normalizedLoadMatrix_apply]
      have hu_node : uVec (interiorLoadIdx tGrid h r) =
          resolventTransform t₀ (fun t s ↦ K t s / a₀ t) (fun t ↦ a j t / a₀ t)
            (interiorLoadNodes tGrid r) lam := by
        dsimp only [uVec, u_j]; rw [restrictIcc_apply]
        change resolventTransform t₀ (fun t s ↦ K t s / a₀ t) (fun t ↦ a j t / a₀ t)
          (meshNode tGrid h (interiorLoadIdx tGrid h r)) lam = _
        rw [meshNode_interiorLoadIdx]
      rw [hu_node]
      change (if r = j then 1 else 0) + b_h (interiorLoadIdx tGrid h r) - _ = _; ring
    rw [heq_entry]; exact hdiff_r.trans_lt (half_lt_self hε)
  choose δ_fun hδ_pos hδ_spec using hbasis_conv
  by_cases hk : 0 < m - 1
  · have hne : (Finset.univ : Finset (Fin (m - 1))).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    refine ⟨min h_vol (Finset.univ.inf' hne δ_fun),
      lt_min hh_vol ((Finset.lt_inf'_iff hne).mpr fun j _ ↦ hδ_pos j), fun {h} hh hh_lt r j ↦ ?_⟩
    exact hδ_spec j hh (hh_lt.trans_le ((min_le_right _ _).trans
      (Finset.inf'_le _ (Finset.mem_univ j)))) (hh_lt.le.trans (min_le_left _ _)) r
  · refine ⟨1, one_pos, fun {h} _ _ r ↦ False.elim (hk (Nat.zero_lt_of_lt r.isLt))⟩

private lemma matrix_inv_norm_bound {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hdet : A.det ≠ 0) :
    ∃ C > 0, ∀ c : Fin k → ℝ, ‖c‖ ≤ C * ‖A *ᵥ c‖ := by
  by_cases hk : 0 < k
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne fun i ↦ ∑ j : Fin k, |A⁻¹ i j|
    let C : ℝ := max M 1
    refine ⟨C, lt_of_lt_of_le one_pos (le_max_right M 1), fun c ↦ ?_⟩
    have hc_eq : c = A⁻¹ *ᵥ (A *ᵥ c) := by
      calc c = (A⁻¹ * A) *ᵥ c := by
            rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ (A *ᵥ c) := (Matrix.mulVec_mulVec c A⁻¹ A).symm
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (lt_of_lt_of_le one_pos
      (le_max_right M 1)).le (norm_nonneg _))).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, show c i = ∑ j : Fin k, A⁻¹ i j * (A *ᵥ c) j by
      simpa [Matrix.mulVec, dotProduct] using congrFun hc_eq i]
    calc |∑ j : Fin k, A⁻¹ i j * (A *ᵥ c) j|
        ≤ ∑ j : Fin k, |A⁻¹ i j| * ‖A *ᵥ c‖ := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left
              (Real.norm_eq_abs ((A *ᵥ c) j) ▸ norm_le_pi_norm (A *ᵥ c) j) (abs_nonneg _))
      _ = (∑ j : Fin k, |A⁻¹ i j|) * ‖A *ᵥ c‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ C * ‖A *ᵥ c‖ := mul_le_mul_of_nonneg_right
          ((Finset.le_sup' (fun r ↦ ∑ j : Fin k, |A⁻¹ r j|) (Finset.mem_univ i)).trans
            (le_max_left M 1)) (norm_nonneg _)
  · exact ⟨1, one_pos, fun c ↦ by
      have : c = 0 := by ext i; exact False.elim (hk (Nat.zero_lt_of_lt i.isLt))
      simp [this]⟩

private lemma matrix_perturbation_bound {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} {C ε : ℝ}
    (hC : 0 < C) (hstab : ∀ c : Fin k → ℝ, ‖c‖ ≤ C * ‖A *ᵥ c‖)
    (hε : ε = (2 * C * ((k : ℝ) + 1))⁻¹) (hclose : ∀ i j, |B i j - A i j| ≤ ε) :
    B.det ≠ 0 ∧ ∀ c : Fin k → ℝ, ‖c‖ ≤ (2 * C) * ‖B *ᵥ c‖ := by
  have hε_nonneg : 0 ≤ ε := by rw [hε]; positivity
  have hpert : ∀ c : Fin k → ℝ, ‖(B - A) *ᵥ c‖ ≤ (1 / (2 * C)) * ‖c‖ := fun c ↦ by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg c))).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ j : Fin k, (B - A) i j * c j|
        ≤ ∑ _j : Fin k, ε * ‖c‖ := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hclose i j)
              (Real.norm_eq_abs (c j) ▸ norm_le_pi_norm c j) (abs_nonneg _) hε_nonneg)
      _ ≤ ((k : ℝ) + 1) * ε * ‖c‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc]; gcongr; linarith
      _ = (1 / (2 * C)) * ‖c‖ := by
          rw [hε]; have hden : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hC.ne', hden]
  have hstab_B : ∀ c : Fin k → ℝ, ‖c‖ ≤ (2 * C) * ‖B *ᵥ c‖ := fun c ↦ by
    have hsplit : A *ᵥ c = B *ᵥ c - (B - A) *ᵥ c := by rw [Matrix.sub_mulVec]; abel
    have h1 : ‖c‖ ≤ C * ‖B *ᵥ c‖ + C * ((1 / (2 * C)) * ‖c‖) :=
      ((hstab c).trans (mul_le_mul_of_nonneg_left (hsplit ▸ norm_sub_le _ _) hC.le)).trans
        (by rw [mul_add]; gcongr; exact hpert c)
    have hhalf : C * ((1 / (2 * C)) * ‖c‖) = (1 / 2) * ‖c‖ := by field_simp [hC.ne']
    rw [hhalf] at h1; linarith
  exact ⟨det_ne_zero_of_ker_eq_bot (ker_eq_bot_of_norm_le_mul hstab_B), hstab_B⟩

/-- **Uniform collocation-matrix nonsingularity and inverse stability.** When
`(normalizedLoadMatrix t₀ (interiorLoadNodes tGrid) a₀ a K lam).det ≠ 0` and all input functions
are continuous with `a₀` nonvanishing on `[t₀, T]`, there exist `h₀ > 0` and `C_stab > 0` such that
for all `0 < h ≤ h₀`:
1. `(collocationMatrix tGrid h a₀ a K lam).det ≠ 0`, and
2. `‖v‖ ≤ C_stab * ‖collocationMatrix tGrid h a₀ a K lam *ᵥ v‖` for all `v`. -/
theorem exists_pos_collocationMatrix_uniform_stability {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc (tGrid 0) (tGrid (Fin.last m))))
    (ha₀_ne : ∀ t ∈ Icc (tGrid 0) (tGrid (Fin.last m)), a₀ t ≠ 0)
    {a : Fin (m - 1) → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc (tGrid 0) (tGrid (Fin.last m))))
    {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry
      (Icc (tGrid 0) (tGrid (Fin.last m)) ×ˢ Icc (tGrid 0) (tGrid (Fin.last m))))
    (lam : ℝ)
    (hdet : (normalizedLoadMatrix (tGrid 0) (interiorLoadNodes tGrid) a₀ a K lam).det ≠ 0) :
    ∃ h₀ > 0, ∃ C_stab > 0, ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
      (collocationMatrix tGrid h a₀ a K lam).det ≠ 0 ∧
      ∀ v : Fin (totalPanels tGrid h + 1) → ℝ,
        ‖v‖ ≤ C_stab * ‖collocationMatrix tGrid h a₀ a K lam *ᵥ v‖ := by
  let t₀ := tGrid 0; let T := tGrid (Fin.last m)
  have ht₀T : t₀ ≤ T := (htGrid (by change 0 < m; exact hm)).le
  obtain ⟨h_vol, hh_vol, C_vol, hC_vol, hvol⟩ :=
    exists_pos_discreteVolterra_uniform_stability hm htGrid ha₀ ha₀_ne hK lam
  obtain ⟨C_load₀, hC_load₀, hload₀⟩ := matrix_inv_norm_bound hdet
  let ε₀ : ℝ := (2 * C_load₀ * (((m - 1 : ℕ) : ℝ) + 1))⁻¹
  obtain ⟨δ₀, hδ₀, hconv⟩ := tendsto_discreteLoadMatrix_normalizedLoadMatrix hm htGrid ha₀
    ha₀_ne ha hK lam ε₀ (by positivity)
  have ha_bdd : ∀ j : Fin (m - 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc t₀ T, |a j t| ≤ M := fun j ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha j)
    exact ⟨M, (norm_nonneg _).trans (hM t₀ (left_mem_Icc.mpr ht₀T)), fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hM t ht⟩
  choose A_bound hA_nonneg hA_ub using ha_bdd
  let S_a : ℝ := ∑ j : Fin (m - 1), A_bound j
  let C_load : ℝ := 2 * C_load₀
  let C_stab : ℝ := C_vol + C_load * C_vol ^ 2 * S_a
  have hS_a : 0 ≤ S_a := Finset.sum_nonneg fun j _ ↦ hA_nonneg j
  have hC_load : 0 < C_load := by positivity
  refine ⟨min h_vol (δ₀ / 2), lt_min hh_vol (half_pos hδ₀), C_stab, by positivity,
    fun {h} hh hh_le ↦ ?_⟩
  obtain ⟨hstab_L, _, _, hunitL⟩ := hvol hh (hh_le.trans (min_le_left _ _))
  obtain ⟨hdet_D, hstab_D⟩ := matrix_perturbation_bound hC_load₀ hload₀ rfl fun r j ↦
    (hconv hh (lt_of_le_of_lt (hh_le.trans (min_le_right _ _)) (half_lt_self hδ₀)) r j).le
  refine ⟨(det_collocationMatrix_ne_zero_iff_det_discreteLoadMatrix_ne_zero
    tGrid h a₀ a K lam hunitL).mpr hdet_D, fun v ↦ ?_⟩
  let A_h := collocationMatrix tGrid h a₀ a K lam
  let L_h := discreteVolterraMatrix tGrid h a₀ K lam
  let D_h := discreteLoadMatrix tGrid h a₀ a K lam
  let w := A_h *ᵥ v; let F_h := L_h⁻¹ *ᵥ w
  let c : Fin (m - 1) → ℝ := fun j ↦ v (interiorLoadIdx tGrid h j)
  let b_h : Fin (m - 1) → Fin (totalPanels tGrid h + 1) → ℝ :=
    fun j ↦ L_h⁻¹ *ᵥ collocationRHS tGrid h (a j)
  obtain ⟨hc_eq, hv_eq⟩ := (collocationMatrix_mulVec_eq_iff_discreteLoadMatrix
    tGrid h a₀ a K lam hunitL v w).mp rfl
  have hLinv_bound :
      ∀ u : Fin (totalPanels tGrid h + 1) → ℝ, ‖L_h⁻¹ *ᵥ u‖ ≤ C_vol * ‖u‖ := fun u ↦ by
    have hmul : L_h *ᵥ (L_h⁻¹ *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv L_h ((Matrix.isUnit_iff_isUnit_det L_h).mp hunitL),
        Matrix.one_mulVec]
    have hstab_u := hstab_L (L_h⁻¹ *ᵥ u)
    change ‖L_h⁻¹ *ᵥ u‖ ≤ C_vol * ‖L_h *ᵥ (L_h⁻¹ *ᵥ u)‖ at hstab_u; rwa [hmul] at hstab_u
  have hF_norm : ‖F_h‖ ≤ C_vol * ‖w‖ := hLinv_bound w
  have hDc_norm : ‖D_h *ᵥ c‖ ≤ C_vol * ‖w‖ := by
    change ‖D_h *ᵥ (fun j ↦ v (interiorLoadIdx tGrid h j))‖ ≤ _; rw [hc_eq]
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hC_vol.le (norm_nonneg w))).mpr fun r ↦
      (norm_le_pi_norm F_h (interiorLoadIdx tGrid h r)).trans hF_norm
  have hc_norm : ‖c‖ ≤ C_load * C_vol * ‖w‖ :=
    (hstab_D c).trans ((mul_le_mul_of_nonneg_left hDc_norm hC_load.le).trans_eq (by ring))
  have hb_norm : ∀ j : Fin (m - 1), ‖b_h j‖ ≤ C_vol * A_bound j := fun j ↦
    (hLinv_bound _).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (hA_nonneg j)).mpr fun i ↦ by
        rw [Real.norm_eq_abs, collocationRHS_apply]
        exact hA_ub j (meshNode tGrid h i) (meshNode_mem_Icc htGrid h i)) hC_vol.le)
  have hsum_norm : ‖∑ j : Fin (m - 1), v (interiorLoadIdx tGrid h j) • b_h j‖ ≤
      C_load * C_vol ^ 2 * S_a * ‖w‖ := by
    calc ‖∑ j : Fin (m - 1), v (interiorLoadIdx tGrid h j) • b_h j‖
        ≤ ∑ j : Fin (m - 1), (C_load * C_vol * ‖w‖) * (C_vol * A_bound j) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((Real.norm_eq_abs (c j) ▸ norm_le_pi_norm c j).trans hc_norm)
              (hb_norm j) (norm_nonneg _) (by positivity))
      _ = C_load * C_vol ^ 2 * S_a * ‖w‖ := by
          dsimp only [S_a]; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact ((hv_eq ▸ norm_sub_le F_h _).trans (add_le_add hF_norm hsum_norm)).trans_eq
    (by dsimp only [C_stab]; ring)

/-! ### 3. Collocation Solution, $C^0$ Convergence, and $C^2$ Quadratic Error Bound -/

/-- The nodal collocation solution vector
`v_h = (collocationMatrix tGrid h a₀ a K lam)⁻¹ *ᵥ collocationRHS tGrid h f` solving the
midpoint collocation SLAE. -/
noncomputable def collocationSol {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    Fin (totalPanels tGrid h + 1) → ℝ :=
  (collocationMatrix tGrid h a₀ a K lam)⁻¹ *ᵥ collocationRHS tGrid h f

/-- Definitional equation for `collocationSol`. -/
theorem collocationSol_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    collocationSol tGrid h a₀ a K f lam =
      (collocationMatrix tGrid h a₀ a K lam)⁻¹ *ᵥ collocationRHS tGrid h f := rfl

/-- When `(collocationMatrix ...).det ≠ 0`, `collocationSol` satisfies the collocation SLAE. -/
theorem collocationMatrix_mulVec_collocationSol {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ)
    (hdet : (collocationMatrix tGrid h a₀ a K lam).det ≠ 0) :
    collocationMatrix tGrid h a₀ a K lam *ᵥ collocationSol tGrid h a₀ a K f lam =
      collocationRHS tGrid h f := by
  rw [collocationSol_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- When `(collocationMatrix ...).det ≠ 0`, `collocationSol` is the unique solution of the
collocation SLAE `collocationMatrix *ᵥ v = collocationRHS`. -/
theorem existsUnique_collocationMatrix_mulVec_eq {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (h : ℝ)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ)
    (hdet : (collocationMatrix tGrid h a₀ a K lam).det ≠ 0) :
    ∃! v : Fin (totalPanels tGrid h + 1) → ℝ,
      collocationMatrix tGrid h a₀ a K lam *ᵥ v = collocationRHS tGrid h f :=
  ⟨collocationSol tGrid h a₀ a K f lam,
    collocationMatrix_mulVec_collocationSol tGrid h a₀ a K f lam hdet, fun v hv ↦ by
      rw [collocationSol_def, ← hv, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]⟩

/-- The continuous piecewise-linear collocation approximation
`X_N ∈ C(Set.Icc (tGrid 0) (tGrid (Fin.last m)), ℝ)` interpolating `collocationSol` on the
load-aligned mesh `meshNode tGrid h`. -/
noncomputable def collocationApprox {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    C(Icc (tGrid 0) (tGrid (Fin.last m)), ℝ) :=
  piecewiseLinearApprox hm htGrid hh (collocationSol tGrid h a₀ a K f lam)

/-- Definitional equation for `collocationApprox`. -/
theorem collocationApprox_def {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    collocationApprox hm htGrid hh a₀ a K f lam =
      piecewiseLinearApprox hm htGrid hh (collocationSol tGrid h a₀ a K f lam) := rfl

/-- Nodal evaluation of `collocationApprox` at `meshNode tGrid h i`. -/
@[simp, grind =]
theorem collocationApprox_meshNode {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    (a₀ : ℝ → ℝ) (a : Fin (m - 1) → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ)
    (i : Fin (totalPanels tGrid h + 1)) :
    collocationApprox hm htGrid hh a₀ a K f lam ⟨meshNode tGrid h i, meshNode_mem_Icc htGrid h i⟩ =
      collocationSol tGrid h a₀ a K f lam i := by
  rw [collocationApprox_def, piecewiseLinearApprox_meshNode]

private lemma collocationApprox_sub_le_of_bounds {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) {h : ℝ} (hh : 0 < h)
    {a₀ : ℝ → ℝ} {a : Fin (m - 1) → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {lam : ℝ}
    {C_stab ε_res ε_int : ℝ} (hC : 0 ≤ C_stab) (hε_res : 0 ≤ ε_res)
    (hdet : (collocationMatrix tGrid h a₀ a K lam).det ≠ 0)
    (hstab : ∀ v, ‖v‖ ≤ C_stab * ‖collocationMatrix tGrid h a₀ a K lam *ᵥ v‖)
    {x : C(Icc (tGrid 0) (tGrid (Fin.last m)), ℝ)}
    (hres : ∀ i : Fin (totalPanels tGrid h + 1),
      |(collocationMatrix tGrid h a₀ a K lam *ᵥ
          (fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩)) i -
        f (meshNode tGrid h i)| ≤ ε_res)
    (hinterp :
      ‖piecewiseLinearApprox hm htGrid hh
          (fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩) - x‖ ≤ ε_int) :
    ‖collocationApprox hm htGrid hh a₀ a K f lam - x‖ ≤ C_stab * ε_res + ε_int := by
  let xVec : Fin (totalPanels tGrid h + 1) → ℝ :=
    fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩
  let v_h := collocationSol tGrid h a₀ a K f lam
  have hv_err : ‖v_h - xVec‖ ≤ C_stab * ε_res := (hstab (v_h - xVec)).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hε_res).mpr fun i ↦ by
      rw [Real.norm_eq_abs, Matrix.mulVec_sub, Pi.sub_apply,
        collocationMatrix_mulVec_collocationSol tGrid h a₀ a K f lam hdet,
        collocationRHS_apply, abs_sub_comm]
      exact hres i) hC)
  have hnodal_err : ‖piecewiseLinearApprox hm htGrid hh (v_h - xVec)‖ ≤ C_stab * ε_res := by
    rw [norm_piecewiseLinearApprox_le_iff]
    exact ⟨mul_nonneg hC hε_res, fun i ↦
      (Real.norm_eq_abs ((v_h - xVec) i) ▸ norm_le_pi_norm (v_h - xVec) i).trans hv_err⟩
  have htri : collocationApprox hm htGrid hh a₀ a K f lam - x =
      piecewiseLinearApprox hm htGrid hh (v_h - xVec) +
        (piecewiseLinearApprox hm htGrid hh xVec - x) := by
    rw [collocationApprox_def, piecewiseLinearApprox_sub]
    change piecewiseLinearApprox hm htGrid hh v_h - x = _; abel
  exact (htri ▸ norm_add_le _ _).trans (add_le_add hnodal_err hinterp)

private lemma collocationMatrix_mulVec_xVec_sub_f {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid) (h : ℝ)
    {a₀ : ℝ → ℝ} {a : Fin (m - 1) → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {lam : ℝ}
    {x : C(Icc (tGrid 0) (tGrid (Fin.last m)), ℝ)}
    (hx : IsLVIESolution (htGrid (by change 0 < m; exact hm)).le
      (interiorLoadNodes tGrid) a₀ a K f lam x)
    (i : Fin (totalPanels tGrid h + 1)) :
    (collocationMatrix tGrid h a₀ a K lam *ᵥ
        (fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩)) i -
      f (meshNode tGrid h i) =
    lam * (∫ s in (tGrid 0)..(meshNode tGrid h i),
        K (meshNode tGrid h i) s * IccExtend (htGrid (by change 0 < m; exact hm)).le x s) -
      ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
        quadWeight tGrid h K lam i p *
          (x ⟨meshNode tGrid h p.castSucc, meshNode_mem_Icc htGrid h p.castSucc⟩ +
            x ⟨meshNode tGrid h p.succ, meshNode_mem_Icc htGrid h p.succ⟩) := by
  have hsol_i := (isLVIESolution_iff_of_mem_Icc (interiorLoadNodes_mem_Icc htGrid)).mp hx
    ⟨meshNode tGrid h i, meshNode_mem_Icc htGrid h i⟩
  have hload : (∑ j : Fin (m - 1), a j (meshNode tGrid h i) *
        x ⟨meshNode tGrid h (interiorLoadIdx tGrid h j),
          meshNode_mem_Icc htGrid h (interiorLoadIdx tGrid h j)⟩) =
      ∑ j : Fin (m - 1), a j (meshNode tGrid h i) *
        x ⟨interiorLoadNodes tGrid j, interiorLoadNodes_mem_Icc htGrid j⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (⟨meshNode tGrid h (interiorLoadIdx tGrid h j),
          meshNode_mem_Icc htGrid h (interiorLoadIdx tGrid h j)⟩ :
          Icc (tGrid 0) (tGrid (Fin.last m))) =
        ⟨interiorLoadNodes tGrid j, interiorLoadNodes_mem_Icc htGrid j⟩ from
        Subtype.ext (meshNode_interiorLoadIdx tGrid h j)]
  rw [collocationMatrix_mulVec_apply, hload]; linarith [hsol_i]

/-- **Unconditional `$C^0$` solvability and uniform convergence of the midpoint collocation
method.** Assuming only continuity of `a₀, a j, K, f`, nonvanishing of `a₀` on `[t₀, T]`, and
`(normalizedLoadMatrix t₀ (interiorLoadNodes tGrid) a₀ a K lam).det ≠ 0`, the LVIE admits a unique
continuous solution `x`, the collocation SLAE is uniquely solvable for all small `h > 0`, and
`collocationApprox hm htGrid hh a₀ a K f lam → x` uniformly on `[t₀, T]` as `h → 0⁺`. -/
theorem exists_pos_collocation_solvable_and_tendsto {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc (tGrid 0) (tGrid (Fin.last m))))
    (ha₀_ne : ∀ t ∈ Icc (tGrid 0) (tGrid (Fin.last m)), a₀ t ≠ 0)
    {a : Fin (m - 1) → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc (tGrid 0) (tGrid (Fin.last m))))
    {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry
      (Icc (tGrid 0) (tGrid (Fin.last m)) ×ˢ Icc (tGrid 0) (tGrid (Fin.last m))))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (tGrid 0) (tGrid (Fin.last m))))
    (lam : ℝ)
    (hdet : (normalizedLoadMatrix (tGrid 0) (interiorLoadNodes tGrid) a₀ a K lam).det ≠ 0) :
    ∃ x : C(Icc (tGrid 0) (tGrid (Fin.last m)), ℝ),
      IsLVIESolution (htGrid (by change 0 < m; exact hm)).le
        (interiorLoadNodes tGrid) a₀ a K f lam x ∧
      (∀ y, IsLVIESolution (htGrid (by change 0 < m; exact hm)).le
        (interiorLoadNodes tGrid) a₀ a K f lam y → y = x) ∧
      (∃ h₀ > 0, ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
        (collocationMatrix tGrid h a₀ a K lam).det ≠ 0 ∧
        ∃! v : Fin (totalPanels tGrid h + 1) → ℝ,
          collocationMatrix tGrid h a₀ a K lam *ᵥ v = collocationRHS tGrid h f) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ {h : ℝ} (hh : 0 < h), h < δ →
        ‖collocationApprox hm htGrid hh a₀ a K f lam - x‖ < ε) := by
  let t₀ := tGrid 0; let T := tGrid (Fin.last m)
  have ht₀T : t₀ ≤ T := (htGrid (by change 0 < m; exact hm)).le
  obtain ⟨x, hx_sol, hx_uniq⟩ := existsUnique_isLVIESolution_of_det_ne_zero ht₀T
    (interiorLoadNodes_mem_Icc htGrid) ha₀ ha₀_ne ha hK hf hdet
  obtain ⟨h₀, hh₀, C_stab, hC_stab, hstab⟩ :=
    exists_pos_collocationMatrix_uniform_stability hm htGrid ha₀ ha₀_ne ha hK lam hdet
  refine ⟨x, hx_sol, fun y hy ↦ hx_uniq y hy, ⟨h₀, hh₀, fun {h} hh hle ↦
    ⟨(hstab hh hle).1, existsUnique_collocationMatrix_mulVec_eq tGrid h a₀ a K f lam
      (hstab hh hle).1⟩⟩, fun ε hε ↦ ?_⟩
  have hx_cont : ContinuousOn (IccExtend ht₀T x) (Icc t₀ T) := continuousOn_iccExtend ht₀T x
  obtain ⟨δ_interp, hδ_interp, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous x.continuous) (ε / 3) (by positivity)
  obtain ⟨δ_cons, hδ_cons, hcons⟩ := tendsto_discreteVolterraMatrix_consistency hm htGrid a₀ hK
    lam x (ε / (2 * C_stab)) (div_pos hε (by positivity))
  refine ⟨min h₀ (min δ_interp δ_cons), lt_min hh₀ (lt_min hδ_interp hδ_cons),
    fun {h} hh hh_lt ↦ ?_⟩
  obtain ⟨hdet_h, hstab_h⟩ := hstab hh (hh_lt.le.trans (min_le_left _ _))
  have hres : ∀ i : Fin (totalPanels tGrid h + 1),
      |(collocationMatrix tGrid h a₀ a K lam *ᵥ
          (fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩)) i -
        f (meshNode tGrid h i)| ≤ ε / (2 * C_stab) := fun i ↦ by
    rw [collocationMatrix_mulVec_xVec_sub_f hm htGrid h hx_sol i,
      show (lam * ∫ s in t₀..(meshNode tGrid h i), K (meshNode tGrid h i) s *
          IccExtend ht₀T x s) -
        ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1, quadWeight tGrid h K lam i p *
          (x ⟨meshNode tGrid h p.castSucc, meshNode_mem_Icc htGrid h p.castSucc⟩ +
            x ⟨meshNode tGrid h p.succ, meshNode_mem_Icc htGrid h p.succ⟩) =
        (discreteVolterraMatrix tGrid h a₀ K lam *ᵥ
          (fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩)) i -
          (a₀ (meshNode tGrid h i) * x ⟨meshNode tGrid h i, meshNode_mem_Icc htGrid h i⟩ -
            lam * ∫ s in t₀..(meshNode tGrid h i),
              K (meshNode tGrid h i) s * IccExtend ht₀T x s) by
        rw [discreteVolterraMatrix_mulVec_apply]; ring]
    exact (hcons hh (hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) i).le
  have hinterp : ‖piecewiseLinearApprox hm htGrid hh
      (fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩) - x‖ ≤ ε / 3 := by
    have h_eq : piecewiseLinearApprox hm htGrid hh
          (fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩) - x =
        piecewiseLinearApprox hm htGrid hh (fun q ↦ IccExtend ht₀T x (meshNode tGrid h q)) -
          restrictIcc hx_cont := by
      rw [restrictIcc_iccExtend ht₀T x]; congr 2; ext q
      rw [IccExtend_of_mem ht₀T x (meshNode_mem_Icc htGrid h q)]
    rw [h_eq]
    refine norm_piecewiseLinearApprox_sub_le_of_modulus hm htGrid hh hx_cont
      fun s hs y hy hdist ↦ ?_
    rw [IccExtend_of_mem ht₀T x hs, IccExtend_of_mem ht₀T x hy]
    refine (Real.dist_eq _ _ ▸ huc ?_).le
    rw [Subtype.dist_eq, Real.dist_eq]
    exact hdist.trans_lt (hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hbound := collocationApprox_sub_le_of_bounds hm htGrid hh hC_stab.le
    (by positivity) hdet_h hstab_h hres hinterp
  linarith [show C_stab * (ε / (2 * C_stab)) + ε / 3 = 5 / 6 * ε by
    field_simp [hC_stab.ne']; ring]

private noncomputable def partialS (t₀ T : ℝ) (K : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  fderivWithin ℝ K.uncurry (Icc t₀ T ×ˢ Icc t₀ T) (t, s) (0, 1)

private noncomputable def partialSS (t₀ T : ℝ) (K : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  fderivWithin ℝ (partialS t₀ T K).uncurry (Icc t₀ T ×ˢ Icc t₀ T) (t, s) (0, 1)

private lemma hasDerivAt_partialS_Ioo {t₀ T : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) {t : ℝ} (ht : t ∈ Icc t₀ T)
    {s : ℝ} (hs : s ∈ Ioo t₀ T) :
    HasDerivAt (fun r ↦ K t r) (partialS t₀ T K t s) s := by
  have hdiff := hK.differentiableOn one_ne_zero (t, s) ⟨ht, Ioo_subset_Icc_self hs⟩
  have hline : HasDerivWithinAt (fun r : ℝ ↦ (t, r)) (0, 1) (Icc t₀ T) s :=
    (hasDerivWithinAt_const s (Icc t₀ T) t).prodMk (hasDerivWithinAt_id s (Icc t₀ T))
  have hwithin : HasDerivWithinAt (fun r ↦ K t r) (partialS t₀ T K t s) (Icc t₀ T) s := by
    simpa [partialS, Function.comp_def] using
      hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt s hline fun r hr ↦ ⟨ht, hr⟩
  exact hwithin.hasDerivAt (Icc_mem_nhds hs.1 hs.2)

private lemma contDiffOn_partialS {t₀ T : ℝ} (ht₀T : t₀ < T) {K : ℝ → ℝ → ℝ} {n : ℕ}
    (hK : ContDiffOn ℝ (n + 1 : ℕ) K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) :
    ContDiffOn ℝ n (partialS t₀ T K).uncurry (Icc t₀ T ×ˢ Icc t₀ T) :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff).comp_contDiffOn
    (hK.fderivWithin ((uniqueDiffOn_Icc ht₀T).prod (uniqueDiffOn_Icc ht₀T)) (by simp))

/-- **$C^2$ midpoint-linear quadrature truncation bound.** When `K` is `C^2` on `[t₀, T]^2` and
`g` is `C^2` on `[t₀, T]`, the composite midpoint rule applied to the piecewise-linear interpolant
of `g` approximates `∫_{t₀}^{τ_i} K(τ_i, s) g(s) ds` with uniform error `O(h^2)` across all
mesh nodes `i` and steps `0 < h`. -/
theorem exists_quadrature_truncation_le_sq {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    {K : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 K.uncurry
      (Icc (tGrid 0) (tGrid (Fin.last m)) ×ˢ Icc (tGrid 0) (tGrid (Fin.last m))))
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (tGrid 0) (tGrid (Fin.last m)))) :
    ∃ C_q ≥ 0, ∀ {h : ℝ}, 0 < h → ∀ i : Fin (totalPanels tGrid h + 1),
      |(∫ s in (tGrid 0)..(meshNode tGrid h i), K (meshNode tGrid h i) s * g s) -
          (1 / 2) * ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
            (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc) *
              K (meshNode tGrid h i)
                ((meshNode tGrid h p.castSucc + meshNode tGrid h p.succ) / 2) *
              (g (meshNode tGrid h p.castSucc) + g (meshNode tGrid h p.succ))| ≤
        C_q * h ^ 2 := by
  let t₀ := tGrid 0; let T := tGrid (Fin.last m)
  have ht₀T_lt : t₀ < T := htGrid (by change 0 < m; exact hm)
  have ht₀T : t₀ ≤ T := ht₀T_lt.le
  have hud : UniqueDiffOn ℝ (Icc t₀ T) := uniqueDiffOn_Icc ht₀T_lt
  have hK1 : ContDiffOn ℝ 1 K.uncurry (Icc t₀ T ×ˢ Icc t₀ T) := hK.of_le (by norm_num)
  have hPs1 : ContDiffOn ℝ 1 (partialS t₀ T K).uncurry (Icc t₀ T ×ˢ Icc t₀ T) :=
    contDiffOn_partialS (n := 1) ht₀T_lt hK
  have hPss0 : ContinuousOn (partialSS t₀ T K).uncurry (Icc t₀ T ×ˢ Icc t₀ T) := by
    change ContinuousOn (partialS t₀ T (partialS t₀ T K)).uncurry (Icc t₀ T ×ˢ Icc t₀ T)
    exact (contDiffOn_partialS (n := 0) ht₀T_lt hPs1).continuousOn
  obtain ⟨M_K0, hMK0⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨M_K1, hMK1⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hPs1.continuousOn
  obtain ⟨M_K2, hMK2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hPss0
  have h00 : (t₀, t₀) ∈ Icc t₀ T ×ˢ Icc t₀ T := ⟨left_mem_Icc.mpr ht₀T, left_mem_Icc.mpr ht₀T⟩
  have hM_K0 : 0 ≤ M_K0 := (norm_nonneg _).trans (hMK0 (t₀, t₀) h00)
  have hM_K1 : 0 ≤ M_K1 := (norm_nonneg _).trans (hMK1 (t₀, t₀) h00)
  have hM_K2 : 0 ≤ M_K2 := (norm_nonneg _).trans (hMK2 (t₀, t₀) h00)
  obtain ⟨M_g0, hMg0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨M_g1, hMg1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hud)
  obtain ⟨M_g2, hMg2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn_iteratedDerivWithin (m := 2) le_rfl hud)
  have hM_g0 : 0 ≤ M_g0 := (norm_nonneg _).trans (hMg0 t₀ (left_mem_Icc.mpr ht₀T))
  have hM_g1 : 0 ≤ M_g1 := (norm_nonneg _).trans (hMg1 t₀ (left_mem_Icc.mpr ht₀T))
  have hM_g2 : 0 ≤ M_g2 := (norm_nonneg _).trans (hMg2 t₀ (left_mem_Icc.mpr ht₀T))
  have hg_ioo : ContDiffOn ℝ 2 g (Ioo t₀ T) := hg.mono Ioo_subset_Icc_self
  have hgd : DifferentiableOn ℝ g (Ioo t₀ T) := by
    simpa [iteratedDerivWithin_zero] using
      hg_ioo.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) isOpen_Ioo.uniqueDiffOn
  have hgd2 : DifferentiableOn ℝ (deriv g) (Ioo t₀ T) :=
    (hg_ioo.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
      isOpen_Ioo.uniqueDiffOn).congr fun x hx ↦ by
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx, iteratedDeriv_one]
  have hg1_ub : ∀ s ∈ Ioo t₀ T, |deriv g s| ≤ M_g1 := fun s hs ↦ by
    rw [← congrFun (iteratedDeriv_one (f := g)) s, ← iteratedDerivWithin_eq_iteratedDeriv hud
      ((hg.contDiffAt (Icc_mem_nhds hs.1 hs.2)).of_le (by norm_num)) (Ioo_subset_Icc_self hs)]
    simpa [Real.norm_eq_abs] using hMg1 s (Ioo_subset_Icc_self hs)
  have hg2_ub : ∀ s ∈ Ioo t₀ T, |iteratedDeriv 2 g s| ≤ M_g2 := fun s hs ↦ by
    rw [← iteratedDerivWithin_eq_iteratedDeriv hud
      (hg.contDiffAt (Icc_mem_nhds hs.1 hs.2)) (Ioo_subset_Icc_self hs)]
    simpa [Real.norm_eq_abs] using hMg2 s (Ioo_subset_Icc_self hs)
  let M_prod : ℝ := M_K2 * M_g0 + 2 * M_K1 * M_g1 + M_K0 * M_g2
  let C_q : ℝ := (T - t₀) * (M_prod / 24 + M_K0 * M_g2 / 8)
  refine ⟨C_q, mul_nonneg (sub_nonneg.mpr ht₀T) (by positivity), fun {h} hh i ↦ ?_⟩
  let τ := meshNode tGrid h
  have hτi_mem : τ i ∈ Icc t₀ T := meshNode_mem_Icc htGrid h i
  have hK_slice : ContinuousOn (fun s ↦ K (τ i) s) (Icc t₀ T) :=
    hK.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hτi_mem, hs⟩
  have hsplit := integral_meshNode_eq_sum_panels htGrid h (hK_slice.mul hg.continuousOn) i
  dsimp only [Pi.mul_apply] at hsplit
  have hpanel_err : ∀ p : Fin (totalPanels tGrid h),
      |(∫ s in (τ p.castSucc)..(τ p.succ), K (τ i) s * g s) -
          (1 / 2) * (τ p.succ - τ p.castSucc) * K (τ i) ((τ p.castSucc + τ p.succ) / 2) *
            (g (τ p.castSucc) + g (τ p.succ))| ≤
        (M_prod / 24 + M_K0 * M_g2 / 8) * (τ p.succ - τ p.castSucc) * h ^ 2 := by
    intro p
    let c := τ p.castSucc; let d := τ p.succ; let mp := (c + d) / 2
    have hcd : c < d := strictMono_meshNode htGrid h p.castSucc_lt_succ
    have hdc_pos : 0 < d - c := sub_pos.mpr hcd
    have hc_mem := meshNode_mem_Icc htGrid h p.castSucc
    have hd_mem := meshNode_mem_Icc htGrid h p.succ
    have hm_mem : mp ∈ Icc t₀ T := by
      dsimp only [mp]; exact ⟨by linarith [hc_mem.1, hd_mem.1], by linarith [hc_mem.2, hd_mem.2]⟩
    have hsub_icc : Icc c d ⊆ Icc t₀ T := Icc_subset_Icc hc_mem.1 hd_mem.2
    have hsub_ioo : Ioo c d ⊆ Ioo t₀ T :=
      fun s hs ↦ ⟨hc_mem.1.trans_lt hs.1, hs.2.trans_le hd_mem.2⟩
    let psi : ℝ → ℝ := fun s ↦ K (τ i) s * g s
    let psi' : ℝ → ℝ := fun s ↦ partialS t₀ T K (τ i) s * g s + K (τ i) s * deriv g s
    let psi'' : ℝ → ℝ := fun s ↦ partialSS t₀ T K (τ i) s * g s +
      2 * partialS t₀ T K (τ i) s * deriv g s + K (τ i) s * iteratedDeriv 2 g s
    have hpsi_d1 : ∀ s ∈ Ioo c d, HasDerivAt psi (psi' s) s := fun s hs ↦
      (hasDerivAt_partialS_Ioo hK1 hτi_mem (hsub_ioo hs)).mul
        ((hgd.differentiableAt (Ioo_mem_nhds (hsub_ioo hs).1 (hsub_ioo hs).2)).hasDerivAt)
    have hpsi_d2 : ∀ s ∈ Ioo c d, HasDerivAt psi' (psi'' s) s := fun s hs ↦ by
      have hs_ioo := hsub_ioo hs
      have hdd : deriv (deriv g) s = iteratedDeriv 2 g s := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      have hdg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g s) s := by
        rw [← hdd]; exact (hgd2.differentiableAt (Ioo_mem_nhds hs_ioo.1 hs_ioo.2)).hasDerivAt
      convert ((hasDerivAt_partialS_Ioo hPs1 hτi_mem hs_ioo).mul
        ((hgd.differentiableAt (Ioo_mem_nhds hs_ioo.1 hs_ioo.2)).hasDerivAt)).add
        ((hasDerivAt_partialS_Ioo hK1 hτi_mem hs_ioo).mul hdg2) using 1
      dsimp only [psi'', partialSS, partialS]; ring
    have hpsi_bdd : ∀ s ∈ Ioo c d, |psi'' s| ≤ M_prod := fun s hs ↦ by
      have hs_ioo := hsub_ioo hs; have hs_icc := Ioo_subset_Icc_self hs_ioo
      have htri : |psi'' s| ≤ |partialSS t₀ T K (τ i) s * g s| +
          |2 * partialS t₀ T K (τ i) s * deriv g s| + |K (τ i) s * iteratedDeriv 2 g s| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      refine htri.trans ?_
      simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact add_le_add (add_le_add
        (mul_le_mul (by simpa [Real.norm_eq_abs] using hMK2 (τ i, s) ⟨hτi_mem, hs_icc⟩)
          (by simpa [Real.norm_eq_abs] using hMg0 s hs_icc) (abs_nonneg _) hM_K2)
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hMK1 (τ i, s) ⟨hτi_mem, hs_icc⟩) two_pos.le)
          (hg1_ub s hs_ioo) (abs_nonneg _) (by positivity)))
        (mul_le_mul (by simpa [Real.norm_eq_abs] using hMK0 (τ i, s) ⟨hτi_mem, hs_icc⟩)
          (hg2_ub s hs_ioo) (abs_nonneg _) hM_K0)
    have hquad := Quadrature.abs_integral_sub_midpoint_le_of_hasDerivAt_second hcd.le
      ((hK_slice.mul hg.continuousOn).mono hsub_icc) hpsi_d1 hpsi_d2 hpsi_bdd
    have hline_mid : AffineMap.lineMap (g c) (g d) ((mp - c) / (d - c)) = (g c + g d) / 2 := by
      have hrat : (mp - c) / (d - c) = 1 / 2 := by
        dsimp only [mp]; field_simp [hdc_pos.ne']; ring
      rw [hrat, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; ring
    have hline_err : |g mp - (g c + g d) / 2| ≤ (d - c) ^ 2 / 8 * M_g2 :=
      hline_mid ▸ FiniteElement.abs_sub_lineMap_le_of_iteratedDeriv_two hcd hM_g2
        (hg.continuousOn.mono hsub_icc) (hgd.mono hsub_ioo) (hgd2.mono hsub_ioo)
        (fun s hs ↦ hg2_ub s (hsub_ioo hs)) (by dsimp only [mp]; constructor <;> linarith [hcd])
    have hsq_le : (d - c) ^ 2 ≤ h ^ 2 :=
      pow_le_pow_left₀ hdc_pos.le (meshNode_succ_sub_castSucc_le tGrid hh p) 2
    have hpiece1 : |(∫ s in c..d, psi s) - (d - c) * psi mp| ≤ (M_prod / 24) * (d - c) * h ^ 2 :=
      calc |(∫ s in c..d, psi s) - (d - c) * psi mp| ≤ M_prod * (d - c) ^ 3 / 24 := hquad
        _ = (M_prod / 24) * (d - c) * (d - c) ^ 2 := by ring
        _ ≤ (M_prod / 24) * (d - c) * h ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (by positivity) hdc_pos.le)
    have hpiece2 : |(d - c) * K (τ i) mp * (g mp - (g c + g d) / 2)| ≤
        (M_K0 * M_g2 / 8) * (d - c) * h ^ 2 := by
      have hKm : |K (τ i) mp| ≤ M_K0 := by
        simpa [Real.norm_eq_abs] using hMK0 (τ i, mp) ⟨hτi_mem, hm_mem⟩
      rw [abs_mul, abs_mul, abs_of_pos hdc_pos]
      calc (d - c) * |K (τ i) mp| * |g mp - (g c + g d) / 2|
          ≤ (d - c) * M_K0 * ((d - c) ^ 2 / 8 * M_g2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hKm hdc_pos.le)
              hline_err (abs_nonneg _) (mul_nonneg hdc_pos.le hM_K0)
        _ ≤ (M_K0 * M_g2 / 8) * (d - c) * h ^ 2 := by
            rw [show (d - c) * M_K0 * ((d - c) ^ 2 / 8 * M_g2) =
              (M_K0 * M_g2 / 8) * (d - c) * (d - c) ^ 2 by ring]
            gcongr
    rw [show (∫ s in c..d, K (τ i) s * g s) - (1 / 2) * (d - c) * K (τ i) mp * (g c + g d) =
        ((∫ s in c..d, psi s) - (d - c) * psi mp) +
          (d - c) * K (τ i) mp * (g mp - (g c + g d) / 2) by dsimp only [psi]; ring]
    exact ((abs_add_le _ _).trans (add_le_add hpiece1 hpiece2)).trans_eq (by ring)
  rw [hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
          ((∫ s in (τ p.castSucc)..(τ p.succ), K (τ i) s * g s) -
            (1 / 2) * ((τ p.succ - τ p.castSucc) * K (τ i) ((τ p.castSucc + τ p.succ) / 2) *
              (g (τ p.castSucc) + g (τ p.succ))))|
      ≤ (M_prod / 24 + M_K0 * M_g2 / 8) * h ^ 2 *
          ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1, (τ p.succ - τ p.castSucc) := by
        rw [Finset.mul_sum]
        exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun p _ ↦ by ring_nf)).trans
          (Finset.sum_le_sum fun p _ ↦ (hpanel_err p).trans_eq (by ring))
    _ ≤ C_q * h ^ 2 := by
        dsimp only [C_q]
        exact (mul_le_mul_of_nonneg_left (sum_panel_lengths_le htGrid h i)
          (by positivity)).trans_eq (by ring)

/-- **Main Theorem: quadratic $\mathcal{O}(h^2) = \mathcal{O}(N_h^{-2})$ convergence of the
midpoint collocation method.** When `a₀, a j, K, f` are $C^2$ with `a₀`
nonvanishing on `[t₀, T]` and `(normalizedLoadMatrix t₀ (interiorLoadNodes tGrid) a₀ a K lam).det
≠ 0`, the LVIE admits a unique continuous (automatically $C^2$) solution `x`, and there exist
constants `h₀ > 0`, `C₁ ≥ 0`, `C₂ ≥ 0` such that for all `0 < h ≤ h₀`:
1. `(collocationMatrix tGrid h a₀ a K lam).det ≠ 0`,
2. `‖collocationApprox hm htGrid hh a₀ a K f lam - x‖ ≤ C₁ * h ^ 2`, and
3. `‖collocationApprox hm htGrid hh a₀ a K f lam - x‖ ≤ C₂ / (totalPanels tGrid h : ℝ) ^ 2`. -/
theorem exists_pos_collocationApprox_error_le_sq {m : ℕ} (hm : 0 < m)
    {tGrid : Fin (m + 1) → ℝ} (htGrid : StrictMono tGrid)
    {a₀ : ℝ → ℝ} (ha₀ : ContDiffOn ℝ 2 a₀ (Icc (tGrid 0) (tGrid (Fin.last m))))
    (ha₀_ne : ∀ t ∈ Icc (tGrid 0) (tGrid (Fin.last m)), a₀ t ≠ 0)
    {a : Fin (m - 1) → ℝ → ℝ}
    (ha : ∀ j, ContDiffOn ℝ 2 (a j) (Icc (tGrid 0) (tGrid (Fin.last m))))
    {K : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 K.uncurry
      (Icc (tGrid 0) (tGrid (Fin.last m)) ×ˢ Icc (tGrid 0) (tGrid (Fin.last m))))
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc (tGrid 0) (tGrid (Fin.last m))))
    (lam : ℝ)
    (hdet : (normalizedLoadMatrix (tGrid 0) (interiorLoadNodes tGrid) a₀ a K lam).det ≠ 0) :
    ∃ (x : C(Icc (tGrid 0) (tGrid (Fin.last m)), ℝ)) (h₀ C₁ C₂ : ℝ),
      IsLVIESolution (htGrid (by change 0 < m; exact hm)).le
        (interiorLoadNodes tGrid) a₀ a K f lam x ∧
      (∀ y, IsLVIESolution (htGrid (by change 0 < m; exact hm)).le
        (interiorLoadNodes tGrid) a₀ a K f lam y → y = x) ∧
      0 < h₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {h : ℝ} (hh : 0 < h), h ≤ h₀ →
        (collocationMatrix tGrid h a₀ a K lam).det ≠ 0 ∧
        ‖collocationApprox hm htGrid hh a₀ a K f lam - x‖ ≤ C₁ * h ^ 2 ∧
        ‖collocationApprox hm htGrid hh a₀ a K f lam - x‖ ≤
          C₂ / (totalPanels tGrid h : ℝ) ^ 2 := by
  let t₀ := tGrid 0; let T := tGrid (Fin.last m)
  have ht₀T_lt : t₀ < T := htGrid (by change 0 < m; exact hm)
  have ht₀T : t₀ ≤ T := ht₀T_lt.le
  obtain ⟨x, hx_sol, hx_uniq⟩ := existsUnique_isLVIESolution_of_det_ne_zero ht₀T
    (interiorLoadNodes_mem_Icc htGrid) ha₀.continuousOn ha₀_ne
    (fun j ↦ (ha j).continuousOn) hK.continuousOn hf.continuousOn hdet
  obtain ⟨h₀, hh₀, C_stab, hC_stab, hstab⟩ :=
    exists_pos_collocationMatrix_uniform_stability hm htGrid ha₀.continuousOn ha₀_ne
      (fun j ↦ (ha j).continuousOn) hK.continuousOn lam hdet
  have hx_C2 : ContDiffOn ℝ 2 (IccExtend ht₀T x) (Icc t₀ T) :=
    contDiffOn_two_iccExtend_of_isLVIESolution ht₀T_lt (interiorLoadNodes tGrid)
      ha₀ ha₀_ne ha hK hf lam hx_sol
  obtain ⟨C_q, hC_q, hquad_trunc⟩ := exists_quadrature_truncation_le_sq hm htGrid hK hx_C2
  obtain ⟨M₂, hM₂, hinterp_sq⟩ := exists_norm_piecewiseLinearApprox_sub_le_sq hm htGrid hx_C2
  let C₁ : ℝ := C_stab * |lam| * C_q + M₂ / 8
  have hC₁ : 0 ≤ C₁ := by positivity
  let C₂ : ℝ := C₁ * ((T - t₀) + (m : ℝ) * h₀) ^ 2
  refine ⟨x, h₀, C₁, C₂, hx_sol, fun y hy ↦ hx_uniq y hy, hh₀, hC₁, by positivity,
    fun {h} hh hle ↦ ?_⟩
  obtain ⟨hdet_h, hstab_h⟩ := hstab hh hle
  have hres : ∀ i : Fin (totalPanels tGrid h + 1),
      |(collocationMatrix tGrid h a₀ a K lam *ᵥ
          (fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩)) i -
        f (meshNode tGrid h i)| ≤ |lam| * C_q * h ^ 2 := fun i ↦ by
    rw [collocationMatrix_mulVec_xVec_sub_f hm htGrid h hx_sol i]
    have hquad_eq :
        (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1, quadWeight tGrid h K lam i p *
            (x ⟨meshNode tGrid h p.castSucc, meshNode_mem_Icc htGrid h p.castSucc⟩ +
              x ⟨meshNode tGrid h p.succ, meshNode_mem_Icc htGrid h p.succ⟩)) =
          lam * ((1 / 2) * ∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
            (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc) *
              K (meshNode tGrid h i)
                ((meshNode tGrid h p.castSucc + meshNode tGrid h p.succ) / 2) *
              (IccExtend ht₀T x (meshNode tGrid h p.castSucc) +
                IccExtend ht₀T x (meshNode tGrid h p.succ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [IccExtend_of_mem ht₀T x (meshNode_mem_Icc htGrid h p.castSucc),
        IccExtend_of_mem ht₀T x (meshNode_mem_Icc htGrid h p.succ), quadWeight_def]; ring
    rw [hquad_eq, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hquad_trunc hh i) (abs_nonneg lam)).trans_eq (by ring)
  have hinterp : ‖piecewiseLinearApprox hm htGrid hh
      (fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩) - x‖ ≤ M₂ / 8 * h ^ 2 := by
    have h_eq : piecewiseLinearApprox hm htGrid hh
          (fun q ↦ x ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩) - x =
        piecewiseLinearApprox hm htGrid hh (fun q ↦ IccExtend ht₀T x (meshNode tGrid h q)) -
          restrictIcc hx_C2.continuousOn := by
      rw [restrictIcc_iccExtend ht₀T x]; congr 2; ext q
      rw [IccExtend_of_mem ht₀T x (meshNode_mem_Icc htGrid h q)]
    rw [h_eq]; exact hinterp_sq hh
  have hh_sq_bound : ‖collocationApprox hm htGrid hh a₀ a K f lam - x‖ ≤ C₁ * h ^ 2 :=
    (collocationApprox_sub_le_of_bounds hm htGrid hh hC_stab.le (by positivity)
      hdet_h hstab_h hres hinterp).trans_eq (by dsimp only [C₁]; ring)
  have hh_N_le : h ≤ ((T - t₀) + (m : ℝ) * h₀) / (totalPanels tGrid h : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (totalPanels_le_div_add htGrid hh) hh.le
    rw [add_mul, div_mul_cancel₀ _ hh.ne'] at h1
    rw [le_div_iff₀ (Nat.cast_pos.mpr (totalPanels_pos hm tGrid h))]
    linarith [mul_comm h (totalPanels tGrid h : ℝ),
      show (totalPanels tGrid h : ℝ) * h ≤ (T - t₀) + (m : ℝ) * h₀ from h1.trans (by gcongr)]
  have hsq : h ^ 2 ≤ ((T - t₀) + (m : ℝ) * h₀) ^ 2 / (totalPanels tGrid h : ℝ) ^ 2 := by
    simpa [div_pow] using pow_le_pow_left₀ hh.le hh_N_le 2
  exact ⟨hdet_h, hh_sq_bound,
    (hh_sq_bound.trans (mul_le_mul_of_nonneg_left hsq hC₁)).trans_eq (by dsimp only [C₂]; ring)⟩

end Papers.arxiv_2503_21452
