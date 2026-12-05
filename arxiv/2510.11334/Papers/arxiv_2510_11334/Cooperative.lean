module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "Exponential convergence of multiagent systems with lack of connection",
   arXiv:2510.11334, https://arxiv.org/abs/2510.11334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2510_11334.Barrier
public import Papers.arxiv_2510_11334.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2510_11334.WellPosedness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Cooperative Support Contractivity, Linearization, Projection Reduction, and Opinion Formation

This module formalizes Section 2 of Fabio Ancona, Mohamed Bentaibi, and Francesco Rossi,
*Exponential convergence of multiagent systems with lack of connection* (`arXiv:2510.11334v1`),
under standard Lean axioms: convex support contractivity and one-dimensional extremal
monotonicity, persistence of strict non-extremality under constant extrema, trajectory-dependent
linearization and inner-product projection/rescaling to one-dimensional unit-bounded linear systems
with $(T, \mu)$-connectivity graph containment, symmetric mean conservation and exponential $L^2$
consensus, and Motsch–Tadmor mean-conservation breaking on non-collinear states.

## Main declarations

* `scalarMax`, `scalarMin`, `scalarMax_sub_scalarMin_eq_stateDiam`,
  `IsFirstOrderSol.antitoneOn_scalarMax`, `IsFirstOrderSol.monotoneOn_scalarMin`,
  `IsFirstOrderSol.stateDiam_antitone`: 1D extrema, diameter identity, and monotonicity.
* `maxIndexSet`, `minIndexSet`, `IsFirstOrderSol.maxIndexSet_subset_of_scalarMax_eq_const`,
  `IsFirstOrderSol.not_mem_maxIndexSet_add`,
  `IsFirstOrderSol.minIndexSet_subset_of_scalarMin_eq_const`,
  `IsFirstOrderSol.not_mem_minIndexSet_add`: extremal index sets and persistence of strict
  non-extremality via integrating-factor Grönwall bounds.
* `linearizedWeights`, `IsFirstOrderSol.isLinearSol_linearizedWeights`,
  `IsFirstOrderSol.connGraph_le_linearizedWeights`, `exists_linearWeights_of_isFirstOrderSol`:
  trajectory-dependent linearization and $(T, \underline{m}\mu)$-connectivity graph containment.
* `projectedRescaledTraj`, `rescaledWeights`, `projectedTraj`,
  `IsLinearSol.isLinear1DSol_projectedRescaledTraj`,
  `IsLinearSol.eqOn_projectedRescaledTraj_of_isLinear1DSol`,
  `IsLinearSol.isScalarUnitLinearSol_projectedRescaledTraj`, `connGraph_le_rescaledWeights`:
  projection and rescaling to unique 1D linear solutions and $(T, \mu / \overline{m})$-graph
  containment.
* `empiricalMean`, `empiricalMean_eq_init_of_symmetric`,
  `tendsto_empiricalMean_of_reachesConsensus_of_symmetric`,
  `norm_sub_empiricalMean_le_mul_exp_of_symmetric`,
  `exists_noncollinear_motschTadmor_breaks_mean`: symmetric mean conservation, exponential $L^2$
  convergence to the initial mean, and Motsch–Tadmor symmetry breaking on non-collinear states.

## Source correspondence

* `PE1st2ndArxiv.tex` (`arXiv:2510.11334v1`):
  * Section 2.1, Proposition 4 (`\label{p-contractive}`): `IsFirstOrderSol.antitoneOn_supportHull`,
    `scalarMax`, `scalarMin`, `scalarMax_sub_scalarMin_eq_stateDiam`,
    `IsFirstOrderSol.antitoneOn_scalarMax`, `IsFirstOrderSol.monotoneOn_scalarMin`,
    `IsFirstOrderSol.stateDiam_antitone`, `IsFirstOrderSol.antitoneOn_stateDiam`.
  * Section 2.1, Lemma 5 (`\label{L:belowmaximumpreserved}`): `maxIndexSet`, `minIndexSet`,
    `IsFirstOrderSol.maxIndexSet_subset_of_scalarMax_eq_const`,
    `IsFirstOrderSol.not_mem_maxIndexSet_add`,
    `IsFirstOrderSol.minIndexSet_subset_of_scalarMin_eq_const`,
    `IsFirstOrderSol.not_mem_minIndexSet_add`.
  * Section 2.2, Proposition 6 (`\label{p:non-lin}`): `linearizedWeights`,
    `IsFirstOrderSol.aestronglyMeasurable_linearizedWeights`,
    `IsFirstOrderSol.linearizedWeights_mem_Icc`, `IsFirstOrderSol.integrableOn_linearizedWeights`,
    `IsFirstOrderSol.isLinearSol_linearizedWeights`,
    `IsFirstOrderSol.connGraph_le_linearizedWeights`, `exists_linearWeights_of_isFirstOrderSol`.
  * Section 2.2, Proposition 7 (`\label{p-multid}`): `projectedRescaledTraj`, `rescaledWeights`,
    `projectedTraj`, `IsLinearSol.isLinear1DSol_projectedRescaledTraj`,
    `IsLinearSol.eqOn_projectedRescaledTraj_of_isLinear1DSol`,
    `IsLinearSol.isScalarUnitLinearSol_projectedRescaledTraj`, `connGraph_le_rescaledWeights`.
  * Section 2.3 (`\label{s-models}`): `empiricalMean`, `empiricalMean_eq_init_of_symmetric`,
    `tendsto_empiricalMean_of_reachesConsensus_of_symmetric`,
    `norm_sub_empiricalMean_le_mul_exp_of_symmetric`,
    `exists_noncollinear_motschTadmor_breaks_mean`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_11334

section Helpers

private lemma coop_tendsto_finset_sum {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {g : ι → ℝ → E} {v : ι → E} (hg : ∀ j ∈ s, Tendsto (g j) atTop (𝓝 (v j))) :
    Tendsto (fun t ↦ ∑ j ∈ s, g j t) atTop (𝓝 (∑ j ∈ s, v j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j₀ s hj₀ ih =>
    simp only [Finset.sum_insert hj₀]
    exact (hg j₀ (Finset.mem_insert_self j₀ s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma coop_euc_one_norm (z : Euc 1) : ‖z‖ = |z 0| := by
  rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

private lemma coop_euc_one_eq_single (z : Euc 1) : z = EuclideanSpace.single 0 (z 0) := by
  ext k; fin_cases k; simp

private lemma coop_mul_exp_neg_integral_le_of_ae_deriv_ge {f ψ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hψ : IntegrableOn ψ (Icc a b))
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc a b),
      ∃ f', HasDerivAt f f' τ ∧ -ψ τ * f τ ≤ f') :
    f a * Real.exp (-∫ u in a..b, ψ u) ≤ f b := by
  have hψ_i : IntervalIntegrable ψ volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hψ
  let Ψ : ℝ → ℝ := fun τ ↦ ∫ u in a..τ, ψ u
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ a b :=
    hψ_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  let g : ℝ → ℝ := fun τ ↦ f τ * Real.exp (Ψ τ)
  have hg_ac : AbsolutelyContinuousOnInterval g a b :=
    hf.mul (hΨ_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hd_nonneg : ∀ᵐ τ ∂volume.restrict (Icc a b), 0 ≤ deriv g τ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv,
      hψ_i.ae_hasDerivAt_integral] with τ hdf hdΨ hτ
    obtain ⟨f', hf', hle⟩ := hdf hτ
    have hdΨ_τ : HasDerivAt Ψ (ψ τ) τ := hdΨ (uIcc_of_le hab ▸ hτ) a left_mem_uIcc
    have hdg : HasDerivAt g ((f' + ψ τ * f τ) * Real.exp (Ψ τ)) τ :=
      (hf'.mul hdΨ_τ.exp).congr_deriv (by ring)
    rw [hdg.deriv]
    exact mul_nonneg (by linarith) (Real.exp_nonneg _)
  have hint_nonneg : 0 ≤ g b - g a := by
    rw [← hg_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := a) (b := b)]
    exact intervalIntegral.integral_mono_ae_restrict hab
      intervalIntegrable_const hg_ac.intervalIntegrable_deriv hd_nonneg
  have hfa_le : f a ≤ f b * Real.exp (Ψ b) := by linarith [show g a = f a by simp [g, Ψ]]
  have hmul := mul_le_mul_of_nonneg_right hfa_le (Real.exp_nonneg (-Ψ b))
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul

private lemma coop_quasiMeasurePreserving_div_Ici {mBar : ℝ} (hm : 0 < mBar) :
    QuasiMeasurePreserving (fun t : ℝ ↦ t / mBar)
      (volume.restrict (Ici 0)) (volume.restrict (Ici 0)) := by
  have hm_div : Measurable (fun t : ℝ ↦ t / mBar) := measurable_id.div_const mBar
  refine ⟨hm_div.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hm_div hs, Measure.restrict_apply' measurableSet_Ici]
  rw [Measure.restrict_apply' measurableSet_Ici] at hs0
  have hpre : (fun t : ℝ ↦ t / mBar) ⁻¹' s ∩ Ici 0 =
      (fun t : ℝ ↦ t * mBar⁻¹) ⁻¹' (s ∩ Ici 0) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ici, div_eq_mul_inv]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, mul_nonneg h2 (inv_nonneg.mpr hm.le)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by
        have h3 := mul_nonneg h2 hm.le
        rwa [mul_assoc, inv_mul_cancel₀ hm.ne', mul_one] at h3⟩⟩
  rw [hpre, Real.volume_preimage_mul_right (inv_ne_zero hm.ne'), hs0, mul_zero]

end Helpers

/-! ### Support hull contractivity, one-dimensional extrema, and diameter monotonicity -/

section SupportAndExtrema

section MultiDim

variable {N d : ℕ} {lam : (Fin N → Euc d) → Fin N → ℝ}
  {phi : Fin N → Fin N → Euc d → Euc d → ℝ} {M : Fin N → Fin N → ℝ → ℝ}
  {x : ℝ → Fin N → Euc d}

/-- Antitonicity of the convex support hull `t ↦ supportHull (x t)` on $[0, +\infty)$ for
Carathéodory solutions of the first-order cooperative system. -/
theorem IsFirstOrderSol.antitoneOn_supportHull
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) :
    AntitoneOn (fun t ↦ supportHull (x t)) (Ici 0) :=
  fun _ ht _ _ hts ↦ hx.supportHull_subset hM hW ht hts

/-- Diameter monotonicity `stateDiam (x s) ≤ stateDiam (x t)` for $0 \le t \le s$ along any
Carathéodory solution of the first-order cooperative system. -/
theorem IsFirstOrderSol.stateDiam_antitone
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    stateDiam (x s) ≤ stateDiam (x t) :=
  stateDiam_le_of_supportHull_subset (hx.supportHull_subset hM hW ht hts)

/-- Antitonicity of `t ↦ stateDiam (x t)` on $[0, +\infty)$ for `IsFirstOrderSol`. -/
theorem IsFirstOrderSol.antitoneOn_stateDiam
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) :
    AntitoneOn (fun t ↦ stateDiam (x t)) (Ici 0) :=
  fun _ ht _ _ hts ↦ hx.stateDiam_antitone hM hW ht hts

/-- Support hull contractivity `supportHull (x s) ⊆ supportHull (x t)` for $d$-dimensional linear
cooperative solutions with nonnegative integrable weights on $[t, s]$. -/
theorem IsLinearSol.supportHull_subset (hx : IsLinearSol M x) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hM_int : ∀ i j, IntegrableOn (M i j) (Icc t s))
    (hM_nn : ∀ᵐ τ ∂volume.restrict (Icc t s), ∀ i j, 0 ≤ M i j τ) :
    supportHull (x s) ⊆ supportHull (x t) := by
  rw [isLinearSol_def] at hx
  let w (i j : Fin N) (τ : ℝ) : ℝ := (1 / (N : ℝ)) * M i j τ
  have hw_nn : ∀ᵐ τ ∂volume.restrict (Icc t s), ∀ i j, 0 ≤ w i j τ := by
    filter_upwards [hM_nn] with τ hτ i j; exact mul_nonneg (by positivity) (hτ i j)
  have hsub : Icc t s ⊆ Ici 0 := fun _ hτ ↦ ht.trans hτ.1
  have hderiv : ∀ᵐ τ ∂volume.restrict (Icc t s),
      ∀ i, HasDerivAt (fun r ↦ x r i) (∑ j : Fin N, w i j τ • (x τ j - x τ i)) τ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hx.2] with τ hτ i
    exact (hτ i).congr_deriv (by simp only [linearRHS_def, Finset.smul_sum, smul_smul, w])
  exact cooperative_supportHull_subset hts (hx.1 t s ht hts)
    (fun i j ↦ (hM_int i j).const_mul _) hw_nn hderiv

/-- Diameter monotonicity `stateDiam (x s) ≤ stateDiam (x t)` for `IsLinearSol` with nonnegative
integrable weights on $[t, s]$. -/
theorem IsLinearSol.stateDiam_antitone (hx : IsLinearSol M x) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hM_int : ∀ i j, IntegrableOn (M i j) (Icc t s))
    (hM_nn : ∀ᵐ τ ∂volume.restrict (Icc t s), ∀ i j, 0 ≤ M i j τ) :
    stateDiam (x s) ≤ stateDiam (x t) :=
  stateDiam_le_of_supportHull_subset (hx.supportHull_subset ht hts hM_int hM_nn)

end MultiDim

/-- Maximum scalar coordinate $x_+ := \max_{j} x_j$ of $x : \mathrm{Fin}\,N \to \mathbb{R}^1$ ($0$
when $N = 0$). -/
noncomputable def scalarMax {N : ℕ} (x : Fin N → Euc 1) : ℝ :=
  if h : Nonempty (Fin N) then Finset.univ.sup' (@Finset.univ_nonempty _ _ h) (fun j ↦ x j 0) else 0

/-- Definitional unfolding of `scalarMax`. -/
theorem scalarMax_def {N : ℕ} (x : Fin N → Euc 1) :
    scalarMax x = if h : Nonempty (Fin N) then
      Finset.univ.sup' (@Finset.univ_nonempty _ _ h) (fun j ↦ x j 0) else 0 := rfl

/-- Minimum scalar coordinate $x_- := \min_{j} x_j$ of $x : \mathrm{Fin}\,N \to \mathbb{R}^1$ ($0$
when $N = 0$). -/
noncomputable def scalarMin {N : ℕ} (x : Fin N → Euc 1) : ℝ :=
  if h : Nonempty (Fin N) then Finset.univ.inf' (@Finset.univ_nonempty _ _ h) (fun j ↦ x j 0) else 0

/-- Definitional unfolding of `scalarMin`. -/
theorem scalarMin_def {N : ℕ} (x : Fin N → Euc 1) :
    scalarMin x = if h : Nonempty (Fin N) then
      Finset.univ.inf' (@Finset.univ_nonempty _ _ h) (fun j ↦ x j 0) else 0 := rfl

/-- Pointwise upper bound $x_j \le x_+$ for every agent $j$. -/
theorem le_scalarMax {N : ℕ} (x : Fin N → Euc 1) (j : Fin N) : x j 0 ≤ scalarMax x := by
  rw [scalarMax_def]; split_ifs with h
  · exact Finset.le_sup' (f := fun k : Fin N ↦ x k 0) (Finset.mem_univ j)
  · exact (h ⟨j⟩).elim

/-- Pointwise lower bound $x_- \le x_j$ for every agent $j$. -/
theorem scalarMin_le {N : ℕ} (x : Fin N → Euc 1) (j : Fin N) : scalarMin x ≤ x j 0 := by
  rw [scalarMin_def]; split_ifs with h
  · exact Finset.inf'_le (f := fun k : Fin N ↦ x k 0) (Finset.mem_univ j)
  · exact (h ⟨j⟩).elim

/-- Ordering $x_- \le x_+$ between scalar minimum and maximum. -/
theorem scalarMin_le_scalarMax {N : ℕ} (x : Fin N → Euc 1) : scalarMin x ≤ scalarMax x := by
  by_cases h : Nonempty (Fin N)
  · obtain ⟨j⟩ := h; exact (scalarMin_le x j).trans (le_scalarMax x j)
  · rw [scalarMin_def, scalarMax_def, dite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      dite_eq_right_iff.mpr fun hc ↦ (h hc).elim]

/-- Upper-bound characterization of `scalarMax` when $N \ge 1$. -/
theorem scalarMax_le_iff {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Euc 1) (c : ℝ) :
    scalarMax x ≤ c ↔ ∀ j : Fin N, x j 0 ≤ c := by
  rw [scalarMax_def]; split_ifs with h; · simp [Finset.sup'_le_iff]
  exact (h ⟨⟨0, hN⟩⟩).elim

/-- Lower-bound characterization of `scalarMin` when $N \ge 1$. -/
theorem le_scalarMin_iff {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Euc 1) (c : ℝ) :
    c ≤ scalarMin x ↔ ∀ j : Fin N, c ≤ x j 0 := by
  rw [scalarMin_def]; split_ifs with h; · simp [Finset.le_inf'_iff]
  exact (h ⟨⟨0, hN⟩⟩).elim

/-- Attainment of `scalarMax x` by some agent when $N \ge 1$. -/
theorem exists_eq_scalarMax {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Euc 1) :
    ∃ j : Fin N, x j 0 = scalarMax x := by
  rw [scalarMax_def]; split_ifs with h
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (@Finset.univ_nonempty _ _ h) (fun k ↦ x k 0)
    exact ⟨j, hj.symm⟩
  · exact (h ⟨⟨0, hN⟩⟩).elim

/-- Attainment of `scalarMin x` by some agent when $N \ge 1$. -/
theorem exists_eq_scalarMin {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Euc 1) :
    ∃ j : Fin N, x j 0 = scalarMin x := by
  rw [scalarMin_def]; split_ifs with h
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (@Finset.univ_nonempty _ _ h) (fun k ↦ x k 0)
    exact ⟨j, hj.symm⟩
  · exact (h ⟨⟨0, hN⟩⟩).elim

/-- In dimension $d = 1$, $x_+ - x_-$ coincides with `stateDiam x`. -/
theorem scalarMax_sub_scalarMin_eq_stateDiam {N : ℕ} (x : Fin N → Euc 1) :
    scalarMax x - scalarMin x = stateDiam x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [scalarMax_def, scalarMin_def, stateDiam_def]
    simp [show ¬Nonempty (Fin 0) from fun ⟨i⟩ ↦ i.elim0]
  · apply le_antisymm
    · obtain ⟨iMax, hiMax⟩ := exists_eq_scalarMax hN x
      obtain ⟨iMin, hiMin⟩ := exists_eq_scalarMin hN x
      have hle := norm_sub_le_stateDiam x iMax iMin
      rwa [coop_euc_one_norm, PiLp.sub_apply, hiMax, hiMin,
        abs_of_nonneg (sub_nonneg.mpr (scalarMin_le_scalarMax x))] at hle
    · refine (stateDiam_le_iff hN x _).mpr fun i j ↦ ?_
      rw [coop_euc_one_norm, PiLp.sub_apply]
      exact abs_le.mpr ⟨by linarith [scalarMin_le x i, le_scalarMax x j],
        by linarith [le_scalarMax x i, scalarMin_le x j]⟩

/-- Interval characterization of `supportHull x` in dimension $d = 1$ ($N \ge 1$). -/
theorem mem_supportHull_dim_one_iff {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Euc 1) (z : Euc 1) :
    z ∈ supportHull x ↔ z 0 ∈ Icc (scalarMin x) (scalarMax x) := by
  constructor
  · intro hz
    have hS : Convex ℝ ((EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1)) ⁻¹'
        Icc (scalarMin x) (scalarMax x)) :=
      (convex_Icc (scalarMin x) (scalarMax x)).linear_preimage _
    exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact ⟨scalarMin_le x j, le_scalarMax x j⟩) hS hz
  · rintro ⟨hmin, hmax⟩
    obtain ⟨iMin, hiMin⟩ := exists_eq_scalarMin hN x
    obtain ⟨iMax, hiMax⟩ := exists_eq_scalarMax hN x
    rcases (scalarMin_le_scalarMax x).eq_or_lt with heq | hlt
    · have hzeq : z = x iMin := by
        rw [coop_euc_one_eq_single z, coop_euc_one_eq_single (x iMin)]
        exact congrArg (EuclideanSpace.single 0) (by linarith)
      rw [hzeq]; exact mem_supportHull_self x iMin
    · let θ : ℝ := (z 0 - scalarMin x) / (scalarMax x - scalarMin x)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hmin) (sub_nonneg.mpr hlt.le)
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr (by linarith))
      have hcomb0 : ((1 - θ) • x iMin + θ • x iMax) 0 = z 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hiMin, hiMax, θ]
        field_simp [(sub_pos.mpr hlt).ne']; ring
      have hcomb : (1 - θ) • x iMin + θ • x iMax = z := by
        rw [coop_euc_one_eq_single ((1 - θ) • x iMin + θ • x iMax), coop_euc_one_eq_single z,
          hcomb0]
      rw [← hcomb]
      exact (convex_supportHull x) (mem_supportHull_self x iMin) (mem_supportHull_self x iMax)
        hθ1 hθ0 (by ring)

/-- Inclusion of 1D support hulls implies ordering of `scalarMax` and `scalarMin`. -/
theorem scalarMax_and_scalarMin_of_supportHull_subset {N : ℕ} {x y : Fin N → Euc 1}
    (hsub : supportHull x ⊆ supportHull y) :
    scalarMax x ≤ scalarMax y ∧ scalarMin y ≤ scalarMin x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [scalarMax_def, scalarMin_def, show ¬Nonempty (Fin 0) from fun ⟨i⟩ ↦ i.elim0]
  · exact ⟨(scalarMax_le_iff hN x _).mpr fun j ↦
        ((mem_supportHull_dim_one_iff hN y (x j)).mp (hsub (mem_supportHull_self x j))).2,
      (le_scalarMin_iff hN x _).mpr fun j ↦
        ((mem_supportHull_dim_one_iff hN y (x j)).mp (hsub (mem_supportHull_self x j))).1⟩

section OneDimSol

variable {N : ℕ} {lam : (Fin N → Euc 1) → Fin N → ℝ}
  {phi : Fin N → Fin N → Euc 1 → Euc 1 → ℝ} {M : Fin N → Fin N → ℝ → ℝ}
  {x : ℝ → Fin N → Euc 1}

/-- Non-increasing property `scalarMax (x s) ≤ scalarMax (x t)` for $0 \le t \le s$. -/
theorem IsFirstOrderSol.scalarMax_antitone (hM : IsBoundedWeights M)
    (hW : IsNonlinearWeights lam phi) (hx : IsFirstOrderSol lam phi M x)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) : scalarMax (x s) ≤ scalarMax (x t) :=
  (scalarMax_and_scalarMin_of_supportHull_subset (hx.supportHull_subset hM hW ht hts)).1

/-- Antitonicity of `t ↦ scalarMax (x t)` on $[0, +\infty)$. -/
theorem IsFirstOrderSol.antitoneOn_scalarMax (hM : IsBoundedWeights M)
    (hW : IsNonlinearWeights lam phi) (hx : IsFirstOrderSol lam phi M x) :
    AntitoneOn (fun t ↦ scalarMax (x t)) (Ici 0) :=
  fun _ ht _ _ hts ↦ hx.scalarMax_antitone hM hW ht hts

/-- Non-decreasing property `scalarMin (x t) ≤ scalarMin (x s)` for $0 \le t \le s$. -/
theorem IsFirstOrderSol.scalarMin_monotone (hM : IsBoundedWeights M)
    (hW : IsNonlinearWeights lam phi) (hx : IsFirstOrderSol lam phi M x)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) : scalarMin (x t) ≤ scalarMin (x s) :=
  (scalarMax_and_scalarMin_of_supportHull_subset (hx.supportHull_subset hM hW ht hts)).2

/-- Monotonicity of `t ↦ scalarMin (x t)` on $[0, +\infty)$. -/
theorem IsFirstOrderSol.monotoneOn_scalarMin (hM : IsBoundedWeights M)
    (hW : IsNonlinearWeights lam phi) (hx : IsFirstOrderSol lam phi M x) :
    MonotoneOn (fun t ↦ scalarMin (x t)) (Ici 0) :=
  fun _ ht _ _ hts ↦ hx.scalarMin_monotone hM hW ht hts

end OneDimSol

/-- Antitonicity of `t ↦ Finset.univ.sup' hne (x t)` on $[0, +\infty)$ for `IsScalarUnitLinearSol`.
-/
theorem IsScalarUnitLinearSol.antitoneOn_sup {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} (hsol : IsScalarUnitLinearSol M x)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩) :
    AntitoneOn (fun t ↦ Finset.univ.sup' hne (x t)) (Ici 0) :=
  fun t ht s _ hts ↦ (Finset.sup'_le_iff hne (x s)).mpr fun i _ ↦
    scalar_interval_trapping_upper hN hsol ht
      (fun k ↦ Finset.le_sup' (x t) (Finset.mem_univ k)) hts i

/-- Monotonicity of `t ↦ Finset.univ.inf' hne (x t)` on $[0, +\infty)$ for `IsScalarUnitLinearSol`.
-/
theorem IsScalarUnitLinearSol.monotoneOn_inf {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} (hsol : IsScalarUnitLinearSol M x)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩) :
    MonotoneOn (fun t ↦ Finset.univ.inf' hne (x t)) (Ici 0) :=
  fun t ht s _ hts ↦ (Finset.le_inf'_iff hne (x s)).mpr fun i _ ↦
    scalar_interval_trapping_lower hN hsol ht
      (fun k ↦ Finset.inf'_le (x t) (Finset.mem_univ k)) hts i

end SupportAndExtrema

/-! ### Preservation of strict non-extremality under constant maximum or minimum -/

section ExtremalIndexSets

/-- Set $I^+(x) := \{i : x_i = x_+\}$ of agent indices realizing `scalarMax x`. -/
def maxIndexSet {N : ℕ} (x : Fin N → Euc 1) : Set (Fin N) := {i | x i 0 = scalarMax x}

/-- Definitional unfolding of `maxIndexSet`. -/
theorem maxIndexSet_def {N : ℕ} (x : Fin N → Euc 1) :
    maxIndexSet x = {i | x i 0 = scalarMax x} := rfl

@[simp, grind =]
theorem mem_maxIndexSet_iff {N : ℕ} (x : Fin N → Euc 1) (i : Fin N) :
    i ∈ maxIndexSet x ↔ x i 0 = scalarMax x := Iff.rfl

/-- Set $I^-(x) := \{i : x_i = x_-\}$ of agent indices realizing `scalarMin x`. -/
def minIndexSet {N : ℕ} (x : Fin N → Euc 1) : Set (Fin N) := {i | x i 0 = scalarMin x}

/-- Definitional unfolding of `minIndexSet`. -/
theorem minIndexSet_def {N : ℕ} (x : Fin N → Euc 1) :
    minIndexSet x = {i | x i 0 = scalarMin x} := rfl

@[simp, grind =]
theorem mem_minIndexSet_iff {N : ℕ} (x : Fin N → Euc 1) (i : Fin N) :
    i ∈ minIndexSet x ↔ x i 0 = scalarMin x := Iff.rfl

/-- Nonemptiness of `maxIndexSet x` when $N \ge 1$. -/
theorem maxIndexSet_nonempty {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Euc 1) :
    (maxIndexSet x).Nonempty := exists_eq_scalarMax hN x

/-- Nonemptiness of `minIndexSet x` when $N \ge 1$. -/
theorem minIndexSet_nonempty {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Euc 1) :
    (minIndexSet x).Nonempty := exists_eq_scalarMin hN x

section ConstExtrema

variable {N : ℕ} {lam : (Fin N → Euc 1) → Fin N → ℝ}
  {phi : Fin N → Fin N → Euc 1 → Euc 1 → ℝ} {M : Fin N → Fin N → ℝ → ℝ}
  {x : ℝ → Fin N → Euc 1}

private lemma coop_1d_coord_ac_and_psi_int
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (i : Fin N) :
    AbsolutelyContinuousOnInterval (fun τ ↦ x τ i 0) t s ∧
      IntegrableOn (fun τ ↦ (lam (x τ) i / (N : ℝ)) *
        ∑ j : Fin N, M i j τ * phi i j (x τ i) (x τ j)) (Icc t s) ∧
      ∀ᵐ τ ∂volume.restrict (Icc t s), 0 ≤ τ ∧
        HasDerivAt (fun r ↦ x r i 0) ((lam (x τ) i / (N : ℝ)) *
          ∑ j : Fin N, (M i j τ * phi i j (x τ i) (x τ j)) * (x τ j 0 - x τ i 0)) τ := by
  rw [isFirstOrderSol_def] at hx
  have hx_c (k : Fin N) : ContinuousOn (fun τ ↦ x τ k) (Icc t s) := by
    have h := (hx.1 t s ht hts k).continuousOn; rwa [uIcc_of_le hts] at h
  let L0 : StrongDual ℝ (Euc 1) := EuclideanSpace.proj 0
  refine ⟨L0.lipschitzWith.lipschitzOnWith.comp_absolutelyContinuousOnInterval
    (mapsTo_univ _ _) (hx.1 t s ht hts i), ?_, ?_⟩
  · have hlam_c : ContinuousOn (fun τ ↦ lam (x τ) i / (N : ℝ)) (Icc t s) :=
      ((hW.continuous_lam i).comp_continuousOn (continuousOn_pi.mpr hx_c)).div_const _
    have hsum_int : IntegrableOn
        (fun τ ↦ ∑ j : Fin N, M i j τ * phi i j (x τ i) (x τ j)) (Icc t s) :=
      integrableOn_sum Finset.univ fun j _ ↦ by
        have hphi_c : ContinuousOn (fun τ ↦ phi i j (x τ i) (x τ j)) (Icc t s) :=
          (hW.continuous_phi i j).comp_continuousOn ((hx_c i).prodMk (hx_c j))
        simpa only [smul_eq_mul] using integrableOn_smul_continuousOn
          (integrableOn_of_isBoundedWeights hM i j ht) hphi_c
    simpa only [mul_comm (lam _ i / (N : ℝ)), smul_eq_mul] using
      integrableOn_smul_continuousOn hsum_int hlam_c
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hτ ↦ ht.trans hτ.1) hx.2,
      ae_restrict_mem measurableSet_Icc] with τ hτ hτ_mem
    refine ⟨ht.trans hτ_mem.1, (L0.hasFDerivAt.comp_hasDerivAt τ (hτ i)).congr_deriv ?_⟩
    change L0 (firstOrderRHS lam phi M τ (x τ) i) = _
    rw [firstOrderRHS_def, map_smul, smul_eq_mul, map_sum]; rfl

/-- Quantitative integrating-factor Grönwall lower bound for `xPlusStar - x s i 0` when the
maximum coordinate `scalarMax (x τ) = xPlusStar` is constant on $[0, +\infty)$. -/
theorem IsFirstOrderSol.sub_coord_ge_mul_exp_of_scalarMax_eq_const {xPlusStar : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hmax : ∀ τ ≥ 0, scalarMax (x τ) = xPlusStar)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (i : Fin N) :
    let ψ : ℝ → ℝ := fun τ ↦
      (lam (x τ) i / (N : ℝ)) * ∑ j : Fin N, M i j τ * phi i j (x τ i) (x τ j)
    (xPlusStar - x t i 0) * Real.exp (-∫ u in t..s, ψ u) ≤ xPlusStar - x s i 0 := by
  intro ψ
  obtain ⟨hcoord_ac, hψ_int, hae⟩ := coop_1d_coord_ac_and_psi_int hM hW hx ht hts i
  have hf_ac : AbsolutelyContinuousOnInterval (fun τ ↦ xPlusStar - x τ i 0) t s :=
    ((LipschitzWith.const xPlusStar).lipschitzOnWith.absolutelyContinuousOnInterval).sub hcoord_ac
  refine coop_mul_exp_neg_integral_le_of_ae_deriv_ge hts hf_ac hψ_int ?_
  filter_upwards [hae] with τ ⟨hτ0, hd_coord⟩
  refine ⟨_, ((hasDerivAt_const τ xPlusStar).sub hd_coord).congr_deriv (zero_sub _), ?_⟩
  have hsum_le : ∑ j : Fin N, (M i j τ * phi i j (x τ i) (x τ j)) * (x τ j 0 - x τ i 0) ≤
      (∑ j : Fin N, M i j τ * phi i j (x τ i) (x τ j)) * (xPlusStar - x τ i 0) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [(le_scalarMax (x τ) j).trans_eq (hmax τ hτ0)])
      (mul_nonneg (hM.nonneg i j hτ0) (hW.2.2.2 i j (x τ i) (x τ j)).le)
  have hrhs_le := (mul_le_mul_of_nonneg_left hsum_le
    (div_nonneg (hW.2.1 i (x τ)).le (Nat.cast_nonneg N))).trans_eq
    (by dsimp only [ψ]; ring :
      (lam (x τ) i / (N : ℝ)) *
        ((∑ j : Fin N, M i j τ * phi i j (x τ i) (x τ j)) * (xPlusStar - x τ i 0)) =
      ψ τ * (xPlusStar - x τ i 0))
  linarith

/-- If `scalarMax (x τ) = xPlusStar` is constant on $[0, +\infty)$ and $x_i(t) < x_+^*$ at some
$t \ge 0$, then $x_i(s) < x_+^*$ for all $s \ge t$. -/
theorem IsFirstOrderSol.coord_lt_of_scalarMax_eq_const {xPlusStar : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hmax : ∀ τ ≥ 0, scalarMax (x τ) = xPlusStar)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) {i : Fin N} (hlt : x t i 0 < xPlusStar) :
    x s i 0 < xPlusStar := by
  have hge := hx.sub_coord_ge_mul_exp_of_scalarMax_eq_const hM hW hmax ht hts i
  linarith [mul_pos (sub_pos.mpr hlt) (Real.exp_pos (-∫ u in t..s,
    (lam (x u) i / (N : ℝ)) * ∑ j : Fin N, M i j u * phi i j (x u i) (x u j)))]

/-- If `scalarMax (x τ) = xPlusStar` is constant for all $\tau \ge 0$, then any agent
$i \notin I^+(x(t))$ at time $t \ge 0$ satisfies $i \notin I^+(x(t + h))$ for all $h > 0$. -/
theorem IsFirstOrderSol.not_mem_maxIndexSet_add {xPlusStar : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hmax : ∀ τ ≥ 0, scalarMax (x τ) = xPlusStar)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) {i : Fin N} (hi : i ∉ maxIndexSet (x t)) :
    i ∉ maxIndexSet (x (t + h)) := by
  rw [mem_maxIndexSet_iff, hmax t ht] at hi; rw [mem_maxIndexSet_iff, hmax (t + h) (by linarith)]
  exact (hx.coord_lt_of_scalarMax_eq_const hM hW hmax ht (by linarith)
    (((le_scalarMax (x t) i).trans_eq (hmax t ht)).lt_of_ne hi)).ne

/-- Non-increasing inclusion `maxIndexSet (x s) ⊆ maxIndexSet (x t)` for $0 \le t \le s$ when
`scalarMax` is constant on $[0, +\infty)$. -/
theorem IsFirstOrderSol.maxIndexSet_subset_of_scalarMax_eq_const {xPlusStar : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hmax : ∀ τ ≥ 0, scalarMax (x τ) = xPlusStar)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    maxIndexSet (x s) ⊆ maxIndexSet (x t) := by
  intro i his; by_contra hit
  rcases hts.eq_or_lt with rfl | hlt
  · exact hit his
  · have hnot := hx.not_mem_maxIndexSet_add hM hW hmax ht (sub_pos.mpr hlt) hit
    rw [add_sub_cancel] at hnot; exact hnot his

/-- Antitonicity of `t ↦ maxIndexSet (x t)` on $[0, +\infty)$ when `scalarMax` is constant. -/
theorem IsFirstOrderSol.antitoneOn_maxIndexSet {xPlusStar : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hmax : ∀ τ ≥ 0, scalarMax (x τ) = xPlusStar) :
    AntitoneOn (fun t ↦ maxIndexSet (x t)) (Ici 0) :=
  fun _ ht _ _ hts ↦ hx.maxIndexSet_subset_of_scalarMax_eq_const hM hW hmax ht hts

/-- Quantitative integrating-factor Grönwall lower bound for `x s i 0 - xMinusStar` when the
minimum coordinate `scalarMin (x τ) = xMinusStar` is constant on $[0, +\infty)$. -/
theorem IsFirstOrderSol.coord_sub_ge_mul_exp_of_scalarMin_eq_const {xMinusStar : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hmin : ∀ τ ≥ 0, scalarMin (x τ) = xMinusStar)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (i : Fin N) :
    let ψ : ℝ → ℝ := fun τ ↦
      (lam (x τ) i / (N : ℝ)) * ∑ j : Fin N, M i j τ * phi i j (x τ i) (x τ j)
    (x t i 0 - xMinusStar) * Real.exp (-∫ u in t..s, ψ u) ≤ x s i 0 - xMinusStar := by
  intro ψ
  obtain ⟨hcoord_ac, hψ_int, hae⟩ := coop_1d_coord_ac_and_psi_int hM hW hx ht hts i
  have hf_ac : AbsolutelyContinuousOnInterval (fun τ ↦ x τ i 0 - xMinusStar) t s :=
    hcoord_ac.sub ((LipschitzWith.const xMinusStar).lipschitzOnWith.absolutelyContinuousOnInterval)
  refine coop_mul_exp_neg_integral_le_of_ae_deriv_ge hts hf_ac hψ_int ?_
  filter_upwards [hae] with τ ⟨hτ0, hd_coord⟩
  refine ⟨_, hd_coord.sub_const xMinusStar, ?_⟩
  have hsum_ge : (∑ j : Fin N, M i j τ * phi i j (x τ i) (x τ j)) * (xMinusStar - x τ i 0) ≤
      ∑ j : Fin N, (M i j τ * phi i j (x τ i) (x τ j)) * (x τ j 0 - x τ i 0) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [(hmin τ hτ0).symm.trans_le (scalarMin_le (x τ) j)])
      (mul_nonneg (hM.nonneg i j hτ0) (hW.2.2.2 i j (x τ i) (x τ j)).le)
  exact (by dsimp only [ψ]; ring : -ψ τ * (x τ i 0 - xMinusStar) =
      (lam (x τ) i / (N : ℝ)) *
        ((∑ j : Fin N, M i j τ * phi i j (x τ i) (x τ j)) * (xMinusStar - x τ i 0))).trans_le
    (mul_le_mul_of_nonneg_left hsum_ge (div_nonneg (hW.2.1 i (x τ)).le (Nat.cast_nonneg N)))

/-- If `scalarMin (x τ) = xMinusStar` is constant on $[0, +\infty)$ and $x_-^* < x_i(t)$ at some
$t \ge 0$, then $x_-^* < x_i(s)$ for all $s \ge t$. -/
theorem IsFirstOrderSol.lt_coord_of_scalarMin_eq_const {xMinusStar : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hmin : ∀ τ ≥ 0, scalarMin (x τ) = xMinusStar)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) {i : Fin N} (hlt : xMinusStar < x t i 0) :
    xMinusStar < x s i 0 := by
  have hge := hx.coord_sub_ge_mul_exp_of_scalarMin_eq_const hM hW hmin ht hts i
  linarith [mul_pos (sub_pos.mpr hlt) (Real.exp_pos (-∫ u in t..s,
    (lam (x u) i / (N : ℝ)) * ∑ j : Fin N, M i j u * phi i j (x u i) (x u j)))]

/-- If `scalarMin (x τ) = xMinusStar` is constant for all $\tau \ge 0$, then any agent
$i \notin I^-(x(t))$ at time $t \ge 0$ satisfies $i \notin I^-(x(t + h))$ for all $h > 0$. -/
theorem IsFirstOrderSol.not_mem_minIndexSet_add {xMinusStar : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hmin : ∀ τ ≥ 0, scalarMin (x τ) = xMinusStar)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) {i : Fin N} (hi : i ∉ minIndexSet (x t)) :
    i ∉ minIndexSet (x (t + h)) := by
  rw [mem_minIndexSet_iff, hmin t ht] at hi; rw [mem_minIndexSet_iff, hmin (t + h) (by linarith)]
  exact (hx.lt_coord_of_scalarMin_eq_const hM hW hmin ht (by linarith)
    (((hmin t ht).symm.trans_le (scalarMin_le (x t) i)).lt_of_ne' hi)).ne'

/-- Non-increasing inclusion `minIndexSet (x s) ⊆ minIndexSet (x t)` for $0 \le t \le s$ when
`scalarMin` is constant on $[0, +\infty)$. -/
theorem IsFirstOrderSol.minIndexSet_subset_of_scalarMin_eq_const {xMinusStar : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hmin : ∀ τ ≥ 0, scalarMin (x τ) = xMinusStar)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    minIndexSet (x s) ⊆ minIndexSet (x t) := by
  intro i his; by_contra hit
  rcases hts.eq_or_lt with rfl | hlt
  · exact hit his
  · have hnot := hx.not_mem_minIndexSet_add hM hW hmin ht (sub_pos.mpr hlt) hit
    rw [add_sub_cancel] at hnot; exact hnot his

/-- Antitonicity of `t ↦ minIndexSet (x t)` on $[0, +\infty)$ when `scalarMin` is constant. -/
theorem IsFirstOrderSol.antitoneOn_minIndexSet {xMinusStar : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hmin : ∀ τ ≥ 0, scalarMin (x τ) = xMinusStar) :
    AntitoneOn (fun t ↦ minIndexSet (x t)) (Ici 0) :=
  fun _ ht _ _ hts ↦ hx.minIndexSet_subset_of_scalarMin_eq_const hM hW hmin ht hts

end ConstExtrema
end ExtremalIndexSets

/-! ### Trajectory-dependent linearization of first-order nonlinear systems -/

section Linearization

/-- Trajectory-dependent effective linear weights
$\widetilde{M}_{ij}(t) := \lambda_i(x(t)) \, M_{ij}(t) \, \phi_{ij}(x_i(t), x_j(t))$ induced by a
trajectory $x : \mathbb{R} \to (\mathbb{R}^d)^N$. -/
noncomputable def linearizedWeights {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → Euc d) (i j : Fin N) (t : ℝ) : ℝ :=
  lam (x t) i * M i j t * phi i j (x t i) (x t j)

/-- Definitional unfolding of `linearizedWeights`. -/
theorem linearizedWeights_def {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → Euc d) (i j : Fin N) (t : ℝ) :
    linearizedWeights lam phi M x i j t =
      lam (x t) i * M i j t * phi i j (x t i) (x t j) := rfl

/-- Algebraic identity between `linearRHS` with `linearizedWeights` and `firstOrderRHS`. -/
theorem linearRHS_linearizedWeights_eq_firstOrderRHS {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → Euc d) (t : ℝ) (i : Fin N) :
    linearRHS (linearizedWeights lam phi M x) t (x t) i = firstOrderRHS lam phi M t (x t) i := by
  rw [linearRHS_def, firstOrderRHS_def, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [linearizedWeights_def, smul_smul, smul_smul]; exact congrArg (· • (x t j - x t i)) (by ring)

section SolProps

variable {N d : ℕ} {lam : (Fin N → Euc d) → Fin N → ℝ}
  {phi : Fin N → Fin N → Euc d → Euc d → ℝ} {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}

/-- Every `IsFirstOrderSol` solves `IsLinearSol (linearizedWeights lam phi M x) x`. -/
theorem IsFirstOrderSol.isLinearSol_linearizedWeights (hx : IsFirstOrderSol lam phi M x) :
    IsLinearSol (linearizedWeights lam phi M x) x := by
  rw [isFirstOrderSol_def] at hx; rw [isLinearSol_def]
  exact ⟨hx.1, hx.2.mono fun t ht i ↦
    (ht i).congr_deriv (linearRHS_linearizedWeights_eq_firstOrderRHS lam phi M x t i).symm⟩

/-- Strong measurability of `linearizedWeights lam phi M x i j` on $[0, +\infty)$. -/
theorem IsFirstOrderSol.aestronglyMeasurable_linearizedWeights
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (i j : Fin N) :
    AEStronglyMeasurable (linearizedWeights lam phi M x i j) (volume.restrict (Ici 0)) := by
  obtain ⟨hx_c, -⟩ :=
    (isFirstOrderSol_iff_integral hM hW.continuous_lam hW.continuous_phi x).mp hx
  have hlam_m : AEStronglyMeasurable (fun t ↦ lam (x t) i) (volume.restrict (Ici 0)) :=
    ((hW.continuous_lam i).comp_continuousOn
      (continuousOn_pi.mpr hx_c)).aestronglyMeasurable measurableSet_Ici
  have hphi_m : AEStronglyMeasurable (fun t ↦ phi i j (x t i) (x t j)) (volume.restrict (Ici 0)) :=
    ((hW.continuous_phi i j).comp_continuousOn
      ((hx_c i).prodMk (hx_c j))).aestronglyMeasurable measurableSet_Ici
  exact (hlam_m.mul (hM.aestronglyMeasurable i j)).mul hphi_m

/-- Pointwise lower domination $\underline{m} M_{ij}(t) \le \widetilde{M}_{ij}(t)$ for $t \ge 0$. -/
theorem IsFirstOrderSol.lowerInteractionBound_mul_le_linearizedWeights
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    lowerInteractionBound lam phi (x 0) * M i j t ≤ linearizedWeights lam phi M x i j t := by
  rw [linearizedWeights_def]
  exact (mul_le_mul_of_nonneg_right (lowerInteractionBound_le hW (hx.mem_initBallBox hM hW ht) i j)
    (hM.nonneg i j ht)).trans_eq (by ring)

/-- Pointwise upper domination $\widetilde{M}_{ij}(t) \le \overline{m} M_{ij}(t)$ for $t \ge 0$. -/
theorem IsFirstOrderSol.linearizedWeights_le_upperInteractionBound_mul
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    linearizedWeights lam phi M x i j t ≤ upperInteractionBound lam phi (x 0) * M i j t := by
  rw [linearizedWeights_def]
  exact (by ring : lam (x t) i * M i j t * phi i j (x t i) (x t j) =
      (lam (x t) i * phi i j (x t i) (x t j)) * M i j t).trans_le
    (mul_le_mul_of_nonneg_right (le_upperInteractionBound hW (hx.mem_initBallBox hM hW ht) i j)
      (hM.nonneg i j ht))

/-- Pointwise range $\widetilde{M}_{ij}(t) \in [0, \overline{m}]$ on $[0, +\infty)$. -/
theorem IsFirstOrderSol.linearizedWeights_mem_Icc
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    linearizedWeights lam phi M x i j t ∈ Icc 0 (upperInteractionBound lam phi (x 0)) := by
  refine ⟨?_, ?_⟩
  · rw [linearizedWeights_def]
    exact mul_nonneg (mul_nonneg (hW.2.1 i (x t)).le (hM.nonneg i j ht))
      (hW.2.2.2 i j (x t i) (x t j)).le
  · have hm0 := (upperInteractionBound_pos i.pos hW (x 0)).le
    exact (hx.linearizedWeights_le_upperInteractionBound_mul hM hW i j ht).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hM.le_one i j ht) hm0)

/-- Local $L^1$ integrability of `linearizedWeights` on $[a, b] \subseteq [0, +\infty)$. -/
theorem IsFirstOrderSol.integrableOn_linearizedWeights
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (i j : Fin N) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (linearizedWeights lam phi M x i j) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ hs ↦ ha.trans hs.1
  refine IntegrableOn.of_bound measure_Icc_lt_top
    ((hx.aestronglyMeasurable_linearizedWeights hM hW i j).mono_set hsub)
    (upperInteractionBound lam phi (x 0)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hmem := hx.linearizedWeights_mem_Icc hM hW i j (hsub hs)
  rw [Real.norm_of_nonneg hmem.1]; exact hmem.2

/-- Subdigraph inclusion of $(T, \mu)$-connectivity graphs under nonlinear-to-linear reduction. -/
theorem IsFirstOrderSol.connGraph_le_linearizedWeights
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) {T : ℝ} (hT : 0 < T) (μ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    connGraph M T μ t ≤
      connGraph (linearizedWeights lam phi M x) T (lowerInteractionBound lam phi (x 0) * μ) t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact fun i ↦ i.elim0
  · refine connGraph_le_of_pointwise_le hT (lowerInteractionBound_pos hN hW (x 0)).le
      (fun i j ↦ (intervalIntegrable_of_isBoundedWeights hM i j ht (by linarith)).1)
      (fun i j ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        (hx.integrableOn_linearizedWeights hM hW i j ht))
      fun i j s hs ↦ hx.lowerInteractionBound_mul_le_linearizedWeights hM hW i j (ht.trans hs.1)

/-- Existential formulation of nonlinear-to-linear trajectory reduction with $(T, \underline{m}\mu)$
connectivity graph containment. -/
theorem exists_linearWeights_of_isFirstOrderSol
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) :
    ∃ Mtilde : Fin N → Fin N → ℝ → ℝ,
      (∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0))) ∧
      (∀ i j, ∀ t ≥ 0, Mtilde i j t ∈ Icc 0 (upperInteractionBound lam phi (x 0))) ∧
      (∀ i j a b, 0 ≤ a → IntegrableOn (Mtilde i j) (Icc a b)) ∧ IsLinearSol Mtilde x ∧
      ∀ T > 0, ∀ μ, ∀ t ≥ 0,
        connGraph M T μ t ≤ connGraph Mtilde T (lowerInteractionBound lam phi (x 0) * μ) t :=
  ⟨linearizedWeights lam phi M x, hx.aestronglyMeasurable_linearizedWeights hM hW,
    fun i j _ ht ↦ hx.linearizedWeights_mem_Icc hM hW i j ht,
    fun i j _ _ ha ↦ hx.integrableOn_linearizedWeights hM hW i j ha,
    hx.isLinearSol_linearizedWeights,
    fun _ hT μ _ ht ↦ hx.connGraph_le_linearizedWeights hM hW hT μ ht⟩

end SolProps
end Linearization

/-! ### Projection and time-rescaling reduction to one-dimensional linear systems -/

section ProjectionReduction

/-- Projected and time-rescaled trajectory $y_i(t) := \langle x_i(t / \overline{m}), v \rangle$. -/
noncomputable def projectedRescaledTraj {N d : ℕ} (mBar : ℝ) (v : Euc d)
    (x : ℝ → Fin N → Euc d) (t : ℝ) (i : Fin N) : ℝ := inner ℝ (x (t / mBar) i) v

/-- Definitional unfolding of `projectedRescaledTraj`. -/
theorem projectedRescaledTraj_def {N d : ℕ} (mBar : ℝ) (v : Euc d)
    (x : ℝ → Fin N → Euc d) (t : ℝ) (i : Fin N) :
    projectedRescaledTraj mBar v x t i = inner ℝ (x (t / mBar) i) v := rfl

@[simp, grind =]
theorem projectedRescaledTraj_zero {N d : ℕ} (mBar : ℝ) (v : Euc d)
    (x : ℝ → Fin N → Euc d) (i : Fin N) :
    projectedRescaledTraj mBar v x 0 i = inner ℝ (x 0 i) v := by simp [projectedRescaledTraj_def]

/-- Rescaled weights $\hat{M}_{ij}(t) := \overline{m}^{-1} \widetilde{M}_{ij}(t / \overline{m})$. -/
noncomputable def rescaledWeights {N : ℕ} (mBar : ℝ)
    (Mtilde : Fin N → Fin N → ℝ → ℝ) (i j : Fin N) (t : ℝ) : ℝ := (1 / mBar) * Mtilde i j (t / mBar)

/-- Definitional unfolding of `rescaledWeights`. -/
theorem rescaledWeights_def {N : ℕ} (mBar : ℝ)
    (Mtilde : Fin N → Fin N → ℝ → ℝ) (i j : Fin N) (t : ℝ) :
    rescaledWeights mBar Mtilde i j t = (1 / mBar) * Mtilde i j (t / mBar) := rfl

/-- Unrescaled projection $y_i(t) := \langle x_i(t), v \rangle$ ($\overline{m} = 1$). -/
noncomputable def projectedTraj {N d : ℕ} (v : Euc d)
    (x : ℝ → Fin N → Euc d) (t : ℝ) (i : Fin N) : ℝ := inner ℝ (x t i) v

/-- Definitional unfolding of `projectedTraj`. -/
theorem projectedTraj_def {N d : ℕ} (v : Euc d) (x : ℝ → Fin N → Euc d) (t : ℝ) (i : Fin N) :
    projectedTraj v x t i = inner ℝ (x t i) v := rfl

@[simp]
theorem projectedRescaledTraj_one {N d : ℕ} (v : Euc d) (x : ℝ → Fin N → Euc d) :
    projectedRescaledTraj 1 v x = projectedTraj v x := by
  ext t i; simp [projectedRescaledTraj_def, projectedTraj_def]

@[simp]
theorem rescaledWeights_one {N : ℕ} (Mtilde : Fin N → Fin N → ℝ → ℝ) :
    rescaledWeights 1 Mtilde = Mtilde := by ext i j t; simp [rescaledWeights_def]

/-- Local integrability of `rescaledWeights mBar Mtilde` on $[0, b]$ when $\overline{m} > 0$. -/
theorem integrableOn_rescaledWeights {N : ℕ} {mBar : ℝ} (hm : 0 < mBar)
    {Mtilde : Fin N → Fin N → ℝ → ℝ} (hM : ∀ i j b, 0 ≤ b → IntegrableOn (Mtilde i j) (Icc 0 b))
    (i j : Fin N) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (rescaledWeights mBar Mtilde i j) (Icc 0 b) := by
  have hind : Integrable ((Icc 0 (b / mBar)).indicator (Mtilde i j)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hM i j (b / mBar) (div_nonneg hb hm.le))
  have hcomp := hind.comp_div hm.ne'
  have heq : (fun t ↦ (Icc 0 (b / mBar)).indicator (Mtilde i j) (t / mBar)) =
      (Icc 0 b).indicator (fun t ↦ Mtilde i j (t / mBar)) := by
    ext t
    have hmem : t / mBar ∈ Icc 0 (b / mBar) ↔ t ∈ Icc 0 b := by
      simp only [mem_Icc, div_nonneg_iff, div_le_div_iff_of_pos_right hm]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(h1.resolve_right fun h ↦ by linarith [h.2]).1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨h1, hm.le⟩, h2⟩⟩
    by_cases ht : t ∈ Icc 0 b
    · rw [indicator_of_mem ht, indicator_of_mem (hmem.mpr ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mp ht)]
  rw [heq, integrable_indicator_iff measurableSet_Icc] at hcomp
  exact hcomp.const_mul (1 / mBar)

/-- When $\overline{m} > 0$ and `Mtilde` takes values in $[0, \overline{m}]$,
`rescaledWeights mBar Mtilde` satisfies `IsBoundedWeights`. -/
theorem isBoundedWeights_rescaledWeights {N : ℕ} {mBar : ℝ} (hm : 0 < mBar)
    {Mtilde : Fin N → Fin N → ℝ → ℝ}
    (hmeas : ∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0)))
    (hbnd : ∀ i j, ∀ t ≥ 0, Mtilde i j t ∈ Icc 0 mBar) :
    IsBoundedWeights (rescaledWeights mBar Mtilde) := by
  rw [isBoundedWeights_iff]; intro i j
  refine ⟨((hmeas i j).comp_quasiMeasurePreserving
    (coop_quasiMeasurePreserving_div_Ici hm)).const_mul (1 / mBar), fun t ht ↦ ?_⟩
  rw [rescaledWeights_def]
  have hmem := hbnd i j (t / mBar) (div_nonneg ht hm.le)
  exact ⟨mul_nonneg (by positivity) hmem.1,
    (div_le_one hm).mpr (by simpa [one_div_mul_eq_div] using hmem.2) |>.trans_eq' (by ring)⟩

/-- If `x` solves `IsLinearSol Mtilde x` with locally integrable weights and $\overline{m} > 0$,
then `projectedRescaledTraj mBar v x` solves `IsLinear1DSol (rescaledWeights mBar Mtilde)`. -/
theorem IsLinearSol.isLinear1DSol_projectedRescaledTraj {N d : ℕ} {mBar : ℝ} (hm : 0 < mBar)
    (v : Euc d) {Mtilde : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hM : ∀ i j b, 0 ≤ b → IntegrableOn (Mtilde i j) (Icc 0 b)) (hx : IsLinearSol Mtilde x) :
    IsLinear1DSol (rescaledWeights mBar Mtilde) (projectedRescaledTraj mBar v x) := by
  obtain ⟨hx_cont, hx_int⟩ := (isLinearSol_iff_integral hM x).mp hx
  have hMhat : ∀ i j b, 0 ≤ b → IntegrableOn (rescaledWeights mBar Mtilde i j) (Icc 0 b) :=
    fun i j _ hb ↦ integrableOn_rescaledWeights hm hM i j hb
  let L : Euc d →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Euc d)) v
  have hL_apply (z : Euc d) : L z = inner ℝ z v :=
    (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Euc d)).trans (real_inner_comm z v)
  refine (isLinear1DSol_iff_integral hMhat (projectedRescaledTraj mBar v x)).mpr ⟨fun i ↦ ?_, ?_⟩
  · have hdiv : MapsTo (fun t : ℝ ↦ t / mBar) (Ici 0) (Ici 0) := fun _ ht ↦ div_nonneg ht hm.le
    exact (L.continuous.comp_continuousOn ((hx_cont i).comp
      (continuous_id.div_const mBar).continuousOn hdiv)).congr
      fun t _ ↦ (hL_apply (x (t / mBar) i)).symm
  · intro t ht i
    have htm : 0 ≤ t / mBar := div_nonneg ht hm.le
    have hrhs_int :
        IntervalIntegrable (fun u ↦ linearRHS Mtilde u (x u) i) volume 0 (t / mBar) := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le htm).mpr ?_
      have hsum : IntegrableOn (fun u ↦ ∑ j : Fin N, Mtilde i j u • (x u j - x u i))
          (Icc 0 (t / mBar)) := by
        refine integrableOn_sum Finset.univ fun j _ ↦ ?_
        have hdiff_c : ContinuousOn (fun u ↦ x u j - x u i) (Icc 0 (t / mBar)) :=
          ((hx_cont j).mono Icc_subset_Ici_self).sub ((hx_cont i).mono Icc_subset_Ici_self)
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiff_c
        refine ((hM i j (t / mBar) htm).norm.mul_const (max B 0)).mono'
          ((hM i j (t / mBar) htm).aestronglyMeasurable.smul
            (hdiff_c.aestronglyMeasurable measurableSet_Icc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((hB u hu).trans (le_max_left B 0)) (norm_nonneg _)
      exact IntegrableOn.congr_fun (Integrable.smul (1 / (N : ℝ)) hsum)
        (fun u _ ↦ (linearRHS_def Mtilde u (x u) i).symm) measurableSet_Icc
    have hxt := congrArg L (hx_int (t / mBar) htm i)
    rw [map_add, hL_apply, hL_apply, ← L.intervalIntegral_comp_comm hrhs_int] at hxt
    rw [projectedRescaledTraj_def, projectedRescaledTraj_zero, hxt]; congr 1
    let g : ℝ → ℝ := fun u ↦ (1 / (N : ℝ)) *
      ∑ j : Fin N, Mtilde i j u * (inner ℝ (x u j) v - inner ℝ (x u i) v)
    have hL_rhs (u : ℝ) : L (linearRHS Mtilde u (x u) i) = g u := by
      rw [hL_apply, linearRHS_def, real_inner_smul_left, sum_inner]
      exact congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, inner_sub_left])
    have hg_eq : (∫ u in 0..(t / mBar), L (linearRHS Mtilde u (x u) i)) =
        ∫ u in (0 / mBar)..(t / mBar), g u := by
      rw [zero_div]; exact intervalIntegral.integral_congr fun u _ ↦ hL_rhs u
    rw [hg_eq, ← intervalIntegral.inv_smul_integral_comp_div g mBar, smul_eq_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [g, projectedRescaledTraj_def, rescaledWeights_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Uniqueness of `projectedRescaledTraj mBar v x` on $[0, +\infty)$ among solutions of
`IsLinear1DSol (rescaledWeights mBar Mtilde)` with initial value `z 0 i = inner ℝ (x 0 i) v`. -/
theorem IsLinearSol.eqOn_projectedRescaledTraj_of_isLinear1DSol {N d : ℕ} {mBar : ℝ} (hm : 0 < mBar)
    (v : Euc d) {Mtilde : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hM : ∀ i j b, 0 ≤ b → IntegrableOn (Mtilde i j) (Icc 0 b)) (hx : IsLinearSol Mtilde x)
    {z : ℝ → Fin N → ℝ} (hz : IsLinear1DSol (rescaledWeights mBar Mtilde) z)
    (hz0 : z 0 = fun i ↦ inner ℝ (x 0 i) v) : EqOn z (projectedRescaledTraj mBar v x) (Ici 0) :=
  eqOn_of_isLinear1DSol (fun i j _ hb ↦ integrableOn_rescaledWeights hm hM i j hb)
    hz (hx.isLinear1DSol_projectedRescaledTraj hm v hM)
    (hz0.trans (funext fun i ↦ (projectedRescaledTraj_zero mBar v x i).symm))

/-- Unrescaled ($\overline{m} = 1$) projection `projectedTraj v x` solves `IsLinear1DSol Mtilde` and
is unique on $[0, +\infty)$. -/
theorem IsLinearSol.isLinear1DSol_projectedTraj {N d : ℕ}
    (v : Euc d) {Mtilde : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hM : ∀ i j b, 0 ≤ b → IntegrableOn (Mtilde i j) (Icc 0 b)) (hx : IsLinearSol Mtilde x) :
    IsLinear1DSol Mtilde (projectedTraj v x) ∧
      ∀ z : ℝ → Fin N → ℝ, IsLinear1DSol Mtilde z →
        z 0 = (fun i ↦ inner ℝ (x 0 i) v) → EqOn z (projectedTraj v x) (Ici 0) := by
  have hsol := hx.isLinear1DSol_projectedRescaledTraj zero_lt_one v hM
  rw [rescaledWeights_one, projectedRescaledTraj_one] at hsol
  refine ⟨hsol, fun z hz hz0 ↦ ?_⟩
  have huniq := hx.eqOn_projectedRescaledTraj_of_isLinear1DSol zero_lt_one v hM
    (by rwa [rescaledWeights_one]) hz0
  rwa [projectedRescaledTraj_one] at huniq

/-- When $\overline{m} > 0$ and `Mtilde` takes values in $[0, \overline{m}]$,
`projectedRescaledTraj mBar v x` satisfies `IsScalarUnitLinearSol`. -/
theorem IsLinearSol.isScalarUnitLinearSol_projectedRescaledTraj {N d : ℕ} {mBar : ℝ} (hm : 0 < mBar)
    (v : Euc d) {Mtilde : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hmeas : ∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0)))
    (hbnd : ∀ i j, ∀ t ≥ 0, Mtilde i j t ∈ Icc 0 mBar) (hx : IsLinearSol Mtilde x) :
    IsScalarUnitLinearSol (rescaledWeights mBar Mtilde) (projectedRescaledTraj mBar v x) := by
  have hbw := isBoundedWeights_rescaledWeights hm hmeas hbnd
  have hM_int : ∀ i j b, 0 ≤ b → IntegrableOn (Mtilde i j) (Icc 0 b) := fun i j b _ ↦ by
    refine IntegrableOn.of_bound measure_Icc_lt_top ((hmeas i j).mono_set Icc_subset_Ici_self)
      mBar ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hmem := hbnd i j s (Icc_subset_Ici_self hs)
    rw [Real.norm_of_nonneg hmem.1]; exact hmem.2
  have h1d := hx.isLinear1DSol_projectedRescaledTraj hm v hM_int
  rw [isLinear1DSol_def] at h1d; rw [isScalarUnitLinearSol_iff, isBoundedWeights_iff] at *
  refine ⟨fun i j ↦ (hbw i j).1, fun i j t ht ↦ (hbw i j).2 t ht, h1d.1, ?_⟩
  filter_upwards [h1d.2] with t ht i; simpa only [linear1DRHS_def] using ht i

/-- Equality of $(T, \mu / \overline{m})$-connectivity graphs under time and weight rescaling. -/
theorem connGraph_rescaledWeights_eq {N : ℕ} {mBar : ℝ} (hm : 0 < mBar)
    (Mtilde : Fin N → Fin N → ℝ → ℝ) (T μ t : ℝ) :
    connGraph (rescaledWeights mBar Mtilde) T (μ / mBar) t =
      connGraph Mtilde (T / mBar) μ (t / mBar) := by
  ext i j; simp only [connGraph_adj, rescaledWeights_def]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hm.ne',
    smul_eq_mul, add_div]
  have hscale : (1 / T) * (1 / mBar * (mBar * ∫ x in t / mBar..t / mBar + T / mBar, Mtilde i j x)) =
      ((1 / (T / mBar)) * ∫ x in t / mBar..t / mBar + T / mBar, Mtilde i j x) / mBar := by
    field_simp [hm.ne']
  rw [hscale, div_le_div_iff_of_pos_right hm]

/-- Connectivity graph containment under weight and time rescaling ($\overline{m} > 0$). -/
theorem connGraph_le_rescaledWeights {N : ℕ} {mBar : ℝ} (hm : 0 < mBar)
    (Mtilde : Fin N → Fin N → ℝ → ℝ) (T μ t : ℝ) :
    connGraph Mtilde (T / mBar) μ (t / mBar) ≤
      connGraph (rescaledWeights mBar Mtilde) T (μ / mBar) t := by
  rw [connGraph_rescaledWeights_eq hm]

/-- Multiplicative connectivity graph containment under rescaling ($\overline{m} > 0$). -/
theorem connGraph_le_rescaledWeights_mul {N : ℕ} {mBar : ℝ} (hm : 0 < mBar)
    (Mtilde : Fin N → Fin N → ℝ → ℝ) (T μ t : ℝ) :
    connGraph Mtilde T μ t ≤
      connGraph (rescaledWeights mBar Mtilde) (T * mBar) (μ / mBar) (t * mBar) := by
  rw [connGraph_rescaledWeights_eq hm, mul_div_cancel_right₀ T hm.ne',
    mul_div_cancel_right₀ t hm.ne']

/-- Combined nonlinear-to-1D-unit-linear reduction ($N \ge 1$) along direction $v \in \mathbb{R}^d$.
-/
theorem IsFirstOrderSol.isScalarUnitLinearSol_projectedRescaledTraj {N d : ℕ} (hN : 1 ≤ N)
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (v : Euc d) :
    let mBar := upperInteractionBound lam phi (x 0)
    let mUnder := lowerInteractionBound lam phi (x 0)
    let Mhat := rescaledWeights mBar (linearizedWeights lam phi M x)
    IsScalarUnitLinearSol Mhat (projectedRescaledTraj mBar v x) ∧
      ∀ T > 0, ∀ μ, ∀ t ≥ 0,
        connGraph M T μ t ≤ connGraph Mhat (T * mBar) (mUnder * μ / mBar) (t * mBar) := by
  intro mBar mUnder Mhat
  have hmBar : 0 < mBar := upperInteractionBound_pos hN hW (x 0)
  exact ⟨hx.isLinearSol_linearizedWeights.isScalarUnitLinearSol_projectedRescaledTraj hmBar v
    (hx.aestronglyMeasurable_linearizedWeights hM hW)
    (fun i j _ ht ↦ hx.linearizedWeights_mem_Icc hM hW i j ht), fun T hT μ t ht ↦
      (hx.connGraph_le_linearizedWeights hM hW hT μ ht).trans
        (connGraph_le_rescaledWeights_mul hmBar (linearizedWeights lam phi M x) T (mUnder * μ) t)⟩

end ProjectionReduction

/-! ### Opinion formation models: symmetric mean conservation and Motsch–Tadmor asymmetry -/

section OpinionFormation

/-- Empirical mean $\bar{x} := \frac{1}{N} \sum_{i=1}^N x_i \in \mathbb{R}^d$ of an agent
configuration $x$ ($0$ when $N = 0$). -/
noncomputable def empiricalMean {N d : ℕ} (x : Fin N → Euc d) : Euc d :=
  (1 / (N : ℝ)) • ∑ i : Fin N, x i

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def {N d : ℕ} (x : Fin N → Euc d) :
    empiricalMean x = (1 / (N : ℝ)) • ∑ i : Fin N, x i := rfl

/-- The empirical mean of a constant configuration $(v, \dots, v)$ equals $v$ when $N \ge 1$. -/
@[simp]
theorem empiricalMean_const {N d : ℕ} (hN : 1 ≤ N) (v : Euc d) :
    empiricalMean (fun _ : Fin N ↦ v) = v := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empiricalMean_def, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    one_div_mul_cancel hN0, one_smul]

/-- For $N \ge 1$, `empiricalMean x` belongs to the convex support hull `supportHull x`. -/
theorem empiricalMean_mem_supportHull {N d : ℕ} (hN : 1 ≤ N) (x : Fin N → Euc d) :
    empiricalMean x ∈ supportHull x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empiricalMean_def, Finset.smul_sum]
  exact (convex_supportHull x).sum_mem (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN0])
    fun i _ ↦ mem_supportHull_self x i

section SymmetricDynamics

variable {N d : ℕ} {lam : (Fin N → Euc d) → Fin N → ℝ}
  {phi : Fin N → Fin N → Euc d → Euc d → ℝ} {M : Fin N → Fin N → ℝ → ℝ}
  {x : ℝ → Fin N → Euc d}

/-- Skew-symmetry cancellation: when $\lambda$ is agent-independent, $\phi$ is symmetric, and
$M_{ij}(t) = M_{ji}(t)$, the sum of `firstOrderRHS` over all agents vanishes. -/
theorem sum_firstOrderRHS_eq_zero_of_symmetric {t : ℝ} {z : Fin N → Euc d}
    (hlam : ∀ i j, lam z i = lam z j)
    (hphi : ∀ i j u v, phi i j u v = phi j i v u)
    (hM_symm : ∀ i j, M i j t = M j i t) :
    ∑ i : Fin N, firstOrderRHS lam phi M t z i = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · let i₀ : Fin N := ⟨0, hN⟩
    have hfactor : ∑ i : Fin N, firstOrderRHS lam phi M t z i =
        (lam z i₀ / (N : ℝ)) •
          ∑ i : Fin N, ∑ j : Fin N, (M i j t * phi i j (z i) (z j)) • (z j - z i) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [firstOrderRHS_def, hlam i i₀]
    rw [hfactor]
    let S : Euc d := ∑ i : Fin N, ∑ j : Fin N, (M i j t * phi i j (z i) (z j)) • (z j - z i)
    have hS_neg : S = -S := by
      calc S = ∑ j : Fin N, ∑ i : Fin N, (M i j t * phi i j (z i) (z j)) • (z j - z i) :=
            Finset.sum_comm
        _ = ∑ i : Fin N, ∑ j : Fin N, (M i j t * phi i j (z i) (z j)) • -(z j - z i) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [hM_symm j i, hphi j i (z j) (z i), neg_sub]
        _ = -S := by simp only [S, smul_neg, Finset.sum_neg_distrib]
    have h2S : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rw 2 [hS_neg]; exact add_neg_cancel S
    change (lam z i₀ / (N : ℝ)) • S = 0
    rw [(smul_eq_zero.mp h2S).resolve_left two_ne_zero, smul_zero]

/-- Conservation of the empirical mean along any Carathéodory solution `x` of the first-order
cooperative system when $\lambda_i(x)$ is independent of $i$, $\phi_{ij}(u, v) = \phi_{ji}(v, u)$,
and $M_{ij}(t) = M_{ji}(t)$ for all $t \ge 0$. -/
theorem empiricalMean_eq_init_of_symmetric
    (hlam : ∀ z i j, lam z i = lam z j)
    (hphi : ∀ i j u v, phi i j u v = phi j i v u)
    (hM_symm : ∀ i j t, 0 ≤ t → M i j t = M j i t)
    (hx : IsFirstOrderSol lam phi M x) {t : ℝ} (ht : 0 ≤ t) :
    empiricalMean (x t) = empiricalMean (x 0) := by
  rw [isFirstOrderSol_def] at hx
  have hac_mean : AbsolutelyContinuousOnInterval (fun s ↦ empiricalMean (x s)) 0 t :=
    ((1 / (N : ℝ)) • ContinuousLinearMap.id ℝ (Euc d)).lipschitzWith.lipschitzOnWith
      |>.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _)
      (ac_finset_sum Finset.univ (g := fun i s ↦ x s i) fun i _ ↦ hx.1 0 t le_rfl ht i)
  have hd_zero : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      HasDerivAt (fun τ ↦ empiricalMean (x τ)) 0 s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hx.2,
      ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    have hzero := sum_firstOrderRHS_eq_zero_of_symmetric (hlam (x s)) hphi
      (fun i j ↦ hM_symm i j s hs_mem.1)
    exact ((HasDerivAt.fun_sum fun i _ ↦ hs i).const_smul (1 / (N : ℝ))).congr_deriv
      (by rw [hzero, smul_zero])
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
    (IntegrableOn.of_bound measure_Icc_lt_top aestronglyMeasurable_const 0
      (Eventually.of_forall fun _ ↦ by simp))).mp ⟨hac_mean, hd_zero⟩ t ⟨ht, le_rfl⟩
  simpa using heq

/-- Whenever a symmetric cooperative system reaches consensus (`ReachesConsensus x`), every agent
trajectory converges to the initial empirical mean `empiricalMean (x 0)`. -/
theorem tendsto_empiricalMean_of_reachesConsensus_of_symmetric
    (hlam : ∀ z i j, lam z i = lam z j)
    (hphi : ∀ i j u v, phi i j u v = phi j i v u)
    (hM_symm : ∀ i j t, 0 ≤ t → M i j t = M j i t)
    (hx : IsFirstOrderSol lam phi M x) (hcons : ReachesConsensus x) (i : Fin N) :
    Tendsto (fun t ↦ x t i) atTop (𝓝 (empiricalMean (x 0))) := by
  rw [reachesConsensus_def] at hcons
  obtain ⟨xStar, hxStar⟩ := hcons
  have hmean_lim : Tendsto (fun t ↦ empiricalMean (x t)) atTop
      (𝓝 (empiricalMean (fun _ : Fin N ↦ xStar))) :=
    (coop_tendsto_finset_sum Finset.univ fun j _ ↦ hxStar j).const_smul (1 / (N : ℝ))
  rw [empiricalMean_const i.pos xStar] at hmean_lim
  have hmean_const : Tendsto (fun t ↦ empiricalMean (x t)) atTop (𝓝 (empiricalMean (x 0))) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (empiricalMean_eq_init_of_symmetric hlam hphi hM_symm hx ht).symm)
  rw [← tendsto_nhds_unique hmean_lim hmean_const]
  exact hxStar i

/-- Exponential $L^2$ variance decay $\sum_i \|x_i(t) - \bar{x}\|^2 \le
e^{-2 \underline{m} c_0 t} \sum_i \|x_i(0) - \bar{x}\|^2$ for symmetric cooperative systems whose
off-diagonal connection weights satisfy $M_{ij}(t) \ge c_0 \ge 0$ for all $t \ge 0$. -/
theorem variance_le_mul_exp_of_symmetric {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hlam : ∀ z i j, lam z i = lam z j)
    (hphi : ∀ i j u v, phi i j u v = phi j i v u)
    (hM_symm : ∀ i j t, 0 ≤ t → M i j t = M j i t)
    (hM_low : ∀ i j, i ≠ j → ∀ t ≥ 0, c₀ ≤ M i j t)
    (hx : IsFirstOrderSol lam phi M x) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i : Fin N, ‖x t i - empiricalMean (x 0)‖ ^ 2) ≤
      Real.exp (-2 * lowerInteractionBound lam phi (x 0) * c₀ * t) *
        ∑ i : Fin N, ‖x 0 i - empiricalMean (x 0)‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  let xBar : Euc d := empiricalMean (x 0)
  let mUnder : ℝ := lowerInteractionBound lam phi (x 0)
  let V : ℝ → ℝ := fun s ↦ ∑ i : Fin N, ‖x s i - xBar‖ ^ 2
  have hx_sol_def := hx; rw [isFirstOrderSol_def] at hx_sol_def
  have hV_ac : AbsolutelyContinuousOnInterval V 0 t := by
    refine ac_finset_sum Finset.univ fun i _ ↦ ?_
    have hui_ac : AbsolutelyContinuousOnInterval (fun s ↦ x s i - xBar) 0 t :=
      (hx_sol_def.1 0 t le_rfl ht i).sub
        ((LipschitzWith.const xBar).lipschitzOnWith.absolutelyContinuousOnInterval)
    obtain ⟨B, hB⟩ := hui_ac.exists_bound
    let R := max B 0
    have hLip_sq : LipschitzOnWith (2 * R).toNNReal (fun z : Euc d ↦ ‖z‖ ^ 2)
        (Metric.closedBall 0 R) := by
      refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hu hv
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm,
        show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) (abs_norm_sub_norm_le u v) (abs_nonneg _) (by positivity)
    exact hLip_sq.comp_absolutelyContinuousOnInterval
      (fun s hs ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hB s hs).trans (le_max_left B 0)) hui_ac
  let rate : ℝ := 2 * mUnder * c₀
  have hrate_int : IntegrableOn (fun _ : ℝ ↦ rate) (Icc 0 t) :=
    IntegrableOn.of_bound measure_Icc_lt_top aestronglyMeasurable_const |rate|
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs])
  have hneg := coop_mul_exp_neg_integral_le_of_ae_deriv_ge ht hV_ac.neg hrate_int ?_
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hneg
    dsimp only [Pi.neg_apply] at hneg
    have hle : V t ≤ Real.exp (-(t * rate)) * V 0 := by linarith
    exact hle.trans_eq (congrArg (· * V 0) (congrArg Real.exp (by dsimp only [rate, mUnder]; ring)))
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hx_sol_def.2,
      ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    have hs0 : 0 ≤ s := hs_mem.1
    let y : Fin N → Euc d := fun i ↦ x s i - xBar
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_y : ∑ i : Fin N, y i = 0 := by
      have h1 := congrArg ((N : ℝ) • ·)
        (empiricalMean_eq_init_of_symmetric hlam hphi hM_symm hx hs0)
      rw [empiricalMean_def, smul_smul, mul_one_div_cancel hN0, one_smul] at h1
      simp only [y, xBar, Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, sub_self]
    have hd_V : HasDerivAt V
        (∑ i : Fin N, 2 * inner ℝ (y i) (firstOrderRHS lam phi M s (x s) i)) s :=
      HasDerivAt.fun_sum fun i _ ↦ by simpa only [sq] using ((hs i).sub_const xBar).norm_sq
    refine ⟨-∑ i : Fin N, 2 * inner ℝ (y i) (firstOrderRHS lam phi M s (x s) i), hd_V.neg, ?_⟩
    let i₀ : Fin N := ⟨0, hN⟩
    let w : Fin N → Fin N → ℝ := fun i j ↦
      (lam (x s) i₀ / (N : ℝ)) * (M i j s * phi i j (x s i) (x s j))
    have hin_id (u v : Euc d) : inner ℝ u (v - u) + inner ℝ v (u - v) = -‖v - u‖ ^ 2 := by
      rw [inner_sub_right, inner_sub_right, real_inner_comm v u, ← real_inner_self_eq_norm_sq,
        inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v u]; ring
    have hdV_eq : ∑ i : Fin N, 2 * inner ℝ (y i) (firstOrderRHS lam phi M s (x s) i) =
        -∑ i : Fin N, ∑ j : Fin N, w i j * ‖x s j - x s i‖ ^ 2 := by
      have h1 : ∑ i : Fin N, 2 * inner ℝ (y i) (firstOrderRHS lam phi M s (x s) i) =
          (∑ i : Fin N, ∑ j : Fin N, w i j * inner ℝ (y i) (y j - y i)) +
            ∑ i : Fin N, ∑ j : Fin N, w i j * inner ℝ (y i) (y j - y i) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [firstOrderRHS_def, hlam (x s) i i₀, real_inner_smul_right, inner_sum, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show x s j - x s i = y j - y i by dsimp only [y]; abel, real_inner_smul_right]
        dsimp only [w]; ring
      have hswap : ∑ i : Fin N, ∑ j : Fin N, w i j * inner ℝ (y i) (y j - y i) =
          ∑ i : Fin N, ∑ j : Fin N, w i j * inner ℝ (y j) (y i - y j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [w]; rw [hM_symm j i s hs0, hphi j i (x s j) (x s i)]
      rw [h1]; nth_rw 2 [hswap]
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_add, hin_id (y i) (y j), show y j - y i = x s j - x s i by dsimp only [y]; abel]
      ring
    have hpw_low (i j : Fin N) :
        (mUnder * c₀ / (N : ℝ)) * ‖x s j - x s i‖ ^ 2 ≤ w i j * ‖x s j - x s i‖ ^ 2 := by
      by_cases hij : i = j
      · subst hij; simp
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 := lowerInteractionBound_le hW (hx.mem_initBallBox hM hW hs0) i j
        rw [hlam (x s) i i₀] at h1
        have hmul := mul_le_mul h1 (hM_low i j hij s hs0) hc₀
          (mul_pos (hW.2.1 i₀ (x s)) (hW.2.2.2 i j (x s i) (x s j))).le
        exact (div_le_div_of_nonneg_right hmul (Nat.cast_nonneg N)).trans_eq
          (by dsimp only [w]; ring)
    have hpair_id : ∑ i : Fin N, ∑ j : Fin N, ‖x s j - x s i‖ ^ 2 = 2 * (N : ℝ) * V s := by
      have hcross : ∑ i : Fin N, ∑ j : Fin N, inner ℝ (y j) (y i) = 0 := by
        have hc : ∑ i : Fin N, ∑ j : Fin N, inner ℝ (y j) (y i) =
            ∑ i : Fin N, inner ℝ (∑ j : Fin N, y j) (y i) :=
          Finset.sum_congr rfl fun i _ ↦ (sum_inner _ _ _).symm
        rw [hc, hsum_y]; simp
      calc ∑ i : Fin N, ∑ j : Fin N, ‖x s j - x s i‖ ^ 2
        _ = ∑ i : Fin N, ∑ j : Fin N, (‖y j‖ ^ 2 - 2 * inner ℝ (y j) (y i) + ‖y i‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [show x s j - x s i = y j - y i by dsimp only [y]; abel, norm_sub_sq_real]
        _ = (∑ _i : Fin N, ∑ j : Fin N, ‖y j‖ ^ 2) -
              2 * (∑ i : Fin N, ∑ j : Fin N, inner ℝ (y j) (y i)) +
              ∑ i : Fin N, ∑ _j : Fin N, ‖y i‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (N : ℝ) * V s - 2 * 0 + (N : ℝ) * V s := by
            rw [hcross]
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, V, y]
        _ = 2 * (N : ℝ) * V s := by ring
    rw [hdV_eq, neg_neg, Pi.neg_apply]
    calc -rate * -V s = (mUnder * c₀ / (N : ℝ)) * (2 * (N : ℝ) * V s) := by
          dsimp only [rate]; field_simp [hN0]
      _ = ∑ i : Fin N, ∑ j : Fin N, (mUnder * c₀ / (N : ℝ)) * ‖x s j - x s i‖ ^ 2 := by
          rw [← hpair_id]; simp only [Finset.mul_sum]
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, w i j * ‖x s j - x s i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpw_low i j

/-- Pointwise exponential convergence bound to `empiricalMean (x 0)` for every agent in a symmetric
cooperative system whose off-diagonal connection weights are uniformly bounded below by $c_0 > 0$.
-/
theorem norm_sub_empiricalMean_le_mul_exp_of_symmetric {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hlam : ∀ z i j, lam z i = lam z j) (hphi : ∀ i j u v, phi i j u v = phi j i v u)
    (hM_symm : ∀ i j t, 0 ≤ t → M i j t = M j i t)
    (hM_low : ∀ i j, i ≠ j → ∀ t ≥ 0, c₀ ≤ M i j t)
    (hx : IsFirstOrderSol lam phi M x) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    ‖x t i - empiricalMean (x 0)‖ ≤
      Real.exp (-lowerInteractionBound lam phi (x 0) * c₀ * t) *
        Real.sqrt (∑ j : Fin N, ‖x 0 j - empiricalMean (x 0)‖ ^ 2) := by
  have hvar := variance_le_mul_exp_of_symmetric hc₀.le hM hW hlam hphi hM_symm hM_low hx ht
  have hsingle : ‖x t i - empiricalMean (x 0)‖ ^ 2 ≤
      ∑ j : Fin N, ‖x t j - empiricalMean (x 0)‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin N ↦ ‖x t j - empiricalMean (x 0)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hexp_sq : (Real.exp (-lowerInteractionBound lam phi (x 0) * c₀ * t)) ^ 2 =
      Real.exp (-2 * lowerInteractionBound lam phi (x 0) * c₀ * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsqrt := Real.sqrt_le_sqrt (hsingle.trans (hvar.trans_eq (by rw [← hexp_sq])))
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_nonneg _)] at hsqrt

/-- Under symmetric weights and uniformly positive off-diagonal connections $M_{ij}(t) \ge c_0 > 0$,
every agent trajectory converges to `empiricalMean (x 0)` as $t \to +\infty$. -/
theorem tendsto_empiricalMean_of_lowerBound_of_symmetric {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hlam : ∀ z i j, lam z i = lam z j) (hphi : ∀ i j u v, phi i j u v = phi j i v u)
    (hM_symm : ∀ i j t, 0 ≤ t → M i j t = M j i t)
    (hM_low : ∀ i j, i ≠ j → ∀ t ≥ 0, c₀ ≤ M i j t)
    (hx : IsFirstOrderSol lam phi M x) (i : Fin N) :
    Tendsto (fun t ↦ x t i) atTop (𝓝 (empiricalMean (x 0))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm_pos : 0 < lowerInteractionBound lam phi (x 0) * c₀ :=
    mul_pos (lowerInteractionBound_pos i.pos hW (x 0)) hc₀
  let C0 : ℝ := Real.sqrt (∑ j : Fin N, ‖x 0 j - empiricalMean (x 0)‖ ^ 2)
  have hlin : Tendsto (fun t : ℝ ↦ -lowerInteractionBound lam phi (x 0) * c₀ * t) atTop atBot := by
    have heq : (fun t : ℝ ↦ -lowerInteractionBound lam phi (x 0) * c₀ * t) =
        fun t : ℝ ↦ -((lowerInteractionBound lam phi (x 0) * c₀) * t) := by ext t; ring
    rw [heq]; exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hm_pos)
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-lowerInteractionBound lam phi (x 0) * c₀ * t) * C0)
      atTop (𝓝 0) := by simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const C0
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_sub_empiricalMean_le_mul_exp_of_symmetric hc₀ hM hW hlam hphi hM_symm hM_low hx ht i

end SymmetricDynamics

/-- Mean conservation for symmetric $d$-dimensional linear cooperative systems `IsLinearSol M x`. -/
theorem IsLinearSol.empiricalMean_eq_init_of_symmetric {N d : ℕ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hM_symm : ∀ i j t, 0 ≤ t → M i j t = M j i t) (hx : IsLinearSol M x) {t : ℝ} (ht : 0 ≤ t) :
    empiricalMean (x t) = empiricalMean (x 0) :=
  Papers.arxiv_2510_11334.empiricalMean_eq_init_of_symmetric (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) hM_symm ((isLinearSol_iff_isFirstOrderSol_const_one M x).mp hx) ht

/-! ### Concrete $N = 3$ non-collinear Motsch–Tadmor symmetry-breaking witness -/

private noncomputable def mtKernel2D (u v : Euc 2) : ℝ := 1 / (1 + ‖u - v‖ ^ 2)

private lemma mtKernel2D_lipschitz :
    LipschitzWith 2 (fun p : Euc 2 × Euc 2 ↦ mtKernel2D p.1 p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.dist_eq, NNReal.coe_ofNat]
  let a := ‖p.1 - p.2‖; let b := ‖q.1 - q.2‖
  have hden : 0 < (1 + a ^ 2) * (1 + b ^ 2) := by positivity
  have h1d : |mtKernel2D p.1 p.2 - mtKernel2D q.1 q.2| ≤ |a - b| := by
    have hfrac : mtKernel2D p.1 p.2 - mtKernel2D q.1 q.2 =
        (b + a) * (b - a) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
      dsimp only [mtKernel2D]
      field_simp [(by positivity : 1 + a ^ 2 ≠ 0), (by positivity : 1 + b ^ 2 ≠ 0)]; ring
    rw [hfrac, abs_div, abs_mul, abs_of_pos hden, abs_sub_comm]
    have hba : |b + a| ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
      have ha_nn : 0 ≤ a := norm_nonneg _; have hb_nn : 0 ≤ b := norm_nonneg _
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (a * b)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hba (abs_nonneg _))
      hden.le).trans_eq (mul_div_cancel_left₀ _ hden.ne')
  have h1 := abs_norm_sub_norm_le (p.1 - p.2) (q.1 - q.2)
  rw [show (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) by abel] at h1
  have hp1 : ‖p.1 - q.1‖ ≤ dist p q := by rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
  have hp2 : ‖p.2 - q.2‖ ≤ dist p q := by rw [Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
  exact h1d.trans (h1.trans ((norm_sub_le _ _).trans (by linarith)))

/-- On a concrete non-collinear three-agent configuration $x_0 : \mathrm{Fin}\,3 \to \mathbb{R}^2$
with symmetric Cucker–Smale-type kernel $\phi(u, v) = (1 + \|u - v\|^2)^{-1}$ and constant unit
symmetric network weights $M \equiv 1$, the Motsch–Tadmor scaling $\lambda_i = N / \sum_l \phi_{il}$
satisfies `IsNonlinearWeights`, breaks the zero-sum property
$\sum_i \mathrm{firstOrderRHS}(x_0)_i \ne 0$, and causes the unique global Carathéodory trajectory
starting at $x_0$ to violate conservation of `empiricalMean`. -/
theorem exists_noncollinear_motschTadmor_breaks_mean :
    ∃ (phi : Euc 2 → Euc 2 → ℝ) (x₀ : Fin 3 → Euc 2) (x : ℝ → Fin 3 → Euc 2),
      (∀ u v, phi u v = phi v u) ∧
      IsNonlinearWeights (N := 3) (d := 2) (motschTadmorWeight phi) (fun _ _ ↦ phi) ∧
      IsBoundedWeights (N := 3) (fun _ _ _ ↦ 1) ∧ ¬Collinear ℝ (range x₀) ∧
      ∑ i : Fin 3, firstOrderRHS (motschTadmorWeight phi) (fun _ _ ↦ phi)
        (fun _ _ _ ↦ 1) 0 x₀ i ≠ 0 ∧
      IsFirstOrderSol (motschTadmorWeight phi) (fun _ _ ↦ phi) (fun _ _ _ ↦ 1) x ∧
      x 0 = x₀ ∧ ∃ t > 0, empiricalMean (x t) ≠ empiricalMean (x 0) := by
  let x₀ : Fin 3 → Euc 2 := fun i ↦ match i with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => EuclideanSpace.single 0 1 | ⟨2, _⟩ => EuclideanSpace.single 1 2
  let F : (Fin 3 → Euc 2) → Fin 3 → Euc 2 :=
    firstOrderRHS (motschTadmorWeight mtKernel2D) (fun _ _ ↦ mtKernel2D) (fun _ _ _ ↦ 1) 0
  have hphi_symm : ∀ u v : Euc 2, mtKernel2D u v = mtKernel2D v u := fun _ _ ↦ by
    simp only [mtKernel2D, norm_sub_rev]
  have hW : IsNonlinearWeights (N := 3) (d := 2)
      (motschTadmorWeight mtKernel2D) (fun _ _ ↦ mtKernel2D) :=
    isNonlinearWeights_motschTadmorWeight ⟨2, mtKernel2D_lipschitz⟩
      (fun _ _ ↦ by simp only [mtKernel2D]; positivity)
      ⟨1, zero_lt_one, fun _ ↦ by simp [mtKernel2D]⟩
  have hM : IsBoundedWeights (N := 3) (fun _ _ _ ↦ (1 : ℝ)) :=
    (isBoundedWeights_iff _).mpr fun _ _ ↦
      ⟨aestronglyMeasurable_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  have hnoncoll : ¬Collinear ℝ (range x₀) := by
    intro hcoll
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (⟨0, rfl⟩ : x₀ 0 ∈ range x₀)).mp hcoll
    obtain ⟨r₁, hr₁⟩ := hv (x₀ 1) ⟨1, rfl⟩; obtain ⟨r₂, hr₂⟩ := hv (x₀ 2) ⟨2, rfl⟩
    rw [show x₀ 0 = 0 from rfl, vadd_eq_add, add_zero] at hr₁ hr₂
    have hr1_0 : r₁ * v 0 = 1 := by simpa [x₀] using (congrArg (fun z : Euc 2 ↦ z 0) hr₁).symm
    have hr1_1 : r₁ * v 1 = 0 := by simpa [x₀] using (congrArg (fun z : Euc 2 ↦ z 1) hr₁).symm
    have hr2_1 : r₂ * v 1 = 2 := by simpa [x₀] using (congrArg (fun z : Euc 2 ↦ z 1) hr₂).symm
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hr1_1).resolve_left fun h0 ↦ by simp [h0] at hr1_0
    simp [hv1] at hr2_1
  have hnorm_sq (u v : Euc 2) : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hp01 : mtKernel2D (x₀ 0) (x₀ 1) = 1 / 2 := by simp [mtKernel2D, x₀]; norm_num
  have hp02 : mtKernel2D (x₀ 0) (x₀ 2) = 1 / 5 := by simp [mtKernel2D, x₀]; norm_num
  have hp12 : mtKernel2D (x₀ 1) (x₀ 2) = 1 / 6 := by simp [mtKernel2D, hnorm_sq, x₀]; norm_num
  let L0 : StrongDual ℝ (Euc 2) := EuclideanSpace.proj 0
  have hsum_rhs_coord : (∑ i : Fin 3, F x₀ i) 0 = 56 / 3485 := by
    change L0 (∑ i : Fin 3, F x₀ i) = 56 / 3485; rw [map_sum, Fin.sum_univ_three]
    have heval (i : Fin 3) : L0 (F x₀ i) = (motschTadmorWeight mtKernel2D x₀ i / 3) *
        (mtKernel2D (x₀ i) (x₀ 0) * (x₀ 0 0 - x₀ i 0) +
          mtKernel2D (x₀ i) (x₀ 1) * (x₀ 1 0 - x₀ i 0) +
          mtKernel2D (x₀ i) (x₀ 2) * (x₀ 2 0 - x₀ i 0)) := by
      dsimp only [F]; rw [firstOrderRHS_def]
      change (motschTadmorWeight mtKernel2D x₀ i / (3 : ℝ)) *
        L0 (∑ j : Fin 3, (1 * mtKernel2D (x₀ i) (x₀ j)) • (x₀ j - x₀ i)) = _
      rw [map_sum, Fin.sum_univ_three]; simp only [one_mul, map_smul, smul_eq_mul, map_sub]; rfl
    rw [heval 0, heval 1, heval 2]
    have hp10 : mtKernel2D (x₀ 1) (x₀ 0) = 1 / 2 := (hphi_symm _ _).trans hp01
    have hp20 : mtKernel2D (x₀ 2) (x₀ 0) = 1 / 5 := (hphi_symm _ _).trans hp02
    have hp21 : mtKernel2D (x₀ 2) (x₀ 1) = 1 / 6 := (hphi_symm _ _).trans hp12
    have hdiag (k : Fin 3) : mtKernel2D (x₀ k) (x₀ k) = 1 := by simp [mtKernel2D]
    simp only [motschTadmorWeight_def, Fin.sum_univ_three, hdiag, hp01, hp02, hp10, hp12, hp20,
      hp21]
    simp [x₀]; norm_num
  have hsum_rhs_ne : ∑ i : Fin 3, F x₀ i ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun z : Euc 2 ↦ z 0) h0
    rw [hsum_rhs_coord, PiLp.zero_apply] at hc; norm_num at hc
  obtain ⟨x, hx_sol, hx0, -⟩ := existsUnique_firstOrderSol hM hW x₀
  refine ⟨mtKernel2D, x₀, x, hphi_symm, hW, hM, hnoncoll, hsum_rhs_ne, hx_sol, hx0, ?_⟩
  by_contra hconst; push Not at hconst
  obtain ⟨hx_cont, hx_int⟩ :=
    (isFirstOrderSol_iff_integral hM hW.continuous_lam hW.continuous_phi x).mp hx_sol
  have hrhs_c (i : Fin 3) : ContinuousOn (fun s ↦ F (x s) i) (Ici 0) := by
    have hlam_c := ((hW.continuous_lam i).comp_continuousOn (continuousOn_pi.mpr hx_cont)).div_const
      (3 : ℝ)
    have hterm (j : Fin 3) : ContinuousOn
        (fun s ↦ mtKernel2D (x s i) (x s j) • (x s j - x s i)) (Ici 0) :=
      ((hW.continuous_phi i j).comp_continuousOn
        ((hx_cont i).prodMk (hx_cont j))).smul ((hx_cont j).sub (hx_cont i))
    refine (hlam_c.smul (((hterm 0).add (hterm 1)).add (hterm 2))).congr fun s _ ↦ ?_
    dsimp only [F]; rw [firstOrderRHS_def, Fin.sum_univ_three]; simp only [one_mul]; rfl
  let g : ℝ → ℝ := fun s ↦ (∑ i : Fin 3, F (x s) i) 0
  have hsum_c : ContinuousOn (fun s ↦ ∑ i : Fin 3, F (x s) i) (Ici 0) :=
    (((hrhs_c 0).add (hrhs_c 1)).add (hrhs_c 2)).congr fun s _ ↦ by rw [Fin.sum_univ_three]; rfl
  have hg_cont : ContinuousOn g (Ici 0) := L0.continuous.comp_continuousOn hsum_c
  have hnhds : g ⁻¹' Ioi (28 / 3485 : ℝ) ∈ 𝓝[Ici 0] (0 : ℝ) :=
    hg_cont.continuousWithinAt (le_rfl : (0 : ℝ) ∈ Ici 0)
      (Ioi_mem_nhds (by dsimp only [g]; rw [hx0, hsum_rhs_coord]; norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let t₁ := δ / 2; have ht₁_pos : 0 < t₁ := half_pos hδ
  have hg_low : ∀ s ∈ Icc 0 t₁, (28 / 3485 : ℝ) ≤ g s := fun s hs ↦
    le_of_lt (hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (half_lt_self hδ), hs.1⟩)
  have hint_zero : ∫ s in 0..t₁, g s = 0 := by
    have hi_int (i : Fin 3) : IntervalIntegrable (fun s ↦ F (x s) i) volume 0 t₁ :=
      ((hrhs_c i).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁_pos.le
    have hsum_eq : ∑ i : Fin 3, x t₁ i =
        (∑ i : Fin 3, x 0 i) + ∑ i : Fin 3, ∫ s in 0..t₁, F (x s) i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hx_int t₁ ht₁_pos.le i
    have hmean_eq := congrArg ((3 : ℝ) • ·) (hconst t₁ ht₁_pos)
    rw [empiricalMean_def, empiricalMean_def, smul_smul, smul_smul] at hmean_eq
    norm_num at hmean_eq; rw [hmean_eq] at hsum_eq
    have hsum_int : ∑ i : Fin 3, ∫ s in 0..t₁, F (x s) i =
        ∫ s in 0..t₁, ∑ i : Fin 3, F (x s) i := by
      rw [Fin.sum_univ_three, ← intervalIntegral.integral_add (hi_int 0) (hi_int 1),
        ← intervalIntegral.integral_add ((hi_int 0).add (hi_int 1)) (hi_int 2)]
      exact intervalIntegral.integral_congr fun s _ ↦ (Fin.sum_univ_three _).symm
    have hcoord0 := congrArg L0 (add_eq_left.mp (hsum_int ▸ hsum_eq).symm)
    rw [map_zero, ← L0.intervalIntegral_comp_comm
      ((hsum_c.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁_pos.le)] at hcoord0
    exact hcoord0
  have hint_ge : ∫ _s in 0..t₁, (28 / 3485 : ℝ) ≤ ∫ s in 0..t₁, g s :=
    intervalIntegral.integral_mono_on ht₁_pos.le intervalIntegrable_const
      ((hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁_pos.le) hg_low
  rw [hint_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_ge
  linarith [mul_pos ht₁_pos (by norm_num : (0 : ℝ) < 28 / 3485)]

end OpinionFormation

end Papers.arxiv_2510_11334
