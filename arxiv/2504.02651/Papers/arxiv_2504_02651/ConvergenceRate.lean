module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristan Temme, Pawel Wocjan, "Quantized
   Markov Chain Couplings that Prepare Qsamples", arXiv:2504.02651 (v1),
   https://arxiv.org/abs/2504.02651, DOI: https://doi.org/10.22331/q-2025-12-18-1951. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.GramFactorization
public import Papers.arxiv_2504_02651.CompletePositivity

/-!
# Convergence Rate of Quantized Markov Chain Couplings

Formalizes Section 1 Theorem 1 and Section 4 (Equations 50–53, Lemmas 11–16, Proposition 13, and
Theorem 18) of Kristan Temme and Pawel Wocjan, *Quantized Markov Chain Couplings that Prepare
Qsamples* (`arXiv:2504.02651v1`), using standard Lean axioms.

## Source correspondence

- `quantum_journal_version.tex`:
  Section 1, Theorem 1 (lines 108–125) and Section 4 (lines 604–1017).

## Formalization notes

- Lemma 11(2) (`quantum_journal_version.tex`, lines 631–635) omits the coalescence hypothesis;
  `zmodTwoToggleCoupling` gives an ergodic `ZMod 2` tcp-map grand coupling with
  `(quantizedCouplingDual C π)^m (qsampleProj π) ≠ 1`
  (`not_tendsto_quantizedCouplingDual_pow_qsampleProj_zmodTwoToggle`), and
  `tendsto_quantizedCouplingDual_pow_qsampleProj_of_coalescent` proves the repaired statement
  assuming $\forall x\, y, \lim_{m \to \infty} \Pr_{x,y}(\tau_{\mathrm{coal}} > m) = 0$.
- Theorem 18 / Theorem 1 (`quantum_journal_version.tex`, lines 108–125 and 993–1017) states
  $m \ge \frac{1}{2}\log_2(1/(\varepsilon\pi_*)) t_{\mathrm{couple}}$ while its proof (line 1016)
  chooses an integer $\ell$ with $m = \ell t_{\mathrm{couple}}$;
  `quantizedCoupling_convergence_rate` proves the general `Nat.ceil` bound and
  `quantizedCoupling_convergence_rate_of_couplingTime_eq_one` proves the unceiled inequality when
  `couplingTime C = 1`.
-/

public section

namespace Papers.arxiv_2504_02651

open Matrix Finset ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix Topology

variable {Ω : Type*}

private lemma isCPTP_pow [Fintype Ω]
    {Φ : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ} (hΦ : Matrix.IsCPTP Φ) (m : ℕ) :
    Matrix.IsCPTP (Φ ^ m) := by
  induction m with
  | zero => rw [pow_zero, Module.End.one_eq_id]; exact Matrix.isCPTP_id
  | succ k ih => rw [pow_succ']; exact hΦ.comp ih

private lemma isDensityMatrix_of_isCPTP [Fintype Ω]
    {Φ : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ} (hΦ : Matrix.IsCPTP Φ)
    {ρ : Matrix Ω Ω ℂ} (hρ : ρ.IsDensityMatrix) : (Φ ρ).IsDensityMatrix := by
  obtain ⟨hCP, hTP⟩ := (Matrix.isCPTP_def _).mp hΦ
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨hCP.posSemidef hρ.posSemidef, ((Matrix.isTracePreserving_def _).mp hTP ρ).trans hρ.trace⟩

/-! ### 1. Fixed point projector: Lemma 11(1), ZMod 2 counterexample, and repaired Lemma 11(2) -/

/-- Conjugating `B` by `qsampleProj π` yields `(B * qsampleProj π).trace • qsampleProj π`. -/
theorem qsampleProj_mul_mul_qsampleProj [Fintype Ω] (π : Ω → ℝ) (B : Matrix Ω Ω ℂ) :
    qsampleProj π * B * qsampleProj π = (B * qsampleProj π).trace • qsampleProj π := by
  ext x y; simp only [Matrix.mul_apply, Matrix.smul_apply, qsampleProj_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Iterated Hilbert–Schmidt trace duality for `(quantizedCouplingDual C π) ^ m`. -/
theorem trace_quantizedCouplingDual_pow_mul [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (π : Ω → ℝ) (m : ℕ) (A ρ : Matrix Ω Ω ℂ) :
    (((quantizedCouplingDual C π) ^ m) A * ρ).trace =
      (A * ((quantizedCoupling C π) ^ m) ρ).trace := by
  induction m generalizing A ρ with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, trace_quantizedCouplingDual_mul, ih,
      ← mul_apply_eq_comp, ← pow_succ]

/-- **Lemma 11(1)**: the qsample projector `qsampleProj π` reduces `quantizedCoupling C π`. -/
theorem qsampleProj_reduces_quantizedCoupling [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hP : IsColStochastic P) (hπ_pos : IsPositiveProbDist π)
    (m : ℕ) (A : Matrix Ω Ω ℂ) :
    qsampleProj π * (((quantizedCouplingDual C π) ^ m) A) * qsampleProj π =
      qsampleProj π * (((quantizedCouplingDual C π) ^ m) (qsampleProj π * A * qsampleProj π)) *
        qsampleProj π := by
  rw [qsampleProj_mul_mul_qsampleProj, qsampleProj_mul_mul_qsampleProj,
    trace_quantizedCouplingDual_pow_mul, trace_quantizedCouplingDual_pow_mul,
    quantizedCoupling_pow_qsampleProj hC hP hπ_pos m, Matrix.mul_assoc (qsampleProj π * A),
    qsampleProj_mul_self hπ_pos.1, Matrix.trace_mul_cycle, qsampleProj_mul_self hπ_pos.1,
    Matrix.trace_mul_comm]

/-- Toggle grand coupling on `ZMod 2` using common shift `f(x, r) = x + r` and coin `1 / 2`. -/
noncomputable def zmodTwoToggleCoupling : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ :=
  grandCoupling (fun x r : ZMod 2 ↦ x + r) (fun _ ↦ (1 / 2 : ℝ))
/-- Definitional unfolding of `zmodTwoToggleCoupling`. -/
lemma zmodTwoToggleCoupling_def : zmodTwoToggleCoupling =
    grandCoupling (fun x r : ZMod 2 ↦ x + r) (fun _ ↦ (1 / 2 : ℝ)) := by rfl
/-- Entrywise evaluation of `zmodTwoToggleCoupling`. -/
@[simp, grind =]
lemma zmodTwoToggleCoupling_apply (x' y' x y : ZMod 2) :
    zmodTwoToggleCoupling (x', y') (x, y) = if x' - x = y' - y then (1 / 2 : ℝ) else 0 := by
  rw [zmodTwoToggleCoupling_def, grandCoupling_apply, Finset.sum_filter,
    Finset.sum_eq_single (x' - x) (fun r _ hr ↦ by simp [show ¬ (x + r = x' ∧ y + r = y') from
      fun ⟨h1, _⟩ ↦ hr (eq_sub_iff_add_eq'.mpr h1)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [eq_sub_iff_add_eq'.mp rfl, eq_sub_iff_add_eq'.symm]
/-- The uniform reset matrix on `ZMod 2` is column-stochastic. -/
theorem isColStochastic_resetMatrix_uniformZModTwo :
    IsColStochastic (resetMatrix (fun _ : ZMod 2 ↦ (1 / 2 : ℝ))) :=
  isColStochastic_resetMatrix ⟨fun _ ↦ by norm_num, by simp⟩
/-- The uniform distribution on `ZMod 2` is a strictly positive probability distribution. -/
theorem isPositiveProbDist_uniformZModTwo : IsPositiveProbDist (fun _ : ZMod 2 ↦ (1 / 2 : ℝ)) :=
  ⟨⟨fun _ ↦ by norm_num, by simp⟩, fun _ ↦ by norm_num⟩
/-- The uniform distribution on `ZMod 2` is stationary for the uniform reset matrix. -/
theorem isColStationary_resetMatrix_uniformZModTwo :
    IsColStationary (resetMatrix (fun _ : ZMod 2 ↦ (1 / 2 : ℝ))) (fun _ : ZMod 2 ↦ (1 / 2 : ℝ)) :=
  isColStationary_resetMatrix isPositiveProbDist_uniformZModTwo.1
/-- `fun x r : ZMod 2 ↦ x + r` with coin `1 / 2` represents the uniform reset matrix. -/
theorem isRandomMappingRep_zmodTwoToggle :
    IsRandomMappingRep (resetMatrix (fun _ : ZMod 2 ↦ (1 / 2 : ℝ)))
      (fun x r : ZMod 2 ↦ x + r) (fun _ ↦ (1 / 2 : ℝ)) := by
  refine ⟨isPositiveProbDist_uniformZModTwo.1, fun x' x ↦ ?_⟩
  rw [Finset.sum_filter, Finset.sum_eq_single (x' - x) (fun r _ hr ↦ by simp [show x + r ≠ x' from
    fun h ↦ hr (eq_sub_iff_add_eq'.mpr h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [eq_sub_iff_add_eq'.mp rfl]
/-- `zmodTwoToggleCoupling` is a valid Markov chain coupling on `ZMod 2`. -/
theorem isMarkovCoupling_zmodTwoToggleCoupling :
    IsMarkovCoupling (resetMatrix (fun _ : ZMod 2 ↦ (1 / 2 : ℝ))) zmodTwoToggleCoupling :=
  isMarkovCoupling_grandCoupling isRandomMappingRep_zmodTwoToggle
/-- The quantized coupling of `zmodTwoToggleCoupling` on `ZMod 2` is a valid tcp-map. -/
theorem isCPTP_quantizedCoupling_zmodTwoToggleCoupling :
    Matrix.IsCPTP (quantizedCoupling zmodTwoToggleCoupling (fun _ : ZMod 2 ↦ (1 / 2 : ℝ))) :=
  isCPTP_quantizedCoupling_grandCoupling isRandomMappingRep_zmodTwoToggle
    isColStationary_resetMatrix_uniformZModTwo isPositiveProbDist_uniformZModTwo

/-- For `zmodTwoToggleCoupling`, `qsampleProj` is fixed by every iterate of
`quantizedCouplingDual`. -/
theorem quantizedCouplingDual_pow_qsampleProj_zmodTwoToggle (m : ℕ) :
    ((quantizedCouplingDual zmodTwoToggleCoupling (fun _ : ZMod 2 ↦ (1 / 2 : ℝ))) ^ m)
      (qsampleProj (fun _ : ZMod 2 ↦ (1 / 2 : ℝ))) =
      qsampleProj (fun _ : ZMod 2 ↦ (1 / 2 : ℝ)) := by
  let s : ℂ := √(1 / 2 : ℝ); have hs0 : s ≠ 0 := by dsimp [s]; norm_num
  have h1 : quantizedCouplingDual zmodTwoToggleCoupling (fun _ : ZMod 2 ↦ (1 / 2 : ℝ))
      (qsampleProj (fun _ : ZMod 2 ↦ (1 / 2 : ℝ))) =
      qsampleProj (fun _ : ZMod 2 ↦ (1 / 2 : ℝ)) := by
    ext x' y'; rw [quantizedCouplingDual_apply, stationaryInvSqrtDiag_def, stationarySqrtDiag_def,
      Matrix.mul_diagonal, Matrix.diagonal_mul, rawCouplingDual_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.diagonal_mul, zmodTwoToggleCoupling_apply,
      qsampleProj_apply]
    have hsum (x : ZMod 2) : ∑ y : ZMod 2, ((if x' - x = y' - y then (1 / 2 : ℝ) else 0 : ℝ) :
        ℂ) * (s * (s * s) * s) = (1 / 2 : ℂ) * (s * (s * s) * s) := by
      rw [Finset.sum_eq_single (y' - (x' - x)) (fun y _ hy ↦ by simp [show x' - x ≠ y' - y from
        fun h ↦ hy (by rw [h, sub_sub_cancel])]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [sub_sub_cancel]
    change s⁻¹ * (∑ x : ZMod 2, ∑ y : ZMod 2, ((if x' - x = y' - y then (1 / 2 : ℝ) else 0 : ℝ) :
      ℂ) * (s * (s * s) * s)) * s⁻¹ = s * s
    simp_rw [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show s⁻¹ * (2 * ((1 / 2 : ℂ) * (s * (s * s) * s))) * s⁻¹ =
      (s⁻¹ * s) * (s * s) * (s * s⁻¹) by ring, inv_mul_cancel₀ hs0, mul_inv_cancel₀ hs0,
      one_mul, mul_one]
  induction m with | zero => rfl | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, h1]

/-- The uniform qsample projector on `ZMod 2` is not equal to `1`. -/
theorem qsampleProj_uniformZModTwo_ne_one :
    qsampleProj (fun _ : ZMod 2 ↦ (1 / 2 : ℝ)) ≠ (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
  intro h; have h01 := congrFun (congrFun h 0) 1
  simp only [qsampleProj_apply, one_apply_ne (by decide : (0 : ZMod 2) ≠ 1)] at h01
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)] at h01; norm_num at h01

/-- **Lemma 11(2) Counterexample**: without coalescence, `(quantizedCouplingDual C π ^ m) Q` need
not converge to `1`, even for an ergodic chain and a tcp-map grand coupling. -/
theorem not_tendsto_quantizedCouplingDual_pow_qsampleProj_zmodTwoToggle :
    ¬ Filter.Tendsto (fun m ↦ ((quantizedCouplingDual zmodTwoToggleCoupling
      (fun _ : ZMod 2 ↦ (1 / 2 : ℝ))) ^ m) (qsampleProj (fun _ : ZMod 2 ↦ (1 / 2 : ℝ))))
      Filter.atTop (𝓝 1) := by
  simp_rw [quantizedCouplingDual_pow_qsampleProj_zmodTwoToggle]
  exact fun h ↦ qsampleProj_uniformZModTwo_ne_one (tendsto_const_nhds_iff.mp h)

private lemma tendsto_sum_univ {ι α G : Type*} [Fintype ι] [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] {f : ι → α → G} {l : Filter α} {g : ι → G}
    (hf : ∀ i, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i : ι, f i a) l (𝓝 (∑ i : ι, g i)) := by
  classical
  exact (univ : Finset ι).induction (by simp [tendsto_const_nhds])
    fun {i s} hi ih ↦ by simpa [Finset.sum_insert hi] using (hf i).add ih

/-- **Lemma 11(2) Repaired**: under coalescence `∀ x y, coalescenceTail C x y m → 0`, the dual
quantized coupling iterates send `qsampleProj π` to `1`. -/
theorem tendsto_quantizedCouplingDual_pow_qsampleProj_of_coalescent
    [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hπ : IsColStationary P π) (hπ_pos : IsPositiveProbDist π)
    (hcoal : ∀ x y : Ω, Filter.Tendsto (coalescenceTail C x y) Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun m ↦ ((quantizedCouplingDual C π) ^ m) (qsampleProj π)) Filter.atTop (𝓝 1) := by
  let q (m : ℕ) (x' y' : Ω) : ℝ := ∑ x : Ω, ∑ y : Ω, (C ^ m) (x', y') (x, y) * (π x * π y)
  have hq_nn (m : ℕ) (x' y' : Ω) : 0 ≤ q m x' y' := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    mul_nonneg ((hC.pow m).nonneg (x', y') _) (mul_nonneg (hπ_pos.nonneg _) (hπ_pos.nonneg _))
  have hq_row (m : ℕ) (x' : Ω) : ∑ y' : Ω, q m x' y' = π x' := by
    dsimp only [q]; rw [sum_comm]
    have hs : ∑ x : Ω, ∑ y' : Ω, ∑ y : Ω, (C ^ m) (x', y') (x, y) * (π x * π y) =
        ∑ x : Ω, ∑ y : Ω, (P ^ m) x' x * (π x * π y) := sum_congr rfl fun x _ ↦ by
      rw [sum_comm]; exact sum_congr rfl fun y _ ↦ by rw [← sum_mul, (hC.pow m).marginal_fst]
    rw [hs]; simp_rw [← mul_sum, hπ_pos.sum_eq_one, mul_one]; exact (hπ.pow m).apply x'
  have hoff_lim : Filter.Tendsto (fun m ↦ ∑ x' : Ω, ∑ y' ∈ univ.erase x', q m x' y')
      Filter.atTop (𝓝 0) := by
    have hoff_eq (m : ℕ) : (∑ x' : Ω, ∑ y' ∈ univ.erase x', q m x' y') =
        ∑ x : Ω, ∑ y : Ω, coalescenceTail C x y m * (π x * π y) := by
      have hct (x y : Ω) : coalescenceTail C x y m =
          ∑ x' : Ω, ∑ y' ∈ univ.erase x', (C ^ m) (x', y') (x, y) := by
        rw [coalescenceTail_def, sum_filter, Fintype.sum_prod_type]
        exact sum_congr rfl fun _ _ ↦ by
          rw [← sum_filter]; exact sum_congr (by ext y'; simp [ne_comm]) fun _ _ ↦ rfl
      simp_rw [hct, sum_mul, q, show ∀ x' : Ω, (∑ y' ∈ univ.erase x', ∑ x : Ω, ∑ y : Ω,
        (C ^ m) (x', y') (x, y) * (π x * π y)) = ∑ x : Ω, ∑ y : Ω, ∑ y' ∈ univ.erase x',
        (C ^ m) (x', y') (x, y) * (π x * π y) from fun _ ↦
        by rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm]
      rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
    simp_rw [hoff_eq]; rw [show (0 : ℝ) = ∑ _x : Ω, ∑ _y : Ω, (0 : ℝ) by simp]
    exact tendsto_sum_univ fun x ↦ tendsto_sum_univ fun y ↦ by
      simpa using (hcoal x y).mul_const (π x * π y)
  have hraw (x' y' : Ω) : Filter.Tendsto (fun m ↦ q m x' y') Filter.atTop
      (𝓝 (if x' = y' then π x' else 0)) := by
    rcases eq_or_ne x' y' with rfl | hne
    · simp only [↓reduceIte]
      have hdiff (m : ℕ) : π x' - q m x' x' = ∑ y' ∈ univ.erase x', q m x' y' := by
        linarith [add_sum_erase univ (fun y' ↦ q m x' y') (mem_univ x'), hq_row m x']
      exact (((tendsto_const_nhds (x := π x')).sub
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hoff_lim
          (fun m ↦ hdiff m ▸ sum_nonneg fun y' _ ↦ hq_nn m x' y') (fun m ↦ (hdiff m).symm ▸
            single_le_sum (fun u _ ↦ sum_nonneg fun v _ ↦ hq_nn m u v) (mem_univ x')))).congr
        fun m ↦ by ring).trans_eq (congrArg nhds (sub_zero _))
    · simp only [hne, ↓reduceIte]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hoff_lim (fun m ↦
        hq_nn m x' y') (fun m ↦ (single_le_sum (fun v _ ↦ hq_nn m x' v) (mem_erase.mpr
          ⟨hne.symm, mem_univ y'⟩)).trans (single_le_sum (fun u _ ↦ sum_nonneg fun v _ ↦
            hq_nn m u v) (mem_univ x')))
  refine tendsto_pi_nhds.mpr fun x' ↦ tendsto_pi_nhds.mpr fun y' ↦ ?_
  simp_rw [show ∀ m, ((quantizedCouplingDual C π) ^ m) (qsampleProj π) x' y' =
      ((√(π x'))⁻¹ : ℂ) * (q m x' y' : ℂ) * ((√(π y'))⁻¹ : ℂ) from fun m ↦ by
    rw [quantizedCouplingDual_pow_apply hπ_pos, stationarySqrtDiag_mul_qsampleProj_mul
      hπ_pos.nonneg, ← rawCouplingDual_pow, stationaryInvSqrtDiag_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul, rawCouplingDual_pow, rawCouplingDual_apply]
    simp only [q, stationaryProj_apply, Complex.ofReal_sum, Complex.ofReal_mul]]
  refine ((((Complex.continuous_ofReal.tendsto _).comp (hraw x' y')).const_mul
    ((√(π x'))⁻¹ : ℂ)).mul_const ((√(π y'))⁻¹ : ℂ)).trans_eq ?_
  rcases eq_or_ne x' y' with rfl | hne
  · have hsq : (√(π x') : ℂ) * (√(π x') : ℂ) = (π x' : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hπ_pos.nonneg x')
    have hne0 : (√(π x') : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hπ_pos.pos x'))
    simp only [↓reduceIte, Matrix.one_apply_eq]; rw [← hsq]; field_simp [hne0]
  · simp [hne]

/-- **Lemma 11(2) Repaired (complement)**: under coalescence,
`((quantizedCouplingDual C π) ^ m) (qsampleOrthProj π) → 0`. -/
theorem tendsto_quantizedCouplingDual_pow_qsampleOrthProj_of_coalescent
    [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hπ : IsColStationary P π) (hπ_pos : IsPositiveProbDist π)
    (hcoal : ∀ x y : Ω, Filter.Tendsto (coalescenceTail C x y) Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun m ↦ ((quantizedCouplingDual C π) ^ m) (qsampleOrthProj π)) Filter.atTop (𝓝 0) := by
  simp_rw [show ∀ m, ((quantizedCouplingDual C π) ^ m) (qsampleOrthProj π) =
      1 - ((quantizedCouplingDual C π) ^ m) (qsampleProj π) from fun m ↦ by
    rw [qsampleOrthProj_def, map_sub, quantizedCouplingDual_pow_one hC hπ hπ_pos m]]
  have h := (tendsto_const_nhds (x := (1 : Matrix Ω Ω ℂ))).sub
    (tendsto_quantizedCouplingDual_pow_qsampleProj_of_coalescent hC hπ hπ_pos hcoal)
  rwa [sub_self] at h

/-! ### 2. Trace-norm data processing, gentle measurement, and Lemma 12 -/

private lemma traceNorm_sum_le {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix ι κ ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  exact s.induction (by simp) fun {a s} ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma sum_norm_sq_eq_re_dotProduct [Fintype Ω] (v : Ω → ℂ) :
    ∑ x : Ω, ‖v x‖ ^ 2 = RCLike.re (star v ⬝ᵥ v) := by
  rw [dotProduct, map_sum]; exact sum_congr rfl fun x _ ↦ by
    rw [Pi.star_apply, mul_comm (star (v x)), RCLike.star_def, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma norm_dotProduct_le_one [Fintype Ω] {u v : Ω → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) : ‖star v ⬝ᵥ u‖ ≤ 1 := by
  have hsum : ‖star v ⬝ᵥ u‖ ≤ ∑ x : Ω, ‖u x‖ * ‖v x‖ := by
    rw [dotProduct]; refine (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ ?_)
    rw [Pi.star_apply, norm_mul, norm_star, mul_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x ↦ ‖u x‖) (fun x ↦ ‖v x‖)
  rw [sum_norm_sq_eq_re_dotProduct u, sum_norm_sq_eq_re_dotProduct v, hu, hv, RCLike.one_re,
    mul_one] at hcs; exact hsum.trans (by nlinarith)

private lemma star_dotProduct_eq [Fintype Ω] (u v : Ω → ℂ) :
    star (star v ⬝ᵥ u) = star u ⬝ᵥ v := by simp [dotProduct, mul_comm]

private lemma trace_one_sub_vecMulVec_mul [Fintype Ω] [DecidableEq Ω]
    {u v : Ω → ℂ} (hu : star u ⬝ᵥ u = 1) :
    ((1 - Matrix.vecMulVec v (star v)) * Matrix.vecMulVec u (star u)).trace =
      (1 - ‖star v ⬝ᵥ u‖ ^ 2 : ℝ) := by
  rw [sub_mul, Matrix.one_mul, trace_sub, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm u (star u), hu, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v (star u), ← star_dotProduct_eq u v, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]

/-- Trace-norm data processing inequality on Hermitian matrices for quantum channels
(`Matrix.IsCPTP`). -/
theorem traceNorm_le_of_isCPTP [Fintype Ω]
    {Φ : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ} (hΦ : Matrix.IsCPTP Φ)
    {X : Matrix Ω Ω ℂ} (hX : X.IsHermitian) : (Φ X).traceNorm ≤ X.traceNorm := by
  classical
  obtain ⟨hCP, hTP⟩ := (Matrix.isCPTP_def _).mp hΦ
  let U := hX.eigenvectorUnitary
  let dPos : Ω → ℝ := fun i ↦ max (hX.eigenvalues i) 0
  let dNeg : Ω → ℝ := fun i ↦ max (-hX.eigenvalues i) 0
  let mkM (d : Ω → ℝ) : Matrix Ω Ω ℂ :=
    (U : Matrix Ω Ω ℂ) * diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix Ω Ω ℂ)ᴴ
  have htr_map (d : Ω → ℝ) (hd : ∀ i, 0 ≤ d i) : (Φ (mkM d)).traceNorm = ∑ i : Ω, d i := by
    have hpsd : (mkM d).PosSemidef := (PosSemidef.diagonal fun i ↦
      RCLike.ofReal_nonneg.mpr (hd i)).mul_mul_conjTranspose_same (U : Matrix Ω Ω ℂ)
    rw [(hCP.posSemidef hpsd).traceNorm_eq_re_trace, (Matrix.isTracePreserving_def _).mp hTP _]
    dsimp only [mkM]; rw [Matrix.trace_mul_cycle, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem U.2, Matrix.one_mul, trace_diagonal, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hsplit : X = mkM dPos - mkM dNeg := by
    have hspec := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hspec
    rw [show diagonal (RCLike.ofReal ∘ hX.eigenvalues) =
        diagonal (fun i ↦ (dPos i : ℂ)) - diagonal (fun i ↦ (dNeg i : ℂ)) by
      ext i j; rcases eq_or_ne i j with rfl | hij
      · simp [dPos, dNeg, ← Complex.ofReal_sub]
      · simp [hij], Matrix.mul_sub, Matrix.sub_mul] at hspec; exact hspec
  refine (show (Φ X).traceNorm ≤ (Φ (mkM dPos)).traceNorm + (Φ (mkM dNeg)).traceNorm by
      rw [hsplit, map_sub, sub_eq_add_neg]
      exact (Matrix.traceNorm_add_le _ _).trans_eq (by rw [Matrix.traceNorm_neg])).trans_eq ?_
  rw [htr_map dPos fun _ ↦ le_max_right _ _, htr_map dNeg fun _ ↦ le_max_right _ _,
    ← sum_add_distrib, hX.traceNorm_eq_sum_abs_eigenvalues]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (hX.eigenvalues i) with h | h <;>
    simp [dPos, dNeg, h, abs_of_nonneg, abs_of_nonpos]

/-- Trace norm of a rank-one matrix `|p⟩⟨q|` is bounded by `‖p‖₂ ‖q‖₂`. -/
theorem traceNorm_vecMulVec_le [Fintype Ω] (p q : Ω → ℂ) :
    (Matrix.vecMulVec p (star q)).traceNorm ≤
      √(RCLike.re (star p ⬝ᵥ p)) * √(RCLike.re (star q ⬝ᵥ q)) := by
  classical
  obtain ⟨U, hU, hUA⟩ := Matrix.exists_unitary_mul_posSemidef (Matrix.vecMulVec p (star q))
  have htr : (U * Matrix.vecMulVec p (star q)).trace = star q ⬝ᵥ (U *ᵥ p) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
      dotProduct, mulVec]
    exact sum_congr rfl fun x _ ↦ by simp_rw [← mul_assoc]; rw [← sum_mul]; ring
  have hnorm_Up : ∑ x : Ω, ‖(U *ᵥ p) x‖ ^ 2 = RCLike.re (star p ⬝ᵥ p) := by
    rw [sum_norm_sq_eq_re_dotProduct (U *ᵥ p), star_mulVec, dotProduct_mulVec, vecMul_vecMul,
      ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU, Matrix.vecMul_one]
  have hcs : (∑ x : Ω, ‖(U *ᵥ p) x‖ * ‖q x‖) ^ 2 ≤
      RCLike.re (star p ⬝ᵥ p) * RCLike.re (star q ⬝ᵥ q) := by
    rw [← hnorm_Up, ← sum_norm_sq_eq_re_dotProduct q]
    exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun x ↦ ‖(U *ᵥ p) x‖) (fun x ↦ ‖q x‖)
  have hle : RCLike.re (star q ⬝ᵥ (U *ᵥ p)) ≤ ∑ x : Ω, ‖(U *ᵥ p) x‖ * ‖q x‖ := by
    refine (RCLike.re_le_norm _).trans ?_; rw [dotProduct]
    exact (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ by
      rw [Pi.star_apply, norm_mul, norm_star, mul_comm])
  rw [← Matrix.traceNorm_unitary_mul ⟨U, hU⟩, hUA.traceNorm_eq_re_trace, htr]
  exact (hle.trans (Real.le_sqrt_of_sq_le hcs)).trans_eq (Real.sqrt_mul
    (by rw [← hnorm_Up]; exact sum_nonneg fun _ _ ↦ sq_nonneg _) _)

private lemma gentleMeasurement_pure [Fintype Ω] [DecidableEq Ω]
    {u v : Ω → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    (1 / 2 : ℝ) * (Matrix.vecMulVec u (star u) - Matrix.vecMulVec v (star v)).traceNorm ≤
      √(RCLike.re ((1 - Matrix.vecMulVec v (star v)) * Matrix.vecMulVec u (star u)).trace) := by
  let α := star v ⬝ᵥ u; let ζ : ℂ := if α = 0 then 1 else α / (‖α‖ : ℂ)
  have ⟨hζ_sq, hζ_align⟩ : ζ * star ζ = 1 ∧ star ζ * α = (‖α‖ : ℂ) := by
    dsimp only [ζ]; split_ifs with h0
    · simp [h0]
    · have hn : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hmc : α * starRingEnd ℂ α = (‖α‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp only [RCLike.star_def, map_div₀, Complex.conj_ofReal]
      exact ⟨by rw [div_mul_div_comm, hmc]; field_simp [hn],
        by rw [div_mul_eq_mul_div, mul_comm _ α, hmc]; field_simp [hn]⟩
  let v' : Ω → ℂ := ζ • v
  have hv'_outer : Matrix.vecMulVec v' (star v') = Matrix.vecMulVec v (star v) := by
    ext x y; simp only [v', vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
    rw [mul_mul_mul_comm, hζ_sq, one_mul]
  have hdot_v' (w : Ω → ℂ) : star v' ⬝ᵥ w = star ζ * (star v ⬝ᵥ w) := by
    simp only [v', dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hv'_dot : star v' ⬝ᵥ v' = 1 := by
    rw [hdot_v', dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_comm (star ζ) ζ, hζ_sq, one_mul, hv]
  have hv'u : star v' ⬝ᵥ u = (‖α‖ : ℂ) := (hdot_v' u).trans hζ_align
  have huv' : star u ⬝ᵥ v' = (‖α‖ : ℂ) := by
    rw [← star_dotProduct_eq u v', hv'u, RCLike.star_def, Complex.conj_ofReal]
  have hmat_id : Matrix.vecMulVec u (star u) - Matrix.vecMulVec v' (star v') = (1 / 2 : ℂ) •
      (Matrix.vecMulVec (u + v') (star (u - v')) + Matrix.vecMulVec (u - v') (star (u + v'))) := by
    ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.add_apply, Pi.sub_apply, Pi.star_apply, smul_eq_mul, star_add, star_sub]; ring
  have hp_norm : RCLike.re (star (u + v') ⬝ᵥ (u + v')) = 2 * (1 + ‖α‖) := by
    rw [show star (u + v') ⬝ᵥ (u + v') = star u ⬝ᵥ u + star u ⬝ᵥ v' + star v' ⬝ᵥ u +
        star v' ⬝ᵥ v' by simp only [dotProduct, Pi.star_apply, Pi.add_apply, star_add,
          add_mul, mul_add, sum_add_distrib]; ring, hu, huv', hv'u, hv'_dot]; simp; ring
  have hm_norm : RCLike.re (star (u - v') ⬝ᵥ (u - v')) = 2 * (1 - ‖α‖) := by
    rw [show star (u - v') ⬝ᵥ (u - v') = star u ⬝ᵥ u - star u ⬝ᵥ v' - star v' ⬝ᵥ u +
        star v' ⬝ᵥ v' by simp only [dotProduct, Pi.star_apply, Pi.sub_apply, star_sub,
          sub_mul, mul_sub, sum_sub_distrib]; ring, hu, huv', hv'u, hv'_dot]; simp; ring
  have htn1 := traceNorm_vecMulVec_le (u + v') (u - v')
  have htn2 := traceNorm_vecMulVec_le (u - v') (u + v')
  rw [hp_norm, hm_norm] at htn1 htn2; have hα_le := norm_dotProduct_le_one hu hv
  have hprod_sqrt : √(2 * (1 + ‖α‖)) * √(2 * (1 - ‖α‖)) = 2 * √(1 - ‖α‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * (1 + ‖α‖) * (2 * (1 - ‖α‖)) =
      2 ^ 2 * (1 - ‖α‖ ^ 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  calc (1 / 2 : ℝ) * (Matrix.vecMulVec u (star u) - Matrix.vecMulVec v (star v)).traceNorm
      = (1 / 4 : ℝ) * (Matrix.vecMulVec (u + v') (star (u - v')) +
          Matrix.vecMulVec (u - v') (star (u + v'))).traceNorm := by
        rw [← hv'_outer, hmat_id, Matrix.traceNorm_smul]; norm_num [← mul_assoc]
    _ ≤ (1 / 4 : ℝ) * (√(2 * (1 + ‖α‖)) * √(2 * (1 - ‖α‖)) + √(2 * (1 - ‖α‖)) *
          √(2 * (1 + ‖α‖))) := mul_le_mul_of_nonneg_left
        ((Matrix.traceNorm_add_le _ _).trans (add_le_add htn1 htn2)) (by norm_num)
    _ = √(RCLike.re ((1 - Matrix.vecMulVec v (star v)) * Matrix.vecMulVec u (star u)).trace) := by
        rw [mul_comm (√(2 * (1 - ‖α‖))), hprod_sqrt, trace_one_sub_vecMulVec_mul hu,
          RCLike.re_eq_complex_re, Complex.ofReal_re]; ring

/-- **Rank-one gentle measurement lemma**: for any density matrix `ρ` and unit vector `v`,
`1 / 2 * ‖ρ - |v⟩⟨v|‖₁ ≤ √(Re Tr((I - |v⟩⟨v|) ρ))`. -/
theorem gentleMeasurement_rankOne [Fintype Ω] [DecidableEq Ω]
    {ρ : Matrix Ω Ω ℂ} (hρ : ρ.IsDensityMatrix) {v : Ω → ℂ} (hv : star v ⬝ᵥ v = 1) :
    (1 / 2 : ℝ) * (ρ - Matrix.vecMulVec v (star v)).traceNorm ≤
      √(RCLike.re ((1 - Matrix.vecMulVec v (star v)) * ρ).trace) := by
  let U := hρ.isHermitian.eigenvectorUnitary; let p := hρ.isHermitian.eigenvalues
  let u : Ω → Ω → ℂ := fun i x ↦ (U : Matrix Ω Ω ℂ) x i
  have hp_nn := hρ.posSemidef.eigenvalues_nonneg
  have hp_sum : ∑ i : Ω, p i = 1 := by
    have htr := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.re_trace, map_sum] at htr; simpa [p] using htr.symm
  have hu (i : Ω) : star (u i) ⬝ᵥ u i = 1 := by
    simpa [u, dotProduct, Matrix.mul_apply, conjTranspose_apply] using show
      ((U : Matrix Ω Ω ℂ)ᴴ * (U : Matrix Ω Ω ℂ)) i i = 1 by
        rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2, one_apply_eq]
  have hρ_eq : ρ = ∑ i : Ω, (p i : ℂ) • Matrix.vecMulVec (u i) (star (u i)) := by
    have hspec := hρ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hspec
    ext x y; conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, u, p]; exact sum_congr rfl fun _ _ ↦ by ring
  let P_v := Matrix.vecMulVec v (star v)
  let δ : Ω → ℝ := fun i ↦ RCLike.re ((1 - P_v) * Matrix.vecMulVec (u i) (star (u i))).trace
  have hδ_nn (i : Ω) : 0 ≤ δ i := by
    dsimp only [δ]; rw [trace_one_sub_vecMulVec_mul (hu i), RCLike.re_eq_complex_re,
      Complex.ofReal_re]
    have := norm_dotProduct_le_one (hu i) hv; nlinarith [norm_nonneg (star v ⬝ᵥ u i)]
  have hδ_sum : ∑ i : Ω, p i * δ i = RCLike.re ((1 - P_v) * ρ).trace := by
    conv_rhs => rw [hρ_eq, Matrix.mul_sum, trace_sum, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, trace_smul, smul_eq_mul,
      RCLike.re_eq_complex_re, Complex.re_ofReal_mul]; rfl
  have hsub : ρ - P_v = ∑ i : Ω, (p i : ℂ) • (Matrix.vecMulVec (u i) (star (u i)) - P_v) := by
    simp_rw [smul_sub, sum_sub_distrib, ← hρ_eq, ← sum_smul, ← Complex.ofReal_sum, hp_sum,
      Complex.ofReal_one, one_smul]
  have htri : (1 / 2 : ℝ) * (ρ - P_v).traceNorm ≤ ∑ i : Ω, p i * √(δ i) := by
    refine (mul_le_mul_of_nonneg_left (hsub ▸ traceNorm_sum_le univ _) (by norm_num)).trans ?_
    rw [mul_sum]; refine sum_le_sum fun i _ ↦ ?_
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hp_nn i), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (gentleMeasurement_pure (hu i) hv) (hp_nn i)
  have hcs : (∑ i : Ω, p i * √(δ i)) ^ 2 ≤ RCLike.re ((1 - P_v) * ρ).trace := by
    rw [show ∑ i : Ω, p i * √(δ i) = ∑ i : Ω, √(p i) * (√(p i) * √(δ i)) from
      sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hp_nn i)]]
    refine (Finset.sum_mul_sq_le_sq_mul_sq univ (fun i ↦ √(p i))
      (fun i ↦ √(p i) * √(δ i))).trans_eq ?_
    have hs1 : ∑ i : Ω, √(p i) ^ 2 = ∑ i : Ω, p i :=
      sum_congr rfl fun i _ ↦ Real.sq_sqrt (hp_nn i)
    have hs2 : ∑ i : Ω, (√(p i) * √(δ i)) ^ 2 = ∑ i : Ω, p i * δ i :=
      sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i), Real.sq_sqrt (hδ_nn i)]
    rw [hs1, hs2, hp_sum, one_mul, hδ_sum]
  exact htri.trans (Real.le_sqrt_of_sq_le hcs)

/-- Uniqueness of the qsample fixed point among density matrices under coalescence. -/
theorem eq_qsampleProj_of_quantizedCoupling_eq [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hπ : IsColStationary P π) (hπ_pos : IsPositiveProbDist π)
    (hcoal : ∀ x y : Ω, Filter.Tendsto (coalescenceTail C x y) Filter.atTop (𝓝 0))
    {ρ : Matrix Ω Ω ℂ} (hρ : ρ.IsDensityMatrix) (hfix : quantizedCoupling C π ρ = ρ) :
    ρ = qsampleProj π := by
  have hfix_pow (m : ℕ) : ((quantizedCoupling C π) ^ m) ρ = ρ := by
    induction m with | zero => rfl | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
  have htr_lim : Filter.Tendsto (fun m ↦
      (((quantizedCouplingDual C π) ^ m) (qsampleOrthProj π) * ρ).trace) Filter.atTop (𝓝 0) := by
    have hlim := tendsto_quantizedCouplingDual_pow_qsampleOrthProj_of_coalescent hC hπ hπ_pos hcoal
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [show (0 : ℂ) = ∑ _x : Ω, ∑ _y : Ω, (0 : ℂ) * ρ _y _x by simp]
    exact tendsto_sum_univ fun x ↦ tendsto_sum_univ fun y ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim x) y)).mul_const _
  have htr0 : (qsampleOrthProj π * ρ).trace = 0 := tendsto_const_nhds_iff.mp
    (htr_lim.congr fun m ↦ by rw [trace_quantizedCouplingDual_pow_mul, hfix_pow])
  have hgm := gentleMeasurement_rankOne hρ (dotProduct_qsampleVec_self hπ_pos.1)
  rw [← qsampleProj_def, ← qsampleOrthProj_def, htr0, RCLike.zero_re, Real.sqrt_zero] at hgm
  exact sub_eq_zero.mp (Matrix.traceNorm_eq_zero_iff.mp
    (le_antisymm (by linarith) (Matrix.traceNorm_nonneg _)))

/-- **Lemma 12**: if `Re Tr(Q⊥ T^m(ρ₀)) ≤ ε` and `0 ≤ ε`, then `(1 / 2) ‖T^k(ρ₀) - Q‖₁ ≤ √ε`
for all `k ≥ m`. -/
theorem traceNorm_quantizedCoupling_pow_sub_qsampleProj_le [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hTCP : Matrix.IsCPTP (quantizedCoupling C π))
    (hC : IsMarkovCoupling P C) (hP : IsColStochastic P) (hπ_pos : IsPositiveProbDist π)
    {ρ₀ : Matrix Ω Ω ℂ} (hρ₀ : ρ₀.IsDensityMatrix) {m : ℕ} {ε : ℝ}
    (hε : RCLike.re (qsampleOrthProj π * ((quantizedCoupling C π) ^ m) ρ₀).trace ≤ ε)
    (hε_nonneg : 0 ≤ ε) {k : ℕ} (hk : m ≤ k) :
    (1 / 2 : ℝ) * (((quantizedCoupling C π) ^ k) ρ₀ - qsampleProj π).traceNorm ≤ √ε := by
  let ρm := ((quantizedCoupling C π) ^ m) ρ₀
  have hρm : ρm.IsDensityMatrix := isDensityMatrix_of_isCPTP (isCPTP_pow hTCP m) hρ₀
  have hd_le : (((quantizedCoupling C π) ^ k) ρ₀ - qsampleProj π).traceNorm ≤
      (ρm - qsampleProj π).traceNorm := by
    rw [show ((quantizedCoupling C π) ^ k) ρ₀ - qsampleProj π =
        ((quantizedCoupling C π) ^ (k - m)) (ρm - qsampleProj π) by
      rw [map_sub, ← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hk,
        quantizedCoupling_pow_qsampleProj hC hP hπ_pos (k - m)]]
    exact traceNorm_le_of_isCPTP (isCPTP_pow hTCP (k - m))
      (hρm.isHermitian.sub (isHermitian_qsampleProj π))
  have hgm := gentleMeasurement_rankOne hρm (dotProduct_qsampleVec_self hπ_pos.1)
  rw [← qsampleProj_def, ← qsampleOrthProj_def] at hgm
  have hre_nn : 0 ≤ RCLike.re (qsampleOrthProj π * ρm).trace := by
    by_contra hneg; push Not at hneg; rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hgm
    have := Matrix.traceNorm_nonneg (ρm - qsampleProj π)
    have heq : ρm = qsampleProj π := sub_eq_zero.mp (Matrix.traceNorm_eq_zero_iff.mp (by linarith))
    rw [heq, qsampleOrthProj_mul_qsampleProj hπ_pos.1, trace_zero, RCLike.zero_re] at hneg
    exact lt_irrefl 0 hneg
  have hhalf := (mul_le_mul_of_nonneg_left hd_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hgm
  exact (Real.le_sqrt (mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)) hε_nonneg).mpr
    ((pow_le_pow_left₀ (mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)) hhalf 2).trans
      ((Real.sq_sqrt hre_nn).le.trans hε))

/-! ### 3. Edge states, elementary Laplacians, Proposition 13, and Lemmas 14–16 -/

/-- The edge state vector `|-_{x, y}⟩ = (1 / √2) (|x⟩ - |y⟩)` in `ℂ^Ω`. -/
noncomputable def edgeState [DecidableEq Ω] (x y : Ω) : Ω → ℂ :=
  fun z ↦ ((1 / √2 : ℝ) : ℂ) * ((if z = x then (1 : ℂ) else 0) - (if z = y then 1 else 0))
/-- Definitional unfolding of `edgeState`. -/
lemma edgeState_def [DecidableEq Ω] (x y : Ω) : edgeState x y = fun z ↦
    ((1 / √2 : ℝ) : ℂ) * ((if z = x then (1 : ℂ) else 0) - (if z = y then 1 else 0)) := by rfl
/-- Coordinate evaluation of `edgeState`. -/
@[simp, grind =]
lemma edgeState_apply [DecidableEq Ω] (x y z : Ω) : edgeState x y z =
    ((1 / √2 : ℝ) : ℂ) * ((if z = x then (1 : ℂ) else 0) - (if z = y then 1 else 0)) := by rfl
/-- The edge state vector is real-valued and invariant under `star`. -/
lemma star_edgeState [DecidableEq Ω] (x y : Ω) : star (edgeState x y) = edgeState x y := by
  ext z; simp only [Pi.star_apply, edgeState_apply, star_mul', star_sub, RCLike.star_def,
    Complex.conj_ofReal]; split_ifs <;> simp [mul_comm]

/-- The elementary graph Laplacian `|-_{x, y}⟩⟨-_{x, y}|`. -/
noncomputable def elemLaplacian [DecidableEq Ω] (x y : Ω) : Matrix Ω Ω ℂ :=
  Matrix.vecMulVec (edgeState x y) (star (edgeState x y))
/-- Definitional unfolding of `elemLaplacian`. -/
lemma elemLaplacian_def [DecidableEq Ω] (x y : Ω) :
    elemLaplacian x y = Matrix.vecMulVec (edgeState x y) (star (edgeState x y)) := by rfl
/-- Entrywise evaluation of `elemLaplacian`. -/
@[simp, grind =]
lemma elemLaplacian_apply [DecidableEq Ω] (x y u v : Ω) :
    elemLaplacian x y u v =
      (1 / 2 : ℂ) * (((if u = x then (1 : ℂ) else 0) - (if u = y then 1 else 0)) *
        ((if v = x then (1 : ℂ) else 0) - (if v = y then 1 else 0))) := by
  rw [elemLaplacian_def, vecMulVec_apply, star_edgeState, edgeState_apply, edgeState_apply,
    mul_mul_mul_comm, show ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = (1 / 2 : ℂ) by
      rw [← Complex.ofReal_mul, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num]
/-- Matrix-unit expansion `|-_{x, y}⟩⟨-_{x, y}| = (1/2) (|x⟩⟨x| - |x⟩⟨y| - |y⟩⟨x| + |y⟩⟨y|)`. -/
lemma elemLaplacian_eq_half_sub_single [DecidableEq Ω] (x y : Ω) :
    elemLaplacian x y = (1 / 2 : ℂ) • (Matrix.single x x (1 : ℂ) - Matrix.single x y 1 -
      Matrix.single y x 1 + Matrix.single y y 1) := by
  ext u v; rw [elemLaplacian_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single, of_apply]; split_ifs <;> grind
/-- Self-loop elementary Laplacians vanish: `elemLaplacian x x = 0`. -/
lemma elemLaplacian_self [DecidableEq Ω] (x : Ω) : elemLaplacian x x = 0 := by ext u v; simp
/-- The trace of `elemLaplacian x y` is `1` if `x ≠ y` and `0` if `x = y`. -/
lemma trace_elemLaplacian [Fintype Ω] [DecidableEq Ω] (x y : Ω) :
    (elemLaplacian x y).trace = if x ≠ y then (1 : ℂ) else 0 := by
  rw [elemLaplacian_eq_half_sub_single, trace_smul, trace_add, trace_sub, trace_sub,
    Matrix.trace_single_eq_same, Matrix.trace_single_eq_same]
  rcases eq_or_ne x y with rfl | hne
  · simp [Matrix.trace_single_eq_same]
  · simp [hne, Matrix.trace_single_eq_of_ne x y _ hne,
      Matrix.trace_single_eq_of_ne y x _ hne.symm]; norm_num
/-- Every elementary Laplacian `elemLaplacian x y` is positive semidefinite. -/
lemma posSemidef_elemLaplacian [Finite Ω] [DecidableEq Ω] (x y : Ω) :
    (elemLaplacian x y).PosSemidef := posSemidef_vecMulVec_self_star (edgeState x y)

private lemma sum_smul_elemLaplacian_apply [Fintype Ω] [DecidableEq Ω]
    (f : Ω → Ω → ℂ) (u v : Ω) :
    (∑ a : Ω, ∑ b : Ω, f a b • elemLaplacian a b) u v = (1 / 2 : ℂ) *
      ((if u = v then ∑ b : Ω, f u b else 0) - f u v - f v u +
        if u = v then ∑ a : Ω, f a u else 0) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, elemLaplacian_apply, smul_eq_mul]
  have hdiag (g : Ω → Ω → ℂ) : (∑ a : Ω, ∑ b : Ω, g a b * ((if u = a then 1 else 0) *
      (if v = a then 1 else 0))) = if u = v then ∑ b : Ω, g u b else 0 := by
    rw [sum_eq_single u (fun _ _ h ↦ sum_eq_zero fun _ _ ↦ by simp [h.symm])
      (fun h ↦ absurd (mem_univ u) h)]; rcases eq_or_ne u v with rfl | huv <;> simp [*, eq_comm]
  have h3 (p q : Ω) : (∑ a : Ω, ∑ b : Ω, f a b * ((if p = a then 1 else 0) *
      (if q = b then 1 else 0))) = f p q := by
    rw [sum_eq_single p (fun _ _ h ↦ sum_eq_zero fun _ _ ↦ by simp [h.symm])
      (fun h ↦ absurd (mem_univ p) h), sum_eq_single q (fun _ _ h ↦ by simp [h.symm])
      (fun h ↦ absurd (mem_univ q) h)]; simp
  have h2 : (∑ a : Ω, ∑ b : Ω, f a b * ((if u = b then 1 else 0) * (if v = b then 1 else 0))) =
      if u = v then ∑ a : Ω, f a u else 0 := sum_comm.trans (hdiag fun a b ↦ f b a)
  have h4 : (∑ a : Ω, ∑ b : Ω, f a b * ((if u = b then 1 else 0) * (if v = a then 1 else 0))) =
      f v u := by rw [← h3 v u]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  simp_rw [show ∀ a b : Ω, f a b * ((1 / 2 : ℂ) * (((if u = a then (1 : ℂ) else 0) -
      (if u = b then 1 else 0)) * ((if v = a then (1 : ℂ) else 0) - (if v = b then 1 else 0)))) =
      (1 / 2 : ℂ) * (f a b * ((if u = a then 1 else 0) * (if v = a then 1 else 0)) -
      f a b * ((if u = a then 1 else 0) * (if v = b then 1 else 0)) - f a b *
      ((if u = b then 1 else 0) * (if v = a then 1 else 0)) + f a b * ((if u = b then 1 else 0) *
      (if v = b then 1 else 0))) from fun _ _ ↦ by ring, ← mul_sum, sum_add_distrib,
    sum_sub_distrib, hdiag f, h3 u v, h4, h2]

/-- **Proposition 13**: `D^{1/2} Q⊥ D^{1/2} = ∑ x, ∑ y, π_x π_y |-_{x,y}⟩⟨-_{x,y}|`. -/
theorem stationarySqrtDiag_mul_qsampleOrthProj_mul [Fintype Ω] [DecidableEq Ω]
    {π : Ω → ℝ} (hπ : IsProbDist π) :
    stationarySqrtDiag π * qsampleOrthProj π * stationarySqrtDiag π =
      ∑ x : Ω, ∑ y : Ω, (π x * π y : ℂ) • elemLaplacian x y := by
  rw [qsampleOrthProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    stationarySqrtDiag_mul_self hπ.nonneg, stationarySqrtDiag_mul_qsampleProj_mul hπ.nonneg]
  ext u v; rw [sum_smul_elemLaplacian_apply]
  have hsum_pi : ∑ x : Ω, (π x : ℂ) = 1 := by exact_mod_cast hπ.sum_eq_one
  simp only [Matrix.sub_apply, stationaryDiag_apply, stationaryProj_apply, ← mul_sum, ← sum_mul,
    hsum_pi, mul_one, one_mul]
  split_ifs <;> ring

/-- **Lemma 14**: `rawCouplingDual C` preserves the cone of elementary graph Laplacians. -/
theorem rawCouplingDual_elemLaplacian [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : IsMarkovCoupling P C) (x y : Ω) :
    rawCouplingDual C (elemLaplacian x y) =
      ∑ x' : Ω, ∑ y' : Ω, (C (x', y') (x, y) : ℂ) • elemLaplacian x' y' := by
  ext u v
  rw [elemLaplacian_eq_half_sub_single, map_smul, map_add, map_sub, map_sub, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, smul_eq_mul, sum_smul_elemLaplacian_apply]
  have hsingle (a b : Ω) : rawCouplingDual C (Matrix.single a b (1 : ℂ)) u v =
      (C (u, v) (a, b) : ℂ) := by
    simpa [choiMatrix_apply] using choiMatrix_rawCouplingDual_apply C a u b v
  have hCxx : (C (u, v) (x, x) : ℂ) = if u = v then ∑ y' : Ω, (C (u, y') (x, y) : ℂ) else 0 := by
    rcases eq_or_ne u v with rfl | huv
    · simp only [↓reduceIte, ← Complex.ofReal_sum]
      exact_mod_cast (hC.diag_eq u x).trans (hC.marginal_fst u x y).symm
    · simp [huv, hC.diag_offDiag_eq_zero u v x huv]
  have hCyy : (C (u, v) (y, y) : ℂ) = if u = v then ∑ x' : Ω, (C (x', u) (x, y) : ℂ) else 0 := by
    rcases eq_or_ne u v with rfl | huv
    · simp only [↓reduceIte, ← Complex.ofReal_sum]
      exact_mod_cast (hC.diag_eq u y).trans (hC.marginal_snd u x y).symm
    · simp [huv, hC.diag_offDiag_eq_zero u v y huv]
  rw [hsingle x x, hsingle x y, hsingle y x, hsingle y y, hCxx, hCyy,
    show (C (u, v) (y, x) : ℂ) = (C (v, u) (x, y) : ℂ) by exact_mod_cast hC.symm u v y x]

/-- Iterated action of `rawCouplingDual C` on `elemLaplacian x y`. -/
lemma rawCouplingDual_pow_elemLaplacian [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : IsMarkovCoupling P C) (m : ℕ) (x y : Ω) :
    ((rawCouplingDual C) ^ m) (elemLaplacian x y) =
      ∑ x' : Ω, ∑ y' : Ω, ((C ^ m) (x', y') (x, y) : ℂ) • elemLaplacian x' y' := by
  rw [rawCouplingDual_pow]; exact rawCouplingDual_elemLaplacian (hC.pow m) x y

/-- **Lemma 15**: `Tr(((rawCouplingDual C) ^ m) (|-_{x,y}⟩⟨-_{x,y}|)) = Pr_{x,y}(τ_coal > m)`. -/
theorem trace_rawCouplingDual_pow_elemLaplacian [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : IsMarkovCoupling P C) (m : ℕ) (x y : Ω) :
    (((rawCouplingDual C) ^ m) (elemLaplacian x y)).trace = (coalescenceTail C x y m : ℂ) := by
  rw [rawCouplingDual_pow_elemLaplacian hC m x y]
  simp only [trace_sum, trace_smul, smul_eq_mul, trace_elemLaplacian, mul_ite, mul_one, mul_zero]
  rw [coalescenceTail_def, sum_filter, Fintype.sum_prod_type, Complex.ofReal_sum]
  exact sum_congr rfl fun x' _ ↦ by
    rw [Complex.ofReal_sum]; exact sum_congr rfl fun y' _ ↦ by split_ifs <;> simp

/-- Trace Cauchy–Schwarz inequality for positive semidefinite matrices:
`Re Tr(A B) ≤ Re Tr(A) * Re Tr(B)`. -/
theorem re_trace_posSemidef_mul_le [Fintype Ω] {A B : Matrix Ω Ω ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    RCLike.re (A * B).trace ≤ RCLike.re A.trace * RCLike.re B.trace := by
  obtain ⟨X, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  obtain ⟨Y, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hB
  let M : Matrix Ω Ω ℂ := X * Yᴴ
  have hcyc : (Xᴴ * X * (Yᴴ * Y)).trace = (M * Mᴴ).trace := by
    rw [Matrix.mul_assoc Xᴴ, Matrix.trace_mul_comm]; simp [M, Matrix.mul_assoc]
  have hre_M : RCLike.re (M * Mᴴ).trace = ∑ i : Ω, ∑ j : Ω, ‖M i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum]
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hre_conj (Z : Matrix Ω Ω ℂ) :
      RCLike.re (Zᴴ * Z).trace = ∑ i : Ω, ∑ k : Ω, ‖Z i k‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum]
    rw [sum_comm]; refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (star (Z i k)), RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  rw [hcyc, hre_M, hre_conj X, hre_conj Y]
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
    (show ‖M i j‖ ≤ ∑ k : Ω, ‖X i k‖ * ‖Y j k‖ by
      simp only [M, Matrix.mul_apply, conjTranspose_apply]
      exact (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ by rw [norm_mul, norm_star])) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq univ (fun k ↦ ‖X i k‖) (fun k ↦ ‖Y j k‖))).trans_eq ?_
  rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm

/-- **Lemma 16**: `Re Tr(Q⊥ T^m(ρ₀)) ≤ (1 / π_*) Pr_max(τ_coal > m)`. -/
theorem re_trace_qsampleOrthProj_mul_quantizedCoupling_pow_le
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hπ_pos : IsPositiveProbDist π)
    {ρ₀ : Matrix Ω Ω ℂ} (hρ₀ : ρ₀.IsDensityMatrix) (m : ℕ) :
    RCLike.re (qsampleOrthProj π * ((quantizedCoupling C π) ^ m) ρ₀).trace ≤
      (1 / minStationary π) * maxCoalescenceTail C m := by
  let A := ((rawCouplingDual C) ^ m)
    (stationarySqrtDiag π * qsampleOrthProj π * stationarySqrtDiag π)
  let B := stationaryInvSqrtDiag π * ρ₀ * stationaryInvSqrtDiag π
  have htr_eq : (qsampleOrthProj π * ((quantizedCoupling C π) ^ m) ρ₀).trace = (A * B).trace := by
    rw [← trace_quantizedCouplingDual_pow_mul, quantizedCouplingDual_pow_apply hπ_pos,
      ← rawCouplingDual_pow, Matrix.mul_assoc (stationaryInvSqrtDiag π * A),
      Matrix.mul_assoc (stationaryInvSqrtDiag π), Matrix.trace_mul_comm (stationaryInvSqrtDiag π)]
    simp only [B, Matrix.mul_assoc]
  have hA_eq : A = ∑ x : Ω, ∑ y : Ω, (π x * π y : ℂ) • ((rawCouplingDual C) ^ m)
      (elemLaplacian x y) := by
    dsimp only [A]; rw [stationarySqrtDiag_mul_qsampleOrthProj_mul hπ_pos.1, map_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [map_sum]; exact sum_congr rfl fun _ _ ↦ map_smul _ _ _
  have hA_psd : A.PosSemidef := by
    rw [hA_eq]; refine posSemidef_sum univ fun x _ ↦ posSemidef_sum univ fun y _ ↦ ?_
    rw [rawCouplingDual_pow_elemLaplacian hC m x y]; simp_rw [smul_sum]
    refine posSemidef_sum univ fun x' _ ↦ posSemidef_sum univ fun y' _ ↦ ?_
    rw [smul_smul, show ((π x * π y : ℂ) * ((C ^ m) (x', y') (x, y) : ℂ)) =
        ((π x * π y * (C ^ m) (x', y') (x, y) : ℝ) : ℂ) by push_cast; ring, Complex.coe_smul]
    exact (posSemidef_elemLaplacian x' y').smul (mul_nonneg (mul_nonneg (hπ_pos.nonneg x)
      (hπ_pos.nonneg y)) ((hC.pow m).nonneg (x', y') (x, y)))
  have hB_psd : B.PosSemidef := by
    have h := hρ₀.posSemidef.mul_mul_conjTranspose_same (stationaryInvSqrtDiag π)
    rwa [conjTranspose_stationaryInvSqrtDiag] at h
  have hA_tr : RCLike.re A.trace ≤ maxCoalescenceTail C m := by
    rw [hA_eq, trace_sum]
    simp_rw [trace_sum, trace_smul, smul_eq_mul, trace_rawCouplingDual_pow_elemLaplacian hC m,
      map_sum, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
    refine (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (coalescenceTail_le_maxCoalescenceTail C x y m)
      (mul_nonneg (hπ_pos.nonneg x) (hπ_pos.nonneg y))).trans_eq ?_
    simp_rw [← sum_mul, ← mul_sum, hπ_pos.sum_eq_one, mul_one]; rw [hπ_pos.sum_eq_one, one_mul]
  have hB_tr : RCLike.re B.trace ≤ 1 / minStationary π := by
    have hB_diag (x : Ω) : RCLike.re (B x x) = (π x)⁻¹ * RCLike.re (ρ₀ x x) := by
      dsimp only [B]; rw [stationaryInvSqrtDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hsq : ((√(π x))⁻¹ : ℂ) * ((√(π x))⁻¹ : ℂ) = (((π x)⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast (by rw [← mul_inv, Real.mul_self_sqrt (hπ_pos.nonneg x)] :
          (√(π x))⁻¹ * (√(π x))⁻¹ = (π x)⁻¹)
      rw [show ((√(π x))⁻¹ : ℂ) * ρ₀ x x * ((√(π x))⁻¹ : ℂ) = (((π x)⁻¹ : ℝ) : ℂ) * ρ₀ x x by
        rw [← hsq]; ring, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    have hρ₀_diag (x : Ω) : 0 ≤ RCLike.re (ρ₀ x x) := by
      let e : Ω → ℂ := fun z ↦ if z = x then 1 else 0
      exact (Complex.nonneg_iff.mp ((by simp [e, dotProduct, mulVec] :
        star e ⬝ᵥ (ρ₀ *ᵥ e) = ρ₀ x x) ▸ hρ₀.posSemidef.dotProduct_mulVec_nonneg e)).1
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]; simp_rw [hB_diag]
    refine (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (one_div (minStationary π) ▸
      inv_anti₀ (minStationary_pos hπ_pos) (minStationary_le π x)) (hρ₀_diag x)).trans_eq ?_
    rw [← mul_sum, show ∑ x : Ω, RCLike.re (ρ₀ x x) = RCLike.re ρ₀.trace by
      simp [Matrix.trace, Matrix.diag_apply], hρ₀.re_trace, mul_one]
  rw [htr_eq]; exact (re_trace_posSemidef_mul_le hA_psd hB_psd).trans ((mul_le_mul hA_tr hB_tr
    (hB_psd.traceNorm_eq_re_trace ▸ Matrix.traceNorm_nonneg B)
    (maxCoalescenceTail_nonneg hC m)).trans_eq (mul_comm _ _))

/-! ### 4. Main convergence theorem (Theorem 18 / Theorem 1) and Fin 2 non-vacuity witness -/

/-- **Theorem 18 (Main convergence rate)**: for any initial density matrix `ρ₀` and `ε > 0`,
`(1 / 2) ‖T^m(ρ₀) - |√π⟩⟨√π|‖₁ ≤ √ε` whenever
`Nat.ceil ((1 / 2 : ℝ) * Real.logb 2 (1 / (ε * minStationary π))) * couplingTime C ≤ m`. -/
theorem quantizedCoupling_convergence_rate [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hP : IsColStochastic P) (hπ : IsColStationary P π) (hπ_pos : IsPositiveProbDist π)
    (hC : IsMarkovCoupling P C) (hCP : IsCompletelyPositive (quantizedCoupling C π))
    (h_coal : ∃ t, maxCoalescenceTail C t ≤ (1 / 4 : ℝ))
    {ε : ℝ} (hε : 0 < ε) {ρ₀ : Matrix Ω Ω ℂ} (hρ₀ : ρ₀.IsDensityMatrix) {m : ℕ}
    (hm : Nat.ceil ((1 / 2 : ℝ) * Real.logb 2 (1 / (ε * minStationary π))) *
      couplingTime C ≤ m) :
    (1 / 2 : ℝ) * (((quantizedCoupling C π) ^ m) ρ₀ - qsampleProj π).traceNorm ≤ √ε := by
  let t := couplingTime C
  let ℓ := Nat.ceil ((1 / 2 : ℝ) * Real.logb 2 (1 / (ε * minStationary π)))
  have hπ_min_pos := minStationary_pos hπ_pos
  have hpow_le : maxCoalescenceTail C (ℓ * t) ≤ ε * minStationary π := by
    refine ((maxCoalescenceTail_mul_le hC ℓ t).trans (pow_le_pow_left₀
      (maxCoalescenceTail_nonneg hC t) (maxCoalescenceTail_couplingTime_le h_coal) ℓ)).trans ?_
    rw [show (1 / 4 : ℝ) ^ ℓ = ((2 : ℝ) ^ ((2 * ℓ : ℕ) : ℝ))⁻¹ by
        rw [Real.rpow_natCast, pow_mul, ← inv_pow]; norm_num,
      inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos hε hπ_min_pos),
      show (ε * minStationary π)⁻¹ = (2 : ℝ) ^ Real.logb 2 (1 / (ε * minStationary π)) by
        rw [one_div]; exact (Real.rpow_logb (by norm_num) (by norm_num)
          (inv_pos.mpr (mul_pos hε hπ_min_pos))).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have hceil : _ ≤ (ℓ : ℝ) := Nat.le_ceil _; push_cast; linarith)
  have htr_le : RCLike.re (qsampleOrthProj π * ((quantizedCoupling C π) ^ (ℓ * t)) ρ₀).trace ≤ ε :=
    (re_trace_qsampleOrthProj_mul_quantizedCoupling_pow_le hC hπ_pos hρ₀
      (ℓ * t)).trans ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq
        (by field_simp [hπ_min_pos.ne']))
  exact traceNorm_quantizedCoupling_pow_sub_qsampleProj_le
    ((Matrix.isCPTP_def _).mpr ⟨hCP,
      (Matrix.isTracePreserving_def _).mpr (trace_quantizedCoupling hC hπ hπ_pos)⟩)
    hC hP hπ_pos hρ₀ htr_le hε.le hm

/-- **Theorem 18 (unceiled form when `couplingTime C = 1`)**: when `couplingTime C = 1`,
`(1 / 2) log₂(1 / (ε π_*)) * couplingTime C ≤ m` suffices directly. -/
theorem quantizedCoupling_convergence_rate_of_couplingTime_eq_one
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hP : IsColStochastic P) (hπ : IsColStationary P π) (hπ_pos : IsPositiveProbDist π)
    (hC : IsMarkovCoupling P C) (hCP : IsCompletelyPositive (quantizedCoupling C π))
    (h_coal : ∃ t, maxCoalescenceTail C t ≤ (1 / 4 : ℝ)) (ht : couplingTime C = 1)
    {ε : ℝ} (hε : 0 < ε) {ρ₀ : Matrix Ω Ω ℂ} (hρ₀ : ρ₀.IsDensityMatrix) {m : ℕ}
    (hm : (1 / 2 : ℝ) * Real.logb 2 (1 / (ε * minStationary π)) * (couplingTime C : ℝ) ≤ m) :
    (1 / 2 : ℝ) * (((quantizedCoupling C π) ^ m) ρ₀ - qsampleProj π).traceNorm ≤ √ε :=
  quantizedCoupling_convergence_rate hP hπ hπ_pos hC hCP h_coal hε hρ₀
    (by rw [ht, mul_one, Nat.ceil_le]; simpa [ht] using hm)

/-- Joint non-vacuity witness on `Fin 2` for `quantizedCoupling_convergence_rate` and
`quantizedCoupling_convergence_rate_of_couplingTime_eq_one`. -/
theorem nonvacuity_quantizedCoupling_convergence_rate :
    let π : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let P : Matrix (Fin 2) (Fin 2) ℝ := resetMatrix π
    let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := grandCoupling (fun _ r ↦ r) π
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.vecMulVec (fun x : Fin 2 ↦ if x = 0 then (1 : ℂ) else 0)
        (star (fun x : Fin 2 ↦ if x = 0 then (1 : ℂ) else 0))
    IsColStochastic P ∧ IsColStationary P π ∧ IsPositiveProbDist π ∧ IsMarkovCoupling P C ∧
      IsCompletelyPositive (quantizedCoupling C π) ∧ couplingTime C = 1 ∧ ρ₀.IsDensityMatrix ∧
      ρ₀ ≠ qsampleProj π ∧
      (1 / 2 : ℝ) * (((quantizedCoupling C π) ^ 1) ρ₀ - qsampleProj π).traceNorm ≤
        √(1 / 2 : ℝ) := by
  dsimp only; let π : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ); let P := resetMatrix π
  let C := grandCoupling (fun _ r ↦ r) π; let v₀ : Fin 2 → ℂ := fun x ↦ if x = 0 then 1 else 0
  let ρ₀ := Matrix.vecMulVec v₀ (star v₀)
  have hπ_pos := isPositiveProbDist_uniformFinTwo
  have hrep := isRandomMappingRep_resetMatrix hπ_pos.1
  have hP := isColStochastic_resetMatrix hπ_pos.1; have hπ := isColStationary_resetMatrix hπ_pos.1
  have hC := isMarkovCoupling_grandCoupling hrep
  have hCP := isCompletelyPositive_quantizedCoupling_grandCoupling hrep π
  have htail1 : maxCoalescenceTail C 1 ≤ (1 / 4 : ℝ) := by
    rw [maxCoalescenceTail_def, sup'_le_iff]; rintro ⟨x, y⟩ _
    have h0 := coalescenceTail_grandCoupling_resetMatrix_succ hπ_pos.1 x y 0
    change coalescenceTail C x y 1 = 0 at h0; rw [h0]; norm_num
  have ht : couplingTime C = 1 := by
    refine le_antisymm (couplingTime_le htail1) ?_; by_contra hlt
    have h01 := (coalescenceTail_le_maxCoalescenceTail C 0 1 0).trans
      ((show couplingTime C = 0 by omega) ▸ maxCoalescenceTail_couplingTime_le ⟨1, htail1⟩)
    rw [coalescenceTail_zero] at h01; norm_num at h01
  have hρ₀ : ρ₀.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨posSemidef_vecMulVec_self_star v₀,
    by simp [ρ₀, v₀, Matrix.trace, Matrix.diag_apply, vecMulVec_apply]⟩
  have hne : ρ₀ ≠ qsampleProj π := by
    intro h; have h01 := congrFun (congrFun h 0) 1
    simp only [ρ₀, v₀, vecMulVec_apply, Pi.star_apply, ↓reduceIte, one_ne_zero, star_zero,
      mul_zero, qsampleProj_apply] at h01
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)] at h01; norm_num at h01
  have hmin : minStationary π = (1 / 2 : ℝ) := by
    rw [minStationary_def]
    exact le_antisymm (inf'_le _ (mem_univ 0)) (Finset.le_inf' univ_nonempty _ fun _ _ ↦ le_rfl)
  have hm : (1 / 2 : ℝ) * Real.logb 2 (1 / ((1 / 2 : ℝ) * minStationary π)) *
      (couplingTime C : ℝ) ≤ (1 : ℕ) := by
    rw [ht, hmin, show (1 / ((1 / 2 : ℝ) * (1 / 2 : ℝ))) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
  exact ⟨hP, hπ, hπ_pos, hC, hCP, ht, hρ₀, hne,
    quantizedCoupling_convergence_rate_of_couplingTime_eq_one hP hπ hπ_pos hC hCP
      ⟨1, htail1⟩ ht (by norm_num) hρ₀ hm⟩

end Papers.arxiv_2504_02651
