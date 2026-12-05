module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Huang, Irene M. Gamba, Chi-Wang Shu, "A
   structure-preserving multiscale solver for particle-wave interaction in non-uniform
   magnetized plasmas", arXiv:2505.20210 (v1), https://arxiv.org/abs/2505.20210. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20210.ConservativeScheme
public import Papers.arxiv_2505_20210.InteractionTensors

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Power-Law Decay Counterexample to Unconditional Exponential Momentum Conservation

This module formalizes an explicit intended-domain counterexample to the unconditional
$\mathcal{O}(e^{-L^2})$ momentum error claim in Theorem 5 (`\label{thm_conservative}`, line 747)
of Kun Huang, Irene M. Gamba, and Chi-Wang Shu, *"A structure-preserving multiscale solver for
particle-wave interaction in non-uniform magnetized plasmas"* (`arXiv:2505.20210v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2505_20210.semiDiscrete_momentum_powerLaw_counterexample`: constructs for any
  constant `C > 0` an explicit cutoff `L > 3` and a `2 × 2 × 1` `Q^0` cutoff discretization `D`
  on `(-L, L) × (0, L) × (0, 1)` with uniform axial magnetic field `B(r) = 1`, cell-midpoint
  relativistic energy `E_h` of $\sqrt{1 + p_\parallel^2 + p_\perp^2}$, cell-midpoint axial
  momentum `p_{z, h}` of $p_\parallel$, and cell-midpoint algebraic-tail distribution `f_h` of
  $f(p_\parallel, p_\perp) = (1 + p_\parallel^2 + p_\perp^2)^{-3}$ (satisfying $f \in L^2$ and
  $|\mathbf{p}| f \in L^2$ on $\mathbb{R}^3_{\mathbf{p}}$ without Gaussian decay), together with
  exact semi-discrete time derivatives `(dt_f_h, dt_N_h)`, such that
  $|\partial_t P_{z,\mathrm{tot}}^h| > \frac{\pi}{4} L^{-4} > C e^{-L^2}$.

## Source correspondence

* Section 5.3 (`arXiv:2505.20210v1`, Theorem 5, lines 747–778): complements the exact boundary
  identity `semiDiscrete_momentum_identity` and repaired Gaussian bound
  `semiDiscrete_momentum_gaussian_boundary_bound` in `ConservativeScheme.lean`.

## Formalization Notes

* In `arXiv:2505.20210v1`, Theorem 5 (`\label{thm_conservative}`, line 747), the statement asserts
  $|\partial_t P_{z,\mathrm{tot}}^h| = \mathcal{O}(e^{-L^2})$ under only $f \in L^2$,
  $|\mathbf{p}| f \in L^2$, and $N \in L^2$. Its proof (`lines 774–778`) invokes Gaussian tail
  decay at $|p_\parallel| \sim L$, which holds for Maxwellian equilibria (`Eqs. (7.3), (7.6)`) but
  not for general algebraic-tail distributions (`Eq. (7.9)`). Here
  `semiDiscrete_momentum_powerLaw_counterexample` proves that under algebraic decay
  $f(\mathbf{p}) = (1 + |\mathbf{p}|^2)^{-3}$ (where $f, |\mathbf{p}| f \in L^2(\mathbb{R}^3)$),
  $|\partial_t P_{z,\mathrm{tot}}^h| > \frac{\pi}{4} L^{-4} > C e^{-L^2}$.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2505_20210

private lemma pPerpMid_eq (M : RectMesh 2) (j : Fin (M.N 1)) :
    pPerpMid M j = (M.grid 1).midpoint j := rfl

private lemma pPerpUpper_eq (M : RectMesh 2) (j : Fin (M.N 1)) :
    pPerpUpper M j = (M.grid 1).upper j := rfl

private lemma cellVolume_eq {d : ℕ} (M : RectMesh d) (idx : CellIdx M) :
    M.cellVolume idx = ∏ k : Fin d, (M.grid k).width (idx k) := rfl

private lemma ofCellConst_cellPoly_val_eq {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (val : CellIdx M → ℝ) (idx : CellIdx M) :
    ((BrokenQSpace.ofCellConst M deg val).cellPoly idx).1 = MvPolynomial.C (val idx) := rfl

private lemma piecewiseConst2D_cellPoly_val_eq (M : RectMesh 2)
    (g : Fin (M.N 0) → Fin (M.N 1) → ℝ) (idx : CellIdx M) :
    ((piecewiseConst2D M g).cellPoly idx).1 = MvPolynomial.C (g (idx 0) (idx 1)) := rfl

private lemma setIntegral_cell2D_twoPi_pPerp (M : RectMesh 2)
    (i : Fin (M.N 0)) (j : Fin (M.N 1)) :
    (∫ x in M.cell (cellIdx2D M i j), (2 * Real.pi * x 1)) =
      2 * Real.pi * pPerpMid M j * M.cellVolume (cellIdx2D M i j) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x 1) :=
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)
  rw [setIntegral_cell_eq_face_iterated M (cellIdx2D M i j) 1 hcont]
  have hint_t : (∫ t in ((M.grid 1).lower j)..((M.grid 1).upper j), 2 * Real.pi * t) =
      2 * Real.pi * pPerpMid M j * (M.grid 1).width j := by
    have hpow : (∫ t in ((M.grid 1).lower j)..((M.grid 1).upper j), t) =
        ((M.grid 1).upper j ^ 2 / 2) - ((M.grid 1).lower j ^ 2 / 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ t ^ 2 / 2)
        (fun t _ ↦ ?_) (continuous_id.intervalIntegrable _ _)
      have hd : HasDerivAt (fun s : ℝ ↦ s * s / 2) ((1 * t + t * 1) / 2) t :=
        ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
      have hfn : (fun s : ℝ ↦ s ^ 2 / 2) = fun s : ℝ ↦ s * s / 2 := funext fun s ↦ by ring
      rw [hfn]
      simpa [show (1 * t + t * 1) / 2 = t by ring] using hd
    rw [intervalIntegral.integral_const_mul, hpow]
    simp only [pPerpMid_eq, Grid1D.midpoint_apply, Grid1D.width_apply]
    ring
  have hpt : ∀ y : {k : Fin 2 // k ≠ 1} → ℝ,
      (∫ t in ((M.grid 1).lower (cellIdx2D M i j 1))..((M.grid 1).upper (cellIdx2D M i j 1)),
        2 * Real.pi * (RectMesh.slicePoint 1 t y) 1) =
      2 * Real.pi * pPerpMid M j * (M.grid 1).width j := by
    intro y
    simpa [RectMesh.slicePoint_apply_self, cellIdx2D_one] using hint_t
  simp_rw [hpt, setIntegral_const, smul_eq_mul, M.cellVolume_eq_width_mul_face (cellIdx2D M i j) 1,
    cellIdx2D_one]
  ring

private lemma powerLaw_algebraic_bound {C L : ℝ} (hC : 0 < C) (hL3 : 3 < L)
    (hL_exp : (L ^ 2) ^ (2 : ℕ) * Real.exp (-(L ^ 2)) < (Real.pi / 4) / C) :
    let A : ℝ := 1 + (L / 2) ^ 2 + (L / 4) ^ 2
    let Bv : ℝ := 1 + (L / 2) ^ 2 + (3 * L / 4) ^ 2
    let dE : ℝ := (4 / L) * (Real.sqrt Bv - Real.sqrt A)
    let df : ℝ := (4 / L) * (Bv⁻¹ ^ 3 - A⁻¹ ^ 3)
    C * Real.exp (-L ^ 2) < |dE * df * ((Real.pi / 4) * L ^ 3)| := by
  intro A Bv dE df
  have hL_pos : 0 < L := by linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hBv_pos : 0 < Bv := by dsimp [Bv]; positivity
  have hBA_diff : Bv - A = L ^ 2 / 2 := by dsimp [A, Bv]; ring
  have hBv_lt_L2 : Bv < L ^ 2 := by dsimp [Bv]; nlinarith
  have hA_lt_Bv : A < Bv := by dsimp [A, Bv]; nlinarith
  have hsqrt_le : Real.sqrt Bv ≤ L := by
    rw [← Real.sqrt_sq hL_pos.le]
    exact Real.sqrt_le_sqrt hBv_lt_L2.le
  have hsqrtA_le : Real.sqrt A ≤ L :=
    (Real.sqrt_le_sqrt hA_lt_Bv.le).trans hsqrt_le
  have h4L_pos : 0 < 4 / L := div_pos (by norm_num) hL_pos
  have hL2_half_pos : 0 < L ^ 2 / 2 := div_pos (sq_pos_of_pos hL_pos) (by norm_num)
  have hdE_gt : 1 / 2 < dE := by
    dsimp [dE]
    have hsum_pos : 0 < Real.sqrt Bv + Real.sqrt A :=
      add_pos (Real.sqrt_pos.mpr hBv_pos) (Real.sqrt_pos.mpr hA_pos)
    have hdiff_eq : Real.sqrt Bv - Real.sqrt A = (L ^ 2 / 2) / (Real.sqrt Bv + Real.sqrt A) := by
      rw [eq_div_iff hsum_pos.ne']
      calc (Real.sqrt Bv - Real.sqrt A) * (Real.sqrt Bv + Real.sqrt A)
          = Real.sqrt Bv * Real.sqrt Bv - Real.sqrt A * Real.sqrt A := by ring
        _ = Bv - A := by rw [Real.mul_self_sqrt hBv_pos.le, Real.mul_self_sqrt hA_pos.le]
        _ = L ^ 2 / 2 := hBA_diff
    have hdiv_gt : L / 8 < (L ^ 2 / 2) / (Real.sqrt Bv + Real.sqrt A) := by
      rw [lt_div_iff₀ hsum_pos]
      nlinarith
    rw [hdiff_eq]
    calc (1 / 2 : ℝ) = (4 / L) * (L / 8) := by field_simp [hL_pos.ne']; ring
      _ < (4 / L) * ((L ^ 2 / 2) / (Real.sqrt Bv + Real.sqrt A)) :=
        mul_lt_mul_of_pos_left hdiv_gt h4L_pos
  have hdf_neg : 2 * L⁻¹ ^ 7 < -df := by
    have hneg_eq : -df = (4 / L) * (A⁻¹ ^ 3 - Bv⁻¹ ^ 3) := by dsimp [df]; ring
    rw [hneg_eq]
    have hcube_diff : A⁻¹ ^ 3 - Bv⁻¹ ^ 3 =
        (Bv - A) * (Bv ^ 2 + Bv * A + A ^ 2) / (A ^ 3 * Bv ^ 3) := by
      field_simp [hA_pos.ne', hBv_pos.ne']
      ring
    have hnum_gt : (L ^ 2 / 2) * A ^ 2 < (Bv - A) * (Bv ^ 2 + Bv * A + A ^ 2) := by
      rw [hBA_diff]
      refine mul_lt_mul_of_pos_left ?_ hL2_half_pos
      nlinarith
    have hA3B3_pos : 0 < A ^ 3 * Bv ^ 3 :=
      mul_pos (pow_pos hA_pos 3) (pow_pos hBv_pos 3)
    have hfrac1 : (L ^ 2 / 2) / (A * Bv ^ 3) < A⁻¹ ^ 3 - Bv⁻¹ ^ 3 := by
      rw [hcube_diff]
      have h1 : (L ^ 2 / 2) / (A * Bv ^ 3) = ((L ^ 2 / 2) * A ^ 2) / (A ^ 3 * Bv ^ 3) := by
        field_simp [hA_pos.ne', hBv_pos.ne']
      rw [h1]
      exact div_lt_div_of_pos_right hnum_gt hA3B3_pos
    have hAB_pos : 0 < A * Bv ^ 3 := mul_pos hA_pos (pow_pos hBv_pos 3)
    have hAB_lt : A * Bv ^ 3 < L ^ 8 := by
      have hA_lt_L2 : A < L ^ 2 := hA_lt_Bv.trans hBv_lt_L2
      have hB3_lt : Bv ^ 3 < (L ^ 2) ^ 3 := pow_lt_pow_left₀ hBv_lt_L2 hBv_pos.le (by decide)
      calc A * Bv ^ 3 < L ^ 2 * (L ^ 2) ^ 3 :=
            mul_lt_mul'' hA_lt_L2 hB3_lt hA_pos.le (pow_nonneg hBv_pos.le 3)
        _ = L ^ 8 := by ring
    have hfrac2 : (L ^ 2 / 2) / L ^ 8 < (L ^ 2 / 2) / (A * Bv ^ 3) :=
      div_lt_div_of_pos_left hL2_half_pos hAB_pos hAB_lt
    have hstep : 2 * L⁻¹ ^ 7 = (4 / L) * ((L ^ 2 / 2) / L ^ 8) := by
      field_simp [hL_pos.ne']; ring
    rw [hstep]
    exact mul_lt_mul_of_pos_left (hfrac2.trans hfrac1) h4L_pos
  have habs_gt : (Real.pi / 4) * L⁻¹ ^ 4 < |dE * df * ((Real.pi / 4) * L ^ 3)| := by
    have hprod_neg : dE * (-df) * ((Real.pi / 4) * L ^ 3) =
        -(dE * df * ((Real.pi / 4) * L ^ 3)) := by ring
    have hLinv7_pos : 0 < 2 * L⁻¹ ^ 7 := mul_pos (by norm_num) (pow_pos (inv_pos.mpr hL_pos) 7)
    have hdE_pos : 0 < dE := by linarith
    have hdf_pos : 0 < -df := lt_trans hLinv7_pos hdf_neg
    have hpiL3_pos : 0 < (Real.pi / 4) * L ^ 3 :=
      mul_pos (div_pos Real.pi_pos (by norm_num)) (pow_pos hL_pos 3)
    have hpos_rhs : 0 < dE * (-df) * ((Real.pi / 4) * L ^ 3) :=
      mul_pos (mul_pos hdE_pos hdf_pos) hpiL3_pos
    rw [← abs_neg, ← hprod_neg, abs_of_pos hpos_rhs]
    have hprod_gt : (1 / 2) * (2 * L⁻¹ ^ 7) < dE * (-df) :=
      mul_lt_mul'' hdE_gt hdf_neg (by norm_num) hLinv7_pos.le
    calc (Real.pi / 4) * L⁻¹ ^ 4
        = ((1 / 2) * (2 * L⁻¹ ^ 7)) * ((Real.pi / 4) * L ^ 3) := by
          field_simp [hL_pos.ne']
      _ < (dE * (-df)) * ((Real.pi / 4) * L ^ 3) :=
          mul_lt_mul_of_pos_right hprod_gt hpiL3_pos
  have hexp_lt : C * Real.exp (-L ^ 2) < (Real.pi / 4) * L⁻¹ ^ 4 := by
    have hLinv4_pos : 0 < L⁻¹ ^ 4 := pow_pos (inv_pos.mpr hL_pos) 4
    have h2 : C * (L ^ 4 * Real.exp (-L ^ 2)) < Real.pi / 4 := by
      have h1 := hL_exp
      rw [show (L ^ 2) ^ (2 : ℕ) = L ^ 4 by ring] at h1
      have hmul := (lt_div_iff₀ hC).mp h1
      linarith
    calc C * Real.exp (-L ^ 2)
        = (C * (L ^ 4 * Real.exp (-L ^ 2))) * L⁻¹ ^ 4 := by field_simp [hL_pos.ne']
      _ < (Real.pi / 4) * L⁻¹ ^ 4 := mul_lt_mul_of_pos_right h2 hLinv4_pos
  exact hexp_lt.trans habs_gt

/-- Counterexample showing that algebraic tail decay in momentum space does not yield an
unconditional $O(e^{-L^2})$ semi-discrete axial momentum residual:
for every constant `C > 0`, there exist `L > 3` and a `2 × 2 × 1` `Q^0` cutoff discretization `D`
of `(-L, L) × (0, L) × (0, 1)` with uniform axial magnetic field `B(r) = 1`, exact cell-midpoint
relativistic energy `E_h` of $\sqrt{1 + p_\parallel^2 + p_\perp^2}$, exact cell-midpoint axial
momentum `p_{z, h}` of $p_\parallel$, exact cell-midpoint algebraic-tail distribution `f_h` of
$(1 + p_\parallel^2 + p_\perp^2)^{-3}$ (which satisfies $f, |\mathbf{p}| f \in L^2(\mathbb{R}^3)$),
nonnegative bounded kernel `B_eps ∈ [0, 1]`, and exact semi-discrete time derivatives
`(dt_f_h, dt_N_h)` solving `SolvesSemiDiscreteScheme`, such that
`C * Real.exp (-L ^ 2) < |particleInner D pz_h dt_f_h + plasmonInner D kz_h dt_N_h|`. -/
theorem semiDiscrete_momentum_powerLaw_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (L : ℝ) (D : CutoffDiscretization)
      (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
      (kPar_h omega_h kz_h : PlasmonTestSpace D)
      (E_h pz_h f_h dt_f_h : ParticleTestSpace D)
      (N_h dt_N_h : PlasmonTestSpace D)
      (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
      3 < L ∧ D.degP = 0 ∧ D.degR = 0 ∧
      (D.pMesh.grid 0).nodes 0 = -L ∧
      (D.pMesh.grid 0).nodes ⟨D.pMesh.N 0, Nat.lt_succ_self _⟩ = L ∧
      (∀ r, B r = 1) ∧ (∀ q, kz_h q = kPar_h q) ∧
      (∀ a b c d e g, 0 ≤ B_eps a b c d e g ∧ B_eps a b c d e g ≤ 1) ∧
      (∀ i j, E_h.evalCell (prCellIdx D (cellIdx2D D.pMesh i j) ⟨0, D.rMesh.pos 0⟩) 0 =
        Real.sqrt (1 + (D.pMesh.grid 0).midpoint i ^ 2 + (D.pMesh.grid 1).midpoint j ^ 2)) ∧
      (∀ i j, pz_h.evalCell (prCellIdx D (cellIdx2D D.pMesh i j) ⟨0, D.rMesh.pos 0⟩) 0 =
        (D.pMesh.grid 0).midpoint i) ∧
      (∀ i j, f_h.evalCell (prCellIdx D (cellIdx2D D.pMesh i j) ⟨0, D.rMesh.pos 0⟩) 0 =
        (1 + (D.pMesh.grid 0).midpoint i ^ 2 + (D.pMesh.grid 1).midpoint j ^ 2)⁻¹ ^ 3) ∧
      SolvesSemiDiscreteScheme D u B kPar_h omega_h E_h B_eps f_h dt_f_h N_h dt_N_h ∧
      C * Real.exp (-L ^ 2) <
        |particleInner D pz_h dt_f_h + plasmonInner D kz_h dt_N_h| := by
  have htend : Tendsto (fun L : ℝ ↦ (L ^ 2) ^ (2 : ℕ) * Real.exp (-(L ^ 2))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_pow_atTop (by decide))
  have hev := (htend.eventually (gt_mem_nhds (div_pos (div_pos Real.pi_pos
    (by norm_num : (0 : ℝ) < 4)) hC))).and (eventually_gt_atTop (3 : ℝ))
  obtain ⟨L, hL_exp, hL3⟩ := hev.exists
  have hL_pos : 0 < L := by linarith
  let gp0 : Grid1D 2 :=
    { pos := by decide
      nodes := ![-L, 0, L]
      strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i <;> dsimp <;> linarith }
  let gp1 : Grid1D 2 :=
    { pos := by decide
      nodes := ![0, L / 2, L]
      strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i <;> dsimp <;> linarith }
  let gr : Grid1D 1 :=
    { pos := Nat.zero_lt_one
      nodes := ![0, 1]
      strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i; dsimp; norm_num }
  let pMesh : RectMesh 2 :=
    { N := fun _ ↦ 2
      grid := fun k ↦ match k with | ⟨0, _⟩ => gp0 | ⟨1, _⟩ => gp1 }
  let rMesh : RectMesh 1 :=
    { N := fun _ ↦ 1
      grid := fun _ ↦ gr }
  let S0 : Set PlasmonAxisymmCoord :=
    Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
  have hS0_meas : MeasurableSet S0 :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have hS0_vol : volume S0 = 1 := by
    change (volume.prod (volume.prod (volume.prod volume))) S0 = 1
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp [Real.volume_Ioo]
  let D : CutoffDiscretization :=
    { pMesh := pMesh
      rMesh := rMesh
      hpPerp_nonneg := le_rfl
      hr_nonneg := le_rfl
      degP := 0
      degR := 0
      numBundles := 1
      bundles := fun _ ↦ S0
      hbundles_meas := fun _ ↦ hS0_meas
      hbundles_disj := fun {i j} hne ↦ False.elim (hne (Subsingleton.elim i j))
      hbundles_finVol := fun _ ↦ by rw [hS0_vol]; exact ENNReal.one_lt_top
      hbundles_posVol := fun _ ↦ by rw [hS0_vol]; exact zero_lt_one }
  let u : EuclideanSpace ℝ (Fin 2) := vec2CS 1 1
  let B : ℝ → ℝ := fun _ ↦ 1
  let kPar_h : PlasmonTestSpace D := fun _ ↦ 1
  let omega_h : PlasmonTestSpace D := fun _ ↦ 1
  let kz_h : PlasmonTestSpace D := fun _ ↦ 1
  let N_h : PlasmonTestSpace D := fun _ ↦ 1
  let B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun pPar pPerp _ _ _ _ ↦ pPerp ^ 2 / (pPar ^ 2 + pPerp ^ 2)
  have hB_eps_bounds : ∀ a b c d e g, 0 ≤ B_eps a b c d e g ∧ B_eps a b c d e g ≤ 1 := by
    intro a b c d e g
    dsimp [B_eps]
    refine ⟨by positivity, ?_⟩
    by_cases h0 : a ^ 2 + b ^ 2 = 0
    · simp [h0]
    · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      rw [div_le_one hpos]
      nlinarith
  let gE : Fin 2 → Fin 2 → ℝ := fun i j ↦
    Real.sqrt (1 + gp0.midpoint i ^ 2 + gp1.midpoint j ^ 2)
  let gpz : Fin 2 → Fin 2 → ℝ := fun i _ ↦ gp0.midpoint i
  let gf : Fin 2 → Fin 2 → ℝ := fun i j ↦
    (1 + gp0.midpoint i ^ 2 + gp1.midpoint j ^ 2)⁻¹ ^ 3
  let liftPR : (Fin 2 → Fin 2 → ℝ) → ParticleTestSpace D := fun g ↦
    BrokenQSpace.ofCellConst D.prMesh D.prDeg (fun idx ↦ g (idx 0) (idx 1))
  let E_h : ParticleTestSpace D := liftPR gE
  let pz_h : ParticleTestSpace D := liftPR gpz
  let f_h : ParticleTestSpace D := liftPR gf
  have hslice_lift : ∀ (g : Fin 2 → Fin 2 → ℝ) (r : ℝ),
      ParticleTestSpace.sliceAtR D (liftPR g) 0 r = piecewiseConst2D D.pMesh g := by
    intro g r
    refine BrokenQSpace.ext (funext fun idxP ↦ Subtype.ext ?_)
    rw [ParticleTestSpace.sliceAtR_cellPoly_val, piecewiseConst2D_cellPoly_val_eq]
    dsimp only [liftPR]
    rw [ofCellConst_cellPoly_val_eq, MvPolynomial.eval₂_C, prCellIdx_zero, prCellIdx_one]
  let eIdxFun : Fin 4 → CellIdx D.prMesh := fun m ↦ match m with
    | ⟨0, _⟩ => prCellIdx D (cellIdx2D D.pMesh 0 0) 0
    | ⟨1, _⟩ => prCellIdx D (cellIdx2D D.pMesh 0 1) 0
    | ⟨2, _⟩ => prCellIdx D (cellIdx2D D.pMesh 1 0) 0
    | ⟨3, _⟩ => prCellIdx D (cellIdx2D D.pMesh 1 1) 0
  let eIdx : Fin 4 ≃ CellIdx D.prMesh :=
    { toFun := eIdxFun
      invFun := fun idx ↦
        let i : Fin 2 := idx 0
        let j : Fin 2 := idx 1
        ⟨2 * i.val + j.val, by omega⟩
      left_inv := fun m ↦ by fin_cases m <;> rfl
      right_inv := fun idx ↦ by
        have h0 := (idx 0).isLt
        have h1 := (idx 1).isLt
        have h2 := (idx 2).isLt
        have hN0 : D.prMesh.N 0 = 2 := rfl
        have hN1 : D.prMesh.N 1 = 2 := rfl
        have hN2 : D.prMesh.N 2 = 1 := rfl
        ext k
        let m : Fin 4 := ⟨2 * (idx 0).val + (idx 1).val, by omega⟩
        have hmv : 2 * (idx 0).val + (idx 1).val = m.val := rfl
        change (eIdxFun m k).val = (idx k).val
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
          rcases k with ⟨kv, hkv⟩
          interval_cases kv
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hm4 : (m = 0 ∧ m.val = 0) ∨ (m = 1 ∧ m.val = 1) ∨
            (m = 2 ∧ m.val = 2) ∨ (m = 3 ∧ m.val = 3) := by
          rcases m with ⟨mv, hmv_lt⟩
          interval_cases mv
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        have hv00 : (0 : Fin (D.pMesh.N 0)).val = 0 := rfl
        have hv01 : (1 : Fin (D.pMesh.N 0)).val = 1 := rfl
        have hv20 : (0 : Fin (D.rMesh.N 0)).val = 0 := rfl
        rcases hk with rfl | rfl | rfl <;>
          rcases hm4 with ⟨hm_eq, hmv_eq⟩ | ⟨hm_eq, hmv_eq⟩ |
            ⟨hm_eq, hmv_eq⟩ | ⟨hm_eq, hmv_eq⟩ <;>
          rw [hm_eq] <;> rw [hmv_eq] at hmv <;>
          simp only [eIdxFun, prCellIdx_zero, prCellIdx_one, prCellIdx_two,
            cellIdx2D_zero, cellIdx2D_one, hv00, hv01, hv20] <;>
          omega }
  let φBasis : Fin 4 → ParticleTestSpace D := fun m ↦
    BrokenQSpace.ofCellConst D.prMesh D.prDeg (fun idx ↦ if idx = eIdx m then 1 else 0)
  have hmass_diag : ∀ i m : Fin 4,
      particleMassMatrix D φBasis i m =
        if i = m then
          ∫ x in D.prMesh.cell (eIdx m), 2 * Real.pi * x 1
        else 0 := by
    intro i m
    simp only [particleMassMatrix_def, particleInner_def]
    by_cases him : i = m
    · subst him
      rw [ite_eq_left rfl, Finset.sum_eq_single (eIdx i)]
      · refine setIntegral_congr_fun (D.prMesh.measurableSet_cell _) fun x _ ↦ ?_
        simp [φBasis]
      · intro idx _ hne
        have h0 : ∀ x, (φBasis i).evalCell idx x = 0 := fun x ↦ by
          simp [φBasis, hne]
        simp_rw [h0, mul_zero, integral_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [ite_eq_right him]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      have h0 : ∀ x,
          2 * Real.pi * x 1 * (φBasis i).evalCell idx x * (φBasis m).evalCell idx x = 0 := by
        intro x
        by_cases h1 : idx = eIdx i
        · have h2 : idx ≠ eIdx m := fun hm ↦ him (eIdx.injective (h1.symm.trans hm))
          simp [φBasis, h2]
        · simp [φBasis, h1]
      simp_rw [h0, integral_zero]
  have hmass_pos : ∀ m : Fin 4, 0 < particleMassMatrix D φBasis m m := by
    intro m
    rw [hmass_diag m m, ite_eq_left rfl]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.pi * x 1) :=
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)
    have hint := integrableOn_cell_of_continuous D.prMesh (eIdx m) hcont
    have hx1_pos : ∀ x ∈ D.prMesh.cell (eIdx m), 0 < x 1 := fun x hx ↦ by
      have hlo : (D.pMesh.grid 1).nodes (eIdx m 1).castSucc < x 1 := (hx 1).1
      exact lt_of_le_of_lt
        (D.hpPerp_nonneg.trans
          ((D.pMesh.grid 1).strictMono.monotone (Fin.zero_le (eIdx m 1).castSucc))) hlo
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_
    · refine ae_restrict_of_forall_mem (D.prMesh.measurableSet_cell _) fun x hx ↦ ?_
      have hx1 := hx1_pos x hx
      positivity
    · have hsub : D.prMesh.cell (eIdx m) ⊆
          Function.support (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.pi * x 1) ∩
            D.prMesh.cell (eIdx m) := by
        intro x hx
        refine ⟨?_, hx⟩
        have hx1 := hx1_pos x hx
        simp only [Function.mem_support]
        positivity
      have hne_cell : (D.prMesh.cell (eIdx m)).Nonempty :=
        ⟨WithLp.toLp 2 fun k ↦
          ((D.prMesh.grid k).lower (eIdx m k) + (D.prMesh.grid k).upper (eIdx m k)) / 2,
          fun k ↦ by
            have hlt := (D.prMesh.grid k).lower_lt_upper (eIdx m k)
            change (D.prMesh.grid k).lower (eIdx m k) <
                ((D.prMesh.grid k).lower (eIdx m k) + (D.prMesh.grid k).upper (eIdx m k)) / 2 ∧
              ((D.prMesh.grid k).lower (eIdx m k) + (D.prMesh.grid k).upper (eIdx m k)) / 2 <
                (D.prMesh.grid k).upper (eIdx m k)
            exact ⟨by linarith, by linarith⟩⟩
      exact lt_of_lt_of_le
        ((D.prMesh.isOpen_cell _).measure_pos volume hne_cell)
        (measure_mono hsub)
  let a_coeff : Fin 4 → ℝ := fun n ↦ (f_h.cellPoly (eIdx n)).1.coeff 0
  let E_coeff : Fin 4 → ℝ := fun m ↦ (E_h.cellPoly (eIdx m)).1.coeff 0
  let dt_a : Fin 4 → ℝ := fun m ↦
    (-(∑ n : Fin 4, ∑ q : Fin D.numBundles,
      a_coeff n * N_h q * omega_h q *
        sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n)) /
      particleMassMatrix D φBasis m m
  let dt_f_h : ParticleTestSpace D := ∑ m : Fin 4, dt_a m • φBasis m
  let dt_N_h : PlasmonTestSpace D := fun s ↦
    N_h s * ∑ n : Fin 4, ∑ m : Fin 4,
      a_coeff n * E_coeff m * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n
  have hdeg0_apply : ∀ k : Fin 3, D.prDeg k = 0 := fun k ↦ by fin_cases k <;> rfl
  have hspan_eq : ∀ φ : ParticleTestSpace D,
      φ = ∑ m : Fin 4, ((φ.cellPoly (eIdx m)).1.coeff 0) • φBasis m := by
    intro φ
    ext idx α
    obtain ⟨m, rfl⟩ := eIdx.surjective idx
    have hsum_coeff :
        ((∑ k : Fin 4, ((φ.cellPoly (eIdx k)).1.coeff 0) • φBasis k).cellPoly
          (eIdx m)).1.coeff α =
        ∑ k : Fin 4, (((φ.cellPoly (eIdx k)).1.coeff 0) *
          ((φBasis k).cellPoly (eIdx m)).1.coeff α) := by
      simp [Fin.sum_univ_four, BrokenQSpace.add_cellPoly, BrokenQSpace.smul_cellPoly,
        MvPolynomial.smul_eq_C_mul]
    rw [hsum_coeff, Finset.sum_eq_single m]
    · by_cases hα : α = 0
      · subst hα
        dsimp only [φBasis]
        rw [ofCellConst_cellPoly_val_eq]
        simp
      · have hp := (mem_QPoly_iff.mp (φ.cellPoly (eIdx m)).2)
        have hn : α ∉ (φ.cellPoly (eIdx m)).1.support := fun hm ↦
          hα (Finsupp.ext fun k ↦ Nat.eq_zero_of_le_zero ((hp α hm k).trans_eq (hdeg0_apply k)))
        rw [MvPolynomial.notMem_support_iff.mp hn]
        have hc1 : ((φBasis m).cellPoly (eIdx m)).1.coeff α = 0 := by
          dsimp only [φBasis]
          rw [ofCellConst_cellPoly_val_eq, ite_eq_left rfl, MvPolynomial.coeff_C,
            ite_eq_right (Ne.symm hα)]
        rw [hc1, mul_zero]
    · intro k _ hne
      have hne' : eIdx m ≠ eIdx k := fun he ↦ hne (eIdx.injective he.symm)
      dsimp only [φBasis]
      rw [ofCellConst_cellPoly_val_eq, ite_eq_right hne']
      simp
    · intro h; exact False.elim (h (Finset.mem_univ _))
  -- Key algebraic cancellation on `x ∈ D.pMesh.cell idxP` (`x 1 > 0`) and `y ∈ S0`:
  have hDir_const : ∀ (g : ParticleTestSpace D) (idxP : CellIdx D.pMesh),
      ∃ Cg : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ y ∈ S0,
        discreteDirOpL D u B kPar_h omega_h E_h g idxP 0 (x 0) (x 1) y =
          Cg * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1) := by
    intro g idxP
    have hslice_r_indep : ∀ r₁ r₂ : ℝ,
        ParticleTestSpace.sliceAtR D g 0 r₁ = ParticleTestSpace.sliceAtR D g 0 r₂ := by
      intro r₁ r₂
      refine BrokenQSpace.ext (funext fun idxP' ↦ Subtype.ext ?_)
      have hp := mem_QPoly_iff.mp (g.cellPoly (prCellIdx D idxP' 0)).2
      have hg_const : (g.cellPoly (prCellIdx D idxP' 0)).1 =
          MvPolynomial.C ((g.cellPoly (prCellIdx D idxP' 0)).1.coeff 0) := by
        ext β
        by_cases hβ : β = 0
        · subst hβ; simp
        · have hn : β ∉ (g.cellPoly (prCellIdx D idxP' 0)).1.support := fun hm ↦
            hβ (Finsupp.ext fun k ↦ Nat.eq_zero_of_le_zero ((hp β hm k).trans_eq (hdeg0_apply k)))
          rw [MvPolynomial.notMem_support_iff.mp hn, MvPolynomial.coeff_C,
            ite_eq_right (Ne.symm hβ)]
      rw [ParticleTestSpace.sliceAtR_cellPoly_val, ParticleTestSpace.sliceAtR_cellPoly_val,
        hg_const, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
    have hslice_E_indep : ∀ r : ℝ,
        ParticleTestSpace.sliceAtR D E_h 0 r = ParticleTestSpace.sliceAtR D E_h 0 0 := by
      intro r; rw [hslice_lift gE r, hslice_lift gE 0]
    let dPerpE : ℝ := (cylindricalDiscreteGradD D.pMesh D.hpPerp_nonneg D.degP u
      (ParticleTestSpace.sliceAtR D E_h 0 0) 1).evalCell idxP 0
    let dParE : ℝ := (cylindricalDiscreteGradD D.pMesh D.hpPerp_nonneg D.degP u
      (ParticleTestSpace.sliceAtR D E_h 0 0) 0).evalCell idxP 0
    let dParG : ℝ := (cylindricalDiscreteGradD D.pMesh D.hpPerp_nonneg D.degP u
      (ParticleTestSpace.sliceAtR D g 0 0) 0).evalCell idxP 0
    let dPerpG : ℝ := (cylindricalDiscreteGradD D.pMesh D.hpPerp_nonneg D.degP u
      (ParticleTestSpace.sliceAtR D g 0 0) 1).evalCell idxP 0
    refine ⟨dPerpE * dParG + (1 - dParE) * dPerpG, fun x y hy ↦ ?_⟩
    have hev_k : kPar_h.eval D y = 1 := by
      classical
      rw [PlasmonTestSpace.eval_def]
      dsimp only [kPar_h, D]
      rw [Fintype.sum_subsingleton _ 0, ite_eq_left hy]
    have hev_o : omega_h.eval D y = 1 := hev_k
    have hconst_eval : ∀ (V : BrokenQSpace D.pMesh D.degP) (z : EuclideanSpace ℝ (Fin 2)),
        V.evalCell idxP z = V.evalCell idxP 0 := fun V z ↦ by
      change (@BrokenQSpace.evalCell 2 D.pMesh 0 V idxP z) =
        (@BrokenQSpace.evalCell 2 D.pMesh 0 V idxP 0)
      rw [BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ z,
        BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ 0]
    simp only [discreteDirOpL_def, hev_k, hev_o, discreteDPerp_def, discreteDPar_def,
      discreteGradMomentumSlice_def, B, abs_one, div_one, one_mul]
    rw [hslice_E_indep y.2.2.2, hslice_r_indep y.2.2.2 0]
    rw [hconst_eval _ (vec2CS (x 0) (x 1)), hconst_eval _ (vec2CS (x 0) (x 1)),
      hconst_eval _ (vec2CS (x 0) (x 1)), hconst_eval _ (vec2CS (x 0) (x 1))]
    dsimp only [dPerpE, dParE, dParG, dPerpG]
    ring
  have hcancel_p : ∀ {idxP : CellIdx D.pMesh} {x : EuclideanSpace ℝ (Fin 2)}
      (hx : x ∈ D.pMesh.cell idxP),
      B_eps (x 0) (x 1) 0 0 0 0 *
        (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1) *
        (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1) = 1 := by
    intro idxP x hx
    have hx1 : 0 < x 1 :=
      lt_of_le_of_lt
        (D.hpPerp_nonneg.trans ((D.pMesh.grid 1).strictMono.monotone (Fin.zero_le _)))
        (hx 1).1
    have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by positivity
    dsimp [B_eps]
    have hsq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
      Real.sq_sqrt hsum_pos.le
    field_simp [hsum_pos.ne', hx1.ne']
    nlinarith [hsq]
  have hint_y : ∀ (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) (q : Fin D.numBundles)
      (m n : Fin 4) (x : EuclideanSpace ℝ (Fin 2)),
        IntegrableOn (fun y : PlasmonAxisymmCoord ↦
          if (D.rMesh.grid 0).lower idxR < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper idxR then
            2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) (D.bundles q) := by
    intro idxP idxR q m n x
    rw [Subsingleton.elim idxR 0, Subsingleton.elim q 0]
    obtain ⟨Cm, hCm⟩ := hDir_const (φBasis m) idxP
    obtain ⟨Cn, hCn⟩ := hDir_const (φBasis n) idxP
    let K : ℝ := 2 * Real.pi * x 1 * B_eps (x 0) (x 1) 0 0 0 0 *
      (Cm * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1)) *
      (Cn * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1))
    have hconst_on : IntegrableOn (fun _ : PlasmonAxisymmCoord ↦ K) (D.bundles 0) :=
      integrableOn_const (hs := (D.hbundles_finVol 0).ne)
    refine hconst_on.congr_fun (fun y hy ↦ ?_) (D.hbundles_meas 0)
    have hr_in : (D.rMesh.grid 0).lower 0 < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper 0 := hy.2.2.2
    have hB_eq : B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 = B_eps (x 0) (x 1) 0 0 0 0 := rfl
    dsimp only
    rw [ite_eq_left hr_in, hB_eq, hCm x y hy, hCn x y hy]
  have hint_x : ∀ (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) (q : Fin D.numBundles)
      (m n : Fin 4), IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ y in D.bundles q,
          if (D.rMesh.grid 0).lower idxR < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper idxR then
            2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) (D.pMesh.cell idxP) := by
    intro idxP idxR q m n
    rw [Subsingleton.elim idxR 0, Subsingleton.elim q 0]
    obtain ⟨Cm, hCm⟩ := hDir_const (φBasis m) idxP
    obtain ⟨Cn, hCn⟩ := hDir_const (φBasis n) idxP
    have hlin_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (2 * Real.pi * Cm * Cn) * x 1) (D.pMesh.cell idxP) :=
      integrableOn_cell_of_continuous D.pMesh idxP
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))
    refine hlin_int.congr_fun (fun x hx ↦ ?_) (D.pMesh.measurableSet_cell idxP)
    have hy_eq : ∀ y ∈ D.bundles 0,
        (if (D.rMesh.grid 0).lower 0 < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper 0 then
          2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
            discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP 0 (x 0) (x 1) y *
            discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP 0 (x 0) (x 1) y
        else 0) = (2 * Real.pi * Cm * Cn) * x 1 := by
      intro y hy
      have hr_in : (D.rMesh.grid 0).lower 0 < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper 0 :=
        hy.2.2.2
      rw [ite_eq_left hr_in, hCm x y hy, hCn x y hy]
      have hc := hcancel_p hx
      calc 2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
            (Cm * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1)) *
            (Cn * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1))
          = (2 * Real.pi * Cm * Cn) * x 1 *
              (B_eps (x 0) (x 1) 0 0 0 0 *
                (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1) *
                (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1)) := by
            change _ = (2 * Real.pi * Cm * Cn) * x 1 *
              ((x 1 ^ 2 / (x 0 ^ 2 + x 1 ^ 2)) * _ * _)
            dsimp [B_eps]; ring
        _ = (2 * Real.pi * Cm * Cn) * x 1 := by rw [hc, mul_one]
    dsimp only
    rw [setIntegral_congr_fun (D.hbundles_meas 0) hy_eq, setIntegral_const, Measure.real_def,
      show D.bundles 0 = S0 from rfl, hS0_vol, ENNReal.toReal_one, one_smul]
  have hsol_ode :
      SolvesTensorODESystem D u B kPar_h omega_h E_h B_eps φBasis a_coeff dt_a E_coeff N_h
        dt_N_h := by
    refine ⟨fun m ↦ ?_, fun s ↦ ?_⟩
    · rw [Finset.sum_eq_single m]
      · dsimp [dt_a]
        exact mul_div_cancel₀ _ (hmass_pos m).ne'
      · intro i _ hne
        rw [hmass_diag i m, ite_eq_right hne, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [Subsingleton.elim s 0, Fintype.sum_subsingleton _ 0, plasmonMassMatrix_eq_delta,
        ite_eq_left rfl, show D.bundles 0 = S0 from rfl, hS0_vol, ENNReal.toReal_one, one_mul]
  have hsol : SolvesSemiDiscreteScheme D u B kPar_h omega_h E_h B_eps f_h dt_f_h N_h dt_N_h :=
    (semiDiscrete_iff_tensorODESystem D u B kPar_h omega_h E_h B_eps φBasis
      (fun φ ↦ ⟨fun m ↦ (φ.cellPoly (eIdx m)).1.coeff 0, hspan_eq φ⟩)
      a_coeff dt_a E_coeff f_h dt_f_h N_h dt_N_h
      (hspan_eq f_h) rfl (hspan_eq E_h) hint_x hint_y).mpr hsol_ode
  -- Evaluate `particleInner D pz_h dt_f_h + plasmonInner D kz_h dt_N_h`
  -- via `semiDiscrete_momentum_identity`:
  have hu0 : 0 < u 0 := by simp [u, vec2CS_zero]
  have hu1 : 0 < u 1 := by simp [u, vec2CS_one]
  have hpz_perp0 : ∀ (idxP : CellIdx D.pMesh) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      discreteDPerp D u pz_h idxP 0 (x 0) (x 1) r = 0 := by
    intro idxP x r
    have hidx : idxP = cellIdx2D D.pMesh (idxP 0) (idxP 1) := by ext k; fin_cases k <;> rfl
    rw [hidx]
    simp only [discreteDPerp_def, discreteGradMomentumSlice_def]
    rw [show pz_h = liftPR gpz from rfl, hslice_lift gpz r,
      cylindricalDiscreteGradD_q0_perp D.pMesh D.hpPerp_nonneg hu1 gpz (idxP 0) (idxP 1)]
    have hq0 : q0BoundaryExt D.pMesh gpz (idxP 0).val ((idxP 1).val + 1) =
        gpz (idxP 0) (idxP 1) := by
      have hN1 : D.pMesh.N 1 = 2 := rfl
      have h1 := (idxP 1).isLt
      by_cases hj : (idxP 1).val + 1 < D.pMesh.N 1
      · rw [q0BoundaryExt_of_lt D.pMesh gpz (idxP 0).isLt hj]
      · have hjeq : (idxP 1).val + 1 = D.pMesh.N 1 := by omega
        rw [hjeq, q0BoundaryExt_top_boundary D.pMesh gpz (idxP 0)]
    rw [hq0, sub_self, zero_div, mul_zero]
  have hpz_par_i0 : ∀ (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      discreteDPar D u B pz_h (cellIdx2D D.pMesh 0 j) 0 (x 0) (x 1) r = 1 := by
    intro j x r
    simp only [discreteDPar_def, discreteGradMomentumSlice_def, B, abs_one, div_one, one_mul]
    rw [show pz_h = liftPR gpz from rfl, hslice_lift gpz r,
      cylindricalDiscreteGradD_q0_parallel D.pMesh D.hpPerp_nonneg hu0 gpz 0 j]
    have hq0 : q0BoundaryExt D.pMesh gpz ((0 : Fin 2).val + 1) j.val = gpz 1 j := by
      have h1 : (0 : Fin 2).val + 1 < D.pMesh.N 0 := by change 1 < 2; omega
      exact q0BoundaryExt_of_lt D.pMesh gpz h1 j.isLt
    rw [hq0]
    have hdiff : gpz 1 j - gpz 0 j = L := by
      simp [gpz, Grid1D.midpoint_apply, Grid1D.lower_apply, Grid1D.upper_apply, gp0]; ring
    have hw0 : (D.pMesh.grid 0).width 0 = L := by
      simp [Grid1D.width_apply, Grid1D.lower_apply, Grid1D.upper_apply, D, pMesh, gp0]
    rw [hdiff, hw0, div_self hL_pos.ne']
  have hpz_par_i1 : ∀ (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      discreteDPar D u B pz_h (cellIdx2D D.pMesh 1 j) 0 (x 0) (x 1) r = 0 := by
    intro j x r
    simp only [discreteDPar_def, discreteGradMomentumSlice_def, B, abs_one, div_one, one_mul]
    rw [show pz_h = liftPR gpz from rfl, hslice_lift gpz r,
      cylindricalDiscreteGradD_q0_parallel D.pMesh D.hpPerp_nonneg hu0 gpz 1 j]
    have hq0 : q0BoundaryExt D.pMesh gpz ((1 : Fin 2).val + 1) j.val = gpz 1 j :=
      q0BoundaryExt_right_boundary D.pMesh gpz j
    rw [hq0, sub_self, zero_div]
  have hE_perp_j1 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      discreteDPerp D u E_h (cellIdx2D D.pMesh 1 1) 0 (x 0) (x 1) r = 0 := by
    intro x r
    simp only [discreteDPerp_def, discreteGradMomentumSlice_def]
    rw [show E_h = liftPR gE from rfl, hslice_lift gE r,
      cylindricalDiscreteGradD_q0_perp D.pMesh D.hpPerp_nonneg hu1 gE 1 1]
    have hq0 : q0BoundaryExt D.pMesh gE (1 : Fin 2).val ((1 : Fin 2).val + 1) = gE 1 1 :=
      q0BoundaryExt_top_boundary D.pMesh gE 1
    rw [hq0, sub_self, zero_div, mul_zero]
  have hf_par_10 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      discreteDPar D u B f_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) r = 0 := by
    intro x r
    simp only [discreteDPar_def, discreteGradMomentumSlice_def, B, abs_one, div_one, one_mul]
    rw [show f_h = liftPR gf from rfl, hslice_lift gf r,
      cylindricalDiscreteGradD_q0_parallel D.pMesh D.hpPerp_nonneg hu0 gf 1 0]
    have hq0 : q0BoundaryExt D.pMesh gf ((1 : Fin 2).val + 1) (0 : Fin 2).val = gf 1 0 :=
      q0BoundaryExt_right_boundary D.pMesh gf 0
    rw [hq0, sub_self, zero_div]
  have hE_par_10 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      discreteDPar D u B E_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) r = 0 := by
    intro x r
    simp only [discreteDPar_def, discreteGradMomentumSlice_def, B, abs_one, div_one, one_mul]
    rw [show E_h = liftPR gE from rfl, hslice_lift gE r,
      cylindricalDiscreteGradD_q0_parallel D.pMesh D.hpPerp_nonneg hu0 gE 1 0]
    have hq0 : q0BoundaryExt D.pMesh gE ((1 : Fin 2).val + 1) (0 : Fin 2).val = gE 1 0 :=
      q0BoundaryExt_right_boundary D.pMesh gE 0
    rw [hq0, sub_self, zero_div]
  let dE10 : ℝ := (4 / L) * (gE 1 1 - gE 1 0)
  let df10 : ℝ := (4 / L) * (gf 1 1 - gf 1 0)
  have hE_perp_10 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      discreteDPerp D u E_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) r = dE10 := by
    intro x r
    simp only [discreteDPerp_def, discreteGradMomentumSlice_def]
    rw [show E_h = liftPR gE from rfl, hslice_lift gE r,
      cylindricalDiscreteGradD_q0_perp D.pMesh D.hpPerp_nonneg hu1 gE 1 0]
    have hq0 : q0BoundaryExt D.pMesh gE (1 : Fin 2).val ((0 : Fin 2).val + 1) = gE 1 1 :=
      q0BoundaryExt_of_lt D.pMesh gE (by change 1 < 2; omega) (by change 1 < 2; omega)
    have hup : pPerpUpper D.pMesh 0 = L / 2 := by
      simp [pPerpUpper_eq, Grid1D.upper_apply, D, pMesh, gp1]
    have hmid : pPerpMid D.pMesh 0 = L / 4 := by
      simp [pPerpMid_eq, Grid1D.midpoint_apply, Grid1D.lower_apply, Grid1D.upper_apply,
        D, pMesh, gp1]; ring
    have hw : (D.pMesh.grid 1).width 0 = L / 2 := by
      simp [Grid1D.width_apply, Grid1D.lower_apply, Grid1D.upper_apply, D, pMesh, gp1]
    rw [hq0, hup, hmid, hw]
    dsimp [dE10]
    field_simp [hL_pos.ne']
  have hf_perp_10 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      discreteDPerp D u f_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) r = df10 := by
    intro x r
    simp only [discreteDPerp_def, discreteGradMomentumSlice_def]
    rw [show f_h = liftPR gf from rfl, hslice_lift gf r,
      cylindricalDiscreteGradD_q0_perp D.pMesh D.hpPerp_nonneg hu1 gf 1 0]
    have hq0 : q0BoundaryExt D.pMesh gf (1 : Fin 2).val ((0 : Fin 2).val + 1) = gf 1 1 :=
      q0BoundaryExt_of_lt D.pMesh gf (by change 1 < 2; omega) (by change 1 < 2; omega)
    have hup : pPerpUpper D.pMesh 0 = L / 2 := by
      simp [pPerpUpper_eq, Grid1D.upper_apply, D, pMesh, gp1]
    have hmid : pPerpMid D.pMesh 0 = L / 4 := by
      simp [pPerpMid_eq, Grid1D.midpoint_apply, Grid1D.lower_apply, Grid1D.upper_apply,
        D, pMesh, gp1]; ring
    have hw : (D.pMesh.grid 1).width 0 = L / 2 := by
      simp [Grid1D.width_apply, Grid1D.lower_apply, Grid1D.upper_apply, D, pMesh, gp1]
    rw [hq0, hup, hmid, hw]
    dsimp [df10]
    field_simp [hL_pos.ne']
  have hmom_val :
      particleInner D pz_h dt_f_h + plasmonInner D kz_h dt_N_h =
        dE10 * df10 * ((Real.pi / 4) * L ^ 3) := by
    classical
    rw [semiDiscrete_momentum_identity D u B kPar_h omega_h E_h pz_h kz_h (fun _ ↦ rfl) B_eps hsol]
    rw [Finset.sum_eq_single (cellIdx2D D.pMesh 1 0)]
    · rw [Fintype.sum_subsingleton _ (0 : Fin (D.rMesh.N 0)),
        Fintype.sum_subsingleton _ (0 : Fin D.numBundles)]
      have hint_10 : ∀ x ∈ D.pMesh.cell (cellIdx2D D.pMesh 1 0),
          (∫ y in D.bundles 0,
            if y.2.2.2 ∈ (D.rMesh.grid 0).cell 0 then
              2 * Real.pi * x 1 * N_h 0 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (omega_h.eval D y * kPar_h.eval D y *
                    discreteDPerp D u E_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) y.2.2.2 *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    (1 - discreteDPar D u B pz_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) y.2.2.2) -
                  omega_h.eval D y *
                    (omega_h.eval D y -
                      kPar_h.eval D y *
                        discreteDPar D u B E_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) y.2.2.2) *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    discreteDPerp D u pz_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) y.2.2.2) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h (cellIdx2D D.pMesh 1 0) 0
                  (x 0) (x 1) y
            else 0) = (dE10 * df10) * (2 * Real.pi * x 1) := by
        intro x hx
        have hy_pt : ∀ y ∈ D.bundles 0,
            (if y.2.2.2 ∈ (D.rMesh.grid 0).cell 0 then
              2 * Real.pi * x 1 * N_h 0 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (omega_h.eval D y * kPar_h.eval D y *
                    discreteDPerp D u E_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) y.2.2.2 *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    (1 - discreteDPar D u B pz_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) y.2.2.2) -
                  omega_h.eval D y *
                    (omega_h.eval D y -
                      kPar_h.eval D y *
                        discreteDPar D u B E_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) y.2.2.2) *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    discreteDPerp D u pz_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) y.2.2.2) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h (cellIdx2D D.pMesh 1 0) 0
                  (x 0) (x 1) y
            else 0) = (dE10 * df10) * (2 * Real.pi * x 1) := by
          intro y hy
          have hr_in : y.2.2.2 ∈ (D.rMesh.grid 0).cell 0 := hy.2.2.2
          have hev_k : kPar_h.eval D y = 1 := by
            rw [PlasmonTestSpace.eval_def]
            dsimp only [kPar_h, D]
            rw [Fintype.sum_subsingleton _ 0, ite_eq_left hy]
          have hev_o : omega_h.eval D y = 1 := hev_k
          have hL_f : discreteDirOpL D u B kPar_h omega_h E_h f_h (cellIdx2D D.pMesh 1 0) 0
              (x 0) (x 1) y = df10 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1) := by
            simp only [discreteDirOpL_def, hev_k, hev_o, hf_par_10, hE_par_10, hf_perp_10]
            ring
          rw [ite_eq_left hr_in, hL_f, hev_k, hE_perp_10, hpz_par_i1, hpz_perp0]
          have hc := hcancel_p hx
          dsimp only [N_h]
          have hB_eq : B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 =
              B_eps (x 0) (x 1) 0 0 0 0 := rfl
          rw [hB_eq]
          calc 2 * Real.pi * x 1 * 1 * B_eps (x 0) (x 1) 0 0 0 0 *
                (1 * 1 * dE10 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1) * (1 - 0) -
                  1 * (1 - 1 *
                    discreteDPar D u B E_h (cellIdx2D D.pMesh 1 0) 0 (x 0) (x 1) y.2.2.2) *
                    (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1) * 0) *
                (df10 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1))
              = (dE10 * df10) * (2 * Real.pi * x 1) *
                  (B_eps (x 0) (x 1) 0 0 0 0 *
                    (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1) *
                    (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / x 1)) := by ring
            _ = (dE10 * df10) * (2 * Real.pi * x 1) := by rw [hc, mul_one]
        rw [setIntegral_congr_fun (D.hbundles_meas 0) hy_pt, setIntegral_const, Measure.real_def,
          show D.bundles 0 = S0 from rfl, hS0_vol, ENNReal.toReal_one, one_smul]
      rw [setIntegral_congr_fun (D.pMesh.measurableSet_cell _) hint_10, integral_const_mul,
        setIntegral_cell2D_twoPi_pPerp]
      have hmid0 : pPerpMid D.pMesh 0 = L / 4 := by
        simp [pPerpMid_eq, Grid1D.midpoint_apply, Grid1D.lower_apply, Grid1D.upper_apply,
          D, pMesh, gp1]; ring
      have hvol10 : D.pMesh.cellVolume (cellIdx2D D.pMesh 1 0) = L * (L / 2) := by
        simp [cellVolume_eq, Fin.prod_univ_two, Grid1D.width_apply, Grid1D.lower_apply,
          Grid1D.upper_apply, D, pMesh, gp0, gp1]
      rw [hmid0, hvol10]
      ring
    · intro idxP _ hne
      rw [Fintype.sum_subsingleton _ (0 : Fin (D.rMesh.N 0)),
        Fintype.sum_subsingleton _ (0 : Fin D.numBundles)]
      have hidx_eq : idxP = cellIdx2D D.pMesh (idxP 0) (idxP 1) := by ext k; fin_cases k <;> rfl
      have hzero_x : ∀ x ∈ D.pMesh.cell idxP,
          (∫ y in D.bundles 0,
            if y.2.2.2 ∈ (D.rMesh.grid 0).cell 0 then
              2 * Real.pi * x 1 * N_h 0 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (omega_h.eval D y * kPar_h.eval D y *
                    discreteDPerp D u E_h idxP 0 (x 0) (x 1) y.2.2.2 *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    (1 - discreteDPar D u B pz_h idxP 0 (x 0) (x 1) y.2.2.2) -
                  omega_h.eval D y *
                    (omega_h.eval D y -
                      kPar_h.eval D y * discreteDPar D u B E_h idxP 0 (x 0) (x 1) y.2.2.2) *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    discreteDPerp D u pz_h idxP 0 (x 0) (x 1) y.2.2.2) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP 0 (x 0) (x 1) y
            else 0) = 0 := by
        intro x _
        have hzero_y : ∀ y ∈ D.bundles 0,
            (if y.2.2.2 ∈ (D.rMesh.grid 0).cell 0 then
              2 * Real.pi * x 1 * N_h 0 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (omega_h.eval D y * kPar_h.eval D y *
                    discreteDPerp D u E_h idxP 0 (x 0) (x 1) y.2.2.2 *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    (1 - discreteDPar D u B pz_h idxP 0 (x 0) (x 1) y.2.2.2) -
                  omega_h.eval D y *
                    (omega_h.eval D y -
                      kPar_h.eval D y * discreteDPar D u B E_h idxP 0 (x 0) (x 1) y.2.2.2) *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    discreteDPerp D u pz_h idxP 0 (x 0) (x 1) y.2.2.2) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP 0 (x 0) (x 1) y
            else 0) = 0 := by
          intro y _
          split_ifs
          · rw [hpz_perp0]
            have hN0 : D.pMesh.N 0 = 2 := rfl
            have hN1 : D.pMesh.N 1 = 2 := rfl
            have h0 : idxP 0 = 0 ∨ idxP 0 = 1 := by
              have := (idxP 0).isLt
              rcases h : (idxP 0).val with _ | _ | n
              · left; exact Fin.ext h
              · right; exact Fin.ext h
              · omega
            rcases h0 with idx | idx
            · have hp1 : discreteDPar D u B pz_h idxP 0 (x 0) (x 1) y.2.2.2 = 1 := by
                rw [hidx_eq, idx]; exact hpz_par_i0 (idxP 1) x y.2.2.2
              rw [hp1]; ring
            · have h1 : idxP 1 = 0 ∨ idxP 1 = 1 := by
                have := (idxP 1).isLt
                rcases h : (idxP 1).val with _ | _ | n
                · left; exact Fin.ext h
                · right; exact Fin.ext h
                · omega
              rcases h1 with jdx | jdx
              · exfalso; apply hne
                rw [hidx_eq, idx, jdx]
              · have he0 : discreteDPerp D u E_h idxP 0 (x 0) (x 1) y.2.2.2 = 0 := by
                  rw [hidx_eq, idx, jdx]; exact hE_perp_j1 x y.2.2.2
                rw [he0]; ring
          · rfl
        rw [setIntegral_congr_fun (D.hbundles_meas 0) hzero_y, integral_zero]
      rw [setIntegral_congr_fun (D.pMesh.measurableSet_cell _) hzero_x, integral_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hmid_p0 : gp0.midpoint 1 = L / 2 := by
    simp [Grid1D.midpoint_apply, Grid1D.lower_apply, Grid1D.upper_apply, gp0]
  have hmid_q0 : gp1.midpoint 0 = L / 4 := by
    simp [Grid1D.midpoint_apply, Grid1D.lower_apply, Grid1D.upper_apply, gp1]; ring
  have hmid_q1 : gp1.midpoint 1 = 3 * L / 4 := by
    simp [Grid1D.midpoint_apply, Grid1D.lower_apply, Grid1D.upper_apply, gp1]; ring
  have hfin_bound : C * Real.exp (-L ^ 2) <
      |particleInner D pz_h dt_f_h + plasmonInner D kz_h dt_N_h| := by
    rw [hmom_val]
    have hgE10 : gE 1 0 = Real.sqrt (1 + (L / 2) ^ 2 + (L / 4) ^ 2) := by
      dsimp only [gE]; rw [hmid_p0, hmid_q0]
    have hgE11 : gE 1 1 = Real.sqrt (1 + (L / 2) ^ 2 + (3 * L / 4) ^ 2) := by
      dsimp only [gE]; rw [hmid_p0, hmid_q1]
    have hgf10 : gf 1 0 = (1 + (L / 2) ^ 2 + (L / 4) ^ 2)⁻¹ ^ 3 := by
      dsimp only [gf]; rw [hmid_p0, hmid_q0]
    have hgf11 : gf 1 1 = (1 + (L / 2) ^ 2 + (3 * L / 4) ^ 2)⁻¹ ^ 3 := by
      dsimp only [gf]; rw [hmid_p0, hmid_q1]
    dsimp only [dE10, df10]
    rw [hgE11, hgE10, hgf11, hgf10]
    exact powerLaw_algebraic_bound hC hL3 hL_exp
  refine ⟨L, D, u, B, kPar_h, omega_h, kz_h, E_h, pz_h, f_h, dt_f_h, N_h, dt_N_h, B_eps,
    hL3, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, hB_eps_bounds, ?_, ?_, ?_, hsol,
    hfin_bound⟩
  · intro i j; simp [E_h, liftPR, gE, D, pMesh]
  · intro i j; simp [pz_h, liftPR, gpz, D, pMesh]
  · intro i j; simp [f_h, liftPR, gf, D, pMesh]

end Papers.arxiv_2505_20210
