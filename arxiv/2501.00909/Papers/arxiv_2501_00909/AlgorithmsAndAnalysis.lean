module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnan Xia, Cunhua Pan, Hong Ren, Zhiyuan
   Yu, Yasheng Jin, Jiangzhou Wang, "RIS-Aided Integrated Sensing and Communication Systems
   under Dual-polarized Channels", arXiv:2501.00909 (v1), https://arxiv.org/abs/2501.00909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00909.Defs
public import Papers.arxiv_2501_00909.WmmseReformulation
public import Papers.arxiv_2501_00909.PhaseShiftMM
public import Papers.arxiv_2501_00909.PrecodingPenalty
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Penalty-Based and Alternating Optimization Algorithms, Complexity, and Section V Analysis

WMMSE offsets, PDD (`Alg-pdd`) convergence, AO (`overallAlg`) monotonicity and step-6
counterexample, complexity counts, and Section V channel, quantization, and beampattern models.

## Main declarations
* WMMSE & PDD: `phaseWmmseConst`, `wmmseMinObj_eq_{phaseRawObj,precodingWmmseObj}_add_const`,
  `PddState`, `pddInit{,_invariant}`, `sensingSphereWitness`, `cal{Y,Z}OptUpdate{,_optimal}`,
  `pddInnerStep{,_feasible_and_descent}`, `pddOuterPenalty`, `pdd_zero_residual_feasible`.
* AO & Sec. IV-D/V: `mmIterate{,_feasible_and_descent}`, `ao{UWPhi,Outer}Step_sumRate_monotone`,
  `aoConvergenceResidual`, `overallAlg_step6_errata_counterexample`, `complexity*`,
  `xi_card_eq`, `xi_card_cube_and_sq`, `pathLossDb`, `xpdDbToBeta`, `sp{RicianChannel,SumRateNat}`,
  `discretePhaseSet`, `dp_blockDiag_sumRateNat_eq_sp_sum`, `{vert,horiz,total}Beampattern`.
* Source correspondence & notes: `isac_polarization.tex` Secs. IV-C/D, V (lines 632–1008);
  line 828 (`overallAlg` step 6: stale `Φ^{(n)}` vs `Φ^{(n+1)}`), line 842 (`8L³+4T_MM L²`).
-/

public section
namespace Papers.arxiv_2501_00909

open Complex Matrix
open scoped Matrix ComplexOrder Matrix.Norms.Frobenius

section WmmseCrossSectionLinks
/-- Trace and log-det offset between `wmmseMinObj` and `phaseRawObj` / `precodingWmmseObj`. -/
noncomputable def phaseWmmseConst {K : ℕ} (σ : Fin K → ℝ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ k, (((((σ k ^ 2 : ℝ) : ℂ) • (W k * (U k)ᴴ * U k) + W k).trace).re -
    Real.log ((W k).det).re)
lemma phaseWmmseConst_def {K : ℕ} (σ : Fin K → ℝ) (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) :
    phaseWmmseConst σ U W = ∑ k, (((((σ k ^ 2 : ℝ) : ℂ) • (W k * (U k)ᴴ * U k) +
      W k).trace).re - Real.log ((W k).det).re) := by rfl
/-- Exact equality relating `wmmseMinObj` to `phaseRawObj` plus `phaseWmmseConst`. -/
theorem wmmseMinObj_eq_phaseRawObj_add_const {K N_t L : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (Φ : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    wmmseMinObj (fun k ↦ effectiveChannel (H_d k) (H_r k) Φ G) F σ U W =
      phaseRawObj H_d H_r G F U W Φ + phaseWmmseConst σ U W := by
  rw [wmmseMinObj_def, phaseRawObj_def, phaseWmmseConst_def, Complex.re_sum,
    ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mseMatrix_def]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
    Matrix.trace_sub, Matrix.mul_assoc, Complex.add_re, Complex.sub_re, Complex.neg_re]; ring
/-- Exact equality relating `wmmseMinObj` to `precodingWmmseObj` plus `phaseWmmseConst`. -/
theorem wmmseMinObj_eq_precodingWmmseObj_add_const {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseMinObj H F σ U W = precodingWmmseObj H U W F + phaseWmmseConst σ U W := by
  have hswap : ∑ k, ((W k * (U k)ᴴ * H k * (∑ m, F m * (F m)ᴴ) * (H k)ᴴ * U k).trace).re =
      ∑ k, (((F k)ᴴ * (∑ m, (H m)ᴴ * U m * W m * (U m)ᴴ * H m) * F k).trace).re := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ congrArg Complex.re <|
      by simpa only [Matrix.mul_assoc] using
        Matrix.trace_mul_comm (W k * (U k)ᴴ * H k * F m) ((F m)ᴴ * (H k)ᴴ * U k)
  rw [wmmseMinObj_def, precodingWmmseObj_def, phaseWmmseConst_def]
  simp_rw [mseMatrix_def, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_sub, Matrix.mul_assoc, Complex.add_re, Complex.sub_re]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp only [Matrix.mul_assoc] at hswap; rw [hswap]; ring
end WmmseCrossSectionLinks

section PddAlgorithmAndConvergence
variable {K N_t N_r L : ℕ}
/-- State variables `({F_k}, {X_k}, {Y_k}, {Z_k}, ρ)` of the penalty-based precoding loop. -/
@[ext] structure PddState (K N_t N_r : ℕ) where
  /-- Primal precoders `{F_k}`. -/ F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ
  /-- Power-splitting `{X_k}`. -/ X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ
  /-- Target-1 sensing `{Y_k}`. -/ Y : Fin K → Matrix (Fin N_r) (Fin 2) ℂ
  /-- Target-2 sensing `{Z_k}`. -/ Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ
  /-- Penalty `ρ`. -/ ρ : ℝ
section PddInit
variable (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
  (F₀ : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (ρ₀ : ℝ)
/-- Initial state of the penalty-based algorithm from feasible `F₀` and penalty `ρ₀`. -/
def pddInit : PddState K N_t N_r where
  F := F₀; X := F₀; Y := fun k ↦ V₁ * vertSelect N_t * F₀ k
  Z := fun k ↦ V₂ * horizSelect N_t * F₀ k; ρ := ρ₀
@[simp] lemma pddInit_F : (pddInit V₁ V₂ F₀ ρ₀).F = F₀ := by rfl
@[simp] lemma pddInit_X : (pddInit V₁ V₂ F₀ ρ₀).X = F₀ := by rfl
@[simp] lemma pddInit_Y : (pddInit V₁ V₂ F₀ ρ₀).Y = fun k ↦ V₁ * vertSelect N_t * F₀ k := by rfl
@[simp] lemma pddInit_Z : (pddInit V₁ V₂ F₀ ρ₀).Z = fun k ↦ V₂ * horizSelect N_t * F₀ k := by rfl
@[simp] lemma pddInit_ρ : (pddInit V₁ V₂ F₀ ρ₀).ρ = ρ₀ := by rfl
end PddInit
/-- Any `(P1)`-feasible initial precoder induces feasible auxiliary blocks and zero residual. -/
theorem pddInit_invariant (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ) {σ_r : ℝ} (hσ : 0 < σ_r)
    (P₀ γ₁_th γ₂_th : ℝ) (F₀ : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (φ : (Fin 2 × Fin 2) × Fin L → ℂ) (ρ₀ : ℝ)
    (hfeas : IsP1Feasible L V₁ V₂ σ_r P₀ γ₁_th γ₂_th F₀ φ) :
    IsCalXFeasible P₀ (pddInit V₁ V₂ F₀ ρ₀).X ∧ IsCalYFeasible γ₁_th σ_r
      (pddInit V₁ V₂ F₀ ρ₀).Y ∧ IsCalZFeasible γ₂_th σ_r (pddInit V₁ V₂ F₀ ρ₀).Z ∧
      penaltyResidual V₁ V₂ (pddInit V₁ V₂ F₀ ρ₀).F (pddInit V₁ V₂ F₀ ρ₀).X
        (pddInit V₁ V₂ F₀ ρ₀).Y (pddInit V₁ V₂ F₀ ρ₀).Z = 0 := by
  obtain ⟨hY, hZ, hX, _⟩ := (isP1Feasible_iff_auxFeasible V₁ V₂ hσ P₀ γ₁_th γ₂_th F₀ φ).mp hfeas
  exact ⟨hX, hY, hZ,
    (penaltyResidual_eq_zero_iff ..).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
/-- Explicit rank-one sphere witness achieving total Frobenius norm squared `r_th`. -/
noncomputable def sensingSphereWitness (r_th : ℝ) : Fin K → Matrix (Fin N_r) (Fin 2) ℂ :=
  fun k ↦ if k.val = 0 then Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then (Real.sqrt r_th : ℂ) else 0 else 0
lemma sensingSphereWitness_def (r_th : ℝ) : sensingSphereWitness (K := K) (N_r := N_r) r_th =
    fun k ↦ if k.val = 0 then Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val = 0 then (Real.sqrt r_th : ℂ) else 0 else 0 := by rfl
private lemma sum_frobeniusNormSq_sensingSphereWitness (hK : 0 < K) (hNr : 0 < N_r) {r_th : ℝ}
    (hr : 0 ≤ r_th) :
    ∑ k : Fin K, ‖sensingSphereWitness (K := K) (N_r := N_r) r_th k‖ ^ 2 = r_th := by
  rw [Finset.sum_eq_single (⟨0, hK⟩ : Fin K) (fun k _ hk ↦ by
      simp [sensingSphereWitness_def, show k.val ≠ 0 from fun h ↦ hk (Fin.ext h)]) (by simp),
    sensingSphereWitness_def]; dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Matrix.frobenius_norm_sq_eq_sum_normSq,
    Finset.sum_eq_single (⟨0, hNr⟩ : Fin N_r)
      (fun i _ hi ↦ by simp [show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)])
      (by simp), Fin.sum_univ_two]
  simp [Complex.normSq_ofReal, ← sq, Real.sq_sqrt hr]
private lemma sensingOptUpdate_optimal (B : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) {γ_th : ℝ}
    (σ_r : ℝ) (hK : 0 < K) (hNr : 0 < N_r) (hγ : 0 ≤ γ_th) :
    let opt := if 0 < ∑ k, ‖B k‖ ^ 2 then
      sensingAuxSol (sensingAuxOptMu B (γ_th * σ_r ^ 2)) B
      else sensingSphereWitness (γ_th * σ_r ^ 2)
    IsSensingAuxFeasible (γ_th * σ_r ^ 2) opt ∧ ∀ Y, IsSensingAuxFeasible (γ_th * σ_r ^ 2) Y →
      sensingAuxObj B opt ≤ sensingAuxObj B Y := by
  intro opt; dsimp only [opt]; split_ifs with hM
  · obtain ⟨hμ, hfeas, _, _, _, hopt⟩ :=
      sensingAux_global_min_of_pos B hM (mul_nonneg hγ (sq_nonneg σ_r))
    refine ⟨hfeas, fun Y hY ↦ ?_⟩
    have h0 : 0 ≤ sensingAuxObj (sensingAuxSol (sensingAuxOptMu B (γ_th * σ_r ^ 2)) B) Y :=
      by rw [sensingAuxObj_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [(hopt Y hY).1, mul_nonneg (sub_nonneg.mpr hμ.2.le) h0]
  · obtain ⟨hmin, hsp, _, _⟩ := sensingAux_global_min_of_zero B (le_antisymm (not_lt.mp hM)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (mul_nonneg hγ (sq_nonneg σ_r))
    obtain ⟨hfeas, hobj⟩ := hsp _
      (sum_frobeniusNormSq_sensingSphereWitness hK hNr (mul_nonneg hγ (sq_nonneg σ_r)))
    exact ⟨hfeas, fun Y hY ↦ hobj.le.trans (hmin Y hY)⟩
/-- Deterministic global minimizer for `{Y_k}` handling both positive and zero `M`. -/
noncomputable def calYOptUpdate (V₁ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (γ₁_th σ_r : ℝ) :
    Fin K → Matrix (Fin N_r) (Fin 2) ℂ :=
  if 0 < ∑ k, ‖V₁ * vertSelect N_t * F k‖ ^ 2 then
    calYSol (calYOptMu V₁ F γ₁_th σ_r) V₁ F else sensingSphereWitness (γ₁_th * σ_r ^ 2)
lemma calYOptUpdate_def (V₁ F γ₁_th σ_r) : calYOptUpdate (K := K) (N_t := N_t) (N_r := N_r) V₁ F
    γ₁_th σ_r = if 0 < ∑ k, ‖V₁ * vertSelect N_t * F k‖ ^ 2 then
    calYSol (calYOptMu V₁ F γ₁_th σ_r) V₁ F else sensingSphereWitness (γ₁_th * σ_r ^ 2) := by rfl
/-- Deterministic global minimizer for `{Z_k}` handling both positive and zero `M`. -/
noncomputable def calZOptUpdate (V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (γ₂_th σ_r : ℝ) :
    Fin K → Matrix (Fin N_r) (Fin 2) ℂ :=
  if 0 < ∑ k, ‖V₂ * horizSelect N_t * F k‖ ^ 2 then
    calZSol (calZOptMu V₂ F γ₂_th σ_r) V₂ F else sensingSphereWitness (γ₂_th * σ_r ^ 2)
lemma calZOptUpdate_def (V₂ F γ₂_th σ_r) : calZOptUpdate (K := K) (N_t := N_t) (N_r := N_r) V₂ F
    γ₂_th σ_r = if 0 < ∑ k, ‖V₂ * horizSelect N_t * F k‖ ^ 2 then
    calZSol (calZOptMu V₂ F γ₂_th σ_r) V₂ F else sensingSphereWitness (γ₂_th * σ_r ^ 2) := by rfl
/-- `calYOptUpdate` produces a feasible global minimizer of the `{Y_k}` subproblem. -/
theorem calYOptUpdate_optimal (V₁ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {γ₁_th : ℝ} (σ_r : ℝ)
    (hK : 0 < K) (hNr : 0 < N_r) (hγ : 0 ≤ γ₁_th) :
    IsCalYFeasible γ₁_th σ_r (calYOptUpdate V₁ F γ₁_th σ_r) ∧ ∀ Y, IsCalYFeasible γ₁_th σ_r Y →
      calYObj V₁ F (calYOptUpdate V₁ F γ₁_th σ_r) ≤ calYObj V₁ F Y := by
  have h := sensingOptUpdate_optimal (fun k ↦ V₁ * vertSelect N_t * F k) σ_r hK hNr hγ
  rw [calYOptUpdate_def, calYSol_def, calYOptMu_def]
  exact ⟨(isCalYFeasible_iff _ _ _).mpr ((isSensingAuxFeasible_iff _ _).mp h.1), fun Y hY ↦ by
    simpa only [calYObj_def] using h.2 Y ((isSensingAuxFeasible_iff _ _).mpr
      ((isCalYFeasible_iff _ _ _).mp hY))⟩
/-- `calZOptUpdate` produces a feasible global minimizer of the `{Z_k}` subproblem. -/
theorem calZOptUpdate_optimal (V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {γ₂_th : ℝ} (σ_r : ℝ)
    (hK : 0 < K) (hNr : 0 < N_r) (hγ : 0 ≤ γ₂_th) :
    IsCalZFeasible γ₂_th σ_r (calZOptUpdate V₂ F γ₂_th σ_r) ∧ ∀ Z, IsCalZFeasible γ₂_th σ_r Z →
      calZObj V₂ F (calZOptUpdate V₂ F γ₂_th σ_r) ≤ calZObj V₂ F Z := by
  have h := sensingOptUpdate_optimal (fun k ↦ V₂ * horizSelect N_t * F k) σ_r hK hNr hγ
  rw [calZOptUpdate_def, calZSol_def, calZOptMu_def]
  exact ⟨(isCalZFeasible_iff _ _ _).mpr ((isSensingAuxFeasible_iff _ _).mp h.1), fun Z hZ ↦ by
    simpa only [calZObj_def] using h.2 Z ((isSensingAuxFeasible_iff _ _).mpr
      ((isCalZFeasible_iff _ _ _).mp hZ))⟩
/-- One block-coordinate-descent iteration of the inner layer of Algorithm 2 (`Alg-pdd`). -/
noncomputable def pddInnerStep (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (P₀ γ₁_th γ₂_th σ_r : ℝ) (st : PddState K N_t N_r) : PddState K N_t N_r :=
  let F' := calFSol H U W V₁ V₂ st.ρ st.X st.Y st.Z
  { F := F', X := calXSol (calXOptTau F' P₀) F', Y := calYOptUpdate V₁ F' γ₁_th σ_r,
    Z := calZOptUpdate V₂ F' γ₂_th σ_r, ρ := st.ρ }
lemma pddInnerStep_def (H U W V₁ V₂ P₀ γ₁_th γ₂_th σ_r st) :
    pddInnerStep (K := K) (N_t := N_t) (N_r := N_r) H U W V₁ V₂ P₀ γ₁_th γ₂_th σ_r st =
      let F' := calFSol H U W V₁ V₂ st.ρ st.X st.Y st.Z
      { F := F', X := calXSol (calXOptTau F' P₀) F', Y := calYOptUpdate V₁ F' γ₁_th σ_r,
        Z := calZOptUpdate V₂ F' γ₂_th σ_r, ρ := st.ρ } := by rfl
/-- Every inner iteration preserves auxiliary feasibility and decreases `penaltyInnerObj`. -/
theorem pddInnerStep_feasible_and_descent (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    {P₀ γ₁_th γ₂_th : ℝ} (σ_r : ℝ) (st : PddState K N_t N_r) (hK : 0 < K) (hNr : 0 < N_r)
    (hρ : 0 < st.ρ) (hP₀ : 0 < P₀) (hγ₁ : 0 ≤ γ₁_th) (hγ₂ : 0 ≤ γ₂_th)
    (hW : ∀ m, (W m).PosSemidef) (hfeas : IsCalXFeasible P₀ st.X ∧
      IsCalYFeasible γ₁_th σ_r st.Y ∧ IsCalZFeasible γ₂_th σ_r st.Z) :
    let st' := pddInnerStep H U W V₁ V₂ P₀ γ₁_th γ₂_th σ_r st
    IsCalXFeasible P₀ st'.X ∧ IsCalYFeasible γ₁_th σ_r st'.Y ∧ IsCalZFeasible γ₂_th σ_r st'.Z ∧
      penaltyInnerObj H U W V₁ V₂ st.ρ st'.X st'.Y st'.Z st'.F ≤
        penaltyInnerObj H U W V₁ V₂ st.ρ st.X st.Y st.Z st.F := by
  dsimp only; rw [pddInnerStep_def]; dsimp only
  set F' := calFSol H U W V₁ V₂ st.ρ st.X st.Y st.Z; set X' := calXSol (calXOptTau F' P₀) F'
  have hY := calYOptUpdate_optimal V₁ F' σ_r hK hNr hγ₁
  have hZ := calZOptUpdate_optimal V₂ F' σ_r hK hNr hγ₂
  refine ⟨calXSol_feasible F' hP₀, hY.1, hZ.1, ?_⟩; have htau : 0 ≤ 1 + calXOptTau F' P₀ := by
    rw [calXOptTau_def]; split_ifs <;> linarith [Real.sqrt_nonneg (totalTransmitPower F' / P₀)]
  have hX : calXObj F' X' ≤ calXObj F' st.X := by
    have h0 : 0 ≤ calXObj X' st.X :=
      by rw [calXObj_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [(calXSol_global_min F' hP₀ hfeas.1).1, mul_nonneg htau h0]
  have hsp (X Y Z) : penaltyInnerObj H U W V₁ V₂ st.ρ X Y Z F' = precodingWmmseObj H U W F' +
      (1 / (2 * st.ρ)) * (calXObj F' X + calYObj V₁ F' Y + calZObj V₂ F' Z) := by
    rw [penaltyInnerObj_def, penaltyResidual_def, calXObj_def, calYObj_def, calZObj_def,
      sensingAuxObj_def, sensingAuxObj_def]
  refine le_trans ?_ (calFSol_global_min H U W V₁ V₂ hρ hW st.X st.Y st.Z st.F).1
  rw [hsp X', hsp st.X st.Y st.Z]
  linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add hX (hY.2 st.Y hfeas.2.1))
    (hZ.2 st.Z hfeas.2.2)) (by positivity : 0 ≤ 1 / (2 * st.ρ))]
/-- Geometric outer-layer penalty sequence `ρ^{[m]} = c^m ρ₀`. -/
def pddOuterPenalty (c ρ₀ : ℝ) (m : ℕ) : ℝ := c ^ m * ρ₀
lemma pddOuterPenalty_def (c ρ₀ : ℝ) (m : ℕ) : pddOuterPenalty c ρ₀ m = c ^ m * ρ₀ := by rfl
/-- Positivity of `pddOuterPenalty` for `0 < c` and `0 < ρ₀`. -/
theorem pddOuterPenalty_pos {c ρ₀ : ℝ} (hc : 0 < c) (hρ₀ : 0 < ρ₀) (m : ℕ) :
    0 < pddOuterPenalty c ρ₀ m := mul_pos (pow_pos hc m) hρ₀
/-- Strict anti-monotonicity of `pddOuterPenalty` for `0 < c < 1` and `0 < ρ₀`. -/
theorem pddOuterPenalty_strictAnti {c ρ₀ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hρ₀ : 0 < ρ₀) :
    StrictAnti (pddOuterPenalty c ρ₀) := fun _ _ hmn ↦
  mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hc0 hc1 hmn) hρ₀
/-- The outer penalty parameter converges to `0` as `m → ∞` when `0 ≤ c < 1`. -/
theorem pddOuterPenalty_tendsto_zero {c ρ₀ : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Filter.Tendsto (pddOuterPenalty c ρ₀) Filter.atTop (nhds 0) := by
  simpa only [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const
    ρ₀).congr fun m ↦ (pddOuterPenalty_def c ρ₀ m).symm
/-- The outer penalty weight `1 / (2 ρ^{[m]})` diverges to `+∞` for `0 < c < 1` and `0 < ρ₀`. -/
theorem pddPenaltyWeight_tendsto_atTop {c ρ₀ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hρ₀ : 0 < ρ₀) :
    Filter.Tendsto (fun m ↦ 1 / (2 * pddOuterPenalty c ρ₀ m)) Filter.atTop Filter.atTop := by
  have h2 : Filter.Tendsto (fun m ↦ 2 * pddOuterPenalty c ρ₀ m) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [mul_zero] using (pddOuterPenalty_tendsto_zero hc0.le hc1).const_mul 2)
    (Filter.Eventually.of_forall fun m ↦ mul_pos two_pos (pddOuterPenalty_pos hc0 hρ₀ m))
  have hinv : Filter.Tendsto (fun m ↦ (2 * pddOuterPenalty c ρ₀ m)⁻¹) Filter.atTop Filter.atTop :=
    h2.inv_tendsto_nhdsGT_zero
  simpa only [one_div] using hinv
/-- Penalty residual bound `penaltyResidual ≤ 2 ρ (penaltyInnerObj - precodingWmmseObj)`. -/
theorem penaltyResidual_le_of_penaltyInnerObj_le (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    penaltyResidual V₁ V₂ F X Y Z ≤
      2 * ρ * (penaltyInnerObj H U W V₁ V₂ ρ X Y Z F - precodingWmmseObj H U W F) := by
  rw [penaltyInnerObj_def]; exact (show 2 * ρ * (precodingWmmseObj H U W F + 1 / (2 * ρ) *
    penaltyResidual V₁ V₂ F X Y Z - precodingWmmseObj H U W F) =
    penaltyResidual V₁ V₂ F X Y Z by field_simp [hρ.ne']; ring).ge
/-- Vanishing penalty residual transfers auxiliary feasibility directly to `(P1)` feasibility. -/
theorem pdd_zero_residual_feasible (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ) {σ_r : ℝ}
    (hσ : 0 < σ_r) (P₀ γ₁_th γ₂_th : ℝ) (F X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) (φ : (Fin 2 × Fin 2) × Fin L → ℂ)
    (hX : IsCalXFeasible P₀ X) (hY : IsCalYFeasible γ₁_th σ_r Y)
    (hZ : IsCalZFeasible γ₂_th σ_r Z) (hres : penaltyResidual V₁ V₂ F X Y Z = 0)
    (hφ : IsUnitModulus φ) : IsP1Feasible L V₁ V₂ σ_r P₀ γ₁_th γ₂_th F φ := by
  obtain ⟨hXF, hYF, hZF⟩ := (penaltyResidual_eq_zero_iff V₁ V₂ F X Y Z).mp hres
  exact (isP1Feasible_iff_auxFeasible V₁ V₂ hσ P₀ γ₁_th γ₂_th F φ).mpr
    ⟨by simpa only [funext hYF] using hY, by simpa only [funext hZF] using hZ,
      by simpa only [funext hXF] using hX, hφ⟩
end PddAlgorithmAndConvergence

section AoAlgorithmAndStep6
variable {K N_t N_r L : ℕ}
private lemma diag2_inv (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal fun p : Fin 2 ↦ if p = 0 then a else b)⁻¹ =
      Matrix.diagonal fun p : Fin 2 ↦ if p = 0 then a⁻¹ else b⁻¹ := Matrix.inv_eq_right_inv <| by
  rw [Matrix.diagonal_mul_diagonal]; ext p q; fin_cases p <;> fin_cases q <;> simp [ha, hb]
section AoMM
variable [NeZero L] (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
  (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
  (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
/-- `t`-step MM iteration for the DP RIS phase-shift vector `φ`. -/
noncomputable def mmIterate (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (hW : ∀ k, (W k).IsHermitian) :
    ℕ → ((Fin 2 × Fin 2) × Fin L → ℂ) → ((Fin 2 × Fin 2) × Fin L → ℂ)
  | 0, φ => φ
  | t + 1, φ => let Ξ := repairedXi (phaseCoeffF H_r U W) (phaseCoeffC G F)
    let hΞ := repairedXi_isHermitian (phaseCoeffF_isHermitian H_r U W hW)
      (phaseCoeffC_isHermitian G F)
    mmPhaseUpdate (mmDirectionVec Ξ hΞ.maxEigenvalue (mmIterate F U W hW t φ)
      (phaseVecXi (phaseCoeffP H_d H_r G F U W)))
@[simp] lemma mmIterate_zero (F U W hW φ) : mmIterate H_d H_r G F U W hW 0 φ = φ := by rfl
@[simp] lemma mmIterate_succ (F U W hW t φ) : mmIterate H_d H_r G F U W hW (t + 1) φ =
    let Ξ := repairedXi (phaseCoeffF H_r U W) (phaseCoeffC G F)
    let hΞ := repairedXi_isHermitian (phaseCoeffF_isHermitian H_r U W hW)
      (phaseCoeffC_isHermitian G F)
    mmPhaseUpdate (mmDirectionVec Ξ hΞ.maxEigenvalue (mmIterate H_d H_r G F U W hW t φ)
      (phaseVecXi (phaseCoeffP H_d H_r G F U W))) := by rfl
/-- Multi-step MM iteration preserves unit-modulus feasibility and decreases `phaseRawObj`. -/
theorem mmIterate_feasible_and_descent (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (hW : ∀ k, (W k).IsHermitian)
    (T : ℕ) {φ₀ : (Fin 2 × Fin 2) × Fin L → ℂ} (hφ₀ : IsUnitModulus φ₀) :
    IsUnitModulus (mmIterate H_d H_r G F U W hW T φ₀) ∧
      phaseRawObj H_d H_r G F U W (dpRisMatrix (mmIterate H_d H_r G F U W hW T φ₀)) ≤
        phaseRawObj H_d H_r G F U W (dpRisMatrix φ₀) := by
  induction T with | zero => exact ⟨hφ₀, le_rfl⟩ | succ t ih =>
    obtain ⟨hn, hs⟩ := phaseRawObj_mmPhaseUpdate_le H_d H_r G F U W hW ih.1
    exact ⟨hn, hs.trans ih.2⟩
/-- Updating `(U, W)` at `φ₀` and running `T` MM steps preserves feasibility and `sumRateNat`. -/
theorem aoUWPhiStep_sumRate_monotone (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) (T : ℕ) {φ₀ : (Fin 2 × Fin 2) × Fin L → ℂ}
    (hφ₀ : IsUnitModulus φ₀) :
    let H := fun φ k ↦ effectiveChannel (H_d k) (H_r k) (dpRisMatrix φ) G
    let U := optFilter (H φ₀) F σ; let W := fun k ↦ optWeight (H φ₀) F σ k (U k)
    let hW : ∀ k, (W k).IsHermitian :=
      fun k ↦ (optWeight_posDef (H φ₀) F (hσ k) (U k)).isHermitian
    let φ₁ := mmIterate H_d H_r G F U W hW T φ₀
    IsUnitModulus φ₁ ∧ sumRateNat (H φ₀) F σ ≤ sumRateNat (H φ₁) F σ := by
  intro H U W hW φ₁; obtain ⟨hφ₁, _⟩ := mmIterate_feasible_and_descent H_d H_r G F U W hW T hφ₀
  exact ⟨hφ₁, by linarith [wmmseMinObj_opt_eq_sub_sumRateNat (H φ₀) F hσ,
    sub_sumRateNat_le_wmmseMinObj (H φ₁) F hσ U (fun k ↦ optWeight_posDef (H φ₀) F (hσ k) (U k)),
    wmmseMinObj_eq_phaseRawObj_add_const H_d H_r G F σ U W (dpRisMatrix φ₀),
    wmmseMinObj_eq_phaseRawObj_add_const H_d H_r G F σ U W (dpRisMatrix φ₁)]⟩
/-- One full outer AO iteration updating `(U, W)`, `φ₁` via MM, and `F₁` via `H(φ₁)` preserves
`(P1)` feasibility and monotonically non-decreases both `sumRateNat` and `sumRateBit`. -/
theorem aoOuterStep_sumRate_monotone (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) {σ_r : ℝ} (hσ_r : 0 < σ_r) (P₀ γ₁_th γ₂_th : ℝ)
    (T : ℕ) (F₀ F₁ : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    {φ₀ : (Fin 2 × Fin 2) × Fin L → ℂ} (hφ₀ : IsUnitModulus φ₀) (hX₁ : IsCalXFeasible P₀ F₁)
    (hY₁ : IsCalYFeasible γ₁_th σ_r (fun k ↦ V₁ * vertSelect N_t * F₁ k))
    (hZ₁ : IsCalZFeasible γ₂_th σ_r (fun k ↦ V₂ * horizSelect N_t * F₁ k))
    (hF₁_desc :
      let H := fun φ k ↦ effectiveChannel (H_d k) (H_r k) (dpRisMatrix φ) G
      let U := optFilter (H φ₀) F₀ σ; let W := fun k ↦ optWeight (H φ₀) F₀ σ k (U k)
      let hW : ∀ k, (W k).IsHermitian :=
        fun k ↦ (optWeight_posDef (H φ₀) F₀ (hσ k) (U k)).isHermitian
      let φ₁ := mmIterate H_d H_r G F₀ U W hW T φ₀
      precodingWmmseObj (H φ₁) U W F₁ ≤ precodingWmmseObj (H φ₁) U W F₀) :
    let H := fun φ k ↦ effectiveChannel (H_d k) (H_r k) (dpRisMatrix φ) G
    let U := optFilter (H φ₀) F₀ σ; let W := fun k ↦ optWeight (H φ₀) F₀ σ k (U k)
    let hW : ∀ k, (W k).IsHermitian :=
      fun k ↦ (optWeight_posDef (H φ₀) F₀ (hσ k) (U k)).isHermitian
    let φ₁ := mmIterate H_d H_r G F₀ U W hW T φ₀
    IsP1Feasible L V₁ V₂ σ_r P₀ γ₁_th γ₂_th F₁ φ₁ ∧
      sumRateNat (H φ₀) F₀ σ ≤ sumRateNat (H φ₁) F₁ σ ∧
      sumRateBit (H φ₀) F₀ σ ≤ sumRateBit (H φ₁) F₁ σ := by
  intro H U W hW φ₁
  have hW_pd : ∀ k, (W k).PosDef := fun k ↦ optWeight_posDef (H φ₀) F₀ (hσ k) (U k)
  obtain ⟨hφ₁, _⟩ := mmIterate_feasible_and_descent H_d H_r G F₀ U W hW T hφ₀
  have hnat : sumRateNat (H φ₀) F₀ σ ≤ sumRateNat (H φ₁) F₁ σ := by
    linarith [wmmseMinObj_opt_eq_sub_sumRateNat (H φ₀) F₀ hσ,
      sub_sumRateNat_le_wmmseMinObj (H φ₁) F₁ hσ U hW_pd,
      wmmseMinObj_eq_phaseRawObj_add_const H_d H_r G F₀ σ U W (dpRisMatrix φ₀),
      wmmseMinObj_eq_phaseRawObj_add_const H_d H_r G F₀ σ U W (dpRisMatrix φ₁),
      wmmseMinObj_eq_precodingWmmseObj_add_const (H φ₁) F₀ σ U W,
      wmmseMinObj_eq_precodingWmmseObj_add_const (H φ₁) F₁ σ U W]
  rw [sumRateBit_eq_sumRateNat_div_log_two, sumRateBit_eq_sumRateNat_div_log_two]
  exact ⟨(isP1Feasible_iff_auxFeasible V₁ V₂ hσ_r P₀ γ₁_th γ₂_th F₁ φ₁).mpr
    ⟨hY₁, hZ₁, hX₁, hφ₁⟩, hnat, div_le_div_of_nonneg_right hnat (Real.log_pos one_lt_two).le⟩
end AoMM
section AoResidual
variable (φ₀ φ₁ : (Fin 2 × Fin 2) × Fin L → ℂ)
  (F₀ F₁ : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
/-- Frobenius-norm outer convergence residual `max(‖Φ₁ - Φ₀‖_F, ‖F₁ - F₀‖_F)`. -/
noncomputable def aoConvergenceResidual : ℝ :=
  max (Real.sqrt (‖dpRisMatrix φ₁ - dpRisMatrix φ₀‖ ^ 2))
    (Real.sqrt (∑ k, ‖F₁ k - F₀ k‖ ^ 2))
lemma aoConvergenceResidual_def :
    aoConvergenceResidual (K := K) (N_t := N_t) (L := L) φ₀ φ₁ F₀ F₁ =
      max (Real.sqrt (‖dpRisMatrix φ₁ - dpRisMatrix φ₀‖ ^ 2))
        (Real.sqrt (∑ k, ‖F₁ k - F₀ k‖ ^ 2)) := by rfl
lemma aoConvergenceResidual_nonneg : 0 ≤ aoConvergenceResidual φ₀ φ₁ F₀ F₁ := by
  rw [aoConvergenceResidual_def]; exact le_max_of_le_left (Real.sqrt_nonneg _)
/-- `aoConvergenceResidual` vanishes if and only if both `φ` and `F` are stationary. -/
theorem aoConvergenceResidual_eq_zero_iff :
    aoConvergenceResidual φ₀ φ₁ F₀ F₁ = 0 ↔ φ₁ = φ₀ ∧ F₁ = F₀ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp [aoConvergenceResidual_def]⟩
  rw [aoConvergenceResidual_def] at h
  have hφ : dpRisMatrix φ₁ = dpRisMatrix φ₀ := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((Real.sqrt_eq_zero (sq_nonneg _)).mp
      (le_antisymm (h ▸ le_max_left _ _) (Real.sqrt_nonneg _)))))
  have hF : ∑ k, ‖F₁ k - F₀ k‖ ^ 2 = 0 := (Real.sqrt_eq_zero (Finset.sum_nonneg
    fun _ _ ↦ sq_nonneg _)).mp
    (le_antisymm (h ▸ le_max_right _ _) (Real.sqrt_nonneg _))
  exact ⟨by ext ⟨⟨p, q⟩, l⟩; simpa only [dpRisMatrix_apply_same] using
      congrArg (fun M ↦ M (p, l) (q, l)) hφ,
    by ext k i j; exact congrArg (fun M ↦ M i j) (sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hF k (Finset.mem_univ k)))))⟩
end AoResidual
private lemma ex_quad_min (x y u v : ℂ)
    (hpow : Complex.normSq x + Complex.normSq y + Complex.normSq u + Complex.normSq v ≤ 1) :
    -2 * Real.sqrt 10 / 100 + 10 / 10100 ≤ -2 * (x + 3 * y).re / 100 +
      (Complex.normSq (x + 3 * y) + Complex.normSq (u + 3 * v)) / 10100 := by
  set s := x + 3 * y; have hid : 10 * (Complex.normSq x + Complex.normSq y) - Complex.normSq s =
      Complex.normSq (3 * x - y) := by
    simp only [s, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hs_nsq : Complex.normSq s ≤ 10 := by
    linarith [Complex.normSq_nonneg (3 * x - y), Complex.normSq_nonneg u, Complex.normSq_nonneg v]
  have hs_sq : s.re ^ 2 ≤ Complex.normSq s := by
    rw [Complex.normSq_apply, sq]; exact le_add_of_nonneg_right (mul_self_nonneg s.im)
  have hs_re : s.re ≤ Real.sqrt 10 := by
    nlinarith [Real.sqrt_nonneg 10, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  have h4 : Real.sqrt 10 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hnn := mul_nonneg (sub_nonneg.mpr hs_re) (by linarith : 0 ≤ 202 - Real.sqrt 10 - s.re)
  linarith [Complex.normSq_nonneg (u + 3 * v), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
    (by ring : 202 * Real.sqrt 10 - Real.sqrt 10 ^ 2 - 202 * s.re + s.re ^ 2 =
      (Real.sqrt 10 - s.re) * (202 - Real.sqrt 10 - s.re))]
private lemma ex_precodingWmmseObj_eq {H0 : Fin 1 → Matrix (Fin 2) (Fin 2 × Fin 1) ℂ}
    {U0 W0 : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H0 0 = Matrix.of fun r (q, _) ↦ if r = 0 then (if q = 0 then 1 else 3) else 0)
    (hU : U0 0 = Matrix.of fun r j ↦ if r = 0 ∧ j = 0 then ((101⁻¹ : ℝ) : ℂ) else 0)
    (hW : W0 0 = Matrix.diagonal fun r ↦ if r = 0 then ((101 / 100 : ℝ) : ℂ) else 1)
    (F : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ) :
    precodingWmmseObj H0 U0 W0 F = -2 * (F 0 (0, 0) 0 + 3 * F 0 (1, 0) 0).re / 100 +
      (Complex.normSq (F 0 (0, 0) 0 + 3 * F 0 (1, 0) 0) +
        Complex.normSq (F 0 (0, 0) 1 + 3 * F 0 (1, 0) 1)) / 10100 := by
  have hA : (H0 0)ᴴ * U0 0 * W0 0 * (U0 0)ᴴ * H0 0 = Matrix.of fun (p, _) (q, _) ↦
      (((if p = 0 then (1 : ℝ) else 3) * (if q = 0 then 1 else 3) / 10100 : ℝ) : ℂ) := by
    ext ⟨p, lp⟩ ⟨q, lq⟩; fin_cases p <;> fin_cases q <;> fin_cases lp <;> fin_cases lq <;>
      simp [hH, hU, hW, Matrix.mul_apply, Matrix.diagonal_apply, Complex.conj_ofNat] <;> norm_num
  have hB : W0 0 * (U0 0)ᴴ * H0 0 = Matrix.of fun r (q, _) ↦
      if r = 0 then (if q = 0 then ((1 / 100 : ℝ) : ℂ) else ((3 / 100 : ℝ) : ℂ)) else 0 := by
    ext r ⟨q, l⟩; fin_cases r <;> fin_cases q <;> fin_cases l <;>
      simp [hH, hU, hW, Matrix.mul_apply, Matrix.diagonal_apply, Complex.conj_ofNat] <;> norm_num
  have hC : (H0 0)ᴴ * U0 0 = Matrix.of fun (p, _) j ↦
      if j = 0 then (if p = 0 then ((101⁻¹ : ℝ) : ℂ) else ((3 / 101 : ℝ) : ℂ)) else 0 := by
    ext ⟨p, l⟩ j; fin_cases p <;> fin_cases l <;> fin_cases j <;>
      simp [hH, hU, Matrix.mul_apply, Complex.conj_ofNat]; norm_num
  rw [precodingWmmseObj_def, Fin.sum_univ_one, Fin.sum_univ_one, hB, hA]
  simp only [Matrix.mul_assoc]; rw [hC]
  simp [hW, Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_prod_type,
    Complex.normSq_apply]; ring
/-- Disproof for `overallAlg` step 6: when step 6 updates `F₁` using the stale phase vector
`φ₀` instead of `φ₁`, the global minimizer `F₁` for the stale WMMSE objective at `φ₀` can
strictly decrease the true sum rate `sumRateNat (H φ₁) · σ`. -/
theorem overallAlg_step6_errata_counterexample :
    ∃ (H_d H_r : Fin 1 → Matrix (Fin 2) (Fin 2 × Fin 1) ℂ)
      (G : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) (σ : Fin 1 → ℝ) (P₀ : ℝ)
      (F₀ F₁ : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ) (φ₀ : (Fin 2 × Fin 2) × Fin 1 → ℂ),
      (∀ k, 0 < σ k) ∧ 0 < P₀ ∧ H_r 0 ≠ 0 ∧ G ≠ 0 ∧
      IsUnitModulus φ₀ ∧ totalTransmitPower F₀ ≤ P₀ ∧ totalTransmitPower F₁ ≤ P₀ ∧
      let H := fun φ k ↦ effectiveChannel (H_d k) (H_r k) (dpRisMatrix φ) G
      let U₀ := optFilter (H φ₀) F₀ σ; let W₀ := fun k ↦ optWeight (H φ₀) F₀ σ k (U₀ k)
      ∀ hW₀ : ∀ k, (W₀ k).IsHermitian,
        let φ₁ := mmIterate H_d H_r G F₀ U₀ W₀ hW₀ 1 φ₀
        IsUnitModulus φ₁ ∧ φ₁ = (fun _ ↦ 1) ∧
        (∀ F, totalTransmitPower F ≤ P₀ →
          precodingWmmseObj (H φ₀) U₀ W₀ F₁ ≤ precodingWmmseObj (H φ₀) U₀ W₀ F) ∧
        precodingWmmseObj (H φ₀) U₀ W₀ F₁ < precodingWmmseObj (H φ₀) U₀ W₀ F₀ ∧
        sumRateNat (H φ₁) F₁ σ < sumRateNat (H φ₁) F₀ σ := by
  let H_d : Fin 1 → Matrix (Fin 2) (Fin 2 × Fin 1) ℂ :=
    fun _ ↦ Matrix.of fun r (q, _) ↦ if r = 0 then (if q = 0 then 11 else 2) else 0
  let H_r : Fin 1 → Matrix (Fin 2) (Fin 2 × Fin 1) ℂ :=
    fun _ ↦ Matrix.of fun r (p, _) ↦ if r = 0 ∧ p = 0 then 1 else 0
  let G : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
    Matrix.of fun (p, _) (q, _) ↦ if p = q then (if p = 0 then 10 else 1) else 0
  let σ : Fin 1 → ℝ := fun _ ↦ 10; let P₀ : ℝ := 1
  let F₀ : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun (p, _) j ↦ if p = 0 ∧ j = 0 then 1 else 0
  let F₁ : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ := fun _ ↦ Matrix.of fun (p, _) j ↦
    if j = 0 then (if p = 0 then ((1 / Real.sqrt 10 : ℝ) : ℂ)
      else ((3 / Real.sqrt 10 : ℝ) : ℂ)) else 0
  let φ₀ : (Fin 2 × Fin 2) × Fin 1 → ℂ := fun ((p, q), _) ↦ if p = 0 ∧ q = 0 then -1 else 1
  have hF₀_pow : totalTransmitPower F₀ ≤ P₀ := by
    rw [totalTransmitPower_def, Fin.sum_univ_one, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, F₀, Matrix.of_apply, Fin.isValue]
    norm_num [P₀]
  have hF₁_pow : totalTransmitPower F₁ ≤ P₀ := by
    rw [totalTransmitPower_def, Fin.sum_univ_one, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, F₁, Matrix.of_apply, ↓reduceIte, Fin.isValue,
      one_ne_zero, map_zero, add_zero, Complex.normSq_ofReal, ← sq, one_div, inv_pow, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num [P₀]
  refine ⟨H_d, H_r, G, σ, P₀, F₀, F₁, φ₀, fun _ ↦ by norm_num, by norm_num,
    fun h ↦ by simpa [H_r] using congrArg (fun M : Matrix _ _ ℂ ↦ M 0 (0, 0)) h,
    fun h ↦ by simpa [G] using congrArg (fun M : Matrix _ _ ℂ ↦ M (0, 0) (0, 0)) h,
    by rw [isUnitModulus_iff]; rintro ⟨⟨p, q⟩, l⟩; dsimp [φ₀]; split_ifs <;> simp,
    hF₀_pow, hF₁_pow, ?_⟩; intro H U₀ W₀ hW₀ φ₁
  have hH₀ : H φ₀ 0 = Matrix.of fun r (q, _) ↦ if r = 0 then (if q = 0 then 1 else 3) else 0 := by
    ext r ⟨q, l⟩; fin_cases r <;> fin_cases q <;> fin_cases l <;> simp [H, effectiveChannel_def,
      H_d, H_r, G, φ₀, Matrix.mul_apply, Fintype.sum_prod_type, dpRisMatrix_apply] <;> norm_num
  have hB₀_inv : (totalReceivedCov (H φ₀) F₀ σ 0)⁻¹ =
      Matrix.diagonal fun r ↦ if r = 0 then ((101⁻¹ : ℝ) : ℂ) else ((100⁻¹ : ℝ) : ℂ) :=
    Matrix.inv_eq_right_inv <| by
      ext r s; rw [Matrix.mul_apply, totalReceivedCov_def, Fin.sum_univ_one, hH₀]
      fin_cases r <;> fin_cases s <;>
        simp [F₀, σ, Matrix.mul_apply, Fintype.sum_prod_type] <;> norm_num
  have hU₀ : U₀ 0 = Matrix.of fun r j ↦ if r = 0 ∧ j = 0 then ((101⁻¹ : ℝ) : ℂ) else 0 := by
    ext r j; rw [show U₀ 0 = optFilter (H φ₀) F₀ σ 0 from rfl, optFilter_def, hB₀_inv, hH₀]
    fin_cases r <;> fin_cases j <;> simp [F₀, Matrix.mul_apply, Fintype.sum_prod_type]
  have hW₀_eq : W₀ 0 = Matrix.diagonal fun r ↦ if r = 0 then ((101 / 100 : ℝ) : ℂ) else 1 := by
    rw [show W₀ 0 = optWeight (H φ₀) F₀ σ 0 (U₀ 0) from rfl, optWeight_def]
    refine Matrix.inv_eq_right_inv ?_; ext r s
    rw [Matrix.mul_apply, mseMatrix_def, Fin.sum_univ_one, hH₀, hU₀]
    fin_cases r <;> fin_cases s <;>
      simp [F₀, σ, Matrix.mul_apply, Fintype.sum_prod_type, Complex.conj_ofNat]; norm_num
  have hΞ_val : repairedXi (phaseCoeffF H_r U₀ W₀) (phaseCoeffC G F₀) =
      Matrix.diagonal fun x ↦ if x = ((0, 0), 0) then ((101⁻¹ : ℝ) : ℂ) else 0 := by
    ext ⟨⟨i₁, i₂⟩, l₁⟩ ⟨⟨j₁, j₂⟩, l₂⟩; rw [repairedXi_apply, phaseCoeffF_def, Fin.sum_univ_one,
      phaseCoeffF_k_def, phaseCoeffC_def, Fin.sum_univ_one, hU₀, hW₀_eq]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases l₁ <;>
      fin_cases l₂ <;> simp [H_r, G, F₀, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.diagonal_apply, Complex.conj_ofNat]; norm_num
  set Ξ := repairedXi (phaseCoeffF H_r U₀ W₀) (phaseCoeffC G F₀)
  have hΞ := repairedXi_isHermitian (phaseCoeffF_isHermitian H_r U₀ W₀ hW₀)
    (phaseCoeffC_isHermitian G F₀)
  have hΞ_psd : Ξ.PosSemidef := repairedXi_posSemidef (phaseCoeffF_posSemidef H_r U₀ W₀
    fun k ↦ by fin_cases k; exact (optWeight_posDef (H φ₀) F₀ (by norm_num) (U₀ 0)).posSemidef)
    (phaseCoeffC_posSemidef G F₀)
  have hlam : hΞ.maxEigenvalue = 101⁻¹ := by
    let e₀ : (Fin 2 × Fin 2) × Fin 1 → ℂ := Pi.single ((0, 0), 0) 1
    have hsmul := (maxEigenvalue_smul_one_sub_posSemidef hΞ).re_dotProduct_nonneg e₀
    have hval : (star e₀ ⬝ᵥ (((hΞ.maxEigenvalue : ℂ) • 1 - Ξ) *ᵥ e₀)).re =
        hΞ.maxEigenvalue - 101⁻¹ := by
      simp [e₀, Ξ, hΞ_val, dotProduct, Matrix.mulVec, Pi.single_apply, Matrix.diagonal_apply]
    obtain ⟨i, _⟩ := hΞ.isGreatest_range_eigenvalues_maxEigenvalue.1
    have htr := Finset.single_le_sum
      (fun j _ ↦ hΞ.posSemidef_iff_eigenvalues_nonneg.mp hΞ_psd j) (Finset.mem_univ i)
    rw [RCLike.re_eq_complex_re] at hsmul
    linarith [(by simpa [Ξ] using (congrArg Complex.re hΞ.trace_eq_sum_eigenvalues).symm :
      (∑ j, hΞ.eigenvalues j) = (Ξ.trace).re),
      (by simp [Ξ, hΞ_val, Matrix.trace, Matrix.diag_apply] : (Ξ.trace).re = 101⁻¹)]
  have hξ_val : phaseVecXi (phaseCoeffP H_d H_r G F₀ U₀ W₀) =
      fun x ↦ if x = ((0, 0), 0) then ((-9 / 101 : ℝ) : ℂ) else 0 := by
    ext ⟨⟨p, q⟩, l⟩; rw [phaseVecXi_apply, phaseCoeffP_def, Fin.sum_univ_one, phaseCoeffMkH_def,
      phaseCoeffNkH_def, Fin.sum_univ_one, hU₀, hW₀_eq]; fin_cases p <;> fin_cases q <;>
      fin_cases l <;> simp [H_d, H_r, G, F₀, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.diagonal_apply]; norm_num
  have hφ₁_eq : φ₁ = (fun _ ↦ 1) := by
    ext ⟨⟨p, q⟩, l⟩; dsimp only [φ₁]; rw [mmIterate_succ, mmIterate_zero, mmPhaseUpdate_apply]
    have hq_val : mmDirectionVec Ξ hΞ.maxEigenvalue φ₀
        (phaseVecXi (phaseCoeffP H_d H_r G F₀ U₀ W₀)) ((p, q), l) =
        if p = 0 ∧ q = 0 then ((9 / 101 : ℝ) : ℂ) else ((101⁻¹ : ℝ) : ℂ) := by
      rw [mmDirectionVec_def, Pi.sub_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hlam, hΞ_val, hξ_val]
      fin_cases p <;> fin_cases q <;> fin_cases l <;>
        simp [φ₀, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fintype.sum_prod_type]
      norm_num
    rw [hq_val]; split_ifs <;> rw [Complex.arg_ofReal_of_nonneg (by norm_num),
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hF₁_obj : precodingWmmseObj (H φ₀) U₀ W₀ F₁ = -2 * Real.sqrt 10 / 100 + 10 / 10100 := by
    rw [ex_precodingWmmseObj_eq hH₀ hU₀ hW₀_eq]
    simp only [F₁, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [(by push_cast; ring : ((1 / Real.sqrt 10 : ℝ) : ℂ) + 3 * ((3 / Real.sqrt 10 : ℝ) : ℂ) =
      ((10 / Real.sqrt 10 : ℝ) : ℂ)), Complex.ofReal_re, Complex.normSq_ofReal, ← sq, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hF₀_obj : precodingWmmseObj (H φ₀) U₀ W₀ F₀ = -2 / 100 + 1 / 10100 := by
    rw [ex_precodingWmmseObj_eq hH₀ hU₀ hW₀_eq]; simp [F₀]
  refine ⟨by rw [hφ₁_eq, isUnitModulus_iff]; intro _; simp, hφ₁_eq, ?_, ?_, ?_⟩
  · intro F hF_pow
    rw [totalTransmitPower_def, Fin.sum_univ_one, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Fintype.sum_prod_type] at hF_pow
    simp only [Fin.sum_univ_one, Fin.sum_univ_two] at hF_pow
    rw [hF₁_obj, ex_precodingWmmseObj_eq hH₀ hU₀ hW₀_eq]; exact ex_quad_min _ _ _ _ (by linarith)
  · rw [hF₁_obj, hF₀_obj]; linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (3 : ℝ) ^ 2 < 10)]
  · have hH₁ : H φ₁ 0 =
        Matrix.of fun r (q, _) ↦ if r = 0 then (if q = 0 then 21 else 3) else 0 := by
      ext r ⟨q, l⟩; rw [hφ₁_eq]; fin_cases r <;> fin_cases q <;> fin_cases l <;>
        simp [H, effectiveChannel_def, H_d, H_r, G, Matrix.mul_apply, Fintype.sum_prod_type,
          dpRisMatrix_apply] <;> norm_num
    have hJ_inv : ∀ F, (interferenceNoiseCov (H φ₁) F σ 0)⁻¹ = ((100⁻¹ : ℝ) : ℂ) • 1 :=
      fun _ ↦ Matrix.inv_eq_right_inv <| by
        rw [interferenceNoiseCov_def]; simp [σ, smul_smul]; norm_num
    have hr1 : sumRateNat (H φ₁) F₁ σ = Real.log (190 / 100) := by
      rw [sumRateNat_def, Fin.sum_univ_one, userRateNat_def, hJ_inv, hH₁]; congr 1
      simp [F₁, Matrix.det_fin_two, Matrix.mul_apply, Fintype.sum_prod_type]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hr0 : sumRateNat (H φ₁) F₀ σ = Real.log (541 / 100) := by
      rw [sumRateNat_def, Fin.sum_univ_one, userRateNat_def, hJ_inv, hH₁]; congr 1
      simp [F₀, Matrix.det_fin_two, Matrix.mul_apply, Fintype.sum_prod_type]; norm_num
    rw [hr1, hr0]; exact Real.log_lt_log (by norm_num) (by norm_num)
end AoAlgorithmAndStep6

section ComplexityAnalysis
/-- Per-iteration arithmetic complexity `8K` of computing the receive filters `{U_k}`. -/
def complexityDecodeU (K : ℕ) : ℕ := 8 * K
lemma complexityDecodeU_def (K : ℕ) : complexityDecodeU K = 8 * K := by rfl
/-- Per-iteration arithmetic complexity `8K` of computing the weight matrices `{W_k}`. -/
def complexityWeightW (K : ℕ) : ℕ := 8 * K
lemma complexityWeightW_def (K : ℕ) : complexityWeightW K = 8 * K := by rfl
/-- Complexity expression `8L³ + 4 T_MM L²` reported in Section IV-D (line 842)
for the phase update. -/
def complexityPhasePaper (L T_MM : ℕ) : ℕ := 8 * L ^ 3 + 4 * T_MM * L ^ 2
lemma complexityPhasePaper_def (L T_MM : ℕ) :
    complexityPhasePaper L T_MM = 8 * L ^ 3 + 4 * T_MM * L ^ 2 := by rfl
/-- Exact `4L`-dimensional arithmetic complexity `64L³ + 16 T_MM L²` of the MM phase update. -/
def complexityPhaseExact (L T_MM : ℕ) : ℕ := 64 * L ^ 3 + 16 * T_MM * L ^ 2
lemma complexityPhaseExact_def (L T_MM : ℕ) :
    complexityPhaseExact L T_MM = 64 * L ^ 3 + 16 * T_MM * L ^ 2 := by rfl
/-- Complexity expression `I_o I_i (K N_t³ + K N_t + K N_t²)` of the precoding penalty loop. -/
def complexityPrecoding (I_o I_i K N_t : ℕ) : ℕ :=
  I_o * I_i * (K * N_t ^ 3 + K * N_t + K * N_t ^ 2)
lemma complexityPrecoding_def (I_o I_i K N_t : ℕ) : complexityPrecoding I_o I_i K N_t =
    I_o * I_i * (K * N_t ^ 3 + K * N_t + K * N_t ^ 2) := by rfl
/-- Exact dimension `4L` of the quadratic majorization matrix `Ξ`. -/
theorem xi_card_eq (L : ℕ) : Fintype.card ((Fin 2 × Fin 2) × Fin L) = 4 * L := by simp
/-- Exact cube `64 L³` and square `16 L²` of the dimension of `Ξ`. -/
theorem xi_card_cube_and_sq (L : ℕ) : (Fintype.card ((Fin 2 × Fin 2) × Fin L)) ^ 3 = 64 * L ^ 3 ∧
    (Fintype.card ((Fin 2 × Fin 2) × Fin L)) ^ 2 = 16 * L ^ 2 := by
  rw [xi_card_eq]; exact ⟨by ring, by ring⟩
/-- For every `L > 0`, the paper's `2L`-scaled phase complexity strictly underestimates `4L`. -/
theorem complexityPhasePaper_lt_exact (L T_MM : ℕ) (hL : 0 < L) :
    complexityPhasePaper L T_MM < complexityPhaseExact L T_MM := by
  rw [complexityPhasePaper_def, complexityPhaseExact_def]; nlinarith [pow_pos hL 3]
end ComplexityAnalysis

section SectionVModels
/-- Log-distance large-scale path-loss model in decibels `PL₀ - 10 α log₁₀(d / d₀)`. -/
noncomputable def pathLossDb (PL₀ α d d₀ : ℝ) : ℝ := PL₀ - 10 * α * Real.logb 10 (d / d₀)
lemma pathLossDb_def (PL₀ α d d₀ : ℝ) :
    pathLossDb PL₀ α d d₀ = PL₀ - 10 * α * Real.logb 10 (d / d₀) := by rfl
/-- At the reference distance `d = d₀ ≠ 0`, `pathLossDb` reduces to `PL₀`. -/
theorem pathLossDb_self (PL₀ α : ℝ) {d₀ : ℝ} (hd₀ : d₀ ≠ 0) : pathLossDb PL₀ α d₀ d₀ = PL₀ := by
  rw [pathLossDb_def, div_self hd₀, Real.logb_one, mul_zero, sub_zero]
/-- For nonnegative `α ≥ 0` and positive distances, `pathLossDb` is antitone in `d`. -/
theorem pathLossDb_antitone (PL₀ : ℝ) {α d₀ d₁ d₂ : ℝ} (hα : 0 ≤ α) (hd₀ : 0 < d₀)
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) : pathLossDb PL₀ α d₂ d₀ ≤ pathLossDb PL₀ α d₁ d₀ := by
  rw [pathLossDb_def, pathLossDb_def]
  linarith [mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10)
    (div_pos hd₁ hd₀) (div_le_div_of_nonneg_right hd hd₀.le)) (by positivity : 0 ≤ 10 * α)]
/-- Conversion from cross-polar discrimination in decibels to the coupling parameter `β`. -/
noncomputable def xpdDbToBeta (xpdDb : ℝ) : ℝ := 1 / (1 + (10 : ℝ) ^ (xpdDb / 10))
lemma xpdDbToBeta_def (xpdDb : ℝ) :
    xpdDbToBeta xpdDb = 1 / (1 + (10 : ℝ) ^ (xpdDb / 10)) := by rfl
/-- The converted XPD coupling parameter always lies strictly inside `(0, 1)`. -/
theorem xpdDbToBeta_mem_Ioo (xpdDb : ℝ) : xpdDbToBeta xpdDb ∈ Set.Ioo 0 1 := by
  have hpow : 0 < (10 : ℝ) ^ (xpdDb / 10) := Real.rpow_pos_of_pos (by norm_num) _
  rw [xpdDbToBeta_def, Set.mem_Ioo]
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
/-- Recovering the linear XPD ratio `(1 - β) / β = 10^(xpdDb / 10)` from `xpdDbToBeta`. -/
theorem xpd_of_xpdDbToBeta (xpdDb : ℝ) :
    (1 - xpdDbToBeta xpdDb) / xpdDbToBeta xpdDb = (10 : ℝ) ^ (xpdDb / 10) := by
  have hden : 1 + (10 : ℝ) ^ (xpdDb / 10) ≠ 0 :=
    (add_pos zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  rw [xpdDbToBeta_def]; field_simp [hden]; ring
/-- Single-polarized (SP) Rician channel model with co-polarized power attenuation factors. -/
noncomputable def spRicianChannel {m n : Type*} (ω β_LoS β_NLoS : ℝ)
    (H_LoS H_NLoS : Matrix m n ℂ) : Matrix m n ℂ :=
  ((ricianLosWeight ω * Real.sqrt (1 - β_LoS) : ℝ) : ℂ) • H_LoS +
    ((ricianNlosWeight ω * Real.sqrt (1 - β_NLoS) : ℝ) : ℂ) • H_NLoS
lemma spRicianChannel_def {m n : Type*} (ω β_LoS β_NLoS : ℝ) (H_LoS H_NLoS : Matrix m n ℂ) :
    spRicianChannel ω β_LoS β_NLoS H_LoS H_NLoS =
      ((ricianLosWeight ω * Real.sqrt (1 - β_LoS) : ℝ) : ℂ) • H_LoS +
        ((ricianNlosWeight ω * Real.sqrt (1 - β_NLoS) : ℝ) : ℂ) • H_NLoS := by rfl
section SpRates
variable {K N_t : ℕ} (H : Fin K → Matrix (Fin 1) (Fin N_t) ℂ)
  (F : Fin K → Matrix (Fin N_t) (Fin 1) ℂ) (σ : Fin K → ℝ)
/-- Single-polarized interference-plus-noise power at user `k`. -/
noncomputable def spInterferenceNoiseCov (k : Fin K) : ℝ :=
  σ k ^ 2 + ∑ i ∈ Finset.univ.erase k, Complex.normSq ((H k * F i) 0 0)
lemma spInterferenceNoiseCov_def (k : Fin K) : spInterferenceNoiseCov H F σ k =
    σ k ^ 2 + ∑ i ∈ Finset.univ.erase k, Complex.normSq ((H k * F i) 0 0) := by rfl
/-- Single-polarized natural-logarithm user rate `ln(1 + |h_k f_k|² / J_k)`. -/
noncomputable def spUserRateNat (k : Fin K) : ℝ :=
  Real.log (1 + Complex.normSq ((H k * F k) 0 0) / spInterferenceNoiseCov H F σ k)
lemma spUserRateNat_def (k : Fin K) : spUserRateNat H F σ k =
    Real.log (1 + Complex.normSq ((H k * F k) 0 0) / spInterferenceNoiseCov H F σ k) := by rfl
/-- Single-polarized system sum rate in nats/s/Hz. -/
noncomputable def spSumRateNat : ℝ := ∑ k, spUserRateNat H F σ k
lemma spSumRateNat_def : spSumRateNat H F σ = ∑ k, spUserRateNat H F σ k := by rfl
end SpRates
/-- Under block-diagonal DP channels and precoders, `sumRateNat` splits into two SP sum rates. -/
theorem dp_blockDiag_sumRateNat_eq_sp_sum {K N_t : ℕ}
    (H_v H_h : Fin K → Matrix (Fin 1) (Fin N_t) ℂ)
    (F_v F_h : Fin K → Matrix (Fin N_t) (Fin 1) ℂ) {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) :
    let H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ := fun k ↦
      dpRowBlock fun p q j ↦ if p = q then (if p = 0 then H_v k 0 j else H_h k 0 j) else 0
    let F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ := fun k ↦
      Matrix.of fun (p, j) q ↦ if p = q then (if p = 0 then F_v k j 0 else F_h k j 0) else 0
    sumRateNat H F σ = spSumRateNat H_v F_v σ + spSumRateNat H_h F_h σ := by
  intro H F; have hmul (k i : Fin K) : H k * F i = Matrix.diagonal fun p : Fin 2 ↦
      if p = 0 then (H_v k * F_v i) 0 0 else (H_h k * F_h i) 0 0 := by
    ext p q; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]
    fin_cases p <;> fin_cases q <;> simp [H, F, dpRowBlock_apply, Matrix.mul_apply]
  have hmul_herm (k i : Fin K) : (H k * F i) * (H k * F i)ᴴ = Matrix.diagonal fun p : Fin 2 ↦
      ((if p = 0 then Complex.normSq ((H_v k * F_v i) 0 0)
        else Complex.normSq ((H_h k * F_h i) 0 0) : ℝ) : ℂ) := by
    rw [hmul k i, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun p ↦ ?_); fin_cases p <;> simp [Complex.mul_conj]
  have hJ (k : Fin K) : interferenceNoiseCov H F σ k = Matrix.diagonal fun p : Fin 2 ↦
      ((if p = 0 then spInterferenceNoiseCov H_v F_v σ k
        else spInterferenceNoiseCov H_h F_h σ k : ℝ) : ℂ) := by
    rw [interferenceNoiseCov_def]; simp_rw [hmul_herm]; ext p q; fin_cases p <;> fin_cases q <;>
      simp [spInterferenceNoiseCov_def, Matrix.sum_apply, Complex.ofReal_sum]
  have hJ_pos (H' : Fin K → Matrix (Fin 1) (Fin N_t) ℂ) (F' : Fin K → Matrix (Fin N_t) (Fin 1) ℂ)
      (k : Fin K) : 0 < spInterferenceNoiseCov H' F' σ k := by
    rw [spInterferenceNoiseCov_def]; linarith [sq_pos_of_pos (hσ k), Finset.sum_nonneg
      (s := Finset.univ.erase k) fun i _ ↦ Complex.normSq_nonneg ((H' k * F' i) 0 0)]
  rw [sumRateNat_def, spSumRateNat_def, spSumRateNat_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hJ_inv : (interferenceNoiseCov H F σ k)⁻¹ = Matrix.diagonal fun p : Fin 2 ↦
      (((if p = 0 then (spInterferenceNoiseCov H_v F_v σ k)⁻¹
        else (spInterferenceNoiseCov H_h F_h σ k)⁻¹ : ℝ) : ℂ)) := by
    rw [hJ k]; simpa only [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_inv, apply_ite Inv.inv] using
      diag2_inv (spInterferenceNoiseCov H_v F_v σ k) (spInterferenceNoiseCov H_h F_h σ k)
        (Complex.ofReal_ne_zero.mpr (hJ_pos H_v F_v k).ne')
        (Complex.ofReal_ne_zero.mpr (hJ_pos H_h F_h k).ne')
  have hr_pos (H' : Fin K → Matrix (Fin 1) (Fin N_t) ℂ)
      (F' : Fin K → Matrix (Fin N_t) (Fin 1) ℂ) :
      0 < 1 + Complex.normSq ((H' k * F' k) 0 0) / spInterferenceNoiseCov H' F' σ k := by
    linarith [div_nonneg (Complex.normSq_nonneg ((H' k * F' k) 0 0)) (hJ_pos H' F' k).le]
  have hdet : (((1 : Matrix (Fin 2) (Fin 2) ℂ) + (H k * F k) * (H k * F k)ᴴ *
      (interferenceNoiseCov H F σ k)⁻¹).det).re =
      (1 + Complex.normSq ((H_v k * F_v k) 0 0) / spInterferenceNoiseCov H_v F_v σ k) *
        (1 + Complex.normSq ((H_h k * F_h k) 0 0) / spInterferenceNoiseCov H_h F_h σ k) := by
    rw [hmul_herm k k, hJ_inv, Matrix.diagonal_mul_diagonal, Matrix.det_fin_two]
    simp [div_eq_mul_inv, -Complex.ofReal_inv]
  rw [userRateNat_def, hdet, Real.log_mul (hr_pos H_v F_v).ne' (hr_pos H_h F_h).ne',
    spUserRateNat_def, spUserRateNat_def]
/-- Discrete uniform `M`-bit RIS phase-shift alphabet `{2π m / 2^M | m < 2^M}`. -/
noncomputable def discretePhaseSet (M : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ M)).image fun m : ℕ ↦ 2 * Real.pi * (m : ℝ) / ((2 : ℝ) ^ M)
lemma discretePhaseSet_def (M : ℕ) : discretePhaseSet M =
    (Finset.range (2 ^ M)).image fun m : ℕ ↦ 2 * Real.pi * (m : ℝ) / ((2 : ℝ) ^ M) := by rfl
/-- `discretePhaseSet M` is nonempty for every quantization resolution `M : ℕ`. -/
theorem discretePhaseSet_nonempty (M : ℕ) : (discretePhaseSet M).Nonempty := by
  rw [discretePhaseSet_def]; exact (Finset.nonempty_range_iff.mpr (pow_pos two_pos M).ne').image _
/-- Existence of a nearest discrete phase-shift minimizer in `discretePhaseSet M`. -/
theorem exists_quantizedPhase_argmin (M : ℕ) (θ_opt : ℝ) :
    ∃ θ_hat ∈ discretePhaseSet M, ∀ θ ∈ discretePhaseSet M, |θ_hat - θ_opt| ≤ |θ - θ_opt| :=
  Finset.exists_min_image (discretePhaseSet M) (fun θ ↦ |θ - θ_opt|) (discretePhaseSet_nonempty M)
/-- Quantized phase shifts remain feasible under `IsUnitModulus`. -/
theorem isUnitModulus_quantizedPhase {L : ℕ} (θ_hat : (Fin 2 × Fin 2) × Fin L → ℝ) :
    IsUnitModulus (dpRisPolar (fun _ ↦ 1) θ_hat) := isUnitModulus_dpRisPolar_one θ_hat
section Beampattern
variable {N_t : ℕ} (d lam θ : ℝ) (x : Fin 2 × Fin N_t → ℂ)
/-- Vertical-polarization transmit beampattern `|a(θ)ᴴ E₁ x|²`. -/
noncomputable def vertBeampattern : ℝ :=
  Complex.normSq (star (steeringVec N_t d lam θ) ⬝ᵥ (vertSelect N_t *ᵥ x))
lemma vertBeampattern_def : vertBeampattern d lam θ x =
    Complex.normSq (star (steeringVec N_t d lam θ) ⬝ᵥ (vertSelect N_t *ᵥ x)) := by rfl
/-- Horizontal-polarization transmit beampattern `|a(θ)ᴴ E₂ x|²`. -/
noncomputable def horizBeampattern : ℝ :=
  Complex.normSq (star (steeringVec N_t d lam θ) ⬝ᵥ (horizSelect N_t *ᵥ x))
lemma horizBeampattern_def : horizBeampattern d lam θ x =
    Complex.normSq (star (steeringVec N_t d lam θ) ⬝ᵥ (horizSelect N_t *ᵥ x)) := by rfl
/-- Total dual-polarized transmit beampattern `|P_v(θ)|² + |P_h(θ)|²`. -/
noncomputable def totalBeampattern : ℝ := vertBeampattern d lam θ x + horizBeampattern d lam θ x
lemma totalBeampattern_def : totalBeampattern d lam θ x =
    vertBeampattern d lam θ x + horizBeampattern d lam θ x := by rfl
/-- Nonnegativity of vertical, horizontal, and total transmit beampatterns. -/
theorem beampattern_nonneg : 0 ≤ vertBeampattern d lam θ x ∧ 0 ≤ horizBeampattern d lam θ x ∧
    0 ≤ totalBeampattern d lam θ x := ⟨Complex.normSq_nonneg _, Complex.normSq_nonneg _, by
  rw [totalBeampattern_def]; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)⟩
/-- Expansion of `totalBeampattern` into squared vertical and horizontal array responses. -/
theorem totalBeampattern_eq_sum_norm_sq : totalBeampattern d lam θ x =
    ‖∑ i : Fin N_t, star (steeringVec N_t d lam θ i) * x (0, i)‖ ^ 2 +
      ‖∑ i : Fin N_t, star (steeringVec N_t d lam θ i) * x (1, i)‖ ^ 2 := by
  have hv : vertSelect N_t *ᵥ x = fun i ↦ x (0, i) := by
    ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      vertSelect_apply]
  have hh : horizSelect N_t *ᵥ x = fun i ↦ x (1, i) := by
    ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      horizSelect_apply]
  rw [totalBeampattern_def, vertBeampattern_def, horizBeampattern_def, hv, hh,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, dotProduct, dotProduct]; rfl
/-- Cauchy-Schwarz array-gain bound: `totalBeampattern d lam θ x ≤ N_t * ∑ i, ‖x i‖²`. -/
theorem totalBeampattern_le_mul_normSq :
    totalBeampattern d lam θ x ≤ (N_t : ℝ) * ∑ i : Fin 2 × Fin N_t, Complex.normSq (x i) := by
  have hcs (a v : Fin N_t → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
      ‖∑ i, star (a i) * v i‖ ^ 2 ≤ (N_t : ℝ) * ∑ i, Complex.normSq (v i) := by
    have htri : ‖∑ i, star (a i) * v i‖ ≤ ∑ i, ‖v i‖ := (norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star, ha i, one_mul])
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N_t))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Complex.normSq_eq_norm_sq] at hsq
    exact (sq_le_sq' (by linarith [norm_nonneg (∑ i, star (a i) * v i)]) htri).trans hsq
  rw [totalBeampattern_eq_sum_norm_sq, Fintype.sum_prod_type, Fin.sum_univ_two, mul_add]
  exact add_le_add (hcs _ (fun i ↦ x (0, i)) (norm_steeringVec_apply N_t d lam θ))
    (hcs _ (fun i ↦ x (1, i)) (norm_steeringVec_apply N_t d lam θ))
end Beampattern
end SectionVModels

end Papers.arxiv_2501_00909
