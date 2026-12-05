module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón,
   "Detectability via observability in a nonuniform framework: dual relationship with
   controllability and stabilizability", arXiv:2508.09918v1, https://arxiv.org/abs/2508.09918.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09918.RiccatiGlobal
public import Papers.arxiv_2508_09918.Stability

import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Ikeda-Riccati Stabilization, Main Detectability Theorem, and Counterexample

Ikeda-Riccati feedback stabilization (Lemma 4 and Theorem 10), the main observability-implies-
detectability theorem (Theorem 9 and Figure 2, proved directly from uniform-threshold `IsNUCOOn`
without an extra NUBG assumption), and the planar counterexample showing that NUED does not imply
NUCO (Example 5, compiled as Section 6.3 Example 1, and Remark 12) for `arXiv:2508.09918v1`.

## Main declarations

- **Ikeda-Riccati stabilization (Section 6.1)**: `ikeda_exponential_bounds_of_riccati`,
  `lemma_4_shifted_stabilization_of_riccati`, `lemma_4_shifted_stabilization`,
  `theorem_10_nucc_stabilizability_of_riccati`, `theorem_10_nucc_stabilizability`.
- **Main theorem (Section 6.2, Theorem 9)**: `theorem_9_nuco_implies_strong_nued`,
  `theorem_9_nuco_implies_nued`.
- **Planar counterexample (Section 6.3, Example 1 / "Example 5" & Remark 12)**: `example5A`,
  `example5C`, `example5L`, `transitionMatrix_example5A`, `example_5_not_nonuniformKalman`,
  `example_5_not_nuco`, `example_5_closed_loop`, `example_5_closed_loop_ues_and_nues`,
  `example_5_nued_not_nuco`, `remark_12_dual_stabilizable_not_nucc`.

## Source correspondence

Corresponds to Section 6 of Huerta & Monzón (`arXiv:2508.09918v1`):
- Theorem 10, Lemma 4 (Eq. (6.8) `\label{est-sof}`):
  `theorem_10_nucc_stabilizability`, `lemma_4_shifted_stabilization`.
- Theorem 9 (`\label{ObsImplicaDetect}`, Figure 2 `\label{fig-MainTheoProof}`):
  `theorem_9_nuco_implies_strong_nued`, `theorem_9_nuco_implies_nued`.
- Section 6.3 Example 1 ("Example 5", `\label{Ejemplofinal1a}`–`\label{sistemaerrorejemplo}`)
  & Remark 12: `example_5_nued_not_nuco`, `remark_12_dual_stabilizable_not_nucc`.

## Formalization Notes

- **Theorem 10 / Lemma 4 / Theorem 9 (`arXiv:2508.09918v1`)**: `theorem_10_*_of_riccati`
  requires symmetric PSD Riccati solutions; Eq. (6.8) omits `-` before
  `(\mathcal{L}/2 - \theta_1)(t - s)` (whereas L2241–2245 uses `-(\mathcal{L}/2 - \theta_1)`);
  and Theorem 9 holds directly from `IsNUCOOn A C univ` via the nonuniform Kalman condition without
  requiring `HasNUBGOn A univ`.
- **Example 5 observer sign (L2410–2418, `arXiv:2508.09918v1`)**: Achieving
  `A(t) - L(t) C(t) = \mathrm{diag}(-h, -h)` requires `L(t) = (0, 2 h(t))ᵀ`.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Ikeda-Riccati Stabilization (Section 6.1: Lemma 4 & Theorem 10) -/

section RiccatiStabilization


private lemma le_eigenvalues₀_last_of_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} {c : ℝ} (hM : M.IsHermitian)
    (hlo : c • (1 : Matrix ι ι ℝ) ≤ M) :
    c ≤ hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let idx := e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let v : EuclideanSpace ℝ ι := hM.eigenvectorBasis idx
  have hv : ‖v‖ = 1 := hM.eigenvectorBasis.norm_eq_one idx
  have heig : M.toEuclideanLin v =
      (hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) • v := by
    have h0 : hM.eigenvalues idx =
        hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      simp [Matrix.IsHermitian.eigenvalues, idx, e]
    rw [← h0]; apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, v] using hM.mulVec_eigenvectorBasis idx
  have hquad := (smul_one_le_iff_inner hM c).mp hlo v
  rwa [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, mul_one]
    at hquad

private lemma trace_le_card_mul_of_le_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {C : ℝ} (hM : M.PosSemidef) (hC : 0 ≤ C)
    (hhi : M ≤ C • (1 : Matrix ι ι ℝ)) :
    M.trace ≤ (Fintype.card ι : ℝ) * C := by
  have h1 : ‖M‖ ≤ C := (norm_le_of_posSemidef_le hM hhi).trans (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_of_le_one_right hC Matrix.l2_opNorm_one_le)
  have h3 := Matrix.norm_trace_le_card_mul_l2_opNorm M
  rw [Real.norm_eq_abs] at h3
  exact (le_abs_self M.trace).trans (h3.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)))

private lemma trace_div_eig_sq_le {n tr lam c_lo c_hi r_lo r_hi s : ℝ}
    (hn : 0 ≤ n) (htr : 0 ≤ tr) (htr_hi : tr ≤ n * (c_hi * Real.exp (2 * r_hi * s)))
    (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi) (hlam_lo : c_lo * Real.exp (-2 * r_lo * s) ≤ lam)
    (hexp_nn : 0 ≤ 2 * (r_hi + r_lo) * s) :
    (1 + tr / lam) ^ 2 ≤ (1 + n * c_hi / c_lo) ^ 2 * Real.exp (4 * (r_hi + r_lo) * s) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (mul_pos hc_lo (Real.exp_pos _)) hlam_lo
  have hnum_nn : 0 ≤ n * (c_hi * Real.exp (2 * r_hi * s)) :=
    mul_nonneg hn (mul_nonneg hc_hi (Real.exp_pos _).le)
  have hdiv : tr / lam ≤ (n * c_hi / c_lo) * Real.exp (2 * (r_hi + r_lo) * s) := by
    calc tr / lam
        ≤ (n * (c_hi * Real.exp (2 * r_hi * s))) / (c_lo * Real.exp (-2 * r_lo * s)) :=
          div_le_div₀ hnum_nn htr_hi (mul_pos hc_lo (Real.exp_pos _)) hlam_lo
      _ = (n * c_hi / c_lo) * (Real.exp (2 * r_hi * s) / Real.exp (-2 * r_lo * s)) := by ring
      _ = (n * c_hi / c_lo) * Real.exp (2 * (r_hi + r_lo) * s) := by
          rw [← Real.exp_sub, show 2 * r_hi * s - -2 * r_lo * s = 2 * (r_hi + r_lo) * s by ring]
  have hbase : 1 + tr / lam ≤ (1 + n * c_hi / c_lo) * Real.exp (2 * (r_hi + r_lo) * s) :=
    (add_le_add (Real.one_le_exp hexp_nn) hdiv).trans_eq (by ring)
  exact (pow_le_pow_left₀ (by positivity) hbase 2).trans_eq (by
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)

private lemma inv_le_inv_smul_one_of_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hM : M.PosDef) (hlo : c • (1 : Matrix ι ι ℝ) ≤ M) :
    M⁻¹ ≤ c⁻¹ • (1 : Matrix ι ι ℝ) := by
  have hM_sym : Mᵀ = M := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.isHermitian
  have hMinv_herm : (M⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_nonsing_inv, hM_sym]
  refine (le_smul_one_iff_inner hMinv_herm c⁻¹).mpr fun x ↦ ?_
  set y : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (M⁻¹ *ᵥ x.ofLp)
  have hMy : M.toEuclideanLin y = x := by
    apply WithLp.ofLp_injective 2
    change M *ᵥ (M⁻¹ *ᵥ x.ofLp) = x.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (hM.isUnit.map Matrix.detMonoidHom),
      Matrix.one_mulVec]
  have hnorm_y : ‖y‖ ≤ c⁻¹ * ‖x‖ := by
    have hlam := le_eigenvalues₀_last_of_smul_one_le hM.isHermitian hlo
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _)
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hray := hM.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin y
      rw [hMy] at hray
      have hcy : c * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ :=
        (mul_le_mul_of_nonneg_right hlam (sq_nonneg _)).trans (hray.trans (real_inner_le_norm y x))
      exact (le_inv_mul_iff₀ hc).mpr (by nlinarith)
  rw [show inner ℝ x ((M⁻¹).toEuclideanLin x) = inner ℝ y x from real_inner_comm y x]
  exact ((real_inner_le_norm y x).trans
    (mul_le_mul_of_nonneg_right hnorm_y (norm_nonneg x))).trans_eq (by ring)

private theorem ikeda_exponential_bounds_of_riccati_of_stateEnergy {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {η μ₀ μ₁ : ℝ} (hη : 0 < η) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    {α₀ α₁ : ℝ → ℝ} (hα₀ : ∀ σ ≥ 0, 0 < α₀ σ) (hα₁ : ∀ σ ≥ 0, 0 < α₁ σ)
    {σ₀ ζ₁ ζ₂ ℒ : ℝ} (hσ₀ : 0 < σ₀) (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂) (hℒ_nn : 0 ≤ ℒ)
    (hY_bd : ∀ t : ℝ,
      (ζ₁ * Real.exp (-2 * η * |t|)) • (1 : Matrix ι ι ℝ) ≤ stateEnergyGramian A ℒ t (t + σ₀) ∧
        stateEnergyGramian A ℒ t (t + σ₀) ≤
          (ζ₂ * Real.exp (2 * η * |t|)) • (1 : Matrix ι ι ℝ))
    (hW_bd : ∀ t : ℝ, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • (1 : Matrix ι ι ℝ))
    {S : ℝ → Matrix ι ι ℝ} (hS : IsRiccatiSolution A B ℒ S)
    (hS_sym : ∀ t : ℝ, (S t)ᵀ = S t) (hS_psd : ∀ t : ℝ, (S t).PosSemidef) :
    let θ₁ := μ₁ + 4 * η
    let θ₂ := η + 2 * (μ₁ + μ₀)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℝ,
      (C₁ * Real.exp (-2 * θ₁ * |t|)) • (1 : Matrix ι ι ℝ) ≤ S t ∧
        S t ≤ (C₂ * Real.exp (2 * θ₂ * |t|)) • (1 : Matrix ι ι ℝ) := by
  intro θ₁ θ₂
  have hAℒ : IsLocallyBoundedMeasurable (fun r ↦ A r + ℒ • (1 : Matrix ι ι ℝ)) :=
    hA.add (isLocallyBoundedMeasurable_const _)
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set a₀ : ℝ := Real.exp (-2 * ℒ * σ₀) * α₀ σ₀
  set a₁ : ℝ := α₁ σ₀
  have ha₀ : 0 < a₀ := mul_pos (Real.exp_pos _) (hα₀ σ₀ hσ₀.le)
  have ha₁ : 0 < a₁ := hα₁ σ₀ hσ₀.le
  set K_D : ℝ := ζ₁⁻¹ + n * a₁ * (1 + n * ζ₂ / ζ₁) ^ 2
  set K_E : ℝ := a₀⁻¹ + n * ζ₂ * (1 + n * a₁ / a₀) ^ 2
  refine ⟨K_D⁻¹, inv_pos.mpr (by positivity), K_E, by positivity, fun t ↦ ?_⟩
  have hsol_t : IsRiccatiSolutionOn A B ℒ S t (t + σ₀) :=
    (isRiccatiSolution_iff A B ℒ S).mp hS t (t + σ₀) (by linarith)
  have hW_t := shifted_ctrlGramian_bounds hA hB hℒ_nn hσ₀.le
    (hW_bd t σ₀ le_rfl).1 (hW_bd t σ₀ le_rfl).2
  have hW_lo : (a₀ * Real.exp (-2 * μ₀ * |t|)) • (1 : Matrix ι ι ℝ) ≤
      ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ₀) := by
    simpa only [a₀, show Real.exp (-2 * ℒ * σ₀) * (Real.exp (-2 * μ₀ * |t|) * α₀ σ₀) =
      (Real.exp (-2 * ℒ * σ₀) * α₀ σ₀) * Real.exp (-2 * μ₀ * |t|) by ring] using hW_t.1
  have hW_hi : ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ₀) ≤
      (a₁ * Real.exp (2 * μ₁ * |t|)) • (1 : Matrix ι ι ℝ) := by
    simpa only [a₁, mul_comm] using hW_t.2
  have hW_psd := posSemidef_ctrlGramian hAℒ hB (show t ≤ t + σ₀ by linarith)
  have hW_pd : (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ₀)).PosDef :=
    Matrix.posDef_of_smul_one_le (mul_pos ha₀ (Real.exp_pos _)) hW_lo
  have hY_psd := posSemidef_stateEnergyGramian hA ℒ (show t ≤ t + σ₀ by linarith)
  have hY_herm := hY_psd.isHermitian
  have hW_herm := hW_psd.isHermitian
  have htr_W_nn := hW_psd.trace_nonneg
  have htr_Y_nn := hY_psd.trace_nonneg
  have htr_W := trace_le_card_mul_of_le_smul_one hW_psd
    (mul_nonneg ha₁.le (Real.exp_pos _).le) hW_hi
  have htr_Y := trace_le_card_mul_of_le_smul_one hY_psd
    (mul_nonneg hζ₂.le (Real.exp_pos _).le) (hY_bd t).2
  have hlam_W := le_eigenvalues₀_last_of_smul_one_le hW_herm hW_lo
  have hlam_Y := le_eigenvalues₀_last_of_smul_one_le hY_herm (hY_bd t).1
  have hikeda_lo := ikeda_riccati_lower_bound hA hB hsol_t (fun r _ ↦ hS_sym r)
    (hS_psd (t + σ₀)) hσ₀
  have hd_pos_le : 0 < ikedaLowerScalar A B ℒ t σ₀ ∧
      ikedaLowerScalar A B ℒ t σ₀ ≤ K_D * Real.exp (2 * θ₁ * |t|) := by
    simp only [ikedaLowerScalar_def, hY_herm, ↓reduceDIte]
    set lamY := hY_herm.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hlamY_pos : 0 < lamY := lt_of_lt_of_le (mul_pos hζ₁ (Real.exp_pos _)) hlam_Y
    refine ⟨by positivity, ?_⟩
    have hinv_Y : lamY⁻¹ ≤ ζ₁⁻¹ * Real.exp (2 * η * |t|) :=
      (inv_anti₀ (mul_pos hζ₁ (Real.exp_pos _)) hlam_Y).trans_eq (by
        rw [mul_inv, ← Real.exp_neg, show -(-2 * η * |t|) = 2 * η * |t| by ring])
    have hsq_Y := trace_div_eig_sq_le hn_pos.le htr_Y_nn htr_Y hζ₁ hζ₂.le hlam_Y (by positivity)
    have hexp_2η : Real.exp (2 * η * |t|) ≤ Real.exp (2 * θ₁ * |t|) :=
      Real.exp_le_exp.mpr (by dsimp only [θ₁]; nlinarith [abs_nonneg t])
    have hexp_μ8η : Real.exp (2 * μ₁ * |t|) * Real.exp (4 * (η + η) * |t|) =
        Real.exp (2 * θ₁ * |t|) := by rw [← Real.exp_add]; congr 1; dsimp only [θ₁]; ring
    have h1 := add_le_add hinv_Y (mul_le_mul htr_W hsq_Y (sq_nonneg _) (by positivity))
    have h2 : ζ₁⁻¹ * Real.exp (2 * η * |t|) ≤ ζ₁⁻¹ * Real.exp (2 * θ₁ * |t|) :=
      mul_le_mul_of_nonneg_left hexp_2η (inv_nonneg.mpr hζ₁.le)
    have h3 : n * (a₁ * Real.exp (2 * μ₁ * |t|)) *
        ((1 + n * ζ₂ / ζ₁) ^ 2 * Real.exp (4 * (η + η) * |t|)) =
        n * a₁ * (1 + n * ζ₂ / ζ₁) ^ 2 * Real.exp (2 * θ₁ * |t|) := by
      rw [← hexp_μ8η]; ring
    dsimp only [K_D]; linarith
  have hikeda_hi := ikeda_riccati_upper_bound hA hB hsol_t (fun r _ ↦ hS_sym r) hσ₀ hW_pd
  have hE_le : ikedaUpperMat A B ℒ t σ₀ ≤
      (K_E * Real.exp (2 * θ₂ * |t|)) • (1 : Matrix ι ι ℝ) := by
    simp only [ikedaUpperMat_def, hW_herm, ↓reduceDIte]
    set lamW := hW_herm.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hWinv_le : (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ₀))⁻¹ ≤
        (a₀⁻¹ * Real.exp (2 * μ₀ * |t|)) • (1 : Matrix ι ι ℝ) :=
      (inv_le_inv_smul_one_of_smul_one_le (mul_pos ha₀ (Real.exp_pos _)) hW_pd hW_lo).trans_eq (by
        congr 1; rw [mul_inv, ← Real.exp_neg, show -(-2 * μ₀ * |t|) = 2 * μ₀ * |t| by ring])
    have hsq_W := trace_div_eig_sq_le hn_pos.le htr_W_nn htr_W ha₀ ha₁.le hlam_W (by positivity)
    have hexp_2μ₀ : Real.exp (2 * μ₀ * |t|) ≤ Real.exp (2 * θ₂ * |t|) :=
      Real.exp_le_exp.mpr (by dsimp only [θ₂]; nlinarith [abs_nonneg t])
    have hexp_η4μ : Real.exp (2 * η * |t|) * Real.exp (4 * (μ₁ + μ₀) * |t|) =
        Real.exp (2 * θ₂ * |t|) := by rw [← Real.exp_add]; congr 1; dsimp only [θ₂]; ring
    have hscalar_E : a₀⁻¹ * Real.exp (2 * μ₀ * |t|) +
        (stateEnergyGramian A ℒ t (t + σ₀)).trace *
          (1 + (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ₀)).trace / lamW) ^ 2 ≤
        K_E * Real.exp (2 * θ₂ * |t|) := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hexp_2μ₀ (inv_nonneg.mpr ha₀.le))
        (mul_le_mul htr_Y hsq_W (sq_nonneg _) (by positivity))
      have h2 : n * (ζ₂ * Real.exp (2 * η * |t|)) *
          ((1 + n * a₁ / a₀) ^ 2 * Real.exp (4 * (μ₁ + μ₀) * |t|)) =
          n * ζ₂ * (1 + n * a₁ / a₀) ^ 2 * Real.exp (2 * θ₂ * |t|) := by
        rw [← hexp_η4μ]; ring
      dsimp only [K_E]; linarith
    exact ((add_le_add_left hWinv_le _).trans_eq (add_smul _ _ _).symm).trans
      (smul_le_smul_of_nonneg_right hscalar_E Matrix.PosSemidef.one.nonneg)
  have hlo_final : (K_D⁻¹ * Real.exp (-2 * θ₁ * |t|)) • (1 : Matrix ι ι ℝ) ≤ S t := by
    have hsc : K_D⁻¹ * Real.exp (-2 * θ₁ * |t|) ≤ (ikedaLowerScalar A B ℒ t σ₀)⁻¹ :=
      (le_of_eq (by rw [mul_inv, ← Real.exp_neg,
        show -(2 * θ₁ * |t|) = -2 * θ₁ * |t| by ring])).trans (inv_anti₀ hd_pos_le.1 hd_pos_le.2)
    exact (smul_le_smul_of_nonneg_right hsc Matrix.PosSemidef.one.nonneg).trans hikeda_lo
  exact ⟨hlo_final, hikeda_hi.trans hE_le⟩

/-- Two-sided exponential bounds on any global symmetric PSD solution `S` of the shifted Riccati
equation `(6.1)` (`IsRiccatiSolution A B ℒ S`) under `(H1)` and `(H2)`. -/
theorem ikeda_exponential_bounds_of_riccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {K₀ a η μ₀ μ₁ : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a) (hη : 0 < η)
    (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hA_nubg : ∀ t τ : ℝ, ‖transitionMatrix A t τ‖ ≤
      K₀ * Real.exp (η * |τ|) * Real.exp (a * |t - τ|))
    {α₀ α₁ : ℝ → ℝ} (hα₀ : ∀ σ ≥ 0, 0 < α₀ σ) (hα₁ : ∀ σ ≥ 0, 0 < α₁ σ)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hW_bd : ∀ t : ℝ, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • (1 : Matrix ι ι ℝ))
    {ℒ : ℝ} (hℒ_nn : 0 ≤ ℒ) {S : ℝ → Matrix ι ι ℝ}
    (hS : IsRiccatiSolution A B ℒ S)
    (hS_sym : ∀ t : ℝ, (S t)ᵀ = S t) (hS_psd : ∀ t : ℝ, (S t).PosSemidef) :
    let θ₁ := μ₁ + 4 * η
    let θ₂ := η + 2 * (μ₁ + μ₀)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℝ,
      (C₁ * Real.exp (-2 * θ₁ * |t|)) • (1 : Matrix ι ι ℝ) ≤ S t ∧
        S t ≤ (C₂ * Real.exp (2 * θ₂ * |t|)) • (1 : Matrix ι ι ℝ) := by
  have hY_all := lemma_2_shifted_state_energy_bounds hA hK₀ ha hη hℒ_nn hA_nubg σ₀ hσ₀
  exact ikeda_exponential_bounds_of_riccati_of_stateEnergy hA hB hη hμ₀ hμ₁ hα₀ hα₁ hσ₀
    (hY_all 0).1 (hY_all 0).2.1 hℒ_nn (fun t ↦ (hY_all t).2.2) hW_bd hS hS_sym hS_psd

private theorem shifted_stabilization_of_riccati_of_stateEnergy {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {η μ₀ μ₁ : ℝ} (hη : 0 < η) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    {α₀ α₁ : ℝ → ℝ} (hα₀ : ∀ σ ≥ 0, 0 < α₀ σ) (hα₁ : ∀ σ ≥ 0, 0 < α₁ σ)
    {σ₀ ζ₁ ζ₂ ℒ : ℝ} (hσ₀ : 0 < σ₀) (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂)
    (hY_bd : ∀ t : ℝ,
      (ζ₁ * Real.exp (-2 * η * |t|)) • (1 : Matrix ι ι ℝ) ≤ stateEnergyGramian A ℒ t (t + σ₀) ∧
        stateEnergyGramian A ℒ t (t + σ₀) ≤
          (ζ₂ * Real.exp (2 * η * |t|)) • (1 : Matrix ι ι ℝ))
    (hW_bd : ∀ t : ℝ, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • (1 : Matrix ι ι ℝ))
    (hℒ : 2 * (μ₁ + 4 * η) < ℒ)
    {S : ℝ → Matrix ι ι ℝ} (hS : IsRiccatiSolution A B ℒ S)
    (hS_sym : ∀ t : ℝ, (S t)ᵀ = S t) (hS_psd : ∀ t : ℝ, (S t).PosSemidef) :
    let θ₁ := μ₁ + 4 * η
    let θ₂ := η + 2 * (μ₁ + μ₀)
    let F : ℝ → Matrix κ ι ℝ := fun t ↦ (1 / 2 : ℝ) • ((B t)ᵀ * S t)
    IsLocallyBoundedMeasurable F ∧
      ∃ M : ℝ, IsNUESForwardWith
        (fun t ↦ A t + (ℒ / 2) • (1 : Matrix ι ι ℝ) - B t * F t)
        M (ℒ / 2 - θ₁) (θ₁ + θ₂) := by
  intro θ₁ θ₂ F
  have hS_loc : IsLocallyBoundedMeasurable S :=
    isLocallyBoundedMeasurable_of_continuous (continuous_of_isRiccatiSolution hS)
  have hF_loc : IsLocallyBoundedMeasurable F :=
    (isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_transpose hB) hS_loc).smul_real
      (1 / 2 : ℝ)
  refine ⟨hF_loc, ?_⟩
  by_cases hne : Nonempty ι
  · let : Nonempty ι := hne
    have hθ₁_pos : 0 < θ₁ := by dsimp only [θ₁]; linarith
    have hθ₂_nn : 0 ≤ θ₂ := by dsimp only [θ₂]; positivity
    obtain ⟨C₁, hC₁, C₂, hC₂, hS_bd⟩ := ikeda_exponential_bounds_of_riccati_of_stateEnergy
      hA hB hη hμ₀ hμ₁ hα₀ hα₁ hσ₀ hζ₁ hζ₂ (by linarith) hY_bd hW_bd hS hS_sym hS_psd
    let V : ℝ → Matrix ι ι ℝ := fun t ↦ A t + (ℒ / 2) • (1 : Matrix ι ι ℝ) - B t * F t
    have hV_loc : IsLocallyBoundedMeasurable V :=
      (hA.add (isLocallyBoundedMeasurable_const _)).sub (isLocallyBoundedMeasurable_mul hB hF_loc)
    have hlyap : ∀ᵐ t : ℝ, ∃ S' : Matrix ι ι ℝ, HasDerivAt S S' t ∧
        S' + (V t)ᵀ * S t + S t * V t ≤ -((1 : Matrix ι ι ℝ) + ℒ • S t) := by
      filter_upwards [ae_hasDerivAt_of_isRiccatiSolution hA hB hS] with t hS'
      refine ⟨riccatiRHS A B ℒ t (S t), hS', ?_⟩
      have heq : riccatiRHS A B ℒ t (S t) + (V t)ᵀ * S t + S t * V t =
          -((1 : Matrix ι ι ℝ) + ℒ • S t) := by
        rw [riccatiRHS_apply]; dsimp only [V, F]
        have hFT : ((1 / 2 : ℝ) • ((B t)ᵀ * S t))ᵀ = (1 / 2 : ℝ) • (S t * B t) := by
          rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hS_sym t]
        rw [Matrix.transpose_sub, Matrix.transpose_mul, hFT]
        simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      exact heq.le
    exact ⟨max 1 (Real.sqrt (C₂ / C₁)),
      proposition_3_lyapunov_nues_ac hV_loc hS_sym
        (fun a₁ b₁ _ ↦ absolutelyContinuousOnInterval_of_isRiccatiSolution hA hB hS a₁ b₁)
        hC₁ hC₂ hθ₁_pos.le hθ₂_nn hS_bd hℒ hlyap⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨1, (isNUESForwardWith_def _ _ _ _).mpr
      ⟨le_rfl, by dsimp only [θ₁]; linarith, by dsimp only [θ₁, θ₂]; positivity, fun s t _ ↦ ?_⟩⟩
    rw [Subsingleton.elim (transitionMatrix _ t s) 0, norm_zero]; positivity

private theorem nucc_stabilizability_of_riccati_of_stateEnergy {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {η μ₀ μ₁ : ℝ} (hη : 0 < η) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    {α₀ α₁ : ℝ → ℝ} (hα₀ : ∀ σ ≥ 0, 0 < α₀ σ) (hα₁ : ∀ σ ≥ 0, 0 < α₁ σ)
    {σ₀ ζ₁ ζ₂ ℒ : ℝ} (hσ₀ : 0 < σ₀) (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂)
    (hY_bd : ∀ t : ℝ,
      (ζ₁ * Real.exp (-2 * η * |t|)) • (1 : Matrix ι ι ℝ) ≤ stateEnergyGramian A ℒ t (t + σ₀) ∧
        stateEnergyGramian A ℒ t (t + σ₀) ≤
          (ζ₂ * Real.exp (2 * η * |t|)) • (1 : Matrix ι ι ℝ))
    (hW_bd : ∀ t : ℝ, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • (1 : Matrix ι ι ℝ))
    (hℒ : 2 * (μ₁ + 4 * η) < ℒ)
    {S : ℝ → Matrix ι ι ℝ} (hS : IsRiccatiSolution A B ℒ S)
    (hS_sym : ∀ t : ℝ, (S t)ᵀ = S t) (hS_psd : ∀ t : ℝ, (S t).PosSemidef) :
    let θ₁ := μ₁ + 4 * η
    let θ₂ := η + 2 * (μ₁ + μ₀)
    let F : ℝ → Matrix κ ι ℝ := fun t ↦ (1 / 2 : ℝ) • ((B t)ᵀ * S t)
    IsLocallyBoundedMeasurable F ∧
      ∃ M : ℝ, IsNUESForwardWith (fun t ↦ A t - B t * F t) M (ℒ - θ₁) (θ₁ + θ₂) := by
  intro θ₁ θ₂ F
  obtain ⟨hF_loc, M, hW_nues⟩ := shifted_stabilization_of_riccati_of_stateEnergy
    hA hB hη hμ₀ hμ₁ hα₀ hα₁ hσ₀ hζ₁ hζ₂ hY_bd hW_bd hℒ hS hS_sym hS_psd
  obtain ⟨hM, _, hδ, hbd⟩ := (isNUESForwardWith_def _ _ _ _).mp hW_nues
  have hACL : IsLocallyBoundedMeasurable (fun t ↦ A t - B t * F t) :=
    hA.sub (isLocallyBoundedMeasurable_mul hB hF_loc)
  refine ⟨hF_loc, M, (isNUESForwardWith_def _ _ _ _).mpr
    ⟨hM, by dsimp only [θ₁] at hℒ ⊢; linarith, hδ, fun s t hst ↦ ?_⟩⟩
  have hsh : (fun r ↦ A r + (ℒ / 2) • (1 : Matrix ι ι ℝ) - B r * F r) =
      fun r ↦ (A r - B r * F r) + (ℒ / 2) • (1 : Matrix ι ι ℝ) := funext fun _ ↦ by abel
  have h1 := hbd s t hst
  rw [hsh, transitionMatrix_add_smul_one hACL (ℒ / 2) t s, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(ℒ / 2) * (t - s))).le
  rw [← mul_assoc, ← Real.exp_add, show -(ℒ / 2) * (t - s) + (ℒ / 2) * (t - s) = 0 by ring,
    Real.exp_zero, one_mul] at hmul
  refine hmul.trans_eq ?_
  calc Real.exp (-(ℒ / 2) * (t - s)) *
        (M * Real.exp ((θ₁ + θ₂) * |s|) * Real.exp (-(ℒ / 2 - θ₁) * (t - s)))
      = M * Real.exp ((θ₁ + θ₂) * |s|) *
          (Real.exp (-(ℒ / 2) * (t - s)) * Real.exp (-(ℒ / 2 - θ₁) * (t - s))) := by ring
    _ = M * Real.exp ((θ₁ + θ₂) * |s|) * Real.exp (-(ℒ - θ₁) * (t - s)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [θ₁]; ring_nf

/-- Lemma 4 (Eq. (6.8) `\label{est-sof}`, L2080–2088, given any global symmetric PSD solution `S`
of the Riccati equation `(6.1)` `IsRiccatiSolution A B ℒ S`): for `ℒ > 2 θ₁` with `θ₁ = μ₁ + 4 η`
and `θ₂ = η + 2 (μ₁ + μ₀)`, the feedback `F(t) = (1 / 2) B(t)ᵀ S(t)` renders the shifted
closed-loop system `A(t) + (ℒ / 2) I - B(t) F(t)` NUES forward with rate `ℒ / 2 - θ₁` and
nonuniformity `θ₁ + θ₂`. -/
theorem lemma_4_shifted_stabilization_of_riccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {K₀ a η μ₀ μ₁ : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a) (hη : 0 < η)
    (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hA_nubg : ∀ t τ : ℝ, ‖transitionMatrix A t τ‖ ≤
      K₀ * Real.exp (η * |τ|) * Real.exp (a * |t - τ|))
    {α₀ α₁ : ℝ → ℝ} (hα₀ : ∀ σ ≥ 0, 0 < α₀ σ) (hα₁ : ∀ σ ≥ 0, 0 < α₁ σ)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hW_bd : ∀ t : ℝ, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • (1 : Matrix ι ι ℝ))
    {ℒ : ℝ} (hℒ : 2 * (μ₁ + 4 * η) < ℒ)
    {S : ℝ → Matrix ι ι ℝ} (hS : IsRiccatiSolution A B ℒ S)
    (hS_sym : ∀ t : ℝ, (S t)ᵀ = S t) (hS_psd : ∀ t : ℝ, (S t).PosSemidef) :
    let θ₁ := μ₁ + 4 * η
    let θ₂ := η + 2 * (μ₁ + μ₀)
    let F : ℝ → Matrix κ ι ℝ := fun t ↦ (1 / 2 : ℝ) • ((B t)ᵀ * S t)
    IsLocallyBoundedMeasurable F ∧
      ∃ M : ℝ, IsNUESForwardWith
        (fun t ↦ A t + (ℒ / 2) • (1 : Matrix ι ι ℝ) - B t * F t)
        M (ℒ / 2 - θ₁) (θ₁ + θ₂) := by
  have hY_all := lemma_2_shifted_state_energy_bounds hA hK₀ ha hη (by linarith) hA_nubg σ₀ hσ₀
  exact shifted_stabilization_of_riccati_of_stateEnergy hA hB hη hμ₀ hμ₁ hα₀ hα₁ hσ₀
    (hY_all 0).1 (hY_all 0).2.1 (fun t ↦ (hY_all t).2.2) hW_bd hℒ hS hS_sym hS_psd

/-- Theorem 10 (`\label{T2}`, L1860–1877, given any global symmetric PSD solution `S` of Eq. `(6.1)`
`IsRiccatiSolution A B ℒ S`): under `(H1)` and `(H2)`, for `ℒ > 2 θ₁` with `θ₁ = μ₁ + 4 η` and
`θ₂ = η + 2 (μ₁ + μ₀)`, the feedback gain `F(t) = (1 / 2) B(t)ᵀ S(t)` renders `A - B F` NUES
forward with rate `ℒ - θ₁` and nonuniformity `θ₁ + θ₂`. -/
theorem theorem_10_nucc_stabilizability_of_riccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {K₀ a η μ₀ μ₁ : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a) (hη : 0 < η)
    (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hA_nubg : ∀ t τ : ℝ, ‖transitionMatrix A t τ‖ ≤
      K₀ * Real.exp (η * |τ|) * Real.exp (a * |t - τ|))
    {α₀ α₁ : ℝ → ℝ} (hα₀ : ∀ σ ≥ 0, 0 < α₀ σ) (hα₁ : ∀ σ ≥ 0, 0 < α₁ σ)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hW_bd : ∀ t : ℝ, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • (1 : Matrix ι ι ℝ))
    {ℒ : ℝ} (hℒ : 2 * (μ₁ + 4 * η) < ℒ)
    {S : ℝ → Matrix ι ι ℝ} (hS : IsRiccatiSolution A B ℒ S)
    (hS_sym : ∀ t : ℝ, (S t)ᵀ = S t) (hS_psd : ∀ t : ℝ, (S t).PosSemidef) :
    let θ₁ := μ₁ + 4 * η
    let θ₂ := η + 2 * (μ₁ + μ₀)
    let F : ℝ → Matrix κ ι ℝ := fun t ↦ (1 / 2 : ℝ) • ((B t)ᵀ * S t)
    IsLocallyBoundedMeasurable F ∧
      ∃ M : ℝ, IsNUESForwardWith (fun t ↦ A t - B t * F t) M (ℒ - θ₁) (θ₁ + θ₂) := by
  have hY_all := lemma_2_shifted_state_energy_bounds hA hK₀ ha hη (by linarith) hA_nubg σ₀ hσ₀
  exact nucc_stabilizability_of_riccati_of_stateEnergy hA hB hη hμ₀ hμ₁ hα₀ hα₁ hσ₀
    (hY_all 0).1 (hY_all 0).2.1 (fun t ↦ (hY_all t).2.2) hW_bd hℒ hS hS_sym hS_psd

private lemma shifted_ctrlGramian_posDef_of_bounds {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {μ₀ μ₁ ℒ σ₀ : ℝ} {α₀ α₁ : ℝ → ℝ} (hα₀ : ∀ σ ≥ 0, 0 < α₀ σ) (hσ₀ : 0 < σ₀) (hℒ_nn : 0 ≤ ℒ)
    (hW_bd : ∀ t : ℝ, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • (1 : Matrix ι ι ℝ)) :
    ∀ t : ℝ, ∃ σ > 0, (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)).PosDef := fun t ↦
  ⟨σ₀, hσ₀, Matrix.posDef_of_smul_one_le
    (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (hα₀ σ₀ hσ₀.le)))
    (shifted_ctrlGramian_bounds hA hB hℒ_nn hσ₀.le
      (hW_bd t σ₀ le_rfl).1 (hW_bd t σ₀ le_rfl).2).1⟩

/-- Lemma 4 (Eq. (6.8) `\label{est-sof}`, unconditional Riccati construction). -/
theorem lemma_4_shifted_stabilization {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {K₀ a η μ₀ μ₁ : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a) (hη : 0 < η) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hA_nubg : ∀ t τ : ℝ, ‖transitionMatrix A t τ‖ ≤
      K₀ * Real.exp (η * |τ|) * Real.exp (a * |t - τ|))
    {α₀ α₁ : ℝ → ℝ} (hα₀ : ∀ σ ≥ 0, 0 < α₀ σ) (hα₁ : ∀ σ ≥ 0, 0 < α₁ σ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hW_bd : ∀ t : ℝ, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • (1 : Matrix ι ι ℝ))
    {ℒ : ℝ} (hℒ : 2 * (μ₁ + 4 * η) < ℒ) :
    let θ₁ := μ₁ + 4 * η; let θ₂ := η + 2 * (μ₁ + μ₀)
    ∃ F : ℝ → Matrix κ ι ℝ, IsLocallyBoundedMeasurable F ∧
      ∃ M : ℝ, IsNUESForwardWith (fun t ↦ A t + (ℒ / 2) • (1 : Matrix ι ι ℝ) - B t * F t)
        M (ℒ / 2 - θ₁) (θ₁ + θ₂) := by
  intro θ₁ θ₂
  have hW_ex := shifted_ctrlGramian_posDef_of_bounds hA hB hα₀ hσ₀ (by linarith) hW_bd
  exact ⟨fun t ↦ (1 / 2 : ℝ) • ((B t)ᵀ * globalPosSemidefRiccati A B ℒ t),
    lemma_4_shifted_stabilization_of_riccati hA hB hK₀ ha hη hμ₀ hμ₁ hA_nubg hα₀ hα₁ hσ₀ hW_bd hℒ
      (isRiccatiSolution_globalPosSemidefRiccati hA hB ℒ hW_ex)
      (fun t ↦ transpose_globalPosSemidefRiccati hA hB ℒ t (hW_ex t))
      (fun t ↦ posSemidef_globalPosSemidefRiccati hA hB ℒ t (hW_ex t))⟩

/-- Theorem 10 (`\label{T2}`, unconditional Riccati construction via `globalPosSemidefRiccati`):
under `(H1)` and `(H2)`, for every `ℒ > 2 θ₁` there exist locally bounded measurable `F` and
`M ≥ 1` such that `A - B F` satisfies `IsNUESForwardWith _ M (ℒ - θ₁) (θ₁ + θ₂)`. -/
theorem theorem_10_nucc_stabilizability {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {K₀ a η μ₀ μ₁ : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a) (hη : 0 < η) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hA_nubg : ∀ t τ : ℝ, ‖transitionMatrix A t τ‖ ≤
      K₀ * Real.exp (η * |τ|) * Real.exp (a * |t - τ|))
    {α₀ α₁ : ℝ → ℝ} (hα₀ : ∀ σ ≥ 0, 0 < α₀ σ) (hα₁ : ∀ σ ≥ 0, 0 < α₁ σ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hW_bd : ∀ t : ℝ, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • (1 : Matrix ι ι ℝ))
    {ℒ : ℝ} (hℒ : 2 * (μ₁ + 4 * η) < ℒ) :
    let θ₁ := μ₁ + 4 * η; let θ₂ := η + 2 * (μ₁ + μ₀)
    ∃ F : ℝ → Matrix κ ι ℝ, IsLocallyBoundedMeasurable F ∧
      ∃ M : ℝ, IsNUESForwardWith (fun t ↦ A t - B t * F t) M (ℒ - θ₁) (θ₁ + θ₂) := by
  intro θ₁ θ₂
  have hW_ex := shifted_ctrlGramian_posDef_of_bounds hA hB hα₀ hσ₀ (by linarith) hW_bd
  exact ⟨fun t ↦ (1 / 2 : ℝ) • ((B t)ᵀ * globalPosSemidefRiccati A B ℒ t),
    theorem_10_nucc_stabilizability_of_riccati hA hB hK₀ ha hη hμ₀ hμ₁ hA_nubg hα₀ hα₁ hσ₀ hW_bd
      hℒ (isRiccatiSolution_globalPosSemidefRiccati hA hB ℒ hW_ex)
      (fun t ↦ transpose_globalPosSemidefRiccati hA hB ℒ t (hW_ex t))
      (fun t ↦ posSemidef_globalPosSemidefRiccati hA hB ℒ t (hW_ex t))⟩

end RiccatiStabilization

/-! ### 2. Main Result: Observability Implies Detectability (Section 6.2: Theorem 9 & Figure 2) -/

section MainResult

variable {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι] [DecidableEq μ]

/-- Strengthened Theorem 9 (`\label{ObsImplicaDetect}`, Figure 2 `\label{fig-MainTheoProof}`):
if `(A, C)` is NUCO on `ℝ` (with uniform threshold `σ₀`, Erratum 1c), then `(A, C)` is strongly
nonuniformly exponentially detectable (`IsStrongNUED A C`). Proved directly via dual NUCC,
the nonuniform Kalman property (`lemma_1_nucc_kalman`), fixed-horizon state-energy bounds
(`lemma_2_shifted_state_energy_bounds_of_kalman`), Riccati stabilization, and Theorem 8. -/
theorem theorem_9_nuco_implies_strong_nued {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    (hnuco : IsNUCOOn A C univ) :
    IsStrongNUED A C := by
  have hAd := isLocallyBoundedMeasurable_dualA hA
  have hBd := isLocallyBoundedMeasurable_dualB hC
  have hnucc_dual : IsNUCCOn (dualA A) (dualB C) univ :=
    (theorem_6_dual_nuco_iff_nucc hA hC).mp hnuco
  obtain ⟨hW_dual, _⟩ := (isNUCCOn_iff_bounds (dualA A) (dualB C) univ).mp hnucc_dual
  rw [hasNUCCGramianBoundsOn_def] at hW_dual
  obtain ⟨μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, σ₀, hσ₀, hW_bd⟩ := hW_dual
  have hkal_dual : HasNonuniformKalmanOn (dualA A) univ :=
    lemma_1_nucc_kalman hAd hBd (Or.inl rfl) hnucc_dual
  rw [hasNonuniformKalmanOn_def] at hkal_dual
  obtain ⟨ν, hν, α, _, hα_bdd, hAd_bd⟩ := hkal_dual
  let θ₁ : ℝ := μ₁ + 4 * ν
  let θ₂ : ℝ := ν + 2 * (μ₁ + μ₀)
  let ℒ : ℝ := 3 * θ₁ + 2 * θ₂ + 1
  have hℒ_nn : 0 ≤ ℒ := by dsimp only [ℒ, θ₁, θ₂]; positivity
  have hℒ_gt : 2 * θ₁ < ℒ := by dsimp only [ℒ, θ₁, θ₂]; linarith
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hY_bd⟩ := lemma_2_shifted_state_energy_bounds_of_kalman hAd hν hα_bdd
    (fun t τ ↦ hAd_bd t trivial τ trivial) hℒ_nn hσ₀
  have hW_ex := shifted_ctrlGramian_posDef_of_bounds hAd hBd hα₀ hσ₀ hℒ_nn
    (fun t σ hσ ↦ hW_bd t trivial σ hσ)
  let F : ℝ → Matrix μ ι ℝ :=
    fun t ↦ (1 / 2 : ℝ) • ((dualB C t)ᵀ * globalPosSemidefRiccati (dualA A) (dualB C) ℒ t)
  obtain ⟨hF_loc, M, hNUES_dual⟩ := nucc_stabilizability_of_riccati_of_stateEnergy
    hAd hBd hν hμ₀ hμ₁ hα₀ hα₁ hσ₀ hζ₁ hζ₂ hY_bd (fun t σ hσ ↦ hW_bd t trivial σ hσ) hℒ_gt
    (isRiccatiSolution_globalPosSemidefRiccati hAd hBd ℒ hW_ex)
    (fun t ↦ transpose_globalPosSemidefRiccati hAd hBd ℒ t (hW_ex t))
    (fun t ↦ posSemidef_globalPosSemidefRiccati hAd hBd ℒ t (hW_ex t))
  let L : ℝ → Matrix ι μ ℝ := fun t ↦ (F (-t))ᵀ
  have hL_loc : IsLocallyBoundedMeasurable L :=
    isLocallyBoundedMeasurable_transpose hF_loc.comp_neg
  have hdual_eq : dualA (fun t ↦ A t - L t * C t) = fun t ↦ dualA A t - dualB C t * F t := by
    funext t
    simp only [dualA_apply, dualB_apply, L, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, neg_neg]
  rw [← hdual_eq] at hNUES_dual
  rw [isStrongNUED_def]
  exact ⟨L, hL_loc, theorem_8_dual_very_strong_forward_imp_strong_forward
    (hA.sub (isLocallyBoundedMeasurable_mul hL_loc hC)) hNUES_dual
    (by dsimp only [ℒ, θ₁, θ₂]; linarith)⟩

/-- **Theorem 9 (`\label{ObsImplicaDetect}`, main result of `arXiv:2508.09918v1`)**:
if `(A, C)` is nonuniformly completely observable on `ℝ` (`IsNUCOOn A C univ`), then `(A, C)` is
nonuniformly exponentially detectable (`IsNUED A C`). -/
theorem theorem_9_nuco_implies_nued {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    (hnuco : IsNUCOOn A C univ) :
    IsNUED A C :=
  (theorem_9_nuco_implies_strong_nued hA hC hnuco).isNUED

end MainResult

/-! ### 3. Counterexample to Reciprocal: Section 6.3 Example 1 ("Example 5") & Remark 12 -/

section Counterexample

private def matE00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
private def matE11 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
private def matL10 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]

private lemma diag_fin2_eq_smul (a b : ℝ) :
    Matrix.diagonal ![a, b] = a • matE00 + b • matE11 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matE00, matE11]

/-- Planar state matrix `A(t) = diag(-t², t²)` of Example 5 (Section 6.3, Example 1). -/
@[expose] def example5A (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-(t ^ 2), t ^ 2]

/-- Definitional unfolding of `example5A`. -/
theorem example5A_def (t : ℝ) : example5A t = Matrix.diagonal ![-(t ^ 2), t ^ 2] := rfl

/-- Output matrix `C(t) = (0, 1)` of Example 5 (Section 6.3, Example 1).
-/
@[expose] def example5C (_ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]

/-- Definitional unfolding of `example5C`. -/
theorem example5C_def (t : ℝ) : example5C t = Matrix.of ![![0, 1]] := rfl

/-- Repaired observer gain `L(t) = (0, 2 t²)ᵀ` of Example 5 (Section 6.3, Example 1). -/
@[expose] def example5L (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![2 * t ^ 2]]

/-- Definitional unfolding of `example5L`. -/
theorem example5L_def (t : ℝ) : example5L t = Matrix.of ![![0], ![2 * t ^ 2]] := rfl

/-- Continuity and local bounded measurability of `example5A`. -/
theorem isLocallyBoundedMeasurable_example5A : IsLocallyBoundedMeasurable example5A := by
  rw [show example5A = fun t : ℝ ↦ -(t ^ 2) • matE00 + (t ^ 2) • matE11 from
    funext fun t ↦ diag_fin2_eq_smul _ _]
  exact isLocallyBoundedMeasurable_of_continuous (by fun_prop)

/-- Continuity and local bounded measurability of `example5C`. -/
theorem isLocallyBoundedMeasurable_example5C : IsLocallyBoundedMeasurable example5C :=
  isLocallyBoundedMeasurable_const _

/-- Continuity and local bounded measurability of `example5L`. -/
theorem isLocallyBoundedMeasurable_example5L : IsLocallyBoundedMeasurable example5L := by
  rw [show example5L = fun t : ℝ ↦ (2 * t ^ 2) • matL10 from funext fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [example5L_def, matL10]]
  exact isLocallyBoundedMeasurable_of_continuous (by fun_prop)

private lemma transitionMatrix_diag_sq (c₁ c₂ t s : ℝ) :
    transitionMatrix (fun r : ℝ ↦ Matrix.diagonal ![c₁ * r ^ 2, c₂ * r ^ 2]) t s =
      Matrix.diagonal
        ![Real.exp (c₁ * (t ^ 3 - s ^ 3) / 3), Real.exp (c₂ * (t ^ 3 - s ^ 3) / 3)] := by
  have hA : IsLocallyBoundedMeasurable
      (fun r : ℝ ↦ Matrix.diagonal ![c₁ * r ^ 2, c₂ * r ^ 2]) := by
    rw [show (fun r : ℝ ↦ Matrix.diagonal ![c₁ * r ^ 2, c₂ * r ^ 2]) =
      fun r : ℝ ↦ (c₁ * r ^ 2) • matE00 + (c₂ * r ^ 2) • matE11 from
      funext fun r ↦ diag_fin2_eq_smul _ _]
    exact isLocallyBoundedMeasurable_of_continuous (by fun_prop)
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦
    Real.exp (c₁ * (r ^ 3 - s ^ 3) / 3) • matE00 + Real.exp (c₂ * (r ^ 3 - s ^ 3) / 3) • matE11
  have hderiv_exp : ∀ c r : ℝ,
      HasDerivAt (fun u ↦ Real.exp (c * (u ^ 3 - s ^ 3) / 3))
        (c * r ^ 2 * Real.exp (c * (r ^ 3 - s ^ 3) / 3)) r := fun c r ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * r ^ 2) r := by simpa using hasDerivAt_pow 3 r
    exact ((Real.hasDerivAt_exp _).comp r
      (((hp.sub_const (s ^ 3)).const_mul c).div_const 3)).congr_deriv (by ring)
  have hdiff : ∀ r : ℝ, HasDerivAt Φ (Matrix.diagonal ![c₁ * r ^ 2, c₂ * r ^ 2] * Φ r) r :=
    fun r ↦ (((hderiv_exp c₁ r).smul_const matE00).add
      ((hderiv_exp c₂ r).smul_const matE11)).congr_deriv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, matE00, matE11, Matrix.mul_apply])
  have hinit : Φ s = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, matE00, matE11]
  exact (eq_transitionMatrix_of_hasDerivAt hA s hdiff hinit t).symm.trans
    (diag_fin2_eq_smul _ _).symm

/-- Exact transition matrix of `example5A` (L2382–2385):
`Φ_A(t, s) = diag(exp((s³ - t³) / 3), exp((t³ - s³) / 3))`. -/
theorem transitionMatrix_example5A (t s : ℝ) :
    transitionMatrix example5A t s =
      Matrix.diagonal ![Real.exp ((s ^ 3 - t ^ 3) / 3), Real.exp ((t ^ 3 - s ^ 3) / 3)] := by
  rw [show example5A = fun r : ℝ ↦ Matrix.diagonal ![(-1) * r ^ 2, 1 * r ^ 2] from
    funext fun r ↦ by simp [example5A_def], transitionMatrix_diag_sq (-1) 1 t s]
  congr 1; ext i; fin_cases i <;> simp [show -(t ^ 3 - s ^ 3) = s ^ 3 - t ^ 3 by ring]

/-- Example 5 (Section 6.3, Example 1, L2386–2396): `example5A` does not satisfy the nonuniform
Kalman condition on `ℝ`. -/
theorem example_5_not_nonuniformKalman : ¬ HasNonuniformKalmanOn example5A univ := by
  rw [hasNonuniformKalmanOn_def]
  rintro ⟨ν, hν, α, hα_pos, _, hbd⟩
  have hα1 : 0 < α 1 := hα_pos 1 zero_le_one
  let R : ℝ := max 2 (3 * ν + max 0 (3 * Real.log (α 1)) + 1)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_large : 3 * ν + max 0 (3 * Real.log (α 1)) + 1 ≤ R := le_max_right _ _
  have hbd_R := hbd R trivial (R - 1) trivial
  have hentry : Real.exp ((R ^ 3 - (R - 1) ^ 3) / 3) ≤ ‖transitionMatrix example5A R (R - 1)‖ := by
    simpa [transitionMatrix_example5A, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      Matrix.norm_apply_le_l2_opNorm (transitionMatrix example5A R (R - 1)) 1 1
  rw [show |R - (R - 1)| = 1 by rw [show R - (R - 1) = 1 by ring, abs_one],
    abs_of_nonneg (by linarith : 0 ≤ R - 1)] at hbd_R
  have hexp_α : Real.exp (ν * (R - 1)) * α 1 = Real.exp (ν * (R - 1) + Real.log (α 1)) := by
    rw [Real.exp_add, Real.exp_log hα1]
  have hlog_le : (R ^ 3 - (R - 1) ^ 3) / 3 ≤ ν * (R - 1) + Real.log (α 1) :=
    Real.exp_le_exp.mp (hentry.trans (hbd_R.trans_eq hexp_α))
  have h3log : 3 * Real.log (α 1) ≤ max 0 (3 * Real.log (α 1)) := le_max_right _ _
  have hmax_nn : 0 ≤ max 0 (3 * Real.log (α 1)) := le_max_left _ _
  have hR_sq : (3 * ν + max 0 (3 * Real.log (α 1)) + 1) * R ≤ R * R :=
    mul_le_mul_of_nonneg_right hR_large (by linarith)
  nlinarith

/-- Example 5 (Section 6.3, Example 1, L2379): `(example5A, example5C)` is not NUCO on `ℝ`. -/
theorem example_5_not_nuco : ¬ IsNUCOOn example5A example5C univ := fun hnuco ↦
  example_5_not_nonuniformKalman (hnuco.hasNonuniformKalmanOn
    isLocallyBoundedMeasurable_example5A isLocallyBoundedMeasurable_example5C (Or.inl rfl))

/-- Closed-loop error matrix `A(t) - L(t) C(t) = diag(-t², -t²)` in Example 5 (Section 6.3,
Example 1, L2414–2418). -/
theorem example_5_closed_loop (t : ℝ) :
    example5A t - example5L t * example5C t = Matrix.diagonal ![-(t ^ 2), -(t ^ 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example5A_def, example5C_def, example5L_def]; ring

/-- Transition matrix of the closed-loop error system `A - L C` in Example 5 (Section 6.3,
Example 1, L2420–2423). -/
theorem transitionMatrix_example5_closed_loop (t s : ℝ) :
    transitionMatrix (fun r ↦ example5A r - example5L r * example5C r) t s =
      Matrix.diagonal ![Real.exp ((s ^ 3 - t ^ 3) / 3), Real.exp ((s ^ 3 - t ^ 3) / 3)] := by
  rw [show (fun r ↦ example5A r - example5L r * example5C r) =
      fun r : ℝ ↦ Matrix.diagonal ![(-1) * r ^ 2, (-1) * r ^ 2] from
    funext fun r ↦ by rw [example_5_closed_loop]; simp, transitionMatrix_diag_sq (-1) (-1) t s]
  congr 1; ext i; fin_cases i <;> simp [show -(t ^ 3 - s ^ 3) = s ^ 3 - t ^ 3 by ring]

/-- Closed-loop stability of Example 5 (Section 6.3, Example 1, L2425–2457): `A - L C` is both
UES (with `M = exp(4 / 3)`, `β = 1 / 3`) and NUES forward with the paper's exact parameters
`(exp 3, 1 / 3, 1 / 3)`. -/
theorem example_5_closed_loop_ues_and_nues :
    IsUES (fun t ↦ example5A t - example5L t * example5C t) ∧
      IsNUESForwardWith (fun t ↦ example5A t - example5L t * example5C t)
        (Real.exp 3) (1 / 3) (1 / 3) := by
  have hnorm_eq : ∀ s t : ℝ,
      ‖transitionMatrix (fun r ↦ example5A r - example5L r * example5C r) t s‖ =
        Real.exp ((s ^ 3 - t ^ 3) / 3) := fun s t ↦ by
    rw [transitionMatrix_example5_closed_loop, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i ↦ by
      fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]) ?_
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      norm_le_pi_norm ![Real.exp ((s ^ 3 - t ^ 3) / 3), Real.exp ((s ^ 3 - t ^ 3) / 3)] 0
  have hcubic : ∀ s t : ℝ, s ≤ t → (s ^ 3 - t ^ 3) / 3 ≤ 4 / 3 - (1 / 3 : ℝ) * (t - s) := by
    intro s t hst; set d : ℝ := t - s; have hd : 0 ≤ d := sub_nonneg.mpr hst
    have hdiff : t ^ 3 - s ^ 3 = d * (3 * (s + d / 2) ^ 2 + d ^ 2 / 4) := by
      rw [show t = s + d by dsimp [d]; ring]; ring
    have hd_cube : d ^ 3 / 4 ≤ t ^ 3 - s ^ 3 := by
      have hsq : 0 ≤ 3 * (s + d / 2) ^ 2 := by positivity
      nlinarith
    have hd_bound : 0 ≤ d ^ 3 - 4 * d + 16 := by
      rcases le_or_gt d 2 with hd2 | hd2
      · linarith [pow_nonneg hd 3]
      · have h0 : 0 ≤ d * (d ^ 2 - 4) := mul_nonneg hd (by nlinarith); nlinarith
    linarith
  rw [isUES_def, isNUESForwardWith_def]
  refine ⟨⟨1 / 3, by norm_num, Real.exp (4 / 3), Real.one_le_exp (by norm_num), fun s t hst ↦ ?_⟩,
    ⟨Real.one_le_exp (by norm_num), by norm_num, by norm_num, fun s t hst ↦ ?_⟩⟩
  · rw [hnorm_eq s t, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hcubic s t hst])
  · rw [hnorm_eq s t, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hcubic s t hst, abs_nonneg s])

/-- **Example 5 (Section 6.3, Example 1, `\label{Ejemplofinal1a}`–`\label{sistemaerrorejemplo}`)**:
the planar system `(example5A, example5C)` is NUED (even strong NUED) on `ℝ` but is not NUCO on
`ℝ`, proving that Theorem 9 is not an equivalence. -/
theorem example_5_nued_not_nuco :
    IsNUED example5A example5C ∧ ¬ IsNUCOOn example5A example5C univ := by
  rw [isNUED_def]
  exact ⟨⟨example5L, isLocallyBoundedMeasurable_example5L,
    example_5_closed_loop_ues_and_nues.1.isNUESForward⟩, example_5_not_nuco⟩

/-- **Remark 12 (L2482–2484)**: the dual control system `(dualA example5A, dualB example5C)` is not
NUCC on `ℝ`, yet admits a locally bounded measurable linear state-feedback gain `F` rendering
`dualA example5A - dualB example5C * F` NUES forward (indeed UES). -/
theorem remark_12_dual_stabilizable_not_nucc :
    ¬ IsNUCCOn (dualA example5A) (dualB example5C) univ ∧
      ∃ F : ℝ → Matrix (Fin 1) (Fin 2) ℝ, IsLocallyBoundedMeasurable F ∧
        IsNUESForward (fun t ↦ dualA example5A t - dualB example5C t * F t) := by
  refine ⟨fun hnucc ↦ example_5_not_nuco ((theorem_6_dual_nuco_iff_nucc
    isLocallyBoundedMeasurable_example5A isLocallyBoundedMeasurable_example5C).mpr hnucc), ?_⟩
  let F : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun t ↦ (example5L (-t))ᵀ
  have hdual_eq : (fun t ↦ dualA example5A t - dualB example5C t * F t) =
      dualA (fun t ↦ example5A t - example5L t * example5C t) := by
    funext t; simp only [dualA_apply, dualB_apply, F, Matrix.transpose_sub, Matrix.transpose_mul]
  refine ⟨F, isLocallyBoundedMeasurable_transpose isLocallyBoundedMeasurable_example5L.comp_neg, ?_⟩
  rw [hdual_eq]
  exact theorem_8_strong_forward_imp_dual_forward (isLocallyBoundedMeasurable_example5A.sub
    (isLocallyBoundedMeasurable_mul isLocallyBoundedMeasurable_example5L
      isLocallyBoundedMeasurable_example5C))
    example_5_closed_loop_ues_and_nues.1.isStrongNUESForward

end Counterexample

end Papers.arxiv_2508_09918
