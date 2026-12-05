module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Chao Xu,
   Jiancheng An, Chau Yuen, Lajos Hanzo, "Stacked Intelligent Metasurface-Based Transceiver
   Design for Near-Field Wideband Systems", arXiv:2502.11182 (v1),
   https://arxiv.org/abs/2502.11182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11182.ChannelStatistics

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baseband Equivalent Channel Second Moment and Covariance Matrix (Theorem 1)

Formalization of the second-moment matrix recursion
$\mathbb{E}[\mathbf{h}_u^{(k)}\mathbf{h}_u^{(k)\mathrm{H}}] =
\mathbf{F}_k^{(0)\mathrm{H}}\mathbf{\Phi}_k^{(0)}\mathbf{F}_k^{(0)}$
and covariance matrix identity
$\mathbf{C}_{\widetilde{\mathbf{h}}_u^{(k)}\widetilde{\mathbf{h}}_u^{(k)}} =
\mathbf{F}_k^{(0)\mathrm{H}}\mathbf{\Phi}_k^{(0)}\mathbf{F}_k^{(0)} -
\xi^{2(L+1)}\overline{\mathbf{A}}^{(k)\mathrm{H}}\mathbf{g}_u^{(k)}
\mathbf{g}_u^{(k)\mathrm{H}}\overline{\mathbf{A}}^{(k)}$
(Theorem 1, eq. (15) and Appendix A) of Qingchao Li, Mohammed El-Hajjar, Chao Xu, Jiancheng An,
Chau Yuen, and Lajos Hanzo, *"Stacked Intelligent Metasurface-Based Transceiver Design for
Near-Field Wideband Systems"* (`arXiv:2502.11182v1`).

## Main declarations

* `Papers.arxiv_2502_11182.theorem1_secondMoment`: exact second-moment matrix identity
  $\mathbb{E}[\mathbf{h}_u^{(k)}\mathbf{h}_u^{(k)\mathrm{H}}] =
  \mathbf{F}_k^{(0)\mathrm{H}}\mathbf{\Phi}_k^{(0)}\mathbf{F}_k^{(0)}$.
* `Papers.arxiv_2502_11182.theorem1_covariance`: exact covariance matrix identity
  $\mathbf{C}_{\widetilde{\mathbf{h}}_u^{(k)}\widetilde{\mathbf{h}}_u^{(k)}} =
  \mathbf{F}_k^{(0)\mathrm{H}}\mathbf{\Phi}_k^{(0)}\mathbf{F}_k^{(0)} -
  \xi^{2(L+1)}\overline{\mathbf{A}}^{(k)\mathrm{H}}\mathbf{g}_u^{(k)}
  \mathbf{g}_u^{(k)\mathrm{H}}\overline{\mathbf{A}}^{(k)}$ (eq. (15)).
* `Papers.arxiv_2502_11182.theorem1_uniform_covariance`,
  `Papers.arxiv_2502_11182.theorem1_vonMises_covariance`: specializations to i.i.d. uniform
  $\mathcal{U}(-\iota_{\mathrm{p}}, \iota_{\mathrm{p}})$ and von Mises
  $\mathcal{VM}(0, \varpi_{\mathrm{p}})$ phase tuning errors.
* `Papers.arxiv_2502_11182.iidPhaseErrorMeasure`: canonical product probability measure on
  `(Fin (L + 1) × Fin N) → ℝ` witnessing joint existence of i.i.d. phase tuning error families.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2502_11182

section BasebandCovarianceProof

private noncomputable def backwardCovAux {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    (l : ℕ) → l ≤ L → Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ
  | 0, _, Q => phaseNoiseStep ξ (ΘBar 0) Q
  | l + 1, hl, Q =>
      backwardCovAux ξ F ΘBar l (Nat.le_of_lt hl)
        ((F ⟨l, hl⟩)ᴴ * phaseNoiseStep ξ (ΘBar ⟨l + 1, Nat.lt_succ_of_le hl⟩) Q * F ⟨l, hl⟩)

private lemma backwardCovAux_eq_channelNoiseMatrix {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    backwardCovAux ξ F ΘBar L le_rfl (Matrix.vecMulVec g (star g)) =
      channelNoiseMatrix ξ F ΘBar g ⟨0, Nat.zero_lt_succ L⟩ := by
  have hgen : ∀ (l : ℕ) (hl : l ≤ L) (Q : Matrix (Fin N) (Fin N) ℂ),
      phaseNoiseStep ξ (ΘBar ⟨l, Nat.lt_succ_of_le hl⟩) Q =
        channelNoiseMatrix ξ F ΘBar g ⟨l, Nat.lt_succ_of_le hl⟩ →
      backwardCovAux ξ F ΘBar l hl Q =
        channelNoiseMatrix ξ F ΘBar g ⟨0, Nat.zero_lt_succ L⟩ := by
    intro l
    induction l with
    | zero =>
        intro hl Q hQ
        rw [backwardCovAux]
        exact hQ
    | succ l ih =>
        intro hl Q hQ
        rw [backwardCovAux]
        refine ih (Nat.le_of_lt hl) _ ?_
        rw [hQ, ← channelNoiseMatrix_step ξ F ΘBar g l hl]
  exact hgen L le_rfl (Matrix.vecMulVec g (star g)) (channelNoiseMatrix_last ξ F ΘBar g).symm

private lemma integral_simCascadePrefix_quad_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (θBar : Fin (L + 1) → Fin N → ℝ)
    (θTilde : Fin (L + 1) → Fin N → Ω → ℝ)
    (hMeas : ∀ l n, Measurable (θTilde l n))
    (hIndep : iIndepFun (fun p : Fin (L + 1) × Fin N ↦ θTilde p.1 p.2) μ)
    {ξ : ℝ} (hChar : ∀ l n, ∫ ω, Complex.exp (Complex.I * (θTilde l n ω : ℂ)) ∂μ = (ξ : ℂ))
    (l : ℕ) (hl : l ≤ L) (Q : Matrix (Fin N) (Fin N) ℂ) (m₁ m₂ : Fin M) :
    (∫ ω,
      ((simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
          l hl)ᴴ * Q *
        simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
          l hl) m₁ m₂ ∂μ) =
      (F0ᴴ * backwardCovAux ξ F (fun j ↦ phaseShiftMatrix (θBar j)) l hl Q * F0) m₁ m₂ := by
  induction l generalizing Q with
  | zero =>
      rw [backwardCovAux]
      let S0 : Finset (Fin N × Fin N) := Finset.univ
      have hint0 : ∀ p ∈ S0, Integrable (fun ω ↦
          star (F0 p.1 m₁) *
            (star (phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.1 p.1) *
              Q p.1 p.2 *
              phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.2 p.2) *
            F0 p.2 m₂) μ := by
        intro p _
        refine Integrable.of_bound ?_ (‖F0 p.1 m₁‖ * ‖Q p.1 p.2‖ * ‖F0 p.2 m₂‖)
          (ae_of_all _ fun ω ↦ ?_)
        · have hm1 : Measurable (fun ω ↦
              star (phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.1 p.1)) := by
            simp only [phaseShiftMatrix_apply_same, Complex.star_def, ← Complex.exp_conj]
            fun_prop
          have hm2 : Measurable (fun ω ↦
              phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.2 p.2) := by
            simp only [phaseShiftMatrix_apply_same]
            fun_prop
          exact (measurable_const.mul (hm1.mul measurable_const |>.mul hm2) |>.mul
            measurable_const).aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star,
            phaseShiftMatrix_apply_same, phaseShiftMatrix_apply_same,
            norm_exp_I_mul_ofReal, norm_exp_I_mul_ofReal, one_mul, mul_one]
      have hrewrite0 : (fun ω ↦
          ((simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              0 hl)ᴴ * Q *
            simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              0 hl) m₁ m₂) =
          fun ω ↦ ∑ p ∈ S0, star (F0 p.1 m₁) *
            (star (phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.1 p.1) *
              Q p.1 p.2 *
              phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.2 p.2) *
            F0 p.2 m₂ := by
        ext ω
        dsimp [S0]
        rw [Fintype.sum_prod_type]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
          phaseShiftMatrix_def, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, star_mul, Complex.star_def, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hrewrite0, MeasureTheory.integral_finsetSum S0 hint0]
      have hind0 : iIndepFun (θTilde 0) μ :=
        hIndep.precomp (g := fun n : Fin N ↦ ((0 : Fin (L + 1)), n))
          (fun a b h ↦ (Prod.ext_iff.mp h).2)
      have hterm0 : ∀ p ∈ S0,
          (∫ ω, star (F0 p.1 m₁) *
            (star (phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.1 p.1) *
              Q p.1 p.2 *
              phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.2 p.2) *
            F0 p.2 m₂ ∂μ) =
          star (F0 p.1 m₁) *
            phaseNoiseStep ξ (phaseShiftMatrix (θBar 0)) Q p.1 p.2 *
            F0 p.2 m₂ := by
        intro p _
        have hfac : (fun ω ↦ star (F0 p.1 m₁) *
              (star (phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.1 p.1) *
                Q p.1 p.2 *
                phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.2 p.2) *
              F0 p.2 m₂) =
            fun ω ↦ (star (F0 p.1 m₁) * F0 p.2 m₂) *
              (star (phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.1 p.1) *
                Q p.1 p.2 *
                phaseShiftMatrix (fun r ↦ θBar 0 r + θTilde 0 r ω) p.2 p.2) := by
          ext ω; ring
        rw [hfac, integral_const_mul,
          integral_phaseShift_conj_mul (θBar 0) (θTilde 0) (hMeas 0) hind0 (hChar 0) Q p.1 p.2]
        ring
      rw [Finset.sum_congr rfl hterm0]
      dsimp [S0]
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Finset.sum_mul]
      rw [Finset.sum_comm]
  | succ l ih =>
      rw [backwardCovAux]
      let lIdx : Fin (L + 1) := ⟨l + 1, Nat.lt_succ_of_le hl⟩
      let fIdx : Fin L := ⟨l, hl⟩
      let Q' : Matrix (Fin N) (Fin N) ℂ :=
        (F fIdx)ᴴ * phaseNoiseStep ξ (phaseShiftMatrix (θBar lIdx)) Q * F fIdx
      rw [← ih (Nat.le_of_lt hl) Q']
      obtain ⟨C, hC_nn, hC⟩ := abs_simCascadePrefix_le F0 F l (Nat.le_of_lt hl)
      let idxFinset : Finset ((Fin N × Fin N) × (Fin N × Fin N)) := Finset.univ
      have hθm := measurable_thetaSum θBar θTilde hMeas
      have hint_succ : ∀ q ∈ idxFinset, Integrable (fun ω ↦
          (star (simCascadePrefix F0 F
              (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              l (Nat.le_of_lt hl) q.1.1 m₁) *
            star (F fIdx q.1.2 q.1.1) *
            F fIdx q.2.1 q.2.2 *
            simCascadePrefix F0 F
              (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              l (Nat.le_of_lt hl) q.2.2 m₂) *
          (star (phaseShiftMatrix (fun r ↦ θBar lIdx r + θTilde lIdx r ω) q.1.2 q.1.2) *
            Q q.1.2 q.2.1 *
            phaseShiftMatrix (fun r ↦ θBar lIdx r + θTilde lIdx r ω) q.2.1 q.2.1)) μ := by
        intro q _
        refine Integrable.of_bound ?_
          (C * ‖F fIdx q.1.2 q.1.1‖ * ‖F fIdx q.2.1 q.2.2‖ * C * ‖Q q.1.2 q.2.1‖)
          (ae_of_all _ fun ω ↦ ?_)
        · have hmA1 := continuous_star.measurable.comp
            ((continuous_simCascadePrefix F0 F l (Nat.le_of_lt hl) q.1.1 m₁).measurable.comp hθm)
          have hmA2 :=
            (continuous_simCascadePrefix F0 F l (Nat.le_of_lt hl) q.2.2 m₂).measurable.comp hθm
          have hmE1 : Measurable (fun ω ↦
              star (phaseShiftMatrix (fun r ↦ θBar lIdx r + θTilde lIdx r ω) q.1.2 q.1.2)) := by
            simp only [phaseShiftMatrix_apply_same, Complex.star_def, ← Complex.exp_conj]
            fun_prop
          have hmE2 : Measurable (fun ω ↦
              phaseShiftMatrix (fun r ↦ θBar lIdx r + θTilde lIdx r ω) q.2.1 q.2.1) := by
            simp only [phaseShiftMatrix_apply_same]
            fun_prop
          exact (((hmA1.mul measurable_const |>.mul measurable_const |>.mul hmA2).mul
            (hmE1.mul measurable_const |>.mul hmE2))).aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star,
            norm_star, phaseShiftMatrix_apply_same, phaseShiftMatrix_apply_same,
            norm_exp_I_mul_ofReal, norm_exp_I_mul_ofReal, one_mul, mul_one]
          have h1 := hC (fun j r ↦ θBar j r + θTilde j r ω) q.1.1 m₁
          have h2 := hC (fun j r ↦ θBar j r + θTilde j r ω) q.2.2 m₂
          gcongr
      have hrewrite_lhs : (fun ω ↦
          ((simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              (l + 1) hl)ᴴ * Q *
            simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              (l + 1) hl) m₁ m₂) =
          fun ω ↦ ∑ q ∈ idxFinset,
            (star (simCascadePrefix F0 F
                (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) q.1.1 m₁) *
              star (F fIdx q.1.2 q.1.1) *
              F fIdx q.2.1 q.2.2 *
              simCascadePrefix F0 F
                (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) q.2.2 m₂) *
            (star (phaseShiftMatrix (fun r ↦ θBar lIdx r + θTilde lIdx r ω) q.1.2 q.1.2) *
              Q q.1.2 q.2.1 *
              phaseShiftMatrix (fun r ↦ θBar lIdx r + θTilde lIdx r ω) q.2.1 q.2.1) := by
        ext ω
        dsimp [idxFinset]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hstep_entry : ∀ (θ : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℂ) (r c : Fin N),
            (phaseShiftMatrix θ * A) r c = phaseShiftMatrix θ r r * A r c := by
          intro θ A r c
          simp [Matrix.mul_apply, phaseShiftMatrix_def, Matrix.diagonal_apply]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
          hstep_entry, star_sum, star_mul, Complex.star_def, Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          rw [Finset.sum_comm]
          enter [2, b]
          rw [Finset.sum_comm]
          enter [2, c]
          rw [Finset.sum_comm]
        conv_lhs =>
          rw [Finset.sum_comm]
          enter [2, c]
          rw [Finset.sum_comm]
        conv_lhs =>
          rw [Finset.sum_comm]
          enter [2, d]
          rw [Finset.sum_comm]
        conv_lhs =>
          enter [2, d]
          rw [Finset.sum_comm]
          enter [2, b]
          rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      have hint_rhs : ∀ q ∈ idxFinset, Integrable (fun ω ↦
          (star (simCascadePrefix F0 F
              (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              l (Nat.le_of_lt hl) q.1.1 m₁) *
            star (F fIdx q.1.2 q.1.1) *
            F fIdx q.2.1 q.2.2 *
            simCascadePrefix F0 F
              (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              l (Nat.le_of_lt hl) q.2.2 m₂) *
          phaseNoiseStep ξ (phaseShiftMatrix (θBar lIdx)) Q q.1.2 q.2.1) μ := by
        intro q _
        refine Integrable.of_bound ?_
          (C * ‖F fIdx q.1.2 q.1.1‖ * ‖F fIdx q.2.1 q.2.2‖ * C *
            ‖phaseNoiseStep ξ (phaseShiftMatrix (θBar lIdx)) Q q.1.2 q.2.1‖)
          (ae_of_all _ fun ω ↦ ?_)
        · have hmA1 := continuous_star.measurable.comp
            ((continuous_simCascadePrefix F0 F l (Nat.le_of_lt hl) q.1.1 m₁).measurable.comp hθm)
          have hmA2 :=
            (continuous_simCascadePrefix F0 F l (Nat.le_of_lt hl) q.2.2 m₂).measurable.comp hθm
          exact ((hmA1.mul measurable_const |>.mul measurable_const |>.mul hmA2).mul
            measurable_const).aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star]
          have h1 := hC (fun j r ↦ θBar j r + θTilde j r ω) q.1.1 m₁
          have h2 := hC (fun j r ↦ θBar j r + θTilde j r ω) q.2.2 m₂
          gcongr
      have hrewrite_rhs : (fun ω ↦
          ((simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              l (Nat.le_of_lt hl))ᴴ * Q' *
            simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              l (Nat.le_of_lt hl)) m₁ m₂) =
          fun ω ↦ ∑ q ∈ idxFinset,
            (star (simCascadePrefix F0 F
                (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) q.1.1 m₁) *
              star (F fIdx q.1.2 q.1.1) *
              F fIdx q.2.1 q.2.2 *
              simCascadePrefix F0 F
                (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) q.2.2 m₂) *
            phaseNoiseStep ξ (phaseShiftMatrix (θBar lIdx)) Q q.1.2 q.2.1 := by
        ext ω
        dsimp [idxFinset]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp only [Q', Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
          Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          rw [Finset.sum_comm]
          enter [2, b]
          rw [Finset.sum_comm]
        conv_lhs =>
          rw [Finset.sum_comm]
          enter [2, c]
          rw [Finset.sum_comm]
          enter [2, a]
          rw [Finset.sum_comm]
        conv_lhs =>
          enter [2, c]
          rw [Finset.sum_comm]
          enter [2, d]
          rw [Finset.sum_comm]
        conv_lhs =>
          rw [Finset.sum_comm]
          enter [2, d]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rw [hrewrite_lhs, hrewrite_rhs, MeasureTheory.integral_finsetSum idxFinset hint_succ,
        MeasureTheory.integral_finsetSum idxFinset hint_rhs]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      let S : Set (Fin (L + 1) × Fin N) := {p | (p.1 : ℕ) ≤ l}
      let T : Set (Fin (L + 1) × Fin N) := {p | p.1 = lIdx}
      have hdisj : Disjoint S T := by
        rw [Set.disjoint_left]
        rintro p hpS hpT
        change (p.1 : ℕ) ≤ l at hpS
        change p.1 = lIdx at hpT
        rw [hpT] at hpS
        change l + 1 ≤ l at hpS
        omega
      have hind_ST := hIndep.indepFun_set S T hdisj (fun p ↦ hMeas p.1 p.2)
      let fS : (S → ℝ) → ℂ := fun u ↦
        star (simCascadePrefix F0 F
            (fun j ↦ phaseShiftMatrix (fun r' ↦ θBar j r' +
              if h : (j : ℕ) ≤ l then u ⟨(j, r'), h⟩ else 0))
            l (Nat.le_of_lt hl) q.1.1 m₁) *
          star (F fIdx q.1.2 q.1.1) *
          F fIdx q.2.1 q.2.2 *
          simCascadePrefix F0 F
            (fun j ↦ phaseShiftMatrix (fun r' ↦ θBar j r' +
              if h : (j : ℕ) ≤ l then u ⟨(j, r'), h⟩ else 0))
            l (Nat.le_of_lt hl) q.2.2 m₂
      let gT : (T → ℝ) → ℂ := fun v ↦
        star (Complex.exp (Complex.I * ((θBar lIdx q.1.2 + v ⟨(lIdx, q.1.2), rfl⟩ : ℝ) : ℂ))) *
          Q q.1.2 q.2.1 *
          Complex.exp (Complex.I * ((θBar lIdx q.2.1 + v ⟨(lIdx, q.2.1), rfl⟩ : ℝ) : ℂ))
      have hm_trunc : Measurable (fun (u : S → ℝ) (j : Fin (L + 1)) (r' : Fin N) ↦
          θBar j r' + if h : (j : ℕ) ≤ l then u ⟨(j, r'), h⟩ else 0) := by
        refine Measurable.of_eval fun j ↦ Measurable.of_eval fun r' ↦ ?_
        by_cases hj : (j : ℕ) ≤ l
        · simp only [hj, ↓reduceDIte]
          exact measurable_const.add (measurable_pi_apply _)
        · simp only [hj, ↓reduceDIte]
          exact measurable_const
      have hfS_meas : Measurable fS := by
        have hm1 := (continuous_simCascadePrefix F0 F l (Nat.le_of_lt hl) q.1.1 m₁).measurable.comp
          hm_trunc
        have hm2 := (continuous_simCascadePrefix F0 F l (Nat.le_of_lt hl) q.2.2 m₂).measurable.comp
          hm_trunc
        exact (continuous_star.measurable.comp hm1).mul measurable_const |>.mul measurable_const
          |>.mul hm2
      have hgT_meas : Measurable gT := by
        have h1 : Measurable (fun v : T → ℝ ↦
            Complex.exp (Complex.I * ((θBar lIdx q.1.2 + v ⟨(lIdx, q.1.2), rfl⟩ : ℝ) : ℂ))) :=
          by fun_prop
        have h2 : Measurable (fun v : T → ℝ ↦
            Complex.exp (Complex.I * ((θBar lIdx q.2.1 + v ⟨(lIdx, q.2.1), rfl⟩ : ℝ) : ℂ))) :=
          by fun_prop
        exact (continuous_star.measurable.comp h1).mul measurable_const |>.mul h2
      have hind_fg : (fun ω ↦ fS (fun p : S ↦ θTilde p.1.1 p.1.2 ω)) ⟂ᵢ[μ]
          (fun ω ↦ gT (fun p : T ↦ θTilde p.1.1 p.1.2 ω)) :=
        hind_ST.comp hfS_meas hgT_meas
      have hfS_eq : (fun ω ↦ fS (fun p : S ↦ θTilde p.1.1 p.1.2 ω)) =
          fun ω ↦
            star (simCascadePrefix F0 F
                (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) q.1.1 m₁) *
              star (F fIdx q.1.2 q.1.1) *
              F fIdx q.2.1 q.2.2 *
              simCascadePrefix F0 F
                (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) q.2.2 m₂ := by
        ext ω
        have hc1 := congrFun (congrFun (simCascadePrefix_congr F0 F
          (Θ₁ := fun j ↦ phaseShiftMatrix (fun r' ↦ θBar j r' +
            if h : (j : ℕ) ≤ l then θTilde j r' ω else 0))
          (Θ₂ := fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
          l (Nat.le_of_lt hl)
          (fun j hj ↦ by congr 1; ext r; simp only [hj, ↓reduceDIte])) q.1.1) m₁
        have hc2 := congrFun (congrFun (simCascadePrefix_congr F0 F
          (Θ₁ := fun j ↦ phaseShiftMatrix (fun r' ↦ θBar j r' +
            if h : (j : ℕ) ≤ l then θTilde j r' ω else 0))
          (Θ₂ := fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
          l (Nat.le_of_lt hl)
          (fun j hj ↦ by congr 1; ext r; simp only [hj, ↓reduceDIte])) q.2.2) m₂
        exact congrArg₂
          (fun x y ↦ star x * star (F fIdx q.1.2 q.1.1) * F fIdx q.2.1 q.2.2 * y) hc1 hc2
      have hgT_eq : (fun ω ↦ gT (fun p : T ↦ θTilde p.1.1 p.1.2 ω)) =
          fun ω ↦
            star (phaseShiftMatrix (fun r ↦ θBar lIdx r + θTilde lIdx r ω) q.1.2 q.1.2) *
              Q q.1.2 q.2.1 *
              phaseShiftMatrix (fun r ↦ θBar lIdx r + θTilde lIdx r ω) q.2.1 q.2.1 := by
        ext ω
        simp [gT, phaseShiftMatrix_apply_same]
      rw [hfS_eq, hgT_eq] at hind_fg
      have hind_lIdx : iIndepFun (θTilde lIdx) μ :=
        hIndep.precomp (g := fun n : Fin N ↦ (lIdx, n)) (fun a b h ↦ (Prod.ext_iff.mp h).2)
      have hm_lhs : AEStronglyMeasurable
          (fun ω ↦
            star (simCascadePrefix F0 F
                (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) q.1.1 m₁) *
              star (F fIdx q.1.2 q.1.1) *
              F fIdx q.2.1 q.2.2 *
              simCascadePrefix F0 F
                (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) q.2.2 m₂) μ :=
        hfS_eq ▸ (hfS_meas.comp (Measurable.of_eval fun p ↦ hMeas p.1.1 p.1.2)).aestronglyMeasurable
      have hm_rhs : AEStronglyMeasurable
          (fun ω ↦
            star (phaseShiftMatrix (fun r ↦ θBar lIdx r + θTilde lIdx r ω) q.1.2 q.1.2) *
              Q q.1.2 q.2.1 *
              phaseShiftMatrix (fun r ↦ θBar lIdx r + θTilde lIdx r ω) q.2.1 q.2.1) μ :=
        hgT_eq ▸ (hgT_meas.comp (Measurable.of_eval fun p ↦ hMeas p.1.1 p.1.2)).aestronglyMeasurable
      rw [hind_fg.integral_fun_mul_eq_mul_integral hm_lhs hm_rhs,
        integral_phaseShift_conj_mul (θBar lIdx) (θTilde lIdx) (hMeas lIdx) hind_lIdx
          (hChar lIdx) Q q.1.2 q.2.1,
        integral_mul_const]

/-- **Theorem 1 (Second Moment Matrix $\mathbb{E}[\mathbf{h}_u^{(k)} \mathbf{h}_u^{(k)\mathrm{H}}]$,
Appendix A)**:
$\mathbb{E}[\mathbf{h}_u^{(k)} \mathbf{h}_u^{(k)\mathrm{H}}] = \mathbf{F}_k^{(0)\mathrm{H}}
\mathbf{\Phi}_k^{(0)} \mathbf{F}_k^{(0)}$. -/
theorem theorem1_secondMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (θBar : Fin (L + 1) → Fin N → ℝ)
    (θTilde : Fin (L + 1) → Fin N → Ω → ℝ)
    (hMeas : ∀ l n, Measurable (θTilde l n))
    (hIndep : iIndepFun (fun p : Fin (L + 1) × Fin N ↦ θTilde p.1 p.2) μ)
    {ξ : ℝ} (hChar : ∀ l n, ∫ ω, Complex.exp (Complex.I * (θTilde l n ω : ℂ)) ∂μ = (ξ : ℂ))
    (g : Fin N → ℂ) (m₁ m₂ : Fin M) :
    (∫ ω, basebandChannelVec F0 F
        (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m₁ *
      star (basebandChannelVec F0 F
        (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m₂) ∂μ) =
      (F0ᴴ * channelNoiseMatrix ξ F (fun l ↦ phaseShiftMatrix (θBar l)) g
        ⟨0, Nat.zero_lt_succ L⟩ * F0) m₁ m₂ := by
  have hprod : (fun ω ↦
      basebandChannelVec F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m₁ *
        star (basebandChannelVec F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m₂)) =
      fun ω ↦ ((simCascadePrefix F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) L le_rfl)ᴴ *
        Matrix.vecMulVec g (star g) *
        simCascadePrefix F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) L le_rfl) m₁ m₂ := by
    ext ω
    simp only [basebandChannelVec_apply, holographicBeamformer_def, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul,
      Complex.star_def, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hprod, integral_simCascadePrefix_quad_eq F0 F θBar θTilde hMeas hIndep hChar L le_rfl
    (Matrix.vecMulVec g (star g)) m₁ m₂,
    backwardCovAux_eq_channelNoiseMatrix ξ F (fun l ↦ phaseShiftMatrix (θBar l)) g]

/-- **Theorem 1 (Covariance Matrix of $\widetilde{\mathbf{h}}_u^{(k)} = \mathbf{h}_u^{(k)} -
\overline{\mathbf{h}}_u^{(k)}$, eq. (15))**:
$\mathbf{C}_{\widetilde{\mathbf{h}}_u^{(k)} \widetilde{\mathbf{h}}_u^{(k)}} =
\mathbf{F}_k^{(0)\mathrm{H}} \mathbf{\Phi}_k^{(0)} \mathbf{F}_k^{(0)} -
\xi^{2(L+1)} \overline{\mathbf{A}}^{(k)\mathrm{H}} \mathbf{g}_u^{(k)}
\mathbf{g}_u^{(k)\mathrm{H}} \overline{\mathbf{A}}^{(k)}$. -/
theorem theorem1_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (θBar : Fin (L + 1) → Fin N → ℝ)
    (θTilde : Fin (L + 1) → Fin N → Ω → ℝ)
    (hMeas : ∀ l n, Measurable (θTilde l n))
    (hIndep : iIndepFun (fun p : Fin (L + 1) × Fin N ↦ θTilde p.1 p.2) μ)
    {ξ : ℝ} (hChar : ∀ l n, ∫ ω, Complex.exp (Complex.I * (θTilde l n ω : ℂ)) ∂μ = (ξ : ℂ))
    (g : Fin N → ℂ) (m₁ m₂ : Fin M) :
    (∫ ω,
      (basebandChannelVec F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m₁ -
        detBasebandChannelVec ξ F0 F (fun l ↦ phaseShiftMatrix (θBar l)) g m₁) *
      star (basebandChannelVec F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m₂ -
        detBasebandChannelVec ξ F0 F (fun l ↦ phaseShiftMatrix (θBar l)) g m₂) ∂μ) =
      basebandChannelCov ξ F0 F (fun l ↦ phaseShiftMatrix (θBar l)) g m₁ m₂ := by
  let h : Ω → Fin M → ℂ := fun ω ↦
    basebandChannelVec F0 F (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g
  let hBar : Fin M → ℂ := detBasebandChannelVec ξ F0 F (fun l ↦ phaseShiftMatrix (θBar l)) g
  have hint_m : ∀ m : Fin M, Integrable (fun ω ↦ h ω m) μ := by
    intro m
    obtain ⟨C, _, hC⟩ := abs_simCascadePrefix_le F0 F L le_rfl
    refine Integrable.of_bound ?_ (∑ n : Fin N, C * ‖g n‖) (ae_of_all _ fun ω ↦ ?_)
    · have hm_fn : ∀ n ∈ (Finset.univ : Finset (Fin N)),
          AEStronglyMeasurable (fun ω ↦
            star (simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              L le_rfl n m) * g n) μ := fun n _ ↦
        ((continuous_star.measurable.comp
          ((continuous_simCascadePrefix F0 F L le_rfl n m).measurable.comp
            (measurable_thetaSum θBar θTilde hMeas))).mul measurable_const).aestronglyMeasurable
      change AEStronglyMeasurable
        (fun ω ↦ ∑ n ∈ (Finset.univ : Finset (Fin N)),
          star (simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
            L le_rfl n m) * g n) μ
      exact Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin N)) hm_fn
    · simp only [h, basebandChannelVec_apply, holographicBeamformer_def]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (hC (fun j r ↦ θBar j r + θTilde j r ω) n m) (norm_nonneg _)
  have hint_sq : Integrable (fun ω ↦ h ω m₁ * star (h ω m₂)) μ := by
    obtain ⟨C, _, hC⟩ := abs_simCascadePrefix_le F0 F L le_rfl
    refine Integrable.of_bound ((hint_m m₁).aestronglyMeasurable.mul
        (hint_m m₂).aestronglyMeasurable.star)
      ((∑ n : Fin N, C * ‖g n‖) * (∑ n : Fin N, C * ‖g n‖)) (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_star]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · simp only [h, basebandChannelVec_apply, holographicBeamformer_def]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (hC (fun j r ↦ θBar j r + θTilde j r ω) n m₁)
          (norm_nonneg _))
    · simp only [h, basebandChannelVec_apply, holographicBeamformer_def]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (hC (fun j r ↦ θBar j r + θTilde j r ω) n m₂)
          (norm_nonneg _))
  have hcov_int : (∫ ω, (h ω m₁ - hBar m₁) * star (h ω m₂ - hBar m₂) ∂μ) =
      (∫ ω, h ω m₁ * star (h ω m₂) ∂μ) - (∫ ω, h ω m₁ ∂μ) * star (hBar m₂) -
        (hBar m₁ * star (∫ ω, h ω m₂ ∂μ) - hBar m₁ * star (hBar m₂)) := by
    have hexp : (fun ω ↦ (h ω m₁ - hBar m₁) * star (h ω m₂ - hBar m₂)) =
        fun ω ↦ (h ω m₁ * star (h ω m₂) - h ω m₁ * star (hBar m₂)) -
          (hBar m₁ * star (h ω m₂) - hBar m₁ * star (hBar m₂)) := by
      ext ω
      rw [star_sub]
      ring
    have hint_m2_star : Integrable (fun ω ↦ star (h ω m₂)) μ :=
      (hint_m m₂).norm.mono' (hint_m m₂).aestronglyMeasurable.star (ae_of_all _ fun ω ↦ by simp)
    rw [hexp,
      integral_sub (f := fun ω ↦ h ω m₁ * star (h ω m₂) - h ω m₁ * star (hBar m₂))
        (g := fun ω ↦ hBar m₁ * star (h ω m₂) - hBar m₁ * star (hBar m₂))
        (hint_sq.sub ((hint_m m₁).mul_const _))
        ((hint_m2_star.const_mul _).sub (integrable_const _)),
      integral_sub (f := fun ω ↦ h ω m₁ * star (h ω m₂)) (g := fun ω ↦ h ω m₁ * star (hBar m₂))
        hint_sq ((hint_m m₁).mul_const _),
      integral_sub (f := fun ω ↦ hBar m₁ * star (h ω m₂)) (g := fun ω ↦ hBar m₁ * star (hBar m₂))
        (hint_m2_star.const_mul _) (integrable_const _),
      integral_mul_const, integral_const_mul]
    simp [integral_conj]
  change (∫ ω, (h ω m₁ - hBar m₁) * star (h ω m₂ - hBar m₂) ∂μ) = _
  rw [hcov_int,
    theorem1_mean F0 F θBar θTilde hMeas hIndep hChar g m₁,
    theorem1_mean F0 F θBar θTilde hMeas hIndep hChar g m₂,
    theorem1_secondMoment F0 F θBar θTilde hMeas hIndep hChar g m₁ m₂]
  rw [basebandChannelCov_def, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  dsimp [hBar]
  ring

/-- **Theorem 1 specialization to uniform phase tuning errors**
$\widetilde{\theta}_n^{(l)} \stackrel{\mathrm{i.i.d.}}{\sim}
\mathcal{U}(-\iota_{\mathrm{p}}, \iota_{\mathrm{p}})$, where $\xi =
\frac{\sin(\iota_{\mathrm{p}})}{\iota_{\mathrm{p}}}$. -/
theorem theorem1_uniform_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (θBar : Fin (L + 1) → Fin N → ℝ)
    (θTilde : Fin (L + 1) → Fin N → Ω → ℝ)
    (hMeas : ∀ l n, Measurable (θTilde l n))
    (hIndep : iIndepFun (fun p : Fin (L + 1) × Fin N ↦ θTilde p.1 p.2) μ)
    {ιp : ℝ} (hι : 0 < ιp)
    (hLaw : ∀ l n, HasLaw (θTilde l n) (uniformPhaseErrorMeasure ιp) μ)
    (g : Fin N → ℂ) (m₁ m₂ : Fin M) :
    (∫ ω,
      (basebandChannelVec F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m₁ -
        detBasebandChannelVec (Real.sin ιp / ιp) F0 F
          (fun l ↦ phaseShiftMatrix (θBar l)) g m₁) *
      star (basebandChannelVec F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m₂ -
        detBasebandChannelVec (Real.sin ιp / ιp) F0 F
          (fun l ↦ phaseShiftMatrix (θBar l)) g m₂) ∂μ) =
      basebandChannelCov (Real.sin ιp / ιp) F0 F (fun l ↦ phaseShiftMatrix (θBar l)) g m₁ m₂ := by
  refine theorem1_covariance F0 F θBar θTilde hMeas hIndep (fun l n ↦ ?_) g m₁ m₂
  have hc := (hLaw l n).integral_comp (f := fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
    (by fun_prop)
  exact hc.trans (integral_exp_I_mul_uniformPhaseError hι)

/-- **Theorem 1 specialization to von Mises phase tuning errors**
$\widetilde{\theta}_n^{(l)} \stackrel{\mathrm{i.i.d.}}{\sim}
\mathcal{VM}(0, \varpi_{\mathrm{p}})$, where $\xi =
\frac{I_1(\varpi_{\mathrm{p}})}{I_0(\varpi_{\mathrm{p}})}$. -/
theorem theorem1_vonMises_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (θBar : Fin (L + 1) → Fin N → ℝ)
    (θTilde : Fin (L + 1) → Fin N → Ω → ℝ)
    (hMeas : ∀ l n, Measurable (θTilde l n))
    (hIndep : iIndepFun (fun p : Fin (L + 1) × Fin N ↦ θTilde p.1 p.2) μ)
    {ϖp : ℝ} (hϖ : 0 ≤ ϖp)
    (hLaw : ∀ l n, HasLaw (θTilde l n) (vonMisesPhaseErrorMeasure ϖp) μ)
    (g : Fin N → ℂ) (m₁ m₂ : Fin M) :
    (∫ ω,
      (basebandChannelVec F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m₁ -
        detBasebandChannelVec (Real.besselI 1 ϖp / Real.besselI 0 ϖp) F0 F
          (fun l ↦ phaseShiftMatrix (θBar l)) g m₁) *
      star (basebandChannelVec F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m₂ -
        detBasebandChannelVec (Real.besselI 1 ϖp / Real.besselI 0 ϖp) F0 F
          (fun l ↦ phaseShiftMatrix (θBar l)) g m₂) ∂μ) =
      basebandChannelCov (Real.besselI 1 ϖp / Real.besselI 0 ϖp) F0 F
        (fun l ↦ phaseShiftMatrix (θBar l)) g m₁ m₂ := by
  refine theorem1_covariance F0 F θBar θTilde hMeas hIndep (fun l n ↦ ?_) g m₁ m₂
  have hc := (hLaw l n).integral_comp (f := fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
    (by fun_prop)
  exact hc.trans (integral_exp_I_mul_vonMisesPhaseError hϖ)

/-- Canonical product probability measure on `(Fin (L + 1) × Fin N) → ℝ` with i.i.d. marginal
measure `ν`, witnessing the existence of i.i.d. phase tuning error families on genuine product
probability spaces. -/
noncomputable def iidPhaseErrorMeasure (L N : ℕ) (ν : Measure ℝ) :
    Measure ((Fin (L + 1) × Fin N) → ℝ) :=
  Measure.pi fun _ ↦ ν

lemma iidPhaseErrorMeasure_def (L N : ℕ) (ν : Measure ℝ) :
    iidPhaseErrorMeasure L N ν = Measure.pi fun _ ↦ ν := rfl

instance isProbabilityMeasure_iidPhaseErrorMeasure (L N : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (iidPhaseErrorMeasure L N ν) := by
  rw [iidPhaseErrorMeasure_def]
  infer_instance

/-- Coordinate projections on `iidPhaseErrorMeasure L N ν` are mutually independent. -/
theorem iIndepFun_coord_iidPhaseErrorMeasure (L N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun (fun (p : Fin (L + 1) × Fin N) (ω : (Fin (L + 1) × Fin N) → ℝ) ↦ ω p)
      (iidPhaseErrorMeasure L N ν) := by
  rw [iidPhaseErrorMeasure_def]
  exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

/-- Each coordinate projection on `iidPhaseErrorMeasure L N ν` has law `ν`. -/
theorem hasLaw_coord_iidPhaseErrorMeasure (L N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (l : Fin (L + 1)) (n : Fin N) :
    HasLaw (fun ω : (Fin (L + 1) × Fin N) → ℝ ↦ ω (l, n)) ν
      (iidPhaseErrorMeasure L N ν) where
  aemeasurable := (measurable_pi_apply (l, n)).aemeasurable
  map_eq := by
    rw [iidPhaseErrorMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin (L + 1) × Fin N ↦ ν) (l, n)).map_eq

end BasebandCovarianceProof

end Papers.arxiv_2502_11182
