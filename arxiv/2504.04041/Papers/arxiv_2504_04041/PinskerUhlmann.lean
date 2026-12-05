module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxia Liu, Zhiyong Zheng, Oleksiy
   Zhedanov, Yi Zhang, Heng Guo, Kun Tian, Zixian Gong, Zhiming Zheng, Zhe Hu, "Authenticated
   Sublinear Quantum Private Information Retrieval", arXiv:2504.04041v1,
   https://arxiv.org/abs/2504.04041v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Probability.Divergence
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2504_04041.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Coin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order

/-!
# Section 3 (Preliminaries): Pinsker, Generalized Uhlmann, and Nayak Bounds

This module formalizes the information-theoretic building blocks for Section 3 of Liu et al.,
*Authenticated Sublinear Quantum Private Information Retrieval* (`arXiv:2504.04041`):

- **Lemma 1 (Pinsker's inequality)**: Base-2 and natural-logarithm forms together with
  witnesses documenting the `ln 2` discrepancy in `main.tex:242`.
- **Quantum Pinsker's inequality** (`main.tex:262`): Proved via the two-outcome Helstrom
  measuring channel and data processing of quantum relative entropy.
- **Lemma 2 (Generalized Uhlmann Theorem)** (`main.tex:244-256`): Exact bound
  `|⟨ψ | (I ⊗ U) | φ⟩|² ≥ 1 - √(ln 2 · ε / 2)` and exponential bound `≥ 2^{-ε}`.
- **Nayak's QRAC bound and interactive Holevo bound**: Induction on database length via the
  classical–quantum chain rule, Holevo's bound, and Fano's inequality, plus the interactive
  Holevo upper bound for `SingleServerQPIR` protocols.

## Main definitions

- `l1DistPMF`, `klDivNat`, `klDivBase2`: Finite-alphabet `ℓ₁` distance and KL divergence.

## Main results

- `pinsker_base2`, `pinsker_nat`, `pinsker_rhs_discrepancy`, `pinsker_nat_literal_counterexample`
- `quantum_pinsker_nat`, `quantum_pinsker_base2`,
  `traceNorm_le_sqrt_two_log_two_mul_relativeEntropyBase2`
- `one_sub_le_exp_neg_two_sq`, `generalized_uhlmann_exp`, `generalized_uhlmann`
- `nayak_holevo_lower_bound`, `nayak_qrac_bound`, `holevoInformation_prod_le_left_add_two_logb`,
  `holevoInformation_singleServerQPIR_le`
-/

public section

namespace Papers.arxiv_2504_04041

open scoped BigOperators ComplexOrder ENNReal Matrix Kronecker
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Section 3.1: Lemma 1 (Pinsker's Inequality) -/

section Lemma1

variable {α : Type*} [Fintype α]

/-- Classical `ℓ₁` distance `‖p - q‖₁ = ∑ a, |p(a) - q(a)|` between two finite PMFs. -/
noncomputable def l1DistPMF (p q : PMF α) : ℝ :=
  ∑ a : α, |(p a).toReal - (q a).toReal|

/-- The `ℓ₁` distance is twice the total variation distance `dist p q`. -/
theorem l1DistPMF_eq_two_mul_dist (p q : PMF α) :
    l1DistPMF p q = 2 * dist p q := by
  rw [l1DistPMF, Cslib.Probability.PMF.dist_eq]
  ring

/-- Classical Kullback–Leibler divergence in nats `∑ a, p(a) ln(p(a) / q(a))`. -/
noncomputable def klDivNat (p q : PMF α) : ℝ :=
  ∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)

/-- Classical Kullback–Leibler divergence in bits `∑ a, p(a) log₂(p(a) / q(a))`. -/
noncomputable def klDivBase2 (p q : PMF α) : ℝ :=
  klDivNat p q / Real.log 2

/-- Natural-logarithm Pinsker inequality:
`S_nat(p ‖ q) ≥ (1 / 2) ‖p - q‖₁² = 2 ‖p - q‖_TV²`. -/
theorem pinsker_nat {p q : PMF α} (hsupp : p.support ⊆ q.support) :
    (1 / 2 : ℝ) * l1DistPMF p q ^ 2 ≤ klDivNat p q ∧
      2 * dist p q ^ 2 ≤ klDivNat p q := by
  have h := Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div hsupp
  refine ⟨?_, h⟩
  rw [l1DistPMF_eq_two_mul_dist, klDivNat]
  linarith

/-- Base-2 Pinsker inequality (repaired Lemma 1 of `arXiv:2504.04041`, `main.tex:238-242`):
`S₂(p ‖ q) ≥ (1 / (2 ln 2)) ‖p - q‖₁² = (2 / ln 2) ‖p - q‖_TV² ≥ 2 ‖p - q‖_TV²`. -/
theorem pinsker_base2 {p q : PMF α} (hsupp : p.support ⊆ q.support) :
    (1 / (2 * Real.log 2)) * l1DistPMF p q ^ 2 ≤ klDivBase2 p q ∧
      (2 / Real.log 2) * dist p q ^ 2 ≤ klDivBase2 p q ∧
      2 * dist p q ^ 2 ≤ klDivBase2 p q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hnat := (pinsker_nat hsupp).2
  have hdiv : (2 / Real.log 2) * dist p q ^ 2 ≤ klDivBase2 p q := by
    rw [klDivBase2, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnat (le_of_lt hlog2)
  refine ⟨?_, hdiv, ?_⟩
  · rw [l1DistPMF_eq_two_mul_dist]
    have heq : (1 / (2 * Real.log 2)) * (2 * dist p q) ^ 2 = (2 / Real.log 2) * dist p q ^ 2 := by
      field_simp [ne_of_gt hlog2]
    rwa [heq]
  · have hge : 2 * dist p q ^ 2 ≤ (2 / Real.log 2) * dist p q ^ 2 := by
      have hsq : 0 ≤ dist p q ^ 2 := sq_nonneg _
      have h1 : (2 : ℝ) ≤ 2 / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        linarith
      nlinarith
    exact le_trans hge hdiv

/-- Formalization note witness (`main.tex:242`): for any distinct finite distributions `p ≠ q`,
the two expressions `(1 / (2 ln 2)) ‖p - q‖₁²` and `2 ‖p - q‖_TV²` equated in Lemma 1 differ
by a factor of `1 / ln 2`. -/
theorem pinsker_rhs_discrepancy {p q : PMF α} (hne : p ≠ q) :
    (1 / (2 * Real.log 2)) * l1DistPMF p q ^ 2 ≠ 2 * dist p q ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hd_pos : 0 < dist p q := dist_pos.mpr hne
  rw [l1DistPMF_eq_two_mul_dist]
  have heq : (1 / (2 * Real.log 2)) * (2 * dist p q) ^ 2 = (2 / Real.log 2) * dist p q ^ 2 := by
    field_simp [ne_of_gt hlog2]
  rw [heq]
  have hgt : 2 * dist p q ^ 2 < (2 / Real.log 2) * dist p q ^ 2 := by
    have h1 : (2 : ℝ) < 2 / Real.log 2 := by
      rw [lt_div_iff₀ hlog2]
      linarith
    nlinarith [sq_pos_of_pos hd_pos]
  exact ne_of_gt hgt

/-- Formalization note witness (`main.tex:242`): with natural-logarithm KL divergence `klDivNat`,
the literal constant `1 / (2 ln 2)` fails on `Bernoulli(3/4)` versus `Bernoulli(1/2)`. -/
theorem pinsker_nat_literal_counterexample :
    ∃ p q : PMF Bool, p.support ⊆ q.support ∧
      klDivNat p q < (1 / (2 * Real.log 2)) * l1DistPMF p q ^ 2 := by
  let p : PMF Bool := coin ⟨3 / 4, by constructor <;> norm_num⟩
  let q : PMF Bool := coin ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨p, q, ?_, ?_⟩
  · intro b _
    rw [PMF.mem_support_iff]
    cases b
    · simp [q, coin_apply]; norm_num
    · simp [q, coin_apply]
  · have hlog2_gt : (0.693147 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog2_lt : Real.log 2 < (0.693148 : ℝ) := by
      have := Real.log_two_lt_d9
      linarith
    have hlog32 : Real.log (3 / 2 : ℝ) < 9 / 22 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (x := (9 / 22 : ℝ)) (by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hkl : klDivNat p q = (3 / 4 : ℝ) * Real.log (3 / 2) - (1 / 4 : ℝ) * Real.log 2 := by
      simp only [klDivNat, Fintype.sum_bool, p, q, coin_apply_toReal, ↓reduceIte,
        Bool.false_eq_true]
      have h1 : (3 / 4 : ℝ) / (1 / 2 : ℝ) = 3 / 2 := by norm_num
      have h2 : (1 - 3 / 4 : ℝ) / (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [h1, h2, Real.log_inv]
      ring
    have hl1 : l1DistPMF p q = 1 / 2 := by
      simp only [l1DistPMF, Fintype.sum_bool, p, q, coin_apply_toReal, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
    rw [hkl, hl1]
    have hrhs : (1 / (2 * (0.693148 : ℝ))) * (1 / 2 : ℝ) ^ 2 <
        (1 / (2 * Real.log 2)) * (1 / 2 : ℝ) ^ 2 := by
      have hinv : 1 / (2 * (0.693148 : ℝ)) < 1 / (2 * Real.log 2) := by
        exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
      nlinarith
    linarith

end Lemma1

/-! ### Section 3.2: Quantum Pinsker's Inequality -/

section QuantumPinsker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Kraus measurement channel realizing a finite POVM `M : POVM Y ι` as a classical–quantum
state on `Unit × Y` with trivial `Unit` quantum block. -/
private theorem relativeEntropy_measureDensity_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (M : POVM Y ι) {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    relativeEntropy
        (classicalQuantumState (M.measureDensity ρ hρ) (fun _ => (1 : Matrix Unit Unit ℂ)))
        (classicalQuantumState (M.measureDensity σ hσ) (fun _ => (1 : Matrix Unit Unit ℂ))) ≤
      relativeEntropy ρ σ := by
  let L (y : Y) : Matrix ι ι ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt ((M.posSemidef y).isHermitian.eigenvalues i) : ℂ)) *
      ((M.posSemidef y).isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
  have hL (y : Y) : M.effect y = (L y)ᴴ * L y := by
    let hH := (M.posSemidef y).isHermitian
    have hnn : ∀ i, 0 ≤ hH.eigenvalues i := (M.posSemidef y).eigenvalues_nonneg
    have hspec := hH.spectral_theorem
    dsimp only [L]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _)ᴴ]
    have hdiag : (Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)))ᴴ *
        Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) =
        Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (hnn i)]
        · simp [hij]
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hdiag, ← Matrix.mul_assoc]
    rw [← Matrix.star_eq_conjTranspose]
    simpa [Matrix.IsHermitian.eigenvectorUnitary, Unitary.conjStarAlgAut_apply,
      Function.comp_def, RCLike.ofReal_real_eq_id] using hspec
  let K (yi : Y × ι) : Matrix (Unit × Y) ι ℂ := Matrix.single ((), yi.1) yi.2 (1 : ℂ) * L yi.1
  have hK : ∑ yi : Y × ι, (K yi)ᴴ * K yi = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner (y : Y) : ∑ i : ι, (K (y, i))ᴴ * K (y, i) = M.effect y := by
      have hs : ∑ i : ι, (K (y, i))ᴴ * K (y, i) =
          (L y)ᴴ * (∑ i : ι, Matrix.single i i (1 : ℂ)) * L y := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [K]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
        calc
          (L y)ᴴ * Matrix.single i ((), y) (1 : ℂ) * (Matrix.single ((), y) i (1 : ℂ) * L y)
              = (L y)ᴴ * (Matrix.single i ((), y) (1 : ℂ) * Matrix.single ((), y) i (1 : ℂ)) *
                  L y := by
                simp only [Matrix.mul_assoc]
          _ = (L y)ᴴ * Matrix.single i i (1 : ℂ) * L y := by
                rw [Matrix.single_mul_single_same, mul_one]
      rw [hs, Matrix.sum_single_one, Matrix.mul_one, hL y]
    simp_rw [hinner]
    exact M.sum_effect
  have happly (τ : Matrix ι ι ℂ) (hτ : IsDensityMatrix τ) :
      ∑ yi : Y × ι, K yi * τ * (K yi)ᴴ =
        classicalQuantumState (M.measureDensity τ hτ) (fun _ => (1 : Matrix Unit Unit ℂ)) := by
    ext ⟨u₁, y₁⟩ ⟨u₂, y₂⟩
    cases u₁; cases u₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      classicalQuantumState, Matrix.blockDiagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      K, Matrix.single_apply]
    rw [Fintype.sum_prod_type]
    by_cases hy : y₁ = y₂
    · subst hy
      simp only [↓reduceIte, Complex.real_smul, mul_one]
      rw [Finset.sum_eq_single y₁]
      · have hprob : ((M.measureDensity τ hτ y₁).toReal : ℂ) = (M.effect y₁ * τ).trace := by
          rw [POVM.measureDensity_apply,
            ENNReal.toReal_ofReal (M.densityProb_nonneg hτ.posSemidef y₁)]
          have him : (M.effect y₁ * τ).trace.im = 0 :=
            (Complex.nonneg_iff.mp ((M.posSemidef y₁).trace_mul_nonneg hτ.posSemidef)).2.symm
          exact Complex.ext (by simp [POVM.densityProb]) (by simp [him])
        rw [hprob, hL y₁, Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
        have ha : ∀ c : ι,
            (∑ a : ι, (if True ∧ i = a then (1 : ℂ) else 0) * L y₁ a c) =
            L y₁ i c := fun c => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro a _ ha; simp [Ne.symm ha]
          · intro h; exact (h (Finset.mem_univ _)).elim
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by rw [ha j]
        · rw [ha x]
      · intro y _ hy
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : y = y₁
      · have h2 : y ≠ y₂ := fun h => hy (h1.symm.trans h)
        simp [h2]
      · simp [h1]
  have hdp := relativeEntropy_kraus_le Finset.univ K hK hρ.posSemidef hσ.posSemidef
  rwa [happly ρ hρ, happly σ hσ] at hdp

/-- **Quantum Pinsker's inequality** (natural-logarithm form):
`2 · T(ρ, σ)² ≤ S_nat(ρ ‖ σ)` for all finite-dimensional density matrices `ρ, σ`. -/
theorem quantum_pinsker_nat {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ((2 * traceDistance ρ σ ^ 2 : ℝ) : WithTop ℝ) ≤ relativeEntropy ρ σ := by
  let hΔ : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  let M : POVM Bool ι := helstromPOVM hΔ
  let p : PMF Bool := M.measureDensity ρ hρ
  let q : PMF Bool := M.measureDensity σ hσ
  have hdp := relativeEntropy_measureDensity_le M hρ hσ
  have hcq := relativeEntropy_classicalQuantumState (ι := Unit) p q
    (ρ := fun _ => (1 : Matrix Unit Unit ℂ)) (σ := fun _ => (1 : Matrix Unit Unit ℂ))
    (fun _ => ⟨Matrix.PosSemidef.one, by simp⟩)
    (fun _ => ⟨Matrix.PosSemidef.one, by simp⟩)
  simp only [relativeEntropy_self, mul_zero, Finset.sum_const_zero, add_zero] at hcq
  rw [hcq] at hdp
  have hdist : dist p q = traceDistance ρ σ := by
    rw [Cslib.Probability.PMF.dist_eq]
    have hhel := helstromPOVM_half_sum_abs_densityProb_sub hΔ (by
      rw [hρ.trace_eq_one, hσ.trace_eq_one])
    have hp_toReal : ∀ b, (p b).toReal = M.densityProb ρ b := fun b => by
      rw [show p b = ENNReal.ofReal (M.densityProb ρ b) from M.measureDensity_apply ρ hρ b,
        ENNReal.toReal_ofReal (M.densityProb_nonneg hρ.posSemidef b)]
    have hq_toReal : ∀ b, (q b).toReal = M.densityProb σ b := fun b => by
      rw [show q b = ENNReal.ofReal (M.densityProb σ b) from M.measureDensity_apply σ hσ b,
        ENNReal.toReal_ofReal (M.densityProb_nonneg hσ.posSemidef b)]
    simp_rw [hp_toReal, hq_toReal]
    linarith
  have hkl := Cslib.Probability.PMF.ofReal_two_mul_dist_sq_le_klDiv p q
  rw [hdist] at hkl
  by_cases htop : InformationTheory.klDiv p.toMeasure q.toMeasure = ⊤
  · simp only [htop, ↓reduceIte] at hdp
    exact le_trans le_top hdp
  · simp only [htop, ↓reduceIte] at hdp
    have hreal : 2 * traceDistance ρ σ ^ 2 ≤
        (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal := by
      have h1 := ENNReal.toReal_mono htop hkl
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    exact le_trans (WithTop.coe_le_coe.mpr hreal) hdp

/-- **Quantum Pinsker's inequality** (base-2 form, `main.tex:262`):
`(1 / (2 ln 2)) ‖ρ - σ‖₁² ≤ S₂(ρ ‖ σ)` for all density matrices `ρ, σ`. -/
theorem quantum_pinsker_base2 {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (((1 / (2 * Real.log 2)) * (ρ - σ).traceNorm ^ 2 : ℝ) : WithTop ℝ) ≤
      relativeEntropyBase2 ρ σ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat := quantum_pinsker_nat hρ hσ
  by_cases hs : SupportLE ρ σ
  · rw [relativeEntropyBase2_of_supportLE hs]
    rw [relativeEntropy_of_supportLE hs, WithTop.coe_le_coe] at hnat
    rw [WithTop.coe_le_coe]
    have htr : traceDistance ρ σ = (ρ - σ).traceNorm / 2 := rfl
    rw [htr] at hnat
    rw [le_div_iff₀ hlog2]
    have hlhs : (1 / (2 * Real.log 2)) * (ρ - σ).traceNorm ^ 2 * Real.log 2 =
        2 * ((ρ - σ).traceNorm / 2) ^ 2 := by
      field_simp [ne_of_gt hlog2]
    linarith
  · rw [relativeEntropyBase2_of_not_supportLE hs]
    exact le_top

/-- Trace-norm form of Quantum Pinsker's inequality (`main.tex:262`):
`‖ρ - σ‖₁ ≤ √(2 ln 2 · (S_nat(ρ ‖ σ) / ln 2))` whenever `SupportLE ρ σ`. -/
theorem traceNorm_le_sqrt_two_log_two_mul_relativeEntropyBase2 {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hs : SupportLE ρ σ) :
    (ρ - σ).traceNorm ≤ Real.sqrt (2 * Real.log 2 * (relativeEntropyReal ρ σ / Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase := quantum_pinsker_base2 hρ hσ
  rw [relativeEntropyBase2_of_supportLE hs, WithTop.coe_le_coe] at hbase
  have hsq : (ρ - σ).traceNorm ^ 2 ≤ 2 * Real.log 2 * (relativeEntropyReal ρ σ / Real.log 2) := by
    have hmul := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 2 * Real.log 2)
    have hlhs : 2 * Real.log 2 * ((1 / (2 * Real.log 2)) * (ρ - σ).traceNorm ^ 2) =
        (ρ - σ).traceNorm ^ 2 := by
      field_simp [ne_of_gt hlog2]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

end QuantumPinsker

/-! ### Section 3.3: Lemma 2 (Generalized Uhlmann Theorem) -/

section Lemma2

/-- Elementary inequality `1 - t ≤ exp (-2 t²)` for all `t ≥ 0`, proved algebraically via a
degree-7 nonnegative Bernstein certificate on `[1/2, 1]`. -/
theorem one_sub_le_exp_neg_two_sq {t : ℝ} (ht : 0 ≤ t) :
    1 - t ≤ Real.exp (-2 * t ^ 2) := by
  by_cases h1 : 1 ≤ t
  · linarith [Real.exp_pos (-2 * t ^ 2)]
  · push Not at h1
    by_cases hhalf : t ≤ 1 / 2
    · have hlin : 1 - t ≤ 1 - 2 * t ^ 2 := by nlinarith
      have hexp : 1 - 2 * t ^ 2 ≤ Real.exp (-2 * t ^ 2) := by
        linarith [Real.add_one_le_exp (-2 * t ^ 2)]
      exact le_trans hlin hexp
    · push Not at hhalf
      have hexp4 : (1 - t ^ 2 / 2) ^ 4 ≤ Real.exp (-2 * t ^ 2) := by
        have hstep : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2 / 2)) := by
          linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]
        have hnonneg : 0 ≤ 1 - t ^ 2 / 2 := by nlinarith
        have hpow := pow_le_pow_left₀ hnonneg hstep 4
        have hexp_pow : Real.exp (-(t ^ 2 / 2)) ^ 4 = Real.exp (-2 * t ^ 2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rwa [hexp_pow] at hpow
      have hpoly : 1 - t ≤ (1 - t ^ 2 / 2) ^ 4 := by
        let v : ℝ := 2 * (1 - t)
        let w : ℝ := 2 * t - 1
        have hv : 0 ≤ v := by dsimp [v]; linarith
        have hw : 0 ≤ w := by dsimp [w]; linarith
        have hid : 16 * ((1 - t ^ 2 / 2) ^ 4 - (1 - t)) =
            t * (w ^ 7 + (7 / 2 : ℝ) * v * w ^ 6 + (13 / 4 : ℝ) * v ^ 2 * w ^ 5 +
              (11 / 8 : ℝ) * v ^ 3 * w ^ 4 + (123 / 16 : ℝ) * v ^ 4 * w ^ 3 +
              (493 / 32 : ℝ) * v ^ 5 * w ^ 2 + (711 / 64 : ℝ) * v ^ 6 * w +
              (353 / 128 : ℝ) * v ^ 7) := by
          dsimp [v, w]
          ring
        have hrhs : 0 ≤ t * (w ^ 7 + (7 / 2 : ℝ) * v * w ^ 6 + (13 / 4 : ℝ) * v ^ 2 * w ^ 5 +
            (11 / 8 : ℝ) * v ^ 3 * w ^ 4 + (123 / 16 : ℝ) * v ^ 4 * w ^ 3 +
            (493 / 32 : ℝ) * v ^ 5 * w ^ 2 + (711 / 64 : ℝ) * v ^ 6 * w +
            (353 / 128 : ℝ) * v ^ 7) := by
          positivity
        linarith
      exact le_trans hpoly hexp4

/-- Unitary adjoint shifts `I ⊗ U` from the left argument of `inner` to `I ⊗ Uᴴ` on the right. -/
private theorem inner_one_kronecker_right {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (U : Matrix κ κ ℂ) (ψ φ : EuclideanSpace ℂ (ι × κ)) :
    inner ℂ ψ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ φ.ofLp)) =
      inner ℂ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ Uᴴ) *ᵥ ψ.ofLp)) φ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Matrix.mulVec, Pi.star_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  calc
    ∑ a : ι, ∑ b : κ,
        (∑ c : ι, ∑ d : κ, (if a = c then (1 : ℂ) else 0) * U b d * φ.ofLp (c, d)) *
          star (ψ.ofLp (a, b))
      = ∑ a : ι, ∑ b : κ, ∑ d : κ, U b d * φ.ofLp (a, d) * star (ψ.ofLp (a, b)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single a]
          · simp [Finset.sum_mul, mul_assoc]
          · intro c _ hc; simp [Ne.symm hc]
          · intro h; exact (h (Finset.mem_univ _)).elim
    _ = ∑ a : ι, ∑ d : κ, ∑ b : κ, φ.ofLp (a, d) * star (star (U b d) * ψ.ofLp (a, b)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
          simp [mul_comm, mul_left_comm, mul_assoc]
    _ = ∑ a : ι, ∑ d : κ,
          φ.ofLp (a, d) *
            star (∑ c : ι, ∑ b : κ,
              (if a = c then (1 : ℂ) else 0) * star (U b d) * ψ.ofLp (c, b)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_eq_single a]
          · simp [Finset.mul_sum]
          · intro c _ hc; simp [Ne.symm hc]
          · intro h; exact (h (Finset.mem_univ _)).elim

/-- Sharp exponential form of the Generalized Uhlmann Theorem:
if `ρ = Tr_κ(|ψ⟩⟨ψ|)` and `σ = Tr_κ(|φ⟩⟨φ|)` satisfy `S₂(ρ ‖ σ) ≤ ε`, then there exists a local
unitary `U ∈ U(κ)` such that `|⟨ψ | (I ⊗ U) | φ⟩|² ≥ 2^{-ε} = exp (-ε ln 2)`. -/
theorem generalized_uhlmann_exp {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ σ : Matrix ι ι ℂ} {ψ φ : EuclideanSpace ℂ (ι × κ)}
    (hρ_pur : partialTraceRight (pureState ψ) = ρ)
    (hσ_pur : partialTraceRight (pureState φ) = σ)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {ε : ℝ} (hS : relativeEntropyBase2 ρ σ ≤ (ε : WithTop ℝ)) :
    ∃ U ∈ Matrix.unitaryGroup κ ℂ,
      Real.exp (-(Real.log 2 * ε)) ≤
        ‖inner ℂ ψ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ φ.ofLp))‖ ^ 2 := by
  have hρ : IsDensityMatrix ρ := by
    rw [← hρ_pur]
    exact (isDensityMatrix_pureState hψ).partialTraceRight
  have hσ : IsDensityMatrix σ := by
    rw [← hσ_pur]
    exact (isDensityMatrix_pureState hφ).partialTraceRight
  obtain ⟨hsupp, hS'⟩ := supportLE_and_relativeEntropyReal_le_of_relativeEntropyBase2_le hS
  have hfid : Real.exp (-relativeEntropyReal ρ σ / 2) ≤ rootFidelity ρ σ :=
    exp_neg_half_relativeEntropyReal_le_rootFidelity hρ hσ hsupp
  obtain ⟨U₀, hU₀, hinner⟩ := exists_localUnitary_inner_eq_rootFidelity ψ φ
  rw [hρ_pur, hσ_pur] at hinner
  have hU₀_star : U₀ᴴ ∈ Matrix.unitaryGroup κ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU₀
  refine ⟨U₀ᴴ, hU₀_star, ?_⟩
  rw [inner_one_kronecker_right, Matrix.conjTranspose_conjTranspose, hinner, Complex.norm_real,
    Real.norm_eq_abs]
  have hfid_nn : 0 ≤ rootFidelity ρ σ := le_trans (le_of_lt (Real.exp_pos _)) hfid
  rw [abs_of_nonneg hfid_nn]
  have hsq : Real.exp (-relativeEntropyReal ρ σ) ≤ rootFidelity ρ σ ^ 2 := by
    have hp := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hfid 2
    have he :
        Real.exp (-relativeEntropyReal ρ σ / 2) ^ 2 = Real.exp (-relativeEntropyReal ρ σ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rwa [he] at hp
  exact le_trans (Real.exp_le_exp.mpr (by linarith)) hsq

/-- **Lemma 2 (Generalized Uhlmann Theorem)** (`arXiv:2504.04041`, `main.tex:244-256`):
if density matrices `ρ, σ` satisfy `S₂(ρ ‖ σ) ≤ ε` (`ε ≥ 0`) and `|ψ⟩, |φ⟩` purify `ρ, σ` on
`ι × κ`, then there exists a local unitary `U ∈ U(κ)` such that
`|⟨ψ | (I ⊗ U) | φ⟩|² ≥ 1 - √(ln 2 · ε / 2)`. -/
theorem generalized_uhlmann {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ σ : Matrix ι ι ℂ} {ψ φ : EuclideanSpace ℂ (ι × κ)}
    (hρ_pur : partialTraceRight (pureState ψ) = ρ)
    (hσ_pur : partialTraceRight (pureState φ) = σ)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hS : relativeEntropyBase2 ρ σ ≤ (ε : WithTop ℝ)) :
    ∃ U ∈ Matrix.unitaryGroup κ ℂ,
      1 - Real.sqrt (Real.log 2 * ε / 2) ≤
        ‖inner ℂ ψ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ φ.ofLp))‖ ^ 2 := by
  obtain ⟨U, hU, hexp⟩ := generalized_uhlmann_exp hρ_pur hσ_pur hψ hφ hS
  refine ⟨U, hU, le_trans ?_ hexp⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg : 0 ≤ Real.log 2 * ε / 2 := by positivity
  have hbound := one_sub_le_exp_neg_two_sq (Real.sqrt_nonneg (Real.log 2 * ε / 2))
  have hsq : -2 * Real.sqrt (Real.log 2 * ε / 2) ^ 2 = -(Real.log 2 * ε) := by
    rw [Real.sq_sqrt harg]
    ring
  rwa [hsq] at hbound

end Lemma2

/-! ### Section 3.4: Nayak's QRAC Bound and Interactive Holevo Bound -/

section NayakAndHolevo

/-- Symmetry of classical mutual information under swapping the two coordinates of a joint PMF. -/
private theorem mutualInfo_map_swap {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    mutualInfo (joint.map Prod.swap) = mutualInfo joint := by
  have h1 : joint.map Prod.swap = joint.map (fun z => (z.2, z.1)) := rfl
  have h2 : joint = joint.map (fun z => (z.1, z.2)) := (PMF.map_id joint).symm
  rw [h1, mutualInfo_map]
  conv_rhs => rw [h2, mutualInfo_map]
  have hswap : entropy (joint.map fun z => (z.2, z.1)) =
      entropy (joint.map fun z => (z.1, z.2)) := by
    exact entropy_map_eq_of_comp joint (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
  rw [hswap]
  ring

/-- Single-bit Fano lower bound on Holevo information for a uniform binary ensemble decoded
with average error `e`: `1 - H₂(e) ≤ χ(Unif Bool, σ)`. -/
private theorem one_sub_binEntropy_le_holevoInformation_bool
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Bool → Matrix ι ι ℂ} (hσ : ∀ b, IsDensityMatrix (σ b)) (M : POVM Bool ι) :
    let err : ℝ := (1 / 2 : ℝ) * ((1 - M.densityProb (σ false) false) +
      (1 - M.densityProb (σ true) true))
    1 - Real.binEntropy err / Real.log 2 ≤ holevoInformation (uniformOfFintype Bool) σ := by
  intro err
  let p := uniformOfFintype Bool
  let joint : PMF (Bool × Bool) := p.bind fun b => (M.measureDensity (σ b) (hσ b)).map (b, ·)
  have hhol := mutualInfo_measureDensity_le_holevoInformation p hσ M
  let joint' : PMF (Bool × Bool) := joint.map Prod.swap
  have hmi_eq : mutualInfo joint = entropy (joint'.map Prod.snd) - conditionalEntropy joint' := by
    rw [← mutualInfo_map_swap joint, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy]
  have hsnd : joint'.map Prod.snd = p := by
    dsimp only [joint', joint]
    rw [PMF.map_comp, PMF.map_bind]
    have hinner : ∀ b : Bool,
        ((M.measureDensity (σ b) (hσ b)).map (b, ·)).map (Prod.snd ∘ Prod.swap) = PMF.pure b := by
      intro b
      rw [PMF.map_comp]
      exact PMF.map_const _ b
    simp_rw [hinner]
    exact PMF.bind_pure p
  have hent_snd : entropy (joint'.map Prod.snd) = 1 := by
    rw [hsnd, entropy_bool]
    have hp : (p true).toReal = 2⁻¹ := by simp [p, uniformOfFintype_apply]
    rw [hp, Real.binEntropy_two_inv, div_self (ne_of_gt (Real.log_pos one_lt_two))]
  have hfano := conditionalEntropy_le_binEntropy_add_mul_logb joint' id
  have hcard : Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 := by
    norm_num [Real.logb_one]
  rw [hcard, mul_zero, add_zero] at hfano
  have herr_eq : (joint'.toOuterMeasure {z | id z.1 ≠ z.2}).toReal = err := by
    have houter : joint'.toOuterMeasure {z | id z.1 ≠ z.2} =
        joint' (true, false) + joint' (false, true) := by
      rw [PMF.toOuterMeasure_apply_fintype]
      simp [Fintype.sum_prod_type]
    have hj_tf : joint' (true, false) = joint (false, true) := by
      simp only [joint', PMF.map_apply]
      rw [tsum_eq_single (false, true)]
      · simp
      · intro z hz
        have hne : (true, false) ≠ Prod.swap z := fun h => hz (by
          cases z
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
          exact Prod.ext h.2.symm h.1.symm)
        simp [hne]
    have hj_ft : joint' (false, true) = joint (true, false) := by
      simp only [joint', PMF.map_apply]
      rw [tsum_eq_single (true, false)]
      · simp
      · intro z hz
        have hne : (false, true) ≠ Prod.swap z := fun h => hz (by
          cases z
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
          exact Prod.ext h.2.symm h.1.symm)
        simp [hne]
    have hj_eval : ∀ a b : Bool, (joint (a, b)).toReal = (1 / 2 : ℝ) * M.densityProb (σ a) b := by
      intro a b
      have hja : joint (a, b) = p a * M.measureDensity (σ a) (hσ a) b := by
        simp only [joint, PMF.bind_apply, PMF.map_apply]
        rw [tsum_eq_single a]
        · rw [tsum_eq_single b]
          · simp
          · intro c hc; simp [Ne.symm hc]
        · intro x hx
          rw [mul_eq_zero]
          right
          rw [tsum_fintype]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hne : (a, b) ≠ (x, y) := fun h => hx (congrArg Prod.fst h).symm
          simp [hne]
      rw [hja, ENNReal.toReal_mul, POVM.measureDensity_apply,
        ENNReal.toReal_ofReal (M.densityProb_nonneg (hσ a).posSemidef b)]
      simp [p, uniformOfFintype_apply]
    have hsum_f : M.densityProb (σ false) true = 1 - M.densityProb (σ false) false := by
      have h := M.sum_densityProb (σ false)
      rw [Fintype.sum_bool, (hσ false).trace_eq_one, Complex.one_re] at h
      linarith
    have hsum_t : M.densityProb (σ true) false = 1 - M.densityProb (σ true) true := by
      have h := M.sum_densityProb (σ true)
      rw [Fintype.sum_bool, (hσ true).trace_eq_one, Complex.one_re] at h
      linarith
    rw [houter, ENNReal.toReal_add (joint'.apply_ne_top _) (joint'.apply_ne_top _),
      hj_tf, hj_ft, hj_eval false true, hj_eval true false, hsum_f, hsum_t]
    dsimp only [err]
    ring
  rw [herr_eq] at hfano
  linarith

/-- Holevo information is invariant under reindexing the classical alphabet by an equivalence. -/
private theorem holevoInformation_equiv {X Y ι : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype ι] [DecidableEq ι]
    (e : X ≃ Y) (ρ : Y → Matrix ι ι ℂ) :
    holevoInformation (uniformOfFintype X) (ρ ∘ e) =
      holevoInformation (uniformOfFintype Y) ρ := by
  have hcard : Fintype.card X = Fintype.card Y := Fintype.card_congr e
  let c : ℝ := ((Fintype.card Y : ℝ≥0∞)⁻¹).toReal
  simp only [holevoInformation, uniformOfFintype_apply, hcard]
  congr 1
  · congr 1
    exact Equiv.sum_comp e (fun y => c • ρ y)
  · exact Equiv.sum_comp e (fun y => c * vonNeumannEntropy (ρ y))

/-- **Nayak's QRAC Holevo lower bound**: if an ensemble `ρ : (Fin n → Bool) → Matrix ι ι ℂ`
admits decoding POVMs `M : Fin n → POVM Bool ι` whose average recovery probability on every
coordinate `k : Fin n` over uniformly random `x : Fin n → Bool` is at least `1 - δ`
(`0 ≤ δ ≤ 1/2`), then the Holevo information satisfies
`(1 - H₂(δ)) · n ≤ χ(Unif {0,1}ⁿ, ρ)`. -/
theorem nayak_holevo_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) {ρ : (Fin n → Bool) → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (M : Fin n → POVM Bool ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hacc : ∀ k : Fin n,
      1 - δ ≤ (∑ x : Fin n → Bool, (M k).densityProb (ρ x) (x k)) / (2 ^ n : ℝ)) :
    (1 - Real.binEntropy δ / Real.log 2) * (n : ℝ) ≤
      holevoInformation (uniformOfFintype (Fin n → Bool)) ρ := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero]
    exact holevoInformation_nonneg _ hρ
  | succ n ih =>
    let e : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun x => (Fin.init x, x (Fin.last n))
        left_inv := fun ⟨u, b⟩ => by
          ext i
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun x => Fin.snoc_init_self x }
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let ρ' : (Fin n → Bool) → Matrix ι ι ℂ := fun u =>
      (1 / 2 : ℝ) • ρ (Fin.snoc u false) + (1 / 2 : ℝ) • ρ (Fin.snoc u true)
    have hρ' : ∀ u, IsDensityMatrix (ρ' u) := fun u => by
      refine ⟨((hρ (Fin.snoc u false)).posSemidef.smul (by norm_num)).add
        ((hρ (Fin.snoc u true)).posSemidef.smul (by norm_num)), ?_⟩
      simp only [ρ', Matrix.trace_add, Matrix.trace_smul, (hρ _).trace_eq_one,
        Complex.real_smul, mul_one]
      norm_num
    have hholevo_split :
        holevoInformation (uniformOfFintype (Fin (n + 1) → Bool)) ρ =
          holevoInformation (uniformOfFintype (Fin n → Bool)) ρ' +
            (∑ u : Fin n → Bool,
              holevoInformation (uniformOfFintype Bool) (fun b => ρ (Fin.snoc u b))) /
              (2 ^ n : ℝ) := by
      have hunif_n : ∀ u : Fin n → Bool,
          (uniformOfFintype (Fin n → Bool) u).toReal = (2 ^ n : ℝ)⁻¹ :=
        fun u => by simp [uniformOfFintype_apply, Fintype.card_bool]
      have hunif_n1 : ∀ x : Fin (n + 1) → Bool,
          (uniformOfFintype (Fin (n + 1) → Bool) x).toReal = (2 ^ (n + 1) : ℝ)⁻¹ :=
        fun x => by simp [uniformOfFintype_apply, Fintype.card_bool]
      have hunif_b : ∀ b : Bool, (uniformOfFintype Bool b).toReal = (1 / 2 : ℝ) :=
        fun b => by simp [uniformOfFintype_apply]
      have havg_eq :
          (∑ x : Fin (n + 1) → Bool, (2 ^ (n + 1) : ℝ)⁻¹ • ρ x) =
            ∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ • ρ' u := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_bool]
        simp only [ρ', e, Equiv.coe_fn_mk, smul_add, smul_smul, pow_succ, mul_inv_rev]
        have hhalf : (2 : ℝ)⁻¹ * (2 ^ n : ℝ)⁻¹ = (2 ^ n : ℝ)⁻¹ * (1 / 2 : ℝ) := by ring
        rw [hhalf, add_comm]
      have havg_u : ∀ u : Fin n → Bool,
          (∑ b : Bool, (1 / 2 : ℝ) • ρ (Fin.snoc u b)) = ρ' u := fun u => by
        rw [Fintype.sum_bool, add_comm]
      have hent_eq :
          (∑ x : Fin (n + 1) → Bool, (2 ^ (n + 1) : ℝ)⁻¹ * vonNeumannEntropy (ρ x)) =
            (∑ u : Fin n → Bool,
              ∑ b : Bool, (1 / 2 : ℝ) * vonNeumannEntropy (ρ (Fin.snoc u b))) / (2 ^ n : ℝ) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, div_eq_inv_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [e, Equiv.coe_fn_mk, pow_succ]
        ring
      simp only [holevoInformation, hunif_n, hunif_n1, hunif_b, havg_u, havg_eq]
      rw [Finset.sum_sub_distrib, sub_div, hent_eq]
      have hdiv_eq :
          (∑ u : Fin n → Bool, vonNeumannEntropy (ρ' u)) / (2 ^ n : ℝ) =
            ∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * vonNeumannEntropy (ρ' u) := by
        rw [div_eq_inv_mul, Finset.mul_sum]
      rw [hdiv_eq]
      ring
    -- Apply induction hypothesis to `ρ'` and `fun k => M k.castSucc`
    have hacc' : ∀ k : Fin n,
        1 - δ ≤ (∑ u : Fin n → Bool, (M k.castSucc).densityProb (ρ' u) (u k)) / (2 ^ n : ℝ) := by
      intro k
      have hk := hacc k.castSucc
      have hsum_eq :
          ∑ x : Fin (n + 1) → Bool, (M k.castSucc).densityProb (ρ x) (x k.castSucc) =
            2 * ∑ u : Fin n → Bool, (M k.castSucc).densityProb (ρ' u) (u k) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_bool]
        simp only [ρ', e, Equiv.coe_fn_mk, Fin.snoc_castSucc, POVM.densityProb_add,
          POVM.densityProb_smul]
        ring
      rw [hsum_eq, pow_succ] at hk
      have hpow_pos : (0 : ℝ) < 2 ^ n := by positivity
      have hdiv_eq : (2 * ∑ u : Fin n → Bool, (M k.castSucc).densityProb (ρ' u) (u k)) /
          ((2 ^ n : ℝ) * 2) =
          (∑ u : Fin n → Bool, (M k.castSucc).densityProb (ρ' u) (u k)) / (2 ^ n : ℝ) := by
        field_simp [ne_of_gt hpow_pos]
      rwa [hdiv_eq] at hk
    have hih := ih hρ' (fun k => M k.castSucc) hacc'
    -- Bound the last-coordinate conditional Holevo information via Fano + concavity of binEntropy
    let err_u : (Fin n → Bool) → ℝ := fun u =>
      (1 / 2 : ℝ) * ((1 - (M (Fin.last n)).densityProb (ρ (Fin.snoc u false)) false) +
        (1 - (M (Fin.last n)).densityProb (ρ (Fin.snoc u true)) true))
    have hdp_le_one : ∀ (k : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool),
        (M k).densityProb (ρ x) b ≤ 1 := fun k x b => by
      have hsum := (M k).sum_densityProb (ρ x)
      rw [(hρ x).trace_eq_one, Complex.one_re, Fintype.sum_bool] at hsum
      have h0 := (M k).densityProb_nonneg (hρ x).posSemidef false
      have h1 := (M k).densityProb_nonneg (hρ x).posSemidef true
      cases b <;> linarith
    have herr_mem : ∀ u, err_u u ∈ Set.Icc (0 : ℝ) 1 := fun u => by
      have hf0 := (M (Fin.last n)).densityProb_nonneg (hρ (Fin.snoc u false)).posSemidef false
      have hf1 := hdp_le_one (Fin.last n) (Fin.snoc u false) false
      have ht0 := (M (Fin.last n)).densityProb_nonneg (hρ (Fin.snoc u true)).posSemidef true
      have ht1 := hdp_le_one (Fin.last n) (Fin.snoc u true) true
      exact ⟨by dsimp [err_u]; linarith, by dsimp [err_u]; linarith⟩
    have hfano_u : ∀ u : Fin n → Bool,
        1 - Real.binEntropy (err_u u) / Real.log 2 ≤
          holevoInformation (uniformOfFintype Bool) (fun b => ρ (Fin.snoc u b)) :=
      fun u => one_sub_binEntropy_le_holevoInformation_bool
        (fun b => hρ (Fin.snoc u b)) (M (Fin.last n))
    have havg_err_le : (∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * err_u u) ≤ δ := by
      have hlast := hacc (Fin.last n)
      have hsum_last :
          ∑ x : Fin (n + 1) → Bool, (M (Fin.last n)).densityProb (ρ x) (x (Fin.last n)) =
            ∑ u : Fin n → Bool,
              ((M (Fin.last n)).densityProb (ρ (Fin.snoc u false)) false +
                (M (Fin.last n)).densityProb (ρ (Fin.snoc u true)) true) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_bool]
        simp only [e, Equiv.coe_fn_mk, Fin.snoc_last]
        ring
      have hcard_u : (∑ _u : Fin n → Bool, (1 : ℝ)) = 2 ^ n := by
        simp [Fintype.card_bool]
      have heq : ∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * err_u u =
          1 - (∑ x : Fin (n + 1) → Bool,
            (M (Fin.last n)).densityProb (ρ x) (x (Fin.last n))) / (2 ^ (n + 1) : ℝ) := by
        rw [hsum_last, pow_succ, ← Finset.mul_sum]
        have hsum_err : ∑ u : Fin n → Bool, err_u u =
            (2 ^ n : ℝ) - (1 / 2 : ℝ) * ∑ u : Fin n → Bool,
              ((M (Fin.last n)).densityProb (ρ (Fin.snoc u false)) false +
                (M (Fin.last n)).densityProb (ρ (Fin.snoc u true)) true) := by
          have h1 : ∀ u, err_u u = 1 - (1 / 2 : ℝ) *
              ((M (Fin.last n)).densityProb (ρ (Fin.snoc u false)) false +
                (M (Fin.last n)).densityProb (ρ (Fin.snoc u true)) true) := fun u => by
            dsimp [err_u]; ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard_u]
        rw [hsum_err]
        have hpow : (2 ^ n : ℝ) ≠ 0 := by positivity
        field_simp [hpow]
      rw [heq]
      linarith
    have havg_err_nn : 0 ≤ ∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * err_u u :=
      Finset.sum_nonneg fun u _ => mul_nonneg (by positivity) (herr_mem u).1
    have hjensen :
        (∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * Real.binEntropy (err_u u)) ≤
          Real.binEntropy (∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * err_u u) := by
      have hw_sum : ∑ _u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ = (1 : ℝ) := by
        simp [Fintype.card_bool]
      exact Real.strictConcave_binEntropy.concaveOn.le_map_sum
        (fun _ _ => by positivity) hw_sum (fun u _ => herr_mem u)
    have hδhalf' : δ ≤ (2 : ℝ)⁻¹ := by linarith
    have hmono :
        Real.binEntropy (∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * err_u u) ≤ Real.binEntropy δ := by
      exact Real.binEntropy_strictMonoOn.monotoneOn
        ⟨havg_err_nn, le_trans havg_err_le hδhalf'⟩ ⟨hδ0, hδhalf'⟩ havg_err_le
    have hlast_lb :
        1 - Real.binEntropy δ / Real.log 2 ≤
          (∑ u : Fin n → Bool,
            holevoInformation (uniformOfFintype Bool) (fun b => ρ (Fin.snoc u b))) /
            (2 ^ n : ℝ) := by
      have h1 : (∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * (1 - Real.binEntropy (err_u u) / Real.log 2)) ≤
          (∑ u : Fin n → Bool,
            holevoInformation (uniformOfFintype Bool) (fun b => ρ (Fin.snoc u b))) /
            (2 ^ n : ℝ) := by
        rw [div_eq_inv_mul, Finset.mul_sum]
        exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hfano_u u) (by positivity)
      have h2 : ∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * (1 - Real.binEntropy (err_u u) / Real.log 2) =
          1 - (∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * Real.binEntropy (err_u u)) / Real.log 2 := by
        have hw_sum : ∑ _u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ = (1 : ℝ) := by
          simp [Fintype.card_bool]
        have hstep : ∀ u : Fin n → Bool,
            (2 ^ n : ℝ)⁻¹ * (1 - Real.binEntropy (err_u u) / Real.log 2) =
              (2 ^ n : ℝ)⁻¹ -
                ((2 ^ n : ℝ)⁻¹ * Real.binEntropy (err_u u)) / Real.log 2 := fun u => by
          ring
        simp_rw [hstep, Finset.sum_sub_distrib, hw_sum, ← Finset.sum_div]
      have h3 : (∑ u : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * Real.binEntropy (err_u u)) / Real.log 2 ≤
          Real.binEntropy δ / Real.log 2 :=
        div_le_div_of_nonneg_right (le_trans hjensen hmono) (le_of_lt hlog2)
      linarith
    rw [hholevo_split, Nat.cast_succ]
    linarith

/-- **Nayak's QRAC qubit lower bound**: any quantum encoding of `n` bits into Hilbert space
`ℂ^ι` with per-coordinate average decoding error at most `δ ≤ 1/2` satisfies
`(1 - H₂(δ)) · n ≤ log₂ |ι|`. -/
theorem nayak_qrac_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) {ρ : (Fin n → Bool) → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (M : Fin n → POVM Bool ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hacc : ∀ k : Fin n,
      1 - δ ≤ (∑ x : Fin n → Bool, (M k).densityProb (ρ x) (x k)) / (2 ^ n : ℝ)) :
    (1 - Real.binEntropy δ / Real.log 2) * (n : ℝ) ≤ Real.logb 2 (Fintype.card ι) :=
  le_trans (nayak_holevo_lower_bound n hρ M hδ0 hδhalf hacc)
    (holevoInformation_le_logb_card _ hρ)

/-- Adding an auxiliary register `γ` increases the Holevo information of an ensemble on `β × γ`
by at most `2 log₂ |γ|` (by subadditivity and the Araki–Lieb triangle inequality). -/
theorem holevoInformation_prod_le_left_add_two_logb {Ω β γ : Type*}
    [Fintype Ω] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (p : PMF Ω) {σ : Ω → Matrix (β × γ) (β × γ) ℂ} (hσ : ∀ ω, IsDensityMatrix (σ ω)) :
    holevoInformation p σ ≤
      holevoInformation p (fun ω => partialTraceRight (σ ω)) +
        2 * Real.logb 2 (Fintype.card γ) := by
  have hsum_p : (∑ ω : Ω, (p ω).toReal) = 1 := by
    have htsum := p.tsum_coe
    rw [tsum_fintype] at htsum
    have h1 := congrArg ENNReal.toReal htsum
    rw [ENNReal.toReal_sum (fun ω _ => p.apply_ne_top ω), ENNReal.toReal_one] at h1
    exact h1
  classical
  have havg_dm : IsDensityMatrix (∑ ω : Ω, (p ω).toReal • σ ω) := by
    simpa [partialTraceRight_classicalQuantumState] using
      (isDensityMatrix_classicalQuantumState p hσ).partialTraceRight
  have hptR_avg : partialTraceRight (∑ ω : Ω, (p ω).toReal • σ ω) =
      ∑ ω : Ω, (p ω).toReal • partialTraceRight (σ ω) := by
    ext a b
    simp only [partialTraceRight_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  have hsub : vonNeumannEntropy (∑ ω : Ω, (p ω).toReal • σ ω) ≤
      vonNeumannEntropy (∑ ω : Ω, (p ω).toReal • partialTraceRight (σ ω)) +
        Real.logb 2 (Fintype.card γ) := by
    have h1 := vonNeumannEntropy_subadditivity havg_dm
    have h2 := vonNeumannEntropy_le_logb_card havg_dm.partialTraceLeft
    rw [hptR_avg] at h1
    linarith
  have haraki : ∀ ω : Ω,
      vonNeumannEntropy (partialTraceRight (σ ω)) - Real.logb 2 (Fintype.card γ) ≤
        vonNeumannEntropy (σ ω) := fun ω => by
    let V : Matrix (γ × β) (β × γ) ℂ :=
      Matrix.of fun p q => if p = (q.2, q.1) then (1 : ℂ) else 0
    have hV : Vᴴ * V = 1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type, V]
      rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single a₁]
        · by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
            simp [h1, h2, Ne.symm]
        · intro x _ hx
          have : (b₁, x) ≠ (b₁, a₁) := fun h => hx (congrArg Prod.snd h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy
        refine Finset.sum_eq_zero fun x _ => ?_
        have : (y, x) ≠ (b₁, a₁) := fun h => hy (congrArg Prod.fst h)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let τ : Matrix (γ × β) (γ × β) ℂ := V * σ ω * Vᴴ
    have hτ_dm : IsDensityMatrix τ :=
      ⟨(hσ ω).posSemidef.mul_mul_conjTranspose_same V, by
        dsimp only [τ]
        rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, (hσ ω).trace_eq_one]⟩
    have hτ_ent : vonNeumannEntropy τ = vonNeumannEntropy (σ ω) :=
      vonNeumannEntropy_conj_isometry hV (hσ ω).posSemidef.isHermitian
    have hτ_ptL : partialTraceLeft τ = partialTraceRight (σ ω) := by
      ext b₁ b₂
      simp only [partialTraceLeft_apply, partialTraceRight_apply, τ, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, V, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single b₁]
          · rw [Finset.sum_eq_single c]
            · simp
            · intro x _ hx; simp [Ne.symm hx]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro y _ hy; refine Finset.sum_eq_zero fun x _ => ?_; simp [Ne.symm hy]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; refine Finset.sum_eq_zero fun x _ => ?_; simp [Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hτ_ptR : partialTraceRight τ = partialTraceLeft (σ ω) := by
      ext c₁ c₂
      simp only [partialTraceLeft_apply, partialTraceRight_apply, τ, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, V, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c₂]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single c₁]
            · simp
            · intro x _ hx; simp [Ne.symm hx]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro y _ hy; refine Finset.sum_eq_zero fun x _ => ?_; simp [Ne.symm hy]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; refine Finset.sum_eq_zero fun x _ => ?_; simp [Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hal := vonNeumannEntropy_arakiLieb hτ_dm
    have hle := vonNeumannEntropy_le_logb_card (hσ ω).partialTraceLeft
    rw [hτ_ent, hτ_ptL, hτ_ptR] at hal
    linarith
  have hsum_araki :
      (∑ ω : Ω, (p ω).toReal * vonNeumannEntropy (partialTraceRight (σ ω))) -
          Real.logb 2 (Fintype.card γ) ≤
        ∑ ω : Ω, (p ω).toReal * vonNeumannEntropy (σ ω) := by
    have h1 : ∑ ω : Ω, (p ω).toReal *
          (vonNeumannEntropy (partialTraceRight (σ ω)) - Real.logb 2 (Fintype.card γ)) ≤
        ∑ ω : Ω, (p ω).toReal * vonNeumannEntropy (σ ω) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (haraki ω) ENNReal.toReal_nonneg
    have h2 : ∑ ω : Ω, (p ω).toReal *
          (vonNeumannEntropy (partialTraceRight (σ ω)) - Real.logb 2 (Fintype.card γ)) =
        (∑ ω : Ω, (p ω).toReal * vonNeumannEntropy (partialTraceRight (σ ω))) -
          Real.logb 2 (Fintype.card γ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_p, one_mul]
    linarith
  simp only [holevoInformation]
  linarith

/-- A constant ensemble has zero Holevo information. -/
private theorem holevoInformation_const {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : PMF Ω) (σ : Matrix ι ι ℂ) :
    holevoInformation p (fun _ => σ) = 0 := by
  have hsum_p : (∑ ω : Ω, (p ω).toReal) = 1 := by
    have htsum := p.tsum_coe
    rw [tsum_fintype] at htsum
    have h1 := congrArg ENNReal.toReal htsum
    rw [ENNReal.toReal_sum (fun ω _ => p.apply_ne_top ω), ENNReal.toReal_one] at h1
    exact h1
  simp only [holevoInformation, ← Finset.sum_smul, ← Finset.sum_mul, hsum_p, one_smul, one_mul,
    sub_self]

/-- **Interactive Holevo bound for `SingleServerQPIR`**: starting from a product initial state
`ρ_A(x) ⊗ σ_B` (no pre-shared entanglement between Server and Client, with `σ_B` independent
of `x`), the Holevo information accessible in Client's final register `B_k` is at most
`2 · ∑ r, log₂ |X_r| ≤ 2 · P.totalCommQubits`. -/
theorem holevoInformation_singleServerQPIR_le (P : SingleServerQPIR)
    {Ω : Type*} [Fintype Ω] (p : PMF Ω)
    (ρA : Ω → Matrix (P.A 0) (P.A 0) ℂ)
    (hρA : let _ := P.instFintypeA; let _ := P.instDecEqA; ∀ ω, IsDensityMatrix (ρA ω))
    (σB : Matrix (P.B 0) (P.B 0) ℂ)
    (hσB : let _ := P.instFintypeB; let _ := P.instDecEqB; IsDensityMatrix σB) :
    let _ := P.instFintypeA; let _ := P.instDecEqA
    let _ := P.instFintypeB; let _ := P.instDecEqB
    let _ := P.instFintypeX; let _ := P.instDecEqX
    let _ := P.instFintypeY; let _ := P.instDecEqY
    holevoInformation p (fun ω =>
      partialTraceRight (partialTraceLeft (P.finalState Unit
        (ρA ω ⊗ₖ (σB ⊗ₖ (1 : Matrix Unit Unit ℂ)))))) ≤
      2 * (P.totalCommQubits : ℝ) := by
  intro _ _ _ _ _ _ _ _
  let _ := P.instFintypeA; let _ := P.instDecEqA
  let _ := P.instFintypeB; let _ := P.instDecEqB
  let _ := P.instFintypeX; let _ := P.instDecEqX
  let _ := P.instFintypeY; let _ := P.instDecEqY
  let init (ω : Ω) : Matrix (P.A 0 × (P.B 0 × Unit)) (P.A 0 × (P.B 0 × Unit)) ℂ :=
    ρA ω ⊗ₖ (σB ⊗ₖ (1 : Matrix Unit Unit ℂ))
  have hinit_dm : ∀ ω, IsDensityMatrix (init ω) := fun ω =>
    QuantumChannel.isDensityMatrix_kronecker (hρA ω)
      (QuantumChannel.isDensityMatrix_kronecker hσB ⟨Matrix.PosSemidef.one, by simp⟩)
  let clientStep (t : Fin (P.rounds + 1)) (ω : Ω) : Matrix (P.B t) (P.B t) ℂ :=
    partialTraceRight (partialTraceLeft (P.evenStepState Unit (init ω) t))
  have hind : ∀ k : ℕ, (hk : k ≤ P.rounds) →
      holevoInformation p (clientStep ⟨k, Nat.lt_succ_of_le hk⟩) ≤
        2 * ∑ r : Fin P.rounds,
          if r.val < k then Real.logb 2 (Fintype.card (P.X r)) else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      have hconst : ∀ ω, clientStep ⟨0, Nat.zero_lt_succ P.rounds⟩ ω = σB := fun ω => by
        change partialTraceRight (partialTraceLeft (P.evenStepState Unit (init ω) 0)) = σB
        rw [SingleServerQPIR.evenStepState_zero, QuantumChannel.apply_ofEquiv]
        ext b₁ b₂
        simp only [partialTraceRight_apply, partialTraceLeft_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, SingleServerQPIR.initEquiv_symm_apply, Fintype.sum_prod_type,
          Fintype.sum_unique, init, Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte,
          mul_one]
        have hy : ∀ y : P.Y 0, y = P.Y_zero_equiv.symm () := fun y =>
          P.Y_zero_equiv.injective (Subsingleton.elim _ _)
        have hsum_y : ∀ a : P.A 0,
            (∑ _y : P.Y 0, ρA ω a a * σB b₁ b₂) = ρA ω a a * σB b₁ b₂ := fun a => by
          rw [Finset.sum_eq_single (P.Y_zero_equiv.symm ())]
          · intro y _ hne; exact (hne (hy y)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hsum_y, ← Finset.sum_mul]
        have htr : (∑ a : P.A 0, ρA ω a a) = 1 := (hρA ω).trace_eq_one
        rw [htr, one_mul]
      have hfun : clientStep ⟨0, Nat.zero_lt_succ P.rounds⟩ = fun _ => σB := funext hconst
      rw [hfun]
      exact le_of_eq (holevoInformation_const p σB)
    | succ k ihk =>
      intro hk
      let r : Fin P.rounds := ⟨k, hk⟩
      have hstep_eq : ∀ ω,
          P.evenStepState Unit (init ω) r.succ =
            (P.roundChannel Unit r).apply (P.evenStepState Unit (init ω) r.castSucc) :=
        fun ω => SingleServerQPIR.evenStepState_succ P Unit (init ω) r
      let afterServer (ω : Ω) :=
        ((P.serverOp r).tensorId (P.B r.castSucc × Unit)).apply
          (P.evenStepState Unit (init ω) r.castSucc)
      let beforeClient (ω : Ω) :=
        (QuantumChannel.ofEquiv (P.swapToClient r Unit)).apply (afterServer ω)
      let clientInput (ω : Ω) : Matrix (P.B r.castSucc × P.X r) (P.B r.castSucc × P.X r) ℂ :=
        partialTraceRight (beforeClient ω)
      have hafter_dm : ∀ ω, IsDensityMatrix (afterServer ω) := fun ω =>
        QuantumChannel.isDensityMatrix_apply _ (P.isDensityMatrix_evenStepState _ (hinit_dm ω) _)
      have hbefore_dm : ∀ ω, IsDensityMatrix (beforeClient ω) := fun ω =>
        QuantumChannel.isDensityMatrix_apply _ (hafter_dm ω)
      have hci_dm : ∀ ω, IsDensityMatrix (clientInput ω) := fun ω =>
        (hbefore_dm ω).partialTraceRight
      have hptR_ci : ∀ ω, partialTraceRight (clientInput ω) = clientStep r.castSucc ω := fun ω => by
        have h1 : partialTraceRight (clientInput ω) =
            partialTraceRight (partialTraceLeft (afterServer ω)) := by
          ext b₁ b₂
          simp only [clientInput, beforeClient, QuantumChannel.apply_ofEquiv,
            partialTraceRight_apply, partialTraceLeft_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, SingleServerQPIR.swapToClient_symm_apply,
            Fintype.sum_prod_type, Fintype.sum_unique]
          exact Finset.sum_comm
        rw [h1, QuantumChannel.partialTraceLeft_apply_tensorId]
      let stepCh : QuantumChannel (P.B r.castSucc × P.X r) (P.B r.succ) :=
        (QuantumChannel.partialTraceRightChannel (P.B r.succ) (P.Y r.succ)).comp (P.clientOp r)
      have hclient_next : ∀ ω, clientStep r.succ ω = stepCh.apply (clientInput ω) := fun ω => by
        dsimp only [clientStep, stepCh]
        rw [hstep_eq ω, SingleServerQPIR.roundChannel_apply, QuantumChannel.apply_comp,
          QuantumChannel.apply_partialTraceRightChannel]
        change partialTraceRight (partialTraceLeft
            ((QuantumChannel.ofEquiv (P.swapToServer r Unit)).apply
              (((P.clientOp r).tensorId (P.A r.succ × Unit)).apply (beforeClient ω)))) =
          partialTraceRight ((P.clientOp r).apply (partialTraceRight (beforeClient ω)))
        have hswap_pt : ∀ τ : Matrix ((P.B r.succ × P.Y r.succ) × (P.A r.succ × Unit))
            ((P.B r.succ × P.Y r.succ) × (P.A r.succ × Unit)) ℂ,
            partialTraceRight (partialTraceLeft
                ((QuantumChannel.ofEquiv (P.swapToServer r Unit)).apply τ)) =
              partialTraceRight (partialTraceRight τ) := fun τ => by
          ext b₁ b₂
          simp only [QuantumChannel.apply_ofEquiv, partialTraceRight_apply,
            partialTraceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            SingleServerQPIR.swapToServer_symm_apply, Fintype.sum_prod_type, Fintype.sum_unique]
          exact Finset.sum_comm
        rw [hswap_pt, QuantumChannel.partialTraceRight_apply_tensorId]
      have hdp_client :
          holevoInformation p (clientStep r.succ) ≤ holevoInformation p clientInput := by
        have hfun : clientStep r.succ = fun ω => stepCh.apply (clientInput ω) := funext hclient_next
        rw [hfun]
        exact stepCh.holevoInformation_apply_le p hci_dm
      have hadd := holevoInformation_prod_le_left_add_two_logb p hci_dm
      have hptR_fun : (fun ω => partialTraceRight (clientInput ω)) = clientStep r.castSucc :=
        funext hptR_ci
      rw [hptR_fun] at hadd
      have hprev : holevoInformation p (clientStep r.castSucc) ≤
          2 * ∑ s : Fin P.rounds,
            if s.val < k then Real.logb 2 (Fintype.card (P.X s)) else 0 :=
        ihk (Nat.le_of_lt hk)
      have hsum_succ :
          (∑ s : Fin P.rounds,
              if s.val < k + 1 then Real.logb 2 (Fintype.card (P.X s)) else 0) =
            (∑ s : Fin P.rounds,
              if s.val < k then Real.logb 2 (Fintype.card (P.X s)) else 0) +
              Real.logb 2 (Fintype.card (P.X r)) := by
        have hsplit : ∀ s : Fin P.rounds,
            (if s.val < k + 1 then Real.logb 2 (Fintype.card (P.X s)) else 0) =
              (if s.val < k then Real.logb 2 (Fintype.card (P.X s)) else 0) +
                (if s = r then Real.logb 2 (Fintype.card (P.X s)) else 0) := fun s => by
          by_cases hsr : s = r
          · subst hsr
            simp [r]
          · have hne : s.val ≠ k := fun h => hsr (Fin.ext h)
            have hlt : s.val < k + 1 ↔ s.val < k := by omega
            simp [hsr, hlt]
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hs; simp [hs]
        · intro h; exact (h (Finset.mem_univ _)).elim
      change holevoInformation p (clientStep r.succ) ≤ _
      rw [hsum_succ]
      linarith
  have hfun_final :
      (fun ω => partialTraceRight (partialTraceLeft (P.finalState Unit (init ω)))) =
        clientStep (Fin.last P.rounds) := funext fun ω =>
    SingleServerQPIR.partialTraceRight_partialTraceLeft_finalState P Unit (init ω)
  rw [hfun_final]
  have hlast : holevoInformation p (clientStep (Fin.last P.rounds)) ≤
      2 * ∑ r : Fin P.rounds,
        if r.val < P.rounds then Real.logb 2 (Fintype.card (P.X r)) else 0 :=
    hind P.rounds le_rfl
  have hall : (∑ r : Fin P.rounds,
      if r.val < P.rounds then Real.logb 2 (Fintype.card (P.X r)) else 0) =
      ∑ r : Fin P.rounds, Real.logb 2 (Fintype.card (P.X r)) :=
    Finset.sum_congr rfl fun r _ => by simp [r.isLt]
  rw [hall] at hlast
  have hsum_le := P.sum_logb_card_X_le_totalCommQubits
  linarith

end NayakAndHolevo

end Papers.arxiv_2504_04041

end
