module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Mark Schmidt, Christos
   Thrampoulidis, "Implicit Bias of Spectral Descent and Muon on Multiclass Separable Data",
   arXiv:2502.04664 (v1), https://arxiv.org/abs/2502.04664v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04664.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Losses, Proxy Functions, Optimization Algorithms, and Standing Assumptions

Defines for `arXiv:2502.04664v1`:
1. Multiclass cross-entropy (CE) probabilities, loss `ceLoss`, gradient `ceGrad`, proxy
   `ceProxy`, per-class proxies `ceProxyClass` and `ceWrongClass`, directional derivatives,
   and convexity.
2. Multiclass exponential loss (`expLoss`, `expGrad`, `expProxy`) and PairLogLoss (`pllLoss`,
   `pllGrad`, `pllProxy`), together with their directional derivatives and convexity.
3. Standing assumptions (`EachClassNonempty`, `AssSep`, `AssDataBound`, `AssLR1`, literal
   `AssLR2Lit`, repaired `AssLR2`, `AssAdamInit`) and `AssSep ↔ 0 < maxMargin`.
4. NSD, NMD, and Adam update relations (`IsSteepestStep`, `IsNSDTraj`, `IsNMDTraj`,
   `AdamTraj`), equivalence with `Optimization.IsLinearMinOracle`, and canonical realizations
   (`signGDStep`, `ngdStep`, `spectralGDStep`, `signumStep`, `nmdGDStep`, `muonStep`).
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2502_04664

/-! ### 1. Cross-Entropy Loss, Gradient, and Proxy Functions -/

section CrossEntropy

variable {n k d : ℕ}

/-- Softmax class probability `s_{ic} = S_c(W h_i)` for sample `i` and class `c`. -/
def ceProb (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) : ℝ :=
  (Finset.univ : Finset (Fin k)).softmax (logit data W i) c

/-- Definitional expansion of `ceProb`. -/
theorem ceProb_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) :
    ceProb data W i c = (Finset.univ : Finset (Fin k)).softmax (logit data W i) c := (rfl)

/-- Positivity of `ceProb` (note `Fin k` is inhabited whenever `i : Fin n` exists). -/
theorem ceProb_pos (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) : 0 < ceProb data W i c :=
  Finset.softmax_pos (Finset.univ_nonempty_iff.mpr ⟨c⟩) _ c

/-- Nonnegativity of `ceProb`. -/
theorem ceProb_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) : 0 ≤ ceProb data W i c :=
  (ceProb_pos data W i c).le

/-- Upper bound `ceProb data W i c ≤ 1`. -/
theorem ceProb_le_one (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) : ceProb data W i c ≤ 1 :=
  Finset.softmax_le_one _ (Finset.mem_univ c)

/-- Sum of `ceProb` over all classes equals `1` when `0 < k`. -/
theorem sum_ceProb [NeZero k] (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) : ∑ c : Fin k, ceProb data W i c = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

/-- Complementary probability identity `1 - s_{i, y_i} = ∑ c ≠ y_i, s_{ic}`. -/
theorem one_sub_ceProb_eq_sum (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) :
    1 - ceProb data W i (data.y i) =
      ∑ c ∈ Finset.univ.filter (· ≠ data.y i), ceProb data W i c := by
  classical
  have _ : Nonempty (Fin k) := ⟨data.y i⟩
  have hsum : ∑ c : Fin k, ceProb data W i c = 1 :=
    Finset.sum_softmax Finset.univ_nonempty _
  have hsplit : ∑ c : Fin k, ceProb data W i c =
      ceProb data W i (data.y i) +
        ∑ c ∈ Finset.univ.erase (data.y i), ceProb data W i c :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (data.y i))).symm
  have hfilt : Finset.univ.filter (· ≠ data.y i) = Finset.univ.erase (data.y i) := by
    ext c; simp [Finset.mem_erase]
  rw [hfilt]
  linarith

/-- Multiclass cross-entropy objective
`L(W) = -(1 / n) ∑_{i ∈ [n]} log S_{y_i}(W h_i)` (with `L(W) = 0` when `n = 0`). -/
def ceLoss (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  -(1 / (n : ℝ)) * ∑ i : Fin n, Real.log (ceProb data W i (data.y i))

/-- Definitional expansion of `ceLoss`. -/
theorem ceLoss_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    ceLoss data W = -(1 / (n : ℝ)) * ∑ i : Fin n, Real.log (ceProb data W i (data.y i)) :=
  (rfl)

/-- Margin-difference form of `ceLoss`:
`L(W) = (1 / n) ∑_i log (1 + ∑_{c ≠ y_i} exp (-logitDiff data W i c))`. -/
theorem ceLoss_eq_log_one_add_sum_exp (data : Dataset n k d)
    (W : Matrix (Fin k) (Fin d) ℝ) :
    ceLoss data W =
      (1 / (n : ℝ)) *
        ∑ i : Fin n,
          Real.log (1 + ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
            Real.exp (-logitDiff data W i c)) := by
  classical
  rw [ceLoss_def, neg_mul, ← mul_neg, mul_eq_mul_left_iff]
  left
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have _ : Nonempty (Fin k) := ⟨data.y i⟩
  have hden : ∑ c : Fin k, Real.exp (logit data W i c) =
      Real.exp (logit data W i (data.y i)) *
        (1 + ∑ c ∈ Finset.univ.filter (· ≠ data.y i), Real.exp (-logitDiff data W i c)) := by
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin k))
      (fun c ↦ Real.exp (logit data W i c)) (Finset.mem_univ (data.y i))).symm
    have hfilt : Finset.univ.filter (· ≠ data.y i) = Finset.univ.erase (data.y i) := by
      ext c; simp [Finset.mem_erase]
    rw [hsplit, hfilt, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Real.exp_add, logitDiff_def, logit_apply, logit_apply]
    ring_nf
  have hs : ceProb data W i (data.y i) =
      (1 + ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data W i c))⁻¹ := by
    rw [ceProb_def, Finset.softmax_apply, hden, div_mul_eq_div_div,
      div_self (Real.exp_ne_zero _), one_div]
  rw [hs, Real.log_inv, neg_neg]

/-- Nonnegativity of `ceLoss`. -/
theorem ceLoss_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    0 ≤ ceLoss data W := by
  rw [ceLoss_eq_log_one_add_sum_exp]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg ?_)
  linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ.filter (· ≠ data.y i)) ↦
    Real.exp_nonneg (-logitDiff data W i c)]

/-- Gradient matrix of the CE loss:
`∇L(W) = -(1 / n) ∑_{i ∈ [n]} (e_{y_i} - s_i) h_i^T`. -/
def ceGrad (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin k) (Fin d) ℝ :=
  -(1 / (n : ℝ)) •
    ∑ i : Fin n, Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) (data.h i)

/-- Definitional expansion of `ceGrad`. -/
theorem ceGrad_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    ceGrad data W =
      -(1 / (n : ℝ)) • ∑ i : Fin n,
        Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) (data.h i) := (rfl)

/-- Entrywise coordinate formula for `ceGrad`. -/
theorem ceGrad_apply (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) (j : Fin d) :
    ceGrad data W c j =
      -(1 / (n : ℝ)) *
        ∑ i : Fin n, ((if data.y i = c then (1 : ℝ) else 0) - ceProb data W i c) *
          data.h i j := by
  classical
  rw [ceGrad_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply, eq_comm]

/-- Column sums of `ceGrad` vanish (`1_k^T ∇L(W) = 0`). -/
theorem sum_cols_ceGrad_eq_zero (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (j : Fin d) : ∑ c : Fin k, ceGrad data W c j = 0 := by
  classical
  simp_rw [ceGrad_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : ∀ i : Fin n,
      ∑ c : Fin k, ((if data.y i = c then (1 : ℝ) else 0) - ceProb data W i c) *
        data.h i j = 0 := fun i ↦ by
    have _ : Nonempty (Fin k) := ⟨data.y i⟩
    have hsum_ce : ∑ c : Fin k, ceProb data W i c = 1 :=
      Finset.sum_softmax Finset.univ_nonempty (logit data W i)
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, hsum_ce, sub_self, zero_mul]
  simp [hzero]

private theorem frobeniusBilin_neg_ceGrad_dotProduct (data : Dataset n k d)
    (W A : Matrix (Fin k) (Fin d) ℝ) :
    Matrix.frobeniusBilin (Fin k) (Fin d) A (-ceGrad data W) =
      (1 / (n : ℝ)) *
        ∑ i : Fin n, (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) ⬝ᵥ (A *ᵥ data.h i) := by
  have hterm : ∀ (i : Fin n),
      Matrix.frobeniusBilin (Fin k) (Fin d) A
          (Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) (data.h i)) =
        (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) ⬝ᵥ (A *ᵥ data.h i) := fun i ↦ by
    rw [Matrix.frobeniusBilin_apply, dotProduct]
    simp_rw [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [ceGrad_def, neg_smul, neg_neg, map_smul, smul_eq_mul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Frobenius inner-product formula for `-ceGrad` (`eq:CE gradient inp`). -/
theorem frobeniusBilin_neg_ceGrad (data : Dataset n k d) (W A : Matrix (Fin k) (Fin d) ℝ) :
    Matrix.frobeniusBilin (Fin k) (Fin d) A (-ceGrad data W) =
      (1 / (n : ℝ)) *
        ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          ceProb data W i c * logitDiff data A i c := by
  rw [frobeniusBilin_neg_ceGrad_dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) ⬝ᵥ (A *ᵥ data.h i) =
      (1 - ceProb data W i (data.y i)) * (A *ᵥ data.h i) (data.y i) -
        ∑ c ∈ Finset.univ.erase (data.y i), ceProb data W i c * (A *ᵥ data.h i) c := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ (data.y i))]
    simp only [Pi.sub_apply, Pi.single_eq_same]
    have htail : ∑ c ∈ Finset.univ.erase (data.y i),
        ((Pi.single (data.y i) (1 : ℝ) : Fin k → ℝ) c - ceProb data W i c) *
          (A *ᵥ data.h i) c =
        - ∑ c ∈ Finset.univ.erase (data.y i), ceProb data W i c * (A *ᵥ data.h i) c := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hc), zero_sub, neg_mul]
    rw [htail, ← sub_eq_add_neg]
  have h1s := one_sub_ceProb_eq_sum data W i
  have hfilt : Finset.univ.filter (· ≠ data.y i) = Finset.univ.erase (data.y i) := by
    ext c; simp [Finset.mem_erase]
  rw [hfilt] at h1s ⊢
  rw [hsum, h1s, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [logitDiff_def, mul_sub]

/-- Directional derivative of `t ↦ ceLoss data (W + t • Δ)` along `Δ`. -/
theorem hasDerivAt_ceLoss_line (data : Dataset n k d) (W Δ : Matrix (Fin k) (Fin d) ℝ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ceLoss data (W + s • Δ))
      (Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W + t • Δ)) Δ) t := by
  have hline : ∀ (i : Fin n) (c : Fin k),
      HasDerivAt (fun s : ℝ ↦ logit data (W + s • Δ) i c) (logit data Δ i c) t := fun i c ↦ by
    have hlin : (fun s : ℝ ↦ logit data (W + s • Δ) i c) =
        fun s : ℝ ↦ logit data W i c + s * logit data Δ i c := by
      ext s; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hlin]
    simpa using ((hasDerivAt_id t).mul_const (logit data Δ i c)).const_add (logit data W i c)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s : ℝ ↦ -Real.log (ceProb data (W + s • Δ) i (data.y i)))
        (-((Pi.single (data.y i) (1 : ℝ) - ceProb data (W + t • Δ) i) ⬝ᵥ
          (Δ *ᵥ data.h i))) t := fun i _ ↦ by
    have _ : Nonempty (Fin k) := ⟨data.y i⟩
    have hlog : ∀ s : ℝ, -Real.log (ceProb data (W + s • Δ) i (data.y i)) =
        (Finset.univ : Finset (Fin k)).logSumExp (fun c ↦ logit data (W + s • Δ) i c) -
          logit data (W + s • Δ) i (data.y i) := fun s ↦ by
      rw [ceProb_def, Finset.log_softmax Finset.univ_nonempty]
      ring
    have heq : (fun s : ℝ ↦ -Real.log (ceProb data (W + s • Δ) i (data.y i))) =
        fun s : ℝ ↦ (Finset.univ : Finset (Fin k)).logSumExp
          (fun c ↦ logit data (W + s • Δ) i c) - logit data (W + s • Δ) i (data.y i) :=
      funext hlog
    rw [heq]
    have hder := (Finset.hasDerivAt_logSumExp_comp Finset.univ_nonempty
      fun c _ ↦ hline i c).sub (hline i (data.y i))
    have hval : (∑ c : Fin k,
          (Finset.univ : Finset (Fin k)).softmax (fun j ↦ logit data (W + t • Δ) i j) c *
            logit data Δ i c) - logit data Δ i (data.y i) =
        -((Pi.single (data.y i) (1 : ℝ) - ceProb data (W + t • Δ) i) ⬝ᵥ (Δ *ᵥ data.h i)) := by
      rw [dotProduct, logit_apply, ← Finset.sum_neg_distrib]
      have hsingle : (Δ *ᵥ data.h i) (data.y i) =
          ∑ c : Fin k, (Pi.single (data.y i) (1 : ℝ) : Fin k → ℝ) c * (Δ *ᵥ data.h i) c := by
        classical
        simp [Pi.single_apply, ite_mul]
      have hfun : (fun j ↦ logit data (W + t • Δ) i j) = logit data (W + t • Δ) i := rfl
      rw [hsingle, ← Finset.sum_sub_distrib, hfun]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [ceProb_def, logit_apply, Pi.sub_apply]
      ring
    rwa [hval] at hder
  have hsum := HasDerivAt.fun_sum hterm
  have hscaled := hsum.const_mul (1 / (n : ℝ))
  have hfn : (fun s : ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
        -Real.log (ceProb data (W + s • Δ) i (data.y i))) =
      fun s : ℝ ↦ ceLoss data (W + s • Δ) := by
    ext s; rw [ceLoss_def, Finset.sum_neg_distrib]; ring
  have hbil : (1 / (n : ℝ)) * ∑ i : Fin n,
        -((Pi.single (data.y i) (1 : ℝ) - ceProb data (W + t • Δ) i) ⬝ᵥ (Δ *ᵥ data.h i)) =
      Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W + t • Δ)) Δ := by
    rw [Matrix.frobeniusBilin_symm, ← neg_neg (ceGrad data (W + t • Δ)),
      map_neg, frobeniusBilin_neg_ceGrad_dotProduct, Finset.sum_neg_distrib, mul_neg]
  rw [hfn, hbil] at hscaled
  exact hscaled

/-- Convexity of `ceLoss data` on `Set.univ`. -/
theorem ceLoss_convex (data : Dataset n k d) : ConvexOn ℝ Set.univ (ceLoss data) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  rw [ceLoss_def, ceLoss_def, ceLoss_def, smul_eq_mul, smul_eq_mul]
  have hlog : ∀ i : Fin n,
      -Real.log (ceProb data (a • W₁ + b • W₂) i (data.y i)) ≤
        a * (-Real.log (ceProb data W₁ i (data.y i))) +
          b * (-Real.log (ceProb data W₂ i (data.y i))) := fun i ↦ by
    have _ : Nonempty (Fin k) := ⟨data.y i⟩
    have hlse :
        (Finset.univ : Finset (Fin k)).logSumExp (logit data (a • W₁ + b • W₂) i) ≤
          a * (Finset.univ : Finset (Fin k)).logSumExp (logit data W₁ i) +
            b * (Finset.univ : Finset (Fin k)).logSumExp (logit data W₂ i) := by
      have hconv := (Finset.convexOn_univ_logSumExp (s := (Finset.univ : Finset (Fin k)))
        Finset.univ_nonempty).2 (Set.mem_univ (logit data W₁ i))
        (Set.mem_univ (logit data W₂ i)) ha hb hab
      have hlin : a • logit data W₁ i + b • logit data W₂ i =
          logit data (a • W₁ + b • W₂) i := by
        ext c
        simp [Matrix.add_mulVec, Matrix.smul_mulVec]
      rwa [hlin, smul_eq_mul, smul_eq_mul] at hconv
    have hpt : logit data (a • W₁ + b • W₂) i (data.y i) =
        a * logit data W₁ i (data.y i) + b * logit data W₂ i (data.y i) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [ceProb_def, ceProb_def, ceProb_def, Finset.log_softmax Finset.univ_nonempty,
      Finset.log_softmax Finset.univ_nonempty, Finset.log_softmax Finset.univ_nonempty]
    linarith
  calc -(1 / (n : ℝ)) * ∑ i : Fin n, Real.log (ceProb data (a • W₁ + b • W₂) i (data.y i))
      = (1 / (n : ℝ)) * ∑ i : Fin n, -Real.log (ceProb data (a • W₁ + b • W₂) i (data.y i)) := by
          rw [Finset.sum_neg_distrib]; ring
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
          (a * (-Real.log (ceProb data W₁ i (data.y i))) +
            b * (-Real.log (ceProb data W₂ i (data.y i)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlog i) (by positivity)
    _ = a * (-(1 / (n : ℝ)) * ∑ i : Fin n, Real.log (ceProb data W₁ i (data.y i))) +
          b * (-(1 / (n : ℝ)) * ∑ i : Fin n, Real.log (ceProb data W₂ i (data.y i))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp_rw [Finset.sum_neg_distrib]
        ring

/-- Cross-entropy proxy function `G(W) = (1 / n) ∑_{i ∈ [n]} (1 - s_{i, y_i})`. -/
def ceProxy (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (1 - ceProb data W i (data.y i))

/-- Definitional expansion of `ceProxy`. -/
theorem ceProxy_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    ceProxy data W = (1 / (n : ℝ)) * ∑ i : Fin n, (1 - ceProb data W i (data.y i)) := (rfl)

/-- Nonnegativity of `ceProxy`. -/
theorem ceProxy_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    0 ≤ ceProxy data W :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (ceProb_le_one data W i _))

/-- Upper bound `ceProxy data W ≤ 1`. -/
theorem ceProxy_le_one (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    ceProxy data W ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [ceProxy_def]
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : ∑ i : Fin n, (1 - ceProb data W i (data.y i)) ≤ n := by
      calc ∑ i : Fin n, (1 - ceProb data W i (data.y i))
          ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            linarith [ceProb_nonneg data W i (data.y i)]
        _ = n := by simp
    rw [ceProxy_def, one_div, inv_mul_le_iff₀ hpos]
    linarith

/-- Positivity of `ceProxy` when `0 < n` and `2 ≤ k`. -/
theorem ceProxy_pos (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (hn : 0 < n) (hk : 2 ≤ k) : 0 < ceProxy data W := by
  have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let c₀ : Fin k := if data.y i₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hc₀ : c₀ ≠ data.y i₀ := by
    dsimp only [c₀]
    split_ifs with h
    · intro heq
      have hval : (1 : ℕ) = 0 := congrArg Fin.val (heq.trans h)
      omega
    · exact Ne.symm h
  have h1 : 0 < 1 - ceProb data W i₀ (data.y i₀) := by
    rw [one_sub_ceProb_eq_sum]
    exact Finset.sum_pos (fun c _ ↦ ceProb_pos data W i₀ c)
      ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩⟩
  have hle : 1 - ceProb data W i₀ (data.y i₀) ≤ ∑ i : Fin n, (1 - ceProb data W i (data.y i)) :=
    Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (ceProb_le_one data W i _))
      (Finset.mem_univ i₀)
  exact mul_pos (div_pos one_pos (Nat.cast_pos.mpr hn)) (lt_of_lt_of_le h1 hle)

/-- Per-class positive-label proxy `G_c(W) = (1 / n) ∑_{y_i = c} (1 - s_{i, y_i})`. -/
def ceProxyClass (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i ↦ data.y i = c),
    (1 - ceProb data W i (data.y i))

/-- Definitional expansion of `ceProxyClass`. -/
theorem ceProxyClass_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) :
    ceProxyClass data W c =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i ↦ data.y i = c),
        (1 - ceProb data W i (data.y i)) := (rfl)

/-- Per-class wrong-label proxy `Q_c(W) = (1 / n) ∑_{y_i ≠ c} s_{ic}`. -/
def ceWrongClass (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i ↦ data.y i ≠ c), ceProb data W i c

/-- Definitional expansion of `ceWrongClass`. -/
theorem ceWrongClass_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) :
    ceWrongClass data W c =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i ↦ data.y i ≠ c),
        ceProb data W i c := (rfl)

/-- Combined per-class proxy `T_c(W) = G_c(W) + Q_c(W)`. -/
def cePairClass (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) (c : Fin k) : ℝ :=
  ceProxyClass data W c + ceWrongClass data W c

/-- Definitional expansion of `cePairClass`. -/
theorem cePairClass_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) :
    cePairClass data W c = ceProxyClass data W c + ceWrongClass data W c := (rfl)

/-- Nonnegativity of `ceProxyClass`, `ceWrongClass`, and `cePairClass`. -/
theorem ceProxyClass_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) (c : Fin k) :
    0 ≤ ceProxyClass data W c :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (ceProb_le_one data W i _))

theorem ceWrongClass_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) (c : Fin k) :
    0 ≤ ceWrongClass data W c :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ceProb_nonneg data W i c)

theorem cePairClass_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) (c : Fin k) :
    0 ≤ cePairClass data W c :=
  add_nonneg (ceProxyClass_nonneg data W c) (ceWrongClass_nonneg data W c)

/-- Partition identity `∑_{c} G_c(W) = G(W)`. -/
theorem sum_ceProxyClass (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    ∑ c : Fin k, ceProxyClass data W c = ceProxy data W := by
  classical
  simp_rw [ceProxyClass_def, ← Finset.mul_sum, ceProxy_def]
  congr 1
  simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := data.y) (fun _ _ ↦ Finset.mem_univ _)
    (fun i ↦ 1 - ceProb data W i (data.y i)))

/-- Partition identity `∑_{c} Q_c(W) = G(W)`. -/
theorem sum_ceWrongClass (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    ∑ c : Fin k, ceWrongClass data W c = ceProxy data W := by
  classical
  simp_rw [ceWrongClass_def, ← Finset.mul_sum, ceProxy_def]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_sub_ceProb_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : data.y i = c
  · simp [hc]
  · simp [hc, Ne.symm hc]

/-- Double-sum identity `∑_{c} (G_c(W) + Q_c(W)) = 2 * G(W)`. -/
theorem sum_cePairClass (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    ∑ c : Fin k, cePairClass data W c = 2 * ceProxy data W := by
  simp_rw [cePairClass_def, Finset.sum_add_distrib, sum_ceProxyClass, sum_ceWrongClass]
  ring

end CrossEntropy

/-! ### 2. Exponential Loss and PairLogLoss -/

section OtherLossesDefs

variable {n k d : ℕ}

/-- Multiclass exponential loss
`L_exp(W) = (1 / n) ∑_{i ∈ [n]} ∑_{c ≠ y_i} exp(-(e_{y_i}-e_c)^T W h_i)`. -/
def expLoss (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i), Real.exp (-logitDiff data W i c)

/-- Definitional expansion of `expLoss`. -/
theorem expLoss_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    expLoss data W =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data W i c) := (rfl)

/-- Gradient matrix `∇L_exp(W)` of the multiclass exponential loss. -/
def expGrad (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin k) (Fin d) ℝ :=
  -(1 / (n : ℝ)) •
    ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      Real.exp (-logitDiff data W i c) •
        Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ)) (data.h i)

/-- Definitional expansion of `expGrad`. -/
theorem expGrad_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    expGrad data W =
      -(1 / (n : ℝ)) •
        ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          Real.exp (-logitDiff data W i c) •
            Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ)) (data.h i) :=
  (rfl)

/-- Proxy function `G_exp(W)` for exponential loss (coincides with `expLoss data W`). -/
def expProxy (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  expLoss data W

/-- Definitional expansion of `expProxy`. -/
theorem expProxy_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    expProxy data W = expLoss data W := (rfl)

/-- Nonnegativity of `expLoss`. -/
theorem expLoss_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    0 ≤ expLoss data W :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- Inner-product identity `⟨A, -∇L_exp(W)⟩_F` for exponential loss. -/
theorem frobeniusBilin_neg_expGrad (data : Dataset n k d) (W A : Matrix (Fin k) (Fin d) ℝ) :
    Matrix.frobeniusBilin (Fin k) (Fin d) A (-expGrad data W) =
      (1 / (n : ℝ)) *
        ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          Real.exp (-logitDiff data W i c) * logitDiff data A i c := by
  classical
  have hterm : ∀ (i : Fin n) (c : Fin k),
      Matrix.frobeniusBilin (Fin k) (Fin d) A
          (Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ)) (data.h i)) =
        logitDiff data A i c := fun i c ↦ by
    rw [logitDiff_eq_frobeniusInner, Matrix.frobeniusBilin_symm,
      Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.transpose_vecMulVec]
  rw [expGrad, neg_smul, neg_neg, map_smul, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, smul_eq_mul, hterm i c]

/-- PairLogLoss objective
`L_pll(W) = (1 / n) ∑_{i ∈ [n]} ∑_{c ≠ y_i} log(1 + exp(-(e_{y_i}-e_c)^T W h_i))`. -/
def pllLoss (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      Real.log (1 + Real.exp (-logitDiff data W i c))

/-- Definitional expansion of `pllLoss`. -/
theorem pllLoss_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    pllLoss data W =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.log (1 + Real.exp (-logitDiff data W i c)) := (rfl)

/-- Gradient matrix `∇L_pll(W)` of PairLogLoss. -/
def pllGrad (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin k) (Fin d) ℝ :=
  -(1 / (n : ℝ)) •
    ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      (Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) •
        Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ)) (data.h i)

/-- Definitional expansion of `pllGrad`. -/
theorem pllGrad_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    pllGrad data W =
      -(1 / (n : ℝ)) •
        ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          (Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) •
            Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ)) (data.h i) :=
  (rfl)

/-- Proxy function `G_pll(W)` for PairLogLoss. -/
def pllProxy (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))

/-- Definitional expansion of `pllProxy`. -/
theorem pllProxy_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    pllProxy data W =
      (1 / (n : ℝ)) *
        ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c)) := (rfl)

/-- Nonnegativity of `pllLoss`. -/
theorem pllLoss_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    0 ≤ pllLoss data W :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun c _ ↦
      Real.log_nonneg (by linarith [Real.exp_nonneg (-logitDiff data W i c)]))

theorem pllProxy_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    0 ≤ pllProxy data W :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (Real.exp_nonneg _) (by positivity))

/-- Inner-product identity `⟨A, -∇L_pll(W)⟩_F` (`eq:PLL inp`). -/
theorem frobeniusBilin_neg_pllGrad (data : Dataset n k d) (W A : Matrix (Fin k) (Fin d) ℝ) :
    Matrix.frobeniusBilin (Fin k) (Fin d) A (-pllGrad data W) =
      (1 / (n : ℝ)) *
        ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          (Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) *
            logitDiff data A i c := by
  classical
  have hterm : ∀ (i : Fin n) (c : Fin k),
      Matrix.frobeniusBilin (Fin k) (Fin d) A
          (Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ)) (data.h i)) =
        logitDiff data A i c := fun i c ↦ by
    rw [logitDiff_eq_frobeniusInner, Matrix.frobeniusBilin_symm,
      Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.transpose_vecMulVec]
  rw [pllGrad, neg_smul, neg_neg, map_smul, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, smul_eq_mul, hterm i c]

/-- Directional derivative of `t ↦ expLoss data (W + t • Δ)`. -/
theorem hasDerivAt_expLoss_line (data : Dataset n k d) (W Δ : Matrix (Fin k) (Fin d) ℝ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expLoss data (W + s • Δ))
      (Matrix.frobeniusBilin (Fin k) (Fin d) (expGrad data (W + t • Δ)) Δ) t := by
  have hld : ∀ (i : Fin n) (c : Fin k),
      HasDerivAt (fun s : ℝ ↦ -logitDiff data (W + s • Δ) i c) (-logitDiff data Δ i c) t := by
    intro i c
    have hlin : (fun s : ℝ ↦ -logitDiff data (W + s • Δ) i c) =
        fun s : ℝ ↦ -logitDiff data W i c + s * (-logitDiff data Δ i c) := by
      ext s; simp [logitDiff_def, Matrix.add_mulVec, Matrix.smul_mulVec]; ring
    rw [hlin]
    simpa using ((hasDerivAt_id t).mul_const (-logitDiff data Δ i c)).const_add
      (-logitDiff data W i c)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s : ℝ ↦ ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data (W + s • Δ) i c))
        (∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          -(Real.exp (-logitDiff data (W + t • Δ) i c) * logitDiff data Δ i c)) t := by
    intro i _
    refine HasDerivAt.fun_sum fun c _ ↦ ?_
    have he := (hld i c).exp
    simpa [mul_neg, mul_comm] using he
  have hscaled := (HasDerivAt.fun_sum hterm).const_mul (1 / (n : ℝ))
  have hval : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        -(Real.exp (-logitDiff data (W + t • Δ) i c) * logitDiff data Δ i c) =
      Matrix.frobeniusBilin (Fin k) (Fin d) (expGrad data (W + t • Δ)) Δ := by
    rw [Matrix.frobeniusBilin_symm, ← neg_neg (expGrad data (W + t • Δ)),
      map_neg, frobeniusBilin_neg_expGrad]
    simp_rw [Finset.sum_neg_distrib, mul_neg]
  rwa [hval] at hscaled

/-- Directional derivative of `t ↦ pllLoss data (W + t • Δ)`. -/
theorem hasDerivAt_pllLoss_line (data : Dataset n k d) (W Δ : Matrix (Fin k) (Fin d) ℝ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ pllLoss data (W + s • Δ))
      (Matrix.frobeniusBilin (Fin k) (Fin d) (pllGrad data (W + t • Δ)) Δ) t := by
  have hld : ∀ (i : Fin n) (c : Fin k),
      HasDerivAt (fun s : ℝ ↦ -logitDiff data (W + s • Δ) i c) (-logitDiff data Δ i c) t := by
    intro i c
    have hlin : (fun s : ℝ ↦ -logitDiff data (W + s • Δ) i c) =
        fun s : ℝ ↦ -logitDiff data W i c + s * (-logitDiff data Δ i c) := by
      ext s; simp [logitDiff_def, Matrix.add_mulVec, Matrix.smul_mulVec]; ring
    rw [hlin]
    simpa using ((hasDerivAt_id t).mul_const (-logitDiff data Δ i c)).const_add
      (-logitDiff data W i c)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s : ℝ ↦ ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.log (1 + Real.exp (-logitDiff data (W + s • Δ) i c)))
        (∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          -((Real.exp (-logitDiff data (W + t • Δ) i c) /
            (1 + Real.exp (-logitDiff data (W + t • Δ) i c))) * logitDiff data Δ i c)) t := by
    intro i _
    refine HasDerivAt.fun_sum fun c _ ↦ ?_
    have hexp := (hld i c).exp.const_add (1 : ℝ)
    have hlog := hexp.log (by positivity)
    have heq : (Real.exp (-logitDiff data (W + t • Δ) i c) * -logitDiff data Δ i c) /
        (1 + Real.exp (-logitDiff data (W + t • Δ) i c)) =
        -((Real.exp (-logitDiff data (W + t • Δ) i c) /
          (1 + Real.exp (-logitDiff data (W + t • Δ) i c))) * logitDiff data Δ i c) := by
      ring
    rwa [heq] at hlog
  have hscaled := (HasDerivAt.fun_sum hterm).const_mul (1 / (n : ℝ))
  have hval : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        -((Real.exp (-logitDiff data (W + t • Δ) i c) /
          (1 + Real.exp (-logitDiff data (W + t • Δ) i c))) * logitDiff data Δ i c) =
      Matrix.frobeniusBilin (Fin k) (Fin d) (pllGrad data (W + t • Δ)) Δ := by
    rw [Matrix.frobeniusBilin_symm, ← neg_neg (pllGrad data (W + t • Δ)),
      map_neg, frobeniusBilin_neg_pllGrad]
    simp_rw [Finset.sum_neg_distrib, mul_neg]
  rwa [hval] at hscaled

/-- Convexity of `expLoss data` on `Set.univ`. -/
theorem expLoss_convex (data : Dataset n k d) : ConvexOn ℝ Set.univ (expLoss data) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  rw [expLoss_def, expLoss_def, expLoss_def, smul_eq_mul, smul_eq_mul]
  have hpt : ∀ i : Fin n, ∀ c : Fin k,
      Real.exp (-logitDiff data (a • W₁ + b • W₂) i c) ≤
        a * Real.exp (-logitDiff data W₁ i c) + b * Real.exp (-logitDiff data W₂ i c) := by
    intro i c
    have hlin : -logitDiff data (a • W₁ + b • W₂) i c =
        a • (-logitDiff data W₁ i c) + b • (-logitDiff data W₂ i c) := by
      simp [logitDiff_def, Matrix.add_mulVec, Matrix.smul_mulVec, smul_eq_mul]; ring
    rw [hlin]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  calc (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data (a • W₁ + b • W₂) i c)
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          (a * Real.exp (-logitDiff data W₁ i c) + b * Real.exp (-logitDiff data W₂ i c)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun c _ ↦ hpt i c) (by positivity)
    _ = a * expLoss data W₁ + b * expLoss data W₂ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, expLoss_def]; ring

/-- Convexity of `pllLoss data` on `Set.univ`. -/
theorem pllLoss_convex (data : Dataset n k d) : ConvexOn ℝ Set.univ (pllLoss data) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  rw [pllLoss_def, pllLoss_def, pllLoss_def, smul_eq_mul, smul_eq_mul]
  have hlog_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ Real.log (1 + Real.exp z)) := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ α β hα hβ hαβ ↦ ?_⟩
    have hfn : ∀ z : ℝ, Real.log (1 + Real.exp z) =
        (Finset.univ : Finset (Fin 2)).logSumExp (fun j : Fin 2 ↦ if j = 0 then 0 else z) := by
      intro z
      rw [Finset.logSumExp_def, Fin.sum_univ_two]
      simp [Real.exp_zero]
    dsimp only
    rw [hfn, hfn, hfn]
    have hconv := (Finset.convexOn_univ_logSumExp (s := (Finset.univ : Finset (Fin 2)))
      Finset.univ_nonempty).2 (Set.mem_univ (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else z₁))
      (Set.mem_univ (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else z₂)) hα hβ hαβ
    have hcomb : α • (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else z₁) +
        β • (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else z₂) =
        fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else α • z₁ + β • z₂ := by
      ext j
      fin_cases j
      · simp
      · simp [smul_eq_mul]
    rwa [hcomb] at hconv
  have hpt : ∀ i : Fin n, ∀ c : Fin k,
      Real.log (1 + Real.exp (-logitDiff data (a • W₁ + b • W₂) i c)) ≤
        a * Real.log (1 + Real.exp (-logitDiff data W₁ i c)) +
          b * Real.log (1 + Real.exp (-logitDiff data W₂ i c)) := by
    intro i c
    have hlin : -logitDiff data (a • W₁ + b • W₂) i c =
        a • (-logitDiff data W₁ i c) + b • (-logitDiff data W₂ i c) := by
      simp [logitDiff_def, Matrix.add_mulVec, Matrix.smul_mulVec, smul_eq_mul]; ring
    rw [hlin]
    exact hlog_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  calc (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.log (1 + Real.exp (-logitDiff data (a • W₁ + b • W₂) i c))
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          (a * Real.log (1 + Real.exp (-logitDiff data W₁ i c)) +
            b * Real.log (1 + Real.exp (-logitDiff data W₂ i c))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun c _ ↦ hpt i c) (by positivity)
    _ = a * pllLoss data W₁ + b * pllLoss data W₂ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, pllLoss_def]; ring

end OtherLossesDefs

/-! ### 3. Standing Assumptions -/

section Assumptions

variable {n k d : ℕ}

/-- Every class `c : Fin k` contains at least one training sample (`sec:prelim`). -/
def EachClassNonempty (data : Dataset n k d) : Prop :=
  ∀ c : Fin k, ∃ i : Fin n, data.y i = c

/-- Assumption `ass:sep`: multiclass linear separability. -/
def AssSep (data : Dataset n k d) : Prop :=
  ∃ W : Matrix (Fin k) (Fin d) ℝ,
    ∀ i : Fin n, ∀ c : Fin k, c ≠ data.y i → 0 < logitDiff data W i c

/-- Characterization `AssSep data ↔ 0 < maxMargin data nk` when `0 < n` and `2 ≤ k`. -/
theorem assSep_iff_maxMargin_pos (data : Dataset n k d) (nk : MatrixNormKind)
    (hn : 0 < n) (hk : 2 ≤ k) :
    AssSep data ↔ 0 < maxMargin data nk := by
  constructor
  · rintro ⟨W, hW⟩
    have humin : 0 < unnormMargin data W := by
      obtain ⟨i, c, hc, heq⟩ := exists_eq_unnormMargin data W hn hk
      exact heq ▸ hW i c hc
    have hnorm : 0 < nk.eval W := by
      by_contra! hle
      have hW0 : W = 0 := (nk.eval_eq_zero_iff W).mp (le_antisymm hle (nk.eval_nonneg W))
      subst hW0
      obtain ⟨i, c, _, heq⟩ := exists_eq_unnormMargin data 0 hn hk
      simp [logitDiff_def] at heq
      linarith
    have hmul := unnormMargin_le_maxMargin_mul data nk W hn hk
    nlinarith
  · intro hpos
    obtain ⟨W, -, hmax⟩ := exists_isMax_maxMargin data nk
    refine ⟨W, fun i c hc ↦ ?_⟩
    exact hpos.trans_le (hmax ▸ unnormMargin_le data W hn hk hc)

/-- Assumption `ass:data_bound`: `∃ B > 0, ∀ i, ‖h_i‖_1 ≤ B`. -/
def AssDataBound (data : Dataset n k d) (B : ℝ) : Prop :=
  0 < B ∧ ∀ i : Fin n, ‖WithLp.toLp 1 (data.h i)‖ ≤ B

/-- Sup-norm of `A *ᵥ h_i` under `AssDataBound`: `|(A *ᵥ h_i) c| ≤ nk.eval A * B`. -/
theorem abs_mulVec_le_eval_mul {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (A : Matrix (Fin k) (Fin d) ℝ) (i : Fin n) (c : Fin k) :
    |(A *ᵥ data.h i) c| ≤ nk.eval A * B := by
  have hrow : |(A *ᵥ data.h i) c| ≤
      ‖WithLp.toLp ⊤ (A c)‖ * ‖WithLp.toLp 1 (data.h i)‖ := by
    rw [Matrix.mulVec]
    exact Matrix.abs_dotProduct_le_piLp_mul_piLp ENNReal.HolderConjugate.top_one _ _
  have hent : ‖WithLp.toLp ⊤ (A c)‖ ≤ nk.eval A := by
    refine (le_trans ?_ (nk.entryMaxNorm_le_eval A))
    rw [PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (Matrix.entryMaxNorm_nonneg A)).mpr fun j ↦ ?_
    simp [Real.norm_eq_abs, Matrix.abs_entry_le_entryMaxNorm A c j]
  calc |(A *ᵥ data.h i) c|
      ≤ ‖WithLp.toLp ⊤ (A c)‖ * ‖WithLp.toLp 1 (data.h i)‖ := hrow
    _ ≤ nk.eval A * B :=
        mul_le_mul hent (hB.2 i) (norm_nonneg _) (nk.eval_nonneg A)

/-- Coordinate bound on `logitDiff data A i c` under `AssDataBound`:
`|logitDiff data A i c| ≤ 2 * nk.eval A * B`. -/
theorem abs_logitDiff_le_two_mul_eval_mul {data : Dataset n k d} {B : ℝ}
    (hB : AssDataBound data B) (nk : MatrixNormKind) (A : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) :
    |logitDiff data A i c| ≤ 2 * nk.eval A * B := by
  rw [logitDiff_def]
  calc |(A *ᵥ data.h i) (data.y i) - (A *ᵥ data.h i) c|
      ≤ |(A *ᵥ data.h i) (data.y i)| + |(A *ᵥ data.h i) c| := abs_sub _ _
    _ ≤ nk.eval A * B + nk.eval A * B :=
        add_le_add (abs_mulVec_le_eval_mul hB nk A i _) (abs_mulVec_le_eval_mul hB nk A i c)
    _ = 2 * nk.eval A * B := by ring

/-- Assumption `ass:learning_rate_1`: `{η_t}` is decreasing, `η_t → 0`, and `∑ η_t = ∞`. -/
def AssLR1 (η : ℕ → ℝ) : Prop :=
  Antitone η ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧ ¬ Summable η

/-- Every step size in `AssLR1` is strictly positive. -/
theorem assLR1_pos {η : ℕ → ℝ} (hη : AssLR1 η) (t : ℕ) : 0 < η t := by
  have hnonneg : ∀ s, 0 ≤ η s := fun s ↦ hη.1.le_of_tendsto hη.2.1 s
  by_contra! hle
  have hzero : η t = 0 := le_antisymm hle (hnonneg t)
  have hev : ∀ s ≥ t, η s = 0 := fun s hs ↦
    le_antisymm (hzero ▸ hη.1 hs) (hnonneg s)
  exact hη.2.2 (summable_of_ne_finset_zero (s := Finset.range t) fun s hs ↦
    hev s (by simp only [Finset.mem_range, not_lt] at hs; exact hs))

/-- Verbatim `ass:learning_rate_2` (`main.tex:286`) using `η_{s - τ}`
(refuted in `Witnesses.lean`). -/
def AssLR2Lit (η : ℕ → ℝ) : Prop :=
  ∀ (β c₁ : ℝ), 0 < β → β < 1 → 0 < c₁ →
    ∃ (t₀ : ℕ) (c₂ : ℝ), 0 < t₀ ∧ 0 < c₂ ∧
      ∀ t ≥ t₀, ∑ s ∈ Finset.range (t + 1),
        β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (s - τ)) - 1) ≤ c₂ * η t

/-- Repaired `ass:learning_rate_2` using `η_{t - τ}` (matches `main.tex:1545, 1944` and Zhang
Lemma C.1). -/
def AssLR2 (η : ℕ → ℝ) : Prop :=
  ∀ (β c₁ : ℝ), 0 < β → β < 1 → 0 < c₁ →
    ∃ (t₀ : ℕ) (c₂ : ℝ), 0 < t₀ ∧ 0 < c₂ ∧
      ∀ t ≥ t₀, ∑ s ∈ Finset.range (t + 1),
        β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1) ≤ c₂ * η t

/-- Assumption `ass:adam_init`: `∇L(W₀)[c, j]^2 ≥ ω > 0` for all `c, j`. -/
def AssAdamInit (data : Dataset n k d) (W₀ : Matrix (Fin k) (Fin d) ℝ) (ω : ℝ) : Prop :=
  0 < ω ∧ ∀ (c : Fin k) (j : Fin d), ω ≤ (ceGrad data W₀ c j) ^ 2

/-- Definitional characterization of `EachClassNonempty`. -/
theorem eachClassNonempty_iff (data : Dataset n k d) :
    EachClassNonempty data ↔ ∀ c : Fin k, ∃ i : Fin n, data.y i = c := Iff.rfl

/-- Definitional characterization of `AssSep`. -/
theorem assSep_iff (data : Dataset n k d) :
    AssSep data ↔
      ∃ W : Matrix (Fin k) (Fin d) ℝ,
        ∀ i : Fin n, ∀ c : Fin k, c ≠ data.y i → 0 < logitDiff data W i c := Iff.rfl

/-- Definitional characterization of `AssDataBound`. -/
theorem assDataBound_iff (data : Dataset n k d) (B : ℝ) :
    AssDataBound data B ↔ 0 < B ∧ ∀ i : Fin n, ‖WithLp.toLp 1 (data.h i)‖ ≤ B := Iff.rfl

/-- Strict positivity `0 < B` extracted from `AssDataBound`. -/
theorem assDataBound_pos {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B) : 0 < B :=
  hB.1

/-- Sample `ℓ_1` norm bound `‖h_i‖_1 ≤ B` extracted from `AssDataBound`. -/
theorem assDataBound_le {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B) (i : Fin n) :
    ‖WithLp.toLp 1 (data.h i)‖ ≤ B := hB.2 i

/-- Definitional characterization of `AssLR1`. -/
theorem assLR1_iff (η : ℕ → ℝ) :
    AssLR1 η ↔ Antitone η ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧ ¬ Summable η := Iff.rfl

/-- Monotonicity (`Antitone η`) extracted from `AssLR1`. -/
theorem assLR1_antitone {η : ℕ → ℝ} (hη : AssLR1 η) : Antitone η := hη.1

/-- Vanishing limit `η_t → 0` extracted from `AssLR1`. -/
theorem assLR1_tendsto {η : ℕ → ℝ} (hη : AssLR1 η) :
    Filter.Tendsto η Filter.atTop (nhds 0) := hη.2.1

/-- Divergence `¬ Summable η` extracted from `AssLR1`. -/
theorem assLR1_not_summable {η : ℕ → ℝ} (hη : AssLR1 η) : ¬ Summable η := hη.2.2

/-- Definitional characterization of `AssLR2Lit`. -/
theorem assLR2Lit_iff (η : ℕ → ℝ) :
    AssLR2Lit η ↔
      ∀ (β c₁ : ℝ), 0 < β → β < 1 → 0 < c₁ →
        ∃ (t₀ : ℕ) (c₂ : ℝ), 0 < t₀ ∧ 0 < c₂ ∧
          ∀ t ≥ t₀, ∑ s ∈ Finset.range (t + 1),
            β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (s - τ)) - 1) ≤ c₂ * η t := Iff.rfl

/-- Definitional characterization of `AssLR2`. -/
theorem assLR2_iff (η : ℕ → ℝ) :
    AssLR2 η ↔
      ∀ (β c₁ : ℝ), 0 < β → β < 1 → 0 < c₁ →
        ∃ (t₀ : ℕ) (c₂ : ℝ), 0 < t₀ ∧ 0 < c₂ ∧
          ∀ t ≥ t₀, ∑ s ∈ Finset.range (t + 1),
            β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1) ≤ c₂ * η t := Iff.rfl

/-- Specialized witness extraction from `AssLR2`. -/
theorem assLR2_spec {η : ℕ → ℝ} (hη : AssLR2 η) {β c₁ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc₁ : 0 < c₁) :
    ∃ (t₀ : ℕ) (c₂ : ℝ), 0 < t₀ ∧ 0 < c₂ ∧
      ∀ t ≥ t₀, ∑ s ∈ Finset.range (t + 1),
        β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1) ≤ c₂ * η t :=
  hη β c₁ hβ0 hβ1 hc₁

/-- Definitional characterization of `AssAdamInit`. -/
theorem assAdamInit_iff (data : Dataset n k d) (W₀ : Matrix (Fin k) (Fin d) ℝ) (ω : ℝ) :
    AssAdamInit data W₀ ω ↔
      0 < ω ∧ ∀ (c : Fin k) (j : Fin d), ω ≤ (ceGrad data W₀ c j) ^ 2 := Iff.rfl

/-- Strict positivity `0 < ω` extracted from `AssAdamInit`. -/
theorem assAdamInit_pos {data : Dataset n k d} {W₀ : Matrix (Fin k) (Fin d) ℝ} {ω : ℝ}
    (hω : AssAdamInit data W₀ ω) : 0 < ω := hω.1

/-- Coordinate gradient-square lower bound extracted from `AssAdamInit`. -/
theorem assAdamInit_le {data : Dataset n k d} {W₀ : Matrix (Fin k) (Fin d) ℝ} {ω : ℝ}
    (hω : AssAdamInit data W₀ ω) (c : Fin k) (j : Fin d) : ω ≤ (ceGrad data W₀ c j) ^ 2 :=
  hω.2 c j

end Assumptions

/-! ### 4. Steepest Descent Steps, Trajectories, and Canonical Realizations -/

section Algorithms

variable {k d : ℕ}

/-- Unit-ball steepest descent direction: `Δ ∈ argmax_{‖Δ‖ ≤ 1} ⟨G, Δ⟩`, characterized by
`nk.eval Δ ≤ 1` and `⟨G, Δ⟩_F = nk.dual.eval G`. -/
def IsSteepestStep (nk : MatrixNormKind) (G Δ : Matrix (Fin k) (Fin d) ℝ) : Prop :=
  nk.eval Δ ≤ 1 ∧ Matrix.frobeniusBilin (Fin k) (Fin d) G Δ = nk.dual.eval G

section LinearMinOracleEq

open scoped Matrix.Norms.Frobenius

/-- Equivalence between `IsSteepestStep` and `Optimization.IsLinearMinOracle` on the closed unit
`nk.eval`-ball. -/
theorem isSteepestStep_iff_isLinearMinOracle (nk : MatrixNormKind)
    (G Δ : Matrix (Fin k) (Fin d) ℝ) :
    IsSteepestStep nk G Δ ↔
      Optimization.IsLinearMinOracle (Optimization.normBall nk.eval 1) (-G) Δ := by
  rw [Optimization.isLinearMinOracle_normBall_iff nk.isDualNormPair zero_le_one]
  simp only [IsSteepestStep, Matrix.matInner_eq_frobeniusBilin, LinearMap.map_neg₂,
    nk.dual.eval_neg, one_mul, neg_inj]

end LinearMinOracleEq

/-- Existence of a steepest descent step for every matrix `G` and `nk : MatrixNormKind`. -/
theorem exists_isSteepestStep (nk : MatrixNormKind) (G : Matrix (Fin k) (Fin d) ℝ) :
    ∃ Δ : Matrix (Fin k) (Fin d) ℝ, IsSteepestStep nk G Δ := by
  open scoped Matrix.Norms.Frobenius in
  have hcomp : IsCompact {Δ : Matrix (Fin k) (Fin d) ℝ | nk.eval Δ ≤ 1} := by
    have hclosed : IsClosed {Δ : Matrix (Fin k) (Fin d) ℝ | nk.eval Δ ≤ 1} :=
      isClosed_le nk.continuous_eval continuous_const
    have hbox : IsCompact (Set.univ.pi fun _ : Fin k ↦ Set.univ.pi fun _ : Fin d ↦
        Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : {Δ : Matrix (Fin k) (Fin d) ℝ | nk.eval Δ ≤ 1} ⊆
        Set.univ.pi fun _ : Fin k ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1 := by
      intro Δ hΔ i _ j _
      exact abs_le.mp ((Matrix.abs_entry_le_entryMaxNorm Δ i j).trans
        ((nk.entryMaxNorm_le_eval Δ).trans hΔ))
    exact hbox.of_isClosed_subset hclosed hsub
  have hne : {Δ : Matrix (Fin k) (Fin d) ℝ | nk.eval Δ ≤ 1}.Nonempty := ⟨0, by simp⟩
  have hcont : Continuous fun Δ : Matrix (Fin k) (Fin d) ℝ ↦
      Matrix.frobeniusBilin (Fin k) (Fin d) G Δ := by
    have hof : Continuous (fun Δ : Matrix (Fin k) (Fin d) ℝ ↦ (Δ : Fin k → Fin d → ℝ)) :=
      continuous_matrixOf.mp continuous_id
    have hrow : ∀ (c : Fin k) (t : Finset (Fin d)),
        Continuous fun Δ : Matrix (Fin k) (Fin d) ℝ ↦ ∑ j ∈ t, G c j * Δ c j := by
      intro c t
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert j t hj ihj =>
        simp_rw [Finset.sum_insert hj]
        exact (continuous_const.mul
          ((continuous_apply j).comp ((continuous_apply c).comp hof))).add ihj
    have hsum_cont : ∀ (s : Finset (Fin k)) (t : Finset (Fin d)),
        Continuous fun Δ : Matrix (Fin k) (Fin d) ℝ ↦ ∑ c ∈ s, ∑ j ∈ t, G c j * Δ c j := by
      intro s t
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert c s hc ih =>
        simp_rw [Finset.sum_insert hc]
        exact (hrow c t).add ih
    simp_rw [Matrix.frobeniusBilin_apply]
    exact hsum_cont Finset.univ Finset.univ
  obtain ⟨Δ, hΔ_mem, hΔ_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨Δ, hΔ_mem, le_antisymm ?_ ?_⟩
  · have hle := nk.isDualNormPair.symm.inner_le G Δ
    rw [Matrix.matInner_eq_frobeniusBilin] at hle
    calc Matrix.frobeniusBilin (Fin k) (Fin d) G Δ
        ≤ nk.dual.eval G * nk.eval Δ := hle
      _ ≤ nk.dual.eval G * 1 :=
          mul_le_mul_of_nonneg_left hΔ_mem (nk.dual.eval_nonneg G)
      _ = nk.dual.eval G := mul_one _
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨V, hV, hinner⟩ := nk.isDualNormPair.symm.exists_dual_left G hε
    rw [Matrix.matInner_eq_frobeniusBilin] at hinner
    have hmax : Matrix.frobeniusBilin (Fin k) (Fin d) G V ≤
        Matrix.frobeniusBilin (Fin k) (Fin d) G Δ := hΔ_max hV
    linarith

/-- Normalized steepest descent (NSD) trajectory for an arbitrary gradient map `gradFn`. -/
def IsNSDTraj (nk : MatrixNormKind)
    (gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ)
    (η : ℕ → ℝ) (W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ) : Prop :=
  ∀ t : ℕ, IsSteepestStep nk (gradFn (W t)) (Δ t) ∧ W (t + 1) = W t - η t • Δ t

/-- Normalized momentum steepest descent (NMD) trajectory (`eq:update_muon` + `eq: adam1`) with
`M₀ = (1 - β₁) • gradFn (W 0)`. -/
def IsNMDTraj (nk : MatrixNormKind)
    (gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ)
    (β₁ : ℝ) (η : ℕ → ℝ) (W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ) : Prop :=
  M 0 = (1 - β₁) • gradFn (W 0) ∧
    (∀ t : ℕ, M (t + 1) = β₁ • M t + (1 - β₁) • gradFn (W (t + 1))) ∧
    (∀ t : ℕ, IsSteepestStep nk (M t) (Δ t) ∧ W (t + 1) = W t - η t • Δ t)

/-- Adam (without stability constant `ε = 0`) trajectory (`eq: adam1_app`–`eq: adam3`) with
`M₀ = (1 - β₁) • ∇L(W₀)` and `V₀ = (1 - β₂) • ∇L(W₀)^2`. -/
def AdamTraj (gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (η : ℕ → ℝ) (W M V : ℕ → Matrix (Fin k) (Fin d) ℝ) : Prop :=
  M 0 = (1 - β₁) • gradFn (W 0) ∧
    (∀ c j, V 0 c j = (1 - β₂) * (gradFn (W 0) c j) ^ 2) ∧
    (∀ t : ℕ, M (t + 1) = β₁ • M t + (1 - β₁) • gradFn (W (t + 1))) ∧
    (∀ t c j, V (t + 1) c j = β₂ * V t c j + (1 - β₂) * (gradFn (W (t + 1)) c j) ^ 2) ∧
    (∀ t c j, W (t + 1) c j = W t c j - η t * (M t c j / Real.sqrt (V t c j)))

/-- Definitional expansion of `IsSteepestStep`. -/
theorem isSteepestStep_iff (nk : MatrixNormKind) (G Δ : Matrix (Fin k) (Fin d) ℝ) :
    IsSteepestStep nk G Δ ↔
      nk.eval Δ ≤ 1 ∧ Matrix.frobeniusBilin (Fin k) (Fin d) G Δ = nk.dual.eval G :=
  Iff.rfl

/-- Norm bound `nk.eval Δ ≤ 1` extracted from `IsSteepestStep`. -/
theorem isSteepestStep_norm_le {nk : MatrixNormKind} {G Δ : Matrix (Fin k) (Fin d) ℝ}
    (h : IsSteepestStep nk G Δ) : nk.eval Δ ≤ 1 := h.1

/-- Dual-norm attainment `⟨G, Δ⟩_F = nk.dual.eval G` extracted from `IsSteepestStep`. -/
theorem isSteepestStep_inner_eq {nk : MatrixNormKind} {G Δ : Matrix (Fin k) (Fin d) ℝ}
    (h : IsSteepestStep nk G Δ) :
    Matrix.frobeniusBilin (Fin k) (Fin d) G Δ = nk.dual.eval G := h.2

/-- Definitional characterization of `IsNSDTraj`. -/
theorem isNSDTraj_iff (nk : MatrixNormKind)
    (gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ)
    (η : ℕ → ℝ) (W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ) :
    IsNSDTraj nk gradFn η W Δ ↔
      ∀ t : ℕ, IsSteepestStep nk (gradFn (W t)) (Δ t) ∧ W (t + 1) = W t - η t • Δ t :=
  Iff.rfl

/-- Steepest-step condition at time `t` along an `IsNSDTraj`. -/
theorem isNSDTraj_step {nk : MatrixNormKind}
    {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {η : ℕ → ℝ} {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : IsNSDTraj nk gradFn η W Δ) (t : ℕ) :
    IsSteepestStep nk (gradFn (W t)) (Δ t) := (h t).1

/-- Iterate update equation at time `t` along an `IsNSDTraj`. -/
theorem isNSDTraj_update {nk : MatrixNormKind}
    {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {η : ℕ → ℝ} {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : IsNSDTraj nk gradFn η W Δ) (t : ℕ) :
    W (t + 1) = W t - η t • Δ t := (h t).2

/-- Definitional characterization of `IsNMDTraj`. -/
theorem isNMDTraj_iff (nk : MatrixNormKind)
    (gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ)
    (β₁ : ℝ) (η : ℕ → ℝ) (W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ) :
    IsNMDTraj nk gradFn β₁ η W M Δ ↔
      M 0 = (1 - β₁) • gradFn (W 0) ∧
        (∀ t : ℕ, M (t + 1) = β₁ • M t + (1 - β₁) • gradFn (W (t + 1))) ∧
        (∀ t : ℕ, IsSteepestStep nk (M t) (Δ t) ∧ W (t + 1) = W t - η t • Δ t) :=
  Iff.rfl

/-- Initial momentum `M 0 = (1 - β₁) • gradFn (W 0)` of an `IsNMDTraj`. -/
theorem isNMDTraj_m0 {nk : MatrixNormKind}
    {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {β₁ : ℝ} {η : ℕ → ℝ} {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : IsNMDTraj nk gradFn β₁ η W M Δ) : M 0 = (1 - β₁) • gradFn (W 0) := h.1

/-- Momentum recursion `M (t + 1)` of an `IsNMDTraj`. -/
theorem isNMDTraj_m_succ {nk : MatrixNormKind}
    {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {β₁ : ℝ} {η : ℕ → ℝ} {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : IsNMDTraj nk gradFn β₁ η W M Δ) (t : ℕ) :
    M (t + 1) = β₁ • M t + (1 - β₁) • gradFn (W (t + 1)) := h.2.1 t

/-- Steepest-step condition at time `t` along an `IsNMDTraj`. -/
theorem isNMDTraj_step {nk : MatrixNormKind}
    {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {β₁ : ℝ} {η : ℕ → ℝ} {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : IsNMDTraj nk gradFn β₁ η W M Δ) (t : ℕ) : IsSteepestStep nk (M t) (Δ t) :=
  (h.2.2 t).1

/-- Iterate update equation at time `t` along an `IsNMDTraj`. -/
theorem isNMDTraj_update {nk : MatrixNormKind}
    {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {β₁ : ℝ} {η : ℕ → ℝ} {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : IsNMDTraj nk gradFn β₁ η W M Δ) (t : ℕ) : W (t + 1) = W t - η t • Δ t :=
  (h.2.2 t).2

/-- Definitional characterization of `AdamTraj`. -/
theorem adamTraj_iff (gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (η : ℕ → ℝ) (W M V : ℕ → Matrix (Fin k) (Fin d) ℝ) :
    AdamTraj gradFn β₁ β₂ η W M V ↔
      M 0 = (1 - β₁) • gradFn (W 0) ∧
        (∀ c j, V 0 c j = (1 - β₂) * (gradFn (W 0) c j) ^ 2) ∧
        (∀ t : ℕ, M (t + 1) = β₁ • M t + (1 - β₁) • gradFn (W (t + 1))) ∧
        (∀ t c j, V (t + 1) c j = β₂ * V t c j + (1 - β₂) * (gradFn (W (t + 1)) c j) ^ 2) ∧
        (∀ t c j, W (t + 1) c j = W t c j - η t * (M t c j / Real.sqrt (V t c j))) :=
  Iff.rfl

/-- Initial first moment `M 0` of an `AdamTraj`. -/
theorem adamTraj_m0 {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {β₁ β₂ : ℝ} {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : AdamTraj gradFn β₁ β₂ η W M V) : M 0 = (1 - β₁) • gradFn (W 0) := h.1

/-- Initial second moment `V 0` of an `AdamTraj`. -/
theorem adamTraj_v0 {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {β₁ β₂ : ℝ} {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : AdamTraj gradFn β₁ β₂ η W M V) (c : Fin k) (j : Fin d) :
    V 0 c j = (1 - β₂) * (gradFn (W 0) c j) ^ 2 := h.2.1 c j

/-- First-moment recursion `M (t + 1)` of an `AdamTraj`. -/
theorem adamTraj_m_succ {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {β₁ β₂ : ℝ} {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : AdamTraj gradFn β₁ β₂ η W M V) (t : ℕ) :
    M (t + 1) = β₁ • M t + (1 - β₁) • gradFn (W (t + 1)) := h.2.2.1 t

/-- Second-moment recursion `V (t + 1)` of an `AdamTraj`. -/
theorem adamTraj_v_succ {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {β₁ β₂ : ℝ} {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : AdamTraj gradFn β₁ β₂ η W M V) (t : ℕ) (c : Fin k) (j : Fin d) :
    V (t + 1) c j = β₂ * V t c j + (1 - β₂) * (gradFn (W (t + 1)) c j) ^ 2 := h.2.2.2.1 t c j

/-- Parameter update `W (t + 1)` of an `AdamTraj`. -/
theorem adamTraj_update {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
    {β₁ β₂ : ℝ} {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (h : AdamTraj gradFn β₁ β₂ η W M V) (t : ℕ) (c : Fin k) (j : Fin d) :
    W (t + 1) c j = W t c j - η t * (M t c j / Real.sqrt (V t c j)) := h.2.2.2.2 t c j

/-- Canonical SignGD / Signum update direction `entrySign G`. -/
def signGDStep (G : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  Matrix.entrySign G

/-- Definitional expansion of `signGDStep`. -/
theorem signGDStep_def (G : Matrix (Fin k) (Fin d) ℝ) :
    signGDStep G = Matrix.entrySign G := (rfl)

section NGD

open scoped Matrix.Norms.Frobenius

/-- Canonical NGD / NMD-GD update direction `G / ‖G‖_F` (0 at 0). -/
def ngdStep (G : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  if G = 0 then 0 else (‖G‖)⁻¹ • G

/-- Definitional expansion of `ngdStep`. -/
theorem ngdStep_def (G : Matrix (Fin k) (Fin d) ℝ) :
    ngdStep G = if G = 0 then 0 else (‖G‖)⁻¹ • G := (rfl)

end NGD

/-- Canonical polar factor realizing the unit spectral-norm steepest descent step. -/
def _root_.Matrix.polarFactor (G : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  (exists_isSteepestStep MatrixNormKind.spectralGDNorm G).choose

/-- Canonical Spectral-GD / Muon update direction `G.polarFactor` (`U * V^T`). -/
def spectralGDStep (G : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  G.polarFactor

/-- Definitional expansion of `spectralGDStep`. -/
theorem spectralGDStep_def (G : Matrix (Fin k) (Fin d) ℝ) :
    spectralGDStep G = G.polarFactor := (rfl)

/-- `signGDStep` realizes NSD/NMD under `MatrixNormKind.signGDNorm` (`‖·‖_∞`). -/
theorem isSteepestStep_signGDStep (G : Matrix (Fin k) (Fin d) ℝ) :
    IsSteepestStep MatrixNormKind.signGDNorm G (signGDStep G) := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨?_, ?_⟩
  · simpa [MatrixNormKind.signGDNorm_eval, signGDStep] using
      Matrix.entryMaxNorm_entrySign_le_one G
  · simpa [MatrixNormKind.signGDNorm_dual_eval, signGDStep, Matrix.frobeniusBilin_symm] using
      Matrix.frobeniusBilin_entrySign G

/-- `ngdStep` realizes NSD/NMD under `MatrixNormKind.ngdNorm` (`‖·‖_2 = ‖·‖_F`). -/
theorem isSteepestStep_ngdStep (G : Matrix (Fin k) (Fin d) ℝ) :
    IsSteepestStep MatrixNormKind.ngdNorm G (ngdStep G) := by
  open scoped Matrix.Norms.Frobenius in
  rw [IsSteepestStep, MatrixNormKind.ngdNorm_eval, MatrixNormKind.ngdNorm_dual_eval, ngdStep]
  by_cases hG : G = 0
  · subst hG; simp
  · have hpos : 0 < ‖G‖ := norm_pos_iff.mpr hG
    simp only [hG, ↓reduceIte, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne',
      le_refl, true_and]
    rw [map_smul, smul_eq_mul, Matrix.frobeniusBilin_self_eq_norm_sq]
    field_simp [hpos.ne']

/-- `spectralGDStep` realizes Spectral-GD / Muon under `MatrixNormKind.spectralGDNorm`
(`‖·‖_{S_∞}`). -/
theorem isSteepestStep_spectralGDStep (G : Matrix (Fin k) (Fin d) ℝ) :
    IsSteepestStep MatrixNormKind.spectralGDNorm G (spectralGDStep G) :=
  (exists_isSteepestStep MatrixNormKind.spectralGDNorm G).choose_spec

/-- Alias for NMD with `signGDNorm` (`Signum`). -/
abbrev signumStep := @signGDStep
/-- Alias for NMD with `ngdNorm` (`NMD-GD`). -/
abbrev nmdGDStep := @ngdStep
/-- Alias for NMD with `spectralGDNorm` (`Muon`). -/
abbrev muonStep := @spectralGDStep

end Algorithms

end Papers.arxiv_2502_04664
