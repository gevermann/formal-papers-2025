module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Papers.arxiv_2505_15618.MarkovDetailedBalance
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Tilted Matrices, Current Large Deviations, and the Fluctuation Theorem (`arXiv:2505.15618v1`)

Formalization of Sections 3.1, 3.3, 4, and 5 of Bernard Derrida, *Lecture notes on large deviations
in non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms:

- **Section 3.1** (`\label{Ptilde}`–`\label{cumulants}`): `trajectoryCurrent`, `tiltedMatrix`,
  `currentGenVec_eq_pow_mulVec`, `tendsto_discreteTiltedCGF`, `finiteCGF` cumulant derivatives.
- **Section 3.3**: `currentRateEReal`, `currentRate`,
  `coe_currentRate_eq_currentRateEReal`, `currentRate_nonneg_of_zero`, `currentRate_neg_eq_add`.
- **Section 4** (`\label{s-def}`–`\label{eqAA}`): `entropyIncrement`, Fluctuation Theorems,
  Second Law, Schnakenberg `stationaryEntropyRate_eq_half_sum`, and two-bath / reservoir symmetries.
- **Section 5**: `tiltedMatrix_pow_apply`,
  `condTrajectoryWeight_mul_le`, `convexOn_currentRate`, and `Fin 3` non-equilibrium witness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Topology ENNReal NNReal

variable {S : Type*}

/-! ### Section 3.1: Tilted Matrix, Scaled CGF, and Cumulants -/

/-- Integrated current `Q_t = ∑ τ < t, q (ω (τ + 1)) (ω τ)` along `ω : Fin (t + 1) → S`. -/
def trajectoryCurrent (q : S → S → ℝ) {t : ℕ} (ω : Fin (t + 1) → S) : ℝ :=
  ∑ τ : Fin t, q (ω τ.succ) (ω τ.castSucc)
theorem trajectoryCurrent_def (q : S → S → ℝ) {t : ℕ} (ω : Fin (t + 1) → S) :
    trajectoryCurrent q ω = ∑ τ : Fin t, q (ω τ.succ) (ω τ.castSucc) := rfl
@[simp, grind =] theorem trajectoryCurrent_zero (q : S → S → ℝ) (ω : Fin 1 → S) :
    trajectoryCurrent q ω = 0 := by simp [trajectoryCurrent_def]
/-- One-step recursion for `trajectoryCurrent` along `ω : Fin (t + 2) → S`. -/
theorem trajectoryCurrent_succ (q : S → S → ℝ) {t : ℕ} (ω : Fin (t + 2) → S) :
    trajectoryCurrent q ω = trajectoryCurrent q (ω ∘ Fin.castSucc) +
      q (ω (Fin.last (t + 1))) (ω (Fin.castSucc (Fin.last t))) := by
  rw [trajectoryCurrent_def, Fin.sum_univ_castSucc, trajectoryCurrent_def]
  simp only [Function.comp_apply, Fin.succ_castSucc, Fin.succ_last]
/-- Concatenation of `ω₁ : Fin (t₁ + 1) → S` and `ω₂ : Fin (t₂ + 1) → S`. -/
def appendTrajectory {t₁ t₂ : ℕ} (ω₁ : Fin (t₁ + 1) → S) (ω₂ : Fin (t₂ + 1) → S) :
    Fin (t₁ + t₂ + 1) → S :=
  fun k ↦ if hk : (k : ℕ) < t₁ then ω₁ ⟨k, by omega⟩ else ω₂ ⟨(k : ℕ) - t₁, by omega⟩
private lemma appendTrajectory_props {t₁ t₂ : ℕ} (ω₁ : Fin (t₁ + 1) → S)
    (ω₂ : Fin (t₂ + 1) → S) (hmatch : ω₁ (Fin.last t₁) = ω₂ 0) :
    appendTrajectory ω₁ ω₂ 0 = ω₁ 0 ∧
    appendTrajectory ω₁ ω₂ (Fin.last (t₁ + t₂)) = ω₂ (Fin.last t₂) ∧
    (∀ τ : Fin t₁, appendTrajectory ω₁ ω₂ (Fin.castAdd t₂ τ).succ = ω₁ τ.succ ∧
      appendTrajectory ω₁ ω₂ (Fin.castAdd t₂ τ).castSucc = ω₁ τ.castSucc) ∧
    (∀ σ : Fin t₂, appendTrajectory ω₁ ω₂ (Fin.natAdd t₁ σ).succ = ω₂ σ.succ ∧
      appendTrajectory ω₁ ω₂ (Fin.natAdd t₁ σ).castSucc = ω₂ σ.castSucc) := by
  refine ⟨?_, ?_, fun τ ↦ ⟨?_, ?_⟩, fun σ ↦ ⟨?_, ?_⟩⟩
  · dsimp [appendTrajectory]; rcases Nat.eq_zero_or_pos t₁ with rfl | ht₁
    · simpa using hmatch.symm
    · simp [ht₁]
  · have hnot : ¬ (t₁ + t₂ < t₁) := by omega
    dsimp [appendTrajectory]; simp only [hnot, ↓reduceDIte]; congr 1; ext; simp
  · dsimp [appendTrajectory]; split_ifs with hlt
    · rfl
    · have heq : (τ : ℕ) + 1 = t₁ := by omega
      rw [show (⟨(τ : ℕ) + 1 - t₁, by omega⟩ : Fin (t₂ + 1)) = 0 by ext; simp [heq],
        ← hmatch, show τ.succ = Fin.last t₁ by ext; exact heq]
  · dsimp [appendTrajectory]; simp only [τ.isLt, ↓reduceDIte]; rfl
  · have hnot : ¬ (t₁ + (σ : ℕ) + 1 < t₁) := by omega
    dsimp [appendTrajectory]; simp only [hnot, ↓reduceDIte]; congr 1; ext; simp; omega
  · have hnot : ¬ (t₁ + (σ : ℕ) < t₁) := by omega
    dsimp [appendTrajectory]; simp only [hnot, ↓reduceDIte]; congr 1; ext; simp
/-- **Additivity of integrated current under trajectory concatenation**. -/
theorem trajectoryCurrent_append (q : S → S → ℝ) {t₁ t₂ : ℕ} (ω₁ : Fin (t₁ + 1) → S)
    (ω₂ : Fin (t₂ + 1) → S) (hmatch : ω₁ (Fin.last t₁) = ω₂ 0) :
    trajectoryCurrent q (appendTrajectory ω₁ ω₂) =
      trajectoryCurrent q ω₁ + trajectoryCurrent q ω₂ := by
  obtain ⟨_, _, h1, h2⟩ := appendTrajectory_props ω₁ ω₂ hmatch
  rw [trajectoryCurrent_def, Fin.sum_univ_add, trajectoryCurrent_def, trajectoryCurrent_def]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun τ _ ↦ by rw [(h1 τ).1, (h1 τ).2])
    (Finset.sum_congr rfl fun σ _ ↦ by rw [(h2 σ).1, (h2 σ).2])

/-- **Tilted matrix** `M_λ(c', c) = exp (λ * q(c', c)) * M(c', c)`. -/
noncomputable def tiltedMatrix (M : Matrix S S ℝ) (q : S → S → ℝ) (lam : ℝ) : Matrix S S ℝ :=
  fun c' c ↦ Real.exp (lam * q c' c) * M c' c
theorem tiltedMatrix_def (M : Matrix S S ℝ) (q : S → S → ℝ) (lam : ℝ) :
    tiltedMatrix M q lam = fun c' c ↦ Real.exp (lam * q c' c) * M c' c := rfl
@[simp, grind =] theorem tiltedMatrix_apply (M : Matrix S S ℝ) (q : S → S → ℝ) (lam : ℝ)
    (c' c : S) : tiltedMatrix M q lam c' c = Real.exp (lam * q c' c) * M c' c := rfl
@[simp, grind =] theorem tiltedMatrix_zero (M : Matrix S S ℝ) (q : S → S → ℝ) :
    tiltedMatrix M q 0 = M := by ext c' c; simp
/-- Entrywise nonnegativity of `M` is preserved by `tiltedMatrix M q lam`. -/
theorem isEntrywiseNonneg_tiltedMatrix {M : Matrix S S ℝ} (hM : M.IsEntrywiseNonneg)
    (q : S → S → ℝ) (lam : ℝ) : (tiltedMatrix M q lam).IsEntrywiseNonneg :=
  fun c' c ↦ mul_nonneg (Real.exp_pos _).le (hM c' c)
/-- The Metzler property of `M` is preserved by `tiltedMatrix M q lam`. -/
theorem isMetzler_tiltedMatrix {M : Matrix S S ℝ} (hM : M.IsMetzler)
    (q : S → S → ℝ) (lam : ℝ) : (tiltedMatrix M q lam).IsMetzler :=
  fun c' c hne ↦ mul_nonneg (Real.exp_pos _).le (hM c' c hne)

/-- Configuration-resolved generating function `P̂_t(c) = ∑' Q : ℤ, exp (λ * Q) * P_t(c, Q)`. -/
noncomputable def currentGenVec (P : ℕ → S → ℤ → ℝ) (lam : ℝ) (t : ℕ) (c : S) : ℝ :=
  ∑' Q : ℤ, Real.exp (lam * (Q : ℝ)) * P t c Q
theorem currentGenVec_def (P : ℕ → S → ℤ → ℝ) (lam : ℝ) (t : ℕ) (c : S) :
    currentGenVec P lam t c = ∑' Q : ℤ, Real.exp (lam * (Q : ℝ)) * P t c Q := rfl
private lemma currentGenVec_step_aux [Fintype S] (M : Matrix S S ℝ) (qInt : S → S → ℤ)
    (P : ℕ → S → ℤ → ℝ) (lam : ℝ) (t : ℕ)
    (hsum : ∀ c', Summable fun Q : ℤ ↦ Real.exp (lam * (Q : ℝ)) * P t c' Q)
    (hstep : ∀ c Q, P (t + 1) c Q = ∑ c', M c c' * P t c' (Q - qInt c c')) :
    (∀ c, Summable fun Q : ℤ ↦ Real.exp (lam * (Q : ℝ)) * P (t + 1) c Q) ∧
      currentGenVec P lam (t + 1) =
        tiltedMatrix M (fun c' c ↦ (qInt c' c : ℝ)) lam *ᵥ currentGenVec P lam t := by
  let qR : S → S → ℝ := fun a b ↦ (qInt a b : ℝ)
  let f (c' : S) (Q' : ℤ) : ℝ := Real.exp (lam * (Q' : ℝ)) * P t c' Q'
  have hshift (c c' : S) : Summable (fun Q : ℤ ↦ tiltedMatrix M qR lam c c' * f c' (Q - qInt c c'))
      ∧ (∑' Q : ℤ, tiltedMatrix M qR lam c c' * f c' (Q - qInt c c')) =
        tiltedMatrix M qR lam c c' * currentGenVec P lam t c' := by
    let e : ℤ ≃ ℤ := Equiv.subRight (qInt c c')
    refine ⟨(e.summable_iff.mpr (hsum c')).mul_left _, ?_⟩
    rw [tsum_mul_left, currentGenVec_def]
    exact congrArg (tiltedMatrix M qR lam c c' * ·) (by simpa [e, f] using e.tsum_eq (f c'))
  have hterm (c : S) (Q : ℤ) : Real.exp (lam * (Q : ℝ)) * P (t + 1) c Q =
      ∑ c', tiltedMatrix M qR lam c c' * f c' (Q - qInt c c') := by
    rw [hstep c Q, Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ ↦ ?_
    simp only [tiltedMatrix_apply, qR, f, Int.cast_sub]
    rw [show Real.exp (lam * (Q : ℝ)) = Real.exp (lam * (qInt c c' : ℝ)) *
      Real.exp (lam * ((Q : ℝ) - (qInt c c' : ℝ))) by rw [← Real.exp_add]; congr 1; ring]; ring
  refine ⟨fun c ↦ by simp_rw [hterm c]; exact summable_sum fun c' _ ↦ (hshift c c').1, ?_⟩
  ext c; rw [currentGenVec_def]; simp_rw [hterm c]
  rw [Summable.tsum_finsetSum fun c' _ ↦ (hshift c c').1]
  exact Finset.sum_congr rfl fun c' _ ↦ (hshift c c').2
/-- **One-step tilted Master equation** for the configuration-resolved generating function. -/
theorem currentGenVec_succ [Fintype S] (M : Matrix S S ℝ) (qInt : S → S → ℤ) (P : ℕ → S → ℤ → ℝ)
    (lam : ℝ) (t : ℕ) (hsum : ∀ c', Summable fun Q : ℤ ↦ Real.exp (lam * (Q : ℝ)) * P t c' Q)
    (hstep : ∀ c Q, P (t + 1) c Q = ∑ c', M c c' * P t c' (Q - qInt c c')) :
    currentGenVec P lam (t + 1) =
      tiltedMatrix M (fun c' c ↦ (qInt c' c : ℝ)) lam *ᵥ currentGenVec P lam t :=
  (currentGenVec_step_aux M qInt P lam t hsum hstep).2
/-- **Iterated tilted Master equation** from summability at `t = 0`. -/
theorem currentGenVec_eq_pow_mulVec [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)
    (qInt : S → S → ℤ) (P : ℕ → S → ℤ → ℝ) (lam : ℝ)
    (hsum₀ : ∀ c, Summable fun Q : ℤ ↦ Real.exp (lam * (Q : ℝ)) * P 0 c Q)
    (hstep : ∀ t c Q, P (t + 1) c Q = ∑ c', M c c' * P t c' (Q - qInt c c')) (t : ℕ) :
    currentGenVec P lam t =
      (tiltedMatrix M (fun c' c ↦ (qInt c' c : ℝ)) lam ^ t) *ᵥ currentGenVec P lam 0 := by
  let M_lam := tiltedMatrix M (fun c' c ↦ (qInt c' c : ℝ)) lam
  suffices ∀ n, (∀ c, Summable fun Q : ℤ ↦ Real.exp (lam * (Q : ℝ)) * P n c Q) ∧
      currentGenVec P lam n = (M_lam ^ n) *ᵥ currentGenVec P lam 0 from (this t).2
  intro n; induction n with
  | zero => exact ⟨hsum₀, by simp⟩
  | succ n ih =>
      obtain ⟨hsn1, hstepn⟩ := currentGenVec_step_aux M qInt P lam n ih.1 (hstep n)
      exact ⟨hsn1, by dsimp [M_lam]; rw [hstepn, ih.2, pow_succ', Matrix.mulVec_mulVec]⟩
/-- **Continuous-time tilted Master derivative** of `exp (s • tiltedMatrix M q lam) *ᵥ p₀`. -/
theorem hasDerivAt_exp_smul_tiltedMatrix_mulVec [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)
    (q : S → S → ℝ) (lam : ℝ) (p₀ : S → ℝ) (t : ℝ) (c : S) :
    HasDerivAt (fun s ↦ (NormedSpace.exp (s • tiltedMatrix M q lam) *ᵥ p₀) c)
      ((tiltedMatrix M q lam *ᵥ (NormedSpace.exp (t • tiltedMatrix M q lam) *ᵥ p₀)) c) t :=
  hasDerivAt_exp_smul_mulVec (tiltedMatrix M q lam) p₀ t c

/-- **Discrete-time scaled cumulant generating function** `μ(λ) = log (perronRoot (M_λ))`. -/
noncomputable def discreteTiltedCGF [Fintype S] (M : Matrix S S ℝ) (q : S → S → ℝ) (lam : ℝ) : ℝ :=
  Real.log (Matrix.perronRoot (tiltedMatrix M q lam))
theorem discreteTiltedCGF_def [Fintype S] (M : Matrix S S ℝ) (q : S → S → ℝ) (lam : ℝ) :
    discreteTiltedCGF M q lam = Real.log (Matrix.perronRoot (tiltedMatrix M q lam)) := rfl
/-- **Perron–Frobenius scaled CGF limit** for primitive `tiltedMatrix M q lam`. -/
theorem tendsto_discreteTiltedCGF [Fintype S] [DecidableEq S] [Nonempty S] {M : Matrix S S ℝ}
    {q : S → S → ℝ} {lam : ℝ} (hprim : (tiltedMatrix M q lam).IsPrimitive) {p₀ : S → ℝ}
    (hp₀_nn : ∀ c, 0 ≤ p₀ c) (hp₀_pos : ∃ c, 0 < p₀ c) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * Real.log (∑ c, (((tiltedMatrix M q lam) ^ t) *ᵥ p₀) c))
      atTop (𝓝 (discreteTiltedCGF M q lam)) := by
  let A := tiltedMatrix M q lam
  let r := A.perronRoot
  have hA_irr : A.IsIrreducible := hprim.isIrreducible
  have hA_nn : A.IsEntrywiseNonneg := fun i j ↦ hA_irr.1 i j
  have hAT_irr : Aᵀ.IsIrreducible := hA_irr.transpose
  obtain ⟨r', hr', w, hw_pos, hATw⟩ := hAT_irr.exists_mulVec_eq_smul
  obtain ⟨r₁, hr₁, v, hv_pos, hAv⟩ := hA_irr.exists_mulVec_eq_smul
  have hr_eq : r = r₁ := Matrix.perronRoot_eq_of_isIrreducible_mulVec hA_irr hr₁.le hv_pos hAv
  have hwv_pos : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw_pos i) (hv_pos i)) Finset.univ_nonempty
  have hr'_eq : r' = r := by
    have hmul : r' * (w ⬝ᵥ v) = r₁ * (w ⬝ᵥ v) := by
      calc r' * (w ⬝ᵥ v) = (r' • w) ⬝ᵥ v := by simp [dotProduct, Finset.mul_sum, mul_assoc]
        _ = (Aᵀ *ᵥ w) ⬝ᵥ v := by rw [hATw]
        _ = w ⬝ᵥ (A *ᵥ v) := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = w ⬝ᵥ (r₁ • v) := by rw [hAv]
        _ = r₁ * (w ⬝ᵥ v) := by simp [dotProduct, Finset.mul_sum, mul_left_comm]
    exact hr_eq.symm ▸ mul_right_cancel₀ hwv_pos.ne' hmul
  have hr : 0 < r := hr'_eq ▸ hr'
  have hATw' : Aᵀ *ᵥ w = r • w := hr'_eq ▸ hATw
  have hATpow : ∀ t : ℕ, (Aᵀ ^ t) *ᵥ w = r ^ t • w := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hATw', smul_smul, pow_succ]
  have hweighted : ∀ t : ℕ, ∑ c, w c * ((A ^ t) *ᵥ p₀) c = r ^ t * (w ⬝ᵥ p₀) := fun t ↦ by
    calc ∑ c, w c * ((A ^ t) *ᵥ p₀) c
        = w ⬝ᵥ ((A ^ t) *ᵥ p₀) := rfl
      _ = ((A ^ t)ᵀ *ᵥ w) ⬝ᵥ p₀ := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = ((Aᵀ ^ t) *ᵥ w) ⬝ᵥ p₀ := by rw [Matrix.transpose_pow]
      _ = (r ^ t • w) ⬝ᵥ p₀ := by rw [hATpow t]
      _ = r ^ t * (w ⬝ᵥ p₀) := by simp [dotProduct, Finset.mul_sum, mul_assoc]
  obtain ⟨c₀, hc₀⟩ := hp₀_pos
  have hK : 0 < w ⬝ᵥ p₀ :=
    Finset.sum_pos' (fun c _ ↦ mul_nonneg (hw_pos c).le (hp₀_nn c))
      ⟨c₀, Finset.mem_univ c₀, mul_pos (hw_pos c₀) hc₀⟩
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  let wMax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff _).mpr fun c _ ↦ hw_pos c
  have hwMax_pos : 0 < wMax := (Finset.lt_sup'_iff _).mpr ⟨c₀, Finset.mem_univ c₀, hw_pos c₀⟩
  have hbounds : ∀ t : ℕ,
      r ^ t * ((w ⬝ᵥ p₀) / wMax) ≤ ∑ c, ((A ^ t) *ᵥ p₀) c ∧
      ∑ c, ((A ^ t) *ᵥ p₀) c ≤ r ^ t * ((w ⬝ᵥ p₀) / wMin) := fun t ↦ by
    have hnn : ∀ c, 0 ≤ ((A ^ t) *ᵥ p₀) c := (hA_nn.pow t).mulVec_nonneg hp₀_nn
    have hlo : wMin * ∑ c, ((A ^ t) *ᵥ p₀) c ≤ r ^ t * (w ⬝ᵥ p₀) := by
      rw [← hweighted t, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ c)) (hnn c)
    have hhi : r ^ t * (w ⬝ᵥ p₀) ≤ wMax * ∑ c, ((A ^ t) *ᵥ p₀) c := by
      rw [← hweighted t, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' w (Finset.mem_univ c)) (hnn c)
    constructor
    · rw [← mul_div_assoc, div_le_iff₀ hwMax_pos]; linarith
    · rw [← mul_div_assoc, le_div_iff₀ hwMin_pos]; linarith
  have hlim_lo : Tendsto (fun t : ℕ ↦ Real.log r + (t : ℝ)⁻¹ * Real.log ((w ⬝ᵥ p₀) / wMax))
      atTop (𝓝 (Real.log r)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log ((w ⬝ᵥ p₀) / wMax)))
  have hlim_hi : Tendsto (fun t : ℕ ↦ Real.log r + (t : ℝ)⁻¹ * Real.log ((w ⬝ᵥ p₀) / wMin))
      atTop (𝓝 (Real.log r)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log ((w ⬝ᵥ p₀) / wMin)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo_pos : 0 < r ^ t * ((w ⬝ᵥ p₀) / wMax) :=
      mul_pos (pow_pos hr t) (div_pos hK hwMax_pos)
    have hlog := Real.log_le_log hlo_pos (hbounds t).1
    rw [Real.log_mul (pow_pos hr t).ne' (div_pos hK hwMax_pos).ne', Real.log_pow] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht_pos.le)
    rw [mul_add, inv_mul_cancel_left₀ ht_pos.ne'] at hmul
    exact hmul
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo_pos : 0 < ∑ c, ((A ^ t) *ᵥ p₀) c :=
      lt_of_lt_of_le (mul_pos (pow_pos hr t) (div_pos hK hwMax_pos)) (hbounds t).1
    have hlog := Real.log_le_log hlo_pos (hbounds t).2
    rw [Real.log_mul (pow_pos hr t).ne' (div_pos hK hwMin_pos).ne', Real.log_pow] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht_pos.le)
    rw [mul_add, inv_mul_cancel_left₀ ht_pos.ne'] at hmul
    exact hmul

/-- **Finite-space cumulant generating function** `log (∑ ω, p ω * exp (λ * Q ω))`. -/
noncomputable def finiteCGF {Ω : Type*} [Fintype Ω] (p Q : Ω → ℝ) (lam : ℝ) : ℝ :=
  Real.log (∑ ω : Ω, p ω * Real.exp (lam * Q ω))
theorem finiteCGF_def {Ω : Type*} [Fintype Ω] (p Q : Ω → ℝ) (lam : ℝ) :
    finiteCGF p Q lam = Real.log (∑ ω : Ω, p ω * Real.exp (lam * Q ω)) := rfl
private lemma hasDerivAt_mgf {Ω : Type*} [Fintype Ω] (p Q : Ω → ℝ) (lam : ℝ) :
    HasDerivAt (fun x ↦ ∑ ω : Ω, p ω * Real.exp (x * Q ω))
      (∑ ω : Ω, p ω * Q ω * Real.exp (lam * Q ω)) lam := by
  have hterm : ∀ ω ∈ (Finset.univ : Finset Ω), HasDerivAt (fun x ↦ p ω * Real.exp (x * Q ω))
      (p ω * (Real.exp (lam * Q ω) * (1 * Q ω))) lam :=
    fun ω _ ↦ (((hasDerivAt_id lam).mul_const (Q ω)).exp).const_mul (p ω)
  exact (HasDerivAt.fun_sum hterm).congr_deriv (Finset.sum_congr rfl fun ω _ ↦ by ring)
/-- **First cumulant (mean) from the CGF derivative at `0`** under `∑ ω, p ω = 1`. -/
theorem hasDerivAt_finiteCGF_zero {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∑ ω, p ω = 1)
    (Q : Ω → ℝ) : HasDerivAt (finiteCGF p Q) (∑ ω, p ω * Q ω) 0 := by
  have hZ0 : (∑ ω, p ω * Real.exp (0 * Q ω)) = 1 := by simpa using hp
  refine ((hasDerivAt_mgf p Q 0).log (by rw [hZ0]; exact one_ne_zero)).congr_deriv ?_
  rw [hZ0, div_one]; exact Finset.sum_congr rfl fun ω _ ↦ by simp
/-- **Second cumulant (variance) from the second CGF derivative at `0`** under `∑ ω, p ω = 1`. -/
theorem hasDerivAt_deriv_finiteCGF_zero {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∑ ω, p ω = 1) (Q : Ω → ℝ) :
    HasDerivAt (deriv (finiteCGF p Q)) (∑ ω, p ω * Q ω ^ 2 - (∑ ω, p ω * Q ω) ^ 2) 0 := by
  let Z : ℝ → ℝ := fun x ↦ ∑ ω, p ω * Real.exp (x * Q ω)
  let Z' : ℝ → ℝ := fun x ↦ ∑ ω, p ω * Q ω * Real.exp (x * Q ω)
  have hZ0 : Z 0 = 1 := by simpa [Z] using hp
  have hdZ : ∀ x, HasDerivAt Z (Z' x) x := hasDerivAt_mgf p Q
  have hdZ' : HasDerivAt Z' (∑ ω, p ω * Q ω ^ 2) 0 := by
    simpa [Z', sq, mul_assoc] using hasDerivAt_mgf (fun ω ↦ p ω * Q ω) Q 0
  have heq : deriv (finiteCGF p Q) =ᶠ[𝓝 0] fun x ↦ Z' x / Z x := by
    filter_upwards [(hdZ 0).continuousAt.eventually_ne (by rw [hZ0]; exact one_ne_zero)] with x hx
    exact ((hdZ x).log hx).deriv
  refine ((hdZ'.div (hdZ 0) (by rw [hZ0]; exact one_ne_zero)).congr_of_eventuallyEq
    heq).congr_deriv (by simp only [Z', hZ0, zero_mul, Real.exp_zero, mul_one]; ring)

/-! ### Section 3.3: Legendre Transform and Affine-Involutive Symmetry -/

/-- **Extended-real current rate function** `I(q) = ⨆ λ, (λ * q - μ(λ))`. -/
noncomputable def currentRateEReal (μ : ℝ → ℝ) (q : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun lam ↦ (μ lam : EReal)) q
theorem currentRateEReal_def (μ : ℝ → ℝ) (q : ℝ) : currentRateEReal μ q =
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun lam ↦ (μ lam : EReal)) q := rfl
theorem currentRateEReal_apply (μ : ℝ → ℝ) (q : ℝ) :
    currentRateEReal μ q = ⨆ lam : ℝ, ((lam * q - μ lam : ℝ) : EReal) := by
  rw [currentRateEReal_def, TauCeti.fenchelConjugate_apply]
  exact iSup_congr fun lam ↦ by simp [EReal.coe_sub]
theorem currentRateEReal_ne_bot (μ : ℝ → ℝ) (q : ℝ) : currentRateEReal μ q ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) (x := 0) (EReal.coe_ne_top (μ 0)) q
/-- **Real-valued current large-deviation rate function** `I(q) = sSup {λ * q - μ(λ) | λ : ℝ}`. -/
noncomputable def currentRate (μ : ℝ → ℝ) (q : ℝ) : ℝ :=
  sSup (Set.range fun lam : ℝ ↦ lam * q - μ lam)
theorem currentRate_def (μ : ℝ → ℝ) (q : ℝ) :
    currentRate μ q = sSup (Set.range fun lam : ℝ ↦ lam * q - μ lam) := rfl
/-- When `λ ↦ λ * q - μ(λ)` is bounded above, `(currentRate μ q : EReal) = currentRateEReal μ q`. -/
theorem coe_currentRate_eq_currentRateEReal {μ : ℝ → ℝ} {q : ℝ}
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * q - μ lam)) :
    (currentRate μ q : EReal) = currentRateEReal μ q := by
  have hsub (lam : ℝ) : ((lam * q - μ lam : ℝ) : EReal) ≤ currentRateEReal μ q := by
    rw [currentRateEReal_apply]; exact le_iSup (fun x : ℝ ↦ ((x * q - μ x : ℝ) : EReal)) lam
  have hle : currentRateEReal μ q ≤ (currentRate μ q : EReal) := by
    rw [currentRateEReal_apply]
    exact iSup_le fun lam ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨lam, rfl⟩)
  refine le_antisymm ?_ hle
  have hnb := currentRateEReal_ne_bot μ q; generalize hz : currentRateEReal μ q = z at hle hnb
  induction z with
  | bot => exact (hnb rfl).elim
  | coe r =>
      rw [EReal.coe_le_coe_iff, currentRate_def]; refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨lam, rfl⟩; have hlam := hsub lam; rw [hz, EReal.coe_le_coe_iff] at hlam; exact hlam
  | top => simp at hle
/-- Guarded Fenchel–Young lower bound `lam * q - μ lam ≤ currentRate μ q` under `BddAbove`. -/
theorem sub_le_currentRate {μ : ℝ → ℝ} {q : ℝ}
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * q - μ lam)) (lam : ℝ) :
    lam * q - μ lam ≤ currentRate μ q := le_csSup hbdd ⟨lam, rfl⟩
/-- If `μ 0 ≤ 0` and `λ ↦ λ * q - μ(λ)` is bounded above, then `0 ≤ currentRate μ q`. -/
theorem currentRate_nonneg_of_zero {μ : ℝ → ℝ} (hμ0 : μ 0 ≤ 0) {q : ℝ}
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * q - μ lam)) : 0 ≤ currentRate μ q := by
  linarith [sub_le_currentRate hbdd 0]
/-- **Affine-involutive rate symmetry in `EReal`**: `currentRateEReal μ (-q) = I(q) + c * q`. -/
theorem currentRateEReal_neg_eq_add {μ : ℝ → ℝ} {c : ℝ}
    (hsym : ∀ lam : ℝ, μ lam = μ (-lam - c)) (q : ℝ) :
    currentRateEReal μ (-q) = currentRateEReal μ q + ((c * q : ℝ) : EReal) := by
  let e : ℝ ≃ ℝ := ⟨fun lam ↦ -lam - c, fun lam ↦ -lam - c, fun _ ↦ by ring, fun _ ↦ by ring⟩
  rw [currentRateEReal_apply, ← e.iSup_comp]
  have hterm (lam : ℝ) : ((e lam * (-q) - μ (e lam) : ℝ) : EReal) =
      ((lam * q - μ lam : ℝ) : EReal) - ((-(c * q) : ℝ) : EReal) := by
    simp only [e, Equiv.coe_fn_mk, ← hsym lam, ← EReal.coe_sub]; congr 1; ring
  simp_rw [hterm]
  rw [EReal.iSup_sub_coe, ← currentRateEReal_apply, sub_eq_add_neg, ← EReal.coe_neg, neg_neg]
/-- Upper boundedness of `λ ↦ λ * q - μ(λ)` transfers automatically to `-q` under symmetry. -/
theorem bddAbove_neg_of_symm {μ : ℝ → ℝ} {c q : ℝ} (hsym : ∀ lam : ℝ, μ lam = μ (-lam - c))
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * q - μ lam)) :
    BddAbove (Set.range fun lam : ℝ ↦ lam * (-q) - μ lam) := by
  obtain ⟨B, hB⟩ := hbdd; refine ⟨B + c * q, ?_⟩; rintro _ ⟨lam, rfl⟩
  have hid : lam * (-q) - μ lam = ((-lam - c) * q - μ (-lam - c)) + c * q := by
    rw [← hsym lam]; ring
  linarith [hB ⟨-lam - c, rfl⟩]
/-- **Affine-involutive rate symmetry in `ℝ`**: `currentRate μ (-q) = currentRate μ q + c * q`. -/
theorem currentRate_neg_eq_add {μ : ℝ → ℝ} {c q : ℝ} (hsym : ∀ lam : ℝ, μ lam = μ (-lam - c))
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * q - μ lam)) :
    currentRate μ (-q) = currentRate μ q + c * q := by
  apply EReal.coe_eq_coe_iff.mp
  rw [coe_currentRate_eq_currentRateEReal (bddAbove_neg_of_symm hsym hbdd),
    currentRateEReal_neg_eq_add hsym q, ← coe_currentRate_eq_currentRateEReal hbdd, EReal.coe_add]

/-! ### Section 4: The Fluctuation Theorem, Entropy Production, and Two-Bath Identities -/

private lemma perronRoot_transpose_eq [Fintype S] (A : Matrix S S ℝ) :
    Matrix.perronRoot Aᵀ = Matrix.perronRoot A := by
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def, hmap, Matrix.spectralRadius_transpose]
/-- **Lebowitz–Spohn entropy increment** `s(c', c) = log (M(c', c) / M(c, c'))`. -/
noncomputable def entropyIncrement (M : Matrix S S ℝ) (c' c : S) : ℝ :=
  Real.log (M c' c / M c c')
theorem entropyIncrement_def (M : Matrix S S ℝ) (c' c : S) :
    entropyIncrement M c' c = Real.log (M c' c / M c c') := rfl
/-- Antisymmetry of `entropyIncrement` under transition reversal (`0 < M c' c, 0 < M c c'`). -/
theorem entropyIncrement_swap {M : Matrix S S ℝ} {c' c : S}
    (hc'c : 0 < M c' c) (hcc' : 0 < M c c') :
    entropyIncrement M c c' = -entropyIncrement M c' c := by
  rw [entropyIncrement_def, entropyIncrement_def, Real.log_div hcc'.ne' hc'c.ne',
    Real.log_div hc'c.ne' hcc'.ne']; ring
/-- **Power form of the entropy-tilted matrix**: `M c' c ^ (1 + lam) * M c c' ^ (-lam)`. -/
theorem tiltedMatrix_entropyIncrement_apply_of_pos {M : Matrix S S ℝ} {c' c : S}
    (hc'c : 0 < M c' c) (hcc' : 0 < M c c') (lam : ℝ) :
    tiltedMatrix M (entropyIncrement M) lam c' c = M c' c ^ (1 + lam) * M c c' ^ (-lam) := by
  have hM : M c' c = Real.exp (Real.log (M c' c)) := (Real.exp_log hc'c).symm
  rw [tiltedMatrix_apply, entropyIncrement_def, Real.log_div hc'c.ne' hcc'.ne',
    Real.rpow_def_of_pos hc'c, Real.rpow_def_of_pos hcc', ← Real.exp_add]
  conv_lhs => arg 2; rw [hM]
  rw [← Real.exp_add]; congr 1; ring
/-- **Transpose symmetry of the entropy-tilted matrix**: `M_λ = (M_{-λ - 1})ᵀ`. -/
theorem tiltedMatrix_entropyIncrement_eq_transpose {M : Matrix S S ℝ}
    (hnn : ∀ c' c, 0 ≤ M c' c) (hsupp : ∀ c' c, M c' c = 0 ↔ M c c' = 0) (lam : ℝ) :
    tiltedMatrix M (entropyIncrement M) lam =
      (tiltedMatrix M (entropyIncrement M) (-lam - 1))ᵀ := by
  ext c' c; rw [Matrix.transpose_apply]; by_cases h0 : M c' c = 0
  · simp [tiltedMatrix_apply, h0, (hsupp c' c).mp h0]
  · have hc'c := lt_of_le_of_ne (hnn c' c) (Ne.symm h0)
    have hcc' := lt_of_le_of_ne (hnn c c') (Ne.symm fun h ↦ h0 ((hsupp c' c).mpr h))
    rw [tiltedMatrix_entropyIncrement_apply_of_pos hc'c hcc' lam,
      tiltedMatrix_entropyIncrement_apply_of_pos hcc' hc'c (-lam - 1),
      show 1 + (-lam - 1) = -lam by ring, show -(-lam - 1) = 1 + lam by ring, mul_comm]
/-- **Lebowitz–Spohn Fluctuation Theorem for the scaled CGF**: `μ(λ) = μ(-λ - 1)`. -/
theorem discreteTiltedCGF_entropyIncrement_symm [Fintype S] {M : Matrix S S ℝ}
    (hnn : ∀ c' c, 0 ≤ M c' c) (hsupp : ∀ c' c, M c' c = 0 ↔ M c c' = 0) (lam : ℝ) :
    discreteTiltedCGF M (entropyIncrement M) lam =
      discreteTiltedCGF M (entropyIncrement M) (-lam - 1) := by
  rw [discreteTiltedCGF_def, discreteTiltedCGF_def,
    tiltedMatrix_entropyIncrement_eq_transpose hnn hsupp lam, perronRoot_transpose_eq]
/-- **Extended-real rate-function Fluctuation Theorem**: `I(s) = I(-s) - s` in `EReal`. -/
theorem currentRateEReal_entropyIncrement_symm [Fintype S] {M : Matrix S S ℝ}
    (hnn : ∀ c' c, 0 ≤ M c' c) (hsupp : ∀ c' c, M c' c = 0 ↔ M c c' = 0) (s : ℝ) :
    currentRateEReal (discreteTiltedCGF M (entropyIncrement M)) s =
      currentRateEReal (discreteTiltedCGF M (entropyIncrement M)) (-s) - (s : EReal) := by
  have hsym := currentRateEReal_neg_eq_add (discreteTiltedCGF_entropyIncrement_symm hnn hsupp) s
  rw [one_mul] at hsym; exact (EReal.sub_coe_eq_iff_eq_add_coe.mpr hsym).symm
/-- **Real rate-function Fluctuation Theorem**: `I(s) = I(-s) - s` under `BddAbove`. -/
theorem currentRate_entropyIncrement_symm [Fintype S] {M : Matrix S S ℝ}
    (hnn : ∀ c' c, 0 ≤ M c' c) (hsupp : ∀ c' c, M c' c = 0 ↔ M c c' = 0) {s : ℝ}
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦
      lam * s - discreteTiltedCGF M (entropyIncrement M) lam)) :
    currentRate (discreteTiltedCGF M (entropyIncrement M)) s =
      currentRate (discreteTiltedCGF M (entropyIncrement M)) (-s) - s := by
  linarith [currentRate_neg_eq_add (discreteTiltedCGF_entropyIncrement_symm hnn hsupp) hbdd]
/-- **Single-bath detailed-balance entropy increment** `(E c - E c') / T`. -/
theorem entropyIncrement_eq_div_of_hasDetailedBalance {M : Matrix S S ℝ} {E : S → ℝ} {T : ℝ}
    (hdb : HasDetailedBalance M E (1 / T)) (hT : T ≠ 0) {c' c : S}
    (hc'c : 0 < M c' c) (hcc' : 0 < M c c') : entropyIncrement M c' c = (E c - E c') / T := by
  have hlog := congrArg Real.log (hdb c c')
  rw [Real.log_mul hc'c.ne' (Real.exp_pos _).ne', Real.log_mul hcc'.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at hlog
  rw [entropyIncrement_def, Real.log_div hc'c.ne' hcc'.ne']; field_simp at hlog ⊢; linarith
/-- **Second Law from the Fluctuation Theorem**: `I (-sStar) = sStar` and `0 ≤ sStar`. -/
theorem secondLaw_of_fluctuation_symm {I : ℝ → ℝ} (hnn : ∀ s, 0 ≤ I s)
    (hft : ∀ s, I s = I (-s) - s) {sStar : ℝ} (hsStar : I sStar = 0) :
    I (-sStar) = sStar ∧ 0 ≤ sStar ∧ (sStar ≠ 0 → 0 < I (-sStar)) := by
  have heq : I (-sStar) = sStar := by linarith [hft sStar]
  have hge : 0 ≤ sStar := by linarith [hnn (-sStar)]
  exact ⟨heq, hge, fun hne ↦ by rw [heq]; exact lt_of_le_of_ne hge hne.symm⟩

/-- **Stationary entropy production rate** for transition matrix `M` and state vector `p`. -/
noncomputable def stationaryEntropyRate [Fintype S] (M : Matrix S S ℝ) (p : S → ℝ) : ℝ :=
  ∑ c, ∑ c', M c c' * p c' * Real.log (M c c' / M c' c)
theorem stationaryEntropyRate_def [Fintype S] (M : Matrix S S ℝ) (p : S → ℝ) :
    stationaryEntropyRate M p = ∑ c, ∑ c', M c c' * p c' * Real.log (M c c' / M c' c) := rfl
/-- **Stationary telescopic log-ratio identity** for `IsColStochastic M` and `M *ᵥ p = p`. -/
theorem sum_stationary_log_ratio_eq_zero [Fintype S] {M : Matrix S S ℝ} (hM : IsColStochastic M)
    {p : S → ℝ} (hp_stat : M *ᵥ p = p) (hp_pos : ∀ c, 0 < p c) :
    ∑ c, ∑ c', M c c' * p c' * Real.log (p c' / p c) = 0 := by
  have hsplit (c c' : S) : M c c' * p c' * Real.log (p c' / p c) =
      M c c' * (p c' * Real.log (p c')) - (M c c' * p c') * Real.log (p c) := by
    rw [Real.log_div (hp_pos c').ne' (hp_pos c).ne']; ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : (∑ c, ∑ c', M c c' * (p c' * Real.log (p c'))) = ∑ c', p c' * Real.log (p c') := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c' _ ↦ by
      rw [← Finset.sum_mul, hM.sum_col c', one_mul]
  have h2 : (∑ c, ∑ c', (M c c' * p c') * Real.log (p c)) = ∑ c, p c * Real.log (p c) :=
    Finset.sum_congr rfl fun c _ ↦ by
      rw [← Finset.sum_mul]; exact congrArg (· * Real.log (p c)) (congrFun hp_stat c)
  rw [h1, h2, sub_self]
/-- **Schnakenberg symmetrized entropy production formula**. -/
theorem stationaryEntropyRate_eq_half_sum [Fintype S] {M : Matrix S S ℝ} (hM : IsColStochastic M)
    (hsupp : ∀ c' c, M c' c = 0 ↔ M c c' = 0) {p : S → ℝ} (hp_stat : M *ᵥ p = p)
    (hp_pos : ∀ c, 0 < p c) : stationaryEntropyRate M p = (1 / 2 : ℝ) * ∑ c, ∑ c',
      (M c c' * p c' - M c' c * p c) * Real.log ((M c c' * p c') / (M c' c * p c)) := by
  let J : S → S → ℝ := fun c c' ↦ M c c' * p c'
  have hflux : stationaryEntropyRate M p = ∑ c, ∑ c', J c c' * Real.log (J c c' / J c' c) := by
    rw [← add_zero (stationaryEntropyRate M p),
      ← sum_stationary_log_ratio_eq_zero hM hp_stat hp_pos, stationaryEntropyRate_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_; by_cases h0 : M c c' = 0
    · simp [J, h0]
    · have hp1 := div_pos (lt_of_le_of_ne (hM.entry_nonneg c c') (Ne.symm h0))
        (lt_of_le_of_ne (hM.entry_nonneg c' c) (Ne.symm fun h ↦ h0 ((hsupp c c').mpr h)))
      simp only [J]
      rw [← mul_add, ← Real.log_mul hp1.ne' (div_pos (hp_pos c') (hp_pos c)).ne', div_mul_div_comm]
  rw [hflux]
  have hswap : (∑ c, ∑ c', J c c' * Real.log (J c c' / J c' c)) =
      ∑ c, ∑ c', J c' c * Real.log (J c' c / J c c') := Finset.sum_comm
  have hdouble : 2 * (∑ c, ∑ c', J c c' * Real.log (J c c' / J c' c)) =
      ∑ c, ∑ c', (J c c' - J c' c) * Real.log (J c c' / J c' c) := by
    rw [two_mul]; nth_rw 2 [hswap]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c' _ ↦ by rw [← inv_div (J c c') (J c' c), Real.log_inv]; ring
  linarith
private lemma schnakenberg_term [Fintype S] {M : Matrix S S ℝ} (hM : IsColStochastic M)
    (hsupp : ∀ c' c, M c' c = 0 ↔ M c c' = 0) {p : S → ℝ} (hp_pos : ∀ c, 0 < p c) (c c' : S) :
    0 ≤ (M c c' * p c' - M c' c * p c) * Real.log ((M c c' * p c') / (M c' c * p c)) ∧
      ((M c c' * p c' - M c' c * p c) * Real.log ((M c c' * p c') / (M c' c * p c)) = 0 ↔
        M c c' * p c' = M c' c * p c) := by
  by_cases h0 : M c c' = 0
  · simp [h0, (hsupp c c').mp h0]
  · have hx := mul_pos (lt_of_le_of_ne (hM.entry_nonneg c c') (Ne.symm h0)) (hp_pos c')
    have hy := mul_pos (lt_of_le_of_ne (hM.entry_nonneg c' c)
      (Ne.symm fun h ↦ h0 ((hsupp c c').mpr h))) (hp_pos c)
    rcases lt_trichotomy (M c c' * p c') (M c' c * p c) with hlt | heq | hgt
    · have hp := mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
        (Real.log_neg (div_pos hx hy) ((div_lt_one hy).mpr hlt))
      exact ⟨hp.le, ⟨fun hz ↦ absurd hz hp.ne', fun he ↦ absurd he hlt.ne⟩⟩
    · simp [heq]
    · have hp := mul_pos (sub_pos.mpr hgt) (Real.log_pos ((one_lt_div hy).mpr hgt))
      exact ⟨hp.le, ⟨fun hz ↦ absurd hz hp.ne', fun he ↦ absurd he hgt.ne'⟩⟩
/-- **Nonnegativity of stationary entropy production**: `0 ≤ stationaryEntropyRate M p`. -/
theorem stationaryEntropyRate_nonneg [Fintype S] {M : Matrix S S ℝ} (hM : IsColStochastic M)
    (hsupp : ∀ c' c, M c' c = 0 ↔ M c c' = 0) {p : S → ℝ} (hp_stat : M *ᵥ p = p)
    (hp_pos : ∀ c, 0 < p c) : 0 ≤ stationaryEntropyRate M p := by
  rw [stationaryEntropyRate_eq_half_sum hM hsupp hp_stat hp_pos]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun c' _ ↦
    (schnakenberg_term hM hsupp hp_pos c c').1)
/-- **Equilibrium characterization**: `stationaryEntropyRate M p = 0` iff detailed balance holds. -/
theorem stationaryEntropyRate_eq_zero_iff [Fintype S] {M : Matrix S S ℝ} (hM : IsColStochastic M)
    (hsupp : ∀ c' c, M c' c = 0 ↔ M c c' = 0) {p : S → ℝ} (hp_stat : M *ᵥ p = p)
    (hp_pos : ∀ c, 0 < p c) :
    stationaryEntropyRate M p = 0 ↔ ∀ c c', M c c' * p c' = M c' c * p c := by
  rw [stationaryEntropyRate_eq_half_sum hM hsupp hp_stat hp_pos, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ Finset.sum_nonneg fun c' _ ↦
      (schnakenberg_term hM hsupp hp_pos c c').1]
  refine ⟨fun h c c' ↦ ?_, fun h c _ ↦ Finset.sum_eq_zero fun c' _ ↦
    (schnakenberg_term hM hsupp hp_pos c c').2.mpr (h c c')⟩
  have hc := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    (schnakenberg_term hM hsupp hp_pos c x).1).mp (h c (Finset.mem_univ c))
  exact (schnakenberg_term hM hsupp hp_pos c c').2.mp (hc c' (Finset.mem_univ c'))

/-! ### Section 4.3: Bounded-Difference CGF Equivalence and Two-Bath Fluctuation Identities -/

/-- **Time-rescaled bounded-difference CGF bound** under `|S ω - κ * Q ω| ≤ B` and `0 < t`. -/
theorem abs_inv_mul_finiteCGF_sub_le_of_bounded_diff {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_pos : ∃ ω, 0 < p ω) {S Q : Ω → ℝ} {κ B t : ℝ} (ht : 0 < t)
    (hbound : ∀ ω, |S ω - κ * Q ω| ≤ B) (lam : ℝ) :
    |t⁻¹ * finiteCGF p S lam - t⁻¹ * finiteCGF p Q (lam * κ)| ≤ |lam| * B / t := by
  obtain ⟨ω₀, hω₀⟩ := hp_pos
  have hpos (X : Ω → ℝ) (x : ℝ) : 0 < ∑ ω, p ω * Real.exp (x * X ω) :=
    Finset.sum_pos' (fun ω _ ↦ mul_nonneg (hp_nn ω) (Real.exp_pos _).le)
      ⟨ω₀, Finset.mem_univ ω₀, mul_pos hω₀ (Real.exp_pos _)⟩
  have hpwise (ω : Ω) :
      Real.exp (-(|lam| * B)) * (p ω * Real.exp ((lam * κ) * Q ω)) ≤ p ω * Real.exp (lam * S ω) ∧
        p ω * Real.exp (lam * S ω) ≤ Real.exp (|lam| * B) * (p ω * Real.exp ((lam * κ) * Q ω)) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp <|
      calc |lam * S ω - (lam * κ) * Q ω| = |lam| * |S ω - κ * Q ω| := by
            rw [← abs_mul]; congr 1; ring
        _ ≤ |lam| * B := mul_le_mul_of_nonneg_left (hbound ω) (abs_nonneg lam)
    refine ⟨?_, ?_⟩
    · rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hp_nn ω)
    · rw [mul_left_comm (Real.exp (|lam| * B)), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hp_nn ω)
  have hsum_lo : Real.exp (-(|lam| * B)) * (∑ ω, p ω * Real.exp ((lam * κ) * Q ω)) ≤
      ∑ ω, p ω * Real.exp (lam * S ω) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ω _ ↦ (hpwise ω).1
  have hsum_hi : (∑ ω, p ω * Real.exp (lam * S ω)) ≤
      Real.exp (|lam| * B) * (∑ ω, p ω * Real.exp ((lam * κ) * Q ω)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ω _ ↦ (hpwise ω).2
  have hZQ := hpos Q (lam * κ)
  have hlog_lo := Real.log_le_log (mul_pos (Real.exp_pos _) hZQ) hsum_lo
  have hlog_hi := Real.log_le_log (hpos S lam) hsum_hi
  rw [Real.log_mul (Real.exp_pos _).ne' hZQ.ne', Real.log_exp] at hlog_lo hlog_hi
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr ht).le
  rw [finiteCGF_def, finiteCGF_def, abs_le]; exact ⟨by linarith, by linarith⟩
/-- **Two-heat-bath real rate identity**: `I(-q) = I(q) + q * (1 / T₂ - 1 / T₁)`. -/
theorem currentRate_twoHeatBath_symm {μ : ℝ → ℝ} {T₁ T₂ q : ℝ}
    (hsym : ∀ α, μ α = μ (-α - (1 / T₂ - 1 / T₁)))
    (hbdd : BddAbove (Set.range fun α ↦ α * q - μ α)) :
    currentRate μ (-q) = currentRate μ q + q * (1 / T₂ - 1 / T₁) := by
  rw [currentRate_neg_eq_add hsym hbdd, mul_comm]
/-- **Heat-flow direction from high to low temperature**: `0 ≤ qStar * (T₁ - T₂)`. -/
theorem twoHeatBath_typical_current_sign {I : ℝ → ℝ} {T₁ T₂ qStar : ℝ}
    (hnn : ∀ q, 0 ≤ I q) (hsym : ∀ q, I (-q) = I q + q * (1 / T₂ - 1 / T₁))
    (hqStar : I qStar = 0) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) : 0 ≤ qStar * (T₁ - T₂) := by
  have hneg : 0 ≤ qStar * (1 / T₂ - 1 / T₁) := by linarith [hsym qStar, hnn (-qStar)]
  have hid : qStar * (T₁ - T₂) = (qStar * (1 / T₂ - 1 / T₁)) * (T₁ * T₂) := by
    have h1 := hT₁.ne'; have h2 := hT₂.ne'; field_simp
  rw [hid]; exact mul_nonneg hneg (mul_pos hT₁ hT₂).le
/-- **Two-reservoir real chemical-potential rate identity**: `I(-q) = I(q) + q * (μ₁ - μ₂)`. -/
theorem currentRate_twoReservoir_symm {μ : ℝ → ℝ} {μ₁ μ₂ q : ℝ}
    (hsym : ∀ α, μ α = μ (-α - (μ₁ - μ₂))) (hbdd : BddAbove (Set.range fun α ↦ α * q - μ α)) :
    currentRate μ (-q) = currentRate μ q + q * (μ₁ - μ₂) := by
  rw [currentRate_neg_eq_add hsym hbdd, mul_comm]

/-! ### Section 5: Tilted Matrix Powers, Trajectory Weights, Convexity, and Witness -/

/-- **Path-sum expansion of powers of the tilted matrix** `(tiltedMatrix M q lam ^ t) c' c`. -/
theorem tiltedMatrix_pow_apply [Fintype S] [DecidableEq S] (M : Matrix S S ℝ) (q : S → S → ℝ)
    (lam : ℝ) (t : ℕ) (c' c : S) : (tiltedMatrix M q lam ^ t) c' c =
      ∑ ω : {ω : Fin (t + 1) → S // ω 0 = c ∧ ω (Fin.last t) = c'},
        (∏ τ : Fin t, M (ω.1 τ.succ) (ω.1 τ.castSucc)) *
          Real.exp (lam * trajectoryCurrent q ω.1) := by
  induction t generalizing c' with
  | zero =>
      rcases eq_or_ne c' c with rfl | hcc'
      · simp only [pow_zero, Matrix.one_apply_eq]; symm
        exact (Finset.sum_eq_single ⟨fun _ ↦ c', rfl, rfl⟩
          (fun ω _ hne ↦ (hne (Subtype.ext (funext fun i ↦ by fin_cases i; exact ω.2.1))).elim)
          (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
      · simp only [pow_zero, Matrix.one_apply_ne hcc']; symm
        exact Finset.sum_eq_zero fun ω _ ↦ (hcc' (ω.2.2.symm.trans ω.2.1)).elim
  | succ t ih =>
      rw [pow_succ', Matrix.mul_apply]; simp_rw [ih, Finset.mul_sum]
      rw [(Fintype.sum_sigma (f := fun p :
          Σ c'' : S, {ω₀ : Fin (t + 1) → S // ω₀ 0 = c ∧ ω₀ (Fin.last t) = c''} ↦
        tiltedMatrix M q lam c' p.1 * ((∏ τ : Fin t, M (p.2.1 τ.succ) (p.2.1 τ.castSucc)) *
          Real.exp (lam * trajectoryCurrent q p.2.1)))).symm]
      let e : (Σ c'' : S, {ω₀ : Fin (t + 1) → S // ω₀ 0 = c ∧ ω₀ (Fin.last t) = c''}) ≃
          {ω : Fin (t + 2) → S // ω 0 = c ∧ ω (Fin.last (t + 1)) = c'} :=
        { toFun := fun ⟨_, ω₀⟩ ↦ ⟨Fin.snoc ω₀.1 c', by
            change Fin.snoc (α := fun _ ↦ S) ω₀.1 c' (Fin.castSucc 0) = c
            rw [Fin.snoc_castSucc]; exact ω₀.2.1, Fin.snoc_last _ _⟩
          invFun := fun ω ↦ ⟨ω.1 (Fin.castSucc (Fin.last t)),
            ⟨ω.1 ∘ Fin.castSucc, by simp [ω.2.1], rfl⟩⟩
          left_inv := fun ⟨c'', ω₀⟩ ↦ by
            ext1; · dsimp; rw [Fin.snoc_castSucc, ω₀.2.2]
            · ext i; dsimp; rw [Fin.snoc_castSucc]
          right_inv := fun ω ↦ by
            ext i; exact Fin.lastCases (by simp [ω.2.2]) (fun _ ↦ by simp) i }
      rw [← e.sum_comp]; refine Fintype.sum_congr _ _ fun ⟨c'', ω₀⟩ ↦ ?_
      have hprod : (∏ τ : Fin (t + 1), M ((e ⟨c'', ω₀⟩).1 τ.succ) ((e ⟨c'', ω₀⟩).1 τ.castSucc)) =
          (∏ τ : Fin t, M (ω₀.1 τ.succ) (ω₀.1 τ.castSucc)) * M c' c'' := by
        rw [Fin.prod_univ_castSucc]; congr 1
        · exact Finset.prod_congr rfl fun τ _ ↦ by
            dsimp [e]; rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        · dsimp [e]; rw [Fin.snoc_last, Fin.snoc_castSucc, ω₀.2.2]
      have hcur : trajectoryCurrent q (e ⟨c'', ω₀⟩).1 = trajectoryCurrent q ω₀.1 + q c' c'' := by
        rw [trajectoryCurrent_succ, show (e ⟨c'', ω₀⟩).1 ∘ Fin.castSucc = ω₀.1 by
          ext i; dsimp [e]; rw [Fin.snoc_castSucc]]
        dsimp [e]; rw [Fin.snoc_last, Fin.snoc_castSucc, ω₀.2.2]
      rw [hprod, hcur, mul_add, Real.exp_add, tiltedMatrix_apply]; ring

/-- **Endpoint-conditioned trajectory weight** for `t`-step paths from `c` to `c'` at `Q`. -/
noncomputable def condTrajectoryWeight [Fintype S] (M : Matrix S S ℝ) (q : S → S → ℝ) (t : ℕ)
    (c' c : S) (Q : ℝ) : ℝ := by
  classical exact ∑ ω : {ω : Fin (t + 1) → S //
    ω 0 = c ∧ ω (Fin.last t) = c' ∧ trajectoryCurrent q ω = Q},
    ∏ τ : Fin t, M (ω.1 τ.succ) (ω.1 τ.castSucc)
theorem condTrajectoryWeight_def [Fintype S] (M : Matrix S S ℝ) (q : S → S → ℝ) (t : ℕ)
    (c' c : S) (Q : ℝ) : condTrajectoryWeight M q t c' c Q = by
      classical exact ∑ ω : {ω : Fin (t + 1) → S //
        ω 0 = c ∧ ω (Fin.last t) = c' ∧ trajectoryCurrent q ω = Q},
        ∏ τ : Fin t, M (ω.1 τ.succ) (ω.1 τ.castSucc) := rfl
/-- **Trajectory weight supermultiplicativity across intermediate state `cMid`**. -/
theorem condTrajectoryWeight_mul_le [Fintype S] {M : Matrix S S ℝ} (hM : M.IsEntrywiseNonneg)
    (q : S → S → ℝ) (t₁ t₂ : ℕ) (c cMid c' : S) (Q₁ Q₂ : ℝ) :
    condTrajectoryWeight M q t₂ c' cMid Q₂ * condTrajectoryWeight M q t₁ cMid c Q₁ ≤
      condTrajectoryWeight M q (t₁ + t₂) c' c (Q₁ + Q₂) := by
  classical
  let Path (t : ℕ) (a b : S) (Q : ℝ) :=
    {ω : Fin (t + 1) → S // ω 0 = a ∧ ω (Fin.last t) = b ∧ trajectoryCurrent q ω = Q}
  let A₁ := Path t₁ c cMid Q₁; let A₂ := Path t₂ cMid c' Q₂; let A := Path (t₁ + t₂) c c' (Q₁ + Q₂)
  rw [mul_comm, condTrajectoryWeight_def, condTrajectoryWeight_def, condTrajectoryWeight_def,
    Fintype.sum_mul_sum, (Fintype.sum_prod_type (f := fun p : A₁ × A₂ ↦
      (∏ τ₁ : Fin t₁, M (p.1.1 τ₁.succ) (p.1.1 τ₁.castSucc)) *
        (∏ τ₂ : Fin t₂, M (p.2.1 τ₂.succ) (p.2.1 τ₂.castSucc)))).symm]
  let emb : A₁ × A₂ ↪ A :=
    { toFun := fun p ↦ ⟨appendTrajectory p.1.1 p.2.1, by
        have hm : p.1.1 (Fin.last t₁) = p.2.1 0 := p.1.2.2.1.trans p.2.2.1.symm
        obtain ⟨hz, hl, _, _⟩ := appendTrajectory_props p.1.1 p.2.1 hm
        exact ⟨hz.trans p.1.2.1, hl.trans p.2.2.2.1,
          (trajectoryCurrent_append q p.1.1 p.2.1 hm).trans (by rw [p.1.2.2.2, p.2.2.2.2])⟩⟩
      inj' := by
        rintro ⟨ω₁, ω₂⟩ ⟨ω₁', ω₂'⟩ heq; have hfn := congrArg Subtype.val heq; ext1
        · ext k; by_cases hlt : (k : ℕ) < t₁
          · simpa only [appendTrajectory, hlt, ↓reduceDIte] using congrFun hfn ⟨(k : ℕ), by omega⟩
          · rw [show k = Fin.last t₁ by ext; simp; omega, ω₁.2.2.1, ω₁'.2.2.1]
        · ext k; have hk := congrFun hfn ⟨t₁ + (k : ℕ), by omega⟩
          have hnot : ¬ (t₁ + (k : ℕ) < t₁) := by omega
          simp only [appendTrajectory, hnot, ↓reduceDIte] at hk; simpa using hk }
  have hemb (p : A₁ × A₂) : (emb p).1 = appendTrajectory p.1.1 p.2.1 := rfl
  have hterm (p : A₁ × A₂) :
      (∏ τ₁ : Fin t₁, M (p.1.1 τ₁.succ) (p.1.1 τ₁.castSucc)) *
          (∏ τ₂ : Fin t₂, M (p.2.1 τ₂.succ) (p.2.1 τ₂.castSucc)) =
        ∏ τ : Fin (t₁ + t₂), M ((emb p).1 τ.succ) ((emb p).1 τ.castSucc) := by
    obtain ⟨_, _, h1, h2⟩ := appendTrajectory_props p.1.1 p.2.1 (p.1.2.2.1.trans p.2.2.1.symm)
    rw [hemb p, Fin.prod_univ_add]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun τ _ ↦ by rw [(h1 τ).1, (h1 τ).2])
      (Finset.prod_congr rfl fun σ _ ↦ by rw [(h2 σ).1, (h2 σ).2])
  rw [Fintype.sum_congr _ _ hterm, (Finset.sum_map Finset.univ emb
    (fun ω : A ↦ ∏ τ : Fin (t₁ + t₂), M (ω.1 τ.succ) (ω.1 τ.castSucc))).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hM _ _
/-- **Mean-current convex combination inequality for trajectory weights**. -/
theorem condTrajectoryWeight_convex_combo_le [Fintype S] {M : Matrix S S ℝ}
    (hM : M.IsEntrywiseNonneg) (q : S → S → ℝ) {t₁ t₂ : ℕ} (ht : 0 < t₁ + t₂) (c cMid c' : S)
    (q₁ q₂ : ℝ) :
    let α : ℝ := (t₁ : ℝ) / ((t₁ + t₂ : ℕ) : ℝ)
    condTrajectoryWeight M q t₂ c' cMid ((t₂ : ℝ) * q₂) *
        condTrajectoryWeight M q t₁ cMid c ((t₁ : ℝ) * q₁) ≤
      condTrajectoryWeight M q (t₁ + t₂) c' c
        (((t₁ + t₂ : ℕ) : ℝ) * (α * q₁ + (1 - α) * q₂)) := by
  intro α; have ht0 : ((t₁ + t₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [← show (t₁ : ℝ) * q₁ + (t₂ : ℝ) * q₂ = ((t₁ + t₂ : ℕ) : ℝ) * (α * q₁ + (1 - α) * q₂) by
    dsimp [α]; field_simp [ht0]; push_cast; ring]
  exact condTrajectoryWeight_mul_le hM q t₁ t₂ c cMid c' ((t₁ : ℝ) * q₁) ((t₂ : ℝ) * q₂)
/-- **Convexity of the real epigraph of `currentRateEReal μ`** over `ℝ × ℝ`. -/
theorem convex_epigraph_currentRateEReal (μ : ℝ → ℝ) :
    Convex ℝ {p : ℝ × ℝ | currentRateEReal μ p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ) (fun lam ↦ (μ lam : EReal))
/-- **Jensen convexity inequality for `currentRateEReal μ`**. -/
theorem currentRateEReal_convex_le (μ : ℝ → ℝ) {q₁ q₂ α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    currentRateEReal μ (α * q₁ + β * q₂) ≤
      (α : EReal) * currentRateEReal μ q₁ + (β : EReal) * currentRateEReal μ q₂ := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [zero_add] at hαβ; subst hαβ; simp
  · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · rw [add_zero] at hαβ; subst hαβ; simp
    · by_cases htop : currentRateEReal μ q₁ = ⊤ ∨ currentRateEReal μ q₂ = ⊤
      · rw [EReal.coe_mul_add_coe_mul_eq_top hα_pos hβ_pos
          (currentRateEReal_ne_bot μ q₁) (currentRateEReal_ne_bot μ q₂) htop]; exact le_top
      · push Not at htop
        simpa only [smul_eq_mul, EReal.coe_add, EReal.coe_mul,
          EReal.coe_toReal htop.1 (currentRateEReal_ne_bot μ q₁),
          EReal.coe_toReal htop.2 (currentRateEReal_ne_bot μ q₂)] using
          TauCeti.le_coe_of_convex_epigraph (convex_epigraph_currentRateEReal μ)
            htop.1 htop.2 hα hβ hαβ
/-- **Convexity of `currentRate μ`** on `{q | BddAbove (Set.range fun lam ↦ lam * q - μ lam)}`. -/
theorem convexOn_currentRate (μ : ℝ → ℝ) :
    ConvexOn ℝ {q : ℝ | BddAbove (Set.range fun lam ↦ lam * q - μ lam)} (currentRate μ) := by
  have hconv := TauCeti.convexOn_toReal (convex_epigraph_currentRateEReal μ)
    (currentRateEReal_ne_bot μ)
  have hdom : {q : ℝ | currentRateEReal μ q ≠ ⊤} =
      {q : ℝ | BddAbove (Set.range fun lam ↦ lam * q - μ lam)} := by
    ext q; simp only [Set.mem_ofPred_eq]
    refine ⟨fun htop ↦ ⟨(currentRateEReal μ q).toReal, ?_⟩, fun hbdd ↦ ?_⟩
    · rintro _ ⟨lam, rfl⟩
      have hlam : ((lam * q - μ lam : ℝ) : EReal) ≤ currentRateEReal μ q := by
        rw [currentRateEReal_apply]; exact le_iSup (fun x : ℝ ↦ ((x * q - μ x : ℝ) : EReal)) lam
      rwa [← EReal.coe_toReal htop (currentRateEReal_ne_bot μ q), EReal.coe_le_coe_iff] at hlam
    · rw [← coe_currentRate_eq_currentRateEReal hbdd]; exact EReal.coe_ne_top _
  rw [hdom] at hconv; refine hconv.congr fun q hq ↦ ?_
  dsimp only; rw [← coe_currentRate_eq_currentRateEReal hq, EReal.toReal_coe]
/-- **Concrete intended-domain non-vacuity witness on `Fin 3`** with `0 < stationaryEntropyRate`. -/
theorem exists_nonEquilibrium_ring_fluctuation_fin_three :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ),
      IsColStochastic M ∧ (∀ c' c, M c' c = 0 ↔ M c c' = 0) ∧
      M *ᵥ p = p ∧ (∀ c, 0 < p c) ∧ ∑ c, p c = 1 ∧
      (∀ lam, (tiltedMatrix M (entropyIncrement M) lam).IsPrimitive) ∧
      (∀ lam, Tendsto (fun t : ℕ ↦
          (t : ℝ)⁻¹ * Real.log (∑ c, (((tiltedMatrix M (entropyIncrement M) lam) ^ t) *ᵥ p) c))
        atTop (𝓝 (discreteTiltedCGF M (entropyIncrement M) lam))) ∧
      (∀ lam, discreteTiltedCGF M (entropyIncrement M) lam =
        discreteTiltedCGF M (entropyIncrement M) (-lam - 1)) ∧
      0 < stationaryEntropyRate M p := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 4, 1 / 4, 1 / 2], ![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4]]
  let p : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hpos (c' c : Fin 3) : 0 < M c' c := by fin_cases c' <;> fin_cases c <;> norm_num [M]
  have hstoch : IsColStochastic M := ⟨fun c' c ↦ (hpos c' c).le, fun c ↦ by
    fin_cases c <;> norm_num [M, Fin.sum_univ_three]⟩
  have hsupp (c' c : Fin 3) : M c' c = 0 ↔ M c c' = 0 :=
    ⟨fun h ↦ absurd h (hpos c' c).ne', fun h ↦ absurd h (hpos c c').ne'⟩
  have hp_stat : M *ᵥ p = p := by
    ext c; fin_cases c <;> norm_num [M, p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hp_pos (c : Fin 3) : 0 < p c := by norm_num [p]
  have hprim (lam : ℝ) : (tiltedMatrix M (entropyIncrement M) lam).IsPrimitive :=
    ⟨fun c' c ↦ mul_nonneg (Real.exp_pos _).le (hpos c' c).le, 1, zero_lt_one, fun c' c ↦ by
      rw [pow_one, tiltedMatrix_apply]; exact mul_pos (Real.exp_pos _) (hpos c' c)⟩
  have hne0 : stationaryEntropyRate M p ≠ 0 := fun h0 ↦ by
    have hdb := (stationaryEntropyRate_eq_zero_iff hstoch hsupp hp_stat hp_pos).mp h0 1 0
    norm_num [M, p] at hdb
  exact ⟨M, p, hstoch, hsupp, hp_stat, hp_pos, by norm_num [p, Fin.sum_univ_three], hprim,
    fun lam ↦ tendsto_discreteTiltedCGF (hprim lam) (fun c ↦ (hp_pos c).le) ⟨0, hp_pos 0⟩,
    discreteTiltedCGF_entropyIncrement_symm (fun c' c ↦ (hpos c' c).le) hsupp,
    lt_of_le_of_ne (stationaryEntropyRate_nonneg hstoch hsupp hp_stat hp_pos) hne0.symm⟩
end Papers.arxiv_2505_15618
