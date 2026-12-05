module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin K. Edmondson, "Quantum Resource
   Complementarity in Finite-Dimensional Systems", arXiv:2506.11741 (v1),
   https://arxiv.org/abs/2506.11741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Singlet Fraction, Quantum Teleportation Advantage, and Cloning Advantage

This module formalizes the finite-dimensional quantum teleportation and cloning resource functionals
from Justin K. Edmondson, *"Quantum Resource Complementarity in Finite-Dimensional Systems"*
(`arXiv:2506.11741v1`), built directly on complex density matrices (`Matrix.IsDensityMatrix`),
partial traces (`Matrix.partialTraceLeft`, `Matrix.partialTraceRight`), and normalized Haar
probability integration over `Matrix.unitaryGroup d ℂ`.

## Main declarations

* `maxEntangledState`: the bipartite maximally entangled density matrix `|Φ⁺⟩⟨Φ⁺| / |d|` on
  `(d × d) × (d × d)` together with Hermiticity, positive semidefiniteness, unit trace, and
  maximally mixed partial traces.
* `re_trace_mul_nonneg_of_posSemidef`, `re_trace_mul_le_one_of_isDensityMatrix`: Hilbert--Schmidt
  inner product bounds `0 ≤ re Tr(A * B) ≤ 1` for positive semidefinite and density matrices.
* `singletOverlap`, `maxSingletFraction`: local unitary overlap with `maxEntangledState d` and its
  compact-group supremum `f_max(ρ)`.
* `rawTeleFidelity`, `teleFidelity`, `q1TeleAdvantage`: optimal teleportation fidelity `F_tele(ρ)`
  and normalized teleportation fidelity advantage `q₁(ρ)`, with `[0, 1]` bounds, linear relation to
  `teleFidelity`, local-unitary invariance, convexity, continuity, unit value on maximally entangled
  states, and vanishing on product states.
* `haarPureStateAverage`, `universalCloningFidelity`, `asymptoticCloningAdvantage`,
  `cloningTransferFidelity`, `q2CloneAdvantage`: Haar-averaged pure-state overlap `1 / |d|`,
  universal symmetric cloning fidelity `(d + 3) / (2 * (d + 1))`, asymptotic `1 → M` cloning
  advantage `(M - 1) / (M + 1) → 1`, and normalized cloning / state-transfer advantage `q₂(ρAC)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2506_11741

/-! ### 1. Maximally entangled state and trace inner product bounds -/

section MaximallyEntangled

/-- The canonical bipartite maximally entangled state `|Φ⁺⟩⟨Φ⁺| / |d|` on `d × d`. -/
def maxEntangledState (d : Type*) [Fintype d] [DecidableEq d] :
    Matrix (d × d) (d × d) ℂ :=
  Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0

/-- Definitional expansion of `maxEntangledState`. -/
theorem maxEntangledState_def {d : Type*} [Fintype d] [DecidableEq d] :
    maxEntangledState d =
      Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0 := by
  rfl

/-- Entrywise evaluation of `maxEntangledState`. -/
@[simp]
theorem maxEntangledState_apply {d : Type*} [Fintype d] [DecidableEq d] (p q : d × d) :
    maxEntangledState d p q =
      if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0 := by
  rfl

/-- `maxEntangledState d` is Hermitian. -/
theorem isHermitian_maxEntangledState {d : Type*} [Fintype d] [DecidableEq d] :
    (maxEntangledState d).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, maxEntangledState_apply]
  by_cases h : p.1 = p.2 ∧ q.1 = q.2
  · obtain ⟨hp, hq⟩ := h
    simp [hp, hq]
  · have h' : ¬(q.1 = q.2 ∧ p.1 = p.2) := fun ⟨hq, hp⟩ ↦ h ⟨hp, hq⟩
    simp [h, h']

/-- `maxEntangledState d` is positive semidefinite. -/
theorem posSemidef_maxEntangledState {d : Type*} [Fintype d] [DecidableEq d] :
    (maxEntangledState d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_maxEntangledState fun x ↦ ?_
  let u : d × d → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  let s : ℂ := ∑ q : d × d, star (u q) * x q
  have hquad : star x ⬝ᵥ (maxEntangledState d *ᵥ x) =
      ((Fintype.card d : ℝ) : ℂ)⁻¹ * (star s * s) := by
    simp only [dotProduct, Matrix.mulVec, maxEntangledState_apply, s, u, Finset.mul_sum,
      star_sum, Pi.star_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
      simp only [hp, hq, and_self, and_false, false_and, ↓reduceIte, mul_zero,
        star_one, star_zero, zero_mul]
    ac_rfl
  rw [hquad]
  have hinv : (0 : ℂ) ≤ ((Fintype.card d : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card d))
  exact mul_nonneg hinv (star_mul_self_nonneg s)

/-- On a nonempty finite type `d`, `maxEntangledState d` has trace `1`. -/
theorem trace_maxEntangledState {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    (maxEntangledState d).trace = 1 := by
  have hcard : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.trace, Matrix.diag_apply, maxEntangledState_apply, Fintype.sum_prod_type]
  have hrow (i : d) :
      ∑ j : d, (if i = j ∧ i = j then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0) =
        ((Fintype.card d : ℝ) : ℂ)⁻¹ := by
    rw [Finset.sum_eq_single i]
    · exact ite_eq_left ⟨rfl, rfl⟩
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.ofReal_natCast,
    mul_inv_cancel₀ hcard]

/-- On a nonempty finite type `d`, `maxEntangledState d` is a density matrix. -/
theorem isDensityMatrix_maxEntangledState {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    (maxEntangledState d).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_maxEntangledState, trace_maxEntangledState⟩

/-- Tracing out the right subsystem of `maxEntangledState d` yields the maximally mixed state. -/
theorem partialTraceRight_maxEntangledState {d : Type*} [Fintype d] [DecidableEq d] :
    (maxEntangledState d).partialTraceRight = (Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ) := by
  ext i j
  simp only [Matrix.partialTraceRight_apply, maxEntangledState_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one, Finset.sum_eq_single i]
    · exact ite_eq_left ⟨rfl, rfl⟩
    · intro k _ hki
      simp [hki.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · rw [Matrix.one_apply_ne hij, mul_zero]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun ⟨hik, hjk⟩ ↦ hij (hik.trans hjk.symm)

/-- Tracing out the left subsystem of `maxEntangledState d` yields the maximally mixed state. -/
theorem partialTraceLeft_maxEntangledState {d : Type*} [Fintype d] [DecidableEq d] :
    (maxEntangledState d).partialTraceLeft = (Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ) := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, maxEntangledState_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one, Finset.sum_eq_single i]
    · exact ite_eq_left ⟨rfl, rfl⟩
    · intro k _ hki
      simp [hki]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · rw [Matrix.one_apply_ne hij, mul_zero]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun ⟨hki, hkj⟩ ↦ hij (hki.symm.trans hkj)

/-- The Hilbert--Schmidt inner product `RCLike.re (A * B).trace` of two positive semidefinite
matrices is nonnegative. -/
theorem re_trace_mul_nonneg_of_posSemidef {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  have hsqrtH : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  have hsand : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa only [hsqrtH.eq] using hA.mul_mul_conjTranspose_same (CFC.sqrt B)
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp (hsand.diag_nonneg (i := i))).1

/-- The Hilbert--Schmidt inner product `RCLike.re (A * B).trace` of two density matrices is at
most `1`. -/
theorem re_trace_mul_le_one_of_isDensityMatrix {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A B : Matrix m m 𝕜} (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) :
    RCLike.re (A * B).trace ≤ 1 := by
  classical
  have h1A : (1 - A).PosSemidef := by
    have hdiag :
        (Matrix.diagonal fun j : m ↦ ((1 - hA.isHermitian.eigenvalues j : ℝ) : 𝕜)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro j
      rw [RCLike.ofReal_nonneg, sub_nonneg]
      have hle : hA.isHermitian.eigenvalues j ≤ ∑ i : m, hA.isHermitian.eigenvalues i :=
        Finset.single_le_sum (fun i _ ↦ hA.posSemidef.eigenvalues_nonneg i) (Finset.mem_univ j)
      have hsum : ∑ i : m, hA.isHermitian.eigenvalues i = 1 := by
        have htr := congrArg RCLike.re hA.isHermitian.trace_eq_sum_eigenvalues
        rw [hA.re_trace, map_sum] at htr
        simpa using htr.symm
      exact hle.trans_eq hsum
    have heq : (1 : Matrix m m 𝕜) - A =
        (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
          (Matrix.diagonal fun j : m ↦ ((1 - hA.isHermitian.eigenvalues j : ℝ) : 𝕜)) *
          (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ := by
      have h1 := hA.isHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal (1 : 𝕜)
      rw [one_smul, Unitary.conjStarAlgAut_apply] at h1
      convert h1 using 3
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [heq]
    exact hdiag.mul_mul_conjTranspose_same _
  have hnonneg := re_trace_mul_nonneg_of_posSemidef h1A hB.posSemidef
  rw [sub_mul, one_mul, Matrix.trace_sub, map_sub, hB.re_trace, sub_nonneg] at hnonneg
  exact hnonneg

end MaximallyEntangled

/-! ### 2. Maximal singlet fraction and teleportation fidelity advantage -/

section Teleportation

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Overlap of a bipartite matrix `ρ` with `maxEntangledState d` after applying a local unitary
`U` on the first subsystem. -/
def singletOverlap (U : Matrix d d ℂ) (ρ : Matrix (d × d) (d × d) ℂ) : ℝ :=
  RCLike.re
    (maxEntangledState d * ((U ⊗ₖ (1 : Matrix d d ℂ)) * ρ * (U ⊗ₖ (1 : Matrix d d ℂ))ᴴ)).trace

/-- Definitional expansion of `singletOverlap`. -/
theorem singletOverlap_def (U : Matrix d d ℂ) (ρ : Matrix (d × d) (d × d) ℂ) :
    singletOverlap U ρ =
      RCLike.re
        (maxEntangledState d *
          ((U ⊗ₖ (1 : Matrix d d ℂ)) * ρ * (U ⊗ₖ (1 : Matrix d d ℂ))ᴴ)).trace := by
  rfl

/-- Maximal singlet fraction `f_max(ρ)` over local unitaries on the first subsystem. -/
def maxSingletFraction (ρ : Matrix (d × d) (d × d) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ U : Matrix.unitaryGroup d ℂ, r = singletOverlap (U : Matrix d d ℂ) ρ }

/-- Definitional expansion of `maxSingletFraction`. -/
theorem maxSingletFraction_def (ρ : Matrix (d × d) (d × d) ℂ) :
    maxSingletFraction ρ =
      sSup { r : ℝ | ∃ U : Matrix.unitaryGroup d ℂ, r = singletOverlap (U : Matrix d d ℂ) ρ } := by
  rfl

private lemma singletOverlap_add (U : Matrix d d ℂ) (ρ₁ ρ₂ : Matrix (d × d) (d × d) ℂ) :
    singletOverlap U (ρ₁ + ρ₂) = singletOverlap U ρ₁ + singletOverlap U ρ₂ := by
  simp only [singletOverlap_def, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, map_add]

private lemma singletOverlap_smul (U : Matrix d d ℂ) (c : ℝ) (ρ : Matrix (d × d) (d × d) ℂ) :
    singletOverlap U (c • ρ) = c * singletOverlap U ρ := by
  simp only [singletOverlap_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]

private lemma continuous_singletOverlap_unitary (ρ : Matrix (d × d) (d × d) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup d ℂ ↦ singletOverlap (U : Matrix d d ℂ) ρ) := by
  unfold singletOverlap
  have hU : Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      (U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)) :=
    continuous_subtype_val.matrix_kronecker continuous_const
  have hM : Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      maxEntangledState d *
        (((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)) * ρ *
          ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ))ᴴ)) :=
    continuous_const.mul ((hU.mul continuous_const).mul hU.matrix_conjTranspose)
  exact Complex.continuous_re.comp hM.matrix_trace

private lemma abs_singletOverlap_le (U : Matrix.unitaryGroup d ℂ)
    (M : Matrix (d × d) (d × d) ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (hM : ∀ p q, ‖M p q‖ ≤ δ) :
    |singletOverlap (U : Matrix d d ℂ) M| ≤ (Fintype.card (d × d) : ℝ) ^ 4 * δ := by
  let V : Matrix (d × d) (d × d) ℂ := (U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)
  have hF : ∀ p q, ‖maxEntangledState d p q‖ ≤ 1 := fun p q ↦ by
    rw [maxEntangledState_apply]
    split_ifs
    · rw [norm_inv, Complex.norm_real, Real.norm_natCast]
      by_cases h0 : Fintype.card d = 0
      · simp [h0]
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero h0)
    · simp
  have hV : ∀ p q, ‖V p q‖ ≤ 1 := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
    simp only [V, Matrix.kroneckerMap_apply, norm_mul, Matrix.one_apply]
    have hu := entry_norm_bound_of_unitary U.2 i₁ i₂
    by_cases hj : j₁ = j₂
    · simpa [hj] using hu
    · simp [hj]
  have hVh : ∀ p q, ‖Vᴴ p q‖ ≤ 1 := fun p q ↦ by
    simpa [Matrix.conjTranspose_apply] using hV q p
  have htr : (maxEntangledState d * (V * M * Vᴴ)).trace =
      ∑ b, ∑ p, ∑ q, ∑ a, maxEntangledState d b p * V p q * M q a * Vᴴ a b := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [singletOverlap_def, ← Real.norm_eq_abs, RCLike.re_to_complex]
  change ‖(maxEntangledState d * (V * M * Vᴴ)).trace.re‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [htr]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ b ∈ (Finset.univ : Finset (d × d)),
      ‖∑ p, ∑ q, ∑ a, maxEntangledState d b p * V p q * M q a * Vᴴ a b‖ ≤
        (Fintype.card (d × d) : ℝ) ^ 3 * δ := fun b _ ↦ by
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ p ∈ (Finset.univ : Finset (d × d)),
        ‖∑ q, ∑ a, maxEntangledState d b p * V p q * M q a * Vᴴ a b‖ ≤
          (Fintype.card (d × d) : ℝ) ^ 2 * δ := fun p _ ↦ by
      refine (norm_sum_le _ _).trans ?_
      have h3 : ∀ q ∈ (Finset.univ : Finset (d × d)),
          ‖∑ a, maxEntangledState d b p * V p q * M q a * Vᴴ a b‖ ≤
            (Fintype.card (d × d) : ℝ) * δ := fun q _ ↦ by
        refine (norm_sum_le _ _).trans ?_
        have h4 : ∀ a ∈ (Finset.univ : Finset (d × d)),
            ‖maxEntangledState d b p * V p q * M q a * Vᴴ a b‖ ≤ δ := fun a _ ↦ by
          simp only [norm_mul]
          calc
            ‖maxEntangledState d b p‖ * ‖V p q‖ * ‖M q a‖ * ‖Vᴴ a b‖
              ≤ 1 * 1 * δ * 1 := by
                gcongr
                exacts [hF b p, hV p q, hM q a, hVh a b]
            _ = δ := by ring
        exact (Finset.sum_le_card_nsmul _ _ _ h4).trans_eq (by simp)
      exact (Finset.sum_le_card_nsmul _ _ _ h3).trans_eq (by simp; ring)
    exact (Finset.sum_le_card_nsmul _ _ _ h2).trans_eq (by simp; ring)
  exact (Finset.sum_le_card_nsmul _ _ _ h1).trans_eq (by simp; ring)

/-- For any matrix `U` and density matrix `ρ`, `0 ≤ singletOverlap U ρ`. -/
theorem singletOverlap_nonneg (U : Matrix d d ℂ) {ρ : Matrix (d × d) (d × d) ℂ}
    (hρ : ρ.IsDensityMatrix) : 0 ≤ singletOverlap U ρ := by
  rw [singletOverlap_def]
  exact re_trace_mul_nonneg_of_posSemidef posSemidef_maxEntangledState
    (hρ.posSemidef.mul_mul_conjTranspose_same (U ⊗ₖ (1 : Matrix d d ℂ)))

private lemma kronecker_unitary_conjTranspose_mul_self (U : Matrix.unitaryGroup d ℂ) :
    ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ))ᴴ * ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)) =
      1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2, Matrix.one_mul,
    Matrix.one_kronecker_one]

/-- For any unitary `U` and density matrix `ρ`, `singletOverlap U ρ ≤ 1`. -/
theorem singletOverlap_le_one (U : Matrix.unitaryGroup d ℂ) {ρ : Matrix (d × d) (d × d) ℂ}
    (hρ : ρ.IsDensityMatrix) : singletOverlap (U : Matrix d d ℂ) ρ ≤ 1 := by
  have : Nonempty d := ⟨(hρ.nonempty.some).1⟩
  have hconj :
      (((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)) * ρ *
        ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ))ᴴ).IsDensityMatrix :=
    hρ.conj_of_conjTranspose_mul_self (kronecker_unitary_conjTranspose_mul_self U)
  exact re_trace_mul_le_one_of_isDensityMatrix isDensityMatrix_maxEntangledState hconj

/-- By compactness of `Matrix.unitaryGroup d ℂ` and continuity of `singletOverlap`, the supremum
defining `maxSingletFraction ρ` is attained at some unitary matrix `U`. -/
theorem exists_unitaryGroup_singletOverlap_eq_maxSingletFraction
    (ρ : Matrix (d × d) (d × d) ℂ) :
    ∃ U : Matrix.unitaryGroup d ℂ, singletOverlap (U : Matrix d d ℂ) ρ = maxSingletFraction ρ := by
  let f : Matrix.unitaryGroup d ℂ → ℝ := fun U ↦ singletOverlap (U : Matrix d d ℂ) ρ
  obtain ⟨U, _, hUmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_singletOverlap_unitary ρ).continuousOn
  have hrange : { r : ℝ | ∃ V : Matrix.unitaryGroup d ℂ, r = f V } = Set.range f := by
    ext r
    simp [eq_comm]
  refine ⟨U, le_antisymm ?_ ?_⟩
  · rw [maxSingletFraction_def, hrange]
    exact le_csSup (isCompact_range (continuous_singletOverlap_unitary ρ)).bddAbove ⟨U, rfl⟩
  · rw [maxSingletFraction_def, hrange]
    exact csSup_le (Set.range_nonempty f) fun r ⟨V, hr⟩ ↦ hr ▸ hUmax (Set.mem_univ V)

/-- Every unitary singlet overlap is bounded above by `maxSingletFraction ρ`. -/
theorem singletOverlap_le_maxSingletFraction (U : Matrix.unitaryGroup d ℂ)
    (ρ : Matrix (d × d) (d × d) ℂ) :
    singletOverlap (U : Matrix d d ℂ) ρ ≤ maxSingletFraction ρ := by
  let f : Matrix.unitaryGroup d ℂ → ℝ := fun V ↦ singletOverlap (V : Matrix d d ℂ) ρ
  have hrange : { r : ℝ | ∃ V : Matrix.unitaryGroup d ℂ, r = f V } = Set.range f := by
    ext r
    simp [eq_comm]
  rw [maxSingletFraction_def, hrange]
  exact le_csSup (isCompact_range (continuous_singletOverlap_unitary ρ)).bddAbove ⟨U, rfl⟩

/-- For any density matrix `ρ`, `0 ≤ maxSingletFraction ρ`. -/
theorem maxSingletFraction_nonneg {ρ : Matrix (d × d) (d × d) ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ maxSingletFraction ρ :=
  (singletOverlap_nonneg 1 hρ).trans (singletOverlap_le_maxSingletFraction 1 ρ)

/-- For any density matrix `ρ`, `maxSingletFraction ρ ≤ 1`. -/
theorem maxSingletFraction_le_one {ρ : Matrix (d × d) (d × d) ℂ} (hρ : ρ.IsDensityMatrix) :
    maxSingletFraction ρ ≤ 1 := by
  obtain ⟨U, hU⟩ := exists_unitaryGroup_singletOverlap_eq_maxSingletFraction ρ
  exact hU ▸ singletOverlap_le_one U hρ

section HaarLowerBound

open scoped Matrix.Norms.L2Operator

private def matrixApplyCLM {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    Matrix m m ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M i j

private def singletLinearCLM (m : Type*) [Fintype m] [DecidableEq m] :
    Matrix (m × m) (m × m) ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ RCLike.re (maxEntangledState m * M).trace
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.trace_add, map_add]
      map_smul' := fun r M ↦ by
        rw [Matrix.mul_smul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
        rfl }
    ((Fintype.card (m × m) : ℝ) * ‖maxEntangledState m‖) fun M ↦ by
      change ‖RCLike.re (maxEntangledState m * M).trace‖ ≤ _
      rw [Real.norm_eq_abs, RCLike.re_to_complex]
      refine (Complex.abs_re_le_norm _).trans ?_
      change ‖(maxEntangledState m * M).trace‖ ≤ _
      refine (Matrix.norm_trace_le_card_mul_l2_opNorm (maxEntangledState m * M)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul (maxEntangledState m) M)
        (Nat.cast_nonneg _)

/-- For every bipartite density matrix `ρ`, `maxSingletFraction ρ ≥ 1 / |d| ^ 2`. -/
theorem inv_card_sq_le_maxSingletFraction {ρ : Matrix (d × d) (d × d) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    (Fintype.card d ^ 2 : ℝ)⁻¹ ≤ maxSingletFraction ρ := by
  have : Nonempty d := ⟨(hρ.nonempty.some).1⟩
  let μ : Measure (Matrix.unitaryGroup d ℂ) := TauCeti.haarProb (Matrix.unitaryGroup d ℂ)
  let g : Matrix.unitaryGroup d ℂ → Matrix (d × d) (d × d) ℂ := fun U ↦
    ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)) * ρ *
      ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ))ᴴ
  have hg_cont : Continuous g := by
    have hU : Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
        (U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)) :=
      continuous_subtype_val.matrix_kronecker continuous_const
    exact (hU.mul continuous_const).mul hU.matrix_conjTranspose
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hf_int :
      Integrable (fun U : Matrix.unitaryGroup d ℂ ↦ singletOverlap (U : Matrix d d ℂ) ρ) μ :=
    (continuous_singletOverlap_unitary ρ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let slice : d → d → Matrix d d ℂ := fun j₁ j₂ ↦ Matrix.of fun a₁ b₁ ↦ ρ (a₁, j₁) (b₁, j₂)
  have hg_entry (U : Matrix.unitaryGroup d ℂ) (i₁ j₁ i₂ j₂ : d) :
      g U (i₁, j₁) (i₂, j₂) =
        ((U : Matrix d d ℂ) * slice j₁ j₂ * (U : Matrix d d ℂ)ᴴ) i₁ i₂ := by
    simp only [g, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_prod_type, slice, Matrix.of_apply, apply_ite star, star_zero,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_mul]
  have hG_entry (i₁ j₁ i₂ j₂ : d) :
      (∫ U, g U ∂μ) (i₁, j₁) (i₂, j₂) =
        if i₁ = i₂ then ((Fintype.card d : ℝ) : ℂ)⁻¹ * ρ.partialTraceLeft j₁ j₂ else 0 := by
    have h1 : (∫ U, g U ∂μ) (i₁, j₁) (i₂, j₂) = ∫ U, g U (i₁, j₁) (i₂, j₂) ∂μ :=
      ((matrixApplyCLM (i₁, j₁) (i₂, j₂)).integral_comp_comm hg_int).symm
    have h2 : (∫ U, ((U : Matrix d d ℂ) * slice j₁ j₂ * (U : Matrix d d ℂ)ᴴ) i₁ i₂ ∂μ) =
        (Matrix.haarTwirl (slice j₁ j₂)) i₁ i₂ := by
      rw [Matrix.haarTwirl_def]
      exact (matrixApplyCLM i₁ i₂).integral_comp_comm
        (Matrix.integrable_unitaryGroup_conj (slice j₁ j₂))
    have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦ g U (i₁, j₁) (i₂, j₂)) =
        fun U : Matrix.unitaryGroup d ℂ ↦
          ((U : Matrix d d ℂ) * slice j₁ j₂ * (U : Matrix d d ℂ)ᴴ) i₁ i₂ :=
      funext fun U ↦ hg_entry U i₁ j₁ i₂ j₂
    rw [h1, hfun, h2, Matrix.haarTwirl_eq_trace_smul_one, Matrix.smul_apply, Matrix.one_apply]
    have htr : (slice j₁ j₂).trace = ρ.partialTraceLeft j₁ j₂ := by
      simp [Matrix.trace, Matrix.partialTraceLeft_apply, slice]
    rw [htr, smul_eq_mul, div_eq_inv_mul, Complex.ofReal_natCast]
    by_cases hi : i₁ = i₂ <;> simp [hi, mul_comm]
  have hint_eq :
      (∫ U : Matrix.unitaryGroup d ℂ, singletOverlap (U : Matrix d d ℂ) ρ ∂μ) =
        (Fintype.card d ^ 2 : ℝ)⁻¹ := by
    have hL : (∫ U : Matrix.unitaryGroup d ℂ, singletOverlap (U : Matrix d d ℂ) ρ ∂μ) =
        singletLinearCLM d (∫ U, g U ∂μ) :=
      (singletLinearCLM d).integral_comp_comm hg_int
    rw [hL]
    change RCLike.re (maxEntangledState d * ∫ U, g U ∂μ).trace = _
    have htr_eq : (maxEntangledState d * ∫ U, g U ∂μ).trace =
        (((Fintype.card d ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [maxEntangledState_apply, hG_entry]
      have hterm (i₁ j₁ : d) :
          ∑ i₂ : d, ∑ j₂ : d,
            (if i₁ = j₁ ∧ i₂ = j₂ then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0) *
              (if i₂ = i₁ then ((Fintype.card d : ℝ) : ℂ)⁻¹ * ρ.partialTraceLeft j₂ j₁ else 0) =
            if i₁ = j₁ then
              ((Fintype.card d : ℝ) : ℂ)⁻¹ *
                (((Fintype.card d : ℝ) : ℂ)⁻¹ * ρ.partialTraceLeft i₁ i₁)
            else 0 := by
        by_cases hij : i₁ = j₁
        · subst hij
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single i₁]
            · simp
            · intro j₂ _ hj₂
              simp [hj₂.symm]
            · intro hi₁
              exact (hi₁ (Finset.mem_univ i₁)).elim
          · intro i₂ _ hi₂
            refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
            simp [hi₂]
          · intro hi₁
            exact (hi₁ (Finset.mem_univ i₁)).elim
        · simp only [hij, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      simp_rw [hterm]
      have hdiag (i₁ : d) :
          ∑ j₁ : d, (if i₁ = j₁ then
              ((Fintype.card d : ℝ) : ℂ)⁻¹ *
                (((Fintype.card d : ℝ) : ℂ)⁻¹ * ρ.partialTraceLeft i₁ i₁)
            else 0) =
            ((Fintype.card d : ℝ) : ℂ)⁻¹ *
              (((Fintype.card d : ℝ) : ℂ)⁻¹ * ρ.partialTraceLeft i₁ i₁) := by
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro j₁ _ hj₁
          simp [hj₁.symm]
        · intro hi₁
          exact (hi₁ (Finset.mem_univ i₁)).elim
      simp_rw [hdiag, ← Finset.mul_sum]
      have hpt : ∑ i : d, ρ.partialTraceLeft i i = 1 := by
        change ρ.partialTraceLeft.trace = 1
        rw [Matrix.trace_partialTraceLeft, hρ.trace]
      rw [hpt, mul_one, ← mul_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← sq]
    rw [htr_eq]
    exact RCLike.ofReal_re _
  have hmono :
      (∫ U : Matrix.unitaryGroup d ℂ, singletOverlap (U : Matrix d d ℂ) ρ ∂μ) ≤
        ∫ _ : Matrix.unitaryGroup d ℂ, maxSingletFraction ρ ∂μ :=
    integral_mono hf_int (integrable_const _) fun U ↦ singletOverlap_le_maxSingletFraction U ρ
  rw [hint_eq, integral_const, probReal_univ, one_smul] at hmono
  exact hmono

end HaarLowerBound

private lemma transpose_mem_unitaryGroup {W : Matrix d d ℂ} (hW : W ∈ Matrix.unitaryGroup d ℂ) :
    Wᵀ ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hct : star Wᵀ = (star W)ᵀ := by
    ext i j
    simp [Matrix.star_apply]
  rw [hct, ← Matrix.transpose_mul, Unitary.star_mul_self_of_mem hW, Matrix.transpose_one]

private lemma one_kronecker_conj_maxEntangledState (W : Matrix d d ℂ) :
    ((1 : Matrix d d ℂ) ⊗ₖ W)ᴴ * maxEntangledState d * ((1 : Matrix d d ℂ) ⊗ₖ W) =
      (Wᵀ ⊗ₖ (1 : Matrix d d ℂ))ᴴ * maxEntangledState d * (Wᵀ ⊗ₖ (1 : Matrix d d ℂ)) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, maxEntangledState_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
  have hL_inner (a₁ a₂ : d) :
      (∑ b₁ : d, ∑ b₂ : d,
        star ((if b₁ = p₁ then (1 : ℂ) else 0) * W b₂ p₂) *
          (if b₁ = b₂ ∧ a₁ = a₂ then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0)) =
        if a₁ = a₂ then star (W p₁ p₂) * ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0 := by
    rw [Finset.sum_eq_single p₁]
    · rw [Finset.sum_eq_single p₁]
      · by_cases ha : a₁ = a₂ <;> simp [ha]
      · intro b₂ _ hb₂
        simp [hb₂.symm]
      · intro hp₁
        exact (hp₁ (Finset.mem_univ p₁)).elim
    · intro b₁ _ hb₁
      refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
      simp [hb₁]
    · intro hp₁
      exact (hp₁ (Finset.mem_univ p₁)).elim
  have hR_inner (a₁ a₂ : d) :
      (∑ b₁ : d, ∑ b₂ : d,
        star (W p₁ b₁ * (if b₂ = p₂ then (1 : ℂ) else 0)) *
          (if b₁ = b₂ ∧ a₁ = a₂ then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0)) =
        if a₁ = a₂ then star (W p₁ p₂) * ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0 := by
    rw [Finset.sum_comm, Finset.sum_eq_single p₂]
    · rw [Finset.sum_eq_single p₂]
      · by_cases ha : a₁ = a₂ <;> simp [ha]
      · intro b₁ _ hb₁
        simp [hb₁]
      · intro hp₂
        exact (hp₂ (Finset.mem_univ p₂)).elim
    · intro b₂ _ hb₂
      refine Finset.sum_eq_zero fun b₁ _ ↦ ?_
      simp [hb₂]
    · intro hp₂
      exact (hp₂ (Finset.mem_univ p₂)).elim
  simp_rw [hL_inner, hR_inner]
  have hL :
      (∑ a₁ : d, ∑ a₂ : d,
        (if a₁ = a₂ then star (W p₁ p₂) * ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0) *
          ((if a₁ = q₁ then (1 : ℂ) else 0) * W a₂ q₂)) =
        star (W p₁ p₂) * ((Fintype.card d : ℝ) : ℂ)⁻¹ * W q₁ q₂ := by
    rw [Finset.sum_eq_single q₁]
    · rw [Finset.sum_eq_single q₁]
      · simp
      · intro a₂ _ ha₂
        simp [ha₂.symm]
      · intro hq₁
        exact (hq₁ (Finset.mem_univ q₁)).elim
    · intro a₁ _ ha₁
      refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
      simp [ha₁]
    · intro hq₁
      exact (hq₁ (Finset.mem_univ q₁)).elim
  have hR :
      (∑ a₁ : d, ∑ a₂ : d,
        (if a₁ = a₂ then star (W p₁ p₂) * ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0) *
          (W q₁ a₁ * (if a₂ = q₂ then (1 : ℂ) else 0))) =
        star (W p₁ p₂) * ((Fintype.card d : ℝ) : ℂ)⁻¹ * W q₁ q₂ := by
    rw [Finset.sum_comm, Finset.sum_eq_single q₂]
    · rw [Finset.sum_eq_single q₂]
      · simp
      · intro a₁ _ ha₁
        simp [ha₁]
      · intro hq₂
        exact (hq₂ (Finset.mem_univ q₂)).elim
    · intro a₂ _ ha₂
      refine Finset.sum_eq_zero fun a₁ _ ↦ ?_
      simp [ha₂]
    · intro hq₂
      exact (hq₂ (Finset.mem_univ q₂)).elim
  exact hL.trans hR.symm

private lemma singletOverlap_conj_unitary (U V W : Matrix d d ℂ)
    (ρ : Matrix (d × d) (d × d) ℂ) :
    singletOverlap U ((V ⊗ₖ W) * ρ * (V ⊗ₖ W)ᴴ) =
      singletOverlap (Wᵀ * U * V) ρ := by
  rw [singletOverlap_def, singletOverlap_def]
  congr 1
  let M : Matrix (d × d) (d × d) ℂ :=
    ((U * V) ⊗ₖ (1 : Matrix d d ℂ)) * ρ * ((U * V) ⊗ₖ (1 : Matrix d d ℂ))ᴴ
  have h1 : (U ⊗ₖ (1 : Matrix d d ℂ)) * ((V ⊗ₖ W) * ρ * (V ⊗ₖ W)ᴴ) *
      (U ⊗ₖ (1 : Matrix d d ℂ))ᴴ =
      ((1 : Matrix d d ℂ) ⊗ₖ W) * M * ((1 : Matrix d d ℂ) ⊗ₖ W)ᴴ := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (U ⊗ₖ (1 : Matrix d d ℂ)),
      ← Matrix.mul_assoc ((1 : Matrix d d ℂ) ⊗ₖ W), ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]
  have h2 : ((Wᵀ * U * V) ⊗ₖ (1 : Matrix d d ℂ)) * ρ * ((Wᵀ * U * V) ⊗ₖ (1 : Matrix d d ℂ))ᴴ =
      (Wᵀ ⊗ₖ (1 : Matrix d d ℂ)) * M * (Wᵀ ⊗ₖ (1 : Matrix d d ℂ))ᴴ := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (Wᵀ ⊗ₖ (1 : Matrix d d ℂ)), ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_assoc Vᴴ Uᴴ Wᵀᴴ]
  rw [h1, h2]
  calc
    (maxEntangledState d * (((1 : Matrix d d ℂ) ⊗ₖ W) * M * ((1 : Matrix d d ℂ) ⊗ₖ W)ᴴ)).trace
      = (maxEntangledState d * (((1 : Matrix d d ℂ) ⊗ₖ W) * M) *
          ((1 : Matrix d d ℂ) ⊗ₖ W)ᴴ).trace := by
          rw [← Matrix.mul_assoc (maxEntangledState d)]
    _ = (((1 : Matrix d d ℂ) ⊗ₖ W)ᴴ * maxEntangledState d *
          (((1 : Matrix d d ℂ) ⊗ₖ W) * M)).trace :=
          Matrix.trace_mul_cycle _ _ _
    _ = ((((1 : Matrix d d ℂ) ⊗ₖ W)ᴴ * maxEntangledState d *
          ((1 : Matrix d d ℂ) ⊗ₖ W)) * M).trace := by
          rw [← Matrix.mul_assoc (((1 : Matrix d d ℂ) ⊗ₖ W)ᴴ * maxEntangledState d)]
    _ = (((Wᵀ ⊗ₖ (1 : Matrix d d ℂ))ᴴ * maxEntangledState d *
          (Wᵀ ⊗ₖ (1 : Matrix d d ℂ))) * M).trace := by
          rw [one_kronecker_conj_maxEntangledState]
    _ = ((Wᵀ ⊗ₖ (1 : Matrix d d ℂ))ᴴ * maxEntangledState d *
          ((Wᵀ ⊗ₖ (1 : Matrix d d ℂ)) * M)).trace := by
          rw [Matrix.mul_assoc ((Wᵀ ⊗ₖ (1 : Matrix d d ℂ))ᴴ * maxEntangledState d)]
    _ = (maxEntangledState d * ((Wᵀ ⊗ₖ (1 : Matrix d d ℂ)) * M) *
          (Wᵀ ⊗ₖ (1 : Matrix d d ℂ))ᴴ).trace :=
          (Matrix.trace_mul_cycle _ _ _).symm
    _ = (maxEntangledState d *
          ((Wᵀ ⊗ₖ (1 : Matrix d d ℂ)) * M * (Wᵀ ⊗ₖ (1 : Matrix d d ℂ))ᴴ)).trace := by
          rw [Matrix.mul_assoc (maxEntangledState d)]

/-- `maxSingletFraction` is invariant under local unitary conjugation `(V ⊗ₖ W) * ρ * (V ⊗ₖ W)ᴴ`.
-/
theorem maxSingletFraction_conj_unitary (V W : Matrix.unitaryGroup d ℂ)
    (ρ : Matrix (d × d) (d × d) ℂ) :
    maxSingletFraction
        (((V : Matrix d d ℂ) ⊗ₖ (W : Matrix d d ℂ)) * ρ *
          ((V : Matrix d d ℂ) ⊗ₖ (W : Matrix d d ℂ))ᴴ) =
      maxSingletFraction ρ := by
  let WT : Matrix.unitaryGroup d ℂ := ⟨(W : Matrix d d ℂ)ᵀ, transpose_mem_unitaryGroup W.2⟩
  rw [maxSingletFraction_def, maxSingletFraction_def]
  congr 1
  ext r
  constructor
  · rintro ⟨U, rfl⟩
    refine ⟨WT * U * V, ?_⟩
    simpa [WT, Matrix.mul_assoc] using
      singletOverlap_conj_unitary (U : Matrix d d ℂ) (V : Matrix d d ℂ) (W : Matrix d d ℂ) ρ
  · rintro ⟨U', rfl⟩
    refine ⟨WT⁻¹ * U' * V⁻¹, ?_⟩
    have hmul : ((WT * (WT⁻¹ * U' * V⁻¹) * V : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) =
        (U' : Matrix d d ℂ) := by
      group
    rw [singletOverlap_conj_unitary (↑(WT⁻¹ * U' * V⁻¹)) (V : Matrix d d ℂ) (W : Matrix d d ℂ) ρ]
    simpa [WT, Matrix.mul_assoc] using congrArg (fun X ↦ singletOverlap X ρ) hmul.symm

private lemma maxEntangledState_mul_self :
    maxEntangledState d * maxEntangledState d = maxEntangledState d := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.mul_apply, maxEntangledState_apply, Fintype.sum_prod_type]
  by_cases hp : p₁ = p₂
  · by_cases hq : q₁ = q₂
    · subst hp hq
      simp only [and_self, ↓reduceIte]
      have hrow (x : d) :
          ∑ y : d,
            (if x = y then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0) *
              (if x = y then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0) =
            ((Fintype.card d : ℝ) : ℂ)⁻¹ * ((Fintype.card d : ℝ) : ℂ)⁻¹ := by
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]
        · intro y _ hy
          simp [hy.symm]
        · intro hx
          exact (hx (Finset.mem_univ x)).elim
      have hsum :
          (∑ x : d, ∑ y : d,
            (if p₁ = p₁ ∧ x = y then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0) *
              (if x = y ∧ q₁ = q₁ then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0)) =
            ((Fintype.card d : ℝ) : ℂ)⁻¹ := by
        simp_rw [true_and, and_true, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Complex.ofReal_natCast]
        by_cases h0 : (Fintype.card d : ℂ) = 0
        · simp [h0]
        · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      simpa using hsum
    · simp only [hp, hq, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp
  · simp only [hp, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp

/-- On a nonempty finite type `d`, the maximally entangled state has `maxSingletFraction = 1`. -/
theorem maxSingletFraction_maxEntangledState [Nonempty d] :
    maxSingletFraction (maxEntangledState d) = 1 := by
  refine le_antisymm (maxSingletFraction_le_one isDensityMatrix_maxEntangledState) ?_
  have h1 : singletOverlap (1 : Matrix d d ℂ) (maxEntangledState d) = 1 := by
    rw [singletOverlap_def, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, maxEntangledState_mul_self, trace_maxEntangledState, RCLike.one_re]
  exact h1 ▸ singletOverlap_le_maxSingletFraction 1 (maxEntangledState d)

/-- The maximally mixed bipartite state `(card (d × d))⁻¹ • 1` has `maxSingletFraction = |d|⁻²`. -/
theorem maxSingletFraction_inv_card_smul_one :
    maxSingletFraction ((Fintype.card (d × d) : ℝ)⁻¹ • (1 : Matrix (d × d) (d × d) ℂ)) =
      (Fintype.card d ^ 2 : ℝ)⁻¹ := by
  let ρ0 : Matrix (d × d) (d × d) ℂ :=
    (Fintype.card (d × d) : ℝ)⁻¹ • (1 : Matrix (d × d) (d × d) ℂ)
  have hoverlap (U : Matrix.unitaryGroup d ℂ) :
      singletOverlap (U : Matrix d d ℂ) ρ0 = (Fintype.card d ^ 2 : ℝ)⁻¹ := by
    have hconj : ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)) * ρ0 *
        ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ))ᴴ = ρ0 := by
      calc
        ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)) * ρ0 *
            ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ))ᴴ
          = (Fintype.card (d × d) : ℝ)⁻¹ •
              (((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)) *
                ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ))ᴴ) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = (Fintype.card (d × d) : ℝ)⁻¹ •
              (((U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ) ⊗ₖ
                ((1 : Matrix d d ℂ) * (1 : Matrix d d ℂ))) := by
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                ← Matrix.mul_kronecker_mul]
        _ = ρ0 := by
              have hUU : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 :=
                Matrix.mem_unitaryGroup_iff.mp U.2
              rw [hUU, Matrix.one_mul, Matrix.one_kronecker_one]
    rw [singletOverlap_def, hconj, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    by_cases hd : Nonempty d
    · rw [trace_maxEntangledState, RCLike.one_re, mul_one, Fintype.card_prod, Nat.cast_mul, sq]
    · rw [not_nonempty_iff] at hd
      simp
  have hset :
      { r : ℝ | ∃ U : Matrix.unitaryGroup d ℂ, r = singletOverlap (U : Matrix d d ℂ) ρ0 } =
        {(Fintype.card d ^ 2 : ℝ)⁻¹} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hoverlap, exists_const]
  rw [maxSingletFraction_def, hset, csSup_singleton]

/-- Raw teleportation fidelity `(d * f_max(ρ) + 1) / (d + 1)` before classical truncation. -/
def rawTeleFidelity (ρ : Matrix (d × d) (d × d) ℂ) : ℝ :=
  ((Fintype.card d : ℝ) * maxSingletFraction ρ + 1) / ((Fintype.card d : ℝ) + 1)

/-- Definitional expansion of `rawTeleFidelity`. -/
theorem rawTeleFidelity_def (ρ : Matrix (d × d) (d × d) ℂ) :
    rawTeleFidelity ρ =
      ((Fintype.card d : ℝ) * maxSingletFraction ρ + 1) / ((Fintype.card d : ℝ) + 1) := by
  rfl

/-- Optimal LOCC teleportation fidelity `F_tele(ρ) = max (2 / (d + 1), rawTeleFidelity ρ)`. -/
def teleFidelity (ρ : Matrix (d × d) (d × d) ℂ) : ℝ :=
  max (2 / ((Fintype.card d : ℝ) + 1)) (rawTeleFidelity ρ)

/-- Definitional expansion of `teleFidelity`. -/
theorem teleFidelity_def (ρ : Matrix (d × d) (d × d) ℂ) :
    teleFidelity ρ = max (2 / ((Fintype.card d : ℝ) + 1)) (rawTeleFidelity ρ) := by
  rfl

/-- Normalized teleportation fidelity advantage `q₁(ρ) = max (0, (d * f_max(ρ) - 1) / (d - 1))`. -/
def q1TeleAdvantage (ρ : Matrix (d × d) (d × d) ℂ) : ℝ :=
  max 0 (((Fintype.card d : ℝ) * maxSingletFraction ρ - 1) / ((Fintype.card d : ℝ) - 1))

/-- Definitional expansion of `q1TeleAdvantage`. -/
theorem q1TeleAdvantage_def (ρ : Matrix (d × d) (d × d) ℂ) :
    q1TeleAdvantage ρ =
      max 0 (((Fintype.card d : ℝ) * maxSingletFraction ρ - 1) / ((Fintype.card d : ℝ) - 1)) := by
  rfl

/-- The normalized teleportation fidelity advantage `q1TeleAdvantage ρ` is nonnegative. -/
theorem q1TeleAdvantage_nonneg (ρ : Matrix (d × d) (d × d) ℂ) : 0 ≤ q1TeleAdvantage ρ :=
  le_max_left 0 _

/-- For `2 ≤ Fintype.card d` and any density matrix `ρ`, `q1TeleAdvantage ρ ≤ 1`. -/
theorem q1TeleAdvantage_le_one (hd : 2 ≤ Fintype.card d) {ρ : Matrix (d × d) (d × d) ℂ}
    (hρ : ρ.IsDensityMatrix) : q1TeleAdvantage ρ ≤ 1 := by
  rw [q1TeleAdvantage_def]
  refine max_le zero_le_one ?_
  have hN : (1 : ℝ) < Fintype.card d := by exact_mod_cast (by omega : 1 < Fintype.card d)
  have hden : 0 < (Fintype.card d : ℝ) - 1 := sub_pos.mpr hN
  rw [div_le_one hden]
  have hf := maxSingletFraction_le_one hρ
  nlinarith

/-- Optimal teleportation fidelity is bounded below by the classical benchmark `2 / (d + 1)`. -/
theorem teleFidelity_ge_classical (ρ : Matrix (d × d) (d × d) ℂ) :
    2 / ((Fintype.card d : ℝ) + 1) ≤ teleFidelity ρ :=
  le_max_left _ _

/-- For any density matrix `ρ`, `teleFidelity ρ ≤ 1`. -/
theorem teleFidelity_le_one {ρ : Matrix (d × d) (d × d) ℂ} (hρ : ρ.IsDensityMatrix) :
    teleFidelity ρ ≤ 1 := by
  have : Nonempty d := ⟨(hρ.nonempty.some).1⟩
  have hN : (1 : ℝ) ≤ Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hden : 0 < (Fintype.card d : ℝ) + 1 := by positivity
  rw [teleFidelity_def, rawTeleFidelity_def]
  refine max_le ?_ ?_
  · rw [div_le_one hden]
    linarith
  · rw [div_le_one hden]
    have hf := maxSingletFraction_le_one hρ
    nlinarith

/-- For `2 ≤ Fintype.card d`, `q1TeleAdvantage ρ` is the affine rescaling of `teleFidelity ρ`
above the classical benchmark `2 / (d + 1)`. -/
theorem q1TeleAdvantage_eq_linear_teleFidelity (hd : 2 ≤ Fintype.card d)
    (ρ : Matrix (d × d) (d × d) ℂ) :
    q1TeleAdvantage ρ =
      (teleFidelity ρ - 2 / ((Fintype.card d : ℝ) + 1)) /
        (1 - 2 / ((Fintype.card d : ℝ) + 1)) := by
  have hNp1 : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
  have hscale : 0 < 1 - 2 / ((Fintype.card d : ℝ) + 1) := by
    rw [one_sub_div hNp1]
    have hnum : 0 < (Fintype.card d : ℝ) + 1 - 2 := by
      have : (2 : ℝ) ≤ Fintype.card d := by exact_mod_cast hd
      linarith
    exact div_pos hnum (by positivity)
  rw [q1TeleAdvantage_def, teleFidelity_def, rawTeleFidelity_def, ← max_sub_sub_right, sub_self]
  have hdiv :
      max 0 (((Fintype.card d : ℝ) * maxSingletFraction ρ + 1) /
          ((Fintype.card d : ℝ) + 1) - 2 / ((Fintype.card d : ℝ) + 1)) /
        (1 - 2 / ((Fintype.card d : ℝ) + 1)) =
      max 0 ((((Fintype.card d : ℝ) * maxSingletFraction ρ + 1) /
          ((Fintype.card d : ℝ) + 1) - 2 / ((Fintype.card d : ℝ) + 1)) /
        (1 - 2 / ((Fintype.card d : ℝ) + 1))) := by
    rcases le_total 0 (((Fintype.card d : ℝ) * maxSingletFraction ρ + 1) /
        ((Fintype.card d : ℝ) + 1) - 2 / ((Fintype.card d : ℝ) + 1)) with h | h
    · rw [max_eq_right h, max_eq_right (div_nonneg h hscale.le)]
    · rw [max_eq_left h, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hscale.le)]
  rw [hdiv]
  congr 1
  have h1 :
      ((Fintype.card d : ℝ) * maxSingletFraction ρ + 1) / ((Fintype.card d : ℝ) + 1) -
        2 / ((Fintype.card d : ℝ) + 1) =
      ((Fintype.card d : ℝ) * maxSingletFraction ρ - 1) / ((Fintype.card d : ℝ) + 1) := by
    rw [← sub_div]
    ring
  have h2 :
      (1 : ℝ) - 2 / ((Fintype.card d : ℝ) + 1) =
        ((Fintype.card d : ℝ) - 1) / ((Fintype.card d : ℝ) + 1) := by
    rw [one_sub_div hNp1]
    ring
  rw [h1, h2, div_div_div_cancel_right₀ hNp1]

/-- In dimension `2` (qubits), `q1TeleAdvantage ρ = 3 * teleFidelity ρ - 2`. -/
theorem q1TeleAdvantage_eq_three_mul_teleFidelity_sub_two (hd : Fintype.card d = 2)
    (ρ : Matrix (d × d) (d × d) ℂ) :
    q1TeleAdvantage ρ = 3 * teleFidelity ρ - 2 := by
  rw [q1TeleAdvantage_eq_linear_teleFidelity (by omega) ρ, hd]
  norm_num
  ring

/-- `q1TeleAdvantage` is invariant under local unitary conjugation `(V ⊗ₖ W) * ρ * (V ⊗ₖ W)ᴴ`. -/
theorem q1TeleAdvantage_conj_unitary (V W : Matrix.unitaryGroup d ℂ)
    (ρ : Matrix (d × d) (d × d) ℂ) :
    q1TeleAdvantage
        (((V : Matrix d d ℂ) ⊗ₖ (W : Matrix d d ℂ)) * ρ *
          ((V : Matrix d d ℂ) ⊗ₖ (W : Matrix d d ℂ))ᴴ) =
      q1TeleAdvantage ρ := by
  simp only [q1TeleAdvantage_def, maxSingletFraction_conj_unitary]

/-- `maxSingletFraction` is convex on the set of bipartite density matrices. -/
theorem convexOn_maxSingletFraction :
    ConvexOn ℝ {ρ : Matrix (d × d) (d × d) ℂ | ρ.IsDensityMatrix} maxSingletFraction := by
  refine ⟨Matrix.convex_setOf_isDensityMatrix, fun ρ₁ _ ρ₂ _ a b ha hb _ ↦ ?_⟩
  let f : Matrix.unitaryGroup d ℂ → ℝ := fun U ↦ singletOverlap (U : Matrix d d ℂ) (a • ρ₁ + b • ρ₂)
  have hrange :
      { r : ℝ | ∃ U : Matrix.unitaryGroup d ℂ, r = f U } = Set.range f := by
    ext r
    simp [eq_comm]
  rw [maxSingletFraction_def, hrange]
  refine csSup_le (Set.range_nonempty f) ?_
  rintro r ⟨U, rfl⟩
  simp only [f, singletOverlap_add, singletOverlap_smul, smul_eq_mul]
  have h1 := singletOverlap_le_maxSingletFraction U ρ₁
  have h2 := singletOverlap_le_maxSingletFraction U ρ₂
  nlinarith

/-- `q1TeleAdvantage` is convex on the set of bipartite density matrices. -/
theorem convexOn_q1TeleAdvantage :
    ConvexOn ℝ {ρ : Matrix (d × d) (d × d) ℂ | ρ.IsDensityMatrix} q1TeleAdvantage := by
  refine ⟨Matrix.convex_setOf_isDensityMatrix, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  rcases Nat.lt_trichotomy (Fintype.card d) 1 with h0 | h1 | h2
  · have hcard0 : Fintype.card d = 0 := Nat.lt_one_iff.mp h0
    simp [q1TeleAdvantage_def, hcard0, hab]
  · simp [q1TeleAdvantage_def, h1]
  · have hden : 0 < (Fintype.card d : ℝ) - 1 := by
      have : (1 : ℝ) < Fintype.card d := by exact_mod_cast h2
      linarith
    have hconv := convexOn_maxSingletFraction.2 hρ₁ hρ₂ ha hb hab
    simp only [smul_eq_mul] at hconv ⊢
    rw [q1TeleAdvantage_def, q1TeleAdvantage_def, q1TeleAdvantage_def]
    refine max_le ?_ ?_
    · exact add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _))
    · have hlin :
          ((Fintype.card d : ℝ) * maxSingletFraction (a • ρ₁ + b • ρ₂) - 1) /
              ((Fintype.card d : ℝ) - 1) ≤
            a * (((Fintype.card d : ℝ) * maxSingletFraction ρ₁ - 1) /
              ((Fintype.card d : ℝ) - 1)) +
            b * (((Fintype.card d : ℝ) * maxSingletFraction ρ₂ - 1) /
              ((Fintype.card d : ℝ) - 1)) := by
        have hnum :
            (Fintype.card d : ℝ) * maxSingletFraction (a • ρ₁ + b • ρ₂) - 1 ≤
              a * ((Fintype.card d : ℝ) * maxSingletFraction ρ₁ - 1) +
                b * ((Fintype.card d : ℝ) * maxSingletFraction ρ₂ - 1) := by
          have hN : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
          nlinarith
        calc
          ((Fintype.card d : ℝ) * maxSingletFraction (a • ρ₁ + b • ρ₂) - 1) /
              ((Fintype.card d : ℝ) - 1)
            ≤ (a * ((Fintype.card d : ℝ) * maxSingletFraction ρ₁ - 1) +
                b * ((Fintype.card d : ℝ) * maxSingletFraction ρ₂ - 1)) /
                ((Fintype.card d : ℝ) - 1) :=
              div_le_div_of_nonneg_right hnum hden.le
          _ = a * (((Fintype.card d : ℝ) * maxSingletFraction ρ₁ - 1) /
                ((Fintype.card d : ℝ) - 1)) +
              b * (((Fintype.card d : ℝ) * maxSingletFraction ρ₂ - 1) /
                ((Fintype.card d : ℝ) - 1)) := by
              ring
      exact hlin.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb))

/-- Jensen inequality for `q1TeleAdvantage` on finite convex combinations of density matrices. -/
theorem q1TeleAdvantage_sum_smul_le {ι : Type*} {t : Finset ι} {w : ι → ℝ}
    {ρ : ι → Matrix (d × d) (d × d) ℂ} (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1)
    (hρ : ∀ i ∈ t, (ρ i).IsDensityMatrix) :
    q1TeleAdvantage (∑ i ∈ t, w i • ρ i) ≤ ∑ i ∈ t, w i * q1TeleAdvantage (ρ i) := by
  simpa only [smul_eq_mul] using convexOn_q1TeleAdvantage.map_sum_le hw hsum hρ

private lemma continuous_maxSingletFraction :
    Continuous (maxSingletFraction (d := d)) := by
  rw [continuous_iff_continuousAt]
  intro ρ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := (Fintype.card (d × d) : ℝ) ^ 4 + 1
  have hK : 0 < K := by positivity
  let δ : ℝ := ε / (2 * K)
  have hδ : 0 < δ := by positivity
  have hev : ∀ᶠ ρ in nhds ρ₀, ∀ p q : d × d, ‖(ρ - ρ₀) p q‖ ≤ δ := by
    rw [Filter.eventually_all]
    intro p
    rw [Filter.eventually_all]
    intro q
    have hpq : Filter.Tendsto (fun ρ : Matrix (d × d) (d × d) ℂ ↦ ρ p q) (nhds ρ₀)
        (nhds (ρ₀ p q)) :=
      (continuous_apply_apply p q).continuousAt
    filter_upwards [Metric.tendsto_nhds.1 hpq δ hδ] with ρ hρ
    rw [Matrix.sub_apply, ← dist_eq_norm]
    exact hρ.le
  filter_upwards [hev] with ρ hρ
  have hdiff (U : Matrix.unitaryGroup d ℂ) :
      |singletOverlap (U : Matrix d d ℂ) ρ - singletOverlap (U : Matrix d d ℂ) ρ₀| ≤
        (Fintype.card (d × d) : ℝ) ^ 4 * δ := by
    have hsub : singletOverlap (U : Matrix d d ℂ) ρ - singletOverlap (U : Matrix d d ℂ) ρ₀ =
        singletOverlap (U : Matrix d d ℂ) (ρ - ρ₀) := by
      have h1 := singletOverlap_add (U : Matrix d d ℂ) (ρ - ρ₀) ρ₀
      rw [sub_add_cancel] at h1
      linarith
    rw [hsub]
    exact abs_singletOverlap_le U (ρ - ρ₀) hδ.le hρ
  have hbound : (Fintype.card (d × d) : ℝ) ^ 4 * δ ≤ ε / 2 := by
    have hle : (Fintype.card (d × d) : ℝ) ^ 4 ≤ K := le_add_of_nonneg_right zero_le_one
    calc
      (Fintype.card (d × d) : ℝ) ^ 4 * δ ≤ K * δ := mul_le_mul_of_nonneg_right hle hδ.le
      _ = ε / 2 := by simp [δ]; field_simp [hK.ne']
  have h1 : maxSingletFraction ρ ≤ maxSingletFraction ρ₀ + ε / 2 := by
    let f : Matrix.unitaryGroup d ℂ → ℝ := fun U ↦ singletOverlap (U : Matrix d d ℂ) ρ
    have hrange : { r : ℝ | ∃ U : Matrix.unitaryGroup d ℂ, r = f U } = Set.range f := by
      ext r; simp [eq_comm]
    rw [maxSingletFraction_def, hrange]
    refine csSup_le (Set.range_nonempty f) ?_
    rintro r ⟨U, rfl⟩
    have ha := (abs_sub_le_iff.1 (hdiff U)).1
    have hb := singletOverlap_le_maxSingletFraction U ρ₀
    linarith
  have h2 : maxSingletFraction ρ₀ ≤ maxSingletFraction ρ + ε / 2 := by
    let f : Matrix.unitaryGroup d ℂ → ℝ := fun U ↦ singletOverlap (U : Matrix d d ℂ) ρ₀
    have hrange : { r : ℝ | ∃ U : Matrix.unitaryGroup d ℂ, r = f U } = Set.range f := by
      ext r; simp [eq_comm]
    rw [maxSingletFraction_def, hrange]
    refine csSup_le (Set.range_nonempty f) ?_
    rintro r ⟨U, rfl⟩
    have ha := (abs_sub_le_iff.1 (hdiff U)).2
    have hb := singletOverlap_le_maxSingletFraction U ρ
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- `maxSingletFraction` is continuous on the set of bipartite density matrices. -/
theorem continuousOn_maxSingletFraction :
    ContinuousOn maxSingletFraction {ρ : Matrix (d × d) (d × d) ℂ | ρ.IsDensityMatrix} :=
  continuous_maxSingletFraction.continuousOn

/-- `q1TeleAdvantage` is continuous on the set of bipartite density matrices. -/
theorem continuousOn_q1TeleAdvantage :
    ContinuousOn q1TeleAdvantage {ρ : Matrix (d × d) (d × d) ℂ | ρ.IsDensityMatrix} := by
  have hcont : Continuous (q1TeleAdvantage (d := d)) :=
    continuous_const.max
      (((continuous_const.mul continuous_maxSingletFraction).sub continuous_const).div_const _)
  exact hcont.continuousOn

/-- For `2 ≤ Fintype.card d`, the maximally entangled state achieves `q1TeleAdvantage = 1`. -/
theorem q1TeleAdvantage_maxEntangledState (hd : 2 ≤ Fintype.card d) :
    q1TeleAdvantage (maxEntangledState d) = 1 := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  have hN1 : (Fintype.card d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Fintype.card d := by exact_mod_cast (by omega : 1 < Fintype.card d)
    linarith
  rw [q1TeleAdvantage_def, maxSingletFraction_maxEntangledState, mul_one, div_self hN1]
  exact max_eq_right zero_le_one

private lemma isDensityMatrix_transpose {m : Type*} [Fintype m] {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) : ρᵀ.IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · have hHerm : ρᵀ.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      exact congr_fun₂ hρ.isHermitian.eq j i
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    have hquad : star x ⬝ᵥ (ρᵀ *ᵥ x) = star (star x) ⬝ᵥ (ρ *ᵥ star x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad]
    exact hρ.posSemidef.dotProduct_mulVec_nonneg (star x)
  · rw [Matrix.trace_transpose, hρ.trace]

private lemma trace_maxEntangledState_mul_kronecker (A B : Matrix d d ℂ) :
    (maxEntangledState d * (A ⊗ₖ B)).trace =
      ((Fintype.card d : ℝ) : ℂ)⁻¹ * (Aᵀ * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, maxEntangledState_apply,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Finset.mul_sum]
  have hL (p₁ : d) :
      (∑ p₂ : d, ∑ q₁ : d, ∑ q₂ : d,
        (if p₁ = p₂ ∧ q₁ = q₂ then ((Fintype.card d : ℝ) : ℂ)⁻¹ else 0) *
          (A q₁ p₁ * B q₂ p₂)) =
        ∑ q₁ : d, ((Fintype.card d : ℝ) : ℂ)⁻¹ * (A q₁ p₁ * B q₁ p₁) := by
    rw [Finset.sum_eq_single p₁]
    · refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.sum_eq_single q₁]
      · simp
      · intro q₂ _ hq₂
        simp [hq₂.symm]
      · intro hq₁
        exact (hq₁ (Finset.mem_univ q₁)).elim
    · intro p₂ _ hp₂
      refine Finset.sum_eq_zero fun q₁ _ ↦ Finset.sum_eq_zero fun q₂ _ ↦ ?_
      simp [hp₂.symm]
    · intro hp₁
      exact (hp₁ (Finset.mem_univ p₁)).elim
  simp_rw [hL]

/-- For any product state `ρA ⊗ₖ ρB` of density matrices, `maxSingletFraction (ρA ⊗ₖ ρB) ≤ |d|⁻¹`
and hence `q1TeleAdvantage (ρA ⊗ₖ ρB) = 0`. -/
theorem q1TeleAdvantage_product_zero {ρA ρB : Matrix d d ℂ} (hρA : ρA.IsDensityMatrix)
    (hρB : ρB.IsDensityMatrix) : q1TeleAdvantage (ρA ⊗ₖ ρB) = 0 := by
  have : Nonempty d := hρA.nonempty
  have hmax : maxSingletFraction (ρA ⊗ₖ ρB) ≤ (Fintype.card d : ℝ)⁻¹ := by
    let f : Matrix.unitaryGroup d ℂ → ℝ := fun U ↦ singletOverlap (U : Matrix d d ℂ) (ρA ⊗ₖ ρB)
    have hrange : { r : ℝ | ∃ U : Matrix.unitaryGroup d ℂ, r = f U } = Set.range f := by
      ext r; simp [eq_comm]
    rw [maxSingletFraction_def, hrange]
    refine csSup_le (Set.range_nonempty f) ?_
    rintro r ⟨U, rfl⟩
    let σA : Matrix d d ℂ := (U : Matrix d d ℂ) * ρA * (U : Matrix d d ℂ)ᴴ
    have hσA : σA.IsDensityMatrix :=
      hρA.conj_of_conjTranspose_mul_self (Unitary.star_mul_self_of_mem U.2)
    have hprod :
        ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ)) * (ρA ⊗ₖ ρB) *
          ((U : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ))ᴴ = σA ⊗ₖ ρB := by
      simp only [σA, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    change singletOverlap (U : Matrix d d ℂ) (ρA ⊗ₖ ρB) ≤ _
    rw [singletOverlap_def, hprod, trace_maxEntangledState_mul_kronecker,
      ← Complex.ofReal_inv, ← Complex.coe_algebraMap, RCLike.re_ofReal_mul]
    have hle := re_trace_mul_le_one_of_isDensityMatrix (isDensityMatrix_transpose hσA) hρB
    calc
      (Fintype.card d : ℝ)⁻¹ * RCLike.re (σAᵀ * ρB).trace
        ≤ (Fintype.card d : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (Fintype.card d : ℝ)⁻¹ := mul_one _
  rw [q1TeleAdvantage_def]
  refine max_eq_left ?_
  have hmul : (Fintype.card d : ℝ) * maxSingletFraction (ρA ⊗ₖ ρB) ≤ 1 := by
    calc
      (Fintype.card d : ℝ) * maxSingletFraction (ρA ⊗ₖ ρB)
        ≤ (Fintype.card d : ℝ) * (Fintype.card d : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _)
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rcases le_or_gt (Fintype.card d) 1 with hle | hgt
  · have h1 : Fintype.card d = 1 := by
      have hpos : 0 < Fintype.card d := Fintype.card_pos
      omega
    simp [h1]
  · have hden : (0 : ℝ) < Fintype.card d - 1 := by
      have : (1 : ℝ) < Fintype.card d := by exact_mod_cast hgt
      linarith
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmul) hden.le

end Teleportation

/-! ### 3. Haar pure-state average and cloning / state-transfer advantage -/

section Cloning

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Haar average of the overlap `Tr((U |ψ₀⟩⟨ψ₀| Uᴴ) σ)` over `U : Matrix.unitaryGroup d ℂ`. -/
def haarPureStateAverage (ψ0 : d → ℂ) (σ : Matrix d d ℂ) : ℝ :=
  ∫ U : Matrix.unitaryGroup d ℂ,
    RCLike.re (((U : Matrix d d ℂ) * (Matrix.of fun i j ↦ ψ0 i * star (ψ0 j)) *
      (U : Matrix d d ℂ)ᴴ) * σ).trace ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)

/-- Definitional expansion of `haarPureStateAverage`. -/
theorem haarPureStateAverage_def (ψ0 : d → ℂ) (σ : Matrix d d ℂ) :
    haarPureStateAverage ψ0 σ =
      ∫ U : Matrix.unitaryGroup d ℂ,
        RCLike.re (((U : Matrix d d ℂ) * (Matrix.of fun i j ↦ ψ0 i * star (ψ0 j)) *
          (U : Matrix d d ℂ)ᴴ) * σ).trace ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
  rfl

section HaarPureStateProof

open scoped Matrix.Norms.L2Operator

private def rightMulTraceCLM {m : Type*} [Fintype m] [DecidableEq m] (σ : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ RCLike.re (M * σ).trace
      map_add' := fun M N ↦ by rw [Matrix.add_mul, Matrix.trace_add, map_add]
      map_smul' := fun r M ↦ by
        rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
        rfl }
    ((Fintype.card m : ℝ) * ‖σ‖) fun M ↦ by
      change ‖RCLike.re (M * σ).trace‖ ≤ _
      rw [Real.norm_eq_abs, RCLike.re_to_complex]
      refine (Complex.abs_re_le_norm _).trans ?_
      change ‖(M * σ).trace‖ ≤ _
      refine (Matrix.norm_trace_le_card_mul_l2_opNorm (M * σ)).trans ?_
      rw [mul_assoc, mul_comm ‖σ‖ ‖M‖]
      exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul M σ) (Nat.cast_nonneg _)

/-- For `[Nonempty d]`, any normalized pure state `ψ0` (`∑ i, ‖ψ0 i‖ ^ 2 = 1`), and any density
matrix `σ`, `haarPureStateAverage ψ0 σ = (Fintype.card d : ℝ)⁻¹`. -/
theorem haarPureStateAverage_eq_inv_card [Nonempty d] (ψ0 : d → ℂ)
    (hψ0 : ∑ i : d, ‖ψ0 i‖ ^ 2 = 1) {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) :
    haarPureStateAverage ψ0 σ = (Fintype.card d : ℝ)⁻¹ := by
  let P : Matrix d d ℂ := Matrix.of fun i j ↦ ψ0 i * star (ψ0 j)
  have hP_tr : P.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply]
    have hnorm (i : d) : ψ0 i * star (ψ0 i) = ((‖ψ0 i‖ ^ 2 : ℝ) : ℂ) := by
      change ψ0 i * starRingEnd ℂ (ψ0 i) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hnorm, ← Complex.ofReal_sum, hψ0, Complex.ofReal_one]
  rw [haarPureStateAverage_def]
  have hcomp :
      (∫ U : Matrix.unitaryGroup d ℂ, rightMulTraceCLM σ
        ((U : Matrix d d ℂ) * P * (U : Matrix d d ℂ)ᴴ)
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
        rightMulTraceCLM σ (Matrix.haarTwirl P) := by
    rw [Matrix.haarTwirl_def]
    exact (rightMulTraceCLM σ).integral_comp_comm (Matrix.integrable_unitaryGroup_conj P)
  change (∫ U : Matrix.unitaryGroup d ℂ, rightMulTraceCLM σ
      ((U : Matrix d d ℂ) * P * (U : Matrix d d ℂ)ᴴ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) = _
  rw [hcomp, Matrix.haarTwirl_eq_trace_smul_one, hP_tr]
  change RCLike.re ((((1 : ℂ) / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ)) * σ).trace = _
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hσ.trace, smul_eq_mul, mul_one,
    one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  exact RCLike.ofReal_re _

end HaarPureStateProof

/-- Optimal universal `1 → 2` symmetric cloning fidelity `(d + 3) / (2 * (d + 1))` in dimension
`d`. -/
def universalCloningFidelity (d : ℕ) : ℝ :=
  ((d : ℝ) + 3) / (2 * ((d : ℝ) + 1))

/-- Definitional expansion of `universalCloningFidelity`. -/
theorem universalCloningFidelity_def (d : ℕ) :
    universalCloningFidelity d = ((d : ℝ) + 3) / (2 * ((d : ℝ) + 1)) := by
  rfl

/-- For qubits (`d = 2`), optimal universal symmetric cloning achieves fidelity `5 / 6`. -/
theorem universalCloningFidelity_two : universalCloningFidelity 2 = 5 / 6 := by
  norm_num [universalCloningFidelity]

/-- For every quantum dimension `2 ≤ d`, `universalCloningFidelity d < 1`. -/
theorem universalCloningFidelity_lt_one {d : ℕ} (hd : 2 ≤ d) :
    universalCloningFidelity d < 1 := by
  rw [universalCloningFidelity_def]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
  rw [div_lt_one hden]
  linarith

/-- Asymptotic `1 → M` cloning fidelity advantage `(M - 1) / (M + 1)`. -/
def asymptoticCloningAdvantage (M : ℕ) : ℝ :=
  ((M : ℝ) - 1) / ((M : ℝ) + 1)

/-- Definitional expansion of `asymptoticCloningAdvantage`. -/
theorem asymptoticCloningAdvantage_def (M : ℕ) :
    asymptoticCloningAdvantage M = ((M : ℝ) - 1) / ((M : ℝ) + 1) := by
  rfl

/-- As the number of clones `M` grows without bound, `asymptoticCloningAdvantage M` converges to
`1`. -/
theorem tendsto_asymptoticCloningAdvantage :
    Filter.Tendsto asymptoticCloningAdvantage Filter.atTop (nhds 1) := by
  have heq : asymptoticCloningAdvantage = fun M : ℕ ↦ 1 - 2 / ((M : ℝ) + 1) := by
    ext M
    rw [asymptoticCloningAdvantage_def]
    have hden : (M : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [heq]
  have h1 : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have h2 : Filter.Tendsto (fun M : ℕ ↦ (2 : ℝ) / ((M : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h1
  simpa using tendsto_const_nhds.sub h2

/-- State-transfer cloning fidelity `F_clone(ρAC)` on the `(A, C)` marginal state. -/
def cloningTransferFidelity (ρAC : Matrix (d × d) (d × d) ℂ) : ℝ :=
  teleFidelity ρAC

/-- Definitional expansion of `cloningTransferFidelity`. -/
theorem cloningTransferFidelity_def (ρAC : Matrix (d × d) (d × d) ℂ) :
    cloningTransferFidelity ρAC = teleFidelity ρAC := by
  rfl

/-- Normalized cloning / state-transfer advantage coordinate `q₂(ρAC)`. -/
def q2CloneAdvantage (ρAC : Matrix (d × d) (d × d) ℂ) : ℝ :=
  q1TeleAdvantage ρAC

/-- Definitional expansion of `q2CloneAdvantage`. -/
theorem q2CloneAdvantage_def (ρAC : Matrix (d × d) (d × d) ℂ) :
    q2CloneAdvantage ρAC = q1TeleAdvantage ρAC := by
  rfl

/-- `q2CloneAdvantage ρAC` is nonnegative. -/
theorem q2CloneAdvantage_nonneg (ρAC : Matrix (d × d) (d × d) ℂ) : 0 ≤ q2CloneAdvantage ρAC :=
  q1TeleAdvantage_nonneg ρAC

/-- For `2 ≤ Fintype.card d` and any density matrix `ρAC`, `q2CloneAdvantage ρAC ≤ 1`. -/
theorem q2CloneAdvantage_le_one (hd : 2 ≤ Fintype.card d) {ρAC : Matrix (d × d) (d × d) ℂ}
    (hρ : ρAC.IsDensityMatrix) : q2CloneAdvantage ρAC ≤ 1 :=
  q1TeleAdvantage_le_one hd hρ

/-- `q2CloneAdvantage` vanishes on any product state `ρA ⊗ₖ ρC` of density matrices. -/
theorem q2CloneAdvantage_product_zero {ρA ρC : Matrix d d ℂ} (hρA : ρA.IsDensityMatrix)
    (hρC : ρC.IsDensityMatrix) : q2CloneAdvantage (ρA ⊗ₖ ρC) = 0 :=
  q1TeleAdvantage_product_zero hρA hρC

/-- For `2 ≤ Fintype.card d`, `q2CloneAdvantage (maxEntangledState d) = 1`. -/
theorem q2CloneAdvantage_maxEntangledState (hd : 2 ≤ Fintype.card d) :
    q2CloneAdvantage (maxEntangledState d) = 1 :=
  q1TeleAdvantage_maxEntangledState hd

/-- `q2CloneAdvantage` is invariant under local unitary conjugation `(V ⊗ₖ W) * ρAC * (V ⊗ₖ W)ᴴ`.
-/
theorem q2CloneAdvantage_conj_unitary (V W : Matrix.unitaryGroup d ℂ)
    (ρAC : Matrix (d × d) (d × d) ℂ) :
    q2CloneAdvantage
        (((V : Matrix d d ℂ) ⊗ₖ (W : Matrix d d ℂ)) * ρAC *
          ((V : Matrix d d ℂ) ⊗ₖ (W : Matrix d d ℂ))ᴴ) =
      q2CloneAdvantage ρAC :=
  q1TeleAdvantage_conj_unitary V W ρAC

/-- `q2CloneAdvantage` is convex on the set of bipartite density matrices. -/
theorem convexOn_q2CloneAdvantage :
    ConvexOn ℝ {ρ : Matrix (d × d) (d × d) ℂ | ρ.IsDensityMatrix} q2CloneAdvantage :=
  convexOn_q1TeleAdvantage

/-- `q2CloneAdvantage` is continuous on the set of bipartite density matrices. -/
theorem continuousOn_q2CloneAdvantage :
    ContinuousOn q2CloneAdvantage {ρ : Matrix (d × d) (d × d) ℂ | ρ.IsDensityMatrix} :=
  continuousOn_q1TeleAdvantage

/-- Jensen inequality for `q2CloneAdvantage` over a finite convex combination of bipartite density
matrices. -/
theorem q2CloneAdvantage_sum_smul_le {ι : Type*} {t : Finset ι} {w : ι → ℝ}
    {ρ : ι → Matrix (d × d) (d × d) ℂ} (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1)
    (hρ : ∀ i ∈ t, (ρ i).IsDensityMatrix) :
    q2CloneAdvantage (∑ i ∈ t, w i • ρ i) ≤ ∑ i ∈ t, w i * q2CloneAdvantage (ρ i) :=
  q1TeleAdvantage_sum_smul_le hw hsum hρ

end Cloning

end Papers.arxiv_2506_11741
