module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14500.DiskMatrices
public import Papers.arxiv_2509_14500.PolygonProjections
public import Papers.arxiv_2509_14500.RegularPolygonNonToeplitz

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Chan's Best Circulant Preconditioner and Polygonal-to-Disk Asymptotics

Chan's best circulant preconditioner $\mathtt{C}_B^K$ (`bestCirculant`), Frobenius orthogonality
and optimality, preservation of Hermiticity and strict positive definiteness, explicit
cyclic-polygon integral representations (`\label{eqc1}`–`\label{eqc5}`), uniform $O(1/p)$ Bessel
convergence (`p → ∞`), and $O(1/L)$ convergence of regular-polygon mass matrices
and their best circulant projections to the disk mass matrix as the side count $L \to \infty$
(Sections 4.1–4.3 of Joseph Coyle and Nilima Nigam, *"The whys and hows of conditioning of DG
plane wave Trefftz methods: a single element"*, `arXiv:2509.14500v1`), under standard Lean axioms.

## Main declarations

- **Best circulant preconditioner**: `bestCirculantCoeff`, `bestCirculant`,
  `bestCirculant_entry`, `bestCirculant_apply`, `isCirculantMatrix_bestCirculant`,
  `bestCirculant_eq_self_of_isCirculant`, `isHermitian_bestCirculant`, `posDef_bestCirculant`,
  `frobenius_inner_sub_bestCirculant_eq_zero`, `frobenius_norm_sub_bestCirculant_le`,
  `frobenius_norm_sub_bestCirculant_eq_iff`, `relDeparture_bestCirculant_le`,
  `relDeparture_bestCirculant_le_of_norm_le`.
- **Cyclic-polygon best circulant formulas (`\label{eqc1}`–`\label{eqc5}`)**:
  `bestCirculant_cyclicMassMatrix_diag`, `bestCirculant_apply_of_gt`, `bestCirculant_apply_of_lt`,
  `bestCirculant_cyclicMassMatrix_apply`, `bestCirculant_cyclicMassMatrix_apply_abs`,
  `isHermitian_bestCirculant_cyclicMassMatrix`.
- **Large-`p` Bessel asymptotics**: `norm_phase_avg_sub_besselJ_zero_le`,
  `tendsto_phase_avg_besselJ_zero`, `norm_bestCirculant_cyclicMassMatrix_sub_besselJ_le`,
  `tendsto_bestCirculant_cyclicMassMatrix_besselJ`.
- **Large-`L` polygon-to-disk convergence**: `norm_regMassMatrix_sub_diskMassMatrix_le`,
  `tendsto_regMassMatrix_diskMassMatrix`, `norm_bestCirculant_regMassMatrix_sub_diskMassMatrix_le`,
  `tendsto_bestCirculant_regMassMatrix_diskMassMatrix`.

## Source correspondence

- `CoyleNigamArxiv_2025.tex`, Section 4.1 (`L → ∞`, line 749) and Section 4.2 (`\label{eq:bcirc}`,
  lines 849–853, 984–988): `bestCirculant`, Frobenius optimality, `posDef_bestCirculant`, and
  `tendsto_regMassMatrix_diskMassMatrix`.
- `CoyleNigamArxiv_2025.tex`, Section 4.3 (`\label{eqc1}`–`\label{eqc6}`, lines 873–927):
  `bestCirculant_cyclicMassMatrix_diag`, `bestCirculant_apply_of_gt`, `bestCirculant_apply_of_lt`,
  `bestCirculant_cyclicMassMatrix_apply`, `bestCirculant_cyclicMassMatrix_apply_abs`,
  `isHermitian_bestCirculant_cyclicMassMatrix`,
  `norm_bestCirculant_cyclicMassMatrix_sub_besselJ_le`,
  `tendsto_bestCirculant_regMassMatrix_diskMassMatrix`.

## Formalization Notes

- `CoyleNigamArxiv_2025.tex`, Section 4.3 (`\label{eqc2}`, line 884) writes uppercase $P$ in place
  of $p$; (`\label{eqsum1}`, line 907) writes $b(2s + (i-j), t) = \sin(t - |i-j|\pi/p - 2s\pi/p)$
  which flips the sign of $(i-j)$ when $i < j$, though `\label{eqc5}` and `\label{eqc6}` remain
  valid for all $i, j$ (`bestCirculant_cyclicMassMatrix_apply_abs`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex Filter InnerProductSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate Matrix RealInnerProductSpace

section FrobeniusSection

open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Chan's Best Circulant Matrix $\mathtt{C}_B^K$ and Frobenius Optimality -/

/-- Entry `k` of the generating first row of Chan's best circulant preconditioner $\mathtt{C}_B^K$,
averaging `A m (m + k)` over `m : Fin p`. -/
def bestCirculantCoeff {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (k : Fin p) : ℂ :=
  ((p : ℂ)⁻¹) * ∑ m : Fin p, A m (m + k)

/-- Definitional expansion of `bestCirculantCoeff`. -/
theorem bestCirculantCoeff_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (k : Fin p) :
    bestCirculantCoeff A k = ((p : ℂ)⁻¹) * ∑ m : Fin p, A m (m + k) := by rfl

/-- Best circulant matrix $\mathtt{C}_B^K$ associated with `A`. -/
def bestCirculant {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.rowCirculant (bestCirculantCoeff A)

/-- Definitional expansion of `bestCirculant`. -/
theorem bestCirculant_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    bestCirculant A = Matrix.rowCirculant (bestCirculantCoeff A) := by rfl

/-- Cyclic-sum entrywise formula for `bestCirculant A`. -/
@[simp]
theorem bestCirculant_entry {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (i j : Fin p) :
    bestCirculant A i j = ((p : ℂ)⁻¹) * ∑ m : Fin p, A m (m + (j - i)) := by
  rw [bestCirculant_def, Matrix.rowCirculant_apply, bestCirculantCoeff_def]

/-- Diagonal-fiber entrywise formula for `bestCirculant A`, matching `\label{eq:bcirc}`:
`[\mathtt{C}_B^K]_{i, j} = \frac{1}{p} \sum_{m - n \equiv i - j \pmod p} A_{m, n}`. -/
theorem bestCirculant_apply {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (i j : Fin p) :
    bestCirculant A i j =
      ((p : ℂ)⁻¹) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin p × Fin p ↦ q.1 - q.2 = i - j), A q.1 q.2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Fin.elim0 i
  · have : NeZero p := ⟨hp.ne'⟩
    rw [bestCirculant_entry]
    congr 1
    refine Finset.sum_bij (fun m _ ↦ (m, m + (j - i))) ?_ ?_ ?_ ?_
    · intro m _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      abel
    · intro m₁ _ m₂ _ hEq
      exact congrArg Prod.fst hEq
    · intro ⟨m, n⟩ hmn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmn
      refine ⟨m, Finset.mem_univ _, Prod.ext rfl ?_⟩
      calc m + (j - i) = m - (i - j) := by abel
        _ = m - (m - n) := by rw [hmn]
        _ = n := by abel
    · intro _ _; rfl

/-- `bestCirculant A` is circulant for every `A`. -/
theorem isCirculantMatrix_bestCirculant {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    IsCirculantMatrix (bestCirculant A) :=
  (isCirculantMatrix_iff _).mpr ⟨bestCirculantCoeff A, rfl⟩

/-- `bestCirculant` preserves circulant matrices. -/
theorem bestCirculant_eq_self_of_isCirculant {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : IsCirculantMatrix A) : bestCirculant A = A := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Matrix.ext fun i ↦ i.elim0
  · have : NeZero p := ⟨hp.ne'⟩
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rcases (isCirculantMatrix_iff A).mp hA with ⟨c, rfl⟩
    ext i j
    rw [bestCirculant_entry]
    have hconst : (∑ m : Fin p, Matrix.rowCirculant c m (m + (j - i))) =
        (p : ℂ) * c (j - i) := by
      have hterm : ∀ m : Fin p, Matrix.rowCirculant c m (m + (j - i)) = c (j - i) := fun m ↦ by
        rw [Matrix.rowCirculant_apply]; congr 1; abel
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, inv_mul_cancel_left₀ hpC, Matrix.rowCirculant_apply]

/-- `bestCirculant` preserves Hermiticity. -/
theorem isHermitian_bestCirculant {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) :
    (bestCirculant A).IsHermitian := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Matrix.ext fun i ↦ i.elim0
  · have : NeZero p := ⟨hp.ne'⟩
    ext i j
    rw [Matrix.conjTranspose_apply, bestCirculant_entry, bestCirculant_entry, star_mul,
      mul_comm (star (∑ m : Fin p, _)), star_sum,
      show star ((p : ℂ)⁻¹) = ((p : ℂ)⁻¹) by simp]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (i - j))
      (fun m ↦ star (A m (m + (i - j)))) (fun m ↦ A m (m + (j - i))) fun m ↦ ?_
    dsimp only [Equiv.coe_addRight]
    have hidx : m + (i - j) + (j - i) = m := by abel
    rw [hidx]
    exact congrFun (congrFun hA.eq (m + (i - j))) m

/-- `bestCirculant` preserves strict positive definiteness. -/
theorem posDef_bestCirculant {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.PosDef) :
    (bestCirculant A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_bestCirculant hA.isHermitian)
    fun v hv ↦ ?_
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact absurd (funext fun i ↦ i.elim0) hv
  · have : NeZero p := ⟨hp.ne'⟩
    let w : Fin p → Fin p → ℂ := fun s m ↦ v (m + s)
    let q : Fin p → ℂ := fun s ↦ star (w s) ⬝ᵥ (A *ᵥ w s)
    have hquad : star v ⬝ᵥ (bestCirculant A *ᵥ v) = ((p : ℂ)⁻¹) * ∑ s : Fin p, q s := by
      calc star v ⬝ᵥ (bestCirculant A *ᵥ v)
          = ∑ i : Fin p, star (v i) * ∑ j : Fin p,
              (((p : ℂ)⁻¹) * ∑ m : Fin p, A m (m + (j - i))) * v j := by
            simp only [dotProduct, Matrix.mulVec, bestCirculant_entry, Pi.star_apply]
        _ = ((p : ℂ)⁻¹) * ∑ i : Fin p, ∑ j : Fin p, ∑ m : Fin p,
              star (v i) * (A m (m + (j - i)) * v j) := by
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => rw [Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            conv_lhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = ((p : ℂ)⁻¹) * ∑ m : Fin p, ∑ i : Fin p, ∑ j : Fin p,
              star (v i) * (A m (m + (j - i)) * v j) := by
            congr 1
            trans ∑ i : Fin p, ∑ m : Fin p, ∑ j : Fin p,
                star (v i) * (A m (m + (j - i)) * v j)
            · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
        _ = ((p : ℂ)⁻¹) * ∑ m : Fin p, ∑ s : Fin p, ∑ n : Fin p,
              star (v (m + s)) * (A m n * v (n + s)) := by
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            symm
            refine Fintype.sum_equiv (Equiv.addLeft m) _ _ fun s ↦ ?_
            dsimp only [Equiv.coe_addLeft]
            refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun n ↦ ?_
            dsimp only [Equiv.coe_addRight]
            have hidx : m + (n + s - (m + s)) = n := by abel
            rw [hidx]
        _ = ((p : ℂ)⁻¹) * ∑ s : Fin p, q s := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [q, w, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    have hq_pos : ∀ s : Fin p, (0 : ℂ) < q s := fun s ↦ by
      have hw_ne : w s ≠ 0 := by
        obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hv
        refine Function.ne_iff.mpr ⟨m₀ - s, ?_⟩
        dsimp only [w]
        rwa [sub_add_cancel]
      exact hA.dotProduct_mulVec_pos hw_ne
    have hsum_re : 0 < (∑ s : Fin p, q s).re := by
      rw [Complex.re_sum]
      exact Finset.sum_pos (fun s _ ↦ (Complex.lt_def.mp (hq_pos s)).1) Finset.univ_nonempty
    have hsum_im : (∑ s : Fin p, q s).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun s _ ↦ (Complex.lt_def.mp (hq_pos s)).2.symm
    have hpR : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
    rw [hquad, show ((p : ℂ)⁻¹) = (((p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.lt_def]
    refine ⟨?_, ?_⟩
    · rw [Complex.zero_re, Complex.re_ofReal_mul]
      exact mul_pos hpR hsum_re
    · rw [Complex.zero_im, Complex.im_ofReal_mul, hsum_im, mul_zero]

/-- Orthogonality of `A - bestCirculant A` to every complex circulant matrix `C` under the
Frobenius inner product. -/
theorem frobenius_inner_sub_bestCirculant_eq_zero {p : ℕ} (A C : Matrix (Fin p) (Fin p) ℂ)
    (hC : IsCirculantMatrix C) : ⟪A - bestCirculant A, C⟫_ℂ = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [Matrix.frobenius_inner_eq_sum_conj_mul]; simp
  · have : NeZero p := ⟨hp.ne'⟩
    rcases (isCirculantMatrix_iff C).mp hC with ⟨c, rfl⟩
    rw [Matrix.frobenius_inner_eq_sum_conj_mul]
    have hreindex : (∑ i : Fin p, ∑ j : Fin p,
          conj ((A - bestCirculant A) i j) * Matrix.rowCirculant c i j) =
        ∑ k : Fin p, (∑ m : Fin p, conj (A m (m + k) - bestCirculantCoeff A k)) * c k := by
      have hrow : ∀ m : Fin p,
          (∑ j : Fin p, conj ((A - bestCirculant A) m j) * Matrix.rowCirculant c m j) =
            ∑ k : Fin p, conj (A m (m + k) - bestCirculantCoeff A k) * c k := fun m ↦ by
        refine Fintype.sum_equiv (Equiv.addLeft m).symm _ _ fun j ↦ ?_
        have hm : m + ((Equiv.addLeft m).symm j) = j := by simp
        have hk : j - m = (Equiv.addLeft m).symm j := by
          conv_lhs => rw [← hm]
          abel
        rw [Matrix.sub_apply, bestCirculant_def, Matrix.rowCirculant_apply,
          Matrix.rowCirculant_apply, hk, hm]
      simp_rw [hrow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hreindex]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hsum : (∑ m : Fin p, (A m (m + k) - bestCirculantCoeff A k)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, bestCirculantCoeff_def, mul_inv_cancel_left₀ hpC, sub_self]
    rw [← map_sum, hsum, map_zero, zero_mul]

private lemma complex_frobenius_norm_sq_eq_of_inner_sub_eq_zero' {p : ℕ}
    {A P C : Matrix (Fin p) (Fin p) ℂ} (horth : ⟪A - P, P - C⟫_ℂ = 0) :
    ‖A - C‖ ^ 2 = ‖A - P‖ ^ 2 + ‖P - C‖ ^ 2 := by
  have hsplit : A - C = (A - P) + (P - C) := by abel
  rw [hsplit, @norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]

private lemma isCirculantMatrix_sub {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℂ}
    (hA : IsCirculantMatrix A) (hB : IsCirculantMatrix B) : IsCirculantMatrix (A - B) := by
  rcases (isCirculantMatrix_iff A).mp hA with ⟨a, rfl⟩
  rcases (isCirculantMatrix_iff B).mp hB with ⟨b, rfl⟩
  exact (isCirculantMatrix_iff _).mpr ⟨a - b, (Matrix.rowCirculant_sub a b).symm⟩

/-- Chan's Frobenius optimality: `bestCirculant A` minimizes the Frobenius distance to `A` among all
complex circulant matrices `C`. -/
theorem frobenius_norm_sub_bestCirculant_le {p : ℕ} (A C : Matrix (Fin p) (Fin p) ℂ)
    (hC : IsCirculantMatrix C) : ‖A - bestCirculant A‖ ≤ ‖A - C‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hsq := complex_frobenius_norm_sq_eq_of_inner_sub_eq_zero'
    (frobenius_inner_sub_bestCirculant_eq_zero A _
      (isCirculantMatrix_sub (isCirculantMatrix_bestCirculant A) hC))
  linarith [sq_nonneg ‖bestCirculant A - C‖]

/-- Uniqueness of Chan's best circulant matrix in Frobenius norm. -/
theorem frobenius_norm_sub_bestCirculant_eq_iff {p : ℕ} (A C : Matrix (Fin p) (Fin p) ℂ)
    (hC : IsCirculantMatrix C) : ‖A - C‖ = ‖A - bestCirculant A‖ ↔ C = bestCirculant A := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := complex_frobenius_norm_sq_eq_of_inner_sub_eq_zero'
    (frobenius_inner_sub_bestCirculant_eq_zero A _
      (isCirculantMatrix_sub (isCirculantMatrix_bestCirculant A) hC))
  rw [heq] at hsq
  have h0 : ‖bestCirculant A - C‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm

/-- Upper bound on the relative Frobenius departure to `bestCirculant A` against any circulant
matrix `C`. -/
theorem relDeparture_bestCirculant_le {p : ℕ} (A C : Matrix (Fin p) (Fin p) ℂ)
    (hC : IsCirculantMatrix C) :
    relDeparture A (bestCirculant A) ≤ ‖A - C‖ / ((p : ℝ) * ‖bestCirculant A‖) := by
  rw [relDeparture_def]
  exact div_le_div_of_nonneg_right (frobenius_norm_sub_bestCirculant_le A C hC) (by positivity)

/-- Relative Frobenius departure optimality of `bestCirculant A` among nonzero circulant matrices
`C` satisfying `‖C‖ ≤ ‖bestCirculant A‖`. -/
theorem relDeparture_bestCirculant_le_of_norm_le {p : ℕ} (A C : Matrix (Fin p) (Fin p) ℂ)
    (hC : IsCirculantMatrix C) (hC0 : C ≠ 0) (hnorm : ‖C‖ ≤ ‖bestCirculant A‖) :
    relDeparture A (bestCirculant A) ≤ relDeparture A C := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact absurd (Matrix.ext fun i ↦ i.elim0) hC0
    · exact Nat.cast_pos.mpr hp
  have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC0
  have hden_pos : 0 < (p : ℝ) * ‖C‖ := mul_pos hp_pos hC_pos
  have hden_le : (p : ℝ) * ‖C‖ ≤ (p : ℝ) * ‖bestCirculant A‖ :=
    mul_le_mul_of_nonneg_left hnorm hp_pos.le
  calc relDeparture A (bestCirculant A)
      ≤ ‖A - C‖ / ((p : ℝ) * ‖bestCirculant A‖) := relDeparture_bestCirculant_le A C hC
    _ ≤ ‖A - C‖ / ((p : ℝ) * ‖C‖) := div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le
    _ = relDeparture A C := (relDeparture_def A C).symm

/-- Every circulant matrix is Toeplitz, so `complexToeplitzProj A` is at least as close to `A` in
Frobenius norm as `bestCirculant A`. -/
theorem frobenius_norm_sub_complexToeplitzProj_le_bestCirculant {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) : ‖A - complexToeplitzProj A‖ ≤ ‖A - bestCirculant A‖ :=
  frobenius_norm_sub_complexToeplitzProj_le A (bestCirculant A)
    (isCirculantMatrix_bestCirculant A).isToeplitz

end FrobeniusSection

/-! ### 2. Closer Look at $\mathtt{C}_B^{\mathrm{cyclic}}$ (`\label{eqc1}`–`\label{eqc5}`) -/

/-- Diagonal entries of `bestCirculant (cyclicMassMatrix P κ p)` equal the polygon perimeter
(`CoyleNigamArxiv_2025.tex`, line 877). -/
theorem bestCirculant_cyclicMassMatrix_diag {L : ℕ} (P : CyclicPolygon L) (κ : ℝ)
    {p : ℕ} [NeZero p] (i : Fin p) :
    bestCirculant (cyclicMassMatrix P κ p) i i = (P.perimeter : ℂ) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [bestCirculant_entry, sub_self]
  simp only [add_zero, cyclicMassMatrix_diag_eq_perimeter, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hpC]

private lemma fin_sub_val_of_lt {p : ℕ} {i j : Fin p} (hij : j < i) :
    (i - j).1 = i.1 - j.1 := by
  have : NeZero p := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  have hsum : (j + (i - j)).1 = i.1 := congrArg Fin.val (add_sub_cancel j i)
  rw [Fin.val_add] at hsum
  have hlt1 : j.1 < i.1 := hij
  rcases lt_or_ge (j.1 + (i - j).1) p with h | h
  · rw [Nat.mod_eq_of_lt h] at hsum; omega
  · have hsub : j.1 + (i - j).1 - p < p := by
      have := j.isLt; have := (i - j).isLt; omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hsub] at hsum; omega

/-- Off-diagonal split formula `\label{eqc1}` (`j < i`, lower-triangular entries) for
`bestCirculant A i j`. -/
theorem bestCirculant_apply_of_gt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) {i j : Fin p}
    (hij : j < i) :
    bestCirculant A i j =
      ((p : ℂ)⁻¹) *
        ((∑ s ∈ (Finset.Ico 0 (p - (i.1 - j.1))).attach,
            A ⟨s.1 + (i.1 - j.1), by have := Finset.mem_Ico.mp s.2; omega⟩
              ⟨s.1, by have := Finset.mem_Ico.mp s.2; omega⟩) +
          (∑ s ∈ (Finset.Ico (p - (i.1 - j.1)) p).attach,
            A ⟨s.1 + (i.1 - j.1) - p,
                by have := Finset.mem_Ico.mp s.2; have := i.isLt; omega⟩
              ⟨s.1, by have := Finset.mem_Ico.mp s.2; omega⟩)) := by
  have : NeZero p := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  rw [bestCirculant_entry]
  congr 1
  have hre : (∑ m : Fin p, A m (m + (j - i))) = ∑ s : Fin p, A (s + (i - j)) s := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight (i - j)) _ _ fun s ↦ ?_
    dsimp only [Equiv.coe_addRight]
    congr 1; abel
  rw [hre, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
    (fun s ↦ s.1 < p - (i.1 - j.1))]
  have hd_eq : (i - j).1 = i.1 - j.1 := fin_sub_val_of_lt hij
  congr 1
  · refine Finset.sum_bij
      (fun s hs ↦ ⟨s.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hs).2⟩⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro s₁ _ s₂ _ hEq; exact Fin.ext (congrArg Subtype.val hEq)
    · intro ⟨s, hs⟩ _
      have hsI := Finset.mem_Ico.mp hs
      have hsp : s < p := by omega
      refine ⟨⟨s, hsp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsI.2⟩, Subtype.ext rfl⟩
    · intro s hs
      have hlt : s.1 < p - (i.1 - j.1) := (Finset.mem_filter.mp hs).2
      congr 1
      apply Fin.ext
      rw [Fin.val_add, hd_eq]
      exact Nat.mod_eq_of_lt (by omega)
  · refine Finset.sum_bij
      (fun s hs ↦ ⟨s.1, Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt (Finset.mem_filter.mp hs).2, s.isLt⟩⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro s₁ _ s₂ _ hEq; exact Fin.ext (congrArg Subtype.val hEq)
    · intro ⟨s, hs⟩ _
      have hsI := Finset.mem_Ico.mp hs
      refine ⟨⟨s, hsI.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr hsI.1⟩,
        Subtype.ext rfl⟩
    · intro s hs
      have hge : p - (i.1 - j.1) ≤ s.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hs).2
      congr 1
      apply Fin.ext
      rw [Fin.val_add, hd_eq]
      have hge_p : p ≤ s.1 + (i.1 - j.1) := by omega
      have hsub_lt : s.1 + (i.1 - j.1) - p < p := by have := i.isLt; omega
      rw [Nat.mod_eq_sub_mod hge_p, Nat.mod_eq_of_lt hsub_lt]

/-- Off-diagonal split formula `\label{eqc2}` (`i < j`, upper-triangular entries, repairing `P` to
`p`) for `bestCirculant A i j`. -/
theorem bestCirculant_apply_of_lt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) {i j : Fin p}
    (hij : i < j) :
    bestCirculant A i j =
      ((p : ℂ)⁻¹) *
        ((∑ s ∈ (Finset.Ico 0 (p - (j.1 - i.1))).attach,
            A ⟨s.1, by have := Finset.mem_Ico.mp s.2; omega⟩
              ⟨s.1 + (j.1 - i.1), by have := Finset.mem_Ico.mp s.2; omega⟩) +
          (∑ s ∈ (Finset.Ico (p - (j.1 - i.1)) p).attach,
            A ⟨s.1, by have := Finset.mem_Ico.mp s.2; omega⟩
              ⟨s.1 + (j.1 - i.1) - p,
                by have := Finset.mem_Ico.mp s.2; have := j.isLt; omega⟩)) := by
  have : NeZero p := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
  rw [bestCirculant_entry, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
    (fun s ↦ s.1 < p - (j.1 - i.1))]
  have hd_eq : (j - i).1 = j.1 - i.1 := fin_sub_val_of_lt hij
  congr 2
  · refine Finset.sum_bij
      (fun s hs ↦ ⟨s.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hs).2⟩⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro s₁ _ s₂ _ hEq; exact Fin.ext (congrArg Subtype.val hEq)
    · intro ⟨s, hs⟩ _
      have hsI := Finset.mem_Ico.mp hs
      have hsp : s < p := by omega
      refine ⟨⟨s, hsp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsI.2⟩, Subtype.ext rfl⟩
    · intro s hs
      have hlt : s.1 < p - (j.1 - i.1) := (Finset.mem_filter.mp hs).2
      congr 1
      apply Fin.ext
      rw [Fin.val_add, hd_eq]
      exact Nat.mod_eq_of_lt (by omega)
  · refine Finset.sum_bij
      (fun s hs ↦ ⟨s.1, Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt (Finset.mem_filter.mp hs).2, s.isLt⟩⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro s₁ _ s₂ _ hEq; exact Fin.ext (congrArg Subtype.val hEq)
    · intro ⟨s, hs⟩ _
      have hsI := Finset.mem_Ico.mp hs
      refine ⟨⟨s, hsI.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr hsI.1⟩,
        Subtype.ext rfl⟩
    · intro s hs
      have hge : p - (j.1 - i.1) ≤ s.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hs).2
      congr 1
      apply Fin.ext
      rw [Fin.val_add, hd_eq]
      have hge_p : p ≤ s.1 + (j.1 - i.1) := by omega
      have hsub_lt : s.1 + (j.1 - i.1) - p < p := by have := j.isLt; omega
      rw [Nat.mod_eq_sub_mod hge_p, Nat.mod_eq_of_lt hsub_lt]

private lemma aCoeff_mul_bCoeff_fin_add_sub {p : ℕ} [NeZero p] (i j s : Fin p) (t : ℝ) :
    aCoeff p (((s + (i - j)).1 : ℤ) - (s.1 : ℤ)) *
        bCoeff p (((s + (i - j)).1 : ℤ) + (s.1 : ℤ)) t =
      aCoeff p ((i.1 : ℤ) - j.1) * bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t := by
  have hp : p ≠ 0 := NeZero.ne p
  have hk1 : ((j.1 : ℤ) + ((i - j).1 : ℤ) - (i.1 : ℤ) = 0) ∨
      ((j.1 : ℤ) + ((i - j).1 : ℤ) - (i.1 : ℤ) = (p : ℤ)) := by
    have hsum : (j + (i - j)).1 = i.1 := congrArg Fin.val (add_sub_cancel j i)
    rw [Fin.val_add] at hsum
    rcases lt_or_ge (j.1 + (i - j).1) p with h | h
    · rw [Nat.mod_eq_of_lt h] at hsum; left; omega
    · have hsub : j.1 + (i - j).1 - p < p := by
        have := j.isLt; have := (i - j).isLt; omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hsub] at hsum; right; omega
  have hk2 : ((s.1 : ℤ) + ((i - j).1 : ℤ) - ((s + (i - j)).1 : ℤ) = 0) ∨
      ((s.1 : ℤ) + ((i - j).1 : ℤ) - ((s + (i - j)).1 : ℤ) = (p : ℤ)) := by
    rcases lt_or_ge (s.1 + (i - j).1) p with h | h
    · have hmod : (s + (i - j)).1 = s.1 + (i - j).1 := by
        rw [Fin.val_add, Nat.mod_eq_of_lt h]
      left; omega
    · have hsub : s.1 + (i - j).1 - p < p := by
        have := s.isLt; have := (i - j).isLt; omega
      have hmod : (s + (i - j)).1 = s.1 + (i - j).1 - p := by
        rw [Fin.val_add, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hsub]
      right; omega
  rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2
  · have ha : ((s + (i - j)).1 : ℤ) - (s.1 : ℤ) = (i.1 : ℤ) - j.1 := by omega
    have hb : ((s + (i - j)).1 : ℤ) + (s.1 : ℤ) = 2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1) := by omega
    rw [ha, hb]
  · have ha : ((s + (i - j)).1 : ℤ) - (s.1 : ℤ) = ((i.1 : ℤ) - j.1) - p := by omega
    have hb : ((s + (i - j)).1 : ℤ) + (s.1 : ℤ) =
        (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) - p := by omega
    rw [ha, hb, aCoeff_sub_period hp, bCoeff_sub_period hp]; ring
  · have ha : ((s + (i - j)).1 : ℤ) - (s.1 : ℤ) = ((i.1 : ℤ) - j.1) + p := by omega
    have hb : ((s + (i - j)).1 : ℤ) + (s.1 : ℤ) =
        (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) + p := by omega
    rw [ha, hb, aCoeff_add_period hp, bCoeff_add_period hp]; ring
  · have ha : ((s + (i - j)).1 : ℤ) - (s.1 : ℤ) = (i.1 : ℤ) - j.1 := by omega
    have hb : ((s + (i - j)).1 : ℤ) + (s.1 : ℤ) = 2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1) := by omega
    rw [ha, hb]

private lemma CyclicPolygon.continuousOn_edgeRadius' {L : ℕ} (P : CyclicPolygon L) (ℓ : Fin L) :
    ContinuousOn (P.edgeRadius ℓ) (Set.Icc (P.θ ℓ) (P.nextAngle ℓ)) := by
  have hden : ∀ t ∈ Set.Icc (P.θ ℓ) (P.nextAngle ℓ),
      Real.cos ((P.nextAngle ℓ + P.θ ℓ) / 2 - t) ≠ 0 := fun t ht ↦ by
    have hcos_t : 0 < Real.cos ((P.nextAngle ℓ + P.θ ℓ) / 2 - t) :=
      Real.cos_pos_of_mem_Ioo (x := (P.nextAngle ℓ + P.θ ℓ) / 2 - t)
        ⟨by linarith [ht.2, P.nextAngle_sub_θ_lt_pi ℓ],
         by linarith [ht.1, P.nextAngle_sub_θ_lt_pi ℓ]⟩
    exact hcos_t.ne'
  have heq : P.edgeRadius ℓ = fun t : ℝ ↦
      P.h * Real.cos ((P.nextAngle ℓ - P.θ ℓ) / 2) /
        Real.cos ((P.nextAngle ℓ + P.θ ℓ) / 2 - t) := funext (P.edgeRadius_def ℓ)
  rw [heq]
  exact ContinuousOn.div continuousOn_const
    (Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn hden

private lemma CyclicPolygon.continuousOn_edgeArcLength' {L : ℕ} (P : CyclicPolygon L)
    (ℓ : Fin L) : ContinuousOn (P.edgeArcLength ℓ) (Set.Icc (P.θ ℓ) (P.nextAngle ℓ)) := by
  have hden : ∀ t ∈ Set.Icc (P.θ ℓ) (P.nextAngle ℓ),
      (Real.cos ((P.nextAngle ℓ + P.θ ℓ) / 2 - t)) ^ 2 ≠ 0 := fun t ht ↦ by
    have hcos_t : 0 < Real.cos ((P.nextAngle ℓ + P.θ ℓ) / 2 - t) :=
      Real.cos_pos_of_mem_Ioo (x := (P.nextAngle ℓ + P.θ ℓ) / 2 - t)
        ⟨by linarith [ht.2, P.nextAngle_sub_θ_lt_pi ℓ],
         by linarith [ht.1, P.nextAngle_sub_θ_lt_pi ℓ]⟩
    exact pow_ne_zero 2 hcos_t.ne'
  have heq : P.edgeArcLength ℓ = fun t : ℝ ↦
      P.h * |Real.cos ((P.nextAngle ℓ - P.θ ℓ) / 2)| /
        (Real.cos ((P.nextAngle ℓ + P.θ ℓ) / 2 - t)) ^ 2 := funext (P.edgeArcLength_def ℓ)
  rw [heq]
  exact ContinuousOn.div continuousOn_const
    ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).pow 2).continuousOn hden

private lemma CyclicPolygon.intervalIntegrable_phase_edge {L : ℕ} (P : CyclicPolygon L) (κ : ℝ)
    (p : ℕ) (a : ℝ) (n : ℤ) (ℓ : Fin L) :
    IntervalIntegrable (fun t : ℝ ↦
      Complex.exp (Complex.I * (κ * P.edgeRadius ℓ t * a * bCoeff p n t : ℝ)) *
        (P.edgeArcLength ℓ t : ℂ)) volume (P.θ ℓ) (P.nextAngle ℓ) := by
  have hIcc : Set.uIcc (P.θ ℓ) (P.nextAngle ℓ) = Set.Icc (P.θ ℓ) (P.nextAngle ℓ) :=
    Set.uIcc_of_le (P.θ_lt_nextAngle ℓ).le
  have hr := Complex.continuous_ofReal.comp_continuousOn (P.continuousOn_edgeRadius' ℓ)
  have hg := Complex.continuous_ofReal.comp_continuousOn (P.continuousOn_edgeArcLength' ℓ)
  have hb : Continuous fun t : ℝ ↦ (bCoeff p n t : ℂ) := by
    simp_rw [bCoeff_def]; fun_prop
  have harg : ContinuousOn (fun t : ℝ ↦
      Complex.I * (κ : ℂ) * (P.edgeRadius ℓ t : ℂ) * (a : ℂ) * (bCoeff p n t : ℂ))
      (Set.Icc (P.θ ℓ) (P.nextAngle ℓ)) :=
    (((continuousOn_const.mul hr).mul continuousOn_const).mul hb.continuousOn)
  have heq : (fun t : ℝ ↦ Complex.exp (Complex.I *
      (κ * P.edgeRadius ℓ t * a * bCoeff p n t : ℝ)) * (P.edgeArcLength ℓ t : ℂ)) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * (P.edgeRadius ℓ t : ℂ) * (a : ℂ) *
        (bCoeff p n t : ℂ)) * (P.edgeArcLength ℓ t : ℂ) := by
    ext t; congr 2; push_cast; ring
  rw [heq]
  exact ((Complex.continuous_exp.comp_continuousOn harg).mul hg).intervalIntegrable_of_Icc
    (P.θ_lt_nextAngle ℓ).le

/-- Unified polar edge-integral representation of `bestCirculant (cyclicMassMatrix P κ p)`
matching `\label{eqc3}`–`\label{eqc5}` (with exact signed offset `2s + (i - j)`). -/
theorem bestCirculant_cyclicMassMatrix_apply {L : ℕ} (P : CyclicPolygon L) (κ : ℝ)
    {p : ℕ} [NeZero p] (i j : Fin p) :
    bestCirculant (cyclicMassMatrix P κ p) i j =
      ∑ ℓ : Fin L, ∫ t in P.θ ℓ..P.nextAngle ℓ,
        (((p : ℂ)⁻¹) * ∑ s : Fin p,
          Complex.exp (Complex.I * (κ * P.edgeRadius ℓ t *
            aCoeff p ((i.1 : ℤ) - j.1) *
            bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t : ℝ))) *
          (P.edgeArcLength ℓ t : ℂ) := by
  rw [bestCirculant_entry]
  have hre : (∑ m : Fin p, cyclicMassMatrix P κ p m (m + (j - i))) =
      ∑ s : Fin p, cyclicMassMatrix P κ p (s + (i - j)) s := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight (i - j)) _ _ fun s ↦ ?_
    dsimp only [Equiv.coe_addRight]
    congr 1; abel
  rw [hre]
  have hterm : ∀ s : Fin p, cyclicMassMatrix P κ p (s + (i - j)) s =
      ∑ ℓ : Fin L, ∫ t in P.θ ℓ..P.nextAngle ℓ,
        Complex.exp (Complex.I * (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1) *
          bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t : ℝ)) *
          (P.edgeArcLength ℓ t : ℂ) := fun s ↦ by
    rw [cyclicMassMatrix_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 2
    have hprod := aCoeff_mul_bCoeff_fin_add_sub i j s t
    have hC : ((κ * P.edgeRadius ℓ t * (aCoeff p (((s + (i - j)).1 : ℤ) - s.1) *
          bCoeff p (((s + (i - j)).1 : ℤ) + s.1) t) : ℝ) : ℂ) =
        ((κ * P.edgeRadius ℓ t * (aCoeff p ((i.1 : ℤ) - j.1) *
          bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t) : ℝ) : ℂ) := by
      rw [hprod]
    push_cast at hC ⊢
    linear_combination Complex.I * hC
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← intervalIntegral.integral_finsetSum (fun s _ ↦
      P.intervalIntegrable_phase_edge κ p (aCoeff p ((i.1 : ℤ) - j.1))
        (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) ℓ),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc]

private lemma bCoeff_sub_two_mul_nat_period {p : ℕ} (hp : p ≠ 0) (n : ℤ) (q : ℕ) (t : ℝ) :
    bCoeff p (n - (2 * (q : ℤ)) * p) t = bCoeff p n t := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hang : t - dirAngle p (n - (2 * (q : ℤ)) * p) / 2 =
      (t - dirAngle p n / 2) + (q : ℕ) * (2 * Real.pi) := by
    simp only [dirAngle_def, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    field_simp [hpR]; ring
  rw [bCoeff_def, hang, Real.sin_add_nat_mul_two_pi, bCoeff_def]

/-- Exact `\label{eqc5}` integral representation of `bestCirculant (cyclicMassMatrix P κ p)`
using `bCoeff p (2 * s + |(i : ℤ) - j|) t`. -/
theorem bestCirculant_cyclicMassMatrix_apply_abs {L : ℕ} (P : CyclicPolygon L) (κ : ℝ)
    {p : ℕ} [NeZero p] (i j : Fin p) :
    bestCirculant (cyclicMassMatrix P κ p) i j =
      ∑ ℓ : Fin L, ∫ t in P.θ ℓ..P.nextAngle ℓ,
        (((p : ℂ)⁻¹) * ∑ s : Fin p,
          Complex.exp (Complex.I * (κ * P.edgeRadius ℓ t *
            aCoeff p ((i.1 : ℤ) - j.1) *
            bCoeff p (2 * (s.1 : ℤ) + |(i.1 : ℤ) - j.1|) t : ℝ))) *
          (P.edgeArcLength ℓ t : ℂ) := by
  rw [bestCirculant_cyclicMassMatrix_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 2
  by_cases hle : j ≤ i
  · have habs : |(i.1 : ℤ) - j.1| = (i.1 : ℤ) - j.1 :=
      abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hle))
    rw [habs]
  · have hij : i < j := lt_of_not_ge hle
    have hij_nat : i.1 ≤ j.1 := (Fin.lt_def.mp hij).le
    have habs : |(i.1 : ℤ) - j.1| = (j.1 : ℤ) - i.1 := by
      rw [abs_of_neg (sub_neg.mpr (Int.ofNat_lt.mpr hij))]; ring
    rw [habs]
    symm
    refine Fintype.sum_equiv (Equiv.addRight (j - i)) _ _ fun s ↦ ?_
    dsimp only [Equiv.coe_addRight]
    symm
    have hd_eq : (j - i).1 = j.1 - i.1 := fin_sub_val_of_lt hij
    have hp : p ≠ 0 := NeZero.ne p
    rcases lt_or_ge (s.1 + (j.1 - i.1)) p with h | h
    · have hval : (s + (j - i)).1 = s.1 + (j.1 - i.1) := by
        rw [Fin.val_add, hd_eq, Nat.mod_eq_of_lt h]
      have harg : 2 * (((s + (j - i)).1 : ℕ) : ℤ) + ((i.1 : ℤ) - j.1) =
          2 * (s.1 : ℤ) + ((j.1 : ℤ) - i.1) := by
        rw [hval, Nat.cast_add, Nat.cast_sub hij_nat]; ring
      rw [harg]
    · have hsub_lt : s.1 + (j.1 - i.1) - p < p := by have := s.isLt; have := j.isLt; omega
      have hval : (s + (j - i)).1 = s.1 + (j.1 - i.1) - p := by
        rw [Fin.val_add, hd_eq, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hsub_lt]
      have harg : 2 * (((s + (j - i)).1 : ℕ) : ℤ) + ((i.1 : ℤ) - j.1) =
          (2 * (s.1 : ℤ) + ((j.1 : ℤ) - i.1)) - (2 * ((1 : ℕ) : ℤ)) * p := by
        rw [hval, Nat.cast_sub h, Nat.cast_add, Nat.cast_sub hij_nat]; ring
      rw [harg, bCoeff_sub_two_mul_nat_period hp _ 1 t]

/-- `bestCirculant (cyclicMassMatrix P κ p)` is Hermitian. -/
theorem isHermitian_bestCirculant_cyclicMassMatrix {L : ℕ} (P : CyclicPolygon L) (κ : ℝ)
    (p : ℕ) : (bestCirculant (cyclicMassMatrix P κ p)).IsHermitian :=
  isHermitian_bestCirculant (isHermitian_cyclicMassMatrix P κ p)

/-! ### 3. Large-`p` Uniform Bessel Convergence -/

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  calc 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)|
      ≤ 2 * |(x - y) / 2| * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) zero_le_two)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = |x - y| := by rw [mul_one, abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring

private lemma norm_exp_I_sub_exp_I_le (α β : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)‖ ≤ |α - β| := by
  have hsplit : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp ((β : ℂ) * Complex.I) *
        (Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hsplit, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Complex.norm_exp_ofReal_mul_I_sub_one_le (α - β)

/-- Uniform $O(1/p)$ midpoint Riemann-sum bound comparing the `p`-point phase average
`p⁻¹ ∑_{s=0}^{p-1} exp(i A sin(φ - 2π s / p))` with `J₀(A)`. -/
theorem norm_phase_avg_sub_besselJ_zero_le (A φ : ℝ) {p : ℕ} (hp : 0 < p) :
    ‖((p : ℂ)⁻¹) * ∑ s : Fin p,
        Complex.exp (Complex.I * (A * Real.sin (φ - 2 * Real.pi * (s.1 : ℝ) / (p : ℝ)) : ℝ)) -
      (Real.besselJ 0 A : ℂ)‖ ≤ |A| * Real.pi / (p : ℝ) := by
  let δ : ℝ := Real.pi / (p : ℝ)
  let θs : ℕ → ℝ := fun s ↦ 2 * Real.pi * (s : ℝ) / (p : ℝ)
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (A * Real.sin (φ - θ) : ℝ))
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpi2_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hpi2_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hg_cont : Continuous g := by
    have heq : g = fun θ ↦ Complex.exp (((A * Real.sin (φ - θ) : ℝ) : ℂ) * Complex.I) := by
      ext θ; dsimp only [g]; rw [mul_comm Complex.I _]
    rw [heq]; fun_prop
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp only [g]
    rw [show φ - (θ + 2 * Real.pi) = (φ - θ) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
  have hJ0 : (Real.besselJ 0 A : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    have hJ := besselJ_int_eq_integral_two_pi 0 A
    simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero] at hJ
    rw [hJ]
    congr 1
    let h : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (A : ℂ) * Real.sin u)
    have hh_per : Function.Periodic h (2 * Real.pi) := fun u ↦ by
      simp only [h, Real.sin_add_two_pi]
    have hcomp := intervalIntegral.integral_comp_sub_left h φ (a := 0) (b := 2 * Real.pi)
    rw [sub_zero] at hcomp
    have hshift := hh_per.intervalIntegral_add_eq (φ - 2 * Real.pi) 0
    rw [show φ - 2 * Real.pi + 2 * Real.pi = φ by ring, zero_add] at hshift
    change ∫ u in (0 : ℝ)..(2 * Real.pi), h u = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
    rw [← hshift, ← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [h, g, Complex.ofReal_mul, mul_assoc]
  have hshift_g : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∫ θ in (-δ)..(2 * Real.pi - δ), g θ := by
    have hs := hg_per.intervalIntegral_add_eq (-δ) 0
    rw [zero_add, show -δ + 2 * Real.pi = 2 * Real.pi - δ by ring] at hs
    exact hs.symm
  let a : ℕ → ℝ := fun k ↦ θs k - δ
  have ha0 : a 0 = -δ := by simp [a, θs]
  have hap : a p = 2 * Real.pi - δ := by
    simp only [a, θs]; rw [mul_div_cancel_right₀ _ hpR]
  have hsplit_int : ∫ θ in (-δ)..(2 * Real.pi - δ), g θ =
      ∑ s : Fin p, ∫ θ in (θs s.1 - δ)..(θs s.1 + δ), g θ := by
    rw [← ha0, ← hap, ← intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hg_cont.intervalIntegrable (a k) (a (k + 1))),
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∫ θ in (θs k - δ)..(θs k + δ), g θ) p]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hak1 : a (k + 1) = θs k + δ := by
      simp only [a, θs, δ, Nat.cast_add, Nat.cast_one]; field_simp [hpR]; ring
    rw [hak1]
  have havg_rewrite : ((p : ℂ)⁻¹) * ∑ s : Fin p, g (θs s.1) =
      (2 * (Real.pi : ℂ))⁻¹ * ∑ s : Fin p, ∫ θ in (θs s.1 - δ)..(θs s.1 + δ), g (θs s.1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [intervalIntegral.integral_const, Complex.real_smul,
      show (θs s.1 + δ) - (θs s.1 - δ) = 2 * Real.pi / (p : ℝ) by dsimp [δ]; ring]
    push_cast
    field_simp [hpi2_ne, hpC]
  have hdiff_eq : ((p : ℂ)⁻¹) * ∑ s : Fin p,
        Complex.exp (Complex.I * (A * Real.sin (φ - 2 * Real.pi * (s.1 : ℝ) / (p : ℝ)) : ℝ)) -
      (Real.besselJ 0 A : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ * ∑ s : Fin p,
        ∫ θ in (θs s.1 - δ)..(θs s.1 + δ), (g (θs s.1) - g θ) := by
    have hsum_eq : (∑ s : Fin p,
        Complex.exp (Complex.I * (A * Real.sin (φ - 2 * Real.pi * (s.1 : ℝ) / (p : ℝ)) : ℝ))) =
        ∑ s : Fin p, g (θs s.1) := rfl
    rw [hsum_eq, havg_rewrite, hJ0, hshift_g, hsplit_int, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hg_cont.intervalIntegrable _ _)]
  rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hterm_le : ∀ s : Fin p,
      ‖∫ θ in (θs s.1 - δ)..(θs s.1 + δ), (g (θs s.1) - g θ)‖ ≤ |A| * δ * (2 * δ) := fun s ↦ by
    have hconst : ∀ θ ∈ Set.uIoc (θs s.1 - δ) (θs s.1 + δ), ‖g (θs s.1) - g θ‖ ≤ |A| * δ := by
      intro θ hθ
      have hδ0 : 0 ≤ δ := div_nonneg Real.pi_pos.le (Nat.cast_nonneg p)
      rw [Set.uIoc_of_le (by linarith)] at hθ
      have hθ_dist : |θ - θs s.1| ≤ δ := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hnorm : ‖g (θs s.1) - g θ‖ ≤ |A * Real.sin (φ - θs s.1) - A * Real.sin (φ - θ)| := by
        have h1 := norm_exp_I_sub_exp_I_le (A * Real.sin (φ - θs s.1)) (A * Real.sin (φ - θ))
        simpa [g, mul_comm Complex.I _] using h1
      calc ‖g (θs s.1) - g θ‖
          ≤ |A * Real.sin (φ - θs s.1) - A * Real.sin (φ - θ)| := hnorm
        _ = |A| * |Real.sin (φ - θs s.1) - Real.sin (φ - θ)| := by rw [← mul_sub, abs_mul]
        _ ≤ |A| * |(φ - θs s.1) - (φ - θ)| :=
            mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) (abs_nonneg A)
        _ = |A| * |θ - θs s.1| := by
            congr 1; rw [show (φ - θs s.1) - (φ - θ) = θ - θs s.1 by ring]
        _ ≤ |A| * δ := mul_le_mul_of_nonneg_left hθ_dist (abs_nonneg A)
    have hlen : |(θs s.1 + δ) - (θs s.1 - δ)| = 2 * δ := by
      rw [show (θs s.1 + δ) - (θs s.1 - δ) = 2 * δ by ring,
        abs_of_nonneg (by dsimp [δ]; positivity)]
    calc ‖∫ θ in (θs s.1 - δ)..(θs s.1 + δ), (g (θs s.1) - g θ)‖
        ≤ (|A| * δ) * |(θs s.1 + δ) - (θs s.1 - δ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hconst
      _ = |A| * δ * (2 * δ) := by rw [hlen]
  calc (2 * Real.pi)⁻¹ * ‖∑ s : Fin p, ∫ θ in (θs s.1 - δ)..(θs s.1 + δ), (g (θs s.1) - g θ)‖
      ≤ (2 * Real.pi)⁻¹ * ∑ s : Fin p, ‖∫ θ in (θs s.1 - δ)..(θs s.1 + δ), (g (θs s.1) - g θ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∑ _s : Fin p, (|A| * δ * (2 * δ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hterm_le s) (by positivity)
    _ = (2 * Real.pi)⁻¹ * ((p : ℝ) * (|A| * δ * (2 * δ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = |A| * Real.pi / (p : ℝ) := by
        dsimp [δ]; field_simp [hpR, Real.pi_ne_zero]

/-- Uniform convergence of the `p`-point phase average to `J₀(A)` as `p → ∞`. -/
theorem tendsto_phase_avg_besselJ_zero (A φ : ℝ) :
    Tendsto (fun p : ℕ ↦ ((p : ℂ)⁻¹) * ∑ s : Fin p,
        Complex.exp (Complex.I * (A * Real.sin (φ - 2 * Real.pi * (s.1 : ℝ) / (p : ℝ)) : ℝ)))
      atTop (nhds (Real.besselJ 0 A : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun p : ℕ ↦ |A| * Real.pi / (p : ℝ))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with p hp
    exact norm_phase_avg_sub_besselJ_zero_le A φ hp
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma CyclicPolygon.edgeRadius_le_h' {L : ℕ} (P : CyclicPolygon L) (ℓ : Fin L)
    {t : ℝ} (ht : t ∈ Set.Icc (P.θ ℓ) (P.nextAngle ℓ)) : P.edgeRadius ℓ t ≤ P.h := by
  have hcos_Δ : 0 < Real.cos ((P.nextAngle ℓ - P.θ ℓ) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [P.θ_lt_nextAngle ℓ, Real.pi_pos],
      by linarith [P.nextAngle_sub_θ_lt_pi ℓ]⟩
  have hcos_ge : Real.cos ((P.nextAngle ℓ - P.θ ℓ) / 2) ≤
      Real.cos ((P.nextAngle ℓ + P.θ ℓ) / 2 - t) := by
    rw [← Real.cos_abs ((P.nextAngle ℓ + P.θ ℓ) / 2 - t)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [P.nextAngle_sub_θ_lt_pi ℓ, Real.pi_pos])
      (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hcos_t : 0 < Real.cos ((P.nextAngle ℓ + P.θ ℓ) / 2 - t) :=
    lt_of_lt_of_le hcos_Δ hcos_ge
  rw [CyclicPolygon.edgeRadius_def, mul_div_assoc, mul_le_iff_le_one_right P.h_pos,
    div_le_one hcos_t]
  exact hcos_ge

private lemma CyclicPolygon.edgeArcLength_nonneg' {L : ℕ} (P : CyclicPolygon L) (ℓ : Fin L)
    (t : ℝ) : 0 ≤ P.edgeArcLength ℓ t := by
  rw [CyclicPolygon.edgeArcLength_def]
  exact div_nonneg (mul_nonneg P.h_pos.le (abs_nonneg _)) (sq_nonneg _)

/-- Uniform $O(1/p)$ Bessel approximation error bound for
`bestCirculant (cyclicMassMatrix P κ p)` on any cyclic polygon `P`. -/
theorem norm_bestCirculant_cyclicMassMatrix_sub_besselJ_le {L : ℕ} (P : CyclicPolygon L) (κ : ℝ)
    {p : ℕ} [NeZero p] (i j : Fin p) :
    ‖bestCirculant (cyclicMassMatrix P κ p) i j -
        ∑ ℓ : Fin L, ∫ t in P.θ ℓ..P.nextAngle ℓ,
          (Real.besselJ 0 (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1)) *
            P.edgeArcLength ℓ t : ℂ)‖ ≤
      |κ| * P.h * |aCoeff p ((i.1 : ℤ) - j.1)| * Real.pi * P.perimeter / (p : ℝ) := by
  have hp_pos : 0 < p := NeZero.pos p
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  rw [bestCirculant_cyclicMassMatrix_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let C : ℝ := |κ| * P.h * |aCoeff p ((i.1 : ℤ) - j.1)| * Real.pi / (p : ℝ)
  have hbound_ℓ : ∀ ℓ : Fin L, ‖(∫ t in P.θ ℓ..P.nextAngle ℓ,
        (((p : ℂ)⁻¹) * ∑ s : Fin p,
          Complex.exp (Complex.I * (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1) *
            bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t : ℝ))) *
          (P.edgeArcLength ℓ t : ℂ)) -
      ∫ t in P.θ ℓ..P.nextAngle ℓ,
        (Real.besselJ 0 (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1)) *
          P.edgeArcLength ℓ t : ℂ)‖ ≤
      C * ∫ t in P.θ ℓ..P.nextAngle ℓ, P.edgeArcLength ℓ t := fun ℓ ↦ by
    have hlt : P.θ ℓ ≤ P.nextAngle ℓ := (P.θ_lt_nextAngle ℓ).le
    have hIcc : Set.uIcc (P.θ ℓ) (P.nextAngle ℓ) = Set.Icc (P.θ ℓ) (P.nextAngle ℓ) :=
      Set.uIcc_of_le hlt
    have hint1 : IntervalIntegrable (fun t : ℝ ↦
        (((p : ℂ)⁻¹) * ∑ s : Fin p,
          Complex.exp (Complex.I * (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1) *
            bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t : ℝ))) *
          (P.edgeArcLength ℓ t : ℂ)) volume (P.θ ℓ) (P.nextAngle ℓ) := by
      have heq : (fun t : ℝ ↦
          (((p : ℂ)⁻¹) * ∑ s : Fin p,
            Complex.exp (Complex.I * (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1) *
              bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t : ℝ))) *
            (P.edgeArcLength ℓ t : ℂ)) =
          fun t : ℝ ↦ ∑ s : Fin p, ((p : ℂ)⁻¹) *
            (Complex.exp (Complex.I * (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1) *
              bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t : ℝ)) *
              (P.edgeArcLength ℓ t : ℂ)) := by
        ext t; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [heq]
      have hsum_int : IntervalIntegrable (∑ s ∈ (Finset.univ : Finset (Fin p)), fun t : ℝ ↦
          ((p : ℂ)⁻¹) * (Complex.exp (Complex.I * (κ * P.edgeRadius ℓ t *
            aCoeff p ((i.1 : ℤ) - j.1) *
            bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t : ℝ)) *
            (P.edgeArcLength ℓ t : ℂ))) volume (P.θ ℓ) (P.nextAngle ℓ) :=
        IntervalIntegrable.sum (Finset.univ : Finset (Fin p)) fun s _ ↦
          (P.intervalIntegrable_phase_edge κ p (aCoeff p ((i.1 : ℤ) - j.1))
            (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) ℓ).const_mul _
      convert hsum_int using 1
      ext t; rw [Finset.sum_apply]
    have hint2 : IntervalIntegrable (fun t : ℝ ↦
        (Real.besselJ 0 (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1)) *
          P.edgeArcLength ℓ t : ℂ)) volume (P.θ ℓ) (P.nextAngle ℓ) := by
      have hr := P.continuousOn_edgeRadius' ℓ
      have hg := P.continuousOn_edgeArcLength' ℓ
      have hJ_cont : Continuous (Real.besselJ 0) := by
        simpa using Real.continuous_besselJ_int 0
      have hb : ContinuousOn (fun t : ℝ ↦
          Real.besselJ 0 (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1)))
          (Set.Icc (P.θ ℓ) (P.nextAngle ℓ)) :=
        hJ_cont.comp_continuousOn ((continuousOn_const.mul hr).mul continuousOn_const)
      have hc : ContinuousOn (fun t : ℝ ↦
          (Real.besselJ 0 (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1)) : ℂ) *
            (P.edgeArcLength ℓ t : ℂ)) (Set.Icc (P.θ ℓ) (P.nextAngle ℓ)) :=
        (Complex.continuous_ofReal.comp_continuousOn hb).mul
          (Complex.continuous_ofReal.comp_continuousOn hg)
      exact hc.intervalIntegrable_of_Icc hlt
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine (intervalIntegral.norm_integral_le_integral_norm hlt).trans ?_
    have hint_g : IntervalIntegrable (fun t : ℝ ↦ C * P.edgeArcLength ℓ t)
        volume (P.θ ℓ) (P.nextAngle ℓ) :=
      ((P.continuousOn_edgeArcLength' ℓ).intervalIntegrable_of_Icc hlt).const_mul _
    have hmono := intervalIntegral.integral_mono_on hlt (hint1.sub hint2).norm hint_g fun t ht ↦ ?_
    · rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono
    · rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (P.edgeArcLength_nonneg' ℓ t)]
      refine mul_le_mul_of_nonneg_right ?_ (P.edgeArcLength_nonneg' ℓ t)
      let A : ℝ := κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1)
      let φ : ℝ := t - dirAngle p ((i.1 : ℤ) - j.1) / 2
      have hb_sin : ∀ s : Fin p,
          bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t =
            Real.sin (φ - 2 * Real.pi * (s.1 : ℝ) / (p : ℝ)) := fun s ↦ by
        simp only [bCoeff_def, dirAngle_def, φ, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
          Int.cast_natCast]
        congr 1; field_simp [hpR]; ring
      have hphase : ‖((p : ℂ)⁻¹) * ∑ s : Fin p,
            Complex.exp (Complex.I * (A * Real.sin (φ - 2 * Real.pi * (s.1 : ℝ) / (p : ℝ)) : ℝ)) -
          (Real.besselJ 0 A : ℂ)‖ ≤ |A| * Real.pi / (p : ℝ) :=
        norm_phase_avg_sub_besselJ_zero_le A φ hp_pos
      have hsum_rew : (∑ s : Fin p, Complex.exp (Complex.I *
            (κ * P.edgeRadius ℓ t * aCoeff p ((i.1 : ℤ) - j.1) *
              bCoeff p (2 * (s.1 : ℤ) + ((i.1 : ℤ) - j.1)) t : ℝ))) =
          ∑ s : Fin p, Complex.exp (Complex.I *
            (A * Real.sin (φ - 2 * Real.pi * (s.1 : ℝ) / (p : ℝ)) : ℝ)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hb_sin s]
      rw [hsum_rew]
      refine hphase.trans ?_
      have hr_pos : 0 < P.edgeRadius ℓ t := P.edgeRadius_pos_on ℓ ht
      have hr_le : P.edgeRadius ℓ t ≤ P.h := P.edgeRadius_le_h' ℓ ht
      have hA_le : |A| ≤ |κ| * P.h * |aCoeff p ((i.1 : ℤ) - j.1)| := by
        dsimp [A]
        rw [abs_mul, abs_mul, abs_of_pos hr_pos]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (abs_nonneg κ))
          (abs_nonneg _)
      dsimp [C]
      gcongr
  calc ∑ ℓ : Fin L, ‖_‖
      ≤ ∑ ℓ : Fin L, (C * ∫ t in P.θ ℓ..P.nextAngle ℓ, P.edgeArcLength ℓ t) :=
        Finset.sum_le_sum fun ℓ _ ↦ hbound_ℓ ℓ
    _ = C * ∑ ℓ : Fin L, ∫ t in P.θ ℓ..P.nextAngle ℓ, P.edgeArcLength ℓ t :=
        (Finset.mul_sum _ _ _).symm
    _ = |κ| * P.h * |aCoeff p ((i.1 : ℤ) - j.1)| * Real.pi * P.perimeter / (p : ℝ) := by
        rw [← CyclicPolygon.perimeter_def]; dsimp [C]; ring

/-- Uniform $p \to \infty$ convergence of `bestCirculant (cyclicMassMatrix P κ (p + 1))` to its
Bessel-integral approximation for any sequence of indices `(i p, j p)`. -/
theorem tendsto_bestCirculant_cyclicMassMatrix_besselJ {L : ℕ} (P : CyclicPolygon L) (κ : ℝ)
    (i j : (p : ℕ) → Fin (p + 1)) :
    Tendsto (fun p : ℕ ↦
      bestCirculant (cyclicMassMatrix P κ (p + 1)) (i p) (j p) -
        ∑ ℓ : Fin L, ∫ t in P.θ ℓ..P.nextAngle ℓ,
          (Real.besselJ 0 (κ * P.edgeRadius ℓ t *
            aCoeff (p + 1) (((i p).1 : ℤ) - (j p).1)) *
            P.edgeArcLength ℓ t : ℂ))
      atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun p : ℕ ↦ |κ| * P.h * 2 * Real.pi * P.perimeter / ((p + 1 : ℕ) : ℝ))
    (fun _ ↦ norm_nonneg _) ?_ ?_
  · intro p
    have ha_le : |aCoeff (p + 1) (((i p).1 : ℤ) - (j p).1)| ≤ 2 := by
      rw [aCoeff_def, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      exact mul_le_of_le_one_right zero_le_two (Real.abs_sin_le_one _)
    have hbound := norm_bestCirculant_cyclicMassMatrix_sub_besselJ_le P κ (i p) (j p)
    rw [sub_zero]
    refine hbound.trans ?_
    have hper := P.perimeter_pos.le
    have hh := P.h_pos.le
    gcongr
  · exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))

/-! ### 4. Large-`L` Convergence of Regular-Polygon Matrices to the Disk -/

private def regRadius' (h : ℝ) (L : ℕ) (u : ℝ) : ℝ :=
  h * Real.cos (Real.pi / (L : ℝ)) / Real.cos u

private def regArcLength' (h : ℝ) (L : ℕ) (u : ℝ) : ℝ :=
  h * Real.cos (Real.pi / (L : ℝ)) / Real.cos u ^ 2

private lemma reg_cos_delta_bounds {L : ℕ} (hL : 3 ≤ L) :
    0 < Real.pi / (L : ℝ) ∧ Real.pi / (L : ℝ) ≤ Real.pi / 3 ∧
      (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
  have h1 : 0 < Real.pi / (L : ℝ) := div_pos Real.pi_pos hLpos
  have h2 : Real.pi / (L : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hL3
  have h3 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (L : ℝ)) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h1.le (by linarith [Real.pi_pos]) h2
  exact ⟨h1, h2, h3⟩

private lemma one_sub_cos_le_abs (x : ℝ) : 1 - Real.cos x ≤ |x| := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsq : Real.sin (x / 2) ^ 2 ≤ |x / 2| := by
    calc Real.sin (x / 2) ^ 2 = |Real.sin (x / 2)| * |Real.sin (x / 2)| := by
          rw [← sq_abs, sq]
      _ ≤ 1 * |Real.sin (x / 2)| :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |Real.sin (x / 2)| := one_mul _
      _ ≤ |x / 2| := Real.abs_sin_le_abs
  calc 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by linarith
    _ ≤ 2 * |x / 2| := by linarith
    _ = |x| := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring

private lemma regMassMatrix_eq_shifted_sum' (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L) (κ : ℝ)
    {p : ℕ} (m ℓ : Fin p) :
    regMassMatrix h hh L hL κ p m ℓ =
      ∑ j : Fin L, ∫ u in (-(Real.pi / (L : ℝ)))..(Real.pi / (L : ℝ)),
        Complex.exp (Complex.I * ((κ * regRadius' h L u * aCoeff p ((m.1 : ℤ) - ℓ.1) *
          Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + Real.pi / (L : ℝ)) -
            dirAngle p ((m.1 : ℤ) + ℓ.1) / 2) : ℝ))) *
          (regArcLength' h L u : ℂ) := by
  let P := regularPolygon h hh L hL
  let δ := Real.pi / (L : ℝ)
  have hcos_δ : 0 < Real.cos δ := lt_of_lt_of_le (by norm_num) (reg_cos_delta_bounds hL).2.2
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [regMassMatrix_def, cyclicMassMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let θj := 2 * Real.pi * (j.1 : ℝ) / (L : ℝ)
  have hθ0 : P.θ j = -δ + (θj + δ) := by simp only [P, regularPolygon_θ, θj]; ring
  have hθ1 : P.nextAngle j = δ + (θj + δ) := by
    simp only [P, regularPolygon_nextAngle, θj, δ]; field_simp [hLne]; ring
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun t : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * (P.edgeRadius j t : ℂ) *
        (aCoeff p ((m.1 : ℤ) - ℓ.1) : ℂ) * (bCoeff p ((m.1 : ℤ) + ℓ.1) t : ℂ)) *
      (P.edgeArcLength j t : ℂ)) (θj + δ) (a := -δ) (b := δ)
  rw [← hθ0, ← hθ1] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hhalf : (P.nextAngle j - P.θ j) / 2 = δ := by
    simp only [P, regularPolygon_nextAngle, regularPolygon_θ, δ]; field_simp [hLne]; ring
  have hmid : (P.nextAngle j + P.θ j) / 2 = θj + δ := by
    simp only [P, regularPolygon_nextAngle, regularPolygon_θ, θj, δ]; field_simp [hLne]; ring
  have hr : P.edgeRadius j (u + (θj + δ)) = regRadius' h L u := by
    rw [CyclicPolygon.edgeRadius_def, regularPolygon_h, hhalf, hmid,
      show θj + δ - (u + (θj + δ)) = -u by ring, Real.cos_neg, regRadius']
  have hg : P.edgeArcLength j (u + (θj + δ)) = regArcLength' h L u := by
    rw [CyclicPolygon.edgeArcLength_def, regularPolygon_h, hhalf, hmid,
      show θj + δ - (u + (θj + δ)) = -u by ring, Real.cos_neg, abs_of_pos hcos_δ, regArcLength']
  have hb : bCoeff p ((m.1 : ℤ) + ℓ.1) (u + (θj + δ)) =
      Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + Real.pi / (L : ℝ)) -
        dirAngle p ((m.1 : ℤ) + ℓ.1) / 2) := by
    rw [bCoeff_def]
  rw [hr, hg, hb]
  congr 1
  simp only [Complex.ofReal_mul]
  ring

/-- Uniform $O(1/L)$ bound on `‖regMassMatrix h hh L hL κ p m ℓ - diskMassMatrix κ h p m ℓ‖`. -/
theorem norm_regMassMatrix_sub_diskMassMatrix_le (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L)
    (κ : ℝ) {p : ℕ} (m ℓ : Fin p) :
    ‖regMassMatrix h hh L hL κ p m ℓ - diskMassMatrix κ h p m ℓ‖ ≤
      (2 * Real.pi ^ 2 * h * (8 * |κ| * h + 12)) / (L : ℝ) := by
  let δ : ℝ := Real.pi / (L : ℝ)
  let a : ℝ := aCoeff p ((m.1 : ℤ) - ℓ.1)
  let β : ℝ := dirAngle p ((m.1 : ℤ) + ℓ.1) / 2
  have hL0 : 0 < L := by omega
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
  obtain ⟨hδ_pos, hδ_le, hcos_half⟩ := reg_cos_delta_bounds hL
  have hcos_δ : 0 < Real.cos δ := lt_of_lt_of_le (by norm_num) hcos_half
  have hcos_δ_le1 : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have ha_abs : |a| ≤ 2 := by
    dsimp [a]; rw [aCoeff_def, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_of_le_one_right zero_le_two (Real.abs_sin_le_one _)
  have hdisk : diskMassMatrix κ h p m ℓ =
      ∑ j : Fin L, ∫ u in (-δ)..δ,
        Complex.exp (Complex.I * ((κ * h * a *
          Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) : ℝ))) * (h : ℂ) := by
    rw [diskMassMatrix_def, massMatrix_apply, diskBoundary_def, boundaryLineIntegral_singleton]
    let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((κ * h * a * Real.sin (t - β) : ℝ))) *
      (h : ℂ)
    have hf_cont : Continuous f := by
      have heq : f = fun t ↦
          Complex.exp (((κ * h * a * Real.sin (t - β) : ℝ) : ℂ) * Complex.I) * (h : ℂ) := by
        ext t; dsimp only [f]; rw [mul_comm Complex.I _]
      rw [heq]; fun_prop
    have hf_eq : (∫ t in (0 : ℝ)..(2 * Real.pi),
        (planeWave κ 0 (evenDirFin p m) (polarVec h t) *
          star (planeWave κ 0 (evenDirFin p ℓ) (polarVec h t))) *
          (curveSpeed (fun s ↦ polarVec h s) t : ℂ)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [evenDirFin_apply, evenDirFin_apply, planeWave_mul_star, sub_zero, real_inner_comm,
        polarVec_inner_evenDir_sub, curveSpeed_polarVec hh t, bCoeff_def]
      dsimp only [f, a, β]
      congr 1
      simp only [Complex.ofReal_mul]
      ring
    rw [hf_eq]
    let pt : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / (L : ℝ)
    have hpt0 : pt 0 = 0 := by simp [pt]
    have hptL : pt L = 2 * Real.pi := by simp only [pt]; rw [mul_div_cancel_right₀ _ hLne]
    conv_lhs =>
      rw [← hpt0, ← hptL, ← intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ ↦ hf_cont.intervalIntegrable (pt k) (pt (k + 1)))]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∫ u in (-δ)..δ,
      Complex.exp (Complex.I * ((κ * h * a *
        Real.sin (u + (2 * Real.pi * (k : ℝ) / (L : ℝ) + δ) - β) : ℝ))) * (h : ℂ)) L]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let θj := 2 * Real.pi * (j : ℝ) / (L : ℝ)
    have h0 : pt j = -δ + (θj + δ) := by simp only [pt, θj]; ring
    have h1 : pt (j + 1) = δ + (θj + δ) := by
      simp only [pt, θj, δ, Nat.cast_add, Nat.cast_one]; field_simp [hLne]; ring
    have hcomp := intervalIntegral.integral_comp_add_right f (θj + δ) (a := -δ) (b := δ)
    rw [← h0, ← h1] at hcomp
    rw [← hcomp]
  rw [regMassMatrix_eq_shifted_sum' h hh hL κ m ℓ, hdisk, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hIcc : Set.uIcc (-δ) δ = Set.Icc (-δ) δ := Set.uIcc_of_le (by linarith)
  have hu_cos : ∀ u ∈ Set.Icc (-δ) δ, Real.cos δ ≤ Real.cos u ∧ Real.cos u ≤ 1 := fun u hu ↦ by
    refine ⟨?_, Real.cos_le_one u⟩
    rw [← Real.cos_abs u]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith [Real.pi_pos])
      (abs_le.mpr hu)
  have h1m_cos : 1 - Real.cos δ ≤ δ := by
    have := one_sub_cos_le_abs δ
    rwa [abs_of_pos hδ_pos] at this
  have hbound_j : ∀ j : Fin L,
      ‖(∫ u in (-δ)..δ,
          Complex.exp (Complex.I * ((κ * regRadius' h L u * a *
            Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) : ℝ))) *
            (regArcLength' h L u : ℂ)) -
        ∫ u in (-δ)..δ,
          Complex.exp (Complex.I * ((κ * h * a *
            Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) : ℝ))) * (h : ℂ)‖ ≤
        (8 * |κ| * h ^ 2 + 12 * h) * δ * (2 * δ) := fun j ↦ by
    have hcont_r : ContinuousOn (regRadius' h L) (Set.Icc (-δ) δ) := by
      have heq : regRadius' h L = fun u ↦ h * Real.cos δ / Real.cos u := rfl
      rw [heq]
      exact ContinuousOn.div continuousOn_const Real.continuous_cos.continuousOn fun u hu ↦
        (lt_of_lt_of_le hcos_δ (hu_cos u hu).1).ne'
    have hcont_g : ContinuousOn (regArcLength' h L) (Set.Icc (-δ) δ) := by
      have heq : regArcLength' h L = fun u ↦ h * Real.cos δ / Real.cos u ^ 2 := rfl
      rw [heq]
      exact ContinuousOn.div continuousOn_const (Real.continuous_cos.pow 2).continuousOn fun u hu ↦
        pow_ne_zero 2 (lt_of_lt_of_le hcos_δ (hu_cos u hu).1).ne'
    have hint1 : IntervalIntegrable (fun u : ℝ ↦
        Complex.exp (Complex.I * ((κ * regRadius' h L u * a *
          Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) : ℝ))) *
          (regArcLength' h L u : ℂ)) volume (-δ) δ := by
      have hs_cont : Continuous fun u : ℝ ↦
          Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) := by fun_prop
      have heq : (fun u : ℝ ↦ Complex.exp (Complex.I * ((κ * regRadius' h L u * a *
            Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) : ℝ))) *
            (regArcLength' h L u : ℂ)) =
          fun u : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * (regRadius' h L u : ℂ) * (a : ℂ) *
            (Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) : ℂ)) *
            (regArcLength' h L u : ℂ) := by
        ext u; congr 2; push_cast; ring
      rw [heq]
      have harg : ContinuousOn (fun u : ℝ ↦
          Complex.I * (κ : ℂ) * (regRadius' h L u : ℂ) * (a : ℂ) *
            (Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) : ℂ))
          (Set.Icc (-δ) δ) :=
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcont_r)).mul
          continuousOn_const).mul (Complex.continuous_ofReal.comp hs_cont).continuousOn
      exact ((Complex.continuous_exp.comp_continuousOn harg).mul
        (Complex.continuous_ofReal.comp_continuousOn hcont_g)).intervalIntegrable_of_Icc
        (by linarith)
    have hint2 : IntervalIntegrable (fun u : ℝ ↦
        Complex.exp (Complex.I * ((κ * h * a *
          Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) : ℝ))) * (h : ℂ))
        volume (-δ) δ := by
      have heq : (fun u : ℝ ↦ Complex.exp (Complex.I * ((κ * h * a *
            Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) : ℝ))) * (h : ℂ)) =
          fun u : ℝ ↦ Complex.exp (((κ * h * a *
            Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β) : ℝ) : ℂ) * Complex.I) *
            (h : ℂ) := by
        ext u; congr 2; push_cast; ring
      rw [heq]; exact (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (8 * |κ| * h ^ 2 + 12 * h) * δ) fun u hu ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le (by linarith)] at hu
      have huIcc : u ∈ Set.Icc (-δ) δ := Set.Ioc_subset_Icc_self hu
      obtain ⟨hcos_ge, hcos_le1⟩ := hu_cos u huIcc
      have hcos_u : 0 < Real.cos u := lt_of_lt_of_le hcos_δ hcos_ge
      have hcos_u_half : (1 / 2 : ℝ) ≤ Real.cos u := hcos_half.trans hcos_ge
      let φu : ℝ := Real.sin (u + (2 * Real.pi * (j.1 : ℝ) / (L : ℝ) + δ) - β)
      let e1 : ℂ := Complex.exp (Complex.I * ((κ * regRadius' h L u * a * φu : ℝ)))
      let e2 : ℂ := Complex.exp (Complex.I * ((κ * h * a * φu : ℝ)))
      have he2_norm : ‖e2‖ = 1 := by
        rw [show e2 = Complex.exp (((κ * h * a * φu : ℝ) : ℂ) * Complex.I) by
          dsimp [e2]; congr 1; push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hr_diff : |regRadius' h L u - h| ≤ 2 * h * δ := by
        have hdiff : regRadius' h L u - h = -(h * (Real.cos u - Real.cos δ) / Real.cos u) := by
          dsimp [regRadius']; field_simp [hcos_u.ne']; ring
        rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos hh, abs_of_pos hcos_u,
          abs_of_nonneg (sub_nonneg.mpr hcos_ge)]
        have hnum : Real.cos u - Real.cos δ ≤ δ := by linarith
        calc h * (Real.cos u - Real.cos δ) / Real.cos u
            ≤ h * δ / (1 / 2) :=
              div_le_div₀ (mul_nonneg hh.le hδ_pos.le)
                (mul_le_mul_of_nonneg_left hnum hh.le) (by norm_num) hcos_u_half
          _ = 2 * h * δ := by ring
      have hg_nonneg : 0 ≤ regArcLength' h L u := by
        dsimp [regArcLength']; positivity
      have hg_le : regArcLength' h L u ≤ 2 * h := by
        dsimp [regArcLength']
        have hsq : Real.cos δ ^ 2 ≤ Real.cos u ^ 2 :=
          sq_le_sq' (by linarith [hcos_δ]) hcos_ge
        calc h * Real.cos δ / Real.cos u ^ 2
            ≤ h * Real.cos δ / Real.cos δ ^ 2 :=
              div_le_div_of_nonneg_left (mul_nonneg hh.le hcos_δ.le) (sq_pos_of_pos hcos_δ) hsq
          _ = h / Real.cos δ := by field_simp [hcos_δ.ne']
          _ ≤ h / (1 / 2) := div_le_div_of_nonneg_left hh.le (by norm_num) hcos_half
          _ = 2 * h := by ring
      have hg_diff : |regArcLength' h L u - h| ≤ 12 * h * δ := by
        have hdiff : regArcLength' h L u - h =
            h * (Real.cos δ - Real.cos u ^ 2) / Real.cos u ^ 2 := by
          dsimp [regArcLength']; field_simp [hcos_u.ne']; ring
        rw [hdiff, abs_div, abs_mul, abs_of_pos hh, abs_of_pos (sq_pos_of_pos hcos_u)]
        have hnum : |Real.cos δ - Real.cos u ^ 2| ≤ 3 * δ := by
          have htri : |Real.cos δ - Real.cos u ^ 2| ≤
              |Real.cos δ - 1| + |1 - Real.cos u ^ 2| := by
            rw [show Real.cos δ - Real.cos u ^ 2 = (Real.cos δ - 1) + (1 - Real.cos u ^ 2) by ring]
            exact abs_add_le _ _
          have h1 : |Real.cos δ - 1| = 1 - Real.cos δ := abs_sub_comm 1 (Real.cos δ) ▸
            abs_of_nonneg (sub_nonneg.mpr hcos_δ_le1)
          have h2 : |1 - Real.cos u ^ 2| = (1 - Real.cos u) * (1 + Real.cos u) := by
            have hn : 0 ≤ 1 - Real.cos u ^ 2 := by nlinarith [Real.cos_sq_le_one u]
            rw [abs_of_nonneg hn]; ring
          have h3 : 1 - Real.cos u ≤ 1 - Real.cos δ := by linarith
          have h4 : (1 - Real.cos u) * (1 + Real.cos u) ≤ (1 - Real.cos δ) * 2 :=
            mul_le_mul h3 (by linarith) (by linarith [Real.neg_one_le_cos u])
              (sub_nonneg.mpr hcos_δ_le1)
          linarith
        have hden : (1 / 4 : ℝ) ≤ Real.cos u ^ 2 := by nlinarith
        calc h * |Real.cos δ - Real.cos u ^ 2| / Real.cos u ^ 2
            ≤ h * (3 * δ) / (1 / 4) :=
              div_le_div₀ (mul_nonneg hh.le (by positivity))
                (mul_le_mul_of_nonneg_left hnum hh.le) (by norm_num) hden
          _ = 12 * h * δ := by ring
      have he_diff : ‖e1 - e2‖ ≤ 4 * |κ| * h * δ := by
        have hle := norm_exp_I_sub_exp_I_le (κ * regRadius' h L u * a * φu) (κ * h * a * φu)
        have he12 : ‖e1 - e2‖ ≤ |κ * regRadius' h L u * a * φu - κ * h * a * φu| := by
          simpa [e1, e2, mul_comm Complex.I _] using hle
        calc ‖e1 - e2‖
            ≤ |κ| * |a| * |φu| * |regRadius' h L u - h| := by
              refine he12.trans_eq ?_
              rw [show κ * regRadius' h L u * a * φu - κ * h * a * φu =
                  κ * a * φu * (regRadius' h L u - h) by ring, abs_mul, abs_mul, abs_mul]
          _ ≤ |κ| * 2 * 1 * (2 * h * δ) := by
              refine mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left ha_abs (abs_nonneg κ))
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
                hr_diff (abs_nonneg _) (by positivity)
          _ = 4 * |κ| * h * δ := by ring
      have hsplit : e1 * (regArcLength' h L u : ℂ) - e2 * (h : ℂ) =
          (e1 - e2) * (regArcLength' h L u : ℂ) + e2 * ((regArcLength' h L u - h : ℝ) : ℂ) := by
        push_cast; ring
      change ‖e1 * (regArcLength' h L u : ℂ) - e2 * (h : ℂ)‖ ≤ _
      rw [hsplit]
      calc ‖(e1 - e2) * (regArcLength' h L u : ℂ) + e2 * ((regArcLength' h L u - h : ℝ) : ℂ)‖
          ≤ ‖(e1 - e2) * (regArcLength' h L u : ℂ)‖ +
              ‖e2 * ((regArcLength' h L u - h : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖e1 - e2‖ * regArcLength' h L u + 1 * |regArcLength' h L u - h| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg hg_nonneg, he2_norm]
        _ ≤ (4 * |κ| * h * δ) * (2 * h) + 1 * (12 * h * δ) :=
            add_le_add (mul_le_mul he_diff hg_le hg_nonneg (by positivity))
              (by linarith)
        _ = (8 * |κ| * h ^ 2 + 12 * h) * δ := by ring
    · rw [show δ - (-δ) = 2 * δ by ring, abs_of_nonneg (mul_nonneg zero_le_two hδ_pos.le)]
  calc ∑ j : Fin L, ‖_‖
      ≤ ∑ _j : Fin L, ((8 * |κ| * h ^ 2 + 12 * h) * δ * (2 * δ)) :=
        Finset.sum_le_sum fun j _ ↦ hbound_j j
    _ = (L : ℝ) * ((8 * |κ| * h ^ 2 + 12 * h) * δ * (2 * δ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (2 * Real.pi ^ 2 * h * (8 * |κ| * h + 12)) / (L : ℝ) := by
        dsimp [δ]; field_simp [hLne]

/-- As the polygon side count `L → ∞`, every entry of `regMassMatrix` converges to the
corresponding entry of `diskMassMatrix` (`CoyleNigamArxiv_2025.tex`, line 749). -/
theorem tendsto_regMassMatrix_diskMassMatrix (h : ℝ) (hh : 0 < h) (κ : ℝ) {p : ℕ}
    (m ℓ : Fin p) :
    Tendsto (fun L : ℕ ↦ regMassMatrix h hh (L + 3) (by omega) κ p m ℓ)
      atTop (nhds (diskMassMatrix κ h p m ℓ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun L : ℕ ↦ (2 * Real.pi ^ 2 * h * (8 * |κ| * h + 12)) / ((L + 3 : ℕ) : ℝ))
    (fun _ ↦ norm_nonneg _) ?_ ?_
  · intro L
    exact norm_regMassMatrix_sub_diskMassMatrix_le h hh (by omega) κ m ℓ
  · exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 3))

/-- Uniform $O(1/L)$ bound on
`‖bestCirculant (regMassMatrix h hh L hL κ p) m ℓ - diskMassMatrix κ h p m ℓ‖`. -/
theorem norm_bestCirculant_regMassMatrix_sub_diskMassMatrix_le (h : ℝ) (hh : 0 < h) {L : ℕ}
    (hL : 3 ≤ L) (κ : ℝ) {p : ℕ} (m ℓ : Fin p) :
    ‖bestCirculant (regMassMatrix h hh L hL κ p) m ℓ - diskMassMatrix κ h p m ℓ‖ ≤
      (2 * Real.pi ^ 2 * h * (8 * |κ| * h + 12)) / (L : ℝ) := by
  have hdisk_circ := bestCirculant_eq_self_of_isCirculant
    (isCirculantMatrix_diskMassMatrix (κ := κ) hh p)
  have hp_pos : 0 < p := m.pos
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  conv_lhs => rw [← hdisk_circ]
  rw [bestCirculant_entry, bestCirculant_entry, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
    norm_inv, Complex.norm_natCast]
  calc (p : ℝ)⁻¹ * ‖∑ s : Fin p,
        (regMassMatrix h hh L hL κ p s (s + (ℓ - m)) -
          diskMassMatrix κ h p s (s + (ℓ - m)))‖
      ≤ (p : ℝ)⁻¹ * ∑ s : Fin p,
          ‖regMassMatrix h hh L hL κ p s (s + (ℓ - m)) -
            diskMassMatrix κ h p s (s + (ℓ - m))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ∑ _s : Fin p, ((2 * Real.pi ^ 2 * h * (8 * |κ| * h + 12)) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun s _ ↦
            norm_regMassMatrix_sub_diskMassMatrix_le h hh hL κ s (s + (ℓ - m))) (by positivity)
    _ = (2 * Real.pi ^ 2 * h * (8 * |κ| * h + 12)) / (L : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hpR]

/-- As the polygon side count `L → ∞`, every entry of `bestCirculant (regMassMatrix ...)`
converges to the corresponding entry of `diskMassMatrix` (`CoyleNigamArxiv_2025.tex`, line 926). -/
theorem tendsto_bestCirculant_regMassMatrix_diskMassMatrix (h : ℝ) (hh : 0 < h) (κ : ℝ) {p : ℕ}
    (m ℓ : Fin p) :
    Tendsto (fun L : ℕ ↦ bestCirculant (regMassMatrix h hh (L + 3) (by omega) κ p) m ℓ)
      atTop (nhds (diskMassMatrix κ h p m ℓ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun L : ℕ ↦ (2 * Real.pi ^ 2 * h * (8 * |κ| * h + 12)) / ((L + 3 : ℕ) : ℝ))
    (fun _ ↦ norm_nonneg _) ?_ ?_
  · intro L
    exact norm_bestCirculant_regMassMatrix_sub_diskMassMatrix_le h hh (by omega) κ m ℓ
  · exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 3))

end Papers.arxiv_2509_14500
