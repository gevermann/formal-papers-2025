module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24866.DiagramExpansion
public import Papers.arxiv_2510_24866.RefinedCountingBridge
public import Papers.arxiv_2510_24866.TreeCounting
public import Papers.arxiv_2510_24866.CovarianceLinear
public import Papers.arxiv_2510_24866.CovarianceAllOrders
public import Papers.arxiv_2510_24866.CovariantRulesAndExamples
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Unified All-Orders Covariance, Covariant Rules, and Homogeneous Valence Counting

Combines the all-orders generating-function invariance from
`Papers.arxiv_2510_24866.CovarianceAllOrders` with the linear-redefinition formula from
`Papers.arxiv_2510_24866.CovarianceLinear`, the covariant-rule evaluation from
`Papers.arxiv_2510_24866.CovariantRulesAndExamples`, and the diagram-level Ward /
homogeneous $r$-valent counting bridge from `Papers.arxiv_2510_24866.TreeCounting` and
`Papers.arxiv_2510_24866.RefinedCountingBridge` for Mohammad Alminawi, *Covariance of Scattering
Amplitudes from Counting Carefully*, `arXiv:2510.24866v3` (`CC BY 4.0`,
`counting.tex`).

## Main declarations

- `amputatedAmplitude_eq_covariantTensorSum`: unconditional all-orders tensor covariance
  `amputatedAmplitude Γderiv z hz1 hG2 n = z 1 ^ n * covariantTensorSum Γderiv hG2 n`
  (`counting.tex:1079-1088`) for all `Γderiv`, `z`, `n` with `Γderiv 1 = 0`.
- `covariantAmplitudeB_eq_amputatedAmplitude`: all-orders equivalence between the covariant-rule
  amplitude $\mathcal{B}_n$ and the non-covariant amputated amplitude $\mathcal{A}_n$
  (`counting.tex:1229`).
- `amputatedAmplitude_comp_eq_covariantTensorSum`: `ContDiff ℝ ⊤` smooth field-redefinition
  covariance directly matching `z_1^n * covariantTensorSum`.
- `amputatedAmplitude_six_eq_sixPointCovariantAmplitude_scalar`: bridges the `6`-point tree
  expansion `amputatedAmplitude` to `z 1 ^ 6 * sixPointCovariantAmplitude`
  (`counting.tex:1244-1278`).
- `wardPoly_pow_pred`, `card_homogeneous_leafLabeledDiagram`,
  `card_homogeneous_leafLabeledDiagram_step`, `card_homogeneous_four_leafLabeledDiagram_values`,
  `card_homogeneous_five_leafLabeledDiagram_step`: univariate specialization
  $W_{n,k}(1, x, x^2, \dots) = x^{n-k} W(n, k)$ (`counting.tex:636`) and general homogeneous
  $r$-valent diagram counting (`counting.tex:638-806`; `646-649`, `797-801`, `804-806`, Fig. 6 at
  `650-796`) on `LeafLabeledDiagram`.
- `exists_covariantAmplitudeSummary_witness`: non-vacuity witness uniting `amputatedAmplitude`,
  `covariantAmplitudeB`, `z 1 ^ 6 * covariantTensorSum`, and `z 1 ^ 6 * sixPointCovariantAmplitude`
  for `n = 6` with nonzero higher derivatives `z 2, z 3, z 4, z 5 ≠ 0`.
- `exists_erratum_eq1024_counterexample`, `exists_erratum_eq1098_counterexample`,
  `exists_erratum_eq1121_counterexample`, `exists_erratum_eq1182_counterexample`: printed-formula
  witnesses for intermediate slips in Section 4 (`counting.tex:1024, 1037`, `1110`, `1133`, and
  `1194, 1199, 1207`; historical witness names retained).

## Formalization notes

Printed-formula witnesses for intermediate slips in `counting.tex` (`arXiv:2510.24866v3`) at
`counting.tex:1024, 1037`, `1110`, `1133`, and `1194, 1199, 1207` are provided below; see
`Papers/arxiv_2510_24866/README.md` (`## Formalization Notes`) for the full summary across all
sections.
-/

public section

namespace Papers.arxiv_2510_24866

section UnifiedCovariance

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Main All-Orders Covariance Theorem (`counting.tex:1079-1088`)**:
over any commutative `ℚ`-algebra `R`, for arbitrary field-redefinition Taylor coefficients
`z : ℕ → R` with `IsUnit (z 1)`, effective-action derivatives `Γderiv : ℕ → R` satisfying the
vacuum condition `Γderiv 1 = 0` and `IsUnit (Γderiv 2)`, and every `n : ℕ`, the $n$-point
amputated connected amplitude transforms strictly covariantly as
`z 1 ^ n * covariantTensorSum Γderiv hG2 n`, independently of all higher coefficients
`z 2, z 3, ...`. -/
theorem amputatedAmplitude_eq_covariantTensorSum (Γderiv z : ℕ → R)
    (hvac : Γderiv 1 = 0) (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    amputatedAmplitude Γderiv z hz1 hG2 n = z 1 ^ n * covariantTensorSum Γderiv hG2 n := by
  let zLin : ℕ → R := fun m ↦ if m = 1 then z 1 else 0
  have hzLin1 : IsUnit (zLin 1) := by simpa [zLin] using hz1
  have hzLin_tail : ∀ m, 2 ≤ m → zLin m = 0 := fun m hm ↦ by simp [zLin, show m ≠ 1 by omega]
  calc
    amputatedAmplitude Γderiv z hz1 hG2 n
      = amputatedAmplitude Γderiv zLin hzLin1 hG2 n :=
        amputatedAmplitude_eq_linear Γderiv z hvac hz1 hG2 n
    _ = zLin 1 ^ n * covariantTensorSum Γderiv hG2 n :=
        amputatedAmplitude_of_linear Γderiv zLin hvac hzLin_tail hzLin1 hG2 n
    _ = z 1 ^ n * covariantTensorSum Γderiv hG2 n := by simp [zLin]

/-- **All-Orders Covariant Feynman Rules Theorem (`counting.tex:1229`)**:
for arbitrary `Γderiv`, `z` satisfying the vacuum condition `Γderiv 1 = 0`, `IsUnit (z 1)`, and
`IsUnit (Γderiv 2)`, the covariant-rule sum `covariantAmplitudeB Γderiv (z 1) hz1 hG2 n` equals
the full non-covariant amputated amplitude `amputatedAmplitude Γderiv z hz1 hG2 n` for every
`n : ℕ`. -/
theorem covariantAmplitudeB_eq_amputatedAmplitude (Γderiv z : ℕ → R)
    (hvac : Γderiv 1 = 0) (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    covariantAmplitudeB Γderiv (z 1) hz1 hG2 n = amputatedAmplitude Γderiv z hz1 hG2 n := by
  rw [covariantAmplitudeB_eq_covariantTensorSum,
    amputatedAmplitude_eq_covariantTensorSum Γderiv z hvac hz1 hG2 n]

/-- **Six-Point Amplitude Equivalence (`counting.tex:1079-1088` vs `1244-1278`)**:
for any `z` with `IsUnit (z 1)` and vacuum `Γderiv 1 = 0`, the `6`-point amputated amplitude equals
`z 1 ^ 6` times the scalar (`d = 1`) specialization of the multi-index `sixPointCovariantAmplitude`.
-/
theorem amputatedAmplitude_six_eq_sixPointCovariantAmplitude_scalar (Γderiv z : ℕ → R)
    (hvac : Γderiv 1 = 0) (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)) :
    amputatedAmplitude Γderiv z hz1 hG2 6 =
      z 1 ^ 6 * sixPointCovariantAmplitude
        (fun _ : Fin 3 → Fin 1 ↦ Γderiv 3) (fun _ : Fin 4 → Fin 1 ↦ Γderiv 4)
        (fun _ : Fin 5 → Fin 1 ↦ Γderiv 5) (fun _ : Fin 6 → Fin 1 ↦ Γderiv 6)
        (fun _ _ _ ↦ -(↑(hG2.unit⁻¹) : R)) (fun _ ↦ 0) := by
  rw [amputatedAmplitude_eq_covariantTensorSum Γderiv z hvac hz1 hG2 6,
    sixPointCovariantAmplitude_scalar_eq]

end UnifiedCovariance

section SmoothUnified

open scoped ContDiff

/-- **Smooth `ContDiff ℝ ⊤` Tensor Formula**: for smooth maps `Γ ψ : ℝ → ℝ` at a vacuum point
`φ₀ : ℝ` (`deriv Γ (ψ φ₀) = 0`) with invertible Jacobian (`deriv ψ φ₀ ≠ 0`) and propagator
(`iteratedDeriv 2 Γ (ψ φ₀) ≠ 0`), the `n`-point amputated connected amplitude equals
`(deriv ψ φ₀) ^ n * covariantTensorSum (fun k ↦ iteratedDeriv k Γ (ψ φ₀)) hΓ2.isUnit n`. -/
theorem amputatedAmplitude_comp_eq_covariantTensorSum {Γ ψ : ℝ → ℝ} (φ₀ : ℝ)
    (hΓ : ContDiff ℝ ⊤ Γ) (hψ : ContDiff ℝ ⊤ ψ)
    (hvac : deriv Γ (ψ φ₀) = 0) (hψ1 : deriv ψ φ₀ ≠ 0) (hΓ2 : iteratedDeriv 2 Γ (ψ φ₀) ≠ 0)
    (n : ℕ) :
    amputatedAmplitude (fun k ↦ iteratedDeriv k Γ (ψ φ₀)) (fun j ↦ iteratedDeriv j ψ φ₀)
        (by simpa [iteratedDeriv_one] using hψ1.isUnit) hΓ2.isUnit n =
      (deriv ψ φ₀) ^ n *
        covariantTensorSum (fun k ↦ iteratedDeriv k Γ (ψ φ₀)) hΓ2.isUnit n := by
  have hlin := (amputatedAmplitude_comp_eq_linear φ₀ hΓ hψ hvac hψ1 hΓ2 n).2.1
  have hvac' : iteratedDeriv 1 Γ (ψ φ₀) = 0 := by simpa [iteratedDeriv_one] using hvac
  have hztail : ∀ m, 2 ≤ m → (fun m ↦ if m = 1 then deriv ψ φ₀ else 0) m = 0 :=
    fun m hm ↦ by simp [show m ≠ 1 by omega]
  rw [hlin, amputatedAmplitude_of_linear _ _ hvac' hztail (by simpa using hψ1.isUnit) hΓ2.isUnit n]
  simp

end SmoothUnified

section Witness

/-- Joint non-vacuity witness uniting `amputatedAmplitude`, `covariantAmplitudeB`,
`covariantTensorSum`, and `sixPointCovariantAmplitude` at `n = 6` with strictly nonzero nonlinear
Taylor coefficients `z 2 = 3`, `z 3 = 4`, `z 4 = 5`, `z 5 = 6` (value `-19496 ≠ 0`). -/
theorem exists_covariantAmplitudeSummary_witness :
    ∃ (Γderiv z : ℕ → ℚ) (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)),
      z 2 ≠ 0 ∧ z 3 ≠ 0 ∧ z 4 ≠ 0 ∧ z 5 ≠ 0 ∧
      amputatedAmplitude Γderiv z hz1 hG2 6 = covariantAmplitudeB Γderiv (z 1) hz1 hG2 6 ∧
      amputatedAmplitude Γderiv z hz1 hG2 6 = z 1 ^ 6 * covariantTensorSum Γderiv hG2 6 ∧
      amputatedAmplitude Γderiv z hz1 hG2 6 =
        z 1 ^ 6 * sixPointCovariantAmplitude
          (fun _ : Fin 3 → Fin 1 ↦ Γderiv 3) (fun _ : Fin 4 → Fin 1 ↦ Γderiv 4)
          (fun _ : Fin 5 → Fin 1 ↦ Γderiv 5) (fun _ : Fin 6 → Fin 1 ↦ Γderiv 6)
          (fun _ _ _ ↦ -(↑(hG2.unit⁻¹) : ℚ)) (fun _ ↦ 0) ∧
      amputatedAmplitude Γderiv z hz1 hG2 6 ≠ 0 := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else (k : ℚ)
  let z : ℕ → ℚ := fun m ↦ (m : ℚ) + 1
  have hz1 : IsUnit (z 1) := by norm_num [z]
  have hG2 : IsUnit (Γderiv 2) := by norm_num [Γderiv]
  have hvac : Γderiv 1 = 0 := by simp [Γderiv]
  have hcov6 : covariantTensorSum Γderiv hG2 6 = -2437 / 8 := by
    rw [covariantTensorSum_eq_sum_wardPoly, show Finset.Icc 1 (6 - 2) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (6 - 2 : ℕ) = 4 by decide, Combinatorics.wardPoly_four_one,
      Combinatorics.wardPoly_four_two, Combinatorics.wardPoly_four_three,
      Combinatorics.wardPoly_four_four]
    simp [Γderiv]; norm_num
  have hamp6 : amputatedAmplitude Γderiv z hz1 hG2 6 = -19496 := by
    rw [amputatedAmplitude_eq_covariantTensorSum Γderiv z hvac hz1 hG2 6, hcov6]
    norm_num [z]
  refine ⟨Γderiv, z, hz1, hG2, by norm_num [z], by norm_num [z], by norm_num [z],
    by norm_num [z], (covariantAmplitudeB_eq_amputatedAmplitude Γderiv z hvac hz1 hG2 6).symm,
    amputatedAmplitude_eq_covariantTensorSum Γderiv z hvac hz1 hG2 6,
    amputatedAmplitude_six_eq_sixPointCovariantAmplitude_scalar Γderiv z hvac hz1 hG2,
    by rw [hamp6]; norm_num⟩

end Witness

section AdditionalErrataWitnesses

/-- Printed-formula witness for `counting.tex:1024, 1037` (`arXiv:2510.24866v3`; historical
witness name retained): at $n = 4$, the contact term `unsimplifiedTensorTerm Γderiv z 4 1` is
`tildeA Γderiv z 3 - bCoeff Γderiv z 3 * z 1` (matching `counting.tex:1017-1019`), which differs
from the printed `tildeA Γderiv z 3 - bCoeff Γderiv z 2 * z 1` (since `16 ≠ 12`). -/
theorem exists_erratum_eq1024_counterexample :
    ∃ (Γderiv z : ℕ → ℚ),
      Γderiv 1 = 0 ∧ IsUnit (z 1) ∧ IsUnit (Γderiv 2) ∧
      unsimplifiedTensorTerm Γderiv z 4 1 ≠
        tildeA Γderiv z 3 - bCoeff Γderiv z 2 * z 1 := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else (k : ℚ)
  let z : ℕ → ℚ := fun m ↦ (m : ℚ) + 1
  refine ⟨Γderiv, z, by simp [Γderiv], by norm_num [z], by norm_num [Γderiv], ?_⟩
  rw [unsimplifiedTensorTerm_one _ _ (by decide), bCoeff_def, bCoeff_def]
  have hne : Γderiv 2 * z 3 * z 1 ≠ Γderiv 2 * z 2 * z 1 := by norm_num [Γderiv, z]
  intro h; apply hne; linarith

/-- Printed-formula witness for `counting.tex:1110` (`arXiv:2510.24866v3`; historical witness
name retained): at `(n, i) = (4, 2)`, the literal printed expression at `counting.tex:1110`
(omitting $(\Gamma^{(2)})^{k-1}$ in the denominator, printing $\binom{k-3}{j}$ for
$\binom{k-2}{j}$, and summing $m = 0,\dots,n$ with $\binom{n}{m}$) evaluates to `6 ≠ 0`, whereas
the derivative `evalZero (firstDerivSum + secondDerivSum)` vanishes. -/
theorem exists_erratum_eq1098_counterexample :
    ∃ (Γderiv : ℕ → ℚ) (z1 : ℚ) (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)),
      Γderiv 1 = 0 ∧
      evalZero (firstDerivSum Γderiv z1 hz1 hG2 4 2 +
        secondDerivSum Γderiv z1 hz1 hG2 4 2) ≠
        ∑ k ∈ Finset.Icc (1 : ℕ) (4 - 2),
          (-1 : ℚ) ^ (k - 1) * (↑(hz1.unit⁻¹) : ℚ) ^ (2 * k - 2) *
            ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (4 + 1),
              ((Ring.choose ((k : ℤ) - 3) j : ℤ) : ℚ) * (Nat.choose 4 m : ℚ) *
                (((j.factorial * (4 + k - j - 2).factorial : ℚ) /
                  ((4 - 2).factorial : ℚ))) *
                z1 ^ j * Γderiv 2 ^ j *
                evalZero
                  (MvPolynomial.pderiv 2
                    (Combinatorics.incompleteBellPoly (4 - m - 2) (k - j)
                      (fun r ↦ algebraMap ℚ (MvPolynomial ℕ ℚ) (((r + 1 : ℕ) : ℚ)⁻¹) *
                        tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (r + 1))) *
                    Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly z1 (r + 1)) +
                  Combinatorics.incompleteBellPoly (4 - m - 2) (k - j)
                    (fun r ↦ algebraMap ℚ (MvPolynomial ℕ ℚ) (((r + 1 : ℕ) : ℚ)⁻¹) *
                      tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (r + 1)) *
                    MvPolynomial.pderiv 2
                      (Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly z1 (r + 1)))) := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else if k = 2 then 2 else 1
  have hG2 : IsUnit (Γderiv 2) := by norm_num [Γderiv]
  have hvac : Γderiv 1 = 0 := by simp [Γderiv]
  refine ⟨Γderiv, 1, isUnit_one, hG2, hvac, ?_⟩
  have hlhs : evalZero (firstDerivSum Γderiv 1 isUnit_one hG2 4 2 +
      secondDerivSum Γderiv 1 isUnit_one hG2 4 2) = 0 := by
    rw [← pderiv_amputatedAmplitude_eq_firstDerivSum_add_secondDerivSum, evalZero_apply]
    exact pderiv_amputatedAmplitude_evalZero Γderiv 1 hvac isUnit_one hG2 (by decide) (by decide)
  rw [hlhs]
  have hterm : ∀ k j m : ℕ,
      evalZero
        (MvPolynomial.pderiv 2
          (Combinatorics.incompleteBellPoly (4 - m - 2) (k - j)
            (fun r ↦ algebraMap ℚ (MvPolynomial ℕ ℚ) (((r + 1 : ℕ) : ℚ)⁻¹) *
              tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1))) *
          Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly (1 : ℚ) (r + 1)) +
        Combinatorics.incompleteBellPoly (4 - m - 2) (k - j)
          (fun r ↦ algebraMap ℚ (MvPolynomial ℕ ℚ) (((r + 1 : ℕ) : ℚ)⁻¹) *
            tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1)) *
          MvPolynomial.pderiv 2
            (Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly (1 : ℚ) (r + 1)))) =
        evalZero (MvPolynomial.pderiv 2
          (Combinatorics.incompleteBellPoly (4 - m - 2) (k - j)
            (fun r ↦ algebraMap ℚ (MvPolynomial ℕ ℚ) (((r + 1 : ℕ) : ℚ)⁻¹) *
              tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1)))) *
          (if m = 0 ∧ j = 0 then (1 : ℚ) else 0) +
        (Combinatorics.incompleteBellPoly (4 - m - 2) (k - j)
          (fun r ↦ algebraMap ℚ ℚ (((r + 1 : ℕ) : ℚ)⁻¹) *
            evalZero (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1)))) *
          (if j = 1 ∧ m = 1 then (1 : ℚ) else 0) := fun k j m ↦ by
    have hb1 : evalZero (Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly (1 : ℚ) (r + 1))) =
        if m = 0 ∧ j = 0 then 1 else 0 := by
      rw [evalZero_apply, Combinatorics.map_incompleteBellPoly]
      exact incompleteBellPoly_evalZero_zPoly_shift (1 : ℚ) m j
    have hb2 := pderiv_bell_z_evalZero (1 : ℚ) (by decide : 2 ≤ 2) m j
    have hb3 : evalZero (Combinatorics.incompleteBellPoly (4 - m - 2) (k - j)
          (fun r ↦ algebraMap ℚ (MvPolynomial ℕ ℚ) (((r + 1 : ℕ) : ℚ)⁻¹) *
            tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1))) =
        Combinatorics.incompleteBellPoly (4 - m - 2) (k - j)
          (fun r ↦ algebraMap ℚ ℚ (((r + 1 : ℕ) : ℚ)⁻¹) *
            evalZero (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1))) := by
      rw [evalZero_apply, Combinatorics.map_incompleteBellPoly]
      refine Combinatorics.incompleteBellPoly_congr fun r _ _ ↦ ?_
      rw [map_mul, RingHom.map_rat_algebraMap, evalZero_apply]
    rw [map_add, map_mul, map_mul, hb1, hb2, hb3]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hcollapse : ∀ k ∈ Finset.Icc (1 : ℕ) 2,
      (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (4 + 1),
          ((Ring.choose ((k : ℤ) - 3) j : ℤ) : ℚ) * (Nat.choose 4 m : ℚ) *
            (((j.factorial * (4 + k - j - 2).factorial : ℚ) / ((4 - 2).factorial : ℚ))) *
            (1 : ℚ) ^ j * Γderiv 2 ^ j *
            (evalZero (MvPolynomial.pderiv 2
              (Combinatorics.incompleteBellPoly (4 - m - 2) (k - j)
                (fun r ↦ algebraMap ℚ (MvPolynomial ℕ ℚ) (((r + 1 : ℕ) : ℚ)⁻¹) *
                  tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1)))) *
              (if m = 0 ∧ j = 0 then (1 : ℚ) else 0))) +
        (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (4 + 1),
          ((Ring.choose ((k : ℤ) - 3) j : ℤ) : ℚ) * (Nat.choose 4 m : ℚ) *
            (((j.factorial * (4 + k - j - 2).factorial : ℚ) / ((4 - 2).factorial : ℚ))) *
            (1 : ℚ) ^ j * Γderiv 2 ^ j *
            (Combinatorics.incompleteBellPoly (4 - m - 2) (k - j)
              (fun r ↦ algebraMap ℚ ℚ (((r + 1 : ℕ) : ℚ)⁻¹) *
                evalZero (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1))) *
              (if j = 1 ∧ m = 1 then (1 : ℚ) else 0))) =
        ((Ring.choose ((k : ℤ) - 3) 0 : ℤ) : ℚ) * (Nat.choose 4 0 : ℚ) *
            (((Nat.factorial 0 * (4 + k - 0 - 2).factorial : ℚ) / ((4 - 2).factorial : ℚ))) *
            evalZero (MvPolynomial.pderiv 2
              (Combinatorics.incompleteBellPoly (4 - 0 - 2) (k - 0)
                (fun r ↦ algebraMap ℚ (MvPolynomial ℕ ℚ) (((r + 1 : ℕ) : ℚ)⁻¹) *
                  tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1)))) +
          ((Ring.choose ((k : ℤ) - 3) 1 : ℤ) : ℚ) * (Nat.choose 4 1 : ℚ) *
            (((Nat.factorial 1 * (4 + k - 1 - 2).factorial : ℚ) / ((4 - 2).factorial : ℚ))) *
            Γderiv 2 *
            Combinatorics.incompleteBellPoly (4 - 1 - 2) (k - 1)
              (fun r ↦ algebraMap ℚ ℚ (((r + 1 : ℕ) : ℚ)⁻¹) *
                evalZero (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1
    · rw [Finset.sum_eq_single 0 (fun j _ hj ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h),
        Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [hm])
          (fun h ↦ absurd (Finset.mem_range.mpr (by decide)) h)]
      simp
    · rw [Finset.sum_eq_single 1 (fun j _ hj ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
        Finset.sum_eq_single 1 (fun m _ hm ↦ by simp [hm])
          (fun h ↦ absurd (Finset.mem_range.mpr (by decide)) h)]
      simp
  rw [Finset.sum_congr rfl fun k hk ↦ congrArg _ (hcollapse k hk),
    show Finset.Icc (1 : ℕ) (4 - 2) = {1, 2} by decide, Finset.sum_pair (by decide)]
  have hp1 : evalZero (MvPolynomial.pderiv 2 (Combinatorics.incompleteBellPoly 2 1
      (fun s ↦ algebraMap ℚ (MvPolynomial ℕ ℚ) (((s + 1 : ℕ) : ℚ)⁻¹) *
        tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (s + 1)))) = 2 := by
    rw [pderiv_bell_tildeA_evalZero Γderiv 1 hvac (by decide : 2 ≤ 2) 2 1,
      ite_eq_right_iff.mpr (by decide), show 1 - 1 = 0 by decide, show 2 - 0 + 1 = 3 by decide,
      show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide),
      pderiv_tildeA_evalZero Γderiv 1 hvac (by decide : 2 ≤ 2) 2,
      pderiv_tildeA_evalZero Γderiv 1 hvac (by decide : 2 ≤ 2) 3,
      show 2 + 1 - 2 = 1 by decide, show 2 + 1 - 3 = 0 by decide,
      Combinatorics.incompleteBellPoly_succ_zero, Combinatorics.incompleteBellPoly_zero_zero]
    norm_num [Γderiv, Nat.choose]
  have hp2 : evalZero (MvPolynomial.pderiv 2 (Combinatorics.incompleteBellPoly 2 2
      (fun s ↦ algebraMap ℚ (MvPolynomial ℕ ℚ) (((s + 1 : ℕ) : ℚ)⁻¹) *
        tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (s + 1)))) = 1 := by
    rw [pderiv_bell_tildeA_evalZero Γderiv 1 hvac (by decide : 2 ≤ 2) 2 2,
      ite_eq_right_iff.mpr (by decide), show 2 - 1 = 1 by decide,
      show 2 - 1 + 1 = 2 by decide, Finset.Icc_self, Finset.sum_singleton,
      pderiv_tildeA_evalZero Γderiv 1 hvac (by decide : 2 ≤ 2) 2,
      show 2 + 1 - 2 = 1 by decide, Combinatorics.incompleteBellPoly_one le_rfl]
    norm_num [tildeA_zPoly_evalZero, Γderiv, Nat.choose]
  have hb10 : Combinatorics.incompleteBellPoly 1 0
      (fun r ↦ algebraMap ℚ ℚ (((r + 1 : ℕ) : ℚ)⁻¹) *
        evalZero (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1))) = 0 :=
    Combinatorics.incompleteBellPoly_succ_zero (n := 0) _
  have hb11 : Combinatorics.incompleteBellPoly 1 1
      (fun r ↦ algebraMap ℚ ℚ (((r + 1 : ℕ) : ℚ)⁻¹) *
        evalZero (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly (1 : ℚ)) (r + 1))) = 1 / 2 := by
    rw [Combinatorics.incompleteBellPoly_one le_rfl, tildeA_zPoly_evalZero _ _ hvac]
    norm_num [Γderiv]
  change _ ≠ (-1 : ℚ) ^ (1 - 1) * (↑((isUnit_one : IsUnit (1 : ℚ)).unit⁻¹) : ℚ) ^ (2 * 1 - 2) *
      _ + (-1 : ℚ) ^ (2 - 1) * (↑((isUnit_one : IsUnit (1 : ℚ)).unit⁻¹) : ℚ) ^ (2 * 2 - 2) * _
  rw [hp1, hp2, hb10, hb11]
  have hc1 : Ring.choose (((1 : ℕ) : ℤ) - 3) 0 = 1 := by decide
  have hc2 : Ring.choose (((2 : ℕ) : ℤ) - 3) 0 = 1 := by decide
  have hc3 : Ring.choose (((2 : ℕ) : ℤ) - 3) 1 = -1 := by decide
  have hc4 : Ring.choose (((1 : ℕ) : ℤ) - 3) 1 = -2 := by decide
  have hu : (↑((isUnit_one : IsUnit (1 : ℚ)).unit⁻¹) : ℚ) = 1 := by simp
  rw [hc1, hc2, hc3, hc4, hu]
  norm_num [Γderiv, Nat.factorial, Nat.choose]

/-- Printed-formula witness for `counting.tex:1133` (`arXiv:2510.24866v3`; historical witness
name retained): at `(n, i) = (4, 2)`, the `k = 2` term of `firstSumREqI` carries
`(Γderiv 2) ^ (-(2 - 2)) = 1`, whereas the printed `(Γderiv 2) ^ k` denominator at
`counting.tex:1133` differs whenever `Γderiv 2 ≠ 1` (`-12 ≠ -3`). -/
theorem exists_erratum_eq1121_counterexample :
    ∃ (Γderiv : ℕ → ℚ) (z1 : ℚ) (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)),
      Γderiv 1 = 0 ∧
      firstSumREqI Γderiv z1 hz1 hG2 4 2 ≠
        ∑ k ∈ Finset.Icc (1 : ℕ) (4 - 2),
          z1 ^ (4 - 2) * (-1 : ℚ) ^ (k - 1) * (↑(hG2.unit⁻¹) : ℚ) ^ k *
            ((4 + k - 2).choose 2 : ℚ) *
            Combinatorics.incompleteBellPoly (4 + k - 2 - 2) (k - 1)
              (fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)) := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else (2 : ℚ)
  have hG2 : IsUnit (Γderiv 2) := by norm_num [Γderiv]
  refine ⟨Γderiv, 1, isUnit_one, hG2, by simp [Γderiv], ?_⟩
  rw [firstSum_r_eq_i_evalZero Γderiv 1 isUnit_one hG2 (by decide) (by decide)]
  rw [show Finset.Icc (1 : ℕ) (4 - 2) = {1, 2} by decide, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]
  have hb1 : Combinatorics.incompleteBellPoly (4 + 1 - 2 - 2) (1 - 1)
      (fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)) = 0 :=
    Combinatorics.incompleteBellPoly_succ_zero (n := 0) _
  have hb2 : Combinatorics.incompleteBellPoly (4 + 2 - 2 - 2) (2 - 1)
      (fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)) = 2 := by
    rw [show 4 + 2 - 2 - 2 = 2 by decide, show 2 - 1 = 1 by decide,
      Combinatorics.incompleteBellPoly_one (by decide : 1 ≤ 2)]
    norm_num [Γderiv]
  have hinv : (↑(hG2.unit⁻¹) : ℚ) = 1 / 2 := by
    have hmul : (↑(hG2.unit⁻¹) : ℚ) * 2 = 1 := hG2.unit.inv_val
    linarith
  rw [hb1, hb2, hinv]
  norm_num [Γderiv, Nat.choose]

/-- Printed-formula witness for `counting.tex:1194, 1199, 1207` (`arXiv:2510.24866v3`;
historical witness name retained): in `covariantAmplitudeB`, the vertex weights are
`tildeC Γderiv z1 n` (`k = 1`) and `tildeC Γderiv z1 (i + 2)` (`k ≥ 2`), rather than the printed
`tildeC Γderiv z1 (n - 1)` (`1194`) and `tildeC Γderiv z1 (i + 1)` (`1194, 1199, 1207`, giving
`-3/2 ≠ -5` at `n = 4`). -/
theorem exists_erratum_eq1182_counterexample :
    ∃ (Γderiv : ℕ → ℚ) (z1 : ℚ) (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)),
      Γderiv 1 = 0 ∧
      covariantAmplitudeB Γderiv z1 hz1 hG2 4 ≠
        ∑ k ∈ Finset.Icc (1 : ℕ) (4 - 2),
          propFactor z1 (Γderiv 2) hz1 hG2 k *
            refinedCountingCoeff (fun m _ ↦ tildeC Γderiv z1 (m - 1)) 4 k := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else if k = 2 then 2 else if k = 3 then 1 else 0
  have hG2 : IsUnit (Γderiv 2) := by norm_num [Γderiv]
  refine ⟨Γderiv, 1, isUnit_one, hG2, by simp [Γderiv], ?_⟩
  rw [covariantAmplitudeB_eq_covariantTensorSum, covariantTensorSum_eq_sum_wardPoly,
    show Finset.Icc (1 : ℕ) (4 - 2) = {1, 2} by decide, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), propFactor_one, refinedCountingCoeff_one,
    refinedCountingCoeff_of_two_le _ _ le_rfl,
    show (4 - 2 : ℕ) = 2 by decide, Combinatorics.wardPoly_two_one,
    Combinatorics.wardPoly_two_two]
  simp only [show 4 - 2 - 1 = 1 by decide, Finset.Icc_self, Finset.sum_singleton,
    show (1 + 2 : ℕ) = 3 by decide, tildeC_apply, one_pow, mul_one,
    show 2 * 2 - 2 = 2 by decide]
  set p : Polynomial ℚ := ∑ l ∈ Finset.Icc 1 3,
    Polynomial.C (algebraMap ℚ ℚ (((3 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
      Γderiv (3 - 1)) * Polynomial.X ^ l
  have hp0 : p.coeff 0 = 0 := by
    dsimp only [p]
    rw [Polynomial.finsetSum_coeff, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hp1 : p.coeff 1 = 1 := by
    dsimp only [p]
    rw [Polynomial.finsetSum_coeff, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Polynomial.coeff_C_mul_X_pow]
    norm_num [Γderiv, Nat.factorial]
  have hpoly0 : (Polynomial.C p * Polynomial.X ^ 1) ^ 2 =
      Polynomial.C (p ^ 2) * Polynomial.X ^ 2 := by
    rw [mul_pow, ← Polynomial.C_pow, pow_one]
  have hinv : (↑(hG2.unit⁻¹) : ℚ) = 1 / 2 := by
    have hmul : (↑(hG2.unit⁻¹) : ℚ) * 2 = 1 := hG2.unit.inv_val
    linarith
  rw [hpoly0, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, pow_two p,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hp0, hp1]
  norm_num [Γderiv, propFactor_def, hinv, Nat.factorial]

end AdditionalErrataWitnesses

section HomogeneousCounting

open scoped Papers.arxiv_2510_24866

/-- Univariate specialization $W_{n, k}(1, x, x^2, \dots) = x^{n - k} W(n, k)$
(`counting.tex:636`) over any commutative $\mathbb{Q}$-algebra $R$ when $k \le n$. -/
theorem wardPoly_pow_pred {R : Type*} [CommRing R] [Algebra ℚ R] {n k : ℕ} (hk : k ≤ n)
    (x : R) :
    Combinatorics.wardPoly n k (fun m ↦ x ^ (m - 1)) =
      x ^ (n - k) * (Nat.wardNumber n k : R) := by
  rw [Combinatorics.wardPoly_eq_sum_piAntidiag_Icc hk]
  have hterm : ∀ l ∈ (Finset.piAntidiag (Finset.Icc 1 (n - k + 1)) k).filter
        (fun l ↦ ∑ i ∈ Finset.Icc 1 (n - k + 1), i * l i = n),
      algebraMap ℚ R
          (((n + k).factorial : ℚ) /
            (∏ i ∈ Finset.Icc 1 (n - k + 1), ((l i).factorial : ℚ))) *
        ∏ i ∈ Finset.Icc 1 (n - k + 1),
          (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * x ^ (i - 1)) ^ l i =
        x ^ (n - k) *
          (algebraMap ℚ R
              (((n + k).factorial : ℚ) /
                (∏ i ∈ Finset.Icc 1 (n - k + 1), ((l i).factorial : ℚ))) *
            ∏ i ∈ Finset.Icc 1 (n - k + 1),
              (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * (1 : R)) ^ l i) := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hl
    have hsum_eq : ∑ i ∈ Finset.Icc 1 (n - k + 1), (i - 1) * l i = n - k := by
      have h1 : ∑ i ∈ Finset.Icc 1 (n - k + 1), (i - 1) * l i +
          ∑ i ∈ Finset.Icc 1 (n - k + 1), l i =
          ∑ i ∈ Finset.Icc 1 (n - k + 1), i * l i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        calc (i - 1) * l i + l i = (i - 1 + 1) * l i := by ring
          _ = i * l i := by rw [Nat.sub_add_cancel hi1]
      rw [hl.1.1, hl.2] at h1; omega
    have hpow : (∏ i ∈ Finset.Icc 1 (n - k + 1), (x ^ (i - 1)) ^ l i) = x ^ (n - k) := by
      simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, hsum_eq]
    have hprod : (∏ i ∈ Finset.Icc 1 (n - k + 1),
        (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * x ^ (i - 1)) ^ l i) =
        x ^ (n - k) * ∏ i ∈ Finset.Icc 1 (n - k + 1),
          (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * (1 : R)) ^ l i := by
      simp only [mul_one, mul_pow, Finset.prod_mul_distrib]
      rw [hpow, mul_comm]
    rw [hprod]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Combinatorics.wardPoly_eq_sum_piAntidiag_Icc hk (fun _ ↦ (1 : R)),
    Combinatorics.wardPoly_const_one]

/-- General homogeneous $r$-valent diagram count (`counting.tex:638-806`, Fig. 6 at `650-796`):
for every $r \ge 3$ and $k \ge 1$, the cardinality of
`{d : LeafLabeledDiagram ((r - 2) * k + 2) k // IsHomogeneousValenceDiagram r d}` equals
`homogeneousInsertCount r k` (and hence `((r - 1) * k)! / ((r - 1)! ^ k * k!)`). -/
theorem card_homogeneous_leafLabeledDiagram {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    Fintype.card {d : LeafLabeledDiagram ((r - 2) * k + 2) k //
        IsHomogeneousValenceDiagram r d} = homogeneousInsertCount r k := by
  classical
  let n := (r - 2) * k + 2
  have hn : 3 ≤ n := by
    have hmul : 1 ≤ (r - 2) * k := Nat.mul_pos (by omega) hk
    omega
  have hk_mem : k ∈ Finset.Icc 1 (n - 2) := Finset.mem_Icc.mpr ⟨hk, by
    have : k ≤ (r - 2) * k := Nat.le_mul_of_pos_left k (by omega)
    omega⟩
  let a : ℕ → ℕ → ℚ := fun m _ ↦ if m = r then 1 else 0
  let aSym : ℕ → ℚ := fun m ↦ if m = r - 2 then 1 else 0
  have hred_eq : refinedCountingCoeff a n k =
      refinedCountingCoeff (fun m _ ↦ aSym (m - 2)) n k := by
    rcases eq_or_ne k 1 with hk1 | hk_ne1
    · subst hk1
      simp only [refinedCountingCoeff_one, a, aSym, n, mul_one]
      split_ifs with h1 h2 h2 <;> first | rfl | omega
    · have hk2 : 2 ≤ k := by omega
      simp only [refinedCountingCoeff_of_two_le _ _ hk2]
      have hpoly_eq :
          (∑ i ∈ Finset.Icc 1 (n - k - 1),
              Polynomial.C (∑ l ∈ Finset.Icc 1 (i + 2),
                Polynomial.C
                  (algebraMap ℚ ℚ (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
                    a (i + 2) l) * Polynomial.X ^ l) * Polynomial.X ^ i) =
            ∑ i ∈ Finset.Icc 1 (n - k - 1),
              Polynomial.C (∑ l ∈ Finset.Icc 1 (i + 2),
                Polynomial.C
                  (algebraMap ℚ ℚ (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
                    aSym (i + 2 - 2)) * Polynomial.X ^ l) * Polynomial.X ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have heq : a (i + 2) l = aSym (i + 2 - 2) := by
          simp only [a, aSym]; split_ifs <;> first | rfl | omega
        rw [heq]
      rw [hpoly_eq]
  have hleft : refinedCountingCoeff a n k = (homogeneousInsertCount r k : ℚ) := by
    rw [hred_eq, refinedCountingCoeff_sym_eq_wardPoly aSym hn hk_mem,
      show n - 2 = (r - 2) * k by omega, wardPoly_single_valence r k hr (1 : ℚ),
      one_pow, mul_one]
  have hw : ∀ d : LeafLabeledDiagram n k,
      diagramWeight a d = if IsHomogeneousValenceDiagram r d then (1 : ℚ) else 0 := fun d ↦
    Quotient.inductionOn d fun T ↦ by
      rw [diagramWeight_mk, treeVertexWeight_def, isHomogeneousValenceDiagram_mk,
        isHomogeneousValence_def]
      split_ifs with hhom
      · refine Finset.prod_eq_one fun u _ ↦ ?_
        dsimp only [a]; exact ite_eq_left_iff.mpr fun h ↦ absurd (hhom u) h
      · push Not at hhom
        obtain ⟨u, hu⟩ := hhom
        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        dsimp only [a]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
  have hright : refinedCountingCoeff a n k =
      (Fintype.card {d : LeafLabeledDiagram n k //
        IsHomogeneousValenceDiagram r d} : ℚ) := by
    rw [refinedCountingCoeff_eq_sum_leafLabeledDiagram a hn hk_mem]
    simp_rw [hw, Finset.sum_boole, Fintype.card_subtype]
  exact Nat.cast_injective (R := ℚ) (hright.symm.trans hleft)

/-- Diagram-level edge-insertion recursion (`counting.tex:804-806`, Fig. 6 at `650-796`): for
every `3 ≤ r` and `2 ≤ k`, attaching the `k`-th `r`-valent vertex onto an edge of an
`(r - 2)(k - 1) + 2`-point homogeneous `r`-valent diagram with `m = (r - 1) * (k - 1) + 1` edges
multiplies the count of leaf-labeled diagrams by `binom(m + r - 3, r - 2)`. -/
theorem card_homogeneous_leafLabeledDiagram_step {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    Fintype.card {d : LeafLabeledDiagram ((r - 2) * k + 2) k //
        IsHomogeneousValenceDiagram r d} =
      let m := (r - 1) * (k - 1) + 1
      ((m + r - 3).choose (r - 2)) *
        Fintype.card {d : LeafLabeledDiagram ((r - 2) * (k - 1) + 2) (k - 1) //
          IsHomogeneousValenceDiagram r d} := by
  rw [card_homogeneous_leafLabeledDiagram hr (by omega : 1 ≤ k),
    card_homogeneous_leafLabeledDiagram hr (by omega : 1 ≤ k - 1),
    homogeneousInsertCount_step_of_two_le hr hk]

/-- Quartic (`r = 4`) diagram counts on `LeafLabeledDiagram` (`1, 10, 280, 15400, 1401400`,
`counting.tex:646-649`, Fig. 6 lower row `720-796`). -/
theorem card_homogeneous_four_leafLabeledDiagram_values :
    Fintype.card {d : LeafLabeledDiagram ((4 - 2) * 1 + 2) 1 //
        IsHomogeneousValenceDiagram 4 d} = 1 ∧
    Fintype.card {d : LeafLabeledDiagram ((4 - 2) * 2 + 2) 2 //
        IsHomogeneousValenceDiagram 4 d} = 10 ∧
    Fintype.card {d : LeafLabeledDiagram ((4 - 2) * 3 + 2) 3 //
        IsHomogeneousValenceDiagram 4 d} = 280 ∧
    Fintype.card {d : LeafLabeledDiagram ((4 - 2) * 4 + 2) 4 //
        IsHomogeneousValenceDiagram 4 d} = 15400 ∧
    Fintype.card {d : LeafLabeledDiagram ((4 - 2) * 5 + 2) 5 //
        IsHomogeneousValenceDiagram 4 d} = 1401400 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [card_homogeneous_leafLabeledDiagram (by decide) (by decide)]
  · exact homogeneousInsertCount_four_values.1
  · exact homogeneousInsertCount_four_values.2.1
  · exact homogeneousInsertCount_four_values.2.2.1
  · exact homogeneousInsertCount_four_values.2.2.2.1
  · exact homogeneousInsertCount_four_values.2.2.2.2

/-- Quintic (`r = 5`) diagram edge-insertion recursion (`counting.tex:797-801`) on
`LeafLabeledDiagram`: for `2 ≤ k`, with `m = 4 * (k - 1) + 1` edges, the count multiplies by
`m * (m + 1) * (m + 2) / 6 = (m + 2).choose 3`. -/
theorem card_homogeneous_five_leafLabeledDiagram_step {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card {d : LeafLabeledDiagram ((5 - 2) * k + 2) k //
        IsHomogeneousValenceDiagram 5 d} =
      let m := 4 * (k - 1) + 1
      (m * (m + 1) * (m + 2) / 6) *
        Fintype.card {d : LeafLabeledDiagram ((5 - 2) * (k - 1) + 2) (k - 1) //
          IsHomogeneousValenceDiagram 5 d} := by
  have hstep := card_homogeneous_leafLabeledDiagram_step (r := 5) (k := k) (by decide) hk
  dsimp only at hstep ⊢
  rw [hstep]
  congr 1
  let m := 4 * (k - 1) + 1
  have hch := Nat.choose_eq_descFactorial_div_factorial (m + 2) 3
  rw [show Nat.descFactorial (m + 2) 3 = (m + 2) * (m + 1) * m from by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring] at hch
  rw [show (5 - 1) * (k - 1) + 1 + 5 - 3 = m + 2 by omega, show 5 - 2 = 3 by decide, hch]
  rw [show (m + 2) * (m + 1) * m = m * (m + 1) * (m + 2) by ring,
    show Nat.factorial 3 = 6 by decide]

end HomogeneousCounting

end Papers.arxiv_2510_24866
