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

public import Papers.arxiv_2510_24866.CovariantRules
public import Papers.arxiv_2510_24866.SixPointCovariant
public import Papers.arxiv_2510_24866.CovarianceFirstOrder

import PaperLib.Combinatorics.Enumerative.WardPolynomial
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Field

/-!
# Covariant Rules Re-Export, Scalar Specialization, and Multi-Field Examples

Re-exports `Papers.arxiv_2510_24866.CovariantRules` and
`Papers.arxiv_2510_24866.SixPointCovariant`, specializes the multi-index six-point covariant
amplitude to $d = 1$ (`sixPointCovariantAmplitude_scalar_eq`), and provides Section 4
printed-formula witnesses, Table 1 verification (`table1_totalWardNumber_values`), and the $d = 2$
multi-field `GL(2, ℚ)` witness (`exists_sixPoint_gl2_witness`) for Mohammad Alminawi,
*Covariance of Scattering Amplitudes from Counting Carefully*, `arXiv:2510.24866v3` (`CC BY 4.0`,
`counting.tex`).

## Main declarations

- **Re-exports**: all public declarations from `Papers.arxiv_2510_24866.CovariantRules` and
  `Papers.arxiv_2510_24866.SixPointCovariant`.
- **Six-point scalar specialization (`counting.tex:1244-1278` vs `1085-1088`)**:
  `sixPointCovariantAmplitude_scalar_eq`.
- **Printed-formula witnesses**: `exists_erratum_eq991_counterexample` (`counting.tex:1004-1006`),
  `exists_erratum_eq1080_counterexample` (`counting.tex:1092`),
  `exists_erratum_eq1108_counterexample` (`counting.tex:1120`),
  `exists_erratum_eq1142_counterexample` (`counting.tex:1153-1154`),
  `exists_erratum_eq1207_counterexample` (`counting.tex:1219`),
  `exists_erratum_eq1215_counterexample` (`counting.tex:1227`), and
  `exists_erratum_eq1223_counterexample` (`counting.tex:1235, 1241`).
- **Table 1 & multi-field non-vacuity witnesses**: `table1_totalWardNumber_values`
  (`counting.tex:574-584`) and `exists_sixPoint_gl2_witness` (a $d = 2$ multi-field `GL(2, ℚ)`
  witness on `sixPointCovariantAmplitude`).
-/

public section

namespace Papers.arxiv_2510_24866

section SumHelpers

variable {R : Type*} [CommRing R]

private lemma mul_sum2 {α : Type*} [Fintype α] (r : R) (f : α → α → R) :
    r * (∑ a₁, ∑ a₂, f a₁ a₂) = ∑ a₁, ∑ a₂, r * f a₁ a₂ := by simp_rw [Finset.mul_sum]

private lemma mul_sum4 {α : Type*} [Fintype α] (r : R) (f : α → α → α → α → R) :
    r * (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄) =
      ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, r * f a₁ a₂ a₃ a₄ := by simp_rw [Finset.mul_sum]

private lemma mul_sum6 {α : Type*} [Fintype α] (r : R) (f : α → α → α → α → α → α → R) :
    r * (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ a₅, ∑ a₆, f a₁ a₂ a₃ a₄ a₅ a₆) =
      ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ a₅, ∑ a₆, r * f a₁ a₂ a₃ a₄ a₅ a₆ := by simp_rw [Finset.mul_sum]

private lemma sum_pair_mul_pair {α : Type*} [Fintype α] (f g : α → α → R) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ * g b₁ b₂) =
      (∑ a₁, ∑ a₂, f a₁ a₂) * (∑ b₁, ∑ b₂, g b₁ b₂) := by
  symm; simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma sum_triple_seq {α : Type*} [Fintype α] (f g h : α → α → R) :
    (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, f b₁ b₂ * g b₃ b₄ * h b₅ b₆) =
      (∑ b₁, ∑ b₂, f b₁ b₂) * (∑ b₃, ∑ b₄, g b₃ b₄) * (∑ b₅, ∑ b₆, h b₅ b₆) := by
  symm; rw [← sum_pair_mul_pair f g]; simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma sum_triple_star {α : Type*} [Fintype α] (f g h : α → α → R) :
    (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, f b₁ b₂ * g b₃ b₅ * h b₄ b₆) =
      (∑ b₁, ∑ b₂, f b₁ b₂) * (∑ b₃, ∑ b₅, g b₃ b₅) * (∑ b₄, ∑ b₆, h b₄ b₆) := by
  trans ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₅, ∑ b₄, ∑ b₆, f b₁ b₂ * g b₃ b₅ * h b₄ b₆
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · exact sum_triple_seq f g h

end SumHelpers

section SixPointScalar

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Scalar ($d = 1$) specialization (`counting.tex:1244-1278` vs `1085-1088`)**:
specializing `sixPointCovariantAmplitude` to `d = 1`, `R_m = fun _ ↦ Γderiv m`, and
`Δ _ _ _ = -(↑(hG2.unit⁻¹) : R)` recovers `covariantTensorSum Γderiv hG2 6`. -/
theorem sixPointCovariantAmplitude_scalar_eq (Γderiv : ℕ → R) (hG2 : IsUnit (Γderiv 2)) :
    sixPointCovariantAmplitude
        (fun _ : Fin 3 → Fin 1 ↦ Γderiv 3) (fun _ : Fin 4 → Fin 1 ↦ Γderiv 4)
        (fun _ : Fin 5 → Fin 1 ↦ Γderiv 5) (fun _ : Fin 6 → Fin 1 ↦ Γderiv 6)
        (fun _ _ _ ↦ -(↑(hG2.unit⁻¹) : R)) (fun _ ↦ 0) =
      covariantTensorSum Γderiv hG2 6 := by
  let δ : R := -(↑(hG2.unit⁻¹) : R)
  have hL : sixPointCovariantAmplitude
      (fun _ : Fin 3 → Fin 1 ↦ Γderiv 3) (fun _ : Fin 4 → Fin 1 ↦ Γderiv 4)
      (fun _ : Fin 5 → Fin 1 ↦ Γderiv 5) (fun _ : Fin 6 → Fin 1 ↦ Γderiv 6)
      (fun _ _ _ ↦ δ) (fun _ ↦ 0) =
      Γderiv 6 + (15 * Γderiv 3 * Γderiv 5 + 10 * Γderiv 4 ^ 2) * δ +
        105 * Γderiv 3 ^ 2 * Γderiv 4 * δ ^ 2 + 105 * Γderiv 3 ^ 4 * δ ^ 3 := by
    rw [sixPointCovariantAmplitude_def]; simp only [Fintype.sum_unique]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      show (Nat.factorial 6 : ℕ) = 720 by decide, nsmul_eq_mul, ← mul_assoc,
      show algebraMap ℚ R (720⁻¹) * ((720 : ℕ) : R) = 1 from by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul]; norm_num, one_mul]; ring
  have hR : covariantTensorSum Γderiv hG2 6 =
      Γderiv 6 + (15 * Γderiv 3 * Γderiv 5 + 10 * Γderiv 4 ^ 2) * δ +
        105 * Γderiv 3 ^ 2 * Γderiv 4 * δ ^ 2 + 105 * Γderiv 3 ^ 4 * δ ^ 3 := by
    rw [covariantTensorSum_eq_sum_wardPoly, show Finset.Icc 1 (6 - 2) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (6 - 2 : ℕ) = 4 by decide, Combinatorics.wardPoly_four_one,
      Combinatorics.wardPoly_four_two, Combinatorics.wardPoly_four_three,
      Combinatorics.wardPoly_four_four]
    dsimp only [δ]; ring
  rw [hL, hR]

end SixPointScalar

/-! ### 3. Printed-Formula Witnesses and Multi-Field Non-Vacuity Witnesses -/

section ErrataAndWitnesses

/-- Printed-formula witness for `counting.tex:1004-1006` (retaining historical witness name
`exists_erratum_eq991_counterexample`): `aPhys Γderiv z (i + 2) l` carries coefficient `(l - 1)`
on `bCoeff Γderiv z (i + 1) * z 1`, distinguishing it from the printed expression
`tildeA Γderiv z (i + 1) + l * bCoeff Γderiv z (i + 1) * z 1`. -/
theorem exists_erratum_eq991_counterexample :
    ∃ (Γderiv z : ℕ → ℚ) (i l : ℕ),
      Γderiv 1 = 0 ∧ IsUnit (z 1) ∧ IsUnit (Γderiv 2) ∧
      aPhys Γderiv z (i + 2) l ≠
        tildeA Γderiv z (i + 1) + (l : ℚ) * bCoeff Γderiv z (i + 1) * z 1 := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else 1
  let z : ℕ → ℚ := fun _ ↦ 1
  refine ⟨Γderiv, z, 0, 1, by simp [Γderiv], by norm_num [z], by norm_num [Γderiv], ?_⟩
  rw [aPhys_add_two_eq, bCoeff_def]
  intro h; norm_num [Γderiv, z] at h

/-- Printed-formula witness for `counting.tex:1092` (retaining historical witness name
`exists_erratum_eq1080_counterexample`): in the linear limit `z_2 = z_3 = ... = 0`,
`amputatedAmplitude` scales by `z_1^n` (as in `counting.tex:1086, 1103`) rather than the
"coefficient of $z_1^{n+2}$" stated in the prose at `counting.tex:1092`. -/
theorem exists_erratum_eq1080_counterexample :
    ∃ (Γderiv z : ℕ → ℚ) (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)),
      Γderiv 1 = 0 ∧ (∀ m, 2 ≤ m → z m = 0) ∧
        amputatedAmplitude Γderiv z hz1 hG2 4 ≠
          z 1 ^ (4 + 2) * covariantTensorSum Γderiv hG2 4 := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else 1
  let z : ℕ → ℚ := fun m ↦ if m = 1 then 2 else 0
  have hz1 : IsUnit (z 1) := isUnit_iff_ne_zero.mpr (by norm_num [z])
  have hG2 : IsUnit (Γderiv 2) := isUnit_iff_ne_zero.mpr (by norm_num [Γderiv])
  refine ⟨Γderiv, z, hz1, hG2, by simp [Γderiv], fun m hm ↦ by simp [z, show m ≠ 1 by omega], ?_⟩
  have hcov : covariantTensorSum Γderiv hG2 4 = -2 := by
    rw [covariantTensorSum_eq_sum_wardPoly, show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
      Finset.sum_pair (by decide), show (4 - 2 : ℕ) = 2 by rfl,
      Combinatorics.wardPoly_two_one, Combinatorics.wardPoly_two_two]
    simp [Γderiv]; norm_num
  rw [amputatedAmplitude_of_linear Γderiv z (by simp [Γderiv])
    (fun m hm ↦ by simp [z, show m ≠ 1 by omega]) hz1 hG2 4, hcov]
  norm_num [z]

/-- Printed-formula witness for `counting.tex:1120` (retaining historical witness name
`exists_erratum_eq1108_counterexample`): at `r = i`, the derivative of `tildeA` with respect to
`z_i` evaluates to `Γ^{(2)} z_1` (as used in `counting.tex:1124`) rather than
`binom(i + 1, i) Γ^{(2)} z_1` in `counting.tex:1120`. -/
theorem exists_erratum_eq1108_counterexample :
    ∃ (Γderiv : ℕ → ℚ) (z1 : ℚ),
      Γderiv 1 = 0 ∧ IsUnit z1 ∧ IsUnit (Γderiv 2) ∧
        evalZero (MvPolynomial.pderiv 2 (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) 2)) ≠
          ((2 + 1).choose 2 : ℚ) * Γderiv 2 * z1 := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else 2
  refine ⟨Γderiv, 2, by simp [Γderiv], by norm_num, by norm_num [Γderiv], ?_⟩
  rw [pderiv_tildeA_evalZero Γderiv 2 (by simp [Γderiv]) (by decide : 2 ≤ 2) 2]; norm_num [Γderiv]

/-- Printed-formula witness for `counting.tex:1153-1154` (retaining historical witness name
`exists_erratum_eq1142_counterexample`): after shifting `k`, the combined first- and second-order
sum carries `(k - 1)` (from `(k - 2)` in `counting.tex:1148`, matching the cancellation in
`counting.tex:1162, 1166-1168`) rather than `(k)` at `(n, i) = (5, 2)` (`50 ≠ 61`). -/
theorem exists_erratum_eq1142_counterexample :
    ∃ (Γderiv : ℕ → ℚ) (z1 : ℚ) (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)),
      Γderiv 1 = 0 ∧
        firstSumREqI Γderiv z1 hz1 hG2 5 2 +
            evalZero (secondDerivSum Γderiv z1 hz1 hG2 5 2) ≠
          ∑ k ∈ Finset.Icc (1 : ℕ) (5 - 3),
            z1 ^ (5 - 2) * (-1 : ℚ) ^ k * (↑(hG2.unit⁻¹) : ℚ) ^ (k - 1) *
              (((5 + k - 1).choose 2 : ℚ) + (k : ℚ) * ((5 + k - 2).choose 1 : ℚ)) *
              Combinatorics.incompleteBellPoly (5 + k - 2 - 1) k
                (fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)) := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else 1
  let xΓ : ℕ → ℚ := fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)
  have hG2 : IsUnit (Γderiv 2) := isUnit_iff_ne_zero.mpr (by norm_num [Γderiv])
  refine ⟨Γderiv, 1, isUnit_one, hG2, by simp [Γderiv], ?_⟩
  have hb31 : Combinatorics.incompleteBellPoly 3 1 xΓ = 1 := by
    rw [Combinatorics.incompleteBellPoly_one (by decide)]; norm_num [xΓ, Γderiv]
  have hb42 : Combinatorics.incompleteBellPoly 4 2 xΓ = 3 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, show (2 : ℕ) = 1 + 1 by rfl,
      Combinatorics.incompleteBellPoly_succ_succ_Icc (by decide : 1 ≤ 3),
      show Finset.Icc 0 (3 - 1) = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp only [Combinatorics.incompleteBellPoly_one (by decide : 1 ≤ 3 - 1),
      Combinatorics.incompleteBellPoly_one (by decide : 1 ≤ 3 - 2), xΓ, Γderiv]; norm_num
  rw [combinedFirstAndSecond_evalZero Γderiv 1 (by simp [Γderiv]) isUnit_one hG2
    (by decide : 3 ≤ 5) (by decide : 2 ≤ 2)]
  change (∑ k ∈ Finset.Icc (1 : ℕ) (5 - 3), _) ≠ (∑ k ∈ Finset.Icc (1 : ℕ) (5 - 3), _)
  rw [show Finset.Icc (1 : ℕ) (5 - 3) = {1, 2} by decide, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), hb31, hb42]
  simp [show Nat.choose 5 2 = 10 by decide, show Nat.choose 6 2 = 15 by decide]; norm_num

/-- Printed-formula witness for `counting.tex:1219` (retaining historical witness name
`exists_erratum_eq1207_counterexample`): `(hPoly Γderiv z1 M ^ k).coeff d` carries prefactor
`k! / d!` (matching the middle expression of `counting.tex:1219` and `counting.tex:1223`),
distinguishing it from `(k + 1)! / d!` on the right-hand side of `counting.tex:1219`. -/
theorem exists_erratum_eq1207_counterexample :
    ∃ (Γderiv : ℕ → ℚ) (z1 : ℚ),
      Γderiv 1 = 0 ∧ IsUnit z1 ∧ IsUnit (Γderiv 2) ∧
      ((hPoly Γderiv z1 1 ^ 2).coeff 2) ≠
        (Polynomial.X + 1) ^ (2 + 2) *
          Polynomial.C (algebraMap ℚ ℚ (((2 + 1).factorial : ℚ) / ((2 : ℕ).factorial : ℚ)) *
            Combinatorics.incompleteBellPoly 2 2
              (fun r ↦ algebraMap ℚ ℚ (((r + 1 : ℕ) : ℚ)⁻¹) * tildeC Γderiv z1 (r + 2))) := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else 1
  refine ⟨Γderiv, 1, by simp [Γderiv], isUnit_one, by norm_num [Γderiv], ?_⟩
  rw [coeff_hPoly_pow_of_le _ _ (by decide : 2 - 2 + 1 ≤ 1)]
  intro h
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h
  simp only [Polynomial.coeff_mul_C, Combinatorics.incompleteBellPoly_two_two, tildeC_apply,
    Polynomial.coeff_X_add_one_pow] at hc
  norm_num [Γderiv] at hc

/-- Printed-formula witness for `counting.tex:1227` (retaining historical witness name
`exists_erratum_eq1215_counterexample`): `covariantAmplitudeB` retains the `z_1^n` factor from
`counting.tex:1086` (`-32 ≠ -2`) and absorbs `z_1^{2k-2}` (`-32 ≠ 1/4`), distinguishing it from
the RHS written without `z_1^n` in `counting.tex:1227`. -/
theorem exists_erratum_eq1215_counterexample :
    ∃ (Γderiv : ℕ → ℚ) (z1 : ℚ) (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)),
      Γderiv 1 = 0 ∧
      covariantAmplitudeB Γderiv z1 hz1 hG2 4 ≠ covariantTensorSum Γderiv hG2 4 ∧
        covariantAmplitudeB Γderiv z1 hz1 hG2 4 ≠
          ∑ k ∈ Finset.Icc 1 (4 - 2),
            propFactor z1 (Γderiv 2) hz1 hG2 k *
              algebraMap ℚ ℚ (((4 + k - 2).factorial : ℚ) / ((4 - 2).factorial : ℚ)) *
              Combinatorics.incompleteBellPoly (4 - 2) k
                (fun r ↦ algebraMap ℚ ℚ (((r + 1 : ℕ) : ℚ)⁻¹) * Γderiv (r + 2)) := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else 1
  have hz1 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hG2 : IsUnit (Γderiv 2) := isUnit_iff_ne_zero.mpr (by norm_num [Γderiv])
  refine ⟨Γderiv, 2, hz1, hG2, by simp [Γderiv], ?_⟩
  have hcov : covariantTensorSum Γderiv hG2 4 = -2 := by
    rw [covariantTensorSum_eq_sum_wardPoly, show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
      Finset.sum_pair (by decide), show (4 - 2 : ℕ) = 2 by rfl,
      Combinatorics.wardPoly_two_one, Combinatorics.wardPoly_two_two]
    simp [Γderiv]; norm_num
  have hb : covariantAmplitudeB Γderiv 2 hz1 hG2 4 = -32 := by
    rw [covariantAmplitudeB_eq_covariantTensorSum, hcov]; norm_num
  rw [hb, hcov]; refine ⟨by norm_num, ?_⟩
  rw [show Finset.Icc 1 (4 - 2) = {1, 2} by decide, Finset.sum_pair (by decide),
    show (4 - 2 : ℕ) = 2 by rfl, propFactor_def, propFactor_def,
    Combinatorics.incompleteBellPoly_two_one, Combinatorics.incompleteBellPoly_two_two]
  simp [Γderiv]; norm_num

/-- Printed-formula witness for `counting.tex:1235, 1241` (retaining historical witness name
`exists_erratum_eq1223_counterexample`): truncating the Bell-polynomial arguments at
`R_{n-k-2}` (as in `counting.tex:1235`; compare `1241`) rather than `R_{n-k+1}` omits active
higher vertices (`120 ≠ 0` and `1/2 ≠ 0` at `n = 6, k = 2`). -/
theorem exists_erratum_eq1223_counterexample :
    ∃ (Rvertex : ℕ → ℚ) (Δinv : ℚ),
      IsUnit Δinv ∧
      covariantClosedFormula Rvertex Δinv 6 ≠
        covariantClosedFormula (fun m ↦ if m ≤ 6 - 2 - 2 then Rvertex m else 0) Δinv 6 ∧
        Combinatorics.incompleteBellPoly (6 - 2) 2
            (fun m ↦ ((m + 1 : ℕ) : ℚ)⁻¹ * Rvertex (m + 2)) ≠
          Combinatorics.incompleteBellPoly (6 - 2) 2
            (fun m ↦ ((m + 1 : ℕ) : ℚ)⁻¹ *
              (if m + 2 ≤ 6 - 2 - 2 then Rvertex (m + 2) else 0)) := by
  let Rvertex : ℕ → ℚ := fun m ↦ if m = 3 ∨ m = 5 then 1 else 0
  refine ⟨Rvertex, 1, isUnit_one, ?_⟩
  have hcw : ∀ V : ℕ → ℚ, covariantClosedFormula V 1 6 =
      V 6 + (10 * V 4 ^ 2 + 15 * V 3 * V 5) + 105 * V 3 ^ 2 * V 4 + 105 * V 3 ^ 4 := fun V ↦ by
    rw [covariantClosedFormula_def, show (6 - 2 : ℕ) = 4 by rfl,
      show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hterm : ∀ k : ℕ, (1 : ℚ) ^ (k - 1) *
        algebraMap ℚ ℚ (((6 + k - 2).factorial : ℚ) / ((4 : ℕ).factorial : ℚ)) *
        Combinatorics.incompleteBellPoly 4 k
          (fun m ↦ algebraMap ℚ ℚ (((m + 1 : ℕ) : ℚ)⁻¹) * V (m + 2)) =
        Combinatorics.wardPoly 4 k (fun m ↦ V (m + 2)) := fun k ↦ by
      rw [one_pow, one_mul, show 6 + k - 2 = 4 + k by omega, ← Combinatorics.wardPoly_def]
    rw [hterm 1, hterm 2, hterm 3, hterm 4, Combinatorics.wardPoly_four_one,
      Combinatorics.wardPoly_four_two, Combinatorics.wardPoly_four_three,
      Combinatorics.wardPoly_four_four]; ring
  have hbell : ∀ V : ℕ → ℚ, Combinatorics.incompleteBellPoly (6 - 2) 2
      (fun m ↦ ((m + 1 : ℕ) : ℚ)⁻¹ * V (m + 2)) =
      (10 * V 4 ^ 2 + 15 * V 3 * V 5) / 30 := fun V ↦ by
    have hw := (Combinatorics.wardPoly_def (R := ℚ) 4 2 (fun m ↦ V (m + 2))).symm
    rw [Combinatorics.wardPoly_four_two] at hw
    norm_num [show (6 - 2 : ℕ) = 4 by rfl] at hw ⊢; linarith
  have h1 : covariantClosedFormula Rvertex 1 6 = 120 := by rw [hcw]; norm_num [Rvertex]
  have h2 : covariantClosedFormula (fun m ↦ if m ≤ 6 - 2 - 2 then Rvertex m else 0) 1 6 = 0 := by
    rw [hcw]; norm_num [Rvertex]
  have hb1 : Combinatorics.incompleteBellPoly (6 - 2) 2
      (fun m ↦ ((m + 1 : ℕ) : ℚ)⁻¹ * Rvertex (m + 2)) = 1 / 2 := by rw [hbell]; norm_num [Rvertex]
  have hb2 : Combinatorics.incompleteBellPoly (6 - 2) 2
      (fun m ↦ ((m + 1 : ℕ) : ℚ)⁻¹ * (if m + 2 ≤ 6 - 2 - 2 then Rvertex (m + 2) else 0)) = 0 := by
    rw [hbell (fun m ↦ if m ≤ 6 - 2 - 2 then Rvertex m else 0)]; norm_num [Rvertex]
  rw [h1, h2, hb1, hb2]; norm_num

/-- Positive verification of Table 1 (`counting.tex:574-584`, `W(0..5) = 1, 1, 4, 26, 236, 2752`
for `n = 2..7`) together with `W(6) = 39208` (`n = 8`). -/
theorem table1_totalWardNumber_values :
    Nat.wardNumber 0 0 = 1 ∧ Nat.totalWardNumber 1 = 1 ∧
      Nat.totalWardNumber 2 = 4 ∧ Nat.totalWardNumber 3 = 26 ∧
      Nat.totalWardNumber 4 = 236 ∧ Nat.totalWardNumber 5 = 2752 ∧
      Nat.totalWardNumber 6 = 39208 :=
  ⟨Nat.wardNumber_zero_zero, Nat.totalWardNumber_one, Nat.totalWardNumber_two,
   Nat.totalWardNumber_three, Nat.totalWardNumber_four, Nat.totalWardNumber_five,
   Nat.totalWardNumber_six⟩

/-- Joint $d = 2$ multi-field non-vacuity and nontrivial `GL(2, ℚ)` covariance witness on
`sixPointCovariantAmplitude`, with non-equal vertex components and channel-dependent
propagators. -/
theorem exists_sixPoint_gl2_witness :
    ∃ (J : Matrix.GeneralLinearGroup (Fin 2) ℚ)
      (R3 : (Fin 3 → Fin 2) → ℚ) (R4 : (Fin 4 → Fin 2) → ℚ)
      (R5 : (Fin 5 → Fin 2) → ℚ) (R6 : (Fin 6 → Fin 2) → ℚ)
      (Δ : Finset (Fin 6) → Fin 2 → Fin 2 → ℚ) (a : Fin 6 → Fin 2),
      R6 a ≠ R6 (fun _ ↦ 0) ∧
        Δ {0, 1} 0 1 ≠ Δ {0, 1, 2} 0 1 ∧
        sixPointCovariantAmplitude R3 R4 R5 R6 Δ a = 238588815 ∧
        sixPointCovariantAmplitude
            (glTransformTensor J R3) (glTransformTensor J R4)
            (glTransformTensor J R5) (glTransformTensor J R6)
            (glTransformProp J Δ) a = 412281460413 ∧
        (238588815 : ℚ) ≠ 412281460413 := by
  let w : Fin 2 → ℚ := ![1, 2]
  let a : Fin 6 → Fin 2 := ![0, 1, 0, 1, 0, 1]
  let R3 : (Fin 3 → Fin 2) → ℚ := fun u ↦ ∏ j : Fin 3, w (u j)
  let R4 : (Fin 4 → Fin 2) → ℚ := fun u ↦ ∏ j : Fin 4, w (u j)
  let R5 : (Fin 5 → Fin 2) → ℚ := fun u ↦ ∏ j : Fin 5, w (u j)
  let R6 : (Fin 6 → Fin 2) → ℚ := fun u ↦ (∏ j : Fin 6, w (u j)) + if u = a then 7 else 0
  let M : Fin 2 → Fin 2 → ℚ := ![![1, 2], ![2, 5]]
  let Δ : Finset (Fin 6) → Fin 2 → Fin 2 → ℚ := fun S b₁ b₂ ↦ (S.card : ℚ) * M b₁ b₂
  let J : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    ⟨Matrix.of ![![1, 2], ![1, 3]], Matrix.of ![![3, -2], ![-1, 1]],
      by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
      by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  have hwdot : (∑ b₁ : Fin 2, ∑ b₂ : Fin 2, w b₁ * M b₁ b₂ * w b₂) = 29 := by
    simp [Fin.sum_univ_two, w, M]; norm_num
  have hw3 : ∀ x₀ x₁ x₂ : Fin 2, R3 ![x₀, x₁, x₂] = w x₀ * w x₁ * w x₂ :=
    fun _ _ _ ↦ by dsimp only [R3]; rw [Fin.prod_univ_three]; rfl
  have hw4 : ∀ x₀ x₁ x₂ x₃ : Fin 2, R4 ![x₀, x₁, x₂, x₃] = w x₀ * w x₁ * w x₂ * w x₃ :=
    fun _ _ _ _ ↦ by dsimp only [R4]; rw [Fin.prod_univ_four]; rfl
  have hw5 : ∀ x₀ x₁ x₂ x₃ x₄ : Fin 2,
      R5 ![x₀, x₁, x₂, x₃, x₄] = w x₀ * w x₁ * w x₂ * w x₃ * w x₄ :=
    fun _ _ _ _ _ ↦ by dsimp only [R5]; rw [Fin.prod_univ_five]; rfl
  have hamp : ∀ c : Fin 6 → Fin 2,
      sixPointCovariantAmplitude R3 R4 R5 R6 Δ c =
        29823601 * (∏ j : Fin 6, w (c j)) + if c = a then 7 else 0 := fun c ↦ by
    let P : ℚ := ∏ j : Fin 6, w (c j)
    rw [sixPointCovariantAmplitude_def]
    trans R6 c + algebraMap ℚ ℚ (720⁻¹) * ∑ σ : Equiv.Perm (Fin 6), 29823600 * P
    · congr 2; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hP : w (c (σ 0)) * w (c (σ 1)) * w (c (σ 2)) * w (c (σ 3)) *
          w (c (σ 4)) * w (c (σ 5)) = P := by
        dsimp only [P]; rw [← Equiv.prod_comp σ (fun j ↦ w (c j)), Fin.prod_univ_six]
      dsimp only [Δ]
      simp only [hw3, hw4, hw5, Finset.card_image_of_injective _ σ.injective,
        show ({4, 5} : Finset (Fin 6)).card = 2 by decide,
        show ({0, 1, 2} : Finset (Fin 6)).card = 3 by decide,
        show ({0, 1} : Finset (Fin 6)).card = 2 by decide,
        show ({0, 1, 2, 3} : Finset (Fin 6)).card = 4 by decide,
        show ({2, 3} : Finset (Fin 6)).card = 2 by decide]
      have t1 : (∑ b₁, ∑ b₂, (w (c (σ 0)) * w (c (σ 1)) * w (c (σ 2)) * w (c (σ 3)) * w b₁) *
          ((2 : ℕ) * M b₁ b₂) * (w b₂ * w (c (σ 4)) * w (c (σ 5)))) = P * 2 * 29 := by
        rw [← hwdot, ← hP, mul_sum2]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring
      have t2 : (∑ b₁, ∑ b₂, (w (c (σ 0)) * w (c (σ 1)) * w (c (σ 2)) * w b₁) *
          ((3 : ℕ) * M b₁ b₂) * (w b₂ * w (c (σ 3)) * w (c (σ 4)) * w (c (σ 5)))) =
          P * 3 * 29 := by
        rw [← hwdot, ← hP, mul_sum2]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring
      have t3 : (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, (w (c (σ 0)) * w (c (σ 1)) * w b₁) *
          ((2 : ℕ) * M b₁ b₂) * (w (c (σ 2)) * w (c (σ 3)) * w b₂ * w b₃) *
          ((2 : ℕ) * M b₃ b₄) * (w b₄ * w (c (σ 4)) * w (c (σ 5)))) = P * 4 * (29 * 29) := by
        rw [← hwdot, ← sum_pair_mul_pair, ← hP, mul_sum4]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring
      have t4 : (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, (w (c (σ 0)) * w (c (σ 1)) * w (c (σ 2)) * w b₁) *
          ((4 : ℕ) * M b₁ b₂) * (w b₂ * w b₃ * w (c (σ 3))) * ((2 : ℕ) * M b₃ b₄) *
          (w b₄ * w (c (σ 4)) * w (c (σ 5)))) = P * 8 * (29 * 29) := by
        rw [← hwdot, ← sum_pair_mul_pair, ← hP, mul_sum4]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring
      have t5 : (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, (w (c (σ 0)) * w (c (σ 1)) * w b₁) *
          ((2 : ℕ) * M b₁ b₂) * (w b₂ * w b₃ * w b₄) * ((2 : ℕ) * M b₃ b₅) *
          (w b₅ * w (c (σ 2)) * w (c (σ 3))) * ((2 : ℕ) * M b₄ b₆) *
          (w b₆ * w (c (σ 4)) * w (c (σ 5)))) = P * 8 * (29 * 29 * 29) := by
        rw [← hwdot, ← sum_triple_star, ← hP, mul_sum6]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring
      have t6 : (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, (w (c (σ 0)) * w (c (σ 1)) * w b₁) *
          ((2 : ℕ) * M b₁ b₂) * (w b₂ * w b₃ * w (c (σ 2))) * ((3 : ℕ) * M b₃ b₄) *
          (w b₄ * w b₅ * w (c (σ 3))) * ((2 : ℕ) * M b₅ b₆) *
          (w b₆ * w (c (σ 4)) * w (c (σ 5)))) = P * 12 * (29 * 29 * 29) := by
        rw [← hwdot, ← sum_triple_seq, ← hP, mul_sum6]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring
      rw [t1, t2, t3, t4, t5, t6]; ring
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        show (Nat.factorial 6 : ℕ) = 720 by decide, nsmul_eq_mul, ← mul_assoc]
      dsimp only [R6, P]; norm_num; ring
  have hwa : (∏ j : Fin 6, w (a j)) = 8 := by rw [Fin.prod_univ_six]; simp [a, w]; norm_num
  have hneR : R6 a ≠ R6 (fun _ ↦ 0) := by
    have hne : (fun _ : Fin 6 ↦ (0 : Fin 2)) ≠ a := fun h ↦ by simpa [a] using congrFun h 1
    dsimp only [R6]; simp [hwa, w, hne]; norm_num
  have hneΔ : Δ {0, 1} 0 1 ≠ Δ {0, 1, 2} 0 1 := by simp [Δ, M]
  have hbase : sixPointCovariantAmplitude R3 R4 R5 R6 Δ a = 238588815 := by
    rw [hamp a, hwa]; simp; norm_num
  have hgl : sixPointCovariantAmplitude (glTransformTensor J R3) (glTransformTensor J R4)
      (glTransformTensor J R5) (glTransformTensor J R6) (glTransformProp J Δ) a =
      412281460413 := by
    rw [sixPointCovariantAmplitude_gl_covariant]; simp_rw [hamp, mul_add, Finset.sum_add_distrib]
    have hbonus : (∑ c : Fin 6 → Fin 2, (∏ j : Fin 6, J (c j) (a j)) *
        if c = a then (7 : ℚ) else 0) = 189 := by
      rw [Finset.sum_eq_single a (fun c _ h ↦ by simp [h]) (by simp)]
      simp [Fin.prod_univ_six, a, J]; norm_num
    have hmain : (∑ c : Fin 6 → Fin 2, (∏ j : Fin 6, J (c j) (a j)) *
        (29823601 * ∏ j : Fin 6, w (c j))) = 412281460224 := by
      have hfac : ∀ c : Fin 6 → Fin 2,
          (∏ j : Fin 6, J (c j) (a j)) * (29823601 * ∏ j : Fin 6, w (c j)) =
            29823601 * ∏ j : Fin 6, J (c j) (a j) * w (c j) := fun c ↦
        (mul_left_comm _ 29823601 _).trans (congrArg (29823601 * ·) Finset.prod_mul_distrib.symm)
      simp_rw [hfac, ← Finset.mul_sum, ← Fintype.prod_sum (fun j b ↦ J b (a j) * w b),
        Fin.prod_univ_six, Fin.sum_univ_two]
      simp [a, J, w]; norm_num
    rw [hmain, hbonus]; norm_num
  exact ⟨J, R3, R4, R5, R6, Δ, a, hneR, hneΔ, hbase, hgl, by norm_num⟩

end ErrataAndWitnesses

end Papers.arxiv_2510_24866
