module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin R. Putland, "Generalized Gregorian
   quadrature, including end-corrected weights for the midpoint rule", arXiv:2512.15806 (v1),
   https://arxiv.org/abs/2512.15806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15806.Derivations
public import Papers.arxiv_2512_15806.ExactnessAndError
public import PaperLib.NumericalAnalysis.Quadrature.NewtonCotesRules
public import PaperLib.NumericalAnalysis.Quadrature.Gregory

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 4.1 Validation: Reproducing Known Quadrature Rules

Formalization of §4.1 ("Validation: Reproducing known rules",
`midpoint.tex`, lines 507–716) of Putland (`arXiv:2512.15806v1`):

1. **Open Newton–Cotes canonical carrier**: `openEquidistantUnitNodes`, `openNewtonCotesRule`,
   degree-`M` exactness (`M + 1` for even `M`), uniqueness, and `1`- to `5`-point open rules.
2. **Case `α = 0` (`midpoint.tex:509–585`)**: Table 1 corrections (`m = 0..5`), Lacroix (`m = 2`)
   and `m = 3` (`O(h^5)`) rules, closed Newton–Cotes correspondence, odd-`m` failure at
   `n = m + 1`, named classical rules, and the `m = 1` composite-trapezoidal comparison.
3. **Case `α = 1` (`midpoint.tex:601–659`)**: open Newton–Cotes correspondence on
   `[-h, (n + 1) * h]`, corrections (`m = 0..4`), and `1`- to `5`-point open weights.
4. **Case `α = -1` (`midpoint.tex:662–715`)**: `m = 2` discretized corrected trapezoidal rule,
   composite-trapezoidal comparison, eq. (26), and overshoot equivalence.

Source discrepancies: None in §4.1.
-/

public section

namespace Papers.arxiv_2512_15806

open scoped Polynomial

/-! ### 1. Open Newton–Cotes Canonical Carrier on `Quadrature.UnitRule` -/

/-- Open equidistant quadrature nodes `(j + 1) / (M + 2)` on `(0, 1)` for `M + 1` points. -/
@[expose] noncomputable def openEquidistantUnitNodes (M : ℕ) : Fin (M + 1) → ℝ :=
  fun j ↦ ((j : ℝ) + 1) / ((M : ℝ) + 2)

/-- Definitional unfolding of `openEquidistantUnitNodes`. -/
theorem openEquidistantUnitNodes_def (M : ℕ) :
    openEquidistantUnitNodes M = fun j : Fin (M + 1) ↦ ((j : ℝ) + 1) / ((M : ℝ) + 2) := rfl

@[simp]
theorem openEquidistantUnitNodes_apply (M : ℕ) (j : Fin (M + 1)) :
    openEquidistantUnitNodes M j = ((j : ℝ) + 1) / ((M : ℝ) + 2) := rfl

/-- The open equidistant nodes on `[0, 1]` are strictly increasing. -/
theorem strictMono_openEquidistantUnitNodes (M : ℕ) : StrictMono (openEquidistantUnitNodes M) :=
  fun _ _ hij ↦ div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) (by positivity)

/-- For every `M : ℕ`, the open equidistant unit nodes are pairwise distinct. -/
theorem injective_openEquidistantUnitNodes (M : ℕ) :
    Function.Injective (openEquidistantUnitNodes M) :=
  (strictMono_openEquidistantUnitNodes M).injective

/-- Every open equidistant unit node lies in `[0, 1]`. -/
theorem openEquidistantUnitNodes_mem_Icc (M : ℕ) (j : Fin (M + 1)) :
    openEquidistantUnitNodes M j ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [Set.mem_Icc, openEquidistantUnitNodes_apply]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (by omega : j.1 + 1 ≤ M + 2)

/-- Reflection symmetry of `openEquidistantUnitNodes`: `x_{M - j} = 1 - x_j`. -/
theorem openEquidistantUnitNodes_rev (M : ℕ) (j : Fin (M + 1)) :
    openEquidistantUnitNodes M j.rev = 1 - openEquidistantUnitNodes M j := by
  have hrev : j.rev.1 = M - j.1 := by simp [Fin.val_rev]
  have hjM : j.1 ≤ M := Nat.lt_succ_iff.mp j.isLt
  have hden : ((M : ℝ) + 2) ≠ 0 := by positivity
  simp only [openEquidistantUnitNodes_apply, hrev, Nat.cast_sub hjM]
  field_simp [hden]; ring

/-- The `(M + 1)`-point open Newton–Cotes unit quadrature rule on `openEquidistantUnitNodes M`. -/
@[expose] noncomputable def openNewtonCotesRule (M : ℕ) : Quadrature.UnitRule (M + 1) :=
  Quadrature.interpolatoryUnitRule (openEquidistantUnitNodes M)

/-- Definitional unfolding of `openNewtonCotesRule`. -/
theorem openNewtonCotesRule_def (M : ℕ) :
    openNewtonCotesRule M = Quadrature.interpolatoryUnitRule (openEquidistantUnitNodes M) := rfl

@[simp]
theorem openNewtonCotesRule_nodes (M : ℕ) :
    (openNewtonCotesRule M).nodes = openEquidistantUnitNodes M := rfl

@[simp]
theorem openNewtonCotesRule_weights (M : ℕ) (j : Fin (M + 1)) :
    (openNewtonCotesRule M).weights j =
      ∫ t in (0 : ℝ)..1,
        (Lagrange.basis Finset.univ (openEquidistantUnitNodes M) j).eval t := rfl

/-- Every open Newton–Cotes rule has all its nodes in `[0, 1]`. -/
theorem isInUnitInterval_openNewtonCotesRule (M : ℕ) :
    (openNewtonCotesRule M).IsInUnitInterval :=
  openEquidistantUnitNodes_mem_Icc M

/-- The `(M + 1)`-point open Newton–Cotes rule is exact of degree `M`. -/
theorem isExactOfDegree_openNewtonCotesRule (M : ℕ) :
    (openNewtonCotesRule M).IsExactOfDegree M :=
  Quadrature.isExactOfDegree_interpolatoryUnitRule (injective_openEquidistantUnitNodes M)

/-- Uniqueness of the open Newton–Cotes weights among degree-`M` exact rules on
`openEquidistantUnitNodes M`. -/
theorem eq_openNewtonCotesRule_of_isExactOfDegree {M : ℕ} {Q : Quadrature.UnitRule (M + 1)}
    (hnodes : Q.nodes = openEquidistantUnitNodes M) (hQ : Q.IsExactOfDegree M) :
    Q = openNewtonCotesRule M :=
  (Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
    (hnodes ▸ injective_openEquidistantUnitNodes M) hQ).trans
    (by rw [openNewtonCotesRule_def, hnodes])

/-- Weight reflection symmetry for `openNewtonCotesRule`: `w_{M - j} = w_j`. -/
theorem openNewtonCotesRule_weights_rev (M : ℕ) (j : Fin (M + 1)) :
    (openNewtonCotesRule M).weights j.rev = (openNewtonCotesRule M).weights j := by
  let Qrev : Quadrature.UnitRule (M + 1) :=
    ⟨openEquidistantUnitNodes M, fun i ↦ (openNewtonCotesRule M).weights i.rev⟩
  have hQ_exact : Qrev.IsExactOfDegree M := by
    intro p hp
    let q : ℝ[X] := p.comp (1 - Polynomial.X)
    have hq_deg : q.natDegree ≤ M :=
      Polynomial.natDegree_comp_le.trans
        ((Nat.mul_le_mul_left _ ((Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) Polynomial.natDegree_X_le))).trans (by simpa using hp))
    have hsum : Qrev.eval (fun t ↦ p.eval t) =
        (openNewtonCotesRule M).eval (fun t ↦ q.eval t) := by
      rw [Quadrature.UnitRule.eval_apply, ← Equiv.sum_comp Fin.revPerm,
        Quadrature.UnitRule.eval_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Qrev, openNewtonCotesRule_nodes, Fin.revPerm_apply, Fin.rev_rev,
        openEquidistantUnitNodes_rev, q, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, smul_eq_mul]
    have hint : ∫ t in (0 : ℝ)..1, q.eval t = ∫ t in (0 : ℝ)..1, p.eval t := by
      simpa [q, Polynomial.eval_comp] using
        intervalIntegral.integral_comp_sub_left (fun t ↦ p.eval t) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [hsum, isExactOfDegree_openNewtonCotesRule M q hq_deg, hint]
  exact congrArg (fun Q : Quadrature.UnitRule (M + 1) ↦ Q.weights j)
    (eq_openNewtonCotesRule_of_isExactOfDegree rfl hQ_exact)

private theorem interpolatoryUnitRule_eq_of_exact {M : ℕ}
    {nodes vecNodes vecWeights : Fin (M + 1) → ℝ} (hinj : Function.Injective nodes)
    (hnodes : nodes = vecNodes)
    (hex : ∀ k ≤ M, ∑ j : Fin (M + 1), vecWeights j * (vecNodes j) ^ k = ((k : ℝ) + 1)⁻¹) :
    Quadrature.interpolatoryUnitRule nodes = ⟨vecNodes, vecWeights⟩ := by
  let T : Quadrature.UnitRule (M + 1) := ⟨nodes, vecWeights⟩
  have hT : T.IsExactOfDegree M := Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
    simpa [T, hnodes, Quadrature.UnitRule.eval_apply, smul_eq_mul] using hex k hk
  exact (Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree hinj hT).symm.trans
    (Quadrature.UnitRule.ext hnodes rfl)

/-- Explicit `1`-point open Newton–Cotes (midpoint) rule on `[0, 1]`: node `1/2`, weight `1`. -/
theorem openNewtonCotesRule_zero : openNewtonCotesRule 0 = ⟨![(1 / 2 : ℝ)], ![(1 : ℝ)]⟩ :=
  interpolatoryUnitRule_eq_of_exact (injective_openEquidistantUnitNodes 0)
    (by ext j; fin_cases j; simp [openEquidistantUnitNodes_apply])
    fun k hk ↦ by obtain rfl : k = 0 := (by omega); simp

/-- Explicit `2`-point open Newton–Cotes rule on `[0, 1]`: weights `![1/2, 1/2]`. -/
theorem openNewtonCotesRule_one :
    openNewtonCotesRule 1 = ⟨![(1 / 3 : ℝ), 2 / 3], ![(1 / 2 : ℝ), 1 / 2]⟩ :=
  interpolatoryUnitRule_eq_of_exact (injective_openEquidistantUnitNodes 1)
    (by ext j; fin_cases j <;> simp [openEquidistantUnitNodes_apply] <;> norm_num) fun k hk ↦ by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        simp [Fin.sum_univ_two] <;> norm_num

/-- Explicit `3`-point open Newton–Cotes rule on `[0, 1]`: weights `![2/3, -1/3, 2/3]`. -/
theorem openNewtonCotesRule_two :
    openNewtonCotesRule 2 = ⟨![(1 / 4 : ℝ), 1 / 2, 3 / 4], ![(2 / 3 : ℝ), -1 / 3, 2 / 3]⟩ :=
  interpolatoryUnitRule_eq_of_exact (injective_openEquidistantUnitNodes 2)
    (by ext j; fin_cases j <;> simp [openEquidistantUnitNodes_apply] <;> norm_num) fun k hk ↦ by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
        simp [Fin.sum_univ_three] <;> norm_num

/-- Explicit `4`-point open Newton–Cotes rule on `[0, 1]`: `![11/24, 1/24, 1/24, 11/24]`. -/
theorem openNewtonCotesRule_three : openNewtonCotesRule 3 =
    ⟨![(1 / 5 : ℝ), 2 / 5, 3 / 5, 4 / 5], ![(11 / 24 : ℝ), 1 / 24, 1 / 24, 11 / 24]⟩ :=
  interpolatoryUnitRule_eq_of_exact (injective_openEquidistantUnitNodes 3)
    (by ext j; fin_cases j <;> simp [openEquidistantUnitNodes_apply] <;> norm_num) fun k hk ↦ by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp [Fin.sum_univ_four] <;> norm_num

/-- Explicit `5`-point open Newton–Cotes rule on `[0, 1]`: `![11/20, -7/10, 13/10, -7/10, 11/20]`.
-/
theorem openNewtonCotesRule_four : openNewtonCotesRule 4 =
    ⟨![(1 / 6 : ℝ), 1 / 3, 1 / 2, 2 / 3, 5 / 6],
      ![(11 / 20 : ℝ), -7 / 10, 13 / 10, -7 / 10, 11 / 20]⟩ :=
  interpolatoryUnitRule_eq_of_exact (injective_openEquidistantUnitNodes 4)
    (by ext j; fin_cases j <;> simp [openEquidistantUnitNodes_apply] <;> norm_num) fun k hk ↦ by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [Fin.sum_univ_five] <;> norm_num

/-! ### 2. Case `α = 0`: Closed Newton–Cotes, Lacroix, and Corrected Trapezoidal -/

private theorem diffCoeffRat_zero_eq (k : ℕ) :
    diffCoeffRat 0 k = -Quadrature.gregoryCoeff (k + 1) := by
  have h := (diffCoeff_ratCast 0 k).symm.trans (by
    simpa using diffCoeff_zero_eq_neg_gregoryCoeff k)
  exact_mod_cast h

private theorem choose_vals_le_five :
    Nat.choose 4 2 = 6 ∧ Nat.choose 5 2 = 10 ∧ Nat.choose 5 3 = 10 := by decide

private theorem endCorrection_ratCast_of_fin {α : ℚ} {m : ℕ} {v : Fin (m + 1) → ℚ}
    (hv : (fun i : Fin (m + 1) ↦ endCorrectionRat α m i.1) = v) (i : Fin (m + 1)) :
    endCorrection (α : ℝ) m i.1 = (v i : ℝ) := by
  rw [endCorrection_ratCast, congrFun hv i]

private theorem gregorianWeight_eq_of_rat {αr : ℝ} {αq : ℚ} (hα : αr = (αq : ℝ))
    {n m j : ℕ} (hjn : j ≤ n) {c : Fin (m + 1) → ℚ}
    (hc : (fun i : Fin (m + 1) ↦ endCorrectionRat αq m i.1) = c) :
    gregorianWeight αr αr n m j =
      1 + (if h1 : j ≤ m then (c ⟨j, Nat.lt_succ_of_le h1⟩ : ℝ) else 0) +
        (if h2 : n - j ≤ m then (c ⟨n - j, Nat.lt_succ_of_le h2⟩ : ℝ) else 0) := by
  subst hα
  have h01 : (0 : ℤ) ≤ j ∧ (j : ℤ) ≤ n := ⟨Int.natCast_nonneg j, Int.ofNat_le.mpr hjn⟩
  simp only [gregorianWeight_def, genQuadWeight_def, Int.toNat_natCast,
    ite_eq_left_iff.mpr (fun h ↦ absurd h01 h), show ((n : ℤ) - j).toNat = n - j by omega]
  have hL : (if (0 : ℤ) ≤ j ∧ (j : ℤ) ≤ m then endCorrection (αq : ℝ) m j else 0) =
      if h1 : j ≤ m then (c ⟨j, Nat.lt_succ_of_le h1⟩ : ℝ) else 0 := by
    by_cases hj : j ≤ m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Int.natCast_nonneg j, Int.ofNat_le.mpr hj⟩ h),
        dite_eq_left hj]
      exact endCorrection_ratCast_of_fin hc ⟨j, Nat.lt_succ_of_le hj⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Int.ofNat_le.mp h.2) hj), dite_eq_right hj]
  have hR : (if (0 : ℤ) ≤ (n : ℤ) - j ∧ (n : ℤ) - j ≤ m
        then endCorrection (αq : ℝ) m (n - j) else 0) =
      if h2 : n - j ≤ m then (c ⟨n - j, Nat.lt_succ_of_le h2⟩ : ℝ) else 0 := by
    by_cases hnj : n - j ≤ m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h), dite_eq_left hnj]
      exact endCorrection_ratCast_of_fin hc ⟨n - j, Nat.lt_succ_of_le hnj⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : n - j ≤ m) hnj), dite_eq_right hnj]
  rw [hL, hR]

private theorem gregorianWeight_left_eq_of_rat {αr : ℝ} {αq : ℚ} (hα : αr = (αq : ℝ))
    {n m : ℕ} {j : Fin (m + 1)} (hn : 2 * m + 1 ≤ n) {c : Fin (m + 1) → ℚ}
    (hc : (fun i : Fin (m + 1) ↦ endCorrectionRat αq m i.1) = c) :
    gregorianWeight αr αr n m j.1 = 1 + (c j : ℝ) := by
  have hj1 : j.1 ≤ m := Nat.lt_succ_iff.mp j.isLt
  have hj2 : ¬(n - j.1 ≤ m) := by omega
  rw [gregorianWeight_eq_of_rat hα (by omega) hc, dite_eq_left hj1, dite_eq_right hj2, add_zero]

private theorem gregorianQuad_eq_sum_fin (α : ℝ) {n m : ℕ} (hm : m ≤ n) (s : ℝ) (g : ℝ → ℝ) :
    gregorianQuad α α n m s g =
      s * ∑ j : Fin (n + 1), gregorianWeight α α n m j.1 * g ((j.1 : ℝ) * s) := by
  rw [gregorianQuad_eq_sum_gregorianWeight, min_eq_left (by omega : 0 ≤ (n : ℤ) - m),
    max_eq_left (by omega : (m : ℤ) ≤ n)]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ gregorianWeight α α n m j * g ((j : ℝ) * s)),
    show Finset.Icc (0 : ℤ) n = (Finset.range (n + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun h ↦ ⟨j.toNat, by omega, by omega⟩, fun ⟨k, hk, hkj⟩ ↦ by omega⟩,
    Finset.sum_map]
  simp

/-- Exact rational corrections `c_i(0, 0) = -1/2` (Fornberg Table 1, `m = 0`). -/
theorem endCorrectionRat_zero_zero :
    (fun i : Fin 1 ↦ endCorrectionRat 0 0 i.1) = ![(-1 / 2 : ℚ)] := by
  ext i; fin_cases i; simp [endCorrectionRat_def, diffCoeffRat_zero_eq]; norm_num

/-- Exact rational corrections `c_i(0, 1) = (-7/12, 1/12)` (`midpoint.tex:563`). -/
theorem endCorrectionRat_zero_one :
    (fun i : Fin 2 ↦ endCorrectionRat 0 1 i.1) = ![(-7 / 12 : ℚ), 1 / 12] := by
  ext i; fin_cases i <;>
    simp [endCorrectionRat_def, show (Finset.Icc 0 1 : Finset ℕ) = {0, 1} by decide,
      diffCoeffRat_zero_eq]; all_goals norm_num

/-- Exact rational corrections `c_i(0, 2) = (-5/8, 1/6, -1/24)` (`midpoint.tex:518`). -/
theorem endCorrectionRat_zero_two :
    (fun i : Fin 3 ↦ endCorrectionRat 0 2 i.1) = ![(-5 / 8 : ℚ), 1 / 6, -1 / 24] := by
  ext i; fin_cases i <;>
    simp [endCorrectionRat_def, show (Finset.Icc 0 2 : Finset ℕ) = {0, 1, 2} by decide,
      show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, diffCoeffRat_zero_eq]
  all_goals norm_num

/-- Exact rational corrections `c_i(0, 3)` (Fornberg Table 1, `m = 3`). -/
theorem endCorrectionRat_zero_three :
    (fun i : Fin 4 ↦ endCorrectionRat 0 3 i.1) =
      ![(-469 / 720 : ℚ), 59 / 240, -29 / 240, 19 / 720] := by
  ext i; fin_cases i <;>
    simp [endCorrectionRat_def, show (Finset.Icc 0 3 : Finset ℕ) = {0, 1, 2, 3} by decide,
      show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide,
      show (Finset.Icc 2 3 : Finset ℕ) = {2, 3} by decide, diffCoeffRat_zero_eq]
  all_goals norm_num

/-- Exact rational corrections `c_i(0, 4)` (Fornberg Table 1, `m = 4`). -/
theorem endCorrectionRat_zero_four :
    (fun i : Fin 5 ↦ endCorrectionRat 0 4 i.1) =
      ![(-193 / 288 : ℚ), 77 / 240, -7 / 30, 73 / 720, -3 / 160] := by
  ext i; fin_cases i <;>
    simp [endCorrectionRat_def, show (Finset.Icc 0 4 : Finset ℕ) = {0, 1, 2, 3, 4} by decide,
      show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide,
      show (Finset.Icc 2 4 : Finset ℕ) = {2, 3, 4} by decide,
      show (Finset.Icc 3 4 : Finset ℕ) = {3, 4} by decide, diffCoeffRat_zero_eq,
      choose_vals_le_five.1]; all_goals norm_num

/-- Exact rational corrections `c_i(0, 5)` (Fornberg Table 1 / spreadsheet `m = 5`). -/
theorem endCorrectionRat_zero_five :
    (fun i : Fin 6 ↦ endCorrectionRat 0 5 i.1) =
      ![(-41393 / 60480 : ℚ), 23719 / 60480, -11371 / 30240, 7381 / 30240, -5449 / 60480,
        863 / 60480] := by
  ext i; fin_cases i <;>
    simp [endCorrectionRat_def, show (Finset.Icc 0 5 : Finset ℕ) = {0, 1, 2, 3, 4, 5} by decide,
      show (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} by decide,
      show (Finset.Icc 2 5 : Finset ℕ) = {2, 3, 4, 5} by decide,
      show (Finset.Icc 3 5 : Finset ℕ) = {3, 4, 5} by decide,
      show (Finset.Icc 4 5 : Finset ℕ) = {4, 5} by decide, diffCoeffRat_zero_eq,
      choose_vals_le_five.1, choose_vals_le_five.2.1, choose_vals_le_five.2.2]
  all_goals norm_num

/-- Non-overlapping left weights `(3/8, 7/6, 23/24)` for the `m = 2` Lacroix rule (`n ≥ 5`,
`midpoint.tex:520-524`). -/
theorem gregorianWeight_zero_lacroix_left {n : ℕ} (hn : 5 ≤ n) :
    (fun j : Fin 3 ↦ gregorianWeight 0 0 n 2 j.1) = ![(3 / 8 : ℝ), 7 / 6, 23 / 24] := by
  ext j; rw [gregorianWeight_left_eq_of_rat (by norm_num) hn endCorrectionRat_zero_two]
  fin_cases j <;> norm_num

/-- Interior weights of the `m = 2` Lacroix rule are `1` for `3 ≤ j ≤ n - 3` (`n ≥ 5`). -/
theorem gregorianWeight_zero_lacroix_interior {n j : ℕ} (hj1 : 3 ≤ j) (hj2 : j + 3 ≤ n) :
    gregorianWeight 0 0 n 2 j = 1 := by
  rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_zero_two,
    dite_eq_right (by omega), dite_eq_right (by omega)]
  ring

/-- The `m = 2` Lacroix rule (`α = β = 0`, `m = 2`) is exact for polynomials of degree `≤ 3`,
matching the degree of exactness of Simpson's rules (`midpoint.tex:522-524`). -/
theorem gregorianQuad_zero_lacroix_cubic (n : ℕ) (h : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    gregorianQuad 0 0 n 2 h (fun t ↦ p.eval t) =
      ∫ t in (0 : ℝ)..((n : ℝ) * h), p.eval t := by
  simpa using gregorianQuad_symm_even_poly_exact 0 n ⟨1, rfl⟩ h hp

/-- Non-overlapping left weights for `α = 0, m = 3` (`n ≥ 7`, `midpoint.tex:524-528`). -/
theorem gregorianWeight_zero_three_left {n : ℕ} (hn : 7 ≤ n) :
    (fun j : Fin 4 ↦ gregorianWeight 0 0 n 3 j.1) =
      ![(251 / 720 : ℝ), 299 / 240, 211 / 240, 739 / 720] := by
  ext j; rw [gregorianWeight_left_eq_of_rat (by norm_num) hn endCorrectionRat_zero_three]
  fin_cases j <;> norm_num

/-- Uniform composite `O(h^5)` error bound for `α = β = 0, m = 3` when refining `h → 0+` with
`n(h) * h ≤ L` (`midpoint.tex:525-528`). -/
theorem gregorianQuad_zero_three_isBigO_within {f : ℝ → ℝ} (L : ℝ) (hf : ContDiff ℝ 5 f)
    (n : ℝ → ℕ) (hn : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 ≤ n h ∧ (n h : ℝ) * h ≤ L) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun h ↦ (∫ t in (0 : ℝ)..((n h : ℝ) * h), f t) - gregorianQuad 0 0 (n h) 3 h f)
      (fun h ↦ h ^ 5) := by
  simpa using integral_sub_gregorianQuad_isBigO_within 0 0 3 L hf n hn

private theorem gregorianQuad_closed_eq_closedNewtonCotes_of_exact {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ n)
    (h_exact : ∀ p : ℝ[X], p.natDegree ≤ n →
      gregorianQuad 0 0 n m 1 (fun t ↦ p.eval t) = ∫ t in (0 : ℝ)..(n : ℝ), p.eval t)
    (a b : ℝ) (f : ℝ → ℝ) :
    gregorianQuad 0 0 n m ((b - a) / (n : ℝ)) (fun t ↦ f (a + t)) =
      (Quadrature.closedNewtonCotesRule n).evalInterval a (b - a) f := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Q : Quadrature.UnitRule (n + 1) :=
    ⟨Quadrature.equidistantUnitNodes n, fun j ↦ gregorianWeight 0 0 n m j.1 / (n : ℝ)⟩
  have hQ_exact : Q.IsExactOfDegree n := by
    intro p hp
    let q : ℝ[X] := p.comp (Polynomial.C ((n : ℝ)⁻¹) * Polynomial.X)
    have hq_deg : q.natDegree ≤ n := Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)).trans (by simpa))
    have hq_sum : Q.eval (fun t ↦ p.eval t) =
        (n : ℝ)⁻¹ * gregorianQuad 0 0 n m 1 (fun t ↦ q.eval t) := by
      rw [Quadrature.UnitRule.eval_apply, gregorianQuad_eq_sum_fin 0 hm, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Q, Quadrature.equidistantUnitNodes_apply, show n ≠ 0 by omega, q,
        Polynomial.eval_comp, div_eq_inv_mul]; ring
    have hq_int : ∫ t in (0 : ℝ)..(n : ℝ), q.eval t = (n : ℝ) * ∫ u in (0 : ℝ)..1, p.eval u := by
      have hc := intervalIntegral.integral_comp_mul_left (fun u ↦ p.eval u) (inv_ne_zero hn0)
        (a := (0 : ℝ)) (b := (n : ℝ))
      simp only [mul_zero, smul_eq_mul, inv_inv, inv_mul_cancel₀ hn0] at hc
      simpa [q, Polynomial.eval_comp] using hc
    rw [hq_sum, h_exact q hq_deg, hq_int, inv_mul_cancel_left₀ hn0]
  have hQ_eq : Q = Quadrature.closedNewtonCotesRule n :=
    Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
      (Quadrature.injective_equidistantUnitNodes n) hQ_exact
  rw [← hQ_eq, Quadrature.UnitRule.evalInterval_apply, gregorianQuad_eq_sum_fin 0 hm,
    smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Q, Quadrature.equidistantUnitNodes_apply, show n ≠ 0 by omega, ↓reduceIte,
    smul_eq_mul, show a + (b - a) * ((j.1 : ℝ) / (n : ℝ)) = a + (j.1 : ℝ) * ((b - a) / (n : ℝ))
      by ring]
  field_simp [hn0]

/-- **General Closed Newton–Cotes Correspondence (Hamming / Putland, `midpoint.tex:530–539,
574–584`)**: for every `m ≥ 1`, `gregorianQuad 0 0 m m` coincides with the `(m + 1)`-point closed
Newton–Cotes rule. -/
theorem gregorianQuad_closed_eq_closedNewtonCotes {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) (f : ℝ → ℝ) :
    gregorianQuad 0 0 m m ((b - a) / (m : ℝ)) (fun t ↦ f (a + t)) =
      (Quadrature.closedNewtonCotesRule m).evalInterval a (b - a) f :=
  gregorianQuad_closed_eq_closedNewtonCotes_of_exact hm le_rfl
    (fun _ hp ↦ by simpa using gregorianQuad_poly_exact 0 0 m m 1 hp) a b f

/-- **Even-`m` double-generation of closed Newton–Cotes (`midpoint.tex:540–548, 574–584`)**:
for even `m`, applying `m + 1` corrections to `m + 2` unit weights (`n = m + 1`) yields the
`(m + 2)`-point closed Newton–Cotes rule. -/
theorem gregorianQuad_closed_even_succ_eq_closedNewtonCotes {m : ℕ} (hm : Even m) (a b : ℝ)
    (f : ℝ → ℝ) :
    gregorianQuad 0 0 (m + 1) m ((b - a) / ((m + 1 : ℕ) : ℝ)) (fun t ↦ f (a + t)) =
      (Quadrature.closedNewtonCotesRule (m + 1)).evalInterval a (b - a) f :=
  gregorianQuad_closed_eq_closedNewtonCotes_of_exact (by omega) (Nat.le_succ m)
    (fun _ hp ↦ by simpa using gregorianQuad_symm_even_poly_exact 0 (m + 1) hm 1 hp) a b f

/-- For even `M ≥ 2`, the `(M + 1)`-point closed Newton–Cotes rule is exact of degree `M + 1`. -/
theorem isExactOfDegree_closedNewtonCotesRule_even {M : ℕ} (hM : Even M) (hM2 : 2 ≤ M) :
    (Quadrature.closedNewtonCotesRule M).IsExactOfDegree (M + 1) := by
  intro p hp
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have heq := gregorianQuad_closed_eq_closedNewtonCotes (by omega : 1 ≤ M) 0 1 (fun t ↦ p.eval t)
  simp only [sub_zero, zero_add, Quadrature.UnitRule.evalInterval_eq_smul_eval, one_smul,
    one_mul] at heq
  rw [← heq, one_div]
  simpa [mul_inv_cancel₀ hM0] using gregorianQuad_symm_even_poly_exact 0 M hM (M : ℝ)⁻¹ hp

private theorem gregorianQuad_succ_sub (α : ℝ) (n m : ℕ) (f : ℝ → ℝ) :
    gregorianQuad α α n (m + 1) 1 f - gregorianQuad α α n m 1 f =
      diffCoeff α (m + 1) *
        ((fwdDiff (1 : ℝ))^[m + 1] f 0 + (fwdDiff (1 : ℝ))^[m + 1] (fun u ↦ f ((n : ℝ) - u)) 0) :=
  by
  have hrev (k : ℕ) :
      ∑ i ∈ Finset.range (k + 1), endCorrection α k i * f (((n : ℝ) - (i : ℝ)) * 1) =
        ∑ i ∈ Finset.range (k + 1),
          diffCoeff α i * (fwdDiff (1 : ℝ))^[i] (fun u ↦ f ((n : ℝ) - u)) 0 := by
    simpa [mul_one] using
      sum_endCorrection_eq_sum_diffCoeff_fwdDiff α k 1 (fun u ↦ f ((n : ℝ) - u))
  simp only [gregorianQuad_def, genQuad_def, one_mul]
  rw [sum_endCorrection_eq_sum_diffCoeff_fwdDiff α (m + 1) 1 f,
    sum_endCorrection_eq_sum_diffCoeff_fwdDiff α m 1 f, hrev (m + 1), hrev m]
  simp only [Finset.sum_range_succ]; ring

private theorem fwdDiff_iter_pow_sub_even {m : ℕ} (hm : Odd m) (N : ℝ) :
    (fwdDiff (1 : ℝ))^[m + 1] (fun u ↦ (N - u) ^ (m + 1)) 0 = ((m + 1).factorial : ℝ) := by
  let p : ℝ[X] := (Polynomial.C N - Polynomial.X) ^ (m + 1)
  have hp_eq : (fun u : ℝ ↦ (N - u) ^ (m + 1)) = fun u ↦ p.eval u := by ext u; simp [p]
  have hlin_deg : (Polynomial.C N - Polynomial.X).natDegree = 1 := by
    rw [sub_eq_add_neg, add_comm]; simp
  have hlin_lc : (Polynomial.C N - Polynomial.X).leadingCoeff = -1 := by
    rw [← Polynomial.coeff_natDegree, hlin_deg]; simp
  have hp_deg : p.natDegree = m + 1 := by simp [p, Polynomial.natDegree_pow, hlin_deg]
  have hp_lc : p.leadingCoeff = 1 := by
    obtain ⟨r, rfl⟩ := hm
    rw [show p = (Polynomial.C N - Polynomial.X) ^ (2 * r + 1 + 1) from rfl,
      Polynomial.leadingCoeff_pow, hlin_lc, show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
      Even.neg_one_pow ⟨r + 1, two_mul (r + 1)⟩]
  have hfd := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial p) 0
  rw [hp_deg, hp_lc, one_smul] at hfd; simpa [hp_eq] using hfd

/-- **General odd-`m` failure on `m + 2` nodes (`midpoint.tex:549–556`)**: for every odd `m`,
`gregorianQuad 0 0 (m + 1) m h` fails exactness on `t ^ (m + 1)` whenever `h ≠ 0`. -/
theorem gregorianQuad_closed_odd_not_exact_succ {m : ℕ} (hm : Odd m) {h : ℝ} (hh : h ≠ 0) :
    gregorianQuad 0 0 (m + 1) m h (fun t ↦ t ^ (m + 1)) ≠
      ∫ t in (0 : ℝ)..(((m + 1 : ℕ) : ℝ) * h), t ^ (m + 1) := by
  have hscale : gregorianQuad 0 0 (m + 1) m h (fun t ↦ t ^ (m + 1)) =
      h ^ (m + 2) * gregorianQuad 0 0 (m + 1) m 1 (fun u ↦ u ^ (m + 1)) := by
    simp only [gregorianQuad_def, genQuad_def, mul_one,
      show ∀ t : ℝ, (t * h) ^ (m + 1) = t ^ (m + 1) * h ^ (m + 1) from fun t ↦ mul_pow t h _,
      ← Finset.sum_mul, show ∀ a b : ℝ, a * (b * h ^ (m + 1)) = (a * b) * h ^ (m + 1) from
        fun _ _ ↦ by ring]
    rw [pow_succ']; ring
  have hint_scale : ∫ t in (0 : ℝ)..(((m + 1 : ℕ) : ℝ) * h), t ^ (m + 1) =
      h ^ (m + 2) * ∫ u in (0 : ℝ)..((m + 1 : ℕ) : ℝ), u ^ (m + 1) := by
    have hc := intervalIntegral.integral_comp_mul_right (fun t : ℝ ↦ t ^ (m + 1)) hh
      (a := (0 : ℝ)) (b := ((m + 1 : ℕ) : ℝ))
    simp only [zero_mul, smul_eq_mul, mul_pow, mul_comm _ (h ^ (m + 1)),
      intervalIntegral.integral_const_mul] at hc
    rw [show ∫ t in (0 : ℝ)..(((m + 1 : ℕ) : ℝ) * h), t ^ (m + 1) =
      h * (h ^ (m + 1) * ∫ u in (0 : ℝ)..((m + 1 : ℕ) : ℝ), u ^ (m + 1)) by
      field_simp [hh] at hc ⊢; linarith, pow_succ']; ring
  have hexact1 : gregorianQuad 0 0 (m + 1) (m + 1) 1 (fun u ↦ u ^ (m + 1)) =
      ∫ u in (0 : ℝ)..((m + 1 : ℕ) : ℝ), u ^ (m + 1) := by
    simpa using gregorianQuad_poly_exact 0 0 (m + 1) (m + 1) 1
      (p := Polynomial.X ^ (m + 1)) (by simp)
  have hdiff : gregorianQuad 0 0 (m + 1) (m + 1) 1 (fun u ↦ u ^ (m + 1)) -
      gregorianQuad 0 0 (m + 1) m 1 (fun u ↦ u ^ (m + 1)) =
      diffCoeff 0 (m + 1) * (2 * (((m + 1).factorial : ℕ) : ℝ)) := by
    rw [gregorianQuad_succ_sub,
      show (fwdDiff (1 : ℝ))^[m + 1] (fun u : ℝ ↦ u ^ (m + 1)) 0 = (((m + 1).factorial : ℕ) : ℝ)
        from by simpa using congrFun (fwdDiff_iter_eq_factorial (R := ℝ) (n := m + 1)) 0,
      fwdDiff_iter_pow_sub_even hm ((m + 1 : ℕ) : ℝ)]; ring
  have hb_ne : diffCoeff 0 (m + 1) ≠ 0 := by
    rw [diffCoeff_zero_eq_neg_gregoryCoeff]
    have hpos := Quadrature.gregoryCoeff_alternating_pos_real (n := m + 2) (by omega)
    intro h0; have : (Quadrature.gregoryCoeff (m + 2) : ℝ) = 0 := by linarith
    rw [this, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hne1 : gregorianQuad 0 0 (m + 1) m 1 (fun u ↦ u ^ (m + 1)) ≠
      ∫ u in (0 : ℝ)..((m + 1 : ℕ) : ℝ), u ^ (m + 1) := by
    intro heq; rw [hexact1, heq, sub_self] at hdiff
    exact hb_ne ((mul_eq_zero.mp hdiff.symm).resolve_right (by positivity))
  rw [hscale, hint_scale]; intro heq
  exact hne1 (mul_left_cancel₀ (pow_ne_zero (m + 2) hh) heq)

/-- For every odd `m` (in particular `m = 1` and `m = 3`), `gregorianQuad 0 0 (m + 1) m h` is exact
of degree `m` while failing exactness at degree `m + 1` whenever `h ≠ 0` (`midpoint.tex:549–556`).
-/
theorem gregorianQuad_closed_odd_exact_and_not_succ {m : ℕ} (hm : Odd m) {h : ℝ} (hh : h ≠ 0) :
    (∀ p : ℝ[X], p.natDegree ≤ m →
      gregorianQuad 0 0 (m + 1) m h (fun t ↦ p.eval t) =
        ∫ t in (0 : ℝ)..(((m + 1 : ℕ) : ℝ) * h), p.eval t) ∧
      gregorianQuad 0 0 (m + 1) m h (fun t ↦ t ^ (m + 1)) ≠
        ∫ t in (0 : ℝ)..(((m + 1 : ℕ) : ℝ) * h), t ^ (m + 1) :=
  ⟨fun _ hp ↦ by simpa using gregorianQuad_poly_exact 0 0 (m + 1) m h hp,
    gregorianQuad_closed_odd_not_exact_succ hm hh⟩

/-- **General odd-`m` failure to reproduce closed Newton–Cotes at `n = m + 1`**: for every odd `m`
and `a ≠ b`, `gregorianQuad 0 0 (m + 1) m` differs from `closedNewtonCotesRule (m + 1)`. -/
theorem gregorianQuad_closed_odd_ne_closedNewtonCotes {m : ℕ} (hm : Odd m) {a b : ℝ}
    (hab : a ≠ b) :
    ∃ f : ℝ → ℝ,
      gregorianQuad 0 0 (m + 1) m ((b - a) / ((m + 1 : ℕ) : ℝ)) (fun t ↦ f (a + t)) ≠
        (Quadrature.closedNewtonCotesRule (m + 1)).evalInterval a (b - a) f := by
  let p : ℝ[X] := (Polynomial.X - Polynomial.C a) ^ (m + 1)
  refine ⟨fun x ↦ p.eval x, ?_⟩
  have hshift : (fun t ↦ p.eval (a + t)) = fun t ↦ t ^ (m + 1) := by ext t; simp [p]
  have hnc : (Quadrature.closedNewtonCotesRule (m + 1)).evalInterval a (b - a) (fun x ↦ p.eval x) =
      ∫ x in a..b, p.eval x := by
    simpa [add_sub_cancel] using
      (Quadrature.isExactOfDegree_closedNewtonCotesRule (m + 1)).evalInterval_poly a (b - a)
        (p := p) (by simp [p, Polynomial.natDegree_pow])
  have hint : ∫ x in a..b, p.eval x =
      ∫ t in (0 : ℝ)..(((m + 1 : ℕ) : ℝ) * ((b - a) / ((m + 1 : ℕ) : ℝ))), t ^ (m + 1) := by
    rw [mul_div_cancel₀ _ (by positivity)]
    simpa [p, add_sub_cancel] using (intervalIntegral.integral_comp_add_right
      (fun x ↦ p.eval x) a (a := (0 : ℝ)) (b := b - a)).symm
  rw [hshift, hnc, hint]
  exact gregorianQuad_closed_odd_not_exact_succ hm
    (div_ne_zero (sub_ne_zero.mpr hab.symm) (by positivity))

/-- Explicit `m = 1, n = 2` closed Gregorian weights: `(5/12, 14/12, 5/12)` (`midpoint.tex:552`). -/
theorem gregorianWeight_zero_two_one_table :
    (fun j : Fin 3 ↦ gregorianWeight 0 0 2 1 j.1) = ![(5 / 12 : ℝ), 14 / 12, 5 / 12] := by
  ext j
  rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_zero_one]
  fin_cases j <;> norm_num

/-- Explicit `m = 1, n = 2` non-equivalence with Simpson's 1/3 rule `(1/3, 4/3, 1/3)` on `t ↦ t^2`
(`midpoint.tex:552-553`). -/
theorem gregorianQuad_closed_odd_one_ne_simpson {a b : ℝ} (hab : a ≠ b) :
    gregorianQuad 0 0 2 1 ((b - a) / 2) (fun t ↦ (a + t) ^ 2) ≠
      (b - a) * Quadrature.simpsonAvg (fun t ↦ t ^ 2) a b := by
  have w0 : gregorianWeight 0 0 2 1 0 = 5 / 12 := congrFun gregorianWeight_zero_two_one_table 0
  have w1 : gregorianWeight 0 0 2 1 1 = 14 / 12 := congrFun gregorianWeight_zero_two_one_table 1
  have w2 : gregorianWeight 0 0 2 1 2 = 5 / 12 := congrFun gregorianWeight_zero_two_one_table 2
  have hIcc : Finset.Icc (min (0 : ℤ) (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)))
      (max ((2 : ℕ) : ℤ) ((1 : ℕ) : ℤ)) = {0, 1, 2} := by decide
  have h1 : gregorianQuad 0 0 2 1 ((b - a) / 2) (fun t ↦ (a + t) ^ 2) -
      (b - a) * Quadrature.simpsonAvg (fun t ↦ t ^ 2) a b = (b - a) ^ 3 / 48 := by
    rw [gregorianQuad_eq_sum_gregorianWeight, hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton,
      Int.cast_zero, Int.cast_one, Int.cast_ofNat, w0, w1, w2, Quadrature.simpsonAvg_def]
    ring
  intro heq; rw [heq, sub_self] at h1
  exact pow_ne_zero 3 (sub_ne_zero.mpr hab.symm) (by linarith)

/-- Explicit `m = 3, n = 4` closed Gregorian weights vs. Boole's rule (`midpoint.tex:553-554`). -/
theorem gregorianWeight_zero_four_three_table :
    (fun j : Fin 5 ↦ gregorianWeight 0 0 4 3 j.1) =
      ![(251 / 720 : ℝ), 229 / 180, 91 / 120, 229 / 180, 251 / 720] := by
  ext j
  rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_zero_three]
  fin_cases j <;> norm_num

/-- Explicit `m = 3, n = 4` non-equivalence with Boole's rule `(closedNewtonCotesRule 4)`
(`midpoint.tex:553-554`). -/
theorem gregorianQuad_closed_odd_three_ne_boole {a b : ℝ} (hab : a ≠ b) :
    gregorianQuad 0 0 4 3 ((b - a) / 4) (fun t ↦ (t - (b - a) / 2) ^ 4) ≠
      (Quadrature.closedNewtonCotesRule 4).evalInterval a (b - a)
        (fun x ↦ (x - a - (b - a) / 2) ^ 4) := by
  have h1 := gregorianQuad_closed_odd_not_exact_succ (m := 3) ⟨1, rfl⟩
    (h := (b - a) / 4) (div_ne_zero (sub_ne_zero.mpr hab.symm) (by norm_num))
  rw [show (((3 + 1 : ℕ) : ℝ) * ((b - a) / 4)) = b - a by push_cast; ring] at h1
  let p : ℝ[X] := (Polynomial.X - Polynomial.C (a + (b - a) / 2)) ^ 4
  have hboole : (Quadrature.closedNewtonCotesRule 4).evalInterval a (b - a)
      (fun x ↦ (x - a - (b - a) / 2) ^ 4) = ∫ x in a..b, (x - a - (b - a) / 2) ^ 4 := by
    simpa [p, add_sub_cancel, sub_sub] using
      (Quadrature.isExactOfDegree_closedNewtonCotesRule 4).evalInterval_poly a (b - a)
        (p := p) (by dsimp [p]; compute_degree!)
  have hint_eq : ∫ x in a..b, (x - a - (b - a) / 2) ^ 4 =
      ∫ t in (0 : ℝ)..(b - a), (t - (b - a) / 2) ^ 4 := by
    simpa [add_sub_cancel_left] using (intervalIntegral.integral_comp_add_right
      (fun x ↦ (x - a - (b - a) / 2) ^ 4) a (a := (0 : ℝ)) (b := b - a)).symm
  rw [hboole, hint_eq]; intro heq
  let q : ℝ[X] := (Polynomial.X - Polynomial.C ((b - a) / 2)) ^ 4 - Polynomial.X ^ 4
  have hq_deg : q.natDegree ≤ 3 := by
    rw [show q = -4 * Polynomial.C ((b - a) / 2) * Polynomial.X ^ 3 +
        6 * Polynomial.C ((b - a) / 2) ^ 2 * Polynomial.X ^ 2 -
        4 * Polynomial.C ((b - a) / 2) ^ 3 * Polynomial.X + Polynomial.C ((b - a) / 2) ^ 4 from by
      dsimp [q]; ring]
    compute_degree!
  have hq_ex := gregorianQuad_poly_exact 0 0 4 3 ((b - a) / 4) hq_deg
  rw [show (fun t ↦ q.eval t) = fun t ↦ (t - (b - a) / 2) ^ 4 - t ^ 4 from by ext t; simp [q],
    gregorianQuad_sub] at hq_ex
  have hlin_i : ∫ t in (0 : ℝ)..(b - a), ((t - (b - a) / 2) ^ 4 - t ^ 4) =
      (∫ t in (0 : ℝ)..(b - a), (t - (b - a) / 2) ^ 4) - ∫ t in (0 : ℝ)..(b - a), t ^ 4 :=
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t ↦ (t - (b - a) / 2) ^ 4).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 4).intervalIntegrable _ _)
  simp only [neg_zero, zero_mul, add_zero, Nat.cast_ofNat] at hq_ex
  rw [show (4 : ℝ) * ((b - a) / 4) = b - a by ring, hlin_i, heq] at hq_ex; exact h1 (by linarith)

/-- `gregorianQuad 0 0 1 0` reproduces `intervalIntegral.trapezoidalRule` (`m = 0, n = 1`). -/
theorem gregorianQuad_zero_one_zero_eq_trapezoidalRule (f : ℝ → ℝ) (a b : ℝ) :
    gregorianQuad 0 0 1 0 (b - a) (fun t ↦ f (a + t)) =
      intervalIntegral.trapezoidalRule f a b := by
  simp only [gregorianQuad_def, genQuad_def, endCorrection_zero_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
    sub_zero, intervalIntegral.trapezoidalRule_def]
  ring

/-- `gregorianQuad 0 0 1 1` reproduces `intervalIntegral.trapezoidalRule` (`m = 1, n = 1`). -/
theorem gregorianQuad_zero_one_one_eq_trapezoidalRule (f : ℝ → ℝ) (a b : ℝ) :
    gregorianQuad 0 0 1 1 (b - a) (fun t ↦ f (a + t)) =
      intervalIntegral.trapezoidalRule f a b := by
  have heq := gregorianQuad_closed_eq_closedNewtonCotes (m := 1) le_rfl a b f
  rw [Nat.cast_one, div_one] at heq
  rw [heq, Quadrature.closedNewtonCotesRule_one, Quadrature.UnitRule.evalInterval_apply,
    Fin.sum_univ_two, intervalIntegral.trapezoidalRule_def]
  simp [add_zero, mul_one, smul_eq_mul]; ring

/-- Explicit `3`-point closed Newton–Cotes (Simpson's 1/3) rule on `[0, 1]`. -/
theorem closedNewtonCotesRule_two : Quadrature.closedNewtonCotesRule 2 =
    ⟨![(0 : ℝ), 1 / 2, 1], ![(1 / 6 : ℝ), 2 / 3, 1 / 6]⟩ :=
  interpolatoryUnitRule_eq_of_exact (Quadrature.injective_equidistantUnitNodes 2)
    (by ext j; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]) fun k hk ↦ by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
        simp [Fin.sum_univ_three] <;> norm_num

/-- `gregorianQuad 0 0 2 2` reproduces Simpson's 1/3 rule `(b - a) * Quadrature.simpsonAvg f a b`
(`midpoint.tex:534`). -/
theorem gregorianQuad_zero_two_two_eq_simpsonAvg (f : ℝ → ℝ) (a b : ℝ) :
    gregorianQuad 0 0 2 2 ((b - a) / 2) (fun t ↦ f (a + t)) =
      (b - a) * Quadrature.simpsonAvg f a b := by
  have heq := gregorianQuad_closed_eq_closedNewtonCotes (m := 2) (by decide) a b f
  rw [show ((2 : ℕ) : ℝ) = 2 from rfl] at heq
  rw [heq, closedNewtonCotesRule_two, Quadrature.UnitRule.evalInterval_apply, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one, Quadrature.simpsonAvg_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_zero, add_zero,
    smul_eq_mul]
  rw [show a + (b - a) * (1 / 2) = (a + b) / 2 by ring,
    show a + (b - a) * 1 = b by ring]; ring

/-- Explicit `4`-point closed Newton–Cotes (Simpson's 3/8) rule on `[0, 1]`. -/
theorem closedNewtonCotesRule_three : Quadrature.closedNewtonCotesRule 3 =
    ⟨![(0 : ℝ), 1 / 3, 2 / 3, 1], ![(1 / 8 : ℝ), 3 / 8, 3 / 8, 1 / 8]⟩ :=
  interpolatoryUnitRule_eq_of_exact (Quadrature.injective_equidistantUnitNodes 3)
    (by ext j; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]) fun k hk ↦ by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp [Fin.sum_univ_four] <;> norm_num

private theorem closedNewtonCotesRule_three_evalInterval (f : ℝ → ℝ) (a b : ℝ) :
    (Quadrature.closedNewtonCotesRule 3).evalInterval a (b - a) f =
      (b - a) * PaperLib.Quadrature.simpsonThreeEighthsAvg f a b := by
  rw [closedNewtonCotesRule_three, Quadrature.UnitRule.evalInterval_apply, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one,
    PaperLib.Quadrature.simpsonThreeEighthsAvg_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_zero, add_zero,
    smul_eq_mul]
  rw [show a + (b - a) * (1 / 3) = (2 * a + b) / 3 by ring,
    show a + (b - a) * (2 / 3) = (a + 2 * b) / 3 by ring,
    show a + (b - a) * 1 = b by ring]; ring

/-- `gregorianQuad 0 0 3 2` reproduces Simpson's 3/8 rule (`m = 2, n = 3`, `midpoint.tex:546`). -/
theorem gregorianQuad_zero_three_two_eq_simpsonThreeEighthsAvg (f : ℝ → ℝ) (a b : ℝ) :
    gregorianQuad 0 0 3 2 ((b - a) / 3) (fun t ↦ f (a + t)) =
      (b - a) * PaperLib.Quadrature.simpsonThreeEighthsAvg f a b := by
  have heq := gregorianQuad_closed_even_succ_eq_closedNewtonCotes (m := 2) ⟨1, rfl⟩ a b f
  rw [show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num] at heq
  exact heq.trans (closedNewtonCotesRule_three_evalInterval f a b)

/-- `gregorianQuad 0 0 3 3` reproduces Simpson's 3/8 rule (`m = 3, n = 3`, `midpoint.tex:535`). -/
theorem gregorianQuad_zero_three_three_eq_simpsonThreeEighthsAvg (f : ℝ → ℝ) (a b : ℝ) :
    gregorianQuad 0 0 3 3 ((b - a) / 3) (fun t ↦ f (a + t)) =
      (b - a) * PaperLib.Quadrature.simpsonThreeEighthsAvg f a b := by
  have heq := gregorianQuad_closed_eq_closedNewtonCotes (m := 3) (by decide) a b f
  rw [show ((3 : ℕ) : ℝ) = 3 from rfl] at heq
  exact heq.trans (closedNewtonCotesRule_three_evalInterval f a b)

/-- Explicit `5`-point closed Newton–Cotes (Boole's) rule on `[0, 1]` (scaled by `4`:
`(14/45, 64/45, 24/45, 64/45, 14/45)`). -/
theorem closedNewtonCotesRule_four : Quadrature.closedNewtonCotesRule 4 =
    ⟨![(0 : ℝ), 1 / 4, 1 / 2, 3 / 4, 1], ![(7 / 90 : ℝ), 16 / 45, 2 / 15, 16 / 45, 7 / 90]⟩ :=
  interpolatoryUnitRule_eq_of_exact (Quadrature.injective_equidistantUnitNodes 4)
    (by ext j; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]; norm_num)
    fun k hk ↦ by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [Fin.sum_univ_five] <;> norm_num

/-- Boole's rule (`closedNewtonCotesRule 4`) is exact up to degree `5` (`midpoint.tex:536, 574`). -/
theorem isExactOfDegree_closedNewtonCotesRule_four_five :
    (Quadrature.closedNewtonCotesRule 4).IsExactOfDegree 5 :=
  isExactOfDegree_closedNewtonCotesRule_even ⟨2, rfl⟩ (by decide)

/-- `gregorianQuad 0 0 4 4` reproduces Boole's rule `(closedNewtonCotesRule 4)`
(`midpoint.tex:536`). -/
theorem gregorianQuad_zero_four_four_eq_boole (f : ℝ → ℝ) (a b : ℝ) :
    gregorianQuad 0 0 4 4 ((b - a) / 4) (fun t ↦ f (a + t)) =
      ((b - a) / 4) * ((14 / 45 : ℝ) * f a + (64 / 45 : ℝ) * f ((3 * a + b) / 4) +
        (24 / 45 : ℝ) * f ((a + b) / 2) + (64 / 45 : ℝ) * f ((a + 3 * b) / 4) +
        (14 / 45 : ℝ) * f b) := by
  have heq := gregorianQuad_closed_eq_closedNewtonCotes (m := 4) (by decide) a b f
  rw [show ((4 : ℕ) : ℝ) = 4 from rfl] at heq
  rw [heq, closedNewtonCotesRule_four, Quadrature.UnitRule.evalInterval_apply, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_zero, add_zero,
    smul_eq_mul]
  rw [show a + (b - a) * (1 / 4) = (3 * a + b) / 4 by ring,
    show a + (b - a) * (1 / 2) = (a + b) / 2 by ring,
    show a + (b - a) * (3 / 4) = (a + 3 * b) / 4 by ring,
    show a + (b - a) * 1 = b by ring]; ring

/-- **Corrected trapezoidal comparison for `α = 0, m = 1` (`midpoint.tex:558–572`)**:
subtracting `intervalIntegral.compositeTrapezoidal` from `gregorianQuad 0 0 n 1` leaves endpoint
finite-difference corrections `(-1/12, 1/12)`. -/
theorem gregorianQuad_zero_one_sub_compositeTrapezoidal (f : ℝ → ℝ) (a b : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    let h : ℝ := (b - a) / (n : ℝ)
    gregorianQuad 0 0 n 1 h (fun t ↦ f (a + t)) - intervalIntegral.compositeTrapezoidal f a b n =
      h * ((-1 / 12 : ℝ) * f a + (1 / 12 : ℝ) * f (a + h)) +
        h * ((-1 / 12 : ℝ) * f b + (1 / 12 : ℝ) * f (b - h)) := by
  intro h
  have hn0 : n ≠ 0 := by omega
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hc : endCorrection 0 1 0 = -7 / 12 ∧ endCorrection 0 1 1 = 1 / 12 :=
    ⟨by simpa using endCorrection_ratCast_of_fin endCorrectionRat_zero_one 0,
     by simpa using endCorrection_ratCast_of_fin endCorrectionRat_zero_one 1⟩
  have htrap := PaperLib.Quadrature.compositeTrapezoidal_eq_half_step_mul f a b hn0
  have hnodes (k : ℕ) : intervalIntegral.trapezoidalNode a b n k = a + (k : ℝ) * h := by
    simp [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def, h]
  have hright : a + (n : ℝ) * h = b ∧ a + ((n : ℝ) - 1) * h = b - h :=
    ⟨by dsimp [h]; field_simp [hn_real]; ring, by dsimp [h]; field_simp [hn_real]; ring⟩
  have hsum_split : ∑ i ∈ Finset.range (n + 1), f (a + (i : ℝ) * h) =
      f a + (∑ i ∈ Finset.Ico 1 n, f (a + (i : ℝ) * h)) + f b := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n),
      Finset.sum_Ico_succ_top hn]
    simp only [Nat.cast_zero, zero_mul, add_zero, hright.1]; ring
  rw [gregorianQuad_def, genQuad_def, hsum_split, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, htrap, intervalIntegral.trapezoidalNode_zero,
    intervalIntegral.trapezoidalNode_self a b hn0]
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, one_mul, sub_zero, hc.1, hc.2,
    hright.1, hright.2, hnodes]
  rw [show (b - a) / (2 * (n : ℝ)) = h / 2 by dsimp [h]; ring]; ring

/-- Finite-difference form of `gregorianQuad_zero_one_sub_compositeTrapezoidal` for `a ≠ b`:
left correction `(1/12) * h^2 * ((f (a + h) - f a) / h)` (`midpoint.tex:565-572`). -/
theorem gregorianQuad_zero_one_sub_compositeTrapezoidal_fd (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b)
    {n : ℕ} (hn : 1 ≤ n) :
    let h : ℝ := (b - a) / (n : ℝ)
    gregorianQuad 0 0 n 1 h (fun t ↦ f (a + t)) - intervalIntegral.compositeTrapezoidal f a b n =
      (1 / 12 : ℝ) * h ^ 2 * ((f (a + h) - f a) / h) -
        (1 / 12 : ℝ) * h ^ 2 * ((f b - f (b - h)) / h) := by
  intro h
  have hh : h ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) (Nat.cast_ne_zero.mpr (by omega))
  have hfd (u v x : ℝ) (hx : x ≠ 0) :
      x * ((-1 / 12 : ℝ) * u + (1 / 12 : ℝ) * v) = (1 / 12 : ℝ) * x ^ 2 * ((v - u) / x) := by
    field_simp [hx]; ring
  rw [gregorianQuad_zero_one_sub_compositeTrapezoidal f a b hn, hfd _ _ h hh, hfd _ _ h hh]; ring

/-- The `α = 0, m = 1` rule attains `O(h^3)` accuracy on `C^3` functions (`midpoint.tex:570-572`).
-/
theorem gregorianQuad_zero_one_isBigO_within {f : ℝ → ℝ} (L : ℝ) (hf : ContDiff ℝ 3 f)
    (n : ℝ → ℕ) (hn : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 ≤ n h ∧ (n h : ℝ) * h ≤ L) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun h ↦ (∫ t in (0 : ℝ)..((n h : ℝ) * h), f t) - gregorianQuad 0 0 (n h) 1 h f)
      (fun h ↦ h ^ 3) := by
  simpa using integral_sub_gregorianQuad_isBigO_within 0 0 1 L hf n hn

/-! ### 3. Case `α = 1`: Open Newton–Cotes Rules (`midpoint.tex:601–659`) -/

private theorem gregorianQuad_open_eq_openNewtonCotes_of_exact {n m : ℕ} (hm : m ≤ n)
    (h_exact : ∀ p : ℝ[X], p.natDegree ≤ n →
      gregorianQuad 1 1 n m 1 (fun t ↦ p.eval t) =
        ∫ t in (-1 : ℝ)..((n : ℝ) + 1), p.eval t)
    (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad 1 1 n m h f =
      (openNewtonCotesRule n).evalInterval (-h) (((n : ℝ) + 2) * h) f := by
  have hn0 : ((n : ℝ) + 2) ≠ 0 := by positivity
  let Q : Quadrature.UnitRule (n + 1) :=
    ⟨openEquidistantUnitNodes n, fun j ↦ gregorianWeight 1 1 n m j.1 / ((n : ℝ) + 2)⟩
  have hQ_exact : Q.IsExactOfDegree n := by
    intro p hp
    let q : ℝ[X] := p.comp (Polynomial.C (((n : ℝ) + 2)⁻¹) * (Polynomial.X + 1))
    have hq_deg : q.natDegree ≤ n := Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _
      ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans
        (max_le Polynomial.natDegree_X_le (by simp))))).trans (by simpa using hp))
    have hq_sum : Q.eval (fun u ↦ p.eval u) =
        ((n : ℝ) + 2)⁻¹ * gregorianQuad 1 1 n m 1 (fun t ↦ q.eval t) := by
      rw [Quadrature.UnitRule.eval_apply, gregorianQuad_eq_sum_fin 1 hm, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Q, openEquidistantUnitNodes_apply, smul_eq_mul, q, Polynomial.eval_comp,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, mul_one]
      rw [show ((j.1 : ℝ) + 1) / ((n : ℝ) + 2) = ((n : ℝ) + 2)⁻¹ * ((j.1 : ℝ) + 1) by ring]; ring
    have hq_int : ∫ t in (-1 : ℝ)..((n : ℝ) + 1), q.eval t =
        ((n : ℝ) + 2) * ∫ u in (0 : ℝ)..1, p.eval u := by
      have hc1 := intervalIntegral.integral_comp_add_right
        (fun x ↦ p.eval (((n : ℝ) + 2)⁻¹ * x)) (1 : ℝ) (a := (-1 : ℝ)) (b := (n : ℝ) + 1)
      have hc2 := intervalIntegral.integral_comp_mul_left (fun u ↦ p.eval u) (inv_ne_zero hn0)
        (a := (0 : ℝ)) (b := (n : ℝ) + 2)
      simp only [mul_zero, smul_eq_mul, inv_inv, inv_mul_cancel₀ hn0] at hc2
      rw [show (-1 : ℝ) + 1 = 0 by ring, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hc1
      simpa [q, Polynomial.eval_comp] using hc1.trans hc2
    rw [hq_sum, h_exact q hq_deg, hq_int, inv_mul_cancel_left₀ hn0]
  have hQ_eq : Q = openNewtonCotesRule n := eq_openNewtonCotesRule_of_isExactOfDegree rfl hQ_exact
  rw [← hQ_eq, Quadrature.UnitRule.evalInterval_apply, gregorianQuad_eq_sum_fin 1 hm,
    smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Q, openEquidistantUnitNodes_apply, smul_eq_mul]
  rw [show -h + ((n : ℝ) + 2) * h * (((j.1 : ℝ) + 1) / ((n : ℝ) + 2)) = (j.1 : ℝ) * h by
    field_simp [hn0]; ring]
  field_simp [hn0]

/-- **General Open Newton–Cotes Correspondence (`midpoint.tex:601–610`)**: for all `m : ℕ`,
`gregorianQuad 1 1 m m h f` matches `(openNewtonCotesRule m).evalInterval (-h) ((m + 2) * h) f`.
-/
theorem gregorianQuad_open_eq_openNewtonCotes (m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad 1 1 m m h f =
      (openNewtonCotesRule m).evalInterval (-h) (((m : ℝ) + 2) * h) f :=
  gregorianQuad_open_eq_openNewtonCotes_of_exact le_rfl
    (fun _ hp ↦ by simpa using gregorianQuad_poly_exact 1 1 m m 1 hp) h f

/-- **Even-`m` double-generation of open Newton–Cotes (`midpoint.tex:604–607`)**: for even `m`,
`gregorianQuad 1 1 (m + 1) m h f` coincides with
`(openNewtonCotesRule (m + 1)).evalInterval (-h) ((m + 3) * h) f`. -/
theorem gregorianQuad_open_even_succ_eq_openNewtonCotes {m : ℕ} (hm : Even m) (h : ℝ)
    (f : ℝ → ℝ) :
    gregorianQuad 1 1 (m + 1) m h f =
      (openNewtonCotesRule (m + 1)).evalInterval (-h) (((m : ℝ) + 3) * h) f := by
  simpa [Nat.cast_add, Nat.cast_one, add_assoc, (by norm_num : (1 : ℝ) + 2 = 3)] using
    gregorianQuad_open_eq_openNewtonCotes_of_exact (Nat.le_succ m)
      (fun _ hp ↦ by simpa using gregorianQuad_symm_even_poly_exact 1 (m + 1) hm 1 hp) h f

/-- For even `M : ℕ`, the `(M + 1)`-point open Newton–Cotes rule is exact of degree `M + 1`. -/
theorem isExactOfDegree_openNewtonCotesRule_even {M : ℕ} (hM : Even M) :
    (openNewtonCotesRule M).IsExactOfDegree (M + 1) := by
  intro p hp
  have hM0 : ((M : ℝ) + 2) ≠ 0 := by positivity
  let h : ℝ := ((M : ℝ) + 2)⁻¹
  have heq := gregorianQuad_open_eq_openNewtonCotes M h (fun t ↦ p.eval (t + h))
  rw [show (((M : ℝ) + 2) * h) = 1 by dsimp [h]; exact mul_inv_cancel₀ hM0,
    Quadrature.UnitRule.evalInterval_eq_smul_eval, one_smul,
    Quadrature.UnitRule.eval_congr _ (g := fun t ↦ p.eval t) fun j ↦ by simp] at heq
  let q : ℝ[X] := p.comp (Polynomial.X + Polynomial.C h)
  have hq_deg : q.natDegree ≤ M + 1 := Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _
    ((Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp)))).trans
    (by simpa using hp))
  have hq_ex := gregorianQuad_symm_even_poly_exact 1 M hM h hq_deg
  rw [show (fun t ↦ q.eval t) = fun t ↦ p.eval (t + h) from by ext t; simp [q]] at hq_ex
  rw [← heq, hq_ex]
  simpa [show (-1 : ℝ) * h + h = 0 by ring, show ((M : ℝ) + 1) * h + h = ((M : ℝ) + 2) * h by
    ring, show ((M : ℝ) + 2) * h = 1 by dsimp [h]; exact mul_inv_cancel₀ hM0] using
    intervalIntegral.integral_comp_add_right (fun x ↦ p.eval x) h
      (a := (-1 : ℝ) * h) (b := ((M : ℝ) + 1) * h)

private theorem diffCoeffRat_one_vals :
    diffCoeffRat 1 0 = 1 / 2 ∧ diffCoeffRat 1 1 = -5 / 12 ∧ diffCoeffRat 1 2 = 3 / 8 ∧
      diffCoeffRat 1 3 = -251 / 720 ∧ diffCoeffRat 1 4 = 95 / 288 := by
  have h0 : diffCoeffRat 1 0 = 1 / 2 := by rw [diffCoeffRat_def]; simp [ratChoose_def]; norm_num
  have h1 : diffCoeffRat 1 1 = -5 / 12 := by
    rw [diffCoeffRat_def]; simp [ratChoose_def, h0]; norm_num
  have h2 : diffCoeffRat 1 2 = 3 / 8 := by
    rw [diffCoeffRat_def]; simp [Fin.sum_univ_two, ratChoose_def, h0, h1]; norm_num
  have h3 : diffCoeffRat 1 3 = -251 / 720 := by
    rw [diffCoeffRat_def]; simp [Fin.sum_univ_three, ratChoose_def, h0, h1, h2]; norm_num
  have h4 : diffCoeffRat 1 4 = 95 / 288 := by
    rw [diffCoeffRat_def]; simp [Fin.sum_univ_four, ratChoose_def, h0, h1, h2, h3]; norm_num
  exact ⟨h0, h1, h2, h3, h4⟩

/-- Exact rational corrections `c_i(1, 0) = 1/2` (`midpoint.tex:612`). -/
theorem endCorrectionRat_one_zero :
    (fun i : Fin 1 ↦ endCorrectionRat 1 0 i.1) = ![(1 / 2 : ℚ)] := by
  ext i; fin_cases i; simp [endCorrectionRat_def, diffCoeffRat_one_vals.1]

/-- Exact rational corrections `c_i(1, 1) = (11/12, -5/12)` (`midpoint.tex:621`). -/
theorem endCorrectionRat_one_one :
    (fun i : Fin 2 ↦ endCorrectionRat 1 1 i.1) = ![(11 / 12 : ℚ), -5 / 12] := by
  have ⟨h0, h1, _⟩ := diffCoeffRat_one_vals
  ext i; fin_cases i <;>
    simp [endCorrectionRat_def, show (Finset.Icc 0 1 : Finset ℕ) = {0, 1} by decide, h0, h1];
    norm_num

/-- Exact rational corrections `c_i(1, 2) = (31/24, -7/6, 3/8)` (`midpoint.tex:628`). -/
theorem endCorrectionRat_one_two :
    (fun i : Fin 3 ↦ endCorrectionRat 1 2 i.1) = ![(31 / 24 : ℚ), -7 / 6, 3 / 8] := by
  have ⟨h0, h1, h2, _⟩ := diffCoeffRat_one_vals
  ext i; fin_cases i <;>
    simp [endCorrectionRat_def, show (Finset.Icc 0 2 : Finset ℕ) = {0, 1, 2} by decide,
      show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, h0, h1, h2]; all_goals norm_num

/-- Exact rational corrections `c_i(1, 3)` (`midpoint.tex:644`). -/
theorem endCorrectionRat_one_three :
    (fun i : Fin 4 ↦ endCorrectionRat 1 3 i.1) =
      ![(1181 / 720 : ℚ), -1593 / 720, 1023 / 720, -251 / 720] := by
  have ⟨h0, h1, h2, h3, _⟩ := diffCoeffRat_one_vals
  ext i; fin_cases i <;>
    simp [endCorrectionRat_def, show (Finset.Icc 0 3 : Finset ℕ) = {0, 1, 2, 3} by decide,
      show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide,
      show (Finset.Icc 2 3 : Finset ℕ) = {2, 3} by decide, h0, h1, h2, h3]
  all_goals norm_num

/-- Exact rational corrections `c_i(1, 4)` (`midpoint.tex:651`). -/
theorem endCorrectionRat_one_four :
    (fun i : Fin 5 ↦ endCorrectionRat 1 4 i.1) =
      ![(2837 / 1440 : ℚ), -5086 / 1440, 4896 / 1440, -2402 / 1440, 475 / 1440] := by
  have ⟨h0, h1, h2, h3, h4⟩ := diffCoeffRat_one_vals
  ext i; fin_cases i <;>
    simp [endCorrectionRat_def, show (Finset.Icc 0 4 : Finset ℕ) = {0, 1, 2, 3, 4} by decide,
      show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide,
      show (Finset.Icc 2 4 : Finset ℕ) = {2, 3, 4} by decide,
      show (Finset.Icc 3 4 : Finset ℕ) = {3, 4} by decide, h0, h1, h2, h3, h4,
      choose_vals_le_five.1]; all_goals norm_num

/-- `α = 1, m = 0, n = 0` gives weight `2` (the `1`-point open N–C rule, `midpoint.tex:613`). -/
theorem gregorianWeight_one_zero_zero :
    (fun j : Fin 1 ↦ gregorianWeight 1 1 0 0 j.1) = ![(2 : ℝ)] := by
  ext j; rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_one_zero]
  fin_cases j; norm_num

/-- `α = 1, m = 0, n = 1` gives weights `(3/2, 3/2)` (`midpoint.tex:617`). -/
theorem gregorianWeight_one_one_zero :
    (fun j : Fin 2 ↦ gregorianWeight 1 1 1 0 j.1) = ![(3 / 2 : ℝ), 3 / 2] := by
  ext j; rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_one_zero]
  fin_cases j <;> norm_num

/-- `α = 1, m = 1, n = 1` gives weights `(3/2, 3/2)` (`midpoint.tex:624`). -/
theorem gregorianWeight_one_one_one :
    (fun j : Fin 2 ↦ gregorianWeight 1 1 1 1 j.1) = ![(3 / 2 : ℝ), 3 / 2] := by
  ext j; rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_one_one]
  fin_cases j <;> norm_num

/-- `α = 1, m = 2, n = 2` gives weights `(8/3, -4/3, 8/3)` (`midpoint.tex:633`). -/
theorem gregorianWeight_one_two_two :
    (fun j : Fin 3 ↦ gregorianWeight 1 1 2 2 j.1) = ![(8 / 3 : ℝ), -4 / 3, 8 / 3] := by
  ext j; rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_one_two]
  fin_cases j <;> norm_num

/-- `α = 1, m = 2, n = 3` gives weights `(55/24, 5/24, 5/24, 55/24)` (`midpoint.tex:638`). -/
theorem gregorianWeight_one_three_two : (fun j : Fin 4 ↦ gregorianWeight 1 1 3 2 j.1) =
    ![(55 / 24 : ℝ), 5 / 24, 5 / 24, 55 / 24] := by
  ext j; rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_one_two]
  fin_cases j <;> norm_num

/-- `α = 1, m = 3, n = 3` gives weights `(55/24, 5/24, 5/24, 55/24)` (`midpoint.tex:646`). -/
theorem gregorianWeight_one_three_three : (fun j : Fin 4 ↦ gregorianWeight 1 1 3 3 j.1) =
    ![(55 / 24 : ℝ), 5 / 24, 5 / 24, 55 / 24] := by
  ext j; rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_one_three]
  fin_cases j <;> norm_num

/-- `α = 1, m = 4, n = 4` gives weights `(33/10, -21/5, 39/5, -21/5, 33/10)` (`midpoint.tex:656`).
-/
theorem gregorianWeight_one_four_four : (fun j : Fin 5 ↦ gregorianWeight 1 1 4 4 j.1) =
    ![(33 / 10 : ℝ), -21 / 5, 39 / 5, -21 / 5, 33 / 10] := by
  ext j; rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_one_four]
  fin_cases j <;> norm_num

/-! ### 4. Case `α = -1`: Discretized Corrected Trapezoidal (`midpoint.tex:662–715`) -/

private theorem diffCoeffRat_neg_one_vals : diffCoeffRat (-1) 0 = -3 / 2 ∧
    diffCoeffRat (-1) 1 = -5 / 12 ∧ diffCoeffRat (-1) 2 = 1 / 24 := by
  have h0 : diffCoeffRat (-1) 0 = -3 / 2 := by rw [diffCoeffRat_def]; simp [ratChoose_def]; norm_num
  have h1 : diffCoeffRat (-1) 1 = -5 / 12 := by
    rw [diffCoeffRat_def]; simp [ratChoose_def, h0]; norm_num
  have h2 : diffCoeffRat (-1) 2 = 1 / 24 := by
    rw [diffCoeffRat_def]; simp [Fin.sum_univ_two, ratChoose_def, h0, h1]; norm_num
  exact ⟨h0, h1, h2⟩

/-- Exact rational corrections `c_i(-1, 2) = (-25/24, -1/2, 1/24)` (`midpoint.tex:669`). -/
theorem endCorrectionRat_neg_one_two :
    (fun i : Fin 3 ↦ endCorrectionRat (-1) 2 i.1) = ![(-25 / 24 : ℚ), -1 / 2, 1 / 24] := by
  have ⟨h0, h1, h2⟩ := diffCoeffRat_neg_one_vals
  ext i; fin_cases i <;>
    simp [endCorrectionRat_def, show (Finset.Icc 0 2 : Finset ℕ) = {0, 1, 2} by decide,
      show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, h0, h1, h2]; all_goals norm_num

/-- Non-overlapping left weights `(-1/24, 1/2, 25/24)` for `α = -1, m = 2` (`n ≥ 5`,
`midpoint.tex:674`). -/
theorem gregorianWeight_neg_one_two_left {n : ℕ} (hn : 5 ≤ n) :
    (fun j : Fin 3 ↦ gregorianWeight (-1) (-1) n 2 j.1) =
      ![(-1 / 24 : ℝ), 1 / 2, 25 / 24] := by
  ext j; rw [gregorianWeight_left_eq_of_rat (by norm_num) hn endCorrectionRat_neg_one_two]
  fin_cases j <;> norm_num

/-- Subtracting the composite trapezoidal weights `(0, 1/2, 1)` from the left weights of
`gregorianQuad (-1) (-1) n 2` (`n ≥ 5`) yields `(-1/24, 0, 1/24)` (`midpoint.tex:676–685`). -/
theorem gregorianWeight_neg_one_two_sub_trapezoidal_left {n : ℕ} (hn : 5 ≤ n) :
    (fun j : Fin 3 ↦ gregorianWeight (-1) (-1) n 2 j.1 - ![(0 : ℝ), 1 / 2, 1] j) =
      ![(-1 / 24 : ℝ), 0, 1 / 24] := by
  ext j; have h := congrFun (gregorianWeight_neg_one_two_left hn) j
  rw [h]; fin_cases j <;> simp; norm_num

/-- **Comparison with composite trapezoidal on `[h, (n - 1) * h]` (`midpoint.tex:676–688`)**:
for `n ≥ 3`, subtracting `intervalIntegral.compositeTrapezoidal` from `gregorianQuad (-1) (-1) n 2`
leaves the discrete end corrections `(-1/24, 0, 1/24)`. -/
theorem gregorianQuad_neg_one_two_sub_compositeTrapezoidal (f : ℝ → ℝ) (h : ℝ) {n : ℕ}
    (hn : 3 ≤ n) :
    gregorianQuad (-1) (-1) n 2 h f -
        intervalIntegral.compositeTrapezoidal f h (((n - 1 : ℕ) : ℝ) * h) (n - 2) =
      h * ((-1 / 24 : ℝ) * f 0 + (1 / 24 : ℝ) * f (2 * h)) +
        h * ((1 / 24 : ℝ) * f (((n : ℝ) - 2) * h) + (-1 / 24 : ℝ) * f ((n : ℝ) * h)) := by
  have hc : endCorrection (-1) 2 0 = -25 / 24 ∧ endCorrection (-1) 2 1 = -1 / 2 ∧
      endCorrection (-1) 2 2 = 1 / 24 :=
    ⟨by simpa using endCorrection_ratCast_of_fin endCorrectionRat_neg_one_two 0,
     by simpa using endCorrection_ratCast_of_fin endCorrectionRat_neg_one_two 1,
     by simpa using endCorrection_ratCast_of_fin endCorrectionRat_neg_one_two 2⟩
  have hm2 : n - 2 ≠ 0 := by omega
  have hn2r : (n : ℝ) - 2 ≠ 0 := by
    have h0 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm2
    rwa [Nat.cast_sub (by omega : 2 ≤ n)] at h0
  have htrap :=
    PaperLib.Quadrature.compositeTrapezoidal_eq_half_step_mul f h (((n - 1 : ℕ) : ℝ) * h) hm2
  have hstep : (((n - 1 : ℕ) : ℝ) * h - h) / (2 * ((n - 2 : ℕ) : ℝ)) = h / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]; field_simp [hn2r]; ring
  have hnode (k : ℕ) : intervalIntegral.trapezoidalNode h (((n - 1 : ℕ) : ℝ) * h) (n - 2) k =
      ((k + 1 : ℕ) : ℝ) * h := by
    simp only [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    field_simp [hn2r]; push_cast; ring
  have hico : ∑ k ∈ Finset.Ico 1 (n - 2),
      f (intervalIntegral.trapezoidalNode h (((n - 1 : ℕ) : ℝ) * h) (n - 2) k) =
      ∑ i ∈ Finset.Ico 2 (n - 1), f ((i : ℝ) * h) :=
    Finset.sum_bij (fun k _ ↦ k + 1)
      (fun _ hk ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hk; omega))
      (fun _ _ _ _ _ ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hi; omega),
        by have := Finset.mem_Ico.mp hi; omega⟩)
      (fun k _ ↦ by rw [hnode k])
  have hbase : ∑ i ∈ Finset.range (n + 1), f ((i : ℝ) * h) =
      f 0 + f h + (∑ i ∈ Finset.Ico 2 (n - 1), f ((i : ℝ) * h)) +
        f (((n : ℝ) - 1) * h) + f ((n : ℝ) * h) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1),
      Finset.sum_Ico_succ_top (by omega : 2 ≤ n),
      show ∑ i ∈ Finset.Ico 2 n, f ((i : ℝ) * h) = (∑ i ∈ Finset.Ico 2 (n - 1), f ((i : ℝ) * h)) +
        f (((n - 1 : ℕ) : ℝ) * h) from by
        rw [show n = (n - 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ n - 1)]; simp,
      Nat.cast_sub (by omega : 1 ≤ n)]
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]; ring
  rw [gregorianQuad_def, genQuad_def, hbase, htrap, hstep, intervalIntegral.trapezoidalNode_zero,
    intervalIntegral.trapezoidalNode_self h _ hm2, hico, Nat.cast_sub (by omega : 1 ≤ n),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, sub_zero, hc.1,
    hc.2.1, hc.2.2]
  norm_num; ring

/-- **Equation (26) (`\label{e-dctr}`, `midpoint.tex:689–693`)**: the discrete left-endpoint
correction equals `(1/12) * h^2 * ((f (2 * h) - f 0) / (2 * h))`. -/
theorem discrete_corrected_trapezoidal_eq_twenty_six (f : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) :
    h * ((-1 / 24 : ℝ) * f 0 + (1 / 24 : ℝ) * f (2 * h)) =
      (1 / 12 : ℝ) * h ^ 2 * ((f (2 * h) - f 0) / (2 * h)) := by
  field_simp [hh]; ring

/-- Single-interval weights `(-1/24, 13/24, 13/24, -1/24)` for `α = -1, m = 2, n = 3`
(`midpoint.tex:700–706`). -/
theorem gregorianWeight_neg_one_three_two :
    (fun j : Fin 4 ↦ gregorianWeight (-1) (-1) 3 2 j.1) =
      ![(-1 / 24 : ℝ), 13 / 24, 13 / 24, -1 / 24] := by
  ext j; rw [gregorianWeight_eq_of_rat (by norm_num) (by omega) endCorrectionRat_neg_one_two]
  fin_cases j <;> norm_num

/-- **Single-interval overshoot equivalence (`midpoint.tex:705–710`)**:
`gregorianQuad (-1) (-1) 3 2` equals `gregorianQuad 0 0 1 2` (`m = 2 > n = 1` overshoot). -/
theorem gregorianQuad_neg_one_three_two_eq_overshoot (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad (-1) (-1) 3 2 h f = gregorianQuad 0 0 1 2 h (fun t ↦ f (t + h)) := by
  have hc0 : endCorrection 0 2 0 = -5 / 8 ∧ endCorrection 0 2 1 = 1 / 6 ∧
      endCorrection 0 2 2 = -1 / 24 :=
    ⟨by simpa using endCorrection_ratCast_of_fin endCorrectionRat_zero_two 0,
     by simpa using endCorrection_ratCast_of_fin endCorrectionRat_zero_two 1,
     by simpa using endCorrection_ratCast_of_fin endCorrectionRat_zero_two 2⟩
  have hc1 : endCorrection (-1) 2 0 = -25 / 24 ∧ endCorrection (-1) 2 1 = -1 / 2 ∧
      endCorrection (-1) 2 2 = 1 / 24 :=
    ⟨by simpa using endCorrection_ratCast_of_fin endCorrectionRat_neg_one_two 0,
     by simpa using endCorrection_ratCast_of_fin endCorrectionRat_neg_one_two 1,
     by simpa using endCorrection_ratCast_of_fin endCorrectionRat_neg_one_two 2⟩
  simp only [gregorianQuad_def, genQuad_def, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, sub_zero,
    hc0.1, hc0.2.1, hc0.2.2, hc1.1, hc1.2.1, hc1.2.2]
  rw [show (3 : ℝ) - 1 = 2 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num,
    show (1 : ℝ) - 1 = 0 by norm_num, zero_mul, zero_add, one_mul,
    show h + h = 2 * h by ring, show 2 * h + h = 3 * h by ring]
  norm_num; ring

/-- The single-interval rule `gregorianQuad (-1) (-1) 3 2` is exact for cubics on `[h, 2h]`. -/
theorem gregorianQuad_neg_one_three_two_exact_cubic (h : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    gregorianQuad (-1) (-1) 3 2 h (fun t ↦ p.eval t) =
      ∫ t in h..(2 * h), p.eval t := by
  have he := gregorianQuad_symm_even_poly_exact (-1) 3 ⟨1, rfl⟩ h hp
  simpa [show (3 : ℝ) + -1 = 2 by ring] using he

end Papers.arxiv_2512_15806
