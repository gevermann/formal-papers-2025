module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez,
   "Regular evolution algebras are closed under subalgebras", arXiv:2503.07187v1,
   https://arxiv.org/abs/2503.07187v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2503_07187.CodimOne

/-!
# Field- and Dimension-Dependence Counterexamples for Codimension-One Subalgebras

Formalization of the two concluding counterexamples in M. Ladra and A. Pérez-Rodríguez,
*Regular evolution algebras are closed under subalgebras*
(`arXiv:2503.07187v1`, `main.tex`, lines 263–282), illustrating that the three-dimensional
cubic equivalence fails over non-real/non-algebraically closed fields such as `ℚ` and that the
cubic condition alone is insufficient in dimension four when `rank M_{2,3} = 2`, together with the
characteristic-`3` rank-drop case where `rank M_{2,3}` drops to `1`.

## Main declarations

- **Field-dependence counterexample over `ℚ`** (`Papers.arxiv_2503_07187`):
  `example8Matrix`, `example8Matrix_def`, `example8Matrix_apply`, `det_example8Matrix`,
  `isPerfect_ofMatrix_example8Matrix`, `example8Matrix_cubic_pair12`,
  `not_isRoot_X_cube_sub_X_sub_one_rat`, `irreducible_X_cube_sub_X_sub_one_rat`,
  `not_exists_codimOneSubspace_example8Matrix_pair12`, `example8Matrix_not_cubic_pair02`,
  `example8Matrix_not_cubic_pair01`, `not_exists_isCodimOneSubalgebra_example8Matrix`,
  `not_exists_finrank_eq_two_subalgebra_example8Matrix`,
  `exists_isCodimOneSubalgebra_example8Matrix_real`.
- **Dimension-dependence counterexample and characteristic-`3` rank-drop case**
  (`Papers.arxiv_2503_07187`):
  `example9Matrix`, `example9Matrix_def`, `example9Matrix_apply`, `det_example9Matrix`,
  `isPerfect_ofMatrix_example9Matrix`, `example9_cubic_pair23`,
  `rank_codimOneSubmatrix_example9_eq_two_iff`,
  `not_exists_codimOneSubspace_example9_of_three_ne_zero`,
  `not_exists_finrank_eq_three_codimOneSubspace_example9_of_three_ne_zero`,
  `exists_codimOneSubspace_example9Matrix_zmod3`.

## Source correspondence

- `main.tex`:
  - Example 8 (lines 264–270): `example8Matrix`, `det_example8Matrix`,
    `isPerfect_ofMatrix_example8Matrix`, `example8Matrix_cubic_pair12`,
    `not_isRoot_X_cube_sub_X_sub_one_rat`, `irreducible_X_cube_sub_X_sub_one_rat`,
    `not_exists_codimOneSubspace_example8Matrix_pair12`, `example8Matrix_not_cubic_pair02`,
    `example8Matrix_not_cubic_pair01`, `not_exists_isCodimOneSubalgebra_example8Matrix`,
    `not_exists_finrank_eq_two_subalgebra_example8Matrix`,
    `exists_isCodimOneSubalgebra_example8Matrix_real`.
  - Example 9 (lines 271–281): `example9Matrix`, `det_example9Matrix`,
    `isPerfect_ofMatrix_example9Matrix`, `example9_cubic_pair23`,
    `rank_codimOneSubmatrix_example9_eq_two_iff`,
    `not_exists_codimOneSubspace_example9_of_three_ne_zero`,
    `not_exists_finrank_eq_three_codimOneSubspace_example9_of_three_ne_zero`,
    `exists_codimOneSubspace_example9Matrix_zmod3`. See `README.md` (Note 4) for the
    characteristic-`3` rank-drop analysis.
-/

@[expose] public section

namespace Papers.arxiv_2503_07187

open EvolutionAlgebra

/-! ### 1. Field-dependence counterexample over `ℚ` -/

section FieldDependence

/-- Three-dimensional structure matrix over a commutative ring `R` with rows
`(1, 0, 0)`, `(1, -1, 1)`, `(2, 1, 0)`. -/
def example8Matrix (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => 1
    | 1, 1 => -1
    | 1, 2 => 1
    | 2, 0 => 2
    | 2, 1 => 1
    | _, _ => 0

theorem example8Matrix_def (R : Type*) [CommRing R] :
    example8Matrix R =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 1
        | 1, 0 => 1
        | 1, 1 => -1
        | 1, 2 => 1
        | 2, 0 => 2
        | 2, 1 => 1
        | _, _ => 0 := rfl

@[simp, grind =]
theorem example8Matrix_apply (R : Type*) [CommRing R] (i j : Fin 3) :
    example8Matrix R i j =
      match i.val, j.val with
      | 0, 0 => 1
      | 1, 0 => 1
      | 1, 1 => -1
      | 1, 2 => 1
      | 2, 0 => 2
      | 2, 1 => 1
      | _, _ => 0 := rfl

/-- The determinant of `example8Matrix R` is `-1`. -/
theorem det_example8Matrix (R : Type*) [CommRing R] : (example8Matrix R).det = -1 := by
  rw [Matrix.det_fin_three]
  simp

/-- Over any field `K`, `OfMatrix (example8Matrix K)` is a perfect (regular) evolution algebra. -/
theorem isPerfect_ofMatrix_example8Matrix (K : Type*) [Field K] :
    NonAssocAlgebra.IsPerfect K (OfMatrix (example8Matrix K)) := by
  rw [isPerfect_ofMatrix_iff_det_ne_zero, det_example8Matrix]
  exact neg_ne_zero.mpr one_ne_zero

/-- Over any field `K`, `example8Matrix K` satisfies the cubic compatibility identity for the pair
`(1, 2)` at `i ≠ 1, 2`. -/
theorem example8Matrix_cubic_pair12 (K : Type*) [Field K] :
    let b := stdBasis (example8Matrix K)
    ∀ i : Fin 3, i ≠ 1 → i ≠ 2 →
      structureMatrix b i 1 ^ 2 * structureMatrix b i 2 * structureMatrix b 1 1 +
          structureMatrix b i 2 ^ 3 * structureMatrix b 2 1 =
        structureMatrix b i 1 ^ 3 * structureMatrix b 1 2 +
          structureMatrix b i 1 * structureMatrix b i 2 ^ 2 * structureMatrix b 2 2 := by
  dsimp only
  intro i hi1 hi2
  have hi0 : i = 0 := by omega
  subst hi0
  rw [structureMatrix_stdBasis]
  simp

/-- The cubic polynomial `X ^ 3 - X - 1 : ℚ[X]` has no rational root. -/
theorem not_isRoot_X_cube_sub_X_sub_one_rat :
    ∀ q : ℚ, ¬ (Polynomial.X ^ 3 - Polynomial.X - 1 : Polynomial ℚ).IsRoot q := by
  intro q hq
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hq
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [← Rat.num_div_den q] at hq
  have hq' : (q.num : ℚ) ^ 3 - (q.num : ℚ) * (q.den : ℚ) ^ 2 - (q.den : ℚ) ^ 3 = 0 := by
    field_simp at hq
    linear_combination hq
  have hint : q.num ^ 3 - q.num * (q.den : ℤ) ^ 2 - (q.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hq'
  have hz : (q.num : ZMod 2) ^ 3 - (q.num : ZMod 2) * (q.den : ZMod 2) ^ 2 -
      (q.den : ZMod 2) ^ 3 = 0 := by
    have hz0 := congrArg (Int.cast : ℤ → ZMod 2) hint
    push_cast at hz0
    exact hz0
  have hnot_both_zero : ¬ ((q.num : ZMod 2) = 0 ∧ (q.den : ZMod 2) = 0) := by
    rintro ⟨hnum, hden⟩
    have hdvd1 : (2 : ℕ) ∣ q.num.natAbs := by
      rw [← Int.natCast_dvd]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 2).mp hnum
    have hdvd2 : (2 : ℕ) ∣ q.den := by
      rw [← Int.natCast_dvd_natCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (q.den : ℤ) 2).mp hden
    have hdvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdvd1 hdvd2
    rw [q.reduced] at hdvd_gcd
    omega
  have hdec : ∀ x y : ZMod 2, ¬ (x = 0 ∧ y = 0) → x ^ 3 - x * y ^ 2 - y ^ 3 ≠ 0 := by decide
  exact hdec (q.num : ZMod 2) (q.den : ZMod 2) hnot_both_zero hz

/-- The cubic polynomial `X ^ 3 - X - 1 : ℚ[X]` is irreducible over `ℚ`. -/
theorem irreducible_X_cube_sub_X_sub_one_rat :
    Irreducible (Polynomial.X ^ 3 - Polynomial.X - 1 : Polynomial ℚ) := by
  let f : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.X - 1
  have hf_deg : f.natDegree = 3 := by
    have hlow : (-Polynomial.X - 1 : Polynomial ℚ).natDegree <
        (Polynomial.X ^ 3 : Polynomial ℚ).natDegree := by
      rw [Polynomial.natDegree_X_pow 3]
      have h1 : (-Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_neg]; simp
      exact ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 (by simp))).trans_lt (by omega)
    have hsum : f = Polynomial.X ^ 3 + (-Polynomial.X - 1) := by dsimp [f]; ring
    rw [hsum, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlow, Polynomial.natDegree_X_pow 3]
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_deg
  refine ⟨fun hunit ↦ ?_, fun {g h} hgh ↦ ?_⟩
  · have h0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit; omega
  · by_contra hnu
    push Not at hnu
    have hgh' : f = g * h := hgh
    have hg0 : g ≠ 0 := fun h0 ↦ hf_ne (by rw [hgh', h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 ↦ hf_ne (by rw [hgh', h0, mul_zero])
    have hdeg_mul : g.natDegree + h.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hf_deg]
    have hg_pos : 0 < g.natDegree := by
      by_contra h0
      have hle : g.degree ≤ 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp (by omega)
      have hge : 0 ≤ g.degree := Polynomial.zero_le_degree_iff.mpr hg0
      exact hnu.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr (le_antisymm hle hge))
    have hh_pos : 0 < h.natDegree := by
      by_contra h0
      have hle : h.degree ≤ 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp (by omega)
      have hge : 0 ≤ h.degree := Polynomial.zero_le_degree_iff.mpr hh0
      exact hnu.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr (le_antisymm hle hge))
    rcases (by omega : g.natDegree = 1 ∨ h.natDegree = 1) with hg1 | hh1
    · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_natDegree_eq_one hg1
      exact not_isRoot_X_cube_sub_X_sub_one_rat q (by simpa [f, hgh] using Or.inl hq)
    · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_natDegree_eq_one hh1
      exact not_isRoot_X_cube_sub_X_sub_one_rat q (by simpa [f, hgh] using Or.inr hq)

/-- Over `ℚ`, `OfMatrix (example8Matrix ℚ)` admits no codimension-one subalgebra of the form
`codimOneSubspace b 1 2 v` for `v ∈ span {b 1, b 2}`. -/
theorem not_exists_codimOneSubspace_example8Matrix_pair12 :
    let b := stdBasis (example8Matrix ℚ)
    ¬ ∃ (U : NonUnitalSubalgebra ℚ (OfMatrix (example8Matrix ℚ)))
        (v : OfMatrix (example8Matrix ℚ)),
        IsCodimOneSubalgebra U ∧ v ∈ Submodule.span ℚ {b 1, b 2} ∧
          U.toSubmodule = codimOneSubspace b 1 2 v := by
  dsimp only
  let M := example8Matrix ℚ
  let b := stdBasis M
  rintro ⟨U, v, hU, hv, hU_eq⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    have : Module.Finite ℚ (OfMatrix M) := Module.Finite.of_basis b
    have hq := Submodule.finrank_quotient_add_finrank U.toSubmodule
    rw [isCodimOneSubalgebra_iff.mp hU, Module.finrank_eq_card_basis b, Fintype.card_fin] at hq
    have hle : Module.finrank ℚ U.toSubmodule ≤ 1 := by
      rw [hU_eq, codimOneSubspace_def]
      have himg : (b '' {i : Fin 3 | i ≠ 1 ∧ i ≠ 2}) ∪ {0} = {b 0, 0} := by
        ext x
        simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Set.mem_insert_iff]
        constructor
        · rintro (⟨i, ⟨hi1, hi2⟩, rfl⟩ | rfl)
          · exact Or.inl (congrArg b (by omega))
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨0, by decide, rfl⟩
          · exact Or.inr rfl
      rw [himg, Set.pair_comm, Submodule.span_insert_zero]
      exact finrank_span_le_card _ |>.trans (by simp)
    omega
  have hrank : (codimOneSubmatrix b 1 2).rank = 0 := by
    rw [rank_codimOneSubmatrix_eq_zero_iff]
    intro i hi1 hi2
    have hi0 : i = 0 := by omega
    subst hi0
    rw [structureMatrix_stdBasis]
    simp [M]
  rcases (exists_codimOneSubspace_of_rank_eq_zero_iff b (isNaturalBasis_stdBasis M)
      (by decide) hrank U.toSubmodule).mp ⟨U, v, hU, hv, hv0, rfl, hU_eq⟩ with
    ⟨lam, hlam, _⟩ | ⟨h12, _⟩ | ⟨h21, _⟩
  · rw [structureMatrix_stdBasis] at hlam
    have hroot : (Polynomial.X ^ 3 - Polynomial.X - 1 : Polynomial ℚ).IsRoot (lam : ℚ) := by
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      have hlam' : (lam : ℚ) ^ 3 - (lam : ℚ) - 1 = 0 := by
        have : (1 : ℚ) * (lam : ℚ) ^ 3 - (0 : ℚ) * (lam : ℚ) ^ 2 +
            (-1 : ℚ) * (lam : ℚ) - (1 : ℚ) = 0 := by
          simpa [M] using hlam
        linear_combination this
      exact hlam'
    exact not_isRoot_X_cube_sub_X_sub_one_rat (lam : ℚ) hroot
  · rw [structureMatrix_stdBasis] at h12; simp [M] at h12
  · rw [structureMatrix_stdBasis] at h21; simp [M] at h21

/-- Over `ℚ`, the cubic compatibility condition for `(0, 2)` fails at `i = 1` (`3 ≠ 0`). -/
theorem example8Matrix_not_cubic_pair02 :
    let b := stdBasis (example8Matrix ℚ)
    structureMatrix b 1 0 ^ 2 * structureMatrix b 1 2 * structureMatrix b 0 0 +
        structureMatrix b 1 2 ^ 3 * structureMatrix b 2 0 ≠
      structureMatrix b 1 0 ^ 3 * structureMatrix b 0 2 +
        structureMatrix b 1 0 * structureMatrix b 1 2 ^ 2 * structureMatrix b 2 2 := by
  dsimp only
  rw [structureMatrix_stdBasis]
  norm_num

/-- Over `ℚ`, the cubic compatibility condition for `(0, 1)` fails at `i = 2` (`5 ≠ -2`). -/
theorem example8Matrix_not_cubic_pair01 :
    let b := stdBasis (example8Matrix ℚ)
    structureMatrix b 2 0 ^ 2 * structureMatrix b 2 1 * structureMatrix b 0 0 +
        structureMatrix b 2 1 ^ 3 * structureMatrix b 1 0 ≠
      structureMatrix b 2 0 ^ 3 * structureMatrix b 0 1 +
        structureMatrix b 2 0 * structureMatrix b 2 1 ^ 2 * structureMatrix b 1 1 := by
  dsimp only
  rw [structureMatrix_stdBasis]
  norm_num

/-- Over `ℚ`, `OfMatrix (example8Matrix ℚ)` admits no codimension-one non-unital subalgebra. -/
theorem not_exists_isCodimOneSubalgebra_example8Matrix :
    ¬ ∃ U : NonUnitalSubalgebra ℚ (OfMatrix (example8Matrix ℚ)), IsCodimOneSubalgebra U := by
  rintro ⟨U, hU⟩
  let b := stdBasis (example8Matrix ℚ)
  have hdim := (isCodimOneSubalgebra_iff_finrank_add_one b U).mp hU
  obtain ⟨p, q, v, hpq, hv, _, hU_eq⟩ :=
    exists_lt_span_diff_pair_union_singleton_of_finrank_add_one b (isNaturalBasis_stdBasis _)
      (isPerfect_ofMatrix_example8Matrix ℚ) (by decide) hdim
  rw [← codimOneSubspace_def] at hU_eq
  fin_cases p <;> fin_cases q <;> try exact absurd hpq (by decide)
  · exact example8Matrix_not_cubic_pair01
      (structureMatrix_cubic_of_codimOneSubspace b (isNaturalBasis_stdBasis _) hpq.ne hv
        ⟨U, hU_eq⟩ 2 (by decide) (by decide))
  · exact example8Matrix_not_cubic_pair02
      (structureMatrix_cubic_of_codimOneSubspace b (isNaturalBasis_stdBasis _) hpq.ne hv
        ⟨U, hU_eq⟩ 1 (by decide) (by decide))
  · exact not_exists_codimOneSubspace_example8Matrix_pair12 ⟨U, v, hU, hv, hU_eq⟩

/-- Over `ℚ`, `OfMatrix (example8Matrix ℚ)` admits no `2`-dimensional non-unital subalgebra. -/
theorem not_exists_finrank_eq_two_subalgebra_example8Matrix :
    ¬ ∃ U : NonUnitalSubalgebra ℚ (OfMatrix (example8Matrix ℚ)), Module.finrank ℚ U = 2 := by
  rintro ⟨U, hdim⟩
  have hcodim : IsCodimOneSubalgebra U :=
    (isCodimOneSubalgebra_iff_finrank_add_one (stdBasis (example8Matrix ℚ)) U).mpr (by simp [hdim])
  exact not_exists_isCodimOneSubalgebra_example8Matrix ⟨U, hcodim⟩

/-- Base-change contrast over `ℝ`: `OfMatrix (example8Matrix ℝ)` admits a genuine non-coordinate
codimension-one evolution subalgebra `codimOneSubspace b 1 2 v` avoiding both `b 1` and `b 2`. -/
theorem exists_isCodimOneSubalgebra_example8Matrix_real :
    let b := stdBasis (example8Matrix ℝ)
    ∃ (U : NonUnitalSubalgebra ℝ (OfMatrix (example8Matrix ℝ)))
        (v : OfMatrix (example8Matrix ℝ)),
      IsCodimOneSubalgebra U ∧ v ∈ Submodule.span ℝ {b 1, b 2} ∧ v ≠ 0 ∧
        U.toSubmodule = codimOneSubspace b 1 2 v ∧ IsEvolutionAlgebra ℝ U ∧
        b 1 ∉ U ∧ b 2 ∉ U := by
  dsimp only
  let M := example8Matrix ℝ
  let b := stdBasis M
  have hb := isNaturalBasis_stdBasis M
  obtain ⟨U, v, hU, hv, hv0, hU_eq⟩ :=
    (exists_codimOneSubspace_iff_cubic_real b hb (Fintype.card_fin 3) (p := 1) (q := 2)
      (by decide)).mpr (example8Matrix_cubic_pair12 ℝ)
  have : Module.Finite ℝ (OfMatrix M) := Module.Finite.of_basis b
  have hevo_U : IsEvolutionAlgebra ℝ U :=
    isEvolutionAlgebra_subalgebra_of_isPerfect
      (IsEvolutionAlgebra.of_basis b hb) (isPerfect_ofMatrix_example8Matrix ℝ) U
  have hv_mem := hv
  rw [Submodule.mem_span_pair] at hv
  obtain ⟨α, β, hαβ_eq⟩ := hv
  have hv_eq : v = α • b 1 + β • b 2 := hαβ_eq.symm
  subst hv_eq
  have hcubic :=
    ((exists_subalgebra_codimOneSubspace_iff b hb (p := 1) (q := 2) (by decide)).mp ⟨U, hU_eq⟩).2
  rw [structureMatrix_stdBasis] at hcubic
  have hcubic' : -α ^ 2 * β + β ^ 3 = α ^ 3 := by
    simpa [M] using hcubic
  have hb1_not : b 1 ∉ U := by
    intro hmem
    rw [← NonUnitalSubalgebra.mem_toSubmodule, hU_eq,
      mem_codimOneSubspace_iff b (p := 1) (q := 2) (by decide)] at hmem
    obtain ⟨c, hc1, hc2⟩ := hmem
    have h1 : (1 : ℝ) = c * α := by simpa [b, Module.Basis.repr_self] using hc1
    have h2 : (0 : ℝ) = c * β := by simpa [b, Module.Basis.repr_self] using hc2
    have hc0 : c ≠ 0 := by intro h0; simp [h0] at h1
    have hβ0 : β = 0 := (mul_eq_zero.mp h2.symm).resolve_left hc0
    subst hβ0
    ring_nf at hcubic'
    have hα0 : α = 0 := eq_zero_of_pow_eq_zero hcubic'.symm
    simp [hα0] at h1
  have hb2_not : b 2 ∉ U := by
    intro hmem
    rw [← NonUnitalSubalgebra.mem_toSubmodule, hU_eq,
      mem_codimOneSubspace_iff b (p := 1) (q := 2) (by decide)] at hmem
    obtain ⟨c, hc1, hc2⟩ := hmem
    have h1 : (0 : ℝ) = c * α := by simpa [b, Module.Basis.repr_self] using hc1
    have h2 : (1 : ℝ) = c * β := by simpa [b, Module.Basis.repr_self] using hc2
    have hc0 : c ≠ 0 := by intro h0; simp [h0] at h2
    have hα0 : α = 0 := (mul_eq_zero.mp h1.symm).resolve_left hc0
    subst hα0
    ring_nf at hcubic'
    have hβ0 : β = 0 := eq_zero_of_pow_eq_zero hcubic'
    simp [hβ0] at h2
  exact ⟨U, α • b 1 + β • b 2, hU, hv_mem, hv0, hU_eq, hevo_U, hb1_not, hb2_not⟩

end FieldDependence

/-! ### 2. Dimension-dependence counterexample and characteristic-3 rank-drop case -/

section DimensionDependence

/-- Unimodular `4 × 4` structure matrix over `R` with rows `(1, 0, 1, 2)`, `(0, 0, 1, -1)`,
`(0, 0, -3, 2)`, `(0, 1, 1, 0)`. -/
def example9Matrix (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 2 => 1
    | 0, 3 => 2
    | 1, 2 => 1
    | 1, 3 => -1
    | 2, 2 => -3
    | 2, 3 => 2
    | 3, 1 => 1
    | 3, 2 => 1
    | _, _ => 0

theorem example9Matrix_def (R : Type*) [CommRing R] :
    example9Matrix R =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 1
        | 0, 2 => 1
        | 0, 3 => 2
        | 1, 2 => 1
        | 1, 3 => -1
        | 2, 2 => -3
        | 2, 3 => 2
        | 3, 1 => 1
        | 3, 2 => 1
        | _, _ => 0 := rfl

@[simp, grind =]
theorem example9Matrix_apply (R : Type*) [CommRing R] (i j : Fin 4) :
    example9Matrix R i j =
      match i.val, j.val with
      | 0, 0 => 1
      | 0, 2 => 1
      | 0, 3 => 2
      | 1, 2 => 1
      | 1, 3 => -1
      | 2, 2 => -3
      | 2, 3 => 2
      | 3, 1 => 1
      | 3, 2 => 1
      | _, _ => 0 := rfl

/-- The determinant of `example9Matrix R` is `-1`. -/
theorem det_example9Matrix (R : Type*) [CommRing R] : (example9Matrix R).det = -1 := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three]
  ring

/-- Over any field `K`, `OfMatrix (example9Matrix K)` is a perfect (regular) evolution algebra. -/
theorem isPerfect_ofMatrix_example9Matrix (K : Type*) [Field K] :
    NonAssocAlgebra.IsPerfect K (OfMatrix (example9Matrix K)) := by
  rw [isPerfect_ofMatrix_iff_det_ne_zero, det_example9Matrix]
  exact neg_ne_zero.mpr one_ne_zero

/-- For any `4`-dimensional algebra whose last two structure-matrix columns agree with
`example9Matrix K`, the cubic compatibility relation holds for `(2, 3)` over every field `K`. -/
theorem example9_cubic_pair23 {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (b : Module.Basis (Fin 4) K A)
    (hcol2 : ∀ i : Fin 4, structureMatrix b i 2 = example9Matrix K i 2)
    (hcol3 : ∀ i : Fin 4, structureMatrix b i 3 = example9Matrix K i 3) :
    ∀ i : Fin 4, i ≠ 2 → i ≠ 3 →
      structureMatrix b i 2 ^ 2 * structureMatrix b i 3 * structureMatrix b 2 2 +
          structureMatrix b i 3 ^ 3 * structureMatrix b 3 2 =
        structureMatrix b i 2 ^ 3 * structureMatrix b 2 3 +
          structureMatrix b i 2 * structureMatrix b i 3 ^ 2 * structureMatrix b 3 3 := by
  intro i hi2 hi3
  rw [hcol2 2, hcol2 3, hcol3 2, hcol3 3, hcol2 i, hcol3 i]
  fin_cases i
  · norm_num
  · norm_num
  · exact absurd rfl hi2
  · exact absurd rfl hi3

private def fin2EquivNot23 : Fin 2 ≃ {i : Fin 4 // i ≠ 2 ∧ i ≠ 3} where
  toFun j := if j = 0 then ⟨0, by decide, by decide⟩ else ⟨1, by decide, by decide⟩
  invFun i := if i.1 = 0 then 0 else 1
  left_inv j := by revert j; decide
  right_inv i := by revert i; decide

/-- For any `4`-dimensional algebra whose last two structure-matrix columns agree with
`example9Matrix K`, `(codimOneSubmatrix b 2 3).rank = 2 ↔ (3 : K) ≠ 0`. -/
theorem rank_codimOneSubmatrix_example9_eq_two_iff
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (b : Module.Basis (Fin 4) K A)
    (hcol2 : ∀ i : Fin 4, structureMatrix b i 2 = example9Matrix K i 2)
    (hcol3 : ∀ i : Fin 4, structureMatrix b i 3 = example9Matrix K i 3) :
    (codimOneSubmatrix b 2 3).rank = 2 ↔ (3 : K) ≠ 0 := by
  let N : Matrix (Fin 2) (Fin 2) K := (codimOneSubmatrix b 2 3).submatrix fin2EquivNot23 id
  have hrank_eq : (codimOneSubmatrix b 2 3).rank = N.rank :=
    (Matrix.rank_submatrix (codimOneSubmatrix b 2 3) fin2EquivNot23 (Equiv.refl (Fin 2))).symm
  have hN00 : N 0 0 = 1 := by
    change codimOneSubmatrix b 2 3 ⟨0, by decide, by decide⟩ 0 = 1
    rw [codimOneSubmatrix_zero, hcol2]; simp
  have hN01 : N 0 1 = 2 := by
    change codimOneSubmatrix b 2 3 ⟨0, by decide, by decide⟩ 1 = 2
    rw [codimOneSubmatrix_one, hcol3]; simp
  have hN10 : N 1 0 = 1 := by
    change codimOneSubmatrix b 2 3 ⟨1, by decide, by decide⟩ 0 = 1
    rw [codimOneSubmatrix_zero, hcol2]; simp
  have hN11 : N 1 1 = -1 := by
    change codimOneSubmatrix b 2 3 ⟨1, by decide, by decide⟩ 1 = -1
    rw [codimOneSubmatrix_one, hcol3]; simp
  rw [hrank_eq]
  constructor
  · intro hrank h3
    have hrow_eq : N.row 1 = N.row 0 := by
      rw [funext_iff, Fin.forall_fin_two]
      exact ⟨by simp [hN00, hN10], by
        simp only [Matrix.row_apply, hN11, hN01]
        linear_combination -h3⟩
    have hle : Submodule.span K (Set.range N.row) ≤ Submodule.span K {N.row 0} := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Submodule.subset_span rfl
      · change N.row 1 ∈ _; rw [hrow_eq]; exact Submodule.subset_span rfl
    have : Module.Finite K (Fin 2 → K) := Module.Finite.pi
    have hle1 : N.rank ≤ 1 := by
      rw [Matrix.rank_eq_finrank_span_row]
      exact (Submodule.finrank_mono hle).trans (finrank_span_le_card _)
    omega
  · intro h3
    have hdet : N.det ≠ 0 := by
      rw [Matrix.det_fin_two, hN00, hN11, hN01, hN10]
      intro h0
      apply h3
      linear_combination -h0
    exact (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin 2)

/-- When `(3 : K) ≠ 0`, any `4`-dimensional evolution algebra whose last two structure-matrix
columns match `example9Matrix K` has `(codimOneSubmatrix b 2 3).rank = 2` and admits no
subalgebra of the form `codimOneSubspace b 2 3 v` for any `v ∈ span {b 2, b 3}`. -/
theorem not_exists_codimOneSubspace_example9_of_three_ne_zero
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 4) K A) (hb : IsNaturalBasis b)
    (hcol2 : ∀ i : Fin 4, structureMatrix b i 2 = example9Matrix K i 2)
    (hcol3 : ∀ i : Fin 4, structureMatrix b i 3 = example9Matrix K i 3) (h3 : (3 : K) ≠ 0) :
    (codimOneSubmatrix b 2 3).rank = 2 ∧
      ¬ ∃ (U : NonUnitalSubalgebra K A) (v : A),
          v ∈ Submodule.span K {b 2, b 3} ∧ U.toSubmodule = codimOneSubspace b 2 3 v := by
  have hrank : (codimOneSubmatrix b 2 3).rank = 2 :=
    (rank_codimOneSubmatrix_example9_eq_two_iff b hcol2 hcol3).mpr h3
  refine ⟨hrank, fun ⟨U, v, hv, hU⟩ ↦ ?_⟩
  have hle := rank_codimOneSubmatrix_le_one_of_codimOneSubspace b hb (by decide) hv ⟨U, hU⟩
  omega

/-- Explicit dimension-three corollary of `not_exists_codimOneSubspace_example9_of_three_ne_zero`
when `(3 : K) ≠ 0`. -/
theorem not_exists_finrank_eq_three_codimOneSubspace_example9_of_three_ne_zero
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 4) K A) (hb : IsNaturalBasis b)
    (hcol2 : ∀ i : Fin 4, structureMatrix b i 2 = example9Matrix K i 2)
    (hcol3 : ∀ i : Fin 4, structureMatrix b i 3 = example9Matrix K i 3) (h3 : (3 : K) ≠ 0) :
    ¬ ∃ (U : NonUnitalSubalgebra K A) (v : A),
        Module.finrank K U = 3 ∧ v ∈ Submodule.span K {b 2, b 3} ∧
          U.toSubmodule = codimOneSubspace b 2 3 v := by
  rintro ⟨U, v, _, hv, hU⟩
  exact (not_exists_codimOneSubspace_example9_of_three_ne_zero b hb hcol2 hcol3 h3).2
    ⟨U, v, hv, hU⟩

/-- Characteristic-`3` disproof: over `ZMod 3`, `OfMatrix (example9Matrix (ZMod 3))` is a
four-dimensional regular evolution algebra whose submatrix `codimOneSubmatrix b 2 3` has rank `1`,
and `codimOneSubspace b 2 3 (b 2 - b 3)` is a three-dimensional codimension-one subalgebra. -/
theorem exists_codimOneSubspace_example9Matrix_zmod3 :
    let M := example9Matrix (ZMod 3)
    let b := stdBasis M
    NonAssocAlgebra.IsPerfect (ZMod 3) (OfMatrix M) ∧
      (codimOneSubmatrix b 2 3).rank = 1 ∧
      ∃ (U : NonUnitalSubalgebra (ZMod 3) (OfMatrix M)) (v : OfMatrix M),
        Module.finrank (ZMod 3) U = 3 ∧ IsCodimOneSubalgebra U ∧
          v ∈ Submodule.span (ZMod 3) {b 2, b 3} ∧
          U.toSubmodule = codimOneSubspace b 2 3 v := by
  dsimp only
  let M := example9Matrix (ZMod 3)
  let b := stdBasis M
  let r0 : {i : Fin 4 // i ≠ 2 ∧ i ≠ 3} := ⟨0, by decide, by decide⟩
  have hperf := isPerfect_ofMatrix_example9Matrix (ZMod 3)
  have hrank : (codimOneSubmatrix b 2 3).rank = 1 := by
    let w := (codimOneSubmatrix b 2 3).row r0
    have hspan_eq :
        Submodule.span (ZMod 3) (Set.range (codimOneSubmatrix b 2 3).row) =
          Submodule.span (ZMod 3) {w} := by
      refine le_antisymm ?_ (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨r0, rfl⟩))
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      suffices (codimOneSubmatrix b 2 3).row r = w by rw [this]; exact Submodule.subset_span rfl
      rcases r with ⟨i, hi2, hi3⟩
      fin_cases i
      · rfl
      · rw [funext_iff, Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · change codimOneSubmatrix b 2 3 ⟨1, hi2, hi3⟩ 0 = codimOneSubmatrix b 2 3 r0 0
          rw [codimOneSubmatrix_zero, codimOneSubmatrix_zero, structureMatrix_stdBasis]
          rfl
        · change codimOneSubmatrix b 2 3 ⟨1, hi2, hi3⟩ 1 = codimOneSubmatrix b 2 3 r0 1
          rw [codimOneSubmatrix_one, codimOneSubmatrix_one, structureMatrix_stdBasis]
          exact (by decide : example9Matrix (ZMod 3) 1 3 = example9Matrix (ZMod 3) 0 3)
      · exact absurd rfl hi2
      · exact absurd rfl hi3
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have h00 : w 0 = 0 := congrFun h0 0
      change codimOneSubmatrix b 2 3 r0 0 = 0 at h00
      rw [codimOneSubmatrix_zero, structureMatrix_stdBasis] at h00
      simp only [r0, M, example9Matrix_apply, Fin.val_zero] at h00
      exact one_ne_zero h00
    rw [Matrix.rank_eq_finrank_span_row, hspan_eq, finrank_span_singleton hw_ne]
  have hcols : ∀ i : Fin 4, i ≠ 2 → i ≠ 3 →
      ∃ c : ZMod 3, structureMatrix b i 2 = c * 1 ∧ structureMatrix b i 3 = c * (-1) := by
    intro i hi2 hi3
    fin_cases i
    · rw [structureMatrix_stdBasis]
      exact ⟨1, by simp [M],
        by simp only [M, example9Matrix_apply]; exact (by decide : (2 : ZMod 3) = 1 * (-1))⟩
    · rw [structureMatrix_stdBasis]; exact ⟨1, by simp [M], by simp [M]⟩
    · exact absurd rfl hi2
    · exact absurd rfl hi3
  have hcubic : (1 : ZMod 3) ^ 2 * (-1) * structureMatrix b 2 2 +
        (-1 : ZMod 3) ^ 3 * structureMatrix b 3 2 =
      (1 : ZMod 3) ^ 3 * structureMatrix b 2 3 +
        1 * (-1 : ZMod 3) ^ 2 * structureMatrix b 3 3 := by
    rw [structureMatrix_stdBasis]
    simp only [M, example9Matrix_apply]
    decide
  let U := codimOneSubalgebra b (isNaturalBasis_stdBasis M) (p := 2) (q := 3) (by decide)
    1 (-1) hcols hcubic
  have hU : IsCodimOneSubalgebra U :=
    isCodimOneSubalgebra_codimOneSubalgebra b (isNaturalBasis_stdBasis M) (by decide)
      (Or.inl one_ne_zero) hcols hcubic
  have hfin : Module.finrank (ZMod 3) U = 3 := by
    have hdim := (isCodimOneSubalgebra_iff_finrank_add_one b U).mp hU
    simp only [Fintype.card_fin] at hdim
    omega
  have hv_mem : (1 : ZMod 3) • b 2 + (-1 : ZMod 3) • b 3 ∈ Submodule.span (ZMod 3) {b 2, b 3} :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  exact ⟨hperf, hrank, U, (1 : ZMod 3) • b 2 + (-1 : ZMod 3) • b 3, hfin, hU, hv_mem,
    toSubmodule_codimOneSubalgebra b (isNaturalBasis_stdBasis M) (by decide) 1 (-1) hcols hcubic⟩

end DimensionDependence

end Papers.arxiv_2503_07187
