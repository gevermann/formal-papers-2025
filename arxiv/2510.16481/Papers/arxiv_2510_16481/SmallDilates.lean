module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhangi Saraf, Narmada Varadarajan,
   "Integer points in dilates of polytopes", arXiv:2510.16481, https://arxiv.org/abs/2510.16481v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16481.IntegerCharacterization
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Data.Rat.DyadicUnit
import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small and Intermediate Dilates of the Hadamard Polytope

Formalization of the small- and intermediate-dilate bounds (Theorem 1, Cases 1 and 2)
from `arXiv:2510.16481` (`main.tex`, lines 200–206 and 311–366):

1. **Exponent and linear-subspace integer points**: `hadamardExponent`, `hadamardExponent_def`,
   `hadamardExponent_linearSubspacePoint`, characterization `mem_hadamardIntPoints_linear_iff` of
   integer points containing `0` in their vertex support, and sum closure
   `sum_mem_hadamardIntPoints` in `hadamardIntPoints m d`.
2. **Dyadic uniqueness and sum injectivity**: `dyadic_finset_sum_zpow_injective` via
   `Rat.dyadicSeqEval_injective_of_pairwise`, and `eq_of_sum_eq_of_injOn_hadamardExponent`
   showing that distinct `d`-sets of linear-subspace integer points with distinct exponents have
   distinct sums (`main.tex`, lines 322–360).
3. **Case 1 (small dilates, `main.tex:205, 312–360`)**: explicit exponent slice `case1Exp`,
   counting via `Submodule.card_finrank_eq` and `natCast_pow_mul_sub_le_qBinom`, yielding
   `thm1_case1_small_dilates` (`Real.logb 2`) and `thm1_case1_small_dilates_log` (`Real.log`).
4. **Case 2 (intermediate dilates, `main.tex:206, 360–366`)**: monotonicity reduction to Case 1
   yielding `thm1_case2_intermediate_dilates` (`Real.logb 2`) and
   `thm1_case2_intermediate_dilates_log` (`Real.log`).
5. **Joint non-vacuity witnesses**: `case1_witness_hypotheses`, `case1_witness_bound`,
   `case2_witness_hypotheses`, and `case2_witness_bound`.

## Main declarations

- `Papers.arxiv_2510_16481.hadamardExponent`, `Papers.arxiv_2510_16481.hadamardExponent_def`,
  `Papers.arxiv_2510_16481.hadamardExponent_linearSubspacePoint`
- `Papers.arxiv_2510_16481.mem_hadamardIntPoints_linear_iff`,
  `Papers.arxiv_2510_16481.sum_mem_hadamardIntPoints`
- `Papers.arxiv_2510_16481.dyadic_finset_sum_zpow_injective`,
  `Papers.arxiv_2510_16481.eq_of_sum_eq_of_injOn_hadamardExponent`
- `Papers.arxiv_2510_16481.case1Exp`, `Papers.arxiv_2510_16481.case1Exp_def`,
  `Papers.arxiv_2510_16481.case1Exp_bounds`,
  `Papers.arxiv_2510_16481.thm1_case1_small_dilates`,
  `Papers.arxiv_2510_16481.thm1_case1_small_dilates_log`
- `Papers.arxiv_2510_16481.thm1_case2_intermediate_dilates`,
  `Papers.arxiv_2510_16481.thm1_case2_intermediate_dilates_log`
- `Papers.arxiv_2510_16481.case1_witness_hypotheses`,
  `Papers.arxiv_2510_16481.case1_witness_bound`,
  `Papers.arxiv_2510_16481.case2_witness_hypotheses`,
  `Papers.arxiv_2510_16481.case2_witness_bound`

## Source correspondence

`main.tex`, Section 2, lines 200–206 (Theorem 1, Cases 1–2)
and lines 311–366 (exponent definition, dyadic uniqueness, sum injectivity, and Case 1–2 proofs).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16481

open Set Finset
open scoped Pointwise InnerProductSpace

private lemma f2_add_eq_zero_iff'' {m : ℕ} (a b : Fin m → ZMod 2) : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg]
  simp [funext_iff, ZMod.neg_eq_self_mod_two]

/-! ### Exponent and linear-subspace integer points -/

section ExponentAndLinearPoints

/-- The Hadamard exponent $\exp(v) = \dim(\mathrm{supp}(v)^\perp)$ of a vector
$v \in \mathbb{R}^{2^m}$ (`main.tex`, line 317). -/
@[nolint defsWithUnderscore]
noncomputable def hadamardExponent (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) (dotOrthogonal (Submodule.span (ZMod 2) (coordSupp v)))

/-- Definitional unfolding of `hadamardExponent`. -/
theorem hadamardExponent_def (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) :
    hadamardExponent m v =
      Module.finrank (ZMod 2) (dotOrthogonal (Submodule.span (ZMod 2) (coordSupp v))) :=
  by rfl

/-- The Hadamard exponent of `linearSubspacePoint W` equals `Module.finrank (ZMod 2) W`. -/
@[simp]
theorem hadamardExponent_linearSubspacePoint (m : ℕ)
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    hadamardExponent m (linearSubspacePoint W) = Module.finrank (ZMod 2) W := by
  rw [hadamardExponent_def, coordSupp_linearSubspacePoint, Submodule.span_eq,
    dotOrthogonal_dotOrthogonal]

/-- An integer point `v ∈ hadamardIntPoints m 1` has `0 ∈ vertexSupp m v` if and only if
`v = linearSubspacePoint W` for some linear subspace `W ≤ (Fin m → ZMod 2)`. -/
theorem mem_hadamardIntPoints_linear_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)}
    (hv : v ∈ hadamardIntPoints m 1) :
    (0 : Fin m → ZMod 2) ∈ vertexSupp m v ↔
      ∃ W : Submodule (ZMod 2) (Fin m → ZMod 2), v = linearSubspacePoint W := by
  classical
  constructor
  · intro h0
    obtain ⟨U, -, b, hT, -⟩ := prop1_integer_points_characterization hv
    have h0_mem : (0 : Fin m → ZMod 2) ∈ (fun c ↦ c + b) '' (dotOrthogonal U : Set _) := by
      rwa [← hT]
    obtain ⟨x, hxU, hxb⟩ := h0_mem
    have hbx : b = x := (f2_add_eq_zero_iff'' x b).mp hxb |>.symm
    have hbU : b ∈ dotOrthogonal U := hbx ▸ hxU
    let W := dotOrthogonal U
    have hsupp : (W.toAffineSubspace : Set (Fin m → ZMod 2)) = vertexSupp m v := by
      rw [Submodule.coe_toAffineSubspace, hT]
      ext c
      simp only [SetLike.mem_coe, Set.mem_image]
      constructor
      · intro hc
        refine ⟨c + b, W.add_mem hc hbU, ?_⟩
        rw [add_assoc, (f2_add_eq_zero_iff'' b b).mpr rfl, add_zero]
      · rintro ⟨y, hy, rfl⟩
        exact W.add_mem hy hbU
    refine ⟨W, ?_⟩
    rw [linearSubspacePoint_def]
    exact (affineSubspacePoint_eq_of_mem_hadamardIntPoints hv ⟨0, W.zero_mem⟩ hsupp).symm
  · rintro ⟨W, rfl⟩
    rw [vertexSupp_linearSubspacePoint]
    exact W.zero_mem

/-- The sum of `d` integer points in `hadamardIntPoints m 1` is an integer point in
`hadamardIntPoints m d`. -/
theorem sum_mem_hadamardIntPoints {m d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin m → ZMod 2))} (hcard : S.card = d)
    (hS : ∀ v ∈ S, v ∈ hadamardIntPoints m 1) :
    ∑ v ∈ S, v ∈ hadamardIntPoints m d := by
  rw [mem_hadamardIntPoints_iff]
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS0
      rw [Finset.sum_empty, Nat.cast_zero]
      exact ⟨hadamardCol m 0, hadamardCol_mem_hadamardPolytope m 0, zero_smul ℝ _⟩
    · have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hconv_mem : ((d : ℝ)⁻¹ • ∑ v ∈ S, v) ∈ hadamardPolytope m := by
        rw [Finset.smul_sum]
        refine (convex_hadamardPolytope m).sum_mem
          (fun _ _ ↦ inv_nonneg.mpr hd_real_pos.le) ?_ (fun v hv ↦ ?_)
        · rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hd_real_pos.ne']
        · simpa using (mem_hadamardIntPoints_iff.mp (hS v hv)).1
      refine ⟨(d : ℝ)⁻¹ • ∑ v ∈ S, v, hconv_mem, ?_⟩
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ hd_real_pos.ne', one_smul]
  · refine Finset.sum_induction _ (fun x ↦ x ∈ intLattice (Fin m → ZMod 2))
      (fun u v hu hv ↦ ?_) (mem_intLattice_iff.mpr fun _ ↦ ⟨0, by simp⟩)
      (fun v hv ↦ (mem_hadamardIntPoints_iff.mp (hS v hv)).2)
    rw [mem_intLattice_iff] at hu hv ⊢
    intro a
    obtain ⟨k₁, hk₁⟩ := hu a
    obtain ⟨k₂, hk₂⟩ := hv a
    exact ⟨k₁ + k₂, by simp [hk₁, hk₂]⟩

end ExponentAndLinearPoints

/-! ### Dyadic binary uniqueness and injectivity of sums -/

section DyadicUniquenessAndInjectivity

/-- Uniqueness of finite sums of distinct negative integer powers of `2`:
if `∑ k ∈ E₁, (2 : ℝ) ^ (-(k : ℤ)) = ∑ k ∈ E₂, (2 : ℝ) ^ (-(k : ℤ))`, then `E₁ = E₂`. -/
theorem dyadic_finset_sum_zpow_injective {E₁ E₂ : Finset ℕ}
    (h : (∑ k ∈ E₁, (2 : ℝ) ^ (-(k : ℤ))) = ∑ k ∈ E₂, (2 : ℝ) ^ (-(k : ℤ))) :
    E₁ = E₂ := by
  have hq_eq : (∑ k ∈ E₁, (2 : ℚ) ^ (-(k : ℤ))) = ∑ k ∈ E₂, (2 : ℚ) ^ (-(k : ℤ)) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact h
  have hsum_sort : ∀ E : Finset ℕ,
      Rat.dyadicSeqEval E.sort = ∑ k ∈ E, (2 : ℚ) ^ (-(k : ℤ)) := fun E ↦ by
    rw [Rat.dyadicSeqEval_eq_sum_zpow]
    have hval : (E.sort : Multiset ℕ) = E.val := Finset.sort_eq E (· ≤ ·)
    change (E.sort.map fun n : ℕ ↦ (2 : ℚ) ^ (-(n : ℤ))).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hval]
    rfl
  have hs₁ : E₁.sort.Pairwise (· < ·) := E₁.sortedLT_sort.pairwise
  have hs₂ : E₂.sort.Pairwise (· < ·) := E₂.sortedLT_sort.pairwise
  have hsort_eq : E₁.sort = E₂.sort :=
    Rat.dyadicSeqEval_injective_of_pairwise hs₁ hs₂ (by rw [hsum_sort E₁, hsum_sort E₂, hq_eq])
  ext k
  rw [← Finset.mem_sort (r := (· ≤ ·)), hsort_eq, Finset.mem_sort]

private lemma vertexCoeff_sum {m : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin m → ZMod 2))) (c : Fin m → ZMod 2) :
    vertexCoeff m (∑ v ∈ S, v) c = ∑ v ∈ S, vertexCoeff m v c := by
  have hsum : ∑ v ∈ S, v =
      ∑ a : Fin m → ZMod 2, (∑ v ∈ S, vertexCoeff m v a) • hadamardCol m a := by
    calc ∑ v ∈ S, v
        = ∑ v ∈ S, ∑ a : Fin m → ZMod 2, vertexCoeff m v a • hadamardCol m a :=
          Finset.sum_congr rfl fun v _ ↦ eq_sum_vertexCoeff_smul_hadamardCol m v
      _ = ∑ a : Fin m → ZMod 2, ∑ v ∈ S, vertexCoeff m v a • hadamardCol m a :=
          Finset.sum_comm
      _ = ∑ a : Fin m → ZMod 2, (∑ v ∈ S, vertexCoeff m v a) • hadamardCol m a :=
          Finset.sum_congr rfl fun a _ ↦ (Finset.sum_smul).symm
  exact vertexCoeff_eq_of_eq_sum hsum c

private lemma vertexCoeff_of_linearSubspacePoint {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m → ZMod 2)} (hv : v ∈ hadamardIntPoints m 1)
    (h0 : (0 : Fin m → ZMod 2) ∈ vertexSupp m v) (a : Fin m → ZMod 2)
    [Decidable (a ∈ vertexSupp m v)] :
    vertexCoeff m v a =
      if a ∈ vertexSupp m v then (2 : ℝ) ^ (-(hadamardExponent m v : ℤ)) else 0 := by
  obtain ⟨W, rfl⟩ := (mem_hadamardIntPoints_linear_iff hv).mp h0
  split_ifs with ha
  · have haW : a ∈ W := by rwa [vertexSupp_linearSubspacePoint] at ha
    rw [vertexCoeff_linearSubspacePoint_of_mem W haW, hadamardExponent_linearSubspacePoint,
      zpow_neg, zpow_natCast]
  · have haW : a ∉ W := by rwa [vertexSupp_linearSubspacePoint] at ha
    rw [vertexCoeff_linearSubspacePoint_of_notMem W haW]

private lemma sum_vertexCoeff_eq_sum_image_exp {m : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin m → ZMod 2))}
    (hS : ∀ v ∈ S, v ∈ hadamardIntPoints m 1 ∧ (0 : Fin m → ZMod 2) ∈ vertexSupp m v)
    (hinj : Set.InjOn (hadamardExponent m) (S : Set _)) (a : Fin m → ZMod 2)
    [DecidablePred fun v ↦ a ∈ vertexSupp m v] :
    ∑ v ∈ S, vertexCoeff m v a =
      ∑ k ∈ (S.filter (fun v ↦ a ∈ vertexSupp m v)).image (hadamardExponent m),
        (2 : ℝ) ^ (-(k : ℤ)) := by
  have hterm : ∀ v ∈ S, vertexCoeff m v a =
      if a ∈ vertexSupp m v then (2 : ℝ) ^ (-(hadamardExponent m v : ℤ)) else 0 :=
    fun v hv ↦ vertexCoeff_of_linearSubspacePoint (hS v hv).1 (hS v hv).2 a
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter (p := fun v ↦ a ∈ vertexSupp m v),
    Finset.sum_image (f := fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) (g := hadamardExponent m)]
  intro v₁ hv₁ v₂ hv₂ hEq
  exact hinj (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 hEq

/-- Injectivity of sums (`main.tex`, lines 322–360): if two finite sets `S₁, S₂` of integer points
in `hadamardIntPoints m 1` each contain `0` in their vertex support and have injective
`hadamardExponent m`, and `∑ v ∈ S₁, v = ∑ u ∈ S₂, u`, then `S₁ = S₂`. -/
theorem eq_of_sum_eq_of_injOn_hadamardExponent {m : ℕ}
    {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin m → ZMod 2))}
    (hS₁ : ∀ v ∈ S₁, v ∈ hadamardIntPoints m 1 ∧ (0 : Fin m → ZMod 2) ∈ vertexSupp m v)
    (hS₂ : ∀ u ∈ S₂, u ∈ hadamardIntPoints m 1 ∧ (0 : Fin m → ZMod 2) ∈ vertexSupp m u)
    (hinj₁ : Set.InjOn (hadamardExponent m) (S₁ : Set _))
    (hinj₂ : Set.InjOn (hadamardExponent m) (S₂ : Set _))
    (hsum : ∑ v ∈ S₁, v = ∑ u ∈ S₂, u) :
    S₁ = S₂ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcoeff_eq : ∀ a : Fin m → ZMod 2,
      (S₁.filter (fun v ↦ a ∈ vertexSupp m v)).image (hadamardExponent m) =
        (S₂.filter (fun u ↦ a ∈ vertexSupp m u)).image (hadamardExponent m) := fun a ↦ by
    apply dyadic_finset_sum_zpow_injective
    rw [← sum_vertexCoeff_eq_sum_image_exp hS₁ hinj₁ a,
      ← sum_vertexCoeff_eq_sum_image_exp hS₂ hinj₂ a,
      ← vertexCoeff_sum, ← vertexCoeff_sum, hsum]
  have himg0 : S₁.image (hadamardExponent m) = S₂.image (hadamardExponent m) := by
    have h0 := hcoeff_eq 0
    have hf₁ : S₁.filter (fun v ↦ (0 : Fin m → ZMod 2) ∈ vertexSupp m v) = S₁ :=
      Finset.filter_true_of_mem fun v hv ↦ (hS₁ v hv).2
    have hf₂ : S₂.filter (fun u ↦ (0 : Fin m → ZMod 2) ∈ vertexSupp m u) = S₂ :=
      Finset.filter_true_of_mem fun u hu ↦ (hS₂ u hu).2
    rwa [hf₁, hf₂] at h0
  have hsub : ∀ {A B : Finset (EuclideanSpace ℝ (Fin m → ZMod 2))},
      (∀ v ∈ A, v ∈ hadamardIntPoints m 1 ∧ (0 : Fin m → ZMod 2) ∈ vertexSupp m v) →
      (∀ u ∈ B, u ∈ hadamardIntPoints m 1 ∧ (0 : Fin m → ZMod 2) ∈ vertexSupp m u) →
      Set.InjOn (hadamardExponent m) (B : Set _) →
      (∀ a : Fin m → ZMod 2,
        (A.filter (fun v ↦ a ∈ vertexSupp m v)).image (hadamardExponent m) =
          (B.filter (fun u ↦ a ∈ vertexSupp m u)).image (hadamardExponent m)) →
      A.image (hadamardExponent m) = B.image (hadamardExponent m) →
      A ⊆ B := by
    intro A B hA hB hinjB hca himgAB v hvA
    have hexp_mem : hadamardExponent m v ∈ B.image (hadamardExponent m) := by
      rw [← himgAB]
      exact Finset.mem_image_of_mem _ hvA
    obtain ⟨u, huB, hu_exp⟩ := Finset.mem_image.mp hexp_mem
    by_cases hvu : v = u
    · exact hvu ▸ huB
    · exfalso
      obtain ⟨W₁, rfl⟩ := (mem_hadamardIntPoints_linear_iff (hA v hvA).1).mp (hA v hvA).2
      obtain ⟨W₂, rfl⟩ := (mem_hadamardIntPoints_linear_iff (hB u huB).1).mp (hB u huB).2
      have hW_ne : W₁ ≠ W₂ := fun hEq ↦ hvu (congrArg linearSubspacePoint hEq)
      have hdim_eq : Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) W₂ := by
        simpa [hadamardExponent_linearSubspacePoint] using hu_exp.symm
      have hnot_le : ¬ W₁ ≤ W₂ := fun hle ↦
        hW_ne (Submodule.eq_of_le_of_finrank_eq hle hdim_eq)
      rw [IsConcreteLE.le_iff] at hnot_le
      push Not at hnot_le
      obtain ⟨a, ha₁, ha₂⟩ := hnot_le
      have ha_v : a ∈ vertexSupp m (linearSubspacePoint W₁) := by
        rw [vertexSupp_linearSubspacePoint]; exact ha₁
      have ha_u : a ∉ vertexSupp m (linearSubspacePoint W₂) := by
        rw [vertexSupp_linearSubspacePoint]; exact ha₂
      have hk_mem : hadamardExponent m (linearSubspacePoint W₁) ∈
          (B.filter (fun y ↦ a ∈ vertexSupp m y)).image (hadamardExponent m) := by
        rw [← hca a]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hvA, ha_v⟩)
      obtain ⟨y, hyB, hy_exp⟩ := Finset.mem_image.mp hk_mem
      obtain ⟨hy_mem, hy_supp⟩ := Finset.mem_filter.mp hyB
      have hyu : y = linearSubspacePoint W₂ := hinjB hy_mem huB (hy_exp.trans hu_exp.symm)
      exact ha_u (hyu ▸ hy_supp)
  exact Finset.Subset.antisymm
    (hsub hS₁ hS₂ hinj₂ hcoeff_eq himg0)
    (hsub hS₂ hS₁ hinj₁ (fun a ↦ (hcoeff_eq a).symm) himg0.symm)

end DyadicUniquenessAndInjectivity

/-! ### Small dilates (Theorem 1, Case 1: `main.tex`, lines 205 and 312–360) -/

section Case1SmallDilates

private lemma logb_two_pow_nat (m : ℕ) : Real.logb 2 (2 ^ m) = (m : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Explicit exponent sequence `k_j = (m + 2 - d) / 2 + j` for `j : Fin d` used in the Case 1
subspace family (`main.tex`, line 325). -/
@[nolint defsWithUnderscore]
def case1Exp (m d : ℕ) (j : Fin d) : ℕ := (m + 2 - d) / 2 + j.1

/-- Definitional unfolding of `case1Exp`. -/
theorem case1Exp_def (m d : ℕ) (j : Fin d) :
    case1Exp m d j = (m + 2 - d) / 2 + j.1 := by rfl

private lemma case1Exp_injective (m d : ℕ) : Function.Injective (case1Exp m d) := by
  intro j₁ j₂ hEq
  rw [case1Exp_def, case1Exp_def] at hEq
  exact Fin.ext (Nat.add_left_cancel hEq)

/-- Bounds on `case1Exp m d j` for `1 ≤ d` and `4 * d ≤ m`:
`(m : ℝ) / 2 - d < k_j < (m : ℝ) / 2 + d`, `k_j ≤ m`, and
`(3 / 16 : ℝ) * m ^ 2 ≤ (k_j : ℝ) * (m - k_j : ℝ)`. -/
theorem case1Exp_bounds {m d : ℕ} (hd1 : 1 ≤ d) (hdm : 4 * d ≤ m) (j : Fin d) :
    case1Exp m d j ≤ m ∧
      ((m : ℝ) / 2 - (d : ℝ) < (case1Exp m d j : ℝ) ∧
        (case1Exp m d j : ℝ) < (m : ℝ) / 2 + (d : ℝ)) ∧
      (3 / 16 : ℝ) * (m : ℝ) ^ 2 ≤
        (case1Exp m d j : ℝ) * ((m : ℝ) - (case1Exp m d j : ℝ)) := by
  have hj : j.1 < d := j.isLt
  have hk_def : case1Exp m d j = (m + 2 - d) / 2 + j.1 := case1Exp_def m d j
  have h4k_lo : m ≤ 4 * case1Exp m d j := by rw [hk_def]; omega
  have h4k_hi : 4 * case1Exp m d j ≤ 3 * m := by rw [hk_def]; omega
  have hk_le : case1Exp m d j ≤ m := by omega
  have h2k_lo : m + 1 < 2 * case1Exp m d j + 2 * d := by rw [hk_def]; omega
  have h2k_hi : 2 * case1Exp m d j < m + 2 * d := by rw [hk_def]; omega
  have hnat_quad : 3 * m ^ 2 ≤ 16 * (case1Exp m d j * (m - case1Exp m d j)) := by
    set k := case1Exp m d j
    zify [hk_le]
    have hprod : 0 ≤ (4 * (k : ℤ) - (m : ℤ)) * (3 * (m : ℤ) - 4 * (k : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  refine ⟨hk_le, ⟨?_, ?_⟩, ?_⟩
  · have hreal : (m : ℝ) + 1 < 2 * (case1Exp m d j : ℝ) + 2 * (d : ℝ) := by
      exact_mod_cast h2k_lo
    linarith
  · have hreal : 2 * (case1Exp m d j : ℝ) < (m : ℝ) + 2 * (d : ℝ) := by
      exact_mod_cast h2k_hi
    linarith
  · have hreal : (3 : ℝ) * (m : ℝ) ^ 2 ≤
        16 * ((case1Exp m d j : ℝ) * ((m : ℝ) - (case1Exp m d j : ℝ))) := by
      have h' : (3 : ℝ) * (m : ℝ) ^ 2 ≤
          16 * (((case1Exp m d j * (m - case1Exp m d j) : ℕ) : ℝ)) := by
        exact_mod_cast hnat_quad
      rwa [Nat.cast_mul, Nat.cast_sub hk_le] at h'
    linarith

private lemma case1_prod_le_hadamardIntCard (m d : ℕ) :
    (∏ j : Fin d, qBinom 2 m (case1Exp m d j)) ≤ hadamardIntCard m d := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let layer : Fin d → Finset (Submodule (ZMod 2) (Fin m → ZMod 2)) :=
    fun j ↦ Finset.univ.filter (fun W ↦ Module.finrank (ZMod 2) W = case1Exp m d j)
  let fam : Finset (Fin d → Submodule (ZMod 2) (Fin m → ZMod 2)) :=
    Fintype.piFinset layer
  let setOfSubspaces : (Fin d → Submodule (ZMod 2) (Fin m → ZMod 2)) →
      Finset (EuclideanSpace ℝ (Fin m → ZMod 2)) :=
    fun f ↦ Finset.univ.image (fun j : Fin d ↦ linearSubspacePoint (f j))
  let sumPt : (Fin d → Submodule (ZMod 2) (Fin m → ZMod 2)) →
      EuclideanSpace ℝ (Fin m → ZMod 2) :=
    fun f ↦ ∑ v ∈ setOfSubspaces f, v
  have hf_inj : ∀ f ∈ fam, Function.Injective (fun j : Fin d ↦ linearSubspacePoint (f j)) := by
    intro f hf j₁ j₂ hEq
    have h1 := congrArg (hadamardExponent m) hEq
    rw [hadamardExponent_linearSubspacePoint, hadamardExponent_linearSubspacePoint] at h1
    have hf₁ : Module.finrank (ZMod 2) (f j₁) = case1Exp m d j₁ :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf j₁)).2
    have hf₂ : Module.finrank (ZMod 2) (f j₂) = case1Exp m d j₂ :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf j₂)).2
    exact case1Exp_injective m d (hf₁.symm.trans (h1.trans hf₂))
  have hf_prop : ∀ f ∈ fam,
      (setOfSubspaces f).card = d ∧
      (∀ v ∈ setOfSubspaces f, v ∈ hadamardIntPoints m 1 ∧ (0 : Fin m → ZMod 2) ∈ vertexSupp m v) ∧
      Set.InjOn (hadamardExponent m) (setOfSubspaces f : Set _) := by
    intro f hf
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (hf_inj f hf), Finset.card_univ, Fintype.card_fin]
    · intro v hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨linearSubspacePoint_mem_hadamardIntPoints (f j),
        (mem_hadamardIntPoints_linear_iff (linearSubspacePoint_mem_hadamardIntPoints (f j))).mpr
          ⟨f j, rfl⟩⟩
    · intro v₁ hv₁ v₂ hv₂ hEq
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hv₂
      rw [hadamardExponent_linearSubspacePoint, hadamardExponent_linearSubspacePoint] at hEq
      have hf₁ : Module.finrank (ZMod 2) (f j₁) = case1Exp m d j₁ :=
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf j₁)).2
      have hf₂ : Module.finrank (ZMod 2) (f j₂) = case1Exp m d j₂ :=
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf j₂)).2
      rw [case1Exp_injective m d (hf₁.symm.trans (hEq.trans hf₂))]
  have hsum_mem : ∀ f ∈ fam, sumPt f ∈ (finite_hadamardIntPoints m d).toFinset := by
    intro f hf
    refine (Set.Finite.mem_toFinset _).mpr ?_
    obtain ⟨hcard, hpts, -⟩ := hf_prop f hf
    exact sum_mem_hadamardIntPoints hcard (fun v hv ↦ (hpts v hv).1)
  have hsum_inj : Set.InjOn sumPt (fam : Set _) := by
    intro f₁ hf₁ f₂ hf₂ hEq
    obtain ⟨-, hpts₁, hinj₁⟩ := hf_prop f₁ hf₁
    obtain ⟨-, hpts₂, hinj₂⟩ := hf_prop f₂ hf₂
    have hset_eq : setOfSubspaces f₁ = setOfSubspaces f₂ :=
      eq_of_sum_eq_of_injOn_hadamardExponent hpts₁ hpts₂ hinj₁ hinj₂ hEq
    funext j
    have hmem : linearSubspacePoint (f₁ j) ∈ setOfSubspaces f₂ := by
      rw [← hset_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hmem
    have hexp : hadamardExponent m (linearSubspacePoint (f₂ j')) =
        hadamardExponent m (linearSubspacePoint (f₁ j)) := congrArg (hadamardExponent m) hj'
    rw [hadamardExponent_linearSubspacePoint, hadamardExponent_linearSubspacePoint] at hexp
    have hf₁j : Module.finrank (ZMod 2) (f₁ j) = case1Exp m d j :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₁ j)).2
    have hf₂j' : Module.finrank (ZMod 2) (f₂ j') = case1Exp m d j' :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₂ j')).2
    have hjj' : j' = j := case1Exp_injective m d (hf₂j'.symm.trans (hexp.trans hf₁j))
    subst hjj'
    exact linearSubspacePoint_injective hj'.symm
  have hcard_le : fam.card ≤ ((finite_hadamardIntPoints m d).toFinset).card :=
    Finset.card_le_card_of_injOn sumPt hsum_mem hsum_inj
  have hfam_card : fam.card = ∏ j : Fin d, qBinom 2 m (case1Exp m d j) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Submodule.card_finrank_eq (F := ZMod 2) (V := Fin m → ZMod 2) (case1Exp m d j),
      ZMod.card, Module.finrank_fin_fun]
  have htarget_card : ((finite_hadamardIntPoints m d).toFinset).card = hadamardIntCard m d := by
    rw [hadamardIntCard_def, Set.ncard_eq_toFinset_card _ (finite_hadamardIntPoints m d)]
  rw [← hfam_card, ← htarget_card]
  exact hcard_le

/-- **Small-dilate lower bound (Theorem 1, Case 1: `main.tex`, lines 205 and 312–360)**
in `Real.logb 2` form: for all `m, d : ℕ` with `d ≤ Real.logb 2 (2 ^ m) / 4`,
`(2 ^ m : ℝ) ^ ((3 / 16 : ℝ) * d * Real.logb 2 (2 ^ m)) ≤ hadamardIntCard m d`. -/
theorem thm1_case1_small_dilates {m d : ℕ}
    (hd : (d : ℝ) ≤ Real.logb 2 (2 ^ m) / 4) :
    (2 ^ m : ℝ) ^ ((3 / 16 : ℝ) * (d : ℝ) * Real.logb 2 (2 ^ m)) ≤ (hadamardIntCard m d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · simp
  · rw [logb_two_pow_nat] at hd ⊢
    have hdm : 4 * d ≤ m := by
      have h4d : (4 : ℝ) * (d : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast h4d
    have hterm : ∀ j : Fin d,
        (2 : ℝ) ^ ((3 / 16 : ℝ) * (m : ℝ) ^ 2) ≤ ((qBinom 2 m (case1Exp m d j) : ℕ) : ℝ) := by
      intro j
      obtain ⟨hk_le, -, hquad⟩ := case1Exp_bounds hd1 hdm j
      have hexp_real : (3 / 16 : ℝ) * (m : ℝ) ^ 2 ≤
          ((case1Exp m d j * (m - case1Exp m d j) : ℕ) : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_sub hk_le] using hquad
      have hrpow : (2 : ℝ) ^ ((3 / 16 : ℝ) * (m : ℝ) ^ 2) ≤
          (2 : ℝ) ^ ((case1Exp m d j * (m - case1Exp m d j) : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_real
      rw [Real.rpow_natCast] at hrpow
      exact hrpow.trans (natCast_pow_mul_sub_le_qBinom (q := 2) (by decide) hk_le)
    have hprod : ((2 : ℝ) ^ ((3 / 16 : ℝ) * (m : ℝ) ^ 2)) ^ d ≤
        ((∏ j : Fin d, qBinom 2 m (case1Exp m d j) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      calc ((2 : ℝ) ^ ((3 / 16 : ℝ) * (m : ℝ) ^ 2)) ^ d
          = ∏ _j : Fin d, (2 : ℝ) ^ ((3 / 16 : ℝ) * (m : ℝ) ^ 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ j : Fin d, ((qBinom 2 m (case1Exp m d j) : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ hterm j)
    have hcard_real : ((∏ j : Fin d, qBinom 2 m (case1Exp m d j) : ℕ) : ℝ) ≤
        (hadamardIntCard m d : ℝ) := by
      exact_mod_cast case1_prod_le_hadamardIntCard m d
    have hlhs_eq : (2 ^ m : ℝ) ^ ((3 / 16 : ℝ) * (d : ℝ) * (m : ℝ)) =
        ((2 : ℝ) ^ ((3 / 16 : ℝ) * (m : ℝ) ^ 2)) ^ d := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ ((3 / 16 : ℝ) * (m : ℝ) ^ 2)) d,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [hlhs_eq]
    exact hprod.trans hcard_real

/-- **Small-dilate lower bound (Theorem 1, Case 1: `main.tex`, lines 205 and 312–360)**
in natural-logarithm form: for all `m, d : ℕ` with `d ≤ Real.log (2 ^ m) / 4`,
`(2 ^ m : ℝ) ^ ((3 / (16 * Real.log 2)) * d * Real.log (2 ^ m)) ≤ hadamardIntCard m d`. -/
theorem thm1_case1_small_dilates_log {m d : ℕ}
    (hd : (d : ℝ) ≤ Real.log (2 ^ m) / 4) :
    (2 ^ m : ℝ) ^ ((3 / (16 * Real.log 2)) * (d : ℝ) * Real.log (2 ^ m)) ≤
      (hadamardIntCard m d : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := (lt_trans Real.log_two_lt_d9 (by norm_num)).le
  have hlog : Real.log ((2 : ℝ) ^ m) = (m : ℝ) * Real.log 2 := Real.log_pow 2 m
  have hlog_le_logb : Real.log ((2 : ℝ) ^ m) ≤ Real.logb 2 ((2 : ℝ) ^ m) := by
    rw [hlog, logb_two_pow_nat]
    exact mul_le_of_le_one_right (Nat.cast_nonneg m) hlog2_le
  have hd_logb : (d : ℝ) ≤ Real.logb 2 (2 ^ m) / 4 := by linarith
  have hexp_eq : (3 / (16 * Real.log 2)) * (d : ℝ) * Real.log (2 ^ m) =
      (3 / 16 : ℝ) * (d : ℝ) * Real.logb 2 (2 ^ m) := by
    rw [hlog, logb_two_pow_nat]
    field_simp [hlog2_pos.ne']
  rw [hexp_eq]
  exact thm1_case1_small_dilates hd_logb

end Case1SmallDilates

/-! ### Intermediate dilates (Theorem 1, Case 2: `main.tex`, lines 206 and 360–366) -/

section Case2IntermediateDilates

private lemma two_pow_le_hadamardIntCard_one (m : ℕ) : 2 ^ m ≤ hadamardIntCard m 1 := by
  rw [hadamardIntCard_one_eq_sum_qBinom]
  have h0 : 2 ^ (m - 0) * qBinom 2 m 0 ≤
      ∑ k ∈ Finset.range (m + 1), 2 ^ (m - k) * qBinom 2 m k :=
    Finset.single_le_sum (f := fun k ↦ 2 ^ (m - k) * qBinom 2 m k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos m))
  simpa using h0

/-- **Intermediate-dilate lower bound (Theorem 1, Case 2: `main.tex`, lines 206 and 360–366)**
in `Real.logb 2` form: for all `m, d : ℕ` with
`Real.logb 2 (2 ^ m) / 4 ≤ d ≤ (Real.logb 2 (2 ^ m)) ^ (3 / 2)`,
`(2 ^ m : ℝ) ^ ((3 / 112 : ℝ) * (Real.logb 2 (2 ^ m)) ^ 2) ≤ hadamardIntCard m d`. -/
theorem thm1_case2_intermediate_dilates {m d : ℕ}
    (hlow : Real.logb 2 (2 ^ m) / 4 ≤ (d : ℝ))
    (hhigh : (d : ℝ) ≤ (Real.logb 2 (2 ^ m)) ^ (3 / 2 : ℝ)) :
    (2 ^ m : ℝ) ^ ((3 / 112 : ℝ) * (Real.logb 2 (2 ^ m)) ^ 2) ≤
      (hadamardIntCard m d : ℝ) := by
  have hlogb : Real.logb 2 ((2 : ℝ) ^ m) = (m : ℝ) := logb_two_pow_nat m
  rw [hlogb] at hlow ⊢
  rcases Nat.lt_or_ge m 4 with hm_lt | hm4
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        pow_zero, Real.rpow_zero]
      exact_mod_cast one_le_hadamardIntCard 0 d
    · have hd_pos : 1 ≤ d := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hd_gt : (0 : ℝ) < (d : ℝ) := by linarith
        exact Nat.succ_le_of_lt (Nat.cast_pos.mp hd_gt)
      have hexp_le : (3 / 112 : ℝ) * (m : ℝ) ^ 2 ≤ 1 := by
        have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h2m_ge : (1 : ℝ) ≤ (2 ^ m : ℝ) := by
        exact_mod_cast Nat.one_le_pow m 2 (by decide)
      calc (2 ^ m : ℝ) ^ ((3 / 112 : ℝ) * (m : ℝ) ^ 2)
          ≤ (2 ^ m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2m_ge hexp_le
        _ = (2 ^ m : ℝ) := Real.rpow_one _
        _ ≤ (hadamardIntCard m 1 : ℝ) := by exact_mod_cast two_pow_le_hadamardIntCard_one m
        _ ≤ (hadamardIntCard m d : ℝ) := by exact_mod_cast hadamardIntCard_mono m hd_pos
  · let d₀ : ℕ := m / 4
    have hd₀_le_d : d₀ ≤ d := by
      have hd₀_real : (d₀ : ℝ) ≤ (m : ℝ) / 4 := by
        have hnat : 4 * d₀ ≤ m := by omega
        have hreal : (4 : ℝ) * (d₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        linarith
      exact_mod_cast hd₀_real.trans hlow
    have hd₀_logb : (d₀ : ℝ) ≤ Real.logb 2 (2 ^ m) / 4 := by
      rw [hlogb]
      have hnat : 4 * d₀ ≤ m := by omega
      have hreal : (4 : ℝ) * (d₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
      linarith
    have hcase1 := thm1_case1_small_dilates hd₀_logb
    rw [hlogb] at hcase1
    have h7d₀ : m ≤ 7 * d₀ := by omega
    have hexp_le : (3 / 112 : ℝ) * (m : ℝ) ^ 2 ≤ (3 / 16 : ℝ) * (d₀ : ℝ) * (m : ℝ) := by
      have h7real : (m : ℝ) ≤ 7 * (d₀ : ℝ) := by exact_mod_cast h7d₀
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h2m_ge : (1 : ℝ) ≤ (2 ^ m : ℝ) := by
      exact_mod_cast Nat.one_le_pow m 2 (by decide)
    calc (2 ^ m : ℝ) ^ ((3 / 112 : ℝ) * (m : ℝ) ^ 2)
        ≤ (2 ^ m : ℝ) ^ ((3 / 16 : ℝ) * (d₀ : ℝ) * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h2m_ge hexp_le
      _ ≤ (hadamardIntCard m d₀ : ℝ) := hcase1
      _ ≤ (hadamardIntCard m d : ℝ) := by exact_mod_cast hadamardIntCard_mono m hd₀_le_d

/-- **Intermediate-dilate lower bound (Theorem 1, Case 2: `main.tex`, lines 206 and 360–366)**
in natural-logarithm form: for all `m, d : ℕ` with
`Real.log (2 ^ m) / 4 ≤ d ≤ (Real.log (2 ^ m)) ^ (3 / 2)`,
`(2 ^ m : ℝ) ^ ((3 / (128 * Real.log 2)) * (Real.log (2 ^ m)) ^ 2) ≤ hadamardIntCard m d`. -/
theorem thm1_case2_intermediate_dilates_log {m d : ℕ}
    (hlow : Real.log (2 ^ m) / 4 ≤ (d : ℝ))
    (hhigh : (d : ℝ) ≤ (Real.log (2 ^ m)) ^ (3 / 2 : ℝ)) :
    (2 ^ m : ℝ) ^ ((3 / (128 * Real.log 2)) * (Real.log (2 ^ m)) ^ 2) ≤
      (hadamardIntCard m d : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog : Real.log ((2 : ℝ) ^ m) = (m : ℝ) * Real.log 2 := Real.log_pow 2 m
  rcases Nat.lt_or_ge m 6 with hm_lt | hm6
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp only [pow_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.rpow_zero]
      exact_mod_cast one_le_hadamardIntCard 0 d
    · have hd_pos : 1 ≤ d := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hlog_pos : 0 < Real.log ((2 : ℝ) ^ m) := by rw [hlog]; positivity
        have hd_gt : (0 : ℝ) < (d : ℝ) := by linarith
        exact Nat.succ_le_of_lt (Nat.cast_pos.mp hd_gt)
      have hexp_le : (3 / (128 * Real.log 2)) * (Real.log (2 ^ m)) ^ 2 ≤ 1 := by
        have hm_le : (m : ℝ) ≤ 5 := by exact_mod_cast (by omega : m ≤ 5)
        have h1 : (3 / (128 * Real.log 2)) * (Real.log (2 ^ m)) ^ 2 =
            (3 * (m : ℝ) ^ 2 / 128) * Real.log 2 := by
          rw [hlog]; field_simp [hlog2_pos.ne']
        rw [h1]
        have hsq : 3 * (m : ℝ) ^ 2 / 128 ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        nlinarith [hlog2_pos.le, hlog2_lt.le]
      have h2m_ge : (1 : ℝ) ≤ (2 ^ m : ℝ) := by
        exact_mod_cast Nat.one_le_pow m 2 (by decide)
      calc (2 ^ m : ℝ) ^ ((3 / (128 * Real.log 2)) * (Real.log (2 ^ m)) ^ 2)
          ≤ (2 ^ m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2m_ge hexp_le
        _ = (2 ^ m : ℝ) := Real.rpow_one _
        _ ≤ (hadamardIntCard m 1 : ℝ) := by exact_mod_cast two_pow_le_hadamardIntCard_one m
        _ ≤ (hadamardIntCard m d : ℝ) := by exact_mod_cast hadamardIntCard_mono m hd_pos
  · let x : ℝ := Real.log (2 ^ m) / 4
    let d₀ : ℕ := Nat.floor x
    have hx_ge_one : 1 ≤ x := by
      have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
      have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      dsimp only [x]
      rw [hlog]
      nlinarith
    have hd₀_pos : 1 ≤ d₀ := Nat.le_floor (by exact_mod_cast hx_ge_one)
    have hx_half_le : x / 2 ≤ (d₀ : ℝ) := by
      have hlt : x < (d₀ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hd₀_ge1 : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
      linarith
    have hd₀_le_x : (d₀ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hd₀_le_d : d₀ ≤ d := by
      exact_mod_cast hd₀_le_x.trans hlow
    have hcase1 := thm1_case1_small_dilates_log (m := m) (d := d₀) hd₀_le_x
    have hlog_nn : 0 ≤ Real.log (2 ^ m) := by rw [hlog]; positivity
    have hexp_le : (3 / (128 * Real.log 2)) * (Real.log (2 ^ m)) ^ 2 ≤
        (3 / (16 * Real.log 2)) * (d₀ : ℝ) * Real.log (2 ^ m) := by
      have hhalf : Real.log (2 ^ m) / 8 ≤ (d₀ : ℝ) := by
        dsimp only [x] at hx_half_le; linarith
      have hc_nn : 0 ≤ (3 / (16 * Real.log 2)) * Real.log (2 ^ m) := by positivity
      calc (3 / (128 * Real.log 2)) * (Real.log (2 ^ m)) ^ 2
          = ((3 / (16 * Real.log 2)) * Real.log (2 ^ m)) * (Real.log (2 ^ m) / 8) := by
            field_simp [hlog2_pos.ne']; ring
        _ ≤ ((3 / (16 * Real.log 2)) * Real.log (2 ^ m)) * (d₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hhalf hc_nn
        _ = (3 / (16 * Real.log 2)) * (d₀ : ℝ) * Real.log (2 ^ m) := by ring
    have h2m_ge : (1 : ℝ) ≤ (2 ^ m : ℝ) := by
      exact_mod_cast Nat.one_le_pow m 2 (by decide)
    calc (2 ^ m : ℝ) ^ ((3 / (128 * Real.log 2)) * (Real.log (2 ^ m)) ^ 2)
        ≤ (2 ^ m : ℝ) ^ ((3 / (16 * Real.log 2)) * (d₀ : ℝ) * Real.log (2 ^ m)) :=
          Real.rpow_le_rpow_of_exponent_le h2m_ge hexp_le
      _ ≤ (hadamardIntCard m d₀ : ℝ) := hcase1
      _ ≤ (hadamardIntCard m d : ℝ) := by exact_mod_cast hadamardIntCard_mono m hd₀_le_d

end Case2IntermediateDilates

/-! ### Joint non-vacuity witnesses -/

section Witnesses

/-- Joint non-vacuity witness for the Case 1 hypotheses (`thm1_case1_small_dilates` and
`thm1_case1_small_dilates_log`) at `m = 12, d = 2`. -/
theorem case1_witness_hypotheses :
    (2 : ℝ) ≤ Real.logb 2 (2 ^ 12) / 4 ∧ (2 : ℝ) ≤ Real.log (2 ^ 12) / 4 := by
  have hlogb : Real.logb 2 ((2 : ℝ) ^ 12) = 12 := logb_two_pow_nat 12
  have hlog : Real.log ((2 : ℝ) ^ 12) = 12 * Real.log 2 := by
    rw [← Nat.cast_ofNat (n := 2), Real.log_pow]; norm_num
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  exact ⟨by rw [hlogb]; norm_num, by rw [hlog]; linarith⟩

/-- Concrete Case 1 lower-bound witness at `m = 12, d = 2` for both `Real.logb 2` and `Real.log`
forms. -/
theorem case1_witness_bound :
    (2 ^ 12 : ℝ) ^ ((3 / 16 : ℝ) * (2 : ℝ) * Real.logb 2 (2 ^ 12)) ≤
      (hadamardIntCard 12 2 : ℝ) ∧
    (2 ^ 12 : ℝ) ^ ((3 / (16 * Real.log 2)) * (2 : ℝ) * Real.log (2 ^ 12)) ≤
      (hadamardIntCard 12 2 : ℝ) :=
  ⟨thm1_case1_small_dilates case1_witness_hypotheses.1,
    thm1_case1_small_dilates_log case1_witness_hypotheses.2⟩

/-- Joint non-vacuity witness for the Case 2 hypotheses (`thm1_case2_intermediate_dilates` and
`thm1_case2_intermediate_dilates_log`) at `m = 8, d = 3`. -/
theorem case2_witness_hypotheses :
    (Real.logb 2 (2 ^ 8) / 4 ≤ (3 : ℝ) ∧ (3 : ℝ) ≤ (Real.logb 2 (2 ^ 8)) ^ (3 / 2 : ℝ)) ∧
    (Real.log (2 ^ 8) / 4 ≤ (3 : ℝ) ∧ (3 : ℝ) ≤ (Real.log (2 ^ 8)) ^ (3 / 2 : ℝ)) := by
  have hlogb : Real.logb 2 ((2 : ℝ) ^ 8) = 8 := logb_two_pow_nat 8
  have hlog : Real.log ((2 : ℝ) ^ 8) = 8 * Real.log 2 := by
    rw [← Nat.cast_ofNat (n := 2), Real.log_pow]; norm_num
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hrpow_logb : (3 : ℝ) ≤ (Real.logb 2 (2 ^ 8)) ^ (3 / 2 : ℝ) := by
    rw [hlogb, ← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrpow_log : (3 : ℝ) ≤ (Real.log (2 ^ 8)) ^ (3 / 2 : ℝ) := by
    have hlog_ge : (5 : ℝ) ≤ Real.log ((2 : ℝ) ^ 8) := by rw [hlog]; linarith
    have h5 : (3 : ℝ) ≤ (5 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h5.trans (Real.rpow_le_rpow (by norm_num) hlog_ge (by norm_num))
  exact ⟨⟨by rw [hlogb]; norm_num, hrpow_logb⟩, ⟨by rw [hlog]; linarith, hrpow_log⟩⟩

/-- Concrete Case 2 lower-bound witness at `m = 8, d = 3` for both `Real.logb 2` and `Real.log`
forms. -/
theorem case2_witness_bound :
    (2 ^ 8 : ℝ) ^ ((3 / 112 : ℝ) * (Real.logb 2 (2 ^ 8)) ^ 2) ≤
      (hadamardIntCard 8 3 : ℝ) ∧
    (2 ^ 8 : ℝ) ^ ((3 / (128 * Real.log 2)) * (Real.log (2 ^ 8)) ^ 2) ≤
      (hadamardIntCard 8 3 : ℝ) :=
  ⟨thm1_case2_intermediate_dilates case2_witness_hypotheses.1.1 case2_witness_hypotheses.1.2,
    thm1_case2_intermediate_dilates_log case2_witness_hypotheses.2.1 case2_witness_hypotheses.2.2⟩

end Witnesses

end Papers.arxiv_2510_16481
