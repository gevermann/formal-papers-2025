module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Ji Hong, George D. Nasr, "IDP for
   2-Partition Maximal Symmetric Polytopes", arXiv:2501.04191, https://arxiv.org/abs/2501.04191.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04191.Method

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A and Lemma 4.1: Sage Matrix Computations and Coordinate-Difference Dichotomy

Formalization of Appendix A (Sage matrix computations) and Lemma 4.1 (`lem:same_size_differ_1`)
from Su Ji Hong and George D. Nasr, *IDP for 2-Partition Maximal Symmetric Polytopes*
(`arXiv:2501.04191`), together with reusable three-dimensional partition and dominance utilities.

## Main declarations

- Three-dimensional partition and dominance utilities: `isPartitionVec_fin3`,
  `dominatesVec_fin3_iff`, `dominatesVec_nsmul_pos_iff`, `ne_zero_coord_of_incomp`,
  `lt_two_of_incomp_lt_zero`, `mlp_eq_pair_of_mem`, `intCast_mem_of_dominatesVec`,
  `perm_union_bounds`.
- Auxiliary vertex and Appendix A matrix identities: `iotaVec`, `iotaVec_def`, `iotaVec_apply`,
  `iotaVec_one_eq`, `iotaVec_nsmul`, `sageMatrix`, `sageMatrix_def`, `sageMatrix_apply`,
  `sageMatrix_det_expanded`, `sageMatrix_det`, `sageMatrix_mulVec_gamma`,
  `sageMatrix_mulVec_sage_inverse`.
- Lemma 4.1 (`lem:same_size_differ_1`): `lem_same_size_cases`, `lem_same_size_differ_1`.

## Source correspondence

Source file: `main.tex` (`arXiv:2501.04191`).

- `app:sage` (`main.tex:729-756`): `sageMatrix`, `sageMatrix_det_expanded`,
  `sageMatrix_mulVec_sage_inverse`.
- `lem:same_size_differ_1` (`main.tex:561-602`): `iotaVec`, `sageMatrix_det`,
  `sageMatrix_mulVec_gamma`, `lem_same_size_cases`, `lem_same_size_differ_1`.

## Formalization Notes

None in Appendix A or Lemma 4.1 itself (note that the proof of Theorem 4.3 at `main.tex:654`
erroneously takes `λ₃ - μ₃ = 1` without loss of generality after citing Lemma 4.1; both branches
`λ₀ - μ₀ = 1` and `λ₂ - μ₂ = 1` are preserved in `lem_same_size_cases`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2501_04191

public section

open scoped Matrix Pointwise

/-! ### Part 1: Three-dimensional partition, dominance, and orbit-hull utilities -/

section Helpers

/-- Construct `IsPartitionVec ![a, b, c]` from `b ≤ a`, `c ≤ b`, and `0 ≤ c`. -/
theorem isPartitionVec_fin3 {a b c : ℤ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    IsPartitionVec ![a, b, c] := by
  rw [isPartitionVec_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact le_rfl | exact hab | exact hbc |
        exact hbc.trans hab
  · fin_cases i
    exacts [hc.trans (hbc.trans hab), hc.trans hbc, hc]

/-- Characterization of `DominatesVec` in dimension `3` by coordinate sum and the first two
prefix inequalities. -/
theorem dominatesVec_fin3_iff {v w : Fin 3 → ℤ} :
    DominatesVec v w ↔
      v 0 + v 1 + v 2 = w 0 + w 1 + w 2 ∧ v 0 ≤ w 0 ∧ v 0 + v 1 ≤ w 0 + w 1 := by
  rw [dominatesVec_iff, Fin.sum_univ_three, Fin.sum_univ_three]
  have hs1 : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 1) = {0} := by
    ext i; fin_cases i <;> simp
  have hs2 : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 2) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have hp1 : ∀ u : Fin 3 → ℤ, (∑ i : Fin 3 with i.val < 1, u i) = u 0 := fun u ↦ by
    rw [hs1, Finset.sum_singleton]
  have hp2 : ∀ u : Fin 3 → ℤ, (∑ i : Fin 3 with i.val < 2, u i) = u 0 + u 1 := fun u ↦ by
    rw [hs2, Finset.sum_pair (by decide)]
  constructor
  · rintro ⟨heq, hk⟩
    exact ⟨heq, (hp1 v ▸ hp1 w ▸ hk 1), (hp2 v ▸ hp2 w ▸ hk 2)⟩
  · rintro ⟨heq, h1, h2⟩
    refine ⟨heq, fun k ↦ ?_⟩
    rcases k with _ | _ | _ | k
    · simp
    · rw [hp1 v, hp1 w]; exact h1
    · rw [hp2 v, hp2 w]; exact h2
    · have hfull : ∀ u : Fin 3 → ℤ,
          (∑ i : Fin 3 with i.val < k + 3, u i) = u 0 + u 1 + u 2 := fun u ↦ by
        rw [Finset.filter_true_of_mem fun i _ ↦ i.isLt.trans_le (by omega), Fin.sum_univ_three]
      rw [hfull v, hfull w, heq]

/-- Positive integer scaling preserves and reflects `DominatesVec`. -/
theorem dominatesVec_nsmul_pos_iff {n t : ℕ} (ht : 0 < t) {v w : Fin n → ℤ} :
    DominatesVec ((t : ℤ) • v) ((t : ℤ) • w) ↔ DominatesVec v w := by
  have htZ : (0 : ℤ) < (t : ℤ) := Int.natCast_pos.mpr ht
  rw [dominatesVec_iff, dominatesVec_iff]
  have h1 : ∀ u : Fin n → ℤ, ∑ i, ((t : ℤ) • u) i = (t : ℤ) * ∑ i, u i := fun u ↦ by
    simp [Finset.mul_sum]
  have h2 : ∀ (k : ℕ) (u : Fin n → ℤ),
      (∑ i : Fin n with i.val < k, ((t : ℤ) • u) i) =
        (t : ℤ) * ∑ i : Fin n with i.val < k, u i := fun k u ↦ by
    simp [Finset.mul_sum]
  simp only [h1, h2]
  exact and_congr (mul_right_inj' htZ.ne') (forall_congr' fun _ ↦ mul_le_mul_iff_right₀ htZ)

/-- Two incomparable integer triples of equal sum must differ in coordinate `0`. -/
theorem ne_zero_coord_of_incomp {lam μ : Fin 3 → ℤ} (hsum : ∑ i, lam i = ∑ i, μ i)
    (h12 : ¬ DominatesVec lam μ) (h21 : ¬ DominatesVec μ lam) : lam 0 ≠ μ 0 := by
  intro h0
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  rcases le_total (lam 0 + lam 1) (μ 0 + μ 1) with h | h
  · exact h12 (dominatesVec_fin3_iff.mpr ⟨hsum, h0.le, h⟩)
  · exact h21 (dominatesVec_fin3_iff.mpr ⟨hsum.symm, h0.symm.le, h⟩)

/-- If `lam` and `μ` have equal coordinate sum, `μ` does not dominate `lam`, and `μ 0 < lam 0`,
then `μ 2 < lam 2` and `μ 1 - lam 1 = (lam 0 - μ 0) + (lam 2 - μ 2)`. -/
theorem lt_two_of_incomp_lt_zero {lam μ : Fin 3 → ℤ} (hsum : ∑ i, lam i = ∑ i, μ i)
    (h21 : ¬ DominatesVec μ lam) (h0 : μ 0 < lam 0) :
    μ 2 < lam 2 ∧ μ 1 - lam 1 = (lam 0 - μ 0) + (lam 2 - μ 2) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  have h12_lt : lam 0 + lam 1 < μ 0 + μ 1 := by
    by_contra hle
    exact h21 (dominatesVec_fin3_iff.mpr ⟨hsum.symm, h0.le, Int.not_lt.mp hle⟩)
  omega

/-- Rewriting a two-element set `MLP P = {lam₀, μ₀}` in terms of any two distinct members
`lam, μ ∈ MLP P`. -/
theorem mlp_eq_pair_of_mem {n : ℕ} {P : Set (Fin n → ℝ)} {lam₀ μ₀ lam μ : Fin n → ℤ}
    (hMLP_eq : MLP P = {lam₀, μ₀}) (hlam : lam ∈ MLP P) (hμ : μ ∈ MLP P) (hne : lam ≠ μ) :
    MLP P = {lam, μ} := by
  have hlam_mem : lam ∈ ({lam₀, μ₀} : Set (Fin n → ℤ)) := hMLP_eq ▸ hlam
  have hμ_mem : μ ∈ ({lam₀, μ₀} : Set (Fin n → ℤ)) := hMLP_eq ▸ hμ
  rw [hMLP_eq]
  ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hlam_mem hμ_mem ⊢
  rcases hlam_mem with rfl | rfl <;> rcases hμ_mem with rfl | rfl <;>
    first | exact absurd rfl hne | tauto

/-- If `intCast lam ∈ P` for a symmetric lattice polytope `P` and partition vector `lam`, then
every partition vector `v` dominated by `lam` satisfies `intCast v ∈ P`. -/
theorem intCast_mem_of_dominatesVec {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hsymm : LatticePolytope.IsSymmetric P)
    {lam v : Fin n → ℤ} (hlamP : LatticePolytope.intCast lam ∈ P)
    (hlam : IsPartitionVec lam) (hv : IsPartitionVec v) (hdom : DominatesVec v lam) :
    LatticePolytope.intCast v ∈ P := by
  have hnewt := (dominatesVec_iff_mem_newtonPolytope_schur hv hlam).mp hdom
  rw [MvPolynomial.newtonPolytope_diagramSchurPoly colLen_zero_toYoungDiagram_le] at hnewt
  refine convexHull_min (fun y hy ↦ ?_) hP.convex hnewt
  rcases hy with ⟨σ, rfl⟩
  convert hsymm.comp_perm σ hlamP using 1
  ext i; simp only [Function.comp_apply, LatticePolytope.intCast_apply]
  exact rowLen_toYoungDiagram_cast hlam (σ i)

private theorem sum_eq_of_mem_convexHull {n : ℕ} {S : Set (Fin n → ℝ)} (d : ℝ)
    (hS : ∀ y ∈ S, ∑ i, y i = d) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ S) :
    ∑ i, x i = d := by
  have hconv : Convex ℝ {y : Fin n → ℝ | ∑ i, y i = d} := fun u hu v hv a b _ _ hab ↦ by
    change ∑ i, (a • u + b • v) i = d
    have hu' : ∑ i, u i = d := hu
    have hv' : ∑ i, v i = d := hv
    have hlin : ∑ i, (a • u + b • v) i = a * (∑ i, u i) + b * (∑ i, v i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlin, hu', hv']
    linear_combination d * hab
  exact convexHull_min (fun y hy ↦ hS y hy) hconv hx

private theorem linear_le_of_mem_convexHull {n : ℕ} {S : Set (Fin n → ℝ)}
    (c : Fin n → ℝ) (b : ℝ) (hS : ∀ y ∈ S, ∑ i, c i * y i ≤ b)
    {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ S) :
    ∑ i, c i * x i ≤ b := by
  have hconv : Convex ℝ {y : Fin n → ℝ | ∑ i, c i * y i ≤ b} :=
      fun u hu v hv s t hs ht hst ↦ by
    have hu' : ∑ i, c i * u i ≤ b := hu
    have hv' : ∑ i, c i * v i ≤ b := hv
    change ∑ i, c i * (s • u + t • v) i ≤ b
    have hlin : ∑ i, c i * (s • u + t • v) i =
        s * (∑ i, c i * u i) + t * (∑ i, c i * v i) := by
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin]
    calc s * (∑ i, c i * u i) + t * (∑ i, c i * v i)
        ≤ s * b + t * b :=
          add_le_add (mul_le_mul_of_nonneg_left hu' hs) (mul_le_mul_of_nonneg_left hv' ht)
      _ = (s + t) * b := by ring
      _ = b := by rw [hst, one_mul]
  exact convexHull_min (fun y hy ↦ hS y hy) hconv hx

private theorem mem_convexHull_triple_of_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hrst : r + s + t = 1) :
    r • a + s • b + t • c ∈ convexHull ℝ ({a, b, c} : Set E) := by
  have hsum : r • a + s • b + t • c = ∑ j : Fin 3, ![r, s, t] j • ![a, b, c] j := by
    rw [Fin.sum_univ_three]; simp [add_assoc]
  rw [hsum]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ by fin_cases j <;> assumption)
    (by simpa [Fin.sum_univ_three, add_assoc] using hrst) fun j _ ↦ subset_convexHull ℝ _ ?_
  fin_cases j <;> simp

/-- Linear bounding inequalities on the convex hull of the permutation orbits of two equal-sum
partition triples `lam, μ` with `μ 0 < lam 0` and `μ 2 < lam 2`, including the facet line
joining `lam` and `μ`. -/
theorem perm_union_bounds {lam μ : Fin 3 → ℤ} (hlam : IsPartitionVec lam) (hμ : IsPartitionVec μ)
    (hsum : ∑ i, lam i = ∑ i, μ i) (h0 : μ 0 < lam 0) (h2 : μ 2 < lam 2) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ
      ((Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast lam) ∘ σ) ∪
        (Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast μ) ∘ σ))) :
    ∑ i, x i = ∑ i, (lam i : ℝ) ∧ x 0 ≤ (lam 0 : ℝ) ∧ (μ 2 : ℝ) ≤ x 2 ∧
      ((lam 2 - μ 2 : ℤ) : ℝ) * x 0 - ((lam 0 - μ 0 : ℤ) : ℝ) * x 2 ≤
        ((μ 0 * lam 2 - μ 2 * lam 0 : ℤ) : ℝ) := by
  let S :=
    (Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast lam) ∘ σ) ∪
      (Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast μ) ∘ σ)
  have hsumR : (∑ i : Fin 3, (lam i : ℝ)) = ∑ i : Fin 3, (μ i : ℝ) := by exact_mod_cast hsum
  have hx_sum : ∑ i : Fin 3, x i = ∑ i : Fin 3, (lam i : ℝ) := by
    refine sum_eq_of_mem_convexHull _ ?_ hx
    rintro y (⟨σ, rfl⟩ | ⟨σ, rfl⟩) <;>
      simp only [Function.comp_apply, LatticePolytope.intCast_apply]
    · exact Equiv.sum_comp σ fun i ↦ (lam i : ℝ)
    · rw [Equiv.sum_comp σ fun i ↦ (μ i : ℝ), hsumR]
  have hbounds : ∀ y ∈ S, ∀ j : Fin 3, (μ 2 : ℝ) ≤ y j ∧ y j ≤ (lam 0 : ℝ) := by
    rintro y (⟨σ, rfl⟩ | ⟨σ, rfl⟩) j <;>
      simp only [Function.comp_apply, LatticePolytope.intCast_apply]
    · exact ⟨Int.cast_le.mpr (h2.le.trans (hlam.antitone (Fin.le_last (σ j)))),
        Int.cast_le.mpr (hlam.antitone (Fin.zero_le (σ j)))⟩
    · exact ⟨Int.cast_le.mpr (hμ.antitone (Fin.le_last (σ j))),
        Int.cast_le.mpr ((hμ.antitone (Fin.zero_le (σ j))).trans h0.le)⟩
  have hx_le0 : x 0 ≤ (lam 0 : ℝ) := by
    simpa [Fin.sum_univ_three] using linear_le_of_mem_convexHull ![1, 0, 0] (lam 0 : ℝ)
      (fun y hy ↦ by simpa [Fin.sum_univ_three] using (hbounds y hy 0).2) hx
  have hx_ge2 : (μ 2 : ℝ) ≤ x 2 := by
    have h := linear_le_of_mem_convexHull ![0, 0, -1] (-(μ 2 : ℝ))
      (fun y hy ↦ by simpa [Fin.sum_univ_three] using neg_le_neg (hbounds y hy 2).1) hx
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, zero_add, neg_mul, one_mul] at h
    linarith
  have hx_ineq :
      ((lam 2 - μ 2 : ℤ) : ℝ) * x 0 - ((lam 0 - μ 0 : ℤ) : ℝ) * x 2 ≤
        ((μ 0 * lam 2 - μ 2 * lam 0 : ℤ) : ℝ) := by
    let c : Fin 3 → ℝ := ![((lam 2 - μ 2 : ℤ) : ℝ), 0, -((lam 0 - μ 0 : ℤ) : ℝ)]
    have hc_le : ∀ y ∈ S, ∑ i, c i * y i ≤ ((μ 0 * lam 2 - μ 2 * lam 0 : ℤ) : ℝ) := by
      have hd0 : (0 : ℝ) ≤ ((lam 0 - μ 0 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : 0 ≤ lam 0 - μ 0)
      have hd2 : (0 : ℝ) ≤ ((lam 2 - μ 2 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : 0 ≤ lam 2 - μ 2)
      rintro y (⟨σ, rfl⟩ | ⟨σ, rfl⟩) <;>
        · simp only [Fin.sum_univ_three, c, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, zero_mul, add_zero, Function.comp_apply, LatticePolytope.intCast_apply]
          first
          | have hy0 : (lam (σ 0) : ℝ) ≤ (lam 0 : ℝ) :=
              Int.cast_le.mpr (hlam.antitone (Fin.zero_le (σ 0)))
            have hy2 : (lam 2 : ℝ) ≤ (lam (σ 2) : ℝ) :=
              Int.cast_le.mpr (hlam.antitone (Fin.le_last (σ 2)))
            have hm0 := mul_le_mul_of_nonneg_left hy0 hd2
            have hm2 := mul_le_mul_of_nonneg_left hy2 hd0
            push_cast at hm0 hm2 ⊢; linarith
          | have hy0 : (μ (σ 0) : ℝ) ≤ (μ 0 : ℝ) :=
              Int.cast_le.mpr (hμ.antitone (Fin.zero_le (σ 0)))
            have hy2 : (μ 2 : ℝ) ≤ (μ (σ 2) : ℝ) :=
              Int.cast_le.mpr (hμ.antitone (Fin.le_last (σ 2)))
            have hm0 := mul_le_mul_of_nonneg_left hy0 hd2
            have hm2 := mul_le_mul_of_nonneg_left hy2 hd0
            push_cast at hm0 hm2 ⊢; linarith
    have h := linear_le_of_mem_convexHull c ((μ 0 * lam 2 - μ 2 * lam 0 : ℤ) : ℝ) hc_le hx
    simp only [Fin.sum_univ_three, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero] at h
    push_cast at h ⊢; linarith
  exact ⟨hx_sum, hx_le0, hx_ge2, hx_ineq⟩

end Helpers

/-! ### Part 2: Appendix A Sage matrix computations and `iotaVec` -/

section AppendixASage

/-- The auxiliary partition `ι = (μ₀, |λ| - μ₀ - λ₂, λ₂)` used in Lemmas 4.1 and 4.2. -/
def iotaVec (lam μ : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![μ 0, (lam 0 + lam 1 + lam 2) - μ 0 - lam 2, lam 2]

/-- Definitional formula for `iotaVec`. -/
theorem iotaVec_def (lam μ : Fin 3 → ℤ) :
    iotaVec lam μ = ![μ 0, (lam 0 + lam 1 + lam 2) - μ 0 - lam 2, lam 2] := by
  rfl

/-- Pointwise evaluation of `iotaVec`. -/
@[simp]
theorem iotaVec_apply (lam μ : Fin 3 → ℤ) (i : Fin 3) :
    iotaVec lam μ i = ![μ 0, (lam 0 + lam 1 + lam 2) - μ 0 - lam 2, lam 2] i := by
  rfl

/-- Simplified middle coordinate `iotaVec lam μ 1 = lam 0 + lam 1 - μ 0`. -/
theorem iotaVec_one_eq (lam μ : Fin 3 → ℤ) : iotaVec lam μ 1 = lam 0 + lam 1 - μ 0 := by
  rw [iotaVec_apply]
  dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- Scalar equivariance of `iotaVec`. -/
theorem iotaVec_nsmul (k : ℤ) (lam μ : Fin 3 → ℤ) :
    iotaVec (k • lam) (k • μ) = k • iotaVec lam μ := by
  ext i
  fin_cases i <;> [simp [iotaVec_apply]; (simp [iotaVec_apply]; ring); simp [iotaVec_apply]]

/-- The `3 × 3` matrix `A = [λ, μ, ι]` with columns `λ`, `μ`, and `ι` (`main.tex:578, 736`). -/
def sageMatrix (lam μ : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![(lam 0 : ℝ), (μ 0 : ℝ), (μ 0 : ℝ)],
      ![(lam 1 : ℝ), (μ 1 : ℝ), ((lam 0 + lam 1 - μ 0 : ℤ) : ℝ)],
      ![(lam 2 : ℝ), (μ 2 : ℝ), (lam 2 : ℝ)]]

/-- Definitional formula for `sageMatrix`. -/
theorem sageMatrix_def (lam μ : Fin 3 → ℤ) :
    sageMatrix lam μ =
      Matrix.of
        ![![(lam 0 : ℝ), (μ 0 : ℝ), (μ 0 : ℝ)],
          ![(lam 1 : ℝ), (μ 1 : ℝ), ((lam 0 + lam 1 - μ 0 : ℤ) : ℝ)],
          ![(lam 2 : ℝ), (μ 2 : ℝ), (lam 2 : ℝ)]] := by
  rfl

/-- Entrywise evaluation of `sageMatrix`. -/
@[simp]
theorem sageMatrix_apply (lam μ : Fin 3 → ℤ) (i j : Fin 3) :
    sageMatrix lam μ i j =
      ![![(lam 0 : ℝ), (μ 0 : ℝ), (μ 0 : ℝ)],
        ![(lam 1 : ℝ), (μ 1 : ℝ), ((lam 0 + lam 1 - μ 0 : ℤ) : ℝ)],
        ![(lam 2 : ℝ), (μ 2 : ℝ), (lam 2 : ℝ)]] i j := by
  rfl

private theorem sageMatrix_mulVec_eq (lam μ : Fin 3 → ℤ) (c : Fin 3 → ℝ) :
    (sageMatrix lam μ) *ᵥ c =
      c 0 • LatticePolytope.intCast lam + c 1 • LatticePolytope.intCast μ +
        c 2 • LatticePolytope.intCast (iotaVec lam μ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, LatticePolytope.intCast_apply, sageMatrix_apply]
  fin_cases i
  · simp [iotaVec_apply]; ring
  · simp [iotaVec_apply]; ring
  · simp [iotaVec_apply]; ring

/-- Expanded determinant polynomial of `sageMatrix lam μ` matching the Appendix A Sage output
(`main.tex:741`). -/
theorem sageMatrix_det_expanded (lam μ : Fin 3 → ℤ) :
    (sageMatrix lam μ).det =
      (lam 0 : ℝ) * (lam 2 : ℝ) * (μ 0 : ℝ) - (lam 2 : ℝ) * (μ 0 : ℝ) ^ 2 +
        (lam 0 : ℝ) * (lam 2 : ℝ) * (μ 1 : ℝ) - (lam 2 : ℝ) * (μ 0 : ℝ) * (μ 1 : ℝ) -
        (lam 0 : ℝ) ^ 2 * (μ 2 : ℝ) - (lam 0 : ℝ) * (lam 1 : ℝ) * (μ 2 : ℝ) +
        (lam 0 : ℝ) * (μ 0 : ℝ) * (μ 2 : ℝ) + (lam 1 : ℝ) * (μ 0 : ℝ) * (μ 2 : ℝ) := by
  rw [Matrix.det_fin_three]
  simp only [sageMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- Factored determinant of `sageMatrix lam μ` when `λ` and `μ` have equal coordinate sum
(`main.tex:583`). -/
theorem sageMatrix_det {lam μ : Fin 3 → ℤ} (hsum : lam 0 + lam 1 + lam 2 = μ 0 + μ 1 + μ 2) :
    (sageMatrix lam μ).det =
      ((lam 0 + lam 1 + lam 2 : ℤ) : ℝ) * ((lam 2 - μ 2 : ℤ) : ℝ) *
        ((lam 0 - μ 0 : ℤ) : ℝ) := by
  rw [sageMatrix_det_expanded]
  have hsumR : (lam 0 : ℝ) + (lam 1 : ℝ) + (lam 2 : ℝ) =
      (μ 0 : ℝ) + (μ 1 : ℝ) + (μ 2 : ℝ) := by exact_mod_cast hsum
  have h1 : (μ 1 : ℝ) = (lam 0 : ℝ) + (lam 1 : ℝ) + (lam 2 : ℝ) - (μ 0 : ℝ) - (μ 2 : ℝ) := by
    linarith
  rw [h1]
  push_cast
  ring

/-- Explicit coordinate vector `c` satisfying `c 0 + c 1 + c 2 = 1` and
`(sageMatrix lam μ) *ᵥ c = γ` when `λ` and `μ` have equal coordinate sum (`main.tex:589-591`). -/
theorem sageMatrix_mulVec_gamma {lam μ : Fin 3 → ℤ}
    (hsum : lam 0 + lam 1 + lam 2 = μ 0 + μ 1 + μ 2)
    (h0 : lam 0 ≠ μ 0) (h2 : lam 2 ≠ μ 2) :
    let c : Fin 3 → ℝ :=
      ![1 / ((lam 0 : ℝ) - (μ 0 : ℝ)), 1 / ((lam 2 : ℝ) - (μ 2 : ℝ)),
        1 + ((lam 1 : ℝ) - (μ 1 : ℝ)) /
          (((lam 0 : ℝ) - (μ 0 : ℝ)) * ((lam 2 : ℝ) - (μ 2 : ℝ)))]
    c 0 + c 1 + c 2 = 1 ∧
      (sageMatrix lam μ) *ᵥ c =
        LatticePolytope.intCast
          ![μ 0 + 1, (lam 0 + lam 1 + lam 2) - μ 0 - lam 2, lam 2 - 1] := by
  have hd0 : (lam 0 : ℝ) - (μ 0 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h0)
  have hd2 : (lam 2 : ℝ) - (μ 2 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h2)
  have hsumR : (lam 0 : ℝ) + (lam 1 : ℝ) + (lam 2 : ℝ) =
      (μ 0 : ℝ) + (μ 1 : ℝ) + (μ 2 : ℝ) := by exact_mod_cast hsum
  have hμ1 : (μ 1 : ℝ) = (lam 0 : ℝ) + (lam 1 : ℝ) + (lam 2 : ℝ) - (μ 0 : ℝ) - (μ 2 : ℝ) := by
    linarith
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hμ1]
    field_simp [hd0, hd2]
    ring
  · ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sageMatrix_apply,
      LatticePolytope.intCast_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fin_cases i
    · dsimp only; push_cast; rw [hμ1]; field_simp [hd0, hd2]; ring
    · dsimp only; push_cast; rw [hμ1]; field_simp [hd0, hd2]; ring
    · dsimp only; push_cast; rw [hμ1]; field_simp [hd0, hd2]; ring

/-- Verification of the general Sage inverse output vector `B * gamma` from Appendix A
(`main.tex:751-755`) whenever `(sageMatrix lam μ).det ≠ 0`. -/
theorem sageMatrix_mulVec_sage_inverse {lam μ : Fin 3 → ℤ}
    (hdet : (sageMatrix lam μ).det ≠ 0) :
    let a : ℝ := (lam 0 : ℝ)
    let b : ℝ := (lam 1 : ℝ)
    let c : ℝ := (lam 2 : ℝ)
    let d : ℝ := (μ 0 : ℝ)
    let e : ℝ := (μ 1 : ℝ)
    let f : ℝ := (μ 2 : ℝ)
    let detA : ℝ := (sageMatrix lam μ).det
    let denom1 : ℝ := c * d + c * e - (a + b) * f
    let x : Fin 3 → ℝ :=
      ![-((a + b) * d - d ^ 2 - (c + d) * e + (a + b - d) * f) / detA,
        (a + b + c) / denom1,
        -(c * d ^ 2 - (a * c + b) * d - ((a - 1) * c - c * d - a) * e +
          (a ^ 2 + (a - 1) * b - (a + b) * d) * f) / detA]
    denom1 ≠ 0 ∧
      (sageMatrix lam μ) *ᵥ x =
        LatticePolytope.intCast ![μ 0 + 1, lam 0 + lam 1 - μ 0, lam 2 - 1] := by
  dsimp only
  have hfac : (sageMatrix lam μ).det =
      ((lam 0 : ℝ) - (μ 0 : ℝ)) *
        ((lam 2 : ℝ) * (μ 0 : ℝ) + (lam 2 : ℝ) * (μ 1 : ℝ) -
          ((lam 0 : ℝ) + (lam 1 : ℝ)) * (μ 2 : ℝ)) := by
    rw [sageMatrix_det_expanded]; ring
  have hdenom :
      (lam 2 : ℝ) * (μ 0 : ℝ) + (lam 2 : ℝ) * (μ 1 : ℝ) -
        ((lam 0 : ℝ) + (lam 1 : ℝ)) * (μ 2 : ℝ) ≠ 0 :=
    right_ne_zero_of_mul (hfac ▸ hdet)
  refine ⟨hdenom, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sageMatrix_apply,
    LatticePolytope.intCast_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  apply mul_left_cancel₀ hdet
  have hcancel_det : ∀ z : ℝ, (sageMatrix lam μ).det * (z / (sageMatrix lam μ).det) = z :=
    fun z ↦ mul_div_cancel₀ z hdet
  have hcancel_denom : ∀ z : ℝ,
      (sageMatrix lam μ).det * (z / ((lam 2 : ℝ) * (μ 0 : ℝ) + (lam 2 : ℝ) * (μ 1 : ℝ) -
        ((lam 0 : ℝ) + (lam 1 : ℝ)) * (μ 2 : ℝ))) = ((lam 0 : ℝ) - (μ 0 : ℝ)) * z := fun z ↦ by
    conv_lhs => rw [hfac]
    rw [mul_assoc, mul_div_cancel₀ z hdenom]
  fin_cases i
  · dsimp only
    rw [mul_add, mul_add, mul_left_comm _ _ (_ / _), hcancel_det,
      mul_left_comm _ _ (_ / _), hcancel_denom,
      mul_left_comm _ _ (_ / _), hcancel_det, hfac]
    push_cast; ring
  · dsimp only
    rw [mul_add, mul_add, mul_left_comm _ _ (_ / _), hcancel_det,
      mul_left_comm _ _ (_ / _), hcancel_denom,
      mul_left_comm _ _ (_ / _), hcancel_det, hfac]
    push_cast; ring
  · dsimp only
    rw [mul_add, mul_add, mul_left_comm _ _ (_ / _), hcancel_det,
      mul_left_comm _ _ (_ / _), hcancel_denom,
      mul_left_comm _ _ (_ / _), hcancel_det, hfac]
    push_cast; ring

end AppendixASage

/-! ### Part 3: Lemma 4.1 -/

section Lemma41

private theorem isPartitionVec_iotaVec {lam μ : Fin 3 → ℤ}
    (hlam : IsPartitionVec lam) (hμ : IsPartitionVec μ)
    (hsum : ∑ i, lam i = ∑ i, μ i) (h0 : μ 0 < lam 0) (h2 : μ 2 < lam 2) :
    IsPartitionVec (iotaVec lam μ) ∧ DominatesVec (iotaVec lam μ) lam := by
  have h12 : lam 2 ≤ lam 1 := hlam.antitone (by decide : (1 : Fin 3) ≤ 2)
  have h01_μ : μ 1 ≤ μ 0 := hμ.antitone (by decide : (0 : Fin 3) ≤ 1)
  have hl2 : 0 ≤ lam 2 := hlam.nonneg 2
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  have hiota_eq : iotaVec lam μ = ![μ 0, lam 0 + lam 1 - μ 0, lam 2] := by
    ext i
    fin_cases i
    · rfl
    · exact iotaVec_one_eq lam μ
    · rfl
  rw [hiota_eq]
  refine ⟨isPartitionVec_fin3 (by omega) (by omega) hl2, ?_⟩
  rw [dominatesVec_fin3_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by omega, h0.le, by omega⟩

/-- Coordinate-wise refinement of **Lemma 4.1** (`lem:same_size_differ_1`, `main.tex:561-602`):
for two maximal partitions `λ, μ ∈ MLP P` of the same size with `μ₀ < λ₀`, we have `μ₂ < λ₂`,
`μ₁ - λ₁ ≥ 2`, and `λ₀ - μ₀ = 1 ∨ λ₂ - μ₂ = 1`. -/
theorem lem_same_size_cases {P : Set (Fin 3 → ℝ)} (hP : IsTwoPartitionMaximal P)
    {lam μ : Fin 3 → ℤ} (hlam : lam ∈ MLP P) (hμ : μ ∈ MLP P)
    (hsum : ∑ i, lam i = ∑ i, μ i) (h0 : μ 0 < lam 0) :
    μ 2 < lam 2 ∧ 2 ≤ μ 1 - lam 1 ∧ (lam 0 - μ 0 = 1 ∨ lam 2 - μ 2 = 1) := by
  rcases isTwoPartitionMaximal_iff.mp hP with ⟨hP_lat, hsymm, lam₀, μ₀, _, hMLP_eq⟩
  have hne : lam ≠ μ := fun h ↦ by subst h; omega
  have h21 : ¬ DominatesVec μ lam := not_dominatesVec_of_mem_MLP hμ hlam hne.symm
  obtain ⟨h2, h1_diff⟩ := lt_two_of_incomp_lt_zero hsum h21 h0
  refine ⟨h2, by omega, ?_⟩
  by_contra hboth
  push Not at hboth
  have hd0 : 2 ≤ lam 0 - μ 0 := by omega
  have hd2 : 2 ≤ lam 2 - μ 2 := by omega
  have hlamLP := mem_LP_iff.mp (MLP_subset_LP P hlam)
  have hμLP := mem_LP_iff.mp (MLP_subset_LP P hμ)
  obtain ⟨hiota_part, hiota_dom⟩ := isPartitionVec_iotaVec hlamLP.2 hμLP.2 hsum h0 h2
  have hiotaP : LatticePolytope.intCast (iotaVec lam μ) ∈ P :=
    intCast_mem_of_dominatesVec hP_lat hsymm hlamLP.1 hlamLP.2 hiota_part hiota_dom
  let γ : Fin 3 → ℤ := ![μ 0 + 1, (lam 0 + lam 1 + lam 2) - μ 0 - lam 2, lam 2 - 1]
  have hγ_part : IsPartitionVec γ := by
    have hlam12 : lam 2 ≤ lam 1 := hlamLP.2.antitone (by decide : (1 : Fin 3) ≤ 2)
    have hμ01 : μ 1 ≤ μ 0 := hμLP.2.antitone (by decide : (0 : Fin 3) ≤ 1)
    have hμ2 : 0 ≤ μ 2 := hμLP.2.nonneg 2
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
    exact isPartitionVec_fin3 (by omega) (by omega) (by omega)
  have hsum_three : lam 0 + lam 1 + lam 2 = μ 0 + μ 1 + μ 2 := by
    simpa [Fin.sum_univ_three] using hsum
  obtain ⟨hc_sum, hc_mul⟩ :=
    sageMatrix_mulVec_gamma hsum_three (by omega : lam 0 ≠ μ 0) (by omega : lam 2 ≠ μ 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc_sum
  let c0 : ℝ := 1 / ((lam 0 : ℝ) - (μ 0 : ℝ))
  let c1 : ℝ := 1 / ((lam 2 : ℝ) - (μ 2 : ℝ))
  let c2 : ℝ :=
    1 + ((lam 1 : ℝ) - (μ 1 : ℝ)) / (((lam 0 : ℝ) - (μ 0 : ℝ)) * ((lam 2 : ℝ) - (μ 2 : ℝ)))
  have hc0_pos : 0 < c0 := div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < lam 0 - μ 0))
  have hc1_pos : 0 < c1 := div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < lam 2 - μ 2))
  have hc0_le : c0 ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hd0)
  have hc1_le : c1 ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hd2)
  have hc2_nn : 0 ≤ c2 := by
    change c0 + c1 + c2 = 1 at hc_sum
    linarith
  have hγP : LatticePolytope.intCast γ ∈ P := by
    have hcomb :
        LatticePolytope.intCast γ =
          c0 • LatticePolytope.intCast lam + c1 • LatticePolytope.intCast μ +
            c2 • LatticePolytope.intCast (iotaVec lam μ) := by
      rw [← hc_mul, sageMatrix_mulVec_eq]; rfl
    rw [hcomb]
    refine convexHull_min ?_ hP_lat.convex
      (mem_convexHull_triple_of_combo hc0_pos.le hc1_pos.le hc2_nn hc_sum)
    rintro y (rfl | rfl | rfl)
    exacts [hlamLP.1, hμLP.1, hiotaP]
  obtain ⟨w, hwMLP, hγw⟩ := exists_mem_MLP_dominatesVec hP_lat (mem_LP_iff.mpr ⟨hγP, hγ_part⟩)
  have hw_mem : w ∈ ({lam, μ} : Set (Fin 3 → ℤ)) :=
    (mlp_eq_pair_of_mem hMLP_eq hlam hμ hne) ▸ hwMLP
  rcases hw_mem with rfl | rfl
  · have hdom := (dominatesVec_fin3_iff.mp hγw).2.2
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one] at hdom; omega
  · have hdom := (dominatesVec_fin3_iff.mp hγw).2.1
    simp only [γ, Matrix.cons_val_zero] at hdom; omega

/-- **Lemma 4.1** (`lem:same_size_differ_1`, `main.tex:561-602`): if `P ⊆ ℝ³` is 2-partition
maximal and `λ, μ ∈ MLP P` are distinct maximal partitions of the same size, then
`|λ_i - μ_i| = 1` for some `i : Fin 3`. -/
theorem lem_same_size_differ_1 {P : Set (Fin 3 → ℝ)} (hP : IsTwoPartitionMaximal P)
    {lam μ : Fin 3 → ℤ} (hlam : lam ∈ MLP P) (hμ : μ ∈ MLP P)
    (hne : lam ≠ μ) (hsum : ∑ i, lam i = ∑ i, μ i) :
    ∃ i : Fin 3, (lam i - μ i).natAbs = 1 := by
  have h12 : ¬ DominatesVec lam μ := not_dominatesVec_of_mem_MLP hlam hμ hne
  have h21 : ¬ DominatesVec μ lam := not_dominatesVec_of_mem_MLP hμ hlam hne.symm
  rcases lt_or_gt_of_ne (ne_zero_coord_of_incomp hsum h12 h21) with h0 | h0
  · obtain ⟨_, _, hcase⟩ := lem_same_size_cases hP hμ hlam hsum.symm h0
    rcases hcase with h | h
    · exact ⟨0, by rw [← Int.natAbs_neg, neg_sub, h]; rfl⟩
    · exact ⟨2, by rw [← Int.natAbs_neg, neg_sub, h]; rfl⟩
  · obtain ⟨_, _, hcase⟩ := lem_same_size_cases hP hlam hμ hsum h0
    rcases hcase with h | h
    · exact ⟨0, by rw [h]; rfl⟩
    · exact ⟨2, by rw [h]; rfl⟩

end Lemma41

end

end Papers.arxiv_2501_04191
