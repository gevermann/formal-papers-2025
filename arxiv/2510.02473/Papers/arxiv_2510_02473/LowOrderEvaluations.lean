module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton Sawczuk, Edinah Gnang, "Two Proofs
   of the Hamiltonian Cycle Identity", arXiv:2510.02473 (v1), https://arxiv.org/abs/2510.02473v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2510_02473.Defs
public import Papers.arxiv_2510_02473.HamiltonianPath

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Low-Order Evaluations and Unordered-Pair Discrepancy Witnesses

Explicit low-order (`Fin 1`, `Fin 2`, `Fin 3`) polynomial evaluations from Sawczuk and Gnang,
*Two Proofs of the Hamiltonian Cycle Identity* (`arXiv:2510.02473v1`), together with concrete
`2 × 2` integer-matrix counterexamples confirming that `{i, j} ⊆ T ⊆ [n]` in the Hamiltonian path
identity (`main.tex:622, 676`) must be indexed over ordered pairs `(i, j) ∈ T × T` rather than
unordered pairs:

1. **Introductory Permanent and Hamiltonian Cycle Examples** (`main.tex:51–101`, `127–142`,
   `164–206`): `permanent_fin_two_example`, `cyclicSum_fin_three`, and
   `hamCycleIdentity_fin_three_example`.
2. **Low-Order Hamiltonian Path Evaluations**: `hamPathPoly_fin_one`, `hamPathPoly_fin_two`, and
   `hamPathPoly_fin_three`.
3. **Unordered `{i, j}` Counterexamples** (`main.tex:622, 676`):
   `hamPathPoly_unordered_pair_counterexample` (`i ≤ j` representative gives `10 ≠ 13`) and
   `hamPathPoly_unordered_rep_counterexample` (showing that **every** choice of ordered pair
   representative `rep : Sym2 (Fin 2) → Fin 2 × Fin 2` with `∀ s, s((rep s).1, (rep s).2) = s`
   evaluates the unordered-pair sum on `A = ![![1, 2], ![3, 5]]` to `10` or `3`, never
   `hamPathPoly A = 13`).

## Main declarations

- `Papers.arxiv_2510_02473.permanent_fin_two_example`,
  `Papers.arxiv_2510_02473.cyclicSum_fin_three`,
  `Papers.arxiv_2510_02473.hamCycleIdentity_fin_three_example`
- `Papers.arxiv_2510_02473.hamPathPoly_fin_one`,
  `Papers.arxiv_2510_02473.hamPathPoly_fin_two`,
  `Papers.arxiv_2510_02473.hamPathPoly_fin_three`
- `Papers.arxiv_2510_02473.unorderedPairTerm`,
  `Papers.arxiv_2510_02473.hamPathPoly_unordered_pair_counterexample`,
  `Papers.arxiv_2510_02473.hamPathPoly_unordered_rep_counterexample`

## Source correspondence

Corresponds to `main.tex`:
- Example (`main.tex:51–101`, `n = 3` Hamiltonian cycles): `cyclicSum_fin_three`
- Example (`main.tex:127–142`, `n = 3` Hamiltonian cycle identity):
  `hamCycleIdentity_fin_three_example`
- Example (`main.tex:164–206`, `n = 2` permanent): `permanent_fin_two_example`
- Section 3 Hamiltonian path evaluations and unordered-pair discrepancy (`main.tex:619–678`):
  `hamPathPoly_fin_one`, `hamPathPoly_fin_two`, `hamPathPoly_fin_three`,
  `hamPathPoly_unordered_pair_counterexample`, `hamPathPoly_unordered_rep_counterexample`

## Formalization Notes

- Witnesses the unordered-pair notation discrepancy in `main.tex:622` and `main.tex:676`
  (`hamPathPoly_unordered_pair_counterexample`, `hamPathPoly_unordered_rep_counterexample`; see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2510_02473

open Finset Function
open scoped Matrix

/-! ### Introductory Examples (`n = 2` and `n = 3`) -/

section IntroExamples

variable {R : Type*}

private lemma equiv_perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h0 : σ 0 = 0
  · left
    have h1 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    have h1' : σ 1 = 1 := by omega
    refine Equiv.ext fun i ↦ ?_
    fin_cases i <;> simp [h0, h1']
  · right
    have h0' : σ 0 = 1 := by omega
    have h1 : σ 1 = 0 := by
      have hne : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0'.symm)) (by decide)
      omega
    refine Equiv.ext fun i ↦ ?_
    fin_cases i <;> simp [h0', h1]

/-- Introductory `n = 2` permanent example (`main.tex:169–173`):
`A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0`. -/
theorem permanent_fin_two_example [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simpa [Finset.mem_insert, Finset.mem_singleton] using equiv_perm_fin_two_cases σ
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [huniv, Finset.sum_pair hne, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [Matrix.transpose_apply]

private lemma isSpanningCycle_finRotate_inv {n : ℕ} (hn : 1 ≤ n) :
    (finRotate n)⁻¹.IsSpanningCycle :=
  Equiv.Perm.isSpanningCycle_inv_iff.mpr (Equiv.Perm.isSpanningCycle_finRotate hn)

private lemma equiv_perm_fin_three_isSpanningCycle_cases (σ : Equiv.Perm (Fin 3))
    (hσ : σ.IsSpanningCycle) :
    σ = finRotate 3 ∨ σ = (finRotate 3)⁻¹ := by
  have hfix : ∀ x : Fin 3, σ x ≠ x := fun x hx ↦ by
    have hpow : ∀ k : ℕ, (σ ^ k) x = x := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]
    have hne_exists : ∃ y : Fin 3, x ≠ y := by fin_cases x <;> [exact ⟨1, by decide⟩;
      exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    obtain ⟨y, hxy⟩ := hne_exists
    obtain ⟨k, hk⟩ := hσ.2 x y
    rw [hpow k] at hk
    exact hxy hk
  have h0ne : σ 0 ≠ 0 := hfix 0
  rcases (by omega : σ 0 = 1 ∨ σ 0 = 2) with h01 | h02
  · left
    have h12 : σ 1 = 2 := by
      have hne0 : σ 1 ≠ 0 := by
        intro h10
        have h2 : σ 2 = 2 := by
          have h20 : σ 2 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h10.symm)) (by decide)
          have h21 : σ 2 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h01.symm)) (by decide)
          omega
        exact hfix 2 h2
      have hne1 : σ 1 ≠ 1 := hfix 1
      omega
    have h20 : σ 2 = 0 := by
      have h21 : σ 2 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h01.symm)) (by decide)
      have h22 : σ 2 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans h12.symm)) (by decide)
      omega
    have hr0 : finRotate 3 0 = 1 := by decide
    have hr1 : finRotate 3 1 = 2 := by decide
    have hr2 : finRotate 3 2 = 0 := by decide
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · exact h01.trans hr0.symm
    · exact h12.trans hr1.symm
    · exact h20.trans hr2.symm
  · right
    have h21 : σ 2 = 1 := by
      have hne0 : σ 2 ≠ 0 := by
        intro h20
        have h1 : σ 1 = 1 := by
          have h10 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h20.symm)) (by decide)
          have h12 : σ 1 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans h02.symm)) (by decide)
          omega
        exact hfix 1 h1
      have hne2 : σ 2 ≠ 2 := hfix 2
      omega
    have h10 : σ 1 = 0 := by
      have h12 : σ 1 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans h02.symm)) (by decide)
      have h11 : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h21.symm)) (by decide)
      omega
    have hr0 : (finRotate 3)⁻¹ 0 = 2 := by decide
    have hr1 : (finRotate 3)⁻¹ 1 = 0 := by decide
    have hr2 : (finRotate 3)⁻¹ 2 = 1 := by decide
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · exact h02.trans hr0.symm
    · exact h10.trans hr1.symm
    · exact h21.trans hr2.symm

/-- Introductory `n = 3` Hamiltonian cycle polynomial example (`main.tex:54`):
`P_{HC_3}(A) = a_{12} a_{23} a_{31} + a_{13} a_{21} a_{32}`. -/
theorem cyclicSum_fin_three [CommSemiring R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.cyclicSum = A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 := by
  classical
  rw [Matrix.cyclicSum_def]
  let c₁ : Equiv.Perm (Fin 3) := finRotate 3
  let c₂ : Equiv.Perm (Fin 3) := (finRotate 3)⁻¹
  have hc₁ : c₁.IsSpanningCycle := Equiv.Perm.isSpanningCycle_finRotate (by decide)
  have hc₂ : c₂.IsSpanningCycle := isSpanningCycle_finRotate_inv (by decide)
  have hfilt : (Finset.univ.filter (Equiv.Perm.IsSpanningCycle (ι := Fin 3))) = {c₁, c₂} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨equiv_perm_fin_three_isSpanningCycle_cases σ, fun h ↦ by
      rcases h with rfl | rfl <;> assumption⟩
  have hne : c₁ ≠ c₂ := by decide
  rw [hfilt, Finset.sum_pair hne, Fin.prod_univ_three, Fin.prod_univ_three]
  have h01 : c₁ 0 = 1 := by decide
  have h12 : c₁ 1 = 2 := by decide
  have h20 : c₁ 2 = 0 := by decide
  have g02 : c₂ 0 = 2 := by decide
  have g10 : c₂ 1 = 0 := by decide
  have g21 : c₂ 2 = 1 := by decide
  rw [h01, h12, h20, g02, g10, g21]

private lemma submatrix_compl_fin_three_perm_singleton [CommSemiring R]
    (A : Matrix (Fin 3) (Fin 3) R) (k : Fin 3) (i j : Fin 3) (hi : i < j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    (A.submatrix (Subtype.val : ↥({k}ᶜ : Finset (Fin 3)) → Fin 3)
      Subtype.val).permanent = A i i * A j j + A i j * A j i := by
  let e : Fin 2 ≃ ↥({k}ᶜ : Finset (Fin 3)) :=
    { toFun := ![⟨i, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hik)⟩,
        ⟨j, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hjk)⟩]
      invFun := fun x ↦ if x.1 = i then 0 else 1
      left_inv := fun a ↦ by fin_cases a <;> simp [hi.ne.symm]
      right_inv := fun x ↦ by
        have hx : x.1 ≠ k := Finset.notMem_singleton.mp (Finset.mem_compl.mp x.2)
        have hdisj : x.1 = i ∨ x.1 = j := by omega
        rcases hdisj with h | h
        · exact Subtype.ext (by simp [h])
        · exact Subtype.ext (by simp [h, hi.ne.symm]) }
  rw [← rectPermanent_self, rectPermanent_eq_submatrix_permanent A _ _ e e,
    permanent_fin_two_example]
  simp [e]

private lemma permanent_fin_three_expand [CommSemiring R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.permanent =
      A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 + A 0 1 * A 1 0 * A 2 2 +
        A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 + A 0 2 * A 1 1 * A 2 0 := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, finRotate 3, (finRotate 3)⁻¹, Equiv.swap 0 2} := by
    decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three, Matrix.transpose_apply]
  have h0 : ∀ x : Fin 3, (1 : Equiv.Perm (Fin 3)) x = x := fun _ ↦ rfl
  have h10 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have h11 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have h12 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have h20 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have h21 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have h22 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have h30 : finRotate 3 0 = 1 := by decide
  have h31 : finRotate 3 1 = 2 := by decide
  have h32 : finRotate 3 2 = 0 := by decide
  have h40 : (finRotate 3)⁻¹ 0 = 2 := by decide
  have h41 : (finRotate 3)⁻¹ 1 = 0 := by decide
  have h42 : (finRotate 3)⁻¹ 2 = 1 := by decide
  have h50 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have h51 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h52 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  rw [h0 0, h0 1, h0 2, h10, h11, h12, h20, h21, h22, h30, h31, h32,
    h40, h41, h42, h50, h51, h52]
  ring

/-- Introductory `n = 3` Hamiltonian cycle identity expansion and cancellation
(`main.tex:127–142`): expanding over `S ∈ {∅, {0}, {1}, {0, 1}}` yields the `4`-term
determinant-permanent sum and cancels non-Hamiltonian permutations to `A.cyclicSum`. -/
theorem hamCycleIdentity_fin_three_example [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    (∑ S ∈ (Finset.univ.erase (2 : Fin 3)).powerset,
      (-A).principalMinor S *
        (A.submatrix (Subtype.val : ↥(Sᶜ : Finset (Fin 3)) → Fin 3) Subtype.val).permanent) =
      A.permanent + (-A 0 0) * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
        (-A 1 1) * (A 0 0 * A 2 2 + A 0 2 * A 2 0) +
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) * A 2 2 ∧
    A.cyclicSum =
      ∑ S ∈ (Finset.univ.erase (2 : Fin 3)).powerset,
        (-A).principalMinor S *
          (A.submatrix (Subtype.val : ↥(Sᶜ : Finset (Fin 3)) → Fin 3) Subtype.val).permanent := by
  have hpow : (Finset.univ.erase (2 : Fin 3)).powerset =
      {∅, {0}, {1}, {0, 1}} := by decide
  have h0_perm :
      (A.submatrix (Subtype.val : ↥((∅ : Finset (Fin 3))ᶜ : Finset (Fin 3)) → Fin 3)
        Subtype.val).permanent = A.permanent := by
    let e : Fin 3 ≃ ↥((∅ : Finset (Fin 3))ᶜ : Finset (Fin 3)) :=
      { toFun := fun i ↦ ⟨i, Finset.mem_compl.mpr (Finset.notMem_empty i)⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← rectPermanent_self, rectPermanent_eq_submatrix_permanent A _ _ e e]
    rfl
  have hpm01 : (-A).principalMinor ({0, 1} : Finset (Fin 3)) =
      A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    rw [Matrix.principalMinor_def]
    let e : Fin 2 ≃ ↥({0, 1} : Finset (Fin 3)) :=
      { toFun := ![⟨0, by decide⟩, ⟨1, by decide⟩]
        invFun := fun x ↦ if x.1 = 0 then 0 else 1
        left_inv := fun a ↦ by fin_cases a <;> decide
        right_inv := fun x ↦ by
          have hx := x.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h <;> exact Subtype.ext (by simp [h]) }
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    simp [e]
  have hp2 :
      (A.submatrix (Subtype.val : ↥(({0, 1} : Finset (Fin 3))ᶜ : Finset (Fin 3)) → Fin 3)
        Subtype.val).permanent = A 2 2 := by
    let _ : Unique ↥(({0, 1} : Finset (Fin 3))ᶜ : Finset (Fin 3)) :=
      { default := ⟨2, by decide⟩
        uniq := fun x ↦ Subtype.ext <| by
          obtain ⟨v, hv⟩ := x
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          fin_cases v <;> simp_all }
    rw [Matrix.permanent_unique]
    rfl
  have hexp :
      (∑ S ∈ (Finset.univ.erase (2 : Fin 3)).powerset,
        (-A).principalMinor S *
          (A.submatrix (Subtype.val : ↥(Sᶜ : Finset (Fin 3)) → Fin 3) Subtype.val).permanent) =
        A.permanent + (-A 0 0) * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
          (-A 1 1) * (A 0 0 * A 2 2 + A 0 2 * A 2 0) +
          (A 0 0 * A 1 1 - A 0 1 * A 1 0) * A 2 2 := by
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Matrix.principalMinor_empty, h0_perm,
      Matrix.principalMinor_singleton, Matrix.principalMinor_singleton,
      submatrix_compl_fin_three_perm_singleton A 0 1 2 (by decide) (by decide) (by decide),
      submatrix_compl_fin_three_perm_singleton A 1 0 2 (by decide) (by decide) (by decide),
      hpm01, hp2]
    simp only [Matrix.neg_apply]
    ring
  refine ⟨hexp, ?_⟩
  rw [hexp, permanent_fin_three_expand, cyclicSum_fin_three]
  ring

end IntroExamples

/-! ### Low-Order Hamiltonian Path Evaluations and Unordered `{i, j}` Counterexamples -/

section PathEvaluationsAndCounterexamples

variable {R : Type*}

/-- On `Fin 1`, `hamPathPoly A = A 0 0`. -/
theorem hamPathPoly_fin_one [CommSemiring R] (A : Matrix (Fin 1) (Fin 1) R) :
    hamPathPoly A = A 0 0 := by
  rw [hamPathPoly_eq_sum]
  have huniv : functionalPathSet (Fin 1) = {fun _ ↦ 0} := by
    ext f
    have hf : f = fun _ ↦ 0 := funext fun x ↦ Subsingleton.elim (f x) 0
    subst hf
    simp only [mem_functionalPathSet_iff, Finset.mem_singleton, iff_true, isFunctionalPath_iff]
    exact ⟨0, 0, (isFunctionalPathFromTo_iff 0 0 _).mpr
      ⟨rfl, fun v ↦ ⟨0, Subsingleton.elim 0 v⟩⟩⟩
  rw [huniv, Finset.sum_singleton, edgeWeight_def, Fin.prod_univ_one]

private lemma fin_two_isFunctionalPathFromTo_zero_one_iff (f : Fin 2 → Fin 2) :
    IsFunctionalPathFromTo 0 1 f ↔ f = fun _ ↦ 1 := by
  constructor
  · intro hf
    have h1 : f 1 = 1 := ((isFunctionalPathFromTo_iff 0 1 f).mp hf).1
    have h0ne : f 0 ≠ 0 := hf.not_exists_apply_eq 0
    have h0 : f 0 = 1 := by omega
    funext x
    fin_cases x <;> simp [h0, h1]
  · rintro rfl
    rw [isFunctionalPathFromTo_iff]
    refine ⟨rfl, fun v ↦ ?_⟩
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma fin_two_isFunctionalPathFromTo_one_zero_iff (f : Fin 2 → Fin 2) :
    IsFunctionalPathFromTo 1 0 f ↔ f = fun _ ↦ 0 := by
  constructor
  · intro hf
    have h0 : f 0 = 0 := ((isFunctionalPathFromTo_iff 1 0 f).mp hf).1
    have h1ne : f 1 ≠ 1 := hf.not_exists_apply_eq 1
    have h1 : f 1 = 0 := by omega
    funext x
    fin_cases x <;> simp [h0, h1]
  · rintro rfl
    rw [isFunctionalPathFromTo_iff]
    refine ⟨rfl, fun v ↦ ?_⟩
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/-- On `Fin 2`, `hamPathPoly A = A 0 0 * A 1 0 + A 0 1 * A 1 1`. -/
theorem hamPathPoly_fin_two [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) :
    hamPathPoly A = A 0 0 * A 1 0 + A 0 1 * A 1 1 := by
  rw [hamPathPoly_eq_sum_pairs, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : functionalPathFromToSet (0 : Fin 2) 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    have hp := mem_functionalPathFromToSet_iff.mp hf
    exact hp.not_exists_apply_eq 0 ((isFunctionalPathFromTo_iff 0 0 f).mp hp).1
  have h11 : functionalPathFromToSet (1 : Fin 2) 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    have hp := mem_functionalPathFromToSet_iff.mp hf
    exact hp.not_exists_apply_eq 1 ((isFunctionalPathFromTo_iff 1 1 f).mp hp).1
  have h01 : functionalPathFromToSet (0 : Fin 2) 1 = {fun _ ↦ 1} := by
    ext f
    simp only [mem_functionalPathFromToSet_iff, Finset.mem_singleton,
      fin_two_isFunctionalPathFromTo_zero_one_iff]
  have h10 : functionalPathFromToSet (1 : Fin 2) 0 = {fun _ ↦ 0} := by
    ext f
    simp only [mem_functionalPathFromToSet_iff, Finset.mem_singleton,
      fin_two_isFunctionalPathFromTo_one_zero_iff]
  rw [h00, h11, h01, h10, Finset.sum_empty, Finset.sum_singleton, Finset.sum_singleton, zero_add,
    add_zero, edgeWeight_def, edgeWeight_def, Fin.prod_univ_two, Fin.prod_univ_two, add_comm]

/-- Canonical ordered-representative evaluation on `Sym2 (Fin 2)` choosing `i ≤ j` for the
Hamiltonian path summand on `A` and `T`. -/
def unorderedPairTerm (A : Matrix (Fin 2) (Fin 2) R) [CommRing R]
    (T : Finset (Fin 2)) (s : Sym2 (Fin 2)) : R :=
  Sym2.lift
    ⟨fun i j ↦
      if i ≤ j then
        A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i)
      else
        A i i * (-A).principalMinor Tᶜ * rectPermanent A (T.erase i) (T.erase j),
      fun a b ↦ by
        rcases lt_trichotomy a b with hab | rfl | hba
        · simp [hab.le, not_le.mpr hab]
        · simp
        · simp [hba.le, not_le.mpr hba]⟩
    s

/-- Definitional expansion of `unorderedPairTerm`. -/
theorem unorderedPairTerm_def [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (T : Finset (Fin 2)) (s : Sym2 (Fin 2)) :
    unorderedPairTerm A T s =
      Sym2.lift
        ⟨fun i j ↦
          if i ≤ j then
            A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i)
          else
            A i i * (-A).principalMinor Tᶜ * rectPermanent A (T.erase i) (T.erase j),
          fun a b ↦ by
            rcases lt_trichotomy a b with hab | rfl | hba
            · simp [hab.le, not_le.mpr hab]
            · simp
            · simp [hba.le, not_le.mpr hba]⟩
        s := by rfl

@[simp, grind =]
theorem unorderedPairTerm_mk_of_le [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (T : Finset (Fin 2)) {i j : Fin 2} (hij : i ≤ j) :
    unorderedPairTerm A T s(i, j) =
      A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i) := by
  rw [unorderedPairTerm_def, Sym2.lift_mk]
  dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd hij h

/-- Counterexample showing that `{i, j} ⊆ T` in the Hamiltonian path identity cannot be read as a
sum over unordered pairs `s : Sym2 (Fin 2)` under `i ≤ j` (whether including diagonal `i = j` pairs
or restricting to strict `2`-element `i < j` subsets): for `A = Matrix.of ![![1, 2], ![3, 5]]`,
`hamPathPoly A = 13`, whereas both unordered-pair sums equal `10 ≠ 13`. -/
theorem hamPathPoly_unordered_pair_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![(1 : ℤ), 2], ![3, 5]]
    hamPathPoly A = 13 ∧
      (∑ T : Finset (Fin 2),
        ∑ s : Sym2 (Fin 2) with ∀ x ∈ s, x ∈ T, unorderedPairTerm A T s) = 10 ∧
      (∑ T : Finset (Fin 2),
        ∑ s : Sym2 (Fin 2) with ¬ s.IsDiag ∧ ∀ x ∈ s, x ∈ T, unorderedPairTerm A T s) = 10 ∧
      (∑ T : Finset (Fin 2),
        ∑ s : Sym2 (Fin 2) with ∀ x ∈ s, x ∈ T, unorderedPairTerm A T s) ≠ hamPathPoly A ∧
      (∑ T : Finset (Fin 2),
        ∑ s : Sym2 (Fin 2) with ¬ s.IsDiag ∧ ∀ x ∈ s, x ∈ T, unorderedPairTerm A T s) ≠
        hamPathPoly A := by
  intro A
  have hpoly : hamPathPoly A = 13 := by
    rw [hamPathPoly_fin_two]
    decide
  have hsym2_univ : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(0, 1), s(1, 1)} := by
    decide
  have hne00_01 : (s(0, 0) : Sym2 (Fin 2)) ≠ s(0, 1) := by decide
  have hne01_11 : (s(0, 1) : Sym2 (Fin 2)) ≠ s(1, 1) := by decide
  have hne00_11 : (s(0, 0) : Sym2 (Fin 2)) ≠ s(1, 1) := by decide
  have hmem00 : ∀ T : Finset (Fin 2), (∀ x ∈ (s(0, 0) : Sym2 (Fin 2)), x ∈ T) ↔ (0 : Fin 2) ∈ T :=
    fun T ↦ by simp
  have hmem01 : ∀ T : Finset (Fin 2),
      (∀ x ∈ (s(0, 1) : Sym2 (Fin 2)), x ∈ T) ↔ (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T :=
    fun T ↦ by simp
  have hmem11 : ∀ T : Finset (Fin 2), (∀ x ∈ (s(1, 1) : Sym2 (Fin 2)), x ∈ T) ↔ (1 : Fin 2) ∈ T :=
    fun T ↦ by simp
  have h01_val :
      (∑ T : Finset (Fin 2) with (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T,
        A 1 1 * (-A).principalMinor Tᶜ * rectPermanent A (T.erase 1) (T.erase 0)) = 10 := by
    rw [← hamPathIdentity_pair A 0 1]
    have hfilt : functionalPathFromToSet (0 : Fin 2) 1 = {fun _ ↦ 1} := by
      ext f
      simp only [mem_functionalPathFromToSet_iff, Finset.mem_singleton,
        fin_two_isFunctionalPathFromTo_zero_one_iff]
    rw [hfilt, Finset.sum_singleton, edgeWeight_def, Fin.prod_univ_two]
    decide
  have hle_sum :
      (∑ T : Finset (Fin 2),
        ∑ s : Sym2 (Fin 2) with ∀ x ∈ s, x ∈ T, unorderedPairTerm A T s) = 10 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, hsym2_univ,
      Finset.sum_insert (by simp [hne00_01, hne00_11]),
      Finset.sum_insert (by simp [hne01_11]), Finset.sum_singleton]
    simp_rw [hmem00, hmem01, hmem11, unorderedPairTerm_mk_of_le A _ (le_refl (0 : Fin 2)),
      unorderedPairTerm_mk_of_le A _ (by decide : (0 : Fin 2) ≤ 1),
      unorderedPairTerm_mk_of_le A _ (le_refl (1 : Fin 2)), ← Finset.sum_filter]
    rw [hamPathIdentity_diag_eq_zero A 0, hamPathIdentity_diag_eq_zero A 1, h01_val]
    omega
  have hlt_sum :
      (∑ T : Finset (Fin 2),
        ∑ s : Sym2 (Fin 2) with ¬ s.IsDiag ∧ ∀ x ∈ s, x ∈ T, unorderedPairTerm A T s) = 10 := by
    have hfilt_nondiag : ∀ T : Finset (Fin 2),
        (Finset.univ.filter fun s : Sym2 (Fin 2) ↦ ¬ s.IsDiag ∧ ∀ x ∈ s, x ∈ T) =
          if (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T then {s(0, 1)} else ∅ := by
      decide
    simp_rw [hfilt_nondiag]
    have hterm_T : ∀ T : Finset (Fin 2),
        (∑ s ∈ if (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T then
            ({s(0, 1)} : Finset (Sym2 (Fin 2))) else ∅,
          unorderedPairTerm A T s) =
          if (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T then
            A 1 1 * (-A).principalMinor Tᶜ * rectPermanent A (T.erase 1) (T.erase 0)
          else 0 := fun T ↦ by
      split_ifs
      · rw [Finset.sum_singleton, unorderedPairTerm_mk_of_le A T (by decide : (0 : Fin 2) ≤ 1)]
      · rw [Finset.sum_empty]
    simp_rw [hterm_T, ← Finset.sum_filter]
    exact h01_val
  refine ⟨hpoly, hle_sum, hlt_sum, ?_, ?_⟩ <;> omega

/-- Representation-independent counterexample for `{i, j} ⊆ T` (`main.tex:622, 676`): for
`A = Matrix.of ![![1, 2], ![3, 5]]` and **every** ordered-pair choice function
`rep : Sym2 (Fin 2) → Fin 2 × Fin 2` satisfying `∀ s, s((rep s).1, (rep s).2) = s`, neither the
unordered sum over all `s : Sym2 (Fin 2)` with `s ⊆ T` nor the strict `2`-element unordered sum
(`¬ s.IsDiag`) equals `hamPathPoly A` (evaluating instead to `10` or `3`, whereas
`hamPathPoly A = 13`). -/
theorem hamPathPoly_unordered_rep_counterexample
    (rep : Sym2 (Fin 2) → Fin 2 × Fin 2)
    (hrep : ∀ s : Sym2 (Fin 2), s((rep s).1, (rep s).2) = s) :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![(1 : ℤ), 2], ![3, 5]]
    (∑ T : Finset (Fin 2),
      ∑ s : Sym2 (Fin 2) with ∀ x ∈ s, x ∈ T,
        A (rep s).2 (rep s).2 * (-A).principalMinor Tᶜ *
          rectPermanent A (T.erase (rep s).2) (T.erase (rep s).1)) ≠ hamPathPoly A ∧
    (∑ T : Finset (Fin 2),
      ∑ s : Sym2 (Fin 2) with ¬ s.IsDiag ∧ ∀ x ∈ s, x ∈ T,
        A (rep s).2 (rep s).2 * (-A).principalMinor Tᶜ *
          rectPermanent A (T.erase (rep s).2) (T.erase (rep s).1)) ≠ hamPathPoly A := by
  intro A
  have hpoly : hamPathPoly A = 13 := by
    rw [hamPathPoly_fin_two]
    decide
  have hr00 : rep s(0, 0) = (0, 0) := by
    have h := hrep s(0, 0)
    rcases hp : rep s(0, 0) with ⟨a, b⟩
    rw [hp] at h
    revert h
    fin_cases a <;> fin_cases b <;> decide
  have hr11 : rep s(1, 1) = (1, 1) := by
    have h := hrep s(1, 1)
    rcases hp : rep s(1, 1) with ⟨a, b⟩
    rw [hp] at h
    revert h
    fin_cases a <;> fin_cases b <;> decide
  have hr01 : rep s(0, 1) = (0, 1) ∨ rep s(0, 1) = (1, 0) := by
    have h := hrep s(0, 1)
    rcases hp : rep s(0, 1) with ⟨a, b⟩
    rw [hp] at h
    revert h
    fin_cases a <;> fin_cases b <;> decide
  have hsym2_univ : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(0, 1), s(1, 1)} := by
    decide
  have hfilt_nondiag : ∀ T : Finset (Fin 2),
      (Finset.univ.filter fun s : Sym2 (Fin 2) ↦ ¬ s.IsDiag ∧ ∀ x ∈ s, x ∈ T) =
        if (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T then {s(0, 1)} else ∅ := by
    decide
  have h01_val :
      (∑ T : Finset (Fin 2) with (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T,
        A 1 1 * (-A).principalMinor Tᶜ * rectPermanent A (T.erase 1) (T.erase 0)) = 10 := by
    rw [← hamPathIdentity_pair A 0 1]
    have hfilt : functionalPathFromToSet (0 : Fin 2) 1 = {fun _ ↦ 1} := by
      ext f
      simp only [mem_functionalPathFromToSet_iff, Finset.mem_singleton,
        fin_two_isFunctionalPathFromTo_zero_one_iff]
    rw [hfilt, Finset.sum_singleton, edgeWeight_def, Fin.prod_univ_two]
    decide
  have h10_val :
      (∑ T : Finset (Fin 2) with (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T,
        A 0 0 * (-A).principalMinor Tᶜ * rectPermanent A (T.erase 0) (T.erase 1)) = 3 := by
    have hcomm :
        (Finset.univ.filter fun T : Finset (Fin 2) ↦ (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T) =
          Finset.univ.filter fun T : Finset (Fin 2) ↦ (1 : Fin 2) ∈ T ∧ (0 : Fin 2) ∈ T := by
      ext T; simp [and_comm]
    rw [hcomm, ← hamPathIdentity_pair A 1 0]
    have hfilt : functionalPathFromToSet (1 : Fin 2) 0 = {fun _ ↦ 0} := by
      ext f
      simp only [mem_functionalPathFromToSet_iff, Finset.mem_singleton,
        fin_two_isFunctionalPathFromTo_one_zero_iff]
    rw [hfilt, Finset.sum_singleton, edgeWeight_def, Fin.prod_univ_two]
    decide
  have hmem00 : ∀ T : Finset (Fin 2), (∀ x ∈ (s(0, 0) : Sym2 (Fin 2)), x ∈ T) ↔ (0 : Fin 2) ∈ T :=
    fun T ↦ by simp
  have hmem01 : ∀ T : Finset (Fin 2),
      (∀ x ∈ (s(0, 1) : Sym2 (Fin 2)), x ∈ T) ↔ (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T :=
    fun T ↦ by simp
  have hmem11 : ∀ T : Finset (Fin 2), (∀ x ∈ (s(1, 1) : Sym2 (Fin 2)), x ∈ T) ↔ (1 : Fin 2) ∈ T :=
    fun T ↦ by simp
  rcases hr01 with hcase | hcase
  · have hall :
        (∑ T : Finset (Fin 2),
          ∑ s : Sym2 (Fin 2) with ∀ x ∈ s, x ∈ T,
            A (rep s).2 (rep s).2 * (-A).principalMinor Tᶜ *
              rectPermanent A (T.erase (rep s).2) (T.erase (rep s).1)) = 10 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, hsym2_univ,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp_rw [hmem00, hmem01, hmem11, hr00, hr11, hcase, ← Finset.sum_filter]
      rw [hamPathIdentity_diag_eq_zero A 0, hamPathIdentity_diag_eq_zero A 1, h01_val]
      omega
    have hnon :
        (∑ T : Finset (Fin 2),
          ∑ s : Sym2 (Fin 2) with ¬ s.IsDiag ∧ ∀ x ∈ s, x ∈ T,
            A (rep s).2 (rep s).2 * (-A).principalMinor Tᶜ *
              rectPermanent A (T.erase (rep s).2) (T.erase (rep s).1)) = 10 := by
      simp_rw [hfilt_nondiag]
      have hterm : ∀ T : Finset (Fin 2),
          (∑ s ∈ if (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T then
              ({s(0, 1)} : Finset (Sym2 (Fin 2))) else ∅,
            A (rep s).2 (rep s).2 * (-A).principalMinor Tᶜ *
              rectPermanent A (T.erase (rep s).2) (T.erase (rep s).1)) =
            if (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T then
              A 1 1 * (-A).principalMinor Tᶜ * rectPermanent A (T.erase 1) (T.erase 0)
            else 0 := fun T ↦ by
        split_ifs
        · rw [Finset.sum_singleton, hcase]
        · rw [Finset.sum_empty]
      simp_rw [hterm, ← Finset.sum_filter]
      exact h01_val
    omega
  · have hall :
        (∑ T : Finset (Fin 2),
          ∑ s : Sym2 (Fin 2) with ∀ x ∈ s, x ∈ T,
            A (rep s).2 (rep s).2 * (-A).principalMinor Tᶜ *
              rectPermanent A (T.erase (rep s).2) (T.erase (rep s).1)) = 3 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, hsym2_univ,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp_rw [hmem00, hmem01, hmem11, hr00, hr11, hcase, ← Finset.sum_filter]
      rw [hamPathIdentity_diag_eq_zero A 0, hamPathIdentity_diag_eq_zero A 1, h10_val]
      omega
    have hnon :
        (∑ T : Finset (Fin 2),
          ∑ s : Sym2 (Fin 2) with ¬ s.IsDiag ∧ ∀ x ∈ s, x ∈ T,
            A (rep s).2 (rep s).2 * (-A).principalMinor Tᶜ *
              rectPermanent A (T.erase (rep s).2) (T.erase (rep s).1)) = 3 := by
      simp_rw [hfilt_nondiag]
      have hterm : ∀ T : Finset (Fin 2),
          (∑ s ∈ if (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T then
              ({s(0, 1)} : Finset (Sym2 (Fin 2))) else ∅,
            A (rep s).2 (rep s).2 * (-A).principalMinor Tᶜ *
              rectPermanent A (T.erase (rep s).2) (T.erase (rep s).1)) =
            if (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T then
              A 0 0 * (-A).principalMinor Tᶜ * rectPermanent A (T.erase 0) (T.erase 1)
            else 0 := fun T ↦ by
        split_ifs
        · rw [Finset.sum_singleton, hcase]
        · rw [Finset.sum_empty]
      simp_rw [hterm, ← Finset.sum_filter]
      exact h10_val
    omega

private lemma fin_three_isFunctionalPathFromTo_iff {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → Fin 3) :
    IsFunctionalPathFromTo i j f ↔ f i = k ∧ f k = j ∧ f j = j := by
  have huniv3 : ∀ v : Fin 3, v = i ∨ v = k ∨ v = j := fun v ↦ by omega
  constructor
  · intro hf
    have hpath := (isFunctionalPathFromTo_iff i j f).mp hf
    have hfj : f j = j := hpath.1
    have hno_i : ∀ u : Fin 3, f u ≠ i := hf.not_exists_apply_eq
    have hfi : f i = k := by
      have hfi_ne_i : f i ≠ i := hno_i i
      have hfi_ne_j : f i ≠ j := by
        intro hfij
        have hstay : ∀ m : ℕ, (f^[m]) i = i ∨ (f^[m]) i = j := fun m ↦ by
          induction m with
          | zero => exact Or.inl rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            rcases ih with hmi | hmj
            · exact Or.inr (by rw [hmi, hfij])
            · exact Or.inr (by rw [hmj, hfj])
        obtain ⟨mk, hmk⟩ := hpath.2 k
        rcases hstay mk with hki | hkj
        · exact hik (hmk.symm.trans hki).symm
        · exact hjk (hkj.symm.trans hmk)
      rcases huniv3 (f i) with h | h | h
      · exact absurd h hfi_ne_i
      · exact h
      · exact absurd h hfi_ne_j
    have hfk : f k = j := by
      have hfk_ne_i : f k ≠ i := hno_i k
      have hfk_ne_k : f k ≠ k := by
        intro hfkk
        have hstay : ∀ m : ℕ, (f^[m]) i = i ∨ (f^[m]) i = k := fun m ↦ by
          induction m with
          | zero => exact Or.inl rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            rcases ih with hmi | hmk
            · exact Or.inr (by rw [hmi, hfi])
            · exact Or.inr (by rw [hmk, hfkk])
        obtain ⟨mj, hmj⟩ := hpath.2 j
        rcases hstay mj with hji | hjk'
        · exact hij (hmj.symm.trans hji).symm
        · exact hjk (hmj.symm.trans hjk')
      rcases huniv3 (f k) with h | h | h
      · exact absurd h hfk_ne_i
      · exact absurd h hfk_ne_k
      · exact h
    exact ⟨hfi, hfk, hfj⟩
  · rintro ⟨hfi, hfk, hfj⟩
    rw [isFunctionalPathFromTo_iff]
    refine ⟨hfj, fun v ↦ ?_⟩
    rcases huniv3 v with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, hfi⟩
    · exact ⟨2, by simp [Function.iterate_succ_apply', hfi, hfk]⟩

private lemma fin_three_pair_sum [CommSemiring R] (A : Matrix (Fin 3) (Fin 3) R)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ f ∈ functionalPathFromToSet i j, edgeWeight A f) = A i k * A k j * A j j := by
  let g : Fin 3 → Fin 3 := fun v ↦ if v = i then k else j
  have hgi : g i = k := by simp [g]
  have hgk : g k = j := by simp [g, hik.symm]
  have hgj : g j = j := by simp [g, hij.symm]
  have hfilt : functionalPathFromToSet i j = {g} := by
    ext f
    simp only [mem_functionalPathFromToSet_iff, Finset.mem_singleton,
      fin_three_isFunctionalPathFromTo_iff hij hik hjk]
    constructor
    · rintro ⟨hfi, hfk, hfj⟩
      funext v
      have hv : v = i ∨ v = k ∨ v = j := by omega
      rcases hv with rfl | rfl | rfl
      · exact hfi.trans hgi.symm
      · exact hfk.trans hgk.symm
      · exact hfj.trans hgj.symm
    · rintro rfl
      exact ⟨hgi, hgk, hgj⟩
  rw [hfilt, Finset.sum_singleton, edgeWeight_def]
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, k, j} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    omega
  rw [huniv, Finset.prod_insert (by simp [hik, hij]), Finset.prod_insert (by simp [hjk.symm]),
    Finset.prod_singleton, hgi, hgk, hgj, mul_assoc]

/-- On `Fin 3`, `hamPathPoly A` sums the weights of all `6` functional Hamiltonian paths:
`A 0 1 * A 1 2 * A 2 2 + A 0 2 * A 2 1 * A 1 1 + A 1 0 * A 0 2 * A 2 2 +`
`A 1 2 * A 2 0 * A 0 0 + A 2 0 * A 0 1 * A 1 1 + A 2 1 * A 1 0 * A 0 0`. -/
theorem hamPathPoly_fin_three [CommSemiring R] (A : Matrix (Fin 3) (Fin 3) R) :
    hamPathPoly A =
      A 0 1 * A 1 2 * A 2 2 + A 0 2 * A 2 1 * A 1 1 +
        A 1 0 * A 0 2 * A 2 2 + A 1 2 * A 2 0 * A 0 0 +
        A 2 0 * A 0 1 * A 1 1 + A 2 1 * A 1 0 * A 0 0 := by
  rw [hamPathPoly_eq_sum_pairs]
  have hdiag : ∀ i : Fin 3, (∑ f ∈ functionalPathFromToSet i i, edgeWeight A f) = 0 := fun i ↦ by
    have hempty : functionalPathFromToSet i i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      have hp := mem_functionalPathFromToSet_iff.mp hf
      exact hp.not_exists_apply_eq i ((isFunctionalPathFromTo_iff i i f).mp hp).1
    rw [hempty, Finset.sum_empty]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    hdiag 0, hdiag 1, hdiag 2,
    fin_three_pair_sum A (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    fin_three_pair_sum A (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide),
    fin_three_pair_sum A (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
    fin_three_pair_sum A (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
    fin_three_pair_sum A (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
    fin_three_pair_sum A (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)]
  ring

end PathEvaluationsAndCounterexamples

end Papers.arxiv_2510_02473
