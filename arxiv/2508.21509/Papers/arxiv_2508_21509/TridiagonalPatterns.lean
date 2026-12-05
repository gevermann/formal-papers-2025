module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Rana, Sriparna Bandopadhyay,
   "Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia",
   arXiv:2508.21509, https://arxiv.org/abs/2508.21509. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21509.GraphDefs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Papers.arxiv_2508_21509.ForbiddenWitnesses
import Papers.arxiv_2508_21509.GraphCombinatorics
import Papers.arxiv_2508_21509.Perturbation
import Papers.arxiv_2508_21509.TreePatterns

/-!
# Tridiagonal Sign Patterns Requiring a Unique Inertia

This module establishes the main structural and forbidden-subpattern theorems for irreducible
zero-diagonal tridiagonal sign patterns in `arXiv:2508.21509`:

* **Repeated zero eigenvalues (`l3.1n`)**:
  `not_requiresUniqueInertia_of_tridiag_allowsRepeatedZeroEig`.
* **Maximal signed paths of odd length (`th11` and `th2.51`)**:
  `not_requiresUniqueInertia_of_tridiag_two_oddMaxPaths`,
  `tridiagOddMaxPathCount_negUpperPattern`,
  `tridiagOddMaxPathCount_le_one_of_isConsistent` (Theorem 2.8 of Eschenbach–Hall–Li [1994]), and
  `tridiagOddMaxPathCount_le_one_of_requiresUniqueInertia`.
* **Contiguous simple-eigenvalue block embedding**:
  `not_requiresUniqueInertia_of_tridiag_distinct_block`.
* **Forbidden subpatterns `P₄, (P₄)_-` (`nth3.4`) and `P₆', (P₆')_-` (`nth8`/`nth3.18`)**:
  `not_requiresUniqueInertia_of_submatrix_P4_or_neg`,
  `not_requiresUniqueInertia_of_submatrix_P4_or_P4Neg`,
  `not_requiresUniqueInertia_of_submatrix_P6Prime_or_neg`, and
  `not_requiresUniqueInertia_of_submatrix_P6Prime_or_P6PrimeNeg`.

## Source correspondence

Corresponds to Theorem `l3.1n` (L480–487), cited Theorem `th11` (Theorem 2.8 of [1], L660–664),
Theorem `th2.51` (L670–677), Theorem `nth3.4` (L863–968), and Theorem `nth8` / `nth3.18`
(L1035–1050) of `arXiv:2508.21509`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21509

open Matrix Polynomial Filter Topology

/-! ### 1. Repeated Zero Eigenvalues on Tridiagonal Patterns (`l3.1n`) -/

section RepeatedZeroEig

private lemma tridiagCharpolyRec_eval_zero_ne_zero_of_even (w : ℕ → ℝ) (m : ℕ)
    (hw : ∀ k, k + 1 < 2 * m → w k ≠ 0) :
    (tridiagCharpolyRec w (2 * m)).eval 0 ≠ 0 := by
  induction m with
  | zero => simp [tridiagCharpolyRec_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, tridiagCharpolyRec_succ_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero (hw (2 * m) (by omega)) (ih fun k hk ↦ hw k (by omega))

private lemma principalMinorSum_max_ne_zero_of_same_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} {B : Matrix ι ι ℝ} (hB : B ∈ qualitativeClass P)
    {s₀ : SignType} (hs₀ : s₀ ≠ 0)
    (hSame : ∀ (S : Finset ι) (σ : Equiv.Perm S),
      IsCompositeCycle P S σ → S.card = maxCompositeCycleLen P →
      compositeCycleSign P S σ = s₀) :
    B.principalMinorSum (maxCompositeCycleLen P) ≠ 0 := by
  classical
  set m := maxCompositeCycleLen P
  obtain ⟨S₀, σ₀, hS₀, hS₀_card⟩ := exists_maxCompositeCycle P
  rw [principalMinorSum_eq_sum_compositeCycles hB m]
  have hfactor :
      (∑ S ∈ Finset.univ.powersetCard m, ∑ σ : Equiv.Perm S,
        if IsCompositeCycle P S σ then
          (compositeCycleSign P S σ : ℝ) * ∏ x : S, |B x.1 (σ x).1| else 0) =
      (s₀ : ℝ) * ∑ S ∈ Finset.univ.powersetCard m, ∑ σ : Equiv.Perm S,
        if IsCompositeCycle P S σ then ∏ x : S, |B x.1 (σ x).1| else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with hcyc
    · rw [hSame S σ hcyc (Finset.mem_powersetCard.1 hS).2]
    · rw [mul_zero]
  rw [hfactor]
  have hs₀_real : (s₀ : ℝ) ≠ 0 := by
    rcases SignType.trichotomy s₀ with rfl | rfl | rfl
    · norm_num
    · exact absurd rfl hs₀
    · norm_num
  refine mul_ne_zero hs₀_real (ne_of_gt ?_)
  have hterm_nonneg : ∀ (S : Finset ι) (σ : Equiv.Perm S),
      0 ≤ if IsCompositeCycle P S σ then ∏ x : S, |B x.1 (σ x).1| else 0 := fun S σ ↦ by
    split_ifs <;> [exact Finset.prod_nonneg fun x _ ↦ abs_nonneg _; exact le_rfl]
  have hS₀_pos : 0 < ∑ σ : Equiv.Perm S₀,
      if IsCompositeCycle P S₀ σ then ∏ x : S₀, |B x.1 (σ x).1| else 0 := by
    have hpos : 0 < if IsCompositeCycle P S₀ σ₀ then ∏ x : S₀, |B x.1 (σ₀ x).1| else 0 := by
      simp only [hS₀, ↓reduceIte]
      exact Finset.prod_pos fun x _ ↦
        abs_pos.2 ((ne_zero_iff_of_mem_qualitativeClass hB x.1 (σ₀ x).1).2
          (isCompositeCycle_iff.1 hS₀ x))
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun σ _ ↦ hterm_nonneg S₀ σ) (Finset.mem_univ σ₀))
  exact lt_of_lt_of_le hS₀_pos
    (Finset.single_le_sum
      (f := fun S : Finset ι ↦ ∑ σ : Equiv.Perm S,
        if IsCompositeCycle P S σ then ∏ x : S, |B x.1 (σ x).1| else 0)
      (fun S _ ↦ Finset.sum_nonneg fun σ _ ↦ hterm_nonneg S σ)
      (Finset.mem_powersetCard.2 ⟨Finset.subset_univ S₀, hS₀_card⟩))

private lemma eigZeroCount_le_sub_maxCompositeCycleLen_of_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι SignType} {B : Matrix ι ι ℝ}
    (hne : B.principalMinorSum (maxCompositeCycleLen P) ≠ 0) :
    eigZeroCount B ≤ Fintype.card ι - maxCompositeCycleLen P := by
  classical
  set n := Fintype.card ι; set m := maxCompositeCycleLen P
  have hm_le : m ≤ n := maxCompositeCycleLen_le_card P
  by_contra hlt; push Not at hlt
  have hpm : (B.charpoly.map (algebraMap ℝ ℂ)).Monic :=
    (Matrix.charpoly_monic B).map (algebraMap ℝ ℂ)
  have hdvd : (X : ℂ[X]) ^ (n - m + 1) ∣ B.charpoly.map (algebraMap ℝ ℂ) := by
    have hmult : n - m + 1 ≤ (B.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 0 := by
      rw [← Polynomial.count_roots, ← complexEigs_def, ← eigZeroCount_def]
      exact Nat.succ_le_of_lt hlt
    simpa using (Polynomial.le_rootMultiplicity_iff hpm.ne_zero).1 hmult
  have hc := (Polynomial.X_pow_dvd_iff.1 hdvd) (n - m) (Nat.lt_succ_self _)
  rw [Polynomial.coeff_map,
    Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum B hm_le] at hc
  exact hne (by simpa using hc)

/-- **Theorem `l3.1n`**: If an irreducible zero-diagonal tridiagonal sign pattern `P` allows
repeated zero eigenvalues, then `P` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_of_tridiag_allowsRepeatedZeroEig {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P)
    (hzero : AllowsRepeatedZeroEig P) : ¬ RequiresUniqueInertia P := by
  obtain ⟨B, hB, hBzero⟩ := allowsRepeatedZeroEig_iff.1 hzero
  have hn2 : 2 ≤ n := by
    have hle : eigZeroCount B ≤ (complexEigs B).card := by
      rw [eigZeroCount_def]; exact Multiset.count_le_card 0 (complexEigs B)
    rw [card_complexEigs, Fintype.card_fin] at hle; omega
  have hodd : ¬ Even n := by
    intro ⟨m, hm⟩; subst hm
    have hBtri : B.IsTridiagonal := fun i j hij ↦
      (eq_zero_iff_of_mem_qualitativeClass hB i j).2 ((isIrreducibleTridiagonal_iff.1 hP).1 i j hij)
    have hBzd : ∀ i : Fin (m + m), B i i = 0 := fun i ↦
      (eq_zero_iff_of_mem_qualitativeClass hB i i).2 (hasZeroDiag_iff.1 hzd i)
    let w : ℕ → ℝ := fun k ↦
      if hk : k + 1 < m + m then
        B ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ * B ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩
      else 0
    have hchar : B.charpoly = tridiagCharpolyRec w (m + m) :=
      charpoly_eq_tridiagCharpolyRec hBtri hBzd w fun k hk ↦ by simp [w, hk]
    have heval_ne : B.charpoly.eval 0 ≠ 0 := by
      rw [hchar, ← two_mul]
      refine tridiagCharpolyRec_eval_zero_ne_zero_of_even w m fun k hk ↦ ?_
      have hk' : k + 1 < m + m := by omega
      simp only [w, hk', ↓reduceDIte]
      have hband := (isIrreducibleTridiagonal_iff.1 hP).2 k hk'
      exact mul_ne_zero ((ne_zero_iff_of_mem_qualitativeClass hB _ _).2 hband.1)
        ((ne_zero_iff_of_mem_qualitativeClass hB _ _).2 hband.2)
    have h0_not_mem : (0 : ℂ) ∉ complexEigs B := by
      rw [complexEigs_def,
        Polynomial.mem_roots ((Matrix.charpoly_monic B).map (algebraMap ℝ ℂ)).ne_zero,
        Polynomial.IsRoot.def]
      intro hroot
      have h0 : B.charpoly.eval 0 = 0 := by
        simpa [Polynomial.eval_map, Polynomial.eval₂_at_zero,
          Polynomial.coeff_zero_eq_eval_zero] using hroot
      exact heval_ne h0
    have hcnt0 : eigZeroCount B = 0 := by
      rw [eigZeroCount_def, Multiset.count_eq_zero]; exact h0_not_mem
    omega
  have hmax : maxCompositeCycleLen P = n - 1 := by
    rw [maxCompositeCycleLen_tridiag hP hzd, ite_eq_right_iff.2 fun h ↦ absurd h hodd]
  have hm2 : 2 ≤ maxCompositeCycleLen P := by
    obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.1 hodd; omega
  obtain ⟨S₁, σ₁, hS₁, hcard₁⟩ := exists_maxCompositeCycle P
  have hs₁_ne : compositeCycleSign P S₁ σ₁ ≠ 0 := compositeCycleSign_ne_zero hS₁
  have hex_opp : ∃ (S₂ : Finset (Fin n)) (σ₂ : Equiv.Perm S₂),
      IsCompositeCycle P S₂ σ₂ ∧ S₂.card = maxCompositeCycleLen P ∧
      compositeCycleSign P S₁ σ₁ = -compositeCycleSign P S₂ σ₂ := by
    by_contra hall; push Not at hall
    have hSame : ∀ (S : Finset (Fin n)) (σ : Equiv.Perm S),
        IsCompositeCycle P S σ → S.card = maxCompositeCycleLen P →
        compositeCycleSign P S σ = compositeCycleSign P S₁ σ₁ := by
      intro S σ hS hcard
      have hne_opp := hall S σ hS hcard
      have hs_ne := compositeCycleSign_ne_zero hS
      rcases SignType.trichotomy (compositeCycleSign P S σ) with hs | hs | hs <;>
        rcases SignType.trichotomy (compositeCycleSign P S₁ σ₁) with hs1 | hs1 | hs1 <;> simp_all
    have hle := eigZeroCount_le_sub_maxCompositeCycleLen_of_ne_zero
      (principalMinorSum_max_ne_zero_of_same_sign hB hs₁_ne hSame)
    rw [Fintype.card_fin, hmax] at hle; omega
  obtain ⟨S₂, σ₂, hS₂, hcard₂, hopp⟩ := hex_opp
  exact not_requiresUniqueInertia_of_opp_sign_maxCompositeCycle hm2 hS₁ hS₂ hcard₁ hcard₂ hopp

end RepeatedZeroEig

/-! ### 2. Maximal Signed Paths of Odd Length (`th11` and `th2.51`) -/

section OddMaxPaths

private lemma signType_neg_mul (a b : SignType) : (-a) * b = -(a * b) := by
  rcases SignType.trichotomy a with rfl | rfl | rfl <;>
    rcases SignType.trichotomy b with rfl | rfl | rfl <;> decide

private lemma signType_neg_inj {a b : SignType} : -a = -b ↔ a = b := by
  rcases SignType.trichotomy a with rfl | rfl | rfl <;>
    rcases SignType.trichotomy b with rfl | rfl | rfl <;> decide

private lemma tridiagEdgeSign_negUpperPattern {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType)
    (i : Fin (n - 1)) :
    tridiagEdgeSign (negUpperPattern P) i = -tridiagEdgeSign P i := by
  simp only [tridiagEdgeSign_def, edgeSign_def, negUpperPattern_apply, Fin.lt_def]
  have hlt : i.1 < i.1 + 1 := Nat.lt_succ_self i.1
  have hnot : ¬ (i.1 + 1 < i.1) := by omega
  simp only [hlt, hnot, ↓reduceIte]
  exact signType_neg_mul _ _

private lemma isIrreducibleTridiagonal_negUpperPattern {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} (hP : IsIrreducibleTridiagonal P) :
    IsIrreducibleTridiagonal (negUpperPattern P) := by
  obtain ⟨htri, hband⟩ := isIrreducibleTridiagonal_iff.1 hP
  refine isIrreducibleTridiagonal_iff.2 ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · rw [negUpperPattern_apply, htri i j hij]; split_ifs <;> simp
  · rcases hband i hi with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩ <;> rw [negUpperPattern_apply] <;> split_ifs <;> simp [h1, h2]

/-- An irreducible zero-diagonal tridiagonal sign pattern with at least two maximal signed paths
of odd length does not require a unique inertia. -/
theorem not_requiresUniqueInertia_of_tridiag_two_oddMaxPaths {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P)
    (h2 : 2 ≤ tridiagOddMaxPathCount P) : ¬ RequiresUniqueInertia P := by
  obtain ⟨hm2, S₁, S₂, σ₁, σ₂, hneg, hpos, hsum⟩ :=
    exists_tridiag_twoCycleComposites_of_two_oddMaxPaths hP hzd h2
  have hn : 0 < n := by
    have hle := maxCompositeCycleLen_le_card P; rw [Fintype.card_fin] at hle; omega
  exact not_requiresUniqueInertia_of_twoCycleComposites
    ((hP.isTreePattern hn).hasOnlyEvenCycles hzd) hm2 hneg hpos hsum

/-- Negating the strict upper triangle of an `n × n` sign pattern preserves the number of
maximal signed paths of odd length. -/
theorem tridiagOddMaxPathCount_negUpperPattern {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType) :
    tridiagOddMaxPathCount (negUpperPattern P) = tridiagOddMaxPathCount P := by
  classical
  rw [tridiagOddMaxPathCount_def, tridiagOddMaxPathCount_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTridiagMaxSignedPath_iff,
    tridiagEdgeSign_negUpperPattern, ne_eq, signType_neg_inj]

/-- **Cited Theorem `th11` (Theorem 2.8 of Eschenbach–Hall–Li [1994])**: If an irreducible
zero-diagonal tridiagonal sign pattern `P` is consistent, then its underlying signed undirected
graph has at most one maximal signed path of odd length. -/
theorem tridiagOddMaxPathCount_le_one_of_isConsistent {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P) (hc : IsConsistent P) :
    tridiagOddMaxPathCount P ≤ 1 := by
  by_contra hlt; push Not at hlt
  have hn : 0 < n := by
    obtain ⟨hm2, -⟩ := exists_tridiag_twoCycleComposites_of_two_oddMaxPaths hP hzd hlt
    have hle := maxCompositeCycleLen_le_card P; rw [Fintype.card_fin] at hle; omega
  have hneg := isNegEdgePattern_negUpperPattern hP.isCombinatoriallySymmetric hzd
  have hreq : RequiresUniqueInertia (negUpperPattern P) :=
    (requiresUniqueInertia_negEdge_iff_isConsistent (hP.isTreePattern hn) hneg).2 hc
  have h2neg : 2 ≤ tridiagOddMaxPathCount (negUpperPattern P) := by
    rwa [tridiagOddMaxPathCount_negUpperPattern]
  exact not_requiresUniqueInertia_of_tridiag_two_oddMaxPaths
    (isIrreducibleTridiagonal_negUpperPattern hP) (isNegEdgePattern_iff.1 hneg).2.2.2.1 h2neg hreq

/-- **Theorem `th2.51`**: If an irreducible zero-diagonal tridiagonal sign pattern `P` requires a
unique inertia, then its underlying signed undirected graph has at most one maximal signed path of
odd length. -/
theorem tridiagOddMaxPathCount_le_one_of_requiresUniqueInertia {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P)
    (hu : RequiresUniqueInertia P) :
    tridiagOddMaxPathCount P ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · classical
    rw [tridiagOddMaxPathCount_def]; simp
  · have hneg := isNegEdgePattern_negUpperPattern hP.isCombinatoriallySymmetric hzd
    have hc : IsConsistent (negUpperPattern P) :=
      (requiresUniqueInertia_iff_isConsistent_negEdge (hP.isTreePattern hn) hneg).1 hu
    have hle := tridiagOddMaxPathCount_le_one_of_isConsistent
      (isIrreducibleTridiagonal_negUpperPattern hP) (isNegEdgePattern_iff.1 hneg).2.2.2.1 hc
    rwa [tridiagOddMaxPathCount_negUpperPattern] at hle

end OddMaxPaths

/-! ### 3. Contiguous Simple-Eigenvalue Block Embedding -/

section BlockEmbedding

private lemma inertia_ne_of_add_same_multiset {n k : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {B₁ B₂ : Matrix (Fin k) (Fin k) ℝ} {C : Multiset ℂ}
    (h₁ : complexEigs A₁ = complexEigs B₁ + C) (h₂ : complexEigs A₂ = complexEigs B₂ + C)
    (hne : inertia B₁ ≠ inertia B₂) : inertia A₁ ≠ inertia A₂ := by
  classical
  intro heq; apply hne
  simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, Prod.mk.injEq]
    at heq ⊢
  rw [h₁, h₂, Multiset.countP_add, Multiset.countP_add, Multiset.countP_add, Multiset.countP_add,
    Multiset.countP_add, Multiset.countP_add] at heq
  exact ⟨Nat.add_right_cancel heq.1, Nat.add_right_cancel heq.2.1, Nat.add_right_cancel heq.2.2⟩

private lemma exists_complement_tridiag_perm {n l k : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} (hP : IsIrreducibleTridiagonal P)
    (hlk : l + k ≤ n) (hl_even : Even l) (hr_even : Even (n - (l + k))) :
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < l + k
    ∃ σ : Equiv.Perm ↥(Finset.univ \ T : Finset (Fin n)),
      IsCompositeCycle P (Finset.univ \ T) σ := by
  classical
  intro T
  set U : Finset (Fin n) := Finset.univ \ T
  have hmemU : ∀ x : Fin n, x ∈ U ↔ x.1 < l ∨ l + k ≤ x.1 := fun x ↦ by
    simp only [U, T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]; omega
  let fVal : ℕ → ℕ := fun m ↦
    if m < l then if Even m then m + 1 else m - 1
    else if Even (m - (l + k)) then m + 1 else m - 1
  have hf_props : ∀ m, m < n → (m < l ∨ l + k ≤ m) →
      fVal m < n ∧ (fVal m < l ∨ l + k ≤ fVal m) ∧ fVal (fVal m) = m ∧
        (fVal m = m + 1 ∨ m = fVal m + 1) := by
    intro m hm hU
    obtain ⟨a, ha⟩ := hl_even; obtain ⟨b, hb⟩ := hr_even
    by_cases hml : m < l
    · by_cases hev : Even m
      · obtain ⟨r, rfl⟩ := hev
        have hlt1 : r + r + 1 < l := by omega
        have hne1 : ¬ Even (r + r + 1) := by rintro ⟨s, hs⟩; omega
        simp [fVal, hml, hlt1, hne1, show Even (r + r) from ⟨r, rfl⟩]; omega
      · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.1 hev
        have hlt1 : 2 * r < l := by omega
        have hev1 : Even (2 * r) := ⟨r, by omega⟩
        have hne0 : ¬ Even (2 * r + 1) := by rintro ⟨s, hs⟩; omega
        simp [fVal, hml, hlt1, hev1, hne0]; omega
    · have hmge : l + k ≤ m := hU.resolve_left hml
      by_cases hev : Even (m - (l + k))
      · obtain ⟨r, hr⟩ := hev
        have hlt1 : m + 1 < n := by omega
        have hge1 : ¬ (m + 1 < l) := by omega
        have hne1 : ¬ Even (m + 1 - (l + k)) := by rintro ⟨s, hs⟩; omega
        simp [fVal, hml, hge1, hne1, show Even (m - (l + k)) from ⟨r, hr⟩]; omega
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hev
        have hge1 : ¬ (m - 1 < l) := by omega
        have hev1 : Even (m - 1 - (l + k)) := ⟨r, by omega⟩
        simp [fVal, hml, hge1, hev, hev1]; omega
  let f : ↥U → ↥U := fun x ↦
    ⟨⟨fVal x.1.1, (hf_props x.1.1 x.1.isLt ((hmemU x.1).1 x.2)).1⟩,
      (hmemU _).2 (hf_props x.1.1 x.1.isLt ((hmemU x.1).1 x.2)).2.1⟩
  have hf_inv : Function.LeftInverse f f := fun x ↦
    Subtype.ext (Fin.ext (hf_props x.1.1 x.1.isLt ((hmemU x.1).1 x.2)).2.2.1)
  refine ⟨⟨f, f, hf_inv, hf_inv⟩, isCompositeCycle_iff.2 fun x ↦ ?_⟩
  have hband := (isIrreducibleTridiagonal_iff.1 hP).2
  rcases (hf_props x.1.1 x.1.isLt ((hmemU x.1).1 x.2)).2.2.2 with h1 | h2
  · have hlt : x.1.1 + 1 < n := h1 ▸ (f x).1.isLt
    have heq : (⟨x.1.1 + 1, hlt⟩ : Fin n) = (f x).1 := Fin.ext h1.symm
    simpa [heq] using (hband x.1.1 hlt).1
  · have hlt : (f x).1.1 + 1 < n := h2 ▸ x.1.isLt
    have heq : (⟨(f x).1.1 + 1, hlt⟩ : Fin n) = x.1 := Fin.ext h2.symm
    simpa [heq] using (hband (f x).1.1 hlt).2

/-- **Contiguous-block embedding lemma**: If an irreducible zero-diagonal tridiagonal sign pattern
`P` contains a contiguous `k × k` (`k > 0`) principal block starting at an even index `l` with
even right remainder `n - (l + k)` that admits two simple-eigenvalue realizations with distinct
inertias, then `P` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_of_tridiag_distinct_block {n l k : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P)
    (hlk : l + k ≤ n) (hl_even : Even l) (hr_even : Even (n - (l + k))) (hk : 0 < k)
    (hwit : ∃ B₁ ∈ qualitativeClass
        (P.submatrix (fun i : Fin k ↦ (⟨l + i.1, by omega⟩ : Fin n))
          (fun j : Fin k ↦ (⟨l + j.1, by omega⟩ : Fin n))),
      ∃ B₂ ∈ qualitativeClass
        (P.submatrix (fun i : Fin k ↦ (⟨l + i.1, by omega⟩ : Fin n))
          (fun j : Fin k ↦ (⟨l + j.1, by omega⟩ : Fin n))),
        inertia B₁ ≠ inertia B₂ ∧
        (∀ z : ℂ, (complexEigs B₁).count z ≤ 1) ∧
        (∀ z : ℂ, (complexEigs B₂).count z ≤ 1)) :
    ¬ RequiresUniqueInertia P := by
  classical
  obtain ⟨B₁, hB₁, B₂, hB₂, hne_in, hdist₁, hdist₂⟩ := hwit
  have hn_pos : 0 < n := lt_of_lt_of_le hk (le_trans (Nat.le_add_left k l) hlk)
  let ι_sub : Fin k → Fin n := fun i ↦ ⟨l + i.1, by omega⟩
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < l + k
  let U : Finset (Fin n) := Finset.univ \ T
  have hdisj : Disjoint T U := Finset.disjoint_sdiff
  let eT : Fin k ≃ ↥T :=
    { toFun := fun i ↦ ⟨ι_sub i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [ι_sub]; omega⟩⟩
      invFun := fun x ↦ ⟨x.1.1 - l, by have := (Finset.mem_filter.1 x.2).2; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp [ι_sub]; omega)
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by
        have := (Finset.mem_filter.1 x.2).2; dsimp [ι_sub]; omega)) }
  have hcard_rem : Fintype.card (Fin n) - T.card - U.card = 0 := by
    have hUcard : U.card = Fintype.card (Fin n) - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨σ, hcyc⟩ := exists_complement_tridiag_perm hP hlk hl_even hr_even
  let lift : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin n) (Fin n) ℝ := fun B ↦
    Matrix.of fun i j ↦
      if hi : i ∈ T then if hj : j ∈ T then B (eT.symm ⟨i, hi⟩) (eT.symm ⟨j, hj⟩) else 0 else 0
  have hlift_mem : ∀ {B : Matrix (Fin k) (Fin k) ℝ},
      B ∈ qualitativeClass (P.submatrix ι_sub ι_sub) →
      ∀ i ∈ T, ∀ j ∈ T, SignType.sign (lift B i j) = P i j := by
    intro B hB i hi j hj
    simp only [lift, Matrix.of_apply, hi, hj, ↓reduceDIte]
    have hsign := mem_qualitativeClass_iff.1 hB (eT.symm ⟨i, hi⟩) (eT.symm ⟨j, hj⟩)
    simp only [Matrix.submatrix_apply] at hsign
    have hi_eq : ι_sub (eT.symm ⟨i, hi⟩) = i := congrArg Subtype.val (eT.apply_symm_apply ⟨i, hi⟩)
    have hj_eq : ι_sub (eT.symm ⟨j, hj⟩) = j := congrArg Subtype.val (eT.apply_symm_apply ⟨j, hj⟩)
    rwa [hi_eq, hj_eq] at hsign
  have hlift_eigs : ∀ B : Matrix (Fin k) (Fin k) ℝ,
      complexEigs ((lift B).submatrix (Subtype.val : ↥T → Fin n) Subtype.val) = complexEigs B := by
    intro B
    rw [show (lift B).submatrix (Subtype.val : ↥T → Fin n) Subtype.val = Matrix.reindex eT eT B by
      ext x y; simp [lift, Matrix.reindex_apply, x.2, y.2], complexEigs_reindex]
  let S_eigs : Finset ℂ := (complexEigs B₁).toFinset ∪ (complexEigs B₂).toFinset
  let M_rad : ℝ := ∑ z ∈ S_eigs, ‖z‖
  obtain ⟨w, hw_gt, hw_const, hw_inj⟩ := exists_orbit_const_weights σ M_rad
  have hw_pos : ∀ x : ↥U, 0 < w x := fun x ↦ lt_of_le_of_lt (le_max_left 0 M_rad) (hw_gt x)
  have hw_gt_B : ∀ {B : Matrix (Fin k) (Fin k) ℝ}, (∀ z ∈ complexEigs B, z ∈ S_eigs) →
      ∀ x : ↥U, ∀ z ∈ complexEigs ((lift B).submatrix (Subtype.val : ↥T → Fin n) Subtype.val),
        ‖z‖ < w x := fun hBS x z hz ↦ by
    rw [hlift_eigs] at hz
    have hle : ‖z‖ ≤ M_rad :=
      Finset.single_le_sum (f := norm) (fun u _ ↦ norm_nonneg u) (hBS z hz)
    exact lt_of_le_of_lt (le_trans hle (le_max_right 0 M_rad)) (hw_gt x)
  let C_U : Multiset ℂ :=
    ((permOrbits σ).val.map fun O ↦
      (X ^ O.card - C ((∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)) : ℝ) : ℂ))).bind Polynomial.roots
  let M₁ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ε ↦ blockCycleMatrix P T (lift B₁) U σ w ε
  let M₂ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ε ↦ blockCycleMatrix P T (lift B₂) U σ w ε
  have hM_eigs : ∀ B : Matrix (Fin k) (Fin k) ℝ,
      complexEigs (blockCycleMatrix P T (lift B) U σ w 0) = complexEigs B + C_U := fun B ↦ by
    rw [blockCycleMatrix_zero_complexEigs hdisj (lift B) σ w, hcard_rem, hlift_eigs,
      Multiset.replicate_zero, zero_add]
  have hM_dist : ∀ {B : Matrix (Fin k) (Fin k) ℝ}, (∀ z : ℂ, (complexEigs B).count z ≤ 1) →
      (∀ z ∈ complexEigs B, z ∈ S_eigs) →
      ∀ z : ℂ, (complexEigs (blockCycleMatrix P T (lift B) U σ w 0)).count z ≤ 1 := by
    intro B hdist hBS z
    by_cases hz : z ∈ C_U
    · obtain ⟨q, hq, hzq⟩ := Multiset.mem_bind.1 hz
      obtain ⟨O, hO, rfl⟩ := Multiset.mem_map.1 hq
      exact (blockCycleMatrix_zero_cycle_eigs_simple_and_disjoint hdisj (lift B) hcyc
        hw_pos hw_const hw_inj (hw_gt_B hBS) hO hzq).2.2.le
    · rw [hM_eigs B, Multiset.count_add, Multiset.count_eq_zero.2 hz, add_zero]; exact hdist z
  have hM₁_ne_M₂ : inertia (M₁ 0) ≠ inertia (M₂ 0) :=
    inertia_ne_of_add_same_multiset (hM_eigs B₁) (hM_eigs B₂) hne_in
  have htP : IsTreePattern P := hP.isTreePattern hn_pos
  obtain ⟨δ₁, hδ₁, hI₁⟩ := eventually_inertia_eq_and_distinct_of_distinct_and_neg_symm
    (M := M₁) (t₀ := 0)
    (fun i j ↦ (continuous_blockCycleMatrix_apply P T (lift B₁) U σ w i j).continuousAt)
    (hM_dist hdist₁ fun z hz ↦ Finset.mem_union_left _ (Multiset.mem_toFinset.2 hz))
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      htP.count_neg_complexEigs hzd
        (blockCycleMatrix_mem_qualitativeClass (hlift_mem hB₁) σ hw_pos hε))
  obtain ⟨δ₂, hδ₂, hI₂⟩ := eventually_inertia_eq_and_distinct_of_distinct_and_neg_symm
    (M := M₂) (t₀ := 0)
    (fun i j ↦ (continuous_blockCycleMatrix_apply P T (lift B₂) U σ w i j).continuousAt)
    (hM_dist hdist₂ fun z hz ↦ Finset.mem_union_right _ (Multiset.mem_toFinset.2 hz))
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      htP.count_neg_complexEigs hzd
        (blockCycleMatrix_mem_qualitativeClass (hlift_mem hB₂) σ hw_pos hε))
  have hε₁_mem : δ₁ / 2 ∈ Set.Ioo (0 : ℝ) (0 + δ₁) := ⟨by linarith, by linarith⟩
  have hε₂_mem : δ₂ / 2 ∈ Set.Ioo (0 : ℝ) (0 + δ₂) := ⟨by linarith, by linarith⟩
  intro hreq
  have heq := requiresUniqueInertia_iff.1 hreq
    (M₁ (δ₁ / 2)) (blockCycleMatrix_mem_qualitativeClass (hlift_mem hB₁) σ hw_pos hε₁_mem.1)
    (M₂ (δ₂ / 2)) (blockCycleMatrix_mem_qualitativeClass (hlift_mem hB₂) σ hw_pos hε₂_mem.1)
  rw [(hI₁ (δ₁ / 2) hε₁_mem).1, (hI₂ (δ₂ / 2) hε₂_mem).1] at heq
  exact hM₁_ne_M₂ heq

end BlockEmbedding

/-! ### 4. Forbidden Tridiagonal Subpatterns `P₄, (P₄)_-` (`nth3.4`) and `P₆', (P₆')_-` (`nth8`) -/

section ForbiddenSubpatterns

private lemma isIrreducibleTridiagonal_of_isNegEdgePattern {k : ℕ}
    {Q₀ Q : Matrix (Fin k) (Fin k) SignType}
    (hQ₀ : IsIrreducibleTridiagonal Q₀) (hneg : IsNegEdgePattern Q₀ Q) :
    IsIrreducibleTridiagonal Q ∧
      ∀ i : Fin (k - 1), tridiagEdgeSign Q i = -tridiagEdgeSign Q₀ i := by
  obtain ⟨htri₀, hband₀⟩ := isIrreducibleTridiagonal_iff.1 hQ₀
  obtain ⟨-, hcsQ, -, -, hgraph, hedge⟩ := isNegEdgePattern_iff.1 hneg
  refine ⟨isIrreducibleTridiagonal_iff.2 ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩, fun i ↦ ?_⟩
  · by_contra hQne
    have hne : i ≠ j := by intro h; subst h; omega
    have hadjQ : (underlyingGraph Q).Adj i j := (hcsQ.underlyingGraph_adj_iff i j).2 ⟨hne, hQne⟩
    rw [hgraph] at hadjQ
    exact (underlyingGraph_adj_iff Q₀ i j).1 hadjQ |>.2.1 (htri₀ i j hij)
  · have hadj₀ : (underlyingGraph Q₀).Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ :=
      (underlyingGraph_adj_iff Q₀ _ _).2
        ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
         (hband₀ i hi).1, (hband₀ i hi).2⟩
    exact (underlyingGraph_adj_iff Q _ _).1 (hgraph.symm ▸ hadj₀) |>.2
  · have hi : i.1 + 1 < k := by omega
    have hadj₀ : (underlyingGraph Q₀).Adj ⟨i.1, Nat.lt_of_succ_lt hi⟩ ⟨i.1 + 1, hi⟩ :=
      (underlyingGraph_adj_iff Q₀ _ _).2
        ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
         (hband₀ i.1 hi).1, (hband₀ i.1 hi).2⟩
    rw [tridiagEdgeSign_def, tridiagEdgeSign_def]
    exact hedge _ _ hadj₀

private lemma isIrreducibleTridiagonal_submatrix_shift {n l k : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} (hP : IsIrreducibleTridiagonal P) (hlk : l + k ≤ n) :
    IsIrreducibleTridiagonal
      (P.submatrix (fun i : Fin k ↦ (⟨l + i.1, by omega⟩ : Fin n))
        (fun j : Fin k ↦ (⟨l + j.1, by omega⟩ : Fin n))) := by
  obtain ⟨htri, hband⟩ := isIrreducibleTridiagonal_iff.1 hP
  refine isIrreducibleTridiagonal_iff.2 ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · exact htri ⟨l + i.1, by omega⟩ ⟨l + j.1, by omega⟩ (by dsimp; omega)
  · have hlt : (l + i) + 1 < n := by omega
    have heq : (⟨(l + i) + 1, hlt⟩ : Fin n) = ⟨l + (i + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    simpa only [Matrix.submatrix_apply, ← heq] using hband (l + i) hlt

private lemma hasZeroDiag_submatrix_shift {n l k : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} (hzd : HasZeroDiag P) (hlk : l + k ≤ n) :
    HasZeroDiag
      (P.submatrix (fun i : Fin k ↦ (⟨l + i.1, by omega⟩ : Fin n))
        (fun j : Fin k ↦ (⟨l + j.1, by omega⟩ : Fin n))) := by
  rw [hasZeroDiag_iff]; intro i; exact hasZeroDiag_iff.1 hzd ⟨l + i.1, by omega⟩

private lemma tridiagEdgeSign_submatrix_shift {n l k : ℕ}
    (P : Matrix (Fin n) (Fin n) SignType) (hlk : l + k ≤ n) (i : Fin (k - 1)) :
    tridiagEdgeSign
        (P.submatrix (fun r : Fin k ↦ (⟨l + r.1, by omega⟩ : Fin n))
          (fun c : Fin k ↦ (⟨l + c.1, by omega⟩ : Fin n))) i =
      tridiagEdgeSign P ⟨l + i.1, by omega⟩ := by
  simp only [tridiagEdgeSign_def, edgeSign_def, Matrix.submatrix_apply]
  have heq : (⟨l + (i.1 + 1), by omega⟩ : Fin n) = ⟨l + i.1 + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq]

private lemma exists_tridiagMaxSignedPath_ending_at {n : ℕ}
    (P : Matrix (Fin n) (Fin n) SignType) {b : ℕ} (hb : b < n - 1)
    (hright : ∀ hb' : b + 1 < n - 1, tridiagEdgeSign P ⟨b + 1, hb'⟩ ≠ tridiagEdgeSign P ⟨b, hb⟩) :
    ∃ a, a ≤ b ∧ IsTridiagMaxSignedPath P a b := by
  classical
  let q : ℕ → Prop := fun a ↦
    a ≤ b ∧ ∀ (k : ℕ) (hk : k < n - 1), a ≤ k → k ≤ b →
      tridiagEdgeSign P ⟨k, hk⟩ = tridiagEdgeSign P ⟨b, hb⟩
  have hex : ∃ a, q a := ⟨b, le_rfl, fun k hk h1 h2 ↦
    congrArg (tridiagEdgeSign P) (Fin.ext (by dsimp; omega))⟩
  let a := Nat.find hex
  obtain ⟨hab, hconst⟩ := Nat.find_spec hex
  refine ⟨a, hab, isTridiagMaxSignedPath_iff.2 ⟨hab, hb, hconst, fun ha0 heq ↦ ?_, hright⟩⟩
  refine Nat.find_min hex (m := a - 1) (by omega) ⟨by omega, fun k hk h1 h2 ↦ ?_⟩
  by_cases hka : k = a - 1
  · subst hka; exact heq
  · exact hconst k hk (by omega) h2

private lemma exists_tridiagMaxSignedPath_starting_at {n : ℕ}
    (P : Matrix (Fin n) (Fin n) SignType) {a : ℕ} (ha : a < n - 1)
    (hleft : ∀ ha0 : 0 < a, tridiagEdgeSign P ⟨a - 1, by omega⟩ ≠ tridiagEdgeSign P ⟨a, ha⟩) :
    ∃ b, a ≤ b ∧ b < n - 1 ∧ IsTridiagMaxSignedPath P a b := by
  classical
  let q : ℕ → Prop := fun d ↦
    a + d + 1 = n - 1 ∨
      ∃ h : a + d + 1 < n - 1, tridiagEdgeSign P ⟨a + d + 1, h⟩ ≠ tridiagEdgeSign P ⟨a, ha⟩
  have hex : ∃ d, q d := ⟨n - 1 - 1 - a, Or.inl (by omega)⟩
  let d := Nat.find hex
  have hd_spec : q d := Nat.find_spec hex
  have hd_lt : a + d < n - 1 := by rcases hd_spec with h | ⟨h, _⟩ <;> omega
  have hconst_a : ∀ (k : ℕ) (hk : k < n - 1), a ≤ k → k ≤ a + d →
      tridiagEdgeSign P ⟨k, hk⟩ = tridiagEdgeSign P ⟨a, ha⟩ := by
    intro k hk hak hkd
    by_cases hka : k = a
    · exact congrArg (tridiagEdgeSign P) (Fin.ext hka)
    · have hmin := Nat.find_min hex (m := k - 1 - a) (by omega)
      simp only [q, not_or, not_exists] at hmin
      have hk_eq : a + (k - 1 - a) + 1 = k := by omega
      have hnotne := hmin.2 (hk_eq.symm ▸ hk); push Not at hnotne
      simpa only [Fin.ext_iff, hk_eq] using hnotne
  have hba : tridiagEdgeSign P ⟨a + d, hd_lt⟩ = tridiagEdgeSign P ⟨a, ha⟩ :=
    hconst_a (a + d) hd_lt (by omega) le_rfl
  refine ⟨a + d, by omega, hd_lt, isTridiagMaxSignedPath_iff.2
    ⟨by omega, hd_lt, fun k hk h1 h2 ↦ (hconst_a k hk h1 h2).trans hba.symm,
      fun ha0 ↦ hba.symm ▸ hleft ha0, fun hb' ↦ ?_⟩⟩
  rcases hd_spec with h | ⟨_, hne⟩
  · omega
  · exact hba.symm ▸ hne

private lemma even_of_other_maxSignedPath_of_le_one {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} (h1 : tridiagOddMaxPathCount P ≤ 1)
    {a b a' b' : ℕ} (hab : IsTridiagMaxSignedPath P a b) (hodd : Odd (b - a + 1))
    (hab' : IsTridiagMaxSignedPath P a' b') (hne : a' ≠ a ∨ b' ≠ b) :
    Even (b' - a' + 1) := by
  classical
  by_contra hnot
  have hodd' : Odd (b' - a' + 1) := Nat.not_even_iff_odd.1 hnot
  obtain ⟨hab_le, hb_lt, -⟩ := isTridiagMaxSignedPath_iff.1 hab
  obtain ⟨hab'_le, hb'_lt, -⟩ := isTridiagMaxSignedPath_iff.1 hab'
  let S : Finset (Fin (n - 1) × Fin (n - 1)) :=
    Finset.univ.filter fun p ↦ IsTridiagMaxSignedPath P p.1.1 p.2.1 ∧ Odd (p.2.1 - p.1.1 + 1)
  let p₁ : Fin (n - 1) × Fin (n - 1) := (⟨a, by omega⟩, ⟨b, hb_lt⟩)
  let p₂ : Fin (n - 1) × Fin (n - 1) := (⟨a', by omega⟩, ⟨b', hb'_lt⟩)
  have hp_ne : p₁ ≠ p₂ := fun h ↦ by
    rcases hne with ha | hb
    · exact ha (congrArg (fun p : Fin (n - 1) × Fin (n - 1) ↦ p.1.1) h).symm
    · exact hb (congrArg (fun p : Fin (n - 1) × Fin (n - 1) ↦ p.2.1) h).symm
  have hcard : 2 ≤ S.card := by
    have hsub : ({p₁, p₂} : Finset _) ⊆ S := Finset.insert_subset_iff.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hodd⟩,
       Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab', hodd'⟩)⟩
    have h2 := Finset.card_le_card hsub
    rwa [Finset.card_pair hp_ne] at h2
  rw [tridiagOddMaxPathCount_def] at h1
  change S.card ≤ 1 at h1; omega

private lemma even_prefix_of_even_maxSignedPaths {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} :
    ∀ r : ℕ, r ≤ n - 1 →
      (∀ (hr : 0 < r) (hr' : r < n - 1),
        tridiagEdgeSign P ⟨r - 1, by omega⟩ ≠ tridiagEdgeSign P ⟨r, hr'⟩) →
      (∀ a' b', IsTridiagMaxSignedPath P a' b' → b' < r → Even (b' - a' + 1)) →
      Even r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr hbdry heven
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact ⟨0, rfl⟩
    · obtain ⟨a', ha'_le, hmax'⟩ := exists_tridiagMaxSignedPath_ending_at P (b := r - 1) (by omega)
        (fun hb' ↦ by
          have hr' : r < n - 1 := by omega
          have heq : (⟨r - 1 + 1, hb'⟩ : Fin (n - 1)) = ⟨r, hr'⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact (hbdry hr_pos hr').symm)
      have hlen_ev : Even (r - 1 - a' + 1) := heven a' (r - 1) hmax' (by omega)
      obtain ⟨_, _, hconst', hleft', _⟩ := isTridiagMaxSignedPath_iff.1 hmax'
      have ha'_ev : Even a' := ih a' (by omega) (by omega)
        (fun ha0 ha'lt ↦ by rw [hconst' a' ha'lt le_rfl ha'_le]; exact hleft' ha0)
        (fun a'' b'' hmax'' hb'' ↦ heven a'' b'' hmax'' (by omega))
      obtain ⟨u, hu⟩ := ha'_ev; obtain ⟨v, hv⟩ := hlen_ev
      exact ⟨u + v, by omega⟩

private lemma even_suffix_of_even_maxSignedPaths {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} :
    ∀ d s : ℕ, s ≤ n - 1 → d = (n - 1) - s →
      (∀ (hs0 : 0 < s) (hs' : s < n - 1),
        tridiagEdgeSign P ⟨s - 1, by omega⟩ ≠ tridiagEdgeSign P ⟨s, hs'⟩) →
      (∀ a' b', IsTridiagMaxSignedPath P a' b' → s ≤ a' → Even (b' - a' + 1)) →
      Even d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s hs hd hbdry heven
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact ⟨0, rfl⟩
    · have hs_lt : s < n - 1 := by omega
      obtain ⟨b', hb'_ge, hb'_lt, hmax'⟩ := exists_tridiagMaxSignedPath_starting_at P hs_lt
        (fun hs0 ↦ hbdry hs0 hs_lt)
      have hlen_ev : Even (b' - s + 1) := heven s b' hmax' le_rfl
      obtain ⟨_, _, _, _, hright'⟩ := isTridiagMaxSignedPath_iff.1 hmax'
      have hrem_ev : Even ((n - 1) - (b' + 1)) := ih ((n - 1) - (b' + 1)) (by omega) (b' + 1)
        (by omega) rfl
        (fun _ hlt' ↦ by
          have heq : (⟨b' + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨b', hb'_lt⟩ := Fin.ext rfl
          rw [heq]; exact (hright' hlt').symm)
        (fun a'' b'' hmax'' ha'' ↦ heven a'' b'' hmax'' (by omega))
      obtain ⟨u, hu⟩ := hlen_ev; obtain ⟨v, hv⟩ := hrem_ev
      exact ⟨u + v, by omega⟩

private lemma interior_odd_maxSignedPath_neighbors_and_parity {n a b : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} (h1 : tridiagOddMaxPathCount P ≤ 1)
    (hab : IsTridiagMaxSignedPath P a b) (hodd : Odd (b - a + 1))
    (ha_pos : 0 < a) (hb_lt : b + 1 < n - 1) :
    2 ≤ a ∧ b + 2 < n - 1 ∧ Even a ∧ Even ((n - 1) - (b + 1)) ∧
      (∀ h1' : a - 2 < n - 1, ∀ h2' : a - 1 < n - 1,
        tridiagEdgeSign P ⟨a - 2, h1'⟩ = tridiagEdgeSign P ⟨a - 1, h2'⟩) ∧
      (∀ h1' : b + 2 < n - 1, ∀ h2' : b + 1 < n - 1,
        tridiagEdgeSign P ⟨b + 2, h1'⟩ = tridiagEdgeSign P ⟨b + 1, h2'⟩) := by
  obtain ⟨hab_le, hb_lt', hconst, hleft, hright⟩ := isTridiagMaxSignedPath_iff.1 hab
  have ha_lt : a < n - 1 := by omega
  have hbdry_a : ∀ (h0 : 0 < a) (hlt : a < n - 1),
      tridiagEdgeSign P ⟨a - 1, by omega⟩ ≠ tridiagEdgeSign P ⟨a, hlt⟩ := fun h0 hlt ↦ by
    rw [hconst a hlt le_rfl hab_le]; exact hleft h0
  have hbdry_b : ∀ (h0 : 0 < b + 1) (hlt : b + 1 < n - 1),
      tridiagEdgeSign P ⟨b + 1 - 1, by omega⟩ ≠ tridiagEdgeSign P ⟨b + 1, hlt⟩ := fun _ hlt ↦ by
    have heq : (⟨b + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨b, hb_lt'⟩ := Fin.ext rfl
    rw [heq]; exact (hright hlt).symm
  obtain ⟨a₁, ha₁_le, hmax₁⟩ := exists_tridiagMaxSignedPath_ending_at P (b := a - 1) (by omega)
    (fun hb' ↦ by
      have heq : (⟨a - 1 + 1, hb'⟩ : Fin (n - 1)) = ⟨a, ha_lt⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact (hbdry_a ha_pos ha_lt).symm)
  have hev₁ : Even (a - 1 - a₁ + 1) :=
    even_of_other_maxSignedPath_of_le_one h1 hab hodd hmax₁ (Or.inr (by omega))
  have ha2 : 2 ≤ a := by obtain ⟨r, hr⟩ := hev₁; omega
  have hleft_eq : ∀ (h1' : a - 2 < n - 1) (h2' : a - 1 < n - 1),
      tridiagEdgeSign P ⟨a - 2, h1'⟩ = tridiagEdgeSign P ⟨a - 1, h2'⟩ := fun h1' h2' ↦ by
    obtain ⟨_, _, hc₁, -, -⟩ := isTridiagMaxSignedPath_iff.1 hmax₁
    have ha₁_lt : a₁ ≤ a - 2 := by obtain ⟨r, hr⟩ := hev₁; omega
    exact hc₁ (a - 2) h1' ha₁_lt (by omega)
  obtain ⟨b₂, hb₂_ge, hb₂_lt, hmax₂⟩ := exists_tridiagMaxSignedPath_starting_at P hb_lt
    (fun h0 ↦ hbdry_b h0 hb_lt)
  have hev₂ : Even (b₂ - (b + 1) + 1) :=
    even_of_other_maxSignedPath_of_le_one h1 hab hodd hmax₂ (Or.inl (by omega))
  have hb2 : b + 2 < n - 1 := by obtain ⟨r, hr⟩ := hev₂; omega
  have hright_eq : ∀ (h1' : b + 2 < n - 1) (h2' : b + 1 < n - 1),
      tridiagEdgeSign P ⟨b + 2, h1'⟩ = tridiagEdgeSign P ⟨b + 1, h2'⟩ := fun h1' h2' ↦ by
    obtain ⟨_, _, hc₂, -, -⟩ := isTridiagMaxSignedPath_iff.1 hmax₂
    have hb₂_ge2 : b + 2 ≤ b₂ := by obtain ⟨r, hr⟩ := hev₂; omega
    exact (hc₂ (b + 2) h1' (by omega) hb₂_ge2).trans (hc₂ (b + 1) h2' le_rfl hb₂_ge).symm
  have ha_ev : Even a := even_prefix_of_even_maxSignedPaths a (by omega) hbdry_a
    fun a' b' hmax' hb' ↦
      even_of_other_maxSignedPath_of_le_one h1 hab hodd hmax' (Or.inr (by omega))
  have hb_ev : Even ((n - 1) - (b + 1)) :=
    even_suffix_of_even_maxSignedPaths ((n - 1) - (b + 1)) (b + 1) (by omega) rfl hbdry_b
      fun a' b' hmax' ha' ↦
        even_of_other_maxSignedPath_of_le_one h1 hab hodd hmax' (Or.inl (by omega))
  exact ⟨ha2, hb2, ha_ev, hb_ev, hleft_eq, hright_eq⟩

private lemma exists_extended_block_of_interior_odd_run {n l L : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} (hcount : tridiagOddMaxPathCount P ≤ 1)
    (hL : Odd L) (hl : l + (L + 3) ≤ n) {s : SignType} (hs : s = 1 ∨ s = -1)
    (heL : tridiagEdgeSign P ⟨l, by omega⟩ = s)
    (heM : ∀ j (hj : j < L), tridiagEdgeSign P ⟨l + 1 + j, by omega⟩ = -s)
    (heR : tridiagEdgeSign P ⟨l + L + 1, by omega⟩ = s) :
    ∃ (l' : ℕ) (hl' : l' + (L + 5) ≤ n),
      Even l' ∧ Even (n - (l' + (L + 5))) ∧
      tridiagEdgeSign P ⟨l', by omega⟩ = s ∧
      tridiagEdgeSign P ⟨l' + 1, by omega⟩ = s ∧
      (∀ j (hj : j < L), tridiagEdgeSign P ⟨l' + 2 + j, by omega⟩ = -s) ∧
      tridiagEdgeSign P ⟨l' + L + 2, by omega⟩ = s ∧
      tridiagEdgeSign P ⟨l' + L + 3, by omega⟩ = s := by
  have hLpos : 1 ≤ L := by obtain ⟨r, rfl⟩ := hL; omega
  have hs_ne : s ≠ -s := by rcases hs with rfl | rfl <;> decide
  have hmid_last : tridiagEdgeSign P ⟨l + L, by omega⟩ = -s := by
    have h1 := heM (L - 1) (by omega)
    have hEq : (⟨l + 1 + (L - 1), by omega⟩ : Fin (n - 1)) = ⟨l + L, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [hEq] at h1
  have hmid : IsTridiagMaxSignedPath P (l + 1) (l + L) :=
    isTridiagMaxSignedPath_iff.2 ⟨by omega, by omega,
      fun k hk h1 h2 ↦ by
        rw [hmid_last]
        have hm := heM (k - (l + 1)) (by omega)
        have hEq : (⟨l + 1 + (k - (l + 1)), by omega⟩ : Fin (n - 1)) = ⟨k, hk⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hEq] at hm,
      fun _ ↦ by
        have hEq : (⟨l + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨l, by omega⟩ := Fin.ext rfl
        rw [hEq, heL, hmid_last]; exact hs_ne,
      fun _ ↦ by
        have hEq : (⟨l + L + 1, by omega⟩ : Fin (n - 1)) = ⟨l + L + 1, by omega⟩ := rfl
        rw [hEq, heR, hmid_last]; exact hs_ne⟩
  have hodd_len : Odd ((l + L) - (l + 1) + 1) := by
    have : (l + L) - (l + 1) + 1 = L := by omega
    rwa [this]
  obtain ⟨ha2, hb2, ha_ev, hb_ev, hleft_eq, hright_eq⟩ :=
    interior_odd_maxSignedPath_neighbors_and_parity hcount hmid hodd_len (by omega) (by omega)
  let l' : ℕ := l - 1
  have hl' : l' + (L + 5) ≤ n := by omega
  have hl'_ev : Even l' := by obtain ⟨r, hr⟩ := ha_ev; exact ⟨r - 1, by omega⟩
  have hr'_ev : Even (n - (l' + (L + 5))) := by obtain ⟨r, hr⟩ := hb_ev; exact ⟨r - 1, by omega⟩
  refine ⟨l', hl', hl'_ev, hr'_ev, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hleft_eq (by omega) (by omega)
    have hEq1 : (⟨l + 1 - 2, by omega⟩ : Fin (n - 1)) = ⟨l', by omega⟩ :=
      Fin.ext (by dsimp [l']; omega)
    have hEq2 : (⟨l + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨l, by omega⟩ := Fin.ext rfl
    rw [hEq1, hEq2, heL] at h1; exact h1
  · have hEq : (⟨l' + 1, by omega⟩ : Fin (n - 1)) = ⟨l, by omega⟩ :=
      Fin.ext (by dsimp [l']; omega)
    rwa [hEq]
  · intro j hj
    have hEq : (⟨l' + 2 + j, by omega⟩ : Fin (n - 1)) = ⟨l + 1 + j, by omega⟩ :=
      Fin.ext (by dsimp [l']; omega)
    rw [hEq]; exact heM j hj
  · have hEq : (⟨l' + L + 2, by omega⟩ : Fin (n - 1)) = ⟨l + L + 1, by omega⟩ :=
      Fin.ext (by dsimp [l']; omega)
    rwa [hEq]
  · have h1 := hright_eq (by omega) (by omega)
    have hEq1 : (⟨l + L + 2, by omega⟩ : Fin (n - 1)) = ⟨l' + L + 3, by omega⟩ :=
      Fin.ext (by dsimp [l']; omega)
    have hEq2 : (⟨l + L + 1, by omega⟩ : Fin (n - 1)) = ⟨l + L + 1, by omega⟩ := rfl
    rw [hEq1, hEq2, heR] at h1; exact h1

private lemma mkTridiagPattern_spec {k : ℕ} (up lo : Fin (k - 1) → SignType)
    (hup : ∀ i, up i ≠ 0) (hlo : ∀ i, lo i ≠ 0) :
    IsIrreducibleTridiagonal (mkTridiagPattern up lo) ∧
      HasZeroDiag (mkTridiagPattern up lo) ∧
      tridiagEdgeSign (mkTridiagPattern up lo) = fun i ↦ up i * lo i := by
  refine ⟨isIrreducibleTridiagonal_iff.2 ⟨isTridiagonal_mkTridiagPattern up lo, fun i hi ↦ ?_⟩,
    hasZeroDiag_mkTridiagPattern up lo, funext fun i ↦ ?_⟩
  · simp only [mkTridiagPattern_apply]
    refine ⟨by simpa using hup ⟨i, by omega⟩, ?_⟩
    split_ifs with hbad
    · omega
    · exact hlo ⟨i, by omega⟩
  · simp only [tridiagEdgeSign_def, edgeSign_def, mkTridiagPattern_apply, dite_true]
    split_ifs with hbad
    · omega
    · exact congrArg₂ (· * ·) (congrArg up (Fin.ext rfl)) (congrArg lo (Fin.ext rfl))

private lemma patternP4_spec :
    IsIrreducibleTridiagonal patternP4 ∧ HasZeroDiag patternP4 ∧
      tridiagEdgeSign patternP4 = ![1, -1, 1] := by
  rw [patternP4_def]
  obtain ⟨hirr, hzd, hsign⟩ := mkTridiagPattern_spec (k := 4) ![1, -1, 1] ![1, 1, 1]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  exact ⟨hirr, hzd, hsign.trans (funext fun i ↦ by fin_cases i <;> decide)⟩

private lemma patternP6Prime_spec :
    IsIrreducibleTridiagonal patternP6Prime ∧ HasZeroDiag patternP6Prime ∧
      tridiagEdgeSign patternP6Prime = ![1, -1, -1, -1, 1] := by
  rw [patternP6Prime_def]
  obtain ⟨hirr, hzd, hsign⟩ := mkTridiagPattern_spec (k := 6) ![1, -1, -1, -1, 1] ![1, 1, 1, 1, 1]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  exact ⟨hirr, hzd, hsign.trans (funext fun i ↦ by fin_cases i <;> decide)⟩

private lemma tridiagEdgeSign_of_submatrix_contig {k n : ℕ} (hk : 3 ≤ k)
    {Q : Matrix (Fin k) (Fin k) SignType} {P : Matrix (Fin n) (Fin n) SignType}
    (hQ : IsIrreducibleTridiagonal Q) (hP : IsIrreducibleTridiagonal P) (hsub : IsSubmatrix Q P) :
    ∃ (l : ℕ) (hlk : l + k ≤ n),
      ∀ i : Fin (k - 1), tridiagEdgeSign P ⟨l + i.1, by omega⟩ = tridiagEdgeSign Q i := by
  obtain ⟨r, c, hr, hc, hrc_sub⟩ := isSubmatrix_iff.1 hsub
  obtain ⟨rfl, hcontig⟩ := isSubmatrix_tridiag_contiguous hk hQ
    (isIrreducibleTridiagonal_iff.1 hP).1 hr hc hrc_sub
  let l : ℕ := (r ⟨0, by omega⟩ : ℕ)
  have hlk : l + k ≤ n := by
    have hlast := hcontig ⟨k - 1, by omega⟩
    have hlt := (r ⟨k - 1, by omega⟩).isLt
    dsimp [l] at hlast; omega
  refine ⟨l, hlk, fun i ↦ ?_⟩
  have hr1 : r ⟨i.1, by omega⟩ = ⟨l + i.1, by omega⟩ := Fin.ext (hcontig ⟨i.1, by omega⟩)
  have hr2 : r ⟨i.1 + 1, by omega⟩ = ⟨l + i.1 + 1, by omega⟩ :=
    Fin.ext (by have := hcontig ⟨i.1 + 1, by omega⟩; dsimp [l] at this ⊢; omega)
  have h1 := congrFun (congrFun hrc_sub ⟨i.1, by omega⟩) ⟨i.1 + 1, by omega⟩
  have h2 := congrFun (congrFun hrc_sub ⟨i.1 + 1, by omega⟩) ⟨i.1, by omega⟩
  simp only [Matrix.submatrix_apply, hr1, hr2] at h1 h2
  simp only [tridiagEdgeSign_def, edgeSign_def, ← h1, ← h2]

/-- **Theorem `nth3.4`**: If an irreducible zero-diagonal tridiagonal sign pattern `P` contains
`P₄` or any edge-sign negation `(P₄)_-` as a submatrix, then `P` does not require a unique
inertia. -/
theorem not_requiresUniqueInertia_of_submatrix_P4_or_neg {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P)
    (hsub : IsSubmatrix patternP4 P ∨ ∃ Q, IsNegEdgePattern patternP4 Q ∧ IsSubmatrix Q P) :
    ¬ RequiresUniqueInertia P := by
  have hex : ∃ (l : ℕ) (hl4 : l + 4 ≤ n) (s : SignType), (s = 1 ∨ s = -1) ∧
      tridiagEdgeSign P ⟨l, by omega⟩ = s ∧
      tridiagEdgeSign P ⟨l + 1, by omega⟩ = -s ∧
      tridiagEdgeSign P ⟨l + 2, by omega⟩ = s := by
    rcases hsub with hP4 | ⟨Q, hneg, hQsub⟩
    · obtain ⟨l, hlk, he⟩ := tridiagEdgeSign_of_submatrix_contig (by omega)
        patternP4_spec.1 hP hP4
      exact ⟨l, hlk, 1, Or.inl rfl, by simpa [patternP4_spec.2.2] using he 0,
        by simpa [patternP4_spec.2.2] using he 1, by simpa [patternP4_spec.2.2] using he 2⟩
    · obtain ⟨hQirr, hQsign⟩ := isIrreducibleTridiagonal_of_isNegEdgePattern patternP4_spec.1 hneg
      obtain ⟨l, hlk, he⟩ := tridiagEdgeSign_of_submatrix_contig (by omega) hQirr hP hQsub
      exact ⟨l, hlk, -1, Or.inr rfl, by simpa [hQsign, patternP4_spec.2.2] using he 0,
        by simpa [hQsign, patternP4_spec.2.2] using he 1,
        by simpa [hQsign, patternP4_spec.2.2] using he 2⟩
  obtain ⟨l, hl4, s, hs, he0, he1, he2⟩ := hex
  intro hreq
  obtain ⟨l', hl'6, hl'_ev, hr'_ev, h0, h1, hM, h3, h4⟩ :=
    exists_extended_block_of_interior_odd_run (L := 1)
      (tridiagOddMaxPathCount_le_one_of_requiresUniqueInertia hP hzd hreq) ⟨0, rfl⟩ hl4 hs he0
      (fun j hj ↦ by
        have hj0 : j = 0 := by omega
        subst hj0; exact he1) he2
  let P_sub : Matrix (Fin 6) (Fin 6) SignType :=
    P.submatrix (fun i : Fin 6 ↦ (⟨l' + i.1, by omega⟩ : Fin n))
      (fun j : Fin 6 ↦ (⟨l' + j.1, by omega⟩ : Fin n))
  have hPsub_irr : IsIrreducibleTridiagonal P_sub :=
    isIrreducibleTridiagonal_submatrix_shift hP hl'6
  have hPsub_zd : HasZeroDiag P_sub := hasZeroDiag_submatrix_shift hzd hl'6
  have hsub_sign : tridiagEdgeSign P_sub = ![s, s, -s, s, s] := funext fun i ↦ by
    rw [tridiagEdgeSign_submatrix_shift P hl'6 i]
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using hM 0 (by omega)
    · simpa using h3
    · simpa using h4
  rcases hs with rfl | rfl
  · exact not_requiresUniqueInertia_of_tridiag_distinct_block hP hzd hl'6 hl'_ev hr'_ev (by omega)
      (exists_distinct_witness_P6 hPsub_irr hPsub_zd hsub_sign) hreq
  · exact not_requiresUniqueInertia_of_tridiag_distinct_block hP hzd hl'6 hl'_ev hr'_ev (by omega)
      (exists_distinct_witness_P6Neg hPsub_irr hPsub_zd hsub_sign) hreq

/-- Direct specialization of Theorem `nth3.4` to the canonical subpatterns `patternP4` and
`patternP4Neg`. -/
theorem not_requiresUniqueInertia_of_submatrix_P4_or_P4Neg {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P)
    (hsub : IsSubmatrix patternP4 P ∨ IsSubmatrix patternP4Neg P) :
    ¬ RequiresUniqueInertia P :=
  not_requiresUniqueInertia_of_submatrix_P4_or_neg hP hzd
    (hsub.imp_right fun h ↦
      ⟨patternP4Neg, by
        rw [patternP4Neg_def]
        exact isNegEdgePattern_negUpperPattern patternP4_spec.1.isCombinatoriallySymmetric
          patternP4_spec.2.1, h⟩)

/-- **Theorem `nth8` / `nth3.18`**: If an irreducible zero-diagonal tridiagonal sign pattern `P`
contains `P₆'` or any edge-sign negation `(P₆')_-` as a submatrix, then `P` does not require a
unique inertia. -/
theorem not_requiresUniqueInertia_of_submatrix_P6Prime_or_neg {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P)
    (hsub : IsSubmatrix patternP6Prime P ∨
      ∃ Q, IsNegEdgePattern patternP6Prime Q ∧ IsSubmatrix Q P) :
    ¬ RequiresUniqueInertia P := by
  have hex : ∃ (l : ℕ) (hl6 : l + 6 ≤ n) (s : SignType), (s = 1 ∨ s = -1) ∧
      tridiagEdgeSign P ⟨l, by omega⟩ = s ∧
      tridiagEdgeSign P ⟨l + 1, by omega⟩ = -s ∧
      tridiagEdgeSign P ⟨l + 2, by omega⟩ = -s ∧
      tridiagEdgeSign P ⟨l + 3, by omega⟩ = -s ∧
      tridiagEdgeSign P ⟨l + 4, by omega⟩ = s := by
    rcases hsub with hP6' | ⟨Q, hneg, hQsub⟩
    · obtain ⟨l, hlk, he⟩ := tridiagEdgeSign_of_submatrix_contig (by omega)
        patternP6Prime_spec.1 hP hP6'
      exact ⟨l, hlk, 1, Or.inl rfl, by simpa [patternP6Prime_spec.2.2] using he 0,
        by simpa [patternP6Prime_spec.2.2] using he 1,
        by simpa [patternP6Prime_spec.2.2] using he 2,
        by simpa [patternP6Prime_spec.2.2] using he 3,
        by simpa [patternP6Prime_spec.2.2] using he 4⟩
    · obtain ⟨hQirr, hQsign⟩ :=
        isIrreducibleTridiagonal_of_isNegEdgePattern patternP6Prime_spec.1 hneg
      obtain ⟨l, hlk, he⟩ := tridiagEdgeSign_of_submatrix_contig (by omega) hQirr hP hQsub
      exact ⟨l, hlk, -1, Or.inr rfl, by simpa [hQsign, patternP6Prime_spec.2.2] using he 0,
        by simpa [hQsign, patternP6Prime_spec.2.2] using he 1,
        by simpa [hQsign, patternP6Prime_spec.2.2] using he 2,
        by simpa [hQsign, patternP6Prime_spec.2.2] using he 3,
        by simpa [hQsign, patternP6Prime_spec.2.2] using he 4⟩
  obtain ⟨l, hl6, s, hs, he0, he1, he2, he3, he4⟩ := hex
  intro hreq
  obtain ⟨l', hl'8, hl'_ev, hr'_ev, h0, h1, hM, h5, h6⟩ :=
    exists_extended_block_of_interior_odd_run (L := 3)
      (tridiagOddMaxPathCount_le_one_of_requiresUniqueInertia hP hzd hreq) ⟨1, rfl⟩ hl6 hs he0
      (fun j hj ↦ by
        interval_cases j
        · exact he1
        · exact he2
        · exact he3) he4
  let P_sub : Matrix (Fin 8) (Fin 8) SignType :=
    P.submatrix (fun i : Fin 8 ↦ (⟨l' + i.1, by omega⟩ : Fin n))
      (fun j : Fin 8 ↦ (⟨l' + j.1, by omega⟩ : Fin n))
  have hPsub_irr : IsIrreducibleTridiagonal P_sub :=
    isIrreducibleTridiagonal_submatrix_shift hP hl'8
  have hPsub_zd : HasZeroDiag P_sub := hasZeroDiag_submatrix_shift hzd hl'8
  have hsub_sign : tridiagEdgeSign P_sub = ![s, s, -s, -s, -s, s, s] := funext fun i ↦ by
    rw [tridiagEdgeSign_submatrix_shift P hl'8 i]
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using hM 0 (by omega)
    · simpa using hM 1 (by omega)
    · simpa using hM 2 (by omega)
    · simpa using h5
    · simpa using h6
  rcases hs with rfl | rfl
  · exact not_requiresUniqueInertia_of_tridiag_distinct_block hP hzd hl'8 hl'_ev hr'_ev (by omega)
      (exists_distinct_witness_P8Prime hPsub_irr hPsub_zd hsub_sign) hreq
  · exact not_requiresUniqueInertia_of_tridiag_distinct_block hP hzd hl'8 hl'_ev hr'_ev (by omega)
      (exists_distinct_witness_P8PrimeNeg hPsub_irr hPsub_zd hsub_sign) hreq

/-- Direct specialization of Theorem `nth8` / `nth3.18` to the canonical subpatterns
`patternP6Prime` and `patternP6PrimeNeg`. -/
theorem not_requiresUniqueInertia_of_submatrix_P6Prime_or_P6PrimeNeg {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P)
    (hsub : IsSubmatrix patternP6Prime P ∨ IsSubmatrix patternP6PrimeNeg P) :
    ¬ RequiresUniqueInertia P :=
  not_requiresUniqueInertia_of_submatrix_P6Prime_or_neg hP hzd
    (hsub.imp_right fun h ↦
      ⟨patternP6PrimeNeg, by
        rw [patternP6PrimeNeg_def]
        exact isNegEdgePattern_negUpperPattern patternP6Prime_spec.1.isCombinatoriallySymmetric
          patternP6Prime_spec.2.1, h⟩)

end ForbiddenSubpatterns

end Papers.arxiv_2508_21509
