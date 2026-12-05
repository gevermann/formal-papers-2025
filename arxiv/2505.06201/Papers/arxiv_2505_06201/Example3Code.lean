module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import Papers.arxiv_2505_06201.Examples

/-!
# Worked Example 3: Spectral Nulls, Check Tensor, Minimum Distance, and Counterexamples

This module formalizes Section 4.2, Example 3 and Figure 4.1 of
`arXiv:2505.06201v1`: the $(2, 2)$-constacyclic $4 \times 5$ code `exampleCode2D` over
$\mathbb{F}_3$, its common zero and essential common zero sets, minimal-polynomial identities,
the $4 \times 5 \times 8$ check tensor $\mathbf{H}$, the $8$ Figure 4.1 spectral nulls,
exact minimum distance $d_{\min} = 3$, and concrete counterexamples to Theorem 12 and Method II
uniqueness at $t \le \lfloor |V_c|/2 \rfloor$, using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06201.exampleCode2D`,
  `Papers.arxiv_2505_06201.isConstacyclicCode2D_exampleCode2D`,
  `Papers.arxiv_2505_06201.commonZeroSet_exampleCode2D`, and
  `Papers.arxiv_2505_06201.isEssentialCommonZeroSet_exampleCode2D`: Example 3
  $(2, 2)$-constacyclic code, CZ set $V_c$, and ECZ set $\widehat{V}_c$.
* `Papers.arxiv_2505_06201.example3_minimal_polynomial_identities`,
  `Papers.arxiv_2505_06201.example3CheckTensor`,
  `Papers.arxiv_2505_06201.example3_checkTensor`, and
  `Papers.arxiv_2505_06201.example3_parityPositions_invertible`: minimal polynomials, check
  tensor $\mathbf{H}$, and invertibility of its $8 \times 8$ parity-check block on
  $\{0, 1\} \times \{0, 1, 2, 3\}$.
* `Papers.arxiv_2505_06201.mem_codeSpectralNullSet_exampleCode2D`,
  `Papers.arxiv_2505_06201.finrank_exampleCode2D`,
  `Papers.arxiv_2505_06201.minDist2D_exampleCode2D`, and
  `Papers.arxiv_2505_06201.not_isMDS2D_exampleCode2D`: Figure 4.1 spectral nulls, dimension $12$,
  minimum distance $d_{\min} = 3$, and non-MDS proof.
* `Papers.arxiv_2505_06201.theorem12_example3_counterexample` and
  `Papers.arxiv_2505_06201.nonMDS_example3_counterexample`: concrete counterexamples on
  `exampleCode2D` refuting the unguarded Theorem 12 and $|V_c|/2$ uniqueness claims.

## Source correspondence

* Section 4.2, Example 3 (`\label{NullExamp}`, lines 690–758) & Figure 4.1 (`Spectral_Nulls1.png`):
  `exampleCode2D`, `example3_minimal_polynomial_identities`, `example3CheckTensor`,
  `example3_parityPositions_invertible`, `mem_codeSpectralNullSet_exampleCode2D`,
  `finrank_exampleCode2D`, `minDist2D_exampleCode2D`.

## Formalization notes

`theorem12_example3_counterexample` and `nonMDS_example3_counterexample` witness why the main
text's Theorem 12 and $|V_c|/2$ claims fail on `exampleCode2D`.
-/

public section

namespace Papers.arxiv_2505_06201

open Matrix Polynomial
open scoped Papers.arxiv_2505_06201

/-! ### Section 4.2, Example 3, Figure 4.1, and $d_{\min} = 3$ -/

section Example3

/-- The $(2, 2)$-constacyclic $4 \times 5$ code over $\mathbb{F}_3$ defined by vanishing on
`exampleVcSet`. -/
noncomputable def exampleCode2D : TwoDimLinearCode (ZMod 3) 4 5 where
  carrier := {c | ∀ p ∈ exampleVcSet, evalArray c p.1 p.2 = 0}
  zero_mem' _ _ := evalArray_zero _ _
  add_mem' ha hb p hp := by rw [evalArray_add, ha p hp, hb p hp, add_zero]
  smul_mem' r a ha p hp := by rw [evalArray_smul, ha p hp, mul_zero]

@[simp, grind =]
theorem mem_exampleCode2D_iff (c : Matrix (Fin 4) (Fin 5) (ZMod 3)) :
    c ∈ exampleCode2D ↔ ∀ p ∈ exampleVcSet, evalArray c p.1 p.2 = 0 := by
  rfl

private lemma evalArray_colConstacyclicShift {M N : ℕ} [NeZero M] (μ₁ : (ZMod 3)ˣ)
    (c : Matrix (Fin M) (Fin N) (ZMod 3)) {a b : GF81}
    (ha : a ^ M = algebraMap (ZMod 3) GF81 (μ₁ : ZMod 3)) :
    evalArray (colConstacyclicShift (ZMod 3) M N μ₁ c) a b = a * evalArray c a b := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [evalArray_def, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, colConstacyclicShift_apply,
      TauCeti.constacyclicShift_apply_zero, Fin.val_succ,
      TauCeti.constacyclicShift_apply_succ, map_mul]
    have hzero : (∑ j : Fin N, algebraMap (ZMod 3) GF81 (c (Fin.last m) j) *
          algebraMap (ZMod 3) GF81 (μ₁ : ZMod 3) * b ^ (j : ℕ)) =
        ∑ j : Fin N, a * (algebraMap (ZMod 3) GF81 (c (Fin.last m) j) *
          a ^ ((Fin.last m : Fin (m + 1)) : ℕ) * b ^ (j : ℕ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← ha, Fin.val_last, pow_succ']
      ring
    have hsucc : (∑ i : Fin m, ∑ j : Fin N, algebraMap (ZMod 3) GF81 (c i.castSucc j) *
          a ^ ((i : ℕ) + 1) * b ^ (j : ℕ)) =
        ∑ i : Fin m, ∑ j : Fin N, a * (algebraMap (ZMod 3) GF81 (c i.castSucc j) *
          a ^ ((i.castSucc : Fin (m + 1)) : ℕ) * b ^ (j : ℕ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_castSucc, pow_succ']
      ring
    rw [hzero, hsucc, add_comm]
    simp_rw [← Finset.mul_sum]
    rw [← mul_add, evalArray_def, Fin.sum_univ_castSucc]

private lemma evalArray_rowConstacyclicShift {M N : ℕ} [NeZero N] (μ₂ : (ZMod 3)ˣ)
    (c : Matrix (Fin M) (Fin N) (ZMod 3)) {a b : GF81}
    (hb : b ^ N = algebraMap (ZMod 3) GF81 (μ₂ : ZMod 3)) :
    evalArray (rowConstacyclicShift (ZMod 3) M N μ₂ c) a b = b * evalArray c a b := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    rw [evalArray_def, evalArray_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, rowConstacyclicShift_apply,
      TauCeti.constacyclicShift_apply_zero, Fin.val_succ,
      TauCeti.constacyclicShift_apply_succ, map_mul]
    have hzero : algebraMap (ZMod 3) GF81 (c i (Fin.last n)) *
          algebraMap (ZMod 3) GF81 (μ₂ : ZMod 3) * a ^ (i : ℕ) =
        b * (algebraMap (ZMod 3) GF81 (c i (Fin.last n)) * a ^ (i : ℕ) *
          b ^ ((Fin.last n : Fin (n + 1)) : ℕ)) := by
      rw [← hb, Fin.val_last, pow_succ']
      ring
    have hsucc : (∑ j : Fin n, algebraMap (ZMod 3) GF81 (c i j.castSucc) * a ^ (i : ℕ) *
          b ^ ((j : ℕ) + 1)) =
        ∑ j : Fin n, b * (algebraMap (ZMod 3) GF81 (c i j.castSucc) * a ^ (i : ℕ) *
          b ^ ((j.castSucc : Fin (n + 1)) : ℕ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_castSucc, pow_succ']
      ring
    rw [hzero, hsucc, add_comm, ← Finset.mul_sum, ← mul_add]
    congr 1
    exact (Fin.sum_univ_castSucc (fun j : Fin (n + 1) ↦
      algebraMap (ZMod 3) GF81 (c i j) * a ^ (i : ℕ) * b ^ (j : ℕ))).symm

/-- `exampleCode2D` is a 2-D $(2, 2)$-constacyclic code over $\mathbb{F}_3$. -/
theorem isConstacyclicCode2D_exampleCode2D :
    IsConstacyclicCode2D twoUnitF3 twoUnitF3 exampleCode2D := by
  rw [isConstacyclicCode2D_iff, isColConstacyclicCode_iff, isRowConstacyclicCode_iff]
  refine ⟨fun c hc p hp ↦ ?_, fun c hc p hp ↦ ?_⟩
  · have hgrid := exampleVcSet_subset_commonRootGrid hp
    rw [mem_commonRootGrid_iff] at hgrid
    rw [evalArray_colConstacyclicShift twoUnitF3 c (by simpa using hgrid.1),
      (mem_exampleCode2D_iff c).mp hc p hp, mul_zero]
  · have hgrid := exampleVcSet_subset_commonRootGrid hp
    rw [mem_commonRootGrid_iff] at hgrid
    rw [evalArray_rowConstacyclicShift twoUnitF3 c (by simpa using hgrid.2),
      (mem_exampleCode2D_iff c).mp hc p hp, mul_zero]

private def example3Weight3Codeword : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
  Matrix.single 0 0 2 + Matrix.single 1 0 1 + Matrix.single 2 0 1

private def example3RowCodeword : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
  !![1, 2, 1, 2, 1;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

private lemma example3Weight3Codeword_mem : example3Weight3Codeword ∈ exampleCode2D := by
  rw [mem_exampleCode2D_iff]
  intro p hp
  obtain ⟨k, rfl⟩ := (mem_exampleVcSet_iff_exists_fin8 p).mp hp
  rw [exampleVcList_apply, ← vecEval_vecEvalArray α81_pow_four_vecEval α81_pow_80]
  have hdec : ∀ k : Fin 8,
      vecEvalArray m81 (vcExpPairs k).1 (vcExpPairs k).2 example3Weight3Codeword = vecZero := by
    decide
  rw [hdec k, vecEval_vecZero]

private lemma example3RowCodeword_mem : example3RowCodeword ∈ exampleCode2D := by
  rw [mem_exampleCode2D_iff]
  intro p hp
  obtain ⟨k, rfl⟩ := (mem_exampleVcSet_iff_exists_fin8 p).mp hp
  rw [exampleVcList_apply, ← vecEval_vecEvalArray α81_pow_four_vecEval α81_pow_80]
  have hdec : ∀ k : Fin 8,
      vecEvalArray m81 (vcExpPairs k).1 (vcExpPairs k).2 example3RowCodeword = vecZero := by
    decide
  rw [hdec k, vecEval_vecZero]

/-- The common zero set of `exampleCode2D` is exactly `exampleVcSet`. -/
theorem commonZeroSet_exampleCode2D :
    commonZeroSet GF81 (2 : ZMod 3) (2 : ZMod 3) exampleCode2D = exampleVcSet := by
  apply Set.Subset.antisymm
  · intro p hp
    have hγ : γ81 ^ 4 = algebraMap (ZMod 3) GF81 (twoUnitF3 : ZMod 3) := by
      rw [coe_twoUnitF3]
      exact γ81_pow_four
    have hβ : β81 ^ 5 = algebraMap (ZMod 3) GF81 (twoUnitF3 : ZMod 3) := by
      rw [coe_twoUnitF3]
      exact β81_pow_five
    have hp' : p ∈ commonZeroSet GF81 (twoUnitF3 : ZMod 3) (twoUnitF3 : ZMod 3) exampleCode2D := by
      rwa [coe_twoUnitF3]
    obtain ⟨⟨⟨θ, φ⟩, _⟩, hθφ⟩ := (codeSpectralNullSetEquivCommonZeroSet γ81 β81 ζ1_81 ζ2_81 hγ hβ
      isPrimitiveRoot_ζ1_81 isPrimitiveRoot_ζ2_81 exampleCode2D).surjective ⟨p, hp'⟩
    have hp_eq : p = (α81 ^ (10 + 20 * θ.1), α81 ^ (8 + 16 * φ.1)) := by
      have hval : (γ81 * ζ1_81 ^ (θ : ℕ), β81 * ζ2_81 ^ (φ : ℕ)) = p := by
        simpa [codeSpectralNullSetEquivCommonZeroSet_apply] using congrArg Subtype.val hθφ
      rw [← hval, γ81_def, ζ1_81_def, β81_def, ζ2_81_def, pow_add, pow_mul, pow_add, pow_mul]
    rw [mem_commonZeroSet_iff] at hp
    rw [hp_eq]
    have hw3 := hp.2 example3Weight3Codeword example3Weight3Codeword_mem
    have hrow := hp.2 example3RowCodeword example3RowCodeword_mem
    rw [hp_eq, ← vecEval_vecEvalArray α81_pow_four_vecEval α81_pow_80, ← vecEval_vecZero α81]
      at hw3 hrow
    have hw3' := vecEval_α81_inj hw3
    have hrow' := vecEval_α81_inj hrow
    have hvc : (θ.1 = 0 ∨ θ.1 = 1) ∧ (φ.1 = 0 ∨ φ.1 = 1 ∨ φ.1 = 3 ∨ φ.1 = 4) := by
      fin_cases θ <;> fin_cases φ <;>
        first
        | exact ⟨by decide, by decide⟩
        | exact absurd hw3' (by decide)
        | exact absurd hrow' (by decide)
    rw [mem_exampleVcSet_iff_exists_fin8]
    rcases hvc with ⟨ht, hp'⟩
    rcases ht with hθ0 | hθ1 <;> rcases hp' with hφ0 | hφ1 | hφ3 | hφ4
    · exact ⟨0, by rw [hθ0, hφ0]; rfl⟩
    · exact ⟨4, by rw [hθ0, hφ1]; rfl⟩
    · exact ⟨6, by rw [hθ0, hφ3]; rfl⟩
    · exact ⟨2, by rw [hθ0, hφ4]; rfl⟩
    · exact ⟨7, by rw [hθ1, hφ0]; rfl⟩
    · exact ⟨1, by rw [hθ1, hφ1]; rfl⟩
    · exact ⟨3, by rw [hθ1, hφ3]; rfl⟩
    · exact ⟨5, by rw [hθ1, hφ4]; rfl⟩
  · intro p hp
    rw [mem_commonZeroSet_iff]
    exact ⟨mem_commonRootGrid_iff.mp (exampleVcSet_subset_commonRootGrid hp),
      fun c hc ↦ (mem_exampleCode2D_iff c).mp hc p hp⟩

/-- `exampleVcHat` is an essential common zero (ECZ) set of `exampleCode2D` over $\mathbb{F}_3$. -/
theorem isEssentialCommonZeroSet_exampleCode2D :
    IsEssentialCommonZeroSet 3 (2 : ZMod 3) (2 : ZMod 3) exampleCode2D exampleVcHat := by
  have hβ81 : β81 ^ 81 = β81 := by
    calc β81 ^ 81 = β81 ^ 80 * β81 := by ring
      _ = (α81 ^ 80) ^ 8 * β81 := by rw [β81_def]; ring
      _ = β81 := by rw [α81_pow_80, one_pow, one_mul]
  have hγ_orb : ∀ i : ℕ, γ81 ^ (3 ^ i) = γ81 ^ (3 ^ (i % 4)) := by
    intro i
    have h4 : γ81 ^ (3 ^ 4) = γ81 := by
      calc γ81 ^ (3 ^ 4) = γ81 ^ 81 := by norm_num
        _ = (α81 ^ 80) ^ 10 * γ81 := by rw [γ81_def]; ring
        _ = γ81 := by rw [α81_pow_80, one_pow, one_mul]
    induction i using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < 4
      · rw [Nat.mod_eq_of_lt hlt]
      · have hge : 4 ≤ n := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
        have hstep : γ81 ^ (3 ^ (k + 4)) = γ81 ^ (3 ^ k) := by
          calc γ81 ^ (3 ^ (k + 4)) = (γ81 ^ (3 ^ 4)) ^ (3 ^ k) := by
                rw [pow_add, mul_comm (3 ^ k), pow_mul]
            _ = γ81 ^ (3 ^ k) := by rw [h4]
        rw [hstep, Nat.add_mod_right]
        exact ih k (by omega)
  have hβ_orb : ∀ i : ℕ, β81 ^ (3 ^ i) = β81 ^ (3 ^ (i % 4)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < 4
      · rw [Nat.mod_eq_of_lt hlt]
      · have hge : 4 ≤ n := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
        have hstep : β81 ^ (3 ^ (k + 4)) = β81 ^ (3 ^ k) := by
          calc β81 ^ (3 ^ (k + 4)) = (β81 ^ 81) ^ (3 ^ k) := by
                rw [show 3 ^ (k + 4) = 81 * 3 ^ k by ring, pow_mul]
            _ = β81 ^ (3 ^ k) := by rw [hβ81]
        rw [hstep, Nat.add_mod_right]
        exact ih k (by omega)
  have hβ3_orb : ∀ i : ℕ, (β81 ^ 3) ^ (3 ^ i) = (β81 ^ 3) ^ (3 ^ (i % 4)) := by
    intro i
    rw [← pow_mul, mul_comm 3, pow_mul, hβ_orb, ← pow_mul, mul_comm _ 3, pow_mul]
  have hpow_orbit : ∀ i : ℕ,
      (γ81 ^ (3 ^ i), β81 ^ (3 ^ i)) =
        exampleVcList ⟨i % 4, by omega⟩ := by
    intro i
    rw [hγ_orb i, hβ_orb i]
    have hlt : i % 4 < 4 := Nat.mod_lt i (by decide)
    have htable := exampleVcList_eq_table
    rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with
      h | h | h | h <;> simp only [h]
    · simp [htable.1]
    · simp [htable.2.1]
    · rw [show (⟨2, by omega⟩ : Fin 8) = 2 from rfl, htable.2.2.1, Prod.mk.injEq]
      refine ⟨γ81_pow_9, ?_⟩
      calc β81 ^ (3 ^ 2) = β81 ^ 5 * β81 ^ 4 := by ring
        _ = 2 * β81 ^ 4 := by rw [β81_pow_five, gf81_two_eq]
    · rw [show (⟨3, by omega⟩ : Fin 8) = 3 from rfl, htable.2.2.2.1, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · calc γ81 ^ (3 ^ 3) = (γ81 ^ 9) ^ 3 := by ring
          _ = γ81 ^ 3 := by rw [γ81_pow_9]
      · calc β81 ^ (3 ^ 3) = (β81 ^ 5) ^ 5 * β81 ^ 2 := by ring
          _ = 2 * β81 ^ 2 := by
            rw [β81_pow_five, ← map_pow, (by decide : (2 : ZMod 3) ^ 5 = 2), gf81_two_eq]
  have hpow_orbit2 : ∀ i : ℕ,
      (γ81 ^ (3 ^ i), (β81 ^ 3) ^ (3 ^ i)) =
        exampleVcList ⟨i % 4 + 4, by omega⟩ := by
    intro i
    rw [hγ_orb i, hβ3_orb i]
    have hlt : i % 4 < 4 := Nat.mod_lt i (by decide)
    have htable := exampleVcList_eq_table
    rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with
      h | h | h | h <;> simp only [h]
    · simp [htable.2.2.2.2.1]
    · rw [show (⟨1 + 4, by omega⟩ : Fin 8) = 5 from rfl, htable.2.2.2.2.2.1, Prod.mk.injEq]
      refine ⟨by norm_num, ?_⟩
      calc (β81 ^ 3) ^ (3 ^ 1) = β81 ^ 5 * β81 ^ 4 := by ring
        _ = 2 * β81 ^ 4 := by rw [β81_pow_five, gf81_two_eq]
    · rw [show (⟨2 + 4, by omega⟩ : Fin 8) = 6 from rfl, htable.2.2.2.2.2.2.1, Prod.mk.injEq]
      refine ⟨γ81_pow_9, ?_⟩
      calc (β81 ^ 3) ^ (3 ^ 2) = (β81 ^ 5) ^ 5 * β81 ^ 2 := by ring
        _ = 2 * β81 ^ 2 := by
          rw [β81_pow_five, ← map_pow, (by decide : (2 : ZMod 3) ^ 5 = 2), gf81_two_eq]
    · rw [show (⟨3 + 4, by omega⟩ : Fin 8) = 7 from rfl, htable.2.2.2.2.2.2.2, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · calc γ81 ^ (3 ^ 3) = (γ81 ^ 9) ^ 3 := by ring
          _ = γ81 ^ 3 := by rw [γ81_pow_9]
      · calc (β81 ^ 3) ^ (3 ^ 3) = β81 ^ 81 := by ring
          _ = β81 := hβ81
  rw [isEssentialCommonZeroSet_iff, commonZeroSet_exampleCode2D]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [exampleVcHat_def] at hp
    rcases hp with rfl | rfl <;>
      exact (mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨_, by first
        | exact exampleVcList_eq_table.1
        | exact exampleVcList_eq_table.2.2.2.2.1⟩
  · ext p
    simp only [Set.mem_iUnion, mem_conjugatePointOrbit_iff, exists_prop]
    constructor
    · rintro ⟨q, hq, i, rfl⟩
      rw [exampleVcHat_def] at hq
      rcases hq with rfl | rfl
      · rw [hpow_orbit i]
        exact (mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨_, rfl⟩
      · rw [hpow_orbit2 i]
        exact (mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨_, rfl⟩
    · intro hp
      obtain ⟨k, rfl⟩ := (mem_exampleVcSet_iff_exists_fin8 p).mp hp
      have hmem1 : (γ81, β81) ∈ exampleVcHat := by rw [exampleVcHat_def]; exact Or.inl rfl
      have hmem2 : (γ81, β81 ^ 3) ∈ exampleVcHat := by rw [exampleVcHat_def]; exact Or.inr rfl
      fin_cases k
      · exact ⟨(γ81, β81), hmem1, 0, (hpow_orbit 0).symm⟩
      · exact ⟨(γ81, β81), hmem1, 1, (hpow_orbit 1).symm⟩
      · exact ⟨(γ81, β81), hmem1, 2, (hpow_orbit 2).symm⟩
      · exact ⟨(γ81, β81), hmem1, 3, (hpow_orbit 3).symm⟩
      · exact ⟨(γ81, β81 ^ 3), hmem2, 0, (hpow_orbit2 0).symm⟩
      · exact ⟨(γ81, β81 ^ 3), hmem2, 1, (hpow_orbit2 1).symm⟩
      · exact ⟨(γ81, β81 ^ 3), hmem2, 2, (hpow_orbit2 2).symm⟩
      · exact ⟨(γ81, β81 ^ 3), hmem2, 3, (hpow_orbit2 3).symm⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro r hr₁ hr₂
    rw [mem_conjugatePointOrbit_iff] at hr₁ hr₂
    rcases hr₁ with ⟨i, rfl⟩
    rcases hr₂ with ⟨j, hj⟩
    rw [exampleVcHat_def] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
    · exact hne rfl
    · rw [hpow_orbit i, hpow_orbit2 j] at hj
      have hinj := exampleVcList_injective hj
      have h1 : i % 4 < 4 := Nat.mod_lt i (by decide)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by decide)
      have hval := congrArg Fin.val hinj
      dsimp at hval
      omega
    · rw [hpow_orbit2 i, hpow_orbit j] at hj
      have hinj := exampleVcList_injective hj
      have h1 : i % 4 < 4 := Nat.mod_lt i (by decide)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by decide)
      have hval := congrArg Fin.val hinj
      dsimp at hval
      omega
    · exact hne rfl
  · intro p₁ hp₁ p₂ hp₂ hconj
    rw [exampleVcHat_def] at hp₁ hp₂
    rw [isQConjugate_iff] at hconj
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> exact hconj.1 rfl

/-- Explicit minimal-polynomial identities for $\gamma, \beta, \beta^3$ over $\mathbb{F}_3$ and
$\mathbb{F}_9 = \mathbb{F}_3(\gamma)$ in Example 3. -/
theorem example3_minimal_polynomial_identities :
    (X - C γ81) * (X - C (γ81 ^ 3)) = X ^ 2 + X + 2 ∧
    γ81 ^ 2 + γ81 + 2 = 0 ∧
    γ81 ^ 2 + 2 * γ81 + 2 ≠ 0 ∧
    β81 ^ 9 = 2 * β81 ^ 4 ∧
    β81 ^ 27 = 2 * β81 ^ 2 ∧
    (X - C β81) * (X - C (β81 ^ 9)) = X ^ 2 + C γ81 * X + 1 ∧
    (X - C (β81 ^ 3)) * (X - C (β81 ^ 27)) = X ^ 2 + C (γ81 ^ 3) * X + 1 ∧
    (X ^ 2 + C γ81 * X + 1) * (X ^ 2 + C (γ81 ^ 3) * X + 1) =
      X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 1 := by
  have hγ_sum : γ81 + γ81 ^ 3 = 2 := by
    have hdec : vecAdd (vecPow m81 10) (vecPow m81 30) = vecConst 2 := by decide
    rw [γ81_def, ← pow_mul, ← vecEval_vecPow α81_pow_four_vecEval 10,
      ← vecEval_vecPow α81_pow_four_vecEval 30, ← vecEval_vecAdd, hdec, vecEval_vecConst,
      gf81_two_eq]
  have hγ4 : γ81 ^ 4 = 2 :=
    γ81_pow_four.trans gf81_two_eq.symm
  have hγ2 : γ81 ^ 2 + γ81 + 2 = 0 := by
    have hdec : vecAdd (vecAdd (vecPow m81 20) (vecPow m81 10)) (vecConst 2) = vecZero := by
      decide
    rw [γ81_def, ← pow_mul, ← vecEval_vecPow α81_pow_four_vecEval 20,
      ← vecEval_vecPow α81_pow_four_vecEval 10, gf81_two_eq, ← vecEval_vecConst α81 2,
      ← vecEval_vecAdd, ← vecEval_vecAdd, hdec, vecEval_vecZero]
  have hγ2_ne : γ81 ^ 2 + 2 * γ81 + 2 ≠ 0 := by
    intro h
    rw [γ81_def, ← pow_mul, ← vecEval_vecPow α81_pow_four_vecEval 20,
      ← vecEval_vecPow α81_pow_four_vecEval 10, gf81_two_eq, ← vecEval_vecSmul,
      ← vecEval_vecConst α81 2, ← vecEval_vecAdd, ← vecEval_vecAdd, ← vecEval_vecZero α81] at h
    exact absurd (vecEval_α81_inj h) (by decide)
  have hβ9 : β81 ^ 9 = 2 * β81 ^ 4 := by
    calc β81 ^ 9 = β81 ^ 5 * β81 ^ 4 := by ring
      _ = 2 * β81 ^ 4 := by rw [β81_pow_five, gf81_two_eq]
  have hβ27 : β81 ^ 27 = 2 * β81 ^ 2 := by
    calc β81 ^ 27 = (β81 ^ 5) ^ 5 * β81 ^ 2 := by ring
      _ = 2 * β81 ^ 2 := by
        rw [β81_pow_five, ← map_pow, (by decide : (2 : ZMod 3) ^ 5 = 2), gf81_two_eq]
  have hβ_sum : β81 + β81 ^ 9 = -γ81 := by
    have hdec : vecAdd (vecPow m81 8) (vecSmul 2 (vecPow m81 32)) =
        vecSmul 2 (vecPow m81 10) := by
      decide
    have h9eq : β81 ^ 9 = algebraMap (ZMod 3) GF81 2 * α81 ^ 32 := by
      rw [hβ9, gf81_two_eq, β81_def, ← pow_mul]
    have h2 : (-γ81 : GF81) = algebraMap (ZMod 3) GF81 2 * γ81 := by
      have h3 := gf81_char3 γ81
      rw [← gf81_two_eq]
      calc -γ81 = 3 * γ81 - γ81 := by rw [h3, zero_sub]
        _ = 2 * γ81 := by ring
    rw [h9eq, β81_def, ← vecEval_vecPow α81_pow_four_vecEval 8,
      ← vecEval_vecPow α81_pow_four_vecEval 32, ← vecEval_vecSmul, ← vecEval_vecAdd, hdec,
      vecEval_vecSmul, vecEval_vecPow α81_pow_four_vecEval, ← γ81_def, h2]
  have hβ_prod : β81 * β81 ^ 9 = 1 := by
    calc β81 * β81 ^ 9 = (β81 ^ 5) ^ 2 := by ring
      _ = algebraMap (ZMod 3) GF81 (2 ^ 2) := by rw [β81_pow_five, map_pow]
      _ = 1 := by rw [(by decide : (2 : ZMod 3) ^ 2 = 1), map_one]
  have hβ3_sum : β81 ^ 3 + β81 ^ 27 = -(γ81 ^ 3) := by
    have hdec : vecAdd (vecPow m81 24) (vecSmul 2 (vecPow m81 16)) =
        vecSmul 2 (vecPow m81 30) := by
      decide
    have h27eq : β81 ^ 27 = algebraMap (ZMod 3) GF81 2 * α81 ^ 16 := by
      rw [hβ27, gf81_two_eq, β81_def, ← pow_mul]
    have h2 : (-(γ81 ^ 3) : GF81) = algebraMap (ZMod 3) GF81 2 * γ81 ^ 3 := by
      have h3 := gf81_char3 (γ81 ^ 3)
      rw [← gf81_two_eq]
      calc -(γ81 ^ 3) = 3 * γ81 ^ 3 - γ81 ^ 3 := by rw [h3, zero_sub]
        _ = 2 * γ81 ^ 3 := by ring
    rw [h27eq, β81_def, ← pow_mul, ← vecEval_vecPow α81_pow_four_vecEval 24,
      ← vecEval_vecPow α81_pow_four_vecEval 16, ← vecEval_vecSmul, ← vecEval_vecAdd, hdec,
      vecEval_vecSmul, vecEval_vecPow α81_pow_four_vecEval, h2, γ81_def, ← pow_mul]
  have hβ3_prod : β81 ^ 3 * β81 ^ 27 = 1 := by
    calc β81 ^ 3 * β81 ^ 27 = (β81 ^ 5) ^ 6 := by ring
      _ = algebraMap (ZMod 3) GF81 (2 ^ 6) := by rw [β81_pow_five, map_pow]
      _ = 1 := by rw [(by decide : (2 : ZMod 3) ^ 6 = 1), map_one]
  refine ⟨?_, hγ2, hγ2_ne, hβ9, hβ27, ?_, ?_, ?_⟩
  · have h1 : (2 : GF81) = -1 := by
      have h3 : (3 : GF81) = 0 := by simpa using gf81_char3 1
      calc (2 : GF81) = 3 - 1 := by norm_num
        _ = -1 := by rw [h3, zero_sub]
    have hγprod : γ81 * γ81 ^ 3 = 2 := by
      calc γ81 * γ81 ^ 3 = γ81 ^ 4 := by ring
        _ = 2 := hγ4
    calc (X - C γ81) * (X - C (γ81 ^ 3))
        = X ^ 2 - C (γ81 + γ81 ^ 3) * X + C (γ81 * γ81 ^ 3) := by
          simp only [map_add, map_mul]
          ring
      _ = X ^ 2 - C (2 : GF81) * X + C (2 : GF81) := by rw [hγ_sum, hγprod]
      _ = X ^ 2 + X + 2 := by
        have hsub : (X ^ 2 - C (2 : GF81) * X + C (2 : GF81) : GF81[X]) =
            X ^ 2 + C (-2 : GF81) * X + C (2 : GF81) := by
          rw [map_neg]
          ring
        have hm2 : (-2 : GF81) = 1 := by
          have h3 : (3 : GF81) = 0 := by simpa using gf81_char3 1
          calc (-2 : GF81) = 3 - 2 := by rw [h3, zero_sub]
            _ = 1 := by norm_num
        rw [hsub, hm2, map_one, one_mul, map_ofNat]
  · calc (X - C β81) * (X - C (β81 ^ 9))
        = X ^ 2 - C (β81 + β81 ^ 9) * X + C (β81 * β81 ^ 9) := by
          simp only [map_add, map_mul]
          ring
      _ = X ^ 2 - C (-γ81) * X + C 1 := by rw [hβ_sum, hβ_prod]
      _ = X ^ 2 + C γ81 * X + 1 := by simp [map_neg]
  · calc (X - C (β81 ^ 3)) * (X - C (β81 ^ 27))
        = X ^ 2 - C (β81 ^ 3 + β81 ^ 27) * X + C (β81 ^ 3 * β81 ^ 27) := by
          simp only [map_add, map_mul]
          ring
      _ = X ^ 2 - C (-(γ81 ^ 3)) * X + C 1 := by rw [hβ3_sum, hβ3_prod]
      _ = X ^ 2 + C (γ81 ^ 3) * X + 1 := by simp [map_neg]
  · have h2p4 : (2 : GF81) + γ81 * γ81 ^ 3 = 1 := by
      have h3 : (3 : GF81) = 0 := by simpa using gf81_char3 1
      have hγprod : γ81 * γ81 ^ 3 = 2 := by
        calc γ81 * γ81 ^ 3 = γ81 ^ 4 := by ring
          _ = 2 := hγ4
      rw [hγprod]
      calc (2 : GF81) + 2 = 3 + 1 := by norm_num
        _ = 1 := by rw [h3, zero_add]
    calc (X ^ 2 + C γ81 * X + 1) * (X ^ 2 + C (γ81 ^ 3) * X + 1)
        = X ^ 4 + C (γ81 + γ81 ^ 3) * X ^ 3 + C (2 + γ81 * γ81 ^ 3) * X ^ 2 +
            C (γ81 + γ81 ^ 3) * X + 1 := by
          simp only [map_add, map_mul, map_ofNat]
          ring
      _ = X ^ 4 + C (2 : GF81) * X ^ 3 + C 1 * X ^ 2 + C (2 : GF81) * X + 1 := by
          rw [hγ_sum, h2p4]
      _ = X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 1 := by
          simp only [map_one, map_ofNat, one_mul]

/-- The $4 \times 5 \times 8$ check tensor $\mathbf{H}$ of `exampleCode2D`. -/
def example3CheckTensor : Fin 4 → Fin 5 → Fin 8 → ZMod 3
  | 0, 0 => ![1, 0, 0, 0, 1, 0, 0, 0]
  | 0, 1 => ![1, 1, 1, 0, 1, 0, 1, 0]
  | 0, 2 => ![2, 1, 0, 2, 2, 2, 2, 0]
  | 0, 3 => ![1, 0, 1, 0, 1, 0, 1, 2]
  | 0, 4 => ![2, 0, 2, 1, 2, 1, 0, 2]
  | 1, 0 => ![1, 2, 1, 1, 1, 2, 1, 1]
  | 1, 1 => ![0, 2, 0, 1, 2, 2, 1, 0]
  | 1, 2 => ![1, 2, 1, 0, 0, 1, 0, 2]
  | 1, 3 => ![2, 2, 1, 0, 0, 0, 1, 0]
  | 1, 4 => ![0, 0, 2, 0, 1, 2, 1, 0]
  | 2, 0 => ![0, 1, 2, 2, 0, 1, 2, 2]
  | 2, 1 => ![1, 2, 1, 2, 2, 1, 0, 0]
  | 2, 2 => ![1, 2, 2, 2, 2, 1, 2, 1]
  | 2, 3 => ![2, 1, 0, 0, 1, 0, 0, 2]
  | 2, 4 => ![2, 0, 0, 1, 1, 2, 2, 2]
  | 3, 0 => ![1, 1, 2, 2, 1, 1, 2, 2]
  | 3, 1 => ![2, 0, 2, 2, 0, 1, 1, 0]
  | 3, 2 => ![0, 0, 2, 1, 1, 0, 1, 1]
  | 3, 3 => ![0, 1, 1, 0, 2, 0, 1, 1]
  | 3, 4 => ![1, 0, 2, 2, 0, 0, 2, 1]

theorem example3CheckTensor_def :
    (example3CheckTensor 0 0 = ![1, 0, 0, 0, 1, 0, 0, 0]) ∧
    (example3CheckTensor 1 3 = ![2, 2, 1, 0, 0, 0, 1, 0]) ∧
    (example3CheckTensor 3 4 = ![1, 0, 2, 2, 0, 0, 2, 1]) := by
  exact ⟨rfl, rfl, rfl⟩

private lemma add_pow_three_gf81 (x y : GF81) : (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  have h3x := gf81_char3 (x ^ 2 * y)
  have h3y := gf81_char3 (x * y ^ 2)
  calc (x + y) ^ 3 = x ^ 3 + y ^ 3 + 3 * (x ^ 2 * y) + 3 * (x * y ^ 2) := by ring
    _ = x ^ 3 + y ^ 3 := by rw [h3x, h3y, add_zero, add_zero]

private lemma sum_pow_three_gf81 {ι : Type*} (s : Finset ι) (f : ι → GF81) :
    (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, f i ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_three_gf81, ih, Finset.sum_insert ha]

private lemma evalArray_pow_three_gf81 (c : Matrix (Fin 4) (Fin 5) (ZMod 3)) (a b : GF81) :
    evalArray c (a ^ 3) (b ^ 3) = (evalArray c a b) ^ 3 := by
  rw [evalArray_def, evalArray_def, sum_pow_three_gf81]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_pow_three_gf81]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc3 : (algebraMap (ZMod 3) GF81 (c i j)) ^ 3 = algebraMap (ZMod 3) GF81 (c i j) := by
    rw [← map_pow]
    congr 1
    have hc : ∀ u : ZMod 3, u ^ 3 = u := by decide
    exact hc (c i j)
  rw [mul_pow, mul_pow, hc3, pow_right_comm a, pow_right_comm b]

/-- Verification of the check tensor $\mathbf{H}$: each `example3CheckTensor k l` gives the
$\mathbb{F}_3$-basis coordinates of $(\gamma^k \beta^l, \gamma^k (\beta^3)^l)$, and
`c ∈ exampleCode2D` iff every tensor slice inner product vanishes. -/
theorem example3_checkTensor :
    (∀ (k : Fin 4) (l : Fin 5),
      (∑ r : Fin 4, algebraMap (ZMod 3) GF81 (example3CheckTensor k l ⟨r.1, by omega⟩) *
          α81 ^ (r : ℕ)) = γ81 ^ (k : ℕ) * β81 ^ (l : ℕ) ∧
      (∑ r : Fin 4, algebraMap (ZMod 3) GF81 (example3CheckTensor k l ⟨r.1 + 4, by omega⟩) *
          α81 ^ (r : ℕ)) = γ81 ^ (k : ℕ) * (β81 ^ 3) ^ (l : ℕ)) ∧
    (∀ c : Matrix (Fin 4) (Fin 5) (ZMod 3),
      c ∈ exampleCode2D ↔
        ∀ r : Fin 8, arrayInnerProd c (Matrix.of fun k l ↦ example3CheckTensor k l r) = 0) := by
  have h1 : ∀ (k : Fin 4) (l : Fin 5) (r : Fin 4),
      example3CheckTensor k l ⟨r.1, by omega⟩ = vecPow m81 ((10 * k.1 + 8 * l.1) % 80) r := by
    decide
  have h2 : ∀ (k : Fin 4) (l : Fin 5) (r : Fin 4),
      example3CheckTensor k l ⟨r.1 + 4, by omega⟩ =
        vecPow m81 ((10 * k.1 + 24 * l.1) % 80) r := by
    decide
  have hpart1 : ∀ (k : Fin 4) (l : Fin 5),
      (∑ r : Fin 4, algebraMap (ZMod 3) GF81 (example3CheckTensor k l ⟨r.1, by omega⟩) *
          α81 ^ (r : ℕ)) = γ81 ^ (k : ℕ) * β81 ^ (l : ℕ) := by
    intro k l
    have hcongr : ∀ r : Fin 4,
        algebraMap (ZMod 3) GF81 (example3CheckTensor k l ⟨r.1, by omega⟩) * α81 ^ (r : ℕ) =
          algebraMap (ZMod 3) GF81 (vecPow m81 ((10 * k.1 + 8 * l.1) % 80) r) *
            α81 ^ (r : ℕ) := by
      intro r
      rw [h1 k l r]
    have hsum : (∑ r : Fin 4,
          algebraMap (ZMod 3) GF81 (example3CheckTensor k l ⟨r.1, by omega⟩) *
            α81 ^ (r : ℕ)) =
        vecEval α81 (vecPow m81 ((10 * k.1 + 8 * l.1) % 80)) := by
      rw [Finset.sum_congr rfl fun r _ ↦ hcongr r, Fin.sum_univ_four]
      simp only [vecEval_def, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
      rfl
    rw [hsum, vecEval_vecPow_mod α81_pow_four_vecEval α81_pow_80, pow_add, pow_mul, pow_mul,
      γ81_def, β81_def]
  have hpart2 : ∀ (k : Fin 4) (l : Fin 5),
      (∑ r : Fin 4, algebraMap (ZMod 3) GF81 (example3CheckTensor k l ⟨r.1 + 4, by omega⟩) *
          α81 ^ (r : ℕ)) = γ81 ^ (k : ℕ) * (β81 ^ 3) ^ (l : ℕ) := by
    intro k l
    have hcongr : ∀ r : Fin 4,
        algebraMap (ZMod 3) GF81 (example3CheckTensor k l ⟨r.1 + 4, by omega⟩) *
            α81 ^ (r : ℕ) =
          algebraMap (ZMod 3) GF81 (vecPow m81 ((10 * k.1 + 24 * l.1) % 80) r) *
            α81 ^ (r : ℕ) := by
      intro r
      rw [h2 k l r]
    have hsum : (∑ r : Fin 4,
          algebraMap (ZMod 3) GF81 (example3CheckTensor k l ⟨r.1 + 4, by omega⟩) *
            α81 ^ (r : ℕ)) =
        vecEval α81 (vecPow m81 ((10 * k.1 + 24 * l.1) % 80)) := by
      rw [Finset.sum_congr rfl fun r _ ↦ hcongr r, Fin.sum_univ_four]
      simp only [vecEval_def, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
      rfl
    rw [hsum, vecEval_vecPow_mod α81_pow_four_vecEval α81_pow_80, pow_add, pow_mul, pow_mul,
      γ81_def, β81_def, ← pow_mul]
    ring
  refine ⟨fun k l ↦ ⟨hpart1 k l, hpart2 k l⟩, fun c ↦ ?_⟩
  have heval1 : evalArray c γ81 β81 =
      vecEval α81 (fun r : Fin 4 ↦
        arrayInnerProd c (Matrix.of fun k l ↦ example3CheckTensor k l ⟨r.1, by omega⟩)) := by
    have h1' : ∀ (k : Fin 4) (l : Fin 5),
        algebraMap (ZMod 3) GF81 (c k l) * γ81 ^ (k : ℕ) * β81 ^ (l : ℕ) =
          ∑ r : Fin 4,
            algebraMap (ZMod 3) GF81 (c k l * example3CheckTensor k l ⟨r.1, by omega⟩) *
              α81 ^ (r : ℕ) := by
      intro k l
      rw [mul_assoc, ← hpart1 k l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul]
      ring
    rw [evalArray_def]
    simp_rw [h1']
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    simp only [vecEval_def, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
      pow_one, mul_one, arrayInnerProd_apply, Matrix.of_apply]
    rfl
  have heval2 : evalArray c γ81 (β81 ^ 3) =
      vecEval α81 (fun r : Fin 4 ↦
        arrayInnerProd c (Matrix.of fun k l ↦ example3CheckTensor k l ⟨r.1 + 4, by omega⟩)) := by
    have h2' : ∀ (k : Fin 4) (l : Fin 5),
        algebraMap (ZMod 3) GF81 (c k l) * γ81 ^ (k : ℕ) * (β81 ^ 3) ^ (l : ℕ) =
          ∑ r : Fin 4,
            algebraMap (ZMod 3) GF81 (c k l * example3CheckTensor k l ⟨r.1 + 4, by omega⟩) *
              α81 ^ (r : ℕ) := by
      intro k l
      rw [mul_assoc, ← hpart2 k l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul]
      ring
    rw [evalArray_def]
    simp_rw [h2']
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    simp only [vecEval_def, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
      pow_one, mul_one, arrayInnerProd_apply, Matrix.of_apply]
    rfl
  constructor
  · intro hc r
    have he1 : evalArray c γ81 β81 = 0 :=
      (mem_exampleCode2D_iff c).mp hc (γ81, β81)
        ((mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨0, exampleVcList_eq_table.1⟩)
    have he2 : evalArray c γ81 (β81 ^ 3) = 0 :=
      (mem_exampleCode2D_iff c).mp hc (γ81, β81 ^ 3)
        ((mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨4, exampleVcList_eq_table.2.2.2.2.1⟩)
    rw [heval1, ← vecEval_vecZero α81] at he1
    rw [heval2, ← vecEval_vecZero α81] at he2
    have h1' := congrFun (vecEval_α81_inj he1)
    have h2' := congrFun (vecEval_α81_inj he2)
    by_cases hr : r.1 < 4
    · exact h1' ⟨r.1, hr⟩
    · have hge : 4 ≤ r.1 := by omega
      have hlt : r.1 - 4 < 4 := by omega
      have hsub : (⟨(r.1 - 4) + 4, by omega⟩ : Fin 8) = r := Fin.ext (by dsimp; omega)
      have hres :
          arrayInnerProd c
            (Matrix.of fun k l ↦ example3CheckTensor k l ⟨(r.1 - 4) + 4, by omega⟩) = 0 :=
        h2' ⟨r.1 - 4, hlt⟩
      simpa [hsub] using hres
  · intro hr
    have he1 : evalArray c γ81 β81 = 0 := by
      rw [heval1]
      have hz : (fun r : Fin 4 ↦
          arrayInnerProd c (Matrix.of fun k l ↦ example3CheckTensor k l ⟨r.1, by omega⟩)) =
          vecZero := by
        ext r; exact hr ⟨r.1, by omega⟩
      rw [hz, vecEval_vecZero]
    have he2 : evalArray c γ81 (β81 ^ 3) = 0 := by
      rw [heval2]
      have hz : (fun r : Fin 4 ↦
          arrayInnerProd c (Matrix.of fun k l ↦ example3CheckTensor k l ⟨r.1 + 4, by omega⟩)) =
          vecZero := by
        ext r; exact hr ⟨r.1 + 4, by omega⟩
      rw [hz, vecEval_vecZero]
    rw [mem_exampleCode2D_iff]
    intro p hp
    have hstep1 : ∀ a b : GF81, evalArray c a b = 0 → evalArray c (a ^ 3) (b ^ 3) = 0 := by
      intro a b h
      rw [evalArray_pow_three_gf81, h, zero_pow (by decide)]
    have hp1 := hstep1 _ _ he1
    have hp2 := hstep1 _ _ hp1
    have hp3 := hstep1 _ _ hp2
    have hq1 := hstep1 _ _ he2
    have hq2 := hstep1 _ _ hq1
    have hq3 := hstep1 _ _ hq2
    have hpow2 : (γ81 ^ 3) ^ 3 = γ81 := by rw [← pow_mul]; exact γ81_pow_9
    have hpow3 : ((γ81 ^ 3) ^ 3) ^ 3 = γ81 ^ 3 := by rw [hpow2]
    have hb2 : (β81 ^ 3) ^ 3 = 2 * β81 ^ 4 := by
      calc (β81 ^ 3) ^ 3 = β81 ^ 9 := by ring
        _ = β81 ^ 5 * β81 ^ 4 := by ring
        _ = 2 * β81 ^ 4 := by rw [β81_pow_five, gf81_two_eq]
    have hb3 : (2 * β81 ^ 4) ^ 3 = 2 * β81 ^ 2 := by
      calc (2 * β81 ^ 4) ^ 3 = 2 ^ 3 * (β81 ^ 5) ^ 2 * β81 ^ 2 := by ring
        _ = algebraMap (ZMod 3) GF81 (2 ^ 3 * 2 ^ 2) * β81 ^ 2 := by
            rw [β81_pow_five, map_mul, map_pow, map_pow, gf81_two_eq]
        _ = 2 * β81 ^ 2 := by
            rw [(by decide : (2 : ZMod 3) ^ 3 * 2 ^ 2 = 2), gf81_two_eq]
    have hb4 : (2 * β81 ^ 2) ^ 3 = β81 := by
      calc (2 * β81 ^ 2) ^ 3 = 2 ^ 3 * β81 ^ 5 * β81 := by ring
        _ = algebraMap (ZMod 3) GF81 (2 ^ 3 * 2) * β81 := by
            rw [β81_pow_five, map_mul, map_pow, gf81_two_eq]
        _ = β81 := by
            rw [(by decide : (2 : ZMod 3) ^ 3 * 2 = 1), map_one, one_mul]
    rw [exampleVcSet_def] at hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he1
    · exact hp1
    · rw [← hpow2, ← hb2]; exact hp2
    · rw [← hpow3, ← hb3]
      calc evalArray c (((γ81 ^ 3) ^ 3) ^ 3) ((2 * β81 ^ 4) ^ 3)
          = evalArray c (((γ81 ^ 3) ^ 3) ^ 3) (((β81 ^ 3) ^ 3) ^ 3) := by rw [hb2]
        _ = 0 := hp3
    · exact he2
    · rw [← hb2]; exact hq1
    · rw [← hpow2, ← hb3]
      calc evalArray c ((γ81 ^ 3) ^ 3) ((2 * β81 ^ 4) ^ 3)
          = evalArray c ((γ81 ^ 3) ^ 3) (((β81 ^ 3) ^ 3) ^ 3) := by rw [hb2]
        _ = 0 := hq2
    · have hb4' : (((β81 ^ 3) ^ 3) ^ 3) ^ 3 = β81 := by
        rw [hb2, hb3, hb4]
      rw [← hpow3, ← hb4']
      exact hq3

private def example3ParityInv : Fin 8 → Fin 8 → ZMod 3
  | 0 => ![1, 0, 1, 2, 1, 0, 2, 1]
  | 1 => ![2, 2, 1, 2, 1, 0, 2, 2]
  | 2 => ![1, 1, 2, 2, 0, 2, 1, 0]
  | 3 => ![1, 1, 0, 2, 0, 1, 1, 2]
  | 4 => ![0, 0, 2, 1, 2, 0, 1, 2]
  | 5 => ![1, 0, 0, 1, 2, 1, 1, 2]
  | 6 => ![2, 1, 0, 2, 2, 1, 0, 1]
  | 7 => ![1, 2, 2, 0, 2, 0, 1, 1]

/-- The $8 \times 8$ submatrix of `example3CheckTensor` on the $8$ parity-check positions
$\Pi = \{0, 1\} \times \{0, 1, 2, 3\}$ is invertible over $\mathbb{F}_3$ (its determinant is a
unit), so these $8$ parity-check vectors are linearly independent over $\mathbb{F}_3$ and every
assignment to the remaining $12$ message positions extends uniquely to a codeword in
`exampleCode2D`. -/
theorem example3_parityPositions_invertible :
    let P : Matrix (Fin 8) (Fin 8) (ZMod 3) :=
      Matrix.of fun i r ↦ example3CheckTensor ⟨i.1 / 4, by omega⟩ ⟨i.1 % 4, by omega⟩ r
    IsUnit P.det ∧
      LinearIndependent (ZMod 3)
        (fun p : Fin 2 × Fin 4 ↦ example3CheckTensor ⟨p.1.1, by omega⟩ ⟨p.2.1, by omega⟩) ∧
      ∀ m : Matrix (Fin 4) (Fin 5) (ZMod 3),
        ∃! c : Matrix (Fin 4) (Fin 5) (ZMod 3),
          c ∈ exampleCode2D ∧
            ∀ (i : Fin 4) (j : Fin 5), ¬ (i.1 < 2 ∧ j.1 < 4) → c i j = m i j := by
  intro P
  let B : Matrix (Fin 8) (Fin 8) (ZMod 3) := Matrix.of example3ParityInv
  have hBP : B * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eight]
    revert i j
    decide
  have hPB : P * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eight]
    revert i j
    decide
  refine ⟨isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_left_inverse hBP), ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg p
    let v : Fin 8 → ZMod 3 := fun k ↦ g (⟨k.1 / 4, by omega⟩, ⟨k.1 % 4, by omega⟩)
    let e : Fin 8 ≃ Fin 2 × Fin 4 :=
      { toFun := fun k ↦ (⟨k.1 / 4, by omega⟩, ⟨k.1 % 4, by omega⟩)
        invFun := fun q ↦ ⟨4 * q.1.1 + q.2.1, by omega⟩
        left_inv := fun k ↦ Fin.ext (by dsimp; omega)
        right_inv := fun q ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
    have hvP : Matrix.vecMul v P = 0 := by
      ext r
      have hr := congrFun hg r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have heq : (∑ k : Fin 8, v k * P k r) =
          ∑ q : Fin 2 × Fin 4, g q * example3CheckTensor ⟨q.1.1, by omega⟩ ⟨q.2.1, by omega⟩ r :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      rw [heq]
      exact hr
    have hv0 : v = 0 := by
      calc v = Matrix.vecMul v 1 := (Matrix.vecMul_one v).symm
        _ = Matrix.vecMul v (P * B) := by rw [hPB]
        _ = Matrix.vecMul (Matrix.vecMul v P) B := (Matrix.vecMul_vecMul v P B).symm
        _ = 0 := by rw [hvP, Matrix.zero_vecMul]
    have hp := congrFun hv0 ⟨4 * p.1.1 + p.2.1, by omega⟩
    have h1 : (⟨(4 * p.1.1 + p.2.1) / 4, by omega⟩ : Fin 2) = p.1 := Fin.ext (by dsimp; omega)
    have h2 : (⟨(4 * p.1.1 + p.2.1) % 4, by omega⟩ : Fin 4) = p.2 := Fin.ext (by dsimp; omega)
    dsimp only [v] at hp
    rw [h1, h2] at hp
    exact hp
  · intro m
    let s : Fin 8 → ZMod 3 := fun r ↦
      ∑ i : Fin 4, ∑ j : Fin 5,
        if i.1 < 2 ∧ j.1 < 4 then 0 else m i j * example3CheckTensor i j r
    let x : Fin 8 → ZMod 3 := Matrix.vecMul (-s) B
    have hsplit : ∀ (c : Matrix (Fin 4) (Fin 5) (ZMod 3)) (r : Fin 8),
        (∀ (i : Fin 4) (j : Fin 5), ¬ (i.1 < 2 ∧ j.1 < 4) → c i j = m i j) →
        arrayInnerProd c (Matrix.of fun i j ↦ example3CheckTensor i j r) =
          Matrix.vecMul (fun k : Fin 8 ↦ c ⟨k.1 / 4, by omega⟩ ⟨k.1 % 4, by omega⟩) P r +
            s r := by
      intro c r hcm
      rw [arrayInnerProd_apply]
      have hite : ∀ (i : Fin 4) (j : Fin 5),
          c i j * (Matrix.of fun i j ↦ example3CheckTensor i j r) i j =
            (if i.1 < 2 ∧ j.1 < 4 then c i j * example3CheckTensor i j r else 0) +
            (if i.1 < 2 ∧ j.1 < 4 then 0 else m i j * example3CheckTensor i j r) := by
        intro i j
        simp only [Matrix.of_apply]
        split_ifs with h
        · rw [add_zero]
        · rw [zero_add, hcm i j h]
      simp_rw [hite, Finset.sum_add_distrib]
      congr 1
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_eight]
      simp only [Fin.sum_univ_five, P, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      ring
    let c₀ : Matrix (Fin 4) (Fin 5) (ZMod 3) := Matrix.of fun i j ↦
      if h : i.1 < 2 ∧ j.1 < 4 then x ⟨4 * i.1 + j.1, by omega⟩ else m i j
    have hc₀_m : ∀ (i : Fin 4) (j : Fin 5), ¬ (i.1 < 2 ∧ j.1 < 4) → c₀ i j = m i j := by
      intro i j h
      simp only [c₀, Matrix.of_apply]
      exact dite_eq_right_iff.mpr fun h' ↦ absurd h' h
    refine ⟨c₀, ⟨?_, hc₀_m⟩, ?_⟩
    · rw [example3_checkTensor.2 c₀]
      intro r
      rw [hsplit c₀ r hc₀_m]
      have hpar : (fun k : Fin 8 ↦ c₀ ⟨k.1 / 4, by omega⟩ ⟨k.1 % 4, by omega⟩) = x := by
        ext k
        simp only [c₀, Matrix.of_apply]
        split_ifs with h'
        · congr 1
          exact Fin.ext (by dsimp; omega)
        · omega
      rw [hpar, show Matrix.vecMul x P = -s by
        calc Matrix.vecMul x P = Matrix.vecMul (-s) (B * P) := Matrix.vecMul_vecMul (-s) B P
          _ = Matrix.vecMul (-s) 1 := by rw [hBP]
          _ = -s := Matrix.vecMul_one (-s)]
      simp
    · rintro c ⟨hc_mem, hc_m⟩
      let y : Fin 8 → ZMod 3 := fun k ↦ c ⟨k.1 / 4, by omega⟩ ⟨k.1 % 4, by omega⟩
      have hyP : Matrix.vecMul y P = -s := by
        ext r
        have hr := (example3_checkTensor.2 c).mp hc_mem r
        rw [hsplit c r hc_m] at hr
        exact eq_neg_of_add_eq_zero_left hr
      have hyx : y = x := by
        calc y = Matrix.vecMul y 1 := (Matrix.vecMul_one y).symm
          _ = Matrix.vecMul y (P * B) := by rw [hPB]
          _ = Matrix.vecMul (Matrix.vecMul y P) B := (Matrix.vecMul_vecMul y P B).symm
          _ = x := by rw [hyP]
      ext i j
      simp only [c₀, Matrix.of_apply]
      split_ifs with h
      · have h1 : (⟨(4 * i.1 + j.1) / 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
        have h2 : (⟨(4 * i.1 + j.1) % 4, by omega⟩ : Fin 5) = j := Fin.ext (by dsimp; omega)
        have hval := congrFun hyx ⟨4 * i.1 + j.1, by omega⟩
        dsimp only [y] at hval
        rw [h1, h2] at hval
        exact hval
      · exact hc_m i j h

/-- Figure 4.1 spectral nulls of `exampleCode2D`: the common spectral nulls are precisely the
$8$ coordinates $\{(0,0),(0,1),(0,3),(0,4),(1,0),(1,1),(1,3),(1,4)\}$. -/
theorem mem_codeSpectralNullSet_exampleCode2D (p : Fin 4 × Fin 5) :
    p ∈ codeSpectralNullSet γ81 β81 ζ1_81 ζ2_81 exampleCode2D ↔
      p ∈ ({(0, 0), (0, 1), (0, 3), (0, 4), (1, 0), (1, 1), (1, 3), (1, 4)} :
        Set (Fin 4 × Fin 5)) := by
  rcases p with ⟨θ, φ⟩
  rw [mem_codeSpectralNullSet_iff_mem_commonZeroSet (by simpa using γ81_pow_four)
    (by simpa using β81_pow_five) isPrimitiveRoot_ζ1_81.pow_eq_one
    isPrimitiveRoot_ζ2_81.pow_eq_one, commonZeroSet_exampleCode2D,
    mem_exampleVcSet_iff_exists_fin8]
  have hprod : (γ81 * ζ1_81 ^ (θ : ℕ), β81 * ζ2_81 ^ (φ : ℕ)) =
      (α81 ^ (10 + 20 * θ.1), α81 ^ (8 + 16 * φ.1)) := by
    rw [γ81_def, ζ1_81_def, β81_def, ζ2_81_def, pow_add, pow_mul, pow_add, pow_mul]
  rw [hprod]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff, Fin.ext_iff]
  constructor
  · rintro ⟨k, h1, h2⟩
    simp only [exampleVcList_apply, ← vecEval_vecPow_mod α81_pow_four_vecEval α81_pow_80] at h1 h2
    have h1' := vecEval_α81_inj h1
    have h2' := vecEval_α81_inj h2
    fin_cases θ <;> fin_cases φ <;> fin_cases k <;>
      first | exact (by decide) | exact absurd (And.intro h1' h2') (by decide)
  · intro hp
    rcases hp with ⟨hθ, hφ⟩ | ⟨hθ, hφ⟩ | ⟨hθ, hφ⟩ | ⟨hθ, hφ⟩ |
      ⟨hθ, hφ⟩ | ⟨hθ, hφ⟩ | ⟨hθ, hφ⟩ | ⟨hθ, hφ⟩ <;>
      (have hθ' := Fin.ext hθ; have hφ' := Fin.ext hφ; subst hθ'; subst hφ')
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨4, rfl, rfl⟩
    · exact ⟨6, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨7, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨5, rfl, rfl⟩

/-- The dimension of `exampleCode2D` over $\mathbb{F}_3$ is $12$. -/
theorem finrank_exampleCode2D : Module.finrank (ZMod 3) exampleCode2D = 12 := by
  have h4 : (4 : ZMod 3) ≠ 0 := by decide
  have h5 : (5 : ZMod 3) ≠ 0 := by decide
  have hγ : γ81 ^ 4 = algebraMap (ZMod 3) GF81 (twoUnitF3 : ZMod 3) := by
    rw [coe_twoUnitF3]
    exact γ81_pow_four
  have hβ : β81 ^ 5 = algebraMap (ZMod 3) GF81 (twoUnitF3 : ZMod 3) := by
    rw [coe_twoUnitF3]
    exact β81_pow_five
  rw [finrank_constacyclicCode2D hγ hβ isPrimitiveRoot_ζ1_81
    isPrimitiveRoot_ζ2_81 h4 h5 isConstacyclicCode2D_exampleCode2D,
    coe_twoUnitF3, commonZeroSet_exampleCode2D, card_exampleVcSet]

private lemma example3Weight3Codeword_ne_zero : example3Weight3Codeword ≠ 0 := by
  intro h
  have h00 := congrArg (fun m : Matrix (Fin 4) (Fin 5) (ZMod 3) ↦ m 0 0) h
  revert h00
  decide

private lemma exampleCode2D_ne_bot : exampleCode2D ≠ ⊥ := by
  intro hbot
  have hmem := example3Weight3Codeword_mem
  rw [hbot, Submodule.mem_bot] at hmem
  exact example3Weight3Codeword_ne_zero hmem

/-- The minimum Hamming distance of `exampleCode2D` is $d_{\min} = 3$. -/
theorem minDist2D_exampleCode2D : minDist2D exampleCode2D = 3 := by
  apply le_antisymm
  · rw [minDist2D_def]
    have hmem : matrixFlattenLinearEquiv (ZMod 3) 4 5 example3Weight3Codeword ∈
        twoDimCodeToLinearCode (ZMod 3) 4 5 exampleCode2D :=
      (mem_twoDimCodeToLinearCode_iff exampleCode2D example3Weight3Codeword).mpr
        example3Weight3Codeword_mem
    have hne : matrixFlattenLinearEquiv (ZMod 3) 4 5 example3Weight3Codeword ≠ 0 := by
      intro h0
      apply example3Weight3Codeword_ne_zero
      exact (matrixFlattenLinearEquiv (ZMod 3) 4 5).injective (h0.trans (map_zero _).symm)
    have hle := Set.hammingMinDist_le_hammingNorm
      (twoDimCodeToLinearCode (ZMod 3) 4 5 exampleCode2D).zero_mem hmem hne
    have hwt : hammingNorm (matrixFlattenLinearEquiv (ZMod 3) 4 5 example3Weight3Codeword) = 3 := by
      rw [hammingNorm]
      have hcard :
          (Finset.univ.filter fun p : Fin 4 × Fin 5 ↦ example3Weight3Codeword p.1 p.2 ≠ 0).card =
            3 := by
        decide
      simpa using hcard
    omega
  · have hCodeNe : twoDimCodeToLinearCode (ZMod 3) 4 5 exampleCode2D ≠ ⊥ := by
      intro hbot
      apply exampleCode2D_ne_bot
      exact (twoDimCodeToLinearCode (ZMod 3) 4 5).injective (hbot.trans (map_bot _).symm)
    rw [minDist2D_def, ← Submodule.coe_toAddSubgroup,
      Set.le_hammingMinDist_iff_hammingNorm
        (fun h ↦ hCodeNe (Submodule.toAddSubgroup_injective h))]
    rintro v hv hv0
    let c : Matrix (Fin 4) (Fin 5) (ZMod 3) := (matrixFlattenLinearEquiv (ZMod 3) 4 5).symm v
    have hc_mem : c ∈ exampleCode2D := by
      have hv' := hv
      rw [← (matrixFlattenLinearEquiv (ZMod 3) 4 5).apply_symm_apply v] at hv'
      exact (mem_twoDimCodeToLinearCode_iff exampleCode2D c).mp hv'
    have hnorm_eq : hammingNorm v =
        (Finset.univ.filter fun p : Fin 4 × Fin 5 ↦ c p.1 p.2 ≠ 0).card := by
      rw [hammingNorm]
      congr 1
      ext p
      simp [c]
    rw [hnorm_eq]
    by_contra! hlt
    set supp := Finset.univ.filter fun p : Fin 4 × Fin 5 ↦ c p.1 p.2 ≠ 0
    have hcard_ne0 : supp.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero] at h0
      apply hv0
      ext p
      have hp : p ∉ supp := by rw [h0]; exact Finset.notMem_empty p
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      simpa [c] using hp
    have hcases : supp.card = 1 ∨ supp.card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨⟨i₁, j₁⟩, hsupp⟩ := Finset.card_eq_one.mp h1
      have hc1 : c i₁ j₁ ≠ 0 := by
        have hmem : (i₁, j₁) ∈ supp := by rw [hsupp]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.mp hmem).2
      have hzero : ∀ i j, (i, j) ≠ (i₁, j₁) → c i j = 0 := by
        intro i j hij
        by_contra hne
        have hmem : (i, j) ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hsupp, Finset.mem_singleton] at hmem
        exact hij hmem
      have heval := (mem_exampleCode2D_iff c).mp hc_mem (γ81, β81)
        ((mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨0, exampleVcList_eq_table.1⟩)
      rw [evalArray_def] at heval
      have hsum : (∑ i : Fin 4, ∑ j : Fin 5,
            algebraMap (ZMod 3) GF81 (c i j) * γ81 ^ (i : ℕ) * β81 ^ (j : ℕ)) =
          algebraMap (ZMod 3) GF81 (c i₁ j₁) * γ81 ^ (i₁ : ℕ) * β81 ^ (j₁ : ℕ) := by
        rw [Finset.sum_eq_single i₁]
        · rw [Finset.sum_eq_single j₁]
          · intro j _ hj
            rw [hzero i₁ j (fun h ↦ hj (congrArg Prod.snd h)), map_zero, zero_mul, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [hzero i j (fun h ↦ hi (congrArg Prod.fst h)), map_zero, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at heval
      have hc1' : algebraMap (ZMod 3) GF81 (c i₁ j₁) ≠ 0 :=
        fun h ↦ hc1 ((algebraMap (ZMod 3) GF81).injective (h.trans (map_zero _).symm))
      have hprod_ne : algebraMap (ZMod 3) GF81 (c i₁ j₁) * γ81 ^ (i₁ : ℕ) * β81 ^ (j₁ : ℕ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hc1' (pow_ne_zero _ γ81_ne_zero)) (pow_ne_zero _ β81_ne_zero)
      exact hprod_ne heval
    · obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, hpne, hsupp⟩ := Finset.card_eq_two.mp h2
      have hc1 : c i₁ j₁ ≠ 0 := by
        have hmem : (i₁, j₁) ∈ supp := by rw [hsupp]; simp
        exact (Finset.mem_filter.mp hmem).2
      have hc2 : c i₂ j₂ ≠ 0 := by
        have hmem : (i₂, j₂) ∈ supp := by rw [hsupp]; simp
        exact (Finset.mem_filter.mp hmem).2
      have hzero : ∀ i j, (i, j) ≠ (i₁, j₁) → (i, j) ≠ (i₂, j₂) → c i j = 0 := by
        intro i j hne1 hne2
        by_contra hne
        have hmem : (i, j) ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hne1 h
        · exact hne2 h
      have hsum_two : ∀ a b : GF81,
          evalArray c a b =
            algebraMap (ZMod 3) GF81 (c i₁ j₁) * a ^ (i₁ : ℕ) * b ^ (j₁ : ℕ) +
              algebraMap (ZMod 3) GF81 (c i₂ j₂) * a ^ (i₂ : ℕ) * b ^ (j₂ : ℕ) := by
        intro a b
        rw [evalArray_def, ← Fintype.sum_prod_type']
        have hsingle : ∀ p : Fin 4 × Fin 5, p ∉ ({(i₁, j₁), (i₂, j₂)} : Finset (Fin 4 × Fin 5)) →
            algebraMap (ZMod 3) GF81 (c p.1 p.2) * a ^ (p.1 : ℕ) * b ^ (p.2 : ℕ) = 0 := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          rw [hzero p.1 p.2 hp.1 hp.2, map_zero, zero_mul, zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ ({(i₁, j₁), (i₂, j₂)} : Finset (Fin 4 × Fin 5)))
          (fun p _ hp ↦ hsingle p hp), Finset.sum_pair hpne]
      have he_gb := (mem_exampleCode2D_iff c).mp hc_mem (γ81, β81)
        ((mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨0, exampleVcList_eq_table.1⟩)
      have he_gb3 := (mem_exampleCode2D_iff c).mp hc_mem (γ81, β81 ^ 3)
        ((mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨4, exampleVcList_eq_table.2.2.2.2.1⟩)
      have he_g3b := (mem_exampleCode2D_iff c).mp hc_mem (γ81 ^ 3, β81)
        ((mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨7, exampleVcList_eq_table.2.2.2.2.2.2.2⟩)
      rw [hsum_two] at he_gb he_gb3 he_g3b
      let t₁ : GF81 := algebraMap (ZMod 3) GF81 (c i₁ j₁) * γ81 ^ (i₁ : ℕ) * β81 ^ (j₁ : ℕ)
      let t₂ : GF81 := algebraMap (ZMod 3) GF81 (c i₂ j₂) * γ81 ^ (i₂ : ℕ) * β81 ^ (j₂ : ℕ)
      have ht₁_eq : t₁ = -t₂ := eq_neg_of_add_eq_zero_left he_gb
      have hc2' : algebraMap (ZMod 3) GF81 (c i₂ j₂) ≠ 0 :=
        fun h ↦ hc2 ((algebraMap (ZMod 3) GF81).injective (h.trans (map_zero _).symm))
      have ht₂_ne : t₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hc2' (pow_ne_zero _ γ81_ne_zero)) (pow_ne_zero _ β81_ne_zero)
      have hnt₂_ne : -t₂ ≠ 0 := neg_ne_zero.mpr ht₂_ne
      have hj_eq : j₁ = j₂ := by
        have hstep : t₁ * β81 ^ (2 * (j₁ : ℕ)) + t₂ * β81 ^ (2 * (j₂ : ℕ)) = 0 := by
          simpa [t₁, t₂, ← pow_mul, ← pow_add, mul_assoc,
            show (j₁ : ℕ) + 2 * (j₁ : ℕ) = 3 * (j₁ : ℕ) by omega,
            show (j₂ : ℕ) + 2 * (j₂ : ℕ) = 3 * (j₂ : ℕ) by omega, mul_comm (j₁ : ℕ) 3,
            mul_comm (j₂ : ℕ) 3] using he_gb3
        rw [ht₁_eq] at hstep
        have hcancel : (-t₂) * β81 ^ (2 * (j₁ : ℕ)) = (-t₂) * β81 ^ (2 * (j₂ : ℕ)) := by
          calc (-t₂) * β81 ^ (2 * (j₁ : ℕ)) = -(t₂ * β81 ^ (2 * (j₂ : ℕ))) :=
                eq_neg_of_add_eq_zero_left hstep
            _ = (-t₂) * β81 ^ (2 * (j₂ : ℕ)) := by ring
        have hpow := mul_left_cancel₀ hnt₂_ne hcancel
        have hζ₂ : ζ2_81 ^ (j₁ : ℕ) = ζ2_81 ^ (j₂ : ℕ) := by
          have hsq : β81 ^ 2 = ζ2_81 := by rw [β81_def, ζ2_81_def, ← pow_mul]
          simpa [pow_mul, hsq] using hpow
        exact Fin.ext (isPrimitiveRoot_ζ2_81.pow_inj j₁.isLt j₂.isLt hζ₂)
      have hi_eq : i₁ = i₂ := by
        have hstep : t₁ * γ81 ^ (2 * (i₁ : ℕ)) + t₂ * γ81 ^ (2 * (i₂ : ℕ)) = 0 := by
          have hg₁ : (γ81 ^ 3) ^ (i₁ : ℕ) = γ81 ^ (i₁ : ℕ) * γ81 ^ (2 * (i₁ : ℕ)) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          have hg₂ : (γ81 ^ 3) ^ (i₂ : ℕ) = γ81 ^ (i₂ : ℕ) * γ81 ^ (2 * (i₂ : ℕ)) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          rw [hg₁, hg₂] at he_g3b
          simpa [t₁, t₂, mul_assoc, mul_left_comm, mul_comm] using he_g3b
        rw [ht₁_eq] at hstep
        have hcancel : (-t₂) * γ81 ^ (2 * (i₁ : ℕ)) = (-t₂) * γ81 ^ (2 * (i₂ : ℕ)) := by
          calc (-t₂) * γ81 ^ (2 * (i₁ : ℕ)) = -(t₂ * γ81 ^ (2 * (i₂ : ℕ))) :=
                eq_neg_of_add_eq_zero_left hstep
            _ = (-t₂) * γ81 ^ (2 * (i₂ : ℕ)) := by ring
        have hpow := mul_left_cancel₀ hnt₂_ne hcancel
        have hζ₁ : ζ1_81 ^ (i₁ : ℕ) = ζ1_81 ^ (i₂ : ℕ) := by
          have hsq : γ81 ^ 2 = ζ1_81 := by rw [γ81_def, ζ1_81_def, ← pow_mul]
          simpa [pow_mul, hsq] using hpow
        exact Fin.ext (isPrimitiveRoot_ζ1_81.pow_inj i₁.isLt i₂.isLt hζ₁)
      exact hpne (Prod.ext hi_eq hj_eq)

/-- `exampleCode2D` is not 2-D MDS since $d_{\min} = 3 < |V_c| + 1 = 9$. -/
theorem not_isMDS2D_exampleCode2D :
    ¬ IsMDS2D GF81 (2 : ZMod 3) (2 : ZMod 3) exampleCode2D := by
  intro hmds
  rw [isMDS2D_iff, minDist2D_exampleCode2D, commonZeroSet_exampleCode2D, card_exampleVcSet] at hmds
  omega

/-- Counterexample showing Theorem 12(1)'s row-error-detection claim fails on `exampleCode2D`
for weight-$1$ error $e = E_{0,0}$ added to codeword $c(x, y) = x^2 + x + 2$: row $0$ of $c + e$
vanishes identically even though $e_{0,0} = 1 \neq 0$ and $w_H(e) =
  1 \le \lfloor (d_{\min}-1)/2 \rfloor$. -/
theorem theorem12_example3_counterexample :
    let c : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
      Matrix.single 0 0 2 + Matrix.single 1 0 1 + Matrix.single 2 0 1
    let e : Matrix (Fin 4) (Fin 5) (ZMod 3) := Matrix.single 0 0 1
    c ∈ exampleCode2D ∧
      arrayHammingWeight e = 1 ∧
      arrayHammingWeight e ≤ (minDist2D exampleCode2D - 1) / 2 ∧
      e 0 0 ≠ 0 ∧
      (c + e) ∉ exampleCode2D ∧
      (rowPoly (c + e) 0).eval₂ (algebraMap (ZMod 3) GF81) β81 = 0 ∧
      ∀ p ∈ exampleVcSet, (rowPoly (c + e) 0).eval₂ (algebraMap (ZMod 3) GF81) p.2 = 0 := by
  intro c e
  have hc : c = example3Weight3Codeword := rfl
  have hwt : arrayHammingWeight e = 1 := by
    rw [arrayHammingWeight_eq_hammingNorm_flatten, hammingNorm]
    have hcard :
        (Finset.univ.filter fun p : Fin 4 × Fin 5 ↦ e p.1 p.2 ≠ 0).card = 1 := by
      decide
    simpa using hcard
  have hrow0 : (c + e) 0 = 0 := by
    ext j
    fin_cases j <;> decide
  have hrpoly0 : rowPoly (c + e) 0 = 0 := by
    rw [rowPoly_apply, hrow0, map_zero]
  refine ⟨hc ▸ example3Weight3Codeword_mem, hwt, ?_, by decide, ?_, ?_, ?_⟩
  · rw [hwt, minDist2D_exampleCode2D]
  · intro hmem
    have hev := (mem_exampleCode2D_iff (c + e)).mp hmem (γ81, β81)
      ((mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨0, exampleVcList_eq_table.1⟩)
    rw [evalArray_add, (mem_exampleCode2D_iff c).mp (hc ▸ example3Weight3Codeword_mem)
      (γ81, β81) ((mem_exampleVcSet_iff_exists_fin8 _).mpr ⟨0, exampleVcList_eq_table.1⟩),
      zero_add] at hev
    have he_ev : evalArray e γ81 β81 = 1 := by
      rw [evalArray_def, Fin.sum_univ_four]
      simp [e, Fin.sum_univ_five]
    rw [he_ev] at hev
    exact one_ne_zero hev
  · rw [hrpoly0, Polynomial.eval₂_zero]
  · intro p _
    rw [hrpoly0, Polynomial.eval₂_zero]

/-- Counterexample showing non-MDS codes can fail Method II uniqueness at
$t \le \lfloor |V_c|/2 \rfloor$: the $3$-element support $E = \{(0,0), (1,0), (2,0)\}$ has
$|E| = 3 \le 4 = \lfloor |V_c|/2 \rfloor$, yet supports the nonzero codeword
$x^2 + x + 2 \in \mathcal{C}$ vanishing on all of $V_c$. -/
theorem nonMDS_example3_counterexample :
    let E : Finset (Fin 4 × Fin 5) := {(0, 0), (1, 0), (2, 0)}
    let c : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
      Matrix.single 0 0 2 + Matrix.single 1 0 1 + Matrix.single 2 0 1
    E.card = 3 ∧
      E.card ≤ Nat.card exampleVcSet / 2 ∧
      c ≠ 0 ∧
      (∀ q : Fin 4 × Fin 5, c q.1 q.2 ≠ 0 → q ∈ E) ∧
      c ∈ exampleCode2D ∧
      ∀ p ∈ exampleVcSet, evalArray c p.1 p.2 = 0 := by
  intro E c
  have hc : c = example3Weight3Codeword := rfl
  refine ⟨by decide, ?_, hc ▸ example3Weight3Codeword_ne_zero, ?_,
    hc ▸ example3Weight3Codeword_mem, ?_⟩
  · rw [card_exampleVcSet]
    decide
  · intro ⟨i, j⟩ hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · intro p hp
    exact (mem_exampleCode2D_iff c).mp (hc ▸ example3Weight3Codeword_mem) p hp

end Example3

end Papers.arxiv_2505_06201
end
