module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linh Dinh, Neil J. Ross, "Contributions to
   the Theory of Clifford-Cyclotomic Circuits", arXiv:2508.14674,
   https://arxiv.org/abs/2508.14674, DOI: https://doi.org/10.4204/EPTCS.426.9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14674.ZetaTwelve
public import Papers.arxiv_2508_14674.CircuitSynthesis

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Clifford-Cyclotomic Circuits of Degree `3 · 2^k` (Section 7)

This module formalizes Section 7 (`sec:12`) of Linh Dinh & Neil J. Ross,
*Contributions to the Theory of Clifford-Cyclotomic Circuits* (`arXiv:2508.14674`), proving the
exact synthesis theorems for `U_n(ℛ_{12})`, `𝒢_{24}`, and `𝒢_{3 · 2^k}` (`k ≥ 3`) unconditionally
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2508_14674.standardBasisVec`: the `j`-th standard basis vector `e_j ∈ ℂ^m`.
* `Papers.arxiv_2508_14674.IsGen12`: the one- and two-level generators of `U_m(ℛ_{12})` of
  types `ζ_{12}`, `X`, and `H' = ζ_8 H`.

## Main results

* `lem_12thbaseineq`: Section 7.1, Lemma `lem:12thbaseineq`.
* `lem_12thbase`: Section 7.1, Lemma `lem:12thbase`.
* `lem_hreduce`, `lem_hreduce_of_not_dvd_delta`, `lem_hreduce_counterexample`: Section 7.1,
  Lemma `lem:hreduce` (with its exact repair condition `CongrMod 2 u 0 ↔ CongrMod 2 v 0` and
  compiling counterexample at `u = δ, v = 0`).
* `lem_12thstep`: Section 7.1, Lemma `lem:12thstep`.
* `lem_column`: Section 7.1, Lemma `lem:column`.
* `thm_12th`: Section 7.1, Theorem `thm:12th`.
* `thm_24th`: Section 7.2, Theorem `thm:24th`.
* `cor_24catemb`: Section 7.2, Corollary `cor:24catemb`.
-/

public section

namespace Papers.arxiv_2508_14674

open Matrix

/-! ### Standard basis vectors and generators of `U_m(ℛ_{12})` -/

/-- The `j`-th standard basis vector `e_j ∈ ℂ^m`. -/
def standardBasisVec {m : ℕ} (j : Fin m) : Fin m → ℂ :=
  fun i => if i = j then 1 else 0

/-- The generators of `U_m(ℛ_{12})` in Section 7.1: one-level operators of type `ζ_{12}` and
two-level operators of types `X` and `H' = ζ_8 H`. -/
def IsGen12 {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (∃ j : Fin m, G = oneLevelOp (zeta 12) j) ∨
  (∃ (j j' : Fin m) (hne : j ≠ j'), G = twoLevelOp matX j j' hne) ∨
  (∃ (j j' : Fin m) (hne : j ≠ j'), G = twoLevelOp matH' j j' hne)

/-- Helper: `matH' = (delta12 / 2) • [[1, 1], [1, -1]]`. -/
theorem matH'_apply (i j : Fin 2) :
    matH' i j = (delta12 / 2) * if i = 1 ∧ j = 1 then -1 else 1 := by
  rw [matH'_apply_smul, matH_apply, ← mul_assoc, zeta_eight_mul_inv_sqrt_two, delta12_eq_one_add_I]

/-- All entries of `matH'` belong to `ℛ_{12}`. -/
theorem matH'_entries_mem_ringR12 (i j : Fin 2) : matH' i j ∈ ringR 12 := by
  rw [matH'_apply, div_eq_mul_inv]
  have hdelta : delta12 ∈ ringR 12 := cycloInt_le_ringR 12 delta12_mem_cycloInt
  have hhalf : (2 : ℂ)⁻¹ ∈ ringR 12 := half_mem_ringR 12
  split_ifs
  · exact mul_mem (mul_mem hdelta hhalf) (neg_mem (one_mem _))
  · exact mul_mem (mul_mem hdelta hhalf) (one_mem _)

/-- Every generator in `IsGen12` lies in `U_m(ℛ_{12})`. -/
theorem isGen12_mem_unitaryMatrices {m : ℕ} {G : Matrix (Fin m) (Fin m) ℂ} (hG : IsGen12 G) :
    G ∈ unitaryMatrices (ringR 12) m := by
  rw [mem_unitaryMatrices_iff]
  rcases hG with ⟨j, rfl⟩ | ⟨j, j', hne, rfl⟩ | ⟨j, j', hne, rfl⟩
  · exact ⟨oneLevelOp_mem_unitaryGroup (norm_zeta (by norm_num)) j,
      oneLevelOp_entries_mem (zeta_mem_ringR 12) j⟩
  · refine ⟨twoLevelOp_mem_unitaryGroup matX_mem_unitaryGroup hne,
      twoLevelOp_entries_mem (fun a b => ?_) hne⟩
    simp only [matX_apply]
    split_ifs <;> [exact zero_mem _; exact one_mem _]
  · exact ⟨twoLevelOp_mem_unitaryGroup matH'_mem_unitaryGroup hne,
      twoLevelOp_entries_mem matH'_entries_mem_ringR12 hne⟩

/-- Product of matrices in `unitaryMatrices R m` stays in `unitaryMatrices R m`. -/
theorem unitaryMatrices_mul_mem {R : Subring ℂ} {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ unitaryMatrices R m) (hB : B ∈ unitaryMatrices R m) :
    A * B ∈ unitaryMatrices R m := by
  rw [mem_unitaryMatrices_iff] at hA hB ⊢
  refine ⟨Submonoid.mul_mem _ hA.1 hB.1, fun i j => ?_⟩
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hA.2 i k) (hB.2 k j)

/-- `1 ∈ unitaryMatrices R m`. -/
theorem unitaryMatrices_one_mem (R : Subring ℂ) (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) ℂ) ∈ unitaryMatrices R m := by
  rw [mem_unitaryMatrices_iff]
  refine ⟨Submonoid.one_mem _, fun i j => ?_⟩
  simp only [Matrix.one_apply]
  split_ifs <;> [exact one_mem R; exact zero_mem R]

/-- Product of a list of `IsGen12` generators lies in `U_m(ℛ_{12})`. -/
theorem list_prod_isGen12_mem {m : ℕ} {L : List (Matrix (Fin m) (Fin m) ℂ)}
    (hL : ∀ G ∈ L, IsGen12 G) :
    L.prod ∈ unitaryMatrices (ringR 12) m := by
  induction L with
  | nil => exact unitaryMatrices_one_mem (ringR 12) m
  | cons G L ih =>
    rw [List.prod_cons]
    exact unitaryMatrices_mul_mem (isGen12_mem_unitaryMatrices (hL G List.mem_cons_self))
      (ih fun G' hG' => hL G' (List.mem_cons_of_mem G hG'))

/-- Unitary matrices preserve `IsUnitVec`. -/
theorem unitary_mulVec_isUnitVec {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) {u : Fin m → ℂ} (hu : IsUnitVec u) :
    IsUnitVec (U *ᵥ u) := by
  rw [isUnitVec_iff] at hu ⊢
  have hUtU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  calc ∑ i : Fin m, star ((U *ᵥ u) i) * (U *ᵥ u) i
      = ∑ i : Fin m, (∑ j : Fin m, star (u j) * Uᴴ j i) * (∑ k : Fin m, U i k * u k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.conjTranspose_apply]
    _ = ∑ j : Fin m, ∑ k : Fin m, star (u j) * ((∑ i : Fin m, Uᴴ j i * U i k) * u k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : Fin m, ∑ k : Fin m, star (u j) * ((1 : Matrix (Fin m) (Fin m) ℂ) j k * u k) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [← Matrix.mul_apply, hUtU]
    _ = ∑ j : Fin m, star (u j) * u j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
    _ = 1 := hu

/-- Every `G` with `IsGen12 G` has its inverse `Gᴴ` expressible as a product of `IsGen12`
generators. -/
theorem isGen12_conjTranspose_prod {m : ℕ} {G : Matrix (Fin m) (Fin m) ℂ} (hG : IsGen12 G) :
    ∃ L : List (Matrix (Fin m) (Fin m) ℂ), (∀ F ∈ L, IsGen12 F) ∧ L.prod = Gᴴ := by
  rcases hG with ⟨j, rfl⟩ | ⟨j, j', hne, rfl⟩ | ⟨j, j', hne, rfl⟩
  · refine ⟨List.replicate 11 (oneLevelOp (zeta 12) j), ?_, ?_⟩
    · intro F hF; rw [(List.mem_replicate.mp hF).2]; exact Or.inl ⟨j, rfl⟩
    · rw [List.prod_replicate, oneLevelOp_pow, oneLevelOp_conjTranspose]
      congr 1
      rw [conj_zeta_eq_inv (by norm_num)]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, zeta_pow_self (by norm_num)]
  · refine ⟨[twoLevelOp matX j j' hne], fun F hF => by
        rw [List.mem_singleton.mp hF]; exact Or.inr (Or.inl ⟨j, j', hne, rfl⟩), ?_⟩
    rw [List.prod_singleton, twoLevelOp_conjTranspose]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [matX_apply]
  · refine ⟨List.replicate 7 (twoLevelOp matH' j j' hne), ?_, ?_⟩
    · intro F hF; rw [(List.mem_replicate.mp hF).2]; exact Or.inr (Or.inr ⟨j, j', hne, rfl⟩)
    · have hH'pow : ∀ r : ℕ, twoLevelOp matH' j j' hne ^ r = twoLevelOp (matH' ^ r) j j' hne := by
        intro r; induction r with
        | zero => exact (twoLevelOp_one hne).symm
        | succ r ih => rw [pow_succ, ih, twoLevelOp_mul, pow_succ]
      rw [List.prod_replicate, hH'pow 7, twoLevelOp_conjTranspose]
      congr 1
      have hH2 : matH * matH = 1 := by
        have hHstar : matHᴴ = matH := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [matH_apply]
        have hu := Matrix.mem_unitaryGroup_iff.mp matH_mem_unitaryGroup
        rwa [star_eq_conjTranspose, hHstar] at hu
      have hH'eq : matH' = zeta 8 • matH := Matrix.ext matH'_apply_smul
      have hH'sq : matH' * matH' = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hH'eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, zeta_eight_sq, hH2]
      have hH'8 : matH' ^ 8 = 1 := by
        have h2 : matH' ^ 2 = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [sq, hH'sq]
        have h4 : matH' ^ 4 = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, sq, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, ← sq, Complex.I_sq, mul_one]
        rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, h4, sq, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, mul_one]; simp
      have hH'unit : matH' * matH'ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp matH'_mem_unitaryGroup
      calc matH' ^ 7 = matH' ^ 7 * (matH' * matH'ᴴ) := by rw [hH'unit, mul_one]
        _ = (matH' ^ 7 * matH') * matH'ᴴ := by rw [mul_assoc]
        _ = matH' ^ 8 * matH'ᴴ := by rw [← pow_succ]
        _ = matH'ᴴ := by rw [hH'8, one_mul]

/-- The inverse of a product of `IsGen12` generators is also a product of `IsGen12` generators. -/
theorem list_prod_isGen12_conjTranspose {m : ℕ} {L : List (Matrix (Fin m) (Fin m) ℂ)}
    (hL : ∀ G ∈ L, IsGen12 G) :
    ∃ L' : List (Matrix (Fin m) (Fin m) ℂ), (∀ G ∈ L', IsGen12 G) ∧ L'.prod = L.prodᴴ := by
  induction L with
  | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp⟩
  | cons G L ih =>
    rcases isGen12_conjTranspose_prod (hL G List.mem_cons_self) with ⟨LG, hLG, hLGp⟩
    rcases ih (fun F hF => hL F (List.mem_cons_of_mem G hF)) with ⟨LL, hLL, hLLp⟩
    refine ⟨LL ++ LG, fun F hF => ?_, ?_⟩
    · rcases List.mem_append.mp hF with h | h
      · exact hLL F h
      · exact hLG F h
    · rw [List.prod_append, hLLp, hLGp, List.prod_cons, Matrix.conjTranspose_mul]

/-! ### Section 7.1, Lemmas `lem:12thbaseineq` and `lem:12thbase` -/

/-- Section 7.1, Lemma `lem:12thbaseineq`: if `a, b ∈ ℤ` with `a ≠ 0 ∨ b ≠ 0`, then
`a^2 + b^2 + ab ≥ 1`, with equality iff `(a, b)` is one of `(±1, 0), (0, ±1), (±1, ∓1)`. -/
theorem lem_12thbaseineq {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ a ^ 2 + b ^ 2 + a * b ∧
      (a ^ 2 + b ^ 2 + a * b = 1 ↔
        (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
        (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨
        (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)) := by
  have h2 : 2 * (a ^ 2 + b ^ 2 + a * b) = a ^ 2 + b ^ 2 + (a + b) ^ 2 := by ring
  constructor
  · have hpos : 0 < a ^ 2 + b ^ 2 + (a + b) ^ 2 := by
      rcases h with ha | hb
      · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
        nlinarith [sq_nonneg b, sq_nonneg (a + b)]
      · have : 0 < b ^ 2 := sq_pos_of_ne_zero hb
        nlinarith [sq_nonneg a, sq_nonneg (a + b)]
    omega
  · constructor
    · intro heq
      have hsum2 : a ^ 2 + b ^ 2 + (a + b) ^ 2 = 2 := by linarith
      have ha_le : a ^ 2 ≤ 2 := by nlinarith [sq_nonneg b, sq_nonneg (a + b)]
      have hb_le : b ^ 2 ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg (a + b)]
      have ha_vals : a = -1 ∨ a = 0 ∨ a = 1 := by
        have : -2 < a ∧ a < 2 := by constructor <;> nlinarith
        omega
      have hb_vals : b = -1 ∨ b = 0 ∨ b = 1 := by
        have : -2 < b ∧ b < 2 := by constructor <;> nlinarith
        omega
      rcases ha_vals with rfl | rfl | rfl <;> rcases hb_vals with rfl | rfl | rfl <;>
        norm_num at heq <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        norm_num

/-- Nonnegativity of `a^2 + b^2 + ab` for all integers `a, b`. -/
private theorem int_quad_nonneg (a b : ℤ) : 0 ≤ a ^ 2 + b ^ 2 + a * b := by
  have : 2 * (a ^ 2 + b ^ 2 + a * b) = a ^ 2 + b ^ 2 + (a + b) ^ 2 := by ring
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)]

/-- Every `mkZ12 a b c d` with `(a^2 + c^2 + ac) + (b^2 + d^2 + bd) = 1` is `ζ_{12}^ℓ` for some
`ℓ < 12`. -/
private theorem mkZ12_eq_zeta_pow_of_quad_eq_one {a b c d : ℤ}
    (h : (a ^ 2 + c ^ 2 + a * c) + (b ^ 2 + d ^ 2 + b * d) = 1) :
    ∃ ℓ : ℕ, ℓ < 12 ∧ (mkZ12 a b c d : ℂ) = zeta 12 ^ ℓ := by
  have h1 := int_quad_nonneg a c
  have h2 := int_quad_nonneg b d
  have h4 := zeta_twelve_cyclotomic
  have h4' : zeta 12 ^ 4 = zeta 12 ^ 2 - 1 := by linear_combination h4
  have h5' : zeta 12 ^ 5 = zeta 12 ^ 3 - zeta 12 := by
    calc zeta 12 ^ 5 = zeta 12 * zeta 12 ^ 4 := by ring
      _ = zeta 12 * (zeta 12 ^ 2 - 1) := by rw [h4']
      _ = zeta 12 ^ 3 - zeta 12 := by ring
  have h6 := zeta_twelve_pow_six
  have hcases : (a ^ 2 + c ^ 2 + a * c = 1 ∧ b ^ 2 + d ^ 2 + b * d = 0) ∨
      (a ^ 2 + c ^ 2 + a * c = 0 ∧ b ^ 2 + d ^ 2 + b * d = 1) := by omega
  rcases hcases with ⟨hac, hbd⟩ | ⟨hac, hbd⟩
  · have hbd0 : b = 0 ∧ d = 0 := by
      by_contra hne
      have hne' : b ≠ 0 ∨ d ≠ 0 := by tauto
      have := (lem_12thbaseineq hne').1; omega
    rcases hbd0 with ⟨rfl, rfl⟩
    have hac_ne : a ≠ 0 ∨ c ≠ 0 := by
      by_contra hne; push Not at hne; rcases hne with ⟨rfl, rfl⟩; omega
    rcases (lem_12thbaseineq hac_ne).2.mp hac with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by norm_num, by simp [mkZ12_coe]⟩
    · exact ⟨6, by norm_num, by simp [mkZ12_coe, h6]⟩
    · exact ⟨2, by norm_num, by simp [mkZ12_coe]⟩
    · exact ⟨8, by norm_num, by
        rw [show (8 : ℕ) = 6 + 2 from rfl, pow_add, h6, mkZ12_coe]; push_cast; ring⟩
    · exact ⟨10, by norm_num, by
        rw [show (10 : ℕ) = 6 + 4 from rfl, pow_add, h6, h4', mkZ12_coe]; push_cast; ring⟩
    · exact ⟨4, by norm_num, by rw [h4', mkZ12_coe]; push_cast; ring⟩
  · have hac0 : a = 0 ∧ c = 0 := by
      by_contra hne
      have hne' : a ≠ 0 ∨ c ≠ 0 := by tauto
      have := (lem_12thbaseineq hne').1; omega
    rcases hac0 with ⟨rfl, rfl⟩
    have hbd_ne : b ≠ 0 ∨ d ≠ 0 := by
      by_contra hne; push Not at hne; rcases hne with ⟨rfl, rfl⟩; omega
    rcases (lem_12thbaseineq hbd_ne).2.mp hbd with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by norm_num, by simp [mkZ12_coe]⟩
    · exact ⟨7, by norm_num, by
        rw [show (7 : ℕ) = 6 + 1 from rfl, pow_add, h6, mkZ12_coe]; push_cast; ring⟩
    · exact ⟨3, by norm_num, by simp [mkZ12_coe]⟩
    · exact ⟨9, by norm_num, by
        rw [show (9 : ℕ) = 6 + 3 from rfl, pow_add, h6, mkZ12_coe]; push_cast; ring⟩
    · exact ⟨11, by norm_num, by
        rw [show (11 : ℕ) = 6 + 5 from rfl, pow_add, h6, h5', mkZ12_coe]; push_cast; ring⟩
    · exact ⟨5, by norm_num, by rw [h5', mkZ12_coe]; push_cast; ring⟩

/-- Section 7.1, Lemma `lem:12thbase`: if `u ∈ ℛ_{12}^m` is a unit vector with `ldeVec u = 0`,
then for any `j : Fin m` there exists a sequence of `IsGen12` generators mapping `u` to `e_j`. -/
theorem lem_12thbase {m : ℕ} {u : Fin m → ℂ} (hunit : IsUnitVec u)
    (hu : ∀ i, u i ∈ ringR 12) (hlde : ldeVec u = 0) (j : Fin m) :
    ∃ L : List (Matrix (Fin m) (Fin m) ℂ),
      (∀ G ∈ L, IsGen12 G) ∧ L.prod *ᵥ u = standardBasisVec j := by
  have hu_int : ∀ i, u i ∈ cycloInt 12 := (ldeVec_eq_zero_iff hu).mp hlde
  choose a b c d habcd using fun i => exists_mkZ12 ⟨u i, hu_int i⟩
  have hui : ∀ i, u i = (mkZ12 (a i) (b i) (c i) (d i) : ℂ) :=
    fun i => congrArg Subtype.val (habcd i)
  let Q (i : Fin m) : ℤ := (a i ^ 2 + c i ^ 2 + a i * c i) + (b i ^ 2 + d i ^ 2 + b i * d i)
  let R (i : Fin m) : ℤ := a i * b i + b i * c i + c i * d i
  have hsum_eq : (((∑ i : Fin m, Q i : ℤ) : ℂ)) +
      (((∑ i : Fin m, R i : ℤ) : ℂ)) * ((Real.sqrt 3 : ℝ) : ℂ) = 1 := by
    have hnorm : ∀ i, star (u i) * u i = (Q i : ℂ) + (R i : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) := by
      intro i; rw [hui i]; exact norm12_eq (a i) (b i) (c i) (d i)
    have hu1 : ∑ i : Fin m, star (u i) * u i = 1 := isUnitVec_iff.mp hunit
    simp_rw [hnorm, Finset.sum_add_distrib, ← Finset.sum_mul] at hu1
    simpa [Int.cast_sum] using hu1
  have hQsum : ∑ i : Fin m, Q i = 1 := by
    have h1mem : (1 : ℂ) ∈ quadSqrtThree := one_mem _
    have huniq := quadSqrtThree_existsUnique h1mem
    have hpair1 : (1 : ℂ) = ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) := by simp
    have hpair2 : (1 : ℂ) = (((∑ i : Fin m, Q i : ℤ) : ℂ)) +
        (((∑ i : Fin m, R i : ℤ) : ℂ)) * ((Real.sqrt 3 : ℝ) : ℂ) := hsum_eq.symm
    have hEq := huniq.unique (y₁ := (∑ i, Q i, ∑ i, R i)) (y₂ := (1, 0)) hpair2 hpair1
    exact congrArg Prod.fst hEq
  have hQnonneg : ∀ i : Fin m, 0 ≤ Q i := fun i =>
    add_nonneg (int_quad_nonneg (a i) (c i)) (int_quad_nonneg (b i) (d i))
  -- There exists a unique `j'` with `Q j' = 1`, and `Q i = 0` for all `i ≠ j'`.
  have hex_j' : ∃ j' : Fin m, Q j' = 1 ∧ ∀ i : Fin m, i ≠ j' → Q i = 0 := by
    have hex_pos : ∃ j' : Fin m, 0 < Q j' := by
      by_contra hall; push Not at hall
      have hle : ∑ i : Fin m, Q i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      omega
    obtain ⟨j', hj'⟩ := hex_pos
    have hrest : ∑ i ∈ Finset.univ.erase j', Q i = 1 - Q j' := by
      have := Finset.add_sum_erase Finset.univ Q (Finset.mem_univ j')
      omega
    have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase j', Q i :=
      Finset.sum_nonneg fun i _ => hQnonneg i
    have hj'1 : Q j' = 1 := by omega
    refine ⟨j', hj'1, fun i hij => ?_⟩
    have hrest0 : ∑ k ∈ Finset.univ.erase j', Q k = 0 := by omega
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hQnonneg k)).mp hrest0 i
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  obtain ⟨j', hQj', hQzero⟩ := hex_j'
  obtain ⟨ℓ, _, hℓ⟩ := mkZ12_eq_zeta_pow_of_quad_eq_one hQj'
  have hu_zero : ∀ i : Fin m, i ≠ j' → u i = 0 := fun i hij => by
    have hQi := hQzero i hij
    have h1 := int_quad_nonneg (a i) (c i)
    have h2 := int_quad_nonneg (b i) (d i)
    have ha0 : a i = 0 ∧ c i = 0 := by
      by_contra hne
      have hge := (lem_12thbaseineq (show a i ≠ 0 ∨ c i ≠ 0 by tauto)).1
      dsimp only [Q] at hQi; omega
    have hb0 : b i = 0 ∧ d i = 0 := by
      by_contra hne
      have hge := (lem_12thbaseineq (show b i ≠ 0 ∨ d i ≠ 0 by tauto)).1
      dsimp only [Q] at hQi; omega
    rw [hui i, ha0.1, ha0.2, hb0.1, hb0.2, mkZ12_coe]; simp
  have hu_j' : u j' = zeta 12 ^ ℓ := (hui j').trans hℓ
  -- First cancel the phase `ζ_{12}^ℓ` using `(12 - ℓ % 12)` copies of `oneLevelOp (zeta 12) j'`.
  let r := 12 - ℓ % 12
  let L_phase : List (Matrix (Fin m) (Fin m) ℂ) := List.replicate r (oneLevelOp (zeta 12) j')
  have hphase_gen : ∀ G ∈ L_phase, IsGen12 G := fun G hG => by
    rw [(List.mem_replicate.mp hG).2]; exact Or.inl ⟨j', rfl⟩
  have hphase_act : L_phase.prod *ᵥ u = standardBasisVec j' := by
    ext i
    rw [List.prod_replicate, oneLevelOp_pow, oneLevelOp_mulVec, standardBasisVec]
    by_cases hi : i = j'
    · subst hi
      simp only [↓reduceIte, hu_j', ← pow_add]
      have hmod : r + ℓ = 12 * (ℓ / 12 + 1) := by omega
      rw [hmod, pow_mul, zeta_pow_self (by norm_num), one_pow]
    · simp only [hi, ↓reduceIte, hu_zero i hi]
  by_cases hjj' : j = j'
  · subst hjj'; exact ⟨L_phase, hphase_gen, hphase_act⟩
  · refine ⟨twoLevelOp matX j j' hjj' :: L_phase, ?_, ?_⟩
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hG'
      · exact Or.inr (Or.inl ⟨j, j', hjj', rfl⟩)
      · exact hphase_gen G hG'
    · rw [List.prod_cons, ← Matrix.mulVec_mulVec, hphase_act]
      ext i
      rw [twoLevelOp_mulVec]
      by_cases hij : i = j
      · subst hij; simp [standardBasisVec, matX_apply, hjj']
      · by_cases hij' : i = j'
        · subst hij'; simp [standardBasisVec, matX_apply, hjj', Ne.symm hjj']
        · simp [standardBasisVec, hij, hij']

/-! ### Section 7.1, Lemma `lem:hreduce` (repaired + counterexample) -/

/-- Section 7.1, Lemma `lem:hreduce` (repaired with the exact necessary-and-sufficient condition
`CongrMod 2 u 0 ↔ CongrMod 2 v 0`): if `u, v ∈ ℤ[ζ_{12}]` satisfy `u† u ≡_2 v† v` and
`u ≡_2 0 ↔ v ≡_2 0`, then there exists `ℓ < 6` such that `H' T_{12}^ℓ [u, v]ᵀ = [u', v']ᵀ` with
`u', v' ∈ ℤ[ζ_{12}]` and `u' ≡_δ 0`, `v' ≡_δ 0`. -/
theorem lem_hreduce (u v : cycloInt 12)
    (hnorm : CongrMod 2 (norm12Elem u) (norm12Elem v))
    (hzero : CongrMod 2 u 0 ↔ CongrMod 2 v 0) :
    ∃ (ℓ : ℕ) (u' v' : cycloInt 12), ℓ < 6 ∧
      CongrMod delta12Elem u' 0 ∧ CongrMod delta12Elem v' 0 ∧
      matH' *ᵥ ![(u : ℂ), zeta 12 ^ ℓ * (v : ℂ)] = ![(u' : ℂ), (v' : ℂ)] := by
  obtain ⟨ℓ, hℓ, hcongr⟩ := lem_res_part3 u v hnorm hzero
  rcases hcongr with ⟨w', hw'⟩
  -- `u - ζ^ℓ v = 2 w'`, so `u + ζ^ℓ v = 2 (w' + ζ^ℓ v)`.
  let w : cycloInt 12 := w' + zeta12Elem ^ ℓ * v
  have hsub : (u : ℂ) - zeta 12 ^ ℓ * (v : ℂ) = 2 * (w' : ℂ) := by
    have := congrArg Subtype.val hw'
    have h2 : ((2 : cycloInt 12) : ℂ) = 2 := map_ofNat (cycloInt 12).subtype 2
    simpa [zeta12Elem_coe, h2] using this
  have hadd : (u : ℂ) + zeta 12 ^ ℓ * (v : ℂ) = 2 * (w : ℂ) := by
    have hwc : (w : ℂ) = (w' : ℂ) + zeta 12 ^ ℓ * (v : ℂ) := by simp [w, zeta12Elem_coe]
    rw [hwc]; linear_combination hsub
  refine ⟨ℓ, delta12Elem * w, delta12Elem * w', hℓ,
    ⟨w, by simp⟩, ⟨w', by simp⟩, ?_⟩
  ext i
  fin_cases i
  · change (matH' *ᵥ ![(u : ℂ), zeta 12 ^ ℓ * (v : ℂ)]) 0 = ((delta12Elem * w : cycloInt 12) : ℂ)
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matH'_apply, delta12Elem_coe]
    linear_combination (delta12 / 2) * hadd
  · change (matH' *ᵥ ![(u : ℂ), zeta 12 ^ ℓ * (v : ℂ)]) 1 = ((delta12Elem * w' : cycloInt 12) : ℂ)
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matH'_apply, delta12Elem_coe]
    linear_combination (delta12 / 2) * hsub

/-- Corollary of `lem_hreduce` in the exact regime used by `lem:12thstep`: when `u ≢_δ 0` and
`u† u ≡_2 v† v`, no separate `CongrMod 2` hypothesis is needed. -/
theorem lem_hreduce_of_not_dvd_delta (u v : cycloInt 12)
    (hu : ¬ CongrMod delta12Elem u 0)
    (hnorm : CongrMod 2 (norm12Elem u) (norm12Elem v)) :
    ∃ (ℓ : ℕ) (u' v' : cycloInt 12), ℓ < 6 ∧
      CongrMod delta12Elem u' 0 ∧ CongrMod delta12Elem v' 0 ∧
      matH' *ᵥ ![(u : ℂ), zeta 12 ^ ℓ * (v : ℂ)] = ![(u' : ℂ), (v' : ℂ)] := by
  have hzero : CongrMod 2 u 0 ↔ CongrMod 2 v 0 := by
    have hnot2_u : ¬ CongrMod 2 u 0 := fun h => hu (dvd_trans delta12Elem_dvd_two h)
    have hnot2_v : ¬ CongrMod 2 v 0 := by
      intro hv2
      have hdv : CongrMod delta12Elem v 0 := dvd_trans delta12Elem_dvd_two hv2
      have hnv : CongrMod 2 (norm12Elem v) 0 := lem_res_part1 v hdv
      have hnu : CongrMod 2 (norm12Elem u) 0 := congrMod_trans hnorm hnv
      rcases lem_res_part2 u hu with h1 | hs3
      · have h10 : CongrMod 2 (1 : cycloInt 12) 0 := congrMod_trans (congrMod_symm h1) hnu
        rw [congrMod_zero_iff, show (1 : cycloInt 12) = mkZ12 1 0 0 0 from Subtype.ext (by simp),
          two_dvd_mkZ12_iff] at h10
        omega
      · have hs0 : CongrMod 2 sqrtThreeElem 0 := congrMod_trans (congrMod_symm hs3) hnu
        rw [congrMod_zero_iff, sqrtThreeElem_eq_mkZ12, two_dvd_mkZ12_iff] at hs0
        omega
    exact ⟨fun h => absurd h hnot2_u, fun h => absurd h hnot2_v⟩
  exact lem_hreduce u v hnorm hzero

/-- Counterexample showing that the literal statement of Lemma `lem:hreduce` (`main.tex:991`,
without `u ≡_2 0 ↔ v ≡_2 0`) fails for `u = δ = 1 + ζ_{12}^3` and `v = 0`: `u† u = 2 ≡_2 0 = v† v`,
yet for every `ℓ : ℕ`, `H' T_{12}^ℓ [δ, 0]ᵀ = [i, i]ᵀ`, and `i ≢_δ 0`. -/
theorem lem_hreduce_counterexample :
    ∃ u v : cycloInt 12, CongrMod 2 (norm12Elem u) (norm12Elem v) ∧
      ∀ (ℓ : ℕ) (u' v' : cycloInt 12),
        matH' *ᵥ ![(u : ℂ), zeta 12 ^ ℓ * (v : ℂ)] = ![(u' : ℂ), (v' : ℂ)] →
        ¬ CongrMod delta12Elem u' 0 := by
  refine ⟨delta12Elem, 0, ?_, fun ℓ u' v' heq hdiv => ?_⟩
  · have hnorm_d : norm12Elem delta12Elem = 2 := by
      apply Subtype.ext
      change star delta12 * delta12 = (2 : ℂ)
      exact star_delta12_mul_delta12
    have hnorm_0 : norm12Elem 0 = 0 := Subtype.ext (by simp [norm12Elem_coe])
    rw [congrMod_iff, hnorm_d, hnorm_0, sub_zero]
  · have h0 := congrFun heq 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matH'_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eq_one_iff, Nat.reduceEqDiff, false_and, ↓reduceIte, mul_one,
      ZeroMemClass.coe_zero, mul_zero, add_zero, delta12Elem_coe] at h0
    have hu'_eq : (u' : ℂ) = Complex.I := by
      rw [← h0, delta12_eq_one_add_I]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (1 / 2 : ℂ) * hI
    have hu'_mk : u' = mkZ12 0 0 0 1 := by
      apply Subtype.ext
      rw [hu'_eq, mkZ12_coe]
      simp [zeta_twelve_pow_three]
    rw [congrMod_zero_iff, hu'_mk, delta12Elem_dvd_mkZ12_iff] at hdiv
    omega

/-! ### Section 7.1, Lemmas `lem:12thstep` and `lem:column`, and Theorem `thm:12th` -/

/-- Pairing helper for `lem:12thstep`: given an even-cardinality finset `S` of indices where
`v i = delta12 ^ k * u i ∈ ℤ[ζ_{12}]` satisfies `v i ≢_δ 0` and `v i† v i ≡_2 target`, there is
a list of `IsGen12` generators leaving all coordinates outside `S` untouched and making every
coordinate inside `S` divisible by `δ`. -/
private theorem pair_reduce_finset {m : ℕ} (k : ℕ) (target : cycloInt 12) :
    ∀ (r : ℕ) (S : Finset (Fin m)) (u : Fin m → ℂ),
      S.card = 2 * r →
      ∀ (hu : ∀ i, delta12 ^ k * u i ∈ cycloInt 12),
      (∀ i ∈ S, ¬ CongrMod delta12Elem ⟨delta12 ^ k * u i, hu i⟩ 0) →
      (∀ i ∈ S, CongrMod 2 (norm12Elem ⟨delta12 ^ k * u i, hu i⟩) target) →
      ∃ L : List (Matrix (Fin m) (Fin m) ℂ),
        (∀ G ∈ L, IsGen12 G) ∧
        (∀ i, i ∉ S → (L.prod *ᵥ u) i = u i) ∧
        (∀ i ∈ S, ∃ w : cycloInt 12,
          delta12 ^ k * (L.prod *ᵥ u) i = delta12 * (w : ℂ))
  | 0, S, u, hcard, _, _, _ => by
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS
    exact ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ _ => by simp,
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  | r + 1, S, u, hcard, hu, hnotd, hnorm => by
    have h2 : 2 ≤ S.card := by omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    let v₁ : cycloInt 12 := ⟨delta12 ^ k * u j₁, hu j₁⟩
    let v₂ : cycloInt 12 := ⟨delta12 ^ k * u j₂, hu j₂⟩
    have hnorm12 : CongrMod 2 (norm12Elem v₁) (norm12Elem v₂) :=
      congrMod_trans (hnorm j₁ hj₁) (congrMod_symm (hnorm j₂ hj₂))
    obtain ⟨ℓ, u', v', _, hu'd, hv'd, hact⟩ :=
      lem_hreduce_of_not_dvd_delta v₁ v₂ (hnotd j₁ hj₁) hnorm12
    rcases hu'd with ⟨w₁, hw₁⟩
    rcases hv'd with ⟨w₂, hw₂⟩
    have hu'w₁ : (u' : ℂ) = delta12 * (w₁ : ℂ) := by
      have := congrArg Subtype.val hw₁; simpa [delta12Elem_coe] using this
    have hv'w₂ : (v' : ℂ) = delta12 * (w₂ : ℂ) := by
      have := congrArg Subtype.val hw₂; simpa [delta12Elem_coe] using this
    -- Single pair step `L₀ := twoLevelOp matH' j₁ j₂ hne :: replicate ℓ (oneLevelOp (zeta 12) j₂)`.
    let L₀ : List (Matrix (Fin m) (Fin m) ℂ) :=
      twoLevelOp matH' j₁ j₂ hne :: List.replicate ℓ (oneLevelOp (zeta 12) j₂)
    have hL₀_gen : ∀ G ∈ L₀, IsGen12 G := fun G hG => by
      rcases List.mem_cons.mp hG with rfl | hG'
      · exact Or.inr (Or.inr ⟨j₁, j₂, hne, rfl⟩)
      · rw [(List.mem_replicate.mp hG').2]; exact Or.inl ⟨j₂, rfl⟩
    let u₁ : Fin m → ℂ := L₀.prod *ᵥ u
    have hu₁_off : ∀ i, i ≠ j₁ → i ≠ j₂ → u₁ i = u i := fun i h1 h2 => by
      dsimp only [u₁, L₀]
      rw [List.prod_cons, ← Matrix.mulVec_mulVec, twoLevelOp_mulVec, List.prod_replicate,
        oneLevelOp_pow]
      simp only [h1, h2, ↓reduceIte]
      rw [oneLevelOp_mulVec]
      simp [h2]
    have hu₁_j1 : delta12 ^ k * u₁ j₁ = delta12 * (w₁ : ℂ) := by
      dsimp only [u₁, L₀]
      rw [List.prod_cons, ← Matrix.mulVec_mulVec, twoLevelOp_mulVec, List.prod_replicate,
        oneLevelOp_pow, oneLevelOp_mulVec, oneLevelOp_mulVec]
      simp only [↓reduceIte, hne]
      have h0 := congrFun hact 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, v₁, v₂] at h0
      calc delta12 ^ k * (matH' 0 0 * u j₁ + matH' 0 1 * (zeta 12 ^ ℓ * u j₂))
          = matH' 0 0 * (delta12 ^ k * u j₁) +
            matH' 0 1 * (zeta 12 ^ ℓ * (delta12 ^ k * u j₂)) := by ring
        _ = (u' : ℂ) := h0
        _ = delta12 * (w₁ : ℂ) := hu'w₁
    have hu₁_j2 : delta12 ^ k * u₁ j₂ = delta12 * (w₂ : ℂ) := by
      dsimp only [u₁, L₀]
      rw [List.prod_cons, ← Matrix.mulVec_mulVec, twoLevelOp_mulVec, List.prod_replicate,
        oneLevelOp_pow, oneLevelOp_mulVec, oneLevelOp_mulVec]
      simp only [↓reduceIte, hne, hne.symm]
      have h1 := congrFun hact 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, v₁, v₂] at h1
      calc delta12 ^ k * (matH' 1 0 * u j₁ + matH' 1 1 * (zeta 12 ^ ℓ * u j₂))
          = matH' 1 0 * (delta12 ^ k * u j₁) +
            matH' 1 1 * (zeta 12 ^ ℓ * (delta12 ^ k * u j₂)) := by ring
        _ = (v' : ℂ) := h1
        _ = delta12 * (w₂ : ℂ) := hv'w₂
    have hu₁_mem : ∀ i, delta12 ^ k * u₁ i ∈ cycloInt 12 := fun i => by
      by_cases h1 : i = j₁
      · subst h1; rw [hu₁_j1]; exact mul_mem delta12_mem_cycloInt w₁.2
      · by_cases h2 : i = j₂
        · subst h2; rw [hu₁_j2]; exact mul_mem delta12_mem_cycloInt w₂.2
        · rw [hu₁_off i h1 h2]; exact hu i
    let S' := (S.erase j₁).erase j₂
    have hj₂_in : j₂ ∈ S.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, hj₂⟩
    have hS'card : S'.card = 2 * r := by
      rw [Finset.card_erase_of_mem hj₂_in, Finset.card_erase_of_mem hj₁, hcard]; omega
    have hS'_sub : ∀ i ∈ S', i ∈ S ∧ i ≠ j₁ ∧ i ≠ j₂ := fun i hi => by
      have h2 := Finset.mem_erase.mp hi
      have h1 := Finset.mem_erase.mp h2.2
      exact ⟨h1.2, h1.1, h2.1⟩
    obtain ⟨L₁, hL₁_gen, hL₁_off, hL₁_div⟩ := pair_reduce_finset k target r S' u₁ hS'card hu₁_mem
      (fun i hi => by
        obtain ⟨hiS, h1, h2⟩ := hS'_sub i hi
        have heq : (⟨delta12 ^ k * u₁ i, hu₁_mem i⟩ : cycloInt 12) = ⟨delta12 ^ k * u i, hu i⟩ :=
          Subtype.ext (by change delta12 ^ k * u₁ i = delta12 ^ k * u i; rw [hu₁_off i h1 h2])
        rw [heq]; exact hnotd i hiS)
      (fun i hi => by
        obtain ⟨hiS, h1, h2⟩ := hS'_sub i hi
        have heq : (⟨delta12 ^ k * u₁ i, hu₁_mem i⟩ : cycloInt 12) = ⟨delta12 ^ k * u i, hu i⟩ :=
          Subtype.ext (by change delta12 ^ k * u₁ i = delta12 ^ k * u i; rw [hu₁_off i h1 h2])
        rw [heq]; exact hnorm i hiS)
    refine ⟨L₁ ++ L₀, fun G hG => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rcases List.mem_append.mp hG with h | h
      · exact hL₁_gen G h
      · exact hL₀_gen G h
    · rw [List.prod_append, ← Matrix.mulVec_mulVec]
      have hi' : i ∉ S' := fun h => hi (hS'_sub i h).1
      have h1 : i ≠ j₁ := fun h => hi (h ▸ hj₁)
      have h2 : i ≠ j₂ := fun h => hi (h ▸ hj₂)
      rw [hL₁_off i hi', hu₁_off i h1 h2]
    · rw [List.prod_append, ← Matrix.mulVec_mulVec]
      by_cases h1 : i = j₁
      · subst h1
        have hj₁_not : i ∉ S' := fun h => (hS'_sub i h).2.1 rfl
        rw [hL₁_off i hj₁_not]
        exact ⟨w₁, hu₁_j1⟩
      · by_cases h2 : i = j₂
        · subst h2
          have hj₂_not : i ∉ S' := fun h => (hS'_sub i h).2.2 rfl
          rw [hL₁_off i hj₂_not]
          exact ⟨w₂, hu₁_j2⟩
        · have hi' : i ∈ S' := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hi⟩⟩
          exact hL₁_div i hi'

/-- Section 7.1, Lemma `lem:12thstep`: if `u ∈ ℛ_{12}^m` is a unit vector with `ldeVec u ≥ 1`,
then there exists a sequence of `IsGen12` generators strictly reducing `ldeVec u`. -/
theorem lem_12thstep {m : ℕ} {u : Fin m → ℂ} (hunit : IsUnitVec u)
    (hu : ∀ i, u i ∈ ringR 12) (hlde : 1 ≤ ldeVec u) :
    ∃ L : List (Matrix (Fin m) (Fin m) ℂ),
      (∀ G ∈ L, IsGen12 G) ∧ ldeVec (L.prod *ᵥ u) < ldeVec u := by
  classical
  set k := ldeVec u
  have hk_mem : ∀ i, delta12 ^ k * u i ∈ cycloInt 12 := fun i => delta12_pow_ldeVec_mul_mem hu i
  let v (i : Fin m) : cycloInt 12 := ⟨delta12 ^ k * u i, hk_mem i⟩
  have hsum_norm : ∑ i : Fin m, norm12Elem (v i) = (2 : cycloInt 12) ^ k := by
    apply Subtype.ext
    rw [show ((∑ i : Fin m, norm12Elem (v i) : cycloInt 12) : ℂ) =
        ∑ i : Fin m, (norm12Elem (v i) : ℂ) from map_sum (cycloInt 12).subtype _ _]
    have hterm : ∀ i : Fin m, (norm12Elem (v i) : ℂ) = (2 : ℂ) ^ k * (star (u i) * u i) := by
      intro i
      change star (delta12 ^ k * u i) * (delta12 ^ k * u i) = _
      rw [star_mul, star_pow]
      calc star (u i) * star delta12 ^ k * (delta12 ^ k * u i)
          = (star delta12 * delta12) ^ k * (star (u i) * u i) := by ring
        _ = (2 : ℂ) ^ k * (star (u i) * u i) := by rw [star_delta12_mul_delta12]
    simp_rw [hterm, ← Finset.mul_sum]
    have hu1 : ∑ i : Fin m, star (u i) * u i = 1 := isUnitVec_iff.mp hunit
    rw [hu1, mul_one]
    push_cast; rfl
  let S₁ : Finset (Fin m) := Finset.univ.filter fun i =>
    ¬ CongrMod delta12Elem (v i) 0 ∧ CongrMod 2 (norm12Elem (v i)) 1
  let S₂ : Finset (Fin m) := Finset.univ.filter fun i =>
    ¬ CongrMod delta12Elem (v i) 0 ∧ CongrMod 2 (norm12Elem (v i)) sqrtThreeElem
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have c1 := (Finset.mem_filter.mp h1).2.2
    have c2 := (Finset.mem_filter.mp h2).2.2
    have h1s : CongrMod 2 (1 : cycloInt 12) sqrtThreeElem :=
      congrMod_trans (congrMod_symm c1) c2
    rw [congrMod_iff, show (1 : cycloInt 12) = mkZ12 1 0 0 0 from Subtype.ext (by simp),
      sqrtThreeElem_eq_mkZ12, mkZ12_sub, two_dvd_mkZ12_iff] at h1s
    omega
  -- Prove `2 ∣ S₁.card` and `2 ∣ S₂.card` by taking `∑ norm12Elem (v i) = 2^k` modulo `2`!
  have hmod2 : CongrMod 2 ((S₁.card : cycloInt 12) +
    (S₂.card : cycloInt 12) * sqrtThreeElem) 0 := by
    have h2k : CongrMod 2 ((2 : cycloInt 12) ^ k) 0 := by
      rw [congrMod_zero_iff]
      exact dvd_pow_self 2 (by omega)
    have hdiff : ∀ i : Fin m,
        CongrMod 2 (norm12Elem (v i))
          (if i ∈ S₁ then 1 else if i ∈ S₂ then sqrtThreeElem else 0) := by
      intro i
      by_cases hd : CongrMod delta12Elem (v i) 0
      · have hnot1 : i ∉ S₁ := fun h => (Finset.mem_filter.mp h).2.1 hd
        have hnot2 : i ∉ S₂ := fun h => (Finset.mem_filter.mp h).2.1 hd
        simp only [hnot1, hnot2, ↓reduceIte]
        exact lem_res_part1 (v i) hd
      · rcases lem_res_part2 (v i) hd with h1 | h2
        · have hi1 : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd, h1⟩
          simp only [hi1, ↓reduceIte]; exact h1
        · have hi2 : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd, h2⟩
          have hnot1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi2
          simp only [hnot1, hi2, ↓reduceIte]; exact h2
    have hsum_congr : CongrMod 2 (∑ i : Fin m, norm12Elem (v i))
        (∑ i : Fin m, (if i ∈ S₁ then (1 : cycloInt 12)
          else if i ∈ S₂ then sqrtThreeElem else 0)) := by
      rw [congrMod_iff, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i _ => hdiff i
    have hrhs_eq : (∑ i : Fin m, (if i ∈ S₁ then (1 : cycloInt 12)
        else if i ∈ S₂ then sqrtThreeElem else 0)) =
        (S₁.card : cycloInt 12) + (S₂.card : cycloInt 12) * sqrtThreeElem := by
      have hsplit : ∀ i : Fin m,
          (if i ∈ S₁ then (1 : cycloInt 12) else if i ∈ S₂ then sqrtThreeElem else 0) =
          (if i ∈ S₁ then (1 : cycloInt 12) else 0) +
          (if i ∈ S₂ then sqrtThreeElem else 0) := fun i => by
        by_cases h1 : i ∈ S₁
        · have h2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj h1
          simp [h1, h2]
        · simp [h1]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp [Finset.sum_ite_mem]
    rw [hsum_norm, hrhs_eq] at hsum_congr
    exact congrMod_trans (congrMod_symm hsum_congr) h2k
  have hmk_sum : (S₁.card : cycloInt 12) + (S₂.card : cycloInt 12) * sqrtThreeElem =
      mkZ12 (S₁.card : ℤ) (2 * (S₂.card : ℤ)) 0 (-(S₂.card : ℤ)) := by
    apply Subtype.ext
    rw [sqrtThreeElem_eq_mkZ12]
    change ((S₁.card : ℕ) : ℂ) + ((S₂.card : ℕ) : ℂ) * (mkZ12 0 2 0 (-1) : ℂ) = _
    simp only [mkZ12_coe]; push_cast; ring
  rw [congrMod_zero_iff, hmk_sum, two_dvd_mkZ12_iff] at hmod2
  have hS1_even : ∃ r₁ : ℕ, S₁.card = 2 * r₁ := ⟨S₁.card / 2, by omega⟩
  have hS2_even : ∃ r₂ : ℕ, S₂.card = 2 * r₂ := ⟨S₂.card / 2, by omega⟩
  obtain ⟨r₁, hr₁⟩ := hS1_even
  obtain ⟨r₂, hr₂⟩ := hS2_even
  -- First reduce `S₁`:
  obtain ⟨L₁, hL₁_gen, hL₁_off, hL₁_div⟩ := pair_reduce_finset k 1 r₁ S₁ u hr₁ hk_mem
    (fun i hi => (Finset.mem_filter.mp hi).2.1)
    (fun i hi => (Finset.mem_filter.mp hi).2.2)
  let u₁ := L₁.prod *ᵥ u
  have hu₁_mem : ∀ i, delta12 ^ k * u₁ i ∈ cycloInt 12 := fun i => by
    by_cases hi : i ∈ S₁
    · obtain ⟨w, hw⟩ := hL₁_div i hi
      dsimp only [u₁]
      rw [hw]; exact mul_mem delta12_mem_cycloInt w.2
    · dsimp only [u₁]
      rw [hL₁_off i hi]; exact hk_mem i
  -- Next reduce `S₂` (note `S₂` is disjoint from `S₁`, so `u₁ = u` on `S₂`!):
  obtain ⟨L₂, hL₂_gen, hL₂_off, hL₂_div⟩ := pair_reduce_finset k sqrtThreeElem r₂ S₂ u₁ hr₂ hu₁_mem
    (fun i hi => by
      have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
      have heq : (⟨delta12 ^ k * u₁ i, hu₁_mem i⟩ : cycloInt 12) = v i :=
        Subtype.ext (by
          change delta12 ^ k * (L₁.prod *ᵥ u) i = delta12 ^ k * u i
          rw [hL₁_off i hi1])
      rw [heq]; exact (Finset.mem_filter.mp hi).2.1)
    (fun i hi => by
      have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
      have heq : (⟨delta12 ^ k * u₁ i, hu₁_mem i⟩ : cycloInt 12) = v i :=
        Subtype.ext (by
          change delta12 ^ k * (L₁.prod *ᵥ u) i = delta12 ^ k * u i
          rw [hL₁_off i hi1])
      rw [heq]; exact (Finset.mem_filter.mp hi).2.2)
  refine ⟨L₂ ++ L₁, fun G hG => ?_, ?_⟩
  · rcases List.mem_append.mp hG with h | h
    · exact hL₂_gen G h
    · exact hL₁_gen G h
  · -- Every coordinate of `delta12 ^ (k - 1) * (L₂ ++ L₁).prod *ᵥ u` is in `cycloInt 12`!
    have hle : ldeVec ((L₂ ++ L₁).prod *ᵥ u) ≤ k - 1 := by
      apply ldeVec_le_of_mem
      intro i
      rw [List.prod_append, ← Matrix.mulVec_mulVec]
      have hdiv_all : ∃ w : cycloInt 12, delta12 ^ k * (L₂.prod *ᵥ u₁) i = delta12 * (w : ℂ) := by
        by_cases hi2 : i ∈ S₂
        · exact hL₂_div i hi2
        · rw [hL₂_off i hi2]
          by_cases hi1 : i ∈ S₁
          · exact hL₁_div i hi1
          · dsimp only [u₁]
            rw [hL₁_off i hi1]
            have hdv : CongrMod delta12Elem (v i) 0 := by
              by_contra hnot
              rcases lem_res_part2 (v i) hnot with h1 | h2
              · exact hi1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot, h1⟩)
              · exact hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot, h2⟩)
            rcases hdv with ⟨w, hw⟩
            refine ⟨w, ?_⟩
            have := congrArg Subtype.val hw
            simpa [v, delta12Elem_coe] using this
      obtain ⟨w, hw⟩ := hdiv_all
      have hk1 : delta12 ^ k = delta12 * delta12 ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hlde]
      rw [hk1, mul_assoc] at hw
      have hcancel := mul_left_cancel₀ delta12_ne_zero hw
      rw [hcancel]
      exact w.2
    omega

/-- Section 7.1, Lemma `lem:column`: any unit vector `u ∈ ℛ_{12}^m` can be mapped to any standard
basis vector `e_j` by a sequence of `IsGen12` generators. -/
theorem lem_column {m : ℕ} {u : Fin m → ℂ} (hunit : IsUnitVec u)
    (hu : ∀ i, u i ∈ ringR 12) (j : Fin m) :
    ∃ L : List (Matrix (Fin m) (Fin m) ℂ),
      (∀ G ∈ L, IsGen12 G) ∧ L.prod *ᵥ u = standardBasisVec j := by
  -- Strong induction on `ldeVec u`.
  have hind : ∀ (n : ℕ) (u : Fin m → ℂ),
      IsUnitVec u → (∀ i, u i ∈ ringR 12) → ldeVec u = n →
      ∃ L : List (Matrix (Fin m) (Fin m) ℂ),
        (∀ G ∈ L, IsGen12 G) ∧ L.prod *ᵥ u = standardBasisVec j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hunit hu hlde
      by_cases h0 : n = 0
      · subst h0; exact lem_12thbase hunit hu hlde j
      · obtain ⟨L₁, hL₁_gen, hlt⟩ := lem_12thstep hunit hu (by omega)
        have hL₁_mem := list_prod_isGen12_mem hL₁_gen
        rw [mem_unitaryMatrices_iff] at hL₁_mem
        have hunit₁ : IsUnitVec (L₁.prod *ᵥ u) := unitary_mulVec_isUnitVec hL₁_mem.1 hunit
        have hu₁ : ∀ i, (L₁.prod *ᵥ u) i ∈ ringR 12 := fun i => by
          rw [Matrix.mulVec, dotProduct]
          exact sum_mem fun k _ => mul_mem (hL₁_mem.2 i k) (hu k)
        obtain ⟨L₂, hL₂_gen, hact⟩ :=
          ih (ldeVec (L₁.prod *ᵥ u)) (hlde ▸ hlt) (L₁.prod *ᵥ u) hunit₁ hu₁ rfl
        refine ⟨L₂ ++ L₁, fun G hG => ?_, ?_⟩
        · rcases List.mem_append.mp hG with h | h
          · exact hL₂_gen G h
          · exact hL₁_gen G h
        · rw [List.prod_append, ← Matrix.mulVec_mulVec, hact]
  exact hind (ldeVec u) u hunit hu rfl

/-- Embed an `IsGen12` generator on `Fin m` into `Fin (m + 1)` acting as `1` on coordinate `0`
and as the generator on `Fin.succ` coordinates. -/
private def embedGen12 {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun r s =>
    Fin.cases (Fin.cases 1 (fun _ => 0) s) (fun r' => Fin.cases 0 (fun s' => G r' s') s) r

private theorem embedGen12_isGen12 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℂ} (hG : IsGen12 G) :
    IsGen12 (embedGen12 G) := by
  rcases hG with ⟨j, rfl⟩ | ⟨j, j', hne, rfl⟩ | ⟨j, j', hne, rfl⟩
  · refine Or.inl ⟨j.succ, ?_⟩
    ext r s
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s <;>
      simp [embedGen12, oneLevelOp_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]
  · refine Or.inr (Or.inl ⟨j.succ, j'.succ, Fin.succ_injective _ |>.ne hne, ?_⟩)
    ext r s
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s <;>
      simp [embedGen12, twoLevelOp_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]
  · refine Or.inr (Or.inr ⟨j.succ, j'.succ, Fin.succ_injective _ |>.ne hne, ?_⟩)
    ext r s
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s <;>
      simp [embedGen12, twoLevelOp_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]

private theorem embedGen12_one (m : ℕ) :
    embedGen12 (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext r s
  refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s <;>
    simp [embedGen12, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]

private theorem embedGen12_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    embedGen12 (A * B) = embedGen12 A * embedGen12 B := by
  ext r s
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s <;>
    simp [embedGen12, Matrix.mul_apply]

private theorem embedGen12_list_prod {m : ℕ} (L : List (Matrix (Fin m) (Fin m) ℂ)) :
    (L.map embedGen12).prod = embedGen12 L.prod := by
  induction L with
  | nil => simp [embedGen12_one]
  | cons G L ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, embedGen12_mul]

/-- Section 7.1, Theorem `thm:12th`: a matrix `U` belongs to `U_m(ℛ_{12})` if and only if `U` can
be expressed as a product of one- and two-level operators of types `ζ_{12}`, `X`, and `H'`. -/
theorem thm_12th {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) :
    U ∈ unitaryMatrices (ringR 12) m ↔
      ∃ L : List (Matrix (Fin m) (Fin m) ℂ), (∀ G ∈ L, IsGen12 G) ∧ U = L.prod := by
  constructor
  · intro hU
    induction m with
    | zero =>
      refine ⟨[], fun _ h => absurd h List.not_mem_nil, ?_⟩
      ext i; exact i.elim0
    | succ m ih =>
      -- Reduce column 0 of `U` to `e_0`.
      let col0 : Fin (m + 1) → ℂ := fun i => U i 0
      have hU_mem := mem_unitaryMatrices_iff.mp hU
      have hcol_unit : IsUnitVec col0 := by
        rw [isUnitVec_iff]
        have hUtU : Uᴴ * U = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_mem.1
        have h00 := congrFun (congrFun hUtU 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, col0] using h00
      obtain ⟨L₁, hL₁_gen, hL₁_act⟩ := lem_column hcol_unit (fun i => hU_mem.2 i 0) 0
      let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := L₁.prod * U
      have hM_mem : M ∈ unitaryMatrices (ringR 12) (m + 1) :=
        unitaryMatrices_mul_mem (list_prod_isGen12_mem hL₁_gen) hU
      have hM_col0 : ∀ i : Fin (m + 1), M i 0 = if i = 0 then 1 else 0 := fun i => by
        have hi := congrFun hL₁_act i
        simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, col0, standardBasisVec] using hi
      have hM_row0 : ∀ j : Fin (m + 1), M 0 j = if j = 0 then 1 else 0 := by
        have hMMt : M * Mᴴ = 1 := by
          simpa [star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (mem_unitaryMatrices_iff.mp hM_mem).1
        have h00 := congrFun (congrFun hMMt 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_succ] at h00
        simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq, hM_col0 0, ↓reduceIte,
          star_one, mul_one] at h00
        have hsum0 : ∑ k : Fin m, (M 0 k.succ) * star (M 0 k.succ) = 0 := by
          linear_combination h00
        have hre : ∑ k : Fin m, Complex.normSq (M 0 k.succ) = 0 := by
          have h := congrArg Complex.re hsum0
          rw [Complex.re_sum, Complex.zero_re] at h
          have hre_term : ∀ k : Fin m, (M 0 k.succ * star (M 0 k.succ)).re =
              Complex.normSq (M 0 k.succ) := fun k => by
            rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
          simpa only [hre_term] using h
        have hzero : ∀ k : Fin m, M 0 k.succ = 0 := fun k => by
          have hk0 : Complex.normSq (M 0 k.succ) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hre k
              (Finset.mem_univ k)
          exact Complex.normSq_eq_zero.mp hk0
        intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [hM_col0 0]
        · simp [hzero j', Fin.succ_ne_zero]
      -- Extract the `m × m` lower-right block `U'` of `M`.
      let U' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r s => M r.succ s.succ
      have hM_eq : M = embedGen12 U' := by
        ext r s
        refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s
        · simp [embedGen12, hM_col0 0]
        · simp [embedGen12, hM_row0 s'.succ, Fin.succ_ne_zero]
        · simp [embedGen12, hM_col0 r'.succ, Fin.succ_ne_zero]
        · simp [embedGen12, U']
      have hU'_mem : U' ∈ unitaryMatrices (ringR 12) m := by
        rw [mem_unitaryMatrices_iff]
        refine ⟨?_, fun r s => (mem_unitaryMatrices_iff.mp hM_mem).2 r.succ s.succ⟩
        rw [Matrix.mem_unitaryGroup_iff]
        have hMMt : M * Mᴴ = 1 := by
          simpa [star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (mem_unitaryMatrices_iff.mp hM_mem).1
        ext r s
        have hrs := congrFun (congrFun hMMt r.succ) s.succ
        rw [Matrix.mul_apply, Fin.sum_univ_succ] at hrs
        simp only [Matrix.conjTranspose_apply, hM_col0 r.succ, hM_col0 s.succ, Fin.succ_ne_zero,
          ↓reduceIte, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at hrs
        simpa [U', Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hrs
      obtain ⟨L₂, hL₂_gen, hL₂_eq⟩ := ih U' hU'_mem
      obtain ⟨L₁_inv, hL₁_inv_gen, hL₁_inv_eq⟩ := list_prod_isGen12_conjTranspose hL₁_gen
      refine ⟨L₁_inv ++ L₂.map embedGen12, fun G hG => ?_, ?_⟩
      · rcases List.mem_append.mp hG with h | h
        · exact hL₁_inv_gen G h
        · rcases List.mem_map.mp h with ⟨G₀, hG₀, rfl⟩
          exact embedGen12_isGen12 (hL₂_gen G₀ hG₀)
      · rw [List.prod_append, hL₁_inv_eq, embedGen12_list_prod, ← hL₂_eq, ← hM_eq]
        have hL₁_unit : L₁.prodᴴ * L₁.prod = 1 := by
          simpa [star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff'.mp (mem_unitaryMatrices_iff.mp
              (list_prod_isGen12_mem hL₁_gen)).1
        calc U = 1 * U := (one_mul U).symm
          _ = (L₁.prodᴴ * L₁.prod) * U := by rw [hL₁_unit]
          _ = L₁.prodᴴ * M := by rw [mul_assoc]
  · rintro ⟨L, hL, rfl⟩
    exact list_prod_isGen12_mem hL

/-! ### Section 7.2, Theorem `thm:24th` and Corollary `cor:24catemb` -/

/-- Every `IsGen12` generator on `2^q` dimensions is representable over `𝒢_{24}` with `1`
ancilla. -/
private theorem isGen12_hasExactRep24 {q : ℕ} {G : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ}
    (hG : IsGen12 G) : HasExactRepWithAncillas 24 q 1 G := by
  rcases hG with ⟨j, rfl⟩ | ⟨j, j', hne, rfl⟩ | ⟨j, j', hne, rfl⟩
  · have h12 : zeta 12 = zeta 24 ^ 2 := (zeta_two_mul_sq 12).symm
    rw [h12, ← oneLevelOp_pow, pow_two]
    have h1 := thm_gstwo_oneLevel_zeta (n := 24) (m := q) (by norm_num) (by norm_num) j
    exact hasExactRepWithAncillas_mul h1 h1
  · exact thm_gstwo_twoLevel_X (n := 24) (m := q) (by norm_num) (by norm_num) hne
  · exact thm_gstwo_twoLevel_H' (n := 24) (m := q) (by norm_num) (by norm_num) hne

/-- Section 7.2, Theorem `thm:24th` (2-ancilla synthesis): every `U ∈ U_{2^m}(ℛ_{24})` can be
exactly represented by an `m`-qubit circuit over `𝒢_{24}` using `2` ancillas. -/
theorem thm_24th_two_ancillas {m : ℕ} {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hU : U ∈ unitaryMatrices (ringR 24) (2 ^ m)) :
    HasExactRepWithAncillas 24 m 2 U := by
  let e := prop_cyclocatemb2 3 (by norm_num)
  have hU24 : U ∈ unitaryMatrices (ringR (3 * 2 ^ 3)) (2 ^ m) := by simpa using hU
  have hpsi_mem : e.toFun U ∈ unitaryMatrices (ringR 12) (2 ^ m * 2) := by
    simpa using e.maps_mem hU24
  let W : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
    Matrix.reindex (finCongr (pow_succ 2 m).symm) (finCongr (pow_succ 2 m).symm) (e.toFun U)
  have hW_mem : W ∈ unitaryMatrices (ringR 12) (2 ^ (m + 1)) := by
    rw [mem_unitaryMatrices_iff] at hpsi_mem ⊢
    refine ⟨?_, fun i j => hpsi_mem.2 _ _⟩
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 := Matrix.mem_unitaryGroup_iff.mp hpsi_mem.1
    rw [star_eq_conjTranspose] at h1 ⊢
    simp only [W, Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      h1, Matrix.submatrix_one_equiv]
  obtain ⟨L, hL_gen, hW_eq⟩ := (thm_12th W).mp hW_mem
  have hW_rep : HasExactRepWithAncillas 24 (m + 1) 1 W := by
    rw [hW_eq]
    clear hW_eq hW_mem W
    induction L with
    | nil => exact ⟨[], exactRepWithAncillas_one 24 (m + 1) 1⟩
    | cons G L ih =>
      rw [List.prod_cons]
      exact hasExactRepWithAncillas_mul (ih fun F hF => hL_gen F (List.mem_cons_of_mem G hF))
        (isGen12_hasExactRep24 (hL_gen G List.mem_cons_self))
  -- Apply catalytic circuit lifting (`exactRep_of_catalytic`): `1 + 1 = 2` ancillas!
  refine exactRep_of_catalytic (n := 24) (m := m) (a := 1) (by norm_num) (W := W) ?_ hW_rep
  intro u
  have hcat := e.catalytic_eq hU24 u
  have hW_re : Matrix.reindex (finCongr (pow_succ 2 m)) (finCongr (pow_succ 2 m)) W =
    e.toFun U := by
    ext i j; simp [W]
  have hc_eq : e.catalyst =
      fun i : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta 24 :=
    funext fun i => by simpa [e] using prop_cyclocatemb2_catalyst 3 (by norm_num) i
  rw [hW_re, ← hc_eq]
  exact hcat

/-- Section 7.2, Theorem `thm:24th`: a `2^m × 2^m` matrix `U` can be exactly represented by an
`m`-qubit circuit over `𝒢_{24}` iff `U ∈ U_{2^m}(ℛ_{24})`; furthermore, `2` ancillas suffice. -/
theorem thm_24th {m : ℕ} (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (HasExactRep 24 m U ↔ U ∈ unitaryMatrices (ringR 24) (2 ^ m)) ∧
      (U ∈ unitaryMatrices (ringR 24) (2 ^ m) → HasExactRepWithAncillas 24 m 2 U) :=
  ⟨⟨exactRep_mem_unitaryMatrices (by norm_num) (by norm_num),
    fun hU => ⟨2, thm_24th_two_ancillas hU⟩⟩,
   thm_24th_two_ancillas⟩

/-- Section 7.2, Corollary `cor:24catemb` (`k - 1` ancillas): for `k ≥ 3` and
`U ∈ U_{2^m}(ℛ_{3 · 2^k})`, `U` is exactly representable over `𝒢_{3 · 2^k}` using `k - 1`
ancillas. -/
theorem cor_24catemb_ancillas : ∀ (k : ℕ), 3 ≤ k →
    ∀ (m : ℕ) (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ),
      U ∈ unitaryMatrices (ringR (3 * 2 ^ k)) (2 ^ m) →
      HasExactRepWithAncillas (3 * 2 ^ k) m (k - 1) U
  | 0, hk, _, _, _ => by omega
  | 1, hk, _, _, _ => by omega
  | 2, hk, _, _, _ => by omega
  | 3, _, m, U, hU => thm_24th_two_ancillas (by simpa using hU)
  | k + 4, _, m, U, hU => by
    let e := prop_cyclocatemb2 (k + 4) (by omega)
    have hpsi_mem : e.toFun U ∈ unitaryMatrices (ringR (3 * 2 ^ (k + 3))) (2 ^ m * 2) := by
      simpa using e.maps_mem hU
    let W : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
      Matrix.reindex (finCongr (pow_succ 2 m).symm) (finCongr (pow_succ 2 m).symm) (e.toFun U)
    have hW_mem : W ∈ unitaryMatrices (ringR (3 * 2 ^ (k + 3))) (2 ^ (m + 1)) := by
      rw [mem_unitaryMatrices_iff] at hpsi_mem ⊢
      refine ⟨?_, fun i j => hpsi_mem.2 _ _⟩
      rw [Matrix.mem_unitaryGroup_iff]
      have h1 := Matrix.mem_unitaryGroup_iff.mp hpsi_mem.1
      rw [star_eq_conjTranspose] at h1 ⊢
      simp only [W, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv,
        h1, Matrix.submatrix_one_equiv]
    have hW_ih := cor_24catemb_ancillas (k + 3) (by omega) (m + 1) W hW_mem
    have hdvd : 3 * 2 ^ (k + 3) ∣ 3 * 2 ^ (k + 4) := ⟨2, by ring⟩
    have hne : 3 * 2 ^ (k + 4) ≠ 0 := by positivity
    have hW_lift := hasExactRepWithAncillas_of_dvd hdvd hne hW_ih
    have hanc : (k + 3 - 1) + 1 = (k + 4) - 1 := by omega
    rw [← hanc]
    refine exactRep_of_catalytic hne (W := W) ?_ hW_lift
    intro u
    have hcat := e.catalytic_eq hU u
    have hW_re : Matrix.reindex (finCongr (pow_succ 2 m)) (finCongr (pow_succ 2 m)) W =
      e.toFun U := by
      ext i j; simp [W]
    have hc_eq : e.catalyst =
        fun i : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i =
          0 then 1 else zeta (3 * 2 ^ (k + 4)) :=
      funext fun i => prop_cyclocatemb2_catalyst (k + 4) (by omega) i
    rw [hW_re, ← hc_eq]
    exact hcat

/-- Section 7.2, Corollary `cor:24catemb`: for every `k ≥ 3` and `2^m × 2^m` matrix `U`,
`U` can be exactly represented by an `m`-qubit circuit over `𝒢_{3 · 2^k}` iff
`U ∈ U_{2^m}(ℛ_{3 · 2^k})`; furthermore, `k - 1` ancillas suffice. -/
theorem cor_24catemb {k m : ℕ} (hk : 3 ≤ k) (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (HasExactRep (3 * 2 ^ k) m U ↔ U ∈ unitaryMatrices (ringR (3 * 2 ^ k)) (2 ^ m)) ∧
      (U ∈ unitaryMatrices (ringR (3 * 2 ^ k)) (2 ^ m) →
        HasExactRepWithAncillas (3 * 2 ^ k) m (k - 1) U) := by
  have h8 : 8 ∣ 3 * 2 ^ k := by
    have : 2 ^ 3 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
    exact dvd_mul_of_dvd_right this 3
  have hne : 3 * 2 ^ k ≠ 0 := by positivity
  exact ⟨⟨exactRep_mem_unitaryMatrices h8 hne,
    fun hU => ⟨k - 1, cor_24catemb_ancillas k hk m U hU⟩⟩,
    cor_24catemb_ancillas k hk m U⟩

/-- Non-degenerate joint non-vacuity witness for `thm_12th`: `diag(1, ζ_{12})` is a non-identity
element of `U_2(ℛ_{12})`. -/
theorem thm_12th_witness :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryMatrices (ringR 12) 2 ∧ U ≠ 1 := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, zeta 12]
  refine ⟨U, ?_, fun h => ?_⟩
  · rw [mem_unitaryMatrices_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, fun i j => ?_⟩
    · have hzz : zeta 12 * (starRingEnd ℂ) (zeta 12) = 1 := by
        rw [← RCLike.star_def, conj_zeta_eq_inv (by norm_num),
          mul_inv_cancel₀ (zeta_ne_zero 12)]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Matrix.star_apply, hzz]
    · fin_cases i <;> fin_cases j <;> simp [U, zeta_mem_ringR 12]
  · have h11 : zeta 12 = 1 := by simpa [U] using congrFun (congrFun h 1) 1
    have h6 : zeta 12 ^ 6 = -1 := zeta_two_mul_pow_half (n := 6) (by norm_num)
    rw [h11, one_pow] at h6
    norm_num at h6

/-- Non-degenerate joint non-vacuity witness for `thm_24th` and `cor_24catemb`:
`diag(1, ζ_{24})` is a non-identity element of `U_2(ℛ_{24})`. -/
theorem thm_24th_witness :
    ∃ U : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ,
      U ∈ unitaryMatrices (ringR 24) (2 ^ 1) ∧ U ≠ 1 := by
  let U : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := Matrix.diagonal ![1, zeta 24]
  refine ⟨U, ?_, fun h => ?_⟩
  · rw [mem_unitaryMatrices_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, fun i j => ?_⟩
    · have hzz : zeta 24 * (starRingEnd ℂ) (zeta 24) = 1 := by
        rw [← RCLike.star_def, conj_zeta_eq_inv (by norm_num),
          mul_inv_cancel₀ (zeta_ne_zero 24)]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Matrix.star_apply, hzz]
    · fin_cases i <;> fin_cases j <;> simp [U, zeta_mem_ringR 24]
  · have h11 : zeta 24 = 1 := by simpa [U] using congrFun (congrFun h 1) 1
    have h12 : zeta 24 ^ 12 = -1 := zeta_two_mul_pow_half (n := 12) (by norm_num)
    rw [h11, one_pow] at h12
    norm_num at h12

end Papers.arxiv_2508_14674

end
