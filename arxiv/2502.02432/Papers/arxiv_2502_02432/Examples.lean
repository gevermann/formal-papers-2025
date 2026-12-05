module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02432.Defs
public import Papers.arxiv_2502_02432.ModularDefs
public import Papers.arxiv_2502_02432.EisensteinBridge
public import Papers.arxiv_2502_02432.QuasimodularGenera
public import Papers.arxiv_2502_02432.RamanujanTwist

/-!
# Low-Degree Examples for $U_{2k}(q)$ and $\widehat{\mathcal{A}}_k(\tau)$

This module verifies the explicit low-degree formulas from Section 1 of *Some topological genera
and Jacobi forms* (`arXiv:2502.02432`):

1. **Ramanujan's $U_{2k}(q)$ series** (Section 1, lines 473 and 513):
   - $U_0(q) = 1$,
   - $U_2(q) = E_2$,
   - $U_4(q) = \frac{1}{3}(5 E_2^2 - 2 E_4)$,
   - $U_6(q) = \frac{1}{9}(16 E_6 - 42 E_2 E_4 + 35 E_2^3)$.
2. **Quasimodular $\widehat{\mathcal{A}}_k(\tau)$ in terms of $G_{2j}$** (Section 1, lines 443–446):
   - $\widehat{\mathcal{A}}_3(\tau) = \frac{1}{6!}(-G_6 + 15 G_2 G_4 - 15 G_2^3)$,
   - $\widehat{\mathcal{A}}_4(\tau) = \frac{1}{8!}(-G_8 + 28 G_2 G_6 + 35 G_4^2 - 210 G_2^2 G_4 +
     105 G_2^4)$.
3. **Quasimodular $\widehat{\mathcal{A}}_k(\tau)$ in terms of canonical $E_{2j}$ and $-E_{2j}$**
   (Section 1, lines 514 and 522–526):
   - $\widehat{\mathcal{A}}_1(\tau) = \frac{E_2}{24} = -\frac{(-E_2)}{24}$,
   - $\widehat{\mathcal{A}}_2(\tau) = \frac{-2 E_4 + 5 E_2^2}{5760}
     = \frac{2(-E_4) + 5(-E_2)^2}{5760}$,
   - $\widehat{\mathcal{A}}_3(\tau) = \frac{16 E_6 - 42 E_2 E_4 + 35 E_2^3}{2903040}
     = \frac{-16(-E_6) - 42(-E_2)(-E_4) - 35(-E_2)^3}{2903040}$,
   - $\widehat{\mathcal{A}}_4(\tau) = \frac{-144 E_8 + 320 E_2 E_6 + 84 E_4^2 - 420 E_2^2 E_4 +
     175 E_2^4}{1393459200}$,
   - $\widehat{\mathcal{A}}_5(\tau) = \frac{768 E_{10} - 1584 E_2 E_8 - 704 E_4 E_6 +
     1760 E_2^2 E_6 + 924 E_2 E_4^2 - 1540 E_2^3 E_4 + 385 E_2^5}{367873228800}$,
   together with the uniform-sign corollaries in terms of $-E_{2j}(\tau) = \frac{2j}{B_{2j}}
   G_{2j}(\tau)$.

## Main declarations

* `Papers.arxiv_2502_02432.ramanujanU_zero_eq`,
  `Papers.arxiv_2502_02432.ramanujanU_one_eq`,
  `Papers.arxiv_2502_02432.ramanujanU_two_eq`,
  `Papers.arxiv_2502_02432.ramanujanU_three_eq`: explicit canonical $E_{2j}$-polynomial formulas
  for $U_0, U_2, U_4, U_6$.
* `Papers.arxiv_2502_02432.aHatQuasimodular_three_G_eq`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_four_G_eq`: explicit $G_{2j}$-polynomial formulas
  for $\widehat{\mathcal{A}}_3$ and $\widehat{\mathcal{A}}_4$.
* `Papers.arxiv_2502_02432.aHatQuasimodular_one_E_eq`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_two_E_eq`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_three_E_eq`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_four_E_eq`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_five_E_eq`: explicit canonical $E_{2j}$-polynomial
  formulas for $\widehat{\mathcal{A}}_1, \widehat{\mathcal{A}}_2, \widehat{\mathcal{A}}_3,
  \widehat{\mathcal{A}}_4, \widehat{\mathcal{A}}_5$.
* `Papers.arxiv_2502_02432.aHatQuasimodular_one_negE_eq`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_two_negE_eq`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_three_negE_eq`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_four_negE_eq`,
  `Papers.arxiv_2502_02432.aHatQuasimodular_five_negE_eq`: uniform-sign corollaries in terms of
  $-E_{2j}(\tau) = \frac{2j}{B_{2j}} G_{2j}(\tau)$ matching the displayed numerators in Section 1.

## Source correspondence

Corresponds to the two `Example` blocks in Section 1 (lines 436–457 and 510–529) and the
unnumbered display at line 473 (following equation `(1.20)`) of
`GenusJacobi_Revision.tex`.

## Formalization notes

All $E_{2j}$-polynomial formulas in this module are stated on the canonical standard normalized
Eisenstein series `eisensteinE` ($E_{2j}(\tau) = 1 - \frac{4j}{B_{2j}} \sum_{n=1}^\infty
\sigma_{2j-1}(n) q^n = -\frac{2j}{B_{2j}} G_{2j}(\tau)$). With this normalization, Ramanujan's
identities for $U_0, U_2, U_4, U_6$ hold verbatim, while the uniform-sign numerators displayed
for $\widehat{\mathcal{A}}_1, \dots, \widehat{\mathcal{A}}_5$ in Section 1 (lines 514 and 522–526)
correspond to substituting $-E_{2j}(\tau) = \frac{2j}{B_{2j}} G_{2j}(\tau)$ (recorded in
`aHatQuasimodular_{one,two,three,four,five}_negE_eq`; see `Papers.arxiv_2502_02432.Errata` for
the sign discrepancy in equation `(1.20)` and its consequences for Theorem 1.5).
-/

public section

namespace Papers.arxiv_2502_02432

open Complex Finset
open UpperHalfPlane hiding I
open scoped Nat Real UpperHalfPlane

noncomputable section

/-! ### 1. Bernoulli Values and Finite Partition Enumerations for $k \in \{2, 3, 5\}$ -/

private lemma bernoulli_two : bernoulli 2 = 1 / 6 := by
  norm_num [bernoulli_eq_bernoulli'_of_ne_one]

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  norm_num [bernoulli_eq_bernoulli'_of_ne_one]

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_four_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide)] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide)] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 9) (by decide)] at h
  norm_num [Nat.choose] at h
  linarith

private lemma sum_Icc_mul_count_parts {k : ℕ} (μ : k.Partition) :
    ∑ j ∈ Finset.Icc 1 k, j * μ.parts.count j = k := by
  calc ∑ j ∈ Finset.Icc 1 k, j * μ.parts.count j
      = ∑ j ∈ Finset.Icc 1 k, μ.parts.count j • j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
    _ = μ.parts.sum := (Finset.sum_multiset_count_of_subset μ.parts _ fun j hj ↦ by
        rw [Multiset.mem_toFinset] at hj
        exact Finset.mem_Icc.mpr ⟨μ.parts_pos hj, Nat.Partition.le_of_mem_parts hj⟩).symm
    _ = k := μ.parts_sum

private lemma ofSums_parts_eq {k : ℕ} {l : Multiset ℕ} (hl : l.sum = k)
    (hpos : ∀ x ∈ l, x ≠ 0) : (Nat.Partition.ofSums k l hl).parts = l := by
  simp only [Nat.Partition.ofSums, Multiset.filter_eq_self]
  exact hpos

private lemma count_zero_parts_eq_zero {k : ℕ} (ν : k.Partition) : ν.parts.count 0 = 0 :=
  Multiset.count_eq_zero.mpr fun h ↦ Nat.ne_of_gt (ν.parts_pos h) rfl

private def p2_2 : (2 : ℕ).Partition := Nat.Partition.ofSums 2 {2} (by decide)
private def p2_11 : (2 : ℕ).Partition := Nat.Partition.ofSums 2 {1, 1} (by decide)

private lemma p2_2_parts : p2_2.parts = {2} := ofSums_parts_eq _ (by decide)
private lemma p2_11_parts : p2_11.parts = {1, 1} := ofSums_parts_eq _ (by decide)

private def part2Equiv : Fin 2 ≃ (2 : ℕ).Partition where
  toFun := ![p2_2, p2_11]
  invFun μ := if μ.parts.count 2 = 1 then 0 else 1
  left_inv i := by fin_cases i <;> decide
  right_inv μ := by
    have hsum := sum_Icc_mul_count_parts μ
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton] at hsum
    ext j
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj
    · rw [count_zero_parts_eq_zero, count_zero_parts_eq_zero]
    · dsimp only
      split_ifs <;> simp [p2_2_parts, p2_11_parts] <;> omega
    · dsimp only
      split_ifs <;> simp [p2_2_parts, p2_11_parts] <;> omega
    · have hnot : j ∉ μ.parts := fun h ↦ by
        have := Nat.Partition.le_of_mem_parts h
        omega
      dsimp only
      split_ifs <;> simp [Multiset.count_eq_zero_of_notMem hnot, p2_2_parts, p2_11_parts] <;>
        omega

private def p3_3 : (3 : ℕ).Partition := Nat.Partition.ofSums 3 {3} (by decide)
private def p3_21 : (3 : ℕ).Partition := Nat.Partition.ofSums 3 {2, 1} (by decide)
private def p3_111 : (3 : ℕ).Partition := Nat.Partition.ofSums 3 {1, 1, 1} (by decide)

private lemma p3_3_parts : p3_3.parts = {3} := ofSums_parts_eq _ (by decide)
private lemma p3_21_parts : p3_21.parts = {2, 1} := ofSums_parts_eq _ (by decide)
private lemma p3_111_parts : p3_111.parts = {1, 1, 1} := ofSums_parts_eq _ (by decide)

private def part3Equiv : Fin 3 ≃ (3 : ℕ).Partition where
  toFun := ![p3_3, p3_21, p3_111]
  invFun μ := if μ.parts.count 3 = 1 then 0 else if μ.parts.count 2 = 1 then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv μ := by
    have hsum := sum_Icc_mul_count_parts μ
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
    ext j
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with
      rfl | rfl | rfl | rfl | hj
    · rw [count_zero_parts_eq_zero, count_zero_parts_eq_zero]
    · dsimp only
      split_ifs <;> simp [p3_3_parts, p3_21_parts, p3_111_parts] <;> omega
    · dsimp only
      split_ifs <;> simp [p3_3_parts, p3_21_parts, p3_111_parts] <;> omega
    · dsimp only
      split_ifs <;> simp [p3_3_parts, p3_21_parts, p3_111_parts] <;> omega
    · have hnot : j ∉ μ.parts := fun h ↦ by
        have := Nat.Partition.le_of_mem_parts h
        omega
      dsimp only
      split_ifs <;>
        simp [Multiset.count_eq_zero_of_notMem hnot, p3_3_parts, p3_21_parts, p3_111_parts] <;>
        omega

private def p5_5 : (5 : ℕ).Partition := Nat.Partition.ofSums 5 {5} (by decide)
private def p5_41 : (5 : ℕ).Partition := Nat.Partition.ofSums 5 {4, 1} (by decide)
private def p5_32 : (5 : ℕ).Partition := Nat.Partition.ofSums 5 {3, 2} (by decide)
private def p5_311 : (5 : ℕ).Partition := Nat.Partition.ofSums 5 {3, 1, 1} (by decide)
private def p5_221 : (5 : ℕ).Partition := Nat.Partition.ofSums 5 {2, 2, 1} (by decide)
private def p5_2111 : (5 : ℕ).Partition := Nat.Partition.ofSums 5 {2, 1, 1, 1} (by decide)
private def p5_11111 : (5 : ℕ).Partition := Nat.Partition.ofSums 5 {1, 1, 1, 1, 1} (by decide)

private lemma p5_5_parts : p5_5.parts = {5} := ofSums_parts_eq _ (by decide)
private lemma p5_41_parts : p5_41.parts = {4, 1} := ofSums_parts_eq _ (by decide)
private lemma p5_32_parts : p5_32.parts = {3, 2} := ofSums_parts_eq _ (by decide)
private lemma p5_311_parts : p5_311.parts = {3, 1, 1} := ofSums_parts_eq _ (by decide)
private lemma p5_221_parts : p5_221.parts = {2, 2, 1} := ofSums_parts_eq _ (by decide)
private lemma p5_2111_parts : p5_2111.parts = {2, 1, 1, 1} := ofSums_parts_eq _ (by decide)
private lemma p5_11111_parts : p5_11111.parts = {1, 1, 1, 1, 1} := ofSums_parts_eq _ (by decide)

private lemma part5_ext {μ ν : (5 : ℕ).Partition}
    (h1 : μ.parts.count 1 = ν.parts.count 1)
    (h2 : μ.parts.count 2 = ν.parts.count 2)
    (h3 : μ.parts.count 3 = ν.parts.count 3)
    (h4 : μ.parts.count 4 = ν.parts.count 4)
    (h5 : μ.parts.count 5 = ν.parts.count 5) : μ = ν := by
  ext j
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j) with
    rfl | rfl | rfl | rfl | rfl | rfl | hj
  · rw [count_zero_parts_eq_zero, count_zero_parts_eq_zero]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · have hμ : j ∉ μ.parts := fun h ↦ by
      have := Nat.Partition.le_of_mem_parts h
      omega
    have hν : j ∉ ν.parts := fun h ↦ by
      have := Nat.Partition.le_of_mem_parts h
      omega
    rw [Multiset.count_eq_zero_of_notMem hμ, Multiset.count_eq_zero_of_notMem hν]

private def part5Equiv : Fin 7 ≃ (5 : ℕ).Partition where
  toFun := ![p5_5, p5_41, p5_32, p5_311, p5_221, p5_2111, p5_11111]
  invFun μ :=
    if μ.parts.count 5 = 1 then 0
    else if μ.parts.count 4 = 1 then 1
    else if μ.parts.count 3 = 1 then (if μ.parts.count 2 = 1 then 2 else 3)
    else if μ.parts.count 2 = 2 then 4
    else if μ.parts.count 2 = 1 then 5
    else 6
  left_inv i := by fin_cases i <;> decide
  right_inv μ := by
    have hsum := sum_Icc_mul_count_parts μ
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
    dsimp only
    split_ifs <;>
      apply part5_ext <;>
      simp [p5_5_parts, p5_41_parts, p5_32_parts, p5_311_parts,
        p5_221_parts, p5_2111_parts, p5_11111_parts] <;>
      omega

private lemma prod_Icc_one_two {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 2, f j = f 1 * f 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_insert (by decide),
    Finset.prod_singleton]

private lemma prod_Icc_one_three {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 3, f j = f 1 * f 2 * f 3 := by
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, ← mul_assoc]

private lemma prod_Icc_one_five {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 5, f j = f 1 * f 2 * f 3 * f 4 * f 5 := by
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, ← mul_assoc, ← mul_assoc, ← mul_assoc]

private lemma phiU_p5_5 : phiU p5_5 = 768 / 367873228800 := by
  simp only [phiU_def, prod_Icc_one_five, TauCeti.partMultiplicity_eq_count, p5_5_parts]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq, bernoulli_ten_eq]
  norm_num [Nat.factorial]

private lemma phiU_p5_41 : phiU p5_41 = -1584 / 367873228800 := by
  simp only [phiU_def, prod_Icc_one_five, TauCeti.partMultiplicity_eq_count, p5_41_parts]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq, bernoulli_ten_eq]
  norm_num [Nat.factorial]

private lemma phiU_p5_32 : phiU p5_32 = -704 / 367873228800 := by
  simp only [phiU_def, prod_Icc_one_five, TauCeti.partMultiplicity_eq_count, p5_32_parts]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq, bernoulli_ten_eq]
  norm_num [Nat.factorial]

private lemma phiU_p5_311 : phiU p5_311 = 1760 / 367873228800 := by
  simp only [phiU_def, prod_Icc_one_five, TauCeti.partMultiplicity_eq_count, p5_311_parts]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq, bernoulli_ten_eq]
  norm_num [Nat.factorial]

private lemma phiU_p5_221 : phiU p5_221 = 924 / 367873228800 := by
  simp only [phiU_def, prod_Icc_one_five, TauCeti.partMultiplicity_eq_count, p5_221_parts]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq, bernoulli_ten_eq]
  norm_num [Nat.factorial]

private lemma phiU_p5_2111 : phiU p5_2111 = -1540 / 367873228800 := by
  simp only [phiU_def, prod_Icc_one_five, TauCeti.partMultiplicity_eq_count, p5_2111_parts]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq, bernoulli_ten_eq]
  norm_num [Nat.factorial]

private lemma phiU_p5_11111 : phiU p5_11111 = 385 / 367873228800 := by
  simp only [phiU_def, prod_Icc_one_five, TauCeti.partMultiplicity_eq_count, p5_11111_parts]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq, bernoulli_ten_eq]
  norm_num [Nat.factorial]

/-! ### 2. Ramanujan's $U_{2k}(q)$ Examples ($k \in \{0, 1, 2, 3\}$) -/

/-- Zeroth Ramanujan series $U_0(q) = 1$. -/
theorem ramanujanU_zero_eq (q : ℂ)
    (hq : ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2) ≠ 0) :
    ramanujanU 0 q = 1 := by
  simp [ramanujanU_def, div_self hq]

/-- First Ramanujan series $U_2(q) = E_2(\tau)$. -/
theorem ramanujanU_one_eq (τ : ℍ) :
    ramanujanU 1 (cexp (2 * π * Complex.I * (τ : ℂ))) = eisensteinE 1 τ := by
  rw [thm_1_5_ramanujanU_eq 1 le_rfl τ, partitionTraceE_of_pos _ le_rfl τ,
    Fintype.sum_unique, phiU_def, partitionEisensteinE_def, Finset.Icc_self,
    Finset.prod_singleton, Finset.prod_singleton]
  have hpart : (default : (1 : ℕ).Partition) = Nat.Partition.indiscrete 1 := Subsingleton.elim _ _
  simp only [hpart, TauCeti.partMultiplicity_eq_count, Nat.Partition.indiscrete_parts one_ne_zero,
    Multiset.count_singleton_self, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one,
    Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  rw [bernoulli_two]
  norm_num [Nat.factorial]
  ring

/-- Second Ramanujan series $U_4(q) = \frac{1}{3}(5 E_2(\tau)^2 - 2 E_4(\tau))$. -/
theorem ramanujanU_two_eq (τ : ℍ) :
    ramanujanU 2 (cexp (2 * π * Complex.I * (τ : ℂ))) =
      1 / 3 * (5 * (eisensteinE 1 τ) ^ 2 - 2 * eisensteinE 2 τ) := by
  rw [thm_1_5_ramanujanU_eq 2 (by decide) τ, partitionTraceE_of_pos _ (by decide) τ,
    Fintype.sum_equiv part2Equiv.symm _
      (fun i ↦ (phiU (part2Equiv i) : ℂ) * partitionEisensteinE (part2Equiv i) τ)
      (fun μ ↦ by simp),
    Fin.sum_univ_two]
  simp only [part2Equiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    phiU_def, partitionEisensteinE_def, prod_Icc_one_two, TauCeti.partMultiplicity_eq_count,
    p2_2_parts, p2_11_parts]
  rw [bernoulli_two, bernoulli_four_eq]
  norm_num [Nat.factorial]
  ring

/-- Third Ramanujan series
$U_6(q) = \frac{1}{9}(16 E_6(\tau) - 42 E_2(\tau) E_4(\tau) + 35 E_2(\tau)^3)$. -/
theorem ramanujanU_three_eq (τ : ℍ) :
    ramanujanU 3 (cexp (2 * π * Complex.I * (τ : ℂ))) =
      1 / 9 * (16 * eisensteinE 3 τ -
        42 * eisensteinE 1 τ * eisensteinE 2 τ +
        35 * (eisensteinE 1 τ) ^ 3) := by
  rw [thm_1_5_ramanujanU_eq 3 (by decide) τ, partitionTraceE_of_pos _ (by decide) τ,
    Fintype.sum_equiv part3Equiv.symm _
      (fun i ↦ (phiU (part3Equiv i) : ℂ) * partitionEisensteinE (part3Equiv i) τ)
      (fun μ ↦ by simp),
    Fin.sum_univ_three]
  simp only [part3Equiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, phiU_def, partitionEisensteinE_def, prod_Icc_one_three,
    TauCeti.partMultiplicity_eq_count, p3_3_parts, p3_21_parts, p3_111_parts]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq]
  norm_num [Nat.factorial]
  ring

/-! ### 3. Quasimodular $\widehat{\mathcal{A}}_k(\tau)$ Examples in $G_{2j}$ and $E_{2j}$ -/

/-- Third quasimodular $\widehat{A}$-genus in terms of $G_{2j}$:
$\widehat{\mathcal{A}}_3(\tau) = \frac{1}{6!}(-G_6 + 15 G_2 G_4 - 15 G_2^3)$. -/
theorem aHatQuasimodular_three_G_eq (τ : ℍ) :
    aHatQuasimodular 3 τ =
      1 / 720 * (-eisensteinG 3 τ + 15 * eisensteinG 1 τ * eisensteinG 2 τ -
        15 * (eisensteinG 1 τ) ^ 3) :=
  aHatQuasimodular_three_eq τ

/-- Fourth quasimodular $\widehat{A}$-genus in terms of $G_{2j}$:
$\widehat{\mathcal{A}}_4(\tau) = \frac{1}{8!}(-G_8 + 28 G_2 G_6 + 35 G_4^2 - 210 G_2^2 G_4 +
105 G_2^4)$. -/
theorem aHatQuasimodular_four_G_eq (τ : ℍ) :
    aHatQuasimodular 4 τ =
      1 / 40320 * (-eisensteinG 4 τ + 28 * eisensteinG 1 τ * eisensteinG 3 τ +
        35 * (eisensteinG 2 τ) ^ 2 - 210 * (eisensteinG 1 τ) ^ 2 * eisensteinG 2 τ +
        105 * (eisensteinG 1 τ) ^ 4) :=
  aHatQuasimodular_four_eq τ

/-- First quasimodular $\widehat{A}$-genus in terms of canonical $E_2$:
$\widehat{\mathcal{A}}_1(\tau) = \frac{E_2(\tau)}{24}$. -/
theorem aHatQuasimodular_one_E_eq (τ : ℍ) :
    aHatQuasimodular 1 τ = eisensteinE 1 τ / 24 := by
  rw [thm_1_5_aHat_eq_div_ramanujanU 1 le_rfl τ, ramanujanU_one_eq τ]
  norm_num [Nat.factorial]

/-- Second quasimodular $\widehat{A}$-genus in terms of canonical $E_{2j}$:
$\widehat{\mathcal{A}}_2(\tau) = \frac{-2 E_4(\tau) + 5 E_2(\tau)^2}{5760}$. -/
theorem aHatQuasimodular_two_E_eq (τ : ℍ) :
    aHatQuasimodular 2 τ =
      (-2 * eisensteinE 2 τ + 5 * (eisensteinE 1 τ) ^ 2) / 5760 := by
  rw [thm_1_5_aHat_eq_div_ramanujanU 2 (by decide) τ, ramanujanU_two_eq τ]
  norm_num [Nat.factorial]
  ring

/-- Third quasimodular $\widehat{A}$-genus in terms of canonical $E_{2j}$:
$\widehat{\mathcal{A}}_3(\tau) = \frac{16 E_6(\tau) - 42 E_2(\tau) E_4(\tau) +
35 E_2(\tau)^3}{2903040}$. -/
theorem aHatQuasimodular_three_E_eq (τ : ℍ) :
    aHatQuasimodular 3 τ =
      (16 * eisensteinE 3 τ - 42 * eisensteinE 1 τ * eisensteinE 2 τ +
        35 * (eisensteinE 1 τ) ^ 3) / 2903040 := by
  rw [thm_1_5_aHat_eq_div_ramanujanU 3 (by decide) τ, ramanujanU_three_eq τ]
  norm_num [Nat.factorial]
  ring

/-- Fourth quasimodular $\widehat{A}$-genus in terms of canonical $E_{2j}$:
$\widehat{\mathcal{A}}_4(\tau) = \frac{-144 E_8(\tau) + 320 E_2(\tau) E_6(\tau) +
84 E_4(\tau)^2 - 420 E_2(\tau)^2 E_4(\tau) + 175 E_2(\tau)^4}{1393459200}$. -/
theorem aHatQuasimodular_four_E_eq (τ : ℍ) :
    aHatQuasimodular 4 τ =
      (-144 * eisensteinE 4 τ + 320 * eisensteinE 1 τ * eisensteinE 3 τ +
        84 * (eisensteinE 2 τ) ^ 2 - 420 * (eisensteinE 1 τ) ^ 2 * eisensteinE 2 τ +
        175 * (eisensteinE 1 τ) ^ 4) / 1393459200 := by
  rw [aHatQuasimodular_four_G_eq,
    eisensteinG_eq_neg_bernoulli_div_mul_eisensteinE (j := 1) le_rfl,
    eisensteinG_eq_neg_bernoulli_div_mul_eisensteinE (j := 2) (by decide),
    eisensteinG_eq_neg_bernoulli_div_mul_eisensteinE (j := 3) (by decide),
    eisensteinG_eq_neg_bernoulli_div_mul_eisensteinE (j := 4) (by decide),
    bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq]
  norm_num
  ring

/-- Fifth quasimodular $\widehat{A}$-genus in terms of canonical $E_{2j}$:
$\widehat{\mathcal{A}}_5(\tau) = \frac{768 E_{10}(\tau) - 1584 E_2(\tau) E_8(\tau) -
704 E_4(\tau) E_6(\tau) + 1760 E_2(\tau)^2 E_6(\tau) + 924 E_2(\tau) E_4(\tau)^2 -
1540 E_2(\tau)^3 E_4(\tau) + 385 E_2(\tau)^5}{367873228800}$. -/
theorem aHatQuasimodular_five_E_eq (τ : ℍ) :
    aHatQuasimodular 5 τ =
      (768 * eisensteinE 5 τ - 1584 * eisensteinE 1 τ * eisensteinE 4 τ -
        704 * eisensteinE 2 τ * eisensteinE 3 τ +
        1760 * (eisensteinE 1 τ) ^ 2 * eisensteinE 3 τ +
        924 * eisensteinE 1 τ * (eisensteinE 2 τ) ^ 2 -
        1540 * (eisensteinE 1 τ) ^ 3 * eisensteinE 2 τ +
        385 * (eisensteinE 1 τ) ^ 5) / 367873228800 := by
  rw [thm_1_5_aHat_eq_partitionTraceE 5 (by decide) τ, partitionTraceE_of_pos _ (by decide) τ,
    Fintype.sum_equiv part5Equiv.symm _
      (fun i ↦ (phiU (part5Equiv i) : ℂ) * partitionEisensteinE (part5Equiv i) τ)
      (fun μ ↦ by simp),
    Fin.sum_univ_seven]
  simp only [part5Equiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, phiU_p5_5, phiU_p5_41, phiU_p5_32, phiU_p5_311, phiU_p5_221,
    phiU_p5_2111, phiU_p5_11111, partitionEisensteinE_def, prod_Icc_one_five,
    TauCeti.partMultiplicity_eq_count, p5_5_parts, p5_41_parts, p5_32_parts, p5_311_parts,
    p5_221_parts, p5_2111_parts, p5_11111_parts]
  norm_num
  ring

/-! ### 4. Uniform-Sign Corollaries in Terms of $-E_{2j}(\tau) = \frac{2j}{B_{2j}} G_{2j}(\tau)$ -/

/-- First quasimodular $\widehat{A}$-genus in terms of $-E_2(\tau)$:
$\widehat{\mathcal{A}}_1(\tau) = -\frac{(-E_2(\tau))}{24}$. -/
theorem aHatQuasimodular_one_negE_eq (τ : ℍ) :
    aHatQuasimodular 1 τ = -(-eisensteinE 1 τ) / 24 := by
  rw [aHatQuasimodular_one_E_eq]
  ring

/-- Second quasimodular $\widehat{A}$-genus in terms of $-E_{2j}(\tau)$:
$\widehat{\mathcal{A}}_2(\tau) = \frac{2(-E_4(\tau)) + 5(-E_2(\tau))^2}{5760}$. -/
theorem aHatQuasimodular_two_negE_eq (τ : ℍ) :
    aHatQuasimodular 2 τ =
      (2 * (-eisensteinE 2 τ) + 5 * (-eisensteinE 1 τ) ^ 2) / 5760 := by
  rw [aHatQuasimodular_two_E_eq]
  ring

/-- Third quasimodular $\widehat{A}$-genus in terms of $-E_{2j}(\tau)$:
$\widehat{\mathcal{A}}_3(\tau) = \frac{-16(-E_6(\tau)) - 42(-E_2(\tau))(-E_4(\tau)) -
35(-E_2(\tau))^3}{2903040}$. -/
theorem aHatQuasimodular_three_negE_eq (τ : ℍ) :
    aHatQuasimodular 3 τ =
      (-16 * (-eisensteinE 3 τ) - 42 * (-eisensteinE 1 τ) * (-eisensteinE 2 τ) -
        35 * (-eisensteinE 1 τ) ^ 3) / 2903040 := by
  rw [aHatQuasimodular_three_E_eq]
  ring

/-- Fourth quasimodular $\widehat{A}$-genus in terms of $-E_{2j}(\tau)$:
$\widehat{\mathcal{A}}_4(\tau) = \frac{144(-E_8(\tau)) + 320(-E_2(\tau))(-E_6(\tau)) +
84(-E_4(\tau))^2 + 420(-E_2(\tau))^2(-E_4(\tau)) + 175(-E_2(\tau))^4}{1393459200}$. -/
theorem aHatQuasimodular_four_negE_eq (τ : ℍ) :
    aHatQuasimodular 4 τ =
      (144 * (-eisensteinE 4 τ) + 320 * (-eisensteinE 1 τ) * (-eisensteinE 3 τ) +
        84 * (-eisensteinE 2 τ) ^ 2 + 420 * (-eisensteinE 1 τ) ^ 2 * (-eisensteinE 2 τ) +
        175 * (-eisensteinE 1 τ) ^ 4) / 1393459200 := by
  rw [aHatQuasimodular_four_E_eq]
  ring

/-- Fifth quasimodular $\widehat{A}$-genus in terms of $-E_{2j}(\tau)$:
$\widehat{\mathcal{A}}_5(\tau) = \frac{-768(-E_{10}(\tau)) - 1584(-E_2(\tau))(-E_8(\tau)) -
704(-E_4(\tau))(-E_6(\tau)) - 1760(-E_2(\tau))^2(-E_6(\tau)) -
924(-E_2(\tau))(-E_4(\tau))^2 - 1540(-E_2(\tau))^3(-E_4(\tau)) -
385(-E_2(\tau))^5}{367873228800}$. -/
theorem aHatQuasimodular_five_negE_eq (τ : ℍ) :
    aHatQuasimodular 5 τ =
      (-768 * (-eisensteinE 5 τ) - 1584 * (-eisensteinE 1 τ) * (-eisensteinE 4 τ) -
        704 * (-eisensteinE 2 τ) * (-eisensteinE 3 τ) -
        1760 * (-eisensteinE 1 τ) ^ 2 * (-eisensteinE 3 τ) -
        924 * (-eisensteinE 1 τ) * (-eisensteinE 2 τ) ^ 2 -
        1540 * (-eisensteinE 1 τ) ^ 3 * (-eisensteinE 2 τ) -
        385 * (-eisensteinE 1 τ) ^ 5) / 367873228800 := by
  rw [aHatQuasimodular_five_E_eq]
  ring

end

end Papers.arxiv_2502_02432

end
