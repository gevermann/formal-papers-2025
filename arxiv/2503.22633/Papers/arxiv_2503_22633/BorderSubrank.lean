module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_22633.Minrank

/-!
# Border Subrank Upper Bound for Matrix Multiplication

This module formalizes Section 4.2 and Theorem 1.8 of `arXiv:2503.22633`:
- `restrictsTo3_unitTensor3_of_le`: `U_{r₂} ≥ U_{r₁}` for `r₁ ≤ r₂`;
- `not_degeneratesTo3_matmul_unitTensor3`: if `n * (n - ⌊√(a - 1)⌋) < b` (`a, b ≥ 1`), then
  `M_n` does not degenerate to `U_{a + b - 1}`;
- `theorem_subrank_bound` (Theorem 1.8): `borderSubrank (matmulTensorSq n) ≤ (3 * n * n + 3) / 4`;
- `theorem_subrank_bound_ceil`: `borderSubrank (matmulTensorSq n) ≤ Nat.ceil ((3 / 4 : ℝ) * n ^ 2)`.
-/

public section

namespace Papers.arxiv_2503_22633

/-- Coordinate restriction of unit tensors: `U_{r₂} ≥ U_{r₁}` whenever `r₁ ≤ r₂`. -/
theorem restrictsTo3_unitTensor3_of_le {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    RestrictsTo3 (unitTensor3 r₂) (unitTensor3 r₁) := by
  let A : Matrix (Fin r₁) (Fin r₂) ℂ := Matrix.of fun i i' => if i.1 = i'.1 then 1 else 0
  refine ⟨A, A, A, ?_⟩
  ext i j k
  simp only [map3_apply, unitTensor3_apply, A, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le i.isLt h⟩]
  · rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.isLt h⟩]
    · rw [Finset.sum_eq_single ⟨k.1, lt_of_lt_of_le k.isLt h⟩]
      · simp [Fin.ext_iff]
      · intro k' _ hk'
        simp [show k.1 ≠ k'.1 from fun heq => hk' (Fin.ext heq.symm)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun _ _ => ?_
      simp [show j.1 ≠ j'.1 from fun heq => hj' (Fin.ext heq.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    simp [show i.1 ≠ i'.1 from fun heq => hi' (Fin.ext heq.symm)]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Downward monotonicity of degeneration into unit tensors. -/
theorem degeneratesTo3_unitTensor3_of_le {a b c r₁ r₂ : ℕ} {T : Tensor3 a b c} (h : r₁ ≤ r₂)
    (hdeg : DegeneratesTo3 T (unitTensor3 r₂)) :
    DegeneratesTo3 T (unitTensor3 r₁) :=
  hdeg.trans (.of_restrictsTo3 (restrictsTo3_unitTensor3_of_le h))

/-- Core minrank obstruction against degenerating `M_n` to `U_{a+b-1}` via `P_{a,b}`. -/
theorem not_degeneratesTo3_matmul_unitTensor3 {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlt : n * (n - Nat.sqrt (a - 1)) < b) :
    ¬ DegeneratesTo3 (matmulTensorSq n) (unitTensor3 (a + b - 1)) := by
  intro hdeg
  have hpoly : DegeneratesTo3 (matmulTensorSq n) (polyMulTensor a b) :=
    hdeg.trans (.of_restrictsTo3 (lemma_unit_restricts_polyMul a b))
  have hconc := isConcise3_polyMul ha hb
  have hle := lemma_minrank_degeneration_matmul ha hconc hpoly
  rw [lemma_minrank_polyMul ha hb] at hle
  omega

/-- If `T` does not degenerate to `U_{r + 1}`, then `borderSubrank T ≤ r`. -/
theorem borderSubrank_le_of_not_degeneratesTo3_unitTensor3 {a b c r : ℕ} {T : Tensor3 a b c}
    (hnot : ¬ DegeneratesTo3 T (unitTensor3 (r + 1))) :
    borderSubrank T ≤ r := by
  rw [borderSubrank_eq]
  have h0 : DegeneratesTo3 T (unitTensor3 0) :=
    .of_restrictsTo3 ⟨0, 0, 0, by ext i; exact Fin.elim0 i⟩
  refine csSup_le ⟨0, h0⟩ fun s hs => ?_
  by_contra hlt
  have hle : r + 1 ≤ s := by omega
  exact hnot (degeneratesTo3_unitTensor3_of_le hle hs)

/-- Optimal border subrank upper bound for matrix multiplication
(Theorem 1.8 of `arXiv:2503.22633`): `Q_underline(M_n) ≤ ⌈3/4 · n²⌉`. -/
theorem theorem_subrank_bound (n : ℕ) :
    borderSubrank (matmulTensorSq n) ≤ (3 * n * n + 3) / 4 := by
  refine borderSubrank_le_of_not_degeneratesTo3_unitTensor3 ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · by_cases hm0 : m = 0
    · subst hm0
      have hnot := not_degeneratesTo3_matmul_unitTensor3 (n := 0) (a := 1) (b := 1)
        le_rfl le_rfl (by norm_num)
      simpa using hnot
    · let a := m * m + 1
      let b := 2 * (m * m) + 1
      have hsq : Nat.sqrt (a - 1) = m := by simp [a, Nat.sqrt_eq]
      have hlt : (2 * m) * (2 * m - Nat.sqrt (a - 1)) < b := by
        rw [hsq, show 2 * m - m = m by omega]
        dsimp only [b]
        nlinarith
      have hquot : (3 * (2 * m) * (2 * m) + 3) / 4 = 3 * (m * m) := by
        rw [show 3 * (2 * m) * (2 * m) + 3 = 4 * (3 * (m * m)) + 3 by ring]
        omega
      have hsum : a + b - 1 = (3 * (2 * m) * (2 * m) + 3) / 4 + 1 := by
        rw [hquot]
        dsimp only [a, b]
        omega
      rw [← hsum]
      exact not_degeneratesTo3_matmul_unitTensor3 (by omega) (by omega) hlt
  · let a := m * m + 1
    let b := (2 * m + 1) * (m + 1) + 1
    have hsq : Nat.sqrt (a - 1) = m := by simp [a, Nat.sqrt_eq]
    have hlt : (2 * m + 1) * (2 * m + 1 - Nat.sqrt (a - 1)) < b := by
      rw [hsq, show 2 * m + 1 - m = m + 1 by omega]
      dsimp only [b]
      omega
    have hquot : (3 * (2 * m + 1) * (2 * m + 1) + 3) / 4 = 3 * (m * m) + 3 * m + 1 := by
      rw [show 3 * (2 * m + 1) * (2 * m + 1) + 3 = 4 * (3 * (m * m) + 3 * m + 1) + 2 by ring]
      omega
    have hsum : a + b - 1 = (3 * (2 * m + 1) * (2 * m + 1) + 3) / 4 + 1 := by
      rw [hquot]
      dsimp only [a, b]
      have hb_eq : (2 * m + 1) * (m + 1) = 2 * (m * m) + 3 * m + 1 := by ring
      rw [hb_eq]
      omega
    rw [← hsum]
    exact not_degeneratesTo3_matmul_unitTensor3 (by omega) (by omega) hlt

/-- Ceiling form of Theorem 1.8: `Q_underline(M_n) ≤ Nat.ceil ((3 / 4 : ℝ) * n ^ 2)`. -/
theorem theorem_subrank_bound_ceil (n : ℕ) :
    borderSubrank (matmulTensorSq n) ≤ Nat.ceil ((3 : ℝ) / 4 * (n : ℝ) ^ 2) := by
  have hEq : (3 * n * n + 3) / 4 = Nat.ceil ((3 : ℝ) / 4 * (n : ℝ) ^ 2) := by
    by_cases hn0 : n = 0
    · subst hn0; norm_num
    · symm
      have hpos : (3 * n * n + 3) / 4 ≠ 0 := by
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · have hm : 1 ≤ m := by omega
          have hq : (3 * (2 * m) * (2 * m) + 3) / 4 = 3 * (m * m) := by
            rw [show 3 * (2 * m) * (2 * m) + 3 = 4 * (3 * (m * m)) + 3 by ring]
            omega
          rw [hq]
          nlinarith
        · have hq : (3 * (2 * m + 1) * (2 * m + 1) + 3) / 4 = 3 * (m * m) + 3 * m + 1 := by
            rw [show 3 * (2 * m + 1) * (2 * m + 1) + 3 = 4 * (3 * (m * m) + 3 * m + 1) + 2 by ring]
            omega
          rw [hq]
          omega
      rw [Nat.ceil_eq_iff hpos]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hq : (3 * (2 * m) * (2 * m) + 3) / 4 = 3 * (m * m) := by
          rw [show 3 * (2 * m) * (2 * m) + 3 = 4 * (3 * (m * m)) + 3 by ring]
          omega
        have hm1 : 1 ≤ 3 * (m * m) := by
          have hm : 1 ≤ m := by omega
          nlinarith
        rw [hq, Nat.cast_sub hm1]
        push_cast
        constructor <;> linarith
      · have hq : (3 * (2 * m + 1) * (2 * m + 1) + 3) / 4 = 3 * (m * m) + 3 * m + 1 := by
          rw [show 3 * (2 * m + 1) * (2 * m + 1) + 3 = 4 * (3 * (m * m) + 3 * m + 1) + 2 by ring]
          omega
        rw [hq, Nat.cast_sub (by omega : 1 ≤ 3 * (m * m) + 3 * m + 1)]
        push_cast
        constructor <;> linarith
  rw [← hEq]
  exact theorem_subrank_bound n

end Papers.arxiv_2503_22633
