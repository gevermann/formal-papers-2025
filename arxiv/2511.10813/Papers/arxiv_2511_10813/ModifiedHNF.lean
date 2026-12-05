module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Eng, Timothy Harris, Mike Krebs,
   Mason Meeks, Claudia Maria Schmidt, "Four plane unit vectors generate a $3$-colorable graph",
   arXiv:2511.10813, https://arxiv.org/abs/2511.10813. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10813.ColoringTools

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified Hermite Normal Form and Chromatic Number Classification

Modified Hermite normal form reduction (`exists_modifiedHNF`), Theorem 4.6
(`hasLoops_iff_of_isModifiedHNF`, `chromaticNumber_eq_two_of_isModifiedHNF`, `IsExceptionalMHNF`,
`chromaticNumber_eq_four_of_isExceptionalMHNF`), non-exceptional $3$-colorability for
$y_{11} \ge 2$, and Lemma 4.8 (`three_divisible_row_lemma`) for `arXiv:2511.10813`.
Errata: cases `(iii)` and `(iv)` use `-1 - 3k` and `-1 + 3k` with `k ≥ 1`, `(k, a) ≠ (1, ±1)`.
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-! ### Elementary Helpers, Rank, and Zero-Row/Col Preservation -/

private theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
private theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
private theorem zmod3_mul_eq_zero {x y : ZMod 3} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl <;>
    revert h <;> decide
private theorem zmod3_zero_or_pm {a b : ZMod 3} (h : ¬(a = b ∨ a = -b)) :
    (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    revert h <;> decide
private theorem zmod3_pm_of_ne_zero {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    a = b ∨ a = -b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    first | exact absurd rfl ha | exact absurd rfl hb | decide

private theorem swap12_eval : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧
    Equiv.swap (1 : Fin 3) 2 1 = 2 ∧ Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
private theorem swap02_eval : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧
    Equiv.swap (0 : Fin 3) 2 1 = 1 ∧ Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
private theorem swap01_eval : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧
    Equiv.swap (0 : Fin 3) 1 1 = 0 ∧ Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide

private theorem hasNoZeroRows_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    HasNoZeroRows (M * U) ↔ HasNoZeroRows M := by
  have hfwd : ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : Matrix (Fin r) (Fin r) ℤ),
      HasNoZeroRows (A * B) → HasNoZeroRows A := fun A B hAB i ↦ by
    obtain ⟨j, hj⟩ := (hasNoZeroRows_iff _).mp hAB i; by_contra! hA; apply hj
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k, zero_mul]
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  exact ⟨hfwd M U, fun hM ↦ hfwd (M * U) V (by rwa [Matrix.mul_assoc, hUV, Matrix.mul_one])⟩

private theorem hasNoZeroCols_signedPerm_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P) :
    HasNoZeroCols (P * M) ↔ HasNoZeroCols M := by
  have hmul {Q : Matrix (Fin m) (Fin m) ℤ} {N : Matrix (Fin m) (Fin r) ℤ}
      (hQ : IsSignedPermMatrix Q) (hN : HasNoZeroCols N) : HasNoZeroCols (Q * N) := fun j ↦ by
    rcases (isSignedPermMatrix_iff Q).mp hQ with ⟨σ, ε, hε, rfl⟩
    obtain ⟨i, hi⟩ := (hasNoZeroCols_iff N).mp hN j; refine ⟨σ.symm i, ?_⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Equiv.apply_symm_apply]
    rcases hε (σ.symm i) with hs | hs <;> simp [hs, hi]
  exact ⟨fun h ↦ by simpa [← Matrix.mul_assoc, hP.transpose_mul_self] using hmul hP.transpose h,
    hmul hP⟩

private theorem rank_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    Matrix.rank ((M * U).map (Int.castRingHom ℚ)) = Matrix.rank (M.map (Int.castRingHom ℚ)) := by
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  refine le_antisymm (by rw [Matrix.map_mul]; exact Matrix.rank_mul_le_left _ _) ?_
  nth_rw 1 [← Matrix.mul_one M, ← hUV, ← Matrix.mul_assoc, Matrix.map_mul]
  exact Matrix.rank_mul_le_left _ _

private theorem rank_signedPerm_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P) :
    Matrix.rank ((P * M).map (Int.castRingHom ℚ)) = Matrix.rank (M.map (Int.castRingHom ℚ)) := by
  refine le_antisymm (by rw [Matrix.map_mul]; exact Matrix.rank_mul_le_right _ _) ?_
  nth_rw 1 [← Matrix.one_mul M, ← hP.transpose_mul_self, Matrix.mul_assoc, Matrix.map_mul]
  exact Matrix.rank_mul_le_right _ _

private theorem hasNoZeroCols_of_rank_eq_two {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    (hrank : Matrix.rank (M.map (Int.castRingHom ℚ)) = 2) : HasNoZeroCols M := by
  rw [hasNoZeroCols_iff]; intro j₀; by_contra! hzero
  let MQ := M.map (Int.castRingHom ℚ)
  have hcol0 : Matrix.col MQ j₀ = 0 := by ext i; simp [MQ, hzero i]
  have hfin : Matrix.rank MQ ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    let j₁ : Fin 2 := 1 - j₀
    have hsp : Submodule.span ℚ (Set.range MQ.col) ≤ Submodule.span ℚ {MQ.col j₁} := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j <;> fin_cases j₀ <;>
        first | (rw [hcol0]; exact Submodule.zero_mem _) | exact Submodule.subset_span rfl
    exact (Submodule.finrank_mono hsp).trans
      ((finrank_span_le_card _).trans (by rw [Set.toFinset_singleton, Finset.card_singleton]))
  change Matrix.rank MQ = 2 at hrank; omega

private theorem exists_unimodular_row_gcd {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin 2) ℤ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnimodular U ∧ (M * U) 0 0 = (Int.gcd (M 0 0) (M 0 1) : ℤ) ∧ (M * U) 0 1 = 0 := by
  set x : ℤ := M 0 0; set y : ℤ := M 0 1
  by_cases hxy : x = 0 ∧ y = 0
  · exact ⟨1, isUnimodular_one 2, by simp [hxy.1, hxy.2, x, y], by simp [hxy.2, y]⟩
  · let g : ℤ := (Int.gcd x y : ℤ)
    have hg_pos : 0 < g := Int.natCast_pos.mpr <| (not_and_or.mp hxy).elim
      (Int.gcd_pos_of_ne_zero_left y) (Int.gcd_pos_of_ne_zero_right x)
    have hbez : g = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
    have hx : (x / g) * g = x := Int.ediv_mul_cancel (Int.gcd_dvd_left x y)
    have hy : (y / g) * g = y := Int.ediv_mul_cancel (Int.gcd_dvd_right x y)
    let U : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of ![![Int.gcdA x y, -(y / g)], ![Int.gcdB x y, x / g]]
    have hdet : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := mul_right_cancel₀ (ne_of_gt hg_pos) <| by
      calc (U 0 0 * U 1 1 - U 0 1 * U 1 0) * g
            = (x / g * g) * Int.gcdA x y + (y / g * g) * Int.gcdB x y := by simp [U]; ring
        _ = 1 * g := by rw [hx, hy, ← hbez, one_mul]
    refine ⟨U, (isUnimodular_fin2_iff U).mpr (Or.inl hdet), ?_, ?_⟩ <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, U, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact hbez.symm
    · change x * -(y / g) + y * (x / g) = 0; linear_combination (y / g) * hx - (x / g) * hy

private theorem gcd_pos_of_row0_nonzero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) : 0 < (Int.gcd (M 0 0) (M 0 1) : ℤ) := by
  obtain ⟨j, hj⟩ := (hasNoZeroRows_iff M).mp hrows 0; rcases fin2_cases j with rfl | rfl <;>
    exact Int.natCast_pos.mpr (by first
      | exact Int.gcd_pos_of_ne_zero_left _ hj | exact Int.gcd_pos_of_ne_zero_right _ hj)

/-! ### Reduction to Modified Hermite Normal Form -/

private theorem exists_col1_sign (N : Matrix (Fin 3) (Fin 2) ℤ) (h01 : N 0 1 = 0)
    (habs : |N 1 1| ≤ |N 2 1|) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, IsUnimodular U ∧
      (N * U) 0 0 = N 0 0 ∧ (N * U) 0 1 = 0 ∧ 0 ≤ (N * U) 2 1 ∧ |(N * U) 1 1| ≤ (N * U) 2 1 ∧
      (N 1 1 ≡ N 2 1 [ZMOD 3] → (N * U) 1 1 ≡ (N * U) 2 1 [ZMOD 3]) ∧
      ((N 1 1 ≠ 0 ∨ N 2 1 ≠ 0) → 1 ≤ (N * U) 2 1) := by
  by_cases hnn : 0 ≤ N 2 1
  · have hbd : |N 1 1| ≤ N 2 1 := by rwa [abs_of_nonneg hnn] at habs
    exact ⟨1, isUnimodular_one 2, by simp, by simp [h01], by simpa using hnn,
      by simpa using hbd, fun hm ↦ by simpa using hm, fun hne ↦ by
        rw [Matrix.mul_one]; rcases hne with h1 | h2 <;> [have := abs_pos.mpr h1; skip] <;> omega⟩
  · have hlt := lt_of_not_ge hnn
    have h21 : (N * negColMatrix (1 : Fin 2)) 2 1 = -N 2 1 := by simp
    have hbd : |N 1 1| ≤ -N 2 1 := by rwa [abs_of_neg hlt] at habs
    refine ⟨negColMatrix 1, isUnimodular_negColMatrix 1, by simp, by simp [h01],
      by rw [h21]; omega, by simpa [abs_neg] using hbd, fun hm ↦ by simpa using hm.neg,
      fun hne ↦ by rw [h21]; rcases hne with h1 | h2 <;> [have := abs_pos.mpr h1; skip] <;> omega⟩

private theorem exists_col1_ordered (M : Matrix (Fin 3) (Fin 2) ℤ) (htopr : M 0 1 = 0) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ (P 0 0 = 1 ∧ P 0 1 = 0 ∧ P 0 2 = 0) ∧ IsUnimodular U ∧
      (P * M * U) 0 0 = M 0 0 ∧ (P * M * U) 0 1 = 0 ∧
      0 ≤ (P * M * U) 2 1 ∧ |(P * M * U) 1 1| ≤ (P * M * U) 2 1 ∧
      (M 1 1 ≡ M 2 1 [ZMOD 3] → (P * M * U) 1 1 ≡ (P * M * U) 2 1 [ZMOD 3]) ∧
      ((M 1 1 ≠ 0 ∨ M 2 1 ≠ 0) → 1 ≤ (P * M * U) 2 1) := by
  by_cases hle : |M 1 1| ≤ |M 2 1|
  · obtain ⟨U, hU, h00, h01, h21, habs, hmod, hpos⟩ := exists_col1_sign M htopr hle
    exact ⟨1, U, isSignedPermMatrix_one 3, ⟨rfl, rfl, rfl⟩, hU, by simpa using h00,
      by simpa using h01, by simpa using h21, by simpa using habs,
      fun hm ↦ by simpa using hmod hm, fun hne ↦ by simpa using hpos hne⟩
  · let P := swapRowMatrix (1 : Fin 3) 2
    have hR : P 0 0 = 1 ∧ P 0 1 = 0 ∧ P 0 2 = 0 := by
      have h := swapRowMatrix_mul_apply (1 : Fin 3) 2 (1 : Matrix (Fin 3) (Fin 3) ℤ) 0
      simp only [Matrix.mul_one, Matrix.one_apply] at h
      refine ⟨?_, ?_, ?_⟩ <;> dsimp [P] <;> rw [h] <;> decide
    have hpm00 : (P * M) 0 0 = M 0 0 := by dsimp [P]; rw [swapRowMatrix_mul_apply, swap12_eval.1]
    have hpm01 : (P * M) 0 1 = 0 := by
      dsimp [P]; rw [swapRowMatrix_mul_apply, swap12_eval.1, htopr]
    have hpm1 : (P * M) 1 1 = M 2 1 := by dsimp [P]; rw [swapRowMatrix_mul_apply, swap12_eval.2.1]
    have hpm2 : (P * M) 2 1 = M 1 1 := by dsimp [P]; rw [swapRowMatrix_mul_apply, swap12_eval.2.2]
    obtain ⟨U, hU, h00, h01, h21, habs, hmod, hpos⟩ :=
      exists_col1_sign (P * M) hpm01 (by rw [hpm1, hpm2]; omega)
    exact ⟨P, U, isSignedPermMatrix_swapRowMatrix 1 2, hR, hU, h00.trans hpm00, h01, h21, habs,
      fun hm ↦ hmod (by rw [hpm1, hpm2]; exact hm.symm),
      fun hne ↦ hpos (by rw [hpm1, hpm2]; exact hne.symm)⟩

private theorem exists_left_bound_coeff (x b : ℤ) (hb : b ≠ 0) :
    ∃ (q ε : ℤ), (ε = 1 ∨ ε = -1) ∧ -|b| ≤ 2 * (ε * (x + q * b)) ∧ ε * (x + q * b) ≤ 0 := by
  let d : ℤ := |b|; have hd : 0 < d := abs_pos.mpr hb
  let s : ℤ := if 0 ≤ b then 1 else -1
  have hsb : s * b = d := by dsimp [s, d]; split_ifs with h <;>
    [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]]
  let r : ℤ := x % d; let k : ℤ := x / d
  have hdiv : d * k + r = x := Int.mul_ediv_add_emod x d
  have hr0 := Int.emod_nonneg x (ne_of_gt hd); have hrd := Int.emod_lt_of_pos x hd
  by_cases h2r : 2 * r ≤ d
  · have hc : -1 * (x + (-k) * s * b) = -r := by rw [mul_assoc (-k), hsb, ← hdiv]; ring
    exact ⟨(-k) * s, -1, Or.inr rfl, by rw [hc]; linarith, by rw [hc]; linarith⟩
  · have hc : 1 * (x + (-k - 1) * s * b) = r - d := by rw [mul_assoc (-k - 1), hsb, ← hdiv]; ring
    exact ⟨(-k - 1) * s, 1, Or.inl rfl, by rw [hc]; linarith, by rw [hc]; linarith⟩

private def step3P (ε : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := if ε = 1 then 1 else negRowMatrix 0
private def step3U (q ε : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  addColMatrix 1 0 q * (if ε = 1 then 1 else negColMatrix 0)

private theorem step3_entries (M₂ : Matrix (Fin 3) (Fin 2) ℤ) (q ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (h01 : M₂ 0 1 = 0) :
    (step3P ε * M₂ * step3U q ε) 0 0 = M₂ 0 0 ∧ (step3P ε * M₂ * step3U q ε) 0 1 = 0 ∧
    (∀ i : Fin 3, (step3P ε * M₂ * step3U q ε) i 1 = M₂ i 1) ∧
    (step3P ε * M₂ * step3U q ε) 1 0 = ε * (M₂ 1 0 + q * M₂ 1 1) ∧
    (step3P ε * M₂ * step3U q ε) 2 0 = ε * (M₂ 2 0 + q * M₂ 2 1) := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rcases hε with rfl | rfl <;> refine ⟨?_, ?_, fun i ↦ ?_, ?_, ?_⟩ <;>
    first | (fin_cases i <;> simp [step3P, step3U, ← Matrix.mul_assoc,
      mul_addColMatrix_apply _ hne, h01]) |
      simp [step3P, step3U, ← Matrix.mul_assoc, mul_addColMatrix_apply _ hne, h01]

/-- A prepared $3 \times 2$ integer matrix with positive top-left entry, zero top-right entry,
no zero rows or columns, and satisfying the mod-$3$ condition can be reduced to modified Hermite
normal form while preserving the top row and keeping row $0$ of $P$ in $\{\pm e_1^T\}$. -/
theorem exists_modifiedHNF_of_prepared (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hcols : HasNoZeroCols M)
    (htop : 0 < M 0 0) (htopr : M 0 1 = 0)
    (hmod : (3 : ℤ) ∣ M 0 0 ∨ M 1 1 ≡ M 2 1 [ZMOD 3]) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧
      (P 0 0 = 1 ∨ P 0 0 = -1) ∧ P 0 1 = 0 ∧ P 0 2 = 0 ∧
      IsModifiedHNF (P * M * U) ∧ (P * M * U) 0 0 = M 0 0 ∧ (P * M * U) 0 1 = 0 := by
  obtain ⟨P₁, U₁, hP₁, ⟨hR₁0, hR₁1, hR₁2⟩, hU₁, hM₂_00, hM₂_01, hM₂_nn, hM₂_abs, hM₂_modp,
    hM₂_pos⟩ := exists_col1_ordered M htopr
  let M₂ := P₁ * M * U₁
  change M₂ 0 0 = M 0 0 at hM₂_00; change M₂ 0 1 = 0 at hM₂_01
  change 0 ≤ M₂ 2 1 at hM₂_nn; change |M₂ 1 1| ≤ M₂ 2 1 at hM₂_abs
  have h21_ge1 : 1 ≤ M₂ 2 1 := hM₂_pos <| by
    obtain ⟨i, hi⟩ := (hasNoZeroCols_iff M).mp hcols 1
    rcases fin3_cases i with rfl | rfl | rfl <;>
      first | exact absurd htopr hi | exact Or.inl hi | exact Or.inr hi
  let b : ℤ := if M₂ 1 1 ≠ 0 then M₂ 1 1 else M₂ 2 1
  let x : ℤ := if M₂ 1 1 ≠ 0 then M₂ 1 0 else M₂ 2 0
  obtain ⟨q, ε, hε, h1, h2⟩ := exists_left_bound_coeff x b (by dsimp [b]; split_ifs <;> omega)
  let M₃ := step3P ε * M₂ * step3U q ε
  have hP₂ : IsSignedPermMatrix (step3P ε) := by dsimp [step3P]; split_ifs <;>
    first | exact isSignedPermMatrix_one 3 | exact isSignedPermMatrix_negRowMatrix 0
  have hU₂ : IsUnimodular (step3U q ε) := (isUnimodular_addColMatrix (by decide : (1 : Fin 2) ≠ 0)
    q).mul (by split_ifs <;> first | exact isUnimodular_one 2 | exact isUnimodular_negColMatrix 0)
  obtain ⟨hM₃_00', (hM₃_01 : M₃ 0 1 = 0), (hM₃_col1 : ∀ i : Fin 3, M₃ i 1 = M₂ i 1),
    (hM₃_10 : M₃ 1 0 = ε * (M₂ 1 0 + q * M₂ 1 1)),
    (hM₃_20 : M₃ 2 0 = ε * (M₂ 2 0 + q * M₂ 2 1))⟩ := step3_entries M₂ q ε hε hM₂_01
  have hM₃_00 : M₃ 0 0 = M 0 0 := hM₃_00'.trans hM₂_00
  have hMHNF : IsModifiedHNF M₃ :=
    ⟨(hasNoZeroRows_mul_unimodular _ hU₂).mpr ((hasNoZeroRows_signedPerm_mul _ hP₂).mpr
        ((hasNoZeroRows_mul_unimodular _ hU₁).mpr
          ((hasNoZeroRows_signedPerm_mul M hP₁).mpr hrows))),
      (hasNoZeroCols_iff _).mpr (fun j ↦ by rcases fin2_cases j with rfl | rfl <;>
        [exact ⟨0, by rw [hM₃_00]; exact ne_of_gt htop⟩; exact ⟨2, by rw [hM₃_col1 2]; omega⟩]),
      by rw [hM₃_00]; exact htop, hM₃_01,
      by rw [hM₃_00, hM₃_col1 1, hM₃_col1 2]; exact hmod.imp id hM₂_modp,
      by rw [hM₃_col1 1, hM₃_col1 2]; have := le_abs_self (M₂ 1 1); omega,
      by rw [hM₃_col1 1, hM₃_col1 2, abs_of_nonneg hM₂_nn]; exact hM₂_abs,
      by rw [hM₃_col1 1, hM₃_col1 2, hM₃_10, hM₃_20]
         by_cases h11 : M₂ 1 1 = 0 <;> simp only [b, x, h11, ne_eq, not_true_eq_false,
           not_false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩⟩
  have hR : ((step3P ε * P₁) 0 0 = 1 ∨ (step3P ε * P₁) 0 0 = -1) ∧
      (step3P ε * P₁) 0 1 = 0 ∧ (step3P ε * P₁) 0 2 = 0 := by
    dsimp [step3P]; split_ifs <;> simp [hR₁0, hR₁1, hR₁2]
  refine ⟨step3P ε * P₁, U₁ * step3U q ε, hP₂.mul hP₁, hU₁.mul hU₂,
    hR.1, hR.2.1, hR.2.2, ?_, ?_, ?_⟩ <;> simpa [← show M₃ = (step3P ε * P₁) * M *
      (U₁ * step3U q ε) by dsimp [M₃, M₂]; simp only [Matrix.mul_assoc]] using ‹_›

/-- If the top row of a full-rank $3 \times 2$ integer matrix with no zero rows is divisible by
$3$, it reduces to modified Hermite normal form with $3 \mid (P M U)_{0, 0}$ and row $0$ of
$P$ in $\{\pm e_1^T\}$. -/
theorem exists_modifiedHNF_of_row0_three_dvd (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hrank : Matrix.rank (M.map (Int.castRingHom ℚ)) = 2)
    (h30 : (3 : ℤ) ∣ M 0 0) (h31 : (3 : ℤ) ∣ M 0 1) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧
      (P 0 0 = 1 ∨ P 0 0 = -1) ∧ P 0 1 = 0 ∧ P 0 2 = 0 ∧
      IsModifiedHNF (P * M * U) ∧ (3 : ℤ) ∣ (P * M * U) 0 0 := by
  obtain ⟨U₁, hU₁, hgcd, hzero⟩ := exists_unimodular_row_gcd M
  have h3gcd : (3 : ℤ) ∣ (M * U₁) 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left h30 _) (dvd_mul_of_dvd_left h31 _)
  obtain ⟨P, U₂, hP, hU₂, hP0, hP1, hP2, hMHNF, h00, _⟩ := exists_modifiedHNF_of_prepared (M * U₁)
    ((hasNoZeroRows_mul_unimodular M hU₁).mpr hrows)
    (hasNoZeroCols_of_rank_eq_two _ (by rw [rank_mul_unimodular M hU₁, hrank]))
    (by rw [hgcd]; exact gcd_pos_of_row0_nonzero M hrows) hzero (Or.inl h3gcd)
  exact ⟨P, U₁ * U₂, hP, hU₁.mul hU₂, hP0, hP1, hP2, by simpa [Matrix.mul_assoc] using hMHNF,
    by rw [← Matrix.mul_assoc, Matrix.mul_assoc P M U₁, h00]; exact h3gcd⟩

/-- If row $0$ of $M$ is $(1, 0)$ and $M_{1,1} \equiv M_{2,1} \pmod 3$, then $M$ reduces to
modified Hermite normal form with $(P M U)_{0, 0} = 1$ and row $0$ of $P$ in $\{\pm e_1^T\}$. -/
theorem exists_modifiedHNF_of_row0_one_zero (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hcols : HasNoZeroCols M)
    (htop0 : M 0 0 = 1) (htop1 : M 0 1 = 0) (hmod : M 1 1 ≡ M 2 1 [ZMOD 3]) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧
      (P 0 0 = 1 ∨ P 0 0 = -1) ∧ P 0 1 = 0 ∧ P 0 2 = 0 ∧
      IsModifiedHNF (P * M * U) ∧ (P * M * U) 0 0 = 1 := by
  obtain ⟨P, U, hP, hU, hP0, hP1, hP2, hMHNF, h00, _⟩ :=
    exists_modifiedHNF_of_prepared M hrows hcols (by omega) htop1 (Or.inr hmod)
  exact ⟨P, U, hP, hU, hP0, hP1, hP2, hMHNF, h00.trans htop0⟩

private theorem not_row_three_dvd_mul_unimodular {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U)
    (h : ∀ i : Fin m, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1)) :
    ∀ i : Fin m, ¬ ((3 : ℤ) ∣ (M * U) i 0 ∧ (3 : ℤ) ∣ (M * U) i 1) := by
  obtain ⟨V, hUV, _⟩ := hU.exists_inv; intro i ⟨h0, h1⟩; apply h i
  have hM : M = (M * U) * V := by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
  constructor <;> (conv_rhs => rw [hM, Matrix.mul_apply, Fin.sum_univ_two]) <;>
    exact dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)

private theorem not_row_three_dvd_signedPerm_mul {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P)
    (h : ∀ i : Fin m, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1)) :
    ∀ i : Fin m, ¬ ((3 : ℤ) ∣ (P * M) i 0 ∧ (3 : ℤ) ∣ (P * M) i 1) := by
  rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, ε, hε, rfl⟩
  intro i ⟨h0, h1⟩; apply h (σ i)
  have hrow (j : Fin 2) (hj : (3 : ℤ) ∣
      (Matrix.of (fun r c ↦ if c = σ r then ε r else 0) * M) i j) : (3 : ℤ) ∣ M (σ i) j := by
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hj; rcases hε i with hs | hs <;> simpa [hs] using hj
  exact ⟨hrow 0 h0, hrow 1 h1⟩

private theorem exists_modifiedHNF_of_prepared_pm (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hcols : HasNoZeroCols M)
    (htop : 0 < M 0 0) (htopr : M 0 1 = 0)
    (hpm : (M 1 1 : ZMod 3) = (M 2 1 : ZMod 3) ∨ (M 1 1 : ZMod 3) = -(M 2 1 : ZMod 3)) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧ IsModifiedHNF (P * M * U) := by
  rcases hpm with heq | hneg
  · obtain ⟨P, U, hP, hU, _, _, _, hMHNF, _⟩ := exists_modifiedHNF_of_prepared M hrows hcols htop
      htopr (Or.inr ((ZMod.intCast_eq_intCast_iff _ _ 3).mp heq))
    exact ⟨P, U, hP, hU, hMHNF⟩
  · let P₀ := negRowMatrix (1 : Fin 3); have hP₀ := isSignedPermMatrix_negRowMatrix (1 : Fin 3)
    obtain ⟨P₁, U, hP₁, hU, _, _, _, hMHNF, _⟩ := exists_modifiedHNF_of_prepared (P₀ * M)
      ((hasNoZeroRows_signedPerm_mul M hP₀).mpr hrows)
      ((hasNoZeroCols_signedPerm_mul M hP₀).mpr hcols) (by simpa [P₀] using htop)
      (by simpa [P₀] using htopr)
      (Or.inr ((ZMod.intCast_eq_intCast_iff _ _ 3).mp (by simpa [P₀] using congrArg (-·) hneg)))
    exact ⟨P₁ * P₀, U, hP₁.mul hP₀, hU, by simpa [Matrix.mul_assoc] using hMHNF⟩

private theorem exists_modifiedHNF_prepared_step (M₁ : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows₁ : HasNoZeroRows M₁) (hrank₁ : Matrix.rank (M₁.map (Int.castRingHom ℚ)) = 2)
    (hnodvd₁ : ∀ i : Fin 3, ¬ ((3 : ℤ) ∣ M₁ i 0 ∧ (3 : ℤ) ∣ M₁ i 1))
    {P₁ : Matrix (Fin 3) (Fin 3) ℤ} (hP₁ : IsSignedPermMatrix P₁)
    (h01 : ((P₁ * M₁) 0 1 : ZMod 3) ≠ 0) (h11 : ((P₁ * M₁) 1 1 : ZMod 3) = 0)
    (h21 : ((P₁ * M₁) 2 1 : ZMod 3) = 0) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧ IsModifiedHNF (P * M₁ * U) := by
  let M := P₁ * M₁
  have hrows := (hasNoZeroRows_signedPerm_mul M₁ hP₁).mpr hrows₁
  have hnodvd := not_row_three_dvd_signedPerm_mul M₁ hP₁ hnodvd₁
  obtain ⟨U₂, hU₂, hgcd₂, hzero₂⟩ := exists_unimodular_row_gcd M
  let M₂ := M * U₂
  have hmul_z3 (i : Fin 3) : (M₂ i 1 : ZMod 3) =
      (M i 0 : ZMod 3) * (U₂ 0 1 : ZMod 3) + (M i 1 : ZMod 3) * (U₂ 1 1 : ZMod 3) := by
    simp [M₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hU₂_01 : (U₂ 0 1 : ZMod 3) ≠ 0 := fun h0 ↦ by
    have hz : (M₂ 0 1 : ZMod 3) = 0 := by simp [M₂, hzero₂]
    rw [hmul_z3 0, h0, mul_zero, zero_add] at hz
    have h11' := (zmod3_mul_eq_zero hz).resolve_left h01
    have hdet0 : ((U₂ 0 0 * U₂ 1 1 - U₂ 0 1 * U₂ 1 0 : ℤ) : ZMod 3) = 0 := by
      push_cast; rw [h0, h11']; ring
    rcases (isUnimodular_fin2_iff U₂).mp hU₂ with hd | hd <;>
      rw [hd] at hdet0 <;> exact absurd hdet0 (by decide)
  have hnz_col1 (i : Fin 3) (hi : (M i 1 : ZMod 3) = 0) : (M₂ i 1 : ZMod 3) ≠ 0 := fun h ↦ by
    rw [hmul_z3 i, hi, zero_mul, add_zero] at h
    exact (zmod3_mul_eq_zero h).elim
      (fun h0 ↦ hnodvd i ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hi⟩) hU₂_01
  obtain ⟨P₂, U₃, hP₂, hU₃, hMHNF⟩ := exists_modifiedHNF_of_prepared_pm M₂
    ((hasNoZeroRows_mul_unimodular M hU₂).mpr hrows)
    (hasNoZeroCols_of_rank_eq_two _
      (by rw [rank_mul_unimodular M hU₂, rank_signedPerm_mul M₁ hP₁, hrank₁]))
    (by change (M * U₂) 0 0 > 0; rw [hgcd₂]; exact gcd_pos_of_row0_nonzero M hrows)
    hzero₂ (zmod3_pm_of_ne_zero (hnz_col1 1 h11) (hnz_col1 2 h21))
  exact ⟨P₂ * P₁, U₂ * U₃, hP₂.mul hP₁, hU₂.mul hU₃,
    by simpa [M, M₂, Matrix.mul_assoc] using hMHNF⟩

/-- Every full-rank $3 \times 2$ integer matrix with no zero rows can be transformed into
modified Hermite normal form via left multiplication by a signed permutation matrix and right
multiplication by a unimodular matrix. -/
theorem exists_modifiedHNF (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hrank : Matrix.rank (M.map (Int.castRingHom ℚ)) = 2) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧ IsModifiedHNF (P * M * U) := by
  by_cases hdiv : ∃ i : Fin 3, (3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1
  · obtain ⟨i, h30, h31⟩ := hdiv
    let P₀ := swapRowMatrix (0 : Fin 3) i; have hP₀ := isSignedPermMatrix_swapRowMatrix 0 i
    obtain ⟨P₁, U, hP₁, hU, _, _, _, hMHNF, _⟩ := exists_modifiedHNF_of_row0_three_dvd (P₀ * M)
      ((hasNoZeroRows_signedPerm_mul M hP₀).mpr hrows) (by rw [rank_signedPerm_mul M hP₀, hrank])
      (by simpa [P₀] using h30) (by simpa [P₀] using h31)
    exact ⟨P₁ * P₀, U, hP₁.mul hP₀, hU, by simpa [Matrix.mul_assoc] using hMHNF⟩
  · push Not at hdiv
    obtain ⟨U₁, hU₁, hgcd₁, hzero₁⟩ := exists_unimodular_row_gcd M
    let M₁ := M * U₁; change M₁ 0 1 = 0 at hzero₁
    have hrows₁ := (hasNoZeroRows_mul_unimodular M hU₁).mpr hrows
    have hrank₁ : Matrix.rank (M₁.map (Int.castRingHom ℚ)) = 2 :=
      (rank_mul_unimodular M hU₁).trans hrank
    have htop₁ : 0 < M₁ 0 0 := by dsimp [M₁]; rw [hgcd₁]; exact gcd_pos_of_row0_nonzero M hrows
    have hnodvd₁ := not_row_three_dvd_mul_unimodular M hU₁ fun i ⟨h0, h1⟩ ↦ hdiv i h0 h1
    by_cases hpm₁ : (M₁ 1 1 : ZMod 3) = (M₁ 2 1 : ZMod 3) ∨
        (M₁ 1 1 : ZMod 3) = -(M₁ 2 1 : ZMod 3)
    · obtain ⟨P, U₂, hP, hU₂, hMHNF⟩ := exists_modifiedHNF_of_prepared_pm M₁ hrows₁
        (hasNoZeroCols_of_rank_eq_two M₁ hrank₁) htop₁ hzero₁ hpm₁
      exact ⟨P, U₁ * U₂, hP, hU₁.mul hU₂, by simpa [M₁, Matrix.mul_assoc] using hMHNF⟩
    · rcases zmod3_zero_or_pm hpm₁ with ⟨h1z, h2nz⟩ | ⟨h2z, h1nz⟩
      · obtain ⟨P, U₂, hP, hU₂, hMHNF⟩ := exists_modifiedHNF_prepared_step M₁ hrows₁ hrank₁
          hnodvd₁ (isSignedPermMatrix_swapRowMatrix 0 2) (by simpa [swap02_eval.1] using h2nz)
          (by simpa [swap02_eval.2.1] using h1z) (by simp [swap02_eval.2.2, hzero₁])
        exact ⟨P, U₁ * U₂, hP, hU₁.mul hU₂, by simpa [M₁, Matrix.mul_assoc] using hMHNF⟩
      · obtain ⟨P, U₂, hP, hU₂, hMHNF⟩ := exists_modifiedHNF_prepared_step M₁ hrows₁ hrank₁
          hnodvd₁ (isSignedPermMatrix_swapRowMatrix 0 1) (by simpa [swap01_eval.1] using h1nz)
          (by simp [swap01_eval.2.1, hzero₁]) (by simpa [swap01_eval.2.2] using h2z)
        exact ⟨P, U₁ * U₂, hP, hU₁.mul hU₂, by simpa [M₁, Matrix.mul_assoc] using hMHNF⟩

/-! ### Loops and Bipartite Case (Theorem 4.6(1)-(2)) -/

/-- A modified Hermite normal form matrix $M$ generates loops iff its first column is $e_1$ or its
second column is $e_3$. -/
theorem hasLoops_iff_of_isModifiedHNF (M : Matrix (Fin 3) (Fin 2) ℤ) (hM : IsModifiedHNF M) :
    HasLoops M ↔ (fun i ↦ M i 0) = Pi.single 0 1 ∨ (fun i ↦ M i 1) = Pi.single 2 1 := by
  rw [hasLoops_iff]; constructor
  · rintro ⟨i, u, hu⟩
    have hr0 := congrFun hu 0; have hr1 := congrFun hu 1; have hr2 := congrFun hu 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM.topRight_zero, zero_mul,
      add_zero] at hr0 hr1 hr2
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte] at hr0 hr1 hr2
    · have h00 : M 0 0 = 1 ∧ u 0 = 1 := by
        have := hM.topLeft_pos; rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hr0 with h | h <;>
          [exact h; omega]
      rw [h00.2, mul_one] at hr1 hr2
      have h10 : M 1 0 = -M 1 1 * u 1 := by linarith
      have h20 : M 2 0 = -M 2 1 * u 1 := by linarith
      have hu1 : u 1 = 0 := by
        have hbd0 : ∀ a : ℤ, a ≠ 0 → 2 * |-(a * u 1)| ≤ |a| → u 1 = 0 := fun a ha hbd ↦ by
          rw [abs_neg, abs_mul] at hbd; by_contra hne
          have := Int.one_le_abs hne; have := abs_pos.mpr ha; nlinarith
        have hlb := hM.left_bound; split_ifs at hlb with h11
        · exact hbd0 (M 1 1) h11 (by rw [← neg_mul, ← h10, abs_of_nonpos hlb.2]; linarith [hlb.1])
        · obtain ⟨k, hk⟩ := (hasNoZeroCols_iff M).mp hM.noZeroCols 1
          have h21 : M 2 1 ≠ 0 := by rcases fin3_cases k with rfl | rfl | rfl <;>
            first | exact absurd hM.topRight_zero hk | exact absurd hk h11 | exact hk
          exact hbd0 (M 2 1) h21 (by rw [← neg_mul, ← h20, abs_of_nonpos hlb.2]; linarith [hlb.1])
      exact Or.inl (funext fun k ↦ by fin_cases k <;> simp [h00.1, h10, h20, hu1])
    · rw [(mul_eq_zero.mp hr0).resolve_left (ne_of_gt hM.topLeft_pos), mul_zero, zero_add]
        at hr1 hr2
      have h21 : M 2 1 = 0 := (mul_eq_zero.mp hr2).resolve_right (fun h ↦ by simp [h] at hr1)
      have h11 : |M 1 1| = 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hr1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have := hM.botRight_abs_le; rw [h11, h21, abs_zero] at this; omega
    · rw [(mul_eq_zero.mp hr0).resolve_left (ne_of_gt hM.topLeft_pos), mul_zero, zero_add]
        at hr1 hr2
      have h11 : M 1 1 = 0 := (mul_eq_zero.mp hr1).resolve_right (fun h ↦ by simp [h] at hr2)
      have h21 : M 2 1 = 1 := by
        have := hM.botRight_ge; rw [h11] at this
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hr2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      exact Or.inr (funext fun k ↦ by fin_cases k <;> simp [hM.topRight_zero, h11, h21])
  · rintro (h0 | h1) <;>
      [exact ⟨0, ![1, 0], funext fun k ↦ by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 k⟩;
       exact ⟨2, ![0, 1], funext fun k ↦ by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 k⟩]

/-- A modified Hermite normal form SACG with even column sums has chromatic number $2$. -/
theorem chromaticNumber_eq_two_of_isModifiedHNF (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hM : IsModifiedHNF M) (heven : ∀ j : Fin 2, Even (∑ i : Fin 3, M i j)) :
    (sacgGraph M).chromaticNumber = 2 := by
  refine (chromaticNumber_eq_two_iff_even_colSum (by decide) M ?_).mpr heven
  rw [hasLoops_iff_of_isModifiedHNF M hM]; rintro (h0 | h1)
  · simpa [Fin.sum_univ_three, congrFun h0 0, congrFun h0 1, congrFun h0 2] using heven 0
  · simpa [Fin.sum_univ_three, congrFun h1 0, congrFun h1 1, congrFun h1 2] using heven 1

/-! ### Exceptional $4$-Chromatic Families (Theorem 4.6(3)) -/

/-- The six exceptional families of $3 \times 2$ modified Hermite normal form matrices whose
standardized abelian Cayley graphs have chromatic number $4$. -/
def IsExceptionalMHNF (M : Matrix (Fin 3) (Fin 2) ℤ) : Prop :=
  (∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
    M = Matrix.of ![![1, 0], ![0, 1], ![s * (3 * k), 1 + 3 * k]]) ∨
  (∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
    M = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), -1 + 3 * k]]) ∨
  (∃ (k : ℕ), 1 ≤ k ∧
    M = Matrix.of ![![1, 0], ![-1, 2], ![-1 - 3 * (k : ℤ), 2 + 3 * (k : ℤ)]]) ∨
  (∃ (k : ℕ), 1 ≤ k ∧
    M = Matrix.of ![![1, 0], ![-1, -2], ![-1 + 3 * (k : ℤ), -2 + 3 * (k : ℤ)]]) ∨
  (∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
    M = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]]) ∨
  (∃ (k : ℕ) (a : ℤ), 1 ≤ k ∧ ¬ (3 : ℤ) ∣ a ∧ ¬ (k = 1 ∧ (a = 1 ∨ a = -1)) ∧
    M = Matrix.of ![![1, 0], ![-1, a], ![-1, a + 3 * ((k : ℤ) - 1)]])

/-- Characterization of `IsExceptionalMHNF` via its six explicit matrix families. -/
theorem isExceptionalMHNF_iff (M : Matrix (Fin 3) (Fin 2) ℤ) :
    IsExceptionalMHNF M ↔
      (∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
        M = Matrix.of ![![1, 0], ![0, 1], ![s * (3 * k), 1 + 3 * k]]) ∨
      (∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
        M = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), -1 + 3 * k]]) ∨
      (∃ (k : ℕ), 1 ≤ k ∧
        M = Matrix.of ![![1, 0], ![-1, 2], ![-1 - 3 * (k : ℤ), 2 + 3 * (k : ℤ)]]) ∨
      (∃ (k : ℕ), 1 ≤ k ∧
        M = Matrix.of ![![1, 0], ![-1, -2], ![-1 + 3 * (k : ℤ), -2 + 3 * (k : ℤ)]]) ∨
      (∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
        M = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]]) ∨
      (∃ (k : ℕ) (a : ℤ), 1 ≤ k ∧ ¬ (3 : ℤ) ∣ a ∧ ¬ (k = 1 ∧ (a = 1 ∨ a = -1)) ∧
        M = Matrix.of ![![1, 0], ![-1, a], ![-1, a + 3 * ((k : ℤ) - 1)]]) :=
  Iff.rfl

private theorem colorable_four_of_one_two_hom {m r N : ℕ} (hN4 : 4 ≤ N) (hN5 : N ≠ 5)
    (M : Matrix (Fin m) (Fin r) ℤ) (φ : Fin m → ℤ)
    (hφ : ∀ i : Fin m, φ i = 1 ∨ φ i = -1 ∨ φ i = 2 ∨ φ i = -2)
    (hdvd : ∀ j : Fin r, (N : ℤ) ∣ ∑ i : Fin m, M i j * φ i) :
    (sacgGraph M).Colorable 4 := by
  have : NeZero N := ⟨by omega⟩
  let f : (Fin m → ℤ) →+ ZMod N :=
    { toFun := fun v ↦ ∑ i : Fin m, (v i : ZMod N) * (φ i : ZMod N)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib] }
  have hker : heubergerSubgroup M ≤ f.ker := by
    rintro y hy; obtain ⟨w, rfl⟩ := (mem_heubergerSubgroup_iff M y).mp hy
    rw [AddMonoidHom.mem_ker]; change f (M *ᵥ w) = 0
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hfac : (∑ i : Fin m, (M i j : ZMod N) * (w j : ZMod N) * (φ i : ZMod N)) =
        (w j : ZMod N) * ((∑ i : Fin m, M i j * φ i : ℤ) : ZMod N) := by
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac, (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (hdvd j), mul_zero]
  let g : sacgGroup M →+ ZMod N := QuotientAddGroup.lift (heubergerSubgroup M) f hker
  have hne_mod (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) : (d : ZMod N) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
  have h1ne : (1 : ZMod N) ≠ 0 := by simpa using hne_mod 1 (by omega) (by omega)
  have h2ne : (2 : ZMod N) ≠ 0 := by simpa using hne_mod 2 (by omega) (by omega)
  have hmem_pm (i : Fin m) (z : ZMod N) (hpm : z = (φ i : ZMod N) ∨ z = -(φ i : ZMod N)) :
      z ≠ 0 ∧ z ∈ ({a : ZMod N | a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2} : Set (ZMod N)) := by
    rcases hpm with rfl | rfl <;> rcases hφ i with h | h | h | h <;> simp [h, h1ne, h2ne]
  have hf_single (i : Fin m) : f (Pi.single i 1) = (φ i : ZMod N) := by
    dsimp [f]; rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] <;>
      [simp; exact fun b _ hb ↦ by simp [hb]]
  refine (zmod_one_two_colorable_four hN4 hN5).of_hom
    { toFun := g
      map_rel' := fun {x y} hadj ↦ by
        rw [sacgGraph_adj_iff] at hadj; rw [SimpleGraph.addCayley_adj]
        rcases hadj with ⟨_, i, hi | hi⟩
        · have h := hmem_pm i (-g x + g y)
            (Or.inl (by rw [← map_neg, ← map_add, hi]; exact hf_single i))
          exact ⟨fun heq ↦ h.1 (by rw [heq, neg_add_cancel]), Or.inl h.2⟩
        · have h := hmem_pm i (-g x + g y) (Or.inr (by
            rw [← map_neg, ← map_add, hi]; change f (-Pi.single i 1) = _
            rw [map_neg, hf_single i]))
          exact ⟨fun heq ↦ h.1 (by rw [heq, neg_add_cancel]), Or.inl h.2⟩ }

private theorem sacgGraph_adj_add_single {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (hnoloop : ¬ HasLoops M) (x : sacgGroup M) (i : Fin m) :
    (sacgGraph M).Adj x (x + sacgMk M (Pi.single i 1)) := by
  rw [sacgGraph_adj_iff]; refine ⟨fun h ↦ hnoloop ⟨i, ?_⟩, i, Or.inl (by abel)⟩
  rw [← QuotientAddGroup.eq_zero_iff, ← sacgMk_apply]; simpa using congrArg (· - x) h.symm

private theorem sacgMk_col_sum3 {r : ℕ} (M : Matrix (Fin 3) (Fin r) ℤ) (j : Fin r) :
    M 0 j • sacgMk M (Pi.single 0 1) + M 1 j • sacgMk M (Pi.single 1 1) +
      M 2 j • sacgMk M (Pi.single 2 1) = 0 := by
  have h0 : sacgMk M (M *ᵥ Pi.single j 1) = 0 := by
    rw [sacgMk_apply, QuotientAddGroup.eq_zero_iff]
    exact (mem_heubergerSubgroup_iff M _).mpr ⟨Pi.single j 1, rfl⟩
  have hvec : M *ᵥ Pi.single j 1 = M 0 j • Pi.single 0 1 + M 1 j • Pi.single 1 1 +
      M 2 j • Pi.single 2 1 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp
  rwa [hvec, map_add, map_add, map_zsmul, map_zsmul, map_zsmul] at h0

private theorem coloring_invariant_smul {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (κ : (sacgGraph M).Coloring (Fin 3)) (d : sacgGroup M)
    (hd : ∀ x : sacgGroup M, κ (x + d) = κ x) :
    ∀ (c : ℤ) (x : sacgGroup M), κ (x + c • d) = κ x := by
  intro c; induction c using Int.induction_on with
  | zero => intro x; simp
  | succ n ih => intro x; rw [add_zsmul, one_zsmul, ← add_assoc, hd, ih]
  | pred n ih =>
    intro x; have hs := hd (x + (-(n : ℤ) - 1) • d)
    rw [show x + (-(n : ℤ) - 1) • d + d = x + (-(n : ℤ)) • d by
      rw [sub_zsmul, one_zsmul]; abel, ih] at hs; exact hs.symm

private theorem chromaticNumber_eq_four_of_colorable_not_three {V : Type*} {G : SimpleGraph V}
    (h4 : G.Colorable 4) (hnot3 : ¬ G.Colorable 3) : G.chromaticNumber = 4 :=
  le_antisymm h4.chromaticNumber_le <| by
    by_contra! hlt
    exact hnot3 (SimpleGraph.chromaticNumber_le_iff_colorable.mp
      (Order.le_of_lt_add_one (by simpa [show (3 : ℕ∞) + 1 = 4 by norm_num] using hlt)))

/-- The sixth exceptional family has chromatic number $4$ whenever $3 \nmid a$ and
$(k, a) \neq (1, \pm 1)$ (valid for all $k \in \mathbb{Z}$). -/
theorem chromaticNumber_exceptional_vi {k a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hloop : ¬ (k = 1 ∧ (a = 1 ∨ a = -1))) :
    (sacgGraph (Matrix.of ![![1, 0], ![-1, a], ![-1, a + 3 * (k - 1)]])).chromaticNumber = 4 := by
  let M : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![-1, a], ![-1, a + 3 * (k - 1)]]
  change (sacgGraph M).chromaticNumber = 4
  have hnoloop : ¬ HasLoops M := by
    rw [hasLoops_iff]; rintro ⟨i, u, hu⟩
    have hr0 := congrFun hu 0; have hr1 := congrFun hu 1; have hr2 := congrFun hu 2
    have hm00 : M 0 0 = 1 := rfl; have hm01 : M 0 1 = 0 := rfl; have hm10 : M 1 0 = -1 := rfl
    have hm11 : M 1 1 = a := rfl; have hm20 : M 2 0 = -1 := rfl
    have hm21 : M 2 1 = a + 3 * (k - 1) := rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm00, hm01, hm10, hm11, hm20, hm21,
      one_mul, zero_mul, add_zero, neg_one_mul] at hr0 hr1 hr2
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte] at hr0 hr1 hr2
    · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (by linarith : a * u 1 = 1)
        with ⟨ha1, hy1⟩ | ⟨ha1, hy1⟩ <;> exact hloop ⟨by nlinarith, by simp [ha1]⟩
    · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (by linarith : a * u 1 = 1)
        with ⟨ha1, hy1⟩ | ⟨ha1, hy1⟩ <;> (rw [ha1, hy1] at hr2; omega)
    · rcases mul_eq_zero.mp (by linarith : a * u 1 = 0) with h0 | h0 <;>
        [exact ha (by rw [h0]; exact dvd_zero 3); (rw [h0] at hr2; omega)]
  have hcol4 : (sacgGraph M).Colorable 4 := by
    let c : ℤ := 3 * (k - 1)
    have hchoice : (4 ≤ |2 * a + c| ∧ |2 * a + c| ≠ 5) ∨
        (4 ≤ |a + 2 * c| ∧ |a + 2 * c| ≠ 5) ∨ (4 ≤ |c - a| ∧ |c - a| ≠ 5) := by
      by_contra hfail
      have hf := hfail; simp only [not_or, not_and, not_not] at hf; obtain ⟨h1, _, h3⟩ := hf
      have ha_bd : -3 ≤ a ∧ a ≤ 3 := by
        have h3a : |3 * a| ≤ 10 := by
          rw [show 3 * a = (2 * a + c) - (c - a) by ring]; exact (abs_sub _ _).trans (by omega)
        have := abs_le.mp h3a; omega
      have hc_bd : |c| ≤ 8 := by
        have ha_abs : |a| ≤ 3 := abs_le.mpr ha_bd
        rw [show c = (c - a) + a by ring]; exact (abs_add_le _ _).trans (by omega)
      have hk_bd : -1 ≤ k ∧ k ≤ 3 := by have := abs_le.mp hc_bd; dsimp [c] at this; omega
      obtain ⟨ha_lo, ha_hi⟩ := ha_bd; obtain ⟨hk_lo, hk_hi⟩ := hk_bd; dsimp only [c] at hfail
      interval_cases a <;> interval_cases k <;>
        first | exact absurd (by decide) ha | exact absurd ⟨rfl, by decide⟩ hloop |
          exact hfail (by norm_num)
    have col_of (N : ℤ) (h4 : 4 ≤ |N|) (h5 : |N| ≠ 5) (φ : Fin 3 → ℤ)
        (hφ : ∀ i, φ i = 1 ∨ φ i = -1 ∨ φ i = 2 ∨ φ i = -2) (hc0 : ∑ i, M i 0 * φ i = 0)
        (hc1 : ∑ i, M i 1 * φ i = N ∨ ∑ i, M i 1 * φ i = -N) : (sacgGraph M).Colorable 4 :=
      colorable_four_of_one_two_hom (N := N.natAbs) (by have := Int.natCast_natAbs N; omega)
        (by have := Int.natCast_natAbs N; omega) M φ hφ fun j ↦ by
          rcases fin2_cases j with rfl | rfl
          · rw [hc0]; exact dvd_zero _
          · rcases hc1 with h | h <;> rw [h] <;>
              [exact Int.natAbs_dvd.mpr dvd_rfl; exact dvd_neg.mpr (Int.natAbs_dvd.mpr dvd_rfl)]
    rcases hchoice with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact col_of (2 * a + c) h4 h5 ![2, 1, 1] (fun i ↦ by fin_cases i <;> simp)
        (by simp [M, Fin.sum_univ_three]) (Or.inl (by simp [M, c, Fin.sum_univ_three]; ring))
    · exact col_of (a + 2 * c) h4 h5 ![-1, 1, -2] (fun i ↦ by fin_cases i <;> simp)
        (by simp [M, Fin.sum_univ_three]) (Or.inr (by simp [M, c, Fin.sum_univ_three]; ring))
    · exact col_of (c - a) h4 h5 ![-1, -2, 1] (fun i ↦ by fin_cases i <;> simp)
        (by simp [M, Fin.sum_univ_three]) (Or.inl (by simp [M, c, Fin.sum_univ_three]; ring))
  have hnot3 : ¬ (sacgGraph M).Colorable 3 := by
    rintro ⟨κ⟩
    set e0 := sacgMk M (Pi.single 0 1); set e1 := sacgMk M (Pi.single 1 1)
    set e2 := sacgMk M (Pi.single 2 1)
    have h0 (y : sacgGroup M) : κ y ≠ κ (y + e0) := κ.valid (sacgGraph_adj_add_single hnoloop y 0)
    have h1 (y : sacgGroup M) : κ y ≠ κ (y + e1) := κ.valid (sacgGraph_adj_add_single hnoloop y 1)
    have h2 (y : sacgGroup M) : κ y ≠ κ (y + e2) := κ.valid (sacgGraph_adj_add_single hnoloop y 2)
    have he0 : e0 = e1 + e2 := by
      have hm : (1 : ℤ) • e0 + (-1 : ℤ) • e1 + (-1 : ℤ) • e2 = 0 := sacgMk_col_sum3 M 0
      rw [one_smul, neg_one_smul] at hm; exact sub_eq_zero.mp (by rw [← hm]; abel)
    have heq_step (x : sacgGroup M) : κ (x + e1) = κ (x + e2) := by
      have := h0 x; have := h1 x; have := h2 x
      have c4 := h2 (x + e1); rw [show (x + e1) + e2 = x + e0 by rw [he0]; abel] at c4
      have c5 := h1 (x + e2); rw [show (x + e2) + e1 = x + e0 by rw [he0]; abel] at c5
      omega
    have h_two (x : sacgGroup M) : κ (x + e2 + e2) = κ (x + e0) := by
      rw [← heq_step (x + e2), show (x + e2) + e1 = x + e0 by rw [he0]; abel]
    have h_three (x : sacgGroup M) : κ (x + (3 : ℤ) • e2) = κ x := by
      have := h0 x; have := h2 x; have := h0 (x + e2); have := h2 (x + e2)
      have c5 := h1 (x + e2 + e2)
      rw [show (x + e2 + e2) + e1 = x + e2 + e0 by rw [he0]; abel] at c5
      have := h_two x; have hb2 := h_two (x + e2)
      rw [show (3 : ℤ) • e2 = e2 + e2 + e2 by
        rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, two_zsmul, one_zsmul],
        ← add_assoc, ← add_assoc, hb2]; omega
    have hper3 := coloring_invariant_smul κ ((3 : ℤ) • e2) h_three
    have hper_diff := coloring_invariant_smul κ (e1 - e2) fun x ↦ by
      have hs := heq_step (x - e2)
      rwa [show x - e2 + e1 = x + (e1 - e2) by abel, sub_add_cancel] at hs
    have hcol1 : a • e1 + (a + 3 * (k - 1)) • e2 = 0 := by
      have hm : (0 : ℤ) • e0 + a • e1 + (a + 3 * (k - 1)) • e2 = 0 := sacgMk_col_sum3 M 1
      rwa [zero_smul, zero_add] at hm
    have hzero_col : κ 0 = κ ((2 * a + 3 * (k - 1)) • e2) := by
      rw [← show (2 * a + 3 * (k - 1)) • e2 + a • (e1 - e2) = 0 by
        rw [show 2 * a + 3 * (k - 1) = a + (a + 3 * (k - 1)) by ring,
          add_zsmul, smul_sub, ← hcol1]; abel]
      exact hper_diff a _
    let q : ℤ := (2 * a + 3 * (k - 1)) / 3; let r : ℤ := (2 * a + 3 * (k - 1)) % 3
    have hr_ne0 : r ≠ 0 := fun hr0 ↦ ha <| by
      have h2a := dvd_sub (Int.dvd_of_emod_eq_zero hr0) (dvd_mul_right 3 (k - 1))
      rw [show 2 * a + 3 * (k - 1) - 3 * (k - 1) = 2 * a by ring] at h2a
      rw [show a = 2 * (2 * a) - 3 * a by ring]
      exact dvd_sub (dvd_mul_of_dvd_right h2a 2) (dvd_mul_right 3 a)
    have hκr : κ (r • e2) = κ 0 := by
      rw [hzero_col, ← Int.mul_ediv_add_emod (2 * a + 3 * (k - 1)) 3, mul_comm 3 q, add_zsmul,
        add_comm ((q * 3) • e2) (r • e2), mul_zsmul]; exact (hper3 q (r • e2)).symm
    have := Int.emod_nonneg (2 * a + 3 * (k - 1)) (by norm_num : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (2 * a + 3 * (k - 1)) (by norm_num : (0 : ℤ) < 3)
    rcases (by omega : r = 1 ∨ r = 2) with hr1 | hr2
    · rw [hr1, one_zsmul] at hκr; exact absurd hκr.symm (by simpa using h2 0)
    · have hs := hper3 1 (-e2)
      rw [one_zsmul, show -e2 + (3 : ℤ) • e2 = (2 : ℤ) • e2 by
        rw [show (3 : ℤ) = 1 + 2 by norm_num, add_zsmul, one_zsmul]; abel] at hs
      rw [hr2, hs] at hκr; exact absurd hκr (by simpa using h2 (-e2))
  exact chromaticNumber_eq_four_of_colorable_not_three hcol4 hnot3

/-- The fifth exceptional family has chromatic number $4$ for all $k \ge 1$ and
$s \in \{1, -1\}$. -/
theorem chromaticNumber_exceptional_v {k : ℕ} (hk : 1 ≤ k) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]])).chromaticNumber = 4 := by
  let M : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]]
  change (sacgGraph M).chromaticNumber = 4
  have hnoloop : ¬ HasLoops M := by
    rw [hasLoops_iff]; rintro ⟨i, u, hu⟩
    have hr0 := congrFun hu 0; have hr1 := congrFun hu 1; have hr2 := congrFun hu 2
    have hm00 : M 0 0 = 1 := rfl; have hm01 : M 0 1 = 0 := rfl; have hm10 : M 1 0 = 0 := rfl
    have hm11 : M 1 1 = -1 := rfl; have hm20 : M 2 0 = s * (3 * (k : ℤ)) := rfl
    have hm21 : M 2 1 = 2 := rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm00, hm01, hm10, hm11, hm20, hm21,
      one_mul, zero_mul, add_zero, zero_add, neg_one_mul] at hr0 hr1 hr2
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte] at hr0 hr1 hr2 <;>
      [ (rw [hr0, show u 1 = 0 by linarith] at hr2; rcases hs with rfl | rfl <;> omega);
        (rw [hr0] at hr2; omega);
        (rw [hr0] at hr2; omega) ]
  have hcol4 : (sacgGraph M).Colorable 4 := by
    refine colorable_four_of_one_two_hom (N := 3 * k + 1) (by omega) (by omega) M ![s, 2, 1]
      (fun i ↦ by fin_cases i <;> [rcases hs with rfl | rfl <;> simp; simp; simp]) fun j ↦ ?_
    rcases fin2_cases j with rfl | rfl
    · rw [show (∑ i : Fin 3, M i 0 * (![s, 2, 1] : Fin 3 → ℤ) i) = s * ((3 * k + 1 : ℕ) : ℤ) by
        simp [M, Fin.sum_univ_three]; ring]; exact dvd_mul_left _ s
    · rw [show (∑ i : Fin 3, M i 1 * (![s, 2, 1] : Fin 3 → ℤ) i) = 0 by
        simp [M, Fin.sum_univ_three]]; exact dvd_zero _
  have hnot3 : ¬ (sacgGraph M).Colorable 3 := by
    rintro ⟨κ⟩
    set e0 := sacgMk M (Pi.single 0 1); set e1 := sacgMk M (Pi.single 1 1)
    set e2 := sacgMk M (Pi.single 2 1)
    have he1 : e1 = (2 : ℤ) • e2 := by
      have hm : (0 : ℤ) • e0 + (-1 : ℤ) • e1 + (2 : ℤ) • e2 = 0 := sacgMk_col_sum3 M 1
      rw [zero_smul, zero_add, neg_one_smul] at hm
      exact (eq_of_sub_eq_zero (by rw [← hm]; abel)).symm
    have he0 : e0 = -(s * (3 * (k : ℤ))) • e2 := by
      have hm : (1 : ℤ) • e0 + (0 : ℤ) • e1 + (s * (3 * (k : ℤ))) • e2 = 0 := sacgMk_col_sum3 M 0
      rw [one_smul, zero_smul, add_zero] at hm; rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hm
    have htri (y : sacgGroup M) :
        κ y ≠ κ (y + e2) ∧ κ (y + e2) ≠ κ (y + e2 + e2) ∧ κ y ≠ κ (y + e2 + e2) :=
      ⟨κ.valid (sacgGraph_adj_add_single hnoloop y 2),
        κ.valid (sacgGraph_adj_add_single hnoloop (y + e2) 2), by
          rw [show y + e2 + e2 = y + e1 by rw [he1, two_zsmul, add_assoc]]
          exact κ.valid (sacgGraph_adj_add_single hnoloop y 1)⟩
    have h_three (x : sacgGroup M) : κ (x + (3 : ℤ) • e2) = κ x := by
      have t1 := htri x; have t2 := htri (x + e2)
      rw [show (3 : ℤ) • e2 = e2 + e2 + e2 by
        rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, two_zsmul, one_zsmul],
        ← add_assoc, ← add_assoc]; omega
    have hke0 : κ e0 = κ 0 := by
      have h1 := coloring_invariant_smul κ ((3 : ℤ) • e2) h_three (-(s * (k : ℤ))) 0
      rwa [zero_add, ← mul_zsmul, show -(s * (k : ℤ)) * 3 = -(s * (3 * (k : ℤ))) by ring,
        ← he0] at h1
    exact absurd hke0.symm (κ.valid (by simpa [e0] using sacgGraph_adj_add_single hnoloop 0 0))
  exact chromaticNumber_eq_four_of_colorable_not_three hcol4 hnot3

private theorem cn4_addCol {k : ℕ} (hk : 1 ≤ k) {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    {a₀ b₀ a₁ b₁ a₂ b₂ : ℤ} (q : ℤ) (h00 : a₀ + q * b₀ = 1) (h01 : b₀ = 0)
    (h10 : a₁ + q * b₁ = -1) (h11 : b₁ = a) (h20 : a₂ + q * b₂ = -1)
    (h21 : b₂ = a + 3 * (((k : ℤ) + 1) - 1)) :
    (sacgGraph (Matrix.of ![![a₀, b₀], ![a₁, b₁], ![a₂, b₂]])).chromaticNumber = 4 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rw [← chromaticNumber_mul_unimodular _ (isUnimodular_addColMatrix hne q),
    show Matrix.of ![![a₀, b₀], ![a₁, b₁], ![a₂, b₂]] * addColMatrix (1 : Fin 2) 0 q =
      Matrix.of ![![1, 0], ![-1, a], ![-1, a + 3 * (((k : ℤ) + 1) - 1)]] by
      ext i j; rw [mul_addColMatrix_apply _ hne]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp <;> linarith]
  exact chromaticNumber_exceptional_vi ha (fun h' ↦ by omega)

private theorem cn4_negAddCol {k : ℕ} (hk : 1 ≤ k) {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    {a₀ b₀ a₁ b₁ a₂ b₂ : ℤ} (q : ℤ) (h00 : a₀ + q * b₀ = 1) (h01 : -b₀ = 0)
    (h10 : -(a₁ + q * b₁) = -1) (h11 : b₁ = a) (h20 : -(a₂ + q * b₂) = -1)
    (h21 : b₂ = a + 3 * (((k : ℤ) + 1) - 1)) :
    (sacgGraph (Matrix.of ![![a₀, b₀], ![a₁, b₁], ![a₂, b₂]])).chromaticNumber = 4 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rw [← chromaticNumber_mul_unimodular _ (isUnimodular_addColMatrix hne q),
    ← chromaticNumber_signedPerm_mul _ (isSignedPermMatrix_negRowMatrix (0 : Fin 3)),
    ← chromaticNumber_mul_unimodular _ (isUnimodular_negColMatrix (0 : Fin 2)),
    show negRowMatrix (0 : Fin 3) * (Matrix.of ![![a₀, b₀], ![a₁, b₁], ![a₂, b₂]] *
        addColMatrix (1 : Fin 2) 0 q) * negColMatrix (0 : Fin 2) =
      Matrix.of ![![1, 0], ![-1, a], ![-1, a + 3 * (((k : ℤ) + 1) - 1)]] by
      ext i j; rw [mul_negColMatrix_apply, negRowMatrix_mul_apply, negRowMatrix_mul_apply,
        mul_addColMatrix_apply _ hne, mul_addColMatrix_apply _ hne]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp <;> linarith]
  exact chromaticNumber_exceptional_vi ha (fun h' ↦ by omega)

/-- Every matrix in `IsExceptionalMHNF` generates an SACG with chromatic number $4$. -/
theorem chromaticNumber_eq_four_of_isExceptionalMHNF (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hM : IsExceptionalMHNF M) : (sacgGraph M).chromaticNumber = 4 := by
  rw [isExceptionalMHNF_iff] at hM
  rcases hM with ⟨k, s, hk, hs, rfl⟩ | ⟨k, s, hk, hs, rfl⟩ | ⟨k, hk, rfl⟩ |
      ⟨k, hk, rfl⟩ | ⟨k, s, hk, hs, rfl⟩ | ⟨k, a, hk, ha, hloop, rfl⟩
  · rcases hs with rfl | rfl
    · exact cn4_addCol hk (by decide : ¬ (3 : ℤ) ∣ 1) (-1) rfl rfl rfl rfl (by ring) (by ring)
    · exact cn4_negAddCol hk (by decide : ¬ (3 : ℤ) ∣ 1) 1 rfl rfl rfl rfl (by ring) (by ring)
  · rcases hs with rfl | rfl
    · exact cn4_negAddCol hk (by decide : ¬ (3 : ℤ) ∣ -1) (-1) rfl rfl rfl rfl (by ring) (by ring)
    · exact cn4_addCol hk (by decide : ¬ (3 : ℤ) ∣ -1) 1 rfl rfl rfl rfl (by ring) (by ring)
  · exact cn4_negAddCol hk (by decide : ¬ (3 : ℤ) ∣ 2) 1 rfl rfl rfl rfl (by ring) (by ring)
  · exact cn4_negAddCol hk (by decide : ¬ (3 : ℤ) ∣ -2) (-1) rfl rfl rfl rfl (by ring) (by ring)
  · exact chromaticNumber_exceptional_v hk hs
  · exact chromaticNumber_exceptional_vi ha (fun h ↦ hloop ⟨by omega, h.2⟩)

/-! ### Non-Exceptional $3$-Colorability Cases and Lemma 4.8 -/

private theorem exists_int_in_unit_interval (lo : ℚ) : ∃ z : ℤ, lo ≤ z ∧ (z : ℚ) < lo + 1 :=
  ⟨-Int.floor (-lo), by have := Int.floor_le (-lo); push_cast; linarith,
    by have := Int.lt_floor_add_one (-lo); push_cast; linarith⟩

private theorem colorable_three_of_reduced (M : Matrix (Fin 3) (Fin 2) ℤ)
    (h11 : 3 ≤ M 0 0) (h12 : M 0 1 = 0)
    (habs : |M 1 1| ≤ M 2 1) (h32 : 1 ≤ M 2 1) (h01 : ¬ (M 1 1 = 0 ∧ M 2 1 = 1)) :
    (sacgGraph M).Colorable 3 := by
  have hbd := abs_le.mp habs
  have h23 : ∃ α₂ α₃ : ℚ, ((1 : ℚ) / 3 ≤ α₂ ∧ α₂ ≤ 2 / 3) ∧
      ((1 : ℚ) / 3 ≤ α₃ ∧ α₃ ≤ 2 / 3) ∧ ∃ z₂ : ℤ, (M 1 1 : ℚ) * α₂ + (M 2 1 : ℚ) * α₃ = z₂ := by
    by_cases h1 : M 2 1 = 1
    · have : M 1 1 ≠ 0 := fun h ↦ h01 ⟨h, h1⟩
      rcases (by omega : M 1 1 = 1 ∨ M 1 1 = -1) with hm | hm <;>
        [exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, 1, by rw [hm, h1]; norm_num⟩;
         exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, 0, by rw [hm, h1]; norm_num⟩]
    · by_cases h2 : M 2 1 = 2
      · rcases (by omega : M 1 1 = -2 ∨ M 1 1 = -1 ∨ M 1 1 = 0 ∨ M 1 1 = 1 ∨ M 1 1 = 2)
            with hm | hm | hm | hm | hm <;>
          [exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, 0, by rw [hm, h2]; norm_num⟩;
           exact ⟨2 / 3, 1 / 3, by norm_num, by norm_num, 0, by rw [hm, h2]; norm_num⟩;
           exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, 1, by rw [hm, h2]; norm_num⟩;
           exact ⟨1 / 3, 1 / 3, by norm_num, by norm_num, 1, by rw [hm, h2]; norm_num⟩;
           exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, 2, by rw [hm, h2]; norm_num⟩]
      · have hge3 : (3 : ℚ) ≤ M 2 1 := by exact_mod_cast (by omega : 3 ≤ M 2 1)
        have hm32_pos : (0 : ℚ) < M 2 1 := by linarith
        obtain ⟨z, hlo, hz⟩ := exists_int_in_unit_interval ((M 1 1 : ℚ) / 2 + (M 2 1 : ℚ) / 3)
        refine ⟨1 / 2, ((z : ℚ) - (M 1 1 : ℚ) / 2) / (M 2 1 : ℚ), by norm_num,
          ⟨(le_div_iff₀ hm32_pos).mpr (by linarith), (div_le_iff₀ hm32_pos).mpr (by linarith)⟩,
          z, by rw [mul_div_cancel₀ _ (ne_of_gt hm32_pos)]; ring⟩
  rcases h23 with ⟨α₂, α₃, hα₂, hα₃, z₂, hz₂⟩
  have h11_ge : (3 : ℚ) ≤ M 0 0 := by exact_mod_cast h11
  have h11_pos : (0 : ℚ) < M 0 0 := by linarith
  let s : ℚ := (M 1 0 : ℚ) * α₂ + (M 2 0 : ℚ) * α₃
  obtain ⟨z₁, hlo₁, hz₁⟩ := exists_int_in_unit_interval (s + (M 0 0 : ℚ) / 3)
  refine colorable_three_of_rational_interval M ![((z₁ : ℚ) - s) / (M 0 0 : ℚ), α₂, α₃]
    (fun i ↦ ?_) (fun j ↦ ?_)
  · rcases fin3_cases i with rfl | rfl | rfl <;>
      [exact ⟨(le_div_iff₀ h11_pos).mpr (by linarith), (div_le_iff₀ h11_pos).mpr (by linarith)⟩;
       exact hα₂; exact hα₃]
  · rcases fin2_cases j with rfl | rfl <;> [refine ⟨z₁, ?_⟩; refine ⟨z₂, ?_⟩]
    · rw [Fin.sum_univ_three]; dsimp [s]; rw [mul_div_cancel₀ _ (ne_of_gt h11_pos)]; ring
    · rw [Fin.sum_univ_three]; dsimp; rw [h12, Int.cast_zero, zero_mul, zero_add]; exact hz₂

/-- Any loopless modified Hermite normal form matrix with $y_{11} \ge 3$ gives a $3$-colorable
SACG. -/
theorem colorable_three_of_isModifiedHNF_top_ge_three (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hM : IsModifiedHNF M) (hnoloop : ¬ HasLoops M) (h3 : 3 ≤ M 0 0) :
    (sacgGraph M).Colorable 3 := by
  by_cases hnonneg : 0 ≤ M 2 1
  · have h21_pos : 1 ≤ M 2 1 := by
      by_contra! hle; have h0 : M 2 1 = 0 := by omega
      have h11 : M 1 1 = 0 := by
        have := abs_le.mp hM.botRight_abs_le; rw [h0, abs_zero] at this; omega
      obtain ⟨i, hi⟩ := (hasNoZeroCols_iff M).mp hM.noZeroCols 1
      rcases fin3_cases i with rfl | rfl | rfl <;>
        first | exact absurd hM.topRight_zero hi | exact absurd h11 hi | exact absurd h0 hi
    have hnot : ¬ (M 1 1 = 0 ∧ M 2 1 = 1) := fun ⟨h11, h21⟩ ↦ hnoloop <| by
      rw [hasLoops_iff_of_isModifiedHNF M hM]
      exact Or.inr (funext fun i ↦ by fin_cases i <;> simp [hM.topRight_zero, h11, h21])
    exact colorable_three_of_reduced M h3 hM.topRight_zero
      (by simpa [abs_of_nonneg hnonneg] using hM.botRight_abs_le) h21_pos hnot
  · let M' := M * negColMatrix 1; have hlt0 : M 2 1 < 0 := lt_of_not_ge hnonneg
    have h11_eq : M 1 1 = M 2 1 := by
      have := hM.botRight_ge; have hbd := abs_le.mp hM.botRight_abs_le
      rw [abs_of_neg hlt0] at hbd; omega
    refine (colorable_mul_unimodular_iff M (isUnimodular_negColMatrix 1) 3).mp
      (colorable_three_of_reduced M' (by simpa [M'] using h3)
        (by simpa [M'] using hM.topRight_zero)
        (by simp [M', h11_eq, abs_of_neg hlt0]) (by simp [M']; linarith)
        (by rintro ⟨h, _⟩; simp [M', h11_eq] at h; linarith))

/-- Any modified Hermite normal form matrix with $y_{11} = 2$ gives a $3$-colorable SACG. -/
theorem colorable_three_of_isModifiedHNF_top_eq_two (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hM : IsModifiedHNF M) (h2 : M 0 0 = 2) : (sacgGraph M).Colorable 3 := by
  have hmod : M 1 1 ≡ M 2 1 [ZMOD 3] := hM.modThree_cond.resolve_left (by rw [h2]; decide)
  have h01 : M 0 1 = 0 := hM.topRight_zero
  have hrat : (3 : ℤ) ∣ M 1 0 + 2 * M 2 0 → (3 : ℤ) ∣ M 1 1 + 2 * M 2 1 →
      (sacgGraph M).Colorable 3 := fun ⟨q₀, hq₀⟩ ⟨q₁, hq₁⟩ ↦
    colorable_three_of_rational_interval M ![1 / 2, 1 / 3, 2 / 3]
      (fun i ↦ by fin_cases i <;> constructor <;> norm_num) fun j ↦ by
        rcases fin2_cases j with rfl | rfl
        · refine ⟨1 + q₀, ?_⟩
          rw [Fin.sum_univ_three]; dsimp; rw [h2]; push_cast
          linarith [show (M 1 0 : ℚ) + 2 * M 2 0 = 3 * q₀ by exact_mod_cast hq₀]
        · refine ⟨q₁, ?_⟩
          rw [Fin.sum_univ_three]; dsimp; rw [h01]
          linarith [show (M 1 1 : ℚ) + 2 * M 2 1 = 3 * q₁ by exact_mod_cast hq₁]
  have hzmod (u₁ u₂ : ZMod 3) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
      (hs : (M 1 0 : ZMod 3) * u₁ + (M 2 0 : ZMod 3) * u₂ ≠ 0)
      (hc : (M 1 1 : ZMod 3) * u₁ + (M 2 1 : ZMod 3) * u₂ = 0) : (sacgGraph M).Colorable 3 := by
    let s : ZMod 3 := (M 1 0 : ZMod 3) * u₁ + (M 2 0 : ZMod 3) * u₂
    refine colorable_three_of_zmod_hom M ![s, u₁, u₂] (fun i ↦ by fin_cases i <;> assumption)
      fun j ↦ ?_
    rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_three] <;> dsimp
    · rw [h2]; push_cast
      rw [show (2 : ZMod 3) * s + (M 1 0 : ZMod 3) * u₁ + (M 2 0 : ZMod 3) * u₂ =
        ((2 : ZMod 3) + 1) * s by dsimp [s]; ring, show (2 : ZMod 3) + 1 = 0 by decide, zero_mul]
    · rw [h01, Int.cast_zero, zero_mul, zero_add]; exact hc
  by_cases h3_11 : (3 : ℤ) ∣ M 1 1
  · have hc1 : (M 1 1 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3_11
    have hc2 : (M 2 1 : ZMod 3) = 0 := (ZMod.intCast_eq_intCast_iff _ _ 3).mpr hmod ▸ hc1
    have h3_21 : (3 : ℤ) ∣ M 2 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc2
    by_cases h3_10 : (3 : ℤ) ∣ M 1 0
    · by_cases h3_20 : (3 : ℤ) ∣ M 2 0
      · exact hrat (dvd_add h3_10 (dvd_mul_of_dvd_right h3_20 2))
          (dvd_add h3_11 (dvd_mul_of_dvd_right h3_21 2))
      · exact hzmod 1 1 (by decide) (by decide)
          (by simpa [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3_10] using
            mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h3_20) (by simp [hc1, hc2])
    · have hne := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h3_10
      by_cases hsum : (M 1 0 : ZMod 3) * 1 + (M 2 0 : ZMod 3) * 1 = 0
      · exact hzmod 2 1 (by decide) (by decide)
          (fun h2eq ↦ hne (by linear_combination h2eq - hsum)) (by simp [hc1, hc2])
      · exact hzmod 1 1 (by decide) (by decide) hsum (by simp [hc1, hc2])
  · by_cases h3_diff : (3 : ℤ) ∣ M 1 0 - M 2 0
    · refine hrat ?_ ?_
      · rw [show M 1 0 + 2 * M 2 0 = (M 1 0 - M 2 0) + 3 * M 2 0 by ring]
        exact dvd_add h3_diff (dvd_mul_right 3 _)
      · rw [show M 1 1 + 2 * M 2 1 = (M 1 1 - M 2 1) + 3 * M 2 1 by ring]
        exact dvd_add (Int.modEq_iff_dvd.mp hmod.symm) (dvd_mul_right 3 _)
    · refine hzmod 1 2 (by decide) (by decide) (fun h0 ↦ h3_diff ?_) ?_
      · change ((3 : ℕ) : ℤ) ∣ M 1 0 - M 2 0; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; linear_combination h0 - (by decide : (3 : ZMod 3) = 0) * (M 2 0 : ZMod 3)
      · rw [← (ZMod.intCast_eq_intCast_iff _ _ 3).mpr hmod]
        linear_combination (by decide : (1 + 2 : ZMod 3) = 0) * (M 1 1 : ZMod 3)

/-- Three-Divisible Row Lemma: if row $0$ of a $3 \times 2$ matrix with no zero rows is divisible
by $3$ and its SACG has no loops, then its SACG is $3$-colorable. -/
theorem three_divisible_row_lemma (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hnoloop : ¬ HasLoops M)
    (h30 : (3 : ℤ) ∣ M 0 0) (h31 : (3 : ℤ) ∣ M 0 1) : (sacgGraph M).Colorable 3 := by
  obtain ⟨U₁, hU₁, hgcd, hzero⟩ := exists_unimodular_row_gcd M
  let M₁ := M * U₁; change M₁ 0 1 = 0 at hzero
  have hnoloop₁ : ¬ HasLoops M₁ := by simpa [M₁, hasLoops_mul_unimodular M hU₁] using hnoloop
  have h11_3 : 3 ≤ M₁ 0 0 := Int.le_of_dvd
    (by change (M * U₁) 0 0 > 0; rw [hgcd]; exact gcd_pos_of_row0_nonzero M hrows)
    (by dsimp [M₁]; rw [Matrix.mul_apply, Fin.sum_univ_two]
        exact dvd_add (dvd_mul_of_dvd_left h30 _) (dvd_mul_of_dvd_left h31 _))
  by_cases hcol1 : ∀ i : Fin 3, M₁ i 1 = 0
  · let M' : Matrix (Fin 3) (Fin 1) ℤ := Matrix.of fun i j ↦ M₁ i ((1 : Fin 2).succAbove j)
    have hnoloop' : ¬ HasLoops M' := by
      rwa [hasLoops_congr_heubergerSubgroup (heubergerSubgroup_deleteZeroCol M₁ 1 hcol1)]
    have hcol' : (sacgGraph M').Colorable 3 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp <| by
        rcases Int.even_or_odd (∑ i : Fin 3, M' i 0) with hev | hod <;>
          first | (rw [tomato_cage_even (by decide) M' hnoloop' hev]; norm_num) |
            (rw [tomato_cage_odd M' hnoloop' hod]; norm_num)
    exact (colorable_mul_unimodular_iff M hU₁ 3).mp
      (hcol'.of_hom (sacgGraph_deleteZeroCol_iso M₁ 1 hcol1).symm.toHom)
  · push Not at hcol1; obtain ⟨i₀, hi₀⟩ := hcol1
    have hne : M₁ 1 1 ≠ 0 ∨ M₁ 2 1 ≠ 0 := by rcases fin3_cases i₀ with rfl | rfl | rfl <;>
      first | exact absurd hzero hi₀ | exact Or.inl hi₀ | exact Or.inr hi₀
    obtain ⟨P, U₂, hP, _, hU₂, h00, h01, _, habs, _, hpos⟩ := exists_col1_ordered M₁ hzero
    let M₂ := P * M₁ * U₂; change M₂ 0 0 = M₁ 0 0 at h00; change M₂ 0 1 = 0 at h01
    have hnoloop₂ : ¬ HasLoops M₂ := by
      simpa [M₂, hasLoops_mul_unimodular _ hU₂, hasLoops_signedPerm_mul M₁ hP] using hnoloop₁
    have hnot : ¬ (M₂ 1 1 = 0 ∧ M₂ 2 1 = 1) := fun ⟨h11, h21⟩ ↦ hnoloop₂ <|
      (hasLoops_iff _).mpr ⟨2, ![0, 1], funext fun i ↦ by
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h11, h21]⟩
    exact (colorable_mul_unimodular_iff M hU₁ 3).mp ((colorable_signedPerm_mul_iff M₁ hP 3).mp
      ((colorable_mul_unimodular_iff (P * M₁) hU₂ 3).mp
        (colorable_three_of_reduced M₂ (h00.symm ▸ h11_3) h01 habs (hpos hne) hnot)))

end Papers.arxiv_2511_10813
