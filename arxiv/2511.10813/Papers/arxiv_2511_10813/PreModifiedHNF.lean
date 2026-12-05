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

public import Papers.arxiv_2511_10813.ModifiedHNF
public import Papers.arxiv_2511_10813.TriTriangle

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pre-Modified Hermite Normal Form, Four-Row Lemma, and Case 1

Formalization of Proposition 4.11 (`exists_preModifiedHNF`, with full-rank hypothesis), Lemma 5.1
(`four_by_two_three_divisible_row_lemma`), and Case 1 of the main theorem (`thm_main_case1`,
`thm_main_case1_pair`) for `arXiv:2511.10813` (*Four plane unit vectors generate a $3$-colorable
graph*).

## Main declarations

* `exists_preModifiedHNF`: full-rank $4 \times 2$ reduction to pre-modified HNF (`Prop 4.11`).
* `four_by_two_three_divisible_row_lemma`: $3$-colorability when a row is divisible by $3$
  (`Lem 5.1`).
* `triTriangle_colorable_three_or_four`, `thm_main_case1`, `thm_main_case1_pair`: reduction of
  Case 1 pairs with $3 \mid r_i \pm r_j$ to $3$-colorability or `IsTriTriangleFour`.
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-! ### Elementary Helpers, Signed Permutations, Rank, and Row GCD -/

private theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

private theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem zmod3_pm_of_ne_zero {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    a = b ∨ a = -b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    first | exact absurd rfl ha | exact absurd rfl hb | decide

private theorem zmod3_exists_mul_eq {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u : ZMod 3, u ≠ 0 ∧ a * u = b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    first | exact absurd rfl ha | exact absurd rfl hb |
      exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩

private def signedPermMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦ if j = σ i then ε i else 0

private theorem isSignedPermMatrix_signedPermMatrix {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ε : Fin m → ℤ) (hε : ∀ i : Fin m, ε i = 1 ∨ ε i = -1) :
    IsSignedPermMatrix (signedPermMatrix σ ε) :=
  (isSignedPermMatrix_iff _).mpr ⟨σ, ε, hε, rfl⟩

private theorem signedPermMatrix_mul_apply {m r : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ)
    (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) (j : Fin r) :
    (signedPermMatrix σ ε * M) i j = ε i * M (σ i) j := by
  simp [signedPermMatrix, Matrix.mul_apply]

private theorem swap23_val : Equiv.swap (2 : Fin 4) 3 0 = 0 ∧ Equiv.swap (2 : Fin 4) 3 1 = 1 ∧
    Equiv.swap (2 : Fin 4) 3 2 = 3 ∧ Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide

private theorem swap13_val : Equiv.swap (1 : Fin 4) 3 0 = 0 ∧ Equiv.swap (1 : Fin 4) 3 1 = 3 ∧
    Equiv.swap (1 : Fin 4) 3 2 = 2 ∧ Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide

private theorem hasNoZeroRows_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    HasNoZeroRows (M * U) ↔ HasNoZeroRows M := by
  have hfwd : ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : Matrix (Fin r) (Fin r) ℤ),
      HasNoZeroRows (A * B) → HasNoZeroRows A := fun A B hAB i ↦ by
    obtain ⟨j, hj⟩ := (hasNoZeroRows_iff _).mp hAB i; by_contra! hA; apply hj
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k, zero_mul]
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  exact ⟨hfwd M U, fun hM ↦ hfwd (M * U) V (by rwa [Matrix.mul_assoc, hUV, Matrix.mul_one])⟩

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
    have hsp : Submodule.span ℚ (Set.range MQ.col) ≤ Submodule.span ℚ {MQ.col (1 - j₀)} := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j <;> fin_cases j₀ <;>
        first | (rw [hcol0]; exact Submodule.zero_mem _) | exact Submodule.subset_span rfl
    exact (Submodule.finrank_mono hsp).trans
      ((finrank_span_le_card _).trans (by rw [Set.toFinset_singleton, Finset.card_singleton]))
  change Matrix.rank MQ = 2 at hrank; omega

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
  rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, ε, hε, rfl⟩; intro i ⟨h0, h1⟩; apply h (σ i)
  have hrow (j : Fin 2) (hj : (3 : ℤ) ∣ (signedPermMatrix σ ε * M) i j) :
      (3 : ℤ) ∣ M (σ i) j := by
    rw [signedPermMatrix_mul_apply] at hj; rcases hε i with hs | hs <;> simpa [hs] using hj
  exact ⟨hrow 0 h0, hrow 1 h1⟩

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

private theorem exists_int_in_unit_interval (lo : ℚ) :
    ∃ z : ℤ, lo ≤ z ∧ (z : ℚ) < lo + 1 :=
  ⟨-Int.floor (-lo), by have := Int.floor_le (-lo); push_cast; linarith,
    by have := Int.lt_floor_add_one (-lo); push_cast; linarith⟩

private theorem exists_linear_combo_int (c₁ c₂ off r₁ r₂ : ℚ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hw : 1 ≤ 2 * (|c₁| * r₁ + |c₂| * r₂)) :
    ∃ (η₁ η₂ : ℚ) (z : ℤ), |η₁| ≤ r₁ ∧ |η₂| ≤ r₂ ∧ c₁ * η₁ + c₂ * η₂ + off = z := by
  let H : ℚ := |c₁| * r₁ + |c₂| * r₂; have hH_pos : 0 < H := by linarith
  obtain ⟨z, hlo, hhi⟩ := exists_int_in_unit_interval (off - H); let t : ℚ := (z : ℚ) - off
  have ht_bd : |t| ≤ H := abs_le.mpr ⟨by linarith, by linarith⟩
  have hη_bd (c r : ℚ) (hc : c ≠ 0) (hr : 0 ≤ r) : |t * (|c| * r) / (c * H)| ≤ r := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_abs, abs_of_nonneg hr, abs_of_pos hH_pos,
      show |t| * (|c| * r) / (|c| * H) = r * (|t| / H) by
        have hcn : |c| ≠ 0 := abs_ne_zero.mpr hc; field_simp]
    have : |t| / H ≤ 1 := (div_le_one hH_pos).mpr ht_bd
    nlinarith
  refine ⟨t * (|c₁| * r₁) / (c₁ * H), t * (|c₂| * r₂) / (c₂ * H), z,
    hη_bd c₁ r₁ hc₁ hr₁, hη_bd c₂ r₂ hc₂ hr₂, ?_⟩
  have hsum : c₁ * (t * (|c₁| * r₁) / (c₁ * H)) + c₂ * (t * (|c₂| * r₂) / (c₂ * H)) = t := by
    change c₁ * (t * (|c₁| * r₁) / (c₁ * (|c₁| * r₁ + |c₂| * r₂))) +
      c₂ * (t * (|c₂| * r₂) / (c₂ * (|c₁| * r₁ + |c₂| * r₂))) = t
    have hH_ne : |c₁| * r₁ + |c₂| * r₂ ≠ 0 := ne_of_gt hH_pos
    field_simp
  rw [hsum]; dsimp [t]; ring

/-! ### Proposition 4.11: Existence of Pre-Modified Hermite Normal Form -/

private theorem exists_mHNF_row0_diag (N : Matrix (Fin 3) (Fin 2) ℤ)
    (hrows : HasNoZeroRows N) (hcols : HasNoZeroCols N)
    (h00 : 0 < N 0 0) (h01 : N 0 1 = 0) (habs : |N 1 1| ≤ N 2 1)
    (hmod : (3 : ℤ) ∣ N 0 0 ∨ N 1 1 ≡ N 2 1 [ZMOD 3]) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      (P = 1 ∨ P = negRowMatrix 0) ∧ IsSignedPermMatrix P ∧ IsUnimodular U ∧
      IsModifiedHNF (P * N * U) := by
  have h21_nn : 0 ≤ N 2 1 := (abs_nonneg _).trans habs; have h21_pos : 1 ≤ N 2 1 := by
    obtain ⟨i, hi⟩ := (hasNoZeroCols_iff N).mp hcols 1
    rcases fin3_cases i with rfl | rfl | rfl <;>
      [exact absurd h01 hi; have := abs_pos.mpr hi; skip] <;> omega
  let b : ℤ := if N 1 1 ≠ 0 then N 1 1 else N 2 1
  let x : ℤ := if N 1 1 ≠ 0 then N 1 0 else N 2 0
  have hb : b ≠ 0 := by dsimp [b]; split_ifs <;> omega
  let d : ℤ := |b|; have hd : 0 < d := abs_pos.mpr hb; let s : ℤ := if 0 ≤ b then 1 else -1
  have hsb : s * b = d := by
    dsimp [s, d]; split_ifs with h <;>
      [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]]
  let r : ℤ := x % d; let k : ℤ := x / d; have hdiv : d * k + r = x := Int.mul_ediv_add_emod x d
  have hr0 := Int.emod_nonneg x (ne_of_gt hd); have hrd := Int.emod_lt_of_pos x hd
  obtain ⟨q, ε, hε, h1, h2⟩ : ∃ q ε : ℤ,
      (ε = 1 ∨ ε = -1) ∧ -|b| ≤ 2 * (ε * (x + q * b)) ∧ ε * (x + q * b) ≤ 0 := by
    by_cases h2r : 2 * r ≤ d
    · have hc : -1 * (x + (-k) * s * b) = -r := by rw [mul_assoc (-k), hsb, ← hdiv]; ring
      exact ⟨(-k) * s, -1, Or.inr rfl, by rw [hc]; linarith, by rw [hc]; linarith⟩
    · have hc : 1 * (x + (-k - 1) * s * b) = r - d := by
        rw [mul_assoc (-k - 1), hsb, ← hdiv]; ring
      exact ⟨(-k - 1) * s, 1, Or.inl rfl, by rw [hc]; linarith, by rw [hc]; linarith⟩
  let P : Matrix (Fin 3) (Fin 3) ℤ := if ε = 1 then 1 else negRowMatrix 0
  let U : Matrix (Fin 2) (Fin 2) ℤ :=
    addColMatrix 1 0 q * (if ε = 1 then 1 else negColMatrix 0)
  have hP_or : P = 1 ∨ P = negRowMatrix 0 := by
    dsimp [P]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hP : IsSignedPermMatrix P :=
    hP_or.elim (fun h ↦ h ▸ isSignedPermMatrix_one 3)
      (fun h ↦ h ▸ isSignedPermMatrix_negRowMatrix 0)
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hU : IsUnimodular U := (isUnimodular_addColMatrix hne q).mul
    (by split_ifs <;> [exact isUnimodular_one 2; exact isUnimodular_negColMatrix 0])
  have hent : (P * N * U) 0 0 = N 0 0 ∧ (P * N * U) 0 1 = 0 ∧
      (∀ i : Fin 3, (P * N * U) i 1 = N i 1) ∧
      (P * N * U) 1 0 = ε * (N 1 0 + q * N 1 1) ∧
      (P * N * U) 2 0 = ε * (N 2 0 + q * N 2 1) := by
    rcases hε with rfl | rfl <;> refine ⟨?_, ?_, fun i ↦ ?_, ?_, ?_⟩ <;>
      first
      | (fin_cases i <;> simp [P, U, ← Matrix.mul_assoc, mul_addColMatrix_apply _ hne, h01])
      | simp [P, U, ← Matrix.mul_assoc, mul_addColMatrix_apply _ hne, h01]
  refine ⟨P, U, hP_or, hP, hU,
    (hasNoZeroRows_mul_unimodular _ hU).mpr ((hasNoZeroRows_signedPerm_mul N hP).mpr hrows),
    (hasNoZeroCols_iff _).mpr (fun j ↦ by rcases fin2_cases j with rfl | rfl <;>
      [exact ⟨0, by rw [hent.1]; omega⟩; exact ⟨2, by rw [hent.2.2.1 2]; omega⟩]),
    by rw [hent.1]; exact h00, hent.2.1,
    by rw [hent.1, hent.2.2.1 1, hent.2.2.1 2]; exact hmod,
    by rw [hent.2.2.1 1, hent.2.2.1 2]; have := le_abs_self (N 1 1); omega,
    by rw [hent.2.2.1 1, hent.2.2.1 2, abs_of_nonneg h21_nn]; exact habs, ?_⟩
  rw [hent.2.2.1 1, hent.2.2.1 2, hent.2.2.2.1, hent.2.2.2.2]
  by_cases h11 : N 1 1 = 0 <;> simp only [b, x, h11, ne_eq, not_true_eq_false,
    not_false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩

private theorem preHNF_of_collapse (C : Matrix (Fin 3) (Fin 4) ℤ)
    (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hneg : C * (negRowMatrix (0 : Fin 4) * M) = negRowMatrix (0 : Fin 3) * (C * M))
    (h00 : 0 < (C * M) 0 0) (h01 : (C * M) 0 1 = 0)
    (habs : |(C * M) 1 1| ≤ (C * M) 2 1) (h21 : 0 < (C * M) 2 1)
    (hmod : (3 : ℤ) ∣ (C * M) 0 0 ∨ (C * M) 1 1 ≡ (C * M) 2 1 [ZMOD 3]) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧
      (¬ HasNoZeroRows (C * (P * M * U)) ∨ IsModifiedHNF (C * (P * M * U))) := by
  let N := C * M
  by_cases hNrows : HasNoZeroRows N
  · have hNcols : HasNoZeroCols N := (hasNoZeroCols_iff N).mpr fun j ↦ by
      rcases fin2_cases j with rfl | rfl <;> [exact ⟨0, ne_of_gt h00⟩; exact ⟨2, ne_of_gt h21⟩]
    obtain ⟨P₃, U, hP₃_or, _, hU, hMHNF⟩ :=
      exists_mHNF_row0_diag N hNrows hNcols h00 h01 habs hmod
    rcases hP₃_or with rfl | rfl
    · exact ⟨1, U, isSignedPermMatrix_one 4, hU,
        Or.inr (by simpa [N, Matrix.mul_assoc] using hMHNF)⟩
    · exact ⟨negRowMatrix 0, U, isSignedPermMatrix_negRowMatrix 0, hU,
        Or.inr (by rwa [← Matrix.mul_assoc C, hneg])⟩
  · exact ⟨1, 1, isSignedPermMatrix_one 4, isUnimodular_one 2, Or.inl (by simpa [N] using hNrows)⟩

private theorem preHNF_of_collapse23 (M : Matrix (Fin 4) (Fin 2) ℤ)
    (h00 : 0 < M 0 0) (h01 : M 0 1 = 0)
    (habs : |M 1 1 + M 2 1| ≤ M 3 1) (h31 : 0 < M 3 1)
    (hmod : (3 : ℤ) ∣ M 0 0 ∨ M 1 1 + M 2 1 ≡ M 3 1 [ZMOD 3]) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧ IsPreModifiedHNF (P * M * U) := by
  obtain ⟨P, U, hP, hU, h⟩ := preHNF_of_collapse collapseMatrix23 M
    (by ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> simp)
    (by simp [h00]) (by simp [h01]) (by simp [habs]) (by simp [h31]) (by simp [hmod])
  exact ⟨P, U, hP, hU, (isPreModifiedHNF_iff _).mpr (Or.inr (Or.inl h))⟩

private theorem preHNF_of_collapse34 (M : Matrix (Fin 4) (Fin 2) ℤ)
    (h00 : 0 < M 0 0) (h01 : M 0 1 = 0)
    (habs : |M 1 1| ≤ M 2 1 + M 3 1) (h23 : 0 < M 2 1 + M 3 1)
    (hmod : (3 : ℤ) ∣ M 0 0 ∨ M 1 1 ≡ M 2 1 + M 3 1 [ZMOD 3]) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧ IsPreModifiedHNF (P * M * U) := by
  obtain ⟨P, U, hP, hU, h⟩ := preHNF_of_collapse collapseMatrix34 M
    (by ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> simp)
    (by simp [h00]) (by simp [h01]) (by simp [habs]) (by simp [h23]) (by simp [hmod])
  exact ⟨P, U, hP, hU, (isPreModifiedHNF_iff _).mpr (Or.inr (Or.inr h))⟩

private theorem exists_signedPerm_pair_to_01 (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hdiv : ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℤ, IsSignedPermMatrix P ∧
      (3 : ℤ) ∣ (P * M) 0 0 + (P * M) 1 0 ∧ (3 : ℤ) ∣ (P * M) 0 1 + (P * M) 1 1 := by
  rcases hdiv with ⟨i, j, ε, hij, hε, h30, h31⟩
  let Q₁ := swapRowMatrix (0 : Fin 4) i; let j' := Equiv.swap (0 : Fin 4) i j
  have hj'0 : j' ≠ 0 := fun h ↦ hij (by
    have h1 := congrArg (Equiv.swap (0 : Fin 4) i) h; simpa [j'] using h1.symm)
  let Q₂ := swapRowMatrix (1 : Fin 4) j'
  let Q₃ : Matrix (Fin 4) (Fin 4) ℤ := if ε = 1 then 1 else negRowMatrix 1
  have hQ₃ : IsSignedPermMatrix Q₃ := by
    dsimp [Q₃]; split_ifs <;>
      [exact isSignedPermMatrix_one 4; exact isSignedPermMatrix_negRowMatrix 1]
  have h0_eq : Equiv.swap (1 : Fin 4) j' 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) hj'0.symm
  have hr0 (c : Fin 2) : (Q₃ * Q₂ * Q₁ * M) 0 c = M i c := by
    have hq3 : ∀ A : Matrix (Fin 4) (Fin 2) ℤ, (Q₃ * A) 0 c = A 0 c := fun A ↦ by
      dsimp [Q₃]; split_ifs <;> simp
    rw [Matrix.mul_assoc (Q₃ * Q₂) Q₁ M, Matrix.mul_assoc Q₃ Q₂ (Q₁ * M), hq3,
      swapRowMatrix_mul_apply, h0_eq, swapRowMatrix_mul_apply, Equiv.swap_apply_left]
  have hr1 (c : Fin 2) : (Q₃ * Q₂ * Q₁ * M) 1 c = ε * M j c := by
    have hq3 : ∀ A : Matrix (Fin 4) (Fin 2) ℤ, (Q₃ * A) 1 c = ε * A 1 c := fun A ↦ by
      rcases hε with rfl | rfl <;> simp [Q₃]
    rw [Matrix.mul_assoc (Q₃ * Q₂) Q₁ M, Matrix.mul_assoc Q₃ Q₂ (Q₁ * M), hq3,
      swapRowMatrix_mul_apply, Equiv.swap_apply_left, swapRowMatrix_mul_apply]; simp [j']
  exact ⟨Q₃ * Q₂ * Q₁, (hQ₃.mul (isSignedPermMatrix_swapRowMatrix 1 j')).mul
    (isSignedPermMatrix_swapRowMatrix 0 i),
    by rw [hr0 0, hr1 0]; exact h30, by rw [hr0 1, hr1 1]; exact h31⟩

private theorem lift_p3_collapse12 (P₃ : Matrix (Fin 3) (Fin 3) ℤ) (hP₃ : IsSignedPermMatrix P₃)
    (hR1 : P₃ 0 1 = 0) (hR2 : P₃ 0 2 = 0) (M : Matrix (Fin 4) (Fin 2) ℤ) :
    ∃ P₄ : Matrix (Fin 4) (Fin 4) ℤ, IsSignedPermMatrix P₄ ∧
      collapseMatrix12 * (P₄ * M) = P₃ * (collapseMatrix12 * M) := by
  rcases (isSignedPermMatrix_iff P₃).mp hP₃ with ⟨σ₃, ε₃, hε₃, rfl⟩; have hσ0 : σ₃ 0 = 0 := by
    rcases fin3_cases (σ₃ 0) with h | h | h
    · exact h
    · simp [h] at hR1; rcases hε₃ 0 with hs | hs <;> simp [hs] at hR1
    · simp [h] at hR2; rcases hε₃ 0 with hs | hs <;> simp [hs] at hR2
  have hσ12 : (σ₃ 1 = 1 ∧ σ₃ 2 = 2) ∨ (σ₃ 1 = 2 ∧ σ₃ 2 = 1) := by
    have h01 : σ₃ 1 ≠ 0 := fun h ↦ by have := σ₃.injective (h.trans hσ0.symm); contradiction
    have h02 : σ₃ 2 ≠ 0 := fun h ↦ by have := σ₃.injective (h.trans hσ0.symm); contradiction
    have h12 : σ₃ 1 ≠ σ₃ 2 := fun h ↦ by have := σ₃.injective h; contradiction
    rcases fin3_cases (σ₃ 1) with h1 | h1 | h1 <;> rcases fin3_cases (σ₃ 2) with h2 | h2 | h2 <;>
      first | exact absurd h1 h01 | exact absurd h2 h02 |
        exact absurd (h1.trans h2.symm) h12 | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
  let σ₄ : Equiv.Perm (Fin 4) := if σ₃ 1 = 1 then Equiv.refl _ else Equiv.swap 2 3
  let ε₄ : Fin 4 → ℤ := ![ε₃ 0, ε₃ 0, ε₃ 1, ε₃ 2]
  have hε₄ : ∀ i : Fin 4, ε₄ i = 1 ∨ ε₄ i = -1 := fun i ↦ by
    fin_cases i <;> [exact hε₃ 0; exact hε₃ 0; exact hε₃ 1; exact hε₃ 2]
  refine ⟨signedPermMatrix σ₄ ε₄, isSignedPermMatrix_signedPermMatrix σ₄ ε₄ hε₄, ?_⟩
  ext i j
  have hL (σ : Equiv.Perm (Fin 4)) (r : Fin 4) :
      (signedPermMatrix σ ε₄ * M) r j = ε₄ r * M (σ r) j :=
    signedPermMatrix_mul_apply σ ε₄ M r j
  have hR : (Matrix.of (fun r c ↦ if c = σ₃ r then ε₃ r else 0) * (collapseMatrix12 * M)) i j =
      ε₃ i * (collapseMatrix12 * M) (σ₃ i) j := by
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hR]; rcases hσ12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsw : σ₄ = Equiv.refl (Fin 4) := ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [hL, hsw, ε₄, hσ0, h1, h2]; ring
  · have hsw : σ₄ = Equiv.swap 2 3 :=
      ite_eq_right_iff.mpr (fun h ↦ by rw [h1] at h; exact absurd h (by decide))
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [hL, hsw, ε₄, hσ0, h1, h2, swap23_val]; ring

private theorem det_zero_of_rank_lt_two (Z : Matrix (Fin 3) (Fin 2) ℤ)
    (hrank : Matrix.rank (Z.map (Int.castRingHom ℚ)) < 2) (i k : Fin 3) :
    Z i 0 * Z k 1 - Z i 1 * Z k 0 = 0 := by
  by_contra hne; let ZQ := Z.map (Int.castRingHom ℚ)
  have hneQ : (Z i 0 : ℚ) * (Z k 1 : ℚ) - (Z i 1 : ℚ) * (Z k 0 : ℚ) ≠ 0 := by exact_mod_cast hne
  have hli : LinearIndependent ℚ (Matrix.col ZQ) := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hi := congrFun hc i; have hk := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Fin.sum_univ_two,
      ZQ, Matrix.map_apply, eq_intCast, Pi.zero_apply] at hi hk
    have hc0 : c 0 = 0 := mul_left_cancel₀ hneQ <| by linear_combination Z k 1 * hi - Z i 1 * hk
    have hc1 : c 1 = 0 := mul_left_cancel₀ hneQ <| by linear_combination Z i 0 * hk - Z k 0 * hi
    fin_cases j <;> assumption
  have hrk : Matrix.rank ZQ = 2 := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  change Matrix.rank ZQ < 2 at hrank; omega

private theorem exists_preModifiedHNF_case1_lowRank (M₁ : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows₁ : HasNoZeroRows M₁) (hrank₁ : Matrix.rank (M₁.map (Int.castRingHom ℚ)) = 2)
    (hZrank : Matrix.rank ((collapseMatrix12 * M₁).map (Int.castRingHom ℚ)) < 2) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧ IsPreModifiedHNF (P * M₁ * U) := by
  let S₀ := swapRowMatrix (0 : Fin 4) 2
  have hS₀ := isSignedPermMatrix_swapRowMatrix (0 : Fin 4) 2
  obtain ⟨U₁, hU₁, hgcd, hzero⟩ := exists_unimodular_row_gcd (S₀ * M₁); let M₂ := M₁ * U₁
  have hM₂_rank : Matrix.rank (M₂.map (Int.castRingHom ℚ)) = 2 :=
    (rank_mul_unimodular M₁ hU₁).trans hrank₁
  have hsw (c : Fin 2) : (S₀ * M₁ * U₁) 0 c = M₂ 2 c := by
    rw [Matrix.mul_assoc, swapRowMatrix_mul_apply]; rfl
  have hM₂_20 : 0 < M₂ 2 0 := (hsw 0 ▸ hgcd) ▸
    gcd_pos_of_row0_nonzero (S₀ * M₁) ((hasNoZeroRows_signedPerm_mul M₁ hS₀).mpr hrows₁)
  have hM₂_21 : M₂ 2 1 = 0 := (hsw 1).symm.trans hzero; let Z' := collapseMatrix12 * M₂
  have hZ'_rank : Matrix.rank (Z'.map (Int.castRingHom ℚ)) < 2 := by
    rw [show Z' = (collapseMatrix12 * M₁) * U₁ by simp [Z', M₂, Matrix.mul_assoc],
      rank_mul_unimodular _ hU₁]
    exact hZrank
  have hdet01 := det_zero_of_rank_lt_two Z' hZ'_rank 0 1
  have hdet21 := det_zero_of_rank_lt_two Z' hZ'_rank 2 1
  have hZ'10 : Z' 1 0 = M₂ 2 0 := collapseMatrix12_mul_row1 M₂ 0
  have hZ'11 : Z' 1 1 = 0 := by dsimp [Z']; rw [collapseMatrix12_mul_row1, hM₂_21]
  rw [hZ'10, hZ'11, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hdet01 hdet21
  have hsum01 : M₂ 0 1 + M₂ 1 1 = 0 := by
    rw [← collapseMatrix12_mul_row0 M₂ 1]; exact hdet01.resolve_right (ne_of_gt hM₂_20)
  have hM₂_31 : M₂ 3 1 = 0 := by
    rw [← collapseMatrix12_mul_row2 M₂ 1]; exact hdet21.resolve_right (ne_of_gt hM₂_20)
  have hM₂_01_ne : M₂ 0 1 ≠ 0 := fun h0 ↦ by
    obtain ⟨i, hi⟩ := (hasNoZeroCols_iff M₂).mp (hasNoZeroCols_of_rank_eq_two M₂ hM₂_rank) 1
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      first | exact hi h0 | exact hi hM₂_21 | exact hi hM₂_31 | omega
  let U₂ : Matrix (Fin 2) (Fin 2) ℤ := if 0 ≤ M₂ 0 1 then 1 else negColMatrix 1
  have hU₂ : IsUnimodular U₂ := by
    dsimp [U₂]; split_ifs <;> [exact isUnimodular_one 2; exact isUnimodular_negColMatrix 1]
  let M₃ := M₂ * U₂
  have hb_pos : 0 < M₃ 0 1 := by dsimp [M₃, U₂]; split_ifs with h <;> simp <;> omega
  have h3_11 : M₃ 1 1 = -M₃ 0 1 := by dsimp [M₃, U₂]; split_ifs <;> simp <;> omega
  have h3_20 : 0 < M₃ 2 0 := by dsimp [M₃, U₂]; split_ifs <;> simpa using hM₂_20
  have h3_21 : M₃ 2 1 = 0 := by dsimp [M₃, U₂]; split_ifs <;> simpa using hM₂_21
  have h3_31 : M₃ 3 1 = 0 := by dsimp [M₃, U₂]; split_ifs <;> simpa using hM₂_31
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hσ_val : σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 3 ∧ σ 3 = 1 := by decide
  let ε : Fin 4 → ℤ := ![1, 1, 1, -1]; let Q := signedPermMatrix σ ε
  have hQ := isSignedPermMatrix_signedPermMatrix σ ε (fun i ↦ by fin_cases i <;> simp [ε])
  obtain ⟨P, U₃, hP, hU₃, hpre⟩ := preHNF_of_collapse23 (Q * M₃)
    (by rw [signedPermMatrix_mul_apply, hσ_val.1]; simpa [ε] using h3_20)
    (by simp [Q, signedPermMatrix_mul_apply, hσ_val.1, ε, h3_21])
    (by simp [Q, signedPermMatrix_mul_apply, hσ_val, ε, h3_31, h3_11, abs_of_pos hb_pos])
    (by rw [signedPermMatrix_mul_apply, hσ_val.2.2.2]; simpa [ε, h3_11] using hb_pos)
    (Or.inr (by simp [Q, signedPermMatrix_mul_apply, hσ_val, ε, h3_31, h3_11]))
  exact ⟨P * Q, (U₁ * U₂) * U₃, hP.mul hQ, (hU₁.mul hU₂).mul hU₃,
    by simpa only [M₃, M₂, Matrix.mul_assoc] using hpre⟩

private theorem exists_nonneg_rows123 (M : Matrix (Fin 4) (Fin 2) ℤ) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℤ, IsSignedPermMatrix P ∧
      (∀ j : Fin 2, (P * M) 0 j = M 0 j) ∧
      0 ≤ (P * M) 1 1 ∧ 0 ≤ (P * M) 2 1 ∧ 0 ≤ (P * M) 3 1 ∧
      (∀ i : Fin 4, i ≠ 0 → (P * M) i 1 = M i 1 ∨ (P * M) i 1 = -M i 1) := by
  let ε : Fin 4 → ℤ :=
    ![1, if 0 ≤ M 1 1 then 1 else -1, if 0 ≤ M 2 1 then 1 else -1, if 0 ≤ M 3 1 then 1 else -1]
  have hε : ∀ i : Fin 4, ε i = 1 ∨ ε i = -1 := fun i ↦ by
    fin_cases i <;> dsimp [ε] <;> first | exact Or.inl rfl | (split_ifs <;> simp)
  have hnn (i : Fin 4) (hi : i ≠ 0) :
      0 ≤ (signedPermMatrix (Equiv.refl _) ε * M) i 1 := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    all_goals simp [signedPermMatrix_mul_apply, ε]; split_ifs <;> omega
  refine ⟨signedPermMatrix (Equiv.refl _) ε, isSignedPermMatrix_signedPermMatrix _ ε hε,
    fun j ↦ by simp [signedPermMatrix_mul_apply, ε], hnn 1 (by decide), hnn 2 (by decide),
    hnn 3 (by decide), fun i hi ↦ ?_⟩
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  all_goals rw [signedPermMatrix_mul_apply, Equiv.refl_apply]; dsimp [ε]; split_ifs <;> simp

private theorem sort_pair_step (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0)
    (A : Matrix (Fin 4) (Fin 2) ℤ) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℤ, IsSignedPermMatrix Q ∧
      (∀ j : Fin 2, (Q * A) 0 j = A 0 j) ∧
      (Q * A) a 1 = min (A a 1) (A b 1) ∧ (Q * A) b 1 = max (A a 1) (A b 1) ∧
      (∀ c : Fin 4, c ≠ a → c ≠ b → (Q * A) c 1 = A c 1) := by
  by_cases hlt : A b 1 < A a 1
  · exact ⟨swapRowMatrix a b, isSignedPermMatrix_swapRowMatrix a b,
      fun j ↦ by simp [Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm],
      by rw [swapRowMatrix_mul_apply, Equiv.swap_apply_left]; omega,
      by rw [swapRowMatrix_mul_apply, Equiv.swap_apply_right]; omega,
      fun c hca hcb ↦ by simp [Equiv.swap_apply_of_ne_of_ne hca hcb]⟩
  · exact ⟨1, isSignedPermMatrix_one 4, fun j ↦ by simp,
      by rw [Matrix.one_mul]; omega, by rw [Matrix.one_mul]; omega, fun c _ _ ↦ by simp⟩

private theorem exists_sort_rows123 (M : Matrix (Fin 4) (Fin 2) ℤ)
    (h1 : 0 ≤ M 1 1) (h2 : 0 ≤ M 2 1) (h3 : 0 ≤ M 3 1) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℤ, IsSignedPermMatrix P ∧
      (∀ j : Fin 2, (P * M) 0 j = M 0 j) ∧
      0 ≤ (P * M) 1 1 ∧ (P * M) 1 1 ≤ (P * M) 2 1 ∧ (P * M) 2 1 ≤ (P * M) 3 1 := by
  obtain ⟨Q₁, hQ₁, hQ₁0, hQ₁1, hQ₁2, hQ₁3⟩ := sort_pair_step 1 2 (by decide) (by decide) M
  obtain ⟨Q₂, hQ₂, hQ₂0, hQ₂2, hQ₂3, hQ₂1⟩ := sort_pair_step 2 3 (by decide) (by decide) (Q₁ * M)
  obtain ⟨Q₃, hQ₃, hQ₃0, hQ₃1, hQ₃2, hQ₃3⟩ :=
    sort_pair_step 1 2 (by decide) (by decide) (Q₂ * (Q₁ * M))
  have h1' := hQ₁3 3 (by decide) (by decide); have h2' := hQ₂1 1 (by decide) (by decide)
  have h3' := hQ₃3 3 (by decide) (by decide); refine ⟨Q₃ * Q₂ * Q₁, (hQ₃.mul hQ₂).mul hQ₁,
    fun j ↦ by rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ₃0, hQ₂0, hQ₁0], ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ₃1, h2', hQ₂2, hQ₁1, hQ₁2, h1']; omega
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ₃1, hQ₃2]; exact min_le_max
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ₃2, h3', h2', hQ₂2, hQ₂3]; omega

private theorem exists_preModifiedHNF_case2a (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hrank : Matrix.rank (M.map (Int.castRingHom ℚ)) = 2)
    (hsingle : ∃ k : Fin 4, (3 : ℤ) ∣ M k 0 ∧ (3 : ℤ) ∣ M k 1) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧ IsPreModifiedHNF (P * M * U) := by
  obtain ⟨k, h30, h31⟩ := hsingle; let P₀ := swapRowMatrix (0 : Fin 4) k
  have hP₀ := isSignedPermMatrix_swapRowMatrix (0 : Fin 4) k
  obtain ⟨U₁, hU₁, hgcd, hzero⟩ := exists_unimodular_row_gcd (P₀ * M); let M₁ := P₀ * M * U₁
  have hrank₁ : Matrix.rank (M₁.map (Int.castRingHom ℚ)) = 2 :=
    (rank_mul_unimodular _ hU₁).trans ((rank_signedPerm_mul M hP₀).trans hrank)
  have h3g : (3 : ℤ) ∣ M₁ 0 0 := by
    rw [show M₁ = (P₀ * M) * U₁ from rfl, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left (by simpa [P₀] using h30) _)
      (dvd_mul_of_dvd_left (by simpa [P₀] using h31) _)
  obtain ⟨P₁, hP₁, hP₁0, hs1, hs2, hs3, _⟩ := exists_nonneg_rows123 M₁
  obtain ⟨P₂, hP₂, hP₂0, hb1, hb12, hb23⟩ := exists_sort_rows123 (P₁ * M₁) hs1 hs2 hs3
  let M₂ := P₂ * (P₁ * M₁)
  change 0 ≤ M₂ 1 1 at hb1; change M₂ 1 1 ≤ M₂ 2 1 at hb12; change M₂ 2 1 ≤ M₂ 3 1 at hb23
  have hM₂_00 : 0 < M₂ 0 0 := by
    dsimp [M₂]; rw [hP₂0 0, hP₁0 0, show M₁ = (P₀ * M) * U₁ from rfl, hgcd]
    exact gcd_pos_of_row0_nonzero _ ((hasNoZeroRows_signedPerm_mul M hP₀).mpr hrows)
  have hM₂_01 : M₂ 0 1 = 0 := by dsimp [M₂]; rw [hP₂0 1, hP₁0 1]; exact hzero
  have hM₂_3g : (3 : ℤ) ∣ M₂ 0 0 := by dsimp [M₂]; rwa [hP₂0 0, hP₁0 0]
  have hM₂_cols : HasNoZeroCols M₂ := hasNoZeroCols_of_rank_eq_two M₂
    ((rank_signedPerm_mul _ hP₂).trans ((rank_signedPerm_mul M₁ hP₁).trans hrank₁))
  have hb3_pos : 0 < M₂ 3 1 := by
    obtain ⟨i, hi⟩ := (hasNoZeroCols_iff M₂).mp hM₂_cols 1
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega
  by_cases hle : M₂ 1 1 + M₂ 2 1 ≤ M₂ 3 1
  · obtain ⟨P₃, U₂, hP₃, hU₂, hpre⟩ := preHNF_of_collapse23 M₂ hM₂_00 hM₂_01
      (by rw [abs_of_nonneg (by omega)]; exact hle) hb3_pos (Or.inl hM₂_3g)
    exact ⟨P₃ * P₂ * P₁ * P₀, U₁ * U₂, ((hP₃.mul hP₂).mul hP₁).mul hP₀, hU₁.mul hU₂,
      by simpa only [M₂, M₁, Matrix.mul_assoc] using hpre⟩
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have hσ_val : σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ σ 3 = 3 := by decide
    let ε : Fin 4 → ℤ := ![1, 1, -1, 1]; let Q := signedPermMatrix σ ε
    have hQ := isSignedPermMatrix_signedPermMatrix σ ε (fun i ↦ by fin_cases i <;> simp [ε])
    have hQM : (Q * M₂) 0 0 = M₂ 0 0 ∧ (Q * M₂) 0 1 = 0 ∧ (Q * M₂) 1 1 = M₂ 2 1 ∧
        (Q * M₂) 2 1 = -M₂ 1 1 ∧ (Q * M₂) 3 1 = M₂ 3 1 := by
      simp [Q, signedPermMatrix_mul_apply, hσ_val, ε, hM₂_01]
    obtain ⟨P₃, U₂, hP₃, hU₂, hpre⟩ := preHNF_of_collapse23 (Q * M₂) (hQM.1 ▸ hM₂_00) hQM.2.1
      (by rw [hQM.2.2.1, hQM.2.2.2.1, hQM.2.2.2.2, abs_of_nonneg (by omega)]; omega)
      (hQM.2.2.2.2 ▸ hb3_pos) (Or.inl (hQM.1 ▸ hM₂_3g))
    exact ⟨P₃ * Q * P₂ * P₁ * P₀, U₁ * U₂, (((hP₃.mul hQ).mul hP₂).mul hP₁).mul hP₀,
      hU₁.mul hU₂, by simpa only [M₂, M₁, Matrix.mul_assoc] using hpre⟩

private theorem exists_preModifiedHNF_case2b (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (hnopair : ∀ (i j : Fin 4) (ε : ℤ), i ≠ j → (ε = 1 ∨ ε = -1) →
      ¬ ((3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧ IsPreModifiedHNF (P * M * U) := by
  obtain ⟨U₁, hU₁, hgcd, hzero⟩ := exists_unimodular_row_gcd M
  let M₁ := M * U₁; change M₁ 0 1 = 0 at hzero
  have hM₁_00 : 0 < M₁ 0 0 := by dsimp [M₁]; rw [hgcd]; exact gcd_pos_of_row0_nonzero M hrows
  have hnodiv₁ := not_row_three_dvd_mul_unimodular M hU₁ hnodiv
  have hg_ndvd : ¬ (3 : ℤ) ∣ M₁ 0 0 := fun h ↦
    hnodiv₁ 0 ⟨h, by rw [show (M * U₁) 0 1 = 0 from hzero]; exact dvd_zero 3⟩
  have hnopair₁ : ∀ (i : Fin 4) (ε : ℤ), i ≠ 0 → (ε = 1 ∨ ε = -1) →
      ¬ ((3 : ℤ) ∣ M₁ i 0 + ε * M₁ 0 0 ∧ (3 : ℤ) ∣ M₁ i 1 + ε * M₁ 0 1) := by
    intro i ε hi hε ⟨h0, h1⟩; apply hnopair i 0 ε hi hε
    obtain ⟨V, hUV, _⟩ := hU₁.exists_inv; have hsum (c : Fin 2) : M i c + ε * M 0 c =
        (M₁ i 0 + ε * M₁ 0 0) * V 0 c + (M₁ i 1 + ε * M₁ 0 1) * V 1 c := by
      have hM : M = M₁ * V := by dsimp [M₁]; rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
      rw [hM, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]; ring
    exact ⟨hsum 0 ▸ dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _),
      hsum 1 ▸ dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)⟩
  have hcol1_nz : ∀ i : Fin 4, i ≠ 0 → (M₁ i 1 : ZMod 3) ≠ 0 := fun i hi hz ↦ by
    have hd1 : (3 : ℤ) ∣ M₁ i 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz
    have hnz0 : (M₁ i 0 : ZMod 3) ≠ 0 :=
      fun h ↦ hnodiv₁ i ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h, hd1⟩
    have hg0 : (M₁ 0 0 : ZMod 3) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hg_ndvd
    rcases zmod3_pm_of_ne_zero hnz0 hg0 with heq | hneg
    · refine hnopair₁ i (-1) hi (Or.inr rfl) ⟨?_, by simpa [hzero] using hd1⟩
      change ((3 : ℕ) : ℤ) ∣ _; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [heq]; ring
    · refine hnopair₁ i 1 hi (Or.inl rfl) ⟨?_, by simpa [hzero] using hd1⟩
      change ((3 : ℕ) : ℤ) ∣ _; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hneg]; ring
  obtain ⟨P₁, hP₁, hP₁0, hs1, hs2, hs3, hpm1⟩ := exists_nonneg_rows123 M₁; let M₂ := P₁ * M₁
  have hM₂_col1_nz : ∀ i : Fin 4, i ≠ 0 → (M₂ i 1 : ZMod 3) ≠ 0 := fun i hi hz ↦ by
    apply hcol1_nz i hi; rcases hpm1 i hi with h | h
    · simpa [M₂, h] using hz
    · exact neg_eq_zero.mp (by simpa [M₂, h] using hz)
  have hM₂_pos : ∀ i : Fin 4, i ≠ 0 → 0 < M₂ i 1 := fun i hi ↦ by
    have hne0 : M₂ i 1 ≠ 0 := fun h0 ↦ hM₂_col1_nz i hi (by simp [h0])
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hi | exact lt_of_le_of_ne (by assumption) hne0.symm
  obtain ⟨P₂, ε, hP₂, hε, hM₃_00, hM₃_01, hM₃_pos, hmod⟩ :
      ∃ (P₂ : Matrix (Fin 4) (Fin 4) ℤ) (ε : ℤ), IsSignedPermMatrix P₂ ∧ (ε = 1 ∨ ε = -1) ∧
        0 < (P₂ * M₂) 0 0 ∧ (P₂ * M₂) 0 1 = 0 ∧ (∀ i : Fin 4, i ≠ 0 → 0 < (P₂ * M₂) i 1) ∧
        ε * ((P₂ * M₂) 1 1 + (P₂ * M₂) 2 1) ≡ (P₂ * M₂) 3 1 [ZMOD 3] := by
    by_cases halleq : (M₂ 1 1 : ZMod 3) = (M₂ 2 1 : ZMod 3) ∧
        (M₂ 2 1 : ZMod 3) = (M₂ 3 1 : ZMod 3)
    · refine ⟨1, -1, isSignedPermMatrix_one 4, Or.inr rfl,
        by simpa [M₂, hP₁0 0] using hM₁_00, by simpa [M₂, hP₁0 1] using hzero,
        fun i hi ↦ by simpa using hM₂_pos i hi, ?_⟩
      change _ ≡ _ [ZMOD ((3 : ℕ) : ℤ)]; rw [← ZMod.intCast_eq_intCast_iff]; push_cast
      have hneg : ∀ x y z : ZMod 3, x = y → y = z → (-1 : ZMod 3) * (x + y) = z := by decide
      simpa using hneg _ _ _ halleq.1 halleq.2
    · let P₂ : Matrix (Fin 4) (Fin 4) ℤ :=
        if (M₂ 1 1 : ZMod 3) = (M₂ 2 1 : ZMod 3) then 1
        else if (M₂ 1 1 : ZMod 3) = (M₂ 3 1 : ZMod 3) then swapRowMatrix 2 3
        else swapRowMatrix 1 3
      have hP₂ : IsSignedPermMatrix P₂ := by
        dsimp [P₂]; split_ifs <;>
          [exact isSignedPermMatrix_one 4; exact isSignedPermMatrix_swapRowMatrix 2 3;
           exact isSignedPermMatrix_swapRowMatrix 1 3]
      have hP₂0 (j : Fin 2) : (P₂ * M₂) 0 j = M₂ 0 j := by
        dsimp [P₂]; split_ifs <;>
          simp [swapRowMatrix_mul_apply, swap23_val, swap13_val]
      refine ⟨P₂, 1, hP₂, Or.inl rfl, by simpa [M₂, hP₂0 0, hP₁0 0] using hM₁_00,
        by simpa [M₂, hP₂0 1, hP₁0 1] using hzero, ?_, ?_⟩
      · intro i hi; dsimp [P₂]; split_ifs
        · simpa using hM₂_pos i hi
        all_goals
          rw [swapRowMatrix_mul_apply]
          exact hM₂_pos _ (by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hi | decide)
      · change _ ≡ _ [ZMOD ((3 : ℕ) : ℤ)]; rw [← ZMod.intCast_eq_intCast_iff]; push_cast
        have hz1 := hM₂_col1_nz 1 (by decide); have hz2 := hM₂_col1_nz 2 (by decide)
        have hz3 := hM₂_col1_nz 3 (by decide)
        have hadd : ∀ x y z : ZMod 3, x ≠ 0 → z ≠ 0 → x = y → x ≠ z →
            (1 : ZMod 3) * (x + y) = z := by decide
        dsimp [P₂]; split_ifs with h12 h13
        · simpa using hadd _ _ _ hz1 hz3 h12 (fun h ↦ halleq ⟨h12, h12.symm.trans h⟩)
        · simp only [Fin.isValue, swapRowMatrix_mul_apply, swap23_val]
          exact hadd _ _ _ hz1 hz2 h13 h12
        · have h23 : (M₂ 2 1 : ZMod 3) = (M₂ 3 1 : ZMod 3) := by
            rcases zmod3_cases (M₂ 1 1 : ZMod 3) with h1 | h1 | h1 <;>
              rcases zmod3_cases (M₂ 2 1 : ZMod 3) with h2 | h2 | h2 <;>
              rcases zmod3_cases (M₂ 3 1 : ZMod 3) with h3 | h3 | h3 <;>
              first | exact absurd h1 hz1 | exact absurd h2 hz2 | exact absurd h3 hz3 |
                exact absurd (h1.trans h2.symm) h12 | exact absurd (h1.trans h3.symm) h13 |
                exact h2.trans h3.symm
          simp only [Fin.isValue, swapRowMatrix_mul_apply, swap13_val]
          exact hadd _ _ _ hz3 hz1 h23.symm (Ne.symm h13)
  let M₃ := P₂ * M₂; have hM₃_00' : 0 < M₃ 0 0 := hM₃_00; have hM₃_01' : M₃ 0 1 = 0 := hM₃_01
  have hp1 : 0 < M₃ 1 1 := hM₃_pos 1 (by decide); have hp2 : 0 < M₃ 2 1 := hM₃_pos 2 (by decide)
  have hp3 : 0 < M₃ 3 1 := hM₃_pos 3 (by decide)
  by_cases hle : M₃ 1 1 + M₃ 2 1 ≤ M₃ 3 1
  · let R : Matrix (Fin 4) (Fin 4) ℤ := if ε = 1 then 1 else negRowMatrix (3 : Fin 4)
    let C : Matrix (Fin 2) (Fin 2) ℤ := if ε = 1 then 1 else negColMatrix (1 : Fin 2)
    have hR : IsSignedPermMatrix R := by
      dsimp [R]; split_ifs <;>
        [exact isSignedPermMatrix_one 4; exact isSignedPermMatrix_negRowMatrix 3]
    have hC : IsUnimodular C := by
      dsimp [C]; split_ifs <;>
        [exact isUnimodular_one 2; exact isUnimodular_negColMatrix 1]
    let M₄ := R * M₃ * C; have hM₄ : M₄ 0 0 = M₃ 0 0 ∧ M₄ 0 1 = 0 ∧ M₄ 1 1 = ε * M₃ 1 1 ∧
        M₄ 2 1 = ε * M₃ 2 1 ∧ M₄ 3 1 = M₃ 3 1 := by
      rcases hε with rfl | rfl <;> simp [M₄, R, C, hM₃_01']
    have hpos12 : 0 < M₃ 1 1 + M₃ 2 1 := by omega
    obtain ⟨P₃, U₂, hP₃, hU₂, hpre⟩ := preHNF_of_collapse23 M₄ (hM₄.1 ▸ hM₃_00') hM₄.2.1
      (by rw [hM₄.2.2.1, hM₄.2.2.2.1, hM₄.2.2.2.2]; rcases hε with rfl | rfl
          · rw [one_mul, one_mul, abs_of_pos hpos12]; exact hle
          · rw [show -1 * M₃ 1 1 + -1 * M₃ 2 1 = -(M₃ 1 1 + M₃ 2 1) by ring, abs_neg,
              abs_of_pos hpos12]; exact hle)
      (hM₄.2.2.2.2 ▸ hp3)
      (Or.inr (by rw [hM₄.2.2.1, hM₄.2.2.2.1, hM₄.2.2.2.2, ← mul_add]; exact hmod))
    exact ⟨P₃ * R * P₂ * P₁, U₁ * C * U₂, ((hP₃.mul hR).mul hP₂).mul hP₁,
      (hU₁.mul hC).mul hU₂, by simpa only [M₄, M₃, M₂, M₁, Matrix.mul_assoc] using hpre⟩
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3
    have hσ_val : σ 0 = 0 ∧ σ 1 = 3 ∧ σ 2 = 1 ∧ σ 3 = 2 := by decide
    let εv : Fin 4 → ℤ := ![1, ε, 1, 1]; let Q := signedPermMatrix σ εv
    have hQ := isSignedPermMatrix_signedPermMatrix σ εv fun i ↦ by fin_cases i <;> simp [εv, hε]
    have hQM : (Q * M₃) 0 0 = M₃ 0 0 ∧ (Q * M₃) 0 1 = 0 ∧
        (Q * M₃) 1 1 = ε * M₃ 3 1 ∧ (Q * M₃) 2 1 = M₃ 1 1 ∧ (Q * M₃) 3 1 = M₃ 2 1 := by
      simp [Q, signedPermMatrix_mul_apply, hσ_val, εv, hM₃_01']
    have hmod' : ε * M₃ 3 1 ≡ M₃ 1 1 + M₃ 2 1 [ZMOD 3] := by
      rcases hε with rfl | rfl
      · simpa using hmod.symm
      · have h := hmod.neg.symm; simpa using h
    have hlt : M₃ 3 1 < M₃ 1 1 + M₃ 2 1 := by omega
    obtain ⟨P₃, U₂, hP₃, hU₂, hpre⟩ := preHNF_of_collapse34 (Q * M₃) (hQM.1 ▸ hM₃_00') hQM.2.1
      (by rw [hQM.2.2.1, hQM.2.2.2.1, hQM.2.2.2.2, abs_mul,
            show |ε| = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul, abs_of_pos hp3]
          exact le_of_lt hlt)
      (by rw [hQM.2.2.2.1, hQM.2.2.2.2]; exact lt_trans hp3 hlt)
      (Or.inr (by rw [hQM.2.2.1, hQM.2.2.2.1, hQM.2.2.2.2]; exact hmod'))
    exact ⟨P₃ * Q * P₂ * P₁, U₁ * U₂, ((hP₃.mul hQ).mul hP₂).mul hP₁, hU₁.mul hU₂,
      by simpa only [M₃, M₂, M₁, Matrix.mul_assoc] using hpre⟩

/-- Proposition 4.11: Every full-rank $4 \times 2$ integer matrix with no zero rows transforms
into pre-modified Hermite Normal Form via signed permutation row operations and unimodular column
operations (full rank already implies `HasNoZeroCols`, and `¬ HasLoops` is unnecessary here). -/
theorem exists_preModifiedHNF (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M)
    (hrank : Matrix.rank (M.map (Int.castRingHom ℚ)) = 2) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧ IsPreModifiedHNF (P * M * U) := by
  by_cases hpair : ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1
  · obtain ⟨P₀, hP₀, h30, h31⟩ := exists_signedPerm_pair_to_01 M hpair
    let M₁ := P₀ * M
    have hrows₁ : HasNoZeroRows M₁ := (hasNoZeroRows_signedPerm_mul M hP₀).mpr hrows
    have hrank₁ : Matrix.rank (M₁.map (Int.castRingHom ℚ)) = 2 :=
      (rank_signedPerm_mul M hP₀).trans hrank
    let Z := collapseMatrix12 * M₁; have hZ0 : (3 : ℤ) ∣ Z 0 0 := by simpa [Z] using h30
    have hZ1 : (3 : ℤ) ∣ Z 0 1 := by simpa [Z] using h31
    by_cases hZrows : HasNoZeroRows Z
    · by_cases hZrk : Matrix.rank (Z.map (Int.castRingHom ℚ)) = 2
      · obtain ⟨P₃, U, hP₃, hU, _, hR1, hR2, hMHNF, h30'⟩ :=
          exists_modifiedHNF_of_row0_three_dvd Z hZrows hZrk hZ0 hZ1
        obtain ⟨P₄, hP₄, hcm⟩ := lift_p3_collapse12 P₃ hP₃ hR1 hR2 M₁
        have hfull : collapseMatrix12 * ((P₄ * P₀) * M * U) = P₃ * Z * U := by
          rw [← Matrix.mul_assoc collapseMatrix12 ((P₄ * P₀) * M) U, Matrix.mul_assoc P₄ P₀ M]
          exact congrArg (· * U) hcm
        refine ⟨P₄ * P₀, U, hP₄.mul hP₀, hU, ?_⟩
        rw [isPreModifiedHNF_iff, hfull]
        exact Or.inl ⟨Or.inr hMHNF, h30', hMHNF.topRight_zero ▸ dvd_zero 3⟩
      · have hZrk_lt : Matrix.rank (Z.map (Int.castRingHom ℚ)) < 2 :=
          lt_of_le_of_ne ((Matrix.rank_le_width _).trans_eq (by simp)) hZrk
        obtain ⟨P₁, U, hP₁, hU, hpre⟩ :=
          exists_preModifiedHNF_case1_lowRank M₁ hrows₁ hrank₁ hZrk_lt
        exact ⟨P₁ * P₀, U, hP₁.mul hP₀, hU, by simpa [M₁, Matrix.mul_assoc] using hpre⟩
    · refine ⟨P₀, 1, hP₀, isUnimodular_one 2, ?_⟩
      rw [isPreModifiedHNF_iff, Matrix.mul_one]; exact Or.inl ⟨Or.inl hZrows, hZ0, hZ1⟩
  · push Not at hpair
    by_cases hsingle : ∃ k : Fin 4, (3 : ℤ) ∣ M k 0 ∧ (3 : ℤ) ∣ M k 1
    · exact exists_preModifiedHNF_case2a M hrows hrank hsingle
    · push Not at hsingle
      exact exists_preModifiedHNF_case2b M hrows (fun i ⟨h0, h1⟩ ↦ hsingle i h0 h1)
        (fun i j ε hij hε ⟨h0, h1⟩ ↦ hpair i j ε hij hε h0 h1)

/-! ### Lemma 5.1: Four-by-Two Three-Divisible Row Lemma -/

private theorem collapse34_hasLoops_of_not_colorable3 (N : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows N) (hnoloop : ¬ HasLoops N)
    (h30 : (3 : ℤ) ∣ N 0 0) (h31 : (3 : ℤ) ∣ N 0 1)
    (hnot3 : ¬ (sacgGraph N).Colorable 3) :
    HasLoops (collapseMatrix34 * N) := by
  let Z₁ := collapseMatrix34 * N; by_contra hnz1
  by_cases hZ1rows : HasNoZeroRows Z₁
  · exact hnot3 ((three_divisible_row_lemma Z₁ hZ1rows hnz1
      (by simpa [Z₁] using h30) (by simpa [Z₁] using h31)).of_hom
      (sacgGraph_collapse34_hom N hnz1))
  · have hrow2_zero : Z₁ 2 0 = 0 ∧ Z₁ 2 1 = 0 := by
      by_contra hne; apply hZ1rows; rw [hasNoZeroRows_iff]; intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · simpa [Z₁] using (hasNoZeroRows_iff N).mp hrows 0
      · simpa [Z₁] using (hasNoZeroRows_iff N).mp hrows 1
      · by_contra hz; exact hne ⟨by_contra fun h0 ↦ hz ⟨0, h0⟩, by_contra fun h1 ↦ hz ⟨1, h1⟩⟩
    have h3_eq : N 3 0 = -N 2 0 ∧ N 3 1 = -N 2 1 := by
      simp only [Z₁, collapseMatrix34_mul_row2] at hrow2_zero; constructor <;> omega
    let P := negRowMatrix (3 : Fin 4); have hP := isSignedPermMatrix_negRowMatrix (3 : Fin 4)
    let Z₂ := collapseMatrix34 * (P * N)
    have hZ2rows : HasNoZeroRows Z₂ := (hasNoZeroRows_iff Z₂).mpr fun i ↦ by
      rcases fin3_cases i with rfl | rfl | rfl
      · simpa [Z₂, P] using (hasNoZeroRows_iff N).mp hrows 0
      · simpa [Z₂, P] using (hasNoZeroRows_iff N).mp hrows 1
      · obtain ⟨j, hj⟩ := (hasNoZeroRows_iff N).mp hrows 2; refine ⟨j, ?_⟩
        rcases fin2_cases j with rfl | rfl <;> simp [Z₂, P, h3_eq.1, h3_eq.2] <;> omega
    by_cases hnz2 : HasLoops Z₂
    · rcases (hasLoops_iff Z₂).mp hnz2 with ⟨i, u, hu⟩
      have hr0 := congrFun hu 0; have hr1 := congrFun hu 1; have hr2 := congrFun hu 2
      simp only [Z₂, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, collapseMatrix34_mul_row0,
        collapseMatrix34_mul_row1, collapseMatrix34_mul_row2, negRowMatrix_mul_apply,
        Fin.reduceEq, ↓reduceIte, h3_eq.1, h3_eq.2] at hr0 hr1 hr2
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte] at hr0 hr1 hr2
      · have h3dvd : (3 : ℤ) ∣ N 0 0 * u 0 + N 0 1 * u 1 :=
          dvd_add (dvd_mul_of_dvd_left h30 _) (dvd_mul_of_dvd_left h31 _)
        rw [hr0] at h3dvd; norm_num at h3dvd
      · apply hnoloop; rw [hasLoops_iff]; refine ⟨1, u, funext fun k ↦ ?_⟩
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, Fin.reduceEq,
            ↓reduceIte, h3_eq.1, h3_eq.2] <;> linarith
      · have : 2 * (N 2 0 * u 0 + N 2 1 * u 1) = 1 := by linarith
        omega
    · exact hnot3 <| (colorable_signedPerm_mul_iff N hP 3).mp <|
        (three_divisible_row_lemma Z₂ hZ2rows hnz2 (by simpa [Z₂, P] using h30)
          (by simpa [Z₂, P] using h31)).of_hom (sacgGraph_collapse34_hom (P * N) hnz2)

/-- Lemma 5.1 ($4 \times 2$ three-divisible row lemma): if a $4 \times 2$ integer matrix has no
zero rows, generates a loopless SACG, and has a row divisible by $3$, then its SACG is
$3$-colorable. -/
theorem four_by_two_three_divisible_row_lemma (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hnoloop : ¬ HasLoops M)
    (hdiv : ∃ i : Fin 4, (3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1) :
    (sacgGraph M).Colorable 3 := by
  obtain ⟨i₀, h30, h31⟩ := hdiv
  let P₀ := swapRowMatrix (0 : Fin 4) i₀; have hP₀ := isSignedPermMatrix_swapRowMatrix 0 i₀
  rw [← colorable_signedPerm_mul_iff M hP₀ 3]; let N := P₀ * M
  have hNrows : HasNoZeroRows N := (hasNoZeroRows_signedPerm_mul M hP₀).mpr hrows
  have hNnoloop : ¬ HasLoops N := by rwa [hasLoops_signedPerm_mul M hP₀]
  have hN30 : (3 : ℤ) ∣ N 0 0 := by simpa [N, P₀] using h30
  have hN31 : (3 : ℤ) ∣ N 0 1 := by simpa [N, P₀] using h31
  by_contra hnot3
  have hloop (P : Matrix (Fin 4) (Fin 4) ℤ) (hP : IsSignedPermMatrix P)
      (hP0 : ∀ j : Fin 2, (P * N) 0 j = N 0 j) (hP1 : ∀ j : Fin 2, (P * N) 1 j = N 1 j)
      (hnot : ¬ (sacgGraph (P * N)).Colorable 3) :
      ∃ (i : Fin 3) (u : Fin 2 → ℤ), (i = 1 ∨ i = 2) ∧ N 0 0 * u 0 + N 0 1 * u 1 = 0 ∧
        N 1 0 * u 0 + N 1 1 * u 1 = (if i = 1 then 1 else 0) ∧
        ((P * N) 2 0 + (P * N) 3 0) * u 0 + ((P * N) 2 1 + (P * N) 3 1) * u 1 =
          (if i = 2 then 1 else 0) := by
    have hZ := collapse34_hasLoops_of_not_colorable3 (P * N)
      ((hasNoZeroRows_signedPerm_mul N hP).mpr hNrows) (by rwa [hasLoops_signedPerm_mul N hP])
      (hP0 0 ▸ hN30) (hP0 1 ▸ hN31) hnot
    rcases (hasLoops_iff _).mp hZ with ⟨i, u, hu⟩
    have hr0 := congrFun hu 0; have hr1 := congrFun hu 1; have hr2 := congrFun hu 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, collapseMatrix34_mul_row0,
      collapseMatrix34_mul_row1, collapseMatrix34_mul_row2, hP0 0, hP0 1, hP1 0, hP1 1]
      at hr0 hr1 hr2
    have hi : i = 1 ∨ i = 2 := by
      rcases fin3_cases i with rfl | rfl | rfl
      · have h3dvd : (3 : ℤ) ∣ N 0 0 * u 0 + N 0 1 * u 1 :=
          dvd_add (dvd_mul_of_dvd_left hN30 _) (dvd_mul_of_dvd_left hN31 _)
        simp only [Pi.single_eq_same] at hr0; rw [hr0] at h3dvd; norm_num at h3dvd
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact ⟨i, u, hi, by rcases hi with rfl | rfl <;> simpa [Pi.single_apply] using hr0,
      by rcases hi with rfl | rfl <;> simpa [Pi.single_apply] using hr1,
      by rcases hi with rfl | rfl <;> simpa [Pi.single_apply] using hr2⟩
  obtain ⟨i₁, u₁, hi₁, hz10, hs1, hs2⟩ := hloop 1 (isSignedPermMatrix_one 4)
    (fun j ↦ by simp) (fun j ↦ by simp) (by rw [Matrix.one_mul]; exact hnot3)
  simp only [Matrix.one_mul] at hs2
  let P₃ := negRowMatrix (3 : Fin 4); have hP₃ := isSignedPermMatrix_negRowMatrix (3 : Fin 4)
  obtain ⟨i₂, u₂, hi₂, hz20, hr21, hr22⟩ := hloop P₃ hP₃ (fun j ↦ by simp [P₃])
    (fun j ↦ by simp [P₃]) (fun h ↦ hnot3 ((colorable_signedPerm_mul_iff N hP₃ 3).mp h))
  simp only [P₃, negRowMatrix_mul_apply, Fin.reduceEq, ↓reduceIte] at hr22
  have hdet0 : u₁ 0 * u₂ 1 = u₂ 0 * u₁ 1 := by
    obtain ⟨j, hj⟩ := (hasNoZeroRows_iff N).mp hNrows 0
    have h0 : N 0 j * (u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1) = 0 := by
      rcases fin2_cases j with rfl | rfl <;>
        [linear_combination u₂ 1 * hz10 - u₁ 1 * hz20;
         linear_combination u₁ 0 * hz20 - u₂ 0 * hz10]
    linarith [(mul_eq_zero.mp h0).resolve_left hj]
  let a : ℤ := if i₁ = 1 then N 1 0 else N 2 0 + N 3 0
  let b : ℤ := if i₁ = 1 then N 1 1 else N 2 1 + N 3 1
  let c : ℤ := if i₂ = 1 then N 1 0 else N 2 0 + -N 3 0
  let d : ℤ := if i₂ = 1 then N 1 1 else N 2 1 + -N 3 1
  have hab : a * u₁ 0 + b * u₁ 1 = 1 := by
    rcases hi₁ with rfl | rfl <;> [simpa [a, b] using hs1; simpa [a, b] using hs2]
  have hcd : c * u₂ 0 + d * u₂ 1 = 1 := by
    rcases hi₂ with rfl | rfl <;> [simpa [c, d] using hr21; simpa [c, d] using hr22]
  let k : ℤ := a * u₂ 0 + b * u₂ 1
  have hu20 : u₂ 0 = k * u₁ 0 := by linear_combination -u₂ 0 * hab - b * hdet0
  have hu21 : u₂ 1 = k * u₁ 1 := by linear_combination -u₂ 1 * hab + a * hdet0
  have hk_pm : k = 1 ∨ k = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp
    (show k * (c * u₁ 0 + d * u₁ 1) = 1 by linear_combination hcd - c * hu20 - d * hu21) |>.imp
    And.left And.left
  have hkk : k * k = 1 := by rcases hk_pm with hk1 | hk1 <;> simp [hk1]
  have hs3 : (N 2 0 - N 3 0) * u₁ 0 + (N 2 1 - N 3 1) * u₁ 1 = if i₂ = 2 then k else 0 := by
    rw [hu20, hu21] at hr22
    rcases hi₂ with rfl | rfl <;> simp only [Fin.reduceEq, ↓reduceIte] at hr22 ⊢ <;>
      linear_combination k * hr22 - ((N 2 0 - N 3 0) * u₁ 0 + (N 2 1 - N 3 1) * u₁ 1) * hkk
  have hr2_val : 2 * (N 2 0 * u₁ 0 + N 2 1 * u₁ 1) =
      (if i₁ = 2 then (1 : ℤ) else 0) + (if i₂ = 2 then k else 0) := by
    linear_combination hs2 + hs3
  have hr3_val : 2 * (N 3 0 * u₁ 0 + N 3 1 * u₁ 1) =
      (if i₁ = 2 then (1 : ℤ) else 0) - (if i₂ = 2 then k else 0) := by
    linear_combination hs2 - hs3
  rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl
  · refine hNnoloop ((hasLoops_iff _).mpr ⟨1, u₁, funext fun j ↦ ?_⟩)
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, Fin.reduceEq,
        ↓reduceIte] <;> omega
  · rcases hk_pm with hk1 | hk1 <;> simp [hk1] at hr2_val <;> omega
  · simp at hr2_val; omega
  · rcases hk_pm with hk1 | hk1 <;>
      [refine hNnoloop ((hasLoops_iff _).mpr ⟨2, u₁, funext fun j ↦ ?_⟩);
       refine hNnoloop ((hasLoops_iff _).mpr ⟨3, u₁, funext fun j ↦ ?_⟩)] <;>
      (rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, Fin.reduceEq,
          ↓reduceIte] <;> simp [hk1] at hr2_val hr3_val hs1 <;> omega)

/-! ### Tri-Triangle Reduction and Main Case 1 -/

/-- Any $4 \times 2$ matrix equivalent to `triTriangleMatrix a b c w` with $w \ne 0$
yields either a $3$-colorable SACG or `IsTriTriangleFour`. -/
theorem triTriangle_colorable_three_or_four (M : Matrix (Fin 4) (Fin 2) ℤ)
    {P : Matrix (Fin 4) (Fin 4) ℤ} {U : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : IsSignedPermMatrix P) (hU : IsUnimodular U) {a b c w : ℤ} (hw : w ≠ 0)
    (hPMU : P * M * U = triTriangleMatrix a b c w) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  by_cases hcond : |w| = 1 ∧ (3 : ℤ) ∣ a + b + c
  · refine Or.inr ?_; rw [isTriTriangleFour_iff]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hcond.1 with rfl | rfl
    · exact ⟨P, U, a, b, c, hP, hU, hcond.2, hPMU⟩
    · refine ⟨negRowMatrix 3 * P, U, a, b, c, (isSignedPermMatrix_negRowMatrix 3).mul hP, hU,
        hcond.2, ?_⟩
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P M U, hPMU]
      ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;> simp [triTriangleMatrix_apply]
  · refine Or.inl ?_
    rw [← colorable_signedPerm_mul_iff M hP 3,
      ← colorable_mul_unimodular_iff (P * M) hU 3, hPMU]
    exact triTriangle_colorable_three a b c w hw hcond

private theorem triTriangle_of_signs (M : Matrix (Fin 4) (Fin 2) ℤ)
    {P : Matrix (Fin 4) (Fin 4) ℤ} {U : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : IsSignedPermMatrix P) (hU : IsUnimodular U)
    {ε₀ ε₁ ε₂ y₀ y₁ y₂ w : ℤ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hw : w ≠ 0)
    (hPMU : P * M * U = Matrix.of ![![ε₀, y₀], ![ε₁, y₁], ![ε₂, y₂], ![0, w]]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  let ε : Fin 4 → ℤ := ![ε₀, ε₁, ε₂, 1]; have hε : ∀ i : Fin 4, ε i = 1 ∨ ε i = -1 := fun i ↦ by
    fin_cases i <;> [exact hε₀; exact hε₁; exact hε₂; exact Or.inl rfl]
  let S := signedPermMatrix (Equiv.refl (Fin 4)) ε
  have hS := isSignedPermMatrix_signedPermMatrix (Equiv.refl (Fin 4)) ε hε
  refine triTriangle_colorable_three_or_four M (hS.mul hP) hU
    (a := ε₀ * y₀) (b := ε₁ * y₁) (c := ε₂ * y₂) hw ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P M U, hPMU]
  have hε2 : ∀ s : ℤ, s = 1 ∨ s = -1 → s * s = 1 :=
    fun s hs ↦ by rcases hs with rfl | rfl <;> norm_num
  ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl <;>
    simp [signedPermMatrix_mul_apply, ε, triTriangleMatrix_apply,
      hε2 ε₀ hε₀, hε2 ε₁ hε₁, hε2 ε₂ hε₂]

private theorem lift_color3_or_tri_left {M : Matrix (Fin 4) (Fin 2) ℤ}
    {P : Matrix (Fin 4) (Fin 4) ℤ} (hP : IsSignedPermMatrix P) :
    (sacgGraph (P * M)).Colorable 3 ∨ IsTriTriangleFour (P * M) →
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M :=
  fun h ↦ h.imp (fun hc ↦ (colorable_signedPerm_mul_iff M hP 3).mp hc) fun htri ↦ by
    obtain ⟨P', U', a, b, c, hP', hU', hd, hm⟩ := (isTriTriangleFour_iff _).mp htri
    rw [isTriTriangleFour_iff]
    exact ⟨P' * P, U', a, b, c, hP'.mul hP, hU', hd, by simpa [Matrix.mul_assoc] using hm⟩

private theorem lift_color3_or_tri_right {M : Matrix (Fin 4) (Fin 2) ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U) :
    (sacgGraph (M * U)).Colorable 3 ∨ IsTriTriangleFour (M * U) →
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M :=
  fun h ↦ h.imp (fun hc ↦ (colorable_mul_unimodular_iff M hU 3).mp hc) fun htri ↦ by
    obtain ⟨P', U', a, b, c, hP', hU', hd, hm⟩ := (isTriTriangleFour_iff _).mp htri
    rw [isTriTriangleFour_iff]
    exact ⟨P', U * U', a, b, c, hP', hU.mul hU', hd, by simpa [Matrix.mul_assoc] using hm⟩

private theorem exists_two_row_rational_int (b d : ℤ) (habs : |b| ≤ d) (hd : 1 ≤ d)
    (hnot : ¬ (b = 0 ∧ d = 1)) :
    ∃ α₂ α₃ : ℚ, ((1 : ℚ) / 3 ≤ α₂ ∧ α₂ ≤ 2 / 3) ∧
      ((1 : ℚ) / 3 ≤ α₃ ∧ α₃ ≤ 2 / 3) ∧ ∃ z : ℤ, (b : ℚ) * α₂ + (d : ℚ) * α₃ = z := by
  have hbd := abs_le.mp habs
  by_cases h1 : d = 1
  · have hb : b ≠ 0 := fun h ↦ hnot ⟨h, h1⟩
    rcases (by omega : b = 1 ∨ b = -1) with rfl | rfl <;>
      [exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, 1, by rw [h1]; norm_num⟩;
       exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, 0, by rw [h1]; norm_num⟩]
  · by_cases h2 : d = 2
    · rcases (by omega : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2) with
          rfl | rfl | rfl | rfl | rfl <;>
        [exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, 0, by rw [h2]; norm_num⟩;
         exact ⟨2 / 3, 1 / 3, by norm_num, by norm_num, 0, by rw [h2]; norm_num⟩;
         exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, 1, by rw [h2]; norm_num⟩;
         exact ⟨1 / 3, 1 / 3, by norm_num, by norm_num, 1, by rw [h2]; norm_num⟩;
         exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, 2, by rw [h2]; norm_num⟩]
    · have hge3 : (3 : ℚ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
      have hd_pos : (0 : ℚ) < d := by linarith
      obtain ⟨z, hlo, hz⟩ := exists_int_in_unit_interval ((b : ℚ) / 2 + (d : ℚ) / 3)
      refine ⟨1 / 2, ((z : ℚ) - (b : ℚ) / 2) / (d : ℚ), by norm_num,
        ⟨(le_div_iff₀ hd_pos).mpr (by linarith), (div_le_iff₀ hd_pos).mpr (by linarith)⟩,
        z, by rw [mul_div_cancel₀ _ (ne_of_gt hd_pos)]; ring⟩

private theorem case1_opp_rows_helper (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hnoloop : ¬ HasLoops M)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (hopp : M 1 0 = -M 0 0 ∧ M 1 1 = -M 0 1) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  obtain ⟨U₁, hU₁, hgcd, hzero⟩ := exists_unimodular_row_gcd M
  let M₁ := M * U₁; change M₁ 0 1 = 0 at hzero
  have hg_pos : 0 < M₁ 0 0 := by dsimp [M₁]; rw [hgcd]; exact gcd_pos_of_row0_nonzero M hrows
  have hM₁_opp : M₁ 1 0 = -M₁ 0 0 ∧ M₁ 1 1 = 0 := by
    have h (c : Fin 2) : M₁ 0 c + M₁ 1 c = 0 := by
      dsimp [M₁]; simp only [Matrix.mul_apply, Fin.sum_univ_two, hopp.1, hopp.2]; ring
    exact ⟨by linarith [h 0], by linarith [h 1, hzero]⟩
  have hrows₁ : HasNoZeroRows M₁ := (hasNoZeroRows_mul_unimodular M hU₁).mpr hrows
  have hnoloop₁ : ¬ HasLoops M₁ := by rwa [hasLoops_mul_unimodular M hU₁]
  have hnodiv₁ := not_row_three_dvd_mul_unimodular M hU₁ hnodiv
  refine lift_color3_or_tri_right hU₁ ?_
  by_cases hbd0 : M₁ 2 1 = 0 ∧ M₁ 3 1 = 0
  · refine Or.inl ?_
    have hcol1 : ∀ i : Fin 4, M₁ i 1 = 0 := fun i ↦ by
      fin_cases i <;> [exact hzero; exact hM₁_opp.2; exact hbd0.1; exact hbd0.2]
    let M' : Matrix (Fin 4) (Fin 1) ℤ := Matrix.of fun i j ↦ M₁ i ((1 : Fin 2).succAbove j)
    have hnoloop' : ¬ HasLoops M' := by
      rwa [hasLoops_congr_heubergerSubgroup (heubergerSubgroup_deleteZeroCol M₁ 1 hcol1)]
    have hcol' : (sacgGraph M').Colorable 3 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp <| by
        rcases Int.even_or_odd (∑ i : Fin 4, M' i 0) with hev | hod <;>
          [rw [tomato_cage_even (by decide) M' hnoloop' hev];
           rw [tomato_cage_odd M' hnoloop' hod]] <;> norm_num
    exact hcol'.of_hom (sacgGraph_deleteZeroCol_iso M₁ 1 hcol1).symm.toHom
  · by_cases hg2 : 2 ≤ M₁ 0 0
    · refine Or.inl ?_
      let Q₁ : Matrix (Fin 4) (Fin 4) ℤ := if |M₁ 3 1| < |M₁ 2 1| then swapRowMatrix 2 3 else 1
      let Q₂ : Matrix (Fin 4) (Fin 4) ℤ := if 0 ≤ (Q₁ * M₁) 3 1 then 1 else negRowMatrix 3
      have hQ₁ : IsSignedPermMatrix Q₁ := by
        dsimp [Q₁]; split_ifs <;>
          [exact isSignedPermMatrix_swapRowMatrix 2 3; exact isSignedPermMatrix_one 4]
      have hQ₂ : IsSignedPermMatrix Q₂ := by
        dsimp [Q₂]; split_ifs <;>
          [exact isSignedPermMatrix_one 4; exact isSignedPermMatrix_negRowMatrix 3]
      let M₂ := Q₂ * (Q₁ * M₁)
      have hM₂_01_eq : M₂ 0 0 = M₁ 0 0 ∧ M₂ 0 1 = 0 ∧ M₂ 1 0 = -M₁ 0 0 ∧ M₂ 1 1 = 0 := by
        dsimp [M₂, Q₂, Q₁]; split_ifs <;> simp [swap23_val, hzero, hM₁_opp]
      have habs : |M₂ 2 1| ≤ M₂ 3 1 ∧ 1 ≤ M₂ 3 1 := by
        have hq1 : |(Q₁ * M₁) 2 1| ≤ |(Q₁ * M₁) 3 1| ∧
            ((Q₁ * M₁) 2 1 ≠ 0 ∨ (Q₁ * M₁) 3 1 ≠ 0) := by
          dsimp [Q₁]; split_ifs with h
          · simp only [swapRowMatrix_mul_apply, swap23_val]
            exact ⟨le_of_lt h, or_comm.mp (not_and_or.mp hbd0)⟩
          · simp only [Matrix.one_mul]; exact ⟨not_lt.mp h, not_and_or.mp hbd0⟩
        dsimp [M₂, Q₂]; split_ifs with hnn
        · simp only [Matrix.one_mul]; rw [abs_of_nonneg hnn] at hq1; refine ⟨hq1.1, ?_⟩
          rcases hq1.2 with h2 | h3 <;>
            [have := abs_pos.mpr h2; have := abs_pos.mpr h3] <;> omega
        · have hlt := lt_of_not_ge hnn
          simp only [negRowMatrix_mul_apply, Fin.reduceEq, ↓reduceIte]
          rw [abs_of_neg hlt] at hq1; exact ⟨hq1.1, by omega⟩
      have hnoloop₂ : ¬ HasLoops M₂ := by
        rwa [hasLoops_signedPerm_mul _ hQ₂, hasLoops_signedPerm_mul _ hQ₁]
      have hnot01 : ¬ (M₂ 2 1 = 0 ∧ M₂ 3 1 = 1) := fun ⟨h21, h31⟩ ↦ hnoloop₂ <|
        (hasLoops_iff M₂).mpr ⟨3, ![0, 1], funext fun i ↦ by
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM₂_01_eq, h21, h31]⟩
      obtain ⟨α₂, α₃, hα₂, hα₃, z₂, hz₂⟩ :=
        exists_two_row_rational_int (M₂ 2 1) (M₂ 3 1) habs.1 habs.2 hnot01
      let s : ℚ := (M₂ 2 0 : ℚ) * α₂ + (M₂ 3 0 : ℚ) * α₃
      have hgQ : (2 : ℚ) ≤ M₁ 0 0 := by exact_mod_cast hg2
      have hg_posQ : (0 : ℚ) < M₁ 0 0 := by linarith
      obtain ⟨z₀, hlo₀, hz₀⟩ := exists_int_in_unit_interval (s - (M₁ 0 0 : ℚ) / 3)
      let δ : ℚ := ((z₀ : ℚ) - s) / (M₁ 0 0 : ℚ)
      have hδ_lo : -(1 : ℚ) / 3 ≤ δ := (le_div_iff₀ hg_posQ).mpr (by linarith)
      have hδ_hi : δ ≤ 1 / 3 := (div_le_iff₀ hg_posQ).mpr (by linarith)
      rw [← colorable_signedPerm_mul_iff M₁ hQ₁ 3, ← colorable_signedPerm_mul_iff (Q₁ * M₁) hQ₂ 3]
      refine colorable_three_of_rational_interval M₂ ![1 / 2 + δ / 2, 1 / 2 - δ / 2, α₂, α₃]
        (fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp <;>
          [exact ⟨by linarith, by linarith⟩; exact ⟨by linarith, by linarith⟩;
           exact hα₂; exact hα₃]) (fun j ↦ ?_)
      · rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;> dsimp
        · refine ⟨z₀, ?_⟩; rw [hM₂_01_eq.1, hM₂_01_eq.2.2.1]; push_cast
          have hmul : (M₁ 0 0 : ℚ) * δ = (z₀ : ℚ) - s := mul_div_cancel₀ _ (ne_of_gt hg_posQ)
          dsimp [s] at hmul; linarith
        · refine ⟨z₂, ?_⟩; rw [hM₂_01_eq.2.1, hM₂_01_eq.2.2.2]; simp [hz₂]
    · have hg1 : M₁ 0 0 = 1 := by omega
      have hsub_zmod : ∀ (u₂ u₃ : ZMod 3), u₂ ≠ 0 → u₃ ≠ 0 →
          ((M₁ 2 1 : ZMod 3) * u₂ + (M₁ 3 1 : ZMod 3) * u₃ = 0) →
          (sacgGraph M₁).Colorable 3 := fun u₂ u₃ hu₂ hu₃ horth1 ↦ by
        let t : ZMod 3 := -((M₁ 2 0 : ZMod 3) * u₂ + (M₁ 3 0 : ZMod 3) * u₃)
        let u₀ : ZMod 3 := if t = 0 then 1 else if t = 1 then 2 else 1
        let u₁ : ZMod 3 := if t = 0 then 1 else if t = 1 then 1 else 2
        have h01 : u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ u₀ - u₁ = t := by
          rcases zmod3_cases t with h | h | h <;> (dsimp [u₀, u₁]; rw [h]; decide)
        refine colorable_three_of_zmod_hom M₁ ![u₀, u₁, u₂, u₃]
          (fun i ↦ by fin_cases i <;> [exact h01.1; exact h01.2.1; exact hu₂; exact hu₃])
          fun j ↦ ?_
        rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;> dsimp
        · rw [hg1, hM₁_opp.1, hg1]; push_cast
          rw [show (1 : ZMod 3) * u₀ + -1 * u₁ = u₀ - u₁ by ring, h01.2.2]; dsimp [t]; ring
        · rw [hzero, hM₁_opp.2, Int.cast_zero, zero_mul, zero_mul, zero_add, zero_add]
          exact horth1
      by_cases hboth : ((M₁ 2 1 : ZMod 3) = 0 ∧ (M₁ 3 1 : ZMod 3) = 0) ∨
          ((M₁ 2 1 : ZMod 3) ≠ 0 ∧ (M₁ 3 1 : ZMod 3) ≠ 0)
      · rcases hboth with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inl (hsub_zmod 1 1 (by decide) (by decide) (by simp [h2, h3]))
        · rcases zmod3_pm_of_ne_zero h2 h3 with heq | hneg
          · exact Or.inl (hsub_zmod 1 2 (by decide) (by decide) (by
              rw [heq]; have : (1 + 2 : ZMod 3) = 0 := by decide
              linear_combination (M₁ 3 1 : ZMod 3) * this))
          · exact Or.inl (hsub_zmod 1 1 (by decide) (by decide) (by rw [hneg]; ring))
      · let Q : Matrix (Fin 4) (Fin 4) ℤ :=
          if (M₁ 2 1 : ZMod 3) = 0 then 1 else swapRowMatrix 2 3
        have hQ : IsSignedPermMatrix Q := by
          dsimp [Q]; split_ifs <;>
            [exact isSignedPermMatrix_one 4; exact isSignedPermMatrix_swapRowMatrix 2 3]
        let M₂ := Q * M₁
        have hM₂_01_eq : M₂ 0 0 = 1 ∧ M₂ 0 1 = 0 ∧ M₂ 1 0 = -1 ∧ M₂ 1 1 = 0 := by
          dsimp [M₂, Q]; split_ifs <;> simp [swap23_val, hg1, hzero, hM₁_opp]
        have hM₂_21 : M₂ 2 1 = if (M₁ 2 1 : ZMod 3) = 0 then M₁ 2 1 else M₁ 3 1 := by
          dsimp [M₂, Q]; split_ifs <;> simp [swapRowMatrix_mul_apply]
        have hM₂_31 : M₂ 3 1 = if (M₁ 2 1 : ZMod 3) = 0 then M₁ 3 1 else M₁ 2 1 := by
          dsimp [M₂, Q]; split_ifs <;> simp [swapRowMatrix_mul_apply]
        have h21_dvd : (3 : ℤ) ∣ M₂ 2 1 := by
          change ((3 : ℕ) : ℤ) ∣ _; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hM₂_21]
          split_ifs with h <;> [exact h; (by_contra h3; exact hboth (Or.inr ⟨h, h3⟩))]
        have h31_ndvd : ¬ (3 : ℤ) ∣ M₂ 3 1 := by
          change ¬ ((3 : ℕ) : ℤ) ∣ _; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hM₂_31]
          split_ifs with h <;> [exact fun h3 ↦ hboth (Or.inl ⟨h, h3⟩); exact h]
        have hrows₂ : HasNoZeroRows M₂ := (hasNoZeroRows_signedPerm_mul M₁ hQ).mpr hrows₁
        have hnoloop₂ : ¬ HasLoops M₂ := by rwa [hasLoops_signedPerm_mul M₁ hQ]
        have hnodiv₂ := not_row_three_dvd_signedPerm_mul M₁ hQ hnodiv₁
        by_cases hb0 : M₂ 2 1 = 0
        · refine Or.inl ?_
          have ha_ne : M₂ 2 0 ≠ 0 := fun ha0 ↦ by
            obtain ⟨j, hj⟩ := (hasNoZeroRows_iff M₂).mp hrows₂ 2
            rcases fin2_cases j with rfl | rfl <;> [exact hj ha0; exact hj hb0]
          have hd_ne : M₂ 3 1 ≠ 0 := fun hd0 ↦ h31_ndvd (hd0 ▸ dvd_zero 3)
          have hd_ge2 : 2 ≤ |M₂ 3 1| := by
            by_contra hlt; have habs1 : |M₂ 3 1| = 1 := by have := abs_pos.mpr hd_ne; omega
            rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs1 with hd1 | hd1 <;>
              exact absurd ((hasLoops_iff M₂).mpr ⟨3, ![0, M₂ 3 1], funext fun i ↦ by
                rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
                  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM₂_01_eq, hb0, hd1]⟩)
                hnoloop₂
          obtain ⟨_, α₃, _, hα₃_bd, z₁, hz₁⟩ :=
            exists_two_row_rational_int 0 |M₂ 3 1| (by simp) (by omega) (by omega)
          have hMz : ∃ z₁' : ℤ, (M₂ 3 1 : ℚ) * α₃ = z₁' := by
            rcases le_or_gt 0 (M₂ 3 1) with hnn | hng
            · rw [abs_of_nonneg hnn] at hz₁; exact ⟨z₁, by simpa using hz₁⟩
            · rw [abs_of_neg hng] at hz₁; push_cast at hz₁; exact ⟨-z₁, by push_cast; linarith⟩
          rcases hMz with ⟨z₁', hz₁'⟩
          have ha_pos : (1 : ℚ) ≤ |(M₂ 2 0 : ℚ)| := by exact_mod_cast Int.one_le_abs ha_ne
          have haQ_ne : (M₂ 2 0 : ℚ) ≠ 0 := by exact_mod_cast ha_ne
          obtain ⟨δ, η, z₀, hδ_bd, hη_bd, hz₀⟩ := exists_linear_combo_int 1 (M₂ 2 0 : ℚ)
            ((M₂ 2 0 : ℚ) / 2 + (M₂ 3 0 : ℚ) * α₃) (1 / 3) (1 / 6) (by norm_num) (by norm_num)
            one_ne_zero haQ_ne (by rw [abs_one]; linarith)
          have hδ_lr := abs_le.mp hδ_bd; have hη_lr := abs_le.mp hη_bd
          rw [← colorable_signedPerm_mul_iff M₁ hQ 3]
          refine colorable_three_of_rational_interval M₂
            ![1 / 2 + δ / 2, 1 / 2 - δ / 2, 1 / 2 + η, α₃]
            (fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp <;>
              [exact ⟨by linarith, by linarith⟩; exact ⟨by linarith, by linarith⟩;
               exact ⟨by linarith, by linarith⟩; exact hα₃_bd]) (fun j ↦ ?_)
          · rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;> dsimp
            · refine ⟨z₀, ?_⟩; rw [hM₂_01_eq.1, hM₂_01_eq.2.2.1]; push_cast; linarith
            · refine ⟨z₁', ?_⟩; rw [hM₂_01_eq.2.1, hM₂_01_eq.2.2.2, hb0]; simp [hz₁']
        · refine lift_color3_or_tri_left hQ ?_
          have ha_ndvd : ¬ (3 : ℤ) ∣ M₂ 2 0 := fun h ↦ hnodiv₂ 2 ⟨h, h21_dvd⟩
          let ε : ℤ := if (3 : ℤ) ∣ M₂ 2 0 + 1 then 1 else -1
          have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
          have h3_ae : (3 : ℤ) ∣ M₂ 2 0 + ε := by
            dsimp [ε]; split_ifs with h <;>
              [exact h; (rw [Int.dvd_iff_emod_eq_zero] at ha_ndvd h ⊢; omega)]
          let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2
          have hσ_val : σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1 ∧ σ 3 = 3 := by decide
          let εv : Fin 4 → ℤ := ![1, ε, 1, 1]; let R := signedPermMatrix σ εv
          have hR : IsSignedPermMatrix R :=
            isSignedPermMatrix_signedPermMatrix σ εv fun i ↦ by fin_cases i <;> simp [εv, hε]
          let M₃ := R * M₂
          have hM₃_rows : M₃ 0 0 = M₂ 2 0 ∧ M₃ 0 1 = M₂ 2 1 ∧ M₃ 1 0 = ε ∧ M₃ 1 1 = 0 ∧
              M₃ 2 0 = -1 ∧ M₃ 2 1 = 0 ∧ M₃ 3 0 = M₂ 3 0 ∧ M₃ 3 1 = M₂ 3 1 := by
            simp [M₃, R, signedPermMatrix_mul_apply, hσ_val, εv, hM₂_01_eq]
          let Z₂ := collapseMatrix12 * M₃
          have hZ2_21 : Z₂ 2 1 = M₂ 3 1 := by simp [Z₂, hM₃_rows]
          have hZ2_rows : HasNoZeroRows Z₂ := (hasNoZeroRows_iff Z₂).mpr fun i ↦ by
            rcases fin3_cases i with rfl | rfl | rfl <;>
              [exact ⟨1, by simp [Z₂, hM₃_rows, hb0]⟩; exact ⟨0, by simp [Z₂, hM₃_rows]⟩;
               exact ⟨1, fun h0 ↦ h31_ndvd ((hZ2_21 ▸ h0) ▸ dvd_zero 3)⟩]
          by_cases hloopZ2 : HasLoops Z₂
          · rcases (hasLoops_iff Z₂).mp hloopZ2 with ⟨i, u, hu⟩
            have hr0 := congrFun hu 0; have hr1 := congrFun hu 1; have hr2 := congrFun hu 2
            simp only [Z₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, collapseMatrix12_mul_row0,
              collapseMatrix12_mul_row1, collapseMatrix12_mul_row2, hM₃_rows, add_zero]
              at hr0 hr1 hr2
            rcases fin3_cases i with rfl | rfl | rfl <;>
              simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte] at hr0 hr1 hr2
            · have h3dvd : (3 : ℤ) ∣ (M₂ 2 0 + ε) * u 0 + M₂ 2 1 * u 1 :=
                dvd_add (dvd_mul_of_dvd_left h3_ae _) (dvd_mul_of_dvd_left h21_dvd _)
              rw [hr0] at h3dvd; norm_num at h3dvd
            · have hu0 : u 0 = -1 := by linarith
              rw [hu0] at hr0 hr2; have haeq : -M₂ 2 0 + M₂ 2 1 * u 1 = ε := by linarith
              have hceq : -M₂ 3 0 + M₂ 3 1 * u 1 = 0 := by linarith
              let U' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 0], ![u 1, -1]]
              have hU' : IsUnimodular U' := (isUnimodular_fin2_iff U').mpr (Or.inl (by simp [U']))
              have hM₃U' : M₃ * U' =
                  Matrix.of ![![ε, -M₂ 2 1], ![-ε, 0], ![1, 0], ![0, -M₂ 3 1]] := by
                ext r c; rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
                  rcases fin2_cases c with rfl | rfl <;>
                  simp [U', Matrix.mul_apply, Fin.sum_univ_two, hM₃_rows, haeq, hceq]
              have hd_ne : -M₂ 3 1 ≠ 0 := fun h0 ↦ h31_ndvd (neg_eq_zero.mp h0 ▸ dvd_zero 3)
              have hmε : -ε = 1 ∨ -ε = -1 := by rcases hε with h1 | h1 <;> simp [h1]
              exact triTriangle_of_signs M₂ hR hU' hε hmε (Or.inl rfl) hd_ne hM₃U'
            · have hu0 : u 0 = 0 := by linarith
              rw [hu0, mul_zero, zero_add] at hr0
              have hu1 := (mul_eq_zero.mp hr0).resolve_left hb0; simp [hu0, hu1] at hr2
          · exact Or.inl ((colorable_signedPerm_mul_iff M₂ hR 3).mp <|
              (three_divisible_row_lemma Z₂ hZ2_rows hloopZ2
                (by simpa [Z₂, hM₃_rows] using h3_ae)
                (by simpa [Z₂, hM₃_rows] using h21_dvd)).of_hom
                (sacgGraph_collapse12_hom M₃ hloopZ2))

private theorem case1_loops_nonopp_ge2 (M : Matrix (Fin 4) (Fin 2) ℤ) (p a₀ a₁ x₂ : ℤ)
    (h00 : M 0 0 = p) (h01 : M 0 1 = a₀) (h10 : M 1 0 = -p) (h11 : M 1 1 = a₁)
    (h20 : M 2 0 = 0) (h21 : M 2 1 = x₂) (h30 : M 3 0 = 1) (h31 : M 3 1 = 0)
    (hp_ge2 : 2 ≤ |p|) (hx₂_ne : x₂ ≠ 0) (hx₂_ndvd : ¬ (3 : ℤ) ∣ x₂)
    (h3sum : (3 : ℤ) ∣ a₀ + a₁) (hsum_ne : a₀ + a₁ ≠ 0) : (sacgGraph M).Colorable 3 := by
  have ha_sum_ge3 : 3 ≤ |a₀ + a₁| := by
    obtain ⟨k, hk⟩ := h3sum; have hk0 : k ≠ 0 := fun h ↦ hsum_ne (by rw [hk, h, mul_zero])
    have := Int.one_le_abs hk0; rw [hk, abs_mul]; norm_num; omega
  by_cases hzmod_ok : ¬ (3 : ℤ) ∣ p ∧ ¬ (3 : ℤ) ∣ a₀
  · have hx₂_nz : (x₂ : ZMod 3) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hx₂_ndvd
    have ha₀_nz : (a₀ : ZMod 3) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hzmod_ok.2
    have hp_nz : (p : ZMod 3) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hzmod_ok.1
    obtain ⟨u₂, hu₂, hxu⟩ := zmod3_exists_mul_eq hx₂_nz (neg_ne_zero.mpr ha₀_nz)
    refine colorable_three_of_zmod_hom M ![2, 1, u₂, -(p : ZMod 3)] (fun i ↦ by
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp <;>
          first | decide | exact hu₂ | exact neg_ne_zero.mpr hp_nz) fun j ↦ ?_
    rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;> dsimp
    · rw [h00, h10, h20, h30]; push_cast; ring
    · have ha1_neg : (a₁ : ZMod 3) = -(a₀ : ZMod 3) := by
        have h0 : ((a₀ + a₁ : ℤ) : ZMod 3) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3sum
        push_cast at h0; exact eq_neg_of_add_eq_zero_right h0
      rw [h01, h11, h21, h31, ha1_neg, Int.cast_zero, zero_mul, add_zero,
        show (a₀ : ZMod 3) * 2 + -(a₀ : ZMod 3) * 1 = (a₀ : ZMod 3) by ring, hxu, add_neg_cancel]
  · by_cases hspec : |p| = 2 ∧ |x₂| = 1 ∧ |a₀ + a₁| = 3
    · have hp_ndvd : ¬ (3 : ℤ) ∣ p := fun ⟨q, hq⟩ ↦ by
        rw [hq, abs_mul] at hspec; norm_num at hspec; omega
      have ha₀_dvd : (3 : ℤ) ∣ a₀ := by by_contra h; exact hzmod_ok ⟨hp_ndvd, h⟩
      have ha₁_dvd : (3 : ℤ) ∣ a₁ := by
        have := dvd_sub h3sum ha₀_dvd; rwa [add_sub_cancel_left] at this
      obtain ⟨q₀, hq₀⟩ := ha₀_dvd; obtain ⟨q₁, hq₁⟩ := ha₁_dvd; let k : ℤ := q₀ - q₁
      have hk_odd : k % 2 = 1 := by
        have h3k : 3 * k = (a₀ + a₁) - 2 * a₁ := by dsimp [k]; linarith
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 3) |>.mp hspec.2.2 with h3 | h3 <;> omega
      let psgn : ℤ := if 0 ≤ p then 1 else -1; have hp_eq : p = 2 * psgn := by
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp hspec.1 with h | h <;> simp [psgn, h]
      have hpsgn2 : psgn * psgn = 1 := by dsimp [psgn]; split_ifs <;> norm_num
      let m : ℤ := k * psgn; have hkp_odd : m % 2 = 1 := by dsimp [m, psgn]; split_ifs <;> omega
      let seta : ℤ := if m % 4 = 1 then -1 else 1
      let δ : ℚ := (psgn : ℚ) / 6; let η₁ : ℚ := (seta : ℚ) / (4 * ((a₀ : ℚ) + (a₁ : ℚ)))
      have hη₁_lr := abs_le.mp <| le_of_eq (show |η₁| = 1 / 12 by
        dsimp [η₁, seta]; have ha_abs : |(a₀ : ℚ) + (a₁ : ℚ)| = 3 := by exact_mod_cast hspec.2.2
        split_ifs <;> rw [abs_div, abs_mul, ha_abs] <;> norm_num)
      have hδ_lr := abs_le.mp <| le_of_eq (show |δ| = 1 / 6 by
        dsimp [δ, psgn]; split_ifs <;> norm_num)
      refine colorable_three_of_rational_interval M
        ![1 / 2 + η₁ + δ / 2, 1 / 2 + η₁ - δ / 2, 1 / 2, 2 / 3]
        (fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp <;>
          [exact ⟨by linarith, by linarith⟩; exact ⟨by linarith, by linarith⟩;
           norm_num; norm_num]) (fun j ↦ ?_)
      · rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;> dsimp
        · refine ⟨1, ?_⟩; rw [h00, h10, h20, h30, hp_eq]; push_cast
          have hps : (psgn : ℚ) * psgn = 1 := by exact_mod_cast hpsgn2
          dsimp [δ]; linear_combination (1 / 3 : ℚ) * hps
        · let K₀ : ℤ := (a₀ + a₁ + x₂) / 2; let q₄ : ℤ := (m + seta) / 4
          have hK₀ : (2 : ℚ) * K₀ = (a₀ : ℚ) + a₁ + x₂ := by
            exact_mod_cast (by
              rcases abs_eq (by norm_num : (0 : ℤ) ≤ 3) |>.mp hspec.2.2 with h3 | h3 <;>
                rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hspec.2.1 with h1 | h1 <;>
                  dsimp [K₀] <;> omega : 2 * K₀ = a₀ + a₁ + x₂)
          have hq₄ : (4 : ℚ) * q₄ = (k : ℚ) * psgn + seta := by
            have h4 : 4 * q₄ = m + seta := by dsimp [q₄, seta]; split_ifs <;> omega
            have h4Q : (4 : ℚ) * q₄ = (m : ℚ) + seta := by exact_mod_cast h4
            dsimp [m] at h4Q; push_cast at h4Q; exact h4Q
          refine ⟨K₀ + q₄, ?_⟩; rw [h01, h11, h21, h31]
          have ha₀₁_ne : ((a₀ : ℚ) + (a₁ : ℚ)) ≠ 0 := by exact_mod_cast hsum_ne
          have h3k : (a₀ : ℚ) - a₁ = 3 * k := by exact_mod_cast (by linarith : a₀ - a₁ = 3 * k)
          have hη_mul : ((a₀ : ℚ) + a₁) * η₁ = (seta : ℚ) / 4 := by dsimp [η₁]; field_simp
          push_cast; dsimp [δ]
          linear_combination hη_mul - hK₀ / 2 - hq₄ / 4 + (psgn : ℚ) / 12 * h3k
    · have hbig : 3 ≤ |p| ∨ 2 ≤ |x₂| ∨ 6 ≤ |a₀ + a₁| := by
        by_contra hnot; apply hspec
        refine ⟨by omega, by have := Int.one_le_abs hx₂_ne; omega, ?_⟩
        obtain ⟨k, hk⟩ := h3sum; have hlt : |a₀ + a₁| < 6 := by omega
        have hk0 : k ≠ 0 := fun h0 ↦ hsum_ne (by rw [hk, h0, mul_zero])
        have := Int.one_le_abs hk0; rw [hk, abs_mul] at hlt ⊢; norm_num at hlt ⊢; omega
      have hp_pos : (2 : ℚ) ≤ |(p : ℚ)| := by exact_mod_cast hp_ge2
      have hs_pos : (3 : ℚ) ≤ |(a₀ : ℚ) + (a₁ : ℚ)| := by exact_mod_cast ha_sum_ge3
      let δ : ℚ := 1 / (3 * (p : ℚ)); let r₁ : ℚ := 1 / 6 - 1 / (6 * |(p : ℚ)|)
      have hr₁_ge : (1 : ℚ) / 12 ≤ r₁ := by
        have : 1 / (6 * |(p : ℚ)|) ≤ 1 / 12 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        dsimp [r₁]; linarith
      have h2H : 1 ≤ 2 * (|(a₀ : ℚ) + (a₁ : ℚ)| * r₁ + |(x₂ : ℚ)| * (1 / 6)) := by
        have hx_pos : (1 : ℚ) ≤ |(x₂ : ℚ)| := by exact_mod_cast Int.one_le_abs hx₂_ne
        rcases hbig with hp3 | hx2 | ha6
        · have hp3Q : (3 : ℚ) ≤ |(p : ℚ)| := by exact_mod_cast hp3
          have : 1 / (6 * |(p : ℚ)|) ≤ 1 / 18 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have : (1 / 9 : ℚ) ≤ r₁ := by dsimp [r₁]; linarith
          have : 3 * (1 / 9 : ℚ) ≤ |(a₀ : ℚ) + (a₁ : ℚ)| * r₁ := by nlinarith
          linarith
        · have : (2 : ℚ) ≤ |(x₂ : ℚ)| := by exact_mod_cast hx2
          have : 3 * (1 / 12 : ℚ) ≤ |(a₀ : ℚ) + (a₁ : ℚ)| * r₁ := by nlinarith
          linarith
        · have : (6 : ℚ) ≤ |(a₀ : ℚ) + (a₁ : ℚ)| := by exact_mod_cast ha6
          have : 6 * (1 / 12 : ℚ) ≤ |(a₀ : ℚ) + (a₁ : ℚ)| * r₁ := by nlinarith
          linarith
      let mid : ℚ := ((a₀ : ℚ) + (a₁ : ℚ)) / 2 + ((a₀ : ℚ) - (a₁ : ℚ)) * δ / 2 + (x₂ : ℚ) / 2
      have hs_neQ : (a₀ : ℚ) + (a₁ : ℚ) ≠ 0 := by exact_mod_cast hsum_ne
      have hx_neQ : (x₂ : ℚ) ≠ 0 := by exact_mod_cast hx₂_ne
      obtain ⟨η₁, η₂, z₁, hη₁_bd, hη₂_bd, hz₁⟩ := exists_linear_combo_int ((a₀ : ℚ) + (a₁ : ℚ))
        (x₂ : ℚ) mid r₁ (1 / 6) (by linarith) (by norm_num) hs_neQ hx_neQ h2H
      have hδ_lr : -(1 / (6 * |(p : ℚ)|)) ≤ δ / 2 ∧ δ / 2 ≤ 1 / (6 * |(p : ℚ)|) :=
        abs_le.mp <| le_of_eq (by
          dsimp [δ]; rw [abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 3),
            abs_of_pos (by norm_num : (0 : ℚ) < 2), abs_one]; ring)
      have hη₁_lr := abs_le.mp hη₁_bd; have hη₂_lr := abs_le.mp hη₂_bd; dsimp [r₁] at hη₁_lr
      refine colorable_three_of_rational_interval M
        ![1 / 2 + η₁ + δ / 2, 1 / 2 + η₁ - δ / 2, 1 / 2 + η₂, 2 / 3] (fun i ↦ ?_) (fun j ↦ ?_)
      · rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp <;>
          [exact ⟨by linarith, by linarith⟩; exact ⟨by linarith, by linarith⟩;
           exact ⟨by linarith, by linarith⟩; norm_num]
      · rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four] <;> dsimp
        · refine ⟨1, ?_⟩; rw [h00, h10, h20, h30]; push_cast
          have hp_neQ : (p : ℚ) ≠ 0 := fun h ↦ by rw [h, abs_zero] at hp_pos; norm_num at hp_pos
          have hpδ : (p : ℚ) * δ = 1 / 3 := by dsimp [δ]; field_simp
          linear_combination hpδ
        · refine ⟨z₁, ?_⟩; rw [h01, h11, h21, h31]; push_cast
          dsimp [mid] at hz₁; linear_combination hz₁

private theorem case1_loops_nonopp_helper (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hnoloop : ¬ HasLoops M)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (h30 : (3 : ℤ) ∣ M 0 0 + M 1 0) (h31 : (3 : ℤ) ∣ M 0 1 + M 1 1)
    (hloopZ : HasLoops (collapseMatrix12 * M)) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  obtain ⟨i₀, u, hu⟩ := (hasLoops_iff _).mp hloopZ; have hi₀ : i₀ = 1 ∨ i₀ = 2 := by
    rcases fin3_cases i₀ with rfl | rfl | rfl
    · have h0 := congrFun hu 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, collapseMatrix12_mul_row0,
        Pi.single_eq_same] at h0
      have h3dvd : (3 : ℤ) ∣ (M 0 0 + M 1 0) * u 0 + (M 0 1 + M 1 1) * u 1 :=
        dvd_add (dvd_mul_of_dvd_left h30 _) (dvd_mul_of_dvd_left h31 _)
      rw [h0] at h3dvd; norm_num at h3dvd
    · exact Or.inl rfl
    · exact Or.inr rfl
  let Q₀ : Matrix (Fin 4) (Fin 4) ℤ := if i₀ = 1 then swapRowMatrix 2 3 else 1
  have hQ₀ : IsSignedPermMatrix Q₀ := by
    dsimp [Q₀]; split_ifs <;>
      [exact isSignedPermMatrix_swapRowMatrix 2 3; exact isSignedPermMatrix_one 4]
  let M₀ := Q₀ * M
  have hM₀_rows : HasNoZeroRows M₀ := (hasNoZeroRows_signedPerm_mul M hQ₀).mpr hrows
  have hM₀_noloop : ¬ HasLoops M₀ := by rwa [hasLoops_signedPerm_mul M hQ₀]
  have hM₀_nodiv := not_row_three_dvd_signedPerm_mul M hQ₀ hnodiv
  have hM₀_3 : (3 : ℤ) ∣ M₀ 0 0 + M₀ 1 0 ∧ (3 : ℤ) ∣ M₀ 0 1 + M₀ 1 1 := by
    dsimp [M₀, Q₀]; split_ifs <;> simp [swap23_val, h30, h31]
  have hz : ((M₀ 0 0 + M₀ 1 0) * u 0 + (M₀ 0 1 + M₀ 1 1) * u 1 = 0) ∧
      (M₀ 2 0 * u 0 + M₀ 2 1 * u 1 = 0) ∧ (M₀ 3 0 * u 0 + M₀ 3 1 * u 1 = 1) := by
    have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, collapseMatrix12_mul_row0,
      collapseMatrix12_mul_row1, collapseMatrix12_mul_row2] at h0 h1 h2
    rcases hi₀ with rfl | rfl <;>
      simp only [M₀, Q₀, ↓reduceIte, Pi.single_apply, Fin.reduceEq, Matrix.one_mul,
        swapRowMatrix_mul_apply, swap23_val] at h0 h1 h2 ⊢
    · exact ⟨h0, h2, h1⟩
    · exact ⟨h0, h1, h2⟩
  let U₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![u 0, -M₀ 3 1], ![u 1, M₀ 3 0]]
  have hU₁ : IsUnimodular U₁ := (isUnimodular_fin2_iff U₁).mpr (Or.inl (by
    simp only [U₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; linarith [hz.2.2]))
  let M₁ := M₀ * U₁; let p : ℤ := M₁ 0 0
  have hM₁_col0 : M₁ 1 0 = -p ∧ M₁ 2 0 = 0 ∧ M₁ 3 0 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [p, M₁, U₁] <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> linarith
  have hM₁_3sum : (3 : ℤ) ∣ M₁ 0 1 + M₁ 1 1 := by
    dsimp [M₁, U₁]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (M₀ 0 0 * -M₀ 3 1 + M₀ 0 1 * M₀ 3 0) + (M₀ 1 0 * -M₀ 3 1 + M₀ 1 1 * M₀ 3 0) =
      (M₀ 0 0 + M₀ 1 0) * (-M₀ 3 1) + (M₀ 0 1 + M₀ 1 1) * M₀ 3 0 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hM₀_3.1 _) (dvd_mul_of_dvd_left hM₀_3.2 _)
  have hM₁_rows : HasNoZeroRows M₁ := (hasNoZeroRows_mul_unimodular M₀ hU₁).mpr hM₀_rows
  have hM₁_noloop : ¬ HasLoops M₁ := by rwa [hasLoops_mul_unimodular M₀ hU₁]
  have hM₁_nodiv := not_row_three_dvd_mul_unimodular M₀ hU₁ hM₀_nodiv
  have hp_ne : p ≠ 0 := fun hp0 ↦ hM₁_noloop <| (hasLoops_iff M₁).mpr
    ⟨3, ![1, 0], funext fun i ↦ by
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] <;>
        [change p * 1 + M₁ 0 1 * 0 = 0; rw [hM₁_col0.1]; rw [hM₁_col0.2.1]; rw [hM₁_col0.2.2]] <;>
        simp [hp0]⟩
  have hx₂_ne : M₁ 2 1 ≠ 0 := fun h0 ↦ by
    obtain ⟨j, hj⟩ := (hasNoZeroRows_iff M₁).mp hM₁_rows 2
    rcases fin2_cases j with rfl | rfl <;> [exact hj hM₁_col0.2.1; exact hj h0]
  refine lift_color3_or_tri_left hQ₀ (lift_color3_or_tri_right hU₁ ?_)
  by_cases hp1 : |p| = 1
  · have hp_pm : p = 1 ∨ p = -1 := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hp1
    have hnp_pm : -p = 1 ∨ -p = -1 := by rcases hp_pm with h | h <;> simp [h]
    let S := swapRowMatrix (2 : Fin 4) 3; have hSM₁ : S * M₁ * (1 : Matrix (Fin 2) (Fin 2) ℤ) =
        Matrix.of ![![p, M₁ 0 1], ![-p, M₁ 1 1], ![1, M₁ 3 1], ![0, M₁ 2 1]] := by
      rw [Matrix.mul_one]; ext i j
      (rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [S, swapRowMatrix_mul_apply, swap23_val, hM₁_col0]); rfl
    exact triTriangle_of_signs M₁ (isSignedPermMatrix_swapRowMatrix 2 3)
      (isUnimodular_one 2) hp_pm hnp_pm (Or.inl rfl) hx₂_ne hSM₁
  · have hp_ge2 : 2 ≤ |p| := by have := Int.one_le_abs hp_ne; omega
    let U₂ := addColMatrix (0 : Fin 2) 1 (-M₁ 3 1)
    have hU₂ := isUnimodular_addColMatrix (by decide : (0 : Fin 2) ≠ 1) (-M₁ 3 1)
    let M₂ := M₁ * U₂; have hM₂_col0 : M₂ 0 0 = p ∧ M₂ 1 0 = -p ∧ M₂ 2 0 = 0 ∧ M₂ 3 0 = 1 :=
      ⟨by simp [M₂, U₂]; rfl, by simp [M₂, U₂, hM₁_col0.1],
       by simp [M₂, U₂, hM₁_col0.2.1], by simp [M₂, U₂, hM₁_col0.2.2]⟩
    have hrow1 (r : Fin 4) : M₂ r 1 = M₁ r 1 - M₁ 3 1 * M₁ r 0 := by
      dsimp [M₂, U₂]; rw [mul_addColMatrix_apply _ (by decide : (0 : Fin 2) ≠ 1)]
      simp only [↓reduceIte]; ring
    have hM₂_21 : M₂ 2 1 = M₁ 2 1 := by rw [hrow1 2, hM₁_col0.2.1]; ring
    have hM₂_31 : M₂ 3 1 = 0 := by rw [hrow1 3, hM₁_col0.2.2]; ring
    let a₀ := M₂ 0 1; let a₁ := M₂ 1 1; let x₂ := M₁ 2 1
    have ha_sum_3 : (3 : ℤ) ∣ a₀ + a₁ := by
      rw [show a₀ + a₁ = M₂ 0 1 + M₂ 1 1 from rfl, hrow1 0, hrow1 1, show M₁ 0 0 = p from rfl,
        hM₁_col0.1, show M₁ 0 1 - M₁ 3 1 * p + (M₁ 1 1 - M₁ 3 1 * -p) = M₁ 0 1 + M₁ 1 1 by ring]
      exact hM₁_3sum
    have hM₂_rows : HasNoZeroRows M₂ := (hasNoZeroRows_mul_unimodular M₁ hU₂).mpr hM₁_rows
    have hM₂_noloop : ¬ HasLoops M₂ := by rwa [hasLoops_mul_unimodular M₁ hU₂]
    have hM₂_nodiv' : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M₂ i 0 ∧ (3 : ℤ) ∣ M₂ i 1) :=
      not_row_three_dvd_mul_unimodular M₁ hU₂ hM₁_nodiv
    have hx₂_ndvd : ¬ (3 : ℤ) ∣ x₂ := fun h ↦ hM₂_nodiv' 2
      ⟨hM₂_col0.2.2.1 ▸ dvd_zero 3, by rw [hM₂_21]; exact h⟩
    refine lift_color3_or_tri_right hU₂ ?_
    by_cases ha_sum0 : a₀ + a₁ = 0
    · exact case1_opp_rows_helper M₂ hM₂_rows hM₂_noloop hM₂_nodiv'
        ⟨by rw [hM₂_col0.2.1, hM₂_col0.1], by change a₁ = -a₀; linarith⟩
    · exact Or.inl (case1_loops_nonopp_ge2 M₂ p a₀ a₁ x₂ hM₂_col0.1 rfl hM₂_col0.2.1 rfl
        hM₂_col0.2.2.1 hM₂_21 hM₂_col0.2.2.2 hM₂_31 hp_ge2 hx₂_ne hx₂_ndvd ha_sum_3 ha_sum0)

/-- Case 1 of Theorem 1.2: if the sum of the first two rows of a loopless $4 \times 2$ matrix
with no zero rows is divisible by $3$, then either its SACG is $3$-colorable or the matrix is in
`IsTriTriangleFour`. -/
theorem thm_main_case1 (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hnoloop : ¬ HasLoops M)
    (h30 : (3 : ℤ) ∣ M 0 0 + M 1 0) (h31 : (3 : ℤ) ∣ M 0 1 + M 1 1) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  by_cases hdiv : ∃ i : Fin 4, (3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1
  · exact Or.inl (four_by_two_three_divisible_row_lemma M hrows hnoloop hdiv)
  · push Not at hdiv
    let Z := collapseMatrix12 * M; have hZ0 : (3 : ℤ) ∣ Z 0 0 := by simpa [Z] using h30
    have hZ1 : (3 : ℤ) ∣ Z 0 1 := by simpa [Z] using h31
    by_cases hloopZ : HasLoops Z
    · exact case1_loops_nonopp_helper M hrows hnoloop
        (fun i ⟨h0, h1⟩ ↦ hdiv i h0 h1) h30 h31 hloopZ
    · by_cases hZrows : HasNoZeroRows Z
      · exact Or.inl ((three_divisible_row_lemma Z hZrows hloopZ hZ0 hZ1).of_hom
          (sacgGraph_collapse12_hom M hloopZ))
      · have hopp : M 1 0 = -M 0 0 ∧ M 1 1 = -M 0 1 := by
          have hz0 : Z 0 0 = 0 ∧ Z 0 1 = 0 := by
            by_contra hne; apply hZrows; rw [hasNoZeroRows_iff]; intro i
            rcases fin3_cases i with rfl | rfl | rfl
            · by_contra hz; apply hne; constructor <;> [by_contra h0; by_contra h1] <;>
                [exact hz ⟨0, h0⟩; exact hz ⟨1, h1⟩]
            · simpa [Z] using (hasNoZeroRows_iff M).mp hrows 2
            · simpa [Z] using (hasNoZeroRows_iff M).mp hrows 3
          simp only [Z, collapseMatrix12_mul_row0] at hz0; constructor <;> omega
        exact case1_opp_rows_helper M hrows hnoloop (fun i ⟨h0, h1⟩ ↦ hdiv i h0 h1) hopp

/-- Pairwise Case 1 of Theorem 1.2: if any sum or difference of two distinct rows of a loopless
$4 \times 2$ matrix with no zero rows is divisible by $3$, then either its SACG is $3$-colorable
or the matrix is in `IsTriTriangleFour`. -/
theorem thm_main_case1_pair (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hnoloop : ¬ HasLoops M)
    (hdiv : ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  obtain ⟨P, hP, h30, h31⟩ := exists_signedPerm_pair_to_01 M hdiv
  exact lift_color3_or_tri_left hP <| thm_main_case1 (P * M)
    ((hasNoZeroRows_signedPerm_mul M hP).mpr hrows)
    (by rwa [hasLoops_signedPerm_mul M hP]) h30 h31

end Papers.arxiv_2511_10813
