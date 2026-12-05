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

public import Papers.arxiv_2511_10813.ModifiedHNFColoring
public import Papers.arxiv_2511_10813.PreModifiedHNF

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case 3(vi) and Exceptional Cases `(i)–(iv), (vi)` of Theorem 1.2

Formalization of generalized Case 3(vi) (`thm_main_case3_vi_gen`) and the unified exceptional
cases `(i)–(iv), (vi)` for Cases 2 and 3 (`thm_main_case2_3_exc_i_to_iv_or_vi`,
`thm_main_case2_exc_i_to_iv_or_vi`) for `arXiv:2511.10813` (*Four plane unit vectors generate a
$3$-colorable graph*) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-! ### Elementary Helpers, Preservations, and Shared Reduction Lemmas -/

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

private theorem swap02_3_eval : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧
    Equiv.swap (0 : Fin 3) 2 1 = 1 ∧ Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide

private theorem swap12_3_eval : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧
    Equiv.swap (1 : Fin 3) 2 1 = 2 ∧ Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide

private theorem swap23_4_eval : Equiv.swap (2 : Fin 4) 3 0 = 0 ∧
    Equiv.swap (2 : Fin 4) 3 1 = 1 ∧ Equiv.swap (2 : Fin 4) 3 2 = 3 ∧
    Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide

private theorem swap13_4_eval : Equiv.swap (1 : Fin 4) 3 0 = 0 ∧
    Equiv.swap (1 : Fin 4) 3 1 = 3 ∧ Equiv.swap (1 : Fin 4) 3 2 = 2 ∧
    Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide

private theorem hasNoZeroRows_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    HasNoZeroRows (M * U) ↔ HasNoZeroRows M := by
  have hfwd : ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : Matrix (Fin r) (Fin r) ℤ),
      HasNoZeroRows (A * B) → HasNoZeroRows A := fun A B hAB i ↦ by
    obtain ⟨j, hj⟩ := (hasNoZeroRows_iff _).mp hAB i
    by_contra! hA
    apply hj
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k, zero_mul]
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  exact ⟨hfwd M U, fun hM ↦ hfwd (M * U) V (by rwa [Matrix.mul_assoc, hUV, Matrix.mul_one])⟩

private theorem not_row_three_dvd_mul_unimodular {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U)
    (h : ∀ i : Fin m, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1)) :
    ∀ i : Fin m, ¬ ((3 : ℤ) ∣ (M * U) i 0 ∧ (3 : ℤ) ∣ (M * U) i 1) := by
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  intro i ⟨h0, h1⟩
  apply h i
  have hM : M = (M * U) * V := by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
  constructor <;> (conv_rhs => rw [hM, Matrix.mul_apply, Fin.sum_univ_two]) <;>
    exact dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)

private theorem not_row_three_dvd_signedPerm_mul {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P)
    (h : ∀ i : Fin m, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1)) :
    ∀ i : Fin m, ¬ ((3 : ℤ) ∣ (P * M) i 0 ∧ (3 : ℤ) ∣ (P * M) i 1) := by
  rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, ε, hε, rfl⟩
  intro i ⟨h0, h1⟩
  apply h (σ i)
  have hrow (j : Fin 2)
      (hj : (3 : ℤ) ∣ (Matrix.of (fun r c ↦ if c = σ r then ε r else 0) * M) i j) :
      (3 : ℤ) ∣ M (σ i) j := by
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hj
    rcases hε i with hs | hs <;> simpa [hs] using hj
  exact ⟨hrow 0 h0, hrow 1 h1⟩

private theorem no_pair_three_dvd_mul_unimodular {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U)
    (hnopair : ¬ ∃ (i j : Fin m) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1) :
    ¬ ∃ (i j : Fin m) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ (M * U) i 0 + ε * (M * U) j 0 ∧
      (3 : ℤ) ∣ (M * U) i 1 + ε * (M * U) j 1 := by
  rintro ⟨i, j, ε, hij, hε, h0, h1⟩
  apply hnopair
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  have hM : M = (M * U) * V := by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
  refine ⟨i, j, ε, hij, hε, ?_, ?_⟩ <;>
    (conv_rhs => rw [hM, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]) <;>
    · rw [show ∀ a b c d e f : ℤ,
        a * e + b * f + ε * (c * e + d * f) = (a + ε * c) * e + (b + ε * d) * f by
        intro _ _ _ _ _ _; ring]
      exact dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)

private theorem no_pair_three_dvd_signedPerm_mul {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P)
    (hnopair : ¬ ∃ (i j : Fin m) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1) :
    ¬ ∃ (i j : Fin m) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ (P * M) i 0 + ε * (P * M) j 0 ∧
      (3 : ℤ) ∣ (P * M) i 1 + ε * (P * M) j 1 := by
  rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, ε, hε, rfl⟩
  rintro ⟨i, j, δ, hij, hδ, h0, h1⟩
  apply hnopair
  have hrow (k : Fin m) (c : Fin 2) :
      (Matrix.of (fun r c' ↦ if c' = σ r then ε r else 0) * M) k c = ε k * M (σ k) c := by
    simp [Matrix.mul_apply]
  rw [hrow i 0, hrow j 0] at h0
  rw [hrow i 1, hrow j 1] at h1
  refine ⟨σ i, σ j, δ * ε i * ε j, fun heq ↦ hij (σ.injective heq), ?_, ?_, ?_⟩
  · rcases hδ with rfl | rfl <;> rcases hε i with hi | hi <;> rcases hε j with hj | hj <;>
      simp [hi, hj]
  · have hεi : ε i * ε i = 1 := by rcases hε i with h | h <;> simp [h]
    have hmul : (3 : ℤ) ∣ ε i * (ε i * M (σ i) 0 + δ * (ε j * M (σ j) 0)) :=
      dvd_mul_of_dvd_right h0 _
    rwa [show ε i * (ε i * M (σ i) 0 + δ * (ε j * M (σ j) 0)) =
      (ε i * ε i) * M (σ i) 0 + δ * ε i * ε j * M (σ j) 0 by ring, hεi, one_mul] at hmul
  · have hεi : ε i * ε i = 1 := by rcases hε i with h | h <;> simp [h]
    have hmul : (3 : ℤ) ∣ ε i * (ε i * M (σ i) 1 + δ * (ε j * M (σ j) 1)) :=
      dvd_mul_of_dvd_right h1 _
    rwa [show ε i * (ε i * M (σ i) 1 + δ * (ε j * M (σ j) 1)) =
      (ε i * ε i) * M (σ i) 1 + δ * ε i * ε j * M (σ j) 1 by ring, hεi, one_mul] at hmul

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

private theorem exists_unimodular_row_gcd_explicit {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin 2) ℤ) (hne : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnimodular U ∧
      (M * U) 0 0 = (Int.gcd (M 0 0) (M 0 1) : ℤ) ∧
      (M * U) 0 1 = 0 ∧
      U 0 1 = -(M 0 1 / (Int.gcd (M 0 0) (M 0 1) : ℤ)) ∧
      U 1 1 = M 0 0 / (Int.gcd (M 0 0) (M 0 1) : ℤ) := by
  set x : ℤ := M 0 0; set y : ℤ := M 0 1
  let g : ℤ := (Int.gcd x y : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr <| hne.elim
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
  refine ⟨U, (isUnimodular_fin2_iff U).mpr (Or.inl hdet), ?_, ?_, rfl, rfl⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, U, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact hbez.symm
  · change x * -(y / g) + y * (x / g) = 0
    linear_combination (y / g) * hx - (x / g) * hy

private theorem exists_left_bound_coeff (x b : ℤ) (hb : b ≠ 0) :
    ∃ (q ε : ℤ), (ε = 1 ∨ ε = -1) ∧ -|b| ≤ 2 * (ε * (x + q * b)) ∧ ε * (x + q * b) ≤ 0 := by
  let d : ℤ := |b|; have hd : 0 < d := abs_pos.mpr hb
  let s : ℤ := if 0 ≤ b then 1 else -1
  have hsb : s * b = d := by
    dsimp [s, d]; split_ifs with h <;>
      [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]]
  let r : ℤ := x % d; let k : ℤ := x / d
  have hdiv : d * k + r = x := Int.mul_ediv_add_emod x d
  have hr0 := Int.emod_nonneg x (ne_of_gt hd); have hrd := Int.emod_lt_of_pos x hd
  by_cases h2r : 2 * r ≤ d
  · have hc : -1 * (x + (-k) * s * b) = -r := by rw [mul_assoc (-k), hsb, ← hdiv]; ring
    exact ⟨(-k) * s, -1, Or.inr rfl, by rw [hc]; linarith, by rw [hc]; linarith⟩
  · have hc : 1 * (x + (-k - 1) * s * b) = r - d := by
      rw [mul_assoc (-k - 1), hsb, ← hdiv]; ring
    exact ⟨(-k - 1) * s, 1, Or.inl rfl, by rw [hc]; linarith, by rw [hc]; linarith⟩

private theorem signedPerm_mul_entry {m r : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ)
    (P : Matrix (Fin m) (Fin m) ℤ)
    (hP : P = Matrix.of fun i j ↦ if j = σ i then ε i else 0)
    (A : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) (j : Fin r) :
    (P * A) i j = ε i * A (σ i) j := by
  rw [hP, Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk; simp [hk]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private theorem hasLoops_one_zero_col0_eq_false (p u v : ℤ)
    (hp : p ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v) :
    ¬ HasLoops (Matrix.of ![![1, 0], ![p, u], ![p, v]]) := by
  rw [hasLoops_iff]; rintro ⟨i, w, hw⟩
  let N : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![p, u], ![p, v]]
  have h0 : w 0 = (Pi.single i (1 : ℤ) : Fin 3 → ℤ) 0 := by
    simpa [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw 0
  have h1 : p * w 0 + u * w 1 = (Pi.single i (1 : ℤ) : Fin 3 → ℤ) 1 := by
    simpa [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw 1
  have h2 : p * w 0 + v * w 1 = (Pi.single i (1 : ℤ) : Fin 3 → ℤ) 2 := by
    simpa [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw 2
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
  · have hw1 : w 1 = 0 := (mul_eq_zero.mp (by
      linear_combination h1 - h2 : (u - v) * w 1 = 0)).resolve_left (sub_ne_zero.mpr hne)
    rw [h0, hw1, mul_one, mul_zero, add_zero] at h1; exact hp h1
  · have hw1 : w 1 = 0 := (mul_eq_zero.mp (by
      linear_combination h2 - p * h0 : v * w 1 = 0)).resolve_left hv
    rw [h0, hw1] at h1; linarith
  · have hw1 : w 1 = 0 := (mul_eq_zero.mp (by
      linear_combination h1 - p * h0 : u * w 1 = 0)).resolve_left hu
    rw [h0, hw1] at h2; linarith

private theorem swap_rows12_not_colorable3 (p u v : ℤ)
    (h : ¬ (sacgGraph (Matrix.of ![![1, 0], ![p, u], ![p, v]])).Colorable 3) :
    ¬ (sacgGraph (Matrix.of ![![1, 0], ![p, v], ![p, u]])).Colorable 3 := by
  let Q := swapRowMatrix (1 : Fin 3) 2
  have hQ := isSignedPermMatrix_swapRowMatrix (1 : Fin 3) 2
  have hQM : Q * Matrix.of ![![1, 0], ![p, u], ![p, v]] =
      Matrix.of ![![1, 0], ![p, v], ![p, u]] := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;> simp [Q, swapRowMatrix_mul_apply, swap12_3_eval]
  intro hc; apply h; rw [← colorable_signedPerm_mul_iff _ hQ 3, hQM]; exact hc

private theorem zmod3_two_small_cases {x : ℤ} (hx : (x : ZMod 3) = 2)
    (hsm : |x| = 1 ∨ |x| = 2) : x = -1 ∨ x = 2 := by
  rcases hsm with h | h <;>
    [rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h with rfl | rfl;
     rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h with rfl | rfl]
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hx; decide)

private theorem colorable_three_of_one_zero_mHNF (p u q v : ℤ) (hu : u ≠ 0)
    (hmod : u ≡ v [ZMOD 3]) (hle : u ≤ v) (habs : |u| ≤ |v|) (hlb : -|u| ≤ 2 * p ∧ p ≤ 0)
    (hnoloop : ¬ HasLoops (Matrix.of ![![1, 0], ![p, u], ![q, v]]))
    (hnonexc : ¬ IsExceptionalMHNF (Matrix.of ![![1, 0], ![p, u], ![q, v]])) :
    (sacgGraph (Matrix.of ![![1, 0], ![p, u], ![q, v]])).Colorable 3 := by
  let M' : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![p, u], ![q, v]]
  have hv : v ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at habs; have := abs_pos.mpr hu; omega
  have hMHNF : IsModifiedHNF M' :=
    ⟨(hasNoZeroRows_iff M').mpr fun i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;>
          [exact ⟨0, by simp [M']⟩; exact ⟨1, by simpa [M'] using hu⟩;
           exact ⟨1, by simpa [M'] using hv⟩],
      (hasNoZeroCols_iff M').mpr fun j ↦ by
        rcases fin2_cases j with rfl | rfl <;>
          [exact ⟨0, by simp [M']⟩; exact ⟨1, by simpa [M'] using hu⟩],
      by simp [M'], by simp [M'], Or.inr (by simpa [M'] using hmod), hle, habs,
      by simpa [M', hu] using hlb⟩
  exact colorable_three_of_isModifiedHNF_nonexceptional M' hMHNF hnoloop hnonexc

/-! ### Step 1: Mod-3 Normalization for Case 3(vi) -/

private theorem case3_vi_mod3_normalize (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (hnopair : ¬ ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)
    {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hmod : a ≡ b [ZMOD 3])
    (hne_triv : ¬ (a = b ∧ (a = 1 ∨ a = -1)))
    (hZ : collapseMatrix34 * M = Matrix.of ![![1, 0], ![-1, a], ![-1, b]]) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ) (a' b' : ℤ),
      IsSignedPermMatrix P ∧ IsUnimodular U ∧
      (a' : ZMod 3) = 1 ∧ (b' : ZMod 3) = 1 ∧ ¬ (a' = b' ∧ (a' = 1 ∨ a' = -1)) ∧
      ((P * M * U) 2 0 : ZMod 3) = 0 ∧ ((P * M * U) 2 1 : ZMod 3) = 2 ∧
      collapseMatrix34 * (P * M * U) = Matrix.of ![![1, 0], ![-1, a'], ![-1, b']] := by
  have ha_nz : (a : ZMod 3) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha
  let U : Matrix (Fin 2) (Fin 2) ℤ := if (a : ZMod 3) = 1 then 1 else negColMatrix 1
  have hU : IsUnimodular U := by
    dsimp [U]; split_ifs <;> [exact isUnimodular_one 2; exact isUnimodular_negColMatrix 1]
  let a' : ℤ := if (a : ZMod 3) = 1 then a else -a
  let b' : ℤ := if (a : ZMod 3) = 1 then b else -b
  let M₁ := M * U
  have ha'1 : (a' : ZMod 3) = 1 := by
    dsimp [a']; rcases zmod3_cases (a : ZMod 3) with h | h | h
    · exact absurd h ha_nz
    · simp only [h, ↓reduceIte]
    · simp only [h, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte, Int.cast_neg]; decide
  have hb'1 : (b' : ZMod 3) = 1 := by
    have hab : (a' : ZMod 3) = (b' : ZMod 3) := by
      have hm := (ZMod.intCast_eq_intCast_iff a b 3).mpr hmod
      dsimp [a', b']; split_ifs <;> simp [hm]
    exact hab.symm.trans ha'1
  have hne' : ¬ (a' = b' ∧ (a' = 1 ∨ a' = -1)) := by
    dsimp [a', b']; split_ifs <;> [exact hne_triv; omega]
  have hZ₁ : collapseMatrix34 * M₁ = Matrix.of ![![1, 0], ![-1, a'], ![-1, b']] := by
    dsimp [M₁, U, a', b']; split_ifs
    · simpa using hZ
    · rw [← Matrix.mul_assoc, hZ]
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;> simp
  have hnodiv₁ := not_row_three_dvd_mul_unimodular M hU hnodiv
  have hnopair₁ := no_pair_three_dvd_mul_unimodular M hU hnopair
  have hr00 : M₁ 0 0 = 1 := by simpa using congrFun (congrFun hZ₁ 0) 0
  have hr01 : M₁ 0 1 = 0 := by simpa using congrFun (congrFun hZ₁ 0) 1
  have hr10 : M₁ 1 0 = -1 := by simpa using congrFun (congrFun hZ₁ 1) 0
  have hr11 : M₁ 1 1 = a' := by simpa using congrFun (congrFun hZ₁ 1) 1
  have hr23_0 : M₁ 2 0 + M₁ 3 0 = -1 := by simpa using congrFun (congrFun hZ₁ 2) 0
  have hr23_1 : M₁ 2 1 + M₁ 3 1 = b' := by simpa using congrFun (congrFun hZ₁ 2) 1
  have h30_z : (M₁ 3 0 : ZMod 3) = -1 - (M₁ 2 0 : ZMod 3) := by
    have hc : ((M₁ 2 0 + M₁ 3 0 : ℤ) : ZMod 3) = (-1 : ZMod 3) := by rw [hr23_0]; push_cast; rfl
    push_cast at hc; linear_combination hc
  have h31_z : (M₁ 3 1 : ZMod 3) = 1 - (M₁ 2 1 : ZMod 3) := by
    have hc : ((M₁ 2 1 + M₁ 3 1 : ℤ) : ZMod 3) = (b' : ZMod 3) := by rw [hr23_1]
    push_cast at hc; rw [hb'1] at hc; linear_combination hc
  have hbad (i j : Fin 4) (ε : ℤ) (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1)
      (h0 : ((M₁ i 0 : ZMod 3) + (ε : ZMod 3) * (M₁ j 0 : ZMod 3) = 0))
      (h1 : ((M₁ i 1 : ZMod 3) + (ε : ZMod 3) * (M₁ j 1 : ZMod 3) = 0)) : False := by
    apply hnopair₁; refine ⟨i, j, ε, hij, hε, ?_, ?_⟩ <;>
      · change ((3 : ℕ) : ℤ) ∣ _; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; assumption
  have hdivbad (i : Fin 4) (h0 : (M₁ i 0 : ZMod 3) = 0) (h1 : (M₁ i 1 : ZMod 3) = 0) : False := by
    apply hnodiv₁ i; constructor <;>
      · change ((3 : ℕ) : ℤ) ∣ _; rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2_cases : ((M₁ 2 0 : ZMod 3) = 0 ∧ (M₁ 2 1 : ZMod 3) = 2) ∨
      ((M₁ 2 0 : ZMod 3) = 2 ∧ (M₁ 2 1 : ZMod 3) = 2) := by
    rcases zmod3_cases (M₁ 2 0 : ZMod 3) with h0 | h0 | h0 <;>
      rcases zmod3_cases (M₁ 2 1 : ZMod 3) with h1 | h1 | h1
    · exact False.elim (hdivbad 2 h0 h1)
    · exact False.elim (hbad 3 0 1 (by decide) (Or.inl rfl)
        (by rw [h30_z, hr00, h0]; push_cast; decide)
        (by rw [h31_z, hr01, h1]; push_cast; decide))
    · exact Or.inl ⟨h0, h1⟩
    · exact False.elim (hbad 2 0 (-1) (by decide) (Or.inr rfl)
        (by rw [hr00, h0]; push_cast; decide) (by rw [hr01, h1]; push_cast; decide))
    · exact False.elim (hbad 3 0 (-1) (by decide) (Or.inr rfl)
        (by rw [h30_z, hr00, h0]; push_cast; decide)
        (by rw [h31_z, hr01, h1]; push_cast; decide))
    · exact False.elim (hbad 2 1 1 (by decide) (Or.inl rfl)
        (by rw [hr10, h0]; push_cast; decide) (by rw [hr11, ha'1, h1]; push_cast; decide))
    · exact False.elim (hbad 2 0 1 (by decide) (Or.inl rfl)
        (by rw [hr00, h0]; push_cast; decide) (by rw [hr01, h1]; push_cast; decide))
    · exact False.elim (hdivbad 3 (by rw [h30_z, h0]; decide) (by rw [h31_z, h1]; decide))
    · exact Or.inr ⟨h0, h1⟩
  rcases h2_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨1, U, a', b', isSignedPermMatrix_one 4, hU, ha'1, hb'1, hne',
      by simpa [M₁] using h0, by simpa [M₁] using h1, by simpa [M₁] using hZ₁⟩
  · refine ⟨swapRowMatrix 2 3, U, a', b', isSignedPermMatrix_swapRowMatrix 2 3, hU,
      ha'1, hb'1, hne', ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, swapRowMatrix_mul_apply, swap23_4_eval.2.2.1]
      change (M₁ 3 0 : ZMod 3) = 0; rw [h30_z, h0]; decide
    · rw [Matrix.mul_assoc, swapRowMatrix_mul_apply, swap23_4_eval.2.2.1]
      change (M₁ 3 1 : ZMod 3) = 2; rw [h31_z, h1]; decide
    · rw [Matrix.mul_assoc]
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;>
        simp [M₁, swap23_4_eval, hr00, hr01, hr10, hr11, hr23_0, hr23_1, add_comm]

/-! ### Step 2: Case `y31 = 0` -/

private theorem case3_vi_y31_zero (M : Matrix (Fin 4) (Fin 2) ℤ)
    {a b : ℤ} (ha1 : (a : ZMod 3) = 1) (hb1 : (b : ZMod 3) = 1)
    (hy31 : M 2 0 = 0) (hy32_z : (M 2 1 : ZMod 3) = 2)
    (hZ : collapseMatrix34 * M = Matrix.of ![![1, 0], ![-1, a], ![-1, b]]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  have hr00 : M 0 0 = 1 := by simpa using congrFun (congrFun hZ 0) 0
  have hr01 : M 0 1 = 0 := by simpa using congrFun (congrFun hZ 0) 1
  have hr10 : M 1 0 = -1 := by simpa using congrFun (congrFun hZ 1) 0
  have hr11 : M 1 1 = a := by simpa using congrFun (congrFun hZ 1) 1
  have hr23_0 : M 2 0 + M 3 0 = -1 := by simpa using congrFun (congrFun hZ 2) 0
  have hr23_1 : M 2 1 + M 3 1 = b := by simpa using congrFun (congrFun hZ 2) 1
  have hy41 : M 3 0 = -1 := by omega
  set y32 : ℤ := M 2 1
  by_cases hy32_neg1 : y32 = -1
  · refine Or.inr ?_
    rw [isTriTriangleFour_iff]
    let ε : Fin 4 → ℤ := ![1, -1, -1, -1]
    have hε : ∀ i : Fin 4, ε i = 1 ∨ ε i = -1 := fun i ↦ by fin_cases i <;> simp [ε]
    let P : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of fun i j ↦ if j = Equiv.swap (2 : Fin 4) 3 i then ε i else 0
    have hP : IsSignedPermMatrix P :=
      (isSignedPermMatrix_iff P).mpr ⟨Equiv.swap 2 3, ε, hε, rfl⟩
    have hdvd : (3 : ℤ) ∣ 0 + -a + (-b - 1) := by
      change ((3 : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ha1, hb1]; decide
    refine ⟨P, 1, 0, -a, -b - 1, hP, isUnimodular_one 2, hdvd, ?_⟩
    rw [Matrix.mul_one]
    ext i j
    rw [signedPerm_mul_entry (Equiv.swap (2 : Fin 4) 3) ε P rfl M i j]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    all_goals simp [ε, swap23_4_eval, hr00, hr01, hr10, hr11, hy31, hy41,
      show M 2 1 = -1 from hy32_neg1, show M 3 1 = b + 1 by omega]
    ring
  · have hy32_abs : 2 ≤ |y32| := by
      have hy32_ne0 : y32 ≠ 0 := fun h0 ↦ by rw [h0] at hy32_z; revert hy32_z; decide
      have hy32_ne1 : y32 ≠ 1 := fun h1 ↦ by rw [h1] at hy32_z; revert hy32_z; decide
      rcases le_or_gt 0 y32 with h | h <;>
        [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> omega
    let S := swapRowMatrix (2 : Fin 4) 3
    have hS := isSignedPermMatrix_swapRowMatrix (2 : Fin 4) 3
    let Z := collapseMatrix23 * (S * M)
    have hZ_entries : Z 0 0 = 1 ∧ Z 0 1 = 0 ∧ Z 1 0 = -2 ∧ Z 1 1 = a + b - y32 ∧
        Z 2 0 = 0 ∧ Z 2 1 = y32 := by
      have hy42 : M 3 1 = b - y32 := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Z, S, swap23_4_eval, hr00, hr01, hr10, hr11, hy31, hy41, hy42] <;> ring
    have hZ_noloop : ¬ HasLoops Z := by
      rw [hasLoops_iff]; rintro ⟨i, u, hu⟩
      have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hZ_entries] at h0 h1 h2
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
      · have hy0 : u 1 = 0 := (mul_eq_zero.mp (by linarith : y32 * u 1 = 0)).resolve_left
          (by intro h0'; rw [h0', abs_zero] at hy32_abs; omega)
        rw [hy0, mul_zero, add_zero] at h1; linarith
      · have hy0 : u 1 = 0 := (mul_eq_zero.mp (by linarith : y32 * u 1 = 0)).resolve_left
          (by intro h0'; rw [h0', abs_zero] at hy32_abs; omega)
        rw [hy0, mul_zero] at h1; linarith
      · rw [zero_mul, zero_add] at h2
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h2 with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
          rw [hy] at hy32_abs <;> norm_num at hy32_abs
    let P₀ := swapRowMatrix (0 : Fin 3) 2
    have hP₀ := isSignedPermMatrix_swapRowMatrix (0 : Fin 3) 2
    let U₀ := permColMatrix (Equiv.swap (0 : Fin 2) 1) *
      (if 0 ≤ y32 then 1 else negColMatrix 0)
    have hU₀ : IsUnimodular U₀ := (isUnimodular_permColMatrix _).mul
      (by split_ifs <;> [exact isUnimodular_one 2; exact isUnimodular_negColMatrix 0])
    let Z' := P₀ * Z * U₀
    have hZ'00 : Z' 0 0 = |y32| := by
      dsimp [Z', P₀, U₀]; split_ifs with h
      · simp [hZ_entries, abs_of_nonneg h]
      · rw [← Matrix.mul_assoc]; simp [hZ_entries, abs_of_neg (lt_of_not_ge h)]
    have hZ'01 : Z' 0 1 = 0 := by
      dsimp [Z', P₀, U₀]; split_ifs
      · simp [hZ_entries]
      · rw [← Matrix.mul_assoc]; simp [hZ_entries]
    have hZ'11 : Z' 1 1 = -2 := by
      dsimp [Z', P₀, U₀]; split_ifs
      · simp [swap02_3_eval, hZ_entries]
      · rw [← Matrix.mul_assoc]; simp [swap02_3_eval, hZ_entries]
    have hZ'21 : Z' 2 1 = 1 := by
      dsimp [Z', P₀, U₀]; split_ifs
      · simp [hZ_entries]
      · rw [← Matrix.mul_assoc]; simp [hZ_entries]
    have hZ'rows : HasNoZeroRows Z' := (hasNoZeroRows_iff Z').mpr fun i ↦ by
      rcases fin3_cases i with rfl | rfl | rfl
      · exact ⟨0, by rw [hZ'00]; omega⟩
      · exact ⟨1, by rw [hZ'11]; norm_num⟩
      · exact ⟨1, by rw [hZ'21]; norm_num⟩
    have hZ'cols : HasNoZeroCols Z' := (hasNoZeroCols_iff Z').mpr fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · exact ⟨0, by rw [hZ'00]; omega⟩
      · exact ⟨2, by rw [hZ'21]; norm_num⟩
    have hZ'mod : Z' 1 1 ≡ Z' 2 1 [ZMOD 3] := by rw [hZ'11, hZ'21]; decide
    obtain ⟨P₁, U₁, hP₁, hU₁, _, _, _, hMHNF, hM'00, _⟩ :=
      exists_modifiedHNF_of_prepared Z' hZ'rows hZ'cols (by rw [hZ'00]; omega) hZ'01 (Or.inr hZ'mod)
    let M' := P₁ * Z' * U₁
    have hM'_noloop : ¬ HasLoops M' := by
      rw [show M' = P₁ * (P₀ * Z * U₀) * U₁ from rfl,
        hasLoops_mul_unimodular _ hU₁, hasLoops_signedPerm_mul _ hP₁,
        hasLoops_mul_unimodular _ hU₀, hasLoops_signedPerm_mul _ hP₀]
      exact hZ_noloop
    have hM'_nonexc : ¬ IsExceptionalMHNF M' := by
      intro hex; rw [isExceptionalMHNF_iff] at hex
      have h00_eq1 : M' 0 0 = 1 := by
        rcases hex with ⟨k, s, hk, _, heq⟩ | ⟨k, s, hk, _, heq⟩ | ⟨k, hk, heq⟩ |
          ⟨k, hk, heq⟩ | ⟨k, s, hk, _, heq⟩ | ⟨k, a', hk, ha', hloop, heq⟩ <;>
          simpa using congrFun (congrFun heq 0) 0
      change M' 0 0 = Z' 0 0 at hM'00
      rw [h00_eq1, hZ'00] at hM'00; omega
    have hcolZ' : (sacgGraph Z').Colorable 3 :=
      (colorable_signedPerm_mul_iff Z' hP₁ 3).mp
        ((colorable_mul_unimodular_iff (P₁ * Z') hU₁ 3).mp
          (colorable_three_of_isModifiedHNF_nonexceptional M' hMHNF hM'_noloop hM'_nonexc))
    have hcolZ : (sacgGraph Z).Colorable 3 :=
      (colorable_signedPerm_mul_iff Z hP₀ 3).mp
        ((colorable_mul_unimodular_iff (P₀ * Z) hU₀ 3).mp hcolZ')
    exact Or.inl ((colorable_signedPerm_mul_iff M hS 3).mp
      (hcolZ.of_hom (sacgGraph_collapse23_hom (S * M) hZ_noloop)))

/-! ### Step 3: Case `y31 ≠ 0` and `a = b` -/

private theorem case3_vi_a_eq_b (M : Matrix (Fin 4) (Fin 2) ℤ)
    {a : ℤ} (ha1 : (a : ZMod 3) = 1) (ha_abs : 2 ≤ |a|)
    (hy31_ne : M 2 0 ≠ 0) (hy31_z : (M 2 0 : ZMod 3) = 0) (hy32_z : (M 2 1 : ZMod 3) = 2)
    (hZ : collapseMatrix34 * M = Matrix.of ![![1, 0], ![-1, a], ![-1, a]]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  have ha_ne0 : a ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ha_abs; norm_num at ha_abs
  have hr23_0 : M 2 0 + M 3 0 = -1 := by simpa using congrFun (congrFun hZ 2) 0
  have hr23_1 : M 2 1 + M 3 1 = a := by simpa using congrFun (congrFun hZ 2) 1
  set y31 : ℤ := M 2 0; set y32 : ℤ := M 2 1
  have hy31_dvd : (3 : ℤ) ∣ y31 := (ZMod.intCast_zmod_eq_zero_iff_dvd y31 3).mp hy31_z
  have hy31_abs : 3 ≤ |y31| := by
    obtain ⟨k, hk⟩ := hy31_dvd
    have hk0 : k ≠ 0 := fun h ↦ hy31_ne (by rw [hk, h, mul_zero])
    have := Int.one_le_abs hk0
    rw [hk, abs_mul]; norm_num; omega
  set x : ℤ := -1 - y31
  have hx_abs : 2 ≤ |x| := by
    rcases le_or_gt 0 y31 with h | h <;>
      [rw [abs_of_nonneg h] at hy31_abs; rw [abs_of_neg h] at hy31_abs] <;>
      [rw [abs_of_neg (by omega : x < 0)]; rw [abs_of_pos (by omega : 0 < x)]] <;> omega
  have hx_ne0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx_abs; norm_num at hx_abs
  let Z01 := collapseMatrix12 * M
  have hZ01_ent : Z01 0 0 = 0 ∧ Z01 0 1 = a ∧ Z01 1 0 = y31 ∧ Z01 1 1 = y32 ∧
      Z01 2 0 = x ∧ Z01 2 1 = a - y32 := by
    have h00 : M 0 0 = 1 := by simpa using congrFun (congrFun hZ 0) 0
    have h01 : M 0 1 = 0 := by simpa using congrFun (congrFun hZ 0) 1
    have h10 : M 1 0 = -1 := by simpa using congrFun (congrFun hZ 1) 0
    have h11 : M 1 1 = a := by simpa using congrFun (congrFun hZ 1) 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Z01, collapseMatrix12_mul_row0, collapseMatrix12_mul_row1,
        collapseMatrix12_mul_row2] <;>
      [omega; omega; rfl; rfl; (change M 3 0 = -1 - M 2 0; omega);
        (change M 3 1 = a - M 2 1; omega)]
  have hZ01_rows : HasNoZeroRows Z01 := (hasNoZeroRows_iff Z01).mpr fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact ⟨1, by rw [hZ01_ent.2.1]; exact ha_ne0⟩
    · exact ⟨0, by rw [hZ01_ent.2.2.1]; exact hy31_ne⟩
    · exact ⟨0, by rw [hZ01_ent.2.2.2.2.1]; exact hx_ne0⟩
  have hZ01_noloop : ¬ HasLoops Z01 := by
    rw [hasLoops_iff]; rintro ⟨i, u, hu⟩
    have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hZ01_ent] at h0 h1 h2
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
    · rw [zero_mul, zero_add] at h0
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h0 with ⟨ha', _⟩ | ⟨ha', _⟩ <;>
        rw [ha'] at ha_abs <;> norm_num at ha_abs
    · have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linarith : a * u 1 = 0)).resolve_left ha_ne0
      rw [hu1, mul_zero, add_zero] at h1
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨hy', _⟩ | ⟨hy', _⟩ <;>
        rw [hy'] at hy31_abs <;> norm_num at hy31_abs
    · have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linarith : a * u 1 = 0)).resolve_left ha_ne0
      rw [hu1, mul_zero, add_zero] at h2
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h2 with ⟨hx', _⟩ | ⟨hx', _⟩ <;>
        rw [hx'] at hx_abs <;> norm_num at hx_abs
  let S02 := swapRowMatrix (0 : Fin 3) 2
  have hS02 := isSignedPermMatrix_swapRowMatrix (0 : Fin 3) 2
  have hsw0 : (S02 * Z01) 0 0 = x ∧ (S02 * Z01) 0 1 = a - y32 := by
    simp [S02, swapRowMatrix_mul_apply, hZ01_ent]
  obtain ⟨U₁, hU₁, hgcd, hzero, hU01, hU11⟩ :=
    exists_unimodular_row_gcd_explicit (S02 * Z01) (Or.inl (by rw [hsw0.1]; exact hx_ne0))
  rw [hsw0.1, hsw0.2] at hgcd hU01 hU11
  let g : ℤ := (Int.gcd x (a - y32) : ℤ)
  have hg_pos : 0 < g := by
    dsimp [g]; exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hx_ne0)
  have hg_dvd_x : g ∣ x := Int.gcd_dvd_left x (a - y32)
  have hg_ndvd3 : (g : ZMod 3) ≠ 0 := fun hg0 ↦ by
    have h3x : (3 : ℤ) ∣ x := dvd_trans ((ZMod.intCast_zmod_eq_zero_iff_dvd g 3).mp hg0) hg_dvd_x
    have hx_z : (x : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mpr h3x
    have hx_z2 : (x : ZMod 3) = 2 := by dsimp [x]; push_cast; rw [hy31_z]; decide
    rw [hx_z] at hx_z2; revert hx_z2; decide
  let P₁ := negRowMatrix (1 : Fin 3)
  have hP₁ := isSignedPermMatrix_negRowMatrix (1 : Fin 3)
  let N := P₁ * ((S02 * Z01) * U₁)
  have hN00 : N 0 0 = g := by
    dsimp [N, P₁]; rw [negRowMatrix_mul_apply]; simp only [Fin.reduceEq, ↓reduceIte]; exact hgcd
  have hN01 : N 0 1 = 0 := by
    dsimp [N, P₁]; rw [negRowMatrix_mul_apply]; simp only [Fin.reduceEq, ↓reduceIte]; exact hzero
  have hN20 : N 2 0 = a * U₁ 1 0 := by
    dsimp [N, P₁, S02]; rw [negRowMatrix_mul_apply]; simp only [Fin.reduceEq, ↓reduceIte]
    rw [Matrix.mul_apply, Fin.sum_univ_two, swapRowMatrix_mul_apply, swapRowMatrix_mul_apply]
    change Z01 0 0 * U₁ 0 0 + Z01 0 1 * U₁ 1 0 = a * U₁ 1 0
    rw [hZ01_ent.1, hZ01_ent.2.1, zero_mul, zero_add]
  have hN21 : N 2 1 = a * (x / g) := by
    dsimp [N, P₁, S02]; rw [negRowMatrix_mul_apply]; simp only [Fin.reduceEq, ↓reduceIte]
    rw [Matrix.mul_apply, Fin.sum_univ_two, swapRowMatrix_mul_apply, swapRowMatrix_mul_apply]
    change Z01 0 0 * U₁ 0 1 + Z01 0 1 * U₁ 1 1 = a * (x / g)
    rw [hZ01_ent.1, hZ01_ent.2.1, zero_mul, zero_add, hU11]
  have hN11_mul : g * N 1 1 = y31 * (a - y32) - y32 * x := by
    have hx_eq : x / g * g = x := Int.ediv_mul_cancel hg_dvd_x
    have hy_eq : (a - y32) / g * g = a - y32 :=
      Int.ediv_mul_cancel (Int.gcd_dvd_right x (a - y32))
    have h11 : N 1 1 = -(y31 * U₁ 0 1 + y32 * U₁ 1 1) := by
      dsimp [N, P₁, S02]; rw [negRowMatrix_mul_apply]; simp only [↓reduceIte]
      rw [Matrix.mul_apply, Fin.sum_univ_two, swapRowMatrix_mul_apply, swapRowMatrix_mul_apply]
      change -(Z01 1 0 * U₁ 0 1 + Z01 1 1 * U₁ 1 1) = _
      rw [hZ01_ent.2.2.1, hZ01_ent.2.2.2.1]
    rw [h11, hU01, hU11]
    linear_combination y31 * hy_eq - y32 * hx_eq
  have hN_mod : N 1 1 ≡ N 2 1 [ZMOD 3] := by
    change _ ≡ _ [ZMOD ((3 : ℕ) : ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff]
    have hx_z : (x : ZMod 3) = 2 := by dsimp [x]; push_cast; rw [hy31_z]; decide
    have h1 : (g : ZMod 3) * (N 1 1 : ZMod 3) = 2 := by
      have hcast := congrArg (Int.cast (R := ZMod 3)) hN11_mul
      push_cast at hcast
      rw [hcast, hy31_z, hy32_z, hx_z, zero_mul, zero_sub]
      decide
    have h2 : (g : ZMod 3) * (N 2 1 : ZMod 3) = 2 := by
      rw [hN21]
      have hx_eq : g * (x / g) = x := mul_comm (x / g) g ▸ Int.ediv_mul_cancel hg_dvd_x
      have hcast := congrArg (Int.cast (R := ZMod 3)) hx_eq
      push_cast at hcast
      rw [Int.cast_mul, ← mul_assoc, mul_comm (g : ZMod 3) (a : ZMod 3), mul_assoc, hcast,
        ha1, hx_z]
      decide
    rcases zmod3_cases (g : ZMod 3) with hg0 | hg1 | hg2
    · exact absurd hg0 hg_ndvd3
    · rw [hg1, one_mul] at h1 h2; exact h1.trans h2.symm
    · have hinv : (2 : ZMod 3) * 2 = 1 := by decide
      have hf (z : ZMod 3) (hz : (g : ZMod 3) * z = 2) : z = 1 := by
        calc z = (2 * 2) * z := by rw [hinv, one_mul]
          _ = 2 * ((g : ZMod 3) * z) := by rw [← hg2]; ring
          _ = 1 := by rw [hz]; decide
      exact (hf _ h1).trans (hf _ h2).symm
  have hN_rows : HasNoZeroRows N :=
    (hasNoZeroRows_signedPerm_mul _ hP₁).mpr ((hasNoZeroRows_mul_unimodular _ hU₁).mpr
      ((hasNoZeroRows_signedPerm_mul Z01 hS02).mpr hZ01_rows))
  have hN_noloop : ¬ HasLoops N := by
    rw [show N = P₁ * (S02 * Z01 * U₁) from rfl,
      hasLoops_signedPerm_mul _ hP₁, hasLoops_mul_unimodular _ hU₁,
      hasLoops_signedPerm_mul _ hS02]
    exact hZ01_noloop
  have hxg_ne : x / g ≠ 0 := fun h0 ↦ by
    have := Int.ediv_mul_cancel hg_dvd_x; rw [h0, zero_mul] at this; exact hx_ne0 this.symm
  have hN_cols : HasNoZeroCols N := (hasNoZeroCols_iff N).mpr fun j ↦ by
    rcases fin2_cases j with rfl | rfl
    · exact ⟨0, by rw [hN00]; exact ne_of_gt hg_pos⟩
    · exact ⟨2, by rw [hN21]; exact mul_ne_zero ha_ne0 hxg_ne⟩
  obtain ⟨P₂, U₂, hP₂, hU₂, hP₂00, _, _, hMHNF, hM'00, hM'01⟩ :=
    exists_modifiedHNF_of_prepared N hN_rows hN_cols (by rw [hN00]; exact hg_pos) hN01
      (Or.inr hN_mod)
  let M' := P₂ * N * U₂
  change M' 0 0 = N 0 0 at hM'00; change M' 0 1 = 0 at hM'01
  have hM'_noloop : ¬ HasLoops M' := by
    rw [show M' = P₂ * N * U₂ from rfl,
      hasLoops_mul_unimodular _ hU₂, hasLoops_signedPerm_mul _ hP₂]
    exact hN_noloop
  have hM'_nonexc : ¬ IsExceptionalMHNF M' := by
    by_cases hg2 : 2 ≤ g
    · intro hex; rw [isExceptionalMHNF_iff] at hex
      have h00_1 : M' 0 0 = 1 := by
        rcases hex with ⟨k, s, hk, _, heq⟩ | ⟨k, s, hk, _, heq⟩ | ⟨k, hk, heq⟩ |
          ⟨k, hk, heq⟩ | ⟨k, s, hk, _, heq⟩ | ⟨k, a', hk, ha', hloop, heq⟩ <;>
          simpa using congrFun (congrFun heq 0) 0
      rw [h00_1, hN00] at hM'00; omega
    · have hg1 : g = 1 := by omega
      rcases (isSignedPermMatrix_iff P₂).mp hP₂ with ⟨σ, ε, hε, hP₂eq⟩
      have hσ0 : σ 0 = 0 := by
        by_contra hne0
        have hz : P₂ 0 0 = 0 := by rw [hP₂eq]; simp [Ne.symm hne0]
        rcases hP₂00 with h1 | h1 <;> rw [hz] at h1 <;> norm_num at h1
      have hP₂mul (i : Fin 3) (j : Fin 2) : (P₂ * N) i j = ε i * N (σ i) j :=
        signedPerm_mul_entry σ ε P₂ hP₂eq N i j
      have hM'ent (i : Fin 3) (j : Fin 2) :
          M' i j = ε i * (N (σ i) 0 * U₂ 0 j + N (σ i) 1 * U₂ 1 j) := by
        dsimp [M']; rw [Matrix.mul_apply, Fin.sum_univ_two, hP₂mul, hP₂mul]; ring
      have hU₂01 : U₂ 0 1 = 0 := by
        have h01 := hM'ent 0 1
        rw [hM'01, hσ0, hN00, hg1, hN01, one_mul, zero_mul, add_zero] at h01
        rcases hε 0 with h1 | h1 <;> rw [h1] at h01 <;> omega
      have hU₂11 : |U₂ 1 1| = 1 := by
        have hd := (isUnimodular_fin2_iff U₂).mp hU₂
        rw [hU₂01, zero_mul, sub_zero] at hd
        rcases hd with h1 | h1
        · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
            simp [hu]
        · have hneg : (-U₂ 0 0) * U₂ 1 1 = 1 := by linarith
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hneg with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
            simp [hu]
      let i₀ : Fin 3 := σ.symm 2
      have hi₀_ne : i₀ ≠ 0 := fun h0 ↦ by
        have := congrArg σ h0; simp [i₀, hσ0] at this
      have hi₀_12 : i₀ = 1 ∨ i₀ = 2 := by
        rcases fin3_cases i₀ with h | h | h
        · exact absurd h hi₀_ne
        · exact Or.inl h
        · exact Or.inr h
      have hσi₀ : σ i₀ = 2 := σ.apply_symm_apply 2
      have ha_dvd_0 : a ∣ M' i₀ 0 := by
        rw [hM'ent i₀ 0, hσi₀, hN20, hN21]
        exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (dvd_mul_right a _) _)
          (dvd_mul_of_dvd_left (dvd_mul_right a _) _)) _
      have ha_dvd_1 : a ∣ M' i₀ 1 := by
        rw [hM'ent i₀ 1, hσi₀, hU₂01, mul_zero, zero_add, hN21]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right a _) _) _
      have hM'i₀1_abs : 4 ≤ |M' i₀ 1| := by
        rw [hM'ent i₀ 1, hσi₀, hU₂01, mul_zero, zero_add, hN21, hg1, Int.ediv_one]
        have hεi : |ε i₀| = 1 := by rcases hε i₀ with h | h <;> simp [h]
        rw [abs_mul, abs_mul, abs_mul, hεi, one_mul, hU₂11, mul_one]
        nlinarith [ha_abs, hx_abs]
      have not_dvd1 : ¬ a ∣ (1 : ℤ) := fun hd1 ↦ by
        rcases hd1 with ⟨c, hc⟩
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc.symm with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] at ha_abs <;> norm_num at ha_abs
      intro hex; rw [isExceptionalMHNF_iff] at hex
      rcases hex with ⟨k, s, hk, hs, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, hk, heq⟩ |
          ⟨k, hk, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, a', hk, ha', hloop, heq⟩
      · have hi₀2 : i₀ = 2 := hi₀_12.resolve_left fun h1 ↦ by
          have h11 : M' 1 1 = 1 := by simpa using congrFun (congrFun heq 1) 1
          rw [h1, h11] at hM'i₀1_abs; norm_num at hM'i₀1_abs
        rw [hi₀2] at ha_dvd_0 ha_dvd_1
        have h20 : M' 2 0 = s * (3 * (k : ℤ)) := by
          simpa using congrFun (congrFun heq 2) 0
        have h21 : M' 2 1 = 1 + 3 * (k : ℤ) := by
          simpa using congrFun (congrFun heq 2) 1
        rw [h20] at ha_dvd_0; rw [h21] at ha_dvd_1
        have h3k : a ∣ 3 * (k : ℤ) := by
          rcases hs with rfl | rfl
          · simpa using ha_dvd_0
          · simpa using dvd_neg.mpr (by simpa using ha_dvd_0 : a ∣ -(3 * (k : ℤ)))
        exact not_dvd1 (by simpa [add_sub_cancel_right] using dvd_sub ha_dvd_1 h3k)
      · have hi₀2 : i₀ = 2 := hi₀_12.resolve_left fun h1 ↦ by
          have h11 : M' 1 1 = -1 := by simpa using congrFun (congrFun heq 1) 1
          rw [h1, h11] at hM'i₀1_abs; norm_num at hM'i₀1_abs
        rw [hi₀2] at ha_dvd_0 ha_dvd_1
        have h20 : M' 2 0 = s * (3 * (k : ℤ)) := by
          simpa using congrFun (congrFun heq 2) 0
        have h21 : M' 2 1 = -1 + 3 * (k : ℤ) := by
          simpa using congrFun (congrFun heq 2) 1
        rw [h20] at ha_dvd_0; rw [h21] at ha_dvd_1
        have h3k : a ∣ 3 * (k : ℤ) := by
          rcases hs with rfl | rfl
          · simpa using ha_dvd_0
          · simpa using dvd_neg.mpr (by simpa using ha_dvd_0 : a ∣ -(3 * (k : ℤ)))
        exact not_dvd1 (by
          simpa [show 3 * (k : ℤ) - (-1 + 3 * (k : ℤ)) = 1 by ring] using
            dvd_sub h3k ha_dvd_1)
      · have hi₀2 : i₀ = 2 := hi₀_12.resolve_left fun h1 ↦ by
          have h11 : M' 1 1 = 2 := by simpa using congrFun (congrFun heq 1) 1
          rw [h1, h11] at hM'i₀1_abs; norm_num at hM'i₀1_abs
        rw [hi₀2] at ha_dvd_0 ha_dvd_1
        have h20 : M' 2 0 = -1 - 3 * (k : ℤ) := by
          simpa using congrFun (congrFun heq 2) 0
        have h21 : M' 2 1 = 2 + 3 * (k : ℤ) := by
          simpa using congrFun (congrFun heq 2) 1
        rw [h20] at ha_dvd_0; rw [h21] at ha_dvd_1
        exact not_dvd1 (by
          simpa [show (-1 - 3 * (k : ℤ)) + (2 + 3 * (k : ℤ)) = 1 by ring] using
            dvd_add ha_dvd_0 ha_dvd_1)
      · have hi₀2 : i₀ = 2 := hi₀_12.resolve_left fun h1 ↦ by
          have h11 : M' 1 1 = -2 := by simpa using congrFun (congrFun heq 1) 1
          rw [h1, h11] at hM'i₀1_abs; norm_num at hM'i₀1_abs
        rw [hi₀2] at ha_dvd_0 ha_dvd_1
        have h20 : M' 2 0 = -1 + 3 * (k : ℤ) := by
          simpa using congrFun (congrFun heq 2) 0
        have h21 : M' 2 1 = -2 + 3 * (k : ℤ) := by
          simpa using congrFun (congrFun heq 2) 1
        rw [h20] at ha_dvd_0; rw [h21] at ha_dvd_1
        exact not_dvd1 (by
          simpa [show (-1 + 3 * (k : ℤ)) - (-2 + 3 * (k : ℤ)) = 1 by ring] using
            dvd_sub ha_dvd_0 ha_dvd_1)
      · rcases hi₀_12 with h1 | h2
        · have h11 : M' 1 1 = -1 := by simpa using congrFun (congrFun heq 1) 1
          rw [h1, h11] at hM'i₀1_abs; norm_num at hM'i₀1_abs
        · have h21 : M' 2 1 = 2 := by simpa using congrFun (congrFun heq 2) 1
          rw [h2, h21] at hM'i₀1_abs; norm_num at hM'i₀1_abs
      · have h_m1 : M' i₀ 0 = -1 := by
          rcases hi₀_12 with h1 | h2
          · rw [h1]; simpa using congrFun (congrFun heq 1) 0
          · rw [h2]; simpa using congrFun (congrFun heq 2) 0
        rw [h_m1] at ha_dvd_0
        exact not_dvd1 (dvd_neg.mp ha_dvd_0)
  have hcolN : (sacgGraph N).Colorable 3 :=
    (colorable_signedPerm_mul_iff N hP₂ 3).mp
      ((colorable_mul_unimodular_iff (P₂ * N) hU₂ 3).mp
        (colorable_three_of_isModifiedHNF_nonexceptional M' hMHNF hM'_noloop hM'_nonexc))
  have hcolZ01 : (sacgGraph Z01).Colorable 3 :=
    (colorable_signedPerm_mul_iff Z01 hS02 3).mp
      ((colorable_mul_unimodular_iff (S02 * Z01) hU₁ 3).mp
        ((colorable_signedPerm_mul_iff _ hP₁ 3).mp hcolN))
  exact Or.inl (hcolZ01.of_hom (sacgGraph_collapse12_hom M hZ01_noloop))

/-! ### Step 4: Case `y31 ≠ 0` and `a ≠ b` -/

private theorem almost_mHNF_of_not_colorable3 (p u v : ℤ)
    (hp : p ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hmod : u ≡ v [ZMOD 3]) (hne : u ≠ v)
    (hnot3 : ¬ (sacgGraph (Matrix.of ![![1, 0], ![p, u], ![p, v]])).Colorable 3) :
    |u| = 1 ∨ |u| = 2 ∨ |v| = 1 ∨ |v| = 2 ∨ |p| = 1 := by
  let N : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![p, u], ![p, v]]
  change ¬ (sacgGraph N).Colorable 3 at hnot3
  have hrows : HasNoZeroRows N := (hasNoZeroRows_iff N).mpr fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      [exact ⟨0, by simp [N]⟩; exact ⟨1, by simpa [N] using hu⟩;
       exact ⟨1, by simpa [N] using hv⟩]
  have hcols : HasNoZeroCols N := (hasNoZeroCols_iff N).mpr fun j ↦ by
    rcases fin2_cases j with rfl | rfl <;>
      [exact ⟨0, by simp [N]⟩; exact ⟨1, by simpa [N] using hu⟩]
  have hnoloop : ¬ HasLoops N := hasLoops_one_zero_col0_eq_false p u v hp hu hv hne
  obtain ⟨P, U, hP, hU, _, _, _, hMHNF, _⟩ :=
    exists_modifiedHNF_of_row0_one_zero N hrows hcols rfl rfl hmod
  let M' := P * N * U
  have hM'_noloop : ¬ HasLoops M' := by
    rw [show M' = P * N * U from rfl, hasLoops_mul_unimodular _ hU,
      hasLoops_signedPerm_mul _ hP]
    exact hnoloop
  have hM'_exc : IsExceptionalMHNF M' := by
    by_contra hnon
    exact hnot3 ((colorable_signedPerm_mul_iff N hP 3).mp
      ((colorable_mul_unimodular_iff (P * N) hU 3).mp
        (colorable_three_of_isModifiedHNF_nonexceptional M' hMHNF hM'_noloop hnon)))
  have hchi : (sacgGraph N).chromaticNumber = 4 := by
    rw [← chromaticNumber_signedPerm_mul N hP, ← chromaticNumber_mul_unimodular (P * N) hU]
    exact chromaticNumber_eq_four_of_isExceptionalMHNF M' hM'_exc
  exact almost_mHNF_lemma p u v hrows hcols hmod hne hchi

private theorem case3_vi_one_small_implies_both_small (p u v : ℤ)
    (hp : 2 ≤ |p|) (hne : u ≠ v) (hmod : u ≡ v [ZMOD 3])
    (_hu : ¬ (3 : ℤ) ∣ u) (hv : ¬ (3 : ℤ) ∣ v)
    (hu_sm : |u| = 1 ∨ |u| = 2)
    (hnot3 : ¬ (sacgGraph (Matrix.of ![![1, 0], ![p, u], ![p, v]])).Colorable 3) :
    |v| = 1 ∨ |v| = 2 := by
  by_contra hv_big
  have hv_abs : 4 ≤ |v| := by
    have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ dvd_zero 3)
    have hv3 : |v| ≠ 3 := fun h3 ↦ hv (by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 3) |>.mp h3 with rfl | rfl <;> decide)
    have := Int.one_le_abs hv0; omega
  let U₀ : Matrix (Fin 2) (Fin 2) ℤ := if 0 ≤ v then 1 else negColMatrix 1
  have hU₀ : IsUnimodular U₀ := by
    dsimp [U₀]; split_ifs <;> [exact isUnimodular_one 2; exact isUnimodular_negColMatrix 1]
  let u' : ℤ := if 0 ≤ v then u else -u
  let v' : ℤ := |v|
  have hv'4 : 4 ≤ v' := hv_abs
  have hu'_sm : |u'| = 1 ∨ |u'| = 2 := by
    dsimp [u']; split_ifs <;> [exact hu_sm; simpa [abs_neg] using hu_sm]
  have hmod' : u' ≡ v' [ZMOD 3] := by
    dsimp [u', v']; split_ifs with h
    · simpa [abs_of_nonneg h] using hmod
    · simpa [abs_of_neg (lt_of_not_ge h)] using hmod.neg
  let N' : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![p, u'], ![p, v']]
  have hN'_eq : Matrix.of ![![1, 0], ![p, u], ![p, v]] * U₀ = N' := by
    dsimp [U₀, u', v', N']; split_ifs with h
    · rw [Matrix.mul_one, abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;> simp
  have hnot3' : ¬ (sacgGraph N').Colorable 3 := fun hc ↦
    hnot3 ((colorable_mul_unimodular_iff _ hU₀ 3).mp (by rwa [hN'_eq]))
  have hu'0 : u' ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hu'_sm; omega
  obtain ⟨q, ε, hε, hlb1, hlb2⟩ := exists_left_bound_coeff p u' hu'0
  let P : Matrix (Fin 3) (Fin 3) ℤ := if ε = 1 then 1 else negRowMatrix 0
  let U : Matrix (Fin 2) (Fin 2) ℤ :=
    addColMatrix 1 0 q * (if ε = 1 then 1 else negColMatrix 0)
  have hP : IsSignedPermMatrix P := by
    dsimp [P]; split_ifs <;>
      [exact isSignedPermMatrix_one 3; exact isSignedPermMatrix_negRowMatrix 0]
  have hU : IsUnimodular U := (isUnimodular_addColMatrix (by decide : (1 : Fin 2) ≠ 0) q).mul
    (by split_ifs <;> [exact isUnimodular_one 2; exact isUnimodular_negColMatrix 0])
  let M' := P * N' * U
  have hM'_ent : M' 0 0 = 1 ∧ M' 0 1 = 0 ∧ M' 1 0 = ε * (p + q * u') ∧ M' 1 1 = u' ∧
      M' 2 0 = ε * (p + q * v') ∧ M' 2 1 = v' := by
    have hne10 : (1 : Fin 2) ≠ 0 := by decide
    rcases hε with rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [M', P, U, N', ↓reduceIte, Matrix.one_mul, Matrix.mul_one,
        mul_addColMatrix_apply _ hne10, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceEq]
      all_goals ring
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [M', P, U, N', show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte,
        ← Matrix.mul_assoc, mul_negColMatrix_apply, mul_addColMatrix_apply _ hne10,
        negRowMatrix_mul_apply, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceEq]
      all_goals ring
  have hMHNF : IsModifiedHNF M' :=
    ⟨(hasNoZeroRows_iff M').mpr fun i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl
        · exact ⟨0, by rw [hM'_ent.1]; norm_num⟩
        · exact ⟨1, by rw [hM'_ent.2.2.2.1]; exact hu'0⟩
        · exact ⟨1, by rw [hM'_ent.2.2.2.2.2]; omega⟩,
      (hasNoZeroCols_iff M').mpr fun j ↦ by
        rcases fin2_cases j with rfl | rfl
        · exact ⟨0, by rw [hM'_ent.1]; norm_num⟩
        · exact ⟨2, by rw [hM'_ent.2.2.2.2.2]; omega⟩,
      by rw [hM'_ent.1]; norm_num, hM'_ent.2.1,
      Or.inr (by rw [hM'_ent.2.2.2.1, hM'_ent.2.2.2.2.2]; exact hmod'),
      by rw [hM'_ent.2.2.2.1, hM'_ent.2.2.2.2.2]; have := le_abs_self u'; omega,
      by rw [hM'_ent.2.2.2.1, hM'_ent.2.2.2.2.2, abs_of_pos (by omega : 0 < v')]; omega,
      by rw [hM'_ent.2.2.2.1, hM'_ent.2.2.1]; simp only [hu'0, ne_eq, not_false_eq_true,
          ↓reduceIte]; exact ⟨hlb1, hlb2⟩⟩
  have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hp; norm_num at hp
  have huv_ne : u' ≠ v' := by have := abs_le.mp (show |u'| ≤ 2 by omega); omega
  have hM'_noloop : ¬ HasLoops M' := by
    rw [show M' = P * N' * U from rfl, hasLoops_mul_unimodular _ hU,
      hasLoops_signedPerm_mul _ hP]
    exact hasLoops_one_zero_col0_eq_false p u' v' hp_ne hu'0 (by omega) huv_ne
  have hM'_exc : IsExceptionalMHNF M' := by
    by_contra hnon
    exact hnot3' ((colorable_signedPerm_mul_iff N' hP 3).mp
      ((colorable_mul_unimodular_iff (P * N') hU 3).mp
        (colorable_three_of_isModifiedHNF_nonexceptional M' hMHNF hM'_noloop hnon)))
  have hcross : u' * M' 2 0 - v' * M' 1 0 = ε * p * (u' - v') := by
    rw [hM'_ent.2.2.1, hM'_ent.2.2.2.2.1]; ring
  have hcross_abs : |u' * M' 2 0 - v' * M' 1 0| = |u' - v'| := by
    rw [isExceptionalMHNF_iff] at hM'_exc
    rcases hM'_exc with ⟨k, s, hk, hs, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, hk, heq⟩ |
        ⟨k, hk, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, a', hk, ha', hloop, heq⟩
    · have h10 : M' 1 0 = 0 := by simpa using congrFun (congrFun heq 1) 0
      have h11 : u' = 1 := by simpa [hM'_ent.2.2.2.1] using congrFun (congrFun heq 1) 1
      have h20 : M' 2 0 = s * (3 * (k : ℤ)) := by simpa using congrFun (congrFun heq 2) 0
      have h21 : v' = 1 + 3 * (k : ℤ) := by
        simpa [hM'_ent.2.2.2.2.2] using congrFun (congrFun heq 2) 1
      rw [h10, h11, h20, h21, mul_zero, sub_zero, one_mul, show 1 - (1 + 3 * (k : ℤ)) =
        -(3 * (k : ℤ)) by ring, abs_neg, abs_mul,
        show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
    · have h10 : M' 1 0 = 0 := by simpa using congrFun (congrFun heq 1) 0
      have h11 : u' = -1 := by simpa [hM'_ent.2.2.2.1] using congrFun (congrFun heq 1) 1
      have h20 : M' 2 0 = s * (3 * (k : ℤ)) := by simpa using congrFun (congrFun heq 2) 0
      have h21 : v' = -1 + 3 * (k : ℤ) := by
        simpa [hM'_ent.2.2.2.2.2] using congrFun (congrFun heq 2) 1
      rw [h10, h11, h20, h21, mul_zero, sub_zero, show -1 * (s * (3 * (k : ℤ))) =
        (-s) * (3 * (k : ℤ)) by ring, show -1 - (-1 + 3 * (k : ℤ)) = -(3 * (k : ℤ)) by ring,
        abs_neg, abs_mul, show |-s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
    · have h10 : M' 1 0 = -1 := by simpa using congrFun (congrFun heq 1) 0
      have h11 : u' = 2 := by simpa [hM'_ent.2.2.2.1] using congrFun (congrFun heq 1) 1
      have h20 : M' 2 0 = -1 - 3 * (k : ℤ) := by simpa using congrFun (congrFun heq 2) 0
      have h21 : v' = 2 + 3 * (k : ℤ) := by
        simpa [hM'_ent.2.2.2.2.2] using congrFun (congrFun heq 2) 1
      rw [h10, h11, h20, h21, show 2 * (-1 - 3 * (k : ℤ)) - (2 + 3 * (k : ℤ)) * -1 =
        -(3 * (k : ℤ)) by ring, show 2 - (2 + 3 * (k : ℤ)) = -(3 * (k : ℤ)) by ring]
    · have h10 : M' 1 0 = -1 := by simpa using congrFun (congrFun heq 1) 0
      have h11 : u' = -2 := by simpa [hM'_ent.2.2.2.1] using congrFun (congrFun heq 1) 1
      have h20 : M' 2 0 = -1 + 3 * (k : ℤ) := by simpa using congrFun (congrFun heq 2) 0
      have h21 : v' = -2 + 3 * (k : ℤ) := by
        simpa [hM'_ent.2.2.2.2.2] using congrFun (congrFun heq 2) 1
      rw [h10, h11, h20, h21, show -2 * (-1 + 3 * (k : ℤ)) - (-2 + 3 * (k : ℤ)) * -1 =
        -(3 * (k : ℤ)) by ring, show -2 - (-2 + 3 * (k : ℤ)) = -(3 * (k : ℤ)) by ring]
    · have h21 : v' = 2 := by simpa [hM'_ent.2.2.2.2.2] using congrFun (congrFun heq 2) 1
      omega
    · have h10 : M' 1 0 = -1 := by simpa using congrFun (congrFun heq 1) 0
      have h20 : M' 2 0 = -1 := by simpa using congrFun (congrFun heq 2) 0
      rw [h10, h20, show u' * -1 - v' * -1 = -(u' - v') by ring, abs_neg]
  rw [hcross, abs_mul, abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> norm_num,
    one_mul] at hcross_abs
  have huv_pos : 0 < |u' - v'| := abs_pos.mpr (sub_ne_zero.mpr huv_ne)
  nlinarith [hp, huv_pos]

private theorem case3_vi_special_1_4_2 (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hy31_ne : M 2 0 ≠ 0) (hy31_z : (M 2 0 : ZMod 3) = 0)
    (hZ : collapseMatrix34 * M = Matrix.of ![![1, 0], ![-1, 1], ![-1, 4]])
    (hy32 : M 2 1 = 2) :
    (sacgGraph M).Colorable 3 := by
  have hr00 : M 0 0 = 1 := by simpa using congrFun (congrFun hZ 0) 0
  have hr01 : M 0 1 = 0 := by simpa using congrFun (congrFun hZ 0) 1
  have hr10 : M 1 0 = -1 := by simpa using congrFun (congrFun hZ 1) 0
  have hr11 : M 1 1 = 1 := by simpa using congrFun (congrFun hZ 1) 1
  have hr23_0 : M 2 0 + M 3 0 = -1 := by simpa using congrFun (congrFun hZ 2) 0
  have hr23_1 : M 2 1 + M 3 1 = 4 := by simpa using congrFun (congrFun hZ 2) 1
  set y31 : ℤ := M 2 0
  have hy31_dvd : (3 : ℤ) ∣ y31 := (ZMod.intCast_zmod_eq_zero_iff_dvd y31 3).mp hy31_z
  have hr31 : M 3 1 = 2 := by omega
  have hr30 : M 3 0 = -1 - y31 := by omega
  by_cases hneg3 : y31 = -3
  · refine colorable_three_of_rational_interval M ![1 / 3, 1 / 3, 1 / 3, 1 / 2]
      (fun i ↦ by fin_cases i <;> constructor <;> norm_num) fun j ↦ ?_
    rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four]
    · exact ⟨0, by rw [hr00, hr10, show M 2 0 = -3 from hneg3, hr30, hneg3]; norm_num⟩
    · exact ⟨2, by rw [hr01, hr11, hy32, hr31]; norm_num⟩
  · have hy31_cases : 3 ≤ y31 ∨ y31 ≤ -6 := by
      rcases hy31_dvd with ⟨k, hk⟩
      have hk0 : k ≠ 0 := fun h ↦ hy31_ne (by rw [hk, h, mul_zero])
      have hk_m1 : k ≠ -1 := fun h ↦ hneg3 (by rw [hk, h]; norm_num)
      omega
    rcases hy31_cases with hpos | hneg
    · let t : ℚ := 1 / (2 * ((y31 : ℚ) + 2))
      have hyQ : (3 : ℚ) ≤ y31 := by exact_mod_cast hpos
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have ht_le : t ≤ 1 / 10 := by
        dsimp [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have ht_mul : ((y31 : ℚ) + 2) * t = 1 / 2 := by dsimp [t]; field_simp
      refine colorable_three_of_rational_interval M ![1 / 2, 1 / 3 + 2 * t, 2 / 3 - t, 2 / 3]
        (fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp <;>
          constructor <;> linarith) fun j ↦ ?_
      rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four]
      · refine ⟨-1, ?_⟩
        rw [hr00, hr10, show M 2 0 = y31 from rfl, hr30]; push_cast; linear_combination -ht_mul
      · refine ⟨3, ?_⟩; rw [hr01, hr11, hy32, hr31]; push_cast; ring
    · let t : ℚ := 1 / (-2 * ((y31 : ℚ) + 2))
      have hyQ : (y31 : ℚ) ≤ -6 := by exact_mod_cast hneg
      have ht_pos : 0 < t := by dsimp [t]; rw [one_div_pos]; linarith
      have ht_le : t ≤ 1 / 8 := by
        dsimp [t]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have ht_mul : ((y31 : ℚ) + 2) * t = -(1 / 2) := by
        dsimp [t]
        have hne : (y31 : ℚ) + 2 ≠ 0 := by linarith
        field_simp
      refine colorable_three_of_rational_interval M ![1 / 2, 1 / 3 + 2 * t, 2 / 3 - t, 2 / 3]
        (fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp <;>
          constructor <;> linarith) fun j ↦ ?_
      rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_four]
      · refine ⟨0, ?_⟩
        rw [hr00, hr10, show M 2 0 = y31 from rfl, hr30]; push_cast; linear_combination -ht_mul
      · refine ⟨3, ?_⟩; rw [hr01, hr11, hy32, hr31]; push_cast; ring

private theorem case3_vi_c2_kill_neg1_neg4 (y31 : ℤ)
    (hy31_ne : y31 ≠ 0) (hy31_dvd : (3 : ℤ) ∣ y31) :
    (sacgGraph (Matrix.of ![![1, 0], ![y31, -1], ![y31, -4]])).Colorable 3 := by
  let C₂ : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![y31, -1], ![y31, -4]]
  have hC₂_noloop : ¬ HasLoops C₂ :=
    hasLoops_one_zero_col0_eq_false y31 (-1) (-4) hy31_ne (by decide) (by decide) (by decide)
  let U : Matrix (Fin 2) (Fin 2) ℤ := negColMatrix 1 * addColMatrix 1 0 (-y31)
  have hU := (isUnimodular_negColMatrix (1 : Fin 2)).mul
    (isUnimodular_addColMatrix (by decide : (1 : Fin 2) ≠ 0) (-y31))
  have hM' : C₂ * U = Matrix.of ![![1, 0], ![0, 1], ![-3 * y31, 4]] := by
    ext i j; simp only [U, C₂, ← Matrix.mul_assoc,
      mul_addColMatrix_apply _ (by decide : (1 : Fin 2) ≠ 0)]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      · simp only [mul_negColMatrix_apply, Matrix.of_apply, Matrix.cons_val,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
  have hnoloop' : ¬ HasLoops (Matrix.of ![![1, 0], ![0, 1], ![-3 * y31, 4]]) := by
    rw [← hM', hasLoops_mul_unimodular _ hU]; exact hC₂_noloop
  have hnon : ¬ IsExceptionalMHNF (Matrix.of ![![1, 0], ![0, 1], ![-3 * y31, 4]]) := by
    rw [isExceptionalMHNF_iff]
    rintro (⟨k, s, hk, hs, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, hk, heq⟩ |
        ⟨k, hk, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, a', hk, ha', hloop, heq⟩)
    · have h20 : -3 * y31 = s * (3 * (k : ℤ)) := by simpa using congrFun (congrFun heq 2) 0
      have h21 : (4 : ℤ) = 1 + 3 * (k : ℤ) := by simpa using congrFun (congrFun heq 2) 1
      have hk1 : k = 1 := by omega
      rw [hk1] at h20; rcases hy31_dvd with ⟨m, hm⟩; rcases hs with rfl | rfl <;> omega
    · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (1 : ℤ) = -1) (by decide)
    · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (1 : ℤ) = 2) (by decide)
    · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (1 : ℤ) = -2) (by decide)
    · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (1 : ℤ) = -1) (by decide)
    · exact absurd (by simpa using congrFun (congrFun heq 1) 0 : (0 : ℤ) = -1) (by decide)
  have hcol := colorable_three_of_one_zero_mHNF 0 1 (-3 * y31) 4 (by norm_num)
    (by decide) (by norm_num) (by norm_num) (by norm_num) hnoloop' hnon
  rw [← hM', colorable_mul_unimodular_iff _ hU 3] at hcol; exact hcol

private theorem case3_vi_c2_kill_2_5 (y31 : ℤ)
    (hy31_ne : y31 ≠ 0) (hy31_dvd : (3 : ℤ) ∣ y31) :
    (sacgGraph (Matrix.of ![![1, 0], ![y31, 2], ![y31, 5]])).Colorable 3 := by
  let C₂ : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![y31, 2], ![y31, 5]]
  have hC₂_noloop : ¬ HasLoops C₂ :=
    hasLoops_one_zero_col0_eq_false y31 2 5 hy31_ne (by decide) (by decide) (by decide)
  by_cases heven : y31 % 2 = 0
  · let m : ℤ := y31 / 2
    have hm2 : 2 * m = y31 := by omega
    let U := addColMatrix (1 : Fin 2) 0 (-m)
    have hU := isUnimodular_addColMatrix (by decide : (1 : Fin 2) ≠ 0) (-m)
    have hM' : C₂ * U = Matrix.of ![![1, 0], ![0, 2], ![-3 * m, 5]] := by
      ext i j; simp only [U, C₂, mul_addColMatrix_apply _ (by decide : (1 : Fin 2) ≠ 0)]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      all_goals
        simp only [← hm2, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      all_goals ring
    have hnoloop' : ¬ HasLoops (Matrix.of ![![1, 0], ![0, 2], ![-3 * m, 5]]) := by
      rw [← hM', hasLoops_mul_unimodular _ hU]; exact hC₂_noloop
    have hnon : ¬ IsExceptionalMHNF (Matrix.of ![![1, 0], ![0, 2], ![-3 * m, 5]]) := by
      rw [isExceptionalMHNF_iff]
      rintro (⟨k, s, hk, hs, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, hk, heq⟩ |
          ⟨k, hk, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, a', hk, ha', hloop, heq⟩)
      · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (2 : ℤ) = 1) (by decide)
      · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (2 : ℤ) = -1) (by decide)
      · exact absurd (by simpa using congrFun (congrFun heq 1) 0 : (0 : ℤ) = -1) (by decide)
      · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (2 : ℤ) = -2) (by decide)
      · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (2 : ℤ) = -1) (by decide)
      · exact absurd (by simpa using congrFun (congrFun heq 1) 0 : (0 : ℤ) = -1) (by decide)
    have hcol := colorable_three_of_one_zero_mHNF 0 2 (-3 * m) 5 (by norm_num)
      (by decide) (by norm_num) (by norm_num) (by norm_num) hnoloop' hnon
    rw [← hM', colorable_mul_unimodular_iff _ hU 3] at hcol; exact hcol
  · let m : ℤ := (y31 - 1) / 2
    have hm2 : 2 * m + 1 = y31 := by omega
    let U := addColMatrix (1 : Fin 2) 0 (-(m + 1))
    have hU := isUnimodular_addColMatrix (by decide : (1 : Fin 2) ≠ 0) (-(m + 1))
    have hM' : C₂ * U = Matrix.of ![![1, 0], ![-1, 2], ![-3 * m - 4, 5]] := by
      ext i j; simp only [U, C₂, mul_addColMatrix_apply _ (by decide : (1 : Fin 2) ≠ 0)]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      all_goals
        simp only [← hm2, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      all_goals ring
    have hnoloop' : ¬ HasLoops (Matrix.of ![![1, 0], ![-1, 2], ![-3 * m - 4, 5]]) := by
      rw [← hM', hasLoops_mul_unimodular _ hU]; exact hC₂_noloop
    have hnon : ¬ IsExceptionalMHNF (Matrix.of ![![1, 0], ![-1, 2], ![-3 * m - 4, 5]]) := by
      rw [isExceptionalMHNF_iff]
      rintro (⟨k, s, hk, hs, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, hk, heq⟩ |
          ⟨k, hk, heq⟩ | ⟨k, s, hk, hs, heq⟩ | ⟨k, a', hk, ha', hloop, heq⟩)
      · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (2 : ℤ) = 1) (by decide)
      · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (2 : ℤ) = -1) (by decide)
      · have h20 : -3 * m - 4 = -1 - 3 * (k : ℤ) := by
          simpa using congrFun (congrFun heq 2) 0
        have h21 : (5 : ℤ) = 2 + 3 * (k : ℤ) := by simpa using congrFun (congrFun heq 2) 1
        rcases hy31_dvd with ⟨t, ht⟩; omega
      · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (2 : ℤ) = -2) (by decide)
      · exact absurd (by simpa using congrFun (congrFun heq 1) 1 : (2 : ℤ) = -1) (by decide)
      · have h20 : -3 * m - 4 = -1 := by simpa using congrFun (congrFun heq 2) 0
        rcases hy31_dvd with ⟨t, ht⟩; omega
    have hcol := colorable_three_of_one_zero_mHNF (-1) 2 (-3 * m - 4) 5 (by norm_num)
      (by decide) (by norm_num) (by norm_num) (by norm_num) hnoloop' hnon
    rw [← hM', colorable_mul_unimodular_iff _ hU 3] at hcol; exact hcol

private theorem case3_vi_c2_kill (y31 u v : ℤ) (hy31_ne : y31 ≠ 0) (hy31_dvd : (3 : ℤ) ∣ y31)
    (huv : (u = -4 ∧ v = -1) ∨ (u = -1 ∧ v = -4) ∨ (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 5)) :
    (sacgGraph (Matrix.of ![![1, 0], ![y31, u], ![y31, v]])).Colorable 3 := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hP := isSignedPermMatrix_swapRowMatrix (1 : Fin 3) 2
    have hsw : swapRowMatrix (1 : Fin 3) 2 * Matrix.of ![![1, 0], ![y31, -4], ![y31, -1]] =
        Matrix.of ![![1, 0], ![y31, -1], ![y31, -4]] := by
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;> simp [swapRowMatrix_mul_apply, swap12_3_eval]
    exact (colorable_signedPerm_mul_iff _ hP 3).mp
      (hsw ▸ case3_vi_c2_kill_neg1_neg4 y31 hy31_ne hy31_dvd)
  · exact case3_vi_c2_kill_neg1_neg4 y31 hy31_ne hy31_dvd
  · have hP := isSignedPermMatrix_swapRowMatrix (1 : Fin 3) 2
    have hsw : swapRowMatrix (1 : Fin 3) 2 * Matrix.of ![![1, 0], ![y31, 5], ![y31, 2]] =
        Matrix.of ![![1, 0], ![y31, 2], ![y31, 5]] := by
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;> simp [swapRowMatrix_mul_apply, swap12_3_eval]
    exact (colorable_signedPerm_mul_iff _ hP 3).mp
      (hsw ▸ case3_vi_c2_kill_2_5 y31 hy31_ne hy31_dvd)
  · exact case3_vi_c2_kill_2_5 y31 hy31_ne hy31_dvd

private theorem case3_vi_a_ne_b (M : Matrix (Fin 4) (Fin 2) ℤ)
    {a b : ℤ} (ha1 : (a : ZMod 3) = 1) (hb1 : (b : ZMod 3) = 1) (hab : a ≠ b)
    (hy31_ne : M 2 0 ≠ 0) (hy31_z : (M 2 0 : ZMod 3) = 0) (hy32_z : (M 2 1 : ZMod 3) = 2)
    (hZ : collapseMatrix34 * M = Matrix.of ![![1, 0], ![-1, a], ![-1, b]]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  have hr00 : M 0 0 = 1 := by simpa using congrFun (congrFun hZ 0) 0
  have hr01 : M 0 1 = 0 := by simpa using congrFun (congrFun hZ 0) 1
  have hr10 : M 1 0 = -1 := by simpa using congrFun (congrFun hZ 1) 0
  have hr11 : M 1 1 = a := by simpa using congrFun (congrFun hZ 1) 1
  have hr23_0 : M 2 0 + M 3 0 = -1 := by simpa using congrFun (congrFun hZ 2) 0
  have hr23_1 : M 2 1 + M 3 1 = b := by simpa using congrFun (congrFun hZ 2) 1
  set y31 : ℤ := M 2 0; set y32 : ℤ := M 2 1
  have hy31_dvd : (3 : ℤ) ∣ y31 := (ZMod.intCast_zmod_eq_zero_iff_dvd y31 3).mp hy31_z
  have hy31_abs : 3 ≤ |y31| := by
    obtain ⟨k, hk⟩ := hy31_dvd
    have hk0 : k ≠ 0 := fun h ↦ hy31_ne (by rw [hk, h, mul_zero])
    have := Int.one_le_abs hk0
    rw [hk, abs_mul]; norm_num; omega
  have hy41 : M 3 0 = -1 - y31 := by omega
  have hy42 : M 3 1 = b - y32 := by omega
  by_cases hsp1 : a = 1 ∧ b = -2 ∧ y32 = -1
  · rcases hsp1 with ⟨rfl, rfl, hy32_eq⟩
    refine Or.inr ?_
    rw [isTriTriangleFour_iff]
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    have hσ : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 0 := by decide
    let ε : Fin 4 → ℤ := ![1, -1, -1, 1]
    have hε : ∀ i : Fin 4, ε i = 1 ∨ ε i = -1 := fun i ↦ by fin_cases i <;> simp [ε]
    let P : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if j = σ i then ε i else 0
    have hP : IsSignedPermMatrix P := (isSignedPermMatrix_iff P).mpr ⟨σ, ε, hε, rfl⟩
    let U := permColMatrix (Equiv.swap (0 : Fin 2) 1)
    have hU := isUnimodular_permColMatrix (Equiv.swap (0 : Fin 2) 1)
    have hdvd : (3 : ℤ) ∣ -1 + -y31 + (1 + y31) := by ring_nf; exact dvd_zero 3
    refine ⟨P, U, -1, -y31, 1 + y31, hP, hU, hdvd, ?_⟩
    ext i j
    rw [mul_permColMatrix_apply, signedPerm_mul_entry σ ε P rfl M i _]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      · simp only [hσ, ε, hr00, hr01, hr10, hr11, hy41,
          show M 2 0 = y31 from rfl, show M 2 1 = -1 from hy32_eq,
          show M 3 1 = -1 by rw [hy42, hy32_eq]; ring,
          triTriangleMatrix_apply, Matrix.cons_val, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring
  · by_cases hsp2 : a = 1 ∧ b = 4 ∧ y32 = 2
    · rcases hsp2 with ⟨rfl, rfl, hy32_eq⟩
      exact Or.inl (case3_vi_special_1_4_2 M hy31_ne hy31_z hZ hy32_eq)
    · by_contra hcontra
      rw [not_or] at hcontra
      have hnot3 : ¬ (sacgGraph M).Colorable 3 := hcontra.1
      let P₁ := negRowMatrix (2 : Fin 4)
      have hP₁ := isSignedPermMatrix_negRowMatrix (2 : Fin 4)
      let C₁ := collapseMatrix23 * (P₁ * M)
      have hC₁_eq : C₁ = Matrix.of ![![1, 0], ![-1 - y31, a - y32], ![-1 - y31, b - y32]] := by
        ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
          rcases fin2_cases j with rfl | rfl <;>
          simp [C₁, P₁, hr00, hr01, hr10, hr11, hy41, hy42] <;> ring
      have hp1_abs : 2 ≤ |-1 - y31| := by
        rcases le_or_gt 0 y31 with h | h <;>
          [rw [abs_of_nonneg h] at hy31_abs; rw [abs_of_neg h] at hy31_abs] <;>
          [rw [abs_of_neg (by omega : -1 - y31 < 0)]; rw [abs_of_pos (by omega : 0 < -1 - y31)]] <;>
          omega
      have hmod_1 : a - y32 ≡ b - y32 [ZMOD 3] := by
        change _ ≡ _ [ZMOD ((3 : ℕ) : ℤ)]; rw [← ZMod.intCast_eq_intCast_iff]
        push_cast; rw [ha1, hb1]
      have hz_ay : ((a - y32 : ℤ) : ZMod 3) = 2 := by push_cast; rw [ha1, hy32_z]; decide
      have hz_by : ((b - y32 : ℤ) : ZMod 3) = 2 := by push_cast; rw [hb1, hy32_z]; decide
      have hay_ndvd : ¬ (3 : ℤ) ∣ a - y32 := fun hd ↦ by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
        rw [hz_ay] at h0; revert h0; decide
      have hby_ndvd : ¬ (3 : ℤ) ∣ b - y32 := fun hd ↦ by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
        rw [hz_by] at h0; revert h0; decide
      have hC₁_noloop : ¬ HasLoops C₁ := by
        rw [hC₁_eq]
        exact hasLoops_one_zero_col0_eq_false (-1 - y31) (a - y32) (b - y32)
          (by omega) (fun h0 ↦ hay_ndvd (h0 ▸ dvd_zero 3))
          (fun h0 ↦ hby_ndvd (h0 ▸ dvd_zero 3)) (by omega)
      have hC₁_not3 : ¬ (sacgGraph C₁).Colorable 3 := fun hc ↦
        hnot3 ((colorable_signedPerm_mul_iff M hP₁ 3).mp
          (hc.of_hom (sacgGraph_collapse23_hom (P₁ * M) hC₁_noloop)))
      have hC₁_not3' : ¬ (sacgGraph
          (Matrix.of ![![1, 0], ![-1 - y31, a - y32], ![-1 - y31, b - y32]])).Colorable 3 := by
        rwa [← hC₁_eq]
      have halm1 := almost_mHNF_of_not_colorable3 (-1 - y31) (a - y32) (b - y32)
        (by omega) (fun h0 ↦ hay_ndvd (h0 ▸ dvd_zero 3))
        (fun h0 ↦ hby_ndvd (h0 ▸ dvd_zero 3)) hmod_1 (by omega) hC₁_not3'
      have hboth_sm1 : (|a - y32| = 1 ∨ |a - y32| = 2) ∧ (|b - y32| = 1 ∨ |b - y32| = 2) := by
        rcases halm1 with h | h | h | h | h
        · exact ⟨Or.inl h, case3_vi_one_small_implies_both_small (-1 - y31) (a - y32) (b - y32)
            hp1_abs (by omega) hmod_1 hay_ndvd hby_ndvd (Or.inl h) hC₁_not3'⟩
        · exact ⟨Or.inr h, case3_vi_one_small_implies_both_small (-1 - y31) (a - y32) (b - y32)
            hp1_abs (by omega) hmod_1 hay_ndvd hby_ndvd (Or.inr h) hC₁_not3'⟩
        · have hsw := swap_rows12_not_colorable3 (-1 - y31) (a - y32) (b - y32) hC₁_not3'
          exact ⟨case3_vi_one_small_implies_both_small (-1 - y31) (b - y32) (a - y32)
            hp1_abs (by omega) hmod_1.symm hby_ndvd hay_ndvd (Or.inl h) hsw, Or.inl h⟩
        · have hsw := swap_rows12_not_colorable3 (-1 - y31) (a - y32) (b - y32) hC₁_not3'
          exact ⟨case3_vi_one_small_implies_both_small (-1 - y31) (b - y32) (a - y32)
            hp1_abs (by omega) hmod_1.symm hby_ndvd hay_ndvd (Or.inr h) hsw, Or.inr h⟩
        · omega
      have h_pair_c1 : (a - y32 = -1 ∧ b - y32 = 2) ∨ (a - y32 = 2 ∧ b - y32 = -1) := by
        rcases zmod3_two_small_cases hz_ay hboth_sm1.1 with ha_eq | ha_eq <;>
          rcases zmod3_two_small_cases hz_by hboth_sm1.2 with hb_eq | hb_eq <;>
          first | exact False.elim (hab (by omega)) | exact Or.inl ⟨ha_eq, hb_eq⟩ |
            exact Or.inr ⟨ha_eq, hb_eq⟩
      let S₂ := swapRowMatrix (2 : Fin 4) 3
      let P₂ := negRowMatrix (2 : Fin 4) * S₂
      have hP₂ := (isSignedPermMatrix_negRowMatrix (2 : Fin 4)).mul
        (isSignedPermMatrix_swapRowMatrix (2 : Fin 4) 3)
      let C₂ := collapseMatrix23 * (P₂ * M)
      have hC₂_eq : C₂ = Matrix.of ![![1, 0], ![y31, a - b + y32], ![y31, y32]] := by
        ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
          rcases fin2_cases j with rfl | rfl <;>
          simp [C₂, P₂, S₂, Matrix.mul_assoc, swap23_4_eval, hr00, hr01, hr10, hr11,
            hy41, hy42] <;> ring
      have hmod_2 : a - b + y32 ≡ y32 [ZMOD 3] := by
        change _ ≡ _ [ZMOD ((3 : ℕ) : ℤ)]; rw [← ZMod.intCast_eq_intCast_iff]
        push_cast; rw [ha1, hb1]; ring
      have hz_aby : ((a - b + y32 : ℤ) : ZMod 3) = 2 := by
        push_cast; rw [ha1, hb1, hy32_z]; decide
      have haby_ndvd : ¬ (3 : ℤ) ∣ a - b + y32 := fun hd ↦ by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
        rw [hz_aby] at h0; revert h0; decide
      have hy32_ndvd : ¬ (3 : ℤ) ∣ y32 := fun hd ↦ by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
        rw [hy32_z] at h0; revert h0; decide
      have hC₂_noloop : ¬ HasLoops C₂ := by
        rw [hC₂_eq]
        exact hasLoops_one_zero_col0_eq_false y31 (a - b + y32) y32 hy31_ne
          (fun h0 ↦ haby_ndvd (h0 ▸ dvd_zero 3)) (fun h0 ↦ hy32_ndvd (h0 ▸ dvd_zero 3))
          (by omega)
      have hC₂_not3 : ¬ (sacgGraph C₂).Colorable 3 := fun hc ↦
        hnot3 ((colorable_signedPerm_mul_iff M hP₂ 3).mp
          (hc.of_hom (sacgGraph_collapse23_hom (P₂ * M) hC₂_noloop)))
      have hC₂_not3' :
          ¬ (sacgGraph (Matrix.of ![![1, 0], ![y31, a - b + y32], ![y31, y32]])).Colorable 3 := by
        rwa [← hC₂_eq]
      have halm2 := almost_mHNF_of_not_colorable3 y31 (a - b + y32) y32 hy31_ne
        (fun h0 ↦ haby_ndvd (h0 ▸ dvd_zero 3)) (fun h0 ↦ hy32_ndvd (h0 ▸ dvd_zero 3))
        hmod_2 (by omega) hC₂_not3'
      have h_or2 : (a - b + y32 = -1 ∨ a - b + y32 = 2) ∨ (y32 = -1 ∨ y32 = 2) := by
        rcases halm2 with h | h | h | h | h
        · exact Or.inl (zmod3_two_small_cases hz_aby (Or.inl h))
        · exact Or.inl (zmod3_two_small_cases hz_aby (Or.inr h))
        · exact Or.inr (zmod3_two_small_cases hy32_z (Or.inl h))
        · exact Or.inr (zmod3_two_small_cases hy32_z (Or.inr h))
        · omega
      have hC₂_col : (sacgGraph (Matrix.of ![![1, 0], ![y31, a - b + y32], ![y31, y32]])).Colorable
          3 := by
        refine case3_vi_c2_kill y31 (a - b + y32) y32 hy31_ne hy31_dvd ?_
        rcases h_pair_c1 with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩ <;>
          rcases h_or2 with (h1 | h1) | (h1 | h1)
        · exact absurd (⟨by omega, by omega, by omega⟩ : a = 1 ∧ b = 4 ∧ y32 = 2) hsp2
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
        · exact Or.inl ⟨by omega, by omega⟩
        · exact absurd (⟨by omega, by omega, by omega⟩ : a = 1 ∧ b = 4 ∧ y32 = 2) hsp2
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact absurd (⟨by omega, by omega, by omega⟩ : a = 1 ∧ b = -2 ∧ y32 = -1) hsp1
        · exact absurd (⟨by omega, by omega, by omega⟩ : a = 1 ∧ b = -2 ∧ y32 = -1) hsp1
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      exact hC₂_not3' hC₂_col

/-- Generalized Case 3(vi) of Theorem 1.2 (for arbitrary `a ≡ b [ZMOD 3]` without requiring
`a ≤ b`): if a $4 \times 2$ matrix with no $3$-divisible row and no $3$-divisible pair sum or
difference satisfies `collapseMatrix34 * M = ![![1, 0], ![-1, a], ![-1, b]]` with `¬ (3 : ℤ) ∣ a`
and `¬ (a = b ∧ (a = 1 ∨ a = -1))`, then its SACG is $3$-colorable or the matrix lies in
`IsTriTriangleFour`. -/
theorem thm_main_case3_vi_gen (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (hnopair : ¬ ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)
    {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hmod : a ≡ b [ZMOD 3])
    (hne_triv : ¬ (a = b ∧ (a = 1 ∨ a = -1)))
    (hZ : collapseMatrix34 * M = Matrix.of ![![1, 0], ![-1, a], ![-1, b]]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  obtain ⟨P, U, a', b', hP, hU, ha'1, hb'1, hne', hy31_z, hy32_z, hZ'⟩ :=
    case3_vi_mod3_normalize M hnodiv hnopair ha hmod hne_triv hZ
  let M' := P * M * U
  refine lift_color3_or_tri_left hP (lift_color3_or_tri_right hU ?_)
  by_cases hy31 : M' 2 0 = 0
  · exact case3_vi_y31_zero M' ha'1 hb'1 hy31 hy32_z hZ'
  · by_cases hab : a' = b'
    · subst hab
      have ha_abs : 2 ≤ |a'| := by
        have ha_ne0 : a' ≠ 0 := fun h0 ↦ by rw [h0] at ha'1; revert ha'1; decide
        have := Int.one_le_abs ha_ne0
        by_contra! hlt
        have ha1' : |a'| = 1 := by omega
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ha1' with rfl | rfl <;>
          exact hne' ⟨rfl, by omega⟩
      exact case3_vi_a_eq_b M' ha'1 ha_abs hy31 hy31_z hy32_z hZ'
    · exact case3_vi_a_ne_b M' ha'1 hb'1 hab hy31 hy31_z hy32_z hZ'

/-! ### Reduction of Exceptional Cases `(i)–(iv), (vi)` for Cases 2 and 3 -/

private theorem mHNF_exc_to_gen_vi (M₃ : Matrix (Fin 3) (Fin 2) ℤ)
    (hexc : IsExceptionalMHNF M₃)
    (hnotv : ¬ ∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
      M₃ = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]]) :
    ∃ (ε₀ : ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ) (a b : ℤ),
      (ε₀ = 1 ∨ ε₀ = -1) ∧ IsUnimodular U ∧
      ¬ (3 : ℤ) ∣ a ∧ a ≡ b [ZMOD 3] ∧ ¬ (a = b ∧ (a = 1 ∨ a = -1)) ∧
      (if ε₀ = 1 then (1 : Matrix (Fin 3) (Fin 3) ℤ) else negRowMatrix 0) * M₃ * U =
        Matrix.of ![![1, 0], ![-1, a], ![-1, b]] := by
  rw [isExceptionalMHNF_iff] at hexc
  rcases hexc with ⟨k, s, hk, hs, rfl⟩ | ⟨k, s, hk, hs, rfl⟩ | ⟨k, hk, rfl⟩ |
      ⟨k, hk, rfl⟩ | ⟨k, s, hk, hs, hveq⟩ | ⟨k, a, hk, ha, hloop, rfl⟩
  · rcases hs with rfl | rfl
    · refine ⟨1, Matrix.of ![![1, 0], ![-1, 1]], 1, 1 + 3 * k, Or.inl rfl,
        (isUnimodular_fin2_iff _).mpr (Or.inl (by norm_num)), by decide,
        by rw [Int.ModEq]; omega, by omega, ?_⟩
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp)
    · refine ⟨-1, Matrix.of ![![-1, 0], ![-1, 1]], 1, 1 + 3 * k, Or.inr rfl,
        (isUnimodular_fin2_iff _).mpr (Or.inr (by norm_num)), by decide,
        by rw [Int.ModEq]; omega, by omega, ?_⟩
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [negRowMatrix_mul_apply])
  · rcases hs with rfl | rfl
    · refine ⟨-1, Matrix.of ![![-1, 0], ![1, 1]], -1, -1 + 3 * k, Or.inr rfl,
        (isUnimodular_fin2_iff _).mpr (Or.inr (by norm_num)), by decide,
        by rw [Int.ModEq]; omega, by omega, ?_⟩
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [negRowMatrix_mul_apply])
    · refine ⟨1, Matrix.of ![![1, 0], ![1, 1]], -1, -1 + 3 * k, Or.inl rfl,
        (isUnimodular_fin2_iff _).mpr (Or.inl (by norm_num)), by decide,
        by rw [Int.ModEq]; omega, by omega, ?_⟩
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp)
  · refine ⟨-1, Matrix.of ![![-1, 0], ![-1, 1]], 2, 2 + 3 * k, Or.inr rfl,
      (isUnimodular_fin2_iff _).mpr (Or.inr (by norm_num)), by decide,
      by rw [Int.ModEq]; omega, by omega, ?_⟩
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, negRowMatrix_mul_apply,
          Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceEq]
        ring
  · refine ⟨-1, Matrix.of ![![-1, 0], ![1, 1]], -2, -2 + 3 * k, Or.inr rfl,
      (isUnimodular_fin2_iff _).mpr (Or.inr (by norm_num)), by decide,
      by rw [Int.ModEq]; omega, by omega, ?_⟩
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, negRowMatrix_mul_apply,
          Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceEq]
        ring
  · exact absurd ⟨k, s, hk, hs, hveq⟩ hnotv
  · refine ⟨1, 1, a, a + 3 * ((k : ℤ) - 1), Or.inl rfl, isUnimodular_one 2, ha,
      by rw [Int.ModEq]; omega,
      fun ⟨heq, h1⟩ ↦ hloop ⟨by omega, h1⟩, by simp⟩

/-- Unified handler for exceptional cases `(i)`, `(ii)`, `(iii)`, `(iv)`, and `(vi)` in Case 3 of
`thm_main`: transforms `(i)–(iv)` into generalized `(vi)` without touching rows `1..3` and applies
`thm_main_case3_vi_gen`. -/
theorem thm_main_case2_3_exc_i_to_iv_or_vi (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (hnopair : ¬ ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)
    (hexc : IsExceptionalMHNF (collapseMatrix34 * M) ∧
      ¬ ∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
        collapseMatrix34 * M = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  obtain ⟨ε₀, U, a, b, hε₀, hU, ha, hmod, hne_triv, hM₃⟩ :=
    mHNF_exc_to_gen_vi (collapseMatrix34 * M) hexc.1 hexc.2
  let P : Matrix (Fin 4) (Fin 4) ℤ := if ε₀ = 1 then 1 else negRowMatrix 0
  have hP : IsSignedPermMatrix P := by
    dsimp [P]; split_ifs <;>
      [exact isSignedPermMatrix_one 4; exact isSignedPermMatrix_negRowMatrix 0]
  have hcomm : collapseMatrix34 * (P * M) =
      (if ε₀ = 1 then (1 : Matrix (Fin 3) (Fin 3) ℤ) else negRowMatrix 0) *
        (collapseMatrix34 * M) := by
    dsimp [P]; rcases hε₀ with rfl | rfl
    · simp
    · simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte]
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [negRowMatrix_mul_apply]
  have hZ' : collapseMatrix34 * (P * M * U) = Matrix.of ![![1, 0], ![-1, a], ![-1, b]] := by
    rw [← Matrix.mul_assoc collapseMatrix34 (P * M) U, hcomm, hM₃]
  refine lift_color3_or_tri_left hP (lift_color3_or_tri_right hU ?_)
  exact thm_main_case3_vi_gen (P * M * U)
    (not_row_three_dvd_mul_unimodular _ hU (not_row_three_dvd_signedPerm_mul M hP hnodiv))
    (no_pair_three_dvd_mul_unimodular _ hU (no_pair_three_dvd_signedPerm_mul M hP hnopair))
    ha hmod hne_triv hZ'

/-- Case 2 counterpart of `thm_main_case2_3_exc_i_to_iv_or_vi`: transforms `(i)–(iv), (vi)` under
`collapseMatrix23` into generalized Case 3(vi) via `swapRowMatrix 1 3` and applies
`thm_main_case3_vi_gen`. -/
theorem thm_main_case2_exc_i_to_iv_or_vi (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1))
    (hnopair : ¬ ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)
    (hexc : IsExceptionalMHNF (collapseMatrix23 * M) ∧
      ¬ ∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
        collapseMatrix23 * M = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]]) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  obtain ⟨ε₀, U, a, b, hε₀, hU, ha, hmod, hne_triv, hM₃⟩ :=
    mHNF_exc_to_gen_vi (collapseMatrix23 * M) hexc.1 hexc.2
  let P₀ : Matrix (Fin 4) (Fin 4) ℤ := if ε₀ = 1 then 1 else negRowMatrix 0
  have hP₀ : IsSignedPermMatrix P₀ := by
    dsimp [P₀]; split_ifs <;>
      [exact isSignedPermMatrix_one 4; exact isSignedPermMatrix_negRowMatrix 0]
  have hcomm : collapseMatrix23 * (P₀ * M) =
      (if ε₀ = 1 then (1 : Matrix (Fin 3) (Fin 3) ℤ) else negRowMatrix 0) *
        (collapseMatrix23 * M) := by
    dsimp [P₀]; rcases hε₀ with rfl | rfl
    · simp
    · simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte]
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [negRowMatrix_mul_apply]
  have hZ2 : collapseMatrix23 * (P₀ * M * U) = Matrix.of ![![1, 0], ![-1, a], ![-1, b]] := by
    rw [← Matrix.mul_assoc collapseMatrix23 (P₀ * M) U, hcomm, hM₃]
  let S := swapRowMatrix (1 : Fin 4) 3
  have hS := isSignedPermMatrix_swapRowMatrix (1 : Fin 4) 3
  let P := S * P₀
  have hP := hS.mul hP₀
  have hZ3 : collapseMatrix34 * (P * M * U) = Matrix.of ![![1, 0], ![-1, b], ![-1, a]] := by
    have hswap : collapseMatrix34 * (S * (P₀ * M * U)) =
        swapRowMatrix 1 2 * (collapseMatrix23 * (P₀ * M * U)) := by
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [S, swapRowMatrix_mul_apply, swap13_4_eval, swap12_3_eval, add_comm]
    rw [show P * M * U = S * (P₀ * M * U) by simp [P, Matrix.mul_assoc], hswap, hZ2]
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [swapRowMatrix_mul_apply, swap12_3_eval]
  have hb : ¬ (3 : ℤ) ∣ b := fun hd ↦ ha (by
    change ((3 : ℕ) : ℤ) ∣ a; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [(ZMod.intCast_eq_intCast_iff a b 3).mpr hmod]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mpr hd)
  have hne_triv' : ¬ (b = a ∧ (b = 1 ∨ b = -1)) := fun ⟨heq, h1⟩ ↦
    hne_triv ⟨heq.symm, by rwa [heq] at h1⟩
  refine lift_color3_or_tri_left hP (lift_color3_or_tri_right hU ?_)
  exact thm_main_case3_vi_gen (P * M * U)
    (not_row_three_dvd_mul_unimodular _ hU (not_row_three_dvd_signedPerm_mul M hP hnodiv))
    (no_pair_three_dvd_mul_unimodular _ hU (no_pair_three_dvd_signedPerm_mul M hP hnopair))
    hb hmod.symm hne_triv' hZ3

end Papers.arxiv_2511_10813
