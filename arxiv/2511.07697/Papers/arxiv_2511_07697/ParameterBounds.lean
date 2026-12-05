module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.FeitHigmanOdd
public import Papers.arxiv_2511_07697.FeitHigmanEven
public import Papers.arxiv_2511_07697.SubdividedReduction
import Mathlib.NumberTheory.Real.Irrational
/-!
# Feit–Higman and Higman / Haemers–Roos Parameter Bounds

Formalization of the classical parameter restrictions for finite weak and thick generalised
polygons from Section 1.2.1 (`main.tex`, lines 139–160) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1 (`feitHigman_weak`)**: every finite weak generalised `n`-gon (`3 ≤ n`) of order
  `(s, t)` satisfies one of the six Feit–Higman cases:
  1. `s = 1 ∧ t = 1` and `(P, L)` is an ordinary `n`-gon (`IsOrdinaryPolygonSubgeometry P L n
     Set.univ`);
  2. `n = 3`, `s = t > 1`, and `(P, L)` is a projective plane;
  3. `n = 4` and `(s + t) ∣ (s * t * (1 + s * t))`;
  4. `n = 6` and `1 < s → 1 < t → IsSquare (s * t)`;
  5. `n = 8` and `1 < s → 1 < t → IsSquare (2 * s * t)`;
  6. `n = 12` and `s = 1 ∨ t = 1`.
- **Theorem 2 (`higman_haemersRoos_thick`)**: every finite thick generalised `n`-gon (`4 ≤ n`) of
  order `(s, t)` satisfies `(n = 4 ∧ s ≤ t ^ 2 ∧ t ≤ s ^ 2)`, `(n = 6 ∧ s ≤ t ^ 3 ∧ t ≤ s ^ 3)`,
  or `(n = 8 ∧ s ≤ t ^ 2 ∧ t ≤ s ^ 2)`.

## Main declarations

- `Papers.arxiv_2511_07697.feitHigman_weak`
- `Papers.arxiv_2511_07697.higman_haemersRoos_thick`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`):
  - Theorem 1 (Feit–Higman, lines 139–149): `feitHigman_weak`.
  - Theorem 2 (Higman / Haemers–Roos, lines 151–159): `higman_haemersRoos_thick`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration
open scoped Matrix


/-! ### Section 2: Theorem 1 — Feit–Higman Parameter Bounds for Weak Generalised Polygons -/

section Theorem1FeitHigman

private lemma feitHigman_thick_of_one_lt {P L : Type*} [Membership P L] {n s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s t]
    (hs : 1 < s) (ht : 1 < t) :
    (n = 3 ∧ s = t ∧ 1 < s ∧ Nonempty (Configuration.ProjectivePlane P L)) ∨
    (n = 4 ∧ (s + t) ∣ (s * t * (1 + s * t))) ∨
    (n = 6 ∧ (1 < s → 1 < t → IsSquare (s * t))) ∨
    (n = 8 ∧ (1 < s → 1 < t → IsSquare (2 * s * t))) := by
  classical
  have : Finite P := weak_finite_points (P := P) (L := L) (n := n) (s := s) (t := t)
  have : Finite L := weak_finite_lines (P := P) (L := L) (n := n) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  rcases Nat.even_or_odd n with ⟨m, hm_eq⟩ | hodd
  · have hn_eq : n = 2 * m := by omega
    subst hn_eq
    have hln3 : ∀ l : L, ∃ p₁ p₂ p₃ : P,
        p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := fun l ↦ by
      have hcard : 3 ≤ {p : P | p ∈ l}.ncard := by
        rw [HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l]; omega
      obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ :=
        Finset.two_lt_card_iff.mp (by rwa [Set.ncard_eq_toFinset_card'] at hcard)
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hp₁ hp₂ hp₃
      exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩
    have hpt3 : ∀ p : P, ∃ l₁ l₂ l₃ : L,
        p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := fun p ↦ by
      have hcard : 3 ≤ {l : L | p ∈ l}.ncard := by
        rw [HasPolygonOrder.ncard_linesThrough (s := s) (t := t) p]; omega
      obtain ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, h₁₂, h₁₃, h₂₃⟩ :=
        Finset.two_lt_card_iff.mp (by rwa [Set.ncard_eq_toFinset_card'] at hcard)
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hl₁ hl₂ hl₃
      exact ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, h₁₂, h₁₃, h₂₃⟩
    have hT : IsThickGeneralizedPolygon P L (2 * m) :=
      isThickGeneralizedPolygon_iff.mpr
        ⟨hW, hasOrdinaryPolygon_succ_iff_three_le.mpr ⟨hpt3, hln3⟩⟩
    have _ : IsGeneralizedPolygon P L (2 * m) := hT.toIsGeneralizedPolygon
    have hm2 : 2 ≤ m := hW.two_le_of_even
    by_cases hm_eq2 : m = 2
    · subst hm_eq2
      right; left
      exact ⟨rfl, dvd_of_quadrangle_order (P := P) (L := L) (s := s) (t := t)⟩
    · have hm3 : 3 ≤ m := by omega
      rcases niven_thick_even (P := P) (L := L) (m := m) (s := s) (t := t) hm3 with
        ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩
      · right; right; left; exact ⟨rfl, fun _ _ ↦ hsq⟩
      · right; right; right; exact ⟨rfl, fun _ _ ↦ hsq⟩
  · left
    exact feitHigman_odd (P := P) (L := L) hodd hs

private lemma feitHigman_one_lt_right {P L : Type*} [Membership P L] {n t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L 1 t] (ht : 1 < t) :
    (n = 4 ∧ (1 + t) ∣ (1 * t * (1 + 1 * t))) ∨
    (n = 6) ∨ (n = 8) ∨ (n = 12) := by
  have hev : Even n := even_gonality_of_order_one_lt (P := P) (L := L) ht
  obtain ⟨m, hm⟩ := hev
  have hn_eq : n = 2 * m := by omega
  subst hn_eq
  have hm2 : 2 ≤ m := hW.two_le_of_even
  by_cases hm_eq2 : m = 2
  · subst hm_eq2; left; exact ⟨rfl, ⟨t, by ring⟩⟩
  · have hm3 : 3 ≤ m := by omega
    obtain ⟨p₀⟩ := hW.nonempty_points
    obtain ⟨hG, hOrd⟩ := exists_halved_generalizedPolygon (P := P) (L := L) ht hm3 p₀
    have hW' : IsWeakGeneralizedPolygon (HalvedPoint P L p₀) (HalvedLine P L p₀) m :=
      (IsThickGeneralizedPolygon.of_isGeneralizedPolygon (P := HalvedPoint P L p₀)
        (L := HalvedLine P L p₀) (n := m)).toIsWeakGeneralizedPolygon
    rcases feitHigman_thick_of_one_lt
        (P := HalvedPoint P L p₀) (L := HalvedLine P L p₀) (n := m) (s := t) (t := t) ht ht with
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl
    · exfalso
      obtain ⟨r, hr⟩ := hsq ht ht
      have hmul : 2 * t ^ 2 = r ^ 2 := by linarith [sq r, sq t]
      have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
      have ht_pos : (0 : ℝ) < t := by positivity
      have heq : (r : ℝ) / (t : ℝ) = Real.sqrt 2 := by
        have hsq' : ((r : ℝ) / (t : ℝ)) ^ 2 = 2 := by
          rw [div_pow, div_eq_iff (pow_ne_zero 2 ht_pos.ne')]
          have hmul_r : (2 : ℝ) * (t : ℝ) ^ 2 = (r : ℝ) ^ 2 := by exact_mod_cast hmul
          linarith
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ r / t), hsq']
      exact hirr ⟨(r : ℚ) / (t : ℚ), by push_cast; exact heq⟩

/-- **Theorem 1 (Feit–Higman, `main.tex`, lines 139–149)**: every finite weak generalised `n`-gon
`(P, L)` (`3 ≤ n`) of order `(s, t)` satisfies one of the six Feit–Higman cases. -/
theorem feitHigman_weak {P L : Type*} [Membership P L] {n s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s t] :
    (s = 1 ∧ t = 1 ∧ IsOrdinaryPolygonSubgeometry P L n Set.univ) ∨
    (n = 3 ∧ s = t ∧ 1 < s ∧ Nonempty (Configuration.ProjectivePlane P L)) ∨
    (n = 4 ∧ (s + t) ∣ (s * t * (1 + s * t))) ∨
    (n = 6 ∧ (1 < s → 1 < t → IsSquare (s * t))) ∨
    (n = 8 ∧ (1 < s → 1 < t → IsSquare (2 * s * t))) ∨
    (n = 12 ∧ (s = 1 ∨ t = 1)) := by
  have hs1 : 1 ≤ s := hW.one_le_left (s := s) (t := t)
  have ht1 : 1 ≤ t := hW.one_le_right (s := s) (t := t)
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt <;> rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · left
    exact ⟨rfl, rfl, isOrdinaryPolygonSubgeometry_univ_of_order_one_one (P := P) (L := L)⟩
  · rcases feitHigman_one_lt_right (P := P) (L := L) (n := n) ht_lt with
      ⟨rfl, hdvd⟩ | rfl | rfl | rfl
    · right; right; left; exact ⟨rfl, hdvd⟩
    · right; right; right; left; exact ⟨rfl, fun h _ ↦ absurd h (by omega)⟩
    · right; right; right; right; left; exact ⟨rfl, fun h _ ↦ absurd h (by omega)⟩
    · right; right; right; right; right; exact ⟨rfl, Or.inl rfl⟩
  · let _ := hW.dual
    rcases feitHigman_one_lt_right (P := Dual L) (L := Dual P) (n := n) (t := s) hs_lt with
      ⟨rfl, hdvd⟩ | rfl | rfl | rfl
    · right; right; left
      refine ⟨rfl, ?_⟩
      simpa only [mul_comm, add_comm] using hdvd
    · right; right; right; left; exact ⟨rfl, fun _ h ↦ absurd h (by omega)⟩
    · right; right; right; right; left; exact ⟨rfl, fun _ h ↦ absurd h (by omega)⟩
    · right; right; right; right; right; exact ⟨rfl, Or.inr rfl⟩
  · rcases feitHigman_thick_of_one_lt (P := P) (L := L) (n := n) hs_lt ht_lt with
      h3 | h4 | h6 | h8
    · right; left; exact h3
    · right; right; left; exact h4
    · right; right; right; left; exact h6
    · right; right; right; right; left; exact h8

end Theorem1FeitHigman

/-! ### Section 3: Theorem 2 — Higman and Haemers–Roos Inequalities for Thick Polygons -/

section Theorem2HigmanHaemersRoos

private lemma eval_evenPolyP_neg_t_plus_one (s t : ℝ) :
    ∀ j : ℕ, 1 ≤ j →
      (evenPolyP s t j).eval (-(t + 1)) = (-1 : ℝ) ^ j * (t + 1) * t ^ (j - 1)
  | 0, h => by omega
  | 1, _ => by rw [evenPolyP_one, Polynomial.eval_X]; ring
  | 2, _ => by
    rw [evenPolyP_two, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
    ring
  | k + 3, _ => by
    have ih1 := eval_evenPolyP_neg_t_plus_one s t (k + 2) (by omega)
    have ih2 := eval_evenPolyP_neg_t_plus_one s t (k + 1) (by omega)
    rw [evenPolyP_succ_succ s t (by omega), Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C, ih1, ih2]
    simp only [show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
      show k + 1 - 1 = k by omega, pow_succ]
    ring

private lemma evenCDPoly_eval_pos_self {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    {m : ℕ} (hm : 2 ≤ m) (r : ℝ) : 0 < (evenCDPoly s t m r).eval r := by
  have hsum : (evenCDPoly s t m r).eval r =
      (∑ j ∈ Finset.range m, ((evenPolyP s t j).eval r) ^ 2 / evenKDeg s t j) +
      ((evenPolyP s t m).eval r) ^ 2 / (s ^ m * t ^ (m - 1) * (t + 1) ^ 2) := by
    rw [evenCDPoly_def, Polynomial.eval_add,
      show ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℝ,
        (∑ j ∈ s, f j).eval r = ∑ j ∈ s, (f j).eval r from fun _ _ ↦
        map_sum (Polynomial.evalRingHom r) _ _]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
    · simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
  rw [hsum]
  have h0_pos : 0 < ((evenPolyP s t 0).eval r) ^ 2 / evenKDeg s t 0 := by
    simp [evenPolyP_zero, evenKDeg_zero]
  have hsum_pos : 0 < ∑ j ∈ Finset.range m, ((evenPolyP s t j).eval r) ^ 2 / evenKDeg s t j := by
    have hle : ((evenPolyP s t 0).eval r) ^ 2 / evenKDeg s t 0 ≤
        ∑ j ∈ Finset.range m, ((evenPolyP s t j).eval r) ^ 2 / evenKDeg s t j :=
      Finset.single_le_sum
        (f := fun j ↦ ((evenPolyP s t j).eval r) ^ 2 / evenKDeg s t j)
        (fun j _ ↦ by
          by_cases hj0 : j = 0
          · subst hj0; rw [evenPolyP_zero, evenKDeg_zero]; norm_num
          · rw [evenKDeg_of_ne_zero s t hj0]
            exact div_nonneg (sq_nonneg _) (by positivity))
        (Finset.mem_range.mpr (by omega))
    linarith
  have hlast_nonneg : 0 ≤ ((evenPolyP s t m).eval r) ^ 2 / (s ^ m * t ^ (m - 1) * (t + 1) ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

private lemma hadamard_posSemidef_at_neg_t_plus_one
    {P L : Type*} [Membership P L] {m s t : ℕ}
    [hG : IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    (∑ j ∈ Finset.range (m + 1), ((-1 / (s : ℝ)) ^ 2) ^ j • pointDistMatrix P L j).PosSemidef := by
  classical
  have : Finite P :=
    HasPolygonOrder.finite_points (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  cases nonempty_fintype P
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hs := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have ht := HasPolygonOrder.two_le_right (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hs_pos : (0 : ℝ) < s := by positivity
  have ht_pos : (0 : ℝ) < t := by positivity
  let r₀ : ℝ := -((t : ℝ) + 1)
  obtain ⟨hlt, hPm, hann⟩ := aeval_evenPolyP (P := P) (L := L) (m := m) (s := s) (t := t)
  let F : Polynomial ℝ := evenCDPoly (s : ℝ) (t : ℝ) m r₀
  let M : Matrix P P ℝ := Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L) F
  have hroot0 : ((Polynomial.X - Polynomial.C ((s : ℝ) * (t + 1))) *
      (Polynomial.X + Polynomial.C ((t : ℝ) + 1)) *
      chebU (s - 1 : ℝ) (s * t : ℝ) (m - 1)).eval r₀ = 0 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    dsimp [r₀]; ring
  have hCD := evenCDPoly_christoffelDarboux hs_pos.ne' ht_pos.ne' (by positivity) hm hroot0
  have hM_dist : M = ∑ j ∈ Finset.range (m + 1), (-1 / (s : ℝ)) ^ j • pointDistMatrix P L j := by
    dsimp [M, F]
    rw [evenCDPoly_def, map_add, map_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [map_mul, aeval_C_smul, smul_mul_assoc, one_mul, hlt j hjm]
      by_cases hj0 : j = 0
      · subst hj0; simp [evenPolyP_zero, evenKDeg_zero]
      · rw [evenKDeg_of_ne_zero (s : ℝ) (t : ℝ) hj0]
        rw [eval_evenPolyP_neg_t_plus_one (s : ℝ) (t : ℝ) j (by omega)]
        congr 1
        have htp : (t : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ ht_pos.ne'
        have ht1 : (t : ℝ) + 1 ≠ 0 := by linarith
        have hneg : (-1 / (s : ℝ)) ^ j = (-1 : ℝ) ^ j * ((s : ℝ) ^ j)⁻¹ := by
          rw [neg_div, one_div, neg_eq_neg_one_mul, mul_pow, inv_pow]
        rw [hneg]
        field_simp [hs_pos.ne', ht1, htp]
    · rw [map_mul, aeval_C_smul, smul_mul_assoc, one_mul, hPm, smul_smul,
        eval_evenPolyP_neg_t_plus_one (s : ℝ) (t : ℝ) m (by omega)]
      congr 1
      have hneg : (-1 / (s : ℝ)) ^ m = (-1 : ℝ) ^ m * ((s : ℝ) ^ m)⁻¹ := by
        rw [neg_div, one_div, neg_eq_neg_one_mul, mul_pow, inv_pow]
      have htp : (t : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ ht_pos.ne'
      have ht1 : (t : ℝ) + 1 ≠ 0 := by linarith
      rw [hneg]
      field_simp [hs_pos.ne', ht1, htp]
  have hF_eval_pos : 0 < F.eval r₀ := evenCDPoly_eval_pos_self hs_pos ht_pos hm r₀
  have hM_sym : Mᵀ = M := transpose_aeval (transpose_pointCollinearityMatrix P L) F
  have hM_sq : M * M = F.eval r₀ • M := aeval_mul_of_ann hann hCD F
  have hM_psd : M.PosSemidef := posSemidef_of_symm_sq_eq_smul hM_sym hF_eval_pos hM_sq
  have hHad : M ⊙ M =
      ∑ j ∈ Finset.range (m + 1), ((-1 / (s : ℝ)) ^ 2) ^ j • pointDistMatrix P L j := by
    ext x y
    rw [Matrix.hadamard_apply, Matrix.sum_apply]
    obtain ⟨j₀, hj₀, hmem⟩ := exists_mem_leviSphere_even_of_point (P := P) (L := L) (m := m) y x
    have hed : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 * j₀ : ℕ) :=
      (leviGraph P L).edist_comm.trans (mem_leviSphere_iff.mp hmem)
    have hM_xy : M x y = (-1 / (s : ℝ)) ^ j₀ := by
      rw [hM_dist, Matrix.sum_apply, Finset.sum_eq_single j₀]
      · rw [Matrix.smul_apply, smul_eq_mul, pointDistMatrix_apply_of_edist_eq hed, mul_one]
      · intro j _ hjne
        rw [Matrix.smul_apply, smul_eq_mul, pointDistMatrix_apply_of_edist_ne fun h ↦
          hjne (by have := Nat.cast_injective (h.symm.trans hed); omega), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀)))
    have hR_xy : ∑ j ∈ Finset.range (m + 1),
        (((-1 / (s : ℝ)) ^ 2) ^ j • pointDistMatrix P L j) x y = ((-1 / (s : ℝ)) ^ 2) ^ j₀ := by
      rw [Finset.sum_eq_single j₀]
      · rw [Matrix.smul_apply, smul_eq_mul, pointDistMatrix_apply_of_edist_eq hed, mul_one]
      · intro j _ hjne
        rw [Matrix.smul_apply, smul_eq_mul, pointDistMatrix_apply_of_edist_ne fun h ↦
          hjne (by have := Nat.cast_injective (h.symm.trans hed); omega), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀)))
    rw [hM_xy, hR_xy, ← pow_mul, mul_comm 2 j₀, pow_mul, sq]
  exact hHad ▸ hM_psd.hadamard hM_psd

private lemma le_sq_of_four_or_eight
    {P L : Type*} [Membership P L] {m s t : ℕ}
    [hG : IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (hm : m = 2 ∨ m = 4) : t ≤ s ^ 2 := by
  classical
  have : Finite P :=
    HasPolygonOrder.finite_points (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  cases nonempty_fintype P
  have hm2 : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hs := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have ht := HasPolygonOrder.two_le_right (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hs_pos : (0 : ℝ) < s := by positivity
  have ht_pos : (0 : ℝ) < t := by positivity
  let pH : Polynomial ℝ :=
    (∑ j ∈ Finset.range m, Polynomial.C (((-1 / (s : ℝ)) ^ 2) ^ j) * evenPolyP (s : ℝ) (t : ℝ) j) +
      Polynomial.C (((-1 / (s : ℝ)) ^ 2) ^ m / ((t : ℝ) + 1)) * evenPolyP (s : ℝ) (t : ℝ) m
  obtain ⟨hlt, hPm, hann⟩ := aeval_evenPolyP (P := P) (L := L) (m := m) (s := s) (t := t)
  have hH_eq : (∑ j ∈ Finset.range (m + 1),
        ((-1 / (s : ℝ)) ^ 2) ^ j • pointDistMatrix P L j) =
      Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L) pH := by
    dsimp [pH]
    rw [map_add, map_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_mul, aeval_C_smul, smul_mul_assoc, one_mul, hlt j (Finset.mem_range.mp hj)]
    · rw [map_mul, aeval_C_smul, smul_mul_assoc, one_mul, hPm, smul_smul,
        div_mul_cancel₀ _ (by positivity)]
  have hH_psd := hadamard_posSemidef_at_neg_t_plus_one (P := P) (L := L) (m := m) (s := s) (t := t)
  let r₀ : ℝ := -((t : ℝ) + 1)
  let F : Polynomial ℝ := evenCDPoly (s : ℝ) (t : ℝ) m r₀
  have hroot0 : ((Polynomial.X - Polynomial.C ((s : ℝ) * (t + 1))) *
      (Polynomial.X + Polynomial.C ((t : ℝ) + 1)) *
      chebU (s - 1 : ℝ) (s * t : ℝ) (m - 1)).eval r₀ = 0 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    dsimp [r₀]; ring
  have hCD := evenCDPoly_christoffelDarboux hs_pos.ne' ht_pos.ne' (by positivity) hm2 hroot0
  have hF_eval_pos : 0 < F.eval r₀ := evenCDPoly_eval_pos_self hs_pos ht_pos hm2 r₀
  have hF_tr_pos : 0 < (Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L) F).trace := by
    rw [trace_evenCDPoly_eq_card]
    have : Nonempty P := hG.nonempty_points
    exact_mod_cast Fintype.card_pos
  have hpH_nonneg : 0 ≤ pH.eval r₀ :=
    eval_nonneg_of_hadamard_posSemidef hH_psd hH_eq (transpose_pointCollinearityMatrix P L)
      hann hCD hF_eval_pos hF_tr_pos
  rcases hm with rfl | rfl
  · have hpH_eq : pH.eval r₀ =
        ((s : ℝ) ^ 2 - 1) * ((s : ℝ) ^ 2 - (t : ℝ)) / (s : ℝ) ^ 4 := by
      have h1 := eval_evenPolyP_neg_t_plus_one (s : ℝ) (t : ℝ) 1 le_rfl
      have h2 := eval_evenPolyP_neg_t_plus_one (s : ℝ) (t : ℝ) 2 (by decide)
      change (evenPolyP (s : ℝ) (t : ℝ) 1).eval r₀ = (-1 : ℝ) ^ 1 * (t + 1) * t ^ 0 at h1
      change (evenPolyP (s : ℝ) (t : ℝ) 2).eval r₀ = (-1 : ℝ) ^ 2 * (t + 1) * t ^ 1 at h2
      dsimp [pH]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, pow_zero, pow_one,
        evenPolyP_zero, Polynomial.eval_one]
      rw [h1, h2]
      field_simp [hs_pos.ne', (by positivity : (t : ℝ) + 1 ≠ 0)]
      ring
    rw [hpH_eq] at hpH_nonneg
    have hs4_pos : (0 : ℝ) < (s : ℝ) ^ 4 := by positivity
    have hnum_nonneg : 0 ≤ ((s : ℝ) ^ 2 - 1) * ((s : ℝ) ^ 2 - (t : ℝ)) := by
      nlinarith [div_mul_cancel₀ (((s : ℝ) ^ 2 - 1) * ((s : ℝ) ^ 2 - (t : ℝ))) hs4_pos.ne']
    have hs1_pos : (0 : ℝ) < (s : ℝ) ^ 2 - 1 := by
      have hs_ge : (2 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    have hst_r : (t : ℝ) ≤ (s : ℝ) ^ 2 := by
      have := nonneg_of_mul_nonneg_right hnum_nonneg hs1_pos
      linarith
    exact_mod_cast hst_r
  · have hpH_eq : pH.eval r₀ =
        ((s : ℝ) ^ 2 - (t : ℝ)) * ((s : ℝ) ^ 2 - 1) * ((s : ℝ) ^ 4 + (t : ℝ) ^ 2) /
          (s : ℝ) ^ 8 := by
      have h1 := eval_evenPolyP_neg_t_plus_one (s : ℝ) (t : ℝ) 1 le_rfl
      have h2 := eval_evenPolyP_neg_t_plus_one (s : ℝ) (t : ℝ) 2 (by decide)
      have h3 := eval_evenPolyP_neg_t_plus_one (s : ℝ) (t : ℝ) 3 (by decide)
      have h4 := eval_evenPolyP_neg_t_plus_one (s : ℝ) (t : ℝ) 4 (by decide)
      change (evenPolyP (s : ℝ) (t : ℝ) 1).eval r₀ = (-1 : ℝ) ^ 1 * (t + 1) * t ^ 0 at h1
      change (evenPolyP (s : ℝ) (t : ℝ) 2).eval r₀ = (-1 : ℝ) ^ 2 * (t + 1) * t ^ 1 at h2
      change (evenPolyP (s : ℝ) (t : ℝ) 3).eval r₀ = (-1 : ℝ) ^ 3 * (t + 1) * t ^ 2 at h3
      change (evenPolyP (s : ℝ) (t : ℝ) 4).eval r₀ = (-1 : ℝ) ^ 4 * (t + 1) * t ^ 3 at h4
      dsimp [pH]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, pow_zero, pow_one,
        evenPolyP_zero, Polynomial.eval_one]
      rw [h1, h2, h3, h4]
      field_simp [hs_pos.ne', (by positivity : (t : ℝ) + 1 ≠ 0)]
      ring
    rw [hpH_eq] at hpH_nonneg
    have hs8_pos : (0 : ℝ) < (s : ℝ) ^ 8 := by positivity
    have hnum_nonneg : 0 ≤
        ((s : ℝ) ^ 2 - (t : ℝ)) * ((s : ℝ) ^ 2 - 1) * ((s : ℝ) ^ 4 + (t : ℝ) ^ 2) := by
      nlinarith [div_mul_cancel₀
        (((s : ℝ) ^ 2 - (t : ℝ)) * ((s : ℝ) ^ 2 - 1) * ((s : ℝ) ^ 4 + (t : ℝ) ^ 2)) hs8_pos.ne']
    have hs1_pos : (0 : ℝ) < ((s : ℝ) ^ 2 - 1) * ((s : ℝ) ^ 4 + (t : ℝ) ^ 2) := by
      have hs_ge : (2 : ℝ) ≤ s := by exact_mod_cast hs
      have hs2_sub : (0 : ℝ) < (s : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    rw [mul_assoc] at hnum_nonneg
    have hst_r : (t : ℝ) ≤ (s : ℝ) ^ 2 := by
      have := nonneg_of_mul_nonneg_left hnum_nonneg hs1_pos
      linarith
    exact_mod_cast hst_r

private lemma le_cube_of_six
    {P L : Type*} [Membership P L] {s t : ℕ}
    [hG : IsGeneralizedPolygon P L 6] [HasPolygonOrder P L s t] : t ≤ s ^ 3 := by
  classical
  have : Finite P :=
    HasPolygonOrder.finite_points (P := P) (L := L) (n := 6) (s := s) (t := t)
  cases nonempty_fintype P
  have hs := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 6) (s := s) (t := t)
  have ht := HasPolygonOrder.two_le_right (P := P) (L := L) (n := 6) (s := s) (t := t)
  have hs_pos : (0 : ℝ) < s := by positivity
  have ht_pos : (0 : ℝ) < t := by positivity
  have hst_pos : (0 : ℝ) < (s : ℝ) * t := mul_pos hs_pos ht_pos
  let pH : Polynomial ℝ :=
    (∑ j ∈ Finset.range 3, Polynomial.C (((-1 / (s : ℝ)) ^ 2) ^ j) * evenPolyP (s : ℝ) (t : ℝ) j) +
      Polynomial.C (((-1 / (s : ℝ)) ^ 2) ^ 3 / ((t : ℝ) + 1)) * evenPolyP (s : ℝ) (t : ℝ) 3
  obtain ⟨hlt, hPm, hann⟩ := aeval_evenPolyP (P := P) (L := L) (m := 3) (s := s) (t := t)
  have hH_eq : (∑ j ∈ Finset.range (3 + 1),
        ((-1 / (s : ℝ)) ^ 2) ^ j • pointDistMatrix P L j) =
      Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L) pH := by
    dsimp [pH]
    rw [map_add, map_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_mul, aeval_C_smul, smul_mul_assoc, one_mul, hlt j (Finset.mem_range.mp hj)]
    · rw [map_mul, aeval_C_smul, smul_mul_assoc, one_mul, hPm, smul_smul,
        div_mul_cancel₀ _ (by positivity)]
  have hH_psd := hadamard_posSemidef_at_neg_t_plus_one (P := P) (L := L) (m := 3) (s := s) (t := t)
  let y : ℝ := -Real.sqrt ((s : ℝ) * t)
  let r : ℝ := (s : ℝ) - 1 + y
  have hy_sq : y ^ 2 = (s : ℝ) * t := by dsimp [y]; rw [neg_sq, Real.sq_sqrt hst_pos.le]
  have hroot : (chebU (s - 1 : ℝ) (s * t : ℝ) (3 - 1)).eval r = 0 := by
    have hcos : Real.cos (((2 : ℕ) : ℝ) * Real.pi / (3 : ℕ)) = -(1 / 2 : ℝ) := by
      have hang : ((2 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = Real.pi - Real.pi / 3 := by push_cast; ring
      rw [hang, Real.cos_pi_sub, Real.cos_pi_div_three]
    have h := chebU_eval_cos_root (s - 1 : ℝ) (s * t : ℝ) hst_pos.le (m := 3) (k := 2)
      (by decide) (by decide)
    rw [hcos] at h
    have heq : (s - 1 : ℝ) + 2 * Real.sqrt ((s : ℝ) * t) * -(1 / 2 : ℝ) = r := by
      dsimp [r, y]; ring
    rwa [← heq]
  have hroot_ann : ((Polynomial.X - Polynomial.C ((s : ℝ) * (t + 1))) *
      (Polynomial.X + Polynomial.C ((t : ℝ) + 1)) *
      chebU (s - 1 : ℝ) (s * t : ℝ) (3 - 1)).eval r = 0 := by
    simp only [Polynomial.eval_mul, hroot, mul_zero]
  have hCD := evenCDPoly_christoffelDarboux hs_pos.ne' ht_pos.ne' (by positivity)
    (by decide : 2 ≤ 3) hroot_ann
  have hr_ne : (r - (s - 1 : ℝ)) ^ 2 - 4 * ((s : ℝ) * t) ≠ 0 := by
    have : r - (s - 1 : ℝ) = y := by dsimp [r]; ring
    rw [this, hy_sq]; linarith
  have hFr_eq := evenCDPoly_eval_cheb_root hs_pos ht_pos (by decide : 2 ≤ 3) hroot hr_ne
  have hFr_pos : 0 < (evenCDPoly (s : ℝ) (t : ℝ) 3 r).eval r := by
    rw [hFr_eq]
    have h1 : 0 < (s : ℝ) * (t + 1) - r := by
      have : Real.sqrt ((s : ℝ) * t) ≥ 0 := Real.sqrt_nonneg _
      have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
      have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
      dsimp [r, y]; nlinarith
    have h2 : 0 < r + t + 1 := by
      have hsq : Real.sqrt ((s : ℝ) * t) < ((s : ℝ) + t) / 2 ∨ (s : ℝ) = t := by
        rcases eq_or_ne (s : ℝ) t with heq | hne
        · exact Or.inr heq
        · left
          have hlt_sq : (s : ℝ) * t < (((s : ℝ) + t) / 2) ^ 2 := by
            nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
          nlinarith [Real.sq_sqrt hst_pos.le, Real.sqrt_nonneg ((s : ℝ) * t),
            show (0 : ℝ) ≤ (s + t : ℝ) / 2 by positivity]
      have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
      have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
      rcases hsq with hsq | heq
      · dsimp [r, y]; linarith
      · have hsqrt_s : Real.sqrt ((s : ℝ) * t) = s := by
          rw [← heq, ← sq, Real.sqrt_sq hs_pos.le]
        dsimp [r, y]; rw [hsqrt_s, ← heq]; linarith
    have h4st : 0 < 4 * ((s : ℝ) * t) - (r - (s - 1 : ℝ)) ^ 2 := by
      have : r - (s - 1 : ℝ) = y := by dsimp [r]; ring
      rw [this, hy_sq]; linarith
    exact div_pos (mul_pos (by positivity) (mul_pos h1 h2)) (mul_pos (by positivity) h4st)
  have hF_tr_pos :
      0 < (Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L) (evenCDPoly s t 3 r)).trace := by
    rw [trace_evenCDPoly_eq_card]
    have : Nonempty P := hG.nonempty_points
    exact_mod_cast Fintype.card_pos
  have hpH_nonneg : 0 ≤ pH.eval r :=
    eval_nonneg_of_hadamard_posSemidef hH_psd hH_eq (transpose_pointCollinearityMatrix P L)
      hann hCD hFr_pos hF_tr_pos
  have hpH_eq : pH.eval r =
      ((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) * ((s : ℝ) ^ 2 + y) / (s : ℝ) ^ 5 := by
    have hP2 : (evenPolyP (s : ℝ) (t : ℝ) 2).eval r = (s - 1 : ℝ) * y - s := by
      rw [evenPolyP_two, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
      have hr : r = (s - 1 : ℝ) + y := rfl
      rw [hr]
      calc ((s - 1 : ℝ) + y) ^ 2 - (s - 1 : ℝ) * ((s - 1 : ℝ) + y) - (s : ℝ) * (t + 1)
          = y ^ 2 + (s - 1 : ℝ) * y - s * t - s := by ring
        _ = (s : ℝ) * t + (s - 1 : ℝ) * y - s * t - s := by rw [hy_sq]
        _ = (s - 1 : ℝ) * y - s := by ring
    have hP3 : (evenPolyP (s : ℝ) (t : ℝ) 3).eval r = -s * (t + 1 : ℝ) * y := by
      rw [evenPolyP_succ_succ (s : ℝ) (t : ℝ) le_rfl, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_C, evenPolyP_one, Polynomial.eval_X, hP2]
      have hr : r - (s - 1 : ℝ) = y := by dsimp [r]; ring
      rw [hr]
      calc y * ((s - 1 : ℝ) * y - s) - (s * t : ℝ) * ((s : ℝ) - 1 + y)
          = (s - 1 : ℝ) * y ^ 2 - s * y - s * t * (s - 1) - s * t * y := by ring
        _ = (s - 1 : ℝ) * ((s : ℝ) * t) - s * y - s * t * (s - 1) - s * t * y := by rw [hy_sq]
        _ = -s * (t + 1 : ℝ) * y := by ring
    dsimp [pH]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, pow_zero, pow_one,
      evenPolyP_zero, evenPolyP_one, Polynomial.eval_one, Polynomial.eval_X, hP2, hP3]
    have hr : r = (s - 1 : ℝ) + y := rfl
    rw [hr]
    field_simp [hs_pos.ne', (by positivity : (t : ℝ) + 1 ≠ 0)]
    ring
  rw [hpH_eq] at hpH_nonneg
  have hs5_pos : (0 : ℝ) < (s : ℝ) ^ 5 := by positivity
  have hnum_nonneg : 0 ≤ ((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) * ((s : ℝ) ^ 2 + y) := by
    nlinarith [div_mul_cancel₀ (((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) * ((s : ℝ) ^ 2 + y)) hs5_pos.ne']
  have hfac_pos : 0 < ((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have : (0 : ℝ) < (s : ℝ) - 1 := by linarith
    positivity
  have hy_bound : Real.sqrt ((s : ℝ) * t) ≤ (s : ℝ) ^ 2 := by
    have := nonneg_of_mul_nonneg_right hnum_nonneg hfac_pos
    dsimp [y] at this; linarith
  have hsq : (s : ℝ) * t ≤ (s : ℝ) ^ 4 := by
    have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hy_bound
    rw [← sq, Real.sq_sqrt hst_pos.le] at h1
    linarith [show ((s : ℝ) ^ 2) * ((s : ℝ) ^ 2) = (s : ℝ) ^ 4 by ring]
  have ht_r : (t : ℝ) ≤ (s : ℝ) ^ 3 := by
    nlinarith [hs_pos]
  exact_mod_cast ht_r

/-- **Theorem 2 (Higman / Haemers–Roos, `main.tex`, lines 151–159)**: every finite thick
generalised `n`-gon `(P, L)` (`4 ≤ n`) of order `(s, t)` satisfies:
1. `n = 4 ∧ s ≤ t ^ 2 ∧ t ≤ s ^ 2` (Higman);
2. `n = 6 ∧ s ≤ t ^ 3 ∧ t ≤ s ^ 3` (Haemers–Roos);
3. `n = 8 ∧ s ≤ t ^ 2 ∧ t ≤ s ^ 2` (Higman). -/
theorem higman_haemersRoos_thick {P L : Type*} [Membership P L] {n s t : ℕ}
    [hT : IsThickGeneralizedPolygon P L n] [HasPolygonOrder P L s t] (hn4 : 4 ≤ n) :
    (n = 4 ∧ s ≤ t ^ 2 ∧ t ≤ s ^ 2) ∨
    (n = 6 ∧ s ≤ t ^ 3 ∧ t ≤ s ^ 3) ∨
    (n = 8 ∧ s ≤ t ^ 2 ∧ t ≤ s ^ 2) := by
  classical
  have _ : IsGeneralizedPolygon P L n := hT.toIsGeneralizedPolygon
  have : Finite P := HasPolygonOrder.finite_points (P := P) (L := L) (n := n) (s := s) (t := t)
  have : Finite L := HasPolygonOrder.finite_lines (P := P) (L := L) (n := n) (s := s) (t := t)
  cases nonempty_fintype P; cases nonempty_fintype L
  have hs := HasPolygonOrder.two_le_left (P := P) (L := L) (n := n) (s := s) (t := t)
  have ht := HasPolygonOrder.two_le_right (P := P) (L := L) (n := n) (s := s) (t := t)
  have _ := hT.toIsWeakGeneralizedPolygon
  rcases feitHigman_weak (P := P) (L := L) (n := n) (s := s) (t := t) with
    ⟨hs1, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hst⟩
  · omega
  · omega
  · left
    have hle1 : t ≤ s ^ 2 :=
      le_sq_of_four_or_eight (P := P) (L := L) (m := 2) (s := s) (t := t) (Or.inl rfl)
    have hle2 : s ≤ t ^ 2 :=
      le_sq_of_four_or_eight (P := Dual L) (L := Dual P) (m := 2) (s := t) (t := s) (Or.inl rfl)
    exact ⟨rfl, hle2, hle1⟩
  · right; left
    have hle1 : t ≤ s ^ 3 := le_cube_of_six (P := P) (L := L) (s := s) (t := t)
    have hle2 : s ≤ t ^ 3 := le_cube_of_six (P := Dual L) (L := Dual P) (s := t) (t := s)
    exact ⟨rfl, hle2, hle1⟩
  · right; right
    have hle1 : t ≤ s ^ 2 :=
      le_sq_of_four_or_eight (P := P) (L := L) (m := 4) (s := s) (t := t) (Or.inr rfl)
    have hle2 : s ≤ t ^ 2 :=
      le_sq_of_four_or_eight (P := Dual L) (L := Dual P) (m := 4) (s := t) (t := s) (Or.inr rfl)
    exact ⟨rfl, hle2, hle1⟩
  · rcases hst with rfl | rfl <;> omega

end Theorem2HigmanHaemersRoos

end Papers.arxiv_2511_07697
