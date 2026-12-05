module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Alejandro Leyva, "Chromatic
   numbers of rank-two Abelian Cayley graphs", arXiv:2511.03028v1,
   https://arxiv.org/abs/2511.03028v1, DOI: https://doi.org/10.1007/s00373-026-03080-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03028.TwoByTwo
public import Papers.arxiv_2511_03028.MHNF

import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of `3 × 2` Standardized Abelian Cayley Graphs (`arXiv:2511.03028`)

Formalizes the `3 × 2` chromatic-number classification (L-shaped, MHNF, `χ ≤ 4`, and
`3`-divisible row corollary) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.03028».lShaped_loop_iff`, `lShaped_chromaticNumber_eq_two_iff`,
  `lShaped_chromaticNumber_eq_three_of_otherwise`, `lShaped_chromaticNumber_eq_four_iff`,
  `lShaped_chromaticNumber`, `mhnf_loop_iff`, `mhnf_bipartite_iff`,
  `three_by_two_chromaticNumber_eq_four`, `three_by_two_chromaticNumber_eq_three_of_otherwise`,
  `three_by_two_chromaticNumber`, `sacgChromaticNumber_threeByTwo_le_four`,
  `three_by_two_three_div_row`

## Source correspondence

- `arXiv:2511.03028`, `main.tex`: Lemma 2.5 (`lemma-L-shaped`), Theorem 2.7 (`3by2`),
  Corollary 2.8 (`cor:3-by-2-three-div-row`).
-/

namespace Papers.arxiv_2511_03028

public section

/-! ### Private Helpers -/

private lemma colSpan_le_iff_3x2 (M : Matrix (Fin 3) (Fin 2) ℤ)
    (H : AddSubgroup (Fin 3 → ℤ)) :
    colSpan M ≤ H ↔ (fun i => M i 0) ∈ H ∧ (fun i => M i 1) ∈ H := by
  rw [colSpan_def, AddSubgroup.closure_le]
  constructor
  · intro h; exact ⟨h ⟨0, rfl⟩, h ⟨1, rfl⟩⟩
  · rintro ⟨h0, h1⟩ _ ⟨j, rfl⟩
    fin_cases j <;> [exact h0; exact h1]

private lemma abs_le_abs_of_dvd {a b : ℤ} (hb : b ≠ 0) (h : a ∣ b) : |a| ≤ |b| := by
  rcases h with ⟨k, rfl⟩
  have hk : k ≠ 0 := fun h0 => hb (by simp [h0])
  have hk1 : 1 ≤ |k| := by rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rw [abs_mul]
  nlinarith [abs_nonneg a]

private lemma dvd_of_dvd_mul_of_gcd_one {a b c : ℤ} (hg : Int.gcd a b = 1) (h : a ∣ b * c) :
    a ∣ c := by
  have hbez : (1 : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := by
    have := Int.gcd_eq_gcd_ab a b; rwa [hg, Nat.cast_one] at this
  rcases h with ⟨k, hk⟩
  refine ⟨Int.gcdA a b * c + k * Int.gcdB a b, ?_⟩
  calc c = (a * Int.gcdA a b + b * Int.gcdB a b) * c := by rw [← hbez, one_mul]
    _ = a * (Int.gcdA a b * c) + (b * c) * Int.gcdB a b := by ring
    _ = a * (Int.gcdA a b * c + k * Int.gcdB a b) := by rw [hk]; ring

private lemma gcd_three_eq_one_of_not_dvd {a : ℤ} (h : ¬ (3 : ℤ) ∣ a) : Int.gcd a 3 = 1 := by
  have hd : Int.gcd a 3 ∣ 3 := Nat.gcd_dvd_right a.natAbs 3
  have hle : Int.gcd a 3 ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hne0 : Int.gcd a 3 ≠ 0 := fun h0 => by
    rw [h0] at hd; exact absurd (zero_dvd_iff.mp hd) (by decide)
  have hne3 : Int.gcd a 3 ≠ 3 := fun h3 => by
    have hd1 : ((Int.gcd a 3 : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left a 3
    rw [h3] at hd1; exact h hd1
  have hne2 : Int.gcd a 3 ≠ 2 := fun h2 => by rw [h2] at hd; exact absurd hd (by decide)
  omega

private lemma not_dvd_of_abs_lt {d x : ℤ} (hx : x ≠ 0) (h : |x| < |d|) : ¬ d ∣ x :=
  fun hd => not_le.mpr h (abs_le_abs_of_dvd hx hd)

private lemma sacgHom_merge01 (M : Matrix (Fin 3) (Fin 2) ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    SACGHom M !![M 0 0 + ε * M 1 0, M 0 1 + ε * M 1 1; M 2 0, M 2 1] := by
  refine sacgHom_collapseRows M _ (i₁ := 0) (i₂ := 1) 0 rfl ε hε (fun j => ?_) (fun k hk j => ?_)
  · fin_cases j <;> rfl
  · fin_cases k
    · exact absurd rfl hk
    · fin_cases j <;> rfl

private lemma sacgHom_merge01_eq (M : Matrix (Fin 3) (Fin 2) ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (h00 : M 0 0 + ε * M 1 0 = A 0 0)
    (h01 : M 0 1 + ε * M 1 1 = A 0 1) (h10 : M 2 0 = A 1 0) (h11 : M 2 1 = A 1 1) :
    SACGHom M A := by
  have heq : !![M 0 0 + ε * M 1 0, M 0 1 + ε * M 1 1; M 2 0, M 2 1] = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  simpa only [heq] using sacgHom_merge01 M ε hε

private lemma sacgHom_merge12 (M : Matrix (Fin 3) (Fin 2) ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    SACGHom M !![M 0 0, M 0 1; M 1 0 + ε * M 2 0, M 1 1 + ε * M 2 1] := by
  refine sacgHom_collapseRows M _ (i₁ := 1) (i₂ := 2) 1 rfl ε hε (fun j => ?_) (fun k hk j => ?_)
  · fin_cases j <;> rfl
  · fin_cases k
    · fin_cases j <;> rfl
    · exact absurd rfl hk

private lemma sacgHom_merge12_eq (M : Matrix (Fin 3) (Fin 2) ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (h00 : M 0 0 = A 0 0) (h01 : M 0 1 = A 0 1)
    (h10 : M 1 0 + ε * M 2 0 = A 1 0) (h11 : M 1 1 + ε * M 2 1 = A 1 1) :
    SACGHom M A := by
  have heq : !![M 0 0, M 0 1; M 1 0 + ε * M 2 0, M 1 1 + ε * M 2 1] = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  simpa only [heq] using sacgHom_merge12 M ε hε

private lemma sacgHom_merge02 (M : Matrix (Fin 3) (Fin 2) ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    SACGHom M !![M 0 0 + ε * M 2 0, M 0 1 + ε * M 2 1; M 1 0, M 1 1] := by
  refine sacgHom_collapseRows M _ (i₁ := 0) (i₂ := 2) 0 rfl ε hε (fun j => ?_) (fun k hk j => ?_)
  · fin_cases j <;> rfl
  · fin_cases k
    · exact absurd rfl hk
    · fin_cases j <;> rfl

private lemma sacgHom_merge12_sub_rev (M : Matrix (Fin 3) (Fin 2) ℤ) :
    SACGHom M !![M 0 0, M 0 1; M 2 0 - M 1 0, M 2 1 - M 1 1] := by
  have h1 := sacgHom_merge12 M (-1) (Or.inr rfl)
  let N : Matrix (Fin 2) (Fin 2) ℤ :=
    !![M 0 0, M 0 1; M 1 0 + -1 * M 2 0, M 1 1 + -1 * M 2 1]
  have h2 := sacgHom_of_iso (sacgIso_negRow N 1)
  have heq : (Matrix.of fun i j => if i = (1 : Fin 2) then -N i j else N i j) =
      !![M 0 0, M 0 1; M 2 0 - M 1 0, M 2 1 - M 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N] <;> ring
  rw [heq] at h2
  exact sacgHom_trans h1 h2

private lemma sacgLoop_2x2_dvd {A : Matrix (Fin 2) (Fin 2) ℤ} (h : SACGLoop A) :
    (A.det ∣ A 1 1 ∧ A.det ∣ A 1 0) ∨ (A.det ∣ A 0 1 ∧ A.det ∣ A 0 0) := by
  rw [sacgLoop_iff_exists_coeff] at h
  rcases h with ⟨i, c, hc⟩
  fin_cases i
  · have hc0 : c 0 * A 0 0 + c 1 * A 0 1 = 1 := by simpa [Fin.sum_univ_two] using hc 0
    have hc1 : c 0 * A 1 0 + c 1 * A 1 1 = 0 := by simpa [Fin.sum_univ_two] using hc 1
    exact Or.inl
      ⟨⟨c 0, by rw [Matrix.det_fin_two]; linear_combination -A 1 1 * hc0 + A 0 1 * hc1⟩,
       ⟨-c 1, by rw [Matrix.det_fin_two]; linear_combination -A 1 0 * hc0 + A 0 0 * hc1⟩⟩
  · have hc0 : c 0 * A 0 0 + c 1 * A 0 1 = 0 := by simpa [Fin.sum_univ_two] using hc 0
    have hc1 : c 0 * A 1 0 + c 1 * A 1 1 = 1 := by simpa [Fin.sum_univ_two] using hc 1
    exact Or.inr
      ⟨⟨-c 0, by rw [Matrix.det_fin_two]; linear_combination -A 0 1 * hc1 + A 1 1 * hc0⟩,
       ⟨c 1, by rw [Matrix.det_fin_two]; linear_combination -A 0 0 * hc1 + A 1 0 * hc0⟩⟩

private lemma not_sacgLoop_2x2_of_not_dvd {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h0 : ¬ (A.det ∣ A 1 1 ∧ A.det ∣ A 1 0)) (h1 : ¬ (A.det ∣ A 0 1 ∧ A.det ∣ A 0 0)) :
    ¬ SACGLoop A := fun hl => (sacgLoop_2x2_dvd hl).elim h0 h1

private lemma not_sacgLoop_lt2 {a b c : ℤ} (ha : 2 ≤ a) (hc : 2 ≤ c) :
    ¬ SACGLoop !![a, 0; b, c] := by
  rw [twoByTwo_loop_iff rfl (by simp; omega) (by simp; omega)]
  rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> simp at h <;> omega

private lemma not_sacgLoop_lt1 {b c : ℤ} (hc : 2 ≤ c) (hnd : ¬ c ∣ b) :
    ¬ SACGLoop !![1, 0; b, c] := by
  rw [twoByTwo_loop_iff rfl (by simp) (by simp; omega)]
  rintro (h | ⟨_, hd⟩ | ⟨h, _⟩)
  · simp at h; omega
  · exact hnd (by simpa using hd)
  · simp at h

private lemma sacgChromaticNumber_lt2_le_three_of_dvd {a b c : ℤ}
    (ha : 2 ≤ a) (hc : 2 ≤ c) (h3 : (3 : ℤ) ∣ a * c) :
    SACGChromaticNumber !![a, 0; b, c] ≤ 3 :=
  sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det !![a, 0; b, c]
    (not_sacgLoop_lt2 ha hc) (by simpa [Matrix.det_fin_two] using h3)

private lemma sacgChromaticNumber_ge_four_of_not_colorable_three {M : Matrix (Fin 3) (Fin 2) ℤ}
    (hn3 : ¬ CayleyColorable (SACGGroup M) (sacgGenSet M) 3) :
    4 ≤ SACGChromaticNumber M := by
  rw [sacgChromaticNumber_def, cayleyChromaticNumber_def]
  refine le_iInf₂ fun n hn => ?_
  have hge4 : 4 ≤ n := by
    by_contra hlt
    rw [cayleyColorable_iff] at hn
    rcases hn with ⟨c, hc⟩
    exact hn3 ((cayleyColorable_iff).mpr
      ⟨fun x => ⟨(c x).val, by omega⟩, fun u v huv heq =>
        hc u v huv (Fin.ext (by simpa using congrArg Fin.val heq))⟩)
  exact_mod_cast hge4

private lemma twoByTwo_le_three_or_circulant {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) (hnl : ¬ SACGLoop M) :
    SACGChromaticNumber M ≤ 3 ∨
      (M 0 0 ≠ 0 ∧ M 1 1 ≠ 0 ∧ ¬ M 1 1 ∣ M 1 0 ∧
        ∃ q : ℤ, Int.gcd (M 0 0) (M 1 0 + q * M 1 1) = 1 ∧
          IsHeubergerCirculantParams (M 0 0 * M 1 1) (-M 1 0 - q * M 1 1) (M 0 0) ∧
          SACGChromaticNumber M =
            (heubergerCirculant (M 0 0 * M 1 1) (-M 1 0 - q * M 1 1) (M 0 0)).chromaticNumber) := by
  by_cases hb : SACGBipartite M
  · exact Or.inl (by rw [sacgChromaticNumber_eq_two_of_bipartite (by decide) hb]; norm_num)
  by_cases h3c : M 0 0 = 0 ∨ M 1 1 = 0 ∨
      1 < Nat.gcd (Int.gcd (M 0 0) (M 1 0)) (M 1 1).natAbs ∨ M 1 1 ∣ M 1 0
  · exact Or.inl (by rw [twoByTwo_chromaticNumber_eq_three_of_case3 h01 h00 h11 hnl hb h3c])
  push Not at h3c
  rcases h3c with ⟨hy11, hy22, hgle, hndvd⟩
  have hgne0 : Nat.gcd (Int.gcd (M 0 0) (M 1 0)) (M 1 1).natAbs ≠ 0 := fun h0 =>
    hy22 (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).2)
  have hg1 : Nat.gcd (Int.gcd (M 0 0) (M 1 0)) (M 1 1).natAbs = 1 := by omega
  rcases exists_coprime_shift_2x2 (by omega) hg1 with ⟨q, hq⟩
  rcases twoByTwo_chromaticNumber_eq_circulant h01 h00 h11 hnl hy11 hy22 hndvd hq with
    ⟨hpar, hchi⟩
  exact Or.inr ⟨hy11, hy22, hndvd, q, hq, hpar, hchi⟩

private lemma sacgChromaticNumber_le_circulant_of_hom {M : Matrix (Fin 3) (Fin 2) ℤ}
    {N a b : ℤ} (hpar : IsHeubergerCirculantParams N a b)
    (φ : (Fin 3 → ℤ) →+ ZMod N.natAbs)
    (hc0 : φ (fun i => M i 0) = 0) (hc1 : φ (fun i => M i 1) = 0)
    (hgen : ∀ i : Fin 3,
      φ (Pi.single i 1) = (a : ZMod N.natAbs) ∨
      φ (Pi.single i 1) = -(a : ZMod N.natAbs) ∨
      φ (Pi.single i 1) = (b : ZMod N.natAbs) ∨
      φ (Pi.single i 1) = -(b : ZMod N.natAbs)) :
    SACGChromaticNumber M ≤ (heubergerCirculant N a b).chromaticNumber := by
  have hker : ∀ v ∈ colSpan M, φ v = 0 := fun v hv =>
    ((colSpan_le_iff_3x2 M φ.ker).mpr ⟨hc0, hc1⟩) hv
  let ψ : SACGGroup M →+ ZMod N.natAbs := QuotientAddGroup.lift (colSpan M) φ hker
  have hψ_mk : ∀ v, ψ (sacgMk M v) = φ v := fun _ => by rw [sacgMk_def]; rfl
  rw [SimpleGraph.chromaticNumber_eq_biInf]
  refine le_iInf₂ fun k hk => ?_
  rcases hk with ⟨C⟩
  rw [sacgChromaticNumber_le_iff, cayleyColorable_iff]
  refine ⟨fun x => C (ψ x), fun u v huv => ?_⟩
  rw [sacgGenSet_mem_iff] at huv
  apply C.valid
  rw [heubergerCirculant_adj_iff hpar, ← map_sub]
  rcases huv with ⟨i, h | h⟩
  · rw [h, hψ_mk]; exact hgen i
  · rw [h, map_neg, hψ_mk]
    rcases hgen i with hi | hi | hi | hi
    · exact Or.inr (Or.inl (by rw [hi]))
    · exact Or.inl (by rw [hi, neg_neg])
    · exact Or.inr (Or.inr (Or.inr (by rw [hi])))
    · exact Or.inr (Or.inr (Or.inl (by rw [hi, neg_neg])))

private lemma not_div_three_le_three_of_heuberger {n a b : ℤ}
    (hpar : IsHeubergerCirculantParams n a b)
    (hn5 : n ≠ 5 ∧ n ≠ -5) (hn13 : n ≠ 13 ∧ n ≠ -13)
    (hd1 : ¬ (n ∣ a - 2 * b)) (hd2 : ¬ (n ∣ a + 2 * b))
    (hd3 : ¬ (n ∣ b - 2 * a)) (hd4 : ¬ (n ∣ b + 2 * a)) :
    (heubergerCirculant n a b).chromaticNumber ≤ 3 := by
  rw [heuberger_circulant_chromaticNumber hpar]
  split_ifs with h1 h2 h3 h4
  · norm_num
  · exfalso; rcases h2.1 with rfl | rfl <;> [exact hn5.1 rfl; exact hn5.2 rfl]
  · exfalso; rcases h3.1 with rfl | rfl <;> [exact hn13.1 rfl; exact hn13.2 rfl]
  · exfalso
    rcases h4.2.2.2 with (h | h) | (h | h)
    · exact hd1 h
    · exact hd2 h
    · exact hd3 h
    · exact hd4 h
  · exact le_rfl

private lemma zmod_eq_of_sub_eq_neg {N : ℕ} {x y : ℤ} (hN : (N : ℤ) ∣ x - y) :
    (x : ZMod N) = (y : ZMod N) := by
  have hz : ((x - y : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hN
  rw [Int.cast_sub] at hz
  exact sub_eq_zero.mp hz

private lemma zmod_eq_neg_of_add_dvd {N : ℕ} {x y : ℤ} (hN : (N : ℤ) ∣ x + y) :
    (x : ZMod N) = -(y : ZMod N) := by
  have hz : ((x + y : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hN
  rw [Int.cast_add] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-! ### Part 1: Lemma 2.5 (L-Shaped `3 × 2` Matrices) -/

/-- Loop characterization for L-shaped `3 × 2` integer Heuberger matrices. -/
theorem lShaped_loop_iff {M : Matrix (Fin 3) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h11 : M 1 1 = 0)
    (hy11 : 0 < M 0 0) (hy21 : 0 < M 1 0) (hy32 : 0 < M 2 1) :
    SACGLoop M ↔ M 2 1 = 1 := by
  rw [sacgLoop_iff_exists_coeff]
  constructor
  · rintro ⟨i, c, hc⟩
    fin_cases i
    · have hc0 : c 0 * M 0 0 = 1 := by simpa [Fin.sum_univ_two, h01] using hc 0
      have hc1 : c 0 * M 1 0 = 0 := by simpa [Fin.sum_univ_two, h11] using hc 1
      rw [(mul_eq_zero.mp hc1).resolve_right (ne_of_gt hy21), zero_mul] at hc0; omega
    · have hc0 : c 0 * M 0 0 = 0 := by simpa [Fin.sum_univ_two, h01] using hc 0
      have hc1 : c 0 * M 1 0 = 1 := by simpa [Fin.sum_univ_two, h11] using hc 1
      rw [(mul_eq_zero.mp hc0).resolve_right (ne_of_gt hy11), zero_mul] at hc1; omega
    · have hc0 : c 0 * M 0 0 = 0 := by simpa [Fin.sum_univ_two, h01] using hc 0
      have hc2 : c 0 * M 2 0 + c 1 * M 2 1 = 1 := by simpa [Fin.sum_univ_two] using hc 2
      rw [(mul_eq_zero.mp hc0).resolve_right (ne_of_gt hy11), zero_mul, zero_add] at hc2
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · intro h21
    exact ⟨2, ![0, 1], fun k => by fin_cases k <;> simp [Fin.sum_univ_two, h01, h11, h21]⟩

/-- Bipartiteness characterization for L-shaped `3 × 2` integer Heuberger matrices. -/
theorem lShaped_chromaticNumber_eq_two_iff {M : Matrix (Fin 3) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h11 : M 1 1 = 0) :
    SACGChromaticNumber M = 2 ↔ Even (M 0 0 + M 1 0 + M 2 0) ∧ Even (M 2 1) := by
  have hb_iff : SACGBipartite M ↔ Even (M 0 0 + M 1 0 + M 2 0) ∧ Even (M 2 1) := by
    rw [sacgBipartite_iff_even_colSum]
    exact ⟨fun h => ⟨by simpa [Fin.sum_univ_three, add_assoc] using h 0,
        by simpa [Fin.sum_univ_three, h01, h11] using h 1⟩,
      fun ⟨h0, h1⟩ j => by fin_cases j <;> [simpa [Fin.sum_univ_three, add_assoc] using h0;
        simpa [Fin.sum_univ_three, h01, h11] using h1]⟩
  exact ⟨fun hchi => hb_iff.mp ((sacgBipartite_iff_colorable M).mpr
      (sacgChromaticNumber_le_iff.mp (le_of_eq hchi))),
    fun hev => sacgChromaticNumber_eq_two_of_bipartite (by decide) (hb_iff.mpr hev)⟩

/-- Generic `χ = 3` case for L-shaped `3 × 2` integer Heuberger matrices. -/
theorem lShaped_chromaticNumber_eq_three_of_otherwise {M : Matrix (Fin 3) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h11 : M 1 1 = 0)
    (hy11 : 0 < M 0 0) (hy21 : 0 < M 1 0) (hy32 : 0 < M 2 1)
    (hlo : -M 2 1 ≤ 2 * M 2 0) (hhi : M 2 0 ≤ 0)
    (hne1 : M 2 1 ≠ 1)
    (hnb : ¬ (Even (M 0 0 + M 1 0 + M 2 0) ∧ Even (M 2 1)))
    (hn4 : ¬ (M 0 0 = 1 ∧ M 1 0 = 1 ∧ M 2 0 = -1 ∧ ¬ ((3 : ℤ) ∣ M 2 1))) :
    SACGChromaticNumber M = 3 := by
  have hnbip : ¬ SACGBipartite M := fun hb =>
    hnb ((lShaped_chromaticNumber_eq_two_iff h01 h11).mp
      (sacgChromaticNumber_eq_two_of_bipartite (by decide) hb))
  apply sacgChromaticNumber_eq_three_of_le_three (by decide) hnbip
  have h32_ge2 : 2 ≤ M 2 1 := by omega
  let Mp : Matrix (Fin 2) (Fin 2) ℤ := !![M 0 0 + M 1 0, 0; M 2 0, M 2 1]
  have hhom_p : SACGHom M Mp := by simpa [Mp, h01, h11] using sacgHom_merge01 M 1 (Or.inl rfl)
  -- Case A: `3 ∣ M 2 1` or `3 ∣ M 0 0 + M 1 0`.
  by_cases hd3 : (3 : ℤ) ∣ M 2 1 ∨ (3 : ℤ) ∣ M 0 0 + M 1 0
  · refine le_trans (sacgChromaticNumber_le_of_hom hhom_p)
      (sacgChromaticNumber_lt2_le_three_of_dvd (by omega) h32_ge2 ?_)
    rcases hd3 with h | h
    · exact dvd_mul_of_dvd_right h _
    · exact dvd_mul_of_dvd_left h _
  push Not at hd3
  rcases hd3 with ⟨hnd32, hndsum⟩
  -- Case B: `3 ∣ M 0 0`.
  by_cases hd00 : (3 : ℤ) ∣ M 0 0
  · have hhom' : SACGHom M !![M 0 0, 0; M 1 0 + M 2 0, M 2 1] := by
      simpa [h01, h11] using sacgHom_merge12 M 1 (Or.inl rfl)
    have h00_ge3 : 3 ≤ M 0 0 := by rcases hd00 with ⟨k, hk⟩; omega
    exact le_trans (sacgChromaticNumber_le_of_hom hhom')
      (sacgChromaticNumber_lt2_le_three_of_dvd (by omega) h32_ge2 (dvd_mul_of_dvd_left hd00 _))
  -- Case C: `3 ∣ M 1 0`.
  by_cases hd10 : (3 : ℤ) ∣ M 1 0
  · let M' : Matrix (Fin 2) (Fin 2) ℤ := !![M 0 0 + M 2 0, M 2 1; M 1 0, 0]
    have hhom' : SACGHom M M' := by simpa [M', h01, h11] using sacgHom_merge02 M 1 (Or.inl rfl)
    have hiso : SACGIso M' !![M 1 0, 0; M 0 0 + M 2 0, M 2 1] := by
      have h := sacgIso_permRows M' (Equiv.swap 0 1)
      have heq : M'.submatrix (Equiv.swap 0 1) id = !![M 1 0, 0; M 0 0 + M 2 0, M 2 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M']
      rwa [heq] at h
    have h10_ge3 : 3 ≤ M 1 0 := by rcases hd10 with ⟨k, hk⟩; omega
    exact le_trans (sacgChromaticNumber_le_of_hom (sacgHom_trans hhom' (sacgHom_of_iso hiso)))
      (sacgChromaticNumber_lt2_le_three_of_dvd (by omega) h32_ge2 (dvd_mul_of_dvd_left hd10 _))
  -- Now `3 ∤ M 0 0`, `3 ∤ M 1 0`, `3 ∤ M 0 0 + M 1 0`, so `3 ∣ M 0 0 - M 1 0`.
  have hdiff3 : (3 : ℤ) ∣ M 0 0 - M 1 0 := by
    simp only [Int.dvd_iff_emod_eq_zero] at hd00 hd10 hndsum ⊢
    have h1 : M 0 0 % 3 = 1 ∨ M 0 0 % 3 = 2 := by omega
    have h2 : M 1 0 % 3 = 1 ∨ M 1 0 % 3 = 2 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  by_cases hneq : M 0 0 ≠ M 1 0
  · let Mm : Matrix (Fin 2) (Fin 2) ℤ := !![M 0 0 - M 1 0, 0; M 2 0, M 2 1]
    have hhom_m : SACGHom M Mm := sacgHom_merge01_eq M (-1) (Or.inr rfl) Mm
      (by simp [Mm]; ring) (by simp [Mm, h01, h11]) rfl rfl
    have hdet_m : Mm.det = (M 0 0 - M 1 0) * M 2 1 := by simp [Mm, Matrix.det_fin_two]
    have hge3 : 3 ≤ |M 0 0 - M 1 0| := by
      rcases hdiff3 with ⟨k, hk⟩; rcases abs_cases (M 0 0 - M 1 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hnl_m : ¬ SACGLoop Mm := by
      apply not_sacgLoop_2x2_of_not_dvd
      · rintro ⟨hd, _⟩
        exact not_dvd_of_abs_lt (by simp [Mm]; omega) (by
          rw [hdet_m, abs_mul]; simp only [Mm, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_fin_one, Matrix.cons_val_one, abs_of_pos hy32]; nlinarith) hd
      · rintro ⟨_, hd⟩
        exact not_dvd_of_abs_lt (by simp [Mm]; omega) (by
          rw [hdet_m, abs_mul, abs_of_pos hy32]; simp only [Mm, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_fin_one]; nlinarith) hd
    exact le_trans (sacgChromaticNumber_le_of_hom hhom_m)
      (sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det Mm hnl_m
        (by rw [hdet_m]; exact dvd_mul_of_dvd_left hdiff3 _))
  -- Remaining case: `M 0 0 = M 1 0` (`y ≥ 1`). Analyze `Mp = !![2 * y, 0; M 2 0, M 2 1]`.
  push Not at hneq
  set y := M 0 0
  have hnl_p : ¬ SACGLoop Mp := not_sacgLoop_lt2 (by omega) h32_ge2
  refine le_trans (sacgChromaticNumber_le_of_hom hhom_p) ?_
  rcases twoByTwo_le_three_or_circulant (M := Mp) rfl (by simp [Mp]; omega) (by simp [Mp]; omega)
      hnl_p with hle3 | ⟨_, _, hndvd, q, hq, hpar, hchi⟩
  · exact hle3
  rw [hchi]
  set n : ℤ := Mp 0 0 * Mp 1 1
  set a : ℤ := -Mp 1 0 - q * Mp 1 1
  set b : ℤ := Mp 0 0
  have hb_eq : b = 2 * y := by simp [b, Mp, y, hneq]; ring
  have hn_eq : n = 2 * y * M 2 1 := by
    have h1 : Mp 0 0 = 2 * y := hb_eq
    have h2 : Mp 1 1 = M 2 1 := rfl
    dsimp only [n]; rw [h1, h2]
  have ha_eq : a = -M 2 0 - q * M 2 1 := rfl
  have hn_even : (2 : ℤ) ∣ n := ⟨y * M 2 1, by rw [hn_eq]; ring⟩
  have hga : Int.gcd a (2 * y) = 1 := by
    have h1 : a = -(Mp 1 0 + q * Mp 1 1) := by dsimp only [a]; ring
    rw [h1, Int.gcd_comm, Int.gcd_neg, ← hb_eq]
    exact hq
  have ha_odd : ¬ (2 : ℤ) ∣ a := by
    intro h2a
    have hd2 : (2 : ℕ) ∣ Int.gcd a (2 * y) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp h2a) (Int.ofNat_dvd_left.mp ⟨y, by ring⟩)
    rw [hga] at hd2; exact absurd hd2 (by decide)
  have hm20_neg : M 2 0 ≤ -1 := by
    by_contra h0
    have hm20z : M 2 0 = 0 := by omega
    apply hndvd; simp [Mp, hm20z]
  have hy1_of_dvd : y ∣ a → y = 1 := fun hya => by
    have hdy : y.natAbs ∣ Int.gcd a (2 * y) :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hya) (Int.natAbs_dvd_natAbs.mpr ⟨2, by ring⟩)
    rw [hga] at hdy; have := Nat.eq_one_of_dvd_one hdy; omega
  apply not_div_three_le_three_of_heuberger hpar
  · constructor <;> intro h <;> (rw [h] at hn_even; omega)
  · constructor <;> intro h <;> (rw [h] at hn_even; omega)
  · intro hd
    rcases dvd_trans hn_even hd with ⟨k, hk⟩
    exact ha_odd ⟨k + b, by linarith⟩
  · intro hd
    rcases dvd_trans hn_even hd with ⟨k, hk⟩
    exact ha_odd ⟨k - b, by linarith⟩
  · intro hd
    have hyM : y * M 2 1 ∣ y - a := by
      rcases hd with ⟨k, hk⟩; exact ⟨k, by rw [hn_eq, hb_eq] at hk; linarith⟩
    have hy1 : y = 1 := hy1_of_dvd (by
      rcases dvd_trans (dvd_mul_right y (M 2 1)) hyM with ⟨k, hk⟩; exact ⟨1 - k, by linarith⟩)
    have hM21 : M 2 1 ∣ 1 + M 2 0 := by
      have h1 : M 2 1 ∣ 1 - a := by simpa [hy1] using hyM
      rw [ha_eq] at h1; rcases h1 with ⟨k, hk⟩; exact ⟨k - q, by linarith⟩
    have hm20 : M 2 0 = -1 := by
      rcases hM21 with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne0; rcases lt_or_gt_of_ne hne0 with hlt | hgt <;> nlinarith
      rw [hk0, mul_zero] at hk; omega
    exact hn4 ⟨hy1, by omega, hm20, hnd32⟩
  · intro hd
    have hyM : y * M 2 1 ∣ y + a := by
      rcases hd with ⟨k, hk⟩; exact ⟨k, by rw [hn_eq, hb_eq] at hk; linarith⟩
    have hy1 : y = 1 := hy1_of_dvd (by
      rcases dvd_trans (dvd_mul_right y (M 2 1)) hyM with ⟨k, hk⟩; exact ⟨k - 1, by linarith⟩)
    have hM21 : M 2 1 ∣ 1 - M 2 0 := by
      have h1 : M 2 1 ∣ 1 + a := by simpa [hy1] using hyM
      rw [ha_eq] at h1; rcases h1 with ⟨k, hk⟩; exact ⟨k + q, by linarith⟩
    have hm20 : M 2 0 = -1 := by
      rcases hM21 with ⟨k, hk⟩
      have hk1 : k = 1 := by
        by_contra hne1'
        have hkpos : 1 ≤ k := by
          by_contra hle0
          have : M 2 1 * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
        have : 2 ≤ k := by omega
        nlinarith
      rw [hk1, mul_one] at hk; omega
    exact hn4 ⟨hy1, by omega, hm20, hnd32⟩

/-- Exact `χ = 4` characterization for L-shaped `3 × 2` integer Heuberger matrices. -/
theorem lShaped_chromaticNumber_eq_four_iff {M : Matrix (Fin 3) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h11 : M 1 1 = 0)
    (hy11 : 0 < M 0 0) (hy21 : 0 < M 1 0) (hy32 : 0 < M 2 1)
    (hlo : -M 2 1 ≤ 2 * M 2 0) (hhi : M 2 0 ≤ 0) :
    SACGChromaticNumber M = 4 ↔
      M 0 0 = 1 ∧ M 1 0 = 1 ∧ M 2 0 = -1 ∧ ¬ ((3 : ℤ) ∣ M 2 1) ∧ 1 < M 2 1 := by
  constructor
  · intro hchi
    have hne1 : M 2 1 ≠ 1 := fun h1 => by
      have := sacgChromaticNumber_eq_top_of_loop ((lShaped_loop_iff h01 h11 hy11 hy21 hy32).mpr h1)
      rw [this] at hchi; exact absurd hchi (by decide)
    have hnb : ¬ (Even (M 0 0 + M 1 0 + M 2 0) ∧ Even (M 2 1)) := fun hev => by
      have := (lShaped_chromaticNumber_eq_two_iff h01 h11).mpr hev
      rw [this] at hchi; exact absurd hchi (by decide)
    by_contra hnot
    have hn4 : ¬ (M 0 0 = 1 ∧ M 1 0 = 1 ∧ M 2 0 = -1 ∧ ¬ ((3 : ℤ) ∣ M 2 1)) :=
      fun ⟨h1, h2, h3, h4⟩ => hnot ⟨h1, h2, h3, h4, by omega⟩
    have h3 := lShaped_chromaticNumber_eq_three_of_otherwise h01 h11 hy11 hy21 hy32 hlo hhi
      hne1 hnb hn4
    rw [h3] at hchi; exact absurd hchi (by decide)
  · rintro ⟨h00, h10, h20, hnd3, hgt1⟩
    apply le_antisymm
    · let Mp : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; -1, M 2 1]
      have hhom : SACGHom M Mp := sacgHom_merge01_eq M 1 (Or.inl rfl) Mp
        (by simp [Mp, h00, h10]) (by simp [Mp, h01, h11]) (by simp [Mp, h20]) rfl
      exact le_trans (sacgChromaticNumber_le_of_hom hhom)
        (sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five Mp
          (not_sacgLoop_lt2 (by decide) (by omega)) (by simp [Mp, Matrix.det_fin_two]; omega))
    · exact sacgChromaticNumber_ge_four_of_not_colorable_three
        (lShaped_not_colorable_three M h00 h01 h10 h11 h20 hnd3)

/-- Complete four-case classification of loops and chromatic numbers for L-shaped `3 × 2` integer
Heuberger matrices. -/
theorem lShaped_chromaticNumber {M : Matrix (Fin 3) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h11 : M 1 1 = 0)
    (hy11 : 0 < M 0 0) (hy21 : 0 < M 1 0) (hy32 : 0 < M 2 1)
    (hlo : -M 2 1 ≤ 2 * M 2 0) (hhi : M 2 0 ≤ 0) :
    (SACGLoop M ↔ M 2 1 = 1) ∧
    (SACGChromaticNumber M = 2 ↔ Even (M 0 0 + M 1 0 + M 2 0) ∧ Even (M 2 1)) ∧
    (SACGChromaticNumber M = 4 ↔
      M 0 0 = 1 ∧ M 1 0 = 1 ∧ M 2 0 = -1 ∧ ¬ ((3 : ℤ) ∣ M 2 1) ∧ 1 < M 2 1) ∧
    (M 2 1 ≠ 1 → ¬ (Even (M 0 0 + M 1 0 + M 2 0) ∧ Even (M 2 1)) →
      ¬ (M 0 0 = 1 ∧ M 1 0 = 1 ∧ M 2 0 = -1 ∧ ¬ ((3 : ℤ) ∣ M 2 1)) →
      SACGChromaticNumber M = 3) :=
  ⟨lShaped_loop_iff h01 h11 hy11 hy21 hy32,
   lShaped_chromaticNumber_eq_two_iff h01 h11,
   lShaped_chromaticNumber_eq_four_iff h01 h11 hy11 hy21 hy32 hlo hhi,
   fun hne1 hnb hn4 =>
     lShaped_chromaticNumber_eq_three_of_otherwise h01 h11 hy11 hy21 hy32 hlo hhi hne1 hnb hn4⟩

/-! ### Part 2: Theorem 2.7 (`3by2`) — Loops, Bipartiteness, and Exceptional `χ = 4` -/

/-- A `3 × 2` MHNF matrix has loops iff its first column is `e₁` or its second column is `e₃`. -/
theorem mhnf_loop_iff {M : Matrix (Fin 3) (Fin 2) ℤ} (hM : IsMHNF M) :
    SACGLoop M ↔ (M 0 0 = 1 ∧ M 1 0 = 0 ∧ M 2 0 = 0) ∨
      (M 0 1 = 0 ∧ M 1 1 = 0 ∧ M 2 1 = 1) := by
  rw [isMHNF_iff] at hM
  rcases hM with ⟨hnz, h00, h01, _, hle, habs, hred⟩
  rw [sacgLoop_iff_exists_coeff]
  constructor
  · rintro ⟨i, c, hc⟩
    fin_cases i
    · have hc0 : c 0 * M 0 0 = 1 := by simpa [Fin.sum_univ_two, h01] using hc 0
      have hc1 : c 0 * M 1 0 + c 1 * M 1 1 = 0 := by simpa [Fin.sum_univ_two] using hc 1
      have hc2 : c 0 * M 2 0 + c 1 * M 2 1 = 0 := by simpa [Fin.sum_univ_two] using hc 2
      have h1 : c 0 = 1 ∧ M 0 0 = 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc0 with h | h <;> omega
      rw [h1.1, one_mul] at hc1 hc2
      by_cases h11 : M 1 1 = 0
      · rw [h11, mul_zero, add_zero] at hc1
        exact absurd ((hasZeroRow_iff M).mpr ⟨1, fun j => by
          fin_cases j <;> [exact hc1; exact h11]⟩) hnz
      · have hbound : -|M 1 1| ≤ 2 * M 1 0 ∧ M 1 0 ≤ 0 :=
          hred.elim (fun ⟨hz, _⟩ => absurd hz h11) id
        have hc1z : c 1 = 0 := by
          by_contra hc1ne
          have h1c : 1 ≤ |c 1| := by rcases abs_cases (c 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have h2 : |M 1 0| = |c 1| * |M 1 1| := by
            have heq : M 1 0 = -(c 1 * M 1 1) := by linarith
            rw [heq, abs_neg, abs_mul]
          have h4 : 2 * |M 1 0| ≤ |M 1 1| := by rw [abs_of_nonpos hbound.2]; omega
          nlinarith [abs_pos.mpr h11]
        rw [hc1z, zero_mul, add_zero] at hc1 hc2
        exact Or.inl ⟨h1.2, hc1, hc2⟩
    · have hc0 : c 0 * M 0 0 = 0 := by simpa [Fin.sum_univ_two, h01] using hc 0
      have hc1 : c 0 * M 1 0 + c 1 * M 1 1 = 1 := by simpa [Fin.sum_univ_two] using hc 1
      have hc2 : c 0 * M 2 0 + c 1 * M 2 1 = 0 := by simpa [Fin.sum_univ_two] using hc 2
      rw [(mul_eq_zero.mp hc0).resolve_right (ne_of_gt h00), zero_mul, zero_add] at hc1 hc2
      have h21z : M 2 1 = 0 := (mul_eq_zero.mp hc2).resolve_left (fun hz => by
        rw [hz, zero_mul] at hc1; omega)
      have h11abs : |M 1 1| = 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc1 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      rw [h21z, abs_zero, h11abs] at habs; omega
    · have hc0 : c 0 * M 0 0 = 0 := by simpa [Fin.sum_univ_two, h01] using hc 0
      have hc1 : c 0 * M 1 0 + c 1 * M 1 1 = 0 := by simpa [Fin.sum_univ_two] using hc 1
      have hc2 : c 0 * M 2 0 + c 1 * M 2 1 = 1 := by simpa [Fin.sum_univ_two] using hc 2
      rw [(mul_eq_zero.mp hc0).resolve_right (ne_of_gt h00), zero_mul, zero_add] at hc1 hc2
      have h11z : M 1 1 = 0 := (mul_eq_zero.mp hc1).resolve_left (fun hz => by
        rw [hz, zero_mul] at hc2; omega)
      have h21 : M 2 1 = 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      exact Or.inr ⟨h01, h11z, h21⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨0, ![1, 0], fun k => by fin_cases k <;> simp [Fin.sum_univ_two, h1, h2, h3]⟩
    · exact ⟨2, ![0, 1], fun k => by fin_cases k <;> simp [Fin.sum_univ_two, h1, h2, h3]⟩

/-- A `3 × 2` MHNF matrix is bipartite iff both column sums are even. -/
theorem mhnf_bipartite_iff {M : Matrix (Fin 3) (Fin 2) ℤ} (hM : IsMHNF M) :
    SACGBipartite M ↔ Even (M 0 0 + M 1 0 + M 2 0) ∧ Even (M 1 1 + M 2 1) := by
  have h01 : M 0 1 = 0 := ((isMHNF_iff M).mp hM).2.2.1
  rw [sacgBipartite_iff_even_colSum]
  exact ⟨fun h => ⟨by simpa [Fin.sum_univ_three, add_assoc] using h 0,
      by simpa [Fin.sum_univ_three, h01] using h 1⟩,
    fun ⟨h0, h1⟩ j => by fin_cases j <;> [simpa [Fin.sum_univ_three, add_assoc] using h0;
      simpa [Fin.sum_univ_three, h01] using h1]⟩

/-- Upper bound `χ ≤ 4` for the exceptional family `[[1, 0], [0, -1], [3b, 2]]` with `b ≠ 0`. -/
private lemma exceptional_case5_le_four {M : Matrix (Fin 3) (Fin 2) ℤ} {b : ℤ} (hb : b ≠ 0)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (h11 : M 1 1 = -1)
    (h20 : M 2 0 = 3 * b) (h21 : M 2 1 = 2) :
    SACGChromaticNumber M ≤ 4 := by
  set n : ℤ := 3 * |b| + 1
  have habs_ge1 : 1 ≤ |b| := by rcases abs_cases b with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hn_ge4 : 4 ≤ n := by omega
  have hn_nat : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (by omega)
  have hpar : IsHeubergerCirculantParams n 1 2 := by
    rw [isHeubergerCirculantParams_iff]
    refine ⟨by simp, by omega, ?_, ?_⟩
    · intro h; have := Int.le_of_dvd zero_lt_one h; omega
    · intro h; have := Int.le_of_dvd (by decide) h; omega
  let φ : (Fin 3 → ℤ) →+ ZMod n.natAbs :=
    { toFun := fun v => ((-3 * b * v 0 + 2 * v 1 + v 2 : ℤ) : ZMod n.natAbs)
      map_zero' := by simp
      map_add' := fun u v => by simp only [Pi.add_apply]; push_cast; ring }
  have hle : SACGChromaticNumber M ≤ (heubergerCirculant n 1 2).chromaticNumber := by
    apply sacgChromaticNumber_le_circulant_of_hom hpar φ
    · change ((-3 * b * M 0 0 + 2 * M 1 0 + M 2 0 : ℤ) : ZMod n.natAbs) = 0
      rw [h00, h10, h20]; ring_nf; simp
    · change ((-3 * b * M 0 1 + 2 * M 1 1 + M 2 1 : ℤ) : ZMod n.natAbs) = 0
      rw [h01, h11, h21]; ring_nf; simp
    · intro i
      fin_cases i
      · by_cases hbp : 0 ≤ b
        · left
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.isValue]
          change ((-3 * b * 1 + 2 * 0 + 0 : ℤ) : ZMod n.natAbs) = ((1 : ℤ) : ZMod n.natAbs)
          exact zmod_eq_of_sub_eq_neg (by
            rw [hn_nat]; exact ⟨-1, by dsimp only [n]; rw [abs_of_nonneg hbp]; ring⟩)
        · right; left
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.isValue]
          change ((-3 * b * 1 + 2 * 0 + 0 : ℤ) : ZMod n.natAbs) = -((1 : ℤ) : ZMod n.natAbs)
          exact zmod_eq_neg_of_add_dvd (by
            rw [hn_nat]; exact ⟨1, by dsimp only [n]; rw [abs_of_neg (not_le.mp hbp)]; ring⟩)
      · right; right; left
        change ((-3 * b * 0 + 2 * 1 + 0 : ℤ) : ZMod n.natAbs) = _; norm_num
      · left
        change ((-3 * b * 0 + 2 * 0 + 1 : ℤ) : ZMod n.natAbs) = _; norm_num
  exact le_trans hle (heubergerCirculant_chromaticNumber_le_four_of_ne_five hpar (by omega))

/-- Every loopless `3 × 2` MHNF matrix in one of the six exceptional families has chromatic
number `4`. -/
theorem three_by_two_chromaticNumber_eq_four {M : Matrix (Fin 3) (Fin 2) ℤ}
    (hM : IsMHNF M) (hnl : ¬ SACGLoop M) (hex : IsExceptional3x2 M) :
    SACGChromaticNumber M = 4 := by
  apply le_antisymm _ (sacgChromaticNumber_ge_four_of_not_colorable_three
    (exceptional3x2_not_colorable_three M hex))
  rw [isExceptional3x2_iff] at hex
  rcases hex with
      ⟨k, hk, h00, h01, h10, h11, h20, h21⟩ |
      ⟨k, hk, h00, h01, h10, h11, h20, h21⟩ |
      ⟨k, hk, h00, h01, h10, h11, h20, h21⟩ |
      ⟨k, hk, h00, h01, h10, h11, h20, h21⟩ |
      ⟨b, h00, h01, h10, h11, h20, h21⟩ |
      ⟨a, k, hna, hk, h00, h01, h10, h11, h20, h21⟩
  · -- Case 1: `[[1, 0], [0, 1], [±3k, 1 + 3k]]`
    by_cases hk2 : 2 ≤ k
    · let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; M 2 0, 2 + 3 * k]
      have hhom : SACGHom M A := sacgHom_merge12_eq M 1 (Or.inl rfl) A
        (by simp [A, h00]) (by simp [A, h01]) (by simp [A, h10]) (by simp [A, h11, h21]; ring)
      have hnd : ¬ (2 + 3 * k ∣ M 2 0) := by
        rintro ⟨q, hq⟩
        rcases h20 with h20 | h20 <;> rw [h20] at hq
        · have hq1 : q = 1 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          nlinarith
        · have hq1 : q = -1 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          nlinarith
      exact le_trans (sacgChromaticNumber_le_of_hom hhom)
        (sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five A
          (not_sacgLoop_lt1 (by omega) hnd) (by simp [A, Matrix.det_fin_two]; omega))
    · have hk1 : k = 1 := by omega
      subst hk1
      rcases h20 with h20 | h20
      · let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 3, 4]
        have hhom : SACGHom M A := sacgHom_merge01_eq M (-1) (Or.inr rfl) A
          (by simp [A, h00, h10]) (by simp [A, h01, h11]) (by simp [A, h20]) (by simp [A, h21])
        have hdet : A.det = 7 := by simp [A, Matrix.det_fin_two]
        exact le_trans (sacgChromaticNumber_le_of_hom hhom)
          (sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five A
            (not_sacgLoop_2x2_of_not_dvd (by rw [hdet]; simp [A]) (by rw [hdet]; simp [A]))
            (by rw [hdet]; decide))
      · let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; -3, 4]
        have hhom : SACGHom M A := sacgHom_merge01_eq M 1 (Or.inl rfl) A
          (by simp [A, h00, h10]) (by simp [A, h01, h11]) (by simp [A, h20]) (by simp [A, h21])
        have hdet : A.det = 7 := by simp [A, Matrix.det_fin_two]
        exact le_trans (sacgChromaticNumber_le_of_hom hhom)
          (sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five A
            (not_sacgLoop_2x2_of_not_dvd (by rw [hdet]; simp [A]) (by rw [hdet]; simp [A]))
            (by rw [hdet]; decide))
  · -- Case 2: `[[1, 0], [0, -1], [±3k, -1 + 3k]]`
    by_cases hk2 : 2 ≤ k
    · let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; M 2 0, 3 * k - 2]
      have hhom : SACGHom M A := sacgHom_merge12_eq M 1 (Or.inl rfl) A
        (by simp [A, h00]) (by simp [A, h01]) (by simp [A, h10]) (by simp [A, h11, h21]; ring)
      have hnd : ¬ (3 * k - 2 ∣ M 2 0) := by
        rintro ⟨q, hq⟩
        rcases h20 with h20 | h20 <;> rw [h20] at hq
        · have hq1 : q = 1 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          nlinarith
        · have hq1 : q = -1 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          nlinarith
      exact le_trans (sacgChromaticNumber_le_of_hom hhom)
        (sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five A
          (not_sacgLoop_lt1 (by omega) hnd) (by simp [A, Matrix.det_fin_two]; omega))
    · have hk1 : k = 1 := by omega
      subst hk1
      rcases h20 with h20 | h20
      · exact exceptional_case5_le_four (b := 1) (by decide) h00 h01 h10 h11
          (by simpa using h20) (by omega)
      · exact exceptional_case5_le_four (b := -1) (by decide) h00 h01 h10 h11
          (by omega) (by omega)
  · -- Case 3: `[[1, 0], [-1, 2], [-1 - 3k, 2 + 3k]]`
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -2 - 3 * k, 4 + 3 * k]
    have hhom : SACGHom M A := sacgHom_merge12_eq M 1 (Or.inl rfl) A
      (by simp [A, h00]) (by simp [A, h01]) (by simp [A, h10, h20]; ring)
      (by simp [A, h11, h21]; ring)
    have hnd : ¬ (4 + 3 * k ∣ -2 - 3 * k) := by
      rintro ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      rw [hq0, mul_zero] at hq; omega
    exact le_trans (sacgChromaticNumber_le_of_hom hhom)
      (sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five A
        (not_sacgLoop_lt1 (by omega) hnd) (by simp [A, Matrix.det_fin_two]; omega))
  · -- Case 4: `[[1, 0], [-1, -2], [-1 + 3k, -2 + 3k]]`
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![0, -2; -1 + 3 * k, -2 + 3 * k]
    have hhom : SACGHom M A := sacgHom_merge01_eq M 1 (Or.inl rfl) A
      (by simp [A, h00, h10]) (by simp [A, h01, h11]) (by simp [A, h20]) (by simp [A, h21])
    have hdet : A.det = 2 * (3 * k - 1) := by simp [A, Matrix.det_fin_two]; ring
    have hnlA : ¬ SACGLoop A := by
      apply not_sacgLoop_2x2_of_not_dvd
      · rintro ⟨_, hd⟩
        exact not_dvd_of_abs_lt (by simp [A]; omega) (by
          rw [hdet, show A 1 0 = -1 + 3 * k from rfl,
            abs_of_pos (by omega), abs_of_pos (by omega)]; omega) hd
      · rintro ⟨hd, _⟩
        exact not_dvd_of_abs_lt (by simp [A]) (by
          rw [hdet, show A 0 1 = -2 from rfl, abs_neg, abs_of_pos (by decide : (0 : ℤ) < 2),
            abs_of_pos (by omega)]; omega) hd
    exact le_trans (sacgChromaticNumber_le_of_hom hhom)
      (sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five A hnlA (by rw [hdet]; omega))
  · -- Case 5: `[[1, 0], [0, -1], [3b, 2]]`
    have hb : b ≠ 0 := fun hb0 =>
      hnl ((mhnf_loop_iff hM).mpr (Or.inl ⟨h00, h10, by simp [h20, hb0]⟩))
    exact exceptional_case5_le_four hb h00 h01 h10 h11 h20 h21
  · -- Case 6: `[[1, 0], [-1, a], [-1, a + 3*(k - 1)]]`
    have hM' := (isMHNF_iff M).mp hM
    have ha_ne0 : a ≠ 0 := fun h0 => hna (by rw [h0]; exact dvd_zero 3)
    have ha_abs : 2 ≤ |a| := by
      rcases hM'.2.2.2.2.2.2 with ⟨hz, _⟩ | ⟨hlo, _⟩
      · rw [h11] at hz; exact absurd hz ha_ne0
      · rw [h10, h11] at hlo; omega
    by_cases hk1 : k = 1
    · subst hk1
      let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -2, 2 * a]
      have hhom : SACGHom M A := sacgHom_merge12_eq M 1 (Or.inl rfl) A
        (by simp [A, h00]) (by simp [A, h01]) (by simp [A, h10, h20])
        (by simp [A, h11, h21]; ring)
      have hdet : A.det = 2 * a := by simp [A, Matrix.det_fin_two]
      have hnlA : ¬ SACGLoop A := by
        apply not_sacgLoop_2x2_of_not_dvd
        · rintro ⟨_, hd⟩
          exact not_dvd_of_abs_lt (by simp [A]) (by rw [hdet, abs_mul]; simp [A]; omega) hd
        · rintro ⟨_, hd⟩
          exact not_dvd_of_abs_lt (by simp [A]) (by rw [hdet, abs_mul]; simp [A]; omega) hd
      exact le_trans (sacgChromaticNumber_le_of_hom hhom)
        (sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five A hnlA (by rw [hdet]; omega))
    · have hk2 : 2 ≤ k := by omega
      have habs2 : |a| ≤ |a + 3 * (k - 1)| := by
        have h := hM'.2.2.2.2.2.1; rwa [h11, h21] at h
      have h21_pos : 0 < a + 3 * (k - 1) := by
        rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases (a + 3 * (k - 1)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
      have hD_ge3 : 3 ≤ a + 6 * (k - 1) := by
        rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hD_ne5 : a + 6 * (k - 1) ≠ 5 := by
        rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, -a; -1, a + 3 * (k - 1)]
      have hhom : SACGHom M A := sacgHom_merge01_eq M (-1) (Or.inr rfl) A
        (by simp [A, h00, h10]) (by simp [A, h01, h11]) (by simp [A, h20]) (by simp [A, h21])
      have hdet : A.det = a + 6 * (k - 1) := by simp [A, Matrix.det_fin_two]; ring
      have hnlA : ¬ SACGLoop A := by
        apply not_sacgLoop_2x2_of_not_dvd
        · rintro ⟨_, hd⟩
          exact not_dvd_of_abs_lt (by simp [A]) (by
            rw [hdet, show A 1 0 = -1 from rfl, abs_neg, abs_one,
              abs_of_pos (by omega)]; omega) hd
        · rintro ⟨_, hd⟩
          exact not_dvd_of_abs_lt (by simp [A]) (by
            rw [hdet, show A 0 0 = 2 from rfl, abs_of_pos (by decide : (0 : ℤ) < 2),
              abs_of_pos (by omega)]; omega) hd
      exact le_trans (sacgChromaticNumber_le_of_hom hhom)
        (sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five A hnlA (by rw [hdet]; omega))

/-! ### Part 3: Helper Lemmas for Theorem 2.7(4) (`χ = 3`) -/

/-- Handles `M₁ = !![1, 0; u, -g; u, 2 * g]` with `u ≥ 2` and `g ≥ 2`. -/
private lemma mhnf_subcase_neg_g_two_g {u g : ℤ} (hu : 2 ≤ u) (hg : 2 ≤ g) :
    SACGChromaticNumber !![1, 0; u, -g; u, 2 * g] ≤ 3 := by
  let M₁ : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; u, -g; u, 2 * g]
  let Np : Matrix (Fin 2) (Fin 2) ℤ := !![u + 1, -g; u, 2 * g]
  have hhom : SACGHom M₁ Np := sacgHom_merge01_eq M₁ 1 (Or.inl rfl) Np
    (by simp [M₁, Np]; ring) (by simp [M₁, Np]) rfl rfl
  set d : ℤ := (Int.gcd (u + 1) (-g) : ℤ)
  have hd_pos : 0 < d := by
    have hne : Int.gcd (u + 1) (-g) ≠ 0 := fun h0 => by
      have := (Int.gcd_eq_zero_iff.mp h0).1; omega
    omega
  rcases Int.gcd_dvd_left (a := u + 1) (b := -g) with ⟨p1, hp1⟩
  change u + 1 = d * p1 at hp1
  rcases dvd_neg.mp (Int.gcd_dvd_right (a := u + 1) (b := -g)) with ⟨p2, hp2⟩
  change g = d * p2 at hp2
  set s1 : ℤ := Int.gcdA (u + 1) (-g)
  set s2 : ℤ := Int.gcdB (u + 1) (-g)
  have hbez : d = (u + 1) * s1 + (-g) * s2 := Int.gcd_eq_gcd_ab (u + 1) (-g)
  have hdet1 : p1 * s1 - p2 * s2 = 1 := mul_left_cancel₀ (ne_of_gt hd_pos) (by
    calc d * (p1 * s1 - p2 * s2) = (d * p1) * s1 + -(d * p2) * s2 := by ring
      _ = (u + 1) * s1 + (-g) * s2 := by rw [← hp1, ← hp2]
      _ = d * 1 := by rw [← hbez, mul_one])
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![s1, p2; s2, p1]
  have hU : IsUnimodular U := (isUnimodular_iff U).mpr
    (Or.inl (by simp [U, Matrix.det_fin_two]; linarith))
  let Np' : Matrix (Fin 2) (Fin 2) ℤ := Np * U
  have hiso : SACGIso Np Np' := sacgIso_mul_unimodular Np hU
  have h00' : Np' 0 0 = d := by simp [Np', Np, U]; linarith
  have h01' : Np' 0 1 = 0 := by
    rw [show Np' 0 1 = (u + 1) * p2 + -g * p1 by simp [Np', Np, U], hp1, hp2]; ring
  have h10' : Np' 1 0 = (3 * u + 2) * s1 - 2 * d := by simp [Np', Np, U]; linarith
  have h11' : Np' 1 1 = (3 * u + 2) * p2 := by
    have hdp : g * p1 = (u + 1) * p2 := by rw [hp1, hp2]; ring
    simp [Np', Np, U]; linarith
  have hp2_pos : 1 ≤ p2 := by nlinarith
  have h11_ge8 : 8 ≤ Np' 1 1 := by rw [h11']; nlinarith
  have hnl' : ¬ SACGLoop Np' := by
    rw [twoByTwo_loop_iff h01' (by omega) (by omega)]
    rintro (h1 | ⟨hd1, hdvd⟩ | ⟨h0, _⟩)
    · omega
    · have hd_eq1 : d = 1 := by omega
      have h3u : 3 * u + 2 ∣ Np' 1 0 := dvd_trans (by rw [h11']; exact dvd_mul_right _ _) hdvd
      rw [h10', hd_eq1] at h3u
      rcases h3u with ⟨k, hk⟩
      have h2 : 3 * u + 2 ∣ (2 : ℤ) := ⟨s1 - k, by linarith⟩
      have := Int.le_of_dvd (by decide) h2; omega
    · omega
  refine le_trans (sacgChromaticNumber_le_of_hom (sacgHom_trans hhom (sacgHom_of_iso hiso))) ?_
  rcases twoByTwo_le_three_or_circulant h01' (by omega) (by omega) hnl' with
    hle3 | ⟨_, _, _, q', hq', hpar, hchi⟩
  · exact hle3
  rw [hchi]
  set n : ℤ := Np' 0 0 * Np' 1 1
  set a'' : ℤ := -Np' 1 0 - q' * Np' 1 1
  set b'' : ℤ := Np' 0 0
  set mq : ℤ := s1 + q' * p2
  have hb_eq : b'' = d := h00'
  have hn_eq : n = (3 * u + 2) * g := by
    calc n = b'' * Np' 1 1 := rfl
      _ = d * ((3 * u + 2) * p2) := by rw [hb_eq, h11']
      _ = (3 * u + 2) * (d * p2) := by ring
      _ = (3 * u + 2) * g := by rw [← hp2]
  have ha_eq : a'' = 2 * d - (3 * u + 2) * mq := by
    dsimp only [a'', mq]; rw [h10', h11']; ring
  have hgcd_3u_d : Int.gcd (3 * u + 2) d = 1 := by
    have hbez' : (1 : ℤ) = 3 * (u + 1) - (3 * u + 2) := by ring
    have hd_dvd : ((Int.gcd (3 * u + 2) d : ℕ) : ℤ) ∣ 1 := by
      rw [hbez']
      exact dvd_sub
        (dvd_mul_of_dvd_right (dvd_trans (Int.gcd_dvd_right _ _) ⟨p1, hp1⟩) 3)
        (Int.gcd_dvd_left _ _)
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp (by simpa using hd_dvd))
  have h3u_dvd_n : 3 * u + 2 ∣ n := ⟨g, hn_eq⟩
  apply not_div_three_le_three_of_heuberger hpar
  · constructor <;> intro h <;> (rw [hn_eq] at h; nlinarith)
  · constructor <;> intro h <;> (rw [hn_eq] at h; nlinarith)
  · intro hd
    have hsub : a'' - 2 * b'' = -(3 * u + 2) * mq := by rw [ha_eq, hb_eq]; ring
    rw [hsub, hn_eq] at hd
    have hg_mq : g ∣ mq := by
      rcases hd with ⟨k, hk⟩
      exact ⟨-k, mul_left_cancel₀ (by omega : (3 * u + 2 : ℤ) ≠ 0) (by linarith)⟩
    have hd_a : d ∣ a'' := by
      rw [ha_eq]
      exact dvd_sub (dvd_mul_left d 2) (dvd_mul_of_dvd_right (dvd_trans ⟨p2, hp2⟩ hg_mq) _)
    have hga : Int.gcd a'' d = 1 := by
      have h1 : a'' = -(Np' 1 0 + q' * Np' 1 1) := by dsimp only [a'']; ring
      rw [h1, Int.gcd_comm, Int.gcd_neg, ← hb_eq]; exact hq'
    have hd1 : d = 1 := by
      have hdd : d.natAbs ∣ Int.gcd a'' d :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd_a) (dvd_refl _)
      rw [hga] at hdd; have := Nat.eq_one_of_dvd_one hdd; omega
    have hp2g : p2 = g := by rw [hd1, one_mul] at hp2; exact hp2.symm
    have hg_s1 : g ∣ s1 := by
      rcases (by simpa [mq, hp2g] using hg_mq : g ∣ s1 + q' * g) with ⟨k, hk⟩
      exact ⟨k - q', by linarith⟩
    rcases hg_s1 with ⟨k, hk⟩
    have h1eq : (1 : ℤ) = (u + 1) * (g * k) + -g * s2 := by
      calc (1 : ℤ) = d := hd1.symm
        _ = (u + 1) * s1 + -g * s2 := hbez
        _ = (u + 1) * (g * k) + -g * s2 := by rw [hk]
    have hg1 : g ∣ (1 : ℤ) := ⟨(u + 1) * k - s2, by linarith⟩
    have := Int.le_of_dvd zero_lt_one hg1; omega
  · intro hd
    rcases dvd_trans h3u_dvd_n hd with ⟨k, hk⟩
    rw [ha_eq, hb_eq] at hk
    have h4 : 3 * u + 2 ∣ (4 : ℤ) :=
      dvd_of_dvd_mul_of_gcd_one hgcd_3u_d ⟨k + mq, by linarith⟩
    have := Int.le_of_dvd (by decide) h4; omega
  · intro hd
    rcases dvd_trans h3u_dvd_n hd with ⟨k, hk⟩
    rw [ha_eq, hb_eq] at hk
    have h3 : 3 * u + 2 ∣ (3 : ℤ) :=
      dvd_of_dvd_mul_of_gcd_one hgcd_3u_d ⟨2 * mq - k, by linarith⟩
    have := Int.le_of_dvd (by decide) h3; omega
  · intro hd
    rcases dvd_trans h3u_dvd_n hd with ⟨k, hk⟩
    rw [ha_eq, hb_eq] at hk
    have h5 : 3 * u + 2 ∣ (5 : ℤ) :=
      dvd_of_dvd_mul_of_gcd_one hgcd_3u_d ⟨k + 2 * mq, by linarith⟩
    have := Int.le_of_dvd (by decide) h5; omega

/-- Handles `M₁ = !![1, 0; u, a; u, a + 3 * t]` with `u ≥ 2`, `t ≥ 1`, `a ≠ 0`, `3 ∤ a`,
`|a| ≤ a + 3 * t`, and `¬ (a = -1 ∧ t = 1)`. -/
private lemma mhnf_subcase_u_ge_two {u a t : ℤ}
    (hu : 2 ≤ u) (ht : 1 ≤ t) (ha : a ≠ 0) (hna : ¬ (3 : ℤ) ∣ a) (habs : |a| ≤ a + 3 * t)
    (hnot_ex5 : ¬ (a = -1 ∧ t = 1)) :
    SACGChromaticNumber !![1, 0; u, a; u, a + 3 * t] ≤ 3 := by
  let M₁ : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; u, a; u, a + 3 * t]
  change SACGChromaticNumber M₁ ≤ 3
  set g : ℤ := (Int.gcd a (a + 3 * t) : ℤ)
  have hg_pos : 0 < g := by
    have hne : Int.gcd a (a + 3 * t) ≠ 0 := fun h0 => ha (Int.gcd_eq_zero_iff.mp h0).1
    omega
  have hg_nd3 : ¬ (3 : ℤ) ∣ g := fun h3g => hna (dvd_trans h3g (Int.gcd_dvd_left a _))
  rcases Int.gcd_dvd_left (a := a) (b := a + 3 * t) with ⟨a', ha'⟩
  change a = g * a' at ha'
  rcases Int.gcd_dvd_right (a := a) (b := a + 3 * t) with ⟨b', hb'⟩
  change a + 3 * t = g * b' at hb'
  have hg_dvd_3t : g ∣ 3 * t := ⟨b' - a', by linarith⟩
  rcases dvd_of_dvd_mul_of_gcd_one (gcd_three_eq_one_of_not_dvd hg_nd3) hg_dvd_3t with ⟨t', ht'⟩
  have hb'_eq : b' = a' + 3 * t' :=
    mul_left_cancel₀ (ne_of_gt hg_pos) (by calc g * b' = a + 3 * t := hb'.symm
      _ = g * a' + 3 * (g * t') := by rw [ha', ht']
      _ = g * (a' + 3 * t') := by ring)
  have ht'_ge1 : 1 ≤ t' := by nlinarith
  have ha'_ne0 : a' ≠ 0 := fun h0 => ha (by rw [ha', h0, mul_zero])
  have habs' : |a'| ≤ b' := by
    have h1 : g * |a'| ≤ g * b' := by
      calc g * |a'| = |g| * |a'| := by rw [abs_of_pos hg_pos]
        _ = |a| := by rw [← abs_mul, ← ha']
        _ ≤ a + 3 * t := habs
        _ = g * b' := hb'
    nlinarith
  have hb'_pos : 0 < b' := by have := abs_pos.mpr ha'_ne0; omega
  have h2b'_ge : 3 * t' ≤ 2 * b' := by rcases abs_cases a' with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hna' : ¬ (3 : ℤ) ∣ a' := fun h => hna (by rw [ha']; exact dvd_mul_of_dvd_right h g)
  have hnb' : ¬ (3 : ℤ) ∣ b' := fun h => hna' (by rw [hb'_eq] at h; omega)
  have hgab' : Int.gcd a' b' = 1 := by
    have hg_nat : g.natAbs = Int.gcd a (a + 3 * t) := Int.natAbs_natCast _
    have hmul : g.natAbs * Int.gcd a' b' = g.natAbs := by
      have h1 : Int.gcd (g * a') (g * b') = g.natAbs * Int.gcd a' b' := by
        simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left]
      rw [← ha', ← hb', ← hg_nat] at h1; exact h1.symm
    exact Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr (ne_of_gt hg_pos)) (by simpa using hmul)
  let mkφ : (N : ℕ) → (Fin 3 → ℤ) →+ ZMod N := fun N =>
    { toFun := fun v => ((-3 * t' * u * v 0 + b' * v 1 - a' * v 2 : ℤ) : ZMod N)
      map_zero' := by simp
      map_add' := fun x y => by simp only [Pi.add_apply]; push_cast; ring }
  have hcol0 : ∀ N : ℕ, mkφ N (fun i => M₁ i 0) = 0 := fun N => by
    have h0 : -3 * t' * u * 1 + b' * u - a' * u = 0 := by rw [hb'_eq]; ring
    change ((-3 * t' * u * 1 + b' * u - a' * u : ℤ) : ZMod N) = 0; rw [h0]; simp
  have hcol1 : ∀ N : ℕ, mkφ N (fun i => M₁ i 1) = 0 := fun N => by
    have h0 : -3 * t' * u * 0 + b' * a - a' * (a + 3 * t) = 0 := by rw [hb', ha']; ring
    change ((-3 * t' * u * 0 + b' * a - a' * (a + 3 * t) : ℤ) : ZMod N) = 0; rw [h0]; simp
  -- Residual case `t' = 1, a' = -1, b' = 2`.
  by_cases hres : t' = 1 ∧ a' = -1 ∧ b' = 2
  · rcases hres with ⟨ht1, ha1, hb2⟩
    have ha_eq : a = -g := by rw [ha', ha1]; ring
    have ht_eq : t = g := by rw [ht', ht1]; ring
    have hg2 : 2 ≤ g := by
      by_contra hlt; have hg1 : g = 1 := by omega
      exact hnot_ex5 ⟨by omega, by omega⟩
    have hM₁_eq : M₁ = !![1, 0; u, -g; u, 2 * g] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, ha_eq, ht_eq]; ring
    rw [hM₁_eq]; exact mhnf_subcase_neg_g_two_g hu hg2
  -- General case: `n₁ = 3 * t' * u + b'`.
  set n₁ : ℤ := 3 * t' * u + b'
  have hn₁_ge7 : 7 ≤ n₁ := by nlinarith
  have hn₁_nd3 : ¬ (3 : ℤ) ∣ n₁ := fun h => hnb' (by
    rcases h with ⟨k, hk⟩; exact ⟨k - t' * u, by dsimp only [n₁] at hk; linarith⟩)
  by_cases hn13 : n₁ = 13
  · have ht'1 : t' = 1 := by
      have : 3 * t' * u + b' = 13 := hn13
      nlinarith
    have hcases : (u = 2 ∧ a' = 4 ∧ b' = 7) ∨ (u = 3 ∧ a' = 1 ∧ b' = 4) := by
      have h1 : 3 * u + b' = 13 := by
        have : 3 * t' * u + b' = 13 := hn13; rw [ht'1] at this; linarith
      have h2 : a' = b' - 3 := by rw [ht'1] at hb'_eq; linarith
      have h3 : 2 ≤ b' := by omega
      rcases (by omega : u = 2 ∨ u = 3) with hu2 | hu3
      · left; omega
      · right; omega
    rcases hcases with ⟨hu2, ha4, hb7⟩ | ⟨hu3, ha1, hb4⟩
    · have hpar11 : IsHeubergerCirculantParams 11 7 6 := by
        rw [isHeubergerCirculantParams_iff]; decide
      have hle : SACGChromaticNumber M₁ ≤ (heubergerCirculant 11 7 6).chromaticNumber := by
        apply sacgChromaticNumber_le_circulant_of_hom hpar11 (mkφ 11) (hcol0 11) (hcol1 11)
        intro i; fin_cases i
        · right; right; right
          change ((-3 * t' * u * 1 + b' * 0 - a' * 0 : ℤ) : ZMod 11) = -(6 : ZMod 11)
          simp [ht'1, hu2]
        · left
          change ((-3 * t' * u * 0 + b' * 1 - a' * 0 : ℤ) : ZMod 11) = (7 : ZMod 11)
          simp [hb7]
        · left
          change ((-3 * t' * u * 0 + b' * 0 - a' * 1 : ℤ) : ZMod 11) = (7 : ZMod 11)
          rw [show (-3 * t' * u * 0 + b' * 0 - a' * 1 : ℤ) = -4 by rw [ha4]; ring]; decide
      exact le_trans hle (not_div_three_le_three_of_heuberger hpar11 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
    · have hpar8 : IsHeubergerCirculantParams 8 1 4 := by
        rw [isHeubergerCirculantParams_iff]; decide
      have hle : SACGChromaticNumber M₁ ≤ (heubergerCirculant 8 1 4).chromaticNumber := by
        apply sacgChromaticNumber_le_circulant_of_hom hpar8 (mkφ 8) (hcol0 8) (hcol1 8)
        intro i; fin_cases i
        · right; left
          change ((-3 * t' * u * 1 + b' * 0 - a' * 0 : ℤ) : ZMod 8) = -(1 : ZMod 8)
          rw [show (-3 * t' * u * 1 + b' * 0 - a' * 0 : ℤ) = -9 by rw [ht'1, hu3]; ring]; decide
        · right; right; left
          change ((-3 * t' * u * 0 + b' * 1 - a' * 0 : ℤ) : ZMod 8) = (4 : ZMod 8)
          simp [hb4]
        · right; left
          change ((-3 * t' * u * 0 + b' * 0 - a' * 1 : ℤ) : ZMod 8) = -(1 : ZMod 8)
          simp [ha1]
      exact le_trans hle (not_div_three_le_three_of_heuberger hpar8 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
  · -- `n₁ ≠ 13`: hom to `C_{n₁}(a', b')`.
    have hn₁_nat : (n₁.natAbs : ℤ) = n₁ := Int.natAbs_of_nonneg (by omega)
    have hpar : IsHeubergerCirculantParams n₁ a' b' := by
      rw [isHeubergerCirculantParams_iff]
      refine ⟨by rw [hgab']; simp, by omega, ?_, ?_⟩
      · intro hd
        have hle := abs_le_abs_of_dvd ha'_ne0 hd
        rw [abs_of_pos (by omega)] at hle; nlinarith
      · intro hd; have hle := Int.le_of_dvd hb'_pos hd; nlinarith
    have hle : SACGChromaticNumber M₁ ≤ (heubergerCirculant n₁ a' b').chromaticNumber := by
      apply sacgChromaticNumber_le_circulant_of_hom hpar (mkφ n₁.natAbs)
        (hcol0 n₁.natAbs) (hcol1 n₁.natAbs)
      intro i; fin_cases i
      · right; right; left
        change ((-3 * t' * u * 1 + b' * 0 - a' * 0 : ℤ) : ZMod n₁.natAbs) = (b' : ZMod n₁.natAbs)
        exact zmod_eq_of_sub_eq_neg (by rw [hn₁_nat]; exact ⟨-1, by dsimp only [n₁]; ring⟩)
      · right; right; left
        change ((-3 * t' * u * 0 + b' * 1 - a' * 0 : ℤ) : ZMod n₁.natAbs) = (b' : ZMod n₁.natAbs)
        simp
      · right; left
        change ((-3 * t' * u * 0 + b' * 0 - a' * 1 : ℤ) : ZMod n₁.natAbs) = -(a' : ZMod n₁.natAbs)
        simp
    refine le_trans hle (not_div_three_le_three_of_heuberger hpar ⟨by omega, by omega⟩
      ⟨hn13, by omega⟩ ?_ ?_ ?_ ?_)
    · intro hd
      rw [show a' - 2 * b' = -(b' + 3 * t') by linarith] at hd
      have := Int.le_of_dvd (by omega) (dvd_neg.mp hd); nlinarith
    · intro hd
      rw [show a' + 2 * b' = 3 * (b' - t') by linarith] at hd
      rcases dvd_of_dvd_mul_of_gcd_one (gcd_three_eq_one_of_not_dvd hn₁_nd3) hd with ⟨k, hk⟩
      have hk0 : k = 0 := by by_contra h; rcases lt_or_gt_of_ne h with h | h <;> nlinarith
      have hbt : b' = t' := by rw [hk0, mul_zero] at hk; linarith
      have ha'2 : a' = -2 * t' := by linarith
      rw [ha'2, abs_of_neg (by omega)] at habs'; omega
    · intro hd
      rw [show b' - 2 * a' = 6 * t' - b' by linarith] at hd
      rcases hd with ⟨k, hk⟩
      have hk0 : k = 0 := by by_contra h; rcases lt_or_gt_of_ne h with h | h <;> nlinarith
      rw [hk0, mul_zero] at hk; exact hnb' ⟨2 * t', by linarith⟩
    · intro hd
      rw [show b' + 2 * a' = 3 * (b' - 2 * t') by linarith] at hd
      rcases dvd_of_dvd_mul_of_gcd_one (gcd_three_eq_one_of_not_dvd hn₁_nd3) hd with ⟨k, hk⟩
      have hk0 : k = 0 := by by_contra h; rcases lt_or_gt_of_ne h with h | h <;> nlinarith
      have hb2t : b' = 2 * t' := by rw [hk0, mul_zero] at hk; linarith
      have ha'mt : a' = -t' := by linarith
      have ht'1 : t' = 1 := by
        have hdt : t'.natAbs ∣ Int.gcd a' b' :=
          Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨-1, by linarith⟩)
            (Int.natAbs_dvd_natAbs.mpr ⟨2, by linarith⟩)
        rw [hgab'] at hdt; have := Nat.eq_one_of_dvd_one hdt; omega
      exact hres ⟨ht'1, by omega, by omega⟩

/-- Handles `M₁ = !![1, 0; u, a; u, a + 3 * t]` with `3 ∣ a`, `a ≠ 0`, `t ≥ 1`, `u ≠ 0`,
and `|a| ≤ a + 3 * t`. -/
private lemma mhnf_subcase_three_dvd_a {u a t : ℤ}
    (hu : u ≠ 0) (ht : 1 ≤ t) (ha : a ≠ 0) (h3a : (3 : ℤ) ∣ a) (habs : |a| ≤ a + 3 * t) :
    SACGChromaticNumber !![1, 0; u, a; u, a + 3 * t] ≤ 3 := by
  let M₁ : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; u, a; u, a + 3 * t]
  by_cases h3u : (3 : ℤ) ∣ u
  · let Np : Matrix (Fin 2) (Fin 2) ℤ := !![u + 1, a; u, a + 3 * t]
    let Nm : Matrix (Fin 2) (Fin 2) ℤ := !![1 - u, -a; u, a + 3 * t]
    have hhom_p : SACGHom M₁ Np := sacgHom_merge01_eq M₁ 1 (Or.inl rfl) Np
      (by simp [M₁, Np]; ring) (by simp [M₁, Np]) rfl rfl
    have hhom_m : SACGHom M₁ Nm := sacgHom_merge01_eq M₁ (-1) (Or.inr rfl) Nm
      (by simp [M₁, Nm]; ring) (by simp [M₁, Nm]) rfl rfl
    have hdet_p : Np.det = 3 * t * u + (a + 3 * t) := by simp [Np, Matrix.det_fin_two]; ring
    have hdet_m : Nm.det = (a + 3 * t) - 3 * t * u := by simp [Nm, Matrix.det_fin_two]; ring
    have h3dp : (3 : ℤ) ∣ Np.det := by
      rw [hdet_p]; rcases h3a with ⟨k, hk⟩; exact ⟨t * u + k + t, by linarith⟩
    have h3dm : (3 : ℤ) ∣ Nm.det := by
      rw [hdet_m]; rcases h3a with ⟨k, hk⟩; exact ⟨k + t - t * u, by linarith⟩
    by_cases hlp : SACGLoop Np
    · by_cases hlm : SACGLoop Nm
      · exfalso
        have hdp : Np.det ∣ a + 3 * t := by
          rcases sacgLoop_2x2_dvd hlp with ⟨h, _⟩ | ⟨_, h⟩
          · simpa [Np] using h
          · simp only [Np, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_fin_one] at h
            have h3u1 : (3 : ℤ) ∣ u + 1 := dvd_trans h3dp h; omega
        have hdm : Nm.det ∣ a + 3 * t := by
          rcases sacgLoop_2x2_dvd hlm with ⟨h, _⟩ | ⟨_, h⟩
          · simpa [Nm] using h
          · simp only [Nm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_fin_one] at h
            have h3u1 : (3 : ℤ) ∣ 1 - u := dvd_trans h3dm h; omega
        have hy_pos : 0 < a + 3 * t := by have := abs_pos.mpr ha; omega
        rw [hdet_p] at hdp; rw [hdet_m] at hdm
        rcases lt_or_gt_of_ne hu with hlt | hgt
        · have := Int.le_of_dvd hy_pos hdm; nlinarith
        · have := Int.le_of_dvd hy_pos hdp; nlinarith
      · exact le_trans (sacgChromaticNumber_le_of_hom hhom_m)
          (sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det Nm hlm h3dm)
    · exact le_trans (sacgChromaticNumber_le_of_hom hhom_p)
        (sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det Np hlp h3dp)
  · let φ : (Fin 3 → ℤ) →+ ZMod 3 :=
      { toFun := fun v => ((u * v 0 + v 1 + v 2 : ℤ) : ZMod 3)
        map_zero' := by simp
        map_add' := fun x y => by simp only [Pi.add_apply]; push_cast; ring }
    have hker : ∀ v ∈ colSpan M₁, φ v = 0 := fun v hv => by
      have hle : colSpan M₁ ≤ φ.ker := by
        rw [colSpan_le_iff_3x2]
        constructor
        · change ((u * 1 + u + u : ℤ) : ZMod 3) = 0
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨u, by ring⟩
        · change ((u * 0 + a + (a + 3 * t) : ℤ) : ZMod 3) = 0
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          rcases h3a with ⟨k, hk⟩
          exact ⟨2 * k + t, by norm_num; linarith⟩
      exact hle hv
    let ψ : SACGGroup M₁ →+ ZMod 3 := QuotientAddGroup.lift (colSpan M₁) φ hker
    have hψ_mk : ∀ v, ψ (sacgMk M₁ v) = φ v := fun _ => by rw [sacgMk_def]; rfl
    have hu_ne : ((u : ℤ) : ZMod 3) ≠ 0 := fun h0 =>
      h3u ((ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp h0)
    change SACGChromaticNumber M₁ ≤ ((3 : ℕ) : ℕ∞)
    rw [sacgChromaticNumber_le_iff, cayleyColorable_iff]
    refine ⟨fun x => ⟨(ψ x).val, ZMod.val_lt _⟩, fun x y hxy heq => ?_⟩
    have hval : (ψ x).val = (ψ y).val := congrArg Fin.val heq
    have hsub0 : ψ (y - x) = 0 := by rw [map_sub, ZMod.val_injective 3 hval, sub_self]
    rw [sacgGenSet_mem_iff] at hxy
    have hgen_ne : ∀ i : Fin 3, φ (Pi.single i 1) ≠ 0 := by
      intro i; fin_cases i
      · simpa [φ] using hu_ne
      · simp [φ]
      · simp [φ]
    rcases hxy with ⟨i, h | h⟩
    · rw [h, hψ_mk] at hsub0; exact hgen_ne i hsub0
    · rw [h, map_neg, hψ_mk, neg_eq_zero] at hsub0; exact hgen_ne i hsub0

/-! ### Part 4: Theorem 2.7(4), Combined Theorem 2.7, and Corollaries -/

/-- Every loopless, non-bipartite, non-exceptional `3 × 2` MHNF matrix has chromatic number `3`. -/
theorem three_by_two_chromaticNumber_eq_three_of_otherwise {M : Matrix (Fin 3) (Fin 2) ℤ}
    (hM : IsMHNF M) (hnl : ¬ SACGLoop M) (hnb : ¬ SACGBipartite M)
    (hne : ¬ IsExceptional3x2 M) :
    SACGChromaticNumber M = 3 := by
  apply sacgChromaticNumber_eq_three_of_le_three (by decide) hnb
  rcases (isMHNF_iff M).mp hM with ⟨hnz, h00, h01, hdiv3, hle, habs, hred⟩
  -- Case 0: `M 1 1 = 0`.
  by_cases h11z : M 1 1 = 0
  · by_cases h21z : M 2 1 = 0
    · have h10ne : M 1 0 ≠ 0 := fun h0 =>
        hnz ((hasZeroRow_iff M).mpr ⟨1, fun j => by fin_cases j <;> [exact h0; exact h11z]⟩)
      have h20ne : M 2 0 ≠ 0 := fun h0 =>
        hnz ((hasZeroRow_iff M).mpr ⟨2, fun j => by fin_cases j <;> [exact h0; exact h21z]⟩)
      let ε : ℤ := if M 1 0 + M 2 0 ≠ 0 then 1 else -1
      have hε : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
      have hne0 : M 1 0 + ε * M 2 0 ≠ 0 := by
        dsimp only [ε]; split_ifs with h
        · simpa using h
        · omega
      let M' : Matrix (Fin 2) (Fin 2) ℤ := !![M 0 0, 0; M 1 0 + ε * M 2 0, 0]
      have hhom : SACGHom M M' := by simpa [M', h01, h11z, h21z] using sacgHom_merge12 M ε hε
      have hnl' : ¬ SACGLoop M' := by
        rw [twoByTwo_loop_iff rfl (by simp [M']; omega) (by simp [M'])]
        rintro (h | ⟨_, hd⟩ | ⟨h, _⟩)
        · simp [M'] at h
        · exact hne0 (by simpa [M'] using hd)
        · simp [M'] at h; omega
      refine le_trans (sacgChromaticNumber_le_of_hom hhom) ?_
      by_cases hb' : SACGBipartite M'
      · rw [sacgChromaticNumber_eq_two_of_bipartite (by decide) hb']; norm_num
      · rw [twoByTwo_chromaticNumber_eq_three_of_case3 rfl (by simp [M']; omega) (by simp [M'])
          hnl' hb' (Or.inr (Or.inl rfl))]
    · have h21pos : 0 < M 2 1 := by omega
      have h10ne : M 1 0 ≠ 0 := fun h0 =>
        hnz ((hasZeroRow_iff M).mpr ⟨1, fun j => by fin_cases j <;> [exact h0; exact h11z]⟩)
      have hbound : -M 2 1 ≤ 2 * M 2 0 ∧ M 2 0 ≤ 0 := by
        rcases hred with ⟨_, h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos h21pos] at h1; exact ⟨h1, h2⟩
        · rw [h11z, abs_zero] at h1; exact absurd (by omega) h10ne
      have hex_L : ∃ L : Matrix (Fin 3) (Fin 2) ℤ,
          SACGIso M L ∧ L 0 0 = M 0 0 ∧ L 0 1 = 0 ∧ 0 < L 1 0 ∧ L 1 1 = 0 ∧
          L 2 0 = M 2 0 ∧ L 2 1 = M 2 1 := by
        by_cases h10pos : 0 < M 1 0
        · exact ⟨M, sacgIso_refl M, rfl, h01, h10pos, h11z, rfl, rfl⟩
        · exact ⟨Matrix.of fun i j => if i = (1 : Fin 3) then -M i j else M i j,
            sacgIso_negRow M 1, by simp, by simp [h01], by simp; omega, by simp [h11z],
            by simp, by simp⟩
      rcases hex_L with ⟨L, hiso, hL00, hL01, hL10, hL11, hL20, hL21⟩
      rw [sacgChromaticNumber_eq_of_iso hiso]
      have hnlL : ¬ SACGLoop L := (sacgLoop_iff_of_iso hiso).not.mp hnl
      have hnbL : ¬ SACGBipartite L := (sacgBipartite_iff_of_iso hiso).not.mp hnb
      have hL21_ne1 : L 2 1 ≠ 1 := fun h1 =>
        hnlL ((lShaped_loop_iff hL01 hL11 (by omega) hL10 (by omega)).mpr h1)
      have hLnb : ¬ (Even (L 0 0 + L 1 0 + L 2 0) ∧ Even (L 2 1)) := fun hev =>
        hnbL ((sacgBipartite_iff_colorable L).mpr (sacgChromaticNumber_le_iff.mp
          (le_of_eq ((lShaped_chromaticNumber_eq_two_iff hL01 hL11).mpr hev))))
      have hLn4 : ¬ (L 0 0 = 1 ∧ L 1 0 = 1 ∧ L 2 0 = -1 ∧ ¬ ((3 : ℤ) ∣ L 2 1)) := by
        rintro ⟨h1, _, _, hnd⟩
        rw [hL00] at h1; rw [h1, h11z, one_mul, zero_sub] at hdiv3
        exact hnd (by rw [hL21]; exact dvd_neg.mp hdiv3)
      rw [lShaped_chromaticNumber_eq_three_of_otherwise hL01 hL11 (by omega) hL10 (by omega)
        (by omega) (by omega) hL21_ne1 hLnb hLn4]
  -- Case 1: `M 1 1 ≠ 0`.
  have hbound : -|M 1 1| ≤ 2 * M 1 0 ∧ M 1 0 ≤ 0 := by
    rcases hred with ⟨hz, _⟩ | h
    · exact absurd hz h11z
    · exact h
  let Msub : Matrix (Fin 2) (Fin 2) ℤ := !![M 0 0, 0; M 2 0 - M 1 0, M 2 1 - M 1 1]
  have hhom_sub : SACGHom M Msub := by simpa [Msub, h01] using sacgHom_merge12_sub_rev M
  have h3_sub : (3 : ℤ) ∣ Msub.det := by
    have hdet : Msub.det = -(M 0 0 * (M 1 1 - M 2 1)) := by simp [Msub, Matrix.det_fin_two]; ring
    rw [hdet]; exact dvd_neg.mpr hdiv3
  by_cases hlsub : SACGLoop Msub
  swap
  · exact le_trans (sacgChromaticNumber_le_of_hom hhom_sub)
      (sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det Msub hlsub h3_sub)
  rw [twoByTwo_loop_iff rfl (by simp [Msub]; omega) (by simp [Msub]; omega)] at hlsub
  simp only [Msub, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one] at hlsub
  rcases hlsub with hdiff1 | ⟨h00_1, hdvd_diff⟩ | ⟨h00_0, _⟩
  · -- Subcase 1A: `M 2 1 - M 1 1 = 1`.
    have h3_00 : (3 : ℤ) ∣ M 0 0 := by
      have : M 0 0 * (M 1 1 - M 2 1) = -M 0 0 := by nlinarith
      rw [this] at hdiv3; exact dvd_neg.mp hdiv3
    have h00_ge3 : 3 ≤ M 0 0 := by rcases h3_00 with ⟨k, hk⟩; omega
    have h11_ge1 : 1 ≤ M 1 1 := by
      rcases abs_cases (M 1 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (M 2 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
    have hhom_plus : SACGHom M !![M 0 0, 0; M 1 0 + M 2 0, M 1 1 + M 2 1] := by
      simpa [h01] using sacgHom_merge12 M 1 (Or.inl rfl)
    exact le_trans (sacgChromaticNumber_le_of_hom hhom_plus)
      (sacgChromaticNumber_lt2_le_three_of_dvd (by omega) (by omega) (dvd_mul_of_dvd_left h3_00 _))
  · -- Subcase 1B: `M 0 0 = 1` and `(M 2 1 - M 1 1) ∣ (M 2 0 - M 1 0)`.
    have h3diff : (3 : ℤ) ∣ M 2 1 - M 1 1 := by
      rw [h00_1, one_mul] at hdiv3
      have heq : M 2 1 - M 1 1 = -(M 1 1 - M 2 1) := by ring
      rw [heq]; exact dvd_neg.mpr hdiv3
    rcases h3diff with ⟨t, ht_eq⟩
    by_cases ht0 : t = 0
    · -- Subcase `t = 0`: `M 2 1 = M 1 1 ≠ 0` and `M 2 0 = M 1 0`.
      have h21_eq : M 2 1 = M 1 1 := by omega
      have h20_eq : M 2 0 = M 1 0 := by
        rw [ht0, mul_zero] at ht_eq; rw [ht_eq] at hdvd_diff
        have := zero_dvd_iff.mp hdvd_diff; omega
      set a := M 1 1; set b := M 1 0
      by_cases hb0 : b = 0
      · exact absurd ((mhnf_loop_iff hM).mpr (Or.inl ⟨h00_1, hb0, by omega⟩)) hnl
      by_cases hbm1 : b = -1
      · by_cases h3a : (3 : ℤ) ∣ a
        · have habs3 : 3 ≤ |a| := by
            rcases h3a with ⟨k, hk⟩; rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, -a; -1, a]
          have hhom : SACGHom M A := sacgHom_merge01_eq M (-1) (Or.inr rfl) A
            (by simp [A, h00_1, hbm1, b]) (by simp [A, h01, a])
            (by simp [A, h20_eq, hbm1, b]) (by simp [A, h21_eq, a])
          have hdet : A.det = a := by simp [A, Matrix.det_fin_two]; ring
          have hnlA : ¬ SACGLoop A := by
            apply not_sacgLoop_2x2_of_not_dvd
            · rintro ⟨_, hd⟩
              exact not_dvd_of_abs_lt (by simp [A]) (by rw [hdet]; simp [A]; omega) hd
            · rintro ⟨_, hd⟩
              exact not_dvd_of_abs_lt (by simp [A]) (by rw [hdet]; simp [A]; omega) hd
          exact le_trans (sacgChromaticNumber_le_of_hom hhom)
            (sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det A hnlA (by rwa [hdet]))
        · exfalso; apply hne; rw [isExceptional3x2_iff]
          right; right; right; right; right
          exact ⟨a, 1, h3a, zero_lt_one, h00_1, h01, hbm1, rfl, by omega, by omega⟩
      · -- `b ≤ -2`: merge `r1 + r2` -> `!![1, 0; 2*b, 2*|a|] ≃ C_{2|a|}(-2b, 1)`.
        have hb_le : b ≤ -2 := by omega
        have habs_ge4 : 4 ≤ |a| := by omega
        let Mplus : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 2 * b, 2 * a]
        have hhom : SACGHom M Mplus := sacgHom_merge12_eq M 1 (Or.inl rfl) Mplus
          (by simp [Mplus, h00_1]) (by simp [Mplus, h01])
          (by simp [Mplus, h20_eq, b]; ring) (by simp [Mplus, h21_eq, a]; ring)
        let Mpos : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 2 * b, 2 * |a|]
        have hiso : SACGIso Mplus Mpos := by
          by_cases ha_nn : 0 ≤ a
          · have heq : Mplus = Mpos := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [Mplus, Mpos, abs_of_nonneg ha_nn]
            rw [heq]; exact sacgIso_refl _
          · have h := sacgIso_negCol Mplus 1
            have heq : (Matrix.of fun i j => if j = (1 : Fin 2) then -Mplus i j else Mplus i j) =
                Mpos := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [Mplus, Mpos, abs_of_neg (not_le.mp ha_nn)]
            rwa [heq] at h
        have hndvd : ¬ (2 * |a| ∣ 2 * b) := by
          rintro ⟨k, hk⟩
          have hk0 : k = 0 := by by_contra h; rcases lt_or_gt_of_ne h with h | h <;> nlinarith
          rw [hk0, mul_zero] at hk; omega
        have hnl' : ¬ SACGLoop Mpos := not_sacgLoop_lt1 (by omega) hndvd
        have hcirc := twoByTwo_chromaticNumber_eq_circulant (M := Mpos) rfl (by simp [Mpos])
          (by simp [Mpos]) hnl' (by simp [Mpos]) (by simp [Mpos]; omega)
          (by simpa [Mpos] using hndvd) (q := 0) (by simp [Mpos])
        refine le_trans (sacgChromaticNumber_le_of_hom
          (sacgHom_trans hhom (sacgHom_of_iso hiso))) ?_
        rw [hcirc.2]
        have hpar : IsHeubergerCirculantParams (2 * |a|) (-(2 * b)) 1 := by
          simpa [Mpos] using hcirc.1
        rw [show Mpos 0 0 * Mpos 1 1 = 2 * |a| by simp [Mpos],
          show -Mpos 1 0 - 0 * Mpos 1 1 = -(2 * b) by simp [Mpos], show Mpos 0 0 = 1 from rfl]
        apply not_div_three_le_three_of_heuberger hpar ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        · rintro ⟨k, hk⟩
          have hk0 : k = 0 := by by_contra h; rcases lt_or_gt_of_ne h with h | h <;> nlinarith
          rw [hk0, mul_zero] at hk; omega
        · rintro ⟨k, hk⟩
          have hk0 : k = 0 := by by_contra h; rcases lt_or_gt_of_ne h with h | h <;> nlinarith
          rw [hk0, mul_zero] at hk; omega
        · rintro ⟨k, hk⟩; have : (2 : ℤ) ∣ 1 := ⟨|a| * k - 2 * b, by linarith⟩; omega
        · rintro ⟨k, hk⟩; have : (2 : ℤ) ∣ 1 := ⟨|a| * k + 2 * b, by linarith⟩; omega
    · -- Subcase `t ≥ 1`.
      have ht_ge1 : 1 ≤ t := by omega
      set a := M 1 1; set b := M 1 0
      have h21_eq : M 2 1 = a + 3 * t := by linarith
      have habs_le : |a| ≤ a + 3 * t := by
        rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases (M 2 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
      rcases hdvd_diff with ⟨q, hq⟩
      have h20_eq : M 2 0 = b + 3 * t * q := by rw [ht_eq] at hq; linarith
      set u : ℤ := b - q * a
      let U : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -q, 1]
      have hU : IsUnimodular U :=
        (isUnimodular_iff U).mpr (Or.inl (by simp [U, Matrix.det_fin_two]))
      let M₁ : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; u, a; u, a + 3 * t]
      have hMU : M * U = M₁ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, U, M₁, u, a, b, h00_1, h01, h20_eq, h21_eq] <;>
          ring
      have hiso₁ : SACGIso M M₁ := by rw [← hMU]; exact sacgIso_mul_unimodular M hU
      have hu_ne0 : u ≠ 0 := fun hu0 => hnl ((sacgLoop_iff_of_iso hiso₁).mpr
        ((sacgLoop_iff_exists_coeff M₁).mpr ⟨0, ![1, 0], fun k => by
          fin_cases k <;> simp [Fin.sum_univ_two, M₁, hu0]⟩))
      rw [sacgChromaticNumber_eq_of_iso hiso₁]
      by_cases h3a : (3 : ℤ) ∣ a
      · exact mhnf_subcase_three_dvd_a hu_ne0 ht_ge1 h11z h3a habs_le
      · by_cases hu1 : |u| = 1
        · exfalso
          have hb_eq : b = u + q * a := by linarith
          have hq_rng : q = -1 ∨ q = 0 ∨ q = 1 := by
            have hlo_q : -1 ≤ q := by
              by_contra hlt; have : q ≤ -2 := by omega
              rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hu1 with hu_p | hu_m <;>
                rcases lt_or_gt_of_ne h11z with ha_neg | ha_pos <;>
                (try rw [abs_of_neg ha_neg] at hbound) <;>
                (try rw [abs_of_pos ha_pos] at hbound) <;> nlinarith
            have hhi_q : q ≤ 1 := by
              by_contra hgt; have : 2 ≤ q := by omega
              rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hu1 with hu_p | hu_m <;>
                rcases lt_or_gt_of_ne h11z with ha_neg | ha_pos <;>
                (try rw [abs_of_neg ha_neg] at hbound) <;>
                (try rw [abs_of_pos ha_pos] at hbound) <;> nlinarith
            omega
          apply hne; rw [isExceptional3x2_iff]
          rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hu1 with hu_p | hu_m <;>
            rcases hq_rng with hq_m | hq_0 | hq_p <;>
            (try rw [hu_p] at hb_eq) <;> (try rw [hu_m] at hb_eq) <;>
            (try rw [hq_m] at hb_eq h20_eq) <;> (try rw [hq_0] at hb_eq h20_eq) <;>
            (try rw [hq_p] at hb_eq h20_eq)
          · have ha_rng : a = 1 ∨ a = 2 := by
              rcases abs_cases a with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩ <;> omega
            rcases ha_rng with ha1 | ha2
            · left; exact ⟨t, by omega, h00_1, h01, by omega, ha1, Or.inr (by omega), by omega⟩
            · right; right; left
              exact ⟨t, by omega, h00_1, h01, by omega, ha2, by omega, by omega⟩
          · omega
          · have ha_rng : a = -1 ∨ a = -2 := by
              rcases abs_cases a with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩ <;> omega
            rcases ha_rng with ham1 | ham2
            · right; left
              exact ⟨t, by omega, h00_1, h01, by omega, ham1, Or.inl (by omega), by omega⟩
            · right; right; right; left
              exact ⟨t, by omega, h00_1, h01, by omega, ham2, by omega, by omega⟩
          · have ham1 : a = -1 := by
              rcases abs_cases a with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩ <;> omega
            right; left
            exact ⟨t, by omega, h00_1, h01, by omega, ham1, Or.inr (by omega), by omega⟩
          · right; right; right; right; right
            exact ⟨a, t + 1, h3a, by omega, h00_1, h01, by omega, rfl, by omega, by omega⟩
          · have ha1 : a = 1 := by
              rcases abs_cases a with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩ <;> omega
            left; exact ⟨t, by omega, h00_1, h01, by omega, ha1, Or.inl (by omega), by omega⟩
        · have hnot_ex5 : ¬ (a = -1 ∧ t = 1) := by
            rintro ⟨ham1, ht1⟩
            have hb0 : b = 0 := by rw [ham1] at hbound; norm_num at hbound; omega
            apply hne; rw [isExceptional3x2_iff]
            right; right; right; right; left
            exact ⟨q, h00_1, h01, hb0, ham1, by rw [hb0, ht1] at h20_eq; linarith, by omega⟩
          by_cases hu_pos : 2 ≤ u
          · exact mhnf_subcase_u_ge_two hu_pos ht_ge1 h11z h3a habs_le hnot_ex5
          · have hu_neg : 2 ≤ -u := by
              rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            let U' : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, 1]
            have hU' : IsUnimodular U' :=
              (isUnimodular_iff U').mpr (Or.inr (by simp [U', Matrix.det_fin_two]))
            let M₂ : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; -u, a; -u, a + 3 * t]
            have hiso₂ : SACGIso M₁ M₂ := by
              have h1 := sacgIso_mul_unimodular M₁ hU'
              have h2 := sacgIso_negRow (M₁ * U') 0
              have heq : (Matrix.of fun i j =>
                  if i = (0 : Fin 3) then -(M₁ * U') i j else (M₁ * U') i j) = M₂ := by
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [M₁, M₂, U', Matrix.mul_apply, Fin.sum_univ_two]
              rw [heq] at h2; exact sacgIso_trans h1 h2
            rw [sacgChromaticNumber_eq_of_iso hiso₂]
            exact mhnf_subcase_u_ge_two hu_neg ht_ge1 h11z h3a habs_le hnot_ex5
  · omega

/-- Complete four-case classification of loops and chromatic numbers for `3 × 2` integer matrices
in modified Hermite normal form. -/
theorem three_by_two_chromaticNumber {M : Matrix (Fin 3) (Fin 2) ℤ} (hM : IsMHNF M) :
    (((M 0 0 = 1 ∧ M 1 0 = 0 ∧ M 2 0 = 0) ∨ (M 0 1 = 0 ∧ M 1 1 = 0 ∧ M 2 1 = 1)) →
      SACGLoop M ∧ SACGChromaticNumber M = ⊤) ∧
    (Even (M 0 0 + M 1 0 + M 2 0) ∧ Even (M 1 1 + M 2 1) →
      SACGChromaticNumber M = 2) ∧
    (¬ SACGLoop M → IsExceptional3x2 M → SACGChromaticNumber M = 4) ∧
    (¬ SACGLoop M → ¬ (Even (M 0 0 + M 1 0 + M 2 0) ∧ Even (M 1 1 + M 2 1)) →
      ¬ IsExceptional3x2 M → SACGChromaticNumber M = 3) :=
  ⟨fun h1 => let hl := (mhnf_loop_iff hM).mpr h1; ⟨hl, sacgChromaticNumber_eq_top_of_loop hl⟩,
   fun h2 => sacgChromaticNumber_eq_two_of_bipartite (by decide) ((mhnf_bipartite_iff hM).mpr h2),
   fun hnl hex => three_by_two_chromaticNumber_eq_four hM hnl hex,
   fun hnl hnb hne => three_by_two_chromaticNumber_eq_three_of_otherwise hM hnl
     (mt (mhnf_bipartite_iff hM).mp hnb) hne⟩

/-- Every loopless `3 × 2` integer Heuberger matrix without zero rows has chromatic number at
most `4`. -/
theorem sacgChromaticNumber_threeByTwo_le_four (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) :
    SACGChromaticNumber M ≤ 4 := by
  rcases exists_mhnf_or_rankOne_iso M hnz with ⟨M', hM', hiso, _⟩ | ⟨M₁, hiso, _⟩
  · rw [sacgChromaticNumber_eq_of_iso hiso]
    have hnl' : ¬ SACGLoop M' := (sacgLoop_iff_of_iso hiso).not.mp hnl
    have hcls := three_by_two_chromaticNumber hM'
    by_cases hb : Even (M' 0 0 + M' 1 0 + M' 2 0) ∧ Even (M' 1 1 + M' 2 1)
    · rw [hcls.2.1 hb]; norm_num
    · by_cases hex : IsExceptional3x2 M'
      · rw [hcls.2.2.1 hnl' hex]
      · rw [hcls.2.2.2 hnl' hb hex]; norm_num
  · rw [sacgChromaticNumber_eq_of_iso hiso]
    have hnl₁ : ¬ SACGLoop M₁ := (sacgLoop_iff_of_iso hiso).not.mp hnl
    have htom := tomato_cage_theorem (by decide : 0 < 3) M₁
    rcases Int.even_or_odd (∑ i : Fin 3, M₁ i 0) with hev | hodd
    · rw [htom.2.2.1 hnl₁ hev]; norm_num
    · rw [htom.2.2.2 hnl₁ hodd]; norm_num

/-- If a `3 × 2` integer Heuberger matrix has no zero rows, its SACG is loopless, and some row is
divisible by `3`, then `χ(M^{SACG}) ≤ 3`. -/
theorem three_by_two_three_div_row (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (h3 : RowDivBy M 3) :
    SACGChromaticNumber M ≤ 3 := by
  rcases exists_mhnf_or_rankOne_iso M hnz with ⟨M', hM', hiso, hdiv⟩ | ⟨M₁, hiso, _⟩
  · rw [sacgChromaticNumber_eq_of_iso hiso]
    have hnl' : ¬ SACGLoop M' := (sacgLoop_iff_of_iso hiso).not.mp hnl
    have hne' : ¬ IsExceptional3x2 M' := fun hex =>
      not_rowDivBy_three_of_isExceptional3x2 hex (hdiv h3)
    have hcls := three_by_two_chromaticNumber hM'
    by_cases hb : Even (M' 0 0 + M' 1 0 + M' 2 0) ∧ Even (M' 1 1 + M' 2 1)
    · rw [hcls.2.1 hb]; norm_num
    · rw [hcls.2.2.2 hnl' hb hne']
  · rw [sacgChromaticNumber_eq_of_iso hiso]
    have hnl₁ : ¬ SACGLoop M₁ := (sacgLoop_iff_of_iso hiso).not.mp hnl
    have htom := tomato_cage_theorem (by decide : 0 < 3) M₁
    rcases Int.even_or_odd (∑ i : Fin 3, M₁ i 0) with hev | hodd
    · rw [htom.2.2.1 hnl₁ hev]; norm_num
    · rw [htom.2.2.2 hnl₁ hodd]

end

end Papers.arxiv_2511_03028
