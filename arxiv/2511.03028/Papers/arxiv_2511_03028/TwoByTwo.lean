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

public import Papers.arxiv_2511_03028.Basic
public import Papers.arxiv_2511_03028.HeubergerCirculant

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of `2 × 2` Standardized Abelian Cayley Graphs (`arXiv:2511.03028`)

Formalizes the complete classification of chromatic numbers of `2 × 2` integer Heuberger
matrices (`main.tex`, Section 2.2, Theorem 2.4), together with lower-triangular reduction and
determinant-based chromatic upper bounds used in the higher-dimensional analysis, proved
completely under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.03028».exists_lowerTriangular_iso_2x2`
- `Papers.«arxiv-2511.03028».twoByTwo_loop_iff`
- `Papers.«arxiv-2511.03028».twoByTwo_bipartite_iff`
- `Papers.«arxiv-2511.03028».twoByTwo_chromaticNumber_eq_three_of_case3`
- `Papers.«arxiv-2511.03028».exists_coprime_shift_2x2`
- `Papers.«arxiv-2511.03028».twoByTwo_iso_heubergerCirculant`
- `Papers.«arxiv-2511.03028».twoByTwo_chromaticNumber_eq_circulant`
- `Papers.«arxiv-2511.03028».two_by_two_chromaticNumber`
- `Papers.«arxiv-2511.03028».sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det`
- `Papers.«arxiv-2511.03028».sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five`
- `Papers.«arxiv-2511.03028».sacgChromaticNumber_twoByTwo_le_three_of_rowDivBy_three`

## Source correspondence

- `arXiv:2511.03028`, `main.tex`: Theorem 2.4 (`thm:two-by-two`) and lower-triangular reduction in
  Section 2.2.
-/

namespace Papers.arxiv_2511_03028

public section

/-! ### Private Helpers -/

private lemma colSpan_le_iff_2x2 (M : Matrix (Fin 2) (Fin 2) ℤ)
    (H : AddSubgroup (Fin 2 → ℤ)) :
    colSpan M ≤ H ↔ (fun i => M i 0) ∈ H ∧ (fun i => M i 1) ∈ H := by
  rw [colSpan_def, AddSubgroup.closure_le]
  constructor
  · intro h
    exact ⟨h ⟨0, rfl⟩, h ⟨1, rfl⟩⟩
  · rintro ⟨h0, h1⟩ _ ⟨j, rfl⟩
    fin_cases j
    · exact h0
    · exact h1

/-- Any `2 × 2` diagonal SACG `!![a, 0; 0, b]` with `a ≥ 2` and `b ≥ 2` is 3-colorable. -/
private lemma diag_sacg_chromaticNumber_le_three {a b : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    SACGChromaticNumber !![a, 0; 0, b] ≤ 3 := by
  let D : Matrix (Fin 2) (Fin 2) ℤ := !![a, 0; 0, b]
  have haN : 2 ≤ a.natAbs := by omega
  have hbN : 2 ≤ b.natAbs := by omega
  rcases cn_1_1_colorable_three haN with ⟨ca, hca⟩
  rcases cn_1_1_colorable_three hbN with ⟨cb, hcb⟩
  let φ : (Fin 2 → ℤ) →+ ZMod a.natAbs × ZMod b.natAbs :=
    { toFun := fun v => ((v 0 : ZMod a.natAbs), (v 1 : ZMod b.natAbs))
      map_zero' := by simp
      map_add' := fun u v => by simp }
  have hker : ∀ v ∈ colSpan D, φ v = 0 := by
    have hle : colSpan D ≤ φ.ker := by
      rw [colSpan_le_iff_2x2]
      constructor
      · change φ (fun i => D i 0) = 0
        ext
        · change (a : ZMod a.natAbs) = 0
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
        · change ((0 : ℤ) : ZMod b.natAbs) = 0
          simp
      · change φ (fun i => D i 1) = 0
        ext
        · change ((0 : ℤ) : ZMod a.natAbs) = 0
          simp
        · change (b : ZMod b.natAbs) = 0
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
    exact fun v hv => hle hv
  let ψ : SACGGroup D →+ ZMod a.natAbs × ZMod b.natAbs :=
    QuotientAddGroup.lift (colSpan D) φ hker
  have hψ_mk : ∀ v, ψ (sacgMk D v) = φ v := fun _ => by rw [sacgMk_def]; rfl
  let f : ZMod a.natAbs × ZMod b.natAbs → ZMod 3 := fun p =>
    ((ca p.1).val : ZMod 3) + ((cb p.2).val : ZMod 3)
  let c : SACGGroup D → Fin 3 := fun g => ⟨(f (ψ g)).val, ZMod.val_lt _⟩
  have hcast_ne : ∀ {x y : Fin 3}, x ≠ y → ((x.val : ZMod 3) ≠ (y.val : ZMod 3)) := by
    intro x y hxy hEq
    apply hxy
    apply Fin.ext
    have hv := congrArg ZMod.val hEq
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using hv
  have hstep : ∀ (u v : SACGGroup D) (i : Fin 2),
      v - u = sacgMk D (Pi.single i 1) → c u ≠ c v := by
    intro u v i h heq
    have hf : f (ψ v) = f (ψ u) := (ZMod.val_injective 3 (congrArg Fin.val heq)).symm
    have hψv : ψ v = ψ u + φ (Pi.single i 1) := by
      have h1 : ψ v - ψ u = φ (Pi.single i 1) := by rw [← map_sub, h, hψ_mk]
      exact eq_add_of_sub_eq' h1
    fin_cases i
    · have h1 : (ψ v).1 = (ψ u).1 + 1 := by simp [hψv, φ]
      have h2 : (ψ v).2 = (ψ u).2 := by simp [hψv, φ]
      simp only [f, h1, h2] at hf
      exact hcast_ne (hca (ψ u).1).1 (add_right_cancel hf)
    · have h1 : (ψ v).1 = (ψ u).1 := by simp [hψv, φ]
      have h2 : (ψ v).2 = (ψ u).2 + 1 := by simp [hψv, φ]
      simp only [f, h1, h2] at hf
      exact hcast_ne (hcb (ψ u).2).1 (add_left_cancel hf)
  change SACGChromaticNumber D ≤ ((3 : ℕ) : ℕ∞)
  rw [sacgChromaticNumber_le_iff, cayleyColorable_iff]
  refine ⟨c, fun u v huv => ?_⟩
  rw [sacgGenSet_mem_iff] at huv
  rcases huv with ⟨i, h | h⟩
  · exact hstep u v i h
  · have h' : u - v = sacgMk D (Pi.single i 1) := by rw [← neg_sub, h, neg_neg]
    exact (hstep v u i h').symm

/-- If there is a homomorphism `(Fin 2 → ℤ) →+ ZMod N` (`N ≥ 2`) vanishing on `colSpan M` and
mapping both standard basis vectors into `{1, -1}`, then `χ(M^{SACG}) ≤ 3`. -/
private lemma sacgChromaticNumber_le_three_of_zmod_hom {M : Matrix (Fin 2) (Fin 2) ℤ}
    {N : ℕ} (hN : 2 ≤ N) (φ : (Fin 2 → ℤ) →+ ZMod N)
    (hc0 : φ (fun i => M i 0) = 0) (hc1 : φ (fun i => M i 1) = 0)
    (he0 : φ (Pi.single 0 1) = 1 ∨ φ (Pi.single 0 1) = -1)
    (he1 : φ (Pi.single 1 1) = 1 ∨ φ (Pi.single 1 1) = -1) :
    SACGChromaticNumber M ≤ 3 := by
  have hker : ∀ v ∈ colSpan M, φ v = 0 := by
    have hle : colSpan M ≤ φ.ker := (colSpan_le_iff_2x2 M φ.ker).mpr ⟨hc0, hc1⟩
    exact fun v hv => hle hv
  let ψ : SACGGroup M →+ ZMod N := QuotientAddGroup.lift (colSpan M) φ hker
  have hψ_mk : ∀ v, ψ (sacgMk M v) = φ v := fun _ => by rw [sacgMk_def]; rfl
  rcases cn_1_1_colorable_three hN with ⟨c, hc⟩
  have hstep1 : ∀ z : ZMod N, c (z + 1) ≠ c z := fun z => (hc z).1
  have hstepm1 : ∀ z : ZMod N, c (z + (-1)) ≠ c z := fun z => by
    have h := (hc (z + (-1))).1
    simpa [add_assoc] using h.symm
  have hgen : ∀ i : Fin 2, φ (Pi.single i 1) = 1 ∨ φ (Pi.single i 1) = -1 := by
    intro i; fin_cases i
    · exact he0
    · exact he1
  change SACGChromaticNumber M ≤ ((3 : ℕ) : ℕ∞)
  rw [sacgChromaticNumber_le_iff, cayleyColorable_iff]
  refine ⟨fun g => c (ψ g), fun u v huv => ?_⟩
  rw [sacgGenSet_mem_iff] at huv
  rcases huv with ⟨i, h | h⟩
  · have hψv : ψ v = ψ u + φ (Pi.single i 1) := by
      have h1 : ψ v - ψ u = φ (Pi.single i 1) := by rw [← map_sub, h, hψ_mk]
      exact eq_add_of_sub_eq' h1
    dsimp only
    rw [hψv]
    rcases hgen i with hi | hi
    · rw [hi]; exact (hstep1 (ψ u)).symm
    · rw [hi]; exact (hstepm1 (ψ u)).symm
  · have hψv : ψ v = ψ u + -(φ (Pi.single i 1)) := by
      have h1 : ψ v - ψ u = -(φ (Pi.single i 1)) := by rw [← map_sub, h, map_neg, hψ_mk]
      exact eq_add_of_sub_eq' h1
    dsimp only
    rw [hψv]
    rcases hgen i with hi | hi
    · rw [hi]; exact (hstepm1 (ψ u)).symm
    · rw [hi, neg_neg]; exact (hstep1 (ψ u)).symm

/-! ### Lower-Triangular Reduction -/

/-- Every `2 × 2` integer matrix is SACG-isomorphic to a lower-triangular `2 × 2` integer matrix
with nonnegative diagonal entries and the same determinant magnitude. -/
theorem exists_lowerTriangular_iso_2x2 (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ M' : Matrix (Fin 2) (Fin 2) ℤ,
      SACGIso M M' ∧ M' 0 1 = 0 ∧ 0 ≤ M' 0 0 ∧ 0 ≤ M' 1 1 ∧
      |M' 0 0 * M' 1 1| = |M.det| := by
  have hstep1 : ∃ M₁ : Matrix (Fin 2) (Fin 2) ℤ,
      SACGIso M M₁ ∧ M₁ 0 1 = 0 ∧ 0 ≤ M₁ 0 0 ∧ |M₁.det| = |M.det| := by
    by_cases hz : M 0 0 = 0 ∧ M 0 1 = 0
    · exact ⟨M, sacgIso_refl M, hz.2, le_of_eq hz.1.symm, rfl⟩
    · set a := M 0 0
      set b := M 0 1
      set g : ℤ := (Int.gcd a b : ℤ)
      have hg_pos : 0 < g := by
        have hne : Int.gcd a b ≠ 0 := fun h0 =>
          hz (Int.gcd_eq_zero_iff.mp h0)
        omega
      rcases Int.gcd_dvd_left (a := a) (b := b) with ⟨a', ha'⟩
      rcases Int.gcd_dvd_right (a := a) (b := b) with ⟨b', hb'⟩
      have ha1 : a = g * a' := ha'
      have hb1 : b = g * b' := hb'
      set x := Int.gcdA a b
      set y := Int.gcdB a b
      have hbez : g = a * x + b * y := Int.gcd_eq_gcd_ab a b
      have hdet1 : a' * x + b' * y = 1 := by
        have hmul : g * (a' * x + b' * y) = g * 1 := by
          calc g * (a' * x + b' * y) = (g * a') * x + (g * b') * y := by ring
            _ = a * x + b * y := by rw [← ha1, ← hb1]
            _ = g := hbez.symm
            _ = g * 1 := (mul_one g).symm
        exact mul_left_cancel₀ (ne_of_gt hg_pos) hmul
      let U : Matrix (Fin 2) (Fin 2) ℤ := !![x, -b'; y, a']
      have hUdet : U.det = 1 := by
        rw [Matrix.det_fin_two]
        simp only [U, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one]
        linarith
      have hU : IsUnimodular U := (isUnimodular_iff U).mpr (Or.inl hUdet)
      refine ⟨M * U, sacgIso_mul_unimodular M hU, ?_, ?_, ?_⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, U, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
        change a * (-b') + b * a' = 0
        rw [ha1, hb1]; ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, U, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
        change 0 ≤ a * x + b * y
        rw [← hbez]; omega
      · rw [Matrix.det_mul, hUdet, mul_one]
  rcases hstep1 with ⟨M₁, hiso₁, h01₁, h00₁, hdet₁⟩
  by_cases h11 : 0 ≤ M₁ 1 1
  · refine ⟨M₁, hiso₁, h01₁, h00₁, h11, ?_⟩
    have hdm : M₁.det = M₁ 0 0 * M₁ 1 1 := by
      rw [Matrix.det_fin_two, h01₁]; ring
    rw [← hdm, hdet₁]
  · let U₂ : Matrix (Fin 2) (Fin 2) ℤ := !![(1 : ℤ), 0; 0, -1]
    have hU₂det : U₂.det = -1 := by
      rw [Matrix.det_fin_two]
      simp [U₂]
    have hU₂ : IsUnimodular U₂ := (isUnimodular_iff U₂).mpr (Or.inr hU₂det)
    refine ⟨M₁ * U₂, sacgIso_trans hiso₁ (sacgIso_mul_unimodular M₁ hU₂), ?_, ?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, U₂, h01₁]
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, U₂] using h00₁
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, U₂, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
      omega
    · have h01₂ : (M₁ * U₂) 0 1 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, U₂, h01₁]
      have hdm : (M₁ * U₂).det = (M₁ * U₂) 0 0 * (M₁ * U₂) 1 1 := by
        rw [Matrix.det_fin_two, h01₂]; ring
      rw [← hdm, Matrix.det_mul, hU₂det, mul_neg_one, abs_neg, hdet₁]

/-! ### Loops and Bipartiteness for Lower-Triangular `2 × 2` Matrices -/

/-- Characterization of loops for a lower-triangular `2 × 2` integer Heuberger matrix with
nonnegative diagonal entries. -/
theorem twoByTwo_loop_iff {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) :
    SACGLoop M ↔ M 1 1 = 1 ∨ (M 0 0 = 1 ∧ M 1 1 ∣ M 1 0) ∨
      (M 0 0 = 0 ∧ Int.gcd (M 1 0) (M 1 1) = 1) := by
  rw [sacgLoop_iff_exists_coeff]
  constructor
  · rintro ⟨i, c, hc⟩
    fin_cases i
    · have hc0 : c 0 * M 0 0 = 1 := by simpa [Fin.sum_univ_two, h01] using hc 0
      have hc1 : c 0 * M 1 0 + c 1 * M 1 1 = 0 := by simpa [Fin.sum_univ_two] using hc 1
      have h1 : c 0 = 1 ∧ M 0 0 = 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc0 with ⟨ha, hb⟩ | ⟨_, hb⟩
        · exact ⟨ha, hb⟩
        · omega
      right; left
      refine ⟨h1.2, ⟨-c 1, ?_⟩⟩
      rw [h1.1, one_mul] at hc1
      linarith
    · have hc0 : c 0 * M 0 0 = 0 := by simpa [Fin.sum_univ_two, h01] using hc 0
      have hc1 : c 0 * M 1 0 + c 1 * M 1 1 = 1 := by simpa [Fin.sum_univ_two] using hc 1
      rcases mul_eq_zero.mp hc0 with hc0z | hm0z
      · rw [hc0z, zero_mul, zero_add] at hc1
        left
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc1 with ⟨_, hb⟩ | ⟨_, hb⟩
        · exact hb
        · omega
      · right; right
        refine ⟨hm0z, ?_⟩
        have hg_dvd : ((Int.gcd (M 1 0) (M 1 1) : ℕ) : ℤ) ∣ 1 := by
          rw [← hc1]
          exact dvd_add
            (dvd_mul_of_dvd_right (Int.gcd_dvd_left (a := M 1 0) (b := M 1 1)) (c 0))
            (dvd_mul_of_dvd_right (Int.gcd_dvd_right (a := M 1 0) (b := M 1 1)) (c 1))
        exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp (by simpa using hg_dvd))
  · rintro (h1 | ⟨h1, ⟨q, hq⟩⟩ | ⟨h0, hg⟩)
    · refine ⟨1, ![0, 1], fun k => ?_⟩
      fin_cases k <;> simp [Fin.sum_univ_two, h01, h1]
    · refine ⟨0, ![1, -q], fun k => ?_⟩
      fin_cases k
      · simp [Fin.sum_univ_two, h01, h1]
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one,
          one_mul]
        change M 1 0 + -q * M 1 1 = 0
        rw [hq]; ring
    · refine ⟨1, ![Int.gcdA (M 1 0) (M 1 1), Int.gcdB (M 1 0) (M 1 1)], fun k => ?_⟩
      fin_cases k
      · simp [Fin.sum_univ_two, h01, h0]
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
        change Int.gcdA (M 1 0) (M 1 1) * M 1 0 + Int.gcdB (M 1 0) (M 1 1) * M 1 1 = 1
        have hbez := Int.gcd_eq_gcd_ab (M 1 0) (M 1 1)
        rw [hg, Nat.cast_one] at hbez
        linarith

/-- Characterization of bipartiteness for a lower-triangular `2 × 2` integer Heuberger matrix. -/
theorem twoByTwo_bipartite_iff {M : Matrix (Fin 2) (Fin 2) ℤ} (h01 : M 0 1 = 0) :
    SACGBipartite M ↔ Even (M 0 0 + M 1 0) ∧ Even (M 1 1) := by
  rw [sacgBipartite_iff_even_colSum]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [Fin.sum_univ_two] using h 0
    · simpa [Fin.sum_univ_two, h01] using h 1
  · rintro ⟨h0, h1⟩ j
    fin_cases j
    · simpa [Fin.sum_univ_two] using h0
    · simpa [Fin.sum_univ_two, h01] using h1

/-! ### Degenerate / Divisible 3-Chromatic Cases -/

/-- If a lower-triangular `2 × 2` matrix with nonnegative diagonal entries is loopless and
non-bipartite, and satisfies `y₁₁ = 0`, `y₂₂ = 0`, `gcd(y₁₁, y₂₁, y₂₂) > 1`, or `y₂₂ ∣ y₂₁`,
then its SACG has chromatic number `3`. -/
theorem twoByTwo_chromaticNumber_eq_three_of_case3 {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1)
    (hnl : ¬ SACGLoop M) (hnb : ¬ SACGBipartite M)
    (h3 : M 0 0 = 0 ∨ M 1 1 = 0 ∨
      1 < Nat.gcd (Int.gcd (M 0 0) (M 1 0)) (M 1 1).natAbs ∨ M 1 1 ∣ M 1 0) :
    SACGChromaticNumber M = 3 := by
  apply sacgChromaticNumber_eq_three_of_le_three (by omega) hnb
  have hloop_cond : ¬ (M 1 1 = 1 ∨ (M 0 0 = 1 ∧ M 1 1 ∣ M 1 0) ∨
      (M 0 0 = 0 ∧ Int.gcd (M 1 0) (M 1 1) = 1)) :=
    mt (twoByTwo_loop_iff h01 h00 h11).mpr hnl
  have hsub_zero0 : M 0 0 = 0 → SACGChromaticNumber M ≤ 3 := by
    intro hm0
    let M' : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j => M 1 j
    have hdel : SACGChromaticNumber M = SACGChromaticNumber M' :=
      sacgChromaticNumber_deleteZeroRow M M' 0
        (fun j => by fin_cases j <;> simp [hm0, h01])
        (fun i j => by fin_cases i; rfl)
    rw [hdel]
    have h1r := one_by_r_sacg_chromaticNumber M'
    dsimp only at h1r
    set e : ℕ := Finset.univ.gcd fun j : Fin 2 => (M' 0 j).natAbs
    have he_eq : e = Int.gcd (M 1 0) (M 1 1) := by
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      change (Finset.univ.gcd fun j : Fin 2 => (M' 0 j).natAbs) = _
      rw [huniv, Finset.gcd_insert, Finset.gcd_singleton]
      simp [M', Int.gcd]
      rfl
    have he_ne1 : e ≠ 1 := by
      rw [he_eq]
      intro hg1
      exact hloop_cond (Or.inr (Or.inr ⟨hm0, hg1⟩))
    have hnl' : ¬ SACGLoop M' := mt h1r.1.mp he_ne1
    rcases Nat.even_or_odd e with hev | hodd
    · rw [h1r.2.1 hnl' hev]; norm_num
    · rw [h1r.2.2 hnl' hodd]
  have hsub_dvd : M 1 1 ∣ M 1 0 → SACGChromaticNumber M ≤ 3 := by
    intro hdvd
    by_cases hm0 : M 0 0 = 0
    · exact hsub_zero0 hm0
    · by_cases hm1 : M 1 1 = 0
      · have hm10 : M 1 0 = 0 := zero_dvd_iff.mp (hm1 ▸ hdvd)
        let M' : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j => M 0 j
        have hdel : SACGChromaticNumber M = SACGChromaticNumber M' :=
          sacgChromaticNumber_deleteZeroRow M M' 1
            (fun j => by fin_cases j <;> simp [hm10, hm1])
            (fun i j => by fin_cases i; rfl)
        rw [hdel]
        have h1r := one_by_r_sacg_chromaticNumber M'
        dsimp only at h1r
        set e : ℕ := Finset.univ.gcd fun j : Fin 2 => (M' 0 j).natAbs
        have he_eq : e = (M 0 0).natAbs := by
          have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
          change (Finset.univ.gcd fun j : Fin 2 => (M' 0 j).natAbs) = _
          rw [huniv, Finset.gcd_insert, Finset.gcd_singleton]
          simp [M', h01]
        have he_ne1 : e ≠ 1 := by
          rw [he_eq]
          intro h1
          have hm01 : M 0 0 = 1 := by omega
          exact hloop_cond (Or.inr (Or.inl ⟨hm01, hdvd⟩))
        have hnl' : ¬ SACGLoop M' := mt h1r.1.mp he_ne1
        rcases Nat.even_or_odd e with hev | hodd
        · rw [h1r.2.1 hnl' hev]; norm_num
        · rw [h1r.2.2 hnl' hodd]
      · have hm0_ge2 : 2 ≤ M 0 0 := by
          have hne1 : M 0 0 ≠ 1 := fun h1 => hloop_cond (Or.inr (Or.inl ⟨h1, hdvd⟩))
          omega
        have hm1_ge2 : 2 ≤ M 1 1 := by
          have hne1 : M 1 1 ≠ 1 := fun h1 => hloop_cond (Or.inl h1)
          omega
        rcases hdvd with ⟨q, hq⟩
        have hle : colSpan M ≤ colSpan !![M 0 0, 0; 0, M 1 1] := by
          rw [colSpan_le_iff_2x2]
          constructor
          · rw [mem_colSpan_iff]
            refine ⟨![1, q], fun i => ?_⟩
            fin_cases i
            · simp [Fin.sum_univ_two]
            · simp [Fin.sum_univ_two, hq, mul_comm]
          · rw [mem_colSpan_iff]
            refine ⟨![0, 1], fun i => ?_⟩
            fin_cases i
            · simp [Fin.sum_univ_two, h01]
            · simp [Fin.sum_univ_two]
        exact le_trans (sacgChromaticNumber_le_of_hom (sacgHom_of_colSpan_le hle))
          (diag_sacg_chromaticNumber_le_three hm0_ge2 hm1_ge2)
  rcases h3 with hm0 | hm1 | he | hdvd
  · exact hsub_zero0 hm0
  · by_cases hm0 : M 0 0 = 0
    · exact hsub_zero0 hm0
    · by_cases hm10 : M 1 0 = 0
      · exact hsub_dvd (by rw [hm1, hm10])
      · by_cases h00_1 : M 0 0 = 1
        · set N : ℕ := (M 1 0).natAbs + 1
          have hN : 2 ≤ N := by
            have hpos : 0 < (M 1 0).natAbs := Int.natAbs_pos.mpr hm10
            omega
          let φ : (Fin 2 → ℤ) →+ ZMod N :=
            { toFun := fun v => ((-M 1 0 * v 0 + v 1 : ℤ) : ZMod N)
              map_zero' := by simp
              map_add' := fun u v => by
                simp only [Pi.add_apply]
                push_cast
                ring }
          apply sacgChromaticNumber_le_three_of_zmod_hom hN φ
          · change ((-M 1 0 * M 0 0 + M 1 0 : ℤ) : ZMod N) = 0
            rw [h00_1]; simp
          · change ((-M 1 0 * M 0 1 + M 1 1 : ℤ) : ZMod N) = 0
            rw [h01, hm1]; simp
          · change ((-M 1 0 * 1 + 0 : ℤ) : ZMod N) = 1 ∨
              ((-M 1 0 * 1 + 0 : ℤ) : ZMod N) = -1
            rw [mul_one, add_zero]
            rcases Int.natAbs_eq (M 1 0) with ha | ha
            · left
              have hEq : (-M 1 0 : ℤ) = 1 - (N : ℤ) := by
                have : (N : ℤ) = (M 1 0).natAbs + 1 := by simp [N]
                omega
              rw [hEq]; push_cast; simp
            · right
              have hEq : (-M 1 0 : ℤ) = (N : ℤ) - 1 := by
                have : (N : ℤ) = (M 1 0).natAbs + 1 := by simp [N]
                omega
              rw [hEq]; push_cast; simp
          · left
            change ((-M 1 0 * 0 + 1 : ℤ) : ZMod N) = 1
            simp
        · by_cases h10_1 : (M 1 0).natAbs = 1
          · set N : ℕ := (M 0 0).natAbs + 1
            have hN : 2 ≤ N := by omega
            let φ : (Fin 2 → ℤ) →+ ZMod N :=
              { toFun := fun v => ((M 1 0 * v 0 - M 0 0 * v 1 : ℤ) : ZMod N)
                map_zero' := by simp
                map_add' := fun u v => by
                  simp only [Pi.add_apply]
                  push_cast
                  ring }
            apply sacgChromaticNumber_le_three_of_zmod_hom hN φ
            · change ((M 1 0 * M 0 0 - M 0 0 * M 1 0 : ℤ) : ZMod N) = 0
              have : M 1 0 * M 0 0 - M 0 0 * M 1 0 = 0 := by ring
              rw [this]; simp
            · change ((M 1 0 * M 0 1 - M 0 0 * M 1 1 : ℤ) : ZMod N) = 0
              rw [h01, hm1]; simp
            · change ((M 1 0 * 1 - M 0 0 * 0 : ℤ) : ZMod N) = 1 ∨
                ((M 1 0 * 1 - M 0 0 * 0 : ℤ) : ZMod N) = -1
              rw [mul_one, mul_zero, sub_zero]
              rcases Int.natAbs_eq_iff.mp h10_1 with h1 | h1
              · left; rw [h1]; simp
              · right; rw [h1]; simp
            · left
              change ((M 1 0 * 0 - M 0 0 * 1 : ℤ) : ZMod N) = 1
              rw [mul_zero, mul_one, zero_sub]
              have hEq : (-M 0 0 : ℤ) = 1 - (N : ℤ) := by
                have : (N : ℤ) = (M 0 0).natAbs + 1 := by simp [N]
                omega
              rw [hEq]; push_cast; simp
          · have hm0_ge2 : 2 ≤ M 0 0 := by omega
            have hm10_ge2 : 2 ≤ |M 1 0| := by
              have hne0 : (M 1 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm10
              have : 2 ≤ (M 1 0).natAbs := by omega
              rw [← Int.natCast_natAbs]; exact_mod_cast this
            have hle : colSpan M ≤ colSpan !![M 0 0, 0; 0, |M 1 0|] := by
              rw [colSpan_le_iff_2x2]
              constructor
              · rw [mem_colSpan_iff]
                let s : ℤ := if 0 ≤ M 1 0 then 1 else -1
                refine ⟨![1, s], fun i => ?_⟩
                fin_cases i
                · simp [Fin.sum_univ_two]
                · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
                  by_cases hsign : 0 ≤ M 1 0
                  · simp [s, hsign, abs_of_nonneg hsign]
                  · simp [s, hsign, abs_of_neg (not_le.mp hsign)]
              · rw [mem_colSpan_iff]
                refine ⟨![0, 0], fun i => ?_⟩
                fin_cases i <;> simp [Fin.sum_univ_two, h01, hm1]
            exact le_trans (sacgChromaticNumber_le_of_hom (sacgHom_of_colSpan_le hle))
              (diag_sacg_chromaticNumber_le_three hm0_ge2 hm10_ge2)
  · set e : ℕ := Nat.gcd (Int.gcd (M 0 0) (M 1 0)) (M 1 1).natAbs
    have he2 : (2 : ℤ) ≤ (e : ℤ) := by omega
    have hedvd00 : (e : ℤ) ∣ M 0 0 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
        (Int.gcd_dvd_left (a := M 0 0) (b := M 1 0))
    have hedvd10 : (e : ℤ) ∣ M 1 0 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
        (Int.gcd_dvd_right (a := M 0 0) (b := M 1 0))
    have hedvd11 : (e : ℤ) ∣ M 1 1 :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    rcases hedvd00 with ⟨q00, hq00⟩
    rcases hedvd10 with ⟨q10, hq10⟩
    rcases hedvd11 with ⟨q11, hq11⟩
    have hle : colSpan M ≤ colSpan !![(e : ℤ), 0; 0, (e : ℤ)] := by
      rw [colSpan_le_iff_2x2]
      constructor
      · rw [mem_colSpan_iff]
        refine ⟨![q00, q10], fun i => ?_⟩
        fin_cases i
        · simp [Fin.sum_univ_two, hq00, mul_comm]
        · simp [Fin.sum_univ_two, hq10, mul_comm]
      · rw [mem_colSpan_iff]
        refine ⟨![0, q11], fun i => ?_⟩
        fin_cases i
        · simp [Fin.sum_univ_two, h01]
        · simp [Fin.sum_univ_two, hq11, mul_comm]
    exact le_trans (sacgChromaticNumber_le_of_hom (sacgHom_of_colSpan_le hle))
      (diag_sacg_chromaticNumber_le_three he2 he2)
  · exact hsub_dvd hdvd

/-! ### Coprime Shift and Isomorphism to a Heuberger Circulant -/

/-- Given `y₁₁ > 0` and `gcd(y₁₁, y₂₁, y₂₂) = 1`, there exists `q ∈ ℤ` with
`gcd(y₁₁, y₂₁ + q y₂₂) = 1`. -/
theorem exists_coprime_shift_2x2 {y11 y21 y22 : ℤ} (hy11 : 0 < y11)
    (he : Nat.gcd (Int.gcd y11 y21) y22.natAbs = 1) :
    ∃ q : ℤ, Int.gcd y11 (y21 + q * y22) = 1 := by
  set n : ℕ := y11.natAbs
  have hn0 : n ≠ 0 := by omega
  let S : Finset ℕ := n.primeFactors.filter fun p => ¬ (p ∣ y21.natAbs)
  let qNat : ℕ := ∏ p ∈ S, p
  refine ⟨(qNat : ℤ), ?_⟩
  set g : ℕ := Int.gcd y11 (y21 + (qNat : ℤ) * y22)
  by_contra hg1
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left _ _
  have hg_ne0 : g ≠ 0 := fun h0 => hn0 (zero_dvd_iff.mp (h0 ▸ hg_dvd_n))
  set p : ℕ := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hg1
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpn : p ∣ n := dvd_trans hpg hg_dvd_n
  have hpsum_nat : p ∣ (y21 + (qNat : ℤ) * y22).natAbs :=
    dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpsum : (p : ℤ) ∣ y21 + (qNat : ℤ) * y22 := Int.ofNat_dvd_left.mpr hpsum_nat
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  by_cases hpy : p ∣ y21.natAbs
  · have hpy_int : (p : ℤ) ∣ y21 := Int.ofNat_dvd_left.mpr hpy
    have hpqy : (p : ℤ) ∣ (qNat : ℤ) * y22 := by
      have h := dvd_sub hpsum hpy_int
      simpa using h
    have hpqy_nat : p ∣ qNat * y22.natAbs := by
      have h1 := Int.ofNat_dvd_left.mp hpqy
      simpa [Int.natAbs_mul] using h1
    rcases hp.dvd_mul.mp hpqy_nat with hpq | hpy22
    · have hex : ∀ T : Finset ℕ, p ∣ ∏ r ∈ T, r → ∃ r ∈ T, p ∣ r := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro h1; exact absurd h1 hp.not_dvd_one
        | cons a T ha ih =>
          intro hprod
          rw [Finset.prod_cons] at hprod
          rcases hp.dvd_mul.mp hprod with hpa | hpT
          · exact ⟨a, Finset.mem_cons_self a T, hpa⟩
          · rcases ih hpT with ⟨r, hr, hpr⟩
            exact ⟨r, Finset.mem_cons_of_mem hr, hpr⟩
      rcases hex S hpq with ⟨r, hrS, hpr⟩
      have hr_mem := (Finset.mem_filter.mp hrS).1
      have hr_ndvd := (Finset.mem_filter.mp hrS).2
      have hr_prime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr_mem
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr
      exact hr_ndvd (heq ▸ hpy)
    · have hp_e : p ∣ Nat.gcd (Int.gcd y11 y21) y22.natAbs :=
        Nat.dvd_gcd (Nat.dvd_gcd hpn hpy) hpy22
      rw [he] at hp_e
      exact hp.not_dvd_one hp_e
  · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem, hpy⟩
    have hpq : p ∣ qNat := Finset.dvd_prod_of_mem id hpS
    have hpqy : (p : ℤ) ∣ (qNat : ℤ) * y22 := dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpq) y22
    have hpy_int : (p : ℤ) ∣ y21 := by
      have h := dvd_sub hpsum hpqy
      simpa using h
    exact hpy (Int.ofNat_dvd_left.mp hpy_int)

/-- Helper verifying admissibility of the Heuberger circulant parameters in the non-degenerate
`2 × 2` case. -/
private lemma isHeubergerCirculantParams_twoByTwo {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1)
    (hnl : ¬ SACGLoop M) (hy11 : M 0 0 ≠ 0) (hy22 : M 1 1 ≠ 0) (hndvd : ¬ M 1 1 ∣ M 1 0)
    {q : ℤ} (hq : Int.gcd (M 0 0) (M 1 0 + q * M 1 1) = 1) :
    IsHeubergerCirculantParams (M 0 0 * M 1 1) (-M 1 0 - q * M 1 1) (M 0 0) := by
  rw [isHeubergerCirculantParams_iff]
  have hgab : Int.gcd (-M 1 0 - q * M 1 1) (M 0 0) = 1 := by
    have hneg : -M 1 0 - q * M 1 1 = -(M 1 0 + q * M 1 1) := by ring
    rw [hneg, Int.gcd_comm, Int.gcd_neg]
    exact hq
  refine ⟨?_, mul_ne_zero hy11 hy22, ?_, ?_⟩
  · rw [hgab]; simp
  · intro hdvd
    have hd1 : M 1 1 ∣ -M 1 0 - q * M 1 1 := dvd_trans (dvd_mul_left (M 1 1) (M 0 0)) hdvd
    have hd2 : M 1 1 ∣ -(M 1 0) := by
      have h := dvd_add hd1 (dvd_mul_left (M 1 1) q)
      simpa [sub_eq_add_neg, add_assoc] using h
    exact hndvd (dvd_neg.mp hd2)
  · intro hdvd
    have h11_ne1 : M 1 1 ≠ 1 := fun h1 => hnl ((twoByTwo_loop_iff h01 h00 h11).mpr (Or.inl h1))
    have h11_ge2 : 2 ≤ M 1 1 := by omega
    have h00_pos : 0 < M 0 0 := by omega
    have hle : M 0 0 * M 1 1 ≤ M 0 0 := Int.le_of_dvd h00_pos hdvd
    nlinarith

/-- In the non-degenerate `2 × 2` case, the SACG is isomorphic as a `SimpleGraph` to the
Heuberger circulant `C_{y₁₁ y₂₂}(-y₂₁ - q y₂₂, y₁₁)`. -/
theorem twoByTwo_iso_heubergerCirculant {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1)
    (hnl : ¬ SACGLoop M) (hy11 : M 0 0 ≠ 0) (hy22 : M 1 1 ≠ 0) (hndvd : ¬ M 1 1 ∣ M 1 0)
    {q : ℤ} (hq : Int.gcd (M 0 0) (M 1 0 + q * M 1 1) = 1) :
    Nonempty (sacgSimpleGraph M ≃g
      heubergerCirculant (M 0 0 * M 1 1) (-M 1 0 - q * M 1 1) (M 0 0)) := by
  set n : ℤ := M 0 0 * M 1 1
  set a : ℤ := -M 1 0 - q * M 1 1
  set b : ℤ := M 0 0
  have hpar : IsHeubergerCirculantParams n a b :=
    isHeubergerCirculantParams_twoByTwo h01 h00 h11 hnl hy11 hy22 hndvd hq
  have hn_pos : 0 < n := mul_pos (by omega) (by omega)
  have hn_nat : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (le_of_lt hn_pos)
  have : NeZero n.natAbs := ⟨by omega⟩
  have hgab : Int.gcd a b = 1 := by
    have hneg : a = -(M 1 0 + q * M 1 1) := by dsimp only [a]; ring
    rw [hneg, Int.gcd_comm, Int.gcd_neg]
    exact hq
  let φ : (Fin 2 → ℤ) →+ ZMod n.natAbs :=
    { toFun := fun v => ((a * v 0 + b * v 1 : ℤ) : ZMod n.natAbs)
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply]
        push_cast
        ring }
  have hker : ∀ v ∈ colSpan M, φ v = 0 := by
    have hle : colSpan M ≤ φ.ker := by
      rw [colSpan_le_iff_2x2]
      constructor
      · change ((a * M 0 0 + b * M 1 0 : ℤ) : ZMod n.natAbs) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn_nat]
        refine ⟨-q, ?_⟩
        dsimp only [n, a, b]; ring
      · change ((a * M 0 1 + b * M 1 1 : ℤ) : ZMod n.natAbs) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn_nat]
        refine ⟨1, ?_⟩
        rw [h01]; dsimp only [n, b]; ring
    exact fun v hv => hle hv
  let ψ : SACGGroup M →+ ZMod n.natAbs := QuotientAddGroup.lift (colSpan M) φ hker
  have hψ_mk : ∀ v, ψ (sacgMk M v) = φ v := fun _ => by rw [sacgMk_def]; rfl
  have hsurj : Function.Surjective ψ := by
    intro z
    set u := Int.gcdA a b
    set w := Int.gcdB a b
    have hbez : a * u + b * w = 1 := by
      have h := Int.gcd_eq_gcd_ab a b
      rw [hgab] at h
      exact h.symm
    refine ⟨sacgMk M ![(z.val : ℤ) * u, (z.val : ℤ) * w], ?_⟩
    rw [hψ_mk]
    change ((a * ((z.val : ℤ) * u) + b * ((z.val : ℤ) * w) : ℤ) : ZMod n.natAbs) = z
    have hlin : a * ((z.val : ℤ) * u) + b * ((z.val : ℤ) * w) = (z.val : ℤ) := by
      calc a * ((z.val : ℤ) * u) + b * ((z.val : ℤ) * w)
          = (z.val : ℤ) * (a * u + b * w) := by ring
        _ = (z.val : ℤ) := by rw [hbez, mul_one]
    rw [hlin, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with | H v =>
    have hx' : ((a * v 0 + b * v 1 : ℤ) : ZMod n.natAbs) = 0 := hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn_nat] at hx'
    rcases hx' with ⟨k, hk⟩
    have hb_dvd_av0 : b ∣ a * v 0 := ⟨M 1 1 * k - v 1, by dsimp only [n, b] at hk ⊢; linarith⟩
    have hb_dvd_v0 : b ∣ v 0 := by
      have hcop : Nat.Coprime b.natAbs a.natAbs := by
        rw [Nat.coprime_comm]; exact hgab
      have hd_nat : b.natAbs ∣ a.natAbs * (v 0).natAbs := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hb_dvd_av0
        simpa [Int.natAbs_mul] using h1
      exact Int.natAbs_dvd_natAbs.mp (hcop.dvd_of_dvd_mul_left hd_nat)
    rcases hb_dvd_v0 with ⟨c₀, hc₀⟩
    have hv1 : v 1 = c₀ * M 1 0 + (k + q * c₀) * M 1 1 := by
      have hmul : b * (a * c₀ + v 1) = b * (M 1 1 * k) := by
        calc b * (a * c₀ + v 1) = a * (b * c₀) + b * v 1 := by ring
          _ = a * v 0 + b * v 1 := by rw [← hc₀]
          _ = n * k := hk
          _ = b * (M 1 1 * k) := by dsimp only [n, b]; ring
      have hcancel := mul_left_cancel₀ hy11 hmul
      dsimp only [a] at hcancel
      linarith
    have hv_mem : v ∈ colSpan M := by
      rw [mem_colSpan_iff]
      refine ⟨![c₀, k + q * c₀], fun i => ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h01,
          mul_zero, add_zero]
        dsimp only [b] at hc₀
        linarith
      · simp only [Fin.mk_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact hv1
    exact (QuotientAddGroup.eq_zero_iff v).mpr hv_mem
  let e : SACGGroup M ≃+ ZMod n.natAbs := AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  have he0 : e (sacgMk M (Pi.single 0 1)) = (a : ZMod n.natAbs) := by
    change ψ (sacgMk M (Pi.single 0 1)) = (a : ZMod n.natAbs)
    rw [hψ_mk]; simp [φ]
  have he1 : e (sacgMk M (Pi.single 1 1)) = (b : ZMod n.natAbs) := by
    change ψ (sacgMk M (Pi.single 1 1)) = (b : ZMod n.natAbs)
    rw [hψ_mk]; simp [φ]
  refine ⟨⟨e.toEquiv, ?_⟩⟩
  intro u v
  have hnl' : (0 : SACGGroup M) ∉ sacgGenSet M := (sacgLoop_iff_mem M).not.mp hnl
  rw [sacgSimpleGraph_def, circulantGraph_adj_iff hnl' (sacgGenSet_isSymmetric M),
    sacgGenSet_mem_iff, heubergerCirculant_adj_iff hpar]
  change (e v - e u = (a : ZMod n.natAbs) ∨ e v - e u = -(a : ZMod n.natAbs) ∨
      e v - e u = (b : ZMod n.natAbs) ∨ e v - e u = -(b : ZMod n.natAbs)) ↔
    ∃ i : Fin 2, v - u = sacgMk M (Pi.single i 1) ∨ v - u = -sacgMk M (Pi.single i 1)
  rw [← map_sub]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, Or.inl (e.injective (by rw [h, he0]))⟩
    · exact ⟨0, Or.inr (e.injective (by rw [h, map_neg, he0]))⟩
    · exact ⟨1, Or.inl (e.injective (by rw [h, he1]))⟩
    · exact ⟨1, Or.inr (e.injective (by rw [h, map_neg, he1]))⟩
  · rintro ⟨i, h | h⟩
    · fin_cases i
      · exact Or.inl (by rw [h]; simpa using he0)
      · exact Or.inr (Or.inr (Or.inl (by rw [h]; simpa using he1)))
    · fin_cases i
      · exact Or.inr (Or.inl (by rw [h, map_neg]; simpa using he0))
      · exact Or.inr (Or.inr (Or.inr (by rw [h, map_neg]; simpa using he1)))

/-- In the non-degenerate `2 × 2` case, the parameters `(y₁₁ y₂₂, -y₂₁ - q y₂₂, y₁₁)` form an
admissible Heuberger circulant with the same chromatic number as `M^{SACG}`. -/
theorem twoByTwo_chromaticNumber_eq_circulant {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1)
    (hnl : ¬ SACGLoop M) (hy11 : M 0 0 ≠ 0) (hy22 : M 1 1 ≠ 0) (hndvd : ¬ M 1 1 ∣ M 1 0)
    {q : ℤ} (hq : Int.gcd (M 0 0) (M 1 0 + q * M 1 1) = 1) :
    IsHeubergerCirculantParams (M 0 0 * M 1 1) (-M 1 0 - q * M 1 1) (M 0 0) ∧
      SACGChromaticNumber M =
        (heubergerCirculant (M 0 0 * M 1 1) (-M 1 0 - q * M 1 1) (M 0 0)).chromaticNumber := by
  refine ⟨isHeubergerCirculantParams_twoByTwo h01 h00 h11 hnl hy11 hy22 hndvd hq, ?_⟩
  rcases twoByTwo_iso_heubergerCirculant h01 h00 h11 hnl hy11 hy22 hndvd hq with ⟨iso⟩
  rw [sacgChromaticNumber_eq_simpleGraph hnl, SimpleGraph.chromaticNumber_eq_biInf,
    SimpleGraph.chromaticNumber_eq_biInf]
  congr 1; ext k
  have hcol : (sacgSimpleGraph M).Colorable k ↔
      (heubergerCirculant (M 0 0 * M 1 1) (-M 1 0 - q * M 1 1) (M 0 0)).Colorable k :=
    ⟨fun ⟨C⟩ => ⟨C.comp iso.symm.toHom⟩, fun ⟨C⟩ => ⟨C.comp iso.toHom⟩⟩
  simp [hcol]

/-! ### Combined `2 × 2` Classification Theorem and Determinant Corollaries -/

/-- Complete four-case classification of loops and chromatic numbers for lower-triangular
`2 × 2` integer Heuberger matrices with nonnegative diagonal entries. -/
theorem two_by_two_chromaticNumber {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h01 : M 0 1 = 0) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) :
    ((M 1 1 = 1 ∨ (M 0 0 = 1 ∧ M 1 1 ∣ M 1 0) ∨
        (M 0 0 = 0 ∧ Int.gcd (M 1 0) (M 1 1) = 1)) →
      SACGLoop M ∧ SACGChromaticNumber M = ⊤) ∧
    ((Even (M 0 0 + M 1 0) ∧ Even (M 1 1)) → SACGChromaticNumber M = 2) ∧
    ((¬ SACGLoop M ∧ ¬ SACGBipartite M ∧
        (M 0 0 = 0 ∨ M 1 1 = 0 ∨
          1 < Nat.gcd (Int.gcd (M 0 0) (M 1 0)) (M 1 1).natAbs ∨ M 1 1 ∣ M 1 0)) →
      SACGChromaticNumber M = 3) ∧
    ((¬ SACGLoop M ∧ ¬ SACGBipartite M ∧ M 0 0 ≠ 0 ∧ M 1 1 ≠ 0 ∧
        Nat.gcd (Int.gcd (M 0 0) (M 1 0)) (M 1 1).natAbs = 1 ∧ ¬ M 1 1 ∣ M 1 0) →
      (∃ q : ℤ, Int.gcd (M 0 0) (M 1 0 + q * M 1 1) = 1) ∧
      ∀ q : ℤ, Int.gcd (M 0 0) (M 1 0 + q * M 1 1) = 1 →
        IsHeubergerCirculantParams (M 0 0 * M 1 1) (-M 1 0 - q * M 1 1) (M 0 0) ∧
        SACGChromaticNumber M =
          (heubergerCirculant (M 0 0 * M 1 1) (-M 1 0 - q * M 1 1) (M 0 0)).chromaticNumber) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1
    have hl : SACGLoop M := (twoByTwo_loop_iff h01 h00 h11).mpr h1
    exact ⟨hl, sacgChromaticNumber_eq_top_of_loop hl⟩
  · intro h2
    exact sacgChromaticNumber_eq_two_of_bipartite (by omega) ((twoByTwo_bipartite_iff h01).mpr h2)
  · rintro ⟨hnl, hnb, h3⟩
    exact twoByTwo_chromaticNumber_eq_three_of_case3 h01 h00 h11 hnl hnb h3
  · rintro ⟨hnl, _, hy11, hy22, he, hndvd⟩
    refine ⟨exists_coprime_shift_2x2 (by omega) he, fun q hq =>
      twoByTwo_chromaticNumber_eq_circulant h01 h00 h11 hnl hy11 hy22 hndvd hq⟩

/-- Every loopless `2 × 2` integer matrix whose determinant is divisible by `3` has SACG chromatic
number at most `3`. -/
theorem sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hnl : ¬ SACGLoop M) (h3 : (3 : ℤ) ∣ M.det) :
    SACGChromaticNumber M ≤ 3 := by
  rcases exists_lowerTriangular_iso_2x2 M with ⟨M', hiso, h01, h00, h11, hdet⟩
  rw [sacgChromaticNumber_eq_of_iso hiso]
  have hnl' : ¬ SACGLoop M' := (sacgLoop_iff_of_iso hiso).not.mp hnl
  have h3' : (3 : ℤ) ∣ M' 0 0 * M' 1 1 := by
    rw [← dvd_abs, hdet, dvd_abs]
    exact h3
  by_cases hb : SACGBipartite M'
  · rw [sacgChromaticNumber_eq_two_of_bipartite (by omega) hb]; norm_num
  · by_cases h3c : M' 0 0 = 0 ∨ M' 1 1 = 0 ∨
        1 < Nat.gcd (Int.gcd (M' 0 0) (M' 1 0)) (M' 1 1).natAbs ∨ M' 1 1 ∣ M' 1 0
    · rw [twoByTwo_chromaticNumber_eq_three_of_case3 h01 h00 h11 hnl' hb h3c]
    · push Not at h3c
      rcases h3c with ⟨hy11, hy22, he_le, hndvd⟩
      have he_ne0 : Nat.gcd (Int.gcd (M' 0 0) (M' 1 0)) (M' 1 1).natAbs ≠ 0 := by
        intro h0
        have h1 : (M' 1 1).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
        exact hy22 (Int.natAbs_eq_zero.mp h1)
      have he1 : Nat.gcd (Int.gcd (M' 0 0) (M' 1 0)) (M' 1 1).natAbs = 1 := by omega
      rcases exists_coprime_shift_2x2 (by omega) he1 with ⟨q, hq⟩
      rcases twoByTwo_chromaticNumber_eq_circulant h01 h00 h11 hnl' hy11 hy22 hndvd hq with
        ⟨hpar, hchi⟩
      rw [hchi]
      exact heubergerCirculant_chromaticNumber_le_three_of_three_dvd hpar h3'

/-- Every loopless `2 × 2` integer matrix with `|det M| ≠ 5` has SACG chromatic number at most
`4`. -/
theorem sacgChromaticNumber_twoByTwo_le_four_of_det_ne_five (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hnl : ¬ SACGLoop M) (h5 : M.det.natAbs ≠ 5) :
    SACGChromaticNumber M ≤ 4 := by
  rcases exists_lowerTriangular_iso_2x2 M with ⟨M', hiso, h01, h00, h11, hdet⟩
  rw [sacgChromaticNumber_eq_of_iso hiso]
  have hnl' : ¬ SACGLoop M' := (sacgLoop_iff_of_iso hiso).not.mp hnl
  have h5' : (M' 0 0 * M' 1 1).natAbs ≠ 5 := by
    have hna : (M' 0 0 * M' 1 1).natAbs = M.det.natAbs := by
      have hcast : ((M' 0 0 * M' 1 1).natAbs : ℤ) = (M.det.natAbs : ℤ) := by
        simpa [Int.natCast_natAbs] using hdet
      exact_mod_cast hcast
    rw [hna]
    exact h5
  by_cases hb : SACGBipartite M'
  · rw [sacgChromaticNumber_eq_two_of_bipartite (by omega) hb]; norm_num
  · by_cases h3c : M' 0 0 = 0 ∨ M' 1 1 = 0 ∨
        1 < Nat.gcd (Int.gcd (M' 0 0) (M' 1 0)) (M' 1 1).natAbs ∨ M' 1 1 ∣ M' 1 0
    · rw [twoByTwo_chromaticNumber_eq_three_of_case3 h01 h00 h11 hnl' hb h3c]; norm_num
    · push Not at h3c
      rcases h3c with ⟨hy11, hy22, he_le, hndvd⟩
      have he_ne0 : Nat.gcd (Int.gcd (M' 0 0) (M' 1 0)) (M' 1 1).natAbs ≠ 0 := by
        intro h0
        have h1 : (M' 1 1).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
        exact hy22 (Int.natAbs_eq_zero.mp h1)
      have he1 : Nat.gcd (Int.gcd (M' 0 0) (M' 1 0)) (M' 1 1).natAbs = 1 := by omega
      rcases exists_coprime_shift_2x2 (by omega) he1 with ⟨q, hq⟩
      rcases twoByTwo_chromaticNumber_eq_circulant h01 h00 h11 hnl' hy11 hy22 hndvd hq with
        ⟨hpar, hchi⟩
      rw [hchi]
      exact heubergerCirculant_chromaticNumber_le_four_of_ne_five hpar h5'

/-- Every loopless `2 × 2` integer matrix with a row divisible by `3` has SACG chromatic number
at most `3`. -/
theorem sacgChromaticNumber_twoByTwo_le_three_of_rowDivBy_three (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hnl : ¬ SACGLoop M) (h3 : RowDivBy M 3) :
    SACGChromaticNumber M ≤ 3 := by
  apply sacgChromaticNumber_twoByTwo_le_three_of_three_dvd_det M hnl
  rcases (rowDivBy_iff M 3).mp h3 with ⟨i, hi⟩
  rw [Matrix.det_fin_two]
  fin_cases i
  · exact dvd_sub (dvd_mul_of_dvd_left (hi 0) (M 1 1)) (dvd_mul_of_dvd_left (hi 1) (M 1 0))
  · exact dvd_sub (dvd_mul_of_dvd_right (hi 1) (M 0 0)) (dvd_mul_of_dvd_right (hi 0) (M 0 1))

end

end Papers.arxiv_2511_03028
