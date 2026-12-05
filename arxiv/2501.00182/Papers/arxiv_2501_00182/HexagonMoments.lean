module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.HexagonTransfer

/-!
# Axial and Rotation-Weighted Moments for Odd-`Λ` Hexagonal Tilings

Formalization of the effective diffusion coefficient `hexEffDiffCoeff` and exact closed-form
axial and `60°`-rotation-weighted moments over `hexShifts0 m` for odd dilation `Λ = 2m + 1 ≥ 3`
from the final paragraph of Section 3 of Irina Nizhnik,
*Deterministic diffusion in dynamical systems with a tiled phase space* (`arXiv:2501.00182v1`,
lines 283–284), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `hexEffDiffCoeff`, `hexEffDiffCoeff_def`, `hexEffDiffCoeff_one`, `hexEffDiffCoeff_pos`:
  Exact effective diffusion coefficient
  `D(m) = ((L - 1)(5L³ - 3L² - d(3L - 5))) / (12(L² + d))` for `L = 2m + 1 ≥ 3`
  (`d ∈ {-1, 0, 1}` matching `L mod 3`), specializing to `hexEffDiffCoeff 1 = 2` and strictly
  positive for every `1 ≤ m`.
* `hexShifts0_axial_moments`:
  Exact closed-form linear and quadratic axial sums over `hexShifts0 m`.
* `hexShifts0_rot_weighted_sum`:
  Exact closed-form `60°`-rotation-weighted first moments over `hexShifts0 m` pairing complex
  sector coordinates `(v - u) ∓ (2ω - 1)(u + v)` with `ω^s` and `ω^(5s)`.

## Source correspondence

* Section 3 (final paragraph, lines 283–284): exact moment identities governing deterministic
  diffusion for hexagonal tilings at every odd dilation factor `Λ = 2m + 1 ≥ 3`.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open scoped BigOperators

/-! ### 1. Effective Diffusion Coefficient and Basic Algebra -/

/-- Exact effective diffusion coefficient `D(m)` for odd dilation `Λ = 2m + 1 ≥ 3` on the
6-sector regular hexagonal tiling. -/
def hexEffDiffCoeff (m : ℕ) : ℝ :=
  let L : ℝ := 2 * (m : ℝ) + 1
  let d : ℝ :=
    (if (2 * m + 1) % 3 = 2 then (1 : ℝ) else 0) -
      (if (2 * m + 1) % 3 = 1 then (1 : ℝ) else 0)
  (5 * L ^ 4 - 8 * L ^ 3 + 3 * L ^ 2 - d * (3 * L ^ 2 - 8 * L + 5)) / (12 * (L ^ 2 + d))

theorem hexEffDiffCoeff_def (m : ℕ) :
    hexEffDiffCoeff m =
      let L : ℝ := 2 * (m : ℝ) + 1
      let d : ℝ :=
        (if (2 * m + 1) % 3 = 2 then (1 : ℝ) else 0) -
          (if (2 * m + 1) % 3 = 1 then (1 : ℝ) else 0)
      (5 * L ^ 4 - 8 * L ^ 3 + 3 * L ^ 2 - d * (3 * L ^ 2 - 8 * L + 5)) / (12 * (L ^ 2 + d)) := by
  dsimp [hexEffDiffCoeff]

theorem hexEffDiffCoeff_one : hexEffDiffCoeff 1 = 2 := by
  dsimp [hexEffDiffCoeff]
  norm_num

theorem hexEffDiffCoeff_pos (m : ℕ) (hm : 1 ≤ m) : 0 < hexEffDiffCoeff m := by
  rw [hexEffDiffCoeff_def]
  set L : ℝ := 2 * (m : ℝ) + 1
  set d : ℝ :=
    (if (2 * m + 1) % 3 = 2 then (1 : ℝ) else 0) -
      (if (2 * m + 1) % 3 = 1 then (1 : ℝ) else 0)
  have hL : 3 ≤ L := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [L]; linarith
  have hd_abs : -1 ≤ d ∧ d ≤ 1 := by
    dsimp [d]; split_ifs <;> constructor <;> linarith
  have hden : 0 < 12 * (L ^ 2 + d) := by nlinarith
  have hnum_eq :
      5 * L ^ 4 - 8 * L ^ 3 + 3 * L ^ 2 - d * (3 * L ^ 2 - 8 * L + 5) =
        (L - 1) * (5 * L ^ 3 - 3 * L ^ 2 - d * (3 * L - 5)) := by ring
  have hfac1 : 0 < L - 1 := by linarith
  have hfac2 : 0 < 5 * L ^ 3 - 3 * L ^ 2 - d * (3 * L - 5) := by nlinarith
  change 0 < (5 * L ^ 4 - 8 * L ^ 3 + 3 * L ^ 2 - d * (3 * L ^ 2 - 8 * L + 5)) / (12 * (L ^ 2 + d))
  rw [hnum_eq]
  exact div_pos (mul_pos hfac1 hfac2) hden

private lemma triHeight_sq_C : (triThirdHeight : ℂ) ^ 2 = 1 / 3 := by
  simpa using congrArg ((↑) : ℝ → ℂ) triThirdHeight_sq

private noncomputable def hexD_Omega : ℂ :=
  (1 / 2 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I

private lemma hexD_Omega_sq : hexD_Omega ^ 2 = hexD_Omega - 1 := by
  calc hexD_Omega ^ 2 = (1 / 4 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I +
        (9 / 4 : ℂ) * ((triThirdHeight : ℂ) ^ 2) * (Complex.I ^ 2) := by
          dsimp [hexD_Omega]; ring
    _ = hexD_Omega - 1 := by rw [triHeight_sq_C, Complex.I_sq]; dsimp [hexD_Omega]; ring

private lemma hexD_Omega_pow_three : hexD_Omega ^ 3 = -1 := by
  linear_combination (hexD_Omega + 1) * hexD_Omega_sq

private lemma hexD_Omega_pow_six : hexD_Omega ^ 6 = 1 := by
  linear_combination (hexD_Omega ^ 3 - 1) * hexD_Omega_pow_three

private lemma hexD_Omega_pow_mod_six (n : ℕ) : hexD_Omega ^ n = hexD_Omega ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, hexD_Omega_pow_six, one_pow, one_mul]

private lemma hexD_Omega_pow_eval (n : ℕ) : hexD_Omega ^ n = match n % 6 with
    | 0 => 1 | 1 => hexD_Omega | 2 => hexD_Omega - 1
    | 3 => -1 | 4 => -hexD_Omega | _ => 1 - hexD_Omega := by
  have h4 : hexD_Omega ^ 4 = -hexD_Omega := by linear_combination hexD_Omega * hexD_Omega_pow_three
  have h5 : hexD_Omega ^ 5 = 1 - hexD_Omega := by linear_combination hexD_Omega * h4 - hexD_Omega_sq
  rw [hexD_Omega_pow_mod_six]; have hlt : n % 6 < 6 := Nat.mod_lt n (by omega)
  interval_cases (n % 6) <;> simp [hexD_Omega_sq, hexD_Omega_pow_three, h4, h5]

private lemma starRingEnd_hexD_Omega : (starRingEnd ℂ) hexD_Omega = hexD_Omega ^ 5 := by
  rw [hexD_Omega_pow_eval (n := 5)]; dsimp [hexD_Omega]
  simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma hexD_Omega_fin0 : hexD_Omega ^ ((0 : Fin 6) : ℕ) = 1 := by simp
private lemma hexD_Omega_fin1 : hexD_Omega ^ ((1 : Fin 6) : ℕ) = hexD_Omega := by simp
private lemma hexD_Omega_fin2 : hexD_Omega ^ ((2 : Fin 6) : ℕ) = hexD_Omega - 1 := hexD_Omega_sq
private lemma hexD_Omega_fin3 : hexD_Omega ^ ((3 : Fin 6) : ℕ) = -1 := hexD_Omega_pow_three
private lemma hexD_Omega_fin4 : hexD_Omega ^ ((4 : Fin 6) : ℕ) = -hexD_Omega := by
  simpa using hexD_Omega_pow_eval 4
private lemma hexD_Omega_fin5 : hexD_Omega ^ ((5 : Fin 6) : ℕ) = 1 - hexD_Omega := by
  simpa using hexD_Omega_pow_eval 5

/-! ### 2. Exact Axial and Rotation-Weighted Moments over `hexShifts0 m` -/

private lemma mod_three_neg_flip (a b : ℤ) :
    ((b - a) % 3 = 0 ↔ (a - b) % 3 = 0) ∧ ((b - a) % 3 = 1 ↔ (a - b) % 3 = 2) := by
  constructor <;> constructor <;> intro h <;> omega

private lemma list_sum_map_range_rev {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range (n + 1)).map f).sum =
      ((List.range (n + 1)).map fun a ↦ f (n - a)).sum := by
  have hfin : ∀ (g : ℕ → R), ((List.range (n + 1)).map g).sum = ∑ a ∈ Finset.range (n + 1), g a :=
    fun g ↦ by
      clear f
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih,
          List.map_singleton, List.sum_singleton]
  rw [hfin f, hfin (fun a ↦ f (n - a))]
  exact (Finset.sum_range_reflect f (n + 1)).symm

private lemma list_flatMap_map_sum {α R : Type*} [AddCommMonoid R]
    (l : List ℕ) (g : ℕ → List α) (f : α → R) :
    ((l.flatMap g).map f).sum = (l.map fun d ↦ ((g d).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_range_map_sum_finset {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ d ∈ Finset.range n, f d := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ]

private lemma diagLower_shift_three {R : Type*} [AddCommMonoid R] (d : ℕ)
    (f : ℤ × ℤ × Fin 6 → R) :
    ((hexDiagLower (d + 3)).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; f (uv.1, uv.2, it.2)).sum =
      ((List.range 3).map fun a : ℕ ↦
        let b : ℕ := d + 3 - a
        if ((a : ℤ) - (b : ℤ)) % 3 = 0 then f ((a : ℤ), (b : ℤ), 0)
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then f ((a : ℤ), (b : ℤ) + 1, 2)
        else f ((a : ℤ) + 1, (b : ℤ), 4)).sum +
      ((hexDiagLower d).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; f (uv.1 + 3, uv.2, it.2)).sum := by
  rw [hexDiagLower_def, hexDiagLower_def, List.map_map, List.map_map]
  rw [show d + 3 + 1 = 3 + (d + 1) by omega, List.range_add, List.map_append, List.sum_append]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun a _ ↦ ?_)
    dsimp only [Function.comp_def]
    split_ifs with h0 h1
    · rw [pqToUV_uvToPQ h0]
    · rw [pqToUV_uvToPQ (by omega)]
    · rw [pqToUV_uvToPQ (by omega)]
  · rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a _ ↦ ?_)
    dsimp only [Function.comp_def]
    have hsub : d + 3 - (3 + a) = d - a := by omega
    have hmod : (((3 + a : ℕ) : ℤ) - ((d - a : ℕ) : ℤ)) % 3 =
        ((a : ℤ) - ((d - a : ℕ) : ℤ)) % 3 := by omega
    rw [hsub, hmod]
    split_ifs with h0 h1
    · rw [pqToUV_uvToPQ h0, pqToUV_uvToPQ (by omega)]
      simp only [Nat.cast_add, Nat.cast_ofNat, add_comm (3 : ℤ) (a : ℤ)]
    · rw [pqToUV_uvToPQ (by omega), pqToUV_uvToPQ (by omega)]
      simp only [Nat.cast_add, Nat.cast_ofNat, add_comm (3 : ℤ) (a : ℤ)]
    · rw [pqToUV_uvToPQ (by omega), pqToUV_uvToPQ (by omega)]
      have heq : (((3 + a : ℕ) : ℤ) + 1, ((d - a : ℕ) : ℤ)) =
          ((a : ℤ) + 1 + 3, ((d - a : ℕ) : ℤ)) := by
        ext
        · push_cast; ring
        · rfl
      rw [heq]

private lemma diagUpper_shift_three {R : Type*} [AddCommMonoid R] (d : ℕ)
    (f : ℤ × ℤ × Fin 6 → R) :
    ((hexDiagUpper (d + 3)).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; f (uv.1, uv.2, it.2)).sum =
      ((List.range 3).map fun a : ℕ ↦
        let b : ℕ := d + 3 - a
        if ((a : ℤ) - (b : ℤ)) % 3 = 0 then f ((a : ℤ) + 1, (b : ℤ) + 1, 3)
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then f ((a : ℤ), (b : ℤ) + 1, 1)
        else f ((a : ℤ) + 1, (b : ℤ), 5)).sum +
      ((hexDiagUpper d).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; f (uv.1 + 3, uv.2, it.2)).sum := by
  rw [hexDiagUpper_def, hexDiagUpper_def, List.map_map, List.map_map]
  rw [show d + 3 + 1 = 3 + (d + 1) by omega, List.range_add, List.map_append, List.sum_append]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun a _ ↦ ?_)
    dsimp only [Function.comp_def]
    split_ifs with h0 h1
    · rw [pqToUV_uvToPQ (by omega)]
    · rw [pqToUV_uvToPQ (by omega)]
    · rw [pqToUV_uvToPQ (by omega)]
  · rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a _ ↦ ?_)
    dsimp only [Function.comp_def]
    have hsub : d + 3 - (3 + a) = d - a := by omega
    have hmod : (((3 + a : ℕ) : ℤ) - ((d - a : ℕ) : ℤ)) % 3 =
        ((a : ℤ) - ((d - a : ℕ) : ℤ)) % 3 := by omega
    rw [hsub, hmod]
    split_ifs with h0 h1
    · rw [pqToUV_uvToPQ (by omega), pqToUV_uvToPQ (by omega)]
      have heq : (((3 + a : ℕ) : ℤ) + 1, ((d - a : ℕ) : ℤ) + 1) =
          ((a : ℤ) + 1 + 3, ((d - a : ℕ) : ℤ) + 1) := by
        ext
        · push_cast; ring
        · rfl
      rw [heq]
    · rw [pqToUV_uvToPQ (by omega), pqToUV_uvToPQ (by omega)]
      simp only [Nat.cast_add, Nat.cast_ofNat, add_comm (3 : ℤ) (a : ℤ)]
    · rw [pqToUV_uvToPQ (by omega), pqToUV_uvToPQ (by omega)]
      have heq : (((3 + a : ℕ) : ℤ) + 1, ((d - a : ℕ) : ℤ)) =
          ((a : ℤ) + 1 + 3, ((d - a : ℕ) : ℤ)) := by
        ext
        · push_cast; ring
        · rfl
      rw [heq]

private lemma diagLower_sum_vu_zero (d : ℕ) :
    ((hexDiagLower d).map fun it ↦
      (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1).sum = 0 := by
  rw [hexDiagLower_def, List.map_map]
  let g : ℕ → ℤ := fun a ↦
    let b : ℕ := d - a
    if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (b : ℤ) - (a : ℤ)
    else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then ((b : ℤ) + 1) - (a : ℤ)
    else (b : ℤ) - ((a : ℤ) + 1)
  have hmap : ((List.range (d + 1)).map ((fun it : (ℤ × ℤ) × Fin 6 ↦
      (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1) ∘
        fun a : ℕ ↦ let b : ℕ := d - a
          if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ a b, (0 : Fin 6))
          else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ a (b + 1), 2)
          else (uvToPQ (a + 1) b, 4))) = (List.range (d + 1)).map g := by
    refine List.map_congr_left fun a _ ↦ ?_
    dsimp only [Function.comp_def, g]
    split_ifs with h0 h1
    · rw [pqToUV_uvToPQ h0]
    · rw [pqToUV_uvToPQ (by omega)]
    · rw [pqToUV_uvToPQ (by omega)]
  rw [hmap]
  have hrev : ∀ a ∈ List.range (d + 1), g (d - a) = -g a := fun a ha ↦ by
    rw [List.mem_range, Nat.lt_succ_iff] at ha
    have hsub : d - (d - a) = a := Nat.sub_sub_self ha
    dsimp only [g]; rw [hsub]
    obtain ⟨hm0, hm1⟩ := mod_three_neg_flip (a : ℤ) ((d - a : ℕ) : ℤ)
    split_ifs with h0 h1 h2 h3 <;> omega
  have hsum_neg : ((List.range (d + 1)).map g).sum = -((List.range (d + 1)).map g).sum := by
    conv_lhs => rw [list_sum_map_range_rev d g]
    have hcongr : (List.range (d + 1)).map (fun a ↦ g (d - a)) =
        (List.range (d + 1)).map (fun a ↦ -g a) := List.map_congr_left hrev
    rw [hcongr]
    induction (List.range (d + 1)) with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  omega

private lemma diagUpper_sum_vu_zero (d : ℕ) :
    ((hexDiagUpper d).map fun it ↦
      (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1).sum = 0 := by
  rw [hexDiagUpper_def, List.map_map]
  let g : ℕ → ℤ := fun a ↦
    let b : ℕ := d - a
    if ((a : ℤ) - (b : ℤ)) % 3 = 0 then ((b : ℤ) + 1) - ((a : ℤ) + 1)
    else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then ((b : ℤ) + 1) - (a : ℤ)
    else (b : ℤ) - ((a : ℤ) + 1)
  have hmap : ((List.range (d + 1)).map ((fun it : (ℤ × ℤ) × Fin 6 ↦
      (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1) ∘
        fun a : ℕ ↦ let b : ℕ := d - a
          if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ (a + 1) (b + 1), (3 : Fin 6))
          else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ a (b + 1), 1)
          else (uvToPQ (a + 1) b, 5))) = (List.range (d + 1)).map g := by
    refine List.map_congr_left fun a _ ↦ ?_
    dsimp only [Function.comp_def, g]
    split_ifs with h0 h1
    · rw [pqToUV_uvToPQ (by omega)]
    · rw [pqToUV_uvToPQ (by omega)]
    · rw [pqToUV_uvToPQ (by omega)]
  rw [hmap]
  have hrev : ∀ a ∈ List.range (d + 1), g (d - a) = -g a := fun a ha ↦ by
    rw [List.mem_range, Nat.lt_succ_iff] at ha
    have hsub : d - (d - a) = a := Nat.sub_sub_self ha
    dsimp only [g]; rw [hsub]
    obtain ⟨hm0, hm1⟩ := mod_three_neg_flip (a : ℤ) ((d - a : ℕ) : ℤ)
    split_ifs with h0 h1 h2 h3 <;> omega
  have hsum_neg : ((List.range (d + 1)).map g).sum = -((List.range (d + 1)).map g).sum := by
    conv_lhs => rw [list_sum_map_range_rev d g]
    have hcongr : (List.range (d + 1)).map (fun a ↦ g (d - a)) =
        (List.range (d + 1)).map (fun a ↦ -g a) := List.map_congr_left hrev
    rw [hcongr]
    induction (List.range (d + 1)) with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  omega

private lemma diagLower_shift_three_head {R : Type*} [AddCommMonoid R] (k : ℕ)
    (f : ℤ × ℤ × Fin 6 → R) :
    ((List.range 3).map fun a : ℕ ↦
        let b : ℕ := k + 3 - a
        if ((a : ℤ) - (b : ℤ)) % 3 = 0 then f ((a : ℤ), (b : ℤ), 0)
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then f ((a : ℤ), (b : ℤ) + 1, 2)
        else f ((a : ℤ) + 1, (b : ℤ), 4)).sum =
      if k % 3 = 0 then
        f (0, (k : ℤ) + 3, 0) + f (2, (k : ℤ) + 2, 4) + f (2, (k : ℤ) + 2, 2)
      else if k % 3 = 1 then
        f (1, (k : ℤ) + 3, 4) + f (1, (k : ℤ) + 3, 2) + f (2, (k : ℤ) + 1, 0)
      else
        f (0, (k : ℤ) + 4, 2) + f (1, (k : ℤ) + 2, 0) + f (3, (k : ℤ) + 1, 4) := by
  have hk0 : ((k + 3 - 0 : ℕ) : ℤ) = (k : ℤ) + 3 := by omega
  have hk1 : ((k + 3 - 1 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
  have hk2 : ((k + 3 - 2 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_nil, List.map_singleton,
    List.sum_append, List.sum_nil, List.sum_singleton, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  rw [hk0, hk1, hk2]
  have hk11 : ((k : ℤ) + 1 + 1) = (k : ℤ) + 2 := by ring
  have hk21 : ((k : ℤ) + 2 + 1) = (k : ℤ) + 3 := by ring
  have hk31 : ((k : ℤ) + 3 + 1) = (k : ℤ) + 4 := by ring
  have hm : k % 3 < 3 := Nat.mod_lt k (by decide)
  interval_cases h : k % 3
  · have r0 : (0 - ((k : ℤ) + 3)) % 3 = 0 := by omega
    have r1 : (1 - ((k : ℤ) + 2)) % 3 = 2 := by omega
    have r2 : (2 - ((k : ℤ) + 1)) % 3 = 1 := by omega
    rw [r0, r1, r2]; norm_num only; simp only [↓reduceIte, hk11, add_assoc]
  · have r0 : (0 - ((k : ℤ) + 3)) % 3 = 2 := by omega
    have r1 : (1 - ((k : ℤ) + 2)) % 3 = 1 := by omega
    have r2 : (2 - ((k : ℤ) + 1)) % 3 = 0 := by omega
    rw [r0, r1, r2]; norm_num only; simp only [↓reduceIte, hk21, add_assoc]
  · have r0 : (0 - ((k : ℤ) + 3)) % 3 = 1 := by omega
    have r1 : (1 - ((k : ℤ) + 2)) % 3 = 0 := by omega
    have r2 : (2 - ((k : ℤ) + 1)) % 3 = 2 := by omega
    rw [r0, r1, r2]; norm_num only; simp only [↓reduceIte, hk31, add_assoc]

private lemma diagUpper_shift_three_head {R : Type*} [AddCommMonoid R] (k : ℕ)
    (f : ℤ × ℤ × Fin 6 → R) :
    ((List.range 3).map fun a : ℕ ↦
        let b : ℕ := k + 3 - a
        if ((a : ℤ) - (b : ℤ)) % 3 = 0 then f ((a : ℤ) + 1, (b : ℤ) + 1, 3)
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then f ((a : ℤ), (b : ℤ) + 1, 1)
        else f ((a : ℤ) + 1, (b : ℤ), 5)).sum =
      if k % 3 = 0 then
        f (1, (k : ℤ) + 4, 3) + f (2, (k : ℤ) + 2, 5) + f (2, (k : ℤ) + 2, 1)
      else if k % 3 = 1 then
        f (1, (k : ℤ) + 3, 5) + f (1, (k : ℤ) + 3, 1) + f (3, (k : ℤ) + 2, 3)
      else
        f (0, (k : ℤ) + 4, 1) + f (2, (k : ℤ) + 3, 3) + f (3, (k : ℤ) + 1, 5) := by
  have hk0 : ((k + 3 - 0 : ℕ) : ℤ) = (k : ℤ) + 3 := by omega
  have hk1 : ((k + 3 - 1 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
  have hk2 : ((k + 3 - 2 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_nil, List.map_singleton,
    List.sum_append, List.sum_nil, List.sum_singleton, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  rw [hk0, hk1, hk2]
  have hk11 : ((k : ℤ) + 1 + 1) = (k : ℤ) + 2 := by ring
  have hk21 : ((k : ℤ) + 2 + 1) = (k : ℤ) + 3 := by ring
  have hk31 : ((k : ℤ) + 3 + 1) = (k : ℤ) + 4 := by ring
  have hm : k % 3 < 3 := Nat.mod_lt k (by decide)
  interval_cases h : k % 3
  · have r0 : (0 - ((k : ℤ) + 3)) % 3 = 0 := by omega
    have r1 : (1 - ((k : ℤ) + 2)) % 3 = 2 := by omega
    have r2 : (2 - ((k : ℤ) + 1)) % 3 = 1 := by omega
    rw [r0, r1, r2]; norm_num only; simp only [↓reduceIte, hk31, hk11, add_assoc]
  · have r0 : (0 - ((k : ℤ) + 3)) % 3 = 2 := by omega
    have r1 : (1 - ((k : ℤ) + 2)) % 3 = 1 := by omega
    have r2 : (2 - ((k : ℤ) + 1)) % 3 = 0 := by omega
    rw [r0, r1, r2]; norm_num only; simp only [↓reduceIte, hk21, hk11, add_assoc]
  · have r0 : (0 - ((k : ℤ) + 3)) % 3 = 1 := by omega
    have r1 : (1 - ((k : ℤ) + 2)) % 3 = 0 := by omega
    have r2 : (2 - ((k : ℤ) + 1)) % 3 = 2 := by omega
    rw [r0, r1, r2]; norm_num only; simp only [↓reduceIte, hk31, hk21, add_assoc]

private lemma diagLower_base_eval {R : Type*} [AddCommMonoid R] (f : ℤ × ℤ × Fin 6 → R) :
    ((hexDiagLower 0).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; f (uv.1, uv.2, it.2)).sum = f (0, 0, 0) ∧
    ((hexDiagLower 1).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; f (uv.1, uv.2, it.2)).sum =
      f (1, 1, 4) + f (1, 1, 2) ∧
    ((hexDiagLower 2).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; f (uv.1, uv.2, it.2)).sum =
      f (0, 3, 2) + f (1, 1, 0) + f (3, 0, 4) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hexDiagLower_def, List.range_succ, List.range_zero, List.map_append, List.map_nil,
      List.map_singleton, List.sum_append, List.sum_nil, List.sum_singleton, zero_add]
    norm_num only; simp only [↓reduceIte]
    rw [pqToUV_uvToPQ (by decide)]
  · simp only [hexDiagLower_def, List.range_succ, List.range_zero, List.map_append, List.map_nil,
      List.map_singleton, List.sum_append, List.sum_nil, List.sum_singleton, zero_add]
    norm_num only; simp only [↓reduceIte]
    rw [pqToUV_uvToPQ (by decide)]
  · simp only [hexDiagLower_def, List.range_succ, List.range_zero, List.map_append, List.map_nil,
      List.map_singleton, List.sum_append, List.sum_nil, List.sum_singleton, zero_add]
    norm_num only; simp only [↓reduceIte]
    rw [pqToUV_uvToPQ (by decide), pqToUV_uvToPQ (by decide), pqToUV_uvToPQ (by decide)]

private lemma diagUpper_base_eval {R : Type*} [AddCommMonoid R] (f : ℤ × ℤ × Fin 6 → R) :
    ((hexDiagUpper 0).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; f (uv.1, uv.2, it.2)).sum = f (1, 1, 3) ∧
    ((hexDiagUpper 1).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; f (uv.1, uv.2, it.2)).sum =
      f (1, 1, 5) + f (1, 1, 1) ∧
    ((hexDiagUpper 2).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; f (uv.1, uv.2, it.2)).sum =
      f (0, 3, 1) + f (2, 2, 3) + f (3, 0, 5) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hexDiagUpper_def, List.range_succ, List.range_zero, List.map_append, List.map_nil,
      List.map_singleton, List.sum_append, List.sum_nil, List.sum_singleton, zero_add]
    norm_num only; simp only [↓reduceIte]
    rw [pqToUV_uvToPQ (by decide)]
  · simp only [hexDiagUpper_def, List.range_succ, List.range_zero, List.map_append, List.map_nil,
      List.map_singleton, List.sum_append, List.sum_nil, List.sum_singleton, zero_add]
    norm_num only; simp only [↓reduceIte]
    rw [pqToUV_uvToPQ (by decide)]
  · simp only [hexDiagUpper_def, List.range_succ, List.range_zero, List.map_append, List.map_nil,
      List.map_singleton, List.sum_append, List.sum_nil, List.sum_singleton, zero_add]
    norm_num only; simp only [↓reduceIte]
    rw [pqToUV_uvToPQ (by decide), pqToUV_uvToPQ (by decide), pqToUV_uvToPQ (by decide)]

private lemma diagLower_sum_uv (d : ℕ) :
    3 * ((hexDiagLower d).map fun it ↦
      (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum =
      3 * ((d : ℤ) + 1) ^ 2 - (d : ℤ) -
        (if d % 3 = 0 then (3 : ℤ) else if d % 3 = 1 then -1 else 1) := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · have hb := diagLower_base_eval (fun uvs : ℤ × ℤ × Fin 6 ↦ uvs.1 + uvs.2.1)
      dsimp only at hb
      interval_cases n
      · rw [show (fun it : (ℤ × ℤ) × Fin 6 ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; uv.1 + uv.2 from rfl, hb.1]; norm_num
      · rw [show (fun it : (ℤ × ℤ) × Fin 6 ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; uv.1 + uv.2 from rfl, hb.2.1]; norm_num
      · rw [show (fun it : (ℤ × ℤ) × Fin 6 ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; uv.1 + uv.2 from rfl, hb.2.2]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hk := ih k (by omega)
      have hsh := diagLower_shift_three k (fun uvs : ℤ × ℤ × Fin 6 ↦ uvs.1 + uvs.2.1)
      have hhd := diagLower_shift_three_head k (fun uvs : ℤ × ℤ × Fin 6 ↦ uvs.1 + uvs.2.1)
      have hlen : (hexDiagLower k).length = k + 1 := by simp [hexDiagLower_def]
      have hsplit : ((hexDiagLower k).map fun it ↦
          let uv := pqToUV it.1.1 it.1.2; (uv.1 + 3) + uv.2).sum =
          ((hexDiagLower k).map fun it ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum + 3 * ((k : ℤ) + 1) := by
        have hadd : ∀ l : List ((ℤ × ℤ) × Fin 6),
            (l.map fun it ↦ (pqToUV it.1.1 it.1.2).1 + 3 + (pqToUV it.1.1 it.1.2).2).sum =
            (l.map fun it ↦ (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum +
              3 * (l.length : ℤ) := fun l ↦ by
          induction l with
          | nil => simp
          | cons x xs ihl => simp [ihl]; ring
        simpa [hlen] using hadd (hexDiagLower k)
      dsimp only at hsh hhd
      rw [show (fun it : (ℤ × ℤ) × Fin 6 ↦
          (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; uv.1 + uv.2 from rfl]
      rw [hsh, hhd, hsplit]
      have hrem3 : (k + 3) % 3 = k % 3 := by omega
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3 <;>
        (simp only [hrem3] at hk ⊢; norm_num only at hk ⊢;
         simp only [↓reduceIte] at hk ⊢; push_cast; linear_combination hk)

private lemma diagUpper_sum_uv (d : ℕ) :
    3 * ((hexDiagUpper d).map fun it ↦
      (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum =
      3 * ((d : ℤ) + 1) ^ 2 + (d : ℤ) +
        (if d % 3 = 0 then (3 : ℤ) else if d % 3 = 1 then -1 else 1) := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · have hb := diagUpper_base_eval (fun uvs : ℤ × ℤ × Fin 6 ↦ uvs.1 + uvs.2.1)
      dsimp only at hb
      interval_cases n
      · rw [show (fun it : (ℤ × ℤ) × Fin 6 ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; uv.1 + uv.2 from rfl, hb.1]; norm_num
      · rw [show (fun it : (ℤ × ℤ) × Fin 6 ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; uv.1 + uv.2 from rfl, hb.2.1]; norm_num
      · rw [show (fun it : (ℤ × ℤ) × Fin 6 ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; uv.1 + uv.2 from rfl, hb.2.2]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hk := ih k (by omega)
      have hsh := diagUpper_shift_three k (fun uvs : ℤ × ℤ × Fin 6 ↦ uvs.1 + uvs.2.1)
      have hhd := diagUpper_shift_three_head k (fun uvs : ℤ × ℤ × Fin 6 ↦ uvs.1 + uvs.2.1)
      have hlen : (hexDiagUpper k).length = k + 1 := by simp [hexDiagUpper_def]
      have hsplit : ((hexDiagUpper k).map fun it ↦
          let uv := pqToUV it.1.1 it.1.2; (uv.1 + 3) + uv.2).sum =
          ((hexDiagUpper k).map fun it ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum + 3 * ((k : ℤ) + 1) := by
        have hadd : ∀ l : List ((ℤ × ℤ) × Fin 6),
            (l.map fun it ↦ (pqToUV it.1.1 it.1.2).1 + 3 + (pqToUV it.1.1 it.1.2).2).sum =
            (l.map fun it ↦ (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum +
              3 * (l.length : ℤ) := fun l ↦ by
          induction l with
          | nil => simp
          | cons x xs ihl => simp [ihl]; ring
        simpa [hlen] using hadd (hexDiagUpper k)
      dsimp only at hsh hhd
      rw [show (fun it : (ℤ × ℤ) × Fin 6 ↦
          (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; uv.1 + uv.2 from rfl]
      rw [hsh, hhd, hsplit]
      have hrem3 : (k + 3) % 3 = k % 3 := by omega
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3 <;>
        (simp only [hrem3] at hk ⊢; norm_num only at hk ⊢;
         simp only [↓reduceIte] at hk ⊢; push_cast; linear_combination hk)

private lemma diagLower_sum_quad (d : ℕ) :
    6 * ((hexDiagLower d).map fun it ↦
      let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum =
      5 * (d : ℤ) ^ 3 + 12 * (d : ℤ) ^ 2 +
        (if d % 3 = 0 then (3 : ℤ) else 15) * (d : ℤ) +
        (if d % 3 = 0 then (0 : ℤ) else if d % 3 = 1 then 4 else 8) := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · have hb := diagLower_base_eval (fun uvs : ℤ × ℤ × Fin 6 ↦
        uvs.1 ^ 2 + uvs.1 * uvs.2.1 + uvs.2.1 ^ 2)
      dsimp only at hb
      interval_cases n
      · rw [hb.1]; norm_num
      · rw [hb.2.1]; norm_num
      · rw [hb.2.2]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hk := ih k (by omega)
      have hsh := diagLower_shift_three k (fun uvs : ℤ × ℤ × Fin 6 ↦
        uvs.1 ^ 2 + uvs.1 * uvs.2.1 + uvs.2.1 ^ 2)
      have hhd := diagLower_shift_three_head k (fun uvs : ℤ × ℤ × Fin 6 ↦
        uvs.1 ^ 2 + uvs.1 * uvs.2.1 + uvs.2.1 ^ 2)
      have hlen : (hexDiagLower k).length = k + 1 := by simp [hexDiagLower_def]
      have hvu := diagLower_sum_vu_zero k
      have huv := diagLower_sum_uv k
      have hsum_2uv : 2 * ((hexDiagLower k).map fun it ↦
          2 * (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum =
          3 * ((hexDiagLower k).map fun it ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum := by
        have hlin : ∀ l : List ((ℤ × ℤ) × Fin 6),
            2 * (l.map fun it ↦ 2 * (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum =
            3 * (l.map fun it ↦ (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum -
              (l.map fun it ↦ (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1).sum :=
          fun l ↦ by
            induction l with
            | nil => simp
            | cons x xs ihl =>
              simp only [List.map_cons, List.sum_cons]; linear_combination ihl
        rw [hlin, hvu, sub_zero]
      have hsplit : ((hexDiagLower k).map fun it ↦
          let uv := pqToUV it.1.1 it.1.2; (uv.1 + 3) ^ 2 + (uv.1 + 3) * uv.2 + uv.2 ^ 2).sum =
          ((hexDiagLower k).map fun it ↦
            let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum +
          3 * ((hexDiagLower k).map fun it ↦
            2 * (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum + 9 * ((k : ℤ) + 1) := by
        have hexp : ∀ l : List ((ℤ × ℤ) × Fin 6),
            (l.map fun it ↦
              let uv := pqToUV it.1.1 it.1.2; (uv.1 + 3) ^ 2 + (uv.1 + 3) * uv.2 + uv.2 ^ 2).sum =
            (l.map fun it ↦
              let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum +
            3 * (l.map fun it ↦
              2 * (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum + 9 * (l.length : ℤ) :=
          fun l ↦ by
            induction l with
            | nil => simp
            | cons x xs ihl => simp [ihl]; ring
        simpa [hlen] using hexp (hexDiagLower k)
      dsimp only at hsh hhd
      rw [hsh, hhd, hsplit]
      have hrem3 : (k + 3) % 3 = k % 3 := by omega
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      have h63 : 6 * (3 * ((hexDiagLower k).map fun it ↦
          2 * (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum) =
          9 * (3 * ((hexDiagLower k).map fun it ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum) := by linarith
      interval_cases hmod : k % 3 <;>
        (simp only [hrem3] at hk huv ⊢; norm_num only at hk huv ⊢;
         simp only [↓reduceIte] at hk huv ⊢; push_cast;
         linear_combination hk + 9 * huv + h63)

private lemma diagUpper_sum_quad (d : ℕ) :
    6 * ((hexDiagUpper d).map fun it ↦
      let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum =
      5 * (d : ℤ) ^ 3 + 18 * (d : ℤ) ^ 2 +
        (if d % 3 = 1 then (15 : ℤ) else 27) * (d : ℤ) +
        (if d % 3 = 0 then (18 : ℤ) else if d % 3 = 1 then -2 else 14) := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · have hb := diagUpper_base_eval (fun uvs : ℤ × ℤ × Fin 6 ↦
        uvs.1 ^ 2 + uvs.1 * uvs.2.1 + uvs.2.1 ^ 2)
      dsimp only at hb
      interval_cases n
      · rw [hb.1]; norm_num
      · rw [hb.2.1]; norm_num
      · rw [hb.2.2]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hk := ih k (by omega)
      have hsh := diagUpper_shift_three k (fun uvs : ℤ × ℤ × Fin 6 ↦
        uvs.1 ^ 2 + uvs.1 * uvs.2.1 + uvs.2.1 ^ 2)
      have hhd := diagUpper_shift_three_head k (fun uvs : ℤ × ℤ × Fin 6 ↦
        uvs.1 ^ 2 + uvs.1 * uvs.2.1 + uvs.2.1 ^ 2)
      have hlen : (hexDiagUpper k).length = k + 1 := by simp [hexDiagUpper_def]
      have hvu := diagUpper_sum_vu_zero k
      have huv := diagUpper_sum_uv k
      have hsum_2uv : 2 * ((hexDiagUpper k).map fun it ↦
          2 * (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum =
          3 * ((hexDiagUpper k).map fun it ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum := by
        have hlin : ∀ l : List ((ℤ × ℤ) × Fin 6),
            2 * (l.map fun it ↦ 2 * (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum =
            3 * (l.map fun it ↦ (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum -
              (l.map fun it ↦ (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1).sum :=
          fun l ↦ by
            induction l with
            | nil => simp
            | cons x xs ihl =>
              simp only [List.map_cons, List.sum_cons]; linear_combination ihl
        rw [hlin, hvu, sub_zero]
      have hsplit : ((hexDiagUpper k).map fun it ↦
          let uv := pqToUV it.1.1 it.1.2; (uv.1 + 3) ^ 2 + (uv.1 + 3) * uv.2 + uv.2 ^ 2).sum =
          ((hexDiagUpper k).map fun it ↦
            let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum +
          3 * ((hexDiagUpper k).map fun it ↦
            2 * (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum + 9 * ((k : ℤ) + 1) := by
        have hexp : ∀ l : List ((ℤ × ℤ) × Fin 6),
            (l.map fun it ↦
              let uv := pqToUV it.1.1 it.1.2; (uv.1 + 3) ^ 2 + (uv.1 + 3) * uv.2 + uv.2 ^ 2).sum =
            (l.map fun it ↦
              let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum +
            3 * (l.map fun it ↦
              2 * (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum + 9 * (l.length : ℤ) :=
          fun l ↦ by
            induction l with
            | nil => simp
            | cons x xs ihl => simp [ihl]; ring
        simpa [hlen] using hexp (hexDiagUpper k)
      dsimp only at hsh hhd
      rw [hsh, hhd, hsplit]
      have hrem3 : (k + 3) % 3 = k % 3 := by omega
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      have h63 : 6 * (3 * ((hexDiagUpper k).map fun it ↦
          2 * (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum) =
          9 * (3 * ((hexDiagUpper k).map fun it ↦
            (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum) := by linarith
      interval_cases hmod : k % 3 <;>
        (simp only [hrem3] at hk huv ⊢; norm_num only at hk huv ⊢;
         simp only [↓reduceIte] at hk huv ⊢; push_cast;
         linear_combination hk + 9 * huv + h63)

/-- Exact axial linear and quadratic moments over `hexShifts0 m` for odd `Λ = 2m + 1`. -/
theorem hexShifts0_axial_moments (m : ℕ) :
    let L : ℤ := 2 * (m : ℤ) + 1
    let d : ℤ :=
      (if (2 * m + 1) % 3 = 2 then 1 else 0) - (if (2 * m + 1) % 3 = 1 then 1 else 0)
    ((hexShifts0 m).map fun it ↦
      (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1).sum = 0 ∧
    3 * ((hexShifts0 m).map fun it ↦
      (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum = 2 * (L ^ 3 + d) ∧
    12 * ((hexShifts0 m).map fun it ↦
      let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum =
      5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d := by
  have hsum_vu_all : ∀ n : ℕ,
      (((List.range n).flatMap hexDiagLower).map fun it ↦
        (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1).sum = 0 ∧
      (((List.range n).flatMap hexDiagUpper).map fun it ↦
        (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1).sum = 0 := fun n ↦ by
    simp only [list_flatMap_map_sum, list_range_map_sum_finset]
    exact ⟨Finset.sum_eq_zero fun d _ ↦ diagLower_sum_vu_zero d,
           Finset.sum_eq_zero fun d _ ↦ diagUpper_sum_vu_zero d⟩
  have hsum_L_uv : ∀ n : ℕ,
      3 * (((List.range n).flatMap hexDiagLower).map fun it ↦
        (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum =
        (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) + 2) +
          (if n % 3 = 1 then 2 * (n : ℤ) - 2 else 2 * (n : ℤ)) := fun n ↦ by
    simp only [list_flatMap_map_sum, list_range_map_sum_finset]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, diagLower_sum_uv]
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3
      · have h1 : (k + 1) % 3 = 1 := by omega
        simp only [h1, ↓reduceIte]; push_cast; ring
      · have h1 : ¬ (k + 1) % 3 = 1 := by omega
        simp only [h1, ↓reduceIte]; push_cast; ring
      · have h1 : ¬ (k + 1) % 3 = 1 := by omega
        simp only [h1, ↓reduceIte]; push_cast; ring
  have hsum_U_uv : ∀ n : ℕ,
      3 * (((List.range n).flatMap hexDiagUpper).map fun it ↦
        (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum =
        (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) + 3) +
          4 * (n : ℤ) + (if n % 3 = 1 then (2 : ℤ) else 0) := fun n ↦ by
    simp only [list_flatMap_map_sum, list_range_map_sum_finset]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, diagUpper_sum_uv]
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3
      · have h1 : (k + 1) % 3 = 1 := by omega
        simp only [h1, ↓reduceIte]; push_cast; ring
      · have h1 : ¬ (k + 1) % 3 = 1 := by omega
        simp only [h1, ↓reduceIte]; push_cast; ring
      · have h1 : ¬ (k + 1) % 3 = 1 := by omega
        simp only [h1, ↓reduceIte]; push_cast; ring
  have hsum_L_q : ∀ n : ℕ,
      24 * (((List.range n).flatMap hexDiagLower).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum =
        5 * (n : ℤ) ^ 4 + 6 * (n : ℤ) ^ 3 + 3 * (n : ℤ) ^ 2 +
          (if n % 3 = 0 then (18 : ℤ) else if n % 3 = 1 then -14 else 2) * (n : ℤ) := fun n ↦ by
    simp only [list_flatMap_map_sum, list_range_map_sum_finset]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih,
        show 24 * ((hexDiagLower k).map fun it ↦
          let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum =
          4 * (6 * ((hexDiagLower k).map fun it ↦
            let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum) by ring,
        diagLower_sum_quad]
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3
      · have h1 : (k + 1) % 3 = 1 := by omega
        simp only [h1]; norm_num only; simp only [↓reduceIte]; push_cast; ring
      · have h1 : (k + 1) % 3 = 2 := by omega
        simp only [h1]; norm_num only; simp only [↓reduceIte]; push_cast; ring
      · have h1 : (k + 1) % 3 = 0 := by omega
        simp only [h1, ↓reduceIte]; push_cast; ring
  have hsum_U_q : ∀ n : ℕ,
      24 * (((List.range n).flatMap hexDiagUpper).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum =
        5 * (n : ℤ) ^ 4 + 14 * (n : ℤ) ^ 3 + 15 * (n : ℤ) ^ 2 +
          (if n % 3 = 0 then (6 : ℤ) else if n % 3 = 1 then 22 else -10) * (n : ℤ) +
          (if n % 3 = 0 then (0 : ℤ) else if n % 3 = 1 then 16 else -16) := fun n ↦ by
    simp only [list_flatMap_map_sum, list_range_map_sum_finset]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih,
        show 24 * ((hexDiagUpper k).map fun it ↦
          let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum =
          4 * (6 * ((hexDiagUpper k).map fun it ↦
            let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum) by ring,
        diagUpper_sum_quad]
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3
      · have h1 : (k + 1) % 3 = 1 := by omega
        simp only [h1, ↓reduceIte]; norm_num only; push_cast; ring
      · have h1 : (k + 1) % 3 = 2 := by omega
        simp only [h1, ↓reduceIte]; norm_num only; push_cast; ring
      · have h1 : (k + 1) % 3 = 0 := by omega
        simp only [h1, ↓reduceIte]; push_cast; ring
  have hm3 : (2 * m + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
  dsimp only; rw [hexShifts0_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.sum_append, (hsum_vu_all _).1, (hsum_vu_all _).2, add_zero]
  · rw [List.map_append, List.sum_append, mul_add, hsum_L_uv, hsum_U_uv]
    interval_cases hmod : (2 * m + 1) % 3
    · have hu1 : ¬ (2 * m) % 3 = 1 := by omega
      simp only [hu1, ↓reduceIte]; push_cast; ring
    · have hu1 : ¬ (2 * m) % 3 = 1 := by omega
      simp only [hu1, ↓reduceIte]; push_cast; ring
    · have hu0 : (2 * m) % 3 = 1 := by omega
      simp only [hu0, ↓reduceIte]; push_cast; ring
  · refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
    rw [List.map_append, List.sum_append, mul_add, mul_add]
    have hL24 := hsum_L_q (2 * m + 1)
    have hU24 := hsum_U_q (2 * m)
    dsimp only at hL24 hU24
    have hLU :
        2 * (12 * ((List.map (fun it ↦
          (pqToUV it.1.1 it.1.2).1 ^ 2 + (pqToUV it.1.1 it.1.2).1 * (pqToUV it.1.1 it.1.2).2 +
            (pqToUV it.1.1 it.1.2).2 ^ 2)
          ((List.range (2 * m + 1)).flatMap hexDiagLower)).sum)) =
        24 * ((List.map (fun it ↦
          let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2)
          ((List.range (2 * m + 1)).flatMap hexDiagLower)).sum) := by ring
    have hUU :
        2 * (12 * ((List.map (fun it ↦
          (pqToUV it.1.1 it.1.2).1 ^ 2 + (pqToUV it.1.1 it.1.2).1 * (pqToUV it.1.1 it.1.2).2 +
            (pqToUV it.1.1 it.1.2).2 ^ 2)
          ((List.range (2 * m)).flatMap hexDiagUpper)).sum)) =
        24 * ((List.map (fun it ↦
          let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2)
          ((List.range (2 * m)).flatMap hexDiagUpper)).sum) := by ring
    rw [hLU, hUU, hL24, hU24]
    interval_cases hmod : (2 * m + 1) % 3
    · have hu0 : (2 * m) % 3 = 2 := by omega
      simp only [hu0, ↓reduceIte]; norm_num only; push_cast; ring
    · have hu0 : (2 * m) % 3 = 0 := by omega
      simp only [hu0, ↓reduceIte]; norm_num only; push_cast; ring
    · have hu0 : (2 * m) % 3 = 1 := by omega
      simp only [hu0, ↓reduceIte]; norm_num only; push_cast; ring

private lemma diagLower_sum_omega (d : ℕ) :
    ((hexDiagLower d).map fun it ↦ hexD_Omega ^ it.2.val).sum =
      if d % 3 = 0 then (1 : ℂ) else if d % 3 = 1 then -1 else 0 := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · have hb := diagLower_base_eval (fun uvs : ℤ × ℤ × Fin 6 ↦ hexD_Omega ^ uvs.2.2.val)
      dsimp only at hb
      have heq : (fun it : (ℤ × ℤ) × Fin 6 ↦ hexD_Omega ^ it.2.val) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; hexD_Omega ^ it.2.val := rfl
      rw [heq]
      interval_cases n
      · rw [hb.1, hexD_Omega_fin0]; simp
      · rw [hb.2.1, hexD_Omega_fin4, hexD_Omega_fin2]; norm_num only; simp only [↓reduceIte]; ring
      · rw [hb.2.2, hexD_Omega_fin2, hexD_Omega_fin0, hexD_Omega_fin4]
        norm_num only; simp only [↓reduceIte]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hk := ih k (by omega)
      have hsh := diagLower_shift_three k (fun uvs : ℤ × ℤ × Fin 6 ↦ hexD_Omega ^ uvs.2.2.val)
      have hhd := diagLower_shift_three_head k (fun uvs : ℤ × ℤ × Fin 6 ↦ hexD_Omega ^ uvs.2.2.val)
      dsimp only at hsh hhd
      rw [show (fun it : (ℤ × ℤ) × Fin 6 ↦ hexD_Omega ^ it.2.val) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; hexD_Omega ^ it.2.val from rfl, hsh, hhd]
      have hhd0 : hexD_Omega ^ (0 : Fin 6).val + hexD_Omega ^ (4 : Fin 6).val +
          hexD_Omega ^ (2 : Fin 6).val = 0 := by
        rw [hexD_Omega_fin0, hexD_Omega_fin4, hexD_Omega_fin2]; ring
      have htail : ((hexDiagLower k).map fun it ↦ hexD_Omega ^ it.2.val).sum =
          if k % 3 = 0 then (1 : ℂ) else if k % 3 = 1 then -1 else 0 := hk
      have hrem3 : (k + 3) % 3 = k % 3 := by omega
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3
      · simp only [hrem3, ↓reduceIte, hhd0, zero_add, htail]
      · simp only [hrem3]; norm_num only; simp only [↓reduceIte]
        rw [show hexD_Omega ^ (4 : Fin 6).val + hexD_Omega ^ (2 : Fin 6).val +
            hexD_Omega ^ (0 : Fin 6).val = 0 by linear_combination hhd0, zero_add, htail]
        simp
      · simp only [hrem3]; norm_num only; simp only [↓reduceIte]
        rw [show hexD_Omega ^ (2 : Fin 6).val + hexD_Omega ^ (0 : Fin 6).val +
            hexD_Omega ^ (4 : Fin 6).val = 0 by linear_combination hhd0, zero_add, htail]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private lemma diagUpper_sum_omega (d : ℕ) :
    ((hexDiagUpper d).map fun it ↦ hexD_Omega ^ it.2.val).sum =
      if d % 3 = 0 then (-1 : ℂ) else if d % 3 = 1 then 1 else 0 := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · have hb := diagUpper_base_eval (fun uvs : ℤ × ℤ × Fin 6 ↦ hexD_Omega ^ uvs.2.2.val)
      dsimp only at hb
      have heq : (fun it : (ℤ × ℤ) × Fin 6 ↦ hexD_Omega ^ it.2.val) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; hexD_Omega ^ it.2.val := rfl
      rw [heq]
      interval_cases n
      · rw [hb.1, hexD_Omega_fin3]; simp
      · rw [hb.2.1, hexD_Omega_fin5, hexD_Omega_fin1]; norm_num only; simp only [↓reduceIte]; ring
      · rw [hb.2.2, hexD_Omega_fin1, hexD_Omega_fin3, hexD_Omega_fin5]
        norm_num only; simp only [↓reduceIte]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hk := ih k (by omega)
      have hsh := diagUpper_shift_three k (fun uvs : ℤ × ℤ × Fin 6 ↦ hexD_Omega ^ uvs.2.2.val)
      have hhd := diagUpper_shift_three_head k (fun uvs : ℤ × ℤ × Fin 6 ↦ hexD_Omega ^ uvs.2.2.val)
      dsimp only at hsh hhd
      rw [show (fun it : (ℤ × ℤ) × Fin 6 ↦ hexD_Omega ^ it.2.val) =
          fun it ↦ let uv := pqToUV it.1.1 it.1.2; hexD_Omega ^ it.2.val from rfl, hsh, hhd]
      have hhd0 : hexD_Omega ^ (3 : Fin 6).val + hexD_Omega ^ (5 : Fin 6).val +
          hexD_Omega ^ (1 : Fin 6).val = 0 := by
        rw [hexD_Omega_fin3, hexD_Omega_fin5, hexD_Omega_fin1]; ring
      have htail : ((hexDiagUpper k).map fun it ↦ hexD_Omega ^ it.2.val).sum =
          if k % 3 = 0 then (-1 : ℂ) else if k % 3 = 1 then 1 else 0 := hk
      have hrem3 : (k + 3) % 3 = k % 3 := by omega
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3
      · simp only [hrem3, ↓reduceIte, hhd0, zero_add, htail]
      · simp only [hrem3]; norm_num only; simp only [↓reduceIte]
        rw [show hexD_Omega ^ (5 : Fin 6).val + hexD_Omega ^ (1 : Fin 6).val +
            hexD_Omega ^ (3 : Fin 6).val = 0 by linear_combination hhd0, zero_add, htail]
        simp
      · simp only [hrem3]; norm_num only; simp only [↓reduceIte]
        rw [show hexD_Omega ^ (1 : Fin 6).val + hexD_Omega ^ (3 : Fin 6).val +
            hexD_Omega ^ (5 : Fin 6).val = 0 by linear_combination hhd0, zero_add, htail]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private noncomputable def hexRotElem (uvs : ℤ × ℤ × Fin 6) : ℂ :=
  hexD_Omega ^ uvs.2.2.val *
    (((uvs.2.1 - uvs.1 : ℤ) : ℂ) - (2 * hexD_Omega - 1) * ((uvs.1 + uvs.2.1 : ℤ) : ℂ))

private lemma hexRotElem_I_mul_shift3 (u v : ℤ) (s : Fin 6) :
    Complex.I * hexRotElem (u + 3, v, s) =
      Complex.I * hexRotElem (u, v, s) +
        (triThirdHeight : ℂ) * (12 - 6 * hexD_Omega) * hexD_Omega ^ s.val := by
  have h2w : 2 * hexD_Omega - 1 = 3 * (triThirdHeight : ℂ) * Complex.I := by
    dsimp [hexD_Omega]; ring
  have hItri : -3 * Complex.I = (triThirdHeight : ℂ) * (3 - 6 * hexD_Omega) := by
    rw [show (3 - 6 * hexD_Omega : ℂ) = -3 * (2 * hexD_Omega - 1) by ring, h2w]
    linear_combination 9 * Complex.I * triHeight_sq_C
  have hstep : Complex.I * (-(3 : ℂ) - 3 * (2 * hexD_Omega - 1)) =
      (triThirdHeight : ℂ) * (12 - 6 * hexD_Omega) := by
    calc Complex.I * (-(3 : ℂ) - 3 * (2 * hexD_Omega - 1))
        = (-3 * Complex.I) - 3 * (Complex.I * (2 * hexD_Omega - 1)) := by ring
      _ = (triThirdHeight : ℂ) * (3 - 6 * hexD_Omega) -
            3 * (Complex.I * (3 * (triThirdHeight : ℂ) * Complex.I)) := by rw [hItri, h2w]
      _ = (triThirdHeight : ℂ) * (3 - 6 * hexD_Omega) -
            9 * (triThirdHeight : ℂ) * Complex.I ^ 2 := by ring
      _ = (triThirdHeight : ℂ) * (12 - 6 * hexD_Omega) := by rw [Complex.I_sq]; ring
  dsimp [hexRotElem]
  push_cast
  calc Complex.I * (hexD_Omega ^ s.val *
          (((v : ℂ) - ((u : ℂ) + 3)) - (2 * hexD_Omega - 1) * (((u : ℂ) + 3) + (v : ℂ))))
      = Complex.I * (hexD_Omega ^ s.val *
          (((v : ℂ) - (u : ℂ)) - (2 * hexD_Omega - 1) * ((u : ℂ) + (v : ℂ)))) +
        (Complex.I * (-(3 : ℂ) - 3 * (2 * hexD_Omega - 1))) * hexD_Omega ^ s.val := by ring
    _ = Complex.I * (hexD_Omega ^ s.val *
          (((v : ℂ) - (u : ℂ)) - (2 * hexD_Omega - 1) * ((u : ℂ) + (v : ℂ)))) +
        (triThirdHeight : ℂ) * (12 - 6 * hexD_Omega) * hexD_Omega ^ s.val := by rw [hstep]

private lemma hexRotElem_I_mul_expr (u v : ℤ) (s : Fin 6) :
    Complex.I * hexRotElem (u, v, s) =
      (triThirdHeight : ℂ) * hexD_Omega ^ s.val *
        ((2 * hexD_Omega - 1) * ((v : ℂ) - (u : ℂ)) + 3 * ((u : ℂ) + (v : ℂ))) := by
  have h2w : 2 * hexD_Omega - 1 = 3 * (triThirdHeight : ℂ) * Complex.I := by
    dsimp [hexD_Omega]; ring
  have hI : Complex.I = (triThirdHeight : ℂ) * (2 * hexD_Omega - 1) := by
    rw [h2w]; linear_combination -3 * Complex.I * triHeight_sq_C
  have hI_sq_w : Complex.I * (2 * hexD_Omega - 1) = -3 * (triThirdHeight : ℂ) := by
    rw [h2w, show Complex.I * (3 * (triThirdHeight : ℂ) * Complex.I) =
      3 * (triThirdHeight : ℂ) * Complex.I ^ 2 by ring, Complex.I_sq]; ring
  dsimp [hexRotElem]
  calc Complex.I * (hexD_Omega ^ s.val *
          (((v - u : ℤ) : ℂ) - (2 * hexD_Omega - 1) * ((u + v : ℤ) : ℂ)))
      = hexD_Omega ^ s.val *
          ((Complex.I * ((v : ℂ) - (u : ℂ))) -
            (Complex.I * (2 * hexD_Omega - 1)) * ((u : ℂ) + (v : ℂ))) := by
          push_cast; ring
    _ = hexD_Omega ^ s.val *
          (((triThirdHeight : ℂ) * (2 * hexD_Omega - 1) * ((v : ℂ) - (u : ℂ))) -
            (-3 * (triThirdHeight : ℂ)) * ((u : ℂ) + (v : ℂ))) := by
          rw [hI_sq_w]; conv_lhs => rw [hI]
    _ = (triThirdHeight : ℂ) * hexD_Omega ^ s.val *
          ((2 * hexD_Omega - 1) * ((v : ℂ) - (u : ℂ)) + 3 * ((u : ℂ) + (v : ℂ))) := by ring

private lemma diagLower_sum_rot (d : ℕ) :
    Complex.I * ((hexDiagLower d).map fun it ↦
      let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum =
      (triThirdHeight : ℂ) *
        (if d % 3 = 0 then (2 : ℂ) * (d : ℂ)
         else if d % 3 = 1 then -4 * (d : ℂ) - 2
         else -4 * (d : ℂ) - 4) := by
  have hstep : ∀ (x : ℤ × ℤ × Fin 6),
      Complex.I * hexRotElem (x.1 + 3, x.2.1, x.2.2) =
        Complex.I * hexRotElem x +
          (triThirdHeight : ℂ) * (12 - 6 * hexD_Omega) * hexD_Omega ^ x.2.2.val :=
    fun ⟨u, v, s⟩ ↦ hexRotElem_I_mul_shift3 u v s
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · have hb := diagLower_base_eval (fun uvs ↦ hexRotElem uvs)
      dsimp only at hb
      interval_cases n
      · rw [hb.1]; simp [hexRotElem]
      · rw [hb.2.1, mul_add, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr,
          hexD_Omega_fin4, hexD_Omega_fin2]
        norm_num only; simp only [↓reduceIte]; ring
      · rw [hb.2.2, mul_add, mul_add, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr,
          hexRotElem_I_mul_expr, hexD_Omega_fin2, hexD_Omega_fin0, hexD_Omega_fin4]
        norm_num only; simp only [↓reduceIte]
        linear_combination (triThirdHeight : ℂ) * (12 * hexD_Omega_sq)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hk := ih k (by omega)
      have hsh := diagLower_shift_three k hexRotElem
      have hhd := diagLower_shift_three_head k hexRotElem
      have hom := diagLower_sum_omega k
      have hsplit : Complex.I * ((hexDiagLower k).map fun it ↦
          let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1 + 3, uv.2, it.2)).sum =
          Complex.I * ((hexDiagLower k).map fun it ↦
            let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum +
          (triThirdHeight : ℂ) * (12 - 6 * hexD_Omega) *
            ((hexDiagLower k).map fun it ↦ hexD_Omega ^ it.2.val).sum := by
        have hlist : ∀ l : List ((ℤ × ℤ) × Fin 6),
            Complex.I * (l.map fun it ↦
              let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1 + 3, uv.2, it.2)).sum =
            Complex.I * (l.map fun it ↦
              let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum +
            (triThirdHeight : ℂ) * (12 - 6 * hexD_Omega) *
              (l.map fun it ↦ hexD_Omega ^ it.2.val).sum := fun l ↦ by
          induction l with
          | nil => simp
          | cons x xs ihl =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            rw [hstep ((pqToUV x.1.1 x.1.2).1, (pqToUV x.1.1 x.1.2).2, x.2), ihl]; ring
        exact hlist (hexDiagLower k)
      dsimp only at hsh hhd
      rw [hsh, hhd, mul_add, hsplit, hk, hom]
      have hrem3 : (k + 3) % 3 = k % 3 := by omega
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3
      · simp only [hrem3]; norm_num only; simp only [↓reduceIte]
        rw [mul_add, mul_add, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr,
          hexD_Omega_fin0, hexD_Omega_fin4, hexD_Omega_fin2]
        push_cast; ring
      · simp only [hrem3]; norm_num only; simp only [↓reduceIte]
        rw [mul_add, mul_add, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr,
          hexD_Omega_fin4, hexD_Omega_fin2, hexD_Omega_fin0]
        push_cast; ring
      · simp only [hrem3]; norm_num only; simp only [↓reduceIte]
        rw [mul_add, mul_add, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr,
          hexD_Omega_fin2, hexD_Omega_fin0, hexD_Omega_fin4]
        push_cast; linear_combination (triThirdHeight : ℂ) * (12 * hexD_Omega_sq)

private lemma diagUpper_sum_rot (d : ℕ) :
    Complex.I * ((hexDiagUpper d).map fun it ↦
      let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum =
      (triThirdHeight : ℂ) *
        (if d % 3 = 0 then (-4 : ℂ) * (d : ℂ) - 6
         else if d % 3 = 1 then 2 * (d : ℂ) + 4
         else -4 * (d : ℂ) - 4) := by
  have hstep : ∀ (x : ℤ × ℤ × Fin 6),
      Complex.I * hexRotElem (x.1 + 3, x.2.1, x.2.2) =
        Complex.I * hexRotElem x +
          (triThirdHeight : ℂ) * (12 - 6 * hexD_Omega) * hexD_Omega ^ x.2.2.val :=
    fun ⟨u, v, s⟩ ↦ hexRotElem_I_mul_shift3 u v s
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · have hb := diagUpper_base_eval (fun uvs ↦ hexRotElem uvs)
      dsimp only at hb
      interval_cases n
      · rw [hb.1, hexRotElem_I_mul_expr, hexD_Omega_fin3]
        norm_num only; simp only [↓reduceIte]; ring
      · rw [hb.2.1, mul_add, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr,
          hexD_Omega_fin5, hexD_Omega_fin1]
        norm_num only; simp only [↓reduceIte]; ring
      · rw [hb.2.2, mul_add, mul_add, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr,
          hexRotElem_I_mul_expr, hexD_Omega_fin1, hexD_Omega_fin3, hexD_Omega_fin5]
        norm_num only; simp only [↓reduceIte]
        linear_combination (triThirdHeight : ℂ) * (12 * hexD_Omega_sq)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hk := ih k (by omega)
      have hsh := diagUpper_shift_three k hexRotElem
      have hhd := diagUpper_shift_three_head k hexRotElem
      have hom := diagUpper_sum_omega k
      have hsplit : Complex.I * ((hexDiagUpper k).map fun it ↦
          let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1 + 3, uv.2, it.2)).sum =
          Complex.I * ((hexDiagUpper k).map fun it ↦
            let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum +
          (triThirdHeight : ℂ) * (12 - 6 * hexD_Omega) *
            ((hexDiagUpper k).map fun it ↦ hexD_Omega ^ it.2.val).sum := by
        have hlist : ∀ l : List ((ℤ × ℤ) × Fin 6),
            Complex.I * (l.map fun it ↦
              let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1 + 3, uv.2, it.2)).sum =
            Complex.I * (l.map fun it ↦
              let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum +
            (triThirdHeight : ℂ) * (12 - 6 * hexD_Omega) *
              (l.map fun it ↦ hexD_Omega ^ it.2.val).sum := fun l ↦ by
          induction l with
          | nil => simp
          | cons x xs ihl =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            rw [hstep ((pqToUV x.1.1 x.1.2).1, (pqToUV x.1.1 x.1.2).2, x.2), ihl]; ring
        exact hlist (hexDiagUpper k)
      dsimp only at hsh hhd
      rw [hsh, hhd, mul_add, hsplit, hk, hom]
      have hrem3 : (k + 3) % 3 = k % 3 := by omega
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3
      · simp only [hrem3]; norm_num only; simp only [↓reduceIte]
        rw [mul_add, mul_add, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr,
          hexD_Omega_fin3, hexD_Omega_fin5, hexD_Omega_fin1]
        push_cast; ring
      · simp only [hrem3]; norm_num only; simp only [↓reduceIte]
        rw [mul_add, mul_add, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr,
          hexD_Omega_fin5, hexD_Omega_fin1, hexD_Omega_fin3]
        push_cast; ring
      · simp only [hrem3]; norm_num only; simp only [↓reduceIte]
        rw [mul_add, mul_add, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr, hexRotElem_I_mul_expr,
          hexD_Omega_fin1, hexD_Omega_fin3, hexD_Omega_fin5]
        push_cast; linear_combination (triThirdHeight : ℂ) * (12 * hexD_Omega_sq)

/-- Exact closed-form `60°`-rotation-weighted first moments over `hexShifts0 m` pairing the
complex sector coordinates `(v - u) ∓ (2ω - 1)(u + v)` with `ω^s` and `ω^(5s)`. -/
theorem hexShifts0_rot_weighted_sum (m : ℕ) :
    let L : ℂ := 2 * (m : ℂ) + 1
    let d : ℂ :=
      (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
        (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0)
    let ω : ℂ := (1 / 2 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I
    Complex.I * ((hexShifts0 m).map fun it ↦
      let uv := pqToUV it.1.1 it.1.2
      ω ^ it.2.val * (((uv.2 - uv.1 : ℤ) : ℂ) - (2 * ω - 1) * ((uv.1 + uv.2 : ℤ) : ℂ))).sum =
      -(2 : ℂ) * L * (L + d) * (triThirdHeight : ℂ) ∧
    Complex.I * ((hexShifts0 m).map fun it ↦
      let uv := pqToUV it.1.1 it.1.2
      ω ^ (5 * it.2.val) *
        (((uv.2 - uv.1 : ℤ) : ℂ) + (2 * ω - 1) * ((uv.1 + uv.2 : ℤ) : ℂ))).sum =
      (2 : ℂ) * L * (L + d) * (triThirdHeight : ℂ) := by
  have hsum_L : ∀ n : ℕ,
      Complex.I * (((List.range n).flatMap hexDiagLower).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum =
      (triThirdHeight : ℂ) * (-(n : ℂ) ^ 2 +
        (if n % 3 = 0 then (-3 : ℂ) else if n % 3 = 1 then 1 else -1) * (n : ℂ)) := fun n ↦ by
    simp only [list_flatMap_map_sum, list_range_map_sum_finset, Finset.mul_sum]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, diagLower_sum_rot]
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3
      · have h1 : (k + 1) % 3 = 1 := by omega
        simp only [h1]; norm_num only; simp only [↓reduceIte]; push_cast; ring
      · have h1 : (k + 1) % 3 = 2 := by omega
        simp only [h1]; norm_num only; simp only [↓reduceIte]; push_cast; ring
      · have h1 : (k + 1) % 3 = 0 := by omega
        simp only [h1, ↓reduceIte]; push_cast; ring
  have hsum_U : ∀ n : ℕ,
      Complex.I * (((List.range n).flatMap hexDiagUpper).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum =
      (triThirdHeight : ℂ) * (-(n : ℂ) ^ 2 +
        (if n % 3 = 0 then (-1 : ℂ) else if n % 3 = 1 then -3 else 1) * (n : ℂ) +
        (if n % 3 = 0 then (0 : ℂ) else if n % 3 = 1 then -2 else 2)) := fun n ↦ by
    simp only [list_flatMap_map_sum, list_range_map_sum_finset, Finset.mul_sum]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, diagUpper_sum_rot]
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hmod : k % 3
      · have h1 : (k + 1) % 3 = 1 := by omega
        simp only [h1]; norm_num only; simp only [↓reduceIte]; push_cast; ring
      · have h1 : (k + 1) % 3 = 2 := by omega
        simp only [h1]; norm_num only; simp only [↓reduceIte]; push_cast; ring
      · have h1 : (k + 1) % 3 = 0 := by omega
        simp only [h1, ↓reduceIte]; push_cast; ring
  have hfirst : Complex.I * ((hexShifts0 m).map fun it ↦
      let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum =
      -(2 : ℂ) * (2 * (m : ℂ) + 1) *
        ((2 * (m : ℂ) + 1) +
          ((if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
            (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0))) * (triThirdHeight : ℂ) := by
    rw [hexShifts0_def, List.map_append, List.sum_append, mul_add, hsum_L, hsum_U]
    have hm3 : (2 * m + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases hmod : (2 * m + 1) % 3
    · have hu0 : (2 * m) % 3 = 2 := by omega
      simp only [hu0, ↓reduceIte]; norm_num only; push_cast; ring
    · have hu0 : (2 * m) % 3 = 0 := by omega
      simp only [hu0, ↓reduceIte]; norm_num only; push_cast; ring
    · have hu0 : (2 * m) % 3 = 1 := by omega
      simp only [hu0, ↓reduceIte]; norm_num only; push_cast; ring
  have hconj_step : ∀ x : (ℤ × ℤ) × Fin 6,
      (starRingEnd ℂ) (let uv := pqToUV x.1.1 x.1.2; hexRotElem (uv.1, uv.2, x.2)) =
        let uv := pqToUV x.1.1 x.1.2
        hexD_Omega ^ (5 * x.2.val) *
          (((uv.2 - uv.1 : ℤ) : ℂ) + (2 * hexD_Omega - 1) * ((uv.1 + uv.2 : ℤ) : ℂ)) := by
    intro x
    dsimp [hexRotElem]
    have h2w : (starRingEnd ℂ) (2 * hexD_Omega - 1) = -(2 * hexD_Omega - 1) := by
      simp only [map_sub, map_mul, map_ofNat, map_one, starRingEnd_hexD_Omega]
      rw [show hexD_Omega ^ 5 = 1 - hexD_Omega from hexD_Omega_fin5]; ring
    simp only [map_mul, map_pow, map_sub, map_intCast, starRingEnd_hexD_Omega, h2w, ← pow_mul]
    ring
  have hconj : ((starRingEnd ℂ) (Complex.I * ((hexShifts0 m).map fun it ↦
      let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum)) =
      -Complex.I * ((hexShifts0 m).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2
        hexD_Omega ^ (5 * it.2.val) *
          (((uv.2 - uv.1 : ℤ) : ℂ) + (2 * hexD_Omega - 1) * ((uv.1 + uv.2 : ℤ) : ℂ))).sum := by
    have hst : ∀ l : List ((ℤ × ℤ) × Fin 6),
        (starRingEnd ℂ) (l.map fun it ↦
          let uv := pqToUV it.1.1 it.1.2; hexRotElem (uv.1, uv.2, it.2)).sum =
        (l.map fun it ↦
          let uv := pqToUV it.1.1 it.1.2
          hexD_Omega ^ (5 * it.2.val) *
            (((uv.2 - uv.1 : ℤ) : ℂ) + (2 * hexD_Omega - 1) * ((uv.1 + uv.2 : ℤ) : ℂ))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, map_add, ih, hconj_step]
    rw [map_mul, Complex.conj_I, hst]
  have hconj_rhs :
      (starRingEnd ℂ) (-(2 : ℂ) * (2 * (m : ℂ) + 1) *
        ((2 * (m : ℂ) + 1) +
          ((if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
            (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0))) * (triThirdHeight : ℂ)) =
      -(2 : ℂ) * (2 * (m : ℂ) + 1) *
        ((2 * (m : ℂ) + 1) +
          ((if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
            (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0))) * (triThirdHeight : ℂ) := by
    split_ifs <;> simp only [map_mul, map_neg, map_add, map_sub, map_one, map_ofNat,
      map_natCast, Complex.conj_ofReal, sub_zero, zero_sub, add_zero]
  dsimp only
  have hfirst' :
      Complex.I * ((hexShifts0 m).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2
        hexD_Omega ^ it.2.val *
          (((uv.2 - uv.1 : ℤ) : ℂ) - (2 * hexD_Omega - 1) * ((uv.1 + uv.2 : ℤ) : ℂ))).sum =
      -(2 : ℂ) * (2 * (m : ℂ) + 1) *
        ((2 * (m : ℂ) + 1) +
          ((if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
            (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0))) * (triThirdHeight : ℂ) := hfirst
  refine ⟨hfirst', ?_⟩
  have h2 := congrArg (starRingEnd ℂ) hfirst
  rw [hconj, hconj_rhs] at h2
  have h2' :
      Complex.I * ((hexShifts0 m).map fun it ↦
        let uv := pqToUV it.1.1 it.1.2
        hexD_Omega ^ (5 * it.2.val) *
          (((uv.2 - uv.1 : ℤ) : ℂ) + (2 * hexD_Omega - 1) * ((uv.1 + uv.2 : ℤ) : ℂ))).sum =
      (2 : ℂ) * (2 * (m : ℂ) + 1) *
        ((2 * (m : ℂ) + 1) +
          ((if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
            (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0))) * (triThirdHeight : ℂ) := by
    linear_combination -h2
  exact h2'

end Papers.arxiv_2501_00182

end
