module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043 (v3), https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02043.RealArrangement

import Papers.arxiv_2509_02043.TypeBBasic
import Papers.arxiv_2509_02043.TypeBDiff
import Papers.arxiv_2509_02043.TypeCSingle
import Papers.arxiv_2509_02043.TypeCPairDiff
import Papers.arxiv_2509_02043.TypeCPairSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intersection Posets of Type B and Type C Shi Arrangements (Corollary 1.10)

Formalizes Corollary 1.10 of Akihiro Higashitani, Masato Konoike,
Norihiro Nakashima, and Satoshi Ono, *Characteristic quasi-polynomials of deletions of Shi
arrangements of type C and type D* (`arXiv:2509.02043v3`), proving that for `m ≥ 3`, the
intersection posets of the real Shi arrangements of type B and type C are not isomorphic as
posets, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.charPolySet_restrictAffine_shiTypeBReal_diffHyp_zero`,
  `charPolySet_restrictAffine_shiTypeCReal_exists`: characteristic polynomials of the
  restricted arrangements via Athanasiadis's finite-field theorem.
- `Papers.arxiv_2509_02043.not_nonempty_orderIso_setAffineFlat_shiTypeB_shiTypeC`:
  non-isomorphism of the type B and type C Shi intersection posets for `m ≥ 3` (Corollary 1.10).

## Source correspondence

- `main_ver2.tex` lines 318–323 and lines 1792–1800: Corollary 1.10 and its proof via
  restriction characteristic
  polynomials.
-/

public section

namespace Papers.arxiv_2509_02043

open Finset HyperplaneArrangement Module Polynomial

/-! ### 1. Characteristic polynomials of restrictions in types B and C -/

private lemma charPolySet_shiTypeBReal {m : ℕ} (hm : 1 ≤ m) :
    charPolySet (shiTypeBReal m) = (Polynomial.X - C (2 * m : ℤ)) ^ m := by
  refine charPolySet_eq_of_forall_prime_ge (isRationalArrangement_shiTypeBReal m)
    (N₀ := 2 * m + 1) fun p hp_prime hp ↦ ?_
  have hp3 : 3 ≤ p := by omega
  rw [modComplement_shiTypeBReal_eq hp3, ← charQuasiPoly_def, charQuasiPoly_shiTypeB hp]
  have hsub : ((p - 2 * m : ℕ) : ℤ) = (p : ℤ) - 2 * (m : ℤ) := by omega
  simp [hsub]

/-- For `m ≥ 3`, restricting `shiTypeBReal m` to `{x₁ - x₂ = 0}` (0-based indices `1, 2`)
yields the characteristic polynomial `(T + 2)^{m - 3} ((T + 2)^2 - (T + 1))` where `T = X - 2 m`,
which is irreducible quadratically over `ℚ` and nonzero modulo `3` at `X = 2 m`. -/
theorem charPolySet_restrictAffine_shiTypeBReal_diffHyp_zero {m : ℕ} (hm : 3 ≤ m) :
    let H₀_int : IntegralHyperplane m := diffHyp ⟨1, by omega⟩ ⟨2, by omega⟩ 0
    let H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m)) :=
      toRealHyperplane H₀_int (isNonzeroLinear_diffHyp
        (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))) 0)
    charPolySet (restrictAffine (shiTypeBReal m) H₀) =
      (Polynomial.X - C (2 * m : ℤ) + 2) ^ (m - 3) *
        ((Polynomial.X - C (2 * m : ℤ) + 2) ^ 2 - (Polynomial.X - C (2 * m : ℤ) + 1)) := by
  classical
  dsimp only
  let i₀ : Fin m := ⟨1, by omega⟩
  let j₀ : Fin m := ⟨2, by omega⟩
  have hij : i₀ < j₀ := Fin.mk_lt_mk.mpr (by omega)
  let H₀_int : IntegralHyperplane m := diffHyp i₀ j₀ 0
  have hH₀_int : H₀_int ∈ shiTypeB m :=
    mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨i₀, j₀, hij, Or.inl rfl⟩))
  let H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m)) :=
    toRealHyperplane H₀_int (isNonzeroLinear_of_mem_shiTypeB hH₀_int)
  have hH₀_mem : H₀ ∈ shiTypeBReal m := mem_shiTypeBReal_iff.mpr ⟨H₀_int, hH₀_int, rfl⟩
  have hrat_erase : IsRationalArrangement ((shiTypeBReal m).erase H₀) :=
    (isRationalArrangement_shiTypeBReal m).erase H₀
  let P_erase : Polynomial ℤ := (Polynomial.X - C (2 * m : ℤ)) ^ m +
    (Polynomial.X - C (2 * m : ℤ) + 2) ^ (m - 3) *
      ((Polynomial.X - C (2 * m : ℤ) + 2) ^ 2 - (Polynomial.X - C (2 * m : ℤ) + 1))
  have hchar_erase : charPolySet ((shiTypeBReal m).erase H₀) = P_erase := by
    refine charPolySet_eq_of_forall_prime_ge hrat_erase (N₀ := 2 * m + 1) fun p hp_prime hp ↦ ?_
    have hp3 : 3 ≤ p := by omega
    have hodd : Odd p := hp_prime.out.odd_of_ne_two (by omega)
    rw [modComplement_erase_shiTypeBReal_eq hp3 hH₀_int,
      ← charQuasiPoly_def, charQuasiPoly_shiTypeB_erase_diffHyp_zero i₀ j₀ hij hp,
      resCharQuasiPoly_shiTypeB_diffHyp_zero i₀ j₀ hij hp,
      ite_eq_left_iff.mpr (fun h ↦ (h hodd).elim)]
    have hij_sub : j₀.1 - i₀.1 - 1 = 0 := by simp [i₀, j₀]
    have hm_sub : m - (j₀.1 + 1) = m - 3 := by simp [j₀]
    have hi_add : i₀.1 + 1 = 2 := by simp [i₀]
    have hi_val : i₀.1 = 1 := by simp [i₀]
    rw [hij_sub, hm_sub, hi_add, hi_val, pow_zero, one_mul, pow_one]
    have hle_sq : p - 2 * m + 1 ≤ (p - 2 * m + 2) ^ 2 := by nlinarith
    have h1 : ((p - 2 * m : ℕ) : ℤ) = (p : ℤ) - 2 * (m : ℤ) := by omega
    have h2 : (((p - 2 * m + 2) ^ 2 - (p - 2 * m + 1) : ℕ) : ℤ) =
        ((p : ℤ) - 2 * (m : ℤ) + 2) ^ 2 - ((p : ℤ) - 2 * (m : ℤ) + 1) := by
      rw [Nat.cast_sub hle_sq, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat,
        Nat.cast_one, h1]
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      h1, h2]
    dsimp only [P_erase]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  have hsub := charPolySet_eq_sub hH₀_mem
  rw [hchar_erase, charPolySet_shiTypeBReal (by omega)] at hsub
  have hres : charPolySet (restrictAffine (shiTypeBReal m) H₀) = P_erase -
      (Polynomial.X - C (2 * m : ℤ)) ^ m := by
    rw [hsub]; ring
  change charPolySet (restrictAffine (shiTypeBReal m) H₀) = _
  rw [hres]
  dsimp only [P_erase]
  ring

private lemma charPolySet_shiTypeCReal {m : ℕ} (hm : 1 ≤ m) :
    charPolySet (shiTypeCReal m) = (Polynomial.X - C (2 * m : ℤ)) ^ m := by
  refine charPolySet_eq_of_forall_prime_ge (isRationalArrangement_shiTypeCReal m)
    (N₀ := 2 * m + 1) fun p hp_prime hp ↦ ?_
  have hp3 : 3 ≤ p := by omega
  rw [modComplement_shiTypeCReal_eq hp3, ← charQuasiPoly_def, charQuasiPoly_shiTypeC hp]
  have hsub : ((p - 2 * m : ℕ) : ℤ) = (p : ℤ) - 2 * (m : ℤ) := by omega
  simp [hsub]

private lemma charPolySet_restrictAffine_shiTypeCReal_of_odd_formula {m : ℕ}
    [DecidableEq (IntegralHyperplane m)] (hm : 1 ≤ m)
    (K_int : IntegralHyperplane m) (hK_int : K_int ∈ shiTypeC m) (a b c : ℕ)
    (hodd_eq : ∀ p : ℕ, Odd p → 2 * m + 1 ≤ p →
      charQuasiPoly ((shiTypeC m).erase K_int) p =
        (p - 2 * m) ^ m + (p - 2 * m) ^ a * (p - 2 * m + 1) ^ b * (p - 2 * m + 2) ^ c) :
    charPolySet (restrictAffine (shiTypeCReal m)
        (toRealHyperplane K_int (isNonzeroLinear_of_mem_shiTypeC hK_int))) =
      (Polynomial.X - C (2 * m : ℤ)) ^ a *
        (Polynomial.X - C (2 * m : ℤ) + 1) ^ b *
        (Polynomial.X - C (2 * m : ℤ) + 2) ^ c := by
  classical
  let K₀ := toRealHyperplane K_int (isNonzeroLinear_of_mem_shiTypeC hK_int)
  have hK₀_mem : K₀ ∈ shiTypeCReal m := mem_shiTypeCReal_iff.mpr ⟨K_int, hK_int, rfl⟩
  have hrat_erase : IsRationalArrangement ((shiTypeCReal m).erase K₀) :=
    (isRationalArrangement_shiTypeCReal m).erase K₀
  let P_res : Polynomial ℤ := (Polynomial.X - C (2 * m : ℤ)) ^ a *
    (Polynomial.X - C (2 * m : ℤ) + 1) ^ b * (Polynomial.X - C (2 * m : ℤ) + 2) ^ c
  let P_erase : Polynomial ℤ := (Polynomial.X - C (2 * m : ℤ)) ^ m + P_res
  have hchar_erase : charPolySet ((shiTypeCReal m).erase K₀) = P_erase := by
    refine charPolySet_eq_of_forall_prime_ge hrat_erase (N₀ := 2 * m + 1) fun p hp_prime hp ↦ ?_
    have hp3 : 3 ≤ p := by omega
    have hodd : Odd p := hp_prime.out.odd_of_ne_two (by omega)
    rw [modComplement_erase_shiTypeCReal_eq hp3 hK_int, ← charQuasiPoly_def, hodd_eq p hodd hp]
    have h1 : ((p - 2 * m : ℕ) : ℤ) = (p : ℤ) - 2 * (m : ℤ) := by omega
    simp [P_erase, P_res, h1]
  have hsub := charPolySet_eq_sub hK₀_mem
  rw [hchar_erase, charPolySet_shiTypeCReal hm] at hsub
  have hres : charPolySet (restrictAffine (shiTypeCReal m) K₀) = P_erase -
      (Polynomial.X - C (2 * m : ℤ)) ^ m := by
    rw [hsub]; ring
  change charPolySet (restrictAffine (shiTypeCReal m) K₀) = P_res
  rw [hres]
  dsimp only [P_erase]
  ring

/-- Every hyperplane restriction of `shiTypeCReal m` has a characteristic polynomial that factors
completely into linear terms `(X - 2 m + t)` with `t ∈ {0, 1, 2}`. -/
theorem charPolySet_restrictAffine_shiTypeCReal_exists {m : ℕ}
    {K₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m))} (hK₀ : K₀ ∈ shiTypeCReal m) :
    ∃ a b c : ℕ, charPolySet (restrictAffine (shiTypeCReal m) K₀) =
      (Polynomial.X - C (2 * m : ℤ)) ^ a *
        (Polynomial.X - C (2 * m : ℤ) + 1) ^ b *
        (Polynomial.X - C (2 * m : ℤ) + 2) ^ c := by
  classical
  obtain ⟨K_int, hK_int, rfl⟩ := mem_shiTypeCReal_iff.mp hK₀
  rcases mem_shiTypeC_iff.mp hK_int with ⟨i, rfl | rfl⟩ | hD
  · refine ⟨m - (i.1 + 1), i.1, 0,
      charPolySet_restrictAffine_shiTypeCReal_of_odd_formula i.pos _ hK_int _ _ _
        fun p hodd hp ↦ ?_⟩
    rw [charQuasiPoly_shiTypeC_erase_doubleCoordHyp_zero i hp,
      ite_eq_left_iff.mpr (fun h ↦ (h hodd).elim), pow_zero, mul_one]
  · refine ⟨i.1, m - (i.1 + 1), 0,
      charPolySet_restrictAffine_shiTypeCReal_of_odd_formula i.pos _ hK_int _ _ _
        fun p hodd hp ↦ ?_⟩
    rw [charQuasiPoly_shiTypeC_erase_doubleCoordHyp_one i hp,
      ite_eq_left_iff.mpr (fun h ↦ (h hodd).elim), pow_zero, mul_one]
  · obtain ⟨i, j, hij, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD
    · refine ⟨0, j.1 - i.1 - 1, m - j.1 + i.1,
        charPolySet_restrictAffine_shiTypeCReal_of_odd_formula i.pos _ hK_int _ _ _
          fun p _ hp ↦ ?_⟩
      rw [charQuasiPoly_shiTypeC_erase_diffHyp_zero i j hij hp, pow_zero, one_mul]
    · refine ⟨m - j.1 + i.1, j.1 - i.1 - 1, 0,
        charPolySet_restrictAffine_shiTypeCReal_of_odd_formula i.pos _ hK_int _ _ _
          fun p _ hp ↦ ?_⟩
      rw [charQuasiPoly_shiTypeC_erase_diffHyp_one i j hij hp, pow_zero, mul_one]
    · refine ⟨m - (j.1 + 1), j.1 - i.1, i.1,
        charPolySet_restrictAffine_shiTypeCReal_of_odd_formula i.pos _ hK_int _ _ _
          fun p hodd hp ↦ ?_⟩
      rw [charQuasiPoly_shiTypeC_erase_sumHyp_zero i j hij hp,
        ite_eq_left_iff.mpr (fun h ↦ (h hodd).elim)]
    · refine ⟨i.1, j.1 - i.1, m - (j.1 + 1),
        charPolySet_restrictAffine_shiTypeCReal_of_odd_formula i.pos _ hK_int _ _ _
          fun p hodd hp ↦ ?_⟩
      rw [charQuasiPoly_shiTypeC_erase_sumHyp_one i j hij hp,
        ite_eq_left_iff.mpr (fun h ↦ (h hodd).elim)]

/-! ### 2. Corollary 1.10 (`Cor-latticeBC`) -/

private def orderIsoIci {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) {x : α} {y : β} (he : e x = y) : Set.Ici x ≃o Set.Ici y where
  toFun z := ⟨e z.1, Set.mem_Ici.mpr (he ▸ e.map_rel_iff.mpr z.2)⟩
  invFun w := ⟨e.symm w.1, Set.mem_Ici.mpr (e.map_rel_iff.mp (by
    rw [he, e.apply_symm_apply]
    exact w.2))⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_rel_iff' := fun {_ _} ↦ e.map_rel_iff

private lemma isAtom_orderIso_map {α β : Type*} [PartialOrder α] [OrderBot α]
    [PartialOrder β] [OrderBot β] (e : α ≃o β) {x : α} (hx : IsAtom x) : IsAtom (e x) := by
  rw [IsAtom] at hx ⊢
  refine ⟨fun hbot ↦ hx.1 (e.injective (hbot.trans e.map_bot.symm)), fun z hz ↦ ?_⟩
  have hlt : e.symm z < x := e.lt_iff_lt.mp (by simpa using hz)
  exact (e.apply_symm_apply z).symm.trans ((congrArg e (hx.2 _ hlt)).trans e.map_bot)

/-- **Corollary 1.10**: For every `m ≥ 3`, the intersection posets of
the type B and type C Shi arrangements in `ℝ^m` are not isomorphic as posets. -/
theorem not_nonempty_orderIso_setAffineFlat_shiTypeB_shiTypeC {m : ℕ} (hm : 3 ≤ m) :
    ¬ Nonempty (SetAffineFlat (shiTypeBReal m) ≃o SetAffineFlat (shiTypeCReal m)) := by
  rintro ⟨e⟩
  let i₀ : Fin m := ⟨1, by omega⟩
  let j₀ : Fin m := ⟨2, by omega⟩
  have hij : i₀ < j₀ := Fin.mk_lt_mk.mpr (by omega)
  let H₀_int : IntegralHyperplane m := diffHyp i₀ j₀ 0
  have hH₀_int : H₀_int ∈ shiTypeB m :=
    mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨i₀, j₀, hij, Or.inl rfl⟩))
  let H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m)) :=
    toRealHyperplane H₀_int (isNonzeroLinear_of_mem_shiTypeB hH₀_int)
  have hH₀ : H₀ ∈ shiTypeBReal m := mem_shiTypeBReal_iff.mpr ⟨H₀_int, hH₀_int, rfl⟩
  have hatomB : IsAtom (SetAffineFlat.ofHyperplane (shiTypeBReal m) hH₀) :=
    isAtom_setAffineFlat_iff.mpr ⟨H₀, hH₀, rfl⟩
  have hatomC : IsAtom (e (SetAffineFlat.ofHyperplane (shiTypeBReal m) hH₀)) :=
    isAtom_orderIso_map e hatomB
  obtain ⟨K₀, hK₀, hKe⟩ := isAtom_setAffineFlat_iff.mp hatomC
  let eRes : SetAffineFlat (restrictAffine (shiTypeBReal m) H₀) ≃o
      SetAffineFlat (restrictAffine (shiTypeCReal m) K₀) :=
    (setAffineFlatOrderIsoRestrict hH₀).trans
      ((orderIsoIci e hKe).trans (setAffineFlatOrderIsoRestrict hK₀).symm)
  have hdimH₀ : finrank ℝ H₀.direction = finrank ℝ K₀.direction := by
    have h1 := H₀.finrank_direction_add_one
    have h2 := K₀.finrank_direction_add_one
    omega
  have hchar := charPolySet_eq_of_setAffineFlat_orderIso hdimH₀ eRes
  have hB := charPolySet_restrictAffine_shiTypeBReal_diffHyp_zero hm
  change charPolySet (restrictAffine (shiTypeBReal m) H₀) = _ at hB
  obtain ⟨a, b, c, hC⟩ := charPolySet_restrictAffine_shiTypeCReal_exists hK₀
  have hpoly : (Polynomial.X - C (2 * m : ℤ) + 2) ^ (m - 3) *
      ((Polynomial.X - C (2 * m : ℤ) + 2) ^ 2 - (Polynomial.X - C (2 * m : ℤ) + 1)) =
      (Polynomial.X - C (2 * m : ℤ)) ^ a *
        (Polynomial.X - C (2 * m : ℤ) + 1) ^ b *
        (Polynomial.X - C (2 * m : ℤ) + 2) ^ c := by
    rw [← hB, hchar, hC]
  have heval := congrArg (Polynomial.eval (2 * m : ℤ)) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat,
    sub_self, zero_add] at heval
  rcases a with _ | a'
  · simp only [pow_zero, one_pow, one_mul] at heval
    have hnatZ : ((2 ^ (m - 3) * 3 : ℕ) : ℤ) = ((2 ^ c : ℕ) : ℤ) := by
      push_cast
      linarith [show (2 : ℤ) ^ (m - 3) * (2 ^ 2 - 1) = (2 : ℤ) ^ (m - 3) * 3 by norm_num]
    have hnat : 2 ^ (m - 3) * 3 = 2 ^ c := Int.ofNat.inj hnatZ
    have h3 : 3 ∣ 2 ^ c := ⟨2 ^ (m - 3), by linarith⟩
    have h32 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
    exact absurd h32 (by decide)
  · rw [zero_pow (Nat.succ_ne_zero a'), zero_mul, zero_mul] at heval
    have hpos : (0 : ℤ) < 2 ^ (m - 3) * (2 ^ 2 - 1) := by positivity
    omega

end Papers.arxiv_2509_02043
