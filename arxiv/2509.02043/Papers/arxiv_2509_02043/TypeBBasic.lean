module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043, https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02043.ShiArrangement
public import Papers.arxiv_2509_02043.BoxCounting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Type B Shi Arrangement and Box-Counting Helpers

Formalizes Equation (1.1) (`charQuasiPoly_shiTypeB`) for the type B Shi arrangement `shiTypeB m`
together with reusable telescoping, coordinate-partition, `halfMod`, and box-boundary helpers from
Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, and Satoshi Ono, *Characteristic
quasi-polynomials of deletions of Shi arrangements of type C and type D* (`arXiv:2509.02043`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.sum_geom_step`, `sum_geom_step_tail`: telescoping geometric identities.
- `Papers.arxiv_2509_02043.finRemoveOrderIso`, `natCard_split_halfMod`, `colShiftEquiv`:
  coordinate-deletion, half-modulus splitting, and column-shift bijections.
- `Papers.arxiv_2509_02043.boxEquiv_avoid_zero_true_iff`, `boxEquiv_avoid_last_upper_iff`,
  `boxEquiv_avoid_zero_false_upper_iff`, `boxEquiv_avoid_zero_true_lower_iff`: box boundary lemmas.
- `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeB`: Equation (1.1),
  `|M((B_m)_q)| = (q - 2m)^m` for `2m + 1 ≤ q`.

## Source correspondence

- `main.tex` lines 126–129: Equation (1.1).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

open Finset

/-! ### 1. Reusable algebraic, cardinality, and box-boundary helpers -/

/-- Telescoping geometric sum `∑_{k < n} (b + 1)^k * b^{n - 1 - k} + b^n = (b + 1)^n`. -/
theorem sum_geom_step (b n : ℕ) :
    (∑ k : Fin n, (b + 1) ^ k.1 * b ^ (n - 1 - k.1)) + b ^ n = (b + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∀ k : Fin n,
        (b + 1) ^ k.castSucc.1 * b ^ (n + 1 - 1 - k.castSucc.1) =
          b * ((b + 1) ^ k.1 * b ^ (n - 1 - k.1)) := fun k ↦ by
      have hk := k.2
      have hexp : n + 1 - 1 - k.1 = (n - 1 - k.1) + 1 := by omega
      simp only [Fin.val_castSucc, hexp, pow_succ]
      ring
    simp only [hcongr, ← Finset.mul_sum, Fin.val_last, show n + 1 - 1 - n = 0 by omega, pow_zero,
      mul_one]
    have hpow : b ^ (n + 1) = b * b ^ n := by rw [pow_succ]; ring
    rw [hpow, show b * ∑ k : Fin n, (b + 1) ^ k.1 * b ^ (n - 1 - k.1) + (b + 1) ^ n + b * b ^ n =
        b * ((∑ k : Fin n, (b + 1) ^ k.1 * b ^ (n - 1 - k.1)) + b ^ n) + (b + 1) ^ n by ring,
      ih, pow_succ]
    ring

/-- Tail telescoping identity for `n ≥ 1`:
`(b + 1)^n + (b + 2) * ∑_{k < n - 1} (b + 2)^k (b + 1)^{n - 2 - k} = (b + 2)^n - (b + 1)^{n - 1}`.
-/
theorem sum_geom_step_tail (b n : ℕ) (hn : 1 ≤ n) :
    (b + 1) ^ n + (b + 2) * ∑ k : Fin (n - 1), (b + 2) ^ k.1 * (b + 1) ^ (n - 2 - k.1) =
      (b + 2) ^ n - (b + 1) ^ (n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : d + 1 - 1 = d := by omega
  have h2 : ∀ k : Fin d, d + 1 - 2 - k.1 = d - 1 - k.1 := fun _ ↦ by omega
  simp only [h1, h2]
  have hgs := sum_geom_step (b + 1) d
  rw [show b + 1 + 1 = b + 2 by omega] at hgs
  have hsum : (b + 1) ^ (d + 1) +
      (b + 2) * ∑ k : Fin d, (b + 2) ^ k.1 * (b + 1) ^ (d - 1 - k.1) + (b + 1) ^ d =
      (b + 2) ^ (d + 1) := by
    calc (b + 1) ^ (d + 1) +
          (b + 2) * ∑ k : Fin d, (b + 2) ^ k.1 * (b + 1) ^ (d - 1 - k.1) + (b + 1) ^ d
        = (b + 2) * ((∑ k : Fin d, (b + 2) ^ k.1 * (b + 1) ^ (d - 1 - k.1)) +
            (b + 1) ^ d) := by
          rw [pow_succ]; ring
      _ = (b + 2) * (b + 2) ^ d := by rw [hgs]
      _ = (b + 2) ^ (d + 1) := by rw [pow_succ]; ring
  exact Nat.eq_sub_of_add_eq hsum

/-- Cardinality of functions `α → β` satisfying a coordinate-wise predicate `P`. -/
theorem natCard_pi_pred {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a, DecidablePred (P a)] :
    Nat.card {f : α → β // ∀ a, P a (f a)} =
      ∏ a : α, (Finset.univ.filter fun b ↦ P a b).card := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := P)), Nat.card_pi]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Cardinality of `{r : Fin m | r < a}` is `a.1`. -/
theorem card_fin_lt {m : ℕ} (a : Fin m) :
    (Finset.univ.filter fun r : Fin m ↦ r < a).card = a.1 := by
  have h : (Finset.univ.filter fun r : Fin m ↦ r < a) = Finset.Iio a := by ext; simp
  rw [h, Fin.card_Iio]

/-- Cardinality of `{r : Fin m | a < r}` is `m - (a.1 + 1)`. -/
theorem card_fin_gt {m : ℕ} (a : Fin m) :
    (Finset.univ.filter fun r : Fin m ↦ a < r).card = m - (a.1 + 1) := by
  have h : (Finset.univ.filter fun r : Fin m ↦ a < r) = Finset.Ioi a := by ext; simp
  rw [h, Fin.card_Ioi]; omega

/-- Cardinality of `{r : Fin m | a < r ∧ r < b}` is `b.1 - a.1 - 1`. -/
theorem card_fin_Ioo {m : ℕ} (a b : Fin m) :
    (Finset.univ.filter fun r : Fin m ↦ a < r ∧ r < b).card = b.1 - a.1 - 1 := by
  have h : (Finset.univ.filter fun r : Fin m ↦ a < r ∧ r < b) = Finset.Ioo a b := by
    ext; simp [Finset.mem_Ioo]
  rw [h, Fin.card_Ioo]

/-- Cardinality of a filtered subtype `{r : Fin m // r ∈ S}` equals the filtered cardinality of
`S`. -/
theorem card_subtype_mem_filter {m : ℕ} (S : Finset (Fin m)) (P : Fin m → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun a : {r : Fin m // r ∈ S} ↦ P a.1).card = (S.filter P).card := by
  refine Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun r hr ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩
  · rcases Finset.mem_filter.mp hr with ⟨hrS, hPr⟩
    exact ⟨⟨r, hrS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPr⟩, rfl⟩

/-- Order isomorphism `Fin (m - 1) ≃o {r : Fin m // r ≠ k}` deleting a single index `k : Fin m`. -/
def finRemoveOrderIso {m : ℕ} (k : Fin m) : Fin (m - 1) ≃o {r : Fin m // r ≠ k} where
  toFun r :=
    if h : r.1 < k.1 then
      ⟨⟨r.1, by have := r.2; omega⟩,
        fun e ↦ by have hv := congrArg Fin.val e; dsimp only at hv; omega⟩
    else
      ⟨⟨r.1 + 1, by have := r.2; have := k.2; omega⟩,
        fun e ↦ by have hv := congrArg Fin.val e; dsimp only at hv; omega⟩
  invFun r :=
    if h : r.1.1 < k.1 then ⟨r.1.1, by have := k.2; omega⟩
    else ⟨r.1.1 - 1, by
      have := r.1.2; have hne : r.1.1 ≠ k.1 := fun e ↦ r.2 (Fin.ext e); omega⟩
  left_inv r := by
    apply Fin.ext; dsimp only
    by_cases h1 : r.1 < k.1
    · simp [h1]
    · simp [h1]; split_ifs <;> omega
  right_inv r := by
    apply Subtype.ext; apply Fin.ext; dsimp only
    have hne : r.1.1 ≠ k.1 := fun e ↦ r.2 (Fin.ext e)
    by_cases h1 : r.1.1 < k.1
    · simp [h1]
    · simp [h1]; split_ifs
      · omega
      · dsimp only; omega
  map_rel_iff' := by
    intro a b
    change (if h : a.1 < k.1 then _ else _) ≤ (if h : b.1 < k.1 then _ else _) ↔ a ≤ b
    simp only [Fin.le_def]
    split_ifs <;> simp only [Subtype.mk_le_mk, Fin.le_def] <;> omega

/-- Value comparison for `finRemoveOrderIso`: `k < (finRemoveOrderIso k r).1 ↔ k.1 ≤ r.1`. -/
theorem finRemoveOrderIso_gt_iff {m : ℕ} (k : Fin m) (r : Fin (m - 1)) :
    k < (finRemoveOrderIso k r).1 ↔ k.1 ≤ r.1 := by
  change k.1 < (if h : r.1 < k.1 then (⟨⟨r.1, _⟩, _⟩ : {s : Fin m // s ≠ k})
    else ⟨⟨r.1 + 1, _⟩, _⟩).1.1 ↔ k.1 ≤ r.1
  split_ifs <;> dsimp only <;> omega

/-- Value formula for `finRemoveOrderIso`: if `r.1 < k.1` then `r.1`, else `r.1 + 1`. -/
theorem finRemoveOrderIso_val {m : ℕ} (k : Fin m) (r : Fin (m - 1)) :
    (finRemoveOrderIso k r).1.1 = if r.1 < k.1 then r.1 else r.1 + 1 := by
  change (if h : r.1 < k.1 then (⟨⟨r.1, _⟩, _⟩ : {s : Fin m // s ≠ k})
    else ⟨⟨r.1 + 1, _⟩, _⟩).1.1 = _
  split_ifs <;> rfl

/-- Partition cardinality of `S ⊆ (Fin m → ZMod q)` by whether a unique coordinate `k ∈ U` equals
`halfMod q`. -/
theorem natCard_split_halfMod {m q : ℕ} (hq : 0 < q) (S : Set (Fin m → ZMod q))
    (U : Finset (Fin m))
    (huniq : ∀ x ∈ S, ∀ r ∈ U, ∀ s ∈ U, x r = halfMod q → x s = halfMod q → r = s)
    (honly : ∀ x ∈ S, ∀ r : Fin m, x r = halfMod q → r ∈ U) :
    Nat.card S =
      Nat.card {x : Fin m → ZMod q // x ∈ S ∧ ∀ r : Fin m, x r ≠ halfMod q} +
      ∑ k ∈ U, Nat.card {x : Fin m → ZMod q // x ∈ S ∧ x k = halfMod q} := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  let e : S ≃ ({x : Fin m → ZMod q // x ∈ S ∧ ∀ r, x r ≠ halfMod q} ⊕
      Σ k : U, {x : Fin m → ZMod q // x ∈ S ∧ x k.1 = halfMod q}) :=
    { toFun := fun ⟨x, hx⟩ ↦
        if h : ∃ r : Fin m, x r = halfMod q then
          Sum.inr ⟨⟨h.choose, honly x hx h.choose h.choose_spec⟩, ⟨x, hx, h.choose_spec⟩⟩
        else
          Sum.inl ⟨x, hx, fun r hr ↦ h ⟨r, hr⟩⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨x, hx, _⟩ => ⟨x, hx⟩
        | Sum.inr ⟨_, ⟨x, hx, _⟩⟩ => ⟨x, hx⟩
      left_inv := fun ⟨x, hx⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨x, hx, hno⟩ | ⟨⟨k, hk⟩, ⟨x, hx, hxk⟩⟩
        · dsimp only
          have hne : ¬ ∃ r : Fin m, x r = halfMod q := fun ⟨r, hr⟩ ↦ hno r hr
          simp [hne]
        · dsimp only
          have hex : ∃ r : Fin m, x r = halfMod q := ⟨k, hxk⟩
          simp only [hex, ↓reduceDIte]
          have hkeq : hex.choose = k :=
            huniq x hx hex.choose (honly x hx hex.choose hex.choose_spec) k hk hex.choose_spec hxk
          cases hkeq
          rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma,
    ← Nat.card_eq_fintype_card]
  congr 1
  rw [Finset.univ_eq_attach, ← Finset.sum_attach U]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.card_eq_fintype_card]

/-- Half-modulus arithmetic: `halfMod q ≠ 0` for even `q ≥ 2` and `halfMod q ≠ 1`, `halfMod q ≠ -1`
for even `q ≥ 4`. -/
theorem halfMod_ne_zero {q : ℕ} (he : Even q) (hq : 2 ≤ q) : halfMod q ≠ 0 := by
  have : NeZero q := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [halfMod_def, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  rcases he with ⟨k, rfl⟩; omega

/-- `halfMod q ≠ 1` for even `q ≥ 4`. -/
theorem halfMod_ne_one {q : ℕ} (he : Even q) (hq : 4 ≤ q) : halfMod q ≠ 1 := by
  have : NeZero q := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [halfMod_def, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    show (1 : ZMod q).val = 1 by rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]]
    at hv
  rcases he with ⟨k, rfl⟩; omega

/-- `halfMod q ≠ -1` for even `q ≥ 4`. -/
theorem halfMod_ne_neg_one {q : ℕ} (he : Even q) (hq : 4 ≤ q) : halfMod q ≠ -1 := by
  have : NeZero q := ⟨by omega⟩
  intro h
  have h2 : (2 : ZMod q) * halfMod q = 0 := by
    rw [halfMod_def]
    exact (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl)
  rw [h, mul_neg, mul_one, neg_eq_zero] at h2
  have hv := congrArg ZMod.val h2
  rw [show (2 : ZMod q).val = 2 by
    rw [← Nat.cast_ofNat, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)], ZMod.val_zero] at hv
  omega

/-- `halfMod q ≠ 2` for even `q ≥ 6`. -/
theorem halfMod_ne_two {q : ℕ} (he : Even q) (hq : 6 ≤ q) : halfMod q ≠ 2 := by
  have : NeZero q := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [halfMod_def, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    show (2 : ZMod q).val = 2 by
      rw [← Nat.cast_ofNat, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]] at hv
  rcases he with ⟨k, rfl⟩; omega

/-- `halfMod q + halfMod q = 0` for even `q ≥ 2`. -/
theorem halfMod_add_self {q : ℕ} (he : Even q) (hq : 2 ≤ q) :
    halfMod q + halfMod q = 0 := by
  rw [← two_mul, halfMod_def]; exact (two_mul_eq_zero_iff_even he hq).mpr (Or.inr rfl)

/-- `-halfMod q = halfMod q` for even `q ≥ 2`. -/
theorem neg_halfMod {q : ℕ} (he : Even q) (hq : 2 ≤ q) : -halfMod q = halfMod q :=
  (eq_neg_of_add_eq_zero_left (halfMod_add_self he hq)).symm

/-- `halfMod q ≠ circleVal q p` for even `q ≥ 2`. -/
theorem halfMod_ne_circleVal {q : ℕ} (he : Even q) (hq : 2 ≤ q)
    (p : Fin ((q - 1) / 2) × Bool) : halfMod q ≠ circleVal q p := fun h ↦
  two_mul_circleVal_ne_zero (by omega) p <| by
    rw [← h, halfMod_def]; exact (two_mul_eq_zero_iff_even he hq).mpr (Or.inr rfl)

/-- `halfMod q + circleVal q p ≠ 0` for even `q ≥ 2`. -/
theorem halfMod_add_circleVal_ne_zero {q : ℕ} (he : Even q) (hq : 2 ≤ q)
    (p : Fin ((q - 1) / 2) × Bool) : halfMod q + circleVal q p ≠ 0 := by
  intro h
  have h2m : 2 * halfMod q = 0 := by
    rw [halfMod_def]; exact (two_mul_eq_zero_iff_even he hq).mpr (Or.inr rfl)
  have h2 : 2 * circleVal q p = 0 := by
    calc 2 * circleVal q p = 2 * (halfMod q + circleVal q p) - 2 * halfMod q := by ring
      _ = 0 := by rw [h, mul_zero, h2m, sub_zero]
  exact two_mul_circleVal_ne_zero (by omega) p h2

/-- Under `boxEquiv`, avoiding column `(0, true)` for all labels is equivalent to avoiding box
`(0, true)` for all labels. -/
theorem boxEquiv_avoid_zero_true_iff {α : Type*} [Fintype α] [LinearOrder α]
    {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) :
    (∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = true)) ↔
      ∀ a, box a ≠ (⟨0, by omega⟩, true) := by
  rw [← not_exists, exists_boxEquiv_col_zero_true_iff hL box, not_exists]

/-- Under `boxEquiv`, avoiding `(M - 1, false)` for all labels and `(M - 1, true)` for labels
strictly above `cut` is equivalent to the same box-level avoidances. -/
theorem boxEquiv_avoid_last_upper_iff {α : Type*} [Fintype α] [LinearOrder α]
    {M : ℕ} (hL : Fintype.card α ≤ M) (hM : 0 < M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (P : α → Prop)
    (hup : ∀ a b, P a → a ≤ b → P b) :
    ((∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = M - 1 ∧ ((boxEquiv hL box).1 a).2 = false)) ∧
      (∀ a, P a → ¬ (((boxEquiv hL box).1 a).1.1 = M - 1 ∧ ((boxEquiv hL box).1 a).2 = true))) ↔
      ((∀ a, box a ≠ (Fin.last (M - Fintype.card α), false)) ∧
        (∀ a, P a → box a ≠ (Fin.last (M - Fintype.card α), true))) := by
  have h1 : (∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = M - 1 ∧ ((boxEquiv hL box).1 a).2 = false)) ↔
      ∀ a, box a ≠ (Fin.last (M - Fintype.card α), false) := by
    rw [← not_exists, exists_boxEquiv_col_last_false_iff hL hM box, not_exists]
  rw [h1]
  refine and_congr_right fun hno ↦ ⟨fun h a hPa hba ↦ ?_, fun h a hPa hf ↦ ?_⟩
  · obtain ⟨aMax, haMaxS, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun r ↦ box r = (Fin.last (M - Fintype.card α), true)) id
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩⟩
    have haMax : box aMax = (Fin.last (M - Fintype.card α), true) :=
      (Finset.mem_filter.mp haMaxS).2
    have hle : a ≤ aMax := hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩)
    exact h aMax (hup a aMax hPa hle)
      ((boxEquiv_col_last_true_iff_of_no_last_false hL hM box hno aMax).mpr
        ⟨haMax, fun r hr ↦ hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩)
  · exact h a hPa ((boxEquiv_col_last_true_iff_of_no_last_false hL hM box hno a).mp hf).1

/-- Under `boxEquiv` with box `(0, true)` empty, avoiding `(0, false)` on an upward-closed set `P`
is equivalent to avoiding box `(0, false)` on `P`. -/
theorem boxEquiv_avoid_zero_false_upper_iff {α : Type*} [Fintype α] [LinearOrder α]
    {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool)
    (hno : ∀ a, box a ≠ (⟨0, by omega⟩, true)) (P : α → Prop)
    (hup : ∀ a b, P a → a ≤ b → P b) :
    (∀ a, P a → ¬ (((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = false)) ↔
      ∀ a, P a → box a ≠ (⟨0, by omega⟩, false) := by
  refine ⟨fun h a hPa hba ↦ ?_, fun h a hPa hf ↦ ?_⟩
  · obtain ⟨aMax, haMaxS, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun r ↦ box r = (⟨0, by omega⟩, false)) id
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩⟩
    have haMax : box aMax = (⟨0, by omega⟩, false) := (Finset.mem_filter.mp haMaxS).2
    have hle : a ≤ aMax := hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩)
    exact h aMax (hup a aMax hPa hle)
      ((boxEquiv_col_zero_false_iff_of_no_zero_true hL box hno aMax).mpr
        ⟨haMax, fun r hr ↦ hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩)
  · exact h a hPa ((boxEquiv_col_zero_false_iff_of_no_zero_true hL box hno a).mp hf).1

/-- Under `boxEquiv`, avoiding `(0, true)` on a downward-closed set `P` is equivalent to avoiding
box `(0, true)` on `P`. -/
theorem boxEquiv_avoid_zero_true_lower_iff {α : Type*} [Fintype α] [LinearOrder α]
    {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (P : α → Prop)
    (hdn : ∀ a b, P b → a ≤ b → P a) :
    (∀ a, P a → ¬ (((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = true)) ↔
      ∀ a, P a → box a ≠ (⟨0, by omega⟩, true) := by
  refine ⟨fun h a hPa hba ↦ ?_, fun h a hPa ⟨h0, ht⟩ ↦ ?_⟩
  · obtain ⟨aMin, haMinS, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun r ↦ box r = (⟨0, by omega⟩, true)) id
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩⟩
    have haMin : box aMin = (⟨0, by omega⟩, true) := (Finset.mem_filter.mp haMinS).2
    have hle : aMin ≤ a := hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩)
    refine h aMin (hdn aMin a hPa hle) ⟨(boxEquiv_col_eq_zero_iff hL box aMin).mpr ⟨?_, ?_⟩, ?_⟩
    · simp [haMin]
    · intro a' hcb
      rw [colBefore_def] at hcb
      rcases hcb with hlt | ⟨heq, hside⟩
      · have h0' : (box aMin).1.1 = 0 := by simp [haMin]
        rw [Fin.lt_def, h0'] at hlt; omega
      · have hb'1 : (box a').1 = ⟨0, by omega⟩ := heq.trans (congrArg Prod.fst haMin)
        have hmt : (box aMin).2 = true := congrArg Prod.snd haMin
        rcases hside with ⟨_, hf⟩ | ⟨ha't, _, hlt⟩ | ⟨_, hf, _⟩
        · exact Bool.noConfusion (hmt.symm.trans hf)
        · exact not_le_of_gt hlt (hmin a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Prod.ext hb'1 ha't⟩))
        · exact Bool.noConfusion (hmt.symm.trans hf)
    · simp [haMin]
  · exact h a hPa (Prod.ext (Fin.ext ((boxEquiv_col_eq_zero_iff hL box a).mp h0).1)
      ((boxEquiv_side hL box a).symm.trans ht))

/-- Shifting column indices down by `1` gives a bijection between valid configurations in `M + 1`
columns avoiding column `0` and valid configurations in `M` columns. -/
def colShiftEquiv {α : Type*} [LinearOrder α] {M : ℕ} :
    {f : α → Fin (M + 1) × Bool // IsValidColConfig (M + 1) f ∧ ∀ a, (f a).1.1 ≠ 0} ≃
      {f : α → Fin M × Bool // IsValidColConfig M f} where
  toFun f :=
    ⟨fun a ↦ (⟨(f.1 a).1.1 - 1, by have := (f.1 a).1.2; have := f.2.2 a; omega⟩, (f.1 a).2), by
      have ⟨h1, h2, h3, h4⟩ := (isValidColConfig_def (M + 1) f.1).mp f.2.1
      rw [isValidColConfig_def]
      refine ⟨fun a b hab heq ↦ h1 a b hab (Fin.ext ?_),
        fun a b ha hb heq ↦ h2 a b ha hb ?_,
        fun a b hab ha hb heq ↦ h3 a b hab ha hb ?_,
        fun a b hab ha hb heq ↦ h4 a b hab ha hb ?_⟩
      · have hval := congrArg Fin.val heq; dsimp only at hval
        have := f.2.2 a; have := f.2.2 b; omega
      · dsimp only at heq; have := f.2.2 a; have := f.2.2 b; omega
      · dsimp only at heq; have := f.2.2 a; have := f.2.2 b; omega
      · dsimp only at heq; have := f.2.2 a; have := f.2.2 b; omega⟩
  invFun f :=
    ⟨fun a ↦ ((f.1 a).1.succ, (f.1 a).2), by
      have ⟨h1, h2, h3, h4⟩ := (isValidColConfig_def M f.1).mp f.2
      refine ⟨(isValidColConfig_def (M + 1) _).mpr ⟨fun a b hab heq ↦ h1 a b hab
          (Fin.succ_injective _ heq),
        fun a b ha hb heq ↦ h2 a b ha hb (by simpa using heq),
        fun a b hab ha hb heq ↦ h3 a b hab ha hb (by simpa using heq),
        fun a b hab ha hb heq ↦ h4 a b hab ha hb (by simpa using heq)⟩,
        fun a ↦ Nat.succ_ne_zero _⟩⟩
  left_inv f := by
    apply Subtype.ext; funext a; apply Prod.ext
    · apply Fin.ext; dsimp only; simp only [Fin.val_succ]; have := f.2.2 a; omega
    · rfl
  right_inv f := by
    apply Subtype.ext; funext a; apply Prod.ext
    · apply Fin.ext; simp
    · rfl

/-- Column value after `colShiftEquiv`. -/
@[simp] theorem colShiftEquiv_col_val {α : Type*} [LinearOrder α] {M : ℕ}
    (f : {f : α → Fin (M + 1) × Bool // IsValidColConfig (M + 1) f ∧ ∀ a, (f a).1.1 ≠ 0}) (a : α) :
    ((colShiftEquiv f).1 a).1.1 = (f.1 a).1.1 - 1 := by rfl

/-- Side preservation under `colShiftEquiv`. -/
@[simp] theorem colShiftEquiv_side {α : Type*} [LinearOrder α] {M : ℕ}
    (f : {f : α → Fin (M + 1) × Bool // IsValidColConfig (M + 1) f ∧ ∀ a, (f a).1.1 ≠ 0}) (a : α) :
    ((colShiftEquiv f).1 a).2 = (f.1 a).2 := by rfl

/-- Helper: cardinality of `{b : Fin K × Bool | b ≠ b₁}` is `2 * K - 1`. -/
theorem card_compl_one {K : ℕ} (b₁ : Fin K × Bool) :
    (Finset.univ.filter fun b : Fin K × Bool ↦ b ≠ b₁).card = 2 * K - 1 := by
  have h : (Finset.univ.filter fun b : Fin K × Bool ↦ b ≠ b₁) = Finset.univ.erase b₁ := by
    ext; simp [ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Helper: cardinality of `{b : Fin K × Bool | b ≠ b₁ ∧ b ≠ b₂}` for `b₁ ≠ b₂` is `2 * K - 2`. -/
theorem card_compl_two {K : ℕ} {b₁ b₂ : Fin K × Bool} (h12 : b₁ ≠ b₂) :
    (Finset.univ.filter fun b : Fin K × Bool ↦ b ≠ b₁ ∧ b ≠ b₂).card = 2 * K - 2 := by
  have h : (Finset.univ.filter fun b : Fin K × Bool ↦ b ≠ b₁ ∧ b ≠ b₂) =
      Finset.univ \ {b₁, b₂} := by
    ext; simp
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Finset.card_pair h12, mul_comm]

/-- Helper: cardinality of `{b : Fin K × Bool | b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃}` for pairwise distinct
`b₁, b₂, b₃` is `2 * K - 3`. -/
theorem card_compl_three {K : ℕ} {b₁ b₂ b₃ : Fin K × Bool}
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) :
    (Finset.univ.filter fun b : Fin K × Bool ↦ b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃).card = 2 * K - 3 := by
  have h : (Finset.univ.filter fun b : Fin K × Bool ↦ b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃) =
      Finset.univ \ {b₁, b₂, b₃} := by
    ext; simp [not_or]
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool,
    Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23, mul_comm]

/-- Helper: cardinality of `{b : Fin K × Bool | b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃ ∧ b ≠ b₄}` for pairwise
distinct `b₁, b₂, b₃, b₄` is `2 * K - 4`. -/
theorem card_compl_four {K : ℕ} {b₁ b₂ b₃ b₄ : Fin K × Bool}
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h14 : b₁ ≠ b₄)
    (h23 : b₂ ≠ b₃) (h24 : b₂ ≠ b₄) (h34 : b₃ ≠ b₄) :
    (Finset.univ.filter fun b : Fin K × Bool ↦
      b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃ ∧ b ≠ b₄).card = 2 * K - 4 := by
  have h : (Finset.univ.filter fun b : Fin K × Bool ↦
      b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃ ∧ b ≠ b₄) = Finset.univ \ {b₁, b₂, b₃, b₄} := by
    ext; simp [not_or]
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool,
    Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34, mul_comm]

/-- Helper: cardinality of `{b : Fin K × Bool | b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃ ∧ b ≠ b₄ ∧ b ≠ b₅}` for
pairwise distinct `b₁, b₂, b₃, b₄, b₅` is `2 * K - 5`. -/
theorem card_compl_five {K : ℕ} {b₁ b₂ b₃ b₄ b₅ : Fin K × Bool}
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h14 : b₁ ≠ b₄) (h15 : b₁ ≠ b₅)
    (h23 : b₂ ≠ b₃) (h24 : b₂ ≠ b₄) (h25 : b₂ ≠ b₅)
    (h34 : b₃ ≠ b₄) (h35 : b₃ ≠ b₅) (h45 : b₄ ≠ b₅) :
    (Finset.univ.filter fun b : Fin K × Bool ↦
      b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃ ∧ b ≠ b₄ ∧ b ≠ b₅).card = 2 * K - 5 := by
  have h : (Finset.univ.filter fun b : Fin K × Bool ↦
      b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃ ∧ b ≠ b₄ ∧ b ≠ b₅) = Finset.univ \ {b₁, b₂, b₃, b₄, b₅} := by
    ext; simp [not_or]
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool,
    Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
    Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
    Finset.card_insert_of_notMem (by simp [h34, h35]), Finset.card_pair h45, mul_comm]

private lemma circleEquiv_symm_circleVal {q : ℕ} (hq : 0 < q) (p : Fin ((q - 1) / 2) × Bool)
    (hp : 2 * circleVal q p ≠ 0) :
    (circleEquiv q hq).symm ⟨circleVal q p, hp⟩ = p := by
  apply (circleEquiv q hq).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (circleEquiv_apply q hq p).symm

/-- Helper: rewriting `modComplementSet (shiTypeB m) q` with `circleVal` when `∀ r, 2 * x r ≠ 0`. -/
noncomputable def shiTypeB_circleEquiv {m q : ℕ} (hq : 3 ≤ q) :
    {x : Fin m → ZMod q // x ∈ modComplementSet (shiTypeB m) q ∧ ∀ r, 2 * x r ≠ 0} ≃
      {f : {f : Fin m → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        ∀ r, ¬ ((f.1 r).1.1 = 0 ∧ (f.1 r).2 = true)} :=
  let hq0 : 0 < q := by omega
  let hq2 : 2 ≤ q := by omega
  { toFun := fun ⟨x, hx, h2⟩ ↦
      let f : Fin m → Fin ((q - 1) / 2) × Bool := fun r ↦ (circleEquiv q hq0).symm ⟨x r, h2 r⟩
      have hcf : ∀ r, circleVal q (f r) = x r := fun r ↦ by
        dsimp only [f]
        rw [← circleEquiv_apply q hq0]
        exact congrArg Subtype.val ((circleEquiv q hq0).apply_symm_apply ⟨x r, h2 r⟩)
      have ⟨hB, hD⟩ := mem_modComplementSet_shiTypeB_iff.mp hx
      have hD' := mem_modComplementSet_shiTypeD_iff.mp hD
      ⟨⟨f, (isValidColConfig_iff_circleVal hq2 f).mpr ⟨fun a b hab ↦ by
          rw [hcf a, hcf b]
          rcases lt_or_gt_of_ne hab with hlt | hlt
          · have ⟨h1, _, h3, h4⟩ := hD' a b hlt
            exact ⟨sub_ne_zero.mp h1, h3, h4⟩
          · have ⟨h1, _, h3, h4⟩ := hD' b a hlt
            exact ⟨(sub_ne_zero.mp h1).symm, by rwa [add_comm], by rwa [add_comm]⟩,
        fun a b hab ↦ by rw [hcf a, hcf b]; exact (hD' a b hab).2.1⟩⟩,
        fun r h1 ↦ (hB r).2 (by rw [← hcf r]; exact (circleVal_eq_one_iff hq).mpr h1)⟩
    invFun := fun ⟨⟨f, hf⟩, hno1⟩ ↦
      have ⟨hpair, hlt⟩ := (isValidColConfig_iff_circleVal hq2 f).mp hf
      ⟨fun r ↦ circleVal q (f r),
        mem_modComplementSet_shiTypeB_iff.mpr
          ⟨fun r ↦ ⟨fun h0 ↦ two_mul_circleVal_ne_zero hq0 (f r) (by rw [h0, mul_zero]),
              fun h1 ↦ hno1 r ((circleVal_eq_one_iff hq).mp h1)⟩,
            mem_modComplementSet_shiTypeD_iff.mpr fun a b hab ↦
              ⟨sub_ne_zero.mpr (hpair a b hab.ne).1, hlt a b hab,
                (hpair a b hab.ne).2.1, (hpair a b hab.ne).2.2⟩⟩,
        fun r ↦ two_mul_circleVal_ne_zero hq0 (f r)⟩
    left_inv := fun ⟨x, _, h2⟩ ↦ by
      apply Subtype.ext; funext r; dsimp only
      rw [← circleEquiv_apply q hq0]
      exact congrArg Subtype.val ((circleEquiv q hq0).apply_symm_apply ⟨x r, h2 r⟩)
    right_inv := fun ⟨⟨f, _⟩, _⟩ ↦ by
      apply Subtype.ext; apply Subtype.ext; funext r
      exact circleEquiv_symm_circleVal hq0 (f r) _ }

/-! ### 2. Equation (1.1): Characteristic quasi-polynomial of `shiTypeB m` -/

private lemma card_shiTypeB_no_halfMod {m q : ℕ} (hq : 2 * m + 1 ≤ q) (hm : 1 ≤ m) :
    Nat.card {x : Fin m → ZMod q // x ∈ modComplementSet (shiTypeB m) q ∧ ∀ r, 2 * x r ≠ 0} =
      (2 * ((q - 1) / 2 - m + 1) - 1) ^ m := by
  have hL : Fintype.card (Fin m) ≤ (q - 1) / 2 := by simp; omega
  let K0 : Fin ((q - 1) / 2 - Fintype.card (Fin m) + 1) × Bool := (⟨0, by omega⟩, true)
  let e2 : {box : Fin m → Fin ((q - 1) / 2 - Fintype.card (Fin m) + 1) × Bool //
        ∀ a, box a ≠ K0} ≃
      {f : {f : Fin m → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        ∀ r, ¬ ((f.1 r).1.1 = 0 ∧ (f.1 r).2 = true)} :=
    (boxEquiv hL).subtypeEquiv fun box ↦ (boxEquiv_avoid_zero_true_iff hL box).symm
  have h1 := (shiTypeB_circleEquiv (m := m) (q := q) (by omega)).trans e2.symm
  rw [Nat.card_congr h1, natCard_pi_pred (fun _ b ↦ b ≠ K0)]
  have hcard :
      (Finset.univ.filter fun b : Fin ((q - 1) / 2 - Fintype.card (Fin m) + 1) × Bool ↦
        b ≠ K0).card = 2 * ((q - 1) / 2 - m + 1) - 1 := by
    rw [card_compl_one]; simp
  rw [Finset.prod_const, Finset.card_univ, hcard, Fintype.card_fin]

private lemma card_shiTypeB_at_halfMod {m q : ℕ} (hq : 2 * m + 1 ≤ q) (he : Even q)
    (k : Fin m) :
    Nat.card {x : Fin m → ZMod q // x ∈ modComplementSet (shiTypeB m) q ∧ x k = halfMod q} =
      (q - 2 * m) ^ k.1 * (q - 2 * m - 1) ^ (m - (k.1 + 1)) := by
  have hm : 1 ≤ m := k.pos
  have hq4 : 4 ≤ q := by rcases he with ⟨t, rfl⟩; omega
  have hq0 : 0 < q := by omega
  let α := {r : Fin m // r ≠ k}
  have hcardα : Fintype.card α = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hL : Fintype.card α ≤ (q - 1) / 2 := by rw [hcardα]; omega
  have hM : 0 < (q - 1) / 2 := by omega
  have hboxK : (q - 1) / 2 - Fintype.card α + 1 = (q - 1) / 2 - (m - 1) + 1 := by rw [hcardα]
  let e1 : {x : Fin m → ZMod q // x ∈ modComplementSet (shiTypeB m) q ∧ x k = halfMod q} ≃
      {f : {f : α → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        (∀ a : α, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
        (∀ a : α, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false)) ∧
        (∀ a : α, k < a.1 → ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = true))} :=
    { toFun := fun ⟨x, hx, hxk⟩ ↦
        have ⟨hB, hD⟩ := mem_modComplementSet_shiTypeB_iff.mp hx
        have hD' := mem_modComplementSet_shiTypeD_iff.mp hD
        have h2 : ∀ a : α, 2 * x a.1 ≠ 0 := fun a h2a ↦ by
          rcases (two_mul_eq_zero_iff_even he (by omega)).mp h2a with h0 | hh
          · exact (hB a.1).1 h0
          · rw [← halfMod_def] at hh
            rcases lt_or_gt_of_ne a.2 with hlt | hlt
            · exact (hD' a.1 k hlt).1 (by rw [hh, hxk, sub_self])
            · exact (hD' k a.1 hlt).1 (by rw [hh, hxk, sub_self])
        let f : α → Fin ((q - 1) / 2) × Bool := fun a ↦ (circleEquiv q hq0).symm ⟨x a.1, h2 a⟩
        have hcf : ∀ a : α, circleVal q (f a) = x a.1 := fun a ↦ by
          dsimp only [f]
          rw [← circleEquiv_apply q hq0]
          exact congrArg Subtype.val ((circleEquiv q hq0).apply_symm_apply ⟨x a.1, h2 a⟩)
        ⟨⟨f, (isValidColConfig_iff_circleVal (by omega) f).mpr ⟨fun a b hab ↦ by
            rw [hcf a, hcf b]
            have hne : a.1 ≠ b.1 := fun e ↦ hab (Subtype.ext e)
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · have ⟨h1, _, h3, h4⟩ := hD' a.1 b.1 hlt
              exact ⟨sub_ne_zero.mp h1, h3, h4⟩
            · have ⟨h1, _, h3, h4⟩ := hD' b.1 a.1 hlt
              exact ⟨(sub_ne_zero.mp h1).symm, by rwa [add_comm], by rwa [add_comm]⟩,
          fun a b hab ↦ by rw [hcf a, hcf b]; exact (hD' a.1 b.1 hab).2.1⟩⟩,
          fun a h1 ↦ (hB a.1).2 (by rw [← hcf a]; exact (circleVal_eq_one_iff (by omega)).mpr h1),
          fun a hlast ↦ by
            have hl := hlast.1; dsimp only at hl
            have h1 : halfMod q + circleVal q (f a) = 1 := by
              rw [halfMod_def]
              exact (halfMod_add_circleVal_eq_one_iff he hq4).mpr ⟨by omega, hlast.2⟩
            rw [hcf a, ← hxk] at h1
            rcases lt_or_gt_of_ne a.2 with hlt | hlt
            · exact (hD' a.1 k hlt).2.2.2 (by rwa [add_comm])
            · exact (hD' k a.1 hlt).2.2.2 h1,
          fun a hka hlast ↦ by
            have hl := hlast.1; dsimp only at hl
            have h1 : halfMod q - circleVal q (f a) = 1 := by
              rw [halfMod_def]
              exact (halfMod_sub_circleVal_eq_one_iff he hq4).mpr ⟨by omega, hlast.2⟩
            rw [hcf a, ← hxk] at h1
            exact (hD' k a.1 hka).2.1 h1⟩
      invFun := fun ⟨⟨f, hf⟩, hno1, hnoF, hnoT⟩ ↦
        have ⟨hpair, hlt⟩ := (isValidColConfig_iff_circleVal (by omega) f).mp hf
        let x : Fin m → ZMod q := fun r ↦
          if h : r = k then halfMod q else circleVal q (f ⟨r, h⟩)
        ⟨x, mem_modComplementSet_shiTypeB_iff.mpr ⟨fun r ↦ by
            dsimp only [x]; split_ifs with h
            · exact ⟨halfMod_ne_zero he (by omega), halfMod_ne_one he hq4⟩
            · exact ⟨fun h0 ↦ two_mul_circleVal_ne_zero hq0 _ (by rw [h0, mul_zero]),
                fun h1 ↦ hno1 ⟨r, h⟩ ((circleVal_eq_one_iff (by omega)).mp h1)⟩,
          mem_modComplementSet_shiTypeD_iff.mpr fun a b hab ↦ by
            dsimp only [x]; split_ifs with ha hb hb
            · exact (hab.ne (ha.trans hb.symm)).elim
            · refine ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) _), ?_,
                halfMod_add_circleVal_ne_zero he (by omega) _, ?_⟩
              · intro h1
                rw [halfMod_def] at h1
                have ⟨hc, ht⟩ := (halfMod_sub_circleVal_eq_one_iff he hq4).mp h1
                exact hnoT ⟨b, hb⟩ (ha ▸ hab) ⟨by dsimp only; omega, ht⟩
              · intro h1
                rw [halfMod_def] at h1
                have ⟨hc, hf'⟩ := (halfMod_add_circleVal_eq_one_iff he hq4).mp h1
                exact hnoF ⟨b, hb⟩ ⟨by dsimp only; omega, hf'⟩
            · refine ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) _).symm, ?_,
                by rw [add_comm]; exact halfMod_add_circleVal_ne_zero he (by omega) _, ?_⟩
              · intro h1
                rw [halfMod_def] at h1
                have ⟨hc, hf'⟩ := (circleVal_sub_halfMod_eq_one_iff he hq4).mp h1
                exact hnoF ⟨a, ha⟩ ⟨by dsimp only; omega, hf'⟩
              · intro h1
                rw [add_comm, halfMod_def] at h1
                have ⟨hc, hf'⟩ := (halfMod_add_circleVal_eq_one_iff he hq4).mp h1
                exact hnoF ⟨a, ha⟩ ⟨by dsimp only; omega, hf'⟩
            · have hne' : (⟨a, ha⟩ : α) ≠ ⟨b, hb⟩ := fun e ↦ hab.ne (congrArg Subtype.val e)
              exact ⟨sub_ne_zero.mpr (hpair ⟨a, ha⟩ ⟨b, hb⟩ hne').1,
                hlt ⟨a, ha⟩ ⟨b, hb⟩ hab,
                (hpair ⟨a, ha⟩ ⟨b, hb⟩ hne').2.1,
                (hpair ⟨a, ha⟩ ⟨b, hb⟩ hne').2.2⟩⟩,
          by simp [x]⟩
      left_inv := fun ⟨x, _, hxk⟩ ↦ by
        apply Subtype.ext; funext r; dsimp only
        split_ifs with hr
        · exact hr ▸ hxk.symm
        · rw [← circleEquiv_apply q hq0]
          exact congrArg Subtype.val ((circleEquiv q hq0).apply_symm_apply ⟨x r, _⟩)
      right_inv := fun ⟨⟨f, _⟩, _, _, _⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; funext ⟨r, hr⟩; dsimp only
        simp only [hr, ↓reduceDIte]
        exact circleEquiv_symm_circleVal hq0 (f ⟨r, hr⟩) _ }
  set b0 : Fin ((q - 1) / 2 - Fintype.card α + 1) × Bool := (⟨0, by omega⟩, true)
  set bF : Fin ((q - 1) / 2 - Fintype.card α + 1) × Bool := (Fin.last _, false)
  set bT : Fin ((q - 1) / 2 - Fintype.card α + 1) × Bool := (Fin.last _, true)
  let e2_fwd : {box : α → Fin ((q - 1) / 2 - Fintype.card α + 1) × Bool //
        ∀ a : α, box a ≠ b0 ∧ box a ≠ bF ∧ (k < a.1 → box a ≠ bT)} ≃
      {f : {f : α → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        (∀ a : α, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
        (∀ a : α, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false)) ∧
        (∀ a : α, k < a.1 → ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = true))} :=
    (boxEquiv hL).subtypeEquiv fun box ↦ by
      rw [boxEquiv_avoid_zero_true_iff hL box,
        boxEquiv_avoid_last_upper_iff hL hM box (fun a : α ↦ k < a.1)
          (fun _ _ ha hab ↦ lt_of_lt_of_le ha hab)]
      exact ⟨fun h ↦ ⟨fun a ↦ (h a).1, fun a ↦ (h a).2.1, fun a ↦ (h a).2.2⟩,
        fun ⟨h1, h2, h3⟩ a ↦ ⟨h1 a, h2 a, h3 a⟩⟩
  let e2 := e1.trans e2_fwd.symm
  rw [Nat.card_congr e2,
    natCard_pi_pred (fun (a : α) b ↦ b ≠ b0 ∧ b ≠ bF ∧ (k < a.1 → b ≠ bT))]
  have hKge2 : 2 ≤ (q - 1) / 2 - Fintype.card α + 1 := by
    rw [hcardα]; rcases he with ⟨t, rfl⟩; omega
  have h2K : 2 * ((q - 1) / 2 - Fintype.card α + 1) = q - 2 * m + 2 := by
    rw [hcardα]; rcases he with ⟨t, rfl⟩; omega
  have h0F : b0 ≠ bF := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  have h0T : b0 ≠ bT := fun h ↦ by
    have hv := congrArg (fun p ↦ p.1.1) h; simp [b0, bT, Fin.val_last] at hv; omega
  have hFT : bF ≠ bT := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : α ↦ a.1 < k)]
  have hlt_val : ∀ a ∈ Finset.univ.filter (fun a : α ↦ a.1 < k),
      (Finset.univ.filter fun b ↦ b ≠ b0 ∧ b ≠ bF ∧ (k < a.1 → b ≠ bT)).card = q - 2 * m := by
    intro a ha
    have hnot : ¬ (k < a.1) := not_lt.mpr (le_of_lt (Finset.mem_filter.mp ha).2)
    simp only [hnot, IsEmpty.forall_iff, and_true, card_compl_two h0F, h2K]; omega
  have hgt_val : ∀ a ∈ Finset.univ.filter (fun a : α ↦ ¬ a.1 < k),
      (Finset.univ.filter fun b ↦ b ≠ b0 ∧ b ≠ bF ∧ (k < a.1 → b ≠ bT)).card =
        q - 2 * m - 1 := by
    intro a ha
    have hka : k < a.1 := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp ha).2) a.2.symm
    simp only [hka, forall_true_left, card_compl_three h0F h0T hFT, h2K]; omega
  rw [Finset.prod_congr rfl hlt_val, Finset.prod_congr rfl hgt_val,
    Finset.prod_const, Finset.prod_const]
  have hc1 : (Finset.univ.filter fun a : α ↦ a.1 < k).card = k.1 := by
    refine (Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp ha).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ ?_)).trans
      (card_fin_lt k)
    have hrk := (Finset.mem_filter.mp hr).2
    exact ⟨⟨r, hrk.ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩
  have hc2 : (Finset.univ.filter fun a : α ↦ ¬ a.1 < k).card = m - (k.1 + 1) := by
    refine (Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp ha).2) a.2.symm⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ ?_)).trans (card_fin_gt k)
    have hkr := (Finset.mem_filter.mp hr).2
    exact ⟨⟨r, hkr.ne'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (le_of_lt hkr)⟩, rfl⟩
  rw [hc1, hc2]

/-- Equation (1.1) (`eq:typeB_Shi`): for all `2 * m + 1 ≤ q`, the characteristic quasi-polynomial
of the type B Shi arrangement `shiTypeB m` equals `(q - 2 * m) ^ m`. -/
theorem charQuasiPoly_shiTypeB {m q : ℕ} (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly (shiTypeB m) q = (q - 2 * m) ^ m := by
  rw [charQuasiPoly_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hq0 : 0 < q := by omega
    have : NeZero q := ⟨hq0.ne'⟩
    have huniv : modComplementSet (shiTypeB 0) q = Set.univ := by
      ext x; simp
    rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, pow_zero, pow_zero]
  · by_cases ho : Odd q
    · have heq : modComplementSet (shiTypeB m) q ≃
          {x : Fin m → ZMod q // x ∈ modComplementSet (shiTypeB m) q ∧ ∀ r, 2 * x r ≠ 0} :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hx, fun r h2 ↦
            ((mem_modComplementSet_shiTypeB_iff.mp hx).1 r).1
              ((two_mul_eq_zero_iff_odd ho).mp h2)⟩
          invFun := fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, card_shiTypeB_no_halfMod hq hm]
      rcases ho with ⟨t, rfl⟩
      congr 1; omega
    · have he : Even q := Nat.not_odd_iff_even.mp ho
      rw [natCard_split_halfMod (by omega) (modComplementSet (shiTypeB m) q) Finset.univ
        (fun x hx r _ s _ hr hs ↦ by
          by_contra hne
          have hD := mem_modComplementSet_shiTypeD_iff.mp
            (mem_modComplementSet_shiTypeB_iff.mp hx).2
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact (hD r s hlt).1 (by rw [hr, hs, sub_self])
          · exact (hD s r hlt).1 (by rw [hr, hs, sub_self]))
        (fun _ _ _ _ ↦ Finset.mem_univ _)]
      have hno_eq :
          {x : Fin m → ZMod q // x ∈ modComplementSet (shiTypeB m) q ∧ ∀ r, x r ≠ halfMod q} ≃
          {x : Fin m → ZMod q // x ∈ modComplementSet (shiTypeB m) q ∧ ∀ r, 2 * x r ≠ 0} :=
        { toFun := fun ⟨x, hx, hnh⟩ ↦ ⟨x, hx, fun r h2 ↦ by
            have h2' := (two_mul_eq_zero_iff_even he (by omega)).mp h2
            rw [← halfMod_def] at h2'
            exact h2'.elim ((mem_modComplementSet_shiTypeB_iff.mp hx).1 r).1 (hnh r)⟩
          invFun := fun ⟨x, hx, h2⟩ ↦ ⟨x, hx, fun r hh ↦
            h2 r (by
              rw [hh, halfMod_def]
              exact (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl))⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr hno_eq, card_shiTypeB_no_halfMod hq hm]
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
          Nat.card {x : Fin m → ZMod q // x ∈ modComplementSet (shiTypeB m) q ∧ x k = halfMod q} =
            (q - 2 * m) ^ k.1 * (q - 2 * m - 1) ^ (m - 1 - k.1) := fun k _ ↦ by
        rw [card_shiTypeB_at_halfMod hq he k, show m - (k.1 + 1) = m - 1 - k.1 by omega]
      rw [Finset.sum_congr rfl hterm]
      have hb : 2 * ((q - 1) / 2 - m + 1) - 1 = q - 2 * m - 1 := by
        rcases he with ⟨t, rfl⟩; omega
      have hT : q - 2 * m = (q - 2 * m - 1) + 1 := by omega
      rw [hb, add_comm]
      simpa [← hT] using sum_geom_step (q - 2 * m - 1) m

end Papers.arxiv_2509_02043

