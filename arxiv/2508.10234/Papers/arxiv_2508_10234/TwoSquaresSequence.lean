module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "An Unimaginative Proof of
   Fermat's Two Squares Theorem", arXiv:2508.10234 (v1), https://arxiv.org/abs/2508.10234.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2508_10234.QuadraticResidueNegOne

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sorted Modular Residue Sequence and Equivalence with `y_1 ≤ R < y_2`

This module formalizes the setup and equivalence reduction from
`main.tex` (`arXiv:2508.10234v1`, lines 49–52):

1. Given a prime `p ≡ 1 (mod 4)` and `u` with `p ∣ u ^ 2 + 1`, set `R := p.sqrt`. Any positive
   solution `p = a ^ 2 + b ^ 2` satisfies `1 ≤ a, b ≤ R`, `a ≠ b`, and exactly one of
   `b ≡ u * a [MOD p]` or `a ≡ u * b [MOD p]`; conversely, `1 ≤ a, b ≤ R` with
   `b ≡ u * a [MOD p]` forces `a ^ 2 + b ^ 2 = p`.
2. Enumerating the `R` distinct values `y(x) = (u * x) % p` (`1 ≤ x ≤ R`) in strictly increasing
   order `0 < y_0 < y_1 < ... < y_{R-1} < p` with induced partners `x_i = (u * (p - y_i)) % p`
   shows `x_i ^ 2 + y_i ^ 2 = p` whenever `y_i ≤ R`, and proves that Fermat's two squares
   statement (existence and uniqueness up to order) is equivalent to `y_0 ≤ R < y_1`.

## Main declarations

- `Papers.arxiv_2508_10234.two_le_sqrt_of_prime_mod_four`,
  `Papers.arxiv_2508_10234.sqrt_sq_lt_prime`,
  `Papers.arxiv_2508_10234.sqrt_lt_prime_of_mod_four`,
  `Papers.arxiv_2508_10234.zmod_sq_eq_neg_one_of_dvd`: elementary square-root and modular bounds.
- `Papers.arxiv_2508_10234.eq_sq_add_sq_bounds`,
  `Papers.arxiv_2508_10234.eq_sq_add_sq_mod_dichotomy`,
  `Papers.arxiv_2508_10234.eq_sq_add_sq_of_le_sqrt_of_zmod`: characterization of solutions
  `p = a ^ 2 + b ^ 2` via `b ≡ u * a [MOD p]`.
- `Papers.arxiv_2508_10234.yVal`, `Papers.arxiv_2508_10234.yImage`,
  `Papers.arxiv_2508_10234.ySeq`, `Papers.arxiv_2508_10234.xSeq`: the modular map `y(x)` and
  sorted enumeration `0 < y_0 < ... < y_{R-1} < p` with induced partners `x_i`.
- `Papers.arxiv_2508_10234.xSeq_sq_add_ySeq_sq_zmod_eq_zero`,
  `Papers.arxiv_2508_10234.xSeq_sq_add_ySeq_sq_eq_of_le`,
  `Papers.arxiv_2508_10234.twoSquares_iff_ySeq_zero_le_and_lt_one`: modular orthogonality,
  solution property for `y_i ≤ R`, and equivalence of the theorem with `y_0 ≤ R < y_1`.

## Source correspondence

- `main.tex`, lines 49–52 (`arXiv:2508.10234v1`):
  `eq_sq_add_sq_bounds`, `eq_sq_add_sq_mod_dichotomy`, `eq_sq_add_sq_of_le_sqrt_of_zmod`,
  `yVal`, `ySeq`, `xSeq`, `xSeq_sq_add_ySeq_sq_zmod_eq_zero`, `xSeq_sq_add_ySeq_sq_eq_of_le`,
  `twoSquares_iff_ySeq_zero_le_and_lt_one`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2508_10234

/-! ### Elementary Bounds on `R = Nat.sqrt p` and Quadratic Solutions -/

/-- For a prime `p ≡ 1 (mod 4)`, `2 ≤ p.sqrt`. -/
theorem two_le_sqrt_of_prime_mod_four {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    2 ≤ p.sqrt := by
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  exact Nat.le_sqrt'.mpr (by omega)

/-- For a prime `p`, `p.sqrt ^ 2 < p`. -/
theorem sqrt_sq_lt_prime {p : ℕ} (hp : p.Prime) : p.sqrt ^ 2 < p := by
  refine lt_of_le_of_ne (Nat.sqrt_le' p) ?_
  intro hsq
  have hdvd : p.sqrt ∣ p := ⟨p.sqrt, by linarith [hsq]⟩
  rcases hp.eq_one_or_self_of_dvd p.sqrt hdvd with h1 | hp'
  · rw [h1, one_pow] at hsq
    exact hp.ne_one hsq.symm
  · rw [hp'] at hsq
    have h1lt : 1 < p := hp.one_lt
    nlinarith

/-- For a prime `p ≡ 1 (mod 4)`, `p.sqrt < p`. -/
theorem sqrt_lt_prime_of_mod_four {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    p.sqrt < p := by
  have h2 := two_le_sqrt_of_prime_mod_four hp hp4
  have hsq := sqrt_sq_lt_prime hp
  nlinarith

/-- Divisibility `p ∣ u ^ 2 + 1` implies `(u : ZMod p) ^ 2 = -1`. -/
theorem zmod_sq_eq_neg_one_of_dvd {p u : ℕ} (hu : p ∣ u ^ 2 + 1) :
    (u : ZMod p) ^ 2 = -1 := by
  have h0 : ((u ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hu
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
  exact eq_neg_of_add_eq_zero_left (by linear_combination h0)

private lemma zmod_unit_ne_zero {p u : ℕ} (hp : p.Prime) (hu : p ∣ u ^ 2 + 1) :
    (u : ZMod p) ≠ 0 := by
  intro hz
  have hsq := zmod_sq_eq_neg_one_of_dvd hu
  rw [hz, zero_pow two_ne_zero] at hsq
  have hdvd : p ∣ 1 := by
    have h0 : ((1 : ℕ) : ZMod p) = 0 := by
      calc
        ((1 : ℕ) : ZMod p) = -(-1 : ZMod p) := by ring
        _ = -(0 : ZMod p) := by rw [← hsq]
        _ = 0 := neg_zero
    exact (ZMod.natCast_eq_zero_iff 1 p).mp h0
  exact hp.ne_one (Nat.dvd_one.mp hdvd)

/-- Any positive representation `p = a ^ 2 + b ^ 2` for a prime `p ≡ 1 (mod 4)` satisfies
`1 ≤ a ≤ p.sqrt`, `1 ≤ b ≤ p.sqrt`, and `a ≠ b`. -/
theorem eq_sq_add_sq_bounds {p a b : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : 0 < a) (hb : 0 < b) (hab : p = a ^ 2 + b ^ 2) :
    1 ≤ a ∧ a ≤ p.sqrt ∧ 1 ≤ b ∧ b ≤ p.sqrt ∧ a ≠ b := by
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  have ha_sq : a ^ 2 ≤ p := by nlinarith
  have hb_sq : b ^ 2 ≤ p := by nlinarith
  have hne : a ≠ b := by
    intro heq
    rw [heq] at hab
    have hdvd : 2 ∣ p := ⟨b ^ 2, by linarith⟩
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  exact ⟨ha, Nat.le_sqrt'.mpr ha_sq, hb, Nat.le_sqrt'.mpr hb_sq, hne⟩

/-- For `p = a ^ 2 + b ^ 2` with `0 < a, b` and `p ∣ u ^ 2 + 1` (`p` prime, `p % 4 = 1`),
`b ≡ u * a` or `a ≡ u * b` in `ZMod p`, and never both. -/
theorem eq_sq_add_sq_mod_dichotomy {p u a b : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hu : p ∣ u ^ 2 + 1) (ha : 0 < a) (hb : 0 < b) (hab : p = a ^ 2 + b ^ 2) :
    ((b : ZMod p) = (u : ZMod p) * (a : ZMod p) ∨
      (a : ZMod p) = (u : ZMod p) * (b : ZMod p)) ∧
    ¬ ((b : ZMod p) = (u : ZMod p) * (a : ZMod p) ∧
      (a : ZMod p) = (u : ZMod p) * (b : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : (u : ZMod p) ^ 2 = -1 := zmod_sq_eq_neg_one_of_dvd hu
  have hbounds := eq_sq_add_sq_bounds hp hp4 ha hb hab
  have hp0 : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have hcast : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := by
      rw [← hab]
      exact ZMod.natCast_self p
    simpa only [Nat.cast_add, Nat.cast_pow] using hcast
  have hprod : ((b : ZMod p) - (u : ZMod p) * (a : ZMod p)) *
      ((b : ZMod p) + (u : ZMod p) * (a : ZMod p)) = 0 := by
    calc
      ((b : ZMod p) - (u : ZMod p) * (a : ZMod p)) *
          ((b : ZMod p) + (u : ZMod p) * (a : ZMod p))
          = (b : ZMod p) ^ 2 - (u : ZMod p) ^ 2 * (a : ZMod p) ^ 2 := by ring
      _ = (b : ZMod p) ^ 2 - (-1) * (a : ZMod p) ^ 2 := by rw [hsq]
      _ = (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 := by ring
      _ = 0 := hp0
  have hor : (b : ZMod p) = (u : ZMod p) * (a : ZMod p) ∨
      (a : ZMod p) = (u : ZMod p) * (b : ZMod p) := by
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · refine Or.inr ?_
      have hneg : (b : ZMod p) = -((u : ZMod p) * (a : ZMod p)) := eq_neg_of_add_eq_zero_left h2
      calc
        (a : ZMod p) = -((-1 : ZMod p) * (a : ZMod p)) := by ring
        _ = -((u : ZMod p) ^ 2 * (a : ZMod p)) := by rw [hsq]
        _ = (u : ZMod p) * (-((u : ZMod p) * (a : ZMod p))) := by ring
        _ = (u : ZMod p) * (b : ZMod p) := by rw [← hneg]
  have hnotboth : ¬ ((b : ZMod p) = (u : ZMod p) * (a : ZMod p) ∧
      (a : ZMod p) = (u : ZMod p) * (b : ZMod p)) := by
    rintro ⟨h1, h2⟩
    have h2a : (2 : ZMod p) * (a : ZMod p) = 0 := by
      calc
        (2 : ZMod p) * (a : ZMod p) = (a : ZMod p) - (-1 : ZMod p) * (a : ZMod p) := by ring
        _ = (a : ZMod p) - (u : ZMod p) ^ 2 * (a : ZMod p) := by rw [hsq]
        _ = (a : ZMod p) - (u : ZMod p) * ((u : ZMod p) * (a : ZMod p)) := by ring
        _ = (a : ZMod p) - (u : ZMod p) * (b : ZMod p) := by rw [← h1]
        _ = 0 := sub_eq_zero.mpr h2
    have ha0 : (a : ZMod p) = 0 := by
      rcases mul_eq_zero.mp h2a with h2z | haz
      · have h5 := five_le_of_prime_mod_four_eq_one hp hp4
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
        have hle : p ≤ 2 := Nat.le_of_dvd zero_lt_two hdvd
        omega
      · exact haz
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha0
    have hlt := sqrt_lt_prime_of_mod_four hp hp4
    have hle : p ≤ a := Nat.le_of_dvd ha hdvd
    omega
  exact ⟨hor, hnotboth⟩

/-- Conversely, any `1 ≤ a ≤ p.sqrt` and `1 ≤ b ≤ p.sqrt` with `(b : ZMod p) = u * a` satisfy
`a ^ 2 + b ^ 2 = p`. -/
theorem eq_sq_add_sq_of_le_sqrt_of_zmod {p u a b : ℕ} (hp : p.Prime) (hu : p ∣ u ^ 2 + 1)
    (ha1 : 1 ≤ a) (haR : a ≤ p.sqrt) (hb1 : 1 ≤ b) (hbR : b ≤ p.sqrt)
    (hmod : (b : ZMod p) = (u : ZMod p) * (a : ZMod p)) :
    a ^ 2 + b ^ 2 = p := by
  have hsq : (u : ZMod p) ^ 2 = -1 := zmod_sq_eq_neg_one_of_dvd hu
  have hz : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, hmod]
    calc
      (a : ZMod p) ^ 2 + ((u : ZMod p) * (a : ZMod p)) ^ 2
          = (1 + (u : ZMod p) ^ 2) * (a : ZMod p) ^ 2 := by ring
      _ = (1 + (-1)) * (a : ZMod p) ^ 2 := by rw [hsq]
      _ = 0 := by ring
  have hdvd : p ∣ a ^ 2 + b ^ 2 := (ZMod.natCast_eq_zero_iff _ p).mp hz
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < a ^ 2 + b ^ 2 := by nlinarith
  have hupper : a ^ 2 + b ^ 2 < 2 * p := by
    have hlt := sqrt_sq_lt_prime hp
    nlinarith
  have hk1 : k = 1 := by
    have hp0 : 0 < p := hp.pos
    nlinarith
  rw [hk, hk1, mul_one]

/-! ### The Map `y(x) = (u * x) % p`, Sorted Sequence `y_1 < ... < y_R`, and Induced `x_i` -/

/-- The modular residue map `y(x) = (u * x) % p` on integers `1 ≤ x ≤ p.sqrt`. -/
def yVal (p u x : ℕ) : ℕ :=
  (u * x) % p

/-- Definitional unfolding of `yVal`. -/
theorem yVal_def (p u x : ℕ) : yVal p u x = (u * x) % p := by
  unfold yVal
  rfl

/-- For `1 ≤ x ≤ p.sqrt`, `yVal p u x` lies in `1 .. p - 1`. -/
theorem one_le_yVal_and_lt {p u x : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1)
    (hx1 : 1 ≤ x) (hxR : x ≤ p.sqrt) :
    1 ≤ yVal p u x ∧ yVal p u x < p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlt_p : x < p := lt_of_le_of_lt hxR (sqrt_lt_prime_of_mod_four hp hp4)
  have hlt : yVal p u x < p := Nat.mod_lt _ hp.pos
  have hne0 : yVal p u x ≠ 0 := by
    intro hz
    have hcast : ((yVal p u x : ℕ) : ZMod p) = 0 := by rw [hz, Nat.cast_zero]
    rw [yVal_def, ← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_mul] at hcast
    rcases mul_eq_zero.mp hcast with hu0 | hx0
    · exact zmod_unit_ne_zero hp hu hu0
    · have hdvd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp hx0
      have hle : p ≤ x := Nat.le_of_dvd hx1 hdvd
      omega
  omega

/-- Cast compatibility `(yVal p u x : ZMod p) = (u : ZMod p) * (x : ZMod p)`. -/
theorem yVal_zmod {p u x : ℕ} (hp : p.Prime) :
    (yVal p u x : ZMod p) = (u : ZMod p) * (x : ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [yVal_def, ← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_mul]

/-- The map `x ↦ yVal p u x` is injective on `1 ≤ x ≤ p.sqrt`. -/
theorem yVal_injOn {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    Set.InjOn (yVal p u) (Finset.Icc 1 p.sqrt : Set ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
  have hlt_p := sqrt_lt_prime_of_mod_four hp hp4
  have hcast : (yVal p u a : ZMod p) = (yVal p u b : ZMod p) := by rw [hab]
  rw [yVal_zmod hp, yVal_zmod hp] at hcast
  have heq_z : (a : ZMod p) = (b : ZMod p) := mul_left_cancel₀ (zmod_unit_ne_zero hp hu) hcast
  have hv := congrArg ZMod.val heq_z
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv

/-- Image `{y(x) | 1 ≤ x ≤ p.sqrt}` in `ℕ`. -/
def yImage (p u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 p.sqrt).image (yVal p u)

/-- Definitional unfolding of `yImage`. -/
theorem yImage_def (p u : ℕ) : yImage p u = (Finset.Icc 1 p.sqrt).image (yVal p u) := by
  unfold yImage
  rfl

/-- The image `yImage p u` has exact cardinality `p.sqrt`. -/
theorem card_yImage {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    (yImage p u).card = p.sqrt := by
  rw [yImage_def, Finset.card_image_of_injOn (yVal_injOn hp hp4 hu), Nat.card_Icc]
  omega

/-- The strictly increasing sequence `0 < y_0 < y_1 < ... < y_{R-1} < p` enumerating
`yImage p u`. -/
noncomputable def ySeq {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    Fin p.sqrt → ℕ :=
  (yImage p u).orderEmbOfFin (card_yImage hp hp4 hu)

/-- Definitional unfolding of `ySeq`. -/
theorem ySeq_def {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    ySeq hp hp4 hu = (yImage p u).orderEmbOfFin (card_yImage hp hp4 hu) := by
  unfold ySeq
  rfl

/-- The induced partner sequence `(x_i)` defined explicitly by `x_i = (u * (p - y_i)) % p`. -/
noncomputable def xSeq {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1)
    (i : Fin p.sqrt) : ℕ :=
  (u * (p - ySeq hp hp4 hu i)) % p

/-- Definitional unfolding of `xSeq`. -/
theorem xSeq_def {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1)
    (i : Fin p.sqrt) :
    xSeq hp hp4 hu i = (u * (p - ySeq hp hp4 hu i)) % p := by
  unfold xSeq
  rfl

/-- `ySeq` is strictly monotone (`y_i < y_j` for `i < j`). -/
theorem ySeq_strictMono {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    StrictMono (ySeq hp hp4 hu) :=
  ((yImage p u).orderEmbOfFin (card_yImage hp hp4 hu)).strictMono

/-- Every `ySeq i` lies in `{1, ..., p - 1}` and equals `yVal p u (xSeq i)`. -/
theorem ySeq_mem_bounds_and_xSeq {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hu : p ∣ u ^ 2 + 1) (i : Fin p.sqrt) :
    1 ≤ ySeq hp hp4 hu i ∧ ySeq hp hp4 hu i < p ∧
    1 ≤ xSeq hp hp4 hu i ∧ xSeq hp hp4 hu i ≤ p.sqrt ∧
    yVal p u (xSeq hp hp4 hu i) = ySeq hp hp4 hu i := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmem : ySeq hp hp4 hu i ∈ yImage p u :=
    Finset.orderEmbOfFin_mem (yImage p u) (card_yImage hp hp4 hu) i
  rw [yImage_def, Finset.mem_image] at hmem
  obtain ⟨x, hxIcc, hxy⟩ := hmem
  rw [Finset.mem_Icc] at hxIcc
  have hyb := one_le_yVal_and_lt hp hp4 hu hxIcc.1 hxIcc.2
  rw [hxy] at hyb
  have hlt_p : x < p := lt_of_le_of_lt hxIcc.2 (sqrt_lt_prime_of_mod_four hp hp4)
  have hsq : (u : ZMod p) ^ 2 = -1 := zmod_sq_eq_neg_one_of_dvd hu
  have hy_z : (ySeq hp hp4 hu i : ZMod p) = (u : ZMod p) * (x : ZMod p) := by
    rw [← hxy, yVal_zmod hp]
  have hx_eq : xSeq hp hp4 hu i = x := by
    rw [xSeq, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_sub (le_of_lt hyb.2),
      ZMod.natCast_self, zero_sub, hy_z]
    have hcalc : (u : ZMod p) * -((u : ZMod p) * (x : ZMod p)) = (x : ZMod p) := by
      calc
        (u : ZMod p) * -((u : ZMod p) * (x : ZMod p))
            = -((u : ZMod p) ^ 2) * (x : ZMod p) := by ring
        _ = -(-1 : ZMod p) * (x : ZMod p) := by rw [hsq]
        _ = (x : ZMod p) := by ring
    rw [hcalc]
    exact ZMod.val_natCast_of_lt hlt_p
  refine ⟨hyb.1, hyb.2, ?_, ?_, ?_⟩ <;> rw [hx_eq]
  · exact hxIcc.1
  · exact hxIcc.2
  · exact hxy

/-- Every `x ∈ Finset.Icc 1 p.sqrt` occurs as `xSeq hp hp4 hu i` for a unique `i`. -/
theorem exists_unique_xSeq_eq {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hu : p ∣ u ^ 2 + 1) {x : ℕ} (hx1 : 1 ≤ x) (hxR : x ≤ p.sqrt) :
    ∃! i : Fin p.sqrt, xSeq hp hp4 hu i = x := by
  have hy_mem : yVal p u x ∈ yImage p u := by
    rw [yImage_def, Finset.mem_image]
    exact ⟨x, Finset.mem_Icc.mpr ⟨hx1, hxR⟩, rfl⟩
  have hrange := Finset.range_orderEmbOfFin (yImage p u) (card_yImage hp hp4 hu)
  have hmem_range : yVal p u x ∈ Set.range (ySeq hp hp4 hu) := by
    change yVal p u x ∈ Set.range ((yImage p u).orderEmbOfFin (card_yImage hp hp4 hu))
    rw [hrange]
    exact hy_mem
  obtain ⟨i, hi⟩ := hmem_range
  refine ⟨i, ?_, ?_⟩
  · have hyb := ySeq_mem_bounds_and_xSeq hp hp4 hu i
    apply yVal_injOn hp hp4 hu (Finset.mem_Icc.mpr ⟨hyb.2.2.1, hyb.2.2.2.1⟩)
      (Finset.mem_Icc.mpr ⟨hx1, hxR⟩)
    rw [hyb.2.2.2.2]
    exact hi
  · intro j hj
    apply (ySeq_strictMono hp hp4 hu).injective
    have hyj := (ySeq_mem_bounds_and_xSeq hp hp4 hu j).2.2.2.2
    rw [← hyj, hj]
    exact hi.symm

/-- Every pair `(x_i, y_i)` satisfies `x_i ^ 2 + y_i ^ 2 ≡ 0 [MOD p]` (as `0` in `ZMod p`). -/
theorem xSeq_sq_add_ySeq_sq_zmod_eq_zero {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hu : p ∣ u ^ 2 + 1) (i : Fin p.sqrt) :
    (xSeq hp hp4 hu i : ZMod p) ^ 2 + (ySeq hp hp4 hu i : ZMod p) ^ 2 = 0 := by
  have hb := ySeq_mem_bounds_and_xSeq hp hp4 hu i
  have hsq : (u : ZMod p) ^ 2 = -1 := zmod_sq_eq_neg_one_of_dvd hu
  rw [← hb.2.2.2.2, yVal_zmod hp]
  calc
    (xSeq hp hp4 hu i : ZMod p) ^ 2 + ((u : ZMod p) * (xSeq hp hp4 hu i : ZMod p)) ^ 2
        = (1 + (u : ZMod p) ^ 2) * (xSeq hp hp4 hu i : ZMod p) ^ 2 := by ring
    _ = (1 + (-1)) * (xSeq hp hp4 hu i : ZMod p) ^ 2 := by rw [hsq]
    _ = 0 := by ring

/-- Whenever `y_i ≤ R`, the pair `(x_i, y_i)` satisfies `x_i ^ 2 + y_i ^ 2 = p`. -/
theorem xSeq_sq_add_ySeq_sq_eq_of_le {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hu : p ∣ u ^ 2 + 1) {i : Fin p.sqrt} (hle : ySeq hp hp4 hu i ≤ p.sqrt) :
    xSeq hp hp4 hu i ^ 2 + ySeq hp hp4 hu i ^ 2 = p := by
  have hb := ySeq_mem_bounds_and_xSeq hp hp4 hu i
  refine eq_sq_add_sq_of_le_sqrt_of_zmod hp hu hb.2.2.1 hb.2.2.2.1 hb.1 hle ?_
  rw [← hb.2.2.2.2, yVal_zmod hp]

/-- Equivalence between Fermat's two squares statement (existence + uniqueness up to order) and
the double inequality `y_0 ≤ R < y_1`. -/
theorem twoSquares_iff_ySeq_zero_le_and_lt_one {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hu : p ∣ u ^ 2 + 1) :
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + b ^ 2 ∧
      ∀ a' b' : ℕ, 0 < a' → 0 < b' → p = a' ^ 2 + b' ^ 2 →
        (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ↔
      (ySeq hp hp4 hu ⟨0, lt_of_lt_of_le zero_lt_two (two_le_sqrt_of_prime_mod_four hp hp4)⟩ ≤
        p.sqrt ∧
      p.sqrt <
        ySeq hp hp4 hu ⟨1, lt_of_lt_of_le one_lt_two (two_le_sqrt_of_prime_mod_four hp hp4)⟩) := by
  have h2R := two_le_sqrt_of_prime_mod_four hp hp4
  let i0 : Fin p.sqrt := ⟨0, lt_of_lt_of_le zero_lt_two h2R⟩
  let i1 : Fin p.sqrt := ⟨1, lt_of_lt_of_le one_lt_two h2R⟩
  have hmono := ySeq_strictMono hp hp4 hu
  constructor
  · rintro ⟨a, b, ha, hb, hab, huniq⟩
    have hbd := eq_sq_add_sq_bounds hp hp4 ha hb hab
    have hdich := eq_sq_add_sq_mod_dichotomy hp hp4 hu ha hb hab
    have hex_sol : ∃ j : Fin p.sqrt, ySeq hp hp4 hu j ≤ p.sqrt := by
      rcases hdich.1 with hba | hab_mod
      · obtain ⟨j, hj, _⟩ := exists_unique_xSeq_eq hp hp4 hu hbd.1 hbd.2.1
        have hyj : ySeq hp hp4 hu j = b := by
          have hyb := ySeq_mem_bounds_and_xSeq hp hp4 hu j
          have hlt_p := sqrt_lt_prime_of_mod_four hp hp4
          have hmodz : (ySeq hp hp4 hu j : ZMod p) = (b : ZMod p) := by
            rw [← hyb.2.2.2.2, yVal_zmod hp, hj, hba]
          have hv := congrArg ZMod.val hmodz
          rwa [ZMod.val_natCast_of_lt hyb.2.1, ZMod.val_natCast_of_lt (by omega)] at hv
        exact ⟨j, hyj ▸ hbd.2.2.2.1⟩
      · obtain ⟨j, hj, _⟩ := exists_unique_xSeq_eq hp hp4 hu hbd.2.2.1 hbd.2.2.2.1
        have hyj : ySeq hp hp4 hu j = a := by
          have hyb := ySeq_mem_bounds_and_xSeq hp hp4 hu j
          have hlt_p := sqrt_lt_prime_of_mod_four hp hp4
          have hmodz : (ySeq hp hp4 hu j : ZMod p) = (a : ZMod p) := by
            rw [← hyb.2.2.2.2, yVal_zmod hp, hj, hab_mod]
          have hv := congrArg ZMod.val hmodz
          rwa [ZMod.val_natCast_of_lt hyb.2.1, ZMod.val_natCast_of_lt (by omega)] at hv
        exact ⟨j, hyj ▸ hbd.2.1⟩
    obtain ⟨j, hj⟩ := hex_sol
    have h0le : ySeq hp hp4 hu i0 ≤ p.sqrt :=
      le_trans (hmono.monotone (show i0 ≤ j from Nat.zero_le j.1)) hj
    have hlt1 : p.sqrt < ySeq hp hp4 hu i1 := by
      by_contra hle1
      push Not at hle1
      have heq0 := xSeq_sq_add_ySeq_sq_eq_of_le hp hp4 hu h0le
      have heq1 := xSeq_sq_add_ySeq_sq_eq_of_le hp hp4 hu hle1
      have hb0 := ySeq_mem_bounds_and_xSeq hp hp4 hu i0
      have hb1 := ySeq_mem_bounds_and_xSeq hp hp4 hu i1
      have h0_split := huniq (xSeq hp hp4 hu i0) (ySeq hp hp4 hu i0)
        hb0.2.2.1 hb0.1 heq0.symm
      have h1_split := huniq (xSeq hp hp4 hu i1) (ySeq hp hp4 hu i1)
        hb1.2.2.1 hb1.1 heq1.symm
      have hy01 : ySeq hp hp4 hu i0 < ySeq hp hp4 hu i1 :=
        hmono (Fin.mk_lt_mk.mpr zero_lt_one)
      have hx0_mod : (ySeq hp hp4 hu i0 : ZMod p) =
          (u : ZMod p) * (xSeq hp hp4 hu i0 : ZMod p) := by
        rw [← hb0.2.2.2.2, yVal_zmod hp]
      have hx1_mod : (ySeq hp hp4 hu i1 : ZMod p) =
          (u : ZMod p) * (xSeq hp hp4 hu i1 : ZMod p) := by
        rw [← hb1.2.2.2.2, yVal_zmod hp]
      rcases h0_split with ⟨hx0a, hy0b⟩ | ⟨hx0b, hy0a⟩ <;>
        rcases h1_split with ⟨hx1a, hy1b⟩ | ⟨hx1b, hy1a⟩
      · omega
      · rw [hx0a, hy0b] at hx0_mod
        rw [hx1b, hy1a] at hx1_mod
        exact hdich.2 ⟨hx0_mod, hx1_mod⟩
      · rw [hx0b, hy0a] at hx0_mod
        rw [hx1a, hy1b] at hx1_mod
        exact hdich.2 ⟨hx1_mod, hx0_mod⟩
      · omega
    exact ⟨h0le, hlt1⟩
  · rintro ⟨h0le, hlt1⟩
    change p.sqrt < ySeq hp hp4 hu i1 at hlt1
    have hb0 := ySeq_mem_bounds_and_xSeq hp hp4 hu i0
    have heq0 := xSeq_sq_add_ySeq_sq_eq_of_le hp hp4 hu h0le
    refine ⟨xSeq hp hp4 hu i0, ySeq hp hp4 hu i0, hb0.2.2.1, hb0.1, heq0.symm, ?_⟩
    intro a' b' ha' hb' hab'
    have hbd' := eq_sq_add_sq_bounds hp hp4 ha' hb' hab'
    have hdich' := eq_sq_add_sq_mod_dichotomy hp hp4 hu ha' hb' hab'
    have hlt_p := sqrt_lt_prime_of_mod_four hp hp4
    rcases hdich'.1 with hba | hab_mod
    · obtain ⟨j, hj, _⟩ := exists_unique_xSeq_eq hp hp4 hu hbd'.1 hbd'.2.1
      have hbj := ySeq_mem_bounds_and_xSeq hp hp4 hu j
      have hyj : ySeq hp hp4 hu j = b' := by
        have hmodz : (ySeq hp hp4 hu j : ZMod p) = (b' : ZMod p) := by
          rw [← hbj.2.2.2.2, yVal_zmod hp, hj, hba]
        have hv := congrArg ZMod.val hmodz
        rwa [ZMod.val_natCast_of_lt hbj.2.1, ZMod.val_natCast_of_lt (by omega)] at hv
      have hj0 : j = i0 := by
        by_contra hne
        have h1le : i1 ≤ j := by
          change 1 ≤ j.1
          have : j.1 ≠ 0 := fun hz ↦ hne (Fin.ext hz)
          omega
        have hle_y : ySeq hp hp4 hu i1 ≤ ySeq hp hp4 hu j := hmono.monotone h1le
        rw [hyj] at hle_y
        omega
      subst hj0
      exact Or.inl ⟨hj.symm, hyj.symm⟩
    · obtain ⟨j, hj, _⟩ := exists_unique_xSeq_eq hp hp4 hu hbd'.2.2.1 hbd'.2.2.2.1
      have hbj := ySeq_mem_bounds_and_xSeq hp hp4 hu j
      have hyj : ySeq hp hp4 hu j = a' := by
        have hmodz : (ySeq hp hp4 hu j : ZMod p) = (a' : ZMod p) := by
          rw [← hbj.2.2.2.2, yVal_zmod hp, hj, hab_mod]
        have hv := congrArg ZMod.val hmodz
        rwa [ZMod.val_natCast_of_lt hbj.2.1, ZMod.val_natCast_of_lt (by omega)] at hv
      have hj0 : j = i0 := by
        by_contra hne
        have h1le : i1 ≤ j := by
          change 1 ≤ j.1
          have : j.1 ≠ 0 := fun hz ↦ hne (Fin.ext hz)
          omega
        have hle_y : ySeq hp hp4 hu i1 ≤ ySeq hp hp4 hu j := hmono.monotone h1le
        rw [hyj] at hle_y
        omega
      subst hj0
      exact Or.inr ⟨hyj.symm, hj.symm⟩

end Papers.arxiv_2508_10234
