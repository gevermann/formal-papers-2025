module

public import Papers.arxiv_2508_16323.FareyAndPlucker

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.FinCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferit Öztürk, "Curves on surfaces with
   prescribed pairwise intersection numbers", arXiv:2508.16323,
   https://arxiv.org/abs/2508.16323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Local `p`-adic Realizability and Chinese Remainder Lifting for `N`-Schemes

Establishes the repaired local-to-global characterization of torus realizability (`Section 2.5` of
`arXiv:2508.16323v1`, `kesisen.tex`):

## Main declarations
- `pAdicRealizable_of_exists_unit`: a single entry not divisible by prime `p` suffices for
  `PAdicRealizable m p` under `HasTriangle` and `HasSquare`.
- `pAdicRealizable_of_le_prime`: every prime `p ≥ N` automatically satisfies `PAdicRealizable m p`
  under `HasTriangle`, `HasSquare`, and `m.AllNonzero`.
- `realizableOnTorus_of_pAdicRealizable_primes`: Chinese Remainder Theorem globalization lifting
  primitive `ZMod (p ^ k)` solutions for all `p < N` to global primitive integer vectors.
- `realizableOnTorus_iff_pAdicRealizable`: exact torus realizability criterion for all `N ≥ 2`.
-/

public section

namespace Papers.arxiv_2508_16323

private lemma allnz {N : ℕ} {m : NScheme N} (hnz : m.AllNonzero) {i j : Fin N}
    (hij : i < j) : m i j ≠ 0 := (m.allNonzero_def.mp hnz) hij

private lemma fin_ne_of_val {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private def permToZeroOne {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (_hij : i ≠ j) :
    Equiv.Perm (Fin N) :=
  let τ₁ := Equiv.swap (⟨0, by omega⟩ : Fin N) i
  τ₁ * Equiv.swap (⟨1, by omega⟩ : Fin N) (τ₁ j)

private lemma permToZeroOne_zero {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    permToZeroOne hN hij ⟨0, by omega⟩ = i := by
  let z0 : Fin N := ⟨0, by omega⟩; let z1 : Fin N := ⟨1, by omega⟩; let τ₁ := Equiv.swap z0 i
  have hne0j : z0 ≠ τ₁ j := fun heq ↦
    hij (τ₁.injective ((Equiv.swap_apply_right z0 i).trans heq))
  change τ₁ (Equiv.swap z1 (τ₁ j) z0) = i
  rw [Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val (by simp [z0, z1])) hne0j,
    Equiv.swap_apply_left]

private lemma permToZeroOne_one {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    permToZeroOne hN hij ⟨1, by omega⟩ = j := by
  let z0 : Fin N := ⟨0, by omega⟩; let z1 : Fin N := ⟨1, by omega⟩
  change Equiv.swap z0 i (Equiv.swap z1 (Equiv.swap z0 i j) z1) = j
  rw [Equiv.swap_apply_left, Equiv.swap_apply_self]

private lemma perm_inv_cancel {N : ℕ} (m : NScheme N) (σ : Equiv.Perm (Fin N)) :
    (m.perm σ).perm σ⁻¹ = m := by ext i j hij; simp

private lemma zmod_isUnit_intCast_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (z : ℤ) :
    IsUnit (z : ZMod (p ^ k)) ↔ ¬ (p : ℤ) ∣ z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val (z : ZMod (p ^ k))]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk, ← Int.ofNat_dvd, ZMod.val_intCast,
    int_dvd_emod_iff (Int.natCast_dvd.mpr (dvd_pow_self p (by omega)))]

/-- An integer cast to `ZMod p` (prime `p`) is a unit iff `¬ (p : ℤ) ∣ z`. -/
theorem zmod_prime_isUnit_iff {p : ℕ} (hp : p.Prime) (z : ℤ) :
    IsUnit (z : ZMod p) ↔ ¬ (p : ℤ) ∣ z := by
  have : NeZero p := ⟨hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val (z : ZMod p)]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd, ← Int.ofNat_dvd,
    ZMod.val_intCast, int_dvd_emod_iff (dvd_rfl : (p : ℤ) ∣ (p : ℤ))]

/-- In `ZMod (p ^ k)` (`p` prime, `1 ≤ k`), `p ∣ a.val` iff `¬ IsUnit a`. -/
theorem zmod_prime_dvd_val_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (a : ZMod (p ^ k)) :
    p ∣ a.val ↔ ¬ IsUnit a := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  conv_rhs => rw [← ZMod.natCast_zmod_val a]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk, not_not]

private lemma zmod_one_not_dvd_val {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ¬ p ∣ (1 : ZMod (p ^ k)).val :=
  mt (zmod_prime_dvd_val_iff hp hk 1).mp (not_not.mpr isUnit_one)

/-- A unit in `ZMod p` (`p` prime) is nonzero. -/
theorem zmod_ne_zero_of_isUnit {p : ℕ} (hp : p.Prime) {x : ZMod p} (hx : IsUnit x) :
    x ≠ 0 := fun h0 ↦ by
  have h1 : ((1 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
    simpa [h0] using (ZMod.mul_inv_of_unit x hx).symm
  have hv := (ZMod.natCast_eq_natCast_iff 1 0 p).mp h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt, Nat.zero_mod] at hv; exact one_ne_zero hv

private lemma zmod_castHom_eq_zero_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (a : ZMod (p ^ k)) :
    ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) a = 0 ↔ p ∣ a.val := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a]; rw [map_natCast, ZMod.natCast_eq_zero_iff]

/-- If `v z0 = (1, 0)`, then the determinant equation with `v j` fixes `(v j).2 = m z0 j`. -/
theorem vec_snd_eq_of_fst_one {N M : ℕ} {m : NScheme N}
    {v : Fin N → ZMod M × ZMod M} {z0 j : Fin N} (hz0 : v z0 = (1, 0))
    (hdet : (v z0).1 * (v j).2 - (v z0).2 * (v j).1 = (m z0 j : ZMod M)) :
    (v j).2 = (m z0 j : ZMod M) := by rw [hz0] at hdet; simpa using hdet

/-- Under `v z0 = (1, 0)` and determinant `(v z0, v j) = m z0 j` mod `p ^ k`, `(p : ℤ) ∣ m z0 j`
implies `p ∣ (v j).2.val`. -/
theorem dvd_snd_val_of_dvd {N p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {m : NScheme N}
    {v : Fin N → ZMod (p ^ k) × ZMod (p ^ k)} {z0 j : Fin N} (hz0 : v z0 = (1, 0))
    (hdet : (v z0).1 * (v j).2 - (v z0).2 * (v j).1 = (m z0 j : ZMod (p ^ k)))
    (hd : (p : ℤ) ∣ m z0 j) : p ∣ (v j).2.val := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [vec_snd_eq_of_fst_one hz0 hdet]; refine Int.ofNat_dvd.mp ?_
  rw [ZMod.val_intCast, int_dvd_emod_iff (Int.natCast_dvd.mpr (dvd_pow_self p (by omega)))]
  exact hd

/-- Divide every entry of an `N`-scheme `m` by a common integer divisor `d`. -/
def scaleDivScheme {N : ℕ} (m : NScheme N) (d : ℤ)
    (hd : ∀ i j : Fin N, d ∣ m i j) : NScheme N where
  toFun i j := m i j / d
  skew' i j := by rw [m.skew i j, Int.neg_ediv_of_dvd (hd i j)]

@[simp]
theorem scaleDivScheme_apply {N : ℕ} (m : NScheme N) (d : ℤ)
    (hd : ∀ i j : Fin N, d ∣ m i j) (i j : Fin N) :
    scaleDivScheme m d hd i j = m i j / d := by rfl

/-- Multiplying `scaleDivScheme m d hd` by `d` recovers `m`. -/
theorem scaleDivScheme_mul {N : ℕ} (m : NScheme N) (d : ℤ)
    (hd : ∀ i j : Fin N, d ∣ m i j) (i j : Fin N) :
    d * scaleDivScheme m d hd i j = m i j := Int.mul_ediv_cancel' (hd i j)

/-- `scaleDivScheme` preserves `HasTriangle` for nonzero divisors `d`. -/
theorem scaleDivScheme_hasTriangle {N : ℕ} {m : NScheme N} (htri : HasTriangle m)
    {d : ℤ} (hd0 : d ≠ 0) (hd : ∀ i j : Fin N, d ∣ m i j) :
    HasTriangle (scaleDivScheme m d hd) := by
  rw [hasTriangle_def] at htri ⊢; intro i j k hij hjk; obtain ⟨h1, h2⟩ := htri i j k hij hjk
  have hg : ∀ a b e f : Fin N, Int.gcd (m a b) (m e f) =
      d.natAbs * Int.gcd (scaleDivScheme m d hd a b) (scaleDivScheme m d hd e f) := fun a b e f ↦ by
    rw [← scaleDivScheme_mul m d hd a b, ← scaleDivScheme_mul m d hd e f, Int.gcd_mul_left]
  rw [hg i j i k, hg i j j k] at h1; rw [hg i j j k, hg i k j k] at h2
  have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
  exact ⟨Nat.eq_of_mul_eq_mul_left hd_pos h1, Nat.eq_of_mul_eq_mul_left hd_pos h2⟩

/-- `scaleDivScheme` preserves `HasSquare` for nonzero divisors `d`. -/
theorem scaleDivScheme_hasSquare {N : ℕ} {m : NScheme N} (hsq : HasSquare m)
    {d : ℤ} (hd0 : d ≠ 0) (hd : ∀ i j : Fin N, d ∣ m i j) :
    HasSquare (scaleDivScheme m d hd) := by
  rw [hasSquare_def] at hsq ⊢; intro i j k l hij hjk hkl
  have h := hsq i j k l hij hjk hkl; rw [pluckerQuad_def] at h ⊢
  rw [← scaleDivScheme_mul m d hd i j, ← scaleDivScheme_mul m d hd k l,
    ← scaleDivScheme_mul m d hd i k, ← scaleDivScheme_mul m d hd j l,
    ← scaleDivScheme_mul m d hd i l, ← scaleDivScheme_mul m d hd j k] at h
  have hfac : (d * d) * (scaleDivScheme m d hd i j * scaleDivScheme m d hd k l -
      scaleDivScheme m d hd i k * scaleDivScheme m d hd j l +
      scaleDivScheme m d hd i l * scaleDivScheme m d hd j k) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hd0 hd0)

/-- An entry of `m` with `p`-adic valuation `c` is not divisible by `p` after dividing out
`p ^ c`. -/
theorem scaleDivScheme_not_dvd_of_eq {N : ℕ} {m : NScheme N} (hnz : m.AllNonzero)
    {p c : ℕ} (hp : p.Prime) (hd : ∀ i j : Fin N, (p : ℤ) ^ c ∣ m i j)
    {i j : Fin N} (hij : i ≠ j) (heq : padicValInt p (m i j) = c) :
    ¬ (p : ℤ) ∣ scaleDivScheme m ((p : ℤ) ^ c) hd i j := fun ⟨q, hq⟩ ↦ by
  have hmul : m i j = (p : ℤ) ^ (c + 1) * q := by
    rw [← scaleDivScheme_mul m ((p : ℤ) ^ c) hd i j, hq, pow_succ]; ring
  have hle := ((padicValInt_dvd_iff_of_ne_one hp.ne_one (c + 1) (m i j)).mp ⟨q, hmul⟩).resolve_left
    (m.allNonzero_ne hnz hij)
  omega

/-- An entry of `m` with `p`-adic valuation strictly exceeding `c` stays divisible by `p` after
dividing out `p ^ c`. -/
theorem scaleDivScheme_dvd_of_lt {N : ℕ} {m : NScheme N}
    {p c : ℕ} (hp : p.Prime) (hd : ∀ i j : Fin N, (p : ℤ) ^ c ∣ m i j)
    {i j : Fin N} (hlt : c < padicValInt p (m i j)) :
    (p : ℤ) ∣ scaleDivScheme m ((p : ℤ) ^ c) hd i j := by
  obtain ⟨q, hq⟩ := dvd_pow_of_le_padicValInt hlt
  refine ⟨q, mul_left_cancel₀ (pow_ne_zero c (Int.natCast_ne_zero.mpr hp.ne_zero)) ?_⟩
  rw [scaleDivScheme_mul, hq, pow_succ]; ring

/-- Converse: if the scaled entry at `(i, j)` (`i < j`) is not divisible by `p`, then
`padicValInt p (m i j) = c`. -/
theorem padicValInt_eq_of_not_dvd_scaled {N : ℕ} {m : NScheme N} (hnz : m.AllNonzero)
    {p c : ℕ} (hp : p.Prime) (hd : ∀ i j : Fin N, (p : ℤ) ^ c ∣ m i j)
    {i j : Fin N} (hij : i < j) (hnd : ¬ (p : ℤ) ∣ scaleDivScheme m ((p : ℤ) ^ c) hd i j) :
    padicValInt p (m i j) = c := by
  have hle := ((padicValInt_dvd_iff_of_ne_one hp.ne_one c (m i j)).mp (hd i j)).resolve_left
    (allnz hnz hij)
  by_contra hne; exact hnd (scaleDivScheme_dvd_of_lt hp hd (by omega))

/-- Lower valuation bound `c ≤ padicValInt p (m i j)` yields `(p : ℤ) ^ c ∣ m.perm σ i j` for
all `i, j`. -/
theorem dvd_pow_perm_of_le {N : ℕ} (m : NScheme N) {p c : ℕ} (σ : Equiv.Perm (Fin N))
    (hle : ∀ i j : Fin N, i < j → c ≤ padicValInt p (m i j)) :
    ∀ i j : Fin N, (p : ℤ) ^ c ∣ m.perm σ i j := fun i j ↦ by
  rw [NScheme.perm_apply]
  rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
  · exact dvd_pow_of_le_padicValInt (hle _ _ hlt)
  · rw [heq, m.diag]; exact dvd_zero _
  · rw [m.skew (σ j) (σ i)]; exact dvd_neg.mpr (dvd_pow_of_le_padicValInt (hle _ _ hgt))

/-- Every `N`-scheme (`2 ≤ N`) attains a minimal upper-triangular `p`-adic valuation. -/
theorem exists_min_upper_entry {N : ℕ} (hN : 2 ≤ N) (m : NScheme N) (p : ℕ) :
    ∃ i₀ j₀ : Fin N, i₀ < j₀ ∧ ∀ i j : Fin N, i < j →
      padicValInt p (m i₀ j₀) ≤ padicValInt p (m i j) := by
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun q ↦ q.1 < q.2
  obtain ⟨⟨i₀, j₀⟩, hmem, hmin⟩ := pairs.exists_min_image (fun q ↦ padicValInt p (m q.1 q.2))
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def]⟩⟩
  exact ⟨i₀, j₀, (Finset.mem_filter.mp hmem).2, fun i j hij ↦
    hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩

/-- Set of forbidden first-coordinate residues `r₁ : ZMod p` obstructing local primitivity in a
scaled `N`-scheme `u`. -/
def forbSet {N : ℕ} (hN : 2 ≤ N) (u : NScheme N) (p : ℕ) : Finset (ZMod p) :=
  (Finset.univ.filter fun j : Fin N ↦ 1 ≤ j.val).image fun j ↦
    if j.val = 1 ∨ (p : ℤ) ∣ u ⟨0, by omega⟩ j then 0
    else (u ⟨1, by omega⟩ j : ZMod p) * (u ⟨0, by omega⟩ j : ZMod p)⁻¹

theorem forbSet_def {N : ℕ} (hN : 2 ≤ N) (u : NScheme N) (p : ℕ) :
    forbSet hN u p = (Finset.univ.filter fun j : Fin N ↦ 1 ≤ j.val).image fun j ↦
      if j.val = 1 ∨ (p : ℤ) ∣ u ⟨0, by omega⟩ j then 0
      else (u ⟨1, by omega⟩ j : ZMod p) * (u ⟨0, by omega⟩ j : ZMod p)⁻¹ := by rfl

/-- If for every `j ≥ 2`, prime `p` divides `u 0 j` or `u 1 j`, then `forbSet` has size `< p`. -/
theorem forbSet_card_lt_of_dvd {N : ℕ} (hN : 2 ≤ N) (u : NScheme N) {p : ℕ} (hp : p.Prime)
    (hdvd : ∀ j : Fin N, 2 ≤ j.val →
      (p : ℤ) ∣ u ⟨0, by omega⟩ j ∨ (p : ℤ) ∣ u ⟨1, by omega⟩ j) :
    (forbSet hN u p).card < p := by
  have hsub : forbSet hN u p ⊆ {0} := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    by_cases h1 : j.val = 1
    · simp [h1]
    · rcases hdvd j (by omega) with h0j | h1j
      · simp [h0j]
      · simp [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1j]
  exact (Finset.card_le_card hsub).trans_lt (by simpa using hp.one_lt)

private lemma pAdicRealizable_of_scaled_residue {N : ℕ} (hN : 2 ≤ N) {m : NScheme N}
    {p : ℕ} (hp : p.Prime) {c : ℕ} (hd : ∀ i j : Fin N, (p : ℤ) ^ c ∣ m i j)
    (hsq : HasSquare m)
    (hu01 : ¬ (p : ℤ) ∣ scaleDivScheme m ((p : ℤ) ^ c) hd ⟨0, by omega⟩ ⟨1, by omega⟩)
    (r₁ : ℤ)
    (hprim_cond : ∀ j : Fin N, 1 ≤ j.val →
      ¬ ((p : ℤ) ∣ (r₁ * scaleDivScheme m ((p : ℤ) ^ c) hd ⟨0, by omega⟩ j -
        scaleDivScheme m ((p : ℤ) ^ c) hd ⟨1, by omega⟩ j) ∧ (p : ℤ) ∣ m ⟨0, by omega⟩ j)) :
    PAdicRealizable m p := by
  let u := scaleDivScheme m ((p : ℤ) ^ c) hd
  have husq := scaleDivScheme_hasSquare hsq (pow_ne_zero c (Int.natCast_ne_zero.mpr hp.ne_zero)) hd
  rw [hasSquare_iff_all] at husq; rw [pAdicRealizable_def]; intro k hk
  let inv01 : ZMod (p ^ k) := (u ⟨0, by omega⟩ ⟨1, by omega⟩ : ZMod (p ^ k))⁻¹
  have hinv01 : (u ⟨0, by omega⟩ ⟨1, by omega⟩ : ZMod (p ^ k)) * inv01 = 1 :=
    ZMod.mul_inv_of_unit _ ((zmod_isUnit_intCast_iff hp hk _).mpr hu01)
  have hinv_u : IsUnit inv01 := IsUnit.of_mul_eq_one _ (by rw [mul_comm, hinv01])
  let v : Fin N → ZMod (p ^ k) × ZMod (p ^ k) := fun j ↦
    if j.val = 0 then (1, 0)
    else (((r₁ * u ⟨0, by omega⟩ j - u ⟨1, by omega⟩ j : ℤ) : ZMod (p ^ k)) * inv01,
      (m ⟨0, by omega⟩ j : ZMod (p ^ k)))
  refine ⟨v, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hj0 : j.val = 0
    · simp only [v, hj0, ↓reduceIte]; exact fun ⟨h1, _⟩ ↦ zmod_one_not_dvd_val hp hk h1
    · simp only [v, hj0, ↓reduceIte]; intro ⟨h1, h2⟩
      refine hprim_cond j (by omega) ⟨?_, ?_⟩ <;> by_contra hn
      · exact (zmod_prime_dvd_val_iff hp hk _).mp h1
          (((zmod_isUnit_intCast_iff hp hk _).mpr hn).mul hinv_u)
      · exact (zmod_prime_dvd_val_iff hp hk _).mp h2 ((zmod_isUnit_intCast_iff hp hk _).mpr hn)
  · have hj0 : j.val ≠ 0 := by simp only [Fin.lt_def] at hij; omega
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      simp only [v, hj0, ↓reduceIte, one_mul, zero_mul, sub_zero, hi_eq]
    · simp only [v, hi0, hj0, ↓reduceIte]
      have hpl := husq ⟨0, by omega⟩ ⟨1, by omega⟩ i j; rw [pluckerQuad_def] at hpl
      have hm_eq : ∀ a b : Fin N, (m a b : ZMod (p ^ k)) =
          ((p : ℤ) ^ c : ZMod (p ^ k)) * (u a b : ZMod (p ^ k)) := fun a b ↦ by
        rw [← scaleDivScheme_mul m ((p : ℤ) ^ c) hd a b]; push_cast; rfl
      rw [hm_eq ⟨0, by omega⟩ j, hm_eq ⟨0, by omega⟩ i, hm_eq i j]
      have hpl_z : (u ⟨0, by omega⟩ i : ZMod (p ^ k)) * (u ⟨1, by omega⟩ j : ZMod (p ^ k)) -
          (u ⟨0, by omega⟩ j : ZMod (p ^ k)) * (u ⟨1, by omega⟩ i : ZMod (p ^ k)) =
          (u ⟨0, by omega⟩ ⟨1, by omega⟩ : ZMod (p ^ k)) * (u i j : ZMod (p ^ k)) := by
        have h' := congrArg (Int.cast : ℤ → ZMod (p ^ k)) hpl; push_cast at h'
        linear_combination -h'
      calc (((r₁ * u ⟨0, by omega⟩ i - u ⟨1, by omega⟩ i : ℤ) : ZMod (p ^ k)) * inv01) *
              (((p : ℤ) ^ c : ZMod (p ^ k)) * (u ⟨0, by omega⟩ j : ZMod (p ^ k))) -
            (((p : ℤ) ^ c : ZMod (p ^ k)) * (u ⟨0, by omega⟩ i : ZMod (p ^ k))) *
              (((r₁ * u ⟨0, by omega⟩ j - u ⟨1, by omega⟩ j : ℤ) : ZMod (p ^ k)) * inv01)
          = ((p : ℤ) ^ c : ZMod (p ^ k)) * inv01 *
              ((u ⟨0, by omega⟩ i : ZMod (p ^ k)) * (u ⟨1, by omega⟩ j : ZMod (p ^ k)) -
                (u ⟨0, by omega⟩ j : ZMod (p ^ k)) * (u ⟨1, by omega⟩ i : ZMod (p ^ k))) := by
              push_cast; ring
        _ = ((p : ℤ) ^ c : ZMod (p ^ k)) *
              (((u ⟨0, by omega⟩ ⟨1, by omega⟩ : ZMod (p ^ k)) * inv01) *
                (u i j : ZMod (p ^ k))) := by rw [hpl_z]; ring
        _ = ((p : ℤ) ^ c : ZMod (p ^ k)) * (u i j : ZMod (p ^ k)) := by rw [hinv01, one_mul]

private lemma pAdicRealizable_of_forbSet_lt {N : ℕ} (hN : 2 ≤ N) {m : NScheme N}
    (htri : HasTriangle m) (hsq : HasSquare m) {p c : ℕ} (hp : p.Prime)
    (hc_all : ∀ i j : Fin N, (p : ℤ) ^ c ∣ m i j)
    (hu01 : ¬ (p : ℤ) ∣ scaleDivScheme m ((p : ℤ) ^ c) hc_all ⟨0, by omega⟩ ⟨1, by omega⟩)
    (hcard : (forbSet hN (scaleDivScheme m ((p : ℤ) ^ c) hc_all) p).card < p) :
    PAdicRealizable m p := by
  have : NeZero p := ⟨hp.ne_zero⟩; let u := scaleDivScheme m ((p : ℤ) ^ c) hc_all
  have hutri := scaleDivScheme_hasTriangle htri
    (pow_ne_zero c (Int.natCast_ne_zero.mpr hp.ne_zero)) hc_all
  have hdiff_ne : (Finset.univ \ forbSet hN u p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, ZMod.card p]
    exact Nat.sub_pos_of_lt hcard
  obtain ⟨r1_mod, hr1_mem⟩ := hdiff_ne
  have hr1_nmem : r1_mod ∉ forbSet hN u p := (Finset.mem_sdiff.mp hr1_mem).2
  let r₁ : ℤ := (r1_mod.val : ℤ); have hr1_cast : (r₁ : ZMod p) = r1_mod := by simp [r₁]
  have hr1_dvd : ¬ (p : ℤ) ∣ r₁ := fun hd ↦ by
    have hz : r1_mod = 0 := by
      rw [← hr1_cast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd r₁ p).mpr hd
    exact hr1_nmem (Finset.mem_image.mpr ⟨⟨1, by omega⟩, by simp, by simp [hz]⟩)
  refine pAdicRealizable_of_scaled_residue hN hp hc_all hsq hu01 r₁ fun j hj ⟨hd, _⟩ ↦ ?_
  by_cases hj1 : j.val = 1
  · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
    rw [hj_eq, u.diag, sub_zero] at hd; exact (Int.Prime.dvd_mul' hp hd).elim hr1_dvd hu01
  · have hz : ((r₁ * u ⟨0, by omega⟩ j - u ⟨1, by omega⟩ j : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at hz; rw [hr1_cast] at hz
    by_cases h0j : (p : ℤ) ∣ u ⟨0, by omega⟩ j
    · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h0j, mul_zero, zero_sub, neg_eq_zero,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      have hdiv_gcd : (p : ℤ) ∣ (Int.gcd (u ⟨0, by omega⟩ j) (u ⟨1, by omega⟩ j) : ℤ) :=
        Int.dvd_coe_gcd h0j hz
      rw [← ((hasTriangle_iff_all u).mp hutri ⟨0, by omega⟩ ⟨1, by omega⟩ j).2] at hdiv_gcd
      exact hu01 (hdiv_gcd.trans (Int.gcd_dvd_left _ _))
    · have hu0j_u := (zmod_prime_isUnit_iff hp _).mpr h0j
      have hsol : r1_mod = (u ⟨1, by omega⟩ j : ZMod p) * (u ⟨0, by omega⟩ j : ZMod p)⁻¹ := by
        calc r1_mod = r1_mod * ((u ⟨0, by omega⟩ j : ZMod p) *
                (u ⟨0, by omega⟩ j : ZMod p)⁻¹) := by rw [ZMod.mul_inv_of_unit _ hu0j_u, mul_one]
          _ = (u ⟨1, by omega⟩ j : ZMod p) * (u ⟨0, by omega⟩ j : ZMod p)⁻¹ := by
              rw [← mul_assoc, sub_eq_zero.mp hz]
      exact hr1_nmem (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, by simp [hj1, h0j, hsol]⟩)

/-- If some permutation `σ` puts a minimal-valuation entry at `(0, 1)` and has fewer than `p`
forbidden residues in `forbSet`, then `PAdicRealizable m p`. -/
theorem pAdicRealizable_of_perm_forbSet {N : ℕ} (hN : 2 ≤ N) {m : NScheme N}
    (htri : HasTriangle m) (hsq : HasSquare m) {p c : ℕ} (hp : p.Prime)
    (σ : Equiv.Perm (Fin N)) (hc_all : ∀ i j : Fin N, (p : ℤ) ^ c ∣ m.perm σ i j)
    (hu01 : ¬ (p : ℤ) ∣ scaleDivScheme (m.perm σ) ((p : ℤ) ^ c) hc_all
      ⟨0, by omega⟩ ⟨1, by omega⟩)
    (hcard : (forbSet hN (scaleDivScheme (m.perm σ) ((p : ℤ) ^ c) hc_all) p).card < p) :
    PAdicRealizable m p := by
  simpa [perm_inv_cancel] using (pAdicRealizable_of_forbSet_lt hN (htri.perm σ) (hsq.perm σ)
    hp hc_all hu01 hcard).perm σ⁻¹

/-- If `2 ≤ N`, `HasTriangle m`, `HasSquare m`, and some entry `m i j` (`i < j`) is not divisible
by prime `p`, then `PAdicRealizable m p`. -/
theorem pAdicRealizable_of_exists_unit {N : ℕ} (hN : 2 ≤ N) {m : NScheme N}
    (htri : HasTriangle m) (hsq : HasSquare m) {p : ℕ} (hp : p.Prime)
    (hex : ∃ i j : Fin N, i < j ∧ ¬ (p : ℤ) ∣ m i j) : PAdicRealizable m p := by
  obtain ⟨i, j, hij, hndvd⟩ := hex; let σ := permToZeroOne hN hij.ne; let m' := m.perm σ
  have h01 : ¬ (p : ℤ) ∣ m' ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [NScheme.perm_apply, permToZeroOne_zero, permToZeroOne_one]; exact hndvd
  have hc0 : ∀ a b : Fin N, (p : ℤ) ^ 0 ∣ m' a b := fun _ _ ↦ by simp
  suffices h : PAdicRealizable m' p by simpa [m', perm_inv_cancel] using h.perm σ⁻¹
  refine pAdicRealizable_of_scaled_residue hN hp hc0 (hsq.perm σ)
    (by simpa [scaleDivScheme] using h01) 0 fun l _ ⟨h1, h0⟩ ↦ ?_
  simp only [scaleDivScheme_apply, Int.pow_zero, Int.ediv_one, zero_mul, zero_sub, dvd_neg] at h1
  have hdiv_gcd : (p : ℤ) ∣ (Int.gcd (m' ⟨0, by omega⟩ l) (m' ⟨1, by omega⟩ l) : ℤ) :=
    Int.dvd_coe_gcd h0 h1
  rw [← ((hasTriangle_iff_all m').mp (htri.perm σ) ⟨0, by omega⟩ ⟨1, by omega⟩ l).2] at hdiv_gcd
  exact h01 (hdiv_gcd.trans (Int.gcd_dvd_left _ _))

/-- If prime `p ≥ N` and `m` satisfies `HasTriangle`, `HasSquare`, and `m.AllNonzero`, then
`PAdicRealizable m p`. -/
theorem pAdicRealizable_of_le_prime {N : ℕ} {m : NScheme N} (htri : HasTriangle m)
    (hsq : HasSquare m) (hnz : m.AllNonzero) {p : ℕ} (hp : p.Prime) (hNp : N ≤ p) :
    PAdicRealizable m p := by
  by_cases hN : 2 ≤ N
  · by_cases hex : ∃ i j : Fin N, i < j ∧ ¬ (p : ℤ) ∣ m i j
    · exact pAdicRealizable_of_exists_unit hN htri hsq hp hex
    · obtain ⟨i₀, j₀, hij, hc_le⟩ := exists_min_upper_entry hN m p
      let σ := permToZeroOne hN hij.ne; have hc_all := dvd_pow_perm_of_le m σ hc_le
      have hu01 : ¬ (p : ℤ) ∣ scaleDivScheme (m.perm σ)
          ((p : ℤ) ^ padicValInt p (m i₀ j₀)) hc_all ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        apply scaleDivScheme_not_dvd_of_eq (hnz.perm σ) hp hc_all (fin_ne_of_val (by simp))
        rw [NScheme.perm_apply, permToZeroOne_zero, permToZeroOne_one]
      have hcard_idx : (Finset.univ.filter fun j : Fin N ↦ 1 ≤ j.val).card = N - 1 := by
        have hsub : (Finset.univ.filter fun j : Fin N ↦ 1 ≤ j.val) =
            Finset.univ.erase ⟨0, by omega⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, Fin.ext_iff, and_true]; omega
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      refine pAdicRealizable_of_perm_forbSet hN htri hsq hp σ hc_all hu01 ?_
      rw [forbSet_def]; exact Finset.card_image_le.trans_lt (by rw [hcard_idx]; omega)
  · rw [pAdicRealizable_def]
    exact fun k hk ↦ ⟨fun _ ↦ (1, 0), fun _ ⟨h1, _⟩ ↦ zmod_one_not_dvd_val hp hk h1,
      fun i j hij ↦ by exfalso; omega⟩

private lemma int_dvd_of_prime_pow_dvd {a b : ℤ} (ha : a ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ a.natAbs → (p : ℤ) ^ padicValInt p a ∣ b) : a ∣ b := by
  by_cases hb : b = 0
  · rw [hb]; exact dvd_zero a
  · rw [← Int.natAbs_dvd_natAbs, ← Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr ha)
      (Int.natAbs_ne_zero.mpr hb)]
    intro p; by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      by_cases hd : p ∣ a.natAbs
      · rw [Nat.factorization_def a.natAbs hp, Nat.factorization_def b.natAbs hp,
          ← padicValInt.eq_def]
        exact (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hb)).mp
          (Int.natCast_dvd.mp (by simpa only [Int.natCast_pow] using h p hp hd))
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- Normalized local `p`-adic solution with `v i₀ = (1, 0)` obtained by an `SL(2, ZMod (p ^ k))`
change of basis. -/
theorem exists_normalized_pAdic_vectors {N : ℕ} {m : NScheme N} {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hm : PAdicRealizable m p) (i₀ : Fin N) :
    ∃ v : Fin N → ZMod (p ^ k) × ZMod (p ^ k),
      v i₀ = (1, 0) ∧ (∀ i : Fin N, ¬ (p ∣ (v i).1.val ∧ p ∣ (v i).2.val)) ∧
      (∀ i j : Fin N, (v i).1 * (v j).2 - (v i).2 * (v j).1 = (m i j : ZMod (p ^ k))) := by
  obtain ⟨v₀, hprim₀, hdet₀⟩ := (pAdicRealizable_def m p).mp hm k hk
  let x₀ := (v₀ i₀).1; let y₀ := (v₀ i₀).2
  have hunit : IsUnit x₀ ∨ IsUnit y₀ := by
    by_contra hnot; push Not at hnot
    exact hprim₀ i₀ ⟨(zmod_prime_dvd_val_iff hp hk x₀).mpr hnot.1,
      (zmod_prime_dvd_val_iff hp hk y₀).mpr hnot.2⟩
  obtain ⟨a, b, hab⟩ : ∃ a b : ZMod (p ^ k), a * x₀ + b * y₀ = 1 := by
    rcases hunit with hx | hy
    · exact ⟨x₀⁻¹, 0, by rw [mul_comm _ x₀, ZMod.mul_inv_of_unit _ hx, zero_mul, add_zero]⟩
    · exact ⟨0, y₀⁻¹, by rw [zero_mul, zero_add, mul_comm _ y₀, ZMod.mul_inv_of_unit _ hy]⟩
  let v : Fin N → ZMod (p ^ k) × ZMod (p ^ k) := fun i ↦
    (a * (v₀ i).1 + b * (v₀ i).2, -y₀ * (v₀ i).1 + x₀ * (v₀ i).2)
  refine ⟨v, ?_, fun i ⟨h1, h2⟩ ↦ ?_, fun i j ↦ ?_⟩
  · ext <;> simp only [v, x₀, y₀] <;> [exact hab; ring]
  · let π := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
    have hp1 := (zmod_castHom_eq_zero_iff hp hk _).mpr h1
    have hp2 := (zmod_castHom_eq_zero_iff hp hk _).mpr h2
    have hinv1 : (v₀ i).1 = x₀ * (v i).1 - b * (v i).2 := by
      dsimp only [v]; linear_combination -(v₀ i).1 * hab
    have hinv2 : (v₀ i).2 = y₀ * (v i).1 + a * (v i).2 := by
      dsimp only [v]; linear_combination -(v₀ i).2 * hab
    exact hprim₀ i
      ⟨(zmod_castHom_eq_zero_iff hp hk _).mp
          (by rw [hinv1, map_sub, map_mul, map_mul, hp1, hp2]; ring),
       (zmod_castHom_eq_zero_iff hp hk _).mp
          (by rw [hinv2, map_add, map_mul, map_mul, hp1, hp2]; ring)⟩
  · have hdet_all : ∀ c d : Fin N,
        (v₀ c).1 * (v₀ d).2 - (v₀ c).2 * (v₀ d).1 = (m c d : ZMod (p ^ k)) := fun c d ↦ by
      rcases lt_trichotomy c d with hlt | rfl | hgt
      · exact hdet₀ c d hlt
      · simp only [m.diag, Int.cast_zero]; ring
      · have h := hdet₀ d c hgt; rw [m.skew c d] at h; push_cast at h; linear_combination -h
    calc (v i).1 * (v j).2 - (v i).2 * (v j).1
        = (a * x₀ + b * y₀) * ((v₀ i).1 * (v₀ j).2 - (v₀ i).2 * (v₀ j).1) := by
            dsimp only [v]; ring
      _ = (m i j : ZMod (p ^ k)) := by rw [hab, one_mul, hdet_all i j]

private lemma zmod_det1j_eq {N M : ℕ} {m : NScheme N} {v : Fin N → ZMod M × ZMod M}
    {z0 z1 j : Fin N} {r₁ : ℤ} (hv0 : v z0 = (1, 0)) (hr1 : (r₁ : ZMod M) = (v z1).1)
    (hdet : ∀ a b : Fin N, (v a).1 * (v b).2 - (v a).2 * (v b).1 = (m a b : ZMod M)) :
    ((r₁ * m z0 j - m z1 j : ℤ) : ZMod M) = (m z0 z1 : ZMod M) * (v j).1 := by
  have hvj2 := vec_snd_eq_of_fst_one hv0 (hdet z0 j)
  have hv12 := vec_snd_eq_of_fst_one hv0 (hdet z0 z1)
  have hdet1j := hdet z1 j; rw [← hr1, hvj2, hv12] at hdet1j; push_cast; linear_combination hdet1j

/-- CRT globalization: if `2 ≤ N`, `HasTriangle m`, `HasSquare m`, `m.AllNonzero`, and
`PAdicRealizable m p` holds for all primes `p < N`, then `m` is realizable on a torus. -/
theorem realizableOnTorus_of_pAdicRealizable_primes {N : ℕ} (hN : 2 ≤ N) {m : NScheme N}
    (htri : HasTriangle m) (hsq : HasSquare m) (hnz : m.AllNonzero)
    (hpadic : ∀ p : ℕ, p.Prime → p < N → PAdicRealizable m p) : RealizableOnTorus m := by
  have hall_p : ∀ p : ℕ, p.Prime → PAdicRealizable m p := fun p hp ↦
    if hpN : p < N then hpadic p hp hpN else pAdicRealizable_of_le_prime htri hsq hnz hp (by omega)
  let z0 : Fin N := ⟨0, by omega⟩; let z1 : Fin N := ⟨1, by omega⟩
  let M₀ : ℕ := ∏ j ∈ Finset.univ.filter fun j : Fin N ↦ 1 ≤ j.val, (m z0 j).natAbs
  have hM₀_ne : M₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
    have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    exact Int.natAbs_ne_zero.mpr (m.allNonzero_ne hnz (fin_ne_of_val (by simp [z0]; omega)))
  let P : Finset ℕ := M₀.primeFactors
  let modP : ℕ → ℕ := fun p ↦ p ^ (padicValInt p (m z0 z1) + 1)
  have hsol : ∀ p ∈ P, ∃ v : Fin N → ZMod (modP p) × ZMod (modP p),
      v z0 = (1, 0) ∧ (∀ i : Fin N, ¬ (p ∣ (v i).1.val ∧ p ∣ (v i).2.val)) ∧
      (∀ i j : Fin N, (v i).1 * (v j).2 - (v i).2 * (v j).1 = (m i j : ZMod (modP p))) :=
    fun p hp ↦ exists_normalized_pAdic_vectors (Nat.prime_of_mem_primeFactors hp)
      (Nat.le_add_left 1 _) (hall_p p (Nat.prime_of_mem_primeFactors hp)) z0
  classical
  let vloc : ∀ p : ℕ, Fin N → ZMod (modP p) × ZMod (modP p) := fun p ↦
    if hp : p ∈ P then (hsol p hp).choose else fun _ ↦ (0, 0)
  have hvloc_spec : ∀ p (hp : p ∈ P), vloc p z0 = (1, 0) ∧
      (∀ i : Fin N, ¬ (p ∣ (vloc p i).1.val ∧ p ∣ (vloc p i).2.val)) ∧
      (∀ i j : Fin N, (vloc p i).1 * (vloc p j).2 - (vloc p i).2 * (vloc p j).1 =
        (m i j : ZMod (modP p))) := fun p hp ↦ by
    simp only [vloc, hp, ↓reduceDIte]; exact (hsol p hp).choose_spec
  have hs_ne : ∀ p ∈ P, modP p ≠ 0 := fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpp : Set.Pairwise P (Function.onFun Nat.Coprime modP) := fun p hp q hq hpq ↦
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  let crt := Nat.chineseRemainderOfFinset (fun p ↦ (vloc p z1).1.val) modP P hs_ne hpp
  let r₁ : ℤ := (crt.1 : ℤ)
  have hr₁_zmod : ∀ p (hp : p ∈ P), (r₁ : ZMod (modP p)) = (vloc p z1).1 := fun p hp ↦ by
    have : NeZero (modP p) := ⟨hs_ne p hp⟩
    have hm := (ZMod.natCast_eq_natCast_iff _ (vloc p z1).1.val (modP p)).mpr (crt.2 p hp)
    simpa only [r₁, Int.cast_natCast, ZMod.natCast_zmod_val] using hm
  have hm01_ne : m z0 z1 ≠ 0 := m.allNonzero_ne hnz (fin_ne_of_val (by simp [z0, z1]))
  have hm_div : ∀ j : Fin N, 1 ≤ j.val → m z0 z1 ∣ (r₁ * m z0 j - m z1 j) := fun j hj ↦ by
    refine int_dvd_of_prime_pow_dvd hm01_ne fun p hp hdvd_01 ↦ ?_
    have hp_mem : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp,
      hdvd_01.trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [z1]⟩)), hM₀_ne⟩
    obtain ⟨hv0, _, hdet⟩ := hvloc_spec p hp_mem; have : NeZero (modP p) := ⟨hs_ne p hp_mem⟩
    have hdiff_int : ((modP p : ℕ) : ℤ) ∣
        (r₁ * m z0 j - m z1 j - m z0 z1 * ((vloc p j).1.val : ℤ)) := by
      have hdiff := zmod_det1j_eq hv0 (hr₁_zmod p hp_mem) hdet (j := j)
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      push_cast at hdiff; rw [ZMod.natCast_zmod_val, hdiff, sub_self]
    have hpc_le : (p : ℤ) ^ padicValInt p (m z0 z1) ∣ ((modP p : ℕ) : ℤ) := by
      rw [show ((modP p : ℕ) : ℤ) = (p : ℤ) ^ (padicValInt p (m z0 z1) + 1) by
        simp only [modP, Nat.cast_pow]]
      exact pow_dvd_pow (p : ℤ) (Nat.le_succ _)
    simpa using dvd_add (hpc_le.trans hdiff_int)
      ((padicValInt_dvd (m z0 z1)).mul_right ((vloc p j).1.val : ℤ))
  let r : Fin N → ℤ := fun j ↦ (r₁ * m z0 j - m z1 j) / m z0 z1
  have hr_mul : ∀ j : Fin N, 1 ≤ j.val → m z0 z1 * r j = r₁ * m z0 j - m z1 j := fun j hj ↦
    Int.mul_ediv_cancel' (hm_div j hj)
  let u : Fin N → Fin 2 → ℤ := fun j ↦ if j.val = 0 then ![1, 0] else ![r j, m z0 j]
  refine realizableOnTorus_of_vectors m u (fun j ↦ ?_) (fun i j hij ↦ ?_)
  · right; by_cases hj0 : j.val = 0
    · simp only [u, hj0, ↓reduceIte]; exact isPrimitiveVec_of_eq_one 0 rfl
    · simp only [u, hj0, ↓reduceIte, isPrimitiveVec_fin2_iff_gcd, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      by_contra hgcd_ne; obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd_ne
      have hp_r : (p : ℤ) ∣ r j := (Int.natCast_dvd.mpr hpdvd).trans (Int.gcd_dvd_left _ _)
      have hp_m : (p : ℤ) ∣ m z0 j := (Int.natCast_dvd.mpr hpdvd).trans (Int.gcd_dvd_right _ _)
      have hp_mem : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp,
        (Int.natCast_dvd.mp (by simpa using hp_m)).trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)), hM₀_ne⟩
      obtain ⟨hv0, hprim, hdet⟩ := hvloc_spec p hp_mem; have : NeZero (modP p) := ⟨hs_ne p hp_mem⟩
      have hdvd_pow : (p : ℤ) ^ (padicValInt p (m z0 z1) + 1) ∣
          m z0 z1 * (r j - ((vloc p j).1.val : ℤ)) := by
        have hmod : ((modP p : ℕ) : ℤ) ∣ m z0 z1 * (r j - ((vloc p j).1.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [ZMod.natCast_zmod_val, mul_sub, ← Int.cast_mul, hr_mul j (by omega),
            zmod_det1j_eq hv0 (hr₁_zmod p hp_mem) hdet, sub_self]
        simpa only [modP, Nat.cast_pow] using hmod
      let c₁ := padicValInt p (m z0 z1); obtain ⟨w, hw⟩ := padicValInt_dvd (m z0 z1)
      have hw_ndvd : ¬ (p : ℤ) ∣ w := fun ⟨q, hq⟩ ↦ by
        have hle := ((padicValInt_dvd_iff_of_ne_one hp.ne_one (c₁ + 1) (m z0 z1)).mp
          ⟨q, by rw [hw, hq, pow_succ]; ring⟩).resolve_left hm01_ne
        omega
      have hp_wdiff : (p : ℤ) ∣ w * (r j - ((vloc p j).1.val : ℤ)) := by
        obtain ⟨q, hq⟩ := hdvd_pow
        refine ⟨q, mul_left_cancel₀ (pow_ne_zero c₁ (Int.natCast_ne_zero.mpr hp.ne_zero)) ?_⟩
        calc (p : ℤ) ^ c₁ * (w * (r j - ((vloc p j).1.val : ℤ)))
            = ((p : ℤ) ^ c₁ * w) * (r j - ((vloc p j).1.val : ℤ)) := by ring
          _ = m z0 z1 * (r j - ((vloc p j).1.val : ℤ)) := by rw [← hw]
          _ = (p : ℤ) ^ c₁ * ((p : ℤ) * q) := by rw [hq, pow_succ]; ring
      have hp_v1 : p ∣ (vloc p j).1.val := Int.ofNat_dvd.mp
        (by simpa using dvd_sub hp_r ((Int.Prime.dvd_mul' hp hp_wdiff).resolve_left hw_ndvd))
      exact hprim j ⟨hp_v1, dvd_snd_val_of_dvd hp (by omega) hv0 (hdet z0 j) hp_m⟩
  · have hj0 : j.val ≠ 0 := by simp only [Fin.lt_def] at hij; omega
    by_cases hi0 : i.val = 0
    · have hi_eq : i = z0 := Fin.ext hi0
      rw [hi_eq]; simp only [u, show z0.val = 0 from rfl, hj0, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [u, hi0, hj0, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply mul_left_cancel₀ hm01_ne
      have hpl := (hasSquare_iff_all m).mp hsq z0 z1 i j; rw [pluckerQuad_def] at hpl
      calc m z0 z1 * (r i * m z0 j - m z0 i * r j)
          = (m z0 z1 * r i) * m z0 j - m z0 i * (m z0 z1 * r j) := by ring
        _ = (r₁ * m z0 i - m z1 i) * m z0 j - m z0 i * (r₁ * m z0 j - m z1 j) := by
            rw [hr_mul i (by omega), hr_mul j (by omega)]
        _ = m z0 z1 * m i j := by linear_combination -hpl

/-- **Repaired general `Theorem torus`**: for `2 ≤ N` and `m.AllNonzero`, `m` is realizable on
a torus if and only if `HasTriangle m`, `HasSquare m`, and `PAdicRealizable m p` for every prime
`p < N`. -/
theorem realizableOnTorus_iff_pAdicRealizable {N : ℕ} (hN : 2 ≤ N) {m : NScheme N}
    (hnz : m.AllNonzero) :
    RealizableOnTorus m ↔
      HasTriangle m ∧ HasSquare m ∧ ∀ p : ℕ, p.Prime → p < N → PAdicRealizable m p :=
  ⟨fun hm ↦ ⟨hm.hasTriangle hnz, hm.hasSquare, fun _ hp _ ↦ hm.pAdicRealizable hnz hp⟩,
   fun ⟨htri, hsq, hpadic⟩ ↦ realizableOnTorus_of_pAdicRealizable_primes hN htri hsq hnz hpadic⟩

end Papers.arxiv_2508_16323
