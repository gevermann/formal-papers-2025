module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bat-Od Battseren, Bayarmagnai Gombodorj, "A quadratic form of $p=3k+1$ primes", arXiv:2511.19763
(dated 2025-11-24), https://arxiv.org/abs/2511.19763. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2511_19763.Matrices

import Mathlib.Tactic.Linarith
import Papers.arxiv_2511_19763.Preliminaries

/-!
# Triple Set, Ten-Region Partition, and Two Involutive Group Actions

This module formalizes the finite triple set $S_p$, the coordinate-swap involution $g_0$, the
ten-region partition $S_1, \dots, S_{10}$, and the piecewise linear involution $g$ acting on $S_p$
from Section 2 of Bat-Od Battseren and Bayarmagnai Gombodorj, *A quadratic form of $p = 3k + 1$
primes* (`arXiv:2511.19763`, `prime_numbers_in_a_quadratic_form.tex`,
lines 103–164):

- The finite set `TripleSet p` of positive integer triples `(x, y, z)` solving
  `3 * x^2 + y * z = p`, with its explicit `Finset` bounding box `tripleFinset p` and `Fintype`.
- The first involution `g0Equiv p : (x, y, z) ↦ (x, z, y)` generating the order-2 subgroup
  `g0Group p`, whose unique fixed point for prime `p ≡ 1 [MOD 3]` yields
  `Odd (Nat.card (TripleSet p))`.
- The repaired ten-region partition `inPart` on `ℤ × ℤ × ℤ` (indexed by `Fin 10`), its computable
  classifier `partIndex`, and region-pairing involution `pairIndex`.
- The second involution `gEquiv hp` constructed piecewise from `applyMatT` and `partIndex`,
  generating the 2-group `gGroup hp` and yielding
  `Odd (Nat.card (MulAction.fixedPoints (gGroup hp) (TripleSet p)))`.

## Main declarations

- `Papers.arxiv_2511_19763.TripleSet`, `Papers.arxiv_2511_19763.tripleFinset`,
  `Papers.arxiv_2511_19763.instFintypeTripleSet`, `Papers.arxiv_2511_19763.toIntTriple`
- `Papers.arxiv_2511_19763.g0Fun`, `Papers.arxiv_2511_19763.g0Equiv`,
  `Papers.arxiv_2511_19763.g0Group`, `Papers.arxiv_2511_19763.isPGroup_g0Group`,
  `Papers.arxiv_2511_19763.card_fixedPoints_g0Group_eq_one`,
  `Papers.arxiv_2511_19763.odd_card_tripleSet`
- `Papers.arxiv_2511_19763.inPart`, `Papers.arxiv_2511_19763.existsUnique_inPart`,
  `Papers.arxiv_2511_19763.partIndex`, `Papers.arxiv_2511_19763.pairIndex`,
  `Papers.arxiv_2511_19763.inPart_pairIndex_applyMatT`
- `Papers.arxiv_2511_19763.pos_applyMatT_of_mem_tripleSet`,
  `Papers.arxiv_2511_19763.gEquiv`, `Papers.arxiv_2511_19763.gGroup`,
  `Papers.arxiv_2511_19763.isPGroup_gGroup`,
  `Papers.arxiv_2511_19763.mem_fixedPoints_gGroup_iff`,
  `Papers.arxiv_2511_19763.odd_card_fixedPoints_gGroup`
- `Papers.arxiv_2511_19763.tripleSet_nonempty_seven`

## Source correspondence

- `prime_numbers_in_a_quadratic_form.tex`, Section 2 (lines 103–164):
  - Set $S$: `TripleSet`.
  - First involution $g_0$ and $G_0 = \langle g_0 \rangle_2$: `g0Fun`, `g0Equiv`, `g0Group`,
    `card_fixedPoints_g0Group_eq_one`, `odd_card_tripleSet`.
  - Ten-region partition $S_1, \dots, S_{10}$ (lines 109–120): `inPart`, `existsUnique_inPart`,
    `partIndex`.
  - Well-definedness and involutivity of $g$ (lines 121–160): `pos_applyMatT_of_mem_tripleSet`,
    `pairIndex`, `inPart_pairIndex_applyMatT`, `gEquiv`, `gEquiv_sq`, `gGroup`.
  - Oddness of $|S^G|$ (line 161): `odd_card_fixedPoints_gGroup`.

## Formalization Notes

In `S₃`, `S₈`, and `g|_{S₈}`, this module incorporates the literal `.tex` typo repairs verified in
`ErrataWitnesses`:
- `S₃` (line 112): upper bound `5 * (3 * y - 4 * z)` in place of `5(3x - 4z)`.
- `S₈` (line 117): strict upper bound `6 * x < 6 * y` in place of `6x ≤ 6y`.
- `g|_{S₈}` (line 131): `(-x + y, y, 6 * x - 3 * y + z)` via `applyMatT 7` in place of
  `(-x + y, y, 6x - 3y - z)`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19763

/-- The set of positive integer triples `(x, y, z)` satisfying `3 * x ^ 2 + y * z = p`. -/
def TripleSet (p : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {v | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧ 3 * v.1 ^ 2 + v.2.1 * v.2.2 = p}

/-- Definitional formula for `TripleSet`. -/
theorem tripleSet_def (p : ℕ) :
    TripleSet p = {v | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧ 3 * v.1 ^ 2 + v.2.1 * v.2.2 = p} := rfl

/-- Membership characterization for `TripleSet`. -/
@[simp] theorem mem_tripleSet {p : ℕ} {v : ℕ × ℕ × ℕ} :
    v ∈ TripleSet p ↔ 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧ 3 * v.1 ^ 2 + v.2.1 * v.2.2 = p :=
  Iff.rfl

/-- Explicit finite bounding-box realization of `TripleSet p`. -/
def tripleFinset (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 p ×ˢ Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter
    fun v ↦ 3 * v.1 ^ 2 + v.2.1 * v.2.2 = p

/-- Membership characterization for `tripleFinset`. -/
@[simp] theorem mem_tripleFinset {p : ℕ} {v : ℕ × ℕ × ℕ} :
    v ∈ tripleFinset p ↔
      0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧ 3 * v.1 ^ 2 + v.2.1 * v.2.2 = p := by
  simp only [tripleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩, ⟨hz1, _⟩⟩, h⟩
    exact ⟨hx1, hy1, hz1, h⟩
  · rintro ⟨hx, hy, hz, h⟩
    have hx_le : v.1 ≤ p := by nlinarith
    have hy_le : v.2.1 ≤ p := by nlinarith
    have hz_le : v.2.2 ≤ p := by nlinarith
    exact ⟨⟨⟨hx, hx_le⟩, ⟨hy, hy_le⟩, ⟨hz, hz_le⟩⟩, h⟩

/-- Finiteness of `TripleSet p` witnessed by `tripleFinset p`. -/
instance instFintypeTripleSet (p : ℕ) : Fintype (TripleSet p) :=
  Fintype.ofFinset (tripleFinset p) fun _ ↦ mem_tripleFinset.trans mem_tripleSet.symm

/-- Coerces a triple of natural numbers to an integer triple. -/
def toIntTriple (v : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  ((v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ))

/-- Definitional formula for `toIntTriple`. -/
theorem toIntTriple_def (v : ℕ × ℕ × ℕ) :
    toIntTriple v = ((v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)) := rfl

/-- `toIntTriple` is injective. -/
theorem toIntTriple_inj {u v : ℕ × ℕ × ℕ} : toIntTriple u = toIntTriple v ↔ u = v := by
  constructor
  · intro h
    rcases u with ⟨u1, u2, u3⟩
    rcases v with ⟨v1, v2, v3⟩
    simp only [toIntTriple_def, Prod.mk.injEq, Nat.cast_inj] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  · rintro rfl
    rfl

/-- Evaluation of `quadForm3` on `toIntTriple v`. -/
@[simp] theorem quadForm3_toIntTriple (v : ℕ × ℕ × ℕ) :
    quadForm3 (toIntTriple v) = 3 * (v.1 : ℤ) ^ 2 + (v.2.1 : ℤ) * (v.2.2 : ℤ) := rfl

private lemma isPGroup_two_zpowers {α : Type*} {σ : Equiv.Perm α} (hσ : σ ^ 2 = 1) :
    IsPGroup 2 (Subgroup.zpowers σ) := by
  intro m
  refine ⟨1, ?_⟩
  rw [pow_one]
  ext v
  rcases Subgroup.mem_zpowers_iff.mp m.2 with ⟨k, hk⟩
  have hm2 : (m : Equiv.Perm α) ^ 2 = 1 := by
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hσ, one_zpow]
  simpa using congrArg (fun f : Equiv.Perm α ↦ f v) hm2

private lemma mem_fixedPoints_zpowers_iff {α : Type*} {σ : Equiv.Perm α} (hσ : σ ^ 2 = 1)
    {v : α} : v ∈ MulAction.fixedPoints (Subgroup.zpowers σ) α ↔ σ v = v := by
  constructor
  · intro hv
    have h1 := MulAction.mem_fixedPoints.mp hv ⟨σ, Subgroup.mem_zpowers σ⟩
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h1
  · intro hσv
    rw [MulAction.mem_fixedPoints]
    rintro ⟨τ, hτ⟩
    rcases Subgroup.mem_zpowers_iff.mp hτ with ⟨k, rfl⟩
    rw [Subgroup.smul_def, Equiv.Perm.smul_def, Subgroup.coe_mk]
    have hσinv : σ⁻¹ v = v := by
      have hinv : σ⁻¹ = σ := inv_eq_iff_mul_eq_one.mpr (by simpa [sq] using hσ)
      rw [hinv]
      exact hσv
    have hfix : ∀ m : ℤ, (σ ^ m) v = v := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hσv, ih]
      | pred n ih => rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hσinv, ih]
    exact hfix k

/-- Coordinate-swap map `g₀(x, y, z) = (x, z, y)` on `ℕ × ℕ × ℕ`. -/
def g0Fun (v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (v.1, v.2.2, v.2.1)

/-- Definitional formula for `g0Fun`. -/
theorem g0Fun_def (v : ℕ × ℕ × ℕ) : g0Fun v = (v.1, v.2.2, v.2.1) := rfl

/-- `g0Fun` is an involution. -/
@[simp] theorem g0Fun_g0Fun (v : ℕ × ℕ × ℕ) : g0Fun (g0Fun v) = v := rfl

/-- `g0Fun` preserves `TripleSet p`. -/
theorem g0Fun_mem_tripleSet {p : ℕ} {v : ℕ × ℕ × ℕ} (hv : v ∈ TripleSet p) :
    g0Fun v ∈ TripleSet p := by
  rcases hv with ⟨hx, hy, hz, h⟩
  refine ⟨hx, hz, hy, ?_⟩
  simpa [g0Fun, mul_comm v.2.2 v.2.1] using h

/-- The involution `g₀(x, y, z) = (x, z, y)` as a permutation of `TripleSet p`. -/
def g0Equiv (p : ℕ) : Equiv.Perm (TripleSet p) where
  toFun v := ⟨g0Fun v.1, g0Fun_mem_tripleSet v.2⟩
  invFun v := ⟨g0Fun v.1, g0Fun_mem_tripleSet v.2⟩
  left_inv v := Subtype.ext (g0Fun_g0Fun v.1)
  right_inv v := Subtype.ext (g0Fun_g0Fun v.1)

/-- Evaluation of `g0Equiv p` on underlying triples. -/
@[simp] theorem coe_g0Equiv_apply (p : ℕ) (v : TripleSet p) :
    ((g0Equiv p v : TripleSet p) : ℕ × ℕ × ℕ) = g0Fun v.1 := rfl

/-- `g0Equiv p` squares to the identity permutation. -/
theorem g0Equiv_sq (p : ℕ) : g0Equiv p ^ 2 = 1 :=
  Equiv.ext fun v ↦ Subtype.ext (by simp [sq, g0Fun])

/-- The cyclic subgroup `G₀ = ⟨g₀⟩` acting on `TripleSet p`. -/
def g0Group (p : ℕ) : Subgroup (Equiv.Perm (TripleSet p)) :=
  Subgroup.zpowers (g0Equiv p)

/-- Definitional formula for `g0Group`. -/
theorem g0Group_def (p : ℕ) : g0Group p = Subgroup.zpowers (g0Equiv p) := rfl

/-- `g0Group p` is a 2-group. -/
theorem isPGroup_g0Group (p : ℕ) : IsPGroup 2 (g0Group p) :=
  isPGroup_two_zpowers (g0Equiv_sq p)

/-- Fixed points of `g0Group p` on `TripleSet p` are triples with `y = z`. -/
theorem mem_fixedPoints_g0Group_iff {p : ℕ} {v : TripleSet p} :
    v ∈ MulAction.fixedPoints (g0Group p) (TripleSet p) ↔ v.1.2.1 = v.1.2.2 := by
  rw [g0Group_def, mem_fixedPoints_zpowers_iff (g0Equiv_sq p), Subtype.ext_iff,
    coe_g0Equiv_apply, g0Fun_def]
  constructor
  · intro h
    exact (congrArg (fun t : ℕ × ℕ × ℕ ↦ t.2.1) h).symm
  · intro h
    rcases v with ⟨⟨x, y, z⟩, _⟩
    dsimp only at h
    subst h
    rfl

/-- For prime `p ≡ 1 [MOD 3]`, `g0Group p` has a unique fixed point in `TripleSet p`. -/
theorem card_fixedPoints_g0Group_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    Nat.card (MulAction.fixedPoints (g0Group p) (TripleSet p)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  obtain ⟨⟨y, x⟩, ⟨hy, hx, hxy⟩, huniq⟩ :=
    existsUnique_sq_add_three_mul_sq_of_prime_mod_three_eq_one hp hp3
  have hv_mem : (x, y, y) ∈ TripleSet p := by
    refine ⟨hx, hy, hy, ?_⟩
    linarith [show y ^ 2 = y * y by ring]
  have hv_fix : ⟨(x, y, y), hv_mem⟩ ∈ MulAction.fixedPoints (g0Group p) (TripleSet p) :=
    mem_fixedPoints_g0Group_iff.mpr rfl
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨⟨⟨(x, y, y), hv_mem⟩, hv_fix⟩⟩⟩
  have ha := mem_fixedPoints_g0Group_iff.mp a.2
  have hb := mem_fixedPoints_g0Group_iff.mp b.2
  have ha_eq : (a.1.1.2.1, a.1.1.1) = (y, x) := by
    refine huniq (a.1.1.2.1, a.1.1.1) ⟨a.1.2.2.1, a.1.2.1, ?_⟩
    have ha3 := a.1.2.2.2.2
    rw [← ha] at ha3
    linarith [show a.1.1.2.1 ^ 2 = a.1.1.2.1 * a.1.1.2.1 by ring]
  have hb_eq : (b.1.1.2.1, b.1.1.1) = (y, x) := by
    refine huniq (b.1.1.2.1, b.1.1.1) ⟨b.1.2.2.1, b.1.2.1, ?_⟩
    have hb3 := b.1.2.2.2.2
    rw [← hb] at hb3
    linarith [show b.1.1.2.1 ^ 2 = b.1.1.2.1 * b.1.1.2.1 by ring]
  have hax : a.1.1.1 = x := congrArg Prod.snd ha_eq
  have hay : a.1.1.2.1 = y := congrArg Prod.fst ha_eq
  have haz : a.1.1.2.2 = y := ha.symm.trans hay
  have hbx : b.1.1.1 = x := congrArg Prod.snd hb_eq
  have hby : b.1.1.2.1 = y := congrArg Prod.fst hb_eq
  have hbz : b.1.1.2.2 = y := hb.symm.trans hby
  have ha_val : a.1.1 = (x, y, y) := Prod.ext hax (Prod.ext hay haz)
  have hb_val : b.1.1 = (x, y, y) := Prod.ext hbx (Prod.ext hby hbz)
  exact Subtype.ext (Subtype.ext (ha_val.trans hb_val.symm))

/-- For prime `p ≡ 1 [MOD 3]`, `TripleSet p` has odd cardinality. -/
theorem odd_card_tripleSet {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    Odd (Nat.card (TripleSet p)) := by
  have hmod :
      Nat.card (TripleSet p) ≡
        Nat.card (MulAction.fixedPoints (g0Group p) (TripleSet p)) [MOD 2] :=
    primeGroup_card_modEq_fixedPoints Nat.prime_two (g0Group p) (isPGroup_g0Group p) (TripleSet p)
  rw [card_fixedPoints_g0Group_eq_one hp hp3] at hmod
  exact Nat.odd_iff.mpr (by simpa [Nat.ModEq] using hmod)

/-- The repaired ten-region partition `S₁, …, S₁₀` (indexed by `0, …, 9`) on `ℤ × ℤ × ℤ`. -/
def inPart (i : Fin 10) (v : ℤ × ℤ × ℤ) : Prop :=
  let x := v.1
  let y := v.2.1
  let z := v.2.2
  match i.1 with
  | 0 => 6 * x ≤ y - 3 * z
  | 1 => 5 * (y - 3 * z) < 30 * x ∧ 30 * x ≤ 6 * (y - 2 * z)
  | 2 => 12 * (y - 2 * z) < 60 * x ∧ 60 * x ≤ 5 * (3 * y - 4 * z)
  | 3 => 7 * (3 * y - 4 * z) < 84 * x ∧ 84 * x ≤ 24 * (y - z)
  | 4 => 24 * (y - z) < 84 * x ∧ 84 * x ≤ 7 * (4 * y - 3 * z)
  | 5 => 5 * (4 * y - 3 * z) < 60 * x ∧ 60 * x ≤ 12 * (2 * y - z)
  | 6 => 6 * (2 * y - z) < 30 * x ∧ 30 * x ≤ 5 * (3 * y - z)
  | 7 => 3 * y - z < 6 * x ∧ 6 * x < 6 * y
  | 8 => y < x
  | _ => y = x

/-- Definitional characterization of `inPart`. -/
theorem inPart_def (i : Fin 10) (v : ℤ × ℤ × ℤ) :
    inPart i v ↔
      match i.1 with
      | 0 => 6 * v.1 ≤ v.2.1 - 3 * v.2.2
      | 1 => 5 * (v.2.1 - 3 * v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 6 * (v.2.1 - 2 * v.2.2)
      | 2 => 12 * (v.2.1 - 2 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 5 * (3 * v.2.1 - 4 * v.2.2)
      | 3 => 7 * (3 * v.2.1 - 4 * v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 24 * (v.2.1 - v.2.2)
      | 4 => 24 * (v.2.1 - v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 7 * (4 * v.2.1 - 3 * v.2.2)
      | 5 => 5 * (4 * v.2.1 - 3 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 12 * (2 * v.2.1 - v.2.2)
      | 6 => 6 * (2 * v.2.1 - v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 5 * (3 * v.2.1 - v.2.2)
      | 7 => 3 * v.2.1 - v.2.2 < 6 * v.1 ∧ 6 * v.1 < 6 * v.2.1
      | 8 => v.2.1 < v.1
      | _ => v.2.1 = v.1 := Iff.rfl

@[simp] theorem inPart_zero (v : ℤ × ℤ × ℤ) :
    inPart 0 v ↔ 6 * v.1 ≤ v.2.1 - 3 * v.2.2 := Iff.rfl

@[simp] theorem inPart_one (v : ℤ × ℤ × ℤ) :
    inPart 1 v ↔ 5 * (v.2.1 - 3 * v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 6 * (v.2.1 - 2 * v.2.2) :=
  Iff.rfl

@[simp] theorem inPart_two (v : ℤ × ℤ × ℤ) :
    inPart 2 v ↔ 12 * (v.2.1 - 2 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 5 * (3 * v.2.1 - 4 * v.2.2) :=
  Iff.rfl

@[simp] theorem inPart_three (v : ℤ × ℤ × ℤ) :
    inPart 3 v ↔ 7 * (3 * v.2.1 - 4 * v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 24 * (v.2.1 - v.2.2) :=
  Iff.rfl

@[simp] theorem inPart_four (v : ℤ × ℤ × ℤ) :
    inPart 4 v ↔ 24 * (v.2.1 - v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 7 * (4 * v.2.1 - 3 * v.2.2) :=
  Iff.rfl

@[simp] theorem inPart_five (v : ℤ × ℤ × ℤ) :
    inPart 5 v ↔ 5 * (4 * v.2.1 - 3 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 12 * (2 * v.2.1 - v.2.2) :=
  Iff.rfl

@[simp] theorem inPart_six (v : ℤ × ℤ × ℤ) :
    inPart 6 v ↔ 6 * (2 * v.2.1 - v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 5 * (3 * v.2.1 - v.2.2) :=
  Iff.rfl

@[simp] theorem inPart_seven (v : ℤ × ℤ × ℤ) :
    inPart 7 v ↔ 3 * v.2.1 - v.2.2 < 6 * v.1 ∧ 6 * v.1 < 6 * v.2.1 := Iff.rfl

@[simp] theorem inPart_eight (v : ℤ × ℤ × ℤ) :
    inPart 8 v ↔ v.2.1 < v.1 := Iff.rfl

@[simp] theorem inPart_nine (v : ℤ × ℤ × ℤ) :
    inPart 9 v ↔ v.2.1 = v.1 := Iff.rfl

/-- Decidability of `inPart i v`. -/
instance instDecidableInPart (i : Fin 10) (v : ℤ × ℤ × ℤ) : Decidable (inPart i v) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Decidable (6 * v.1 ≤ v.2.1 - 3 * v.2.2))
  | ⟨1, _⟩ => inferInstanceAs
      (Decidable (5 * (v.2.1 - 3 * v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 6 * (v.2.1 - 2 * v.2.2)))
  | ⟨2, _⟩ => inferInstanceAs
      (Decidable (12 * (v.2.1 - 2 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 5 * (3 * v.2.1 - 4 * v.2.2)))
  | ⟨3, _⟩ => inferInstanceAs
      (Decidable (7 * (3 * v.2.1 - 4 * v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 24 * (v.2.1 - v.2.2)))
  | ⟨4, _⟩ => inferInstanceAs
      (Decidable (24 * (v.2.1 - v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 7 * (4 * v.2.1 - 3 * v.2.2)))
  | ⟨5, _⟩ => inferInstanceAs
      (Decidable (5 * (4 * v.2.1 - 3 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 12 * (2 * v.2.1 - v.2.2)))
  | ⟨6, _⟩ => inferInstanceAs
      (Decidable (6 * (2 * v.2.1 - v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 5 * (3 * v.2.1 - v.2.2)))
  | ⟨7, _⟩ => inferInstanceAs
      (Decidable (3 * v.2.1 - v.2.2 < 6 * v.1 ∧ 6 * v.1 < 6 * v.2.1))
  | ⟨8, _⟩ => inferInstanceAs (Decidable (v.2.1 < v.1))
  | ⟨9, _⟩ => inferInstanceAs (Decidable (v.2.1 = v.1))
  | ⟨n + 10, hn⟩ => absurd hn (by omega)

/-- Computable classifier returning the index `0, …, 9` of the region containing `v`. -/
def partIndex (v : ℤ × ℤ × ℤ) : Fin 10 :=
  if 6 * v.1 ≤ v.2.1 - 3 * v.2.2 then 0
  else if 5 * (v.2.1 - 3 * v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 6 * (v.2.1 - 2 * v.2.2) then 1
  else if 12 * (v.2.1 - 2 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 5 * (3 * v.2.1 - 4 * v.2.2) then 2
  else if 7 * (3 * v.2.1 - 4 * v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 24 * (v.2.1 - v.2.2) then 3
  else if 24 * (v.2.1 - v.2.2) < 84 * v.1 ∧ 84 * v.1 ≤ 7 * (4 * v.2.1 - 3 * v.2.2) then 4
  else if 5 * (4 * v.2.1 - 3 * v.2.2) < 60 * v.1 ∧ 60 * v.1 ≤ 12 * (2 * v.2.1 - v.2.2) then 5
  else if 6 * (2 * v.2.1 - v.2.2) < 30 * v.1 ∧ 30 * v.1 ≤ 5 * (3 * v.2.1 - v.2.2) then 6
  else if 3 * v.2.1 - v.2.2 < 6 * v.1 ∧ 6 * v.1 < 6 * v.2.1 then 7
  else if v.2.1 < v.1 then 8
  else 9

private lemma fin10_cases {P : Fin 10 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (i : Fin 10) : P i := by
  rcases i with ⟨n, hn⟩
  interval_cases n
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

/-- Every integer triple `v` belongs to the region `partIndex v`. -/
theorem inPart_partIndex (v : ℤ × ℤ × ℤ) : inPart (partIndex v) v := by
  dsimp only [partIndex]
  split_ifs <;> simp <;> omega

private lemma inPart_inj {v : ℤ × ℤ × ℤ} (hy : 0 < v.2.1) (hz : 0 < v.2.2)
    {i j : Fin 10} (hi : inPart i v) (hj : inPart j v) : i = j := by
  revert hi hj
  refine fin10_cases (P := fun i ↦ inPart i v → inPart j v → i = j)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  all_goals
    intro hi hj
    revert hj
    refine fin10_cases (P := fun k ↦ inPart k v → _ = k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j
    all_goals
      intro hj
      first
      | rfl
      | (exfalso
         simp only [inPart_zero, inPart_one, inPart_two, inPart_three, inPart_four,
           inPart_five, inPart_six, inPart_seven, inPart_eight, inPart_nine] at hi hj
         omega)

private lemma partIndex_eq_of_inPart {v : ℤ × ℤ × ℤ} (hy : 0 < v.2.1) (hz : 0 < v.2.2)
    {i : Fin 10} (hi : inPart i v) : partIndex v = i :=
  inPart_inj hy hz (inPart_partIndex v) hi

/-- Every triple `(x, y, z)` with `0 < y` and `0 < z` lies in a unique region `S_i`. -/
theorem existsUnique_inPart {x y z : ℤ} (hy : 0 < y) (hz : 0 < z) :
    ∃! i : Fin 10, inPart i (x, y, z) :=
  ⟨partIndex (x, y, z), inPart_partIndex (x, y, z),
    fun _ hj ↦ (partIndex_eq_of_inPart hy hz hj).symm⟩

/-- Equivalence between `partIndex v = i` and `inPart i v` when `0 < v.2.1` and `0 < v.2.2`. -/
theorem partIndex_eq_iff {v : ℤ × ℤ × ℤ} (hy : 0 < v.2.1) (hz : 0 < v.2.2) {i : Fin 10} :
    partIndex v = i ↔ inPart i v :=
  ⟨fun h ↦ h ▸ inPart_partIndex v, partIndex_eq_of_inPart hy hz⟩

/-- Pairing permutation on region indices `0, …, 9`: swaps `0 ↔ 8`, `2 ↔ 6`, fixes others. -/
def pairIndex : Fin 10 → Fin 10 := ![8, 1, 6, 3, 4, 5, 2, 7, 0, 9]

/-- `pairIndex` is an involution. -/
@[simp] theorem pairIndex_pairIndex (i : Fin 10) : pairIndex (pairIndex i) = i :=
  fin10_cases (P := fun i ↦ pairIndex (pairIndex i) = i)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i

/-- Applying `applyMatT (pairIndex i)` cancels `applyMatT i`. -/
theorem applyMatT_pairIndex_applyMatT (i : Fin 10) (v : ℤ × ℤ × ℤ) :
    applyMatT (pairIndex i) (applyMatT i v) = v :=
  fin10_cases (P := fun i ↦ applyMatT (pairIndex i) (applyMatT i v) = v)
    (applyMatT_eight_zero v) (applyMatT_one_one v) (applyMatT_six_two v)
    (applyMatT_three_three v) (applyMatT_four_four v) (applyMatT_five_five v)
    (applyMatT_two_six v) (applyMatT_seven_seven v) (applyMatT_zero_eight v)
    (by
      change applyMatT 9 (applyMatT 9 v) = v
      rw [show v = (v.1, v.2.1, v.2.2) from rfl, applyMatT_nine, applyMatT_nine]) i

/-- Region transfer under `applyMatT i`: maps `S_i` into `S_{pairIndex i}` when `0 < v.1, v.2.2`. -/
theorem inPart_pairIndex_applyMatT {i : Fin 10} {v : ℤ × ℤ × ℤ}
    (hx : 0 < v.1) (hz : 0 < v.2.2) (hv : inPart i v) :
    inPart (pairIndex i) (applyMatT i v) := by
  rcases v with ⟨x, y, z⟩
  dsimp only at hx hz
  revert hv
  refine fin10_cases
    (P := fun i ↦ inPart i (x, y, z) → inPart (pairIndex i) (applyMatT i (x, y, z)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  · intro hv; simp only [inPart_zero] at hv; change inPart 8 (applyMatT 0 (x, y, z))
    simp only [applyMatT_zero, inPart_eight]; omega
  · intro hv; simp only [inPart_one] at hv; change inPart 1 (applyMatT 1 (x, y, z))
    simp only [applyMatT_one, inPart_one]; omega
  · intro hv; simp only [inPart_two] at hv; change inPart 6 (applyMatT 2 (x, y, z))
    simp only [applyMatT_two, inPart_six]; omega
  · intro hv; simp only [inPart_three] at hv; change inPart 3 (applyMatT 3 (x, y, z))
    simp only [applyMatT_three, inPart_three]; omega
  · intro hv; simp only [inPart_four] at hv; change inPart 4 (applyMatT 4 (x, y, z))
    simp only [applyMatT_four, inPart_four]; omega
  · intro hv; simp only [inPart_five] at hv; change inPart 5 (applyMatT 5 (x, y, z))
    simp only [applyMatT_five, inPart_five]; omega
  · intro hv; simp only [inPart_six] at hv; change inPart 2 (applyMatT 6 (x, y, z))
    simp only [applyMatT_six, inPart_two]; omega
  · intro hv; simp only [inPart_seven] at hv; change inPart 7 (applyMatT 7 (x, y, z))
    simp only [applyMatT_seven, inPart_seven]; omega
  · intro hv; simp only [inPart_eight] at hv; change inPart 0 (applyMatT 8 (x, y, z))
    simp only [applyMatT_eight, inPart_zero]; omega
  · intro hv; simp only [inPart_nine] at hv; change inPart 9 (applyMatT 9 (x, y, z))
    simp only [applyMatT_nine, inPart_nine]; exact hv

private lemma not_three_mul_sq_eq_prime {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) (a : ℤ) :
    (p : ℤ) ≠ 3 * a ^ 2 := by
  intro h
  have hnat : p = 3 * a.natAbs ^ 2 := by
    zify
    rw [sq_abs, h]
  have hdvd : 3 ∣ p := ⟨a.natAbs ^ 2, hnat⟩
  have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd).symm
  omega

private lemma not_mul_eq_prime_of_two_le {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) : (p : ℤ) ≠ a * b := by
  intro h
  have hnat : p = a.natAbs * b.natAbs := by
    zify
    rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), h]
  have ha2 : 2 ≤ a.natAbs := by omega
  have hb2 : 2 ≤ b.natAbs := by omega
  rcases hp.eq_one_or_self_of_dvd a.natAbs ⟨b.natAbs, hnat⟩ with h1 | hp_eq
  · omega
  · have hb1 : b.natAbs = 1 := by
      have : p * 1 = p * b.natAbs := by simpa [hp_eq] using hnat
      exact (Nat.mul_left_cancel hp.pos this).symm
    omega

private lemma not_mul_eq_two_mul_prime_of_three_le {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) : 2 * (p : ℤ) ≠ a * b := by
  intro h
  have hnat : 2 * p = a.natAbs * b.natAbs := by
    zify
    rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), h]
  have ha3 : 3 ≤ a.natAbs := by omega
  have hb3 : 3 ≤ b.natAbs := by omega
  have hdvd : p ∣ a.natAbs * b.natAbs := ⟨2, by linarith⟩
  rcases hp.dvd_mul.mp hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hk; omega
    have hmul : p * 2 = p * (k * b.natAbs) := by rw [mul_comm, hnat, hk]; ring
    have h2 : 2 = k * b.natAbs := Nat.mul_left_cancel hp.pos hmul
    nlinarith
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hk; omega
    have hmul : p * 2 = p * (a.natAbs * k) := by rw [mul_comm, hnat, hk]; ring
    have h2 : 2 = a.natAbs * k := Nat.mul_left_cancel hp.pos hmul
    nlinarith

/-- For a prime `p` and `v ∈ TripleSet p`, `applyMatT (partIndex (toIntTriple v)) (toIntTriple v)`
has strictly positive coordinates. -/
theorem pos_applyMatT_of_mem_tripleSet {p : ℕ} (hp : p.Prime) {v : ℕ × ℕ × ℕ}
    (hv : v ∈ TripleSet p) :
    let u := applyMatT (partIndex (toIntTriple v)) (toIntTriple v)
    0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 := by
  rcases v with ⟨x, y, z⟩
  rcases hv with ⟨hx0, hy0, hz0, hp_eq⟩
  have hp4 : 4 ≤ p := by
    have h1 : 1 ≤ x := hx0
    have h2 : 1 ≤ y := hy0
    have h3 : 1 ≤ z := hz0
    nlinarith
  have hx : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx0
  have hy : (0 : ℤ) < (y : ℤ) := by exact_mod_cast hy0
  have hz : (0 : ℤ) < (z : ℤ) := by exact_mod_cast hz0
  have hpz : 3 * (x : ℤ) ^ 2 + (y : ℤ) * (z : ℤ) = (p : ℤ) := by exact_mod_cast hp_eq
  have hpart := inPart_partIndex ((x : ℤ), (y : ℤ), (z : ℤ))
  have hqf :
      quadForm3 (applyMatT (partIndex ((x : ℤ), (y : ℤ), (z : ℤ))) ((x : ℤ), (y : ℤ), (z : ℤ))) =
        (p : ℤ) := by
    rw [quadForm3_applyMatT, quadForm3_def]
    exact hpz
  dsimp only [toIntTriple]
  have hstep :
      ∀ i : Fin 10, partIndex ((x : ℤ), (y : ℤ), (z : ℤ)) = i →
        let u := applyMatT i ((x : ℤ), (y : ℤ), (z : ℤ))
        0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 := by
    refine fin10_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hidx <;>
      rw [hidx] at hpart hqf <;> dsimp only
    · simp only [inPart_zero] at hpart
      simp only [applyMatT_zero, quadForm3_def] at hqf ⊢
      refine ⟨by omega, by omega, ?_⟩
      by_contra hle
      have h0 : -6 * (x : ℤ) + (y : ℤ) - 3 * (z : ℤ) = 0 := by omega
      rw [h0, mul_zero, add_zero] at hqf
      exact not_three_mul_sq_eq_prime hp hp4 ((x : ℤ) + (z : ℤ)) hqf.symm
    · simp only [inPart_one] at hpart
      simp only [applyMatT_one, quadForm3_def] at hqf ⊢
      refine ⟨?_, by omega, by omega⟩
      by_contra hle
      have h0 : -5 * (x : ℤ) + (y : ℤ) - 2 * (z : ℤ) = 0 := by omega
      have hfac : (p : ℤ) = (3 * (x : ℤ) + 2 * (z : ℤ)) * ((x : ℤ) + (z : ℤ)) := by
        rw [h0] at hqf
        have hy_eq : (y : ℤ) = 5 * (x : ℤ) + 2 * (z : ℤ) := by omega
        nlinarith
      exact not_mul_eq_prime_of_two_le hp (by omega) (by omega) hfac
    · simp only [inPart_two] at hpart
      simp only [applyMatT_two, quadForm3_def] at hqf ⊢
      refine ⟨by omega, by omega, ?_⟩
      by_contra hle
      have h0 : -12 * (x : ℤ) + 3 * (y : ℤ) - 4 * (z : ℤ) = 0 := by omega
      rw [h0, mul_zero, add_zero] at hqf
      exact not_three_mul_sq_eq_prime hp hp4 (5 * (x : ℤ) - (y : ℤ) + 2 * (z : ℤ)) hqf.symm
    · simp only [inPart_three] at hpart
      simp only [applyMatT_three, quadForm3_def] at hqf ⊢
      refine ⟨?_, by omega, by omega⟩
      by_contra hle
      have h0 : -7 * (x : ℤ) + 2 * (y : ℤ) - 2 * (z : ℤ) = 0 := by omega
      have hfac : 2 * (p : ℤ) = (3 * (x : ℤ) + 2 * (z : ℤ)) * (2 * (x : ℤ) + (z : ℤ)) := by
        rw [h0] at hqf
        have hy_eq : 2 * (y : ℤ) = 7 * (x : ℤ) + 2 * (z : ℤ) := by omega
        nlinarith
      exact not_mul_eq_two_mul_prime_of_three_le hp (by omega) (by omega) hfac
    · simp only [inPart_four] at hpart
      simp only [applyMatT_four, quadForm3_def] at hqf ⊢
      refine ⟨by omega, by omega, ?_⟩
      by_contra hle
      have h0 : -12 * (x : ℤ) + 4 * (y : ℤ) - 3 * (z : ℤ) = 0 := by omega
      rw [h0, mul_zero, add_zero] at hqf
      exact not_three_mul_sq_eq_prime hp hp4 (7 * (x : ℤ) - 2 * (y : ℤ) + 2 * (z : ℤ)) hqf.symm
    · simp only [inPart_five] at hpart
      simp only [applyMatT_five, quadForm3_def] at hqf ⊢
      refine ⟨?_, by omega, by omega⟩
      by_contra hle
      have h0 : -5 * (x : ℤ) + 2 * (y : ℤ) - (z : ℤ) = 0 := by omega
      have hfac : 2 * (p : ℤ) = (3 * (x : ℤ) + (z : ℤ)) * (2 * (x : ℤ) + (z : ℤ)) := by
        rw [h0] at hqf
        have hy_eq : 2 * (y : ℤ) = 5 * (x : ℤ) + (z : ℤ) := by omega
        nlinarith
      exact not_mul_eq_two_mul_prime_of_three_le hp (by omega) (by omega) hfac
    · simp only [inPart_six] at hpart
      simp only [applyMatT_six, quadForm3_def] at hqf ⊢
      refine ⟨by omega, by omega, ?_⟩
      by_contra hle
      have h0 : -6 * (x : ℤ) + 3 * (y : ℤ) - (z : ℤ) = 0 := by omega
      rw [h0, mul_zero, add_zero] at hqf
      exact not_three_mul_sq_eq_prime hp hp4 (5 * (x : ℤ) - 2 * (y : ℤ) + (z : ℤ)) hqf.symm
    · simp only [inPart_seven] at hpart
      simp only [applyMatT_seven]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [inPart_eight] at hpart
      simp only [applyMatT_eight]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [applyMatT_nine]
      exact ⟨hx, hy, hz⟩
  exact hstep _ rfl

/-- The piecewise linear involution `g` acting on `TripleSet p` for a prime `p`. -/
def gEquiv {p : ℕ} (hp : p.Prime) : Equiv.Perm (TripleSet p) :=
  let step (v : TripleSet p) : TripleSet p :=
    let u := applyMatT (partIndex (toIntTriple v.1)) (toIntTriple v.1)
    ⟨(u.1.natAbs, u.2.1.natAbs, u.2.2.natAbs), by
      have hpos := pos_applyMatT_of_mem_tripleSet hp v.2
      have hto : toIntTriple (u.1.natAbs, u.2.1.natAbs, u.2.2.natAbs) = u :=
        Prod.ext (Int.natAbs_of_nonneg hpos.1.le)
          (Prod.ext (Int.natAbs_of_nonneg hpos.2.1.le) (Int.natAbs_of_nonneg hpos.2.2.le))
      have hqf : quadForm3 (toIntTriple (u.1.natAbs, u.2.1.natAbs, u.2.2.natAbs)) = (p : ℤ) := by
        rw [hto, quadForm3_applyMatT, quadForm3_toIntTriple]
        exact_mod_cast v.2.2.2.2
      rw [quadForm3_toIntTriple] at hqf
      refine ⟨Int.natAbs_pos.mpr hpos.1.ne', Int.natAbs_pos.mpr hpos.2.1.ne',
        Int.natAbs_pos.mpr hpos.2.2.ne', ?_⟩
      exact_mod_cast hqf⟩
  have step_inv (v : TripleSet p) : step (step v) = v := by
    have hpos1 := pos_applyMatT_of_mem_tripleSet hp v.2
    have hto1 : toIntTriple (step v).1 =
        applyMatT (partIndex (toIntTriple v.1)) (toIntTriple v.1) :=
      Prod.ext (Int.natAbs_of_nonneg hpos1.1.le)
        (Prod.ext (Int.natAbs_of_nonneg hpos1.2.1.le) (Int.natAbs_of_nonneg hpos1.2.2.le))
    have hpos2 := pos_applyMatT_of_mem_tripleSet hp (step v).2
    have hto2 : toIntTriple (step (step v)).1 =
        applyMatT (partIndex (toIntTriple (step v).1)) (toIntTriple (step v).1) :=
      Prod.ext (Int.natAbs_of_nonneg hpos2.1.le)
        (Prod.ext (Int.natAbs_of_nonneg hpos2.2.1.le) (Int.natAbs_of_nonneg hpos2.2.2.le))
    have hx0 : (0 : ℤ) < (v.1.1 : ℤ) := by exact_mod_cast v.2.1
    have hz0 : (0 : ℤ) < (v.1.2.2 : ℤ) := by exact_mod_cast v.2.2.2.1
    have hin : inPart (pairIndex (partIndex (toIntTriple v.1))) (toIntTriple (step v).1) := by
      rw [hto1]
      exact inPart_pairIndex_applyMatT hx0 hz0 (inPart_partIndex (toIntTriple v.1))
    have hidx : partIndex (toIntTriple (step v).1) = pairIndex (partIndex (toIntTriple v.1)) := by
      rw [hto1] at hin ⊢
      exact (partIndex_eq_iff hpos1.2.1 hpos1.2.2).mpr hin
    apply Subtype.ext
    rw [← toIntTriple_inj, hto2, hidx, hto1, applyMatT_pairIndex_applyMatT]
  { toFun := step
    invFun := step
    left_inv := step_inv
    right_inv := step_inv }

/-- Evaluation of `gEquiv hp` via `toIntTriple` and `applyMatT`. -/
@[simp] theorem coe_gEquiv_apply {p : ℕ} (hp : p.Prime) (v : TripleSet p) :
    toIntTriple ((gEquiv hp v : TripleSet p) : ℕ × ℕ × ℕ) =
      applyMatT (partIndex (toIntTriple v.1)) (toIntTriple v.1) := by
  have hpos := pos_applyMatT_of_mem_tripleSet hp v.2
  exact Prod.ext (Int.natAbs_of_nonneg hpos.1.le)
    (Prod.ext (Int.natAbs_of_nonneg hpos.2.1.le) (Int.natAbs_of_nonneg hpos.2.2.le))

/-- Applying `gEquiv hp` twice returns the original element of `TripleSet p`. -/
@[simp] theorem gEquiv_apply_gEquiv {p : ℕ} (hp : p.Prime) (v : TripleSet p) :
    gEquiv hp (gEquiv hp v) = v :=
  (gEquiv hp).left_inv v

/-- `gEquiv hp` squares to the identity permutation. -/
theorem gEquiv_sq {p : ℕ} (hp : p.Prime) : gEquiv hp ^ 2 = 1 :=
  Equiv.ext fun v ↦ by simp [sq]

/-- The cyclic subgroup `G = ⟨g⟩` acting on `TripleSet p`. -/
def gGroup {p : ℕ} (hp : p.Prime) : Subgroup (Equiv.Perm (TripleSet p)) :=
  Subgroup.zpowers (gEquiv hp)

/-- Definitional formula for `gGroup`. -/
theorem gGroup_def {p : ℕ} (hp : p.Prime) : gGroup hp = Subgroup.zpowers (gEquiv hp) := rfl

/-- `gGroup hp` is a 2-group. -/
theorem isPGroup_gGroup {p : ℕ} (hp : p.Prime) : IsPGroup 2 (gGroup hp) :=
  isPGroup_two_zpowers (gEquiv_sq hp)

/-- Fixed points of `gGroup hp` are triples fixed by `applyMatT (partIndex (toIntTriple v.1))`. -/
theorem mem_fixedPoints_gGroup_iff {p : ℕ} (hp : p.Prime) {v : TripleSet p} :
    v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p) ↔
      applyMatT (partIndex (toIntTriple v.1)) (toIntTriple v.1) = toIntTriple v.1 := by
  rw [gGroup_def, mem_fixedPoints_zpowers_iff (gEquiv_sq hp), Subtype.ext_iff, ← toIntTriple_inj,
    coe_gEquiv_apply]

/-- For prime `p ≡ 1 [MOD 3]`, `gGroup hp` has an odd number of fixed points in `TripleSet p`. -/
theorem odd_card_fixedPoints_gGroup {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    Odd (Nat.card (MulAction.fixedPoints (gGroup hp) (TripleSet p))) := by
  have hmod :
      Nat.card (TripleSet p) ≡
        Nat.card (MulAction.fixedPoints (gGroup hp) (TripleSet p)) [MOD 2] :=
    primeGroup_card_modEq_fixedPoints Nat.prime_two (gGroup hp) (isPGroup_gGroup hp) (TripleSet p)
  have hodd : Nat.card (TripleSet p) % 2 = 1 := Nat.odd_iff.mp (odd_card_tripleSet hp hp3)
  have hmod2 :
      Nat.card (TripleSet p) % 2 =
        Nat.card (MulAction.fixedPoints (gGroup hp) (TripleSet p)) % 2 := hmod
  exact Nat.odd_iff.mpr (hmod2.symm.trans hodd)

/-- Non-vacuity witness: `(1, 2, 2)`, `(1, 1, 4)`, and `(1, 4, 1)` belong to `TripleSet 7`. -/
theorem tripleSet_seven_mem :
    (1, 2, 2) ∈ TripleSet 7 ∧ (1, 1, 4) ∈ TripleSet 7 ∧ (1, 4, 1) ∈ TripleSet 7 := by
  simp [TripleSet]

/-- Non-vacuity witness: `TripleSet 7` is nonempty. -/
theorem tripleSet_nonempty_seven : (TripleSet 7).Nonempty :=
  ⟨(1, 2, 2), tripleSet_seven_mem.1⟩

/-- Concrete fixed-point check on `TripleSet 7`: `(1, 2, 2)` is fixed by `g0Group 7`
and `gGroup`. -/
theorem tripleSet_seven_fixedPoint_witness :
    let v : TripleSet 7 := ⟨(1, 2, 2), tripleSet_seven_mem.1⟩
    v ∈ MulAction.fixedPoints (g0Group 7) (TripleSet 7) ∧
      v ∈ MulAction.fixedPoints (gGroup (by decide : Nat.Prime 7)) (TripleSet 7) := by
  refine ⟨mem_fixedPoints_g0Group_iff.mpr rfl, ?_⟩
  rw [mem_fixedPoints_gGroup_iff]
  decide

end Papers.arxiv_2511_19763
