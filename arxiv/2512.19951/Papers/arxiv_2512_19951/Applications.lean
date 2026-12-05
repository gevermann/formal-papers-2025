module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Zhou, "Efficient Mod Approximation
   and Its Applications to CKKS Ciphertexts", arXiv:2512.19951,
   https://arxiv.org/abs/2512.19951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
public import Papers.arxiv_2512_19951.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications of `ModP`: Homomorphic Rounding and Secret-Share Conversion (`arXiv:2512.19951` §6)

This module formalizes Section 6 (*Other Possible Applications of Mod*, `main.tex:613-652`) of
Yufei Zhou, *Efficient Mod Approximation and Its Applications to CKKS Ciphertexts*
(`arXiv:2512.19951`), covering:

1. Section 6.1 (*Rounding of HE Ciphertexts*, Eqs. (22)–(24), `main.tex:616-635`): exact
   realizations of `Floor(x, p)`, `Ceil(x, p)`, and `Round(x, p)` from `ModP(x, p)` and `comp`,
   together with error propagation under approximate `ModP` (`main.tex:897`).
2. Section 6.2 (*Secret Shares to HE Ciphertexts*, Eqs. (25)–(26) and multi-way tree
   reconstruction, `main.tex:637-652`): direct, two-way split, and arbitrary multi-way tree
   homomorphic reconstruction of `n`-party additive secret shares over `ZMod p`, directly bridging
   to `Cslib.Crypto.Protocols.SecretSharing.additiveShare` in `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2512_19951.heFloor`, `Papers.arxiv_2512_19951.heCeil`, and
  `Papers.arxiv_2512_19951.heRound`: Eqs. (22)–(24) (`main.tex:621, 627, 632`).
* `Papers.arxiv_2512_19951.ShareTree`: multi-way tree for hierarchical homomorphic
  secret-share reconstruction (`main.tex:650`).

## Main results

* `Papers.arxiv_2512_19951.heFloor_eq_floor`, `Papers.arxiv_2512_19951.heCeil_eq_ceil`,
  `Papers.arxiv_2512_19951.heRound_comp_ne_half`,
  `Papers.arxiv_2512_19951.heRound_eq_floor_add_half`, and
  `Papers.arxiv_2512_19951.heRound_nearest`: exactness of all three rounding formulas for all
  `x : ℤ` and `p > 0` (even and odd `p`).
* `Papers.arxiv_2512_19951.secretShare_direct_reconstruct_cslib`: exact reconstruction of
  `Cslib.Crypto.Protocols.SecretSharing.additiveShare` shares over `ZMod p` via `ModP` (Eq. 25).
* `Papers.arxiv_2512_19951.secretShare_twoWay_reconstruct`: exact two-way split reconstruction
  (Eq. 26, `main.tex:648`).
* `Papers.arxiv_2512_19951.ShareTree.evalMod_node_eq` and
  `ShareTree.allInternalSumsBounded_of_fanoutLe`: exactness and input-range reduction
  of arbitrary multi-way tree reconstruction (`main.tex:646-651`).
-/

public section

namespace Papers.arxiv_2512_19951

/-! ### Section 6.1: Homomorphic Rounding of HE Ciphertexts (Eqs. 22–24) -/

/-- Homomorphic floor formula (Eq. 22, `main.tex:621`):
`Floor(x, p) = (1 / p) * (x - ModP(x, p))`. -/
noncomputable def heFloor (x : ℤ) (p : ℕ) : ℝ :=
  (1 / (p : ℝ)) * ((x : ℝ) - (modP x p : ℝ))

/-- Homomorphic ceiling formula (Eq. 23, `main.tex:627`):
`Ceil(x, p) = Floor(x, p) + comp(ModP(x, p), 0.5)`. -/
noncomputable def heCeil (x : ℤ) (p : ℕ) : ℝ :=
  heFloor x p + comp (modP x p : ℝ) (1 / 2)

/-- Homomorphic nearest-integer rounding formula (Eq. 24, `main.tex:632`):
`Round(x, p) = Floor(x, p) + comp(ModP(x, p), p / 2 - 0.25)`. -/
noncomputable def heRound (x : ℤ) (p : ℕ) : ℝ :=
  heFloor x p + comp (modP x p : ℝ) ((p : ℝ) / 2 - 1 / 4)

/-- `heFloor x p` equals the integer Euclidean quotient `x / p` cast to `ℝ`. -/
theorem heFloor_eq_ediv (x : ℤ) {p : ℕ} (hp : 0 < p) :
    heFloor x p = ((x / (p : ℤ) : ℤ) : ℝ) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hspec : (p : ℝ) * ((x / (p : ℤ) : ℤ) : ℝ) + (modP x p : ℝ) = (x : ℝ) := by
    exact_mod_cast ediv_add_modP x p
  unfold heFloor
  field_simp [hpR]
  linarith

/-- Exactness of `Floor(x, p)` (Eq. 22, `main.tex:621`): for all `x : ℤ` and `0 < p`,
`heFloor x p = ⌊(x : ℝ) / p⌋`. -/
theorem heFloor_eq_floor (x : ℤ) {p : ℕ} (hp : 0 < p) :
    heFloor x p = (⌊(x : ℝ) / (p : ℝ)⌋ : ℝ) := by
  rw [heFloor_eq_ediv x hp]
  congr 1
  symm
  rw [Int.floor_eq_iff]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hspec : (p : ℝ) * ((x / (p : ℤ) : ℤ) : ℝ) + (modP x p : ℝ) = (x : ℝ) := by
    exact_mod_cast ediv_add_modP x p
  have hr0 : (0 : ℝ) ≤ (modP x p : ℝ) := by exact_mod_cast modP_nonneg x hp
  have hrp : (modP x p : ℝ) < (p : ℝ) := by exact_mod_cast modP_lt x hp
  constructor
  · rw [le_div_iff₀ hp_pos]
    linarith
  · rw [div_lt_iff₀ hp_pos]
    linarith

/-- Exactness of `Ceil(x, p)` (Eq. 23, `main.tex:627`): for all `x : ℤ` and `0 < p`,
`heCeil x p = ⌈(x : ℝ) / p⌉`. -/
theorem heCeil_eq_ceil (x : ℤ) {p : ℕ} (hp : 0 < p) :
    heCeil x p = (⌈(x : ℝ) / (p : ℝ)⌉ : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hspec : (p : ℝ) * ((x / (p : ℤ) : ℤ) : ℝ) + (modP x p : ℝ) = (x : ℝ) := by
    exact_mod_cast ediv_add_modP x p
  have hr_nn : 0 ≤ modP x p := modP_nonneg x hp
  have hr_lt : modP x p < (p : ℤ) := modP_lt x hp
  unfold heCeil
  rw [heFloor_eq_ediv x hp]
  rcases eq_or_lt_of_le hr_nn with hr0 | hrpos
  · have hcomp : comp (modP x p : ℝ) (1 / 2) = 0 := by
      rw [← hr0, Int.cast_zero]
      exact comp_of_lt (by norm_num)
    rw [hcomp, add_zero]
    congr 1
    symm
    rw [Int.ceil_eq_iff]
    have hdiv : (x : ℝ) / (p : ℝ) = ((x / (p : ℤ) : ℤ) : ℝ) := by
      rw [div_eq_iff hp_pos.ne']
      have : (modP x p : ℝ) = 0 := by exact_mod_cast hr0.symm
      linarith
    rw [hdiv]
    constructor <;> linarith
  · have hr1 : (1 : ℝ) ≤ (modP x p : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hrpos
    have hcomp : comp (modP x p : ℝ) (1 / 2) = 1 := comp_of_gt (by linarith)
    rw [hcomp]
    have hceil : ⌈(x : ℝ) / (p : ℝ)⌉ = x / (p : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      have hrp : (modP x p : ℝ) < (p : ℝ) := by exact_mod_cast hr_lt
      constructor
      · rw [lt_div_iff₀ hp_pos]
        linarith
      · rw [div_le_iff₀ hp_pos]
        linarith
    rw [hceil]
    push_cast
    rfl

/-- Tie-avoidance property (`main.tex:634`): for every `x : ℤ` and `p : ℕ`,
`ModP(x, p) ≠ p / 2 - 1 / 4`, so `comp` in Eq. (24) never returns `0.5`. -/
theorem heRound_comp_ne_half (x : ℤ) (p : ℕ) :
    (modP x p : ℝ) ≠ (p : ℝ) / 2 - 1 / 4 := by
  intro heq
  have h4 : (4 * modP x p + 1 : ℤ) = 2 * (p : ℤ) := by
    have hreal : ((4 * modP x p + 1 : ℤ) : ℝ) = ((2 * (p : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_injective hreal
  omega

/-- Exactness of `Round(x, p)` (Eq. 24, `main.tex:632`): for all `x : ℤ` and `0 < p` (both even
and odd `p`), `heRound x p = ⌊(x : ℝ) / p + 1 / 2⌋` (nearest integer, rounding half-integers
upward). -/
theorem heRound_eq_floor_add_half (x : ℤ) {p : ℕ} (hp : 0 < p) :
    heRound x p = (⌊(x : ℝ) / (p : ℝ) + 1 / 2⌋ : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hspec : (p : ℝ) * ((x / (p : ℤ) : ℤ) : ℝ) + (modP x p : ℝ) = (x : ℝ) := by
    exact_mod_cast ediv_add_modP x p
  have hr_nn : 0 ≤ modP x p := modP_nonneg x hp
  have hr_lt : modP x p < (p : ℤ) := modP_lt x hp
  unfold heRound
  rw [heFloor_eq_ediv x hp]
  by_cases hcmp : 2 * modP x p < (p : ℤ)
  · have hlt_int : 2 * modP x p + 1 ≤ (p : ℤ) := by omega
    have hlt_real : (modP x p : ℝ) < (p : ℝ) / 2 - 1 / 4 := by
      have h : (2 * modP x p + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlt_int
      linarith
    rw [comp_of_lt hlt_real, add_zero]
    congr 1
    symm
    rw [Int.floor_eq_iff]
    have h2r : 2 * (modP x p : ℝ) < (p : ℝ) := by exact_mod_cast hcmp
    have hr0 : (0 : ℝ) ≤ (modP x p : ℝ) := by exact_mod_cast hr_nn
    have hdiv : (x : ℝ) / (p : ℝ) = ((x / (p : ℤ) : ℤ) : ℝ) + (modP x p : ℝ) / (p : ℝ) := by
      field_simp [hp_pos.ne']
      linarith
    rw [hdiv]
    constructor
    · have : 0 ≤ (modP x p : ℝ) / (p : ℝ) := div_nonneg hr0 hp_pos.le
      linarith
    · have : (modP x p : ℝ) / (p : ℝ) < 1 / 2 := by
        rw [div_lt_iff₀ hp_pos]
        linarith
      linarith
  · have hge_int : (p : ℤ) ≤ 2 * modP x p := not_lt.mp hcmp
    have hgt_real : (p : ℝ) / 2 - 1 / 4 < (modP x p : ℝ) := by
      have h : (p : ℝ) ≤ 2 * (modP x p : ℝ) := by exact_mod_cast hge_int
      linarith
    rw [comp_of_gt hgt_real]
    have hfl : ⌊(x : ℝ) / (p : ℝ) + 1 / 2⌋ = x / (p : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      have hdiv : (x : ℝ) / (p : ℝ) = ((x / (p : ℤ) : ℤ) : ℝ) + (modP x p : ℝ) / (p : ℝ) := by
        field_simp [hp_pos.ne']
        linarith
      have h2r : (p : ℝ) ≤ 2 * (modP x p : ℝ) := by exact_mod_cast hge_int
      have hrp : (modP x p : ℝ) < (p : ℝ) := by exact_mod_cast hr_lt
      rw [hdiv]
      constructor
      · have : 1 / 2 ≤ (modP x p : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]
          linarith
        linarith
      · have : (modP x p : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hrp
        linarith
    rw [hfl]
    push_cast
    rfl

/-- Nearest-integer optimality of `Round(x, p)` (`main.tex:617, 632`): `heRound x p` lies within
distance `1/2` of `x / p` and minimizes `|x / p - m|` over all integers `m : ℤ`. -/
theorem heRound_nearest (x : ℤ) {p : ℕ} (hp : 0 < p) :
    |(x : ℝ) / (p : ℝ) - heRound x p| ≤ 1 / 2 ∧
    ∀ m : ℤ, |(x : ℝ) / (p : ℝ) - heRound x p| ≤ |(x : ℝ) / (p : ℝ) - (m : ℝ)| := by
  rw [heRound_eq_floor_add_half x hp]
  set r : ℝ := (x : ℝ) / (p : ℝ)
  set k : ℤ := ⌊r + 1 / 2⌋
  have hk_le : (k : ℝ) ≤ r + 1 / 2 := Int.floor_le (r + 1 / 2)
  have hk_lt : r + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (r + 1 / 2)
  have hdist : |r - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hdist, fun m ↦ ?_⟩
  rcases lt_trichotomy m k with hlt | rfl | hgt
  · have hm : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hge : 1 / 2 ≤ r - (m : ℝ) := by linarith
    calc
      |r - (k : ℝ)| ≤ 1 / 2 := hdist
      _ ≤ r - (m : ℝ) := hge
      _ ≤ |r - (m : ℝ)| := le_abs_self _
  · exact le_rfl
  · have hm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hge : 1 / 2 ≤ (m : ℝ) - r := by linarith
    calc
      |r - (k : ℝ)| ≤ 1 / 2 := hdist
      _ ≤ (m : ℝ) - r := hge
      _ ≤ |(m : ℝ) - r| := le_abs_self _
      _ = |r - (m : ℝ)| := abs_sub_comm _ _

/-- Error scaling for approximate `Floor(x, p)` (`main.tex:897`, Table 8): an `ε`-accurate `ModP`
approximation yields an `(ε / p)`-accurate floor approximation. -/
theorem heFloor_approx_error (x : ℤ) {p : ℕ} (hp : 0 < p) {approxMod ε : ℝ}
    (herr : |approxMod - (modP x p : ℝ)| ≤ ε) :
    |(1 / (p : ℝ)) * ((x : ℝ) - approxMod) - (⌊(x : ℝ) / (p : ℝ)⌋ : ℝ)| ≤ ε / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [← heFloor_eq_floor x hp]
  unfold heFloor
  have heq : (1 / (p : ℝ)) * ((x : ℝ) - approxMod) - (1 / (p : ℝ)) * ((x : ℝ) - (modP x p : ℝ)) =
      -(approxMod - (modP x p : ℝ)) / (p : ℝ) := by
    field_simp [hp_pos.ne']
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos hp_pos]
  exact div_le_div_of_nonneg_right herr hp_pos.le

/-! ### Section 6.2: Additive Secret Shares to HE Ciphertexts (Eqs. 25–26 & Multi-Way Trees) -/

/-- Direct homomorphic reconstruction of `CslibFrontier`'s `(m + 1)`-party additive secret
sharing over `ZMod p` (Eq. 25, `main.tex:641-644`): lifting each party's share
`s_j = (additiveShare r secret j).val ∈ [0, p)` to `ℤ`, summing, and applying `ModP(·, p)`
recovers `secret.val` identically, with total sum bounded by `(m + 1) * (p - 1)`. -/
theorem secretShare_direct_reconstruct_cslib {m p : ℕ} [NeZero p]
    (r : Fin m → ZMod p) (secret : ZMod p) :
    let shares : Fin (m + 1) → ℕ :=
      fun j ↦ (Cslib.Crypto.Protocols.SecretSharing.additiveShare r secret j).val
    (∀ j, shares j < p) ∧
    (∑ j : Fin (m + 1), shares j ≤ (m + 1) * (p - 1)) ∧
    modP (∑ j : Fin (m + 1), (shares j : ℤ)) p = (secret.val : ℤ) := by
  intro shares
  have hp : 0 < p := NeZero.pos p
  have hlt : ∀ j, shares j < p := fun j ↦
    (Cslib.Crypto.Protocols.SecretSharing.additiveShare r secret j).val_lt
  have hsum_le : ∑ j : Fin (m + 1), shares j ≤ (m + 1) * (p - 1) := by
    calc
      ∑ j : Fin (m + 1), shares j ≤ ∑ _j : Fin (m + 1), (p - 1) :=
        Finset.sum_le_sum fun j _ ↦ Nat.le_sub_one_of_lt (hlt j)
      _ = (m + 1) * (p - 1) := by simp
  refine ⟨hlt, hsum_le, ?_⟩
  have hrecon := Cslib.Crypto.Protocols.SecretSharing.additiveReconstruct_share
    (m := m) (G := ZMod p) r secret (s := Finset.univ)
    ((Cslib.Crypto.Protocols.SecretSharing.additiveAccessStructure_authorized_iff m Finset.univ).mpr
      rfl)
  have hsum_zmod : (∑ j : Fin (m + 1),
      Cslib.Crypto.Protocols.SecretSharing.additiveShare r secret j) = secret := by
    simpa [Cslib.Crypto.Protocols.SecretSharing.additiveReconstruct] using hrecon
  have hcast : ((∑ j : Fin (m + 1), (shares j : ℤ) : ℤ) : ZMod p) = (secret.val : ZMod p) := by
    rw [ZMod.natCast_zmod_val, ← hsum_zmod]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact ZMod.natCast_zmod_val _
  have hmod : modP (∑ j : Fin (m + 1), (shares j : ℤ)) p = modP (secret.val : ℤ) p :=
    modP_eq_iff_zmod.mpr (by simpa using hcast)
  rw [hmod, modP_zmod_val]

/-- Direct homomorphic reconstruction for arbitrary `n`-party additive shares `s : Fin n → ℕ` in
`[0, p)` (Eq. 25, `main.tex:643`), together with the input range bound `≤ n * (p - 1)`. -/
theorem secretShare_direct_reconstruct {n p : ℕ} (s : Fin n → ℕ)
    (hs : ∀ i, s i < p) :
    ∑ i : Fin n, s i ≤ n * (p - 1) ∧
    modP (∑ i : Fin n, (s i : ℤ)) p = (((∑ i : Fin n, s i) % p : ℕ) : ℤ) := by
  constructor
  · calc
      ∑ i : Fin n, s i ≤ ∑ _i : Fin n, (p - 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (hs i)
      _ = n * (p - 1) := by simp
  · rw [← Nat.cast_sum, modP_natCast]

/-- Two-way split reconstruction identity (Eq. 26, `main.tex:648`):
`ModP(ModP(∑_{i < n₁} s_i, p) + ModP(∑_{i ≥ n₁} s_i, p), p) = ModP(∑_i s_i, p)`. -/
theorem secretShare_twoWay_reconstruct {n : ℕ} (n₁ p : ℕ) (s : Fin n → ℤ) :
    modP (modP (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n₁), s i) p +
      modP (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n₁ ≤ i.val), s i) p) p =
      modP (∑ i : Fin n, s i) p := by
  rw [modP_add_modP]
  have hsplit :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n₁), s i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n₁ ≤ i.val), s i) = ∑ i : Fin n, s i := by
    have hcomp : Finset.univ.filter (fun i : Fin n ↦ n₁ ≤ i.val) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < n₁) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hcomp]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < n₁) s
  rw [hsplit]

/-- Multi-way summation tree for hierarchical secret-share reconstruction (`main.tex:650`):
each leaf holds a share `s_i` and each internal node sums its children and applies `ModP(·, p)`. -/
inductive ShareTree (α : Type*) where
  /-- Leaf node carrying a single party's share. -/
  | leaf (val : α) : ShareTree α
  /-- Internal node aggregating a list of child subtrees. -/
  | node (children : List (ShareTree α)) : ShareTree α

namespace ShareTree

/-- Sum of all leaf shares in a `ShareTree ℤ`. -/
def leafSum : ShareTree ℤ → ℤ
  | leaf s => s
  | node cs => (cs.map leafSum).sum

/-- Bottom-up homomorphic evaluation of a `ShareTree ℤ` (`main.tex:650`): internal nodes sum
their children's evaluated values and apply `ModP(·, p)`. -/
def evalMod (p : ℕ) : ShareTree ℤ → ℤ
  | leaf s => s
  | node cs => modP ((cs.map (evalMod p)).sum) p

/-- Total number of `ModP` evaluations executed in a `ShareTree` (equal to the number of internal
nodes, `main.tex:651, 931`). -/
def modCalls {α : Type*} : ShareTree α → ℕ
  | leaf _ => 0
  | node cs => 1 + (cs.map modCalls).sum

/-- Predicate asserting that every leaf share lies in `[0, p)`. -/
def AllLeavesInRange (p : ℕ) : ShareTree ℤ → Prop
  | leaf s => 0 ≤ s ∧ s < (p : ℤ)
  | node cs => ∀ t ∈ cs, AllLeavesInRange p t

/-- Predicate asserting that every internal node has at most `k` children. -/
def FanoutLe {α : Type*} (k : ℕ) : ShareTree α → Prop
  | leaf _ => True
  | node cs => cs.length ≤ k ∧ ∀ t ∈ cs, FanoutLe k t

/-- Predicate asserting that the argument passed to `ModP(·, p)` at every internal node lies in
`[0, B]`. -/
def AllInternalSumsBounded (p B : ℕ) : ShareTree ℤ → Prop
  | leaf _ => True
  | node cs =>
      0 ≤ (cs.map (evalMod p)).sum ∧
      (cs.map (evalMod p)).sum ≤ (B : ℤ) ∧
      ∀ t ∈ cs, AllInternalSumsBounded p B t

/-- `leafSum` on a leaf node. -/
@[simp]
theorem leafSum_leaf (s : ℤ) : leafSum (leaf s) = s := by
  simp [leafSum]

/-- `leafSum` on an internal node. -/
@[simp]
theorem leafSum_node (cs : List (ShareTree ℤ)) : leafSum (node cs) = (cs.map leafSum).sum := by
  simp [leafSum]

/-- `evalMod` on a leaf node. -/
@[simp]
theorem evalMod_leaf (p : ℕ) (s : ℤ) : evalMod p (leaf s) = s := by
  simp [evalMod]

/-- `evalMod` on an internal node. -/
@[simp]
theorem evalMod_node (p : ℕ) (cs : List (ShareTree ℤ)) :
    evalMod p (node cs) = modP ((cs.map (evalMod p)).sum) p := by
  simp [evalMod]

/-- `modCalls` on a leaf node is `0`. -/
@[simp]
theorem modCalls_leaf {α : Type*} (s : α) : modCalls (leaf s) = 0 := by
  simp [modCalls]

/-- `modCalls` on an internal node is `1` plus the sum over children. -/
@[simp]
theorem modCalls_node {α : Type*} (cs : List (ShareTree α)) :
    modCalls (node cs) = 1 + (cs.map modCalls).sum := by
  simp [modCalls]

/-- Characterization of `AllLeavesInRange` on a leaf. -/
theorem allLeavesInRange_leaf_iff (p : ℕ) (s : ℤ) :
    AllLeavesInRange p (leaf s) ↔ 0 ≤ s ∧ s < (p : ℤ) := by
  simp [AllLeavesInRange]

/-- Characterization of `AllLeavesInRange` on an internal node. -/
theorem allLeavesInRange_node_iff (p : ℕ) (cs : List (ShareTree ℤ)) :
    AllLeavesInRange p (node cs) ↔ ∀ t ∈ cs, AllLeavesInRange p t := by
  simp [AllLeavesInRange]

/-- Characterization of `FanoutLe` on a leaf. -/
theorem fanoutLe_leaf {α : Type*} (k : ℕ) (s : α) : FanoutLe k (leaf s) := by
  simp [FanoutLe]

/-- Characterization of `FanoutLe` on an internal node. -/
theorem fanoutLe_node_iff {α : Type*} (k : ℕ) (cs : List (ShareTree α)) :
    FanoutLe k (node cs) ↔ cs.length ≤ k ∧ ∀ t ∈ cs, FanoutLe k t := by
  simp [FanoutLe]

/-- Characterization of `AllInternalSumsBounded` on a leaf. -/
theorem allInternalSumsBounded_leaf (p B : ℕ) (s : ℤ) :
    AllInternalSumsBounded p B (leaf s) := by
  simp [AllInternalSumsBounded]

/-- Characterization of `AllInternalSumsBounded` on an internal node. -/
theorem allInternalSumsBounded_node_iff (p B : ℕ) (cs : List (ShareTree ℤ)) :
    AllInternalSumsBounded p B (node cs) ↔
      0 ≤ (cs.map (evalMod p)).sum ∧
      (cs.map (evalMod p)).sum ≤ (B : ℤ) ∧
      ∀ t ∈ cs, AllInternalSumsBounded p B t := by
  simp [AllInternalSumsBounded]

private theorem evalMod_modP_eq (p : ℕ) :
    ∀ t : ShareTree ℤ, modP (evalMod p t) p = modP (leafSum t) p
  | leaf s => by simp
  | node cs => by
    rw [evalMod_node, leafSum_node, modP_modP]
    have hlist : ∀ l : List (ShareTree ℤ),
        (∀ u ∈ l, modP (evalMod p u) p = modP (leafSum u) p) →
        modP ((l.map (evalMod p)).sum) p = modP ((l.map leafSum).sum) p := by
      intro l hl
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [← modP_add_modP, hl hd (by simp), ih (fun u hu ↦ hl u (by simp [hu])), modP_add_modP]
    exact hlist cs fun u hu ↦ evalMod_modP_eq p u
termination_by t => sizeOf t
decreasing_by
  have hmem := List.sizeOf_lt_of_mem hu
  simp only [node.sizeOf_spec]
  omega

/-- Exactness of arbitrary multi-way tree reconstruction (`main.tex:650`): for any rooted tree
with an internal root node, bottom-up `ModP` evaluation returns `ModP(leafSum, p)`. -/
theorem evalMod_node_eq (p : ℕ) (cs : List (ShareTree ℤ)) :
    (node cs).evalMod p = modP (node cs).leafSum p := by
  have h := evalMod_modP_eq p (node cs)
  simpa [evalMod_node, modP_modP] using h

/-- For any tree whose leaves lie in `[0, p)` (including a single leaf), `evalMod p t` equals
`modP (leafSum t) p`. -/
theorem evalMod_eq_of_allLeavesInRange {p : ℕ} {t : ShareTree ℤ} (h : AllLeavesInRange p t) :
    t.evalMod p = modP t.leafSum p := by
  cases t with
  | leaf s =>
    have hs := (allLeavesInRange_leaf_iff p s).mp h
    rw [evalMod_leaf, leafSum_leaf]
    exact (modP_eq_of_mem_Ico hs.1 hs.2).symm
  | node cs =>
    exact evalMod_node_eq p cs

/-- Every subtree of a tree with leaves in `[0, p)` evaluates to a value in `[0, p)`. -/
theorem evalMod_mem_Ico {p : ℕ} (hp : 0 < p) {t : ShareTree ℤ} (h : AllLeavesInRange p t) :
    0 ≤ t.evalMod p ∧ t.evalMod p < (p : ℤ) := by
  cases t with
  | leaf s =>
    rw [evalMod_leaf]
    exact (allLeavesInRange_leaf_iff p s).mp h
  | node cs =>
    rw [evalMod_node]
    exact ⟨modP_nonneg _ hp, modP_lt _ hp⟩

/-- Input-range reduction theorem for multi-way tree reconstruction (`main.tex:646-650`):
if every leaf share lies in `[0, p)` and every internal node has fanout at most `k`, then the
argument passed to `ModP(·, p)` at every internal node lies in `[0, k * (p - 1)]`. -/
theorem allInternalSumsBounded_of_fanoutLe {p k : ℕ} (hp : 0 < p) :
    ∀ {t : ShareTree ℤ}, AllLeavesInRange p t → FanoutLe k t →
      AllInternalSumsBounded p (k * (p - 1)) t
  | leaf s, _, _ => allInternalSumsBounded_leaf p (k * (p - 1)) s
  | node cs, hr, hf => by
    have hr' := (allLeavesInRange_node_iff p cs).mp hr
    have hf' := (fanoutLe_node_iff k cs).mp hf
    have hsum_bounds : ∀ l : List (ShareTree ℤ),
        (∀ u ∈ l, AllLeavesInRange p u) →
        0 ≤ (l.map (evalMod p)).sum ∧
        (l.map (evalMod p)).sum ≤ (l.length : ℤ) * ((p - 1 : ℕ) : ℤ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons hd tl ih =>
        have hhd := evalMod_mem_Ico hp (hl hd (by simp))
        have htl := ih (fun u hu ↦ hl u (by simp [hu]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hhd_le : hd.evalMod p ≤ ((p - 1 : ℕ) : ℤ) := by omega
        constructor
        · linarith
        · nlinarith
    have hcs := hsum_bounds cs hr'
    have hlen_le : (cs.length : ℤ) * ((p - 1 : ℕ) : ℤ) ≤ ((k * (p - 1) : ℕ) : ℤ) := by
      have h1 : cs.length ≤ k := hf'.1
      push_cast
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h1) (Int.natCast_nonneg _)
    rw [allInternalSumsBounded_node_iff]
    refine ⟨hcs.1, le_trans hcs.2 hlen_le, fun u hu ↦ ?_⟩
    exact allInternalSumsBounded_of_fanoutLe hp (hr' u hu) (hf'.2 u hu)

/-- Concrete 8-party, 2-group-of-4 tree reconstruction over `ZMod 16` from `main.tex:931`
(Table 9, column `8*`): executes exactly `3` calls to `ModP`, bounds every `ModP` input argument
by `4 * 15 = 60` (halving the direct `8 * 15 = 120` range), and reconstructs the exact secret. -/
theorem eight_party_two_group_tree_spec (s : Fin 8 → ℤ)
    (hs : ∀ i, 0 ≤ s i ∧ s i < 16) :
    let leftGroup := node [leaf (s 0), leaf (s 1), leaf (s 2), leaf (s 3)]
    let rightGroup := node [leaf (s 4), leaf (s 5), leaf (s 6), leaf (s 7)]
    let tree := node [leftGroup, rightGroup]
    tree.modCalls = 3 ∧
    tree.AllInternalSumsBounded 16 60 ∧
    tree.evalMod 16 = modP (∑ i : Fin 8, s i) 16 := by
  intro leftGroup rightGroup tree
  have hcalls : tree.modCalls = 3 := by
    simp [tree, leftGroup, rightGroup]
  have hr : tree.AllLeavesInRange 16 := by
    rw [allLeavesInRange_node_iff]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · rw [allLeavesInRange_node_iff]
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact (allLeavesInRange_leaf_iff 16 _).mpr (hs _)
    · rw [allLeavesInRange_node_iff]
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact (allLeavesInRange_leaf_iff 16 _).mpr (hs _)
  have hf : tree.FanoutLe 4 := by
    rw [fanoutLe_node_iff]
    refine ⟨by simp, fun t ht ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · rw [fanoutLe_node_iff]
      refine ⟨by simp, fun u hu ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact fanoutLe_leaf 4 _
    · rw [fanoutLe_node_iff]
      refine ⟨by simp, fun u hu ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact fanoutLe_leaf 4 _
  have hbound : tree.AllInternalSumsBounded 16 60 := by
    simpa using allInternalSumsBounded_of_fanoutLe (p := 16) (k := 4) (by norm_num) hr hf
  have heval : tree.evalMod 16 = modP (∑ i : Fin 8, s i) 16 := by
    rw [evalMod_node_eq]
    congr 1
    simp only [leftGroup, rightGroup, leafSum_node, leafSum_leaf, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_eight]
    ring
  exact ⟨hcalls, hbound, heval⟩

end ShareTree

end Papers.arxiv_2512_19951
