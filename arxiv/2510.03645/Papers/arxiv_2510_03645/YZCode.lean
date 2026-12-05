module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import Papers.arxiv_2510_03645.FoldedRSListRecovery

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Yamakawa–Zhandry Folded Reed–Solomon Code Family (Fact `fact:code-exists`)

This module instantiates the general folded Reed–Solomon list-recovery and block Hamming weight
theorems from `Papers.arxiv_2510_03645.FoldedRSListRecovery` on an explicit binary-field code
family `yzCode n` of block length `n`, folding parameter `m = 32 n`, rate `7/8` (dimension
`K = 28 n²`), and extension field `Cslib.BinaryField (yzFieldDeg n)` with `2^w > 32 n² + 2`,
establishing Fact `fact:code-exists` (`Preliminaries.tex:41-51`; Lemma 4.2 of Yamakawa–Zhandry
2022) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_03645.yzFieldDeg`, `Papers.arxiv_2510_03645.yzFolding`,
  `Papers.arxiv_2510_03645.yzDim`, `Papers.arxiv_2510_03645.yzPrimitive`,
  `Papers.arxiv_2510_03645.yzCode`: explicit parameters and finset of codewords of the
  Yamakawa–Zhandry binary-field folded Reed–Solomon code.

## Main results

* `Papers.arxiv_2510_03645.card_yzCode`: exact cardinality `(2 ^ yzFieldDeg n) ^ (28 * n^2)`.
* `Papers.arxiv_2510_03645.yzCode_isListRecoverable`:
  Fact `fact:code-exists--item:list-recoverable` (`Preliminaries.tex:44`).
* `Papers.arxiv_2510_03645.yzCode_blockHammingWeight_le`: Fact `fact:code-exists--item:hw`
  (`Preliminaries.tex:45-50`).
-/

public section

namespace Papers.arxiv_2510_03645

open InformationTheory

/-- Field extension degree `w = ⌊log₂(32 n² + 2)⌋ + 1` for `yzCode n`, so `q = 2^w > 32 n² + 2`. -/
def yzFieldDeg (n : ℕ) : ℕ :=
  Nat.log 2 (32 * n ^ 2 + 2) + 1

/-- Folding parameter `m = 32 n` for `yzCode n`. -/
def yzFolding (n : ℕ) : ℕ :=
  32 * n

/-- Polynomial degree bound `K = 28 n²` for `yzCode n` (rate `7/8`, dual rate `1/8`). -/
def yzDim (n : ℕ) : ℕ :=
  28 * n ^ 2

theorem yzFieldDeg_eq (n : ℕ) : yzFieldDeg n = Nat.log 2 (32 * n ^ 2 + 2) + 1 := by rfl

theorem yzFolding_eq (n : ℕ) : yzFolding n = 32 * n := by rfl

theorem yzDim_eq (n : ℕ) : yzDim n = 28 * n ^ 2 := by rfl

theorem yzFieldDeg_ge_two (n : ℕ) : 2 ≤ yzFieldDeg n := by
  unfold yzFieldDeg
  have h1 : 1 ≤ Nat.log 2 (32 * n ^ 2 + 2) := Nat.le_log_of_pow_le (by norm_num) (by nlinarith)
  omega

theorem yzFieldDeg_ne_zero (n : ℕ) : yzFieldDeg n ≠ 0 := by
  have := yzFieldDeg_ge_two n
  omega

theorem two_pow_yzFieldDeg_gt (n : ℕ) : 32 * n ^ 2 + 2 < 2 ^ yzFieldDeg n := by
  unfold yzFieldDeg
  exact Nat.lt_pow_succ_log_self (by norm_num) _

theorem two_pow_yzFieldDeg_le (n : ℕ) : 2 ^ yzFieldDeg n ≤ 64 * n ^ 2 + 4 := by
  unfold yzFieldDeg
  rw [pow_succ']
  have hle : 2 ^ Nat.log 2 (32 * n ^ 2 + 2) ≤ 32 * n ^ 2 + 2 :=
    Nat.pow_log_le_self 2 (by omega)
  omega

theorem card_yzField (n : ℕ) :
    Fintype.card (Cslib.BinaryField (yzFieldDeg n)) = 2 ^ yzFieldDeg n := by
  rw [Fintype.card_congr (Cslib.BinaryField.equivFin (yzFieldDeg_ne_zero n)), Fintype.card_fin]

theorem yzFolding_mul_le_card_sub_one (n : ℕ) :
    yzFolding n * n ≤ Fintype.card (Cslib.BinaryField (yzFieldDeg n)) - 1 := by
  rw [card_yzField, yzFolding]
  have hgt := two_pow_yzFieldDeg_gt n
  have hmul : 32 * n * n = 32 * n ^ 2 := by ring
  omega

theorem yzDim_le_folding_mul (n : ℕ) : yzDim n ≤ yzFolding n * n := by
  unfold yzDim yzFolding
  nlinarith

/-- Existence of a primitive element in `Cslib.BinaryField w` for every `w ≠ 0`. -/
private theorem exists_primitive_binaryField {w : ℕ} (hw : w ≠ 0) :
    ∃ k : ℕ, ∃ hk : k < 2 ^ w,
      let γ := (Cslib.BinaryField.equivFin hw).symm ⟨k, hk⟩
      γ ≠ 0 ∧ orderOf γ = 2 ^ w - 1 := by
  classical
  have _ : IsCyclic (Cslib.BinaryField w)ˣ := inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (Cslib.BinaryField w)ˣ)
  let γ : Cslib.BinaryField w := g.val
  have hγ0 : γ ≠ 0 := g.ne_zero
  have hcardF : Fintype.card (Cslib.BinaryField w) = 2 ^ w := by
    rw [Fintype.card_congr (Cslib.BinaryField.equivFin hw), Fintype.card_fin]
  have hord_g : orderOf g = 2 ^ w - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardF]
  have hord_γ : orderOf γ = 2 ^ w - 1 := by
    rw [← hord_g]
    exact orderOf_units
  let idx := Cslib.BinaryField.equivFin hw γ
  refine ⟨idx.val, idx.isLt, ?_⟩
  have hsymm : (Cslib.BinaryField.equivFin hw).symm ⟨idx.val, idx.isLt⟩ = γ := by
    simp [idx]
  simpa [hsymm] using And.intro hγ0 hord_γ

/-- Deterministic canonical primitive element of `Cslib.BinaryField (yzFieldDeg n)`: the element
with smallest integer index in `Fin (2 ^ yzFieldDeg n)` of multiplicative order `2^w - 1`. -/
noncomputable def yzPrimitive (n : ℕ) : Cslib.BinaryField (yzFieldDeg n) := by
  classical
  let h := exists_primitive_binaryField (yzFieldDeg_ne_zero n)
  let k := Nat.find h
  let hk : k < 2 ^ yzFieldDeg n := (Nat.find_spec h).1
  exact (Cslib.BinaryField.equivFin (yzFieldDeg_ne_zero n)).symm ⟨k, hk⟩

theorem yzPrimitive_ne_zero (n : ℕ) : yzPrimitive n ≠ 0 := by
  classical
  exact (Nat.find_spec (exists_primitive_binaryField (yzFieldDeg_ne_zero n))).2.1

theorem orderOf_yzPrimitive (n : ℕ) :
    orderOf (yzPrimitive n) = Fintype.card (Cslib.BinaryField (yzFieldDeg n)) - 1 := by
  classical
  rw [card_yzField]
  exact (Nat.find_spec (exists_primitive_binaryField (yzFieldDeg_ne_zero n))).2.2

/-- Minimality of `yzPrimitive n`: no element of smaller `equivFin` index is primitive. -/
theorem yzPrimitive_min (n : ℕ) {k : ℕ}
    (hk : k < (Cslib.BinaryField.equivFin (yzFieldDeg_ne_zero n) (yzPrimitive n)).val) :
    let γ := (Cslib.BinaryField.equivFin (yzFieldDeg_ne_zero n)).symm
      ⟨k, lt_trans hk (Fin.isLt _)⟩
    ¬ (γ ≠ 0 ∧ orderOf γ = 2 ^ yzFieldDeg n - 1) := by
  classical
  have hval : (Cslib.BinaryField.equivFin (yzFieldDeg_ne_zero n) (yzPrimitive n)).val =
      Nat.find (exists_primitive_binaryField (yzFieldDeg_ne_zero n)) := by
    simp [yzPrimitive]
  rw [hval] at hk
  dsimp only
  intro hgood
  exact Nat.find_min (exists_primitive_binaryField (yzFieldDeg_ne_zero n)) hk
    ⟨lt_trans hk ((Nat.find_spec (exists_primitive_binaryField (yzFieldDeg_ne_zero n))).1), hgood⟩

theorem injective_yzPrimitive_pow (n : ℕ) :
    Function.Injective fun t : Fin (yzFolding n * n) => (yzPrimitive n) ^ (t : ℕ) :=
  injective_pow_fin_of_le_orderOf (yzPrimitive_ne_zero n)
    ((orderOf_yzPrimitive n).symm ▸ yzFolding_mul_le_card_sub_one n)

/-- The explicit Yamakawa–Zhandry binary-field folded Reed–Solomon code `yzCode n` of block length
`n`, folding parameter `32 n`, and rate `7/8`. -/
noncomputable def yzCode (n : ℕ) :
    Finset (Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) :=
  frsCodeFinset (yzPrimitive n) (yzFolding n) n (yzDim n)

theorem card_yzCode (n : ℕ) :
    (yzCode n).card = (2 ^ yzFieldDeg n) ^ yzDim n := by
  rw [yzCode, card_frsCodeFinset (injective_yzPrimitive_pow n) (yzDim_le_folding_mul n),
    card_yzField]

theorem mem_yzCode {n : ℕ} {c : Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)} :
    c ∈ yzCode n ↔ c ∈ frsCode (yzPrimitive n) (yzFolding n) n (yzDim n) := by
  rw [yzCode, mem_frsCodeFinset]

theorem zero_mem_yzCode (n : ℕ) :
    (0 : Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) ∈ yzCode n :=
  mem_yzCode.mpr (Submodule.zero_mem _)

theorem sub_mem_yzCode {n : ℕ}
    {c₁ c₂ : Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)}
    (h1 : c₁ ∈ yzCode n) (h2 : c₂ ∈ yzCode n) : c₁ - c₂ ∈ yzCode n :=
  mem_yzCode.mpr (Submodule.sub_mem _ (mem_yzCode.mp h1) (mem_yzCode.mp h2))

/-- Binomial ratio lower bound: for `k ≤ b ≤ a`, `a ^ k * choose b k ≤ b ^ k * choose a k`. -/
private theorem pow_mul_choose_le_pow_mul_choose {a b k : ℕ} (hkb : k ≤ b) (hba : b ≤ a) :
    a ^ k * Nat.choose b k ≤ b ^ k * Nat.choose a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hih := ih (by omega)
    have hmul_step : (b - k) * a ≤ (a - k) * b := by
      have h1 : k * b ≤ k * a := Nat.mul_le_mul_left k hba
      zify [show k ≤ b by omega, show k ≤ a by omega]
      nlinarith
    have hlhs : a ^ (k + 1) * Nat.choose b (k + 1) * (k + 1) =
        (a ^ k * Nat.choose b k) * ((b - k) * a) := by
      have hc : Nat.choose b (k + 1) * (k + 1) = Nat.choose b k * (b - k) := by
        have := Nat.choose_succ_right_eq b k
        linarith
      calc a ^ (k + 1) * Nat.choose b (k + 1) * (k + 1)
          = a ^ (k + 1) * (Nat.choose b (k + 1) * (k + 1)) := by ring
        _ = a ^ k * a * (Nat.choose b k * (b - k)) := by rw [pow_succ, hc]
        _ = (a ^ k * Nat.choose b k) * ((b - k) * a) := by ring
    have hrhs : b ^ (k + 1) * Nat.choose a (k + 1) * (k + 1) =
        (b ^ k * Nat.choose a k) * ((a - k) * b) := by
      have hc : Nat.choose a (k + 1) * (k + 1) = Nat.choose a k * (a - k) := by
        have := Nat.choose_succ_right_eq a k
        linarith
      calc b ^ (k + 1) * Nat.choose a (k + 1) * (k + 1)
          = b ^ (k + 1) * (Nat.choose a (k + 1) * (k + 1)) := by ring
        _ = b ^ k * b * (Nat.choose a k * (a - k)) := by rw [pow_succ, hc]
        _ = (b ^ k * Nat.choose a k) * ((a - k) * b) := by ring
    have hle_mul : a ^ (k + 1) * Nat.choose b (k + 1) * (k + 1) ≤
        b ^ (k + 1) * Nat.choose a (k + 1) * (k + 1) := by
      rw [hlhs, hrhs]
      exact Nat.mul_le_mul hih hmul_step
    exact Nat.le_of_mul_le_mul_right hle_mul (Nat.succ_pos k)

/-- **Fact `fact:code-exists--item:list-recoverable`** (`Preliminaries.tex:44`) for `yzCode n`:
for all `n ≥ 3` and any parameter `3 ≤ s ≤ n`, `yzCode n` is
`(2 ^ (s / 25), (2 ^ yzFieldDeg n) ^ s, (15 * n + 15) / 16)`-list recoverable. -/
theorem yzCode_isListRecoverable {n s : ℕ} (hn : 3 ≤ n) (hs3 : 3 ≤ s) (hsn : s ≤ n) :
    IsListRecoverable (yzCode n) (2 ^ (s / 25)) ((2 ^ yzFieldDeg n) ^ s) ((15 * n + 15) / 16) := by
  set t : ℕ := (15 * n + 15) / 16
  set r : ℕ := 64 * s
  set m : ℕ := yzFolding n
  set K : ℕ := yzDim n
  set q : ℕ := 2 ^ yzFieldDeg n
  have hK2 : 2 ≤ K := by unfold K yzDim; nlinarith
  have hm_eq : m = 32 * n := rfl
  have hK_eq : K = 28 * n ^ 2 := rfl
  have ht_ge : 15 * n ≤ 16 * t := by omega
  have ht_le : t ≤ n := by omega
  have ht_pos : 1 ≤ t := by omega
  have hq_gt : 32 * n ^ 2 + 2 < q := two_pow_yzFieldDeg_gt n
  have hD_le : r * t * (m - s + 1) ≤ q * (K - 1) := by
    have h1 : r * t * (m - s + 1) ≤ (64 * s) * n * (32 * n) := by
      have hm_le : m - s + 1 ≤ 32 * n := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl ht_le) hm_le
    have h2 : (64 * s) * n * (32 * n) ≤ (32 * n ^ 2 + 2) * (28 * n ^ 2 - 1) := by
      have hn2_pos : 1 ≤ n ^ 2 := by nlinarith
      have hsub : 27 * n ^ 2 ≤ 28 * n ^ 2 - 1 := by omega
      have hlin : 2048 * n ≤ 864 * n ^ 2 := by nlinarith
      calc (64 * s) * n * (32 * n) = 2048 * s * n ^ 2 := by ring
        _ ≤ 2048 * n * n ^ 2 := by gcongr
        _ ≤ (864 * n ^ 2) * n ^ 2 := Nat.mul_le_mul_right _ hlin
        _ ≤ (32 * n ^ 2 + 2) * (27 * n ^ 2) := by nlinarith
        _ ≤ (32 * n ^ 2 + 2) * (28 * n ^ 2 - 1) := Nat.mul_le_mul_left _ hsub
    exact h1.trans (h2.trans (Nat.mul_le_mul_right _ hq_gt.le))
  -- Lower bound `u = (D - 1) / (K - 1) ≥ 66 * s`.
  have hu_ge : 66 * s ≤ (r * t * (m - s + 1) - 1) / (K - 1) := by
    have hD_ge : 1860 * s * n ^ 2 ≤ r * t * (m - s + 1) := by
      have hrt : 60 * s * n ≤ r * t := by
        have h1 : 4 * s * (15 * n) ≤ 4 * s * (16 * t) := Nat.mul_le_mul_left _ ht_ge
        have h2 : 4 * s * (15 * n) = 60 * s * n := by ring
        have h3 : 4 * s * (16 * t) = r * t := by unfold r; ring
        omega
      have hms : 31 * n ≤ m - s + 1 := by omega
      calc 1860 * s * n ^ 2 = (60 * s * n) * (31 * n) := by ring
        _ ≤ (r * t) * (m - s + 1) := Nat.mul_le_mul hrt hms
    have hmul_le : 66 * s * (K - 1) ≤ r * t * (m - s + 1) - 1 := by
      have hKsub : K - 1 < 28 * n ^ 2 := by omega
      have h66 : 66 * s * (28 * n ^ 2) = 1848 * s * n ^ 2 := by ring
      have hle : 66 * s * (K - 1) ≤ 1848 * s * n ^ 2 := by nlinarith
      have hgap : 1 ≤ 12 * s * n ^ 2 := by nlinarith
      have hsplit : 1860 * s * n ^ 2 = 1848 * s * n ^ 2 + 12 * s * n ^ 2 := by ring
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
  -- Check the Guruswami–Rudra monomial count inequality using `67^25 > 2 * 65^25`.
  have hcount : 2 ^ (s / 25) * (m - s + 1) * Nat.choose (r + s) (s + 1) <
      (K - 1) * Nat.choose ((r * t * (m - s + 1) - 1) / (K - 1) + s) (s + 1) := by
    have hchoose_mono : Nat.choose (67 * s) (s + 1) ≤
        Nat.choose ((r * t * (m - s + 1) - 1) / (K - 1) + s) (s + 1) :=
      Nat.choose_le_choose (s + 1) (by omega)
    have hratio : 67 ^ (s + 1) * Nat.choose (65 * s) (s + 1) ≤
        65 ^ (s + 1) * Nat.choose (67 * s) (s + 1) := by
      have hraw := pow_mul_choose_le_pow_mul_choose (a := 67 * s) (b := 65 * s) (k := s + 1)
        (by omega) (by omega)
      rw [mul_pow, mul_pow] at hraw
      have hs_pos : 0 < s ^ (s + 1) := by positivity
      have hre : s ^ (s + 1) * (67 ^ (s + 1) * Nat.choose (65 * s) (s + 1)) ≤
          s ^ (s + 1) * (65 ^ (s + 1) * Nat.choose (67 * s) (s + 1)) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hre hs_pos
    have hbase : 2 * 65 ^ 25 < 67 ^ 25 := by
      have h1 : 23 * 65 ^ 5 ≤ 20 * 67 ^ 5 := by norm_num
      have h2 : 2 * 20 ^ 5 < 23 ^ 5 := by norm_num
      have h3 : (23 * 65 ^ 5) ^ 5 ≤ (20 * 67 ^ 5) ^ 5 := Nat.pow_le_pow_left h1 5
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h3
      have h4 : 2 * 20 ^ 5 * 65 ^ 25 < 23 ^ 5 * 65 ^ 25 :=
        Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      have h5 : 20 ^ 5 * (2 * 65 ^ 25) < 20 ^ 5 * 67 ^ 25 := by linarith
      exact Nat.lt_of_mul_lt_mul_left h5
    have hpow_lt : 2 ^ (s / 25) * 65 ^ (s + 1) < 67 ^ (s + 1) := by
      have hq_le : 25 * (s / 25) ≤ s := Nat.mul_div_le s 25
      have hstep1 : 2 ^ (s / 25) * (65 ^ 25) ^ (s / 25) ≤ (67 ^ 25) ^ (s / 25) := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hbase.le _
      have hrem : 65 ^ (s + 1 - 25 * (s / 25)) < 67 ^ (s + 1 - 25 * (s / 25)) :=
        Nat.pow_lt_pow_left (by norm_num) (by omega)
      have hsplit65 : 65 ^ (s + 1) = (65 ^ 25) ^ (s / 25) * 65 ^ (s + 1 - 25 * (s / 25)) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (by omega)]
      have hsplit67 : 67 ^ (s + 1) = (67 ^ 25) ^ (s / 25) * 67 ^ (s + 1 - 25 * (s / 25)) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit65, hsplit67, ← mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hstep1)
        (Nat.mul_lt_mul_of_pos_left hrem (by positivity))
    have hm_le_K : m - s + 1 ≤ K - 1 := by
      have : 32 * n < 28 * n ^ 2 := by nlinarith
      omega
    have hch_pos : 0 < Nat.choose (65 * s) (s + 1) := Nat.choose_pos (by omega)
    have hrs : r + s = 65 * s := by unfold r; ring
    rw [hrs]
    have h1 : 2 ^ (s / 25) * 65 ^ (s + 1) * Nat.choose (65 * s) (s + 1) <
        67 ^ (s + 1) * Nat.choose (65 * s) (s + 1) :=
      Nat.mul_lt_mul_of_pos_right hpow_lt hch_pos
    have h2 : 2 ^ (s / 25) * Nat.choose (65 * s) (s + 1) < Nat.choose (67 * s) (s + 1) := by
      have h3 : 65 ^ (s + 1) * (2 ^ (s / 25) * Nat.choose (65 * s) (s + 1)) <
          65 ^ (s + 1) * Nat.choose (67 * s) (s + 1) := by
        calc 65 ^ (s + 1) * (2 ^ (s / 25) * Nat.choose (65 * s) (s + 1))
            = 2 ^ (s / 25) * 65 ^ (s + 1) * Nat.choose (65 * s) (s + 1) := by ring
          _ < 67 ^ (s + 1) * Nat.choose (65 * s) (s + 1) := h1
          _ ≤ 65 ^ (s + 1) * Nat.choose (67 * s) (s + 1) := hratio
      exact Nat.lt_of_mul_lt_mul_left h3
    calc 2 ^ (s / 25) * (m - s + 1) * Nat.choose (65 * s) (s + 1)
        = (m - s + 1) * (2 ^ (s / 25) * Nat.choose (65 * s) (s + 1)) := by ring
      _ ≤ (K - 1) * (2 ^ (s / 25) * Nat.choose (65 * s) (s + 1)) :=
          Nat.mul_le_mul_right _ hm_le_K
      _ < (K - 1) * Nat.choose (67 * s) (s + 1) :=
          Nat.mul_lt_mul_of_pos_left h2 (by omega)
      _ ≤ (K - 1) * Nat.choose ((r * t * (m - s + 1) - 1) / (K - 1) + s) (s + 1) :=
          Nat.mul_le_mul_left _ hchoose_mono
  have hres := isListRecoverable_frsCode
    (yzPrimitive_ne_zero n) (orderOf_yzPrimitive n)
    hK2 (yzDim_le_folding_mul n) (yzFolding_mul_le_card_sub_one n)
    (by omega) (by omega) (by omega) ht_pos
    (by simpa [card_yzField] using hD_le) hcount
  simpa [yzCode, card_yzField] using hres

/-- **Fact `fact:code-exists--item:hw`** (`Preliminaries.tex:45-50`) for `yzCode n`:
for all `l < n`, `Pr_{c ~ Unif(yzCode n)}[hw(c) = n - l] ≤ (n / |Σ₀|) ^ l` where
`|Σ₀| = (2 ^ yzFieldDeg n) ^ yzFolding n` is the per-block alphabet size. -/
theorem yzCode_blockHammingWeight_le {n l : ℕ} (hl : l < n) :
    (((yzCode n).filter fun c => blockHammingWeight c = n - l).card : ℝ) /
        ((yzCode n).card : ℝ) ≤
      ((n : ℝ) / (((2 ^ yzFieldDeg n : ℕ) : ℝ) ^ yzFolding n)) ^ l := by
  have h := card_blockHammingWeight_frsCode_le
    (injective_yzPrimitive_pow n) (yzDim_le_folding_mul n) hl
  simpa [yzCode, card_yzField] using h

end Papers.arxiv_2510_03645
