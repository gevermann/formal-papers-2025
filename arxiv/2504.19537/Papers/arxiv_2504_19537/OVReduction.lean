module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.WitnessTable
public import CslibFrontier.Computability.Complexity.FineGrained
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal Vectors Reduction Gadget Construction (Lemma 9, Section 4.2)

This module constructs the explicit 3-letter alphabet partial DFA gadget of the Orthogonal Vectors
reduction (`Cslib.Complexity.OV` to Universally Wheeler language testing) used in Lemma 9
(`lemma: reduction`, `main.tex:577-598`), directly under standard Lean axioms:

* **Alphabet `OVAlpha`** (`{#, 0, 1}`): 3-letter finite alphabet matching `main.tex:587`.
* **5-separator arithmetic-trie DFA `ovCoreDFA`** (for nonempty `A, B`):
  - Two sides `A` and `B` arranged around a cycle of length `d + 4 k + 15` with distinct `#`-run
    separators `#`, `##`, `###`, `####`, `#####`, where `d = OV.dim (A, B)` and
    `k = max (Nat.size (|A| + |B|)) 1`.
  - Side `A` checks vector compatibility (`a_i[r] = true → w[r] = 0`), merges into the unique
    accepting bottleneck `h_A` via the reversed arithmetic trie `revA`, and fans back out via
    the forward arithmetic trie `fwdA` and wildcard chains `tailA`.
  - Side `B` checks vector compatibility (`b_j[r] = true → w[r] = 1`), traverses wildcard chains
    `midB`, merges into the unique accepting bottleneck `h_B` via `revB`, and fans back out via
    `fwdB` and `sepB5`.
  - An acyclic `#`-free entry DAG reaches every `â_i` via suffixes `000` and `110`, and every
    `b̂_j` via suffix `010`, proving Property (2) (`â_i ⋈ b̂_j` under every alphabet ordering).
* **Canonical injective integer state coding (`OVState.toNat`, `OVState.toNat_injective`)**:
  Used by `OVMinimality.lean` (minimality, edge counts, and Lemma 9 equivalence) and
  `LowerBound.lean` (streaming binary-encoded DFA reduction and Theorem 2).

## Main definitions

* `Papers.arxiv_2504_19537.OVAlpha`
* `Papers.arxiv_2504_19537.OVState`
* `Papers.arxiv_2504_19537.ovCoreStep`
* `Papers.arxiv_2504_19537.ovCoreDFA`

## Main results

* `Papers.arxiv_2504_19537.OVState.toNat_injective`
* `Papers.arxiv_2504_19537.evalFrom_revA_eq_hA_iff`
* `Papers.arxiv_2504_19537.evalFrom_revB_eq_hB_iff`
* `Papers.arxiv_2504_19537.ovCoreDFA_aHat_intertwinedAt_bHat`
* `Papers.arxiv_2504_19537.ovCoreDFA_aHat_intertwined_bHat`
-/

public section

namespace Papers.arxiv_2504_19537

open Cslib.Complexity

/-! ### Three-letter alphabet `{#, 0, 1}` -/

/-- The 3-letter alphabet `{#, 0, 1}` of the OV reduction (`main.tex:587`). -/
inductive OVAlpha : Type where
  | hash : OVAlpha
  | zero : OVAlpha
  | one : OVAlpha
  deriving DecidableEq, Repr

instance : Fintype OVAlpha where
  elems := {.hash, .zero, .one}
  complete := by rintro (_ | _ | _) <;> simp

/-- Convert a Boolean bit (`false ↦ 0`, `true ↦ 1`) to `OVAlpha`. -/
@[expose]
def ovBit : Bool → OVAlpha
  | false => .zero
  | true => .one

@[simp] theorem ovBit_false : ovBit false = .zero := rfl
@[simp] theorem ovBit_true : ovBit true = .one := rfl

/-- Predicate testing whether a letter is `#`. -/
@[expose]
def OVAlpha.isHash : OVAlpha → Bool
  | .hash => true
  | .zero => false
  | .one => false

@[simp] theorem OVAlpha.isHash_hash : OVAlpha.isHash .hash = true := rfl
@[simp] theorem OVAlpha.isHash_zero : OVAlpha.isHash .zero = false := rfl
@[simp] theorem OVAlpha.isHash_one : OVAlpha.isHash .one = false := rfl

/-- `k`-bit MSB-first binary encoding of `val` over `{0, 1} ⊆ OVAlpha`. -/
@[expose]
def ovBinWord : ℕ → ℕ → List OVAlpha
  | 0, _ => []
  | h + 1, val => ovBit (Nat.testBit val h) :: ovBinWord h (val % 2 ^ h)

@[simp] theorem ovBinWord_zero_len (val : ℕ) : ovBinWord 0 val = [] := rfl
@[simp] theorem ovBinWord_succ (h val : ℕ) :
    ovBinWord (h + 1) val = ovBit (Nat.testBit val h) :: ovBinWord h (val % 2 ^ h) := rfl

theorem ovBinWord_length (h val : ℕ) : (ovBinWord h val).length = h := by
  induction h generalizing val with
  | zero => rfl
  | succ h ih => simp [ovBinWord, ih]

theorem ovBinWord_noHash (h val : ℕ) :
    (ovBinWord h val).map OVAlpha.isHash = List.replicate h false := by
  induction h generalizing val with
  | zero => rfl
  | succ h ih =>
    simp only [ovBinWord, List.map_cons, List.replicate_succ, ih]
    cases Nat.testBit val h <;> rfl

private theorem testBit_eq_decide_mod (n k : ℕ) :
    Nat.testBit n k = decide (n / 2 ^ k % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases hm : n / 2 ^ k % 2 with
  | zero => rfl
  | succ m =>
    have hm0 : m = 0 := by
      have := Nat.mod_lt (n / 2 ^ k) (by decide : 0 < 2)
      omega
    subst hm0; rfl

theorem ovBinWord_injective {h val₁ val₂ : ℕ} (h₁ : val₁ < 2 ^ h) (h₂ : val₂ < 2 ^ h)
    (heq : ovBinWord h val₁ = ovBinWord h val₂) : val₁ = val₂ := by
  induction h generalizing val₁ val₂ with
  | zero =>
    simp only [pow_zero] at h₁ h₂
    omega
  | succ h ih =>
    simp only [ovBinWord, List.cons.injEq] at heq
    rcases heq with ⟨hbit, htail⟩
    have htb : Nat.testBit val₁ h = Nat.testBit val₂ h := by
      cases hb₁ : Nat.testBit val₁ h <;> cases hb₂ : Nat.testBit val₂ h <;>
        simp [ovBit, hb₁, hb₂] at hbit ⊢
    have hmod : val₁ % 2 ^ h = val₂ % 2 ^ h :=
      ih (Nat.mod_lt _ (Nat.two_pow_pos h)) (Nat.mod_lt _ (Nat.two_pow_pos h)) htail
    have hdiv₁ : val₁ / 2 ^ h < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)]
      simpa [pow_succ, mul_comm] using h₁
    have hdiv₂ : val₂ / 2 ^ h < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)]
      simpa [pow_succ, mul_comm] using h₂
    have hdiv_eq : val₁ / 2 ^ h = val₂ / 2 ^ h := by
      rw [testBit_eq_decide_mod, testBit_eq_decide_mod] at htb
      have hmod2 : val₁ / 2 ^ h % 2 = val₂ / 2 ^ h % 2 := by
        by_cases h1 : val₁ / 2 ^ h % 2 = 1 <;> by_cases h2 : val₂ / 2 ^ h % 2 = 1 <;>
          simp [h1, h2] at htb <;> omega
      rw [Nat.mod_eq_of_lt hdiv₁, Nat.mod_eq_of_lt hdiv₂] at hmod2
      exact hmod2
    have hr₁ := (Nat.div_add_mod val₁ (2 ^ h)).symm
    have hr₂ := (Nat.div_add_mod val₂ (2 ^ h)).symm
    rw [hr₁, hr₂, hdiv_eq, hmod]

/-- Index bit-width `k = max (Nat.size (n₁ + n₂)) 1` for an OV instance with `n₁, n₂` vectors. -/
@[expose]
def ovK (n₁ n₂ : ℕ) : ℕ := max (Nat.size (n₁ + n₂)) 1

theorem ovK_eq_max (n₁ n₂ : ℕ) : ovK n₁ n₂ = max (Nat.size (n₁ + n₂)) 1 := rfl

theorem ovK_pos (n₁ n₂ : ℕ) : 1 ≤ ovK n₁ n₂ := le_max_right _ _

theorem lt_two_pow_ovK_left {n₁ n₂ i : ℕ} (hi : i < n₁) : i < 2 ^ ovK n₁ n₂ := by
  have h1 : n₁ + n₂ < 2 ^ Nat.size (n₁ + n₂) := Nat.lt_size_self (n₁ + n₂)
  have h2 : 2 ^ Nat.size (n₁ + n₂) ≤ 2 ^ ovK n₁ n₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  omega

theorem lt_two_pow_ovK_right {n₁ n₂ j : ℕ} (hj : j < n₂) : j < 2 ^ ovK n₁ n₂ := by
  have h1 : n₁ + n₂ < 2 ^ Nat.size (n₁ + n₂) := Nat.lt_size_self (n₁ + n₂)
  have h2 : 2 ^ Nat.size (n₁ + n₂) ≤ 2 ^ ovK n₁ n₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  omega

/-- Stride used for the canonical injective integer state encoding. -/
@[expose]
def ovStride (d k : ℕ) : ℕ := 2 * k + d + 16

theorem ovStride_eq_add (d k : ℕ) : ovStride d k = 2 * k + d + 16 := rfl

/-! ### States of the 5-separator arithmetic-trie DFA -/

/-- State type of the OV reduction DFA for parameters `(n₁, n₂, d, k)` with `n₁, n₂, k ≥ 1`. -/
inductive OVState (n₁ n₂ d k : ℕ) : Type where
  | start : OVState n₁ n₂ d k
  | entA (len val : ℕ) (hlen : len < k) (hval : val * 2 ^ (k - len) < n₁) : OVState n₁ n₂ d k
  | entALeaf (i : Fin n₁) : OVState n₁ n₂ d k
  | entAP (i : Fin n₁) : OVState n₁ n₂ d k
  | entAQ (i : Fin n₁) : OVState n₁ n₂ d k
  | entAZ (i : Fin n₁) : OVState n₁ n₂ d k
  | entB (len val : ℕ) (hlen : len < k) (hval : val * 2 ^ (k - len) < n₂) : OVState n₁ n₂ d k
  | entBLeaf (j : Fin n₂) : OVState n₁ n₂ d k
  | entBP (j : Fin n₂) : OVState n₁ n₂ d k
  | entBZ (j : Fin n₂) : OVState n₁ n₂ d k
  | vecA (i : Fin n₁) (r : Fin (d + 1)) : OVState n₁ n₂ d k
  | revA (h val : ℕ) (hh : h ≤ k) (hval1 : val < n₁) (hval2 : val < 2 ^ h) : OVState n₁ n₂ d k
  | sepA2 : OVState n₁ n₂ d k
  | fwdA (len val : ℕ) (hlen : len < k) (hval : val * 2 ^ (k - len) < n₁) : OVState n₁ n₂ d k
  | tailA (i : Fin n₁) (t : Fin (2 * k + 12)) : OVState n₁ n₂ d k
  | vecB (j : Fin n₂) (r : Fin (d + 1)) : OVState n₁ n₂ d k
  | midB (j : Fin n₂) (t : Fin (2 * k + 5)) : OVState n₁ n₂ d k
  | revB (h val : ℕ) (hh : h ≤ k) (hval1 : val < n₂) (hval2 : val < 2 ^ h) : OVState n₁ n₂ d k
  | sepB4 (t : Fin 3) : OVState n₁ n₂ d k
  | fwdB (len val : ℕ) (hlen : len < k) (hval : val * 2 ^ (k - len) < n₂) : OVState n₁ n₂ d k
  | sepB5 (j : Fin n₂) (t : Fin 5) : OVState n₁ n₂ d k

namespace OVState

/-- Canonical injective encoding of `OVState n₁ n₂ d k` into `ℕ`. -/
@[expose]
def toNat {n₁ n₂ d k : ℕ} : OVState n₁ n₂ d k → ℕ
  | .start => 0
  | .entA len val _ _ => 1 + 22 * (val * ovStride d k + len)
  | .entALeaf i => 2 + 22 * i.1
  | .entAP i => 3 + 22 * i.1
  | .entAQ i => 4 + 22 * i.1
  | .entAZ i => 5 + 22 * i.1
  | .entB len val _ _ => 6 + 22 * (val * ovStride d k + len)
  | .entBLeaf j => 7 + 22 * j.1
  | .entBP j => 8 + 22 * j.1
  | .entBZ j => 9 + 22 * j.1
  | .vecA i r => 10 + 22 * (i.1 * ovStride d k + r.1)
  | .revA h val _ _ _ => 11 + 22 * (val * ovStride d k + h)
  | .sepA2 => 12
  | .fwdA len val _ _ => 13 + 22 * (val * ovStride d k + len)
  | .tailA i t => 14 + 22 * (i.1 * ovStride d k + t.1)
  | .vecB j r => 15 + 22 * (j.1 * ovStride d k + r.1)
  | .midB j t => 16 + 22 * (j.1 * ovStride d k + t.1)
  | .revB h val _ _ _ => 17 + 22 * (val * ovStride d k + h)
  | .sepB4 t => 18 + 22 * t.1
  | .fwdB len val _ _ => 19 + 22 * (val * ovStride d k + len)
  | .sepB5 j t => 20 + 22 * (j.1 * ovStride d k + t.1)

@[simp] theorem toNat_start {n₁ n₂ d k : ℕ} :
    (OVState.start (n₁ := n₁) (n₂ := n₂) (d := d) (k := k)).toNat = 0 := rfl
@[simp] theorem toNat_entA {n₁ n₂ d k len val : ℕ} {hlen hval} :
    (OVState.entA (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) len val hlen hval).toNat =
      1 + 22 * (val * ovStride d k + len) := rfl
@[simp] theorem toNat_entALeaf {n₁ n₂ d k : ℕ} {i : Fin n₁} :
    (OVState.entALeaf (n₂ := n₂) (d := d) (k := k) i).toNat = 2 + 22 * i.1 := rfl
@[simp] theorem toNat_entAP {n₁ n₂ d k : ℕ} {i : Fin n₁} :
    (OVState.entAP (n₂ := n₂) (d := d) (k := k) i).toNat = 3 + 22 * i.1 := rfl
@[simp] theorem toNat_entAQ {n₁ n₂ d k : ℕ} {i : Fin n₁} :
    (OVState.entAQ (n₂ := n₂) (d := d) (k := k) i).toNat = 4 + 22 * i.1 := rfl
@[simp] theorem toNat_entAZ {n₁ n₂ d k : ℕ} {i : Fin n₁} :
    (OVState.entAZ (n₂ := n₂) (d := d) (k := k) i).toNat = 5 + 22 * i.1 := rfl
@[simp] theorem toNat_entB {n₁ n₂ d k len val : ℕ} {hlen hval} :
    (OVState.entB (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) len val hlen hval).toNat =
      6 + 22 * (val * ovStride d k + len) := rfl
@[simp] theorem toNat_entBLeaf {n₁ n₂ d k : ℕ} {j : Fin n₂} :
    (OVState.entBLeaf (n₁ := n₁) (d := d) (k := k) j).toNat = 7 + 22 * j.1 := rfl
@[simp] theorem toNat_entBP {n₁ n₂ d k : ℕ} {j : Fin n₂} :
    (OVState.entBP (n₁ := n₁) (d := d) (k := k) j).toNat = 8 + 22 * j.1 := rfl
@[simp] theorem toNat_entBZ {n₁ n₂ d k : ℕ} {j : Fin n₂} :
    (OVState.entBZ (n₁ := n₁) (d := d) (k := k) j).toNat = 9 + 22 * j.1 := rfl
@[simp] theorem toNat_vecA {n₁ n₂ d k : ℕ} {i : Fin n₁} {r : Fin (d + 1)} :
    (OVState.vecA (n₂ := n₂) (k := k) i r).toNat = 10 + 22 * (i.1 * ovStride d k + r.1) := rfl
@[simp] theorem toNat_revA {n₁ n₂ d k h val : ℕ} {hh h1 h2} :
    (OVState.revA (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) h val hh h1 h2).toNat =
      11 + 22 * (val * ovStride d k + h) := rfl
@[simp] theorem toNat_sepA2 {n₁ n₂ d k : ℕ} :
    (OVState.sepA2 (n₁ := n₁) (n₂ := n₂) (d := d) (k := k)).toNat = 12 := rfl
@[simp] theorem toNat_fwdA {n₁ n₂ d k len val : ℕ} {hlen hval} :
    (OVState.fwdA (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) len val hlen hval).toNat =
      13 + 22 * (val * ovStride d k + len) := rfl
@[simp] theorem toNat_tailA {n₁ n₂ d k : ℕ} {i : Fin n₁} {t : Fin (2 * k + 12)} :
    (OVState.tailA (n₂ := n₂) (d := d) i t).toNat = 14 + 22 * (i.1 * ovStride d k + t.1) := rfl
@[simp] theorem toNat_vecB {n₁ n₂ d k : ℕ} {j : Fin n₂} {r : Fin (d + 1)} :
    (OVState.vecB (n₁ := n₁) (k := k) j r).toNat = 15 + 22 * (j.1 * ovStride d k + r.1) := rfl
@[simp] theorem toNat_midB {n₁ n₂ d k : ℕ} {j : Fin n₂} {t : Fin (2 * k + 5)} :
    (OVState.midB (n₁ := n₁) (d := d) j t).toNat = 16 + 22 * (j.1 * ovStride d k + t.1) := rfl
@[simp] theorem toNat_revB {n₁ n₂ d k h val : ℕ} {hh h1 h2} :
    (OVState.revB (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) h val hh h1 h2).toNat =
      17 + 22 * (val * ovStride d k + h) := rfl
@[simp] theorem toNat_sepB4 {n₁ n₂ d k : ℕ} {t : Fin 3} :
    (OVState.sepB4 (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) t).toNat = 18 + 22 * t.1 := rfl
@[simp] theorem toNat_fwdB {n₁ n₂ d k len val : ℕ} {hlen hval} :
    (OVState.fwdB (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) len val hlen hval).toNat =
      19 + 22 * (val * ovStride d k + len) := rfl
@[simp] theorem toNat_sepB5 {n₁ n₂ d k : ℕ} {j : Fin n₂} {t : Fin 5} :
    (OVState.sepB5 (n₁ := n₁) (d := d) (k := k) j t).toNat =
      20 + 22 * (j.1 * ovStride d k + t.1) := rfl

private theorem pair_inj {S a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < S) (hb₂ : b₂ < S)
    (h : a₁ * S + b₁ = a₂ * S + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : (a₁ * S + b₁) % S = b₁ := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb₁]
  have h2 : (a₂ * S + b₂) % S = b₂ := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb₂]
  have hb : b₁ = b₂ := by rw [← h1, ← h2, h]
  have ha : a₁ = a₂ := by
    have hS : 0 < S := by omega
    have hm : a₁ * S = a₂ * S := by omega
    exact Nat.eq_of_mul_eq_mul_right hS hm
  exact ⟨ha, hb⟩

theorem toNat_injective {n₁ n₂ d k : ℕ} : Function.Injective (toNat (n₁ := n₁) (n₂ := n₂)
    (d := d) (k := k)) := by
  intro s₁ s₂ h
  have hmod : s₁.toNat % 22 = s₂.toNat % 22 := congrArg (· % 22) h
  have hdiv : s₁.toNat / 22 = s₂.toNat / 22 := congrArg (· / 22) h
  have hmul : ∀ t x : ℕ, t < 22 → (t + 22 * x) / 22 = x := fun t x ht => by omega
  cases s₁ <;> cases s₂ <;> simp only [toNat] at h hmod hdiv
  all_goals first
    | rfl
    | (exfalso; omega)
    | (rw [hmul _ _ (by omega), hmul _ _ (by omega)] at hdiv
       first
       | (cases Fin.ext hdiv; rfl)
       | (rcases pair_inj (S := ovStride d k) (by unfold ovStride; omega)
           (by unfold ovStride; omega) hdiv with ⟨h1, h2⟩
          first
          | (subst h1; subst h2; rfl)
          | (cases Fin.ext h1; cases Fin.ext h2; rfl)))

instance {n₁ n₂ d k : ℕ} : DecidableEq (OVState n₁ n₂ d k) :=
  toNat_injective.decidableEq

theorem toNat_lt {n₁ n₂ d k : ℕ} (s : OVState n₁ n₂ d k) :
    s.toNat < 22 * ((max n₁ n₂ + 1) * ovStride d k + 4) := by
  have hS : 16 ≤ ovStride d k := by unfold ovStride; omega
  have hval_lt : ∀ {v m len : ℕ}, v * 2 ^ (k - len) < m → v < m := by
    intro v m len hv
    have hp : 1 ≤ 2 ^ (k - len) := Nat.one_le_two_pow
    nlinarith
  cases s with
  | start => simp [toNat]
  | entA len val hlen hval =>
    have hv := hval_lt hval
    have : val * ovStride d k + len < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [le_max_left n₁ n₂]
    simp [toNat]; omega
  | entALeaf i | entAP i | entAQ i | entAZ i =>
    have : i.1 < (max n₁ n₂ + 1) * ovStride d k := by nlinarith [i.2, le_max_left n₁ n₂]
    simp [toNat]; omega
  | entB len val hlen hval =>
    have hv := hval_lt hval
    have : val * ovStride d k + len < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [le_max_right n₁ n₂]
    simp [toNat]; omega
  | entBLeaf j | entBP j | entBZ j =>
    have : j.1 < (max n₁ n₂ + 1) * ovStride d k := by nlinarith [j.2, le_max_right n₁ n₂]
    simp [toNat]; omega
  | vecA i r =>
    have : i.1 * ovStride d k + r.1 < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [i.2, r.2, le_max_left n₁ n₂]
    simp [toNat]; omega
  | revA h val hh hval1 _ =>
    have : val * ovStride d k + h < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [le_max_left n₁ n₂]
    simp [toNat]; omega
  | sepA2 => simp [toNat]; omega
  | fwdA len val hlen hval =>
    have hv := hval_lt hval
    have : val * ovStride d k + len < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [le_max_left n₁ n₂]
    simp [toNat]; omega
  | tailA i t =>
    have : i.1 * ovStride d k + t.1 < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [i.2, t.2, le_max_left n₁ n₂]
    simp [toNat]; omega
  | vecB j r =>
    have : j.1 * ovStride d k + r.1 < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [j.2, r.2, le_max_right n₁ n₂]
    simp [toNat]; omega
  | midB j t =>
    have : j.1 * ovStride d k + t.1 < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [j.2, t.2, le_max_right n₁ n₂]
    simp [toNat]; omega
  | revB h val hh hval1 _ =>
    have : val * ovStride d k + h < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [le_max_right n₁ n₂]
    simp [toNat]; omega
  | sepB4 t =>
    have : t.1 < 4 := by omega
    simp [toNat]; omega
  | fwdB len val hlen hval =>
    have hv := hval_lt hval
    have : val * ovStride d k + len < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [le_max_right n₁ n₂]
    simp [toNat]; omega
  | sepB5 j t =>
    have : j.1 * ovStride d k + t.1 < (max n₁ n₂ + 1) * ovStride d k := by
      unfold ovStride at *; nlinarith [j.2, t.2, le_max_right n₁ n₂]
    simp [toNat]; omega

instance {n₁ n₂ d k : ℕ} : Finite (OVState n₁ n₂ d k) :=
  Finite.of_injective (fun s : OVState n₁ n₂ d k => (⟨s.toNat, s.toNat_lt⟩ : Fin _))
    (fun _ _ h => toNat_injective (congrArg Fin.val h))

end OVState

/-! ### Transition function and `ovCoreDFA` -/

/-- Whether step `t` of `tailA` (`0 ≤ t < 2 k + 12`) requires `#` (`###`, `####`, `#####`). -/
@[expose]
def tailAIsHash (k t : ℕ) : Bool :=
  decide (t < 3 ∨ (3 + k ≤ t ∧ t < 7 + k) ∨ 7 + 2 * k ≤ t)

theorem tailAIsHash_eq_decide (k t : ℕ) :
    tailAIsHash k t = decide (t < 3 ∨ (3 + k ≤ t ∧ t < 7 + k) ∨ 7 + 2 * k ≤ t) := rfl

/-- Whether step `t` of `midB` (`0 ≤ t < 2 k + 5`) requires `#` (`##`, `###`). -/
@[expose]
def midBIsHash (k t : ℕ) : Bool :=
  decide ((k ≤ t ∧ t < k + 2) ∨ 2 * k + 2 ≤ t)

theorem midBIsHash_eq_decide (k t : ℕ) :
    midBIsHash k t = decide ((k ≤ t ∧ t < k + 2) ∨ 2 * k + 2 ≤ t) := rfl

/-- Transition function of `ovCoreDFA` for nonempty `A, B`. -/
@[expose]
def ovCoreStep (A B : List (List Bool)) (hA : 0 < A.length) (hB : 0 < B.length)
    (s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length))
    (c : OVAlpha) :
    Option (OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)) :=
  let n₁ := A.length
  let n₂ := B.length
  let d := OV.dim (A, B)
  let k := ovK n₁ n₂
  match s with
  | .start =>
    match c with
    | .zero => some (.entA 0 0 (ovK_pos n₁ n₂) (by simpa using hA))
    | .one => some (.entB 0 0 (ovK_pos n₁ n₂) (by simpa using hB))
    | .hash => none
  | .entA len val hlen _ =>
    match c with
    | .hash => none
    | .zero =>
      let val' := 2 * val
      if hlt : len + 1 < k then
        if hv : val' * 2 ^ (k - (len + 1)) < n₁ then some (.entA (len + 1) val' hlt hv) else none
      else
        if hv : val' < n₁ then some (.entALeaf ⟨val', hv⟩) else none
    | .one =>
      let val' := 2 * val + 1
      if hlt : len + 1 < k then
        if hv : val' * 2 ^ (k - (len + 1)) < n₁ then some (.entA (len + 1) val' hlt hv) else none
      else
        if hv : val' < n₁ then some (.entALeaf ⟨val', hv⟩) else none
  | .entALeaf i =>
    match c with
    | .zero => some (.entAP i)
    | .one => some (.entAQ i)
    | .hash => none
  | .entAP i =>
    match c with
    | .zero => some (.entAZ i)
    | _ => none
  | .entAQ i =>
    match c with
    | .one => some (.entAZ i)
    | _ => none
  | .entAZ i =>
    match c with
    | .zero => some (.vecA i ⟨0, Nat.zero_lt_succ d⟩)
    | _ => none
  | .entB len val hlen _ =>
    match c with
    | .hash => none
    | .zero =>
      let val' := 2 * val
      if hlt : len + 1 < k then
        if hv : val' * 2 ^ (k - (len + 1)) < n₂ then some (.entB (len + 1) val' hlt hv) else none
      else
        if hv : val' < n₂ then some (.entBLeaf ⟨val', hv⟩) else none
    | .one =>
      let val' := 2 * val + 1
      if hlt : len + 1 < k then
        if hv : val' * 2 ^ (k - (len + 1)) < n₂ then some (.entB (len + 1) val' hlt hv) else none
      else
        if hv : val' < n₂ then some (.entBLeaf ⟨val', hv⟩) else none
  | .entBLeaf j =>
    match c with
    | .zero => some (.entBP j)
    | _ => none
  | .entBP j =>
    match c with
    | .one => some (.entBZ j)
    | _ => none
  | .entBZ j =>
    match c with
    | .zero => some (.vecB j ⟨0, Nat.zero_lt_succ d⟩)
    | _ => none
  | .vecA i r =>
    if hr : r.1 < d then
      match c with
      | .zero => some (.vecA i ⟨r.1 + 1, by omega⟩)
      | .one =>
        if (A[i.1]'i.2).getD r.1 false = false then some (.vecA i ⟨r.1 + 1, by omega⟩) else none
      | .hash => none
    else
      match c with
      | .hash => some (.revA k i.1 le_rfl i.2 (lt_two_pow_ovK_left i.2))
      | _ => none
  | .revA h val hh hval1 _ =>
    match h, hh with
    | 0, _ =>
      match c with
      | .hash => some .sepA2
      | _ => none
    | h' + 1, hh' =>
      if c = ovBit (Nat.testBit val h') then
        some (.revA h' (val % 2 ^ h') (by omega)
          (lt_of_le_of_lt (Nat.mod_le val _) hval1) (Nat.mod_lt _ (Nat.two_pow_pos h')))
      else none
  | .sepA2 =>
    match c with
    | .hash => some (.fwdA 0 0 (ovK_pos n₁ n₂) (by simpa using hA))
    | _ => none
  | .fwdA len val hlen _ =>
    match c with
    | .hash => none
    | .zero =>
      let val' := 2 * val
      if hlt : len + 1 < k then
        if hv : val' * 2 ^ (k - (len + 1)) < n₁ then some (.fwdA (len + 1) val' hlt hv) else none
      else
        if hv : val' < n₁ then some (.tailA ⟨val', hv⟩ ⟨0, by omega⟩) else none
    | .one =>
      let val' := 2 * val + 1
      if hlt : len + 1 < k then
        if hv : val' * 2 ^ (k - (len + 1)) < n₁ then some (.fwdA (len + 1) val' hlt hv) else none
      else
        if hv : val' < n₁ then some (.tailA ⟨val', hv⟩ ⟨0, by omega⟩) else none
  | .tailA i t =>
    if tailAIsHash k t.1 then
      match c with
      | .hash =>
        if ht : t.1 + 1 < 2 * k + 12 then some (.tailA i ⟨t.1 + 1, ht⟩)
        else some (.vecA i ⟨0, Nat.zero_lt_succ d⟩)
      | .zero => none
      | .one => none
    else
      match c with
      | .zero =>
        if ht : t.1 + 1 < 2 * k + 12 then some (.tailA i ⟨t.1 + 1, ht⟩)
        else some (.vecA i ⟨0, Nat.zero_lt_succ d⟩)
      | .one =>
        if ht : t.1 + 1 < 2 * k + 12 then some (.tailA i ⟨t.1 + 1, ht⟩)
        else some (.vecA i ⟨0, Nat.zero_lt_succ d⟩)
      | .hash => none
  | .vecB j r =>
    if hr : r.1 < d then
      match c with
      | .one => some (.vecB j ⟨r.1 + 1, by omega⟩)
      | .zero =>
        if (B[j.1]'j.2).getD r.1 false = false then some (.vecB j ⟨r.1 + 1, by omega⟩) else none
      | .hash => none
    else
      match c with
      | .hash => some (.midB j ⟨0, by omega⟩)
      | .zero => none
      | .one => none
  | .midB j t =>
    if midBIsHash k t.1 then
      match c with
      | .hash =>
        if ht : t.1 + 1 < 2 * k + 5 then some (.midB j ⟨t.1 + 1, ht⟩)
        else some (.revB k j.1 le_rfl j.2 (lt_two_pow_ovK_right j.2))
      | .zero => none
      | .one => none
    else
      match c with
      | .zero =>
        if ht : t.1 + 1 < 2 * k + 5 then some (.midB j ⟨t.1 + 1, ht⟩)
        else some (.revB k j.1 le_rfl j.2 (lt_two_pow_ovK_right j.2))
      | .one =>
        if ht : t.1 + 1 < 2 * k + 5 then some (.midB j ⟨t.1 + 1, ht⟩)
        else some (.revB k j.1 le_rfl j.2 (lt_two_pow_ovK_right j.2))
      | .hash => none
  | .revB h val hh hval1 _ =>
    match h, hh with
    | 0, _ =>
      match c with
      | .hash => some (.sepB4 ⟨0, by omega⟩)
      | _ => none
    | h' + 1, hh' =>
      if c = ovBit (Nat.testBit val h') then
        some (.revB h' (val % 2 ^ h') (by omega)
          (lt_of_le_of_lt (Nat.mod_le val _) hval1) (Nat.mod_lt _ (Nat.two_pow_pos h')))
      else none
  | .sepB4 t =>
    match c with
    | .hash =>
      if ht : t.1 + 1 < 3 then some (.sepB4 ⟨t.1 + 1, ht⟩)
      else some (.fwdB 0 0 (ovK_pos n₁ n₂) (by simpa using hB))
    | _ => none
  | .fwdB len val hlen _ =>
    match c with
    | .hash => none
    | .zero =>
      let val' := 2 * val
      if hlt : len + 1 < k then
        if hv : val' * 2 ^ (k - (len + 1)) < n₂ then some (.fwdB (len + 1) val' hlt hv) else none
      else
        if hv : val' < n₂ then some (.sepB5 ⟨val', hv⟩ ⟨0, by omega⟩) else none
    | .one =>
      let val' := 2 * val + 1
      if hlt : len + 1 < k then
        if hv : val' * 2 ^ (k - (len + 1)) < n₂ then some (.fwdB (len + 1) val' hlt hv) else none
      else
        if hv : val' < n₂ then some (.sepB5 ⟨val', hv⟩ ⟨0, by omega⟩) else none
  | .sepB5 j t =>
    match c with
    | .hash =>
      if ht : t.1 + 1 < 5 then some (.sepB5 j ⟨t.1 + 1, ht⟩)
      else some (.vecB j ⟨0, Nat.zero_lt_succ d⟩)
    | _ => none

/-- Accepting states `{h_A, h_B}` of `ovCoreDFA`. -/
@[expose]
def ovCoreAccept {n₁ n₂ d k : ℕ} (s : OVState n₁ n₂ d k) : Prop :=
  match s with
  | .revA 0 0 _ _ _ => True
  | .revB 0 0 _ _ _ => True
  | _ => False

theorem ovCoreAccept_iff {n₁ n₂ d k : ℕ} (s : OVState n₁ n₂ d k) :
    ovCoreAccept s ↔
      (∃ hh h1 h2, s = .revA 0 0 hh h1 h2) ∨ (∃ hh h1 h2, s = .revB 0 0 hh h1 h2) := by
  cases s with
  | revA h val hh h1 h2 =>
    cases h <;> cases val <;> simp [ovCoreAccept, h1]
  | revB h val hh h1 h2 =>
    cases h <;> cases val <;> simp [ovCoreAccept, h1]
  | _ => simp [ovCoreAccept]

/-- The 5-separator arithmetic-trie partial DFA for nonempty OV lists `A, B`. -/
@[expose, simps]
def ovCoreDFA (A B : List (List Bool)) (hA : 0 < A.length) (hB : 0 < B.length) :
    PDFA OVAlpha (OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)) where
  start := some .start
  step := ovCoreStep A B hA hB
  accept := {s | ovCoreAccept s}

/-- Distinguished Side-A cycle anchor `â_i` (`main.tex:589`). -/
@[expose]
def ovAHat {A B : List (List Bool)} (i : Fin A.length) :
    OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length) :=
  .vecA i ⟨0, Nat.zero_lt_succ _⟩

theorem ovAHat_eq_vecA {A B : List (List Bool)} (i : Fin A.length) :
    ovAHat (B := B) i = .vecA i ⟨0, Nat.zero_lt_succ _⟩ := rfl

/-- Distinguished Side-B cycle anchor `b̂_j` (`main.tex:589`). -/
@[expose]
def ovBHat {A B : List (List Bool)} (j : Fin B.length) :
    OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length) :=
  .vecB j ⟨0, Nat.zero_lt_succ _⟩

theorem ovBHat_eq_vecB {A B : List (List Bool)} (j : Fin B.length) :
    ovBHat (A := A) j = .vecB j ⟨0, Nat.zero_lt_succ _⟩ := rfl

/-- Accepting bottleneck `h_A`. -/
@[expose]
def ovHA {A B : List (List Bool)} (hA : 0 < A.length) :
    OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length) :=
  .revA 0 0 (Nat.zero_le _) hA (by simp)

theorem ovHA_eq_revA {A B : List (List Bool)} (hA : 0 < A.length) :
    ovHA (B := B) hA = .revA 0 0 (Nat.zero_le _) hA (by simp) := rfl

/-- Accepting bottleneck `h_B`. -/
@[expose]
def ovHB {A B : List (List Bool)} (hB : 0 < B.length) :
    OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length) :=
  .revB 0 0 (Nat.zero_le _) hB (by simp)

theorem ovHB_eq_revB {A B : List (List Bool)} (hB : 0 < B.length) :
    ovHB (A := A) hB = .revB 0 0 (Nat.zero_le _) hB (by simp) := rfl

theorem mem_ovCoreDFA_accept_iff {A B : List (List Bool)} {hA : 0 < A.length} {hB : 0 < B.length}
    {q : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)} :
    q ∈ (ovCoreDFA A B hA hB).accept ↔ q = ovHA hA ∨ q = ovHB hB := by
  simp only [ovCoreDFA_accept, Set.mem_ofPred_eq, ovCoreAccept_iff, ovHA_eq_revA, ovHB_eq_revB]
  constructor
  · rintro (⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨_, _, _, rfl⟩
    · exact Or.inr ⟨_, _, _, rfl⟩

section StepEquations

variable (A B : List (List Bool)) (hA : 0 < A.length) (hB : 0 < B.length)

@[simp] theorem ovCoreStep_start (c : OVAlpha) :
    ovCoreStep A B hA hB .start c = match c with
      | .zero => some (.entA 0 0 (ovK_pos A.length B.length) (by simpa using hA))
      | .one => some (.entB 0 0 (ovK_pos A.length B.length) (by simpa using hB))
      | .hash => none := rfl

@[simp] theorem ovCoreStep_entA {len val hlen hval} (c : OVAlpha) :
    ovCoreStep A B hA hB (.entA len val hlen hval) c = match c with
      | .hash => none
      | .zero =>
        if hlt : len + 1 < ovK A.length B.length then
          if hv : (2 * val) * 2 ^ (ovK A.length B.length - (len + 1)) < A.length then
            some (.entA (len + 1) (2 * val) hlt hv)
          else none
        else if hv : 2 * val < A.length then some (.entALeaf ⟨2 * val, hv⟩) else none
      | .one =>
        if hlt : len + 1 < ovK A.length B.length then
          if hv : (2 * val + 1) * 2 ^ (ovK A.length B.length - (len + 1)) < A.length then
            some (.entA (len + 1) (2 * val + 1) hlt hv)
          else none
        else if hv : 2 * val + 1 < A.length then some (.entALeaf ⟨2 * val + 1, hv⟩) else none := rfl

@[simp] theorem ovCoreStep_entALeaf (i : Fin A.length) (c : OVAlpha) :
    ovCoreStep A B hA hB (.entALeaf i) c = match c with
      | .zero => some (.entAP i) | .one => some (.entAQ i) | .hash => none := rfl

@[simp] theorem ovCoreStep_entAP (i : Fin A.length) (c : OVAlpha) :
    ovCoreStep A B hA hB (.entAP i) c = match c with
      | .zero => some (.entAZ i) | _ => none := rfl

@[simp] theorem ovCoreStep_entAQ (i : Fin A.length) (c : OVAlpha) :
    ovCoreStep A B hA hB (.entAQ i) c = match c with
      | .one => some (.entAZ i) | _ => none := rfl

@[simp] theorem ovCoreStep_entAZ (i : Fin A.length) (c : OVAlpha) :
    ovCoreStep A B hA hB (.entAZ i) c = match c with
      | .zero => some (.vecA i ⟨0, Nat.zero_lt_succ _⟩) | _ => none := rfl

@[simp] theorem ovCoreStep_entB {len val hlen hval} (c : OVAlpha) :
    ovCoreStep A B hA hB (.entB len val hlen hval) c = match c with
      | .hash => none
      | .zero =>
        if hlt : len + 1 < ovK A.length B.length then
          if hv : (2 * val) * 2 ^ (ovK A.length B.length - (len + 1)) < B.length then
            some (.entB (len + 1) (2 * val) hlt hv)
          else none
        else if hv : 2 * val < B.length then some (.entBLeaf ⟨2 * val, hv⟩) else none
      | .one =>
        if hlt : len + 1 < ovK A.length B.length then
          if hv : (2 * val + 1) * 2 ^ (ovK A.length B.length - (len + 1)) < B.length then
            some (.entB (len + 1) (2 * val + 1) hlt hv)
          else none
        else if hv : 2 * val + 1 < B.length then some (.entBLeaf ⟨2 * val + 1, hv⟩) else none := rfl

@[simp] theorem ovCoreStep_entBLeaf (j : Fin B.length) (c : OVAlpha) :
    ovCoreStep A B hA hB (.entBLeaf j) c = match c with
      | .zero => some (.entBP j) | _ => none := rfl

@[simp] theorem ovCoreStep_entBP (j : Fin B.length) (c : OVAlpha) :
    ovCoreStep A B hA hB (.entBP j) c = match c with
      | .one => some (.entBZ j) | _ => none := rfl

@[simp] theorem ovCoreStep_entBZ (j : Fin B.length) (c : OVAlpha) :
    ovCoreStep A B hA hB (.entBZ j) c = match c with
      | .zero => some (.vecB j ⟨0, Nat.zero_lt_succ _⟩) | _ => none := rfl

@[simp] theorem ovCoreStep_vecA (i : Fin A.length) (r : Fin (OV.dim (A, B) + 1)) (c : OVAlpha) :
    ovCoreStep A B hA hB (.vecA i r) c =
      if hr : r.1 < OV.dim (A, B) then
        match c with
        | .zero => some (.vecA i ⟨r.1 + 1, by omega⟩)
        | .one =>
          if (A[i.1]'i.2).getD r.1 false = false then some (.vecA i ⟨r.1 + 1, by omega⟩) else none
        | .hash => none
      else match c with
        | .hash => some (.revA (ovK A.length B.length) i.1 le_rfl i.2 (lt_two_pow_ovK_left i.2))
        | _ => none := rfl

@[simp] theorem ovCoreStep_revA_zero {val hh h1 h2} (c : OVAlpha) :
    ovCoreStep A B hA hB (.revA 0 val hh h1 h2) c = match c with
      | .hash => some .sepA2 | _ => none := rfl

@[simp] theorem ovCoreStep_revA_succ {h' val hh h1 h2} (c : OVAlpha) :
    ovCoreStep A B hA hB (.revA (h' + 1) val hh h1 h2) c =
      if c = ovBit (Nat.testBit val h') then
        some (.revA h' (val % 2 ^ h') (by omega)
          (lt_of_le_of_lt (Nat.mod_le val _) h1) (Nat.mod_lt _ (Nat.two_pow_pos h')))
      else none := rfl

@[simp] theorem ovCoreStep_sepA2 (c : OVAlpha) :
    ovCoreStep A B hA hB .sepA2 c = match c with
      | .hash => some (.fwdA 0 0 (ovK_pos A.length B.length) (by simpa using hA))
      | _ => none := rfl

@[simp] theorem ovCoreStep_fwdA {len val hlen hval} (c : OVAlpha) :
    ovCoreStep A B hA hB (.fwdA len val hlen hval) c = match c with
      | .hash => none
      | .zero =>
        if hlt : len + 1 < ovK A.length B.length then
          if hv : (2 * val) * 2 ^ (ovK A.length B.length - (len + 1)) < A.length then
            some (.fwdA (len + 1) (2 * val) hlt hv)
          else none
        else if hv : 2 * val < A.length then some (.tailA ⟨2 * val, hv⟩ ⟨0, by omega⟩) else none
      | .one =>
        if hlt : len + 1 < ovK A.length B.length then
          if hv : (2 * val + 1) * 2 ^ (ovK A.length B.length - (len + 1)) < A.length then
            some (.fwdA (len + 1) (2 * val + 1) hlt hv)
          else none
        else if hv : 2 * val + 1 < A.length then some (.tailA ⟨2 * val + 1, hv⟩ ⟨0, by omega⟩)
          else none := rfl

@[simp] theorem ovCoreStep_tailA (i : Fin A.length) (t : Fin (2 * ovK A.length B.length + 12))
    (c : OVAlpha) :
    ovCoreStep A B hA hB (.tailA i t) c =
      if tailAIsHash (ovK A.length B.length) t.1 then
        match c with
        | .hash =>
          if ht : t.1 + 1 < 2 * ovK A.length B.length + 12 then some (.tailA i ⟨t.1 + 1, ht⟩)
          else some (.vecA i ⟨0, Nat.zero_lt_succ _⟩)
        | .zero => none | .one => none
      else match c with
        | .zero =>
          if ht : t.1 + 1 < 2 * ovK A.length B.length + 12 then some (.tailA i ⟨t.1 + 1, ht⟩)
          else some (.vecA i ⟨0, Nat.zero_lt_succ _⟩)
        | .one =>
          if ht : t.1 + 1 < 2 * ovK A.length B.length + 12 then some (.tailA i ⟨t.1 + 1, ht⟩)
          else some (.vecA i ⟨0, Nat.zero_lt_succ _⟩)
        | .hash => none := rfl

@[simp] theorem ovCoreStep_vecB (j : Fin B.length) (r : Fin (OV.dim (A, B) + 1)) (c : OVAlpha) :
    ovCoreStep A B hA hB (.vecB j r) c =
      if hr : r.1 < OV.dim (A, B) then
        match c with
        | .one => some (.vecB j ⟨r.1 + 1, by omega⟩)
        | .zero =>
          if (B[j.1]'j.2).getD r.1 false = false then some (.vecB j ⟨r.1 + 1, by omega⟩) else none
        | .hash => none
      else match c with
        | .hash => some (.midB j ⟨0, by omega⟩) | .zero => none | .one => none := rfl

@[simp] theorem ovCoreStep_midB (j : Fin B.length) (t : Fin (2 * ovK A.length B.length + 5))
    (c : OVAlpha) :
    ovCoreStep A B hA hB (.midB j t) c =
      if midBIsHash (ovK A.length B.length) t.1 then
        match c with
        | .hash =>
          if ht : t.1 + 1 < 2 * ovK A.length B.length + 5 then some (.midB j ⟨t.1 + 1, ht⟩)
          else some (.revB (ovK A.length B.length) j.1 le_rfl j.2 (lt_two_pow_ovK_right j.2))
        | .zero => none | .one => none
      else match c with
        | .zero =>
          if ht : t.1 + 1 < 2 * ovK A.length B.length + 5 then some (.midB j ⟨t.1 + 1, ht⟩)
          else some (.revB (ovK A.length B.length) j.1 le_rfl j.2 (lt_two_pow_ovK_right j.2))
        | .one =>
          if ht : t.1 + 1 < 2 * ovK A.length B.length + 5 then some (.midB j ⟨t.1 + 1, ht⟩)
          else some (.revB (ovK A.length B.length) j.1 le_rfl j.2 (lt_two_pow_ovK_right j.2))
        | .hash => none := rfl

@[simp] theorem ovCoreStep_revB_zero {val hh h1 h2} (c : OVAlpha) :
    ovCoreStep A B hA hB (.revB 0 val hh h1 h2) c = match c with
      | .hash => some (.sepB4 ⟨0, by omega⟩) | _ => none := rfl

@[simp] theorem ovCoreStep_revB_succ {h' val hh h1 h2} (c : OVAlpha) :
    ovCoreStep A B hA hB (.revB (h' + 1) val hh h1 h2) c =
      if c = ovBit (Nat.testBit val h') then
        some (.revB h' (val % 2 ^ h') (by omega)
          (lt_of_le_of_lt (Nat.mod_le val _) h1) (Nat.mod_lt _ (Nat.two_pow_pos h')))
      else none := rfl

@[simp] theorem ovCoreStep_sepB4 (t : Fin 3) (c : OVAlpha) :
    ovCoreStep A B hA hB (.sepB4 t) c = match c with
      | .hash =>
        if ht : t.1 + 1 < 3 then some (.sepB4 ⟨t.1 + 1, ht⟩)
        else some (.fwdB 0 0 (ovK_pos A.length B.length) (by simpa using hB))
      | _ => none := rfl

@[simp] theorem ovCoreStep_fwdB {len val hlen hval} (c : OVAlpha) :
    ovCoreStep A B hA hB (.fwdB len val hlen hval) c = match c with
      | .hash => none
      | .zero =>
        if hlt : len + 1 < ovK A.length B.length then
          if hv : (2 * val) * 2 ^ (ovK A.length B.length - (len + 1)) < B.length then
            some (.fwdB (len + 1) (2 * val) hlt hv)
          else none
        else if hv : 2 * val < B.length then some (.sepB5 ⟨2 * val, hv⟩ ⟨0, by omega⟩) else none
      | .one =>
        if hlt : len + 1 < ovK A.length B.length then
          if hv : (2 * val + 1) * 2 ^ (ovK A.length B.length - (len + 1)) < B.length then
            some (.fwdB (len + 1) (2 * val + 1) hlt hv)
          else none
        else if hv : 2 * val + 1 < B.length then some (.sepB5 ⟨2 * val + 1, hv⟩ ⟨0, by omega⟩)
          else none := rfl

@[simp] theorem ovCoreStep_sepB5 (j : Fin B.length) (t : Fin 5) (c : OVAlpha) :
    ovCoreStep A B hA hB (.sepB5 j t) c = match c with
      | .hash =>
        if ht : t.1 + 1 < 5 then some (.sepB5 j ⟨t.1 + 1, ht⟩)
        else some (.vecB j ⟨0, Nat.zero_lt_succ _⟩)
      | _ => none := rfl

end StepEquations

/-! ### Path evaluation lemmas for tries, chains, and vector gadgets -/

section CoreLemmas

variable (A B : List (List Bool)) (hA : 0 < A.length) (hB : 0 < B.length)

theorem evalFrom_revA (h val : ℕ) (hh : h ≤ ovK A.length B.length)
    (hval1 : val < A.length) (hval2 : val < 2 ^ h) :
    (ovCoreDFA A B hA hB).evalFrom (.revA h val hh hval1 hval2) (ovBinWord h val) =
      some (ovHA hA) := by
  induction h generalizing val with
  | zero =>
    have hv0 : val = 0 := by simp at hval2; omega
    subst hv0
    rfl
  | succ h ih =>
    simp only [ovBinWord, PDFA.evalFrom_cons]
    have hst : (ovCoreDFA A B hA hB).step (.revA (h + 1) val hh hval1 hval2)
        (ovBit (Nat.testBit val h)) =
        some (.revA h (val % 2 ^ h) (by omega)
          (lt_of_le_of_lt (Nat.mod_le val _) hval1) (Nat.mod_lt _ (Nat.two_pow_pos h))) := by
      simp [ovCoreDFA, ovCoreStep]
    rw [hst]
    exact ih (val % 2 ^ h) (by omega) (lt_of_le_of_lt (Nat.mod_le val _) hval1)
      (Nat.mod_lt _ (Nat.two_pow_pos h))

theorem evalFrom_revB (h val : ℕ) (hh : h ≤ ovK A.length B.length)
    (hval1 : val < B.length) (hval2 : val < 2 ^ h) :
    (ovCoreDFA A B hA hB).evalFrom (.revB h val hh hval1 hval2) (ovBinWord h val) =
      some (ovHB hB) := by
  induction h generalizing val with
  | zero =>
    have hv0 : val = 0 := by simp at hval2; omega
    subst hv0
    rfl
  | succ h ih =>
    simp only [ovBinWord, PDFA.evalFrom_cons]
    have hst : (ovCoreDFA A B hA hB).step (.revB (h + 1) val hh hval1 hval2)
        (ovBit (Nat.testBit val h)) =
        some (.revB h (val % 2 ^ h) (by omega)
          (lt_of_le_of_lt (Nat.mod_le val _) hval1) (Nat.mod_lt _ (Nat.two_pow_pos h))) := by
      simp [ovCoreDFA, ovCoreStep]
    rw [hst]
    exact ih (val % 2 ^ h) (by omega) (lt_of_le_of_lt (Nat.mod_le val _) hval1)
      (Nat.mod_lt _ (Nat.two_pow_pos h))

theorem evalFrom_revA_eq_hA_iff {h val : ℕ} {hh : h ≤ ovK A.length B.length}
    {hval1 : val < A.length} {hval2 : val < 2 ^ h} {w : List OVAlpha}
    (hno : ∀ c ∈ w, c ≠ .hash) :
    (ovCoreDFA A B hA hB).evalFrom (.revA h val hh hval1 hval2) w = some (ovHA hA) ↔
      w = ovBinWord h val := by
  induction h generalizing val w with
  | zero =>
    have hv0 : val = 0 := by simp at hval2; omega
    subst hv0
    cases w with
    | nil => simp [ovBinWord, ovHA]
    | cons c ws =>
      have hc : c ≠ .hash := hno c (List.mem_cons_self ..)
      have hnone : (ovCoreDFA A B hA hB).step (.revA 0 0 hh hval1 hval2) c = none := by
        cases c <;> simp [ovCoreDFA, ovCoreStep] at hc ⊢
      rw [PDFA.evalFrom_cons, hnone]
      simp [ovBinWord]
  | succ h ih =>
    cases w with
    | nil =>
      simp only [PDFA.evalFrom_nil, Option.some.injEq, ovBinWord, reduceCtorEq, iff_false]
      intro hEq; cases hEq
    | cons c ws =>
      simp only [PDFA.evalFrom_cons, ovBinWord, List.cons.injEq]
      by_cases hc : c = ovBit (Nat.testBit val h)
      · subst hc
        have hst : (ovCoreDFA A B hA hB).step (.revA (h + 1) val hh hval1 hval2)
            (ovBit (Nat.testBit val h)) =
            some (.revA h (val % 2 ^ h) (by omega)
              (lt_of_le_of_lt (Nat.mod_le val _) hval1) (Nat.mod_lt _ (Nat.two_pow_pos h))) := by
          simp [ovCoreDFA, ovCoreStep]
        rw [hst, Option.bind_some, ih (fun x hx => hno x (List.mem_cons_of_mem _ hx))]
        simp
      · have hnone : (ovCoreDFA A B hA hB).step (.revA (h + 1) val hh hval1 hval2) c = none := by
          simp [ovCoreDFA, ovCoreStep, hc]
        rw [hnone]
        simp [hc]

theorem evalFrom_revB_eq_hB_iff {h val : ℕ} {hh : h ≤ ovK A.length B.length}
    {hval1 : val < B.length} {hval2 : val < 2 ^ h} {w : List OVAlpha}
    (hno : ∀ c ∈ w, c ≠ .hash) :
    (ovCoreDFA A B hA hB).evalFrom (.revB h val hh hval1 hval2) w = some (ovHB hB) ↔
      w = ovBinWord h val := by
  induction h generalizing val w with
  | zero =>
    have hv0 : val = 0 := by simp at hval2; omega
    subst hv0
    cases w with
    | nil => simp [ovBinWord, ovHB]
    | cons c ws =>
      have hc : c ≠ .hash := hno c (List.mem_cons_self ..)
      have hnone : (ovCoreDFA A B hA hB).step (.revB 0 0 hh hval1 hval2) c = none := by
        cases c <;> simp [ovCoreDFA, ovCoreStep] at hc ⊢
      rw [PDFA.evalFrom_cons, hnone]
      simp [ovBinWord]
  | succ h ih =>
    cases w with
    | nil =>
      simp only [PDFA.evalFrom_nil, Option.some.injEq, ovBinWord, reduceCtorEq, iff_false]
      intro hEq; cases hEq
    | cons c ws =>
      simp only [PDFA.evalFrom_cons, ovBinWord, List.cons.injEq]
      by_cases hc : c = ovBit (Nat.testBit val h)
      · subst hc
        have hst : (ovCoreDFA A B hA hB).step (.revB (h + 1) val hh hval1 hval2)
            (ovBit (Nat.testBit val h)) =
            some (.revB h (val % 2 ^ h) (by omega)
              (lt_of_le_of_lt (Nat.mod_le val _) hval1) (Nat.mod_lt _ (Nat.two_pow_pos h))) := by
          simp [ovCoreDFA, ovCoreStep]
        rw [hst, Option.bind_some, ih (fun x hx => hno x (List.mem_cons_of_mem _ hx))]
        simp
      · have hnone : (ovCoreDFA A B hA hB).step (.revB (h + 1) val hh hval1 hval2) c = none := by
          simp [ovCoreDFA, ovCoreStep, hc]
        rw [hnone]
        simp [hc]

private theorem testBit_mul_add_div (i rem : ℕ) (hrem : 1 ≤ rem) :
    let q := i / 2 ^ rem
    let b := if Nat.testBit i (rem - 1) then 1 else 0
    2 * q + b = i / 2 ^ (rem - 1) := by
  dsimp only
  have hpow : 2 ^ rem = 2 * 2 ^ (rem - 1) := by
    cases rem with
    | zero => omega
    | succ r => simp [pow_succ, mul_comm]
  have hdiv : i / 2 ^ rem = (i / 2 ^ (rem - 1)) / 2 := by
    rw [hpow, mul_comm, Nat.div_div_eq_div_mul]
  have hbit : (if Nat.testBit i (rem - 1) then 1 else 0) = (i / 2 ^ (rem - 1)) % 2 := by
    rw [testBit_eq_decide_mod]
    cases hm : (i / 2 ^ (rem - 1)) % 2 with
    | zero => rfl
    | succ m =>
      have hm0 : m = 0 := by
        have := Nat.mod_lt (i / 2 ^ (rem - 1)) (by decide : 0 < 2)
        omega
      subst hm0; rfl
  rw [hdiv, hbit, Nat.div_add_mod]

private theorem evalFrom_trie_to_leaf {n : ℕ} (idx : Fin n)
    (node : ∀ (len val : ℕ), len < ovK A.length B.length →
      val * 2 ^ (ovK A.length B.length - len) < n →
      OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length))
    (leaf : Fin n → OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length))
    (hstep : ∀ (len val : ℕ) (hlen : len < ovK A.length B.length)
      (hval : val * 2 ^ (ovK A.length B.length - len) < n) (b : Bool),
      (ovCoreDFA A B hA hB).step (node len val hlen hval) (ovBit b) =
        let nv := if b then 2 * val + 1 else 2 * val
        if h1 : len + 1 < ovK A.length B.length then
          if h2 : nv * 2 ^ (ovK A.length B.length - (len + 1)) < n then
            some (node (len + 1) nv h1 h2) else none
        else
          if h2 : nv < n then some (leaf ⟨nv, h2⟩) else none) :
    ∀ (rem : ℕ) (hrem : rem ≤ ovK A.length B.length) (hpos : 1 ≤ rem),
      let len := ovK A.length B.length - rem
      let val := idx.1 / 2 ^ rem
      (ovCoreDFA A B hA hB).evalFrom
        (node len val (by omega)
          (lt_of_le_of_lt (by
            have hsub : ovK A.length B.length - len = rem := by omega
            rw [hsub]; exact Nat.div_mul_le_self idx.1 _) idx.2))
        (ovBinWord rem (idx.1 % 2 ^ rem)) = some (leaf idx) := by
  have hnode_congr : ∀ {l₁ l₂ v₁ v₂ : ℕ} {h1 h2 h1' h2'},
      l₁ = l₂ → v₁ = v₂ → node l₁ v₁ h1 h2 = node l₂ v₂ h1' h2' := by
    rintro l _ v _ _ _ _ _ rfl rfl; rfl
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ r ih =>
    intro hrem _
    dsimp only
    have hbit_eq : Nat.testBit (idx.1 % 2 ^ (r + 1)) r = Nat.testBit idx.1 r := by
      rw [Nat.testBit_mod_two_pow]; simp
    have hmod_eq : (idx.1 % 2 ^ (r + 1)) % 2 ^ r = idx.1 % 2 ^ r :=
      Nat.mod_mod_of_dvd idx.1 (Nat.pow_dvd_pow 2 (Nat.le_succ r))
    have hval_step := testBit_mul_add_div idx.1 (r + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hval_step
    have hstep_val : (if Nat.testBit idx.1 r then 2 * (idx.1 / 2 ^ (r + 1)) + 1
        else 2 * (idx.1 / 2 ^ (r + 1))) = idx.1 / 2 ^ r := by
      split_ifs at hval_step ⊢ <;> omega
    simp only [ovBinWord_succ, hbit_eq, hmod_eq, PDFA.evalFrom_cons]
    cases r with
    | zero =>
      simp only [pow_zero, Nat.div_one] at hstep_val
      have hnot : ¬ (ovK A.length B.length - 1 + 1 < ovK A.length B.length) := by omega
      have hlti : (if Nat.testBit idx.1 0 then 2 * (idx.1 / 2 ^ 1) + 1
          else 2 * (idx.1 / 2 ^ 1)) < n := by
        rw [hstep_val]; exact idx.2
      rw [hstep]
      simp only [hnot, hlti, ↓reduceDIte, Option.bind_some, ovBinWord_zero_len, PDFA.evalFrom_nil]
      exact congrArg (fun x => some (leaf x)) (Fin.ext hstep_val)
    | succ r' =>
      have hlt' : ovK A.length B.length - (r' + 2) + 1 < ovK A.length B.length := by omega
      have hsub1 : ovK A.length B.length - (r' + 2) + 1 = ovK A.length B.length - (r' + 1) := by
        omega
      have hv1 : idx.1 / 2 ^ (r' + 1) *
          2 ^ (ovK A.length B.length - (ovK A.length B.length - (r' + 1))) < n :=
        lt_of_le_of_lt (by
          have : ovK A.length B.length - (ovK A.length B.length - (r' + 1)) = r' + 1 := by omega
          rw [this]; exact Nat.div_mul_le_self idx.1 _) idx.2
      have hok : (if Nat.testBit idx.1 (r' + 1) then 2 * (idx.1 / 2 ^ (r' + 2)) + 1
          else 2 * (idx.1 / 2 ^ (r' + 2))) *
          2 ^ (ovK A.length B.length - (ovK A.length B.length - (r' + 2) + 1)) < n := by
        rw [hstep_val, hsub1]; exact hv1
      rw [hstep]
      simp only [hlt', hok, ↓reduceDIte, Option.bind_some]
      rw [hnode_congr hsub1 hstep_val]
      exact ih (by omega) (by omega)

theorem evalFrom_entA_to_leaf (i : Fin A.length) :
    ∀ (rem : ℕ) (hrem : rem ≤ ovK A.length B.length) (hpos : 1 ≤ rem),
      let len := ovK A.length B.length - rem
      let val := i.1 / 2 ^ rem
      (ovCoreDFA A B hA hB).evalFrom
        (.entA len val (by omega)
          (lt_of_le_of_lt (by
            have hsub : ovK A.length B.length - len = rem := by omega
            rw [hsub]; exact Nat.div_mul_le_self i.1 _) i.2))
        (ovBinWord rem (i.1 % 2 ^ rem)) = some (.entALeaf i) :=
  evalFrom_trie_to_leaf A B hA hB i (fun len val h1 h2 => .entA len val h1 h2) .entALeaf
    (fun _ _ _ _ b => by cases b <;> rfl)

theorem evalFrom_entB_to_leaf (j : Fin B.length) :
    ∀ (rem : ℕ) (hrem : rem ≤ ovK A.length B.length) (hpos : 1 ≤ rem),
      let len := ovK A.length B.length - rem
      let val := j.1 / 2 ^ rem
      (ovCoreDFA A B hA hB).evalFrom
        (.entB len val (by omega)
          (lt_of_le_of_lt (by
            have hsub : ovK A.length B.length - len = rem := by omega
            rw [hsub]; exact Nat.div_mul_le_self j.1 _) j.2))
        (ovBinWord rem (j.1 % 2 ^ rem)) = some (.entBLeaf j) :=
  evalFrom_trie_to_leaf A B hA hB j (fun len val h1 h2 => .entB len val h1 h2) .entBLeaf
    (fun _ _ _ _ b => by cases b <;> rfl)

theorem evalFrom_fwdA_to_tail (i : Fin A.length) :
    ∀ (rem : ℕ) (hrem : rem ≤ ovK A.length B.length) (hpos : 1 ≤ rem),
      let len := ovK A.length B.length - rem
      let val := i.1 / 2 ^ rem
      (ovCoreDFA A B hA hB).evalFrom
        (.fwdA len val (by omega)
          (lt_of_le_of_lt (by
            have hsub : ovK A.length B.length - len = rem := by omega
            rw [hsub]; exact Nat.div_mul_le_self i.1 _) i.2))
        (ovBinWord rem (i.1 % 2 ^ rem)) = some (.tailA i ⟨0, by omega⟩) :=
  evalFrom_trie_to_leaf A B hA hB i (fun len val h1 h2 => .fwdA len val h1 h2)
    (fun x => .tailA x ⟨0, by omega⟩) (fun _ _ _ _ b => by cases b <;> rfl)

theorem evalFrom_fwdB_to_sepB5 (j : Fin B.length) :
    ∀ (rem : ℕ) (hrem : rem ≤ ovK A.length B.length) (hpos : 1 ≤ rem),
      let len := ovK A.length B.length - rem
      let val := j.1 / 2 ^ rem
      (ovCoreDFA A B hA hB).evalFrom
        (.fwdB len val (by omega)
          (lt_of_le_of_lt (by
            have hsub : ovK A.length B.length - len = rem := by omega
            rw [hsub]; exact Nat.div_mul_le_self j.1 _) j.2))
        (ovBinWord rem (j.1 % 2 ^ rem)) = some (.sepB5 j ⟨0, by omega⟩) :=
  evalFrom_trie_to_leaf A B hA hB j (fun len val h1 h2 => .fwdB len val h1 h2)
    (fun x => .sepB5 x ⟨0, by omega⟩) (fun _ _ _ _ b => by cases b <;> rfl)

/-- Reaching `â_i` via suffixes `000` and `110` (`main.tex:590`). -/
theorem ovCoreDFA_aHat_reaching_000_110 (i : Fin A.length) :
    (.zero :: ovBinWord (ovK A.length B.length) i.1 ++ [.zero, .zero, .zero] ∈
      (ovCoreDFA A B hA hB).reaching (ovAHat i)) ∧
    (.zero :: ovBinWord (ovK A.length B.length) i.1 ++ [.one, .one, .zero] ∈
      (ovCoreDFA A B hA hB).reaching (ovAHat i)) := by
  have hk := ovK_pos A.length B.length
  have hlt := lt_two_pow_ovK_left (n₂ := B.length) i.2
  have hdiv : i.1 / 2 ^ ovK A.length B.length = 0 := Nat.div_eq_of_lt hlt
  have hmod : i.1 % 2 ^ ovK A.length B.length = i.1 := Nat.mod_eq_of_lt hlt
  have hleaf : (ovCoreDFA A B hA hB).eval (.zero :: ovBinWord (ovK A.length B.length) i.1) =
      some (.entALeaf i) := by
    have h0 : (ovCoreDFA A B hA hB).step .start .zero =
        some (.entA 0 0 hk (by simpa using hA)) := rfl
    have hev := evalFrom_entA_to_leaf A B hA hB i (ovK A.length B.length) le_rfl hk
    simp only [Nat.sub_self, hdiv, hmod] at hev
    change ((ovCoreDFA A B hA hB).step .start .zero).bind
      (fun q => (ovCoreDFA A B hA hB).evalFrom q (ovBinWord (ovK A.length B.length) i.1)) = _
    rw [h0, Option.bind_some]
    exact hev
  constructor
  · rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    exact ⟨.entALeaf i, hleaf, rfl⟩
  · rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    exact ⟨.entALeaf i, hleaf, rfl⟩

/-- Reaching `b̂_j` via suffix `010` (`main.tex:590`). -/
theorem ovCoreDFA_bHat_reaching_010 (j : Fin B.length) :
    .one :: ovBinWord (ovK A.length B.length) j.1 ++ [.zero, .one, .zero] ∈
      (ovCoreDFA A B hA hB).reaching (ovBHat j) := by
  have hk := ovK_pos A.length B.length
  have hlt := lt_two_pow_ovK_right (n₁ := A.length) j.2
  have hdiv : j.1 / 2 ^ ovK A.length B.length = 0 := Nat.div_eq_of_lt hlt
  have hmod : j.1 % 2 ^ ovK A.length B.length = j.1 := Nat.mod_eq_of_lt hlt
  have hleaf : (ovCoreDFA A B hA hB).eval (.one :: ovBinWord (ovK A.length B.length) j.1) =
      some (.entBLeaf j) := by
    have h0 : (ovCoreDFA A B hA hB).step .start .one =
        some (.entB 0 0 hk (by simpa using hB)) := rfl
    have hev := evalFrom_entB_to_leaf A B hA hB j (ovK A.length B.length) le_rfl hk
    simp only [Nat.sub_self, hdiv, hmod] at hev
    change ((ovCoreDFA A B hA hB).step .start .one).bind
      (fun q => (ovCoreDFA A B hA hB).evalFrom q (ovBinWord (ovK A.length B.length) j.1)) = _
    rw [h0, Option.bind_some]
    exact hev
  rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
  exact ⟨.entBLeaf j, hleaf, rfl⟩

/-- Property (2) (`main.tex:595`): for every total order `le` on `{#, 0, 1}`, every pair
`(â_i, b̂_j)` is intertwined at `le`, because `000` and `110` bracket `010`. -/
theorem ovCoreDFA_aHat_intertwinedAt_bHat (le : LinearOrder OVAlpha)
    (i : Fin A.length) (j : Fin B.length) :
    (ovCoreDFA A B hA hB).IntertwinedAt le (ovAHat i) (ovBHat j) := by
  rcases ovCoreDFA_aHat_reaching_000_110 A B hA hB i with ⟨h000, h110⟩
  have h010 := ovCoreDFA_bHat_reaching_010 A B hA hB j
  rw [PDFA.intertwinedAt_iff]
  have hne : OVAlpha.zero ≠ OVAlpha.one := by decide
  rcases @lt_or_gt_of_ne OVAlpha le _ _ hne with hlt | hgt
  · refine ⟨_, h000, _, h110, _, h010, _, h010, ?_, ?_⟩
    · rw [colexLt_iff_suffix_or_diff]
      right
      refine ⟨(.zero :: ovBinWord (ovK A.length B.length) i.1) ++ [.zero],
        (.one :: ovBinWord (ovK A.length B.length) j.1) ++ [.zero],
        [.zero], .zero, .one, ?_, ?_, hlt⟩ <;> simp [List.append_assoc]
    · rw [colexLt_iff_suffix_or_diff]
      right
      refine ⟨(.one :: ovBinWord (ovK A.length B.length) j.1),
        (.zero :: ovBinWord (ovK A.length B.length) i.1),
        [.one, .zero], .zero, .one, ?_, ?_, hlt⟩ <;> simp
  · refine ⟨_, h110, _, h000, _, h010, _, h010, ?_, ?_⟩
    · rw [colexLt_iff_suffix_or_diff]
      right
      refine ⟨(.zero :: ovBinWord (ovK A.length B.length) i.1),
        (.one :: ovBinWord (ovK A.length B.length) j.1),
        [.one, .zero], .one, .zero, ?_, ?_, hgt⟩ <;> simp
    · rw [colexLt_iff_suffix_or_diff]
      right
      refine ⟨(.one :: ovBinWord (ovK A.length B.length) j.1) ++ [.zero],
        (.zero :: ovBinWord (ovK A.length B.length) i.1) ++ [.zero],
        [.zero], .one, .zero, ?_, ?_, hgt⟩ <;> simp [List.append_assoc]

/-- Property (2) consequence (`main.tex:595`): every pair `(â_i, b̂_j)` is intertwined
(`â_i ⋈ b̂_j`). -/
theorem ovCoreDFA_aHat_intertwined_bHat (i : Fin A.length) (j : Fin B.length) :
    (ovCoreDFA A B hA hB).Intertwined (ovAHat i) (ovBHat j) := by
  obtain ⟨le⟩ := exists_linearOrder OVAlpha
  exact (PDFA.intertwined_iff _ _ _).mpr
    ⟨le, ovCoreDFA_aHat_intertwinedAt_bHat A B hA hB le i j⟩

end CoreLemmas

end Papers.arxiv_2504_19537
