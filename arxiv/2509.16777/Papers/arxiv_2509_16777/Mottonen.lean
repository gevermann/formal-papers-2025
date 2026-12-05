module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Recursive Möttönen Real State Preparation (Section 4.1 & 4.2)

Constructive synthesis of real nonnegative `a`-qubit states from `|0⟩^{⊗a}` using only `R_Y`
rotations and CNOT gates, matching the exact Möttönen scheme and gate counts of Figure 1
(`fig:prep-mottonen`, `main.tex:797-812`) used for both `Prep_init` (Section 4.1) and `Prep_D`
(Section 4.2) of `arXiv:2509.16777`.

## Main definitions

* `Papers.arxiv_2509_16777.MottonenGate`, `mottonenGateMatrix`, `mottonenCircuitMatrix`:
  elementary `{R_Y, CNOT}` gate set and exact `2^a × 2^a` unitary circuit semantics.
* `Papers.arxiv_2509_16777.ryCount`, `cnotCount`: exact gate counters.
* `Papers.arxiv_2509_16777.ucRyMatrix`, `ucRy`: uniformly-controlled `R_Y` multiplexors.
* `Papers.arxiv_2509_16777.mottonenPrep`: full `a`-qubit Möttönen state-preparation circuit.

## Main results

* `Papers.arxiv_2509_16777.mottonenPrep_ryCount`: exact `2^a - 1` `R_Y` gate count.
* `Papers.arxiv_2509_16777.mottonenPrep_cnotCount`: exact `2^a - 2` CNOT count (`a ≥ 1`).
* `Papers.arxiv_2509_16777.mottonenPrep_mem_unitaryGroup`: unitarity of `mottonenPrep`.
* `Papers.arxiv_2509_16777.mottonenPrep_prepares`: exact preparation of any nonnegative unit
  vector `ψ : Fin (2^a) → ℝ` from `|0⟩^{⊗a}`.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2509_16777

section BitHelpers

/-- Flip bit `q` of an `a`-qubit computational basis index `x : Fin (2 ^ a)`. -/
def flipBit {a : ℕ} (q : Fin a) (x : Fin (2 ^ a)) : Fin (2 ^ a) :=
  ⟨x.val ^^^ 2 ^ q.val, Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by omega) q.isLt)⟩

private theorem flipBit_testBit_self {a : ℕ} (q : Fin a) (x : Fin (2 ^ a)) :
    (flipBit q x).val.testBit q.val = !(x.val.testBit q.val) := by
  simp [flipBit, Nat.testBit_xor]

private theorem flipBit_testBit_ne {a : ℕ} {q r : Fin a} (hr : r ≠ q) (x : Fin (2 ^ a)) :
    (flipBit q x).val.testBit r.val = x.val.testBit r.val := by
  have hne : q.val ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
  simp [flipBit, Nat.testBit_xor, hne]

private theorem flipBit_involutive {a : ℕ} (q : Fin a) (x : Fin (2 ^ a)) :
    flipBit q (flipBit q x) = x := by
  ext
  simp [flipBit, Nat.xor_assoc]

private theorem flipBit_ne_self {a : ℕ} (q : Fin a) (x : Fin (2 ^ a)) :
    flipBit q x ≠ x := by
  intro h
  have hb := congrArg (fun y : Fin (2 ^ a) ↦ y.val.testBit q.val) h
  rw [flipBit_testBit_self] at hb
  cases x.val.testBit q.val <;> simp at hb

private theorem flipBit_eq_iff {a : ℕ} (q : Fin a) (x y : Fin (2 ^ a)) :
    flipBit q x = y ↔ x = flipBit q y := by
  constructor <;> rintro rfl <;> simp [flipBit_involutive]

private theorem flipBit_mod_two_pow {a : ℕ} {k : ℕ} {q : Fin a} (hkq : k ≤ q.val)
    (x : Fin (2 ^ a)) :
    (flipBit q x).val % 2 ^ k = x.val % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hrk : r < k
  · have hne : q.val ≠ r := by omega
    simp [hrk, flipBit, Nat.testBit_xor, hne]
  · simp [hrk]

private theorem xor_two_pow_eq_add {k x : ℕ} (hx : x < 2 ^ k) :
    x ^^^ 2 ^ k = x + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy r k with hrk | rfl | hrk
  · have hdvd : 2 ^ r ∣ 2 ^ k := Nat.pow_dvd_pow 2 hrk.le
    have hq : 2 ^ k / 2 ^ r = 2 ^ (k - r) := Nat.pow_div hrk.le (by omega)
    have heven : 2 ∣ 2 ^ (k - r) := dvd_pow_self 2 (by omega)
    have htb : (x + 2 ^ k).testBit r = x.testBit r := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.add_div_of_dvd_left hdvd, hq]
      rcases heven with ⟨c, hc⟩
      rw [hc]
      simp [Nat.add_mul_mod_self_left]
    simp [show k ≠ r by omega, htb]
  · have hxr : x.testBit r = false := Nat.testBit_lt_two_pow hx
    have htb : (x + 2 ^ r).testBit r = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_of_dvd_left (dvd_refl _),
        Nat.div_eq_of_lt hx, Nat.div_self (by positivity)]
      decide
    simp [hxr, htb]
  · have hlt1 : x < 2 ^ r := lt_trans hx (Nat.pow_lt_pow_right (by omega) hrk)
    have hlt2 : x + 2 ^ k < 2 ^ r := by
      have h2k : 2 ^ (k + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hrk
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
    simp [show k ≠ r by omega]

private theorem mod_two_pow_succ_eq {m n : ℕ} :
    n % 2 ^ (m + 1) = if n.testBit m then n % 2 ^ m + 2 ^ m else n % 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_mod_two_pow]
  have hlt : n % 2 ^ m < 2 ^ m := Nat.mod_lt n (by positivity)
  by_cases hb : n.testBit m
  · simp only [hb, ↓reduceIte]
    rw [← xor_two_pow_eq_add hlt, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy r m with hrm | rfl | hrm
    · simp [hrm, show r < m + 1 by omega, show m ≠ r by omega]
    · simp [hb]
    · simp [show ¬(r < m + 1) by omega, show ¬(r < m) by omega, show m ≠ r by omega]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.testBit_mod_two_pow]
    rcases lt_trichotomy r m with hrm | rfl | hrm
    · simp [hrm, show r < m + 1 by omega]
    · simp [hb]
    · simp [show ¬(r < m + 1) by omega, show ¬(r < m) by omega]

end BitHelpers

section MottonenGates

/-- Elementary gate alphabet for Möttönen real state preparation (`fig:prep-mottonen`):
single-qubit `R_Y(angle)` rotations and CNOT gates on an `a`-qubit register. -/
inductive MottonenGate (a : ℕ) where
  | ry (target : Fin a) (angle : ℝ) : MottonenGate a
  | cnot (ctrl target : Fin a) (hne : ctrl ≠ target) : MottonenGate a

/-- Number of `R_Y` gates in a Möttönen gate list. -/
def ryCount {a : ℕ} : List (MottonenGate a) → ℕ
  | [] => 0
  | .ry _ _ :: gs => 1 + ryCount gs
  | .cnot _ _ _ :: gs => ryCount gs

/-- Number of CNOT gates in a Möttönen gate list. -/
def cnotCount {a : ℕ} : List (MottonenGate a) → ℕ
  | [] => 0
  | .ry _ _ :: gs => cnotCount gs
  | .cnot _ _ _ :: gs => 1 + cnotCount gs

theorem ryCount_append {a : ℕ} (l₁ l₂ : List (MottonenGate a)) :
    ryCount (l₁ ++ l₂) = ryCount l₁ + ryCount l₂ := by
  induction l₁ with
  | nil => simp [ryCount]
  | cons g gs ih => cases g <;> simp [ryCount, ih, Nat.add_assoc]

theorem cnotCount_append {a : ℕ} (l₁ l₂ : List (MottonenGate a)) :
    cnotCount (l₁ ++ l₂) = cnotCount l₁ + cnotCount l₂ := by
  induction l₁ with
  | nil => simp [cnotCount]
  | cons g gs ih => cases g <;> simp [cnotCount, ih, Nat.add_assoc]

/-- Unitary `2^a × 2^a` matrix realized by a single `MottonenGate`. -/
noncomputable def mottonenGateMatrix {a : ℕ} :
    MottonenGate a → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ
  | .ry t θ => Matrix.of fun i j ↦
      if i = j then (Real.cos (θ / 2) : ℂ)
      else if i = flipBit t j then
        if j.val.testBit t.val then (-(Real.sin (θ / 2)) : ℂ) else (Real.sin (θ / 2) : ℂ)
      else 0
  | .cnot c t _ => Matrix.of fun i j ↦
      if j.val.testBit c.val then
        if i = flipBit t j then 1 else 0
      else
        if i = j then 1 else 0

/-- Unitary `2^a × 2^a` matrix realized by a list of Möttönen gates (applied in list order, so the
first gate acts first on input kets). -/
noncomputable def mottonenCircuitMatrix {a : ℕ} :
    List (MottonenGate a) → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ
  | [] => 1
  | g :: gs => mottonenCircuitMatrix gs * mottonenGateMatrix g

theorem mottonenCircuitMatrix_append {a : ℕ} (l₁ l₂ : List (MottonenGate a)) :
    mottonenCircuitMatrix (l₁ ++ l₂) = mottonenCircuitMatrix l₂ * mottonenCircuitMatrix l₁ := by
  induction l₁ with
  | nil => simp [mottonenCircuitMatrix]
  | cons g gs ih => simp [mottonenCircuitMatrix, ih, Matrix.mul_assoc]

/-- Formal inverse of a Möttönen circuit (reversing gate order and negating all `R_Y` angles). -/
def mottonenCircuitInv {a : ℕ} : List (MottonenGate a) → List (MottonenGate a)
  | [] => []
  | .ry t θ :: gs => mottonenCircuitInv gs ++ [.ry t (-θ)]
  | .cnot c t h :: gs => mottonenCircuitInv gs ++ [.cnot c t h]

private theorem ryCount_inv {a : ℕ} (l : List (MottonenGate a)) :
    ryCount (mottonenCircuitInv l) = ryCount l := by
  induction l with
  | nil => simp [mottonenCircuitInv, ryCount]
  | cons g gs ih =>
    cases g <;> simp [mottonenCircuitInv, ryCount_append, ryCount, ih, Nat.add_comm]

private theorem cnotCount_inv {a : ℕ} (l : List (MottonenGate a)) :
    cnotCount (mottonenCircuitInv l) = cnotCount l := by
  induction l with
  | nil => simp [mottonenCircuitInv, cnotCount]
  | cons g gs ih =>
    cases g <;> simp [mottonenCircuitInv, cnotCount_append, cnotCount, ih, Nat.add_comm]

private theorem mottonenGateMatrix_conjTranspose {a : ℕ} (g : MottonenGate a) :
    (mottonenGateMatrix g)ᴴ = match g with
      | .ry t θ => mottonenGateMatrix (.ry t (-θ))
      | .cnot c t h => mottonenGateMatrix (.cnot c t h) := by
  cases g with
  | ry t θ =>
    ext i j
    simp only [Matrix.conjTranspose_apply, mottonenGateMatrix, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal, neg_div, Real.cos_neg]
    · by_cases hf : i = flipBit t j
      · subst hf
        have hne : flipBit t j ≠ j := flipBit_ne_self t j
        have htb := flipBit_testBit_self t j
        cases h : j.val.testBit t.val <;>
          simp only [hne, hne.symm, flipBit_involutive, ↓reduceIte, htb, h,
            Bool.not_false, Bool.not_true, Bool.false_eq_true, RCLike.star_def,
            map_neg, Complex.conj_ofReal, neg_div, Real.sin_neg, Complex.ofReal_neg, neg_neg]
      · have hf' : j ≠ flipBit t i := fun h ↦ hf ((flipBit_eq_iff t i j).mp h.symm)
        simp [hij, Ne.symm hij, hf, hf']
  | cnot c t hne =>
    ext i j
    simp only [Matrix.conjTranspose_apply, mottonenGateMatrix, Matrix.of_apply]
    by_cases hc : j.val.testBit c.val
    · by_cases hf : i = flipBit t j
      · subst hf
        have htb := flipBit_testBit_ne hne j
        simp [hc, htb, flipBit_involutive]
      · by_cases hci : i.val.testBit c.val
        · have hf' : j ≠ flipBit t i := fun h ↦ hf ((flipBit_eq_iff t i j).mp h.symm)
          simp [hc, hci, hf, hf']
        · have hij : j ≠ i := fun h ↦ hci (h ▸ hc)
          simp [hc, hci, hf, hij]
    · by_cases hij : i = j
      · subst hij; simp [hc]
      · by_cases hci : i.val.testBit c.val
        · have hf' : j ≠ flipBit t i := by
            intro h
            have hb := congrArg (fun y : Fin (2 ^ a) ↦ y.val.testBit c.val) h
            rw [flipBit_testBit_ne hne i] at hb
            exact hc (hb.trans hci)
          simp [hc, hci, hij, hf']
        · simp [hc, hci, hij, Ne.symm hij]

private theorem mottonenCircuitMatrix_inv {a : ℕ} (l : List (MottonenGate a)) :
    mottonenCircuitMatrix (mottonenCircuitInv l) = (mottonenCircuitMatrix l)ᴴ := by
  induction l with
  | nil => simp [mottonenCircuitInv, mottonenCircuitMatrix]
  | cons g gs ih =>
    cases g <;>
      simp [mottonenCircuitInv, mottonenCircuitMatrix_append, mottonenCircuitMatrix, ih,
        Matrix.conjTranspose_mul, mottonenGateMatrix_conjTranspose]

private theorem mottonenGateMatrix_mem_unitaryGroup {a : ℕ} (g : MottonenGate a) :
    mottonenGateMatrix g ∈ Matrix.unitaryGroup (Fin (2 ^ a)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  cases g with
  | ry t θ =>
    rw [mottonenGateMatrix_conjTranspose]
    ext i j
    rw [Matrix.mul_apply]
    have hsum : (∑ l : Fin (2 ^ a),
        mottonenGateMatrix (.ry t θ) i l * mottonenGateMatrix (.ry t (-θ)) l j) =
        mottonenGateMatrix (.ry t θ) i i * mottonenGateMatrix (.ry t (-θ)) i j +
        mottonenGateMatrix (.ry t θ) i (flipBit t i) *
          mottonenGateMatrix (.ry t (-θ)) (flipBit t i) j := by
      rw [← Finset.sum_subset (s₁ := {i, flipBit t i}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (flipBit_ne_self t i).symm]
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have hl1 : i ≠ l := Ne.symm hl.1
        have hl2 : i ≠ flipBit t l := fun h ↦ hl.2 ((flipBit_eq_iff t l i).mp h.symm)
        simp [mottonenGateMatrix, hl1, hl2]
    rw [hsum]
    have hsc : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
        (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
      exact_mod_cast (by rw [← sq, ← sq, Real.cos_sq_add_sin_sq] :
        Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1)
    by_cases hij : i = j
    · subst hij
      have hne := flipBit_ne_self t i
      have htb := flipBit_testBit_self t i
      cases h : i.val.testBit t.val <;>
        simp only [mottonenGateMatrix, Matrix.of_apply, Matrix.one_apply_eq, hne, hne.symm,
          flipBit_involutive, ↓reduceIte, htb, h, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] <;>
        linear_combination hsc
    · by_cases hf : j = flipBit t i
      · subst hf
        have hne := flipBit_ne_self t i
        have htb := flipBit_testBit_self t i
        cases h : i.val.testBit t.val <;>
          simp only [mottonenGateMatrix, Matrix.of_apply, Matrix.one_apply_ne hne.symm,
            hne.symm, flipBit_involutive, ↓reduceIte, htb, h, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] <;>
          ring
      · have hf1 : i ≠ flipBit t j := fun h ↦ hf ((flipBit_eq_iff t j i).mp h.symm)
        have hf2 : flipBit t i ≠ flipBit t j := fun h ↦
          hij (by simpa [flipBit_involutive] using congrArg (flipBit t) h)
        simp [mottonenGateMatrix, hij, Ne.symm hf, hf1, hf2]
  | cnot c t hne =>
    rw [mottonenGateMatrix_conjTranspose]
    ext i j
    rw [Matrix.mul_apply]
    let p : Fin (2 ^ a) := if j.val.testBit c.val then flipBit t j else j
    rw [Finset.sum_eq_single p]
    · by_cases hc : j.val.testBit c.val
      · have htb := flipBit_testBit_ne hne j
        simp only [p, hc, ↓reduceIte, mottonenGateMatrix, Matrix.of_apply, htb,
          flipBit_involutive, mul_one]
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      · simp only [p, hc, Bool.false_eq_true, ↓reduceIte, mottonenGateMatrix, Matrix.of_apply,
          mul_one]
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    · intro l _ hlp
      by_cases hc : j.val.testBit c.val
      · simp [mottonenGateMatrix, hc, show l ≠ flipBit t j by simpa [p, hc] using hlp]
      · simp [mottonenGateMatrix, hc, show l ≠ j by simpa [p, hc] using hlp]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Every Möttönen circuit evaluates to a unitary matrix. -/
theorem mottonenCircuitMatrix_mem_unitaryGroup {a : ℕ} (l : List (MottonenGate a)) :
    mottonenCircuitMatrix l ∈ Matrix.unitaryGroup (Fin (2 ^ a)) ℂ := by
  induction l with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem ih (mottonenGateMatrix_mem_unitaryGroup g)

private theorem cnot_mul_cnot_self {a : ℕ} (c t : Fin a) (hne : c ≠ t) :
    mottonenGateMatrix (.cnot c t hne) * mottonenGateMatrix (.cnot c t hne) = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (mottonenGateMatrix_mem_unitaryGroup (.cnot c t hne))
  rwa [Matrix.star_eq_conjTranspose, mottonenGateMatrix_conjTranspose] at hu

private theorem cnot_comm {a : ℕ} (c₁ c₂ t : Fin a) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    mottonenGateMatrix (.cnot c₁ t h₁) * mottonenGateMatrix (.cnot c₂ t h₂) =
    mottonenGateMatrix (.cnot c₂ t h₂) * mottonenGateMatrix (.cnot c₁ t h₁) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let p₂ := if j.val.testBit c₂.val then flipBit t j else j
  let p₁ := if j.val.testBit c₁.val then flipBit t j else j
  rw [Finset.sum_eq_single p₂]
  · rw [Finset.sum_eq_single p₁]
    · cases hb1 : j.val.testBit c₁.val <;> cases hb2 : j.val.testBit c₂.val <;>
        simp [p₁, p₂, mottonenGateMatrix, hb1, hb2, flipBit_testBit_ne h₁,
          flipBit_testBit_ne h₂, flipBit_involutive]
    · intro l _ hl
      cases hb1 : j.val.testBit c₁.val
      · have hne : l ≠ j := by simpa [p₁, hb1] using hl
        simp [mottonenGateMatrix, hb1, hne]
      · have hne : l ≠ flipBit t j := by simpa [p₁, hb1] using hl
        simp [mottonenGateMatrix, hb1, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    cases hb2 : j.val.testBit c₂.val
    · have hne : l ≠ j := by simpa [p₂, hb2] using hl
      simp [mottonenGateMatrix, hb2, hne]
    · have hne : l ≠ flipBit t j := by simpa [p₂, hb2] using hl
      simp [mottonenGateMatrix, hb2, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end MottonenGates

section UniformlyControlledRY

/-- Uniformly-controlled `R_Y` matrix acting on target qubit `t` with rotation angle `θ(j % 2^k)`
conditioned on qubits `0, ..., k - 1`. -/
noncomputable def ucRyMatrix {a : ℕ} (k : ℕ) (t : Fin a) (θ : Fin (2 ^ k) → ℝ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ :=
  Matrix.of fun i j ↦
    let α := θ ⟨j.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
    if i = j then (Real.cos (α / 2) : ℂ)
    else if i = flipBit t j then
      if j.val.testBit t.val then (-(Real.sin (α / 2)) : ℂ) else (Real.sin (α / 2) : ℂ)
    else 0

private noncomputable def ucHalfSum {m : ℕ} (θ : Fin (2 ^ (m + 1)) → ℝ) : Fin (2 ^ m) → ℝ :=
  fun r ↦
    (θ ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))⟩ +
     θ ⟨r.val + 2 ^ m, by
       have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
       have := r.isLt
       omega⟩) / 2

private noncomputable def ucHalfDiff {m : ℕ} (θ : Fin (2 ^ (m + 1)) → ℝ) : Fin (2 ^ m) → ℝ :=
  fun r ↦
    (θ ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))⟩ -
     θ ⟨r.val + 2 ^ m, by
       have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
       have := r.isLt
       omega⟩) / 2

private theorem ucRyMatrix_zero {a : ℕ} (t : Fin a) (θ : Fin (2 ^ 0) → ℝ) :
    ucRyMatrix 0 t θ = mottonenGateMatrix (.ry t (θ 0)) := by
  ext i j
  simp [ucRyMatrix, mottonenGateMatrix, Fin.eq_zero]

private theorem ucRyMatrix_conjTranspose {a : ℕ} {k : ℕ} (t : Fin a) (hkt : k ≤ t.val)
    (θ : Fin (2 ^ k) → ℝ) :
    (ucRyMatrix k t θ)ᴴ = ucRyMatrix k t (-θ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ucRyMatrix, Matrix.of_apply, Pi.neg_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal, neg_div, Real.cos_neg]
  · by_cases hf : i = flipBit t j
    · subst hf
      have hmod : (flipBit t j).val % 2 ^ k = j.val % 2 ^ k := flipBit_mod_two_pow hkt j
      have hidx : (⟨(flipBit t j).val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k)) =
          ⟨j.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ := Fin.ext hmod
      have hne := flipBit_ne_self t j
      have htb := flipBit_testBit_self t j
      cases h : j.val.testBit t.val <;>
        simp only [hne, hne.symm, flipBit_involutive, ↓reduceIte, htb, h, hidx,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, RCLike.star_def,
          map_neg, Complex.conj_ofReal, neg_div, Real.sin_neg, Complex.ofReal_neg, neg_neg]
    · have hf' : j ≠ flipBit t i := fun h ↦ hf ((flipBit_eq_iff t i j).mp h.symm)
      simp [hij, Ne.symm hij, hf, hf']

private theorem cnot_mul_ucRyMatrix_entry {a : ℕ} (k : ℕ) (c t : Fin a) (hct : c ≠ t)
    (θ : Fin (2 ^ k) → ℝ) (u v : Fin (2 ^ a)) :
    (mottonenGateMatrix (.cnot c t hct) * ucRyMatrix k t θ) u v =
      ucRyMatrix k t θ (if v.val.testBit c.val then flipBit t u else u) v := by
  rw [Matrix.mul_apply]
  let q := if u.val.testBit c.val then flipBit t u else u
  have hc_iff : ∀ l, mottonenGateMatrix (.cnot c t hct) u l = if l = q then 1 else 0 := by
    intro l
    simp only [mottonenGateMatrix, Matrix.of_apply, q]
    by_cases hlu : l.val.testBit c.val
    · by_cases huf : u = flipBit t l
      · subst huf
        have htu := flipBit_testBit_ne hct l
        simp [hlu, htu, flipBit_involutive]
      · by_cases hu : u.val.testBit c.val
        · have hfl : l ≠ flipBit t u := fun h ↦ huf ((flipBit_eq_iff t u l).mp h.symm)
          simp [hlu, hu, huf, hfl]
        · have hne : l ≠ u := fun h ↦ hu (h ▸ hlu)
          simp [hlu, hu, huf, hne]
    · by_cases hul : u = l
      · subst hul; simp [hlu]
      · by_cases hu : u.val.testBit c.val
        · have hfl : l ≠ flipBit t u := by
            intro h
            have hb := congrArg (fun y : Fin (2 ^ a) ↦ y.val.testBit c.val) h
            rw [flipBit_testBit_ne hct u] at hb
            exact hlu (hb.trans hu)
          simp [hlu, hu, hul, hfl]
        · simp [hlu, hu, hul, Ne.symm hul]
  simp_rw [hc_iff]
  rw [Finset.sum_eq_single q]
  · simp only [↓reduceIte, one_mul, q]
    by_cases huv : u.val.testBit c.val = v.val.testBit c.val
    · simp [huv]
    · have hne1 : u ≠ v := fun h ↦ huv (by rw [h])
      have hne2 : u ≠ flipBit t v := fun h ↦ huv (by rw [h, flipBit_testBit_ne hct v])
      have hne3 : flipBit t u ≠ v := fun h ↦ huv (by rw [← h, flipBit_testBit_ne hct u])
      have hne4 : flipBit t u ≠ flipBit t v := fun h ↦
        hne1 (by simpa [flipBit_involutive] using congrArg (flipBit t) h)
      cases hu : u.val.testBit c.val <;> cases hv : v.val.testBit c.val <;>
        simp [ucRyMatrix, hne1, hne2, hne3, hne4]
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem ucRyMatrix_mul_cnot_mul_ucRyMatrix {a : ℕ} (m : ℕ) (t : Fin a)
    (hmt : m + 1 ≤ t.val) (θ : Fin (2 ^ (m + 1)) → ℝ) :
    let c : Fin a := ⟨m, by omega⟩
    let hct : c ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp only [c] at this; omega
    ucRyMatrix m t (ucHalfDiff θ) * mottonenGateMatrix (.cnot c t hct) *
        ucRyMatrix m t (ucHalfSum θ) =
      mottonenGateMatrix (.cnot c t hct) * ucRyMatrix (m + 1) t θ := by
  intro c hct
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, cnot_mul_ucRyMatrix_entry]
  simp_rw [cnot_mul_ucRyMatrix_entry]
  have hkt : m ≤ t.val := by omega
  have hmod_f : (flipBit t j).val % 2 ^ m = j.val % 2 ^ m := flipBit_mod_two_pow hkt j
  let r : Fin (2 ^ m) := ⟨j.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
  let r1 : Fin (2 ^ (m + 1)) := ⟨j.val % 2 ^ (m + 1), Nat.mod_lt _ (by positivity)⟩
  have hlhs_pair :
      (∑ l : Fin (2 ^ a),
        ucRyMatrix m t (ucHalfDiff θ) i l *
          ucRyMatrix m t (ucHalfSum θ) (if j.val.testBit c.val then flipBit t l else l) j) =
      ucRyMatrix m t (ucHalfDiff θ) i j *
          ucRyMatrix m t (ucHalfSum θ) (if j.val.testBit c.val then flipBit t j else j) j +
      ucRyMatrix m t (ucHalfDiff θ) i (flipBit t j) *
          ucRyMatrix m t (ucHalfSum θ) (if j.val.testBit c.val then j else flipBit t j) j := by
    rw [← Finset.sum_subset (s₁ := {j, flipBit t j}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair (flipBit_ne_self t j).symm, flipBit_involutive]
    · intro l _ hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      have h1 : l ≠ j := hl.1
      have h2 : l ≠ flipBit t j := hl.2
      have h3 : flipBit t l ≠ j := fun h ↦ h2 ((flipBit_eq_iff t l j).mp h)
      have h4 : flipBit t l ≠ flipBit t j := fun h ↦
        h1 (by simpa [flipBit_involutive] using congrArg (flipBit t) h)
      cases j.val.testBit c.val <;> simp [ucRyMatrix, h1, h2, h3, h4]
  rw [hlhs_pair]
  have hne := flipBit_ne_self t j
  have htb := flipBit_testBit_self t j
  have hidx_f : (⟨(flipBit t j).val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) = r :=
    Fin.ext hmod_f
  have hang_even (hb : j.val.testBit c.val = false) :
      ucHalfSum θ r + ucHalfDiff θ r = θ r1 := by
    have h1 : r1 = ⟨r.val, lt_trans r.isLt
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))⟩ := by
      ext
      dsimp only [r1, r]
      rw [mod_two_pow_succ_eq]
      have : j.val.testBit m = false := hb
      simp [this]
    rw [h1]; dsimp only [ucHalfSum, ucHalfDiff]; ring
  have hang_odd (hb : j.val.testBit c.val = true) :
      ucHalfSum θ r - ucHalfDiff θ r = θ r1 := by
    have h1 : r1 = ⟨r.val + 2 ^ m, by
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        have := r.isLt; omega⟩ := by
      ext
      dsimp only [r1, r]
      rw [mod_two_pow_succ_eq]
      have : j.val.testBit m = true := hb
      simp [this]
    rw [h1]; dsimp only [ucHalfSum, ucHalfDiff]; ring
  by_cases hij : i = j
  · subst hij
    cases hc : i.val.testBit c.val
    · have hadd : ucHalfSum θ r / 2 + ucHalfDiff θ r / 2 = θ r1 / 2 := by
        linarith [hang_even hc]
      cases ht : i.val.testBit t.val <;>
        simp only [ucRyMatrix, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, hne,
          hne.symm, flipBit_involutive, htb, ht, hidx_f, Bool.not_false, Bool.not_true]
      · change (Real.cos (ucHalfDiff θ r / 2) : ℂ) * (Real.cos (ucHalfSum θ r / 2) : ℂ) +
            (-(Real.sin (ucHalfDiff θ r / 2)) : ℂ) * (Real.sin (ucHalfSum θ r / 2) : ℂ) =
            (Real.cos (θ r1 / 2) : ℂ)
        rw [← hadd, Real.cos_add]; push_cast; ring
      · change (Real.cos (ucHalfDiff θ r / 2) : ℂ) * (Real.cos (ucHalfSum θ r / 2) : ℂ) +
            (Real.sin (ucHalfDiff θ r / 2) : ℂ) * (-(Real.sin (ucHalfSum θ r / 2)) : ℂ) =
            (Real.cos (θ r1 / 2) : ℂ)
        rw [← hadd, Real.cos_add]; push_cast; ring
    · have hsub : ucHalfSum θ r / 2 - ucHalfDiff θ r / 2 = θ r1 / 2 := by
        linarith [hang_odd hc]
      cases ht : i.val.testBit t.val <;>
        simp only [ucRyMatrix, Matrix.of_apply, ↓reduceIte, hne, hne.symm,
          flipBit_involutive, htb, ht, hidx_f, Bool.not_false, Bool.not_true]
      · change (Real.cos (ucHalfDiff θ r / 2) : ℂ) * (Real.sin (ucHalfSum θ r / 2) : ℂ) +
            (-(Real.sin (ucHalfDiff θ r / 2)) : ℂ) * (Real.cos (ucHalfSum θ r / 2) : ℂ) =
            (Real.sin (θ r1 / 2) : ℂ)
        rw [← hsub, Real.sin_sub]; push_cast; ring
      · change (Real.cos (ucHalfDiff θ r / 2) : ℂ) * (-(Real.sin (ucHalfSum θ r / 2)) : ℂ) +
            (Real.sin (ucHalfDiff θ r / 2) : ℂ) * (Real.cos (ucHalfSum θ r / 2) : ℂ) =
            (-(Real.sin (θ r1 / 2)) : ℂ)
        rw [← hsub, Real.sin_sub]; push_cast; ring
  · by_cases hf : i = flipBit t j
    · subst hf
      cases hc : j.val.testBit c.val
      · have hadd : ucHalfSum θ r / 2 + ucHalfDiff θ r / 2 = θ r1 / 2 := by
          linarith [hang_even hc]
        cases ht : j.val.testBit t.val <;>
          simp only [ucRyMatrix, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, hne,
            ht, hidx_f]
        · change (Real.sin (ucHalfDiff θ r / 2) : ℂ) * (Real.cos (ucHalfSum θ r / 2) : ℂ) +
              (Real.cos (ucHalfDiff θ r / 2) : ℂ) * (Real.sin (ucHalfSum θ r / 2) : ℂ) =
              (Real.sin (θ r1 / 2) : ℂ)
          rw [← hadd, Real.sin_add]; push_cast; ring
        · change (-(Real.sin (ucHalfDiff θ r / 2)) : ℂ) * (Real.cos (ucHalfSum θ r / 2) : ℂ) +
              (Real.cos (ucHalfDiff θ r / 2) : ℂ) * (-(Real.sin (ucHalfSum θ r / 2)) : ℂ) =
              (-(Real.sin (θ r1 / 2)) : ℂ)
          rw [← hadd, Real.sin_add]; push_cast; ring
      · have hsub : ucHalfSum θ r / 2 - ucHalfDiff θ r / 2 = θ r1 / 2 := by
          linarith [hang_odd hc]
        cases ht : j.val.testBit t.val <;>
          simp only [ucRyMatrix, Matrix.of_apply, ↓reduceIte, hne, flipBit_involutive,
            ht, hidx_f]
        · change (Real.sin (ucHalfDiff θ r / 2) : ℂ) * (Real.sin (ucHalfSum θ r / 2) : ℂ) +
              (Real.cos (ucHalfDiff θ r / 2) : ℂ) * (Real.cos (ucHalfSum θ r / 2) : ℂ) =
              (Real.cos (θ r1 / 2) : ℂ)
          rw [← hsub, Real.cos_sub]; push_cast; ring
        · change (-(Real.sin (ucHalfDiff θ r / 2)) : ℂ) * (-(Real.sin (ucHalfSum θ r / 2)) : ℂ) +
              (Real.cos (ucHalfDiff θ r / 2) : ℂ) * (Real.cos (ucHalfSum θ r / 2) : ℂ) =
              (Real.cos (θ r1 / 2) : ℂ)
          rw [← hsub, Real.cos_sub]; push_cast; ring
    · have hf1 : flipBit t i ≠ j := fun h ↦ hf ((flipBit_eq_iff t i j).mp h)
      have hf2 : flipBit t i ≠ flipBit t j := fun h ↦
        hij (by simpa [flipBit_involutive] using congrArg (flipBit t) h)
      have hf3 : i ≠ flipBit t (flipBit t j) := by rwa [flipBit_involutive]
      cases j.val.testBit c.val <;> simp [ucRyMatrix, hij, hf, hf1, hf2, hf3]

/-- Recursive body of a uniformly-controlled `R_Y` gate with `m + 1` controls (`0, ..., m`) and
target `t` (`m + 1 ≤ t`), realizing `CNOT(m, t) * UCR_Y(m + 1, θ)` with `2^(m + 1)` `R_Y` gates
and `2^(m + 1) - 1` CNOT gates (`fig:prep-mottonen`). -/
noncomputable def ucRyBody {a : ℕ} :
    (m : ℕ) → (t : Fin a) → (m + 1 ≤ t.val) → (Fin (2 ^ (m + 1)) → ℝ) → List (MottonenGate a)
  | 0, t, hmt, θ =>
      let c0 : Fin a := ⟨0, by omega⟩
      let hne : c0 ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp only [c0] at this; omega
      [.ry t (ucHalfSum θ 0), .cnot c0 t hne, .ry t (ucHalfDiff θ 0)]
  | m + 1, t, hmt, θ =>
      let cm1 : Fin a := ⟨m + 1, by omega⟩
      let hne : cm1 ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp only [cm1] at this; omega
      ucRyBody m t (by omega) (ucHalfSum θ) ++ [.cnot cm1 t hne] ++
        mottonenCircuitInv (ucRyBody m t (by omega) (-(ucHalfDiff θ)))

private theorem ucRyBody_ryCount {a : ℕ} :
    ∀ (m : ℕ) (t : Fin a) (hmt : m + 1 ≤ t.val) (θ : Fin (2 ^ (m + 1)) → ℝ),
      ryCount (ucRyBody m t hmt θ) = 2 ^ (m + 1)
  | 0, _, _, _ => by simp [ucRyBody, ryCount]
  | m + 1, t, hmt, θ => by
    simp only [ucRyBody, ryCount_append, ryCount_inv, ryCount, ucRyBody_ryCount]
    ring

private theorem ucRyBody_cnotCount {a : ℕ} :
    ∀ (m : ℕ) (t : Fin a) (hmt : m + 1 ≤ t.val) (θ : Fin (2 ^ (m + 1)) → ℝ),
      cnotCount (ucRyBody m t hmt θ) = 2 ^ (m + 1) - 1
  | 0, _, _, _ => by simp [ucRyBody, cnotCount]
  | m + 1, t, hmt, θ => by
    simp only [ucRyBody, cnotCount_append, cnotCount_inv, cnotCount, ucRyBody_cnotCount]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

private theorem ucRyBody_matrix {a : ℕ} :
    ∀ (m : ℕ) (t : Fin a) (hmt : m + 1 ≤ t.val) (θ : Fin (2 ^ (m + 1)) → ℝ),
      mottonenCircuitMatrix (ucRyBody m t hmt θ) =
        mottonenGateMatrix (.cnot ⟨m, by omega⟩ t (fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega)) *
        ucRyMatrix (m + 1) t θ
  | 0, t, hmt, θ => by
    have h := ucRyMatrix_mul_cnot_mul_ucRyMatrix 0 t hmt θ
    dsimp only at h
    rw [ucRyMatrix_zero, ucRyMatrix_zero] at h
    simpa [ucRyBody, mottonenCircuitMatrix, Matrix.mul_assoc] using h
  | m + 1, t, hmt, θ => by
    rw [ucRyBody, mottonenCircuitMatrix_append, mottonenCircuitMatrix_append,
      mottonenCircuitMatrix_inv, ucRyBody_matrix m t (by omega) (ucHalfSum θ),
      ucRyBody_matrix m t (by omega) (-(ucHalfDiff θ)), Matrix.conjTranspose_mul,
      ucRyMatrix_conjTranspose t (by omega), neg_neg, mottonenGateMatrix_conjTranspose]
    have hsingle : mottonenCircuitMatrix [MottonenGate.cnot ⟨m + 1, by omega⟩ t (fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega)] =
        mottonenGateMatrix (.cnot ⟨m + 1, by omega⟩ t (fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega)) := by
      simp [mottonenCircuitMatrix]
    rw [hsingle]
    set cm : Fin a := ⟨m, by omega⟩
    set cm1 : Fin a := ⟨m + 1, by omega⟩
    have hm_ne : cm ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp only [cm] at this; omega
    have hm1_ne : cm1 ≠ t := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [cm1] at this; omega
    have hmid :
        mottonenGateMatrix (.cnot cm t hm_ne) *
          (mottonenGateMatrix (.cnot cm1 t hm1_ne) * mottonenGateMatrix (.cnot cm t hm_ne)) =
        mottonenGateMatrix (.cnot cm1 t hm1_ne) := by
      rw [cnot_comm cm1 cm t hm1_ne hm_ne, ← Matrix.mul_assoc, cnot_mul_cnot_self, Matrix.one_mul]
    calc
      ucRyMatrix (m + 1) t (ucHalfDiff θ) * mottonenGateMatrix (.cnot cm t hm_ne) *
          (mottonenGateMatrix (.cnot cm1 t hm1_ne) *
            (mottonenGateMatrix (.cnot cm t hm_ne) * ucRyMatrix (m + 1) t (ucHalfSum θ)))
        = ucRyMatrix (m + 1) t (ucHalfDiff θ) *
            (mottonenGateMatrix (.cnot cm t hm_ne) *
              (mottonenGateMatrix (.cnot cm1 t hm1_ne) * mottonenGateMatrix (.cnot cm t hm_ne))) *
            ucRyMatrix (m + 1) t (ucHalfSum θ) := by simp only [Matrix.mul_assoc]
      _ = ucRyMatrix (m + 1) t (ucHalfDiff θ) * mottonenGateMatrix (.cnot cm1 t hm1_ne) *
            ucRyMatrix (m + 1) t (ucHalfSum θ) := by rw [hmid]
      _ = mottonenGateMatrix (.cnot cm1 t hm1_ne) * ucRyMatrix (m + 2) t θ :=
            ucRyMatrix_mul_cnot_mul_ucRyMatrix (m + 1) t hmt θ

/-- Full uniformly-controlled `R_Y` gate with `k` controls (`0, ..., k - 1`) and target `t`
(`k ≤ t`), using `2^k` `R_Y` gates and `(if k = 0 then 0 else 2^k)` CNOT gates. -/
noncomputable def ucRy {a : ℕ} :
    (k : ℕ) → (t : Fin a) → (k ≤ t.val) → (Fin (2 ^ k) → ℝ) → List (MottonenGate a)
  | 0, t, _, θ => [.ry t (θ 0)]
  | m + 1, t, hmt, θ =>
      let cm : Fin a := ⟨m, by omega⟩
      let hne : cm ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp only [cm] at this; omega
      ucRyBody m t hmt θ ++ [.cnot cm t hne]

private theorem ucRy_ryCount {a : ℕ} (k : ℕ) (t : Fin a) (hkt : k ≤ t.val)
    (θ : Fin (2 ^ k) → ℝ) :
    ryCount (ucRy k t hkt θ) = 2 ^ k := by
  cases k with
  | zero => simp [ucRy, ryCount]
  | succ m => simp [ucRy, ryCount_append, ryCount, ucRyBody_ryCount]

private theorem ucRy_cnotCount {a : ℕ} (k : ℕ) (t : Fin a) (hkt : k ≤ t.val)
    (θ : Fin (2 ^ k) → ℝ) :
    cnotCount (ucRy k t hkt θ) = if k = 0 then 0 else 2 ^ k := by
  cases k with
  | zero => simp [ucRy, cnotCount]
  | succ m =>
    simp only [ucRy, cnotCount_append, cnotCount, ucRyBody_cnotCount, Nat.succ_ne_zero,
      ↓reduceIte]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    omega

private theorem ucRy_matrix {a : ℕ} (k : ℕ) (t : Fin a) (hkt : k ≤ t.val)
    (θ : Fin (2 ^ k) → ℝ) :
    mottonenCircuitMatrix (ucRy k t hkt θ) = ucRyMatrix k t θ := by
  cases k with
  | zero => simp [ucRy, mottonenCircuitMatrix, ucRyMatrix_zero]
  | succ m =>
    simp only [ucRy, mottonenCircuitMatrix_append, mottonenCircuitMatrix, Matrix.one_mul,
      ucRyBody_matrix]
    rw [← Matrix.mul_assoc, cnot_mul_cnot_self, Matrix.one_mul]

end UniformlyControlledRY

section MottonenTree

/-- Binary-tree squared norm `∑_{s < 2^{a - k}} ψ(c + s · 2^k)^2` at level `k ≤ a`. -/
noncomputable def mottonenTreeNormSq {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) (k : ℕ) (hk : k ≤ a)
    (c : Fin (2 ^ k)) : ℝ :=
  ∑ s : Fin (2 ^ (a - k)),
    (ψ ⟨c.val + s.val * 2 ^ k, by
      have hc := c.isLt
      have hs := s.isLt
      have hpow : 2 ^ (a - k) * 2 ^ k = 2 ^ a := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      have hmul : (s.val + 1) * 2 ^ k ≤ 2 ^ (a - k) * 2 ^ k :=
        Nat.mul_le_mul_right _ hs
      nlinarith⟩) ^ 2

private theorem mottonenTreeNormSq_nonneg {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) (k : ℕ) (hk : k ≤ a)
    (c : Fin (2 ^ k)) :
    0 ≤ mottonenTreeNormSq ψ k hk c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem sum_fin_eq_sum_range_dite {n : ℕ} (f : Fin n → ℝ) :
    (∑ s : Fin n, f s) = ∑ s ∈ Finset.range n, if h : s < n then f ⟨s, h⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun s ↦ if h : s < n then f ⟨s, h⟩ else 0) n]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [s.isLt]

private theorem mottonenTreeNormSq_split {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) {k : ℕ} (hk : k < a)
    (c : Fin (2 ^ k)) :
    mottonenTreeNormSq ψ k hk.le c =
      mottonenTreeNormSq ψ (k + 1) hk
        ⟨c.val, lt_trans c.isLt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))⟩ +
      mottonenTreeNormSq ψ (k + 1) hk
        ⟨c.val + 2 ^ k, by
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          have := c.isLt; omega⟩ := by
  unfold mottonenTreeNormSq
  rw [sum_fin_eq_sum_range_dite, sum_fin_eq_sum_range_dite, sum_fin_eq_sum_range_dite]
  have hsub : a - k = (a - (k + 1)) + 1 := by omega
  have hpow : 2 ^ (a - k) = 2 * 2 ^ (a - (k + 1)) := by rw [hsub, pow_succ]; ring
  rw [← Finset.sum_add_distrib]
  conv_lhs => arg 1; rw [hpow]
  set n := 2 ^ (a - (k + 1))
  have h2n : ∀ (m : ℕ) (f : ℕ → ℝ),
      ∑ s ∈ Finset.range (2 * m), f s = ∑ s ∈ Finset.range m, (f (2 * s) + f (2 * s + 1)) := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
  rw [h2n]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' : s < 2 ^ (a - (k + 1)) := Finset.mem_range.mp hs
  have h0 : 2 * s < 2 ^ (a - k) := by rw [hpow]; omega
  have h1 : 2 * s + 1 < 2 ^ (a - k) := by rw [hpow]; omega
  simp only [h0, h1, hs', ↓reduceDIte]
  congr 1
  · congr 2; ext; dsimp; rw [pow_succ]; ring
  · congr 2; ext; dsimp; rw [pow_succ]; ring

/-- Möttönen rotation angles `θ_k(c)` for layer `k < a`. -/
noncomputable def mottonenLayerAngles {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) (k : ℕ) (hk : k < a)
    (c : Fin (2 ^ k)) : ℝ :=
  let nParent := Real.sqrt (mottonenTreeNormSq ψ k hk.le c)
  let nLeft := Real.sqrt (mottonenTreeNormSq ψ (k + 1) hk
    ⟨c.val, lt_trans c.isLt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))⟩)
  if nParent = 0 then 0 else 2 * Real.arccos (nLeft / nParent)

/-- Prefix of the Möttönen state-preparation circuit consisting of the first `k ≤ a` layers. -/
noncomputable def mottonenPrepPrefix {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) :
    (k : ℕ) → (k ≤ a) → List (MottonenGate a)
  | 0, _ => []
  | k + 1, hk =>
      mottonenPrepPrefix ψ k (by omega) ++
        ucRy k ⟨k, hk⟩ le_rfl (mottonenLayerAngles ψ k hk)

/-- Full constructive Möttönen state-preparation circuit (`fig:prep-mottonen`,
`main.tex:797-812`) preparing any nonnegative real unit vector `ψ : Fin (2^a) → ℝ` from
`|0⟩^{⊗a}` using `2^a - 1` `R_Y` rotations and `2^a - 2` CNOT gates (`a ≥ 1`). -/
noncomputable def mottonenPrep {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) : List (MottonenGate a) :=
  mottonenPrepPrefix ψ a le_rfl

private theorem mottonenPrepPrefix_ryCount {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ a), ryCount (mottonenPrepPrefix ψ k hk) = 2 ^ k - 1
  | 0, _ => by simp [mottonenPrepPrefix, ryCount]
  | k + 1, hk => by
    simp only [mottonenPrepPrefix, ryCount_append, mottonenPrepPrefix_ryCount, ucRy_ryCount]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

private theorem mottonenPrepPrefix_cnotCount {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ a),
      cnotCount (mottonenPrepPrefix ψ k hk) = if k = 0 then 0 else 2 ^ k - 2
  | 0, _ => by simp [mottonenPrepPrefix, cnotCount]
  | k + 1, hk => by
    simp only [mottonenPrepPrefix, cnotCount_append, mottonenPrepPrefix_cnotCount,
      ucRy_cnotCount, Nat.succ_ne_zero, ↓reduceIte]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h1 : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
      omega

/-- Exact `R_Y` gate count of `mottonenPrep`: `2^a - 1` (`fig:prep-mottonen`). -/
theorem mottonenPrep_ryCount {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) :
    ryCount (mottonenPrep ψ) = 2 ^ a - 1 :=
  mottonenPrepPrefix_ryCount ψ a le_rfl

/-- Exact CNOT gate count of `mottonenPrep`: `2^a - 2` for every `a ≥ 1` (`fig:prep-mottonen`). -/
theorem mottonenPrep_cnotCount {a : ℕ} (ha : 1 ≤ a) (ψ : Fin (2 ^ a) → ℝ) :
    cnotCount (mottonenPrep ψ) = 2 ^ a - 2 := by
  have h := mottonenPrepPrefix_cnotCount ψ a le_rfl
  simpa [mottonenPrep, show a ≠ 0 by omega] using h

/-- `mottonenPrep ψ` evaluates to a unitary matrix. -/
theorem mottonenPrep_mem_unitaryGroup {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) :
    mottonenCircuitMatrix (mottonenPrep ψ) ∈ Matrix.unitaryGroup (Fin (2 ^ a)) ℂ :=
  mottonenCircuitMatrix_mem_unitaryGroup _

/-- **Constructive Möttönen State Preparation Theorem** (`fig:prep-mottonen`, `main.tex:797-812`):
for any nonnegative unit vector `ψ : Fin (2^a) → ℝ`, the Möttönen circuit `mottonenPrep ψ` maps
`|0⟩^{⊗a}` to `∑_j ψ(j) |j⟩`. -/
theorem mottonenPrep_prepares {a : ℕ} (ψ : Fin (2 ^ a) → ℝ) (hnn : ∀ j, 0 ≤ ψ j)
    (hnorm : ∑ j : Fin (2 ^ a), (ψ j) ^ 2 = 1) :
    mottonenCircuitMatrix (mottonenPrep ψ) *ᵥ (Pi.single (0 : Fin (2 ^ a)) (1 : ℂ)) =
      fun j ↦ (ψ j : ℂ) := by
  let stateAt : (k : ℕ) → (k ≤ a) → (Fin (2 ^ a) → ℂ) := fun k hk j ↦
    if h : j.val < 2 ^ k then ((Real.sqrt (mottonenTreeNormSq ψ k hk ⟨j.val, h⟩) : ℝ) : ℂ)
    else 0
  have hprefix : ∀ (k : ℕ) (hk : k ≤ a),
      mottonenCircuitMatrix (mottonenPrepPrefix ψ k hk) *ᵥ Pi.single 0 1 = stateAt k hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      ext j
      simp only [mottonenPrepPrefix, mottonenCircuitMatrix, Matrix.one_mulVec, stateAt, pow_zero]
      by_cases hj : j = 0
      · subst hj
        have hsq : mottonenTreeNormSq ψ 0 hk 0 = 1 := by
          unfold mottonenTreeNormSq
          simpa [Nat.sub_zero, pow_zero, mul_one, zero_add] using hnorm
        simp [hsq]
      · have hnot : ¬(j.val < 1) := by
          intro hlt
          have h0 : (0 : Fin (2 ^ a)).val = 0 := rfl
          exact hj (Fin.ext (by omega))
        simp [hj, hnot]
    | succ k ih =>
      intro hk
      rw [mottonenPrepPrefix, mottonenCircuitMatrix_append, ← Matrix.mulVec_mulVec,
        ih (by omega), ucRy_matrix]
      ext i
      rw [Matrix.mulVec, dotProduct]
      let t : Fin a := ⟨k, hk⟩
      have hpair :
          (∑ j : Fin (2 ^ a), ucRyMatrix k t (mottonenLayerAngles ψ k hk) i j *
            stateAt k (by omega) j) =
          ucRyMatrix k t (mottonenLayerAngles ψ k hk) i i * stateAt k (by omega) i +
          ucRyMatrix k t (mottonenLayerAngles ψ k hk) i (flipBit t i) *
            stateAt k (by omega) (flipBit t i) := by
        rw [← Finset.sum_subset (s₁ := {i, flipBit t i}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (flipBit_ne_self t i).symm]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h1 : i ≠ j := Ne.symm hj.1
          have h2 : i ≠ flipBit t j := fun h ↦ hj.2 ((flipBit_eq_iff t j i).mp h.symm)
          simp [ucRyMatrix, h1, h2]
      rw [hpair]
      have hcs : ∀ (c : Fin (2 ^ k)),
          let nP := Real.sqrt (mottonenTreeNormSq ψ k (by omega) c)
          let nL := Real.sqrt (mottonenTreeNormSq ψ (k + 1) hk
            ⟨c.val, lt_trans c.isLt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))⟩)
          let nR := Real.sqrt (mottonenTreeNormSq ψ (k + 1) hk
            ⟨c.val + 2 ^ k, by
              have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
              have := c.isLt; omega⟩)
          Real.cos (mottonenLayerAngles ψ k hk c / 2) * nP = nL ∧
          Real.sin (mottonenLayerAngles ψ k hk c / 2) * nP = nR := by
        intro c
        dsimp only [mottonenLayerAngles]
        set sP := mottonenTreeNormSq ψ k (by omega) c
        set sL := mottonenTreeNormSq ψ (k + 1) hk
          ⟨c.val, lt_trans c.isLt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))⟩
        set sR := mottonenTreeNormSq ψ (k + 1) hk
          ⟨c.val + 2 ^ k, by
            have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
            have := c.isLt; omega⟩
        have hsP : sP = sL + sR := mottonenTreeNormSq_split ψ hk c
        have hsL_nn : 0 ≤ sL := mottonenTreeNormSq_nonneg _ _ _ _
        have hsR_nn : 0 ≤ sR := mottonenTreeNormSq_nonneg _ _ _ _
        have hsP_nn : 0 ≤ sP := by linarith
        by_cases hz : Real.sqrt sP = 0
        · have hsP0 : sP = 0 := (Real.sqrt_eq_zero hsP_nn).mp hz
          have hsL0 : sL = 0 := by linarith
          have hsR0 : sR = 0 := by linarith
          simp [hz, hsL0, hsR0]
        · have hP_pos : 0 < Real.sqrt sP := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
          have hL_le : Real.sqrt sL ≤ Real.sqrt sP := Real.sqrt_le_sqrt (by linarith)
          have hdiv_mem : Real.sqrt sL / Real.sqrt sP ∈ Set.Icc (-1 : ℝ) 1 :=
            ⟨by linarith [div_nonneg (Real.sqrt_nonneg sL) hP_pos.le],
              (div_le_one hP_pos).mpr hL_le⟩
          have hhalf : 2 * Real.arccos (Real.sqrt sL / Real.sqrt sP) / 2 =
              Real.arccos (Real.sqrt sL / Real.sqrt sP) := by ring
          simp only [hz, ↓reduceIte, hhalf, Real.cos_arccos hdiv_mem.1 hdiv_mem.2,
            Real.sin_arccos]
          constructor
          · exact div_mul_cancel₀ _ hz
          · have hrad : 1 - (Real.sqrt sL / Real.sqrt sP) ^ 2 = sR / sP := by
              have hsP_pos : 0 < sP := by nlinarith [Real.sq_sqrt hsP_nn]
              rw [div_pow, Real.sq_sqrt hsL_nn, Real.sq_sqrt hsP_nn]
              field_simp [hsP_pos.ne']
              linarith
            rw [hrad, Real.sqrt_div hsR_nn, div_mul_cancel₀ _ hz]
      by_cases hi1 : i.val < 2 ^ k
      · have hflip_val : (flipBit t i).val = i.val + 2 ^ k := xor_two_pow_eq_add hi1
        have hflip_nlt : ¬((flipBit t i).val < 2 ^ k) := by omega
        have hi2 : i.val < 2 ^ (k + 1) :=
          lt_trans hi1 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))
        have hmod : i.val % 2 ^ k = i.val := Nat.mod_eq_of_lt hi1
        have hidx : (⟨i.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k)) = ⟨i.val, hi1⟩ :=
          Fin.ext hmod
        simp only [stateAt, hi1, hflip_nlt, hi2, ↓reduceDIte, mul_zero, add_zero,
          ucRyMatrix, Matrix.of_apply, ↓reduceIte, hidx]
        exact_mod_cast (hcs ⟨i.val, hi1⟩).1
      · by_cases hi2 : i.val < 2 ^ (k + 1)
        · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          have hc_lt : i.val - 2 ^ k < 2 ^ k := by omega
          let c : Fin (2 ^ k) := ⟨i.val - 2 ^ k, hc_lt⟩
          let cFull : Fin (2 ^ a) :=
            ⟨c.val, lt_trans hc_lt (Nat.pow_lt_pow_right (by omega) (by omega))⟩
          have hx : (flipBit t cFull).val = i.val := by
            have h1 : (flipBit t cFull).val = c.val ^^^ 2 ^ k := rfl
            rw [h1, xor_two_pow_eq_add hc_lt]
            omega
          have hflip_eq : flipBit t i = cFull :=
            ((flipBit_eq_iff t cFull i).mp (Fin.ext hx)).symm
          have hflip_lt : (flipBit t i).val < 2 ^ k := by rw [hflip_eq]; exact hc_lt
          have hne := flipBit_ne_self t i
          have htb : (flipBit t i).val.testBit t.val = false := by
            rw [hflip_eq]; exact Nat.testBit_lt_two_pow hc_lt
          have hmod : (flipBit t i).val % 2 ^ k = c.val := by
            rw [hflip_eq]; exact Nat.mod_eq_of_lt hc_lt
          have hidx : (⟨(flipBit t i).val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k)) =
              c := Fin.ext hmod
          have hfi : (⟨(flipBit t i).val, hflip_lt⟩ : Fin (2 ^ k)) = c :=
            Fin.ext (by simp [hflip_eq, cFull])
          have hci : (⟨c.val + 2 ^ k, by
              have hpow' : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
              have := c.isLt; omega⟩ : Fin (2 ^ (k + 1))) = ⟨i.val, hi2⟩ := by
            ext; dsimp only [c]; omega
          simp only [stateAt, hi1, hi2, hflip_lt, ↓reduceDIte, mul_zero, zero_add,
            ucRyMatrix, Matrix.of_apply, hne.symm, ↓reduceIte, flipBit_involutive,
            htb, Bool.false_eq_true, hidx, hfi]
          rw [← hci]
          exact_mod_cast (hcs c).2
        · have hflip_nlt : ¬((flipBit t i).val < 2 ^ k) := by
            intro hlt
            have hx : (flipBit t (flipBit t i)).val = (flipBit t i).val + 2 ^ k :=
              xor_two_pow_eq_add hlt
            rw [flipBit_involutive] at hx
            have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
            omega
          simp [stateAt, hi1, hi2, hflip_nlt]
  rw [mottonenPrep, hprefix a le_rfl]
  ext j
  simp only [stateAt, j.isLt, ↓reduceDIte]
  have hsq : mottonenTreeNormSq ψ a le_rfl j = (ψ j) ^ 2 := by
    unfold mottonenTreeNormSq
    have hcard : a - a = 0 := Nat.sub_self a
    have hsum : (∑ s : Fin (2 ^ (a - a)),
        (ψ ⟨j.val + s.val * 2 ^ a, by
          have hj := j.isLt
          have hs := s.isLt
          have hpow : 2 ^ (a - a) * 2 ^ a = 2 ^ a := by rw [Nat.sub_self, pow_zero, one_mul]
          have hmul : (s.val + 1) * 2 ^ a ≤ 2 ^ (a - a) * 2 ^ a := Nat.mul_le_mul_right _ hs
          nlinarith⟩) ^ 2) = (ψ j) ^ 2 := by
      have hs0 : ∀ s : Fin (2 ^ (a - a)), s.val = 0 := fun s ↦ by
        have h1 : s.val < 1 := by simpa [Nat.sub_self] using s.isLt
        omega
      have huniq : (Finset.univ : Finset (Fin (2 ^ (a - a)))) =
          {⟨0, by rw [hcard, pow_zero]; omega⟩} := by
        ext s; simp [Fin.ext_iff, hs0 s]
      rw [huniq, Finset.sum_singleton]
      simp
    exact hsum
  rw [hsq, Real.sqrt_sq (hnn j)]

end MottonenTree

end Papers.arxiv_2509_16777
