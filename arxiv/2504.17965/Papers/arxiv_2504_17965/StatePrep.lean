module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Marvin Schwiering,
   "Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of
   permutations", arXiv:2504.17965, https://arxiv.org/abs/2504.17965. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17965.Binary
public import Papers.arxiv_2504_17965.Schedule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Superposition State-Preparation Subroutines `U_i` and `V_i`

This module constructs and verifies the two uniform-superposition quantum subroutines used in
Lennart Binkowski and Marvin Schwiering, *"Quantum Fisher-Yates shuffle: Unifying methods for
generating uniform superpositions of permutations"* (`arXiv:2504.17965`):

1. `shuklaVedulaSchedule i` (`U_i`, `main.tex:371-373, 585-603`): an ancilla-free
   `CircuitSchedule (numBits i)` preparing the uniform superposition
   `(1 / √(i + 1)) ∑_{j=0}^{i} |j⟩` on `|i|_bin` qubits using only `H`, `RY`, `CRY`, and
   zero-controlled `CH` gates, following Shukla & Vedula (2024).
2. `oneHotPrepSchedule i` (`V_i`, `main.tex:692-693`): an `i`-qubit circuit preparing the uniform
   superposition `(1 / √(i + 1)) (|0…0⟩ + ∑_{j=0}^{i-1} |e_j⟩)` of the all-zero state and all
   `i` Hamming-weight-one basis states using `1` `RY`, `i - 1` `CRY`, and `i - 1` `CX` gates.

## Main definitions

* `Papers.arxiv_2504_17965.ryAngle`: rotation angle `2 arccos √(a / (a + b))`.
* `Papers.arxiv_2504_17965.shuklaVedulaSchedule`: explicit Shukla-Vedula schedule `U_i`.
* `Papers.arxiv_2504_17965.oneHotBits`: `i`-qubit one-hot basis bitstring `|e_j⟩`.
* `Papers.arxiv_2504_17965.oneHotPrepSchedule`: explicit one-hot preparation schedule `V_i`.

## Main results

* `Papers.arxiv_2504_17965.shuklaVedula_correct`: `U_i |0⟩ = (1 / √(i + 1)) ∑_{j=0}^i |j⟩`.
* `Papers.arxiv_2504_17965.shuklaVedula_gateCount_pow_two`,
  `Papers.arxiv_2504_17965.shuklaVedula_cycleCount_pow_two`: exact counts when `i + 1 = 2^r`
  (`main.tex:588`).
* `Papers.arxiv_2504_17965.shuklaVedula_gateCount_non_pow_two`,
  `Papers.arxiv_2504_17965.shuklaVedula_cycleCount_non_pow_two`: exact gate and cycle counts
  in the non-power-of-two case (with repaired `Δ(i+1) - 2` `CRY` count and `s_0, …, s_{Δ-1}`
  indexing).
* `Papers.arxiv_2504_17965.oneHotPrep_correct`,
  `Papers.arxiv_2504_17965.oneHotPrep_gateCount`,
  `Papers.arxiv_2504_17965.oneHotPrep_cycleCount`: correctness and `O(i)` complexity of `V_i`.
-/

public section

namespace Papers.arxiv_2504_17965

open Cslib.Quantum Finset

/-! ### Rotation angle helper `ryAngle` -/

/-- Rotation angle `2 arccos √(a / (a + b))` so that
`RY(θ) |0⟩ = √(a/(a+b)) |0⟩ + √(b/(a+b)) |1⟩`. -/
noncomputable def ryAngle (a b : ℝ) : ℝ :=
  2 * Real.arccos (Real.sqrt (a / (a + b)))

/-- `cos (ryAngle a b / 2) = √(a / (a + b))` for `b ≥ 0` with `a + b > 0`. -/
theorem cos_ryAngle_div_two {a b : ℝ} (hb : 0 ≤ b) (hab : 0 < a + b) :
    Real.cos (ryAngle a b / 2) = Real.sqrt (a / (a + b)) := by
  have hle : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have h1 : Real.sqrt (a / (a + b)) ≤ 1 := Real.sqrt_le_one.mpr hle
  have h0 : 0 ≤ Real.sqrt (a / (a + b)) := Real.sqrt_nonneg _
  rw [ryAngle, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact Real.cos_arccos (by linarith) h1

/-- `sin (ryAngle a b / 2) = √(b / (a + b))` for `a ≥ 0` with `a + b > 0`. -/
theorem sin_ryAngle_div_two {a b : ℝ} (ha : 0 ≤ a) (hab : 0 < a + b) :
    Real.sin (ryAngle a b / 2) = Real.sqrt (b / (a + b)) := by
  rw [ryAngle, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_arccos]
  congr 1
  have hdiv_nn : 0 ≤ a / (a + b) := div_nonneg ha (le_of_lt hab)
  rw [Real.sq_sqrt hdiv_nn]
  field_simp [ne_of_gt hab]
  ring

/-! ### Binary arithmetic helpers for bit-aligned intervals -/

/-- Adding `2 ^ b` when bit `b` of `base` is `false` sets bit `b` to `true` and leaves all other
bits unchanged. -/
theorem testBit_add_two_pow_of_false {base b j : ℕ} (hfalse : base.testBit b = false) :
    (base + 2 ^ b).testBit j = if j = b then true else base.testBit j := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have heven : (base / 2 ^ b) % 2 = 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at hfalse
    have hlt : (base / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hne : (base / 2 ^ b) % 2 ≠ 1 := by
      intro h1; rw [h1] at hfalse; exact Bool.false_ne_true hfalse.symm
    omega
  by_cases hjb : j < b
  · have hne : j ≠ b := Nat.ne_of_lt hjb
    rw [ite_eq_right hne]
    have hdvd : 2 ^ (j + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
    have hmod : (base + 2 ^ b) % 2 ^ (j + 1) = base % 2 ^ (j + 1) := by
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, Nat.add_mul_mod_self_left]
    have h1 : (base + 2 ^ b).testBit j = ((base + 2 ^ b) % 2 ^ (j + 1)).testBit j := by
      rw [Nat.testBit_mod_two_pow]; simp
    have h2 : base.testBit j = (base % 2 ^ (j + 1)).testBit j := by
      rw [Nat.testBit_mod_two_pow]; simp
    rw [h1, h2, hmod]
  · by_cases heq : j = b
    · subst heq
      rw [ite_eq_left rfl, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm,
        Nat.and_one_is_mod]
      have hdiv : (base + 2 ^ j) / 2 ^ j = base / 2 ^ j + 1 := Nat.add_div_right base hpos
      rw [hdiv]
      have : (base / 2 ^ j + 1) % 2 = 1 := by omega
      simp [this]
    · have hgt : b < j := by omega
      rw [ite_eq_right heq]
      obtain ⟨d, hd⟩ : ∃ d, j = b + 1 + d := ⟨j - b - 1, by omega⟩
      subst hd
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (b + 1 + d) = (2 ^ b * 2) * 2 ^ d := by
        rw [pow_add, pow_add, pow_one]
      have hdiv_eq : (base + 2 ^ b) / (2 ^ b * 2) = base / (2 ^ b * 2) := by
        rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right base hpos]
        omega
      rw [hpow, ← Nat.div_div_eq_div_mul (base + 2 ^ b), ← Nat.div_div_eq_div_mul base, hdiv_eq]

/-- `natToBits` version of `testBit_add_two_pow_of_false`. -/
theorem natToBits_add_two_pow_of_false {w base b : ℕ} (hbw : b < w)
    (hfalse : base.testBit b = false) :
    natToBits w (base + 2 ^ b) = Function.update (natToBits w base) ⟨b, hbw⟩ true := by
  funext j
  simp only [natToBits_testBit, testBit_add_two_pow_of_false hfalse, Function.update_apply]
  refine if_congr ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩ rfl rfl

/-- If `2 ^ b ∣ base` and `r < 2 ^ b`, then `(base + r).testBit j` equals `r.testBit j` for
`j < b` and `base.testBit j` for `j ≥ b`. -/
theorem testBit_add_of_dvd {b base r j : ℕ} (hdvd : 2 ^ b ∣ base) (hr : r < 2 ^ b) :
    (base + r).testBit j = if j < b then r.testBit j else base.testBit j := by
  obtain ⟨q, rfl⟩ := hdvd
  by_cases hjb : j < b
  · rw [ite_eq_left hjb]
    have hdvd' : 2 ^ (j + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨t, ht⟩ := hdvd'
    have hmod : (2 ^ b * q + r) % 2 ^ (j + 1) = r % 2 ^ (j + 1) := by
      rw [ht, mul_assoc, Nat.mul_add_mod]
    have h1 : (2 ^ b * q + r).testBit j = ((2 ^ b * q + r) % 2 ^ (j + 1)).testBit j := by
      rw [Nat.testBit_mod_two_pow]; simp
    have h2 : r.testBit j = (r % 2 ^ (j + 1)).testBit j := by
      rw [Nat.testBit_mod_two_pow]; simp
    rw [h1, h2, hmod]
  · rw [ite_eq_right hjb]
    obtain ⟨d, hd⟩ : ∃ d, j = b + d := ⟨j - b, by omega⟩
    subst hd
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_add,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have h1 : (2 ^ b * q + r) / 2 ^ b = q := by
      rw [Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hr, add_zero]
    have h2 : (2 ^ b * q) / 2 ^ b = q := Nat.mul_div_right q (Nat.two_pow_pos b)
    rw [h1, h2]

/-- If `2 ^ b ∣ base`, then `base.testBit j = false` for all `j < b`. -/
theorem testBit_eq_false_of_dvd {b base j : ℕ} (hdvd : 2 ^ b ∣ base) (hjb : j < b) :
    base.testBit j = false := by
  have h := testBit_add_of_dvd hdvd (r := 0) (Nat.two_pow_pos b) (j := j)
  simpa [hjb] using h

/-! ### Parallel Hadamard prefix layer `H^{⊗ b}` -/

/-- Parallel Hadamard gates on qubits `0, …, b - 1` of a `w`-qubit register (`b ≤ w`). -/
def hadamardPrefixSchedule (w b : ℕ) (hb : b ≤ w) : CircuitSchedule w :=
  CircuitSchedule.par
    ((List.finRange b).map fun k ↦ CircuitSchedule.single (.h ⟨k.val, by omega⟩))

/-- `hadamardPrefixSchedule` is valid (all `H` gates act on distinct qubits). -/
theorem hadamardPrefixSchedule_isValid (w b : ℕ) (hb : b ≤ w) :
    (hadamardPrefixSchedule w b hb).IsValid := by
  rw [hadamardPrefixSchedule, CircuitSchedule.isValid_par_iff]
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    exact CircuitSchedule.isValid_single _
  · rw [List.pairwise_map]
    refine (List.nodup_finRange b).imp ?_
    intro a c hac
    simp only [CircuitSchedule.wiresFinset_single, PrimitiveOp.wiresFinset_h,
      Finset.disjoint_singleton]
    intro heq
    have hval : a.val = c.val := congrArg (Fin.val (n := w)) heq
    exact hac (Fin.ext hval)

/-- Gate count of `hadamardPrefixSchedule w b hb`: `b * gc.h`. -/
theorem hadamardPrefixSchedule_gateCount (gc : GateCosts) (w b : ℕ) (hb : b ≤ w) :
    (hadamardPrefixSchedule w b hb).gateCount gc = b * gc.h := by
  simp only [hadamardPrefixSchedule, CircuitSchedule.gateCount_par, List.map_map]
  have hconst :
      (List.finRange b).map
        (CircuitSchedule.gateCount gc ∘
          fun k : Fin b ↦ CircuitSchedule.single (.h ⟨k.val, lt_of_lt_of_le k.isLt hb⟩)) =
      List.replicate b gc.h := by
    refine List.ext_getElem (by simp) ?_
    intro i hi1 hi2
    simp
  rw [hconst, List.sum_replicate, smul_eq_mul]

/-- Cycle count of `hadamardPrefixSchedule w b hb`: `min 1 b * gc.h`. -/
theorem hadamardPrefixSchedule_cycleCount (gc : GateCosts) (w b : ℕ) (hb : b ≤ w) :
    (hadamardPrefixSchedule w b hb).cycleCount gc = min 1 b * gc.h := by
  have hfold : ∀ (l : List (CircuitSchedule w)),
      (∀ s ∈ l, s.cycleCount gc = gc.h) →
      l.foldr (fun s acc ↦ max (s.cycleCount gc) acc) 0 = if l = [] then 0 else gc.h := by
    intro l hl
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldr_cons, List.cons_ne_nil, ↓reduceIte]
      rw [hl a List.mem_cons_self, ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)]
      split_ifs <;> simp
  simp only [hadamardPrefixSchedule, CircuitSchedule.cycleCount_par]
  rw [hfold]
  · cases b with
    | zero => simp
    | succ k => simp
  · intro s hs
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    simp

/-- Action of `hadamardPrefixSchedule w b hb` on `|base⟩` when `2 ^ b ∣ base`. -/
theorem eval_hadamardPrefixSchedule {w b base : ℕ} (hb : b ≤ w) (hdvd : 2 ^ b ∣ base) :
    (hadamardPrefixSchedule w b hb).toCircuit.eval (ket (natToBits w base)) =
      (((Real.sqrt ((2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ r : Fin (2 ^ b), ket (natToBits w (base + r.val)) := by
  induction b generalizing base with
  | zero =>
    simp [hadamardPrefixSchedule]
  | succ b ih =>
    have hsplit :
        (hadamardPrefixSchedule w (b + 1) hb).toCircuit =
          (hadamardPrefixSchedule w b (by omega)).toCircuit ++
            [⟨1, Gate.hadamard, singleEmb ⟨b, by omega⟩⟩] := by
      simp only [hadamardPrefixSchedule, CircuitSchedule.toCircuit_par, List.flatMap_map,
        List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, CircuitSchedule.toCircuit_single, PrimitiveOp.toPlacedGate_h]
      congr 1
    have hdvd_b : 2 ^ b ∣ base := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ b)) hdvd
    rw [hsplit, Circuit.eval_append, ih (by omega) hdvd_b]
    simp only [Circuit.eval_cons, Circuit.eval_nil, map_smul, map_sum]
    have hbit : ∀ r : Fin (2 ^ b), (base + r.val).testBit b = false := by
      intro r
      rw [testBit_add_of_dvd hdvd_b r.isLt, ite_eq_right (Nat.lt_irrefl b)]
      exact testBit_eq_false_of_dvd hdvd (Nat.lt_succ_self b)
    have hstep : ∀ r : Fin (2 ^ b),
        (⟨1, Gate.hadamard, singleEmb ⟨b, by omega⟩⟩ : PlacedGate w).eval
          (ket (natToBits w (base + r.val))) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket (natToBits w (base + r.val)) + ket (natToBits w (base + r.val + 2 ^ b))) := by
      intro r
      rw [eval_placedHadamard_ket]
      have hfalse : natToBits w (base + r.val) ⟨b, by omega⟩ = false := hbit r
      have hupd0 : Function.update (natToBits w (base + r.val)) ⟨b, by omega⟩ false =
          natToBits w (base + r.val) := by
        funext j; by_cases hj : j = ⟨b, by omega⟩ <;> simp [hj, hfalse]
      have hupd1 : Function.update (natToBits w (base + r.val)) ⟨b, by omega⟩ true =
          natToBits w (base + r.val + 2 ^ b) :=
        (natToBits_add_two_pow_of_false (by omega) (hbit r)).symm
      rw [hfalse, hupd0, hupd1]
      simp [smul_add]
    simp_rw [hstep, ← Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
    have hcoeff :
        (((Real.sqrt ((2 ^ b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt ((2 ^ (b + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
      norm_cast
      rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
      congr 2
      push_cast
      ring
    rw [hcoeff]
    congr 1
    let e : Fin (2 ^ b) ⊕ Fin (2 ^ b) ≃ Fin (2 ^ (b + 1)) :=
      { toFun := Sum.elim
          (fun r ↦ ⟨r.val, by have := r.isLt; have := pow_succ 2 b; omega⟩)
          (fun r ↦ ⟨r.val + 2 ^ b, by have := r.isLt; have := pow_succ 2 b; omega⟩)
        invFun := fun m ↦
          if h : m.val < 2 ^ b then Sum.inl ⟨m.val, h⟩
          else Sum.inr ⟨m.val - 2 ^ b, by have := m.isLt; have := pow_succ 2 b; omega⟩
        left_inv := fun s ↦ by
          cases s with
          | inl r => simp [r.isLt]
          | inr r =>
            have hnot : ¬(r.val + 2 ^ b < 2 ^ b) := by omega
            simp [hnot]
        right_inv := fun m ↦ by
          by_cases h : m.val < 2 ^ b
          · simp [h]
          · ext; simp [h]; omega }
    have hsum :
        (∑ x : Fin (2 ^ b), ket (natToBits w (base + x.val))) +
          (∑ x : Fin (2 ^ b), ket (natToBits w (base + x.val + 2 ^ b))) =
        ∑ s : Fin (2 ^ b) ⊕ Fin (2 ^ b), ket (natToBits w (base + (e s).val)) := by
      rw [Fintype.sum_sum_type]
      simp [e, Nat.add_assoc]
    rw [hsum]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-! ### Zero-controlled Hadamard range `C_0(H)` on `[lo, hi)` -/

/-- Sequential zero-controlled Hadamard gates controlled on qubit `hi = false`, targeting qubits
`lo, lo + 1, …, hi - 1` (`lo ≤ hi < w`). -/
def ctrlZeroHadamardRangeSchedule (w lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < w) :
    CircuitSchedule w :=
  CircuitSchedule.ofList
    ((List.finRange (hi - lo)).map fun d ↦
      CircuitSchedule.single
        (.chZero ⟨hi, hhi⟩ ⟨lo + d.val, by omega⟩ (by
          intro h; have := congrArg Fin.val h; simp at this; omega)))

/-- `ctrlZeroHadamardRangeSchedule` is valid. -/
theorem ctrlZeroHadamardRangeSchedule_isValid (w lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < w) :
    (ctrlZeroHadamardRangeSchedule w lo hi hlo hhi).IsValid := by
  refine CircuitSchedule.isValid_ofList fun s hs ↦ ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
  exact CircuitSchedule.isValid_single _

/-- Gate count of `ctrlZeroHadamardRangeSchedule`: `(hi - lo) * gc.ch`. -/
theorem ctrlZeroHadamardRangeSchedule_gateCount (gc : GateCosts) (w lo hi : ℕ)
    (hlo : lo ≤ hi) (hhi : hi < w) :
    (ctrlZeroHadamardRangeSchedule w lo hi hlo hhi).gateCount gc = (hi - lo) * gc.ch := by
  rw [ctrlZeroHadamardRangeSchedule, CircuitSchedule.gateCount_ofList, List.map_map]
  simp only [Function.comp_def, CircuitSchedule.gateCount_single, PrimitiveOp.cost_chZero,
    List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]

/-- Cycle count of `ctrlZeroHadamardRangeSchedule`: `(hi - lo) * gc.ch`. -/
theorem ctrlZeroHadamardRangeSchedule_cycleCount (gc : GateCosts) (w lo hi : ℕ)
    (hlo : lo ≤ hi) (hhi : hi < w) :
    (ctrlZeroHadamardRangeSchedule w lo hi hlo hhi).cycleCount gc = (hi - lo) * gc.ch := by
  rw [ctrlZeroHadamardRangeSchedule, CircuitSchedule.cycleCount_ofList, List.map_map]
  simp only [Function.comp_def, CircuitSchedule.cycleCount_single, PrimitiveOp.cost_chZero,
    List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]

/-- When control qubit `hi` is `true`, `ctrlZeroHadamardRangeSchedule` acts as the identity. -/
theorem eval_ctrlZeroHadamardRange_of_true {w lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < w)
    (x : Fin w → Bool) (hx : x ⟨hi, hhi⟩ = true) :
    (ctrlZeroHadamardRangeSchedule w lo hi hlo hhi).toCircuit.eval (ket x) = ket x := by
  rw [ctrlZeroHadamardRangeSchedule, CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  have haux : ∀ (l : List (Fin (hi - lo))),
      Circuit.eval (l.flatMap fun d ↦
        [PrimitiveOp.toPlacedGate (.chZero ⟨hi, hhi⟩ ⟨lo + d.val, by omega⟩ (by
          intro h; have := congrArg Fin.val h; simp at this; omega))]) (ket x) = ket x := by
    intro l
    induction l with
    | nil => simp
    | cons d rest ih =>
      simp only [List.flatMap_cons, List.singleton_append, Circuit.eval_cons,
        PrimitiveOp.toPlacedGate_chZero]
      rw [eval_placedCtrlZero_ket, hx]
      simpa using ih
  simpa only [Function.comp_def, CircuitSchedule.toCircuit_single] using
    haux (List.finRange (hi - lo))

/-- When control qubit `hi` is `false` and `2 ^ hi ∣ base`, `ctrlZeroHadamardRangeSchedule`
expands the uniform sum over `[base, base + 2^lo)` to `[base, base + 2^hi)`. -/
theorem eval_ctrlZeroHadamardRange_sum {w lo hi base : ℕ} (hlo : lo ≤ hi) (hhi : hi < w)
    (hctrl : base.testBit hi = false) (hdvd : 2 ^ hi ∣ base) :
    (ctrlZeroHadamardRangeSchedule w lo hi hlo hhi).toCircuit.eval
        (∑ r : Fin (2 ^ lo), ket (natToBits w (base + r.val))) =
      (((Real.sqrt ((2 ^ (hi - lo) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ r : Fin (2 ^ hi), ket (natToBits w (base + r.val)) := by
  obtain ⟨k, hk⟩ : ∃ k, hi = lo + k := ⟨hi - lo, by omega⟩
  subst hk
  have hsub : lo + k - lo = k := by omega
  have hgen : ∀ (m : ℕ) (hm : m ≤ k),
      Circuit.eval ((List.finRange m).flatMap fun d ↦
        [PrimitiveOp.toPlacedGate (.chZero ⟨lo + k, hhi⟩ ⟨lo + d.val, by omega⟩ (by
          intro h; have := congrArg Fin.val h; simp at this; omega))])
        (∑ r : Fin (2 ^ lo), ket (natToBits w (base + r.val))) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ r : Fin (2 ^ (lo + m)), ket (natToBits w (base + r.val)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange m).map Fin.castSucc).flatMap (fun d : Fin (m + 1) ↦
            [PrimitiveOp.toPlacedGate (.chZero ⟨lo + k, hhi⟩ ⟨lo + d.val, by omega⟩ (by
              intro h; have := congrArg Fin.val h; simp at this; omega))]) =
          (List.finRange m).flatMap (fun d : Fin m ↦
            [PrimitiveOp.toPlacedGate (.chZero ⟨lo + k, hhi⟩ ⟨lo + d.val, by omega⟩ (by
              intro h; have := congrArg Fin.val h; simp at this; omega))]) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      simp only [Circuit.eval_cons, Circuit.eval_nil, PrimitiveOp.toPlacedGate_chZero,
        Fin.val_last, map_smul, map_sum]
      have hdvd_m : 2 ^ (lo + m) ∣ base := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd
      have hstep : ∀ r : Fin (2 ^ (lo + m)),
          (⟨2, ctrlZeroGate Gate.hadamard, pairEmb ⟨lo + k, hhi⟩ ⟨lo + m, by omega⟩ (by
            intro h; have := congrArg Fin.val h; simp at this; omega)⟩ : PlacedGate w).eval
            (ket (natToBits w (base + r.val))) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (ket (natToBits w (base + r.val)) +
              ket (natToBits w (base + r.val + 2 ^ (lo + m)))) := by
        intro r
        rw [eval_placedCtrlZero_ket]
        have hcf : natToBits w (base + r.val) ⟨lo + k, hhi⟩ = false := by
          simp only [natToBits_testBit]
          rw [testBit_add_of_dvd hdvd_m r.isLt, ite_eq_right (by omega)]
          exact hctrl
        have htf : (base + r.val).testBit (lo + m) = false := by
          rw [testBit_add_of_dvd hdvd_m r.isLt, ite_eq_right (Nat.lt_irrefl _)]
          exact testBit_eq_false_of_dvd hdvd (by omega)
        have htf' : natToBits w (base + r.val) ⟨lo + m, by omega⟩ = false := htf
        have hupd0 : Function.update (natToBits w (base + r.val)) ⟨lo + m, by omega⟩ false =
            natToBits w (base + r.val) := by
          funext j; by_cases hj : j = ⟨lo + m, by omega⟩ <;> simp [hj, htf']
        have hupd1 : Function.update (natToBits w (base + r.val)) ⟨lo + m, by omega⟩ true =
            natToBits w (base + r.val + 2 ^ (lo + m)) :=
          (natToBits_add_two_pow_of_false (by omega) htf).symm
        rw [hcf, htf', Gate.hadamard_apply, Gate.hadamard_apply, hupd0, hupd1]
        simp [smul_add]
      simp_rw [hstep, ← Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
      have hcoeff :
          (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
            (((Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
        norm_cast
        rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
        congr 2
        push_cast
        ring
      rw [hcoeff]
      congr 1
      let e : Fin (2 ^ (lo + m)) ⊕ Fin (2 ^ (lo + m)) ≃ Fin (2 ^ (lo + (m + 1))) :=
        { toFun := Sum.elim
            (fun r ↦ ⟨r.val, by
              have := r.isLt
              have : 2 ^ (lo + (m + 1)) = 2 ^ (lo + m) * 2 := by rw [← Nat.add_assoc, pow_succ]
              omega⟩)
            (fun r ↦ ⟨r.val + 2 ^ (lo + m), by
              have := r.isLt
              have : 2 ^ (lo + (m + 1)) = 2 ^ (lo + m) * 2 := by rw [← Nat.add_assoc, pow_succ]
              omega⟩)
          invFun := fun r ↦
            if h : r.val < 2 ^ (lo + m) then Sum.inl ⟨r.val, h⟩
            else Sum.inr ⟨r.val - 2 ^ (lo + m), by
              have := r.isLt
              have : 2 ^ (lo + (m + 1)) = 2 ^ (lo + m) * 2 := by rw [← Nat.add_assoc, pow_succ]
              omega⟩
          left_inv := fun s ↦ by
            cases s with
            | inl r => simp [r.isLt]
            | inr r =>
              have hnot : ¬(r.val + 2 ^ (lo + m) < 2 ^ (lo + m)) := by omega
              simp [hnot]
          right_inv := fun r ↦ by
            by_cases h : r.val < 2 ^ (lo + m)
            · simp [h]
            · ext; simp [h]; omega }
      have hsum :
          (∑ x : Fin (2 ^ (lo + m)), ket (natToBits w (base + x.val))) +
            (∑ x : Fin (2 ^ (lo + m)), ket (natToBits w (base + x.val + 2 ^ (lo + m)))) =
          ∑ s : Fin (2 ^ (lo + m)) ⊕ Fin (2 ^ (lo + m)),
            ket (natToBits w (base + (e s).val)) := by
        rw [Fintype.sum_sum_type]
        simp [e, Nat.add_assoc]
      rw [hsum]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hmain := hgen k (le_refl k)
  rw [ctrlZeroHadamardRangeSchedule, CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  simp only [CircuitSchedule.toCircuit_single]
  have hfin : ∀ (n m : ℕ) (hnm : n = m)
      (f : ∀ d < n, Circuit w) (g : ∀ d < m, Circuit w),
      (∀ d (hd : d < n), f d hd = g d (hnm ▸ hd)) →
      (List.finRange n).flatMap (fun d ↦ f d.val d.isLt) =
        (List.finRange m).flatMap (fun d ↦ g d.val d.isLt) := by
    rintro n _ rfl f g hfg
    exact List.flatMap_congr fun d _ ↦ hfg d.val d.isLt
  have hcast :
      ((List.finRange (lo + k - lo)).flatMap fun d ↦
        [PrimitiveOp.toPlacedGate (.chZero ⟨lo + k, hhi⟩ ⟨lo + d.val, by omega⟩ (by
          intro h; have := congrArg Fin.val h; simp at this; omega))]) =
      ((List.finRange k).flatMap fun d ↦
        [PrimitiveOp.toPlacedGate (.chZero ⟨lo + k, hhi⟩ ⟨lo + d.val, by omega⟩ (by
          intro h; have := congrArg Fin.val h; simp at this; omega))]) :=
    hfin (lo + k - lo) k hsub
      (fun d hd ↦ [PrimitiveOp.toPlacedGate (.chZero ⟨lo + k, hhi⟩ ⟨lo + d, by omega⟩ (by
        intro h; have := congrArg Fin.val h; simp at this; omega))])
      (fun d hd ↦ [PrimitiveOp.toPlacedGate (.chZero ⟨lo + k, hhi⟩ ⟨lo + d, by omega⟩ (by
        intro h; have := congrArg Fin.val h; simp at this; omega))])
      fun _ _ ↦ rfl
  rw [hcast, hsub]
  exact hmain

/-! ### Shukla-Vedula (2024) uniform superposition circuit `U_i` -/

private theorem fin_sum_list_cons {α : Type*} {M : Type*} [AddCommMonoid M]
    (a : α) (l : List α) (f : Fin (a :: l).length → M) :
    ∑ q : Fin (a :: l).length, f q =
      f ⟨0, Nat.zero_lt_succ _⟩ + ∑ q : Fin l.length, f ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩ :=
  Fin.sum_univ_succ f

private theorem head_le_of_mem_pairwise_lt :
    ∀ (l : List ℕ) (_ : l.Pairwise (· < ·)) (hne : l ≠ []) {x : ℕ}, x ∈ l → l.head hne ≤ x
  | [], _, hne, _, _ => absurd rfl hne
  | a :: rest, hpw, _, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hpw).1 x hxt)

/-- Sum of `2 ^ b` over a list of bit positions. -/
private def powSum (l : List ℕ) : ℕ :=
  (l.map (fun b ↦ 2 ^ b)).sum

private theorem powSum_pos {l : List ℕ} (hne : l ≠ []) : 0 < powSum l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [powSum, List.map_cons, List.sum_cons]
    have := Nat.two_pow_pos a
    omega

private theorem pow_dvd_powSum {b : ℕ} :
    ∀ {l : List ℕ}, (∀ a ∈ l, b ≤ a) → 2 ^ b ∣ powSum l
  | [], _ => by simp [powSum]
  | a :: rest, h => by
    simp only [powSum, List.map_cons, List.sum_cons]
    exact dvd_add (Nat.pow_dvd_pow 2 (h a List.mem_cons_self))
      (pow_dvd_powSum fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

private theorem testBit_powSum_of_pairwise_lt :
    ∀ {l : List ℕ} (_ : l.Pairwise (· < ·)) {b : ℕ},
      (powSum l).testBit b = decide (b ∈ l)
  | [], _, b => by simp [powSum]
  | a :: rest, hpw, b => by
    obtain ⟨hlt, hrest⟩ := List.pairwise_cons.mp hpw
    have hdvd : 2 ^ (a + 1) ∣ powSum rest :=
      pow_dvd_powSum fun x hx ↦ Nat.succ_le_of_lt (hlt x hx)
    have hfalse : (powSum rest).testBit a = false :=
      testBit_eq_false_of_dvd hdvd (Nat.lt_succ_self a)
    have hps : powSum (a :: rest) = 2 ^ a + powSum rest := rfl
    rw [hps, Nat.add_comm, testBit_add_two_pow_of_false hfalse]
    by_cases hba : b = a
    · subst hba; simp
    · rw [ite_eq_right hba, testBit_powSum_of_pairwise_lt hrest]
      simp [hba]

/-- Phase 1 controlled-`RY` ladder on a strictly decreasing list of bit positions `< prev < w`. -/
private noncomputable def shuklaCtrlRotations (w prev : ℕ) (hprev : prev < w) :
    (t : List ℕ) → (∀ b ∈ t, b < prev) → t.Pairwise (· > ·) → CircuitSchedule w
  | [], _, _ => .empty
  | [_], _, _ => .empty
  | s :: s' :: rest, hlt, hpw =>
    have hs : s < prev := hlt s List.mem_cons_self
    have hne : (⟨prev, hprev⟩ : Fin w) ≠ ⟨s, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    let θ := ryAngle ((2 ^ s : ℕ) : ℝ) ((powSum (s' :: rest) : ℕ) : ℝ)
    .seq (.single (.cry θ ⟨prev, hprev⟩ ⟨s, by omega⟩ hne))
      (shuklaCtrlRotations w s (by omega) (s' :: rest)
        (List.pairwise_cons.mp hpw).1 (List.pairwise_cons.mp hpw).2)

private theorem shuklaCtrlRotations_isValid (w prev : ℕ) (hprev : prev < w) :
    ∀ (t : List ℕ) (hlt : ∀ b ∈ t, b < prev) (hpw : t.Pairwise (· > ·)),
      (shuklaCtrlRotations w prev hprev t hlt hpw).IsValid
  | [], _, _ => CircuitSchedule.isValid_empty
  | [_], _, _ => CircuitSchedule.isValid_empty
  | s :: s' :: rest, hlt, hpw => by
    rw [shuklaCtrlRotations, CircuitSchedule.isValid_seq_iff]
    exact ⟨CircuitSchedule.isValid_single _, shuklaCtrlRotations_isValid w s _ (s' :: rest) _ _⟩

private theorem shuklaCtrlRotations_gateCount (gc : GateCosts) (w prev : ℕ) (hprev : prev < w) :
    ∀ (t : List ℕ) (hlt : ∀ b ∈ t, b < prev) (hpw : t.Pairwise (· > ·)),
      (shuklaCtrlRotations w prev hprev t hlt hpw).gateCount gc = (t.length - 1) * gc.cry
  | [], _, _ => by simp [shuklaCtrlRotations]
  | [_], _, _ => by simp [shuklaCtrlRotations]
  | s :: s' :: rest, hlt, hpw => by
    simp only [shuklaCtrlRotations, CircuitSchedule.gateCount_seq, CircuitSchedule.gateCount_single,
      PrimitiveOp.cost_cry, shuklaCtrlRotations_gateCount gc w s _ (s' :: rest) _ _]
    have hlen : (s :: s' :: rest).length - 1 = 1 + ((s' :: rest).length - 1) := by simp; omega
    rw [hlen, add_mul, one_mul]

private theorem shuklaCtrlRotations_cycleCount (gc : GateCosts) (w prev : ℕ) (hprev : prev < w) :
    ∀ (t : List ℕ) (hlt : ∀ b ∈ t, b < prev) (hpw : t.Pairwise (· > ·)),
      (shuklaCtrlRotations w prev hprev t hlt hpw).cycleCount gc = (t.length - 1) * gc.cry
  | [], _, _ => by simp [shuklaCtrlRotations]
  | [_], _, _ => by simp [shuklaCtrlRotations]
  | s :: s' :: rest, hlt, hpw => by
    simp only [shuklaCtrlRotations, CircuitSchedule.cycleCount_seq,
      CircuitSchedule.cycleCount_single, PrimitiveOp.cost_cry,
      shuklaCtrlRotations_cycleCount gc w s _ (s' :: rest) _ _]
    have hlen : (s :: s' :: rest).length - 1 = 1 + ((s' :: rest).length - 1) := by simp; omega
    rw [hlen, add_mul, one_mul]

/-- When bit `prev` and all bits in `t` are `false`, `shuklaCtrlRotations` acts as the identity. -/
private theorem eval_shuklaCtrlRotations_of_false {w prev : ℕ} (hprev : prev < w) :
    ∀ (t : List ℕ) (hlt : ∀ b ∈ t, b < prev) (hpw : t.Pairwise (· > ·))
      (x : Fin w → Bool), x ⟨prev, hprev⟩ = false →
      (∀ b ∈ t, ∀ (hb : b < w), x ⟨b, hb⟩ = false) →
      (shuklaCtrlRotations w prev hprev t hlt hpw).toCircuit.eval (ket x) = ket x
  | [], _, _, x, _, _ => by simp [shuklaCtrlRotations]
  | [_], _, _, x, _, _ => by simp [shuklaCtrlRotations]
  | s :: s' :: rest, hlt, hpw, x, hxprev, hxt => by
    simp only [shuklaCtrlRotations, CircuitSchedule.toCircuit_seq, CircuitSchedule.toCircuit_single,
      Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, PrimitiveOp.toPlacedGate_cry]
    rw [eval_placedControlled_ket, hxprev]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs_lt : s < w := lt_trans (hlt s List.mem_cons_self) hprev
    exact eval_shuklaCtrlRotations_of_false hs_lt (s' :: rest) _ _ x
      (hxt s List.mem_cons_self hs_lt) (fun b hb ↦ hxt b (List.mem_cons_of_mem _ hb))

/-- Phase 1 correctness on a strictly decreasing non-empty list `t` (`< prev < w`). -/
private theorem eval_shuklaCtrlRotations {w prev : ℕ} (hprev : prev < w) :
    ∀ (t : List ℕ) (_ : t ≠ []) (hlt : ∀ b ∈ t, b < prev) (hpw : t.Pairwise (· > ·))
      (base : ℕ), base.testBit prev = true → (∀ b < prev, base.testBit b = false) →
      (shuklaCtrlRotations w prev hprev t hlt hpw).toCircuit.eval (ket (natToBits w base)) =
        ∑ q : Fin t.length,
          ((Real.sqrt (((2 ^ t[q.val] : ℕ) : ℝ) / ((powSum t : ℕ) : ℝ)) : ℝ) : ℂ) •
            ket (natToBits w (base + powSum (t.take q.val)))
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [s], _, _, _, base, _, _ => by
    simp only [shuklaCtrlRotations, CircuitSchedule.toCircuit_empty, Circuit.eval_nil,
      List.length_singleton, Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero,
      List.take_zero, powSum, List.map_nil, List.sum_nil, add_zero, List.map_cons,
      List.sum_cons]
    have hpos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
    rw [div_self (ne_of_gt hpos), Real.sqrt_one]
    simp
  | s :: s' :: rest, _, hlt, hpw, base, hprev_t, hlt_f => by
    have hs_prev : s < prev := hlt s List.mem_cons_self
    have hs_w : s < w := lt_trans hs_prev hprev
    have hpw_tail : (s' :: rest).Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    have hlt_tail : ∀ b ∈ s' :: rest, b < s := (List.pairwise_cons.mp hpw).1
    simp only [shuklaCtrlRotations, CircuitSchedule.toCircuit_seq, CircuitSchedule.toCircuit_single,
      Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, PrimitiveOp.toPlacedGate_cry]
    rw [eval_placedControlled_ket]
    have hprev_bit : natToBits w base ⟨prev, hprev⟩ = true := hprev_t
    have hs_bit : base.testBit s = false := hlt_f s hs_prev
    have hs_bit' : natToBits w base ⟨s, hs_w⟩ = false := hs_bit
    have hupd0 : Function.update (natToBits w base) ⟨s, hs_w⟩ false = natToBits w base := by
      funext j; by_cases hj : j = ⟨s, hs_w⟩ <;> simp [hj, hs_bit']
    have hupd1 : Function.update (natToBits w base) ⟨s, hs_w⟩ true =
        natToBits w (base + 2 ^ s) := (natToBits_add_two_pow_of_false hs_w hs_bit).symm
    have hsum_eq : powSum (s :: s' :: rest) = 2 ^ s + powSum (s' :: rest) := rfl
    have ha : (0 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ ((powSum (s' :: rest) : ℕ) : ℝ) := by positivity
    have hab : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) + ((powSum (s' :: rest) : ℕ) : ℝ) := by
      have : 0 < 2 ^ s := Nat.two_pow_pos s
      positivity
    rw [hprev_bit, ite_eq_left rfl, hs_bit', ryGate_apply, ryGate_apply]
    simp only [↓reduceIte, Bool.true_eq_false, hupd0, hupd1,
      cos_ryAngle_div_two hb hab, sin_ryAngle_div_two ha hab, map_add, map_smul]
    have hterm0 :
        (shuklaCtrlRotations w s hs_w (s' :: rest) hlt_tail hpw_tail).toCircuit.eval
          (ket (natToBits w base)) = ket (natToBits w base) :=
      eval_shuklaCtrlRotations_of_false hs_w (s' :: rest) hlt_tail hpw_tail (natToBits w base)
        hs_bit' (fun b hb hbw ↦ hlt_f b (lt_trans (hlt_tail b hb) hs_prev))
    have hbase2_s : (base + 2 ^ s).testBit s = true := by
      rw [testBit_add_two_pow_of_false hs_bit, ite_eq_left rfl]
    have hbase2_lt : ∀ b < s, (base + 2 ^ s).testBit b = false := by
      intro b hbs
      rw [testBit_add_two_pow_of_false hs_bit, ite_eq_right (Nat.ne_of_lt hbs)]
      exact hlt_f b (lt_trans hbs hs_prev)
    have hterm1 := eval_shuklaCtrlRotations hs_w (s' :: rest) (List.cons_ne_nil _ _)
      hlt_tail hpw_tail (base + 2 ^ s) hbase2_s hbase2_lt
    rw [hterm0, hterm1, Finset.smul_sum]
    rw [fin_sum_list_cons s (s' :: rest)]
    congr 1
    · simp [powSum]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [smul_smul]
      congr 1
      · norm_cast
        have hpos_t : (0 : ℝ) < ((powSum (s' :: rest) : ℕ) : ℝ) := by
          exact_mod_cast powSum_pos (List.cons_ne_nil s' rest)
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        rw [hsum_eq]
        have hpos_sum : (0 : ℝ) < ((2 ^ s + powSum (s' :: rest) : ℕ) : ℝ) := by positivity
        field_simp [ne_of_gt hpos_t, ne_of_gt hpos_sum]
        rfl
      · congr 2
        simp only [List.take_succ_cons, powSum, List.map_cons, List.sum_cons]
        omega

/-- Phase 2 zero-controlled Hadamard ladder on a strictly increasing list `pos` of bit positions. -/
private def shuklaCtrlHadamards (w : ℕ) :
    (pos : List ℕ) → (∀ b ∈ pos, b < w) → pos.Pairwise (· < ·) → CircuitSchedule w
  | [], _, _ => .empty
  | [_], _, _ => .empty
  | s :: s' :: rest, hlt, hpw =>
    have hs'lt : s' < w := hlt s' (List.mem_cons_of_mem _ List.mem_cons_self)
    have hss' : s < s' := (List.pairwise_cons.mp hpw).1 s' List.mem_cons_self
    .seq (ctrlZeroHadamardRangeSchedule w s s' (le_of_lt hss') hs'lt)
      (shuklaCtrlHadamards w (s' :: rest)
        (fun b hb ↦ hlt b (List.mem_cons_of_mem _ hb)) (List.pairwise_cons.mp hpw).2)

private theorem shuklaCtrlHadamards_isValid (w : ℕ) :
    ∀ (pos : List ℕ) (hlt : ∀ b ∈ pos, b < w) (hpw : pos.Pairwise (· < ·)),
      (shuklaCtrlHadamards w pos hlt hpw).IsValid
  | [], _, _ => CircuitSchedule.isValid_empty
  | [_], _, _ => CircuitSchedule.isValid_empty
  | s :: s' :: rest, hlt, hpw => by
    rw [shuklaCtrlHadamards, CircuitSchedule.isValid_seq_iff]
    exact ⟨ctrlZeroHadamardRangeSchedule_isValid w s s' _ _,
      shuklaCtrlHadamards_isValid w (s' :: rest) _ _⟩

/-- Every element of a strictly increasing list is at most its last element. -/
private theorem le_getLast_of_pairwise_lt :
    ∀ (l : List ℕ) (_ : l.Pairwise (· < ·)) (hne : l ≠ []) {y : ℕ}, y ∈ l → y ≤ l.getLast hne
  | [], _, hne, _, _ => absurd rfl hne
  | [a], _, _, y, hy => by
    simp only [List.mem_singleton] at hy
    subst hy; simp
  | a :: b :: rest, hpw, _, y, hy => by
    simp only [List.getLast_cons (List.cons_ne_nil b rest)]
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact le_of_lt ((List.pairwise_cons.mp hpw).1 _ (List.getLast_mem (List.cons_ne_nil b rest)))
    · exact le_getLast_of_pairwise_lt (b :: rest) (List.pairwise_cons.mp hpw).2
        (List.cons_ne_nil b rest) hy'

/-- Telescoping sum `∑_{k=1}^{len-1} (pos[k] - pos[k-1])`. -/
def shuklaChCount : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | s :: s' :: rest => (s' - s) + shuklaChCount (s' :: rest)

/-- For a non-empty strictly increasing list `pos`, `shuklaChCount pos = pos.getLast - pos.head`. -/
theorem shuklaChCount_eq_sub :
    ∀ (pos : List ℕ) (_ : pos.Pairwise (· < ·)) (hne : pos ≠ []),
      shuklaChCount pos = pos.getLast hne - pos.head hne
  | [], _, hne => absurd rfl hne
  | [s], _, _ => by simp [shuklaChCount]
  | s :: s' :: rest, hpw, _ => by
    have hss' : s < s' := (List.pairwise_cons.mp hpw).1 s' List.mem_cons_self
    have ih := shuklaChCount_eq_sub (s' :: rest)
      (List.pairwise_cons.mp hpw).2 (List.cons_ne_nil _ _)
    have hlast_ge : s' ≤ (s' :: rest).getLast (List.cons_ne_nil _ _) :=
      le_getLast_of_pairwise_lt (s' :: rest) (List.pairwise_cons.mp hpw).2
        (List.cons_ne_nil _ _) List.mem_cons_self
    simp only [shuklaChCount, List.getLast_cons (List.cons_ne_nil s' rest), List.head_cons]
    rw [ih]
    simp only [List.head_cons]
    omega

private theorem shuklaCtrlHadamards_gateCount (gc : GateCosts) (w : ℕ) :
    ∀ (pos : List ℕ) (hlt : ∀ b ∈ pos, b < w) (hpw : pos.Pairwise (· < ·)),
      (shuklaCtrlHadamards w pos hlt hpw).gateCount gc = shuklaChCount pos * gc.ch
  | [], _, _ => by simp [shuklaCtrlHadamards, shuklaChCount]
  | [_], _, _ => by simp [shuklaCtrlHadamards, shuklaChCount]
  | s :: s' :: rest, hlt, hpw => by
    simp only [shuklaCtrlHadamards, CircuitSchedule.gateCount_seq,
      ctrlZeroHadamardRangeSchedule_gateCount, shuklaCtrlHadamards_gateCount gc w (s' :: rest),
      shuklaChCount, add_mul]

private theorem shuklaCtrlHadamards_cycleCount (gc : GateCosts) (w : ℕ) :
    ∀ (pos : List ℕ) (hlt : ∀ b ∈ pos, b < w) (hpw : pos.Pairwise (· < ·)),
      (shuklaCtrlHadamards w pos hlt hpw).cycleCount gc = shuklaChCount pos * gc.ch
  | [], _, _ => by simp [shuklaCtrlHadamards, shuklaChCount]
  | [_], _, _ => by simp [shuklaCtrlHadamards, shuklaChCount]
  | s :: s' :: rest, hlt, hpw => by
    simp only [shuklaCtrlHadamards, CircuitSchedule.cycleCount_seq,
      ctrlZeroHadamardRangeSchedule_cycleCount, shuklaCtrlHadamards_cycleCount gc w (s' :: rest),
      shuklaChCount, add_mul]

/-- When all bits in `pos.tail` are `true` in `x`, `shuklaCtrlHadamards w pos` acts as identity. -/
private theorem eval_shuklaCtrlHadamards_of_true {w : ℕ} :
    ∀ (pos : List ℕ) (hlt : ∀ b ∈ pos, b < w) (hpw : pos.Pairwise (· < ·))
      (x : Fin w → Bool), (∀ b ∈ pos.tail, ∀ (hb : b < w), x ⟨b, hb⟩ = true) →
      (shuklaCtrlHadamards w pos hlt hpw).toCircuit.eval (ket x) = ket x
  | [], _, _, _, _ => by simp [shuklaCtrlHadamards]
  | [_], _, _, _, _ => by simp [shuklaCtrlHadamards]
  | s :: s' :: rest, hlt, hpw, x, hx => by
    simp only [shuklaCtrlHadamards, CircuitSchedule.toCircuit_seq, Circuit.eval_append]
    have hs'lt : s' < w := hlt s' (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [eval_ctrlZeroHadamardRange_of_true _ hs'lt x (hx s' List.mem_cons_self hs'lt)]
    exact eval_shuklaCtrlHadamards_of_true (s' :: rest) _ _ x
      (fun b hb ↦ hx b (List.mem_cons_of_mem _ hb))

/-- Phase 2 correctness: `shuklaCtrlHadamards w pos` expands the prefix-weighted state into the
uniform superposition over `[base, base + powSum pos)`. -/
private theorem eval_shuklaCtrlHadamards {w : ℕ} (M : ℝ) (hM : 0 < M) :
    ∀ (pos : List ℕ) (hne : pos ≠ []) (hlt : ∀ b ∈ pos, b < w) (hpw : pos.Pairwise (· < ·))
      (base : ℕ) (_ : 2 ^ (pos.getLast hne + 1) ∣ base),
      (shuklaCtrlHadamards w pos hlt hpw).toCircuit.eval
        (∑ q : Fin pos.length,
          ((Real.sqrt (((2 ^ (pos[q.val] - pos.head hne) : ℕ) : ℝ) / M) : ℝ) : ℂ) •
            ∑ r : Fin (2 ^ pos.head hne),
              ket (natToBits w (base + powSum (pos.drop (q.val + 1)) + r.val))) =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) •
        ∑ r : Fin (powSum pos), ket (natToBits w (base + r.val))
  | [], hne, _, _, _, _ => absurd rfl hne
  | [s], _, _, _, base, _ => by
    simp only [shuklaCtrlHadamards, CircuitSchedule.toCircuit_empty, Circuit.eval_nil,
      List.length_singleton, Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero,
      List.head_cons, Nat.sub_self, pow_zero, Nat.cast_one, List.drop_succ_cons, List.drop_zero,
      powSum, List.map_nil, List.sum_nil, add_zero]
    have hcoeff : Real.sqrt (1 / M) = (Real.sqrt M)⁻¹ := by
      rw [one_div, Real.sqrt_inv]
    rw [hcoeff]
    congr 1
  | s :: s' :: rest, _, hlt, hpw, base, hdvd_base => by
    have hne_tail : s' :: rest ≠ [] := List.cons_ne_nil _ _
    have hss' : s < s' := (List.pairwise_cons.mp hpw).1 s' List.mem_cons_self
    have hpw_tail : (s' :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hlt_tail : ∀ b ∈ s' :: rest, b < w := fun b hb ↦ hlt b (List.mem_cons_of_mem _ hb)
    have hs'lt : s' < w := hlt_tail s' List.mem_cons_self
    have hlast_eq : (s :: s' :: rest).getLast (List.cons_ne_nil _ _) =
        (s' :: rest).getLast hne_tail := List.getLast_cons hne_tail
    have hdvd_tail : 2 ^ ((s' :: rest).getLast hne_tail + 1) ∣ base := hlast_eq ▸ hdvd_base
    have hs'_le_last : s' ≤ (s' :: rest).getLast hne_tail :=
      le_getLast_of_pairwise_lt (s' :: rest) hpw_tail hne_tail List.mem_cons_self
    rw [fin_sum_list_cons s (s' :: rest), map_add]
    -- Part A: q = 0 (offset = base + powSum (s' :: rest), bits in s' :: rest are all 1)
    have hq0 :
        (shuklaCtrlHadamards w (s :: s' :: rest) hlt hpw).toCircuit.eval
          (((Real.sqrt (((2 ^ ((s :: s' :: rest)[0] -
              (s :: s' :: rest).head (List.cons_ne_nil _ _)) : ℕ) : ℝ) / M) : ℝ) : ℂ) •
            ∑ r : Fin (2 ^ (s :: s' :: rest).head (List.cons_ne_nil _ _)),
              ket (natToBits w
                (base + powSum ((s :: s' :: rest).drop (0 + 1)) + r.val))) =
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) •
          ∑ r : Fin (2 ^ s), ket (natToBits w (base + powSum (s' :: rest) + r.val)) := by
      simp only [List.getElem_cons_zero, List.head_cons, Nat.sub_self, pow_zero,
        Nat.cast_one, zero_add, List.drop_succ_cons, List.drop_zero, one_div, Real.sqrt_inv,
        map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine eval_shuklaCtrlHadamards_of_true (s :: s' :: rest) hlt hpw _ ?_
      intro b hb hbw
      simp only [List.tail_cons] at hb
      have hsb : s < b := (List.pairwise_cons.mp hpw).1 b hb
      have hdvd_s : 2 ^ s ∣ base + powSum (s' :: rest) :=
        dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd_tail)
          (pow_dvd_powSum fun x hx ↦ le_of_lt ((List.pairwise_cons.mp hpw).1 x hx))
      simp only [natToBits_testBit]
      rw [testBit_add_of_dvd hdvd_s r.isLt, ite_eq_right (by omega)]
      have hpow_lt : powSum (s' :: rest) < 2 ^ ((s' :: rest).getLast hne_tail + 1) := by
        have hlt_pow : ∀ (l : List ℕ) (hl : l.Pairwise (· < ·)) (N : ℕ),
            (∀ x ∈ l, x < N) → powSum l < 2 ^ N := by
          intro l hl N hN
          induction l generalizing N with
          | nil => simp [powSum]
          | cons a r ihr =>
            cases r with
            | nil =>
              simp only [powSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero]
              exact Nat.pow_lt_pow_right (by decide) (hN a List.mem_cons_self)
            | cons c r' =>
              have hlt_all : ∀ x ∈ c :: r', x < N := fun x hx ↦ hN x (List.mem_cons_of_mem _ hx)
              have hac : a < c := (List.pairwise_cons.mp hl).1 c List.mem_cons_self
              have hr_lt := ihr (List.pairwise_cons.mp hl).2 N hlt_all
              have hdvd_c : 2 ^ c ∣ powSum (c :: r') :=
                pow_dvd_powSum fun x hx ↦ by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 x hx')
              obtain ⟨k, hk⟩ := hdvd_c
              have hcN : c < N := hlt_all c List.mem_cons_self
              have h2a : 2 ^ a < 2 ^ c := Nat.pow_lt_pow_right (by decide) hac
              have hdvd2 : 2 ^ c ∣ 2 ^ N := Nat.pow_dvd_pow 2 (le_of_lt hcN)
              obtain ⟨m, hm⟩ := hdvd2
              have hkm : k < m := by
                rw [hk, hm] at hr_lt
                exact (Nat.mul_lt_mul_left (Nat.two_pow_pos c)).mp hr_lt
              have hk1 : k + 1 ≤ m := hkm
              have hps : powSum (a :: c :: r') = 2 ^ a + powSum (c :: r') := rfl
              rw [hps]
              calc 2 ^ a + powSum (c :: r')
                  < 2 ^ c + 2 ^ c * k := by rw [hk]; omega
                _ = 2 ^ c * (k + 1) := by ring
                _ ≤ 2 ^ c * m := Nat.mul_le_mul_left _ hk1
                _ = 2 ^ N := hm.symm
        exact hlt_pow (s' :: rest) hpw_tail ((s' :: rest).getLast hne_tail + 1)
          (fun x hx ↦ Nat.lt_succ_of_le (le_getLast_of_pairwise_lt _ hpw_tail hne_tail hx))
      have hb_lt : b < (s' :: rest).getLast hne_tail + 1 :=
        Nat.lt_succ_of_le (le_getLast_of_pairwise_lt _ hpw_tail hne_tail hb)
      rw [testBit_add_of_dvd hdvd_tail hpow_lt, ite_eq_left hb_lt,
        testBit_powSum_of_pairwise_lt hpw_tail]
      simp [hb]
    -- Part B: q = q'.succ
    have hqsucc :
        (shuklaCtrlHadamards w (s :: s' :: rest) hlt hpw).toCircuit.eval
          (∑ q' : Fin (s' :: rest).length,
            ((Real.sqrt (((2 ^ ((s :: s' :: rest)[q'.val + 1]'(Nat.succ_lt_succ q'.isLt) -
                s) : ℕ) : ℝ) / M) : ℝ) : ℂ) •
              ∑ r : Fin (2 ^ s),
                ket (natToBits w
                  (base + powSum ((s :: s' :: rest).drop (q'.val + 1 + 1)) + r.val))) =
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) •
          ∑ r : Fin (powSum (s' :: rest)), ket (natToBits w (base + r.val)) := by
      simp only [shuklaCtrlHadamards, CircuitSchedule.toCircuit_seq, Circuit.eval_append,
        List.getElem_cons_succ]
      have hdrop : ∀ q' : Fin (s' :: rest).length,
          (s :: s' :: rest).drop (q'.val + 1 + 1) = (s' :: rest).drop (q'.val + 1) := fun _ ↦ rfl
      simp_rw [hdrop]
      have hstep1 :
          (ctrlZeroHadamardRangeSchedule w s s' (le_of_lt hss') hs'lt).toCircuit.eval
            (∑ q' : Fin (s' :: rest).length,
              ((Real.sqrt (((2 ^ ((s' :: rest)[q'.val] - s) : ℕ) : ℝ) / M) : ℝ) : ℂ) •
                ∑ r : Fin (2 ^ s),
                  ket (natToBits w
                    (base + powSum ((s' :: rest).drop (q'.val + 1)) + r.val))) =
          ∑ q' : Fin (s' :: rest).length,
            ((Real.sqrt (((2 ^ ((s' :: rest)[q'.val] - s') : ℕ) : ℝ) / M) : ℝ) : ℂ) •
              ∑ r : Fin (2 ^ s'),
                ket (natToBits w
                  (base + powSum ((s' :: rest).drop (q'.val + 1)) + r.val)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [map_smul]
        have hdvd_drop : 2 ^ (s' + 1) ∣ powSum ((s' :: rest).drop (q'.val + 1)) := by
          refine pow_dvd_powSum fun x hx ↦ ?_
          have hmem_rest : x ∈ rest := by
            simp only [List.drop_succ_cons] at hx
            exact List.mem_of_mem_drop hx
          exact Nat.succ_le_of_lt ((List.pairwise_cons.mp hpw_tail).1 x hmem_rest)
        have hdvd_sum : 2 ^ (s' + 1) ∣ base + powSum ((s' :: rest).drop (q'.val + 1)) :=
          dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd_tail) hdvd_drop
        have hctrl_f : (base + powSum ((s' :: rest).drop (q'.val + 1))).testBit s' = false :=
          testBit_eq_false_of_dvd hdvd_sum (Nat.lt_succ_self s')
        have hdvd_s' : 2 ^ s' ∣ base + powSum ((s' :: rest).drop (q'.val + 1)) :=
          dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ s')) hdvd_sum
        rw [eval_ctrlZeroHadamardRange_sum (le_of_lt hss') hs'lt hctrl_f hdvd_s', smul_smul]
        congr 1
        norm_cast
        have hge_s' : s' ≤ (s' :: rest)[q'.val] :=
          head_le_of_mem_pairwise_lt (s' :: rest) hpw_tail hne_tail (List.getElem_mem _)
        have hpow_split :
            (2 ^ ((s' :: rest)[q'.val] - s) : ℕ) =
              2 ^ ((s' :: rest)[q'.val] - s') * 2 ^ (s' - s) := by
          rw [← pow_add]
          congr 1
          omega
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
        congr 1
        rw [hpow_split, Nat.cast_mul]
        have hpos2 : (0 : ℝ) < ((2 ^ (s' - s) : ℕ) : ℝ) := by positivity
        field_simp [ne_of_gt hpos2]
      rw [hstep1]
      exact eval_shuklaCtrlHadamards M hM (s' :: rest) hne_tail hlt_tail hpw_tail base hdvd_tail
    have hboth :
        (shuklaCtrlHadamards w (s :: s' :: rest) hlt hpw).toCircuit.eval
          (((Real.sqrt (((2 ^ ((s :: s' :: rest)[0] -
              (s :: s' :: rest).head (List.cons_ne_nil _ _)) : ℕ) : ℝ) / M) : ℝ) : ℂ) •
            ∑ r : Fin (2 ^ (s :: s' :: rest).head (List.cons_ne_nil _ _)),
              ket (natToBits w
                (base + powSum ((s :: s' :: rest).drop (0 + 1)) + r.val))) +
        (shuklaCtrlHadamards w (s :: s' :: rest) hlt hpw).toCircuit.eval
          (∑ q' : Fin (s' :: rest).length,
            ((Real.sqrt (((2 ^ ((s :: s' :: rest)[q'.val + 1]'(Nat.succ_lt_succ q'.isLt) -
                (s :: s' :: rest).head (List.cons_ne_nil _ _)) : ℕ) : ℝ) / M) : ℝ) : ℂ) •
              ∑ r : Fin (2 ^ (s :: s' :: rest).head (List.cons_ne_nil _ _)),
                ket (natToBits w
                  (base + powSum ((s :: s' :: rest).drop (q'.val + 1 + 1)) + r.val))) =
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) •
          ((∑ r : Fin (2 ^ s), ket (natToBits w (base + powSum (s' :: rest) + r.val))) +
            (∑ r : Fin (powSum (s' :: rest)), ket (natToBits w (base + r.val)))) := by
      rw [smul_add]
      exact congrArg₂ (· + ·) hq0 hqsucc
    rw [hboth]
    congr 1
    have hsum_tail : powSum (s :: s' :: rest) = 2 ^ s + powSum (s' :: rest) := rfl
    let e : Fin (2 ^ s) ⊕ Fin (powSum (s' :: rest)) ≃ Fin (powSum (s :: s' :: rest)) :=
      { toFun := Sum.elim
          (fun r ↦ ⟨powSum (s' :: rest) + r.val, by rw [hsum_tail]; have := r.isLt; omega⟩)
          (fun r ↦ ⟨r.val, by rw [hsum_tail]; exact Nat.lt_add_left (2 ^ s) r.isLt⟩)
        invFun := fun r ↦
          if h : r.val < powSum (s' :: rest) then Sum.inr ⟨r.val, h⟩
          else Sum.inl ⟨r.val - powSum (s' :: rest), by
            have hr : r.val < 2 ^ s + powSum (s' :: rest) := hsum_tail ▸ r.isLt
            omega⟩
        left_inv := fun z ↦ by
          cases z with
          | inl r =>
            have hnot : ¬(powSum (s' :: rest) + r.val < powSum (s' :: rest)) := by omega
            simp [hnot]
          | inr r => simp [r.isLt]
        right_inv := fun r ↦ by
          by_cases h : r.val < powSum (s' :: rest)
          · simp [h]
          · ext; simp [h]; omega }
    have hsum :
        (∑ r : Fin (2 ^ s), ket (natToBits w (base + powSum (s' :: rest) + r.val))) +
          (∑ r : Fin (powSum (s' :: rest)), ket (natToBits w (base + r.val))) =
        ∑ z : Fin (2 ^ s) ⊕ Fin (powSum (s' :: rest)),
          ket (natToBits w (base + (e z).val)) := by
      rw [Fintype.sum_sum_type]
      simp [e, Nat.add_assoc]
    rw [hsum]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Helper constructing the non-power-of-two Shukla-Vedula schedule by pattern matching on
`rev = pos.reverse`. -/
private noncomputable def shuklaNonPowTwoAux (w : ℕ) (pos : List ℕ)
    (hlen : 2 ≤ pos.length) (hlt : ∀ b ∈ pos, b < w) (hpw : pos.Pairwise (· < ·)) :
    (rev : List ℕ) → rev = pos.reverse → CircuitSchedule w
  | [], hrev => False.elim (by have := congrArg List.length hrev; simp at this; omega)
  | [_], hrev => False.elim (by have := congrArg List.length hrev; simp at this; omega)
  | sK :: sK1 :: rest', hrev =>
    have hrev_pw : (sK :: sK1 :: rest').Pairwise (· > ·) := by
      rw [hrev]; simpa [List.pairwise_reverse] using hpw
    have hsK_lt : sK < w := hlt sK (by
      have : sK ∈ pos.reverse := by rw [← hrev]; exact List.mem_cons_self
      simpa using this)
    have hpw_cons := List.pairwise_cons.mp hrev_pw
    let θTop := ryAngle ((2 ^ sK : ℕ) : ℝ) ((powSum (sK1 :: rest') : ℕ) : ℝ)
    let phase1 :=
      CircuitSchedule.seq (.single (.ry θTop ⟨sK, hsK_lt⟩))
        (shuklaCtrlRotations w sK hsK_lt (sK1 :: rest') hpw_cons.1 hpw_cons.2)
    have hpos_ne : pos ≠ [] := by intro h; simp [h] at hlen
    have hs0_lt : pos.head hpos_ne ≤ w := le_of_lt (hlt _ (List.head_mem hpos_ne))
    let phase2 :=
      CircuitSchedule.seq (hadamardPrefixSchedule w (pos.head hpos_ne) hs0_lt)
        (shuklaCtrlHadamards w pos hlt hpw)
    CircuitSchedule.seq phase1 phase2

private theorem shuklaNonPowTwoAux_isValid (w : ℕ) (pos : List ℕ)
    (hlen : 2 ≤ pos.length) (hlt : ∀ b ∈ pos, b < w) (hpw : pos.Pairwise (· < ·)) :
    ∀ (rev : List ℕ) (hrev : rev = pos.reverse),
      (shuklaNonPowTwoAux w pos hlen hlt hpw rev hrev).IsValid
  | [], hrev => False.elim (by have := congrArg List.length hrev; simp at this; omega)
  | [_], hrev => False.elim (by have := congrArg List.length hrev; simp at this; omega)
  | sK :: sK1 :: rest', hrev => by
    simp only [shuklaNonPowTwoAux, CircuitSchedule.isValid_seq_iff]
    exact ⟨⟨CircuitSchedule.isValid_single _, shuklaCtrlRotations_isValid _ _ _ _ _ _⟩,
      ⟨hadamardPrefixSchedule_isValid _ _ _, shuklaCtrlHadamards_isValid _ _ _ _⟩⟩

private theorem shuklaNonPowTwoAux_gateCount (gc : GateCosts) (w : ℕ) (pos : List ℕ)
    (hlen : 2 ≤ pos.length) (hlt : ∀ b ∈ pos, b < w) (hpw : pos.Pairwise (· < ·)) :
    ∀ (rev : List ℕ) (hrev : rev = pos.reverse),
      (shuklaNonPowTwoAux w pos hlen hlt hpw rev hrev).gateCount gc =
        pos.headD 0 * gc.h + gc.ry + (pos.length - 2) * gc.cry +
          shuklaChCount pos * gc.ch
  | [], hrev => False.elim (by have := congrArg List.length hrev; simp at this; omega)
  | [_], hrev => False.elim (by have := congrArg List.length hrev; simp at this; omega)
  | sK :: sK1 :: rest', hrev => by
    simp only [shuklaNonPowTwoAux, CircuitSchedule.gateCount_seq, CircuitSchedule.gateCount_single,
      PrimitiveOp.cost_ry, shuklaCtrlRotations_gateCount,
      hadamardPrefixSchedule_gateCount, shuklaCtrlHadamards_gateCount]
    have hhead : pos.head (by intro h; simp [h] at hlen) = pos.headD 0 := by
      cases pos with
      | nil => simp at hlen
      | cons _ _ => rfl
    have hlen_rev : (sK :: sK1 :: rest').length = pos.length := by
      rw [hrev, List.length_reverse]
    have hrest_len : (sK1 :: rest').length - 1 = pos.length - 2 := by
      simp only [List.length_cons] at hlen_rev ⊢
      omega
    rw [hhead, hrest_len]
    ring

private theorem shuklaNonPowTwoAux_cycleCount (gc : GateCosts) (w : ℕ) (pos : List ℕ)
    (hlen : 2 ≤ pos.length) (hlt : ∀ b ∈ pos, b < w) (hpw : pos.Pairwise (· < ·)) :
    ∀ (rev : List ℕ) (hrev : rev = pos.reverse),
      (shuklaNonPowTwoAux w pos hlen hlt hpw rev hrev).cycleCount gc =
        min 1 (pos.headD 0) * gc.h + gc.ry + (pos.length - 2) * gc.cry +
          shuklaChCount pos * gc.ch
  | [], hrev => False.elim (by have := congrArg List.length hrev; simp at this; omega)
  | [_], hrev => False.elim (by have := congrArg List.length hrev; simp at this; omega)
  | sK :: sK1 :: rest', hrev => by
    simp only [shuklaNonPowTwoAux, CircuitSchedule.cycleCount_seq,
      CircuitSchedule.cycleCount_single, PrimitiveOp.cost_ry, shuklaCtrlRotations_cycleCount,
      hadamardPrefixSchedule_cycleCount, shuklaCtrlHadamards_cycleCount]
    have hhead : pos.head (by intro h; simp [h] at hlen) = pos.headD 0 := by
      cases pos with
      | nil => simp at hlen
      | cons _ _ => rfl
    have hlen_rev : (sK :: sK1 :: rest').length = pos.length := by
      rw [hrev, List.length_reverse]
    have hrest_len : (sK1 :: rest').length - 1 = pos.length - 2 := by
      simp only [List.length_cons] at hlen_rev ⊢
      omega
    rw [hhead, hrest_len]
    ring

private theorem eval_shuklaNonPowTwoAux {w M : ℕ} (pos : List ℕ)
    (hlen : 2 ≤ pos.length) (hlt : ∀ b ∈ pos, b < w) (hpw : pos.Pairwise (· < ·))
    (hpowSum : powSum pos = M) :
    ∀ (rev : List ℕ) (hrev : rev = pos.reverse),
      (shuklaNonPowTwoAux w pos hlen hlt hpw rev hrev).toCircuit.eval (ket (fun _ ↦ false)) =
        (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ j : Fin M, ket (natToBits w j.val)
  | [], hrev => False.elim (by have := congrArg List.length hrev; simp at this; omega)
  | [_], hrev => False.elim (by have := congrArg List.length hrev; simp at this; omega)
  | sK :: sK1 :: rest', hrev => by
    have hrev_pw : (sK :: sK1 :: rest').Pairwise (· > ·) := by
      rw [hrev]; simpa [List.pairwise_reverse] using hpw
    have hsK_lt : sK < w := hlt sK (by
      have : sK ∈ pos.reverse := by rw [← hrev]; exact List.mem_cons_self
      simpa using this)
    have hpw_cons := List.pairwise_cons.mp hrev_pw
    have hpowSum_rev : powSum (sK :: sK1 :: rest') = M := by
      rw [hrev]
      simp only [powSum, List.map_reverse, List.sum_reverse]
      exact hpowSum
    simp only [shuklaNonPowTwoAux, CircuitSchedule.toCircuit_seq, CircuitSchedule.toCircuit_single,
      Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, PrimitiveOp.toPlacedGate_ry]
    have hzero : (fun _ : Fin w ↦ false) = natToBits w 0 := (natToBits_zero w).symm
    rw [hzero]
    rw [eval_placedRY_ket_false _ _ _ (by simp [natToBits_testBit])]
    have ha : (0 : ℝ) ≤ ((2 ^ sK : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ ((powSum (sK1 :: rest') : ℕ) : ℝ) := by positivity
    have hab : (0 : ℝ) < ((2 ^ sK : ℕ) : ℝ) + ((powSum (sK1 :: rest') : ℕ) : ℝ) := by
      have := Nat.two_pow_pos sK; positivity
    rw [cos_ryAngle_div_two hb hab, sin_ryAngle_div_two ha hab]
    have hupd : Function.update (natToBits w 0) ⟨sK, hsK_lt⟩ true = natToBits w (2 ^ sK) := by
      simpa using (natToBits_add_two_pow_of_false hsK_lt (base := 0) (by simp)).symm
    rw [hupd, map_add, map_smul, map_smul]
    have hrot0 :
        (shuklaCtrlRotations w sK hsK_lt (sK1 :: rest') hpw_cons.1 hpw_cons.2).toCircuit.eval
          (ket (natToBits w 0)) = ket (natToBits w 0) :=
      eval_shuklaCtrlRotations_of_false hsK_lt (sK1 :: rest') hpw_cons.1 hpw_cons.2 _
        (by simp [natToBits_testBit]) (fun b _ _ ↦ by simp [natToBits_testBit])
    have hrot1 := eval_shuklaCtrlRotations hsK_lt (sK1 :: rest') (List.cons_ne_nil _ _)
      hpw_cons.1 hpw_cons.2 (2 ^ sK) (by simp)
      (fun b hbs ↦ by rw [Nat.testBit_two_pow]; simp [Nat.ne_of_gt hbs])
    rw [hrot0, hrot1, Finset.smul_sum]
    have hM_eq : ((2 ^ sK : ℕ) : ℝ) + ((powSum (sK1 :: rest') : ℕ) : ℝ) = (M : ℝ) := by
      have : 2 ^ sK + powSum (sK1 :: rest') = M := by simpa [powSum] using hpowSum_rev
      exact_mod_cast this
    have hphase1_sum :
        ((Real.sqrt (((2 ^ sK : ℕ) : ℝ) /
          (((2 ^ sK : ℕ) : ℝ) + ((powSum (sK1 :: rest') : ℕ) : ℝ))) : ℝ) : ℂ) •
          ket (natToBits w 0) +
        ∑ q : Fin (sK1 :: rest').length,
          ((Real.sqrt (((powSum (sK1 :: rest') : ℕ) : ℝ) /
            (((2 ^ sK : ℕ) : ℝ) + ((powSum (sK1 :: rest') : ℕ) : ℝ))) : ℝ) : ℂ) •
          ((Real.sqrt (((2 ^ (sK1 :: rest')[q.val] : ℕ) : ℝ) /
            ((powSum (sK1 :: rest') : ℕ) : ℝ)) : ℝ) : ℂ) •
          ket (natToBits w (2 ^ sK + powSum ((sK1 :: rest').take q.val))) =
        ∑ q : Fin pos.length,
          ((Real.sqrt (((2 ^ pos[q.val] : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) •
            ket (natToBits w (powSum (pos.drop (q.val + 1)))) := by
      have hlen_eq : (sK :: sK1 :: rest').length = pos.length := by
        rw [hrev, List.length_reverse]
      have hrev_sum :
          ∑ q : Fin (sK :: sK1 :: rest').length,
            ((Real.sqrt (((2 ^ (sK :: sK1 :: rest')[q.val] : ℕ) : ℝ) /
              (M : ℝ)) : ℝ) : ℂ) •
              ket (natToBits w (powSum ((sK :: sK1 :: rest').take q.val))) =
          ∑ q : Fin pos.length,
            ((Real.sqrt (((2 ^ pos[q.val] : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) •
              ket (natToBits w (powSum (pos.drop (q.val + 1)))) := by
        let revEquiv : Fin (sK :: sK1 :: rest').length ≃ Fin pos.length :=
          { toFun := fun q ↦ ⟨pos.length - 1 - q.val, by omega⟩
            invFun := fun q ↦ ⟨pos.length - 1 - q.val, by omega⟩
            left_inv := fun q ↦ Fin.ext (by dsimp only; have := q.isLt; omega)
            right_inv := fun q ↦ Fin.ext (by dsimp only; have := q.isLt; omega) }
        refine Fintype.sum_equiv revEquiv _ _ fun q ↦ ?_
        have hq_lt : q.val < pos.reverse.length := by
          rw [List.length_reverse, ← hlen_eq]; exact q.isLt
        have hget : (sK :: sK1 :: rest')[q.val] = pos[pos.length - 1 - q.val] := by
          have h1 : (sK :: sK1 :: rest')[q.val] = pos.reverse[q.val]'hq_lt := by
            simp [hrev]
          rw [h1, List.getElem_reverse]
        have htake : powSum ((sK :: sK1 :: rest').take q.val) =
            powSum (pos.drop (pos.length - 1 - q.val + 1)) := by
          have h1 : (sK :: sK1 :: rest').take q.val = pos.reverse.take q.val := by simp [hrev]
          rw [h1, List.take_reverse]
          simp only [powSum, List.map_reverse, List.sum_reverse]
          have hidx : pos.length - q.val = pos.length - 1 - q.val + 1 := by
            have := q.isLt
            omega
          rw [hidx]
        simp only [revEquiv, Equiv.coe_fn_mk, hget, htake]
      rw [← hrev_sum, fin_sum_list_cons sK (sK1 :: rest')]
      congr 1
      · rw [hM_eq]; simp [powSum]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [smul_smul]
        congr 1
        norm_cast
        have hpos_t : (0 : ℝ) < ((powSum (sK1 :: rest') : ℕ) : ℝ) := by
          exact_mod_cast powSum_pos (List.cons_ne_nil sK1 rest')
        have hM_nat : 2 ^ sK + powSum (sK1 :: rest') = M := by
          simpa [powSum] using hpowSum_rev
        rw [hM_nat, ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [ne_of_gt hpos_t]
        rfl
    rw [hphase1_sum]
    have hpos_ne : pos ≠ [] := by intro h; simp [h] at hlen
    have hs0_lt : pos.head hpos_ne ≤ w := le_of_lt (hlt _ (List.head_mem hpos_ne))
    have hstep3 :
        (hadamardPrefixSchedule w (pos.head hpos_ne) hs0_lt).toCircuit.eval
          (∑ q : Fin pos.length,
            ((Real.sqrt (((2 ^ pos[q.val] : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) •
              ket (natToBits w (powSum (pos.drop (q.val + 1))))) =
        ∑ q : Fin pos.length,
          ((Real.sqrt (((2 ^ (pos[q.val] - pos.head hpos_ne) : ℕ) : ℝ) /
            (M : ℝ)) : ℝ) : ℂ) •
            ∑ r : Fin (2 ^ pos.head hpos_ne),
              ket (natToBits w (0 + powSum (pos.drop (q.val + 1)) + r.val)) := by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hdvd_s0 : 2 ^ pos.head hpos_ne ∣ powSum (pos.drop (q.val + 1)) :=
        pow_dvd_powSum fun x hx ↦
          head_le_of_mem_pairwise_lt pos hpw hpos_ne (List.mem_of_mem_drop hx)
      rw [eval_hadamardPrefixSchedule hs0_lt hdvd_s0, smul_smul]
      simp only [Nat.zero_add]
      congr 1
      norm_cast
      have hge_s0 : pos.head hpos_ne ≤ pos[q.val] :=
        head_le_of_mem_pairwise_lt pos hpw hpos_ne (List.getElem_mem _)
      have hpow_split :
          (2 ^ pos[q.val] : ℕ) = 2 ^ (pos[q.val] - pos.head hpos_ne) * 2 ^ pos.head hpos_ne := by
        rw [← pow_add]; congr 1; omega
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [hpow_split, Nat.cast_mul]
      have hpos2 : (0 : ℝ) < ((2 ^ pos.head hpos_ne : ℕ) : ℝ) := by positivity
      field_simp [ne_of_gt hpos2]
    rw [hstep3]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have : 0 < M := hpowSum ▸ powSum_pos hpos_ne
      exact_mod_cast this
    rw [eval_shuklaCtrlHadamards (M : ℝ) hM_pos pos hpos_ne hlt hpw 0 (dvd_zero _)]
    simp only [Nat.zero_add]
    congr 1
    exact Fintype.sum_equiv (finCongr hpowSum) _ _ fun _ ↦ rfl

/-- Explicit Shukla-Vedula (2024) uniform superposition preparation schedule `U_i` on `|i|_bin`
qubits (`main.tex:371-373, 585-603`). -/
noncomputable def shuklaVedulaSchedule (i : ℕ) : CircuitSchedule (numBits i) :=
  if hi : 1 ≤ i then
    if hpow : hammingWeight (i + 1) = 1 then
      hadamardPrefixSchedule (numBits i) (numBits i) (le_refl _)
    else
      have hge2 : 2 ≤ (setBitPositions (i + 1)).length := by
        rw [length_setBitPositions]
        have hpos := hammingWeight_pos (k := i + 1) (by omega)
        omega
      have hlt : ∀ b ∈ setBitPositions (i + 1), b < numBits i := by
        intro b hb
        have hlog_eq : Nat.log 2 (i + 1) = Nat.log 2 i := by
          have hnot_pow : ∀ r : ℕ, i + 1 ≠ 2 ^ r := by
            intro r hr
            exact hpow (hammingWeight_eq_one_iff_exists_two_pow.mpr ⟨r, hr⟩)
          have hle : 2 ^ Nat.log 2 (i + 1) ≤ i + 1 := Nat.pow_log_le_self (b := 2) (by omega)
          have hlt1 : 2 ^ Nat.log 2 (i + 1) < i + 1 :=
            lt_of_le_of_ne hle (Ne.symm (hnot_pow _))
          have hlt2 : i < 2 ^ (Nat.log 2 (i + 1) + 1) :=
            lt_trans (Nat.lt_succ_self i) (Nat.lt_pow_succ_log_self (b := 2) (by decide) (i + 1))
          exact (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨by omega, hlt2⟩ |>.symm
        have hb_lt : b < numBits (i + 1) := lt_numBits_of_mem_setBitPositions hb
        rw [numBits_eq_log_two_add_one (by omega), hlog_eq,
          ← numBits_eq_log_two_add_one hi] at hb_lt
        exact hb_lt
      shuklaNonPowTwoAux (numBits i) (setBitPositions (i + 1)) hge2 hlt
        (setBitPositions_pairwise_lt (i + 1)) (setBitPositions (i + 1)).reverse rfl
  else
    .empty

/-- `shuklaVedulaSchedule i` is a valid parallel schedule for every `i`. -/
theorem shuklaVedulaSchedule_isValid (i : ℕ) : (shuklaVedulaSchedule i).IsValid := by
  unfold shuklaVedulaSchedule
  split_ifs with hi hpow
  · exact hadamardPrefixSchedule_isValid _ _ _
  · exact shuklaNonPowTwoAux_isValid _ _ _ _ _ _ rfl
  · exact CircuitSchedule.isValid_empty

/-- **Correctness of Shukla-Vedula `U_i` (`main.tex:371`)**:
For every `i ≥ 1`, `(shuklaVedulaSchedule i).toCircuit` maps `|0⟩` to the uniform superposition
`(1 / √(i + 1)) ∑_{j=0}^{i} |j⟩` on `|i|_bin` qubits. -/
theorem shuklaVedula_correct {i : ℕ} (hi : 1 ≤ i) :
    (shuklaVedulaSchedule i).toCircuit.eval (ket (fun _ ↦ false)) =
      (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (i + 1), ket (natToBits (numBits i) j.val) := by
  unfold shuklaVedulaSchedule
  rw [dite_eq_left hi]
  by_cases hpow : hammingWeight (i + 1) = 1
  · rw [dite_eq_left hpow]
    obtain ⟨r, hr⟩ := hammingWeight_eq_one_iff_exists_two_pow.mp hpow
    have hnb : numBits i = r := by
      have h1 : numBits (2 ^ r - 1) = Nat.clog 2 (2 ^ r) :=
        numBits_pred_eq_clog Nat.one_le_two_pow
      have h2 : Nat.clog 2 (2 ^ r) = r := Nat.clog_pow 2 r (by decide)
      have hi_eq : i = 2 ^ r - 1 := by omega
      rw [hi_eq, h1, h2]
    have hzero : (fun _ : Fin (numBits i) ↦ false) = natToBits (numBits i) 0 :=
      (natToBits_zero _).symm
    rw [hzero, eval_hadamardPrefixSchedule (le_refl _) (dvd_zero _)]
    have h2pow : 2 ^ numBits i = i + 1 := by rw [hnb, hr]
    simp only [Nat.zero_add, h2pow]
    congr 1
    let eqv : Fin (2 ^ numBits i) ≃ Fin (i + 1) := finCongr h2pow
    exact Fintype.sum_equiv eqv _ _ fun j ↦ rfl
  · rw [dite_eq_right hpow]
    exact eval_shuklaNonPowTwoAux (setBitPositions (i + 1)) _ _ _
      (sum_two_pow_setBitPositions (i + 1)) _ rfl

/-! ### Exact gate and cycle counts of `shuklaVedulaSchedule` -/

/-- Exact gate count of `U_i` when `i + 1 = 2 ^ r` (`main.tex:588`). -/
theorem shuklaVedula_gateCount_pow_two (gc : GateCosts) {i r : ℕ} (hi : 1 ≤ i)
    (hpow : i + 1 = 2 ^ r) :
    (shuklaVedulaSchedule i).gateCount gc = numBits i * gc.h := by
  have hw : hammingWeight (i + 1) = 1 :=
    hammingWeight_eq_one_iff_exists_two_pow.mpr ⟨r, hpow⟩
  simp only [shuklaVedulaSchedule, dite_eq_left hi, dite_eq_left hw]
  exact hadamardPrefixSchedule_gateCount gc (numBits i) (numBits i) (le_refl _)

/-- Exact cycle count of `U_i` when `i + 1 = 2 ^ r` (`main.tex:588`). -/
theorem shuklaVedula_cycleCount_pow_two (gc : GateCosts) {i r : ℕ} (hi : 1 ≤ i)
    (hpow : i + 1 = 2 ^ r) :
    (shuklaVedulaSchedule i).cycleCount gc = gc.h := by
  have hw : hammingWeight (i + 1) = 1 :=
    hammingWeight_eq_one_iff_exists_two_pow.mpr ⟨r, hpow⟩
  simp only [shuklaVedulaSchedule, dite_eq_left hi, dite_eq_left hw]
  rw [hadamardPrefixSchedule_cycleCount]
  have hnb_pos : 1 ≤ numBits i := by
    rw [numBits_eq_log_two_add_one hi]; omega
  simp [Nat.min_eq_left hnb_pos]

/-- Exact gate count of `U_i` when `i + 1` is not a power of two (repaired Eq. (22),
`main.tex:591-596`, with `Δ(i+1) - 2` `CRY` gates and `s_0, …, s_{Δ(i+1)-1}` indexing). -/
theorem shuklaVedula_gateCount_non_pow_two (gc : GateCosts) {i : ℕ} (hi : 1 ≤ i)
    (hnot : hammingWeight (i + 1) ≠ 1) :
    (shuklaVedulaSchedule i).gateCount gc =
      (setBitPositions (i + 1)).headD 0 * gc.h + gc.ry +
        (hammingWeight (i + 1) - 2) * gc.cry +
        shuklaChCount (setBitPositions (i + 1)) * gc.ch := by
  simp only [shuklaVedulaSchedule, dite_eq_left hi, dite_eq_right hnot]
  rw [shuklaNonPowTwoAux_gateCount, length_setBitPositions]

/-- Exact cycle count of `U_i` when `i + 1` is not a power of two (repaired Eq. (23),
`main.tex:598-603`). -/
theorem shuklaVedula_cycleCount_non_pow_two (gc : GateCosts) {i : ℕ} (hi : 1 ≤ i)
    (hnot : hammingWeight (i + 1) ≠ 1) :
    (shuklaVedulaSchedule i).cycleCount gc =
      min 1 ((setBitPositions (i + 1)).headD 0) * gc.h + gc.ry +
        (hammingWeight (i + 1) - 2) * gc.cry +
        shuklaChCount (setBitPositions (i + 1)) * gc.ch := by
  simp only [shuklaVedulaSchedule, dite_eq_left hi, dite_eq_right hnot]
  rw [shuklaNonPowTwoAux_cycleCount, length_setBitPositions]

/-- Upper bound `G(U_i) ≤ |i|_bin * (G(H) + G(RY) + G(CRY) + G(CH))` for `i ≥ 1`. -/
theorem shuklaVedula_gateCount_le (gc : GateCosts) {i : ℕ} (hi : 1 ≤ i) :
    (shuklaVedulaSchedule i).gateCount gc ≤
      numBits i * (gc.h + gc.ry + gc.cry + gc.ch) := by
  by_cases hpow : hammingWeight (i + 1) = 1
  · obtain ⟨r, hr⟩ := hammingWeight_eq_one_iff_exists_two_pow.mp hpow
    rw [shuklaVedula_gateCount_pow_two gc hi hr]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [shuklaVedula_gateCount_non_pow_two gc hi hpow]
    set pos := setBitPositions (i + 1) with hpos_def
    have hne : pos ≠ [] := by
      intro h
      have hlen := length_setBitPositions (i + 1)
      rw [← hpos_def, h] at hlen
      simp only [List.length_nil] at hlen
      have := hammingWeight_pos (k := i + 1) (by omega)
      omega
    have hlog_eq : Nat.log 2 (i + 1) = Nat.log 2 i := by
      have hnot_pow : ∀ r : ℕ, i + 1 ≠ 2 ^ r := fun r hr ↦
        hpow (hammingWeight_eq_one_iff_exists_two_pow.mpr ⟨r, hr⟩)
      have hle := Nat.pow_log_le_self (b := 2) (x := i + 1) (by omega)
      have hlt1 : 2 ^ Nat.log 2 (i + 1) < i + 1 := lt_of_le_of_ne hle (Ne.symm (hnot_pow _))
      have hlt2 : i < 2 ^ (Nat.log 2 (i + 1) + 1) :=
        lt_trans (Nat.lt_succ_self i) (Nat.lt_pow_succ_log_self (b := 2) (by decide) (i + 1))
      exact ((Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨by omega, hlt2⟩).symm
    have hlast : pos.getLast hne < numBits i := by
      rw [getLast_setBitPositions (by omega) hne, hlog_eq, numBits_eq_log_two_add_one hi]
      omega
    have hhead_le : pos.headD 0 ≤ numBits i := by
      cases hpeq : pos with
      | nil => exact absurd hpeq hne
      | cons s0 _ =>
        have hmem : s0 ∈ setBitPositions (i + 1) := by
          rw [← hpos_def, hpeq]; exact List.mem_cons_self
        have := lt_numBits_of_mem_setBitPositions hmem
        rw [numBits_eq_log_two_add_one (by omega), hlog_eq, ← numBits_eq_log_two_add_one hi] at this
        simp [this.le]
    have hch_le : shuklaChCount pos ≤ numBits i := by
      rw [shuklaChCount_eq_sub pos (setBitPositions_pairwise_lt (i + 1)) hne]
      omega
    have hhw_le : hammingWeight (i + 1) - 2 ≤ numBits i := by
      have := hammingWeight_le_numBits (i + 1)
      rw [numBits_eq_log_two_add_one (by omega), hlog_eq, ← numBits_eq_log_two_add_one hi] at this
      omega
    have hnb_pos : 1 ≤ numBits i := by rw [numBits_eq_log_two_add_one hi]; omega
    have h1 : pos.headD 0 * gc.h ≤ numBits i * gc.h := Nat.mul_le_mul_right _ hhead_le
    have h2 : gc.ry ≤ numBits i * gc.ry := Nat.le_mul_of_pos_left _ hnb_pos
    have h3 : (hammingWeight (i + 1) - 2) * gc.cry ≤ numBits i * gc.cry :=
      Nat.mul_le_mul_right _ hhw_le
    have h4 : shuklaChCount pos * gc.ch ≤ numBits i * gc.ch := Nat.mul_le_mul_right _ hch_le
    have hdist : numBits i * (gc.h + gc.ry + gc.cry + gc.ch) =
        numBits i * gc.h + numBits i * gc.ry + numBits i * gc.cry + numBits i * gc.ch := by ring
    omega

/-- Cycle count of `U_i` is at most its gate count. -/
theorem shuklaVedula_cycleCount_le_gateCount (gc : GateCosts) (i : ℕ) :
    (shuklaVedulaSchedule i).cycleCount gc ≤ (shuklaVedulaSchedule i).gateCount gc := by
  by_cases hi : 1 ≤ i
  · by_cases hpow : hammingWeight (i + 1) = 1
    · obtain ⟨r, hr⟩ := hammingWeight_eq_one_iff_exists_two_pow.mp hpow
      rw [shuklaVedula_cycleCount_pow_two gc hi hr, shuklaVedula_gateCount_pow_two gc hi hr]
      have hnb_pos : 1 ≤ numBits i := by rw [numBits_eq_log_two_add_one hi]; omega
      exact Nat.le_mul_of_pos_left _ hnb_pos
    · rw [shuklaVedula_cycleCount_non_pow_two gc hi hpow,
        shuklaVedula_gateCount_non_pow_two gc hi hpow]
      have hmin : min 1 ((setBitPositions (i + 1)).headD 0) ≤ (setBitPositions (i + 1)).headD 0 :=
        min_le_right _ _
      have := Nat.mul_le_mul_right gc.h hmin
      omega
  · simp [shuklaVedulaSchedule, dite_eq_right hi]

end Papers.arxiv_2504_17965
