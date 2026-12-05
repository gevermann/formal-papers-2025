module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.DynamicBlockCnot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lock-Step Constant-Depth 1D Parallel Long-Range Toffoli Compiler

This module compiles any list of block-disjoint long-range Toffoli gates (`BlockToffoliSpec`) on a
stride-`s` 1D line (`s ≥ 3`) into a 5-step constant-depth dynamic quantum circuit
`parallelToffoliLayer` (`depth ≤ 88 * s + 21`), enabling the logarithmic-depth 1D QCLA in
Elisa Bäumer, David Sutter, and Stefan Woerner, *"Approximate Quantum Fourier Transform in
Logarithmic Depth on a Line"* (`arXiv:2504.20832`, Section 2.4, `lem_add`).

## Main definitions

* `BlockToffoliSpec`: specification of a long-range Toffoli `(k₁, r₁), (k₂, r₂) → (k₃, r₃)` inside
  a bounding block interval `[lo, hi]`, covering both QCLA patterns (`P`-round `k₁ < k₃ < k₂` and
  `G`/`C`-round `k₁ ≤ k₂ ≤ k₃`).
* `parallelToffoliLayer`: 5-step constant-depth `DynamicLineCircuit (s * n)` executing any
  block-disjoint list of `BlockToffoliSpec`s in lock-step using only the stride-`s` bus ancillas.

## Main results

* `parallelToffoliLayer_depth_le`: worst-case depth `≤ 88 * s + 27` (independent of `n`).
* `parallelToffoliLayer_implementsUnitary`: exact CPTP channel equivalence for the product of
  `toffoliUnitary`s on the clean bus-ancilla subspace `busAncSet s n`.
* `parallelToffoliLayer_preservesAncZero`: every `T.unitary` preserves `busAncSet s n`.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-- Specification of a long-range Toffoli gate `Toffoli((k₁, r₁), (k₂, r₂) → (k₃, r₃))` on a
stride-`s` 1D line (`s ≥ 3`), with all offsets `< s - 1` (disjoint from the bus wires `r = s - 1`).
Covers both QCLA patterns: `P`-round (`k₁ < k₃ < k₂` or `k₁ < k₂ = k₃`) and `G`/`C`-round
(`k₁ ≤ k₂ ≤ k₃`). -/
structure BlockToffoliSpec (n s : ℕ) where
  /-- Block index of the first control qubit. -/
  k₁ : ℕ
  /-- In-block wire offset of the first control qubit. -/
  r₁ : ℕ
  /-- Block index of the second control qubit. -/
  k₂ : ℕ
  /-- In-block wire offset of the second control qubit. -/
  r₂ : ℕ
  /-- Block index of the target qubit. -/
  k₃ : ℕ
  /-- In-block wire offset of the target qubit. -/
  r₃ : ℕ
  /-- Inclusive lower block bound of the bounding interval. -/
  lo : ℕ
  /-- Inclusive upper block bound of the bounding interval. -/
  hi : ℕ
  hk₁ : lo ≤ k₁ ∧ k₁ ≤ hi
  hk₂ : lo ≤ k₂ ∧ k₂ ≤ hi
  hk₃ : lo ≤ k₃ ∧ k₃ ≤ hi
  hhi : hi < n
  hr₁ : r₁ + 1 < s
  hr₂ : r₂ + 1 < s
  hr₃ : r₃ + 1 < s
  horder : (k₁ ≤ k₂ ∧ k₂ ≤ k₃) ∨ (k₁ < k₃ ∧ k₃ < k₂)
  h12 : (k₁, r₁) ≠ (k₂, r₂)
  h13 : (k₁, r₁) ≠ (k₃, r₃)
  h23 : (k₂, r₂) ≠ (k₃, r₃)

namespace BlockToffoliSpec

/-- Wire index of `(k, r)` on `s * n` qubits. -/
@[expose] def wire {n s : ℕ} (k r : ℕ) (hk : k < n) (hr : r < s) : Fin (s * n) :=
  ⟨s * k + r, by
    have h1 : s * (k + 1) ≤ s * n := Nat.mul_le_mul_left s hk
    rw [Nat.mul_add, Nat.mul_one] at h1; omega⟩

theorem wire_val {n s : ℕ} (k r : ℕ) (hk : k < n) (hr : r < s) :
    (wire k r hk hr).val = s * k + r := by rfl

theorem wire_ne {n s : ℕ} {k₁ r₁ k₂ r₂ : ℕ} (hk₁ : k₁ < n) (hr₁ : r₁ < s)
    (hk₂ : k₂ < n) (hr₂ : r₂ < s) (hne : (k₁, r₁) ≠ (k₂, r₂)) :
    wire k₁ r₁ hk₁ hr₁ ≠ wire k₂ r₂ hk₂ hr₂ := by
  intro h
  have hv := congrArg Fin.val h; dsimp only [wire] at hv
  have hdiv : (s * k₁ + r₁) / s = k₁ := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr₁, Nat.add_zero]
  have hdiv2 : (s * k₂ + r₂) / s = k₂ := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr₂, Nat.add_zero]
  have hk : k₁ = k₂ := by rw [← hdiv, hv, hdiv2]
  have hr : r₁ = r₂ := by subst hk; omega
  exact hne (Prod.ext hk hr)

/-- Exact target unitary of a `BlockToffoliSpec`. -/
noncomputable def unitary {n s : ℕ} (T : BlockToffoliSpec n s) :
    unitaryGroup (Fin (s * n) → Bool) ℂ :=
  toffoliUnitary
    (wire T.k₁ T.r₁ (by have := T.hk₁.2; have := T.hhi; omega) (by have := T.hr₁; omega))
    (wire T.k₂ T.r₂ (by have := T.hk₂.2; have := T.hhi; omega) (by have := T.hr₂; omega))
    (wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega))
    (wire_ne _ _ _ _ T.h13) (wire_ne _ _ _ _ T.h23)

theorem unitary_apply {n s : ℕ} (T : BlockToffoliSpec n s) (y x : Fin (s * n) → Bool) :
    (T.unitary : Matrix _ _ ℂ) y x =
      if y = Function.update x
          (wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega))
          (x (wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
              (by have := T.hr₃; omega)) ^^
            (x (wire T.k₁ T.r₁ (by have := T.hk₁.2; have := T.hhi; omega)
                (by have := T.hr₁; omega)) &&
             x (wire T.k₂ T.r₂ (by have := T.hk₂.2; have := T.hhi; omega)
                (by have := T.hr₂; omega)))) then 1 else 0 :=
  toffoliUnitary_apply _ _ _ _ _ y x

/-- Bounding wire set `[s * T.lo, s * T.hi + s - 1]` for `T`. -/
def wireSupp {n s : ℕ} (hs : 1 ≤ s) (T : BlockToffoliSpec n s) : Finset (Fin (s * n)) :=
  Finset.Icc
    ⟨s * T.lo, by
      have h1 : s * (T.hi + 1) ≤ s * n := Nat.mul_le_mul_left s T.hhi
      have h2 : s * T.lo ≤ s * T.hi := Nat.mul_le_mul_left s (by have := T.hk₁; omega)
      rw [Nat.mul_add, Nat.mul_one] at h1; omega⟩
    ⟨s * T.hi + (s - 1), by
      have h1 : s * (T.hi + 1) ≤ s * n := Nat.mul_le_mul_left s T.hhi
      rw [Nat.mul_add, Nat.mul_one] at h1; omega⟩

theorem mem_wireSupp_iff {n s : ℕ} (hs : 1 ≤ s) (T : BlockToffoliSpec n s) (q : Fin (s * n)) :
    q ∈ T.wireSupp hs ↔ s * T.lo ≤ q.val ∧ q.val ≤ s * T.hi + (s - 1) := by
  simp [wireSupp, Finset.mem_Icc, Fin.le_def]

theorem actsOnlyOn_unitary {n s : ℕ} (hs : 1 ≤ s) (T : BlockToffoliSpec n s) :
    ActsOnlyOn (T.wireSupp hs) (T.unitary : Matrix _ _ ℂ) := by
  refine (actsOnlyOn_toffoliUnitary _ _ _ _ _).mono ?_
  intro q hq
  rw [mem_wireSupp_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> dsimp only [wire]
  · have := Nat.mul_le_mul_left s T.hk₁.1; have := Nat.mul_le_mul_left s T.hk₁.2
    have := T.hr₁; omega
  · have := Nat.mul_le_mul_left s T.hk₂.1; have := Nat.mul_le_mul_left s T.hk₂.2
    have := T.hr₂; omega
  · have := Nat.mul_le_mul_left s T.hk₃.1; have := Nat.mul_le_mul_left s T.hk₃.2
    have := T.hr₃; omega

private noncomputable def step1Gadget {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    OneRoundGadget (s * n) :=
  let S := T.wireSupp (by omega)
  if h1 : T.k₁ < T.k₃ ∧ T.k₃ < T.k₂ then
    OneRoundGadget.conjByCircuit []
      (cnotBlockRL s (by omega) T.k₃ (s - 1) T.k₂ T.r₂ h1.2 (by omega) (by have := T.hr₂; omega)
        (by
          have h := Nat.mul_le_mul_left s
            (show T.k₂ + 1 ≤ n by have := T.hk₂.2; have := T.hhi; omega)
          rw [Nat.mul_add, Nat.mul_one] at h; exact h))
      S (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) (fun q hq => by
        rw [supp_cnotBlockRL, Finset.mem_Icc] at hq
        rw [mem_wireSupp_iff]
        have := Nat.mul_le_mul_left s T.hk₃.1; have := Nat.mul_le_mul_left s T.hk₂.2
        simp only [Fin.le_def] at hq; omega)
  else if h2 : T.k₂ < T.k₃ then
    OneRoundGadget.conjByCircuit []
      (cnotBlockLR s (by omega) T.k₂ T.r₂ T.k₃ (s - 1) h2 (by have := T.hr₂; omega) (by omega) (by
        have h := Nat.mul_le_mul_left s
          (show T.k₃ + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
        rw [Nat.mul_add, Nat.mul_one] at h; exact h))
      S (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) (fun q hq => by
        rw [supp_cnotBlockLR, Finset.mem_Icc] at hq
        rw [mem_wireSupp_iff]
        have := Nat.mul_le_mul_left s T.hk₂.1; have := Nat.mul_le_mul_left s T.hk₃.2
        simp only [Fin.le_def] at hq; omega)
  else
    OneRoundGadget.ofLineCircuit [] S (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _)

private noncomputable def step2Gadget {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    OneRoundGadget (s * n) :=
  let S := T.wireSupp (by omega)
  if h12 : (T.k₁ < T.k₃ ∧ T.k₃ < T.k₂) ∨ T.k₂ < T.k₃ then
    if hlt : T.k₁ < T.k₃ - 1 then
      OneRoundGadget.conjByCircuit []
        (cnotBlockLR s (by omega) T.k₁ T.r₁ (T.k₃ - 1) (s - 1) hlt (by have := T.hr₁; omega)
          (by omega) (by
            have h := Nat.mul_le_mul_left s
              (show (T.k₃ - 1) + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
            rw [Nat.mul_add, Nat.mul_one] at h; exact h))
        S (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) (fun q hq => by
          rw [supp_cnotBlockLR, Finset.mem_Icc] at hq
          rw [mem_wireSupp_iff]
          have := Nat.mul_le_mul_left s T.hk₁.1
          have := Nat.mul_le_mul_left s (show T.k₃ - 1 ≤ T.hi by have := T.hk₃.2; omega)
          simp only [Fin.le_def] at hq; omega)
    else
      OneRoundGadget.ofLineCircuit
        (gateSpanCircuit (s * T.k₁ + T.r₁) (s * T.k₁ + (s - 1)) (by have := T.hr₁; omega) (by
          have h := Nat.mul_le_mul_left s
            (show T.k₁ + 1 ≤ n by have := T.hk₁.2; have := T.hhi; omega)
          rw [Nat.mul_add, Nat.mul_one] at h; omega) Gate.cnot)
        S (fun q hq => by
          have hb := support_gateSpanCircuit _ _ _ _ _ q hq
          rw [mem_wireSupp_iff]
          have := Nat.mul_le_mul_left s T.hk₁.1; have := Nat.mul_le_mul_left s T.hk₁.2; omega)
  else if h3 : T.k₁ < T.k₃ then
    OneRoundGadget.conjByCircuit []
      (cnotBlockLR s (by omega) T.k₁ T.r₁ T.k₃ (s - 1) h3 (by have := T.hr₁; omega) (by omega) (by
        have h := Nat.mul_le_mul_left s
          (show T.k₃ + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
        rw [Nat.mul_add, Nat.mul_one] at h; exact h))
      S (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) (fun q hq => by
        rw [supp_cnotBlockLR, Finset.mem_Icc] at hq
        rw [mem_wireSupp_iff]
        have := Nat.mul_le_mul_left s T.hk₁.1; have := Nat.mul_le_mul_left s T.hk₃.2
        simp only [Fin.le_def] at hq; omega)
  else
    OneRoundGadget.ofLineCircuit [] S (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _)

private noncomputable def step3LocalCircuit {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    LineCircuit (s * n) :=
  let tW : Fin (s * n) := wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
    (by have := T.hr₃; omega)
  let w3 : Fin (s * n) := wire T.k₃ (s - 1) (by have := T.hk₃.2; have := T.hhi; omega) (by omega)
  if h1 : (T.k₁ < T.k₃ ∧ T.k₃ < T.k₂) ∨ T.k₂ < T.k₃ then
    have hk3pos : 1 ≤ T.k₃ := by
      rcases h1 with h1 | h2
      · omega
      · rcases T.horder with ⟨h12, _⟩ | ⟨h13, _⟩ <;> omega
    let wPrev : Fin (s * n) := wire (T.k₃ - 1) (s - 1)
      (by have := T.hk₃.2; have := T.hhi; omega) (by omega)
    localToffoliCircuit (s * (T.k₃ - 1)) (s * T.k₃ + (s - 1))
      (by
        have : s * T.k₃ = s * (T.k₃ - 1) + s := by
          calc s * T.k₃ = s * (T.k₃ - 1 + 1) := by congr 1; omega
            _ = s * (T.k₃ - 1) + s := by ring
        omega)
      (by
        have h := Nat.mul_le_mul_left s
          (show T.k₃ + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
        rw [Nat.mul_add, Nat.mul_one] at h; omega)
      wPrev w3 tW
  else if h3 : T.k₁ < T.k₃ then
    let c2W : Fin (s * n) := wire T.k₃ T.r₂ (by have := T.hk₃.2; have := T.hhi; omega)
      (by have := T.hr₂; omega)
    localToffoliCircuit (s * T.k₃) (s * T.k₃ + (s - 1)) (by omega)
      (by
        have h := Nat.mul_le_mul_left s
          (show T.k₃ + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
        rw [Nat.mul_add, Nat.mul_one] at h; omega)
      w3 c2W tW
  else
    let c1W : Fin (s * n) := wire T.k₃ T.r₁ (by have := T.hk₃.2; have := T.hhi; omega)
      (by have := T.hr₁; omega)
    let c2W : Fin (s * n) := wire T.k₃ T.r₂ (by have := T.hk₃.2; have := T.hhi; omega)
      (by have := T.hr₂; omega)
    localToffoliCircuit (s * T.k₃) (s * T.k₃ + (s - 1)) (by omega)
      (by
        have h := Nat.mul_le_mul_left s
          (show T.k₃ + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
        rw [Nat.mul_add, Nat.mul_one] at h; omega)
      c1W c2W tW

private theorem step1_supp {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    (T.step1Gadget hs).supp = T.wireSupp (by omega) := by
  unfold step1Gadget; dsimp only; split_ifs <;> rfl

private theorem step2_supp {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    (T.step2Gadget hs).supp = T.wireSupp (by omega) := by
  unfold step2Gadget; dsimp only; split_ifs <;> rfl

private theorem step3_supp {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    (T.step3LocalCircuit hs).support ⊆ T.wireSupp (by omega) := by
  intro q hq
  unfold step3LocalCircuit at hq; dsimp only at hq
  rw [mem_wireSupp_iff]
  split_ifs at hq with h1 h3
  · have hk3pos : 1 ≤ T.k₃ := by
      rcases h1 with h1 | h2
      · omega
      · rcases T.horder with ⟨h12, _⟩ | ⟨h13, _⟩ <;> omega
    have hlo_le : T.lo ≤ T.k₃ - 1 := by
      rcases h1 with h1 | h2
      · have := T.hk₁.1; omega
      · have := T.hk₂.1; omega
    have hmul_lo := Nat.mul_le_mul_left s hlo_le
    have hmul_hi := Nat.mul_le_mul_left s T.hk₃.2
    have hstep : s * T.k₃ = s * (T.k₃ - 1) + s := by
      calc s * T.k₃ = s * (T.k₃ - 1 + 1) := by congr 1; omega
        _ = s * (T.k₃ - 1) + s := by ring
    have hb := support_localToffoliCircuit _ _ _ _ _ _ _
      (by dsimp only [wire]; omega) (by dsimp only [wire]; omega)
      (by dsimp only [wire]; have := T.hr₃; omega) q hq
    omega
  · have hmul_lo := Nat.mul_le_mul_left s T.hk₃.1
    have hmul_hi := Nat.mul_le_mul_left s T.hk₃.2
    have hb := support_localToffoliCircuit _ _ _ _ _ _ _
      (by dsimp only [wire]; omega) (by dsimp only [wire]; have := T.hr₂; omega)
      (by dsimp only [wire]; have := T.hr₃; omega) q hq
    omega
  · have hmul_lo := Nat.mul_le_mul_left s T.hk₃.1
    have hmul_hi := Nat.mul_le_mul_left s T.hk₃.2
    have hb := support_localToffoliCircuit _ _ _ _ _ _ _
      (by dsimp only [wire]; have := T.hr₁; omega) (by dsimp only [wire]; have := T.hr₂; omega)
      (by dsimp only [wire]; have := T.hr₃; omega) q hq
    omega

private theorem step1_depth {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    (T.step1Gadget hs).pre.depth ≤ 12 * s + 3 ∧
    ∀ m, ((T.step1Gadget hs).corr m).depth ≤ 4 * s + 2 := by
  by_cases h1 : T.k₁ < T.k₃ ∧ T.k₃ < T.k₂
  · have hW : s * T.k₂ + s ≤ s * n := by
      have h := Nat.mul_le_mul_left s
        (show T.k₂ + 1 ≤ n by have := T.hk₂.2; have := T.hhi; omega)
      rw [Nat.mul_add, Nat.mul_one] at h; exact h
    have hstep : T.step1Gadget hs = OneRoundGadget.conjByCircuit []
        (cnotBlockRL s (by omega) T.k₃ (s - 1) T.k₂ T.r₂ h1.2 (by omega)
          (by have := T.hr₂; omega) hW) (T.wireSupp (by omega))
        (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) (fun q hq => by
          rw [supp_cnotBlockRL, Finset.mem_Icc] at hq
          rw [mem_wireSupp_iff]
          have := Nat.mul_le_mul_left s T.hk₃.1; have := Nat.mul_le_mul_left s T.hk₂.2
          simp only [Fin.le_def] at hq; omega) := by
      unfold step1Gadget; dsimp only; rw [dite_eq_left h1]
    rw [hstep]
    have hb := depth_cnotBlockRL (W := s * n) s (by omega) T.k₃ (s - 1) T.k₂ T.r₂ h1.2
      (by omega) (by have := T.hr₂; omega) hW
    refine ⟨?_, fun m => ?_⟩
    · rw [OneRoundGadget.depth_pre_conjByCircuit, LineCircuit.depth_nil, Nat.zero_add]; exact hb.1
    · rw [OneRoundGadget.depth_corr_conjByCircuit, LineCircuit.depth_nil, Nat.add_zero]
      exact hb.2 m
  · by_cases h2 : T.k₂ < T.k₃
    · have hW : s * T.k₃ + s ≤ s * n := by
        have h := Nat.mul_le_mul_left s
          (show T.k₃ + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
        rw [Nat.mul_add, Nat.mul_one] at h; exact h
      have hstep : T.step1Gadget hs = OneRoundGadget.conjByCircuit []
          (cnotBlockLR s (by omega) T.k₂ T.r₂ T.k₃ (s - 1) h2 (by have := T.hr₂; omega)
            (by omega) hW) (T.wireSupp (by omega))
          (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) (fun q hq => by
            rw [supp_cnotBlockLR, Finset.mem_Icc] at hq
            rw [mem_wireSupp_iff]
            have := Nat.mul_le_mul_left s T.hk₂.1; have := Nat.mul_le_mul_left s T.hk₃.2
            simp only [Fin.le_def] at hq; omega) := by
        unfold step1Gadget; dsimp only; rw [dite_eq_right h1, dite_eq_left h2]
      rw [hstep]
      have hb := depth_cnotBlockLR (W := s * n) s (by omega) T.k₂ T.r₂ T.k₃ (s - 1) h2
        (by have := T.hr₂; omega) (by omega) hW
      refine ⟨?_, fun m => ?_⟩
      · rw [OneRoundGadget.depth_pre_conjByCircuit, LineCircuit.depth_nil, Nat.zero_add]
        have := hb.1; omega
      · rw [OneRoundGadget.depth_corr_conjByCircuit, LineCircuit.depth_nil, Nat.add_zero]
        have := hb.2 m; omega
    · have hstep : T.step1Gadget hs = OneRoundGadget.ofLineCircuit [] (T.wireSupp (by omega))
          (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) := by
        unfold step1Gadget; dsimp only; rw [dite_eq_right h1, dite_eq_right h2]
      rw [hstep]
      exact ⟨by rw [OneRoundGadget.depth_pre_ofLineCircuit, LineCircuit.depth_nil]; omega,
        fun _ => by rw [OneRoundGadget.depth_corr_ofLineCircuit]; omega⟩

private theorem step2_depth {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    (T.step2Gadget hs).pre.depth ≤ 12 * s + 2 ∧
    ∀ m, ((T.step2Gadget hs).corr m).depth ≤ 4 * s + 1 := by
  have hs1 : 1 ≤ s := by omega
  have hW3 : s * T.k₃ + s ≤ s * n := by
    have h := Nat.mul_le_mul_left s
      (show T.k₃ + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
    rw [Nat.mul_add, Nat.mul_one] at h; exact h
  have hW3p : s * (T.k₃ - 1) + s ≤ s * n := by
    have h := Nat.mul_le_mul_left s
      (show (T.k₃ - 1) + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
    rw [Nat.mul_add, Nat.mul_one] at h; exact h
  have hW1 : s * T.k₁ + (s - 1) < s * n := by
    have h := Nat.mul_le_mul_left s
      (show T.k₁ + 1 ≤ n by have := T.hk₁.2; have := T.hhi; omega)
    rw [Nat.mul_add, Nat.mul_one] at h; omega
  have hconjLR : ∀ (k₁ r₁ k₂ r₂ : ℕ) (hlt : k₁ < k₂) (hr₁ : r₁ < s) (hr₂ : r₂ < s)
      (hW : s * k₂ + s ≤ s * n)
      (hsub : (cnotBlockLR (W := s * n) s hs1 k₁ r₁ k₂ r₂ hlt hr₁ hr₂ hW).supp ⊆
        T.wireSupp hs1),
      (OneRoundGadget.conjByCircuit []
        (cnotBlockLR s hs1 k₁ r₁ k₂ r₂ hlt hr₁ hr₂ hW) (T.wireSupp hs1)
        (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) hsub).pre.depth ≤
        12 * s + 2 ∧
      ∀ (m : (OneRoundGadget.conjByCircuit []
          (cnotBlockLR s hs1 k₁ r₁ k₂ r₂ hlt hr₁ hr₂ hW) (T.wireSupp hs1)
          (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) hsub).meas → Bool),
        ((OneRoundGadget.conjByCircuit []
          (cnotBlockLR s hs1 k₁ r₁ k₂ r₂ hlt hr₁ hr₂ hW) (T.wireSupp hs1)
          (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) hsub).corr m).depth ≤
        4 * s + 1 := by
    intro k₁ r₁ k₂ r₂ hlt hr₁ hr₂ hW hsub
    have hb := depth_cnotBlockLR (W := s * n) s hs1 k₁ r₁ k₂ r₂ hlt hr₁ hr₂ hW
    refine ⟨?_, fun m => ?_⟩
    · rw [OneRoundGadget.depth_pre_conjByCircuit, LineCircuit.depth_nil, Nat.zero_add]; exact hb.1
    · rw [OneRoundGadget.depth_corr_conjByCircuit, LineCircuit.depth_nil, Nat.add_zero]
      exact hb.2 m
  have hlocalCnot : ∀ (hsub : (gateSpanCircuit (W := s * n) (s * T.k₁ + T.r₁)
      (s * T.k₁ + (s - 1)) (by have := T.hr₁; omega) hW1 Gate.cnot).support ⊆
      T.wireSupp hs1),
      (OneRoundGadget.ofLineCircuit
        (gateSpanCircuit (W := s * n) (s * T.k₁ + T.r₁) (s * T.k₁ + (s - 1))
          (by have := T.hr₁; omega) hW1 Gate.cnot) (T.wireSupp hs1) hsub).pre.depth ≤
        12 * s + 2 ∧
      ∀ (m : (OneRoundGadget.ofLineCircuit
          (gateSpanCircuit (W := s * n) (s * T.k₁ + T.r₁) (s * T.k₁ + (s - 1))
            (by have := T.hr₁; omega) hW1 Gate.cnot) (T.wireSupp hs1) hsub).meas → Bool),
        ((OneRoundGadget.ofLineCircuit
          (gateSpanCircuit (W := s * n) (s * T.k₁ + T.r₁) (s * T.k₁ + (s - 1))
            (by have := T.hr₁; omega) hW1 Gate.cnot) (T.wireSupp hs1) hsub).corr m).depth ≤
        4 * s + 1 := by
    intro hsub
    refine ⟨?_, fun _ => by rw [OneRoundGadget.depth_corr_ofLineCircuit]; omega⟩
    have hb := depth_gateSpanCircuit_le (W := s * n) (s * T.k₁ + T.r₁) (s * T.k₁ + (s - 1))
      (by have := T.hr₁; omega) hW1 Gate.cnot
    rw [OneRoundGadget.depth_pre_ofLineCircuit]; omega
  have hsubLR : ∀ (k₁ r₁ k₂ r₂ : ℕ) (hlt : k₁ < k₂) (hr₁ : r₁ < s) (hr₂ : r₂ < s)
      (hW : s * k₂ + s ≤ s * n) (_ : T.lo ≤ k₁) (_ : k₂ ≤ T.hi),
      (cnotBlockLR (W := s * n) s hs1 k₁ r₁ k₂ r₂ hlt hr₁ hr₂ hW).supp ⊆ T.wireSupp hs1 := by
    intro k₁ r₁ k₂ r₂ hlt hr₁ hr₂ hW hlo hhi q hq
    rw [supp_cnotBlockLR, Finset.mem_Icc] at hq
    rw [mem_wireSupp_iff]
    have := Nat.mul_le_mul_left s hlo; have := Nat.mul_le_mul_left s hhi
    simp only [Fin.le_def] at hq; omega
  have hsubLoc : (gateSpanCircuit (W := s * n) (s * T.k₁ + T.r₁) (s * T.k₁ + (s - 1))
      (by have := T.hr₁; omega) hW1 Gate.cnot).support ⊆ T.wireSupp hs1 := by
    intro q hq
    have hb := support_gateSpanCircuit _ _ _ _ _ q hq
    rw [mem_wireSupp_iff]
    have := Nat.mul_le_mul_left s T.hk₁.1; have := Nat.mul_le_mul_left s T.hk₁.2; omega
  by_cases h12 : (T.k₁ < T.k₃ ∧ T.k₃ < T.k₂) ∨ T.k₂ < T.k₃
  · by_cases hlt : T.k₁ < T.k₃ - 1
    · have hstep : T.step2Gadget hs = OneRoundGadget.conjByCircuit []
          (cnotBlockLR s hs1 T.k₁ T.r₁ (T.k₃ - 1) (s - 1) hlt
            (by have := T.hr₁; omega) (by omega) hW3p) (T.wireSupp hs1)
          (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _)
          (hsubLR _ _ _ _ _ _ _ _ T.hk₁.1 (by have := T.hk₃.2; omega)) := by
        unfold step2Gadget; dsimp only; rw [dite_eq_left h12, dite_eq_left hlt]
      rw [hstep]; exact hconjLR _ _ _ _ _ _ _ _ _
    · have hstep : T.step2Gadget hs = OneRoundGadget.ofLineCircuit
          (gateSpanCircuit (s * T.k₁ + T.r₁) (s * T.k₁ + (s - 1))
            (by have := T.hr₁; omega) hW1 Gate.cnot) (T.wireSupp hs1) hsubLoc := by
        unfold step2Gadget; dsimp only; rw [dite_eq_left h12, dite_eq_right hlt]
      rw [hstep]; exact hlocalCnot _
  · by_cases h3 : T.k₁ < T.k₃
    · have hstep : T.step2Gadget hs = OneRoundGadget.conjByCircuit []
          (cnotBlockLR s hs1 T.k₁ T.r₁ T.k₃ (s - 1) h3
            (by have := T.hr₁; omega) (by omega) hW3) (T.wireSupp hs1)
          (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _)
          (hsubLR _ _ _ _ _ _ _ _ T.hk₁.1 T.hk₃.2) := by
        unfold step2Gadget; dsimp only; rw [dite_eq_right h12, dite_eq_left h3]
      rw [hstep]; exact hconjLR _ _ _ _ _ _ _ _ _
    · have hstep : T.step2Gadget hs = OneRoundGadget.ofLineCircuit [] (T.wireSupp hs1)
          (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) := by
        unfold step2Gadget; dsimp only; rw [dite_eq_right h12, dite_eq_right h3]
      rw [hstep]
      exact ⟨by rw [OneRoundGadget.depth_pre_ofLineCircuit, LineCircuit.depth_nil]; omega,
        fun _ => by rw [OneRoundGadget.depth_corr_ofLineCircuit]; omega⟩

private theorem step3_depth {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    (T.step3LocalCircuit hs).depth ≤ 24 * s + 7 := by
  unfold step3LocalCircuit; dsimp only
  split_ifs with h1 h3
  · have hk3pos : 1 ≤ T.k₃ := by
      rcases h1 with h1 | h2
      · omega
      · rcases T.horder with ⟨h12, _⟩ | ⟨h13, _⟩ <;> omega
    have hstep : s * T.k₃ = s * (T.k₃ - 1) + s := by
      calc s * T.k₃ = s * (T.k₃ - 1 + 1) := by congr 1; omega
        _ = s * (T.k₃ - 1) + s := by ring
    exact (depth_localToffoliCircuit_le _ _ _ _ _ _ _
      (by dsimp only [wire]; omega) (by dsimp only [wire]; omega)
      (by dsimp only [wire]; have := T.hr₃; omega)).trans (by omega)
  · exact (depth_localToffoliCircuit_le _ _ _ _ _ _ _
      (by dsimp only [wire]; omega) (by dsimp only [wire]; have := T.hr₂; omega)
      (by dsimp only [wire]; have := T.hr₃; omega)).trans (by omega)
  · exact (depth_localToffoliCircuit_le _ _ _ _ _ _ _
      (by dsimp only [wire]; have := T.hr₁; omega) (by dsimp only [wire]; have := T.hr₂; omega)
      (by dsimp only [wire]; have := T.hr₃; omega)).trans (by omega)

private noncomputable def step1Unitary {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    unitaryGroup (Fin (s * n) → Bool) ℂ :=
  if h1 : T.k₁ < T.k₃ ∧ T.k₃ < T.k₂ then
    cnotUnitary (wire T.k₂ T.r₂ (by have := T.hk₂.2; have := T.hhi; omega)
        (by have := T.hr₂; omega))
      (wire T.k₃ (s - 1) (by have := T.hk₃.2; have := T.hhi; omega) (by omega))
      (wire_ne _ _ _ _ fun h => by have := congrArg Prod.fst h; omega)
  else if h2 : T.k₂ < T.k₃ then
    cnotUnitary (wire T.k₂ T.r₂ (by have := T.hk₂.2; have := T.hhi; omega)
        (by have := T.hr₂; omega))
      (wire T.k₃ (s - 1) (by have := T.hk₃.2; have := T.hhi; omega) (by omega))
      (wire_ne _ _ _ _ fun h => by have := congrArg Prod.fst h; omega)
  else 1

private noncomputable def step2Unitary {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s) :
    unitaryGroup (Fin (s * n) → Bool) ℂ :=
  if h1 : (T.k₁ < T.k₃ ∧ T.k₃ < T.k₂) ∨ T.k₂ < T.k₃ then
    cnotUnitary (wire T.k₁ T.r₁ (by have := T.hk₁.2; have := T.hhi; omega)
        (by have := T.hr₁; omega))
      (wire (T.k₃ - 1) (s - 1) (by have := T.hk₃.2; have := T.hhi; omega) (by omega))
      (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₁; omega)
  else if h3 : T.k₁ < T.k₃ then
    cnotUnitary (wire T.k₁ T.r₁ (by have := T.hk₁.2; have := T.hhi; omega)
        (by have := T.hr₁; omega))
      (wire T.k₃ (s - 1) (by have := T.hk₃.2; have := T.hhi; omega) (by omega))
      (wire_ne _ _ _ _ fun h => by have := congrArg Prod.fst h; omega)
  else 1

private theorem mul_cnot_apply {W : ℕ} (c t : Fin W) (hct : c ≠ t)
    (U : unitaryGroup (Fin W → Bool) ℂ) (a b : Fin W → Bool) :
    ((U * cnotUnitary c t hct : unitaryGroup _ ℂ) : Matrix _ _ ℂ) a b =
      (U : Matrix _ _ ℂ) a (Function.update b t (b t ^^ b c)) := by
  rw [Submonoid.coe_mul, Matrix.mul_apply,
    Finset.sum_eq_single (Function.update b t (b t ^^ b c))]
  · rw [cnotUnitary_apply, ite_eq_left rfl, mul_one]
  · intro z _ hz; rw [cnotUnitary_apply c t hct z b, ite_eq_right hz, mul_zero]
  · simp

private theorem mul_toffoli_apply {W : ℕ} (c₁ c₂ t : Fin W) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (U : unitaryGroup (Fin W → Bool) ℂ) (a b : Fin W → Bool) :
    ((U * toffoliUnitary c₁ c₂ t h1t h2t : unitaryGroup _ ℂ) : Matrix _ _ ℂ) a b =
      (U : Matrix _ _ ℂ) a (Function.update b t (b t ^^ (b c₁ && b c₂))) := by
  rw [Submonoid.coe_mul, Matrix.mul_apply,
    Finset.sum_eq_single (Function.update b t (b t ^^ (b c₁ && b c₂)))]
  · rw [toffoliUnitary_apply, ite_eq_left rfl, mul_one]
  · intro z _ hz; rw [toffoliUnitary_apply c₁ c₂ t h1t h2t z b, ite_eq_right hz, mul_zero]
  · simp

private theorem five_step_eq_unitary {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s)
    (y x : Fin (s * n) → Bool)
    (hx : ∀ m : ℕ, T.lo ≤ m → ∀ (hm : m ≤ T.hi),
      x (wire m (s - 1) (by have := T.hhi; omega) (by omega)) = false) :
    ((T.step1Unitary hs * T.step2Unitary hs * (T.step3LocalCircuit hs).matrix *
      T.step2Unitary hs * T.step1Unitary hs : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
      (T.unitary : Matrix _ _ ℂ) y x := by
  let c1W : Fin (s * n) := wire T.k₁ T.r₁ (by have := T.hk₁.2; have := T.hhi; omega)
    (by have := T.hr₁; omega)
  let c2W : Fin (s * n) := wire T.k₂ T.r₂ (by have := T.hk₂.2; have := T.hhi; omega)
    (by have := T.hr₂; omega)
  let tW : Fin (s * n) := wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
    (by have := T.hr₃; omega)
  let w3 : Fin (s * n) := wire T.k₃ (s - 1) (by have := T.hk₃.2; have := T.hhi; omega) (by omega)
  by_cases h12 : (T.k₁ < T.k₃ ∧ T.k₃ < T.k₂) ∨ T.k₂ < T.k₃
  · have hk3pos : 1 ≤ T.k₃ := by
      rcases h12 with h1 | h2
      · omega
      · rcases T.horder with ⟨h12', _⟩ | ⟨h13', _⟩ <;> omega
    have hlo_prev : T.lo ≤ T.k₃ - 1 := by
      rcases h12 with h1 | h2
      · have := T.hk₁.1; omega
      · have := T.hk₂.1; omega
    let wP : Fin (s * n) := wire (T.k₃ - 1) (s - 1)
      (by have := T.hk₃.2; have := T.hhi; omega) (by omega)
    have hs1 : T.step1Unitary hs = cnotUnitary c2W w3
        (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₂; omega) := by
      unfold step1Unitary
      rcases h12 with h1 | h2
      · rw [dite_eq_left h1]
      · by_cases h1 : T.k₁ < T.k₃ ∧ T.k₃ < T.k₂
        · rw [dite_eq_left h1]
        · rw [dite_eq_right h1, dite_eq_left h2]
    have hs2 : T.step2Unitary hs = cnotUnitary c1W wP
        (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₁; omega) := by
      unfold step2Unitary; rw [dite_eq_left h12]
    have hs3 : (T.step3LocalCircuit hs).matrix = toffoliUnitary wP w3 tW
        (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₃; omega)
        (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₃; omega) := by
      unfold step3LocalCircuit; dsimp only; rw [dite_eq_left h12]
      exact matrix_localToffoliCircuit _ _ _ _ _ _ _
        (wire_ne _ _ _ _ fun h => by have := congrArg Prod.fst h; omega)
        (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₃; omega)
        (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₃; omega)
    rw [hs1, hs2, hs3, mul_cnot_apply, mul_cnot_apply, mul_toffoli_apply, mul_cnot_apply,
      cnotUnitary_apply, unitary, toffoliUnitary_apply]
    have hxw3 : x w3 = false := hx T.k₃ T.hk₃.1 T.hk₃.2
    have hxwP : x wP = false := hx (T.k₃ - 1) hlo_prev (by have := T.hk₃.2; omega)
    have hne_wP_w3 : wP ≠ w3 := wire_ne _ _ _ _ fun h => by have := congrArg Prod.fst h; omega
    have hne_c1_w3 : c1W ≠ w3 :=
      wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₁; omega
    have hne_c2_w3 : c2W ≠ w3 :=
      wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₂; omega
    have hne_t_w3 : tW ≠ w3 :=
      wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₃; omega
    have hne_c1_wP : c1W ≠ wP :=
      wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₁; omega
    have hne_c2_wP : c2W ≠ wP :=
      wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₂; omega
    have hne_t_wP : tW ≠ wP :=
      wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₃; omega
    have hne_c1_t : c1W ≠ tW := wire_ne _ _ _ _ T.h13
    have hne_c2_t : c2W ≠ tW := wire_ne _ _ _ _ T.h23
    refine if_congr (iff_of_eq (congrArg (y = ·) ?_)) rfl rfl
    change _ = Function.update x tW (x tW ^^ (x c1W && x c2W))
    funext q
    by_cases hqw3 : q = w3
    · subst hqw3
      simp [Function.update_self, Function.update_of_ne, hne_wP_w3, hne_wP_w3.symm, hne_c1_w3,
        hne_c2_w3, hne_t_w3.symm, hne_c2_wP, hne_c2_t, hxw3]
    · by_cases hqwP : q = wP
      · subst hqwP
        simp [Function.update_self, Function.update_of_ne, hne_wP_w3, hne_c1_w3, hne_c1_wP,
          hne_c1_t, hne_t_wP.symm, hxwP]
      · by_cases hqt : q = tW
        · subst hqt
          simp [Function.update_self, Function.update_of_ne, hne_wP_w3, hne_wP_w3.symm,
            hne_c1_w3, hne_c2_wP, hqw3, hqwP, hxw3, hxwP]
        · simp [Function.update_of_ne, hqw3, hqwP, hqt]
  · by_cases h3 : T.k₁ < T.k₃
    · have hk23 : T.k₂ = T.k₃ := by rcases T.horder with ⟨_, h23⟩ | ⟨h13, h32⟩ <;> omega
      have hs1 : T.step1Unitary hs = 1 := by
        unfold step1Unitary
        rw [dite_eq_right (fun h => h12 (Or.inl h)), dite_eq_right (fun h => h12 (Or.inr h))]
      have hs2 : T.step2Unitary hs = cnotUnitary c1W w3
          (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₁; omega) := by
        unfold step2Unitary; rw [dite_eq_right h12, dite_eq_left h3]
      have hs3 : (T.step3LocalCircuit hs).matrix = toffoliUnitary w3 c2W tW
          (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₃; omega)
          (wire_ne _ _ _ _ T.h23) := by
        unfold step3LocalCircuit; dsimp only; rw [dite_eq_right h12, dite_eq_left h3]
        have hc2eq : wire T.k₃ T.r₂ (by have := T.hk₃.2; have := T.hhi; omega)
            (by have := T.hr₂; omega) = c2W := by
          apply Fin.ext; dsimp only [c2W, wire]; rw [hk23]
        rw [hc2eq]
        exact matrix_localToffoliCircuit _ _ _ _ _ _ _
          (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₂; omega)
          (wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₃; omega)
          (wire_ne _ _ _ _ T.h23)
      rw [hs1, hs2, hs3, one_mul, mul_one, mul_cnot_apply, mul_toffoli_apply, cnotUnitary_apply,
        unitary, toffoliUnitary_apply]
      have hxw3 : x w3 = false := hx T.k₃ T.hk₃.1 T.hk₃.2
      have hne_c1_w3 : c1W ≠ w3 :=
        wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₁; omega
      have hne_c2_w3 : c2W ≠ w3 :=
        wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₂; omega
      have hne_t_w3 : tW ≠ w3 :=
        wire_ne _ _ _ _ fun h => by have := congrArg Prod.snd h; have := T.hr₃; omega
      have hne_c1_t : c1W ≠ tW := wire_ne _ _ _ _ T.h13
      refine if_congr (iff_of_eq (congrArg (y = ·) ?_)) rfl rfl
      change _ = Function.update x tW (x tW ^^ (x c1W && x c2W))
      funext q
      by_cases hqw3 : q = w3
      · subst hqw3
        simp [Function.update_self, Function.update_of_ne, hne_c1_w3, hne_t_w3.symm,
          hne_c1_t, hxw3]
      · by_cases hqt : q = tW
        · subst hqt
          simp [Function.update_self, Function.update_of_ne, hne_c2_w3, hqw3, hxw3]
        · simp [Function.update_of_ne, hqw3, hqt]
    · have hk13 : T.k₁ = T.k₃ := by rcases T.horder with ⟨h12', h23'⟩ | ⟨h13', _⟩ <;> omega
      have hk23 : T.k₂ = T.k₃ := by rcases T.horder with ⟨h12', h23'⟩ | ⟨h13', _⟩ <;> omega
      have hs1 : T.step1Unitary hs = 1 := by
        unfold step1Unitary
        rw [dite_eq_right (fun h => h12 (Or.inl h)), dite_eq_right (fun h => h12 (Or.inr h))]
      have hs2 : T.step2Unitary hs = 1 := by
        unfold step2Unitary; rw [dite_eq_right h12, dite_eq_right h3]
      have hs3 : (T.step3LocalCircuit hs).matrix = T.unitary := by
        unfold step3LocalCircuit; dsimp only; rw [dite_eq_right h12, dite_eq_right h3]
        have hc1eq : wire T.k₃ T.r₁ (by have := T.hk₃.2; have := T.hhi; omega)
            (by have := T.hr₁; omega) = c1W := by
          apply Fin.ext; dsimp only [c1W, wire]; rw [hk13]
        have hc2eq : wire T.k₃ T.r₂ (by have := T.hk₃.2; have := T.hhi; omega)
            (by have := T.hr₂; omega) = c2W := by
          apply Fin.ext; dsimp only [c2W, wire]; rw [hk23]
        rw [hc1eq, hc2eq]
        exact matrix_localToffoliCircuit _ _ _ _ _ _ _
          (wire_ne _ _ _ _ T.h12) (wire_ne _ _ _ _ T.h13) (wire_ne _ _ _ _ T.h23)
      rw [hs1, hs2, hs3, one_mul, one_mul, mul_one, mul_one]

end BlockToffoliSpec

private theorem pairwise_wireSupp_disjoint {n s : ℕ} (hs : 1 ≤ s)
    (ts : List (BlockToffoliSpec n s))
    (hdisj : ts.Pairwise fun T₁ T₂ => T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo) :
    ts.Pairwise fun T₁ T₂ => Disjoint (T₁.wireSupp hs) (T₂.wireSupp hs) := by
  refine hdisj.imp fun {T₁ T₂} h => ?_
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rw [BlockToffoliSpec.mem_wireSupp_iff] at hq1 hq2
  rcases h with h12 | h21
  · have : s * T₁.hi + s ≤ s * T₂.lo := by
      calc s * T₁.hi + s = s * (T₁.hi + 1) := by ring
        _ ≤ s * T₂.lo := Nat.mul_le_mul_left s h12
    omega
  · have : s * T₂.hi + s ≤ s * T₁.lo := by
      calc s * T₂.hi + s = s * (T₂.hi + 1) := by ring
        _ ≤ s * T₁.lo := Nat.mul_le_mul_left s h21
    omega

private theorem pairwise_disjoint_of_ne {n s : ℕ} {hs : 1 ≤ s} {ts : List (BlockToffoliSpec n s)}
    (hws : ts.Pairwise fun A B => Disjoint (A.wireSupp hs) (B.wireSupp hs))
    {A B : BlockToffoliSpec n s} (hA : A ∈ ts) (hB : B ∈ ts) (hAB : A ≠ B) :
    Disjoint (A.wireSupp hs) (B.wireSupp hs) := by
  induction ts with
  | nil => simp at hA
  | cons X xs ih =>
    have hc := List.pairwise_cons.mp hws
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · exact absurd rfl hAB
    · exact hc.1 B hB'
    · exact (hc.1 A hA').symm
    · exact ih hc.2 hA' hB'

private theorem not_mem_foldr_targets {n s : ℕ} {hs : 1 ≤ s}
    (ts : List (BlockToffoliSpec n s))
    (hws : ts.Pairwise fun A B => Disjoint (A.wireSupp hs) (B.wireSupp hs))
    (targetOf : BlockToffoliSpec n s → Finset (Fin (s * n)))
    (htarg_sub : ∀ T ∈ ts, targetOf T ⊆ T.wireSupp hs)
    {T : BlockToffoliSpec n s} (hT : T ∈ ts) {q : Fin (s * n)}
    (hq_supp : q ∈ T.wireSupp hs) (hq_not : q ∉ targetOf T) :
    q ∉ ts.foldr (fun T' acc => targetOf T' ∪ acc) ∅ := by
  have hrec : ∀ (l : List (BlockToffoliSpec n s)),
      (∀ T' ∈ l, T' ∈ ts) → q ∉ l.foldr (fun T' acc => targetOf T' ∪ acc) ∅ := by
    intro l hl
    induction l with
    | nil => simp
    | cons T' rest ih =>
      simp only [List.foldr_cons, Finset.mem_union, not_or]
      refine ⟨?_, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)⟩
      by_cases heq : T' = T
      · exact heq ▸ hq_not
      · intro hqt
        have hd := pairwise_disjoint_of_ne hws hT (hl T' List.mem_cons_self) (Ne.symm heq)
        exact Finset.disjoint_left.mp hd hq_supp (htarg_sub T' (hl T' List.mem_cons_self) hqt)
  exact hrec ts fun _ h => h

private theorem foldr_comm_unitary {n s : ℕ} {hs : 1 ≤ s}
    (l : List (BlockToffoliSpec n s))
    (f₁ f₂ : BlockToffoliSpec n s → unitaryGroup (Fin (s * n) → Bool) ℂ)
    (hpw : l.Pairwise fun T₁ T₂ => Disjoint (T₁.wireSupp hs) (T₂.wireSupp hs))
    (hf1 : ∀ T ∈ l, ActsOnlyOn (T.wireSupp hs) (f₁ T : Matrix _ _ ℂ))
    (hf2 : ∀ T ∈ l, ActsOnlyOn (T.wireSupp hs) (f₂ T : Matrix _ _ ℂ)) :
    l.foldr (fun T acc => acc * f₁ T) 1 * l.foldr (fun T acc => acc * f₂ T) 1 =
      l.foldr (fun T acc => acc * (f₁ T * f₂ T)) 1 := by
  induction l with
  | nil => simp
  | cons T rest ih =>
    have hcons := List.pairwise_cons.mp hpw
    simp only [List.foldr_cons]
    have hcomm : f₁ T * rest.foldr (fun T' acc => acc * f₂ T') 1 =
        rest.foldr (fun T' acc => acc * f₂ T') 1 * f₁ T := by
      have hrec : ∀ (r : List (BlockToffoliSpec n s)),
          (∀ T' ∈ r, Disjoint (T.wireSupp hs) (T'.wireSupp hs)) →
          (∀ T' ∈ r, ActsOnlyOn (T'.wireSupp hs) (f₂ T' : Matrix _ _ ℂ)) →
          f₁ T * r.foldr (fun T' acc => acc * f₂ T') 1 =
            r.foldr (fun T' acc => acc * f₂ T') 1 * f₁ T := by
        intro r
        induction r with
        | nil => intro _ _; simp
        | cons T' rs ihr =>
          intro hd hact; simp only [List.foldr_cons]
          have h1 : f₁ T * f₂ T' = f₂ T' * f₁ T := by
            apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul]
            exact ActsOnlyOn.comm (hd T' List.mem_cons_self) (hf1 T List.mem_cons_self)
              (hact T' List.mem_cons_self)
          rw [← mul_assoc, ihr (fun x hx => hd x (List.mem_cons_of_mem _ hx))
            (fun x hx => hact x (List.mem_cons_of_mem _ hx)), mul_assoc, h1, ← mul_assoc]
      exact hrec rest hcons.1 fun x hx => hf2 x (List.mem_cons_of_mem _ hx)
    calc rest.foldr (fun T acc => acc * f₁ T) 1 * f₁ T *
          (rest.foldr (fun T acc => acc * f₂ T) 1 * f₂ T)
        = rest.foldr (fun T acc => acc * f₁ T) 1 *
          (f₁ T * rest.foldr (fun T acc => acc * f₂ T) 1) * f₂ T := by simp only [mul_assoc]
      _ = rest.foldr (fun T acc => acc * f₁ T) 1 *
          (rest.foldr (fun T acc => acc * f₂ T) 1 * f₁ T) * f₂ T := by rw [hcomm]
      _ = (rest.foldr (fun T acc => acc * f₁ T) 1 * rest.foldr (fun T acc => acc * f₂ T) 1) *
          (f₁ T * f₂ T) := by simp only [mul_assoc]
      _ = _ := by
          rw [ih hcons.2 (fun x hx => hf1 x (List.mem_cons_of_mem _ hx))
            (fun x hx => hf2 x (List.mem_cons_of_mem _ hx))]

private theorem preservesAncZero_foldr {W : ℕ} {α : Type*} (A : Finset (Fin W)) (l : List α)
    (f : α → unitaryGroup (Fin W → Bool) ℂ)
    (hf : ∀ x ∈ l, DynamicLineCircuit.PreservesAncZero A (f x)) :
    DynamicLineCircuit.PreservesAncZero A (l.foldr (fun x acc => acc * f x) 1) := by
  induction l with
  | nil =>
    rw [DynamicLineCircuit.preservesAncZero_iff]
    intro y x hx ⟨a, ha, hya⟩
    rw [List.foldr_nil, Submonoid.coe_one, Matrix.one_apply, ite_eq_right]
    intro h; subst h; rw [hx a ha] at hya; exact Bool.false_ne_true hya
  | cons x rest ih =>
    rw [DynamicLineCircuit.preservesAncZero_iff]
    intro y z hz hy
    rw [List.foldr_cons, Submonoid.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : ∀ a ∈ A, w a = false
    · have hih := ih (fun u hu => hf u (List.mem_cons_of_mem _ hu))
      rw [DynamicLineCircuit.preservesAncZero_iff] at hih
      rw [hih y w hw hy, zero_mul]
    · push Not at hw; obtain ⟨a, ha, hwa⟩ := hw
      have hx' := hf x List.mem_cons_self
      rw [DynamicLineCircuit.preservesAncZero_iff] at hx'
      rw [hx' w z hz ⟨a, ha, Bool.eq_true_of_not_eq_false hwa⟩, mul_zero]

private theorem mem_foldr_union_of_mem {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → Finset β) {x : α} (hx : x ∈ l) {q : β} (hq : q ∈ f x) :
    q ∈ l.foldr (fun y acc => f y ∪ acc) ∅ := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact Or.inl hq
    · exact Or.inr (ih hys)

private theorem conjByNil_implementsExact {W : ℕ} (g : OneRoundGadget W) (S ancS : Finset (Fin W))
    (hsub : g.supp ⊆ S) (U : unitaryGroup (Fin W → Bool) ℂ) (hg : g.ImplementsExact ancS U) :
    (OneRoundGadget.conjByCircuit [] g S
      (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) hsub).ImplementsExact
        ancS U := by
  have hconj := OneRoundGadget.implementsExact_conjByCircuit
    (C := ([] : LineCircuit W)) (anc_out := ancS) (anc_in := ancS)
    (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) hsub
    (fun z x hx hcz a ha => by
      rw [LineCircuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply] at hcz
      have hzx : z = x := by by_contra hne; exact hcz (ite_eq_right hne)
      exact hzx ▸ hx a ha) hg
  simpa only [LineCircuit.matrix_nil, star_one, one_mul, mul_one] using hconj

private theorem step1_implementsExact {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s)
    (ancS : Finset (Fin (s * n)))
    (hanc : ∀ m : ℕ, T.lo ≤ m → ∀ (hm2 : m ≤ T.hi), m ≠ T.k₃ →
      (⟨s * m + (s - 1), by
        have h1 : s * (T.hi + 1) ≤ s * n := Nat.mul_le_mul_left s T.hhi
        have h2 : s * m ≤ s * T.hi := Nat.mul_le_mul_left s hm2
        rw [Nat.mul_add, Nat.mul_one] at h1; omega⟩ : Fin (s * n)) ∈ ancS) :
    (T.step1Gadget hs).ImplementsExact ancS (T.step1Unitary hs) := by
  by_cases h1 : T.k₁ < T.k₃ ∧ T.k₃ < T.k₂
  · have hW : s * T.k₂ + s ≤ s * n := by
      have h := Nat.mul_le_mul_left s
        (show T.k₂ + 1 ≤ n by have := T.hk₂.2; have := T.hhi; omega)
      rw [Nat.mul_add, Nat.mul_one] at h; exact h
    unfold BlockToffoliSpec.step1Gadget BlockToffoliSpec.step1Unitary; dsimp only
    rw [dite_eq_left h1, dite_eq_left h1]
    exact conjByNil_implementsExact _ _ ancS _ _
      (cnotBlockRL_implementsExact (W := s * n) s (by omega) T.k₃ (s - 1) T.k₂ T.r₂
        h1.2 (by omega) (by have := T.hr₂; omega) hW ancS fun m hm1 hm2 =>
          hanc m (by have := T.hk₃.1; omega) (by have := T.hk₂.2; omega) (by omega))
  · by_cases h2 : T.k₂ < T.k₃
    · have hW : s * T.k₃ + s ≤ s * n := by
        have h := Nat.mul_le_mul_left s
          (show T.k₃ + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
        rw [Nat.mul_add, Nat.mul_one] at h; exact h
      unfold BlockToffoliSpec.step1Gadget BlockToffoliSpec.step1Unitary; dsimp only
      rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
      exact conjByNil_implementsExact _ _ ancS _ _
        (cnotBlockLR_implementsExact (W := s * n) s (by omega) T.k₂ T.r₂ T.k₃ (s - 1)
          h2 (by have := T.hr₂; omega) (by omega) hW ancS fun m hm1 hm2 =>
            hanc m (by have := T.hk₂.1; omega) (by have := T.hk₃.2; omega) (by omega))
    · unfold BlockToffoliSpec.step1Gadget BlockToffoliSpec.step1Unitary; dsimp only
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
      simpa only [LineCircuit.matrix_nil] using
        OneRoundGadget.implementsExact_ofLineCircuit ([] : LineCircuit (s * n))
          (T.wireSupp (by omega))
          (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) ancS

private theorem step2_implementsExact {n s : ℕ} (hs : 3 ≤ s) (T : BlockToffoliSpec n s)
    (ancS : Finset (Fin (s * n)))
    (hanc : ∀ m : ℕ, T.lo ≤ m → ∀ (hm2 : m ≤ T.hi), m ≠ T.k₃ →
      ((T.k₁ < T.k₃ ∧ T.k₃ < T.k₂) ∨ T.k₂ < T.k₃ → m ≠ T.k₃ - 1) →
      (⟨s * m + (s - 1), by
        have h1 : s * (T.hi + 1) ≤ s * n := Nat.mul_le_mul_left s T.hhi
        have h2 : s * m ≤ s * T.hi := Nat.mul_le_mul_left s hm2
        rw [Nat.mul_add, Nat.mul_one] at h1; omega⟩ : Fin (s * n)) ∈ ancS) :
    (T.step2Gadget hs).ImplementsExact ancS (T.step2Unitary hs) := by
  have hW3 : s * T.k₃ + s ≤ s * n := by
    have h := Nat.mul_le_mul_left s
      (show T.k₃ + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
    rw [Nat.mul_add, Nat.mul_one] at h; exact h
  have hW3p : s * (T.k₃ - 1) + s ≤ s * n := by
    have h := Nat.mul_le_mul_left s
      (show (T.k₃ - 1) + 1 ≤ n by have := T.hk₃.2; have := T.hhi; omega)
    rw [Nat.mul_add, Nat.mul_one] at h; exact h
  by_cases h12 : (T.k₁ < T.k₃ ∧ T.k₃ < T.k₂) ∨ T.k₂ < T.k₃
  · unfold BlockToffoliSpec.step2Gadget BlockToffoliSpec.step2Unitary; dsimp only
    rw [dite_eq_left h12, dite_eq_left h12]
    by_cases hlt : T.k₁ < T.k₃ - 1
    · rw [dite_eq_left hlt]
      exact conjByNil_implementsExact _ _ ancS _ _
        (cnotBlockLR_implementsExact (W := s * n) s (by omega) T.k₁ T.r₁ (T.k₃ - 1)
          (s - 1) hlt (by have := T.hr₁; omega) (by omega) hW3p ancS fun m hm1 hm2 =>
            hanc m (by have := T.hk₁.1; omega) (by have := T.hk₃.2; omega) (by omega)
              (fun _ => by omega))
    · rw [dite_eq_right hlt]
      have heq : T.k₁ = T.k₃ - 1 := by
        rcases h12 with h1 | h2
        · omega
        · rcases T.horder with ⟨h12', _⟩ | ⟨h13', _⟩ <;> omega
      convert OneRoundGadget.implementsExact_ofLineCircuit _ _ _ ancS using 1
      rw [matrix_gateSpanCircuit_cnot]; congr 1; apply Fin.ext
      dsimp only [BlockToffoliSpec.wire]; rw [heq]
  · by_cases h3 : T.k₁ < T.k₃
    · unfold BlockToffoliSpec.step2Gadget BlockToffoliSpec.step2Unitary; dsimp only
      rw [dite_eq_right h12, dite_eq_left h3, dite_eq_right h12, dite_eq_left h3]
      exact conjByNil_implementsExact _ _ ancS _ _
        (cnotBlockLR_implementsExact (W := s * n) s (by omega) T.k₁ T.r₁ T.k₃ (s - 1)
          h3 (by have := T.hr₁; omega) (by omega) hW3 ancS fun m hm1 hm2 =>
            hanc m (by have := T.hk₁.1; omega) (by have := T.hk₃.2; omega) (by omega)
              (fun hc => absurd hc h12))
    · unfold BlockToffoliSpec.step2Gadget BlockToffoliSpec.step2Unitary; dsimp only
      rw [dite_eq_right h12, dite_eq_right h3, dite_eq_right h12, dite_eq_right h3]
      simpa only [LineCircuit.matrix_nil] using
        OneRoundGadget.implementsExact_ofLineCircuit ([] : LineCircuit (s * n))
          (T.wireSupp (by omega))
          (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) ancS

/-- Compile any list of block-disjoint long-range Toffoli gates into a 5-step constant-depth
`DynamicLineCircuit (s * n)` (`depth ≤ 88 * s + 27`). -/
noncomputable def parallelToffoliLayer {n s : ℕ} (hs : 3 ≤ s)
    (ts : List (BlockToffoliSpec n s))
    (hdisj : ts.Pairwise fun T₁ T₂ => T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo) :
    DynamicLineCircuit (s * n) :=
  have hws := pairwise_wireSupp_disjoint (by omega : 1 ≤ s) ts hdisj
  let g1 := OneRoundGadget.mergeList (ts.map fun T => T.step1Gadget hs) (by
    rw [List.pairwise_map]; exact hws.imp fun {T₁ T₂} h => by
      simpa [BlockToffoliSpec.step1_supp] using h)
  let g2 := OneRoundGadget.mergeList (ts.map fun T => T.step2Gadget hs) (by
    rw [List.pairwise_map]; exact hws.imp fun {T₁ T₂} h => by
      simpa [BlockToffoliSpec.step2_supp] using h)
  let c3 := LineCircuit.mergeList (ts.map fun T => T.step3LocalCircuit hs) (by
    rw [List.pairwise_map]; exact hws.imp fun {T₁ T₂} h =>
      Disjoint.mono (T₁.step3_supp hs) (T₂.step3_supp hs) h)
  g1.toDynamic.seq (g2.toDynamic.seq
    ((DynamicLineCircuit.ofLineCircuit c3).seq (g2.toDynamic.seq g1.toDynamic)))

theorem parallelToffoliLayer_depth_le {n s : ℕ} (hs : 3 ≤ s)
    (ts : List (BlockToffoliSpec n s))
    (hdisj : ts.Pairwise fun T₁ T₂ => T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo) :
    (parallelToffoliLayer hs ts hdisj).depth ≤ 88 * s + 27 := by
  have hws := pairwise_wireSupp_disjoint (by omega : 1 ≤ s) ts hdisj
  have hpw1 : (ts.map fun T => T.step1Gadget hs).Pairwise
      fun g₁ g₂ => Disjoint g₁.supp g₂.supp := by
    rw [List.pairwise_map]
    exact hws.imp fun {T₁ T₂} h => by simpa [BlockToffoliSpec.step1_supp] using h
  have hpw2 : (ts.map fun T => T.step2Gadget hs).Pairwise
      fun g₁ g₂ => Disjoint g₁.supp g₂.supp := by
    rw [List.pairwise_map]
    exact hws.imp fun {T₁ T₂} h => by simpa [BlockToffoliSpec.step2_supp] using h
  have hpw3 : (ts.map fun T => T.step3LocalCircuit hs).Pairwise
      fun c₁ c₂ => Disjoint c₁.support c₂.support := by
    rw [List.pairwise_map]
    exact hws.imp fun {T₁ T₂} h => Disjoint.mono (T₁.step3_supp hs) (T₂.step3_supp hs) h
  unfold parallelToffoliLayer; dsimp only
  simp only [DynamicLineCircuit.depth_seq, DynamicLineCircuit.depth_ofLineCircuit]
  have hd1 := OneRoundGadget.depth_toDynamic_mergeList_le
    (ts.map fun T => T.step1Gadget hs) hpw1 (d₁ := 12 * s + 3) (d₂ := 4 * s + 2)
    (fun g hg => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hg; exact (T.step1_depth hs).1)
    (fun g hg => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hg; exact (T.step1_depth hs).2)
  have hd2 := OneRoundGadget.depth_toDynamic_mergeList_le
    (ts.map fun T => T.step2Gadget hs) hpw2 (d₁ := 12 * s + 2) (d₂ := 4 * s + 1)
    (fun g hg => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hg; exact (T.step2_depth hs).1)
    (fun g hg => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hg; exact (T.step2_depth hs).2)
  have hd3 := LineCircuit.depth_mergeList_le (ts.map fun T => T.step3LocalCircuit hs) hpw3
    (24 * s + 7) fun C hC => by
      obtain ⟨T, _, rfl⟩ := List.mem_map.mp hC; exact T.step3_depth hs
  omega

theorem parallelToffoliLayer_preservesAncZero {n s : ℕ} (hs : 3 ≤ s)
    (ts : List (BlockToffoliSpec n s)) :
    DynamicLineCircuit.PreservesAncZero (busAncSet s n (by omega))
      (ts.foldr (fun T acc => acc * T.unitary) 1) := by
  refine preservesAncZero_foldr _ ts (fun T => T.unitary) fun T _ => ?_
  rw [DynamicLineCircuit.preservesAncZero_iff]
  intro y x hx ⟨a, ha, hya⟩
  rw [BlockToffoliSpec.unitary, toffoliUnitary_apply, ite_eq_right]
  intro h; subst h
  have hne : a ≠ BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
      (by have := T.hr₃; omega) := by
    rw [mem_busAncSet_iff] at ha
    obtain ⟨m, rfl⟩ := ha
    exact BlockToffoliSpec.wire_ne (n := n) (s := s) m.isLt (by omega)
      (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega) fun h => by
      have := congrArg Prod.snd h; have := T.hr₃; omega
  rw [Function.update_of_ne hne, hx a ha] at hya
  exact Bool.false_ne_true hya

theorem parallelToffoliLayer_implementsUnitary {n s : ℕ} (hs : 3 ≤ s)
    (ts : List (BlockToffoliSpec n s))
    (hdisj : ts.Pairwise fun T₁ T₂ => T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo) :
    (parallelToffoliLayer hs ts hdisj).ImplementsUnitary (busAncSet s n (by omega))
      (ts.foldr (fun T acc => acc * T.unitary) 1) := by
  have hws := pairwise_wireSupp_disjoint (by omega : 1 ≤ s) ts hdisj
  let anc := busAncSet s n (by omega)
  let t1Set : BlockToffoliSpec n s → Finset (Fin (s * n)) := fun T =>
    if (T.k₁ < T.k₃ ∧ T.k₃ < T.k₂) ∨ T.k₂ < T.k₃ then
      {BlockToffoliSpec.wire T.k₃ (s - 1) (by have := T.hk₃.2; have := T.hhi; omega) (by omega)}
    else ∅
  let t2Set : BlockToffoliSpec n s → Finset (Fin (s * n)) := fun T =>
    if (T.k₁ < T.k₃ ∧ T.k₃ < T.k₂) ∨ T.k₂ < T.k₃ then
      {BlockToffoliSpec.wire (T.k₃ - 1) (s - 1) (by have := T.hk₃.2; have := T.hhi; omega)
        (by omega)}
    else if T.k₁ < T.k₃ then
      {BlockToffoliSpec.wire T.k₃ (s - 1) (by have := T.hk₃.2; have := T.hhi; omega) (by omega)}
    else ∅
  have ht1_sub : ∀ T ∈ ts, t1Set T ⊆ T.wireSupp (by omega) := fun T _ q hq => by
    simp only [t1Set] at hq; split_ifs at hq with hc
    · rw [Finset.mem_singleton] at hq; subst hq; rw [BlockToffoliSpec.mem_wireSupp_iff]
      dsimp only [BlockToffoliSpec.wire]
      have := Nat.mul_le_mul_left s T.hk₃.1; have := Nat.mul_le_mul_left s T.hk₃.2; omega
    · simp at hq
  have ht2_sub : ∀ T ∈ ts, t2Set T ⊆ T.wireSupp (by omega) := fun T _ q hq => by
    simp only [t2Set] at hq; split_ifs at hq with hc1 hc2
    · rw [Finset.mem_singleton] at hq; subst hq; rw [BlockToffoliSpec.mem_wireSupp_iff]
      dsimp only [BlockToffoliSpec.wire]
      have hlo_p : T.lo ≤ T.k₃ - 1 := by
        rcases hc1 with h1 | h2
        · have := T.hk₁.1; omega
        · have := T.hk₂.1; omega
      have := Nat.mul_le_mul_left s hlo_p
      have := Nat.mul_le_mul_left s (show T.k₃ - 1 ≤ T.hi by have := T.hk₃.2; omega); omega
    · rw [Finset.mem_singleton] at hq; subst hq; rw [BlockToffoliSpec.mem_wireSupp_iff]
      dsimp only [BlockToffoliSpec.wire]
      have := Nat.mul_le_mul_left s T.hk₃.1; have := Nat.mul_le_mul_left s T.hk₃.2; omega
    · simp at hq
  let ancMid : Finset (Fin (s * n)) := anc \ ts.foldr (fun T acc => t1Set T ∪ acc) ∅
  let ancMid2 : Finset (Fin (s * n)) := ancMid \ ts.foldr (fun T acc => t2Set T ∪ acc) ∅
  let U1 : unitaryGroup (Fin (s * n) → Bool) ℂ :=
    ts.foldr (fun T acc => acc * T.step1Unitary hs) 1
  let U2 : unitaryGroup (Fin (s * n) → Bool) ℂ :=
    ts.foldr (fun T acc => acc * T.step2Unitary hs) 1
  let U3 : unitaryGroup (Fin (s * n) → Bool) ℂ :=
    ts.foldr (fun T acc => acc * (T.step3LocalCircuit hs).matrix) 1
  have hpw1 : (ts.map fun T => T.step1Gadget hs).Pairwise
      fun g₁ g₂ => Disjoint g₁.supp g₂.supp := by
    rw [List.pairwise_map]
    exact hws.imp fun {T₁ T₂} h => by simpa [BlockToffoliSpec.step1_supp] using h
  have hpw2 : (ts.map fun T => T.step2Gadget hs).Pairwise
      fun g₁ g₂ => Disjoint g₁.supp g₂.supp := by
    rw [List.pairwise_map]
    exact hws.imp fun {T₁ T₂} h => by simpa [BlockToffoliSpec.step2_supp] using h
  have hpw3 : (ts.map fun T => T.step3LocalCircuit hs).Pairwise
      fun c₁ c₂ => Disjoint c₁.support c₂.support := by
    rw [List.pairwise_map]
    exact hws.imp fun {T₁ T₂} h => Disjoint.mono (T₁.step3_supp hs) (T₂.step3_supp hs) h
  have hmem_ancMid : ∀ T ∈ ts, ∀ (m : ℕ), T.lo ≤ m → ∀ (hm2 : m ≤ T.hi), m ≠ T.k₃ →
      (⟨s * m + (s - 1), by
        have h1 : s * (T.hi + 1) ≤ s * n := Nat.mul_le_mul_left s T.hhi
        have h2 : s * m ≤ s * T.hi := Nat.mul_le_mul_left s hm2
        rw [Nat.mul_add, Nat.mul_one] at h1; omega⟩ : Fin (s * n)) ∈
        ancMid ∩ T.wireSupp (by omega) := by
    intro T hT m hm1 hm2 hne3
    have hlt : s * m + (s - 1) < s * n := by
      have h1 : s * (T.hi + 1) ≤ s * n := Nat.mul_le_mul_left s T.hhi
      have h2 : s * m ≤ s * T.hi := Nat.mul_le_mul_left s hm2
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    have hw_supp : (⟨s * m + (s - 1), hlt⟩ : Fin (s * n)) ∈ T.wireSupp (by omega) := by
      rw [BlockToffoliSpec.mem_wireSupp_iff]; dsimp only
      have := Nat.mul_le_mul_left s hm1; have := Nat.mul_le_mul_left s hm2; omega
    have hw_anc : (⟨s * m + (s - 1), hlt⟩ : Fin (s * n)) ∈ anc := by
      rw [mem_busAncSet_iff]; exact ⟨⟨m, by have := T.hhi; omega⟩, rfl⟩
    have hnot1 : (⟨s * m + (s - 1), hlt⟩ : Fin (s * n)) ∉ t1Set T := by
      simp only [t1Set]; split_ifs
      · rw [Finset.mem_singleton]; intro h
        have hv := congrArg Fin.val h; dsimp only [BlockToffoliSpec.wire] at hv
        exact hne3 (Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (by omega))
      · simp
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨hw_anc, not_mem_foldr_targets ts hws t1Set ht1_sub hT hw_supp hnot1⟩, hw_supp⟩
  have hmem_ancMid2 : ∀ T ∈ ts, ∀ (m : ℕ), T.lo ≤ m → ∀ (hm2 : m ≤ T.hi), m ≠ T.k₃ →
      ((T.k₁ < T.k₃ ∧ T.k₃ < T.k₂) ∨ T.k₂ < T.k₃ → m ≠ T.k₃ - 1) →
      (⟨s * m + (s - 1), by
        have h1 : s * (T.hi + 1) ≤ s * n := Nat.mul_le_mul_left s T.hhi
        have h2 : s * m ≤ s * T.hi := Nat.mul_le_mul_left s hm2
        rw [Nat.mul_add, Nat.mul_one] at h1; omega⟩ : Fin (s * n)) ∈
        ancMid2 ∩ T.wireSupp (by omega) := by
    intro T hT m hm1 hm2 hne3 hneP
    have hlt : s * m + (s - 1) < s * n := by
      have h1 : s * (T.hi + 1) ≤ s * n := Nat.mul_le_mul_left s T.hhi
      have h2 : s * m ≤ s * T.hi := Nat.mul_le_mul_left s hm2
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    have hmid := hmem_ancMid T hT m hm1 hm2 hne3
    have hnot2 : (⟨s * m + (s - 1), hlt⟩ : Fin (s * n)) ∉ t2Set T := by
      simp only [t2Set]; split_ifs with hc1 hc2
      · rw [Finset.mem_singleton]; intro h
        have hv := congrArg Fin.val h; dsimp only [BlockToffoliSpec.wire] at hv
        exact hneP hc1 (Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (by omega))
      · rw [Finset.mem_singleton]; intro h
        have hv := congrArg Fin.val h; dsimp only [BlockToffoliSpec.wire] at hv
        exact hne3 (Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (by omega))
      · simp
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hmid).1,
        not_mem_foldr_targets ts hws t2Set ht2_sub hT (Finset.mem_inter.mp hmid).2 hnot2⟩,
      (Finset.mem_inter.mp hmid).2⟩
  -- `g1` implements `U1` on `ancMid` (hence also on `anc`, since `ancMid ⊆ anc`!).
  have hg1_imp_mid :
      (OneRoundGadget.mergeList (ts.map fun T => T.step1Gadget hs) hpw1).toDynamic.ImplementsUnitary
        ancMid U1 := by
    have hspec := OneRoundGadget.implementsUnitary_mergeList ancMid
      (ts.map fun T => (T.step1Gadget hs, T.step1Unitary hs))
      (by
        rw [List.map_map, List.pairwise_map]
        exact hws.imp fun {T₁ T₂} h => by simpa [BlockToffoliSpec.step1_supp] using h)
      (fun p hp => by
        obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hp
        rw [BlockToffoliSpec.step1_supp]
        exact step1_implementsExact hs T (ancMid ∩ T.wireSupp (by omega)) (hmem_ancMid T hT))
    simp only [List.map_map, Function.comp_def, List.foldr_map] at hspec
    exact hspec
  -- `g2` implements `U2` on `ancMid2` (hence also on `ancMid`!).
  have hg2_imp_mid2 :
      (OneRoundGadget.mergeList (ts.map fun T => T.step2Gadget hs) hpw2).toDynamic.ImplementsUnitary
        ancMid2 U2 := by
    have hspec := OneRoundGadget.implementsUnitary_mergeList ancMid2
      (ts.map fun T => (T.step2Gadget hs, T.step2Unitary hs))
      (by
        rw [List.map_map, List.pairwise_map]
        exact hws.imp fun {T₁ T₂} h => by simpa [BlockToffoliSpec.step2_supp] using h)
      (fun p hp => by
        obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hp
        rw [BlockToffoliSpec.step2_supp]
        exact step2_implementsExact hs T (ancMid2 ∩ T.wireSupp (by omega)) (hmem_ancMid2 T hT))
    simp only [List.map_map, Function.comp_def, List.foldr_map] at hspec
    exact hspec
  have hU1_acts : ∀ T ∈ ts,
    ActsOnlyOn (T.wireSupp (by omega)) (T.step1Unitary hs : Matrix _ _ ℂ) := by
    intro T _; unfold BlockToffoliSpec.step1Unitary; split_ifs with h1 h2
    · refine (actsOnlyOn_cnotUnitary _ _ _).mono fun q hq => ?_
      rw [BlockToffoliSpec.mem_wireSupp_iff]; simp only [Finset.mem_insert,
        Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> dsimp only [BlockToffoliSpec.wire]
      · have := Nat.mul_le_mul_left s T.hk₂.1; have := Nat.mul_le_mul_left s T.hk₂.2
        have := T.hr₂; omega
      · have := Nat.mul_le_mul_left s T.hk₃.1; have := Nat.mul_le_mul_left s T.hk₃.2; omega
    · refine (actsOnlyOn_cnotUnitary _ _ _).mono fun q hq => ?_
      rw [BlockToffoliSpec.mem_wireSupp_iff]; simp only [Finset.mem_insert,
        Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> dsimp only [BlockToffoliSpec.wire]
      · have := Nat.mul_le_mul_left s T.hk₂.1; have := Nat.mul_le_mul_left s T.hk₂.2
        have := T.hr₂; omega
      · have := Nat.mul_le_mul_left s T.hk₃.1; have := Nat.mul_le_mul_left s T.hk₃.2; omega
    · exact ActsOnlyOn.one _
  have hU2_acts : ∀ T ∈ ts,
    ActsOnlyOn (T.wireSupp (by omega)) (T.step2Unitary hs : Matrix _ _ ℂ) := by
    intro T _; unfold BlockToffoliSpec.step2Unitary; split_ifs with h1 h3
    · refine (actsOnlyOn_cnotUnitary _ _ _).mono fun q hq => ?_
      rw [BlockToffoliSpec.mem_wireSupp_iff]; simp only [Finset.mem_insert,
        Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> dsimp only [BlockToffoliSpec.wire]
      · have := Nat.mul_le_mul_left s T.hk₁.1; have := Nat.mul_le_mul_left s T.hk₁.2
        have := T.hr₁; omega
      · have hlo_p : T.lo ≤ T.k₃ - 1 := by
          rcases h1 with h1 | h2
          · have := T.hk₁.1; omega
          · have := T.hk₂.1; omega
        have := Nat.mul_le_mul_left s hlo_p
        have := Nat.mul_le_mul_left s (show T.k₃ - 1 ≤ T.hi by have := T.hk₃.2; omega); omega
    · refine (actsOnlyOn_cnotUnitary _ _ _).mono fun q hq => ?_
      rw [BlockToffoliSpec.mem_wireSupp_iff]; simp only [Finset.mem_insert,
        Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> dsimp only [BlockToffoliSpec.wire]
      · have := Nat.mul_le_mul_left s T.hk₁.1; have := Nat.mul_le_mul_left s T.hk₁.2
        have := T.hr₁; omega
      · have := Nat.mul_le_mul_left s T.hk₃.1; have := Nat.mul_le_mul_left s T.hk₃.2; omega
    · exact ActsOnlyOn.one _
  have hU3_acts : ∀ T ∈ ts,
      ActsOnlyOn (T.wireSupp (by omega)) ((T.step3LocalCircuit hs).matrix : Matrix _ _ ℂ) :=
    fun T _ => (actsOnlyOn_lineCircuit _).mono (T.step3_supp hs)
  have hpres_U1_mid : DynamicLineCircuit.PreservesAncZero ancMid U1 := by
    refine preservesAncZero_foldr ancMid ts (fun T => T.step1Unitary hs) fun T hT => ?_
    rw [DynamicLineCircuit.preservesAncZero_iff]
    intro y x hx ⟨a, ha, hya⟩
    unfold BlockToffoliSpec.step1Unitary; split_ifs with h1 h2
    · rw [cnotUnitary_apply, ite_eq_right]; intro h; subst h
      have hne : a ≠ BlockToffoliSpec.wire T.k₃ (s - 1)
          (by have := T.hk₃.2; have := T.hhi; omega) (by omega) := fun heq =>
        (Finset.mem_sdiff.mp ha).2
          (mem_foldr_union_of_mem ts t1Set hT (by simp [t1Set, Or.inl h1, heq]))
      rw [Function.update_of_ne hne, hx a ha] at hya; exact Bool.false_ne_true hya
    · rw [cnotUnitary_apply, ite_eq_right]; intro h; subst h
      have hne : a ≠ BlockToffoliSpec.wire T.k₃ (s - 1)
          (by have := T.hk₃.2; have := T.hhi; omega) (by omega) := fun heq =>
        (Finset.mem_sdiff.mp ha).2
          (mem_foldr_union_of_mem ts t1Set hT (by simp [t1Set, Or.inr h2, heq]))
      rw [Function.update_of_ne hne, hx a ha] at hya; exact Bool.false_ne_true hya
    · rw [Submonoid.coe_one, Matrix.one_apply, ite_eq_right]
      intro h; subst h; rw [hx a ha] at hya; exact Bool.false_ne_true hya
  have hpres_U2_mid2 : DynamicLineCircuit.PreservesAncZero ancMid2 U2 := by
    refine preservesAncZero_foldr ancMid2 ts (fun T => T.step2Unitary hs) fun T hT => ?_
    rw [DynamicLineCircuit.preservesAncZero_iff]
    intro y x hx ⟨a, ha, hya⟩
    unfold BlockToffoliSpec.step2Unitary; split_ifs with h1 h3
    · rw [cnotUnitary_apply, ite_eq_right]; intro h; subst h
      have hne : a ≠ BlockToffoliSpec.wire (T.k₃ - 1) (s - 1)
          (by have := T.hk₃.2; have := T.hhi; omega) (by omega) := fun heq =>
        (Finset.mem_sdiff.mp ha).2
          (mem_foldr_union_of_mem ts t2Set hT (by simp [t2Set, h1, heq]))
      rw [Function.update_of_ne hne, hx a ha] at hya; exact Bool.false_ne_true hya
    · rw [cnotUnitary_apply, ite_eq_right]; intro h; subst h
      have hne : a ≠ BlockToffoliSpec.wire T.k₃ (s - 1)
          (by have := T.hk₃.2; have := T.hhi; omega) (by omega) := fun heq =>
        (Finset.mem_sdiff.mp ha).2
          (mem_foldr_union_of_mem ts t2Set hT (by
            dsimp only [t2Set]; rw [ite_eq_right h1, ite_eq_left h3, heq]
            exact Finset.mem_singleton_self _))
      rw [Function.update_of_ne hne, hx a ha] at hya; exact Bool.false_ne_true hya
    · rw [Submonoid.coe_one, Matrix.one_apply, ite_eq_right]
      intro h; subst h; rw [hx a ha] at hya; exact Bool.false_ne_true hya
  have hpres_U3_mid2 : DynamicLineCircuit.PreservesAncZero ancMid2 U3 := by
    refine preservesAncZero_foldr ancMid2 ts (fun T => (T.step3LocalCircuit hs).matrix)
      fun T _ => ?_
    rw [DynamicLineCircuit.preservesAncZero_iff]
    intro y x hx ⟨a, ha, hya⟩
    have ha_bus : a ∈ anc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
    have hnot_t : a ≠ BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
        (by have := T.hr₃; omega) := by
      rw [mem_busAncSet_iff] at ha_bus; obtain ⟨m, rfl⟩ := ha_bus
      exact BlockToffoliSpec.wire_ne (n := n) (s := s) m.isLt (by omega)
        (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega) fun h => by
        have := congrArg Prod.snd h; have := T.hr₃; omega
    by_contra hne0
    have hfix : y a = x a := by
      unfold BlockToffoliSpec.step3LocalCircuit at hne0; dsimp only at hne0
      split_ifs at hne0 with h1 h3
      · rw [matrix_localToffoliCircuit _ _ _ _ _ _ _
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by have := congrArg Prod.fst h; omega)
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have := congrArg Prod.snd h; have := T.hr₃; omega)
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have := congrArg Prod.snd h; have := T.hr₃; omega),
          toffoliUnitary_apply] at hne0
        split_ifs at hne0 with heq
        · simpa [Function.update_of_ne hnot_t] using congrFun heq a
        · exact absurd rfl hne0
      · rw [matrix_localToffoliCircuit _ _ _ _ _ _ _
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have := congrArg Prod.snd h; have := T.hr₂; omega)
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have := congrArg Prod.snd h; have := T.hr₃; omega)
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have hk23 : T.k₂ = T.k₃ := by rcases T.horder with ⟨_, h23⟩ | ⟨h13, h32⟩ <;> omega
            have hr : T.r₂ = T.r₃ := congrArg Prod.snd h
            exact T.h23 (Prod.ext hk23 hr)),
          toffoliUnitary_apply] at hne0
        split_ifs at hne0 with heq
        · simpa [Function.update_of_ne hnot_t] using congrFun heq a
        · exact absurd rfl hne0
      · rw [matrix_localToffoliCircuit _ _ _ _ _ _ _
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have hk13 : T.k₁ = T.k₃ := by rcases T.horder with ⟨h12', h23'⟩ | ⟨h13', _⟩ <;> omega
            have hk23 : T.k₂ = T.k₃ := by rcases T.horder with ⟨h12', h23'⟩ | ⟨h13', _⟩ <;> omega
            have hr : T.r₁ = T.r₂ := congrArg Prod.snd h
            exact T.h12 (Prod.ext (hk13.trans hk23.symm) hr))
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have hk13 : T.k₁ = T.k₃ := by rcases T.horder with ⟨h12', h23'⟩ | ⟨h13', _⟩ <;> omega
            have hr : T.r₁ = T.r₃ := congrArg Prod.snd h
            exact T.h13 (Prod.ext hk13 hr))
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have hk23 : T.k₂ = T.k₃ := by rcases T.horder with ⟨h12', h23'⟩ | ⟨h13', _⟩ <;> omega
            have hr : T.r₂ = T.r₃ := congrArg Prod.snd h
            exact T.h23 (Prod.ext hk23 hr)),
          toffoliUnitary_apply] at hne0
        split_ifs at hne0 with heq
        · simpa [Function.update_of_ne hnot_t] using congrFun heq a
        · exact absurd rfl hne0
    rw [hya, hx a ha] at hfix; exact Bool.false_ne_true hfix.symm
  have hU232_eq : U2 * U3 * U2 =
      ts.foldr (fun T acc =>
        acc * (T.step2Unitary hs * (T.step3LocalCircuit hs).matrix * T.step2Unitary hs)) 1 := by
    have h23 := foldr_comm_unitary ts (fun T => T.step2Unitary hs)
      (fun T => (T.step3LocalCircuit hs).matrix) hws hU2_acts hU3_acts
    have h23_acts : ∀ T ∈ ts, ActsOnlyOn (T.wireSupp (by omega))
        ((T.step2Unitary hs * (T.step3LocalCircuit hs).matrix : unitaryGroup _ ℂ) : Matrix _ _ ℂ) :=
      fun T hT => by rw [Submonoid.coe_mul]; exact ActsOnlyOn.mul (hU2_acts T hT) (hU3_acts T hT)
    have h232 := foldr_comm_unitary ts
      (fun T => T.step2Unitary hs * (T.step3LocalCircuit hs).matrix)
      (fun T => T.step2Unitary hs) hws h23_acts hU2_acts
    simpa [U2, U3, h23] using h232
  have hpres_U232_mid : DynamicLineCircuit.PreservesAncZero ancMid (U2 * U3 * U2) := by
    rw [hU232_eq]
    refine preservesAncZero_foldr ancMid ts _ fun T _ => ?_
    rw [DynamicLineCircuit.preservesAncZero_iff]
    intro y x hx ⟨a, ha, hya⟩
    have ha_bus : a ∈ anc := (Finset.mem_sdiff.mp ha).1
    have hnot_t : a ≠ BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
        (by have := T.hr₃; omega) := by
      rw [mem_busAncSet_iff] at ha_bus; obtain ⟨m, rfl⟩ := ha_bus
      exact BlockToffoliSpec.wire_ne (n := n) (s := s) m.isLt (by omega)
        (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega) fun h => by
        have := congrArg Prod.snd h; have := T.hr₃; omega
    by_contra hne0
    have hfix : y a = x a := by
      unfold BlockToffoliSpec.step2Unitary BlockToffoliSpec.step3LocalCircuit at hne0
      dsimp only at hne0
      split_ifs at hne0 with h1 h3
      · rw [matrix_localToffoliCircuit _ _ _ _ _ _ _
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by have := congrArg Prod.fst h; omega)
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have := congrArg Prod.snd h; have := T.hr₃; omega)
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have := congrArg Prod.snd h; have := T.hr₃; omega),
          BlockToffoliSpec.mul_cnot_apply, BlockToffoliSpec.mul_toffoli_apply,
          cnotUnitary_apply] at hne0
        split_ifs at hne0 with heq
        · have ha_eq := congrFun heq a
          by_cases hap : a = BlockToffoliSpec.wire (T.k₃ - 1) (s - 1)
              (by have := T.hk₃.2; have := T.hhi; omega) (by omega)
          · subst hap
            have hne1 : BlockToffoliSpec.wire (n := n) (s := s) T.k₁ T.r₁
                (by have := T.hk₁.2; have := T.hhi; omega) (by have := T.hr₁; omega) ≠
                BlockToffoliSpec.wire (n := n) (s := s) (T.k₃ - 1) (s - 1)
                (by have := T.hk₃.2; have := T.hhi; omega) (by omega) :=
              BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
                have := congrArg Prod.snd h; have := T.hr₁; omega
            have hne2 : BlockToffoliSpec.wire (n := n) (s := s) T.k₁ T.r₁
                (by have := T.hk₁.2; have := T.hhi; omega) (by have := T.hr₁; omega) ≠
                BlockToffoliSpec.wire (n := n) (s := s) T.k₃ T.r₃
                (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega) :=
              BlockToffoliSpec.wire_ne _ _ _ _ T.h13
            simpa [Function.update_self, Function.update_of_ne, hnot_t, hne1, hne2] using ha_eq
          · simpa [Function.update_of_ne, hap, hnot_t] using ha_eq
        · exact absurd rfl hne0
      · rw [matrix_localToffoliCircuit _ _ _ _ _ _ _
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have := congrArg Prod.snd h; have := T.hr₂; omega)
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have := congrArg Prod.snd h; have := T.hr₃; omega)
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have hk23 : T.k₂ = T.k₃ := by rcases T.horder with ⟨_, h23⟩ | ⟨h13, h32⟩ <;> omega
            have hr : T.r₂ = T.r₃ := congrArg Prod.snd h
            exact T.h23 (Prod.ext hk23 hr)),
          BlockToffoliSpec.mul_cnot_apply, BlockToffoliSpec.mul_toffoli_apply,
          cnotUnitary_apply] at hne0
        split_ifs at hne0 with heq
        · have ha_eq := congrFun heq a
          by_cases haw : a = BlockToffoliSpec.wire T.k₃ (s - 1)
              (by have := T.hk₃.2; have := T.hhi; omega) (by omega)
          · subst haw
            have hne1 : BlockToffoliSpec.wire (n := n) (s := s) T.k₁ T.r₁
                (by have := T.hk₁.2; have := T.hhi; omega) (by have := T.hr₁; omega) ≠
                BlockToffoliSpec.wire (n := n) (s := s) T.k₃ (s - 1)
                (by have := T.hk₃.2; have := T.hhi; omega) (by omega) :=
              BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
                have := congrArg Prod.snd h; have := T.hr₁; omega
            have hne2 : BlockToffoliSpec.wire (n := n) (s := s) T.k₁ T.r₁
                (by have := T.hk₁.2; have := T.hhi; omega) (by have := T.hr₁; omega) ≠
                BlockToffoliSpec.wire (n := n) (s := s) T.k₃ T.r₃
                (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega) :=
              BlockToffoliSpec.wire_ne _ _ _ _ T.h13
            simpa [Function.update_self, Function.update_of_ne, hnot_t, hne1, hne2] using ha_eq
          · simpa [Function.update_of_ne, haw, hnot_t] using ha_eq
        · exact absurd rfl hne0
      · rw [one_mul, mul_one, matrix_localToffoliCircuit _ _ _ _ _ _ _
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have hk13 : T.k₁ = T.k₃ := by rcases T.horder with ⟨h12', h23'⟩ | ⟨h13', _⟩ <;> omega
            have hk23 : T.k₂ = T.k₃ := by rcases T.horder with ⟨h12', h23'⟩ | ⟨h13', _⟩ <;> omega
            have hr : T.r₁ = T.r₂ := congrArg Prod.snd h
            exact T.h12 (Prod.ext (hk13.trans hk23.symm) hr))
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have hk13 : T.k₁ = T.k₃ := by rcases T.horder with ⟨h12', h23'⟩ | ⟨h13', _⟩ <;> omega
            have hr : T.r₁ = T.r₃ := congrArg Prod.snd h
            exact T.h13 (Prod.ext hk13 hr))
          (BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have hk23 : T.k₂ = T.k₃ := by rcases T.horder with ⟨h12', h23'⟩ | ⟨h13', _⟩ <;> omega
            have hr : T.r₂ = T.r₃ := congrArg Prod.snd h
            exact T.h23 (Prod.ext hk23 hr)),
          toffoliUnitary_apply] at hne0
        split_ifs at hne0 with heq
        · simpa [Function.update_of_ne, hnot_t] using congrFun heq a
        · exact absurd rfl hne0
    rw [hya, hx a ha] at hfix; exact Bool.false_ne_true hfix.symm
  have hc3_mat : (LineCircuit.mergeList (ts.map fun T => T.step3LocalCircuit hs) hpw3).matrix =
    U3 := by
    rw [LineCircuit.matrix_mergeList, List.foldr_map]
  rw [DynamicLineCircuit.implementsUnitary_iff]
  intro E _ _ ρ hρ
  unfold parallelToffoliLayer; dsimp only
  have hsub1 : ancMid ⊆ anc := Finset.sdiff_subset
  have hsub2 : ancMid2 ⊆ ancMid := Finset.sdiff_subset
  have hρ_mid : DynamicLineCircuit.SupportedOnAncZero ancMid ρ := by
    rw [DynamicLineCircuit.supportedOnAncZero_iff] at hρ ⊢
    intro p q hpq
    exact hρ p q (hpq.imp (fun ⟨a, ha, h⟩ => ⟨a, hsub1 ha, h⟩)
      (fun ⟨a, ha, h⟩ => ⟨a, hsub1 ha, h⟩))
  have hρ1 : DynamicLineCircuit.SupportedOnAncZero ancMid
      (unitaryChannel (onFirst (κ := E) U1) ρ) :=
    DynamicLineCircuit.supportedOnAncZero_unitaryChannel hpres_U1_mid hρ_mid
  have hρ1_2 : DynamicLineCircuit.SupportedOnAncZero ancMid2
      (unitaryChannel (onFirst (κ := E) U1) ρ) := by
    rw [DynamicLineCircuit.supportedOnAncZero_iff] at hρ1 ⊢
    intro p q hpq
    exact hρ1 p q (hpq.imp (fun ⟨a, ha, h⟩ => ⟨a, hsub2 ha, h⟩)
      (fun ⟨a, ha, h⟩ => ⟨a, hsub2 ha, h⟩))
  have hρ2 : DynamicLineCircuit.SupportedOnAncZero ancMid2
      (unitaryChannel (onFirst (κ := E) U2) (unitaryChannel (onFirst (κ := E) U1) ρ)) :=
    DynamicLineCircuit.supportedOnAncZero_unitaryChannel hpres_U2_mid2 hρ1_2
  have hρ3 : DynamicLineCircuit.SupportedOnAncZero ancMid2
      (unitaryChannel (onFirst (κ := E) U3)
        (unitaryChannel (onFirst (κ := E) U2) (unitaryChannel (onFirst (κ := E) U1) ρ))) :=
    DynamicLineCircuit.supportedOnAncZero_unitaryChannel hpres_U3_mid2 hρ2
  have hcomp_chan : ∀ (A B : unitaryGroup (Fin (s * n) → Bool) ℂ)
      (σ : Matrix ((Fin (s * n) → Bool) × E) ((Fin (s * n) → Bool) × E) ℂ),
      unitaryChannel (onFirst (κ := E) A) (unitaryChannel (onFirst (κ := E) B) σ) =
        unitaryChannel (onFirst (κ := E) (A * B)) σ := fun A B σ => by
    simp only [unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst, Submonoid.coe_mul]
    have hmul : (A.val ⊗ₖ (1 : Matrix E E ℂ)) * (B.val ⊗ₖ (1 : Matrix E E ℂ)) =
        (A.val * B.val) ⊗ₖ (1 : Matrix E E ℂ) := by
      rw [← Matrix.mul_kronecker_mul A.val B.val 1 1, Matrix.mul_one]
    calc (A.val ⊗ₖ (1 : Matrix E E ℂ)) *
          ((B.val ⊗ₖ (1 : Matrix E E ℂ)) * σ * (B.val ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
          (A.val ⊗ₖ (1 : Matrix E E ℂ))ᴴ
        = ((A.val ⊗ₖ (1 : Matrix E E ℂ)) * (B.val ⊗ₖ (1 : Matrix E E ℂ))) * σ *
          ((A.val ⊗ₖ (1 : Matrix E E ℂ)) * (B.val ⊗ₖ (1 : Matrix E E ℂ)))ᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmul]
  have hρ4 : DynamicLineCircuit.SupportedOnAncZero ancMid
      (unitaryChannel (onFirst (κ := E) U2) (unitaryChannel (onFirst (κ := E) U3)
        (unitaryChannel (onFirst (κ := E) U2) (unitaryChannel (onFirst (κ := E) U1) ρ)))) := by
    rw [hcomp_chan, hcomp_chan]
    exact DynamicLineCircuit.supportedOnAncZero_unitaryChannel hpres_U232_mid hρ1
  rw [DynamicLineCircuit.implementsUnitary_iff] at hg1_imp_mid hg2_imp_mid2
  simp only [DynamicLineCircuit.applyChannelExt_seq,
    DynamicLineCircuit.applyChannelExt_ofLineCircuit, hc3_mat]
  rw [hg1_imp_mid E ρ hρ_mid, hg2_imp_mid2 E _ hρ1_2, hg2_imp_mid2 E _ hρ3,
    hg1_imp_mid E _ hρ4, hcomp_chan, hcomp_chan, hcomp_chan, hcomp_chan]
  have hprod_eq : ∀ y x : Fin (s * n) → Bool, (∀ a ∈ anc, x a = false) →
      ((U1 * U2 * U3 * U2 * U1 : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
        ((ts.foldr (fun T acc => acc * T.unitary) 1 : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x := by
    have hfive_fold : U1 * U2 * U3 * U2 * U1 =
        ts.foldr (fun T acc => acc * (T.step1Unitary hs * T.step2Unitary hs *
          (T.step3LocalCircuit hs).matrix * T.step2Unitary hs * T.step1Unitary hs)) 1 := by
      have hU232_acts : ∀ T ∈ ts, ActsOnlyOn (T.wireSupp (by omega))
          ((T.step2Unitary hs * (T.step3LocalCircuit hs).matrix * T.step2Unitary hs :
            unitaryGroup _ ℂ) : Matrix _ _ ℂ) := fun T hT => by
        rw [Submonoid.coe_mul, Submonoid.coe_mul]
        exact ActsOnlyOn.mul (ActsOnlyOn.mul (hU2_acts T hT) (hU3_acts T hT)) (hU2_acts T hT)
      have hleft : U1 * (U2 * U3 * U2) =
          ts.foldr (fun T acc => acc * (T.step1Unitary hs * (T.step2Unitary hs *
            (T.step3LocalCircuit hs).matrix * T.step2Unitary hs))) 1 := by
        rw [hU232_eq]; exact foldr_comm_unitary ts _ _ hws hU1_acts hU232_acts
      have hleft_acts : ∀ T ∈ ts, ActsOnlyOn (T.wireSupp (by omega))
          ((T.step1Unitary hs * (T.step2Unitary hs * (T.step3LocalCircuit hs).matrix *
            T.step2Unitary hs) : unitaryGroup _ ℂ) : Matrix _ _ ℂ) := fun T hT => by
        rw [Submonoid.coe_mul]; exact ActsOnlyOn.mul (hU1_acts T hT) (hU232_acts T hT)
      have hfull := foldr_comm_unitary ts _ (fun T => T.step1Unitary hs) hws hleft_acts hU1_acts
      calc U1 * U2 * U3 * U2 * U1
          = U1 * (U2 * U3 * U2) * U1 := by simp only [mul_assoc]
        _ = _ := by rw [hleft, hfull]; congr 1; funext T acc; simp only [mul_assoc]
    rw [hfive_fold]
    have hrec : ∀ (l : List (BlockToffoliSpec n s)) (y x : Fin (s * n) → Bool),
        (∀ a ∈ anc, x a = false) →
        ((l.foldr (fun T acc => acc * (T.step1Unitary hs * T.step2Unitary hs *
            (T.step3LocalCircuit hs).matrix * T.step2Unitary hs * T.step1Unitary hs)) 1 :
          unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
        ((l.foldr (fun T acc => acc * T.unitary) 1 : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x := by
      intro l; induction l with
      | nil => intro _ _ _; rfl
      | cons T rest ih =>
        intro y x hx; rw [List.foldr_cons, List.foldr_cons]
        change ((rest.foldr (fun T acc => acc * (T.step1Unitary hs * T.step2Unitary hs *
            (T.step3LocalCircuit hs).matrix * T.step2Unitary hs * T.step1Unitary hs)) 1 :
              unitaryGroup _ ℂ).val * (T.step1Unitary hs * T.step2Unitary hs *
            (T.step3LocalCircuit hs).matrix * T.step2Unitary hs * T.step1Unitary hs :
              unitaryGroup _ ℂ).val) y x =
          ((rest.foldr (fun T acc => acc * T.unitary) 1 : unitaryGroup _ ℂ).val *
            T.unitary.val) y x
        rw [Matrix.mul_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun z _ => ?_
        have hT := T.five_step_eq_unitary hs z x fun m _ _ =>
          hx _ (by rw [mem_busAncSet_iff]; exact ⟨⟨m, by have := T.hhi; omega⟩, rfl⟩)
        rw [hT]
        by_cases hzu : (T.unitary : Matrix _ _ ℂ) z x = 0
        · simp [hzu]
        · have hz_anc : ∀ a ∈ anc, z a = false := fun a ha => by
            rw [BlockToffoliSpec.unitary, toffoliUnitary_apply] at hzu
            split_ifs at hzu with hzeq
            · have hne : a ≠ BlockToffoliSpec.wire T.k₃ T.r₃
                  (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega) := by
                rw [mem_busAncSet_iff] at ha; obtain ⟨m, rfl⟩ := ha
                exact BlockToffoliSpec.wire_ne (n := n) (s := s) m.isLt (by omega)
                  (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega) fun h => by
                  have := congrArg Prod.snd h; have := T.hr₃; omega
              rw [hzeq, Function.update_of_ne hne, hx a ha]
            · exact absurd rfl hzu
          rw [ih y z hz_anc]
    exact hrec ts
  rw [DynamicLineCircuit.supportedOnAncZero_iff] at hρ; ext ⟨y₁, e₁⟩ ⟨y₂, e₂⟩
  simp only [unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : ∀ a ∈ anc, t.1 a = false
  · by_cases hr : ∀ a ∈ anc, r.1 a = false
    · rw [hprod_eq y₁ t.1 ht, hprod_eq y₂ r.1 hr]
    · push Not at hr; obtain ⟨a, ha, hrt⟩ := hr
      rw [hρ t r (Or.inr ⟨a, ha, Bool.eq_true_of_not_eq_false hrt⟩)]; ring
  · push Not at ht; obtain ⟨a, ha, htt⟩ := ht
    rw [hρ t r (Or.inl ⟨a, ha, Bool.eq_true_of_not_eq_false htt⟩)]; ring

end Papers.arxiv_2504_20832
