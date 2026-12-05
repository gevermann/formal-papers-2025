module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.ExactQFTCircuit
public import Papers.arxiv_2505_00701.ToffoliDecomp

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Ancilla Draper Fourier Adders and Block Generate/Propagate Extractors

This module constructs zero-ancilla `ArityBounded 2` Fourier-basis (Draper) addition circuits and
block generate/propagate (`g`, `p`) extractors used as the leaf subroutines inside the log-depth,
sublinear-ancilla blocked quantum adders of Section 4 of `arXiv:2505.00701`.

## Main definitions

* `Papers.arxiv_2505_00701.exactQftLittleCircuit`: `s`-qubit exact QFT with little-endian input
  and big-endian output (`depth = 4 * s`, `gateCount ≤ 2 * s^2 + s`, `ArityBounded 2`).
* `Papers.arxiv_2505_00701.draperConstPhaseLayer`: single-layer `s`-qubit phase rotation
  `diag(exp(2πi · r · big(y) / 2^s))` (depth `1`, `s` gates).
* `Papers.arxiv_2505_00701.draperQuantPhaseCircuit`: depth-`(sA + sB)` two-qubit phase circuit
  `diag(exp(2πi · little(a) · big(y) / 2^sB))` (`sA * sB` gates).
* `Papers.arxiv_2505_00701.draperConstAddCircuit`,
  `Papers.arxiv_2505_00701.draperQuantConstAddCircuit`,
  `Papers.arxiv_2505_00701.draperQuantAddCarryCircuit`: zero-ancilla Draper adders (with
  classical constant, quantum addend, and/or carry qubit).
* `Papers.arxiv_2505_00701.blockConstGPCircuit`,
  `Papers.arxiv_2505_00701.blockQuantGPCircuit`: zero-ancilla block `(g, p)` extractors for
  classical-quantum and quantum-quantum addition.

## Main results

* `Papers.arxiv_2505_00701.eval_draperConstAddCircuit_ket`,
  `Papers.arxiv_2505_00701.eval_draperQuantConstAddCircuit_ket`,
  `Papers.arxiv_2505_00701.eval_draperQuantAddCarryCircuit_ket`: exact modular addition
  actions on computational basis states.
* `Papers.arxiv_2505_00701.eval_blockConstGPCircuit_ket`,
  `Papers.arxiv_2505_00701.eval_blockQuantGPCircuit_ket`: exact `(g, p)` extraction restoring
  the input registers cleanly.
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Little-Endian Exact QFT and Bit-Slice Helpers -/

section LittleEndianQFT

/-- Little-endian `s`-qubit exact QFT circuit obtained by reversing the wires of
`exactQftNN1DCircuit s`: input `x` is little-endian, output `y` is big-endian. -/
noncomputable def exactQftLittleCircuit (s : ℕ) : LayeredCircuit s :=
  (exactQftNN1DCircuit s).mapWires Fin.revPerm.toEmbedding

theorem depth_exactQftLittleCircuit (s : ℕ) : (exactQftLittleCircuit s).depth = 4 * s := by
  rw [exactQftLittleCircuit, LayeredCircuit.depth_mapWires, depth_exactQftNN1DCircuit]

theorem gateCount_exactQftLittleCircuit_le (s : ℕ) :
    (exactQftLittleCircuit s).gateCount ≤ 2 * (s * s) + s := by
  rw [exactQftLittleCircuit, LayeredCircuit.gateCount_mapWires]
  exact gateCount_exactQftNN1DCircuit_le s

theorem arityBounded_exactQftLittleCircuit (s : ℕ) :
    (exactQftLittleCircuit s).ArityBounded 2 :=
  LayeredCircuit.arityBounded_mapWires _ (arityBounded_exactQftNN1DCircuit s)

/-- Explicit matrix entry of `exactQftLittleCircuit s`:
`exp(2πi · little(x) · big(y) / 2^s) / √(2^s)`. -/
theorem matrix_exactQftLittleCircuit_apply (s : ℕ) (y x : Fin s → Bool) :
    ((exactQftLittleCircuit s).matrix : Matrix (Fin s → Bool) (Fin s → Bool) ℂ) y x =
      Complex.exp (2 * π * Complex.I * (bitsToNatLittle x : ℂ) * (bitsToNatBig y : ℂ) /
          ((2 ^ s : ℕ) : ℂ)) /
        (Real.sqrt ((2 ^ s : ℕ) : ℝ) : ℂ) := by
  rw [exactQftLittleCircuit, LayeredCircuit.matrix_mapWires, matrix_exactQftNN1DCircuit,
    place_apply]
  have hsurj : ∀ j : Fin s, (¬∃ i : Fin s, Fin.revPerm.toEmbedding i = j) → y j = x j :=
    fun j hj => absurd ⟨j.rev, by simp⟩ hj
  rw [ite_eq_left hsurj, qftBitRev_apply]
  have h1 : bitsToNatBig (x ∘ Fin.revPerm.toEmbedding) = bitsToNatLittle x :=
    bitsToNatBig_comp_rev x
  have h2 : bitsToNatLittle (y ∘ Fin.revPerm.toEmbedding) = bitsToNatBig y :=
    bitsToNatLittle_comp_rev y
  rw [h1, h2]

/-- Splitting `natToBitsLittle (s + 1) v` (for `v < 2^(s + 1)`) into low `s` bits and top bit. -/
theorem natToBitsLittle_succ_eq_append (s v : ℕ) (hv : v < 2 ^ (s + 1)) :
    natToBitsLittle (s + 1) v =
      Fin.append (natToBitsLittle s (v % 2 ^ s)) (fun _ : Fin 1 => decide (2 ^ s ≤ v)) := by
  let u : Fin (s + 1) → Bool :=
    Fin.append (natToBitsLittle s (v % 2 ^ s)) (fun _ : Fin 1 => decide (2 ^ s ≤ v))
  have hbits : bitsToNatLittle u = v := by
    rw [bitsToNatLittle_add]
    have h1 : (fun i : Fin s => u (Fin.castAdd 1 i)) = natToBitsLittle s (v % 2 ^ s) := by
      funext i; simp [u]
    have h2 : bitsToNatLittle (fun j : Fin 1 => u (Fin.natAdd s j)) =
        if 2 ^ s ≤ v then 1 else 0 := by
      rw [bitsToNatLittle_eq_sum]; rw [Fin.sum_univ_one]; simp [u]
    rw [h1, h2, bitsToNatLittle_natToBitsLittle s (Nat.mod_lt v (by positivity))]
    rw [pow_succ'] at hv
    by_cases hge : 2 ^ s ≤ v
    · have hmod : v % 2 ^ s = v - 2 ^ s := by
        have hpos : 0 < 2 ^ s := by positivity
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      simp [hge, hmod]
    · rw [Nat.mod_eq_of_lt (by omega)]; simp [hge]
  conv_lhs => rw [← hbits]
  exact natToBitsLittle_bitsToNatLittle u

/-- Low `s` bits of `natToBitsLittle (s + 1) v` (for `v < 2^(s + 1)`) equal
`natToBitsLittle s (v % 2^s)`. -/
theorem natToBitsLittle_succ_castSucc (s v : ℕ) (hv : v < 2 ^ (s + 1)) (i : Fin s) :
    natToBitsLittle (s + 1) v i.castSucc = natToBitsLittle s (v % 2 ^ s) i := by
  rw [natToBitsLittle_succ_eq_append s v hv]
  exact Fin.append_left _ _ i

/-- Top bit of `natToBitsLittle (s + 1) v` (for `v < 2^(s + 1)`) is `decide (2^s ≤ v)`. -/
theorem natToBitsLittle_succ_last (s v : ℕ) (hv : v < 2 ^ (s + 1)) :
    natToBitsLittle (s + 1) v (Fin.last s) = decide (2 ^ s ≤ v) := by
  rw [natToBitsLittle_succ_eq_append s v hv]
  have hlast : Fin.last s = Fin.natAdd s 0 := Fin.ext (by simp)
  rw [hlast, Fin.append_right]

/-- Appending a `false` high bit preserves `bitsToNatLittle`. -/
theorem bitsToNatLittle_append_false {s : ℕ} (b : Fin s → Bool) :
    bitsToNatLittle (Fin.append b (fun _ : Fin 1 => false)) = bitsToNatLittle b := by
  rw [bitsToNatLittle_add]
  have h1 : (fun i : Fin s => Fin.append b (fun _ : Fin 1 => false) (Fin.castAdd 1 i)) = b := by
    funext i; simp
  have h2 : bitsToNatLittle (fun j : Fin 1 => Fin.append b (fun _ : Fin 1 => false)
      (Fin.natAdd s j)) = 0 := by
    rw [bitsToNatLittle_eq_sum, Fin.sum_univ_one]; simp
  rw [h1, h2, mul_zero, add_zero]

/-- Little-endian value of a 1-bit string `c : Fin 1 → Bool`. -/
theorem bitsToNatLittle_one (c : Fin 1 → Bool) :
    bitsToNatLittle c = if c 0 then 1 else 0 := by
  rw [bitsToNatLittle_eq_sum, Fin.sum_univ_one]
  simp

end LittleEndianQFT

/-! ### Core Draper Phase-Shift Identity -/

section CoreDraper

/-- **Master Draper Fourier-addition theorem** on `k + s` qubits:
sandwiching a diagonal phase circuit `D` with diagonal
`exp(2πi · shift(a) · big(y) / 2^s)` between `QFT_s` and `QFT_s⁻¹` on the second register
maps `|a, b⟩ ↦ |a, (b + shift a) mod 2^s⟩` in little-endian encoding. -/
theorem eval_draper_ctrl_ket {k s : ℕ} (D : LayeredCircuit (k + s))
    (shift : (Fin k → Bool) → ℕ)
    (hD : ∀ y x : Fin (k + s) → Bool,
      (D.matrix : Matrix (Fin (k + s) → Bool) (Fin (k + s) → Bool) ℂ) y x =
        if y = x then
          Complex.exp (2 * π * Complex.I *
            (shift (fun i : Fin k => x (Fin.castAdd s i)) : ℂ) *
            (bitsToNatBig (fun j : Fin s => x (Fin.natAdd k j)) : ℂ) /
            ((2 ^ s : ℕ) : ℂ))
        else 0)
    (a : Fin k → Bool) (b : Fin s → Bool) :
    let Q : LayeredCircuit (k + s) := (exactQftLittleCircuit s).mapWires (rightBlockEmb k s)
    (LayeredCircuit.concat [Q, D, Q.inv]).eval (ket (Fin.append a b)) =
      ket (Fin.append a (natToBitsLittle s ((bitsToNatLittle b + shift a) % 2 ^ s))) := by
  dsimp only
  let Q : LayeredCircuit (k + s) := (exactQftLittleCircuit s).mapWires (rightBlockEmb k s)
  let b' : Fin s → Bool := natToBitsLittle s ((bitsToNatLittle b + shift a) % 2 ^ s)
  simp only [eval_concat_cons, eval_concat_nil]
  have hmid : D.eval (Q.eval (ket (Fin.append a b))) = Q.eval (ket (Fin.append a b')) := by
    ext z
    have hDz : (D.eval (Q.eval (ket (Fin.append a b)))).ofLp z =
        Complex.exp (2 * π * Complex.I *
          (shift (fun i : Fin k => z (Fin.castAdd s i)) : ℂ) *
          (bitsToNatBig (fun j : Fin s => z (Fin.natAdd k j)) : ℂ) /
          ((2 ^ s : ℕ) : ℂ)) *
        (Q.eval (ket (Fin.append a b))).ofLp z := by
      rw [layeredCircuit_eval_eq, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single z]
      · rw [hD z z, ite_eq_left rfl]
      · intro w _ hw; rw [hD z w, ite_eq_right (Ne.symm hw), zero_mul]
      · intro h; exact absurd (Finset.mem_univ z) h
    have hQz : ∀ u : Fin s → Bool,
        (Q.eval (ket (Fin.append a u))).ofLp z =
          if (fun i : Fin k => z (Fin.castAdd s i)) = a then
            ((exactQftLittleCircuit s).matrix : Matrix _ _ ℂ)
              (fun j : Fin s => z (Fin.natAdd k j)) u
          else 0 := fun u => by
      rw [layeredCircuit_eval_eq, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Q, LayeredCircuit.matrix_mapWires, place_apply]
      have hiff : (∀ j : Fin (k + s), (¬∃ i : Fin s, rightBlockEmb k s i = j) →
            z j = Fin.append a u j) ↔ (fun i : Fin k => z (Fin.castAdd s i)) = a := by
        constructor
        · intro h
          funext i
          have hni : ¬∃ j : Fin s, rightBlockEmb k s j = Fin.castAdd s i := by
            rintro ⟨j, hj⟩
            have hv := congrArg Fin.val hj
            simp only [rightBlockEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
            omega
          simpa using h (Fin.castAdd s i) hni
        · intro h j hj
          refine Fin.addCases (motive := fun j =>
              (¬∃ i : Fin s, rightBlockEmb k s i = j) → z j = Fin.append a u j)
            (fun i _ => by simpa using congrFun h i)
            (fun i hi => absurd ⟨i, rightBlockEmb_apply k s i⟩ hi) j hj
      by_cases ha : (fun i : Fin k => z (Fin.castAdd s i)) = a
      · rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha]
        have hcomp : Fin.append a u ∘ rightBlockEmb k s = u := by funext j; simp
        have hcomp2 : z ∘ rightBlockEmb k s = fun j : Fin s => z (Fin.natAdd k j) := by
          funext j; simp [rightBlockEmb_apply]
        rw [hcomp, hcomp2]
      · rw [ite_eq_right (fun h => ha (hiff.mp h)), ite_eq_right ha]
    rw [hDz, hQz b, hQz b']
    by_cases ha : (fun i : Fin k => z (Fin.castAdd s i)) = a
    · rw [ite_eq_left ha, ite_eq_left ha, ha, matrix_exactQftLittleCircuit_apply,
        matrix_exactQftLittleCircuit_apply]
      rw [mul_div_assoc', ← Complex.exp_add]
      congr 1
      set y : Fin s → Bool := fun j => z (Fin.natAdd k j)
      have hb' : bitsToNatLittle b' = (bitsToNatLittle b + shift a) % 2 ^ s :=
        bitsToNatLittle_natToBitsLittle s (Nat.mod_lt _ (by positivity))
      have hdiv : bitsToNatLittle b + shift a =
          bitsToNatLittle b' + 2 ^ s * ((bitsToNatLittle b + shift a) / 2 ^ s) := by
        rw [hb', Nat.mod_add_div]
      have hpow : ((2 ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hexp_eq :
          2 * (π : ℂ) * Complex.I * (shift a : ℂ) * (bitsToNatBig y : ℂ) / ((2 ^ s : ℕ) : ℂ) +
            2 * (π : ℂ) * Complex.I * (bitsToNatLittle b : ℂ) * (bitsToNatBig y : ℂ) /
              ((2 ^ s : ℕ) : ℂ) =
          2 * (π : ℂ) * Complex.I * (bitsToNatLittle b' : ℂ) * (bitsToNatBig y : ℂ) /
              ((2 ^ s : ℕ) : ℂ) +
            2 * (π : ℂ) * Complex.I *
              ((((bitsToNatLittle b + shift a) / 2 ^ s) * bitsToNatBig y : ℕ) : ℂ) := by
        have hcast : ((bitsToNatLittle b : ℂ) + (shift a : ℂ)) =
            (bitsToNatLittle b' : ℂ) +
              (2 : ℂ) ^ s * (((bitsToNatLittle b + shift a) / 2 ^ s : ℕ) : ℂ) := by
          have h0 : ((bitsToNatLittle b + shift a : ℕ) : ℂ) =
              ((bitsToNatLittle b' + 2 ^ s * ((bitsToNatLittle b + shift a) / 2 ^ s) : ℕ) : ℂ) :=
            congrArg Nat.cast hdiv
          push_cast at h0
          exact h0
        field_simp [hpow]
        push_cast
        linear_combination (bitsToNatBig y : ℂ) * hcast
      rw [hexp_eq, Complex.exp_add, exp_two_pi_I_nat, mul_one]
    · rw [ite_eq_right ha, ite_eq_right ha, mul_zero]
  rw [hmid, layeredCircuit_eval_eq, layeredCircuit_eval_eq, LayeredCircuit.matrix_inv,
    ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]

end CoreDraper

/-! ### Diagonal Phase Circuits (Classical Constant & Quantum Controlled) -/

section PhaseCircuits

/-- Single-qubit phase angle for bit `j` of an `s`-bit big-endian Fourier state when adding
classical constant `r`: `2π · r · 2^{s - 1 - j} / 2^s`. -/
noncomputable def draperConstAngle (s r j : ℕ) : ℝ :=
  2 * π * (r : ℝ) * ((2 ^ (s - 1 - j) : ℕ) : ℝ) / ((2 ^ s : ℕ) : ℝ)

/-- Single parallel layer of `s` single-qubit phase gates implementing
`diag(exp(2πi · r · big(x) / 2^s))` on `s` qubits (`depth = 1`, `gateCount = s`,
`ArityBounded 1`). -/
noncomputable def draperConstPhaseLayer (s r : ℕ) : LayeredCircuit s where
  layers :=
    [ (List.finRange s).map fun j =>
        { arity := 1
          gate := phaseGate (draperConstAngle s r j.val)
          wires := wireSingle j } ]
  valid := by
    intro L hL
    simp only [List.mem_singleton] at hL; subst hL
    rw [isParallelLayer_iff, List.pairwise_map]
    refine (List.nodup_finRange s).imp fun {j₁ j₂} hne a b heq => ?_
    simp only [wireSingle_apply] at heq
    exact hne heq

@[simp] theorem depth_draperConstPhaseLayer (s r : ℕ) :
    (draperConstPhaseLayer s r).depth = 1 := by
  simp [LayeredCircuit.depth_eq_length, draperConstPhaseLayer]

@[simp] theorem gateCount_draperConstPhaseLayer (s r : ℕ) :
    (draperConstPhaseLayer s r).gateCount = s := by
  simp [LayeredCircuit.gateCount_eq_length, LayeredCircuit.toCircuit_eq_flatten,
    draperConstPhaseLayer]

theorem arityBounded_draperConstPhaseLayer (s r : ℕ) :
    (draperConstPhaseLayer s r).ArityBounded 2 := by
  intro L hL g hg
  simp only [draperConstPhaseLayer, List.mem_singleton] at hL; subst hL
  simp only [List.mem_map] at hg
  obtain ⟨j, _, rfl⟩ := hg
  change (1 : ℕ) ≤ 2
  decide

/-- Exact diagonal matrix of `draperConstPhaseLayer s r`. -/
theorem matrix_draperConstPhaseLayer_apply (s r : ℕ) (y x : Fin s → Bool) :
    ((draperConstPhaseLayer s r).matrix : Matrix (Fin s → Bool) (Fin s → Bool) ℂ) y x =
      if y = x then
        Complex.exp (2 * π * Complex.I * (r : ℂ) * (bitsToNatBig x : ℂ) / ((2 ^ s : ℕ) : ℂ))
      else 0 := by
  let φ : PlacedGate s → (Fin s → Bool) → ℂ := fun g z => (g.matrix : Matrix _ _ ℂ) z z
  have hto : (draperConstPhaseLayer s r).toCircuit =
      (List.finRange s).map fun j =>
        ({ arity := 1
           gate := phaseGate (draperConstAngle s r j.val)
           wires := wireSingle j } : PlacedGate s) := by
    simp [LayeredCircuit.toCircuit_eq_flatten, draperConstPhaseLayer]
  have hdiag : ∀ g ∈ (draperConstPhaseLayer s r).toCircuit, ∀ u v,
      (g.matrix : Matrix _ _ ℂ) u v = if u = v then φ g v else 0 := by
    intro g hg u v
    rw [hto, List.mem_map] at hg
    obtain ⟨j, _, rfl⟩ := hg
    change (place (wireSingle j) (phaseGate (draperConstAngle s r j.val)) : Matrix _ _ ℂ) u v = _
    rw [place_phaseGate_apply]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [φ]
      change _ = (place (wireSingle j) (phaseGate (draperConstAngle s r j.val)) :
        Matrix _ _ ℂ) u u
      rw [place_phaseGate_apply, ite_eq_left rfl]
    · rw [ite_eq_right huv, ite_eq_right huv]
  rw [LayeredCircuit.matrix_eq_toCircuit, circuit_matrix_of_diagonal _ φ hdiag y x]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, ite_eq_left rfl, hto, List.map_map, ← Fin.prod_univ_def]
    have hterm : ∀ j : Fin s,
        φ { arity := 1, gate := phaseGate (draperConstAngle s r j.val), wires := wireSingle j } y =
          Complex.exp (if y j then Complex.I * (draperConstAngle s r j.val : ℂ) else 0) :=
      fun j => by
        simp only [φ]
        change (place (wireSingle j) (phaseGate (draperConstAngle s r j.val)) :
          Matrix _ _ ℂ) y y = _
        rw [place_phaseGate_apply, ite_eq_left rfl]
        cases y j <;> simp
    have hprod : (∏ j : Fin s, ((fun g => φ g y) ∘ fun j : Fin s =>
          ({ arity := 1, gate := phaseGate (draperConstAngle s r j.val), wires := wireSingle j } :
            PlacedGate s)) j) =
        ∏ j : Fin s,
          Complex.exp (if y j then Complex.I * (draperConstAngle s r j.val : ℂ) else 0) :=
      Finset.prod_congr rfl fun j _ => hterm j
    rw [hprod, ← Complex.exp_sum]
    congr 1
    simp only [bitsToNatBig, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases y j
    · simp
    · simp only [↓reduceIte, draperConstAngle]; push_cast; ring
  · rw [ite_eq_right hyx, ite_eq_right hyx]

/-- Controlled-phase angle between little-endian bit `a` of register `A` (`sA` qubits) and
big-endian Fourier bit `b` of register `B` (`sB` qubits): `2π · 2^a · 2^{sB - 1 - b} / 2^sB`. -/
noncomputable def draperQuantAngle (sB a b : ℕ) : ℝ :=
  2 * π * ((2 ^ a : ℕ) : ℝ) * ((2 ^ (sB - 1 - b) : ℕ) : ℝ) / ((2 ^ sB : ℕ) : ℝ)

private theorem castAdd_ne_natAdd' {sA sB : ℕ} (a : Fin sA) (b : Fin sB) :
    Fin.castAdd sB a ≠ Fin.natAdd sA b := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Diagonal layer `t` of `draperQuantPhaseCircuit sA sB`, pairing `a` with `b = t - a`. -/
noncomputable def draperQuantPhaseLayer (sA sB : ℕ) (t : Fin (sA + sB)) :
    List (PlacedGate (sA + sB)) :=
  (List.finRange sA).filterMap fun a =>
    if h : a.val ≤ t.val ∧ t.val - a.val < sB then
      let b : Fin sB := ⟨t.val - a.val, h.2⟩
      some
        { arity := 2
          gate := ctrlPhaseGate (draperQuantAngle sB a.val b.val)
          wires := wirePair (Fin.castAdd sB a) (Fin.natAdd sA b) (castAdd_ne_natAdd' a b) }
    else none

private theorem draperQuantPhaseLayer_valid (sA sB : ℕ) (t : Fin (sA + sB)) :
    IsParallelLayer (draperQuantPhaseLayer sA sB t) := by
  rw [isParallelLayer_iff]; unfold draperQuantPhaseLayer
  refine List.pairwise_filterMap.mpr ?_
  refine (List.nodup_finRange sA).imp fun {a₁ a₂} hne g₁ hg₁ g₂ hg₂ => ?_
  split_ifs at hg₁ with h₁
  · injection hg₁ with hg₁; subst hg₁
    split_ifs at hg₂ with h₂
    · injection hg₂ with hg₂; subst hg₂
      intro i j heq
      have hv := congrArg Fin.val heq
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, wirePair_zero, wirePair_one, Fin.val_castAdd,
          Fin.val_natAdd] at hv
      · exact hne (Fin.ext hv)
      · omega
      · omega
      · exact hne (Fin.ext (by omega))

/-- Depth-`(sA + sB)` two-qubit controlled-phase circuit on `sA + sB` qubits implementing
`diag(exp(2πi · little(a) · big(y) / 2^sB))` in `sA * sB` gates and `0` ancillas. -/
noncomputable def draperQuantPhaseCircuit (sA sB : ℕ) : LayeredCircuit (sA + sB) where
  layers := (List.finRange (sA + sB)).map (draperQuantPhaseLayer sA sB)
  valid := by
    intro L hL
    rw [List.mem_map] at hL
    obtain ⟨t, _, rfl⟩ := hL
    exact draperQuantPhaseLayer_valid sA sB t

@[simp] theorem depth_draperQuantPhaseCircuit (sA sB : ℕ) :
    (draperQuantPhaseCircuit sA sB).depth = sA + sB := by
  simp [LayeredCircuit.depth_eq_length, draperQuantPhaseCircuit]

theorem arityBounded_draperQuantPhaseCircuit (sA sB : ℕ) :
    (draperQuantPhaseCircuit sA sB).ArityBounded 2 := by
  intro L hL g hg
  simp only [draperQuantPhaseCircuit, List.mem_map] at hL
  obtain ⟨t, _, rfl⟩ := hL
  simp only [draperQuantPhaseLayer, List.mem_filterMap] at hg
  obtain ⟨a, _, hg⟩ := hg
  split_ifs at hg with h
  · injection hg with hg; subst hg; exact le_rfl

private theorem draperQuantPhaseCircuit_toCircuit_perm (sA sB : ℕ) :
    (draperQuantPhaseCircuit sA sB).toCircuit.Perm
      ((List.finRange sA).flatMap fun a => (List.finRange sB).map fun b =>
        ({ arity := 2
           gate := ctrlPhaseGate (draperQuantAngle sB a.val b.val)
           wires := wirePair (Fin.castAdd sB a) (Fin.natAdd sA b) (castAdd_ne_natAdd' a b) } :
          PlacedGate (sA + sB))) := by
  let mkGate : Fin sA × Fin sB → PlacedGate (sA + sB) := fun p =>
    { arity := 2
      gate := ctrlPhaseGate (draperQuantAngle sB p.1.val p.2.val)
      wires := wirePair (Fin.castAdd sB p.1) (Fin.natAdd sA p.2) (castAdd_ne_natAdd' p.1 p.2) }
  have hL_eq : (draperQuantPhaseCircuit sA sB).toCircuit =
      ((List.finRange (sA + sB)).flatMap fun t =>
        (List.finRange sA).filterMap fun a =>
          if h : a.val ≤ t.val ∧ t.val - a.val < sB then
            some (a, (⟨t.val - a.val, h.2⟩ : Fin sB))
          else none).map mkGate := by
    simp only [LayeredCircuit.toCircuit_eq_flatten, draperQuantPhaseCircuit, List.flatMap_def,
      List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, draperQuantPhaseLayer, List.map_filterMap]
    refine List.filterMap_congr fun a _ => ?_
    split_ifs <;> rfl
  have hR_eq : ((List.finRange sA).flatMap fun a => (List.finRange sB).map fun b =>
        mkGate (a, b)) =
      ((List.finRange sA).flatMap fun a => (List.finRange sB).map fun b => (a, b)).map mkGate := by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun a _ => by rw [List.map_map]; rfl
  rw [hL_eq, hR_eq]
  refine List.Perm.map mkGate ?_
  have hnodupL : ((List.finRange (sA + sB)).flatMap fun t =>
      (List.finRange sA).filterMap fun a =>
        if h : a.val ≤ t.val ∧ t.val - a.val < sB then
          some (a, (⟨t.val - a.val, h.2⟩ : Fin sB))
        else none).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => ?_, ?_⟩
    · refine List.pairwise_filterMap.mpr ?_
      refine (List.nodup_finRange sA).imp fun {a₁ a₂} hne p₁ hp₁ p₂ hp₂ => ?_
      split_ifs at hp₁ with h₁
      · injection hp₁ with hp₁; subst hp₁
        split_ifs at hp₂ with h₂
        · injection hp₂ with hp₂; subst hp₂
          intro heq; exact hne (congrArg Prod.fst heq)
    · refine (List.nodup_finRange (sA + sB)).imp fun {t₁ t₂} hne p hp₁ hp₂ => ?_
      rw [List.mem_filterMap] at hp₁ hp₂
      obtain ⟨a₁, _, hp₁⟩ := hp₁; obtain ⟨a₂, _, hp₂⟩ := hp₂
      split_ifs at hp₁ with h₁
      · injection hp₁ with hp₁
        split_ifs at hp₂ with h₂
        · injection hp₂ with hp₂
          have h1 : a₁ = a₂ := congrArg Prod.fst (hp₁.trans hp₂.symm)
          have h2 : t₁.val - a₁.val = t₂.val - a₂.val :=
            congrArg (fun q : Fin sA × Fin sB => q.2.val) (hp₁.trans hp₂.symm)
          subst h1
          exact hne (Fin.ext (by omega))
  have hnodupR : ((List.finRange sA).flatMap fun a =>
      (List.finRange sB).map fun b => (a, b)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (List.nodup_finRange sB).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
    refine (List.nodup_finRange sA).imp fun {a₁ a₂} hne p hp₁ hp₂ => ?_
    rw [List.mem_map] at hp₁ hp₂
    obtain ⟨b₁, _, rfl⟩ := hp₁; obtain ⟨b₂, _, heq⟩ := hp₂
    exact hne (congrArg Prod.fst heq).symm
  refine (List.perm_ext_iff_of_nodup hnodupL hnodupR).mpr fun p => ?_
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨t, a, hp⟩
    split_ifs at hp with h
    · injection hp with hp; subst hp
      exact ⟨a, ⟨t.val - a.val, h.2⟩, rfl⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨⟨a.val + b.val, by omega⟩, a, ?_⟩
    have hcond : a.val ≤ a.val + b.val ∧ a.val + b.val - a.val < sB := by omega
    rw [dite_eq_left hcond]
    congr 2; ext; dsimp; omega

theorem gateCount_draperQuantPhaseCircuit (sA sB : ℕ) :
    (draperQuantPhaseCircuit sA sB).gateCount = sA * sB := by
  rw [LayeredCircuit.gateCount_eq_length]
  rw [(draperQuantPhaseCircuit_toCircuit_perm sA sB).length_eq]
  simp

/-- Exact diagonal matrix of `draperQuantPhaseCircuit sA sB`. -/
theorem matrix_draperQuantPhaseCircuit_apply (sA sB : ℕ) (y x : Fin (sA + sB) → Bool) :
    ((draperQuantPhaseCircuit sA sB).matrix : Matrix _ _ ℂ) y x =
      if y = x then
        Complex.exp (2 * π * Complex.I *
          (bitsToNatLittle (fun i : Fin sA => x (Fin.castAdd sB i)) : ℂ) *
          (bitsToNatBig (fun j : Fin sB => x (Fin.natAdd sA j)) : ℂ) /
          ((2 ^ sB : ℕ) : ℂ))
      else 0 := by
  let mkGate : Fin sA → Fin sB → PlacedGate (sA + sB) := fun a b =>
    { arity := 2
      gate := ctrlPhaseGate (draperQuantAngle sB a.val b.val)
      wires := wirePair (Fin.castAdd sB a) (Fin.natAdd sA b) (castAdd_ne_natAdd' a b) }
  let φ : PlacedGate (sA + sB) → (Fin (sA + sB) → Bool) → ℂ := fun g z =>
    (g.matrix : Matrix _ _ ℂ) z z
  have hdiag : ∀ g ∈ (draperQuantPhaseCircuit sA sB).toCircuit, ∀ u v,
      (g.matrix : Matrix _ _ ℂ) u v = if u = v then φ g v else 0 := by
    intro g hg u v
    rw [(draperQuantPhaseCircuit_toCircuit_perm sA sB).mem_iff] at hg
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hg
    obtain ⟨a, b, rfl⟩ := hg
    change (place (wirePair (Fin.castAdd sB a) (Fin.natAdd sA b) (castAdd_ne_natAdd' a b))
      (ctrlPhaseGate (draperQuantAngle sB a.val b.val)) : Matrix _ _ ℂ) u v = _
    rw [place_ctrlPhaseGate_apply]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [φ]
      change _ = (place (wirePair (Fin.castAdd sB a) (Fin.natAdd sA b) (castAdd_ne_natAdd' a b))
        (ctrlPhaseGate (draperQuantAngle sB a.val b.val)) : Matrix _ _ ℂ) u u
      rw [place_ctrlPhaseGate_apply, ite_eq_left rfl]
    · rw [ite_eq_right huv, ite_eq_right huv]
  rw [LayeredCircuit.matrix_eq_toCircuit, circuit_matrix_of_diagonal _ φ hdiag y x]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hperm := (draperQuantPhaseCircuit_toCircuit_perm sA sB).map (fun g => φ g y)
    rw [hperm.prod_eq]
    have hprod_flat :
        (((List.finRange sA).flatMap fun a =>
            (List.finRange sB).map fun b => mkGate a b).map (fun g => φ g y)).prod =
          ∏ a : Fin sA, ∏ b : Fin sB,
            Complex.exp (if y (Fin.castAdd sB a) && y (Fin.natAdd sA b) then
              Complex.I * (draperQuantAngle sB a.val b.val : ℂ) else 0) := by
      rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
      have h1 : ∀ a : Fin sA,
          (((List.finRange sB).map fun b => mkGate a b).map (fun g => φ g y)).prod =
            ∏ b : Fin sB,
              Complex.exp (if y (Fin.castAdd sB a) && y (Fin.natAdd sA b) then
                Complex.I * (draperQuantAngle sB a.val b.val : ℂ) else 0) := fun a => by
        rw [List.map_map, ← Fin.prod_univ_def]
        refine Finset.prod_congr rfl fun b _ => ?_
        simp only [Function.comp_apply, φ, mkGate]
        change (place (wirePair (Fin.castAdd sB a) (Fin.natAdd sA b) _)
          (ctrlPhaseGate _) : Matrix _ _ ℂ) y y = _
        rw [place_ctrlPhaseGate_apply, ite_eq_left rfl]
        cases y (Fin.castAdd sB a) <;> cases y (Fin.natAdd sA b) <;> simp
      rw [← Fin.prod_univ_def]
      refine Finset.prod_congr rfl fun a _ => h1 a
    rw [hprod_flat]
    simp_rw [← Complex.exp_sum]
    congr 1
    simp only [bitsToNatLittle_eq_sum, bitsToNatBig_eq_sum, Nat.cast_sum]
    have hrhs :
        2 * (Real.pi : ℂ) * Complex.I *
            (∑ a : Fin sA,
              ((if y (Fin.castAdd sB a) then 2 ^ a.val else 0 : ℕ) : ℂ)) *
            (∑ b : Fin sB,
              ((if y (Fin.natAdd sA b) then 2 ^ (sB - 1 - b.val) else 0 : ℕ) : ℂ)) /
            ((2 ^ sB : ℕ) : ℂ) =
          ∑ a : Fin sA, ∑ b : Fin sB,
            2 * (Real.pi : ℂ) * Complex.I *
              ((if y (Fin.castAdd sB a) then 2 ^ a.val else 0 : ℕ) : ℂ) *
              ((if y (Fin.natAdd sA b) then 2 ^ (sB - 1 - b.val) else 0 : ℕ) : ℂ) /
              ((2 ^ sB : ℕ) : ℂ) := by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    cases y (Fin.castAdd sB a) <;> cases y (Fin.natAdd sA b)
    · simp
    · simp
    · simp
    · simp only [Bool.and_self, ↓reduceIte, draperQuantAngle]; push_cast; ring
  · rw [ite_eq_right hyx, ite_eq_right hyx]

/-- Helper: multiplying two diagonal circuits gives a diagonal circuit with product phases. -/
private theorem matrix_append_diagonal {n : ℕ} (C₁ C₂ : LayeredCircuit n)
    (φ₁ φ₂ : (Fin n → Bool) → ℂ)
    (h₁ : ∀ y x, (C₁.matrix : Matrix _ _ ℂ) y x = if y = x then φ₁ x else 0)
    (h₂ : ∀ y x, (C₂.matrix : Matrix _ _ ℂ) y x = if y = x then φ₂ x else 0)
    (y x : Fin n → Bool) :
    ((C₁.append C₂).matrix : Matrix _ _ ℂ) y x = if y = x then φ₂ x * φ₁ x else 0 := by
  rw [LayeredCircuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, Finset.sum_eq_single y]
    · rw [h₂ y y, h₁ y y, ite_eq_left rfl, ite_eq_left rfl]
    · intro z _ hzy; rw [h₁ z y, ite_eq_right hzy, mul_zero]
    · intro h; exact absurd (Finset.mem_univ y) h
  · rw [ite_eq_right hyx]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzx : z = x
    · subst hzx; rw [h₂ y z, ite_eq_right hyx, zero_mul]
    · rw [h₁ z x, ite_eq_right hzx, mul_zero]

/-- Helper: `mapWires e` preserves diagonality, lifting `φ` to `φ ∘ (· ∘ e)`. -/
private theorem matrix_mapWires_diagonal {k n : ℕ} (C : LayeredCircuit k) (e : Fin k ↪ Fin n)
    (φ : (Fin k → Bool) → ℂ)
    (h : ∀ y x, (C.matrix : Matrix _ _ ℂ) y x = if y = x then φ x else 0)
    (y x : Fin n → Bool) :
    ((C.mapWires e).matrix : Matrix _ _ ℂ) y x = if y = x then φ (x ∘ e) else 0 := by
  rw [LayeredCircuit.matrix_mapWires, place_apply, h]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ j, (¬∃ i, e i = j) → y j = x j
    · rw [ite_eq_left hoff]
      have hne : y ∘ e ≠ x ∘ e := fun hcomp => hyx (funext fun j => by
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj; exact congrFun hcomp i
        · exact hoff j hj)
      rw [ite_eq_right hne]
    · rw [ite_eq_right hoff]

end PhaseCircuits

/-! ### Zero-Ancilla Draper Addition Circuits -/

section DraperCircuits

/-- Zero-ancilla `s`-qubit Draper classical-constant adder:
maps `|b⟩ ↦ |(b + r) mod 2^s⟩` (little-endian), with `depth = 8 * s + 1`,
`gateCount ≤ 4 * s^2 + 3 * s`, and `ArityBounded 2`. -/
noncomputable def draperConstAddCircuit (s r : ℕ) : LayeredCircuit s :=
  LayeredCircuit.concat
    [ exactQftLittleCircuit s
    , draperConstPhaseLayer s r
    , (exactQftLittleCircuit s).inv ]

theorem depth_draperConstAddCircuit (s r : ℕ) :
    (draperConstAddCircuit s r).depth = 8 * s + 1 := by
  unfold draperConstAddCircuit
  simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, LayeredCircuit.depth_inv, depth_exactQftLittleCircuit, depth_draperConstPhaseLayer]
  omega

theorem gateCount_draperConstAddCircuit_le (s r : ℕ) :
    (draperConstAddCircuit s r).gateCount ≤ 4 * (s * s) + 3 * s := by
  unfold draperConstAddCircuit
  simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.gateCount_inv, gateCount_draperConstPhaseLayer]
  have h := gateCount_exactQftLittleCircuit_le s
  omega

theorem arityBounded_draperConstAddCircuit (s r : ℕ) :
    (draperConstAddCircuit s r).ArityBounded 2 := by
  unfold draperConstAddCircuit
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · exact arityBounded_exactQftLittleCircuit s
  · exact arityBounded_draperConstPhaseLayer s r
  · exact LayeredCircuit.arityBounded_inv (arityBounded_exactQftLittleCircuit s)

/-- Exact action of `draperConstAddCircuit s r` on little-endian basis state `|b⟩`. -/
theorem eval_draperConstAddCircuit_ket (s r : ℕ) (b : Fin s → Bool) :
    (draperConstAddCircuit s r).eval (ket b) =
      ket (natToBitsLittle s ((bitsToNatLittle b + r) % 2 ^ s)) := by
  let Q : LayeredCircuit s := exactQftLittleCircuit s
  let D : LayeredCircuit s := draperConstPhaseLayer s r
  let b' : Fin s → Bool := natToBitsLittle s ((bitsToNatLittle b + r) % 2 ^ s)
  unfold draperConstAddCircuit
  simp only [eval_concat_cons, eval_concat_nil]
  have hmid : D.eval (Q.eval (ket b)) = Q.eval (ket b') := by
    ext y
    have hDy : (D.eval (Q.eval (ket b))).ofLp y =
        Complex.exp (2 * π * Complex.I * (r : ℂ) * (bitsToNatBig y : ℂ) / ((2 ^ s : ℕ) : ℂ)) *
          (Q.eval (ket b)).ofLp y := by
      rw [layeredCircuit_eval_eq, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single y]
      · rw [matrix_draperConstPhaseLayer_apply, ite_eq_left rfl]
      · intro w _ hw; rw [matrix_draperConstPhaseLayer_apply, ite_eq_right (Ne.symm hw), zero_mul]
      · intro h; exact absurd (Finset.mem_univ y) h
    have hQy : ∀ u : Fin s → Bool,
        (Q.eval (ket u)).ofLp y = ((exactQftLittleCircuit s).matrix : Matrix _ _ ℂ) y u :=
      fun u => by
        rw [layeredCircuit_eval_eq, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
        simp [ket_apply, Q]
    rw [hDy, hQy b, hQy b', matrix_exactQftLittleCircuit_apply, matrix_exactQftLittleCircuit_apply]
    rw [mul_div_assoc', ← Complex.exp_add]
    congr 1
    have hb' : bitsToNatLittle b' = (bitsToNatLittle b + r) % 2 ^ s :=
      bitsToNatLittle_natToBitsLittle s (Nat.mod_lt _ (by positivity))
    have hdiv : bitsToNatLittle b + r =
        bitsToNatLittle b' + 2 ^ s * ((bitsToNatLittle b + r) / 2 ^ s) := by
      rw [hb', Nat.mod_add_div]
    have hpow : ((2 ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hexp_eq :
        2 * (π : ℂ) * Complex.I * (r : ℂ) * (bitsToNatBig y : ℂ) / ((2 ^ s : ℕ) : ℂ) +
          2 * (π : ℂ) * Complex.I * (bitsToNatLittle b : ℂ) * (bitsToNatBig y : ℂ) /
            ((2 ^ s : ℕ) : ℂ) =
        2 * (π : ℂ) * Complex.I * (bitsToNatLittle b' : ℂ) * (bitsToNatBig y : ℂ) /
            ((2 ^ s : ℕ) : ℂ) +
          2 * (π : ℂ) * Complex.I *
            ((((bitsToNatLittle b + r) / 2 ^ s) * bitsToNatBig y : ℕ) : ℂ) := by
      have hcast : ((bitsToNatLittle b : ℂ) + (r : ℂ)) =
          (bitsToNatLittle b' : ℂ) +
            (2 : ℂ) ^ s * (((bitsToNatLittle b + r) / 2 ^ s : ℕ) : ℂ) := by
        have h0 : ((bitsToNatLittle b + r : ℕ) : ℂ) =
            ((bitsToNatLittle b' + 2 ^ s * ((bitsToNatLittle b + r) / 2 ^ s) : ℕ) : ℂ) :=
          congrArg Nat.cast hdiv
        push_cast at h0
        exact h0
      field_simp [hpow]
      push_cast
      linear_combination (bitsToNatBig y : ℂ) * hcast
    rw [hexp_eq, Complex.exp_add, exp_two_pi_I_nat, mul_one]
  change Q.inv.eval (D.eval (Q.eval (ket b))) = ket b'
  rw [hmid, layeredCircuit_eval_eq, layeredCircuit_eval_eq, LayeredCircuit.matrix_inv,
    ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]

/-- Unified zero-ancilla `(sA + sB)`-qubit Draper adder adding quantum register `a` (`sA` qubits)
plus classical constant `r` into quantum register `b` (`sB` qubits):
`|a, b⟩ ↦ |a, (b + a + r) mod 2^sB⟩`.
Special cases: `sA = 1` gives classical-plus-carry addition, `r = 0` gives quantum-quantum
addition, and `r = 1` gives quantum-quantum addition with `+1`. -/
noncomputable def draperQuantConstAddCircuit (sA sB r : ℕ) : LayeredCircuit (sA + sB) :=
  let Q : LayeredCircuit (sA + sB) := (exactQftLittleCircuit sB).mapWires (rightBlockEmb sA sB)
  let D : LayeredCircuit (sA + sB) :=
    (draperQuantPhaseCircuit sA sB).append
      ((draperConstPhaseLayer sB r).mapWires (rightBlockEmb sA sB))
  LayeredCircuit.concat [Q, D, Q.inv]

theorem depth_draperQuantConstAddCircuit (sA sB r : ℕ) :
    (draperQuantConstAddCircuit sA sB r).depth = sA + 9 * sB + 1 := by
  unfold draperQuantConstAddCircuit
  simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, LayeredCircuit.depth_inv, LayeredCircuit.depth_mapWires, LayeredCircuit.depth_append,
    depth_exactQftLittleCircuit, depth_draperQuantPhaseCircuit, depth_draperConstPhaseLayer]
  omega

theorem gateCount_draperQuantConstAddCircuit_le (sA sB r : ℕ) :
    (draperQuantConstAddCircuit sA sB r).gateCount ≤ 4 * (sB * sB) + sA * sB + 3 * sB := by
  unfold draperQuantConstAddCircuit
  simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.gateCount_inv, LayeredCircuit.gateCount_mapWires,
    LayeredCircuit.gateCount_append, gateCount_draperQuantPhaseCircuit,
    gateCount_draperConstPhaseLayer]
  have h := gateCount_exactQftLittleCircuit_le sB
  omega

theorem arityBounded_draperQuantConstAddCircuit (sA sB r : ℕ) :
    (draperQuantConstAddCircuit sA sB r).ArityBounded 2 := by
  unfold draperQuantConstAddCircuit
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_exactQftLittleCircuit sB)
  · exact LayeredCircuit.arityBounded_append (arityBounded_draperQuantPhaseCircuit sA sB)
      (LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperConstPhaseLayer sB r))
  · exact LayeredCircuit.arityBounded_inv
      (LayeredCircuit.arityBounded_mapWires _ (arityBounded_exactQftLittleCircuit sB))

/-- Exact computational-basis action of `draperQuantConstAddCircuit sA sB r`:
`|a, b⟩ ↦ |a, (b + a + r) mod 2^sB⟩`. -/
theorem eval_draperQuantConstAddCircuit_ket (sA sB r : ℕ)
    (a : Fin sA → Bool) (b : Fin sB → Bool) :
    (draperQuantConstAddCircuit sA sB r).eval (ket (Fin.append a b)) =
      ket (Fin.append a
        (natToBitsLittle sB ((bitsToNatLittle b + bitsToNatLittle a + r) % 2 ^ sB))) := by
  have h := eval_draper_ctrl_ket (k := sA) (s := sB)
    ((draperQuantPhaseCircuit sA sB).append
      ((draperConstPhaseLayer sB r).mapWires (rightBlockEmb sA sB)))
    (fun u => bitsToNatLittle u + r)
    (fun y x => by
      rw [matrix_append_diagonal _ _ _ _
        (matrix_draperQuantPhaseCircuit_apply sA sB)
        (matrix_mapWires_diagonal _ _ _ (matrix_draperConstPhaseLayer_apply sB r))]
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left rfl, ite_eq_left rfl, ← Complex.exp_add]
        congr 1
        have hcomp : y ∘ rightBlockEmb sA sB = fun j : Fin sB => y (Fin.natAdd sA j) := by
          funext j; simp [rightBlockEmb_apply]
        rw [hcomp]
        push_cast; ring
      · rw [ite_eq_right hyx, ite_eq_right hyx])
    a b
  simpa only [draperQuantConstAddCircuit, add_assoc] using h

/-- Embedding of `(a, b)` (`s + s` wires) into `(a, c, b)` (`(s + 1) + s` wires). -/
private def quantAddCarryABEmb (s : ℕ) : Fin (s + s) ↪ Fin ((s + 1) + s) where
  toFun i := ⟨if i.val < s then i.val else i.val + 1, by have := i.isLt; split_ifs <;> omega⟩
  inj' i j h := by
    have hv := congrArg Fin.val h; dsimp at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem quantAddCarryABEmb_val (s : ℕ) (i : Fin (s + s)) :
    (quantAddCarryABEmb s i : ℕ) = if i.val < s then i.val else i.val + 1 :=
  rfl

/-- Embedding of `(c, b)` (`1 + s` wires) into `(a, c, b)` (`(s + 1) + s` wires). -/
private def quantAddCarryCBEmb (s : ℕ) : Fin (1 + s) ↪ Fin ((s + 1) + s) :=
  blockEmb s (by omega)

/-- Zero-ancilla `((s + 1) + s)`-qubit Draper adder adding quantum register `a` (`s` qubits, wires
`[0, s)`) plus carry qubit `c` (wire `s`) into quantum register `b` (`s` qubits, wires
`[s + 1, 2*s + 1)`). -/
noncomputable def draperQuantAddCarryCircuit (s : ℕ) : LayeredCircuit ((s + 1) + s) :=
  let Q : LayeredCircuit ((s + 1) + s) :=
    (exactQftLittleCircuit s).mapWires (rightBlockEmb (s + 1) s)
  let D : LayeredCircuit ((s + 1) + s) :=
    ((draperQuantPhaseCircuit s s).mapWires (quantAddCarryABEmb s)).append
      ((draperQuantPhaseCircuit 1 s).mapWires (quantAddCarryCBEmb s))
  LayeredCircuit.concat [Q, D, Q.inv]

theorem depth_draperQuantAddCarryCircuit (s : ℕ) :
    (draperQuantAddCarryCircuit s).depth = 11 * s + 1 := by
  unfold draperQuantAddCarryCircuit
  simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, LayeredCircuit.depth_inv, LayeredCircuit.depth_mapWires, LayeredCircuit.depth_append,
    depth_exactQftLittleCircuit, depth_draperQuantPhaseCircuit]
  omega

theorem gateCount_draperQuantAddCarryCircuit_le (s : ℕ) :
    (draperQuantAddCarryCircuit s).gateCount ≤ 5 * (s * s) + 3 * s := by
  unfold draperQuantAddCarryCircuit
  simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.gateCount_inv, LayeredCircuit.gateCount_mapWires,
    LayeredCircuit.gateCount_append, gateCount_draperQuantPhaseCircuit]
  have h := gateCount_exactQftLittleCircuit_le s
  omega

theorem arityBounded_draperQuantAddCarryCircuit (s : ℕ) :
    (draperQuantAddCarryCircuit s).ArityBounded 2 := by
  unfold draperQuantAddCarryCircuit
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_exactQftLittleCircuit s)
  · exact LayeredCircuit.arityBounded_append
      (LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperQuantPhaseCircuit s s))
      (LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperQuantPhaseCircuit 1 s))
  · exact LayeredCircuit.arityBounded_inv
      (LayeredCircuit.arityBounded_mapWires _ (arityBounded_exactQftLittleCircuit s))

/-- Exact action of `draperQuantAddCarryCircuit s`:
`|a, c, b⟩ ↦ |a, c, (b + a + c) mod 2^s⟩`. -/
theorem eval_draperQuantAddCarryCircuit_ket (s : ℕ) (a : Fin s → Bool) (c : Bool)
    (b : Fin s → Bool) :
    (draperQuantAddCarryCircuit s).eval (ket (Fin.append (Fin.append a (fun _ : Fin 1 => c)) b)) =
      ket (Fin.append (Fin.append a (fun _ : Fin 1 => c))
        (natToBitsLittle s ((bitsToNatLittle b + bitsToNatLittle a + (if c then 1 else 0)) %
          2 ^ s))) := by
  let shift (ac : Fin (s + 1) → Bool) : ℕ :=
    bitsToNatLittle (fun i : Fin s => ac (Fin.castAdd 1 i)) +
      if ac (Fin.natAdd s 0) then 1 else 0
  have h := eval_draper_ctrl_ket (k := s + 1) (s := s)
    (((draperQuantPhaseCircuit s s).mapWires (quantAddCarryABEmb s)).append
      ((draperQuantPhaseCircuit 1 s).mapWires (quantAddCarryCBEmb s)))
    shift
    (fun y x => by
      rw [matrix_append_diagonal _ _ _ _
        (matrix_mapWires_diagonal _ _ _ (matrix_draperQuantPhaseCircuit_apply s s))
        (matrix_mapWires_diagonal _ _ _ (matrix_draperQuantPhaseCircuit_apply 1 s))]
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left rfl, ite_eq_left rfl, ← Complex.exp_add]
        congr 1
        have hA : (fun i : Fin s => (y ∘ quantAddCarryABEmb s) (Fin.castAdd s i)) =
            (fun i : Fin s => y (Fin.castAdd s (Fin.castAdd 1 i))) := by
          funext i; simp only [Function.comp_apply]
          congr 1; exact Fin.ext (by rw [quantAddCarryABEmb_val]; simp [i.isLt])
        have hB1 : (fun j : Fin s => (y ∘ quantAddCarryABEmb s) (Fin.natAdd s j)) =
            (fun j : Fin s => y (Fin.natAdd (s + 1) j)) := by
          funext j; simp only [Function.comp_apply]
          congr 1; exact Fin.ext (by
            rw [quantAddCarryABEmb_val, Fin.val_natAdd, Fin.val_natAdd, ite_eq_right (by omega)]
            omega)
        have hC : bitsToNatLittle (fun i : Fin 1 => (y ∘ quantAddCarryCBEmb s) (Fin.castAdd s i)) =
            if y (Fin.castAdd s (Fin.natAdd s 0)) then 1 else 0 := by
          rw [bitsToNatLittle_one]
          simp only [Function.comp_apply]
          have hidx : quantAddCarryCBEmb s (Fin.castAdd s 0) = Fin.castAdd s (Fin.natAdd s 0) :=
            Fin.ext (by simp [quantAddCarryCBEmb, blockEmb_apply_val])
          simp only [hidx]
        have hB2 : (fun j : Fin s => (y ∘ quantAddCarryCBEmb s) (Fin.natAdd 1 j)) =
            (fun j : Fin s => y (Fin.natAdd (s + 1) j)) := by
          funext j; simp only [Function.comp_apply]
          congr 1; exact Fin.ext (by simp [quantAddCarryCBEmb, blockEmb_apply_val]; omega)
        rw [hA, hB1, hC, hB2]
        simp only [shift]; push_cast; ring
      · rw [ite_eq_right hyx, ite_eq_right hyx])
    (Fin.append a (fun _ : Fin 1 => c)) b
  have hsh : shift (Fin.append a (fun _ : Fin 1 => c)) =
      bitsToNatLittle a + if c then 1 else 0 := by
    simp [shift]
  simpa only [draperQuantAddCarryCircuit, hsh, add_assoc] using h

end DraperCircuits

/-! ### Block Generate / Propagate Extractor Circuits -/

section BlockGPExtractors

/-- Helper: XOR of `decide (2^s ≤ v)` and `decide (2^s ≤ v + 1)` equals `decide (v = 2^s - 1)`. -/
private theorem decide_ge_xor_succ_eq (s v : ℕ) :
    (decide (2 ^ s ≤ v) ^^ decide (2 ^ s ≤ v + 1)) = decide (v = 2 ^ s - 1) := by
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
  by_cases hge : 2 ^ s ≤ v
  · have hge1 : 2 ^ s ≤ v + 1 := by omega
    have hne : v ≠ 2 ^ s - 1 := by omega
    rw [decide_eq_true hge, decide_eq_true hge1, decide_eq_false hne]; rfl
  · by_cases heq : v = 2 ^ s - 1
    · have hge1 : 2 ^ s ≤ v + 1 := by omega
      rw [decide_eq_false hge, decide_eq_true hge1, decide_eq_true heq]; rfl
    · have hlt1 : ¬2 ^ s ≤ v + 1 := by omega
      rw [decide_eq_false hge, decide_eq_false hlt1, decide_eq_false heq]; rfl

/-- Embedding of `(b, g)` (`s + 1` wires) into `(b, g, p)` (`s + 2` wires). -/
private def constGPBGEmb (s : ℕ) : Fin (s + 1) ↪ Fin (s + 2) where
  toFun i := ⟨i.val, by omega⟩
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val h)

private theorem constGPBGEmb_val (s : ℕ) (i : Fin (s + 1)) : (constGPBGEmb s i : ℕ) = i.val := rfl

/-- Embedding of `b` (`s` wires) into `(b, g, p)` (`s + 2` wires). -/
private def constGPBEmb (s : ℕ) : Fin s ↪ Fin (s + 2) where
  toFun i := ⟨i.val, by omega⟩
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val h)

private theorem constGPBEmb_val (s : ℕ) (i : Fin s) : (constGPBEmb s i : ℕ) = i.val := rfl

/-- Embedding of `(b, p)` (`s + 1` wires) into `(b, g, p)` (`s + 2` wires). -/
private def constGPBPEmb (s : ℕ) : Fin (s + 1) ↪ Fin (s + 2) where
  toFun i := ⟨if i.val < s then i.val else s + 1, by split_ifs <;> omega⟩
  inj' i j h := by
    have hv := congrArg Fin.val h; dsimp at hv
    have hi := i.isLt; have hj := j.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem constGPBPEmb_val (s : ℕ) (i : Fin (s + 1)) :
    (constGPBPEmb s i : ℕ) = if i.val < s then i.val else s + 1 := rfl

/-- Zero-ancilla `(s + 2)`-qubit circuit computing block generate `g = (b + r' ≥ 2^s)` and
propagate `p = (b + r' = 2^s - 1)` for `r' = r % 2^s` on wires `(b, g, p)` while restoring `b`. -/
noncomputable def blockConstGPCircuit (s r : ℕ) : LayeredCircuit (s + 2) :=
  let r' := r % 2 ^ s
  LayeredCircuit.concat
    [ (draperConstAddCircuit (s + 1) r').mapWires (constGPBGEmb s)
    , (draperConstAddCircuit s r').inv.mapWires (constGPBEmb s)
    , (draperConstAddCircuit (s + 1) (r' + 1)).mapWires (constGPBPEmb s)
    , (draperConstAddCircuit s (r' + 1)).inv.mapWires (constGPBEmb s)
    , singlePlacedGate
        (wirePair ⟨s, by omega⟩ ⟨s + 1, by omega⟩
          (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega))
        Gate.cnot ]

theorem depth_blockConstGPCircuit (s r : ℕ) :
    (blockConstGPCircuit s r).depth = 32 * s + 21 := by
  unfold blockConstGPCircuit
  simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, LayeredCircuit.depth_mapWires, LayeredCircuit.depth_inv,
    depth_draperConstAddCircuit, depth_singlePlacedGate]
  omega

theorem gateCount_blockConstGPCircuit_le (s r : ℕ) :
    (blockConstGPCircuit s r).gateCount ≤ 16 * ((s + 1) * (s + 1)) + 12 * (s + 1) + 1 := by
  unfold blockConstGPCircuit
  simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.gateCount_mapWires, LayeredCircuit.gateCount_inv,
    gateCount_singlePlacedGate]
  have h1 := gateCount_draperConstAddCircuit_le (s + 1) (r % 2 ^ s)
  have h2 := gateCount_draperConstAddCircuit_le s (r % 2 ^ s)
  have h3 := gateCount_draperConstAddCircuit_le (s + 1) (r % 2 ^ s + 1)
  have h4 := gateCount_draperConstAddCircuit_le s (r % 2 ^ s + 1)
  have hsq : s * s ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem arityBounded_blockConstGPCircuit (s r : ℕ) :
    (blockConstGPCircuit s r).ArityBounded 2 := by
  unfold blockConstGPCircuit
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperConstAddCircuit _ _)
  · exact LayeredCircuit.arityBounded_mapWires _
      (LayeredCircuit.arityBounded_inv (arityBounded_draperConstAddCircuit _ _))
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperConstAddCircuit _ _)
  · exact LayeredCircuit.arityBounded_mapWires _
      (LayeredCircuit.arityBounded_inv (arityBounded_draperConstAddCircuit _ _))
  · exact arityBounded_singlePlacedGate _ _ le_rfl

/-- Exact computational-basis action of `blockConstGPCircuit s r` starting from `(b, false, false)`:
computes `(b, decide (b + r % 2^s ≥ 2^s), decide (b + r % 2^s = 2^s - 1))`. -/
theorem eval_blockConstGPCircuit_ket (s r : ℕ) (b : Fin s → Bool) :
    let init : Fin (s + 2) → Bool := fun i => if h : i.val < s then b ⟨i.val, h⟩ else false
    let r' := r % 2 ^ s
    let out : Fin (s + 2) → Bool := fun i =>
      if h : i.val < s then b ⟨i.val, h⟩
      else if i.val = s then decide (2 ^ s ≤ bitsToNatLittle b + r')
      else decide (bitsToNatLittle b + r' = 2 ^ s - 1)
    (blockConstGPCircuit s r).eval (ket init) = ket out := by
  dsimp only
  set r' := r % 2 ^ s
  have hr' : r' < 2 ^ s := Nat.mod_lt r (by positivity)
  have hb_lt : bitsToNatLittle b < 2 ^ s := bitsToNatLittle_lt b
  let gBit : Bool := decide (2 ^ s ≤ bitsToNatLittle b + r')
  let pRaw : Bool := decide (2 ^ s ≤ bitsToNatLittle b + r' + 1)
  let init : Fin (s + 2) → Bool := fun i => if h : i.val < s then b ⟨i.val, h⟩ else false
  let st1 : Fin (s + 2) → Bool := fun i =>
    if h : i.val < s then natToBitsLittle s ((bitsToNatLittle b + r') % 2 ^ s) ⟨i.val, h⟩
    else if i.val = s then gBit else false
  let st2 : Fin (s + 2) → Bool := fun i =>
    if h : i.val < s then b ⟨i.val, h⟩ else if i.val = s then gBit else false
  let st3 : Fin (s + 2) → Bool := fun i =>
    if h : i.val < s then natToBitsLittle s ((bitsToNatLittle b + (r' + 1)) % 2 ^ s) ⟨i.val, h⟩
    else if i.val = s then gBit else pRaw
  let st4 : Fin (s + 2) → Bool := fun i =>
    if h : i.val < s then b ⟨i.val, h⟩ else if i.val = s then gBit else pRaw
  have hcomp_init_BG : init ∘ constGPBGEmb s = Fin.append b (fun _ : Fin 1 => false) := by
    funext i
    simp only [Function.comp_apply, init]
    by_cases hi : i.val < s
    · rw [dite_eq_left (by rw [constGPBGEmb_val]; exact hi)]
      have hcast : i = Fin.castAdd 1 ⟨i.val, hi⟩ := Fin.ext rfl
      conv_rhs => rw [hcast, Fin.append_left]
      congr 1
    · rw [dite_eq_right (by rw [constGPBGEmb_val]; exact hi)]
      have hlast : i = Fin.natAdd s 0 := Fin.ext (by have := i.isLt; simp; omega)
      conv_rhs => rw [hlast, Fin.append_right]
  have h1 : ((draperConstAddCircuit (s + 1) r').mapWires (constGPBGEmb s)).eval (ket init) =
      ket st1 := by
    have hlt : bitsToNatLittle b + r' < 2 ^ (s + 1) := by rw [pow_succ']; omega
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp_init_BG, eval_draperConstAddCircuit_ket, bitsToNatLittle_append_false,
        Nat.mod_eq_of_lt hlt]) ?_ ?_
    · intro j hj
      have hjv : j.val = s + 1 := by
        have hltj := j.isLt
        by_contra hne
        exact hj ⟨⟨j.val, by omega⟩, Fin.ext (constGPBGEmb_val s _)⟩
      simp [st1, init, hjv]
    · funext i
      simp only [Function.comp_apply, st1]
      by_cases hi : i.val < s
      · rw [dite_eq_left (by rw [constGPBGEmb_val]; exact hi)]
        have hci : i = (⟨i.val, hi⟩ : Fin s).castSucc := Fin.ext rfl
        conv_rhs => rw [hci, natToBitsLittle_succ_castSucc _ _ hlt]
        congr 1
      · rw [dite_eq_right (by rw [constGPBGEmb_val]; exact hi),
          ite_eq_left (by rw [constGPBGEmb_val]; have := i.isLt; omega)]
        have hli : i = Fin.last s := Fin.ext (by have := i.isLt; simp; omega)
        conv_rhs => rw [hli, natToBitsLittle_succ_last s _ hlt]
  have h2 : ((draperConstAddCircuit s r').inv.mapWires (constGPBEmb s)).eval (ket st1) =
      ket st2 := by
    have hcomp : st1 ∘ constGPBEmb s = natToBitsLittle s ((bitsToNatLittle b + r') % 2 ^ s) := by
      funext i
      simp only [Function.comp_apply, st1]
      rw [dite_eq_left (by rw [constGPBEmb_val]; exact i.isLt)]; congr 1
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp]; exact eval_inv_ket_of_eval_ket _ (eval_draperConstAddCircuit_ket s r' b)) ?_ ?_
    · intro j hj
      have hjge : ¬j.val < s := fun hlt => hj ⟨⟨j.val, hlt⟩, Fin.ext (constGPBEmb_val s _)⟩
      simp [st2, st1, hjge]
    · funext i
      simp only [Function.comp_apply, st2]
      rw [dite_eq_left (by rw [constGPBEmb_val]; exact i.isLt)]; congr 1
  have hcomp_st2_BP : st2 ∘ constGPBPEmb s = Fin.append b (fun _ : Fin 1 => false) := by
    funext i
    simp only [Function.comp_apply, st2]
    by_cases hi : i.val < s
    · have hv : (constGPBPEmb s i : ℕ) = i.val := by rw [constGPBPEmb_val, ite_eq_left hi]
      rw [dite_eq_left (by omega)]
      have hcast : i = Fin.castAdd 1 ⟨i.val, hi⟩ := Fin.ext rfl
      conv_rhs => rw [hcast, Fin.append_left]
      congr 1; exact Fin.ext hv
    · have hv : (constGPBPEmb s i : ℕ) = s + 1 := by rw [constGPBPEmb_val, ite_eq_right hi]
      rw [dite_eq_right (by omega), ite_eq_right (by omega)]
      have hlast : i = Fin.natAdd s 0 := Fin.ext (by have := i.isLt; simp; omega)
      conv_rhs => rw [hlast, Fin.append_right]
  have h3 : ((draperConstAddCircuit (s + 1) (r' + 1)).mapWires (constGPBPEmb s)).eval (ket st2) =
      ket st3 := by
    have hlt : bitsToNatLittle b + (r' + 1) < 2 ^ (s + 1) := by rw [pow_succ']; omega
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp_st2_BP, eval_draperConstAddCircuit_ket, bitsToNatLittle_append_false,
        Nat.mod_eq_of_lt hlt]) ?_ ?_
    · intro j hj
      have hjv : j.val = s := by
        have hltj := j.isLt
        by_contra hne
        by_cases hlt' : j.val < s
        · exact hj ⟨⟨j.val, by omega⟩, Fin.ext (by rw [constGPBPEmb_val]; simp [hlt'])⟩
        · exact hj ⟨⟨s, by omega⟩, Fin.ext (by rw [constGPBPEmb_val]; simp; omega)⟩
      simp [st3, st2, hjv]
    · funext i
      simp only [Function.comp_apply, st3]
      by_cases hi : i.val < s
      · have hv : (constGPBPEmb s i : ℕ) = i.val := by rw [constGPBPEmb_val, ite_eq_left hi]
        rw [dite_eq_left (by omega)]
        have hci : i = (⟨i.val, hi⟩ : Fin s).castSucc := Fin.ext rfl
        conv_rhs => rw [hci, natToBitsLittle_succ_castSucc _ _ hlt]
        congr 1; exact Fin.ext hv
      · have hv : (constGPBPEmb s i : ℕ) = s + 1 := by rw [constGPBPEmb_val, ite_eq_right hi]
        rw [dite_eq_right (by omega), ite_eq_right (by omega)]
        have hli : i = Fin.last s := Fin.ext (by have := i.isLt; simp; omega)
        conv_rhs => rw [hli, natToBitsLittle_succ_last s _ hlt]
        simp only [pRaw, add_assoc]
  have h4 : ((draperConstAddCircuit s (r' + 1)).inv.mapWires (constGPBEmb s)).eval (ket st3) =
      ket st4 := by
    have hcomp : st3 ∘ constGPBEmb s =
        natToBitsLittle s ((bitsToNatLittle b + (r' + 1)) % 2 ^ s) := by
      funext i
      simp only [Function.comp_apply, st3]
      rw [dite_eq_left (by rw [constGPBEmb_val]; exact i.isLt)]; congr 1
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp]
      exact eval_inv_ket_of_eval_ket _ (eval_draperConstAddCircuit_ket s (r' + 1) b)) ?_ ?_
    · intro j hj
      have hjge : ¬j.val < s := fun hlt => hj ⟨⟨j.val, hlt⟩, Fin.ext (constGPBEmb_val s _)⟩
      simp [st4, st3, hjge]
    · funext i
      simp only [Function.comp_apply, st4]
      rw [dite_eq_left (by rw [constGPBEmb_val]; exact i.isLt)]; congr 1
  unfold blockConstGPCircuit
  simp only [eval_concat_cons, eval_concat_nil]
  rw [h1, h2, h3, h4, eval_singlePlacedGate, eval_place_cnot_ket]
  congr 1; funext i
  by_cases hi : i = ⟨s + 1, by omega⟩
  · subst hi
    rw [Function.update_self]
    simp only [st4, show ¬s + 1 < s by omega, show ¬s < s by omega,
      show ¬s + 1 = s by omega, ↓reduceDIte, ↓reduceIte]
    rw [Bool.xor_comm]
    exact decide_ge_xor_succ_eq s (bitsToNatLittle b + r')
  · rw [Function.update_of_ne hi]
    have hne : i.val ≠ s + 1 := fun h => hi (Fin.ext h)
    have hlt := i.isLt
    by_cases h1' : i.val < s
    · simp [st4, h1']
    · have hes : i.val = s := by omega
      simp [st4, hes, gBit]

/-- Embedding of `(a, (b, g))` (`s + (s + 1)` wires) into `(a, b, g, p)` (`2*s + 2` wires). -/
private def quantGPABGEmb (s : ℕ) : Fin (s + (s + 1)) ↪ Fin (2 * s + 2) where
  toFun i := ⟨i.val, by omega⟩
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val h)

private theorem quantGPABGEmb_val (s : ℕ) (i : Fin (s + (s + 1))) :
    (quantGPABGEmb s i : ℕ) = i.val := rfl

/-- Embedding of `(a, b)` (`s + s` wires) into `(a, b, g, p)` (`2*s + 2` wires). -/
private def quantGPABEmb (s : ℕ) : Fin (s + s) ↪ Fin (2 * s + 2) where
  toFun i := ⟨i.val, by omega⟩
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val h)

private theorem quantGPABEmb_val (s : ℕ) (i : Fin (s + s)) :
    (quantGPABEmb s i : ℕ) = i.val := rfl

/-- Embedding of `(a, (b, p))` (`s + (s + 1)` wires) into `(a, b, g, p)` (`2*s + 2` wires). -/
private def quantGPABPEmb (s : ℕ) : Fin (s + (s + 1)) ↪ Fin (2 * s + 2) where
  toFun i := ⟨if i.val < 2 * s then i.val else 2 * s + 1, by split_ifs <;> omega⟩
  inj' i j h := by
    have hv := congrArg Fin.val h; dsimp at hv
    have hi := i.isLt; have hj := j.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem quantGPABPEmb_val (s : ℕ) (i : Fin (s + (s + 1))) :
    (quantGPABPEmb s i : ℕ) = if i.val < 2 * s then i.val else 2 * s + 1 := rfl

/-- Zero-ancilla `(2 * s + 2)`-qubit circuit computing block generate `g = (a + b ≥ 2^s)` and
propagate `p = (a + b = 2^s - 1)` on wires `(a, b, g, p)` while restoring `(a, b)`. -/
noncomputable def blockQuantGPCircuit (s : ℕ) : LayeredCircuit (2 * s + 2) :=
  LayeredCircuit.concat
    [ (draperQuantConstAddCircuit s (s + 1) 0).mapWires (quantGPABGEmb s)
    , (draperQuantConstAddCircuit s s 0).inv.mapWires (quantGPABEmb s)
    , (draperQuantConstAddCircuit s (s + 1) 1).mapWires (quantGPABPEmb s)
    , (draperQuantConstAddCircuit s s 1).inv.mapWires (quantGPABEmb s)
    , singlePlacedGate
        (wirePair ⟨2 * s, by omega⟩ ⟨2 * s + 1, by omega⟩
          (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega))
        Gate.cnot ]

theorem depth_blockQuantGPCircuit (s : ℕ) :
    (blockQuantGPCircuit s).depth = 40 * s + 23 := by
  unfold blockQuantGPCircuit
  simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, LayeredCircuit.depth_mapWires, LayeredCircuit.depth_inv,
    depth_draperQuantConstAddCircuit, depth_singlePlacedGate]
  omega

theorem gateCount_blockQuantGPCircuit_le (s : ℕ) :
    (blockQuantGPCircuit s).gateCount ≤ 20 * ((s + 1) * (s + 1)) + 12 * (s + 1) + 1 := by
  unfold blockQuantGPCircuit
  simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.gateCount_mapWires, LayeredCircuit.gateCount_inv,
    gateCount_singlePlacedGate]
  have h1 := gateCount_draperQuantConstAddCircuit_le s (s + 1) 0
  have h2 := gateCount_draperQuantConstAddCircuit_le s s 0
  have h3 := gateCount_draperQuantConstAddCircuit_le s (s + 1) 1
  have h4 := gateCount_draperQuantConstAddCircuit_le s s 1
  have hsq1 : s * s ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hsq2 : s * (s + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) le_rfl
  omega

theorem arityBounded_blockQuantGPCircuit (s : ℕ) :
    (blockQuantGPCircuit s).ArityBounded 2 := by
  unfold blockQuantGPCircuit
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperQuantConstAddCircuit _ _ _)
  · exact LayeredCircuit.arityBounded_mapWires _
      (LayeredCircuit.arityBounded_inv (arityBounded_draperQuantConstAddCircuit _ _ _))
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperQuantConstAddCircuit _ _ _)
  · exact LayeredCircuit.arityBounded_mapWires _
      (LayeredCircuit.arityBounded_inv (arityBounded_draperQuantConstAddCircuit _ _ _))
  · exact arityBounded_singlePlacedGate _ _ le_rfl

/-- Exact computational-basis action of `blockQuantGPCircuit s` starting from
`(a, b, false, false)`: computes `(a, b, decide (a + b ≥ 2^s), decide (a + b = 2^s - 1))`. -/
theorem eval_blockQuantGPCircuit_ket (s : ℕ) (a b : Fin s → Bool) :
    let init : Fin (2 * s + 2) → Bool := fun i =>
      if h1 : i.val < s then a ⟨i.val, h1⟩
      else if h2 : i.val < 2 * s then b ⟨i.val - s, by omega⟩
      else false
    let out : Fin (2 * s + 2) → Bool := fun i =>
      if h1 : i.val < s then a ⟨i.val, h1⟩
      else if h2 : i.val < 2 * s then b ⟨i.val - s, by omega⟩
      else if i.val = 2 * s then decide (2 ^ s ≤ bitsToNatLittle a + bitsToNatLittle b)
      else decide (bitsToNatLittle a + bitsToNatLittle b = 2 ^ s - 1)
    (blockQuantGPCircuit s).eval (ket init) = ket out := by
  dsimp only
  have ha_lt : bitsToNatLittle a < 2 ^ s := bitsToNatLittle_lt a
  have hb_lt : bitsToNatLittle b < 2 ^ s := bitsToNatLittle_lt b
  let sumAB : ℕ := bitsToNatLittle b + bitsToNatLittle a
  have hsum_comm : bitsToNatLittle a + bitsToNatLittle b = sumAB := add_comm _ _
  let gBit : Bool := decide (2 ^ s ≤ sumAB)
  let pRaw : Bool := decide (2 ^ s ≤ sumAB + 1)
  let init : Fin (2 * s + 2) → Bool := fun i =>
    if h1 : i.val < s then a ⟨i.val, h1⟩
    else if h2 : i.val < 2 * s then b ⟨i.val - s, by omega⟩
    else false
  let st1 : Fin (2 * s + 2) → Bool := fun i =>
    if h1 : i.val < s then a ⟨i.val, h1⟩
    else if h2 : i.val < 2 * s then natToBitsLittle s (sumAB % 2 ^ s) ⟨i.val - s, by omega⟩
    else if i.val = 2 * s then gBit else false
  let st2 : Fin (2 * s + 2) → Bool := fun i =>
    if h1 : i.val < s then a ⟨i.val, h1⟩
    else if h2 : i.val < 2 * s then b ⟨i.val - s, by omega⟩
    else if i.val = 2 * s then gBit else false
  let st3 : Fin (2 * s + 2) → Bool := fun i =>
    if h1 : i.val < s then a ⟨i.val, h1⟩
    else if h2 : i.val < 2 * s then natToBitsLittle s ((sumAB + 1) % 2 ^ s) ⟨i.val - s, by omega⟩
    else if i.val = 2 * s then gBit else pRaw
  let st4 : Fin (2 * s + 2) → Bool := fun i =>
    if h1 : i.val < s then a ⟨i.val, h1⟩
    else if h2 : i.val < 2 * s then b ⟨i.val - s, by omega⟩
    else if i.val = 2 * s then gBit else pRaw
  have hcomp_init_ABG : init ∘ quantGPABGEmb s =
      Fin.append a (Fin.append b (fun _ : Fin 1 => false)) := by
    funext i
    simp only [Function.comp_apply, init]
    by_cases h1 : i.val < s
    · rw [dite_eq_left (by rw [quantGPABGEmb_val]; exact h1)]
      have hci : i = Fin.castAdd (s + 1) ⟨i.val, h1⟩ := Fin.ext rfl
      conv_rhs => rw [hci, Fin.append_left]
      congr 1
    · rw [dite_eq_right (by rw [quantGPABGEmb_val]; exact h1)]
      by_cases h2 : i.val < 2 * s
      · rw [dite_eq_left (by rw [quantGPABGEmb_val]; exact h2)]
        have hci : i = Fin.natAdd s (Fin.castAdd 1 ⟨i.val - s, by omega⟩) :=
          Fin.ext (by simp; omega)
        conv_rhs => rw [hci, Fin.append_right, Fin.append_left]
        congr 1
      · rw [dite_eq_right (by rw [quantGPABGEmb_val]; exact h2)]
        have hci : i = Fin.natAdd s (Fin.natAdd s 0) :=
          Fin.ext (by have := i.isLt; simp; omega)
        conv_rhs => rw [hci, Fin.append_right, Fin.append_right]
  have h1 : ((draperQuantConstAddCircuit s (s + 1) 0).mapWires (quantGPABGEmb s)).eval (ket init) =
      ket st1 := by
    have hlt : sumAB < 2 ^ (s + 1) := by rw [pow_succ']; omega
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp_init_ABG, eval_draperQuantConstAddCircuit_ket, bitsToNatLittle_append_false,
        add_zero, Nat.mod_eq_of_lt hlt]) ?_ ?_
    · intro j hj
      have hjv : j.val = 2 * s + 1 := by
        have hltj := j.isLt
        by_contra hne
        exact hj ⟨⟨j.val, by omega⟩, Fin.ext (quantGPABGEmb_val s _)⟩
      simp [st1, init, hjv]
    · funext i
      simp only [Function.comp_apply, st1]
      by_cases h1' : i.val < s
      · rw [dite_eq_left (by rw [quantGPABGEmb_val]; exact h1')]
        have hci : i = Fin.castAdd (s + 1) ⟨i.val, h1'⟩ := Fin.ext rfl
        conv_rhs => rw [hci, Fin.append_left]
        congr 1
      · rw [dite_eq_right (by rw [quantGPABGEmb_val]; exact h1')]
        by_cases h2' : i.val < 2 * s
        · rw [dite_eq_left (by rw [quantGPABGEmb_val]; exact h2')]
          have hci : i = Fin.natAdd s (⟨i.val - s, by omega⟩ : Fin s).castSucc :=
            Fin.ext (by simp; omega)
          conv_rhs => rw [hci, Fin.append_right, natToBitsLittle_succ_castSucc _ _ hlt]
          congr 1
        · rw [dite_eq_right (by rw [quantGPABGEmb_val]; exact h2'),
            ite_eq_left (by rw [quantGPABGEmb_val]; have := i.isLt; omega)]
          have hci : i = Fin.natAdd s (Fin.last s) :=
            Fin.ext (by have := i.isLt; simp; omega)
          conv_rhs => rw [hci, Fin.append_right, natToBitsLittle_succ_last s _ hlt]
  have h2 : ((draperQuantConstAddCircuit s s 0).inv.mapWires (quantGPABEmb s)).eval (ket st1) =
      ket st2 := by
    have hcomp : st1 ∘ quantGPABEmb s = Fin.append a (natToBitsLittle s (sumAB % 2 ^ s)) := by
      funext i
      simp only [Function.comp_apply, st1]
      by_cases h1' : i.val < s
      · rw [dite_eq_left (by rw [quantGPABEmb_val]; exact h1')]
        have hci : i = Fin.castAdd s ⟨i.val, h1'⟩ := Fin.ext rfl
        conv_rhs => rw [hci, Fin.append_left]
        congr 1
      · have h2' : i.val < 2 * s := by have := i.isLt; omega
        rw [dite_eq_right (by rw [quantGPABEmb_val]; exact h1'),
          dite_eq_left (by rw [quantGPABEmb_val]; exact h2')]
        have hci : i = Fin.natAdd s ⟨i.val - s, by omega⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [hci, Fin.append_right]
        congr 1
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp]
      have he := eval_draperQuantConstAddCircuit_ket s s 0 a b
      rw [add_zero] at he
      exact eval_inv_ket_of_eval_ket _ he) ?_ ?_
    · intro j hj
      have hjge : ¬j.val < 2 * s :=
        fun hlt => hj ⟨⟨j.val, by omega⟩, Fin.ext (quantGPABEmb_val s _)⟩
      simp [st2, st1, hjge, show ¬j.val < s by omega]
    · funext i
      simp only [Function.comp_apply, st2]
      by_cases h1' : i.val < s
      · rw [dite_eq_left (by rw [quantGPABEmb_val]; exact h1')]
        have hci : i = Fin.castAdd s ⟨i.val, h1'⟩ := Fin.ext rfl
        conv_rhs => rw [hci, Fin.append_left]
        congr 1
      · have h2' : i.val < 2 * s := by have := i.isLt; omega
        rw [dite_eq_right (by rw [quantGPABEmb_val]; exact h1'),
          dite_eq_left (by rw [quantGPABEmb_val]; exact h2')]
        have hci : i = Fin.natAdd s ⟨i.val - s, by omega⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [hci, Fin.append_right]
        congr 1
  have hcomp_st2_ABP : st2 ∘ quantGPABPEmb s =
      Fin.append a (Fin.append b (fun _ : Fin 1 => false)) := by
    funext i
    simp only [Function.comp_apply, st2]
    by_cases h2' : i.val < 2 * s
    · have hv : (quantGPABPEmb s i : ℕ) = i.val := by rw [quantGPABPEmb_val, ite_eq_left h2']
      by_cases h1' : i.val < s
      · rw [dite_eq_left (by omega)]
        have hci : i = Fin.castAdd (s + 1) ⟨i.val, h1'⟩ := Fin.ext rfl
        conv_rhs => rw [hci, Fin.append_left]
        congr 1; exact Fin.ext hv
      · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        have hci : i = Fin.natAdd s (Fin.castAdd 1 ⟨i.val - s, by omega⟩) :=
          Fin.ext (by simp; omega)
        conv_rhs => rw [hci, Fin.append_right, Fin.append_left]
        congr 1; exact Fin.ext (by dsimp; omega)
    · have hv : (quantGPABPEmb s i : ℕ) = 2 * s + 1 := by rw [quantGPABPEmb_val, ite_eq_right h2']
      rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]
      have hci : i = Fin.natAdd s (Fin.natAdd s 0) :=
        Fin.ext (by have := i.isLt; simp; omega)
      conv_rhs => rw [hci, Fin.append_right, Fin.append_right]
  have h3 : ((draperQuantConstAddCircuit s (s + 1) 1).mapWires (quantGPABPEmb s)).eval (ket st2) =
      ket st3 := by
    have hlt : sumAB + 1 < 2 ^ (s + 1) := by rw [pow_succ']; omega
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp_st2_ABP, eval_draperQuantConstAddCircuit_ket, bitsToNatLittle_append_false,
        Nat.mod_eq_of_lt hlt]) ?_ ?_
    · intro j hj
      have hjv : j.val = 2 * s := by
        have hltj := j.isLt
        by_contra hne
        by_cases hlt' : j.val < 2 * s
        · exact hj ⟨⟨j.val, by omega⟩, Fin.ext (by rw [quantGPABPEmb_val]; simp [hlt'])⟩
        · exact hj ⟨⟨2 * s, by omega⟩, Fin.ext (by rw [quantGPABPEmb_val]; simp; omega)⟩
      simp [st3, st2, hjv]
    · funext i
      simp only [Function.comp_apply, st3]
      by_cases h2' : i.val < 2 * s
      · have hv : (quantGPABPEmb s i : ℕ) = i.val := by rw [quantGPABPEmb_val, ite_eq_left h2']
        by_cases h1' : i.val < s
        · rw [dite_eq_left (by omega)]
          have hci : i = Fin.castAdd (s + 1) ⟨i.val, h1'⟩ := Fin.ext rfl
          conv_rhs => rw [hci, Fin.append_left]
          congr 1; exact Fin.ext hv
        · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          have hci : i = Fin.natAdd s (⟨i.val - s, by omega⟩ : Fin s).castSucc :=
            Fin.ext (by simp; omega)
          conv_rhs => rw [hci, Fin.append_right, natToBitsLittle_succ_castSucc _ _ hlt]
          congr 1; exact Fin.ext (by dsimp; omega)
      · have hv : (quantGPABPEmb s i : ℕ) = 2 * s + 1 := by rw [quantGPABPEmb_val, ite_eq_right h2']
        rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]
        have hci : i = Fin.natAdd s (Fin.last s) :=
          Fin.ext (by have := i.isLt; simp; omega)
        conv_rhs => rw [hci, Fin.append_right, natToBitsLittle_succ_last s _ hlt]
  have h4 : ((draperQuantConstAddCircuit s s 1).inv.mapWires (quantGPABEmb s)).eval (ket st3) =
      ket st4 := by
    have hcomp : st3 ∘ quantGPABEmb s = Fin.append a (natToBitsLittle s ((sumAB + 1) % 2 ^ s)) := by
      funext i
      simp only [Function.comp_apply, st3]
      by_cases h1' : i.val < s
      · rw [dite_eq_left (by rw [quantGPABEmb_val]; exact h1')]
        have hci : i = Fin.castAdd s ⟨i.val, h1'⟩ := Fin.ext rfl
        conv_rhs => rw [hci, Fin.append_left]
        congr 1
      · have h2' : i.val < 2 * s := by have := i.isLt; omega
        rw [dite_eq_right (by rw [quantGPABEmb_val]; exact h1'),
          dite_eq_left (by rw [quantGPABEmb_val]; exact h2')]
        have hci : i = Fin.natAdd s ⟨i.val - s, by omega⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [hci, Fin.append_right]
        congr 1
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp]
      exact eval_inv_ket_of_eval_ket _ (eval_draperQuantConstAddCircuit_ket s s 1 a b)) ?_ ?_
    · intro j hj
      have hjge : ¬j.val < 2 * s :=
        fun hlt => hj ⟨⟨j.val, by omega⟩, Fin.ext (quantGPABEmb_val s _)⟩
      simp [st4, st3, hjge, show ¬j.val < s by omega]
    · funext i
      simp only [Function.comp_apply, st4]
      by_cases h1' : i.val < s
      · rw [dite_eq_left (by rw [quantGPABEmb_val]; exact h1')]
        have hci : i = Fin.castAdd s ⟨i.val, h1'⟩ := Fin.ext rfl
        conv_rhs => rw [hci, Fin.append_left]
        congr 1
      · have h2' : i.val < 2 * s := by have := i.isLt; omega
        rw [dite_eq_right (by rw [quantGPABEmb_val]; exact h1'),
          dite_eq_left (by rw [quantGPABEmb_val]; exact h2')]
        have hci : i = Fin.natAdd s ⟨i.val - s, by omega⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [hci, Fin.append_right]
        congr 1
  unfold blockQuantGPCircuit
  simp only [eval_concat_cons, eval_concat_nil]
  rw [h1, h2, h3, h4, eval_singlePlacedGate, eval_place_cnot_ket]
  congr 1; funext i
  by_cases hi : i = ⟨2 * s + 1, by omega⟩
  · subst hi
    rw [Function.update_self]
    simp only [st4, show ¬2 * s + 1 < s by omega, show ¬2 * s + 1 < 2 * s by omega,
      show ¬2 * s < s by omega, show ¬2 * s < 2 * s by omega, show ¬2 * s + 1 = 2 * s by omega,
      ↓reduceDIte, ↓reduceIte, hsum_comm]
    rw [Bool.xor_comm]
    exact decide_ge_xor_succ_eq s sumAB
  · rw [Function.update_of_ne hi]
    have hne : i.val ≠ 2 * s + 1 := fun h => hi (Fin.ext h)
    have hlt := i.isLt
    by_cases h1' : i.val < s
    · simp [st4, h1']
    · by_cases h2' : i.val < 2 * s
      · simp [st4, h1', h2']
      · have hes : i.val = 2 * s := by omega
        simp [st4, hes, gBit, hsum_comm]

end BlockGPExtractors

end Papers.arxiv_2505_00701
