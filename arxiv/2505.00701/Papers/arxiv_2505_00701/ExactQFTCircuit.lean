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

public import Papers.arxiv_2505_00701.LayeredCircuit
public import Papers.arxiv_2505_00701.BlockPhaseCircuit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Depth 1D Nearest-Neighbor Exact QFT Circuit

This module constructs the Fowler–Devitt–Hollenberg (2004) 1D nearest-neighbor linear-depth exact
QFT circuit `exactQftNN1DCircuit m` implementing `qftBitRev m` in depth `4 * m`, at most
`2 * m ^ 2 + m` 1- and 2-qubit gates, strict `LocalityRange 1`, and `0` ancillas.

## Main definitions

* `Papers.arxiv_2505_00701.crSwapGate`: fused 2-qubit controlled-phase + SWAP gate.
* `Papers.arxiv_2505_00701.bitRevGate`: `m`-qubit wire-reversal permutation gate.
* `Papers.arxiv_2505_00701.fdhCircuit`: 1D nearest-neighbor depth-`(2 * m)` QFT up to reversal.
* `Papers.arxiv_2505_00701.swapRevCircuit`: 1D nearest-neighbor depth-`(2 * m)` wire-reversal
  network.
* `Papers.arxiv_2505_00701.exactQftNN1DCircuit`: 1D nearest-neighbor depth-`(4 * m)` exact QFT
  circuit for `qftBitRev m`.

## Main results

* `Papers.arxiv_2505_00701.matrix_exactQftNN1DCircuit`: exact matrix equality
  `(exactQftNN1DCircuit m).matrix = qftBitRev m` with `depth = 4 * m`, `gateCount ≤ 2 * m ^ 2 + m`,
  `ArityBounded 2`, and `LocalityRange 1`.
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-- Peeling a diagonal suffix `D t` from each layer `L t = R t ++ D t` when `D t` is wire-disjoint
from all rest layers `R s` with `s ≤ t`. -/
private theorem circuit_matrix_peel_diagonal {n : ℕ} (L R D : ℕ → List (PlacedGate n))
    (hsplit : ∀ t, L t = R t ++ D t)
    (hdisj : ∀ t s, s ≤ t → ∀ a ∈ R s, ∀ g ∈ D t, GatesDisjoint a g) :
    ∀ k : ℕ,
      Circuit.matrix ((List.range k).map L).flatten =
        Circuit.matrix ((List.range k).map R).flatten *
          Circuit.matrix ((List.range k).map D).flatten := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, Circuit.matrix_append, ih, hsplit k, Circuit.matrix_append,
      List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
      Circuit.matrix_append, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, Circuit.matrix_append]
    have hcomm_Rk := circuit_matrix_comm_of_disjoint (R k) (D k) (hdisj k k le_rfl)
    have hcomm_prev := circuit_matrix_comm_of_disjoint ((List.range k).map R).flatten (D k) (by
      intro a ha g hg
      rw [List.mem_flatten] at ha
      obtain ⟨l, hl, hal⟩ := ha
      rw [List.mem_map] at hl
      obtain ⟨s, hs, rfl⟩ := hl
      exact hdisj k s (Nat.le_of_lt (List.mem_range.mp hs)) a hal g hg)
    calc Circuit.matrix (D k) * Circuit.matrix (R k) *
          (Circuit.matrix ((List.range k).map R).flatten *
            Circuit.matrix ((List.range k).map D).flatten)
        = (Circuit.matrix (R k) * Circuit.matrix (D k)) *
          (Circuit.matrix ((List.range k).map R).flatten *
            Circuit.matrix ((List.range k).map D).flatten) := by rw [hcomm_Rk]
      _ = Circuit.matrix (R k) *
          ((Circuit.matrix (D k) * Circuit.matrix ((List.range k).map R).flatten) *
            Circuit.matrix ((List.range k).map D).flatten) := by simp only [mul_assoc]
      _ = Circuit.matrix (R k) *
          ((Circuit.matrix ((List.range k).map R).flatten * Circuit.matrix (D k)) *
            Circuit.matrix ((List.range k).map D).flatten) := by rw [hcomm_prev]
      _ = Circuit.matrix (R k) * Circuit.matrix ((List.range k).map R).flatten *
          (Circuit.matrix (D k) * Circuit.matrix ((List.range k).map D).flatten) := by
          simp only [mul_assoc]


/-! ### 1D Nearest-Neighbor Exact QFT (Fowler–Devitt–Hollenberg) -/

section NearestNeighborQFT

/-- Fused 2-qubit gate `SWAP * CR(θ)`: applies controlled-phase `θ` then swaps the two qubits. -/
noncomputable def crSwapGate (θ : ℝ) : Gate 2 :=
  swapGate * ctrlPhaseGate θ

theorem crSwapGate_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (crSwapGate θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = (fun i => x i.rev) then
        (if x 0 && x 1 then Complex.exp (Complex.I * (θ : ℂ)) else 1)
      else 0 := by
  unfold crSwapGate
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [swapGate_apply, ctrlPhaseGate_apply, ite_eq_left rfl]
    split_ifs <;> simp
  · intro z _ hz
    rw [ctrlPhaseGate_apply, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Adjacent two-wire embedding `(p, p + 1)` into `Fin m`. -/
def adjWirePair {m : ℕ} (p : ℕ) (hp : p + 1 < m) : Fin 2 ↪ Fin m :=
  wirePair ⟨p, by omega⟩ ⟨p + 1, hp⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

@[simp] theorem adjWirePair_zero {m : ℕ} (p : ℕ) (hp : p + 1 < m) :
    adjWirePair p hp 0 = ⟨p, by omega⟩ := by
  unfold adjWirePair; exact wirePair_zero _ _ _

@[simp] theorem adjWirePair_one {m : ℕ} (p : ℕ) (hp : p + 1 < m) :
    adjWirePair p hp 1 = ⟨p + 1, hp⟩ := by
  unfold adjWirePair; exact wirePair_one _ _ _

private theorem adjWirePair_val {m : ℕ} (p : ℕ) (hp : p + 1 < m) (i : Fin 2) :
    (adjWirePair p hp i : ℕ) = p + i.val := by
  fin_cases i
  · change (adjWirePair p hp 0 : ℕ) = p + 0; rw [adjWirePair_zero]; rfl
  · change (adjWirePair p hp 1 : ℕ) = p + 1; rw [adjWirePair_one]

/-- Action of `crSwapGate θ` placed on adjacent wires `(p, p + 1)`. -/
theorem place_crSwapGate_apply {m : ℕ} (p : ℕ) (hp : p + 1 < m) (θ : ℝ)
    (y x : Fin m → Bool) :
    (place (adjWirePair p hp) (crSwapGate θ) : Matrix _ _ ℂ) y x =
      if y = Function.update (Function.update x ⟨p, by omega⟩ (x ⟨p + 1, hp⟩))
          ⟨p + 1, hp⟩ (x ⟨p, by omega⟩) then
        if x ⟨p, by omega⟩ && x ⟨p + 1, hp⟩ then Complex.exp (Complex.I * (θ : ℂ)) else 1
      else 0 := by
  let x' : Fin m → Bool := Function.update
    (Function.update x ⟨p, by omega⟩ (x ⟨p + 1, hp⟩)) ⟨p + 1, hp⟩ (x ⟨p, by omega⟩)
  have hne : (⟨p, by omega⟩ : Fin m) ≠ ⟨p + 1, hp⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hx'_p : x' ⟨p, by omega⟩ = x ⟨p + 1, hp⟩ := by
    simp [x', hne]
  have hx'_p1 : x' ⟨p + 1, hp⟩ = x ⟨p, by omega⟩ := by
    simp [x']
  have hx'_other : ∀ j : Fin m, j ≠ ⟨p, by omega⟩ → j ≠ ⟨p + 1, hp⟩ → x' j = x j :=
    fun j h1 h2 => by simp [x', Function.update_of_ne h2, Function.update_of_ne h1]
  rw [place_apply, crSwapGate_apply]
  have hiff : ((∀ j : Fin m, (¬∃ i : Fin 2, adjWirePair p hp i = j) → y j = x j) ∧
      y ∘ adjWirePair p hp = fun i => (x ∘ adjWirePair p hp) i.rev) ↔ y = x' := by
    constructor
    · rintro ⟨h1, h2⟩
      funext j
      by_cases hj0 : j = ⟨p, by omega⟩
      · subst hj0
        have := congrFun h2 0
        simpa [hx'_p] using this
      · by_cases hj1 : j = ⟨p + 1, hp⟩
        · subst hj1
          have := congrFun h2 1
          simpa [hx'_p1] using this
        · rw [hx'_other j hj0 hj1]
          refine h1 j fun ⟨i, hi⟩ => ?_
          fin_cases i
          · exact hj0 (by simpa [adjWirePair_zero] using hi.symm)
          · exact hj1 (by simpa [adjWirePair_one] using hi.symm)
    · rintro rfl
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj0 : j ≠ ⟨p, by omega⟩ := fun h => hj ⟨0, by simpa [adjWirePair_zero] using h.symm⟩
        have hj1 : j ≠ ⟨p + 1, hp⟩ := fun h => hj ⟨1, by simpa [adjWirePair_one] using h.symm⟩
        exact hx'_other j hj0 hj1
      · funext i
        fin_cases i
        · simp [hx'_p]
        · simp [hx'_p1]
  by_cases hyx : y = x'
  · rw [ite_eq_left hyx]
    obtain ⟨h1, h2⟩ := hiff.mpr hyx
    rw [ite_eq_left h1, ite_eq_left h2]
    simp
  · rw [ite_eq_right hyx]
    by_cases h1 : ∀ j : Fin m, (¬∃ i : Fin 2, adjWirePair p hp i = j) → y j = x j
    · rw [ite_eq_left h1]
      exact ite_eq_right fun h2 => hyx (hiff.mp ⟨h1, h2⟩)
    · exact ite_eq_right h1

/-- `m`-qubit bit-reversal permutation unitary `|x_0, ..., x_{m-1}⟩ ↦ |x_{m-1}, ..., x_0⟩`. -/
noncomputable def bitRevGate (m : ℕ) : Gate m :=
  Gate.ofInvolutive (fun x i => x i.rev) fun x => by
    funext i; simp [Fin.rev_rev]

theorem bitRevGate_apply (m : ℕ) (y x : Fin m → Bool) :
    (bitRevGate m : Matrix _ _ ℂ) y x = if y = (fun i => x i.rev) then 1 else 0 := by
  unfold bitRevGate Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  rfl

theorem bitRevGate_mul_self (m : ℕ) : bitRevGate m * bitRevGate m = 1 := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
  let z₀ : Fin m → Bool := fun i => x i.rev
  rw [Finset.sum_eq_single z₀]
  · rw [bitRevGate_apply, bitRevGate_apply, ite_eq_left rfl, mul_one]
    have hrev : (fun i : Fin m => z₀ i.rev) = x := by funext i; simp [z₀, Fin.rev_rev]
    rw [hrev]
  · intro z _ hz
    rw [bitRevGate_apply m y z, bitRevGate_apply m z x, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ z₀) h

/-- Cyclic left shift on `m + 1` qubits: `|x_0, x_1, ..., x_m⟩ ↦ |x_1, ..., x_m, x_0⟩`. -/
private noncomputable def cyclicShiftGate (m : ℕ) : Gate (m + 1) :=
  Gate.ofPerm
    { toFun := fun x i =>
        if h : i.val < m then x ⟨i.val + 1, by omega⟩ else x ⟨0, by omega⟩
      invFun := fun y i =>
        if h : i.val = 0 then y ⟨m, by omega⟩ else y ⟨i.val - 1, by omega⟩
      left_inv := fun x => by
        funext i; dsimp only
        by_cases h0 : i.val = 0
        · rw [dite_eq_left h0, dite_eq_right (by omega : ¬m < m)]
          congr 1; ext; dsimp; omega
        · have h1 : i.val - 1 < m := by have := i.isLt; omega
          rw [dite_eq_right h0, dite_eq_left h1]
          congr 1; ext; dsimp; omega
      right_inv := fun y => by
        funext i; dsimp only
        by_cases h0 : i.val < m
        · rw [dite_eq_left h0, dite_eq_right (by omega : ¬i.val + 1 = 0)]
          exact congrArg y (Fin.ext (Nat.add_sub_cancel i.val 1))
        · have h0' : i.val = m := by have := i.isLt; omega
          rw [dite_eq_right h0, dite_eq_left rfl]
          exact congrArg y (Fin.ext h0'.symm) }

private theorem cyclicShiftGate_apply (m : ℕ) (y x : Fin (m + 1) → Bool) :
    (cyclicShiftGate m : Matrix _ _ ℂ) y x =
      if y = (fun i : Fin (m + 1) =>
        if h : i.val < m then x ⟨i.val + 1, by omega⟩ else x ⟨0, by omega⟩) then 1 else 0 := by
  unfold cyclicShiftGate
  rw [Gate.ofPerm_apply]
  rfl

/-- `place (leftBlockEmb m 1) (bitRevGate m) * cyclicShiftGate m = bitRevGate (m + 1)`. -/
private theorem place_bitRev_mul_cyclicShift (m : ℕ) :
    place (leftBlockEmb m 1) (bitRevGate m) * cyclicShiftGate m = bitRevGate (m + 1) := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, bitRevGate_apply]
  let z₀ : Fin (m + 1) → Bool :=
    fun i => if h : i.val < m then x ⟨i.val + 1, by omega⟩ else x ⟨0, by omega⟩
  rw [Finset.sum_eq_single z₀]
  · rw [cyclicShiftGate_apply, ite_eq_left rfl, mul_one, place_apply, bitRevGate_apply]
    have hiff : ((∀ j : Fin (m + 1), (¬∃ i : Fin m, leftBlockEmb m 1 i = j) → y j = z₀ j) ∧
        y ∘ leftBlockEmb m 1 = fun i => (z₀ ∘ leftBlockEmb m 1) i.rev) ↔
        y = fun i => x i.rev := by
      constructor
      · rintro ⟨h1, h2⟩
        funext j
        by_cases hj : j.val < m
        · have := congrFun h2 ⟨j.val, hj⟩
          simp only [Function.comp_apply, leftBlockEmb_apply, Fin.castAdd_mk, Fin.rev] at this
          rw [this]
          dsimp only [z₀]
          have hlt : m - (j.val + 1) < m := by omega
          rw [dite_eq_left hlt]
          congr 1; ext; dsimp; omega
        · have hjlt := j.isLt
          have hjm : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          have hnot : ¬∃ i : Fin m, leftBlockEmb m 1 i = ⟨m, by omega⟩ := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi
            simp only [leftBlockEmb_apply, Fin.val_castAdd] at hv; omega
          have := h1 ⟨m, by omega⟩ hnot
          rw [hjm, this]
          dsimp only [z₀]
          rw [dite_eq_right (by omega)]
          congr 1; ext; simp [Fin.rev]
      · rintro rfl
        refine ⟨fun j hj => ?_, ?_⟩
        · have hjm : j.val = m := by
            by_contra hne
            have hjlt := j.isLt
            exact hj ⟨⟨j.val, by omega⟩, Fin.ext (by simp [leftBlockEmb_apply])⟩
          dsimp only [z₀]
          rw [dite_eq_right (by omega)]
          congr 1; ext; simp [Fin.rev, hjm]
        · funext i
          simp only [Function.comp_apply, leftBlockEmb_apply, Fin.castAdd_mk, Fin.rev]
          dsimp only [z₀]
          have hlt : m - (i.val + 1) < m := by omega
          rw [dite_eq_left hlt]
          congr 1; ext; dsimp; omega
    by_cases hyx : y = fun i => x i.rev
    · rw [ite_eq_left hyx]
      obtain ⟨h1, h2⟩ := hiff.mpr hyx
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right hyx]
      by_cases h1 : ∀ j : Fin (m + 1), (¬∃ i : Fin m, leftBlockEmb m 1 i = j) → y j = z₀ j
      · rw [ite_eq_left h1]
        exact ite_eq_right fun h2 => hyx (hiff.mp ⟨h1, h2⟩)
      · exact ite_eq_right h1
  · intro z _ hz
    rw [cyclicShiftGate_apply, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ z₀) h

/-- Embedding of wires `1, ..., m` into `Fin (m + 1)`. -/
private def tailBlockEmb (m : ℕ) : Fin m ↪ Fin (m + 1) :=
  blockEmb 1 (by omega)

/-- Embedding of wire `0` into `Fin (m + 1)`. -/
private def headWireEmb (m : ℕ) : Fin 1 ↪ Fin (m + 1) :=
  blockEmb 0 (by omega)

/-- Conjugation by `cyclicShiftGate m` shifts `tailBlockEmb m` to `leftBlockEmb m 1`. -/
private theorem place_left_mul_cyclicShift (m : ℕ) (U : Gate m) :
    place (leftBlockEmb m 1) U * cyclicShiftGate m =
      cyclicShiftGate m * place (tailBlockEmb m) U := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  let zL : Fin (m + 1) → Bool :=
    fun i => if h : i.val < m then x ⟨i.val + 1, by omega⟩ else x ⟨0, by omega⟩
  let zR : Fin (m + 1) → Bool :=
    fun i => if h : i.val = 0 then y ⟨m, by omega⟩ else y ⟨i.val - 1, by omega⟩
  rw [Finset.sum_eq_single zL, Finset.sum_eq_single zR]
  · rw [cyclicShiftGate_apply, ite_eq_left rfl, mul_one]
    have hcy : (fun i : Fin (m + 1) =>
        if h : i.val < m then zR ⟨i.val + 1, by omega⟩ else zR ⟨0, by omega⟩) = y := by
      funext i; dsimp only [zR]
      by_cases h0 : i.val < m
      · rw [dite_eq_left h0, dite_eq_right (by omega : ¬i.val + 1 = 0)]
        exact congrArg y (Fin.ext (Nat.add_sub_cancel i.val 1))
      · have h0' : i.val = m := by have := i.isLt; omega
        rw [dite_eq_right h0, dite_eq_left rfl]
        exact congrArg y (Fin.ext h0'.symm)
    rw [cyclicShiftGate_apply, hcy, ite_eq_left rfl, one_mul, place_apply, place_apply]
    have hiff : (∀ j : Fin (m + 1), (¬∃ i : Fin m, leftBlockEmb m 1 i = j) → y j = zL j) ↔
        (∀ j : Fin (m + 1), (¬∃ i : Fin m, tailBlockEmb m i = j) → zR j = x j) := by
      constructor
      · intro h j hj
        have hj0 : j.val = 0 := by
          by_contra hne
          have hjlt := j.isLt
          exact hj ⟨⟨j.val - 1, by omega⟩, Fin.ext (by
            simp only [tailBlockEmb, blockEmb_apply_val]; omega)⟩
        have hnot : ¬∃ i : Fin m, leftBlockEmb m 1 i = ⟨m, by omega⟩ := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [leftBlockEmb_apply] at this; omega
        have := h ⟨m, by omega⟩ hnot
        dsimp only [zL, zR] at this ⊢
        rw [dite_eq_right (by omega)] at this
        rw [dite_eq_left hj0, this]
        congr 1; ext; dsimp; omega
      · intro h j hj
        have hjm : j.val = m := by
          by_contra hne
          have hjlt := j.isLt
          exact hj ⟨⟨j.val, by omega⟩, Fin.ext (by simp [leftBlockEmb_apply])⟩
        have hnot : ¬∃ i : Fin m, tailBlockEmb m i = ⟨0, by omega⟩ := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi
          simp only [tailBlockEmb, blockEmb_apply_val] at this; omega
        have := h ⟨0, by omega⟩ hnot
        dsimp only [zL, zR] at this ⊢
        rw [dite_eq_left rfl] at this
        rw [dite_eq_right (by omega), ← this]
        congr 1; ext; dsimp; omega
    have hcomp1 : y ∘ leftBlockEmb m 1 = zR ∘ tailBlockEmb m := by
      funext i; dsimp only [Function.comp_apply, zR]
      have hne : (tailBlockEmb m i).val ≠ 0 := by simp [tailBlockEmb, blockEmb_apply_val]
      rw [dite_eq_right hne]
      congr 1; ext; simp [leftBlockEmb_apply, tailBlockEmb, blockEmb_apply_val]
    have hcomp2 : zL ∘ leftBlockEmb m 1 = x ∘ tailBlockEmb m := by
      funext i; dsimp only [Function.comp_apply, zL]
      have hlt : (leftBlockEmb m 1 i).val < m := by simp [leftBlockEmb_apply]
      rw [dite_eq_left hlt]
      congr 1; ext; simp [leftBlockEmb_apply, tailBlockEmb, blockEmb_apply_val]
    rw [if_congr hiff rfl rfl, hcomp1, hcomp2]
  · intro z _ hz
    have hne : y ≠ fun i : Fin (m + 1) =>
        if h : i.val < m then z ⟨i.val + 1, by omega⟩ else z ⟨0, by omega⟩ := by
      intro heq; apply hz; funext i; dsimp only [zR]
      split_ifs with h0
      · have := congrFun heq ⟨m, by omega⟩
        simp only [show ¬(m < m) by omega, ↓reduceDIte] at this
        rw [this]; congr 1; ext; omega
      · have := congrFun heq ⟨i.val - 1, by omega⟩
        simp only [show i.val - 1 < m by omega, ↓reduceDIte] at this
        rw [this]; congr 1; ext; dsimp; omega
    rw [cyclicShiftGate_apply, ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ zR) h
  · intro z _ hz
    rw [cyclicShiftGate_apply, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ zL) h

/-- Diagonal phase unitary on `m + 1` qubits from angles `θ : ℕ → ℝ` controlled on wire `0`. -/
private noncomputable def headCtrlPhaseGate (m : ℕ) (θ : ℕ → ℝ) : Gate (m + 1) :=
  ⟨Matrix.diagonal fun x : Fin (m + 1) → Bool =>
      ∏ k : Fin m, if x ⟨0, by omega⟩ && x ⟨k.val + 1, by omega⟩ then
        Complex.exp (Complex.I * (θ k.val : ℂ)) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]; ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, Finset.sum_eq_single y]
      · rw [ite_eq_left rfl, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun k _ => ?_
        split_ifs
        · rw [← Complex.exp_conj, ← Complex.exp_add]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
          have h0 : Complex.I * (θ k.val : ℂ) + -Complex.I * (θ k.val : ℂ) = 0 := by ring
          rw [h0, Complex.exp_zero]
        · simp
      · intro z _ hzy; rw [ite_eq_right (Ne.symm hzy), zero_mul]
      · intro h; exact absurd (Finset.mem_univ y) h
    · rw [ite_eq_right hyx]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzy : y = z
      · subst hzy; rw [ite_eq_right (Ne.symm hyx), star_zero, mul_zero]
      · rw [ite_eq_right hzy, zero_mul]⟩

/-- Diagonal bubble cascade: applies `crSwapGate (θ k)` on `(k, k + 1)` for `k = 0, ..., m - 1`,
producing `cyclicShiftGate m * headCtrlPhaseGate m θ`. -/
private theorem bubble_cascade_matrix (m : ℕ) (θ : ℕ → ℝ) :
    Circuit.matrix ((List.range m).map fun k =>
      if h : k + 1 < m + 1 then
        { arity := 2, gate := crSwapGate (θ k), wires := adjWirePair k h }
      else { arity := 1, gate := 1, wires := wireSingle ⟨0, by omega⟩ }) =
    cyclicShiftGate m * headCtrlPhaseGate m θ := by
  have hprefix : ∀ r : ℕ, (hr : r ≤ m) →
      ∀ y x : Fin (m + 1) → Bool,
        (Circuit.matrix ((List.range r).map fun k =>
          if h : k + 1 < m + 1 then
            { arity := 2, gate := crSwapGate (θ k), wires := adjWirePair k h }
          else { arity := 1, gate := 1, wires := wireSingle ⟨0, by omega⟩ }) : Matrix _ _ ℂ) y x =
        if y = (fun i : Fin (m + 1) =>
            if h1 : i.val < r then x ⟨i.val + 1, by omega⟩
            else if i.val = r then x ⟨0, by omega⟩
            else x i) then
          ∏ k ∈ Finset.range r,
            if hk : k < m then
              if x ⟨0, by omega⟩ && x ⟨k + 1, by omega⟩ then
                Complex.exp (Complex.I * (θ k : ℂ))
              else 1
            else 1
        else 0 := by
    intro r hr
    induction r with
    | zero =>
      intro y x
      simp only [List.range_zero, List.map_nil, Circuit.matrix_nil, Submonoid.coe_one,
        Matrix.one_apply, Finset.range_zero, Finset.prod_empty]
      have hid : (fun i : Fin (m + 1) =>
          if h1 : i.val < 0 then x ⟨i.val + 1, by omega⟩
          else if i.val = 0 then x ⟨0, by omega⟩
          else x i) = x := by
        funext i; rw [dite_eq_right (by omega)]
        split_ifs with h0
        · congr 1; ext; exact h0.symm
        · rfl
      rw [hid]
    | succ r ih =>
      intro y x
      have hr' : r ≤ m := by omega
      have hrm : r + 1 < m + 1 := by omega
      rw [List.range_succ, List.map_append, List.map_singleton, Circuit.matrix_append,
        Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul, Matrix.mul_apply]
      let z₀ : Fin (m + 1) → Bool := fun i =>
        if h1 : i.val < r then x ⟨i.val + 1, by omega⟩
        else if i.val = r then x ⟨0, by omega⟩
        else x i
      rw [Finset.sum_eq_single z₀]
      · rw [ih hr' z₀ x, ite_eq_left rfl, dite_eq_left hrm]
        change (place (adjWirePair r hrm) (crSwapGate (θ r)) : Matrix _ _ ℂ) y z₀ * _ = _
        rw [place_crSwapGate_apply]
        have hz₀_r : z₀ ⟨r, by omega⟩ = x ⟨0, by omega⟩ := by simp [z₀]
        have hz₀_r1 : z₀ ⟨r + 1, hrm⟩ = x ⟨r + 1, hrm⟩ := by
          dsimp only [z₀]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]
        have hupd : Function.update (Function.update z₀ ⟨r, by omega⟩ (z₀ ⟨r + 1, hrm⟩))
            ⟨r + 1, hrm⟩ (z₀ ⟨r, by omega⟩) =
            fun i : Fin (m + 1) =>
              if h1 : i.val < r + 1 then x ⟨i.val + 1, by omega⟩
              else if i.val = r + 1 then x ⟨0, by omega⟩
              else x i := by
          funext i
          by_cases hi1 : i.val = r + 1
          · have hieq : i = ⟨r + 1, hrm⟩ := Fin.ext hi1
            rw [hieq]; simp [hz₀_r]
          · have hne1 : i ≠ ⟨r + 1, hrm⟩ := fun h => hi1 (congrArg Fin.val h)
            rw [Function.update_of_ne hne1]
            by_cases hi0 : i.val = r
            · have hieq : i = ⟨r, by omega⟩ := Fin.ext hi0
              rw [hieq]; simp [hz₀_r1]
            · have hne0 : i ≠ ⟨r, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
              rw [Function.update_of_ne hne0]
              dsimp only [z₀]
              by_cases hlt : i.val < r
              · rw [dite_eq_left hlt, dite_eq_left (by omega)]
              · rw [dite_eq_right hlt, ite_eq_right hi0, dite_eq_right (by omega),
                  ite_eq_right hi1]
        rw [hupd, hz₀_r, hz₀_r1]
        by_cases hy : y = fun i : Fin (m + 1) =>
            if h1 : i.val < r + 1 then x ⟨i.val + 1, by omega⟩
            else if i.val = r + 1 then x ⟨0, by omega⟩
            else x i
        · rw [ite_eq_left hy, ite_eq_left hy, Finset.prod_range_succ,
            dite_eq_left (by omega : r < m), mul_comm]
        · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]
      · intro z _ hz
        rw [ih hr' z x, ite_eq_right hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ z₀) h
  apply Subtype.ext; ext y x
  rw [hprefix m le_rfl y x, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [cyclicShiftGate_apply]
    change _ = (if y = _ then 1 else 0) * Matrix.diagonal _ x x
    rw [Matrix.diagonal_apply_eq]
    have hfun : (fun i : Fin (m + 1) =>
        if h1 : i.val < m then x ⟨i.val + 1, by omega⟩
        else if i.val = m then x ⟨0, by omega⟩
        else x i) =
      (fun i : Fin (m + 1) =>
        if h1 : i.val < m then x ⟨i.val + 1, by omega⟩
        else x ⟨0, by omega⟩) := by
      funext i
      by_cases h1 : i.val < m
      · rw [dite_eq_left h1, dite_eq_left h1]
      · rw [dite_eq_right h1, dite_eq_right h1, ite_eq_left (by omega)]
    rw [hfun]
    by_cases hy : y = fun i : Fin (m + 1) =>
        if h1 : i.val < m then x ⟨i.val + 1, by omega⟩ else x ⟨0, by omega⟩
    · rw [ite_eq_left hy, ite_eq_left hy, one_mul, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun k _ => by rw [dite_eq_left k.isLt]
    · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]
  · intro z _ hz
    change _ * Matrix.diagonal _ z x = 0
    rw [Matrix.diagonal_apply_ne _ hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Helper: placed 2-qubit `crSwapGate (θ p)` on adjacent wires `(p, p + 1)`. -/
private noncomputable def mkCrSwap {m : ℕ} (θ : ℕ → ℝ) (p : ℕ) (hp : p + 1 < m) :
    PlacedGate m :=
  ⟨2, crSwapGate (θ p), adjWirePair p hp⟩

/-- Helper: placed Hadamard gate on wire `0`. -/
private noncomputable def mkHeadH {m : ℕ} (hm : 0 < m) : PlacedGate m :=
  ⟨1, Gate.hadamard, wireSingle ⟨0, hm⟩⟩

private theorem mkCrSwap_wires_val {m : ℕ} (θ : ℕ → ℝ) (p : ℕ) (hp : p + 1 < m)
    (i : Fin (mkCrSwap θ p hp).arity) :
    ((mkCrSwap θ p hp).wires i : ℕ) = p + i.val :=
  adjWirePair_val p hp i

private theorem mkHeadH_wires_val {m : ℕ} (hm : 0 < m)
    (i : Fin (mkHeadH hm).arity) :
    ((mkHeadH hm).wires i : ℕ) = 0 := by
  let j : Fin 1 := i
  change (wireSingle ⟨0, hm⟩ j : ℕ) = 0
  rw [wireSingle_apply]

/-- Unified parameterized 1D nearest-neighbor layer (covers both FDH QFT when `withH = true` and
the pure SWAP reversal network when `withH = false, θ = 0`). -/
private noncomputable def fdhParamLayer (withH : Bool) (θ : ℕ → ℝ) (m t : ℕ) :
    List (PlacedGate m) :=
  (if h : withH = true ∧ t % 2 = 0 ∧ t / 2 < m then [mkHeadH (by omega)] else []) ++
  (List.finRange m).filterMap fun p =>
    if h : p.val + 1 < m ∧ p.val < t ∧ t + p.val + 3 ≤ 2 * m ∧ (t + p.val) % 2 = 1 then
      some (mkCrSwap θ p.val h.1)
    else none

private theorem fdhParamLayer_valid (withH : Bool) (θ : ℕ → ℝ) (m t : ℕ) :
    IsParallelLayer (fdhParamLayer withH θ m t) := by
  rw [isParallelLayer_iff]; unfold fdhParamLayer
  have h2 : ((List.finRange m).filterMap fun p =>
      if h : p.val + 1 < m ∧ p.val < t ∧ t + p.val + 3 ≤ 2 * m ∧ (t + p.val) % 2 = 1 then
        some (mkCrSwap θ p.val h.1)
      else none).Pairwise GatesDisjoint := by
    refine List.pairwise_filterMap.mpr ?_
    refine (List.nodup_finRange m).imp fun {p₁ p₂} hne g₁ hg₁ g₂ hg₂ => ?_
    split_ifs at hg₁ with h₁
    · injection hg₁ with hg₁; subst hg₁
      split_ifs at hg₂ with h₂
      · injection hg₂ with hg₂; subst hg₂
        intro i j heq
        have hv := congrArg Fin.val heq
        rw [mkCrSwap_wires_val, mkCrSwap_wires_val] at hv
        have hpne : p₁.val ≠ p₂.val := fun h => hne (Fin.ext h)
        have hgap : p₁.val + 2 ≤ p₂.val ∨ p₂.val + 2 ≤ p₁.val := by omega
        have hi : i.val < 2 := i.isLt
        have hj : j.val < 2 := j.isLt
        omega
  split_ifs with h0
  · refine List.pairwise_cons.mpr ⟨fun g hg => ?_, h2⟩
    change g ∈ [] ++ _ at hg
    rw [List.nil_append, List.mem_filterMap] at hg
    obtain ⟨p, _, hg⟩ := hg
    split_ifs at hg with hp
    · injection hg with hg; subst hg
      intro i j heq
      have hv := congrArg Fin.val heq
      rw [mkHeadH_wires_val, mkCrSwap_wires_val] at hv
      omega
  · simpa using h2

/-- Unified parameterized 1D nearest-neighbor circuit of depth `2 * m`. -/
private noncomputable def fdhParamCircuit (withH : Bool) (θ : ℕ → ℝ) (m : ℕ) :
    LayeredCircuit m where
  layers := (List.range (2 * m)).map (fdhParamLayer withH θ m)
  valid := by
    intro L hL; rw [List.mem_map] at hL; obtain ⟨t, _, rfl⟩ := hL
    exact fdhParamLayer_valid withH θ m t

private theorem depth_fdhParamCircuit (withH : Bool) (θ : ℕ → ℝ) (m : ℕ) :
    (fdhParamCircuit withH θ m).depth = 2 * m := by
  simp [LayeredCircuit.depth_eq_length, fdhParamCircuit]

private theorem arityBounded_fdhParamCircuit (withH : Bool) (θ : ℕ → ℝ) (m : ℕ) :
    (fdhParamCircuit withH θ m).ArityBounded 2 := by
  intro L hL g hg
  simp only [fdhParamCircuit, List.mem_map] at hL; obtain ⟨t, _, rfl⟩ := hL
  simp only [fdhParamLayer, List.mem_append] at hg
  rcases hg with hg | hg
  · split_ifs at hg
    · simp only [List.mem_singleton] at hg; subst hg; simp [mkHeadH]
    · simp at hg
  · rw [List.mem_filterMap] at hg; obtain ⟨p, _, hg⟩ := hg
    split_ifs at hg
    · injection hg with hg; subst hg; simp [mkCrSwap]

private theorem localityRange_fdhParamCircuit (withH : Bool) (θ : ℕ → ℝ) (m : ℕ) :
    (fdhParamCircuit withH θ m).LocalityRange 1 := by
  intro L hL g hg i j
  simp only [fdhParamCircuit, List.mem_map] at hL; obtain ⟨t, _, rfl⟩ := hL
  simp only [fdhParamLayer, List.mem_append] at hg
  rcases hg with hg | hg
  · split_ifs at hg
    · simp only [List.mem_singleton] at hg; subst hg
      rw [mkHeadH_wires_val, mkHeadH_wires_val]; omega
    · simp at hg
  · rw [List.mem_filterMap] at hg; obtain ⟨p, _, hg⟩ := hg
    split_ifs at hg
    · injection hg with hg; subst hg
      rw [mkCrSwap_wires_val, mkCrSwap_wires_val]
      have hi : i.val < 2 := i.isLt; have hj : j.val < 2 := j.isLt; omega

private theorem gateCount_fdhParamCircuit_le (withH : Bool) (θ : ℕ → ℝ) (m : ℕ) :
    (fdhParamCircuit withH θ m).gateCount ≤ m * m + (if withH then m else 0) := by
  rw [LayeredCircuit.gateCount_eq_length, LayeredCircuit.toCircuit_eq_flatten]
  unfold fdhParamCircuit
  dsimp only
  rw [List.length_flatten, List.map_map]
  have hlayer : ∀ t : ℕ, (fdhParamLayer withH θ m t).length ≤
      (if withH ∧ t % 2 = 0 then 1 else 0) + m / 2 := by
    intro t
    unfold fdhParamLayer
    rw [List.length_append]
    have h1 : (if h : withH = true ∧ t % 2 = 0 ∧ t / 2 < m then
        [@mkHeadH m (by have := h.2.2; omega)] else []).length ≤
        if withH ∧ t % 2 = 0 then 1 else 0 := by
      split_ifs <;> simp_all
    have h2 : ((List.finRange m).filterMap fun p =>
        if h : p.val + 1 < m ∧ p.val < t ∧ t + p.val + 3 ≤ 2 * m ∧ (t + p.val) % 2 = 1 then
          some (mkCrSwap θ p.val h.1)
        else none).length ≤ m / 2 := by
      have hsub : ((List.finRange m).filterMap fun p =>
          if h : p.val + 1 < m ∧ p.val < t ∧ t + p.val + 3 ≤ 2 * m ∧ (t + p.val) % 2 = 1 then
            some (mkCrSwap θ p.val h.1)
          else none).length ≤
          ((List.finRange m).filter fun p => p.val + 1 < m ∧ (t + p.val) % 2 = 1).length := by
        clear h1
        induction List.finRange m with
        | nil => simp
        | cons p ps ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          split_ifs with h1 h2
          · simp only [List.length_cons]; omega
          · exfalso; simp only [decide_eq_true_eq] at h2; exact h2 ⟨h1.1, h1.2.2.2⟩
          · simp only [List.length_cons]; omega
          · exact ih
      refine hsub.trans ?_
      have hcard : ((Finset.univ : Finset (Fin m)).filter
          fun p => p.val + 1 < m ∧ (t + p.val) % 2 = 1).card ≤ m / 2 := by
        have hinj : ∀ p ∈ (Finset.univ : Finset (Fin m)).filter
            (fun p => p.val + 1 < m ∧ (t + p.val) % 2 = 1), p.val / 2 ∈ Finset.range (m / 2) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hp ⊢
          omega
        simpa using Finset.card_le_card_of_injOn (fun p : Fin m => p.val / 2) hinj
          (fun a ha b hb heq => by
            dsimp only at heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega))
      have hlen : ((List.finRange m).filter fun p =>
            p.val + 1 < m ∧ (t + p.val) % 2 = 1).length =
          ((Finset.univ : Finset (Fin m)).filter
            fun p => p.val + 1 < m ∧ (t + p.val) % 2 = 1).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
        congr 1; ext p; simp
      omega
    omega
  have hsum_le : ∀ k : ℕ, (((List.range k).map (fun t => (fdhParamLayer withH θ m t).length)).sum) ≤
      k * (m / 2) + (if withH then (k + 1) / 2 else 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hk := hlayer k
      have hmul : (k + 1) * (m / 2) = k * (m / 2) + m / 2 := by ring
      cases withH
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_add, add_zero] at hk ih ⊢
        omega
      · simp only [true_and, ↓reduceIte] at hk ih ⊢
        split_ifs at hk <;> omega
  have h2m := hsum_le (2 * m)
  have hmul : 2 * m * (m / 2) ≤ m * m := by
    have : 2 * (m / 2) ≤ m := by omega
    calc 2 * m * (m / 2) = m * (2 * (m / 2)) := by ring
      _ ≤ m * m := Nat.mul_le_mul_left m this
  change ((List.range (2 * m)).map fun t => (fdhParamLayer withH θ m t).length).sum ≤ _
  cases withH <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2m ⊢ <;> omega

/-- Unified inductive step for `fdhParamCircuit`: peeling the first qubit's diagonal bubble
cascade extracts `place (leftBlockEmb m 1) (fdhParamCircuit withH θ m).matrix`. -/
private theorem matrix_fdhParamCircuit_succ (withH : Bool) (θ : ℕ → ℝ) (m : ℕ) :
    (fdhParamCircuit withH θ (m + 1)).matrix =
      place (leftBlockEmb m 1) (fdhParamCircuit withH θ m).matrix *
        (cyclicShiftGate m * headCtrlPhaseGate m θ *
          (if withH then place (headWireEmb m) Gate.hadamard else 1)) := by
  let rest : ℕ → List (PlacedGate (m + 1)) := fun t =>
    if t = 0 then []
    else
      (if h : withH = true ∧ t % 2 = 0 ∧ t / 2 < m + 1 then [mkHeadH (by omega)] else []) ++
      (List.finRange (m + 1)).filterMap fun p =>
        if h : p.val + 1 < m + 1 ∧ p.val + 1 < t ∧ t + p.val + 3 ≤ 2 * (m + 1) ∧
            (t + p.val) % 2 = 1 then
          some (mkCrSwap θ p.val h.1)
        else none
  let diag : ℕ → List (PlacedGate (m + 1)) := fun t =>
    if h : t = 0 then if withH then [mkHeadH (by omega)] else []
    else if h2 : 1 ≤ t ∧ t ≤ m then [mkCrSwap θ (t - 1) (by omega)]
    else []
  have hsplit : ∀ t : ℕ, fdhParamLayer withH θ (m + 1) t = rest t ++ diag t := by
    intro t
    unfold fdhParamLayer rest diag
    by_cases ht0 : t = 0
    · subst ht0
      have hfm : ((List.finRange (m + 1)).filterMap fun p =>
          if h : p.val + 1 < m + 1 ∧ p.val < 0 ∧ 0 + p.val + 3 ≤ 2 * (m + 1) ∧
              (0 + p.val) % 2 = 1 then some (mkCrSwap θ p.val h.1) else none) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro p _; rw [dite_eq_right (by omega)]
      rw [hfm, List.append_nil, ite_eq_left rfl, dite_eq_left rfl, List.nil_append]
      cases withH <;> simp
    · rw [ite_eq_right ht0, dite_eq_right ht0, List.append_assoc]
      congr 1
      by_cases htm : t ≤ m
      · have h12 : 1 ≤ t ∧ t ≤ m := ⟨by omega, htm⟩
        rw [dite_eq_left h12]
        have hrange_split : List.finRange (m + 1) =
            ((List.finRange (m + 1)).take (t - 1)) ++ [⟨t - 1, by omega⟩] ++
              ((List.finRange (m + 1)).drop t) := by
          have hdrop : (List.finRange (m + 1)).drop (t - 1) =
              ⟨t - 1, by omega⟩ :: (List.finRange (m + 1)).drop t := by
            rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
            simp [show t - 1 + 1 = t by omega]
          calc List.finRange (m + 1)
              = (List.finRange (m + 1)).take (t - 1) ++ (List.finRange (m + 1)).drop (t - 1) :=
                  (List.take_append_drop _ _).symm
            _ = (List.finRange (m + 1)).take (t - 1) ++ [⟨t - 1, by omega⟩] ++
                  (List.finRange (m + 1)).drop t := by rw [hdrop]; simp
        conv_lhs => rw [hrange_split]
        conv_rhs => rw [hrange_split]
        simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        have htake : ((List.finRange (m + 1)).take (t - 1)).filterMap (fun p =>
            if h : p.val + 1 < m + 1 ∧ p.val < t ∧ t + p.val + 3 ≤ 2 * (m + 1) ∧
                (t + p.val) % 2 = 1 then some (mkCrSwap θ p.val h.1) else none) =
          ((List.finRange (m + 1)).take (t - 1)).filterMap (fun p =>
            if h : p.val + 1 < m + 1 ∧ p.val + 1 < t ∧ t + p.val + 3 ≤ 2 * (m + 1) ∧
                (t + p.val) % 2 = 1 then some (mkCrSwap θ p.val h.1) else none) := by
          refine List.filterMap_congr fun p hp => ?_
          have hlt : p.val < t - 1 := by
            rw [List.mem_iff_getElem] at hp; obtain ⟨i, hi, rfl⟩ := hp
            simp only [List.length_take, List.length_finRange] at hi
            simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega
          by_cases hc : p.val + 1 < m + 1 ∧ p.val < t ∧ t + p.val + 3 ≤ 2 * (m + 1) ∧
              (t + p.val) % 2 = 1
          · rw [dite_eq_left hc, dite_eq_left ⟨hc.1, by omega, hc.2.2⟩]
          · rw [dite_eq_right hc, dite_eq_right (fun h => hc ⟨h.1, by omega, h.2.2⟩)]
        have hdropL : ((List.finRange (m + 1)).drop t).filterMap (fun p =>
            if h : p.val + 1 < m + 1 ∧ p.val < t ∧ t + p.val + 3 ≤ 2 * (m + 1) ∧
                (t + p.val) % 2 = 1 then some (mkCrSwap θ p.val h.1) else none) = [] := by
          rw [List.filterMap_eq_nil_iff]; intro p hp
          have hge : t ≤ p.val := by
            rw [List.mem_iff_getElem] at hp; obtain ⟨i, _, rfl⟩ := hp
            simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega
          rw [dite_eq_right (by omega)]
        have hdropR : ((List.finRange (m + 1)).drop t).filterMap (fun p =>
            if h : p.val + 1 < m + 1 ∧ p.val + 1 < t ∧ t + p.val + 3 ≤ 2 * (m + 1) ∧
                (t + p.val) % 2 = 1 then some (mkCrSwap θ p.val h.1) else none) = [] := by
          rw [List.filterMap_eq_nil_iff]; intro p hp
          have hge : t ≤ p.val := by
            rw [List.mem_iff_getElem] at hp; obtain ⟨i, _, rfl⟩ := hp
            simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega
          rw [dite_eq_right (by omega)]
        have hmidL : (t - 1) + 1 < m + 1 ∧ (t - 1) < t ∧ t + (t - 1) + 3 ≤ 2 * (m + 1) ∧
            (t + (t - 1)) % 2 = 1 := by omega
        have hmidR : ¬((t - 1) + 1 < m + 1 ∧ (t - 1) + 1 < t ∧ t + (t - 1) + 3 ≤ 2 * (m + 1) ∧
            (t + (t - 1)) % 2 = 1) := by omega
        rw [htake, hdropL, hdropR, dite_eq_left hmidL, dite_eq_right hmidR]; simp
      · rw [dite_eq_right (by omega), List.append_nil]
        refine List.filterMap_congr fun p _ => ?_
        by_cases hc : p.val + 1 < m + 1 ∧ p.val < t ∧ t + p.val + 3 ≤ 2 * (m + 1) ∧
            (t + p.val) % 2 = 1
        · rw [dite_eq_left hc, dite_eq_left ⟨hc.1, by omega, hc.2.2⟩]
        · rw [dite_eq_right hc, dite_eq_right (fun h => hc ⟨h.1, by omega, h.2.2⟩)]
  have hdisj : ∀ t s, s ≤ t → ∀ a ∈ rest s, ∀ g ∈ diag t, GatesDisjoint a g := by
    intro t s hst a ha g hg
    unfold rest at ha; unfold diag at hg
    by_cases hs0 : s = 0
    · simp [hs0] at ha
    · rw [ite_eq_right hs0, List.mem_append] at ha
      by_cases ht0 : t = 0
      · omega
      · rw [dite_eq_right ht0] at hg
        split_ifs at hg with h12
        · simp only [List.mem_singleton] at hg; subst hg
          have hst2 : 2 ≤ t := by
            rcases ha with ha | ha
            · split_ifs at ha with hse
              · omega
              · simp at ha
            · rw [List.mem_filterMap] at ha; obtain ⟨p, _, ha⟩ := ha
              split_ifs at ha with hp
              · omega
          rcases ha with ha | ha
          · split_ifs at ha with hse
            · simp only [List.mem_singleton] at ha; subst ha
              intro i j heq
              have hv := congrArg Fin.val heq
              rw [mkHeadH_wires_val, mkCrSwap_wires_val] at hv
              omega
            · simp at ha
          · rw [List.mem_filterMap] at ha; obtain ⟨p, _, ha⟩ := ha
            split_ifs at ha with hp
            · injection ha with ha; subst ha
              intro i j heq
              have hv := congrArg Fin.val heq
              rw [mkCrSwap_wires_val, mkCrSwap_wires_val] at hv
              have hgap : p.val + 2 < s := by omega
              have hi : i.val < 2 := i.isLt
              have hj : j.val < 2 := j.isLt
              omega
        · simp at hg
  have hpeel := circuit_matrix_peel_diagonal (fdhParamLayer withH θ (m + 1)) rest diag hsplit
    hdisj (2 * (m + 1))
  have hrest_eq : ((List.range (2 * (m + 1))).map rest).flatten =
      ((fdhParamCircuit withH θ m).mapWires (leftBlockEmb m 1)).toCircuit := by
    have h2m : 2 * (m + 1) = 2 + 2 * m := by ring
    rw [h2m, List.range_add, List.map_append, List.flatten_append]
    have h01 : ((List.range 2).map rest).flatten = [] := by
      have hr0 : rest 0 = [] := by simp [rest]
      have hr1 : rest 1 = [] := by
        unfold rest
        simp only [one_ne_zero, ↓reduceIte, Nat.one_mod, false_and, and_false,
          ↓reduceDIte, List.nil_append]
        rw [List.filterMap_eq_nil_iff]; intro p _; rw [dite_eq_right (by omega)]
      simp [List.range_succ, hr0, hr1]
    rw [h01, List.nil_append, List.map_map, LayeredCircuit.toCircuit_mapWires, Circuit.mapWires,
      LayeredCircuit.toCircuit_eq_flatten, fdhParamCircuit, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have ht_lt : t < 2 * m := List.mem_range.mp ht
    simp only [Function.comp_apply, rest, fdhParamLayer, List.map_append]
    rw [ite_eq_right (by omega : 2 + t ≠ 0)]
    congr 1
    · by_cases he : withH = true ∧ t % 2 = 0 ∧ t / 2 < m
      · have he' : withH = true ∧ (2 + t) % 2 = 0 ∧ (2 + t) / 2 < m + 1 :=
          ⟨he.1, by omega, by omega⟩
        rw [dite_eq_left he', dite_eq_left he]
        simp only [List.map_singleton, PlacedGate.mapWires, mkHeadH]
        congr 2; ext i; simp [wireSingle_apply, leftBlockEmb_apply]
      · have he' : ¬(withH = true ∧ (2 + t) % 2 = 0 ∧ (2 + t) / 2 < m + 1) :=
          fun h => he ⟨h.1, by omega, by omega⟩
        rw [dite_eq_right he', dite_eq_right he, List.map_nil]
    · rw [List.map_filterMap]
      have hfr : List.finRange (m + 1) =
          (List.finRange m).map (Fin.castAdd 1) ++ [⟨m, by omega⟩] := by
        refine List.ext_getElem (by simp) fun i h1 _ => ?_
        simp only [List.length_finRange] at h1
        by_cases him : i < m
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · have hieq : i = m := by omega
          subst hieq; rw [List.getElem_append_right (by simp)]; simp
      rw [hfr, List.filterMap_append, List.filterMap_map, List.filterMap_cons, List.filterMap_nil]
      have hlast : ¬(m + 1 < m + 1 ∧ m + 1 < 2 + t ∧ 2 + t + m + 3 ≤ 2 * (m + 1) ∧
          (2 + t + m) % 2 = 1) := by omega
      rw [dite_eq_right hlast]
      dsimp only
      rw [List.append_nil]
      refine List.filterMap_congr fun p _ => ?_
      simp only [Function.comp_apply, Fin.val_castAdd]
      by_cases hc : p.val + 1 < m ∧ p.val < t ∧ t + p.val + 3 ≤ 2 * m ∧ (t + p.val) % 2 = 1
      · have hc' : p.val + 1 < m + 1 ∧ p.val + 1 < 2 + t ∧
            2 + t + p.val + 3 ≤ 2 * (m + 1) ∧ (2 + t + p.val) % 2 = 1 := by omega
        rw [dite_eq_left hc', dite_eq_left hc]
        simp only [Option.map_some, PlacedGate.mapWires, mkCrSwap]
        congr 2; ext i
        rw [adjWirePair_val, Function.Embedding.trans_apply, leftBlockEmb_apply, Fin.val_castAdd,
          adjWirePair_val]
      · have hc' : ¬(p.val + 1 < m + 1 ∧ p.val + 1 < 2 + t ∧
            2 + t + p.val + 3 ≤ 2 * (m + 1) ∧ (2 + t + p.val) % 2 = 1) := by omega
        rw [dite_eq_right hc', dite_eq_right hc]; rfl
  have hdiag_eq : Circuit.matrix ((List.range (2 * (m + 1))).map diag).flatten =
      cyclicShiftGate m * headCtrlPhaseGate m θ *
        (if withH then place (headWireEmb m) Gate.hadamard else 1) := by
    have hsplit2 : 2 * (m + 1) = (m + 1) + (m + 1) := by ring
    rw [hsplit2, List.range_add, List.map_append, List.flatten_append, List.map_map]
    have htail : ((List.range (m + 1)).map (fun x => diag (m + 1 + x))).flatten = [] := by
      rw [List.flatten_eq_nil_iff]; intro l hl
      rw [List.mem_map] at hl; obtain ⟨x, _, rfl⟩ := hl
      unfold diag; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    change Circuit.matrix (((List.range (m + 1)).map diag).flatten ++
        ((List.range (m + 1)).map (fun x => diag (m + 1 + x))).flatten) = _
    rw [htail, List.append_nil, List.range_succ_eq_map, List.map_cons, List.flatten_cons,
      Circuit.matrix_append]
    have hbub : ((List.range m).map Nat.succ |>.map diag).flatten =
        (List.range m).map fun k =>
          if h : k + 1 < m + 1 then mkCrSwap θ k h
          else { arity := 1, gate := 1, wires := wireSingle ⟨0, by omega⟩ } := by
      rw [List.map_map]
      have hsing : ∀ k ∈ List.range m,
          (diag ∘ Nat.succ) k =
            [if h : k + 1 < m + 1 then mkCrSwap θ k h
            else { arity := 1, gate := 1, wires := wireSingle ⟨0, by omega⟩ }] := fun k hk => by
        have hkm : k < m := List.mem_range.mp hk
        simp only [Function.comp_apply, diag]
        rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
        simp
      have hflat : ∀ (f : ℕ → PlacedGate (m + 1)) (l : List ℕ),
          (l.map fun a => [f a]).flatten = l.map f := fun f l => by
        induction l <;> simp_all
      rw [List.map_congr_left hsing, hflat]
    rw [hbub]
    simp only [mkCrSwap]
    rw [bubble_cascade_matrix m θ]
    congr 1
    unfold diag; rw [dite_eq_left rfl]
    cases withH
    · simp
    · simp only [↓reduceIte, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mkHeadH]
      change place (wireSingle ⟨0, by omega⟩) Gate.hadamard = place (headWireEmb m) Gate.hadamard
      refine congrArg (fun e => place e Gate.hadamard) ?_
      ext i; fin_cases i; simp [wireSingle_apply, headWireEmb, blockEmb_apply_val]
  change Circuit.matrix ((List.range (2 * (m + 1))).map (fdhParamLayer withH θ (m + 1))).flatten = _
  rw [hpeel, hrest_eq, hdiag_eq]
  change (LayeredCircuit.mapWires (leftBlockEmb m 1) (fdhParamCircuit withH θ m)).matrix * _ = _
  rw [LayeredCircuit.matrix_mapWires]

/-- **Fowler–Devitt–Hollenberg (2004) 1D nearest-neighbor QFT circuit** on `m` qubits:
depth `2 * m`, at most `m ^ 2 + m` gates, `ArityBounded 2`, `LocalityRange 1`, `0` ancillas,
implementing `bitRevGate m * qftBitRev m`. -/
noncomputable def fdhCircuit (m : ℕ) : LayeredCircuit m :=
  fdhParamCircuit true (fun p => 2 * π / ((2 ^ (p + 2) : ℕ) : ℝ)) m

theorem depth_fdhCircuit (m : ℕ) : (fdhCircuit m).depth = 2 * m :=
  depth_fdhParamCircuit _ _ m

theorem gateCount_fdhCircuit_le (m : ℕ) : (fdhCircuit m).gateCount ≤ m * m + m := by
  unfold fdhCircuit
  simpa using gateCount_fdhParamCircuit_le true (fun p => 2 * π / ((2 ^ (p + 2) : ℕ) : ℝ)) m

theorem arityBounded_fdhCircuit (m : ℕ) : (fdhCircuit m).ArityBounded 2 :=
  arityBounded_fdhParamCircuit _ _ m

theorem localityRange_fdhCircuit (m : ℕ) : (fdhCircuit m).LocalityRange 1 :=
  localityRange_fdhParamCircuit _ _ m

/-- **Exact correctness of `fdhCircuit`**: `(fdhCircuit m).matrix = bitRevGate m * qftBitRev m`. -/
theorem matrix_fdhCircuit (m : ℕ) : (fdhCircuit m).matrix = bitRevGate m * qftBitRev m := by
  induction m with
  | zero =>
    apply Subtype.ext; ext y x
    have hyx : y = x := funext fun i => i.elim0
    subst hyx
    rw [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_unique]
    have hrev : (fun i : Fin 0 => (default : Fin 0 → Bool) i.rev) = default :=
      funext fun i => i.elim0
    have hyd : y = default := funext fun i => i.elim0
    subst hyd
    simp only [fdhCircuit, fdhParamCircuit, LayeredCircuit.matrix_eq_toCircuit,
      LayeredCircuit.toCircuit_eq_flatten,
      mul_zero, List.range_zero, List.map_nil, List.flatten_nil, Circuit.matrix_nil,
      Submonoid.coe_one, Matrix.one_apply_eq, bitRevGate_apply, qftBitRev_apply,
      bitsToNatBig_eq_sum, bitsToNatLittle_eq_sum]
    split_ifs with h
    · simp
    · exact absurd (funext fun i => i.elim0) h
  | succ m ih =>
    unfold fdhCircuit at ih ⊢
    rw [matrix_fdhParamCircuit_succ, ih, ite_eq_left rfl, place_mul]
    calc place (leftBlockEmb m 1) (bitRevGate m) * place (leftBlockEmb m 1) (qftBitRev m) *
          (cyclicShiftGate m *
            headCtrlPhaseGate m (fun p => 2 * π / ((2 ^ (p + 2) : ℕ) : ℝ)) *
            place (headWireEmb m) Gate.hadamard)
        = place (leftBlockEmb m 1) (bitRevGate m) *
          (place (leftBlockEmb m 1) (qftBitRev m) * cyclicShiftGate m) *
          headCtrlPhaseGate m (fun p => 2 * π / ((2 ^ (p + 2) : ℕ) : ℝ)) *
          place (headWireEmb m) Gate.hadamard := by simp only [mul_assoc]
      _ = (place (leftBlockEmb m 1) (bitRevGate m) * cyclicShiftGate m) *
          (place (tailBlockEmb m) (qftBitRev m) *
            headCtrlPhaseGate m (fun p => 2 * π / ((2 ^ (p + 2) : ℕ) : ℝ)) *
            place (headWireEmb m) Gate.hadamard) := by
          rw [place_left_mul_cyclicShift]; simp only [mul_assoc]
      _ = bitRevGate (m + 1) * qftBitRev (m + 1) := by
          rw [place_bitRev_mul_cyclicShift]
          congr 1
          apply Subtype.ext; ext y x
          let mid : Fin (m + 1) → Bool := fun i => if i.val = 0 then y 0 else x i
          have hRHS : ((place (tailBlockEmb m) (qftBitRev m) *
              headCtrlPhaseGate m (fun p => 2 * π / ((2 ^ (p + 2) : ℕ) : ℝ)) *
              place (headWireEmb m) Gate.hadamard : Gate (m + 1)) : Matrix _ _ ℂ) y x =
            (qftBitRev m : Matrix _ _ ℂ) (fun k : Fin m => y k.succ) (fun k : Fin m => x k.succ) *
            (∏ k : Fin m, if y 0 && x k.succ then
              Complex.exp (Complex.I * ((2 * π / ((2 ^ (k.val + 2) : ℕ) : ℝ) : ℝ) : ℂ)) else 1) *
            (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 0)
              (fun _ => x 0) := by
            simp only [Submonoid.coe_mul, Matrix.mul_apply]
            rw [Finset.sum_eq_single mid]
            · rw [Finset.sum_eq_single mid]
              · have hD : (headCtrlPhaseGate m
                    (fun p => 2 * π / ((2 ^ (p + 2) : ℕ) : ℝ)) : Matrix _ _ ℂ) mid mid =
                    ∏ k : Fin m, if y 0 && x k.succ then
                      Complex.exp (Complex.I * ((2 * π / ((2 ^ (k.val + 2) : ℕ) : ℝ) : ℝ) : ℂ))
                    else 1 := by
                  change Matrix.diagonal _ mid mid = _
                  rw [Matrix.diagonal_apply_eq]
                  refine Finset.prod_congr rfl fun k _ => ?_
                  have h0 : mid ⟨0, by omega⟩ = y 0 := by simp [mid]
                  have hk : mid ⟨k.val + 1, by omega⟩ = x k.succ := by
                    simp [mid]; congr 1
                  rw [h0, hk]
                have hT : (place (tailBlockEmb m) (qftBitRev m) : Matrix _ _ ℂ) y mid =
                    (qftBitRev m : Matrix _ _ ℂ)
                      (fun k : Fin m => y k.succ) (fun k : Fin m => x k.succ) := by
                  rw [place_apply, ite_eq_left]
                  · refine congrArg₂ (qftBitRev m : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ?_ ?_
                    · funext k; apply congrArg y; ext; simp [tailBlockEmb, blockEmb_apply_val]
                    · funext k; dsimp only [Function.comp_apply, mid]
                      have hne : (tailBlockEmb m k).val ≠ 0 := by
                        simp [tailBlockEmb, blockEmb_apply_val]
                      rw [ite_eq_right hne]
                      apply congrArg x; ext; simp [tailBlockEmb, blockEmb_apply_val]
                  · intro j hj
                    have hj0 : j.val = 0 := by
                      by_contra hne
                      have hjlt := j.isLt
                      exact hj ⟨⟨j.val - 1, by omega⟩, Fin.ext (by
                        simp only [tailBlockEmb, blockEmb_apply_val]; omega)⟩
                    have hjeq : j = 0 := Fin.ext hj0
                    subst hjeq; simp [mid]
                have hH : (place (headWireEmb m) Gate.hadamard : Matrix _ _ ℂ) mid x =
                    (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                      (fun _ => y 0) (fun _ => x 0) := by
                  rw [place_apply, ite_eq_left]
                  · refine congrArg₂ (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ?_ ?_
                    · funext i; fin_cases i
                      have h0 : headWireEmb m 0 = 0 :=
                        Fin.ext (by simp [headWireEmb, blockEmb_apply_val])
                      simp [mid, h0]
                    · funext _; apply congrArg x; ext; simp [headWireEmb, blockEmb_apply_val]
                  · intro j hj
                    have hjne : j ≠ 0 := fun h0 =>
                      hj ⟨0, Fin.ext (by simp [headWireEmb, blockEmb_apply_val, h0])⟩
                    simp [mid, hjne]
                rw [hT, hD, hH]
              · intro w _ hw
                change _ * Matrix.diagonal _ w mid = 0
                rw [Matrix.diagonal_apply_ne _ hw, mul_zero]
              · intro h; exact absurd (Finset.mem_univ mid) h
            · intro z _ hz
              have h0 : ∑ w : Fin (m + 1) → Bool,
                  (place (tailBlockEmb m) (qftBitRev m) : Matrix _ _ ℂ) y w *
                  (headCtrlPhaseGate m
                    (fun p => 2 * π / ((2 ^ (p + 2) : ℕ) : ℝ)) : Matrix _ _ ℂ) w z *
                  (place (headWireEmb m) Gate.hadamard : Matrix _ _ ℂ) z x = 0 := by
                refine Finset.sum_eq_zero fun w _ => ?_
                by_cases hwz : w = z
                · subst hwz
                  rw [place_apply, place_apply]
                  split_ifs with h1 h2
                  · exfalso; apply hz; funext j
                    by_cases hj0 : j.val = 0
                    · have hjeq : j = 0 := Fin.ext hj0
                      subst hjeq
                      have hnot : ¬∃ i : Fin m, tailBlockEmb m i = 0 := by
                        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
                        simp [tailBlockEmb, blockEmb_apply_val] at this
                      simpa [mid] using (h1 0 hnot).symm
                    · have hnot : ¬∃ i : Fin 1, headWireEmb m i = j := by
                        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
                        simp [headWireEmb, blockEmb_apply_val] at this; omega
                      have hjne : j ≠ 0 := fun h0 => hj0 (by simp [h0])
                      simpa [mid, hjne] using h2 j hnot
                  all_goals simp
                · have hd : (headCtrlPhaseGate m
                      (fun p => 2 * π / ((2 ^ (p + 2) : ℕ) : ℝ)) : Matrix _ _ ℂ) w z = 0 := by
                    change Matrix.diagonal _ w z = 0
                    exact Matrix.diagonal_apply_ne _ hwz
                  rw [hd, mul_zero, zero_mul]
              simpa [Finset.sum_mul] using h0
            · intro h; exact absurd (Finset.mem_univ mid) h
          have hlit1 : bitsToNatLittle (fun _ : Fin 1 => y 0) = if y 0 then 1 else 0 := by
            rw [bitsToNatLittle_eq_sum, Fin.sum_univ_one]; simp
          have hbig1 : bitsToNatBig (fun _ : Fin 1 => x 0) = if x 0 then 1 else 0 := by
            rw [bitsToNatBig_eq_sum, Fin.sum_univ_one]; simp
          rw [hRHS, ← qftBitRev_one_eq_hadamard, qftBitRev_apply, qftBitRev_apply, qftBitRev_apply,
            hlit1, hbig1, bitsToNatBig_succ, bitsToNatLittle_succ]
          have hprod : (∏ k : Fin m, if y 0 && x k.succ then
                Complex.exp (Complex.I * ((2 * π / ((2 ^ (k.val + 2) : ℕ) : ℝ) : ℝ) : ℂ))
              else 1) =
              Complex.exp (2 * π * Complex.I *
                ((if y 0 then 1 else 0 : ℕ) : ℂ) *
                (bitsToNatBig (fun k : Fin m => x k.succ) : ℂ) / ((2 ^ (m + 1) : ℕ) : ℂ)) := by
            have h1 : ∀ k : Fin m,
                (if y 0 && x k.succ then
                  Complex.exp (Complex.I * ((2 * π / ((2 ^ (k.val + 2) : ℕ) : ℝ) : ℝ) : ℂ))
                else 1) =
                Complex.exp (if y 0 && x k.succ then
                  Complex.I * ((2 * π / ((2 ^ (k.val + 2) : ℕ) : ℝ) : ℝ) : ℂ) else 0) :=
              fun k => by split_ifs <;> simp
            simp_rw [h1, ← Complex.exp_sum]
            congr 1
            cases hy0 : y 0
            · simp
            · simp only [Bool.true_and, ↓reduceIte, Nat.cast_one, mul_one, bitsToNatBig_eq_sum,
                Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hxk : x k.succ = true
              · rw [ite_eq_left hxk, ite_eq_left hxk]
                have hpow : ((2 ^ (m + 1) : ℕ) : ℂ) =
                    ((2 ^ (m - 1 - k.val) : ℕ) : ℂ) * ((2 ^ (k.val + 2) : ℕ) : ℂ) := by
                  rw [← Nat.cast_mul, ← pow_add]; congr 2; omega
                rw [hpow]
                have h1 : ((2 ^ (m - 1 - k.val) : ℕ) : ℂ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (by positivity)
                have h2 : ((2 ^ (k.val + 2) : ℕ) : ℂ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (by positivity)
                push_cast; field_simp [h1, h2]
              · rw [ite_eq_right hxk, ite_eq_right hxk]; simp
          rw [hprod]
          have hsqrt : (Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) : ℂ) =
              (Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ) * (Real.sqrt ((2 ^ 1 : ℕ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
            congr 2; exact_mod_cast pow_succ 2 m
          rw [hsqrt]
          have hcomb :
              Complex.exp (2 * π * Complex.I * (bitsToNatBig (fun k : Fin m => x k.succ) : ℂ) *
                (bitsToNatLittle (fun k : Fin m => y k.succ) : ℂ) / ((2 ^ m : ℕ) : ℂ)) /
                (Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * ((if y 0 then 1 else 0 : ℕ) : ℂ) *
                (bitsToNatBig (fun k : Fin m => x k.succ) : ℂ) / ((2 ^ (m + 1) : ℕ) : ℂ)) *
              (Complex.exp (2 * π * Complex.I * ((if x 0 then 1 else 0 : ℕ) : ℂ) *
                ((if y 0 then 1 else 0 : ℕ) : ℂ) / ((2 ^ 1 : ℕ) : ℂ)) /
                (Real.sqrt ((2 ^ 1 : ℕ) : ℝ) : ℂ)) =
              Complex.exp (2 * π * Complex.I * (bitsToNatBig (fun k : Fin m => x k.succ) : ℂ) *
                (bitsToNatLittle (fun k : Fin m => y k.succ) : ℂ) / ((2 ^ m : ℕ) : ℂ) +
                2 * π * Complex.I * ((if y 0 then 1 else 0 : ℕ) : ℂ) *
                (bitsToNatBig (fun k : Fin m => x k.succ) : ℂ) / ((2 ^ (m + 1) : ℕ) : ℂ) +
                2 * π * Complex.I * ((if x 0 then 1 else 0 : ℕ) : ℂ) *
                ((if y 0 then 1 else 0 : ℕ) : ℂ) / ((2 ^ 1 : ℕ) : ℂ)) /
              ((Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ) * (Real.sqrt ((2 ^ 1 : ℕ) : ℝ) : ℂ)) := by
            rw [Complex.exp_add, Complex.exp_add]; ring
          rw [hcomb]
          congr 1
          have hpowm : ((2 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          have hpow1 : ((2 ^ (m + 1) : ℕ) : ℂ) = 2 * ((2 ^ m : ℕ) : ℂ) := by
            rw [pow_succ', Nat.cast_mul]; norm_num
          have hdiff :
              2 * π * Complex.I *
                  (((if x 0 then 2 ^ m else 0) +
                    bitsToNatBig (fun k : Fin m => x k.succ) : ℕ) : ℂ) *
                  (((if y 0 then 1 else 0) +
                    2 * bitsToNatLittle (fun k : Fin m => y k.succ) : ℕ) : ℂ) /
                  ((2 ^ (m + 1) : ℕ) : ℂ) =
                (2 * π * Complex.I * (bitsToNatBig (fun k : Fin m => x k.succ) : ℂ) *
                  (bitsToNatLittle (fun k : Fin m => y k.succ) : ℂ) / ((2 ^ m : ℕ) : ℂ) +
                  2 * π * Complex.I * ((if y 0 then 1 else 0 : ℕ) : ℂ) *
                  (bitsToNatBig (fun k : Fin m => x k.succ) : ℂ) / ((2 ^ (m + 1) : ℕ) : ℂ) +
                  2 * π * Complex.I * ((if x 0 then 1 else 0 : ℕ) : ℂ) *
                  ((if y 0 then 1 else 0 : ℕ) : ℂ) / ((2 ^ 1 : ℕ) : ℂ)) +
                2 * π * Complex.I *
                  (((if x 0 then 1 else 0) *
                    bitsToNatLittle (fun k : Fin m => y k.succ) : ℕ) : ℂ) := by
            rw [hpow1]
            cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp <;> field_simp [hpowm] <;> ring
          conv_rhs => rw [hdiff, Complex.exp_add, exp_two_pi_I_nat, mul_one]

/-- 1D nearest-neighbor wire-reversal SWAP network on `m` qubits: depth `2 * m`, at most `m ^ 2`
2-qubit gates, `ArityBounded 2`, `LocalityRange 1`, implementing `bitRevGate m`. -/
noncomputable def swapRevCircuit (m : ℕ) : LayeredCircuit m :=
  fdhParamCircuit false (fun _ => 0) m

theorem depth_swapRevCircuit (m : ℕ) : (swapRevCircuit m).depth = 2 * m :=
  depth_fdhParamCircuit _ _ m

theorem gateCount_swapRevCircuit_le (m : ℕ) : (swapRevCircuit m).gateCount ≤ m * m := by
  unfold swapRevCircuit
  simpa using gateCount_fdhParamCircuit_le false (fun _ => 0) m

theorem arityBounded_swapRevCircuit (m : ℕ) : (swapRevCircuit m).ArityBounded 2 :=
  arityBounded_fdhParamCircuit _ _ m

theorem localityRange_swapRevCircuit (m : ℕ) : (swapRevCircuit m).LocalityRange 1 :=
  localityRange_fdhParamCircuit _ _ m

/-- **Exact correctness of `swapRevCircuit`**: `(swapRevCircuit m).matrix = bitRevGate m`. -/
theorem matrix_swapRevCircuit (m : ℕ) : (swapRevCircuit m).matrix = bitRevGate m := by
  induction m with
  | zero =>
    apply Subtype.ext; ext y x
    have hyx : y = x := funext fun i => i.elim0
    subst hyx
    have hrev : (fun i : Fin 0 => y i.rev) = y := funext fun i => i.elim0
    simp [swapRevCircuit, fdhParamCircuit, LayeredCircuit.matrix_eq_toCircuit,
      LayeredCircuit.toCircuit_eq_flatten, bitRevGate_apply, hrev]
  | succ m ih =>
    unfold swapRevCircuit at ih ⊢
    rw [matrix_fdhParamCircuit_succ, ih]
    have hone : headCtrlPhaseGate m (fun _ => 0) = 1 := by
      apply Subtype.ext; ext y x
      change Matrix.diagonal _ y x = (1 : Matrix _ _ ℂ) y x
      simp only [Matrix.diagonal_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        ite_self, Finset.prod_const_one, Matrix.one_apply]
    rw [hone, ite_eq_right (by decide : ¬(false = true)), mul_one, mul_one,
      place_bitRev_mul_cyclicShift]

/-- **1D Nearest-Neighbor Exact QFT Circuit** on `m` qubits (`exactQftNN1DCircuit m`):
depth `4 * m`, at most `2 * m ^ 2 + m` 1- and 2-qubit gates, strict `LocalityRange 1`
(1D nearest-neighbor), `0` ancillas, and exact matrix `qftBitRev m`. -/
noncomputable def exactQftNN1DCircuit (m : ℕ) : LayeredCircuit m :=
  (fdhCircuit m).append (swapRevCircuit m)

theorem depth_exactQftNN1DCircuit (m : ℕ) : (exactQftNN1DCircuit m).depth = 4 * m := by
  unfold exactQftNN1DCircuit
  rw [LayeredCircuit.depth_append, depth_fdhCircuit, depth_swapRevCircuit]
  omega

theorem gateCount_exactQftNN1DCircuit_le (m : ℕ) :
    (exactQftNN1DCircuit m).gateCount ≤ 2 * (m * m) + m := by
  unfold exactQftNN1DCircuit
  rw [LayeredCircuit.gateCount_append]
  have h1 := gateCount_fdhCircuit_le m
  have h2 := gateCount_swapRevCircuit_le m
  omega

theorem arityBounded_exactQftNN1DCircuit (m : ℕ) :
    (exactQftNN1DCircuit m).ArityBounded 2 :=
  LayeredCircuit.arityBounded_append (arityBounded_fdhCircuit m) (arityBounded_swapRevCircuit m)

theorem localityRange_exactQftNN1DCircuit (m : ℕ) :
    (exactQftNN1DCircuit m).LocalityRange 1 :=
  LayeredCircuit.localityRange_append (localityRange_fdhCircuit m) (localityRange_swapRevCircuit m)

/-- **Exact correctness of `exactQftNN1DCircuit`**:
`(exactQftNN1DCircuit m).matrix = qftBitRev m`. -/
theorem matrix_exactQftNN1DCircuit (m : ℕ) :
    (exactQftNN1DCircuit m).matrix = qftBitRev m := by
  unfold exactQftNN1DCircuit
  rw [LayeredCircuit.matrix_append, matrix_swapRevCircuit, matrix_fdhCircuit,
    ← mul_assoc, bitRevGate_mul_self, one_mul]

end NearestNeighborQFT

end Papers.arxiv_2505_00701
