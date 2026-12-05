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

public import Papers.arxiv_2504_17965.Permutations
public import Papers.arxiv_2504_17965.OneHotPrep
public import CslibFrontier.Foundations.Quantum.Bipartite
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Register Layouts, Subregister Operations, and Composite Quantum States

This module defines the qubit counts, wire-block embeddings, multi-controlled subregister swap and
bit-flip schedules, composite tensor product states, inverted word representation states `|σ⟩_p`,
and orthonormal entangling ancilla states `|φ_σ⟩_a` used across all five Quantum Fisher-Yates
algorithms and their one-hot variants in arXiv:2504.17965.

## Main definitions

* `permWidth`, `entanglingAncillaQubits`, `oneHotAncillaQubits`: subregister and ancilla widths.
* `qubitCountA`, `qubitCountATilde`, `qubitCountB`, `qubitCountBTilde`, `qubitCountC` and their
  one-hot counterparts `qubitCountAOH`–`qubitCountCOH` (Eqs. (7)–(11) and Table II).
* `subregEmb`, `multiCtrlSubregSwapSchedule`, `multiCtrlBitFlipSchedule`: reusable wire-block
  embeddings and composite multi-controlled register operations.
* `tensorQubits`, `prodBlocksState`, `permKet`: composite tensor states and inverted word states.
* `entanglingAncillaKet`, `oneHotEntanglingAncillaKet`: orthonormal ancilla states indexed by
  `Equiv.Perm (Fin n)` via monotone factorizations.

## Main results

* `eval_mapWires_ket_eq`: lifting subcircuit ket evaluations onto embedded subregisters.
* `eval_multiCtrlSubregSwapSchedule_ket`, `eval_multiCtrlBitFlipSchedule_ket`: exact computational
  basis semantics for multi-controlled subregister swaps and bit-flip cascades.
* `prodBlocksState_comp_perm`: exact permutation action on arbitrary product data states.
* `orthonormal_entanglingAncillaKet`, `orthonormal_oneHotEntanglingAncillaKet`: orthonormality of
  the entangling ancilla states `|φ_σ⟩_a`.
-/

public section

namespace Papers.arxiv_2504_17965

open Cslib.Quantum

/-! ### Register widths and qubit counts (Eqs. (7)–(11) and Table II) -/

/-- Qubit width `⌈log₂(n)⌉` of each permutation subregister `H_{p : k}`. -/
def permWidth (n : ℕ) : ℕ := Nat.clog 2 n

/-- Equation lemma rewriting `permWidth n` as `Nat.clog 2 n`. -/
theorem permWidth_eq (n : ℕ) : permWidth n = Nat.clog 2 n := by rfl

/-- Total ancilla qubits `∑_{i=1}^{n-1} |i|_bin` for entangling binary algorithms `Ã, B̃, C`. -/
def entanglingAncillaQubits (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 n, numBits i

/-- Equation lemma rewriting `entanglingAncillaQubits n` as `∑ i ∈ Finset.Ico 1 n, numBits i`. -/
theorem entanglingAncillaQubits_eq (n : ℕ) :
    entanglingAncillaQubits n = ∑ i ∈ Finset.Ico 1 n, numBits i := by rfl

/-- Starting offset `∑_{r=1}^{i-1} |r|_bin` of subregister `H_{a : i}` inside `H_a`. -/
def entanglingAncillaOffset (i : ℕ) : ℕ :=
  ∑ r ∈ Finset.Ico 1 i, numBits r

/-- Total ancilla qubits `∑_{i=1}^{n-1} i` for entangling one-hot algorithms `Ã_oh`, `B̃_oh`,
`C_oh`. -/
def oneHotAncillaQubits (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 n, i

/-- Starting offset `∑_{r=1}^{i-1} r` of one-hot subregister `H_{a : i}` inside `H_a`. -/
def oneHotAncillaOffset (i : ℕ) : ℕ :=
  ∑ r ∈ Finset.Ico 1 i, r

/-- Qubit count `Q(A) = n ⌈log₂ n⌉ + ⌈log₂ n⌉ = (n + 1) ⌈log₂ n⌉` (Eq. (7), `main.tex:442`). -/
abbrev qubitCountA (n : ℕ) : ℕ := n * permWidth n + permWidth n

/-- Qubit count `Q(Ã) = n ⌈log₂ n⌉ + ∑_{i=1}^{n-1} |i|_bin` (Eq. (8), `main.tex:451`). -/
abbrev qubitCountATilde (n : ℕ) : ℕ := n * permWidth n + entanglingAncillaQubits n

/-- Qubit count `Q(B) = Q(A) + n * m` (Eq. (9), `main.tex:457`). -/
abbrev qubitCountB (m n : ℕ) : ℕ := qubitCountA n + n * m

/-- Qubit count `Q(B̃) = Q(Ã) + n * m` (Eq. (10), `main.tex:463`). -/
abbrev qubitCountBTilde (m n : ℕ) : ℕ := qubitCountATilde n + n * m

/-- Qubit count `Q(C) = ∑_{i=1}^{n-1} |i|_bin + n * m` (Eq. (11), `main.tex:468`). -/
abbrev qubitCountC (m n : ℕ) : ℕ := entanglingAncillaQubits n + n * m

/-- Qubit count `Q(A_oh) = n ⌈log₂ n⌉ + (n - 1)` (Table II, `main.tex:676, 692`). -/
abbrev qubitCountAOH (n : ℕ) : ℕ := n * permWidth n + (n - 1)

/-- Qubit count `Q(Ã_oh) = n ⌈log₂ n⌉ + ∑_{i=1}^{n-1} i` (Table II, `main.tex:677, 699`). -/
abbrev qubitCountATildeOH (n : ℕ) : ℕ := n * permWidth n + oneHotAncillaQubits n

/-- Qubit count `Q(B_oh) = Q(A_oh) + n * m` (Table II, `main.tex:678`). -/
abbrev qubitCountBOH (m n : ℕ) : ℕ := qubitCountAOH n + n * m

/-- Qubit count `Q(B̃_oh) = Q(Ã_oh) + n * m` (Table II, `main.tex:679`). -/
abbrev qubitCountBTildeOH (m n : ℕ) : ℕ := qubitCountATildeOH n + n * m

/-- Qubit count `Q(C_oh) = ∑_{i=1}^{n-1} i + n * m` (Table II, `main.tex:680`). -/
abbrev qubitCountCOH (m n : ℕ) : ℕ := oneHotAncillaQubits n + n * m

/-- Equation lemma expanding `qubitCountA n`. -/
theorem qubitCountA_eq (n : ℕ) : qubitCountA n = n * permWidth n + permWidth n := by rfl

/-- Equation lemma expanding `qubitCountATilde n`. -/
theorem qubitCountATilde_eq (n : ℕ) :
    qubitCountATilde n = n * permWidth n + entanglingAncillaQubits n := by rfl

/-- Equation lemma expanding `qubitCountB m n`. -/
theorem qubitCountB_eq (m n : ℕ) : qubitCountB m n = qubitCountA n + n * m := by rfl

/-- Equation lemma expanding `qubitCountBTilde m n`. -/
theorem qubitCountBTilde_eq (m n : ℕ) :
    qubitCountBTilde m n = qubitCountATilde n + n * m := by rfl

/-- Equation lemma expanding `qubitCountC m n`. -/
theorem qubitCountC_eq (m n : ℕ) :
    qubitCountC m n = entanglingAncillaQubits n + n * m := by rfl

/-- Equation lemma expanding `qubitCountAOH n`. -/
theorem qubitCountAOH_eq (n : ℕ) : qubitCountAOH n = n * permWidth n + (n - 1) := by rfl

/-- Equation lemma expanding `qubitCountATildeOH n`. -/
theorem qubitCountATildeOH_eq (n : ℕ) :
    qubitCountATildeOH n = n * permWidth n + oneHotAncillaQubits n := by rfl

/-- Equation lemma expanding `qubitCountBOH m n`. -/
theorem qubitCountBOH_eq (m n : ℕ) : qubitCountBOH m n = qubitCountAOH n + n * m := by rfl

/-- Equation lemma expanding `qubitCountBTildeOH m n`. -/
theorem qubitCountBTildeOH_eq (m n : ℕ) :
    qubitCountBTildeOH m n = qubitCountATildeOH n + n * m := by rfl

/-- Equation lemma expanding `qubitCountCOH m n`. -/
theorem qubitCountCOH_eq (m n : ℕ) :
    qubitCountCOH m n = oneHotAncillaQubits n + n * m := by rfl

theorem entanglingAncillaOffset_succ {i : ℕ} (hi : 1 ≤ i) :
    entanglingAncillaOffset (i + 1) = entanglingAncillaOffset i + numBits i := by
  simp only [entanglingAncillaOffset]
  rw [Finset.sum_Ico_succ_top hi]

theorem entanglingAncillaOffset_mono {i j : ℕ} (hij : i ≤ j) :
    entanglingAncillaOffset i ≤ entanglingAncillaOffset j := by
  simp only [entanglingAncillaOffset]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hij)

theorem entanglingAncillaOffset_add_numBits_le {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    entanglingAncillaOffset i + numBits i ≤ entanglingAncillaOffset j := by
  rw [← entanglingAncillaOffset_succ hi]
  exact entanglingAncillaOffset_mono hij

theorem entanglingAncillaOffset_add_numBits_le_total {i n : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    entanglingAncillaOffset i + numBits i ≤ entanglingAncillaQubits n :=
  entanglingAncillaOffset_add_numBits_le hi hin

theorem oneHotAncillaOffset_succ {i : ℕ} (hi : 1 ≤ i) :
    oneHotAncillaOffset (i + 1) = oneHotAncillaOffset i + i := by
  simp only [oneHotAncillaOffset]
  rw [Finset.sum_Ico_succ_top hi]

theorem oneHotAncillaOffset_mono {i j : ℕ} (hij : i ≤ j) :
    oneHotAncillaOffset i ≤ oneHotAncillaOffset j := by
  simp only [oneHotAncillaOffset]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hij)

theorem oneHotAncillaOffset_add_le {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    oneHotAncillaOffset i + i ≤ oneHotAncillaOffset j := by
  rw [← oneHotAncillaOffset_succ hi]
  exact oneHotAncillaOffset_mono hij

theorem oneHotAncillaOffset_add_le_total {i n : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    oneHotAncillaOffset i + i ≤ oneHotAncillaQubits n :=
  oneHotAncillaOffset_add_le hi hin

/-- Closed form `oneHotAncillaQubits n = n * (n - 1) / 2`. -/
theorem oneHotAncillaQubits_eq (n : ℕ) :
    oneHotAncillaQubits n = n * (n - 1) / 2 := by
  have h2 : 2 * oneHotAncillaQubits n = n * (n - 1) := by
    induction n with
    | zero => simp [oneHotAncillaQubits]
    | succ k ih =>
      cases k with
      | zero => simp [oneHotAncillaQubits]
      | succ m =>
        have hsucc : oneHotAncillaQubits (m + 2) = oneHotAncillaQubits (m + 1) + (m + 1) :=
          oneHotAncillaOffset_succ (i := m + 1) (by omega)
        have hsub1 : m + 1 - 1 = m := by omega
        have hsub2 : m + 2 - 1 = m + 1 := by omega
        rw [hsucc, hsub2, mul_add, ih, hsub1]
        ring
  omega

theorem numBits_le_permWidth {i n : ℕ} (hin : i < n) :
    numBits i ≤ permWidth n :=
  numBits_le_clog hin

theorem lt_two_pow_permWidth {k n : ℕ} (hk : k < n) : k < 2 ^ permWidth n := by
  calc k < n := hk
    _ ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n

theorem lt_two_pow_numBits_of_le {j i : ℕ} (hji : j ≤ i) : j < 2 ^ numBits i :=
  lt_of_le_of_lt hji (lt_two_pow_numBits i)

/-! ### Contiguous subregister wire embeddings -/

/-- Contiguous `w`-qubit subregister embedding starting at `offset` inside an `N`-qubit register. -/
def subregEmb (N offset w : ℕ) (h : offset + w ≤ N) : Fin w ↪ Fin N where
  toFun r := ⟨offset + r.val, by omega⟩
  inj' a b hab := Fin.ext (by
    have := congrArg Fin.val hab
    dsimp only at this
    omega)

@[simp]
theorem subregEmb_apply {N offset w : ℕ} (h : offset + w ≤ N) (r : Fin w) :
    (subregEmb N offset w h r).val = offset + r.val := by
  rfl

/-- Two contiguous blocks with `o₁ + w₁ ≤ o₂` have disjoint wires. -/
theorem subregEmb_ne_of_le {N o₁ w₁ o₂ w₂ : ℕ} (h₁ : o₁ + w₁ ≤ N) (h₂ : o₂ + w₂ ≤ N)
    (hsep : o₁ + w₁ ≤ o₂) (a : Fin w₁) (b : Fin w₂) :
    subregEmb N o₁ w₁ h₁ a ≠ subregEmb N o₂ w₂ h₂ b := by
  intro heq
  have := congrArg Fin.val heq
  simp only [subregEmb_apply] at this
  omega

/-- Two contiguous blocks with `o₁ + w₁ ≤ o₂` have disjoint image finsets. -/
theorem subregEmb_disjoint_of_le {N o₁ w₁ o₂ w₂ : ℕ} (h₁ : o₁ + w₁ ≤ N) (h₂ : o₂ + w₂ ≤ N)
    (hsep : o₁ + w₁ ≤ o₂) :
    Disjoint (Finset.univ.image (subregEmb N o₁ w₁ h₁))
      (Finset.univ.image (subregEmb N o₂ w₂ h₂)) := by
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hz₂
  exact subregEmb_ne_of_le h₁ h₂ hsep a b hab.symm

/-- Sub-block `k` (`k < n`) of width `w` starting at `base + k * w` inside an `N`-qubit register. -/
def blockSubregEmb (N base n w : ℕ) (h : base + n * w ≤ N) (k : Fin n) : Fin w ↪ Fin N :=
  subregEmb N (base + k.val * w) w (by
    have hmul : (k.val + 1) * w ≤ n * w := Nat.mul_le_mul_right w k.isLt
    rw [Nat.add_mul, one_mul] at hmul
    omega)

@[simp]
theorem blockSubregEmb_apply {N base n w : ℕ} (h : base + n * w ≤ N) (k : Fin n) (r : Fin w) :
    (blockSubregEmb N base n w h k r).val = base + k.val * w + r.val := by
  rfl

/-- Distinct block indices `j ≠ k` yield disjoint wire embeddings. -/
theorem blockSubregEmb_ne {N base n w : ℕ} (h : base + n * w ≤ N) {j k : Fin n} (hjk : j ≠ k)
    (a b : Fin w) :
    blockSubregEmb N base n w h j a ≠ blockSubregEmb N base n w h k b := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [blockSubregEmb_apply] at hval
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · have hmul : (j.val + 1) * w ≤ k.val * w := Nat.mul_le_mul_right w hlt
    rw [Nat.add_mul, one_mul] at hmul
    omega
  · have hmul : (k.val + 1) * w ≤ j.val * w := Nat.mul_le_mul_right w hgt
    rw [Nat.add_mul, one_mul] at hmul
    omega

/-! ### Lifting subcircuit evaluations via `Circuit.mapWires` -/

/-- `y = glue e z x` iff `y` agrees with `x` off `e` and equals `z` on `e`. -/
theorem eq_glue_iff {ι : Type*} [Fintype ι] {N : ℕ} (e : ι ↪ Fin N)
    (z : ι → Bool) (x y : Fin N → Bool) :
    y = glue e z x ↔ AgreeOff e y x ∧ y ∘ e = z := by
  constructor
  · rintro rfl
    exact ⟨agreeOff_glue e z x, glue_comp e z x⟩
  · rintro ⟨hoff, rfl⟩
    exact (glue_comp_of_agreeOff hoff).symm

/-- Evaluating `C.mapWires e` on `|x⟩` acts on the `e`-bits and leaves all off-`e` bits fixed. -/
theorem eval_mapWires_ket_eq {m N : ℕ} {ι : Type*} [Fintype ι] (e : Fin m ↪ Fin N)
    (C : Circuit m) (x : Fin N → Bool) (α : ι → ℂ) (b : ι → (Fin m → Bool))
    (h : C.eval (ket (x ∘ e)) = ∑ k : ι, α k • ket (b k)) :
    (C.mapWires e).eval (ket x) = ∑ k : ι, α k • ket (glue e (b k) x) := by
  ext y
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires]
  have hy_rhs :
      (∑ k : ι, α k • ket (glue e (b k) x)).ofLp y =
        ∑ k : ι, α k * if y = glue e (b k) x then 1 else 0 := by
    simp [ket, Pi.single_apply]
  rw [hy_rhs]
  by_cases hoff : AgreeOff e y x
  · rw [ite_eq_left hoff, ← Circuit.eval_ket_apply, h]
    have hy_lhs :
        (∑ k : ι, α k • ket (b k)).ofLp (y ∘ e) =
          ∑ k : ι, α k * if y ∘ e = b k then 1 else 0 := by
      simp [ket, Pi.single_apply]
    rw [hy_lhs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : y = glue e (b k) x ↔ y ∘ e = b k := by
      rw [eq_glue_iff]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hoff, h'⟩⟩
    rw [if_congr hiff rfl rfl]
  · rw [ite_eq_right hoff]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : y ≠ glue e (b k) x := fun h' ↦ hoff ((eq_glue_iff e (b k) x y).mp h').1
    simp [hne]

/-- Specialization of `eval_mapWires_ket_eq` to a scaled sum `c • ∑ k, ket (b k)`. -/
theorem eval_mapWires_ket_smul_sum {m N : ℕ} {ι : Type*} [Fintype ι] (e : Fin m ↪ Fin N)
    (C : Circuit m) (x : Fin N → Bool) (c : ℂ) (b : ι → (Fin m → Bool))
    (h : C.eval (ket (x ∘ e)) = c • ∑ k : ι, ket (b k)) :
    (C.mapWires e).eval (ket x) = c • ∑ k : ι, ket (glue e (b k) x) := by
  rw [Finset.smul_sum] at h ⊢
  exact eval_mapWires_ket_eq e C x (fun _ ↦ c) b h

/-- Specialization of `eval_mapWires_ket_eq` to a single basis state output. -/
theorem eval_mapWires_ket_single {m N : ℕ} (e : Fin m ↪ Fin N)
    (C : Circuit m) (x : Fin N → Bool) (b : Fin m → Bool)
    (h : C.eval (ket (x ∘ e)) = ket b) :
    (C.mapWires e).eval (ket x) = ket (glue e b x) := by
  have h' : C.eval (ket (x ∘ e)) = ∑ _ : Unit, (1 : ℂ) • ket b := by simpa using h
  simpa using eval_mapWires_ket_eq e C x (fun _ : Unit ↦ 1) (fun _ ↦ b) h'

/-! ### Multi-controlled subregister swaps and bit-flip cascades -/

/-- Embedding `Fin (c + 2) ↪ Fin N` assembling `c` control wires and 2 distinct swap targets. -/
def ctrlSwapWiresEmb {N c : ℕ} (ec : Fin c ↪ Fin N) (a b : Fin N)
    (ha : ∀ r : Fin c, ec r ≠ a) (hb : ∀ r : Fin c, ec r ≠ b) (hab : a ≠ b) :
    Fin (c + 2) ↪ Fin N where
  toFun k :=
    if hk : k.val < c then ec ⟨k.val, hk⟩
    else if k.val = c then a else b
  inj' x y hxy := by
    apply Fin.ext
    by_cases hx : x.val < c <;> by_cases hy : y.val < c
    · simp only [dite_eq_left hx, dite_eq_left hy] at hxy
      exact congrArg (Fin.val (n := c)) (ec.injective hxy)
    · simp only [dite_eq_left hx, dite_eq_right hy] at hxy
      split_ifs at hxy
      · exact absurd hxy (ha _)
      · exact absurd hxy (hb _)
    · simp only [dite_eq_right hx, dite_eq_left hy] at hxy
      split_ifs at hxy
      · exact absurd hxy.symm (ha _)
      · exact absurd hxy.symm (hb _)
    · simp only [dite_eq_right hx, dite_eq_right hy] at hxy
      by_cases hxc : x.val = c <;> by_cases hyc : y.val = c
      · omega
      · simp only [ite_eq_left hxc, ite_eq_right hyc] at hxy
        exact absurd hxy hab
      · simp only [ite_eq_right hxc, ite_eq_left hyc] at hxy
        exact absurd hxy.symm hab
      · omega

@[simp]
theorem ctrlSwapWiresEmb_apply_lt {N c : ℕ} (ec : Fin c ↪ Fin N) (a b : Fin N)
    (ha : ∀ r : Fin c, ec r ≠ a) (hb : ∀ r : Fin c, ec r ≠ b) (hab : a ≠ b) (i : Fin c) :
    ctrlSwapWiresEmb ec a b ha hb hab ⟨i.val, by omega⟩ = ec i := by
  change (if hk : i.val < c then ec ⟨i.val, hk⟩ else if i.val = c then a else b) = ec i
  simp [i.isLt]

@[simp]
theorem ctrlSwapWiresEmb_apply_c {N c : ℕ} (ec : Fin c ↪ Fin N) (a b : Fin N)
    (ha : ∀ r : Fin c, ec r ≠ a) (hb : ∀ r : Fin c, ec r ≠ b) (hab : a ≠ b) :
    ctrlSwapWiresEmb ec a b ha hb hab ⟨c, by omega⟩ = a := by
  change (if hk : c < c then ec ⟨c, hk⟩ else if c = c then a else b) = a
  simp

@[simp]
theorem ctrlSwapWiresEmb_apply_c_succ {N c : ℕ} (ec : Fin c ↪ Fin N) (a b : Fin N)
    (ha : ∀ r : Fin c, ec r ≠ a) (hb : ∀ r : Fin c, ec r ≠ b) (hab : a ≠ b) :
    ctrlSwapWiresEmb ec a b ha hb hab ⟨c + 1, by omega⟩ = b := by
  change (if hk : c + 1 < c then ec ⟨c + 1, hk⟩ else if c + 1 = c then a else b) = b
  simp

/-- Embedding `Fin (c + 1) ↪ Fin N` assembling `c` control wires and 1 target wire. -/
def ctrlTargetWiresEmb {N c : ℕ} (ec : Fin c ↪ Fin N) (t : Fin N)
    (ht : ∀ r : Fin c, ec r ≠ t) : Fin (c + 1) ↪ Fin N where
  toFun k := if hk : k.val < c then ec ⟨k.val, hk⟩ else t
  inj' x y hxy := by
    apply Fin.ext
    by_cases hx : x.val < c <;> by_cases hy : y.val < c
    · simp only [dite_eq_left hx, dite_eq_left hy] at hxy
      exact congrArg (Fin.val (n := c)) (ec.injective hxy)
    · simp only [dite_eq_left hx, dite_eq_right hy] at hxy
      exact absurd hxy (ht _)
    · simp only [dite_eq_right hx, dite_eq_left hy] at hxy
      exact absurd hxy.symm (ht _)
    · omega

@[simp]
theorem ctrlTargetWiresEmb_apply_castSucc {N c : ℕ} (ec : Fin c ↪ Fin N) (t : Fin N)
    (ht : ∀ r : Fin c, ec r ≠ t) (i : Fin c) :
    ctrlTargetWiresEmb ec t ht i.castSucc = ec i := by
  change (if hk : i.castSucc.val < c then ec ⟨i.castSucc.val, hk⟩ else t) = ec i
  simp [i.isLt]

@[simp]
theorem ctrlTargetWiresEmb_apply_last {N c : ℕ} (ec : Fin c ↪ Fin N) (t : Fin N)
    (ht : ∀ r : Fin c, ec r ≠ t) :
    ctrlTargetWiresEmb ec t ht (Fin.last c) = t := by
  change (if hk : (Fin.last c).val < c then ec ⟨(Fin.last c).val, hk⟩ else t) = t
  simp

/-- Bitstring obtained by swapping two `w`-qubit subregisters `e₁, e₂` in `x`. -/
noncomputable def swapSubregBits {N w : ℕ} (e₁ e₂ : Fin w ↪ Fin N) (x : Fin N → Bool) :
    Fin N → Bool :=
  fun q ↦
    if h₁ : ∃ r : Fin w, e₁ r = q then x (e₂ h₁.choose)
    else if h₂ : ∃ r : Fin w, e₂ r = q then x (e₁ h₂.choose)
    else x q

theorem swapSubregBits_apply_left {N w : ℕ} {e₁ e₂ : Fin w ↪ Fin N} (x : Fin N → Bool)
    (r : Fin w) : swapSubregBits e₁ e₂ x (e₁ r) = x (e₂ r) := by
  have h : ∃ r', e₁ r' = e₁ r := ⟨r, rfl⟩
  rw [swapSubregBits, dite_eq_left h, e₁.injective h.choose_spec]

theorem swapSubregBits_apply_right {N w : ℕ} {e₁ e₂ : Fin w ↪ Fin N}
    (hdisj : ∀ r₁ r₂ : Fin w, e₁ r₁ ≠ e₂ r₂) (x : Fin N → Bool) (r : Fin w) :
    swapSubregBits e₁ e₂ x (e₂ r) = x (e₁ r) := by
  have h₁ : ¬∃ r', e₁ r' = e₂ r := fun ⟨r', hr'⟩ ↦ hdisj r' r hr'
  have h₂ : ∃ r', e₂ r' = e₂ r := ⟨r, rfl⟩
  rw [swapSubregBits, dite_eq_right h₁, dite_eq_left h₂, e₂.injective h₂.choose_spec]

theorem swapSubregBits_apply_other {N w : ℕ} {e₁ e₂ : Fin w ↪ Fin N} (x : Fin N → Bool)
    {q : Fin N} (h₁ : ∀ r : Fin w, e₁ r ≠ q) (h₂ : ∀ r : Fin w, e₂ r ≠ q) :
    swapSubregBits e₁ e₂ x q = x q := by
  rw [swapSubregBits, dite_eq_right (by simpa using h₁), dite_eq_right (by simpa using h₂)]

/-- Sequential `w`-qubit multi-controlled subregister SWAP schedule
`C_{pattern}^{ec}(SWAP(e₁, e₂))`. Each of the `w` qubit pairs uses the 3-gate
`multiCtrlSwapSchedule c pattern` decomposition (`2 CX + C^{c+1}X`, `main.tex:479-481`). -/
def multiCtrlSubregSwapSchedule {N c w : ℕ} (ec : Fin c ↪ Fin N) (pattern : Fin c → Bool)
    (e₁ e₂ : Fin w ↪ Fin N)
    (hdisj₁ : ∀ r : Fin c, ∀ s : Fin w, ec r ≠ e₁ s)
    (hdisj₂ : ∀ r : Fin c, ∀ s : Fin w, ec r ≠ e₂ s)
    (hdisj₁₂ : ∀ s₁ s₂ : Fin w, e₁ s₁ ≠ e₂ s₂) : CircuitSchedule N :=
  CircuitSchedule.ofList
    ((List.finRange w).map fun s ↦
      (multiCtrlSwapSchedule c pattern).mapWires
        (ctrlSwapWiresEmb ec (e₁ s) (e₂ s) (fun r ↦ hdisj₁ r s) (fun r ↦ hdisj₂ r s)
          (hdisj₁₂ s s)))

/-- `multiCtrlSubregSwapSchedule` is a valid schedule. -/
theorem multiCtrlSubregSwapSchedule_isValid {N c w : ℕ} (ec : Fin c ↪ Fin N)
    (pattern : Fin c → Bool) (e₁ e₂ : Fin w ↪ Fin N)
    (hdisj₁ : ∀ r : Fin c, ∀ s : Fin w, ec r ≠ e₁ s)
    (hdisj₂ : ∀ r : Fin c, ∀ s : Fin w, ec r ≠ e₂ s)
    (hdisj₁₂ : ∀ s₁ s₂ : Fin w, e₁ s₁ ≠ e₂ s₂) :
    (multiCtrlSubregSwapSchedule ec pattern e₁ e₂ hdisj₁ hdisj₂ hdisj₁₂).IsValid := by
  refine CircuitSchedule.isValid_ofList fun s hs ↦ ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
  exact CircuitSchedule.isValid_mapWires _ (multiCtrlSwapSchedule_isValid c pattern)

/-- Gate count of `multiCtrlSubregSwapSchedule`: `w * (2 * gc.cx + gc.mcx (c + 1))`. -/
@[simp]
theorem multiCtrlSubregSwapSchedule_gateCount (gc : GateCosts) {N c w : ℕ}
    (ec : Fin c ↪ Fin N) (pattern : Fin c → Bool) (e₁ e₂ : Fin w ↪ Fin N)
    (hdisj₁ : ∀ r : Fin c, ∀ s : Fin w, ec r ≠ e₁ s)
    (hdisj₂ : ∀ r : Fin c, ∀ s : Fin w, ec r ≠ e₂ s)
    (hdisj₁₂ : ∀ s₁ s₂ : Fin w, e₁ s₁ ≠ e₂ s₂) :
    (multiCtrlSubregSwapSchedule ec pattern e₁ e₂ hdisj₁ hdisj₂ hdisj₁₂).gateCount gc =
      w * (2 * gc.cx + gc.mcx (c + 1)) := by
  rw [multiCtrlSubregSwapSchedule, CircuitSchedule.gateCount_ofList, List.map_map]
  simp only [Function.comp_def, CircuitSchedule.gateCount_mapWires,
    multiCtrlSwapSchedule_gateCount, List.map_const', List.length_finRange, List.sum_replicate,
    smul_eq_mul]

/-- Cycle count of `multiCtrlSubregSwapSchedule`: `w * (2 * gc.cx + gc.mcx (c + 1))`. -/
@[simp]
theorem multiCtrlSubregSwapSchedule_cycleCount (gc : GateCosts) {N c w : ℕ}
    (ec : Fin c ↪ Fin N) (pattern : Fin c → Bool) (e₁ e₂ : Fin w ↪ Fin N)
    (hdisj₁ : ∀ r : Fin c, ∀ s : Fin w, ec r ≠ e₁ s)
    (hdisj₂ : ∀ r : Fin c, ∀ s : Fin w, ec r ≠ e₂ s)
    (hdisj₁₂ : ∀ s₁ s₂ : Fin w, e₁ s₁ ≠ e₂ s₂) :
    (multiCtrlSubregSwapSchedule ec pattern e₁ e₂ hdisj₁ hdisj₂ hdisj₁₂).cycleCount gc =
      w * (2 * gc.cx + gc.mcx (c + 1)) := by
  rw [multiCtrlSubregSwapSchedule, CircuitSchedule.cycleCount_ofList, List.map_map]
  simp only [Function.comp_def, CircuitSchedule.cycleCount_mapWires,
    multiCtrlSwapSchedule_cycleCount, List.map_const', List.length_finRange, List.sum_replicate,
    smul_eq_mul]

/-- Exact action of `multiCtrlSubregSwapSchedule` on computational basis states `|x⟩`. -/
theorem eval_multiCtrlSubregSwapSchedule_ket {N c w : ℕ} (ec : Fin c ↪ Fin N)
    (pattern : Fin c → Bool) (e₁ e₂ : Fin w ↪ Fin N)
    (hdisj₁ : ∀ r : Fin c, ∀ s : Fin w, ec r ≠ e₁ s)
    (hdisj₂ : ∀ r : Fin c, ∀ s : Fin w, ec r ≠ e₂ s)
    (hdisj₁₂ : ∀ s₁ s₂ : Fin w, e₁ s₁ ≠ e₂ s₂) (x : Fin N → Bool) :
    (multiCtrlSubregSwapSchedule ec pattern e₁ e₂ hdisj₁ hdisj₂ hdisj₁₂).toCircuit.eval (ket x) =
      ket (if x ∘ ec = pattern then swapSubregBits e₁ e₂ x else x) := by
  rw [multiCtrlSubregSwapSchedule, CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  have hprefix : ∀ (l : List (Fin w)) (hnodup : l.Nodup) (y : Fin N → Bool),
      Circuit.eval (l.flatMap fun s ↦
        ((multiCtrlSwapSchedule c pattern).mapWires
          (ctrlSwapWiresEmb ec (e₁ s) (e₂ s) (fun r ↦ hdisj₁ r s) (fun r ↦ hdisj₂ r s)
            (hdisj₁₂ s s))).toCircuit) (ket y) =
      ket (if y ∘ ec = pattern then
        fun q ↦
          if h₁ : ∃ s ∈ l, e₁ s = q then y (e₂ h₁.choose)
          else if h₂ : ∃ s ∈ l, e₂ s = q then y (e₁ h₂.choose)
          else y q
      else y) := by
    intro l
    induction l with
    | nil =>
      intro _ y
      simp
    | cons s rest ih =>
      intro hnodup y
      obtain ⟨hs_not, hrest_nd⟩ := List.nodup_cons.mp hnodup
      rw [List.flatMap_cons, Circuit.eval_append, eval_multiCtrlSwapSchedule_mapWires_ket]
      have hcond :
          (∀ i : Fin c,
            y (ctrlSwapWiresEmb ec (e₁ s) (e₂ s) (fun r ↦ hdisj₁ r s) (fun r ↦ hdisj₂ r s)
              (hdisj₁₂ s s) ⟨i.val, by omega⟩) = pattern i) ↔ y ∘ ec = pattern := by
        constructor
        · intro hall
          funext i
          simpa only [ctrlSwapWiresEmb_apply_lt, Function.comp_apply] using hall i
        · intro heq i
          simpa only [ctrlSwapWiresEmb_apply_lt, Function.comp_apply] using congrFun heq i
      rw [if_congr hcond rfl rfl, ctrlSwapWiresEmb_apply_c, ctrlSwapWiresEmb_apply_c_succ]
      by_cases hpat : y ∘ ec = pattern
      · rw [ite_eq_left hpat, ite_eq_left hpat, ih hrest_nd]
        have hpat' : (fun j ↦ if j = e₁ s then y (e₂ s) else if j = e₂ s then y (e₁ s) else y j) ∘
            ec = pattern := by
          funext r
          simp only [Function.comp_apply, ite_eq_right (hdisj₁ r s), ite_eq_right (hdisj₂ r s)]
          exact congrFun hpat r
        rw [ite_eq_left hpat']
        congr 1
        funext q
        by_cases hq1 : q = e₁ s
        · subst hq1
          have h1 : ¬∃ s' ∈ rest, e₁ s' = e₁ s := fun ⟨s', hs', heq⟩ ↦
            hs_not (e₁.injective heq ▸ hs')
          have h2 : ¬∃ s' ∈ rest, e₂ s' = e₁ s := fun ⟨s', _, heq⟩ ↦ hdisj₁₂ s s' heq.symm
          have h1c : ∃ s' ∈ s :: rest, e₁ s' = e₁ s := ⟨s, List.mem_cons_self, rfl⟩
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h1c]
          simp only [↓reduceIte]
          have := e₁.injective h1c.choose_spec.2
          rw [this]
        · by_cases hq2 : q = e₂ s
          · subst hq2
            have h1 : ¬∃ s' ∈ rest, e₁ s' = e₂ s := fun ⟨s', _, heq⟩ ↦ hdisj₁₂ s' s heq
            have h2 : ¬∃ s' ∈ rest, e₂ s' = e₂ s := fun ⟨s', hs', heq⟩ ↦
              hs_not (e₂.injective heq ▸ hs')
            have h1c : ¬∃ s' ∈ s :: rest, e₁ s' = e₂ s := fun ⟨s', _, heq⟩ ↦ hdisj₁₂ s' s heq
            have h2c : ∃ s' ∈ s :: rest, e₂ s' = e₂ s := ⟨s, List.mem_cons_self, rfl⟩
            rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1c, dite_eq_left h2c]
            simp only [ite_eq_right hq1, ↓reduceIte]
            have := e₂.injective h2c.choose_spec.2
            rw [this]
          · by_cases h1 : ∃ s' ∈ rest, e₁ s' = q
            · have h1c : ∃ s' ∈ s :: rest, e₁ s' = q :=
                ⟨h1.choose, List.mem_cons_of_mem _ h1.choose_spec.1, h1.choose_spec.2⟩
              have hch : h1c.choose = h1.choose :=
                e₁.injective (h1c.choose_spec.2.trans h1.choose_spec.2.symm)
              have hne1 : e₂ h1.choose ≠ e₁ s := fun h ↦ hdisj₁₂ s _ h.symm
              have hne2 : e₂ h1.choose ≠ e₂ s := fun h ↦
                hs_not (e₂.injective h ▸ h1.choose_spec.1)
              rw [dite_eq_left h1, dite_eq_left h1c, hch, ite_eq_right hne1, ite_eq_right hne2]
            · have h1c : ¬∃ s' ∈ s :: rest, e₁ s' = q := by
                rintro ⟨s', hs', heq⟩
                rcases List.mem_cons.mp hs' with rfl | hr
                · exact hq1 heq.symm
                · exact h1 ⟨s', hr, heq⟩
              rw [dite_eq_right h1, dite_eq_right h1c]
              by_cases h2 : ∃ s' ∈ rest, e₂ s' = q
              · have h2c : ∃ s' ∈ s :: rest, e₂ s' = q :=
                  ⟨h2.choose, List.mem_cons_of_mem _ h2.choose_spec.1, h2.choose_spec.2⟩
                have hch : h2c.choose = h2.choose :=
                  e₂.injective (h2c.choose_spec.2.trans h2.choose_spec.2.symm)
                have hne1 : e₁ h2.choose ≠ e₁ s := fun h ↦
                  hs_not (e₁.injective h ▸ h2.choose_spec.1)
                have hne2 : e₁ h2.choose ≠ e₂ s := fun h ↦ hdisj₁₂ _ s h
                rw [dite_eq_left h2, dite_eq_left h2c, hch, ite_eq_right hne1, ite_eq_right hne2]
              · have h2c : ¬∃ s' ∈ s :: rest, e₂ s' = q := by
                  rintro ⟨s', hs', heq⟩
                  rcases List.mem_cons.mp hs' with rfl | hr
                  · exact hq2 heq.symm
                  · exact h2 ⟨s', hr, heq⟩
                rw [dite_eq_right h2, dite_eq_right h2c, ite_eq_right hq1, ite_eq_right hq2]
      · rw [ite_eq_right hpat, ih hrest_nd, ite_eq_right hpat, ite_eq_right hpat]
  have hmain := hprefix (List.finRange w) (List.nodup_finRange w) x
  rw [hmain]
  congr 1
  by_cases hpat : x ∘ ec = pattern
  · rw [ite_eq_left hpat, ite_eq_left hpat]
    funext q
    simp only [swapSubregBits]
    have hiff1 : (∃ s ∈ List.finRange w, e₁ s = q) ↔ ∃ s : Fin w, e₁ s = q := by
      simp
    have hiff2 : (∃ s ∈ List.finRange w, e₂ s = q) ↔ ∃ s : Fin w, e₂ s = q := by
      simp
    by_cases h1 : ∃ s : Fin w, e₁ s = q
    · have h1' : ∃ s ∈ List.finRange w, e₁ s = q := hiff1.mpr h1
      rw [dite_eq_left h1', dite_eq_left h1]
      have := e₁.injective (h1'.choose_spec.2.trans h1.choose_spec.symm)
      rw [this]
    · have h1' : ¬∃ s ∈ List.finRange w, e₁ s = q := fun h ↦ h1 (hiff1.mp h)
      rw [dite_eq_right h1', dite_eq_right h1]
      by_cases h2 : ∃ s : Fin w, e₂ s = q
      · have h2' : ∃ s ∈ List.finRange w, e₂ s = q := hiff2.mpr h2
        rw [dite_eq_left h2', dite_eq_left h2]
        have := e₂.injective (h2'.choose_spec.2.trans h2.choose_spec.symm)
        rw [this]
      · have h2' : ¬∃ s ∈ List.finRange w, e₂ s = q := fun h ↦ h2 (hiff2.mp h)
        rw [dite_eq_right h2', dite_eq_right h2]
  · rw [ite_eq_right hpat, ite_eq_right hpat]

/-- Multi-controlled bit-flip cascade: for each `t ∈ targets`, applies `C^c_{pattern}(X)`
controlled on `ec = pattern` targeting qubit `t`. Used for uncomputing ancilla qubits in
`A, B, A_oh, B_oh`. -/
def multiCtrlBitFlipSchedule {N c : ℕ} (ec : Fin c ↪ Fin N) (pattern : Fin c → Bool)
    (targets : List (Fin N)) (hdisj : ∀ t ∈ targets, ∀ r : Fin c, ec r ≠ t) :
    CircuitSchedule N :=
  CircuitSchedule.ofList
    (targets.attach.map fun ⟨t, ht⟩ ↦
      CircuitSchedule.single (.mcx c pattern (ctrlTargetWiresEmb ec t (hdisj t ht))))

/-- `multiCtrlBitFlipSchedule` is valid. -/
theorem multiCtrlBitFlipSchedule_isValid {N c : ℕ} (ec : Fin c ↪ Fin N) (pattern : Fin c → Bool)
    (targets : List (Fin N)) (hdisj : ∀ t ∈ targets, ∀ r : Fin c, ec r ≠ t) :
    (multiCtrlBitFlipSchedule ec pattern targets hdisj).IsValid := by
  refine CircuitSchedule.isValid_ofList fun s hs ↦ ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
  exact CircuitSchedule.isValid_single _

/-- Gate count of `multiCtrlBitFlipSchedule`: `targets.length * gc.mcx c`. -/
@[simp]
theorem multiCtrlBitFlipSchedule_gateCount (gc : GateCosts) {N c : ℕ} (ec : Fin c ↪ Fin N)
    (pattern : Fin c → Bool) (targets : List (Fin N))
    (hdisj : ∀ t ∈ targets, ∀ r : Fin c, ec r ≠ t) :
    (multiCtrlBitFlipSchedule ec pattern targets hdisj).gateCount gc =
      targets.length * gc.mcx c := by
  rw [multiCtrlBitFlipSchedule, CircuitSchedule.gateCount_ofList, List.map_map]
  simp only [Function.comp_def, CircuitSchedule.gateCount_single, PrimitiveOp.cost_mcx,
    List.map_const', List.length_attach, List.sum_replicate, smul_eq_mul]

/-- Cycle count of `multiCtrlBitFlipSchedule`: `targets.length * gc.mcx c`. -/
@[simp]
theorem multiCtrlBitFlipSchedule_cycleCount (gc : GateCosts) {N c : ℕ} (ec : Fin c ↪ Fin N)
    (pattern : Fin c → Bool) (targets : List (Fin N))
    (hdisj : ∀ t ∈ targets, ∀ r : Fin c, ec r ≠ t) :
    (multiCtrlBitFlipSchedule ec pattern targets hdisj).cycleCount gc =
      targets.length * gc.mcx c := by
  rw [multiCtrlBitFlipSchedule, CircuitSchedule.cycleCount_ofList, List.map_map]
  simp only [Function.comp_def, CircuitSchedule.cycleCount_single, PrimitiveOp.cost_mcx,
    List.map_const', List.length_attach, List.sum_replicate, smul_eq_mul]

/-- Exact action of `multiCtrlBitFlipSchedule` on computational basis states `|x⟩` when
`targets` has no duplicate wires. -/
theorem eval_multiCtrlBitFlipSchedule_ket {N c : ℕ} (ec : Fin c ↪ Fin N) (pattern : Fin c → Bool)
    (targets : List (Fin N)) (hdisj : ∀ t ∈ targets, ∀ r : Fin c, ec r ≠ t)
    (hnodup : targets.Nodup) (x : Fin N → Bool) :
    (multiCtrlBitFlipSchedule ec pattern targets hdisj).toCircuit.eval (ket x) =
      ket (if x ∘ ec = pattern then
        fun q ↦ if q ∈ targets then !(x q) else x q
      else x) := by
  induction targets generalizing x with
  | nil =>
    simp [multiCtrlBitFlipSchedule, CircuitSchedule.toCircuit_ofList]
  | cons t rest ih =>
    obtain ⟨ht_not, hrest_nd⟩ := List.nodup_cons.mp hnodup
    have hdisj_t : ∀ r : Fin c, ec r ≠ t := hdisj t List.mem_cons_self
    have hdisj_rest : ∀ t' ∈ rest, ∀ r : Fin c, ec r ≠ t' :=
      fun t' ht' ↦ hdisj t' (List.mem_cons_of_mem _ ht')
    have hsplit :
        (multiCtrlBitFlipSchedule ec pattern (t :: rest) hdisj).toCircuit =
          [PrimitiveOp.toPlacedGate (.mcx c pattern (ctrlTargetWiresEmb ec t hdisj_t))] ++
            (multiCtrlBitFlipSchedule ec pattern rest hdisj_rest).toCircuit := by
      simp only [multiCtrlBitFlipSchedule, CircuitSchedule.toCircuit_ofList, List.attach_cons,
        List.map_cons, List.flatMap_cons, CircuitSchedule.toCircuit_single, List.flatMap_map]
    rw [hsplit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      PrimitiveOp.toPlacedGate_mcx, eval_placedMultiCtrlNot_ket]
    have hcond :
        (∀ i : Fin c, x (ctrlTargetWiresEmb ec t hdisj_t i.castSucc) = pattern i) ↔
          x ∘ ec = pattern := by
      constructor
      · intro hall
        funext i
        simpa only [ctrlTargetWiresEmb_apply_castSucc, Function.comp_apply] using hall i
      · intro heq i
        simpa only [ctrlTargetWiresEmb_apply_castSucc, Function.comp_apply] using congrFun heq i
    rw [if_congr hcond rfl rfl, ctrlTargetWiresEmb_apply_last]
    by_cases hpat : x ∘ ec = pattern
    · rw [ite_eq_left hpat, ite_eq_left hpat, ih hdisj_rest hrest_nd]
      have hpat' : Function.update x t (!(x t)) ∘ ec = pattern := by
        funext r
        simp only [Function.comp_apply, Function.update_of_ne (hdisj_t r)]
        exact congrFun hpat r
      rw [ite_eq_left hpat']
      congr 1
      funext q
      by_cases hqt : q = t
      · subst hqt
        simp [ht_not]
      · simp [hqt]
    · rw [ite_eq_right hpat, ih hdisj_rest hrest_nd, ite_eq_right hpat, ite_eq_right hpat]

/-! ### Composite tensor product states -/

/-- Equivalence splitting `Fin (N₁ + N₂) → Bool` into `(Fin N₁ → Bool) × (Fin N₂ → Bool)`. -/
def splitBitstringEquiv (N₁ N₂ : ℕ) :
    (Fin (N₁ + N₂) → Bool) ≃ (Fin N₁ → Bool) × (Fin N₂ → Bool) where
  toFun z := (fun i ↦ z (Fin.castAdd N₂ i), fun j ↦ z (Fin.natAdd N₁ j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Tensor product `|ψ⟩ ⊗ |φ⟩ ∈ Qubits (N₁ + N₂)` via bitstring concatenation. -/
noncomputable def tensorQubits {N₁ N₂ : ℕ} (ψ : Qubits N₁) (φ : Qubits N₂) :
    Qubits (N₁ + N₂) :=
  WithLp.toLp 2 fun z ↦
    (prodState ψ φ).ofLp (splitBitstringEquiv N₁ N₂ z)

@[simp]
theorem tensorQubits_apply {N₁ N₂ : ℕ} (ψ : Qubits N₁) (φ : Qubits N₂)
    (z : Fin (N₁ + N₂) → Bool) :
    (tensorQubits ψ φ).ofLp z =
      ψ.ofLp (fun i ↦ z (Fin.castAdd N₂ i)) * φ.ofLp (fun j ↦ z (Fin.natAdd N₁ j)) := by
  simp [tensorQubits, splitBitstringEquiv]

private theorem ket_ofLp_eq {ι : Type*} [DecidableEq ι] (x y : ι) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket]

/-- Tensor product of computational basis kets is the ket of their concatenated bitstring. -/
theorem tensorQubits_ket {N₁ N₂ : ℕ} (x : Fin N₁ → Bool) (y : Fin N₂ → Bool) :
    tensorQubits (ket x) (ket y) = ket (Fin.append x y) := by
  ext z
  simp only [tensorQubits, prodState_ket, WithLp.ofLp_toLp, ket_ofLp_eq]
  have hiff : splitBitstringEquiv N₁ N₂ z = (x, y) ↔ z = Fin.append x y :=
    ((splitBitstringEquiv N₁ N₂).eq_symm_apply).symm
  rw [if_congr hiff rfl rfl]

theorem tensorQubits_add_left {N₁ N₂ : ℕ} (ψ₁ ψ₂ : Qubits N₁) (φ : Qubits N₂) :
    tensorQubits (ψ₁ + ψ₂) φ = tensorQubits ψ₁ φ + tensorQubits ψ₂ φ := by
  ext z; simp [add_mul]

theorem tensorQubits_add_right {N₁ N₂ : ℕ} (ψ : Qubits N₁) (φ₁ φ₂ : Qubits N₂) :
    tensorQubits ψ (φ₁ + φ₂) = tensorQubits ψ φ₁ + tensorQubits ψ φ₂ := by
  ext z; simp [mul_add]

theorem tensorQubits_smul_left {N₁ N₂ : ℕ} (c : ℂ) (ψ : Qubits N₁) (φ : Qubits N₂) :
    tensorQubits (c • ψ) φ = c • tensorQubits ψ φ := by
  ext z; simp [mul_assoc]

theorem tensorQubits_smul_right {N₁ N₂ : ℕ} (c : ℂ) (ψ : Qubits N₁) (φ : Qubits N₂) :
    tensorQubits ψ (c • φ) = c • tensorQubits ψ φ := by
  ext z; simp [mul_left_comm]

theorem tensorQubits_sum_left {N₁ N₂ : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Qubits N₁) (φ : Qubits N₂) :
    tensorQubits (∑ i ∈ s, f i) φ = ∑ i ∈ s, tensorQubits (f i) φ := by
  ext z
  simp [Finset.sum_mul]

theorem tensorQubits_sum_right {N₁ N₂ : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : Qubits N₁) (g : ι → Qubits N₂) :
    tensorQubits ψ (∑ i ∈ s, g i) = ∑ i ∈ s, tensorQubits ψ (g i) := by
  ext z
  simp [Finset.mul_sum]

/-- Inner product of tensor states factors as `⟪ψ₁ ⊗ φ₁, ψ₂ ⊗ φ₂⟫ = ⟪ψ₁, ψ₂⟫ ⟪φ₁, φ₂⟫`. -/
theorem inner_tensorQubits {N₁ N₂ : ℕ} (ψ₁ ψ₂ : Qubits N₁) (φ₁ φ₂ : Qubits N₂) :
    inner ℂ (tensorQubits ψ₁ φ₁) (tensorQubits ψ₂ φ₂) =
      inner ℂ ψ₁ ψ₂ * inner ℂ φ₁ φ₂ := by
  rw [← inner_prodState]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, tensorQubits]
  exact Fintype.sum_equiv (splitBitstringEquiv N₁ N₂) _ _ fun _ ↦ rfl

/-- Tensoring on the right with the unique `0`-qubit basis ket `|∅⟩` is the identity. -/
theorem tensorQubits_ket_zero_right {N : ℕ} (ψ : Qubits N) :
    tensorQubits ψ (ket (fun i : Fin 0 ↦ Fin.elim0 i)) = ψ := by
  ext z
  rw [tensorQubits_apply]
  have h0 : (fun j : Fin 0 ↦ z (Fin.natAdd N j)) = (fun i : Fin 0 ↦ Fin.elim0 i) :=
    funext fun j ↦ Fin.elim0 j
  have hcast : (fun i : Fin N ↦ z (Fin.castAdd 0 i)) = z := by
    funext i; rfl
  rw [h0, hcast]
  simp [ket]

/-- Encoding `n` bitstrings of length `w` as a single bitstring on `n * w` qubits. -/
def blocksToBits {n w : ℕ} (f : Fin n → Fin w → Bool) : Fin (n * w) → Bool :=
  fun idx ↦ f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

@[simp]
theorem blocksToBits_apply {n w : ℕ} (f : Fin n → Fin w → Bool) (k : Fin n) (r : Fin w) :
    blocksToBits f (finProdFinEquiv (k, r)) = f k r := by
  simp [blocksToBits]

theorem blocksToBits_blockSubregEmb {n w : ℕ} (f : Fin n → Fin w → Bool) (k : Fin n) (r : Fin w) :
    blocksToBits f (blockSubregEmb (n * w) 0 n w (by omega) k r) = f k r := by
  have heq : blockSubregEmb (n * w) 0 n w (by omega) k r = finProdFinEquiv (k, r) := by
    apply Fin.ext
    simp [finProdFinEquiv]
    ring
  rw [heq, blocksToBits_apply]

/-- Multi-subregister tensor product `⨂_{k=0}^{n-1} |ψ_k⟩ ∈ Qubits (n * m)` (`main.tex:219`). -/
noncomputable def prodBlocksState {n m : ℕ} (ψ : Fin n → Qubits m) : Qubits (n * m) :=
  WithLp.toLp 2 fun x ↦ ∏ k : Fin n, (ψ k).ofLp (fun r ↦ x (finProdFinEquiv (k, r)))

/-- `prodBlocksState` on computational basis kets equals `ket (blocksToBits b)`. -/
theorem prodBlocksState_ket {n m : ℕ} (b : Fin n → Fin m → Bool) :
    prodBlocksState (fun k ↦ ket (b k)) = ket (blocksToBits b) := by
  ext x
  simp only [prodBlocksState, WithLp.ofLp_toLp, ket_ofLp_eq]
  by_cases hx : x = blocksToBits b
  · subst hx
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have hk : (fun r ↦ blocksToBits b (finProdFinEquiv (k, r))) = b k := by
      funext r; exact blocksToBits_apply b k r
    rw [ite_eq_left hk]
  · rw [ite_eq_right hx]
    have hne : ∃ k : Fin n, (fun r ↦ x (finProdFinEquiv (k, r))) ≠ b k := by
      by_contra hall
      push Not at hall
      apply hx
      funext idx
      have := congrFun (hall (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
      rw [blocksToBits, ← this]
      exact (congrArg x (finProdFinEquiv.apply_symm_apply idx)).symm
    obtain ⟨k, hk⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

/-- Expansion of `prodBlocksState ψ` in the computational basis `blocksToBits b`. -/
theorem prodBlocksState_eq_sum {n m : ℕ} (ψ : Fin n → Qubits m) :
    prodBlocksState ψ =
      ∑ b : Fin n → Fin m → Bool, (∏ k : Fin n, (ψ k).ofLp (b k)) • ket (blocksToBits b) := by
  ext x
  simp only [prodBlocksState, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_ofLp_eq]
  have huniq : ∀ b : Fin n → Fin m → Bool,
      x = blocksToBits b ↔ b = fun k r ↦ x (finProdFinEquiv (k, r)) := by
    intro b
    constructor
    · rintro rfl; funext k r; exact (blocksToBits_apply b k r).symm
    · rintro rfl
      funext idx
      rw [blocksToBits]
      exact (congrArg x (finProdFinEquiv.apply_symm_apply idx)).symm
  simp_rw [huniq]
  rw [Finset.sum_eq_single (fun k r ↦ x (finProdFinEquiv (k, r)))]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Permuting the factors of `prodBlocksState ψ` by `σ⁻¹` permutes the basis blocks by `σ⁻¹`. -/
theorem prodBlocksState_comp_perm {n m : ℕ} (ψ : Fin n → Qubits m) (σ : Equiv.Perm (Fin n)) :
    prodBlocksState (fun k ↦ ψ (σ⁻¹ k)) =
      ∑ b : Fin n → Fin m → Bool,
        (∏ k : Fin n, (ψ k).ofLp (b k)) • ket (blocksToBits (fun k ↦ b (σ⁻¹ k))) := by
  rw [prodBlocksState_eq_sum]
  let e : (Fin n → Fin m → Bool) ≃ (Fin n → Fin m → Bool) :=
    { toFun := fun b k ↦ b (σ k)
      invFun := fun b k ↦ b (σ⁻¹ k)
      left_inv := fun b ↦ by funext k; simp
      right_inv := fun b ↦ by funext k; simp }
  refine Fintype.sum_equiv e _ _ fun b ↦ ?_
  congr 1
  · have h := Equiv.prod_comp σ (fun k ↦ (ψ (σ⁻¹ k)).ofLp (b k))
    simpa [e] using h.symm
  · congr 1
    funext idx
    simp [blocksToBits, e]

/-- Permutation register bitstring `⨂_{k=0}^{n-1} |σ⁻¹(k)⟩_{p:k}` (Eq. (1), `main.tex:195`). -/
def permStateBits (n : ℕ) (σ : Equiv.Perm (Fin n)) : Fin (n * permWidth n) → Bool :=
  blocksToBits (fun k ↦ natToBits (permWidth n) (σ⁻¹ k).val)

/-- Equation lemma rewriting `permStateBits` as `blocksToBits`. -/
theorem permStateBits_eq_blocksToBits (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permStateBits n σ = blocksToBits (fun k ↦ natToBits (permWidth n) (σ⁻¹ k).val) := by
  rfl

/-- Evaluation of `permStateBits` at `(k, b)`. -/
@[simp]
theorem permStateBits_apply (n : ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin n) (b : Fin (permWidth n)) :
    permStateBits n σ (finProdFinEquiv (k, b)) = natToBits (permWidth n) (σ⁻¹ k).val b := by
  simp [permStateBits]

/-- Permutation state `|σ⟩_p = ⨂_{k=0}^{n-1} |σ⁻¹(k)⟩_{p:k}` (Eq. (1), `main.tex:195-197`). -/
noncomputable def permKet (n : ℕ) (σ : Equiv.Perm (Fin n)) : Qubits (n * permWidth n) :=
  ket (permStateBits n σ)

/-- Tensor-product expansion `|σ⟩_p = ⨂_{k=0}^{n-1} |σ⁻¹(k)⟩_{p:k}` (Eq. (1),
`main.tex:195-197`). -/
theorem permKet_eq_prodBlocksState (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permKet n σ = prodBlocksState (fun k ↦ ket (natToBits (permWidth n) (σ⁻¹ k).val)) :=
  (prodBlocksState_ket _).symm

/-- Inner product of computational basis kets `⟪|x⟩, |y⟩⟫ = δ_{x, y}`. -/
private theorem inner_ket_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    inner ℂ (ket x) (ket y) = if x = y then 1 else 0 := by
  rw [ket, EuclideanSpace.inner_single_left, ket_ofLp_eq]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

/-! ### Orthonormal entangling ancilla states `|φ_σ⟩_a` (Corollaries 2–4 & one-hot) -/

/-- Partial ancilla bitstring encoding the monotone factorization coordinates `j_1, …, j_{t-1}`
of a permutation `σ ∈ S_t` (`1 ≤ t ≤ n`) in subregisters `H_{a : 1}, …, H_{a : t - 1}` and `0`
in subregisters `H_{a : t}, …, H_{a : n - 1}`. -/
noncomputable def entanglingAncillaPrefixBits (n : ℕ) :
    ∀ {t : ℕ}, t ≤ n → Equiv.Perm (Fin t) → (Fin (entanglingAncillaQubits n) → Bool)
  | 0, _, _ => fun _ ↦ false
  | 1, _, _ => fun _ ↦ false
  | i + 2, htn, σ =>
    let pair := (recursivePermEquiv (i + 1)).symm σ
    let prev := entanglingAncillaPrefixBits n (Nat.le_of_succ_le htn) pair.2
    fun q ↦
      if h : entanglingAncillaOffset (i + 1) ≤ q.val ∧
          q.val < entanglingAncillaOffset (i + 1) + numBits (i + 1) then
        natToBits (numBits (i + 1)) pair.1.val ⟨q.val - entanglingAncillaOffset (i + 1), by omega⟩
      else
        prev q

theorem entanglingAncillaPrefixBits_ge_eq_false {n t : ℕ} (htn : t ≤ n)
    (σ : Equiv.Perm (Fin t)) {q : Fin (entanglingAncillaQubits n)}
    (hq : entanglingAncillaOffset t ≤ q.val) :
    entanglingAncillaPrefixBits n htn σ q = false := by
  induction t with
  | zero => simp [entanglingAncillaPrefixBits]
  | succ k ih =>
    cases k with
    | zero => simp [entanglingAncillaPrefixBits]
    | succ i =>
      simp only [entanglingAncillaPrefixBits]
      have hsucc : entanglingAncillaOffset (i + 1 + 1) =
          entanglingAncillaOffset (i + 1) + numBits (i + 1) :=
        entanglingAncillaOffset_succ (i := i + 1) (by omega)
      have hnot : ¬(entanglingAncillaOffset (i + 1) ≤ q.val ∧
          q.val < entanglingAncillaOffset (i + 1) + numBits (i + 1)) := by omega
      rw [dite_eq_right hnot]
      exact ih (Nat.le_of_succ_le htn) _ (by omega)

/-- Stepping `entanglingAncillaPrefixBits` from `i` (`1 ≤ i < n`) to `i + 1` glues `|j⟩` onto
subregister `H_{a : i}`. -/
theorem entanglingAncillaPrefixBits_recursive {n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (j : Fin (i + 1)) (σ : Equiv.Perm (Fin i)) :
    entanglingAncillaPrefixBits n hin (recursivePermEquiv i (j, σ)) =
      glue (subregEmb (entanglingAncillaQubits n) (entanglingAncillaOffset i) (numBits i)
          (entanglingAncillaOffset_add_numBits_le_total hi hin))
        (natToBits (numBits i) j.val)
        (entanglingAncillaPrefixBits n (le_of_lt hin) σ) := by
  cases i with
  | zero => omega
  | succ m =>
    funext q
    simp only [entanglingAncillaPrefixBits, Equiv.symm_apply_apply]
    by_cases h : entanglingAncillaOffset (m + 1) ≤ q.val ∧
        q.val < entanglingAncillaOffset (m + 1) + numBits (m + 1)
    · rw [dite_eq_left h]
      let r : Fin (numBits (m + 1)) := ⟨q.val - entanglingAncillaOffset (m + 1), by omega⟩
      have hq : q = subregEmb (entanglingAncillaQubits n) (entanglingAncillaOffset (m + 1))
          (numBits (m + 1)) (entanglingAncillaOffset_add_numBits_le_total hi hin) r := by
        apply Fin.ext; simp [r]; omega
      conv_rhs => rw [hq]
      rw [glue_apply_emb]
    · rw [dite_eq_right h]
      rw [glue_of_not]
      intro r hr
      have := congrArg Fin.val hr
      simp only [subregEmb_apply] at this
      have := r.isLt
      omega

/-- `entanglingAncillaPrefixBits n htn` is injective on `Equiv.Perm (Fin t)`. -/
theorem entanglingAncillaPrefixBits_injective {n t : ℕ} (htn : t ≤ n) :
    Function.Injective (entanglingAncillaPrefixBits n htn) := by
  induction t with
  | zero =>
    intro σ₁ σ₂ _; ext x; exact Fin.elim0 x
  | succ k ih =>
    cases k with
    | zero =>
      intro σ₁ σ₂ _; apply Equiv.ext; intro x; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    | succ i =>
      intro σ₁ σ₂ heq
      set p₁ := (recursivePermEquiv (i + 1)).symm σ₁ with hp₁
      set p₂ := (recursivePermEquiv (i + 1)).symm σ₂ with hp₂
      have hσ₁ : σ₁ = recursivePermEquiv (i + 1) p₁ := (Equiv.apply_symm_apply _ _).symm
      have hσ₂ : σ₂ = recursivePermEquiv (i + 1) p₂ := (Equiv.apply_symm_apply _ _).symm
      rw [hσ₁, hσ₂] at heq ⊢
      rw [entanglingAncillaPrefixBits_recursive (by omega) htn p₁.1 p₁.2,
        entanglingAncillaPrefixBits_recursive (by omega) htn p₂.1 p₂.2] at heq
      let e := subregEmb (entanglingAncillaQubits n) (entanglingAncillaOffset (i + 1))
        (numBits (i + 1)) (entanglingAncillaOffset_add_numBits_le_total (by omega) htn)
      have hj_bits : natToBits (numBits (i + 1)) p₁.1.val =
          natToBits (numBits (i + 1)) p₂.1.val := by
        have := congrArg (· ∘ e) heq
        simpa [e] using this
      have hj : p₁.1 = p₂.1 := Fin.ext (natToBits_inj
        (lt_two_pow_numBits_of_le (Nat.le_of_lt_succ p₁.1.isLt))
        (lt_two_pow_numBits_of_le (Nat.le_of_lt_succ p₂.1.isLt)) hj_bits)
      have hprev : entanglingAncillaPrefixBits n (Nat.le_of_succ_le htn) p₁.2 =
          entanglingAncillaPrefixBits n (Nat.le_of_succ_le htn) p₂.2 := by
        funext q
        by_cases hq : entanglingAncillaOffset (i + 1) ≤ q.val
        · rw [entanglingAncillaPrefixBits_ge_eq_false _ _ hq,
            entanglingAncillaPrefixBits_ge_eq_false _ _ hq]
        · have hnot : ∀ r : Fin (numBits (i + 1)), e r ≠ q := by
            intro r hr
            have := congrArg Fin.val hr
            simp only [e, subregEmb_apply] at this
            omega
          have := congrFun heq q
          rwa [glue_of_not e _ _ hnot, glue_of_not e _ _ hnot] at this
      have hσ_prev : p₁.2 = p₂.2 := ih (Nat.le_of_succ_le htn) hprev
      have hp : p₁ = p₂ := Prod.ext hj hσ_prev
      rw [hp]

/-- Full entangling ancilla bitstring encoding `|φ_σ⟩_a` for `σ ∈ S_n`. -/
noncomputable def entanglingAncillaBits (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Fin (entanglingAncillaQubits n) → Bool :=
  entanglingAncillaPrefixBits n (le_refl n) σ

/-- At `t = 1`, `entanglingAncillaPrefixBits` is all-zero. -/
theorem entanglingAncillaPrefixBits_one {n : ℕ} (h1 : 1 ≤ n) (σ : Equiv.Perm (Fin 1)) :
    entanglingAncillaPrefixBits n h1 σ = fun _ ↦ false := by
  rfl

/-- Equation lemma rewriting `entanglingAncillaBits` as `entanglingAncillaPrefixBits`. -/
theorem entanglingAncillaBits_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    entanglingAncillaBits n σ = entanglingAncillaPrefixBits n (le_refl n) σ := by
  rfl

/-- Subregister `H_{a : i}` of `entanglingAncillaPrefixBits n htn σ` holds the `i`-th monotone
factorization coordinate `|j_i⟩` of `σ`. -/
theorem entanglingAncillaPrefixBits_subreg {n t i : ℕ} (htn : t ≤ n) (hi : 1 ≤ i) (hit : i < t)
    (σ : Equiv.Perm (Fin t)) :
    entanglingAncillaPrefixBits n htn σ ∘
      subregEmb (entanglingAncillaQubits n) (entanglingAncillaOffset i) (numBits i)
        (entanglingAncillaOffset_add_numBits_le_total hi (lt_of_lt_of_le hit htn)) =
      natToBits (numBits i) (monotoneFactorEquiv t σ ⟨i, hit⟩).val := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      set p := (recursivePermEquiv (m + 1)).symm σ
      have hσ : σ = recursivePermEquiv (m + 1) p := (Equiv.apply_symm_apply _ _).symm
      rw [hσ, entanglingAncillaPrefixBits_recursive (by omega) htn p.1 p.2]
      by_cases him : i = m + 1
      · subst him
        funext r
        simp only [Function.comp_apply, glue_apply_emb]
        have hmf := monotoneFactorEquiv_recursive_last p.1 p.2
        rw [recursivePermEquiv_eq_map]
        exact congrFun (congrArg (fun x : Fin (m + 2) ↦ natToBits (numBits (m + 1)) x.val)
          hmf.symm) r
      · have hilt : i < m + 1 := by omega
        funext r
        simp only [Function.comp_apply]
        rw [glue_of_not]
        · have hsub := congrFun (ih (Nat.le_of_succ_le htn) hilt p.2) r
          simp only [Function.comp_apply] at hsub
          rw [hsub]
          have hmf := monotoneFactorEquiv_recursive_castSucc p.1 p.2 ⟨i, hilt⟩
          rw [recursivePermEquiv_eq_map]
          exact congrFun (congrArg (fun x : Fin (i + 1) ↦ natToBits (numBits i) x.val) hmf.symm) r
        · intro s hs
          have hsep := entanglingAncillaOffset_add_numBits_le hi hilt
          exact subregEmb_ne_of_le
            (entanglingAncillaOffset_add_numBits_le_total hi (lt_of_lt_of_le hit htn))
            (entanglingAncillaOffset_add_numBits_le_total (by omega) htn) hsep r s hs.symm

/-- Subregister `H_{a : i}` of `entanglingAncillaBits n σ` holds `|j_i⟩`. -/
theorem entanglingAncillaBits_subreg {n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (σ : Equiv.Perm (Fin n)) :
    entanglingAncillaBits n σ ∘
      subregEmb (entanglingAncillaQubits n) (entanglingAncillaOffset i) (numBits i)
        (entanglingAncillaOffset_add_numBits_le_total hi hin) =
      natToBits (numBits i) (monotoneFactorEquiv n σ ⟨i, hin⟩).val :=
  entanglingAncillaPrefixBits_subreg (le_refl n) hi hin σ

/-- Orthonormal entangling ancilla state `|φ_σ⟩_a ∈ Qubits (entanglingAncillaQubits n)`
appearing in Corollaries 2, 3, and 4 (`main.tex:208, 229, 238`). -/
noncomputable def entanglingAncillaKet (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Qubits (entanglingAncillaQubits n) :=
  ket (entanglingAncillaBits n σ)

/-- Equation lemma rewriting `entanglingAncillaKet` as `ket (entanglingAncillaBits n σ)`. -/
theorem entanglingAncillaKet_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    entanglingAncillaKet n σ = ket (entanglingAncillaBits n σ) := by
  rfl

/-- The entangling ancilla states `{|φ_σ⟩_a : σ ∈ S_n}` are orthonormal. -/
theorem orthonormal_entanglingAncillaKet (n : ℕ) :
    Orthonormal ℂ (entanglingAncillaKet n) := by
  rw [orthonormal_iff_ite]
  intro σ₁ σ₂
  simp only [entanglingAncillaKet, inner_ket_eq]
  have hiff : entanglingAncillaBits n σ₁ = entanglingAncillaBits n σ₂ ↔ σ₁ = σ₂ :=
    (entanglingAncillaPrefixBits_injective (le_refl n)).eq_iff
  rw [if_congr hiff rfl rfl]

/-! ### One-hot entangling ancilla states `|φ^{oh}_σ⟩_a` -/

/-- One-hot encoding of `j : Fin (i + 1)` on `i` qubits: `|e_j⟩` for `j < i` and `|0…0⟩` for
`j = i`. -/
def oneHotIndexBits (i : ℕ) (j : Fin (i + 1)) : Fin i → Bool :=
  if h : j.val < i then oneHotBits ⟨j.val, h⟩ else fun _ ↦ false

/-- Bit `r` of `oneHotIndexBits i j` is `true` iff `j.val = r.val`. -/
theorem oneHotIndexBits_apply_iff {i : ℕ} (j : Fin (i + 1)) (r : Fin i) :
    oneHotIndexBits i j r = true ↔ j.val = r.val := by
  unfold oneHotIndexBits
  by_cases hj : j.val < i
  · rw [dite_eq_left hj]
    by_cases hr : r = ⟨j.val, hj⟩
    · subst hr
      simp [oneHotBits_self]
    · have hne : j.val ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
      simp [oneHotBits_ne hr, hne]
  · rw [dite_eq_right hj]
    have hlt := r.isLt
    constructor
    · intro h; exact absurd h Bool.false_ne_true
    · intro h; omega

/-- `oneHotIndexBits i` is injective on `Fin (i + 1)`. -/
theorem oneHotIndexBits_injective (i : ℕ) : Function.Injective (oneHotIndexBits i) := by
  intro j₁ j₂ heq
  apply Fin.ext
  by_cases h₁ : j₁.val < i <;> by_cases h₂ : j₂.val < i
  · simp only [oneHotIndexBits, dite_eq_left h₁, dite_eq_left h₂] at heq
    exact congrArg (Fin.val (n := i)) (oneHotBits_injective heq)
  · simp only [oneHotIndexBits, dite_eq_left h₁, dite_eq_right h₂] at heq
    exact absurd heq (oneHotBits_ne_zero _)
  · simp only [oneHotIndexBits, dite_eq_right h₁, dite_eq_left h₂] at heq
    exact absurd heq.symm (oneHotBits_ne_zero _)
  · omega

/-- Rewrite `oneHotPrep_correct` as a uniform sum over `Fin (i + 1)` via `oneHotIndexBits`. -/
theorem oneHotPrep_correct_fin {i : ℕ} (hi : 1 ≤ i) :
    (oneHotPrepSchedule i).toCircuit.eval (ket (fun _ ↦ false)) =
      (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (i + 1), ket (oneHotIndexBits i j) := by
  rw [oneHotPrep_correct hi, Fin.sum_univ_castSucc]
  congr 1
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [oneHotIndexBits, j.isLt]
  · simp [oneHotIndexBits]

/-- Partial one-hot ancilla bitstring encoding the monotone factorization of `σ ∈ S_t`. -/
noncomputable def oneHotAncillaPrefixBits (n : ℕ) :
    ∀ {t : ℕ}, t ≤ n → Equiv.Perm (Fin t) → (Fin (oneHotAncillaQubits n) → Bool)
  | 0, _, _ => fun _ ↦ false
  | 1, _, _ => fun _ ↦ false
  | i + 2, htn, σ =>
    let pair := (recursivePermEquiv (i + 1)).symm σ
    let prev := oneHotAncillaPrefixBits n (Nat.le_of_succ_le htn) pair.2
    fun q ↦
      if h : oneHotAncillaOffset (i + 1) ≤ q.val ∧
          q.val < oneHotAncillaOffset (i + 1) + (i + 1) then
        oneHotIndexBits (i + 1) pair.1 ⟨q.val - oneHotAncillaOffset (i + 1), by omega⟩
      else
        prev q

theorem oneHotAncillaPrefixBits_ge_eq_false {n t : ℕ} (htn : t ≤ n)
    (σ : Equiv.Perm (Fin t)) {q : Fin (oneHotAncillaQubits n)}
    (hq : oneHotAncillaOffset t ≤ q.val) :
    oneHotAncillaPrefixBits n htn σ q = false := by
  induction t with
  | zero => simp [oneHotAncillaPrefixBits]
  | succ k ih =>
    cases k with
    | zero => simp [oneHotAncillaPrefixBits]
    | succ i =>
      simp only [oneHotAncillaPrefixBits]
      have hsucc : oneHotAncillaOffset (i + 1 + 1) = oneHotAncillaOffset (i + 1) + (i + 1) :=
        oneHotAncillaOffset_succ (i := i + 1) (by omega)
      have hnot : ¬(oneHotAncillaOffset (i + 1) ≤ q.val ∧
          q.val < oneHotAncillaOffset (i + 1) + (i + 1)) := by omega
      rw [dite_eq_right hnot]
      exact ih (Nat.le_of_succ_le htn) _ (by omega)

theorem oneHotAncillaPrefixBits_recursive {n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (j : Fin (i + 1)) (σ : Equiv.Perm (Fin i)) :
    oneHotAncillaPrefixBits n hin (recursivePermEquiv i (j, σ)) =
      glue (subregEmb (oneHotAncillaQubits n) (oneHotAncillaOffset i) i
          (oneHotAncillaOffset_add_le_total hi hin))
        (oneHotIndexBits i j)
        (oneHotAncillaPrefixBits n (le_of_lt hin) σ) := by
  cases i with
  | zero => omega
  | succ m =>
    funext q
    simp only [oneHotAncillaPrefixBits, Equiv.symm_apply_apply]
    by_cases h : oneHotAncillaOffset (m + 1) ≤ q.val ∧
        q.val < oneHotAncillaOffset (m + 1) + (m + 1)
    · rw [dite_eq_left h]
      let r : Fin (m + 1) := ⟨q.val - oneHotAncillaOffset (m + 1), by omega⟩
      have hq : q = subregEmb (oneHotAncillaQubits n) (oneHotAncillaOffset (m + 1))
          (m + 1) (oneHotAncillaOffset_add_le_total hi hin) r := by
        apply Fin.ext; simp [r]; omega
      conv_rhs => rw [hq]
      rw [glue_apply_emb]
    · rw [dite_eq_right h]
      rw [glue_of_not]
      intro r hr
      have := congrArg Fin.val hr
      simp only [subregEmb_apply] at this
      have := r.isLt
      omega

theorem oneHotAncillaPrefixBits_injective {n t : ℕ} (htn : t ≤ n) :
    Function.Injective (oneHotAncillaPrefixBits n htn) := by
  induction t with
  | zero => intro σ₁ σ₂ _; ext x; exact Fin.elim0 x
  | succ k ih =>
    cases k with
    | zero =>
      intro σ₁ σ₂ _; apply Equiv.ext; intro x; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    | succ i =>
      intro σ₁ σ₂ heq
      set p₁ := (recursivePermEquiv (i + 1)).symm σ₁
      set p₂ := (recursivePermEquiv (i + 1)).symm σ₂
      have hσ₁ : σ₁ = recursivePermEquiv (i + 1) p₁ := (Equiv.apply_symm_apply _ _).symm
      have hσ₂ : σ₂ = recursivePermEquiv (i + 1) p₂ := (Equiv.apply_symm_apply _ _).symm
      rw [hσ₁, hσ₂] at heq ⊢
      rw [oneHotAncillaPrefixBits_recursive (by omega) htn p₁.1 p₁.2,
        oneHotAncillaPrefixBits_recursive (by omega) htn p₂.1 p₂.2] at heq
      let e := subregEmb (oneHotAncillaQubits n) (oneHotAncillaOffset (i + 1)) (i + 1)
        (oneHotAncillaOffset_add_le_total (by omega) htn)
      have hj_bits : oneHotIndexBits (i + 1) p₁.1 = oneHotIndexBits (i + 1) p₂.1 := by
        have := congrArg (· ∘ e) heq
        simpa [e] using this
      have hj : p₁.1 = p₂.1 := oneHotIndexBits_injective (i + 1) hj_bits
      have hprev : oneHotAncillaPrefixBits n (Nat.le_of_succ_le htn) p₁.2 =
          oneHotAncillaPrefixBits n (Nat.le_of_succ_le htn) p₂.2 := by
        funext q
        by_cases hq : oneHotAncillaOffset (i + 1) ≤ q.val
        · rw [oneHotAncillaPrefixBits_ge_eq_false _ _ hq,
            oneHotAncillaPrefixBits_ge_eq_false _ _ hq]
        · have hnot : ∀ r : Fin (i + 1), e r ≠ q := by
            intro r hr
            have := congrArg Fin.val hr
            simp only [e, subregEmb_apply] at this
            omega
          have := congrFun heq q
          rwa [glue_of_not e _ _ hnot, glue_of_not e _ _ hnot] at this
      have hσ_prev : p₁.2 = p₂.2 := ih (Nat.le_of_succ_le htn) hprev
      have hp : p₁ = p₂ := Prod.ext hj hσ_prev
      rw [hp]

/-- Full one-hot entangling ancilla bitstring encoding `|φ^{oh}_σ⟩_a`. -/
noncomputable def oneHotEntanglingAncillaBits (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Fin (oneHotAncillaQubits n) → Bool :=
  oneHotAncillaPrefixBits n (le_refl n) σ

/-- At `t = 1`, `oneHotAncillaPrefixBits` is all-zero. -/
theorem oneHotAncillaPrefixBits_one {n : ℕ} (h1 : 1 ≤ n) (σ : Equiv.Perm (Fin 1)) :
    oneHotAncillaPrefixBits n h1 σ = fun _ ↦ false := by
  rfl

/-- Equation lemma rewriting `oneHotEntanglingAncillaBits` as `oneHotAncillaPrefixBits`. -/
theorem oneHotEntanglingAncillaBits_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    oneHotEntanglingAncillaBits n σ = oneHotAncillaPrefixBits n (le_refl n) σ := by
  rfl

/-- Subregister `H_{a : i}` of `oneHotAncillaPrefixBits n htn σ` holds the one-hot encoding of
the `i`-th monotone factorization coordinate `j_i` of `σ`. -/
theorem oneHotAncillaPrefixBits_subreg {n t i : ℕ} (htn : t ≤ n) (hi : 1 ≤ i) (hit : i < t)
    (σ : Equiv.Perm (Fin t)) :
    oneHotAncillaPrefixBits n htn σ ∘
      subregEmb (oneHotAncillaQubits n) (oneHotAncillaOffset i) i
        (oneHotAncillaOffset_add_le_total hi (lt_of_lt_of_le hit htn)) =
      oneHotIndexBits i (monotoneFactorEquiv t σ ⟨i, hit⟩) := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      set p := (recursivePermEquiv (m + 1)).symm σ
      have hσ : σ = recursivePermEquiv (m + 1) p := (Equiv.apply_symm_apply _ _).symm
      rw [hσ, oneHotAncillaPrefixBits_recursive (by omega) htn p.1 p.2]
      by_cases him : i = m + 1
      · subst him
        funext r
        simp only [Function.comp_apply, glue_apply_emb]
        have hmf := monotoneFactorEquiv_recursive_last p.1 p.2
        rw [recursivePermEquiv_eq_map]
        exact congrFun (congrArg (oneHotIndexBits (m + 1)) hmf.symm) r
      · have hilt : i < m + 1 := by omega
        funext r
        simp only [Function.comp_apply]
        rw [glue_of_not]
        · have hsub := congrFun (ih (Nat.le_of_succ_le htn) hilt p.2) r
          simp only [Function.comp_apply] at hsub
          rw [hsub]
          have hmf := monotoneFactorEquiv_recursive_castSucc p.1 p.2 ⟨i, hilt⟩
          rw [recursivePermEquiv_eq_map]
          exact congrFun (congrArg (oneHotIndexBits i) hmf.symm) r
        · intro s hs
          have hsep := oneHotAncillaOffset_add_le hi hilt
          exact subregEmb_ne_of_le
            (oneHotAncillaOffset_add_le_total hi (lt_of_lt_of_le hit htn))
            (oneHotAncillaOffset_add_le_total (by omega) htn) hsep r s hs.symm

/-- Subregister `H_{a : i}` of `oneHotEntanglingAncillaBits n σ` holds `oneHotIndexBits i j_i`. -/
theorem oneHotEntanglingAncillaBits_subreg {n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (σ : Equiv.Perm (Fin n)) :
    oneHotEntanglingAncillaBits n σ ∘
      subregEmb (oneHotAncillaQubits n) (oneHotAncillaOffset i) i
        (oneHotAncillaOffset_add_le_total hi hin) =
      oneHotIndexBits i (monotoneFactorEquiv n σ ⟨i, hin⟩) :=
  oneHotAncillaPrefixBits_subreg (le_refl n) hi hin σ

/-- Orthonormal one-hot entangling ancilla state `|φ^{oh}_σ⟩_a` (`main.tex:691-700`). -/
noncomputable def oneHotEntanglingAncillaKet (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Qubits (oneHotAncillaQubits n) :=
  ket (oneHotEntanglingAncillaBits n σ)

/-- Equation lemma rewriting `oneHotEntanglingAncillaKet` as
`ket (oneHotEntanglingAncillaBits n σ)`. -/
theorem oneHotEntanglingAncillaKet_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    oneHotEntanglingAncillaKet n σ = ket (oneHotEntanglingAncillaBits n σ) := by
  rfl

/-- The one-hot entangling ancilla states `{|φ^{oh}_σ⟩_a : σ ∈ S_n}` are orthonormal. -/
theorem orthonormal_oneHotEntanglingAncillaKet (n : ℕ) :
    Orthonormal ℂ (oneHotEntanglingAncillaKet n) := by
  rw [orthonormal_iff_ite]
  intro σ₁ σ₂
  simp only [oneHotEntanglingAncillaKet, inner_ket_eq]
  have hiff : oneHotEntanglingAncillaBits n σ₁ = oneHotEntanglingAncillaBits n σ₂ ↔ σ₁ = σ₂ :=
    (oneHotAncillaPrefixBits_injective (le_refl n)).eq_iff
  rw [if_congr hiff rfl rfl]

end Papers.arxiv_2504_17965
