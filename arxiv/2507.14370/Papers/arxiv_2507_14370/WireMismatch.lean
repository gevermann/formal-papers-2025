module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Andrew Connelly, Mason
   Lovejoy-Johnson, "Affine Equivalence in the Clifford Hierarchy", arXiv:2507.14370,
   https://arxiv.org/abs/2507.14370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14370.CycleStructures
public import Papers.arxiv_2507_14370.DiagonalProperties
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wire-Mismatch Permutations and Circuit Families in $\mathcal{CH}$

This module formalizes Appendix A (`main.tex:675–753`) and Section 6.1 (`main.tex:527–671`) of
`arXiv:2507.14370`:
- Multi-controlled NOT gates (`MCNOTGate`), circuits (`MCNOTCircuit`), and wire mismatch
  (`wireMismatch`, Definition L682, excluding 0-controlled NOT gates per L678),
- `Lemma \ref{zeroWire}` (L688): all 0-wire-mismatch permutations lie in $\mathcal{CH}$,
- **Theorem (L715)**: all 1-wire-mismatch permutations lie in $\mathcal{CH}$,
- `Corollary \ref{Corr:Fam}` (L751): every permutation affine-equivalent to a
  $(\le 1)$-wire-mismatch circuit lies in $\mathcal{CH}$,
- **Definition (L530)** of circuit families obtained by iterated control addition, and all six
  explicit permutation families of Section 6.1 (Figs. L536, L554, L579, L603, L627, L651) with
  exact cycle types and proofs that every $c$-controlled member lies in $\mathcal{CH}$.
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.BitString

/-! ### Multi-Controlled NOT Gates, Circuits, and Wire Mismatch -/

/-- A multi-controlled NOT gate on `n` qubits with target wire `target` and optional 0/1-controls
(`some false` = open-circle anticontrol, `some true` = closed-circle control) disjoint from
`target` (main.tex:678). -/
@[ext] structure MCNOTGate (n : ℕ) where
  /-- Target wire flipped when all controls are satisfied. -/
  target : Fin n
  /-- Optional polarity on each control wire (`none` means not a control). -/
  ctrl : Fin n → Option Bool
  /-- The target wire is not simultaneously a control wire. -/
  target_not_ctrl : ctrl target = none

/-- Activation predicate of a multi-controlled NOT gate on basis state `x`. -/
def MCNOTGate.active {n : ℕ} (g : MCNOTGate n) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, ∀ b : Bool, g.ctrl i = some b → x i = b)

theorem MCNOTGate.active_eq_true_iff {n : ℕ} (g : MCNOTGate n) (x : Fin n → Bool) :
    g.active x = true ↔ ∀ i : Fin n, ∀ b : Bool, g.ctrl i = some b → x i = b := by
  simp [MCNOTGate.active]

theorem MCNOTGate.active_update_target {n : ℕ} (g : MCNOTGate n) (x : Fin n → Bool) (v : Bool) :
    g.active (Function.update x g.target v) = g.active x := by
  have hiff : (∀ i : Fin n, ∀ b : Bool, g.ctrl i = some b → Function.update x g.target v i = b) ↔
      (∀ i : Fin n, ∀ b : Bool, g.ctrl i = some b → x i = b) := by
    refine forall₂_congr fun i b => imp_congr_right fun h => ?_
    have hne : i ≠ g.target := fun heq => by rw [heq, g.target_not_ctrl] at h; cases h
    rw [Function.update_of_ne hne]
  simp only [MCNOTGate.active, decide_eq_decide]
  exact hiff

/-- Classical permutation on `Fin n → Bool` implemented by `g : MCNOTGate n`. -/
def MCNOTGate.toPerm {n : ℕ} (g : MCNOTGate n) : Equiv.Perm (Fin n → Bool) where
  toFun x := Function.update x g.target (if g.active x then !x g.target else x g.target)
  invFun x := Function.update x g.target (if g.active x then !x g.target else x g.target)
  left_inv x := by
    dsimp only
    rw [g.active_update_target]
    ext j; by_cases hj : j = g.target
    · subst hj; cases g.active x <;> simp
    · simp [hj]
  right_inv x := by
    dsimp only
    rw [g.active_update_target]
    ext j; by_cases hj : j = g.target
    · subst hj; cases g.active x <;> simp
    · simp [hj]

theorem MCNOTGate.toPerm_apply {n : ℕ} (g : MCNOTGate n) (x : Fin n → Bool) :
    g.toPerm x = Function.update x g.target (if g.active x then !x g.target else x g.target) := by
  rfl

theorem MCNOTGate.toPerm_inv {n : ℕ} (g : MCNOTGate n) : g.toPerm⁻¹ = g.toPerm := by
  rfl

/-- Unitary permutation matrix implemented by `g : MCNOTGate n`. -/
noncomputable def MCNOTGate.toUnitary {n : ℕ} (g : MCNOTGate n) : QubitUnitary n :=
  permUnitaryHom n g.toPerm

theorem MCNOTGate.toUnitary_eq {n : ℕ} (g : MCNOTGate n) :
    g.toUnitary = permUnitaryHom n g.toPerm := by
  rfl

/-- Toggle the control polarities of `g` by bitstring `a` (for commuting Pauli `X^a` past `g`). -/
def MCNOTGate.toggleControl {n : ℕ} (g : MCNOTGate n) (a : Fin n → Bool) : MCNOTGate n where
  target := g.target
  ctrl i := (g.ctrl i).map (fun b => (b ^^ a i))
  target_not_ctrl := by simp [g.target_not_ctrl]

theorem MCNOTGate.toggleControl_active {n : ℕ} (g : MCNOTGate n) (a x : Fin n → Bool) :
    (g.toggleControl a).active (x + a) = g.active x := by
  unfold MCNOTGate.active
  rw [decide_eq_decide]
  simp only [MCNOTGate.toggleControl]
  constructor
  · intro h i b hi
    have h1 := h i (b ^^ a i) (by simp [hi])
    simp only [Pi.add_apply, bool_add_eq_xor] at h1
    cases hxi : x i <;> cases hai : a i <;> cases b <;> simp [hxi, hai] at h1 ⊢
  · intro h i b hi
    simp only [Option.map_eq_some_iff] at hi
    rcases hi with ⟨b₀, hb₀, rfl⟩
    rw [Pi.add_apply, bool_add_eq_xor, h i b₀ hb₀]

theorem MCNOTGate.pauliX_mul_toUnitary {n : ℕ} (g : MCNOTGate n) (a : Fin n → Bool) :
    pauliXUnitary a * g.toUnitary = (g.toggleControl a).toUnitary * pauliXUnitary a := by
  simp only [MCNOTGate.toUnitary, pauliXUnitary_eq_permUnitaryHom, ← map_mul]
  congr 1
  apply Equiv.ext; intro x
  change g.toPerm x + a = (g.toggleControl a).toPerm (x + a)
  rw [MCNOTGate.toPerm_apply, MCNOTGate.toPerm_apply, MCNOTGate.toggleControl_active]
  change Function.update x g.target _ + a = Function.update (x + a) g.target _
  ext j; by_cases hj : j = g.target
  · subst hj
    simp only [Pi.add_apply, Function.update_self, bool_add_eq_xor, MCNOTGate.toggleControl]
    cases g.active x <;> cases x g.target <;> cases a g.target <;> rfl
  · simp [hj]

theorem MCNOTGate.toUnitary_of_no_ctrl {n : ℕ} (g : MCNOTGate n) (h : ∀ i, g.ctrl i = none) :
    g.toUnitary = singleX g.target := by
  rw [MCNOTGate.toUnitary, singleX_eq, pauliXUnitary_eq_permUnitaryHom]
  congr 1
  apply Equiv.ext; intro x
  rw [MCNOTGate.toPerm_apply]
  have hact : g.active x = true := by
    rw [MCNOTGate.active_eq_true_iff]
    intro i b hi; rw [h i] at hi; cases hi
  rw [hact]
  ext j; by_cases hj : j = g.target
  · subst hj; simp [Equiv.addRight, bool_add_eq_xor]
  · simp [Equiv.addRight, hj, bool_add_eq_xor]

/-- A finite circuit of multi-controlled NOT gates (evaluated left-to-right in matrix product order,
i.e., `[g₁, ..., g_m]` implements `g₁ * ... * g_m`). -/
abbrev MCNOTCircuit (n : ℕ) := List (MCNOTGate n)

/-- Classical permutation implemented by an `MCNOTCircuit n`. -/
def MCNOTCircuit.toPerm {n : ℕ} (c : MCNOTCircuit n) : Equiv.Perm (Fin n → Bool) :=
  (c.map MCNOTGate.toPerm).prod

/-- Unitary matrix implemented by an `MCNOTCircuit n`. -/
noncomputable def MCNOTCircuit.toUnitary {n : ℕ} (c : MCNOTCircuit n) : QubitUnitary n :=
  permUnitaryHom n c.toPerm

theorem MCNOTCircuit.toUnitary_nil (n : ℕ) : MCNOTCircuit.toUnitary ([] : MCNOTCircuit n) = 1 := by
  simp [MCNOTCircuit.toUnitary, MCNOTCircuit.toPerm]

theorem MCNOTCircuit.toUnitary_cons {n : ℕ} (g : MCNOTGate n) (c : MCNOTCircuit n) :
    MCNOTCircuit.toUnitary (g :: c) = g.toUnitary * MCNOTCircuit.toUnitary c := by
  simp [MCNOTCircuit.toUnitary, MCNOTCircuit.toPerm, MCNOTGate.toUnitary]

theorem MCNOTCircuit.toUnitary_append {n : ℕ} (c₁ c₂ : MCNOTCircuit n) :
    MCNOTCircuit.toUnitary (c₁ ++ c₂) =
      MCNOTCircuit.toUnitary c₁ * MCNOTCircuit.toUnitary c₂ := by
  simp [MCNOTCircuit.toUnitary, MCNOTCircuit.toPerm]

/-- Target wires of gates in `c` having at least one control (excluding 0-control NOT gates per
`main.tex:678`). -/
def targetWires {n : ℕ} (c : MCNOTCircuit n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => ∃ g ∈ c, (∃ i, g.ctrl i ≠ none) ∧ g.target = w)

/-- Control wires appearing in `c`. -/
def ctrlWires {n : ℕ} (c : MCNOTCircuit n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => ∃ g ∈ c, g.ctrl w ≠ none)

/-- Wires that have both a target (of a controlled gate) and a control in `c`. -/
def mismatchedWires {n : ℕ} (c : MCNOTCircuit n) : Finset (Fin n) :=
  targetWires c ∩ ctrlWires c

/-- **Definition (main.tex:682)**: The **wire mismatch** of a multi-controlled NOT circuit is the
number of wires that carry both targets and controls (excluding 0-control NOT gates per L678). -/
def wireMismatch {n : ℕ} (c : MCNOTCircuit n) : ℕ :=
  (mismatchedWires c).card

/-- Pull all 0-control NOT gates in `c` to the left as a Pauli `X^a` string by toggling controls,
preserving `targetWires` and `ctrlWires` (hence `wireMismatch`) (main.tex:678, 723). -/
private theorem pull_not_gates {n : ℕ} (c : MCNOTCircuit n) :
    ∃ (a : Fin n → Bool) (c' : MCNOTCircuit n),
      (∀ g ∈ c', ∃ i, g.ctrl i ≠ none) ∧
      targetWires c' = targetWires c ∧
      ctrlWires c' = ctrlWires c ∧
      c.toUnitary = pauliXUnitary a * c'.toUnitary := by
  induction c with
  | nil =>
    refine ⟨0, [], by simp, rfl, rfl, ?_⟩
    rw [MCNOTCircuit.toUnitary_nil, pauliXUnitary_zero, mul_one]
  | cons g c ih =>
    rcases ih with ⟨a, c', hctrl', htgt', hcw', hU'⟩
    by_cases hnot : ∀ i, g.ctrl i = none
    · let eg : Fin n → Bool := fun j => decide (j = g.target)
      have hX : g.toUnitary = pauliXUnitary eg := by
        rw [g.toUnitary_of_no_ctrl hnot, singleX_eq]
      refine ⟨eg + a, c', hctrl', ?_, ?_, ?_⟩
      · rw [htgt']; ext w
        simp only [targetWires, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
        constructor
        · rintro ⟨g', hg', h1, h2⟩; exact ⟨g', Or.inr hg', h1, h2⟩
        · rintro ⟨g', rfl | hg', ⟨i, hi⟩, h2⟩
          · exact absurd (hnot i) hi
          · exact ⟨g', hg', ⟨i, hi⟩, h2⟩
      · rw [hcw']; ext w
        simp only [ctrlWires, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
        constructor
        · rintro ⟨g', hg', h1⟩; exact ⟨g', Or.inr hg', h1⟩
        · rintro ⟨g', rfl | hg', h1⟩
          · exact absurd (hnot w) h1
          · exact ⟨g', hg', h1⟩
      · rw [MCNOTCircuit.toUnitary_cons, hU', hX, ← mul_assoc, pauliXUnitary_mul]
    · push Not at hnot
      -- Commute `pauliXUnitary a` to the left of `g` via `g.toggleControl a`
      let g' := g.toggleControl a
      have hgt : g'.toUnitary * pauliXUnitary a = pauliXUnitary a * g.toUnitary :=
        (g.pauliX_mul_toUnitary a).symm
      have hcomm : g.toUnitary * pauliXUnitary a = pauliXUnitary a * g'.toUnitary := by
        have hX2 := pauliXUnitary_mul_self a
        calc g.toUnitary * pauliXUnitary a
            = (pauliXUnitary a * pauliXUnitary a) * g.toUnitary * pauliXUnitary a := by
                rw [hX2, one_mul]
          _ = pauliXUnitary a * (pauliXUnitary a * g.toUnitary) * pauliXUnitary a := by group
          _ = pauliXUnitary a * (g'.toUnitary * pauliXUnitary a) * pauliXUnitary a := by
                rw [← hgt]
          _ = pauliXUnitary a * g'.toUnitary * (pauliXUnitary a * pauliXUnitary a) := by group
          _ = pauliXUnitary a * g'.toUnitary := by rw [hX2, mul_one]
      have hctrl_iff : ∀ i, g'.ctrl i ≠ none ↔ g.ctrl i ≠ none := fun i => by
        simp [g', MCNOTGate.toggleControl]
      refine ⟨a, g' :: c', ?_, ?_, ?_, ?_⟩
      · intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · rcases hnot with ⟨i, hi⟩; exact ⟨i, (hctrl_iff i).mpr hi⟩
        · exact hctrl' h hh'
      · ext w
        simp only [targetWires, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
        have hmem_c : (∃ h ∈ c', (∃ i, h.ctrl i ≠ none) ∧ h.target = w) ↔
            (∃ h ∈ c, (∃ i, h.ctrl i ≠ none) ∧ h.target = w) := by
          have := Finset.ext_iff.mp htgt' w
          simpa [targetWires] using this
        constructor
        · rintro ⟨h, rfl | hh', ⟨i, hi⟩, ht⟩
          · exact ⟨g, Or.inl rfl, ⟨i, (hctrl_iff i).mp hi⟩, ht⟩
          · rcases hmem_c.mp ⟨h, hh', ⟨i, hi⟩, ht⟩ with ⟨h₀, hh₀, h1, h2⟩
            exact ⟨h₀, Or.inr hh₀, h1, h2⟩
        · rintro ⟨h, rfl | hh', ⟨i, hi⟩, ht⟩
          · exact ⟨g', Or.inl rfl, ⟨i, (hctrl_iff i).mpr hi⟩, ht⟩
          · rcases hmem_c.mpr ⟨h, hh', ⟨i, hi⟩, ht⟩ with ⟨h₀, hh₀, h1, h2⟩
            exact ⟨h₀, Or.inr hh₀, h1, h2⟩
      · ext w
        simp only [ctrlWires, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
        have hmem_c : (∃ h ∈ c', h.ctrl w ≠ none) ↔ (∃ h ∈ c, h.ctrl w ≠ none) := by
          have := Finset.ext_iff.mp hcw' w
          simpa [ctrlWires] using this
        constructor
        · rintro ⟨h, rfl | hh', hw⟩
          · exact ⟨g, Or.inl rfl, (hctrl_iff w).mp hw⟩
          · rcases hmem_c.mp ⟨h, hh', hw⟩ with ⟨h₀, hh₀, h1⟩
            exact ⟨h₀, Or.inr hh₀, h1⟩
        · rintro ⟨h, rfl | hh', hw⟩
          · exact ⟨g', Or.inl rfl, (hctrl_iff w).mpr hw⟩
          · rcases hmem_c.mpr ⟨h, hh', hw⟩ with ⟨h₀, hh₀, h1⟩
            exact ⟨h₀, Or.inr hh₀, h1⟩
      · rw [MCNOTCircuit.toUnitary_cons, MCNOTCircuit.toUnitary_cons, hU', ← mul_assoc, hcomm,
          mul_assoc]

/-! ### Hadamard Tensor Product `H_T` and Conjugation of MCNOT Gates -/

/-- Single-qubit Hadamards on distinct wires commute. -/
theorem singleH_mul_comm {n : ℕ} (i j : Fin n) : singleH i * singleH j = singleH j * singleH i := by
  by_cases hij : i = j
  · subst hij; rfl
  · apply Subtype.ext; ext y x
    rw [unitary_mul_val, unitary_mul_val, Matrix.mul_apply, Matrix.mul_apply]
    have hsum : ∀ (a b : Fin n), a ≠ b →
        ∑ z : Fin n → Bool, (singleH a).1 y z * (singleH b).1 z x =
        if ∀ k, k ≠ a → k ≠ b → y k = x k then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if y a && x a then -1 else 1) * (if y b && x b then -1 else 1)
        else 0 := by
      intro a b hab
      let z₀ : Fin n → Bool := Function.update y a (x a)
      by_cases hoff : ∀ k, k ≠ a → k ≠ b → y k = x k
      · rw [ite_eq_left hoff, Finset.sum_eq_single z₀]
        · have hyz : ∀ k, k ≠ a → y k = z₀ k := fun k hk => by simp [z₀, hk]
          have hzx : ∀ k, k ≠ b → z₀ k = x k := fun k hk => by
            by_cases hka : k = a
            · subst hka; simp [z₀]
            · simp [z₀, hka, hoff k hka hk]
          have hza : z₀ a = x a := by simp [z₀]
          have hzb : z₀ b = y b := by simp [z₀, hab.symm]
          have hyz' : (∀ j, j ≠ a → y j = z₀ j) = True := eq_true hyz
          have hzx' : (∀ j, j ≠ b → z₀ j = x j) = True := eq_true hzx
          simp only [singleH_apply, hyz', hzx', ↓reduceIte, hza, hzb]
          ring
        · intro z _ hz
          by_cases h1 : ∀ k, k ≠ a → y k = z k
          · by_cases h2 : ∀ k, k ≠ b → z k = x k
            · exfalso; apply hz; ext k
              by_cases hka : k = a
              · subst hka; dsimp only [z₀]; rw [h2 k hab, Function.update_self]
              · dsimp only [z₀]; rw [← h1 k hka, Function.update_of_ne hka]
            · simp [singleH_apply, h2]
          · simp [singleH_apply, h1]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [ite_eq_right hoff]
        apply Finset.sum_eq_zero; intro z _
        by_cases h1 : ∀ k, k ≠ a → y k = z k
        · have h2 : ¬ (∀ k, k ≠ b → z k = x k) := fun h2 =>
            hoff fun k hka hkb => (h1 k hka).trans (h2 k hkb)
          simp [singleH_apply, h2]
        · simp [singleH_apply, h1]
    rw [hsum i j hij, hsum j i (Ne.symm hij)]
    have hiff : (∀ k, k ≠ i → k ≠ j → y k = x k) ↔ (∀ k, k ≠ j → k ≠ i → y k = x k) :=
      ⟨fun h k hkj hki => h k hki hkj, fun h k hki hkj => h k hkj hki⟩
    rw [if_congr hiff rfl rfl]
    split_ifs <;> ring

/-- Product of Hadamard gates on a list of wires. -/
noncomputable def hadamardList {n : ℕ} (L : List (Fin n)) : QubitUnitary n :=
  (L.map singleH).prod

theorem hadamardList_mem_cliffordGroup {n : ℕ} (L : List (Fin n)) :
    hadamardList L ∈ cliffordGroup n := by
  induction L with
  | nil => exact (cliffordGroup n).one_mem
  | cons i L ih =>
    simpa [hadamardList] using (cliffordGroup n).mul_mem (singleH_mem_cliffordGroup i) ih

theorem hadamardList_mul_comm_singleH {n : ℕ} (L : List (Fin n)) (i : Fin n) :
    hadamardList L * singleH i = singleH i * hadamardList L := by
  induction L with
  | nil => simp [hadamardList]
  | cons j L ih =>
    have hcons : hadamardList (j :: L) = singleH j * hadamardList L := rfl
    rw [hcons]
    calc singleH j * hadamardList L * singleH i
        = singleH j * (hadamardList L * singleH i) := by group
      _ = singleH j * (singleH i * hadamardList L) := by rw [ih]
      _ = (singleH j * singleH i) * hadamardList L := by group
      _ = (singleH i * singleH j) * hadamardList L := by rw [singleH_mul_comm]
      _ = _ := by group

theorem hadamardList_mul_self {n : ℕ} (L : List (Fin n)) :
    hadamardList L * hadamardList L = 1 := by
  induction L with
  | nil => simp [hadamardList]
  | cons i L ih =>
    simp only [hadamardList, List.map_cons, List.prod_cons]
    calc (singleH i * hadamardList L) * (singleH i * hadamardList L)
        = singleH i * (hadamardList L * singleH i) * hadamardList L := by group
      _ = singleH i * (singleH i * hadamardList L) * hadamardList L := by
            rw [hadamardList_mul_comm_singleH]
      _ = (singleH i * singleH i) * (hadamardList L * hadamardList L) := by group
      _ = 1 := by rw [singleH_mul_self, ih, mul_one]

/-- Product of Hadamard gates on a finset `T` of wires. -/
noncomputable def hadamardSet {n : ℕ} (T : Finset (Fin n)) : QubitUnitary n :=
  hadamardList ((List.finRange n).filter (fun i => decide (i ∈ T)))

theorem hadamardSet_mem_cliffordGroup {n : ℕ} (T : Finset (Fin n)) :
    hadamardSet T ∈ cliffordGroup n :=
  hadamardList_mem_cliffordGroup _

theorem hadamardSet_mul_self {n : ℕ} (T : Finset (Fin n)) :
    hadamardSet T * hadamardSet T = 1 :=
  hadamardList_mul_self _

theorem hadamardSet_inv {n : ℕ} (T : Finset (Fin n)) :
    (hadamardSet T)⁻¹ = hadamardSet T :=
  eq_inv_of_mul_eq_one_right (hadamardSet_mul_self T) |>.symm

/-- `singleH i` commutes with any `MCNOTGate` whose target is not `i` and which has no control on
wire `i`. -/
theorem singleH_mul_mcnot_comm {n : ℕ} (i : Fin n) (g : MCNOTGate n)
    (htgt : i ≠ g.target) (hctrl : g.ctrl i = none) :
    singleH i * g.toUnitary = g.toUnitary * singleH i := by
  have hact_upd : ∀ x v, g.active (Function.update x i v) = g.active x := by
    intro x v
    have hiff : (∀ j b, g.ctrl j = some b → Function.update x i v j = b) ↔
        (∀ j b, g.ctrl j = some b → x j = b) := by
      refine forall₂_congr fun j b => imp_congr_right fun hj => ?_
      have hji : j ≠ i := fun heq => by rw [heq, hctrl] at hj; cases hj
      rw [Function.update_of_ne hji]
    simp only [MCNOTGate.active, decide_eq_decide]
    exact hiff
  have hperm_i : ∀ x, g.toPerm x i = x i := fun x => by
    rw [MCNOTGate.toPerm_apply, Function.update_of_ne htgt]
  have hperm_upd : ∀ x v, g.toPerm (Function.update x i v) = Function.update (g.toPerm x) i v := by
    intro x v
    rw [MCNOTGate.toPerm_apply, MCNOTGate.toPerm_apply, hact_upd]
    ext j
    by_cases hji : j = i
    · subst hji; simp [htgt]
    · by_cases hjt : j = g.target
      · subst hjt; simp [htgt.symm]
      · simp [hji, hjt]
  apply Subtype.ext; ext y x
  rw [MCNOTGate.toUnitary, unitary_mul_val, unitary_mul_val, mul_permUnitaryHom_apply,
    permUnitaryHom_mul_apply, MCNOTGate.toPerm_inv, singleH_apply, singleH_apply, hperm_i, hperm_i]
  have hiff : (∀ j, j ≠ i → y j = g.toPerm x j) ↔ (∀ j, j ≠ i → g.toPerm y j = x j) := by
    constructor
    · intro h j hj
      have hy : g.toPerm x = Function.update y i (x i) := by
        ext k; by_cases hki : k = i
        · subst hki; rw [hperm_i, Function.update_self]
        · rw [← h k hki, Function.update_of_ne hki]
      have hback : x = g.toPerm (Function.update y i (x i)) := by
        rw [← hy]; exact (g.toPerm.left_inv x).symm
      rw [hback, hperm_upd, Function.update_of_ne hj]
    · intro h j hj
      have hx : g.toPerm y = Function.update x i (y i) := by
        ext k; by_cases hki : k = i
        · subst hki; rw [hperm_i, Function.update_self]
        · rw [h k hki, Function.update_of_ne hki]
      have hback : y = g.toPerm (Function.update x i (y i)) := by
        rw [← hx]; exact (g.toPerm.left_inv y).symm
      rw [hback, hperm_upd, Function.update_of_ne hj]
  rw [if_congr hiff rfl rfl]

/-- Conjugating an MCNOT gate `g` by `singleH g.target` yields a diagonal `±1` unitary
(`diagRootGroup n 1`), hence in `diagCliffordHierarchyGroup n`. -/
theorem singleH_conj_mcnot_eq_diag {n : ℕ} (g : MCNOTGate n) :
    singleH g.target * g.toUnitary * singleH g.target =
      diagUnitary (fun x => if g.active x && x g.target then (-1 : ℂ) else 1) (fun x => by
        cases g.active x <;> cases x g.target <;> simp) := by
  let t := g.target
  apply Subtype.ext; ext y x
  rw [unitary_mul_val, Matrix.mul_apply, diagUnitary_val, Matrix.diagonal_apply]
  have hsum : ∑ z : Fin n → Bool, (singleH t * g.toUnitary).1 y z * (singleH t).1 z x =
      ∑ z : Fin n → Bool, (singleH t).1 y (g.toPerm z) * (singleH t).1 z x := by
    apply Finset.sum_congr rfl; intro z _
    rw [unitary_mul_val, MCNOTGate.toUnitary, mul_permUnitaryHom_apply]
  rw [hsum]
  by_cases hoff : ∀ j, j ≠ t → y j = x j
  · let z0 : Fin n → Bool := Function.update x t false
    let z1 : Fin n → Bool := Function.update x t true
    have hz01 : z0 ≠ z1 := fun h => by have := congr_fun h t; simp [z0, z1] at this
    have hout : ∀ z : Fin n → Bool, z ∉ ({z0, z1} : Finset _) →
        (singleH t).1 y (g.toPerm z) * (singleH t).1 z x = 0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hnot : ¬ (∀ j, j ≠ t → z j = x j) := by
        intro hzx
        cases hzt : z t
        · apply hz.1; ext j; by_cases hj : j = t
          · subst hj; simp [z0, hzt]
          · simp [z0, hj, hzx j hj]
        · apply hz.2; ext j; by_cases hj : j = t
          · subst hj; simp [z1, hzt]
          · simp [z1, hj, hzx j hj]
      simp [singleH_apply, hnot]
    rw [← Finset.sum_subset (Finset.subset_univ {z0, z1}) (fun z _ hz => hout z hz),
      Finset.sum_pair hz01]
    have hact0 : g.active z0 = g.active x := g.active_update_target x false
    have hact1 : g.active z1 = g.active x := g.active_update_target x true
    have hz0y : ∀ j, j ≠ t → y j = g.toPerm z0 j := fun j hj => by
      rw [MCNOTGate.toPerm_apply, Function.update_of_ne hj]; simp [z0, hj, hoff j hj]
    have hz1y : ∀ j, j ≠ t → y j = g.toPerm z1 j := fun j hj => by
      rw [MCNOTGate.toPerm_apply, Function.update_of_ne hj]; simp [z1, hj, hoff j hj]
    have hz0x : ∀ j, j ≠ t → z0 j = x j := fun j hj => by simp [z0, hj]
    have hz1x : ∀ j, j ≠ t → z1 j = x j := fun j hj => by simp [z1, hj]
    have hgt0 : g.toPerm z0 t = g.active x := by
      rw [MCNOTGate.toPerm_apply, Function.update_self, hact0]
      dsimp only [z0, t]; rw [Function.update_self]; cases g.active x <;> rfl
    have hgt1 : g.toPerm z1 t = !g.active x := by
      rw [MCNOTGate.toPerm_apply, Function.update_self, hact1]
      dsimp only [z1, t]; rw [Function.update_self]; cases g.active x <;> rfl
    have hzt0 : z0 t = false := by simp [z0]
    have hzt1 : z1 t = true := by simp [z1]
    have h2inv : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    simp only [singleH_apply, eq_true hz0y, eq_true hz0x, eq_true hz1y, eq_true hz1x, ↓reduceIte,
      hgt0, hgt1, hzt0, hzt1]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      cases hact : g.active y <;> cases hyt : y t <;>
        (simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, Complex.ofReal_inv, mul_one, mul_neg, neg_mul, neg_neg,
          h2inv];
         norm_num)
    · have hyti : y t ≠ x t := fun heq => hyx (funext fun j =>
        if hj : j = t then hj ▸ heq else hoff j hj)
      rw [ite_eq_right hyx]
      cases hact : g.active x <;> cases hyt : y t <;> cases hxt : x t
      · exact absurd (hyt.trans hxt.symm) hyti
      · simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Complex.ofReal_inv, mul_one, mul_neg]; norm_num
      · simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Complex.ofReal_inv, mul_one]; norm_num
      · exact absurd (hyt.trans hxt.symm) hyti
      · exact absurd (hyt.trans hxt.symm) hyti
      · simp only [Bool.and_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Complex.ofReal_inv, mul_one, mul_neg]; norm_num
      · simp only [Bool.and_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Complex.ofReal_inv, mul_one]; norm_num
      · exact absurd (hyt.trans hxt.symm) hyti
  · have hyx : y ≠ x := fun h => hoff (fun j _ => congr_fun h j)
    rw [ite_eq_right hyx]
    apply Finset.sum_eq_zero; intro z _
    by_cases hzx : ∀ j, j ≠ t → z j = x j
    · have hnot : ¬ (∀ j, j ≠ t → y j = g.toPerm z j) := fun hyz =>
        hoff fun j hj => by
          have h1 := hyz j hj
          rw [MCNOTGate.toPerm_apply, Function.update_of_ne hj] at h1
          exact h1.trans (hzx j hj)
      simp [singleH_apply, hnot]
    · simp [singleH_apply, hzx]

/-- `hadamardSet T` commutes with any `MCNOTGate` avoiding `T` in both target and controls. -/
theorem hadamardSet_mul_mcnot_comm {n : ℕ} (T : Finset (Fin n)) (g : MCNOTGate n)
    (htgt : g.target ∉ T) (hctrl : ∀ i ∈ T, g.ctrl i = none) :
    hadamardSet T * g.toUnitary = g.toUnitary * hadamardSet T := by
  suffices h : ∀ L : List (Fin n), (∀ i ∈ L, i ∈ T) →
      hadamardList L * g.toUnitary = g.toUnitary * hadamardList L by
    refine h _ fun i hi => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    exact hi
  intro L
  induction L with
  | nil => intro _; simp [hadamardList]
  | cons i L ih =>
    intro hL
    have hiT : i ∈ T := hL i List.mem_cons_self
    have hcomm_i : singleH i * g.toUnitary = g.toUnitary * singleH i :=
      singleH_mul_mcnot_comm i g (fun heq => htgt (heq ▸ hiT)) (hctrl i hiT)
    have hcomm_L : hadamardList L * g.toUnitary = g.toUnitary * hadamardList L :=
      ih fun j hj => hL j (List.mem_cons_of_mem i hj)
    have hcons : hadamardList (i :: L) = singleH i * hadamardList L := rfl
    rw [hcons]
    calc singleH i * hadamardList L * g.toUnitary
        = singleH i * (hadamardList L * g.toUnitary) := by group
      _ = singleH i * (g.toUnitary * hadamardList L) := by rw [hcomm_L]
      _ = (singleH i * g.toUnitary) * hadamardList L := by group
      _ = (g.toUnitary * singleH i) * hadamardList L := by rw [hcomm_i]
      _ = _ := by group

/-- Conjugating an MCNOT gate `g` whose target lies in `T` and whose controls avoid `T` by
`hadamardSet T` produces a diagonal gate in `diagCliffordHierarchyGroup n`. -/
theorem hadamardSet_conj_mcnot_mem_diagCH {n : ℕ} (T : Finset (Fin n)) (g : MCNOTGate n)
    (htgt : g.target ∈ T) (hctrl : ∀ i ∈ T, g.ctrl i = none) :
    hadamardSet T * g.toUnitary * hadamardSet T ∈ diagCliffordHierarchyGroup n := by
  -- Factor `hadamardSet T = singleH g.target * hadamardSet (T.erase g.target)`
  have hfac : hadamardSet T = singleH g.target * hadamardSet (T.erase g.target) := by
    have hlist : ∀ L : List (Fin n), L.Nodup → g.target ∈ L →
        hadamardList L =
          singleH g.target * hadamardList (L.filter (fun i => decide (i ≠ g.target))) := by
      intro L hnd hmem
      induction L with
      | nil => cases hmem
      | cons i L ih =>
        rw [List.nodup_cons] at hnd
        have hcons : hadamardList (i :: L) = singleH i * hadamardList L := rfl
        rw [hcons, List.filter_cons]
        by_cases hi : i = g.target
        · subst hi
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hfilt : L.filter (fun j => decide (j ≠ g.target)) = L :=
            List.filter_eq_self.mpr fun j hj => decide_eq_true (fun heq => hnd.1 (heq ▸ hj))
          rw [hfilt]
        · simp only [ne_eq, hi, not_false_eq_true, decide_true, ↓reduceIte]
          let L' := L.filter (fun j => decide (j ≠ g.target))
          have hcons' : hadamardList (i :: L') = singleH i * hadamardList L' := rfl
          rw [hcons']
          have hmemL : g.target ∈ L := (List.mem_cons.mp hmem).resolve_left (Ne.symm hi)
          rw [ih hnd.2 hmemL]
          calc singleH i * (singleH g.target * hadamardList L')
              = (singleH i * singleH g.target) * hadamardList L' := by group
            _ = (singleH g.target * singleH i) * hadamardList L' := by rw [singleH_mul_comm]
            _ = _ := by group
    have hnd : ((List.finRange n).filter (fun i => decide (i ∈ T))).Nodup :=
      (List.nodup_finRange n).filter _
    have hmem : g.target ∈ (List.finRange n).filter (fun i => decide (i ∈ T)) := by
      simp [htgt]
    have hfilt_eq : ((List.finRange n).filter (fun i => decide (i ∈ T))).filter
        (fun i => decide (i ≠ g.target)) =
        (List.finRange n).filter (fun i => decide (i ∈ T.erase g.target)) := by
      rw [List.filter_filter]
      congr 1; funext i
      by_cases h1 : i = g.target <;> by_cases h2 : i ∈ T <;> simp [h1, h2]
    rw [hadamardSet, hlist _ hnd hmem, hfilt_eq]
    rfl
  have hcomm_er : hadamardSet (T.erase g.target) * g.toUnitary =
      g.toUnitary * hadamardSet (T.erase g.target) :=
    hadamardSet_mul_mcnot_comm (T.erase g.target) g (Finset.notMem_erase _ _)
      (fun i hi => hctrl i (Finset.mem_of_mem_erase hi))
  have hsimp : hadamardSet T * g.toUnitary * hadamardSet T =
      singleH g.target * g.toUnitary * singleH g.target := by
    rw [hfac]
    calc (singleH g.target * hadamardSet (T.erase g.target)) * g.toUnitary *
          (singleH g.target * hadamardSet (T.erase g.target))
        = singleH g.target * (hadamardSet (T.erase g.target) * g.toUnitary) *
            (singleH g.target * hadamardSet (T.erase g.target)) := by group
      _ = singleH g.target * (g.toUnitary * hadamardSet (T.erase g.target)) *
            (singleH g.target * hadamardSet (T.erase g.target)) := by rw [hcomm_er]
      _ = singleH g.target * g.toUnitary *
            (hadamardSet (T.erase g.target) * singleH g.target) *
            hadamardSet (T.erase g.target) := by group
      _ = singleH g.target * g.toUnitary *
            (singleH g.target * hadamardSet (T.erase g.target)) *
            hadamardSet (T.erase g.target) := by
              rw [hadamardSet, hadamardList_mul_comm_singleH]
      _ = singleH g.target * g.toUnitary * singleH g.target *
            (hadamardSet (T.erase g.target) * hadamardSet (T.erase g.target)) := by group
      _ = _ := by rw [hadamardSet_mul_self, mul_one]
  rw [hsimp]
  have hroot1 : singleH g.target * g.toUnitary * singleH g.target ∈ diagRootGroup n 1 := by
    rw [singleH_conj_mcnot_eq_diag, mem_diagRootGroup_iff_entries]
    refine ⟨diagUnitary_isDiagonal _ _, ?_, fun x => ?_⟩
    · rw [diagEntry_diagUnitary]; simp
    · rw [diagEntry_diagUnitary]; cases g.active x <;> cases x g.target <;> simp
  have hmemCH : singleH g.target * g.toUnitary * singleH g.target ∈ cliffordHierarchy n (1 + n) :=
    ((mem_diagHierarchySet_iff _).mp
      (diagRootGroup_subset_diagHierarchySet n 1 (by omega) hroot1)).2.2
  have hdiag : IsDiagonal (singleH g.target * g.toUnitary * singleH g.target) := by
    rw [singleH_conj_mcnot_eq_diag]; exact diagUnitary_isDiagonal _ _
  exact (mem_diagCliffordHierarchyGroup_iff _).mpr
    ⟨hdiag, (inCliffordHierarchy_iff _).mpr ⟨1 + n, by omega, hmemCH⟩⟩

/-! ### `Lemma \ref{zeroWire}` (L688), Main Theorem (L715), and `Corollary \ref{Corr:Fam}` (L751) -/

/-- **Lemma `zeroWire` (main.tex:688)**: Every 0-wire-mismatch permutation lies in
$\mathcal{CH}$. -/
theorem inCliffordHierarchy_of_wireMismatch_zero {n : ℕ} (c : MCNOTCircuit n)
    (h0 : wireMismatch c = 0) :
    inCliffordHierarchy n c.toUnitary := by
  rcases pull_not_gates c with ⟨a, c', hctrl', htgt', hcw', hU'⟩
  have hdisj : targetWires c' ∩ ctrlWires c' = ∅ := by
    rw [htgt', hcw']; exact Finset.card_eq_zero.mp h0
  let T := targetWires c'
  have hdiag : hadamardSet T * MCNOTCircuit.toUnitary c' * hadamardSet T ∈
      diagCliffordHierarchyGroup n := by
    have hgen : ∀ l : MCNOTCircuit n,
        (∀ g ∈ l, g.target ∈ T ∧ ∀ i ∈ T, g.ctrl i = none) →
        hadamardSet T * MCNOTCircuit.toUnitary l * hadamardSet T ∈
          diagCliffordHierarchyGroup n := by
      intro l
      induction l with
      | nil =>
        intro _
        rw [MCNOTCircuit.toUnitary_nil, mul_one, hadamardSet_mul_self]
        exact (diagCliffordHierarchyGroup n).one_mem
      | cons g l ihl =>
        intro hl
        have hg := hl g List.mem_cons_self
        have h1 := hadamardSet_conj_mcnot_mem_diagCH T g hg.1 hg.2
        have h2 := ihl fun h hh => hl h (List.mem_cons_of_mem g hh)
        have hprod : hadamardSet T * MCNOTCircuit.toUnitary (g :: l) * hadamardSet T =
            (hadamardSet T * g.toUnitary * hadamardSet T) *
              (hadamardSet T * MCNOTCircuit.toUnitary l * hadamardSet T) := by
          rw [MCNOTCircuit.toUnitary_cons]
          calc hadamardSet T * (g.toUnitary * MCNOTCircuit.toUnitary l) * hadamardSet T
              = hadamardSet T * g.toUnitary * (hadamardSet T * hadamardSet T) *
                  MCNOTCircuit.toUnitary l * hadamardSet T := by
                    rw [hadamardSet_mul_self, mul_one]; group
            _ = _ := by group
        rw [hprod]
        exact (diagCliffordHierarchyGroup n).mul_mem h1 h2
    refine hgen c' fun g hg => ⟨?_, fun i hi => ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hctrl' g hg, rfl⟩
    · by_contra hne
      have hi_cw : i ∈ ctrlWires c' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hne⟩
      have hi_int : i ∈ targetWires c' ∩ ctrlWires c' := Finset.mem_inter.mpr ⟨hi, hi_cw⟩
      rw [hdisj] at hi_int; exact Finset.notMem_empty i hi_int
  have hC_L : pauliXUnitary a * hadamardSet T ∈ cliffordGroup n :=
    (cliffordGroup n).mul_mem (pauliGroup_le_cliffordGroup n (pauliXUnitary_mem_pauliGroup a))
      (hadamardSet_mem_cliffordGroup T)
  have hrew : MCNOTCircuit.toUnitary c = (pauliXUnitary a * hadamardSet T) *
      (hadamardSet T * MCNOTCircuit.toUnitary c' * hadamardSet T) * hadamardSet T := by
    rw [hU']
    calc pauliXUnitary a * MCNOTCircuit.toUnitary c'
        = pauliXUnitary a * (hadamardSet T * hadamardSet T) * MCNOTCircuit.toUnitary c' *
            (hadamardSet T * hadamardSet T) := by
              rw [hadamardSet_mul_self, mul_one, mul_one]
      _ = _ := by group
  rw [hrew]
  exact (mul_clifford_inCliffordHierarchy_iff hC_L (hadamardSet_mem_cliffordGroup T) _).mpr
    ((mem_diagCliffordHierarchyGroup_iff _).mp hdiag).2

/-- **Theorem (main.tex:715)**: Every 1-wire-mismatch (or 0-wire-mismatch) permutation lies in the
Clifford hierarchy $\mathcal{CH}$. -/
theorem inCliffordHierarchy_of_wireMismatch_le_one {n : ℕ} (c : MCNOTCircuit n)
    (h1 : wireMismatch c ≤ 1) :
    inCliffordHierarchy n c.toUnitary := by
  by_cases h0 : wireMismatch c = 0
  · exact inCliffordHierarchy_of_wireMismatch_zero c h0
  · have heq1 : (mismatchedWires c).card = 1 := by unfold wireMismatch at h1 h0; omega
    rcases Finset.card_eq_one.mp heq1 with ⟨w, hw⟩
    rcases pull_not_gates c with ⟨a, c', hctrl', htgt', hcw', hU'⟩
    have hmism' : targetWires c' ∩ ctrlWires c' = {w} := by rw [htgt', hcw']; exact hw
    let T := (targetWires c').erase w
    have hT_no_ctrl : ∀ g ∈ c', ∀ i ∈ T, g.ctrl i = none := by
      intro g hg i hi
      by_contra hne
      have hi_cw : i ∈ ctrlWires c' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hne⟩
      have hi_int : i ∈ targetWires c' ∩ ctrlWires c' :=
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hi, hi_cw⟩
      rw [hmism', Finset.mem_singleton] at hi_int
      exact (Finset.ne_of_mem_erase hi) hi_int
    -- Push every `g.target ∈ T` diagonal gate to the right past `g.target = w` gates!
    have hpush : ∀ l : MCNOTCircuit n,
        (∀ g ∈ l, (g.target ∈ T ∨ g.target = w) ∧ ∀ i ∈ T, g.ctrl i = none) →
        ∃ (P : MCNOTCircuit n) (D : QubitUnitary n),
          (∀ g ∈ P, g.target = w) ∧
          D ∈ diagCliffordHierarchyGroup n ∧
          hadamardSet T * MCNOTCircuit.toUnitary l * hadamardSet T =
            MCNOTCircuit.toUnitary P * D := by
      intro l
      induction l with
      | nil =>
        intro _
        refine ⟨[], 1, by simp, (diagCliffordHierarchyGroup n).one_mem, ?_⟩
        rw [MCNOTCircuit.toUnitary_nil, mul_one, mul_one, hadamardSet_mul_self]
      | cons g l ihl =>
        intro hl
        have hg := hl g List.mem_cons_self
        rcases ihl (fun h hh => hl h (List.mem_cons_of_mem g hh)) with ⟨P, D, hPw, hD, hleq⟩
        have hstep : hadamardSet T * MCNOTCircuit.toUnitary (g :: l) * hadamardSet T =
            (hadamardSet T * g.toUnitary * hadamardSet T) * (MCNOTCircuit.toUnitary P * D) := by
          rw [← hleq, MCNOTCircuit.toUnitary_cons]
          calc hadamardSet T * (g.toUnitary * MCNOTCircuit.toUnitary l) * hadamardSet T
              = hadamardSet T * g.toUnitary * (hadamardSet T * hadamardSet T) *
                  MCNOTCircuit.toUnitary l * hadamardSet T := by
                    rw [hadamardSet_mul_self, mul_one]; group
            _ = _ := by group
        rcases hg.1 with hgtT | hgtw
        · -- `g` diagonalizes under `H_T`; commute it past `P` using `Lemma \ref{diag}`!
          have hDg := (mem_diagCliffordHierarchyGroup_iff _).mp
            (hadamardSet_conj_mcnot_mem_diagCH T g hgtT hg.2)
          let Dg := hadamardSet T * g.toUnitary * hadamardSet T
          let D' := permUnitaryHom n P.toPerm⁻¹ * Dg * (permUnitaryHom n P.toPerm⁻¹)⁻¹
          have hD' : D' ∈ diagCliffordHierarchyGroup n :=
            (mem_diagCliffordHierarchyGroup_iff _).mpr
              ⟨hDg.1.conj_perm P.toPerm⁻¹,
                diag_conj_perm_inCliffordHierarchy P.toPerm⁻¹ hDg.1 hDg.2⟩
          refine ⟨P, D' * D, hPw, (diagCliffordHierarchyGroup n).mul_mem hD' hD, ?_⟩
          rw [hstep]
          simp only [D', Dg, MCNOTCircuit.toUnitary, map_inv, inv_inv]
          group
        · -- `g` targets `w ∉ T`, so `g` commutes with `H_T`!
          have hcomm : hadamardSet T * g.toUnitary = g.toUnitary * hadamardSet T :=
            hadamardSet_mul_mcnot_comm T g (hgtw ▸ Finset.notMem_erase w _) hg.2
          refine ⟨g :: P, D, fun h hh => (List.mem_cons.mp hh).elim (fun e => e ▸ hgtw) (hPw h),
            hD, ?_⟩
          rw [hstep, hcomm, MCNOTCircuit.toUnitary_cons]
          calc g.toUnitary * hadamardSet T * hadamardSet T * (MCNOTCircuit.toUnitary P * D)
              = g.toUnitary * (hadamardSet T * hadamardSet T) *
                  (MCNOTCircuit.toUnitary P * D) := by group
            _ = _ := by rw [hadamardSet_mul_self, mul_one]; group
    have hc'_ok : ∀ g ∈ c', (g.target ∈ T ∨ g.target = w) ∧ ∀ i ∈ T, g.ctrl i = none := by
      intro g hg
      refine ⟨?_, hT_no_ctrl g hg⟩
      by_cases hgw : g.target = w
      · exact Or.inr hgw
      · left
        exact Finset.mem_erase.mpr ⟨hgw, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, g, hg, hctrl' g hg, rfl⟩⟩
    rcases hpush c' hc'_ok with ⟨P, D, hPw, hD, hPeq⟩
    have hP_wm0 : wireMismatch P = 0 := by
      rw [wireMismatch, Finset.card_eq_zero]
      ext u
      simp only [mismatchedWires, targetWires, ctrlWires, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨g₁, hg₁, _, htg₁⟩ ⟨g₂, hg₂, hcg₂⟩
      have huw : u = w := htg₁.symm.trans (hPw g₁ hg₁)
      have htg₂ : g₂.target = w := hPw g₂ hg₂
      rw [huw, ← htg₂] at hcg₂
      exact hcg₂ g₂.target_not_ctrl
    have hP_CH : inCliffordHierarchy n P.toUnitary :=
      inCliffordHierarchy_of_wireMismatch_zero P hP_wm0
    have hD' := (mem_diagCliffordHierarchyGroup_iff D).mp hD
    have hPD_CH : inCliffordHierarchy n (P.toUnitary * D) :=
      perm_mul_diag_inCliffordHierarchy P.toPerm hP_CH hD'.1 hD'.2
    have hC_L : pauliXUnitary a * hadamardSet T ∈ cliffordGroup n :=
      (cliffordGroup n).mul_mem (pauliGroup_le_cliffordGroup n (pauliXUnitary_mem_pauliGroup a))
        (hadamardSet_mem_cliffordGroup T)
    have hrew : c.toUnitary = (pauliXUnitary a * hadamardSet T) * (P.toUnitary * D) *
        hadamardSet T := by
      rw [← hPeq, hU']
      calc pauliXUnitary a * c'.toUnitary
          = pauliXUnitary a * (hadamardSet T * hadamardSet T) * c'.toUnitary *
              (hadamardSet T * hadamardSet T) := by
                rw [hadamardSet_mul_self, mul_one, mul_one]
        _ = _ := by group
    rw [hrew]
    exact (mul_clifford_inCliffordHierarchy_iff hC_L (hadamardSet_mem_cliffordGroup T) _).mpr hPD_CH

/-- **Corollary `Corr:Fam` (main.tex:751)**: Any permutation $P = P_{C_L} P_{\le 1} P_{C_R}$
affine-equivalent to a circuit with wire mismatch $\le 1$ lies in $\mathcal{CH}$. -/
theorem inCliffordHierarchy_of_affineEquiv_wireMismatch_le_one {n : ℕ}
    (P : Equiv.Perm (Fin n → Bool)) (c : MCNOTCircuit n)
    (hAE : AffineEquiv P c.toPerm) (h1 : wireMismatch c ≤ 1) :
    inCliffordHierarchy n (permUnitaryHom n P) :=
  (AffineEquiv.inCliffordHierarchy_iff hAE).mpr (inCliffordHierarchy_of_wireMismatch_le_one c h1)

/-! ### Circuit Families (Def L530) and the Six Families of Section 6.1 -/

/-- **Definition (main.tex:530)**: The `c`-controlled member of the circuit family generated by
unitary `U : QubitUnitary n`, obtained by prepending `c` control wires on top. -/
noncomputable def circuitFamilyUnitary {n : ℕ} (U : QubitUnitary n) :
    (c : ℕ) → QubitUnitary (n + c)
  | 0 => U
  | c + 1 => controlledUnitary (circuitFamilyUnitary U c)

/-- The `c`-controlled member of the permutation family generated by `P`. -/
def circuitFamilyPerm {n : ℕ} (P : Equiv.Perm (Fin n → Bool)) :
    (c : ℕ) → Equiv.Perm (Fin (n + c) → Bool)
  | 0 => P
  | c + 1 => controlledPerm (circuitFamilyPerm P c)

theorem circuitFamilyUnitary_permUnitaryHom {n : ℕ} (P : Equiv.Perm (Fin n → Bool)) (c : ℕ) :
    circuitFamilyUnitary (permUnitaryHom n P) c =
      permUnitaryHom (n + c) (circuitFamilyPerm P c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change controlledUnitary (circuitFamilyUnitary (permUnitaryHom n P) c) =
      permUnitaryHom (n + c + 1) (controlledPerm (circuitFamilyPerm P c))
    rw [ih, controlledUnitary_permUnitaryHom]

/-- Add a 1-control on top wire `0` to an `MCNOTGate n`. -/
def MCNOTGate.addControl {n : ℕ} (g : MCNOTGate n) : MCNOTGate (n + 1) where
  target := g.target.succ
  ctrl i := Fin.cases (some true) g.ctrl i
  target_not_ctrl := by simpa using g.target_not_ctrl

theorem MCNOTGate.toPerm_addControl {n : ℕ} (g : MCNOTGate n) :
    g.addControl.toPerm = controlledPerm g.toPerm := by
  apply Equiv.ext; intro x
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [MCNOTGate.toPerm_apply, controlledPerm_apply_zero]
    simp only [MCNOTGate.addControl]
    rw [Function.update_of_ne (Fin.succ_ne_zero g.target).symm]
  · intro j
    rw [MCNOTGate.toPerm_apply, controlledPerm_apply_succ]
    have hact : g.addControl.active x = (x 0 && g.active (Fin.tail x)) := by
      cases hx0 : x 0
      · simp only [Bool.false_and]
        rw [Bool.eq_false_iff]
        intro h
        have h0 := (MCNOTGate.active_eq_true_iff _ _).mp h 0 true rfl
        rw [hx0] at h0; exact Bool.false_ne_true h0
      · simp only [Bool.true_and, MCNOTGate.active, decide_eq_decide]
        constructor
        · intro h k b hk; exact h k.succ b hk
        · intro h k b hk
          refine Fin.cases ?_ ?_ k hk
          · intro h0; cases h0; exact hx0
          · intro k' hk'; exact h k' b hk'
    rw [hact]
    cases hx0 : x 0
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hj : j = g.target
      · subst hj; simp [MCNOTGate.addControl]
      · simp [MCNOTGate.addControl, hj]
    · simp only [Bool.true_and, ↓reduceIte, MCNOTGate.toPerm_apply]
      by_cases hj : j = g.target
      · subst hj; simp [MCNOTGate.addControl, Fin.tail]
      · simp [MCNOTGate.addControl, hj, Fin.tail]

/-- Add a 1-control on top wire `0` to every gate in an `MCNOTCircuit n`. -/
def MCNOTCircuit.addControl {n : ℕ} (c : MCNOTCircuit n) : MCNOTCircuit (n + 1) :=
  c.map MCNOTGate.addControl

theorem MCNOTCircuit.toPerm_addControl {n : ℕ} (c : MCNOTCircuit n) :
    (MCNOTCircuit.addControl c).toPerm = controlledPerm (MCNOTCircuit.toPerm c) := by
  induction c with
  | nil => simp [MCNOTCircuit.addControl, MCNOTCircuit.toPerm, controlledPerm_one]
  | cons g c ih =>
    have hcons1 : MCNOTCircuit.toPerm (MCNOTCircuit.addControl (g :: c)) =
        g.addControl.toPerm * MCNOTCircuit.toPerm (MCNOTCircuit.addControl c) := rfl
    have hcons2 : MCNOTCircuit.toPerm (g :: c) = g.toPerm * MCNOTCircuit.toPerm c := rfl
    have hmul : ∀ P Q : Equiv.Perm (Fin n → Bool),
        controlledPerm (P * Q) = controlledPerm P * controlledPerm Q := fun P Q => by
      apply Equiv.ext; intro x; ext i; refine Fin.cases ?_ ?_ i
      · simp [controlledPerm_apply_zero]
      · intro j
        change (controlledPerm (P * Q) x) j.succ = controlledPerm P (controlledPerm Q x) j.succ
        rw [controlledPerm_apply_succ, controlledPerm_apply_succ, controlledPerm_apply_zero]
        cases hx0 : x 0
        · simp [controlledPerm_apply_succ, hx0]
        · simp only [↓reduceIte, Equiv.Perm.mul_apply]
          have htail : Fin.tail (controlledPerm Q x) = Q (Fin.tail x) := by
            ext k; simp only [Fin.tail]; rw [controlledPerm_apply_succ, hx0]; rfl
          rw [htail]
    rw [hcons1, hcons2, hmul, ih, g.toPerm_addControl]

/-- Adding a control wire preserves wire mismatch whenever all gates have ≥ 1 control. -/
theorem wireMismatch_addControl_le {n : ℕ} (c : MCNOTCircuit n)
    (hctrl : ∀ g ∈ c, ∃ i, g.ctrl i ≠ none) :
    wireMismatch c.addControl = wireMismatch c := by
  unfold wireMismatch
  refine (Finset.card_bij (fun w _ => w.succ) ?_ ?_ ?_).symm
  · intro w hw
    rw [mismatchedWires, Finset.mem_inter] at hw ⊢
    rcases (Finset.mem_filter.mp hw.1).2 with ⟨g₁, hg₁, _, htg₁⟩
    rcases (Finset.mem_filter.mp hw.2).2 with ⟨g₂, hg₂, hcg₂⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₁.addControl,
      List.mem_map.mpr ⟨g₁, hg₁, rfl⟩, ⟨0, by simp [MCNOTGate.addControl]⟩,
      by simp [MCNOTGate.addControl, htg₁]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₂.addControl,
      List.mem_map.mpr ⟨g₂, hg₂, rfl⟩, by simpa [MCNOTGate.addControl] using hcg₂⟩⟩
  · intro _ _ _ _ h; exact Fin.succ_injective _ h
  · intro u hu
    rw [mismatchedWires, Finset.mem_inter] at hu
    rcases (Finset.mem_filter.mp hu.1).2 with ⟨g₁', hg₁', _, htg₁'⟩
    rcases List.mem_map.mp hg₁' with ⟨g₁, hg₁, rfl⟩
    rcases (Finset.mem_filter.mp hu.2).2 with ⟨g₂', hg₂', hcg₂'⟩
    rcases List.mem_map.mp hg₂' with ⟨g₂, hg₂, rfl⟩
    refine ⟨g₁.target, ?_, htg₁'⟩
    rw [mismatchedWires, Finset.mem_inter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₁, hg₁, hctrl g₁ hg₁, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₂, hg₂, ?_⟩⟩
    rw [← htg₁'] at hcg₂'
    simpa [MCNOTGate.addControl] using hcg₂'

/-- Every $c$-controlled member of a circuit family generated by a NOT-free $(\le 1)$-wire-mismatch
circuit lies in $\mathcal{CH}$. -/
theorem circuitFamily_inCliffordHierarchy_of_wireMismatch_le_one {n : ℕ} (circ : MCNOTCircuit n)
    (hctrl : ∀ g ∈ circ, ∃ i, g.ctrl i ≠ none) (hwm : wireMismatch circ ≤ 1) (c : ℕ) :
    inCliffordHierarchy (n + c) (circuitFamilyUnitary circ.toUnitary c) := by
  have hgen : ∀ k : ℕ, ∃ circ' : MCNOTCircuit (n + k),
      (∀ g ∈ circ', ∃ i, g.ctrl i ≠ none) ∧
      wireMismatch circ' = wireMismatch circ ∧
      circ'.toPerm = circuitFamilyPerm circ.toPerm k := by
    intro k
    induction k with
    | zero => exact ⟨circ, hctrl, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨ck, hck, hwm_k, hpk⟩
      refine ⟨ck.addControl, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
        exact ⟨0, by simp [MCNOTGate.addControl]⟩
      · rw [wireMismatch_addControl_le ck hck, hwm_k]
      · rw [MCNOTCircuit.toPerm_addControl, hpk]; rfl
  rcases hgen c with ⟨cc, _, hwm_c, hpc⟩
  rw [MCNOTCircuit.toUnitary, circuitFamilyUnitary_permUnitaryHom, ← hpc]
  exact inCliffordHierarchy_of_wireMismatch_le_one cc (hwm_c ▸ hwm)

/-! ### The Six Explicit Permutation Families of Section 6.1 (Figs. L536–L651) -/

/-- **Family 1 (Fig. L536)**: 3-qubit Toffoli gate `CCX(0, 1; 2)` with cycle structure `(2)`. -/
def family1Circuit : MCNOTCircuit 3 :=
  [⟨2, ![some true, some true, none], rfl⟩]

/-- **Family 2 (Fig. L554)**: 3-qubit Toffoli embedded on 4 qubits `CCX(1, 2; 3)` (bare wire `0`)
with cycle structure `(2, 2)`. -/
def family2Circuit : MCNOTCircuit 4 :=
  [⟨3, ![none, some true, some true, none], rfl⟩]

/-- **Family 3 (Fig. L579)**: 4-qubit non-semi-Clifford 1-wire-mismatch generator
`CCX(0, 1; 2) · CCCX(0, 1, 2; 3)` with cycle structure `(4)`. -/
def family3Circuit : MCNOTCircuit 4 :=
  [⟨3, ![some true, some true, some true, none], rfl⟩,
   ⟨2, ![some true, some true, none, none], rfl⟩]

/-- **Family 4 core (Fig. L603 middle, cols 3–4)**: 4-qubit 1-wire-mismatch core with outer
Clifford conjugation `L = X_1 X_3 · CNOT(2; 3)` yielding cycle structure `(2, 2, 2)`. -/
def family4CoreCircuit : MCNOTCircuit 4 :=
  [⟨1, ![some true, none, none, some true], rfl⟩,
   ⟨2, ![some true, some true, none, some false], rfl⟩]

/-- **Family 5 core (Fig. L627 middle, cols 2–4)**: 4-qubit 0-wire-mismatch (semi-Clifford) core
with outer Clifford conjugation `CNOT(3; 2)` yielding cycle structure `(2, 2, 2)`. -/
def family5CoreCircuit : MCNOTCircuit 4 :=
  [⟨3, ![some true, some false, some false, none], rfl⟩,
   ⟨3, ![some false, some true, some false, none], rfl⟩,
   ⟨3, ![some false, some false, some true, none], rfl⟩]

/-- **Family 6 (Fig. L651)**: 3-qubit 1-wire-mismatch generator with cycle structure `(4, 2)`. -/
def family6Circuit : MCNOTCircuit 3 :=
  [⟨1, ![none, none, some false], rfl⟩,
   ⟨2, ![some false, none, none], rfl⟩]

theorem wireMismatch_family1 : wireMismatch family1Circuit = 0 := by decide
theorem wireMismatch_family2 : wireMismatch family2Circuit = 0 := by decide
theorem wireMismatch_family3 : wireMismatch family3Circuit = 1 := by decide
theorem wireMismatch_family4Core : wireMismatch family4CoreCircuit = 1 := by decide
theorem wireMismatch_family5Core : wireMismatch family5CoreCircuit = 0 := by decide
theorem wireMismatch_family6 : wireMismatch family6Circuit = 1 := by decide

/-- All `c`-controlled members of **Family 1 (Fig. L536, `(2)`-cycles)** lie in $\mathcal{CH}$. -/
theorem family1_inCliffordHierarchy (c : ℕ) :
    inCliffordHierarchy (3 + c) (circuitFamilyUnitary family1Circuit.toUnitary c) :=
  circuitFamily_inCliffordHierarchy_of_wireMismatch_le_one family1Circuit
    (by decide) (by decide) c

/-- All `c`-controlled members of **Family 2 (Fig. L554, `(2, 2)`-cycles)** lie in $\mathcal{CH}$.
-/
theorem family2_inCliffordHierarchy (c : ℕ) :
    inCliffordHierarchy (4 + c) (circuitFamilyUnitary family2Circuit.toUnitary c) :=
  circuitFamily_inCliffordHierarchy_of_wireMismatch_le_one family2Circuit
    (by decide) (by decide) c

/-- All `c`-controlled members of **Family 3 (Fig. L579, `(4)`-cycles)** lie in $\mathcal{CH}$. -/
theorem family3_inCliffordHierarchy (c : ℕ) :
    inCliffordHierarchy (4 + c) (circuitFamilyUnitary family3Circuit.toUnitary c) :=
  circuitFamily_inCliffordHierarchy_of_wireMismatch_le_one family3Circuit
    (by decide) (by decide) c

/-- All `c`-controlled members of **Family 4 (Fig. L603, `(2, 2, 2)`-cycles)** lie in
$\mathcal{CH}$ (both the controlled core and its Clifford-conjugated circuit). -/
theorem family4_inCliffordHierarchy (c : ℕ) :
    inCliffordHierarchy (4 + c) (circuitFamilyUnitary family4CoreCircuit.toUnitary c) :=
  circuitFamily_inCliffordHierarchy_of_wireMismatch_le_one family4CoreCircuit
    (by decide) (by decide) c

/-- All `c`-controlled members of **Family 5 (Fig. L627, `(2, 2, 2)`-cycles)** lie in
$\mathcal{CH}$. -/
theorem family5_inCliffordHierarchy (c : ℕ) :
    inCliffordHierarchy (4 + c) (circuitFamilyUnitary family5CoreCircuit.toUnitary c) :=
  circuitFamily_inCliffordHierarchy_of_wireMismatch_le_one family5CoreCircuit
    (by decide) (by decide) c

/-- All `c`-controlled members of **Family 6 (Fig. L651, `(4, 2)`-cycles)** lie in
$\mathcal{CH}$. -/
theorem family6_inCliffordHierarchy (c : ℕ) :
    inCliffordHierarchy (3 + c) (circuitFamilyUnitary family6Circuit.toUnitary c) :=
  circuitFamily_inCliffordHierarchy_of_wireMismatch_le_one family6Circuit
    (by decide) (by decide) c

private theorem cycleType_of_swap {α : Type*} [DecidableEq α] [Fintype α]
    {a b : α} (hab : a ≠ b) : (Equiv.swap a b).cycleType = {2} := by
  have hcyc : (Equiv.swap a b).IsCycle := by
    refine ⟨a, by rw [Equiv.swap_apply_left]; exact hab.symm, fun x hx => ?_⟩
    by_cases hxa : x = a
    · exact ⟨0, by simp [hxa]⟩
    · by_cases hxb : x = b
      · exact ⟨1, by simp [hxb]⟩
      · exact absurd (Equiv.swap_apply_of_ne_of_ne hxa hxb) hx
  have hsupp : (Equiv.swap a b).support = {a, b} := by
    ext x; simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; by_contra h; push Not at h
      exact hx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
    · rintro (rfl | rfl)
      · rw [Equiv.swap_apply_left]; exact hab.symm
      · rw [Equiv.swap_apply_right]; exact hab
  rw [hcyc.cycleType, hsupp, Finset.card_pair hab]

private theorem cycleType_of_fourCycle {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Equiv.Perm α) (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : σ a = b) (h2 : σ b = c) (h3 : σ c = d) (h4 : σ d = a)
    (hfix : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → σ x = x) :
    σ.cycleType = {4} := by
  have hcyc : σ.IsCycle := by
    refine ⟨a, by rw [h1]; exact hab.symm, fun x hx => ?_⟩
    have hmem : x = a ∨ x = b ∨ x = c ∨ x = d := by
      by_contra h; push Not at h; exact hx (hfix x h.1 h.2.1 h.2.2.1 h.2.2.2)
    rcases hmem with hxa | hxb | hxc | hxd
    · exact ⟨0, by simp [hxa]⟩
    · exact ⟨1, by simp [h1, hxb]⟩
    · exact ⟨(2 : ℤ), by
        rw [show (σ ^ (2 : ℤ)) = σ * σ by
              rw [show (2 : ℤ) = 1 + 1 by rfl, _root_.zpow_add, zpow_one],
          Equiv.Perm.mul_apply, h1, h2, hxc]⟩
    · exact ⟨(3 : ℤ), by
        rw [show (σ ^ (3 : ℤ)) = σ * (σ * σ) by
            rw [show (3 : ℤ) = 1 + (1 + 1) by rfl, _root_.zpow_add, _root_.zpow_add, zpow_one],
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2, h3, hxd]⟩
  have hsupp : σ.support = {a, b, c, d} := by
    ext x; simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; by_contra h; push Not at h; exact hx (hfix x h.1 h.2.1 h.2.2.1 h.2.2.2)
    · rintro (rfl | rfl | rfl | rfl)
      · rw [h1]; exact hab.symm
      · rw [h2]; exact hbc.symm
      · rw [h3]; exact hcd.symm
      · rw [h4]; exact had
  rw [hcyc.cycleType, hsupp]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [hab, hac, had, hbc, hbd, hcd]

/-- Exact cycle structures (support sizes and cycle types) of the six Section 6.1 generators
(Figs. L536, L554, L579, L603, L627, L651). -/
theorem family_generators_cycleTypes :
    family1Circuit.toPerm.cycleType = {2} ∧
    family2Circuit.toPerm.cycleType = {2, 2} ∧
    family3Circuit.toPerm.cycleType = {4} ∧
    family4CoreCircuit.toPerm.cycleType = {2, 2, 2} ∧
    family5CoreCircuit.toPerm.cycleType = {2, 2, 2} ∧
    family6Circuit.toPerm.cycleType = {4, 2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Family 1: single swap `![true, true, false] ↔ ![true, true, true]`
    have heq : family1Circuit.toPerm =
        Equiv.swap ![true, true, false] ![true, true, true] := by
      apply Equiv.ext; decide
    rw [heq, cycleType_of_swap (by decide)]
  · -- Family 2: two disjoint swaps
    let s₁ : Equiv.Perm (Fin 4 → Bool) :=
      Equiv.swap ![false, true, true, false] ![false, true, true, true]
    let s₂ : Equiv.Perm (Fin 4 → Bool) :=
      Equiv.swap ![true, true, true, false] ![true, true, true, true]
    have heq : family2Circuit.toPerm = s₁ * s₂ := by apply Equiv.ext; decide
    have hdisj : Equiv.Perm.Disjoint s₁ s₂ := by intro x; revert x; decide
    rw [heq, hdisj.cycleType_mul, cycleType_of_swap (by decide), cycleType_of_swap (by decide)]
    rfl
  · -- Family 3: single 4-cycle
    exact cycleType_of_fourCycle family3Circuit.toPerm
      ![true, true, false, false] ![true, true, true, true]
      ![true, true, false, true] ![true, true, true, false]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by
        have h : ∀ x : Fin 4 → Bool,
            x = ![true, true, false, false] ∨ x = ![true, true, true, true] ∨
            x = ![true, true, false, true] ∨ x = ![true, true, true, false] ∨
            family3Circuit.toPerm x = x := by decide
        intro x h1 h2 h3 h4
        rcases h x with rfl | rfl | rfl | rfl | hx <;> first | contradiction | exact hx)
  · -- Family 4 core: three disjoint swaps
    let s₁ : Equiv.Perm (Fin 4 → Bool) :=
      Equiv.swap ![true, false, false, true] ![true, true, false, true]
    let s₂ : Equiv.Perm (Fin 4 → Bool) :=
      Equiv.swap ![true, false, true, true] ![true, true, true, true]
    let s₃ : Equiv.Perm (Fin 4 → Bool) :=
      Equiv.swap ![true, true, false, false] ![true, true, true, false]
    have heq : family4CoreCircuit.toPerm = s₁ * (s₂ * s₃) := by apply Equiv.ext; decide
    have hd1 : Equiv.Perm.Disjoint s₁ (s₂ * s₃) := by intro x; revert x; decide
    have hd2 : Equiv.Perm.Disjoint s₂ s₃ := by intro x; revert x; decide
    rw [heq, hd1.cycleType_mul, hd2.cycleType_mul,
      cycleType_of_swap (by decide), cycleType_of_swap (by decide),
      cycleType_of_swap (by decide)]
    rfl
  · -- Family 5 core: three disjoint swaps
    let s₁ : Equiv.Perm (Fin 4 → Bool) :=
      Equiv.swap ![true, false, false, false] ![true, false, false, true]
    let s₂ : Equiv.Perm (Fin 4 → Bool) :=
      Equiv.swap ![false, true, false, false] ![false, true, false, true]
    let s₃ : Equiv.Perm (Fin 4 → Bool) :=
      Equiv.swap ![false, false, true, false] ![false, false, true, true]
    have heq : family5CoreCircuit.toPerm = s₁ * (s₂ * s₃) := by apply Equiv.ext; decide
    have hd1 : Equiv.Perm.Disjoint s₁ (s₂ * s₃) := by intro x; revert x; decide
    have hd2 : Equiv.Perm.Disjoint s₂ s₃ := by intro x; revert x; decide
    rw [heq, hd1.cycleType_mul, hd2.cycleType_mul,
      cycleType_of_swap (by decide), cycleType_of_swap (by decide),
      cycleType_of_swap (by decide)]
    rfl
  · -- Family 6: disjoint 4-cycle and 2-cycle
    let s₂ : Equiv.Perm (Fin 3 → Bool) :=
      Equiv.swap ![true, false, false] ![true, true, false]
    let s₄ : Equiv.Perm (Fin 3 → Bool) := family6Circuit.toPerm * s₂
    have heq : family6Circuit.toPerm = s₄ * s₂ := by
      dsimp only [s₄]; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    have hd : Equiv.Perm.Disjoint s₄ s₂ := by intro x; revert x; decide
    have hc4 : s₄.cycleType = {4} :=
      cycleType_of_fourCycle s₄
        ![false, false, false] ![false, false, true]
        ![false, true, false] ![false, true, true]
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by
          have h : ∀ x : Fin 3 → Bool,
              x = ![false, false, false] ∨ x = ![false, false, true] ∨
              x = ![false, true, false] ∨ x = ![false, true, true] ∨
              s₄ x = x := by decide
          intro x h1 h2 h3 h4
          rcases h x with rfl | rfl | rfl | rfl | hx <;> first | contradiction | exact hx)
    rw [heq, hd.cycleType_mul, hc4, cycleType_of_swap (by decide)]
    rfl

end Papers.arxiv_2507_14370
