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

public import Papers.arxiv_2504_20832.Defs
public import Papers.arxiv_2504_20832.QFS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Nearest-Neighbor Circuit Combinators: Commutation, Parallel Merging, and Stride-2 Lifting

This module provides reusable 1D nearest-neighbor circuit combinators for
Elisa Bäumer, David Sutter, and Stefan Woerner, *"Approximate Quantum Fourier Transform in
Logarithmic Depth on a Line"* (`arXiv:2504.20832`).

## Main definitions

* `LineCircuit.support`, `LineCircuit.mergeTwo`, `LineCircuit.mergeList`: parallel lock-step
  composition of nearest-neighbor circuits acting on pairwise disjoint qubit sets.
* `stride2Emb`, `LineGate.liftStride2`, `LineLayer.liftStride2`, `LineCircuit.liftStride2`:
  exact stride-2 lifting of any `L`-qubit 1D circuit onto interleaved wires
  `o, o + 2, ..., o + 2*(L - 1)` in depth `≤ 3 * C.depth`.

## Main results

* `place_comm_of_disjoint`, `LineLayer.matrix_comm_of_disjoint`,
  `LineCircuit.matrix_comm_of_disjoint`: commutation of gates, layers, and circuits on disjoint
  supports.
* `LineCircuit.depth_mergeTwo`, `LineCircuit.matrix_mergeTwo`, `LineCircuit.depth_mergeList_le`,
  `LineCircuit.matrix_mergeList`: depth and exact unitary semantics of parallel circuit merging.
* `conj_permUnitary_place`, `LineCircuit.matrix_liftStride2`, `LineCircuit.depth_liftStride2_le`:
  wire-permutation conjugation and stride-2 lifting semantics.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

/-! ### Disjoint-Support Commutation and Parallel Circuit Merging -/

/-- Two placed gates acting on disjoint wire sets commute. -/
theorem place_comm_of_disjoint {W k₁ k₂ : ℕ} (A : Fin k₁ ↪ Fin W) (B : Fin k₂ ↪ Fin W)
    (hdisj : ∀ i j, A i ≠ B j) (U : Gate k₁) (V : Gate k₂) :
    place A U * place B V = place B V * place A U := by
  classical
  have hprod : ∀ {m₁ m₂ : ℕ} (E₁ : Fin m₁ ↪ Fin W) (E₂ : Fin m₂ ↪ Fin W)
      (h : ∀ i j, E₁ i ≠ E₂ j) (M₁ : Gate m₁) (M₂ : Gate m₂) (y x : Fin W → Bool),
      ((place E₁ M₁ * place E₂ M₂ : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
        if ∀ j : Fin W, (¬∃ i, E₁ i = j) → (¬∃ i, E₂ i = j) → y j = x j then
          (M₁ : Matrix _ _ ℂ) (y ∘ E₁) (x ∘ E₁) * (M₂ : Matrix _ _ ℂ) (y ∘ E₂) (x ∘ E₂)
        else 0 := by
    intro m₁ m₂ E₁ E₂ h M₁ M₂ y x
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    let z₀ : Fin W → Bool := fun j => if ∃ i, E₁ i = j then x j else y j
    have hz₀_off1 : ∀ j, (¬∃ i, E₁ i = j) → y j = z₀ j := fun j hj => by
      simp [z₀, hj]
    have hz₀_comp1 : z₀ ∘ E₁ = x ∘ E₁ := by
      funext i
      simp only [Function.comp_apply, z₀]
      exact ite_eq_left ⟨i, rfl⟩
    have hz₀_comp2 : z₀ ∘ E₂ = y ∘ E₂ := by
      funext i
      simp only [Function.comp_apply, z₀]
      have hne : ¬∃ i₁, E₁ i₁ = E₂ i := fun ⟨i₁, hi⟩ => h i₁ i hi
      exact ite_eq_right hne
    rw [Finset.sum_eq_single z₀]
    · rw [place_apply, place_apply, ite_eq_left hz₀_off1, hz₀_comp1, hz₀_comp2]
      have hiff : (∀ j : Fin W, (¬∃ i, E₂ i = j) → z₀ j = x j) ↔
          (∀ j : Fin W, (¬∃ i, E₁ i = j) → (¬∃ i, E₂ i = j) → y j = x j) := by
        constructor
        · intro hz j hj1 hj2
          have := hz j hj2
          simpa [z₀, hj1] using this
        · intro hyx j hj2
          simp only [z₀]
          by_cases hj1 : ∃ i, E₁ i = j
          · rw [ite_eq_left hj1]
          · rw [ite_eq_right hj1]; exact hyx j hj1 hj2
      by_cases hcond : ∀ j : Fin W, (¬∃ i, E₁ i = j) → (¬∃ i, E₂ i = j) → y j = x j
      · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
      · rw [ite_eq_right (fun h' => hcond (hiff.mp h')), ite_eq_right hcond, mul_zero]
    · intro z _ hz
      rw [place_apply, place_apply]
      by_cases h1 : ∀ j, (¬∃ i, E₁ i = j) → y j = z j
      · by_cases h2 : ∀ j, (¬∃ i, E₂ i = j) → z j = x j
        · exfalso
          apply hz
          funext j
          simp only [z₀]
          by_cases hj1 : ∃ i, E₁ i = j
          · rw [ite_eq_left hj1]
            rcases hj1 with ⟨i, rfl⟩
            exact h2 (E₁ i) fun ⟨i₂, hi₂⟩ => h i i₂ hi₂.symm
          · rw [ite_eq_right hj1]
            exact (h1 j hj1).symm
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · simp
  apply Subtype.ext
  ext y x
  rw [hprod A B hdisj U V y x, hprod B A (fun i j => (hdisj j i).symm) V U y x]
  have hiff : (∀ j : Fin W, (¬∃ i, A i = j) → (¬∃ i, B i = j) → y j = x j) ↔
      (∀ j : Fin W, (¬∃ i, B i = j) → (¬∃ i, A i = j) → y j = x j) :=
    forall_congr' fun _ => ⟨fun h hb ha => h ha hb, fun h ha hb => h hb ha⟩
  by_cases hc : ∀ j : Fin W, (¬∃ i, A i = j) → (¬∃ i, B i = j) → y j = x j
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), mul_comm]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hiff.mpr h'))]

/-- Two `LineGate`s with disjoint qubit supports commute. -/
theorem LineGate.matrix_comm_of_disjoint {W : ℕ} {g₁ g₂ : LineGate W}
    (hdisj : Disjoint g₁.support g₂.support) :
    g₁.toPlacedGate.matrix * g₂.toPlacedGate.matrix =
      g₂.toPlacedGate.matrix * g₁.toPlacedGate.matrix := by
  have hne : ∀ i j, g₁.toPlacedGate.wires i ≠ g₂.toPlacedGate.wires j := by
    intro i j heq
    have h1 : g₁.toPlacedGate.wires i ∈ g₁.support :=
      (g₁.mem_support_iff_exists_wire _).mpr ⟨i, rfl⟩
    have h2 : g₁.toPlacedGate.wires i ∈ g₂.support :=
      (g₂.mem_support_iff_exists_wire _).mpr ⟨j, heq.symm⟩
    exact Finset.disjoint_left.mp hdisj h1 h2
  exact place_comm_of_disjoint g₁.toPlacedGate.wires g₂.toPlacedGate.wires hne
    g₁.toPlacedGate.gate g₂.toPlacedGate.gate

/-- A `LineLayer` commutes with any `LineGate` disjoint from its support. -/
theorem LineLayer.matrix_comm_gate_of_disjoint {W : ℕ} {L : LineLayer W} {g : LineGate W}
    (hdisj : Disjoint L.support g.support) :
    L.matrix * g.toPlacedGate.matrix = g.toPlacedGate.matrix * L.matrix := by
  rcases L with ⟨gs, hpd⟩
  induction gs with
  | nil =>
    rw [LineLayer.matrix_mk_nil, one_mul, mul_one]
  | cons g₁ gs ih =>
    have hcons := List.pairwise_cons.mp hpd
    have hg1 : Disjoint g₁.support g.support := by
      rw [Finset.disjoint_left]
      intro q hq1 hqg
      exact Finset.disjoint_left.mp hdisj
        ((LineLayer.mem_support_iff ⟨g₁ :: gs, hpd⟩ q).mpr ⟨g₁, List.mem_cons_self, hq1⟩) hqg
    have hgs : Disjoint (⟨gs, hcons.2⟩ : LineLayer W).support g.support := by
      rw [Finset.disjoint_left]
      intro q hq1 hqg
      obtain ⟨g', hg', hqg'⟩ := (LineLayer.mem_support_iff ⟨gs, hcons.2⟩ q).mp hq1
      exact Finset.disjoint_left.mp hdisj
        ((LineLayer.mem_support_iff ⟨g₁ :: gs, hpd⟩ q).mpr ⟨g', List.mem_cons_of_mem _ hg', hqg'⟩)
        hqg
    rw [LineLayer.matrix_mk_cons, mul_assoc, LineGate.matrix_comm_of_disjoint hg1, ← mul_assoc,
      ih hcons.2 hgs, mul_assoc]

/-- Two `LineLayer`s with disjoint qubit supports commute. -/
theorem LineLayer.matrix_comm_of_disjoint {W : ℕ} {L₁ L₂ : LineLayer W}
    (hdisj : Disjoint L₁.support L₂.support) :
    L₁.matrix * L₂.matrix = L₂.matrix * L₁.matrix := by
  rcases L₂ with ⟨gs, hpd⟩
  induction gs with
  | nil =>
    rw [LineLayer.matrix_mk_nil, mul_one, one_mul]
  | cons g gs ih =>
    have hcons := List.pairwise_cons.mp hpd
    have hg : Disjoint L₁.support g.support := by
      rw [Finset.disjoint_left]
      intro q hq1 hqg
      exact Finset.disjoint_left.mp hdisj hq1
        ((LineLayer.mem_support_iff ⟨g :: gs, hpd⟩ q).mpr ⟨g, List.mem_cons_self, hqg⟩)
    have hgs : Disjoint L₁.support (⟨gs, hcons.2⟩ : LineLayer W).support := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨g', hg', hqg'⟩ := (LineLayer.mem_support_iff ⟨gs, hcons.2⟩ q).mp hq2
      exact Finset.disjoint_left.mp hdisj hq1
        ((LineLayer.mem_support_iff ⟨g :: gs, hpd⟩ q).mpr ⟨g', List.mem_cons_of_mem _ hg', hqg'⟩)
    rw [LineLayer.matrix_mk_cons, ← mul_assoc, ih hcons.2 hgs, mul_assoc,
      LineLayer.matrix_comm_gate_of_disjoint hg, ← mul_assoc]

namespace LineCircuit

/-- The union of qubit supports touched by all layers of a `LineCircuit W`. -/
def support {W : ℕ} (C : LineCircuit W) : Finset (Fin W) :=
  C.foldr (fun L acc => L.support ∪ acc) ∅

theorem support_nil (W : ℕ) : support ([] : LineCircuit W) = ∅ := by
  rfl

theorem support_cons {W : ℕ} (L : LineLayer W) (C : LineCircuit W) :
    support (L :: C) = L.support ∪ support C := by
  rfl

theorem mem_support_iff {W : ℕ} (C : LineCircuit W) (q : Fin W) :
    q ∈ C.support ↔ ∃ L ∈ C, q ∈ L.support := by
  induction C with
  | nil => simp [support]
  | cons L rest ih =>
    simp only [support_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

theorem support_append {W : ℕ} (C₁ C₂ : LineCircuit W) :
    (C₁ ++ C₂).support = C₁.support ∪ C₂.support := by
  ext q
  simp only [mem_support_iff, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨L, hL | hL, hq⟩
    · exact Or.inl ⟨L, hL, hq⟩
    · exact Or.inr ⟨L, hL, hq⟩
  · rintro (⟨L, hL, hq⟩ | ⟨L, hL, hq⟩)
    · exact ⟨L, Or.inl hL, hq⟩
    · exact ⟨L, Or.inr hL, hq⟩

theorem support_adjoint {W : ℕ} (C : LineCircuit W) : C.adjoint.support = C.support := by
  induction C with
  | nil => rw [adjoint_nil]
  | cons L rest ih =>
    rw [adjoint_cons, support_append, support_cons, support_nil, Finset.union_empty,
      LineLayer.support_adjoint, ih, support_cons, Finset.union_comm]

theorem matrix_comm_layer_of_disjoint {W : ℕ} {C : LineCircuit W} {L : LineLayer W}
    (hdisj : Disjoint C.support L.support) :
    C.matrix * L.matrix = L.matrix * C.matrix := by
  induction C with
  | nil => rw [matrix_nil, one_mul, mul_one]
  | cons L₁ rest ih =>
    rw [support_cons, Finset.disjoint_union_left] at hdisj
    rw [matrix_cons, mul_assoc, LineLayer.matrix_comm_of_disjoint hdisj.1, ← mul_assoc,
      ih hdisj.2, mul_assoc]

theorem matrix_comm_of_disjoint {W : ℕ} {C₁ C₂ : LineCircuit W}
    (hdisj : Disjoint C₁.support C₂.support) :
    C₁.matrix * C₂.matrix = C₂.matrix * C₁.matrix := by
  induction C₂ with
  | nil => rw [matrix_nil, mul_one, one_mul]
  | cons L rest ih =>
    rw [support_cons, Finset.disjoint_union_right] at hdisj
    rw [matrix_cons, ← mul_assoc, ih hdisj.2, mul_assoc,
      matrix_comm_layer_of_disjoint hdisj.1, ← mul_assoc]

/-- Execute two disjoint `LineCircuit W`s in parallel (lock-step), achieving depth
`max C₁.depth C₂.depth`. -/
def mergeTwo {W : ℕ} :
    (C₁ C₂ : LineCircuit W) → Disjoint C₁.support C₂.support → LineCircuit W
  | [], C₂, _ => C₂
  | C₁, [], _ => C₁
  | L₁ :: r₁, L₂ :: r₂, hdisj =>
      have h12 : Disjoint L₁.support L₂.support :=
        Disjoint.mono (by simp [support_cons]) (by simp [support_cons]) hdisj
      have hrr : Disjoint (support r₁) (support r₂) :=
        Disjoint.mono (by simp [support_cons]) (by simp [support_cons]) hdisj
      L₁.merge L₂ h12 :: mergeTwo r₁ r₂ hrr

theorem depth_mergeTwo {W : ℕ} (C₁ C₂ : LineCircuit W) (hdisj : Disjoint C₁.support C₂.support) :
    (mergeTwo C₁ C₂ hdisj).depth = max C₁.depth C₂.depth := by
  induction C₁ generalizing C₂ with
  | nil => simp [mergeTwo, depth_nil]
  | cons L₁ r₁ ih =>
    cases C₂ with
    | nil => simp [mergeTwo, depth_nil]
    | cons L₂ r₂ =>
      simp only [mergeTwo, depth_cons, ih]
      omega

theorem support_mergeTwo {W : ℕ} (C₁ C₂ : LineCircuit W)
    (hdisj : Disjoint C₁.support C₂.support) :
    (mergeTwo C₁ C₂ hdisj).support = C₁.support ∪ C₂.support := by
  induction C₁ generalizing C₂ with
  | nil => simp [mergeTwo, support_nil]
  | cons L₁ r₁ ih =>
    cases C₂ with
    | nil => simp [mergeTwo, support_nil]
    | cons L₂ r₂ =>
      simp only [mergeTwo, support_cons, LineLayer.support_merge, ih]
      ext q
      simp only [Finset.mem_union]
      tauto

theorem matrix_mergeTwo {W : ℕ} (C₁ C₂ : LineCircuit W)
    (hdisj : Disjoint C₁.support C₂.support) :
    (mergeTwo C₁ C₂ hdisj).matrix = C₂.matrix * C₁.matrix := by
  induction C₁ generalizing C₂ with
  | nil => simp [mergeTwo, matrix_nil]
  | cons L₁ r₁ ih =>
    cases C₂ with
    | nil => simp [mergeTwo, matrix_nil]
    | cons L₂ r₂ =>
      have hrr : Disjoint (support r₁) (support r₂) :=
        Disjoint.mono (by simp [support_cons]) (by simp [support_cons]) hdisj
      have hr1L2 : Disjoint (support r₁) L₂.support :=
        Disjoint.mono (by simp [support_cons]) (by simp [support_cons]) hdisj
      simp only [mergeTwo, matrix_cons, LineLayer.matrix_merge, ih r₂ hrr]
      calc matrix r₂ * matrix r₁ * (L₂.matrix * L₁.matrix)
          = matrix r₂ * (matrix r₁ * L₂.matrix) * L₁.matrix := by simp only [mul_assoc]
        _ = matrix r₂ * (L₂.matrix * matrix r₁) * L₁.matrix := by
            rw [matrix_comm_layer_of_disjoint hr1L2]
        _ = matrix r₂ * L₂.matrix * (matrix r₁ * L₁.matrix) := by simp only [mul_assoc]

private def mergeListAux {W : ℕ} :
    (Cs : List (LineCircuit W)) →
    Cs.Pairwise (fun C₁ C₂ => Disjoint C₁.support C₂.support) →
    { M : LineCircuit W // M.support = Cs.foldr (fun X acc => X.support ∪ acc) ∅ }
  | [], _ => ⟨[], rfl⟩
  | C :: Cs, hpw =>
      let hcons := List.pairwise_cons.mp hpw
      let tail := mergeListAux Cs hcons.2
      have htail : Disjoint C.support tail.1.support := by
        rw [tail.2]
        have hfold : ∀ (L : List (LineCircuit W)),
            (∀ X ∈ L, Disjoint C.support X.support) →
            Disjoint C.support (L.foldr (fun X acc => X.support ∪ acc) ∅) := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons X Xs ihX =>
            intro hAll
            simp only [List.foldr_cons, Finset.disjoint_union_right]
            exact ⟨hAll X List.mem_cons_self,
              ihX fun Y hY => hAll Y (List.mem_cons_of_mem _ hY)⟩
        exact hfold Cs hcons.1
      ⟨mergeTwo C tail.1 htail, by rw [support_mergeTwo, tail.2]; rfl⟩

/-- Execute a list of pairwise disjoint `LineCircuit W`s in parallel. -/
def mergeList {W : ℕ} (Cs : List (LineCircuit W))
    (hpw : Cs.Pairwise (fun C₁ C₂ => Disjoint C₁.support C₂.support)) : LineCircuit W :=
  (mergeListAux Cs hpw).1

theorem depth_mergeList_le {W : ℕ} (Cs : List (LineCircuit W))
    (hpw : Cs.Pairwise fun C₁ C₂ => Disjoint C₁.support C₂.support) (D : ℕ)
    (hD : ∀ C ∈ Cs, C.depth ≤ D) :
    (mergeList Cs hpw).depth ≤ D := by
  induction Cs with
  | nil => simp [mergeList, mergeListAux, depth_nil]
  | cons C rest ih =>
    simp only [mergeList, mergeListAux, depth_mergeTwo]
    exact max_le (hD C List.mem_cons_self)
      (ih (List.pairwise_cons.mp hpw).2 fun X hX => hD X (List.mem_cons_of_mem _ hX))

theorem matrix_mergeList {W : ℕ} (Cs : List (LineCircuit W))
    (hpw : Cs.Pairwise fun C₁ C₂ => Disjoint C₁.support C₂.support) :
    (mergeList Cs hpw).matrix = Cs.foldr (fun C acc => acc * C.matrix) 1 := by
  induction Cs with
  | nil => simp [mergeList, mergeListAux, matrix_nil]
  | cons C rest ih =>
    simp only [mergeList, mergeListAux, matrix_mergeTwo, List.foldr_cons]
    rw [show (mergeListAux rest _).1.matrix = (mergeList rest _).matrix from rfl,
      ih (List.pairwise_cons.mp hpw).2]

theorem support_mergeList {W : ℕ} (Cs : List (LineCircuit W))
    (hpw : Cs.Pairwise fun C₁ C₂ => Disjoint C₁.support C₂.support) :
    (mergeList Cs hpw).support = Cs.foldr (fun C acc => C.support ∪ acc) ∅ :=
  (mergeListAux Cs hpw).2

end LineCircuit

/-! ### Conjugating Placed Gates by Wire Permutations and Stride-2 Lifting -/

/-- Matrix of a single adjacent nearest-neighbor SWAP gate on wires `(q, q + 1)`. -/
theorem placed_swap_matrix {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) :
    (LineGate.adj q hq swapGate).toPlacedGate.matrix =
      permUnitary (wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩)) := by
  apply Subtype.ext
  ext y x
  change (place (LineGate.adjEmb q hq) swapGate : Matrix _ _ ℂ) y x = _
  rw [place_apply, permUnitary_apply, swapGate_apply]
  simp only [Function.comp_apply, LineGate.adjEmb_zero, LineGate.adjEmb_one]
  have hiff : ((∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb q hq i = j) → y j = x j) ∧
        (y q = x ⟨q.val + 1, hq⟩ ∧ y ⟨q.val + 1, hq⟩ = x q)) ↔
      y = wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩) x := by
    constructor
    · rintro ⟨hoff, h0, h1⟩
      funext j
      rw [wirePerm_apply]
      by_cases hj0 : j = q
      · subst hj0; rw [Equiv.swap_apply_left]; exact h0
      · by_cases hj1 : j = ⟨q.val + 1, hq⟩
        · subst hj1; rw [Equiv.swap_apply_right]; exact h1
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          apply hoff j
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hj0 (by simpa [LineGate.adjEmb_zero] using hi.symm)
          · exact hj1 (by simpa [LineGate.adjEmb_one] using hi.symm)
    · intro h
      refine ⟨fun j hj => ?_, ?_, ?_⟩
      · have hj0 : j ≠ q := fun heq => hj ⟨0, by rw [LineGate.adjEmb_zero, heq]⟩
        have hj1 : j ≠ ⟨q.val + 1, hq⟩ := fun heq => hj ⟨1, by rw [LineGate.adjEmb_one, heq]⟩
        rw [h, wirePerm_apply, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      · rw [h, wirePerm_apply, Equiv.swap_apply_left]
      · rw [h, wirePerm_apply, Equiv.swap_apply_right]
  by_cases h : y = wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩) x
  · obtain ⟨hoff, h01⟩ := hiff.mpr h
    rw [ite_eq_left hoff, ite_eq_left h01, ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases hoff : ∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb q hq i = j) → y j = x j
    · rw [ite_eq_left hoff]
      have hn01 : ¬(y q = x ⟨q.val + 1, hq⟩ ∧ y ⟨q.val + 1, hq⟩ = x q) :=
        fun h01 => h (hiff.mp ⟨hoff, h01⟩)
      rw [ite_eq_right hn01]
    · rw [ite_eq_right hoff]

/-- Conjugating a placed gate `place A U` by a wire permutation `σ` shifts its wires to `σ ∘ A`. -/
theorem conj_permUnitary_place {W k : ℕ} (σ : Equiv.Perm (Fin W)) (A : Fin k ↪ Fin W)
    (U : Gate k) :
    star (permUnitary (wirePerm σ)) * place A U * permUnitary (wirePerm σ) =
      place (A.trans σ.toEmbedding) U := by
  rw [mul_assoc]
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, place_apply]
  have hrow : ∀ z : Fin W → Bool,
      (star (permUnitary (wirePerm σ))).val y z = if z = wirePerm σ y then 1 else 0 := by
    intro z
    rw [Unitary.coe_star, Matrix.star_apply, permUnitary_apply]
    by_cases h : z = wirePerm σ y
    · rw [ite_eq_left h, star_one]
    · rw [ite_eq_right h, star_zero]
  have hcol : ∀ z : Fin W → Bool,
      ((place A U).val * (permUnitary (wirePerm σ)).val) z x =
        (place A U).val z (wirePerm σ x) := by
    intro z
    rw [Matrix.mul_apply, Finset.sum_eq_single (wirePerm σ x)]
    · rw [permUnitary_apply, ite_eq_left rfl, mul_one]
    · intro w _ hw
      rw [permUnitary_apply, ite_eq_right hw, mul_zero]
    · simp
  calc ∑ z, (star (permUnitary (wirePerm σ))).val y z *
          (((place A U).val * (permUnitary (wirePerm σ)).val) z x)
      = ∑ z, (if z = wirePerm σ y then (1 : ℂ) else 0) * (place A U).val z (wirePerm σ x) := by
          refine Finset.sum_congr rfl fun z _ => by rw [hrow z, hcol z]
    _ = (place A U).val (wirePerm σ y) (wirePerm σ x) := by
          rw [Finset.sum_eq_single (wirePerm σ y)]
          · simp
          · intro z _ hz; simp [hz]
          · simp
    _ = if ∀ j : Fin W, (¬∃ i, (A.trans σ.toEmbedding) i = j) → y j = x j then
          (U : Matrix _ _ ℂ) (y ∘ (A.trans σ.toEmbedding)) (x ∘ (A.trans σ.toEmbedding))
        else 0 := by
          rw [place_apply]
          have hiff : (∀ j : Fin W, (¬∃ i, A i = j) → wirePerm σ y j = wirePerm σ x j) ↔
              (∀ j : Fin W, (¬∃ i, (A.trans σ.toEmbedding) i = j) → y j = x j) := by
            constructor
            · intro h k hk
              have h' := h (σ.symm k) fun ⟨i, hi⟩ => hk ⟨i, by
                change σ (A i) = k; rw [hi, Equiv.apply_symm_apply]⟩
              simpa [wirePerm_apply] using h'
            · intro h j hj
              exact h (σ j) fun ⟨i, hi⟩ => hj ⟨i, σ.injective hi⟩
          by_cases hc : ∀ j : Fin W, (¬∃ i, (A.trans σ.toEmbedding) i = j) → y j = x j
          · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; rfl
          · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

/-- Stride-2 wire embedding `i ↦ o + 2 * i` from `Fin L` into `Fin W`. -/
@[expose] def stride2Emb (o L W : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W) : Fin L ↪ Fin W where
  toFun i := ⟨o + 2 * i.val, hW i⟩
  inj' a b h := Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega)

@[simp] theorem stride2Emb_val (o L W : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W) (i : Fin L) :
    (stride2Emb o L W hW i : ℕ) = o + 2 * i.val := by
  rfl

/-- Lift a single `LineGate L` onto stride-2 wires `o + 2 * i` in depth `≤ 3`, touching only wires
in `[o + 2*q, o + 2*(q + 1)]`. -/
noncomputable def LineGate.liftStride2 {L W : ℕ} (o : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W) :
    LineGate L → LineCircuit W
  | .single q U => [LineLayer.singleton (.single ⟨o + 2 * q.val, hW q⟩ U)]
  | .adj q hq U =>
      have h1 : o + 2 * q.val + 1 < W := by
        have := hW ⟨q.val + 1, hq⟩; dsimp only at this; omega
      have h2 : o + 2 * q.val + 2 < W := by
        have := hW ⟨q.val + 1, hq⟩; dsimp only at this; omega
      let sw : LineLayer W := LineLayer.singleton (.adj ⟨o + 2 * q.val, hW q⟩ h1 swapGate)
      let mid : LineLayer W := LineLayer.singleton (.adj ⟨o + 2 * q.val + 1, h1⟩ h2 U)
      [sw, mid, sw]

theorem LineGate.depth_liftStride2_le {L W : ℕ} (o : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W)
    (g : LineGate L) : (g.liftStride2 o hW).depth ≤ 3 := by
  cases g <;> simp [liftStride2, LineCircuit.depth_cons, LineCircuit.depth_nil]

private theorem LineGate.mem_support_liftStride2 {L W : ℕ} (o : ℕ)
    (hW : ∀ i : Fin L, o + 2 * i.val < W) (g : LineGate L) (j : Fin W) :
    j ∈ (g.liftStride2 o hW).support →
      ∃ q ∈ g.support, o + 2 * q.val ≤ j.val ∧ j.val ≤ o + 2 * q.val + 1 ∧
        (j.val = o + 2 * q.val ∨ ∃ q' ∈ g.support, q'.val = q.val + 1) := by
  cases g with
  | single q U =>
    intro hj
    simp only [liftStride2, LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
      LineLayer.support_singleton, LineGate.support_single, Finset.mem_singleton] at hj
    exact ⟨q, Finset.mem_singleton_self q, by rw [hj],
      by rw [hj]; dsimp only; omega, Or.inl (by rw [hj])⟩
  | adj q hq U =>
    intro hj
    simp only [liftStride2, LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
      Finset.mem_union, LineLayer.support_singleton, LineGate.support_adj, Finset.mem_insert,
      Finset.mem_singleton] at hj
    rcases hj with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · exact ⟨q, Finset.mem_insert_self _ _, by dsimp only; omega, by dsimp only; omega,
        Or.inl rfl⟩
    · exact ⟨q, Finset.mem_insert_self _ _, by dsimp only; omega, by dsimp only; omega,
        Or.inr ⟨⟨q.val + 1, hq⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩⟩
    · exact ⟨q, Finset.mem_insert_self _ _, by dsimp only; omega, by dsimp only; omega,
        Or.inr ⟨⟨q.val + 1, hq⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩⟩
    · exact ⟨⟨q.val + 1, hq⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        by dsimp only; omega, by dsimp only; omega, Or.inl (by dsimp only; omega)⟩
    · exact ⟨q, Finset.mem_insert_self _ _, by dsimp only; omega, by dsimp only; omega,
        Or.inl rfl⟩
    · exact ⟨q, Finset.mem_insert_self _ _, by dsimp only; omega, by dsimp only; omega,
        Or.inr ⟨⟨q.val + 1, hq⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩⟩

theorem LineGate.support_liftStride2_bounds {L W : ℕ} (o : ℕ)
    (hW : ∀ i : Fin L, o + 2 * i.val < W) (g : LineGate L) (j : Fin W)
    (hj : j ∈ (g.liftStride2 o hW).support) :
    o ≤ j.val ∧ j.val ≤ o + 2 * (L - 1) := by
  obtain ⟨q, _, hlo, hhi, hor⟩ := mem_support_liftStride2 o hW g j hj
  have hqlt := q.isLt
  rcases hor with heq | ⟨q', _, hq'⟩
  · omega
  · have hq'lt := q'.isLt
    omega

theorem LineGate.disjoint_liftStride2 {L W : ℕ} (o : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W)
    {g₁ g₂ : LineGate L} (hdisj : Disjoint g₁.support g₂.support) :
    Disjoint (g₁.liftStride2 o hW).support (g₂.liftStride2 o hW).support := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  obtain ⟨q₁, hq1, hlo1, hhi1, _⟩ := mem_support_liftStride2 o hW g₁ j hj1
  obtain ⟨q₂, hq2, hlo2, hhi2, _⟩ := mem_support_liftStride2 o hW g₂ j hj2
  have heq : q₁ = q₂ := Fin.ext (by omega)
  subst heq
  exact Finset.disjoint_left.mp hdisj hq1 hq2

theorem LineGate.matrix_liftStride2 {L W : ℕ} (o : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W)
    (g : LineGate L) :
    (g.liftStride2 o hW).matrix =
      (g.toPlacedGate.mapWires (stride2Emb o L W hW)).matrix := by
  cases g with
  | single q U =>
    simp only [liftStride2, LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul,
      LineLayer.matrix_singleton, PlacedGate.mapWires, LineGate.toPlacedGate_single]
    congr 1
  | adj q hq U =>
    have h1 : o + 2 * q.val + 1 < W := by
      have := hW ⟨q.val + 1, hq⟩; dsimp only at this; omega
    have h2 : o + 2 * q.val + 2 < W := by
      have := hW ⟨q.val + 1, hq⟩; dsimp only at this; omega
    let p : Fin W := ⟨o + 2 * q.val, hW q⟩
    let p1 : Fin W := ⟨o + 2 * q.val + 1, h1⟩
    let σ : Equiv.Perm (Fin W) := Equiv.swap p p1
    have hsw : (LineGate.adj p h1 swapGate).toPlacedGate.matrix = permUnitary (wirePerm σ) :=
      placed_swap_matrix p h1
    have hstar : star (permUnitary (wirePerm σ)) = permUnitary (wirePerm σ) := by
      rw [permUnitary_wirePerm_symm, Equiv.symm_swap]
    simp only [liftStride2, LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul,
      LineLayer.matrix_singleton]
    change (LineGate.adj p h1 swapGate).toPlacedGate.matrix *
        (LineGate.adj p1 h2 U).toPlacedGate.matrix *
        (LineGate.adj p h1 swapGate).toPlacedGate.matrix = _
    rw [hsw]
    have hrew : permUnitary (wirePerm σ) * (LineGate.adj p1 h2 U).toPlacedGate.matrix *
        permUnitary (wirePerm σ) =
        star (permUnitary (wirePerm σ)) * place (LineGate.adjEmb p1 h2) U *
          permUnitary (wirePerm σ) := by
      rw [hstar]; rfl
    rw [hrew, conj_permUnitary_place]
    change place ((LineGate.adjEmb p1 h2).trans σ.toEmbedding) U =
      place ((LineGate.adjEmb q hq).trans (stride2Emb o L W hW)) U
    congr 2
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · change σ (LineGate.adjEmb p1 h2 0) = stride2Emb o L W hW (LineGate.adjEmb q hq 0)
      rw [LineGate.adjEmb_zero, LineGate.adjEmb_zero]
      apply Fin.ext
      change (Equiv.swap p p1 p1).val = (stride2Emb o L W hW q).val
      rw [Equiv.swap_apply_right, stride2Emb_val]
    · change σ (LineGate.adjEmb p1 h2 1) = stride2Emb o L W hW (LineGate.adjEmb q hq 1)
      rw [LineGate.adjEmb_one, LineGate.adjEmb_one]
      have hne0 : (⟨o + 2 * q.val + 2, h2⟩ : Fin W) ≠ p := by
        intro h; have hv := congrArg Fin.val h; dsimp only [p] at hv; omega
      have hne1 : (⟨o + 2 * q.val + 2, h2⟩ : Fin W) ≠ p1 := by
        intro h; have hv := congrArg Fin.val h; dsimp only [p1] at hv; omega
      have hsw2 : σ ⟨o + 2 * q.val + 2, h2⟩ = ⟨o + 2 * q.val + 2, h2⟩ :=
        Equiv.swap_apply_of_ne_of_ne hne0 hne1
      change σ ⟨o + 2 * q.val + 2, h2⟩ = stride2Emb o L W hW ⟨q.val + 1, hq⟩
      rw [hsw2]
      apply Fin.ext
      dsimp only
      rw [stride2Emb_val]
      dsimp only; omega

/-- Lift an entire depth-1 `LineLayer L` onto stride-2 wires in depth `≤ 3`. -/
noncomputable def LineLayer.liftStride2 {L W : ℕ} (o : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W)
    (layer : LineLayer L) : LineCircuit W :=
  LineCircuit.mergeList (layer.gates.map (LineGate.liftStride2 o hW)) (by
    rw [List.pairwise_map]
    exact layer.pairwise_disjoint.imp fun h => LineGate.disjoint_liftStride2 o hW h)

theorem LineLayer.depth_liftStride2_le {L W : ℕ} (o : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W)
    (layer : LineLayer L) : (layer.liftStride2 o hW).depth ≤ 3 := by
  refine LineCircuit.depth_mergeList_le _ _ 3 ?_
  intro C hC
  rw [List.mem_map] at hC
  obtain ⟨g, _, rfl⟩ := hC
  exact LineGate.depth_liftStride2_le o hW g

theorem LineLayer.matrix_liftStride2 {L W : ℕ} (o : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W)
    (layer : LineLayer L) :
    (layer.liftStride2 o hW).matrix =
      Circuit.matrix (Circuit.mapWires (stride2Emb o L W hW) layer.toCircuit) := by
  rcases layer with ⟨gs, hpd⟩
  induction gs with
  | nil =>
    rw [LineLayer.liftStride2, LineCircuit.matrix_mergeList, LineLayer.toCircuit_mk_nil]
    simp [Circuit.mapWires]
  | cons g gs ih =>
    have hcons := List.pairwise_cons.mp hpd
    have h1 := LineLayer.toCircuit_mk_cons g gs hpd
    rw [LineLayer.liftStride2, LineCircuit.matrix_mergeList]
    simp only [List.map_cons, List.foldr_cons]
    have htail : (gs.map (LineGate.liftStride2 o hW)).foldr
          (fun C acc => acc * C.matrix) 1 =
        ((⟨gs, hcons.2⟩ : LineLayer L).liftStride2 o hW).matrix := by
      rw [LineLayer.liftStride2, LineCircuit.matrix_mergeList]
    rw [htail, ih hcons.2, LineGate.matrix_liftStride2, h1, Circuit.mapWires_cons,
      Circuit.matrix_cons]

theorem LineLayer.support_liftStride2_bounds {L W : ℕ} (o : ℕ)
    (hW : ∀ i : Fin L, o + 2 * i.val < W) (layer : LineLayer L) (j : Fin W)
    (hj : j ∈ (layer.liftStride2 o hW).support) :
    o ≤ j.val ∧ j.val ≤ o + 2 * (L - 1) := by
  rw [LineLayer.liftStride2, LineCircuit.support_mergeList] at hj
  have hmem : ∀ (Cs : List (LineCircuit W)),
      j ∈ Cs.foldr (fun C acc => C.support ∪ acc) ∅ → ∃ C ∈ Cs, j ∈ C.support := by
    intro Cs
    induction Cs with
    | nil => simp
    | cons C rest ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
      exact Or.imp_right ih
  obtain ⟨C, hC, hjC⟩ := hmem _ hj
  rw [List.mem_map] at hC
  obtain ⟨g, _, rfl⟩ := hC
  exact LineGate.support_liftStride2_bounds o hW g j hjC

/-- Lift a `LineCircuit L` onto stride-2 wires `o, o + 2, ..., o + 2*(L - 1)` in depth
`≤ 3 * C.depth`. -/
noncomputable def LineCircuit.liftStride2 {L W : ℕ} (o : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W)
    (C : LineCircuit L) : LineCircuit W :=
  (C.map (LineLayer.liftStride2 o hW)).flatten

theorem LineCircuit.depth_liftStride2_le {L W : ℕ} (o : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W)
    (C : LineCircuit L) : (C.liftStride2 o hW).depth ≤ 3 * C.depth := by
  induction C with
  | nil => simp [liftStride2, depth_nil]
  | cons layer rest ih =>
    simp only [liftStride2, List.map_cons, List.flatten_cons, depth_append, depth_cons]
    have h1 := LineLayer.depth_liftStride2_le o hW layer
    change (layer.liftStride2 o hW).depth + (LineCircuit.liftStride2 o hW rest).depth ≤
      3 * (1 + LineCircuit.depth rest)
    omega

theorem LineCircuit.matrix_liftStride2 {L W : ℕ} (o : ℕ) (hW : ∀ i : Fin L, o + 2 * i.val < W)
    (C : LineCircuit L) :
    (C.liftStride2 o hW).matrix =
      Circuit.matrix (Circuit.mapWires (stride2Emb o L W hW) C.toCircuit) := by
  have happ : ∀ c₁ c₂ : Circuit L,
      Circuit.mapWires (stride2Emb o L W hW) (c₁ ++ c₂) =
        Circuit.mapWires (stride2Emb o L W hW) c₁ ++
          Circuit.mapWires (stride2Emb o L W hW) c₂ := by
    intro c₁ c₂
    induction c₁ with
    | nil => rfl
    | cons g gs ih => simp [Circuit.mapWires_cons, ih]
  induction C with
  | nil =>
    rw [liftStride2, List.map_nil, List.flatten_nil, matrix_nil, toCircuit_nil]
    rfl
  | cons layer rest ih =>
    simp only [liftStride2, List.map_cons, List.flatten_cons, matrix_append]
    change (LineCircuit.liftStride2 o hW rest).matrix * (layer.liftStride2 o hW).matrix = _
    rw [ih, LineLayer.matrix_liftStride2, toCircuit_cons, happ, Circuit.matrix_append]

theorem LineCircuit.matrix_liftStride2_apply {L W : ℕ} (o : ℕ)
    (hW : ∀ i : Fin L, o + 2 * i.val < W) (C : LineCircuit L) (y x : Fin W → Bool) :
    ((C.liftStride2 o hW).matrix : Matrix _ _ ℂ) y x =
      if Cslib.Quantum.AgreeOff (stride2Emb o L W hW) y x then
        (C.matrix : Matrix _ _ ℂ) (y ∘ stride2Emb o L W hW) (x ∘ stride2Emb o L W hW)
      else 0 := by
  rw [matrix_liftStride2, Circuit.matrix_mapWires, matrix_eq_circuit_matrix]

theorem LineCircuit.support_liftStride2_bounds {L W : ℕ} (o : ℕ)
    (hW : ∀ i : Fin L, o + 2 * i.val < W) (C : LineCircuit L) (j : Fin W)
    (hj : j ∈ (C.liftStride2 o hW).support) :
    o ≤ j.val ∧ j.val ≤ o + 2 * (L - 1) := by
  induction C with
  | nil => simp [liftStride2, support_nil] at hj
  | cons layer rest ih =>
    simp only [liftStride2, List.map_cons, List.flatten_cons, support_append,
      Finset.mem_union] at hj
    rcases hj with h1 | h2
    · exact LineLayer.support_liftStride2_bounds o hW layer j h1
    · exact ih h2

end Papers.arxiv_2504_20832
