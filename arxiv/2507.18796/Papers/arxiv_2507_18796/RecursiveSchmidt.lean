module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18796.DesignsAndCircuits
public import Papers.arxiv_2507_18796.QuantumDefs
public import Papers.arxiv_2507_18796.Schmidt
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Schmidt rank of 1D local `QNC` circuits and Recursive Schmidt Decomposition

This module proves Lemma `lma:SD` (`schmidtRank_local1D_le`) and Lemma `lma:RSD`
(`exists_recursiveSchmidtDecomp`) for 1-dimensional geometrically local `QNC` circuits.

## Main definitions

* `Papers.arxiv_2507_18796.leftCut`, `Papers.arxiv_2507_18796.cutState`: bipartition of an
  `n`-qubit state into the first `k` qubits and the remaining `n - k` qubits.
* `Papers.arxiv_2507_18796.RecursiveSchmidtDecomp`: tree-structured `t`-block Recursive Schmidt
  Decomposition (`eq:RSD`).

## Main results

* `Papers.arxiv_2507_18796.schmidtRank_local1D_le`: Lemma `lma:SD`.
* `Papers.arxiv_2507_18796.exists_recursiveSchmidtDecomp`: Lemma `lma:RSD`.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Lemma `lma:SD`: Schmidt rank of 1-dimensional geometrically local `QNC` circuits -/

/-- The subset `{0, …, k - 1}` of the first `k` qubits in `Fin n`. -/
def leftCut (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < k

/-- Reindex an `n`-qubit state across the cut separating the first `k` qubits (`leftCut n k`) from
the remaining qubits. -/
noncomputable def cutState (n k : ℕ) (ψ : Cslib.Quantum.Qubits n) :
    EuclideanSpace ℂ
      (({i : Fin n // i ∈ leftCut n k} → Bool) × ({i : Fin n // i ∉ leftCut n k} → Bool)) :=
  WithLp.toLp 2 fun p => ψ.ofLp ((qubitSplitEquiv (leftCut n k)).symm p)

private theorem schmidtRank_apply_one_side {n k : ℕ} (g : Cslib.Quantum.PlacedGate n)
    (ψ : Cslib.Quantum.Qubits n)
    (hside : (∀ i, g.wires i ∈ leftCut n k) ∨ (∀ i, g.wires i ∉ leftCut n k)) :
    schmidtRank (cutState n k (g.eval ψ)) ≤ schmidtRank (cutState n k ψ) := by
  let e := qubitSplitEquiv (leftCut n k)
  obtain ⟨α, v, w, hsd, -⟩ := exists_schmidtDecomp (cutState n k ψ)
  obtain ⟨hdec, -, -, -⟩ := (isSchmidtDecomp_iff _ _ _ _ _).mp hsd
  rw [isTensorProductDecomp_iff] at hdec
  have hψ_exp : ∀ y : Fin n → Bool,
      ψ.ofLp y = ∑ r : Fin (schmidtRank (cutState n k ψ)),
        α r * (v r).ofLp (e y).1 * (w r).ofLp (e y).2 := fun y => by
    have hy := congrArg (fun z => z.ofLp (e y)) hdec
    simpa [cutState, e, WithLp.ofLp_sum, Finset.sum_apply, Cslib.Quantum.prodState_apply,
      mul_assoc] using hy
  rcases hside with hL | hR
  · -- Gate acts purely on the left side `leftCut n k`.
    let U : Matrix ({i : Fin n // i ∈ leftCut n k} → Bool)
        ({i : Fin n // i ∈ leftCut n k} → Bool) ℂ :=
      Matrix.of fun a₁ a₂ =>
        if ∀ j : {i : Fin n // i ∈ leftCut n k}, (¬ ∃ i, g.wires i = j.1) → a₁ j = a₂ j then
          (g.gate : Matrix _ _ ℂ) (fun i => a₁ ⟨g.wires i, hL i⟩) (fun i => a₂ ⟨g.wires i, hL i⟩)
        else 0
    let v' : Fin (schmidtRank (cutState n k ψ)) →
        EuclideanSpace ℂ ({i : Fin n // i ∈ leftCut n k} → Bool) :=
      fun r => WithLp.toLp 2 (U *ᵥ (v r).ofLp)
    refine schmidtRank_le_of_isTensorProductDecomp (α := α) (v := v') (w := w) ?_
    rw [isTensorProductDecomp_iff]
    ext ⟨a, b⟩
    simp only [cutState, Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply,
      Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Cslib.Quantum.prodState_apply, v']
    change ∑ y : Fin n → Bool, (g.matrix : Matrix _ _ ℂ) (e.symm (a, b)) y * ψ.ofLp y =
      ∑ r : Fin (schmidtRank (cutState n k ψ)),
        α r * ((∑ a', U a a' * (v r).ofLp a') * (w r).ofLp b)
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    have hgate : ∀ a' b',
        (g.matrix : Matrix _ _ ℂ) (e.symm (a, b)) (e.symm (a', b')) =
          if b = b' then U a a' else 0 := fun a' b' => by
      rw [Cslib.Quantum.PlacedGate.matrix_apply]
      have hcond : (∀ j : Fin n, (¬ ∃ i, g.wires i = j) →
            e.symm (a, b) j = e.symm (a', b') j) ↔
          b = b' ∧ ∀ j : {i : Fin n // i ∈ leftCut n k},
            (¬ ∃ i, g.wires i = j.1) → a j = a' j := by
        constructor
        · intro h
          refine ⟨funext fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ hnot => ?_⟩
          · have hnot : ¬ ∃ i, g.wires i = j := fun ⟨i, hi⟩ => hj (hi ▸ hL i)
            have := h j hnot
            rwa [qubitSplitEquiv_symm_apply_of_notMem _ a b hj,
              qubitSplitEquiv_symm_apply_of_notMem _ a' b' hj] at this
          · have := h j hnot
            rwa [qubitSplitEquiv_symm_apply_of_mem _ a b hj,
              qubitSplitEquiv_symm_apply_of_mem _ a' b' hj] at this
        · rintro ⟨rfl, hA⟩ j hnot
          by_cases hj : j ∈ leftCut n k
          · have := hA ⟨j, hj⟩ hnot
            simpa [e, hj] using this
          · simp [e, hj]
      by_cases hb : b = b'
      · subst hb
        simp only [U, Matrix.of_apply, ↓reduceIte]
        have hiff : (∀ j : Fin n, (¬ ∃ i, g.wires i = j) →
              e.symm (a, b) j = e.symm (a', b) j) ↔
            ∀ j : {i : Fin n // i ∈ leftCut n k}, (¬ ∃ i, g.wires i = j.1) → a j = a' j := by
          simpa using hcond
        rw [if_congr hiff rfl rfl]
        split_ifs with hA
        · have h1 : e.symm (a, b) ∘ g.wires = fun i => a ⟨g.wires i, hL i⟩ :=
            funext fun i => by simp [e, hL i]
          have h2 : e.symm (a', b) ∘ g.wires = fun i => a' ⟨g.wires i, hL i⟩ :=
            funext fun i => by simp [e, hL i]
          rw [h1, h2]
        · rfl
      · have hfalse : ¬ ∀ j : Fin n, (¬ ∃ i, g.wires i = j) →
            e.symm (a, b) j = e.symm (a', b') j := fun h => hb (hcond.mp h).1
        rw [ite_eq_right hfalse, ite_eq_right hb]
    simp_rw [hgate, hψ_exp, Equiv.apply_symm_apply]
    have hcol_b : ∀ a', ∑ b', (if b = b' then U a a' else 0) *
        ∑ r, α r * (v r).ofLp a' * (w r).ofLp b' =
        U a a' * ∑ r, α r * (v r).ofLp a' * (w r).ofLp b := fun a' => by
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcol_b, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => by ring
  · -- Gate acts purely on the right side `(leftCut n k)ᶜ`.
    let V : Matrix ({i : Fin n // i ∉ leftCut n k} → Bool)
        ({i : Fin n // i ∉ leftCut n k} → Bool) ℂ :=
      Matrix.of fun b₁ b₂ =>
        if ∀ j : {i : Fin n // i ∉ leftCut n k}, (¬ ∃ i, g.wires i = j.1) → b₁ j = b₂ j then
          (g.gate : Matrix _ _ ℂ) (fun i => b₁ ⟨g.wires i, hR i⟩) (fun i => b₂ ⟨g.wires i, hR i⟩)
        else 0
    let w' : Fin (schmidtRank (cutState n k ψ)) →
        EuclideanSpace ℂ ({i : Fin n // i ∉ leftCut n k} → Bool) :=
      fun r => WithLp.toLp 2 (V *ᵥ (w r).ofLp)
    refine schmidtRank_le_of_isTensorProductDecomp (α := α) (v := v) (w := w') ?_
    rw [isTensorProductDecomp_iff]
    ext ⟨a, b⟩
    simp only [cutState, Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply,
      Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Cslib.Quantum.prodState_apply, w']
    change ∑ y : Fin n → Bool, (g.matrix : Matrix _ _ ℂ) (e.symm (a, b)) y * ψ.ofLp y =
      ∑ r : Fin (schmidtRank (cutState n k ψ)),
        α r * ((v r).ofLp a * ∑ b', V b b' * (w r).ofLp b')
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    have hgate : ∀ a' b',
        (g.matrix : Matrix _ _ ℂ) (e.symm (a, b)) (e.symm (a', b')) =
          if a = a' then V b b' else 0 := fun a' b' => by
      rw [Cslib.Quantum.PlacedGate.matrix_apply]
      have hcond : (∀ j : Fin n, (¬ ∃ i, g.wires i = j) →
            e.symm (a, b) j = e.symm (a', b') j) ↔
          a = a' ∧ ∀ j : {i : Fin n // i ∉ leftCut n k},
            (¬ ∃ i, g.wires i = j.1) → b j = b' j := by
        constructor
        · intro h
          refine ⟨funext fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ hnot => ?_⟩
          · have hnot : ¬ ∃ i, g.wires i = j := fun ⟨i, hi⟩ => hR i (hi.symm ▸ hj)
            have := h j hnot
            rwa [qubitSplitEquiv_symm_apply_of_mem _ a b hj,
              qubitSplitEquiv_symm_apply_of_mem _ a' b' hj] at this
          · have := h j hnot
            rwa [qubitSplitEquiv_symm_apply_of_notMem _ a b hj,
              qubitSplitEquiv_symm_apply_of_notMem _ a' b' hj] at this
        · rintro ⟨rfl, hB⟩ j hnot
          by_cases hj : j ∈ leftCut n k
          · simp [e, hj]
          · have := hB ⟨j, hj⟩ hnot
            simpa [e, hj] using this
      by_cases ha : a = a'
      · subst ha
        simp only [V, Matrix.of_apply, ↓reduceIte]
        have hiff : (∀ j : Fin n, (¬ ∃ i, g.wires i = j) →
              e.symm (a, b) j = e.symm (a, b') j) ↔
            ∀ j : {i : Fin n // i ∉ leftCut n k}, (¬ ∃ i, g.wires i = j.1) → b j = b' j := by
          simpa using hcond
        rw [if_congr hiff rfl rfl]
        split_ifs with hB
        · have h1 : e.symm (a, b) ∘ g.wires = fun i => b ⟨g.wires i, hR i⟩ :=
            funext fun i => by simp [e, hR i]
          have h2 : e.symm (a, b') ∘ g.wires = fun i => b' ⟨g.wires i, hR i⟩ :=
            funext fun i => by simp [e, hR i]
          rw [h1, h2]
        · rfl
      · have hfalse : ¬ ∀ j : Fin n, (¬ ∃ i, g.wires i = j) →
            e.symm (a, b) j = e.symm (a', b') j := fun h => ha (hcond.mp h).1
        rw [ite_eq_right hfalse, ite_eq_right ha]
    simp_rw [hgate, hψ_exp, Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun b' _ => by ring
    · intro a' _ ha'; simp [Ne.symm ha']
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem schmidtRank_apply_crossing_gate {n k : ℕ} (g : Cslib.Quantum.PlacedGate n)
    (harity : g.arity ≤ 2) (ψ : Cslib.Quantum.Qubits n) :
    schmidtRank (cutState n k (g.eval ψ)) ≤ 4 * schmidtRank (cutState n k ψ) := by
  set S := leftCut n k
  let e := qubitSplitEquiv S
  by_cases hside : (∀ i, g.wires i ∈ S) ∨ (∀ i, g.wires i ∉ S)
  · exact (schmidtRank_apply_one_side g ψ hside).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  · push Not at hside
    obtain ⟨⟨iR, hiR⟩, ⟨iL, hiL⟩⟩ := hside
    have har2 : g.arity = 2 := by
      have hne : iL ≠ iR := fun h => hiR (h ▸ hiL)
      have hcard : 2 ≤ g.arity := Nat.succ_le_of_lt (by
        have := Finset.one_lt_card.mpr ⟨iL, Finset.mem_univ _, iR, Finset.mem_univ _, hne⟩
        simpa using this)
      omega
    -- Any wire index equals either `iL` or `iR`, and `g.wires iL ∈ S`, `g.wires iR ∉ S`.
    have hi_cases : ∀ i : Fin g.arity, i = iL ∨ i = iR := fun i => by
      have hne : iL ≠ iR := fun h => hiR (h ▸ hiL)
      omega
    let wL : {j : Fin n // j ∈ S} := ⟨g.wires iL, hiL⟩
    let wR : {j : Fin n // j ∉ S} := ⟨g.wires iR, hiR⟩
    obtain ⟨α, v, w, hsd, -⟩ := exists_schmidtDecomp (cutState n k ψ)
    obtain ⟨hdec, -, -, -⟩ := (isSchmidtDecomp_iff _ _ _ _ _).mp hsd
    rw [isTensorProductDecomp_iff] at hdec
    have hψ_exp : ∀ y : Fin n → Bool,
        ψ.ofLp y = ∑ r : Fin (schmidtRank (cutState n k ψ)),
          α r * (v r).ofLp (e y).1 * (w r).ofLp (e y).2 := fun y => by
      have hy := congrArg (fun z => z.ofLp (e y)) hdec
      simpa [cutState, e, S, WithLp.ofLp_sum, Finset.sum_apply, Cslib.Quantum.prodState_apply,
        mul_assoc] using hy
    -- Decompose the 2-qubit gate `g.gate` over the 4 pairs `(b₁, b₂) : Bool × Bool` for wire `iL`.
    let bitsOf (cL cR : Bool) : Fin g.arity → Bool := fun i => if i = iL then cL else cR
    let AL (b₁ b₂ : Bool) :
        Matrix ({j : Fin n // j ∈ S} → Bool) ({j : Fin n // j ∈ S} → Bool) ℂ :=
      Matrix.of fun a₁ a₂ =>
        if a₁ wL = b₁ ∧ a₂ wL = b₂ ∧ (∀ j, j ≠ wL → a₁ j = a₂ j) then 1 else 0
    let BR (b₁ b₂ : Bool) :
        Matrix ({j : Fin n // j ∉ S} → Bool) ({j : Fin n // j ∉ S} → Bool) ℂ :=
      Matrix.of fun c₁ c₂ =>
        if ∀ j, j ≠ wR → c₁ j = c₂ j then
          (g.gate : Matrix _ _ ℂ) (bitsOf b₁ (c₁ wR)) (bitsOf b₂ (c₂ wR))
        else 0
    have hgate_decomp : ∀ a a' c c',
        (g.matrix : Matrix _ _ ℂ) (e.symm (a, c)) (e.symm (a', c')) =
          ∑ p : Bool × Bool, AL p.1 p.2 a a' * BR p.1 p.2 c c' := fun a a' c c' => by
      rw [Cslib.Quantum.PlacedGate.matrix_apply]
      rw [Finset.sum_eq_single (a wL, a' wL)]
      · have hcond : (∀ j : Fin n, (¬ ∃ i, g.wires i = j) →
              e.symm (a, c) j = e.symm (a', c') j) ↔
            (∀ j, j ≠ wL → a j = a' j) ∧ (∀ j, j ≠ wR → c j = c' j) := by
          constructor
          · intro h
            refine ⟨fun ⟨j, hj⟩ hjne => ?_, fun ⟨j, hj⟩ hjne => ?_⟩
            · have hnot : ¬ ∃ i, g.wires i = j := by
                rintro ⟨i, hi⟩
                rcases hi_cases i with rfl | rfl
                · exact hjne (Subtype.ext hi.symm)
                · exact hiR (hi.symm ▸ hj)
              simpa [e, hj] using h j hnot
            · have hnot : ¬ ∃ i, g.wires i = j := by
                rintro ⟨i, hi⟩
                rcases hi_cases i with rfl | rfl
                · exact hj (hi ▸ hiL)
                · exact hjne (Subtype.ext hi.symm)
              simpa [e, hj] using h j hnot
          · rintro ⟨hA, hC⟩ j hnot
            by_cases hj : j ∈ S
            · have hjne : (⟨j, hj⟩ : {x // x ∈ S}) ≠ wL := fun heq =>
                hnot ⟨iL, (congrArg Subtype.val heq).symm⟩
              simpa [e, hj] using hA ⟨j, hj⟩ hjne
            · have hjne : (⟨j, hj⟩ : {x // x ∉ S}) ≠ wR := fun heq =>
                hnot ⟨iR, (congrArg Subtype.val heq).symm⟩
              simpa [e, hj] using hC ⟨j, hj⟩ hjne
        have hneRL : iR ≠ iL := fun h => hiR (h ▸ hiL)
        have hbits1 : (e.symm (a, c)) ∘ g.wires = bitsOf (a wL) (c wR) := by
          funext i
          rcases hi_cases i with rfl | rfl
          · simp [bitsOf, e, wL, hiL]
          · simp [bitsOf, hneRL, e, wR, hiR]
        have hbits2 : (e.symm (a', c')) ∘ g.wires = bitsOf (a' wL) (c' wR) := by
          funext i
          rcases hi_cases i with rfl | rfl
          · simp [bitsOf, e, wL, hiL]
          · simp [bitsOf, hneRL, e, wR, hiR]
        rw [if_congr hcond (by rw [hbits1, hbits2]) rfl]
        simp only [AL, BR, Matrix.of_apply]
        split_ifs <;> simp_all
      · rintro ⟨b₁, b₂⟩ _ hp
        have hnot : ¬ (a wL = b₁ ∧ a' wL = b₂ ∧ ∀ j, j ≠ wL → a j = a' j) :=
          fun ⟨h1, h2, _⟩ => hp (Prod.ext h1.symm h2.symm)
        have hAL0 : AL b₁ b₂ a a' = 0 := by
          simp only [AL, Matrix.of_apply]
          exact ite_eq_right hnot
        rw [hAL0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Assemble a tensor product decomposition indexed by `(Bool × Bool) × Fin r`.
    let R := schmidtRank (cutState n k ψ)
    let idxEquiv : (Bool × Bool) × Fin R ≃ Fin (4 * R) :=
      (Equiv.prodCongr (Fintype.equivFinOfCardEq (by decide : Fintype.card (Bool × Bool) = 4))
        (Equiv.refl (Fin R))).trans finProdFinEquiv
    let α' : Fin (4 * R) → ℂ := fun idx => α (idxEquiv.symm idx).2
    let v' : Fin (4 * R) → EuclideanSpace ℂ ({j : Fin n // j ∈ S} → Bool) := fun idx =>
      let p := (idxEquiv.symm idx).1
      WithLp.toLp 2 (AL p.1 p.2 *ᵥ (v (idxEquiv.symm idx).2).ofLp)
    let w' : Fin (4 * R) → EuclideanSpace ℂ ({j : Fin n // j ∉ S} → Bool) := fun idx =>
      let p := (idxEquiv.symm idx).1
      WithLp.toLp 2 (BR p.1 p.2 *ᵥ (w (idxEquiv.symm idx).2).ofLp)
    refine schmidtRank_le_of_isTensorProductDecomp (α := α') (v := v') (w := w') ?_
    rw [isTensorProductDecomp_iff]
    ext ⟨a, c⟩
    simp only [cutState, Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply,
      Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Cslib.Quantum.prodState_apply]
    change ∑ y : Fin n → Bool, (g.matrix : Matrix _ _ ℂ) (e.symm (a, c)) y * ψ.ofLp y =
      ∑ idx : Fin (4 * R), α' idx * ((v' idx).ofLp a * (w' idx).ofLp c)
    rw [← idxEquiv.sum_comp]
    simp only [α', v', w', Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      rw [← e.symm.sum_comp]
      simp only [Fintype.sum_prod_type]
      tactic =>
        simp_rw [hgate_decomp, hψ_exp, Equiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum]
    -- Rearrange finite sums cleanly via `Finset.sum_comm`.
    calc
      ∑ a', ∑ c', ∑ p : Bool × Bool, ∑ r : Fin R,
          AL p.1 p.2 a a' * BR p.1 p.2 c c' * (α r * (v r).ofLp a' * (w r).ofLp c')
          = ∑ a', ∑ p : Bool × Bool, ∑ c', ∑ r : Fin R,
              AL p.1 p.2 a a' * BR p.1 p.2 c c' * (α r * (v r).ofLp a' * (w r).ofLp c') :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Bool × Bool, ∑ a', ∑ c', ∑ r : Fin R,
            AL p.1 p.2 a a' * BR p.1 p.2 c c' * (α r * (v r).ofLp a' * (w r).ofLp c') :=
        Finset.sum_comm
      _ = ∑ p : Bool × Bool, ∑ a', ∑ r : Fin R, ∑ c',
            AL p.1 p.2 a a' * BR p.1 p.2 c c' * (α r * (v r).ofLp a' * (w r).ofLp c') :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Bool × Bool, ∑ r : Fin R, ∑ a', ∑ c',
            AL p.1 p.2 a a' * BR p.1 p.2 c c' * (α r * (v r).ofLp a' * (w r).ofLp c') :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Bool × Bool, ∑ r : Fin R,
            α r * ((∑ a', AL p.1 p.2 a a' * (v r).ofLp a') *
              (∑ c', BR p.1 p.2 c c' * (w r).ofLp c')) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => by ring

private theorem schmidtRank_layer_local1D_le {n k : ℕ} (L : QGateLayer n)
    (hloc : ∀ g ∈ L.gates, ∀ i j, Int.natAbs ((g.wires i : ℤ) - (g.wires j : ℤ)) ≤ 1)
    (ψ : Cslib.Quantum.Qubits n) :
    schmidtRank (cutState n k (Cslib.Quantum.Circuit.eval L.gates ψ)) ≤
      4 * schmidtRank (cutState n k ψ) := by
  -- A 1D-local gate crossing `leftCut n k` must touch qubit `k - 1` (and `k`), so by pairwise
  -- wire disjointness at most one gate in `L.gates` crosses `leftCut n k`.
  have hcross_eq : ∀ g₁ ∈ L.gates, ∀ g₂ ∈ L.gates,
      (¬ ((∀ i, g₁.wires i ∈ leftCut n k) ∨ (∀ i, g₁.wires i ∉ leftCut n k))) →
      (¬ ((∀ i, g₂.wires i ∈ leftCut n k) ∨ (∀ i, g₂.wires i ∉ leftCut n k))) →
      ∃ i₁ i₂, g₁.wires i₁ = g₂.wires i₂ := by
    intro g₁ hg₁ g₂ hg₂ hc₁ hc₂
    push Not at hc₁ hc₂
    obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := hc₁
    obtain ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ := hc₂
    have h1 := hloc g₁ hg₁ a₁ b₁
    have h2 := hloc g₂ hg₂ a₂ b₂
    simp only [leftCut, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha₁ hb₁ ha₂ hb₂
    refine ⟨a₁, a₂, Fin.ext ?_⟩
    omega
  -- Prove by induction on any list of pairwise-disjoint 1D-local gates of arity `≤ 2`.
  suffices hgen : ∀ (gs : List (Cslib.Quantum.PlacedGate n))
      (har : ∀ g ∈ gs, g.arity ≤ 2)
      (hdisj : gs.Pairwise fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j)
      (hloc' : ∀ g ∈ gs, ∀ i j, Int.natAbs ((g.wires i : ℤ) - (g.wires j : ℤ)) ≤ 1)
      (φ : Cslib.Quantum.Qubits n),
      (∀ g ∈ gs, (∀ i, g.wires i ∈ leftCut n k) ∨ (∀ i, g.wires i ∉ leftCut n k)) →
        schmidtRank (cutState n k (Cslib.Quantum.Circuit.eval gs φ)) ≤
          schmidtRank (cutState n k φ) by
    -- Stronger induction tracking whether any crossing gate appears.
    have hmain : ∀ (gs : List (Cslib.Quantum.PlacedGate n))
        (_har : ∀ g ∈ gs, g.arity ≤ 2)
        (_hdisj : gs.Pairwise fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j)
        (_hloc' : ∀ g ∈ gs, ∀ i j, Int.natAbs ((g.wires i : ℤ) - (g.wires j : ℤ)) ≤ 1)
        (φ : Cslib.Quantum.Qubits n),
        schmidtRank (cutState n k (Cslib.Quantum.Circuit.eval gs φ)) ≤
          4 * schmidtRank (cutState n k φ) := by
      intro gs
      induction gs with
      | nil =>
        intro _ _ _ φ
        simp only [Cslib.Quantum.Circuit.eval_nil]
        exact Nat.le_mul_of_pos_left _ (by norm_num)
      | cons g gs ih =>
        intro har hdisj hloc' φ
        rw [Cslib.Quantum.Circuit.eval_cons]
        obtain ⟨hdisj_g, hdisj_gs⟩ := List.pairwise_cons.mp hdisj
        have har_g := har g List.mem_cons_self
        have har_gs := fun g' hg' => har g' (List.mem_cons_of_mem _ hg')
        have hloc_g := hloc' g List.mem_cons_self
        have hloc_gs := fun g' hg' => hloc' g' (List.mem_cons_of_mem _ hg')
        by_cases hside : (∀ i, g.wires i ∈ leftCut n k) ∨ (∀ i, g.wires i ∉ leftCut n k)
        · exact (ih har_gs hdisj_gs hloc_gs (g.eval φ)).trans
            (Nat.mul_le_mul_left 4 (schmidtRank_apply_one_side g φ hside))
        · have hall_gs : ∀ g' ∈ gs,
              (∀ i, g'.wires i ∈ leftCut n k) ∨ (∀ i, g'.wires i ∉ leftCut n k) := by
            intro g' hg'
            by_contra hside'
            push Not at hside hside'
            obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := hside
            obtain ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ := hside'
            have h1 := hloc_g a₁ b₁
            have h2 := hloc_gs g' hg' a₂ b₂
            simp only [leftCut, Finset.mem_filter, Finset.mem_univ, true_and,
              not_lt] at ha₁ hb₁ ha₂ hb₂
            exact hdisj_g g' hg' a₁ a₂ (Fin.ext (by omega))
          exact (hgen gs har_gs hdisj_gs hloc_gs (g.eval φ) hall_gs).trans
            (schmidtRank_apply_crossing_gate g har_g φ)
    exact hmain L.gates L.arity_le_two L.disjoint_wires hloc ψ
  · intro gs
    induction gs with
    | nil => intro _ _ _ φ _; simp
    | cons g gs ih =>
      intro har hdisj hloc' φ hall
      rw [Cslib.Quantum.Circuit.eval_cons]
      exact (ih (fun g' hg' => har g' (List.mem_cons_of_mem _ hg'))
        (List.pairwise_cons.mp hdisj).2
        (fun g' hg' => hloc' g' (List.mem_cons_of_mem _ hg')) (g.eval φ)
        (fun g' hg' => hall g' (List.mem_cons_of_mem _ hg'))).trans
        (schmidtRank_apply_one_side g φ (hall g List.mem_cons_self))

/-- **Lemma `lma:SD`**: for any 1-dimensional geometrically local `QNC` circuit `C` of depth `d`
on `n` qubits and any cut `k`, the Schmidt rank of `C |0^n⟩` across the first `k` qubits and the
remaining `n - k` qubits is at most `4 ^ d`. -/
theorem schmidtRank_local1D_le {n d : ℕ} (C : LayeredQNC n d) (hloc : C.IsLocal1D) (k : ℕ) :
    schmidtRank (cutState n k (Cslib.Quantum.unitaryEquiv C.unitary (ketZero n))) ≤ 4 ^ d := by
  induction d with
  | zero =>
    rw [LayeredQNC.unitary_zero, Cslib.Quantum.unitaryEquiv_one, pow_zero]
    let z0 := qubitSplitEquiv (leftCut n k) (bitZero n)
    let v : Fin 1 → EuclideanSpace ℂ ({i : Fin n // i ∈ leftCut n k} → Bool) :=
      fun _ => Cslib.Quantum.ket z0.1
    let w : Fin 1 → EuclideanSpace ℂ ({i : Fin n // i ∉ leftCut n k} → Bool) :=
      fun _ => Cslib.Quantum.ket z0.2
    refine schmidtRank_le_of_isTensorProductDecomp (α := fun _ => 1) (v := v) (w := w) ?_
    rw [isTensorProductDecomp_iff]
    ext ⟨a, b⟩
    simp only [cutState, ketZero_apply, Cslib.Quantum.ket_apply, one_smul, Fin.sum_univ_one,
      Cslib.Quantum.prodState_apply, v, w]
    have hiff : (qubitSplitEquiv (leftCut n k)).symm (a, b) = bitZero n ↔
        a = z0.1 ∧ b = z0.2 := by
      rw [Equiv.symm_apply_eq, Prod.ext_iff]
    rw [if_congr hiff rfl rfl]
    by_cases ha : a = z0.1 <;> by_cases hb : b = z0.2 <;> simp [ha, hb]
  | succ d ih =>
    let C' : LayeredQNC n d := fun l => C l.castSucc
    have hloc' : C'.IsLocal1D := (LayeredQNC.isLocal1D_iff C').mpr fun l g hg i j =>
      (LayeredQNC.isLocal1D_iff C).mp hloc l.castSucc g hg i j
    have hflat : C.toCircuit = C'.toCircuit ++ (C (Fin.last d)).gates :=
      LayeredQNC.toCircuit_succ C
    have heval : Cslib.Quantum.unitaryEquiv C.unitary (ketZero n) =
        Cslib.Quantum.Circuit.eval (C (Fin.last d)).gates
          (Cslib.Quantum.unitaryEquiv C'.unitary (ketZero n)) := by
      rw [LayeredQNC.unitary_eq, LayeredQNC.unitary_eq]
      change Cslib.Quantum.Circuit.eval C.toCircuit (ketZero n) =
        Cslib.Quantum.Circuit.eval (C (Fin.last d)).gates
          (Cslib.Quantum.Circuit.eval C'.toCircuit (ketZero n))
      rw [hflat, Cslib.Quantum.Circuit.eval_append]
    rw [heval, pow_succ']
    exact (schmidtRank_layer_local1D_le (C (Fin.last d))
      ((LayeredQNC.isLocal1D_iff C).mp hloc (Fin.last d)) _).trans
      (Nat.mul_le_mul_left 4 (ih C' hloc'))

/-! ### Lemma `lma:RSD`: Recursive Schmidt Decomposition -/

/-- A **Recursive Schmidt Decomposition** (`eq:RSD`, Lemma `lma:RSD`) of a `(t * n)`-qubit state
`ψ` with branching rank `r`:
`ψ = ∑_{i_1, …, i_t : Fin r} α(i) · |v_{1, i_1}⟩ ⊗ |v_{2, i_1, i_2}⟩ ⊗ ⋯ ⊗ |v_{t, i_1, …, i_t}⟩`.
-/
structure RecursiveSchmidtDecomp (t n r : ℕ) (ψ : Cslib.Quantum.Qubits (t * n)) where
  /-- Tree-indexed complex amplitudes `α(i_1, …, i_t)`. -/
  coeff : (Fin t → Fin r) → ℂ
  /-- Tree-indexed `n`-qubit unit states `|v_{τ, i_1, …, i_τ}⟩`. -/
  vec : (τ : Fin t) → (Fin (τ.val + 1) → Fin r) → Cslib.Quantum.Qubits n
  /-- Every tree vector has unit norm. -/
  norm_vec : ∀ τ p, ‖vec τ p‖ = 1
  /-- Orthogonality across distinct final branch indices sharing the same prefix. -/
  orth_vec : ∀ (τ : Fin t) (p₁ p₂ : Fin (τ.val + 1) → Fin r),
    (∀ j : Fin τ.val, p₁ ⟨j.val, by omega⟩ = p₂ ⟨j.val, by omega⟩) →
    p₁ ⟨τ.val, by omega⟩ ≠ p₂ ⟨τ.val, by omega⟩ →
    inner ℂ (vec τ p₁) (vec τ p₂) = 0
  /-- Normalization `∑ |α(i)|² = 1`. -/
  sum_norm_sq : ∑ i : Fin t → Fin r, ‖coeff i‖ ^ 2 = 1
  /-- Reconstruction of `ψ` entrywise on computational basis strings. -/
  eq_sum : ∀ x : Fin (t * n) → Bool,
    ψ.ofLp x = ∑ i : Fin t → Fin r,
      coeff i * ∏ τ : Fin t,
        (vec τ (fun j => i ⟨j.val, by omega⟩)).ofLp
          (fun q => x (copyWireEquiv t n (τ, q)))

/-- Splitting a `((t + 1) * n)`-qubit string into its first `n`-qubit block and remaining
`(t * n)`-qubit block. -/
def headBlockEquiv (t n : ℕ) :
    (Fin ((t + 1) * n) → Bool) ≃ (Fin n → Bool) × (Fin (t * n) → Bool) :=
  -- Direct arithmetic equivalence: wire `j < n` goes to `inl j`, wire `j ≥ n` goes to
  -- `inr (j - n)` so it matches `copyWireEquiv` and `leftCut` identically.
  let directWire : Fin ((t + 1) * n) ≃ Fin n ⊕ Fin (t * n) :=
    { toFun := fun j =>
        if h : j.val < n then Sum.inl ⟨j.val, h⟩
        else Sum.inr ⟨j.val - n, by
          have hlt : j.val < t * n + n := by simpa [Nat.add_mul, one_mul] using j.isLt
          omega⟩
      invFun := fun s => match s with
        | Sum.inl a => ⟨a.val, by
            have := a.isLt
            rw [Nat.add_mul, one_mul]; omega⟩
        | Sum.inr b => ⟨n + b.val, by
            have := b.isLt
            rw [Nat.add_mul, one_mul]; omega⟩
      left_inv := fun j => by
        by_cases h : j.val < n
        · simp [h]
        · simp only [h, ↓reduceDIte]
          apply Fin.ext; dsimp; omega
      right_inv := fun s => by
        cases s with
        | inl a => simp [a.isLt]
        | inr b =>
          have hnot : ¬ (n + b.val < n) := by omega
          simp [hnot] }
  (Equiv.arrowCongr directWire (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)

/-- Reindex a `((t + 1) * n)`-qubit vector across the head-block vs tail-blocks bipartition. -/
noncomputable def headTailState (t n : ℕ) (ψ : Cslib.Quantum.Qubits ((t + 1) * n)) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin (t * n) → Bool)) :=
  WithLp.toLp 2 fun p => ψ.ofLp ((headBlockEquiv t n).symm p)

private theorem exists_orthonormal_extension_fin {ι : Type*} [Fintype ι]
    {k r : ℕ} (hkr : k ≤ r) (hr : r ≤ Fintype.card ι)
    (v : Fin k → EuclideanSpace ℂ ι) (hv : Orthonormal ℂ v) :
    ∃ v' : Fin r → EuclideanSpace ℂ ι, Orthonormal ℂ v' ∧
      ∀ i : Fin k, v' ⟨i.val, by omega⟩ = v i := by
  classical
  let emb : Fin r ↪ ι :=
    (Fin.castLEEmb hr).trans (Fintype.equivFin ι).symm.toEmbedding
  let f : ι → EuclideanSpace ℂ ι := fun a =>
    if h : ∃ i : Fin k, emb ⟨i.val, by omega⟩ = a then v h.choose else 0
  let s : Set ι := Set.range fun i : Fin k => emb ⟨i.val, by omega⟩
  have hf_on : Orthonormal ℂ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a₁, ⟨i₁, rfl⟩⟩ ⟨a₂, ⟨i₂, rfl⟩⟩
    have h1 : f (emb ⟨i₁.val, by omega⟩) = v i₁ := by
      have hex : ∃ i : Fin k, emb ⟨i.val, by omega⟩ = emb ⟨i₁.val, by omega⟩ := ⟨i₁, rfl⟩
      rw [show f (emb ⟨i₁.val, by omega⟩) = v hex.choose from dite_eq_left hex]
      congr 1
      exact Fin.ext (by simpa using congrArg Fin.val (emb.injective hex.choose_spec))
    have h2 : f (emb ⟨i₂.val, by omega⟩) = v i₂ := by
      have hex : ∃ i : Fin k, emb ⟨i.val, by omega⟩ = emb ⟨i₂.val, by omega⟩ := ⟨i₂, rfl⟩
      rw [show f (emb ⟨i₂.val, by omega⟩) = v hex.choose from dite_eq_left hex]
      congr 1
      exact Fin.ext (by simpa using congrArg Fin.val (emb.injective hex.choose_spec))
    simp only [Set.domRestrict_apply, h1, h2]
    have hiff : (⟨emb ⟨i₁.val, by omega⟩, ⟨i₁, rfl⟩⟩ : s) =
        ⟨emb ⟨i₂.val, by omega⟩, ⟨i₂, rfl⟩⟩ ↔ i₁ = i₂ := by
      constructor
      · intro h
        exact Fin.ext (by simpa using congrArg Fin.val (emb.injective (congrArg Subtype.val h)))
      · rintro rfl; rfl
    rw [if_congr hiff rfl rfl]
    exact (orthonormal_iff_ite.mp hv) i₁ i₂
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hf_on.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨fun j => b (emb j), b.orthonormal.comp emb emb.injective, fun i => ?_⟩
  have hmem : emb ⟨i.val, by omega⟩ ∈ s := ⟨i, rfl⟩
  dsimp only
  rw [hb _ hmem]
  have hex : ∃ i' : Fin k, emb ⟨i'.val, by omega⟩ = emb ⟨i.val, by omega⟩ := ⟨i, rfl⟩
  rw [show f (emb ⟨i.val, by omega⟩) = v hex.choose from dite_eq_left hex]
  congr 1
  exact Fin.ext (by simpa using congrArg Fin.val (emb.injective hex.choose_spec))

private theorem schmidtRank_headTailState_eq_cutState (t n : ℕ)
    (ψ : Cslib.Quantum.Qubits ((t + 1) * n)) :
    schmidtRank (headTailState t n ψ) = schmidtRank (cutState ((t + 1) * n) n ψ) := by
  -- The two bipartitions differ only by equivalences on each factor.
  let eL : Fin n ≃ {j : Fin ((t + 1) * n) // j ∈ leftCut ((t + 1) * n) n} :=
    { toFun := fun a => ⟨⟨a.val, by rw [Nat.add_mul, one_mul]; omega⟩,
        by simp [leftCut, a.isLt]⟩
      invFun := fun ⟨j, hj⟩ => ⟨j.val, by simpa [leftCut] using hj⟩
      left_inv := fun a => by ext; rfl
      right_inv := fun ⟨j, hj⟩ => by ext; rfl }
  let eR : Fin (t * n) ≃ {j : Fin ((t + 1) * n) // j ∉ leftCut ((t + 1) * n) n} :=
    { toFun := fun b => ⟨⟨n + b.val, by rw [Nat.add_mul, one_mul]; omega⟩,
        by simp [leftCut]⟩
      invFun := fun ⟨j, hj⟩ => ⟨j.val - n, by
        have hlt : j.val < t * n + n := by simpa [Nat.add_mul, one_mul] using j.isLt
        have hge : n ≤ j.val := by simpa [leftCut] using hj
        omega⟩
      left_inv := fun b => by ext; simp
      right_inv := fun ⟨j, hj⟩ => by
        have hge : n ≤ j.val := by simpa [leftCut] using hj
        ext; dsimp; omega }
  let fL : (Fin n → Bool) ≃ ({j : Fin ((t + 1) * n) // j ∈ leftCut ((t + 1) * n) n} → Bool) :=
    Equiv.arrowCongr eL (Equiv.refl Bool)
  let fR : (Fin (t * n) → Bool) ≃ ({j : Fin ((t + 1) * n) // j ∉ leftCut ((t + 1) * n) n} → Bool) :=
    Equiv.arrowCongr eR (Equiv.refl Bool)
  have hreindex : bipartiteMatrix (headTailState t n ψ) =
      (bipartiteMatrix (cutState ((t + 1) * n) n ψ)).submatrix fL fR := by
    ext a b
    simp only [bipartiteMatrix_apply, Matrix.submatrix_apply, headTailState, cutState]
    have hstr : (headBlockEquiv t n).symm (a, b) =
        (qubitSplitEquiv (leftCut ((t + 1) * n) n)).symm (fL a, fR b) := by
      funext j
      by_cases hj : j.val < n
      · have hjS : j ∈ leftCut ((t + 1) * n) n := by simp [leftCut, hj]
        simp [headBlockEquiv, hj, hjS, fL, eL]
      · have hjS : j ∉ leftCut ((t + 1) * n) n := by simp [leftCut, hj]
        simp [headBlockEquiv, hj, hjS, fR, eR]
    rw [hstr]
  let PL : Matrix (Fin n → Bool)
      ({j : Fin ((t + 1) * n) // j ∈ leftCut ((t + 1) * n) n} → Bool) ℂ :=
    Matrix.of fun a a' => if fL a = a' then 1 else 0
  let PR : Matrix ({j : Fin ((t + 1) * n) // j ∉ leftCut ((t + 1) * n) n} → Bool)
      (Fin (t * n) → Bool) ℂ :=
    Matrix.of fun b' b => if b' = fR b then 1 else 0
  have hPL : PLᴴ * PL = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (fL.symm x)]
    · by_cases hxy : x = y
      · subst hxy; simp [PL]
      · simp [PL, hxy]
    · intro a _ ha
      have hne : fL a ≠ x := fun h => ha (fL.symm_apply_eq.mpr h.symm).symm
      simp [PL, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPR : PR * PRᴴ = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (fR.symm x)]
    · by_cases hxy : x = y
      · subst hxy; simp [PR]
      · simp [PR, hxy, Ne.symm hxy]
    · intro b _ hb
      have hne : x ≠ fR b := fun h => hb (fR.symm_apply_eq.mpr h).symm
      simp [PR, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfac : bipartiteMatrix (headTailState t n ψ) =
      PL * bipartiteMatrix (cutState ((t + 1) * n) n ψ) * PR := by
    rw [hreindex]
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (fR b)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (fL a)]
      · simp [PL, PR]
      · intro a' _ ha'; simp [PL, Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hb'; simp [PR, hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinv : bipartiteMatrix (cutState ((t + 1) * n) n ψ) =
      PLᴴ * bipartiteMatrix (headTailState t n ψ) * PRᴴ := by
    rw [hfac]
    simp only [← Matrix.mul_assoc, hPL, Matrix.one_mul]
    rw [Matrix.mul_assoc, hPR, Matrix.mul_one]
  rw [schmidtRank_eq_rank, schmidtRank_eq_rank]
  apply le_antisymm
  · rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [hinv]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Recursive induction core for `exists_recursiveSchmidtDecomp`: any unit `(t * n)`-qubit state
whose Schmidt rank across every block cut `(τ * n, (t - τ) * n)` is at most `r` (when `r < 2 ^ n`,
or unconditionally when `r = 2 ^ n`) admits a `RecursiveSchmidtDecomp t n r`. -/
theorem exists_recursiveSchmidtDecomp_of_cut_ranks :
    ∀ (t : ℕ) {n r : ℕ}, 1 ≤ t → 1 ≤ r → r ≤ 2 ^ n →
      ∀ (ψ : Cslib.Quantum.Qubits (t * n)), ‖ψ‖ = 1 →
      (r = 2 ^ n ∨ ∀ τ : ℕ, τ ≤ t → schmidtRank (cutState (t * n) (τ * n) ψ) ≤ r) →
      Nonempty (RecursiveSchmidtDecomp t n r ψ)
  | 0, _, _, ht, _, _, _, _, _ => absurd ht (by omega)
  | 1, n, r, _, hr1, hr2, ψ, hψ, _ => by
    let e1 : Fin (1 * n) ≃ Fin n := finCongr (one_mul n)
    let f1 : (Fin (1 * n) → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr e1 (Equiv.refl Bool)
    let ψ1 : Cslib.Quantum.Qubits n := WithLp.toLp 2 fun q => ψ.ofLp (f1.symm q)
    have hψ1_norm : ‖ψ1‖ = 1 := by
      have hsq : ‖ψ1‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact f1.symm.sum_comp fun y => ‖ψ.ofLp y‖ ^ 2
      rw [hψ, one_pow] at hsq
      nlinarith [norm_nonneg ψ1]
    have hv_orth : Orthonormal ℂ (fun _ : Fin 1 => ψ1) := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i; fin_cases j
      simp [inner_self_eq_norm_sq_to_K, hψ1_norm]
    have hcard : r ≤ Fintype.card (Fin n → Bool) := by simpa using hr2
    obtain ⟨v', hv'_orth, hv'0⟩ := exists_orthonormal_extension_fin hr1 hcard (fun _ => ψ1) hv_orth
    let i0 : Fin r := ⟨0, by omega⟩
    refine ⟨{
      coeff := fun i => if i 0 = i0 then 1 else 0
      vec := fun τ p => v' (p ⟨τ.val, by omega⟩)
      norm_vec := fun τ p => hv'_orth.1 _
      orth_vec := fun τ p₁ p₂ _ hne => by
        have hne' : p₁ ⟨τ.val, by omega⟩ ≠ p₂ ⟨τ.val, by omega⟩ := hne
        have := (orthonormal_iff_ite.mp hv'_orth) (p₁ ⟨τ.val, by omega⟩) (p₂ ⟨τ.val, by omega⟩)
        rw [this, ite_eq_right hne']
      sum_norm_sq := by
        rw [Finset.sum_eq_single (fun _ => i0)]
        · simp
        · intro i _ hi
          have hne : i 0 ≠ i0 := fun h => hi (funext fun j => by fin_cases j; exact h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      eq_sum := fun x => by
        rw [Finset.sum_eq_single (fun _ => i0)]
        · simp only [↓reduceIte, one_mul, Fin.prod_univ_one]
          have h0 : v' i0 = ψ1 := hv'0 0
          rw [h0]
          dsimp only [ψ1]
          have hstr : f1.symm (fun q => x (copyWireEquiv 1 n (0, q))) = x := by
            funext i
            simp only [f1, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm,
              Function.comp_apply, Equiv.refl_apply]
            congr 1
            apply Fin.ext
            simp [e1, copyWireEquiv_apply]
          rw [hstr]
        · intro i _ hi
          have hne : i 0 ≠ i0 := fun h => hi (funext fun j => by fin_cases j; exact h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    }⟩
  | t + 2, n, r, _, hr1, hr2, ψ, hψ, hcut => by
    -- Step 1: Schmidt decompose `ψ` across the first `n` qubits and remaining `(t + 1) * n` qubits.
    let x := headTailState (t + 1) n ψ
    have hrank_x : schmidtRank x ≤ r := by
      rcases hcut with rfl | hcut'
      · exact (schmidtRank_le_card_left x).trans_eq (by simp)
      · have h1 := schmidtRank_headTailState_eq_cutState (t + 1) n ψ
        have h2 := hcut' 1 (by omega)
        rw [one_mul] at h2
        exact h1.trans_le h2
    obtain ⟨α₀, v₀, w₀, hsd₀, -⟩ := exists_schmidtDecomp x
    obtain ⟨hdec₀, hv₀, hw₀, hα₀⟩ := (isSchmidtDecomp_iff _ _ _ _ _).mp hsd₀
    rw [isTensorProductDecomp_iff] at hdec₀
    have hcard : r ≤ Fintype.card (Fin n → Bool) := by simpa using hr2
    obtain ⟨vHead, hvHead_orth, hvHead_eq⟩ :=
      exists_orthonormal_extension_fin hrank_x hcard v₀ hv₀
    -- Pad `α₀` and `w₀` to `Fin r`.
    let αHead : Fin r → ℂ := fun i =>
      if h : i.val < schmidtRank x then α₀ ⟨i.val, h⟩ else 0
    let wHead : Fin r → Cslib.Quantum.Qubits ((t + 1) * n) := fun i =>
      if h : i.val < schmidtRank x then w₀ ⟨i.val, h⟩ else ketZero ((t + 1) * n)
    have hwHead_norm : ∀ i : Fin r, ‖wHead i‖ = 1 := fun i => by
      dsimp only [wHead]
      split_ifs with h
      · exact hw₀.1 ⟨i.val, h⟩
      · exact norm_ketZero _
    -- Step 2: Prove that for each `i : Fin r`, `wHead i` satisfies the cut-rank hypothesis.
    have hw_cut : ∀ i : Fin r,
        r = 2 ^ n ∨ ∀ τ : ℕ, τ ≤ t + 1 →
          schmidtRank (cutState ((t + 1) * n) (τ * n) (wHead i)) ≤ r := by
      intro i
      rcases hcut with rfl | hcut'
      · exact Or.inl rfl
      · right
        intro τ hτ
        dsimp only [wHead]
        split_ifs with hi
        · -- Project `ψ` onto `v₀ i` in the first `n` qubits: `α₀ i • w₀ i` is a linear combination
          -- of rows of the `((τ + 1) * n)`-cut matrix of `ψ`, so its cut rank is `≤ r`!
          let k : Fin (schmidtRank x) := ⟨i.val, hi⟩
          have hproj : ∀ y : Fin ((t + 1) * n) → Bool,
              α₀ k * (w₀ k).ofLp y =
                ∑ a : Fin n → Bool, star ((v₀ k).ofLp a) *
                  ψ.ofLp ((headBlockEquiv (t + 1) n).symm (a, y)) := fun y => by
            have hxy : ∀ a, ψ.ofLp ((headBlockEquiv (t + 1) n).symm (a, y)) =
                ∑ j : Fin (schmidtRank x), α₀ j * ((v₀ j).ofLp a * (w₀ j).ofLp y) := fun a => by
              have := congrArg (fun z => z.ofLp (a, y)) hdec₀
              simpa [x, headTailState, WithLp.ofLp_sum, Finset.sum_apply,
                Cslib.Quantum.prodState_apply, mul_assoc] using this
            simp_rw [hxy, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hterm : ∀ j : Fin (schmidtRank x),
                ∑ a : Fin n → Bool,
                    star ((v₀ k).ofLp a) * (α₀ j * ((v₀ j).ofLp a * (w₀ j).ofLp y)) =
                  α₀ j * (w₀ j).ofLp y * inner ℂ (v₀ k) (v₀ j) := fun j => by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by simp only [Pi.star_apply]; ring
            symm
            calc
              ∑ j : Fin (schmidtRank x), ∑ a : Fin n → Bool,
                  star ((v₀ k).ofLp a) * (α₀ j * ((v₀ j).ofLp a * (w₀ j).ofLp y))
                  = ∑ j : Fin (schmidtRank x),
                      α₀ j * (w₀ j).ofLp y * (if k = j then (1 : ℂ) else 0) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hterm j, (orthonormal_iff_ite.mp hv₀) k j]
              _ = α₀ k * (w₀ k).ofLp y := by simp
          -- Obtain a tensor product decomposition of `ψ` across the cut `(τ + 1) * n`
          -- of size `≤ r`.
          have hcut_ψ : schmidtRank (cutState ((t + 2) * n) ((τ + 1) * n) ψ) ≤ r :=
            hcut' (τ + 1) (by omega)
          obtain ⟨β, p, q, hsd_ψ, -⟩ :=
            exists_schmidtDecomp (cutState ((t + 2) * n) ((τ + 1) * n) ψ)
          obtain ⟨hdec_ψ, -, -, -⟩ := (isSchmidtDecomp_iff _ _ _ _ _).mp hsd_ψ
          rw [isTensorProductDecomp_iff] at hdec_ψ
          let m := (t + 1) * n
          let mBig := (t + 2) * n
          let eBig := qubitSplitEquiv (leftCut mBig ((τ + 1) * n))
          let eSmall := qubitSplitEquiv (leftCut m (τ * n))
          let joinL (a : Fin n → Bool) (u : {j : Fin m // j ∈ leftCut m (τ * n)} → Bool) :
              {j : Fin mBig // j ∈ leftCut mBig ((τ + 1) * n)} → Bool :=
            fun ⟨j, hj⟩ =>
              if h : j.val < n then a ⟨j.val, h⟩
              else u ⟨⟨j.val - n, by
                have hlt : j.val < (τ + 1) * n := by simpa [leftCut] using hj
                have hlt' : j.val < τ * n + n := by simpa [Nat.add_mul, one_mul] using hlt
                have : τ * n ≤ (t + 1) * n := Nat.mul_le_mul_right n hτ
                dsimp only [m]; omega⟩, by
                  have hlt : j.val < (τ + 1) * n := by simpa [leftCut] using hj
                  have hlt' : j.val < τ * n + n := by simpa [Nat.add_mul, one_mul] using hlt
                  simp [leftCut]; omega⟩
          let shiftR (z : {j : Fin m // j ∉ leftCut m (τ * n)} → Bool) :
              {j : Fin mBig // j ∉ leftCut mBig ((τ + 1) * n)} → Bool :=
            fun ⟨j, hj⟩ => z ⟨⟨j.val - n, by
              have hlt : j.val < (t + 1) * n + n := by
                have := j.isLt; dsimp only [mBig] at this; linarith
              have hge : (τ + 1) * n ≤ j.val := by simpa [leftCut] using hj
              have hge' : n ≤ j.val := by nlinarith
              dsimp only [m]; omega⟩, by
                have hge : (τ + 1) * n ≤ j.val := by simpa [leftCut] using hj
                have hge' : τ * n + n ≤ j.val := by simpa [Nat.add_mul, one_mul] using hge
                simp [leftCut]; omega⟩
          have hwire_eq : ∀ a u z,
              (headBlockEquiv (t + 1) n).symm (a, eSmall.symm (u, z)) =
                eBig.symm (joinL a u, shiftR z) := fun a u z => by
            funext j
            by_cases h1 : j.val < n
            · have hjL : j ∈ leftCut mBig ((τ + 1) * n) := by
                simp only [leftCut, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [Nat.add_mul, one_mul]; omega
              simp [headBlockEquiv, eBig, hjL, joinL, h1]
            · by_cases h2 : j.val < (τ + 1) * n
              · have hjL : j ∈ leftCut mBig ((τ + 1) * n) := by simp [leftCut, h2]
                have h2' : j.val < τ * n + n := by simpa [Nat.add_mul, one_mul] using h2
                have hlt : j.val < (t + 1) * n + n := by
                  have := j.isLt; linarith
                have hjS : (⟨j.val - n, by omega⟩ : Fin m) ∈
                    leftCut m (τ * n) := by
                  simp [leftCut]; omega
                simp [headBlockEquiv, eBig, eSmall, h1, hjL, hjS, joinL]
              · have hjL : j ∉ leftCut mBig ((τ + 1) * n) := by simp [leftCut, h2]
                have h2' : ¬ j.val < τ * n + n := by simpa [Nat.add_mul, one_mul] using h2
                have hlt : j.val < (t + 1) * n + n := by
                  have := j.isLt; linarith
                have hjS : (⟨j.val - n, by omega⟩ : Fin m) ∉
                    leftCut m (τ * n) := by
                  simp [leftCut]; omega
                simp [headBlockEquiv, eBig, eSmall, h1, hjL, hjS, shiftR]
          let p' : Fin (schmidtRank (cutState mBig ((τ + 1) * n) ψ)) →
              EuclideanSpace ℂ ({j : Fin m // j ∈ leftCut m (τ * n)} → Bool) := fun l =>
            WithLp.toLp 2 fun u => (α₀ k)⁻¹ * ∑ a : Fin n → Bool, star ((v₀ k).ofLp a) *
              (p l).ofLp (joinL a u)
          let q' : Fin (schmidtRank (cutState mBig ((τ + 1) * n) ψ)) →
              EuclideanSpace ℂ ({j : Fin m // j ∉ leftCut m (τ * n)} → Bool) := fun l =>
            WithLp.toLp 2 fun z => (q l).ofLp (shiftR z)
          have hdecomp_w : IsTensorProductDecomp (cutState m (τ * n) (w₀ k))
              (schmidtRank (cutState mBig ((τ + 1) * n) ψ)) β p' q' := by
            rw [isTensorProductDecomp_iff]
            ext ⟨u, z⟩
            have h1 := hproj (eSmall.symm (u, z))
            have h2 : (w₀ k).ofLp (eSmall.symm (u, z)) =
                (α₀ k)⁻¹ * ∑ a : Fin n → Bool, star ((v₀ k).ofLp a) *
                  ψ.ofLp (eBig.symm (joinL a u, shiftR z)) := by
              have hinv := congrArg ((α₀ k)⁻¹ * ·) h1
              rw [inv_mul_cancel_left₀ (hα₀ k)] at hinv
              simpa only [hwire_eq] using hinv
            have hψ_eval : ∀ a, ψ.ofLp (eBig.symm (joinL a u, shiftR z)) =
                ∑ l, β l * ((p l).ofLp (joinL a u) * (q l).ofLp (shiftR z)) := fun a => by
              have := congrArg (fun f => f.ofLp (joinL a u, shiftR z)) hdec_ψ
              simpa [cutState, eBig, WithLp.ofLp_sum, Finset.sum_apply,
                Cslib.Quantum.prodState_apply, mul_assoc] using this
            simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
              smul_eq_mul, Cslib.Quantum.prodState_apply]
            rw [show (cutState m (τ * n) (w₀ k)).ofLp (u, z) = (w₀ k).ofLp (eSmall.symm (u, z))
              from rfl, h2]
            simp_rw [hψ_eval, p', q']
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
          exact (schmidtRank_le_of_isTensorProductDecomp hdecomp_w).trans hcut_ψ
        · have h0 : schmidtRank (cutState ((t + 1) * n) (τ * n) (ketZero ((t + 1) * n))) ≤ 1 := by
            let C0 : LayeredQNC ((t + 1) * n) 0 := fun l => Fin.elim0 l
            have h := schmidtRank_local1D_le C0
              ((LayeredQNC.isLocal1D_iff C0).mpr fun l => Fin.elim0 l) (τ * n)
            simpa [LayeredQNC.unitary_zero] using h
          exact h0.trans hr1
    -- Step 3: Apply the inductive hypothesis to each `wHead i` (`t + 1` blocks of `n` qubits).
    have hrec : ∀ i : Fin r, Nonempty (RecursiveSchmidtDecomp (t + 1) n r (wHead i)) := fun i =>
      exists_recursiveSchmidtDecomp_of_cut_ranks (t + 1) (by omega) hr1 hr2
        (wHead i) (hwHead_norm i) (hw_cut i)
    let sub : ∀ i : Fin r, RecursiveSchmidtDecomp (t + 1) n r (wHead i) :=
      fun i => Classical.choice (hrec i)
    -- Step 4: Assemble the `(t + 2)`-block `RecursiveSchmidtDecomp`.
    have hsum_αHead : ∑ i : Fin r, ‖αHead i‖ ^ 2 = 1 := by
      have hx_norm : ‖x‖ ^ 2 = 1 := by
        have hsq : ‖x‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact (headBlockEquiv (t + 1) n).symm.sum_comp fun y => ‖ψ.ofLp y‖ ^ 2
        rw [hsq, hψ, one_pow]
      have horth_prod : Orthonormal ℂ (fun j : Fin (schmidtRank x) =>
          Cslib.Quantum.prodState (v₀ j) (w₀ j)) := by
        rw [orthonormal_iff_ite]
        intro j₁ j₂
        rw [Cslib.Quantum.inner_prodState, (orthonormal_iff_ite.mp hv₀),
          (orthonormal_iff_ite.mp hw₀)]
        by_cases h : j₁ = j₂ <;> simp [h]
      have hnorm_dec : ‖x‖ ^ 2 = ∑ j : Fin (schmidtRank x), ‖α₀ j‖ ^ 2 := by
        conv_lhs => rw [hdec₀]
        rw [← @inner_self_eq_norm_sq ℂ, Orthonormal.inner_sum horth_prod]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [RCLike.conj_mul]
        norm_cast
      have hsum_pad : ∑ i : Fin r, ‖αHead i‖ ^ 2 = ∑ j : Fin (schmidtRank x), ‖α₀ j‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin r => i.val < schmidtRank x)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i.val < schmidtRank x),
            ‖αHead i‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi => by
            simp [αHead, (Finset.mem_filter.mp hi).2]
        rw [hzero, add_zero]
        refine Finset.sum_bij
          (fun (i : Fin r) (hi : i ∈ Finset.univ.filter fun i : Fin r => i.val < schmidtRank x) =>
            (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (schmidtRank x)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
            by ext; rfl⟩)
          (fun i hi => by
            have hlt := (Finset.mem_filter.mp hi).2
            simp [αHead, hlt])
      rw [hsum_pad, ← hnorm_dec, hx_norm]
    let tailFin (i : Fin (t + 2) → Fin r) : Fin (t + 1) → Fin r := fun τ => i τ.succ
    let vecFull : (τ : Fin (t + 2)) → (Fin (τ.val + 1) → Fin r) → Cslib.Quantum.Qubits n :=
      fun τ => Fin.cases (fun p => vHead (p 0))
        (fun τ' p => (sub (p 0)).vec τ' (fun j => p j.succ)) τ
    let equivHeadTail : (Fin (t + 2) → Fin r) ≃ Fin r × (Fin (t + 1) → Fin r) :=
      { toFun := fun i => (i 0, fun τ => i τ.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun i => funext fun τ => Fin.cases rfl (fun _ => rfl) τ
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl) }
    refine ⟨{
      coeff := fun i => αHead (i 0) * (sub (i 0)).coeff (tailFin i)
      vec := vecFull
      norm_vec := fun τ p => by
        refine Fin.cases (fun p => hvHead_orth.1 (p 0))
          (fun τ' p => (sub (p 0)).norm_vec τ' _) τ p
      orth_vec := fun τ p₁ p₂ hpre hne => by
        refine Fin.cases ?_ ?_ τ p₁ p₂ hpre hne
        · intro p₁ p₂ _ hne
          have hne' : p₁ 0 ≠ p₂ 0 := hne
          have := (orthonormal_iff_ite.mp hvHead_orth) (p₁ 0) (p₂ 0)
          simp only [vecFull, Fin.cases_zero]
          rw [this, ite_eq_right hne']
        · intro τ' p₁ p₂ hpre hne
          have hp0 : p₁ 0 = p₂ 0 := hpre ⟨0, Nat.succ_pos _⟩
          dsimp only [vecFull]
          simp only [Fin.cases_succ]
          rw [hp0]
          refine (sub (p₂ 0)).orth_vec τ' _ _ (fun j => ?_) (by simpa using hne)
          exact hpre ⟨j.val + 1, by simp [Fin.val_succ]⟩
      sum_norm_sq := by
        rw [← equivHeadTail.symm.sum_comp, Fintype.sum_prod_type]
        calc
          ∑ i0 : Fin r, ∑ it : Fin (t + 1) → Fin r,
              ‖αHead (equivHeadTail.symm (i0, it) 0) *
                (sub (equivHeadTail.symm (i0, it) 0)).coeff
                  (tailFin (equivHeadTail.symm (i0, it)))‖ ^ 2
              = ∑ i0 : Fin r, ∑ it : Fin (t + 1) → Fin r,
                  ‖αHead i0‖ ^ 2 * ‖(sub i0).coeff it‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun it _ => ?_
            change ‖αHead i0 * (sub i0).coeff it‖ ^ 2 = _
            rw [norm_mul, mul_pow]
          _ = ∑ i0 : Fin r, ‖αHead i0‖ ^ 2 *
                ∑ it : Fin (t + 1) → Fin r, ‖(sub i0).coeff it‖ ^ 2 :=
            Finset.sum_congr rfl fun i0 _ => (Finset.mul_sum _ _ _).symm
          _ = 1 := by
            simp_rw [(sub _).sum_norm_sq, mul_one]
            exact hsum_αHead
      eq_sum := fun xBits => by
        let aBits : Fin n → Bool := (headBlockEquiv (t + 1) n xBits).1
        let bBits : Fin ((t + 1) * n) → Bool := (headBlockEquiv (t + 1) n xBits).2
        have hx_split : ψ.ofLp xBits = ∑ i0 : Fin r, αHead i0 *
            (vHead i0).ofLp aBits * (wHead i0).ofLp bBits := by
          have h1 : ψ.ofLp xBits = x.ofLp (aBits, bBits) := by
            simp [x, headTailState, aBits, bBits]
          rw [h1, hdec₀]
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, Cslib.Quantum.prodState_apply]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i0 : Fin r => i0.val < schmidtRank x)]
          have hzero : ∑ i0 ∈ Finset.univ.filter (fun i0 : Fin r => ¬ i0.val < schmidtRank x),
              αHead i0 * (vHead i0).ofLp aBits * (wHead i0).ofLp bBits = 0 :=
            Finset.sum_eq_zero fun i0 hi0 => by simp [αHead, (Finset.mem_filter.mp hi0).2]
          rw [hzero, add_zero]
          refine (Finset.sum_bij
            (fun (i : Fin r) (hi : i ∈ Finset.univ.filter fun i : Fin r => i.val < schmidtRank x) =>
              (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (schmidtRank x)))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
              by ext; rfl⟩)
            (fun i hi => by
              have hlt := (Finset.mem_filter.mp hi).2
              have hv := hvHead_eq ⟨i.val, hlt⟩
              simp only [αHead, wHead, hlt, ↓reduceDIte]
              rw [show vHead i = v₀ ⟨i.val, hlt⟩ from by simpa using hv]
              ring)).symm
        rw [hx_split, ← equivHeadTail.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i0 _ => ?_
        rw [(sub i0).eq_sum bBits, Finset.mul_sum]
        refine Finset.sum_congr rfl fun it _ => ?_
        have hhead_bits : (fun q : Fin n => xBits (copyWireEquiv (t + 2) n (0, q))) = aBits := by
          funext q
          simp only [aBits, headBlockEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
            Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.refl_apply, Function.comp_apply]
          congr 1
          apply Fin.ext
          simp [copyWireEquiv_apply]
        have htail_bits : ∀ τ' : Fin (t + 1),
            (fun q : Fin n => xBits (copyWireEquiv (t + 2) n (τ'.succ, q))) =
            (fun q : Fin n => bBits (copyWireEquiv (t + 1) n (τ', q))) := fun τ' => by
          funext q
          simp only [bBits, headBlockEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
            Equiv.sumArrowEquivProdArrow_apply_snd, Function.comp_apply, Equiv.refl_apply]
          congr 1
          apply Fin.ext
          simp only [copyWireEquiv_apply, Equiv.coe_fn_symm_mk]
          simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_succ]
          ring
        have hprod_eq : ∏ τ' : Fin (t + 1),
            (vecFull τ'.succ fun j => equivHeadTail.symm (i0, it) ⟨j.val, by omega⟩).ofLp
              (fun q => xBits (copyWireEquiv (t + 2) n (τ'.succ, q))) =
            ∏ τ' : Fin (t + 1),
              ((sub i0).vec τ' fun j => it ⟨j.val, by omega⟩).ofLp
                (fun q => bBits (copyWireEquiv (t + 1) n (τ', q))) := by
          refine Finset.prod_congr rfl fun τ' _ => ?_
          rw [htail_bits τ']
          dsimp only [vecFull]
          rw [Fin.cases_succ]
          rfl
        have hv0_eq : (vecFull 0 fun j => equivHeadTail.symm (i0, it) ⟨j.val, by omega⟩) =
            vHead i0 := by
          simp only [vecFull, Fin.cases_zero]
          rfl
        conv_rhs => rw [Fin.prod_univ_succ]
        rw [hv0_eq, hhead_bits, hprod_eq]
        change αHead i0 * (vHead i0).ofLp aBits *
            ((sub i0).coeff it * ∏ τ' : Fin (t + 1),
              ((sub i0).vec τ' fun j => it ⟨j.val, by omega⟩).ofLp
                (fun q => bBits (copyWireEquiv (t + 1) n (τ', q)))) =
          αHead i0 * (sub i0).coeff it *
            ((vHead i0).ofLp aBits * ∏ τ' : Fin (t + 1),
              ((sub i0).vec τ' fun j => it ⟨j.val, by omega⟩).ofLp
                (fun q => bBits (copyWireEquiv (t + 1) n (τ', q))))
        ring
    }⟩

/-- **Lemma `lma:RSD` (Recursive Schmidt Decomposition)**: for any 1-dimensional geometrically local
`QNC` circuit `C` of depth `d` on `t * n` qubits (`t ≥ 1`), the state `C |0^{t n}⟩` admits a
`RecursiveSchmidtDecomp t n r` with `r ≤ 4 ^ d` (in fact `r = min (4 ^ d) (2 ^ n)`). -/
theorem exists_recursiveSchmidtDecomp {t n d : ℕ} (ht : 1 ≤ t)
    (C : LayeredQNC (t * n) d) (hloc : C.IsLocal1D) :
    ∃ r : ℕ, r ≤ 4 ^ d ∧ 1 ≤ r ∧
      Nonempty (RecursiveSchmidtDecomp t n r
        (Cslib.Quantum.unitaryEquiv C.unitary (ketZero (t * n)))) := by
  let r := min (4 ^ d) (2 ^ n)
  have hr4 : r ≤ 4 ^ d := Nat.min_le_left _ _
  have hr2 : r ≤ 2 ^ n := Nat.min_le_right _ _
  have hr1 : 1 ≤ r := le_min (Nat.one_le_pow d 4 (by norm_num)) (Nat.one_le_two_pow)
  refine ⟨r, hr4, hr1, exists_recursiveSchmidtDecomp_of_cut_ranks t ht hr1 hr2 _ ?_ ?_⟩
  · rw [(Cslib.Quantum.unitaryEquiv C.unitary).norm_map, norm_ketZero]
  · by_cases hle : 4 ^ d ≤ 2 ^ n
    · right
      intro τ _
      have hr_eq : r = 4 ^ d := Nat.min_eq_left hle
      rw [hr_eq]
      exact schmidtRank_local1D_le C hloc (τ * n)
    · left
      exact Nat.min_eq_right (Nat.le_of_not_ge hle)

end Papers.arxiv_2507_18796
