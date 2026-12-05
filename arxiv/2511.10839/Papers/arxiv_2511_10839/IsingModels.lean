module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.PauliConjugation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Embeddings, Classical Ising Hamiltonians, and Appendix A Equivalences

This module formalizes:
1. Embedding of `LayeredCircuit`s along injective qubit maps (`LocalGate.embed`, `GateLayer.embed`,
   `LayeredCircuit.embed`) and permutation-matrix semantics for classical `CX` circuits.
2. The Appendix A classical Hamiltonians (`main.tex:406-437`): uniform magnetic field `H₁`,
   1D Ising chain with one-end field `H₂`, 1D Ising loop `H₃`, parity-check Hamiltonian `H₄`,
   and 1D Ising chain with both-end fields `H₀`.
3. Depth-1 `Y`-rotation Gibbs sampling of `H₁` (`main.tex:322-327, 428`) and sequential `CX`
   equivalences `H₂ ↔ H₁`, `H₃ ↔ H₄`, `H₀ ↔ H₃` (`main.tex:430-436`).

## Main definitions

* `Papers.arxiv_2511_10839.LocalGate.embed`, `GateLayer.embed`, `LayeredCircuit.embed`: lift
  circuits along qubit embeddings `f : Q₁ ↪ Q₂`.
* `Papers.arxiv_2511_10839.permMatrix`, `liftPerm`: permutation matrices for classical `CX`
  circuits.
* `Papers.arxiv_2511_10839.uniformMagneticField`, `parityCheckHam`, `parityCheckHamFin`,
  `isingChainOneEnd`, `isingLoop`, `isingChainBothEnds`: classical Ising Hamiltonians.
* `Papers.arxiv_2511_10839.ryMagneticFieldLayer`: depth-1 `Y`-rotation pre-processing layer
  for `uniformMagneticField`.

## Main results

* `Papers.arxiv_2511_10839.LayeredCircuit.embed_matrix_apply`: block-diagonal matrix semantics
  of embedded circuits.
* `Papers.arxiv_2511_10839.gibbsSampleState_uniformMagneticField`: exact depth-1 Gibbs sampling
  of `uniformMagneticField S` (`main.tex:428`).
* `Papers.arxiv_2511_10839.seqXor_conj_isingChainOneEnd`, `seqXor_conj_isingLoop`,
  `fanOut_conj_isingChainBothEnds`: Appendix A unitary equivalences.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section CircuitEmbedding

variable {Q₁ Q₂ : Type*}

/-- Lift a `LocalGate Q₁` along an injective qubit map `f : Q₁ ↪ Q₂`. -/
def LocalGate.embed (f : Q₁ ↪ Q₂) : LocalGate Q₁ → LocalGate Q₂
  | .one q U => .one (f q) U
  | .two q₁ q₂ hne U => .two (f q₁) (f q₂) (f.injective.ne hne) U

/-- Lift a `GateLayer Q₁` along an injective qubit map `f : Q₁ ↪ Q₂`. -/
def GateLayer.embed (f : Q₁ ↪ Q₂) (L : GateLayer Q₁) : GateLayer Q₂ :=
  List.map (LocalGate.embed f) L

/-- Lift a `LayeredCircuit Q₁` along an injective qubit map `f : Q₁ ↪ Q₂`. -/
def LayeredCircuit.embed (f : Q₁ ↪ Q₂) (C : LayeredCircuit Q₁) : LayeredCircuit Q₂ :=
  List.map (GateLayer.embed f) C

@[simp]
theorem LocalGate.support_embed [DecidableEq Q₁] [DecidableEq Q₂] (f : Q₁ ↪ Q₂)
    (g : LocalGate Q₁) : (g.embed f).support = g.support.map f := by
  cases g with
  | one q U => simp [LocalGate.embed]
  | two q₁ q₂ hne U => simp [LocalGate.embed]

theorem IsDisjointLayer.embed [DecidableEq Q₁] [DecidableEq Q₂] (f : Q₁ ↪ Q₂)
    {L : GateLayer Q₁} (hL : IsDisjointLayer L) : IsDisjointLayer (GateLayer.embed f L) := by
  rw [isDisjointLayer_iff] at hL ⊢
  rw [GateLayer.embed, List.pairwise_map]
  refine hL.imp fun h ↦ ?_
  rw [LocalGate.support_embed, LocalGate.support_embed, Finset.disjoint_left]
  intro q hq1 hq2
  rw [Finset.mem_map] at hq1 hq2
  obtain ⟨a, ha, rfl⟩ := hq1
  obtain ⟨b, hb, hab⟩ := hq2
  exact Finset.disjoint_left.mp h ha (f.injective hab ▸ hb)

theorem IsValidLayeredCircuit.embed [DecidableEq Q₁] [DecidableEq Q₂] (f : Q₁ ↪ Q₂)
    {C : LayeredCircuit Q₁} (hC : IsValidLayeredCircuit C) :
    IsValidLayeredCircuit (LayeredCircuit.embed f C) := by
  rw [isValidLayeredCircuit_iff] at hC ⊢
  intro L hL
  rw [LayeredCircuit.embed, List.mem_map] at hL
  obtain ⟨L', hL', rfl⟩ := hL
  exact (hC L' hL').embed f

@[simp]
theorem LayeredCircuit.embed_nil (f : Q₁ ↪ Q₂) : LayeredCircuit.embed f [] = [] := by rfl

theorem IsLocalLayeredCircuit.embed {dist₁ : Q₁ → Q₁ → ℕ} {dist₂ : Q₂ → Q₂ → ℕ} {r : ℕ}
    (f : Q₁ ↪ Q₂) (hdist : ∀ a b, dist₁ a b ≤ r → dist₂ (f a) (f b) ≤ r)
    {C : LayeredCircuit Q₁} (hC : IsLocalLayeredCircuit dist₁ r C) :
    IsLocalLayeredCircuit dist₂ r (LayeredCircuit.embed f C) := by
  rw [isLocalLayeredCircuit_iff] at hC ⊢
  intro L hL g hg q₁ q₂ hne U hEq
  obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hL; obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  cases g' with
  | one _ _ => cases hEq
  | two a b hab V => cases hEq; exact hdist a b (hC L' hL' _ hg' a b hab U rfl)

theorem disjoint_support_embed {Q₁ Q₂ Q₃ : Type*} [DecidableEq Q₃] (f₁ : Q₁ ↪ Q₃) (f₂ : Q₂ ↪ Q₃)
    (hdisj : ∀ a b, f₁ a ≠ f₂ b) (C₁ : LayeredCircuit Q₁) (C₂ : LayeredCircuit Q₂) :
    ∀ L₁ ∈ LayeredCircuit.embed f₁ C₁, ∀ L₂ ∈ LayeredCircuit.embed f₂ C₂,
      ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support := by
  classical
  intro L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
  obtain ⟨L₁', _, rfl⟩ := List.mem_map.mp hL₁; obtain ⟨L₂', _, rfl⟩ := List.mem_map.mp hL₂
  obtain ⟨g₁', _, rfl⟩ := List.mem_map.mp hg₁; obtain ⟨g₂', _, rfl⟩ := List.mem_map.mp hg₂
  rw [LocalGate.support_embed, LocalGate.support_embed, Finset.disjoint_left]
  intro q h1 h2; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1
  obtain ⟨b, _, hab⟩ := Finset.mem_map.mp h2; exact hdisj a b hab.symm

theorem mem_embed_support [DecidableEq Q₂] (f : Q₁ ↪ Q₂) (C : LayeredCircuit Q₁)
    {L : GateLayer Q₂} (hL : L ∈ LayeredCircuit.embed f C) {g : LocalGate Q₂} (hg : g ∈ L)
    {q : Q₂} (hq : q ∈ g.support) : ∃ a : Q₁, f a = q := by
  classical
  obtain ⟨L', _, rfl⟩ := List.mem_map.mp hL
  obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
  rw [LocalGate.support_embed, Finset.mem_map] at hq
  obtain ⟨a, _, rfl⟩ := hq
  exact ⟨a, rfl⟩

@[simp]
theorem LayeredCircuit.depth_embed (f : Q₁ ↪ Q₂) (C : LayeredCircuit Q₁) :
    LayeredCircuit.depth (LayeredCircuit.embed f C) = LayeredCircuit.depth C := by
  simp [LayeredCircuit.depth_eq_length, LayeredCircuit.embed]

theorem LocalGate.embed_cxGate (f : Q₁ ↪ Q₂) (c t : Q₁) (hne : c ≠ t) :
    (cxGate c t hne).embed f = cxGate (f c) (f t) (f.injective.ne hne) := by
  rw [cxGate_eq, cxGate_eq, LocalGate.embed]

theorem LocalGate.embed_hadamardGate (f : Q₁ ↪ Q₂) (q : Q₁) :
    (hadamardGate q).embed f = hadamardGate (f q) := by
  rw [hadamardGate_eq, hadamardGate_eq, LocalGate.embed]

/-- Splice a bitstring `u` on `Q₁` into a background bitstring `x` on `Q₂` along `f : Q₁ ↪ Q₂`. -/
noncomputable def spliceBits (f : Q₁ ↪ Q₂) (x : Q₂ → Bool) (u : Q₁ → Bool) : Q₂ → Bool :=
  fun q ↦ by
    classical exact if h : ∃ i : Q₁, f i = q then u h.choose else x q

theorem spliceBits_apply_range (f : Q₁ ↪ Q₂) (x : Q₂ → Bool) (u : Q₁ → Bool) (i : Q₁) :
    spliceBits f x u (f i) = u i := by
  classical
  have hex : ∃ j : Q₁, f j = f i := ⟨i, rfl⟩
  simp only [spliceBits, dite_eq_left hex]
  congr 1
  exact f.injective hex.choose_spec

theorem spliceBits_apply_not_range (f : Q₁ ↪ Q₂) (x : Q₂ → Bool) (u : Q₁ → Bool)
    {q : Q₂} (hq : ∀ i : Q₁, f i ≠ q) : spliceBits f x u q = x q := by
  classical
  have hne : ¬ ∃ i : Q₁, f i = q := fun ⟨i, hi⟩ ↦ hq i hi
  simp only [spliceBits, dite_eq_right hne]

theorem spliceBits_comp (f : Q₁ ↪ Q₂) (x : Q₂ → Bool) (u : Q₁ → Bool) :
    spliceBits f x u ∘ f = u := by
  funext i
  exact spliceBits_apply_range f x u i

theorem spliceBits_eq_of_agree_outside (f : Q₁ ↪ Q₂) {w x : Q₂ → Bool}
    (h : ∀ q, (∀ i, f i ≠ q) → w q = x q) : spliceBits f x (w ∘ f) = w := by
  funext q
  by_cases hex : ∃ i : Q₁, f i = q
  · obtain ⟨i, rfl⟩ := hex
    rw [spliceBits_apply_range]
    rfl
  · push Not at hex
    rw [spliceBits_apply_not_range f x _ hex, h q hex]

/-- Matrix entries of an embedded `LocalGate` act as `g.matrix` on `range f` and identity outside.
-/
theorem LocalGate.embed_matrix_apply [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) (g : LocalGate Q₁) (y x : Q₂ → Bool) :
    (g.embed f).matrix y x =
      if ∀ q, (∀ i, f i ≠ q) → y q = x q then g.matrix (y ∘ f) (x ∘ f) else 0 := by
  cases g with
  | one q U =>
    rw [LocalGate.embed, LocalGate.matrix_one_apply, LocalGate.matrix_one_apply]
    by_cases hout : ∀ r, (∀ i, f i ≠ r) → y r = x r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hout)]
      have hiff : (∀ r : Q₂, r ≠ f q → y r = x r) ↔
          (∀ j : Q₁, j ≠ q → (y ∘ f) j = (x ∘ f) j) := by
        constructor
        · intro h j hj; exact h (f j) (f.injective.ne hj)
        · intro h r hr
          by_cases hex : ∃ i : Q₁, f i = r
          · obtain ⟨i, rfl⟩ := hex; exact h i (fun hi ↦ hr (congr_arg f hi))
          · push Not at hex; exact hout r hex
      by_cases h1 : ∀ j : Q₁, j ≠ q → (y ∘ f) j = (x ∘ f) j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h1)),
          ite_eq_left_of_eq_true _ _ (eq_true h1)]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h1)),
          ite_eq_right_of_eq_false _ _ (eq_false h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hout)]
      have hnot : ¬ ∀ r : Q₂, r ≠ f q → y r = x r := fun h ↦
        hout fun r hr ↦ h r (hr q).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | two q₁ q₂ hne U =>
    rw [LocalGate.embed, LocalGate.matrix_two_apply, LocalGate.matrix_two_apply]
    by_cases hout : ∀ r, (∀ i, f i ≠ r) → y r = x r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hout)]
      have hiff : (∀ r : Q₂, r ≠ f q₁ → r ≠ f q₂ → y r = x r) ↔
          (∀ j : Q₁, j ≠ q₁ → j ≠ q₂ → (y ∘ f) j = (x ∘ f) j) := by
        constructor
        · intro h j hj₁ hj₂; exact h (f j) (f.injective.ne hj₁) (f.injective.ne hj₂)
        · intro h r hr₁ hr₂
          by_cases hex : ∃ i : Q₁, f i = r
          · obtain ⟨i, rfl⟩ := hex
            exact h i (fun hi ↦ hr₁ (congr_arg f hi)) (fun hi ↦ hr₂ (congr_arg f hi))
          · push Not at hex; exact hout r hex
      by_cases h1 : ∀ j : Q₁, j ≠ q₁ → j ≠ q₂ → (y ∘ f) j = (x ∘ f) j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h1)),
          ite_eq_left_of_eq_true _ _ (eq_true h1)]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h1)),
          ite_eq_right_of_eq_false _ _ (eq_false h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hout)]
      have hnot : ¬ ∀ r : Q₂, r ≠ f q₁ → r ≠ f q₂ → y r = x r := fun h ↦
        hout fun r hr ↦ h r (hr q₁).symm (hr q₂).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

private theorem blockDiag_mul [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) {A₂ B₂ : Matrix (Q₂ → Bool) (Q₂ → Bool) ℂ}
    {A₁ B₁ : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ}
    (hA : ∀ y x, A₂ y x = if ∀ q, (∀ i, f i ≠ q) → y q = x q then A₁ (y ∘ f) (x ∘ f) else 0)
    (hB : ∀ y x, B₂ y x = if ∀ q, (∀ i, f i ≠ q) → y q = x q then B₁ (y ∘ f) (x ∘ f) else 0)
    (y x : Q₂ → Bool) :
    (A₂ * B₂) y x =
      if ∀ q, (∀ i, f i ≠ q) → y q = x q then (A₁ * B₁) (y ∘ f) (x ∘ f) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hyx
  · rw [Matrix.mul_apply]
    let S : Finset (Q₂ → Bool) :=
      Finset.univ.filter fun w ↦ ∀ q, (∀ i, f i ≠ q) → w q = x q
    have hfilt : ∑ w : Q₂ → Bool, A₂ y w * B₂ w x = ∑ w ∈ S, A₂ y w * B₂ w x := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun w _ hw ↦ ?_).symm
      have hnot : ¬ ∀ q, (∀ i, f i ≠ q) → w q = x q := by
        simpa [S] using hw
      rw [hB, ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
    rw [hfilt]
    refine (Finset.sum_nbij' (fun u : Q₁ → Bool ↦ spliceBits f x u) (fun w : Q₂ → Bool ↦ w ∘ f)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro u _
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun q hq ↦ spliceBits_apply_not_range f x u hq⟩
    · intro _ _; exact Finset.mem_univ _
    · intro u _; exact spliceBits_comp f x u
    · intro w hw
      exact spliceBits_eq_of_agree_outside f (Finset.mem_filter.mp hw).2
    · intro u _
      have hwx : ∀ q, (∀ i, f i ≠ q) → spliceBits f x u q = x q :=
        fun q hq ↦ spliceBits_apply_not_range f x u hq
      have hyw : ∀ q, (∀ i, f i ≠ q) → y q = spliceBits f x u q :=
        fun q hq ↦ (hyx q hq).trans (hwx q hq).symm
      rw [hA, hB, ite_eq_left_of_eq_true _ _ (eq_true hyw),
        ite_eq_left_of_eq_true _ _ (eq_true hwx), spliceBits_comp]
  · refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [hA, hB]
    by_cases h1 : ∀ q, (∀ i, f i ≠ q) → y q = w q
    · have h2 : ¬ ∀ q, (∀ i, f i ≠ q) → w q = x q := fun h2 ↦
        hyx fun q hq ↦ (h1 q hq).trans (h2 q hq)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]

/-- Matrix entries of an embedded `GateLayer` act as `L.matrix` on `range f` and identity outside.
-/
theorem GateLayer.embed_matrix_apply [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) (L : GateLayer Q₁) (y x : Q₂ → Bool) :
    (GateLayer.embed f L).matrix y x =
      if ∀ q, (∀ i, f i ≠ q) → y q = x q then L.matrix (y ∘ f) (x ∘ f) else 0 := by
  induction L generalizing y x with
  | nil =>
    rw [GateLayer.embed, List.map_nil, GateLayer.matrix_nil, GateLayer.matrix_nil,
      Matrix.one_apply, Matrix.one_apply]
    by_cases hout : ∀ q, (∀ i, f i ≠ q) → y q = x q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hout)]
      have hiff : (y = x) ↔ (y ∘ f = x ∘ f) := by
        constructor
        · intro h; rw [h]
        · intro h; funext q
          by_cases hex : ∃ i : Q₁, f i = q
          · obtain ⟨i, rfl⟩ := hex; exact congr_fun h i
          · push Not at hex; exact hout q hex
      by_cases h1 : y ∘ f = x ∘ f
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h1)),
          ite_eq_left_of_eq_true _ _ (eq_true h1)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h1)),
          ite_eq_right_of_eq_false _ _ (eq_false h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hout)]
      have hne : y ≠ x := fun h ↦ hout fun q _ ↦ congr_fun h q
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  | cons g gs ih =>
    rw [GateLayer.embed, List.map_cons, GateLayer.matrix_cons, GateLayer.matrix_cons]
    exact blockDiag_mul f ih (LocalGate.embed_matrix_apply f g) y x

/-- Matrix entries of an embedded `LayeredCircuit` act as `C.matrix` on `range f` and identity
outside. -/
theorem LayeredCircuit.embed_matrix_apply [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂]
    [DecidableEq Q₂] (f : Q₁ ↪ Q₂) (C : LayeredCircuit Q₁) (y x : Q₂ → Bool) :
    (LayeredCircuit.embed f C).matrix y x =
      if ∀ q, (∀ i, f i ≠ q) → y q = x q then C.matrix (y ∘ f) (x ∘ f) else 0 := by
  induction C generalizing y x with
  | nil =>
    rw [LayeredCircuit.embed, List.map_nil, LayeredCircuit.matrix_nil, LayeredCircuit.matrix_nil,
      Matrix.one_apply, Matrix.one_apply]
    by_cases hout : ∀ q, (∀ i, f i ≠ q) → y q = x q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hout)]
      have hiff : (y = x) ↔ (y ∘ f = x ∘ f) := by
        constructor
        · intro h; rw [h]
        · intro h; funext q
          by_cases hex : ∃ i : Q₁, f i = q
          · obtain ⟨i, rfl⟩ := hex; exact congr_fun h i
          · push Not at hex; exact hout q hex
      by_cases h1 : y ∘ f = x ∘ f
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h1)),
          ite_eq_left_of_eq_true _ _ (eq_true h1)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h1)),
          ite_eq_right_of_eq_false _ _ (eq_false h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hout)]
      have hne : y ≠ x := fun h ↦ hout fun q _ ↦ congr_fun h q
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  | cons L Ls ih =>
    rw [LayeredCircuit.embed, List.map_cons, LayeredCircuit.matrix_cons, LayeredCircuit.matrix_cons]
    exact blockDiag_mul f ih (GateLayer.embed_matrix_apply f L) y x

end CircuitEmbedding

section PermutationMatrices

variable {Q Q₁ Q₂ : Type*}

/-- Permutation matrix on `Q → Bool` sending computational basis vector `|x⟩` to `|σ x⟩`. -/
def permMatrix [Fintype Q] (σ : Equiv.Perm (Q → Bool)) :
    Matrix (Q → Bool) (Q → Bool) ℂ :=
  fun y x ↦ if y = σ x then 1 else 0

theorem permMatrix_apply [Fintype Q] (σ : Equiv.Perm (Q → Bool)) (y x : Q → Bool) :
    permMatrix σ y x = if y = σ x then 1 else 0 := by
  rfl

theorem permMatrix_one [Fintype Q] :
    permMatrix (1 : Equiv.Perm (Q → Bool)) = 1 := by
  ext y x
  rw [permMatrix_apply, Matrix.one_apply, Equiv.Perm.coe_one, id_eq]

theorem permMatrix_mul [Fintype Q] [DecidableEq Q] (σ₁ σ₂ : Equiv.Perm (Q → Bool)) :
    permMatrix σ₁ * permMatrix σ₂ = permMatrix (σ₂.trans σ₁) := by
  ext y x
  rw [Matrix.mul_apply, permMatrix_apply,
    Finset.sum_eq_single (σ₂ x)
      (fun w _ hw ↦ by
        rw [permMatrix_apply σ₂ w x, ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero])
      (by simp)]
  rw [permMatrix_apply σ₁, permMatrix_apply σ₂, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one,
    Equiv.trans_apply]

theorem permMatrix_conjTranspose [Fintype Q] (σ : Equiv.Perm (Q → Bool)) :
    (permMatrix σ)ᴴ = permMatrix σ.symm := by
  ext y x
  rw [conjTranspose_apply, permMatrix_apply, permMatrix_apply]
  have hiff : (x = σ y) ↔ (y = σ.symm x) :=
    ⟨fun h ↦ by rw [h, σ.symm_apply_apply], fun h ↦ by rw [h, σ.apply_symm_apply]⟩
  by_cases h : y = σ.symm x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h), star_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]

theorem cxGate_matrix_eq_permMatrix [Fintype Q] [DecidableEq Q] (c t : Q) (hne : c ≠ t) :
    (cxGate c t hne).matrix = permMatrix (cxPerm c t hne) := by
  ext y x
  exact cxGate_matrix_apply c t hne y x

/-- Conjugating a Pauli `Z`-string by a classical permutation matrix pulls back the inner product
through `σ.symm`. -/
theorem permMatrix_conj_pauliZPow [Fintype Q] [DecidableEq Q] (σ : Equiv.Perm (Q → Bool))
    {b b' : Q → Bool} (hdot : ∀ u : Q → Bool, b ⬝ᵥ σ.symm u = b' ⬝ᵥ u) :
    permMatrix σ * pauliZPow b * (permMatrix σ)ᴴ = pauliZPow b' := by
  rw [permMatrix_conjTranspose]
  ext y z
  rw [Matrix.mul_apply, pauliZPow_apply]
  have h1 : ∀ w, (permMatrix σ * pauliZPow b) y w =
      if w = σ.symm y then (signVal (b ⬝ᵥ w) : ℂ) else 0 := by
    intro w
    rw [Matrix.mul_apply, Finset.sum_eq_single w
      (fun u _ hu ↦ by simp [pauliZPow_apply, hu]) (by simp)]
    rw [pauliZPow_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), permMatrix_apply]
    have hiff : (y = σ w) ↔ (w = σ.symm y) :=
      ⟨fun h ↦ by rw [h, σ.symm_apply_apply], fun h ↦ by rw [h, σ.apply_symm_apply]⟩
    by_cases hw : w = σ.symm y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hw)),
        ite_eq_left_of_eq_true _ _ (eq_true hw), one_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp hw)),
        ite_eq_right_of_eq_false _ _ (eq_false hw), zero_mul]
  simp only [h1]
  rw [Finset.sum_eq_single (σ.symm y) (fun w _ hw ↦ by simp [hw]) (by simp)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), permMatrix_apply, hdot y]
  by_cases hyz : y = z
  · subst hyz; simp
  · have hne : σ.symm y ≠ σ.symm z := fun h ↦ hyz (σ.symm.injective h)
    simp [hyz, hne]

/-- Lift a bitstring permutation on `Q₁` along an embedding `f : Q₁ ↪ Q₂`, fixing qubits outside
`range f`. -/
noncomputable def liftPerm (f : Q₁ ↪ Q₂) (σ : Equiv.Perm (Q₁ → Bool)) :
    Equiv.Perm (Q₂ → Bool) where
  toFun x := spliceBits f x (σ (x ∘ f))
  invFun x := spliceBits f x (σ.symm (x ∘ f))
  left_inv x := by
    dsimp only
    funext q
    by_cases hex : ∃ i : Q₁, f i = q
    · obtain ⟨i, rfl⟩ := hex
      rw [spliceBits_apply_range, spliceBits_comp, σ.symm_apply_apply]
      rfl
    · push Not at hex
      rw [spliceBits_apply_not_range f _ _ hex, spliceBits_apply_not_range f _ _ hex]
  right_inv x := by
    dsimp only
    funext q
    by_cases hex : ∃ i : Q₁, f i = q
    · obtain ⟨i, rfl⟩ := hex
      rw [spliceBits_apply_range, spliceBits_comp, σ.apply_symm_apply]
      rfl
    · push Not at hex
      rw [spliceBits_apply_not_range f _ _ hex, spliceBits_apply_not_range f _ _ hex]

theorem liftPerm_apply_range (f : Q₁ ↪ Q₂) (σ : Equiv.Perm (Q₁ → Bool))
    (x : Q₂ → Bool) (i : Q₁) : liftPerm f σ x (f i) = σ (x ∘ f) i :=
  spliceBits_apply_range f x (σ (x ∘ f)) i

theorem liftPerm_apply_not_range (f : Q₁ ↪ Q₂) (σ : Equiv.Perm (Q₁ → Bool))
    (x : Q₂ → Bool) {q : Q₂} (hq : ∀ i : Q₁, f i ≠ q) : liftPerm f σ x q = x q :=
  spliceBits_apply_not_range f x (σ (x ∘ f)) hq

theorem liftPerm_symm_apply_range (f : Q₁ ↪ Q₂) (σ : Equiv.Perm (Q₁ → Bool))
    (x : Q₂ → Bool) (i : Q₁) : (liftPerm f σ).symm x (f i) = σ.symm (x ∘ f) i :=
  spliceBits_apply_range f x (σ.symm (x ∘ f)) i

/-- If `C.matrix = permMatrix σ`, then `(LayeredCircuit.embed f C).matrix =
permMatrix (liftPerm f σ)`. -/
theorem LayeredCircuit.embed_matrix_eq_permMatrix [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂]
    [DecidableEq Q₂] (f : Q₁ ↪ Q₂) {C : LayeredCircuit Q₁} {σ : Equiv.Perm (Q₁ → Bool)}
    (hC : C.matrix = permMatrix σ) :
    (LayeredCircuit.embed f C).matrix = permMatrix (liftPerm f σ) := by
  ext y x
  rw [LayeredCircuit.embed_matrix_apply, hC, permMatrix_apply, permMatrix_apply]
  by_cases hout : ∀ q, (∀ i, f i ≠ q) → y q = x q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hout)]
    have hiff : (y ∘ f = σ (x ∘ f)) ↔ (y = liftPerm f σ x) := by
      constructor
      · intro h; funext q
        by_cases hex : ∃ i : Q₁, f i = q
        · obtain ⟨i, rfl⟩ := hex
          rw [liftPerm_apply_range]; exact congr_fun h i
        · push Not at hex
          rw [liftPerm_apply_not_range f σ x hex]; exact hout q hex
      · intro h; funext i
        have := congr_fun h (f i)
        rw [liftPerm_apply_range] at this
        exact this
    by_cases h1 : y = liftPerm f σ x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h1)),
        ite_eq_left_of_eq_true _ _ (eq_true h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h1)),
        ite_eq_right_of_eq_false _ _ (eq_false h1)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hout)]
    have hne : y ≠ liftPerm f σ x := fun h ↦ hout fun q hq ↦ by
      have := congr_fun h q
      rw [liftPerm_apply_not_range f σ x hq] at this
      exact this
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

end PermutationMatrices

section ClassicalHamiltonians

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Uniform magnetic field Hamiltonian `H₁(S) = - ∑_{q ∈ S} Z_q` (`main.tex:412`). -/
noncomputable def uniformMagneticField (S : Finset Q) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  - ∑ q ∈ S, pauliZAt q

theorem uniformMagneticField_eq (S : Finset Q) :
    uniformMagneticField S = - ∑ q ∈ S, pauliZAt q := by
  rfl

/-- Energy function of `uniformMagneticField S`. -/
def uniformMagneticFieldEnergy (S : Finset Q) (x : Q → Bool) : ℝ :=
  - ∑ q ∈ S, signVal (x q)

/-- `uniformMagneticField S` is diagonal with eigenvalues `uniformMagneticFieldEnergy S`. -/
theorem uniformMagneticField_eq_diagonal (S : Finset Q) :
    uniformMagneticField S = Matrix.diagonal fun x ↦ (uniformMagneticFieldEnergy S x : ℂ) := by
  ext y x
  rw [uniformMagneticField, Matrix.neg_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  have hdot : ∀ q : Q, (Pi.single q true : Q → Bool) ⬝ᵥ x = x q := by
    intro q
    change ∑ j : Q, (Pi.single q true : Q → Bool) j * x j = x q
    rw [Finset.sum_eq_single q
      (fun j _ hj ↦ by rw [single_true_eq_of_ne hj]; cases x j <;> decide)
      (by simp)]
    rw [single_true_eq_same q]; cases x q <;> decide
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, uniformMagneticFieldEnergy, Complex.ofReal_neg, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pauliZAt_eq_pauliZPow, pauliZPow_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), hdot q]
  · simp only [hyx, ↓reduceIte]
    have h0 : ∑ q ∈ S, pauliZAt q y x = 0 := Finset.sum_eq_zero fun q _ ↦ by
      rw [pauliZAt_eq_pauliZPow, pauliZPow_apply, ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    rw [h0, neg_zero]

/-- `uniformMagneticField S` is Hermitian. -/
theorem uniformMagneticField_isHermitian (S : Finset Q) :
    (uniformMagneticField S).IsHermitian := by
  rw [uniformMagneticField_eq_diagonal]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ by simp)

/-- Parity-check Hamiltonian `H_PC(S) = - ∑_{q ∈ S} Z_q - ∏_{q ∈ S} Z_q`
(`main.tex:300, 424`). -/
noncomputable def parityCheckHam (S : Finset Q) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  -(∑ q ∈ S, pauliZAt q) - pauliZPow (maskOfFinset S)

theorem parityCheckHam_eq (S : Finset Q) :
    parityCheckHam S = -(∑ q ∈ S, pauliZAt q) - pauliZPow (maskOfFinset S) := by
  rfl

/-- Energy function of `parityCheckHam S`. -/
def parityCheckEnergy (S : Finset Q) (x : Q → Bool) : ℝ :=
  -(∑ q ∈ S, signVal (x q)) - signVal (maskOfFinset S ⬝ᵥ x)

theorem parityCheckEnergy_eq (S : Finset Q) (x : Q → Bool) :
    parityCheckEnergy S x = -(∑ q ∈ S, signVal (x q)) - signVal (maskOfFinset S ⬝ᵥ x) := by
  rfl

/-- `parityCheckHam S` is diagonal with eigenvalues `parityCheckEnergy S`. -/
theorem parityCheckHam_eq_diagonal (S : Finset Q) :
    parityCheckHam S = Matrix.diagonal fun x ↦ (parityCheckEnergy S x : ℂ) := by
  have hU := uniformMagneticField_eq_diagonal S
  ext y x
  have h1 := congr_fun (congr_fun hU y) x
  rw [uniformMagneticField, Matrix.diagonal_apply] at h1
  rw [parityCheckHam, Matrix.sub_apply, h1, pauliZPow_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [uniformMagneticFieldEnergy, parityCheckEnergy]
  · simp [hyx]

/-- `parityCheckHam S` is Hermitian. -/
theorem parityCheckHam_isHermitian (S : Finset Q) : (parityCheckHam S).IsHermitian := by
  rw [parityCheckHam_eq_diagonal]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ by simp)

/-- Parity check inner product `maskOfFinset S ⬝ᵥ x` equals the XOR sum `∑ q ∈ S, x q`. -/
theorem maskOfFinset_dotProduct (S : Finset Q) (x : Q → Bool) :
    maskOfFinset S ⬝ᵥ x = ∑ q ∈ S, x q := by
  change ∑ q ∈ Finset.univ, maskOfFinset S q * x q = ∑ q ∈ S, x q
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun q _ hq ↦ by
    simp only [maskOfFinset_apply, hq, decide_false]
    cases x q <;> decide)]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  simp only [maskOfFinset_apply, hq, decide_true]
  cases x q <;> decide

/-- Product of single-qubit gates in a duplicate-free list acting on `zeroState Q`. -/
theorem singleQubitLayer_apply_zeroState {qs : List Q} (hnd : qs.Nodup) (U : Q → Gate 1)
    (x : Q → Bool) :
    (unitaryEquiv (GateLayer.unitary (qs.map fun q ↦ LocalGate.one q (U q)))
      (zeroState Q)).ofLp x =
      if ∀ q, q ∉ qs → x q = false then
        ∏ q ∈ qs.toFinset,
          (U q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x q) (fun _ ↦ false)
      else 0 := by
  induction qs generalizing x with
  | nil =>
    simp only [List.map_nil, GateLayer.unitary_nil, unitaryEquiv_apply_ofLp, OneMemClass.coe_one,
      Matrix.one_apply, List.not_mem_nil, not_false_eq_true, forall_const, List.toFinset_nil,
      Finset.prod_empty]
    rw [Finset.sum_eq_single x (fun w _ hw ↦ by simp [hw.symm]) (by simp)]
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul, zeroState_apply]
    have hiff : (x = fun _ ↦ false) ↔ (∀ q : Q, x q = false) :=
      ⟨fun h q ↦ congr_fun h q, fun h ↦ funext h⟩
    by_cases hx : ∀ q : Q, x q = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hx)),
        ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp hx)),
        ite_eq_right_of_eq_false _ _ (eq_false hx)]
  | cons q rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hqrest, hnd_rest⟩
    let gq : LocalGate Q := LocalGate.one q (U q)
    let Lrest : GateLayer Q := rest.map fun r ↦ LocalGate.one r (U r)
    have hcomm : Commute Lrest.matrix gq.matrix := by
      have : ∀ (rs : List Q), q ∉ rs →
          Commute (GateLayer.matrix (rs.map fun r ↦ LocalGate.one r (U r))) gq.matrix := by
        intro rs hrs
        induction rs with
        | nil => simp [Commute, SemiconjBy]
        | cons r rs' ihrs =>
          have hqr : r ≠ q := fun h ↦ hrs (by simp [h])
          have hqrs' : q ∉ rs' := fun h ↦ hrs (by simp [h])
          have hc1 : Commute (LocalGate.one r (U r)).matrix gq.matrix :=
            LocalGate.commute_of_disjoint (by simp [gq, hqr])
          simp only [List.map_cons, GateLayer.matrix_cons]
          exact (ihrs hqrs').mul_left hc1
      exact this rest hqrest
    have hunit : GateLayer.unitary (gq :: Lrest) = gq.unitary * Lrest.unitary := by
      apply Subtype.ext
      simp only [GateLayer.unitary_cons, Submonoid.coe_mul, GateLayer.coe_unitary,
        LocalGate.coe_unitary]
      exact hcomm.eq
    change (unitaryEquiv (GateLayer.unitary (gq :: Lrest)) (zeroState Q)).ofLp x = _
    rw [hunit, unitaryEquiv_mul_apply, unitaryEquiv_apply_ofLp]
    let x0 : Q → Bool := Function.update x q false
    have hzero : ∀ w : Q → Bool, w ≠ x0 →
        (gq.unitary : Matrix _ _ ℂ) x w *
          (unitaryEquiv Lrest.unitary (zeroState Q)).ofLp w = 0 := by
      intro w hwx0
      by_cases hwq : w q = false
      · have hdiff : ∃ j, j ≠ q ∧ x j ≠ w j := by
          by_contra h; push Not at h
          apply hwx0; funext j
          by_cases hj : j = q
          · subst hj; simp [x0, hwq]
          · simp [x0, Function.update_of_ne hj, (h j hj).symm]
        obtain ⟨j, hjq, hjne⟩ := hdiff
        have hnc : ¬ ∀ k, k ≠ q → x k = w k := fun h ↦ hjne (h j hjq)
        rw [LocalGate.coe_unitary, LocalGate.matrix_one_apply,
          ite_eq_right_of_eq_false _ _ (eq_false hnc), zero_mul]
      · have hw_zero : (unitaryEquiv Lrest.unitary (zeroState Q)).ofLp w = 0 := by
          rw [ih hnd_rest w]
          have hnot : ¬ ∀ r, r ∉ rest → w r = false := fun h ↦ hwq (h q hqrest)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        rw [hw_zero, mul_zero]
    rw [Finset.sum_eq_single x0 (fun w _ hw ↦ hzero w hw) (by simp)]
    have hcond : ∀ j, j ≠ q → x j = x0 j := fun j hj ↦ by simp [x0, Function.update_of_ne hj]
    rw [LocalGate.coe_unitary, LocalGate.matrix_one_apply,
      ite_eq_left_of_eq_true _ _ (eq_true hcond), ih hnd_rest x0]
    have hx0q : x0 q = false := by simp [x0]
    rw [hx0q]
    have hiff : (∀ r, r ∉ rest → x0 r = false) ↔ (∀ r, r ∉ q :: rest → x r = false) := by
      constructor
      · intro h r hr
        have hrq : r ≠ q := fun heq ↦ hr (by simp [heq])
        have hrrest : r ∉ rest := fun hmem ↦ hr (by simp [hmem])
        simpa [x0, Function.update_of_ne hrq] using h r hrrest
      · intro h r hr
        by_cases hrq : r = q
        · subst hrq; exact hx0q
        · simp only [x0, Function.update_of_ne hrq]
          exact h r (by simp [hrq, hr])
    by_cases hall : ∀ r, r ∉ q :: rest → x r = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hall)),
        ite_eq_left_of_eq_true _ _ (eq_true hall)]
      have hqmem : q ∉ rest.toFinset := by simpa using hqrest
      rw [List.toFinset_cons, Finset.prod_insert hqmem]
      congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrq : r ≠ q := fun h ↦ hqmem (h ▸ hr)
      simp [x0, Function.update_of_ne hrq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp hall)),
        ite_eq_right_of_eq_false _ _ (eq_false hall), mul_zero]

/-- Depth-1 `Y`-rotation layer sampling `uniformMagneticField S` at inverse temperature `β`
(`main.tex:322-327, 428`): angle `arctan(exp(-β))` on `q ∈ S` and `π / 4` on `q ∉ S`. -/
noncomputable def ryMagneticFieldLayer (S : Finset Q) (β : ℝ) : GateLayer Q :=
  (Finset.univ : Finset Q).toList.map fun q ↦
    LocalGate.one q (ryGate (if q ∈ S then Real.arctan (Real.exp (-β)) else Real.pi / 4))

theorem isDisjointLayer_ryMagneticFieldLayer (S : Finset Q) (β : ℝ) :
    IsDisjointLayer (ryMagneticFieldLayer S β) := by
  rw [isDisjointLayer_iff, ryMagneticFieldLayer, List.pairwise_map]
  exact (Finset.nodup_toList Finset.univ).imp fun h ↦ by simp [h]

theorem isValidLayeredCircuit_ryMagneticField (S : Finset Q) (β : ℝ) :
    IsValidLayeredCircuit [ryMagneticFieldLayer S β] := by
  rw [isValidLayeredCircuit_iff]
  intro L hL
  rw [List.mem_singleton] at hL
  subst hL
  exact isDisjointLayer_ryMagneticFieldLayer S β

private theorem ry_norm_sq_arctan (β : ℝ) (b : Bool) :
    ‖(ryGate (Real.arctan (Real.exp (-β))) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ b) (fun _ ↦ false)‖ ^ 2 =
      Real.exp (β * signVal b) / (Real.exp β + Real.exp (-β)) := by
  rw [ryGate_apply]
  have hepos : 0 < Real.exp (-β) := Real.exp_pos _
  have h1pos : 0 < 1 + (Real.exp (-β)) ^ 2 := by positivity
  have hmul : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add]; simp
  have hden : Real.exp β + Real.exp (-β) = Real.exp β * (1 + (Real.exp (-β)) ^ 2) := by
    have hsq : Real.exp β * (Real.exp (-β)) ^ 2 = Real.exp (-β) := by
      calc Real.exp β * (Real.exp (-β)) ^ 2
          = (Real.exp β * Real.exp (-β)) * Real.exp (-β) := by ring
        _ = Real.exp (-β) := by rw [hmul, one_mul]
    rw [mul_add, mul_one, hsq]
  cases b
  · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.cos_arctan,
      signVal_false, mul_one]
    rw [div_pow, one_pow, Real.sq_sqrt h1pos.le, hden, div_mul_eq_div_div,
      div_self (Real.exp_pos β).ne']
  · simp only [Bool.true_eq_false, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sin_arctan, div_pow, Real.sq_sqrt h1pos.le, signVal_true, mul_neg, mul_one]
    rw [hden]
    field_simp [(Real.exp_pos β).ne', h1pos.ne']
    rw [mul_comm, hmul]

private theorem ry_norm_sq_pi_div_four (b : Bool) :
    ‖(ryGate (Real.pi / 4) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ b) (fun _ ↦ false)‖ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [ryGate_apply]
  cases b
  · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.cos_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  · simp only [Bool.true_eq_false, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sin_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num

/-- Partition function factorization for `uniformMagneticField S`. -/
theorem sum_exp_uniformMagneticField (S : Finset Q) (β : ℝ) :
    ∑ y : Q → Bool, Real.exp (-β * uniformMagneticFieldEnergy S y) =
      ∏ q : Q, if q ∈ S then Real.exp β + Real.exp (-β) else 2 := by
  have hterm : ∀ y : Q → Bool,
      Real.exp (-β * uniformMagneticFieldEnergy S y) =
        ∏ q : Q, if q ∈ S then Real.exp (β * signVal (y q)) else 1 := by
    intro y
    rw [uniformMagneticFieldEnergy, mul_neg, neg_mul, neg_neg, Finset.mul_sum, Real.exp_sum,
      Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext q; simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun q b ↦ if q ∈ S then Real.exp (β * signVal b) else (1 : ℝ))]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hbool : ∀ f : Bool → ℝ, ∑ b : Bool, f b = f false + f true := fun f ↦ by
    rw [Fintype.sum_bool, add_comm]
  rw [hbool]
  by_cases hq : q ∈ S
  · simp [hq, signVal_false, signVal_true]
  · simp [hq]; norm_num

/-- Appendix A (`main.tex:428`, Section 5 `main.tex:322-327`): a depth-1 layer of single-qubit `R_Y`
rotations followed by simultaneous computational-basis measurement prepares the exact Gibbs state
of `uniformMagneticField S` at any inverse temperature `β`. -/
theorem gibbsSampleState_uniformMagneticField (S : Finset Q) (β : ℝ) :
    gibbsSampleState [ryMagneticFieldLayer S β] [] =
      gibbsDensity (uniformMagneticField S) β := by
  refine gibbsSampleState_eq_gibbsDensity [ryMagneticFieldLayer S β] []
    (uniformMagneticFieldEnergy S) (uniformMagneticField S) β ?_ ?_
  · intro x
    have hunit : LayeredCircuit.unitary [ryMagneticFieldLayer S β] =
        (ryMagneticFieldLayer S β).unitary := by simp
    rw [hunit, ryMagneticFieldLayer, singleQubitLayer_apply_zeroState
      (Finset.nodup_toList Finset.univ)]
    have hall : ∀ q : Q, q ∉ (Finset.univ : Finset Q).toList → x q = false :=
      fun q hq ↦ absurd (Finset.mem_toList.mpr (Finset.mem_univ q)) hq
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    have hfin : (Finset.univ : Finset Q).toList.toFinset = Finset.univ := by
      ext q; simp
    rw [hfin, norm_prod, ← Finset.prod_pow]
    have hfactor : ∀ q : Q,
        ‖(ryGate (if q ∈ S then Real.arctan (Real.exp (-β)) else Real.pi / 4) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x q) (fun _ ↦ false)‖ ^ 2 =
          (if q ∈ S then Real.exp (β * signVal (x q)) else 1) /
            (if q ∈ S then Real.exp β + Real.exp (-β) else 2) := by
      intro q
      by_cases hq : q ∈ S
      · simp only [hq, ↓reduceIte]
        exact ry_norm_sq_arctan β (x q)
      · simp only [hq, ↓reduceIte, one_div]
        exact ry_norm_sq_pi_div_four (x q)
    simp_rw [hfactor]
    rw [Finset.prod_div_distrib, sum_exp_uniformMagneticField]
    congr 1
    rw [uniformMagneticFieldEnergy, mul_neg, neg_mul, neg_neg, Finset.mul_sum, Real.exp_sum,
      Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext q; simp
  · simp [uniformMagneticField_eq_diagonal]

end ClassicalHamiltonians

section AppendixAEquivalences

/-- 1D Ising chain with magnetic field at one end `H₂ = - ∑_{i < n-1} Z_i Z_{i+1} - Z_{n-1}`
(`main.tex:416`). -/
noncomputable def isingChainOneEnd (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  if h : 1 ≤ n then
    -(∑ i : Fin (n - 1),
        pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) -
      pauliZAt (⟨n - 1, by omega⟩ : Fin n)
  else 0

/-- 1D Ising loop on `n` qubits `H₃ = - ∑_{i : Fin n} Z_i Z_{(i+1) mod n}` (`main.tex:420`,
with the leading minus sign required by `main.tex:436`). -/
noncomputable def isingLoop (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  if h : 2 ≤ n then
    - ∑ i : Fin n, pauliZAt i * pauliZAt ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  else 0

theorem isingLoop_eq (n : ℕ) (hn : 2 ≤ n) :
    isingLoop n =
      - ∑ i : Fin n, pauliZAt i * pauliZAt ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  rw [isingLoop, dite_eq_left hn]

/-- 1D Ising chain with magnetic fields at both ends on the first `n - 1` of `n` qubits
`H₀ = - ∑_{i < n-2} Z_i Z_{i+1} - Z_{n-2} - Z_0` (`main.tex:434`). -/
noncomputable def isingChainBothEnds (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  if h : 2 ≤ n then
    -(∑ i : Fin (n - 2),
        pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) -
      pauliZAt (⟨n - 2, by omega⟩ : Fin n) - pauliZAt (⟨0, by omega⟩ : Fin n)
  else 0

theorem isingChainBothEnds_eq (n : ℕ) (hn : 2 ≤ n) :
    isingChainBothEnds n =
      -(∑ i : Fin (n - 2),
          pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) -
        pauliZAt (⟨n - 2, by omega⟩ : Fin n) - pauliZAt (⟨0, by omega⟩ : Fin n) := by
  rw [isingChainBothEnds, dite_eq_left hn]

/-- Parity-check Hamiltonian `H₄ = - ∑_{i < n-1} Z_i - ∏_{i < n-1} Z_i` on `n` qubits
(`main.tex:424`). -/
noncomputable def parityCheckHamFin (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  parityCheckHam (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < n)

theorem parityCheckHamFin_eq (n : ℕ) :
    parityCheckHamFin n = parityCheckHam (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < n) := by
  rfl

/-- `isingLoop n` is Hermitian. -/
theorem isingLoop_isHermitian (n : ℕ) : (isingLoop n).IsHermitian := by
  unfold isingLoop
  split_ifs with h
  · rw [Matrix.IsHermitian, conjTranspose_neg, conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_mul, (pauliZAt_isHermitian _).eq, (pauliZAt_isHermitian _).eq,
      (commute_pauliZAt _ _).eq]
  · exact Matrix.isHermitian_zero

/-- Sequential `CX` list `[CX(1, 0), CX(2, 1), ..., CX(n-1, n-2)]` (`main.tex:430, 436`). -/
def seqXorLayer (n : ℕ) : CXLayer (Fin n) :=
  List.ofFn fun j : Fin (n - 1) ↦ (⟨j.1 + 1, by omega⟩, ⟨j.1, by omega⟩)

/-- Fan-out commuting `CX` layer `[CX(n-1, 0), ..., CX(n-1, n-2)]` (`main.tex:436`). -/
def fanOutLayer (n : ℕ) : CXLayer (Fin n) :=
  if h : 1 ≤ n then
    List.ofFn fun i : Fin (n - 1) ↦ (⟨n - 1, by omega⟩, ⟨i.1, by omega⟩)
  else []

theorem fanOutLayer_eq (n : ℕ) (hn : 1 ≤ n) :
    fanOutLayer n = List.ofFn fun i : Fin (n - 1) ↦ (⟨n - 1, by omega⟩, ⟨i.1, by omega⟩) := by
  rw [fanOutLayer, dite_eq_left hn]

theorem isCommutingCXLayer_fanOutLayer (n : ℕ) : IsCommutingCXLayer (fanOutLayer n) := by
  unfold fanOutLayer
  split_ifs with h
  · constructor
    · intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      intro heq
      have := congr_arg Fin.val heq
      dsimp at this; omega
    · intro p hp q hq
      rw [List.mem_ofFn] at hp hq
      obtain ⟨i, rfl⟩ := hp
      obtain ⟨j, rfl⟩ := hq
      intro heq
      have := congr_arg Fin.val heq
      dsimp at this; omega
  · exact ⟨fun _ hp ↦ absurd hp (by simp), fun _ hp ↦ absurd hp (by simp)⟩

private theorem cxLayerMatrix_conj_sum {Q : Type*} [Fintype Q] [DecidableEq Q]
    (L : CXLayer Q) {ι : Type*} (s : Finset ι) (f : ι → Matrix (Q → Bool) (Q → Bool) ℂ) :
    cxLayerMatrix L * (∑ i ∈ s, f i) * (cxLayerMatrix L)ᴴ =
      ∑ i ∈ s, cxLayerMatrix L * f i * (cxLayerMatrix L)ᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

private theorem cxLayerMatrix_conj_neg {Q : Type*} [Fintype Q] [DecidableEq Q]
    (L : CXLayer Q) (A : Matrix (Q → Bool) (Q → Bool) ℂ) :
    cxLayerMatrix L * (-A) * (cxLayerMatrix L)ᴴ = -(cxLayerMatrix L * A * (cxLayerMatrix L)ᴴ) := by
  rw [Matrix.mul_neg, Matrix.neg_mul]

private theorem cxLayerMatrix_conj_sub {Q : Type*} [Fintype Q] [DecidableEq Q]
    (L : CXLayer Q) (A B : Matrix (Q → Bool) (Q → Bool) ℂ) :
    cxLayerMatrix L * (A - B) * (cxLayerMatrix L)ᴴ =
      cxLayerMatrix L * A * (cxLayerMatrix L)ᴴ - cxLayerMatrix L * B * (cxLayerMatrix L)ᴴ := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

private theorem cxLayerZAction_of_target_false {Q : Type*} [DecidableEq Q] {L : CXLayer Q}
    {b : Q → Bool} (h : ∀ p ∈ L, b p.2 = false) :
    cxLayerZAction L b = b := by
  induction L with
  | nil => exact cxLayerZAction_nil b
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [cxLayerZAction_cons]
    have ht : b t = false := h (c, t) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, b q.2 = false := fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    by_cases hne : c ≠ t
    · rw [dite_eq_left hne]
      have hfix : cxPerm t c hne.symm b = b := by
        funext q
        rw [cxPerm_apply]
        by_cases hqc : q = c
        · subst hqc; simp only [Function.update_self, ht]; cases b q <;> decide
        · simp [Function.update_of_ne hqc]
      rw [hfix]
      exact ih hrest
    · rw [dite_eq_right hne]
      exact ih hrest

private theorem seqXorLayer_split (n k : ℕ) (hk : k < n - 1) :
    seqXorLayer n =
      (List.ofFn fun j : Fin k ↦ (⟨j.1 + 1, by omega⟩, ⟨j.1, by omega⟩)) ++
        [(⟨k + 1, by omega⟩, ⟨k, by omega⟩)] ++
        (List.ofFn fun j : Fin (n - 1 - (k + 1)) ↦
          (⟨k + 1 + j.1 + 1, by omega⟩, ⟨k + 1 + j.1, by omega⟩)) := by
  apply List.ext_getElem
  · simp [seqXorLayer]; omega
  · intro i hi₁ hi₂
    simp only [seqXorLayer, List.getElem_ofFn, List.getElem_append, List.length_append,
      List.length_ofFn, List.length_singleton]
    by_cases h1 : i < k
    · have h2 : i < k + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : i < k + 1
      · have hik : i = k := by omega
        subst hik
        simp [h2]
      · simp only [h2, ↓reduceDIte]
        ext <;> dsimp <;> omega

private theorem seqXorLayer_zAction_bond (n : ℕ) (k : Fin (n - 1)) :
    cxLayerZAction (seqXorLayer n)
        (Pi.single (⟨k.1, by omega⟩ : Fin n) true + Pi.single (⟨k.1 + 1, by omega⟩ : Fin n) true) =
      Pi.single (⟨k.1, by omega⟩ : Fin n) true := by
  let a : Fin n := ⟨k.1, by omega⟩
  let b : Fin n := ⟨k.1 + 1, by omega⟩
  have hab : b ≠ a := fun h ↦ by have := congr_arg Fin.val h; dsimp [a, b] at this; omega
  rw [seqXorLayer_split n k.1 k.2, cxLayerZAction_append, cxLayerZAction_append]
  have h1 : cxLayerZAction (List.ofFn fun j : Fin k.1 ↦ (⟨j.1 + 1, by omega⟩, ⟨j.1, by omega⟩))
      (Pi.single a true + Pi.single b true) = Pi.single a true + Pi.single b true := by
    refine cxLayerZAction_of_target_false fun p hp ↦ ?_
    rw [List.mem_ofFn] at hp; obtain ⟨j, rfl⟩ := hp
    have hja : (⟨j.1, by omega⟩ : Fin n) ≠ a := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [a] at this; omega
    have hjb : (⟨j.1, by omega⟩ : Fin n) ≠ b := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [b] at this; omega
    change ((Pi.single a true : Fin n → Bool) ⟨j.1, by omega⟩ ^^
      (Pi.single b true : Fin n → Bool) ⟨j.1, by omega⟩) = false
    rw [single_true_eq_of_ne hja, single_true_eq_of_ne hjb]; rfl
  rw [h1]
  have h2 : cxLayerZAction [(b, a)] (Pi.single a true + Pi.single b true) = Pi.single a true := by
    rw [cxLayerZAction_cons, dite_eq_left hab, cxLayerZAction_nil]
    funext q
    rw [cxPerm_apply]
    by_cases hqb : q = b
    · subst hqb
      simp only [Function.update_self, Pi.add_apply]
      rw [single_true_eq_of_ne hab, single_true_eq_same b, single_true_eq_same a,
        single_true_eq_of_ne hab.symm]
      decide
    · simp only [Function.update_of_ne hqb, Pi.add_apply]
      rw [single_true_eq_of_ne hqb]
      cases (Pi.single a true : Fin n → Bool) q <;> decide
  rw [h2]
  refine cxLayerZAction_of_target_false fun p hp ↦ ?_
  rw [List.mem_ofFn] at hp; obtain ⟨j, rfl⟩ := hp
  have hja : (⟨k.1 + 1 + j.1, by omega⟩ : Fin n) ≠ a := fun h ↦ by
    have := congr_arg Fin.val h; dsimp [a] at this; omega
  exact single_true_eq_of_ne hja

/-- Appendix A (`main.tex:430`): sequential `CX(j+1, j)` (`j = 0, ..., n-2`) conjugates
`isingChainOneEnd n` (`H₂`) to `uniformMagneticField Finset.univ` (`H₁`). -/
theorem seqXor_conj_isingChainOneEnd (n : ℕ) (hn : 1 ≤ n) :
    cxLayerMatrix (seqXorLayer n) * isingChainOneEnd n * (cxLayerMatrix (seqXorLayer n))ᴴ =
      uniformMagneticField (Finset.univ : Finset (Fin n)) := by
  rw [isingChainOneEnd, dite_eq_left hn, cxLayerMatrix_conj_sub, cxLayerMatrix_conj_neg,
    cxLayerMatrix_conj_sum]
  have hlast : cxLayerMatrix (seqXorLayer n) * pauliZAt (⟨n - 1, by omega⟩ : Fin n) *
      (cxLayerMatrix (seqXorLayer n))ᴴ = pauliZAt (⟨n - 1, by omega⟩ : Fin n) := by
    rw [pauliZAt_eq_pauliZPow, cxLayerMatrix_conj_pauliZPow]
    congr 1
    refine cxLayerZAction_of_target_false fun p hp ↦ ?_
    rw [seqXorLayer, List.mem_ofFn] at hp; obtain ⟨j, rfl⟩ := hp
    have hne : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congr_arg Fin.val h; dsimp at this; omega
    exact single_true_eq_of_ne hne
  rw [hlast]
  have hbond : ∀ i : Fin (n - 1),
      cxLayerMatrix (seqXorLayer n) *
          (pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) *
          (cxLayerMatrix (seqXorLayer n))ᴴ =
        pauliZAt (⟨i.1, by omega⟩ : Fin n) := by
    intro i
    rw [pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul, cxLayerMatrix_conj_pauliZPow,
      seqXorLayer_zAction_bond n i, ← pauliZAt_eq_pauliZPow]
  simp_rw [hbond]
  rw [uniformMagneticField]
  have hsplit : ∑ q : Fin n, pauliZAt q =
      (∑ i : Fin (n - 1), pauliZAt (⟨i.1, by omega⟩ : Fin n)) +
        pauliZAt (⟨n - 1, by omega⟩ : Fin n) := by
    have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) :=
      Finset.mem_univ _
    rw [← Finset.sum_erase_add _ _ hlast_mem]
    congr 1
    refine (Finset.sum_nbij (fun i : Fin (n - 1) ↦ (⟨i.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_).symm
    · intro i _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro q hq
      have hne : q ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hq).1
      have hlt : q.1 < n - 1 := by
        have hqn := q.2; by_contra hc; apply hne; ext; dsimp; omega
      exact ⟨⟨q.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro _ _; rfl
  rw [hsplit, neg_add, sub_eq_add_neg]

private theorem seqXorLayer_zAction_wrap (n : ℕ) (hn : 2 ≤ n) :
    cxLayerZAction (seqXorLayer n)
        (Pi.single (⟨n - 1, by omega⟩ : Fin n) true + Pi.single (⟨0, by omega⟩ : Fin n) true) =
      maskOfFinset (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < n) := by
  have hstep : ∀ k : ℕ, (hk : k ≤ n - 1) →
      cxLayerZAction (List.ofFn fun j : Fin k ↦
          ((⟨j.1 + 1, by have := j.2; omega⟩ : Fin n), ⟨j.1, by have := j.2; omega⟩))
        (Pi.single (⟨n - 1, by omega⟩ : Fin n) true + Pi.single (⟨0, by omega⟩ : Fin n) true) =
        fun i : Fin n ↦ decide (i.1 ≤ k) + decide (i.1 = n - 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [List.ofFn_zero, cxLayerZAction_nil]
      funext i
      let z0 : Fin n := ⟨0, by omega⟩
      let zn : Fin n := ⟨n - 1, by omega⟩
      change ((Pi.single zn true : Fin n → Bool) i ^^ (Pi.single z0 true : Fin n → Bool) i) =
        (decide (i.1 ≤ 0) ^^ decide (i.1 = n - 1))
      by_cases h0 : i = z0
      · subst h0
        have hne : z0 ≠ zn := fun h ↦ by have := congr_arg Fin.val h; dsimp [z0, zn] at this; omega
        rw [single_true_eq_of_ne hne, single_true_eq_same z0]
        simp [z0, show (0 : ℕ) ≠ n - 1 by omega]
      · by_cases hlast : i = zn
        · subst hlast
          rw [single_true_eq_same zn, single_true_eq_of_ne h0]
          simp [zn, show ¬ (n - 1 ≤ 0) by omega]
        · rw [single_true_eq_of_ne hlast, single_true_eq_of_ne h0]
          have h1 : ¬ (i.1 ≤ 0) := fun hle ↦ h0 (Fin.ext (by dsimp [z0]; omega))
          have h2 : i.1 ≠ n - 1 := fun heq ↦ hlast (Fin.ext (by dsimp [zn]; exact heq))
          simp [h1, h2]
    | succ k ih =>
      intro hk
      have hlist : (List.ofFn fun j : Fin (k + 1) ↦
            ((⟨j.1 + 1, by have := j.2; omega⟩ : Fin n), (⟨j.1, by have := j.2; omega⟩ : Fin n))) =
          (List.ofFn fun j : Fin k ↦
            ((⟨j.1 + 1, by have := j.2; omega⟩ : Fin n), (⟨j.1, by have := j.2; omega⟩ : Fin n))) ++
            [(⟨k + 1, by omega⟩, ⟨k, by omega⟩)] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hlist, cxLayerZAction_append, ih (by omega), cxLayerZAction_cons]
      have hne : (⟨k + 1, by omega⟩ : Fin n) ≠ ⟨k, by omega⟩ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp at this; omega
      rw [dite_eq_left hne, cxLayerZAction_nil]
      funext i
      rw [cxPerm_apply]
      by_cases hik : i = ⟨k + 1, by omega⟩
      · subst hik
        simp only [Function.update_self]
        change ((decide (k + 1 ≤ k) ^^ decide (k + 1 = n - 1)) ^^
          (decide (k ≤ k) ^^ decide (k = n - 1))) =
          (decide (k + 1 ≤ k + 1) ^^ decide (k + 1 = n - 1))
        have h1 : ¬ (k + 1 ≤ k) := by omega
        have h2 : k ≠ n - 1 := by omega
        simp only [h1, h2, le_refl, decide_false, decide_true]
        cases decide (k + 1 = n - 1) <;> decide
      · simp only [Function.update_of_ne hik]
        have hne_val : i.1 ≠ k + 1 := fun h ↦ hik (Fin.ext h)
        have hiff : (i.1 ≤ k) ↔ (i.1 ≤ k + 1) := by omega
        simp [hiff]
  have hfull := hstep (n - 1) le_rfl
  change cxLayerZAction (List.ofFn fun j : Fin (n - 1) ↦
    ((⟨j.1 + 1, by omega⟩ : Fin n), (⟨j.1, by omega⟩ : Fin n))) _ = _
  rw [hfull]
  funext i
  simp only [maskOfFinset_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  have hle : i.1 ≤ n - 1 := by omega
  change (decide (i.1 ≤ n - 1) ^^ decide (i.1 = n - 1)) = decide (i.1 + 1 < n)
  simp only [hle, decide_true]
  by_cases hlt : i.1 + 1 < n
  · have hne : i.1 ≠ n - 1 := by omega
    simp [hlt, hne]
  · have heq : i.1 = n - 1 := by omega
    simp [heq]; omega

/-- Appendix A (`main.tex:436`): sequential `CX(j+1, j)` (`j = 0, ..., n-2`) conjugates
`isingLoop n` (`H₃`) to `parityCheckHamFin n` (`H₄`) for all `n ≥ 2`. -/
theorem seqXor_conj_isingLoop (n : ℕ) (hn : 2 ≤ n) :
    cxLayerMatrix (seqXorLayer n) * isingLoop n * (cxLayerMatrix (seqXorLayer n))ᴴ =
      parityCheckHamFin n := by
  rw [isingLoop, dite_eq_left hn, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_sum]
  have hsplit : ∑ i : Fin n,
        cxLayerMatrix (seqXorLayer n) *
          (pauliZAt i * pauliZAt ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) *
          (cxLayerMatrix (seqXorLayer n))ᴴ =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n), pauliZAt i) +
        pauliZPow (maskOfFinset (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < n)) := by
    have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) :=
      Finset.mem_univ _
    rw [← Finset.sum_erase_add _ _ hlast_mem]
    congr 1
    · have herase : (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩ =
          Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
          true_and, ne_eq, Fin.ext_iff]
        omega
      rw [herase]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i.1 + 1 < n := (Finset.mem_filter.mp hi).2
      have hmod : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.1 + 1, hilt⟩ := by
        ext; exact Nat.mod_eq_of_lt hilt
      rw [hmod, pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul,
        cxLayerMatrix_conj_pauliZPow]
      have hact := seqXorLayer_zAction_bond n ⟨i.1, by omega⟩
      have hi_eq : (⟨i.1, by omega⟩ : Fin n) = i := by ext; rfl
      rw [hi_eq] at hact
      rw [hact, ← pauliZAt_eq_pauliZPow]
    · have hmod : (⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; dsimp; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [hmod, pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul,
        cxLayerMatrix_conj_pauliZPow, seqXorLayer_zAction_wrap n hn]
  rw [hsplit, neg_add, ← sub_eq_add_neg, parityCheckHamFin, parityCheckHam]

private theorem fanOutLayer_zAction (n : ℕ) (hn : 2 ≤ n) (b : Fin n → Bool) :
    cxLayerZAction (fanOutLayer n) b =
      Function.update b ⟨n - 1, by omega⟩
        (b ⟨n - 1, by omega⟩ + ∑ i : Fin (n - 1), b ⟨i.1, by omega⟩) := by
  have h1 : 1 ≤ n := by omega
  rw [fanOutLayer, dite_eq_left h1]
  have hstep : ∀ k : ℕ, (hk : k ≤ n - 1) →
      cxLayerZAction (List.ofFn fun i : Fin k ↦
          ((⟨n - 1, by omega⟩ : Fin n), ⟨i.1, by have := i.2; omega⟩)) b =
        Function.update b ⟨n - 1, by omega⟩
          (b ⟨n - 1, by omega⟩ + ∑ i : Fin k, b ⟨i.1, by have := i.2; omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [List.ofFn_zero, cxLayerZAction_nil]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      funext q
      by_cases hq : q = ⟨n - 1, by omega⟩
      · subst hq; simp
      · simp [Function.update_of_ne hq]
    | succ k ih =>
      intro hk
      have hlist : (List.ofFn fun i : Fin (k + 1) ↦
            ((⟨n - 1, by omega⟩ : Fin n), (⟨i.1, by have := i.2; omega⟩ : Fin n))) =
          (List.ofFn fun i : Fin k ↦
            ((⟨n - 1, by omega⟩ : Fin n), (⟨i.1, by have := i.2; omega⟩ : Fin n))) ++
            [(⟨n - 1, by omega⟩, ⟨k, by omega⟩)] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hlist, cxLayerZAction_append, ih (by omega), cxLayerZAction_cons]
      have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨k, by omega⟩ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp at this; omega
      rw [dite_eq_left hne, cxLayerZAction_nil]
      funext q
      rw [cxPerm_apply]
      by_cases hq : q = ⟨n - 1, by omega⟩
      · subst hq
        simp only [Function.update_self, Function.update_of_ne hne.symm, Fin.sum_univ_castSucc]
        change ((b ⟨n - 1, by omega⟩ + ∑ i : Fin k, b ⟨i.1, by have := i.2; omega⟩) +
            b ⟨k, by omega⟩) =
          b ⟨n - 1, by omega⟩ + ((∑ i : Fin k, b ⟨i.1, by have := i.2; omega⟩) + b ⟨k, by omega⟩)
        rw [add_assoc]
      · simp [Function.update_of_ne hq]
  exact hstep (n - 1) le_rfl

/-- Appendix A (`main.tex:436`, Section 5 `main.tex:366`): the commuting fan-out layer
`∏_{i < n-1} CX(n-1, i)` conjugates `isingChainBothEnds n` (`H₀`) to `isingLoop n` (`H₃`) for
every `n ≥ 2`. -/
theorem fanOut_conj_isingChainBothEnds (n : ℕ) (hn : 2 ≤ n) :
    cxLayerMatrix (fanOutLayer n) * isingChainBothEnds n * (cxLayerMatrix (fanOutLayer n))ᴴ =
      isingLoop n := by
  have hsingle : ∀ a : Fin (n - 1),
      cxLayerMatrix (fanOutLayer n) * pauliZAt (⟨a.1, by omega⟩ : Fin n) *
          (cxLayerMatrix (fanOutLayer n))ᴴ =
        pauliZAt (⟨a.1, by omega⟩ : Fin n) * pauliZAt (⟨n - 1, by omega⟩ : Fin n) := by
    intro a
    rw [pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul,
      cxLayerMatrix_conj_pauliZPow, fanOutLayer_zAction n hn]
    congr 1; funext q
    have hsum : ∑ i : Fin (n - 1),
        (Pi.single (⟨a.1, by omega⟩ : Fin n) true : Fin n → Bool) ⟨i.1, by omega⟩ = true := by
      rw [Finset.sum_eq_single a
        (fun i _ hi ↦ by
          have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨a.1, by omega⟩ :=
            fun h ↦ hi (Fin.ext (by simpa using congr_arg Fin.val h))
          exact single_true_eq_of_ne hne)
        (by simp)]
      exact single_true_eq_same (⟨a.1, by omega⟩ : Fin n)
    have hane : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨a.1, by omega⟩ := fun h ↦ by
      have := congr_arg Fin.val h; dsimp at this; omega
    by_cases hq : q = ⟨n - 1, by omega⟩
    · subst hq
      simp only [Function.update_self, hsum, Pi.add_apply]
      rw [single_true_eq_of_ne hane, single_true_eq_same]
    · simp only [Function.update_of_ne hq, Pi.add_apply]
      rw [single_true_eq_of_ne hq]
      cases (Pi.single (⟨a.1, by omega⟩ : Fin n) true : Fin n → Bool) q <;> decide
  have hbond : ∀ i : Fin (n - 2),
      cxLayerMatrix (fanOutLayer n) *
          (pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) *
          (cxLayerMatrix (fanOutLayer n))ᴴ =
        pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n) := by
    intro i
    have hUU : (cxLayerMatrix (fanOutLayer n))ᴴ * cxLayerMatrix (fanOutLayer n) = 1 := by
      simpa [star_eq_conjTranspose] using
        mem_unitaryGroup_iff'.mp (cxLayerMatrix_mem_unitaryGroup (fanOutLayer n))
    calc cxLayerMatrix (fanOutLayer n) *
            (pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) *
            (cxLayerMatrix (fanOutLayer n))ᴴ
        = (cxLayerMatrix (fanOutLayer n) * pauliZAt (⟨i.1, by omega⟩ : Fin n) *
            (cxLayerMatrix (fanOutLayer n))ᴴ) *
          (cxLayerMatrix (fanOutLayer n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n) *
            (cxLayerMatrix (fanOutLayer n))ᴴ) := by
          calc _ = cxLayerMatrix (fanOutLayer n) * pauliZAt (⟨i.1, by omega⟩ : Fin n) *
                (1 * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) *
                (cxLayerMatrix (fanOutLayer n))ᴴ := by simp [Matrix.mul_assoc]
            _ = cxLayerMatrix (fanOutLayer n) * pauliZAt (⟨i.1, by omega⟩ : Fin n) *
                (((cxLayerMatrix (fanOutLayer n))ᴴ * cxLayerMatrix (fanOutLayer n)) *
                  pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) *
                (cxLayerMatrix (fanOutLayer n))ᴴ := by rw [hUU]
            _ = _ := by simp [Matrix.mul_assoc]
      _ = (pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨n - 1, by omega⟩ : Fin n)) *
          (pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n) * pauliZAt (⟨n - 1, by omega⟩ : Fin n)) := by
          rw [hsingle ⟨i.1, by omega⟩, hsingle ⟨i.1 + 1, by omega⟩]
      _ = pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n) := by
          simp only [pauliZAt_eq_pauliZPow, pauliZPow_mul]
          congr 1; funext q
          simp only [Pi.add_apply]
          cases (Pi.single (⟨i.1, by omega⟩ : Fin n) true : Fin n → Bool) q <;>
            cases (Pi.single (⟨i.1 + 1, by omega⟩ : Fin n) true : Fin n → Bool) q <;>
            cases (Pi.single (⟨n - 1, by omega⟩ : Fin n) true : Fin n → Bool) q <;> decide
  rw [isingChainBothEnds, dite_eq_left hn, cxLayerMatrix_conj_sub, cxLayerMatrix_conj_sub,
    cxLayerMatrix_conj_neg, cxLayerMatrix_conj_sum]
  simp_rw [hbond]
  rw [hsingle ⟨n - 2, by omega⟩, hsingle ⟨0, by omega⟩, isingLoop, dite_eq_left hn]
  have hsplit : ∑ i : Fin n,
        pauliZAt i * pauliZAt ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
      (∑ i : Fin (n - 2),
          pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) +
        pauliZAt (⟨n - 2, by omega⟩ : Fin n) * pauliZAt (⟨n - 1, by omega⟩ : Fin n) +
        pauliZAt (⟨0, by omega⟩ : Fin n) * pauliZAt (⟨n - 1, by omega⟩ : Fin n) := by
    have hm1 : (⟨n - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hm2 : (⟨n - 2, by omega⟩ : Fin n) ∈
        (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩ :=
      Finset.mem_erase.mpr ⟨fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega,
        Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ hm1, ← Finset.sum_erase_add _ _ hm2]
    have hlast : pauliZAt (⟨n - 1, by omega⟩ : Fin n) *
          pauliZAt ⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ =
        pauliZAt (⟨0, by omega⟩ : Fin n) * pauliZAt (⟨n - 1, by omega⟩ : Fin n) := by
      have hmod : (⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; dsimp; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [hmod, (commute_pauliZAt _ _).eq]
    have hpenult : pauliZAt (⟨n - 2, by omega⟩ : Fin n) *
          pauliZAt ⟨((n - 2) + 1) % n, Nat.mod_lt _ (by omega)⟩ =
        pauliZAt (⟨n - 2, by omega⟩ : Fin n) * pauliZAt (⟨n - 1, by omega⟩ : Fin n) := by
      have hmod : (⟨((n - 2) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod]
    rw [hlast, hpenult]
    congr 2
    refine (Finset.sum_nbij (fun i : Fin (n - 2) ↦ (⟨i.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_).symm
    · intro i _
      refine Finset.mem_erase.mpr ⟨fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega,
        Finset.mem_erase.mpr ⟨fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega,
          Finset.mem_univ _⟩⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro q hq
      have hq2 : q ≠ ⟨n - 2, by omega⟩ := (Finset.mem_erase.mp hq).1
      have hq1 : q ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      have hlt : q.1 < n - 2 := by
        have hqn := q.2; by_contra hc
        by_cases h1 : q.1 = n - 1
        · exact hq1 (Fin.ext h1)
        · exact hq2 (Fin.ext (by dsimp; omega))
      exact ⟨⟨q.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _
      have hmod : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.1 + 1, by omega⟩ := by
        ext; exact Nat.mod_eq_of_lt (by have := i.2; omega)
      rw [hmod]
  rw [hsplit]
  abel

end AppendixAEquivalences

end Papers.arxiv_2511_10839
