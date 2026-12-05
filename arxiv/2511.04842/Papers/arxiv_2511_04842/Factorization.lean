module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Zhang, Yuntao Liu, "Security
   Evaluation of Quantum Circuit Split Compilation under an Oracle-Guided Attack",
   arXiv:2511.04842, https://arxiv.org/abs/2511.04842. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04842.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Entanglement-Block Tensor Factorization, Sensitization Soundness, and Noise Robustness

Formalization of the quantum-mechanical core of Section 4.2 of `arXiv:2511.04842`:

1. **Tensor factorization across entanglement blocks (§4.2.1, `main.tex:246–248`)**: Any Split-2
   circuit `C` for which `B` is block-closed (in particular, every entanglement block
   `B ∈ qubitBlocks C`) factorizes under `subsetSplitEquiv B` as a Kronecker product
   `U_B ⊗ₖ U_{Bᶜ}` of unitaries on `B` and `Bᶜ`.
2. **Block-level sensitization fidelity (§4.2.2, `main.tex:259–262`; Alg. 1 `main.tex:343–348`)**:
   Preparing `|I⟩ = S₁⁻¹ |Φ⟩` and `|I'⟩ = S₁⁻¹ |Φ'⟩` for normalized product states `|Φ⟩, |Φ'⟩`
   yields reduced oracle outputs on `Bᶜ` that are pure states with exact fidelity
   `∏_{q ∉ B} F(|φ_{π⁻¹ q}⟩, |φ'_{π⁻¹ q}⟩)`. This yields exact completeness (`F = 1` when
   `A = π⁻¹(B)`), exact soundness (`F ≥ 1 - ε ↔ A = π⁻¹(B)` under separated sensitization), and
   maximum separation (`1` vs `0`) under orthogonal sensitization.
3. **Noise robustness (§4.2.4, `main.tex:272`, §5.2 `main.tex:424`)**: Via data processing and the
   Fuchs–van de Graaf inequalities from `CslibFrontier`, bounded oracle trace-distance noise `δ`
   preserves strict separation across the threshold `1 - ε` (including `ε = 0.03`).
4. **Within-block permutation recovery (§4.2.3, `main.tex:266–269`; Alg. 1 `main.tex:350–357`)**:
   On any product intermediate state, the reduced state on `B` depends only on `σ⁻¹|_B`, and a
   single product probe with pairwise non-collinear single-qubit states uniquely identifies `π|_A`
   among all `|B|!` permutations.

## Main results

- `blockClosed_matrix_kronecker`: Kronecker factorization of block-closed circuits.
- `sensitization_fidelity_eq`, `sensitization_complete`, `sensitization_sound_iff`: exact
  sensitization fidelity, completeness, and soundness characterization.
- `noisy_sensitization_accept`, `noisy_sensitization_reject`: quantitative noise-robustness bounds.
- `blockPerm_unique_of_separating_probe`, `canonicalProbe_separating`: single-probe uniqueness
  of within-block permutation recovery.
-/

public section

namespace Papers.arxiv_2511_04842

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Placing gates on a subsystem and Kronecker factorization (§4.2.1) -/

/-- Bipartite splitting of bitstrings on a finite wire type `α` along a gate wire embedding. -/
private noncomputable def subSplitEquiv {α : Type*} [DecidableEq α] {k : ℕ}
    (A : Fin k ↪ α) : (α → Bool) ≃ (Fin k → Bool) × ({j : α // ¬∃ i, A i = j} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun j => ∃ i, A i = j) fun _ => Bool).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective A A.injective).symm (Equiv.refl _))
      (Equiv.refl _))

private theorem subSplitEquiv_apply_fst {α : Type*} [DecidableEq α] {k : ℕ}
    (A : Fin k ↪ α) (x : α → Bool) : (subSplitEquiv A x).1 = x ∘ A := by
  rfl

private theorem subSplitEquiv_apply_snd {α : Type*} [DecidableEq α] {k : ℕ}
    (A : Fin k ↪ α) (x : α → Bool) : (subSplitEquiv A x).2 = fun j => x j.1 := by
  rfl

/-- Placing a `k`-qubit gate unitary on a subsystem wire type `α`. -/
private noncomputable def placeOn {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (A : Fin k ↪ α) (U : Gate k) : unitaryGroup (α → Bool) ℂ :=
  ⟨((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix ({j : α // ¬∃ i, A i = j} → Bool) _ ℂ)).submatrix
      (subSplitEquiv A) (subSplitEquiv A),
    submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary U.2 (one_mem _))⟩

private theorem placeOn_apply {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (A : Fin k ↪ α) (U : Gate k) (y x : α → Bool) :
    (placeOn A U : Matrix _ _ ℂ) y x =
      if ∀ j : α, (¬∃ i, A i = j) → y j = x j then
        (U : Matrix _ _ ℂ) (y ∘ A) (x ∘ A)
      else 0 := by
  simp only [placeOn, submatrix_apply, kroneckerMap_apply, subSplitEquiv_apply_fst,
    subSplitEquiv_apply_snd, Matrix.one_apply, funext_iff, Subtype.forall]
  split_ifs <;> simp

/-- Wire embedding of `g` into `{j // j ∈ B}` when all wires lie in `B`. -/
private def wiresInEmb {m : ℕ} (B : Finset (Fin m)) (g : PlacedGate m)
    (hin : ∀ i, g.wires i ∈ B) : Fin g.arity ↪ {j : Fin m // j ∈ B} :=
  ⟨fun i => ⟨g.wires i, hin i⟩, fun _ _ heq => g.wires.injective (congrArg Subtype.val heq)⟩

/-- Wire embedding of `g` into `{j // j ∉ B}` when all wires lie outside `B`. -/
private def wiresOutEmb {m : ℕ} (B : Finset (Fin m)) (g : PlacedGate m)
    (hout : ∀ i, g.wires i ∉ B) : Fin g.arity ↪ {j : Fin m // j ∉ B} :=
  ⟨fun i => ⟨g.wires i, hout i⟩, fun _ _ heq => g.wires.injective (congrArg Subtype.val heq)⟩

/-- Unitary matrix of a single gate restricted to subsystem `B` (identity if not all its wires lie
in `B`). -/
private noncomputable def gateBlockOn {m : ℕ} (B : Finset (Fin m)) (g : PlacedGate m) :
    unitaryGroup ({j : Fin m // j ∈ B} → Bool) ℂ := by
  classical
  exact if h : ∀ i, g.wires i ∈ B then placeOn (wiresInEmb B g h) g.gate else 1

/-- Unitary matrix of a single gate restricted to subsystem `Bᶜ` (mutually exclusive with
`gateBlockOn`, so `0`-arity global-phase gates are accounted for exactly once). -/
private noncomputable def gateBlockCompl {m : ℕ} (B : Finset (Fin m)) (g : PlacedGate m) :
    unitaryGroup ({j : Fin m // j ∉ B} → Bool) ℂ := by
  classical
  exact if h : ¬(∀ i, g.wires i ∈ B) ∧ (∀ i, g.wires i ∉ B) then
    placeOn (wiresOutEmb B g h.2) g.gate
  else 1

private theorem gateBlockOn_of_in {m : ℕ} (B : Finset (Fin m)) (g : PlacedGate m)
    (hin : ∀ i, g.wires i ∈ B) :
    gateBlockOn B g = placeOn (wiresInEmb B g hin) g.gate := by
  classical
  unfold gateBlockOn
  split_ifs
  rfl

private theorem gateBlockOn_of_not_in {m : ℕ} (B : Finset (Fin m)) (g : PlacedGate m)
    (hnotin : ¬∀ i, g.wires i ∈ B) :
    gateBlockOn B g = 1 := by
  classical
  unfold gateBlockOn
  split_ifs
  rfl

private theorem gateBlockCompl_of_in {m : ℕ} (B : Finset (Fin m)) (g : PlacedGate m)
    (hin : ∀ i, g.wires i ∈ B) :
    gateBlockCompl B g = 1 := by
  classical
  unfold gateBlockCompl
  split_ifs with h
  · exact absurd hin h.1
  · rfl

private theorem gateBlockCompl_of_out {m : ℕ} (B : Finset (Fin m)) (g : PlacedGate m)
    (hnotin : ¬∀ i, g.wires i ∈ B) (hout : ∀ i, g.wires i ∉ B) :
    gateBlockCompl B g = placeOn (wiresOutEmb B g hout) g.gate := by
  classical
  unfold gateBlockCompl
  split_ifs with h
  · rfl
  · exact absurd ⟨hnotin, hout⟩ h

/-- The restricted unitary acting on qubits inside `B` for a circuit `C`. -/
noncomputable def blockUnitaryOn {m : ℕ} (C : Circuit m) (B : Finset (Fin m)) :
    unitaryGroup ({j : Fin m // j ∈ B} → Bool) ℂ :=
  match C with
  | [] => 1
  | g :: rest => blockUnitaryOn rest B * gateBlockOn B g

/-- The restricted unitary acting on qubits outside `B` for a circuit `C`. -/
noncomputable def blockUnitaryCompl {m : ℕ} (C : Circuit m) (B : Finset (Fin m)) :
    unitaryGroup ({j : Fin m // j ∉ B} → Bool) ℂ :=
  match C with
  | [] => 1
  | g :: rest => blockUnitaryCompl rest B * gateBlockCompl B g

private theorem gate_matrix_kronecker_of_in {m : ℕ} (B : Finset (Fin m)) (g : PlacedGate m)
    (hin : ∀ i, g.wires i ∈ B) :
    (g.matrix : Matrix _ _ ℂ).submatrix (subsetSplitEquiv B).symm (subsetSplitEquiv B).symm =
      (gateBlockOn B g : Matrix _ _ ℂ) ⊗ₖ (gateBlockCompl B g : Matrix _ _ ℂ) := by
  rw [gateBlockOn_of_in B g hin, gateBlockCompl_of_in B g hin]
  ext ⟨yB, yC⟩ ⟨xB, xC⟩
  simp only [submatrix_apply, kroneckerMap_apply, OneMemClass.coe_one, Matrix.one_apply,
    PlacedGate.matrix_apply, placeOn_apply]
  have hcompY : (subsetSplitEquiv B).symm (yB, yC) ∘ g.wires = yB ∘ wiresInEmb B g hin := by
    ext i
    exact subsetSplitEquiv_symm_mem B yB yC ⟨g.wires i, hin i⟩
  have hcompX : (subsetSplitEquiv B).symm (xB, xC) ∘ g.wires = xB ∘ wiresInEmb B g hin := by
    ext i
    exact subsetSplitEquiv_symm_mem B xB xC ⟨g.wires i, hin i⟩
  have hiff :
      (∀ j : Fin m, (¬∃ i, g.wires i = j) →
          (subsetSplitEquiv B).symm (yB, yC) j = (subsetSplitEquiv B).symm (xB, xC) j) ↔
        (∀ j : {j : Fin m // j ∈ B}, (¬∃ i, wiresInEmb B g hin i = j) → yB j = xB j) ∧
          yC = xC := by
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj' : ¬∃ i, g.wires i = j.1 := fun ⟨i, hi⟩ => hj ⟨i, Subtype.ext hi⟩
        have heq := h j.1 hj'
        rwa [subsetSplitEquiv_symm_mem, subsetSplitEquiv_symm_mem] at heq
      · ext j
        have hj' : ¬∃ i, g.wires i = j.1 := fun ⟨i, hi⟩ => j.2 (hi ▸ hin i)
        have heq := h j.1 hj'
        rwa [subsetSplitEquiv_symm_notMem, subsetSplitEquiv_symm_notMem] at heq
    · rintro ⟨hB, hC⟩ j hj
      by_cases hmem : j ∈ B
      · have hjB : ¬∃ i, wiresInEmb B g hin i = ⟨j, hmem⟩ :=
          fun ⟨i, hi⟩ => hj ⟨i, congrArg Subtype.val hi⟩
        simpa [subsetSplitEquiv_symm_mem B _ _ ⟨j, hmem⟩] using hB ⟨j, hmem⟩ hjB
      · simpa [subsetSplitEquiv_symm_notMem B _ _ ⟨j, hmem⟩] using congrFun hC ⟨j, hmem⟩
  by_cases hcond : ∀ j : Fin m, (¬∃ i, g.wires i = j) →
      (subsetSplitEquiv B).symm (yB, yC) j = (subsetSplitEquiv B).symm (xB, xC) j
  · obtain ⟨h1, h2⟩ := hiff.mp hcond
    rw [ite_eq_left_iff.mpr fun hn => absurd hcond hn,
      ite_eq_left_iff.mpr fun hn => absurd h1 hn,
      ite_eq_left_iff.mpr fun hn => absurd h2 hn, mul_one, hcompY, hcompX]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
    by_cases h1 : ∀ j : {j : Fin m // j ∈ B}, (¬∃ i, wiresInEmb B g hin i = j) → yB j = xB j
    · have h2 : yC ≠ xC := fun h2 => hcond (hiff.mpr ⟨h1, h2⟩)
      rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]

private theorem gate_matrix_kronecker_of_out {m : ℕ} (B : Finset (Fin m)) (g : PlacedGate m)
    (hnotin : ¬∀ i, g.wires i ∈ B) (hout : ∀ i, g.wires i ∉ B) :
    (g.matrix : Matrix _ _ ℂ).submatrix (subsetSplitEquiv B).symm (subsetSplitEquiv B).symm =
      (gateBlockOn B g : Matrix _ _ ℂ) ⊗ₖ (gateBlockCompl B g : Matrix _ _ ℂ) := by
  rw [gateBlockOn_of_not_in B g hnotin, gateBlockCompl_of_out B g hnotin hout]
  ext ⟨yB, yC⟩ ⟨xB, xC⟩
  simp only [submatrix_apply, kroneckerMap_apply, OneMemClass.coe_one, Matrix.one_apply,
    PlacedGate.matrix_apply, placeOn_apply]
  have hcompY : (subsetSplitEquiv B).symm (yB, yC) ∘ g.wires = yC ∘ wiresOutEmb B g hout := by
    ext i
    exact subsetSplitEquiv_symm_notMem B yB yC ⟨g.wires i, hout i⟩
  have hcompX : (subsetSplitEquiv B).symm (xB, xC) ∘ g.wires = xC ∘ wiresOutEmb B g hout := by
    ext i
    exact subsetSplitEquiv_symm_notMem B xB xC ⟨g.wires i, hout i⟩
  have hiff :
      (∀ j : Fin m, (¬∃ i, g.wires i = j) →
          (subsetSplitEquiv B).symm (yB, yC) j = (subsetSplitEquiv B).symm (xB, xC) j) ↔
        yB = xB ∧
          (∀ j : {j : Fin m // j ∉ B}, (¬∃ i, wiresOutEmb B g hout i = j) → yC j = xC j) := by
    constructor
    · intro h
      refine ⟨?_, fun j hj => ?_⟩
      · ext j
        have hj' : ¬∃ i, g.wires i = j.1 := fun ⟨i, hi⟩ => hout i (hi ▸ j.2)
        have heq := h j.1 hj'
        rwa [subsetSplitEquiv_symm_mem, subsetSplitEquiv_symm_mem] at heq
      · have hj' : ¬∃ i, g.wires i = j.1 := fun ⟨i, hi⟩ => hj ⟨i, Subtype.ext hi⟩
        have heq := h j.1 hj'
        rwa [subsetSplitEquiv_symm_notMem, subsetSplitEquiv_symm_notMem] at heq
    · rintro ⟨hB, hC⟩ j hj
      by_cases hmem : j ∈ B
      · simpa [subsetSplitEquiv_symm_mem B _ _ ⟨j, hmem⟩] using congrFun hB ⟨j, hmem⟩
      · have hjC : ¬∃ i, wiresOutEmb B g hout i = ⟨j, hmem⟩ :=
          fun ⟨i, hi⟩ => hj ⟨i, congrArg Subtype.val hi⟩
        simpa [subsetSplitEquiv_symm_notMem B _ _ ⟨j, hmem⟩] using hC ⟨j, hmem⟩ hjC
  by_cases hcond : ∀ j : Fin m, (¬∃ i, g.wires i = j) →
      (subsetSplitEquiv B).symm (yB, yC) j = (subsetSplitEquiv B).symm (xB, xC) j
  · obtain ⟨h1, h2⟩ := hiff.mp hcond
    rw [ite_eq_left_iff.mpr fun hn => absurd hcond hn,
      ite_eq_left_iff.mpr fun hn => absurd h1 hn,
      ite_eq_left_iff.mpr fun hn => absurd h2 hn, one_mul, hcompY, hcompX]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
    by_cases h1 : yB = xB
    · have h2 : ¬∀ j : {j : Fin m // j ∉ B}, (¬∃ i, wiresOutEmb B g hout i = j) → yC j = xC j :=
        fun h2 => hcond (hiff.mpr ⟨h1, h2⟩)
      rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]

/-- **Tensor factorization of block-closed circuits (§4.2.1, `main.tex:246–248`)**: if `B` is closed
under all gates of `C` (in particular, if `B ∈ qubitBlocks C`), then under `subsetSplitEquiv B`,
`C.matrix` factorizes as the Kronecker product `blockUnitaryOn C B ⊗ₖ blockUnitaryCompl C B`. -/
theorem blockClosed_matrix_kronecker {m : ℕ} (C : Circuit m) (B : Finset (Fin m))
    (hB : IsBlockClosed C B) :
    (C.matrix : Matrix _ _ ℂ).submatrix (subsetSplitEquiv B).symm (subsetSplitEquiv B).symm =
      (blockUnitaryOn C B : Matrix _ _ ℂ) ⊗ₖ (blockUnitaryCompl C B : Matrix _ _ ℂ) := by
  induction C with
  | nil =>
    simp [blockUnitaryOn, blockUnitaryCompl, Matrix.submatrix_one_equiv]
  | cons g rest ih =>
    rw [isBlockClosed_cons_iff] at hB
    obtain ⟨hg, hrest⟩ := hB
    simp only [Circuit.matrix_cons, blockUnitaryOn, blockUnitaryCompl, Submonoid.coe_mul]
    rw [← Matrix.submatrix_mul_equiv (e₂ := (subsetSplitEquiv B).symm), ih hrest]
    have hg_kron :
        (g.matrix : Matrix _ _ ℂ).submatrix (subsetSplitEquiv B).symm (subsetSplitEquiv B).symm =
          (gateBlockOn B g : Matrix _ _ ℂ) ⊗ₖ (gateBlockCompl B g : Matrix _ _ ℂ) := by
      by_cases hin : ∀ i, g.wires i ∈ B
      · exact gate_matrix_kronecker_of_in B g hin
      · rcases hg with hin' | hout
        · exact absurd hin' hin
        · exact gate_matrix_kronecker_of_out B g hin hout
    rw [hg_kron, Matrix.mul_kronecker_mul]

/-- Action of a block-closed circuit `C` on a bipartite product state: `C.eval` evolves the `B`
and `Bᶜ` subsystems independently by `blockUnitaryOn C B` and `blockUnitaryCompl C B`. -/
theorem blockClosed_eval_prodState {m : ℕ} (C : Circuit m) (B : Finset (Fin m))
    (hB : IsBlockClosed C B)
    (ψB : EuclideanSpace ℂ ({j : Fin m // j ∈ B} → Bool))
    (ψC : EuclideanSpace ℂ ({j : Fin m // j ∉ B} → Bool)) :
    reindexStateEquiv (subsetSplitEquiv B)
        (C.eval ((reindexStateEquiv (subsetSplitEquiv B)).symm (prodState ψB ψC))) =
      prodState (unitaryEquiv (blockUnitaryOn C B) ψB)
        (unitaryEquiv (blockUnitaryCompl C B) ψC) := by
  ext ⟨yB, yC⟩
  rw [reindexStateEquiv_apply, Circuit.eval, unitaryEquiv_apply, prodState_apply,
    unitaryEquiv_apply, unitaryEquiv_apply]
  have hmul :
      ((C.matrix : Matrix _ _ ℂ) *ᵥ
          ((reindexStateEquiv (subsetSplitEquiv B)).symm (prodState ψB ψC)).ofLp)
          ((subsetSplitEquiv B).symm (yB, yC)) =
        (((C.matrix : Matrix _ _ ℂ).submatrix (subsetSplitEquiv B).symm
            (subsetSplitEquiv B).symm) *ᵥ (prodState ψB ψC).ofLp) (yB, yC) := by
    simp only [mulVec, dotProduct, submatrix_apply, reindexStateEquiv_symm_apply]
    exact (Equiv.sum_comp (subsetSplitEquiv B).symm _).symm.trans
      (Finset.sum_congr rfl fun p _ => by simp)
  rw [hmul, blockClosed_matrix_kronecker C B hB, kronecker_mulVec_prodState]

/-- Applying a block-closed circuit `C` to an `m`-qubit product state preserves separability
between `B` and `Bᶜ`. -/
theorem blockClosed_eval_productState {m : ℕ} (C : Circuit m) (B : Finset (Fin m))
    (hB : IsBlockClosed C B) (φ : Fin m → QubitState) :
    reindexStateEquiv (subsetSplitEquiv B) (C.eval (productState φ)) =
      prodState (unitaryEquiv (blockUnitaryOn C B) (subProductState (· ∈ B) φ))
        (unitaryEquiv (blockUnitaryCompl C B) (subProductState (· ∉ B) φ)) := by
  have hsymm :
      productState φ =
        (reindexStateEquiv (subsetSplitEquiv B)).symm
          (prodState (subProductState (· ∈ B) φ) (subProductState (· ∉ B) φ)) := by
    rw [← reindex_subsetSplitEquiv_productState B φ]
    simp
  conv_lhs => rw [hsymm]
  exact blockClosed_eval_prodState C B hB _ _

/-! ### Helper for products of numbers in `[0, 1]` -/

private theorem prod_real_le_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) : ∏ x ∈ s, f x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hs1 : ∏ x ∈ s, f x ≤ 1 :=
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

/-! ### Block-level sensitization fidelity, completeness & soundness (§4.2.2, Algorithm 1) -/

/-- The reduced state on `Bᶜ` after querying `S.oracle` on `S₁⁻¹ |Φ⟩` is a pure state given by
evolving the `Bᶜ`-factor of `|Φ ∘ π⁻¹⟩` under `blockUnitaryCompl S.split2 B` (§4.2.2). -/
theorem reducedStateCompl_oracle_sensitize {m : ℕ} (S : SplitCircuit m) (B : Finset (Fin m))
    (hB : IsBlockClosed S.split2 B) {φ : Fin m → QubitState} (hφ : ∀ j, ‖φ j‖ = 1) :
    reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ))) =
      pureState (unitaryEquiv (blockUnitaryCompl S.split2 B)
        (subProductState (· ∉ B) (φ ∘ S.wiring.symm))) := by
  rw [S.oracle_apply_inverse, wirePermEval_productState, reducedStateCompl_eq_partialTraceLeft,
    blockClosed_eval_productState S.split2 B hB]
  apply partialTraceLeft_pureState_prodState
  rw [LinearIsometryEquiv.norm_map]
  exact norm_subProductState_mem_eq_one B (φ := φ ∘ S.wiring.symm) fun j => hφ (S.wiring.symm j)

/-- The reduced state on `B` after querying `S.reconstruct σ` on `S₁⁻¹ |Φ⟩` is a pure state given by
evolving the `B`-factor of `|Φ ∘ σ⁻¹⟩` under `blockUnitaryOn S.split2 B` (§4.2.3). -/
theorem reducedStateOn_reconstruct_sensitize {m : ℕ} (S : SplitCircuit m) (σ : Equiv.Perm (Fin m))
    (B : Finset (Fin m)) (hB : IsBlockClosed S.split2 B) {φ : Fin m → QubitState}
    (hφ : ∀ j, ‖φ j‖ = 1) :
    reducedStateOn B (S.reconstruct σ ((circuitInverse S.split1).eval (productState φ))) =
      pureState (unitaryEquiv (blockUnitaryOn S.split2 B)
        (subProductState (· ∈ B) (φ ∘ σ.symm))) := by
  rw [S.reconstruct_apply_inverse, wirePermEval_productState, reducedStateOn_eq_partialTraceRight,
    blockClosed_eval_productState S.split2 B hB]
  apply partialTraceRight_pureState_prodState
  rw [LinearIsometryEquiv.norm_map]
  exact norm_subProductState_eq_one (· ∉ B) (φ := φ ∘ σ.symm) fun j => hφ (σ.symm j)

/-- **Exact sensitization fidelity formula (§4.2.2 & Algorithm 1, `main.tex:259–262, 343–347`)**:
for any block-closed `B` in Split 2 and normalized product states `φ, φ'`, the reduced-state
fidelity on `Bᶜ` equals `∏_{q ∉ B} F(|φ_{π⁻¹ q}⟩, |φ'_{π⁻¹ q}⟩)`. -/
theorem sensitization_fidelity_eq {m : ℕ} (S : SplitCircuit m) (B : Finset (Fin m))
    (hB : IsBlockClosed S.split2 B) {φ φ' : Fin m → QubitState}
    (hφ : ∀ j, ‖φ j‖ = 1) (hφ' : ∀ j, ‖φ' j‖ = 1) :
    mixedFidelity
        (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ))))
        (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ')))) =
      ∏ q : {j : Fin m // j ∉ B},
        pureFidelity (φ (S.wiring.symm q.1)) (φ' (S.wiring.symm q.1)) := by
  rw [reducedStateCompl_oracle_sensitize S B hB hφ,
    reducedStateCompl_oracle_sensitize S B hB hφ', mixedFidelity_pureState,
    pureFidelity_linearIsometryEquiv,
    pureFidelity_subProductState (· ∉ B) (φ ∘ S.wiring.symm) (φ' ∘ S.wiring.symm)]
  rfl

/-- **Completeness of block-level sensitization (§4.2.2, `main.tex:262`)**: when candidate `A` is
the true preimage `π⁻¹(B)` and `φ, φ'` agree outside `A`, the reduced states on `Bᶜ` are identical
and have fidelity `1`. -/
theorem sensitization_complete {m : ℕ} (S : SplitCircuit m) (B : Finset (Fin m))
    (hB : IsBlockClosed S.split2 B) {φ φ' : Fin m → QubitState}
    (hφ : ∀ j, ‖φ j‖ = 1) (hφ' : ∀ j, ‖φ' j‖ = 1)
    (hagree : ∀ j ∉ B.map S.wiring.symm.toEmbedding, φ j = φ' j) :
    reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ))) =
      reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ'))) ∧
    mixedFidelity
      (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ))))
      (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ')))) = 1 := by
  have hsub : subProductState (· ∉ B) (φ ∘ S.wiring.symm) =
      subProductState (· ∉ B) (φ' ∘ S.wiring.symm) := by
    ext x
    rw [subProductState_apply, subProductState_apply]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hnotmem : S.wiring.symm q.1 ∉ B.map S.wiring.symm.toEmbedding := by
      rw [Finset.mem_map]
      rintro ⟨b, hb, hbeq⟩
      exact q.2 (S.wiring.symm.injective hbeq ▸ hb)
    simp [hagree _ hnotmem]
  constructor
  · rw [reducedStateCompl_oracle_sensitize S B hB hφ,
      reducedStateCompl_oracle_sensitize S B hB hφ', hsub]
  · rw [sensitization_fidelity_eq S B hB hφ hφ']
    refine Finset.prod_eq_one fun q _ => ?_
    have hnotmem : S.wiring.symm q.1 ∉ B.map S.wiring.symm.toEmbedding := by
      rw [Finset.mem_map]
      rintro ⟨b, hb, hbeq⟩
      exact q.2 (S.wiring.symm.injective hbeq ▸ hb)
    rw [hagree _ hnotmem]
    exact pureFidelity_self (hφ' _)

/-- **Exact soundness and completeness of block-level sensitization (§4.2.2 + §4.2.4)**: if
`|A| = |B|`, `φ` and `φ'` agree off `A`, and `pureFidelity (φ j) (φ' j) < 1 - ε` on `A` (with
`0 ≤ ε`), then the reduced-state fidelity on `Bᶜ` meets threshold `1 - ε` iff `A = π⁻¹(B)`. -/
theorem sensitization_sound_iff {m : ℕ} (S : SplitCircuit m) (B A : Finset (Fin m))
    (hB : IsBlockClosed S.split2 B) (hcard : A.card = B.card) {ε : ℝ} (hε : 0 ≤ ε)
    {φ φ' : Fin m → QubitState} (hφ : ∀ j, ‖φ j‖ = 1) (hφ' : ∀ j, ‖φ' j‖ = 1)
    (hagree : ∀ j ∉ A, φ j = φ' j)
    (hsep : ∀ j ∈ A, pureFidelity (φ j) (φ' j) < 1 - ε) :
    1 - ε ≤ mixedFidelity
        (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ))))
        (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ')))) ↔
      A = B.map S.wiring.symm.toEmbedding := by
  constructor
  · intro hfid
    by_contra hne
    have hcard_pre : (B.map S.wiring.symm.toEmbedding).card = A.card := by
      rw [Finset.card_map, hcard]
    have hnot_sub : ¬(A ⊆ B.map S.wiring.symm.toEmbedding) := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub hcard_pre.le)
    obtain ⟨j₀, hj₀A, hj₀not⟩ := Finset.not_subset.mp hnot_sub
    have hq₀_notB : S.wiring j₀ ∉ B := fun hmem =>
      hj₀not (Finset.mem_map.mpr ⟨S.wiring j₀, hmem, by simp⟩)
    let q₀ : {j : Fin m // j ∉ B} := ⟨S.wiring j₀, hq₀_notB⟩
    rw [sensitization_fidelity_eq S B hB hφ hφ'] at hfid
    have hle_single :
        ∏ q : {j : Fin m // j ∉ B},
            pureFidelity (φ (S.wiring.symm q.1)) (φ' (S.wiring.symm q.1)) ≤
          pureFidelity (φ (S.wiring.symm q₀.1)) (φ' (S.wiring.symm q₀.1)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀)]
      have hrest_le :
          ∏ q ∈ Finset.univ.erase q₀,
              pureFidelity (φ (S.wiring.symm q.1)) (φ' (S.wiring.symm q.1)) ≤ 1 :=
        prod_real_le_one _ _ (fun _ _ => pureFidelity_nonneg _ _)
          (fun _ _ => pureFidelity_le_one (hφ _) (hφ' _))
      have hq0_nn : 0 ≤ pureFidelity (φ (S.wiring.symm q₀.1)) (φ' (S.wiring.symm q₀.1)) :=
        pureFidelity_nonneg _ _
      nlinarith
    have hlt : pureFidelity (φ (S.wiring.symm q₀.1)) (φ' (S.wiring.symm q₀.1)) < 1 - ε := by
      simpa [q₀] using hsep j₀ hj₀A
    linarith
  · intro heq
    rw [heq] at hagree
    rw [(sensitization_complete S B hB hφ hφ' hagree).2]
    linarith

/-- **Orthogonal sensitization dichotomy**: if `φ` and `φ'` are orthogonal on `A` and agree outside
`A` (with `|A| = |B|`), the reduced-state fidelity on `Bᶜ` is `1` if `A = π⁻¹(B)` and `0`
otherwise. -/
theorem sensitization_orthogonal_eq_zero_of_ne {m : ℕ} (S : SplitCircuit m) (B A : Finset (Fin m))
    (hB : IsBlockClosed S.split2 B) (hcard : A.card = B.card)
    (hne : A ≠ B.map S.wiring.symm.toEmbedding)
    {φ φ' : Fin m → QubitState} (hφ : ∀ j, ‖φ j‖ = 1) (hφ' : ∀ j, ‖φ' j‖ = 1)
    (horth : ∀ j ∈ A, inner ℂ (φ j) (φ' j) = 0) :
    mixedFidelity
        (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ))))
        (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ')))) =
      0 := by
  have hcard_pre : (B.map S.wiring.symm.toEmbedding).card = A.card := by
    rw [Finset.card_map, hcard]
  have hnot_sub : ¬(A ⊆ B.map S.wiring.symm.toEmbedding) := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub hcard_pre.le)
  obtain ⟨j₀, hj₀A, hj₀not⟩ := Finset.not_subset.mp hnot_sub
  have hq₀_notB : S.wiring j₀ ∉ B := fun hmem =>
    hj₀not (Finset.mem_map.mpr ⟨S.wiring j₀, hmem, by simp⟩)
  rw [sensitization_fidelity_eq S B hB hφ hφ']
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨S.wiring j₀, hq₀_notB⟩ : {j // j ∉ B})) ?_
  simp [pureFidelity_eq_sq, horth j₀ hj₀A]

/-! ### Noise robustness of fidelity thresholding (§4.2.4, §5.2) -/

/-- Reindexing along a bijection preserves trace distance. -/
private theorem traceDistance_reindexDensity {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (reindexDensity e ρ) (reindexDensity e σ) = traceDistance ρ σ := by
  let V : Matrix κ ι ℂ := Matrix.of fun k i => if e.symm k = i then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i₁)]
    · by_cases h : i₁ = i₂ <;> simp [h]
    · intro k _ hk
      have hne : e.symm k ≠ i₁ := fun h => hk ((Equiv.symm_apply_eq e).mp h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hconj : ∀ A : Matrix ι ι ℂ, V * A * Vᴴ = reindexDensity e A := by
    intro A
    ext k₁ k₂
    simp only [Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply, reindexDensity_apply]
    rw [Finset.sum_eq_single (e.symm k₂)]
    · rw [Finset.sum_eq_single (e.symm k₁)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [traceDistance, traceDistance, ← reindexDensity_sub, ← hconj (ρ - σ),
    Matrix.traceNorm_isometry_conj hV]

/-- Tracing out qubits in `B` is contractive for trace distance (data processing). -/
theorem traceDistance_reducedStateComplDensity_le {m : ℕ} (B : Finset (Fin m))
    (ρ σ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    traceDistance (reducedStateComplDensity B ρ) (reducedStateComplDensity B σ) ≤
      traceDistance ρ σ := by
  rw [reducedStateComplDensity_eq, reducedStateComplDensity_eq]
  exact (traceDistance_partialTraceLeft_le _ _).trans_eq (traceDistance_reindexDensity _ ρ σ)

/-- **Noisy completeness (§4.2.4, `main.tex:272`)**: if a noisy hardware oracle produces density
matrices `ρ₁, ρ₂` within trace distance `δ` of the ideal pure outputs `|O⟩⟨O|, |O'⟩⟨O'|`, then for
the true block preimage `A = π⁻¹(B)` the noisy reduced fidelity satisfies `F(ρ₁_{Bᶜ}, ρ₂_{Bᶜ}) ≥
1 - ε` whenever `4δ ≤ ε` (and `2δ ≤ 1`). -/
theorem noisy_sensitization_accept {m : ℕ} (S : SplitCircuit m) (B : Finset (Fin m))
    (hB : IsBlockClosed S.split2 B) {φ φ' : Fin m → QubitState}
    (hφ : ∀ j, ‖φ j‖ = 1) (hφ' : ∀ j, ‖φ' j‖ = 1)
    (hagree : ∀ j ∉ B.map S.wiring.symm.toEmbedding, φ j = φ' j)
    {ρ₁ ρ₂ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂)
    {δ ε : ℝ} (h2δ : 2 * δ ≤ 1) (h4δ : 4 * δ ≤ ε)
    (hnoise : traceDistance ρ₁
      (pureState (S.oracle ((circuitInverse S.split1).eval (productState φ)))) ≤ δ)
    (hnoise' : traceDistance ρ₂
      (pureState (S.oracle ((circuitInverse S.split1).eval (productState φ')))) ≤ δ) :
    1 - ε ≤ mixedFidelity (reducedStateComplDensity B ρ₁) (reducedStateComplDensity B ρ₂) := by
  have heq := (sensitization_complete S B hB hφ hφ' hagree).1
  have hd1 : traceDistance (reducedStateComplDensity B ρ₁)
      (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ)))) ≤ δ := by
    rw [reducedStateCompl_eq_density]
    exact (traceDistance_reducedStateComplDensity_le B _ _).trans hnoise
  have hd2 : traceDistance
      (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ'))))
      (reducedStateComplDensity B ρ₂) ≤ δ := by
    rw [traceDistance_comm, reducedStateCompl_eq_density]
    exact (traceDistance_reducedStateComplDensity_le B _ _).trans hnoise'
  have htri : traceDistance (reducedStateComplDensity B ρ₁) (reducedStateComplDensity B ρ₂) ≤
      2 * δ := by
    have h := traceDistance_triangle (reducedStateComplDensity B ρ₁)
      (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ))))
      (reducedStateComplDensity B ρ₂)
    rw [heq] at h
    linarith [heq ▸ hd1, hd2]
  have hfvdg := one_sub_rootFidelity_le_traceDistance
    (isDensityMatrix_reducedStateComplDensity B hρ₁)
    (isDensityMatrix_reducedStateComplDensity B hρ₂)
  rw [mixedFidelity_eq_sq]
  have hroot : 1 - 2 * δ ≤ rootFidelity (reducedStateComplDensity B ρ₁)
      (reducedStateComplDensity B ρ₂) := by linarith
  have hsq : (1 - 2 * δ) ^ 2 ≤
      (rootFidelity (reducedStateComplDensity B ρ₁) (reducedStateComplDensity B ρ₂)) ^ 2 :=
    sq_le_sq' (by linarith) hroot
  have hδsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  nlinarith

/-- **Noisy soundness (§4.2.4, `main.tex:272`)**: for a wrong candidate subset `A ≠ π⁻¹(B)` under
orthogonal sensitization, noisy hardware outputs within trace distance `δ` satisfy
`F(ρ₁_{Bᶜ}, ρ₂_{Bᶜ}) < 1 - ε` whenever `4δ(1 - δ) < 1 - ε` (and `2δ ≤ 1`). -/
theorem noisy_sensitization_reject {m : ℕ} (S : SplitCircuit m) (B A : Finset (Fin m))
    (hB : IsBlockClosed S.split2 B) (hcard : A.card = B.card)
    (hne : A ≠ B.map S.wiring.symm.toEmbedding)
    {φ φ' : Fin m → QubitState} (hφ : ∀ j, ‖φ j‖ = 1) (hφ' : ∀ j, ‖φ' j‖ = 1)
    (horth : ∀ j ∈ A, inner ℂ (φ j) (φ' j) = 0)
    {ρ₁ ρ₂ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂)
    {δ ε : ℝ} (h2δ : 2 * δ ≤ 1) (hsep : 4 * δ * (1 - δ) < 1 - ε)
    (hnoise : traceDistance ρ₁
      (pureState (S.oracle ((circuitInverse S.split1).eval (productState φ)))) ≤ δ)
    (hnoise' : traceDistance ρ₂
      (pureState (S.oracle ((circuitInverse S.split1).eval (productState φ')))) ≤ δ) :
    mixedFidelity (reducedStateComplDensity B ρ₁) (reducedStateComplDensity B ρ₂) < 1 - ε := by
  let O := S.oracle ((circuitInverse S.split1).eval (productState φ))
  let O' := S.oracle ((circuitInverse S.split1).eval (productState φ'))
  have hO_norm : ‖O‖ = 1 := by
    simp [O, norm_productState_eq_one hφ]
  have hO'_norm : ‖O'‖ = 1 := by
    simp [O', norm_productState_eq_one hφ']
  have hfid0 : mixedFidelity (reducedStateCompl B O) (reducedStateCompl B O') = 0 :=
    sensitization_orthogonal_eq_zero_of_ne S B A hB hcard hne hφ hφ' horth
  have hroot0 : rootFidelity (reducedStateCompl B O) (reducedStateCompl B O') = 0 := by
    rw [mixedFidelity_eq_sq] at hfid0
    exact sq_eq_zero_iff.mp hfid0
  have htd_ideal : 1 ≤ traceDistance (reducedStateCompl B O) (reducedStateCompl B O') := by
    have h := one_sub_rootFidelity_le_traceDistance
      (isDensityMatrix_reducedStateCompl B hO_norm)
      (isDensityMatrix_reducedStateCompl B hO'_norm)
    linarith
  have hd1 : traceDistance (reducedStateCompl B O) (reducedStateComplDensity B ρ₁) ≤ δ := by
    rw [traceDistance_comm, reducedStateCompl_eq_density]
    exact (traceDistance_reducedStateComplDensity_le B _ _).trans hnoise
  have hd2 : traceDistance (reducedStateComplDensity B ρ₂) (reducedStateCompl B O') ≤ δ := by
    rw [reducedStateCompl_eq_density]
    exact (traceDistance_reducedStateComplDensity_le B _ _).trans hnoise'
  have htd_noisy :
      1 - 2 * δ ≤
        traceDistance (reducedStateComplDensity B ρ₁) (reducedStateComplDensity B ρ₂) := by
    have h1 := traceDistance_triangle (reducedStateCompl B O) (reducedStateComplDensity B ρ₁)
      (reducedStateCompl B O')
    have h2 := traceDistance_triangle (reducedStateComplDensity B ρ₁)
      (reducedStateComplDensity B ρ₂) (reducedStateCompl B O')
    linarith
  have hupper := traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (isDensityMatrix_reducedStateComplDensity B hρ₁)
    (isDensityMatrix_reducedStateComplDensity B hρ₂)
  have hsq_le :
      (1 - 2 * δ) ^ 2 ≤
        1 - rootFidelity (reducedStateComplDensity B ρ₁) (reducedStateComplDensity B ρ₂) ^ 2 := by
    have hle1 : rootFidelity (reducedStateComplDensity B ρ₁) (reducedStateComplDensity B ρ₂) ≤ 1 :=
      rootFidelity_le_one (isDensityMatrix_reducedStateComplDensity B hρ₁)
        (isDensityMatrix_reducedStateComplDensity B hρ₂)
    have hnn : 0 ≤ rootFidelity (reducedStateComplDensity B ρ₁) (reducedStateComplDensity B ρ₂) :=
      rootFidelity_nonneg _ _
    have hsub_nn :
        0 ≤ 1 - rootFidelity (reducedStateComplDensity B ρ₁)
          (reducedStateComplDensity B ρ₂) ^ 2 := by
      nlinarith
    have hle_sqrt : 1 - 2 * δ ≤
        Real.sqrt (1 - rootFidelity (reducedStateComplDensity B ρ₁)
          (reducedStateComplDensity B ρ₂) ^ 2) :=
      htd_noisy.trans hupper
    have hsqrt_nn : 0 ≤ Real.sqrt (1 - rootFidelity (reducedStateComplDensity B ρ₁)
        (reducedStateComplDensity B ρ₂) ^ 2) := Real.sqrt_nonneg _
    calc
      (1 - 2 * δ) ^ 2 ≤
          (Real.sqrt (1 - rootFidelity (reducedStateComplDensity B ρ₁)
            (reducedStateComplDensity B ρ₂) ^ 2)) ^ 2 :=
        sq_le_sq' (by linarith) hle_sqrt
      _ = 1 - rootFidelity (reducedStateComplDensity B ρ₁) (reducedStateComplDensity B ρ₂) ^ 2 :=
        Real.sq_sqrt hsub_nn
  rw [mixedFidelity_eq_sq]
  nlinarith

/-- Verification of the paper's threshold `ε = 0.03` (`main.tex:424`): any trace-distance hardware
noise `δ ∈ [0, 0.0075]` satisfies both `noisy_sensitization_accept` and `noisy_sensitization_reject`
simultaneously. -/
theorem paper_noise_threshold_window {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 3 / 400) :
    2 * δ ≤ 1 ∧ 4 * δ ≤ (3 / 100 : ℝ) ∧ 4 * δ * (1 - δ) < 1 - (3 / 100 : ℝ) := by
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

/-! ### Within-block permutation testing and single-probe uniqueness (§4.2.3, Algorithm 1) -/

/-- Exact fidelity on block `B` between oracle `S.oracle` and candidate reconstruction
`S.reconstruct σ` on a normalized product intermediate state `S₁⁻¹ |ψ⟩` (§4.2.3, Algorithm 1
`main.tex:350–355`). -/
theorem blockPerm_fidelity_eq {m : ℕ} (S : SplitCircuit m) (σ : Equiv.Perm (Fin m))
    (B : Finset (Fin m)) (hB : IsBlockClosed S.split2 B)
    {ψ : Fin m → QubitState} (hψ : ∀ j, ‖ψ j‖ = 1) :
    mixedFidelity
        (reducedStateOn B (S.oracle ((circuitInverse S.split1).eval (productState ψ))))
        (reducedStateOn B (S.reconstruct σ ((circuitInverse S.split1).eval (productState ψ)))) =
      ∏ q : {j : Fin m // j ∈ B}, pureFidelity (ψ (S.wiring.symm q.1)) (ψ (σ.symm q.1)) := by
  rw [← S.reconstruct_wiring,
    reducedStateOn_reconstruct_sensitize S S.wiring B hB hψ,
    reducedStateOn_reconstruct_sensitize S σ B hB hψ,
    mixedFidelity_pureState, pureFidelity_linearIsometryEquiv]
  convert pureFidelity_subProductState (· ∈ B) (ψ ∘ S.wiring.symm) (ψ ∘ σ.symm) <;> rfl

/-- Locality of within-block permutation testing: the reduced state on `B` of `S.reconstruct σ`
depends only on how `σ⁻¹` acts on `B`, independent of wires outside `B`. -/
theorem reducedStateOn_reconstruct_eq_of_eqOn {m : ℕ} (S : SplitCircuit m)
    {σ₁ σ₂ : Equiv.Perm (Fin m)} (B : Finset (Fin m)) (hB : IsBlockClosed S.split2 B)
    (heq : ∀ q ∈ B, σ₁.symm q = σ₂.symm q)
    {ψ : Fin m → QubitState} (hψ : ∀ j, ‖ψ j‖ = 1) :
    reducedStateOn B (S.reconstruct σ₁ ((circuitInverse S.split1).eval (productState ψ))) =
      reducedStateOn B (S.reconstruct σ₂ ((circuitInverse S.split1).eval (productState ψ))) := by
  rw [reducedStateOn_reconstruct_sensitize S σ₁ B hB hψ,
    reducedStateOn_reconstruct_sensitize S σ₂ B hB hψ]
  congr 2
  ext x
  rw [subProductState_apply, subProductState_apply]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp [heq q.1 q.2]

/-- **Single-probe uniqueness of within-block permutation recovery (§4.2.3, Algorithm 1)**:
on a single product intermediate state `|ψ⟩` whose single-qubit states are pairwise separated
(`F(|ψⱼ⟩, |ψₖ⟩) < 1 - ε` for `j ≠ k`), a candidate wiring `σ` passes the block-`B` fidelity test
iff `σ⁻¹` agrees with `S.wiring⁻¹` on all of `B`. -/
theorem blockPerm_unique_of_separating_probe {m : ℕ} (S : SplitCircuit m) (σ : Equiv.Perm (Fin m))
    (B : Finset (Fin m)) (hB : IsBlockClosed S.split2 B) {ε : ℝ} (hε : 0 ≤ ε)
    {ψ : Fin m → QubitState} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hsep : ∀ j k : Fin m, j ≠ k → pureFidelity (ψ j) (ψ k) < 1 - ε) :
    1 - ε ≤ mixedFidelity
        (reducedStateOn B (S.oracle ((circuitInverse S.split1).eval (productState ψ))))
        (reducedStateOn B (S.reconstruct σ ((circuitInverse S.split1).eval (productState ψ)))) ↔
      ∀ q ∈ B, σ.symm q = S.wiring.symm q := by
  rw [blockPerm_fidelity_eq S σ B hB hψ]
  constructor
  · intro hfid q hq
    by_contra hne
    let q₀ : {j : Fin m // j ∈ B} := ⟨q, hq⟩
    have hle_single :
        ∏ r : {j : Fin m // j ∈ B}, pureFidelity (ψ (S.wiring.symm r.1)) (ψ (σ.symm r.1)) ≤
          pureFidelity (ψ (S.wiring.symm q₀.1)) (ψ (σ.symm q₀.1)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀)]
      have hrest :
          ∏ r ∈ Finset.univ.erase q₀, pureFidelity (ψ (S.wiring.symm r.1)) (ψ (σ.symm r.1)) ≤ 1 :=
        prod_real_le_one _ _ (fun _ _ => pureFidelity_nonneg _ _)
          (fun _ _ => pureFidelity_le_one (hψ _) (hψ _))
      have hnn := pureFidelity_nonneg (ψ (S.wiring.symm q₀.1)) (ψ (σ.symm q₀.1))
      nlinarith
    have hlt := hsep (S.wiring.symm q) (σ.symm q) (Ne.symm hne)
    linarith
  · intro hagree
    have hprod :
        ∏ q : {j : Fin m // j ∈ B}, pureFidelity (ψ (S.wiring.symm q.1)) (ψ (σ.symm q.1)) = 1 :=
      Finset.prod_eq_one fun q _ => by
        rw [hagree q.1 q.2]
        exact pureFidelity_self (hψ _)
    linarith

/-- Explicit single-qubit states `cos(θ_j)|0⟩ + sin(θ_j)|1⟩` with distinct angles
`θ_j = (π / 2) · j / m ∈ [0, π / 2)` for separating all `m` wires in a single probe query. -/
noncomputable def canonicalProbe (m : ℕ) (j : Fin m) : QubitState :=
  let θ : ℝ := (Real.pi / 2) * (j.1 : ℝ) / (m : ℝ)
  (Real.cos θ : ℂ) • ket false + (Real.sin θ : ℂ) • ket true

/-- Every wire state in `canonicalProbe m` has unit norm. -/
theorem norm_canonicalProbe (m : ℕ) (j : Fin m) : ‖canonicalProbe m j‖ = 1 := by
  have hsq : ‖canonicalProbe m j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [canonicalProbe, Fintype.sum_bool, PiLp.add_apply, PiLp.smul_apply, ket_apply,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq ((Real.pi / 2) * (j.1 : ℝ) / (m : ℝ))]
  nlinarith [norm_nonneg (canonicalProbe m j)]

/-- Distinct wires in `canonicalProbe m` have strictly sub-unit pure-state fidelity
`cos²(θ_j - θ_k) < 1`, so a single product probe uniquely separates all `m` wires. -/
theorem canonicalProbe_separating (m : ℕ) {j k : Fin m} (hne : j ≠ k) :
    pureFidelity (canonicalProbe m j) (canonicalProbe m k) < 1 := by
  let θ₁ : ℝ := (Real.pi / 2) * (j.1 : ℝ) / (m : ℝ)
  let θ₂ : ℝ := (Real.pi / 2) * (k.1 : ℝ) / (m : ℝ)
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => by
    subst h0; exact Fin.elim0 j)
  have hinner : inner ℂ (canonicalProbe m j) (canonicalProbe m k) =
      (Real.cos (θ₁ - θ₂) : ℂ) := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp only [canonicalProbe, θ₁, θ₂, PiLp.add_apply, PiLp.smul_apply, ket_apply,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, RCLike.inner_apply, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    rw [Real.cos_sub]
    ring
  rw [pureFidelity_eq_sq, hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdiff_ne : θ₁ - θ₂ ≠ 0 := by
    intro h0
    have hjk : (j.1 : ℝ) = (k.1 : ℝ) := by
      have hmul : (Real.pi / 2) * (j.1 : ℝ) = (Real.pi / 2) * (k.1 : ℝ) := by
        have h1 : θ₁ = θ₂ := sub_eq_zero.mp h0
        dsimp only [θ₁, θ₂] at h1
        exact (div_left_inj₀ (ne_of_gt hm)).mp h1
      exact mul_left_cancel₀ (by linarith [Real.pi_pos]) hmul
    exact hne (Fin.ext (Nat.cast_injective hjk))
  have hθ₁_lo : 0 ≤ θ₁ := by positivity
  have hθ₂_lo : 0 ≤ θ₂ := by positivity
  have hj_lt : (j.1 : ℝ) < (m : ℝ) := Nat.cast_lt.mpr j.2
  have hk_lt : (k.1 : ℝ) < (m : ℝ) := Nat.cast_lt.mpr k.2
  have hθ₁_hi : θ₁ < Real.pi / 2 := by
    dsimp only [θ₁]
    rw [div_lt_iff₀ hm]
    nlinarith [Real.pi_pos]
  have hθ₂_hi : θ₂ < Real.pi / 2 := by
    dsimp only [θ₂]
    rw [div_lt_iff₀ hm]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (θ₁ - θ₂) ≠ 0 := by
    have hpos_or_neg : 0 < θ₁ - θ₂ ∨ θ₁ - θ₂ < 0 := lt_or_gt_of_ne hdiff_ne.symm
    rcases hpos_or_neg with hpos | hneg
    · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos]))
    · have hneg' : 0 < -(θ₁ - θ₂) := by linarith
      have hsin_pos : 0 < Real.sin (-(θ₁ - θ₂)) :=
        Real.sin_pos_of_pos_of_lt_pi hneg' (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at hsin_pos
      linarith
  have hsin_sq : 0 < Real.sin (θ₁ - θ₂) ^ 2 := sq_pos_of_ne_zero hsin_ne
  linarith [Real.sin_sq_add_cos_sq (θ₁ - θ₂)]

end Papers.arxiv_2511_04842
