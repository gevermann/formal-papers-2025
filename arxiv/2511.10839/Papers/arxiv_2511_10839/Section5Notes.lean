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

public import Papers.arxiv_2511_10839.ParitySampler
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Analysis, Chain Joining, and Formalization-Note Counterexamples

This module formalizes the Section 5 positive identities and compiling counterexamples documented
in `## Formalization Notes` of `Papers/arxiv_2511_10839/README.md`:

1. `chainJoin_conj` (`main.tex:364-366`): joining two 1D Ising chains via the commuting layer
   `∏_{i = k+1}^{n-1} CX(k, i)`.
2. `parityCheck_conditional_ratio` (`main.tex:310`): conditional probability ratio
   `P(x, false) / P(x, true) = exp(2 β (1 + π(x)))` under the `(n + 1)`-qubit parity-check Gibbs
   state.
3. `classical_extension_marginal_ne` (`main.tex:308-320, 346, 356`): for every `n ≥ 1` and
   `β ≠ 0`, the marginal of `ρ_{n+1}(β)` on its first `n` qubits does NOT equal `ρ_n(β)`.
4. `rotation_ratio_ne` (`main.tex:314`): the stated rotation amplitudes yield ratio `exp(2 β)`
   rather than `exp(4 β)` for `β ≠ 0`.
5. `ising_loop_pure_ancilla_ne_gibbs` (`main.tex:366`): resetting the `n`-th qubit to `|+1⟩⟨+1|`
   and applying `fanOutLayer n` never yields `gibbsDensity (isingLoop n) β`.
6. `fanOut_gibbs_isingChainBothEnds_eq_isingLoop`: exact repair of `main.tex:366` using a
   maximally mixed `n`-th qubit (`gibbsDensity (isingChainBothEnds n) β`).

## Main definitions

* `Papers.arxiv_2511_10839.chainJoinLayer`: commuting `CX` layer joining two Ising chains.
* `Papers.arxiv_2511_10839.fullParityCheckGibbs`: `(n)`-qubit parity-check Gibbs state
  `ρ_n(β)` (`main.tex:300, 304`).
* `Papers.arxiv_2511_10839.marginalLastDiag`: diagonal partial trace over the last qubit.

## Main results

* `Papers.arxiv_2511_10839.chainJoin_conj`: chain-joining unitary equivalence.
* `Papers.arxiv_2511_10839.parityCheck_conditional_ratio`: exact conditional ratio.
* `Papers.arxiv_2511_10839.classical_extension_marginal_ne`, `rotation_ratio_ne`,
  `ising_loop_pure_ancilla_ne_gibbs`: compiling refutations of `main.tex:308-320, 346, 356, 366`.
* `Papers.arxiv_2511_10839.fanOut_gibbs_isingChainBothEnds_eq_isingLoop`: exact repair of
  `main.tex:366`.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section ChainJoining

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

/-- Commuting `CX` layer joining two Ising chains at split index `k` (`main.tex:364-366`):
`∏_{i = k+1}^{n-1} CX(k, i)`. -/
def chainJoinLayer (n k : ℕ) (hk : k + 1 < n) : CXLayer (Fin n) :=
  List.ofFn fun j : Fin (n - (k + 1)) ↦ (⟨k, by omega⟩, ⟨k + 1 + j.1, by omega⟩)

theorem isCommutingCXLayer_chainJoinLayer (n k : ℕ) (hk : k + 1 < n) :
    IsCommutingCXLayer (chainJoinLayer n k hk) := by
  constructor
  · intro p hp; rw [chainJoinLayer, List.mem_ofFn] at hp; obtain ⟨j, rfl⟩ := hp
    intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
  · intro p hp q hq
    rw [chainJoinLayer, List.mem_ofFn] at hp hq
    obtain ⟨i, rfl⟩ := hp; obtain ⟨j, rfl⟩ := hq
    intro heq; have := congr_arg Fin.val heq; dsimp at this; omega

/-- Section 5 (`main.tex:364-366`): `chainJoinLayer n k hk` maps the disjoint two-chain
Hamiltonian `-Z_0 - ∑_{i<k} Z_i Z_{i+1} - Z_{k+1} - ∑_{k+1 ≤ i < n-1} Z_i Z_{i+1}` to the
single joined Ising chain `-Z_0 - ∑_{i < n-1} Z_i Z_{i+1}`. -/
theorem chainJoin_conj (n k : ℕ) (hk : k + 1 < n) :
    let L := chainJoinLayer n k hk
    let H := -pauliZAt (⟨0, by omega⟩ : Fin n) -
      (∑ i : Fin k,
        pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) -
      pauliZAt (⟨k + 1, hk⟩ : Fin n) -
      (∑ j : Fin (n - (k + 2)),
        pauliZAt (⟨k + 1 + j.1, by omega⟩ : Fin n) *
          pauliZAt (⟨k + 1 + j.1 + 1, by omega⟩ : Fin n))
    cxLayerMatrix L * H * (cxLayerMatrix L)ᴴ =
      -pauliZAt (⟨0, by omega⟩ : Fin n) -
        ∑ i : Fin (n - 1),
          pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n) := by
  intro L H
  have hact : ∀ b : Fin n → Bool,
      cxLayerZAction L b =
        Function.update b ⟨k, by omega⟩
          (b ⟨k, by omega⟩ + ∑ j : Fin (n - (k + 1)), b ⟨k + 1 + j.1, by omega⟩) := by
    intro b
    have hstep : ∀ m : ℕ, (hm : m ≤ n - (k + 1)) →
        cxLayerZAction (List.ofFn fun j : Fin m ↦
            ((⟨k, by omega⟩ : Fin n), (⟨k + 1 + j.1, by have := j.2; omega⟩ : Fin n))) b =
          Function.update b ⟨k, by omega⟩
            (b ⟨k, by omega⟩ + ∑ j : Fin m, b ⟨k + 1 + j.1, by have := j.2; omega⟩) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [List.ofFn_zero, cxLayerZAction_nil]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        funext q; by_cases hq : q = ⟨k, by omega⟩
        · subst hq; simp
        · simp [Function.update_of_ne hq]
      | succ m ih =>
        intro hm
        have hlist : (List.ofFn fun j : Fin (m + 1) ↦
              ((⟨k, by omega⟩ : Fin n), (⟨k + 1 + j.1, by have := j.2; omega⟩ : Fin n))) =
            (List.ofFn fun j : Fin m ↦
              ((⟨k, by omega⟩ : Fin n), (⟨k + 1 + j.1, by have := j.2; omega⟩ : Fin n))) ++
              [(⟨k, by omega⟩, ⟨k + 1 + m, by omega⟩)] := by
          rw [List.ofFn_succ', List.concat_eq_append]
          rfl
        rw [hlist, cxLayerZAction_append, ih (by omega), cxLayerZAction_cons]
        have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1 + m, by omega⟩ := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        rw [dite_eq_left hne, cxLayerZAction_nil]
        funext q; rw [cxPerm_apply]
        by_cases hq : q = ⟨k, by omega⟩
        · subst hq
          simp only [Function.update_self, Function.update_of_ne hne.symm, Fin.sum_univ_castSucc]
          change ((b ⟨k, by omega⟩ + ∑ j : Fin m, b ⟨k + 1 + j.1, by have := j.2; omega⟩) +
              b ⟨k + 1 + m, by omega⟩) =
            b ⟨k, by omega⟩ +
              ((∑ j : Fin m, b ⟨k + 1 + j.1, by have := j.2; omega⟩) + b ⟨k + 1 + m, by omega⟩)
          rw [add_assoc]
        · simp [Function.update_of_ne hq]
    exact hstep (n - (k + 1)) le_rfl
  have hfix : ∀ a : Fin n, a.1 ≤ k →
      cxLayerMatrix L * pauliZAt a * (cxLayerMatrix L)ᴴ = pauliZAt a := by
    intro a ha
    rw [pauliZAt_eq_pauliZPow, cxLayerMatrix_conj_pauliZPow]
    congr 1
    refine cxLayerZAction_of_target_false fun p hp ↦ ?_
    change p ∈ List.ofFn (fun j : Fin (n - (k + 1)) ↦
      ((⟨k, by omega⟩ : Fin n), (⟨k + 1 + j.1, by omega⟩ : Fin n))) at hp
    rw [List.mem_ofFn] at hp; obtain ⟨j, rfl⟩ := hp
    have hne : (⟨k + 1 + j.1, by omega⟩ : Fin n) ≠ a := fun h ↦ by
      have := congr_arg Fin.val h; dsimp at this; omega
    exact single_true_eq_of_ne hne
  have hshift : ∀ a : Fin n, k + 1 ≤ a.1 →
      cxLayerMatrix L * pauliZAt a * (cxLayerMatrix L)ᴴ =
        pauliZAt (⟨k, by omega⟩ : Fin n) * pauliZAt a := by
    intro a ha
    rw [pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul,
      cxLayerMatrix_conj_pauliZPow, hact]
    congr 1; funext q
    let j₀ : Fin (n - (k + 1)) := ⟨a.1 - (k + 1), by omega⟩
    have hj₀ : (⟨k + 1 + j₀.1, by omega⟩ : Fin n) = a := by ext; dsimp [j₀]; omega
    have hsum : ∑ j : Fin (n - (k + 1)),
        (Pi.single a true : Fin n → Bool) ⟨k + 1 + j.1, by omega⟩ = true := by
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ by
          have hne : (⟨k + 1 + j.1, by omega⟩ : Fin n) ≠ a := fun h ↦ hj (by
            ext; have := congr_arg Fin.val h; dsimp [j₀] at this ⊢; omega)
          exact single_true_eq_of_ne hne)
        (by simp)]
      rw [hj₀]; exact single_true_eq_same a
    have hka : (⟨k, by omega⟩ : Fin n) ≠ a := fun h ↦ by
      have := congr_arg Fin.val h; dsimp at this; omega
    by_cases hq : q = ⟨k, by omega⟩
    · subst hq
      simp only [Function.update_self, hsum, Pi.add_apply]
      rw [single_true_eq_of_ne hka, single_true_eq_same]; decide
    · simp only [Function.update_of_ne hq, Pi.add_apply]
      rw [single_true_eq_of_ne hq]
      cases (Pi.single a true : Fin n → Bool) q <;> decide
  have hconj_mul : ∀ A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      cxLayerMatrix L * (A * B) * (cxLayerMatrix L)ᴴ =
        (cxLayerMatrix L * A * (cxLayerMatrix L)ᴴ) *
          (cxLayerMatrix L * B * (cxLayerMatrix L)ᴴ) := by
    intro A B
    have hUU : (cxLayerMatrix L)ᴴ * cxLayerMatrix L = 1 := by
      simpa [star_eq_conjTranspose] using
        mem_unitaryGroup_iff'.mp (cxLayerMatrix_mem_unitaryGroup L)
    calc cxLayerMatrix L * (A * B) * (cxLayerMatrix L)ᴴ
        = cxLayerMatrix L * A * (1 * B) * (cxLayerMatrix L)ᴴ := by simp [Matrix.mul_assoc]
      _ = cxLayerMatrix L * A * (((cxLayerMatrix L)ᴴ * cxLayerMatrix L) * B) *
            (cxLayerMatrix L)ᴴ := by rw [hUU]
      _ = _ := by simp [Matrix.mul_assoc]
  have hleft : ∀ i : Fin k,
      cxLayerMatrix L *
          (pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) *
          (cxLayerMatrix L)ᴴ =
        pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n) := by
    intro i
    rw [hconj_mul, hfix _ (by dsimp; omega), hfix _ (by dsimp; omega)]
  have hright : ∀ j : Fin (n - (k + 2)),
      cxLayerMatrix L *
          (pauliZAt (⟨k + 1 + j.1, by omega⟩ : Fin n) *
            pauliZAt (⟨k + 1 + j.1 + 1, by omega⟩ : Fin n)) *
          (cxLayerMatrix L)ᴴ =
        pauliZAt (⟨k + 1 + j.1, by omega⟩ : Fin n) *
          pauliZAt (⟨k + 1 + j.1 + 1, by omega⟩ : Fin n) := by
    intro j
    rw [hconj_mul, hshift _ (by dsimp; omega), hshift _ (by dsimp; omega)]
    simp only [pauliZAt_eq_pauliZPow, pauliZPow_mul]
    congr 1; funext q; simp only [Pi.add_apply]
    cases (Pi.single (⟨k, by omega⟩ : Fin n) true : Fin n → Bool) q <;>
      cases (Pi.single (⟨k + 1 + j.1, by omega⟩ : Fin n) true : Fin n → Bool) q <;>
      cases (Pi.single (⟨k + 1 + j.1 + 1, by omega⟩ : Fin n) true : Fin n → Bool) q <;> decide
  dsimp only [H]
  rw [cxLayerMatrix_conj_sub, cxLayerMatrix_conj_sub, cxLayerMatrix_conj_sub,
    cxLayerMatrix_conj_neg, cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum,
    hfix _ (by dsimp; omega), hshift _ (by dsimp; omega)]
  simp_rw [hleft, hright]
  have hsum_split : ∑ i : Fin (n - 1),
        pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n) =
      (∑ i : Fin k,
          pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)) +
        pauliZAt (⟨k, by omega⟩ : Fin n) * pauliZAt (⟨k + 1, hk⟩ : Fin n) +
        (∑ j : Fin (n - (k + 2)),
          pauliZAt (⟨k + 1 + j.1, by omega⟩ : Fin n) *
            pauliZAt (⟨k + 1 + j.1 + 1, by omega⟩ : Fin n)) := by
    let f : Fin (n - 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      fun i ↦ pauliZAt (⟨i.1, by omega⟩ : Fin n) * pauliZAt (⟨i.1 + 1, by omega⟩ : Fin n)
    have hsplit1 : ∑ i : Fin (n - 1), f i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ i.1 < k), f i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ ¬ i.1 < k), f i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
    rw [hsplit1]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ i.1 < k), f i =
        ∑ i : Fin k, f ⟨i.1, by omega⟩ := by
      refine (Finset.sum_nbij (fun i : Fin k ↦ (⟨i.1, by omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_).symm
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro _ _; rfl
    have hkmem : (⟨k, by omega⟩ : Fin (n - 1)) ∈
        Finset.univ.filter (fun i : Fin (n - 1) ↦ ¬ i.1 < k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ ¬ i.1 < k), f i =
        f ⟨k, by omega⟩ + ∑ j : Fin (n - (k + 2)), f ⟨k + 1 + j.1, by omega⟩ := by
      rw [← Finset.add_sum_erase _ _ hkmem]
      congr 1
      refine (Finset.sum_nbij (fun j : Fin (n - (k + 2)) ↦
          (⟨k + 1 + j.1, by omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_).symm
      · intro j _
        exact Finset.mem_erase.mpr ⟨fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
      · intro i hi
        have hne : i ≠ ⟨k, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hge : ¬ i.1 < k := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
        have hgt : k + 1 ≤ i.1 := by
          by_contra hc; apply hne; ext; dsimp; omega
        exact ⟨⟨i.1 - (k + 1), by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
      · intro _ _; rfl
    rw [h1, h2, add_assoc]
  rw [hsum_split]
  abel

end ChainJoining

section Section5AnalysisAndDisproofs

/-- The `n`-qubit parity-check Gibbs density matrix `ρ_n(β)` (`main.tex:300, 304`) with all `n`
qubits participating in the magnetic field and parity-check term. -/
noncomputable def fullParityCheckGibbs (n : ℕ) (β : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  gibbsDensity (parityCheckHam (Finset.univ : Finset (Fin n))) β

/-- Diagonal probability of computational basis state `x` under `fullParityCheckGibbs n β`. -/
theorem fullParityCheckGibbs_diag (n : ℕ) (β : ℝ) (x : Fin n → Bool) :
    fullParityCheckGibbs n β x x =
      ((Real.exp (-β * parityCheckEnergy Finset.univ x) /
        ∑ y : Fin n → Bool, Real.exp (-β * parityCheckEnergy Finset.univ y) : ℝ) : ℂ) := by
  rw [fullParityCheckGibbs, parityCheckHam_eq_diagonal, gibbsDensity_diagonal,
    Matrix.diagonal_apply_eq]

/-- Section 5 (`main.tex:310`): conditioned on the first `n` qubits of `ρ_{n+1}(β)` being in
state `x`, the ratio `P(x, false) / P(x, true)` equals `exp(2 β (1 + π(x)))`, where
`π(x) = signVal (∑ i, x i)` is the `±1` parity of `x`. -/
theorem parityCheck_conditional_ratio (n : ℕ) (β : ℝ) (x : Fin n → Bool) :
    let E := parityCheckEnergy (Finset.univ : Finset (Fin (n + 1)))
    Real.exp (-β * E (Fin.snoc (α := fun _ ↦ Bool) x false)) /
        Real.exp (-β * E (Fin.snoc (α := fun _ ↦ Bool) x true)) =
      Real.exp (2 * β * (1 + signVal (∑ i : Fin n, x i))) := by
  intro E
  rw [← Real.exp_sub]
  congr 1
  have hsum_sign : ∀ b : Bool,
      ∑ i : Fin (n + 1), signVal (Fin.snoc (α := fun _ ↦ Bool) x b i) =
        (∑ i : Fin n, signVal (x i)) + signVal b := by
    intro b; rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
  have hsum_bool : ∀ b : Bool,
      ∑ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ Bool) x b i = (∑ i : Fin n, x i) + b := by
    intro b; rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
  dsimp only [E]
  rw [parityCheckEnergy_eq, parityCheckEnergy_eq, maskOfFinset_dotProduct, maskOfFinset_dotProduct,
    hsum_sign false, hsum_sign true, hsum_bool false, hsum_bool true,
    signVal_xor, signVal_xor, signVal_false, signVal_true]
  ring

/-- Partial trace of a diagonal `(n + 1)`-qubit density matrix over its last qubit (`Fin.last n`),
returning the diagonal `n`-qubit marginal probability of `x : Fin n → Bool`. -/
def marginalLastDiag (n : ℕ) (ρ : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)
    (x : Fin n → Bool) : ℂ :=
  ρ (Fin.snoc (α := fun _ ↦ Bool) x false) (Fin.snoc (α := fun _ ↦ Bool) x false) +
    ρ (Fin.snoc (α := fun _ ↦ Bool) x true) (Fin.snoc (α := fun _ ↦ Bool) x true)

/-- **Formalization Note Disproof 1** (`main.tex:308-320, 346, 356`): for every `n ≥ 1` and every
`β ≠ 0`, the marginal of `ρ_{n+1}(β)` on its first `n` qubits does NOT equal `ρ_n(β)`. Hence
no CPTP channel acting solely on an ancilla controlled by the first `n` qubits can prepare
`ρ_{n+1}(β)` from `ρ_n(β) ⊗ |+1⟩⟨+1|`. -/
theorem classical_extension_marginal_ne {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : β ≠ 0) :
    ∃ x : Fin n → Bool,
      marginalLastDiag n (fullParityCheckGibbs (n + 1) β) x ≠
        fullParityCheckGibbs n β x x := by
  by_contra hall
  push Not at hall
  let xE : Fin n → Bool := fun _ ↦ false
  let xO : Fin n → Bool := Pi.single ⟨0, by omega⟩ true
  have hEqE := hall xE
  have hEqO := hall xO
  let En := parityCheckEnergy (Finset.univ : Finset (Fin n))
  let En1 := parityCheckEnergy (Finset.univ : Finset (Fin (n + 1)))
  let Zn : ℝ := ∑ y : Fin n → Bool, Real.exp (-β * En y)
  let Zn1 : ℝ := ∑ y : Fin (n + 1) → Bool, Real.exp (-β * En1 y)
  have hZn : 0 < Zn := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZn1 : 0 < Zn1 := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hrealE : (Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xE false)) +
      Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xE true))) / Zn1 =
      Real.exp (-β * En xE) / Zn := by
    have h := hEqE
    rw [marginalLastDiag, fullParityCheckGibbs_diag, fullParityCheckGibbs_diag,
      fullParityCheckGibbs_diag, ← Complex.ofReal_add, ← add_div] at h
    exact Complex.ofReal_injective h
  have hrealO : (Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xO false)) +
      Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xO true))) / Zn1 =
      Real.exp (-β * En xO) / Zn := by
    have h := hEqO
    rw [marginalLastDiag, fullParityCheckGibbs_diag, fullParityCheckGibbs_diag,
      fullParityCheckGibbs_diag, ← Complex.ofReal_add, ← add_div] at h
    exact Complex.ofReal_injective h
  have hxE_sum : ∑ i : Fin n, signVal (xE i) = (n : ℝ) := by
    simp [xE, signVal_false]
  have hxE_par : ∑ i : Fin n, xE i = false := Finset.sum_eq_zero fun _ _ ↦ rfl
  have hxO_sum : ∑ i : Fin n, signVal (xO i) = (n : ℝ) - 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    have hrest : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩, signVal (xO i) =
        ((n - 1 : ℕ) : ℝ) := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩,
          signVal (xO i) = 1 := by
        intro i hi; simp [xO, single_true_eq_of_ne (Finset.mem_erase.mp hi).1, signVal_false]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hrest]
    have h0 : xO ⟨0, by omega⟩ = true := single_true_eq_same _
    rw [h0, signVal_true, Nat.cast_sub hn, Nat.cast_one]
    ring
  have hxO_par : ∑ i : Fin n, xO i = true := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)
      (fun i _ hi ↦ single_true_eq_of_ne hi) (by simp)]
    exact single_true_eq_same _
  have hEn_E : En xE = -(n : ℝ) - 1 := by
    simp [En, parityCheckEnergy_eq, maskOfFinset_dotProduct, hxE_sum, hxE_par, signVal_false]
  have hEn_O : En xO = -(n : ℝ) + 3 := by
    dsimp only [En]
    rw [parityCheckEnergy_eq, maskOfFinset_dotProduct, hxO_sum, hxO_par, signVal_true]
    ring
  have hsnoc_E : ∀ b : Bool,
      En1 (Fin.snoc (α := fun _ ↦ Bool) xE b) = -(n : ℝ) - 2 * signVal b := by
    intro b
    dsimp only [En1]
    rw [parityCheckEnergy_eq, maskOfFinset_dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hxE_sum, hxE_par, signVal_xor, signVal_false,
      one_mul]
    ring
  have hsnoc_O : ∀ b : Bool,
      En1 (Fin.snoc (α := fun _ ↦ Bool) xO b) = -(n : ℝ) + 2 := by
    intro b
    dsimp only [En1]
    rw [parityCheckEnergy_eq, maskOfFinset_dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hxO_sum, hxO_par, signVal_xor, signVal_true,
      neg_one_mul]
    ring
  have hratio : (Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xE false)) +
        Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xE true))) * Real.exp (-β * En xO) =
      (Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xO false)) +
        Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xO true))) * Real.exp (-β * En xE) := by
    have h1 := congr_arg (· * Zn1 * Zn) hrealE
    have h2 := congr_arg (· * Zn1 * Zn) hrealO
    have h1' : (Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xE false)) +
        Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xE true))) * Zn =
        Real.exp (-β * En xE) * Zn1 := by
      field_simp [hZn.ne', hZn1.ne'] at h1 ⊢; linarith
    have h2' : (Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xO false)) +
        Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xO true))) * Zn =
        Real.exp (-β * En xO) * Zn1 := by
      field_simp [hZn.ne', hZn1.ne'] at h2 ⊢; linarith
    have hmul : (Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xE false)) +
        Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xE true))) *
        Real.exp (-β * En xO) * (Zn * Zn1) =
        (Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xO false)) +
        Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xO true))) *
        Real.exp (-β * En xE) * (Zn * Zn1) := by
      calc _ = ((Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xE false)) +
              Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xE true))) * Zn) *
              (Real.exp (-β * En xO) * Zn1) := by ring
        _ = (Real.exp (-β * En xE) * Zn1) *
              ((Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xO false)) +
              Real.exp (-β * En1 (Fin.snoc (α := fun _ ↦ Bool) xO true))) * Zn) := by
            rw [h1', ← h2']
        _ = _ := by ring
    exact mul_right_cancel₀ (mul_pos hZn hZn1).ne' hmul
  rw [hsnoc_E false, hsnoc_E true, hsnoc_O false, hsnoc_O true, hEn_E, hEn_O,
    signVal_false, signVal_true] at hratio
  have h1 : Real.exp (-β * (-(n : ℝ) - 2 * 1)) * Real.exp (-β * (-(n : ℝ) + 3)) =
      Real.exp (2 * β * (n : ℝ) - β) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-β * (-(n : ℝ) - 2 * -1)) * Real.exp (-β * (-(n : ℝ) + 3)) =
      Real.exp (2 * β * (n : ℝ) - 5 * β) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-β * (-(n : ℝ) + 2)) * Real.exp (-β * (-(n : ℝ) - 1)) =
      Real.exp (2 * β * (n : ℝ) - β) := by rw [← Real.exp_add]; congr 1; ring
  rw [add_mul, add_mul, h1, h2, h3] at hratio
  have hEqExp : Real.exp (2 * β * (n : ℝ) - 5 * β) = Real.exp (2 * β * (n : ℝ) - β) := by
    linarith
  have hArg := Real.exp_injective hEqExp
  have : β = 0 := by linarith
  exact hβ this

/-- **Formalization Note Disproof 1b** (`main.tex:314`): the stated rotation amplitudes
`e^{±β/2} / √(e^β + e^{-β})` give squared-amplitude ratio `e^{2β}` rather than `e^{4β}`
(`main.tex:310`) for every `β ≠ 0`. -/
theorem rotation_ratio_ne {β : ℝ} (hβ : β ≠ 0) :
    (Real.exp (β / 2) / Real.sqrt (Real.exp β + Real.exp (-β))) ^ 2 /
      (Real.exp (-β / 2) / Real.sqrt (Real.exp β + Real.exp (-β))) ^ 2 ≠
      Real.exp (4 * β) := by
  have hden : 0 < Real.exp β + Real.exp (-β) := by positivity
  have hsq : Real.sqrt (Real.exp β + Real.exp (-β)) ^ 2 = Real.exp β + Real.exp (-β) :=
    Real.sq_sqrt hden.le
  rw [div_pow, div_pow, hsq, div_div_div_cancel_right₀ hden.ne', ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_sub]
  intro heq
  have harg := Real.exp_injective heq
  have : β = 0 := by linarith
  exact hβ this

/-- **Formalization Note Disproof 2** (`main.tex:366`): resetting the `n`-th qubit (`Fin.last`) to
the pure state `|+1⟩⟨+1|` (bit `false`) and applying `fanOutLayer n` (`∏_{i < n-1} CX(n-1, i)`)
NEVER prepares `gibbsDensity (isingLoop n) β` for any `n ≥ 2`, any `β : ℝ`, and any input matrix
`ρ₀` on the first `n - 1` qubits. -/
theorem ising_loop_pure_ancilla_ne_gibbs {n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    (ρ₀ : Matrix (Fin (n - 1) → Bool) (Fin (n - 1) → Bool) ℂ) :
    let init : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      fun y x ↦
        if y ⟨n - 1, by omega⟩ = false ∧ x ⟨n - 1, by omega⟩ = false then
          ρ₀ (fun i ↦ y ⟨i.1, by omega⟩) (fun i ↦ x ⟨i.1, by omega⟩)
        else 0
    cxLayerMatrix (fanOutLayer n) * init * (cxLayerMatrix (fanOutLayer n))ᴴ ≠
      gibbsDensity (isingLoop n) β := by
  intro init hEq
  let xT : Fin n → Bool := fun _ ↦ true
  have hdiag_lhs : (cxLayerMatrix (fanOutLayer n) * init * (cxLayerMatrix (fanOutLayer n))ᴴ)
      xT xT = 0 := by
    have hfan_fix : ∀ (y x : Fin n → Bool),
        cxLayerMatrix (fanOutLayer n) y x ≠ 0 →
          y ⟨n - 1, by omega⟩ = x ⟨n - 1, by omega⟩ := by
      have hgen : ∀ (L : CXLayer (Fin n)),
          (∀ p ∈ L, p.2 ≠ ⟨n - 1, by omega⟩) →
          ∀ y x, cxLayerMatrix L y x ≠ 0 → y ⟨n - 1, by omega⟩ = x ⟨n - 1, by omega⟩ := by
        intro L
        induction L with
        | nil =>
          intro _ y x h
          rw [cxLayerMatrix_nil, Matrix.one_apply] at h
          by_cases hyx : y = x
          · rw [hyx]
          · exact absurd (ite_eq_right_of_eq_false _ _ (eq_false hyx)) h
        | cons p rest ih =>
          rcases p with ⟨c, t⟩
          intro hL y x hne
          rw [cxLayerMatrix_cons] at hne
          have hrest : ∀ q ∈ rest, q.2 ≠ ⟨n - 1, by omega⟩ :=
            fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
          have ht : t ≠ ⟨n - 1, by omega⟩ := hL (c, t) (List.mem_cons_self ..)
          by_cases hct : c ≠ t
          · rw [dite_eq_left hct, Matrix.mul_apply] at hne
            have hex : ∃ w, cxLayerMatrix rest y w * (cxGate c t hct).matrix w x ≠ 0 := by
              by_contra h; push Not at h
              exact hne (Finset.sum_eq_zero fun w _ ↦ h w)
            obtain ⟨w, hw⟩ := hex
            have h1 := ih hrest y w (left_ne_zero_of_mul hw)
            have h2 := right_ne_zero_of_mul hw
            rw [cxGate_matrix_apply] at h2
            have hwx : w = cxPerm c t hct x := by
              by_contra hc; exact h2 (ite_eq_right_of_eq_false _ _ (eq_false hc))
            rw [h1, hwx, cxPerm_apply, Function.update_of_ne ht.symm]
          · rw [dite_eq_right hct] at hne
            exact ih hrest y x hne
      refine hgen (fanOutLayer n) fun p hp ↦ ?_
      rw [fanOutLayer_eq n (by omega), List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ⟨n - 1, by omega⟩ = false
    · have hzero : (cxLayerMatrix (fanOutLayer n))ᴴ w xT = 0 := by
        rw [conjTranspose_apply]
        by_contra hne
        have hfix := hfan_fix xT w (fun h ↦ hne (by simp [h]))
        simp [xT, hw] at hfix
      rw [hzero, mul_zero]
    · have hprod : (cxLayerMatrix (fanOutLayer n) * init) xT w = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hinit : init u w = 0 := by
          simp only [init]
          have hnot : ¬ (u ⟨n - 1, by omega⟩ = false ∧ w ⟨n - 1, by omega⟩ = false) :=
            fun h ↦ hw h.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        rw [hinit, mul_zero]
      rw [hprod, zero_mul]
  have hdiag_rhs : gibbsDensity (isingLoop n) β xT xT ≠ 0 := by
    let E : (Fin n → Bool) → ℝ := fun x ↦
      - ∑ i : Fin n, signVal (x i) * signVal (x ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)
    have hloop_diag : isingLoop n = Matrix.diagonal fun x ↦ (E x : ℂ) := by
      rw [isingLoop_eq n hn]
      ext y x
      rw [Matrix.neg_apply, Matrix.sum_apply, Matrix.diagonal_apply]
      have hterm : ∀ i : Fin n,
          (pauliZAt i * pauliZAt (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) y x =
            if y = x then
              ((signVal (x i) * signVal (x ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) : ℝ) : ℂ)
            else 0 := by
        intro i
        rw [pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul, pauliZPow_apply]
        by_cases hyx : y = x
        · subst hyx
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          have hdot : (Pi.single i true +
                Pi.single (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) true :
                Fin n → Bool) ⬝ᵥ y =
              y i + y ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
            have hd : ∀ q : Fin n, (Pi.single q true : Fin n → Bool) ⬝ᵥ y = y q := fun q ↦ by
              change ∑ j : Fin n, (Pi.single q true : Fin n → Bool) j * y j = y q
              rw [Finset.sum_eq_single q
                (fun j _ hj ↦ by rw [single_true_eq_of_ne hj]; cases y j <;> decide) (by simp)]
              rw [single_true_eq_same q]; cases y q <;> decide
            change ∑ j : Fin n, ((Pi.single i true : Fin n → Bool) j +
              (Pi.single (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) true :
                Fin n → Bool) j) * y j = _
            simp_rw [add_mul, Finset.sum_add_distrib]
            exact congr_arg₂ (· + ·) (hd i) (hd ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)
          rw [hdot, signVal_xor, Complex.ofReal_mul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx),
            ite_eq_right_of_eq_false _ _ (eq_false hyx)]
      by_cases hyx : y = x
      · subst hyx
        simp_rw [hterm]
        simp only [↓reduceIte, E, Complex.ofReal_neg, Complex.ofReal_sum]
      · simp_rw [hterm]
        simp [hyx]
    rw [hloop_diag, gibbsDensity_diagonal, Matrix.diagonal_apply_eq]
    have hZpos : 0 < ∑ y : Fin n → Bool, Real.exp (-β * E y) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    exact Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos _) hZpos).ne'
  have hcontra := congr_fun (congr_fun hEq xT) xT
  rw [hdiag_lhs] at hcontra
  exact hdiag_rhs hcontra.symm

/-- Exact repair for `main.tex:366`: when qubit `n - 1` is maximally mixed (`I₂ / 2`), i.e.,
starting from `gibbsDensity (isingChainBothEnds n) β`, applying `fanOutLayer n` prepares the
exact Gibbs state `gibbsDensity (isingLoop n) β`. -/
theorem fanOut_gibbs_isingChainBothEnds_eq_isingLoop (n : ℕ) (hn : 2 ≤ n) (β : ℝ) :
    cxLayerMatrix (fanOutLayer n) * gibbsDensity (isingChainBothEnds n) β *
        (cxLayerMatrix (fanOutLayer n))ᴴ =
      gibbsDensity (isingLoop n) β := by
  have hH : (isingChainBothEnds n).IsHermitian := by
    rw [isingChainBothEnds_eq n hn, Matrix.IsHermitian, conjTranspose_sub,
      conjTranspose_sub, conjTranspose_neg, conjTranspose_sum,
      (pauliZAt_isHermitian _).eq, (pauliZAt_isHermitian _).eq]
    congr 3
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_mul, (pauliZAt_isHermitian _).eq, (pauliZAt_isHermitian _).eq,
      (commute_pauliZAt _ _).eq]
  rw [gibbsDensity_conj_unitary hH β (cxLayerMatrix_mem_unitaryGroup (fanOutLayer n)),
    fanOut_conj_isingChainBothEnds n hn]

end Section5AnalysisAndDisproofs

end Papers.arxiv_2511_10839
