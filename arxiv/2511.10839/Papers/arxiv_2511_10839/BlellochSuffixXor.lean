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

public import Papers.arxiv_2511_10839.IsingModels
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Logarithmic-Depth Blelloch Suffix-XOR Circuit

This module constructs a strict disjoint-qubit 2-qubit `CX` circuit `blellochSuffixXor n` of
depth at most `2 * Nat.clog 2 n` that conjugates the parity-check Hamiltonian
`parityCheckHamFin n` (`H₄`) to the 1D Ising loop Hamiltonian `isingLoop n` (`H₃`) for all
`n ≥ 2` (`arXiv:2511.10839`, Section 5 & Appendix A, `main.tex:41, 75-77, 358-366, 436`).

## Main definitions

* `Papers.arxiv_2511_10839.prefixXorPerm`: classical prefix-XOR permutation on `Fin n → Bool`.
* `Papers.arxiv_2511_10839.blellochPrefixXor`: strict disjoint-qubit `O(log n)`-depth
  Blelloch prefix-XOR circuit.
* `Papers.arxiv_2511_10839.blellochSuffixXor`: strict disjoint-qubit `O(log n)`-depth
  Blelloch suffix-XOR circuit.

## Main results

* `Papers.arxiv_2511_10839.isValidLayeredCircuit_blellochSuffixXor`,
  `depth_blellochSuffixXor_le`: strict disjoint-qubit validity and `≤ 2 * Nat.clog 2 n` depth.
* `Papers.arxiv_2511_10839.blellochSuffixXor_conj_parityCheckHamFin`: exact conjugation of
  `parityCheckHamFin n` to `isingLoop n` for all `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

/-- Classical prefix-XOR permutation on `Fin n → Bool`: `(prefixXorPerm n y) i = ∑_{j ≤ i} y j`.
-/
def prefixXorPerm (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun y i := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), y j
  invFun u i :=
    if h : i.1 = 0 then u i else u i + u ⟨i.1 - 1, by omega⟩
  left_inv y := by
    dsimp only
    funext i
    by_cases hi : i.1 = 0
    · rw [dite_eq_left hi]
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
    · rw [dite_eq_right hi]
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) =
          insert i (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1 - 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1 - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, Finset.sum_insert hnot]
      change (y i + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1 - 1), y j) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1 - 1), y j = y i
      rw [add_assoc]
      set s := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1 - 1), y j
      cases y i <;> cases s <;> decide
  right_inv u := by
    dsimp only
    funext i
    have hrec : ∀ k : ℕ, (hk : k < n) →
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k),
            (if h : j.1 = 0 then u j else u j + u ⟨j.1 - 1, by omega⟩) =
          u ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ 0) = {⟨0, hk⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton, dite_eq_left rfl]
      | succ k ih =>
        intro hk
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k + 1) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnot : (⟨k + 1, hk⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt, Finset.sum_insert hnot, ih (by omega), dite_eq_right (Nat.succ_ne_zero k)]
        change (u ⟨k + 1, hk⟩ + u ⟨k, by omega⟩) + u ⟨k, by omega⟩ = u ⟨k + 1, hk⟩
        cases u ⟨k + 1, hk⟩ <;> cases u ⟨k, by omega⟩ <;> decide
    exact hrec i.1 i.2

/-- Strict disjoint-qubit logarithmic-depth Blelloch prefix-XOR circuit on `Fin n`. -/
noncomputable def blellochPrefixXor : (n : ℕ) → LayeredCircuit (Fin n)
  | n =>
    if h : n < 2 then []
    else
      let m := n / 2
      let reduceLayer : GateLayer (Fin n) :=
        List.ofFn fun k : Fin m ↦
          cxGate ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩
            (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega)
      let oddEmbed : Fin m ↪ Fin n :=
        ⟨fun k ↦ ⟨2 * k.1 + 1, by omega⟩, fun a b hab ↦ by
          ext; have := congr_arg Fin.val hab; dsimp at this; omega⟩
      let recPart : LayeredCircuit (Fin n) :=
        LayeredCircuit.embed oddEmbed (blellochPrefixXor m)
      let fanoutLayer : GateLayer (Fin n) :=
        List.ofFn fun k : Fin ((n - 1) / 2) ↦
          cxGate ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1 + 2, by omega⟩
            (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega)
      [reduceLayer] ++ recPart ++ [fanoutLayer]
termination_by n => n
decreasing_by
  omega

/-- Every layer of `blellochPrefixXor n` is a strict disjoint-qubit layer. -/
theorem isValidLayeredCircuit_blellochPrefixXor (n : ℕ) :
    IsValidLayeredCircuit (blellochPrefixXor n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [blellochPrefixXor]
    split_ifs with h
    · rw [isValidLayeredCircuit_iff]; intro L hL; cases hL
    · refine IsValidLayeredCircuit.append
        (IsValidLayeredCircuit.append ?_ ?_) ?_
      · rw [isValidLayeredCircuit_iff]
        intro L hL; rw [List.mem_singleton] at hL; subst hL
        rw [isDisjointLayer_iff]
        have hpair : ∀ (k : ℕ) (hk : k ≤ n / 2),
            (List.ofFn fun i : Fin k ↦
              cxGate (⟨2 * i.1, by have := i.2; omega⟩ : Fin n)
                ⟨2 * i.1 + 1, by have := i.2; omega⟩
                (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega)).Pairwise
              (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.ofFn_succ', List.concat_eq_append, List.pairwise_append]
            refine ⟨ihk (by omega), by simp, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
            rw [List.mem_ofFn] at hg₁; rw [List.mem_singleton] at hg₂
            obtain ⟨i, rfl⟩ := hg₁; subst hg₂
            simp only [cxGate_eq, LocalGate.support_two, Finset.disjoint_left, Finset.mem_insert,
              Finset.mem_singleton]
            intro q hq1 hq2
            rcases hq1 with rfl | rfl <;> rcases hq2 with hq2 | hq2 <;>
              (have := congr_arg Fin.val hq2; dsimp at this; omega)
        exact hpair (n / 2) le_rfl
      · exact (ih (n / 2) (by omega)).embed _
      · rw [isValidLayeredCircuit_iff]
        intro L hL; rw [List.mem_singleton] at hL; subst hL
        rw [isDisjointLayer_iff]
        have hpair : ∀ (k : ℕ) (hk : k ≤ (n - 1) / 2),
            (List.ofFn fun i : Fin k ↦
              cxGate (⟨2 * i.1 + 1, by have := i.2; omega⟩ : Fin n)
                ⟨2 * i.1 + 2, by have := i.2; omega⟩
                (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega)).Pairwise
              (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.ofFn_succ', List.concat_eq_append, List.pairwise_append]
            refine ⟨ihk (by omega), by simp, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
            rw [List.mem_ofFn] at hg₁; rw [List.mem_singleton] at hg₂
            obtain ⟨i, rfl⟩ := hg₁; subst hg₂
            simp only [cxGate_eq, LocalGate.support_two, Finset.disjoint_left, Finset.mem_insert,
              Finset.mem_singleton]
            intro q hq1 hq2
            rcases hq1 with rfl | rfl <;> rcases hq2 with hq2 | hq2 <;>
              (have := congr_arg Fin.val hq2; dsimp at this; omega)
        exact hpair ((n - 1) / 2) le_rfl

/-- `blellochPrefixXor n` has strict disjoint-qubit depth at most `2 * Nat.clog 2 n`. -/
theorem depth_blellochPrefixXor_le (n : ℕ) :
    (blellochPrefixXor n).depth ≤ 2 * Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [blellochPrefixXor]
    split_ifs with h
    · simp
    · simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_cons, LayeredCircuit.depth_nil,
        LayeredCircuit.depth_embed]
      have hrec := ih (n / 2) (by omega)
      have hclog : Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n := by
        conv_rhs => rw [Nat.clog_of_one_lt (by omega) (by omega)]
        exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
      omega

private theorem reduceLayer_perm (n : ℕ) (hn : ¬ n < 2) :
    let m := n / 2
    let reduceLayer : GateLayer (Fin n) :=
      List.ofFn fun k : Fin m ↦
        cxGate ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩
          (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega)
    ∃ σ : Equiv.Perm (Fin n → Bool),
      reduceLayer.matrix = permMatrix σ ∧
      ∀ (y : Fin n → Bool) (i : Fin n),
        σ y i = if i.1 % 2 = 1 then y i + y ⟨i.1 - 1, by omega⟩ else y i := by
  have hstep : ∀ k : ℕ, (hk : k ≤ n / 2) →
      ∃ σ : Equiv.Perm (Fin n → Bool),
        (GateLayer.matrix (List.ofFn fun j : Fin k ↦
            cxGate (⟨2 * j.1, by have := j.2; omega⟩ : Fin n)
              ⟨2 * j.1 + 1, by have := j.2; omega⟩
              (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega))) =
          permMatrix σ ∧
        ∀ (y : Fin n → Bool) (i : Fin n),
          σ y i = if i.1 % 2 = 1 ∧ i.1 < 2 * k then y i + y ⟨i.1 - 1, by omega⟩ else y i := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, by simp [permMatrix_one], fun y i ↦ by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨σ, hσm, hσf⟩ := ih (by omega)
      let c : Fin n := ⟨2 * k, by omega⟩
      let t : Fin n := ⟨2 * k + 1, by omega⟩
      have hct : c ≠ t := fun h ↦ by have := congr_arg Fin.val h; dsimp [c, t] at this; omega
      refine ⟨σ.trans (cxPerm c t hct), ?_, ?_⟩
      · rw [List.ofFn_succ', List.concat_eq_append, GateLayer.matrix_append]
        have hrec_eq : (GateLayer.matrix (List.ofFn fun j : Fin k ↦
              cxGate (⟨2 * j.1, by have := j.2; omega⟩ : Fin n)
                ⟨2 * j.1 + 1, by have := j.2; omega⟩
                (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega))) =
            permMatrix σ := hσm
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hrec_eq, GateLayer.matrix_cons, GateLayer.matrix_nil, one_mul,
          cxGate_matrix_eq_permMatrix, permMatrix_mul]
      · intro y i
        simp only [Equiv.trans_apply, cxPerm_apply]
        by_cases hit : i = t
        · subst hit
          simp only [Function.update_self]
          have h1 : σ y t = y t := by
            rw [hσf]; have : ¬ (t.1 < 2 * k) := by dsimp [t]; omega
            simp [this]
          have h2 : σ y c = y c := by
            rw [hσf]; have : c.1 % 2 ≠ 1 := by dsimp [c]; omega
            simp [this]
          have hcond : t.1 % 2 = 1 ∧ t.1 < 2 * (k + 1) := by dsimp [t]; omega
          rw [h1, h2, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          have hprev : (⟨t.1 - 1, by omega⟩ : Fin n) = c := by ext; dsimp [c, t]
          rw [hprev]; rfl
        · simp only [Function.update_of_ne hit, hσf]
          have hiff : (i.1 % 2 = 1 ∧ i.1 < 2 * k) ↔ (i.1 % 2 = 1 ∧ i.1 < 2 * (k + 1)) := by
            have hne : i.1 ≠ 2 * k + 1 := fun h ↦ hit (Fin.ext h)
            omega
          simp [hiff]
  obtain ⟨σ, hσm, hσf⟩ := hstep (n / 2) le_rfl
  refine ⟨σ, hσm, fun y i ↦ ?_⟩
  rw [hσf]
  have hiff : (i.1 % 2 = 1 ∧ i.1 < 2 * (n / 2)) ↔ i.1 % 2 = 1 := by
    have := i.2; omega
  simp [hiff]

private theorem fanoutLayer_perm (n : ℕ) (hn : ¬ n < 2) :
    let fanoutLayer : GateLayer (Fin n) :=
      List.ofFn fun k : Fin ((n - 1) / 2) ↦
        cxGate ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1 + 2, by omega⟩
          (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega)
    ∃ σ : Equiv.Perm (Fin n → Bool),
      fanoutLayer.matrix = permMatrix σ ∧
      ∀ (y : Fin n → Bool) (i : Fin n),
        σ y i = if i.1 % 2 = 0 ∧ 0 < i.1 then y i + y ⟨i.1 - 1, by omega⟩ else y i := by
  have hstep : ∀ k : ℕ, (hk : k ≤ (n - 1) / 2) →
      ∃ σ : Equiv.Perm (Fin n → Bool),
        (GateLayer.matrix (List.ofFn fun j : Fin k ↦
            cxGate (⟨2 * j.1 + 1, by have := j.2; omega⟩ : Fin n)
              ⟨2 * j.1 + 2, by have := j.2; omega⟩
              (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega))) =
          permMatrix σ ∧
        ∀ (y : Fin n → Bool) (i : Fin n),
          σ y i = if i.1 % 2 = 0 ∧ 0 < i.1 ∧ i.1 ≤ 2 * k then
              y i + y ⟨i.1 - 1, by omega⟩ else y i := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, by simp [permMatrix_one], fun y i ↦ ?_⟩
      have hfalse : ¬ (i.1 % 2 = 0 ∧ 0 < i.1 ∧ i.1 ≤ 2 * 0) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse)]; rfl
    | succ k ih =>
      intro hk
      obtain ⟨σ, hσm, hσf⟩ := ih (by omega)
      let c : Fin n := ⟨2 * k + 1, by omega⟩
      let t : Fin n := ⟨2 * k + 2, by omega⟩
      have hct : c ≠ t := fun h ↦ by have := congr_arg Fin.val h; dsimp [c, t] at this; omega
      refine ⟨σ.trans (cxPerm c t hct), ?_, ?_⟩
      · rw [List.ofFn_succ', List.concat_eq_append, GateLayer.matrix_append]
        have hrec_eq : (GateLayer.matrix (List.ofFn fun j : Fin k ↦
              cxGate (⟨2 * j.1 + 1, by have := j.2; omega⟩ : Fin n)
                ⟨2 * j.1 + 2, by have := j.2; omega⟩
                (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega))) =
            permMatrix σ := hσm
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hrec_eq, GateLayer.matrix_cons, GateLayer.matrix_nil, one_mul,
          cxGate_matrix_eq_permMatrix, permMatrix_mul]
      · intro y i
        simp only [Equiv.trans_apply, cxPerm_apply]
        by_cases hit : i = t
        · subst hit
          simp only [Function.update_self]
          have h1 : σ y t = y t := by
            rw [hσf]; have : ¬ (t.1 ≤ 2 * k) := by dsimp [t]; omega
            simp [this]
          have h2 : σ y c = y c := by
            rw [hσf]; have : c.1 % 2 ≠ 0 := by dsimp [c]; omega
            simp [this]
          have hcond : t.1 % 2 = 0 ∧ 0 < t.1 ∧ t.1 ≤ 2 * (k + 1) := by dsimp [t]; omega
          rw [h1, h2, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          have hprev : (⟨t.1 - 1, by omega⟩ : Fin n) = c := by ext; dsimp [c, t]
          rw [hprev]; rfl
        · simp only [Function.update_of_ne hit, hσf]
          have hiff : (i.1 % 2 = 0 ∧ 0 < i.1 ∧ i.1 ≤ 2 * k) ↔
              (i.1 % 2 = 0 ∧ 0 < i.1 ∧ i.1 ≤ 2 * (k + 1)) := by
            have hne : i.1 ≠ 2 * k + 2 := fun h ↦ hit (Fin.ext h)
            omega
          simp [hiff]
  obtain ⟨σ, hσm, hσf⟩ := hstep ((n - 1) / 2) le_rfl
  refine ⟨σ, hσm, fun y i ↦ ?_⟩
  rw [hσf]
  have hiff : (i.1 % 2 = 0 ∧ 0 < i.1 ∧ i.1 ≤ 2 * ((n - 1) / 2)) ↔ (i.1 % 2 = 0 ∧ 0 < i.1) := by
    have := i.2; omega
  simp [hiff]

/-- `blellochPrefixXor n` computes the exact prefix-XOR permutation matrix `prefixXorPerm n`. -/
theorem blellochPrefixXor_matrix (n : ℕ) :
    (blellochPrefixXor n).matrix = permMatrix (prefixXorPerm n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [blellochPrefixXor]
    split_ifs with h
    · rw [LayeredCircuit.matrix_nil, ← permMatrix_one]
      congr 1; ext y i
      have hi0 : i.1 = 0 := by omega
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      simp only [Equiv.Perm.coe_one, id_eq, prefixXorPerm, Equiv.coe_fn_mk, hfilt,
        Finset.sum_singleton]
    · let m := n / 2
      let oddEmbed : Fin m ↪ Fin n :=
        ⟨fun k ↦ ⟨2 * k.1 + 1, by omega⟩, fun a b hab ↦ by
          ext; have := congr_arg Fin.val hab; dsimp at this; omega⟩
      obtain ⟨σ₁, hσ₁m, hσ₁f⟩ := reduceLayer_perm n h
      obtain ⟨σ₃, hσ₃m, hσ₃f⟩ := fanoutLayer_perm n h
      have hrec : (LayeredCircuit.embed oddEmbed (blellochPrefixXor m)).matrix =
          permMatrix (liftPerm oddEmbed (prefixXorPerm m)) :=
        LayeredCircuit.embed_matrix_eq_permMatrix oddEmbed (ih m (by omega))
      simp only [LayeredCircuit.matrix_append, LayeredCircuit.matrix_cons,
        LayeredCircuit.matrix_nil, one_mul]
      rw [hσ₁m, hσ₃m, hrec, permMatrix_mul, permMatrix_mul]
      congr 1
      ext y i
      simp only [Equiv.trans_apply]
      have hodd_sum : ∀ (r : Fin m),
          (liftPerm oddEmbed (prefixXorPerm m) (σ₁ y)) (oddEmbed r) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ 2 * r.1 + 1), y j := by
        intro r
        rw [liftPerm_apply_range]
        change ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 ≤ r.1),
            σ₁ y ⟨2 * k.1 + 1, by omega⟩ = _
        have hpair : ∀ k : Fin m,
            σ₁ y ⟨2 * k.1 + 1, by omega⟩ =
              y ⟨2 * k.1 + 1, by omega⟩ + y ⟨2 * k.1, by omega⟩ := by
          intro k
          rw [hσ₁f]
          have hmod : (2 * k.1 + 1) % 2 = 1 := by omega
          simp [hmod]
        simp_rw [hpair]
        rw [Finset.sum_add_distrib]
        have hsplit : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ 2 * r.1 + 1) =
            (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ 2 * r.1 + 1 ∧ j.1 % 2 = 1)) ∪
              (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ 2 * r.1 + 1 ∧ j.1 % 2 = 0)) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ 2 * r.1 + 1 ∧ j.1 % 2 = 1))
            (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ 2 * r.1 + 1 ∧ j.1 % 2 = 0)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
        rw [hsplit, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_nbij (fun k : Fin m ↦ (⟨2 * k.1 + 1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
          · intro k hk
            have := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
          · intro a _ b _ hab
            exact Fin.ext (by have := congr_arg Fin.val hab; dsimp at this; omega)
          · intro j hj
            have hjp := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.1 / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              by ext; dsimp; omega⟩
          · intro _ _; rfl
        · refine Finset.sum_nbij (fun k : Fin m ↦ (⟨2 * k.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
          · intro k hk
            have := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
          · intro a _ b _ hab
            exact Fin.ext (by have := congr_arg Fin.val hab; dsimp at this; omega)
          · intro j hj
            have hjp := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.1 / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              by ext; dsimp; omega⟩
          · intro _ _; rfl
      have heven_val : ∀ (q : Fin n), q.1 % 2 = 0 →
          (liftPerm oddEmbed (prefixXorPerm m) (σ₁ y)) q = y q := by
        intro q hq
        rw [liftPerm_apply_not_range oddEmbed _ _ (fun k heq ↦ by
          have := congr_arg Fin.val heq; change 2 * k.1 + 1 = q.1 at this; omega), hσ₁f]
        have : q.1 % 2 ≠ 1 := by omega
        simp [this]
      rw [hσ₃f]
      by_cases hmod : i.1 % 2 = 1
      · have hnot : ¬ (i.1 % 2 = 0 ∧ 0 < i.1) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        let r : Fin m := ⟨i.1 / 2, by omega⟩
        have hi : i = oddEmbed r := by ext; change i.1 = 2 * (i.1 / 2) + 1; omega
        have hi_val : 2 * r.1 + 1 = i.1 := by dsimp [r]; omega
        rw [hi, hodd_sum r]
        simp only [prefixXorPerm, Equiv.coe_fn_mk, hi_val, ← hi]
      · have hev : i.1 % 2 = 0 := by omega
        by_cases hpos : 0 < i.1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hev, hpos⟩), heven_val i hev]
          let r : Fin m := ⟨(i.1 - 1) / 2, by omega⟩
          have hprev : (⟨i.1 - 1, by omega⟩ : Fin n) = oddEmbed r := by
            ext; change i.1 - 1 = 2 * ((i.1 - 1) / 2) + 1; omega
          have hr_val : 2 * r.1 + 1 = i.1 - 1 := by dsimp [r]; omega
          rw [hprev, hodd_sum r, hr_val]
          have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) =
              insert i (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1 - 1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1 - 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          simp only [prefixXorPerm, Equiv.coe_fn_mk]
          rw [hfilt, Finset.sum_insert hnot]
        · have hi0 : i.1 = 0 := by omega
          have hnot : ¬ (i.1 % 2 = 0 ∧ 0 < i.1) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), heven_val i hev]
          have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          simp only [prefixXorPerm, Equiv.coe_fn_mk, hfilt, Finset.sum_singleton]

/-- Strict disjoint-qubit logarithmic-depth Blelloch suffix-XOR circuit on `Fin n`, obtained by
reversing the qubit order of `blellochPrefixXor n`. -/
noncomputable def blellochSuffixXor (n : ℕ) : LayeredCircuit (Fin n) :=
  LayeredCircuit.embed Fin.revPerm.toEmbedding (blellochPrefixXor n)

/-- Every layer of `blellochSuffixXor n` is a strict disjoint-qubit layer. -/
theorem isValidLayeredCircuit_blellochSuffixXor (n : ℕ) :
    IsValidLayeredCircuit (blellochSuffixXor n) :=
  (isValidLayeredCircuit_blellochPrefixXor n).embed Fin.revPerm.toEmbedding

/-- `blellochSuffixXor n` has strict disjoint-qubit depth at most `2 * Nat.clog 2 n`. -/
theorem depth_blellochSuffixXor_le (n : ℕ) :
    (blellochSuffixXor n).depth ≤ 2 * Nat.clog 2 n := by
  rw [blellochSuffixXor, LayeredCircuit.depth_embed]
  exact depth_blellochPrefixXor_le n

/-- Key conjugation theorem: `blellochSuffixXor n` conjugates `parityCheckHamFin n` (`H₄`) to
`isingLoop n` (`H₃`) for every `n ≥ 2`. -/
theorem blellochSuffixXor_conj_parityCheckHamFin (n : ℕ) (hn : 2 ≤ n) :
    (blellochSuffixXor n).matrix * parityCheckHamFin n * (blellochSuffixXor n).matrixᴴ =
      isingLoop n := by
  let σ : Equiv.Perm (Fin n → Bool) := liftPerm Fin.revPerm.toEmbedding (prefixXorPerm n)
  have hmat : (blellochSuffixXor n).matrix = permMatrix σ :=
    LayeredCircuit.embed_matrix_eq_permMatrix Fin.revPerm.toEmbedding (blellochPrefixXor_matrix n)
  have hsymm : ∀ (u : Fin n → Bool) (i : Fin n),
      σ.symm u i = if h : i.1 + 1 < n then u i + u ⟨i.1 + 1, h⟩ else u i := by
    intro u i
    have hrev : i = Fin.revPerm.toEmbedding (Fin.rev i) := by simp
    have hinv : σ.symm u (Fin.revPerm.toEmbedding (Fin.rev i)) =
        (prefixXorPerm n).symm (u ∘ Fin.revPerm.toEmbedding) (Fin.rev i) :=
      liftPerm_symm_apply_range Fin.revPerm.toEmbedding (prefixXorPerm n) u (Fin.rev i)
    rw [← hrev] at hinv
    rw [hinv]
    change (if h : (Fin.rev i).1 = 0 then (u ∘ Fin.revPerm.toEmbedding) (Fin.rev i)
      else (u ∘ Fin.revPerm.toEmbedding) (Fin.rev i) +
        (u ∘ Fin.revPerm.toEmbedding) ⟨(Fin.rev i).1 - 1, by omega⟩) = _
    have hrev_val : (Fin.rev i).1 = n - (i.1 + 1) := Fin.val_rev i
    by_cases hlt : i.1 + 1 < n
    · have hne0 : (Fin.rev i).1 ≠ 0 := by omega
      rw [dite_eq_right hne0, dite_eq_left hlt]
      simp only [Function.comp_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply, Fin.rev_rev]
      congr 2
      ext; simp [Fin.val_rev]; omega
    · have heq0 : (Fin.rev i).1 = 0 := by omega
      rw [dite_eq_left heq0, dite_eq_right hlt]
      simp [Function.comp_apply]
  have hZsingle : ∀ i : Fin n, (hi : i.1 + 1 < n) →
      permMatrix σ * pauliZAt i * (permMatrix σ)ᴴ =
        pauliZAt i * pauliZAt ⟨i.1 + 1, hi⟩ := by
    intro i hi
    rw [pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul]
    refine permMatrix_conj_pauliZPow σ fun u ↦ ?_
    have hdot_single : ∀ (q : Fin n) (v : Fin n → Bool),
        (Pi.single q true : Fin n → Bool) ⬝ᵥ v = v q := by
      intro q v
      change ∑ j : Fin n, (Pi.single q true : Fin n → Bool) j * v j = v q
      rw [Finset.sum_eq_single q
        (fun j _ hj ↦ by rw [single_true_eq_of_ne hj]; cases v j <;> decide)
        (by simp)]
      rw [single_true_eq_same q]; cases v q <;> decide
    rw [hdot_single i (σ.symm u), hsymm u i, dite_eq_left hi]
    change u i + u ⟨i.1 + 1, hi⟩ = ∑ j : Fin n,
      ((Pi.single i true : Fin n → Bool) j + (Pi.single ⟨i.1 + 1, hi⟩ true : Fin n → Bool) j) * u j
    simp_rw [add_mul, Finset.sum_add_distrib]
    exact congr_arg₂ (· + ·) (hdot_single i u).symm (hdot_single ⟨i.1 + 1, hi⟩ u).symm
  have hZprod :
      permMatrix σ * pauliZPow (maskOfFinset (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < n)) *
          (permMatrix σ)ᴴ =
        pauliZAt (⟨n - 1, by omega⟩ : Fin n) * pauliZAt (⟨0, by omega⟩ : Fin n) := by
    rw [pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul]
    refine permMatrix_conj_pauliZPow σ fun u ↦ ?_
    rw [maskOfFinset_dotProduct]
    have htele : ∀ k : ℕ, (hk : k ≤ n - 1) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), σ.symm u i =
          u ⟨0, by omega⟩ + u ⟨k, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        have hemp : Finset.univ.filter (fun i : Fin n ↦ i.1 < 0) = ∅ := by ext i; simp
        rw [hemp, Finset.sum_empty]
        cases u ⟨0, by omega⟩ <;> decide
      | succ k ih =>
        intro hk
        have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnot : (⟨k, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt, Finset.sum_insert hnot, ih (by omega), hsymm u ⟨k, by omega⟩,
          dite_eq_left (by dsimp; omega)]
        change (u ⟨k, by omega⟩ + u ⟨k + 1, by omega⟩) + (u ⟨0, by omega⟩ + u ⟨k, by omega⟩) =
          u ⟨0, by omega⟩ + u ⟨k + 1, by omega⟩
        cases u ⟨0, by omega⟩ <;> cases u ⟨k, by omega⟩ <;> cases u ⟨k + 1, by omega⟩ <;> decide
    have hfilt_eq : (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < n) =
        Finset.univ.filter (fun i : Fin n ↦ i.1 < n - 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt_eq, htele (n - 1) le_rfl]
    have hdot_single : ∀ (q : Fin n),
        (Pi.single q true : Fin n → Bool) ⬝ᵥ u = u q := by
      intro q
      change ∑ j : Fin n, (Pi.single q true : Fin n → Bool) j * u j = u q
      rw [Finset.sum_eq_single q
        (fun j _ hj ↦ by rw [single_true_eq_of_ne hj]; cases u j <;> decide)
        (by simp)]
      rw [single_true_eq_same q]; cases u q <;> decide
    change u ⟨0, by omega⟩ + u ⟨n - 1, by omega⟩ =
      ∑ j : Fin n, ((Pi.single (⟨n - 1, by omega⟩ : Fin n) true : Fin n → Bool) j +
        (Pi.single (⟨0, by omega⟩ : Fin n) true : Fin n → Bool) j) * u j
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    exact congr_arg₂ (· + ·) (hdot_single ⟨n - 1, by omega⟩).symm (hdot_single ⟨0, by omega⟩).symm
  rw [hmat, parityCheckHamFin_eq, parityCheckHam_eq, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul, hZprod, isingLoop_eq n hn]
  have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n),
        permMatrix σ * pauliZAt i * (permMatrix σ)ᴴ =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩,
        pauliZAt i * pauliZAt ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    have herase : (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩ =
        Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
        ne_eq, Fin.ext_iff]
      omega
    rw [herase]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i.1 + 1 < n := (Finset.mem_filter.mp hi).2
    rw [hZsingle i hilt]
    congr 2; ext; exact (Nat.mod_eq_of_lt hilt).symm
  rw [hsum_eq]
  have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ hlast_mem]
  have hmod : (⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
    ext; dsimp; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  rw [hmod]
  abel

end Papers.arxiv_2511_10839
