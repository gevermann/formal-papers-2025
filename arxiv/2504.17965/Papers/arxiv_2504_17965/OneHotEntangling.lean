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

public import Papers.arxiv_2504_17965.OneHotDisentangling
public import Papers.arxiv_2504_17965.Entangling
public import Papers.arxiv_2504_17965.Disentangling
public import Papers.arxiv_2504_17965.OneHotPrep
public import Papers.arxiv_2504_17965.Registers
public import Papers.arxiv_2504_17965.Schedule
public import Papers.arxiv_2504_17965.Permutations
public import Papers.arxiv_2504_17965.Binary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entangling One-Hot Quantum Fisher-Yates Algorithms (`Ã_oh`, `B̃_oh`, `C_oh`)

This module constructs and verifies the three entangling one-hot Quantum Fisher-Yates variants
described in Section 4.5 (`main.tex:677, 679, 680, 698-703`, Table II) of Binkowski and Schwiering
(`arXiv:2504.17965`):
- `B̃_oh` (`oneHotEntanglingShuffleSchedule`) and `Ã_oh` (`oneHotEntanglingStatePrepSchedule`):
  prepare all `V_i` (`1 ≤ i < n`) in parallel on disjoint `i`-qubit ancilla subregisters
  (`∑_{i=1}^{n-1} i = n(n-1)/2` qubits) and apply singly-controlled swaps (`2 CX + C²X`).
- `C_oh` (`oneHotEntanglingLightShuffleSchedule`): drops `H_p`, yielding the symmetrization core of
  Barenco et al. (1997) on `n(n-1)/2 + m n` qubits.

## Main definitions

- `oneHotEntanglingAncillaPrepSchedule`: parallel `V_i` preparation on `H_{a : i}`.
- `oneHotEntanglingShuffleSchedule`, `oneHotEntanglingStatePrepSchedule`,
  `oneHotEntanglingLightShuffleSchedule`: `B̃_oh`, `Ã_oh`, and `C_oh`.

## Main results

- `oneHotEntanglingShuffle_correct`, `oneHotEntanglingStatePrep_correct`,
  `oneHotEntanglingLightShuffle_correct`.
- Exact gate and cycle counts for `B̃_oh`, `Ã_oh`, and `C_oh`.
-/

open Cslib.Quantum

namespace Papers.arxiv_2504_17965

public section

/-! ### Parallel One-Hot Ancilla Preparation `par_{1 ≤ i < n} V_i` -/

/-- Parallel preparation of all one-hot ancilla subregisters `V_i` on `H_{a : i}` (`1 ≤ i < n`),
placed at base offset `ancBase` inside an `N`-qubit register. -/
noncomputable def oneHotEntanglingAncillaPrepSchedule (N ancBase n : ℕ)
    (h : ancBase + oneHotAncillaQubits n ≤ N) : CircuitSchedule N :=
  .par ((List.finRange (n - 1)).map fun r ↦
    let i := r.val + 1
    (oneHotPrepSchedule i).mapWires
      (subregEmb N (ancBase + oneHotAncillaOffset i) i (by
        have := oneHotAncillaOffset_add_le_total (i := i) (n := n) (by omega) (by omega)
        omega)))

/-- `oneHotEntanglingAncillaPrepSchedule` is a valid parallel schedule. -/
theorem oneHotEntanglingAncillaPrepSchedule_isValid (N ancBase n : ℕ)
    (h : ancBase + oneHotAncillaQubits n ≤ N) :
    (oneHotEntanglingAncillaPrepSchedule N ancBase n h).IsValid := by
  rw [oneHotEntanglingAncillaPrepSchedule, CircuitSchedule.isValid_par_iff]
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
    exact CircuitSchedule.isValid_mapWires _ (oneHotPrepSchedule_isValid _)
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange (n - 1)).imp ?_
    intro r₁ r₂ hlt
    rw [CircuitSchedule.wiresFinset_mapWires, CircuitSchedule.wiresFinset_mapWires]
    have hsep := oneHotAncillaOffset_add_le (i := r₁.val + 1) (j := r₂.val + 1)
      (by omega) (by omega)
    exact (subregEmb_disjoint_of_le _ _ (by omega)).mono
      (Finset.image_subset_image (Finset.subset_univ _))
      (Finset.image_subset_image (Finset.subset_univ _))

/-- Exact gate count of `oneHotEntanglingAncillaPrepSchedule`: `∑_{i=1}^{n-1} G(V_i)`. -/
theorem oneHotEntanglingAncillaPrepSchedule_gateCount (N ancBase n : ℕ)
    (h : ancBase + oneHotAncillaQubits n ≤ N) (gc : GateCosts) :
    (oneHotEntanglingAncillaPrepSchedule N ancBase n h).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n, (oneHotPrepSchedule i).gateCount gc := by
  simp only [oneHotEntanglingAncillaPrepSchedule, CircuitSchedule.gateCount_par, List.map_map,
    Function.comp_def, CircuitSchedule.gateCount_mapWires]
  exact list_sum_finRange_eq_sum_Ico n fun i ↦ (oneHotPrepSchedule i).gateCount gc

/-- Exact cycle count of `oneHotEntanglingAncillaPrepSchedule`: `max_{1 ≤ i < n} C(V_i)`. -/
theorem oneHotEntanglingAncillaPrepSchedule_cycleCount (N ancBase n : ℕ)
    (h : ancBase + oneHotAncillaQubits n ≤ N) (gc : GateCosts) :
    (oneHotEntanglingAncillaPrepSchedule N ancBase n h).cycleCount gc =
      (Finset.Ico 1 n).sup fun i ↦ (oneHotPrepSchedule i).cycleCount gc := by
  rw [oneHotEntanglingAncillaPrepSchedule, CircuitSchedule.cycleCount_par, list_foldr_max_eq_map,
    List.map_map]
  simp only [Function.comp_def, CircuitSchedule.cycleCount_mapWires]
  exact list_foldr_max_finRange_eq_sup_Ico n fun i ↦ (oneHotPrepSchedule i).cycleCount gc

private theorem eval_oneHotEntanglingAncillaPrep_3reg {P D n : ℕ} (hn : 1 ≤ n)
    (p : Fin P → Bool) (d : Fin D → Bool) :
    (oneHotEntanglingAncillaPrepSchedule ((P + oneHotAncillaQubits n) + D) P n
        (by omega)).toCircuit.eval
        (ket (Fin.append (Fin.append p (fun _ ↦ false)) d)) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          ket (Fin.append (Fin.append p (oneHotEntanglingAncillaBits n σ)) d) := by
  rw [oneHotEntanglingAncillaPrepSchedule, CircuitSchedule.toCircuit_par, List.flatMap_map]
  have hprefix : ∀ (t : ℕ) (ht : t ≤ n - 1),
      Circuit.eval ((List.finRange t).flatMap fun r : Fin t ↦
        ((oneHotPrepSchedule (r.val + 1)).mapWires
          (subregEmb ((P + oneHotAncillaQubits n) + D)
            (P + oneHotAncillaOffset (r.val + 1)) (r.val + 1) (by
              have := oneHotAncillaOffset_add_le_total (i := r.val + 1) (n := n)
                (by omega) (by omega)
              omega))).toCircuit)
        (ket (Fin.append (Fin.append p (fun _ ↦ false)) d)) =
      (((Real.sqrt ((t + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (t + 1)),
          ket (Fin.append (Fin.append p (oneHotAncillaPrefixBits n (by omega) σ)) d) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil, zero_add,
        Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
        ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Equiv.ext; intro x; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [huniv, Finset.sum_singleton, oneHotAncillaPrefixBits_one hn]
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun r : Fin (t + 1) ↦
            ((oneHotPrepSchedule (r.val + 1)).mapWires
              (subregEmb ((P + oneHotAncillaQubits n) + D)
                (P + oneHotAncillaOffset (r.val + 1)) (r.val + 1) (by
                  have := oneHotAncillaOffset_add_le_total (i := r.val + 1) (n := n)
                    (by omega) (by omega)
                  omega))).toCircuit) =
          (List.finRange t).flatMap (fun r : Fin t ↦
            ((oneHotPrepSchedule (r.val + 1)).mapWires
              (subregEmb ((P + oneHotAncillaQubits n) + D)
                (P + oneHotAncillaOffset (r.val + 1)) (r.val + 1) (by
                  have := oneHotAncillaOffset_add_le_total (i := r.val + 1) (n := n)
                    (by omega) (by omega)
                  omega))).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega), map_smul, map_sum]
      simp only [Fin.val_last, CircuitSchedule.toCircuit_mapWires]
      have hstep : ∀ σ : Equiv.Perm (Fin (t + 1)),
          (Circuit.mapWires
            (subregEmb ((P + oneHotAncillaQubits n) + D)
              (P + oneHotAncillaOffset (t + 1)) (t + 1) (by
                have := oneHotAncillaOffset_add_le_total (i := t + 1) (n := n)
                  (by omega) (by omega)
                omega))
            (oneHotPrepSchedule (t + 1)).toCircuit).eval
            (ket (Fin.append (Fin.append p (oneHotAncillaPrefixBits n (by omega) σ)) d)) =
          (((Real.sqrt ((t + 1 + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
            ∑ j : Fin (t + 1 + 1),
              ket (Fin.append
                (Fin.append p
                  (oneHotAncillaPrefixBits n (by omega) (recursivePermEquiv (t + 1) (j, σ))))
                d) := by
        intro σ
        have hzero :
            Fin.append (Fin.append p (oneHotAncillaPrefixBits n (by omega) σ)) d ∘
              subregEmb ((P + oneHotAncillaQubits n) + D)
                (P + oneHotAncillaOffset (t + 1)) (t + 1) (by
                  have := oneHotAncillaOffset_add_le_total (i := t + 1) (n := n)
                    (by omega) (by omega)
                  omega) = fun _ ↦ false := by
          rw [append3_comp_anc (oneHotAncillaOffset_add_le_total (i := t + 1) (n := n)
            (by omega) (by omega))]
          funext r
          exact oneHotAncillaPrefixBits_ge_eq_false _ σ (by simp)
        rw [eval_mapWires_ket_smul_sum _ _ _ _ _
          (by rw [hzero]; exact oneHotPrep_correct_fin (i := t + 1) (by omega))]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [glue_append3_anc (oneHotAncillaOffset_add_le_total (i := t + 1) (n := n)
            (by omega) (by omega)),
          ← oneHotAncillaPrefixBits_recursive (by omega) (by omega) j σ]
      simp_rw [hstep, ← Finset.smul_sum, smul_smul]
      have hcoeff :
          (((Real.sqrt ((t + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt ((t + 1 + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
            (((Real.sqrt ((t + 1 + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
        norm_cast
        rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
        congr 2
        rw [Nat.factorial_succ (t + 1), Nat.cast_mul, mul_comm]
      rw [hcoeff]
      congr 1
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (recursivePermEquiv (t + 1)) _ _ fun _ ↦ rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmain := hprefix k (by simp)
  simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one, oneHotEntanglingAncillaBits_eq] using hmain

private theorem eval_oneHotEntanglingAncillaPrep_2reg {D n : ℕ} (hn : 1 ≤ n) (d : Fin D → Bool) :
    (oneHotEntanglingAncillaPrepSchedule (oneHotAncillaQubits n + D) 0 n (by omega)).toCircuit.eval
        (ket (Fin.append (fun _ ↦ false) d)) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n), ket (Fin.append (oneHotEntanglingAncillaBits n σ) d) := by
  rw [oneHotEntanglingAncillaPrepSchedule, CircuitSchedule.toCircuit_par, List.flatMap_map]
  have hprefix : ∀ (t : ℕ) (ht : t ≤ n - 1),
      Circuit.eval ((List.finRange t).flatMap fun r : Fin t ↦
        ((oneHotPrepSchedule (r.val + 1)).mapWires
          (subregEmb (oneHotAncillaQubits n + D)
            (0 + oneHotAncillaOffset (r.val + 1)) (r.val + 1) (by
              have := oneHotAncillaOffset_add_le_total (i := r.val + 1) (n := n)
                (by omega) (by omega)
              omega))).toCircuit)
        (ket (Fin.append (fun _ ↦ false) d)) =
      (((Real.sqrt ((t + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (t + 1)),
          ket (Fin.append (oneHotAncillaPrefixBits n (by omega) σ) d) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil, zero_add,
        Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
        ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Equiv.ext; intro x; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [huniv, Finset.sum_singleton, oneHotAncillaPrefixBits_one hn]
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun r : Fin (t + 1) ↦
            ((oneHotPrepSchedule (r.val + 1)).mapWires
              (subregEmb (oneHotAncillaQubits n + D)
                (0 + oneHotAncillaOffset (r.val + 1)) (r.val + 1) (by
                  have := oneHotAncillaOffset_add_le_total (i := r.val + 1) (n := n)
                    (by omega) (by omega)
                  omega))).toCircuit) =
          (List.finRange t).flatMap (fun r : Fin t ↦
            ((oneHotPrepSchedule (r.val + 1)).mapWires
              (subregEmb (oneHotAncillaQubits n + D)
                (0 + oneHotAncillaOffset (r.val + 1)) (r.val + 1) (by
                  have := oneHotAncillaOffset_add_le_total (i := r.val + 1) (n := n)
                    (by omega) (by omega)
                  omega))).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega), map_smul, map_sum]
      simp only [Fin.val_last, CircuitSchedule.toCircuit_mapWires, Nat.zero_add]
      have hstep : ∀ σ : Equiv.Perm (Fin (t + 1)),
          (Circuit.mapWires
            (subregEmb (oneHotAncillaQubits n + D)
              (oneHotAncillaOffset (t + 1)) (t + 1) (by
                have := oneHotAncillaOffset_add_le_total (i := t + 1) (n := n)
                  (by omega) (by omega)
                omega))
            (oneHotPrepSchedule (t + 1)).toCircuit).eval
            (ket (Fin.append (oneHotAncillaPrefixBits n (by omega) σ) d)) =
          (((Real.sqrt ((t + 1 + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
            ∑ j : Fin (t + 1 + 1),
              ket (Fin.append
                (oneHotAncillaPrefixBits n (by omega) (recursivePermEquiv (t + 1) (j, σ)))
                d) := by
        intro σ
        have hzero :
            Fin.append (oneHotAncillaPrefixBits n (by omega) σ) d ∘
              subregEmb (oneHotAncillaQubits n + D)
                (oneHotAncillaOffset (t + 1)) (t + 1) (by
                  have := oneHotAncillaOffset_add_le_total (i := t + 1) (n := n)
                    (by omega) (by omega)
                  omega) = fun _ ↦ false := by
          rw [append2_comp_anc (oneHotAncillaOffset_add_le_total (i := t + 1) (n := n)
            (by omega) (by omega))]
          funext r
          exact oneHotAncillaPrefixBits_ge_eq_false _ σ (by simp)
        rw [eval_mapWires_ket_smul_sum _ _ _ _ _
          (by rw [hzero]; exact oneHotPrep_correct_fin (i := t + 1) (by omega))]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [glue_append2_anc (oneHotAncillaOffset_add_le_total (i := t + 1) (n := n)
            (by omega) (by omega)),
          ← oneHotAncillaPrefixBits_recursive (by omega) (by omega) j σ]
      simp_rw [hstep, ← Finset.smul_sum, smul_smul]
      have hcoeff :
          (((Real.sqrt ((t + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt ((t + 1 + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
            (((Real.sqrt ((t + 1 + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
        norm_cast
        rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
        congr 2
        rw [Nat.factorial_succ (t + 1), Nat.cast_mul, mul_comm]
      rw [hcoeff]
      congr 1
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (recursivePermEquiv (t + 1)) _ _ fun _ ↦ rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmain := hprefix k (by simp)
  simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one, oneHotEntanglingAncillaBits_eq] using hmain

/-! ### One-Hot Entangling Shuffle `B̃_oh` and State Preparation `Ã_oh` -/

/-- Single ancilla wire `j` of subregister `H_{a : i}` inside `qubitCountBTildeOH m n`. -/
def ohEntAncWire (m n i : ℕ) (hi : 1 ≤ i) (hin : i < n) (j : Fin i) :
    Fin (qubitCountBTildeOH m n) :=
  ⟨n * permWidth n + oneHotAncillaOffset i + j.val, by
    have := oneHotAncillaOffset_add_le_total hi hin
    rw [qubitCountBTildeOH_eq, qubitCountATildeOH_eq]; omega⟩

/-- Permutation subregister embedding inside `qubitCountBTildeOH m n`. -/
def ohEntPermEmb (m n : ℕ) (k : Fin n) :
    Fin (permWidth n) ↪ Fin (qubitCountBTildeOH m n) :=
  blockSubregEmb (qubitCountBTildeOH m n) 0 n (permWidth n) (by
    rw [qubitCountBTildeOH_eq, qubitCountATildeOH_eq]; omega) k

/-- Data subregister embedding inside `qubitCountBTildeOH m n`. -/
def ohEntDataEmb (m n : ℕ) (k : Fin n) :
    Fin m ↪ Fin (qubitCountBTildeOH m n) :=
  blockSubregEmb (qubitCountBTildeOH m n) (qubitCountATildeOH n) n m (by
    rw [qubitCountBTildeOH_eq]) k

private theorem ohEntAncWire_ne_perm (m n i : ℕ) (hi : 1 ≤ i) (hin : i < n) (j : Fin i)
    (k : Fin n) (r : Fin 1) (s : Fin (permWidth n)) :
    singleEmb (ohEntAncWire m n i hi hin j) r ≠ ohEntPermEmb m n k s := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [singleEmb_apply, ohEntAncWire, ohEntPermEmb,
    blockSubregEmb_apply, Nat.zero_add] at hval
  have hmul : (k.val + 1) * permWidth n ≤ n * permWidth n := Nat.mul_le_mul_right _ k.isLt
  rw [Nat.add_mul, one_mul] at hmul
  omega

private theorem ohEntAncWire_ne_data (m n i : ℕ) (hi : 1 ≤ i) (hin : i < n) (j : Fin i)
    (k : Fin n) (r : Fin 1) (s : Fin m) :
    singleEmb (ohEntAncWire m n i hi hin j) r ≠ ohEntDataEmb m n k s := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [singleEmb_apply, ohEntAncWire, ohEntDataEmb, blockSubregEmb_apply] at hval
  rw [qubitCountATildeOH_eq] at hval
  have := oneHotAncillaOffset_add_le_total hi hin
  omega

private theorem ohEntPermEmb_ne (m n : ℕ) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    (a b : Fin (permWidth n)) :
    ohEntPermEmb m n k₁ a ≠ ohEntPermEmb m n k₂ b :=
  blockSubregEmb_ne (by rw [qubitCountBTildeOH_eq, qubitCountATildeOH_eq]; omega) hne a b

private theorem ohEntDataEmb_ne (m n : ℕ) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) (a b : Fin m) :
    ohEntDataEmb m n k₁ a ≠ ohEntDataEmb m n k₂ b :=
  blockSubregEmb_ne (by rw [qubitCountBTildeOH_eq]) hne a b

/-- Singly-controlled swap loop of iteration `i` in `B̃_oh`. -/
def ohEntSwapLoop (m n i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
    CircuitSchedule (qubitCountBTildeOH m n) :=
  CircuitSchedule.ofList
    ((List.finRange i).map fun j ↦
      let jf : Fin n := ⟨j.val, lt_trans j.isLt hin⟩
      let ifin : Fin n := ⟨i, hin⟩
      have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt j.isLt)
      let ctrl := singleEmb (ohEntAncWire m n i hi hin j)
      let dSwap :=
        multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
          (ohEntDataEmb m n jf) (ohEntDataEmb m n ifin)
          (ohEntAncWire_ne_data m n i hi hin j jf) (ohEntAncWire_ne_data m n i hi hin j ifin)
          (ohEntDataEmb_ne m n hne)
      let pSwap :=
        multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
          (ohEntPermEmb m n jf) (ohEntPermEmb m n ifin)
          (ohEntAncWire_ne_perm m n i hi hin j jf) (ohEntAncWire_ne_perm m n i hi hin j ifin)
          (ohEntPermEmb_ne m n hne)
      .seq dSwap pSwap)

/-- **One-hot entangling shuffle `B̃_oh` (Table II, `main.tex:679, 698-700`)** on
`qubitCountBTildeOH m n = n ⌈log₂ n⌉ + n(n-1)/2 + m n` qubits. -/
noncomputable def oneHotEntanglingShuffleSchedule (m n : ℕ) :
    CircuitSchedule (qubitCountBTildeOH m n) :=
  .seq (permInitSchedule (qubitCountBTildeOH m n) n (by
      rw [qubitCountBTildeOH_eq, qubitCountATildeOH_eq]; omega))
    (.seq (oneHotEntanglingAncillaPrepSchedule (qubitCountBTildeOH m n) (n * permWidth n) n (by
        rw [qubitCountBTildeOH_eq, qubitCountATildeOH_eq]; omega))
      (CircuitSchedule.ofList
        ((List.finRange (n - 1)).map fun r ↦
          ohEntSwapLoop m n (r.val + 1) (by omega) (by omega))))

/-- **One-hot entangling state preparation `Ã_oh` (Table II, `main.tex:677, 698-700`)** on
`qubitCountATildeOH n = n ⌈log₂ n⌉ + n(n-1)/2` qubits (`m = 0` specialization of `B̃_oh`). -/
noncomputable def oneHotEntanglingStatePrepSchedule (n : ℕ) :
    CircuitSchedule (qubitCountATildeOH n) :=
  oneHotEntanglingShuffleSchedule 0 n

/-- `oneHotEntanglingShuffleSchedule m n` is a valid parallel schedule. -/
theorem oneHotEntanglingShuffleSchedule_isValid (m n : ℕ) :
    (oneHotEntanglingShuffleSchedule m n).IsValid := by
  rw [oneHotEntanglingShuffleSchedule, CircuitSchedule.isValid_seq_iff,
    CircuitSchedule.isValid_seq_iff]
  refine ⟨permInitSchedule_isValid _ _ _, oneHotEntanglingAncillaPrepSchedule_isValid _ _ _ _,
    CircuitSchedule.isValid_ofList fun s hs ↦ ?_⟩
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  refine CircuitSchedule.isValid_ofList fun t ht ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
  rw [CircuitSchedule.isValid_seq_iff]
  exact ⟨multiCtrlSubregSwapSchedule_isValid .., multiCtrlSubregSwapSchedule_isValid ..⟩

/-- `oneHotEntanglingStatePrepSchedule n` is a valid parallel schedule. -/
theorem oneHotEntanglingStatePrepSchedule_isValid (n : ℕ) :
    (oneHotEntanglingStatePrepSchedule n).IsValid :=
  oneHotEntanglingShuffleSchedule_isValid 0 n

private theorem eval_ohEntSwapLoop {m n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (p : Fin n → Fin (permWidth n) → Bool) (a : Fin (oneHotAncillaQubits n) → Bool)
    (j : Fin (i + 1)) (d : Fin n → Fin m → Bool)
    (ha : a ∘ subregEmb (oneHotAncillaQubits n) (oneHotAncillaOffset i) i
        (oneHotAncillaOffset_add_le_total hi hin) = oneHotIndexBits i j) :
    (ohEntSwapLoop m n i hi hin).toCircuit.eval
        (ket (Fin.append (Fin.append (blocksToBits p) a) (blocksToBits d))) =
      ket (Fin.append
        (Fin.append (blocksToBits (fun k ↦ p (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k))) a)
        (blocksToBits (fun k ↦ d (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k)))) := by
  rw [ohEntSwapLoop, CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  have hwire_eq : ∀ (p' : Fin n → Fin (permWidth n) → Bool) (d' : Fin n → Fin m → Bool)
      (r : Fin i),
      (Fin.append (Fin.append (blocksToBits p') a) (blocksToBits d') ∘
        singleEmb (ohEntAncWire m n i hi hin r) = fun _ ↦ true) ↔ j.val = r.val := by
    intro p' d' r
    rw [singleCtrl_eq_true_iff]
    have hq : ohEntAncWire m n i hi hin r =
        subregEmb (qubitCountBTildeOH m n) (n * permWidth n + oneHotAncillaOffset i) i
          (by have := oneHotAncillaOffset_add_le_total hi hin
              rw [qubitCountBTildeOH_eq, qubitCountATildeOH_eq]; omega) r := by
      apply Fin.ext; simp [ohEntAncWire, Nat.add_assoc]
    rw [hq]
    have hc := congrFun (append3_comp_anc (P := n * permWidth n) (A := oneHotAncillaQubits n)
      (D := n * m) (oneHotAncillaOffset_add_le_total hi hin) (blocksToBits p') a
      (blocksToBits d')) r
    simp only [Function.comp_apply] at hc
    rw [hc, show a (subregEmb (oneHotAncillaQubits n) (oneHotAncillaOffset i) i
        (oneHotAncillaOffset_add_le_total hi hin) r) = oneHotIndexBits i j r from congrFun ha r]
    exact oneHotIndexBits_apply_iff j r
  have hprefix : ∀ (t : ℕ) (ht : t ≤ i),
      Circuit.eval ((List.finRange t).flatMap fun j' : Fin t ↦
        let jf : Fin n := ⟨j'.val, by omega⟩
        let ifin : Fin n := ⟨i, hin⟩
        have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [jf, ifin]; omega)
        let jfi : Fin i := ⟨j'.val, by omega⟩
        let ctrl := singleEmb (ohEntAncWire m n i hi hin jfi)
        let dSwap :=
          multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
            (ohEntDataEmb m n jf) (ohEntDataEmb m n ifin)
            (ohEntAncWire_ne_data m n i hi hin jfi jf) (ohEntAncWire_ne_data m n i hi hin jfi ifin)
            (ohEntDataEmb_ne m n hne)
        let pSwap :=
          multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
            (ohEntPermEmb m n jf) (ohEntPermEmb m n ifin)
            (ohEntAncWire_ne_perm m n i hi hin jfi jf) (ohEntAncWire_ne_perm m n i hi hin jfi ifin)
            (ohEntPermEmb_ne m n hne)
        (CircuitSchedule.seq dSwap pSwap).toCircuit)
        (ket (Fin.append (Fin.append (blocksToBits p) a) (blocksToBits d))) =
      if j.val < t then
        ket (Fin.append
          (Fin.append (blocksToBits (fun k ↦ p (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k))) a)
          (blocksToBits (fun k ↦ d (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k))))
      else
        ket (Fin.append (Fin.append (blocksToBits p) a) (blocksToBits d)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun j' : Fin (t + 1) ↦
            let jf : Fin n := ⟨j'.val, by omega⟩
            let ifin : Fin n := ⟨i, hin⟩
            have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [jf, ifin]; omega)
            let jfi : Fin i := ⟨j'.val, by omega⟩
            let ctrl := singleEmb (ohEntAncWire m n i hi hin jfi)
            let dSwap :=
              multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
                (ohEntDataEmb m n jf) (ohEntDataEmb m n ifin)
                (ohEntAncWire_ne_data m n i hi hin jfi jf)
                (ohEntAncWire_ne_data m n i hi hin jfi ifin)
                (ohEntDataEmb_ne m n hne)
            let pSwap :=
              multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
                (ohEntPermEmb m n jf) (ohEntPermEmb m n ifin)
                (ohEntAncWire_ne_perm m n i hi hin jfi jf)
                (ohEntAncWire_ne_perm m n i hi hin jfi ifin)
                (ohEntPermEmb_ne m n hne)
            (CircuitSchedule.seq dSwap pSwap).toCircuit) =
          (List.finRange t).flatMap (fun j' : Fin t ↦
            let jf : Fin n := ⟨j'.val, by omega⟩
            let ifin : Fin n := ⟨i, hin⟩
            have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [jf, ifin]; omega)
            let jfi : Fin i := ⟨j'.val, by omega⟩
            let ctrl := singleEmb (ohEntAncWire m n i hi hin jfi)
            let dSwap :=
              multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
                (ohEntDataEmb m n jf) (ohEntDataEmb m n ifin)
                (ohEntAncWire_ne_data m n i hi hin jfi jf)
                (ohEntAncWire_ne_data m n i hi hin jfi ifin)
                (ohEntDataEmb_ne m n hne)
            let pSwap :=
              multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
                (ohEntPermEmb m n jf) (ohEntPermEmb m n ifin)
                (ohEntAncWire_ne_perm m n i hi hin jfi jf)
                (ohEntAncWire_ne_perm m n i hi hin jfi ifin)
                (ohEntPermEmb_ne m n hne)
            (CircuitSchedule.seq dSwap pSwap).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      simp only [CircuitSchedule.toCircuit_seq, Circuit.eval_append, Fin.val_last]
      by_cases hjt : j.val < t
      · rw [ite_eq_left hjt, ite_eq_left (Nat.lt_succ_of_lt hjt)]
        have hne_jt : j.val ≠ t := Nat.ne_of_lt hjt
        rw [eval_multiCtrlSubregSwapSchedule_ket,
          ite_eq_right (mt (hwire_eq _ _ ⟨t, by omega⟩).mp hne_jt),
          eval_multiCtrlSubregSwapSchedule_ket,
          ite_eq_right (mt (hwire_eq _ _ ⟨t, by omega⟩).mp hne_jt)]
      · rw [ite_eq_right hjt]
        by_cases hjeq : j.val = t
        · rw [ite_eq_left (by omega)]
          have hjeq_fin : (⟨t, by omega⟩ : Fin n) = j.castLE hin := Fin.ext hjeq.symm
          have hne_ti : (⟨t, by omega⟩ : Fin n) ≠ ⟨i, hin⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hswap_d :
              swapSubregBits (ohEntDataEmb m n ⟨t, by omega⟩) (ohEntDataEmb m n ⟨i, hin⟩)
                  (Fin.append (Fin.append (blocksToBits p) a) (blocksToBits d)) =
                Fin.append (Fin.append (blocksToBits p) a)
                  (blocksToBits (fun k ↦ d (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k))) :=
            swapSubregBits_append3_data (P := n * permWidth n) (A := oneHotAncillaQubits n)
              hne_ti _ _ _
          have hswap_p :
              swapSubregBits (ohEntPermEmb m n ⟨t, by omega⟩) (ohEntPermEmb m n ⟨i, hin⟩)
                  (Fin.append (Fin.append (blocksToBits p) a)
                    (blocksToBits (fun k ↦ d (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k)))) =
                Fin.append
                  (Fin.append (blocksToBits (fun k ↦ p (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k))) a)
                  (blocksToBits (fun k ↦ d (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k))) :=
            swapSubregBits_append3_perm (A := oneHotAncillaQubits n) (D := n * m) hne_ti _ _ _
          rw [eval_multiCtrlSubregSwapSchedule_ket,
            ite_eq_left ((hwire_eq _ _ ⟨t, by omega⟩).mpr hjeq), hswap_d,
            eval_multiCtrlSubregSwapSchedule_ket,
            ite_eq_left ((hwire_eq _ _ ⟨t, by omega⟩).mpr hjeq), hswap_p]
          simp only [hjeq_fin]
        · rw [ite_eq_right (by omega)]
          rw [eval_multiCtrlSubregSwapSchedule_ket,
            ite_eq_right (mt (hwire_eq _ _ ⟨t, by omega⟩).mp hjeq),
            eval_multiCtrlSubregSwapSchedule_ket,
            ite_eq_right (mt (hwire_eq _ _ ⟨t, by omega⟩).mp hjeq)]
  rw [hprefix i (le_refl i)]
  by_cases hji : j.val < i
  · rw [ite_eq_left hji]
  · rw [ite_eq_right hji]
    have hjeq : j.castLE hin = ⟨i, hin⟩ := Fin.ext (by have := j.isLt; simp; omega)
    simp [hjeq]

private theorem oneHotEntanglingShuffle_eval_basis {m n : ℕ} (hn : 1 ≤ n)
    (b : Fin n → Fin m → Bool) :
    (oneHotEntanglingShuffleSchedule m n).toCircuit.eval
        (ket (Fin.append (Fin.append (fun _ ↦ false) (fun _ ↦ false)) (blocksToBits b))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          ket (Fin.append (Fin.append (permStateBits n σ) (oneHotEntanglingAncillaBits n σ))
            (blocksToBits (fun k ↦ b (σ⁻¹ k)))) := by
  rw [oneHotEntanglingShuffleSchedule, CircuitSchedule.toCircuit_seq, CircuitSchedule.toCircuit_seq,
    Circuit.eval_append, Circuit.eval_append,
    eval_permInitSchedule_3reg (A := oneHotAncillaQubits n) (D := n * m),
    eval_oneHotEntanglingAncillaPrep_3reg hn, map_smul, map_sum,
    CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprefix : ∀ (t : ℕ) (ht : t ≤ n - 1),
      Circuit.eval ((List.finRange t).flatMap fun r : Fin t ↦
        (ohEntSwapLoop m n (r.val + 1) (by omega) (by omega)).toCircuit)
        (ket (Fin.append (Fin.append (permStateBits n 1) (oneHotEntanglingAncillaBits n σ))
          (blocksToBits b))) =
      ket (Fin.append
        (Fin.append
          (permStateBits n (extendPermPrefix (by omega) (partialPerm σ (t + 1) (by omega))))
          (oneHotEntanglingAncillaBits n σ))
        (blocksToBits fun k ↦
          b ((extendPermPrefix (by omega) (partialPerm σ (t + 1) (by omega)))⁻¹ k))) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil]
      rw [extendPermPrefix_one hn]
      simp
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun r : Fin (t + 1) ↦
            (ohEntSwapLoop m n (r.val + 1) (by omega) (by omega)).toCircuit) =
          (List.finRange t).flatMap (fun r : Fin t ↦
            (ohEntSwapLoop m n (r.val + 1) (by omega) (by omega)).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      simp only [Fin.val_last]
      rw [permStateBits_eq_blocksToBits,
        eval_ohEntSwapLoop (i := t + 1) (by omega) (by omega) _ _
          (monotoneFactorEquiv n σ ⟨t + 1, by omega⟩) _
          (oneHotEntanglingAncillaBits_subreg (by omega) (by omega) σ)]
      have hstep_inv : ∀ k : Fin n,
          (extendPermPrefix (by omega) (partialPerm σ (t + 1) (by omega)))⁻¹
              (Equiv.swap ((monotoneFactorEquiv n σ ⟨t + 1, by omega⟩).castLE (by omega))
                ⟨t + 1, by omega⟩ k) =
            (extendPermPrefix (by omega) (partialPerm σ (t + 1 + 1) (by omega)))⁻¹ k := by
        intro k
        rw [partialPerm_succ σ (t := t + 1) (by omega),
          extendPermPrefix_recursive_inv (i := t + 1) (by omega)]
      congr 1; congr 1
      · congr 1; rw [permStateBits_eq_blocksToBits]; congr 1; funext k; rw [hstep_inv k]
      · congr 1; funext k; rw [hstep_inv k]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmain := hprefix k (by simp)
  simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one, partialPerm_refl,
    extendPermPrefix_refl] using hmain

/-- **Correctness of `B̃_oh` (`main.tex:698-700`, Table II)**: `oneHotEntanglingShuffleSchedule`
implements the entangling shuffle unitary `B̃` (Eq. (5)) with orthonormal one-hot ancilla states
`oneHotEntanglingAncillaKet n`. -/
theorem oneHotEntanglingShuffle_correct {m n : ℕ} (hn : 1 ≤ n) (ψ : Fin n → Qubits m) :
    (oneHotEntanglingShuffleSchedule m n).toCircuit.eval
        (tensorQubits (tensorQubits (ket (fun _ ↦ false)) (ket (fun _ ↦ false)))
          (prodBlocksState ψ)) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          tensorQubits (tensorQubits (permKet n σ) (oneHotEntanglingAncillaKet n σ))
            (prodBlocksState (fun k ↦ ψ (σ⁻¹ k))) := by
  rw [prodBlocksState_eq_sum, tensorQubits_sum_right]
  simp_rw [tensorQubits_smul_right, tensorQubits_ket, map_sum, map_smul,
    oneHotEntanglingShuffle_eval_basis hn, Finset.smul_sum]
  have hcomm :
      ∑ b : Fin n → Fin m → Bool,
        ∑ σ : Equiv.Perm (Fin n),
          (∏ k : Fin n, (ψ k).ofLp (b k)) •
            (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
              ket (Fin.append (Fin.append (permStateBits n σ) (oneHotEntanglingAncillaBits n σ))
                (blocksToBits (fun k ↦ b (σ⁻¹ k)))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          ∑ b : Fin n → Fin m → Bool,
            (∏ k : Fin n, (ψ k).ofLp (b k)) •
              ket (Fin.append (Fin.append (permStateBits n σ) (oneHotEntanglingAncillaBits n σ))
                (blocksToBits (fun k ↦ b (σ⁻¹ k)))) := by
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_comm]
  rw [hcomm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  rw [prodBlocksState_comp_perm ψ σ, tensorQubits_sum_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [tensorQubits_smul_right, permKet_eq_prodBlocksState, prodBlocksState_ket,
    ← permStateBits_eq_blocksToBits, oneHotEntanglingAncillaKet_eq,
    tensorQubits_ket, tensorQubits_ket]

/-- **Correctness of `Ã_oh` (`main.tex:698-700`, Table II)**: `oneHotEntanglingStatePrepSchedule`
implements the entangling state preparation unitary `Ã` (Eq. (3)) with orthonormal one-hot ancilla
states `oneHotEntanglingAncillaKet n`. -/
theorem oneHotEntanglingStatePrep_correct {n : ℕ} (hn : 1 ≤ n) :
    (oneHotEntanglingStatePrepSchedule n).toCircuit.eval
        (tensorQubits (ket (fun _ ↦ false)) (ket (fun _ ↦ false))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          tensorQubits (permKet n σ) (oneHotEntanglingAncillaKet n σ) := by
  let ψ0 : Fin n → Qubits 0 := fun _ ↦ ket (fun i : Fin 0 ↦ Fin.elim0 i)
  have hprod0 : ∀ σ : Equiv.Perm (Fin n),
      prodBlocksState (fun k ↦ ψ0 (σ⁻¹ k)) = ket (fun i : Fin 0 ↦ Fin.elim0 i) := by
    intro σ
    rw [prodBlocksState_ket]; congr 1; funext i; exact Fin.elim0 i
  have hthm := oneHotEntanglingShuffle_correct (m := 0) hn ψ0
  have h1 : prodBlocksState ψ0 = ket (fun i : Fin 0 ↦ Fin.elim0 i) := by simpa using hprod0 1
  rw [h1, tensorQubits_ket_zero_right] at hthm
  simp_rw [hprod0, tensorQubits_ket_zero_right] at hthm
  exact hthm

/-! ### One-Hot Light Entangling Shuffle `C_oh` (Barenco et al., Table II) -/

/-- Single ancilla wire `j` of subregister `H_{a : i}` inside `qubitCountCOH m n`. -/
def ohLightAncWire (m n i : ℕ) (hi : 1 ≤ i) (hin : i < n) (j : Fin i) :
    Fin (qubitCountCOH m n) :=
  ⟨oneHotAncillaOffset i + j.val, by
    have := oneHotAncillaOffset_add_le_total hi hin
    rw [qubitCountCOH_eq]; omega⟩

/-- Data subregister embedding inside `qubitCountCOH m n`. -/
def ohLightDataEmb (m n : ℕ) (k : Fin n) :
    Fin m ↪ Fin (qubitCountCOH m n) :=
  blockSubregEmb (qubitCountCOH m n) (oneHotAncillaQubits n) n m (by
    rw [qubitCountCOH_eq]) k

private theorem ohLightAncWire_ne_data (m n i : ℕ) (hi : 1 ≤ i) (hin : i < n) (j : Fin i)
    (k : Fin n) (r : Fin 1) (s : Fin m) :
    singleEmb (ohLightAncWire m n i hi hin j) r ≠ ohLightDataEmb m n k s := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [singleEmb_apply, ohLightAncWire, ohLightDataEmb,
    blockSubregEmb_apply] at hval
  have := oneHotAncillaOffset_add_le_total hi hin
  omega

private theorem ohLightDataEmb_ne (m n : ℕ) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) (a b : Fin m) :
    ohLightDataEmb m n k₁ a ≠ ohLightDataEmb m n k₂ b :=
  blockSubregEmb_ne (by rw [qubitCountCOH_eq]) hne a b

/-- Singly-controlled data-swap loop of iteration `i` in `C_oh`. -/
def ohLightSwapLoop (m n i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
    CircuitSchedule (qubitCountCOH m n) :=
  CircuitSchedule.ofList
    ((List.finRange i).map fun j ↦
      let jf : Fin n := ⟨j.val, lt_trans j.isLt hin⟩
      let ifin : Fin n := ⟨i, hin⟩
      have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt j.isLt)
      multiCtrlSubregSwapSchedule
        (singleEmb (ohLightAncWire m n i hi hin j)) (fun _ ↦ true)
        (ohLightDataEmb m n jf) (ohLightDataEmb m n ifin)
        (ohLightAncWire_ne_data m n i hi hin j jf) (ohLightAncWire_ne_data m n i hi hin j ifin)
        (ohLightDataEmb_ne m n hne))

/-- **One-hot entangling light shuffle `C_oh` (Table II, `main.tex:680, 703`)** on
`qubitCountCOH m n = n(n-1)/2 + m n` qubits (Barenco et al. symmetrization core). -/
noncomputable def oneHotEntanglingLightShuffleSchedule (m n : ℕ) :
    CircuitSchedule (qubitCountCOH m n) :=
  .seq (oneHotEntanglingAncillaPrepSchedule (qubitCountCOH m n) 0 n (by
      rw [qubitCountCOH_eq]; omega))
    (CircuitSchedule.ofList
      ((List.finRange (n - 1)).map fun r ↦
        ohLightSwapLoop m n (r.val + 1) (by omega) (by omega)))

/-- `oneHotEntanglingLightShuffleSchedule m n` is a valid parallel schedule. -/
theorem oneHotEntanglingLightShuffleSchedule_isValid (m n : ℕ) :
    (oneHotEntanglingLightShuffleSchedule m n).IsValid := by
  rw [oneHotEntanglingLightShuffleSchedule, CircuitSchedule.isValid_seq_iff]
  refine ⟨oneHotEntanglingAncillaPrepSchedule_isValid _ _ _ _,
    CircuitSchedule.isValid_ofList fun s hs ↦ ?_⟩
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  refine CircuitSchedule.isValid_ofList fun t ht ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
  exact multiCtrlSubregSwapSchedule_isValid ..

private theorem eval_ohLightSwapLoop {m n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (a : Fin (oneHotAncillaQubits n) → Bool) (j : Fin (i + 1)) (d : Fin n → Fin m → Bool)
    (ha : a ∘ subregEmb (oneHotAncillaQubits n) (oneHotAncillaOffset i) i
        (oneHotAncillaOffset_add_le_total hi hin) = oneHotIndexBits i j) :
    (ohLightSwapLoop m n i hi hin).toCircuit.eval (ket (Fin.append a (blocksToBits d))) =
      ket (Fin.append a (blocksToBits (fun k ↦ d (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k)))) := by
  rw [ohLightSwapLoop, CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  have hwire_eq : ∀ (d' : Fin n → Fin m → Bool) (r : Fin i),
      (Fin.append a (blocksToBits d') ∘ singleEmb (ohLightAncWire m n i hi hin r) =
        fun _ ↦ true) ↔ j.val = r.val := by
    intro d' r
    rw [singleCtrl_eq_true_iff]
    have hq : ohLightAncWire m n i hi hin r =
        subregEmb (qubitCountCOH m n) (oneHotAncillaOffset i) i
          (by have := oneHotAncillaOffset_add_le_total hi hin
              rw [qubitCountCOH_eq]; omega) r := by
      apply Fin.ext; simp [ohLightAncWire]
    rw [hq]
    have hc := congrFun (append2_comp_anc (A := oneHotAncillaQubits n) (D := n * m)
      (oneHotAncillaOffset_add_le_total hi hin) a (blocksToBits d')) r
    simp only [Function.comp_apply] at hc
    rw [hc, show a (subregEmb (oneHotAncillaQubits n) (oneHotAncillaOffset i) i
        (oneHotAncillaOffset_add_le_total hi hin) r) = oneHotIndexBits i j r from congrFun ha r]
    exact oneHotIndexBits_apply_iff j r
  have hprefix : ∀ (t : ℕ) (ht : t ≤ i),
      Circuit.eval ((List.finRange t).flatMap fun j' : Fin t ↦
        let jf : Fin n := ⟨j'.val, by omega⟩
        let ifin : Fin n := ⟨i, hin⟩
        have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [jf, ifin]; omega)
        let jfi : Fin i := ⟨j'.val, by omega⟩
        (multiCtrlSubregSwapSchedule
          (singleEmb (ohLightAncWire m n i hi hin jfi)) (fun _ ↦ true)
          (ohLightDataEmb m n jf) (ohLightDataEmb m n ifin)
          (ohLightAncWire_ne_data m n i hi hin jfi jf)
          (ohLightAncWire_ne_data m n i hi hin jfi ifin)
          (ohLightDataEmb_ne m n hne)).toCircuit)
        (ket (Fin.append a (blocksToBits d))) =
      if j.val < t then
        ket (Fin.append a (blocksToBits (fun k ↦ d (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k))))
      else
        ket (Fin.append a (blocksToBits d)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun j' : Fin (t + 1) ↦
            let jf : Fin n := ⟨j'.val, by omega⟩
            let ifin : Fin n := ⟨i, hin⟩
            have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [jf, ifin]; omega)
            let jfi : Fin i := ⟨j'.val, by omega⟩
            (multiCtrlSubregSwapSchedule
              (singleEmb (ohLightAncWire m n i hi hin jfi)) (fun _ ↦ true)
              (ohLightDataEmb m n jf) (ohLightDataEmb m n ifin)
              (ohLightAncWire_ne_data m n i hi hin jfi jf)
              (ohLightAncWire_ne_data m n i hi hin jfi ifin)
              (ohLightDataEmb_ne m n hne)).toCircuit) =
          (List.finRange t).flatMap (fun j' : Fin t ↦
            let jf : Fin n := ⟨j'.val, by omega⟩
            let ifin : Fin n := ⟨i, hin⟩
            have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [jf, ifin]; omega)
            let jfi : Fin i := ⟨j'.val, by omega⟩
            (multiCtrlSubregSwapSchedule
              (singleEmb (ohLightAncWire m n i hi hin jfi)) (fun _ ↦ true)
              (ohLightDataEmb m n jf) (ohLightDataEmb m n ifin)
              (ohLightAncWire_ne_data m n i hi hin jfi jf)
              (ohLightAncWire_ne_data m n i hi hin jfi ifin)
              (ohLightDataEmb_ne m n hne)).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      simp only [Fin.val_last]
      by_cases hjt : j.val < t
      · rw [ite_eq_left hjt, ite_eq_left (Nat.lt_succ_of_lt hjt)]
        rw [eval_multiCtrlSubregSwapSchedule_ket,
          ite_eq_right (mt (hwire_eq _ ⟨t, by omega⟩).mp (Nat.ne_of_lt hjt))]
      · rw [ite_eq_right hjt]
        by_cases hjeq : j.val = t
        · rw [ite_eq_left (by omega)]
          have hjeq_fin : (⟨t, by omega⟩ : Fin n) = j.castLE hin := Fin.ext hjeq.symm
          have hne_ti : (⟨t, by omega⟩ : Fin n) ≠ ⟨i, hin⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hswap_d :
              swapSubregBits (ohLightDataEmb m n ⟨t, by omega⟩) (ohLightDataEmb m n ⟨i, hin⟩)
                  (Fin.append a (blocksToBits d)) =
                Fin.append a (blocksToBits (fun k ↦ d (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k))) :=
            swapSubregBits_append2_data (A := oneHotAncillaQubits n) hne_ti _ _
          rw [eval_multiCtrlSubregSwapSchedule_ket,
            ite_eq_left ((hwire_eq _ ⟨t, by omega⟩).mpr hjeq), hswap_d]
          simp only [hjeq_fin]
        · rw [ite_eq_right (by omega)]
          rw [eval_multiCtrlSubregSwapSchedule_ket,
            ite_eq_right (mt (hwire_eq _ ⟨t, by omega⟩).mp hjeq)]
  rw [hprefix i (le_refl i)]
  by_cases hji : j.val < i
  · rw [ite_eq_left hji]
  · rw [ite_eq_right hji]
    have hjeq : j.castLE hin = ⟨i, hin⟩ := Fin.ext (by have := j.isLt; simp; omega)
    simp [hjeq]

private theorem oneHotEntanglingLightShuffle_eval_basis {m n : ℕ} (hn : 1 ≤ n)
    (b : Fin n → Fin m → Bool) :
    (oneHotEntanglingLightShuffleSchedule m n).toCircuit.eval
        (ket (Fin.append (fun _ ↦ false) (blocksToBits b))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          ket (Fin.append (oneHotEntanglingAncillaBits n σ)
            (blocksToBits (fun k ↦ b (σ⁻¹ k)))) := by
  rw [oneHotEntanglingLightShuffleSchedule, CircuitSchedule.toCircuit_seq, Circuit.eval_append,
    eval_oneHotEntanglingAncillaPrep_2reg hn, map_smul, map_sum,
    CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprefix : ∀ (t : ℕ) (ht : t ≤ n - 1),
      Circuit.eval ((List.finRange t).flatMap fun r : Fin t ↦
        (ohLightSwapLoop m n (r.val + 1) (by omega) (by omega)).toCircuit)
        (ket (Fin.append (oneHotEntanglingAncillaBits n σ) (blocksToBits b))) =
      ket (Fin.append (oneHotEntanglingAncillaBits n σ)
        (blocksToBits (fun k ↦ b ((extendPermPrefix (by omega)
          (partialPerm σ (t + 1) (by omega)))⁻¹ k)))) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil]
      rw [extendPermPrefix_one hn]
      simp
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun r : Fin (t + 1) ↦
            (ohLightSwapLoop m n (r.val + 1) (by omega) (by omega)).toCircuit) =
          (List.finRange t).flatMap (fun r : Fin t ↦
            (ohLightSwapLoop m n (r.val + 1) (by omega) (by omega)).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      simp only [Fin.val_last]
      rw [eval_ohLightSwapLoop (i := t + 1) (by omega) (by omega) _
        (monotoneFactorEquiv n σ ⟨t + 1, by omega⟩) _
        (oneHotEntanglingAncillaBits_subreg (by omega) (by omega) σ)]
      congr 1; congr 1; congr 1; funext k
      rw [partialPerm_succ σ (t := t + 1) (by omega),
        extendPermPrefix_recursive_inv (i := t + 1) (by omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmain := hprefix k (by simp)
  simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one, partialPerm_refl,
    extendPermPrefix_refl] using hmain

/-- **Correctness of `C_oh` (`main.tex:698-703`, Table II)**:
`oneHotEntanglingLightShuffleSchedule` implements the entangling light shuffle unitary `C` (Eq. (6))
with orthonormal one-hot ancilla states `oneHotEntanglingAncillaKet n`. -/
theorem oneHotEntanglingLightShuffle_correct {m n : ℕ} (hn : 1 ≤ n) (ψ : Fin n → Qubits m) :
    (oneHotEntanglingLightShuffleSchedule m n).toCircuit.eval
        (tensorQubits (ket (fun _ ↦ false)) (prodBlocksState ψ)) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          tensorQubits (oneHotEntanglingAncillaKet n σ) (prodBlocksState (fun k ↦ ψ (σ⁻¹ k))) := by
  rw [prodBlocksState_eq_sum, tensorQubits_sum_right]
  simp_rw [tensorQubits_smul_right, tensorQubits_ket, map_sum, map_smul,
    oneHotEntanglingLightShuffle_eval_basis hn, Finset.smul_sum]
  have hcomm :
      ∑ b : Fin n → Fin m → Bool,
        ∑ σ : Equiv.Perm (Fin n),
          (∏ k : Fin n, (ψ k).ofLp (b k)) •
            (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
              ket (Fin.append (oneHotEntanglingAncillaBits n σ)
                (blocksToBits (fun k ↦ b (σ⁻¹ k)))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          ∑ b : Fin n → Fin m → Bool,
            (∏ k : Fin n, (ψ k).ofLp (b k)) •
              ket (Fin.append (oneHotEntanglingAncillaBits n σ)
                (blocksToBits (fun k ↦ b (σ⁻¹ k)))) := by
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_comm]
  rw [hcomm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  rw [prodBlocksState_comp_perm ψ σ, tensorQubits_sum_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [tensorQubits_smul_right, oneHotEntanglingAncillaKet_eq, tensorQubits_ket]

/-! ### Exact Gate and Cycle Counts for `B̃_oh`, `Ã_oh`, and `C_oh` -/

/-- Exact gate count of `B̃_oh`. -/
theorem oneHotEntanglingShuffle_gateCount (m n : ℕ) (gc : GateCosts) :
    (oneHotEntanglingShuffleSchedule m n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (oneHotPrepSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2)) := by
  rw [oneHotEntanglingShuffleSchedule, CircuitSchedule.gateCount_seq,
    CircuitSchedule.gateCount_seq, permInitSchedule_gateCount,
    oneHotEntanglingAncillaPrepSchedule_gateCount, CircuitSchedule.gateCount_ofList, List.map_map]
  have hmap :
      ((List.finRange (n - 1)).map
        ((CircuitSchedule.gateCount gc) ∘ fun r : Fin (n - 1) ↦
          ohEntSwapLoop m n (r.val + 1) (by omega) (by omega))) =
      (List.finRange (n - 1)).map fun r ↦
        (r.val + 1) * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) := by
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply, ohEntSwapLoop, CircuitSchedule.gateCount_ofList, List.map_map,
      Function.comp_def, CircuitSchedule.gateCount_seq, multiCtrlSubregSwapSchedule_gateCount,
      List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    ring
  rw [hmap, list_sum_finRange_eq_sum_Ico n (fun i ↦ i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact cycle count of `B̃_oh`. -/
theorem oneHotEntanglingShuffle_cycleCount (m n : ℕ) (gc : GateCosts) :
    (oneHotEntanglingShuffleSchedule m n).cycleCount gc =
      (if 2 ≤ n then gc.x else 0) +
      ((Finset.Ico 1 n).sup fun i ↦ (oneHotPrepSchedule i).cycleCount gc) +
      ∑ i ∈ Finset.Ico 1 n, i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) := by
  rw [oneHotEntanglingShuffleSchedule, CircuitSchedule.cycleCount_seq,
    CircuitSchedule.cycleCount_seq, permInitSchedule_cycleCount,
    oneHotEntanglingAncillaPrepSchedule_cycleCount, CircuitSchedule.cycleCount_ofList, List.map_map]
  have hmap :
      ((List.finRange (n - 1)).map
        ((CircuitSchedule.cycleCount gc) ∘ fun r : Fin (n - 1) ↦
          ohEntSwapLoop m n (r.val + 1) (by omega) (by omega))) =
      (List.finRange (n - 1)).map fun r ↦
        (r.val + 1) * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) := by
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply, ohEntSwapLoop, CircuitSchedule.cycleCount_ofList, List.map_map,
      Function.comp_def, CircuitSchedule.cycleCount_seq, multiCtrlSubregSwapSchedule_cycleCount,
      List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    ring
  rw [hmap, list_sum_finRange_eq_sum_Ico n (fun i ↦ i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2))]
  ring

/-- Exact gate count of `Ã_oh`. -/
theorem oneHotEntanglingStatePrep_gateCount (n : ℕ) (gc : GateCosts) :
    (oneHotEntanglingStatePrepSchedule n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (oneHotPrepSchedule i).gateCount gc +
          i * permWidth n * (2 * gc.cx + gc.mcx 2)) := by
  simpa only [oneHotEntanglingStatePrepSchedule, add_zero] using
    oneHotEntanglingShuffle_gateCount 0 n gc

/-- Exact cycle count of `Ã_oh`. -/
theorem oneHotEntanglingStatePrep_cycleCount (n : ℕ) (gc : GateCosts) :
    (oneHotEntanglingStatePrepSchedule n).cycleCount gc =
      (if 2 ≤ n then gc.x else 0) +
      ((Finset.Ico 1 n).sup fun i ↦ (oneHotPrepSchedule i).cycleCount gc) +
      ∑ i ∈ Finset.Ico 1 n, i * permWidth n * (2 * gc.cx + gc.mcx 2) := by
  simpa only [oneHotEntanglingStatePrepSchedule, add_zero] using
    oneHotEntanglingShuffle_cycleCount 0 n gc

/-- Exact gate count of `C_oh`. -/
theorem oneHotEntanglingLightShuffle_gateCount (m n : ℕ) (gc : GateCosts) :
    (oneHotEntanglingLightShuffleSchedule m n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        ((oneHotPrepSchedule i).gateCount gc + i * m * (2 * gc.cx + gc.mcx 2)) := by
  rw [oneHotEntanglingLightShuffleSchedule, CircuitSchedule.gateCount_seq,
    oneHotEntanglingAncillaPrepSchedule_gateCount, CircuitSchedule.gateCount_ofList, List.map_map]
  have hmap :
      ((List.finRange (n - 1)).map
        ((CircuitSchedule.gateCount gc) ∘ fun r : Fin (n - 1) ↦
          ohLightSwapLoop m n (r.val + 1) (by omega) (by omega))) =
      (List.finRange (n - 1)).map fun r ↦ (r.val + 1) * m * (2 * gc.cx + gc.mcx 2) := by
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply, ohLightSwapLoop, CircuitSchedule.gateCount_ofList, List.map_map,
      Function.comp_def, multiCtrlSubregSwapSchedule_gateCount,
      List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    ring
  rw [hmap, list_sum_finRange_eq_sum_Ico n (fun i ↦ i * m * (2 * gc.cx + gc.mcx 2)),
    ← Finset.sum_add_distrib]

/-- Exact cycle count of `C_oh`. -/
theorem oneHotEntanglingLightShuffle_cycleCount (m n : ℕ) (gc : GateCosts) :
    (oneHotEntanglingLightShuffleSchedule m n).cycleCount gc =
      ((Finset.Ico 1 n).sup fun i ↦ (oneHotPrepSchedule i).cycleCount gc) +
      ∑ i ∈ Finset.Ico 1 n, i * m * (2 * gc.cx + gc.mcx 2) := by
  rw [oneHotEntanglingLightShuffleSchedule, CircuitSchedule.cycleCount_seq,
    oneHotEntanglingAncillaPrepSchedule_cycleCount, CircuitSchedule.cycleCount_ofList, List.map_map]
  have hmap :
      ((List.finRange (n - 1)).map
        ((CircuitSchedule.cycleCount gc) ∘ fun r : Fin (n - 1) ↦
          ohLightSwapLoop m n (r.val + 1) (by omega) (by omega))) =
      (List.finRange (n - 1)).map fun r ↦ (r.val + 1) * m * (2 * gc.cx + gc.mcx 2) := by
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply, ohLightSwapLoop, CircuitSchedule.cycleCount_ofList,
      List.map_map, Function.comp_def, multiCtrlSubregSwapSchedule_cycleCount,
      List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    ring
  rw [hmap, list_sum_finRange_eq_sum_Ico n (fun i ↦ i * m * (2 * gc.cx + gc.mcx 2))]

end

end Papers.arxiv_2504_17965
