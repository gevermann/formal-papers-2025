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

public import Papers.arxiv_2504_20832.FPE
public import Papers.arxiv_2504_20832.LocalRouting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate QFT on Uniform States (`lem_QFT_1D`) and Backward QFT (Section 3)

This module formalizes **Lemma 1.1 (`lem_QFT_1D`, `eq:AQFT_uni_def`)** and the Section 3 backward
QFT construction (`eq:backwardqft`) from Elisa Bäumer, David Sutter, and Stefan Woerner,
*"Approximate Quantum Fourier Transform in Logarithmic Depth on a Line"* (`arXiv:2504.20832`).

## Main definitions

* `hadamardOnBCircuit`, `swapABCircuit`: depth-1 1D nearest-neighbor circuits implementing
  `hadamardOnB n` (`I_A ⊗ H_B^{⊗ n}`) and `swapAB n` on the meshed `2n`-qubit line.
* `fpeBlockParam`, `aqftUniformCircuit`: explicit `2n`-qubit nearest-neighbor 1D circuit
  `SWAP · FPE^{(ε/2)} · QFS^{(ε/2)} · (I_A ⊗ H_B^{⊗ n})` approximating `qftAB n` on
  `uniformStateSetS n E P`.
* `qftBackwardAB`, `aqftBackwardCircuit`: the Section 3 inverse/backward QFT target unitary and
  its `2n`-qubit nearest-neighbor approximation
  `SWAP · FPĒ^{(ε/2)} · (QFS^{(ε/2)})† · (I_A ⊗ H_B^{⊗ n})`.

## Main results

* `hadamardOnBCircuit_matrix`, `swapABCircuit_matrix`: exact unitary semantics of the boundary
  depth-1 layers.
* `aqftUniformCircuit_depth_le`, `stateDist_qftAB_aqftUniformCircuit_le`: explicit depth and
  accuracy guarantees for `aqftUniformCircuit`.
* `lemma_aqft_uniform`, `lemma_aqft_uniform_one`, `lemma_aqft_uniform_poly`: **Lemma 1.1
  (`lem_QFT_1D`)** for general uniformity factor `P ≥ 0`, `P = 1`, and polynomial `P ≤ D * n ^ d`.
* `qftBackwardAB_eq_comp_on_stateSetS`, `star_qfs_hadamard_maps_uniformS_to_uniformTBar`,
  `lemma_aqft_backward`: Section 3 backward QFT (`eq:backwardqft`) in depth
  `O(log(n * max P 1 / ε^2))`.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

/-! ### Depth-1 Boundary Circuits: `hadamardOnBCircuit` and `swapABCircuit` -/

/-- Depth-1 nearest-neighbor circuit applying `H` to every `B`-register qubit `bWire n m`. -/
noncomputable def hadamardOnBCircuit (n : ℕ) : LineCircuit (2 * n) :=
  [singleQubitLayer ((List.finRange n).map fun m => bWire n m)
    ((List.nodup_finRange n).map (bWire n).injective) (fun _ => Gate.hadamard)]

theorem hadamardOnBCircuit_depth (n : ℕ) : (hadamardOnBCircuit n).depth = 1 := by
  rfl

private theorem prod_signVal_eq_signVal_sum {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    ∏ i ∈ s, ((Cslib.BitString.signVal (f i) : ℝ) : ℂ) =
      ((Cslib.BitString.signVal (∑ i ∈ s, f i) : ℝ) : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    change 1 = ((Cslib.BitString.signVal false : ℝ) : ℂ)
    simp [Cslib.BitString.signVal_false]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    have hadd : ∀ p q : Bool, p + q = (p ^^ q) := by intro p q; cases p <;> cases q <;> rfl
    rw [hadd, Cslib.BitString.signVal_xor]
    push_cast; rfl

theorem hadamardOnBCircuit_matrix (n : ℕ) :
    (hadamardOnBCircuit n).matrix = hadamardOnB n := by
  apply Subtype.ext; ext y x
  rw [hadamardOnBCircuit, LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul,
    matrix_singleQubitLayer_apply, hadamardOnB_eq_reindex, reindexUnitary_apply,
    Cslib.Quantum.coe_onSecond, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hiff : (∀ q : Fin (2 * n), q ∉ (List.finRange n).map (fun m => bWire n m) → y q = x q) ↔
      (meshedEquiv n y).1 = (meshedEquiv n x).1 := by
    constructor
    · intro h
      funext ℓ
      refine h (aWire n ℓ) ?_
      simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
      intro m hm
      exact aWire_ne_bWire n ℓ m hm.symm
    · intro h q hq
      have hodd : q.val % 2 = 0 := by
        by_contra he
        apply hq
        rw [List.mem_map]
        refine ⟨⟨q.val / 2, by omega⟩, List.mem_finRange _,
          Fin.ext (by simp only [bWire_val]; omega)⟩
      have hqa : q = aWire n ⟨n - 1 - q.val / 2, by omega⟩ :=
        Fin.ext (by simp only [aWire_val]; omega)
      rw [hqa]
      exact congrFun h ⟨n - 1 - q.val / 2, by omega⟩
  rw [if_congr hiff rfl rfl]
  split_ifs
  · rw [one_mul, hadamardN_apply, List.map_map]
    dsimp only [Function.comp_def]
    have hprod : ((List.finRange n).map (fun m : Fin n =>
          (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y (bWire n m)) (fun _ => x (bWire n m)))).prod =
        ∏ m : Fin n, (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y (bWire n m)) (fun _ => x (bWire n m)) :=
      (Fin.prod_univ_def _).symm
    rw [hprod]
    have hterm : ∀ m : Fin n,
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y (bWire n m)) (fun _ => x (bWire n m)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((Cslib.BitString.signVal ((meshedEquiv n x).2 m * (meshedEquiv n y).2 m) : ℝ) : ℂ) :=
      fun m => by
        rw [Gate.hadamard_apply]
        have hmul : (meshedEquiv n x).2 m * (meshedEquiv n y).2 m =
            (y (bWire n m) && x (bWire n m)) := by
          change (x (bWire n m) * y (bWire n m) : Bool) = _
          cases x (bWire n m) <;> cases y (bWire n m) <;> rfl
        rw [hmul]
        cases y (bWire n m) && x (bWire n m) <;> simp [Cslib.BitString.signVal, mul_comm]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_signVal_eq_signVal_sum]
    congr 1
    rw [← Complex.ofReal_pow, inv_pow]
    have hsq : ∀ m : ℕ, (Real.sqrt 2) ^ m = Real.sqrt ((2 ^ m : ℕ) : ℝ) := fun m => by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, Nat.pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
        norm_cast
    rw [hsq n]
  · rw [zero_mul]

/-- Depth-`≤ 1` nearest-neighbor circuit swapping every adjacent pair `(2s, 2s + 1)` on the meshed
`2n`-qubit line (`A_{n-1-s} ↔ B_s`), implementing `swapAB n`. -/
noncomputable def swapABCircuit (n : ℕ) : LineCircuit (2 * n) :=
  LineCircuit.mergeList
    ((List.finRange n).map fun s =>
      [LineLayer.singleton (.adj ⟨2 * s.val, by omega⟩ (by dsimp only; omega) swapGate)])
    (by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {s₁ s₂} hlt => ?_) (List.pairwise_lt_finRange n)
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
        LineLayer.support_singleton, LineGate.support_adj, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      have : s₁.val < s₂.val := hlt
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        (have := congrArg Fin.val h; dsimp only at this; omega))

theorem swapABCircuit_depth_le (n : ℕ) : (swapABCircuit n).depth ≤ 1 := by
  refine LineCircuit.depth_mergeList_le _ _ 1 fun C hC => ?_
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hC
  simp [LineCircuit.depth_cons, LineCircuit.depth_nil]

private theorem matrix_adj_swap {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) :
    (LineGate.adj q hq swapGate).toPlacedGate.matrix =
      permUnitary (wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩)) := by
  apply Subtype.ext; ext y x
  change (place (LineGate.adjEmb q hq) swapGate : Matrix _ _ ℂ) y x = _
  rw [place_apply, swapGate_apply, permUnitary_apply]
  have hne : q ≠ ⟨q.val + 1, hq⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hiff :
      ((∀ j, (¬∃ i, LineGate.adjEmb q hq i = j) → y j = x j) ∧
        (y (LineGate.adjEmb q hq 0) = x (LineGate.adjEmb q hq 1) ∧
         y (LineGate.adjEmb q hq 1) = x (LineGate.adjEmb q hq 0))) ↔
      y = wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩) x := by
    simp only [LineGate.adjEmb_zero, LineGate.adjEmb_one]
    constructor
    · rintro ⟨hoff, h0, h1⟩
      funext j
      rw [wirePerm_apply]
      by_cases hj0 : j = q
      · subst hj0; simp [h0]
      · by_cases hj1 : j = ⟨q.val + 1, hq⟩
        · subst hj1; simp [h1]
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          exact hoff j fun ⟨i, hi⟩ => by
            fin_cases i
            · exact hj0 (by simpa using hi.symm)
            · exact hj1 (by simpa using hi.symm)
    · intro hy; subst hy
      refine ⟨fun j hj => ?_, ?_, ?_⟩
      · have hj0 : j ≠ q := fun h => hj ⟨0, h.symm⟩
        have hj1 : j ≠ ⟨q.val + 1, hq⟩ := fun h => hj ⟨1, h.symm⟩
        simp [wirePerm_apply, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      · simp [wirePerm_apply]
      · simp [wirePerm_apply]
  dsimp only [Function.comp_apply]
  by_cases hc : y = wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩) x
  · obtain ⟨h1, h2⟩ := hiff.mpr hc
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hc]
  · rw [ite_eq_right hc]
    by_cases h1 : ∀ j, (¬∃ i, LineGate.adjEmb q hq i = j) → y j = x j
    · rw [ite_eq_left h1, ite_eq_right fun h2 => hc (hiff.mp ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

theorem swapABCircuit_matrix (n : ℕ) :
    (swapABCircuit n).matrix = swapAB n := by
  let σm : (m : ℕ) → Equiv.Perm (Fin (2 * n)) := fun m =>
    { toFun := fun q =>
        if q.val / 2 < m then
          if h : q.val % 2 = 0 then ⟨q.val + 1, by have := q.isLt; omega⟩
          else ⟨q.val - 1, by omega⟩
        else q
      invFun := fun q =>
        if q.val / 2 < m then
          if h : q.val % 2 = 0 then ⟨q.val + 1, by have := q.isLt; omega⟩
          else ⟨q.val - 1, by omega⟩
        else q
      left_inv := fun q => Fin.ext (by
        by_cases hlt : q.val / 2 < m
        · by_cases he : q.val % 2 = 0
          · have h1 : (q.val + 1) / 2 < m := by omega
            have h2 : (q.val + 1) % 2 ≠ 0 := by omega
            simp only [hlt, he, ↓reduceIte, ↓reduceDIte, h1, h2]; omega
          · have h1 : (q.val - 1) / 2 < m := by omega
            have h2 : (q.val - 1) % 2 = 0 := by omega
            simp only [hlt, he, ↓reduceIte, ↓reduceDIte, h1, h2]; omega
        · simp [hlt])
      right_inv := fun q => Fin.ext (by
        by_cases hlt : q.val / 2 < m
        · by_cases he : q.val % 2 = 0
          · have h1 : (q.val + 1) / 2 < m := by omega
            have h2 : (q.val + 1) % 2 ≠ 0 := by omega
            simp only [hlt, he, ↓reduceIte, ↓reduceDIte, h1, h2]; omega
          · have h1 : (q.val - 1) / 2 < m := by omega
            have h2 : (q.val - 1) % 2 = 0 := by omega
            simp only [hlt, he, ↓reduceIte, ↓reduceDIte, h1, h2]; omega
        · simp [hlt]) }
  have hfold_mul : ∀ (Cs : List (LineCircuit (2 * n))) (A : unitaryGroup (Fin (2 * n) → Bool) ℂ),
      Cs.foldr (fun C acc => acc * C.matrix) A = A * Cs.foldr (fun C acc => acc * C.matrix) 1 := by
    intro Cs A
    induction Cs with
    | nil => simp
    | cons C rest ihC => simp only [List.foldr_cons, ihC, mul_assoc]
  have hgen : ∀ (m : ℕ) (hm : m ≤ n),
      ((List.finRange m).map fun s =>
          [LineLayer.singleton (W := 2 * n)
            (.adj ⟨2 * s.val, by omega⟩ (by dsimp only; omega) swapGate)]).foldr
          (fun C acc => acc * LineCircuit.matrix C) 1 =
        permUnitary (wirePerm (σm m)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.finRange_zero, List.map_nil, List.foldr_nil]
      rw [← permUnitary_wirePerm_refl]
      congr 1
    | succ m ih =>
      have hsplit : List.finRange (m + 1) =
          (List.finRange m).map (Fin.castLE (Nat.le_succ m)) ++ [⟨m, Nat.lt_succ_self m⟩] := by
        rw [List.finRange_succ_last]; rfl
      rw [hsplit, List.map_append, List.map_singleton, List.foldr_append, List.foldr_cons,
        List.foldr_nil, one_mul]
      have hmap : ((List.finRange m).map (Fin.castLE (Nat.le_succ m))).map (fun s =>
            [LineLayer.singleton (W := 2 * n)
              (.adj ⟨2 * s.val, by have := s.isLt; omega⟩ (by dsimp only; have := s.isLt; omega)
                swapGate)]) =
          (List.finRange m).map (fun s =>
            [LineLayer.singleton (W := 2 * n)
              (.adj ⟨2 * s.val, by have := s.isLt; omega⟩ (by dsimp only; have := s.isLt; omega)
                swapGate)]) := by
        rw [List.map_map]; rfl
      rw [hmap, hfold_mul, ih (by omega), LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul,
        LineLayer.matrix_singleton, matrix_adj_swap, permUnitary_wirePerm_mul]
      congr 2; apply Equiv.ext; intro q; apply Fin.ext
      simp only [Equiv.trans_apply, σm, Equiv.coe_fn_mk]
      by_cases hlt : q.val / 2 < m
      · have hlt' : q.val / 2 < m + 1 := by omega
        have hne0 : q ≠ ⟨2 * m, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hne1 : q ≠ ⟨2 * m + 1, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        by_cases he : q.val % 2 = 0 <;> simp [hlt, hlt', he]
      · by_cases heq : q.val / 2 = m
        · have hlt' : q.val / 2 < m + 1 := by omega
          by_cases he : q.val % 2 = 0
          · have hq0 : q = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hq0, Equiv.swap_apply_left]
            have hnm : ¬((2 * m + 1) / 2 < m) := by omega
            have hlt0 : (2 * m) / 2 < m + 1 := by omega
            have he0 : (2 * m) % 2 = 0 := by omega
            simp only [hnm, hlt0, he0, ↓reduceIte, ↓reduceDIte]
          · have hq1 : q = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hq1, Equiv.swap_apply_right]
            have hnm : ¬((2 * m) / 2 < m) := by omega
            have hlt1 : (2 * m + 1) / 2 < m + 1 := by omega
            have he1 : (2 * m + 1) % 2 ≠ 0 := by omega
            simp only [hnm, hlt1, he1, ↓reduceIte, ↓reduceDIte]; omega
        · have hlt' : ¬(q.val / 2 < m + 1) := by omega
          have hne0 : q ≠ ⟨2 * m, by omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          have hne1 : q ≠ ⟨2 * m + 1, by omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          simp only [hlt, hlt', ↓reduceIte]
  rw [swapABCircuit, LineCircuit.matrix_mergeList]
  change ((List.finRange n).map fun s =>
      [LineLayer.singleton (W := 2 * n)
        (.adj ⟨2 * s.val, by omega⟩ (by dsimp only; omega) swapGate)]).foldr
      (fun C acc => acc * LineCircuit.matrix C) 1 = swapAB n
  rw [hgen n le_rfl]
  apply Subtype.ext; ext y x
  rw [permUnitary_apply, swapAB_apply]
  have hiff : y = wirePerm (σm n) x ↔
      ((meshedEquiv n y).1 = bitRev n (meshedEquiv n x).2 ∧
       (meshedEquiv n y).2 = bitRev n (meshedEquiv n x).1) := by
    constructor
    · intro hy; subst hy
      refine ⟨funext fun ℓ => ?_, funext fun m => ?_⟩
      · change x (σm n (aWire n ℓ)) = x (bWire n ℓ.rev)
        congr 1; apply Fin.ext
        simp only [σm, Equiv.coe_fn_mk, aWire_val, bWire_val, Fin.val_rev]
        have h1 : 2 * (n - 1 - ℓ.val) / 2 < n := by omega
        have h2 : 2 * (n - 1 - ℓ.val) % 2 = 0 := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte]; omega
      · change x (σm n (bWire n m)) = x (aWire n m.rev)
        congr 1; apply Fin.ext
        simp only [σm, Equiv.coe_fn_mk, aWire_val, bWire_val, Fin.val_rev]
        have h1 : (2 * m.val + 1) / 2 < n := by omega
        have h2 : (2 * m.val + 1) % 2 ≠ 0 := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte]; omega
    · rintro ⟨h1, h2⟩
      funext q
      rw [wirePerm_apply]
      have hlt : q.val / 2 < n := by omega
      by_cases he : q.val % 2 = 0
      · have hqa : q = aWire n ⟨n - 1 - q.val / 2, by omega⟩ :=
          Fin.ext (by simp only [aWire_val]; omega)
        have hstep := congrFun h1 ⟨n - 1 - q.val / 2, by omega⟩
        change y (aWire n ⟨n - 1 - q.val / 2, by omega⟩) =
          x (bWire n (⟨n - 1 - q.val / 2, by omega⟩ : Fin n).rev) at hstep
        rw [hqa, hstep]
        congr 1; apply Fin.ext
        simp only [σm, Equiv.coe_fn_mk, aWire_val, bWire_val, Fin.val_rev]
        have h1' : 2 * (n - 1 - (n - 1 - q.val / 2)) / 2 < n := by omega
        have h2' : 2 * (n - 1 - (n - 1 - q.val / 2)) % 2 = 0 := by omega
        simp only [h1', h2', ↓reduceIte, ↓reduceDIte]; omega
      · have hqb : q = bWire n ⟨q.val / 2, by omega⟩ :=
          Fin.ext (by simp only [bWire_val]; omega)
        have hstep := congrFun h2 ⟨q.val / 2, by omega⟩
        change y (bWire n ⟨q.val / 2, by omega⟩) =
          x (aWire n (⟨q.val / 2, by omega⟩ : Fin n).rev) at hstep
        rw [hqb, hstep]
        congr 1; apply Fin.ext
        simp only [σm, Equiv.coe_fn_mk, aWire_val, bWire_val, Fin.val_rev]
        have h1' : (2 * (q.val / 2) + 1) / 2 < n := by omega
        have h2' : (2 * (q.val / 2) + 1) % 2 ≠ 0 := by omega
        simp only [h1', h2', ↓reduceIte, ↓reduceDIte]; omega
  exact if_congr hiff rfl rfl

/-! ### Operator-Norm Bound Helper and Explicit Uniform AQFT Circuit (`lem_QFT_1D`) -/

private theorem norm_onFirst_sub_le_opNorm {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype E] [DecidableEq E] (U V : unitaryGroup ι ℂ)
    (φ : EuclideanSpace ℂ (ι × E)) :
    ‖unitaryEquiv (onFirst (κ := E) U) φ - unitaryEquiv (onFirst (κ := E) V) φ‖ ≤
      ‖U.val - V.val‖ * ‖φ‖ := by
  have hsq :
      ‖unitaryEquiv (onFirst (κ := E) U) φ - unitaryEquiv (onFirst (κ := E) V) φ‖ ^ 2 ≤
        (‖U.val - V.val‖ * ‖φ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, mul_pow, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    let φe : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun x => φ.ofLp (x, e))
    have hslice : ∑ x : ι,
          ‖(unitaryEquiv (onFirst (κ := E) U) φ -
              unitaryEquiv (onFirst (κ := E) V) φ).ofLp (x, e)‖ ^ 2 =
        ‖WithLp.toLp 2 ((U.val - V.val) *ᵥ φe.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      simp only [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, Cslib.Quantum.coe_onFirst,
        Matrix.kronecker_one_mulVec_apply, Matrix.sub_mulVec]
      rfl
    have hφe : ∑ x : ι, ‖φ.ofLp (x, e)‖ ^ 2 = ‖φe‖ ^ 2 := (EuclideanSpace.norm_sq_eq φe).symm
    rw [hslice, hφe, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec (U.val - V.val) φe) 2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- FPE block-size parameter `t = max 2 ⌈log₂(16 n² max(P, 1) / ε²)⌉`. -/
noncomputable def fpeBlockParam (n : ℕ) (ε P : ℝ) : ℕ :=
  max 2 (Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2)))

/-- Explicit `2n`-qubit nearest-neighbor 1D circuit approximating `QFT_AB` on `S_uni^{(P)}`
(`eq:AQFT_uni_def`, Proof of Lemma 1.1, L786–816):
`SWAP · FPE^{(ε/2)} · QFS^{(ε/2)} · (I_A ⊗ H_B^{⊗ n})`. -/
noncomputable def aqftUniformCircuit (n : ℕ) (ε P : ℝ) : LineCircuit (2 * n) :=
  hadamardOnBCircuit n ++
    approxQfsCircuit n (qfsKMax n (ε / 2)) ++
    approxFpeCircuit n (3 * fpeBlockParam n (ε / 2) P) ++
    swapABCircuit n

private theorem aqft_half_param_bounds {n : ℕ} {ε P : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let t := fpeBlockParam n (ε / 2) P
    2 ≤ t ∧
      16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2 ≤ (2 : ℝ) ^ t ∧
      (1 + 3 * (qfsKMax n (ε / 2) : ℝ) + (96 * (3 * t) + 2 : ℝ) + 1) ≤
        869 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) + 2036 := by
  intro t
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ max P 1 := le_max_right P 1
  have hε2_lt1 : ε ^ 2 < 1 := by nlinarith
  have harg_eq : 16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2 =
      64 * ((n : ℝ) ^ 2 * max P 1 / ε ^ 2) := by ring
  have harg_ge64 : 64 ≤ 16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2 := by
    rw [harg_eq]
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * max P 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * max P 1 := by nlinarith
      nlinarith
    linarith
  have hlogb_ge6 : 6 ≤ Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2) := by
    have h64 : Real.logb 2 64 = 6 := by
      have : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    rw [← h64]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) harg_ge64
  have ht2 : 2 ≤ t := le_max_left _ _
  have h2t : 16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2 ≤ (2 : ℝ) ^ t := by
    have hceil_le : Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2)) ≤ t :=
      le_max_right 2 _
    have hceil : Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2) ≤ (t : ℝ) := by
      calc Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2)
          ≤ (Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2)) : ℝ) :=
            Nat.le_ceil _
        _ ≤ (t : ℝ) := by exact_mod_cast hceil_le
    calc 16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2
        = (2 : ℝ) ^ Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
      _ = (2 : ℝ) ^ t := Real.rpow_natCast 2 t
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge0 : 0 ≤ Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
    apply Real.log_nonneg; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hsq_le : (n : ℝ) ^ 2 * max P 1 / ε ^ 2 ≤ ((n : ℝ) * max P 1 / ε ^ 2) ^ 2 := by
    have : ((n : ℝ) * max P 1 / ε ^ 2) ^ 2 =
        ((n : ℝ) ^ 2 * max P 1 / ε ^ 2) * (max P 1 / ε ^ 2) := by ring
    rw [this]
    have hge1 : 1 ≤ max P 1 / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * max P 1 / ε ^ 2 by positivity]
  have ht_bound : (t : ℝ) ≤ 7 + 3 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
    have ht_eq : t = Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2)) := by
      apply max_eq_right
      have hge2 : (2 : ℝ) ≤
          (Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2)) : ℝ) :=
        le_trans (by linarith) (Nat.le_ceil _)
      exact_mod_cast hge2
    have ht_lt : (t : ℝ) < Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2) + 1 := by
      rw [ht_eq]; exact Nat.ceil_lt_add_one (by linarith)
    have hlog64 : Real.log 64 / Real.log 2 = 6 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
      field_simp [ne_of_gt hlog2_pos]; norm_num
    have hlog_le : Real.log ((n : ℝ) ^ 2 * max P 1 / ε ^ 2) ≤
        2 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
      calc Real.log ((n : ℝ) ^ 2 * max P 1 / ε ^ 2)
          ≤ Real.log (((n : ℝ) * max P 1 / ε ^ 2) ^ 2) :=
            Real.log_le_log (by positivity) hsq_le
        _ = 2 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by rw [Real.log_pow]; norm_num
    have hdiv_le : Real.log ((n : ℝ) ^ 2 * max P 1 / ε ^ 2) / Real.log 2 ≤
        3 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    have hlogb : Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / (ε / 2) ^ 2) ≤
        6 + 3 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
      rw [Real.logb, harg_eq, Real.log_mul (by norm_num) (by positivity), add_div, hlog64]
      linarith
    linarith
  have hqfs_bound :
      3 * (qfsKMax n (ε / 2) : ℝ) ≤ 5 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) + 15 := by
    have hk := qfsKMax_le_log hn (half_pos hε0) (by linarith : ε / 2 < 1)
    have hdiv2 : (n : ℝ) / (ε / 2) = 2 * ((n : ℝ) / ε) := by ring
    have hne_le : (n : ℝ) / ε ≤ (n : ℝ) * max P 1 / ε ^ 2 := by
      have : (n : ℝ) * max P 1 / ε ^ 2 = ((n : ℝ) / ε) * (max P 1 / ε) := by ring
      rw [this]
      have hge1 : 1 ≤ max P 1 / ε := by rw [le_div_iff₀ hε0]; linarith
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) / ε by positivity]
    have hlog_ne : Real.log ((n : ℝ) / (ε / 2)) ≤
        Real.log 2 + Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
      rw [hdiv2, Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_le_log (by positivity) hne_le]
    have hdiv_ne : Real.log ((n : ℝ) / (ε / 2)) / Real.log 2 ≤
        1 + (5 / 3 : ℝ) * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    linarith
  exact ⟨ht2, h2t, by linarith⟩

theorem aqftUniformCircuit_depth_le {n : ℕ} {ε P : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((aqftUniformCircuit n ε P).depth : ℝ) ≤
      869 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) + 2036 := by
  have hdep_nat : (aqftUniformCircuit n ε P).depth ≤
      1 + 3 * qfsKMax n (ε / 2) + (96 * (3 * fpeBlockParam n (ε / 2) P) + 2) + 1 := by
    simp only [aqftUniformCircuit, LineCircuit.depth_append, hadamardOnBCircuit_depth]
    have h1 := approxQfsCircuit_depth_le n (qfsKMax n (ε / 2))
    have h2 := depth_approxFpeCircuit_le n (3 * fpeBlockParam n (ε / 2) P)
    have h3 := swapABCircuit_depth_le n
    omega
  have hdep_r : ((aqftUniformCircuit n ε P).depth : ℝ) ≤
      1 + 3 * (qfsKMax n (ε / 2) : ℝ) + (96 * (3 * (fpeBlockParam n (ε / 2) P : ℝ)) + 2) + 1 := by
    exact_mod_cast hdep_nat
  exact le_trans hdep_r (aqft_half_param_bounds (P := P) hn hε0 hε1).2.2

theorem stateDist_qftAB_aqftUniformCircuit_le {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {ε P : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hP : 0 ≤ P) :
    stateDist (uniformStateSetS n E P) (qftAB n) (aqftUniformCircuit n ε P).matrix ≤ ε := by
  obtain ⟨ht2, h2t, _⟩ := aqft_half_param_bounds (P := P) hn hε0 hε1
  set Q := (approxQfsCircuit n (qfsKMax n (ε / 2))).matrix
  set F := (approxFpeCircuit n (3 * fpeBlockParam n (ε / 2) P)).matrix
  have hmat : (aqftUniformCircuit n ε P).matrix = swapAB n * F * Q * hadamardOnB n := by
    simp only [aqftUniformCircuit, LineCircuit.matrix_append, hadamardOnBCircuit_matrix,
      swapABCircuit_matrix, Q, F, mul_assoc]
  have hqfs_op : ‖(qfsAB n).val - Q.val‖ ≤ ε / 2 :=
    (opNorm_qfsAB_sub_approxQfsCircuit_le n (qfsKMax n (ε / 2))).trans
      (qfsKMax_error_le hn (half_pos hε0))
  have hfpe_dist : stateDist (uniformStateSetT n E P) (fpeAB n) F ≤ ε / 2 :=
    stateDist_fpeAB_approxFpeCircuit_le hn ht2 (half_pos hε0) hP h2t
  refine stateDist_le_of_forall hε0.le fun ψ hψ => ?_
  have hψS : ψ ∈ stateSetS n E := (mem_uniformStateSetS_iff n).mp hψ |>.1
  have hnorm1 : ‖ψ‖ = 1 := (mem_stateSetS_iff n).mp hψS |>.1
  rw [hmat, ← qftAB_eq_comp_on_stateSetS n hψS]
  have honMul : ∀ A B : unitaryGroup (Fin (2 * n) → Bool) ℂ,
      onFirst (κ := E) (A * B) = onFirst (κ := E) A * onFirst (κ := E) B := fun A B => by
    apply Subtype.ext; simp [Cslib.Quantum.coe_onFirst, ← Matrix.mul_kronecker_mul]
  let mid := unitaryEquiv (onFirst (κ := E) (swapAB n * F * qfsAB n * hadamardOnB n)) ψ
  have htri :
      ‖unitaryEquiv (onFirst (κ := E) (swapAB n * fpeAB n * qfsAB n * hadamardOnB n)) ψ -
          unitaryEquiv (onFirst (κ := E) (swapAB n * F * Q * hadamardOnB n)) ψ‖ ≤
        ‖unitaryEquiv (onFirst (κ := E) (swapAB n * fpeAB n * qfsAB n * hadamardOnB n)) ψ - mid‖ +
          ‖mid - unitaryEquiv (onFirst (κ := E) (swapAB n * F * Q * hadamardOnB n)) ψ‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ mid _
  have hterm1 :
      ‖unitaryEquiv (onFirst (κ := E) (swapAB n * fpeAB n * qfsAB n * hadamardOnB n)) ψ - mid‖ ≤
        ε / 2 := by
    let φ := unitaryEquiv (onFirst (κ := E) (qfsAB n * hadamardOnB n)) ψ
    have hφT : φ ∈ uniformStateSetT n E P := qfs_hadamard_maps_uniformS_to_uniformT n P hψ
    have hlhs :
        unitaryEquiv (onFirst (κ := E) (swapAB n * fpeAB n * qfsAB n * hadamardOnB n)) ψ - mid =
          unitaryEquiv (onFirst (κ := E) (swapAB n))
            (unitaryEquiv (onFirst (κ := E) (fpeAB n)) φ -
              unitaryEquiv (onFirst (κ := E) F) φ) := by
      simp only [mid, φ, mul_assoc, honMul, unitaryEquiv_mul, map_sub]
    rw [hlhs, LinearIsometryEquiv.norm_map]
    refine le_trans ?_ hfpe_dist
    rw [stateDist_eq_sSup]
    refine le_csSup ?_ ⟨φ, hφT, rfl⟩
    refine ⟨2, ?_⟩
    rintro r ⟨χ, hχ, rfl⟩
    obtain ⟨_, hχ1, _, _⟩ := (mem_uniformStateSetT_iff n).mp hχ
    calc ‖unitaryEquiv (onFirst (κ := E) (fpeAB n)) χ - unitaryEquiv (onFirst (κ := E) F) χ‖
        ≤ ‖unitaryEquiv (onFirst (κ := E) (fpeAB n)) χ‖ +
            ‖unitaryEquiv (onFirst (κ := E) F) χ‖ := norm_sub_le _ _
      _ = 2 := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hχ1]; norm_num
  have hterm2 :
      ‖mid - unitaryEquiv (onFirst (κ := E) (swapAB n * F * Q * hadamardOnB n)) ψ‖ ≤ ε / 2 := by
    let η := unitaryEquiv (onFirst (κ := E) (hadamardOnB n)) ψ
    have hη1 : ‖η‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hnorm1]
    have hlhs :
        mid - unitaryEquiv (onFirst (κ := E) (swapAB n * F * Q * hadamardOnB n)) ψ =
          unitaryEquiv (onFirst (κ := E) (swapAB n * F))
            (unitaryEquiv (onFirst (κ := E) (qfsAB n)) η -
              unitaryEquiv (onFirst (κ := E) Q) η) := by
      simp only [mid, η, mul_assoc, honMul, unitaryEquiv_mul, map_sub]
    rw [hlhs, LinearIsometryEquiv.norm_map]
    exact (norm_onFirst_sub_le_opNorm (qfsAB n) Q η).trans (by rw [hη1, mul_one]; exact hqfs_op)
  linarith

/-- **Lemma 1.1 (`lem_QFT_1D`, `eq:AQFT_uni_def`)**: For every `n ≥ 1`, `0 < ε < 1`, and uniformity
factor `P ≥ 0`, there is a `2n`-qubit 1D nearest-neighbor unitary circuit `C` (explicitly
`aqftUniformCircuit n ε P`) of depth `≤ 869 * log(n * max P 1 / ε^2) + 2036` (and pure
`≤ 3820 * log(n * max P 1 / ε^2)` for `n ≥ 2`) such that
`dist_{S_uni^{(P)}}(QFT_AB, C) ≤ ε` for every finite reference system `E`. -/
theorem lemma_aqft_uniform {n : ℕ} {ε P : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hP : 0 ≤ P) :
    ∃ C : LineCircuit (2 * n),
      (C.depth : ℝ) ≤ 869 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) + 2036 ∧
      (2 ≤ n → (C.depth : ℝ) ≤ 3820 * Real.log ((n : ℝ) * max P 1 / ε ^ 2)) ∧
      (∀ (E : Type) [Fintype E] [DecidableEq E],
        stateDist (uniformStateSetS n E P) (qftAB n) C.matrix ≤ ε) := by
  refine ⟨aqftUniformCircuit n ε P, aqftUniformCircuit_depth_le hn hε0 hε1, ?_,
    fun E _ _ => stateDist_qftAB_aqftUniformCircuit_le hn hε0 hε1 hP⟩
  intro hn2
  have h1 := aqftUniformCircuit_depth_le (P := P) hn hε0 hε1
  have hge2 : (2 : ℝ) ≤ (n : ℝ) * max P 1 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hM1 : (1 : ℝ) ≤ max P 1 := le_max_right P 1
    have hε2 : ε ^ 2 < 1 := by nlinarith
    nlinarith
  have hlog_ge : (0.69 : ℝ) ≤ Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
    calc (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log ((n : ℝ) * max P 1 / ε ^ 2) := Real.log_le_log (by norm_num) hge2
  linarith

/-- Specialization of **Lemma 1.1 (`lem_QFT_1D`)** to `P = 1` (`S_uni^{(1)}`), as used in the
proof of **Theorem 1.2 (`thm_QFT_1D`)**. -/
theorem lemma_aqft_uniform_one {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((aqftUniformCircuit n ε 1).depth : ℝ) ≤ 869 * Real.log ((n : ℝ) / ε ^ 2) + 2036 ∧
    (2 ≤ n → ((aqftUniformCircuit n ε 1).depth : ℝ) ≤ 3820 * Real.log ((n : ℝ) / ε ^ 2)) ∧
    (∀ (E : Type*) [Fintype E] [DecidableEq E],
      stateDist (uniformStateSetS n E 1) (qftAB n) (aqftUniformCircuit n ε 1).matrix ≤ ε) := by
  have h1 := aqftUniformCircuit_depth_le (P := 1) hn hε0 hε1
  rw [max_self, mul_one] at h1
  refine ⟨h1, ?_, fun E _ _ => stateDist_qftAB_aqftUniformCircuit_le hn hε0 hε1 zero_le_one⟩
  intro hn2
  have hge2 : (2 : ℝ) ≤ (n : ℝ) / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hε2 : ε ^ 2 < 1 := by nlinarith
    nlinarith
  have hlog_ge : (0.69 : ℝ) ≤ Real.log ((n : ℝ) / ε ^ 2) := by
    calc (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log ((n : ℝ) / ε ^ 2) := Real.log_le_log (by norm_num) hge2
  linarith

/-- Polynomial-uniformity specialization of **Lemma 1.1 (`lem_QFT_1D`)**: when `P ≤ D * n ^ d` with
fixed `D ≥ 1, d : ℕ`, the circuit depth is `O_{D, d}(log(n / ε^2))`. -/
theorem lemma_aqft_uniform_poly {n d : ℕ} {ε P D : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hP : 0 ≤ P) (hD : 1 ≤ D) (hpoly : P ≤ D * (n : ℝ) ^ d) :
    ∃ C : LineCircuit (2 * n),
      (C.depth : ℝ) ≤
        (3820 * (d + 1) + 3820 * (Real.log D / Real.log 2)) * Real.log ((n : ℝ) / ε ^ 2) ∧
      (∀ (E : Type) [Fintype E] [DecidableEq E],
        stateDist (uniformStateSetS n E P) (qftAB n) C.matrix ≤ ε) := by
  obtain ⟨C, _, hdep2, hdist⟩ := lemma_aqft_uniform (by omega : 1 ≤ n) hε0 hε1 hP
  refine ⟨C, ?_, hdist⟩
  have h1 := hdep2 hn
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have hge2 : (2 : ℝ) ≤ (n : ℝ) / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / ε ^ 2) := Real.log_le_log (by norm_num) hge2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_le : max P 1 ≤ D * (n : ℝ) ^ d := max_le hpoly (by
    have : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by linarith)
    nlinarith)
  have hlog_bd : Real.log ((n : ℝ) * max P 1 / ε ^ 2) ≤
      ((d + 1 : ℝ) + Real.log D / Real.log 2) * Real.log ((n : ℝ) / ε ^ 2) := by
    have hprod_le : (n : ℝ) * max P 1 / ε ^ 2 ≤ D * ((n : ℝ) / ε ^ 2) ^ (d + 1) := by
      have hpow_le : (n : ℝ) ^ (d + 1) / ε ^ 2 ≤ ((n : ℝ) / ε ^ 2) ^ (d + 1) := by
        rw [div_pow]
        have hε_pow : (ε ^ 2) ^ (d + 1) ≤ ε ^ 2 := by
          rw [pow_succ']
          have hle1 : (ε ^ 2) ^ d ≤ 1 := pow_le_one₀ (by positivity) (le_of_lt hε2)
          nlinarith [show (0 : ℝ) < ε ^ 2 by positivity]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hε_pow
      calc (n : ℝ) * max P 1 / ε ^ 2
          ≤ (n : ℝ) * (D * (n : ℝ) ^ d) / ε ^ 2 := by gcongr
        _ = D * ((n : ℝ) ^ (d + 1) / ε ^ 2) := by rw [pow_succ']; ring
        _ ≤ D * ((n : ℝ) / ε ^ 2) ^ (d + 1) := by gcongr
    calc Real.log ((n : ℝ) * max P 1 / ε ^ 2)
        ≤ Real.log (D * ((n : ℝ) / ε ^ 2) ^ (d + 1)) :=
          Real.log_le_log (by positivity) hprod_le
      _ = Real.log D + (d + 1 : ℝ) * Real.log ((n : ℝ) / ε ^ 2) := by
          rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
          push_cast; ring
      _ ≤ (Real.log D / Real.log 2) * Real.log ((n : ℝ) / ε ^ 2) +
            (d + 1 : ℝ) * Real.log ((n : ℝ) / ε ^ 2) := by
          have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
          have : Real.log D ≤ (Real.log D / Real.log 2) * Real.log ((n : ℝ) / ε ^ 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
            exact mul_le_mul_of_nonneg_left hlog_ge hlogD
          linarith
      _ = ((d + 1 : ℝ) + Real.log D / Real.log 2) * Real.log ((n : ℝ) / ε ^ 2) := by ring
  nlinarith

/-! ### Section 3: Backward / Inverse QFT on Uniform States (`eq:backwardqft`) -/

/-- Exact backward/inverse `2n`-qubit QFT unitary on the meshed line (`eq:backwardqft`, Section 3),
acting as `bitRev · QFT†` on register `A` and identity on register `B`. -/
noncomputable def qftBackwardAB (n : ℕ) : unitaryGroup (Fin (2 * n) → Bool) ℂ :=
  reindexUnitary (meshedEquiv n) (onFirst (bitRevUnitary n * star (qftOnQubits n)))

theorem qftBackwardAB_eq_comp_ket_zero (n : ℕ) (a : Fin n → Bool) :
    unitaryEquiv (swapAB n * fpeBarAB n * star (qfsAB n) * hadamardOnB n)
        (meshedProd n (ket a) (ket (fun _ => false))) =
      unitaryEquiv (qftBackwardAB n) (meshedProd n (ket a) (ket (fun _ => false))) := by
  rw [backward_qft_identity n a]
  ext x
  rw [meshedProd_apply]
  conv_rhs => rw [unitaryEquiv_apply, qftBackwardAB, mulVec, dotProduct]
  let y₀ : Fin (2 * n) → Bool := (meshedEquiv n).symm (a, fun _ => false)
  rw [Finset.sum_eq_single y₀]
  · rw [reindexUnitary_apply, Cslib.Quantum.onFirst_apply, meshedProd_apply]
    simp only [y₀, Equiv.apply_symm_apply, ket_apply, ↓reduceIte, mul_one]
    by_cases hb : (meshedEquiv n x).2 = fun _ => false
    · simp only [hb, ↓reduceIte, mul_one]
      have hfq : fourierState n (-bitsEquivZMod n a) =
          unitaryEquiv (star (qftOnQubits n)) (ket a) := by
        have h := qftOnQubits_star_ket n (bitsEquivZMod n a)
        rw [Equiv.symm_apply_apply] at h; exact h.symm
      rw [hfq, ← unitaryEquiv_mul, unitaryEquiv_apply, mulVec, dotProduct,
        Finset.sum_eq_single a]
      · simp [ket_apply]
      · intro k _ hk; simp [ket_apply, hk]
      · simp
    · simp [hb]
  · intro y _ hy
    rw [meshedProd_apply, ket_apply, ket_apply]
    have : ¬((meshedEquiv n y).1 = a ∧ (meshedEquiv n y).2 = fun _ => false) := by
      rintro ⟨h1, h2⟩; apply hy; apply (meshedEquiv n).injective
      rw [Equiv.apply_symm_apply]; exact Prod.ext h1 h2
    by_cases h1 : (meshedEquiv n y).1 = a <;>
      by_cases h2 : (meshedEquiv n y).2 = fun _ => false <;> simp_all
  · simp

theorem qftBackwardAB_eq_comp_on_stateSetS (n : ℕ) {E : Type*} [Fintype E] [DecidableEq E]
    {ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)} (hψ : ψ ∈ stateSetS n E) :
    unitaryEquiv (onFirst (κ := E) (swapAB n * fpeBarAB n * star (qfsAB n) * hadamardOnB n)) ψ =
      unitaryEquiv (onFirst (κ := E) (qftBackwardAB n)) ψ := by
  rw [mem_stateSetS_iff] at hψ
  ext ⟨x, e⟩
  rw [unitaryEquiv_apply, unitaryEquiv_apply, Cslib.Quantum.coe_onFirst, Cslib.Quantum.coe_onFirst,
    Matrix.kronecker_one_mulVec_apply, Matrix.kronecker_one_mulVec_apply]
  have hcol : ∀ y : Fin (2 * n) → Bool, (meshedEquiv n y).2 = (fun _ => false) →
      ((swapAB n * fpeBarAB n * star (qfsAB n) * hadamardOnB n :
          unitaryGroup _ ℂ) : Matrix _ _ ℂ) x y =
      ((qftBackwardAB n : unitaryGroup _ ℂ) : Matrix _ _ ℂ) x y := by
    intro y hy
    have hyket : meshedProd n (ket (meshedEquiv n y).1) (ket (fun _ => false)) = ket y := by
      ext z
      rw [meshedProd_apply, ket_apply, ket_apply, ket_apply]
      have hiff : ((meshedEquiv n z).1 = (meshedEquiv n y).1 ∧
          (meshedEquiv n z).2 = fun _ => false) ↔ z = y := by
        rw [← hy, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]
      by_cases h1 : (meshedEquiv n z).1 = (meshedEquiv n y).1 <;>
        by_cases h2 : (meshedEquiv n z).2 = fun _ => false <;> simp_all
    have hq := congrArg (fun v : Qubits (2 * n) => v.ofLp x)
      (qftBackwardAB_eq_comp_ket_zero n (meshedEquiv n y).1)
    rw [hyket, unitaryEquiv_apply, unitaryEquiv_apply] at hq
    simpa [mulVec, dotProduct] using hq
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : (meshedEquiv n y).2 = fun _ => false
  · rw [hcol y hy]
  · rw [hψ.2 y e hy, mul_zero, mul_zero]

/-- Applying `QFS† · (I_A ⊗ H_B^{⊗ n})` maps `S_uni^{(P)}` into `T̄_uni^{(P)}` (Section 3, L559). -/
theorem star_qfs_hadamard_maps_uniformS_to_uniformTBar (n : ℕ) {E : Type*} [Fintype E]
    [DecidableEq E] (P : ℝ) {ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)}
    (hψ : ψ ∈ uniformStateSetS n E P) :
    unitaryEquiv (onFirst (κ := E) (star (qfsAB n) * hadamardOnB n)) ψ ∈
      uniformStateSetTBar n E P := by
  rw [mem_uniformStateSetS_iff, mem_stateSetS_iff] at hψ
  rw [mem_uniformStateSetTBar_iff]
  refine ⟨ampS n ψ, ?_, ?_, hψ.2⟩
  · rw [LinearIsometryEquiv.norm_map, hψ.1.1]
  · intro x e
    rw [unitaryEquiv_apply, Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply,
      mulVec, dotProduct]
    have hact : ∀ y : Fin (2 * n) → Bool, (meshedEquiv n y).2 = (fun _ => false) →
        ((star (qfsAB n) * hadamardOnB n : unitaryGroup _ ℂ) : Matrix _ _ ℂ) x y =
          if (meshedEquiv n x).1 = (meshedEquiv n y).1 then
            (fourierState n (-bitsEquivZMod n (meshedEquiv n y).1)).ofLp (meshedEquiv n x).2
          else 0 := by
      intro y hy
      rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
      · rw [Unitary.coe_star, Matrix.star_apply, qfsAB_apply, ite_eq_left rfl,
          hadamardOnB_eq_reindex, reindexUnitary_apply, Cslib.Quantum.coe_onSecond,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases h1 : (meshedEquiv n x).1 = (meshedEquiv n y).1
        · simp only [h1, ↓reduceIte, one_mul, hadamardN_apply, hy]
          have hdot : (fun _ : Fin n => false) ⬝ᵥ (meshedEquiv n x).2 = false := by
            change ∑ i : Fin n, (0 : Bool) * (meshedEquiv n x).2 i = 0; simp
          rw [hdot, Cslib.BitString.signVal_false, Complex.ofReal_one, mul_one,
            fourierState_apply, Complex.star_def, ← AddChar.map_neg_eq_conj, mul_comm]
          congr 2; ring
        · simp [h1]
      · intro z _ hz
        rw [Unitary.coe_star, Matrix.star_apply, qfsAB_apply, ite_eq_right hz, star_zero, zero_mul]
      · simp
    let y₀ : Fin (2 * n) → Bool := (meshedEquiv n).symm ((meshedEquiv n x).1, fun _ => false)
    rw [Finset.sum_eq_single y₀]
    · have hy0 : (meshedEquiv n y₀).2 = fun _ => false := by simp [y₀]
      rw [hact y₀ hy0]
      simp only [y₀, Equiv.apply_symm_apply, ↓reduceIte]
      rw [ampS_eq_ofLp, Equiv.symm_apply_apply, mul_comm]
    · intro y _ hy
      by_cases hyb : (meshedEquiv n y).2 = fun _ => false
      · rw [hact y hyb]
        have hne : (meshedEquiv n x).1 ≠ (meshedEquiv n y).1 := by
          intro h; apply hy; apply (meshedEquiv n).injective
          rw [Equiv.apply_symm_apply]; exact Prod.ext h.symm hyb
        simp [hne]
      · rw [hψ.1.2 y e hyb, mul_zero]
    · simp

/-- Explicit `2n`-qubit nearest-neighbor 1D circuit approximating `qftBackwardAB n` on
`S_uni^{(P)}` (`eq:backwardqft`, Section 3):
`SWAP · FPĒ^{(ε/2)} · (QFS^{(ε/2)})† · (I_A ⊗ H_B^{⊗ n})`. -/
noncomputable def aqftBackwardCircuit (n : ℕ) (ε P : ℝ) : LineCircuit (2 * n) :=
  hadamardOnBCircuit n ++
    (approxQfsCircuit n (qfsKMax n (ε / 2))).adjoint ++
    approxFpeBarCircuit n (3 * fpeBlockParam n (ε / 2) P) ++
    swapABCircuit n

theorem aqftBackwardCircuit_depth_le {n : ℕ} {ε P : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((aqftBackwardCircuit n ε P).depth : ℝ) ≤
      869 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) + 2036 := by
  have hdep_nat : (aqftBackwardCircuit n ε P).depth ≤
      1 + 3 * qfsKMax n (ε / 2) + (96 * (3 * fpeBlockParam n (ε / 2) P) + 2) + 1 := by
    simp only [aqftBackwardCircuit, LineCircuit.depth_append, LineCircuit.depth_adjoint,
      hadamardOnBCircuit_depth]
    have h1 := approxQfsCircuit_depth_le n (qfsKMax n (ε / 2))
    have h2 := depth_approxFpeBarCircuit_le n (3 * fpeBlockParam n (ε / 2) P)
    have h3 := swapABCircuit_depth_le n
    omega
  have hdep_r : ((aqftBackwardCircuit n ε P).depth : ℝ) ≤
      1 + 3 * (qfsKMax n (ε / 2) : ℝ) + (96 * (3 * (fpeBlockParam n (ε / 2) P : ℝ)) + 2) + 1 := by
    exact_mod_cast hdep_nat
  exact le_trans hdep_r (aqft_half_param_bounds (P := P) hn hε0 hε1).2.2

theorem stateDist_qftBackwardAB_aqftBackwardCircuit_le {n : ℕ} {E : Type*} [Fintype E]
    [DecidableEq E] {ε P : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hP : 0 ≤ P) :
    stateDist (uniformStateSetS n E P) (qftBackwardAB n)
        (aqftBackwardCircuit n ε P).matrix ≤ ε := by
  obtain ⟨ht2, h2t, _⟩ := aqft_half_param_bounds (P := P) hn hε0 hε1
  set Q := (approxQfsCircuit n (qfsKMax n (ε / 2))).adjoint.matrix
  set F := (approxFpeBarCircuit n (3 * fpeBlockParam n (ε / 2) P)).matrix
  have hmat : (aqftBackwardCircuit n ε P).matrix = swapAB n * F * Q * hadamardOnB n := by
    simp only [aqftBackwardCircuit, LineCircuit.matrix_append, hadamardOnBCircuit_matrix,
      swapABCircuit_matrix, Q, F, mul_assoc]
  have hqfs_op : ‖(star (qfsAB n)).val - Q.val‖ ≤ ε / 2 :=
    (opNorm_star_qfsAB_sub_adjoint_le n (qfsKMax n (ε / 2))).trans
      (qfsKMax_error_le hn (half_pos hε0))
  have hfpe_dist : stateDist (uniformStateSetTBar n E P) (fpeBarAB n) F ≤ ε / 2 :=
    stateDist_fpeBarAB_approxFpeBarCircuit_le hn ht2 (half_pos hε0) hP h2t
  refine stateDist_le_of_forall hε0.le fun ψ hψ => ?_
  have hψS : ψ ∈ stateSetS n E := (mem_uniformStateSetS_iff n).mp hψ |>.1
  have hnorm1 : ‖ψ‖ = 1 := (mem_stateSetS_iff n).mp hψS |>.1
  rw [hmat, ← qftBackwardAB_eq_comp_on_stateSetS n hψS]
  have honMul : ∀ A B : unitaryGroup (Fin (2 * n) → Bool) ℂ,
      onFirst (κ := E) (A * B) = onFirst (κ := E) A * onFirst (κ := E) B := fun A B => by
    apply Subtype.ext; simp [Cslib.Quantum.coe_onFirst, ← Matrix.mul_kronecker_mul]
  let mid := unitaryEquiv (onFirst (κ := E) (swapAB n * F * star (qfsAB n) * hadamardOnB n)) ψ
  have htri :
      ‖unitaryEquiv (onFirst (κ := E) (swapAB n * fpeBarAB n * star (qfsAB n) * hadamardOnB n)) ψ -
          unitaryEquiv (onFirst (κ := E) (swapAB n * F * Q * hadamardOnB n)) ψ‖ ≤
        ‖unitaryEquiv
            (onFirst (κ := E) (swapAB n * fpeBarAB n * star (qfsAB n) * hadamardOnB n)) ψ -
            mid‖ +
          ‖mid - unitaryEquiv (onFirst (κ := E) (swapAB n * F * Q * hadamardOnB n)) ψ‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ mid _
  have hterm1 :
      ‖unitaryEquiv
          (onFirst (κ := E) (swapAB n * fpeBarAB n * star (qfsAB n) * hadamardOnB n)) ψ -
          mid‖ ≤ ε / 2 := by
    let φ := unitaryEquiv (onFirst (κ := E) (star (qfsAB n) * hadamardOnB n)) ψ
    have hφT : φ ∈ uniformStateSetTBar n E P :=
      star_qfs_hadamard_maps_uniformS_to_uniformTBar n P hψ
    have hlhs :
        unitaryEquiv
            (onFirst (κ := E) (swapAB n * fpeBarAB n * star (qfsAB n) * hadamardOnB n)) ψ -
            mid =
          unitaryEquiv (onFirst (κ := E) (swapAB n))
            (unitaryEquiv (onFirst (κ := E) (fpeBarAB n)) φ -
              unitaryEquiv (onFirst (κ := E) F) φ) := by
      simp only [mid, φ, mul_assoc, honMul, unitaryEquiv_mul, map_sub]
    rw [hlhs, LinearIsometryEquiv.norm_map]
    refine le_trans ?_ hfpe_dist
    rw [stateDist_eq_sSup]
    refine le_csSup ?_ ⟨φ, hφT, rfl⟩
    refine ⟨2, ?_⟩
    rintro r ⟨χ, hχ, rfl⟩
    obtain ⟨_, hχ1, _, _⟩ := (mem_uniformStateSetTBar_iff n).mp hχ
    calc ‖unitaryEquiv (onFirst (κ := E) (fpeBarAB n)) χ - unitaryEquiv (onFirst (κ := E) F) χ‖
        ≤ ‖unitaryEquiv (onFirst (κ := E) (fpeBarAB n)) χ‖ +
            ‖unitaryEquiv (onFirst (κ := E) F) χ‖ := norm_sub_le _ _
      _ = 2 := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hχ1]; norm_num
  have hterm2 :
      ‖mid - unitaryEquiv (onFirst (κ := E) (swapAB n * F * Q * hadamardOnB n)) ψ‖ ≤ ε / 2 := by
    let η := unitaryEquiv (onFirst (κ := E) (hadamardOnB n)) ψ
    have hη1 : ‖η‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hnorm1]
    have hlhs :
        mid - unitaryEquiv (onFirst (κ := E) (swapAB n * F * Q * hadamardOnB n)) ψ =
          unitaryEquiv (onFirst (κ := E) (swapAB n * F))
            (unitaryEquiv (onFirst (κ := E) (star (qfsAB n))) η -
              unitaryEquiv (onFirst (κ := E) Q) η) := by
      simp only [mid, η, mul_assoc, honMul, unitaryEquiv_mul, map_sub]
    rw [hlhs, LinearIsometryEquiv.norm_map]
    exact (norm_onFirst_sub_le_opNorm (star (qfsAB n)) Q η).trans
      (by rw [hη1, mul_one]; exact hqfs_op)
  linarith

/-- **Section 3 (`eq:backwardqft`)**: the backward/inverse QFT on uniform input states
`S_uni^{(P)}` admits an explicit `2n`-qubit 1D nearest-neighbor circuit `aqftBackwardCircuit` of
depth `O(log(n * max P 1 / ε^2))`. -/
theorem lemma_aqft_backward {n : ℕ} {ε P : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hP : 0 ≤ P) :
    ∃ C : LineCircuit (2 * n),
      (C.depth : ℝ) ≤ 869 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) + 2036 ∧
      (2 ≤ n → (C.depth : ℝ) ≤ 3820 * Real.log ((n : ℝ) * max P 1 / ε ^ 2)) ∧
      (∀ (E : Type) [Fintype E] [DecidableEq E],
        stateDist (uniformStateSetS n E P) (qftBackwardAB n) C.matrix ≤ ε) := by
  refine ⟨aqftBackwardCircuit n ε P, aqftBackwardCircuit_depth_le hn hε0 hε1, ?_,
    fun E _ _ => stateDist_qftBackwardAB_aqftBackwardCircuit_le hn hε0 hε1 hP⟩
  intro hn2
  have h1 := aqftBackwardCircuit_depth_le (P := P) hn hε0 hε1
  have hge2 : (2 : ℝ) ≤ (n : ℝ) * max P 1 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hM1 : (1 : ℝ) ≤ max P 1 := le_max_right P 1
    have hε2 : ε ^ 2 < 1 := by nlinarith
    nlinarith
  have hlog_ge : (0.69 : ℝ) ≤ Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
    calc (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log ((n : ℝ) * max P 1 / ε ^ 2) := Real.log_le_log (by norm_num) hge2
  linarith

end Papers.arxiv_2504_20832
