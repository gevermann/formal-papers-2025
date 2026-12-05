module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.ControlledCNOTDepth
public import Papers.arxiv_2512_24982.ControlledPhaseLayers
public import Papers.arxiv_2512_24982.CliffordCanonicalForm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Controlled Clifford Circuits in Constant `T`-Depth (Theorem 5)

This module proves **Theorem 5 (`thm:ctrlclifford`)** of `arXiv:2512.24982`: given any `n`-qubit
Clifford circuit `C` (`n ≥ 1`, hence in particular `n ≥ 3`), its controlled unitary `c(U)` can be
implemented over `cliffordTGateSet` without ancillas with constant `T`-depth (`≤ 67 ≤ 280`) and
linear `T`-count (`≤ 37 * n ≤ 182 * n`).

## Main results

- `controlled_cnot_cliffordT`: ancilla-free Clifford+T implementation of `c(U_A)` with `T`-depth
  `≤ 36` and `T`-count `≤ 14 * n`.
- `controlled_clifford_constant_depth_tight`: for `1 ≤ n`, `c(C)` has ancilla-free `T`-depth
  `≤ 67` and `T`-count `≤ 37 * n`.
- `controlled_clifford_constant_depth` (**Theorem 5**, `thm:ctrlclifford`): for `3 ≤ n`, `c(C)`
  has ancilla-free `T`-depth `≤ 280` and `T`-count `≤ 182 * n`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Controlled eighth-root-of-unity global phase `c(ω^r I)` -/

private noncomputable def circuitGlobalPhase8 {n : ℕ} (r : Fin 8) : Circuit (n + 1) :=
  match r.1 with
  | 0 => []
  | 1 => [placedT (0 : Fin (n + 1))]
  | 2 => [placedS (0 : Fin (n + 1))]
  | 3 => [placedT (0 : Fin (n + 1)), placedS (0 : Fin (n + 1))]
  | 4 => circuitZ (0 : Fin (n + 1))
  | 5 => [placedT (0 : Fin (n + 1))] ++ circuitZ (0 : Fin (n + 1))
  | 6 => circuitSdg (0 : Fin (n + 1))
  | _ => circuitTdg (0 : Fin (n + 1))

private lemma circuitGlobalPhase8_isOver {n : ℕ} (r : Fin 8) :
    Circuit.IsOver cliffordTGateSet (circuitGlobalPhase8 (n := n) r) := by
  have hT : Circuit.IsOver cliffordTGateSet [placedT (0 : Fin (n + 1))] :=
    isOver_cons (placedT_mem_cliffordT _) (isOver_nil _)
  have hS : Circuit.IsOver cliffordTGateSet [placedS (0 : Fin (n + 1))] :=
    isOver_cons (placedS_mem_cliffordT _) (isOver_nil _)
  have hZ : Circuit.IsOver cliffordTGateSet (circuitZ (0 : Fin (n + 1))) :=
    isOver_mono cliffordGateSet_subset_cliffordT (circuitZ_isOver _)
  have hSdg : Circuit.IsOver cliffordTGateSet (circuitSdg (0 : Fin (n + 1))) :=
    isOver_mono cliffordGateSet_subset_cliffordT (circuitSdg_isOver _)
  have hTdg : Circuit.IsOver cliffordTGateSet (circuitTdg (0 : Fin (n + 1))) :=
    circuitTdg_isOver _
  fin_cases r <;> simp only [circuitGlobalPhase8]
  · exact isOver_nil _
  · exact hT
  · exact hS
  · exact isOver_cons (placedT_mem_cliffordT _) hS
  · exact hZ
  · exact isOver_append hT hZ
  · exact hSdg
  · exact hTdg

private lemma circuitGlobalPhase8_tDepth_le {n : ℕ} (r : Fin 8) :
    tDepth (circuitGlobalPhase8 (n := n) r) ≤ 1 := by
  have hT : tDepth [placedT (0 : Fin (n + 1))] ≤ 1 := tDepth_singleton_le _
  have hS : tDepth [placedS (0 : Fin (n + 1))] = 0 :=
    tDepth_eq_zero_of_disjoint
      (isOver_cons (placedS_mem_clifford _) (isOver_nil _)) disjoint_clifford_tOnly
  have hZ : tDepth (circuitZ (0 : Fin (n + 1))) = 0 :=
    tDepth_eq_zero_of_disjoint (circuitZ_isOver _) disjoint_clifford_tOnly
  have hSdg : tDepth (circuitSdg (0 : Fin (n + 1))) = 0 :=
    tDepth_eq_zero_of_disjoint (circuitSdg_isOver _) disjoint_clifford_tOnly
  have hTdg : tDepth (circuitTdg (0 : Fin (n + 1))) ≤ 1 := circuitTdg_tDepth_le _
  fin_cases r <;> simp only [circuitGlobalPhase8]
  · simp
  · exact hT
  · omega
  · have := tDepth_append_le [placedT (0 : Fin (n + 1))] [placedS (0 : Fin (n + 1))]
    change tDepth ([placedT (0 : Fin (n + 1))] ++ [placedS (0 : Fin (n + 1))]) ≤ 1
    omega
  · omega
  · have := tDepth_append_le [placedT (0 : Fin (n + 1))] (circuitZ (0 : Fin (n + 1)))
    omega
  · omega
  · omega

private lemma circuitGlobalPhase8_tCount_le {n : ℕ} (r : Fin 8) :
    tCount (circuitGlobalPhase8 (n := n) r) ≤ 1 := by
  have hT : tCount [placedT (0 : Fin (n + 1))] = 1 :=
    tCount_singleton_of_mem (placedT_mem_tOnly _)
  have hS : tCount [placedS (0 : Fin (n + 1))] = 0 :=
    tCount_eq_zero_of_disjoint
      (isOver_cons (placedS_mem_clifford _) (isOver_nil _)) disjoint_clifford_tOnly
  have hZ : tCount (circuitZ (0 : Fin (n + 1))) = 0 :=
    tCount_eq_zero_of_disjoint (circuitZ_isOver _) disjoint_clifford_tOnly
  have hSdg : tCount (circuitSdg (0 : Fin (n + 1))) = 0 :=
    tCount_eq_zero_of_disjoint (circuitSdg_isOver _) disjoint_clifford_tOnly
  have hTdg : tCount (circuitTdg (0 : Fin (n + 1))) = 1 := circuitTdg_tCount _
  fin_cases r <;> simp only [circuitGlobalPhase8]
  · simp
  · omega
  · omega
  · change tCount ([placedT (0 : Fin (n + 1))] ++ [placedS (0 : Fin (n + 1))]) ≤ 1
    rw [tCount_append]; omega
  · omega
  · rw [tCount_append]; omega
  · omega
  · omega

private lemma place_wire1_diag_apply {n : ℕ} (q : Fin n) (U : unitaryGroup (Fin 1 → Bool) ℂ)
    (ph : ℂ) (hU : ∀ u v : Fin 1 → Bool, (U : Matrix _ _ ℂ) u v =
      if u 0 = v 0 then (if v 0 then ph else 1) else 0) (a b : Fin n → Bool) :
    ((place (wire1 q) U : unitaryGroup _ ℂ) : Matrix _ _ ℂ) a b =
      if a = b then (if b q then ph else 1) else 0 := by
  rw [place_apply, hU]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, ite_eq_left (fun _ _ ↦ rfl), ite_eq_left rfl]
    simp only [Function.comp_apply, wire1_apply]
    by_cases hq : a q = true <;> simp [hq]
  · rw [ite_eq_right hab]
    by_cases hoff : ∀ j, (¬∃ i : Fin 1, wire1 q i = j) → a j = b j
    · have hq : a q ≠ b q := by
        intro hq; apply hab; funext j
        by_cases hjq : j = q
        · subst hjq; exact hq
        · exact hoff j (by
            rintro ⟨i, hi⟩; rw [Fin.eq_zero i, wire1_apply] at hi; exact hjq hi.symm)
      rw [ite_eq_left hoff, ite_eq_right]
      simpa only [Function.comp_apply, wire1_apply] using hq
    · rw [ite_eq_right hoff]

private lemma circuitGlobalPhase8_matrix_apply {n : ℕ} (r : Fin 8) (y x : Fin (n + 1) → Bool) :
    ((circuitGlobalPhase8 (n := n) r).matrix : Matrix _ _ ℂ) y x =
      if y = x then
        if x 0 then Complex.exp (Complex.I * Real.pi / 4) ^ r.1 else 1
      else 0 := by
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  have hω2 : ω ^ 2 = Complex.I := by
    change Complex.exp (Complex.I * Real.pi / 4) ^ 2 = Complex.I
    rw [← Complex.exp_nat_mul]
    have h : (2 : ℕ) * (Complex.I * Real.pi / 4) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  have hω3 : ω ^ 3 = Complex.I * ω := by rw [pow_succ', hω2, mul_comm]
  have hω4 : ω ^ 4 = -1 := by
    have : ω ^ 4 = (ω ^ 2) ^ 2 := by ring
    rw [this, hω2, Complex.I_sq]
  have hω5 : ω ^ 5 = -1 * ω := by rw [pow_succ', hω4, mul_comm]
  have hω6 : ω ^ 6 = -Complex.I := by
    have : ω ^ 6 = ω ^ 4 * ω ^ 2 := by ring
    rw [this, hω4, hω2]; ring
  have hω7 : ω ^ 7 = Complex.exp (-(Complex.I * Real.pi / 4)) := by
    have h8 : ω ^ 8 = 1 := by
      have : ω ^ 8 = (ω ^ 4) ^ 2 := by ring
      rw [this, hω4]; norm_num
    have hne : ω ≠ 0 := Complex.exp_ne_zero _
    have hmul : ω * Complex.exp (-(Complex.I * Real.pi / 4)) = 1 := by
      simp only [ω, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hmul7 : ω * ω ^ 7 = 1 := by rw [← pow_succ']; exact h8
    exact mul_left_cancel₀ hne (hmul7.trans hmul.symm)
  have hS_mat : ∀ a b : Fin (n + 1) → Bool,
      ((Circuit.matrix [placedS (0 : Fin (n + 1))]) : Matrix _ _ ℂ) a b =
        if a = b then (if b 0 then Complex.I else 1) else 0 := fun a b ↦ by
    rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    exact placedS_matrix_apply (0 : Fin (n + 1)) a b
  have hZ_mat : ∀ a b : Fin (n + 1) → Bool,
      ((Circuit.matrix (circuitZ (0 : Fin (n + 1)))) : Matrix _ _ ℂ) a b =
        if a = b then (if b 0 then -1 else 1) else 0 := fun a b ↦ by
    rw [circuitZ_matrix]
    exact place_wire1_diag_apply 0 Gate.pauliZ (-1)
      (fun u v ↦ by rw [Gate.pauliZ_apply]; by_cases h : u 0 = v 0 <;> simp [h]) a b
  have hSdg_mat : ∀ a b : Fin (n + 1) → Bool,
      ((Circuit.matrix (circuitSdg (0 : Fin (n + 1)))) : Matrix _ _ ℂ) a b =
        if a = b then (if b 0 then -Complex.I else 1) else 0 := fun a b ↦ by
    rw [circuitSdg_matrix]
    exact place_wire1_diag_apply 0 phaseSdg (-Complex.I) phaseSdg_apply a b
  have hT_mat : ∀ a b : Fin (n + 1) → Bool,
      ((Circuit.matrix [placedT (0 : Fin (n + 1))]) : Matrix _ _ ℂ) a b =
        if a = b then (if b 0 then ω else 1) else 0 := fun a b ↦ by
    simpa [Circuit.matrix_cons, Circuit.matrix_nil, one_mul] using
      placedT_matrix_apply (0 : Fin (n + 1)) a b
  fin_cases r <;> simp only [circuitGlobalPhase8]
  · simp [Matrix.one_apply]
  · simpa [ω] using hT_mat y x
  · change _ = if y = x then (if x 0 then ω ^ 2 else 1) else 0
    rw [hω2]; exact hS_mat y x
  · change ((Circuit.matrix ([placedT (0 : Fin (n + 1))] ++ [placedS (0 : Fin (n + 1))])) :
        Matrix _ _ ℂ) y x = if y = x then (if x 0 then ω ^ 3 else 1) else 0
    rw [Circuit.matrix_append, Submonoid.coe_mul, diag_mul_diag _ _ _ _ hS_mat hT_mat]
    by_cases hyx : y = x
    · subst hyx; cases y 0 <;> simp [hω3]
    · simp [hyx]
  · change _ = if y = x then (if x 0 then ω ^ 4 else 1) else 0
    rw [hω4]; exact hZ_mat y x
  · change _ = if y = x then (if x 0 then ω ^ 5 else 1) else 0
    rw [Circuit.matrix_append, Submonoid.coe_mul, diag_mul_diag _ _ _ _ hZ_mat hT_mat]
    by_cases hyx : y = x
    · subst hyx; cases y 0 <;> simp [hω5]
    · simp [hyx]
  · change _ = if y = x then (if x 0 then ω ^ 6 else 1) else 0
    rw [hω6]; exact hSdg_mat y x
  · change _ = if y = x then (if x 0 then ω ^ 7 else 1) else 0
    rw [hω7]; exact circuitTdg_matrix_apply (0 : Fin (n + 1)) y x

private lemma controlledUnitary_smul_omega_pow {n : ℕ} (r : Fin 8)
    {U V : unitaryGroup (Fin n → Bool) ℂ}
    (hUV : U.1 = (Complex.exp (Complex.I * Real.pi / 4) ^ r.1) • V.1) :
    controlledUnitary U = (circuitGlobalPhase8 (n := n) r).matrix * controlledUnitary V := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [circuitGlobalPhase8_matrix_apply, ite_eq_left rfl, controlledUnitary_apply,
      controlledUnitary_apply]
    by_cases h0 : y 0 = x 0
    · rw [ite_eq_left h0, ite_eq_left h0, h0]
      cases hx : x 0
      · simp
      · simp [hUV, Matrix.smul_apply, smul_eq_mul]
    · rw [ite_eq_right h0, ite_eq_right h0, mul_zero]
  · intro z _ hz
    rw [circuitGlobalPhase8_matrix_apply, ite_eq_right hz.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ y) h

/-! ### Controlled Pauli string `c(pauliXZ a b)` (pure Clifford, `T`-depth `0`, `T`-count `0`) -/

private theorem controlled_pauliXZ {n : ℕ} (a b : Fin n → ZMod 2) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordGateSet W ∧
      Circuit.matrix W = controlledUnitary (pauliXZ a b) := by
  let CZs : Circuit (n + 1) :=
    (((List.finRange n).filter fun q ↦ decide (b q = 1)).map fun q ↦
      circuitCZ (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm).flatten
  let CXs : Circuit (n + 1) :=
    ((List.finRange n).filter fun q ↦ decide (a q = 1)).map fun q ↦
      placedCNOT (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm
  have hCZs_over : Circuit.IsOver cliffordGateSet CZs := by
    intro g hg; obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hL; exact circuitCZ_isOver _ _ _ g hgL
  have hCXs_over : Circuit.IsOver cliffordGateSet CXs := by
    intro g hg; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg; exact placedCNOT_mem_clifford _ _ _
  have hcz_ctrl : ∀ q : Fin n,
      Circuit.matrix (circuitCZ (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm) =
        controlledUnitary (pauliXZ 0 (Pi.single q 1)) := by
    intro q
    rw [circuitCZ_matrix, pauliXZ_singleZ]
    apply Subtype.ext; ext y x
    rw [place_apply, czGate_apply, controlledUnitary_apply, place_apply, Gate.pauliZ_apply]
    by_cases h0 : y 0 = x 0
    · rw [ite_eq_left h0]
      have hiff_off :
          (∀ j : Fin (n + 1),
            (¬∃ i : Fin 2, wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm i = j) →
              y j = x j) ↔
          (∀ j : Fin n, (¬∃ i : Fin 1, wire1 q i = j) → (y ∘ Fin.succ) j = (x ∘ Fin.succ) j) := by
        constructor
        · intro h j hj; exact h j.succ (by
            rintro ⟨i, hi⟩; fin_cases i
            · exact Fin.succ_ne_zero j hi.symm
            · exact hj ⟨0, Fin.succ_injective _ hi⟩)
        · intro h j hj; revert hj
          refine Fin.cases (fun _ ↦ h0) (fun j' hj ↦ h j' ?_) j
          rintro ⟨i, hi⟩
          have hja : j' = q := by simpa [Fin.eq_zero i, wire1_apply] using hi.symm
          exact hj ⟨1, by rw [wire2_one, hja]⟩
      by_cases hx0 : x 0 = true
      · rw [ite_eq_left hx0, if_congr hiff_off rfl rfl]
        by_cases hoff : ∀ j : Fin n,
            (¬∃ i : Fin 1, wire1 q i = j) → (y ∘ Fin.succ) j = (x ∘ Fin.succ) j
        · rw [ite_eq_left hoff, ite_eq_left hoff]
          have hyx_sub :
              (y ∘ wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm =
                x ∘ wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm) ↔
              ((y ∘ Fin.succ) ∘ wire1 q) 0 = ((x ∘ Fin.succ) ∘ wire1 q) 0 := by
            simp only [funext_iff, Function.comp_apply, Fin.forall_fin_two, wire2_zero,
              wire2_one, wire1_apply, h0, true_and]
          rw [if_congr hyx_sub rfl rfl]
          cases hxq : x q.succ <;> cases hyq : y q.succ <;>
            simp [Function.comp_apply, wire2_zero, wire2_one, wire1_apply, hx0, hxq, hyq]
        · rw [ite_eq_right hoff, ite_eq_right hoff]
      · rw [ite_eq_right hx0]
        have hxf : x 0 = false := Bool.eq_false_iff.mpr hx0
        have hiff_all :
            ((∀ j : Fin (n + 1),
              (¬∃ i : Fin 2, wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm i = j) →
                y j = x j) ∧
              y ∘ wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm =
                x ∘ wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm) ↔
            y ∘ Fin.succ = x ∘ Fin.succ := by
          constructor
          · rintro ⟨hoff, hon⟩; funext j
            by_cases hjq : j = q
            · subst hjq; simpa [wire2_one] using congrFun hon 1
            · exact hoff j.succ (by
                rintro ⟨i, hi⟩; fin_cases i
                · exact Fin.succ_ne_zero j hi.symm
                · exact hjq (Fin.succ_injective _ hi.symm))
          · intro hs
            refine ⟨fun j _ ↦ Fin.cases h0 (fun j' ↦ congrFun hs j') j, ?_⟩
            funext i; fin_cases i
            · simpa [wire2_zero] using h0
            · simpa [wire2_one] using congrFun hs q
        have h1 : (if (x ∘ wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm) 0 &&
            (x ∘ wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm) 1 then (-1 : ℂ)
            else 1) = 1 := by simp [wire2_zero, hxf]
        rw [h1, ← ite_and, if_congr hiff_all rfl rfl]
    · rw [ite_eq_right h0]
      by_cases hoff : ∀ j : Fin (n + 1),
          (¬∃ i : Fin 2, wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm i = j) →
            y j = x j
      · rw [ite_eq_left hoff]
        have hne : y ∘ wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm ≠
            x ∘ wire2 (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm := fun h ↦
          h0 (by simpa [wire2_zero] using congrFun h 0)
        rw [ite_eq_right hne]
      · rw [ite_eq_right hoff]
  have hcx_ctrl : ∀ q : Fin n,
      (placedCNOT (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm).matrix =
        controlledUnitary (pauliXZ (Pi.single q 1) 0) := by
    intro q
    rw [pauliXZ_singleX]
    apply Subtype.ext; ext y x
    rw [placedCNOT_matrix_apply, controlledUnitary_apply, place_apply, Gate.not_apply]
    by_cases h0 : y 0 = x 0
    · rw [ite_eq_left h0]
      by_cases hx0 : x 0 = true
      · rw [ite_eq_left hx0]
        have hiff : y = Function.update x q.succ (x q.succ ^^ x 0) ↔
            ((∀ j : Fin n, (¬∃ i : Fin 1, wire1 q i = j) → (y ∘ Fin.succ) j = (x ∘ Fin.succ) j) ∧
              (y ∘ Fin.succ) ∘ wire1 q = fun _ ↦ !((x ∘ Fin.succ) ∘ wire1 q) 0) := by
          constructor
          · intro h; subst h
            refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
            · have hne : j.succ ≠ q.succ := fun heq ↦ hj ⟨0, Fin.succ_injective _ heq.symm⟩
              simp [Function.comp_apply, Function.update_of_ne hne]
            · simp [Fin.eq_zero i, wire1_apply, Function.comp_apply, Function.update_self, hx0]
          · rintro ⟨hoff, hon⟩; funext j
            refine Fin.cases (by simp [h0, Function.update_of_ne (Fin.succ_ne_zero q).symm])
              (fun j' ↦ ?_) j
            by_cases hjq : j' = q
            · subst hjq
              have h1 := congrFun hon 0
              simp only [Function.comp_apply, wire1_apply] at h1
              simp [Function.update_self, hx0, h1]
            · rw [Function.update_of_ne (Fin.succ_injective _ |>.ne hjq)]
              exact hoff j' (by
                rintro ⟨i, hi⟩; rw [Fin.eq_zero i, wire1_apply] at hi; exact hjq hi.symm)
        rw [← ite_and, if_congr hiff rfl rfl]
      · rw [ite_eq_right hx0]
        have hxf : x 0 = false := Bool.eq_false_iff.mpr hx0
        have hupd : Function.update x q.succ (x q.succ ^^ x 0) = x := by
          funext j; by_cases hj : j = q.succ <;> simp [hj, hxf]
        rw [hupd]
        have hiff : y = x ↔ y ∘ Fin.succ = x ∘ Fin.succ :=
          ⟨fun h ↦ by rw [h], fun hs ↦ funext (Fin.cases h0 (fun j ↦ congrFun hs j))⟩
        rw [if_congr hiff rfl rfl]
    · rw [ite_eq_right h0]
      have hne : y ≠ Function.update x q.succ (x q.succ ^^ x 0) := fun h ↦
        h0 (by simpa [Function.update_of_ne (Fin.succ_ne_zero q).symm] using congrFun h 0)
      rw [ite_eq_right hne]
  have hCZs_mat : CZs.matrix = controlledUnitary (pauliXZ 0 b) := by
    have haux : ∀ l : List (Fin n), l.Nodup →
        Circuit.matrix (((l.filter fun q ↦ decide (b q = 1)).map fun q ↦
          circuitCZ (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm).flatten) =
        controlledUnitary (pauliXZ 0 (fun q ↦ if q ∈ l then b q else 0)) := by
      intro l; induction l with
      | nil =>
        intro _
        change (1 : unitaryGroup _ ℂ) = controlledUnitary (pauliXZ 0 0)
        rw [pauliXZ_zero, controlledUnitary_one]
      | cons q l ih =>
        intro hnd; obtain ⟨hqnl, hlnd⟩ := List.nodup_cons.mp hnd
        rw [List.filter_cons]
        by_cases hb1 : b q = 1
        · simp only [decide_eq_true hb1, ↓reduceIte, List.map_cons, List.flatten_cons,
            Circuit.matrix_append, ih hlnd, hcz_ctrl, ← controlledUnitary_mul]
          congr 1; apply Subtype.ext; rw [pauliXZ_mul]
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, ZMod.val_zero, pow_zero,
            one_smul, add_zero]
          congr 2; funext i; by_cases hiq : i = q
          · subst hiq; simp [hqnl, hb1]
          · simp [hiq]
        · have hb0 : b q = 0 :=
            ((by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (b q)).resolve_right hb1
          simp only [decide_eq_false hb1, Bool.false_eq_true, ↓reduceIte, ih hlnd]
          congr 2; funext i; by_cases hiq : i = q
          · subst hiq; simp [hqnl, hb0]
          · simp [hiq]
    simpa [CZs] using haux (List.finRange n) (List.nodup_finRange n)
  have hCXs_mat : CXs.matrix = controlledUnitary (pauliXZ a 0) := by
    have haux : ∀ l : List (Fin n), l.Nodup →
        Circuit.matrix ((l.filter fun q ↦ decide (a q = 1)).map fun q ↦
          placedCNOT (0 : Fin (n + 1)) q.succ (Fin.succ_ne_zero q).symm) =
        controlledUnitary (pauliXZ (fun q ↦ if q ∈ l then a q else 0) 0) := by
      intro l; induction l with
      | nil =>
        intro _
        change (1 : unitaryGroup _ ℂ) = controlledUnitary (pauliXZ 0 0)
        rw [pauliXZ_zero, controlledUnitary_one]
      | cons q l ih =>
        intro hnd; obtain ⟨hqnl, hlnd⟩ := List.nodup_cons.mp hnd
        rw [List.filter_cons]
        by_cases ha1 : a q = 1
        · simp only [decide_eq_true ha1, ↓reduceIte, List.map_cons, Circuit.matrix_cons,
            ih hlnd, hcx_ctrl, ← controlledUnitary_mul]
          congr 1; apply Subtype.ext; rw [pauliXZ_mul]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, pow_zero,
            one_smul, add_zero]
          congr 2; funext i; by_cases hiq : i = q
          · subst hiq; simp [hqnl, ha1]
          · simp [hiq]
        · have ha0 : a q = 0 :=
            ((by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (a q)).resolve_right ha1
          simp only [decide_eq_false ha1, Bool.false_eq_true, ↓reduceIte, ih hlnd]
          congr 2; funext i; by_cases hiq : i = q
          · subst hiq; simp [hqnl, ha0]
          · simp [hiq]
    simpa [CXs] using haux (List.finRange n) (List.nodup_finRange n)
  refine ⟨CZs ++ CXs, isOver_append hCZs_over hCXs_over, ?_⟩
  rw [Circuit.matrix_append, hCXs_mat, hCZs_mat, ← controlledUnitary_mul]
  congr 1; apply Subtype.ext; rw [pauliXZ_mul]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, pow_zero, one_smul,
    add_zero, zero_add]

/-! ### Controlled CNOT circuits over `cliffordTGateSet` (`T`-depth `≤ 36`, `T`-count `≤ 14 n`) -/

/-- Ancilla-free Clifford+T implementation of `c(U_A)` for any `A : GL (Fin n) (ZMod 2)` with
`T`-depth `≤ 36` and `T`-count `≤ 14 * n`, obtained by instantiating
`controlled_cnot_constant_depth_generic` with Amy et al.'s `T`-depth-3 Toffoli/Fredkin circuits. -/
theorem controlled_cnot_cliffordT {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordTGateSet W ∧
      Circuit.matrix W = controlledUnitary (cnotUnitary A) ∧
      tDepth W ≤ 36 ∧
      tCount W ≤ 14 * n := by
  obtain ⟨rcf⟩ := generalized_jordan_normal_form A.val
  let cTofT : Circuit 3 := circuitToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  let cSwapT : Circuit 3 :=
    [placedCNOT (1 : Fin 3) 2 (by decide)] ++
      circuitToffoli (0 : Fin 3) 2 1 (by decide) (by decide) (by decide) ++
      [placedCNOT (1 : Fin 3) 2 (by decide)]
  have hcTof_over : Circuit.IsOver cliffordTGateSet cTofT := circuitToffoli_isOver _ _ _ _ _ _
  have hcCN_over : Circuit.IsOver cliffordTGateSet [placedCNOT (1 : Fin 3) 2 (by decide)] :=
    isOver_cons (placedCNOT_mem_cliffordT _ _ _) (isOver_nil _)
  have hcSwap_over : Circuit.IsOver cliffordTGateSet cSwapT :=
    isOver_append (isOver_append hcCN_over (circuitToffoli_isOver _ _ _ _ _ _)) hcCN_over
  have htof_ctrl : Gate.toffoli = controlledUnitary Gate.cnot := by
    apply Subtype.ext; ext y x
    have htof0 : (Gate.toffoli : Matrix _ _ ℂ) y x =
        if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := Gate.ofPerm_apply _ y x
    rw [htof0, controlledUnitary_apply, Gate.cnot_apply]
    by_cases h0 : y 0 = x 0
    · rw [ite_eq_left h0]
      cases hx0 : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
        have hupd : Function.update x 2 (x 2) = x := Function.update_eq_self _ _
        rw [hupd]
        have hiff : y = x ↔ y ∘ Fin.succ = x ∘ Fin.succ :=
          ⟨fun h ↦ by rw [h], fun hs ↦ funext (Fin.cases h0 (fun j ↦ congrFun hs j))⟩
        rw [if_congr hiff rfl rfl]
      · simp only [↓reduceIte, Bool.true_and]
        have hiff : y = Function.update x 2 (x 2 ^^ x 1) ↔
            y ∘ Fin.succ =
              Function.update (x ∘ Fin.succ) 1 ((x ∘ Fin.succ) 1 ^^ (x ∘ Fin.succ) 0) := by
          constructor
          · intro h; subst h; funext i; fin_cases i <;>
              simp [Function.comp_apply, Function.update_self, Function.update_of_ne]
          · intro h; funext i; fin_cases i
            · simpa [Function.update_of_ne] using h0
            · simpa [Function.comp_apply, Function.update_of_ne] using congrFun h 0
            · simpa [Function.comp_apply, Function.update_self] using congrFun h 1
        rw [if_congr hiff rfl rfl]
    · rw [ite_eq_right h0]
      have hne : y ≠ Function.update x 2 (x 2 ^^ (x 0 && x 1)) := fun h ↦
        h0 (by simpa [Function.update_of_ne] using congrFun h 0)
      rw [ite_eq_right hne]
  have hcTof_mat : Circuit.matrix cTofT = controlledUnitary Gate.cnot := by
    rw [circuitToffoli_matrix, ← htof_ctrl]
    have hw : wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) =
        Function.Embedding.refl (Fin 3) := by ext i; fin_cases i <;> rfl
    apply Subtype.ext; ext y x
    change ((place (wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) Gate.toffoli :
      unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x = _
    rw [place_apply]
    have htriv : ∀ j : Fin 3,
        (¬∃ i : Fin 3, wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) i = j) →
          y j = x j := fun j hj ↦ absurd ⟨j, by fin_cases j <;> rfl⟩ hj
    rw [ite_eq_left htriv, hw]; rfl
  have hcSwap_mat : Circuit.matrix cSwapT = controlledUnitary swapGate := by
    have h1 : Circuit.matrix cSwapT =
        Circuit.matrix (circuitCSwap (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) := by
      simp only [cSwapT, circuitCSwap_eq_list, Circuit.matrix_append, Circuit.matrix_cons,
        Circuit.matrix_nil, one_mul, circuitToffoli_matrix, placedToffoli_matrix, mul_assoc]
    rw [h1, circuitCSwap_matrix]
    have hw : wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) =
        Function.Embedding.refl (Fin 3) := by ext i; fin_cases i <;> rfl
    apply Subtype.ext; ext y x
    rw [place_apply]
    have htriv : ∀ j : Fin 3,
        (¬∃ i : Fin 3, wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) i = j) →
          y j = x j := fun j hj ↦ absurd ⟨j, by fin_cases j <;> rfl⟩ hj
    rw [ite_eq_left htriv, hw]; rfl
  have hdisjG : Disjoint cnotGateSet tOnlySet :=
    Disjoint.mono_left cnotGateSet_subset_clifford disjoint_clifford_tOnly
  obtain ⟨W, hW_over, hW_mat, hW_dep, hW_cnt⟩ := controlled_cnot_constant_depth_generic
    (cnotGateSet_subset_clifford.trans cliffordGateSet_subset_cliffordT) hdisjG
    cSwapT cTofT hcSwap_over hcSwap_mat hcTof_over hcTof_mat A rcf
  have hCN_dep0 : gateDepth tOnlySet [placedCNOT (1 : Fin 3) 2 (by decide)] = 0 :=
    gateDepth_eq_zero_of_disjoint
      (isOver_cons (placedCNOT_mem_clifford _ _ _) (isOver_nil _)) disjoint_clifford_tOnly
  have hCN_cnt0 : gateCount tOnlySet [placedCNOT (1 : Fin 3) 2 (by decide)] = 0 :=
    gateCount_eq_zero_of_disjoint
      (isOver_cons (placedCNOT_mem_clifford _ _ _) (isOver_nil _)) disjoint_clifford_tOnly
  have hd_tof : gateDepth tOnlySet cTofT ≤ 3 := circuitToffoli_tDepth_le _ _ _ _ _ _
  have hc_tof : gateCount tOnlySet cTofT = 7 := circuitToffoli_tCount _ _ _ _ _ _
  have hd_swap : gateDepth tOnlySet cSwapT ≤ 3 := by
    have a1 := gateDepth_append_le tOnlySet
      ([placedCNOT (1 : Fin 3) 2 (by decide)] ++
        circuitToffoli (0 : Fin 3) 2 1 (by decide) (by decide) (by decide))
      [placedCNOT (1 : Fin 3) 2 (by decide)]
    have a2 := gateDepth_append_le tOnlySet
      [placedCNOT (1 : Fin 3) 2 (by decide)]
      (circuitToffoli (0 : Fin 3) 2 1 (by decide) (by decide) (by decide))
    have hd2 : gateDepth tOnlySet
        (circuitToffoli (0 : Fin 3) 2 1 (by decide) (by decide) (by decide)) ≤ 3 :=
      circuitToffoli_tDepth_le _ _ _ _ _ _
    dsimp only [cSwapT]; omega
  have hc_swap : gateCount tOnlySet cSwapT = 7 := by
    simp only [cSwapT, gateCount_append, hCN_cnt0]
    have hc2 : gateCount tOnlySet
        (circuitToffoli (0 : Fin 3) 2 1 (by decide) (by decide) (by decide)) = 7 :=
      circuitToffoli_tCount _ _ _ _ _ _
    omega
  refine ⟨W, hW_over, hW_mat, ?_, ?_⟩
  · change gateDepth tOnlySet W ≤ 36; omega
  · change gateCount tOnlySet W ≤ 14 * n
    rw [hc_swap, hc_tof] at hW_cnt
    have hsub : n - (Finset.univ.filter fun i : Fin rcf.numBlocks ↦
        (rcf.irred i ^ rcf.exp i).natDegree = 1).card ≤ n := Nat.sub_le n _
    have hmax : max 7 7 = 7 := rfl
    rw [hmax] at hW_cnt
    omega

/-! ### Theorem 5 (`thm:ctrlclifford`): Controlled Clifford circuits in constant `T`-depth -/

private lemma hadamard_all_mul_self (n : ℕ) :
    Circuit.matrix ((Finset.univ : Finset (Fin n)).toList.map placedH) *
      Circuit.matrix ((Finset.univ : Finset (Fin n)).toList.map placedH) = 1 := by
  have hH2 : Gate.hadamard * Gate.hadamard = 1 := by
    apply Subtype.ext; ext y w
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ, ∑ u : Fin 1 → Bool, f u =
        f (fun _ ↦ false) + f (fun _ ↦ true) := by
      intro f
      let e : Bool ≃ (Fin 1 → Bool) :=
        { toFun := fun b _ ↦ b, invFun := fun g ↦ g 0,
          left_inv := fun _ ↦ rfl, right_inv := fun g ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
      rw [← Fintype.sum_equiv e (fun b ↦ f (e b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
      rfl
    rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply, hsum1]
    simp only [Gate.hadamard_apply]
    have hyw : y = w ↔ y 0 = w 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hyw rfl rfl]
    cases y 0 <;> cases w 0 <;> simp <;> ring_nf <;> rw [hsq] <;> ring
  have haux : ∀ l : List (Fin n), l.Nodup →
      Circuit.matrix (l.map placedH) * Circuit.matrix (l.map placedH) = 1 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hnd
      obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
      have hcomm : ∀ l' : List (Fin n), a ∉ l' →
          Circuit.matrix (l'.map placedH) * (placedH a).matrix =
          (placedH a).matrix * Circuit.matrix (l'.map placedH) := by
        intro l'; induction l' with
        | nil => intro _; simp
        | cons b l' ihl' =>
          intro hnot
          have hab : a ≠ b := fun h ↦ hnot (h ▸ List.mem_cons_self)
          have h1 : (placedH b).matrix * (placedH a).matrix =
              (placedH a).matrix * (placedH b).matrix :=
            PlacedGate.commute_of_disjoint (fun i j ↦ by
              change wire1 b i ≠ wire1 a j
              rw [Fin.eq_zero i, Fin.eq_zero j, wire1_apply, wire1_apply]; exact hab.symm)
          simp only [List.map_cons, Circuit.matrix_cons, mul_assoc]
          rw [h1, ← mul_assoc, ihl' (fun h ↦ hnot (List.mem_cons_of_mem _ h)), mul_assoc]
      have ha2 : (placedH a).matrix * (placedH a).matrix = 1 := by
        change place (wire1 a) Gate.hadamard * place (wire1 a) Gate.hadamard = 1
        rw [← map_mul, hH2, map_one]
      rw [List.map_cons, Circuit.matrix_cons]
      calc (Circuit.matrix (l.map placedH) * (placedH a).matrix) *
            (Circuit.matrix (l.map placedH) * (placedH a).matrix)
          = Circuit.matrix (l.map placedH) *
              ((placedH a).matrix * Circuit.matrix (l.map placedH)) * (placedH a).matrix := by
            simp only [mul_assoc]
        _ = (Circuit.matrix (l.map placedH) * Circuit.matrix (l.map placedH)) *
              ((placedH a).matrix * (placedH a).matrix) := by
            rw [← hcomm l hanl]; simp only [mul_assoc]
        _ = 1 := by rw [ih hlnd, ha2, mul_one]
  exact haux _ (Finset.nodup_toList _)

/-- Tight version of **Theorem 5 (`thm:ctrlclifford`)**: for any `n ≥ 1` and any `n`-qubit Clifford
circuit `C`, `c(C)` can be implemented without ancillas over `cliffordTGateSet` with `T`-depth at
most `67` and `T`-count at most `37 * n`. -/
theorem controlled_clifford_constant_depth_tight {n : ℕ} (hn : 1 ≤ n) {C : Circuit n}
    (hC : Circuit.IsOver cliffordGateSet C) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordTGateSet W ∧
      Circuit.matrix W = controlledUnitary C.matrix ∧
      tDepth W ≤ 67 ∧
      tCount W ≤ 37 * n := by
  obtain ⟨r, a, b, J, d₁, d₂, A', L₁, L₂, p₁, p₂, hne₁, hne₂, hpw₁, hpw₂, hlen₁, hlen₂, hcan⟩ :=
    clifford_canonical_form hC
  -- Build controlled implementations of each canonical factor.
  obtain ⟨W_P, hWP_over, hWP_mat⟩ := controlled_pauliXZ a b
  obtain ⟨W_HJ, hWHJ_over, hWHJ_mat, hWHJ_dep, hWHJ_cnt⟩ := controlled_hadamard_subset J
  obtain ⟨W_S1, hWS1_over, hWS1_mat, hWS1_dep, hWS1_cnt⟩ := controlled_phaseS_subset d₁
  obtain ⟨W_S2, hWS2_over, hWS2_mat, hWS2_dep, hWS2_cnt⟩ := controlled_phaseS_subset d₂
  obtain ⟨W_CZ1, hWCZ1_over, hWCZ1_mat, hWCZ1_dep, hWCZ1_cnt⟩ :=
    controlled_cz_pairs_depth p₁ hne₁ hpw₁
  obtain ⟨W_CZ2, hWCZ2_over, hWCZ2_mat, hWCZ2_dep, hWCZ2_cnt⟩ :=
    controlled_cz_pairs_depth p₂ hne₂ hpw₂
  obtain ⟨W_A, hWA_over, hWA_mat, hWA_dep, hWA_cnt⟩ := controlled_cnot_cliffordT A'
  obtain ⟨CL1, hCL1_over, hCL1_mat⟩ := exists_cnotCircuit_of_invertible L₁
  obtain ⟨CL1inv, hCL1inv_over, hCL1inv_mat⟩ := exists_cnotCircuit_of_invertible L₁⁻¹
  obtain ⟨CL2, hCL2_over, hCL2_mat⟩ := exists_cnotCircuit_of_invertible L₂
  obtain ⟨CL2inv, hCL2inv_over, hCL2inv_mat⟩ := exists_cnotCircuit_of_invertible L₂⁻¹
  let CHall : Circuit n := (Finset.univ : Finset (Fin n)).toList.map placedH
  have hCHall_over : Circuit.IsOver cliffordGateSet CHall := fun g hg ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg; exact placedH_mem_clifford q
  let W_ph : Circuit (n + 1) := circuitGlobalPhase8 r
  -- Assemble in circuit order (applied first-to-last, so matrices multiply right-to-left).
  let W_C2 : Circuit (n + 1) :=
    CHall.mapWires (targetEmb n) ++ CL2.mapWires (targetEmb n) ++ W_CZ2 ++
      CL2inv.mapWires (targetEmb n) ++ W_S2 ++ CHall.mapWires (targetEmb n)
  let W_C1 : Circuit (n + 1) :=
    W_A ++ CL1.mapWires (targetEmb n) ++ W_CZ1 ++ CL1inv.mapWires (targetEmb n) ++ W_S1 ++ W_HJ
  let W : Circuit (n + 1) := W_C2 ++ W_C1 ++ W_P ++ W_ph
  have hcl_to_ct : ∀ {D : Circuit n}, Circuit.IsOver cliffordGateSet D →
      Circuit.IsOver cliffordTGateSet (D.mapWires (targetEmb n)) := fun hD ↦
    isOver_mapWires _ (isOver_mono cliffordGateSet_subset_cliffordT hD)
  have hcl_dep0 : ∀ {D : Circuit n}, Circuit.IsOver cliffordGateSet D →
      tDepth (D.mapWires (targetEmb n)) = 0 := fun hD ↦ by
    rw [tDepth_mapWires]; exact tDepth_eq_zero_of_disjoint hD disjoint_clifford_tOnly
  have hcl_cnt0 : ∀ {D : Circuit n}, Circuit.IsOver cliffordGateSet D →
      tCount (D.mapWires (targetEmb n)) = 0 := fun hD ↦ by
    rw [tCount_mapWires]; exact tCount_eq_zero_of_disjoint hD disjoint_clifford_tOnly
  have hCL1_c : Circuit.IsOver cliffordGateSet CL1 :=
    isOver_mono cnotGateSet_subset_clifford hCL1_over
  have hCL1inv_c : Circuit.IsOver cliffordGateSet CL1inv :=
    isOver_mono cnotGateSet_subset_clifford hCL1inv_over
  have hCL2_c : Circuit.IsOver cliffordGateSet CL2 :=
    isOver_mono cnotGateSet_subset_clifford hCL2_over
  have hCL2inv_c : Circuit.IsOver cliffordGateSet CL2inv :=
    isOver_mono cnotGateSet_subset_clifford hCL2inv_over
  have hWC2_over : Circuit.IsOver cliffordTGateSet W_C2 :=
    isOver_append (isOver_append (isOver_append (isOver_append (isOver_append
      (hcl_to_ct hCHall_over) (hcl_to_ct hCL2_c)) hWCZ2_over)
      (hcl_to_ct hCL2inv_c)) hWS2_over) (hcl_to_ct hCHall_over)
  have hWC1_over : Circuit.IsOver cliffordTGateSet W_C1 :=
    isOver_append (isOver_append (isOver_append (isOver_append (isOver_append
      hWA_over (hcl_to_ct hCL1_c)) hWCZ1_over)
      (hcl_to_ct hCL1inv_c)) hWS1_over) hWHJ_over
  have hW_over : Circuit.IsOver cliffordTGateSet W :=
    isOver_append (isOver_append (isOver_append hWC2_over hWC1_over)
      (isOver_mono cliffordGateSet_subset_cliffordT hWP_over)) (circuitGlobalPhase8_isOver r)
  -- Verify `W.matrix = controlledUnitary C.matrix`.
  have hH_inv : CHall.matrix⁻¹ = CHall.matrix :=
    eq_inv_of_mul_eq_one_left (hadamard_all_mul_self n) |>.symm
  have hconj_L : ∀ (L : GL (Fin n) (ZMod 2)) (U : unitaryGroup (Fin n → Bool) ℂ),
      place (targetEmb n) (cnotUnitary L⁻¹) * controlledUnitary U *
        place (targetEmb n) (cnotUnitary L) =
      controlledUnitary (cnotUnitary L⁻¹ * U * cnotUnitary L) := fun L U ↦ by
    have h := controlledUnitary_conj (cnotUnitary L⁻¹) U
    simpa [placeTarget_eq_place, cnotUnitary_inv] using h.symm
  have hconj_H : ∀ (U : unitaryGroup (Fin n → Bool) ℂ),
      place (targetEmb n) CHall.matrix * controlledUnitary U * place (targetEmb n) CHall.matrix =
      controlledUnitary (CHall.matrix * U * CHall.matrix) := fun U ↦ by
    have h := controlledUnitary_conj CHall.matrix U
    simpa [placeTarget_eq_place, hH_inv] using h.symm
  have hWC2_mat : W_C2.matrix = controlledUnitary
      (CHall.matrix * Circuit.matrix (d₂.toList.map placedS) *
        (cnotUnitary L₂⁻¹ *
          (p₂.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne₂ p hp)) czGate).prod *
          cnotUnitary L₂) * CHall.matrix) := by
    simp only [W_C2, Circuit.matrix_append, circuit_matrix_mapWires_eq_place,
      hCL2_mat, hCL2inv_mat, hWCZ2_mat, hWS2_mat]
    let Z₂ := (p₂.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne₂ p hp)) czGate).prod
    let S₂ := Circuit.matrix (d₂.toList.map placedS)
    calc place (targetEmb n) CHall.matrix *
          (controlledUnitary S₂ *
            (place (targetEmb n) (cnotUnitary L₂⁻¹) *
              (controlledUnitary Z₂ *
                (place (targetEmb n) (cnotUnitary L₂) * place (targetEmb n) CHall.matrix))))
        = place (targetEmb n) CHall.matrix *
            (controlledUnitary S₂ *
              (place (targetEmb n) (cnotUnitary L₂⁻¹) * controlledUnitary Z₂ *
                place (targetEmb n) (cnotUnitary L₂))) *
            place (targetEmb n) CHall.matrix := by simp only [mul_assoc]
      _ = place (targetEmb n) CHall.matrix *
            controlledUnitary (S₂ * (cnotUnitary L₂⁻¹ * Z₂ * cnotUnitary L₂)) *
            place (targetEmb n) CHall.matrix := by
          rw [hconj_L L₂ Z₂, ← controlledUnitary_mul]
      _ = controlledUnitary (CHall.matrix * S₂ * (cnotUnitary L₂⁻¹ * Z₂ * cnotUnitary L₂) *
            CHall.matrix) := by
          rw [hconj_H]; simp only [mul_assoc]
  have hWC1_mat : W_C1.matrix = controlledUnitary
      (Circuit.matrix (J.toList.map placedH) * Circuit.matrix (d₁.toList.map placedS) *
        (cnotUnitary L₁⁻¹ *
          (p₁.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne₁ p hp)) czGate).prod *
          cnotUnitary L₁) * cnotUnitary A') := by
    simp only [W_C1, Circuit.matrix_append, circuit_matrix_mapWires_eq_place,
      hCL1_mat, hCL1inv_mat, hWCZ1_mat, hWS1_mat, hWHJ_mat, hWA_mat]
    let Z₁ := (p₁.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne₁ p hp)) czGate).prod
    let S₁ := Circuit.matrix (d₁.toList.map placedS)
    let HJ := Circuit.matrix (J.toList.map placedH)
    calc controlledUnitary HJ *
          (controlledUnitary S₁ *
            (place (targetEmb n) (cnotUnitary L₁⁻¹) *
              (controlledUnitary Z₁ *
                (place (targetEmb n) (cnotUnitary L₁) * controlledUnitary (cnotUnitary A')))))
        = controlledUnitary HJ * controlledUnitary S₁ *
            (place (targetEmb n) (cnotUnitary L₁⁻¹) * controlledUnitary Z₁ *
              place (targetEmb n) (cnotUnitary L₁)) * controlledUnitary (cnotUnitary A') := by
          simp only [mul_assoc]
      _ = controlledUnitary (HJ * S₁ * (cnotUnitary L₁⁻¹ * Z₁ * cnotUnitary L₁) *
            cnotUnitary A') := by
          rw [hconj_L L₁ Z₁, ← controlledUnitary_mul, ← controlledUnitary_mul,
            ← controlledUnitary_mul]
  have hW_mat : W.matrix = controlledUnitary C.matrix := by
    rw [controlledUnitary_smul_omega_pow r hcan]
    simp only [W, W_ph, Circuit.matrix_append, hWP_mat, hWC1_mat, hWC2_mat]
    rw [← controlledUnitary_mul, ← controlledUnitary_mul]
    congr 2; simp only [CHall, mul_assoc]
  -- Bound `tDepth W ≤ 67` and `tCount W ≤ 37 * n`.
  have hWP_dep0 : tDepth W_P = 0 :=
    gateDepth_eq_zero_of_disjoint hWP_over disjoint_clifford_tOnly
  have hWP_cnt0 : tCount W_P = 0 :=
    gateCount_eq_zero_of_disjoint hWP_over disjoint_clifford_tOnly
  have hWC2_dep : tDepth W_C2 ≤ 14 := by
    have a1 := gateDepth_append_le tOnlySet
      (CHall.mapWires (targetEmb n) ++ CL2.mapWires (targetEmb n) ++ W_CZ2 ++
        CL2inv.mapWires (targetEmb n) ++ W_S2) (CHall.mapWires (targetEmb n))
    have a2 := gateDepth_append_le tOnlySet
      (CHall.mapWires (targetEmb n) ++ CL2.mapWires (targetEmb n) ++ W_CZ2 ++
        CL2inv.mapWires (targetEmb n)) W_S2
    have a3 := gateDepth_append_le tOnlySet
      (CHall.mapWires (targetEmb n) ++ CL2.mapWires (targetEmb n) ++ W_CZ2)
      (CL2inv.mapWires (targetEmb n))
    have a4 := gateDepth_append_le tOnlySet
      (CHall.mapWires (targetEmb n) ++ CL2.mapWires (targetEmb n)) W_CZ2
    have a5 := gateDepth_append_le tOnlySet
      (CHall.mapWires (targetEmb n)) (CL2.mapWires (targetEmb n))
    have d0 := hcl_dep0 hCHall_over
    have d1 := hcl_dep0 hCL2_c
    have d2 := hcl_dep0 hCL2inv_c
    change gateDepth tOnlySet W_C2 ≤ 14; dsimp only [W_C2]
    change gateDepth tOnlySet _ = 0 at d0 d1 d2
    change gateDepth tOnlySet _ ≤ 12 at hWCZ2_dep
    change gateDepth tOnlySet _ ≤ 2 at hWS2_dep
    omega
  have hWC1_dep : tDepth W_C1 ≤ 52 := by
    have a1 := gateDepth_append_le tOnlySet
      (W_A ++ CL1.mapWires (targetEmb n) ++ W_CZ1 ++ CL1inv.mapWires (targetEmb n) ++ W_S1) W_HJ
    have a2 := gateDepth_append_le tOnlySet
      (W_A ++ CL1.mapWires (targetEmb n) ++ W_CZ1 ++ CL1inv.mapWires (targetEmb n)) W_S1
    have a3 := gateDepth_append_le tOnlySet
      (W_A ++ CL1.mapWires (targetEmb n) ++ W_CZ1) (CL1inv.mapWires (targetEmb n))
    have a4 := gateDepth_append_le tOnlySet (W_A ++ CL1.mapWires (targetEmb n)) W_CZ1
    have a5 := gateDepth_append_le tOnlySet W_A (CL1.mapWires (targetEmb n))
    have d1 := hcl_dep0 hCL1_c
    have d2 := hcl_dep0 hCL1inv_c
    change gateDepth tOnlySet W_C1 ≤ 52; dsimp only [W_C1]
    change gateDepth tOnlySet _ = 0 at d1 d2
    change gateDepth tOnlySet _ ≤ 36 at hWA_dep
    change gateDepth tOnlySet _ ≤ 12 at hWCZ1_dep
    change gateDepth tOnlySet _ ≤ 2 at hWS1_dep
    change gateDepth tOnlySet _ ≤ 2 at hWHJ_dep
    omega
  have hW_dep : tDepth W ≤ 67 := by
    have a1 := gateDepth_append_le tOnlySet (W_C2 ++ W_C1 ++ W_P) W_ph
    have a2 := gateDepth_append_le tOnlySet (W_C2 ++ W_C1) W_P
    have a3 := gateDepth_append_le tOnlySet W_C2 W_C1
    have hph := circuitGlobalPhase8_tDepth_le (n := n) r
    change gateDepth tOnlySet W ≤ 67; dsimp only [W]
    change gateDepth tOnlySet _ ≤ 14 at hWC2_dep
    change gateDepth tOnlySet _ ≤ 52 at hWC1_dep
    change gateDepth tOnlySet _ = 0 at hWP_dep0
    change gateDepth tOnlySet W_ph ≤ 1 at hph
    omega
  have hW_cnt : tCount W ≤ 37 * n := by
    have hph : tCount W_ph ≤ 1 := circuitGlobalPhase8_tCount_le (n := n) r
    have hJ : J.card ≤ n := by simpa using Finset.card_le_univ J
    have hd1 : d₁.card ≤ n := by simpa using Finset.card_le_univ d₁
    have hd2 : d₂.card ≤ n := by simpa using Finset.card_le_univ d₂
    have hm1 : d₁.card % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have hm2 : d₂.card % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have hcnt_eq : tCount W = tCount W_CZ2 + tCount W_S2 + tCount W_A + tCount W_CZ1 +
        tCount W_S1 + tCount W_HJ + tCount W_ph := by
      simp only [W, W_C2, W_C1, tCount_append, hcl_cnt0 hCHall_over, hcl_cnt0 hCL2_c,
        hcl_cnt0 hCL2inv_c, hcl_cnt0 hCL1_c, hcl_cnt0 hCL1inv_c, hWP_cnt0]
      omega
    omega
  exact ⟨W, hW_over, hW_mat, hW_dep, hW_cnt⟩

/-- **Theorem 5 (`thm:ctrlclifford`)**: Given any Clifford circuit `C` on `n ≥ 3` qubits, `c(C)`
can be implemented over `cliffordTGateSet` without ancillas with constant `T`-depth (`≤ 280`) and
`O(n)` `T`-count (`≤ 182 * n`). -/
theorem controlled_clifford_constant_depth {n : ℕ} (hn : 3 ≤ n) {C : Circuit n}
    (hC : Circuit.IsOver cliffordGateSet C) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordTGateSet W ∧
      Circuit.matrix W = controlledUnitary C.matrix ∧
      tDepth W ≤ 280 ∧
      tCount W ≤ 182 * n := by
  obtain ⟨W, h1, h2, h3, h4⟩ := controlled_clifford_constant_depth_tight (by omega) hC
  exact ⟨W, h1, h2, by omega, by omega⟩

end Papers.arxiv_2512_24982
