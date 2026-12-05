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

public import Papers.arxiv_2512_24982.ToggleDetection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clifford+T Compilation of Toffoli, Controlled-Hadamard, Controlled-S (Lemma 5), and Controlled-CZ

This module provides the exact ancilla-free Clifford+T building blocks needed for Section 4 of
Isaac H. Kim and Tuomas Laakkonen, *"Any Clifford+T circuit can be controlled with constant
T-depth overhead"* (`arXiv:2512.24982`):

- **Amy et al. (2013) `CCZ` and `Toffoli`**: exact 0-ancilla Clifford+T circuits `circuitCCZ` and
  `circuitToffoli` with `tCount = 7` and `tDepth ≤ 3`.
- **Controlled Hadamard layer**: exact 0-ancilla Clifford+T implementation of `c(H^{\otimes S})`
  with `tCount = 2 * S.card` and `tDepth ≤ 2` using `(S H T H) Z (H T† H S†) = H`.
- **Lemma 5 (`controlled_phaseS_layer_depth`, `thm:ctrlsdepth`)**: exact 0-ancilla Clifford+T
  implementation of `c(S^{\otimes S})` (and `c(S^{\otimes k})`) with `tDepth ≤ 2` (`≤ 54`) and
  `tCount ≤ 2 * k + 1` (`≤ 42 * k`), plus the borrowed-ancilla corollary.
- **Controlled disjoint `CZ` layer (`controlled_cz_pairs_depth`)**: via Lemma 3 toggle detection
  with `circuitCCZ`, `c(∏_j CZ_{a_j, b_j})` has `tDepth ≤ 12` and `tCount ≤ 14 * pairs.length`
  without ancillas.
- **Controlled CNOT in Clifford+T**: compiling Theorem 3's layers directly using `circuitToffoli`
  and `circuitCSwapT` gives `tDepth ≤ 36` and `tCount ≤ 14 * n`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Phase gate algebra and `T` / `T†` basis actions -/

theorem exp_pi_div_four_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have h : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = Real.pi / 2 * Complex.I := by ring
  rw [h, Complex.exp_mul_I]
  simp

private lemma exp_pi_div_four_assoc :
    Complex.exp (Complex.I * (Real.pi / 4)) = Complex.exp (Complex.I * Real.pi / 4) := by
  congr 1; ring

private lemma exp_neg_pi_div_four_assoc :
    Complex.exp (-(Complex.I * (Real.pi / 4))) = Complex.exp (-(Complex.I * Real.pi / 4)) := by
  congr 1; ring

private lemma exp_pi_div_four_pow_four :
    Complex.exp (Complex.I * Real.pi / 4) ^ 4 = -1 := by
  have h : Complex.exp (Complex.I * Real.pi / 4) ^ 4 =
      (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) ^ 2 := by
    ring
  rw [h, exp_pi_div_four_sq, Complex.I_sq]

private lemma exp_pi_div_four_pow_eight :
    Complex.exp (Complex.I * Real.pi / 4) ^ 8 = 1 := by
  have h : Complex.exp (Complex.I * Real.pi / 4) ^ 8 =
      (Complex.exp (Complex.I * Real.pi / 4) ^ 4) ^ 2 := by ring
  rw [h, exp_pi_div_four_pow_four]; norm_num

private lemma phaseTdg_apply_val (y x : Fin 1 → Bool) :
    (phaseTdg : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then if x 0 then Complex.exp (-(Complex.I * Real.pi / 4)) else 1 else 0 := by
  rw [phaseTdg_apply, exp_neg_pi_div_four_assoc]
  have hyx : y 0 = x 0 ↔ y = x :=
    ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h], fun h ↦ congrFun h 0⟩
  exact if_congr hyx rfl rfl

private lemma place_wire1_diag_apply {n : ℕ} (q : Fin n) (G : Gate 1) (c : Bool → ℂ)
    (hG : ∀ y x : Fin 1 → Bool, (G : Matrix _ _ ℂ) y x = if y 0 = x 0 then c (x 0) else 0)
    (y x : Fin n → Bool) :
    (place (wire1 q) G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then c (x q) else 0 := by
  rw [place_apply, hG]
  by_cases hyx : y = x
  · subst hyx
    have htriv : ∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = y j := fun _ _ ↦ rfl
    rw [ite_eq_left htriv, ite_eq_left rfl, ite_eq_left rfl]; rfl
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j
    · rw [ite_eq_left hoff]
      have hq : (y ∘ wire1 q) 0 ≠ (x ∘ wire1 q) 0 := fun hq ↦ hyx (funext fun j ↦ by
        by_cases hjq : j = q
        · subst hjq; simpa [wire1_apply] using hq
        · exact hoff j (by rintro ⟨i, hi⟩; exact hjq (by simpa [wire1_apply] using hi.symm)))
      rw [ite_eq_right hq]
    · rw [ite_eq_right hoff]

theorem placedT_matrix_apply {n : ℕ} (q : Fin n) (y x : Fin n → Bool) :
    ((placedT q).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x q then Complex.exp (Complex.I * Real.pi / 4) else 1) else 0 := by
  rw [placedT_matrix]
  exact place_wire1_diag_apply q _ (fun b ↦ if b then Complex.exp (Complex.I * Real.pi / 4) else 1)
    (fun y x ↦ by rw [Gate.phaseT_apply, exp_pi_div_four_assoc]) y x

theorem circuitTdg_matrix_apply {n : ℕ} (q : Fin n) (y x : Fin n → Bool) :
    ((circuitTdg q).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x q then Complex.exp (-(Complex.I * Real.pi / 4)) else 1) else 0 := by
  rw [circuitTdg_matrix]
  exact place_wire1_diag_apply q _
    (fun b ↦ if b then Complex.exp (-(Complex.I * Real.pi / 4)) else 1)
    (fun y x ↦ by rw [phaseTdg_apply, exp_neg_pi_div_four_assoc]) y x

theorem placedS_matrix_apply {n : ℕ} (q : Fin n) (y x : Fin n → Bool) :
    ((placedS q).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x q then Complex.I else 1) else 0 := by
  rw [placedS_matrix]
  exact place_wire1_diag_apply q _ (fun b ↦ if b then Complex.I else 1) phaseS_apply y x

theorem disjoint_clifford_tOnly : Disjoint cliffordGateSet tOnlySet := by
  rw [Set.disjoint_right]
  intro g hg
  rw [mem_tOnlySet_iff] at hg
  subst hg
  rw [mem_cliffordGateSet_iff]
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and, not_or]
  refine ⟨?_, ?_, fun ⟨h, _⟩ ↦ by cases h⟩
  · intro h
    have h01 := congrFun (congrFun (congrArg Subtype.val h) (fun _ ↦ false)) (fun _ ↦ true)
    have h01' : (0 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
      simpa [Gate.phaseT_apply, Gate.hadamard_apply] using h01
    exact (inv_ne_zero (by norm_num : (Real.sqrt 2 : ℂ) ≠ 0)) h01'.symm
  · intro h
    have h11 := congrFun (congrFun (congrArg Subtype.val h) (fun _ ↦ true)) (fun _ ↦ true)
    simp only [Gate.phaseT_apply, phaseS_apply, exp_pi_div_four_assoc, ↓reduceIte] at h11
    have hsq := congrArg (· ^ 2) h11
    rw [sq, exp_pi_div_four_sq, Complex.I_sq] at hsq
    have hre := congrArg Complex.re hsq; norm_num at hre

theorem circuitTdg_tCount {n : ℕ} (q : Fin n) : tCount (circuitTdg q) = 1 := by
  classical
  have h1 : tCount (circuitSdg q) = 0 :=
    tCount_eq_zero_of_disjoint (circuitSdg_isOver q) disjoint_clifford_tOnly
  rw [circuitTdg_eq_cons, tCount_cons]
  simp only [placedT_mem_tOnly, ↓reduceIte, h1]

theorem circuitTdg_tDepth_le {n : ℕ} (q : Fin n) : tDepth (circuitTdg q) ≤ 1 := by
  have hsplit : circuitTdg q = [placedT q] ++ circuitSdg q := rfl
  rw [hsplit]
  have h1 := tDepth_append_le [placedT q] (circuitSdg q)
  have h2 := tDepth_singleton_le (placedT q)
  have h3 : tDepth (circuitSdg q) = 0 :=
    tDepth_eq_zero_of_disjoint (circuitSdg_isOver q) disjoint_clifford_tOnly
  omega

theorem diag_mul_diag {α : Type*} [Fintype α] [DecidableEq α]
    (M₁ M₂ : Matrix α α ℂ) (d₁ d₂ : α → ℂ)
    (h₁ : ∀ y x, M₁ y x = if y = x then d₁ x else 0)
    (h₂ : ∀ y x, M₂ y x = if y = x then d₂ x else 0) (y x : α) :
    (M₁ * M₂) y x = if y = x then d₁ x * d₂ x else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [h₁, h₂]; by_cases hyx : y = x <;> simp [hyx]
  · intro z _ hz; rw [h₂, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma perm_mul_diag {α : Type*} [Fintype α] [DecidableEq α]
    (M₁ M₂ : Matrix α α ℂ) (f : α → α) (d : α → ℂ)
    (h₁ : ∀ y x, M₁ y x = if y = f x then 1 else 0)
    (h₂ : ∀ y x, M₂ y x = if y = x then d x else 0) (y x : α) :
    (M₁ * M₂) y x = if y = f x then d x else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [h₁, h₂]; by_cases hyf : y = f x <;> simp [hyf]
  · intro z _ hz; rw [h₂, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem diag_mul_perm {α : Type*} [Fintype α] [DecidableEq α]
    (M₁ M₂ : Matrix α α ℂ) (d : α → ℂ) (f : α → α)
    (h₁ : ∀ y x, M₁ y x = if y = x then d x else 0)
    (h₂ : ∀ y x, M₂ y x = if y = f x then 1 else 0) (y x : α) :
    (M₁ * M₂) y x = if y = f x then d (f x) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · rw [h₁, h₂]; by_cases hyf : y = f x <;> simp [hyf]
  · intro z _ hz; rw [h₂, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem perm_mul_perm {α : Type*} [Fintype α] [DecidableEq α]
    (M₁ M₂ : Matrix α α ℂ) (f₁ f₂ : α → α)
    (h₁ : ∀ y x, M₁ y x = if y = f₁ x then 1 else 0)
    (h₂ : ∀ y x, M₂ y x = if y = f₂ x then 1 else 0) (y x : α) :
    (M₁ * M₂) y x = if y = f₁ (f₂ x) then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f₂ x)]
  · rw [h₁, h₂]; simp
  · intro z _ hz; rw [h₂, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Amy et al. (2013) ancilla-free Clifford+T circuits for `CCZ` and `Toffoli` -/

/-- Ancilla-free Clifford+T circuit implementing `CCZ` on `(c₁, c₂, c₃)` with `T`-count `7` and
`T`-depth `3` (Amy et al. 2013). -/
noncomputable def circuitCCZ {n : ℕ} (c₁ c₂ c₃ : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) : Circuit n :=
  [placedT c₁, placedT c₂, placedT c₃] ++
  [placedCNOT c₁ c₂ h₁₂, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₂ c₃ h₂₃] ++
  (circuitTdg c₁ ++ circuitTdg c₂ ++ [placedT c₃]) ++
  [placedCNOT c₂ c₃ h₂₃, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₁ c₂ h₁₂,
    placedCNOT c₂ c₃ h₂₃] ++
  circuitTdg c₃ ++
  [placedCNOT c₂ c₃ h₂₃]

theorem circuitCCZ_isOver {n : ℕ} (c₁ c₂ c₃ : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) :
    Circuit.IsOver cliffordTGateSet (circuitCCZ c₁ c₂ c₃ h₁₂ h₁₃ h₂₃) := by
  have hT : ∀ q : Fin n, Circuit.IsOver cliffordTGateSet [placedT q] := fun q ↦
    isOver_cons (placedT_mem_cliffordT q) (isOver_nil _)
  have hCN : ∀ (a b : Fin n) (h : a ≠ b), Circuit.IsOver cliffordTGateSet [placedCNOT a b h] :=
    fun a b h ↦ isOver_cons (placedCNOT_mem_cliffordT a b h) (isOver_nil _)
  unfold circuitCCZ
  refine isOver_append (isOver_append (isOver_append (isOver_append (isOver_append ?_ ?_) ?_) ?_)
    (circuitTdg_isOver c₃)) (hCN c₂ c₃ h₂₃)
  · exact isOver_cons (placedT_mem_cliffordT _)
      (isOver_cons (placedT_mem_cliffordT _) (hT c₃))
  · exact isOver_cons (placedCNOT_mem_cliffordT _ _ _)
      (isOver_cons (placedCNOT_mem_cliffordT _ _ _) (hCN c₂ c₃ h₂₃))
  · exact isOver_append (isOver_append (circuitTdg_isOver c₁) (circuitTdg_isOver c₂)) (hT c₃)
  · exact isOver_cons (placedCNOT_mem_cliffordT _ _ _)
      (isOver_cons (placedCNOT_mem_cliffordT _ _ _)
        (isOver_cons (placedCNOT_mem_cliffordT _ _ _) (hCN c₂ c₃ h₂₃)))

theorem circuitCCZ_tCount {n : ℕ} (c₁ c₂ c₃ : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) :
    tCount (circuitCCZ c₁ c₂ c₃ h₁₂ h₁₃ h₂₃) = 7 := by
  classical
  simp only [circuitCCZ, tCount_append, tCount_cons, tCount_nil, placedT_mem_tOnly,
    placedCNOT_not_mem_tOnly, ↓reduceIte, circuitTdg_tCount]

theorem circuitCCZ_tDepth_le {n : ℕ} (c₁ c₂ c₃ : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) :
    tDepth (circuitCCZ c₁ c₂ c₃ h₁₂ h₁₃ h₂₃) ≤ 3 := by
  have hL1 : tDepth [placedT c₁, placedT c₂, placedT c₃] ≤ 1 := by
    refine gateDepth_of_disjoint_wires tOnlySet _ ?_
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true]
    refine ⟨fun g hg i₁ i₂ ↦ ?_, fun g hg i₁ i₂ ↦ ?_, fun _ h ↦ h.elim⟩
    · rcases hg with rfl | rfl <;> rw [placedT_wires_eq, placedT_wires_eq]
      · exact h₁₂
      · exact h₁₃
    · subst hg; rw [placedT_wires_eq, placedT_wires_eq]; exact h₂₃
  have hCN1 : tDepth
      [placedCNOT c₁ c₂ h₁₂, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₂ c₃ h₂₃] = 0 :=
    tDepth_eq_zero_of_disjoint (B := cliffordGateSet)
      (isOver_cons (placedCNOT_mem_clifford _ _ _)
        (isOver_cons (placedCNOT_mem_clifford _ _ _)
          (isOver_cons (placedCNOT_mem_clifford _ _ _) (isOver_nil _))))
      disjoint_clifford_tOnly
  have hL2 : tDepth (circuitTdg c₁ ++ circuitTdg c₂ ++ [placedT c₃]) ≤ 1 := by
    have h12 : tDepth (circuitTdg c₁ ++ circuitTdg c₂) ≤ 1 := by
      have hdisj := tDepth_append_disjoint
        (C₁ := circuitTdg c₁) (C₂ := circuitTdg c₂) (fun g₁ hg₁ g₂ hg₂ i₁ i₂ ↦ by
          rw [circuitTdg_wires_eq c₁ hg₁ i₁, circuitTdg_wires_eq c₂ hg₂ i₂]; exact h₁₂)
      have d1 := circuitTdg_tDepth_le c₁
      have d2 := circuitTdg_tDepth_le c₂
      omega
    have h123 := tDepth_append_disjoint
      (C₁ := circuitTdg c₁ ++ circuitTdg c₂) (C₂ := [placedT c₃]) (fun g₁ hg₁ g₂ hg₂ i₁ i₂ ↦ by
        simp only [List.mem_singleton] at hg₂; subst hg₂
        rw [placedT_wires_eq]
        rcases List.mem_append.mp hg₁ with h | h
        · rw [circuitTdg_wires_eq c₁ h i₁]; exact h₁₃
        · rw [circuitTdg_wires_eq c₂ h i₁]; exact h₂₃)
    have d3 := tDepth_singleton_le (placedT c₃)
    omega
  have hCN2 : tDepth
      [placedCNOT c₂ c₃ h₂₃, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₁ c₂ h₁₂,
        placedCNOT c₂ c₃ h₂₃] = 0 :=
    tDepth_eq_zero_of_disjoint (B := cliffordGateSet)
      (isOver_cons (placedCNOT_mem_clifford _ _ _)
        (isOver_cons (placedCNOT_mem_clifford _ _ _)
          (isOver_cons (placedCNOT_mem_clifford _ _ _)
            (isOver_cons (placedCNOT_mem_clifford _ _ _) (isOver_nil _)))))
      disjoint_clifford_tOnly
  have hL3 : tDepth (circuitTdg c₃) ≤ 1 := circuitTdg_tDepth_le c₃
  have hCN3 : tDepth [placedCNOT c₂ c₃ h₂₃] = 0 :=
    tDepth_eq_zero_of_disjoint (B := cliffordGateSet)
      (isOver_cons (placedCNOT_mem_clifford _ _ _) (isOver_nil _)) disjoint_clifford_tOnly
  unfold circuitCCZ
  have a1 := tDepth_append_le
    ([placedT c₁, placedT c₂, placedT c₃] ++
      [placedCNOT c₁ c₂ h₁₂, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₂ c₃ h₂₃] ++
      (circuitTdg c₁ ++ circuitTdg c₂ ++ [placedT c₃]) ++
      [placedCNOT c₂ c₃ h₂₃, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₁ c₂ h₁₂,
        placedCNOT c₂ c₃ h₂₃] ++ circuitTdg c₃) [placedCNOT c₂ c₃ h₂₃]
  have a2 := tDepth_append_le
    ([placedT c₁, placedT c₂, placedT c₃] ++
      [placedCNOT c₁ c₂ h₁₂, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₂ c₃ h₂₃] ++
      (circuitTdg c₁ ++ circuitTdg c₂ ++ [placedT c₃]) ++
      [placedCNOT c₂ c₃ h₂₃, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₁ c₂ h₁₂,
        placedCNOT c₂ c₃ h₂₃]) (circuitTdg c₃)
  have a3 := tDepth_append_le
    ([placedT c₁, placedT c₂, placedT c₃] ++
      [placedCNOT c₁ c₂ h₁₂, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₂ c₃ h₂₃] ++
      (circuitTdg c₁ ++ circuitTdg c₂ ++ [placedT c₃]))
    [placedCNOT c₂ c₃ h₂₃, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₁ c₂ h₁₂, placedCNOT c₂ c₃ h₂₃]
  have a4 := tDepth_append_le
    ([placedT c₁, placedT c₂, placedT c₃] ++
      [placedCNOT c₁ c₂ h₁₂, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₂ c₃ h₂₃])
    (circuitTdg c₁ ++ circuitTdg c₂ ++ [placedT c₃])
  have a5 := tDepth_append_le
    [placedT c₁, placedT c₂, placedT c₃]
    [placedCNOT c₁ c₂ h₁₂, placedCNOT c₃ c₁ h₁₃.symm, placedCNOT c₂ c₃ h₂₃]
  omega

theorem ccz_threeQubit :
    Circuit.matrix (circuitCCZ (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) = cczGate := by
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  let ωi : ℂ := Complex.exp (-(Complex.I * Real.pi / 4))
  have hω_inv : ω * ωi = 1 := by
    simp only [ω, ωi, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hω4 : ω ^ 4 = -1 := exp_pi_div_four_pow_four
  -- Compute each of the 6 segments of `circuitCCZ 0 1 2`.
  have hL1 : ∀ y x : Fin 3 → Bool,
      ((Circuit.matrix [placedT (0 : Fin 3), placedT 1, placedT 2]) : Matrix _ _ ℂ) y x =
        if y = x then ((if x 2 then ω else 1) * (if x 1 then ω else 1)) * (if x 0 then ω else 1)
        else 0 := by
    intro y x
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul]
    rw [diag_mul_diag _ _ _ _
      (diag_mul_diag _ _ _ _ (placedT_matrix_apply 2) (placedT_matrix_apply 1))
      (placedT_matrix_apply 0)]
  have hCN1 : ∀ y x : Fin 3 → Bool,
      ((Circuit.matrix [placedCNOT (0 : Fin 3) 1 (by decide), placedCNOT 2 0 (by decide),
          placedCNOT 1 2 (by decide)]) : Matrix _ _ ℂ) y x =
        if y = (fun i ↦ if i = 0 then x 0 ^^ x 2 else if i = 1 then x 1 ^^ x 0
          else x 2 ^^ (x 1 ^^ x 0)) then 1 else 0 := by
    intro y x
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul]
    rw [perm_mul_perm _ _ _ _
      (perm_mul_perm _ _ _ _ (placedCNOT_matrix_apply (n := 3) 1 2 (by decide))
        (placedCNOT_matrix_apply (n := 3) 2 0 (by decide)))
      (placedCNOT_matrix_apply (n := 3) 0 1 (by decide))]
    congr 2; funext i; fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
  have hL2 : ∀ y x : Fin 3 → Bool,
      ((Circuit.matrix (circuitTdg (0 : Fin 3) ++ circuitTdg 1 ++ [placedT 2]))
        : Matrix _ _ ℂ) y x =
        if y = x then (if x 2 then ω else 1) * ((if x 1 then ωi else 1) * (if x 0 then ωi else 1))
        else 0 := by
    intro y x
    simp only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      Submonoid.coe_mul]
    rw [diag_mul_diag _ _ _ _ (placedT_matrix_apply 2)
      (diag_mul_diag _ _ _ _ (circuitTdg_matrix_apply 1) (circuitTdg_matrix_apply 0))]
  have hCN2 : ∀ y x : Fin 3 → Bool,
      ((Circuit.matrix [placedCNOT (1 : Fin 3) 2 (by decide), placedCNOT 2 0 (by decide),
          placedCNOT 0 1 (by decide), placedCNOT 1 2 (by decide)]) : Matrix _ _ ℂ) y x =
        if y = (fun i ↦ if i = 0 then x 0 ^^ (x 2 ^^ x 1)
          else if i = 1 then x 1 ^^ (x 0 ^^ (x 2 ^^ x 1))
          else (x 2 ^^ x 1) ^^ (x 1 ^^ (x 0 ^^ (x 2 ^^ x 1)))) then 1 else 0 := by
    intro y x
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul]
    rw [perm_mul_perm _ _ _ _
      (perm_mul_perm _ _ _ _
        (perm_mul_perm _ _ _ _ (placedCNOT_matrix_apply (n := 3) 1 2 (by decide))
          (placedCNOT_matrix_apply (n := 3) 0 1 (by decide)))
        (placedCNOT_matrix_apply (n := 3) 2 0 (by decide)))
      (placedCNOT_matrix_apply (n := 3) 1 2 (by decide))]
    congr 2; funext i; fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
  have hL3 : ∀ y x : Fin 3 → Bool,
      ((Circuit.matrix (circuitTdg (2 : Fin 3))) : Matrix _ _ ℂ) y x =
        if y = x then (if x 2 then ωi else 1) else 0 := circuitTdg_matrix_apply 2
  have hCN3 : ∀ y x : Fin 3 → Bool,
      ((Circuit.matrix [placedCNOT (1 : Fin 3) 2 (by decide)]) : Matrix _ _ ℂ) y x =
        if y = Function.update x 2 (x 2 ^^ x 1) then 1 else 0 := by
    intro y x; simp [placedCNOT_matrix_apply]
  -- Compose the 6 segments left-to-right (in matrix order: `CN3 * L3 * CN2 * L2 * CN1 * L1`).
  have h12 : ∀ y x : Fin 3 → Bool, (Circuit.matrix
      ([placedT (0 : Fin 3), placedT 1, placedT 2] ++
        [placedCNOT 0 1 (by decide), placedCNOT 2 0 (by decide), placedCNOT 1 2 (by decide)]) :
      Matrix _ _ ℂ) y x =
      if y = (fun i ↦ if i = 0 then x 0 ^^ x 2 else if i = 1 then x 1 ^^ x 0
          else x 2 ^^ (x 1 ^^ x 0)) then
        ((if x 2 then ω else 1) * (if x 1 then ω else 1)) * (if x 0 then ω else 1)
      else 0 := fun y x ↦ by
    rw [Circuit.matrix_append, Submonoid.coe_mul]
    exact perm_mul_diag _ _ _ _ hCN1 hL1 y x
  have h123 : ∀ y x : Fin 3 → Bool, (Circuit.matrix
      ([placedT (0 : Fin 3), placedT 1, placedT 2] ++
        [placedCNOT 0 1 (by decide), placedCNOT 2 0 (by decide), placedCNOT 1 2 (by decide)] ++
        (circuitTdg 0 ++ circuitTdg 1 ++ [placedT 2])) : Matrix _ _ ℂ) y x =
      if y = (fun i ↦ if i = 0 then x 0 ^^ x 2 else if i = 1 then x 1 ^^ x 0
          else x 2 ^^ (x 1 ^^ x 0)) then
        ((if x 2 ^^ (x 1 ^^ x 0) then ω else 1) *
          ((if x 1 ^^ x 0 then ωi else 1) * (if x 0 ^^ x 2 then ωi else 1))) *
        (((if x 2 then ω else 1) * (if x 1 then ω else 1)) * (if x 0 then ω else 1))
      else 0 := fun y x ↦ by
    rw [Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    let f1 : Fin 3 → Bool := fun i ↦
      if i = 0 then x 0 ^^ x 2 else if i = 1 then x 1 ^^ x 0 else x 2 ^^ (x 1 ^^ x 0)
    rw [Finset.sum_eq_single f1]
    · rw [hL2, h12]; by_cases hy : y = f1 <;> simp [hy, f1]
    · intro z _ hz; rw [h12, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ f1) h
  have h1234 : ∀ y x : Fin 3 → Bool, (Circuit.matrix
      ([placedT (0 : Fin 3), placedT 1, placedT 2] ++
        [placedCNOT 0 1 (by decide), placedCNOT 2 0 (by decide), placedCNOT 1 2 (by decide)] ++
        (circuitTdg 0 ++ circuitTdg 1 ++ [placedT 2]) ++
        [placedCNOT 1 2 (by decide), placedCNOT 2 0 (by decide), placedCNOT 0 1 (by decide),
          placedCNOT 1 2 (by decide)]) : Matrix _ _ ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ x 1) then
        ((if x 2 ^^ (x 1 ^^ x 0) then ω else 1) *
          ((if x 1 ^^ x 0 then ωi else 1) * (if x 0 ^^ x 2 then ωi else 1))) *
        (((if x 2 then ω else 1) * (if x 1 then ω else 1)) * (if x 0 then ω else 1))
      else 0 := fun y x ↦ by
    rw [Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    let f1 : Fin 3 → Bool := fun i ↦
      if i = 0 then x 0 ^^ x 2 else if i = 1 then x 1 ^^ x 0 else x 2 ^^ (x 1 ^^ x 0)
    rw [Finset.sum_eq_single f1]
    · rw [hCN2, h123, ite_eq_left rfl]
      have hf2 : (fun i : Fin 3 ↦ if i = 0 then f1 0 ^^ (f1 2 ^^ f1 1)
          else if i = 1 then f1 1 ^^ (f1 0 ^^ (f1 2 ^^ f1 1))
          else (f1 2 ^^ f1 1) ^^ (f1 1 ^^ (f1 0 ^^ (f1 2 ^^ f1 1)))) =
          Function.update x 2 (x 2 ^^ x 1) := by
        funext i; fin_cases i <;>
          simp [f1, Function.update_self, Function.update_of_ne]
      rw [hf2]; split_ifs <;> simp
    · intro z _ hz; rw [h123, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ f1) h
  have h12345 : ∀ y x : Fin 3 → Bool, (Circuit.matrix
      ([placedT (0 : Fin 3), placedT 1, placedT 2] ++
        [placedCNOT 0 1 (by decide), placedCNOT 2 0 (by decide), placedCNOT 1 2 (by decide)] ++
        (circuitTdg 0 ++ circuitTdg 1 ++ [placedT 2]) ++
        [placedCNOT 1 2 (by decide), placedCNOT 2 0 (by decide), placedCNOT 0 1 (by decide),
          placedCNOT 1 2 (by decide)] ++ circuitTdg 2) : Matrix _ _ ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ x 1) then
        (if x 2 ^^ x 1 then ωi else 1) *
        (((if x 2 ^^ (x 1 ^^ x 0) then ω else 1) *
          ((if x 1 ^^ x 0 then ωi else 1) * (if x 0 ^^ x 2 then ωi else 1))) *
        (((if x 2 then ω else 1) * (if x 1 then ω else 1)) * (if x 0 then ω else 1)))
      else 0 := fun y x ↦ by
    rw [Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Function.update x 2 (x 2 ^^ x 1))]
    · rw [hL3, h1234, ite_eq_left rfl, Function.update_self]
      split_ifs <;> simp
    · intro z _ hz; rw [h1234, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply Subtype.ext; ext y x
  rw [circuitCCZ, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply,
    Finset.sum_eq_single (Function.update x 2 (x 2 ^^ x 1))]
  · rw [hCN3, h12345, ite_eq_left rfl, cczGate_apply]
    have hinv : Function.update (Function.update x 2 (x 2 ^^ x 1)) 2
        (Function.update x 2 (x 2 ^^ x 1) 2 ^^ Function.update x 2 (x 2 ^^ x 1) 1) = x := by
      funext i; fin_cases i <;>
        simp [Function.update_self, Function.update_of_ne]
    rw [hinv]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte, one_mul]
      have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
      have hωi_eq : ωi = ω⁻¹ := eq_inv_of_mul_eq_one_right hω_inv
      cases y 0 <;> cases y 1 <;> cases y 2 <;>
        simp only [hωi_eq, Bool.bne_false, Bool.bne_true, bne_self_eq_false, Bool.not_false,
          Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.and_self,
          ↓reduceIte, one_mul, mul_one]
      all_goals first | (field_simp [hω_ne]; done) | (ring_nf; exact hω4)
    · simp [hyx]
  · intro z _ hz; rw [h12345, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `circuitCCZ c₁ c₂ c₃` implements `place (wire3 c₁ c₂ c₃ ...) cczGate`. -/
theorem circuitCCZ_matrix {n : ℕ} (c₁ c₂ c₃ : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) :
    Circuit.matrix (circuitCCZ c₁ c₂ c₃ h₁₂ h₁₃ h₂₃) =
      place (wire3 c₁ c₂ c₃ h₁₂ h₁₃ h₂₃) cczGate := by
  let e := wire3 c₁ c₂ c₃ h₁₂ h₁₃ h₂₃
  have hmap_append : ∀ C₁ C₂ : Circuit 3, (C₁ ++ C₂).mapWires e =
      C₁.mapWires e ++ C₂.mapWires e := fun _ _ ↦ List.map_append
  have hmap : circuitCCZ c₁ c₂ c₃ h₁₂ h₁₃ h₂₃ =
      (circuitCCZ (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)).mapWires e := by
    rw [circuitCCZ, circuitCCZ]
    simp only [hmap_append, Circuit.mapWires_cons, Circuit.mapWires_nil, placedT_mapWires,
      circuitTdg_mapWires, placedCNOT_mapWires]
    have h0 : e 0 = c₁ := rfl
    have h1 : e 1 = c₂ := rfl
    have h2 : e 2 = c₃ := rfl
    simp only [h0, h1, h2]
  rw [hmap, circuit_matrix_mapWires_eq_place, ccz_threeQubit]

/-- Ancilla-free Clifford+T circuit implementing `Toffoli` on `(c₁, c₂, t)` with `T`-count `7` and
`T`-depth `≤ 3` (Amy et al. 2013). -/
noncomputable def circuitToffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : Circuit n :=
  [placedH t] ++ circuitCCZ c₁ c₂ t h₁₂ h₁t h₂t ++ [placedH t]

theorem circuitToffoli_isOver {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    Circuit.IsOver cliffordTGateSet (circuitToffoli c₁ c₂ t h₁₂ h₁t h₂t) := by
  have hH : Circuit.IsOver cliffordTGateSet [placedH t] :=
    isOver_cons (placedH_mem_cliffordT t) (isOver_nil _)
  exact isOver_append (isOver_append hH (circuitCCZ_isOver c₁ c₂ t h₁₂ h₁t h₂t)) hH

theorem circuitToffoli_tCount {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    tCount (circuitToffoli c₁ c₂ t h₁₂ h₁t h₂t) = 7 := by
  have hH : tCount [placedH t] = 0 :=
    tCount_eq_zero_of_disjoint (B := cliffordGateSet)
      (isOver_cons (placedH_mem_clifford t) (isOver_nil _)) disjoint_clifford_tOnly
  simp only [circuitToffoli, tCount_append, hH, circuitCCZ_tCount]

theorem circuitToffoli_tDepth_le {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    tDepth (circuitToffoli c₁ c₂ t h₁₂ h₁t h₂t) ≤ 3 := by
  have hH : tDepth [placedH t] = 0 :=
    tDepth_eq_zero_of_disjoint (B := cliffordGateSet)
      (isOver_cons (placedH_mem_clifford t) (isOver_nil _)) disjoint_clifford_tOnly
  have hC : tDepth (circuitCCZ c₁ c₂ t h₁₂ h₁t h₂t) ≤ 3 :=
    circuitCCZ_tDepth_le c₁ c₂ t h₁₂ h₁t h₂t
  unfold circuitToffoli
  have h1 := tDepth_append_le ([placedH t] ++ circuitCCZ c₁ c₂ t h₁₂ h₁t h₂t) [placedH t]
  have h2 := tDepth_append_le [placedH t] (circuitCCZ c₁ c₂ t h₁₂ h₁t h₂t)
  omega

private lemma toffoli_eq_h_ccz_h :
    place (wire1 (2 : Fin 3)) Gate.hadamard * cczGate * place (wire1 (2 : Fin 3)) Gate.hadamard =
      Gate.toffoli := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hH2 : ∀ y x : Fin 3 → Bool,
      (place (wire1 (2 : Fin 3)) Gate.hadamard : Matrix _ _ ℂ) y x =
        if y 0 = x 0 ∧ y 1 = x 1 then
          (Real.sqrt 2 : ℂ)⁻¹ * (if y 2 && x 2 then -1 else 1) else 0 := by
    intro y x
    rw [place_apply, Gate.hadamard_apply]
    have hiff : (∀ j : Fin 3, (¬∃ i : Fin 1, wire1 (2 : Fin 3) i = j) → y j = x j) ↔
        (y 0 = x 0 ∧ y 1 = x 1) := by
      constructor
      · intro h
        exact ⟨h 0 (by rintro ⟨i, hi⟩; simp [wire1_apply] at hi),
          h 1 (by rintro ⟨i, hi⟩; simp [wire1_apply] at hi)⟩
      · rintro ⟨h0, h1⟩ j hj
        fin_cases j
        · exact h0
        · exact h1
        · exact absurd ⟨0, rfl⟩ hj
    rw [if_congr hiff rfl rfl]
    by_cases h : y 0 = x 0 ∧ y 1 = x 1
    · rw [ite_eq_left h, ite_eq_left h]; simp only [Function.comp_apply, wire1_apply]
      rw [mul_comm, Complex.ofReal_inv]; rfl
    · rw [ite_eq_right h, ite_eq_right h]
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  have hmid : ∀ z : Fin 3 → Bool,
      ((place (wire1 (2 : Fin 3)) Gate.hadamard).1 * cczGate.1) y z =
        if y 0 = z 0 ∧ y 1 = z 1 then
          (Real.sqrt 2 : ℂ)⁻¹ * (if y 2 && z 2 then -1 else 1) *
            (if z 0 && z 1 && z 2 then -1 else 1) else 0 := by
    intro z
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [hH2, cczGate_apply, ite_eq_left rfl]; split_ifs <;> simp
    · intro w _ hw; rw [cczGate_apply, ite_eq_right hw, mul_zero]
    · intro h; exact absurd (Finset.mem_univ z) h
  simp_rw [hmid, hH2]
  have hsum : ∑ z : Fin 3 → Bool,
      (if y 0 = z 0 ∧ y 1 = z 1 then
        (Real.sqrt 2 : ℂ)⁻¹ * (if y 2 && z 2 then -1 else 1) *
          (if z 0 && z 1 && z 2 then -1 else 1) else 0) *
      (if z 0 = x 0 ∧ z 1 = x 1 then
        (Real.sqrt 2 : ℂ)⁻¹ * (if z 2 && x 2 then -1 else 1) else 0) =
      if y 0 = x 0 ∧ y 1 = x 1 then
        ∑ b : Bool,
          ((Real.sqrt 2 : ℂ)⁻¹ * (if y 2 && b then -1 else 1) *
            (if x 0 && x 1 && b then -1 else 1)) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (if b && x 2 then -1 else 1))
      else 0 := by
    by_cases hxy : y 0 = x 0 ∧ y 1 = x 1
    · rw [ite_eq_left hxy]
      let f : Bool → Fin 3 → Bool := fun b ↦ Function.update x 2 b
      have hsub : Finset.univ.image f ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun b₁ _ b₂ _ h ↦ by simpa [f] using congrFun h 2)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hf0 : f b 0 = x 0 := Function.update_of_ne (by decide) _ _
        have hf1 : f b 1 = x 1 := Function.update_of_ne (by decide) _ _
        have hf2 : f b 2 = b := Function.update_self _ _ _
        simp [hf0, hf1, hf2, hxy]
      · intro z _ hz
        have hne : ¬(z 0 = x 0 ∧ z 1 = x 1) := by
          rintro ⟨h0, h1⟩; apply hz
          rw [Finset.mem_image]
          refine ⟨z 2, Finset.mem_univ _, ?_⟩
          funext i; fin_cases i
          · exact h0.symm
          · exact h1.symm
          · simp [f]
        rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : z 0 = x 0 ∧ z 1 = x 1
      · have h2 : ¬(y 0 = z 0 ∧ y 1 = z 1) := fun h ↦ hxy ⟨h.1.trans h1.1, h.2.trans h1.2⟩
        rw [ite_eq_right h2, zero_mul]
      · rw [ite_eq_right h1, mul_zero]
  rw [hsum]
  have htof : (Gate.toffoli : Matrix _ _ ℂ) y x =
      if y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = (x 2 ^^ (x 0 && x 1)) then 1 else 0 := by
    have htof0 : (Gate.toffoli : Matrix _ _ ℂ) y x =
        if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := Gate.ofPerm_apply _ y x
    rw [htof0]
    have hiff : y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) ↔
        (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = (x 2 ^^ (x 0 && x 1))) := by
      rw [funext_iff]; constructor
      · intro h; exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
      · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> simp [h0, h1, h2]
    exact if_congr hiff rfl rfl
  rw [htof]
  by_cases hxy : y 0 = x 0 ∧ y 1 = x 1
  · rw [ite_eq_left hxy, Fintype.sum_bool]
    simp only [hxy, true_and]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 2 <;>
      simp <;> ring_nf <;> rw [hsq] <;> ring
  · rw [ite_eq_right hxy, ite_eq_right (fun h ↦ hxy ⟨h.1, h.2.1⟩)]

/-- `circuitToffoli c₁ c₂ t` implements `(placedToffoli c₁ c₂ t).matrix`. -/
theorem circuitToffoli_matrix {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    Circuit.matrix (circuitToffoli c₁ c₂ t h₁₂ h₁t h₂t) =
      (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).matrix := by
  have hw2 : (wire1 (2 : Fin 3)).trans (wire3 c₁ c₂ t h₁₂ h₁t h₂t) = wire1 t := by
    ext i; fin_cases i; rfl
  have hH : (placedH t).matrix =
      place (wire3 c₁ c₂ t h₁₂ h₁t h₂t) (place (wire1 (2 : Fin 3)) Gate.hadamard) := by
    rw [← place_trans, hw2]; rfl
  rw [circuitToffoli, Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_cons,
    Circuit.matrix_nil, one_mul, hH, circuitCCZ_matrix, ← map_mul, ← map_mul, ← mul_assoc,
    toffoli_eq_h_ccz_h]
  rfl

/-- Every gate wire in `circuitCCZ c₁ c₂ c₃` belongs to `{c₁, c₂, c₃}`. -/
theorem circuitCCZ_wires_mem {n : ℕ} (c₁ c₂ c₃ : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    {g : PlacedGate n} (hg : g ∈ circuitCCZ c₁ c₂ c₃ h₁₂ h₁₃ h₂₃) (k : Fin g.arity) :
    g.wires k = c₁ ∨ g.wires k = c₂ ∨ g.wires k = c₃ := by
  have hCN : ∀ (a b : Fin n) (hab : a ≠ b) (j : Fin 2),
      wire2 a b hab j = a ∨ wire2 a b hab j = b := fun a b hab j ↦ by
    fin_cases j
    · left; exact wire2_zero a b hab
    · right; exact wire2_one a b hab
  simp only [circuitCCZ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (((((rfl | rfl | rfl) | (rfl | rfl | rfl)) | ((ht1 | ht2) | rfl)) |
      (rfl | rfl | rfl | rfl)) | ht3) | rfl
  · left; exact placedT_wires_eq c₁ k
  · right; left; exact placedT_wires_eq c₂ k
  · right; right; exact placedT_wires_eq c₃ k
  · exact (hCN c₁ c₂ h₁₂ k).elim Or.inl (fun h ↦ Or.inr (Or.inl h))
  · exact (hCN c₃ c₁ h₁₃.symm k).elim (fun h ↦ Or.inr (Or.inr h)) Or.inl
  · exact (hCN c₂ c₃ h₂₃ k).elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
  · exact Or.inl (circuitTdg_wires_eq c₁ ht1 k)
  · exact Or.inr (Or.inl (circuitTdg_wires_eq c₂ ht2 k))
  · right; right; exact placedT_wires_eq c₃ k
  · exact (hCN c₂ c₃ h₂₃ k).elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
  · exact (hCN c₃ c₁ h₁₃.symm k).elim (fun h ↦ Or.inr (Or.inr h)) Or.inl
  · exact (hCN c₁ c₂ h₁₂ k).elim Or.inl (fun h ↦ Or.inr (Or.inl h))
  · exact (hCN c₂ c₃ h₂₃ k).elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (circuitTdg_wires_eq c₃ ht3 k))
  · exact (hCN c₂ c₃ h₂₃ k).elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))

/-- Every gate wire in `circuitToffoli c₁ c₂ t` belongs to `{c₁, c₂, t}`. -/
theorem circuitToffoli_wires_mem {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    {g : PlacedGate n} (hg : g ∈ circuitToffoli c₁ c₂ t h₁₂ h₁t h₂t) (k : Fin g.arity) :
    g.wires k = c₁ ∨ g.wires k = c₂ ∨ g.wires k = t := by
  simp only [circuitToffoli, List.mem_append, List.mem_singleton] at hg
  rcases hg with (rfl | hccz) | rfl
  · right; right; change wire1 t k = t; rw [Fin.eq_zero k, wire1_apply]
  · exact circuitCCZ_wires_mem c₁ c₂ t h₁₂ h₁t h₂t hccz k
  · right; right; change wire1 t k = t; rw [Fin.eq_zero k, wire1_apply]

/-! ### Controlled Hadamard layer (`c(H^{\otimes S})`) in `T`-depth `≤ 2`, `T`-count `2 |S|` -/

/-- Exact 1-qubit identity `(S H T H) · Z · (H T† H S†) = H` (`main.tex:380`). -/
private theorem shth_conj_pauliZ :
    (phaseS * Gate.hadamard * Gate.phaseT * Gate.hadamard) * Gate.pauliZ *
      (Gate.hadamard * phaseTdg * Gate.hadamard * phaseSdg) = Gate.hadamard := by
  have h1 : Gate.hadamard * Gate.pauliZ * Gate.hadamard = Gate.not :=
    hadamard_mul_pauliZ_mul_hadamard
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hpi4 : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; rfl
  have hω : Complex.exp (Complex.I * Real.pi / 4) =
      (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) := by
    have hmul : Complex.I * Real.pi / 4 = ↑(Real.pi / 4) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hinv : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
      field_simp [hne]
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast
    rw [hinv]; ring
  have hωi : Complex.exp (-(Complex.I * Real.pi / 4)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (1 - Complex.I) := by
    have hmul : -(Complex.I * Real.pi / 4) = ↑(-(Real.pi / 4)) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hinv : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
      field_simp [hne]
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast
    rw [hinv]; ring
  -- Rewrite the middle `H Z H = X`, then evaluate `2 × 2` entries directly.
  have hassoc : (phaseS * Gate.hadamard * Gate.phaseT * Gate.hadamard) * Gate.pauliZ *
      (Gate.hadamard * phaseTdg * Gate.hadamard * phaseSdg) =
      phaseS * (Gate.hadamard * (Gate.phaseT * (Gate.hadamard * Gate.pauliZ * Gate.hadamard) *
        phaseTdg) * Gate.hadamard) * phaseSdg := by simp only [mul_assoc]
  rw [hassoc, h1]
  have hTXT : ∀ y x : Fin 1 → Bool,
      ((Gate.phaseT * Gate.not * phaseTdg : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
        if y 0 = !x 0 then
          if x 0 then Complex.exp (-(Complex.I * Real.pi / 4))
          else Complex.exp (Complex.I * Real.pi / 4)
        else 0 := by
    intro y x
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ ↦ !x 0)]
      · rw [Gate.phaseT_apply, Gate.not_apply, phaseTdg_apply_val, exp_pi_div_four_assoc]
        cases y 0 <;> cases x 0 <;> simp
      · intro z _ hz; rw [Gate.not_apply, ite_eq_right hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; rw [phaseTdg_apply_val, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hHTXTH : ∀ y x : Fin 1 → Bool,
      ((Gate.hadamard * (Gate.phaseT * Gate.not * phaseTdg) * Gate.hadamard :
          unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
        (Real.sqrt 2 : ℂ)⁻¹ *
          (if y 0 = false ∧ x 0 = false then 1
           else if y 0 = false ∧ x 0 = true then Complex.I
           else if y 0 = true ∧ x 0 = false then -Complex.I
           else -1) := by
    intro y x
    have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ, ∑ z : Fin 1 → Bool, f z =
        f (fun _ ↦ false) + f (fun _ ↦ true) := by
      intro f
      let e : Bool ≃ (Fin 1 → Bool) :=
        { toFun := fun b _ ↦ b, invFun := fun g ↦ g 0,
          left_inv := fun _ ↦ rfl, right_inv := fun g ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
      rw [← Fintype.sum_equiv e (fun b ↦ f (e b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
      rfl
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, hsum1]
    simp only [Matrix.mul_apply, hsum1, Gate.hadamard_apply, hTXT]
    have hcube : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (Real.sqrt 2 : ℂ)⁻¹ * (1 / 2) := by
      rw [pow_succ', hsq, mul_comm]
    cases y 0 <;> cases x 0 <;>
      (simp [hω, hωi, Complex.ofReal_inv]; ring_nf; rw [hcube]; ring)
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [phaseS_apply, hHTXTH, phaseSdg_apply, Gate.hadamard_apply]
      cases y 0 <;> cases x 0 <;> simp <;> ring_nf <;> simp [Complex.I_sq]
    · intro z _ hz
      have h0 : y 0 ≠ z 0 := fun h ↦ hz (funext fun i ↦ by rw [Fin.eq_zero i, h]).symm
      rw [phaseS_apply, ite_eq_right h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro z _ hz
    have h0 : z 0 ≠ x 0 := fun h ↦ hz (funext fun i ↦ by rw [Fin.eq_zero i, h])
    rw [phaseSdg_apply, ite_eq_right h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma shth_mul_inv :
    (phaseS * Gate.hadamard * Gate.phaseT * Gate.hadamard) *
      (Gate.hadamard * phaseTdg * Gate.hadamard * phaseSdg) = 1 := by
  have hH2 : Gate.hadamard * Gate.hadamard = 1 := by
    apply Subtype.ext; ext y x
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ, ∑ z : Fin 1 → Bool, f z =
        f (fun _ ↦ false) + f (fun _ ↦ true) := by
      intro f
      let e : Bool ≃ (Fin 1 → Bool) :=
        { toFun := fun b _ ↦ b, invFun := fun g ↦ g 0,
          left_inv := fun _ ↦ rfl, right_inv := fun g ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
      rw [← Fintype.sum_equiv e (fun b ↦ f (e b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
      rfl
    rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply, hsum1]
    simp only [Gate.hadamard_apply]
    have hyx : y = x ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hyx rfl rfl]
    cases y 0 <;> cases x 0 <;> simp <;> ring_nf <;> rw [hsq] <;> ring
  have hS2 : phaseS * phaseSdg = 1 := by
    have h := phaseSdg_mul_phaseS
    have hinv : phaseSdg = phaseS⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [hinv, mul_inv_cancel]
  calc (phaseS * Gate.hadamard * Gate.phaseT * Gate.hadamard) *
        (Gate.hadamard * phaseTdg * Gate.hadamard * phaseSdg)
      = phaseS * Gate.hadamard * Gate.phaseT * (Gate.hadamard * Gate.hadamard) *
          phaseTdg * Gate.hadamard * phaseSdg := by simp only [mul_assoc]
    _ = phaseS * Gate.hadamard * (Gate.phaseT * phaseTdg) * Gate.hadamard * phaseSdg := by
        rw [hH2, mul_one]; simp only [mul_assoc]
    _ = phaseS * (Gate.hadamard * Gate.hadamard) * phaseSdg := by
        rw [phaseT_mul_phaseTdg, mul_one]; simp only [mul_assoc]
    _ = phaseS * phaseSdg := by rw [hH2, mul_one]
    _ = 1 := hS2

/-- Exact 0-ancilla Clifford+T implementation of a controlled Hadamard layer on any subset `S` of
target qubits, with `T`-depth `≤ 2` and `T`-count `2 * S.card` (`main.tex:379-380`). -/
theorem controlled_hadamard_subset {n : ℕ} (S : Finset (Fin n)) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordTGateSet W ∧
      Circuit.matrix W = controlledUnitary (Circuit.matrix (S.toList.map placedH)) ∧
      tDepth W ≤ 2 ∧
      tCount W = 2 * S.card := by
  let uDag (q : Fin (n + 1)) : Circuit (n + 1) :=
    circuitSdg q ++ [placedH q] ++ circuitTdg q ++ [placedH q]
  let uFwd (q : Fin (n + 1)) : Circuit (n + 1) :=
    [placedH q, placedT q, placedH q, placedS q]
  let L1 : Circuit (n + 1) := (S.toList.map fun j ↦ uDag j.succ).flatten
  let L2 : Circuit (n + 1) :=
    (S.toList.map fun j ↦ circuitCZ (0 : Fin (n + 1)) j.succ (Fin.succ_ne_zero j).symm).flatten
  let L3 : Circuit (n + 1) := (S.toList.map fun j ↦ uFwd j.succ).flatten
  let W : Circuit (n + 1) := L1 ++ L2 ++ L3
  have hU_over : ∀ q, Circuit.IsOver cliffordTGateSet (uFwd q) := fun q ↦
    isOver_cons (placedH_mem_cliffordT q)
      (isOver_cons (placedT_mem_cliffordT q)
        (isOver_cons (placedH_mem_cliffordT q)
          (isOver_cons (placedS_mem_cliffordT q) (isOver_nil _))))
  have hUd_over : ∀ q, Circuit.IsOver cliffordTGateSet (uDag q) := fun q ↦
    isOver_append (isOver_append (isOver_append
      (isOver_mono cliffordGateSet_subset_cliffordT (circuitSdg_isOver q))
      (isOver_cons (placedH_mem_cliffordT q) (isOver_nil _)))
      (circuitTdg_isOver q))
      (isOver_cons (placedH_mem_cliffordT q) (isOver_nil _))
  have huFwd_wires : ∀ q {g : PlacedGate (n + 1)}, g ∈ uFwd q → ∀ i, g.wires i = q := by
    intro q g hg i
    simp only [uFwd, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact placedH_wires_eq q i
    · exact placedT_wires_eq q i
    · exact placedH_wires_eq q i
    · exact placedS_wires_eq q i
  have huDag_wires : ∀ q {g : PlacedGate (n + 1)}, g ∈ uDag q → ∀ i, g.wires i = q := by
    intro q g hg i
    simp only [uDag, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hs | rfl) | ht) | rfl
    · exact circuitSdg_wires_eq q hs i
    · exact placedH_wires_eq q i
    · exact circuitTdg_wires_eq q ht i
    · exact placedH_wires_eq q i
  have hL1_over : Circuit.IsOver cliffordTGateSet L1 := by
    intro g hg; obtain ⟨C, hC, hgC⟩ := List.mem_flatten.mp hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC; exact hUd_over _ g hgC
  have hL2_over : Circuit.IsOver cliffordGateSet L2 := by
    intro g hg; obtain ⟨C, hC, hgC⟩ := List.mem_flatten.mp hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC; exact circuitCZ_isOver _ _ _ g hgC
  have hL3_over : Circuit.IsOver cliffordTGateSet L3 := by
    intro g hg; obtain ⟨C, hC, hgC⟩ := List.mem_flatten.mp hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC; exact hU_over _ g hgC
  -- Prove the matrix identity by induction on `l : List (Fin n)` with `l.Nodup`!
  have hmat : ∀ (l : List (Fin n)), l.Nodup →
      Circuit.matrix ((l.map fun j ↦ uDag j.succ).flatten ++
        (l.map fun j ↦ circuitCZ (0 : Fin (n + 1)) j.succ (Fin.succ_ne_zero j).symm).flatten ++
        (l.map fun j ↦ uFwd j.succ).flatten) =
      controlledUnitary (Circuit.matrix (l.map placedH)) := by
    intro l
    induction l with
    | nil => intro _; simp [controlledUnitary_one]
    | cons a l ih =>
      intro hnd
      obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
      have huFwd_mat (q : Fin (n + 1)) :
          Circuit.matrix (uFwd q) =
            place (wire1 q) (phaseS * Gate.hadamard * Gate.phaseT * Gate.hadamard) := by
        simp only [uFwd, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedH_matrix,
          placedT_matrix, placedS_matrix, map_mul, mul_assoc]
      have huDag_mat (q : Fin (n + 1)) :
          Circuit.matrix (uDag q) =
            place (wire1 q) (Gate.hadamard * phaseTdg * Gate.hadamard * phaseSdg) := by
        simp only [uDag, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
          circuitSdg_matrix, circuitTdg_matrix, placedH_matrix, map_mul, mul_assoc]
      have hch_single :
          Circuit.matrix (uFwd a.succ) *
            Circuit.matrix (circuitCZ (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm) *
            Circuit.matrix (uDag a.succ) =
          controlledUnitary ((placedH a).matrix) := by
        rw [huFwd_mat, huDag_mat, circuitCZ_matrix]
        let U := phaseS * Gate.hadamard * Gate.phaseT * Gate.hadamard
        let Ud := Gate.hadamard * phaseTdg * Gate.hadamard * phaseSdg
        have hUd_inv : Ud = U⁻¹ := eq_inv_of_mul_eq_one_right shth_mul_inv
        have hplace_t (G : Gate 1) :
            place (wire1 a.succ) G = placeTarget (place (wire1 a) G) := by
          rw [placeTarget_eq_place, ← place_trans]; rfl
        have hcz_ctrl : place (wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm) czGate =
            controlledUnitary (place (wire1 a) Gate.pauliZ) := by
          apply Subtype.ext; ext y x
          rw [place_apply, controlledUnitary_apply, czGate_apply, place_apply, Gate.pauliZ_apply]
          by_cases h0 : y 0 = x 0
          · rw [ite_eq_left h0]
            have hiff_off : (∀ j : Fin (n + 1),
                (¬∃ i : Fin 2, wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm i = j) →
                  y j = x j) ↔
                (∀ j : Fin n, (¬∃ i : Fin 1, wire1 a i = j) →
                  (y ∘ Fin.succ) j = (x ∘ Fin.succ) j) := by
              constructor
              · intro h j hj; exact h j.succ (by
                  rintro ⟨i, hi⟩; fin_cases i
                  · exact Fin.succ_ne_zero j hi.symm
                  · exact hj ⟨0, Fin.succ_injective _ hi⟩)
              · intro h j hj
                revert hj
                refine Fin.cases (fun _ ↦ h0) (fun j' hj ↦ h j' ?_) j
                rintro ⟨i, hi⟩
                have hi0 : i = 0 := Fin.eq_zero i
                subst hi0
                have hja : j' = a := by simpa [wire1_apply] using hi.symm
                exact hj ⟨1, by rw [wire2_one, hja]⟩
            by_cases hx0 : x 0 = true
            · rw [ite_eq_left hx0]
              have hyx_sub : (y ∘ wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm =
                  x ∘ wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm) ↔
                  (((y ∘ Fin.succ) ∘ wire1 a) 0 = ((x ∘ Fin.succ) ∘ wire1 a) 0) := by
                simp only [funext_iff, Function.comp_apply, Fin.forall_fin_two, wire2_zero,
                  wire2_one, wire1_apply, h0, true_and]
              rw [if_congr hiff_off rfl rfl]
              by_cases hoff : ∀ j : Fin n,
                  (¬∃ i : Fin 1, wire1 a i = j) → (y ∘ Fin.succ) j = (x ∘ Fin.succ) j
              · rw [ite_eq_left hoff, ite_eq_left hoff, if_congr hyx_sub rfl rfl]
                cases hxa : x a.succ <;> cases hya : y a.succ <;>
                  simp [Function.comp_apply, wire2_zero, wire2_one, wire1_apply, hx0, hxa, hya]
              · rw [ite_eq_right hoff, ite_eq_right hoff]
            · rw [ite_eq_right hx0]
              have hxf : x 0 = false := Bool.eq_false_iff.mpr hx0
              have hiff_all : ((∀ j : Fin (n + 1),
                  (¬∃ i : Fin 2, wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm i = j) →
                    y j = x j) ∧
                  y ∘ wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm =
                    x ∘ wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm) ↔
                  y ∘ Fin.succ = x ∘ Fin.succ := by
                constructor
                · rintro ⟨hoff, hon⟩; funext j
                  by_cases hja : j = a
                  · subst hja; simpa [wire2_one] using congrFun hon 1
                  · exact hoff j.succ (by
                      rintro ⟨i, hi⟩; fin_cases i
                      · exact Fin.succ_ne_zero j hi.symm
                      · exact hja (Fin.succ_injective _ hi.symm))
                · intro hs
                  refine ⟨fun j _ ↦ Fin.cases h0 (fun j' ↦ congrFun hs j') j, ?_⟩
                  funext i; fin_cases i
                  · simpa [wire2_zero] using h0
                  · simpa [wire2_one] using congrFun hs a
              have hsimp : (if (x ∘ wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm) 0 &&
                  (x ∘ wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm) 1 then (-1 : ℂ)
                  else 1) = 1 := by simp [wire2_zero, hxf]
              rw [hsimp, ← ite_and, if_congr hiff_all rfl rfl]
          · rw [ite_eq_right h0]
            by_cases hoff : ∀ j : Fin (n + 1),
                (¬∃ i : Fin 2, wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm i = j) →
                  y j = x j
            · rw [ite_eq_left hoff]
              have hne : y ∘ wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm ≠
                  x ∘ wire2 (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm :=
                fun h ↦ h0 (by simpa [wire2_zero] using congrFun h 0)
              rw [ite_eq_right hne]
            · rw [ite_eq_right hoff]
        rw [hplace_t U, hplace_t Ud, hUd_inv, map_inv, hcz_ctrl, ← controlledUnitary_conj,
          ← map_inv, ← map_mul, ← map_mul, ← hUd_inv, shth_conj_pauliZ]
        rfl
      -- Commutation: gates on `a.succ` commute with circuits on wires `{0} ∪ l.succ` (`a ∉ l`)!
      have hcomm_u_disj : ∀ (C₁ C₂ : Circuit (n + 1)),
          (∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) →
          C₁.matrix * C₂.matrix = C₂.matrix * C₁.matrix := by
        intro C₁
        induction C₁ with
        | nil => intro C₂ _; simp
        | cons g C₁ ih1 =>
          intro C₂ hdisj
          have hgC2 : g.matrix * C₂.matrix = C₂.matrix * g.matrix := by
            induction C₂ with
            | nil => simp
            | cons g₂ C₂ ih2 =>
              rw [Circuit.matrix_cons, ← mul_assoc,
                ih2 (fun g₁ hg₁ g' hg' ↦ hdisj g₁ hg₁ g' (List.mem_cons_of_mem _ hg')), mul_assoc,
                PlacedGate.commute_of_disjoint
                  (hdisj g List.mem_cons_self g₂ List.mem_cons_self), ← mul_assoc]
          rw [Circuit.matrix_cons, mul_assoc, hgC2, ← mul_assoc,
            ih1 C₂ (fun g₁ hg₁ ↦ hdisj g₁ (List.mem_cons_of_mem _ hg₁)), mul_assoc]
      have hdisj_uFwd_czl : ∀ g₁ ∈ uFwd a.succ,
          ∀ g₂ ∈ (l.map fun j ↦ circuitCZ (0 : Fin (n +
            1)) j.succ (Fin.succ_ne_zero j).symm).flatten,
          ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂ := by
        intro g₁ hg₁ g₂ hg₂ i₁ i₂
        obtain ⟨C, hC, hg₂C⟩ := List.mem_flatten.mp hg₂
        obtain ⟨j, hjl, rfl⟩ := List.mem_map.mp hC
        have haj : a.succ ≠ j.succ := fun h ↦ hanl (Fin.succ_injective _ h ▸ hjl)
        rw [huFwd_wires a.succ hg₁ i₁]
        rcases circuitCZ_wires_mem (0 : Fin (n + 1)) j.succ (Fin.succ_ne_zero j).symm hg₂C i₂ with
          h0 | hj
        · rw [h0]; exact Fin.succ_ne_zero a
        · rw [hj]; exact haj
      have hdisj_cza_uDagl : ∀ g₁ ∈ circuitCZ (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm,
          ∀ g₂ ∈ (l.map fun j ↦ uDag j.succ).flatten,
          ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂ := by
        intro g₁ hg₁ g₂ hg₂ i₁ i₂
        obtain ⟨C, hC, hg₂C⟩ := List.mem_flatten.mp hg₂
        obtain ⟨j, hjl, rfl⟩ := List.mem_map.mp hC
        have haj : a.succ ≠ j.succ := fun h ↦ hanl (Fin.succ_injective _ h ▸ hjl)
        rw [huDag_wires j.succ hg₂C i₂]
        rcases circuitCZ_wires_mem (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm hg₁ i₁ with
          h0 | ha
        · rw [h0]; exact (Fin.succ_ne_zero j).symm
        · rw [ha]; exact haj
      simp only [List.map_cons, List.flatten_cons, Circuit.matrix_append, Circuit.matrix_cons,
        controlledUnitary_mul]
      rw [← ih hlnd]
      simp only [Circuit.matrix_append]
      -- Pull `uFwd a.succ`, `circuitCZ 0 a.succ`, `uDag a.succ` together on the right!
      let UfL := Circuit.matrix (l.map fun j ↦ uFwd j.succ).flatten
      let CzL := Circuit.matrix (l.map fun j ↦ circuitCZ (0 : Fin (n + 1)) j.succ
        (Fin.succ_ne_zero j).symm).flatten
      let UdL := Circuit.matrix (l.map fun j ↦ uDag j.succ).flatten
      let UfA := Circuit.matrix (uFwd a.succ)
      let CzA := Circuit.matrix (circuitCZ (0 : Fin (n + 1)) a.succ (Fin.succ_ne_zero a).symm)
      let UdA := Circuit.matrix (uDag a.succ)
      have c1 : UfA * CzL = CzL * UfA := hcomm_u_disj _ _ hdisj_uFwd_czl
      have c2 : CzA * UdL = UdL * CzA := hcomm_u_disj _ _ hdisj_cza_uDagl
      have c3 : UfA * UdL = UdL * UfA := by
        refine hcomm_u_disj _ _ fun g₁ hg₁ g₂ hg₂ i₁ i₂ ↦ ?_
        obtain ⟨C, hC, hg₂C⟩ := List.mem_flatten.mp hg₂
        obtain ⟨j, hjl, rfl⟩ := List.mem_map.mp hC
        have haj : a.succ ≠ j.succ := fun h ↦ hanl (Fin.succ_injective _ h ▸ hjl)
        rw [huFwd_wires a.succ hg₁ i₁, huDag_wires j.succ hg₂C i₂]
        exact haj
      calc (UfL * UfA) * ((CzL * CzA) * (UdL * UdA))
          = UfL * (UfA * CzL) * CzA * UdL * UdA := by simp only [mul_assoc]
        _ = UfL * CzL * UfA * (CzA * UdL) * UdA := by rw [c1]; simp only [mul_assoc]
        _ = UfL * CzL * (UfA * UdL) * (CzA * UdA) := by rw [c2]; simp only [mul_assoc]
        _ = (UfL * (CzL * UdL)) * (UfA * CzA * UdA) := by rw [c3]; simp only [mul_assoc]
        _ = (UfL * (CzL * UdL)) * controlledUnitary (placedH a).matrix := by rw [hch_single]
  refine ⟨W, isOver_append (isOver_append hL1_over (isOver_mono cliffordGateSet_subset_cliffordT
      hL2_over)) hL3_over, hmat S.toList (Finset.nodup_toList S), ?_, ?_⟩
  · -- Depth bound `≤ 1 + 0 + 1 = 2`.
    have hd_uDag (q : Fin (n + 1)) : tDepth (uDag q) ≤ 1 := by
      have h1 := tDepth_append_le (circuitSdg q ++ [placedH q] ++ circuitTdg q) [placedH q]
      have h2 := tDepth_append_le (circuitSdg q ++ [placedH q]) (circuitTdg q)
      have h3 := tDepth_append_le (circuitSdg q) [placedH q]
      have hs0 : tDepth (circuitSdg q) = 0 :=
        tDepth_eq_zero_of_disjoint (circuitSdg_isOver q) disjoint_clifford_tOnly
      have hh0 : tDepth [placedH q] = 0 :=
        tDepth_eq_zero_of_disjoint (B := cliffordGateSet)
          (isOver_cons (placedH_mem_clifford q) (isOver_nil _)) disjoint_clifford_tOnly
      have ht1 : tDepth (circuitTdg q) ≤ 1 := circuitTdg_tDepth_le q
      dsimp only [uDag]; omega
    have hd_uFwd (q : Fin (n + 1)) : tDepth (uFwd q) ≤ 1 := by
      have hsplit : uFwd q = [placedH q] ++ [placedT q] ++ [placedH q, placedS q] := rfl
      rw [hsplit]
      have h1 := tDepth_append_le ([placedH q] ++ [placedT q]) [placedH q, placedS q]
      have h2 := tDepth_append_le [placedH q] [placedT q]
      have hh0 : tDepth [placedH q] = 0 :=
        tDepth_eq_zero_of_disjoint (B := cliffordGateSet)
          (isOver_cons (placedH_mem_clifford q) (isOver_nil _)) disjoint_clifford_tOnly
      have hhs0 : tDepth [placedH q, placedS q] = 0 :=
        tDepth_eq_zero_of_disjoint (B := cliffordGateSet)
          (isOver_cons (placedH_mem_clifford q)
            (isOver_cons (placedS_mem_clifford q) (isOver_nil _)))
          disjoint_clifford_tOnly
      have ht1 := tDepth_singleton_le (placedT q)
      omega
    have hd_L1 : tDepth L1 ≤ 1 := by
      refine tDepth_flatten_disjoint _ (by
        rw [List.pairwise_map]
        refine (Finset.nodup_toList S).imp fun {a b} hab g₁ hg₁ g₂ hg₂ i₁ i₂ ↦ ?_
        have hne : a.succ ≠ b.succ := fun h ↦ hab (Fin.succ_injective _ h)
        rw [huDag_wires a.succ hg₁ i₁, huDag_wires b.succ hg₂ i₂]; exact hne)
        (fun C hC ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC; exact hd_uDag j.succ)
    have hd_L2 : tDepth L2 = 0 :=
      tDepth_eq_zero_of_disjoint hL2_over disjoint_clifford_tOnly
    have hd_L3 : tDepth L3 ≤ 1 := by
      refine tDepth_flatten_disjoint _ (by
        rw [List.pairwise_map]
        refine (Finset.nodup_toList S).imp fun {a b} hab g₁ hg₁ g₂ hg₂ i₁ i₂ ↦ ?_
        have hne : a.succ ≠ b.succ := fun h ↦ hab (Fin.succ_injective _ h)
        rw [huFwd_wires a.succ hg₁ i₁, huFwd_wires b.succ hg₂ i₂]; exact hne)
        (fun C hC ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC; exact hd_uFwd j.succ)
    dsimp only [W]
    have a1 := tDepth_append_le (L1 ++ L2) L3
    have a2 := tDepth_append_le L1 L2
    omega
  · -- Count `= S.card + 0 + S.card = 2 * S.card`.
    have hc_flat : ∀ (f : Fin n → Circuit (n + 1)) (c : ℕ),
        (∀ j, tCount (f j) = c) →
        ∀ l : List (Fin n), tCount ((l.map f).flatten) = c * l.length := by
      intro f c hf l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.flatten_cons, tCount_append, hf a, ih, List.length_cons]
        ring
    have hc_uDag (q : Fin (n + 1)) : tCount (uDag q) = 1 := by
      have hs0 : tCount (circuitSdg q) = 0 :=
        tCount_eq_zero_of_disjoint (circuitSdg_isOver q) disjoint_clifford_tOnly
      have hh0 : tCount [placedH q] = 0 :=
        tCount_eq_zero_of_disjoint (B := cliffordGateSet)
          (isOver_cons (placedH_mem_clifford q) (isOver_nil _)) disjoint_clifford_tOnly
      have ht1 : tCount (circuitTdg q) = 1 := circuitTdg_tCount q
      simp only [uDag, tCount_append, hs0, hh0, ht1]
    have hc_uFwd (q : Fin (n + 1)) : tCount (uFwd q) = 1 := by
      classical
      have hnh : ⟨(placedH q).arity, (placedH q).gate⟩ ∉ tOnlySet :=
        Set.disjoint_left.mp disjoint_clifford_tOnly (placedH_mem_clifford q)
      have hns : ⟨(placedS q).arity, (placedS q).gate⟩ ∉ tOnlySet :=
        Set.disjoint_left.mp disjoint_clifford_tOnly (placedS_mem_clifford q)
      simp only [uFwd, tCount_cons, tCount_nil, placedT_mem_tOnly, hnh, hns, ↓reduceIte]
    have hc_L2 : tCount L2 = 0 :=
      tCount_eq_zero_of_disjoint hL2_over disjoint_clifford_tOnly
    dsimp only [W]
    rw [tCount_append, tCount_append, hc_flat _ 1 (fun j ↦ hc_uDag j.succ),
      hc_flat _ 1 (fun j ↦ hc_uFwd j.succ), hc_L2, Finset.length_toList]
    omega

end Papers.arxiv_2512_24982
