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

public import Papers.arxiv_2512_24982.ControlledClifford

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Controlled `T` Layers (Lemma 6)

This module proves **Lemma 6 (`thm:ctrltdepth`)** of `arXiv:2512.24982`: any parallel layer
`T^{\otimes k}` can be controlled in constant `T`-depth and `O(k)` `T`-count using either `k ≥ 4`
targets without ancillas (`tDepth ≤ 336`, `tCount ≤ 106 * k`) or `3` borrowed ancillas
(`tDepth ≤ 144`, `tCount ≤ 106 * k` for arbitrary `k`).

## Main results

- `controlled_phaseT_subset_no_ancilla`: ancilla-free `c(T^{\otimes S})` for `n ≥ 4` with
  `tDepth ≤ 336`, `tCount ≤ 106 * S.card`.
- `controlled_phaseT_layer_depth` (**Lemma 6**, `thm:ctrltdepth`, `k ≥ 4` ancilla-free branch).
- `controlled_phaseT_layer_borrowed` (**Lemma 6**, `thm:ctrltdepth`, `3`-borrowed-ancilla branch).
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Exact 2-qubit `c(S)` and `c(S†)` gadgets (`T`-depth `≤ 2`, `T`-count `3`) -/

private noncomputable def circuitCS {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : Circuit n :=
  [placedCNOT q₀ q₁ h] ++ circuitTdg q₁ ++ [placedCNOT q₀ q₁ h, placedT q₀, placedT q₁]

private noncomputable def circuitCSdg {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : Circuit n :=
  circuitCS q₀ q₁ h ++ circuitCZ q₀ q₁ h

private lemma circuitCS_isOver {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) :
    Circuit.IsOver cliffordTGateSet (circuitCS q₀ q₁ h) := by
  have hCN : Circuit.IsOver cliffordTGateSet [placedCNOT q₀ q₁ h] :=
    isOver_cons (placedCNOT_mem_cliffordT q₀ q₁ h) (isOver_nil _)
  have htail : Circuit.IsOver cliffordTGateSet [placedCNOT q₀ q₁ h, placedT q₀, placedT q₁] :=
    isOver_cons (placedCNOT_mem_cliffordT q₀ q₁ h)
      (isOver_cons (placedT_mem_cliffordT q₀)
        (isOver_cons (placedT_mem_cliffordT q₁) (isOver_nil _)))
  exact isOver_append (isOver_append hCN (circuitTdg_isOver q₁)) htail

private lemma circuitCSdg_isOver {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) :
    Circuit.IsOver cliffordTGateSet (circuitCSdg q₀ q₁ h) :=
  isOver_append (circuitCS_isOver q₀ q₁ h)
    (isOver_mono cliffordGateSet_subset_cliffordT (circuitCZ_isOver q₀ q₁ h))

private lemma circuitCS_tDepth_le {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) :
    tDepth (circuitCS q₀ q₁ h) ≤ 2 := by
  have hCN : gateDepth tOnlySet [placedCNOT q₀ q₁ h] = 0 :=
    gateDepth_eq_zero_of_disjoint
      (isOver_cons (placedCNOT_mem_clifford q₀ q₁ h) (isOver_nil _)) disjoint_clifford_tOnly
  have hTdg : gateDepth tOnlySet (circuitTdg q₁) ≤ 1 := circuitTdg_tDepth_le q₁
  have hTT : gateDepth tOnlySet [placedT q₀, placedT q₁] ≤ 1 := by
    have hdisj : ∀ g₁ ∈ ([placedT q₀] : Circuit n), ∀ g₂ ∈ ([placedT q₁] : Circuit n),
        ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂ := by
      intro g₁ hg₁ g₂ hg₂ i₁ i₂
      simp only [List.mem_singleton] at hg₁ hg₂; subst hg₁; subst hg₂
      rw [placedT_wires_eq, placedT_wires_eq]; exact h
    have h1 := gateDepth_append_disjoint tOnlySet hdisj
    have h2 : gateDepth tOnlySet [placedT q₀] ≤ 1 := gateDepth_singleton_le _ _
    have h3 : gateDepth tOnlySet [placedT q₁] ≤ 1 := gateDepth_singleton_le _ _
    change gateDepth tOnlySet ([placedT q₀] ++ [placedT q₁]) ≤ 1
    omega
  have htail : gateDepth tOnlySet [placedCNOT q₀ q₁ h, placedT q₀, placedT q₁] ≤ 1 := by
    have h1 := gateDepth_append_le tOnlySet [placedCNOT q₀ q₁ h] [placedT q₀, placedT q₁]
    change gateDepth tOnlySet ([placedCNOT q₀ q₁ h] ++ [placedT q₀, placedT q₁]) ≤ 1
    omega
  have a1 := gateDepth_append_le tOnlySet ([placedCNOT q₀ q₁ h] ++ circuitTdg q₁)
    [placedCNOT q₀ q₁ h, placedT q₀, placedT q₁]
  have a2 := gateDepth_append_le tOnlySet [placedCNOT q₀ q₁ h] (circuitTdg q₁)
  change gateDepth tOnlySet (circuitCS q₀ q₁ h) ≤ 2
  dsimp only [circuitCS]; omega

private lemma circuitCSdg_tDepth_le {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) :
    tDepth (circuitCSdg q₀ q₁ h) ≤ 2 := by
  have hCZ : gateDepth tOnlySet (circuitCZ q₀ q₁ h) = 0 :=
    gateDepth_eq_zero_of_disjoint (circuitCZ_isOver q₀ q₁ h) disjoint_clifford_tOnly
  have h1 := gateDepth_append_le tOnlySet (circuitCS q₀ q₁ h) (circuitCZ q₀ q₁ h)
  have hCS : gateDepth tOnlySet (circuitCS q₀ q₁ h) ≤ 2 := circuitCS_tDepth_le q₀ q₁ h
  change gateDepth tOnlySet (circuitCSdg q₀ q₁ h) ≤ 2
  dsimp only [circuitCSdg]; omega

private lemma circuitCS_tCount {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) :
    tCount (circuitCS q₀ q₁ h) = 3 := by
  have hCN : tCount [placedCNOT q₀ q₁ h] = 0 :=
    tCount_eq_zero_of_disjoint
      (isOver_cons (placedCNOT_mem_clifford q₀ q₁ h) (isOver_nil _)) disjoint_clifford_tOnly
  have hTdg : tCount (circuitTdg q₁) = 1 := circuitTdg_tCount q₁
  have hT0 : tCount [placedT q₀] = 1 := tCount_singleton_of_mem (placedT_mem_tOnly q₀)
  have hT1 : tCount [placedT q₁] = 1 := tCount_singleton_of_mem (placedT_mem_tOnly q₁)
  have htail : tCount [placedCNOT q₀ q₁ h, placedT q₀, placedT q₁] = 2 := by
    change tCount ([placedCNOT q₀ q₁ h] ++ [placedT q₀] ++ [placedT q₁]) = 2
    simp only [tCount_append, hCN, hT0, hT1]
  simp only [circuitCS, tCount_append, hCN, hTdg, htail]

private lemma circuitCSdg_tCount {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) :
    tCount (circuitCSdg q₀ q₁ h) = 3 := by
  have hCZ : tCount (circuitCZ q₀ q₁ h) = 0 :=
    tCount_eq_zero_of_disjoint (circuitCZ_isOver q₀ q₁ h) disjoint_clifford_tOnly
  simp only [circuitCSdg, tCount_append, hCZ]
  exact circuitCS_tCount q₀ q₁ h

private lemma circuitCS_matrix_apply {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁)
    (y x : Fin n → Bool) :
    ((circuitCS q₀ q₁ h).matrix : Matrix _ _ ℂ) y x =
      if y = x then (if x q₀ && x q₁ then Complex.I else 1) else 0 := by
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  let ωi : ℂ := Complex.exp (-(Complex.I * Real.pi / 4))
  have hω_inv : ω * ωi = 1 := by
    simp only [ω, ωi, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hω2 : ω * ω = Complex.I := by
    rw [← sq]
    change Complex.exp (Complex.I * Real.pi / 4) ^ 2 = Complex.I
    rw [← Complex.exp_nat_mul]
    have hpi : (2 : ℕ) * (Complex.I * Real.pi / 4) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_div_two_mul_I]
  let f : (Fin n → Bool) → Fin n → Bool := fun z ↦ Function.update z q₁ (z q₁ ^^ z q₀)
  have hf_inv : ∀ z, f (f z) = z := fun z ↦ by
    funext i; by_cases hi : i = q₁
    · subst hi; simp [f, Function.update_self, Function.update_of_ne h]
    · simp [f, Function.update_of_ne hi]
  have h12 : ∀ a b : Fin n → Bool,
      ((Circuit.matrix ([placedCNOT q₀ q₁ h] ++ circuitTdg q₁)) : Matrix _ _ ℂ) a b =
        if a = f b then (if f b q₁ then ωi else 1) else 0 := fun a b ↦ by
    rw [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul,
      Matrix.mul_apply, Finset.sum_eq_single (f b)]
    · rw [circuitTdg_matrix_apply, placedCNOT_matrix_apply, ite_eq_left rfl, mul_one]
    · intro z _ hz; rw [placedCNOT_matrix_apply, ite_eq_right hz, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h3 : ∀ a b : Fin n → Bool,
      ((Circuit.matrix [placedCNOT q₀ q₁ h, placedT q₀, placedT q₁]) : Matrix _ _ ℂ) a b =
        if a = f b then (if f b q₁ then ω else 1) * (if f b q₀ then ω else 1) else 0 := fun a b ↦ by
    have hTT : ∀ u v : Fin n → Bool,
        ((Circuit.matrix [placedT q₀, placedT q₁]) : Matrix _ _ ℂ) u v =
          if u = v then (if v q₁ then ω else 1) * (if v q₀ then ω else 1) else 0 := fun u v ↦ by
      simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul]
      exact diag_mul_diag _ _ _ _ (placedT_matrix_apply q₁) (placedT_matrix_apply q₀) u v
    have hcn_mat : Circuit.matrix [placedCNOT q₀ q₁ h] = (placedCNOT q₀ q₁ h).matrix := by
      simp
    change ((Circuit.matrix ([placedCNOT q₀ q₁ h] ++ [placedT q₀, placedT q₁])) :
      Matrix _ _ ℂ) a b = _
    rw [Circuit.matrix_append, hcn_mat, Submonoid.coe_mul,
      Matrix.mul_apply, Finset.sum_eq_single (f b)]
    · rw [hTT, placedCNOT_matrix_apply, ite_eq_left rfl, mul_one]
    · intro z _ hz; rw [placedCNOT_matrix_apply, ite_eq_right hz, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [circuitCS, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply,
    Finset.sum_eq_single (f x)]
  · rw [h3, h12, ite_eq_left rfl, hf_inv x]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, f, Function.update_self]
      cases y q₀ <;> cases y q₁ <;> simp [hω_inv, hω2, mul_comm]
    · simp [hyx]
  · intro z _ hz; rw [h12, ite_eq_right hz, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma circuitCSdg_matrix_apply {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁)
    (y x : Fin n → Bool) :
    ((circuitCSdg q₀ q₁ h).matrix : Matrix _ _ ℂ) y x =
      if y = x then (if x q₀ && x q₁ then -Complex.I else 1) else 0 := by
  have hcz : ∀ a b : Fin n → Bool,
      ((circuitCZ q₀ q₁ h).matrix : Matrix _ _ ℂ) a b =
        if a = b then (if b q₀ && b q₁ then (-1 : ℂ) else 1) else 0 := fun a b ↦ by
    rw [circuitCZ_matrix, place_apply, czGate_apply]
    by_cases hab : a = b
    · subst hab; simp [Function.comp_apply, wire2_zero, wire2_one]
    · rw [ite_eq_right hab]
      by_cases hoff : ∀ j : Fin n, (¬∃ i : Fin 2, wire2 q₀ q₁ h i = j) → a j = b j
      · rw [ite_eq_left hoff]
        have hne : a ∘ wire2 q₀ q₁ h ≠ b ∘ wire2 q₀ q₁ h := by
          intro heq; apply hab; funext j
          by_cases h0 : j = q₀
          · subst h0; simpa [wire2_zero] using congrFun heq 0
          · by_cases h1 : j = q₁
            · subst h1; simpa [wire2_one] using congrFun heq 1
            · have hnot : ¬∃ i : Fin 2, wire2 q₀ q₁ h i = j := by
                rintro ⟨i, hi⟩; fin_cases i
                · exact h0 (by simpa [wire2_zero] using hi.symm)
                · exact h1 (by simpa [wire2_one] using hi.symm)
              exact hoff j hnot
        rw [ite_eq_right hne]
      · rw [ite_eq_right hoff]
  rw [circuitCSdg, Circuit.matrix_append, Submonoid.coe_mul,
    diag_mul_diag _ _ _ _ hcz (circuitCS_matrix_apply q₀ q₁ h)]
  by_cases hyx : y = x
  · subst hyx; cases y q₀ <;> cases y q₁ <;> simp
  · simp [hyx]

private lemma circuitCCZ_matrix_apply {n : ℕ} (c₁ c₂ c₃ : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) (y x : Fin n → Bool) :
    ((circuitCCZ c₁ c₂ c₃ h₁₂ h₁₃ h₂₃).matrix : Matrix _ _ ℂ) y x =
      if y = x then (if x c₁ && x c₂ && x c₃ then (-1 : ℂ) else 1) else 0 := by
  have hw0 : wire3 c₁ c₂ c₃ h₁₂ h₁₃ h₂₃ 0 = c₁ := rfl
  have hw1 : wire3 c₁ c₂ c₃ h₁₂ h₁₃ h₂₃ 1 = c₂ := rfl
  have hw2 : wire3 c₁ c₂ c₃ h₁₂ h₁₃ h₂₃ 2 = c₃ := rfl
  rw [circuitCCZ_matrix, place_apply, cczGate_apply]
  by_cases hyx : y = x
  · subst hyx; simp [Function.comp_apply, hw0, hw1, hw2]
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ j : Fin n, (¬∃ i : Fin 3, wire3 c₁ c₂ c₃ h₁₂ h₁₃ h₂₃ i = j) → y j = x j
    · rw [ite_eq_left hoff]
      have hne : y ∘ wire3 c₁ c₂ c₃ h₁₂ h₁₃ h₂₃ ≠ x ∘ wire3 c₁ c₂ c₃ h₁₂ h₁₃ h₂₃ := by
        intro heq; apply hyx; funext j
        by_cases h0 : j = c₁
        · subst h0; simpa [hw0] using congrFun heq 0
        · by_cases h1 : j = c₂
          · subst h1; simpa [hw1] using congrFun heq 1
          · by_cases h2 : j = c₃
            · subst h2; simpa [hw2] using congrFun heq 2
            · have hnot : ¬∃ i : Fin 3, wire3 c₁ c₂ c₃ h₁₂ h₁₃ h₂₃ i = j := by
                rintro ⟨i, hi⟩; fin_cases i
                · exact h0 (by simpa [hw0] using hi.symm)
                · exact h1 (by simpa [hw1] using hi.symm)
                · exact h2 (by simpa [hw2] using hi.symm)
              exact hoff j hnot
      rw [ite_eq_right hne]
    · rw [ite_eq_right hoff]

private lemma circuitToffoli_matrix_apply {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (y x : Fin n → Bool) :
    ((circuitToffoli c₁ c₂ t h₁₂ h₁t h₂t).matrix : Matrix _ _ ℂ) y x =
      if y = Function.update x t (x t ^^ (x c₁ && x c₂)) then 1 else 0 := by
  rw [circuitToffoli_matrix]
  exact placedToffoli_matrix_apply c₁ c₂ t h₁₂ h₁t h₂t y x

/-! ### Exact 26-stage 3-borrowed-ancilla `c(T)` construction (`T`-depth `≤ 48`, `T`-count `106`) -/

/-- One stage `s : Fin 26` of the 3-borrowed-ancilla `c(T)` construction on shared control `c` and
4-qubit block `b : Fin 4 ↪ Fin N` (`b 0 = t`, `b 1 = a₁`, `b 2 = a₂`, `b 3 = a₃`, `c ∉ range b`).
Notice that every stage touching `c` is a single `CNOT(c, b r)`! -/
private noncomputable def ctStage {N : ℕ} (c : Fin N) (b : Fin 4 ↪ Fin N)
    (hc : ∀ i, b i ≠ c) (s : Fin 26) : Circuit N :=
  have h01 : b 0 ≠ b 1 := b.injective.ne (by decide)
  have h02 : b 0 ≠ b 2 := b.injective.ne (by decide)
  have h03 : b 0 ≠ b 3 := b.injective.ne (by decide)
  have h12 : b 1 ≠ b 2 := b.injective.ne (by decide)
  have h13 : b 1 ≠ b 3 := b.injective.ne (by decide)
  have h23 : b 2 ≠ b 3 := b.injective.ne (by decide)
  match s.1 with
  -- Step 1: phase `c*t - 2*a₁*c*t (mod 8)`
  | 0 | 2 | 4 | 6 => circuitToffoli (b 2) (b 0) (b 1) h02.symm h12.symm h01
  | 1 | 5 => [placedCNOT c (b 2) (hc 2).symm]
  | 3 => [placedT (b 1)]
  | 7 => circuitTdg (b 1)
  -- Step 2: phase `+ 2*a₁*c*t - 4*a₁*a₂*c*t (mod 8)`
  | 8 | 10 | 12 | 14 => circuitToffoli (b 3) (b 1) (b 2) h13.symm h23.symm h12
  | 9 | 13 => [placedCNOT c (b 3) (hc 3).symm]
  | 11 => circuitCS (b 2) (b 0) h02.symm
  | 15 => circuitCSdg (b 2) (b 0) h02.symm
  -- Step 3: phase `+ 4*a₁*a₂*c*t (mod 8)`
  | 16 | 21 => circuitToffoli (b 1) (b 2) (b 3) h12 h13 h23
  | 17 | 19 | 22 | 24 => circuitCCZ (b 1) (b 0) (b 3) h01.symm h13 h03
  | _ => [placedCNOT c (b 1) (hc 1).symm]

private def ctStageIsCNOT (s : Fin 26) : Bool :=
  match s.1 with
  | 1 | 5 | 9 | 13 | 18 | 20 | 23 | 25 => true
  | _ => false

private def ctStageDepthBound (s : Fin 26) : ℕ :=
  match s.1 with
  | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 17 | 19 | 21 | 22 | 24 => 3
  | 11 | 15 => 2
  | 3 | 7 => 1
  | _ => 0

private def ctStageCountBound (s : Fin 26) : ℕ :=
  match s.1 with
  | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 17 | 19 | 21 | 22 | 24 => 7
  | 11 | 15 => 3
  | 3 | 7 => 1
  | _ => 0

private lemma sum_ctStageDepthBound : (∑ s : Fin 26, ctStageDepthBound s) = 48 := by decide

private lemma sum_ctStageCountBound : (∑ s : Fin 26, ctStageCountBound s) = 106 := by decide

private lemma ctStage_isOver {N : ℕ} (c : Fin N) (b : Fin 4 ↪ Fin N)
    (hc : ∀ i, b i ≠ c) (s : Fin 26) :
    Circuit.IsOver cliffordTGateSet (ctStage c b hc s) := by
  fin_cases s <;> simp only [ctStage]
  all_goals
    first
    | exact circuitToffoli_isOver _ _ _ _ _ _
    | exact circuitCCZ_isOver _ _ _ _ _ _
    | exact circuitCS_isOver _ _ _
    | exact circuitCSdg_isOver _ _ _
    | exact circuitTdg_isOver _
    | exact isOver_cons (placedCNOT_mem_cliffordT _ _ _) (isOver_nil _)
    | exact isOver_cons (placedT_mem_cliffordT _) (isOver_nil _)

private lemma ctStage_isClifford_of_isCNOT {N : ℕ} (c : Fin N) (b : Fin 4 ↪ Fin N)
    (hc : ∀ i, b i ≠ c) {s : Fin 26} (hs : ctStageIsCNOT s = true) :
    Circuit.IsOver cliffordGateSet (ctStage c b hc s) := by
  fin_cases s <;> simp only [ctStageIsCNOT] at hs <;> try contradiction
  all_goals exact isOver_cons (placedCNOT_mem_clifford _ _ _) (isOver_nil _)

private lemma ctStage_tDepth_le {N : ℕ} (c : Fin N) (b : Fin 4 ↪ Fin N)
    (hc : ∀ i, b i ≠ c) (s : Fin 26) :
    tDepth (ctStage c b hc s) ≤ ctStageDepthBound s := by
  fin_cases s <;> simp only [ctStage, ctStageDepthBound]
  all_goals
    first
    | exact circuitToffoli_tDepth_le _ _ _ _ _ _
    | exact circuitCCZ_tDepth_le _ _ _ _ _ _
    | exact circuitCS_tDepth_le _ _ _
    | exact circuitCSdg_tDepth_le _ _ _
    | exact circuitTdg_tDepth_le _
    | exact gateDepth_singleton_le _ _
    | exact le_of_eq (gateDepth_eq_zero_of_disjoint
        (isOver_cons (placedCNOT_mem_clifford _ _ _) (isOver_nil _))
        disjoint_clifford_tOnly)

private lemma ctStage_tCount_le {N : ℕ} (c : Fin N) (b : Fin 4 ↪ Fin N)
    (hc : ∀ i, b i ≠ c) (s : Fin 26) :
    tCount (ctStage c b hc s) ≤ ctStageCountBound s := by
  fin_cases s <;> simp only [ctStage, ctStageCountBound]
  all_goals
    first
    | exact le_of_eq (circuitToffoli_tCount _ _ _ _ _ _)
    | exact le_of_eq (circuitCCZ_tCount _ _ _ _ _ _)
    | exact le_of_eq (circuitCS_tCount _ _ _)
    | exact le_of_eq (circuitCSdg_tCount _ _ _)
    | exact le_of_eq (circuitTdg_tCount _)
    | exact le_of_eq (tCount_singleton_of_mem (placedT_mem_tOnly _))
    | exact le_of_eq (tCount_eq_zero_of_disjoint
        (isOver_cons (placedCNOT_mem_clifford _ _ _) (isOver_nil _))
        disjoint_clifford_tOnly)

private lemma ctStage_wires_mem_block {N : ℕ} (c : Fin N) (b : Fin 4 ↪ Fin N)
    (hc : ∀ i, b i ≠ c) {s : Fin 26} (hs : ctStageIsCNOT s = false)
    {g : PlacedGate N} (hg : g ∈ ctStage c b hc s) (i : Fin g.arity) :
    ∃ j : Fin 4, g.wires i = b j := by
  have hmem_Tdg : ∀ (q : Fin N) (g' : PlacedGate N), g' ∈ circuitTdg q →
      ∀ k, g'.wires k = q := fun q _ hg' k ↦ circuitTdg_wires_eq q hg' k
  have hmem_CZ : ∀ (u v : Fin N) (huv : u ≠ v) (g' : PlacedGate N), g' ∈ circuitCZ u v huv →
      ∀ k, g'.wires k = u ∨ g'.wires k = v := fun u v huv _ hg' k ↦
    circuitCZ_wires_mem u v huv hg' k
  have hmem_CS : ∀ (u v : Fin N) (huv : u ≠ v) (g' : PlacedGate N), g' ∈ circuitCS u v huv →
      ∀ k, g'.wires k = u ∨ g'.wires k = v := fun u v huv g' hg' k ↦ by
    simp only [circuitCS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with (rfl | htd) | (rfl | rfl | rfl)
    · change wire2 u v huv k = u ∨ wire2 u v huv k = v
      fin_cases k
      · left; change wire2 u v huv 0 = u; exact wire2_zero u v huv
      · right; change wire2 u v huv 1 = v; exact wire2_one u v huv
    · right; exact hmem_Tdg v g' htd k
    · change wire2 u v huv k = u ∨ wire2 u v huv k = v
      fin_cases k
      · left; change wire2 u v huv 0 = u; exact wire2_zero u v huv
      · right; change wire2 u v huv 1 = v; exact wire2_one u v huv
    · left; change wire1 u k = u; rw [Fin.eq_zero k, wire1_apply]
    · right; change wire1 v k = v; rw [Fin.eq_zero k, wire1_apply]
  fin_cases s <;> simp only [ctStageIsCNOT] at hs <;> try contradiction
  all_goals simp only [ctStage] at hg
  all_goals
    first
    | (rcases circuitToffoli_wires_mem _ _ _ _ _ _ hg i with h | h | h <;> exact ⟨_, h⟩)
    | (rcases circuitCCZ_wires_mem _ _ _ _ _ _ hg i with h | h | h <;> exact ⟨_, h⟩)
    | (rcases hmem_CS _ _ _ g hg i with h | h <;> exact ⟨_, h⟩)
    | (simp only [circuitCSdg, List.mem_append] at hg
       rcases hg with h1 | h2
       · rcases hmem_CS _ _ _ g h1 i with h | h <;> exact ⟨_, h⟩
       · rcases hmem_CZ _ _ _ g h2 i with h | h <;> exact ⟨_, h⟩)
    | exact ⟨1, hmem_Tdg _ g hg i⟩
    | (simp only [List.mem_singleton] at hg; subst hg
       exact ⟨1, by change wire1 (b 1) i = b 1; rw [Fin.eq_zero i, wire1_apply]⟩)

private lemma ctStage_eq_cnot_of_isCNOT {N : ℕ} (c : Fin N) (b : Fin 4 ↪ Fin N)
    (hc : ∀ i, b i ≠ c) {s : Fin 26} (hs : ctStageIsCNOT s = true) :
    ∃ j : Fin 4, ctStage c b hc s = [placedCNOT c (b j) (hc j).symm] := by
  fin_cases s <;> simp only [ctStageIsCNOT] at hs <;> try contradiction
  all_goals exact ⟨_, rfl⟩

private lemma ctStage_commute_of_disjoint {N : ℕ} (c : Fin N)
    (b₁ b₂ : Fin 4 ↪ Fin N) (hc₁ : ∀ i, b₁ i ≠ c) (hc₂ : ∀ i, b₂ i ≠ c)
    (hdisj : ∀ i j, b₁ i ≠ b₂ j) (s₁ s₂ : Fin 26) :
    (ctStage c b₁ hc₁ s₁).matrix * (ctStage c b₂ hc₂ s₂).matrix =
      (ctStage c b₂ hc₂ s₂).matrix * (ctStage c b₁ hc₁ s₁).matrix := by
  have hgate_comm : ∀ g₁ ∈ ctStage c b₁ hc₁ s₁, ∀ g₂ ∈ ctStage c b₂ hc₂ s₂,
      g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
    intro g₁ hg₁ g₂ hg₂
    cases hs1 : ctStageIsCNOT s₁
    · apply PlacedGate.commute_of_disjoint
      intro i₁ i₂ heq
      obtain ⟨j₁, hj₁⟩ := ctStage_wires_mem_block c b₁ hc₁ hs1 hg₁ i₁
      rw [hj₁] at heq
      cases hs2 : ctStageIsCNOT s₂
      · obtain ⟨j₂, hj₂⟩ := ctStage_wires_mem_block c b₂ hc₂ hs2 hg₂ i₂
        exact hdisj j₁ j₂ (heq.trans hj₂)
      · obtain ⟨j₂, hj₂⟩ := ctStage_eq_cnot_of_isCNOT c b₂ hc₂ hs2
        rw [hj₂, List.mem_singleton] at hg₂; subst hg₂
        fin_cases i₂
        · exact hc₁ j₁ (heq.trans (wire2_zero c (b₂ j₂) (hc₂ j₂).symm))
        · exact hdisj j₁ j₂ (heq.trans (wire2_one c (b₂ j₂) (hc₂ j₂).symm))
    · obtain ⟨j₁, hj₁⟩ := ctStage_eq_cnot_of_isCNOT c b₁ hc₁ hs1
      rw [hj₁, List.mem_singleton] at hg₁; subst hg₁
      cases hs2 : ctStageIsCNOT s₂
      · apply PlacedGate.commute_of_disjoint
        intro i₁ i₂ heq
        obtain ⟨j₂, hj₂⟩ := ctStage_wires_mem_block c b₂ hc₂ hs2 hg₂ i₂
        rw [hj₂] at heq
        fin_cases i₁
        · exact (hc₂ j₂).symm ((wire2_zero c (b₁ j₁) (hc₁ j₁).symm).symm.trans heq)
        · exact hdisj j₁ j₂ ((wire2_one c (b₁ j₁) (hc₁ j₁).symm).symm.trans heq)
      · obtain ⟨j₂, hj₂⟩ := ctStage_eq_cnot_of_isCNOT c b₂ hc₂ hs2
        rw [hj₂, List.mem_singleton] at hg₂; subst hg₂
        exact placedCNOT_commute_same_ctrl c (b₁ j₁) (b₂ j₂) (hc₁ j₁).symm (hc₂ j₂).symm
          (hdisj j₁ j₂)
  have hcomm_circ : ∀ (C₁ C₂ : Circuit N),
      (∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix) →
      Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
    intro C₁; induction C₁ with
    | nil => intro C₂ _; simp
    | cons g₁ C₁ ih =>
      intro C₂ h
      have hcomm1 : ∀ (L : Circuit N),
          (∀ g₂ ∈ L, g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix) →
          g₁.matrix * Circuit.matrix L = Circuit.matrix L * g₁.matrix := by
        intro L; induction L with
        | nil => intro _; simp
        | cons g₂ L ihL =>
          intro hL
          simp only [Circuit.matrix_cons]
          calc g₁.matrix * (Circuit.matrix L * g₂.matrix)
              = (g₁.matrix * Circuit.matrix L) * g₂.matrix := (mul_assoc _ _ _).symm
            _ = (Circuit.matrix L * g₁.matrix) * g₂.matrix := by
                rw [ihL (fun g hg ↦ hL g (List.mem_cons_of_mem _ hg))]
            _ = Circuit.matrix L * (g₁.matrix * g₂.matrix) := mul_assoc _ _ _
            _ = Circuit.matrix L * (g₂.matrix * g₁.matrix) := by rw [hL g₂ List.mem_cons_self]
            _ = (Circuit.matrix L * g₂.matrix) * g₁.matrix := (mul_assoc _ _ _).symm
      rw [Circuit.matrix_cons]
      calc (Circuit.matrix C₁ * g₁.matrix) * Circuit.matrix C₂
          = Circuit.matrix C₁ * (g₁.matrix * Circuit.matrix C₂) := mul_assoc _ _ _
        _ = Circuit.matrix C₁ * (Circuit.matrix C₂ * g₁.matrix) := by
            rw [hcomm1 C₂ (fun g₂ hg₂ ↦ h g₁ List.mem_cons_self g₂ hg₂)]
        _ = (Circuit.matrix C₁ * Circuit.matrix C₂) * g₁.matrix := (mul_assoc _ _ _).symm
        _ = (Circuit.matrix C₂ * Circuit.matrix C₁) * g₁.matrix := by
            rw [ih C₂ (fun g' hg' g₂ hg₂ ↦ h g' (List.mem_cons_of_mem _ hg') g₂ hg₂)]
        _ = Circuit.matrix C₂ * (Circuit.matrix C₁ * g₁.matrix) := mul_assoc _ _ _
  exact hcomm_circ _ _ hgate_comm

/-- Matrix correctness of the 26-stage 3-borrowed-ancilla `c(T)` circuit on a single block `b`:
it is diagonal and multiplies basis state `|x⟩` by `exp(i π / 4)` iff `x c = true ∧ x (b 0) = true`,
leaving all 3 borrowed ancillas `b 1, b 2, b 3` completely restored! -/
private lemma singleCT_matrix_apply {N : ℕ} (c : Fin N) (b : Fin 4 ↪ Fin N)
    (hc : ∀ i, b i ≠ c) (y x : Fin N → Bool) :
    ((Circuit.matrix (((List.finRange 26).map (ctStage c b hc)).flatten)) : Matrix _ _ ℂ) y x =
      if y = x then
        if x c && x (b 0) then Complex.exp (Complex.I * Real.pi / 4) else 1
      else 0 := by
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  let ωi : ℂ := Complex.exp (-(Complex.I * Real.pi / 4))
  have hω_inv : ω * ωi = 1 := by
    simp only [ω, ωi, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hω2 : ω * ω = Complex.I := by
    rw [← sq]
    change Complex.exp (Complex.I * Real.pi / 4) ^ 2 = Complex.I
    rw [← Complex.exp_nat_mul]
    have hpi : (2 : ℕ) * (Complex.I * Real.pi / 4) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_div_two_mul_I]
  have h01 : b 0 ≠ b 1 := b.injective.ne (by decide)
  have h02 : b 0 ≠ b 2 := b.injective.ne (by decide)
  have h03 : b 0 ≠ b 3 := b.injective.ne (by decide)
  have h12 : b 1 ≠ b 2 := b.injective.ne (by decide)
  have h13 : b 1 ≠ b 3 := b.injective.ne (by decide)
  have h23 : b 2 ≠ b 3 := b.injective.ne (by decide)
  -- Helper: conjugation `A · D · A` for an involutive permutation circuit `A` and diagonal `D`!
  have hconj_diag : ∀ (A D : Circuit N) (f : (Fin N → Bool) → Fin N → Bool)
      (φ : (Fin N → Bool) → ℂ),
      (∀ z, f (f z) = z) →
      (∀ u v, (A.matrix : Matrix _ _ ℂ) u v = if u = f v then 1 else 0) →
      (∀ u v, (D.matrix : Matrix _ _ ℂ) u v = if u = v then φ v else 0) →
      ∀ u v, ((Circuit.matrix (A ++ D ++ A)) : Matrix _ _ ℂ) u v =
        if u = v then φ (f v) else 0 := by
    intro A D f φ hf hA hD u v
    rw [Circuit.matrix_append, Circuit.matrix_append, Submonoid.coe_mul, Submonoid.coe_mul,
      Matrix.mul_apply, Finset.sum_eq_single (f v)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (f v)]
      · rw [hA, hD, hA, hf v, ite_eq_left rfl, ite_eq_left rfl, mul_one]
        by_cases huv : u = v <;> simp [huv]
      · intro w _ hw; rw [hA, ite_eq_right hw, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro w _ hw
      rw [Matrix.mul_apply]
      have h0 : ∑ z : Fin N → Bool, (D.matrix : Matrix _ _ ℂ) w z *
          (A.matrix : Matrix _ _ ℂ) z v = 0 := by
        rw [Finset.sum_eq_single (f v)]
        · rw [hD, ite_eq_right hw, zero_mul]
        · intro z _ hz; rw [hA, ite_eq_right hz, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h0, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Step 1: stages 0..7.
  let A1 : Circuit N := ctStage c b hc 0 ++ ctStage c b hc 1 ++ ctStage c b hc 2
  let f1 : (Fin N → Bool) → Fin N → Bool := fun z ↦
    Function.update (Function.update z (b 2) (z (b 2) ^^ z c)) (b 1)
      (z (b 1) ^^ (z c && z (b 0)))
  have hf1_inv : ∀ z, f1 (f1 z) = z := fun z ↦ by
    funext q
    by_cases hq1 : q = b 1
    · subst hq1
      simp [f1, Function.update_self, Function.update_of_ne (hc 1).symm,
        Function.update_of_ne (hc 2).symm]
    · by_cases hq2 : q = b 2
      · subst hq2
        simp [f1, Function.update_self, Function.update_of_ne (hc 1).symm,
          Function.update_of_ne (hc 2).symm]
      · simp [f1, Function.update_of_ne hq1, Function.update_of_ne hq2]
  have hA1_mat : ∀ u v : Fin N → Bool, (A1.matrix : Matrix _ _ ℂ) u v =
      if u = f1 v then 1 else 0 := fun u v ↦ by
    have hs0 : ctStage c b hc 0 = circuitToffoli (b 2) (b 0) (b 1) h02.symm h12.symm h01 := rfl
    have hs1 : ctStage c b hc 1 = [placedCNOT c (b 2) (hc 2).symm] := rfl
    have hs2 : ctStage c b hc 2 = circuitToffoli (b 2) (b 0) (b 1) h02.symm h12.symm h01 := rfl
    have hA1_eq : A1.matrix = (circuitToffoli (b 2) (b 0) (b 1) h02.symm h12.symm h01).matrix *
        ((placedCNOT c (b 2) (hc 2).symm).matrix *
          (circuitToffoli (b 2) (b 0) (b 1) h02.symm h12.symm h01).matrix) := by
      simp only [A1, hs0, hs1, hs2, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
        one_mul]
    rw [hA1_eq, Submonoid.coe_mul, Submonoid.coe_mul]
    rw [perm_mul_perm _ _ _ _
      (circuitToffoli_matrix_apply (b 2) (b 0) (b 1) h02.symm h12.symm h01)
      (perm_mul_perm _ _ _ _ (placedCNOT_matrix_apply c (b 2) (hc 2).symm)
        (circuitToffoli_matrix_apply (b 2) (b 0) (b 1) h02.symm h12.symm h01))]
    refine if_congr (iff_of_eq (congrArg (u = ·) (funext fun q ↦ ?_))) rfl rfl
    by_cases hq1 : q = b 1
    · subst hq1
      simp only [f1, Function.update_self, Function.update_of_ne h12,
        Function.update_of_ne h01, Function.update_of_ne h02, Function.update_of_ne h12.symm,
        Function.update_of_ne (hc 1).symm]
      cases v (b 1) <;> cases v (b 2) <;> cases v (b 0) <;> cases v c <;> rfl
    · by_cases hq2 : q = b 2
      · subst hq2
        simp [f1, Function.update_self, Function.update_of_ne (hc 1).symm]
      · simp [f1, Function.update_of_ne hq1, Function.update_of_ne hq2]
  let S1 : Circuit N := A1 ++ ctStage c b hc 3 ++ A1 ++ ctStage c b hc 7
  have hS1_mat : ∀ u v : Fin N → Bool, (S1.matrix : Matrix _ _ ℂ) u v =
      if u = v then
        (if v (b 1) then ωi else 1) * (if v (b 1) ^^ (v c && v (b 0)) then ω else 1)
      else 0 := fun u v ↦ by
    have hD1 : ∀ u' v' : Fin N → Bool, ((ctStage c b hc 3).matrix : Matrix _ _ ℂ) u' v' =
        if u' = v' then (if v' (b 1) then ω else 1) else 0 := fun u' v' ↦ by
      simpa [ctStage, Circuit.matrix_cons, Circuit.matrix_nil, one_mul] using
        placedT_matrix_apply (b 1) u' v'
    have hD1' : ∀ u' v' : Fin N → Bool, ((ctStage c b hc 7).matrix : Matrix _ _ ℂ) u' v' =
        if u' = v' then (if v' (b 1) then ωi else 1) else 0 := fun u' v' ↦
      circuitTdg_matrix_apply (b 1) u' v'
    rw [Circuit.matrix_append, Submonoid.coe_mul,
      diag_mul_diag _ _ _ _ hD1' (hconj_diag A1 (ctStage c b hc 3) f1 _ hf1_inv hA1_mat hD1)]
    by_cases huv : u = v
    · subst huv; simp [f1, Function.update_self]
    · simp [huv]
  -- Step 2: stages 8..15.
  let A2 : Circuit N := ctStage c b hc 8 ++ ctStage c b hc 9 ++ ctStage c b hc 10
  let f2 : (Fin N → Bool) → Fin N → Bool := fun z ↦
    Function.update (Function.update z (b 3) (z (b 3) ^^ z c)) (b 2)
      (z (b 2) ^^ (z c && z (b 1)))
  have hf2_inv : ∀ z, f2 (f2 z) = z := fun z ↦ by
    funext q
    by_cases hq2 : q = b 2
    · subst hq2
      simp [f2, Function.update_self, Function.update_of_ne (hc 2).symm,
        Function.update_of_ne (hc 3).symm]
    · by_cases hq3 : q = b 3
      · subst hq3
        simp [f2, Function.update_self, Function.update_of_ne (hc 2).symm,
          Function.update_of_ne (hc 3).symm]
      · simp [f2, Function.update_of_ne hq2, Function.update_of_ne hq3]
  have hA2_mat : ∀ u v : Fin N → Bool, (A2.matrix : Matrix _ _ ℂ) u v =
      if u = f2 v then 1 else 0 := fun u v ↦ by
    have hs8 : ctStage c b hc 8 = circuitToffoli (b 3) (b 1) (b 2) h13.symm h23.symm h12 := rfl
    have hs9 : ctStage c b hc 9 = [placedCNOT c (b 3) (hc 3).symm] := rfl
    have hs10 : ctStage c b hc 10 = circuitToffoli (b 3) (b 1) (b 2) h13.symm h23.symm h12 := rfl
    have hA2_eq : A2.matrix = (circuitToffoli (b 3) (b 1) (b 2) h13.symm h23.symm h12).matrix *
        ((placedCNOT c (b 3) (hc 3).symm).matrix *
          (circuitToffoli (b 3) (b 1) (b 2) h13.symm h23.symm h12).matrix) := by
      simp only [A2, hs8, hs9, hs10, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
        one_mul]
    rw [hA2_eq, Submonoid.coe_mul, Submonoid.coe_mul]
    rw [perm_mul_perm _ _ _ _
      (circuitToffoli_matrix_apply (b 3) (b 1) (b 2) h13.symm h23.symm h12)
      (perm_mul_perm _ _ _ _ (placedCNOT_matrix_apply c (b 3) (hc 3).symm)
        (circuitToffoli_matrix_apply (b 3) (b 1) (b 2) h13.symm h23.symm h12))]
    refine if_congr (iff_of_eq (congrArg (u = ·) (funext fun q ↦ ?_))) rfl rfl
    by_cases hq2 : q = b 2
    · subst hq2
      simp only [f2, Function.update_self, Function.update_of_ne h23,
        Function.update_of_ne h12, Function.update_of_ne h13, Function.update_of_ne h23.symm,
        Function.update_of_ne (hc 2).symm]
      cases v (b 2) <;> cases v (b 3) <;> cases v (b 1) <;> cases v c <;> rfl
    · by_cases hq3 : q = b 3
      · subst hq3
        simp [f2, Function.update_self, Function.update_of_ne (hc 2).symm]
      · simp [f2, Function.update_of_ne hq2, Function.update_of_ne hq3]
  let S2 : Circuit N := A2 ++ ctStage c b hc 11 ++ A2 ++ ctStage c b hc 15
  have hS2_mat : ∀ u v : Fin N → Bool, (S2.matrix : Matrix _ _ ℂ) u v =
      if u = v then
        (if v (b 2) && v (b 0) then -Complex.I else 1) *
          (if (v (b 2) ^^ (v c && v (b 1))) && v (b 0) then Complex.I else 1)
      else 0 := fun u v ↦ by
    have hD2 : ∀ u' v' : Fin N → Bool, ((ctStage c b hc 11).matrix : Matrix _ _ ℂ) u' v' =
        if u' = v' then (if v' (b 2) && v' (b 0) then Complex.I else 1) else 0 := fun u' v' ↦
      circuitCS_matrix_apply (b 2) (b 0) h02.symm u' v'
    have hD2' : ∀ u' v' : Fin N → Bool, ((ctStage c b hc 15).matrix : Matrix _ _ ℂ) u' v' =
        if u' = v' then (if v' (b 2) && v' (b 0) then -Complex.I else 1) else 0 := fun u' v' ↦
      circuitCSdg_matrix_apply (b 2) (b 0) h02.symm u' v'
    rw [Circuit.matrix_append, Submonoid.coe_mul,
      diag_mul_diag _ _ _ _ hD2' (hconj_diag A2 (ctStage c b hc 11) f2 _ hf2_inv hA2_mat hD2)]
    by_cases huv : u = v
    · subst huv
      simp [f2, Function.update_self]
    · simp [huv]
  -- Step 3: stages 16..25.
  let Q3 : Circuit N :=
    ctStage c b hc 17 ++ ctStage c b hc 18 ++ ctStage c b hc 19 ++ ctStage c b hc 20
  have hQ3_mat : ∀ u v : Fin N → Bool, (Q3.matrix : Matrix _ _ ℂ) u v =
      if u = v then (if v c && v (b 0) && v (b 3) then (-1 : ℂ) else 1) else 0 := fun u v ↦ by
    let fCN : (Fin N → Bool) → Fin N → Bool := fun z ↦ Function.update z (b 1) (z (b 1) ^^ z c)
    have hfCN : ∀ z, fCN (fCN z) = z := fun z ↦ by
      funext q; by_cases hq : q = b 1
      · subst hq; simp [fCN, Function.update_self, Function.update_of_ne (hc 1).symm]
      · simp [fCN, Function.update_of_ne hq]
    have hCN : ∀ u' v' : Fin N → Bool, ((ctStage c b hc 18).matrix : Matrix _ _ ℂ) u' v' =
        if u' = fCN v' then 1 else 0 := fun u' v' ↦ by
      simpa [ctStage, Circuit.matrix_cons, Circuit.matrix_nil, one_mul] using
        placedCNOT_matrix_apply c (b 1) (hc 1).symm u' v'
    have hCCZ : ∀ u' v' : Fin N → Bool, ((ctStage c b hc 17).matrix : Matrix _ _ ℂ) u' v' =
        if u' = v' then (if v' (b 1) && v' (b 0) && v' (b 3) then (-1 : ℂ) else 1) else 0 :=
      fun u' v' ↦ circuitCCZ_matrix_apply (b 1) (b 0) (b 3) h01.symm h13 h03 u' v'
    have hQ3_eq : Q3 = ctStage c b hc 17 ++
        (ctStage c b hc 18 ++ ctStage c b hc 17 ++ ctStage c b hc 18) := by
      simp [Q3, ctStage, List.append_assoc]
    rw [hQ3_eq, Circuit.matrix_append, Submonoid.coe_mul,
      diag_mul_diag _ _ _ _ (hconj_diag _ _ fCN _ hfCN hCN hCCZ) hCCZ]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, fCN, Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h13.symm]
      cases u c <;> cases u (b 0) <;> cases u (b 1) <;> cases u (b 3) <;> simp
    · simp [huv]
  let fT3 : (Fin N → Bool) → Fin N → Bool :=
    fun z ↦ Function.update z (b 3) (z (b 3) ^^ (z (b 1) && z (b 2)))
  have hfT3 : ∀ z, fT3 (fT3 z) = z := fun z ↦ by
    funext q; by_cases hq : q = b 3
    · subst hq
      simp [fT3, Function.update_self]
    · simp [fT3, Function.update_of_ne hq]
  have hT3 : ∀ u' v' : Fin N → Bool, ((ctStage c b hc 16).matrix : Matrix _ _ ℂ) u' v' =
      if u' = fT3 v' then 1 else 0 := fun u' v' ↦
    circuitToffoli_matrix_apply (b 1) (b 2) (b 3) h12 h13 h23 u' v'
  let S3 : Circuit N := (ctStage c b hc 16 ++ Q3 ++ ctStage c b hc 16) ++ Q3
  have hS3_mat : ∀ u v : Fin N → Bool, (S3.matrix : Matrix _ _ ℂ) u v =
      if u = v then
        if v c && v (b 0) && v (b 1) && v (b 2) then (-1 : ℂ) else 1
      else 0 := fun u v ↦ by
    rw [Circuit.matrix_append, Submonoid.coe_mul,
      diag_mul_diag _ _ _ _ hQ3_mat (hconj_diag _ _ fT3 _ hfT3 hT3 hQ3_mat)]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, fT3, Function.update_self, Function.update_of_ne (hc 3).symm,
        Function.update_of_ne h03]
      cases u c <;> cases u (b 0) <;> cases u (b 1) <;> cases u (b 2) <;> cases u (b 3) <;> simp
    · simp [huv]
  -- Combine `S1 ++ S2 ++ S3 = ((List.finRange 26).map (ctStage c b hc)).flatten`!
  have hflat : ((List.finRange 26).map (ctStage c b hc)).flatten = S1 ++ S2 ++ S3 := by
    have hr : List.finRange 26 =
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
         16, 17, 18, 19, 20, 21, 22, 23, 24, 25] := by decide
    rw [hr]
    simp only [S1, S2, S3, A1, A2, Q3, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
    rfl
  have hmat_eq : (Circuit.matrix (((List.finRange 26).map (ctStage c b hc)).flatten) :
      Matrix _ _ ℂ) = S3.matrix.1 * (S2.matrix.1 * S1.matrix.1) := by
    rw [hflat, Circuit.matrix_append (S1 ++ S2) S3, Circuit.matrix_append S1 S2,
      Submonoid.coe_mul, Submonoid.coe_mul]
  rw [hmat_eq, diag_mul_diag _ _ _ _ hS3_mat (diag_mul_diag _ _ _ _ hS2_mat hS1_mat)]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    have hIωi : Complex.I * ωi = ω := by rw [← hω2, mul_assoc, hω_inv, mul_one]
    have hωiω : ωi * ω = 1 := by rw [mul_comm]; exact hω_inv
    have hI2 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    cases y c <;> cases y (b 0) <;> cases y (b 1) <;> cases y (b 2) <;>
      simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, mul_neg, neg_mul,
        neg_neg, hωiω, hI2, hIωi] <;> rfl
  · simp [hyx]

/-- Interleaved 26-stage circuit implementing `c(∏_{b ∈ blocks} T_{b 0})` in parallel with
`T`-depth `≤ 48` and `T`-count `≤ 106 * blocks.length`! -/
private theorem controlled_phaseT_blocks_borrowed {N : ℕ} (c : Fin N)
    (blocks : List (Fin 4 ↪ Fin N))
    (hc : ∀ b ∈ blocks, ∀ i, b i ≠ c)
    (hpw : blocks.Pairwise fun b₁ b₂ ↦ ∀ i j, b₁ i ≠ b₂ j) :
    ∃ W : Circuit N,
      Circuit.IsOver cliffordTGateSet W ∧
      (∀ y x : Fin N → Bool, (W.matrix : Matrix _ _ ℂ) y x =
        if y = x then
          (blocks.map fun b ↦
            if x c && x (b 0) then Complex.exp (Complex.I * Real.pi / 4) else 1).prod
        else 0) ∧
      tDepth W ≤ 48 ∧
      tCount W ≤ 106 * blocks.length := by
  let stageLayer (s : Fin 26) : Circuit N :=
    (blocks.attach.map fun ⟨b, hb⟩ ↦ ctStage c b (hc b hb) s).flatten
  let W : Circuit N := ((List.finRange 26).map stageLayer).flatten
  have hW_over : Circuit.IsOver cliffordTGateSet W := by
    intro g hg
    obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
    obtain ⟨C, hC, hgC⟩ := List.mem_flatten.mp hgL
    obtain ⟨⟨b, hb⟩, _, rfl⟩ := List.mem_map.mp hC
    exact ctStage_isOver c b (hc b hb) s g hgC
  -- Prove `W.matrix` equals the product of single-block `c(T)` matrices by induction on `blocks`!
  have hmat_prod : ∀ (bs : List (Fin 4 ↪ Fin N)) (hbs : ∀ b ∈ bs, ∀ i, b i ≠ c)
      (hpw' : bs.Pairwise fun b₁ b₂ ↦ ∀ i j, b₁ i ≠ b₂ j),
      Circuit.matrix (((List.finRange 26).map fun s ↦
        (bs.attach.map fun ⟨b, hb⟩ ↦ ctStage c b (hbs b hb) s).flatten).flatten) =
      (bs.attach.map fun ⟨b, hb⟩ ↦
        Circuit.matrix (((List.finRange 26).map (ctStage c b (hbs b hb))).flatten)).prod := by
    intro bs; induction bs with
    | nil =>
      intro _ _
      have hnil : ((List.finRange 26).map fun _ : Fin 26 ↦ ([] : Circuit N)).flatten = [] := by
        rw [List.flatten_eq_nil_iff]; intro L hL; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hL; rfl
      exact congrArg Circuit.matrix hnil
    | cons b bs ih =>
      intro hbs hpw'
      obtain ⟨hb_disj, hbs_pw⟩ := List.pairwise_cons.mp hpw'
      have hbs' : ∀ b' ∈ bs, ∀ i, b' i ≠ c := fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')
      -- General stage-interleaving lemma: if `∀ s₁ s₂, M₁ s₁ * M₂ s₂ = M₂ s₂ * M₁ s₁`, then
      -- `(L.map (fun s ↦ C₁ s ++ C₂ s)).flatten.matrix =
      --   (L.map C₂).flatten.matrix * (L.map C₁).flatten.matrix` (wait: order of `matrix_append`!).
      have hinterleave : ∀ (L : List (Fin 26)) (C₁ C₂ : Fin 26 → Circuit N),
          (∀ s₁ s₂, (C₁ s₁).matrix * (C₂ s₂).matrix = (C₂ s₂).matrix * (C₁ s₁).matrix) →
          Circuit.matrix ((L.map fun s ↦ C₁ s ++ C₂ s).flatten) =
            Circuit.matrix ((L.map C₁).flatten) * Circuit.matrix ((L.map C₂).flatten) := by
        intro L C₁ C₂ hcomm
        induction L with
        | nil => simp
        | cons s L ihL =>
          simp only [List.map_cons, List.flatten_cons, Circuit.matrix_append, ihL]
          have hcomm_L : Circuit.matrix ((L.map C₂).flatten) * (C₁ s).matrix =
              (C₁ s).matrix * Circuit.matrix ((L.map C₂).flatten) := by
            clear ihL
            induction L with
            | nil => simp
            | cons s' L' ihL' =>
              simp only [List.map_cons, List.flatten_cons, Circuit.matrix_append, mul_assoc]
              rw [← hcomm s s', ← mul_assoc, ihL', mul_assoc]
          calc (Circuit.matrix ((L.map C₁).flatten) * Circuit.matrix ((L.map C₂).flatten)) *
                ((C₂ s).matrix * (C₁ s).matrix)
              = Circuit.matrix ((L.map C₁).flatten) *
                  ((Circuit.matrix ((L.map C₂).flatten) * (C₂ s).matrix) * (C₁ s).matrix) := by
                simp only [mul_assoc]
            _ = Circuit.matrix ((L.map C₁).flatten) *
                  ((C₁ s).matrix * (Circuit.matrix ((L.map C₂).flatten) * (C₂ s).matrix)) := by
                congr 1
                calc Circuit.matrix ((L.map C₂).flatten) * (C₂ s).matrix * (C₁ s).matrix
                    = Circuit.matrix ((L.map C₂).flatten) * ((C₁ s).matrix * (C₂ s).matrix) := by
                      rw [mul_assoc, ← hcomm s s]
                  _ = (Circuit.matrix ((L.map C₂).flatten) * (C₁ s).matrix) * (C₂ s).matrix := by
                      rw [mul_assoc]
                  _ = (C₁ s).matrix * (Circuit.matrix ((L.map C₂).flatten) * (C₂ s).matrix) := by
                      rw [hcomm_L, mul_assoc]
            _ = (Circuit.matrix ((L.map C₁).flatten) * (C₁ s).matrix) *
                  (Circuit.matrix ((L.map C₂).flatten) * (C₂ s).matrix) := by
                simp only [mul_assoc]
      let C₁ : Fin 26 → Circuit N := ctStage c b (hbs b List.mem_cons_self)
      let C₂ : Fin 26 → Circuit N := fun s ↦
        (bs.attach.map fun ⟨b', hb'⟩ ↦ ctStage c b' (hbs' b' hb') s).flatten
      have hcomm12 : ∀ s₁ s₂,
          (C₁ s₁).matrix * (C₂ s₂).matrix = (C₂ s₂).matrix * (C₁ s₁).matrix := by
        intro s₁ s₂
        have haux : ∀ (l : List (Fin 4 ↪ Fin N)) (hl : ∀ b' ∈ l, ∀ i, b' i ≠ c)
            (hd : ∀ b' ∈ l, ∀ i j, b i ≠ b' j),
            (C₁ s₁).matrix *
              Circuit.matrix ((l.attach.map fun ⟨b', hb'⟩ ↦ ctStage c b' (hl b' hb') s₂).flatten) =
            Circuit.matrix ((l.attach.map fun ⟨b', hb'⟩ ↦ ctStage c b' (hl b' hb') s₂).flatten) *
              (C₁ s₁).matrix := by
          intro l; induction l with
          | nil => intro _ _; simp
          | cons b' l ihl =>
            intro hl hd
            have hstep := ctStage_commute_of_disjoint c b b' (hbs b List.mem_cons_self)
              (hl b' List.mem_cons_self) (hd b' List.mem_cons_self) s₁ s₂
            have hrest := ihl (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
              (fun x hx ↦ hd x (List.mem_cons_of_mem _ hx))
            simp only [List.attach_cons, List.map_cons, List.flatten_cons, Circuit.matrix_append,
              List.map_map, Function.comp_def]
            calc (C₁ s₁).matrix *
                  (Circuit.matrix ((l.attach.map fun x ↦
                    ctStage c x.1 (hl x.1 (List.mem_cons_of_mem _ x.2)) s₂).flatten) *
                    (ctStage c b' (hl b' List.mem_cons_self) s₂).matrix)
                = ((C₁ s₁).matrix * Circuit.matrix ((l.attach.map fun x ↦
                    ctStage c x.1 (hl x.1 (List.mem_cons_of_mem _ x.2)) s₂).flatten)) *
                    (ctStage c b' (hl b' List.mem_cons_self) s₂).matrix := (mul_assoc _ _ _).symm
              _ = Circuit.matrix ((l.attach.map fun x ↦
                    ctStage c x.1 (hl x.1 (List.mem_cons_of_mem _ x.2)) s₂).flatten) *
                    ((C₁ s₁).matrix * (ctStage c b' (hl b' List.mem_cons_self) s₂).matrix) := by
                  rw [hrest, mul_assoc]
              _ = (Circuit.matrix ((l.attach.map fun x ↦
                    ctStage c x.1 (hl x.1 (List.mem_cons_of_mem _ x.2)) s₂).flatten) *
                    (ctStage c b' (hl b' List.mem_cons_self) s₂).matrix) * (C₁ s₁).matrix := by
                  rw [hstep, mul_assoc]
        exact haux bs hbs' hb_disj
      have heq_map : ((List.finRange 26).map fun s ↦
          ((b :: bs).attach.map fun ⟨b', hb'⟩ ↦ ctStage c b' (hbs b' hb') s).flatten) =
          (List.finRange 26).map fun s ↦ C₁ s ++ C₂ s := by
        refine List.map_congr_left fun s _ ↦ ?_
        simp only [List.attach_cons, List.map_cons, List.flatten_cons, List.map_map,
          Function.comp_def, C₁, C₂]
      rw [heq_map, hinterleave (List.finRange 26) C₁ C₂ hcomm12, ih hbs' hbs_pw]
      simp only [List.attach_cons, List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
        C₁]
  have hW_mat : ∀ y x : Fin N → Bool, (W.matrix : Matrix _ _ ℂ) y x =
      if y = x then
        (blocks.map fun b ↦
          if x c && x (b 0) then Complex.exp (Complex.I * Real.pi / 4) else 1).prod
      else 0 := by
    rw [show W.matrix = (blocks.attach.map fun ⟨b, hb⟩ ↦
        Circuit.matrix (((List.finRange 26).map (ctStage c b (hc b hb))).flatten)).prod from
      hmat_prod blocks hc hpw]
    have haux : ∀ (bs : List (Fin 4 ↪ Fin N)) (hbs : ∀ b ∈ bs, ∀ i, b i ≠ c) (y x : Fin N → Bool),
        ((bs.attach.map fun ⟨b, hb⟩ ↦
          Circuit.matrix (((List.finRange 26).map (ctStage c b (hbs b hb))).flatten)).prod :
            unitaryGroup (Fin N → Bool) ℂ).1 y x =
        if y = x then
          (bs.map fun b ↦
            if x c && x (b 0) then Complex.exp (Complex.I * Real.pi / 4) else 1).prod
        else 0 := by
      intro bs; induction bs with
      | nil => intro _ y x; simp [Matrix.one_apply]
      | cons b bs ih =>
        intro hbs y x
        simp only [List.attach_cons, List.map_cons, List.prod_cons, List.map_map,
          Function.comp_def]
        rw [Submonoid.coe_mul]
        exact diag_mul_diag _ _ _ _ (singleCT_matrix_apply c b (hbs b List.mem_cons_self))
          (ih (fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb'))) y x
    exact haux blocks hc
  -- Bound `tDepth W ≤ 48` and `tCount W ≤ 106 * blocks.length`!
  have hlayer_dep (s : Fin 26) : gateDepth tOnlySet (stageLayer s) ≤ ctStageDepthBound s := by
    cases hs : ctStageIsCNOT s
    · refine gateDepth_flatten_disjoint tOnlySet _ ?_ fun C hC ↦ ?_
      · rw [List.pairwise_map]
        have hpw_att : blocks.attach.Pairwise fun b₁ b₂ ↦ ∀ i j, b₁.1 i ≠ b₂.1 j := by
          have hv : blocks.attach.map (fun x ↦ x.1) = blocks := by
            simpa only [id_eq, List.map_id] using List.attach_map_val (l := blocks) (f := id)
          exact List.pairwise_map.mp (by rw [hv]; exact hpw)
        refine hpw_att.imp fun {b₁ b₂} h g₁ hg₁ g₂ hg₂ i₁ i₂ heq ↦ ?_
        obtain ⟨j₁, hj₁⟩ := ctStage_wires_mem_block c b₁.1 (hc b₁.1 b₁.2) hs hg₁ i₁
        obtain ⟨j₂, hj₂⟩ := ctStage_wires_mem_block c b₂.1 (hc b₂.1 b₂.2) hs hg₂ i₂
        exact h j₁ j₂ (hj₁.symm.trans (heq.trans hj₂))
      · obtain ⟨⟨b, hb⟩, _, rfl⟩ := List.mem_map.mp hC
        exact ctStage_tDepth_le c b (hc b hb) s
    · have hcl : Circuit.IsOver cliffordGateSet (stageLayer s) := by
        intro g hg
        obtain ⟨C, hC, hgC⟩ := List.mem_flatten.mp hg
        obtain ⟨⟨b, hb⟩, _, rfl⟩ := List.mem_map.mp hC
        exact ctStage_isClifford_of_isCNOT c b (hc b hb) hs g hgC
      rw [gateDepth_eq_zero_of_disjoint hcl disjoint_clifford_tOnly]
      exact Nat.zero_le _
  have hlayer_cnt (s : Fin 26) :
      gateCount tOnlySet (stageLayer s) ≤ ctStageCountBound s * blocks.length := by
    have hflat_cnt : ∀ L : List (Circuit N),
        gateCount tOnlySet L.flatten = (L.map (gateCount tOnlySet)).sum := by
      intro L; induction L with
      | nil => simp
      | cons C L ih => simp [gateCount_append, ih]
    rw [hflat_cnt, List.map_map]
    have hsum_le : ∀ (L : List {b // b ∈ blocks}),
        (L.map fun x ↦ gateCount tOnlySet (ctStage c x.1 (hc x.1 x.2) s)).sum ≤
          ctStageCountBound s * L.length := by
      intro L; induction L with
      | nil => simp
      | cons x L ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hx := ctStage_tCount_le c x.1 (hc x.1 x.2) s
        change gateCount tOnlySet _ ≤ _ at hx
        have : ctStageCountBound s * (L.length + 1) =
            ctStageCountBound s + ctStageCountBound s * L.length := by ring
        omega
    simpa only [Function.comp_def, List.length_attach] using hsum_le blocks.attach
  have hW_dep : tDepth W ≤ 48 := by
    have hflat_dep : ∀ L : List (Fin 26),
        gateDepth tOnlySet ((L.map stageLayer).flatten) ≤ (L.map ctStageDepthBound).sum := by
      intro L; induction L with
      | nil => simp
      | cons s L ih =>
        simp only [List.map_cons, List.flatten_cons, List.sum_cons]
        exact le_trans (gateDepth_append_le tOnlySet _ _) (Nat.add_le_add (hlayer_dep s) ih)
    have h1 := hflat_dep (List.finRange 26)
    have hsum : ((List.finRange 26).map ctStageDepthBound).sum = 48 := by
      rw [← Fin.sum_univ_def]; exact sum_ctStageDepthBound
    change gateDepth tOnlySet W ≤ 48
    dsimp only [W]; omega
  have hW_cnt : tCount W ≤ 106 * blocks.length := by
    have hflat_cnt : ∀ L : List (Fin 26),
        gateCount tOnlySet ((L.map stageLayer).flatten) ≤
          (L.map ctStageCountBound).sum * blocks.length := by
      intro L; induction L with
      | nil => simp
      | cons s L ih =>
        simp only [List.map_cons, List.flatten_cons, List.sum_cons, gateCount_append]
        have hs := hlayer_cnt s
        have : (ctStageCountBound s + (L.map ctStageCountBound).sum) * blocks.length =
            ctStageCountBound s * blocks.length +
            (L.map ctStageCountBound).sum * blocks.length := by ring
        omega
    have h1 := hflat_cnt (List.finRange 26)
    have hsum : ((List.finRange 26).map ctStageCountBound).sum = 106 := by
      rw [← Fin.sum_univ_def]; exact sum_ctStageCountBound
    change gateCount tOnlySet W ≤ 106 * blocks.length
    dsimp only [W]; rw [hsum] at h1; exact h1
  exact ⟨W, hW_over, hW_mat, hW_dep, hW_cnt⟩

/-! ### Ancilla-free subset partition (`n ≥ 4`) and Lemma 6 (`thm:ctrltdepth`) -/

private lemma chunk_flatten_eq {α : Type*} (L : List α) (m k : ℕ) :
    ((List.range k).map fun i ↦ (L.drop (i * m)).take m).flatten = L.take (k * m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, ih, Nat.succ_mul,
      ← List.take_append_drop (k * m) (L.take (k * m + m))]
    congr 1
    · rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    · rw [List.drop_take]; simp

private lemma list_placedT_matrix_apply {n : ℕ} (L : List (Fin n)) (y x : Fin n → Bool) :
    ((Circuit.matrix (L.map placedT)) : Matrix _ _ ℂ) y x =
      if y = x then
        (L.map fun q ↦ if x q then Complex.exp (Complex.I * Real.pi / 4) else 1).prod
      else 0 := by
  induction L generalizing y x with
  | nil => simp [Matrix.one_apply]
  | cons q L ih =>
    rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul,
      diag_mul_diag _ _ _ _ ih (placedT_matrix_apply q)]
    by_cases hyx : y = x
    · subst hyx; simp [mul_comm]
    · simp [hyx]

/-- Ancilla-free implementation of `c(T^{\otimes S})` for any subset `S : Finset (Fin n)` when
`n ≥ 4`, with `T`-depth `≤ 336` and `T`-count `≤ 106 * S.card`. -/
theorem controlled_phaseT_subset_no_ancilla {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordTGateSet W ∧
      Circuit.matrix W = controlledUnitary (Circuit.matrix (S.toList.map placedT)) ∧
      tDepth W ≤ 336 ∧
      tCount W ≤ 106 * S.card := by
  let m : ℕ := n / 4
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have h4m : 4 * m ≤ n := by dsimp only [m]; omega
  have h7m : n ≤ 7 * m := by dsimp only [m]; omega
  let L : List (Fin n) := S.toList
  have hL_nd : L.Nodup := Finset.nodup_toList S
  have hL_len : L.length = S.card := Finset.length_toList S
  have hL_le : L.length ≤ 7 * m := by
    have hcard : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega
  let chunk (g : Fin 7) : List (Fin n) := (L.drop (g.1 * m)).take m
  have hchunk_flat : ((List.finRange 7).map chunk).flatten = L := by
    have hfin : (List.finRange 7).map chunk =
        (List.range 7).map fun i ↦ (L.drop (i * m)).take m := by
      have hr : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
      have rr : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
      rw [hr, rr]; rfl
    rw [hfin, chunk_flatten_eq L m 7, List.take_of_length_le hL_le]
  have hchunk_nd (g : Fin 7) : (chunk g).Nodup :=
    hL_nd.drop.take
  have hchunk_len (g : Fin 7) : (chunk g).length ≤ m := List.length_take_le _ _
  -- Build a constant-depth `c(T)` circuit for each chunk `g : Fin 7` by borrowing `3 * |chunk g|`
  -- unused target wires from `Fin n \ chunk g`!
  have hchunk_circ (g : Fin 7) :
      ∃ Wg : Circuit (n + 1),
        Circuit.IsOver cliffordTGateSet Wg ∧
        (∀ y x : Fin (n + 1) → Bool, (Wg.matrix : Matrix _ _ ℂ) y x =
          if y = x then
            ((chunk g).map fun q ↦
              if x 0 && x q.succ then Complex.exp (Complex.I * Real.pi / 4) else 1).prod
          else 0) ∧
        tDepth Wg ≤ 48 ∧
        tCount Wg ≤ 106 * (chunk g).length := by
    let avail : List (Fin n) := (List.finRange n).filter (fun q ↦ decide (q ∉ chunk g))
    have havail_nd : avail.Nodup := (List.nodup_finRange n).filter _
    have havail_disj : ∀ q ∈ avail, q ∉ chunk g := fun q hq ↦
      of_decide_eq_true (List.mem_filter.mp hq).2
    have havail_len : 3 * (chunk g).length ≤ avail.length := by
      have hcard_avail : avail.length = ((Finset.univ : Finset (Fin n)).filter
          (fun q ↦ q ∉ chunk g)).card := by
        rw [← List.toFinset_card_of_nodup havail_nd]
        congr 1; ext q; simp [avail]
      have hcard_chunk : (chunk g).length = (chunk g).toFinset.card :=
        (List.toFinset_card_of_nodup (hchunk_nd g)).symm
      have hpart : ((Finset.univ : Finset (Fin n)).filter (fun q ↦ q ∉ chunk g)).card +
          (chunk g).toFinset.card = n := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun q ↦ q ∉ chunk g)
        have h2 : (Finset.univ.filter fun q : Fin n ↦ ¬q ∉ chunk g) = (chunk g).toFinset := by
          ext q; simp
        rw [h2, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have hlen_le := hchunk_len g
      omega
    let mkBlock (j : Fin (chunk g).length) : Fin 4 ↪ Fin (n + 1) :=
      ⟨fun i ↦ match i.1 with
        | 0 => ((chunk g).get j).succ
        | 1 => (avail.get ⟨3 * j.1, by omega⟩).succ
        | 2 => (avail.get ⟨3 * j.1 + 1, by omega⟩).succ
        | _ => (avail.get ⟨3 * j.1 + 2, by omega⟩).succ, by
        intro i₁ i₂ heq
        fin_cases i₁ <;> fin_cases i₂ <;> simp only at heq ⊢
        all_goals
          have h' := Fin.succ_injective _ heq
          first
          | exact absurd (h' ▸ List.get_mem _ _) (havail_disj _ (List.get_mem _ _))
          | exact absurd (h'.symm ▸ List.get_mem _ _) (havail_disj _ (List.get_mem _ _))
          | (have := (List.Nodup.get_inj_iff havail_nd).mp h'; simp at this)⟩
    let blocks : List (Fin 4 ↪ Fin (n + 1)) := (List.finRange (chunk g).length).map mkBlock
    have hbc : ∀ b ∈ blocks, ∀ i, b i ≠ (0 : Fin (n + 1)) := by
      intro b hb i
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      fin_cases i <;> exact Fin.succ_ne_zero _
    have hbpw : blocks.Pairwise fun b₁ b₂ ↦ ∀ i₁ i₂, b₁ i₁ ≠ b₂ i₂ := by
      unfold blocks; rw [List.pairwise_map]
      refine (List.nodup_finRange _).imp fun {j₁ j₂} hj i₁ i₂ heq ↦ ?_
      fin_cases i₁ <;> fin_cases i₂ <;> simp only [mkBlock] at heq
      all_goals
        have h' := Fin.succ_injective _ heq
        first
        | exact hj ((List.Nodup.get_inj_iff (hchunk_nd g)).mp h')
        | exact havail_disj _ (List.get_mem _ _) (h' ▸ List.get_mem _ _)
        | exact havail_disj _ (List.get_mem _ _) (h'.symm ▸ List.get_mem _ _)
        | (have := congrArg Fin.val ((List.Nodup.get_inj_iff havail_nd).mp h')
           dsimp at this; omega)
    obtain ⟨Wg, hWg_over, hWg_mat, hWg_dep, hWg_cnt⟩ :=
      controlled_phaseT_blocks_borrowed (0 : Fin (n + 1)) blocks hbc hbpw
    refine ⟨Wg, hWg_over, ?_, hWg_dep, ?_⟩
    · intro y x
      rw [hWg_mat y x]
      have hmap_eq : (blocks.map fun b ↦
          if x 0 && x (b 0) then Complex.exp (Complex.I * Real.pi / 4) else 1) =
          (chunk g).map fun q ↦
            if x 0 && x q.succ then Complex.exp (Complex.I * Real.pi / 4) else 1 := by
        simp only [blocks, List.map_map, Function.comp_def, mkBlock]
        conv_rhs => rw [← List.ofFn_get (chunk g), List.ofFn_eq_map, List.map_map]
        rfl
      rw [hmap_eq]
    · simpa [blocks] using hWg_cnt
  choose Wg hWg_over hWg_mat hWg_dep hWg_cnt using hchunk_circ
  let W : Circuit (n + 1) := ((List.finRange 7).map Wg).flatten
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro g' hg'
    obtain ⟨C, hC, hgC⟩ := List.mem_flatten.mp hg'
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hC
    exact hWg_over g g' hgC
  · have hW_diag : ∀ (gs : List (Fin 7)) (y x : Fin (n + 1) → Bool),
        ((Circuit.matrix ((gs.map Wg).flatten)) : Matrix _ _ ℂ) y x =
          if y = x then
            (((gs.map chunk).flatten).map fun q ↦
              if x 0 && x q.succ then Complex.exp (Complex.I * Real.pi / 4) else 1).prod
          else 0 := by
      intro gs; induction gs with
      | nil => intro y x; simp [Matrix.one_apply]
      | cons g gs ih =>
        intro y x
        simp only [List.map_cons, List.flatten_cons, Circuit.matrix_append, Submonoid.coe_mul]
        rw [diag_mul_diag _ _ _ _ ih (hWg_mat g)]
        by_cases hyx : y = x
        · subst hyx; simp [List.map_append, mul_comm]
        · simp [hyx]
    apply Subtype.ext; ext y x
    rw [hW_diag (List.finRange 7) y x, hchunk_flat, controlledUnitary_apply,
      list_placedT_matrix_apply]
    by_cases h0 : y 0 = x 0
    · rw [ite_eq_left h0]
      have hiff : y = x ↔ y ∘ Fin.succ = x ∘ Fin.succ :=
        ⟨fun h ↦ by rw [h], fun hs ↦ funext (Fin.cases h0 (fun j ↦ congrFun hs j))⟩
      rw [if_congr hiff rfl rfl]
      by_cases hs : y ∘ Fin.succ = x ∘ Fin.succ
      · rw [ite_eq_left hs]
        cases hx0 : x 0
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hs]
          simp
        · simp only [Bool.true_and, ↓reduceIte, hs, Function.comp_apply, L]
      · rw [ite_eq_right hs]; cases x 0 <;> simp [hs]
    · rw [ite_eq_right h0]
      have hne : y ≠ x := fun h ↦ h0 (congrFun h 0)
      rw [ite_eq_right hne]
  · have hdep_aux : ∀ gs : List (Fin 7),
        gateDepth tOnlySet ((gs.map Wg).flatten) ≤ 48 * gs.length := by
      intro gs; induction gs with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_cons]
        have h1 := gateDepth_append_le tOnlySet (Wg g) ((gs.map Wg).flatten)
        have h2 : gateDepth tOnlySet (Wg g) ≤ 48 := hWg_dep g
        omega
    have h1 := hdep_aux (List.finRange 7)
    simp only [List.length_finRange] at h1
    change gateDepth tOnlySet W ≤ 336; dsimp only [W]; omega
  · have hcnt_aux : ∀ gs : List (Fin 7),
        gateCount tOnlySet ((gs.map Wg).flatten) ≤ 106 * ((gs.map chunk).flatten).length := by
      intro gs; induction gs with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.flatten_cons, gateCount_append, List.length_append]
        have h2 : gateCount tOnlySet (Wg g) ≤ 106 * (chunk g).length := hWg_cnt g
        omega
    have h1 := hcnt_aux (List.finRange 7)
    rw [hchunk_flat, hL_len] at h1
    exact h1

/-- **Lemma 6 (`thm:ctrltdepth`, ancilla-free `k ≥ 4` branch)**: `c(T^{\otimes k})` can be
implemented without ancillas over `cliffordTGateSet` in constant `T`-depth (`≤ 336`) and `O(k)`
`T`-count (`≤ 106 * k`) whenever `k ≥ 4`. -/
theorem controlled_phaseT_layer_depth {k : ℕ} (hk : 4 ≤ k) :
    ∃ W : Circuit (k + 1),
      Circuit.IsOver cliffordTGateSet W ∧
      Circuit.matrix W = controlledUnitary (Circuit.matrix ((List.finRange k).map placedT)) ∧
      tDepth W ≤ 336 ∧
      tCount W ≤ 106 * k := by
  obtain ⟨W, hW_over, hW_mat, hW_dep, hW_cnt⟩ :=
    controlled_phaseT_subset_no_ancilla hk (Finset.univ : Finset (Fin k))
  have hperm : ∀ (L₁ L₂ : List (Fin k)), L₁.Perm L₂ →
      Circuit.matrix (L₁.map placedT) = Circuit.matrix (L₂.map placedT) := by
    intro L₁ L₂ hp; induction hp with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap a b l =>
      simp only [List.map_cons, Circuit.matrix_cons, mul_assoc]
      congr 1; by_cases hab : a = b
      · subst hab; rfl
      · exact PlacedGate.commute_of_disjoint (fun i j ↦ by
          change wire1 a i ≠ wire1 b j
          rw [Fin.eq_zero i, Fin.eq_zero j, wire1_apply, wire1_apply]; exact hab)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have heq : Circuit.matrix ((Finset.univ : Finset (Fin k)).toList.map placedT) =
      Circuit.matrix ((List.finRange k).map placedT) :=
    hperm _ _ ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange k)).mpr
      fun j ↦ by simp)
  rw [heq] at hW_mat
  exact ⟨W, hW_over, hW_mat, hW_dep, by simpa using hW_cnt⟩

private lemma ancEmb_injective (m a : ℕ) : Function.Injective (ancEmb m a) :=
  (ancEmb m a).injective

/-- **Lemma 6 (`thm:ctrltdepth`, three-borrowed-ancilla branch)**: `c(T^{\otimes k})` can be
implemented with `3` borrowed ancillas over `cliffordTGateSet` in constant `T`-depth (`≤ 336`)
and `O(k)` `T`-count (`≤ 106 * k`) for every `k : ℕ`. -/
theorem controlled_phaseT_layer_borrowed (k : ℕ) :
    ∃ W : Circuit ((k + 1) + 3),
      Circuit.IsOver cliffordTGateSet W ∧
      ImplementsWithBorrowedAncillas W.matrix
        (controlledUnitary (Circuit.matrix ((List.finRange k).map placedT))) ∧
      tDepth W ≤ 336 ∧
      tCount W ≤ 106 * k := by
  by_cases hk : 4 ≤ k
  · obtain ⟨W₀, hW₀_over, hW₀_mat, hW₀_dep, hW₀_cnt⟩ := controlled_phaseT_layer_depth hk
    refine ⟨W₀.mapWires (mainEmb (k + 1) 3), isOver_mapWires _ hW₀_over, ?_, ?_, ?_⟩
    · rw [circuit_matrix_mapWires_eq_place, hW₀_mat]; rfl
    · rw [tDepth_mapWires]; exact hW₀_dep
    · rw [tCount_mapWires]; exact hW₀_cnt
  · -- For `k ≤ 3`, apply the single-block 3-borrowed-ancilla `c(T)` sequentially (`≤ 144`)!
    have hk_le : k ≤ 3 := by omega
    let mkBlk (j : Fin k) : Fin 4 ↪ Fin ((k + 1) + 3) :=
      ⟨fun i ↦ match i.1 with
        | 0 => mainEmb (k + 1) 3 j.succ
        | 1 => ancEmb (k + 1) 3 0
        | 2 => ancEmb (k + 1) 3 1
        | _ => ancEmb (k + 1) 3 2, by
        intro i₁ i₂ heq
        fin_cases i₁ <;> fin_cases i₂ <;> simp only at heq ⊢
        all_goals first
          | exact absurd heq (mainEmb_ne_ancEmb _ _ _ _)
          | exact absurd heq.symm (mainEmb_ne_ancEmb _ _ _ _)
          | exact absurd (ancEmb_injective _ _ heq) (by decide)⟩
    let c0 : Fin ((k + 1) + 3) := mainEmb (k + 1) 3 0
    have hbc (j : Fin k) (i : Fin 4) : mkBlk j i ≠ c0 := by
      fin_cases i
      · exact (mainEmb (k + 1) 3).injective.ne (Fin.succ_ne_zero j)
      · exact (mainEmb_ne_ancEmb _ _ _ _).symm
      · exact (mainEmb_ne_ancEmb _ _ _ _).symm
      · exact (mainEmb_ne_ancEmb _ _ _ _).symm
    let Wj (j : Fin k) : Circuit ((k + 1) + 3) :=
      ((List.finRange 26).map (ctStage c0 (mkBlk j) (hbc j))).flatten
    let W : Circuit ((k + 1) + 3) := ((List.finRange k).map Wj).flatten
    have hWj_over (j : Fin k) : Circuit.IsOver cliffordTGateSet (Wj j) := by
      intro g hg
      obtain ⟨C, hC, hgC⟩ := List.mem_flatten.mp hg
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hC
      exact ctStage_isOver c0 (mkBlk j) (hbc j) s g hgC
    have hWj_dep (j : Fin k) : gateDepth tOnlySet (Wj j) ≤ 48 := by
      have haux : ∀ L : List (Fin 26),
          gateDepth tOnlySet ((L.map (ctStage c0 (mkBlk j) (hbc j))).flatten) ≤
            (L.map ctStageDepthBound).sum := by
        intro L; induction L with
        | nil => simp
        | cons s L ih =>
          simp only [List.map_cons, List.flatten_cons, List.sum_cons]
          exact le_trans (gateDepth_append_le tOnlySet _ _)
            (Nat.add_le_add (ctStage_tDepth_le c0 (mkBlk j) (hbc j) s) ih)
      have h1 := haux (List.finRange 26)
      have hsum : ((List.finRange 26).map ctStageDepthBound).sum = 48 := by
        rw [← Fin.sum_univ_def]; exact sum_ctStageDepthBound
      dsimp only [Wj]; omega
    have hWj_cnt (j : Fin k) : gateCount tOnlySet (Wj j) ≤ 106 := by
      have haux : ∀ L : List (Fin 26),
          gateCount tOnlySet ((L.map (ctStage c0 (mkBlk j) (hbc j))).flatten) ≤
            (L.map ctStageCountBound).sum := by
        intro L; induction L with
        | nil => simp
        | cons s L ih =>
          simp only [List.map_cons, List.flatten_cons, List.sum_cons, gateCount_append]
          exact Nat.add_le_add (ctStage_tCount_le c0 (mkBlk j) (hbc j) s) ih
      have h1 := haux (List.finRange 26)
      have hsum : ((List.finRange 26).map ctStageCountBound).sum = 106 := by
        rw [← Fin.sum_univ_def]; exact sum_ctStageCountBound
      dsimp only [Wj]; omega
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨C, hC, hgC⟩ := List.mem_flatten.mp hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
      exact hWj_over j g hgC
    · have hW_diag : ∀ (js : List (Fin k)) (y x : Fin ((k + 1) + 3) → Bool),
          ((Circuit.matrix ((js.map Wj).flatten)) : Matrix _ _ ℂ) y x =
            if y = x then
              (js.map fun j ↦
                if x c0 && x (mainEmb (k + 1) 3 j.succ) then
                  Complex.exp (Complex.I * Real.pi / 4)
                else 1).prod
            else 0 := by
        intro js; induction js with
        | nil => intro y x; simp [Matrix.one_apply]
        | cons j js ih =>
          intro y x
          simp only [List.map_cons, List.flatten_cons, Circuit.matrix_append, Submonoid.coe_mul]
          rw [diag_mul_diag _ _ _ _ ih (singleCT_matrix_apply c0 (mkBlk j) (hbc j))]
          by_cases hyx : y = x
          · subst hyx
            have hmk0 : mkBlk j 0 = mainEmb (k + 1) 3 j.succ := rfl
            simp [hmk0, mul_comm]
          · simp [hyx]
      have hW_eq : W.matrix = place (mainEmb (k + 1) 3)
          (controlledUnitary (Circuit.matrix ((List.finRange k).map placedT))) := by
        apply Subtype.ext; ext y x
        rw [hW_diag (List.finRange k) y x, place_apply, controlledUnitary_apply,
          list_placedT_matrix_apply]
        by_cases hyx : y = x
        · subst hyx
          rw [ite_eq_left rfl, ite_eq_left (fun _ _ ↦ rfl), ite_eq_left rfl]
          simp only [Function.comp_apply, c0]
          cases hx0 : y (mainEmb (k + 1) 3 0)
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            simp
          · simp only [Bool.true_and, ↓reduceIte]
        · rw [ite_eq_right hyx]
          by_cases hoff : ∀ j : Fin ((k + 1) + 3),
              (¬∃ i : Fin (k + 1), mainEmb (k + 1) 3 i = j) → y j = x j
          · rw [ite_eq_left hoff]
            by_cases h0 : (y ∘ mainEmb (k + 1) 3) 0 = (x ∘ mainEmb (k + 1) 3) 0
            · rw [ite_eq_left h0]
              have hs_ne : (y ∘ mainEmb (k + 1) 3) ∘ Fin.succ ≠
                  (x ∘ mainEmb (k + 1) 3) ∘ Fin.succ := by
                intro hs; apply hyx; funext j
                by_cases hj : j.1 < k + 1
                · have hj' : j = mainEmb (k + 1) 3 ⟨j.1, hj⟩ := Fin.ext rfl
                  rw [hj']
                  exact Fin.cases h0 (fun r ↦ congrFun hs r) ⟨j.1, hj⟩
                · exact hoff j (by
                    rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega)
              cases (x ∘ mainEmb (k + 1) 3) 0 <;> simp [hs_ne]
            · rw [ite_eq_right h0]
          · rw [ite_eq_right hoff]
      rw [hW_eq]; rfl
    · have hdep_aux : ∀ js : List (Fin k),
          gateDepth tOnlySet ((js.map Wj).flatten) ≤ 48 * js.length := by
        intro js; induction js with
        | nil => simp
        | cons j js ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_cons]
          have h1 := gateDepth_append_le tOnlySet (Wj j) ((js.map Wj).flatten)
          have h2 := hWj_dep j
          omega
      have h1 := hdep_aux (List.finRange k)
      simp only [List.length_finRange] at h1
      change gateDepth tOnlySet W ≤ 336; dsimp only [W]; omega
    · have hcnt_aux : ∀ js : List (Fin k),
          gateCount tOnlySet ((js.map Wj).flatten) ≤ 106 * js.length := by
        intro js; induction js with
        | nil => simp
        | cons j js ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_cons, gateCount_append]
          have h2 := hWj_cnt j
          omega
      have h1 := hcnt_aux (List.finRange k)
      simp only [List.length_finRange] at h1
      exact h1

end Papers.arxiv_2512_24982
