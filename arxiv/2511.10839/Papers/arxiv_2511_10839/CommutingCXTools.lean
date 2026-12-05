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
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Commuting-CX Tools, Nearest-Neighbor Star Compilers, and Parallel Zipping

This module provides reusable circuit-compilation and Pauli-conjugation infrastructure shared by
the rotated surface code (Section 3) and 2D toric code (Sections 4 and 6) modules:

1. Closed-form `X`/`Z` action of commuting `CXLayer`s (`cxLayerXAction_commuting_apply`,
   `cxLayerZAction_commuting_apply`), support-invariance lemmas, and permutation invariance
   (`cxLayerMatrix_eq_of_perm`).
2. Exact 3-layer nearest-neighbor compilations of 3-target (`starOutCircuit`) and 3-control
   (`starInCircuit`) unit-square stars.
3. Multi-circuit parallel layer zipping (`zipAllLayers`) with validity, locality, depth, and
   product-matrix lemmas.
4. Even-cardinality Boolean sum lemma (`bool_sum_eq_false_of_even_card`).

## Main definitions

* `Papers.arxiv_2511_10839.starOutCircuit`, `starInCircuit`: 3-layer nearest-neighbor star
  compilers.
* `Papers.arxiv_2511_10839.zipAllLayers`: parallel layer-by-layer merge of a list of circuits.

## Main results

* `Papers.arxiv_2511_10839.cxLayerXAction_commuting_apply`, `cxLayerZAction_commuting_apply`,
  `cxLayerMatrix_eq_of_perm`, `starOutCircuit_matrix`, `starInCircuit_matrix`.
* `Papers.arxiv_2511_10839.isValidLayeredCircuit_zipAllLayers`,
  `matrix_zipAllLayers_of_disjoint`.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section CommutingCXTools

variable {Q : Type*}

/-- Closed-form action of a commuting `CXLayer` on a Pauli `X`-vector: at site `q`, `a q` is
XORed with `a c` for every gate `(c, q) ∈ L`. -/
theorem cxLayerXAction_commuting_apply [DecidableEq Q] {L : CXLayer Q} (hL : IsCommutingCXLayer L)
    (a : Q → Bool) (q : Q) :
    cxLayerXAction L a q =
      a q + (L.filter fun p ↦ decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false := by
  induction L generalizing a with
  | nil => simp [cxLayerXAction_nil]; rfl
  | cons hd rest ih =>
    rcases hd with ⟨c, t⟩
    have hct : c ≠ t := hL.ne_self (c, t) (List.mem_cons_self ..)
    have hrest : IsCommutingCXLayer rest :=
      ⟨fun p hp ↦ hL.ne_self p (List.mem_cons_of_mem _ hp),
       fun p hp p' hp' ↦ hL.disjoint_ctrl_tgt p (List.mem_cons_of_mem _ hp)
         p' (List.mem_cons_of_mem _ hp')⟩
    rw [cxLayerXAction_cons, dite_eq_left hct, ih hrest]
    have hfold : ∀ (l : CXLayer Q), (∀ p ∈ l, p.1 ≠ t) →
        l.foldr (fun p acc ↦ cxPerm c t hct a p.1 + acc) false =
          l.foldr (fun p acc ↦ a p.1 + acc) false := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p ps ihp =>
        simp only [List.foldr_cons]
        have hp := hl p (List.mem_cons_self ..)
        rw [ihp fun r hr ↦ hl r (List.mem_cons_of_mem _ hr), cxPerm_apply,
          Function.update_of_ne hp]
    have hno_t : ∀ p ∈ rest.filter (fun p ↦ decide (p.2 = q)), p.1 ≠ t := by
      intro p hp
      have hp' := (List.mem_filter.mp hp).1
      exact hL.disjoint_ctrl_tgt p (List.mem_cons_of_mem _ hp') (c, t) (List.mem_cons_self ..)
    rw [hfold _ hno_t, List.filter_cons]
    by_cases hqt : t = q
    · subst hqt
      simp only [decide_true, ↓reduceIte, List.foldr_cons, cxPerm_apply, Function.update_self]
      change (a t + a c) + _ = a t + (a c + _)
      rw [add_assoc]
    · simp only [decide_eq_false hqt, Bool.false_eq_true, ↓reduceIte, cxPerm_apply,
        Function.update_of_ne (Ne.symm hqt)]

/-- Closed-form action of a commuting `CXLayer` on a Pauli `Z`-vector: at site `q`, `b q` is
XORed with `b t` for every gate `(q, t) ∈ L`. -/
theorem cxLayerZAction_commuting_apply [DecidableEq Q] {L : CXLayer Q} (hL : IsCommutingCXLayer L)
    (b : Q → Bool) (q : Q) :
    cxLayerZAction L b q =
      b q + (L.filter fun p ↦ decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false := by
  induction L generalizing b with
  | nil => simp [cxLayerZAction_nil]; rfl
  | cons hd rest ih =>
    rcases hd with ⟨c, t⟩
    have hct : c ≠ t := hL.ne_self (c, t) (List.mem_cons_self ..)
    have hrest : IsCommutingCXLayer rest :=
      ⟨fun p hp ↦ hL.ne_self p (List.mem_cons_of_mem _ hp),
       fun p hp p' hp' ↦ hL.disjoint_ctrl_tgt p (List.mem_cons_of_mem _ hp)
         p' (List.mem_cons_of_mem _ hp')⟩
    rw [cxLayerZAction_cons, dite_eq_left hct, ih hrest]
    have hfold : ∀ (l : CXLayer Q), (∀ p ∈ l, p.2 ≠ c) →
        l.foldr (fun p acc ↦ cxPerm t c hct.symm b p.2 + acc) false =
          l.foldr (fun p acc ↦ b p.2 + acc) false := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p ps ihp =>
        simp only [List.foldr_cons]
        have hp := hl p (List.mem_cons_self ..)
        rw [ihp fun r hr ↦ hl r (List.mem_cons_of_mem _ hr), cxPerm_apply,
          Function.update_of_ne hp]
    have hno_c : ∀ p ∈ rest.filter (fun p ↦ decide (p.1 = q)), p.2 ≠ c := by
      intro p hp
      have hp' := (List.mem_filter.mp hp).1
      exact (hL.disjoint_ctrl_tgt (c, t) (List.mem_cons_self ..)
        p (List.mem_cons_of_mem _ hp')).symm
    rw [hfold _ hno_c, List.filter_cons]
    by_cases hqc : c = q
    · subst hqc
      simp only [decide_true, ↓reduceIte, List.foldr_cons, cxPerm_apply, Function.update_self]
      change (b c + b t) + _ = b c + (b t + _)
      rw [add_assoc]
    · simp only [decide_eq_false hqc, Bool.false_eq_true, ↓reduceIte, cxPerm_apply,
        Function.update_of_ne (Ne.symm hqc)]

/-- A `CXLayer` leaves `pauliXPow a` unchanged if `a` vanishes on every control qubit. -/
theorem cxLayerXAction_of_ctrl_false [DecidableEq Q] {L : CXLayer Q} {a : Q → Bool}
    (h : ∀ p ∈ L, a p.1 = false) : cxLayerXAction L a = a := by
  induction L with
  | nil => exact cxLayerXAction_nil a
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [cxLayerXAction_cons]
    have hc := h (c, t) (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, a r.1 = false := fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    by_cases hne : c ≠ t
    · rw [dite_eq_left hne]
      have hfix : cxPerm c t hne a = a := by
        funext q; rw [cxPerm_apply]; by_cases hqt : q = t
        · subst hqt; simp only [Function.update_self, hc]; cases a q <;> decide
        · simp [Function.update_of_ne hqt]
      rw [hfix]; exact ih hrest
    · rw [dite_eq_right hne]; exact ih hrest

/-- A `CXLayer` leaves `pauliZPow b` unchanged if `b` vanishes on every target qubit. -/
theorem cxLayerZAction_of_tgt_false [DecidableEq Q] {L : CXLayer Q} {b : Q → Bool}
    (h : ∀ p ∈ L, b p.2 = false) : cxLayerZAction L b = b := by
  induction L with
  | nil => exact cxLayerZAction_nil b
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [cxLayerZAction_cons]
    have ht := h (c, t) (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, b r.2 = false := fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    by_cases hne : c ≠ t
    · rw [dite_eq_left hne]
      have hfix : cxPerm t c hne.symm b = b := by
        funext q; rw [cxPerm_apply]; by_cases hqc : q = c
        · subst hqc; simp only [Function.update_self, ht]; cases b q <;> decide
        · simp [Function.update_of_ne hqc]
      rw [hfix]; exact ih hrest
    · rw [dite_eq_right hne]; exact ih hrest

/-- A `CXLayer` preserves the `Z`-component at any qubit `q` that is never a control. -/
theorem cxLayerZAction_apply_of_not_ctrl [DecidableEq Q] {L : CXLayer Q} {q : Q}
    (h : ∀ p ∈ L, p.1 ≠ q) (b : Q → Bool) : cxLayerZAction L b q = b q := by
  induction L generalizing b with
  | nil => rw [cxLayerZAction_nil]
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [cxLayerZAction_cons]
    have hcq : c ≠ q := h (c, t) (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, r.1 ≠ q := fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    by_cases hne : c ≠ t
    · rw [dite_eq_left hne, ih hrest, cxPerm_apply, Function.update_of_ne hcq.symm]
    · rw [dite_eq_right hne]; exact ih hrest b

/-- A `CXLayer` preserves the `X`-component at any qubit `q` that is never a target. -/
theorem cxLayerXAction_apply_of_not_tgt [DecidableEq Q] {L : CXLayer Q} {q : Q}
    (h : ∀ p ∈ L, p.2 ≠ q) (a : Q → Bool) : cxLayerXAction L a q = a q := by
  induction L generalizing a with
  | nil => rw [cxLayerXAction_nil]
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [cxLayerXAction_cons]
    have htq : t ≠ q := h (c, t) (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, r.2 ≠ q := fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    by_cases hne : c ≠ t
    · rw [dite_eq_left hne, ih hrest, cxPerm_apply, Function.update_of_ne htq.symm]
    · rw [dite_eq_right hne]; exact ih hrest a

/-- Reordering a commuting `CXLayer` via any permutation preserves `cxLayerMatrix`. -/
theorem cxLayerMatrix_eq_of_perm [Fintype Q] [DecidableEq Q] {L₁ L₂ : CXLayer Q}
    (hL₁ : IsCommutingCXLayer L₁) (hperm : L₁.Perm L₂) :
    cxLayerMatrix L₁ = cxLayerMatrix L₂ := by
  induction hperm with
  | nil => rfl
  | cons p hp ih =>
    rcases p with ⟨c, t⟩
    have hrest : IsCommutingCXLayer _ :=
      ⟨fun r hr ↦ hL₁.ne_self r (List.mem_cons_of_mem _ hr),
       fun r hr r' hr' ↦ hL₁.disjoint_ctrl_tgt r (List.mem_cons_of_mem _ hr)
         r' (List.mem_cons_of_mem _ hr')⟩
    rw [cxLayerMatrix_cons, cxLayerMatrix_cons, ih hrest]
  | swap p₂ p₁ l =>
    rcases p₁ with ⟨c₁, t₁⟩; rcases p₂ with ⟨c₂, t₂⟩
    have h1 : c₁ ≠ t₁ := hL₁.ne_self (c₁, t₁) (List.mem_cons_self ..)
    have h2 : c₂ ≠ t₂ := hL₁.ne_self (c₂, t₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hcomm := hL₁.pairwise_commute (p := (c₁, t₁)) (List.mem_cons_self ..)
      (q := (c₂, t₂)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [cxLayerMatrix_cons, cxLayerMatrix_cons, cxLayerMatrix_cons, cxLayerMatrix_cons,
      dite_eq_left h1, dite_eq_left h2, dite_eq_left h2, dite_eq_left h1,
      Matrix.mul_assoc, Matrix.mul_assoc, hcomm.eq]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    have hLmid : IsCommutingCXLayer _ :=
      ⟨fun r hr ↦ hL₁.ne_self r (hp₁.mem_iff.mpr hr),
       fun r hr r' hr' ↦ hL₁.disjoint_ctrl_tgt r (hp₁.mem_iff.mpr hr) r' (hp₁.mem_iff.mpr hr')⟩
    exact (ih₁ hL₁).trans (ih₂ hLmid)

/-- A `GateLayer` of `CX` gates has the same matrix as the corresponding `CXLayer`. -/
theorem cxLayerMatrix_eq_gateLayer [Fintype Q] [DecidableEq Q] (L : CXLayer Q)
    (hne : ∀ p ∈ L, p.1 ≠ p.2) :
    cxLayerMatrix L =
      GateLayer.matrix (L.attach.map fun p ↦ cxGate p.1.1 p.1.2 (hne p.1 p.2)) := by
  induction L with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨c, t⟩
    have hct : c ≠ t := hne (c, t) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.1 ≠ p.2 := fun p hp ↦ hne p (List.mem_cons_of_mem _ hp)
    rw [cxLayerMatrix_cons, dite_eq_left hct, ih hrest]
    simp [List.attach_cons, GateLayer.matrix_cons, Function.comp_def]

/-- Two `LayeredCircuit`s with pairwise disjoint gate supports commute. -/
theorem commute_layeredCircuit_of_disjoint [Fintype Q] [DecidableEq Q] {A B : LayeredCircuit Q}
    (hAB : ∀ L₁ ∈ A, ∀ L₂ ∈ B, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support) :
    Commute A.matrix B.matrix := by
  induction A with
  | nil => simp [Commute, SemiconjBy]
  | cons L' As ihA =>
    rw [LayeredCircuit.matrix_cons]
    refine (ihA fun X hX ↦ hAB X (List.mem_cons_of_mem _ hX)).mul_left ?_
    clear ihA
    induction B with
    | nil => simp [Commute, SemiconjBy]
    | cons L'' Bs ihB =>
      rw [LayeredCircuit.matrix_cons]
      refine (ihB fun X hX Y hY ↦ hAB X hX Y (List.mem_cons_of_mem _ hY)).mul_right ?_
      have hLL := hAB L' (List.mem_cons_self ..) L'' (List.mem_cons_self ..)
      clear ihB hAB
      induction L' with
      | nil => simp [Commute, SemiconjBy]
      | cons g₁ gs₁ ih1 =>
        rw [GateLayer.matrix_cons]
        refine (ih1 fun g hg ↦ hLL g (List.mem_cons_of_mem _ hg)).mul_left ?_
        have hg1 := fun g₂ hg₂ ↦ hLL g₁ (List.mem_cons_self ..) g₂ hg₂
        clear ih1 hLL
        induction L'' with
        | nil => simp [Commute, SemiconjBy]
        | cons g₂ gs₂ ih2 =>
          rw [GateLayer.matrix_cons]
          exact (ih2 fun g hg ↦ hg1 g (List.mem_cons_of_mem _ hg)).mul_right
            (LocalGate.commute_of_disjoint (hg1 g₂ (List.mem_cons_self ..)))

/-- 3-layer nearest-neighbor compilation of the 3-target star `CX(a, b) CX(a, c) CX(a, d)` on
four pairwise distinct qubits `a, b, c, d` using only edges `(b, d)`, `(a, b)`, `(a, c)`. -/
noncomputable def starOutCircuit (a b c d : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) : LayeredCircuit Q :=
  [[cxGate b d hbd], [cxGate a b hab], [cxGate b d hbd, cxGate a c hac]]

theorem isValidLayeredCircuit_starOutCircuit [DecidableEq Q] {a b c d : Q}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsValidLayeredCircuit (starOutCircuit a b c d hab hac hbd) := by
  rw [isValidLayeredCircuit_iff]; intro L hL
  simp only [starOutCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · simp [isDisjointLayer_iff]
  · simp [isDisjointLayer_iff]
  · rw [isDisjointLayer_iff, List.pairwise_cons]
    refine ⟨fun g hg ↦ ?_, by simp⟩
    rw [List.mem_singleton] at hg; subst hg
    simp only [cxGate_eq, LocalGate.support_two, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hab.symm, hbc⟩, ⟨had.symm, hcd.symm⟩⟩

@[simp]
theorem depth_starOutCircuit {a b c d : Q} (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) :
    (starOutCircuit a b c d hab hac hbd).depth = 3 := by
  simp [starOutCircuit]

theorem isLocalLayeredCircuit_starOutCircuit {dist : Q → Q → ℕ} {r : ℕ} {a b c d : Q}
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d)
    (d_ab : dist a b ≤ r) (d_ac : dist a c ≤ r) (d_bd : dist b d ≤ r) :
    IsLocalLayeredCircuit dist r (starOutCircuit a b c d hab hac hbd) := by
  rw [isLocalLayeredCircuit_iff]; intro L hL g hg q₁ q₂ _ U hEq
  simp only [starOutCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · rw [List.mem_singleton] at hg; subst hg; rw [cxGate_eq] at hEq; cases hEq; exact d_bd
  · rw [List.mem_singleton] at hg; subst hg; rw [cxGate_eq] at hEq; cases hEq; exact d_ab
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> (rw [cxGate_eq] at hEq; cases hEq; assumption)

private theorem cxGate_mul_perm [Fintype Q] [DecidableEq Q] (c t : Q) (hne : c ≠ t)
    (f : (Q → Bool) → (Q → Bool)) :
    (cxGate c t hne).matrix * (Matrix.of fun y x ↦ if y = f x then (1 : ℂ) else 0) =
      Matrix.of fun y x ↦ if y = cxPerm c t hne (f x) then (1 : ℂ) else 0 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.of_apply, Finset.sum_eq_single (f x)
    (fun w _ hw ↦ by
      rw [Matrix.of_apply, ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero])
    (by simp)]
  rw [Matrix.of_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, cxGate_matrix_apply]

/-- `starOutCircuit a b c d` implements the exact unitary `cxLayerMatrix [(a, b), (a, c), (a, d)]`.
-/
theorem starOutCircuit_matrix [Fintype Q] [DecidableEq Q] {a b c d : Q}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (starOutCircuit a b c d hab hac hbd).matrix = cxLayerMatrix [(a, b), (a, c), (a, d)] := by
  have hL : (starOutCircuit a b c d hab hac hbd).matrix =
      (cxGate a c hac).matrix * ((cxGate b d hbd).matrix *
        ((cxGate a b hab).matrix * ((cxGate b d hbd).matrix * 1))) := by
    simp [starOutCircuit, Matrix.mul_assoc]
  have hR : cxLayerMatrix [(a, b), (a, c), (a, d)] =
      (cxGate a d had).matrix * ((cxGate a c hac).matrix * ((cxGate a b hab).matrix * 1)) := by
    rw [cxLayerMatrix_cons, dite_eq_left hab, cxLayerMatrix_cons, dite_eq_left hac,
      cxLayerMatrix_cons, dite_eq_left had, cxLayerMatrix_nil, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
  have hid : (1 : Matrix (Q → Bool) (Q → Bool) ℂ) =
      Matrix.of fun y x ↦ if y = x then (1 : ℂ) else 0 := by
    ext y x; simp [Matrix.one_apply]
  rw [hL, hR, hid, cxGate_mul_perm, cxGate_mul_perm, cxGate_mul_perm, cxGate_mul_perm,
    cxGate_mul_perm, cxGate_mul_perm, cxGate_mul_perm]
  ext y x; simp only [Matrix.of_apply]
  congr 1; congr 1; funext q
  simp only [cxPerm_apply]
  by_cases hqa : q = a
  · rw [hqa]; simp [Function.update_apply, hab, hac, had]
  · by_cases hqb : q = b
    · rw [hqb]; simp [Function.update_apply, hab, had, hbc, hbd]
    · by_cases hqc : q = c
      · rw [hqc]; simp [Function.update_apply, hab, hac, had, hbd, hcd]
      · by_cases hqd : q = d
        · rw [hqd]
          simp only [Function.update_apply, ↓reduceIte, hab, hac, had, hbd, hcd,
            hbc.symm, hbd.symm, hcd.symm]
          cases x a <;> cases x b <;> cases x d <;> decide
        · simp [Function.update_apply, hqb, hqc, hqd]

/-- 3-layer nearest-neighbor compilation of the 3-control star `CX(b, a) CX(c, a) CX(d, a)` on
four pairwise distinct qubits `a, b, c, d` using only edges `(d, b)`, `(b, a)`, `(c, a)`. -/
noncomputable def starInCircuit (a b c d : Q)
    (hba : b ≠ a) (hca : c ≠ a) (hdb : d ≠ b) : LayeredCircuit Q :=
  [[cxGate d b hdb], [cxGate b a hba], [cxGate d b hdb, cxGate c a hca]]

theorem isValidLayeredCircuit_starInCircuit [DecidableEq Q] {a b c d : Q}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsValidLayeredCircuit (starInCircuit a b c d hab.symm hac.symm hbd.symm) := by
  rw [isValidLayeredCircuit_iff]; intro L hL
  simp only [starInCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · simp [isDisjointLayer_iff]
  · simp [isDisjointLayer_iff]
  · rw [isDisjointLayer_iff, List.pairwise_cons]
    refine ⟨fun g hg ↦ ?_, by simp⟩
    rw [List.mem_singleton] at hg; subst hg
    simp only [cxGate_eq, LocalGate.support_two, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hcd.symm, had.symm⟩, ⟨hbc, hab.symm⟩⟩

@[simp]
theorem depth_starInCircuit {a b c d : Q} (hba : b ≠ a) (hca : c ≠ a) (hdb : d ≠ b) :
    (starInCircuit a b c d hba hca hdb).depth = 3 := by
  simp [starInCircuit]

theorem isLocalLayeredCircuit_starInCircuit {dist : Q → Q → ℕ} {r : ℕ} {a b c d : Q}
    (hba : b ≠ a) (hca : c ≠ a) (hdb : d ≠ b)
    (d_ba : dist b a ≤ r) (d_ca : dist c a ≤ r) (d_db : dist d b ≤ r) :
    IsLocalLayeredCircuit dist r (starInCircuit a b c d hba hca hdb) := by
  rw [isLocalLayeredCircuit_iff]; intro L hL g hg q₁ q₂ _ U hEq
  simp only [starInCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · rw [List.mem_singleton] at hg; subst hg; rw [cxGate_eq] at hEq; cases hEq; exact d_db
  · rw [List.mem_singleton] at hg; subst hg; rw [cxGate_eq] at hEq; cases hEq; exact d_ba
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> (rw [cxGate_eq] at hEq; cases hEq; assumption)

/-- `starInCircuit a b c d` implements the exact unitary `cxLayerMatrix [(b, a), (c, a), (d, a)]`.
-/
theorem starInCircuit_matrix [Fintype Q] [DecidableEq Q] {a b c d : Q}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (starInCircuit a b c d hab.symm hac.symm hbd.symm).matrix =
      cxLayerMatrix [(b, a), (c, a), (d, a)] := by
  have hL : (starInCircuit a b c d hab.symm hac.symm hbd.symm).matrix =
      (cxGate c a hac.symm).matrix * ((cxGate d b hbd.symm).matrix *
        ((cxGate b a hab.symm).matrix * ((cxGate d b hbd.symm).matrix * 1))) := by
    simp [starInCircuit, Matrix.mul_assoc]
  have hR : cxLayerMatrix [(b, a), (c, a), (d, a)] =
      (cxGate d a had.symm).matrix * ((cxGate c a hac.symm).matrix *
        ((cxGate b a hab.symm).matrix * 1)) := by
    rw [cxLayerMatrix_cons, dite_eq_left hab.symm, cxLayerMatrix_cons, dite_eq_left hac.symm,
      cxLayerMatrix_cons, dite_eq_left had.symm, cxLayerMatrix_nil, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
  have hid : (1 : Matrix (Q → Bool) (Q → Bool) ℂ) =
      Matrix.of fun y x ↦ if y = x then (1 : ℂ) else 0 := by
    ext y x; simp [Matrix.one_apply]
  rw [hL, hR, hid, cxGate_mul_perm, cxGate_mul_perm, cxGate_mul_perm, cxGate_mul_perm,
    cxGate_mul_perm, cxGate_mul_perm, cxGate_mul_perm]
  ext y x; simp only [Matrix.of_apply]
  congr 1; congr 1; funext q
  simp only [cxPerm_apply]
  by_cases hqa : q = a
  · rw [hqa]
    simp only [Function.update_apply, ↓reduceIte, hab, hab.symm, hac.symm, had.symm, hbc.symm,
      hbd.symm]
    cases x a <;> cases x b <;> cases x c <;> cases x d <;> decide
  · by_cases hqb : q = b
    · rw [hqb]
      simp only [Function.update_apply, ↓reduceIte, hab, hab.symm, hac.symm, had.symm, hbc.symm,
        hbd.symm]
      cases x b <;> cases x d <;> decide
    · simp [Function.update_apply, hqa, hqb]

/-- Support of `starOutCircuit a b c d` is contained in `{a, b, c, d}`. -/
theorem mem_starOutCircuit_support [DecidableEq Q] {a b c d : Q}
    {hab : a ≠ b} {hac : a ≠ c} {hbd : b ≠ d} {L : GateLayer Q}
    (hL : L ∈ starOutCircuit a b c d hab hac hbd) {g : LocalGate Q} (hg : g ∈ L)
    {q : Q} (hq : q ∈ g.support) : q = a ∨ q = b ∨ q = c ∨ q = d := by
  simp only [starOutCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · rw [List.mem_singleton] at hg; subst hg; simp [cxGate_eq] at hq; tauto
  · rw [List.mem_singleton] at hg; subst hg; simp [cxGate_eq] at hq; tauto
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> (simp [cxGate_eq] at hq; tauto)

/-- Support of `starInCircuit a b c d` is contained in `{a, b, c, d}`. -/
theorem mem_starInCircuit_support [DecidableEq Q] {a b c d : Q}
    {hba : b ≠ a} {hca : c ≠ a} {hdb : d ≠ b} {L : GateLayer Q}
    (hL : L ∈ starInCircuit a b c d hba hca hdb) {g : LocalGate Q} (hg : g ∈ L)
    {q : Q} (hq : q ∈ g.support) : q = a ∨ q = b ∨ q = c ∨ q = d := by
  simp only [starInCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · rw [List.mem_singleton] at hg; subst hg; simp [cxGate_eq] at hq; tauto
  · rw [List.mem_singleton] at hg; subst hg; simp [cxGate_eq] at hq; tauto
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> (simp [cxGate_eq] at hq; tauto)

/-- Zip a list of circuits in parallel layer-by-layer. -/
def zipAllLayers : List (LayeredCircuit Q) → LayeredCircuit Q
  | [] => []
  | C :: Cs => zipLayers C (zipAllLayers Cs)

theorem depth_zipAllLayers_le (Cs : List (LayeredCircuit Q)) (d : ℕ)
    (hd : ∀ C ∈ Cs, C.depth ≤ d) : (zipAllLayers Cs).depth ≤ d := by
  induction Cs with
  | nil => simp [zipAllLayers]
  | cons C Cs ih =>
    rw [zipAllLayers, depth_zipLayers]
    exact max_le (hd C (List.mem_cons_self ..)) (ih fun C' hC' ↦ hd C' (List.mem_cons_of_mem _ hC'))

theorem isLocalLayeredCircuit_zipAllLayers {dist : Q → Q → ℕ} {r : ℕ}
    (Cs : List (LayeredCircuit Q)) (hloc : ∀ C ∈ Cs, IsLocalLayeredCircuit dist r C) :
    IsLocalLayeredCircuit dist r (zipAllLayers Cs) := by
  induction Cs with
  | nil => rw [zipAllLayers, isLocalLayeredCircuit_iff]; intro _ h; cases h
  | cons C Cs ih =>
    exact isLocalLayeredCircuit_zipLayers (hloc C (List.mem_cons_self ..))
      (ih fun C' hC' ↦ hloc C' (List.mem_cons_of_mem _ hC'))

theorem mem_zipAllLayers_support [DecidableEq Q] (Cs : List (LayeredCircuit Q))
    {L : GateLayer Q} (hL : L ∈ zipAllLayers Cs) {g : LocalGate Q} (hg : g ∈ L)
    {q : Q} (hq : q ∈ g.support) :
    ∃ C ∈ Cs, ∃ L' ∈ C, ∃ g' ∈ L', q ∈ g'.support := by
  induction Cs generalizing L g with
  | nil => cases hL
  | cons C Cs ih =>
    rw [zipAllLayers] at hL
    rcases mem_zipLayers_support C (zipAllLayers Cs) hL hg hq with
      ⟨L₁, h1, g₁, hg1, hq1⟩ | ⟨L₂, h2, g₂, hg2, hq2⟩
    · exact ⟨C, List.mem_cons_self .., L₁, h1, g₁, hg1, hq1⟩
    · obtain ⟨C', hC', L', hL', g', hg', hq'⟩ := ih h2 hg2 hq2
      exact ⟨C', List.mem_cons_of_mem _ hC', L', hL', g', hg', hq'⟩

theorem isValidLayeredCircuit_zipAllLayers [DecidableEq Q] (Cs : List (LayeredCircuit Q))
    (hvalid : ∀ C ∈ Cs, IsValidLayeredCircuit C)
    (hdisj : Cs.Pairwise fun C₁ C₂ ↦
      ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support) :
    IsValidLayeredCircuit (zipAllLayers Cs) := by
  induction Cs with
  | nil => rw [zipAllLayers, isValidLayeredCircuit_iff]; intro _ h; cases h
  | cons C Cs ih =>
    rw [List.pairwise_cons] at hdisj
    refine isValidLayeredCircuit_zipLayers (hvalid C (List.mem_cons_self ..))
      (ih (fun C' hC' ↦ hvalid C' (List.mem_cons_of_mem _ hC')) hdisj.2) ?_
    intro L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
    rw [Finset.disjoint_left]; intro q hq1 hq2
    obtain ⟨C', hC', L', hL', g', hg', hq'⟩ := mem_zipAllLayers_support Cs hL₂ hg₂ hq2
    exact Finset.disjoint_left.mp (hdisj.1 C' hC' L₁ hL₁ L' hL' g₁ hg₁ g' hg') hq1 hq'

theorem matrix_zipAllLayers_of_disjoint [Fintype Q] [DecidableEq Q] (Cs : List (LayeredCircuit Q))
    (hdisj : Cs.Pairwise fun C₁ C₂ ↦
      ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support) :
    (zipAllLayers Cs).matrix = (Cs.reverse.map LayeredCircuit.matrix).prod := by
  induction Cs with
  | nil => simp [zipAllLayers]
  | cons C Cs ih =>
    rw [List.pairwise_cons] at hdisj
    rw [zipAllLayers, matrix_zipLayers_of_disjoint, ih hdisj.2, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
    intro L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
    rw [Finset.disjoint_left]; intro q hq1 hq2
    obtain ⟨C', hC', L', hL', g', hg', hq'⟩ := mem_zipAllLayers_support Cs hL₂ hg₂ hq2
    exact Finset.disjoint_left.mp (hdisj.1 C' hC' L₁ hL₁ L' hL' g₁ hg₁ g' hg') hq1 hq'

/-- XOR sum over a finite type equals `false` if the support has even cardinality. -/
theorem bool_sum_eq_false_of_even_card {α : Type*} [Fintype α]
    (f : α → Bool) (heven : Even (Finset.univ.filter fun a ↦ f a = true).card) :
    ∑ a : α, f a = false := by
  have h1 : ∑ a : α, f a = ∑ _a ∈ Finset.univ.filter (fun a ↦ f a = true), true := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ f a = true)]
    have h0 : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ f a = true), f a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have := (Finset.mem_filter.mp ha).2; cases h : f a <;> simp_all; rfl
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2
  rw [h1, Finset.sum_const]
  obtain ⟨k, hk⟩ := heven
  rw [hk, ← two_mul]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, add_smul, ih]
    decide

end CommutingCXTools

end Papers.arxiv_2511_10839
