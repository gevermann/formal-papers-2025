/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Erika Ábrahám, "A Variant
   of Non-uniform Cylindrical Algebraic Decomposition for Real Quantifier Elimination",
   arXiv:2508.00505, https://arxiv.org/abs/2508.00505. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00505.NuCAD

/-!
# Quantifier Alternation and Real Quantifier Elimination via NuCAD (Algorithms 6–7)

This module formalizes Section 4 of the paper (`main.tex:898-979`):

- **Maximal quantifier-block peeling (`peelSameQuant`)**: groups leading identical quantifiers
  `∃ x_{k+1} ⋯ ∃ x_{i'}. ψ` or `∀ x_{k+1} ⋯ ∀ x_{i'}. ψ`, strictly decreasing `quantDepth` and
  preserving the Collins polynomial tower `formulaTower`.
- **Algorithm 7 (`nucadQuantifier`)**: quantifier-block solver (`main.tex:923-964`) with early
  termination when `(Q = ∃ ∧ t = true) ∨ (Q = ∀ ∧ t = false)`, proved terminating by well-founded
  recursion on `fiberCellCount` and proved sound under the exact asymmetric invariant
  `QuantBoxOutcome` (Formalization Note #4).
- **Algorithm 6 (`nucadRecurse`)**: top-level recursive cell/truth evaluator (`main.tex:898-918`)
  dispatching between Algorithm 4 (`chooseEnclosingCell`) and Algorithm 7 (`nucadQuantifier`),
  proved terminating on `φ.quantDepth` and sound for every `φ : PrenexFormula k` and `s ∈ ℝᵏ`.
- **Full prenex NuCAD & headline theorems**:
  - `nucadFullPrenex` and `nucadFullFreeSpace`: Section 4 Version B (`nucad_full` with
    `nucad_recurse`),
  - `nucad_decide_sentence`: complete decision procedure for real closed-field sentences (`k = 0`),
  - `nucad_decide_sat`: complete satisfiability decision procedure for quantifier-free `QFFormula`,
  - `nucad_quantifier_elimination`: full real quantifier elimination producing both a truth-
    invariant Definition 3.1 `NuCADTree 0 k` and an equivalent quantifier-free `QFFormula k`.
-/

public section

namespace Papers.arxiv_2508_00505

open Set

/-! ### Maximal homogeneous quantifier-block peeling -/

/-- The result of peeling a maximal leading block of identical quantifiers from a prenex formula
with `k` free variables. -/
structure QuantBlock (k : ℕ) where
  /-- Number of free variables `i'` of the inner subformula (`k ≤ inner`). -/
  inner : ℕ
  /-- Witness that `k ≤ inner`. -/
  le_inner : k ≤ inner
  /-- Remaining prenex subformula after removing the leading quantifier block. -/
  body : PrenexFormula inner

/-- Peel all leading quantifiers equal to `q` from a prenex formula `φ`. -/
def peelSameQuant (q : Quantifier) : {k : ℕ} → PrenexFormula k → QuantBlock k
  | k, .qf m => ⟨k, le_rfl, .qf m⟩
  | k, .quant q' body =>
      match q, q' with
      | .existsQ, .existsQ =>
          let b := peelSameQuant .existsQ body
          ⟨b.inner, Nat.le_of_succ_le b.le_inner, b.body⟩
      | .forallQ, .forallQ =>
          let b := peelSameQuant .forallQ body
          ⟨b.inner, Nat.le_of_succ_le b.le_inner, b.body⟩
      | .existsQ, .forallQ => ⟨k, le_rfl, .quant .forallQ body⟩
      | .forallQ, .existsQ => ⟨k, le_rfl, .quant .existsQ body⟩

/-- Peeling leading quantifiers does not increase `quantDepth`. -/
theorem peelSameQuant_quantDepth_le (q : Quantifier) :
    ∀ {k : ℕ} (φ : PrenexFormula k), (peelSameQuant q φ).body.quantDepth ≤ φ.quantDepth
  | _, .qf _ => le_rfl
  | _, .quant q' body => by
      cases q <;> cases q'
      · exact (peelSameQuant_quantDepth_le .existsQ body).trans (Nat.le_succ _)
      · exact le_rfl
      · exact le_rfl
      · exact (peelSameQuant_quantDepth_le .forallQ body).trans (Nat.le_succ _)

/-- Peeling leading quantifiers preserves `totalVars`. -/
theorem peelSameQuant_totalVars (q : Quantifier) :
    ∀ {k : ℕ} (φ : PrenexFormula k), (peelSameQuant q φ).body.totalVars = φ.totalVars
  | _, .qf _ => rfl
  | _, .quant q' body => by
      cases q <;> cases q'
      · exact peelSameQuant_totalVars .existsQ body
      · rfl
      · rfl
      · exact peelSameQuant_totalVars .forallQ body

/-- Peeling leading quantifiers preserves the polynomial sets of `formulaTower` at every level. -/
theorem peelSameQuant_formulaTower_polys (q : Quantifier) :
    ∀ {k : ℕ} (φ : PrenexFormula k) (j : ℕ) (hj : j ≤ (peelSameQuant q φ).body.totalVars),
      (formulaTower (peelSameQuant q φ).body).polys j hj =
        (formulaTower φ).polys j (peelSameQuant_totalVars q φ ▸ hj)
  | _, .qf _, _, _ => rfl
  | _, .quant q' body, j, hj => by
      cases q <;> cases q'
      · rw [formulaTower_quant]
        exact peelSameQuant_formulaTower_polys .existsQ body j hj
      · rfl
      · rfl
      · rw [formulaTower_quant]
        exact peelSameQuant_formulaTower_polys .forallQ body j hj

/-- Exact existential semantics of `peelSameQuant .existsQ`. -/
theorem peelSameQuant_eval_exists :
    ∀ {k : ℕ} (φ : PrenexFormula k) (s : Fin k → ℝ),
      φ.eval s ↔
        ∃ r : Fin (peelSameQuant .existsQ φ).inner → ℝ,
          projPrefix k (peelSameQuant .existsQ φ).le_inner r = s ∧
          (peelSameQuant .existsQ φ).body.eval r
  | k, .qf m, s => by
      simp only [peelSameQuant, projPrefix_self, exists_eq_left, PrenexFormula.eval]
  | k, .quant q' body, s => by
      cases q' with
      | forallQ =>
        change (PrenexFormula.quant .forallQ body).eval s ↔
          ∃ r : Fin k → ℝ, projPrefix k le_rfl r = s ∧ (PrenexFormula.quant .forallQ body).eval r
        simp only [projPrefix_self, exists_eq_left]
      | existsQ =>
        change (∃ a : ℝ, body.eval (Fin.snoc s a)) ↔
          ∃ r : Fin (peelSameQuant .existsQ body).inner → ℝ,
            projPrefix k (Nat.le_of_succ_le (peelSameQuant .existsQ body).le_inner) r = s ∧
            (peelSameQuant .existsQ body).body.eval r
        constructor
        · rintro ⟨a, ha⟩
          obtain ⟨r, hr, hbody⟩ := (peelSameQuant_eval_exists body (Fin.snoc s a)).1 ha
          refine ⟨r, ?_, hbody⟩
          rw [← projPrefix_comp (Nat.le_succ k) (peelSameQuant .existsQ body).le_inner,
            hr, projPrefix_eq_init, Fin.init_snoc]
        · rintro ⟨r, hr, hbody⟩
          refine ⟨projPrefix (k + 1) (peelSameQuant .existsQ body).le_inner r (Fin.last k),
            (peelSameQuant_eval_exists body _).2 ⟨r, ?_, hbody⟩⟩
          have hinit : Fin.init (projPrefix (k + 1) (peelSameQuant .existsQ body).le_inner r) =
              s := by
            rw [← projPrefix_eq_init, projPrefix_comp, hr]
          rw [← hinit, Fin.snoc_init_self]

/-- Exact universal semantics of `peelSameQuant .forallQ`. -/
theorem peelSameQuant_eval_forall :
    ∀ {k : ℕ} (φ : PrenexFormula k) (s : Fin k → ℝ),
      φ.eval s ↔
        ∀ r : Fin (peelSameQuant .forallQ φ).inner → ℝ,
          projPrefix k (peelSameQuant .forallQ φ).le_inner r = s →
          (peelSameQuant .forallQ φ).body.eval r
  | k, .qf m, s => by
      simp only [peelSameQuant, projPrefix_self, forall_eq, PrenexFormula.eval]
  | k, .quant q' body, s => by
      cases q' with
      | existsQ =>
        change (PrenexFormula.quant .existsQ body).eval s ↔
          ∀ r : Fin k → ℝ, projPrefix k le_rfl r = s → (PrenexFormula.quant .existsQ body).eval r
        simp only [projPrefix_self, forall_eq]
      | forallQ =>
        change (∀ a : ℝ, body.eval (Fin.snoc s a)) ↔
          ∀ r : Fin (peelSameQuant .forallQ body).inner → ℝ,
            projPrefix k (Nat.le_of_succ_le (peelSameQuant .forallQ body).le_inner) r = s →
            (peelSameQuant .forallQ body).body.eval r
        constructor
        · intro hall r hr
          have ha := hall (projPrefix (k + 1) (peelSameQuant .forallQ body).le_inner r (Fin.last k))
          have hinit : Fin.init (projPrefix (k + 1) (peelSameQuant .forallQ body).le_inner r) =
              s := by
            rw [← projPrefix_eq_init, projPrefix_comp, hr]
          refine (peelSameQuant_eval_forall body _).1 ha r ?_
          rw [← hinit, Fin.snoc_init_self]
        · intro hall a
          refine (peelSameQuant_eval_forall body (Fin.snoc s a)).2 fun r hr ↦ hall r ?_
          rw [← projPrefix_comp (Nat.le_succ k) (peelSameQuant .forallQ body).le_inner,
            hr, projPrefix_eq_init, Fin.init_snoc]

/-! ### Algorithm 7 (`nucad_quantifier`) and asymmetric invariant (Formalization Note #4) -/

/-- Early-exit condition of Algorithm 7 (lines 934 and 955, `main.tex:934, 955`):
`(Q = ∃ ∧ t = true) ∨ (Q = ∀ ∧ t = false)`. -/
@[expose]
def Quantifier.isEarlyExit : Quantifier → Bool → Bool
  | .existsQ, t => t
  | .forallQ, t => !t

/-- Exhaustive return value of Algorithm 7 (line 962, `main.tex:962`): `false` for `∃`, `true` for
`∀`. -/
@[expose]
def Quantifier.exhaustiveResult : Quantifier → Bool
  | .existsQ => false
  | .forallQ => true

private theorem eq_exhaustiveResult_of_isEarlyExit_false {Q : Quantifier} {t : Bool}
    (h : Q.isEarlyExit t = false) : t = Q.exhaustiveResult := by
  cases Q <;> cases t <;> simp [Quantifier.isEarlyExit, Quantifier.exhaustiveResult] at h ⊢

/-- Exact asymmetric postcondition of Algorithm 7 (`nucad_quantifier`, Formalization Note #4,
`main.tex:927-964`):
- On early exit (`Q.isEarlyExit t = true`), every `s' ∈ C(P_out, s)` has a *global* witness
  `y ∈ ℝ^{top}` above `s'` with `φ(y) ↔ t = true` (independent of `box`, justifying lines 935–939
  and 955–957).
- On exhaustive return (`Q.isEarlyExit t = false`, i.e., `t = Q.exhaustiveResult`), for every
  connected cell `B ⊆ C(P_out, s)` containing `s` with `box.ValidOver B`, every `y ∈ box.boxSet B`
  satisfies `φ(y) ↔ t = true`. -/
def QuantBoxOutcome {base top : ℕ} (Q : Quantifier) (φ : PrenexFormula top) (h : base ≤ top)
    (box : SymbolicBox base top) (s : Fin base → ℝ)
    (P_out : Finset (MvPolynomial (Fin base) ℚ)) (t : Bool) : Prop :=
  if Q.isEarlyExit t then
    ∀ s' ∈ maxSignInvariantCell P_out s,
      ∃ y : Fin top → ℝ, projPrefix base h y = s' ∧ (φ.eval y ↔ t = true)
  else
    ∀ (B : Set (Fin base → ℝ)),
      IsCell B → s ∈ B → B ⊆ maxSignInvariantCell P_out s → box.ValidOver B →
      ∀ y ∈ box.boxSet B, (φ.eval y ↔ t = true)

/-- Loop helper implementing lines 952–963 of Algorithm 7 (`main.tex:952-963`): evaluates
`f q hq` over split subboxes `q ∈ L`, returning immediately on the first early-exit outcome and
otherwise accumulating `P_acc := P_acc ∪ P'` and returning `(P_acc, Q.exhaustiveResult)`. -/
private noncomputable def foldQuantCalls {base top : ℕ} (Q : Quantifier) :
    (L : List (SymbolicBox base top)) →
    ((q : SymbolicBox base top) → q ∈ L → Finset (MvPolynomial (Fin base) ℚ) × Bool) →
    Finset (MvPolynomial (Fin base) ℚ) →
    Finset (MvPolynomial (Fin base) ℚ) × Bool
  | [], _, P_acc => (P_acc, Q.exhaustiveResult)
  | q :: rest, f, P_acc =>
      let res_q := f q List.mem_cons_self
      if Q.isEarlyExit res_q.2 then
        res_q
      else
        foldQuantCalls Q rest (fun q' hq' ↦ f q' (List.mem_cons_of_mem q hq'))
          (P_acc ∪ res_q.1)

private theorem foldQuantCalls_spec {base top : ℕ} (Q : Quantifier) :
    ∀ (L : List (SymbolicBox base top))
      (f : (q : SymbolicBox base top) → q ∈ L → Finset (MvPolynomial (Fin base) ℚ) × Bool)
      (P_acc : Finset (MvPolynomial (Fin base) ℚ)),
      (∃ q, ∃ hq : q ∈ L, foldQuantCalls Q L f P_acc = f q hq ∧
        Q.isEarlyExit (f q hq).2 = true) ∨
      ((foldQuantCalls Q L f P_acc).2 = Q.exhaustiveResult ∧
        P_acc ⊆ (foldQuantCalls Q L f P_acc).1 ∧
        (∀ q hq, Q.isEarlyExit (f q hq).2 = false ∧
          (f q hq).1 ⊆ (foldQuantCalls Q L f P_acc).1) ∧
        (∀ S, P_acc ⊆ S → (∀ q hq, (f q hq).1 ⊆ S) → (foldQuantCalls Q L f P_acc).1 ⊆ S))
  | [], _, P_acc => by
      right
      refine ⟨rfl, Subset.rfl, fun _ hq ↦ (by cases hq), fun _ hP _ ↦ hP⟩
  | q₀ :: rest, f, P_acc => by
      unfold foldQuantCalls
      dsimp only
      by_cases hex : Q.isEarlyExit (f q₀ List.mem_cons_self).2 = true
      · simp only [hex, ↓reduceIte]
        exact Or.inl ⟨q₀, List.mem_cons_self, rfl, hex⟩
      · have hne : Q.isEarlyExit (f q₀ List.mem_cons_self).2 = false :=
          Bool.eq_false_iff.2 hex
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rcases foldQuantCalls_spec Q rest (fun q' h ↦ f q' (List.mem_cons_of_mem q₀ h))
            (P_acc ∪ (f q₀ List.mem_cons_self).1) with
          ⟨q, hq, hEq, hEarly⟩ | ⟨ht, hPacc, hall, hsub⟩
        · exact Or.inl ⟨q, List.mem_cons_of_mem q₀ hq, hEq, hEarly⟩
        · right
          refine ⟨ht, Finset.subset_union_left.trans hPacc, fun q hq ↦ ?_, fun S hPS hfS ↦ ?_⟩
          · rcases List.mem_cons.1 hq with rfl | hq'
            · exact ⟨hne, Finset.subset_union_right.trans hPacc⟩
            · exact hall q hq'
          · exact hsub S (Finset.union_subset hPS (hfS q₀ List.mem_cons_self)) fun q' hq' ↦
              hfS q' (List.mem_cons_of_mem q₀ hq')

/-- **Algorithm 7 (`nucad_quantifier`, `main.tex:923-964`)**: explores `box : SymbolicBox base top`
above `s ∈ ℝ^{base}` for quantifier `Q ∈ {∃, ∀}` using body evaluator `solveBody`.
If a sample yields the witnessing polarity (`∃/true` or `∀/false`), returns the unconstrained
single-cell projection immediately (lines 934–940); otherwise splits `box` around the constructed
cell and recurses over `splitBox` with early exit (lines 942–963). Terminates unconditionally by
well-founded recursion on `fiberCellCount T h s box`. -/
noncomputable def nucadQuantifier {base top : ℕ} (Q : Quantifier) (T : PolyTower top)
    (solveBody : (Fin top → ℝ) → Finset (MvPolynomial (Fin top) ℚ) × Bool)
    (hSolve_sub : ∀ r, (solveBody r).1 ⊆ T.polys top le_rfl)
    (h : base ≤ top) (s : Fin base → ℝ) (box : SymbolicBox base top)
    (hbox_adapt : box.AdaptedTo T le_rfl)
    (hbox_valid : box.ValidOver (towerCADCell T base h s)) :
    Finset (MvPolynomial (Fin base) ℚ) × Bool :=
  let Es := towerCADCell T base h s
  have hEs_mem : Es ∈ towerCAD T base h := (towerCADCell_spec T base h s).1
  have hs_Es : s ∈ Es := (towerCADCell_spec T base h s).2
  have hEs_cell : IsCell Es := ((towerCAD_spec T base h).1 Es hEs_mem).1
  let r : Fin top → ℝ := Classical.choose (hbox_valid.exists_sample hs_Es)
  have hr_spec : r ∈ box.boxSet Es ∧ projPrefix base box.le_top r = s :=
    Classical.choose_spec (hbox_valid.exists_sample hs_Es)
  let bodyRes := solveBody r
  let P_body := bodyRes.1
  let t := bodyRes.2
  if Q.isEarlyExit t then
    -- Early exit (lines 934–940): unconstrained single-cell projection over `SymbolicBox.univ`.
    ((constructCellInBox (SymbolicBox.univ base top h) P_body r).2, t)
  else
    -- Box-constrained single-cell construction and splitting (lines 942–963).
    let cellRes := constructCellInBox box P_body r
    let box' := cellRes.1
    let P_base := cellRes.2
    have hcell_adapt := constructCellInBox_adaptedTo T le_rfl box P_body r hbox_adapt (hSolve_sub r)
    have hEs_sub_base : Es ⊆ maxSignInvariantCell P_base (projPrefix base box.le_top r) :=
      hr_spec.2.symm ▸ towerCAD_subset_maxSignInvariantCell T base h hcell_adapt.2 hEs_mem hs_Es
    let Q_sub := splitBox r box box'
    have hsplit := splitBox_spec box P_body r hEs_cell
      (hr_spec.2.symm ▸ hs_Es) hbox_valid hr_spec.1 hEs_sub_base
    foldQuantCalls Q Q_sub (fun q hq ↦
      have hq_adapt : q.AdaptedTo T le_rfl :=
        splitBox_adaptedTo T le_rfl r box box' hbox_adapt hcell_adapt.1 q hq
      have hq_valid : q.ValidOver Es := (hsplit.1 q hq).1
      nucadQuantifier Q T solveBody hSolve_sub h s q hq_adapt hq_valid) P_base
termination_by fiberCellCount T h s box
decreasing_by
  have hcell_spec := constructCellInBox_spec box P_body r hEs_cell
    (hr_spec.2.symm ▸ hs_Es) hr_spec.1 hEs_sub_base
  exact fiberCellCount_lt_of_disjoint_sub T h s hcell_adapt.1 hcell_spec.1
    hcell_spec.2.1 (hsplit.1 q hq).2 ((List.pairwise_cons.1 hsplit.2.1).1 q hq).symm

/-- **Soundness of Algorithm 7 (`nucadQuantifier_spec`)**: for any sound `solveBody` on `T`,
`(P_out, t) := nucadQuantifier Q T solveBody ...` satisfies `P_out ⊆ T.polys base h` and
`QuantBoxOutcome Q φ h box s P_out t`. -/
theorem nucadQuantifier_spec {base top : ℕ} (Q : Quantifier) (T : PolyTower top)
    (φ : PrenexFormula top)
    (solveBody : (Fin top → ℝ) → Finset (MvPolynomial (Fin top) ℚ) × Bool)
    (hSolve_sub : ∀ r, (solveBody r).1 ⊆ T.polys top le_rfl)
    (hSolve_sound : ∀ r, ∀ y ∈ maxSignInvariantCell (solveBody r).1 r,
      (φ.eval y ↔ (solveBody r).2 = true))
    (h : base ≤ top) (s : Fin base → ℝ) (box : SymbolicBox base top)
    (hbox_adapt : box.AdaptedTo T le_rfl)
    (hbox_valid : box.ValidOver (towerCADCell T base h s)) :
    let res := nucadQuantifier Q T solveBody hSolve_sub h s box hbox_adapt hbox_valid
    res.1 ⊆ T.polys base h ∧ QuantBoxOutcome Q φ h box s res.1 res.2 := by
  dsimp only
  rw [nucadQuantifier]
  set Es := towerCADCell T base h s
  have hEs_mem : Es ∈ towerCAD T base h := (towerCADCell_spec T base h s).1
  have hs_Es : s ∈ Es := (towerCADCell_spec T base h s).2
  have hEs_cell : IsCell Es := ((towerCAD_spec T base h).1 Es hEs_mem).1
  set r : Fin top → ℝ := Classical.choose (hbox_valid.exists_sample hs_Es)
  have hr_spec : r ∈ box.boxSet Es ∧ projPrefix base box.le_top r = s :=
    Classical.choose_spec (hbox_valid.exists_sample hs_Es)
  set P_body := (solveBody r).1
  set t := (solveBody r).2
  by_cases hex : Q.isEarlyExit t = true
  · -- Early exit (lines 934–940):
    simp only [hex, ↓reduceIte]
    set ubox : SymbolicBox base top := SymbolicBox.univ base top h
    have hu_adapt : ubox.AdaptedTo T le_rfl := SymbolicBox.adaptedTo_univ T top h le_rfl
    have hcell_u := constructCellInBox_adaptedTo T le_rfl ubox P_body r hu_adapt (hSolve_sub r)
    refine ⟨hcell_u.2, ?_⟩
    unfold QuantBoxOutcome
    simp only [hex, ↓reduceIte]
    intro s' hs'
    set B : Set (Fin base → ℝ) :=
      maxSignInvariantCell (constructCellInBox ubox P_body r).2 s
    have hBcell : IsCell B := isCell_maxSignInvariantCell _ s
    have hrB : projPrefix base ubox.le_top r ∈ B :=
      hr_spec.2.symm ▸ mem_maxSignInvariantCell_self _ s
    have hr_ubox : r ∈ ubox.boxSet B := by
      rw [boxSet_univ_eq_preimage]
      exact hrB
    have hBsub : B ⊆ maxSignInvariantCell (constructCellInBox ubox P_body r).2
        (projPrefix base ubox.le_top r) := hr_spec.2.symm ▸ Subset.rfl
    have hspec_u := constructCellInBox_spec ubox P_body r hBcell hrB hr_ubox hBsub
    have hs'_proj : s' ∈ projSet base ubox.le_top ((constructCellInBox ubox P_body r).1.boxSet B) :=
      hspec_u.2.2.2.1.symm ▸ hs'
    obtain ⟨y, hy_box, hy_proj⟩ := hs'_proj
    exact ⟨y, hy_proj, hSolve_sound r y (hspec_u.2.2.1 hy_box)⟩
  · -- Non-early-exit branch (lines 942–963):
    have hne : Q.isEarlyExit t = false := Bool.eq_false_iff.2 hex
    have ht_exh : t = Q.exhaustiveResult := eq_exhaustiveResult_of_isEarlyExit_false hne
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    set cellRes := constructCellInBox box P_body r
    set box' := cellRes.1
    set P_base := cellRes.2
    have hcell_adapt := constructCellInBox_adaptedTo T le_rfl box P_body r hbox_adapt (hSolve_sub r)
    have hEs_sub_base : Es ⊆ maxSignInvariantCell P_base (projPrefix base box.le_top r) :=
      hr_spec.2.symm ▸ towerCAD_subset_maxSignInvariantCell T base h hcell_adapt.2 hEs_mem hs_Es
    set Q_sub := splitBox r box box'
    have hsplit_Es := splitBox_spec box P_body r hEs_cell
      (hr_spec.2.symm ▸ hs_Es) hbox_valid hr_spec.1 hEs_sub_base
    let f : (q : SymbolicBox base top) → q ∈ Q_sub → Finset (MvPolynomial (Fin base) ℚ) × Bool :=
      fun q hq ↦
        have hq_adapt : q.AdaptedTo T le_rfl :=
          splitBox_adaptedTo T le_rfl r box box' hbox_adapt hcell_adapt.1 q hq
        have hq_valid : q.ValidOver Es := (hsplit_Es.1 q hq).1
        nucadQuantifier Q T solveBody hSolve_sub h s q hq_adapt hq_valid
    have hIH (q : SymbolicBox base top) (hq : q ∈ Q_sub) :
        (f q hq).1 ⊆ T.polys base h ∧ QuantBoxOutcome Q φ h q s (f q hq).1 (f q hq).2 := by
      have hq_adapt : q.AdaptedTo T le_rfl :=
        splitBox_adaptedTo T le_rfl r box box' hbox_adapt hcell_adapt.1 q hq
      have hq_valid : q.ValidOver Es := (hsplit_Es.1 q hq).1
      exact nucadQuantifier_spec Q T φ solveBody hSolve_sub hSolve_sound h s q hq_adapt hq_valid
    rcases foldQuantCalls_spec Q Q_sub f P_base with
      ⟨q, hq, hEq, hEarly⟩ | ⟨ht_out, hPbase_sub, hall, hsub_T⟩
    · -- Recursive early exit (lines 955–957):
      rw [hEq]
      refine ⟨(hIH q hq).1, ?_⟩
      have hq_out := (hIH q hq).2
      unfold QuantBoxOutcome at hq_out ⊢
      simp only [hEarly, ↓reduceIte] at hq_out ⊢
      exact hq_out
    · -- Exhaustive return (lines 962–963):
      have hPout_sub : (foldQuantCalls Q Q_sub f P_base).1 ⊆ T.polys base h :=
        hsub_T (T.polys base h) hcell_adapt.2 fun q hq ↦ (hIH q hq).1
      refine ⟨hPout_sub, ?_⟩
      have hexh_false : Q.isEarlyExit Q.exhaustiveResult = false := by cases Q <;> rfl
      unfold QuantBoxOutcome
      rw [ht_out]
      simp only [hexh_false, Bool.false_eq_true, ↓reduceIte]
      intro B hBcell hsB hBsub hbox_B y hy_box
      have hBsub_base : B ⊆ maxSignInvariantCell P_base (projPrefix base box.le_top r) :=
        hr_spec.2.symm ▸ hBsub.trans (maxSignInvariantCell_mono hPbase_sub s)
      have hr_box_B : r ∈ box.boxSet B :=
        mem_boxSet_of_mem_base box hr_spec.1 (hr_spec.2.symm ▸ hsB)
      have hcell_B := constructCellInBox_spec box P_body r hBcell
        (hr_spec.2.symm ▸ hsB) hr_box_B hBsub_base
      have hsplit_B := splitBox_spec box P_body r hBcell
        (hr_spec.2.symm ▸ hsB) hbox_B hr_box_B hBsub_base
      have hdec := isDecompositionOf_iff.1 hsplit_B.2.2.isDecompositionOf
      obtain ⟨C, ⟨q, hq, rfl⟩, hyq⟩ := mem_sUnion.1 (hdec.2.2.2 ▸ hy_box)
      rcases List.mem_cons.1 hq with rfl | hqQ
      · rw [← ht_exh]
        exact hSolve_sound r y (hcell_B.2.2.1 hyq)
      · have hq_not_early : Q.isEarlyExit (f q hqQ).2 = false := (hall q hqQ).1
        have hq_t : (f q hqQ).2 = Q.exhaustiveResult :=
          eq_exhaustiveResult_of_isEarlyExit_false hq_not_early
        have hBq : B ⊆ maxSignInvariantCell (f q hqQ).1 s :=
          hBsub.trans (maxSignInvariantCell_mono (hall q hqQ).2 s)
        have hq_out := (hIH q hqQ).2
        unfold QuantBoxOutcome at hq_out
        simp only [hq_not_early, Bool.false_eq_true, ↓reduceIte] at hq_out
        rw [← hq_t]
        exact hq_out B hBcell hsB hBq (hsplit_B.1 q hqQ).1 y hyq
termination_by fiberCellCount T h s box
decreasing_by
  have hcell_spec_Es := constructCellInBox_spec box P_body r hEs_cell
    (hr_spec.2.symm ▸ hs_Es) hr_spec.1 hEs_sub_base
  exact fiberCellCount_lt_of_disjoint_sub T h s hcell_adapt.1 hcell_spec_Es.1
    hcell_spec_Es.2.1 (hsplit_Es.1 q hq).2 ((List.pairwise_cons.1 hsplit_Es.2.1).1 q hq).symm

/-- Specializing `QuantBoxOutcome` to the unbounded box `SymbolicBox.univ` recovers exact
quantifier-block truth invariance on `C(P_out, s)`. -/
theorem quantBoxOutcome_univ_iff {base top : ℕ} (Q : Quantifier) (φ : PrenexFormula top)
    (h : base ≤ top) (s : Fin base → ℝ) (P_out : Finset (MvPolynomial (Fin base) ℚ)) (t : Bool)
    (hout : QuantBoxOutcome Q φ h (SymbolicBox.univ base top h) s P_out t) :
    ∀ s' ∈ maxSignInvariantCell P_out s,
      (match Q with
       | .existsQ => ∃ y : Fin top → ℝ, projPrefix base h y = s' ∧ φ.eval y
       | .forallQ => ∀ y : Fin top → ℝ, projPrefix base h y = s' → φ.eval y) ↔ t = true := by
  intro s' hs'
  unfold QuantBoxOutcome at hout
  cases Q with
  | existsQ =>
    cases t with
    | true =>
      simp only [Quantifier.isEarlyExit, ↓reduceIte] at hout
      obtain ⟨y, hy_proj, hy_ev⟩ := hout s' hs'
      exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨y, hy_proj, hy_ev.2 trivial⟩⟩
    | false =>
      simp only [Quantifier.isEarlyExit, Bool.false_eq_true, ↓reduceIte] at hout
      have hBcell : IsCell (maxSignInvariantCell P_out s) := isCell_maxSignInvariantCell P_out s
      have hall := hout (maxSignInvariantCell P_out s) hBcell
        (mem_maxSignInvariantCell_self P_out s) Subset.rfl
        (SymbolicBox.validOver_univ hBcell top h)
      refine ⟨fun ⟨y, hy_proj, hy_ev⟩ ↦ ?_, fun hcontra ↦ by cases hcontra⟩
      have hy_u : y ∈ (SymbolicBox.univ base top h).boxSet (maxSignInvariantCell P_out s) := by
        rw [boxSet_univ_eq_preimage, mem_preimage, hy_proj]
        exact hs'
      exact ((hall y hy_u).1 hy_ev).elim
  | forallQ =>
    cases t with
    | false =>
      simp only [Quantifier.isEarlyExit, Bool.not_false, ↓reduceIte] at hout
      obtain ⟨y, hy_proj, hy_ev⟩ := hout s' hs'
      refine ⟨fun hall ↦ ?_, fun hcontra ↦ by cases hcontra⟩
      exact hy_ev.1 (hall y hy_proj)
    | true =>
      simp only [Quantifier.isEarlyExit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout
      have hBcell : IsCell (maxSignInvariantCell P_out s) := isCell_maxSignInvariantCell P_out s
      have hall := hout (maxSignInvariantCell P_out s) hBcell
        (mem_maxSignInvariantCell_self P_out s) Subset.rfl
        (SymbolicBox.validOver_univ hBcell top h)
      refine ⟨fun _ ↦ rfl, fun _ y hy_proj ↦ ?_⟩
      have hy_u : y ∈ (SymbolicBox.univ base top h).boxSet (maxSignInvariantCell P_out s) := by
        rw [boxSet_univ_eq_preimage, mem_preimage, hy_proj]
        exact hs'
      exact (hall y hy_u).2 trivial

/-! ### Algorithm 6 (`nucad_recurse`) -/

/-- Core certified implementation of Algorithm 6 (`nucad_recurse`, `main.tex:898-918`): returns
`(P, t)` together with its tower containment `P ⊆ (formulaTower φ).polys k` and truth invariance
`∀ s' ∈ C(P, s), φ.eval s' ↔ t = true`, terminating cleanly by well-founded recursion on
`φ.quantDepth`. -/
private noncomputable def nucadRecurseCore {k : ℕ} (φ : PrenexFormula k) (s : Fin k → ℝ) :
    { res : Finset (MvPolynomial (Fin k) ℚ) × Bool //
      res.1 ⊆ (formulaTower φ).polys k φ.le_totalVars ∧
      ∀ s' ∈ maxSignInvariantCell res.1 s, (φ.eval s' ↔ res.2 = true) } := by
  classical
  exact
    if hdec : (φ.partialEval s).IsValid ∨ (φ.partialEval s).IsUnsat then
      ⟨chooseEnclosingCell φ s,
        subset_formulaTower_of_embed φ φ.le_totalVars (chooseEnclosingCell_spec φ s hdec).2,
        (chooseEnclosingCell_spec φ s hdec).1⟩
    else
      match φ with
      | .qf m =>
          ⟨chooseEnclosingCell (.qf m) s,
            subset_formulaTower_of_embed (.qf m) le_rfl
              (chooseEnclosingCell_spec (.qf m) s (qf_partialEval_valid_or_unsat m s)).2,
            (chooseEnclosingCell_spec (.qf m) s (qf_partialEval_valid_or_unsat m s)).1⟩
      | .quant q body =>
          let blk := peelSameQuant q body
          let hki : k ≤ blk.inner := Nat.le_of_succ_le blk.le_inner
          let T : PolyTower blk.inner := (formulaTower blk.body).truncate blk.body.le_totalVars
          have hE_cell : IsCell (towerCADCell T k hki s) :=
            ((towerCAD_spec T k hki).1 _ (towerCADCell_spec T k hki s).1).1
          have hlt_depth : blk.body.quantDepth < (PrenexFormula.quant q body).quantDepth :=
            Nat.lt_succ_of_le (peelSameQuant_quantDepth_le q body)
          let solveBody : (Fin blk.inner → ℝ) → Finset (MvPolynomial (Fin blk.inner) ℚ) × Bool :=
            fun r ↦ (nucadRecurseCore blk.body r).1
          have hSolve_sub : ∀ r, (solveBody r).1 ⊆ T.polys blk.inner le_rfl := fun r ↦ by
            rw [PolyTower.truncate_polys]
            exact (nucadRecurseCore blk.body r).2.1
          have hSolve_sound : ∀ r, ∀ y ∈ maxSignInvariantCell (solveBody r).1 r,
              (blk.body.eval y ↔ (solveBody r).2 = true) :=
            fun r ↦ (nucadRecurseCore blk.body r).2.2
          let res := nucadQuantifier q T solveBody hSolve_sub hki s
            (SymbolicBox.univ k blk.inner hki)
            (SymbolicBox.adaptedTo_univ T blk.inner hki le_rfl)
            (SymbolicBox.validOver_univ hE_cell blk.inner hki)
          have hspec := nucadQuantifier_spec q T blk.body solveBody hSolve_sub hSolve_sound hki s
            (SymbolicBox.univ k blk.inner hki)
            (SymbolicBox.adaptedTo_univ T blk.inner hki le_rfl)
            (SymbolicBox.validOver_univ hE_cell blk.inner hki)
          have hP_sub : res.1 ⊆ (formulaTower (PrenexFormula.quant q body)).polys k
              (PrenexFormula.quant q body).le_totalVars := by
            have h1 := hspec.1
            rw [PolyTower.truncate_polys] at h1
            rw [peelSameQuant_formulaTower_polys q body k
              (hki.trans blk.body.le_totalVars)] at h1
            rw [formulaTower_quant]
            exact h1
          have hsound : ∀ s' ∈ maxSignInvariantCell res.1 s,
              ((PrenexFormula.quant q body).eval s' ↔ res.2 = true) := by
            intro s' hs'
            have hq_iff := quantBoxOutcome_univ_iff q blk.body hki s res.1 res.2 hspec.2 s' hs'
            cases q with
            | existsQ =>
              have hev := peelSameQuant_eval_exists (PrenexFormula.quant .existsQ body) s'
              exact hev.trans hq_iff
            | forallQ =>
              have hev := peelSameQuant_eval_forall (PrenexFormula.quant .forallQ body) s'
              exact hev.trans hq_iff
          ⟨res, hP_sub, hsound⟩
termination_by φ.quantDepth

/-- **Algorithm 6 (`nucad_recurse`, `main.tex:898-918`)**: given any prenex formula
`φ : PrenexFormula k` and sample point `s ∈ ℝᵏ`, returns `(P, t)` where `P ⊆ ℚ[x₁, …, xₖ]` and
`t ∈ Bool` such that `φ` is truth-invariant with value `t` on `C(P, s)`. -/
noncomputable def nucadRecurse {k : ℕ} (φ : PrenexFormula k) (s : Fin k → ℝ) :
    Finset (MvPolynomial (Fin k) ℚ) × Bool :=
  (nucadRecurseCore φ s).1

/-- **Soundness of Algorithm 6 (`nucadRecurse_spec`)**: for every `φ : PrenexFormula k` and
`s ∈ ℝᵏ`, `(P, t) := nucadRecurse φ s` satisfies `P ⊆ (formulaTower φ).polys k` and
`∀ s' ∈ C(P, s), φ.eval s' ↔ t = true`. -/
theorem nucadRecurse_spec {k : ℕ} (φ : PrenexFormula k) (s : Fin k → ℝ) :
    (nucadRecurse φ s).1 ⊆ (formulaTower φ).polys k φ.le_totalVars ∧
    ∀ s' ∈ maxSignInvariantCell (nucadRecurse φ s).1 s,
      (φ.eval s' ↔ (nucadRecurse φ s).2 = true) :=
  (nucadRecurseCore φ s).2

/-! ### Full prenex NuCAD (Section 4) and headline theorems -/

/-- **Algorithm 5 Version B instantiated with Algorithm 6 (`nucadFullPrenex`, `main.tex:799-856`,
974–979)**: constructs a truth-invariant NuCAD over `B × I_{base+1} × ⋯ × I_k` for any prenex
formula `φ : PrenexFormula k` with `base ≤ k`. -/
noncomputable def nucadFullPrenex {base k : ℕ} (φ : PrenexFormula k) (h : base ≤ k)
    (s : Fin base → ℝ) (box : SymbolicBox base k)
    (hbox_adapt : box.AdaptedTo ((formulaTower φ).truncate φ.le_totalVars) le_rfl)
    (hbox_valid : box.ValidOver
      (towerCADCell ((formulaTower φ).truncate φ.le_totalVars) base h s)) :
    Finset (MvPolynomial (Fin base) ℚ) × NuCADTree base k :=
  nucadFullOver ((formulaTower φ).truncate φ.le_totalVars) (nucadRecurse φ)
    (fun r ↦ by rw [PolyTower.truncate_polys]; exact (nucadRecurse_spec φ r).1)
    h s box hbox_adapt hbox_valid

/-- **Soundness of `nucadFullPrenex`**: `nucadFullPrenex` produces `(P_out, tree)` with
`P_out ⊆ (formulaTower φ).polys base` such that over every connected rational-semialgebraic
`B ⊆ C(P_out, s)` containing `s` with `box.ValidOver B`, `tree` represents a truth-invariant
`IsNuCADAboveOver base h (box.boxSet B)` for `φ` (upgrading to Definition 4.1 `IsNuCADOver` when
`IsLocallyCylindrical B`). -/
theorem nucadFullPrenex_spec {base k : ℕ} (φ : PrenexFormula k) (h : base ≤ k)
    (s : Fin base → ℝ) (box : SymbolicBox base k)
    (hbox_adapt : box.AdaptedTo ((formulaTower φ).truncate φ.le_totalVars) le_rfl)
    (hbox_valid : box.ValidOver
      (towerCADCell ((formulaTower φ).truncate φ.le_totalVars) base h s)) :
    let res := nucadFullPrenex φ h s box hbox_adapt hbox_valid
    res.1 ⊆ (formulaTower φ).polys base (h.trans φ.le_totalVars) ∧
    ∀ (B : Set (Fin base → ℝ)),
      IsCell B → IsQSemialgebraic B → s ∈ B →
      B ⊆ maxSignInvariantCell res.1 s → box.ValidOver B →
      IsNuCADAboveOver base h (box.boxSet B) (res.2.denoteCells B h B) ∧
      res.2.RepresentsTruth B h B φ := by
  unfold nucadFullPrenex
  have hspec := nucadFullOver_spec ((formulaTower φ).truncate φ.le_totalVars) φ (nucadRecurse φ)
    (fun r ↦ by rw [PolyTower.truncate_polys]; exact (nucadRecurse_spec φ r).1)
    (fun r ↦ (nucadRecurse_spec φ r).2) h s box hbox_adapt hbox_valid
  exact ⟨by simpa only [PolyTower.truncate_polys] using hspec.1, hspec.2⟩

/-- **Free-variable space NuCAD (`nucadFullFreeSpace`, `main.tex:978`)**: constructs a complete
Definition 3.1 truth-invariant `NuCADTree 0 k` of the entire parameter space `ℝᵏ` for any prenex
formula `φ : PrenexFormula k` by running `nucadFullPrenex` at `base = 0` on `SymbolicBox.univ`. -/
noncomputable def nucadFullFreeSpace {k : ℕ} (φ : PrenexFormula k) : NuCADTree 0 k :=
  let T : PolyTower k := (formulaTower φ).truncate φ.le_totalVars
  let hE_cell : IsCell (towerCADCell T 0 (Nat.zero_le k) Fin.elim0) :=
    ((towerCAD_spec T 0 (Nat.zero_le k)).1 _ (towerCADCell_spec T 0 (Nat.zero_le k) Fin.elim0).1).1
  (nucadFullPrenex φ (Nat.zero_le k) Fin.elim0 (SymbolicBox.univ 0 k (Nat.zero_le k))
    (SymbolicBox.adaptedTo_univ T k (Nat.zero_le k) le_rfl)
    (SymbolicBox.validOver_univ hE_cell k (Nat.zero_le k))).2

/-- **Soundness and Completeness of `nucadFullFreeSpace`**: for every prenex formula
`φ : PrenexFormula k`, `tree := nucadFullFreeSpace φ` represents a truth-invariant Definition 3.1
NuCAD of `ℝᵏ` whose `trueSet` is `{s ∈ ℝᵏ | φ.eval s}`. -/
theorem nucadFullFreeSpace_spec {k : ℕ} (φ : PrenexFormula k) :
    let tree := nucadFullFreeSpace φ
    IsNuCAD Set.univ (tree.denoteCells Set.univ (Nat.zero_le k) Set.univ) ∧
    tree.RepresentsTruth Set.univ (Nat.zero_le k) Set.univ φ ∧
    tree.trueSet Set.univ (Nat.zero_le k) Set.univ = {s | φ.eval s} := by
  dsimp only [nucadFullFreeSpace]
  set T : PolyTower k := (formulaTower φ).truncate φ.le_totalVars
  set box : SymbolicBox 0 k := SymbolicBox.univ 0 k (Nat.zero_le k)
  have hE_cell : IsCell (towerCADCell T 0 (Nat.zero_le k) Fin.elim0) :=
    ((towerCAD_spec T 0 (Nat.zero_le k)).1 _ (towerCADCell_spec T 0 (Nat.zero_le k) Fin.elim0).1).1
  have hspec := (nucadFullPrenex_spec φ (Nat.zero_le k) Fin.elim0 box
    (SymbolicBox.adaptedTo_univ T k (Nat.zero_le k) le_rfl)
    (SymbolicBox.validOver_univ hE_cell k (Nat.zero_le k))).2
  have huniv_cell : IsCell (Set.univ : Set (Fin 0 → ℝ)) :=
    ⟨⟨Fin.elim0, mem_univ _⟩, isPreconnected_univ⟩
  have huniv_semi : IsQSemialgebraic (Set.univ : Set (Fin 0 → ℝ)) :=
    isQSemialgebraic_iff.2 ⟨.tt, by ext; simp⟩
  obtain ⟨hNu, hRep⟩ := hspec Set.univ huniv_cell huniv_semi (mem_univ _)
    (fun x _ ↦ by
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      rw [hx]
      exact mem_maxSignInvariantCell_self _ Fin.elim0)
    (SymbolicBox.validOver_univ huniv_cell k (Nat.zero_le k))
  have hbox_univ : box.boxSet Set.univ = Set.univ := by
    rw [boxSet_univ_eq_preimage, preimage_univ]
  rw [hbox_univ] at hNu
  have hNuCAD : IsNuCAD Set.univ _ := (isNuCADAboveOver_iff.1 hNu).1.to_isNuCAD
  refine ⟨hNuCAD, hRep, ?_⟩
  have hcov : ⋃₀ _ = (Set.univ : Set (Fin k → ℝ)) :=
    (isDecompositionOf_iff.1 hNuCAD.isDecompositionOf).2.2.2
  rw [NuCADNode.trueSet_eq_of_cover hcov hRep]
  ext x
  simp

/-- **Headline Theorem 1 (Real Closed-Field Decision Procedure via NuCAD)**:
for any closed prenex sentence `φ : PrenexFormula 0` (arbitrary quantifier alternations),
Algorithm 6 (`nucadRecurse φ Fin.elim0`) decides `φ.eval Fin.elim0`. -/
theorem nucad_decide_sentence (φ : PrenexFormula 0) :
    (nucadRecurse φ Fin.elim0).2 = true ↔ φ.eval Fin.elim0 :=
  ((nucadRecurse_spec φ Fin.elim0).2 Fin.elim0 (mem_maxSignInvariantCell_self _ _)).symm

/-- Existential closure `∃ x₁ ⋯ ∃ xₙ. φ` of a prenex formula with `n` free variables. -/
def existsClosure : {n : ℕ} → PrenexFormula n → PrenexFormula 0
  | 0, φ => φ
  | _ + 1, φ => existsClosure (.quant .existsQ φ)

/-- Semantics of `existsClosure`: holds at `Fin.elim0` iff there exists an assignment satisfying
`φ`. -/
theorem eval_existsClosure_iff :
    ∀ {n : ℕ} (φ : PrenexFormula n),
      (existsClosure φ).eval Fin.elim0 ↔ ∃ s : Fin n → ℝ, φ.eval s
  | 0, φ => by
      simp only [existsClosure]
      exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨s, hs⟩ ↦ by rwa [Subsingleton.elim Fin.elim0 s]⟩
  | k + 1, φ => by
      simp only [existsClosure]
      rw [eval_existsClosure_iff (.quant .existsQ φ)]
      simp only [PrenexFormula.eval]
      constructor
      · rintro ⟨s, r, hsr⟩
        exact ⟨Fin.snoc s r, hsr⟩
      · rintro ⟨y, hy⟩
        exact ⟨Fin.init y, y (Fin.last k), by simpa only [Fin.snoc_init_self] using hy⟩

/-- **Headline Theorem 2 (Quantifier-Free Satisfiability via NuCAD)**:
for any quantifier-free formula `m : QFFormula n`, both Algorithm 6 applied to
`existsClosure (.qf m)` and Algorithm 5 Version A (`nucadFullQF m`) decide satisfiability
`∃ s : Fin n → ℝ, m.eval s`. -/
theorem nucad_decide_sat {n : ℕ} (m : QFFormula n) :
    ((nucadRecurse (existsClosure (.qf m)) Fin.elim0).2 = true ↔ ∃ s : Fin n → ℝ, m.eval s) ∧
    (((nucadFullQF m).trueSet Set.univ (Nat.zero_le n) Set.univ).Nonempty ↔
      ∃ s : Fin n → ℝ, m.eval s) := by
  refine ⟨(nucad_decide_sentence (existsClosure (.qf m))).trans
    (eval_existsClosure_iff (.qf m)), ?_⟩
  rw [(nucadFullQF_spec m).2.2]
  rfl

/-- **Headline Theorem 3 (Real Quantifier Elimination via NuCAD)**:
for EVERY prenex formula `φ : PrenexFormula k` with arbitrary quantifier alternations:
1. `tree := nucadFullFreeSpace φ` is a complete truth-invariant Definition 3.1 NuCAD of `ℝᵏ`
   whose `trueSet` equals `{s ∈ ℝᵏ | φ.eval s}`;
2. There exists a quantifier-free formula `ψ : QFFormula k` over `ℚ[x₁, …, xₖ]` equivalent to `φ`
   on all of `ℝᵏ`: `∀ s : Fin k → ℝ, ψ.eval s ↔ φ.eval s`. -/
theorem nucad_quantifier_elimination {k : ℕ} (φ : PrenexFormula k) :
    let tree := nucadFullFreeSpace φ
    IsNuCAD Set.univ (tree.denoteCells Set.univ (Nat.zero_le k) Set.univ) ∧
    tree.RepresentsTruth Set.univ (Nat.zero_le k) Set.univ φ ∧
    tree.trueSet Set.univ (Nat.zero_le k) Set.univ = {s | φ.eval s} ∧
    ∃ ψ : QFFormula k, ∀ s : Fin k → ℝ, ψ.eval s ↔ φ.eval s := by
  classical
  obtain ⟨hNu, hRep, hTrue⟩ := nucadFullFreeSpace_spec φ
  refine ⟨hNu, hRep, hTrue, ?_⟩
  set tree := nucadFullFreeSpace φ
  set F : Finset (Set (Fin k → ℝ)) :=
    ((tree.denoteLabeledCells Set.univ (Nat.zero_le k) Set.univ).filter (·.2 = true)).map
      Prod.fst |>.toFinset
  have hEq : {s | φ.eval s} = ⋃ C ∈ F, C := by
    rw [← hTrue]
    ext s
    rw [NuCADNode.mem_trueSet_iff]
    simp only [mem_iUnion, exists_prop, F, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨C, hmem, hsC⟩
      exact ⟨C, ⟨(C, true), ⟨hmem, rfl⟩, rfl⟩, hsC⟩
    · rintro ⟨C, ⟨⟨C', b'⟩, ⟨hmem, hb⟩, rfl⟩, hsC⟩
      subst hb
      exact ⟨C', hmem, hsC⟩
  have hsemi : IsQSemialgebraic {s | φ.eval s} := by
    rw [hEq]
    refine isQSemialgebraic_biUnion_finset F id fun C hC ↦ ?_
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hC
    obtain ⟨⟨C', b'⟩, ⟨hmem, _⟩, rfl⟩ := hC
    exact hNu.isQSemialgebraic ((NuCADNode.mem_denoteCells_iff _ _ _ _ _).2 ⟨b', hmem⟩)
  obtain ⟨ψ, hψ⟩ := isQSemialgebraic_iff.1 hsemi
  refine ⟨ψ, fun s ↦ ?_⟩
  have hs := Set.ext_iff.1 hψ s
  simpa using hs

end Papers.arxiv_2508_00505
