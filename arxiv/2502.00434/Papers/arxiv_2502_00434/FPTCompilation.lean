module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.TseitinCompilation
public import Papers.arxiv_2502_00434.CNFFPTCompile
public import Papers.arxiv_2502_00434.SlimHierarchy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main FPT Compilation Theorems for Slim Constraint Systems

Formalization of `theorem:main_fpt_compile` (Section 3.1 / Section 4) and `theorem:intro_thm`
(Section 1) of Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*"Compilation and Fast Model Counting beyond CNF"* (`arXiv:2502.00434`):

1. **Slim constraint-system FPT compilation (`\label{theorem:main_fpt_compile}`)**:
   `main_fpt_compile` combines `exists_tseitinCNF_encoding_treewidth`, `cnf_fpt_compile`, and
   `forget_tseitin_variables` to compile any finite constraint system `F` of incidence treewidth
   at most `k` whose constraints are `h`-slim for complete SDNNFs into both a d-DNNF circuit `C_X`
   over `V` and a d-SDNNF circuit `C_Z` over the Tseitin variable space `V ⊕ Z` computing `F`,
   with gate count bounded by `2 ^ (3 * (k + 1) * (12 * h + 4) + 7) *
   (Fintype.card V + (2 * Fintype.card V * h + 1) * Fintype.card I +
    (6 * Fintype.card V * h + 1) * Fintype.card I)`.
2. **Bounded-residual characterization (`\label{theorem:intro_thm}`)**:
   `residualFun`, `HasBoundedResiduals`, `HasBoundedResiduals.hasCompleteOBDDWidthLe`, and
   `intro_fpt_compile` show that constraints with at most `w` residual functions under partial
   assignments to any subset of their scope are `w`-slim for complete OBDDs, hence
   `4 * w ^ 3`-slim for complete SDNNFs, yielding FPT compilation to d-DNNF and d-SDNNF.

## Source correspondence

- `\label{theorem:main_fpt_compile}` (`main.tex:476–478`): `main_fpt_compile`.
- `\label{theorem:intro_thm}` (`main.tex:148–150`): `HasBoundedResiduals`,
  `HasBoundedResiduals.hasCompleteOBDDWidthLe`, `intro_fpt_compile`.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Main FPT Compilation Theorem (`\label{theorem:main_fpt_compile}`) -/

section MainFPTCompile

/-- Gate-count bound for a circuit `D` structured by a valid vtree `τ` over `V` with SDNNF width
at most `h`: `D.numGates ≤ 2 * Fintype.card V * h`. -/
private lemma numGates_le_two_mul_card_mul_of_width {V : Type*} [Fintype V]
    {D : NNFCircuit V} {τ : Vtree V} {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (hval : τ.IsValid) {h : ℕ} (hw : D.sdnnfWidth τ lam ≤ h) :
    D.numGates ≤ 2 * Fintype.card V * h := by
  classical
  have h1 : D.numGates = ∑ p : {p : List Bool // p ∈ τ.ValidPos},
      (Finset.univ.filter fun g : Fin D.numGates ↦ lam g = p).card := by
    rw [← Finset.card_biUnion (fun p _ q _ hpq ↦ Finset.disjoint_filter.mpr
      fun g _ hgp hgq ↦ hpq (hgp.symm.trans hgq))]
    have huniv : Finset.univ.biUnion
        (fun p : {p : List Bool // p ∈ τ.ValidPos} ↦
          Finset.univ.filter fun g : Fin D.numGates ↦ lam g = p) = Finset.univ := by
      ext g; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have h2 : (∑ p : {p : List Bool // p ∈ τ.ValidPos},
      (Finset.univ.filter fun g : Fin D.numGates ↦ lam g = p).card) ≤
      ∑ _p : {p : List Bool // p ∈ τ.ValidPos}, h :=
    Finset.sum_le_sum fun p _ ↦ (D.card_fiber_le_sdnnfWidth τ lam p).trans hw
  have h3 : τ.vars.length ≤ Fintype.card V := (Vtree.isValid_iff.mp hval).length_le_card
  have h4 : Fintype.card {p : List Bool // p ∈ τ.ValidPos} ≤ 2 * Fintype.card V := by
    rw [Vtree.card_validPos]; omega
  calc
    D.numGates ≤ Fintype.card {p : List Bool // p ∈ τ.ValidPos} * h := by
      rw [h1]; exact h2.trans (by simp)
    _ ≤ 2 * Fintype.card V * h := Nat.mul_le_mul_right h h4

/-- Upper bound on the number of Tseitin clauses of a circuit `D` of size `D.numGates`. -/
private lemma card_tseitinClauseIdx_le {V : Type*} [DecidableEq V] (D : NNFCircuit V) :
    Fintype.card (TseitinClauseIdx D) ≤ 3 * D.numGates + 1 := by
  change Fintype.card (Option (Σ g : Fin D.numGates, Fin (tseitinGateClauses D g).length)) ≤ _
  simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
  have hle : (∑ g : Fin D.numGates, (tseitinGateClauses D g).length) ≤
      ∑ _g : Fin D.numGates, 3 :=
    Finset.sum_le_sum fun g _ ↦ length_tseitinGateClauses_le D g
  calc
    (∑ g : Fin D.numGates, (tseitinGateClauses D g).length) + 1
      ≤ (∑ _g : Fin D.numGates, 3) + 1 := Nat.add_le_add_right hle 1
    _ = 3 * D.numGates + 1 := by simp [Nat.mul_comm]

/-- **Main FPT Compilation Theorem (`\label{theorem:main_fpt_compile}`)**:
Let `F : ConstraintSystem V I` be a finite constraint system over a nonempty variable set `V` whose
constraints have nonempty scopes, admitting an incidence tree decomposition of width at most `k`.
If every constraint `c` of `F` is `h`-slim for complete SDNNFs, then `F` can be compiled into:
1. a d-DNNF circuit `C_X` over `V` computing `F`,
2. a d-SDNNF circuit `C_Z` over `V ⊕ Z` structured by a full vtree `τ` computing `F`,
both of size at most `2 ^ (3 * (k + 1) * (12 * h + 4) + 7) *
(Fintype.card V + (8 * Fintype.card V * h + 1) * Fintype.card I)`. -/
theorem main_fpt_compile {V I I₀ : Type*} [Fintype V] [Fintype I] [Finite I₀] [Nonempty V]
    (F : ConstraintSystem V I)
    (hne : ∀ c : I, (F.scope c).Nonempty)
    {T₀ : SimpleGraph I₀} {b₀ : I₀ → Set (V ⊕ I)} {k h : ℕ}
    (hTD₀ : F.incidenceGraph.IsTreeDecompositionOfWidthLe T₀ b₀ k)
    (hslim : ∀ (c : I) (τ : Vtree V), τ.IsOver (F.scope c : Set V) →
      HasCompleteSDNNFWidthLe (F.eval c) τ h) :
    ∃ (D : I → NNFCircuit V)
      (C_X : NNFCircuit V)
      (C_Z : NNFCircuit (V ⊕ Σ c : I, Fin (D c).numGates))
      (τ : Vtree (V ⊕ Σ c : I, Fin (D c).numGates))
      (lam : Fin C_Z.numGates → {p : List Bool // p ∈ τ.ValidPos}),
      τ.IsFullOver ∧
      C_X.IsDDNNF ∧
      C_Z.IsDSDNNF τ lam ∧
      C_X.numGates ≤ 2 ^ (3 * ((k + 1) * (12 * h + 4)) + 7) *
        (Fintype.card V + (8 * Fintype.card V * h + 1) * Fintype.card I) ∧
      C_Z.numGates ≤ 2 ^ (3 * ((k + 1) * (12 * h + 4)) + 7) *
        (Fintype.card V + (8 * Fintype.card V * h + 1) * Fintype.card I) ∧
      (∀ α : V → Bool, C_X.eval α = true ↔ F.satisfies α) ∧
      (∀ (α : V → Bool) (β : (Σ c : I, Fin (D c).numGates) → Bool),
        C_Z.eval (Sum.elim α β) = true ↔ F.satisfies α) := by
  classical
  -- Step 1: Construct `O(k · h)`-treewidth Tseitin CNF encoding.
  obtain ⟨D, N, T, B, hsat_iff, _, hTD_H, hD_width⟩ :=
    exists_tseitinCNF_encoding_treewidth F hne hTD₀ hslim
  have hD_sz : ∀ c : I, (D c).numGates ≤ 2 * Fintype.card V * h := fun c ↦ by
    obtain ⟨τc, lamc, hvalc, hwc⟩ := hD_width c
    exact numGates_le_two_mul_card_mul_of_width hvalc hwc
  -- Step 2: Compile the CNF encoding `familyTseitinCNF D` to d-SDNNF via `cnf_fpt_compile`.
  let H := familyTseitinCNF D
  have htw_H : H.incidenceGraph.HasTreewidthLe ((k + 1) * (12 * h + 4)) :=
    SimpleGraph.HasTreewidthLe.of_finite hTD_H
  obtain ⟨C, τ, lam, hfull, hds_C, hsz_C, hev_C⟩ := cnf_fpt_compile H htw_H
  -- Step 3: Trim and existentially forget the Tseitin auxiliary variables.
  have hcomp_C : ∀ (α : V → Bool) (β : (Σ c : I, Fin (D c).numGates) → Bool),
      C.eval (Sum.elim α β) = true ↔ (true = true ∧ H.satisfies (Sum.elim α β)) := fun α β ↦ by
    rw [hev_C (Sum.elim α β), CNFFormula.eval_eq_true_iff]
    simp
  obtain ⟨hX_dd, hX_le, hX_ev, hZ_ds, hZ_le, hZ_ev⟩ :=
    forget_tseitin_variables (fun _ : V → Bool ↦ true) D C τ hfull.1 lam hds_C hcomp_C
  have hcard_W :
      Fintype.card (V ⊕ Σ c : I, Fin (D c).numGates) +
      Fintype.card (Σ c : I, TseitinClauseIdx (D c)) ≤
      Fintype.card V + (8 * Fintype.card V * h + 1) * Fintype.card I := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have h1 : (∑ c : I, (D c).numGates) ≤ Fintype.card I * (2 * Fintype.card V * h) :=
      (Finset.sum_le_sum fun c _ ↦ hD_sz c).trans (by simp)
    have h2 : (∑ c : I, Fintype.card (TseitinClauseIdx (D c))) ≤
        Fintype.card I * (6 * Fintype.card V * h + 1) := by
      refine (Finset.sum_le_sum fun c _ ↦ ?_).trans
        (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
      have := card_tseitinClauseIdx_le (D c)
      have := hD_sz c
      nlinarith
    have hmul : Fintype.card I * (2 * Fintype.card V * h) +
        Fintype.card I * (6 * Fintype.card V * h + 1) =
        (8 * Fintype.card V * h + 1) * Fintype.card I := by ring
    omega
  have hsz_bound : C.numGates ≤ 2 ^ (3 * ((k + 1) * (12 * h + 4)) + 7) *
      (Fintype.card V + (8 * Fintype.card V * h + 1) * Fintype.card I) :=
    hsz_C.trans (Nat.mul_le_mul_left _ hcard_W)
  refine ⟨D, C.trim.existForget, C.trim.existForgetZ, τ,
    fun g ↦ lam (C.trimEmbed ⟨g.1, g.2⟩), hfull, hX_dd, hZ_ds,
    hX_le.trans hsz_bound, hZ_le.trans hsz_bound, ?_, ?_⟩
  · intro α
    rw [hX_ev α, Bool.true_and, decide_eq_true_eq]
    have hsat_ex : (∃ β, H.satisfies (Sum.elim α β)) ↔ F.satisfies α :=
      ⟨fun ⟨β, hb⟩ ↦ ((hsat_iff α β).mp hb).1,
       fun hf ↦ ⟨fun p ↦ (D p.1).evalGate α p.2, (hsat_iff α _).mpr ⟨hf, fun _ _ ↦ rfl⟩⟩⟩
    exact (exists_satisfies_familyTseitinCNF_iff D α).symm.trans hsat_ex
  · intro α β
    rw [hZ_ev α β, Bool.true_and, decide_eq_true_eq]
    have hsat_ex : (∃ β', H.satisfies (Sum.elim α β')) ↔ F.satisfies α :=
      ⟨fun ⟨β', hb⟩ ↦ ((hsat_iff α β').mp hb).1,
       fun hf ↦ ⟨fun p ↦ (D p.1).evalGate α p.2, (hsat_iff α _).mpr ⟨hf, fun _ _ ↦ rfl⟩⟩⟩
    exact (exists_satisfies_familyTseitinCNF_iff D α).symm.trans hsat_ex

end MainFPTCompile

/-! ### 2. Bounded-Residual Constraints and `\label{theorem:intro_thm}` -/

section IntroTheorem

/-- Residual Boolean function obtained from `f` by fixing variables in `Y` according to `α`. -/
def residualFun {V : Type*} [DecidableEq V] (f : (V → Bool) → Bool) (Y : Finset V)
    (α : V → Bool) : (V → Bool) → Bool :=
  fun β ↦ f (fun v ↦ if v ∈ Y then α v else β v)

/-- A Boolean function `f` with scope `sc` has at most `w` residual functions if for every subset
`Y ⊆ sc`, assigning variables in `Y` in all possible ways produces at most `w` distinct residual
functions. -/
def HasBoundedResiduals {V : Type*} [DecidableEq V] (f : (V → Bool) → Bool)
    (sc : Finset V) (w : ℕ) : Prop :=
  ∀ Y : Finset V, Y ⊆ sc → (Set.range (residualFun f Y)).ncard ≤ w

/-- **Myhill–Nerode Complete OBDD Construction**: if `f` depends only on `sc` and satisfies
`HasBoundedResiduals f sc w`, then `f` admits a complete `π`-OBDD of width at most `w` for every
variable ordering `π : Fin n ≃ V`. -/
theorem HasBoundedResiduals.hasCompleteOBDDWidthLe {V : Type*} [DecidableEq V]
    {f : (V → Bool) → Bool} {sc : Finset V} {w : ℕ}
    (hdep : ∀ α β : V → Bool, (∀ v ∈ sc, α v = β v) → f α = f β)
    (hres : HasBoundedResiduals f sc w) {n : ℕ} (π : Fin n ≃ V) :
    HasCompleteOBDDWidthLe f π w := by
  classical
  let _ : Fintype V := Fintype.ofEquiv (Fin n) π
  -- Prefix variable sets `pref i = {π j | j < i}` for `i : Fin (n + 1)`.
  let pref : Fin (n + 1) → Finset V := fun i ↦
    Finset.univ.filter fun v ↦ (π.symm v).val < i.val
  have hres_pref : ∀ i : Fin (n + 1), (Set.range (residualFun f (pref i))).ncard ≤ w := by
    intro i
    have hEq : Set.range (residualFun f (pref i)) = Set.range (residualFun f (pref i ∩ sc)) := by
      ext g
      simp only [Set.mem_range]
      refine exists_congr fun α ↦ ?_
      have hfun : residualFun f (pref i) α = residualFun f (pref i ∩ sc) α := by
        funext β
        exact hdep _ _ fun v hv ↦ by simp [Finset.mem_inter, hv]
      rw [hfun]
    rw [hEq]
    exact hres (pref i ∩ sc) Finset.inter_subset_right
  -- Equivalence relation on `V → Bool` identifying assignments with the same residual at level `i`.
  let R (i : Fin (n + 1)) : Setoid (V → Bool) :=
    ⟨fun α β ↦ residualFun f (pref i) α = residualFun f (pref i) β,
     ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩⟩
  let Q (i : Fin (n + 1)) := Quotient (R i)
  have hcard_Q : ∀ i : Fin (n + 1), Fintype.card (Q i) ≤ w := by
    intro i
    let φ : Q i → Set.range (residualFun f (pref i)) :=
      Quotient.lift (fun α ↦ ⟨residualFun f (pref i) α, ⟨α, rfl⟩⟩)
        (fun _ _ h ↦ Subtype.ext h)
    have hφ : Function.Injective φ := by
      intro x y hxy
      refine Quotient.inductionOn₂ x y (fun α β h ↦ Quotient.sound ?_) hxy
      exact congrArg Subtype.val h
    have hle := Fintype.card_le_of_injective φ hφ
    rw [← Nat.card_eq_fintype_card (α := Set.range (residualFun f (pref i))),
      Nat.card_coe_set_eq] at hle
    exact hle.trans (hres_pref i)
  let eqQ (i : Fin n) : Q i.castSucc ≃ Fin (Fintype.card (Q i.castSucc)) :=
    Fintype.equivFin (Q i.castSucc)
  let stepQ (i : Fin n) (b : Bool) : Q i.castSucc → Q i.succ :=
    Quotient.lift (fun α ↦ Quotient.mk (R i.succ) (Function.update α (π i) b))
      (fun α₁ α₂ h ↦ Quotient.sound (by
        funext β
        change f (fun v ↦ if v ∈ pref i.succ then Function.update α₁ (π i) b v else β v) =
               f (fun v ↦ if v ∈ pref i.succ then Function.update α₂ (π i) b v else β v)
        have h' := congrFun h (Function.update β (π i) b)
        have hsame : ∀ α, (fun v ↦ if v ∈ pref i.succ then Function.update α (π i) b v else β v) =
            (fun v ↦ if v ∈ pref i.castSucc then α v else Function.update β (π i) b v) := by
          intro α; funext v
          by_cases hv : v = π i
          · subst hv; simp [pref]
          · have hmem : v ∈ pref i.succ ↔ v ∈ pref i.castSucc := by
              simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
                Fin.val_castSucc]
              have hne : (π.symm v).val ≠ i.val := fun h ↦ hv (by
                have : π.symm v = i := Fin.ext h
                simpa using congrArg π this)
              omega
            simp [Function.update, hv, hmem]
        rw [hsame α₁, hsame α₂]; exact h'))
  let toNode (i : Fin (n + 1)) (q : Q i) :
      OBDDNode (fun j : Fin n ↦ Fintype.card (Q j.castSucc)) i :=
    if h : i.val < n then
      OBDDNode.ofFin h (eqQ ⟨i.val, h⟩ (show Q (⟨i.val, h⟩ : Fin n).castSucc from q))
    else
      OBDDNode.ofBool h (Quotient.liftOn q f fun α₁ α₂ hEq ↦ by
        have hpref : pref i = Finset.univ := by
          ext v; simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := (π.symm v).isLt; omega
        have h1 := congrFun hEq (fun _ ↦ false)
        simpa [residualFun, hpref] using h1)
  let B : CompleteOBDD V π :=
    { levelWidth := fun i ↦ Fintype.card (Q i.castSucc)
      root := toNode 0 (Quotient.mk (R 0) (fun _ ↦ false))
      low := fun i x ↦ toNode i.succ (stepQ i false ((eqQ i).symm x))
      high := fun i x ↦ toNode i.succ (stepQ i true ((eqQ i).symm x)) }
  have hreach : ∀ (α : V → Bool) (i : Fin (n + 1)),
      B.reachNode α i = toNode i (Quotient.mk (R i) α) := by
    intro α i
    refine Fin.induction ?_ ?_ i
    · rw [CompleteOBDD.reachNode_zero]
      change toNode 0 (Quotient.mk (R 0) (fun _ ↦ false)) = toNode 0 (Quotient.mk (R 0) α)
      congr 1
      apply Quotient.sound
      funext β
      have hpref0 : pref 0 = ∅ := by ext v; simp [pref]
      simp [residualFun, hpref0]
    · intro j ih
      rw [CompleteOBDD.reachNode_succ, ih]
      have hto : (toNode j.castSucc (Quotient.mk (R j.castSucc) α)).toFin j.isLt =
          eqQ j (Quotient.mk (R j.castSucc) α) := by
        simp [toNode, j.isLt]
      rw [hto]
      have hupd : stepQ j (α (π j)) (Quotient.mk (R j.castSucc) α) =
          Quotient.mk (R j.succ) α := by
        apply Quotient.sound
        funext β
        change f (fun v ↦ if v ∈ pref j.succ then Function.update α (π j) (α (π j)) v else β v) =
               f (fun v ↦ if v ∈ pref j.succ then α v else β v)
        simp
      cases hα : α (π j)
      · simp only [B, Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply]
        rw [← hα, hupd]
      · simp only [B, ↓reduceIte, Equiv.symm_apply_apply]
        rw [← hα, hupd]
  refine ⟨B, ?_, fun α ↦ ?_⟩
  · rw [CompleteOBDD.width_def]
    exact Finset.sup_le fun i _ ↦ hcard_Q i.castSucc
  · rw [B.eval_eq_toBool_reachNode_last α, hreach α (Fin.last n)]
    simp [toNode]

/-- Embed a `Vtree V` into `Vtree {v : V // v ∈ S}` whenever `τ.varSet ⊆ S`. -/
private def restrictVtree {V : Type*} {S : Set V} : (τ : Vtree V) → (τ.varSet ⊆ S) → Vtree S
  | .leaf v, h => .leaf ⟨v, h (by simp [Vtree.mem_varSet_iff])⟩
  | .node l r, h =>
    .node
      (restrictVtree l (fun v hv ↦ h (by
        rw [Vtree.mem_varSet_iff] at hv ⊢; simp [hv])))
      (restrictVtree r (fun v hv ↦ h (by
        rw [Vtree.mem_varSet_iff] at hv ⊢; simp [hv])))

private lemma restrictVtree_vars {V : Type*} {S : Set V} (τ : Vtree V) (h : τ.varSet ⊆ S) :
    (restrictVtree τ h).vars.map Subtype.val = τ.vars := by
  induction τ with
  | leaf v => simp [restrictVtree]
  | node l r ihl ihr =>
    rw [restrictVtree, Vtree.vars_node, Vtree.vars_node, List.map_append]
    exact congrArg₂ (· ++ ·) (ihl _) (ihr _)

private lemma restrictVtree_subtreeAt_some {V : Type*} {S : Set V} (τ : Vtree V)
    (h : τ.varSet ⊆ S) (p : List Bool) (t : Vtree V) (ht : τ.subtreeAt p = some t) :
    ∃ ht' : t.varSet ⊆ S, (restrictVtree τ h).subtreeAt p = some (restrictVtree t ht') := by
  induction τ generalizing p with
  | leaf v =>
    cases p with
    | nil =>
      simp only [Vtree.subtreeAt_nil, Option.some.injEq] at ht
      subst ht; exact ⟨h, rfl⟩
    | cons _ _ => simp at ht
  | node l r ihl ihr =>
    cases p with
    | nil =>
      simp only [Vtree.subtreeAt_nil, Option.some.injEq] at ht
      subst ht; exact ⟨h, rfl⟩
    | cons b rest =>
      cases b
      · simpa [restrictVtree] using ihl _ rest ht
      · simpa [restrictVtree] using ihr _ rest ht

private lemma restrictVtree_subtreeAt_none {V : Type*} {S : Set V} (τ : Vtree V)
    (h : τ.varSet ⊆ S) (p : List Bool) (ht : τ.subtreeAt p = none) :
    (restrictVtree τ h).subtreeAt p = none := by
  induction τ generalizing p with
  | leaf v =>
    cases p with
    | nil => simp at ht
    | cons _ _ => simp [restrictVtree]
  | node l r ihl ihr =>
    cases p with
    | nil => simp at ht
    | cons b rest =>
      cases b
      · simpa [restrictVtree] using ihl _ rest ht
      · simpa [restrictVtree] using ihr _ rest ht

private lemma restrictVtree_validPos {V : Type*} {S : Set V} (τ : Vtree V) (h : τ.varSet ⊆ S)
    (p : List Bool) : p ∈ (restrictVtree τ h).ValidPos ↔ p ∈ τ.ValidPos := by
  rw [Vtree.mem_validPos_iff, Vtree.mem_validPos_iff]
  cases hs : τ.subtreeAt p with
  | none => simp [restrictVtree_subtreeAt_none τ h p hs]
  | some t =>
    obtain ⟨ht', hsub⟩ := restrictVtree_subtreeAt_some τ h p t hs
    simp [hsub]

/-- Map literal variables of an `NNFCircuit` along `f : W → V`. -/
private def mapCircuitVars {W V : Type*} (f : W → V) (D : NNFCircuit W) : NNFCircuit V where
  numGates := D.numGates
  gates i := match D.gates i with
    | .const b => .const b
    | .lit w pos => .lit (f w) pos
    | .and g₁ g₂ => .and g₁ g₂
    | .or g₁ g₂ => .or g₁ g₂
  output := D.output

private lemma mapCircuitVars_evalGate {W V : Type*} (f : W → V) (D : NNFCircuit W)
    (α : V → Bool) (g : Fin D.numGates) :
    (mapCircuitVars f D).evalGate α g = D.evalGate (α ∘ f) g := by
  obtain ⟨k, hk⟩ := g
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk' : k < (mapCircuitVars f D).numGates := hk
    change (mapCircuitVars f D).evalGate α ⟨k, hk'⟩ = D.evalGate (α ∘ f) ⟨k, hk⟩
    cases hm : D.gates ⟨k, hk⟩ with
    | const b =>
      have hc : (mapCircuitVars f D).gates ⟨k, hk'⟩ = .const b := by simp [mapCircuitVars, hm]
      rw [NNFCircuit.evalGate_const hc, D.evalGate_const hm]
    | lit w pos =>
      have hc : (mapCircuitVars f D).gates ⟨k, hk'⟩ = .lit (f w) pos := by
        simp [mapCircuitVars, hm]
      rw [NNFCircuit.evalGate_lit hc, D.evalGate_lit hm]; rfl
    | and g₁ g₂ =>
      have hc : (mapCircuitVars f D).gates ⟨k, hk'⟩ = .and g₁ g₂ := by simp [mapCircuitVars, hm]
      have ih1 := ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk)
      have ih2 := ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)
      rw [NNFCircuit.evalGate_and hc, D.evalGate_and hm]
      exact congrArg₂ (· && ·) ih1 ih2
    | or g₁ g₂ =>
      have hc : (mapCircuitVars f D).gates ⟨k, hk'⟩ = .or g₁ g₂ := by simp [mapCircuitVars, hm]
      have ih1 := ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk)
      have ih2 := ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)
      rw [NNFCircuit.evalGate_or hc, D.evalGate_or hm]
      exact congrArg₂ (· || ·) ih1 ih2

/-- **Introduction Theorem (`\label{theorem:intro_thm}`)**:
Let `w` be a constant integer and `F` a finite constraint system over nonempty `V` with nonempty
constraint scopes and incidence treewidth at most `k`, such that every constraint `c` admits at
most `w` distinct residual functions under partial assignments to any subset of `F.scope c`.
Then `F` compiles into a d-DNNF circuit `C_X` over `V` and a d-SDNNF circuit `C_Z` over `V ⊕ Z`
of size `2 ^ O(w ^ 3 * (k + 1)) * poly(|F| + |V| + w)`. -/
theorem intro_fpt_compile {V I I₀ : Type*} [Fintype V] [Fintype I] [Finite I₀]
    [DecidableEq V] [Nonempty V]
    (F : ConstraintSystem V I)
    (hne : ∀ c : I, (F.scope c).Nonempty)
    {T₀ : SimpleGraph I₀} {b₀ : I₀ → Set (V ⊕ I)} {k w : ℕ}
    (hTD₀ : F.incidenceGraph.IsTreeDecompositionOfWidthLe T₀ b₀ k)
    (hres : ∀ c : I, HasBoundedResiduals (F.eval c) (F.scope c) w) :
    ∃ (D : I → NNFCircuit V)
      (C_X : NNFCircuit V)
      (C_Z : NNFCircuit (V ⊕ Σ c : I, Fin (D c).numGates))
      (τ : Vtree (V ⊕ Σ c : I, Fin (D c).numGates))
      (lam : Fin C_Z.numGates → {p : List Bool // p ∈ τ.ValidPos}),
      τ.IsFullOver ∧
      C_X.IsDDNNF ∧
      C_Z.IsDSDNNF τ lam ∧
      C_X.numGates ≤ 2 ^ (3 * ((k + 1) * (12 * (4 * w ^ 3) + 4)) + 7) *
        (Fintype.card V + (8 * Fintype.card V * (4 * w ^ 3) + 1) * Fintype.card I) ∧
      C_Z.numGates ≤ 2 ^ (3 * ((k + 1) * (12 * (4 * w ^ 3) + 4)) + 7) *
        (Fintype.card V + (8 * Fintype.card V * (4 * w ^ 3) + 1) * Fintype.card I) ∧
      (∀ α : V → Bool, C_X.eval α = true ↔ F.satisfies α) ∧
      (∀ (α : V → Bool) (β : (Σ c : I, Fin (D c).numGates) → Bool),
        C_Z.eval (Sum.elim α β) = true ↔ F.satisfies α) := by
  classical
  have hslim : ∀ (c : I) (τ : Vtree V), τ.IsOver (F.scope c : Set V) →
      HasCompleteSDNNFWidthLe (F.eval c) τ (4 * w ^ 3) := by
    intro c τ hτ
    let W := {v : V // v ∈ τ.varSet}
    let τW : Vtree W := restrictVtree τ (Set.Subset.refl _)
    have hτW_vars : τW.vars.map Subtype.val = τ.vars := restrictVtree_vars τ (Set.Subset.refl _)
    have hτW_full : τW.IsFullOver := by
      rw [Vtree.isFullOver_iff]
      refine ⟨List.Nodup.of_map Subtype.val (hτW_vars.symm ▸ Vtree.isValid_iff.mp hτ.1), fun u ↦ ?_⟩
      have hu : u.1 ∈ τ.vars := Vtree.mem_varSet_iff.mp u.2
      rw [← hτW_vars, List.mem_map] at hu
      rcases hu with ⟨u', hu', hval⟩
      exact Subtype.ext hval ▸ hu'
    let πW := hτW_full.varsEquiv
    have hπW_vars : τW.vars = List.ofFn πW := by
      refine List.ext_getElem (by simp [hτW_full.vars_length]) fun i hi _ ↦ ?_
      simp [πW, Vtree.IsFullOver.varsEquiv_apply]
    let fW : (W → Bool) → Bool := fun β ↦
      F.eval c (fun v ↦ if h : v ∈ τ.varSet then β ⟨v, h⟩ else false)
    have hfW_res : HasBoundedResiduals fW Finset.univ w := by
      intro Y _
      let YV : Finset V := Y.image Subtype.val
      have hYV_sub : YV ⊆ F.scope c := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
        exact Finset.mem_coe.mp (hτ.2 ▸ u.2)
      let ψ : (W → Bool) → (V → Bool) := fun β v ↦
        if h : v ∈ τ.varSet then β ⟨v, h⟩ else false
      let φ : Set.range (residualFun (F.eval c) YV) → Set.range (residualFun fW Y) :=
        fun g ↦ ⟨fun β ↦ g.1 (ψ β), by
          rcases g.2 with ⟨α, hα⟩
          refine ⟨fun u ↦ α u.1, ?_⟩
          funext β
          rw [← hα]
          simp only [residualFun, fW]
          exact F.depends_on_scope c _ _ fun v hv ↦ by
            have hvt : v ∈ τ.varSet := hτ.2.symm ▸ Finset.mem_coe.mpr hv
            have hmem : v ∈ YV ↔ (⟨v, hvt⟩ : W) ∈ Y :=
              ⟨fun h ↦ by
                rcases Finset.mem_image.mp h with ⟨u, hu, huv⟩
                exact (Subtype.ext huv : u = ⟨v, hvt⟩) ▸ hu,
               fun h ↦ Finset.mem_image.mpr ⟨⟨v, hvt⟩, h, rfl⟩⟩
            simp only [hvt, hmem, ψ, ↓reduceDIte]⟩
      have hsurj : Function.Surjective φ := by
        rintro ⟨g, α, rfl⟩
        let αV : V → Bool := fun v ↦ if h : v ∈ τ.varSet then α ⟨v, h⟩ else false
        refine ⟨⟨residualFun (F.eval c) YV αV, ⟨αV, rfl⟩⟩, Subtype.ext ?_⟩
        funext β
        simp only [φ, residualFun, fW]
        exact F.depends_on_scope c _ _ fun v hv ↦ by
          have hvt : v ∈ τ.varSet := hτ.2.symm ▸ Finset.mem_coe.mpr hv
          have hmem : v ∈ YV ↔ (⟨v, hvt⟩ : W) ∈ Y :=
            ⟨fun h ↦ by
              rcases Finset.mem_image.mp h with ⟨u, hu, huv⟩
              exact (Subtype.ext huv : u = ⟨v, hvt⟩) ▸ hu,
             fun h ↦ Finset.mem_image.mpr ⟨⟨v, hvt⟩, h, rfl⟩⟩
          simp only [hvt, hmem, αV, ψ, ↓reduceDIte]
      have h1 : (Set.range (residualFun fW Y)).ncard ≤
          (Set.range (residualFun (F.eval c) YV)).ncard := by
        have := Fintype.card_le_of_surjective φ hsurj
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq, Nat.card_coe_set_eq] at this
        exact this
      exact h1.trans (hres c YV hYV_sub)
    obtain ⟨B, hBw, hBev⟩ :=
      hfW_res.hasCompleteOBDDWidthLe
        (fun α β h ↦ by congr 1; funext u; exact h u (Finset.mem_univ u)) πW
    obtain ⟨DW, lamW, hcompW, _, hDWw, hDWev⟩ := B.toCompleteSDNNF τW hπW_vars
    let DV : NNFCircuit V := mapCircuitVars Subtype.val DW
    let lamV : Fin DV.numGates → {p : List Bool // p ∈ τ.ValidPos} := fun g ↦
      ⟨(lamW g).1, (restrictVtree_validPos τ (Set.Subset.refl _) (lamW g).1).mp (lamW g).2⟩
    have hcompV : DV.IsCompleteStructuredBy τ lamV := by
      refine ⟨?_, ?_, ?_⟩
      · intro g v pos hg
        dsimp only [DV, mapCircuitVars] at hg
        cases hm : DW.gates g with
        | const _ => rw [hm] at hg; cases hg
        | and _ _ => rw [hm] at hg; cases hg
        | or _ _ => rw [hm] at hg; cases hg
        | lit u b =>
          rw [hm] at hg; cases hg
          have hsub := hcompW.1 g u pos hm
          cases hs : τ.subtreeAt (lamW g).1 with
          | none =>
            have hnone := restrictVtree_subtreeAt_none τ (Set.Subset.refl _) (lamW g).1 hs
            rw [hnone] at hsub; cases hsub
          | some t =>
            obtain ⟨ht', hsub'⟩ :=
              restrictVtree_subtreeAt_some τ (Set.Subset.refl _) (lamW g).1 t hs
            rw [hsub'] at hsub
            have hleaf := Option.some.inj hsub
            cases t with
            | leaf x =>
              simp only [restrictVtree, Vtree.leaf.injEq] at hleaf
              exact congrArg (some ∘ Vtree.leaf) (congrArg Subtype.val hleaf)
            | node _ _ => simp [restrictVtree] at hleaf
      · intro g g₁ g₂ hg
        dsimp only [DV, mapCircuitVars] at hg
        cases hm : DW.gates g with
        | const _ => rw [hm] at hg; cases hg
        | lit _ _ => rw [hm] at hg; cases hg
        | and _ _ => rw [hm] at hg; cases hg
        | or a b =>
          rw [hm] at hg; cases hg
          have h := hcompW.2.1 g g₁ g₂ hm
          exact ⟨Subtype.ext (congrArg (fun x : {q : List Bool // q ∈ τW.ValidPos} ↦ x.1) h.1),
            Subtype.ext (congrArg (fun x : {q : List Bool // q ∈ τW.ValidPos} ↦ x.1) h.2)⟩
      · intro g g₁ g₂ hg
        dsimp only [DV, mapCircuitVars] at hg
        cases hm : DW.gates g with
        | const _ => rw [hm] at hg; cases hg
        | lit _ _ => rw [hm] at hg; cases hg
        | or _ _ => rw [hm] at hg; cases hg
        | and a b =>
          rw [hm] at hg; cases hg
          have h := hcompW.2.2 g g₁ g₂ hm
          refine ⟨?_, h.2⟩
          have hi := h.1
          rw [Vtree.isInternalPos_iff] at hi ⊢
          cases hs : τ.subtreeAt (lamW g).1 with
          | none =>
            have hnone := restrictVtree_subtreeAt_none τ (Set.Subset.refl _) (lamW g).1 hs
            rw [hnone] at hi; simp at hi
          | some t =>
            obtain ⟨ht', hsub'⟩ :=
              restrictVtree_subtreeAt_some τ (Set.Subset.refl _) (lamW g).1 t hs
            rw [hsub'] at hi; cases t <;> simp [restrictVtree] at hi ⊢
    have hwidthV : DV.sdnnfWidth τ lamV ≤ 4 * w ^ 3 := by
      rw [NNFCircuit.sdnnfWidth_def]
      refine Finset.sup_le fun p _ ↦ ?_
      let pW : {q : List Bool // q ∈ τW.ValidPos} :=
        ⟨p.1, (restrictVtree_validPos τ (Set.Subset.refl _) p.1).mpr p.2⟩
      have hcard_eq : (Finset.univ.filter fun g : Fin DV.numGates ↦ lamV g = p).card =
          (Finset.univ.filter fun g : Fin DW.numGates ↦ lamW g = pW).card := by
        change (Finset.univ.filter fun g : Fin DW.numGates ↦
          (⟨(lamW g).1, (restrictVtree_validPos τ (Set.Subset.refl _) (lamW g).1).mp (lamW g).2⟩ :
            {q : List Bool // q ∈ τ.ValidPos}) = p).card = _
        congr 1; ext g; simp [pW, Subtype.ext_iff]
      rw [hcard_eq]
      exact (DW.card_fiber_le_sdnnfWidth τW lamW pW).trans
        (hDWw.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hBw 3)))
    refine ⟨DV, lamV, hcompV, hwidthV, fun α ↦ ?_⟩
    rw [NNFCircuit.eval_def,
      show DV.evalGate α DV.output = DW.evalGate (α ∘ Subtype.val) DW.output from
        mapCircuitVars_evalGate Subtype.val DW α DW.output,
      ← NNFCircuit.eval_def, hDWev, hBev]
    exact F.depends_on_scope c _ _ fun v hv ↦ by
      have hvt : v ∈ τ.varSet := hτ.2.symm ▸ Finset.mem_coe.mpr hv
      simp [hvt]
  exact main_fpt_compile F hne hTD₀ hslim

end IntroTheorem

/-! ### 3. Concrete Nontrivial Witness -/

section Witnesses

/-- Concrete 3-variable, 2-constraint system `(x₀ ⊕ x₁ = 1) ∧ (x₁ ∨ x₂)` used to witness the FPT
compilation theorems. -/
@[expose] def fptWitnessSystem : ConstraintSystem (Fin 3) (Fin 2) where
  scope
    | 0 => {0, 1}
    | 1 => {1, 2}
  eval
    | 0, α => xor (α 0) (α 1)
    | 1, α => α 1 || α 2
  depends_on_scope := by
    intro c α β h
    fin_cases c
    · simp [h 0 (by simp), h 1 (by simp)]
    · simp [h 1 (by simp), h 2 (by simp)]

/-- Concrete nontrivial witness exercising `HasBoundedResiduals.hasCompleteOBDDWidthLe`,
`intro_fpt_compile`, and `cnf_fpt_compile` on `(x₀ ⊕ x₁ = 1) ∧ (x₁ ∨ x₂)` over `Fin 3`
(nonempty scopes, `3` satisfying models out of `8` assignments). -/
theorem fpt_compilation_xorOrSystem_witness :
    (∀ c : Fin 2, HasBoundedResiduals (fptWitnessSystem.eval c) (fptWitnessSystem.scope c) 2) ∧
    (∃ C_X : NNFCircuit (Fin 3),
      C_X.IsDDNNF ∧ ∀ α : Fin 3 → Bool, C_X.eval α = true ↔ fptWitnessSystem.satisfies α) := by
  classical
  have hcard2 : ∀ (x y : (Fin 3 → Bool) → Bool) (s : Set ((Fin 3 → Bool) → Bool)),
      s ⊆ {x, y} → s.ncard ≤ 2 := fun x y s hs ↦
    (Set.ncard_le_ncard hs (Set.toFinite _)).trans
      ((Set.ncard_insert_le x {y}).trans (by simp))
  have hres : ∀ c : Fin 2,
      HasBoundedResiduals (fptWitnessSystem.eval c) (fptWitnessSystem.scope c) 2 := by
    intro c Y _
    fin_cases c
    · by_cases h0 : (0 : Fin 3) ∈ Y <;> by_cases h1 : (1 : Fin 3) ∈ Y
      · refine hcard2 (fun _ ↦ false) (fun _ ↦ true) _ ?_
        rintro _ ⟨α, rfl⟩
        cases h : xor (α 0) (α 1)
        · left; funext β; simp [residualFun, fptWitnessSystem, h0, h1, h]
        · right; funext β; simp [residualFun, fptWitnessSystem, h0, h1, h]
      · refine hcard2 (residualFun (fptWitnessSystem.eval 0) Y (fun _ ↦ false))
          (residualFun (fptWitnessSystem.eval 0) Y (fun _ ↦ true)) _ ?_
        rintro _ ⟨α, rfl⟩
        cases h : α 0
        · left; funext β; simp [residualFun, fptWitnessSystem, h0, h1, h]
        · right; funext β; simp [residualFun, fptWitnessSystem, h0, h1, h]
      · refine hcard2 (residualFun (fptWitnessSystem.eval 0) Y (fun _ ↦ false))
          (residualFun (fptWitnessSystem.eval 0) Y (fun _ ↦ true)) _ ?_
        rintro _ ⟨α, rfl⟩
        cases h : α 1
        · left; funext β; simp [residualFun, fptWitnessSystem, h0, h1, h]
        · right; funext β; simp [residualFun, fptWitnessSystem, h0, h1, h]
      · refine hcard2 (residualFun (fptWitnessSystem.eval 0) Y (fun _ ↦ false))
          (residualFun (fptWitnessSystem.eval 0) Y (fun _ ↦ false)) _ ?_
        rintro _ ⟨α, rfl⟩
        left; funext β; simp [residualFun, fptWitnessSystem, h0, h1]
    · by_cases h1 : (1 : Fin 3) ∈ Y <;> by_cases h2 : (2 : Fin 3) ∈ Y
      · refine hcard2 (fun _ ↦ false) (fun _ ↦ true) _ ?_
        rintro _ ⟨α, rfl⟩
        cases h : (α 1 || α 2)
        · left; funext β; simp [residualFun, fptWitnessSystem, h1, h2, h]
        · right; funext β; simp [residualFun, fptWitnessSystem, h1, h2, h]
      · refine hcard2 (residualFun (fptWitnessSystem.eval 1) Y (fun _ ↦ false))
          (residualFun (fptWitnessSystem.eval 1) Y (fun _ ↦ true)) _ ?_
        rintro _ ⟨α, rfl⟩
        cases h : α 1
        · left; funext β; simp [residualFun, fptWitnessSystem, h1, h2, h]
        · right; funext β; simp [residualFun, fptWitnessSystem, h1, h2, h]
      · refine hcard2 (residualFun (fptWitnessSystem.eval 1) Y (fun _ ↦ false))
          (residualFun (fptWitnessSystem.eval 1) Y (fun _ ↦ true)) _ ?_
        rintro _ ⟨α, rfl⟩
        cases h : α 2
        · left; funext β; simp [residualFun, fptWitnessSystem, h1, h2, h]
        · right; funext β; simp [residualFun, fptWitnessSystem, h1, h2, h]
      · refine hcard2 (residualFun (fptWitnessSystem.eval 1) Y (fun _ ↦ false))
          (residualFun (fptWitnessSystem.eval 1) Y (fun _ ↦ false)) _ ?_
        rintro _ ⟨α, rfl⟩
        left; funext β; simp [residualFun, fptWitnessSystem, h1, h2]
  have hne : ∀ c : Fin 2, (fptWitnessSystem.scope c).Nonempty := fun c ↦ by
    fin_cases c
    · exact ⟨0, by simp [fptWitnessSystem]⟩
    · exact ⟨1, by simp [fptWitnessSystem]⟩
  have htw : fptWitnessSystem.incidenceGraph.HasTreewidthLe 2 := by
    have hdual_tw : fptWitnessSystem.dualGraph.treewidth ≤ 1 := by
      have hcard : Nat.card (Fin 2) = 2 := by simp
      have hle := fptWitnessSystem.dualGraph.treewidth_le_natCard_sub_one
      rw [hcard] at hle; exact hle
    exact SimpleGraph.treewidth_le_iff.mp
      (fptWitnessSystem.incidenceTreewidth_le_dualTreewidth_add_one.trans (by omega))
  obtain ⟨n, T, X, _, _, hWidth⟩ := exists_isNice_of_hasTreewidthLe htw
  obtain ⟨_, C_X, _, _, _, _, hdd, _, _, _, hev, _⟩ :=
    intro_fpt_compile fptWitnessSystem hne hWidth hres
  exact ⟨hres, ⟨C_X, hdd, hev⟩⟩

end Witnesses

end Papers.arxiv_2502_00434
