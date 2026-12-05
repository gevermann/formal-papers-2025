module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.DQBF
import Mathlib.Tactic.Linarith

/-!
# Incremental `IndExtFrege + ∀red` Proof Combinators

This module develops high-level proof-construction combinators (`IndExtGrows`) for
`IndExtFrege + ∀red`, tracking exact step counts, maximum formula sizes, and prefix-closure
invariants (`VarsInPrefix`) so fresh extension variables (`DQBFPrefix.freshVar`) are allocated
automatically.

## Main definitions

- `Papers.arxiv_2505_20069.VarsInPrefix`, `Papers.arxiv_2505_20069.IndExtGrows`.

## Main results

- `Papers.arxiv_2505_20069.frege_cond_subst_equiv`: conditional substitution congruence in Frege.
- `Papers.arxiv_2505_20069.IndExtGrows.of_fregeBounded`,
  `Papers.arxiv_2505_20069.IndExtGrows.addForallRedClause`,
  `Papers.arxiv_2505_20069.IndExtGrows.reduceUnivList`,
  `Papers.arxiv_2505_20069.IndExtGrows.addPadDepSet`.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Prefix-closedness and variable restriction of Frege proofs -/

/-- Every formula in `φs` uses only variables declared in `Π`. -/
@[expose] def VarsInPrefix [DecidableEq V] (pfx : DQBFPrefix V)
    (φs : List (Proposition V)) : Prop :=
  ∀ L ∈ φs, propVars L ⊆ pfx.allVars

@[simp] theorem varsInPrefix_nil [DecidableEq V] (pfx : DQBFPrefix V) :
    VarsInPrefix pfx [] := fun _ h => absurd h List.not_mem_nil

theorem varsInPrefix_iff [DecidableEq V] {pfx : DQBFPrefix V} {φs : List (Proposition V)} :
    VarsInPrefix pfx φs ↔ ∀ L ∈ φs, propVars L ⊆ pfx.allVars := Iff.rfl

theorem VarsInPrefix.mono [DecidableEq V] {pfx pfx' : DQBFPrefix V} {φs : List (Proposition V)}
    (h : VarsInPrefix pfx φs) (hext : pfx.Extends pfx') : VarsInPrefix pfx' φs :=
  fun L hL => (h L hL).trans (Finset.union_subset_union hext.1 hext.2.1)

private theorem subst_restrict_of_subset [DecidableEq V] (S : Finset V) (A : Proposition V)
    (hA : propVars A ⊆ S) :
    A.subst (fun v => if v ∈ S then .atom v else .falsum) = A := by
  induction A with
  | atom v =>
    have hv : v ∈ S := hA (by simp)
    simp [Proposition.subst, hv]
  | falsum => rfl
  | and A B ihA ihB =>
    simp only [propVars_and, Finset.union_subset_iff] at hA
    change (A.subst _).and (B.subst _) = _
    rw [ihA hA.1, ihB hA.2]
  | or A B ihA ihB =>
    simp only [propVars_or, Finset.union_subset_iff] at hA
    change (A.subst _).or (B.subst _) = _
    rw [ihA hA.1, ihB hA.2]
  | imp A B ihA ihB =>
    simp only [propVars_imp, Finset.union_subset_iff] at hA
    change (A.subst _).imp (B.subst _) = _
    rw [ihA hA.1, ihB hA.2]

private theorem propVars_subst_restrict [DecidableEq V] (S : Finset V) (A : Proposition V) :
    propVars (A.subst (fun v => if v ∈ S then .atom v else .falsum)) ⊆ S := by
  refine (propVars_subst_subset _ A).trans ?_
  rw [Finset.biUnion_subset]
  intro v _
  split_ifs with hv
  · simpa using hv
  · simp

private theorem propSize_subst_restrict [DecidableEq V] (S : Finset V) (A : Proposition V) :
    propSize (A.subst (fun v => if v ∈ S then .atom v else .falsum)) ≤ propSize A := by
  have h := propSize_subst_le (fun v => if v ∈ S then .atom v else .falsum) 1
    (fun v => by split_ifs <;> simp) le_rfl A
  simpa using h

/-- Any `FregeBounded` proof whose hypotheses and target have variables in `S` can be cleaned so
every intermediate line also has variables in `S`, without increasing line count or formula size. -/
theorem fregeBounded_restrict_vars [DecidableEq V] {Γ : List (Proposition V)}
    {A : Proposition V} {l m : ℕ} (S : Finset V)
    (hΓ : ∀ γ ∈ Γ, propVars γ ⊆ S) (hA : propVars A ⊆ S)
    (h : FregeBounded Γ A l m) :
    ∃ L, Frege.IsProof Γ L ∧ A ∈ L ∧ L.length ≤ l ∧
      (∀ φ ∈ L, propSize φ ≤ m) ∧ (∀ φ ∈ L, propVars φ ⊆ S) := by
  obtain ⟨L, hL, hAm, hlen, hsz⟩ := h
  let f : V → Proposition V := fun v => if v ∈ S then .atom v else .falsum
  have hΓeq_aux : ∀ Δ : List (Proposition V), (∀ γ ∈ Δ, propVars γ ⊆ S) →
      Δ.map (Proposition.subst f) = Δ := fun Δ => by
    induction Δ with
    | nil => intro _; rfl
    | cons γ rest ih =>
      intro hΔ
      simp only [List.map_cons]
      rw [subst_restrict_of_subset S γ (hΔ γ List.mem_cons_self),
        ih fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)]
  have hΓeq : Γ.map (Proposition.subst f) = Γ := hΓeq_aux Γ hΓ
  have hAeq : A.subst f = A := subst_restrict_of_subset S A hA
  refine ⟨L.map (Proposition.subst f), ?_, ?_, by simpa using hlen, ?_, ?_⟩
  · have := frege_isProof_subst f hL
    rwa [hΓeq] at this
  · rw [← hAeq]
    exact List.mem_map_of_mem hAm
  · intro φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hφ
    exact (propSize_subst_restrict S ψ).trans (hsz ψ hψ)
  · intro φ hφ
    obtain ⟨ψ, _, rfl⟩ := List.mem_map.1 hφ
    exact propVars_subst_restrict S ψ

/-! ### Variable and size bounds for `IndExt` defining formulas -/

theorem propVars_propConj_litToProp [DecidableEq V] (ls : List (Literal V)) :
    propVars (propConj (ls.map litToProp)) ⊆ (ls.map Prod.fst).toFinset := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    intro v hv
    simp only [List.map_cons, propConj_cons, propVars_and, propVars_litToProp, Finset.mem_union,
      Finset.mem_singleton] at hv
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
    rcases hv with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr (ih hv)

theorem propVars_propDisj_litToProp [DecidableEq V] (ls : List (Literal V)) :
    propVars (propDisj (ls.map litToProp)) ⊆ (ls.map Prod.fst).toFinset := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    intro v hv
    simp only [List.map_cons, propDisj_cons, propVars_or, propVars_litToProp, Finset.mem_union,
      Finset.mem_singleton] at hv
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
    rcases hv with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr (ih hv)

theorem propVars_clauseToProp_subset [DecidableEq V] (c : Clause V) :
    propVars (clauseToProp c) ⊆ (c.map Prod.fst).toFinset := by
  induction c with
  | nil => simp [clauseToProp_nil]
  | cons l c ih =>
    intro v hv
    rw [clauseToProp_cons, propVars_or, propVars_litToProp] at hv
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
    rcases Finset.mem_union.1 hv with hv | hv
    · exact Or.inl (Finset.mem_singleton.1 hv)
    · exact Or.inr (ih hv)

theorem propSize_propConj_litToProp_le (ls : List (Literal V)) :
    propSize (propConj (ls.map litToProp)) ≤ 4 * ls.length + 3 := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, propConj_cons, propSize_and, List.length_cons]
    have := propSize_litToProp_le l
    omega

theorem propSize_indExtAndFormula_le (α : List (Literal V)) (v : V) (Y : List (Literal V)) :
    propSize (indExtAndFormula α v Y) ≤ 10 * (α.length + Y.length + 2) := by
  rw [indExtAndFormula_eq_imp, propIff_eq_and_imp]
  simp only [propSize_imp, propSize_and, propSize_atom]
  have h1 := propSize_propConj_litToProp_le α
  have h2 := propSize_propConj_litToProp_le Y
  omega

theorem propSize_indExtOrFormula_le (α : List (Literal V)) (v : V) (Y : List (Literal V)) :
    propSize (indExtOrFormula α v Y) ≤ 10 * (α.length + Y.length + 2) := by
  rw [indExtOrFormula_eq_imp, propIff_eq_and_imp]
  simp only [propSize_imp, propSize_and, propSize_atom]
  have h1 := propSize_propConj_litToProp_le α
  have h2 : propSize (propDisj (Y.map litToProp)) ≤ 4 * Y.length + 1 := by
    induction Y with
    | nil => simp
    | cons l Y ih =>
      simp only [List.map_cons, propDisj_cons, propSize_or, List.length_cons]
      have := propSize_litToProp_le l
      omega
  omega

theorem propVars_indExtAndFormula_subset [DecidableEq V] (α : List (Literal V)) (v : V)
    (Y : List (Literal V)) :
    propVars (indExtAndFormula α v Y) ⊆
      insert v ((α.map Prod.fst).toFinset ∪ (Y.map Prod.fst).toFinset) := by
  rw [indExtAndFormula_eq_imp, propIff_eq_and_imp]
  intro w hw
  simp only [propVars_imp, propVars_and, propVars_atom, Finset.mem_union,
    Finset.mem_singleton] at hw
  simp only [Finset.mem_insert, Finset.mem_union]
  rcases hw with hα | (rfl | hY) | (hY | rfl)
  · exact Or.inr (Or.inl (propVars_propConj_litToProp α hα))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (propVars_propConj_litToProp Y hY))
  · exact Or.inr (Or.inr (propVars_propConj_litToProp Y hY))
  · exact Or.inl rfl

theorem propVars_indExtOrFormula_subset [DecidableEq V] (α : List (Literal V)) (v : V)
    (Y : List (Literal V)) :
    propVars (indExtOrFormula α v Y) ⊆
      insert v ((α.map Prod.fst).toFinset ∪ (Y.map Prod.fst).toFinset) := by
  rw [indExtOrFormula_eq_imp, propIff_eq_and_imp]
  intro w hw
  simp only [propVars_imp, propVars_and, propVars_atom, Finset.mem_union,
    Finset.mem_singleton] at hw
  simp only [Finset.mem_insert, Finset.mem_union]
  rcases hw with hα | (rfl | hY) | (hY | rfl)
  · exact Or.inr (Or.inl (propVars_propConj_litToProp α hα))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (propVars_propDisj_litToProp Y hY))
  · exact Or.inr (Or.inr (propVars_propDisj_litToProp Y hY))
  · exact Or.inl rfl

/-! ### Conditional substitution congruence in Frege -/

section CondSubst

private theorem sch_cond_iff_refl :
    IsTautology (Proposition.imp (.atom (0 : Fin 2)) (propIff (.atom 1) (.atom 1))) := by
  intro σ; simp [Proposition.eval_imp_bool, eval_propIff]

private theorem sch_cond_iff_falsum :
    IsTautology (Proposition.imp (.atom (0 : Fin 1)) (propIff .falsum .falsum)) := by
  intro σ; simp [Proposition.eval_imp_bool, eval_propIff]

private theorem sch_cond_iff_and :
    IsTautology (Proposition.imp
      (.imp (.atom (0 : Fin 5)) (propIff (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 0) (propIff (.atom 3) (.atom 4)))
        (.imp (.atom 0) (propIff (.and (.atom 1) (.atom 3)) (.and (.atom 2) (.atom 4)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_cond_iff_or :
    IsTautology (Proposition.imp
      (.imp (.atom (0 : Fin 5)) (propIff (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 0) (propIff (.atom 3) (.atom 4)))
        (.imp (.atom 0) (propIff (.or (.atom 1) (.atom 3)) (.or (.atom 2) (.atom 4)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_cond_iff_imp :
    IsTautology (Proposition.imp
      (.imp (.atom (0 : Fin 5)) (propIff (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 0) (propIff (.atom 3) (.atom 4)))
        (.imp (.atom 0) (propIff (.imp (.atom 1) (.atom 3)) (.imp (.atom 2) (.atom 4)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

/-- **Conditional substitution congruence in Frege**: if for every variable `v` in `φ` with
`f v ≠ .atom v`, the conditional equivalence `C → (v ↔ f v)` is in `Γ`, then
`C → (φ ↔ φ.subst f)` is derivable in `O(propSize φ)` Frege lines and
`O(M * propSize φ + propSize C)` formula size where `∀ v, propSize (f v) ≤ M`. -/
theorem frege_cond_subst_equiv [DecidableEq V] :
    ∃ c B : ℕ, ∀ (Γ : List (Proposition V)) (C : Proposition V)
      (f : V → Proposition V) (M : ℕ) (φ : Proposition V),
      1 ≤ M → (∀ v, propSize (f v) ≤ M) →
      (∀ v ∈ propVars φ, f v = .atom v ∨ .imp C (propIff (.atom v) (f v)) ∈ Γ) →
      FregeBounded Γ (.imp C (propIff φ (φ.subst f)))
        (c * propSize φ) (B * (M * propSize φ + propSize C)) := by
  obtain ⟨nR, BR, hR⟩ := frege_taut2 _ sch_cond_iff_refl
  obtain ⟨nF, BF, hF⟩ := frege_taut1 _ sch_cond_iff_falsum
  obtain ⟨nA, BA, hA⟩ := frege_taut5 _ sch_cond_iff_and
  obtain ⟨nO, BO, hO⟩ := frege_taut5 _ sch_cond_iff_or
  obtain ⟨nI, BI, hI⟩ := frege_taut5 _ sch_cond_iff_imp
  let c := max (max nR nF) (max (max nA nO) nI) + 4
  let B := 16 * (BR + BF + BA + BO + BI + 4)
  refine ⟨c, B, fun Γ C f M φ hM1 hMf hΓ => ?_⟩
  have hsz_sub : ∀ ψ : Proposition V, propSize (ψ.subst f) ≤ M * propSize ψ :=
    fun ψ => propSize_subst_le f M hMf hM1 ψ
  induction φ with
  | atom v =>
    rcases hΓ v (by simp) with hfv | hmem
    · change FregeBounded Γ (.imp C (propIff (.atom v) (f v))) _ _
      rw [hfv]
      have h := hR Γ C (.atom v)
      change FregeBounded Γ (.imp C (propIff (.atom v) (.atom v))) _ _ at h
      refine h.mono (List.Subset.refl _) (by simp [c]; omega) ?_
      simp only [propSize_atom, mul_one]
      have hm : max (propSize C) 1 ≤ M + propSize C := by omega
      dsimp only [B]; nlinarith
    · refine (FregeBounded.hyp hmem).mono (List.Subset.refl _) (by simp [c]) ?_
      have hv := hMf v
      simp only [propSize_imp, propSize_propIff, propSize_atom, mul_one]
      dsimp only [B]; nlinarith
  | falsum =>
    have h := hF Γ C
    change FregeBounded Γ (.imp C (propIff .falsum .falsum)) _ _ at h
    refine h.mono (List.Subset.refl _) (by simp [c]; omega) ?_
    simp only [propSize_falsum, mul_one]
    dsimp only [B]; nlinarith
  | and P Q ihP ihQ =>
    have hP := ihP fun v hv => hΓ v (by simp [hv])
    have hQ := ihQ fun v hv => hΓ v (by simp [hv])
    have h1 := hsz_sub P; have h2 := hsz_sub Q
    have hp1 := one_le_propSize P; have hq1 := one_le_propSize Q
    set K := M * (propSize P + propSize Q + 1) + propSize C
    have hKdef : M * (propSize P + propSize Q + 1) + propSize C = K := rfl
    have hM_le : ∀ n, n ≤ propSize P + propSize Q + 1 → M * n ≤ K := fun n hn =>
      (Nat.mul_le_mul_left M hn).trans (Nat.le_add_right _ _)
    have hP_K : propSize P ≤ K := (Nat.le_mul_of_pos_left _ hM1).trans (hM_le _ (by omega))
    have hQ_K : propSize Q ≤ K := (Nat.le_mul_of_pos_left _ hM1).trans (hM_le _ (by omega))
    have hsub1 : propSize (P.subst f) ≤ K := h1.trans (hM_le _ (by omega))
    have hsub2 : propSize (Q.subst f) ≤ K := h2.trans (hM_le _ (by omega))
    have hC1 : propSize C ≤ K := Nat.le_add_left _ _
    have hK3 : 3 ≤ K := (by omega : 3 ≤ propSize P + propSize Q + 1).trans
      ((Nat.le_mul_of_pos_left _ hM1).trans (Nat.le_add_right _ _))
    have hstep := hA Γ C P (P.subst f) Q (Q.subst f) K hC1 hP_K hsub1 hQ_K hsub2 (by omega)
    change FregeBounded Γ (.imp (.imp C (propIff P (P.subst f)))
      (.imp (.imp C (propIff Q (Q.subst f)))
        (.imp C (propIff (.and P Q) (.and (P.subst f) (Q.subst f)))))) _ _ at hstep
    have hmp := (hstep.mp hP).mp hQ
    have hcA : nA + 2 ≤ c := by dsimp only [c]; omega
    have hKA : K * BA ≤ B * K := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right K (by dsimp only [B]; omega)
    have hPK : B * (M * propSize P + propSize C) ≤ B * K :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right (Nat.mul_le_mul_left M (by omega)) _)
    have hQK : B * (M * propSize Q + propSize C) ≤ B * K :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right (Nat.mul_le_mul_left M (by omega)) _)
    have hBK : 32 * K ≤ B * K := Nat.mul_le_mul_right K (by dsimp only [B]; omega)
    refine hmp.mono (List.Subset.refl _) ?_ ?_
    · simp only [propSize_and, Nat.mul_add, Nat.mul_one]; omega
    · simp only [propSize_imp, propSize_propIff, propSize_and, hKdef]
      refine max_le (max_le (max_le (max_le hKA hPK) ?_) hQK) ?_ <;> omega
  | or P Q ihP ihQ =>
    have hP := ihP fun v hv => hΓ v (by simp [hv])
    have hQ := ihQ fun v hv => hΓ v (by simp [hv])
    have h1 := hsz_sub P; have h2 := hsz_sub Q
    have hp1 := one_le_propSize P; have hq1 := one_le_propSize Q
    set K := M * (propSize P + propSize Q + 1) + propSize C
    have hKdef : M * (propSize P + propSize Q + 1) + propSize C = K := rfl
    have hM_le : ∀ n, n ≤ propSize P + propSize Q + 1 → M * n ≤ K := fun n hn =>
      (Nat.mul_le_mul_left M hn).trans (Nat.le_add_right _ _)
    have hP_K : propSize P ≤ K := (Nat.le_mul_of_pos_left _ hM1).trans (hM_le _ (by omega))
    have hQ_K : propSize Q ≤ K := (Nat.le_mul_of_pos_left _ hM1).trans (hM_le _ (by omega))
    have hsub1 : propSize (P.subst f) ≤ K := h1.trans (hM_le _ (by omega))
    have hsub2 : propSize (Q.subst f) ≤ K := h2.trans (hM_le _ (by omega))
    have hC1 : propSize C ≤ K := Nat.le_add_left _ _
    have hK3 : 3 ≤ K := (by omega : 3 ≤ propSize P + propSize Q + 1).trans
      ((Nat.le_mul_of_pos_left _ hM1).trans (Nat.le_add_right _ _))
    have hstep := hO Γ C P (P.subst f) Q (Q.subst f) K hC1 hP_K hsub1 hQ_K hsub2 (by omega)
    change FregeBounded Γ (.imp (.imp C (propIff P (P.subst f)))
      (.imp (.imp C (propIff Q (Q.subst f)))
        (.imp C (propIff (.or P Q) (.or (P.subst f) (Q.subst f)))))) _ _ at hstep
    have hmp := (hstep.mp hP).mp hQ
    have hcO : nO + 2 ≤ c := by dsimp only [c]; omega
    have hKO : K * BO ≤ B * K := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right K (by dsimp only [B]; omega)
    have hPK : B * (M * propSize P + propSize C) ≤ B * K :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right (Nat.mul_le_mul_left M (by omega)) _)
    have hQK : B * (M * propSize Q + propSize C) ≤ B * K :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right (Nat.mul_le_mul_left M (by omega)) _)
    have hBK : 32 * K ≤ B * K := Nat.mul_le_mul_right K (by dsimp only [B]; omega)
    refine hmp.mono (List.Subset.refl _) ?_ ?_
    · simp only [propSize_or, Nat.mul_add, Nat.mul_one]; omega
    · simp only [propSize_imp, propSize_propIff, propSize_or, hKdef]
      refine max_le (max_le (max_le (max_le hKO hPK) ?_) hQK) ?_ <;> omega
  | imp P Q ihP ihQ =>
    have hP := ihP fun v hv => hΓ v (by simp [hv])
    have hQ := ihQ fun v hv => hΓ v (by simp [hv])
    have h1 := hsz_sub P; have h2 := hsz_sub Q
    have hp1 := one_le_propSize P; have hq1 := one_le_propSize Q
    set K := M * (propSize P + propSize Q + 1) + propSize C
    have hKdef : M * (propSize P + propSize Q + 1) + propSize C = K := rfl
    have hM_le : ∀ n, n ≤ propSize P + propSize Q + 1 → M * n ≤ K := fun n hn =>
      (Nat.mul_le_mul_left M hn).trans (Nat.le_add_right _ _)
    have hP_K : propSize P ≤ K := (Nat.le_mul_of_pos_left _ hM1).trans (hM_le _ (by omega))
    have hQ_K : propSize Q ≤ K := (Nat.le_mul_of_pos_left _ hM1).trans (hM_le _ (by omega))
    have hsub1 : propSize (P.subst f) ≤ K := h1.trans (hM_le _ (by omega))
    have hsub2 : propSize (Q.subst f) ≤ K := h2.trans (hM_le _ (by omega))
    have hC1 : propSize C ≤ K := Nat.le_add_left _ _
    have hK3 : 3 ≤ K := (by omega : 3 ≤ propSize P + propSize Q + 1).trans
      ((Nat.le_mul_of_pos_left _ hM1).trans (Nat.le_add_right _ _))
    have hstep := hI Γ C P (P.subst f) Q (Q.subst f) K hC1 hP_K hsub1 hQ_K hsub2 (by omega)
    change FregeBounded Γ (.imp (.imp C (propIff P (P.subst f)))
      (.imp (.imp C (propIff Q (Q.subst f)))
        (.imp C (propIff (.imp P Q) (.imp (P.subst f) (Q.subst f)))))) _ _ at hstep
    have hmp := (hstep.mp hP).mp hQ
    have hcI : nI + 2 ≤ c := by dsimp only [c]; omega
    have hKI : K * BI ≤ B * K := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right K (by dsimp only [B]; omega)
    have hPK : B * (M * propSize P + propSize C) ≤ B * K :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right (Nat.mul_le_mul_left M (by omega)) _)
    have hQK : B * (M * propSize Q + propSize C) ≤ B * K :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right (Nat.mul_le_mul_left M (by omega)) _)
    have hBK : 32 * K ≤ B * K := Nat.mul_le_mul_right K (by dsimp only [B]; omega)
    refine hmp.mono (List.Subset.refl _) ?_ ?_
    · simp only [propSize_imp, Nat.mul_add, Nat.mul_one]; omega
    · simp only [propSize_imp, propSize_propIff, hKdef]
      refine max_le (max_le (max_le (max_le hKI hPK) ?_) hQK) ?_ <;> omega

end CondSubst

/-! ### Incremental proof growth (`IndExtGrows`) -/

/-- `(Π₂, L₂)` extends `(Π₁, L₁)` by at most `Δsteps` valid `IndExtFrege + ∀red` steps, prepending
only lines of size at most `maxSz` whose variables lie in `Π₂.allVars`. -/
@[expose] def IndExtGrows [DecidableEq V] (pfx0 : DQBFPrefix V) (φ : List (Proposition V))
    (pfx1 : DQBFPrefix V) (L₁ : List (Proposition V))
    (pfx2 : DQBFPrefix V) (L₂ : List (Proposition V))
    (Δsteps maxSz : ℕ) : Prop :=
  pfx1.Extends pfx2 ∧
  (∃ M, L₂ = M ++ L₁ ∧ (∀ A ∈ M, propSize A ≤ maxSz) ∧ (∀ A ∈ M, propVars A ⊆ pfx2.allVars)) ∧
  ∀ s, IndExtFregeProof pfx0 φ pfx1 L₁ s →
    ∃ s', s' ≤ s + Δsteps ∧ IndExtFregeProof pfx0 φ pfx2 L₂ s'

namespace IndExtGrows

variable [DecidableEq V] {pfx0 pfx1 pfx2 pfx3 : DQBFPrefix V}
  {φ L₁ L₂ L₃ : List (Proposition V)}

theorem refl : IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₁ 0 0 :=
  ⟨DQBFPrefix.Extends.refl _, ⟨[], rfl, by simp, by simp⟩, fun s hs => ⟨s, le_rfl, hs⟩⟩

theorem mono {d₁ d₂ m₁ m₂ : ℕ} (h : IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ d₁ m₁)
    (hd : d₁ ≤ d₂) (hm : m₁ ≤ m₂) : IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ d₂ m₂ := by
  obtain ⟨hext, ⟨M, rfl, hsz, hvars⟩, hrun⟩ := h
  refine ⟨hext, ⟨M, rfl, fun A hA => (hsz A hA).trans hm, hvars⟩, fun s hs => ?_⟩
  obtain ⟨s', hs', hp⟩ := hrun s hs
  exact ⟨s', by omega, hp⟩

theorem trans {d₁ d₂ m₁ m₂ : ℕ}
    (h1 : IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ d₁ m₁)
    (h2 : IndExtGrows pfx0 φ pfx2 L₂ pfx3 L₃ d₂ m₂) :
    IndExtGrows pfx0 φ pfx1 L₁ pfx3 L₃ (d₁ + d₂) (max m₁ m₂) := by
  obtain ⟨hext1, ⟨M₁, rfl, hsz1, hvars1⟩, hrun1⟩ := h1
  obtain ⟨hext2, ⟨M₂, rfl, hsz2, hvars2⟩, hrun2⟩ := h2
  refine ⟨hext1.trans hext2, ⟨M₂ ++ M₁, by simp, fun A hA => ?_, fun A hA => ?_⟩, fun s hs => ?_⟩
  · rcases List.mem_append.1 hA with h | h
    · exact (hsz2 A h).trans (le_max_right _ _)
    · exact (hsz1 A h).trans (le_max_left _ _)
  · rcases List.mem_append.1 hA with h | h
    · exact hvars2 A h
    · exact (hvars1 A h).trans (Finset.union_subset_union hext2.1 hext2.2.1)
  · obtain ⟨s₁, hs₁, hp₁⟩ := hrun1 s hs
    obtain ⟨s₂, hs₂, hp₂⟩ := hrun2 s₁ hp₁
    exact ⟨s₂, by omega, hp₂⟩

theorem prefix_extends {d m : ℕ} (h : IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ d m) : pfx1.Extends pfx2 :=
  h.1

theorem subset {d m : ℕ} (h : IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ d m) : L₁ ⊆ L₂ := by
  obtain ⟨_, ⟨M, rfl, _, _⟩, _⟩ := h
  exact List.subset_append_right _ _

theorem varsInPrefix {d m : ℕ} (h : IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ d m)
    (h1 : VarsInPrefix pfx1 L₁) : VarsInPrefix pfx2 L₂ := by
  obtain ⟨hext, ⟨M, rfl, _, hvars⟩, _⟩ := h
  intro A hA
  rcases List.mem_append.1 hA with h | h
  · exact hvars A h
  · exact (h1 A h).trans (Finset.union_subset_union hext.1 hext.2.1)

/-- Convert an `IndExtGrows` from empty derivation into a full `IndExtFregeProof` with bounds. -/
theorem toProof {d m : ℕ} (h : IndExtGrows pfx0 φ pfx0 [] pfx2 L₂ d m) :
    ∃ s, s ≤ d ∧ IndExtFregeProof pfx0 φ pfx2 L₂ s ∧ ∀ A ∈ L₂, propSize A ≤ m := by
  obtain ⟨_, ⟨M, hM, hsz, _⟩, hrun⟩ := h
  obtain ⟨s, hs, hp⟩ := hrun 0 .nil
  refine ⟨s, by omega, hp, fun A hA => ?_⟩
  rw [hM, List.append_nil] at hA
  exact hsz A hA

/-- Emit an axiom conjunct `L ∈ φ`. -/
theorem addAxiom {L : Proposition V} (hL : L ∈ φ) (hvars : propVars L ⊆ pfx1.allVars) :
    IndExtGrows pfx0 φ pfx1 L₁ pfx1 (L :: L₁) 1 (propSize L) :=
  ⟨DQBFPrefix.Extends.refl _, ⟨[L], rfl, fun A hA => by rw [List.mem_singleton.1 hA],
    fun A hA => by rw [List.mem_singleton.1 hA]; exact hvars⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.axiomLine hL⟩⟩

/-- Replay a `FregeBounded` derivation inside `IndExtFrege + ∀red`, automatically restricting all
intermediate variables to `Π₁.allVars` and skipping hypotheses already in `L₁`. -/
theorem of_fregeBounded {Δ : List (Proposition V)} {A : Proposition V} {l m : ℕ}
    (hΔ : ∀ δ ∈ Δ, δ ∈ L₁)
    (hΔv : ∀ δ ∈ Δ, propVars δ ⊆ pfx1.allVars)
    (hAv : propVars A ⊆ pfx1.allVars)
    (hF : FregeBounded Δ A l m) :
    ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ l m ∧ A ∈ L₂ := by
  obtain ⟨M, hM, hAm, hlen, hsz, hvars⟩ :=
    fregeBounded_restrict_vars pfx1.allVars hΔv hAv hF
  have hbuild : ∀ (N : List (Proposition V)), Frege.IsProof Δ N →
      ∃ N', N'.Sublist N ∧ (∀ x ∈ N, x ∈ N' ++ L₁) ∧
        ∀ s, IndExtFregeProof pfx0 φ pfx1 L₁ s →
          ∃ s', s' ≤ s + N'.length ∧ IndExtFregeProof pfx0 φ pfx1 (N' ++ L₁) s' := by
    intro N hN
    induction hN with
    | nil => exact ⟨[], .slnil, by simp, fun s hs => ⟨s, le_rfl, hs⟩⟩
    | @hyp N x _ hx ih =>
      obtain ⟨N', hsub, hmem, hrun⟩ := ih
      exact ⟨N', hsub.cons x, fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_append_right _ (hΔ _ hx)
        · exact hmem y hy, hrun⟩
    | @ax N x _ hax ih =>
      obtain ⟨N', hsub, hmem, hrun⟩ := ih
      refine ⟨x :: N', hsub.cons_cons x, fun y hy => ?_, fun s hs => ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem y hy)
      · obtain ⟨s₁, hs₁, hp₁⟩ := hrun s hs
        exact ⟨s₁ + 1, by simp only [List.length_cons]; omega, hp₁.fregeAx hax⟩
    | @mp N x y _ hx hxy ih =>
      obtain ⟨N', hsub, hmem, hrun⟩ := ih
      refine ⟨y :: N', hsub.cons_cons y, fun z hz => ?_, fun s hs => ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem z hz)
      · obtain ⟨s₁, hs₁, hp₁⟩ := hrun s hs
        exact ⟨s₁ + 1, by simp only [List.length_cons]; omega,
          hp₁.mp (hmem x hx) (hmem (.imp x y) hxy)⟩
  obtain ⟨M', hsub, hmem, hrun⟩ := hbuild M hM
  refine ⟨M' ++ L₁, ⟨DQBFPrefix.Extends.refl _, ⟨M', rfl,
    fun x hx => hsz x (hsub.subset hx), fun x hx => hvars x (hsub.subset hx)⟩,
    fun s hs => ?_⟩, hmem A hAm⟩
  obtain ⟨s', hs', hp'⟩ := hrun s hs
  exact ⟨s', hs'.trans (by have := hsub.length_le; omega), hp'⟩

/-- Universal reduction step `(0-red)` / `(1-red)` on a line `L ∈ L₁`. -/
theorem addForallRed {L : Proposition V} {u : V} (b : Bool)
    (hL : L ∈ L₁) (hu : u ∈ pfx1.univVars) (hLv : propVars L ⊆ pfx1.allVars)
    (hnodep : ∀ x ∈ propVars L, x ∈ pfx1.existVars → u ∉ pfx1.deps x) :
    IndExtGrows pfx0 φ pfx1 L₁ pfx1 (propSubstVar u (boolToProp b) L :: L₁) 1 (3 * propSize L) := by
  refine ⟨DQBFPrefix.Extends.refl _, ⟨[propSubstVar u (boolToProp b) L], rfl, ?_, ?_⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.forallRed hL hu hnodep⟩⟩
  · intro A hA
    rw [List.mem_singleton.1 hA]
    exact propSize_propSubstVar_bool_le u b L
  · intro A hA
    rw [List.mem_singleton.1 hA, propVars_propSubstVar_bool]
    exact (Finset.erase_subset u _).trans hLv

/-- Universal reduction on a clause `c`: if `clauseToProp c ∈ L₁`, `(u, !b) ∉ c`, `u ∈ Π₁.univVars`,
and no existential literal in `c` depends on `u`, derive `clauseToProp (c.filter (· ≠ (u, b)))`
in `O(|c|)` steps. -/
theorem addForallRedClause :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix V} {φ L₁ : List (Proposition V)}
      (c : Clause V) (u : V) (b : Bool),
      clauseToProp c ∈ L₁ → u ∈ pfx1.univVars → (u, !b) ∉ c →
      (∀ l ∈ c, l.1 ∈ pfx1.allVars) →
      (∀ l ∈ c, l.1 ∈ pfx1.existVars → u ∉ pfx1.deps l.1) →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (k * (c.length + 1)) (B * (c.length + 1)) ∧
        clauseToProp (c.filter (· ≠ (u, b))) ∈ L₂ := by
  obtain ⟨cS, BS, hS⟩ := frege_clause_subst_red (V := V)
  refine ⟨cS + 4, BS + 16, fun {pfx0 pfx1 φ L₁} c u b hc hu hnot hall hnodep => ?_⟩
  have hcVars : propVars (clauseToProp c) ⊆ pfx1.allVars := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset c hv))
    exact hall l hl
  have hnd : ∀ x ∈ propVars (clauseToProp c), x ∈ pfx1.existVars → u ∉ pfx1.deps x := by
    intro x hx hxE
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset c hx))
    exact hnodep l hl hxE
  have hg1 := addForallRed (pfx0 := pfx0) (φ := φ) (!b) hc hu hcVars hnd
  set sub := propSubstVar u (boolToProp (!b)) (clauseToProp c)
  have hsubVars : propVars sub ⊆ pfx1.allVars := by
    rw [propVars_propSubstVar_bool]; exact (Finset.erase_subset u _).trans hcVars
  have hfVars : propVars (clauseToProp (c.filter (· ≠ (u, b)))) ⊆ pfx1.allVars := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hv))
    exact hall l (List.mem_filter.1 hl).1
  have hF := (hS [sub] c u b hnot).mp (FregeBounded.hyp List.mem_cons_self)
  obtain ⟨L₂, hg2, hmem₂⟩ := of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
    (L₁ := sub :: L₁)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hsubVars)
    hfVars hF
  have hszC := propSize_clauseToProp_le c
  have hszSub : propSize sub ≤ 3 * (4 * c.length + 1) :=
    (propSize_propSubstVar_bool_le u (!b) _).trans (Nat.mul_le_mul_left 3 hszC)
  have hszF : propSize (clauseToProp (c.filter (· ≠ (u, b)))) ≤ 4 * c.length + 1 := by
    let cf := c.filter (· ≠ (u, b))
    have h1 := propSize_clauseToProp_le cf
    have h2 : cf.length ≤ c.length := List.length_filter_le _ _
    exact h1.trans (by omega)
  refine ⟨L₂, (hg1.trans hg2).mono ?_ ?_, hmem₂⟩
  · nlinarith
  · refine max_le (by nlinarith) (max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith))

/-- Iterated universal reduction removing a list `us` of universal literals from a clause `c`. -/
theorem reduceUnivList :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix V} {φ L₁ : List (Proposition V)}
      (c : Clause V) (us : List (Literal V)),
      clauseToProp c ∈ L₁ →
      (∀ l ∈ c, l.1 ∈ pfx1.allVars) →
      (∀ ub ∈ us, ub.1 ∈ pfx1.univVars ∧ (ub.1, !ub.2) ∉ c ∧
        ∀ l ∈ c, l.1 ∈ pfx1.existVars → ub.1 ∉ pfx1.deps l.1) →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
          (k * (us.length + 1) * (c.length + 1)) (B * (c.length + 1)) ∧
        clauseToProp (c.filter (fun l => decide (l ∉ us))) ∈ L₂ := by
  obtain ⟨kR, BR, hR⟩ := addForallRedClause (V := V)
  refine ⟨kR + 1, BR + 1, fun {pfx0 pfx1 φ L₁} c us hc hall hus => ?_⟩
  induction us generalizing c L₁ with
  | nil =>
    have hfilt : c.filter (fun l => decide (l ∉ ([] : List (Literal V)))) = c := by
      simp
    rw [hfilt]
    exact ⟨L₁, IndExtGrows.refl.mono (by omega) (by omega), hc⟩
  | cons ub rest ih =>
    obtain ⟨huU, hnot, hnd⟩ := hus ub List.mem_cons_self
    obtain ⟨Lmid, hg1, hcmid⟩ := hR c ub.1 ub.2 hc huU hnot hall hnd
    have hrest : ∀ ub' ∈ rest, ub'.1 ∈ pfx1.univVars ∧
        (ub'.1, !ub'.2) ∉ c.filter (· ≠ (ub.1, ub.2)) ∧
        ∀ l ∈ c.filter (· ≠ (ub.1, ub.2)), l.1 ∈ pfx1.existVars → ub'.1 ∉ pfx1.deps l.1 := by
      intro ub' hub'
      obtain ⟨h1, h2, h3⟩ := hus ub' (List.mem_cons_of_mem _ hub')
      exact ⟨h1, fun h => h2 (List.mem_filter.1 h).1,
        fun l hl => h3 l (List.mem_filter.1 hl).1⟩
    obtain ⟨L₂, hg2, hc₂⟩ := ih (c.filter (· ≠ (ub.1, ub.2))) hcmid
      (fun l hl => hall l (List.mem_filter.1 hl).1) hrest
    have hfeq : (c.filter (· ≠ (ub.1, ub.2))).filter (fun l => decide (l ∉ rest)) =
        c.filter (fun l => decide (l ∉ ub :: rest)) := by
      rw [List.filter_filter]
      refine List.filter_congr fun l _ => ?_
      have hpair : (ub.1, ub.2) = ub := rfl
      simp [hpair, Bool.and_comm]
    rw [hfeq] at hc₂
    have hflen : (c.filter (· ≠ (ub.1, ub.2))).length ≤ c.length := List.length_filter_le _ _
    refine ⟨L₂, (hg1.trans hg2).mono ?_ ?_, hc₂⟩
    · simp only [List.length_cons]
      have hmul : (kR + 1) * (rest.length + 1) * ((c.filter (· ≠ (ub.1, ub.2))).length + 1) ≤
          (kR + 1) * (rest.length + 1) * (c.length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · exact max_le (by nlinarith) (by nlinarith)

/-- Prefix weakening: add a fresh universal variable `u ∉ Π₁.allVars`. -/
theorem addWeakenUniv {u : V} (hφ : VarsInPrefix pfx0 φ) (hL₁ : VarsInPrefix pfx1 L₁)
    (hext0 : pfx0.Extends pfx1) (hu : u ∉ pfx1.allVars) :
    have huE : u ∉ pfx1.existVars := fun h => hu (Finset.mem_union_right _ h)
    IndExtGrows pfx0 φ pfx1 L₁ (pfx1.addUniv u huE) L₁ 1 0 := by
  intro huE
  have huU : u ∉ pfx1.univVars := fun h => hu (Finset.mem_union_left _ h)
  have hφu : ∀ L ∈ φ, u ∉ propVars L := fun L hL h => hu ((hφ.mono hext0 L hL) h)
  have hlu : ∀ L ∈ L₁, u ∉ propVars L := fun L hL h => hu (hL₁ L hL h)
  exact ⟨DQBFPrefix.extends_addUniv pfx1 u huE, ⟨[], rfl, by simp, by simp⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.weakenUniv huU huE hφu hlu⟩⟩

/-- Prefix weakening: add a fresh existential variable `x ∉ Π₁.allVars` with `D ⊆ Π₁.univVars`. -/
theorem addWeakenExist {x : V} {D : Finset V} (hφ : VarsInPrefix pfx0 φ)
    (hL₁ : VarsInPrefix pfx1 L₁)
    (hext0 : pfx0.Extends pfx1) (hx : x ∉ pfx1.allVars) (hD : D ⊆ pfx1.univVars) :
    have hxU : x ∉ pfx1.univVars := fun h => hx (Finset.mem_union_left _ h)
    have hxE : x ∉ pfx1.existVars := fun h => hx (Finset.mem_union_right _ h)
    IndExtGrows pfx0 φ pfx1 L₁ (pfx1.addExist x D hxU hxE hD) L₁ 1 0 := by
  intro hxU hxE
  have hφx : ∀ L ∈ φ, x ∉ propVars L := fun L hL h => hx ((hφ.mono hext0 L hL) h)
  have hlx : ∀ L ∈ L₁, x ∉ propVars L := fun L hL h => hx (hL₁ L hL h)
  exact ⟨DQBFPrefix.extends_addExist pfx1 x D hxU hxE hD, ⟨[], rfl, by simp, by simp⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.weakenExist hxU hxE hD hφx hlx⟩⟩

/-- Apply `(IndExt-∧)` with fresh `v ∉ Π₁.allVars`. -/
theorem addIndExtAnd {α Y : List (Literal V)} {v : V}
    (hφ : VarsInPrefix pfx0 φ) (hL₁ : VarsInPrefix pfx1 L₁) (hext0 : pfx0.Extends pfx1)
    (hv : v ∉ pfx1.allVars) (hα : ∀ l ∈ α, l.1 ∈ pfx1.univVars) (hY : ∀ y ∈ Y, y.1 ∈ pfx1.allVars) :
    have hvU : v ∉ pfx1.univVars := fun h => hv (Finset.mem_union_left _ h)
    have hvE : v ∉ pfx1.existVars := fun h => hv (Finset.mem_union_right _ h)
    IndExtGrows pfx0 φ pfx1 L₁
      (pfx1.addExist v (indExtDepSet pfx1 α Y) hvU hvE (indExtDepSet_subset_univ pfx1 α Y))
      (indExtAndFormula α v Y :: L₁) 1 (10 * (α.length + Y.length + 2)) := by
  intro hvU hvE
  have hφv : ∀ L ∈ φ, v ∉ propVars L := fun L hL h => hv ((hφ.mono hext0 L hL) h)
  have hlv : ∀ L ∈ L₁, v ∉ propVars L := fun L hL h => hv (hL₁ L hL h)
  refine ⟨DQBFPrefix.extends_addExist _ _ _ _ _ _,
    ⟨[indExtAndFormula α v Y], rfl, fun A hA => ?_, fun A hA => ?_⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.indExtAnd hvU hvE hφv hlv hα hY⟩⟩
  · rw [List.mem_singleton.1 hA]
    exact propSize_indExtAndFormula_le α v Y
  · rw [List.mem_singleton.1 hA]
    intro w hw
    have hw' := propVars_indExtAndFormula_subset α v Y hw
    simp only [Finset.mem_insert, Finset.mem_union] at hw'
    simp only [DQBFPrefix.allVars_eq_union, DQBFPrefix.addExist_univVars,
      DQBFPrefix.addExist_existVars, Finset.mem_union, Finset.mem_insert]
    rcases hw' with rfl | hαw | hYw
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hαw)
      exact Or.inl (hα l hl)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hYw)
      rcases Finset.mem_union.1 (hY l hl) with hU | hE
      · exact Or.inl hU
      · exact Or.inr (Or.inr hE)

/-- Apply `(IndExt-∨)` with fresh `v ∉ Π₁.allVars`. -/
theorem addIndExtOr {α Y : List (Literal V)} {v : V}
    (hφ : VarsInPrefix pfx0 φ) (hL₁ : VarsInPrefix pfx1 L₁) (hext0 : pfx0.Extends pfx1)
    (hv : v ∉ pfx1.allVars) (hα : ∀ l ∈ α, l.1 ∈ pfx1.univVars) (hY : ∀ y ∈ Y, y.1 ∈ pfx1.allVars) :
    have hvU : v ∉ pfx1.univVars := fun h => hv (Finset.mem_union_left _ h)
    have hvE : v ∉ pfx1.existVars := fun h => hv (Finset.mem_union_right _ h)
    IndExtGrows pfx0 φ pfx1 L₁
      (pfx1.addExist v (indExtDepSet pfx1 α Y) hvU hvE (indExtDepSet_subset_univ pfx1 α Y))
      (indExtOrFormula α v Y :: L₁) 1 (10 * (α.length + Y.length + 2)) := by
  intro hvU hvE
  have hφv : ∀ L ∈ φ, v ∉ propVars L := fun L hL h => hv ((hφ.mono hext0 L hL) h)
  have hlv : ∀ L ∈ L₁, v ∉ propVars L := fun L hL h => hv (hL₁ L hL h)
  refine ⟨DQBFPrefix.extends_addExist _ _ _ _ _ _,
    ⟨[indExtOrFormula α v Y], rfl, fun A hA => ?_, fun A hA => ?_⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.indExtOr hvU hvE hφv hlv hα hY⟩⟩
  · rw [List.mem_singleton.1 hA]
    exact propSize_indExtOrFormula_le α v Y
  · rw [List.mem_singleton.1 hA]
    intro w hw
    have hw' := propVars_indExtOrFormula_subset α v Y hw
    simp only [Finset.mem_insert, Finset.mem_union] at hw'
    simp only [DQBFPrefix.allVars_eq_union, DQBFPrefix.addExist_univVars,
      DQBFPrefix.addExist_existVars, Finset.mem_union, Finset.mem_insert]
    rcases hw' with rfl | hαw | hYw
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hαw)
      exact Or.inl (hα l hl)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hYw)
      rcases Finset.mem_union.1 (hY l hl) with hU | hE
      · exact Or.inl hU
      · exact Or.inr (Or.inr hE)

/-! ### Fresh-variable allocation and dependency-set padding on `ℕ` -/

private theorem sch_pad_base :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 2)) (.or (.atom 1) .falsum)))
      (propIff (.atom 0) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_pad_step :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 4))
          (.and (.atom 1) (.and (Proposition.neg (.atom 1)) Proposition.verum))))
      (.imp
        (.imp Proposition.verum
          (propIff (.atom 2) (.or (.atom 3) (.or (.atom 0) .falsum))))
        (propIff (.atom 2) (.atom 3)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_iff_trans :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 3)) (.atom 1))
      (.imp (propIff (.atom 1) (.atom 2)) (propIff (.atom 0) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

/-- Allocate a fresh `(IndExt-∧)` variable on `ℕ` via `Π₁.freshVar`. -/
theorem addIndExtAndFresh {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
    (α Y : List (Literal ℕ))
    (hφ : VarsInPrefix pfx0 φ) (hL₁ : VarsInPrefix pfx1 L₁) (hext0 : pfx0.Extends pfx1)
    (hα : ∀ l ∈ α, l.1 ∈ pfx1.univVars) (hY : ∀ y ∈ Y, y.1 ∈ pfx1.allVars) :
    ∃ pfx2 v,
      IndExtGrows pfx0 φ pfx1 L₁ pfx2 (indExtAndFormula α v Y :: L₁) 1
        (10 * (α.length + Y.length + 2)) ∧
      v ∉ pfx1.allVars ∧ v ∈ pfx2.existVars ∧ pfx2.univVars = pfx1.univVars ∧
      pfx2.deps v = indExtDepSet pfx1 α Y := by
  let v := pfx1.freshVar
  have hv := pfx1.freshVar_not_mem
  have hvU : v ∉ pfx1.univVars := fun h => hv (Finset.mem_union_left _ h)
  have hvE : v ∉ pfx1.existVars := fun h => hv (Finset.mem_union_right _ h)
  let pfx2 := pfx1.addExist v (indExtDepSet pfx1 α Y) hvU hvE (indExtDepSet_subset_univ pfx1 α Y)
  refine ⟨pfx2, v, addIndExtAnd hφ hL₁ hext0 hv hα hY, hv, Finset.mem_insert_self v _, rfl, ?_⟩
  simp [pfx2]

/-- Allocate a fresh `(IndExt-∨)` variable on `ℕ` via `Π₁.freshVar`. -/
theorem addIndExtOrFresh {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
    (α Y : List (Literal ℕ))
    (hφ : VarsInPrefix pfx0 φ) (hL₁ : VarsInPrefix pfx1 L₁) (hext0 : pfx0.Extends pfx1)
    (hα : ∀ l ∈ α, l.1 ∈ pfx1.univVars) (hY : ∀ y ∈ Y, y.1 ∈ pfx1.allVars) :
    ∃ pfx2 v,
      IndExtGrows pfx0 φ pfx1 L₁ pfx2 (indExtOrFormula α v Y :: L₁) 1
        (10 * (α.length + Y.length + 2)) ∧
      v ∉ pfx1.allVars ∧ v ∈ pfx2.existVars ∧ pfx2.univVars = pfx1.univVars ∧
      pfx2.deps v = indExtDepSet pfx1 α Y := by
  let v := pfx1.freshVar
  have hv := pfx1.freshVar_not_mem
  have hvU : v ∉ pfx1.univVars := fun h => hv (Finset.mem_union_left _ h)
  have hvE : v ∉ pfx1.existVars := fun h => hv (Finset.mem_union_right _ h)
  let pfx2 := pfx1.addExist v (indExtDepSet pfx1 α Y) hvU hvE (indExtDepSet_subset_univ pfx1 α Y)
  refine ⟨pfx2, v, addIndExtOr hφ hL₁ hext0 hv hα hY, hv, Finset.mem_insert_self v _, rfl, ?_⟩
  simp [pfx2]

/-- **Dependency-set padding (`addPadDepSet`)**: given any existential variable `x ∈ Π₁.existVars`
and target dependency set `D` with `Π₁.deps x ⊆ D ⊆ Π₁.univVars`, allocate a fresh existential
variable `x'` with **exact** dependency set `Π₂.deps x' = D` and derive `x' ↔ x` in
`O(|D| + 1)` steps and `O(1)` max formula size. -/
theorem addPadDepSet :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      (x : ℕ) (D : Finset ℕ),
      VarsInPrefix pfx0 φ → VarsInPrefix pfx1 L₁ → pfx0.Extends pfx1 →
      x ∈ pfx1.existVars → pfx1.deps x ⊆ D → D ⊆ pfx1.univVars →
      ∃ pfx2 L₂ x',
        IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ (k * (D.card + 1)) B ∧
        x' ∉ pfx1.allVars ∧ x' ∈ pfx2.existVars ∧ pfx2.univVars = pfx1.univVars ∧
        pfx2.deps x' = D ∧ propIff (.atom x') (.atom x) ∈ L₂ := by
  obtain ⟨nB, BB, hB⟩ := frege_taut2 _ sch_pad_base
  obtain ⟨nS, BS, hS⟩ := frege_taut4 _ sch_pad_step
  obtain ⟨nT, BT, hT⟩ := frege_taut3 _ sch_iff_trans
  let k := nB + nS + nT + 14
  let B := max (max (max BB BS) BT) 40 + 40
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁} x D hφ hL₁ hext0 hxE hsubD hDsub => ?_⟩
  -- Step 0: fresh copy `x₀ ↔ x` with `Πa.deps x₀ = Π₁.deps x`.
  obtain ⟨pfxA, x₀, hg0, hx0_fresh, hx0E, hUa, hdeps0⟩ :=
    addIndExtOrFresh (pfx0 := pfx0) (φ := φ) (L₁ := L₁) [] [(x, true)] hφ hL₁ hext0 (by simp)
      (by simp [DQBFPrefix.allVars_eq_union, hxE])
  have hL_a : VarsInPrefix pfxA (indExtOrFormula [] x₀ [(x, true)] :: L₁) := hg0.varsInPrefix hL₁
  have hdep0_eq : pfxA.deps x₀ = pfx1.deps x := by
    rw [hdeps0]
    ext u
    simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps, pfx1.depSet_exist hxE]
  have hform0_eq : indExtOrFormula [] x₀ [(x, true)] =
      .imp Proposition.verum (propIff (.atom x₀) (.or (.atom x) .falsum)) := by
    simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true]
  have hF0' : FregeBounded [indExtOrFormula [] x₀ [(x, true)]] (propIff (.atom x₀) (.atom x))
      (nB + 1 + 1) (max (max BB (propSize (indExtOrFormula [] x₀ [(x, true)])))
        (propSize (propIff (.atom x₀) (.atom x)))) := by
    have := (hB [indExtOrFormula [] x₀ [(x, true)]] (.atom x₀) (.atom x))
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom x₀) (.or (.atom x) .falsum))) (propIff (.atom x₀) (.atom x))) _ _ at this
    rw [← hform0_eq] at this
    simpa only [propSize_atom, max_self, one_mul] using
      this.mp (FregeBounded.hyp List.mem_cons_self)
  have hx_in_a : x ∈ pfxA.allVars :=
    (Finset.union_subset_union hg0.1.1 hg0.1.2.1) (Finset.mem_union_right _ hxE)
  have hx0_in_a : x₀ ∈ pfxA.allVars := Finset.mem_union_right _ hx0E
  obtain ⟨La, hga, hiff0⟩ := of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfxA)
    (L₁ := indExtOrFormula [] x₀ [(x, true)] :: L₁)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hL_a _ List.mem_cons_self)
    (by intro w hw; simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
          Finset.mem_union, Finset.mem_singleton] at hw
        rcases hw with (rfl | rfl) | (rfl | rfl) <;> assumption)
    hF0'
  have hg_init := hg0.trans hga
  -- Iteratively pad by each `u ∈ (D \ Π₁.deps x).toList`.
  have hloop : ∀ (us : List ℕ) (pfxC : DQBFPrefix ℕ) (Lc : List (Proposition ℕ)) (xc : ℕ),
      VarsInPrefix pfxC Lc → pfx0.Extends pfxC → pfx1.Extends pfxC → pfxC.univVars = pfx1.univVars →
      xc ∈ pfxC.existVars → xc ∉ pfx1.allVars → propIff (.atom xc) (.atom x) ∈ Lc →
      (∀ u ∈ us, u ∈ pfx1.univVars) →
      ∃ pfxF Lf xf,
        IndExtGrows pfx0 φ pfxC Lc pfxF Lf ((nS + nT + 9) * us.length) B ∧
        xf ∉ pfx1.allVars ∧ xf ∈ pfxF.existVars ∧ pfxF.univVars = pfx1.univVars ∧
        pfxF.deps xf = pfxC.deps xc ∪ us.toFinset ∧ propIff (.atom xf) (.atom x) ∈ Lf := by
    intro us
    induction us with
    | nil =>
      intro pfxC Lc xc _ _ _ hUc hxcE hxcF hiff _
      exact ⟨pfxC, Lc, xc, IndExtGrows.refl.mono (by simp) (by omega), hxcF, hxcE, hUc,
        by simp, hiff⟩
    | cons u rest ih =>
      intro pfxC Lc xc hLc hext0c hext1c hUc hxcE hxcF hiff hus
      have huU : u ∈ pfxC.univVars := hUc ▸ hus u List.mem_cons_self
      -- Step 1: `t_u ↔ u ∧ ¬u` with dep set `{u}`.
      obtain ⟨pfxT, tu, hg_t, htu_fresh, htuE, hUt, hdept⟩ :=
        addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := Lc) [] [(u, true), (u, false)]
          hφ hLc hext0c (by simp) (by
            intro l hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> exact Finset.mem_union_left _ huU)
      have hLt := hg_t.varsInPrefix hLc
      have hdept_eq : pfxT.deps tu = {u} := by
        rw [hdept]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps,
          pfxC.depSet_univ huU]
      -- Step 2: `xnext ↔ xc ∨ tu` with dep set `Πc.deps xc ∪ {u}`.
      have hxc_t : xc ∈ pfxT.existVars := hg_t.1.2.1 hxcE
      obtain ⟨pfxN, xn, hg_n, hxn_fresh, hxnE, hUn, hdepn⟩ :=
        addIndExtOrFresh (pfx0 := pfx0) (φ := φ) (L₁ :=
          indExtAndFormula [] tu [(u, true), (u, false)] :: Lc)
          [] [(xc, true), (tu, true)] hφ hLt (hext0c.trans hg_t.1) (by simp)
          (by
            intro l hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact Finset.mem_union_right _ hxc_t
            · exact Finset.mem_union_right _ htuE)
      have hLn := hg_n.varsInPrefix hLt
      have hdepn_eq : pfxN.deps xn = pfxC.deps xc ∪ {u} := by
        rw [hdepn]
        ext w
        simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
          DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
          Finset.mem_singleton]
        constructor
        · rintro ⟨l, rfl | rfl, hw⟩
          · left; rwa [pfxT.depSet_exist hxc_t, hg_t.1.2.2 xc hxcE] at hw
          · right; rw [pfxT.depSet_exist htuE, hdept_eq, Finset.mem_singleton] at hw; exact hw
        · rintro (hw | rfl)
          · exact ⟨(xc, true), Or.inl rfl, by rwa [pfxT.depSet_exist hxc_t, hg_t.1.2.2 xc hxcE]⟩
          · exact ⟨(tu, true), Or.inr rfl, by
              rw [pfxT.depSet_exist htuE, hdept_eq]; exact Finset.mem_singleton_self _⟩
      -- Step 3: derive `xn ↔ xc` and then `xn ↔ x` via Frege.
      set fT := indExtAndFormula [] tu [(u, true), (u, false)]
      set fN := indExtOrFormula [] xn [(xc, true), (tu, true)]
      have hfT_eq : fT = .imp Proposition.verum
          (propIff (.atom tu) (.and (.atom u) (.and (Proposition.neg (.atom u)) Proposition.verum)))
            := by
        simp [fT, indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true,
          litToProp_false]
      have hfN_eq : fN = .imp Proposition.verum
          (propIff (.atom xn) (.or (.atom xc) (.or (.atom tu) .falsum))) := by
        simp [fN, indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true]
      have hS' := hS [fN, fT,
        propIff (.atom xc) (.atom x)] (.atom tu) (.atom u) (.atom xn) (.atom xc)
      change FregeBounded _ (.imp (.imp Proposition.verum
        (propIff (.atom tu) (.and (.atom u) (.and (Proposition.neg (.atom u)) Proposition.verum))))
        (.imp (.imp Proposition.verum
          (propIff (.atom xn) (.or (.atom xc) (.or (.atom tu) .falsum))))
          (propIff (.atom xn) (.atom xc)))) _ _ at hS'
      rw [← hfT_eq, ← hfN_eq] at hS'
      have h_xn_xc := (hS'.mp (FregeBounded.hyp (by simp))).mp (FregeBounded.hyp (by simp))
      have hT' := hT [fN, fT, propIff (.atom xc) (.atom x)] (.atom xn) (.atom xc) (.atom x)
      change FregeBounded _ (.imp (propIff (.atom xn) (.atom xc))
        (.imp (propIff (.atom xc) (.atom x)) (propIff (.atom xn) (.atom x)))) _ _ at hT'
      have h_xn_x := (hT'.mp h_xn_xc).mp (FregeBounded.hyp (by simp))
      have hx_in_n : x ∈ pfxN.allVars :=
        (Finset.union_subset_union (hext1c.trans (hg_t.1.trans hg_n.1)).1
          (hext1c.trans (hg_t.1.trans hg_n.1)).2.1) (Finset.mem_union_right _ hxE)
      have hxn_in_n : xn ∈ pfxN.allVars := Finset.mem_union_right _ hxnE
      obtain ⟨Ln, hgf, hiffn⟩ := of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfxN)
        (L₁ := fN :: fT :: Lc)
        (fun δ hδ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hiff))
        (fun δ hδ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl
          · exact hLn _ List.mem_cons_self
          · exact hLn _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact hLn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hiff)))
        (by intro w hw; simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
              Finset.mem_union, Finset.mem_singleton] at hw
            rcases hw with (rfl | rfl) | (rfl | rfl) <;> assumption)
        h_xn_x
      have hg_step := (hg_t.trans hg_n).trans hgf
      have hxn_fresh1 : xn ∉ pfx1.allVars := fun h =>
        hxn_fresh ((Finset.union_subset_union (hext1c.trans hg_t.1).1
          (hext1c.trans hg_t.1).2.1) h)
      obtain ⟨pfxF, Lf, xf, hg_rest, hxf_fresh, hxfE, hUf, hdepf, hifff⟩ :=
        ih pfxN Ln xn (hg_step.varsInPrefix hLc) (hext0c.trans hg_step.1) (hext1c.trans hg_step.1)
          (hUn.trans (hUt.trans hUc)) hxnE hxn_fresh1 hiffn
          (fun w hw => hus w (List.mem_cons_of_mem _ hw))
      refine ⟨pfxF, Lf, xf, (hg_step.trans hg_rest).mono ?_ ?_, hxf_fresh, hxfE, hUf, ?_, hifff⟩
      · simp only [List.length_cons]; nlinarith
      · have hszT : propSize fT ≤ 40 :=
          (propSize_indExtAndFormula_le [] tu [(u, true), (u, false)]).trans (by simp)
        have hszN : propSize fN ≤ 40 :=
          (propSize_indExtOrFormula_le [] xn [(xc, true), (tu, true)]).trans (by simp)
        have hszI : propSize (propIff (.atom xn) (.atom xc)) ≤ 10 := by
          simp [propSize_propIff, propSize_atom]
        have hszIx : propSize (propIff (.atom xn) (.atom x)) ≤ 10 := by
          simp [propSize_propIff, propSize_atom]
        have hszIc : propSize (propIff (.atom xc) (.atom x)) ≤ 10 := by
          simp [propSize_propIff, propSize_atom]
        dsimp only [B]
        simp only [propSize_imp, propSize_propIff, propSize_atom, max_self, one_mul,
          List.length_nil, List.length_cons]
        omega
      · rw [hdepf, hdepn_eq]
        ext w; simp
  let us := (D \ pfx1.deps x).toList
  have hus_sub : ∀ u ∈ us, u ∈ pfx1.univVars := fun u hu =>
    hDsub (Finset.mem_sdiff.1 (Finset.mem_toList.1 hu)).1
  have hus_len : us.length ≤ D.card := by
    rw [Finset.length_toList]
    exact Finset.card_le_card Finset.sdiff_subset
  obtain ⟨pfxF, Lf, xf, hg_loop, hxf_fresh, hxfE, hUf, hdepf, hifff⟩ :=
    hloop us pfxA La x₀ (hg_init.varsInPrefix hL₁) (hext0.trans hg_init.1) hg_init.1 hUa hx0E
      hx0_fresh hiff0 hus_sub
  refine ⟨pfxF, Lf, xf, (hg_init.trans hg_loop).mono ?_ ?_, hxf_fresh, hxfE, hUf, ?_, hifff⟩
  · dsimp only [k]
    have hmul : (nS + nT + 9) * us.length ≤ (nS + nT + 9) * D.card :=
      Nat.mul_le_mul_left _ hus_len
    nlinarith
  · have hsz0 : propSize (indExtOrFormula [] x₀ [(x, true)]) ≤ 30 :=
      (propSize_indExtOrFormula_le [] x₀ [(x, true)]).trans (by simp)
    have hszI0 : propSize (propIff (.atom x₀) (.atom x)) ≤ 10 := by
      simp [propSize_propIff, propSize_atom]
    dsimp only [B]
    simp only [List.length_nil, List.length_cons]
    omega
  · rw [hdepf, hdep0_eq]
    ext w
    simp only [us, Finset.mem_union, List.mem_toFinset, Finset.mem_toList, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨hD, _⟩)
      · exact hsubD h
      · exact hD
    · intro hD
      by_cases hx : w ∈ pfx1.deps x
      · exact Or.inl hx
      · exact Or.inr ⟨hD, hx⟩

end IndExtGrows

end Papers.arxiv_2505_20069
