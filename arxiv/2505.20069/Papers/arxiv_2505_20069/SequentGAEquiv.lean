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

public import Papers.arxiv_2505_20069.SequentG
import Mathlib.Tactic.Linarith

/-!
# Lemma 10 (`lem:aequiv`, `mainlncs.tex:1926`): Substitution Equivalence for `IndExt` Chains

This module proves **Lemma 10** (`lem_aequiv`, `mainlncs.tex:1926`) and the universal-reduction
helper `indExtGrows_reduce_conj_cond` for conjunctive guards.

## Main definitions

- `Papers.arxiv_2505_20069.IndExtStep`: one `IndExt-∧`/`IndExt-∨` step record for Lemma 10.

## Main results

- `Papers.arxiv_2505_20069.indExtGrows_reduce_conj_cond`: universal reduction of a conjunction
  of universal guard literals from an implication.
- `Papers.arxiv_2505_20069.lem_aequiv`: **Lemma 10 (`mainlncs.tex:1926`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

/-! ### 5. Lemma 10 (`lem:aequiv`, `mainlncs.tex:1926`) -/

private theorem sch_aequiv_drop_and_verum :
    IsTautology (Proposition.imp
      (.imp (.and Proposition.verum (.atom (0 : Fin 2))) (.atom 1))
      (.imp (.atom 0) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_aequiv_drop_cons_verum :
    IsTautology (Proposition.imp
      (.imp (.and (.and Proposition.verum (.atom (0 : Fin 3))) (.atom 1)) (.atom 2))
      (.imp (.and (.atom 0) (.atom 1)) (.atom 2))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_aequiv_drop_cons_neg_bot :
    IsTautology (Proposition.imp
      (.imp (.and (.and (Proposition.neg .falsum) (.atom (0 : Fin 3))) (.atom 1)) (.atom 2))
      (.imp (.and (.atom 0) (.atom 1)) (.atom 2))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_falsum_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_imp_refl_ae :
    IsTautology (Proposition.imp (.atom (0 : Fin 1)) (.atom 0)) := by
  intro σ; simp

private theorem sch_ae_step1 :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 5)) (propIff (.atom 2) (.atom 3)))
      (.imp (.imp (.atom 1) (propIff (.atom 3) (.atom 4)))
        (.imp (.and (.atom 0) (.atom 1)) (propIff (.atom 2) (.atom 4))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_ae_step2 :
    IsTautology (Proposition.imp
      (.imp (.and (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 4)))
      (.imp (.imp (.atom 0) (propIff (.atom 3) (.atom 4)))
        (.imp (.and (.atom 0) (.atom 1)) (propIff (.atom 2) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_iff_refl_ae :
    IsTautology (propIff (.atom (0 : Fin 1)) (.atom 0)) := by
  intro σ; simp [eval_propIff]

/-- Helper: reduce a list `α` of universal literals from `propConj (α.map litToProp) ∧ C → G`,
provided no variable of `C` or `G` depends on any `u ∈ α` (and `α` has no duplicate vars). -/
theorem indExtGrows_reduce_conj_cond :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      (α : List (Literal ℕ)) (C G : Proposition ℕ),
      .imp (.and (propConj (α.map litToProp)) C) G ∈ L₁ →
      (∀ l ∈ α, l.1 ∈ pfx1.univVars) →
      (α.map Prod.fst).Nodup →
      propVars C ⊆ pfx1.allVars → propVars G ⊆ pfx1.allVars →
      (∀ l ∈ α, l.1 ∉ propVars C ∧ l.1 ∉ propVars G) →
      (∀ l ∈ α, ∀ x ∈ propVars C ∪ propVars G, x ∈ pfx1.existVars → l.1 ∉ pfx1.deps x) →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
          (k * (α.length + 1)) (B * (α.length + propSize C + propSize G + 1)) ∧
        .imp C G ∈ L₂ := by
  obtain ⟨nV, BV, hV⟩ := frege_taut2 _ sch_aequiv_drop_and_verum
  obtain ⟨n1, B1, h1⟩ := frege_taut3 _ sch_aequiv_drop_cons_verum
  obtain ⟨n2, B2, h2⟩ := frege_taut3 _ sch_aequiv_drop_cons_neg_bot
  let k := nV + n1 + n2 + 8
  let B := 24 * (BV + B1 + B2 + 12)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁} α C G hmem hαU hnd hCv hGv hnotCG hndCG => ?_⟩
  induction α generalizing L₁ with
  | nil =>
    simp only [List.map_nil, propConj_nil, List.length_nil] at hmem ⊢
    have hV' := hV [.imp (.and Proposition.verum C) G] C G
    change FregeBounded _ (.imp (.imp (.and Proposition.verum C) G) (.imp C G)) _ _ at hV'
    have hF := hV'.mp (FregeBounded.hyp List.mem_cons_self)
    have hszC := one_le_propSize C; have hszG := one_le_propSize G
    obtain ⟨L₂, hg, hout⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := L₁) (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hmem)
      (fun δ hδ => by
        rw [List.mem_singleton.1 hδ]
        intro w hw; simp only [propVars_imp, propVars_and, propVars_bot, Finset.mem_union,
          Finset.notMem_empty, or_false, false_or] at hw
        exact hw.elim (fun h => hCv h) (fun h => hGv h))
      (by intro w hw; simp only [propVars_imp, Finset.mem_union] at hw
          exact hw.elim (fun h => hCv h) (fun h => hGv h)) hF
    refine ⟨L₂, hg.mono (by dsimp only [k]; omega) ?_, hout⟩
    set S := propSize C + propSize G + 1
    have h24S : 24 * S ≤ B * S := Nat.mul_le_mul_right S (by dsimp only [B]; omega)
    have hBV : max (propSize C) (propSize G) * BV ≤ B * S := by
      calc _ ≤ S * BV := Nat.mul_le_mul_right BV (by omega)
        _ = BV * S := Nat.mul_comm _ _
        _ ≤ B * S := Nat.mul_le_mul_right S (by dsimp only [B]; omega)
    simp only [zero_add, propSize_imp, propSize_and, propSize_bot]
    change _ ≤ B * S
    exact max_le (max_le hBV (by omega)) (by omega)
  | cons l rest ih =>
    rcases l with ⟨u, b⟩
    have hnd' := List.nodup_cons.1 hnd
    have huU : u ∈ pfx1.univVars := hαU (u, b) List.mem_cons_self
    have hu_not_rest : u ∉ propVars (propConj (rest.map litToProp)) := fun h => by
      obtain ⟨r, hr, hru⟩ := List.mem_map.1
        (List.mem_toFinset.1 (propVars_propConj_litToProp rest h))
      exact hnd'.1 (List.mem_map.2 ⟨r, hr, hru⟩)
    have hnot_u : (u, b).1 ∉ propVars C ∧ (u, b).1 ∉ propVars G := hnotCG (u, b) List.mem_cons_self
    have hvars_line : propVars (.imp (.and (propConj (((u, b) :: rest).map litToProp)) C) G) ⊆
        pfx1.allVars := by
      intro w hw
      simp only [propVars_imp, propVars_and, Finset.mem_union] at hw
      rcases hw with (h | h) | h
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1
          (List.mem_toFinset.1 (propVars_propConj_litToProp ((u, b) :: rest) h))
        exact Finset.mem_union_left _ (hαU r hr)
      · exact hCv h
      · exact hGv h
    have hnd_line : ∀ x ∈ propVars (.imp (.and (propConj (((u, b) :: rest).map litToProp)) C) G),
        x ∈ pfx1.existVars → u ∉ pfx1.deps x := by
      intro x hx hxE
      simp only [propVars_imp, propVars_and, Finset.mem_union] at hx
      rcases hx with (h | h) | h
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1
          (List.mem_toFinset.1 (propVars_propConj_litToProp ((u, b) :: rest) h))
        exact absurd hxE (Finset.disjoint_left.1 pfx1.disjoint (hαU r hr))
      · exact hndCG (u, b) List.mem_cons_self x (Finset.mem_union_left _ h) hxE
      · exact hndCG (u, b) List.mem_cons_self x (Finset.mem_union_right _ h) hxE
    have hgRed := IndExtGrows.addForallRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₁) b
      hmem huU hvars_line hnd_line
    have hsub_eq : propSubstVar u (boolToProp b)
        (.imp (.and (propConj (((u, b) :: rest).map litToProp)) C) G) =
        .imp (.and (.and (if b then Proposition.verum else Proposition.neg .falsum)
          (propConj (rest.map litToProp))) C) G := by
      rw [propSubstVar_imp, propSubstVar_and, List.map_cons, propConj_cons, propSubstVar_and,
        propSubstVar_of_not_mem hu_not_rest, propSubstVar_of_not_mem hnot_u.1,
        propSubstVar_of_not_mem hnot_u.2]
      cases b
      · simp [litToProp_false, propSubstVar_atom, boolToProp_false]
      · simp [litToProp_true, propSubstVar_atom, boolToProp_true]
    rw [hsub_eq] at hgRed
    have hszR := propSize_propConj_litToProp_le rest
    have hszC := one_le_propSize C; have hszG := one_le_propSize G
    set subLine := Proposition.imp
      (.and (.and (if b then Proposition.verum else Proposition.neg .falsum)
        (propConj (rest.map litToProp))) C) G
    set S := rest.length + 1 + propSize C + propSize G + 1
    have h24S : 24 * S ≤ B * S := Nat.mul_le_mul_right S (by dsimp only [B]; omega)
    have hF_drop : FregeBounded [subLine] (.imp (.and (propConj (rest.map litToProp)) C) G)
        (max n1 n2 + 2) (B * S) := by
      have hmx : max (propSize (propConj (rest.map litToProp)))
          (max (propSize C) (propSize G)) ≤ 4 * S :=
        max_le (by omega) (max_le (by omega) (by omega))
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, subLine] at *
        have h2' := h2 [subLine] (propConj (rest.map litToProp)) C G
        change FregeBounded _ (.imp subLine (.imp (.and (propConj (rest.map litToProp)) C) G))
          _ _ at h2'
        have hs := h2'.mp (FregeBounded.hyp List.mem_cons_self)
        have hB2 : max (propSize (propConj (rest.map litToProp)))
            (max (propSize C) (propSize G)) * B2 ≤ B * S := by
          calc _ ≤ (4 * S) * B2 := Nat.mul_le_mul_right B2 hmx
            _ = (4 * B2) * S := by rw [Nat.mul_right_comm]
            _ ≤ B * S := Nat.mul_le_mul_right S (by dsimp only [B]; omega)
        refine hs.mono (fun _ h => h) (by omega) ?_
        simp only [subLine, propSize_imp, propSize_and, propSize_bot, propSize_falsum,
          Bool.false_eq_true, ↓reduceIte]
        exact max_le (max_le hB2 (by omega)) (by omega)
      · simp only [↓reduceIte, subLine] at *
        have h1' := h1 [subLine] (propConj (rest.map litToProp)) C G
        change FregeBounded _ (.imp subLine (.imp (.and (propConj (rest.map litToProp)) C) G))
          _ _ at h1'
        have hs := h1'.mp (FregeBounded.hyp List.mem_cons_self)
        have hB1 : max (propSize (propConj (rest.map litToProp)))
            (max (propSize C) (propSize G)) * B1 ≤ B * S := by
          calc _ ≤ (4 * S) * B1 := Nat.mul_le_mul_right B1 hmx
            _ = (4 * B1) * S := by rw [Nat.mul_right_comm]
            _ ≤ B * S := Nat.mul_le_mul_right S (by dsimp only [B]; omega)
        refine hs.mono (fun _ h => h) (by omega) ?_
        simp only [subLine, propSize_imp, propSize_and, propSize_bot, ↓reduceIte]
        exact max_le (max_le hB1 (by omega)) (by omega)
    have hrest_vars : propVars (.imp (.and (propConj (rest.map litToProp)) C) G) ⊆
        pfx1.allVars := by
      intro w hw
      simp only [propVars_imp, propVars_and, Finset.mem_union] at hw
      rcases hw with (h | h) | h
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1
          (List.mem_toFinset.1 (propVars_propConj_litToProp rest h))
        exact Finset.mem_union_left _ (hαU r (List.mem_cons_of_mem _ hr))
      · exact hCv h
      · exact hGv h
    have hsub_vars : propVars subLine ⊆ pfx1.allVars := by
      intro w hw
      have h1' : propVars subLine ⊆ propVars (.imp (.and (propConj (rest.map litToProp)) C) G) := by
        cases b <;> simp [subLine]
      exact hrest_vars (h1' hw)
    obtain ⟨L₂, hgDrop, hmem2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := subLine :: L₁) (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
      (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hsub_vars) hrest_vars hF_drop
    obtain ⟨L₃, hgRest, hfin⟩ := ih hmem2 (fun r hr => hαU r (List.mem_cons_of_mem _ hr)) hnd'.2
      (fun r hr => hnotCG r (List.mem_cons_of_mem _ hr))
      (fun r hr => hndCG r (List.mem_cons_of_mem _ hr))
    refine ⟨L₃, ((hgRed.trans hgDrop).trans hgRest).mono
      (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; dsimp only [k]; omega) ?_, hfin⟩
    have hszOrig : propSize (.imp (.and (propConj (((u, b) :: rest).map litToProp)) C) G) ≤
        4 * S + 4 := by
      have := propSize_propConj_litToProp_le ((u, b) :: rest)
      simp only [List.length_cons, propSize_imp, propSize_and] at this ⊢; omega
    have hB_mon : B * (rest.length + propSize C + propSize G + 1) ≤ B * S :=
      Nat.mul_le_mul_left B (by omega)
    simp only [List.length_cons]
    have hSeq : rest.length + 1 + propSize C + propSize G + 1 = S := rfl
    rw [hSeq]
    exact max_le (max_le (by omega) le_rfl) hB_mon

/-- One `IndExt` step record for **Lemma 10 (`lem:aequiv`, `mainlncs.tex:1926`)**:
either `IndExt-∧` (`isAnd = true`) or `IndExt-∨` (`isAnd = false`), with guard `α` and body `Y`. -/
structure IndExtStep where
  /-- `true` for `(IndExt-∧)`, `false` for `(IndExt-∨)`. -/
  isAnd : Bool
  /-- Universal guard literal list `α`. -/
  α : List (Literal ℕ)
  /-- Fresh extension variable `v`. -/
  v : ℕ
  /-- Body literal list `Y`. -/
  Y : List (Literal ℕ)

/-- Formula emitted by an `IndExtStep`. -/
@[expose] def IndExtStep.formula (st : IndExtStep) : Proposition ℕ :=
  if st.isAnd then indExtAndFormula st.α st.v st.Y else indExtOrFormula st.α st.v st.Y

/-- Body of an `IndExtStep` (`⋀ Y` or `⋁ Y`). -/
@[expose] def IndExtStep.body (st : IndExtStep) : Proposition ℕ :=
  if st.isAnd then propConj (st.Y.map litToProp) else propDisj (st.Y.map litToProp)

private theorem propSize_indExtStep_body_le (st : IndExtStep) :
    propSize st.body ≤ 4 * st.Y.length + 3 := by
  unfold IndExtStep.body
  cases st.isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction st.Y with
    | nil => simp
    | cons l rest ih =>
      simp only [List.map_cons, propDisj_cons, propSize_or, List.length_cons]
      have := propSize_litToProp_le l; omega
  · simp only [↓reduceIte]
    exact propSize_propConj_litToProp_le st.Y

private theorem propSize_indExtStep_formula_le (st : IndExtStep) :
    propSize st.formula ≤ 10 * (st.α.length + st.Y.length + 2) := by
  unfold IndExtStep.formula
  cases st.isAnd
  · exact propSize_indExtOrFormula_le st.α st.v st.Y
  · exact propSize_indExtAndFormula_le st.α st.v st.Y

private theorem indExtStep_formula_eq (st : IndExtStep) :
    st.formula = .imp (propConj (st.α.map litToProp)) (propIff (.atom st.v) st.body) := by
  unfold IndExtStep.formula IndExtStep.body
  cases st.isAnd <;> rfl

/-- **Lemma 10 (`lem:aequiv`, `mainlncs.tex:1926`)**: let `x` be a universal variable and `b` a
variable in `pfx1.allVars`. Given two aligned lists `ts` and `ts'` of `k` `IndExt` definitions in
`(pfx1, L₁)` whose `i`-th steps have the same guard `α_i` (containing neither `x` nor any variable
of `D_b`) and whose input literals `Y_i'` replace each prior `t_j` by `t_j'` and `x` by `b`,
`IndExtFrege + ∀red` derives `(x ↔ b) → (t_i ↔ t_i')` for every `i < k` in `O(w * k)` steps and
`O(w)` formula size, where `w` is the maximum width (`|α_i| + |Y_i| + 1`). -/
theorem lem_aequiv :
    ∃ c B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      (x b : ℕ) (ts ts' : List IndExtStep) (w : ℕ),
      x ∈ pfx1.univVars → b ∈ pfx1.allVars →
      (hlen : ts.length = ts'.length) →
      (∀ i (hi : i < ts.length),
        let s := ts[i]
        let s' := ts'[i]'(by omega)
        s.isAnd = s'.isAnd ∧ s.α = s'.α ∧
        s.α.length + s.Y.length + 1 ≤ w ∧
        (s.α.map Prod.fst).Nodup ∧
        (∀ l ∈ s.α, l.1 ∈ pfx1.univVars ∧ l.1 ≠ x ∧ l.1 ∉ pfx1.depSet b) ∧
        s.v ∈ pfx1.existVars ∧ s'.v ∈ pfx1.existVars ∧
        (∀ l ∈ s.α, l.1 ∉ pfx1.deps s.v ∧ l.1 ∉ pfx1.deps s'.v) ∧
        s.formula ∈ L₁ ∧ s'.formula ∈ L₁ ∧
        (∀ l ∈ s.Y, l.1 ∈ pfx1.allVars) ∧ (∀ l ∈ s'.Y, l.1 ∈ pfx1.allVars) ∧
        s'.Y = s.Y.map (fun l =>
          if l.1 = x then (b, l.2)
          else match ts.take i |>.findIdx? (fun st => st.v == l.1) with
            | some j => if hj : j < ts'.length then ((ts'[j]'hj).v, l.2) else l
            | none => l)) →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (c * (w + 1) * (ts.length + 1)) (B * (w + 1)) ∧
        ∀ i (hi : i < ts.length),
          .imp (propIff (.atom x) (.atom b))
            (propIff (.atom ts[i].v) (.atom (ts'[i]'(by omega)).v)) ∈ L₂ := by
  obtain ⟨cS, BS, hS⟩ := frege_cond_subst_equiv (V := ℕ)
  obtain ⟨nRefl, BRefl, hRefl⟩ := frege_taut1 _ sch_imp_refl_ae
  obtain ⟨n1, B1, h1⟩ := frege_taut5 _ sch_ae_step1
  obtain ⟨n2, B2, h2⟩ := frege_taut5 _ sch_ae_step2
  obtain ⟨kRed, BRed, hRed⟩ := indExtGrows_reduce_conj_cond
  let c := 16 * (cS + nRefl + n1 + n2 + kRed + 12)
  let B := 64 * (BS + BRefl + B1 + B2 + BRed + 24)
  refine ⟨c, B, fun {pfx0 pfx1 φ L₁} x b ts ts' w hxU hbAll hlen hspec => ?_⟩
  let C : Proposition ℕ := propIff (.atom x) (.atom b)
  have hCv : propVars C ⊆ pfx1.allVars := by
    intro v hv
    simp only [C, propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom, Finset.mem_union,
      Finset.mem_singleton] at hv
    rcases hv with (rfl | rfl) | (rfl | rfl)
    · exact Finset.mem_union_left _ hxU
    · exact hbAll
    · exact hbAll
    · exact Finset.mem_union_left _ hxU
  have hszC : propSize C = 7 := by simp [C, propIff_eq_and_imp]
  -- Step 0: derive `C → C` once so every step can substitute `x ↦ b`.
  have hF_CC : FregeBounded ([] : List (Proposition ℕ)) (.imp C C) nRefl (7 * BRefl) := by
    have h := hRefl [] C
    change FregeBounded [] (.imp C C) _ _ at h
    simpa [hszC] using h
  obtain ⟨L₀, hg₀, hCC_in⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
    (L₁ := L₁) (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    (by intro v hv; simp only [propVars_imp, Finset.mem_union] at hv
        exact hv.elim (fun h => hCv h) (fun h => hCv h)) hF_CC
  -- Prove by induction on `n ≤ ts.length` that we derive `C → (ts[i].v ↔ ts'[i].v)` for `i < n`.
  have hprefix : ∀ (n : ℕ) (hn : n ≤ ts.length),
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₀ pfx1 L₂ (c * (w + 1) * n) (B * (w + 1)) ∧
        ∀ i (hi : i < n),
          .imp C (propIff (.atom (ts[i]'(by omega)).v) (.atom (ts'[i]'(by omega)).v)) ∈ L₂ := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨L₀, IndExtGrows.refl.mono (by simp) (by omega), fun i hi => by omega⟩
    | succ m ih =>
      obtain ⟨Lm, hgm, hm_prev⟩ := ih (by omega)
      have hm_lt : m < ts.length := by omega
      obtain ⟨hAnd, hα_eq, hw_le, hnd, hα_ok, hsvE, hs'vE, hα_nd, hf1, hf2, hYv1, hYv2, hYmap⟩ :=
        hspec m hm_lt
      set s := ts[m]'hm_lt
      set s' := ts'[m]'(by omega)
      let f : ℕ → Proposition ℕ := fun v =>
        if v = x then .atom b
        else match (ts.take m).findIdx? (fun st => st.v == v) with
          | some j => if hj : j < ts'.length then .atom (ts'[j]'hj).v else .atom v
          | none => .atom v
      have hbody_sub : s.body.subst f = s'.body := by
        have hlit_sub : ∀ l : Literal ℕ, (litToProp l).subst f =
            litToProp (if l.1 = x then (b, l.2)
              else match (ts.take m).findIdx? (fun st => st.v == l.1) with
                | some j => if hj : j < ts'.length then ((ts'[j]'hj).v, l.2) else l
                | none => l) := fun ⟨v, pol⟩ => by
          by_cases h1 : v = x
          · subst h1
            cases pol
            · simp only [litToProp_false, ↓reduceIte]
              change Proposition.neg (f v) = Proposition.neg (.atom b)
              simp only [f, ↓reduceIte]
            · simp only [litToProp_true, ↓reduceIte, Proposition.subst, f]
          · cases hfind : (ts.take m).findIdx? (fun st => st.v == v) with
            | none =>
              cases pol
              · simp only [litToProp_false, h1, ↓reduceIte]
                change Proposition.neg (f v) = Proposition.neg (.atom v)
                simp only [f, h1, ↓reduceIte, hfind]
              · simp only [litToProp_true, h1, ↓reduceIte, hfind, Proposition.subst, f]
            | some j =>
              by_cases hj : j < ts'.length
              · cases pol
                · simp only [litToProp_false, h1, ↓reduceIte, hj, ↓reduceDIte]
                  change Proposition.neg (f v) = Proposition.neg (.atom (ts'[j]'hj).v)
                  simp only [f, h1, ↓reduceIte, hfind, hj, ↓reduceDIte]
                · simp only [litToProp_true, h1, ↓reduceIte, hfind, hj, ↓reduceDIte,
                    Proposition.subst, f]
              · cases pol
                · simp only [litToProp_false, h1, ↓reduceIte, hj, ↓reduceDIte]
                  change Proposition.neg (f v) = Proposition.neg (.atom v)
                  simp only [f, h1, ↓reduceIte, hfind, hj, ↓reduceDIte]
                · simp only [litToProp_true, h1, ↓reduceIte, hfind, hj, ↓reduceDIte,
                    Proposition.subst, f]
        have hconj_sub : ∀ ls : List (Literal ℕ),
            (propConj (ls.map litToProp)).subst f =
              propConj ((ls.map (fun l =>
                if l.1 = x then (b, l.2)
                else match (ts.take m).findIdx? (fun st => st.v == l.1) with
                  | some j => if hj : j < ts'.length then ((ts'[j]'hj).v, l.2) else l
                  | none => l)).map litToProp) := fun ls => by
          induction ls with
          | nil =>
            simp only [List.map_nil, propConj_nil]
            rfl
          | cons l rest ihl =>
            simp only [List.map_cons, propConj_cons]
            rw [← hlit_sub l, ← ihl]
            rfl
        have hdisj_sub : ∀ ls : List (Literal ℕ),
            (propDisj (ls.map litToProp)).subst f =
              propDisj ((ls.map (fun l =>
                if l.1 = x then (b, l.2)
                else match (ts.take m).findIdx? (fun st => st.v == l.1) with
                  | some j => if hj : j < ts'.length then ((ts'[j]'hj).v, l.2) else l
                  | none => l)).map litToProp) := fun ls => by
          induction ls with
          | nil =>
            simp only [List.map_nil, propDisj_nil]
            rfl
          | cons l rest ihl =>
            simp only [List.map_cons, propDisj_cons]
            rw [← hlit_sub l, ← ihl]
            rfl
        simp only [IndExtStep.body, hAnd, hYmap]
        cases s'.isAnd
        · exact hdisj_sub s.Y
        · exact hconj_sub s.Y
      -- Build small explicit premise list `Γm ⊆ Lm` with all variables in `pfx1.allVars`.
      let prevList : List (Proposition ℕ) :=
        (List.range m).map fun j =>
          if hj : j < ts.length then
            .imp C (propIff (.atom (ts[j]'hj).v) (.atom (ts'[j]'(by omega)).v))
          else .imp C C
      let Γm : List (Proposition ℕ) := s.formula :: s'.formula :: .imp C C :: prevList
      have hΓm_sub : Γm ⊆ Lm := by
        intro δ hδ
        simp only [Γm, List.mem_cons] at hδ
        rcases hδ with rfl | rfl | rfl | hp
        · exact hgm.subset (hg₀.subset hf1)
        · exact hgm.subset (hg₀.subset hf2)
        · exact hgm.subset hCC_in
        · obtain ⟨j, hjr, rfl⟩ := List.mem_map.1 hp
          have hjm : j < m := List.mem_range.1 hjr
          have hjlt : j < ts.length := by omega
          simp only [hjlt, ↓reduceDIte]
          exact hm_prev j hjm
      have hΓm_vars : ∀ δ ∈ Γm, propVars δ ⊆ pfx1.allVars := by
        intro δ hδ
        simp only [Γm, List.mem_cons] at hδ
        rcases hδ with rfl | rfl | rfl | hp
        · intro v hv
          have hsub : propVars s.formula ⊆
              insert s.v ((s.α.map Prod.fst).toFinset ∪ (s.Y.map Prod.fst).toFinset) := by
            unfold IndExtStep.formula; cases s.isAnd
            · exact propVars_indExtOrFormula_subset _ _ _
            · exact propVars_indExtAndFormula_subset _ _ _
          have hv' := hsub hv
          simp only [Finset.mem_insert, Finset.mem_union] at hv'
          rcases hv' with rfl | hαv | hYv
          · exact Finset.mem_union_right _ hsvE
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hαv)
            exact Finset.mem_union_left _ (hα_ok l hl).1
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hYv)
            exact hYv1 l hl
        · intro v hv
          have hsub : propVars s'.formula ⊆
              insert s'.v ((s'.α.map Prod.fst).toFinset ∪ (s'.Y.map Prod.fst).toFinset) := by
            unfold IndExtStep.formula; cases s'.isAnd
            · exact propVars_indExtOrFormula_subset _ _ _
            · exact propVars_indExtAndFormula_subset _ _ _
          have hv' := hsub hv
          simp only [Finset.mem_insert, Finset.mem_union] at hv'
          rcases hv' with rfl | hαv | hYv
          · exact Finset.mem_union_right _ hs'vE
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hαv)
            rw [← hα_eq] at hl
            exact Finset.mem_union_left _ (hα_ok l hl).1
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hYv)
            exact hYv2 l hl
        · intro v hv; simp only [propVars_imp, Finset.mem_union] at hv
          exact hv.elim (fun h => hCv h) (fun h => hCv h)
        · obtain ⟨j, hjr, rfl⟩ := List.mem_map.1 hp
          have hjm : j < m := List.mem_range.1 hjr
          have hjlt : j < ts.length := by omega
          simp only [hjlt, ↓reduceDIte]
          intro v hv
          simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom,
            Finset.mem_union,
            Finset.mem_singleton] at hv
          have hspj := hspec j hjlt
          rcases hv with hvC | ((rfl | rfl) | (rfl | rfl))
          · exact hCv hvC
          · exact Finset.mem_union_right _ hspj.2.2.2.2.2.1
          · exact Finset.mem_union_right _ hspj.2.2.2.2.2.2.1
          · exact Finset.mem_union_right _ hspj.2.2.2.2.2.2.1
          · exact Finset.mem_union_right _ hspj.2.2.2.2.2.1
      have hBody : FregeBounded Γm (.imp C (propIff s.body s'.body))
          (cS * propSize s.body) (BS * (1 * propSize s.body + propSize C)) := by
        rw [← hbody_sub]
        refine hS Γm C f 1 s.body le_rfl (fun v => ?_) (fun v _ => ?_)
        · dsimp only [f]
          by_cases hvx : v = x
          · simp [hvx]
          · simp only [hvx, ↓reduceIte]
            cases (ts.take m).findIdx? (fun st => st.v == v) with
            | none => simp
            | some j => by_cases hj : j < ts'.length <;> simp [hj]
        · dsimp only [f]
          by_cases hvx : v = x
          · subst hvx
            simp only [↓reduceIte]
            right
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · simp only [hvx, ↓reduceIte]
            cases hfind : (ts.take m).findIdx? (fun st => st.v == v) with
            | none => left; rfl
            | some j =>
              have hlen_take : (ts.take m).length = m := by simp [List.length_take]; omega
              have hlt_take : j < (ts.take m).length :=
                List.findIdx?_eq_some_iff_findIdx_eq.1 hfind |>.1
              have hjm : j < m := by omega
              have hjlt : j < ts.length := by omega
              have hj' : j < ts'.length := by omega
              have hveq : (ts[j]'hjlt).v = v := by
                have hsat := (List.findIdx?_eq_some_iff_getElem.1 hfind).2.1
                simp only [List.getElem_take, beq_iff_eq] at hsat
                exact hsat
              simp only [hj', ↓reduceDIte]
              right
              refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
              refine List.mem_map.2 ⟨j, List.mem_range.2 hjm, ?_⟩
              simp only [hjlt, ↓reduceDIte, hveq]
      -- Combine `s.formula`, `hBody`, and `s'.formula` into `P ∧ C → (s.v ↔ s'.v)`.
      set P := propConj (s.α.map litToProp)
      have hP_eq : s.formula = .imp P (propIff (.atom s.v) s.body) := indExtStep_formula_eq s
      have hP'_eq : s'.formula = .imp P (propIff (.atom s'.v) s'.body) := by
        rw [indExtStep_formula_eq s', ← hα_eq]
      have hszP : propSize P ≤ 4 * w + 3 := (propSize_propConj_litToProp_le s.α).trans (by omega)
      have hszB1 : propSize s.body ≤ 4 * w + 3 := (propSize_indExtStep_body_le s).trans (by omega)
      have hszB2 : propSize s'.body ≤ 4 * w + 3 := by
        have := propSize_indExtStep_body_le s'
        rw [hYmap, List.length_map] at this; omega
      have hszF1 : propSize s.formula ≤ 10 * (w + 2) :=
        (propSize_indExtStep_formula_le s).trans (by omega)
      have hszF2 : propSize s'.formula ≤ 10 * (w + 2) := by
        have := propSize_indExtStep_formula_le s'
        rw [← hα_eq, hYmap, List.length_map] at this; omega
      have h1' := h1 Γm P C (.atom s.v) s.body s'.body (8 * (w + 1))
        (by omega) (by omega) (by simp; omega) (by omega) (by omega) (by omega)
      change FregeBounded Γm (.imp (.imp P (propIff (.atom s.v) s.body))
        (.imp (.imp C (propIff s.body s'.body))
          (.imp (.and P C) (propIff (.atom s.v) s'.body)))) _ _ at h1'
      rw [← hP_eq] at h1'
      have hmid := (h1'.mp (FregeBounded.hyp List.mem_cons_self)).mp hBody
      have h2' := h2 Γm P C (.atom s.v) (.atom s'.v) s'.body (8 * (w + 1))
        (by omega) (by omega) (by simp; omega) (by simp; omega) (by omega) (by omega)
      change FregeBounded Γm (.imp (.imp (.and P C) (propIff (.atom s.v) s'.body))
        (.imp (.imp P (propIff (.atom s'.v) s'.body))
          (.imp (.and P C) (propIff (.atom s.v) (.atom s'.v))))) _ _ at h2'
      rw [← hP'_eq] at h2'
      have hPC := (h2'.mp hmid).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      have hPC_clean : FregeBounded Γm (.imp (.and P C) (propIff (.atom s.v) (.atom s'.v)))
          ((4 * cS + n1 + n2 + 6) * (w + 1)) (B * (w + 1)) := by
        refine hPC.mono (fun _ h => h) ?_ ?_
        · have h1a : cS * propSize s.body ≤ 4 * cS * (w + 1) := by
            calc _ ≤ cS * (4 * (w + 1)) := Nat.mul_le_mul_left _ (by omega)
              _ = 4 * cS * (w + 1) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          have h2a : n1 + n2 + 6 ≤ (n1 + n2 + 6) * (w + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          simp only [Nat.add_mul] at *; omega
        · have hB_ge : ∀ d, d ≤ B → d * (w + 1) ≤ B * (w + 1) :=
            fun d hd => Nat.mul_le_mul_right (w + 1) hd
          have h64 : 64 * (w + 1) ≤ B * (w + 1) := hB_ge 64 (by dsimp only [B]; omega)
          have hB1_le : 8 * (w + 1) * B1 ≤ B * (w + 1) := by
            calc _ = (8 * B1) * (w + 1) := by rw [Nat.mul_right_comm]
              _ ≤ B * (w + 1) := hB_ge _ (by dsimp only [B]; omega)
          have hB2_le : 8 * (w + 1) * B2 ≤ B * (w + 1) := by
            calc _ = (8 * B2) * (w + 1) := by rw [Nat.mul_right_comm]
              _ ≤ B * (w + 1) := hB_ge _ (by dsimp only [B]; omega)
          have hBS_le : BS * (1 * propSize s.body + propSize C) ≤ B * (w + 1) := by
            calc _ ≤ BS * (12 * (w + 1)) := Nat.mul_le_mul_left BS (by omega)
              _ = (12 * BS) * (w + 1) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
              _ ≤ B * (w + 1) := hB_ge _ (by dsimp only [B]; omega)
          repeat' apply max_le
          all_goals
            first
            | exact hB1_le
            | exact hB2_le
            | exact hBS_le
            | ((try simp only [propSize_imp, propSize_and, propSize_propIff, propSize_atom]);
                omega)
      have hG_vars : propVars (propIff (.atom s.v) (.atom s'.v)) ⊆ pfx1.allVars := by
        intro v hv
        simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hv
        rcases hv with (rfl | rfl) | (rfl | rfl)
        · exact Finset.mem_union_right _ hsvE
        · exact Finset.mem_union_right _ hs'vE
        · exact Finset.mem_union_right _ hs'vE
        · exact Finset.mem_union_right _ hsvE
      have hPC_vars : propVars (.imp (.and P C) (propIff (.atom s.v) (.atom s'.v))) ⊆
          pfx1.allVars := by
        intro v hv
        simp only [propVars_imp, propVars_and, Finset.mem_union] at hv
        rcases hv with (hPv | hC) | hG
        · obtain ⟨l, hl, rfl⟩ :=
            List.mem_map.1 (List.mem_toFinset.1 (propVars_propConj_litToProp s.α hPv))
          exact Finset.mem_union_left _ (hα_ok l hl).1
        · exact hCv hC
        · exact hG_vars hG
      obtain ⟨Lm1, hg1, hPC_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
        (pfx1 := pfx1) (L₁ := Lm) hΓm_sub hΓm_vars hPC_vars hPC_clean
      -- Reduce `s.α` using `indExtGrows_reduce_conj_cond`.
      obtain ⟨Lm2, hg2, hfin_m⟩ := hRed s.α C (propIff (.atom s.v) (.atom s'.v)) hPC_mem
        (fun l hl => (hα_ok l hl).1) hnd hCv hG_vars
        (fun l hl => by
          obtain ⟨hlU, hne_x, hnot_db⟩ := hα_ok l hl
          refine ⟨fun hC => ?_, fun hG => ?_⟩
          · simp only [C, propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
            Finset.mem_union,
              Finset.mem_singleton] at hC
            rcases hC with (heq | heq) | (heq | heq)
            · exact hne_x heq
            · subst heq
              exact hnot_db (by rw [pfx1.depSet_univ hlU]; exact Finset.mem_singleton_self _)
            · subst heq
              exact hnot_db (by rw [pfx1.depSet_univ hlU]; exact Finset.mem_singleton_self _)
            · exact hne_x heq
          · simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
            Finset.mem_union,
              Finset.mem_singleton] at hG
            rcases hG with (heq | heq) | (heq | heq)
            · exact Finset.disjoint_left.1 pfx1.disjoint hlU (heq ▸ hsvE)
            · exact Finset.disjoint_left.1 pfx1.disjoint hlU (heq ▸ hs'vE)
            · exact Finset.disjoint_left.1 pfx1.disjoint hlU (heq ▸ hs'vE)
            · exact Finset.disjoint_left.1 pfx1.disjoint hlU (heq ▸ hsvE))
        (fun l hl z hz hzE => by
          simp only [Finset.mem_union] at hz
          rcases hz with hC | hG
          · simp only [C, propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
            Finset.mem_union,
              Finset.mem_singleton] at hC
            rcases hC with (rfl | rfl) | (rfl | rfl)
            · exact absurd hzE (Finset.disjoint_left.1 pfx1.disjoint hxU)
            · rw [← pfx1.depSet_exist hzE]; exact (hα_ok l hl).2.2
            · rw [← pfx1.depSet_exist hzE]; exact (hα_ok l hl).2.2
            · exact absurd hzE (Finset.disjoint_left.1 pfx1.disjoint hxU)
          · simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
            Finset.mem_union,
              Finset.mem_singleton] at hG
            rcases hG with (rfl | rfl) | (rfl | rfl)
            · exact (hα_nd l hl).1
            · exact (hα_nd l hl).2
            · exact (hα_nd l hl).2
            · exact (hα_nd l hl).1)
      refine ⟨Lm2, ((hgm.trans hg1).trans hg2).mono ?_ ?_, fun i hi => ?_⟩
      · have h1a : kRed * (s.α.length + 1) ≤ kRed * (w + 1) := Nat.mul_le_mul_left _ (by omega)
        have hstep : (4 * cS + n1 + n2 + 6) * (w + 1) + kRed * (w + 1) ≤ c * (w + 1) := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right (w + 1) (by dsimp only [c]; omega)
        have hmul : c * (w + 1) * (m + 1) = c * (w + 1) * m + c * (w + 1) := Nat.mul_succ _ _
        omega
      · have hszG : propSize (propIff (.atom s.v) (.atom s'.v)) = 7 := by
          simp [propIff_eq_and_imp]
        have hBRed_le : BRed * (s.α.length + propSize C +
            propSize (propIff (.atom s.v) (.atom s'.v)) + 1) ≤ B * (w + 1) := by
          calc _ ≤ BRed * (16 * (w + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = (16 * BRed) * (w + 1) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
            _ ≤ B * (w + 1) := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
        exact max_le (max_le le_rfl le_rfl) hBRed_le
      · by_cases him : i = m
        · subst him; exact hfin_m
        · exact (hg1.trans hg2).subset (hm_prev i (by omega))
  obtain ⟨L₂, hg_all, hfin⟩ := hprefix ts.length le_rfl
  refine ⟨L₂, (hg₀.trans hg_all).mono ?_ ?_, hfin⟩
  · have h1 : nRefl ≤ c * (w + 1) := by
      have : nRefl ≤ c := by dsimp only [c]; omega
      exact this.trans (Nat.le_mul_of_pos_right c (Nat.succ_pos w))
    rw [Nat.mul_succ (c * (w + 1)) ts.length]; omega
  · have h1 : 7 * BRefl ≤ B * (w + 1) := by
      have : 7 * BRefl ≤ B := by dsimp only [B]; omega
      exact this.trans (Nat.le_mul_of_pos_right B (Nat.succ_pos w))
    exact max_le h1 le_rfl

end Papers.arxiv_2505_20069
