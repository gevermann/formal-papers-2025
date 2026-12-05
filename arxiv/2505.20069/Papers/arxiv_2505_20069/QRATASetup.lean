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

public import Papers.arxiv_2505_20069.QRAT
import Mathlib.Tactic.Linarith

/-!
# Setup Helpers for DQBF `QRATA` P-Simulation (`mainlncs.tex:1190–1229`)

This module provides clause-renaming definitions, Frege combinators (`frege_clause_split_qrat`,
`frege_conj_proj`), and the extension-variable allocation helper `qrata_setup` used in
`Papers/arxiv_2505_20069/QRATA.lean` to prove Lemma 5 (`lem:QRATA`).

## Main definitions

- `Papers.arxiv_2505_20069.renameVarLit`, `Papers.arxiv_2505_20069.renameVarClause`.

## Main results

- `Papers.arxiv_2505_20069.frege_clause_split_qrat`, `Papers.arxiv_2505_20069.frege_conj_proj`.
- `Papers.arxiv_2505_20069.qrata_setup`: allocates `o_D`, `m`, and padded `x'` with exact
  dependency set `D_{x'} = D_{var(l)}`.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-- Replace occurrences of variable `x` by `x'` in a literal (preserving polarity). -/
@[expose] def renameVarLit [DecidableEq V] (x x' : V) (l : Literal V) : Literal V :=
  if l.1 = x then (x', l.2) else l

theorem renameVarLit_eq_ite [DecidableEq V] (x x' : V) (l : Literal V) :
    renameVarLit x x' l = if l.1 = x then (x', l.2) else l := rfl

/-- Replace occurrences of variable `x` by `x'` in a clause. -/
@[expose] def renameVarClause [DecidableEq V] (x x' : V) (C : Clause V) : Clause V :=
  C.map (renameVarLit x x')

theorem renameVarClause_eq_map [DecidableEq V] (x x' : V) (C : Clause V) :
    renameVarClause x x' C = C.map (renameVarLit x x') := rfl

theorem propDisj_map_litToProp (C : Clause V) :
    propDisj (C.map litToProp) = clauseToProp C := by
  induction C with
  | nil => simp [propDisj_nil, clauseToProp_nil]
  | cons l rest ih => simp only [List.map_cons, propDisj_cons, clauseToProp_cons, ih]

private theorem sch_qrata_pos_l :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.imp (.atom 1) (.atom 0))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_qrata_pos_m :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.imp (.atom 2) (.atom 0))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_qrata_neg_pair :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.imp (Proposition.neg (.atom 1))
        (.imp (Proposition.neg (.atom 2)) (Proposition.neg (.atom 0))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_qrata_and_pos :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3))
          (.and (.atom 1) (.and (Proposition.neg (.atom 2)) Proposition.verum))))
      (.imp (Proposition.neg (.atom 1)) (Proposition.neg (.atom 0)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_qrata_and_m :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3))
          (.and (.atom 1) (.and (Proposition.neg (.atom 2)) Proposition.verum))))
      (.imp (.atom 2) (Proposition.neg (.atom 0)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_qrata_and_neg_pair :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3))
          (.and (.atom 1) (.and (Proposition.neg (.atom 2)) Proposition.verum))))
      (.imp (.atom 1) (.imp (Proposition.neg (.atom 2)) (.atom 0)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_iff_lit_pos :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 2)) (.atom 1))
      (.imp (.atom 1) (.atom 0))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_iff_lit_neg :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 2)) (.atom 1))
      (.imp (Proposition.neg (.atom 1)) (Proposition.neg (.atom 0)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_conj_proj_head :
    IsTautology (Proposition.imp (.and (.atom (0 : Fin 2)) (.atom 1)) (.atom 0)) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_conj_proj_tail :
    IsTautology (Proposition.imp (.and (.atom (0 : Fin 2)) (.atom 1)) (.atom 1)) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_imp_trans_setup :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.imp (.atom 1) (.atom 2)) (.imp (.atom 0) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_imp_imp_trans_setup :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 4)) (.imp (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 2) (.atom 3)) (.imp (.atom 0) (.imp (.atom 1) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_split_nil_qrat :
    IsTautology (Proposition.imp (.atom (0 : Fin 1)) (.or .falsum (.atom 0))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> rfl

private theorem sch_split_cons_qrat :
    IsTautology (Proposition.imp (.imp (.atom (1 : Fin 4)) (.or (.atom 2) (.atom 3)))
      (.imp (.or (.atom 0) (.atom 1)) (.or (.or (.atom 0) (.atom 2)) (.atom 3)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

theorem frege_clause_split_qrat :
    ∃ k B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (C₁ C₂ : Clause W),
      FregeBounded Γ (.imp (clauseToProp (C₁ ++ C₂)) (.or (clauseToProp C₁) (clauseToProp C₂)))
        (k * (C₁.length + 1)) (B * (C₁.length + C₂.length + 1)) := by
  obtain ⟨n0, B0, h0⟩ := frege_taut1 _ sch_split_nil_qrat
  obtain ⟨nS, BS, hS⟩ := frege_taut4 _ sch_split_cons_qrat
  let k := max n0 (nS + 2) + 2
  let B := 16 * (B0 + BS + 8)
  refine ⟨k, B, fun {W} Γ C₁ C₂ => ?_⟩
  induction C₁ with
  | nil =>
    have h := h0 Γ (clauseToProp C₂)
    change FregeBounded Γ (.imp (clauseToProp C₂) (.or .falsum (clauseToProp C₂))) _ _ at h
    simp only [List.nil_append, clauseToProp_nil, List.length_nil, zero_add]
    have hsz := propSize_clauseToProp_le C₂
    refine h.mono (fun _ h => h) (by dsimp only [k]; omega) ?_
    calc propSize (clauseToProp C₂) * B0 ≤ (4 * (C₂.length + 1)) * B0 :=
          Nat.mul_le_mul_right B0 (by omega)
      _ = (4 * B0) * (C₂.length + 1) := by rw [Nat.mul_right_comm]
      _ ≤ B * (C₂.length + 1) := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
  | cons l rest ih =>
    simp only [List.cons_append, clauseToProp_cons, List.length_cons]
    have hstep := hS Γ (litToProp l) (clauseToProp (rest ++ C₂))
      (clauseToProp rest) (clauseToProp C₂)
    change FregeBounded Γ
      (.imp (.imp (clauseToProp (rest ++ C₂)) (.or (clauseToProp rest) (clauseToProp C₂)))
        (.imp (.or (litToProp l) (clauseToProp (rest ++ C₂)))
          (.or (.or (litToProp l) (clauseToProp rest)) (clauseToProp C₂)))) _ _ at hstep
    have hmp := hstep.mp ih
    have hszl := propSize_litToProp_le l
    have hsz1 := propSize_clauseToProp_le (rest ++ C₂)
    rw [List.length_append] at hsz1
    have hsz2 := propSize_clauseToProp_le rest
    have hsz3 := propSize_clauseToProp_le C₂
    set M := rest.length + 1 + C₂.length + 1
    have hBS : max (max (propSize (litToProp l)) (propSize (clauseToProp (rest ++ C₂))))
        (max (propSize (clauseToProp rest)) (propSize (clauseToProp C₂))) * BS ≤ B * M := by
      have hm : max (max (propSize (litToProp l)) (propSize (clauseToProp (rest ++ C₂))))
          (max (propSize (clauseToProp rest)) (propSize (clauseToProp C₂))) ≤ 4 * M := by
        repeat' apply max_le
        all_goals omega
      calc _ ≤ (4 * M) * BS := Nat.mul_le_mul_right BS hm
        _ = (4 * BS) * M := by rw [Nat.mul_right_comm]
        _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    have hB_mon : B * (rest.length + C₂.length + 1) ≤ B * M :=
      Nat.mul_le_mul_left B (by omega)
    have h16M : 16 * M ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    refine hmp.mono (fun _ h => h)
      (by simp only [Nat.mul_add, Nat.mul_one]; dsimp only [k]; omega) ?_
    refine max_le (max_le hBS hB_mon) ?_
    simp only [propSize_imp, propSize_or]
    omega

private theorem propSize_mem_propConj_le {W : Type*} {A : Proposition W}
    {As : List (Proposition W)} (hA : A ∈ As) : propSize A ≤ propSize (propConj As) := by
  induction As with
  | nil => simp at hA
  | cons X rest ih =>
    simp only [propConj_cons, propSize_and]
    rcases List.mem_cons.1 hA with rfl | hA'
    · omega
    · have := ih hA'; omega

theorem frege_conj_proj :
    ∃ k B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (As : List (Proposition W))
      (A : Proposition W), A ∈ As →
      FregeBounded Γ (.imp (propConj As) A)
        (k * (As.length + 1)) (B * propSize (propConj As)) := by
  obtain ⟨nh, Bh, hh⟩ := frege_taut2 _ sch_conj_proj_head
  obtain ⟨nt, Bt, ht⟩ := frege_taut2 _ sch_conj_proj_tail
  obtain ⟨nT, BT, hT⟩ := frege_taut3 _ sch_imp_trans_setup
  let k := nh + nt + nT + 4
  let B := 6 * (Bh + Bt + BT + 6)
  refine ⟨k, B, fun {W} Γ As A hA => ?_⟩
  induction As with
  | nil => simp at hA
  | cons X rest ih =>
    simp only [propConj_cons, List.length_cons]
    set S := propSize (.and X (propConj rest))
    have hS_eq : S = propSize X + propSize (propConj rest) + 1 := propSize_and X (propConj rest)
    have hX_le : propSize X ≤ S := by omega
    have hr_le : propSize (propConj rest) ≤ S := by omega
    have h6S : 6 * S ≤ B * S := Nat.mul_le_mul_right S (by dsimp only [B]; omega)
    rcases List.mem_cons.1 hA with rfl | hA'
    · have h := hh Γ A (propConj rest)
      change FregeBounded Γ (.imp (.and A (propConj rest)) A) _ _ at h
      have hnh : nh ≤ k * (rest.length + 1 + 1) :=
        (by dsimp only [k]; omega : nh ≤ k).trans (Nat.le_mul_of_pos_right k (Nat.succ_pos _))
      refine h.mono (fun _ h => h) hnh ?_
      calc max (propSize A) (propSize (propConj rest)) * Bh ≤ S * Bh :=
            Nat.mul_le_mul_right Bh (max_le hX_le hr_le)
        _ = Bh * S := Nat.mul_comm _ _
        _ ≤ B * S := Nat.mul_le_mul_right S (by dsimp only [B]; omega)
    · have hih := ih hA'
      have hA_le : propSize A ≤ S := (propSize_mem_propConj_le hA').trans hr_le
      have h1 := ht Γ X (propConj rest)
      change FregeBounded Γ (.imp (.and X (propConj rest)) (propConj rest)) _ _ at h1
      have htr := hT Γ (.and X (propConj rest)) (propConj rest) A
      change FregeBounded Γ
        (.imp (.imp (.and X (propConj rest)) (propConj rest))
          (.imp (.imp (propConj rest) A) (.imp (.and X (propConj rest)) A))) _ _ at htr
      have hmp := (htr.mp h1).mp hih
      have hBT : max S (max (propSize (propConj rest)) (propSize A)) * BT ≤ B * S := by
        calc _ ≤ S * BT := Nat.mul_le_mul_right BT (max_le le_rfl (max_le hr_le hA_le))
          _ = BT * S := Nat.mul_comm _ _
          _ ≤ B * S := Nat.mul_le_mul_right S (by dsimp only [B]; omega)
      have hBt : max (propSize X) (propSize (propConj rest)) * Bt ≤ B * S := by
        calc _ ≤ S * Bt := Nat.mul_le_mul_right Bt (max_le hX_le hr_le)
          _ = Bt * S := Nat.mul_comm _ _
          _ ≤ B * S := Nat.mul_le_mul_right S (by dsimp only [B]; omega)
      have hB_mon : B * propSize (propConj rest) ≤ B * S := Nat.mul_le_mul_left B hr_le
      have hSA : propSize (.and X (propConj rest)) = S := rfl
      have hS3 : 3 ≤ S := by
        have := one_le_propSize X; have := one_le_propSize (propConj rest); omega
      refine hmp.mono (fun _ h => h)
        (by simp only [Nat.mul_add, Nat.mul_one]; dsimp only [k]; omega) ?_
      repeat' apply max_le
      all_goals
        first
        | exact hBT
        | exact hBt
        | exact hB_mon
        | (simp only [propSize_imp, hSA]; omega)

/-- Allocate the extension variables `o_D` (`D ∈ φ.filter (l.negate ∈ ·)`), `m ↔ ⋀ o_D`, and
padded `x'` (with exact dependency set `D_{x'} = D_{l.1}`) together with the three core
implications relating `l`, `m`, and `(x', l.2)` in `O(S)` steps and `O(S)` max formula size. -/
theorem qrata_setup :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} {l : Literal ℕ},
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      l.1 ∈ pfx1.existVars →
      let Ds : List (Clause ℕ) := φ.filter (fun D => decide (l.negate ∈ D))
      let S := cnfSize φ + (pfx1.deps l.1).card + 1
      ∃ (pfxD : DQBFPrefix ℕ) (LD' : List (Proposition ℕ)) (oVar : Clause ℕ → ℕ) (m x' : ℕ),
        x' ∉ pfx1.allVars ∧ x' ∈ pfxD.existVars ∧ pfxD.deps x' = pfx1.deps l.1 ∧
        m ∈ pfxD.existVars ∧
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfxD LD' (k * S) (B * S) ∧
        (∀ D ∈ Ds, oVar D ∈ pfxD.existVars ∧
          indExtOrFormula [] (oVar D) (outerClauseDQBFExist pfx1 l D) ∈ LD') ∧
        indExtAndFormula [] m (Ds.map (fun D => (oVar D, true))) ∈ LD' ∧
        Proposition.imp (litToProp l) (litToProp (x', l.2)) ∈ LD' ∧
        Proposition.imp (.atom m) (litToProp (x', l.2)) ∈ LD' ∧
        Proposition.imp (litToProp l.negate)
          (.imp (Proposition.neg (.atom m)) (litToProp (x', !l.2))) ∈ LD' := by
  obtain ⟨kPad, BPad, hPad⟩ := IndExtGrows.addPadDepSet
  obtain ⟨n1, B1, h1⟩ := frege_taut3 _ sch_qrata_pos_l
  obtain ⟨n2, B2, h2⟩ := frege_taut3 _ sch_qrata_pos_m
  obtain ⟨n3, B3, h3⟩ := frege_taut3 _ sch_qrata_neg_pair
  obtain ⟨n4, B4, h4⟩ := frege_taut3 _ sch_qrata_and_pos
  obtain ⟨n5, B5, h5⟩ := frege_taut3 _ sch_qrata_and_m
  obtain ⟨n6, B6, h6⟩ := frege_taut3 _ sch_qrata_and_neg_pair
  obtain ⟨niP, BiP, hiP⟩ := frege_taut2 _ sch_iff_lit_pos
  obtain ⟨niN, BiN, hiN⟩ := frege_taut2 _ sch_iff_lit_neg
  obtain ⟨nT, BT, hT⟩ := frege_taut3 _ sch_imp_trans_setup
  obtain ⟨nTT, BTT, hTT⟩ := frege_taut4 _ sch_imp_imp_trans_setup
  let k := 20 * (kPad + n1 + n2 + n3 + n4 + n5 + n6 + niP + niN + nT + nTT + 20)
  let B := 60 * (BPad + B1 + B2 + B3 + B4 + B5 + B6 + BiP + BiN + BT + BTT + 20)
  refine ⟨k, B, fun {pfx0 pfx1 φ₀ L₁ φ l} hφ₀ hL₁ hext0 hlE => ?_⟩
  set x := l.1
  let Ds : List (Clause ℕ) := φ.filter (fun D => decide (l.negate ∈ D))
  set S := cnfSize φ + (pfx1.deps x).card + 1
  have hS1 : 1 ≤ S := by omega
  have hφ_len : φ.length ≤ cnfSize φ := length_le_cnfSize φ
  have hD_len : ∀ D ∈ φ, D.length ≤ cnfSize φ := fun D hD => clause_length_le_cnfSize hD
  have hDs_sub : ∀ D ∈ Ds, D ∈ φ ∧ l.negate ∈ D := fun D hD => by
    have := List.mem_filter.1 hD; exact ⟨this.1, of_decide_eq_true this.2⟩
  have hDs_len : Ds.length ≤ φ.length := List.length_filter_le _ _
  have halloc : ∀ (xs : List (Clause ℕ)), (∀ D ∈ xs, D ∈ φ) →
      ∃ (pfxA : DQBFPrefix ℕ) (LA : List (Proposition ℕ)) (oVar : Clause ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfxA LA xs.length (10 * (S + 2)) ∧
        (∀ D ∈ xs, oVar D ∈ pfxA.existVars ∧ pfxA.deps (oVar D) ⊆ pfx1.deps x ∧
          indExtOrFormula [] (oVar D) (outerClauseDQBFExist pfx1 l D) ∈ LA) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨pfx1, L₁, fun _ => 0, IndExtGrows.refl.mono (by simp) (by omega),
        fun _ h => absurd h List.not_mem_nil⟩
    | cons D rest ih =>
      intro hxs
      obtain ⟨pfxA, LA, oVar, hgA, hrec⟩ := ih fun E hE => hxs E (List.mem_cons_of_mem _ hE)
      have hDφ : D ∈ φ := hxs D List.mem_cons_self
      have hextA : pfx0.Extends pfxA := hext0.trans hgA.1
      have hLAv : VarsInPrefix pfxA LA := hgA.varsInPrefix hL₁
      have hallA : pfx1.allVars ⊆ pfxA.allVars := Finset.union_subset_union hgA.1.1 hgA.1.2.1
      let OD := outerClauseDQBFExist pfx1 l D
      have hOD_Y : ∀ y ∈ OD, y.1 ∈ pfxA.allVars := fun y hy =>
        hallA (outerClauseDQBFExist_dep_subset pfx1 l D hy).2.1
      obtain ⟨pfxB, v, hgB, _, hvE, _, hvD⟩ := IndExtGrows.addIndExtOrFresh (pfx0 := pfx0)
        (φ := φ₀) (pfx1 := pfxA) (L₁ := LA) (α := []) (Y := OD)
        hφ₀ hLAv hextA (by simp) hOD_Y
      have hvD_sub : pfxB.deps v ⊆ pfx1.deps x := by
        rw [hvD]
        intro u hu
        simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
          DQBFPrefix.mem_litListDeps] at hu
        obtain ⟨r, hrOD, hur⟩ := hu
        have h1' := outerClauseDQBFExist_dep_subset pfx1 l D hrOD
        have hdeq : pfxA.depSet r.1 = pfx1.depSet r.1 := by
          rcases Finset.mem_union.1 h1'.2.1 with hU | hE
          · rw [pfx1.depSet_univ hU, pfxA.depSet_univ (hgA.1.1 hU)]
          · rw [pfx1.depSet_exist hE, pfxA.depSet_exist (hgA.1.2.1 hE), hgA.1.2.2 r.1 hE]
        rw [hdeq] at hur
        exact h1'.1 hur
      have hOD_len : OD.length ≤ cnfSize φ := (List.length_filter_le _ _).trans (hD_len D hDφ)
      refine ⟨pfxB, indExtOrFormula [] v OD :: LA, Function.update oVar D v,
        (hgA.trans hgB).mono (by simp) (max_le le_rfl (by simp; omega)), fun E hE => ?_⟩
      by_cases hED : E = D
      · subst hED
        simp only [Function.update_self]
        exact ⟨hvE, hvD_sub, List.mem_cons_self⟩
      · have hEr : E ∈ rest := (List.mem_cons.1 hE).resolve_left hED
        obtain ⟨hE1, hE2, hE3⟩ := hrec E hEr
        simp only [Function.update_of_ne hED]
        refine ⟨hgB.1.2.1 hE1, ?_, List.mem_cons_of_mem _ hE3⟩
        rw [hgB.1.2.2 _ hE1]
        exact hE2
  obtain ⟨pfxA, LA, oVar, hgA, hoVar⟩ := halloc Ds fun D hD => (hDs_sub D hD).1
  have hextA : pfx0.Extends pfxA := hext0.trans hgA.1
  have hLAv : VarsInPrefix pfxA LA := hgA.varsInPrefix hL₁
  let mY : List (Literal ℕ) := Ds.map (fun D => (oVar D, true))
  have hmY_vars : ∀ y ∈ mY, y.1 ∈ pfxA.allVars := fun y hy => by
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hy
    exact Finset.mem_union_right _ (hoVar D hD).1
  obtain ⟨pfxB, m, hgB, _, hmE, _, hmD⟩ := IndExtGrows.addIndExtAndFresh (pfx0 := pfx0)
    (φ := φ₀) (pfx1 := pfxA) (L₁ := LA) (α := []) (Y := mY) hφ₀ hLAv hextA (by simp) hmY_vars
  have hmD_sub : pfxB.deps m ⊆ pfx1.deps x := by
    rw [hmD]
    intro u hu
    simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
      DQBFPrefix.mem_litListDeps] at hu
    obtain ⟨r, hr, hur⟩ := hu
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hr
    rw [pfxA.depSet_exist (hoVar D hD).1] at hur
    exact (hoVar D hD).2.1 hur
  set LB := indExtAndFormula [] m mY :: LA
  have hgAB := hgA.trans hgB
  have hextB : pfx0.Extends pfxB := hext0.trans hgAB.1
  have hLBv : VarsInPrefix pfxB LB := hgAB.varsInPrefix hL₁
  have hxE_B : x ∈ pfxB.existVars := hgAB.1.2.1 hlE
  have hxD_B : pfxB.deps x = pfx1.deps x := hgAB.1.2.2 x hlE
  have hmAll_B : m ∈ pfxB.allVars := Finset.mem_union_right _ hmE
  have hraw : ∃ pfxC LC x_raw,
      x_raw ∈ pfxC.existVars ∧ pfxC.deps x_raw ⊆ pfx1.deps x ∧
      IndExtGrows pfx0 φ₀ pfxB LB pfxC LC (12 * (n1 + n2 + n3 + n4 + n5 + n6 + 10))
        (40 * (B1 + B2 + B3 + B4 + B5 + B6 + 10)) ∧
      Proposition.imp (litToProp l) (litToProp (x_raw, l.2)) ∈ LC ∧
      Proposition.imp (.atom m) (litToProp (x_raw, l.2)) ∈ LC ∧
      Proposition.imp (litToProp l.negate)
        (.imp (Proposition.neg (.atom m)) (litToProp (x_raw, !l.2))) ∈ LC := by
    rcases l with ⟨xv, pol⟩
    dsimp only [x] at hxE_B hxD_B hmD_sub ⊢
    cases pol
    · obtain ⟨pfxC, xr, hgC, _, hxrE, _, hxrD⟩ := IndExtGrows.addIndExtAndFresh (pfx0 := pfx0)
        (φ := φ₀) (pfx1 := pfxB) (L₁ := LB) (α := []) (Y := [(xv, true), (m, false)])
        hφ₀ hLBv hextB (by simp) (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_union_right _ hxE_B
          · exact hmAll_B)
      have hxrD_sub : pfxC.deps xr ⊆ pfx1.deps xv := by
        rw [hxrD]; intro u hu
        simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
          DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false] at hu
        obtain ⟨r, rfl | rfl, hur⟩ := hu
        · rw [pfxB.depSet_exist hxE_B, hxD_B] at hur; exact hur
        · rw [pfxB.depSet_exist hmE] at hur; exact hmD_sub hur
      set defR := indExtAndFormula [] xr [(xv, true), (m, false)]
      set LC0 := defR :: LB
      have hdef_eq : defR = Proposition.imp Proposition.verum
          (propIff (.atom xr)
            (.and (.atom xv) (.and (Proposition.neg (.atom m)) Proposition.verum))) := by
        simp only [defR, indExtAndFormula_eq_imp, List.map_nil, propConj_nil, List.map_cons,
          propConj_cons, litToProp_true, litToProp_false]
      have hdef_sz : propSize defR ≤ 40 :=
        (propSize_indExtAndFormula_le [] xr [(xv, true), (m, false)]).trans (by simp)
      have hdef_v : propVars defR ⊆ pfxC.allVars :=
        (hgAB.trans hgC).varsInPrefix hL₁ defR List.mem_cons_self
      have hxrAll : xr ∈ pfxC.allVars := Finset.mem_union_right _ hxrE
      have hxvAll : xv ∈ pfxC.allVars := Finset.mem_union_right _ (hgC.1.2.1 hxE_B)
      have hmAll : m ∈ pfxC.allVars := Finset.mem_union_right _ (hgC.1.2.1 hmE)
      have hhypR : FregeBounded [defR] defR 1 40 :=
        (FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl hdef_sz
      have hF1 : FregeBounded [defR]
          (.imp (Proposition.neg (.atom xv)) (Proposition.neg (.atom xr)))
          (n4 + 2) (40 * (B4 + 4)) := by
        have hs := h4 [defR] (.atom xr) (.atom xv) (.atom m)
        change FregeBounded [defR] (.imp
          (.imp Proposition.verum (propIff (.atom xr)
            (.and (.atom xv) (.and (Proposition.neg (.atom m)) Proposition.verum))))
          (.imp (Proposition.neg (.atom xv)) (Proposition.neg (.atom xr)))) _ _ at hs
        rw [← hdef_eq] at hs
        exact (hs.mp hhypR).mono (fun _ h => h) (by omega)
          (by simp only [propSize_imp, propSize_atom, propSize_bot, max_self, one_mul]; omega)
      have hF2 : FregeBounded [defR] (.imp (.atom m) (Proposition.neg (.atom xr)))
          (n5 + 2) (40 * (B5 + 4)) := by
        have hs := h5 [defR] (.atom xr) (.atom xv) (.atom m)
        change FregeBounded [defR] (.imp
          (.imp Proposition.verum (propIff (.atom xr)
            (.and (.atom xv) (.and (Proposition.neg (.atom m)) Proposition.verum))))
          (.imp (.atom m) (Proposition.neg (.atom xr)))) _ _ at hs
        rw [← hdef_eq] at hs
        exact (hs.mp hhypR).mono (fun _ h => h) (by omega)
          (by simp only [propSize_imp, propSize_atom, propSize_bot, max_self, one_mul]; omega)
      have hF3 : FregeBounded [defR] (.imp (.atom xv) (.imp (Proposition.neg (.atom m)) (.atom xr)))
          (n6 + 2) (40 * (B6 + 4)) := by
        have hs := h6 [defR] (.atom xr) (.atom xv) (.atom m)
        change FregeBounded [defR] (.imp
          (.imp Proposition.verum (propIff (.atom xr)
            (.and (.atom xv) (.and (Proposition.neg (.atom m)) Proposition.verum))))
          (.imp (.atom xv) (.imp (Proposition.neg (.atom m)) (.atom xr)))) _ _ at hs
        rw [← hdef_eq] at hs
        exact (hs.mp hhypR).mono (fun _ h => h) (by omega)
          (by simp only [propSize_imp, propSize_atom, propSize_bot, max_self, one_mul]; omega)
      obtain ⟨LC1, hg1, hm1⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxC) (L₁ := LC0)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdef_v)
        (by intro v hv
            simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
              Finset.mem_singleton, Finset.notMem_empty, or_false] at hv
            rcases hv with rfl | rfl <;> assumption) hF1
      obtain ⟨LC2, hg2, hm2⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxC) (L₁ := LC1)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hg1.subset List.mem_cons_self)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdef_v)
        (by intro v hv
            simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
              Finset.mem_singleton, Finset.notMem_empty, or_false] at hv
            rcases hv with rfl | rfl <;> assumption) hF2
      obtain ⟨LC3, hg3, hm3⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxC) (L₁ := LC2)
        (fun δ hδ => by
          rw [List.mem_singleton.1 hδ]; exact hg2.subset (hg1.subset List.mem_cons_self))
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdef_v)
        (by intro v hv
            simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
              Finset.mem_singleton, Finset.notMem_empty, or_false] at hv
            rcases hv with rfl | rfl | rfl <;> assumption) hF3
      refine ⟨pfxC, LC3, xr, hxrE, hxrD_sub, (((hgC.trans hg1).trans hg2).trans hg3).mono
        (by omega) (by simp only [List.length_nil, List.length_cons]; omega), ?_, ?_, ?_⟩
      · simpa [litToProp_false] using hg3.subset (hg2.subset hm1)
      · simpa [litToProp_false] using hg3.subset hm2
      · simpa [Std.Sat.Literal.negate, litToProp_true] using hm3
    · obtain ⟨pfxC, xr, hgC, _, hxrE, _, hxrD⟩ := IndExtGrows.addIndExtOrFresh (pfx0 := pfx0)
        (φ := φ₀) (pfx1 := pfxB) (L₁ := LB) (α := []) (Y := [(xv, true), (m, true)])
        hφ₀ hLBv hextB (by simp) (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_union_right _ hxE_B
          · exact hmAll_B)
      have hxrD_sub : pfxC.deps xr ⊆ pfx1.deps xv := by
        rw [hxrD]; intro u hu
        simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
          DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false] at hu
        obtain ⟨r, rfl | rfl, hur⟩ := hu
        · rw [pfxB.depSet_exist hxE_B, hxD_B] at hur; exact hur
        · rw [pfxB.depSet_exist hmE] at hur; exact hmD_sub hur
      set defR := indExtOrFormula [] xr [(xv, true), (m, true)]
      set LC0 := defR :: LB
      have hdef_eq : defR = Proposition.imp Proposition.verum
          (propIff (.atom xr) (.or (.atom xv) (.or (.atom m) .falsum))) := by
        simp only [defR, indExtOrFormula_eq_imp, List.map_nil, propConj_nil, List.map_cons,
          propDisj_cons, propDisj_nil, litToProp_true]
      have hdef_sz : propSize defR ≤ 40 :=
        (propSize_indExtOrFormula_le [] xr [(xv, true), (m, true)]).trans (by simp)
      have hdef_v : propVars defR ⊆ pfxC.allVars :=
        (hgAB.trans hgC).varsInPrefix hL₁ defR List.mem_cons_self
      have hxrAll : xr ∈ pfxC.allVars := Finset.mem_union_right _ hxrE
      have hxvAll : xv ∈ pfxC.allVars := Finset.mem_union_right _ (hgC.1.2.1 hxE_B)
      have hmAll : m ∈ pfxC.allVars := Finset.mem_union_right _ (hgC.1.2.1 hmE)
      have hhypR : FregeBounded [defR] defR 1 40 :=
        (FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl hdef_sz
      have hF1 : FregeBounded [defR] (.imp (.atom xv) (.atom xr)) (n1 + 2) (40 * (B1 + 4)) := by
        have hs := h1 [defR] (.atom xr) (.atom xv) (.atom m)
        change FregeBounded [defR] (.imp
          (.imp Proposition.verum (propIff (.atom xr) (.or (.atom xv) (.or (.atom m) .falsum))))
          (.imp (.atom xv) (.atom xr))) _ _ at hs
        rw [← hdef_eq] at hs
        exact (hs.mp hhypR).mono (fun _ h => h) (by omega)
          (by simp only [propSize_imp, propSize_atom, max_self, one_mul]; omega)
      have hF2 : FregeBounded [defR] (.imp (.atom m) (.atom xr)) (n2 + 2) (40 * (B2 + 4)) := by
        have hs := h2 [defR] (.atom xr) (.atom xv) (.atom m)
        change FregeBounded [defR] (.imp
          (.imp Proposition.verum (propIff (.atom xr) (.or (.atom xv) (.or (.atom m) .falsum))))
          (.imp (.atom m) (.atom xr))) _ _ at hs
        rw [← hdef_eq] at hs
        exact (hs.mp hhypR).mono (fun _ h => h) (by omega)
          (by simp only [propSize_imp, propSize_atom, max_self, one_mul]; omega)
      have hF3 : FregeBounded [defR]
          (.imp (Proposition.neg (.atom xv))
            (.imp (Proposition.neg (.atom m)) (Proposition.neg (.atom xr))))
          (n3 + 2) (40 * (B3 + 4)) := by
        have hs := h3 [defR] (.atom xr) (.atom xv) (.atom m)
        change FregeBounded [defR] (.imp
          (.imp Proposition.verum (propIff (.atom xr) (.or (.atom xv) (.or (.atom m) .falsum))))
          (.imp (Proposition.neg (.atom xv))
            (.imp (Proposition.neg (.atom m)) (Proposition.neg (.atom xr))))) _ _ at hs
        rw [← hdef_eq] at hs
        exact (hs.mp hhypR).mono (fun _ h => h) (by omega)
          (by simp only [propSize_imp, propSize_atom, propSize_bot, max_self, one_mul]; omega)
      obtain ⟨LC1, hg1, hm1⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxC) (L₁ := LC0)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdef_v)
        (by intro v hv
            simp only [propVars_imp, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> assumption) hF1
      obtain ⟨LC2, hg2, hm2⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxC) (L₁ := LC1)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hg1.subset List.mem_cons_self)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdef_v)
        (by intro v hv
            simp only [propVars_imp, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> assumption) hF2
      obtain ⟨LC3, hg3, hm3⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxC) (L₁ := LC2)
        (fun δ hδ => by
          rw [List.mem_singleton.1 hδ]; exact hg2.subset (hg1.subset List.mem_cons_self))
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdef_v)
        (by intro v hv
            simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
              Finset.mem_singleton, Finset.notMem_empty, or_false] at hv
            rcases hv with rfl | rfl | rfl <;> assumption) hF3
      refine ⟨pfxC, LC3, xr, hxrE, hxrD_sub, (((hgC.trans hg1).trans hg2).trans hg3).mono
        (by omega) (by simp only [List.length_nil, List.length_cons]; omega), ?_, ?_, ?_⟩
      · simpa [litToProp_true] using hg3.subset (hg2.subset hm1)
      · simpa [litToProp_true] using hg3.subset hm2
      · simpa [Std.Sat.Literal.negate, litToProp_false] using hm3
  obtain ⟨pfxC, LC, xr, hxrE, hxrD_sub, hgC, hxr_l, hxr_m, hxr_neg⟩ := hraw
  have hgAC := hgAB.trans hgC
  have hextC : pfx0.Extends pfxC := hext0.trans hgAC.1
  have hLCv : VarsInPrefix pfxC LC := hgAC.varsInPrefix hL₁
  have hDx_sub_C : pfx1.deps x ⊆ pfxC.univVars := (pfx1.deps_subset x).trans hgAC.1.1
  obtain ⟨pfxD, LD, x', hgPad, hx'_notC, hx'E, _, hx'D, hx'iff⟩ := hPad (pfx0 := pfx0) (φ := φ₀)
    (pfx1 := pfxC) (L₁ := LC) xr (pfx1.deps x) hφ₀ hLCv hextC hxrE hxrD_sub hDx_sub_C
  have hgAD := hgAC.trans hgPad
  have hx'_not1 : x' ∉ pfx1.allVars := fun h =>
    hx'_notC ((Finset.union_subset_union hgAC.1.1 hgAC.1.2.1) h)
  have hLDv : VarsInPrefix pfxD LD := hgAD.varsInPrefix hL₁
  have hlift : ∃ LD', IndExtGrows pfx0 φ₀ pfxD LD pfxD LD'
      (6 * (niP + niN + nT + nTT + 6)) (30 * (BiP + BiN + BT + BTT + 10)) ∧
      Proposition.imp (litToProp l) (litToProp (x', l.2)) ∈ LD' ∧
      Proposition.imp (.atom m) (litToProp (x', l.2)) ∈ LD' ∧
      Proposition.imp (litToProp l.negate)
        (.imp (Proposition.neg (.atom m)) (litToProp (x', !l.2))) ∈ LD' := by
    have hiff_v : propVars (propIff (.atom x') (.atom xr)) ⊆ pfxD.allVars := hLDv _ hx'iff
    have h1v : propVars (Proposition.imp (litToProp l) (litToProp (xr, l.2))) ⊆ pfxD.allVars :=
      hLDv _ (hgPad.subset hxr_l)
    have h2v : propVars (Proposition.imp (.atom m) (litToProp (xr, l.2))) ⊆ pfxD.allVars :=
      hLDv _ (hgPad.subset hxr_m)
    have h3v : propVars (Proposition.imp (litToProp l.negate)
        (.imp (Proposition.neg (.atom m)) (litToProp (xr, !l.2)))) ⊆ pfxD.allVars :=
      hLDv _ (hgPad.subset hxr_neg)
    have hx'All : x' ∈ pfxD.allVars := Finset.mem_union_right _ hx'E
    have hxAll : x ∈ pfxD.allVars := Finset.mem_union_right _ (hgAD.1.2.1 hlE)
    have hmAll : m ∈ pfxD.allVars := Finset.mem_union_right _ ((hgC.trans hgPad).1.2.1 hmE)
    have hlit_imp : ∀ b : Bool,
        FregeBounded [propIff (.atom x') (.atom xr)]
          (.imp (litToProp (xr, b)) (litToProp (x', b)))
          (niP + niN + 2) (10 * (BiP + BiN + 4)) := by
      intro b
      have hhypI : FregeBounded [propIff (.atom x') (.atom xr)]
          (propIff (.atom x') (.atom xr)) 1 10 :=
        (FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl
          (by simp [propSize_propIff])
      cases b
      · simp only [litToProp_false]
        have hs := hiN [propIff (.atom x') (.atom xr)] (.atom x') (.atom xr)
        change FregeBounded _ (.imp (propIff (.atom x') (.atom xr))
          (.imp (Proposition.neg (.atom xr)) (Proposition.neg (.atom x')))) _ _ at hs
        exact (hs.mp hhypI).mono (fun _ h => h) (by omega)
          (by simp only [propSize_imp, propSize_atom, propSize_bot, max_self, one_mul]; omega)
      · simp only [litToProp_true]
        have hs := hiP [propIff (.atom x') (.atom xr)] (.atom x') (.atom xr)
        change FregeBounded _ (.imp (propIff (.atom x') (.atom xr))
          (.imp (.atom xr) (.atom x'))) _ _ at hs
        exact (hs.mp hhypI).mono (fun _ h => h) (by omega)
          (by simp only [propSize_imp, propSize_atom, max_self, one_mul]; omega)
    have hF1 : FregeBounded
        [propIff (.atom x') (.atom xr), .imp (litToProp l) (litToProp (xr, l.2))]
        (.imp (litToProp l) (litToProp (x', l.2)))
        (niP + niN + nT + 6) (20 * (BiP + BiN + BT + 6)) := by
      have ha : FregeBounded
          [propIff (.atom x') (.atom xr), .imp (litToProp l) (litToProp (xr, l.2))]
          (.imp (litToProp l) (litToProp (xr, l.2))) 1 10 :=
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self)).mono
          (fun _ h => h) le_rfl (by have := propSize_litToProp_le l
                                    have := propSize_litToProp_le (xr, l.2)
                                    simp only [propSize_imp]; omega)
      have hb' := (hlit_imp l.2).mono
        (Δ := [propIff (.atom x') (.atom xr), .imp (litToProp l) (litToProp (xr, l.2))])
        (fun z hz => by rw [List.mem_singleton.1 hz]; exact List.mem_cons_self) le_rfl le_rfl
      have htr := hT [propIff (.atom x') (.atom xr), .imp (litToProp l) (litToProp (xr, l.2))]
        (litToProp l) (litToProp (xr, l.2)) (litToProp (x', l.2))
      change FregeBounded _ (.imp (.imp (litToProp l) (litToProp (xr, l.2)))
        (.imp (.imp (litToProp (xr, l.2)) (litToProp (x', l.2)))
          (.imp (litToProp l) (litToProp (x', l.2))))) _ _ at htr
      have := propSize_litToProp_le l; have := propSize_litToProp_le (xr, l.2)
      have := propSize_litToProp_le (x', l.2)
      refine ((htr.mp ha).mp hb').mono (fun _ h => h) (by omega) ?_
      have hBT : max (propSize (litToProp l))
          (max (propSize (litToProp (xr, l.2))) (propSize (litToProp (x', l.2)))) * BT ≤
          3 * BT := Nat.mul_le_mul_right BT (by omega)
      simp only [propSize_imp]; omega
    have hF2 : FregeBounded
        [propIff (.atom x') (.atom xr), .imp (.atom m) (litToProp (xr, l.2))]
        (.imp (.atom m) (litToProp (x', l.2)))
        (niP + niN + nT + 6) (20 * (BiP + BiN + BT + 6)) := by
      have ha : FregeBounded
          [propIff (.atom x') (.atom xr), .imp (.atom m) (litToProp (xr, l.2))]
          (.imp (.atom m) (litToProp (xr, l.2))) 1 10 :=
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self)).mono
          (fun _ h => h) le_rfl (by have := propSize_litToProp_le (xr, l.2)
                                    simp only [propSize_imp, propSize_atom]; omega)
      have hb' := (hlit_imp l.2).mono
        (Δ := [propIff (.atom x') (.atom xr), .imp (.atom m) (litToProp (xr, l.2))])
        (fun z hz => by rw [List.mem_singleton.1 hz]; exact List.mem_cons_self) le_rfl le_rfl
      have htr := hT [propIff (.atom x') (.atom xr), .imp (.atom m) (litToProp (xr, l.2))]
        (.atom m) (litToProp (xr, l.2)) (litToProp (x', l.2))
      change FregeBounded _ (.imp (.imp (.atom m) (litToProp (xr, l.2)))
        (.imp (.imp (litToProp (xr, l.2)) (litToProp (x', l.2)))
          (.imp (.atom m) (litToProp (x', l.2))))) _ _ at htr
      have := propSize_litToProp_le (xr, l.2); have := propSize_litToProp_le (x', l.2)
      refine ((htr.mp ha).mp hb').mono (fun _ h => h) (by omega) ?_
      have hBT : max (propSize (.atom m))
          (max (propSize (litToProp (xr, l.2))) (propSize (litToProp (x', l.2)))) * BT ≤
          3 * BT := Nat.mul_le_mul_right BT (by simp only [propSize_atom]; omega)
      simp only [propSize_imp, propSize_atom] at hBT ⊢; omega
    have hF3 : FregeBounded
        [propIff (.atom x') (.atom xr),
         .imp (litToProp l.negate) (.imp (Proposition.neg (.atom m)) (litToProp (xr, !l.2)))]
        (.imp (litToProp l.negate) (.imp (Proposition.neg (.atom m)) (litToProp (x', !l.2))))
        (niP + niN + nTT + 6) (20 * (BiP + BiN + BTT + 6)) := by
      have ha : FregeBounded
          [propIff (.atom x') (.atom xr),
           .imp (litToProp l.negate) (.imp (Proposition.neg (.atom m)) (litToProp (xr, !l.2)))]
          (.imp (litToProp l.negate) (.imp (Proposition.neg (.atom m)) (litToProp (xr, !l.2))))
          1 14 :=
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self)).mono
          (fun _ h => h) le_rfl (by have := propSize_litToProp_le l.negate
                                    have := propSize_litToProp_le (xr, !l.2)
                                    simp only [propSize_imp, propSize_atom, propSize_bot]; omega)
      have hb' := (hlit_imp (!l.2)).mono
        (Δ := [propIff (.atom x') (.atom xr),
          .imp (litToProp l.negate) (.imp (Proposition.neg (.atom m)) (litToProp (xr, !l.2)))])
        (fun z hz => by rw [List.mem_singleton.1 hz]; exact List.mem_cons_self) le_rfl le_rfl
      have htr := hTT [propIff (.atom x') (.atom xr),
          .imp (litToProp l.negate) (.imp (Proposition.neg (.atom m)) (litToProp (xr, !l.2)))]
        (litToProp l.negate) (Proposition.neg (.atom m))
        (litToProp (xr, !l.2)) (litToProp (x', !l.2))
      change FregeBounded _ (.imp
        (.imp (litToProp l.negate) (.imp (Proposition.neg (.atom m)) (litToProp (xr, !l.2))))
        (.imp (.imp (litToProp (xr, !l.2)) (litToProp (x', !l.2)))
          (.imp (litToProp l.negate) (.imp (Proposition.neg (.atom m)) (litToProp (x', !l.2))))))
        _ _ at htr
      have := propSize_litToProp_le l.negate; have := propSize_litToProp_le (xr, !l.2)
      have := propSize_litToProp_le (x', !l.2)
      refine ((htr.mp ha).mp hb').mono (fun _ h => h) (by omega) ?_
      have hBTT : max (max (propSize (litToProp l.negate)) (propSize (Proposition.neg (.atom m))))
          (max (propSize (litToProp (xr, !l.2))) (propSize (litToProp (x', !l.2)))) * BTT ≤
          4 * BTT :=
        Nat.mul_le_mul_right BTT (by simp only [propSize_imp, propSize_atom, propSize_bot]; omega)
      simp only [propSize_imp, propSize_atom, propSize_bot] at hBTT ⊢; omega
    obtain ⟨LD1, hg1, hm1⟩ := IndExtGrows.of_fregeBounded
      (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxD) (L₁ := LD)
      (fun δ hδ => by
        rcases List.mem_cons.1 hδ with rfl | hδ
        · exact hx'iff
        · rw [List.mem_singleton.1 hδ]; exact hgPad.subset hxr_l)
      (fun δ hδ => by
        rcases List.mem_cons.1 hδ with rfl | hδ
        · exact hiff_v
        · rw [List.mem_singleton.1 hδ]; exact h1v)
      (by intro v hv; simp only [propVars_imp, propVars_litToProp, Finset.mem_union,
            Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption) hF1
    obtain ⟨LD2, hg2, hm2⟩ := IndExtGrows.of_fregeBounded
      (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxD) (L₁ := LD1)
      (fun δ hδ => by
        rcases List.mem_cons.1 hδ with rfl | hδ
        · exact hg1.subset hx'iff
        · rw [List.mem_singleton.1 hδ]; exact hg1.subset (hgPad.subset hxr_m))
      (fun δ hδ => by
        rcases List.mem_cons.1 hδ with rfl | hδ
        · exact hiff_v
        · rw [List.mem_singleton.1 hδ]; exact h2v)
      (by intro v hv; simp only [propVars_imp, propVars_atom, propVars_litToProp, Finset.mem_union,
            Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption) hF2
    obtain ⟨LD3, hg3, hm3⟩ := IndExtGrows.of_fregeBounded
      (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxD) (L₁ := LD2)
      (fun δ hδ => by
        rcases List.mem_cons.1 hδ with rfl | hδ
        · exact hg2.subset (hg1.subset hx'iff)
        · rw [List.mem_singleton.1 hδ]; exact hg2.subset (hg1.subset (hgPad.subset hxr_neg)))
      (fun δ hδ => by
        rcases List.mem_cons.1 hδ with rfl | hδ
        · exact hiff_v
        · rw [List.mem_singleton.1 hδ]; exact h3v)
      (by intro v hv
          simp only [propVars_imp, propVars_atom, propVars_bot, propVars_litToProp,
            Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false,
            Std.Sat.Literal.negate] at hv
          rcases hv with rfl | rfl | rfl <;> assumption) hF3
    exact ⟨LD3, ((hg1.trans hg2).trans hg3).mono (by omega) (by omega),
      hg3.subset (hg2.subset hm1), hg3.subset hm2, hm3⟩
  obtain ⟨LD', hgLift, hx'_l, hx'_m, hx'_neg⟩ := hlift
  have hgAL := hgAD.trans hgLift
  refine ⟨pfxD, LD', oVar, m, x', hx'_not1, hx'E, hx'D, (hgC.trans hgPad).1.2.1 hmE,
    hgAL.mono ?_ ?_, fun D hD => ⟨(hgB.trans (hgC.trans hgPad)).1.2.1 (hoVar D hD).1,
      (hgB.trans (hgC.trans (hgPad.trans hgLift))).subset (hoVar D hD).2.2⟩,
    (hgC.trans (hgPad.trans hgLift)).subset List.mem_cons_self, hx'_l, hx'_m, hx'_neg⟩
  · have hPad_le : kPad * ((pfx1.deps x).card + 1) ≤ kPad * S := Nat.mul_le_mul_left _ (by omega)
    have hDs_le : Ds.length ≤ 1 * S := by omega
    have hconst : 1 + 12 * (n1 + n2 + n3 + n4 + n5 + n6 + 10) +
        6 * (niP + niN + nT + nTT + 6) ≤
        (1 + 12 * (n1 + n2 + n3 + n4 + n5 + n6 + 10) +
          6 * (niP + niN + nT + nTT + 6)) * S := Nat.le_mul_of_pos_right _ hS1
    have hsum : 1 + kPad + (1 + 12 * (n1 + n2 + n3 + n4 + n5 + n6 + 10) +
        6 * (niP + niN + nT + nTT + 6)) ≤ k := by dsimp only [k]; omega
    have htot := Nat.mul_le_mul_right S hsum
    rw [Nat.add_mul, Nat.add_mul] at htot
    omega
  · have h10S : 10 * (S + 2) ≤ B * S := by
      have : 10 * (S + 2) ≤ 30 * S := by omega
      exact this.trans (Nat.mul_le_mul_right S (by dsimp only [B]; omega))
    have hmY_sz : 10 * (([] : List (Literal ℕ)).length + mY.length + 2) ≤ B * S := by
      have : 10 * (([] : List (Literal ℕ)).length + mY.length + 2) ≤ 30 * S := by
        simp only [mY, List.length_nil, List.length_map]; omega
      exact this.trans (Nat.mul_le_mul_right S (by dsimp only [B]; omega))
    repeat' apply max_le
    all_goals
      first
      | exact h10S
      | exact hmY_sz
      | exact (Nat.le_mul_of_pos_right _ hS1).trans
          (Nat.mul_le_mul_right S (by dsimp only [B]; omega))

end Papers.arxiv_2505_20069
