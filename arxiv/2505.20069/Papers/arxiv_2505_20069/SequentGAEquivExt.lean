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

public import Papers.arxiv_2505_20069.SequentGAEquiv
import Mathlib.Tactic.Linarith

/-!
# Definition 8 Encoding Uniqueness and Substitution Equivalence

This module proves the two direct Definition 8 QBF encoding consequences of Lemma 10 used across
Lemmas 11, 12, 14, and 15:
- `qbfExtEnc_unique`: any two `QBFExtEnc` encodings of the same QBF `A` are provably equivalent in
  `O(A.size)` steps.
- `qbfExtEnc_subst_equiv`: for `B_f ↦ b`, `A ↦ a`, and `A[x/B_f] ↦ a'`, `(x ↔ b) → (a ↔ a')` is
  derivable in `O(A.size * B_f.size)` steps.

## Main results

- `Papers.arxiv_2505_20069.qbfExtEnc_unique`
- `Papers.arxiv_2505_20069.qbfExtEnc_subst_equiv`
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

private def vec6 {W : Type*} (A B C D E F : Proposition W) : Fin 6 → Proposition W
  | ⟨0, _⟩ => A | ⟨1, _⟩ => B | ⟨2, _⟩ => C | ⟨3, _⟩ => D | ⟨4, _⟩ => E | ⟨5, _⟩ => F

private def vec7 {W : Type*} (A B C D E F G : Proposition W) : Fin 7 → Proposition W
  | ⟨0, _⟩ => A | ⟨1, _⟩ => B | ⟨2, _⟩ => C | ⟨3, _⟩ => D
  | ⟨4, _⟩ => E | ⟨5, _⟩ => F | ⟨6, _⟩ => G

private theorem frege_taut6 (S : Proposition (Fin 6)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W))
      (A B' C D E F : Proposition W) (M : ℕ),
      propSize A ≤ M → propSize B' ≤ M → propSize C ≤ M →
      propSize D ≤ M → propSize E ≤ M → propSize F ≤ M → 1 ≤ M →
      FregeBounded Γ (S.subst (vec6 A B' C D E F)) n (M * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A B' C D E F M hA hB hC hD hE hF hM => h Γ (vec6 A B' C D E F) M
    (fun i => match i with
      | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hC
      | ⟨3, _⟩ => hD | ⟨4, _⟩ => hE | ⟨5, _⟩ => hF) hM⟩

private theorem frege_taut7 (S : Proposition (Fin 7)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W))
      (A B' C D E F G : Proposition W) (M : ℕ),
      propSize A ≤ M → propSize B' ≤ M → propSize C ≤ M → propSize D ≤ M →
      propSize E ≤ M → propSize F ≤ M → propSize G ≤ M → 1 ≤ M →
      FregeBounded Γ (S.subst (vec7 A B' C D E F G)) n (M * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A B' C D E F G M hA hB hC hD hE hF hG hM => h Γ (vec7 A B' C D E F G) M
    (fun i => match i with
      | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hC | ⟨3, _⟩ => hD
      | ⟨4, _⟩ => hE | ⟨5, _⟩ => hF | ⟨6, _⟩ => hG) hM⟩

private theorem qbfSize_pos (A : QBF ℕ) : 1 ≤ A.size := by
  cases A <;> simp [QBF.size]

private theorem indExtOrFormula_nil_nil (c : ℕ) :
    indExtOrFormula [] c [] = .imp Proposition.verum (propIff (.atom c) .falsum) := by
  simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_nil]

private theorem indExtAndFormula_nil_nil (c : ℕ) :
    indExtAndFormula [] c [] = .imp Proposition.verum (propIff (.atom c) Proposition.verum) := by
  simp [indExtAndFormula_eq_imp, propConj_nil]

private theorem indExtAndFormula_not_eq (c a : ℕ) :
    indExtAndFormula [] c [(a, false)] =
      .imp Proposition.verum
        (propIff (.atom c) (.and (Proposition.neg (.atom a)) Proposition.verum)) := by
  simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_false]

private theorem indExtAndFormula_pair_eq (c a b : ℕ) :
    indExtAndFormula [] c [(a, true), (b, true)] =
      .imp Proposition.verum
        (propIff (.atom c) (.and (.atom a) (.and (.atom b) Proposition.verum))) := by
  simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true]

private theorem indExtOrFormula_pair_eq (c a b : ℕ) :
    indExtOrFormula [] c [(a, true), (b, true)] =
      .imp Proposition.verum (propIff (.atom c) (.or (.atom a) (.or (.atom b) .falsum))) := by
  simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true]

private theorem indExtAndFormula_single_eq (l : Literal ℕ) (u a : ℕ) :
    indExtAndFormula [l] u [(a, true)] =
      .imp (propConj ([l].map litToProp))
        (propIff (.atom u) (.and (.atom a) Proposition.verum)) := by
  simp [indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]

private theorem sch_iff_refl_ext :
    IsTautology (propIff (.atom (0 : Fin 1)) (.atom 0)) := by
  intro σ; simp [eval_propIff]

private theorem sch_cond_iff_refl_ae :
    IsTautology (Proposition.imp (.atom (0 : Fin 2)) (propIff (.atom 1) (.atom 1))) := by
  intro σ; simp [Proposition.eval_imp_bool, eval_propIff]

private theorem sch_iff_of_verum_eq :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 3)) (.atom 2)))
      (.imp (.imp Proposition.verum (propIff (.atom 1) (.atom 2)))
        (propIff (.atom 0) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_iff_of_not_defs :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 4)) (.atom 1))
      (.imp (.imp Proposition.verum
          (propIff (.atom 2) (.and (Proposition.neg (.atom 0)) Proposition.verum)))
        (.imp (.imp Proposition.verum
            (propIff (.atom 3) (.and (Proposition.neg (.atom 1)) Proposition.verum)))
          (propIff (.atom 2) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_iff_of_bin_and_defs :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 6)) (.atom 1))
      (.imp (propIff (.atom 2) (.atom 3))
        (.imp (.imp Proposition.verum
            (propIff (.atom 4) (.and (.atom 0) (.and (.atom 2) Proposition.verum))))
          (.imp (.imp Proposition.verum
              (propIff (.atom 5) (.and (.atom 1) (.and (.atom 3) Proposition.verum))))
            (propIff (.atom 4) (.atom 5)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;> rfl

private theorem sch_iff_of_bin_or_defs :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 6)) (.atom 1))
      (.imp (propIff (.atom 2) (.atom 3))
        (.imp (.imp Proposition.verum
            (propIff (.atom 4) (.or (.atom 0) (.or (.atom 2) .falsum))))
          (.imp (.imp Proposition.verum
              (propIff (.atom 5) (.or (.atom 1) (.or (.atom 3) .falsum))))
            (propIff (.atom 4) (.atom 5)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;> rfl

private theorem sch_q_branch_cond :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 6)) (propIff (.atom 2) (.atom 3)))
      (.imp (.imp (.atom 1) (propIff (.atom 4) (.and (.atom 2) Proposition.verum)))
        (.imp (.imp (.atom 1) (propIff (.atom 5) (.and (.atom 3) Proposition.verum)))
          (.imp (.and (.atom 1) (.atom 0)) (propIff (.atom 4) (.atom 5)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;> rfl

private theorem sch_imp_weaken_verum :
    IsTautology (Proposition.imp (.atom (0 : Fin 1)) (.imp Proposition.verum (.atom 0))) := by
  intro σ; simp [Proposition.eval_imp_bool]

private theorem sch_imp_elim_verum :
    IsTautology (Proposition.imp (.imp Proposition.verum (.atom (0 : Fin 1))) (.atom 0)) := by
  intro σ; simp [Proposition.eval_imp_bool]

private theorem sch_cond_of_uncond_iff :
    IsTautology (Proposition.imp (.atom (0 : Fin 2)) (.imp (.atom 1) (.atom 0))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_cond_iff_trans_ae :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 3)) (.atom 1))
      (.imp (propIff (.atom 2) (.atom 0))
        (propIff (.atom 2) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_cond_not_defs :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 5)) (propIff (.atom 1) (.atom 2)))
      (.imp (.imp Proposition.verum
          (propIff (.atom 3) (.and (Proposition.neg (.atom 1)) Proposition.verum)))
        (.imp (.imp Proposition.verum
            (propIff (.atom 4) (.and (Proposition.neg (.atom 2)) Proposition.verum)))
          (.imp (.atom 0) (propIff (.atom 3) (.atom 4)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_cond_bin_and_defs :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 7)) (propIff (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 0) (propIff (.atom 3) (.atom 4)))
        (.imp (.imp Proposition.verum
            (propIff (.atom 5) (.and (.atom 1) (.and (.atom 3) Proposition.verum))))
          (.imp (.imp Proposition.verum
              (propIff (.atom 6) (.and (.atom 2) (.and (.atom 4) Proposition.verum))))
            (.imp (.atom 0) (propIff (.atom 5) (.atom 6))))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;>
    cases σ 6 <;> rfl

private theorem sch_cond_bin_or_defs :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 7)) (propIff (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 0) (propIff (.atom 3) (.atom 4)))
        (.imp (.imp Proposition.verum
            (propIff (.atom 5) (.or (.atom 1) (.or (.atom 3) .falsum))))
          (.imp (.imp Proposition.verum
              (propIff (.atom 6) (.or (.atom 2) (.or (.atom 4) .falsum))))
            (.imp (.atom 0) (propIff (.atom 5) (.atom 6))))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;>
    cases σ 6 <;> rfl

private theorem iff_vars_sub {pfx : DQBFPrefix ℕ} {u v : ℕ}
    (hu : u ∈ pfx.allVars) (hv : v ∈ pfx.allVars) :
    propVars (propIff (.atom u) (.atom v)) ⊆ pfx.allVars := fun _ hw => by
  simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom, Finset.mem_union,
    Finset.mem_singleton] at hw
  rcases hw with (rfl | rfl) | (rfl | rfl) <;> assumption

private theorem indExt_vars_sub {pfx : DQBFPrefix ℕ} (α : List (Literal ℕ)) (v : ℕ)
    (Y : List (Literal ℕ)) (hα : ∀ l ∈ α, l.1 ∈ pfx.univVars) (hv : v ∈ pfx.existVars)
    (hY : ∀ y ∈ Y, y.1 ∈ pfx.allVars) :
    propVars (indExtAndFormula α v Y) ⊆ pfx.allVars ∧
      propVars (indExtOrFormula α v Y) ⊆ pfx.allVars := by
  constructor <;> intro w hw
  · have hw' := propVars_indExtAndFormula_subset α v Y hw
    simp only [Finset.mem_insert, Finset.mem_union] at hw'
    rcases hw' with rfl | h1' | h2'
    · exact Finset.mem_union_right _ hv
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1')
      exact Finset.mem_union_left _ (hα l hl)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h2')
      exact hY l hl
  · have hw' := propVars_indExtOrFormula_subset α v Y hw
    simp only [Finset.mem_insert, Finset.mem_union] at hw'
    rcases hw' with rfl | h1' | h2'
    · exact Finset.mem_union_right _ hv
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1')
      exact Finset.mem_union_left _ (hα l hl)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h2')
      exact hY l hl

/-- **Uniqueness of Definition 8 QBF encodings**: if `a` and `a'` both encode the same QBF `A`
under `QBFExtEnc` in `(pfx1, L₁)`, then `a ↔ a'` is derivable in `O(A.size)` steps and `O(1)`
formula size. -/
theorem qbfExtEnc_unique :
    ∃ c B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {A : QBF ℕ} {a a' : ℕ},
      QBFExtEnc pfx1 L₁ A a → QBFExtEnc pfx1 L₁ A a' →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (c * A.size) B ∧
        propIff (.atom a) (.atom a') ∈ L₂ := by
  obtain ⟨nR, BR, hR⟩ := frege_taut1 _ sch_iff_refl_ext
  obtain ⟨nE, BE, hE⟩ := frege_taut3 _ sch_iff_of_verum_eq
  obtain ⟨nN, BN, hN⟩ := frege_taut4 _ sch_iff_of_not_defs
  obtain ⟨nA, BA, hA⟩ := frege_taut6 _ sch_iff_of_bin_and_defs
  obtain ⟨nO, BO, hO⟩ := frege_taut6 _ sch_iff_of_bin_or_defs
  obtain ⟨nQ, BQ, hQ⟩ := frege_taut6 _ sch_q_branch_cond
  obtain ⟨nW, BW, hW⟩ := frege_taut1 _ sch_imp_weaken_verum
  obtain ⟨nEl, BEl, hEl⟩ := frege_taut1 _ sch_imp_elim_verum
  obtain ⟨kRed, BRed, hRed⟩ := indExtGrows_reduce_conj_cond
  let c := 8 * (nR + nE + nN + nA + nO + nQ + nW + nEl + kRed + 12)
  let B := 64 * (BR + BE + BN + BA + BO + BQ + BW + BEl + BRed + 24)
  refine ⟨c, B, fun {pfx0 pfx1 φ L₁ A a a'} h1 h2 => ?_⟩
  have hqbranch : ∀ (x : ℕ) (pol : Bool) (a1 a2 u1 u2 : ℕ) (Lcur : List (Proposition ℕ)),
      x ∈ pfx1.univVars → a1 ∈ pfx1.allVars → a2 ∈ pfx1.allVars →
      u1 ∈ pfx1.existVars → u2 ∈ pfx1.existVars →
      x ∉ pfx1.deps u1 → x ∉ pfx1.deps u2 →
      propIff (.atom a1) (.atom a2) ∈ Lcur →
      indExtAndFormula [(x, pol)] u1 [(a1, true)] ∈ Lcur →
      indExtAndFormula [(x, pol)] u2 [(a2, true)] ∈ Lcur →
      ∃ Lout, IndExtGrows pfx0 φ pfx1 Lcur pfx1 Lout
          (nW + nQ + nEl + 2 * kRed + 12) B ∧
        propIff (.atom u1) (.atom u2) ∈ Lout := by
    intro x pol a1 a2 u1 u2 Lcur hx ha1 ha2 hu1 hu2 hnx1 hnx2 hia hdu1 hdu2
    let Γ := [propIff (.atom a1) (.atom a2), indExtAndFormula [(x, pol)] u1 [(a1, true)],
      indExtAndFormula [(x, pol)] u2 [(a2, true)]]
    have hW' := hW Γ (propIff (.atom a1) (.atom a2))
    change FregeBounded Γ (.imp (propIff (.atom a1) (.atom a2))
      (.imp Proposition.verum (propIff (.atom a1) (.atom a2)))) _ _ at hW'
    have hszP : propSize (propConj ([(x, pol)].map litToProp)) ≤ 8 :=
      (propSize_propConj_litToProp_le [(x, pol)]).trans (by simp)
    have hQ' := hQ Γ Proposition.verum (propConj ([(x, pol)].map litToProp))
      (.atom a1) (.atom a2) (.atom u1) (.atom u2) 8
      (by simp) hszP (by simp) (by simp) (by simp) (by simp) (by omega)
    change FregeBounded Γ (.imp (.imp Proposition.verum (propIff (.atom a1) (.atom a2)))
      (.imp (.imp (propConj ([(x, pol)].map litToProp))
        (propIff (.atom u1) (.and (.atom a1) Proposition.verum)))
        (.imp (.imp (propConj ([(x, pol)].map litToProp))
          (propIff (.atom u2) (.and (.atom a2) Proposition.verum)))
          (.imp (.and (propConj ([(x, pol)].map litToProp)) Proposition.verum)
            (propIff (.atom u1) (.atom u2)))))) _ _ at hQ'
    rw [← indExtAndFormula_single_eq (x, pol) u1 a1,
      ← indExtAndFormula_single_eq (x, pol) u2 a2] at hQ'
    have hF := ((hQ'.mp (hW'.mp (FregeBounded.hyp List.mem_cons_self))).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hv1 := (indExt_vars_sub [(x, pol)] u1 [(a1, true)] (by simp [hx]) hu1 (by simp [ha1])).1
    have hv2 := (indExt_vars_sub [(x, pol)] u2 [(a2, true)] (by simp [hx]) hu2 (by simp [ha2])).1
    obtain ⟨Lb1, hg1, hm1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
      (pfx1 := pfx1) (L₁ := Lcur)
      (fun δ hδ => by
        simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact hia
        · exact hdu1
        · exact hdu2)
      (fun δ hδ => by
        simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact iff_vars_sub ha1 ha2
        · exact hv1
        · exact hv2)
      (by intro w hw; simp only [propVars_imp, propVars_and, propVars_bot,
            List.map_cons, List.map_nil, propConj_cons, propConj_nil, propVars_litToProp,
            Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hw
          rcases hw with rfl | hw
          · exact Finset.mem_union_left _ hx
          · exact iff_vars_sub (Finset.mem_union_right _ hu1)
              (Finset.mem_union_right _ hu2) hw) hF
    obtain ⟨Lb2, hg2, hm2⟩ := hRed [(x, pol)] Proposition.verum
      (propIff (.atom u1) (.atom u2)) hm1 (by simp [hx]) (by simp) (by simp)
      (iff_vars_sub (Finset.mem_union_right _ hu1) (Finset.mem_union_right _ hu2))
      (fun l hl => by
        simp only [List.mem_singleton] at hl; subst hl
        refine ⟨by simp, fun h => ?_⟩
        simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
          Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | (h | h)
        · exact Finset.disjoint_left.1 pfx1.disjoint hx (h ▸ hu1)
        · exact Finset.disjoint_left.1 pfx1.disjoint hx (h ▸ hu2)
        · exact Finset.disjoint_left.1 pfx1.disjoint hx (h ▸ hu2)
        · exact Finset.disjoint_left.1 pfx1.disjoint hx (h ▸ hu1))
      (fun l hl z hz hzE => by
        simp only [List.mem_singleton] at hl; subst hl
        simp only [propVars_bot, Finset.empty_union, propIff_eq_and_imp, propVars_and,
          propVars_imp, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl) | (rfl | rfl) <;> assumption)
    have hEl' := hEl [.imp Proposition.verum (propIff (.atom u1) (.atom u2))]
      (propIff (.atom u1) (.atom u2))
    change FregeBounded _ (.imp (.imp Proposition.verum (propIff (.atom u1) (.atom u2)))
      (propIff (.atom u1) (.atom u2))) _ _ at hEl'
    obtain ⟨Lb3, hg3, hm3⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
      (pfx1 := pfx1) (L₁ := Lb2)
      (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hm2)
      (fun δ hδ => by
        rw [List.mem_singleton.1 hδ]
        intro w hw; simp only [propVars_imp, propVars_bot, Finset.empty_union] at hw
        exact iff_vars_sub (Finset.mem_union_right _ hu1) (Finset.mem_union_right _ hu2) hw)
      (iff_vars_sub (Finset.mem_union_right _ hu1) (Finset.mem_union_right _ hu2))
      (hEl'.mp (FregeBounded.hyp List.mem_cons_self))
    refine ⟨Lb3, ((hg1.trans hg2).trans hg3).mono (by simp; omega) ?_, hm3⟩
    have hszd1 : propSize (indExtAndFormula [(x, pol)] u1 [(a1, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [(x, pol)] u1 [(a1, true)]).trans (by simp)
    have hszd2 : propSize (indExtAndFormula [(x, pol)] u2 [(a2, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [(x, pol)] u2 [(a2, true)]).trans (by simp)
    simp only [propSize_imp, propSize_and, propSize_propIff, propSize_atom, propSize_bot,
      List.length_singleton]
    dsimp only [B]
    repeat' apply max_le
    all_goals omega
  suffices ∀ {Lcur : List (Proposition ℕ)} {a' : ℕ}, L₁ ⊆ Lcur → QBFExtEnc pfx1 Lcur A a' →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 Lcur pfx1 L₂ (c * A.size) B ∧
        propIff (.atom a) (.atom a') ∈ L₂ from this (fun _ h => h) h2
  clear h2
  induction h1 with
  | var u hu =>
    intro Lcur a' _ h2
    cases h2
    have hF := hR [] (.atom u)
    change FregeBounded [] (propIff (.atom u) (.atom u)) _ _ at hF
    obtain ⟨L₂, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := Lcur) (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
      (iff_vars_sub hu hu) hF
    exact ⟨L₂, hg.mono (by simp [QBF.size, c]; omega) (by simp [B]; omega), hm⟩
  | bot c1 hc1 _ hm1 =>
    intro Lcur c2 hsub1 h2
    cases h2 with
    | bot _ hc2 _ hm2 =>
      let Γ := [indExtOrFormula [] c1 [], indExtOrFormula [] c2 []]
      have hE0 := hE Γ (.atom c1) (.atom c2) .falsum
      change FregeBounded Γ (.imp (.imp Proposition.verum (propIff (.atom c1) .falsum))
        (.imp (.imp Proposition.verum (propIff (.atom c2) .falsum))
          (propIff (.atom c1) (.atom c2)))) _ _ at hE0
      rw [← indExtOrFormula_nil_nil c1, ← indExtOrFormula_nil_nil c2] at hE0
      have hF := (hE0.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      change FregeBounded Γ (propIff (.atom c1) (.atom c2)) _ _ at hF
      have hv1 := (indExt_vars_sub [] c1 [] (by simp) hc1 (by simp)).2
      have hv2 := (indExt_vars_sub [] c2 [] (by simp) hc2 (by simp)).2
      obtain ⟨L₂, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := Lcur) (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                                     · exact hsub1 hm1
                                     · rw [List.mem_singleton.1 hδ]; exact hm2)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hv1
                        · rw [List.mem_singleton.1 hδ]; exact hv2)
        (iff_vars_sub (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₂, hg.mono (by simp [QBF.size, c]; omega) ?_, hm⟩
      simp only [propSize_atom, propSize_falsum, propSize_bot, max_self, one_mul, propSize_imp,
        propSize_propIff, indExtOrFormula_eq_imp, List.map_nil, propConj_nil,
        propDisj_nil]
      dsimp only [B]; omega
  | top c1 hc1 _ hm1 =>
    intro Lcur c2 hsub1 h2
    cases h2 with
    | top _ hc2 _ hm2 =>
      let Γ := [indExtAndFormula [] c1 [], indExtAndFormula [] c2 []]
      have hE0 := hE Γ (.atom c1) (.atom c2) Proposition.verum
      change FregeBounded Γ (.imp (.imp Proposition.verum (propIff (.atom c1) Proposition.verum))
        (.imp (.imp Proposition.verum (propIff (.atom c2) Proposition.verum))
          (propIff (.atom c1) (.atom c2)))) _ _ at hE0
      rw [← indExtAndFormula_nil_nil c1, ← indExtAndFormula_nil_nil c2] at hE0
      have hF := (hE0.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      change FregeBounded Γ (propIff (.atom c1) (.atom c2)) _ _ at hF
      have hv1 := (indExt_vars_sub [] c1 [] (by simp) hc1 (by simp)).1
      have hv2 := (indExt_vars_sub [] c2 [] (by simp) hc2 (by simp)).1
      obtain ⟨L₂, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := Lcur) (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                                     · exact hsub1 hm1
                                     · rw [List.mem_singleton.1 hδ]; exact hm2)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hv1
                        · rw [List.mem_singleton.1 hδ]; exact hv2)
        (iff_vars_sub (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₂, hg.mono (by simp [QBF.size, c]; omega) ?_, hm⟩
      simp only [propSize_atom, propSize_bot, propSize_imp, propSize_propIff,
        indExtAndFormula_eq_imp, List.map_nil, propConj_nil,
        show max 1 (max 1 (1 + 1 + 1)) = 3 by decide]
      dsimp only [B]; omega
  | @not A a1 c1 he1 hc1 _ hm1 ih =>
    intro Lcur c2 hsub1 h2
    cases h2 with
    | @not _ a2 _ he2 hc2 _ hm2 =>
      obtain ⟨L₂, hg1, hia⟩ := ih hsub1 he2
      let Γ := [propIff (.atom a1) (.atom a2), indExtAndFormula [] c1 [(a1, false)],
        indExtAndFormula [] c2 [(a2, false)]]
      have hN' := hN Γ (.atom a1) (.atom a2) (.atom c1) (.atom c2)
      change FregeBounded Γ (.imp (propIff (.atom a1) (.atom a2))
        (.imp (.imp Proposition.verum
          (propIff (.atom c1) (.and (Proposition.neg (.atom a1)) Proposition.verum)))
          (.imp (.imp Proposition.verum
            (propIff (.atom c2) (.and (Proposition.neg (.atom a2)) Proposition.verum)))
            (propIff (.atom c1) (.atom c2))))) _ _ at hN'
      rw [← indExtAndFormula_not_eq c1 a1, ← indExtAndFormula_not_eq c2 a2] at hN'
      have hF := ((hN'.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hv1 := (indExt_vars_sub [] c1 [(a1, false)] (by simp) hc1
        (by simp [he1.var_in_allVars])).1
      have hv2 := (indExt_vars_sub [] c2 [(a2, false)] (by simp) hc2
        (by simp [he2.var_in_allVars])).1
      obtain ⟨L₃, hg2, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₂)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl
          · exact hia
          · exact hg1.subset (hsub1 hm1)
          · exact hg1.subset hm2)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl
          · exact iff_vars_sub he1.var_in_allVars he2.var_in_allVars
          · exact hv1
          · exact hv2)
        (iff_vars_sub (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₃, (hg1.trans hg2).mono
        (by simp only [QBF.size, Nat.mul_add, Nat.mul_one]; dsimp only [c]; omega) ?_, hm⟩
      simp only [propSize_atom, max_self, one_mul, propSize_imp, propSize_propIff,
        indExtAndFormula_eq_imp, List.map_nil, List.map_cons, propConj_nil, propConj_cons,
        litToProp_false, propSize_and, propSize_bot]
      dsimp only [B]; omega
  | @and A1 A2 a1 b1 c1 heA1 heB1 hc1 _ hm1 ihA ihB =>
    intro Lcur c2 hsub1 h2
    cases h2 with
    | @and _ _ a2 b2 _ heA2 heB2 hc2 _ hm2 =>
      obtain ⟨L₂, hgA, hiA⟩ := ihA hsub1 heA2
      obtain ⟨L₃, hgB, hiB⟩ := ihB (List.Subset.trans hsub1 hgA.subset)
        (heB2.mono (DQBFPrefix.Extends.refl _) hgA.subset)
      let Γ := [propIff (.atom a1) (.atom a2), propIff (.atom b1) (.atom b2),
        indExtAndFormula [] c1 [(a1, true), (b1, true)],
        indExtAndFormula [] c2 [(a2, true), (b2, true)]]
      have hA' := hA Γ (.atom a1) (.atom a2) (.atom b1) (.atom b2) (.atom c1) (.atom c2) 1
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
      change FregeBounded Γ (.imp (propIff (.atom a1) (.atom a2))
        (.imp (propIff (.atom b1) (.atom b2))
          (.imp (.imp Proposition.verum
            (propIff (.atom c1) (.and (.atom a1) (.and (.atom b1) Proposition.verum))))
            (.imp (.imp Proposition.verum
              (propIff (.atom c2) (.and (.atom a2) (.and (.atom b2) Proposition.verum))))
              (propIff (.atom c1) (.atom c2)))))) _ _ at hA'
      rw [← indExtAndFormula_pair_eq c1 a1 b1, ← indExtAndFormula_pair_eq c2 a2 b2] at hA'
      have hF := (((hA'.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hv1 := (indExt_vars_sub [] c1 [(a1, true), (b1, true)] (by simp) hc1
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact heA1.var_in_allVars
            · exact heB1.var_in_allVars)).1
      have hv2 := (indExt_vars_sub [] c2 [(a2, true), (b2, true)] (by simp) hc2
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact heA2.var_in_allVars
            · exact heB2.var_in_allVars)).1
      obtain ⟨L₄, hgC, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₃)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hgB.subset hiA
          · exact hiB
          · exact (hgA.trans hgB).subset (hsub1 hm1)
          · exact (hgA.trans hgB).subset hm2)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact iff_vars_sub heA1.var_in_allVars heA2.var_in_allVars
          · exact iff_vars_sub heB1.var_in_allVars heB2.var_in_allVars
          · exact hv1
          · exact hv2)
        (iff_vars_sub (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₄, ((hgA.trans hgB).trans hgC).mono
        (by simp only [QBF.size, Nat.mul_add, Nat.mul_one]; dsimp only [c]; omega) ?_, hm⟩
      simp only [propSize_atom, one_mul, propSize_imp, propSize_propIff,
        indExtAndFormula_eq_imp, List.map_nil, List.map_cons, propConj_nil, propConj_cons,
        litToProp_true, propSize_and, propSize_bot]
      dsimp only [B]; omega
  | @or A1 A2 a1 b1 c1 heA1 heB1 hc1 _ hm1 ihA ihB =>
    intro Lcur c2 hsub1 h2
    cases h2 with
    | @or _ _ a2 b2 _ heA2 heB2 hc2 _ hm2 =>
      obtain ⟨L₂, hgA, hiA⟩ := ihA hsub1 heA2
      obtain ⟨L₃, hgB, hiB⟩ := ihB (List.Subset.trans hsub1 hgA.subset)
        (heB2.mono (DQBFPrefix.Extends.refl _) hgA.subset)
      let Γ := [propIff (.atom a1) (.atom a2), propIff (.atom b1) (.atom b2),
        indExtOrFormula [] c1 [(a1, true), (b1, true)],
        indExtOrFormula [] c2 [(a2, true), (b2, true)]]
      have hO' := hO Γ (.atom a1) (.atom a2) (.atom b1) (.atom b2) (.atom c1) (.atom c2) 1
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
      change FregeBounded Γ (.imp (propIff (.atom a1) (.atom a2))
        (.imp (propIff (.atom b1) (.atom b2))
          (.imp (.imp Proposition.verum
            (propIff (.atom c1) (.or (.atom a1) (.or (.atom b1) .falsum))))
            (.imp (.imp Proposition.verum
              (propIff (.atom c2) (.or (.atom a2) (.or (.atom b2) .falsum))))
              (propIff (.atom c1) (.atom c2)))))) _ _ at hO'
      rw [← indExtOrFormula_pair_eq c1 a1 b1, ← indExtOrFormula_pair_eq c2 a2 b2] at hO'
      have hF := (((hO'.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hv1 := (indExt_vars_sub [] c1 [(a1, true), (b1, true)] (by simp) hc1
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact heA1.var_in_allVars
            · exact heB1.var_in_allVars)).2
      have hv2 := (indExt_vars_sub [] c2 [(a2, true), (b2, true)] (by simp) hc2
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact heA2.var_in_allVars
            · exact heB2.var_in_allVars)).2
      obtain ⟨L₄, hgC, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₃)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hgB.subset hiA
          · exact hiB
          · exact (hgA.trans hgB).subset (hsub1 hm1)
          · exact (hgA.trans hgB).subset hm2)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact iff_vars_sub heA1.var_in_allVars heA2.var_in_allVars
          · exact iff_vars_sub heB1.var_in_allVars heB2.var_in_allVars
          · exact hv1
          · exact hv2)
        (iff_vars_sub (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₄, ((hgA.trans hgB).trans hgC).mono
        (by simp only [QBF.size, Nat.mul_add, Nat.mul_one]; dsimp only [c]; omega) ?_, hm⟩
      simp only [propSize_atom, one_mul, propSize_imp, propSize_propIff,
        indExtOrFormula_eq_imp, List.map_nil, List.map_cons, propConj_nil, propDisj_nil,
          propDisj_cons,
        litToProp_true, propSize_or, propSize_falsum, propSize_bot]
      dsimp only [B]; omega
  | @all x A a1 ax1 anx1 c1 hx he1 hax1 hanx1 hc1 dax1 danx1 _ hp1 hn1 hcdef1 ih =>
    intro Lcur0 c2 hsub1 h2
    cases h2 with
    | @all _ _ a2 ax2 anx2 _ _ he2 hax2 hanx2 hc2 dax2 danx2 _ hp2 hn2 hcdef2 =>
      obtain ⟨L₂, hgA, hiA⟩ := ih hsub1 he2
      obtain ⟨L₃, hgP, hiP⟩ := hqbranch x true a1 a2 ax1 ax2 L₂ hx he1.var_in_allVars
        he2.var_in_allVars hax1 hax2 (by rw [dax1]; simp) (by rw [dax2]; simp) hiA
        (hgA.subset (hsub1 hp1)) (hgA.subset hp2)
      obtain ⟨L₄, hgN, hiN⟩ := hqbranch x false a1 a2 anx1 anx2 L₃ hx he1.var_in_allVars
        he2.var_in_allVars hanx1 hanx2 (by rw [danx1]; simp) (by rw [danx2]; simp)
        (hgP.subset hiA) (hgP.subset (hgA.subset (hsub1 hn1))) (hgP.subset (hgA.subset hn2))
      let Γ := [propIff (.atom anx1) (.atom anx2), propIff (.atom ax1) (.atom ax2),
        indExtAndFormula [] c1 [(anx1, true), (ax1, true)],
        indExtAndFormula [] c2 [(anx2, true), (ax2, true)]]
      have hA' := hA Γ (.atom anx1) (.atom anx2) (.atom ax1) (.atom ax2) (.atom c1) (.atom c2) 1
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
      change FregeBounded Γ (.imp (propIff (.atom anx1) (.atom anx2))
        (.imp (propIff (.atom ax1) (.atom ax2))
          (.imp (.imp Proposition.verum
            (propIff (.atom c1) (.and (.atom anx1) (.and (.atom ax1) Proposition.verum))))
            (.imp (.imp Proposition.verum
              (propIff (.atom c2) (.and (.atom anx2) (.and (.atom ax2) Proposition.verum))))
              (propIff (.atom c1) (.atom c2)))))) _ _ at hA'
      rw [← indExtAndFormula_pair_eq c1 anx1 ax1, ← indExtAndFormula_pair_eq c2 anx2 ax2] at hA'
      have hF := (((hA'.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hv1 := (indExt_vars_sub [] c1 [(anx1, true), (ax1, true)] (by simp) hc1
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_union_right _ hanx1
            · exact Finset.mem_union_right _ hax1)).1
      have hv2 := (indExt_vars_sub [] c2 [(anx2, true), (ax2, true)] (by simp) hc2
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_union_right _ hanx2
            · exact Finset.mem_union_right _ hax2)).1
      obtain ⟨L₅, hgC, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₄)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hiN
          · exact hgN.subset hiP
          · exact ((hgA.trans hgP).trans hgN).subset (hsub1 hcdef1)
          · exact ((hgA.trans hgP).trans hgN).subset hcdef2)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact iff_vars_sub (Finset.mem_union_right _ hanx1) (Finset.mem_union_right _ hanx2)
          · exact iff_vars_sub (Finset.mem_union_right _ hax1) (Finset.mem_union_right _ hax2)
          · exact hv1
          · exact hv2)
        (iff_vars_sub (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₅, (((hgA.trans hgP).trans hgN).trans hgC).mono
        (by simp only [QBF.size, Nat.mul_add, Nat.mul_one]; dsimp only [c]; omega) ?_, hm⟩
      simp only [propSize_atom, one_mul, propSize_imp, propSize_propIff,
        indExtAndFormula_eq_imp, List.map_nil, List.map_cons, propConj_nil, propConj_cons,
        litToProp_true, propSize_and, propSize_bot]
      dsimp only [B]; omega
  | @ex x A a1 ax1 anx1 c1 hx he1 hax1 hanx1 hc1 dax1 danx1 _ hp1 hn1 hcdef1 ih =>
    intro Lcur0 c2 hsub1 h2
    cases h2 with
    | @ex _ _ a2 ax2 anx2 _ _ he2 hax2 hanx2 hc2 dax2 danx2 _ hp2 hn2 hcdef2 =>
      obtain ⟨L₂, hgA, hiA⟩ := ih hsub1 he2
      obtain ⟨L₃, hgP, hiP⟩ := hqbranch x true a1 a2 ax1 ax2 L₂ hx he1.var_in_allVars
        he2.var_in_allVars hax1 hax2 (by rw [dax1]; simp) (by rw [dax2]; simp) hiA
        (hgA.subset (hsub1 hp1)) (hgA.subset hp2)
      obtain ⟨L₄, hgN, hiN⟩ := hqbranch x false a1 a2 anx1 anx2 L₃ hx he1.var_in_allVars
        he2.var_in_allVars hanx1 hanx2 (by rw [danx1]; simp) (by rw [danx2]; simp)
        (hgP.subset hiA) (hgP.subset (hgA.subset (hsub1 hn1))) (hgP.subset (hgA.subset hn2))
      let Γ := [propIff (.atom anx1) (.atom anx2), propIff (.atom ax1) (.atom ax2),
        indExtOrFormula [] c1 [(anx1, true), (ax1, true)],
        indExtOrFormula [] c2 [(anx2, true), (ax2, true)]]
      have hO' := hO Γ (.atom anx1) (.atom anx2) (.atom ax1) (.atom ax2) (.atom c1) (.atom c2) 1
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
      change FregeBounded Γ (.imp (propIff (.atom anx1) (.atom anx2))
        (.imp (propIff (.atom ax1) (.atom ax2))
          (.imp (.imp Proposition.verum
            (propIff (.atom c1) (.or (.atom anx1) (.or (.atom ax1) .falsum))))
            (.imp (.imp Proposition.verum
              (propIff (.atom c2) (.or (.atom anx2) (.or (.atom ax2) .falsum))))
              (propIff (.atom c1) (.atom c2)))))) _ _ at hO'
      rw [← indExtOrFormula_pair_eq c1 anx1 ax1, ← indExtOrFormula_pair_eq c2 anx2 ax2] at hO'
      have hF := (((hO'.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hv1 := (indExt_vars_sub [] c1 [(anx1, true), (ax1, true)] (by simp) hc1
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_union_right _ hanx1
            · exact Finset.mem_union_right _ hax1)).2
      have hv2 := (indExt_vars_sub [] c2 [(anx2, true), (ax2, true)] (by simp) hc2
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_union_right _ hanx2
            · exact Finset.mem_union_right _ hax2)).2
      obtain ⟨L₅, hgC, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₄)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hiN
          · exact hgN.subset hiP
          · exact ((hgA.trans hgP).trans hgN).subset (hsub1 hcdef1)
          · exact ((hgA.trans hgP).trans hgN).subset hcdef2)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact iff_vars_sub (Finset.mem_union_right _ hanx1) (Finset.mem_union_right _ hanx2)
          · exact iff_vars_sub (Finset.mem_union_right _ hax1) (Finset.mem_union_right _ hax2)
          · exact hv1
          · exact hv2)
        (iff_vars_sub (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₅, (((hgA.trans hgP).trans hgN).trans hgC).mono
        (by simp only [QBF.size, Nat.mul_add, Nat.mul_one]; dsimp only [c]; omega) ?_, hm⟩
      simp only [propSize_atom, one_mul, propSize_imp, propSize_propIff,
        indExtOrFormula_eq_imp, List.map_nil, List.map_cons, propConj_nil, propDisj_nil,
          propDisj_cons,
        litToProp_true, propSize_or, propSize_falsum, propSize_bot]
      dsimp only [B]; omega

/-- **Substitution equivalence for Definition 8 QBF encodings** (direct QBF consequence of
Lemma 10): given `QBFExtEnc` encodings of `B_f ↦ b`, `A ↦ a`, and `A[x/B_f] ↦ a'` with
`x ∈ pfx1.univVars` and `Disjoint (qbfBoundVars A) (insert x (pfx1.depSet b))`, derive
`(x ↔ b) → (a ↔ a')` in `O(A.size * B_f.size)` steps and `O(1)` formula size. -/
theorem qbfExtEnc_subst_equiv :
    ∃ c B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {A B_f : QBF ℕ} {x b a a' : ℕ},
      x ∈ pfx1.univVars →
      QBFExtEnc pfx1 L₁ B_f b →
      QBFExtEnc pfx1 L₁ A a →
      QBFExtEnc pfx1 L₁ (qbfSubst x B_f A) a' →
      Disjoint (qbfBoundVars A) (insert x (pfx1.depSet b)) →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (c * A.size * B_f.size) B ∧
        .imp (propIff (.atom x) (.atom b)) (propIff (.atom a) (.atom a')) ∈ L₂ := by
  obtain ⟨cU, BU, hU⟩ := qbfExtEnc_unique
  obtain ⟨nCR, BCR, hCR⟩ := frege_taut2 _ sch_cond_iff_refl_ae
  obtain ⟨nE, BE, hE⟩ := frege_taut3 _ sch_iff_of_verum_eq
  obtain ⟨nW, BW, hW⟩ := frege_taut2 _ sch_cond_of_uncond_iff
  obtain ⟨nT, BT, hT⟩ := frege_taut3 _ sch_cond_iff_trans_ae
  obtain ⟨nN, BN, hN⟩ := frege_taut5 _ sch_cond_not_defs
  obtain ⟨nA, BA, hA⟩ := frege_taut7 _ sch_cond_bin_and_defs
  obtain ⟨nO, BO, hO⟩ := frege_taut7 _ sch_cond_bin_or_defs
  obtain ⟨nQ, BQ, hQ⟩ := frege_taut6 _ sch_q_branch_cond
  obtain ⟨kRed, BRed, hRed⟩ := indExtGrows_reduce_conj_cond
  let c := 8 * (cU + nCR + nE + nW + nT + nN + nA + nO + nQ + kRed + 12)
  let B := 64 * (BU + BCR + BE + BW + BT + BN + BA + BO + BQ + BRed + 24)
  refine ⟨c, B, fun {pfx0 pfx1 φ L₁ A B_f x b a a'} hxU hB h1 h2 hdisj => ?_⟩
  let C : Proposition ℕ := propIff (.atom x) (.atom b)
  have hBsz : 1 ≤ B_f.size := qbfSize_pos B_f
  have hCsz : propSize C = 7 := by simp [C, propSize_propIff]
  have hbAll : b ∈ pfx1.allVars := hB.var_in_allVars
  have hCv : propVars C ⊆ pfx1.allVars := iff_vars_sub (Finset.mem_union_left _ hxU) hbAll
  have hCimp_vars : ∀ u v, u ∈ pfx1.allVars → v ∈ pfx1.allVars →
      propVars (.imp C (propIff (.atom u) (.atom v))) ⊆ pfx1.allVars := fun u v hu hv w hw => by
    simp only [propVars_imp, Finset.mem_union] at hw
    exact hw.elim (fun h => hCv h) (fun h => iff_vars_sub hu hv h)
  have hqbranch : ∀ (y : ℕ) (pol : Bool) (a1 a2 u1 u2 : ℕ) (Lcur : List (Proposition ℕ)),
      y ∈ pfx1.univVars → y ≠ x → y ∉ pfx1.depSet b →
      a1 ∈ pfx1.allVars → a2 ∈ pfx1.allVars →
      u1 ∈ pfx1.existVars → u2 ∈ pfx1.existVars →
      y ∉ pfx1.deps u1 → y ∉ pfx1.deps u2 →
      .imp C (propIff (.atom a1) (.atom a2)) ∈ Lcur →
      indExtAndFormula [(y, pol)] u1 [(a1, true)] ∈ Lcur →
      indExtAndFormula [(y, pol)] u2 [(a2, true)] ∈ Lcur →
      ∃ Lout, IndExtGrows pfx0 φ pfx1 Lcur pfx1 Lout (nQ + 2 * kRed + 12) B ∧
        .imp C (propIff (.atom u1) (.atom u2)) ∈ Lout := by
    intro y pol a1 a2 u1 u2 Lcur hy hyx hy_not_db ha1 ha2 hu1 hu2 hny1 hny2 hia hdu1 hdu2
    let Γ := [.imp C (propIff (.atom a1) (.atom a2)),
      indExtAndFormula [(y, pol)] u1 [(a1, true)],
      indExtAndFormula [(y, pol)] u2 [(a2, true)]]
    have hszP : propSize (propConj ([(y, pol)].map litToProp)) ≤ 8 :=
      (propSize_propConj_litToProp_le [(y, pol)]).trans (by simp)
    have hQ' := hQ Γ C (propConj ([(y, pol)].map litToProp))
      (.atom a1) (.atom a2) (.atom u1) (.atom u2) 8
      (by omega) hszP (by simp) (by simp) (by simp) (by simp) (by omega)
    change FregeBounded Γ (.imp (.imp C (propIff (.atom a1) (.atom a2)))
      (.imp (.imp (propConj ([(y, pol)].map litToProp))
        (propIff (.atom u1) (.and (.atom a1) Proposition.verum)))
        (.imp (.imp (propConj ([(y, pol)].map litToProp))
          (propIff (.atom u2) (.and (.atom a2) Proposition.verum)))
          (.imp (.and (propConj ([(y, pol)].map litToProp)) C)
            (propIff (.atom u1) (.atom u2)))))) _ _ at hQ'
    rw [← indExtAndFormula_single_eq (y, pol) u1 a1,
      ← indExtAndFormula_single_eq (y, pol) u2 a2] at hQ'
    have hF := ((hQ'.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hv1 := (indExt_vars_sub [(y, pol)] u1 [(a1, true)] (by simp [hy]) hu1 (by simp [ha1])).1
    have hv2 := (indExt_vars_sub [(y, pol)] u2 [(a2, true)] (by simp [hy]) hu2 (by simp [ha2])).1
    obtain ⟨Lb1, hg1, hm1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
      (pfx1 := pfx1) (L₁ := Lcur)
      (fun δ hδ => by
        simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact hia
        · exact hdu1
        · exact hdu2)
      (fun δ hδ => by
        simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact hCimp_vars a1 a2 ha1 ha2
        · exact hv1
        · exact hv2)
      (by intro w hw; simp only [propVars_imp, propVars_and, List.map_cons, List.map_nil,
            propConj_cons, propConj_nil, propVars_bot, propVars_litToProp,
            Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hw
          rcases hw with (rfl | hC') | hw
          · exact Finset.mem_union_left _ hy
          · exact hCv hC'
          · exact iff_vars_sub (Finset.mem_union_right _ hu1)
              (Finset.mem_union_right _ hu2) hw) hF
    obtain ⟨Lb2, hg2, hm2⟩ := hRed [(y, pol)] C (propIff (.atom u1) (.atom u2)) hm1
      (by simp [hy]) (by simp) hCv
      (iff_vars_sub (Finset.mem_union_right _ hu1) (Finset.mem_union_right _ hu2))
      (fun l hl => by
        simp only [List.mem_singleton] at hl; subst hl
        refine ⟨fun hC' => ?_, fun h => ?_⟩
        · simp only [C, propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
            Finset.mem_union, Finset.mem_singleton] at hC'
          rcases hC' with (heq | heq) | (heq | heq)
          · exact hyx heq
          · subst heq
            exact hy_not_db (by rw [pfx1.depSet_univ hy]; exact Finset.mem_singleton_self _)
          · subst heq
            exact hy_not_db (by rw [pfx1.depSet_univ hy]; exact Finset.mem_singleton_self _)
          · exact hyx heq
        · simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
            Finset.mem_union, Finset.mem_singleton] at h
          rcases h with (h | h) | (h | h)
          · exact Finset.disjoint_left.1 pfx1.disjoint hy (h ▸ hu1)
          · exact Finset.disjoint_left.1 pfx1.disjoint hy (h ▸ hu2)
          · exact Finset.disjoint_left.1 pfx1.disjoint hy (h ▸ hu2)
          · exact Finset.disjoint_left.1 pfx1.disjoint hy (h ▸ hu1))
      (fun l hl z hz hzE => by
        simp only [List.mem_singleton] at hl; subst hl
        simp only [Finset.mem_union] at hz
        rcases hz with hC' | hG'
        · simp only [C, propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
            Finset.mem_union, Finset.mem_singleton] at hC'
          rcases hC' with (rfl | rfl) | (rfl | rfl)
          · exact absurd hzE (Finset.disjoint_left.1 pfx1.disjoint hxU)
          · rw [← pfx1.depSet_exist hzE]; exact hy_not_db
          · rw [← pfx1.depSet_exist hzE]; exact hy_not_db
          · exact absurd hzE (Finset.disjoint_left.1 pfx1.disjoint hxU)
        · simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
            Finset.mem_union, Finset.mem_singleton] at hG'
          rcases hG' with (rfl | rfl) | (rfl | rfl) <;> assumption)
    refine ⟨Lb2, (hg1.trans hg2).mono (by simp; omega) ?_, hm2⟩
    have hszd1 : propSize (indExtAndFormula [(y, pol)] u1 [(a1, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [(y, pol)] u1 [(a1, true)]).trans (by simp)
    have hszd2 : propSize (indExtAndFormula [(y, pol)] u2 [(a2, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [(y, pol)] u2 [(a2, true)]).trans (by simp)
    simp only [propSize_imp, propSize_and, propSize_propIff, propSize_atom,
      List.length_singleton, hCsz]
    dsimp only [B]
    repeat' apply max_le
    all_goals omega
  suffices ∀ {Lcur : List (Proposition ℕ)} {a' : ℕ}, L₁ ⊆ Lcur →
      QBFExtEnc pfx1 Lcur (qbfSubst x B_f A) a' →
      Disjoint (qbfBoundVars A) (insert x (pfx1.depSet b)) →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 Lcur pfx1 L₂ (c * A.size * B_f.size) B ∧
        .imp C (propIff (.atom a) (.atom a')) ∈ L₂ from this (fun _ h => h) h2 hdisj
  clear h2 hdisj
  induction h1 with
  | var u hu =>
    intro Lcur a' hsub1 h2 _
    simp only [qbfSubst_var] at h2
    by_cases hux : u = x
    · subst hux
      simp only [↓reduceIte] at h2
      obtain ⟨L₂, hg1, hba'⟩ := hU (hB.mono (DQBFPrefix.Extends.refl _) hsub1) h2
      have hT' := hT [propIff (.atom b) (.atom a')] (.atom b) (.atom a') (.atom u)
      change FregeBounded _ (.imp (propIff (.atom b) (.atom a'))
        (.imp C (propIff (.atom u) (.atom a')))) _ _ at hT'
      have hF := hT'.mp (FregeBounded.hyp List.mem_cons_self)
      obtain ⟨L₃, hg2, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₂) (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hba')
        (fun δ hδ => by
          rw [List.mem_singleton.1 hδ]; exact iff_vars_sub hbAll h2.var_in_allVars)
        (hCimp_vars u a' hu h2.var_in_allVars) hF
      refine ⟨L₃, (hg1.trans hg2).mono ?_ ?_, hm⟩
      · simp only [QBF.size, mul_one]
        have h1 : (nT + 2) ≤ (nT + 2) * B_f.size := Nat.le_mul_of_pos_right _ hBsz
        have h2' : (cU + (nT + 2)) * B_f.size ≤ c * B_f.size :=
          Nat.mul_le_mul_right _ (by dsimp only [c]; omega)
        rw [Nat.add_mul] at h2'; omega
      · simp only [propSize_atom, max_self, one_mul, propSize_imp, propSize_propIff, hCsz]
        dsimp only [B]; omega
    · simp only [hux, ↓reduceIte] at h2
      cases h2
      have hF := hCR [] C (.atom u)
      change FregeBounded [] (.imp C (propIff (.atom u) (.atom u))) _ _ at hF
      obtain ⟨L₂, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := Lcur) (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        (hCimp_vars u u hu hu) hF
      refine ⟨L₂, hg.mono ?_ ?_, hm⟩
      · simp only [QBF.size, mul_one]
        exact (by dsimp only [c]; omega : nCR ≤ c).trans (Nat.le_mul_of_pos_right c hBsz)
      · have hmax : max (propSize C) (propSize (.atom u)) = 7 := by
          simp [hCsz, propSize_atom]
        rw [hmax]; dsimp only [B]; omega
  | bot c1 hc1 _ hm1 =>
    intro Lcur c2 hsub1 h2 _
    simp only [qbfSubst_bot] at h2
    cases h2 with
    | bot _ hc2 _ hm2 =>
      let Γ := [indExtOrFormula [] c1 [], indExtOrFormula [] c2 []]
      have hE0 := hE Γ (.atom c1) (.atom c2) .falsum
      change FregeBounded Γ (.imp (.imp Proposition.verum (propIff (.atom c1) .falsum))
        (.imp (.imp Proposition.verum (propIff (.atom c2) .falsum))
          (propIff (.atom c1) (.atom c2)))) _ _ at hE0
      rw [← indExtOrFormula_nil_nil c1, ← indExtOrFormula_nil_nil c2] at hE0
      have hE' := (hE0.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      change FregeBounded Γ (propIff (.atom c1) (.atom c2)) _ _ at hE'
      have hW' := hW Γ (propIff (.atom c1) (.atom c2)) C
      change FregeBounded Γ (.imp (propIff (.atom c1) (.atom c2))
        (.imp C (propIff (.atom c1) (.atom c2)))) _ _ at hW'
      have hF := hW'.mp hE'
      have hv1 := (indExt_vars_sub [] c1 [] (by simp) hc1 (by simp)).2
      have hv2 := (indExt_vars_sub [] c2 [] (by simp) hc2 (by simp)).2
      obtain ⟨L₂, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := Lcur) (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                                     · exact hsub1 hm1
                                     · rw [List.mem_singleton.1 hδ]; exact hm2)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hv1
                        · rw [List.mem_singleton.1 hδ]; exact hv2)
        (hCimp_vars c1 c2 (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₂, hg.mono ?_ ?_, hm⟩
      · simp only [QBF.size, mul_one]
        exact (by dsimp only [c]; omega : nW + (nE + 1 + 1 + 1 + 1) + 1 ≤ c).trans
          (Nat.le_mul_of_pos_right c hBsz)
      · simp only [propSize_atom, propSize_falsum, propSize_bot, max_self, one_mul, propSize_imp,
          propSize_propIff, indExtOrFormula_eq_imp, List.map_nil, propConj_nil,
          propDisj_nil, hCsz]
        dsimp only [B]; omega
  | top c1 hc1 _ hm1 =>
    intro Lcur c2 hsub1 h2 _
    simp only [qbfSubst_top] at h2
    cases h2 with
    | top _ hc2 _ hm2 =>
      let Γ := [indExtAndFormula [] c1 [], indExtAndFormula [] c2 []]
      have hE0 := hE Γ (.atom c1) (.atom c2) Proposition.verum
      change FregeBounded Γ (.imp (.imp Proposition.verum (propIff (.atom c1) Proposition.verum))
        (.imp (.imp Proposition.verum (propIff (.atom c2) Proposition.verum))
          (propIff (.atom c1) (.atom c2)))) _ _ at hE0
      rw [← indExtAndFormula_nil_nil c1, ← indExtAndFormula_nil_nil c2] at hE0
      have hE' := (hE0.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      change FregeBounded Γ (propIff (.atom c1) (.atom c2)) _ _ at hE'
      have hW' := hW Γ (propIff (.atom c1) (.atom c2)) C
      change FregeBounded Γ (.imp (propIff (.atom c1) (.atom c2))
        (.imp C (propIff (.atom c1) (.atom c2)))) _ _ at hW'
      have hF := hW'.mp hE'
      have hv1 := (indExt_vars_sub [] c1 [] (by simp) hc1 (by simp)).1
      have hv2 := (indExt_vars_sub [] c2 [] (by simp) hc2 (by simp)).1
      obtain ⟨L₂, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := Lcur) (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                                     · exact hsub1 hm1
                                     · rw [List.mem_singleton.1 hδ]; exact hm2)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hv1
                        · rw [List.mem_singleton.1 hδ]; exact hv2)
        (hCimp_vars c1 c2 (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₂, hg.mono ?_ ?_, hm⟩
      · simp only [QBF.size, mul_one]
        exact (by dsimp only [c]; omega : nW + (nE + 1 + 1 + 1 + 1) + 1 ≤ c).trans
          (Nat.le_mul_of_pos_right c hBsz)
      · simp only [propSize_atom, propSize_bot, propSize_imp, propSize_propIff,
          indExtAndFormula_eq_imp, List.map_nil, propConj_nil, hCsz,
          show max 1 (max 1 (1 + 1 + 1)) = 3 by decide,
          show max (2 * 1 + 2 * 1 + 3) 7 = 7 by decide]
        dsimp only [B]; omega
  | @not A a1 c1 he1 hc1 _ hm1 ih =>
    intro Lcur c2 hsub1 h2 hdisj
    simp only [qbfSubst_not] at h2
    simp only [qbfBoundVars_not] at hdisj
    cases h2 with
    | @not _ a2 _ he2 hc2 _ hm2 =>
      obtain ⟨L₂, hg1, hia⟩ := ih hsub1 he2 hdisj
      let Γ := [.imp C (propIff (.atom a1) (.atom a2)),
        indExtAndFormula [] c1 [(a1, false)], indExtAndFormula [] c2 [(a2, false)]]
      have hN' := hN Γ C (.atom a1) (.atom a2) (.atom c1) (.atom c2) 8
        (by omega) (by simp) (by simp) (by simp) (by simp) (by omega)
      change FregeBounded Γ (.imp (.imp C (propIff (.atom a1) (.atom a2)))
        (.imp (.imp Proposition.verum
          (propIff (.atom c1) (.and (Proposition.neg (.atom a1)) Proposition.verum)))
          (.imp (.imp Proposition.verum
            (propIff (.atom c2) (.and (Proposition.neg (.atom a2)) Proposition.verum)))
            (.imp C (propIff (.atom c1) (.atom c2)))))) _ _ at hN'
      rw [← indExtAndFormula_not_eq c1 a1, ← indExtAndFormula_not_eq c2 a2] at hN'
      have hF := ((hN'.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hv1 := (indExt_vars_sub [] c1 [(a1, false)] (by simp) hc1
        (by simp [he1.var_in_allVars])).1
      have hv2 := (indExt_vars_sub [] c2 [(a2, false)] (by simp) hc2
        (by simp [he2.var_in_allVars])).1
      obtain ⟨L₃, hg2, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₂)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl
          · exact hia
          · exact hg1.subset (hsub1 hm1)
          · exact hg1.subset hm2)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl
          · exact hCimp_vars a1 a2 he1.var_in_allVars he2.var_in_allVars
          · exact hv1
          · exact hv2)
        (hCimp_vars c1 c2 (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₃, (hg1.trans hg2).mono ?_ ?_, hm⟩
      · simp only [QBF.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
        have h1 : nN + 6 ≤ c * B_f.size :=
          (by dsimp only [c]; omega : nN + 6 ≤ c).trans (Nat.le_mul_of_pos_right c hBsz)
        omega
      · simp only [propSize_atom, propSize_imp, propSize_propIff, indExtAndFormula_eq_imp,
        List.map_nil,
          List.map_cons, propConj_nil, propConj_cons, litToProp_false, propSize_and,
          propSize_bot, hCsz]
        dsimp only [B]; omega
  | @and A1 A2 a1 b1 c1 heA1 heB1 hc1 _ hm1 ihA ihB =>
    intro Lcur c2 hsub1 h2 hdisj
    simp only [qbfSubst_and] at h2
    simp only [qbfBoundVars_and, Finset.disjoint_union_left] at hdisj
    cases h2 with
    | @and _ _ a2 b2 _ heA2 heB2 hc2 _ hm2 =>
      obtain ⟨L₂, hgA, hiA⟩ := ihA hsub1 heA2 hdisj.1
      obtain ⟨L₃, hgB, hiB⟩ := ihB (List.Subset.trans hsub1 hgA.subset)
        (heB2.mono (DQBFPrefix.Extends.refl _) hgA.subset) hdisj.2
      let Γ := [.imp C (propIff (.atom a1) (.atom a2)), .imp C (propIff (.atom b1) (.atom b2)),
        indExtAndFormula [] c1 [(a1, true), (b1, true)],
        indExtAndFormula [] c2 [(a2, true), (b2, true)]]
      have hA' := hA Γ C (.atom a1) (.atom a2) (.atom b1) (.atom b2) (.atom c1) (.atom c2) 8
        (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega)
      change FregeBounded Γ (.imp (.imp C (propIff (.atom a1) (.atom a2)))
        (.imp (.imp C (propIff (.atom b1) (.atom b2)))
          (.imp (.imp Proposition.verum
            (propIff (.atom c1) (.and (.atom a1) (.and (.atom b1) Proposition.verum))))
            (.imp (.imp Proposition.verum
              (propIff (.atom c2) (.and (.atom a2) (.and (.atom b2) Proposition.verum))))
              (.imp C (propIff (.atom c1) (.atom c2))))))) _ _ at hA'
      rw [← indExtAndFormula_pair_eq c1 a1 b1, ← indExtAndFormula_pair_eq c2 a2 b2] at hA'
      have hF := (((hA'.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hv1 := (indExt_vars_sub [] c1 [(a1, true), (b1, true)] (by simp) hc1
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact heA1.var_in_allVars
            · exact heB1.var_in_allVars)).1
      have hv2 := (indExt_vars_sub [] c2 [(a2, true), (b2, true)] (by simp) hc2
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact heA2.var_in_allVars
            · exact heB2.var_in_allVars)).1
      obtain ⟨L₄, hgC, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₃)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hgB.subset hiA
          · exact hiB
          · exact (hgA.trans hgB).subset (hsub1 hm1)
          · exact (hgA.trans hgB).subset hm2)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hCimp_vars a1 a2 heA1.var_in_allVars heA2.var_in_allVars
          · exact hCimp_vars b1 b2 heB1.var_in_allVars heB2.var_in_allVars
          · exact hv1
          · exact hv2)
        (hCimp_vars c1 c2 (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₄, ((hgA.trans hgB).trans hgC).mono ?_ ?_, hm⟩
      · simp only [QBF.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
        have h1 : nA + 8 ≤ c * B_f.size :=
          (by dsimp only [c]; omega : nA + 8 ≤ c).trans (Nat.le_mul_of_pos_right c hBsz)
        omega
      · simp only [propSize_atom, propSize_imp, propSize_propIff, indExtAndFormula_eq_imp,
        List.map_nil,
          List.map_cons, propConj_nil, propConj_cons, litToProp_true, propSize_and,
          propSize_bot, hCsz]
        dsimp only [B]; omega
  | @or A1 A2 a1 b1 c1 heA1 heB1 hc1 _ hm1 ihA ihB =>
    intro Lcur c2 hsub1 h2 hdisj
    simp only [qbfSubst_or] at h2
    simp only [qbfBoundVars_or, Finset.disjoint_union_left] at hdisj
    cases h2 with
    | @or _ _ a2 b2 _ heA2 heB2 hc2 _ hm2 =>
      obtain ⟨L₂, hgA, hiA⟩ := ihA hsub1 heA2 hdisj.1
      obtain ⟨L₃, hgB, hiB⟩ := ihB (List.Subset.trans hsub1 hgA.subset)
        (heB2.mono (DQBFPrefix.Extends.refl _) hgA.subset) hdisj.2
      let Γ := [.imp C (propIff (.atom a1) (.atom a2)), .imp C (propIff (.atom b1) (.atom b2)),
        indExtOrFormula [] c1 [(a1, true), (b1, true)],
        indExtOrFormula [] c2 [(a2, true), (b2, true)]]
      have hO' := hO Γ C (.atom a1) (.atom a2) (.atom b1) (.atom b2) (.atom c1) (.atom c2) 8
        (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega)
      change FregeBounded Γ (.imp (.imp C (propIff (.atom a1) (.atom a2)))
        (.imp (.imp C (propIff (.atom b1) (.atom b2)))
          (.imp (.imp Proposition.verum
            (propIff (.atom c1) (.or (.atom a1) (.or (.atom b1) .falsum))))
            (.imp (.imp Proposition.verum
              (propIff (.atom c2) (.or (.atom a2) (.or (.atom b2) .falsum))))
              (.imp C (propIff (.atom c1) (.atom c2))))))) _ _ at hO'
      rw [← indExtOrFormula_pair_eq c1 a1 b1, ← indExtOrFormula_pair_eq c2 a2 b2] at hO'
      have hF := (((hO'.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hv1 := (indExt_vars_sub [] c1 [(a1, true), (b1, true)] (by simp) hc1
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact heA1.var_in_allVars
            · exact heB1.var_in_allVars)).2
      have hv2 := (indExt_vars_sub [] c2 [(a2, true), (b2, true)] (by simp) hc2
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact heA2.var_in_allVars
            · exact heB2.var_in_allVars)).2
      obtain ⟨L₄, hgC, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₃)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hgB.subset hiA
          · exact hiB
          · exact (hgA.trans hgB).subset (hsub1 hm1)
          · exact (hgA.trans hgB).subset hm2)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hCimp_vars a1 a2 heA1.var_in_allVars heA2.var_in_allVars
          · exact hCimp_vars b1 b2 heB1.var_in_allVars heB2.var_in_allVars
          · exact hv1
          · exact hv2)
        (hCimp_vars c1 c2 (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₄, ((hgA.trans hgB).trans hgC).mono ?_ ?_, hm⟩
      · simp only [QBF.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
        have h1 : nO + 8 ≤ c * B_f.size :=
          (by dsimp only [c]; omega : nO + 8 ≤ c).trans (Nat.le_mul_of_pos_right c hBsz)
        omega
      · simp only [propSize_atom, propSize_imp, propSize_propIff, indExtOrFormula_eq_imp,
        List.map_nil,
          List.map_cons, propConj_nil, propDisj_nil, propDisj_cons, litToProp_true, propSize_or,
          propSize_falsum, propSize_bot, hCsz]
        dsimp only [B]; omega
  | @all y A a1 ay1 any1 c1 hy he1 hay1 hany1 hc1 day1 dany1 _ hp1 hn1 hcdef1 ih =>
    intro Lcur0 c2 hsub1 h2 hdisj
    simp only [qbfBoundVars_all, Finset.disjoint_insert_left] at hdisj
    have hy_not_in : y ∉ insert x (pfx1.depSet b) := hdisj.1
    have hyx : y ≠ x := fun h => hy_not_in (Finset.mem_insert.2 (Or.inl h))
    have hy_not_db : y ∉ pfx1.depSet b := fun h => hy_not_in (Finset.mem_insert.2 (Or.inr h))
    simp only [qbfSubst_all, hyx, ↓reduceIte] at h2
    cases h2 with
    | @all _ _ a2 ay2 any2 _ _ he2 hay2 hany2 hc2 day2 dany2 _ hp2 hn2 hcdef2 =>
      obtain ⟨L₂, hgA, hiA⟩ := ih hsub1 he2 hdisj.2
      obtain ⟨L₃, hgP, hiP⟩ := hqbranch y true a1 a2 ay1 ay2 L₂ hy hyx hy_not_db
        he1.var_in_allVars he2.var_in_allVars hay1 hay2 (by rw [day1]; simp) (by rw [day2]; simp)
        hiA (hgA.subset (hsub1 hp1)) (hgA.subset hp2)
      obtain ⟨L₄, hgN, hiN⟩ := hqbranch y false a1 a2 any1 any2 L₃ hy hyx hy_not_db
        he1.var_in_allVars he2.var_in_allVars hany1 hany2 (by rw [dany1]; simp)
        (by rw [dany2]; simp) (hgP.subset hiA) (hgP.subset (hgA.subset (hsub1 hn1)))
        (hgP.subset (hgA.subset hn2))
      let Γ := [.imp C (propIff (.atom any1) (.atom any2)),
        .imp C (propIff (.atom ay1) (.atom ay2)),
        indExtAndFormula [] c1 [(any1, true), (ay1, true)],
        indExtAndFormula [] c2 [(any2, true), (ay2, true)]]
      have hA' := hA Γ C (.atom any1) (.atom any2) (.atom ay1) (.atom ay2) (.atom c1) (.atom c2) 8
        (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega)
      change FregeBounded Γ (.imp (.imp C (propIff (.atom any1) (.atom any2)))
        (.imp (.imp C (propIff (.atom ay1) (.atom ay2)))
          (.imp (.imp Proposition.verum
            (propIff (.atom c1) (.and (.atom any1) (.and (.atom ay1) Proposition.verum))))
            (.imp (.imp Proposition.verum
              (propIff (.atom c2) (.and (.atom any2) (.and (.atom ay2) Proposition.verum))))
              (.imp C (propIff (.atom c1) (.atom c2))))))) _ _ at hA'
      rw [← indExtAndFormula_pair_eq c1 any1 ay1, ← indExtAndFormula_pair_eq c2 any2 ay2] at hA'
      have hF := (((hA'.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hv1 := (indExt_vars_sub [] c1 [(any1, true), (ay1, true)] (by simp) hc1
        (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_union_right _ hany1
            · exact Finset.mem_union_right _ hay1)).1
      have hv2 := (indExt_vars_sub [] c2 [(any2, true), (ay2, true)] (by simp) hc2
        (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_union_right _ hany2
            · exact Finset.mem_union_right _ hay2)).1
      obtain ⟨L₅, hgC, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₄)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hiN
          · exact hgN.subset hiP
          · exact ((hgA.trans hgP).trans hgN).subset (hsub1 hcdef1)
          · exact ((hgA.trans hgP).trans hgN).subset hcdef2)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hCimp_vars any1 any2 (Finset.mem_union_right _ hany1)
              (Finset.mem_union_right _ hany2)
          · exact hCimp_vars ay1 ay2 (Finset.mem_union_right _ hay1)
              (Finset.mem_union_right _ hay2)
          · exact hv1
          · exact hv2)
        (hCimp_vars c1 c2 (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₅, (((hgA.trans hgP).trans hgN).trans hgC).mono ?_ ?_, hm⟩
      · simp only [QBF.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
        have h1 : 2 * (nQ + 2 * kRed + 12) + (nA + 8) ≤ c * B_f.size :=
          (by dsimp only [c]; omega : 2 * (nQ + 2 * kRed + 12) + (nA + 8) ≤ c).trans
            (Nat.le_mul_of_pos_right c hBsz)
        omega
      · simp only [propSize_atom, propSize_imp, propSize_propIff, indExtAndFormula_eq_imp,
        List.map_nil,
          List.map_cons, propConj_nil, propConj_cons, litToProp_true, propSize_and,
          propSize_bot, hCsz]
        dsimp only [B]; omega
  | @ex y A a1 ay1 any1 c1 hy he1 hay1 hany1 hc1 day1 dany1 _ hp1 hn1 hcdef1 ih =>
    intro Lcur0 c2 hsub1 h2 hdisj
    simp only [qbfBoundVars_ex, Finset.disjoint_insert_left] at hdisj
    have hy_not_in : y ∉ insert x (pfx1.depSet b) := hdisj.1
    have hyx : y ≠ x := fun h => hy_not_in (Finset.mem_insert.2 (Or.inl h))
    have hy_not_db : y ∉ pfx1.depSet b := fun h => hy_not_in (Finset.mem_insert.2 (Or.inr h))
    simp only [qbfSubst_ex, hyx, ↓reduceIte] at h2
    cases h2 with
    | @ex _ _ a2 ay2 any2 _ _ he2 hay2 hany2 hc2 day2 dany2 _ hp2 hn2 hcdef2 =>
      obtain ⟨L₂, hgA, hiA⟩ := ih hsub1 he2 hdisj.2
      obtain ⟨L₃, hgP, hiP⟩ := hqbranch y true a1 a2 ay1 ay2 L₂ hy hyx hy_not_db
        he1.var_in_allVars he2.var_in_allVars hay1 hay2 (by rw [day1]; simp) (by rw [day2]; simp)
        hiA (hgA.subset (hsub1 hp1)) (hgA.subset hp2)
      obtain ⟨L₄, hgN, hiN⟩ := hqbranch y false a1 a2 any1 any2 L₃ hy hyx hy_not_db
        he1.var_in_allVars he2.var_in_allVars hany1 hany2 (by rw [dany1]; simp)
        (by rw [dany2]; simp) (hgP.subset hiA) (hgP.subset (hgA.subset (hsub1 hn1)))
        (hgP.subset (hgA.subset hn2))
      let Γ := [.imp C (propIff (.atom any1) (.atom any2)),
        .imp C (propIff (.atom ay1) (.atom ay2)),
        indExtOrFormula [] c1 [(any1, true), (ay1, true)],
        indExtOrFormula [] c2 [(any2, true), (ay2, true)]]
      have hO' := hO Γ C (.atom any1) (.atom any2) (.atom ay1) (.atom ay2) (.atom c1) (.atom c2) 8
        (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega)
      change FregeBounded Γ (.imp (.imp C (propIff (.atom any1) (.atom any2)))
        (.imp (.imp C (propIff (.atom ay1) (.atom ay2)))
          (.imp (.imp Proposition.verum
            (propIff (.atom c1) (.or (.atom any1) (.or (.atom ay1) .falsum))))
            (.imp (.imp Proposition.verum
              (propIff (.atom c2) (.or (.atom any2) (.or (.atom ay2) .falsum))))
              (.imp C (propIff (.atom c1) (.atom c2))))))) _ _ at hO'
      rw [← indExtOrFormula_pair_eq c1 any1 ay1, ← indExtOrFormula_pair_eq c2 any2 ay2] at hO'
      have hF := (((hO'.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hv1 := (indExt_vars_sub [] c1 [(any1, true), (ay1, true)] (by simp) hc1
        (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_union_right _ hany1
            · exact Finset.mem_union_right _ hay1)).2
      have hv2 := (indExt_vars_sub [] c2 [(any2, true), (ay2, true)] (by simp) hc2
        (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_union_right _ hany2
            · exact Finset.mem_union_right _ hay2)).2
      obtain ⟨L₅, hgC, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₄)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hiN
          · exact hgN.subset hiP
          · exact ((hgA.trans hgP).trans hgN).subset (hsub1 hcdef1)
          · exact ((hgA.trans hgP).trans hgN).subset hcdef2)
        (fun δ hδ => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hCimp_vars any1 any2 (Finset.mem_union_right _ hany1)
              (Finset.mem_union_right _ hany2)
          · exact hCimp_vars ay1 ay2 (Finset.mem_union_right _ hay1)
              (Finset.mem_union_right _ hay2)
          · exact hv1
          · exact hv2)
        (hCimp_vars c1 c2 (Finset.mem_union_right _ hc1) (Finset.mem_union_right _ hc2)) hF
      refine ⟨L₅, (((hgA.trans hgP).trans hgN).trans hgC).mono ?_ ?_, hm⟩
      · simp only [QBF.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
        have h1 : 2 * (nQ + 2 * kRed + 12) + (nO + 8) ≤ c * B_f.size :=
          (by dsimp only [c]; omega : 2 * (nQ + 2 * kRed + 12) + (nO + 8) ≤ c).trans
            (Nat.le_mul_of_pos_right c hBsz)
        omega
      · simp only [propSize_atom, propSize_imp, propSize_propIff, indExtOrFormula_eq_imp,
        List.map_nil,
          List.map_cons, propConj_nil, propDisj_nil, propDisj_cons, litToProp_true, propSize_or,
          propSize_falsum, propSize_bot, hCsz]
        dsimp only [B]; omega

end Papers.arxiv_2505_20069
