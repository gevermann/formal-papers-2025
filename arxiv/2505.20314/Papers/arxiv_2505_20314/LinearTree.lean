module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20314.Readback

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Structural Linear Tree Nets and Uniqueness up to Isomorphism (`arXiv:2505.20314`)

This module defines the structural inductive characterization `LinearTree` / `LinearRootedNet` of
canonical $\Delta L$-nets, proves their uniqueness up to `NetIso`, verifies that `translateTerm .L`
satisfies `LinearRootedNet`, and establishes the equivalence between `Term.FullBeta` and de Bruijn
`DirectBeta` for locally closed terms.

## Main definitions

- `dbShift`, `dbSubst`, `DirectBeta`: de Bruijn substitution and direct $\beta$-step.
- `LinearTree`, `LinearRootedNet`: structural characterization of canonical $\Delta L$-nets.

## Main results

- `fullBeta_of_directBeta`, `directBeta_of_fullBeta`.
- `netIso_of_linearRootedNet`, `linearRootedNet_translateTerm_L`,
  `toNetQ_eq_phiQ_of_linearRootedNet`.
- `applySpec_annSpec_symm`, `linearTree_activePair_or_top`.
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### De Bruijn Substitution and Direct $\beta$-Reduction Equivalence -/

/-- De Bruijn index shift by `+1` above cutoff `c`. -/
@[expose] def dbShift {Var : Type u} (c : ℕ) : Term Var → Term Var
  | .bvar i => if c ≤ i then .bvar (i + 1) else .bvar i
  | .fvar x => .fvar x
  | .app l r => .app (dbShift c l) (dbShift c r)
  | .abs body => .abs (dbShift (c + 1) body)

/-- Capture-avoiding de Bruijn substitution of `arg` for bound variable `k`. -/
@[expose] def dbSubst {Var : Type u} (k : ℕ) (arg : Term Var) : Term Var → Term Var
  | .bvar i => if i = k then arg else if k < i then .bvar (i - 1) else .bvar i
  | .fvar x => .fvar x
  | .app l r => .app (dbSubst k arg l) (dbSubst k arg r)
  | .abs body => .abs (dbSubst (k + 1) (dbShift 0 arg) body)

/-- Structural full $\beta$-step using de Bruijn substitution, equivalent to `Term.FullBeta` on
locally closed terms. -/
inductive DirectBeta {Var : Type u} : Term Var → Term Var → Prop
  | beta (body arg : Term Var) : DirectBeta (.app (.abs body) arg) (dbSubst 0 arg body)
  | appL {l l' r : Term Var} : DirectBeta l l' → DirectBeta (.app l r) (.app l' r)
  | appR {l r r' : Term Var} : DirectBeta r r' → DirectBeta (.app l r) (.app l r')
  | abs {body body' : Term Var} : DirectBeta body body' → DirectBeta (.abs body) (.abs body')

private theorem dbShift_eq_self_of_lcAt {Var : Type u} :
    ∀ {t : Term Var} {c : ℕ}, Term.LcAt c t = true → dbShift c t = t
  | .bvar i, c, h => by
    simp only [term_lcAt_bvar, decide_eq_true_eq] at h
    simp [dbShift, Nat.not_le.2 h]
  | .fvar _, _, _ => rfl
  | .app l r, c, h => by
    simp only [term_lcAt_app, Bool.and_eq_true] at h
    simp [dbShift, dbShift_eq_self_of_lcAt h.1, dbShift_eq_self_of_lcAt h.2]
  | .abs b, c, h => by
    simp only [term_lcAt_abs] at h
    simp [dbShift, dbShift_eq_self_of_lcAt h]

private theorem dbSubst_eq_openRec {Var : Type u} :
    ∀ {body arg : Term Var} {k : ℕ},
      Term.LcAt 0 arg = true → Term.LcAt (k + 1) body = true →
      dbSubst k arg body = body⟦k ↝ arg⟧
  | .bvar i, arg, k, _, hlc => by
    simp only [term_lcAt_bvar, decide_eq_true_eq] at hlc
    simp only [dbSubst, Term.openRec_bvar]
    by_cases hik : i = k
    · subst hik; simp
    · have hnot : ¬ k < i := by omega
      have hne : k ≠ i := fun h ↦ hik h.symm
      simp [hik, hnot, hne]
  | .fvar _, _, _, _, _ => rfl
  | .app l r, arg, k, harg, hlc => by
    simp only [term_lcAt_app, Bool.and_eq_true] at hlc
    simp [dbSubst, Term.openRec_app, dbSubst_eq_openRec harg hlc.1, dbSubst_eq_openRec harg hlc.2]
  | .abs b, arg, k, harg, hlc => by
    simp only [term_lcAt_abs] at hlc
    simp only [dbSubst, Term.openRec_abs]
    rw [dbShift_eq_self_of_lcAt harg, dbSubst_eq_openRec harg hlc]

private theorem dbShift_openRec_fvar {Var : Type u} (x : Var) :
    ∀ (t : Term Var) (c d : ℕ), c ≤ d →
      (dbShift c t)⟦d + 1 ↝ Term.fvar x⟧ = dbShift c (t⟦d ↝ Term.fvar x⟧)
  | .bvar i, c, d, hcd => by
    simp only [dbShift]
    split_ifs with hci
    · simp only [Term.openRec_bvar]
      by_cases hid : d = i
      · subst hid; simp [dbShift]
      · simp [hid, dbShift, hci]
    · simp only [Term.openRec_bvar]
      have hne1 : d ≠ i := by omega
      have hne2 : d + 1 ≠ i := by omega
      simp [hne1, hne2, dbShift, hci]
  | .fvar _, _, _, _ => rfl
  | .app l r, c, d, hcd => by
    simp [dbShift, Term.openRec_app, dbShift_openRec_fvar x l c d hcd,
      dbShift_openRec_fvar x r c d hcd]
  | .abs b, c, d, hcd => by
    simp [dbShift, Term.openRec_abs, dbShift_openRec_fvar x b (c + 1) (d + 1) (by omega)]

private theorem dbSubst_openRec_fvar {Var : Type u} (x : Var) :
    ∀ (body arg : Term Var) (k d : ℕ), k ≤ d →
      (dbSubst k arg body)⟦d ↝ Term.fvar x⟧ =
        dbSubst k (arg⟦d ↝ Term.fvar x⟧) (body⟦d + 1 ↝ Term.fvar x⟧)
  | .bvar i, arg, k, d, hkd => by
    simp only [dbSubst]
    by_cases hik : i = k
    · subst hik
      have hne : d + 1 ≠ i := by omega
      simp [Term.openRec_bvar, hne, dbSubst]
    · by_cases hlt : k < i
      · simp only [hik, hlt, ↓reduceIte, Term.openRec_bvar]
        by_cases hid : d + 1 = i
        · subst hid
          simp [dbSubst]
        · have hne' : d ≠ i - 1 := by omega
          simp [hid, hne', dbSubst, hik, hlt]
      · have hne1 : d ≠ i := by omega
        have hne2 : d + 1 ≠ i := by omega
        simp [hik, hlt, Term.openRec_bvar, hne1, hne2, dbSubst]
  | .fvar _, _, _, _, _ => rfl
  | .app l r, arg, k, d, hkd => by
    simp [dbSubst, Term.openRec_app, dbSubst_openRec_fvar x l arg k d hkd,
      dbSubst_openRec_fvar x r arg k d hkd]
  | .abs b, arg, k, d, hkd => by
    simp only [dbSubst, Term.openRec_abs]
    rw [dbSubst_openRec_fvar x b (dbShift 0 arg) (k + 1) (d + 1) (by omega),
      dbShift_openRec_fvar x arg 0 d (Nat.zero_le d)]

private theorem dbShift_closeRec {Var : Type u} [DecidableEq Var] (x : Var) :
    ∀ (t : Term Var) (c d : ℕ), c ≤ d →
      (dbShift c t)⟦d + 1 ↜ x⟧ = dbShift c (t⟦d ↜ x⟧)
  | .bvar i, c, d, _ => by
    simp only [dbShift]
    split_ifs with hci <;> simp [Term.closeRec_bvar, dbShift, hci]
  | .fvar y, c, d, hcd => by simp only [dbShift, Term.closeRec_fvar]; split_ifs <;> simp [dbShift,
    hcd]
  | .app l r, c, d, hcd => by
    simp [dbShift, Term.closeRec_app, dbShift_closeRec x l c d hcd, dbShift_closeRec x r c d hcd]
  | .abs b, c, d, hcd => by
    simp [dbShift, Term.closeRec_abs, dbShift_closeRec x b (c + 1) (d + 1) (by omega)]

private theorem dbSubst_closeRec {Var : Type u} [DecidableEq Var] (x : Var) :
    ∀ (body arg : Term Var) (k d : ℕ), k ≤ d →
      (dbSubst k arg body)⟦d ↜ x⟧ = dbSubst k (arg⟦d ↜ x⟧) (body⟦d + 1 ↜ x⟧)
  | .bvar i, arg, k, d, _ => by
    simp only [dbSubst]
    by_cases hik : i = k
    · subst hik; simp [Term.closeRec_bvar, dbSubst]
    · by_cases hlt : k < i <;> simp [hik, hlt, Term.closeRec_bvar, dbSubst]
  | .fvar y, arg, k, d, hkd => by
    simp only [dbSubst, Term.closeRec_fvar]
    split_ifs with hxy
    · have h1 : d + 1 ≠ k := by omega
      have h2 : k < d + 1 := by omega
      simp [dbSubst, h1, h2]
    · simp [dbSubst]
  | .app l r, arg, k, d, hkd => by
    simp [dbSubst, Term.closeRec_app, dbSubst_closeRec x l arg k d hkd,
      dbSubst_closeRec x r arg k d hkd]
  | .abs b, arg, k, d, hkd => by
    simp only [dbSubst, Term.closeRec_abs]
    rw [dbSubst_closeRec x b (dbShift 0 arg) (k + 1) (d + 1) (by omega),
      dbShift_closeRec x arg 0 d (Nat.zero_le d)]

/-- Shifting above `c` eliminates occurrences of bound variable `c`. -/
theorem countBVar_dbShift_eq {Var : Type u} :
    ∀ (t : Term Var) (c : ℕ), countBVar c (dbShift c t) = 0
  | .bvar i, c => by
    simp only [dbShift]
    split_ifs with hci
    · simp only [countBVar_bvar, ite_eq_right_iff]; omega
    · simp only [countBVar_bvar, ite_eq_right_iff]; omega
  | .fvar _, _ => rfl
  | .app l r, c => by simp [dbShift, countBVar_dbShift_eq l c, countBVar_dbShift_eq r c]
  | .abs b, c => countBVar_dbShift_eq b (c + 1)

private theorem countBVar_dbShift_ge {Var : Type u} :
    ∀ (t : Term Var) (c m : ℕ), c ≤ m → countBVar (m + 1) (dbShift c t) = countBVar m t
  | .bvar i, c, m, hcm => by
    simp only [dbShift]
    split_ifs with hci
    · simp only [countBVar_bvar]
      by_cases him : i = m
      · subst him; simp
      · simp [him]
    · simp only [countBVar_bvar]
      have h1 : i ≠ m + 1 := by omega
      have h2 : i ≠ m := by omega
      simp [h1, h2]
  | .fvar _, _, _, _ => rfl
  | .app l r, c, m, hcm => by
    simp [dbShift, countBVar_dbShift_ge l c m hcm, countBVar_dbShift_ge r c m hcm]
  | .abs b, c, m, hcm => countBVar_dbShift_ge b (c + 1) (m + 1) (by omega)

/-- Occurrence count of a bound variable `j < k` after de Bruijn substitution at `k`. -/
theorem countBVar_dbSubst_lt {Var : Type u} :
    ∀ (body arg : Term Var) (k j : ℕ), j < k →
      countBVar j (dbSubst k arg body) =
        countBVar j body + countBVar k body * countBVar j arg
  | .bvar i, arg, k, j, hjk => by
    simp only [dbSubst]
    by_cases hik : i = k
    · subst hik
      have hne : i ≠ j := by omega
      simp [hne]
    · by_cases hlt : k < i
      · have h1 : i - 1 ≠ j := by omega
        have h2 : i ≠ j := by omega
        simp [hik, hlt, h1, h2]
      · simp [hik, hlt]
  | .fvar _, _, _, _, _ => by simp [dbSubst]
  | .app l r, arg, k, j, hjk => by
    simp only [dbSubst, countBVar_app, countBVar_dbSubst_lt l arg k j hjk,
      countBVar_dbSubst_lt r arg k j hjk]
    ring
  | .abs b, arg, k, j, hjk => by
    simp only [dbSubst, countBVar_abs, countBVar_dbSubst_lt b (dbShift 0 arg) (k + 1) (j + 1)
      (by omega), countBVar_dbShift_ge arg 0 j (Nat.zero_le j)]

/-- Every `DirectBeta` step on a linear term preserves every bound-variable occurrence count. -/
theorem countBVar_directBeta {Var : Type u} {u v : Term Var} (h : DirectBeta u v) :
    ∀ k, IsCalculusTerm .L u → countBVar k v = countBVar k u := by
  induction h with
  | beta body arg =>
    intro k ⟨⟨hcnt0, _⟩, _⟩
    have hge : ∀ (b a : Term Var) (m j : ℕ), m ≤ j →
        countBVar j (dbSubst m a b) = countBVar (j + 1) b + countBVar m b * countBVar j a := by
      intro b
      induction b with
      | bvar i =>
        intro a m j hmj
        simp only [dbSubst]
        by_cases him : i = m
        · subst him
          have h1 : i ≠ j + 1 := by omega
          simp [h1]
        · by_cases hlt : m < i
          · simp only [him, hlt, ↓reduceIte, countBVar_bvar]
            by_cases hj : i - 1 = j
            · have h3 : i = j + 1 := by omega
              simp [h3]
            · have h3 : i ≠ j + 1 := by omega
              simp [hj, h3]
          · have h1 : i ≠ j := by omega
            have h2 : i ≠ j + 1 := by omega
            simp [him, hlt, h1, h2]
      | fvar _ => intro _ _ _ _; simp [dbSubst]
      | app l r ihl ihr =>
        intro a m j hmj
        simp only [dbSubst, countBVar_app, ihl a m j hmj, ihr a m j hmj]; ring
      | abs b ih =>
        intro a m j hmj
        simp only [dbSubst, countBVar_abs, ih (dbShift 0 a) (m + 1) (j + 1) (by omega),
          countBVar_dbShift_ge a 0 j (Nat.zero_le j)]
    simp only [countBVar_app, countBVar_abs, hge body arg 0 k (Nat.zero_le k)]
    rw [hcnt0, one_mul]
  | appL _ ih => intro k ⟨hl, _⟩; simp [ih k hl]
  | appR _ ih => intro k ⟨_, hr⟩; simp [ih k hr]
  | abs _ ih => intro k ⟨_, hb⟩; exact ih (k + 1) hb

private theorem directBeta_openRec_fvar {Var : Type u} {u v : Term Var} (x : Var) (d : ℕ)
    (h : DirectBeta u v) : DirectBeta (u⟦d ↝ Term.fvar x⟧) (v⟦d ↝ Term.fvar x⟧) := by
  induction h generalizing d with
  | beta body arg =>
    simp only [Term.openRec_app, Term.openRec_abs]
    rw [dbSubst_openRec_fvar x body arg 0 d (Nat.zero_le d)]
    exact DirectBeta.beta _ _
  | appL _ ih => exact DirectBeta.appL (ih d)
  | appR _ ih => exact DirectBeta.appR (ih d)
  | abs _ ih => exact DirectBeta.abs (ih (d + 1))

private theorem directBeta_closeRec {Var : Type u} [DecidableEq Var] {u v : Term Var}
    (x : Var) (d : ℕ) (h : DirectBeta u v) : DirectBeta (u⟦d ↜ x⟧) (v⟦d ↜ x⟧) := by
  induction h generalizing d with
  | beta body arg =>
    simp only [Term.closeRec_app, Term.closeRec_abs]
    rw [dbSubst_closeRec x body arg 0 d (Nat.zero_le d)]
    exact DirectBeta.beta _ _
  | appL _ ih => exact DirectBeta.appL (ih d)
  | appR _ ih => exact DirectBeta.appR (ih d)
  | abs _ ih => exact DirectBeta.abs (ih (d + 1))

/-- Every `DirectBeta` step on a locally closed term is a `Term.FullBeta` step. -/
theorem fullBeta_of_directBeta {Var : Type u} [HasFresh Var] {u v : Term Var}
    (hlc : u.LC) (h : DirectBeta u v) : u ⭢βᶠ v := by
  induction hlc generalizing v with
  | fvar _ => cases h
  | @app l r hl hr ihl ihr =>
    cases h with
    | beta body =>
      have harg : Term.LcAt 0 r = true := (Term.lcAt_iff_LC r).2 hr
      have hbody : Term.LcAt 1 body = true := by
        simpa [term_lcAt_abs] using (Term.lcAt_iff_LC (.abs body)).2 hl
      rw [dbSubst_eq_openRec harg hbody]
      exact Term.Xi.base (Term.Beta.beta hl hr)
    | appL h' => exact Term.Xi.appR hr (ihl h')
    | appR h' => exact Term.Xi.appL hl (ihr h')
  | @abs L body _ ih =>
    cases h with
    | abs hsub =>
      refine Term.Xi.abs L fun x hx ↦ ?_
      exact ih x hx (directBeta_openRec_fvar x 0 hsub)

/-- Every `Term.FullBeta` step yields a `DirectBeta` step. -/
theorem directBeta_of_fullBeta {Var : Type u} [HasFresh Var] {u v : Term Var}
    (h : u ⭢βᶠ v) : DirectBeta u v := by
  classical
  induction h with
  | base hb =>
    cases hb with
    | @beta body arg hl hr =>
      have harg : Term.LcAt 0 arg = true := (Term.lcAt_iff_LC arg).2 hr
      have hbody : Term.LcAt 1 body = true := by
        simpa [term_lcAt_abs] using (Term.lcAt_iff_LC (.abs body)).2 hl
      rw [term_open_eq_openRec, ← dbSubst_eq_openRec harg hbody]
      exact DirectBeta.beta body arg
  | appL _ _ ih => exact DirectBeta.appR ih
  | appR _ _ ih => exact DirectBeta.appL ih
  | @abs body body' L _ ih =>
    obtain ⟨x, hx⟩ := fresh_exists (L ∪ body.fv ∪ body'.fv)
    simp only [Finset.mem_union, not_or] at hx
    have hdb : DirectBeta (body⟦0 ↝ Term.fvar x⟧) (body'⟦0 ↝ Term.fvar x⟧) := ih x hx.1.1
    have hcl := directBeta_closeRec x 0 hdb
    rw [← Term.open_close x body 0 hx.1.2, ← Term.open_close x body' 0 hx.2] at hcl
    exact DirectBeta.abs hcl

/-! ### Structural Characterization of Canonical $\Delta L$-Nets -/

/-- Structural embedding of a linear $\lambda L$-subterm `u` as a disjoint tree of nodes `V`
inside a `DeltaNet`, connected at consumer port `entry` with enclosing bound-variable ports
`env`. -/
inductive LinearTree {Var : Type u} (N : DeltaNet Var) :
    Finset ℕ → Port → List Port → Term Var → Prop
  | bvar {entry : Port} {env : List Port} {i : ℕ} {p : Port} :
      env[i]? = some p → N.mate entry = p →
      LinearTree N ∅ entry env (.bvar i)
  | fvar {entry : Port} {env : List Port} {x : Var} {v : ℕ} :
      v ∈ N.nodes → N.kind v = .fvar x → N.mate entry = (v, 0) →
      LinearTree N {v} entry env (.fvar x)
  | app {entry : Port} {env : List Port} {M Nterm : Term Var} {v : ℕ} {VM VN : Finset ℕ} :
      v ∈ N.nodes → N.kind v = .fan → N.mate entry = (v, 1) →
      v ∉ VM → v ∉ VN → Disjoint VM VN →
      LinearTree N VM (v, 0) env M → LinearTree N VN (v, 2) env Nterm →
      LinearTree N (insert v (VM ∪ VN)) entry env (.app M Nterm)
  | abs {entry : Port} {env : List Port} {body : Term Var} {v : ℕ} {VB : Finset ℕ} :
      v ∈ N.nodes → N.kind v = .fan → N.mate entry = (v, 0) →
      v ∉ VB → countBVar 0 body = 1 →
      LinearTree N VB (v, 1) ((v, 2) :: env) body →
      LinearTree N (insert v VB) entry env (.abs body)

/-- A concrete `DeltaNet` is a rooted linear tree net representing `u` if it has zero loops,
a root node `r` outside `V`, `N.nodes = insert r V`, and `LinearTree N V (r, 0) [] u`. -/
@[expose] def LinearRootedNet {Var : Type u} (N : DeltaNet Var) (u : Term Var) : Prop :=
  ∃ r V, r ∈ N.nodes ∧ N.kind r = .root ∧ r ∉ V ∧ N.nodes = insert r V ∧ N.loops = 0 ∧
    LinearTree N V (r, 0) [] u

/-- Every node of a `LinearTree` belongs to `N.nodes`. -/
theorem linearTree_subset_nodes {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {u : Term Var}
    (h : LinearTree N V entry env u) : V ⊆ N.nodes := by
  induction h with
  | bvar => exact Finset.empty_subset _
  | fvar hv => exact Finset.singleton_subset_iff.2 hv
  | app hv _ _ _ _ _ _ _ ihM ihN =>
    exact Finset.insert_subset_iff.2 ⟨hv, Finset.union_subset ihM ihN⟩
  | abs hv _ _ _ _ _ ihB =>
    exact Finset.insert_subset_iff.2 ⟨hv, ihB⟩

/-- Every term embedded by `LinearTree` satisfies the linear discipline `IsCalculusTerm .L`. -/
theorem linearTree_isCalculus_L {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {u : Term Var}
    (h : LinearTree N V entry env u) : IsCalculusTerm .L u := by
  induction h with
  | bvar => trivial
  | fvar => trivial
  | app _ _ _ _ _ _ _ _ ihM ihN => exact ⟨ihM, ihN⟩
  | abs _ _ _ _ hcnt _ ihB => exact ⟨hcnt, ihB⟩

/-- Every term embedded by `LinearTree` is locally closed at `env.length`. -/
theorem linearTree_lcAt {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {u : Term Var}
    (h : LinearTree N V entry env u) : Term.LcAt env.length u = true := by
  induction h with
  | @bvar _ env i p hget _ =>
    have hlt : i < env.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    simpa [term_lcAt_bvar] using hlt
  | fvar => rfl
  | app _ _ _ _ _ _ _ _ ihM ihN => simp [ihM, ihN]
  | abs _ _ _ _ _ _ ihB => simpa [term_lcAt_abs] using ihB

/-- Every node of a `LinearTree` lies in subsystem $\Delta_L$. -/
theorem linearTree_inSystem_L {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {u : Term Var}
    (h : LinearTree N V entry env u) : ∀ w ∈ V, InSystemKind .L (N.kind w) := by
  induction h with
  | bvar => intro _ h; cases h
  | fvar _ hk _ => intro w hw; rw [Finset.mem_singleton.1 hw, hk]; trivial
  | app _ hk _ _ _ _ _ _ ihM ihN =>
    intro w hw; simp only [Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with rfl | hM | hN
    · rw [hk]; trivial
    · exact ihM w hM
    · exact ihN w hN
  | abs _ hk _ _ _ _ ihB =>
    intro w hw; simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hB
    · rw [hk]; trivial
    · exact ihB w hB

/-- Locates the unique port wired to `env[k]` when bound variable `k` occurs once in `u`. -/
theorem linearTree_bvar_port {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {u : Term Var}
    (h : LinearTree N V entry env u) :
    ∀ {k : ℕ} {pk : Port}, countBVar k u = 1 → env[k]? = some pk →
      ∃ q : Port, (q = entry ∨ q.1 ∈ V) ∧ N.mate q = pk := by
  induction h with
  | @bvar entry env i p hget hm =>
    intro k pk hcnt hgetk
    have hik : i = k := by
      simp only [countBVar_bvar] at hcnt
      split_ifs at hcnt with heq
      exact heq
    subst hik; rw [hget] at hgetk; cases hgetk
    exact ⟨entry, Or.inl rfl, hm⟩
  | fvar => intro _ _ hcnt _; simp at hcnt
  | @app entry env M Nterm v VM VN _ _ _ _ _ _ _ _ ihM ihN =>
    intro k pk hcnt hgetk
    simp only [countBVar_app] at hcnt
    have hcases : (countBVar k M = 1 ∧ countBVar k Nterm = 0) ∨
        (countBVar k M = 0 ∧ countBVar k Nterm = 1) := by omega
    rcases hcases with ⟨h1, _⟩ | ⟨_, h2⟩
    · obtain ⟨q, hq, hmq⟩ := ihM h1 hgetk
      refine ⟨q, Or.inr ?_, hmq⟩
      rcases hq with rfl | hqM
      · exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hqM)
    · obtain ⟨q, hq, hmq⟩ := ihN h2 hgetk
      refine ⟨q, Or.inr ?_, hmq⟩
      rcases hq with rfl | hqN
      · exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hqN)
  | @abs entry env body v VB _ _ _ _ _ _ ihB =>
    intro k pk hcnt hgetk
    obtain ⟨q, hq, hmq⟩ := ihB (k := k + 1) (pk := pk) hcnt (by simpa using hgetk)
    refine ⟨q, Or.inr ?_, hmq⟩
    rcases hq with rfl | hqB
    · exact Finset.mem_insert_self v _
    · exact Finset.mem_insert_of_mem hqB

/-- The mate of `entry` in a `LinearTree` lies in `V` or in `env`. -/
theorem linearTree_top_mate {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {u : Term Var}
    (h : LinearTree N V entry env u) : (N.mate entry).1 ∈ V ∨ N.mate entry ∈ env := by
  cases h with
  | bvar hget hm => exact Or.inr (hm ▸ List.mem_of_getElem? hget)
  | fvar _ _ hm => exact Or.inl (by rw [hm]; exact Finset.mem_singleton_self _)
  | app _ _ hm _ _ _ _ _ => exact Or.inl (by rw [hm]; exact Finset.mem_insert_self _ _)
  | abs _ _ hm _ _ _ => exact Or.inl (by rw [hm]; exact Finset.mem_insert_self _ _)

/-- Every live port of a node in `V` connects to `entry`, another node in `V`, or `env`. -/
theorem linearTree_mate_mem {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {u : Term Var}
    (h : LinearTree N V entry env u) :
    ∀ {p : Port}, p.1 ∈ V → p.2 < (N.kind p.1).numPorts →
      N.mate p = entry ∨ (N.mate p).1 ∈ V ∨ N.mate p ∈ env := by
  induction h with
  | bvar => intro _ h _; cases h
  | @fvar entry env x v hv hk hm =>
    intro p hp hlt
    have hp1 : p.1 = v := Finset.mem_singleton.1 hp
    have hp2 : p.2 = 0 := by rw [hp1, hk] at hlt; simp at hlt; omega
    have hpeq : p = (v, 0) := Prod.ext hp1 hp2
    rw [hpeq, ← hm, N.mate_involutive]
    exact Or.inl rfl
  | @app entry env M Nterm v VM VN hv hk hm hvM hvN hdisj hM hN ihM ihN =>
    intro p hp hlt
    simp only [Finset.mem_insert, Finset.mem_union] at hp
    have hsubM : ∀ q : Port, (q = (v, 0) ∨ q.1 ∈ VM ∨ q ∈ env) →
        q = entry ∨ q.1 ∈ insert v (VM ∪ VN) ∨ q ∈ env := by
      rintro q (rfl | hqM | hqe)
      · exact Or.inr (Or.inl (Finset.mem_insert_self v _))
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hqM)))
      · exact Or.inr (Or.inr hqe)
    have hsubN : ∀ q : Port, (q = (v, 2) ∨ q.1 ∈ VN ∨ q ∈ env) →
        q = entry ∨ q.1 ∈ insert v (VM ∪ VN) ∨ q ∈ env := by
      rintro q (rfl | hqN | hqe)
      · exact Or.inr (Or.inl (Finset.mem_insert_self v _))
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ hqN)))
      · exact Or.inr (Or.inr hqe)
    rcases hp with hp1 | hpM | hpN
    · have hp2 : p.2 < 3 := by rw [hp1, hk] at hlt; exact hlt
      have hc : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
      rcases hc with h0 | h1 | h2
      · have hpeq : p = (v, 0) := Prod.ext hp1 h0
        rw [hpeq]
        rcases linearTree_top_mate hM with h1 | h2
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)))
        · exact Or.inr (Or.inr h2)
      · have hpeq : p = (v, 1) := Prod.ext hp1 h1
        rw [hpeq, ← hm, N.mate_involutive]; exact Or.inl rfl
      · have hpeq : p = (v, 2) := Prod.ext hp1 h2
        rw [hpeq]
        rcases linearTree_top_mate hN with h1 | h2
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1)))
        · exact Or.inr (Or.inr h2)
    · exact hsubM _ (ihM hpM hlt)
    · exact hsubN _ (ihN hpN hlt)
  | @abs entry env body v VB hv hk hm hvB hcnt hB ihB =>
    intro p hp hlt
    simp only [Finset.mem_insert] at hp
    rcases hp with hp1 | hpB
    · have hp2 : p.2 < 3 := by rw [hp1, hk] at hlt; exact hlt
      have hc : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
      rcases hc with h0 | h1 | h2
      · have hpeq : p = (v, 0) := Prod.ext hp1 h0
        rw [hpeq, ← hm, N.mate_involutive]; exact Or.inl rfl
      · have hpeq : p = (v, 1) := Prod.ext hp1 h1
        rw [hpeq]
        rcases linearTree_top_mate hB with h1 | h2
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h1))
        · simp only [List.mem_cons] at h2
          rcases h2 with h2 | he
          · rw [h2]; exact Or.inr (Or.inl (Finset.mem_insert_self v _))
          · exact Or.inr (Or.inr he)
      · obtain ⟨q, hq, hmq⟩ := linearTree_bvar_port hB hcnt rfl
        have hpeq : p = (v, 2) := Prod.ext hp1 h2
        rw [hpeq, ← hmq, N.mate_involutive]
        rcases hq with rfl | hqB
        · exact Or.inr (Or.inl (Finset.mem_insert_self v _))
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hqB))
    · rcases ihB hpB hlt with h1 | h2 | h3
      · rw [h1]; exact Or.inr (Or.inl (Finset.mem_insert_self v _))
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h2))
      · simp only [List.mem_cons] at h3
        rcases h3 with h3 | h3
        · rw [h3]; exact Or.inr (Or.inl (Finset.mem_insert_self v _))
        · exact Or.inr (Or.inr h3)

/-- Transfers a `LinearTree` to a net `N₂` agreeing on `V` and the entry wire, ignoring the mate
of the subtree's own top producer port. -/
theorem linearTree_reentry {Var : Type u} {N₁ N₂ : DeltaNet Var}
    {V : Finset ℕ} {e₁ e₂ : Port} {env : List Port} {u : Term Var}
    (h : LinearTree N₁ V e₁ env u)
    (hnodes : ∀ v ∈ V, v ∈ N₂.nodes)
    (hkind : ∀ v ∈ V, N₂.kind v = N₁.kind v)
    (hm_top : N₂.mate e₂ = N₁.mate e₁)
    (hm_inner : ∀ v ∈ V, ∀ j < (N₁.kind v).numPorts, (v, j) ≠ N₁.mate e₁ →
      N₂.mate (v, j) = N₁.mate (v, j)) :
    LinearTree N₂ V e₂ env u := by
  cases h with
  | bvar hget hm => exact LinearTree.bvar hget (hm_top.trans hm)
  | fvar _ hk hm =>
    exact LinearTree.fvar (hnodes _ (Finset.mem_singleton_self _))
      (by rw [hkind _ (Finset.mem_singleton_self _), hk]) (hm_top.trans hm)
  | @app _ _ M Nterm v VM VN _ hk hm hvM hvN hdisj hM hN =>
    have hv : v ∈ insert v (VM ∪ VN) := Finset.mem_insert_self v _
    refine LinearTree.app (hnodes v hv) (by rw [hkind v hv, hk]) (hm_top.trans hm)
      hvM hvN hdisj ?_ ?_
    · exact linearTree_reentry hM
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (hm_inner v hv 0 (by simp [hk]) (by rw [hm]; simp))
        (fun w hw j hj _ ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)) j hj
          (by rw [hm]; intro heq; have h1 : w = v := congrArg Prod.fst heq; exact hvM (h1 ▸ hw)))
    · exact linearTree_reentry hN
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (hm_inner v hv 2 (by simp [hk]) (by rw [hm]; simp))
        (fun w hw j hj _ ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)) j hj
          (by rw [hm]; intro heq; have h1 : w = v := congrArg Prod.fst heq; exact hvN (h1 ▸ hw)))
  | @abs _ _ body v VB _ hk hm hvB hcnt hB =>
    have hv : v ∈ insert v VB := Finset.mem_insert_self v _
    refine LinearTree.abs (hnodes v hv) (by rw [hkind v hv, hk]) (hm_top.trans hm) hvB hcnt ?_
    exact linearTree_reentry hB
      (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem hw))
      (fun w hw ↦ hkind w (Finset.mem_insert_of_mem hw))
      (hm_inner v hv 1 (by simp [hk]) (by rw [hm]; simp))
      (fun w hw j hj _ ↦ hm_inner w (Finset.mem_insert_of_mem hw) j hj
        (by rw [hm]; intro heq; have h1 : w = v := congrArg Prod.fst heq; exact hvB (h1 ▸ hw)))

/-- Weakening the bound-variable environment of a `LinearTree` corresponds to `dbShift`. -/
theorem linearTree_dbShift {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env_pre env_suf : List Port} {q : Port} {u : Term Var}
    (h : LinearTree N V entry (env_pre ++ env_suf) u) :
    LinearTree N V entry (env_pre ++ q :: env_suf) (dbShift env_pre.length u) := by
  generalize heq : env_pre ++ env_suf = env at h
  induction h generalizing env_pre with
  | @bvar entry env i p hget hm =>
    subst heq
    simp only [dbShift]
    split_ifs with hle
    · refine LinearTree.bvar (p := p) ?_ hm
      rw [List.getElem?_append_right (by omega),
        show i + 1 - env_pre.length = (i - env_pre.length) + 1 by omega,
        List.getElem?_cons_succ]
      simpa [List.getElem?_append_right hle] using hget
    · refine LinearTree.bvar (p := p) ?_ hm
      have hlt : i < env_pre.length := Nat.lt_of_not_le hle
      rw [List.getElem?_append_left hlt]
      simpa [List.getElem?_append_left hlt] using hget
  | fvar hv hk hm => exact LinearTree.fvar hv hk hm
  | app hv hk hm hvM hvN hdisj _ _ ihM ihN =>
    exact LinearTree.app hv hk hm hvM hvN hdisj (ihM heq) (ihN heq)
  | @abs _ _ body v VB hv hk hm hvB hcnt _ ihB =>
    have hcnt' : countBVar 0 (dbShift (env_pre.length + 1) body) = 1 := by
      have hlt : ∀ (t : Term Var) (c k : ℕ), k < c → countBVar k (dbShift c t) = countBVar k t := by
        intro t
        induction t with
        | bvar i =>
          intro c k hkc; simp only [dbShift, countBVar_bvar]
          by_cases hci : c ≤ i
          · have h1 : i + 1 ≠ k := by omega
            have h2 : i ≠ k := by omega
            simp [hci, h1, h2]
          · simp [hci]
        | fvar _ => intro _ _ _; rfl
        | app l r ihl ihr => intro c k hkc; simp [dbShift, ihl c k hkc, ihr c k hkc]
        | abs b ih => intro c k hkc; exact ih (c + 1) (k + 1) (by omega)
      rw [hlt _ _ 0 (Nat.zero_lt_succ _), hcnt]
    exact LinearTree.abs hv hk hm hvB hcnt'
      (ihB (env_pre := (_, 2) :: env_pre) (by simp [heq]))

private theorem linearTree_of_netIso {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂)
    {V : Finset ℕ} {entry : Port} {env : List Port} {u : Term Var}
    (h : LinearTree N₁ V entry env u) (hentry : N₁.livePort entry) :
    LinearTree N₂ (V.image e.toFun) (e.toFun entry.1, entry.2)
      (env.map fun p ↦ (e.toFun p.1, p.2)) u := by
  induction h with
  | @bvar entry env i p hget hm =>
    exact LinearTree.bvar (p := (e.toFun p.1, p.2)) (by simp [List.getElem?_map, hget])
      (by rw [e.map_mate entry hentry, hm])
  | @fvar entry env x v hv hk hm =>
    simp only [Finset.image_singleton]
    exact LinearTree.fvar (e.map_mem v hv) (by rw [e.map_kind v hv, hk])
      (by rw [e.map_mate entry hentry, hm])
  | @app entry env M Nterm v VM VN hv hk hm hvM hvN hdisj hM hN ihM ihN =>
    have hsubM := linearTree_subset_nodes hM
    have hsubN := linearTree_subset_nodes hN
    simp only [Finset.image_insert, Finset.image_union]
    refine LinearTree.app (e.map_mem v hv) (by rw [e.map_kind v hv, hk])
      (by rw [e.map_mate entry hentry, hm]) ?_ ?_ ?_
      (ihM ⟨hv, by simp [hk]⟩)
      (ihN ⟨hv, by simp [hk]⟩)
    · simp only [Finset.mem_image, not_exists, not_and]
      intro w hw heq; exact hvM (e.injOn (hsubM hw) hv heq ▸ hw)
    · simp only [Finset.mem_image, not_exists, not_and]
      intro w hw heq; exact hvN (e.injOn (hsubN hw) hv heq ▸ hw)
    · rw [Finset.disjoint_left]
      intro y hyM hyN
      rcases Finset.mem_image.1 hyM with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.1 hyN with ⟨w₂, hw₂, heq⟩
      exact Finset.disjoint_left.1 hdisj hw₁ (e.injOn (hsubN hw₂) (hsubM hw₁) heq ▸ hw₂)
  | @abs entry env body v VB hv hk hm hvB hcnt hB ihB =>
    have hsubB := linearTree_subset_nodes hB
    simp only [Finset.image_insert]
    refine LinearTree.abs (e.map_mem v hv) (by rw [e.map_kind v hv, hk])
      (by rw [e.map_mate entry hentry, hm]) ?_ hcnt
      (by simpa [List.map_cons] using ihB ⟨hv, by simp [hk]⟩)
    simp only [Finset.mem_image, not_exists, not_and]
    intro w hw heq; exact hvB (e.injOn (hsubB hw) hv heq ▸ hw)

/-- `LinearRootedNet` is preserved under net isomorphism. -/
theorem linearRootedNet_of_netIso {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂)
    {u : Term Var} (h : LinearRootedNet N₁ u) : LinearRootedNet N₂ u := by
  obtain ⟨r, V, hr, hkr, hrV, hnodes, hloops, htree⟩ := h
  have hsubV := linearTree_subset_nodes htree
  refine ⟨e.toFun r, V.image e.toFun, e.map_mem r hr, by rw [e.map_kind r hr, hkr], ?_, ?_,
    e.map_loops.symm.trans hloops, ?_⟩
  · simp only [Finset.mem_image, not_exists, not_and]
    intro w hw heq; exact hrV (e.injOn (hsubV hw) hr heq ▸ hw)
  · ext w
    simp only [Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hw
      have hi := e.inv_mem w hw
      rw [hnodes, Finset.mem_insert] at hi
      rcases hi with h1 | h2
      · exact Or.inl (by rw [← h1, e.right_inv w hw])
      · exact Or.inr ⟨e.invFun w, h2, e.right_inv w hw⟩
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact e.map_mem r hr
      · exact e.map_mem v (hsubV hv)
  · simpa using linearTree_of_netIso e htree ⟨hr, by simp [hkr]⟩

/-! ### Uniqueness of Canonical $\Delta L$-Nets up to Isomorphism -/

private theorem getElem?_eq_of_nodup {α : Type*} {xs : List α} (hnd : xs.Nodup)
    {i j : ℕ} {a : α} (hi : xs[i]? = some a) (hj : xs[j]? = some a) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x tl ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        simp only [List.getElem?_cons_succ] at hj
        subst hi; exact absurd (List.mem_of_getElem? hj) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        simp only [List.getElem?_cons_succ] at hi
        subst hj; exact absurd (List.mem_of_getElem? hi) hnd.1
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        exact congrArg Nat.succ (ih hnd.2 hi hj)

private theorem linearTree_bijection {Var : Type u} {N₁ N₂ : DeltaNet Var} :
    ∀ {V₁ V₂ : Finset ℕ} {e₁ e₂ : Port} {env₁ env₂ : List Port} {u : Term Var},
      LinearTree N₁ V₁ e₁ env₁ u → LinearTree N₂ V₂ e₂ env₂ u →
      env₁.length = env₂.length → env₁.Nodup → e₁.1 ∉ V₁ → e₁ ∉ env₁ →
      (∀ p ∈ env₁, p.1 ∉ V₁) →
      ∃ (f : ℕ → ℕ) (g : ℕ → ℕ),
        (∀ v ∈ V₁, f v ∈ V₂) ∧ (∀ w ∈ V₂, g w ∈ V₁) ∧
        (∀ v ∈ V₁, g (f v) = v) ∧ (∀ w ∈ V₂, f (g w) = w) ∧
        (∀ v ∈ V₁, N₂.kind (f v) = N₁.kind v) ∧
        ((N₁.mate e₁).1 ∈ V₁ → N₂.mate e₂ = (f (N₁.mate e₁).1, (N₁.mate e₁).2)) ∧
        (∀ v ∈ V₁, ∀ j < (N₁.kind v).numPorts,
          (N₁.mate (v, j) = e₁ → N₂.mate (f v, j) = e₂) ∧
          ((N₁.mate (v, j)).1 ∈ V₁ →
            N₂.mate (f v, j) = (f (N₁.mate (v, j)).1, (N₁.mate (v, j)).2))) ∧
        (∀ (k : ℕ) p₁ p₂, env₁[k]? = some p₁ → env₂[k]? = some p₂ →
          (N₁.mate e₁ = p₁ → N₂.mate e₂ = p₂) ∧
          (∀ v ∈ V₁, ∀ j < (N₁.kind v).numPorts,
            N₁.mate (v, j) = p₁ → N₂.mate (f v, j) = p₂)) := by
  intro V₁ V₂ e₁ e₂ env₁ env₂ u ht₁
  induction ht₁ generalizing V₂ e₂ env₂ with
  | @bvar e₁ env₁ i p₁ hget₁ hm₁ =>
    intro ht₂ _ hnd₁ _ _ _
    cases ht₂ with
    | @bvar _ _ _ p₂ hget₂ hm₂ =>
      refine ⟨id, id, fun _ h ↦ h, fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        ?_, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro h; cases h
      · intro _ h; cases h
      · intro k q₁ q₂ hq₁ hq₂
        refine ⟨fun hme ↦ ?_, fun _ h ↦ by cases h⟩
        rw [hm₁] at hme; subst hme
        have hki : k = i := getElem?_eq_of_nodup hnd₁ hq₁ hget₁
        subst hki; rw [hget₂] at hq₂; cases hq₂; exact hm₂
  | @fvar e₁ env₁ x v₁ hv₁ hk₁ hm₁ =>
    intro ht₂ _ _ he₁ he_nenv henv₁
    cases ht₂ with
    | @fvar _ _ _ v₂ hv₂ hk₂ hm₂ =>
      refine ⟨fun _ ↦ v₂, fun _ ↦ v₁,
        fun _ _ ↦ Finset.mem_singleton_self v₂, fun _ _ ↦ Finset.mem_singleton_self v₁,
        fun v hv ↦ (Finset.mem_singleton.1 hv).symm, fun w hw ↦ (Finset.mem_singleton.1 hw).symm,
        fun v hv ↦ by rw [Finset.mem_singleton.1 hv, hk₁, hk₂],
        fun _ ↦ by rw [hm₁, hm₂], ?_, ?_⟩
      · intro v hv j hj
        have hvv : v = v₁ := Finset.mem_singleton.1 hv; subst v
        have hj0 : j = 0 := by rw [hk₁] at hj; simp at hj; omega
        subst hj0
        have hm10 : N₁.mate (v₁, 0) = e₁ := by rw [← hm₁, N₁.mate_involutive]
        have hm20 : N₂.mate (v₂, 0) = e₂ := by rw [← hm₂, N₂.mate_involutive]
        exact ⟨fun _ ↦ hm20, fun hmem ↦ by rw [hm10] at hmem; exact absurd hmem he₁⟩
      · intro k p₁ p₂ hp₁ _
        refine ⟨fun hme ↦ ?_, fun v hv j hj hmv ↦ ?_⟩
        · rw [hm₁] at hme
          have hp1v : p₁.1 = v₁ := (congrArg Prod.fst hme).symm
          have hmem : p₁.1 ∈ ({v₁} : Finset ℕ) := by rw [hp1v]; exact Finset.mem_singleton_self v₁
          exact False.elim (henv₁ p₁ (List.mem_of_getElem? hp₁) hmem)
        · have hvv : v = v₁ := Finset.mem_singleton.1 hv; subst v
          have hj0 : j = 0 := by rw [hk₁] at hj; simp at hj; omega
          subst hj0
          have hm10 : N₁.mate (v₁, 0) = e₁ := by rw [← hm₁, N₁.mate_involutive]
          rw [hm10] at hmv; subst hmv
          exact absurd (List.mem_of_getElem? hp₁) he_nenv
  | @app e₁ env₁ M Nterm v₁ VM₁ VN₁ hv₁ hk₁ hm₁ hvM₁ hvN₁ hdisj₁ hM₁ hN₁ ihM ihN =>
    intro ht₂ hlen hnd₁ he₁ he_nenv henv₁
    cases ht₂ with
    | @app _ _ _ _ v₂ VM₂ VN₂ hv₂ hk₂ hm₂ hvM₂ hvN₂ hdisj₂ hM₂ hN₂ =>
      have hv₁_nenv : ∀ j : ℕ, (v₁, j) ∉ env₁ := fun j hmem ↦
        henv₁ (v₁, j) hmem (Finset.mem_insert_self v₁ _)
      obtain ⟨fM, gM, hMf, hMg, hMgf, hMfg, hMk, hMe, hMv, hMenv⟩ :=
        ihM hM₂ hlen hnd₁ hvM₁ (hv₁_nenv 0)
          (fun p hp hpM ↦ henv₁ p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
      obtain ⟨fN, gN, hNf, hNg, hNgf, hNfg, hNk, hNe, hNv, hNenv⟩ :=
        ihN hN₂ hlen hnd₁ hvN₁ (hv₁_nenv 2)
          (fun p hp hpN ↦ henv₁ p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
      classical
      let f : ℕ → ℕ := fun x ↦ if x = v₁ then v₂ else if x ∈ VM₁ then fM x else fN x
      let g : ℕ → ℕ := fun y ↦ if y = v₂ then v₁ else if y ∈ VM₂ then gM y else gN y
      have hf_v : f v₁ = v₂ := by simp [f]
      have hf_M : ∀ x ∈ VM₁, f x = fM x := fun x hx ↦ by
        have hne : x ≠ v₁ := fun h ↦ hvM₁ (h ▸ hx)
        simp [f, hne, hx]
      have hf_N : ∀ x ∈ VN₁, f x = fN x := fun x hx ↦ by
        have hne : x ≠ v₁ := fun h ↦ hvN₁ (h ▸ hx)
        have hnM : x ∉ VM₁ := Finset.disjoint_right.1 hdisj₁ hx
        simp [f, hne, hnM]
      have hg_v : g v₂ = v₁ := by simp [g]
      have hg_M : ∀ y ∈ VM₂, g y = gM y := fun y hy ↦ by
        have hne : y ≠ v₂ := fun h ↦ hvM₂ (h ▸ hy)
        simp [g, hne, hy]
      have hg_N : ∀ y ∈ VN₂, g y = gN y := fun y hy ↦ by
        have hne : y ≠ v₂ := fun h ↦ hvN₂ (h ▸ hy)
        have hnM : y ∉ VM₂ := Finset.disjoint_right.1 hdisj₂ hy
        simp [g, hne, hnM]
      refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_union] at hv ⊢
        rcases hv with rfl | hM | hN
        · exact Or.inl hf_v
        · rw [hf_M v hM]; exact Or.inr (Or.inl (hMf v hM))
        · rw [hf_N v hN]; exact Or.inr (Or.inr (hNf v hN))
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_union] at hw ⊢
        rcases hw with rfl | hM | hN
        · exact Or.inl hg_v
        · rw [hg_M w hM]; exact Or.inr (Or.inl (hMg w hM))
        · rw [hg_N w hN]; exact Or.inr (Or.inr (hNg w hN))
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hM | hN
        · rw [hf_v, hg_v]
        · rw [hf_M v hM, hg_M _ (hMf v hM), hMgf v hM]
        · rw [hf_N v hN, hg_N _ (hNf v hN), hNgf v hN]
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_union] at hw
        rcases hw with rfl | hM | hN
        · rw [hg_v, hf_v]
        · rw [hg_M w hM, hf_M _ (hMg w hM), hMfg w hM]
        · rw [hg_N w hN, hf_N _ (hNg w hN), hNfg w hN]
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hM | hN
        · rw [hf_v, hk₁, hk₂]
        · rw [hf_M v hM]; exact hMk v hM
        · rw [hf_N v hN]; exact hNk v hN
      · intro _; rw [hm₁, hm₂, hf_v]
      · intro v hv j hj
        simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with hvv | hM | hN
        · subst v; rw [hf_v]
          have hj3 : j < 3 := by rw [hk₁] at hj; exact hj
          have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hc with rfl | rfl | rfl
          · constructor
            · intro h0
              rcases linearTree_top_mate hM₁ with h1 | h2
              · rw [h0] at h1; exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1))
                  he₁
              · rw [h0] at h2; exact absurd h2 he_nenv
            · intro hmem
              rcases linearTree_top_mate hM₁ with h1 | h2
              · rw [hMe h1, hf_M _ h1]
              · exact absurd hmem (henv₁ _ h2)
          · have hm11 : N₁.mate (v₁, 1) = e₁ := by rw [← hm₁, N₁.mate_involutive]
            have hm21 : N₂.mate (v₂, 1) = e₂ := by rw [← hm₂, N₂.mate_involutive]
            exact ⟨fun _ ↦ hm21, fun hmem ↦ by rw [hm11] at hmem; exact absurd hmem he₁⟩
          · constructor
            · intro h2
              rcases linearTree_top_mate hN₁ with h1 | h2'
              · rw [h2] at h1; exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1))
                  he₁
              · rw [h2] at h2'; exact absurd h2' he_nenv
            · intro hmem
              rcases linearTree_top_mate hN₁ with h1 | h2
              · rw [hNe h1, hf_N _ h1]
              · exact absurd hmem (henv₁ _ h2)
        · rw [hf_M v hM]
          constructor
          · intro hm_e
            rcases linearTree_mate_mem hM₁ (p := (v, j)) hM hj with h0 | h1 | h2
            · rw [hm_e] at h0
              exact absurd ((congrArg Prod.fst h0).symm ▸ Finset.mem_insert_self v₁ _) he₁
            · rw [hm_e] at h1
              exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)) he₁
            · rw [hm_e] at h2; exact absurd h2 he_nenv
          · intro hmem
            rcases linearTree_mate_mem hM₁ (p := (v, j)) hM hj with h0 | h1 | h2
            · rw [h0, (hMv v hM j hj).1 h0, hf_v]
            · rw [(hMv v hM j hj).2 h1, hf_M _ h1]
            · exact absurd hmem (henv₁ _ h2)
        · rw [hf_N v hN]
          constructor
          · intro hm_e
            rcases linearTree_mate_mem hN₁ (p := (v, j)) hN hj with h0 | h1 | h2
            · rw [hm_e] at h0
              exact absurd ((congrArg Prod.fst h0).symm ▸ Finset.mem_insert_self v₁ _) he₁
            · rw [hm_e] at h1
              exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1)) he₁
            · rw [hm_e] at h2; exact absurd h2 he_nenv
          · intro hmem
            rcases linearTree_mate_mem hN₁ (p := (v, j)) hN hj with h0 | h1 | h2
            · rw [h0, (hNv v hN j hj).1 h0, hf_v]
            · rw [(hNv v hN j hj).2 h1, hf_N _ h1]
            · exact absurd hmem (henv₁ _ h2)
      · intro k p₁ p₂ hp₁ hp₂
        refine ⟨fun hme ↦ ?_, fun v hv j hj hmv ↦ ?_⟩
        · rw [hm₁] at hme
          have hp1v : p₁.1 = v₁ := (congrArg Prod.fst hme).symm
          have hmem : p₁.1 ∈ insert v₁ (VM₁ ∪ VN₁) := by
            rw [hp1v]; exact Finset.mem_insert_self v₁ _
          exact False.elim (henv₁ p₁ (List.mem_of_getElem? hp₁) hmem)
        · simp only [Finset.mem_insert, Finset.mem_union] at hv
          rcases hv with hvv | hM | hN
          · subst v; rw [hf_v]
            have hj3 : j < 3 := by rw [hk₁] at hj; exact hj
            have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases hc with rfl | rfl | rfl
            · exact (hMenv k p₁ p₂ hp₁ hp₂).1 hmv
            · have hm11 : N₁.mate (v₁, 1) = e₁ := by rw [← hm₁, N₁.mate_involutive]
              rw [hm11] at hmv; subst hmv
              exact absurd (List.mem_of_getElem? hp₁) he_nenv
            · exact (hNenv k p₁ p₂ hp₁ hp₂).1 hmv
          · rw [hf_M v hM]; exact (hMenv k p₁ p₂ hp₁ hp₂).2 v hM j hj hmv
          · rw [hf_N v hN]; exact (hNenv k p₁ p₂ hp₁ hp₂).2 v hN j hj hmv
  | @abs e₁ env₁ body v₁ VB₁ hv₁ hk₁ hm₁ hvB₁ hcnt hB₁ ihB =>
    intro ht₂ hlen hnd₁ he₁ he_nenv henv₁
    cases ht₂ with
    | @abs _ _ _ v₂ VB₂ hv₂ hk₂ hm₂ hvB₂ _ hB₂ =>
      have hv₁_nenv : ∀ j : ℕ, (v₁, j) ∉ env₁ := fun j hmem ↦
        henv₁ (v₁, j) hmem (Finset.mem_insert_self v₁ _)
      have hndB : ((v₁, 2) :: env₁).Nodup := List.nodup_cons.2 ⟨hv₁_nenv 2, hnd₁⟩
      obtain ⟨fB, gB, hBf, hBg, hBgf, hBfg, hBk, hBe, hBv, hBenv⟩ :=
        ihB hB₂ (by simp [hlen]) hndB hvB₁ (by simp [hv₁_nenv 1])
          (fun p hp hpB ↦ by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hpe
            · exact hvB₁ hpB
            · exact henv₁ p hpe (Finset.mem_insert_of_mem hpB))
      classical
      let f : ℕ → ℕ := fun x ↦ if x = v₁ then v₂ else fB x
      let g : ℕ → ℕ := fun y ↦ if y = v₂ then v₁ else gB y
      have hf_v : f v₁ = v₂ := by simp [f]
      have hf_B : ∀ x ∈ VB₁, f x = fB x := fun x hx ↦ by
        have hne : x ≠ v₁ := fun h ↦ hvB₁ (h ▸ hx)
        simp [f, hne]
      have hg_v : g v₂ = v₁ := by simp [g]
      have hg_B : ∀ y ∈ VB₂, g y = gB y := fun y hy ↦ by
        have hne : y ≠ v₂ := fun h ↦ hvB₂ (h ▸ hy)
        simp [g, hne]
      refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hB
        · exact Or.inl hf_v
        · rw [hf_B v hB]; exact Or.inr (hBf v hB)
      · intro w hw; simp only [Finset.mem_insert] at hw ⊢
        rcases hw with rfl | hB
        · exact Or.inl hg_v
        · rw [hg_B w hB]; exact Or.inr (hBg w hB)
      · intro v hv; simp only [Finset.mem_insert] at hv
        rcases hv with rfl | hB
        · rw [hf_v, hg_v]
        · rw [hf_B v hB, hg_B _ (hBf v hB), hBgf v hB]
      · intro w hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hB
        · rw [hg_v, hf_v]
        · rw [hg_B w hB, hf_B _ (hBg w hB), hBfg w hB]
      · intro v hv; simp only [Finset.mem_insert] at hv
        rcases hv with rfl | hB
        · rw [hf_v, hk₁, hk₂]
        · rw [hf_B v hB]; exact hBk v hB
      · intro _; rw [hm₁, hm₂, hf_v]
      · intro v hv j hj
        simp only [Finset.mem_insert] at hv
        rcases hv with hvv | hB
        · subst v; rw [hf_v]
          have hj3 : j < 3 := by rw [hk₁] at hj; exact hj
          have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hc with rfl | rfl | rfl
          · have hm10 : N₁.mate (v₁, 0) = e₁ := by rw [← hm₁, N₁.mate_involutive]
            have hm20 : N₂.mate (v₂, 0) = e₂ := by rw [← hm₂, N₂.mate_involutive]
            exact ⟨fun _ ↦ hm20, fun hmem ↦ by rw [hm10] at hmem; exact absurd hmem he₁⟩
          · constructor
            · intro h1
              rcases linearTree_top_mate hB₁ with hmB | hmE
              · rw [h1] at hmB; exact absurd (Finset.mem_insert_of_mem hmB) he₁
              · simp only [List.mem_cons] at hmE
                rcases hmE with hm2 | hme
                · rw [h1] at hm2
                  exact absurd ((congrArg Prod.fst hm2).symm ▸ Finset.mem_insert_self v₁ _) he₁
                · rw [h1] at hme; exact absurd hme he_nenv
            · intro hmem
              rcases linearTree_top_mate hB₁ with hmB | hmE
              · rw [hBe hmB, hf_B _ hmB]
              · simp only [List.mem_cons] at hmE
                rcases hmE with hm2 | hme
                · rw [hm2, (hBenv 0 (v₁, 2) (v₂, 2) rfl rfl).1 hm2, hf_v]
                · exact absurd hmem (henv₁ _ hme)
          · obtain ⟨q, hq, hmq⟩ := linearTree_bvar_port hB₁ hcnt rfl
            have hm12 : N₁.mate (v₁, 2) = q := by rw [← hmq, N₁.mate_involutive]
            constructor
            · intro hm_e
              rw [hm12] at hm_e; subst hm_e
              rcases hq with hq1 | hqB
              · exact absurd ((congrArg Prod.fst hq1).symm ▸ Finset.mem_insert_self v₁ _) he₁
              · exact absurd (Finset.mem_insert_of_mem hqB) he₁
            · intro _
              rw [hm12]
              rcases hq with rfl | hqB
              · have hm21 : N₂.mate (v₂, 1) = (v₂, 2) :=
                  (hBenv 0 (v₁, 2) (v₂, 2) rfl rfl).1 hmq
                rw [hf_v, ← hm21, N₂.mate_involutive]
              · have hqL : N₁.livePort q := by
                  have h2L : N₁.livePort (v₁, 2) := ⟨hv₁, by simp [hk₁]⟩
                  rw [← hm12]; exact N₁.mate_live _ h2L.1 h2L.2
                have hm2q : N₂.mate (fB q.1, q.2) = (v₂, 2) :=
                  (hBenv 0 (v₁, 2) (v₂, 2) rfl rfl).2 q.1 hqB q.2 hqL.2 hmq
                rw [hf_B _ hqB, ← hm2q, N₂.mate_involutive]
        · rw [hf_B v hB]
          constructor
          · intro hm_e
            rcases linearTree_mate_mem hB₁ (p := (v, j)) hB hj with h1 | h2 | h3
            · rw [hm_e] at h1
              exact absurd ((congrArg Prod.fst h1).symm ▸ Finset.mem_insert_self v₁ _) he₁
            · rw [hm_e] at h2; exact absurd (Finset.mem_insert_of_mem h2) he₁
            · simp only [List.mem_cons] at h3
              rcases h3 with h3 | h3
              · rw [hm_e] at h3
                exact absurd ((congrArg Prod.fst h3).symm ▸ Finset.mem_insert_self v₁ _) he₁
              · rw [hm_e] at h3; exact absurd h3 he_nenv
          · intro hmem
            rcases linearTree_mate_mem hB₁ (p := (v, j)) hB hj with h1 | h2 | h3
            · rw [h1, (hBv v hB j hj).1 h1, hf_v]
            · rw [(hBv v hB j hj).2 h2, hf_B _ h2]
            · simp only [List.mem_cons] at h3
              rcases h3 with h3 | h3
              · rw [h3, (hBenv 0 (v₁, 2) (v₂, 2) rfl rfl).2 v hB j hj h3, hf_v]
              · exact absurd hmem (henv₁ _ h3)
      · intro k p₁ p₂ hp₁ hp₂
        refine ⟨fun hme ↦ ?_, fun v hv j hj hmv ↦ ?_⟩
        · rw [hm₁] at hme
          have hp1v : p₁.1 = v₁ := (congrArg Prod.fst hme).symm
          have hmem : p₁.1 ∈ insert v₁ VB₁ := by
            rw [hp1v]; exact Finset.mem_insert_self v₁ _
          exact False.elim (henv₁ p₁ (List.mem_of_getElem? hp₁) hmem)
        · simp only [Finset.mem_insert] at hv
          rcases hv with hvv | hB
          · subst v; rw [hf_v]
            have hj3 : j < 3 := by rw [hk₁] at hj; exact hj
            have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases hc with rfl | rfl | rfl
            · have hm10 : N₁.mate (v₁, 0) = e₁ := by rw [← hm₁, N₁.mate_involutive]
              rw [hm10] at hmv; subst hmv
              exact absurd (List.mem_of_getElem? hp₁) he_nenv
            · exact (hBenv (k + 1) p₁ p₂ (by simpa using hp₁) (by simpa using hp₂)).1 hmv
            · obtain ⟨q, hq, hmq⟩ := linearTree_bvar_port hB₁ hcnt rfl
              have hm12 : N₁.mate (v₁, 2) = q := by rw [← hmq, N₁.mate_involutive]
              rw [hm12] at hmv; subst hmv
              rcases hq with rfl | hqB
              · exact absurd (List.mem_of_getElem? hp₁) (hv₁_nenv 1)
              · exact absurd (Finset.mem_insert_of_mem hqB) (henv₁ _ (List.mem_of_getElem? hp₁))
          · rw [hf_B v hB]
            exact (hBenv (k + 1) p₁ p₂ (by simpa using hp₁) (by simpa using hp₂)).2 v hB j hj hmv

/-- Any two rooted linear tree nets representing the same term are isomorphic (`NetIso`). -/
theorem netIso_of_linearRootedNet {Var : Type u} {N₁ N₂ : DeltaNet Var} {u : Term Var}
    (h₁ : LinearRootedNet N₁ u) (h₂ : LinearRootedNet N₂ u) : Nonempty (NetIso N₁ N₂) := by
  obtain ⟨r₁, V₁, hr₁, hkr₁, hrV₁, hnodes₁, hloops₁, ht₁⟩ := h₁
  obtain ⟨r₂, V₂, hr₂, hkr₂, hrV₂, hnodes₂, hloops₂, ht₂⟩ := h₂
  obtain ⟨f, g, hf, hg, hgf, hfg, hkind, hme, hmv, _⟩ :=
    linearTree_bijection ht₁ ht₂ rfl List.nodup_nil hrV₁ (by simp) (by simp)
  let F : ℕ → ℕ := fun v ↦ if v = r₁ then r₂ else f v
  let G : ℕ → ℕ := fun w ↦ if w = r₂ then r₁ else g w
  have hFr : F r₁ = r₂ := by simp [F]
  have hFV : ∀ v ∈ V₁, F v = f v := fun v hv ↦ by
    have hne : v ≠ r₁ := fun h ↦ hrV₁ (h ▸ hv)
    simp [F, hne]
  have hGr : G r₂ = r₁ := by simp [G]
  have hGV : ∀ w ∈ V₂, G w = g w := fun w hw ↦ by
    have hne : w ≠ r₂ := fun h ↦ hrV₂ (h ▸ hw)
    simp [G, hne]
  refine ⟨{
    toFun := F
    invFun := G
    map_mem := fun v hv ↦ by
      rw [hnodes₁, Finset.mem_insert] at hv
      rw [hnodes₂, Finset.mem_insert]
      rcases hv with rfl | hV
      · exact Or.inl hFr
      · rw [hFV v hV]; exact Or.inr (hf v hV)
    inv_mem := fun w hw ↦ by
      rw [hnodes₂, Finset.mem_insert] at hw
      rw [hnodes₁, Finset.mem_insert]
      rcases hw with rfl | hV
      · exact Or.inl hGr
      · rw [hGV w hV]; exact Or.inr (hg w hV)
    left_inv := fun v hv ↦ by
      rw [hnodes₁, Finset.mem_insert] at hv
      rcases hv with rfl | hV
      · rw [hFr, hGr]
      · rw [hFV v hV, hGV _ (hf v hV), hgf v hV]
    right_inv := fun w hw ↦ by
      rw [hnodes₂, Finset.mem_insert] at hw
      rcases hw with rfl | hV
      · rw [hGr, hFr]
      · rw [hGV w hV, hFV _ (hg w hV), hfg w hV]
    map_kind := fun v hv ↦ by
      rw [hnodes₁, Finset.mem_insert] at hv
      rcases hv with rfl | hV
      · rw [hFr, hkr₁, hkr₂]
      · rw [hFV v hV]; exact hkind v hV
    map_mate := fun p hp ↦ by
      have hp1 : p.1 ∈ insert r₁ V₁ := hnodes₁ ▸ hp.1
      simp only [Finset.mem_insert] at hp1
      rcases hp1 with hpr | hpV
      · have hp2 : p.2 = 0 := by
          have h2 := hp.2; rw [hpr, hkr₁] at h2; simp at h2; omega
        have hpeq : p = (r₁, 0) := Prod.ext hpr hp2
        rw [hpeq, hFr]
        rcases linearTree_top_mate ht₁ with hmem | hnil
        · rw [hme hmem, hFV _ hmem]
        · cases hnil
      · rw [hFV p.1 hpV]
        rcases linearTree_mate_mem ht₁ hpV hp.2 with hm_r | hm_V | hnil
        · rw [hm_r, hFr]; exact (hmv p.1 hpV p.2 hp.2).1 hm_r
        · rw [hFV _ hm_V]; exact (hmv p.1 hpV p.2 hp.2).2 hm_V
        · cases hnil
    map_loops := hloops₁.trans hloops₂.symm }⟩

/-! ### `translateTerm .L` Satisfies `LinearRootedNet` -/

private theorem linearTree_buildFrag_L {Var : Type u} {N : DeltaNet Var} :
    ∀ (u : Term Var) (l : ℕ) (tp : Port) (nxt : ℕ) (env : List Port),
      tp.1 < nxt → IsCalculusTerm .L u → Term.LcAt env.length u = true →
      (∀ p ∈ (buildFrag .L u l tp nxt).nodes, p.1 ∈ N.nodes ∧ N.kind p.1 = p.2) →
      (∀ e ∈ (buildFrag .L u l tp nxt).wires, N.mate e.1 = e.2 ∧ N.mate e.2 = e.1) →
      (∀ e ∈ (buildFrag .L u l tp nxt).bvars,
        ∃ p, env[e.1]? = some p ∧ N.mate e.2.1 = p) →
      LinearTree N ((buildFrag .L u l tp nxt).nodes.map Prod.fst).toFinset tp env u
  | .bvar i, l, tp, nxt, env, _, _, _, _, _, hbv => by
    obtain ⟨p, hget, hm⟩ := hbv (i, tp, l) (by simp [buildFrag_bvar])
    simpa [buildFrag_bvar] using LinearTree.bvar hget hm
  | .fvar x, l, tp, nxt, env, _, _, _, hnodes, hwires, _ => by
    have ⟨hn, hk⟩ := hnodes (nxt, .fvar x) (by simp [buildFrag_fvar])
    have hm := (hwires (tp, (nxt, 0)) (by simp [buildFrag_fvar])).1
    simpa [buildFrag_fvar] using LinearTree.fvar hn hk hm
  | .app M Nterm, l, tp, nxt, env, htp, ⟨hLM, hLN⟩, hlc, hnodes, hwires, hbv => by
    simp only [term_lcAt_app, Bool.and_eq_true] at hlc
    have hM_inv := buildFrag_inv .L M l (nxt, 0) (nxt + 1) (by dsimp; omega)
    have hN_inv := buildFrag_inv .L Nterm (l + 1) (nxt, 2)
      (buildFrag .L M l (nxt, 0) (nxt + 1)).next (by have := hM_inv.next_le; dsimp; omega)
    have ⟨hn, hk⟩ := hnodes (nxt, .fan) (by simp [buildFrag_app])
    have hm := (hwires (tp, (nxt, 1)) (by simp [buildFrag_app])).1
    have hM := linearTree_buildFrag_L M l (nxt, 0) (nxt + 1) env (by dsimp; omega) hLM hlc.1
      (fun p hp ↦ hnodes p (by simp [buildFrag_app, hp]))
      (fun e he ↦ hwires e (by simp [buildFrag_app, he]))
      (fun e he ↦ hbv e (by simp [buildFrag_app, he]))
    have hN := linearTree_buildFrag_L Nterm (l + 1) (nxt, 2)
      (buildFrag .L M l (nxt, 0) (nxt + 1)).next env (by have := hM_inv.next_le; dsimp; omega)
      hLN hlc.2
      (fun p hp ↦ hnodes p (by simp [buildFrag_app, hp]))
      (fun e he ↦ hwires e (by simp [buildFrag_app, he]))
      (fun e he ↦ hbv e (by simp [buildFrag_app, he]))
    have hSet : ((buildFrag .L (.app M Nterm) l tp nxt).nodes.map Prod.fst).toFinset =
        insert nxt (((buildFrag .L M l (nxt, 0) (nxt + 1)).nodes.map Prod.fst).toFinset ∪
          ((buildFrag .L Nterm (l + 1) (nxt, 2)
            (buildFrag .L M l (nxt, 0) (nxt + 1)).next).nodes.map Prod.fst).toFinset) := by
      simp [buildFrag_app]
    rw [hSet]
    refine LinearTree.app hn hk hm ?_ ?_ ?_ hM hN
    · simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro p hp heq; have := hM_inv.nodes_range p hp; omega
    · simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro p hp heq; have := hN_inv.nodes_range p hp; have := hM_inv.next_le; omega
    · rw [Finset.disjoint_left]
      intro v hvM hvN
      simp only [List.mem_toFinset, List.mem_map] at hvM hvN
      obtain ⟨p, hp, rfl⟩ := hvM
      obtain ⟨q, hq, hqp⟩ := hvN
      have := hM_inv.nodes_range p hp
      have := hN_inv.nodes_range q hq
      omega
  | .abs body, l, tp, nxt, env, htp, ⟨hcnt, hLB⟩, hlc, hnodes, hwires, hbv => by
    have hB_inv := buildFrag_inv .L body l (nxt, 1) (nxt + 1) (by dsimp; omega)
    set rB := buildFrag .L body l (nxt, 1) (nxt + 1)
    have hb0_len : (splitBVars rB.bvars).1.length = 1 := by
      have hlen_split : ∀ bs : List (ℕ × Port × ℕ),
          (splitBVars bs).1.length = (bs.filter fun e ↦ decide (e.1 = 0)).length := by
        intro bs
        induction bs with
        | nil => rfl
        | cons e tl ih =>
          rcases e with ⟨k, p, l⟩
          cases k with
          | zero => simp [ih]
          | succ m => simp [ih]
      have hcnt0 : (rB.bvars.filter fun e ↦ decide (e.1 = 0)).length = countBVar 0 body :=
        hB_inv.bvars_count 0
      rw [hlen_split, hcnt0, hcnt]
    obtain ⟨⟨p₀, l₀⟩, hb0⟩ : ∃ e, (splitBVars rB.bvars).1 = [e] := by
      cases h : (splitBVars rB.bvars).1 with
      | nil => simp [h] at hb0_len
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp [h] at hb0_len
    have hfrag_eq : buildFrag .L (.abs body) l tp nxt =
        ⟨rB.next, (nxt, .fan) :: rB.nodes,
          (tp, (nxt, 0)) :: ((nxt, 2), p₀) :: rB.wires, (splitBVars rB.bvars).2⟩ := by
      rw [buildFrag_abs]; dsimp only
      have hb0' : (splitBVars (buildFrag .L body l (nxt, 1) (nxt + 1)).bvars).1 = [(p₀, l₀)] := hb0
      rw [hb0']; simp [rB]
    rw [hfrag_eq] at hnodes hwires hbv ⊢
    have ⟨hn, hk⟩ := hnodes (nxt, .fan) List.mem_cons_self
    have hm_top := (hwires (tp, (nxt, 0)) List.mem_cons_self).1
    have hm_p0 := (hwires ((nxt, 2), p₀) (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hB := linearTree_buildFrag_L body l (nxt, 1) (nxt + 1) ((nxt, 2) :: env)
      (by dsimp; omega) hLB (by simpa [term_lcAt_abs] using hlc)
      (fun p hp ↦ hnodes p (List.mem_cons_of_mem _ hp))
      (fun e he ↦ hwires e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
      (fun e he ↦ by
        rcases e with ⟨i, q, li⟩
        cases i with
        | zero =>
          have hmem : (q, li) ∈ (splitBVars rB.bvars).1 := splitBVars_mem_fst.2 he
          rw [hb0, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨(nxt, 2), rfl, hm_p0⟩
        | succ k =>
          exact hbv (k, q, li) (splitBVars_mem_snd.2 he))
    have hSet : (((nxt, AgentKind.fan) :: rB.nodes).map Prod.fst).toFinset =
        insert nxt (rB.nodes.map Prod.fst).toFinset := by simp
    dsimp only; rw [hSet]
    refine LinearTree.abs hn hk hm_top ?_ hcnt hB
    simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
    intro p hp heq; have := hB_inv.nodes_range p hp; omega

/-- Every translated $\lambda L$-term `translateTerm .L t` satisfies `LinearRootedNet`. -/
theorem linearRootedNet_translateTerm_L {Var : Type u} [HasFresh Var] (t : LambdaTerm .L Var) :
    LinearRootedNet (translateTerm .L t) t.term := by
  have hinv := buildFrag_inv .L t.term 0 (0, 0) 1 (by dsimp; omega)
  have hti := translateTerm_invariants .L t
  set res := buildFrag .L t.term 0 (0, 0) 1
  set N := translateTerm .L t
  have hlc0 : Term.LcAt 0 t.term = true := (Term.lcAt_iff_LC t.term).2 t.lc
  have h0_mem : 0 ∈ N.nodes := by simp [N, translateTerm_nodes]
  have h0_kind : N.kind 0 = .root := by simp [N, translateTerm_kind, List.find?]
  have h0_not : 0 ∉ (res.nodes.map Prod.fst).toFinset := by
    simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
    intro p hp h0; have := hinv.nodes_range p hp; omega
  have hnodes_eq : N.nodes = insert 0 (res.nodes.map Prod.fst).toFinset := by
    simp [N, translateTerm_nodes, res]
  refine ⟨0, (res.nodes.map Prod.fst).toFinset, h0_mem, h0_kind, h0_not, hnodes_eq, rfl, ?_⟩
  refine linearTree_buildFrag_L t.term 0 (0, 0) 1 [] (by dsimp; omega) t.kind hlc0 ?_ ?_ ?_
  · intro p hp
    have hmem : p ∈ (0, AgentKind.root) :: res.nodes := List.mem_cons_of_mem _ hp
    refine ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨p, hmem, rfl⟩), ?_⟩
    change (match ((0, AgentKind.root) :: res.nodes).find? (fun q ↦ q.1 = p.1) with
      | some (_, k) => k | none => .root) = p.2
    rw [find?_eq_some_of_mem_nodup hti.2.2.2 hmem]
  · intro e he
    exact ⟨listWiring_left res.wires hti.2.1 he, listWiring_right res.wires hti.2.1 he⟩
  · intro e he; rw [hti.1] at he; cases he

/-- Any `DeltaNet` satisfying `LinearRootedNet N t.term` represents the exact quotient
`phiQ .L t`. -/
theorem toNetQ_eq_phiQ_of_linearRootedNet {Var : Type u} [HasFresh Var] {N : DeltaNet Var}
    {t : LambdaTerm .L Var} (h : LinearRootedNet N t.term) : toNetQ N = phiQ .L t :=
  toNetQ_eq_iff.2 (netIso_of_linearRootedNet h (linearRootedNet_translateTerm_L t))

/-! ### Exact 1-Step Bisimulation Helpers -/

private theorem unwireOne_symm (p q : Port) (m : Port → Port) :
    unwireOne p q m = unwireOne q p m := by
  funext x
  simp only [unwireOne_eval]
  by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp [hxp, hxq]

private theorem glueOne_symm {S : Finset Port} {m : Port → Port} {l : ℕ} {p q : Port}
    (hw : IsWiring S m) : glueOne p q (m, l) = glueOne q p (m, l) := by
  have hiff : m p = q ↔ m q = p :=
    ⟨fun h ↦ by rw [← h, hw.1], fun h ↦ by rw [← h, hw.1]⟩
  by_cases h : m p = q
  · have h' : m q = p := hiff.1 h
    refine Prod.ext (funext fun x ↦ ?_) (by simp [glueOne_snd_eval, h, h'])
    simp only [glueOne_fst_eval, h, h', ↓reduceIte]
    by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp [hxp, hxq]
  · have h' : m q ≠ p := fun hq ↦ h (hiff.2 hq)
    refine Prod.ext (funext fun x ↦ ?_) (by simp [glueOne_snd_eval, h, h'])
    simp only [glueOne_fst_eval, h, h', ↓reduceIte]
    by_cases hxp : x = p
    · subst hxp; simp
    · by_cases hxq : x = q
      · subst hxq; simp
      · by_cases hma : x = m p
        · subst hma
          by_cases hmb : m p = m q
          · have hpq : p = q := by have := congrArg m hmb; rwa [hw.1, hw.1] at this
            simp [hpq]
          · simp [hxp, hxq, hmb]
        · by_cases hmb : x = m q
          · subst hmb; simp [hxp, hxq, hma]
          · simp [hxp, hxq, hma, hmb]

/-- Fan–fan annihilation `annSpec a b 2` is symmetric in `a` and `b`. -/
theorem applySpec_annSpec_symm {Var : Type u} {N : DeltaNet Var} {a b : ℕ}
    (hv₁ : ValidSpec N (annSpec a b 2)) (hv₂ : ValidSpec N (annSpec b a 2)) :
    applySpec N (annSpec a b 2) hv₁ = applySpec N (annSpec b a 2) hv₂ := by
  have hwN : IsWiring N.portSet N.mate :=
    ⟨N.mate_involutive,
     fun p hp ↦ ⟨N.mate_ne_self p ((N.mem_portSet_iff p).1 hp).1 ((N.mem_portSet_iff p).1 hp).2,
       (N.mem_portSet_iff _).2 (N.mate_live p ((N.mem_portSet_iff p).1 hp).1
         ((N.mem_portSet_iff p).1 hp).2)⟩,
     fun p hp ↦ N.mate_dead p (fun hL ↦ hp ((N.mem_portSet_iff p).2 hL))⟩
  have hw0 : IsWiring ((N.portSet.erase (a, 0)).erase (b, 0)) (unwireOne (a, 0) (b, 0) N.mate) := by
    obtain ⟨u, v, hunw, _, _, huL, hmuv⟩ := hv₁.unwire_single
    simp only [annSpec_unwireEdges, List.cons.injEq, and_true, Prod.mk.injEq] at hunw
    rcases hunw with ⟨rfl, rfl⟩
    exact isWiring_unwireOne hwN ((N.mem_portSet_iff _).2 huL) hmuv
  have hgp : pairPorts (annSpec (Var := Var) a b 2).gluePairs =
      [(a, 1), (b, 1), (a, 2), (b, 2)] := by
    simp [List.range_succ]
  have h1S : (a, 1) ∈ (N.portSet.erase (a, 0)).erase (b, 0) := by
    have ⟨_, hL, hne⟩ := hv₁.glue_live (a, 1) (by rw [hgp]; simp)
    have h0 := hne ((a, 0), (b, 0)) (by simp)
    exact Finset.mem_erase.2 ⟨h0.2, Finset.mem_erase.2 ⟨h0.1, (N.mem_portSet_iff _).2 hL⟩⟩
  have h2S : (b, 1) ∈ (N.portSet.erase (a, 0)).erase (b, 0) := by
    have ⟨_, hL, hne⟩ := hv₁.glue_live (b, 1) (by rw [hgp]; simp)
    have h0 := hne ((a, 0), (b, 0)) (by simp)
    exact Finset.mem_erase.2 ⟨h0.2, Finset.mem_erase.2 ⟨h0.1, (N.mem_portSet_iff _).2 hL⟩⟩
  have hne1 : (a, 1) ≠ (b, 1) := by
    have hnd := hv₁.glue_nodup
    rw [hgp] at hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    exact hnd.1.1
  have hw1 := isWiring_glueOne hw0 h1S h2S hne1 (l := N.loops)
  have hpair :
      glueList (annSpec (Var := Var) a b 2).gluePairs (unwireOne (a, 0) (b, 0) N.mate, N.loops) =
      glueList (annSpec (Var := Var) b a 2).gluePairs
        (unwireOne (b, 0) (a, 0) N.mate, N.loops) := by
    simp only [annSpec_gluePairs, List.range_succ, List.range_zero, List.map_cons,
      List.map_nil, List.nil_append, List.cons_append, glueList_cons, glueList_nil]
    rw [glueOne_symm hw1, glueOne_symm hw0, unwireOne_symm (a, 0) (b, 0)]
  apply DeltaNet.ext
  · simp [applySpec_nodes, Finset.pair_comm]
  · funext v; simp [applySpec_kind]
  · funext x
    simp only [applySpec_mate, unionWiring_eval, annSpec_internalWires, pairPorts_nil,
      List.toFinset_nil, Finset.notMem_empty, ↓reduceIte, annSpec_boundaryMap, swapList_nil,
      conjWiring_fst, Equiv.refl_apply, annSpec_unwireEdges, List.foldl_cons, List.foldl_nil]
    exact congrFun (congrArg Prod.fst hpair) x
  · simp only [applySpec_loops, annSpec_unwireEdges, List.foldl_cons, List.foldl_nil]
    exact congrArg Prod.snd hpair


/-! ### Forward and Backward Step Lemmas on `LinearRootedNet` -/

/-- Classifies the mate of port `0` of every fan node in a `LinearTree`. -/
theorem linearTree_activePair_or_top {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {u : Term Var}
    (h : LinearTree N V entry env u) (henv_p2 : ∀ p ∈ env, p.2 = 2) :
    ∀ x ∈ V, N.kind x = .fan →
      N.mate (x, 0) = entry ∨
      (∃ y ∈ V, N.mate (x, 0) = (y, 0) ∧ N.kind y = .fan) ∨
      (N.mate (x, 0)).2 ≠ 0 ∨ N.kind (N.mate (x, 0)).1 ≠ .fan := by
  induction h with
  | bvar => intro _ h; cases h
  | fvar _ hk _ => intro x hx hfx; rw [Finset.mem_singleton.1 hx, hk] at hfx; cases hfx
  | @app entry env M Nterm v VM VN _ hk hm _ _ _ hM hN ihM ihN =>
    intro x hx hfx
    simp only [Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hxM | hxN
    · cases hM with
      | bvar hget hm0 =>
        rw [hm0]
        exact Or.inr (Or.inr (Or.inl (by rw [henv_p2 _ (List.mem_of_getElem? hget)]; simp)))
      | fvar _ hkf hm0 =>
        rw [hm0]; exact Or.inr (Or.inr (Or.inr (by simp [hkf])))
      | app _ _ hm0 _ _ _ _ _ =>
        rw [hm0]; exact Or.inr (Or.inr (Or.inl (by simp)))
      | abs _ hkb hm0 _ _ _ =>
        exact Or.inr (Or.inl ⟨_, Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_insert_self _ _)), hm0, hkb⟩)
    · rcases ihM henv_p2 x hxM hfx with h0 | ⟨y, hy, hxy, hky⟩ | h2 | h3
      · exact Or.inr (Or.inl ⟨v, Finset.mem_insert_self v _, h0, hk⟩)
      · exact Or.inr (Or.inl ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_left _ hy), hxy, hky⟩)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    · rcases ihN henv_p2 x hxN hfx with h0 | ⟨y, hy, hxy, hky⟩ | h2 | h3
      · rw [h0]; exact Or.inr (Or.inr (Or.inl (by simp)))
      · exact Or.inr (Or.inl ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_right _ hy), hxy, hky⟩)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
  | @abs entry env body v VB _ hk hm _ _ hB ihB =>
    intro x hx hfx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hxB
    · exact Or.inl (by rw [← hm, N.mate_involutive])
    · have henv' : ∀ p ∈ (v, 2) :: env, p.2 = 2 := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · rfl
        · exact henv_p2 p hp'
      rcases ihB henv' x hxB hfx with h0 | ⟨y, hy, hxy, hky⟩ | h2 | h3
      · rw [h0]; exact Or.inr (Or.inr (Or.inl (by simp)))
      · exact Or.inr (Or.inl ⟨y, Finset.mem_insert_of_mem hy, hxy, hky⟩)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))

section DeBruijnAPI

variable {Var : Type u}

/-- `dbShift` on a bound variable. -/
@[simp] theorem dbShift_bvar (c i : ℕ) :
    dbShift c (Term.bvar i : Term Var) = if c ≤ i then .bvar (i + 1) else .bvar i := rfl

/-- `dbShift` on a free variable. -/
@[simp] theorem dbShift_fvar (c : ℕ) (x : Var) : dbShift c (Term.fvar x) = .fvar x := rfl

/-- `dbShift` on an application. -/
@[simp] theorem dbShift_app (c : ℕ) (l r : Term Var) :
    dbShift c (Term.app l r) = .app (dbShift c l) (dbShift c r) := rfl

/-- `dbShift` on an abstraction. -/
@[simp] theorem dbShift_abs (c : ℕ) (body : Term Var) :
    dbShift c (Term.abs body) = .abs (dbShift (c + 1) body) := rfl

/-- `dbSubst` on a bound variable. -/
@[simp] theorem dbSubst_bvar (k i : ℕ) (arg : Term Var) :
    dbSubst k arg (.bvar i) =
      if i = k then arg else if k < i then .bvar (i - 1) else .bvar i := rfl

/-- `dbSubst` on a free variable. -/
@[simp] theorem dbSubst_fvar (k : ℕ) (arg : Term Var) (x : Var) :
    dbSubst k arg (.fvar x) = .fvar x := rfl

/-- `dbSubst` on an application. -/
@[simp] theorem dbSubst_app (k : ℕ) (arg l r : Term Var) :
    dbSubst k arg (.app l r) = .app (dbSubst k arg l) (dbSubst k arg r) := rfl

/-- `dbSubst` on an abstraction. -/
@[simp] theorem dbSubst_abs (k : ℕ) (arg body : Term Var) :
    dbSubst k arg (.abs body) = .abs (dbSubst (k + 1) (dbShift 0 arg) body) := rfl

end DeBruijnAPI

end Papers.arxiv_2505_20314
