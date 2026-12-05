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

public import Papers.arxiv_2505_20314.AffineRules
public import Papers.arxiv_2505_20314.LinearTree

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# $\Delta A$-Nets: Structural Affine Forest Representation (`AffTerm`, `AffNet`)

This module defines the structural invariant `AffNet` / `AffRootedNet` for proper $\Delta A$-nets.
Every proper $\Delta A$-net is represented by an extended affine syntax `AffTerm` combining a live
$\lambda A$-term (`liveTerm`) with pending erased subterms (`dead`) and negative-eraser leaves
(`era`). Every abstraction binds its variable strictly linearly (`countBVarAff 0 body = 1`),
encoding unused abstractions as `abs (dead body (.bvar 0))`.

## Main definitions

- `AffTerm`, `countBVarAff`, `dbShiftAff`, `dbSubstAff`, `LiveNoEra`, `liveTerm`, `toAffTerm`.
- `AffNet`, `AffRootedNet`: inductive graph invariant for $\Delta A$-nets.

## Main results

- `affNet_reentry`, `affNet_dbShift`, `affNet_of_netIso`, `affRootedNet_of_netIso`: structural
  transport of `AffNet` and `AffRootedNet`.
- `affNet_drop_unused`, `affNet_subst_var`: dropping unused environment slots and linear
  substitution on `AffNet`.
- `affNet_float_app_left`, `affNet_float_app_right`, `affNet_float_dead_arg`, `affNet_dead_comm`,
  `affNet_float_abs`: dead-floating equivalences on `AffNet`.
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### Extended Affine Syntax (`AffTerm`) -/

/-- Extended affine syntax representing a live $\lambda A$-term together with pending erased
subterms (`dead`) and negative-eraser leaves (`era`). -/
inductive AffTerm (Var : Type u) : Type u
  | bvar (i : ℕ)
  | fvar (x : Var)
  | era
  | app (l r : AffTerm Var)
  | abs (body : AffTerm Var)
  | dead (body arg : AffTerm Var)

/-- Bound-variable occurrence count across both live and dead subterms of an `AffTerm`. -/
@[expose] def countBVarAff {Var : Type u} (k : ℕ) : AffTerm Var → ℕ
  | .bvar i => if i = k then 1 else 0
  | .fvar _ => 0
  | .era => 0
  | .app l r => countBVarAff k l + countBVarAff k r
  | .abs body => countBVarAff (k + 1) body
  | .dead body arg => countBVarAff k body + countBVarAff k arg

/-- De Bruijn index shift by `+1` above cutoff `c` on `AffTerm`. -/
@[expose] def dbShiftAff {Var : Type u} (c : ℕ) : AffTerm Var → AffTerm Var
  | .bvar i => if c ≤ i then .bvar (i + 1) else .bvar i
  | .fvar x => .fvar x
  | .era => .era
  | .app l r => .app (dbShiftAff c l) (dbShiftAff c r)
  | .abs body => .abs (dbShiftAff (c + 1) body)
  | .dead body arg => .dead (dbShiftAff c body) (dbShiftAff c arg)

/-- Capture-avoiding de Bruijn substitution on `AffTerm`. -/
@[expose] def dbSubstAff {Var : Type u} (k : ℕ) (arg : AffTerm Var) :
    AffTerm Var → AffTerm Var
  | .bvar i => if i = k then arg else if k < i then .bvar (i - 1) else .bvar i
  | .fvar x => .fvar x
  | .era => .era
  | .app l r => .app (dbSubstAff k arg l) (dbSubstAff k arg r)
  | .abs body => .abs (dbSubstAff (k + 1) (dbShiftAff 0 arg) body)
  | .dead body a => .dead (dbSubstAff k arg body) (dbSubstAff k arg a)

/-- Predicate stating that no negative-eraser leaf `.era` appears in the live spine. -/
@[expose] def LiveNoEra {Var : Type u} : AffTerm Var → Prop
  | .bvar _ => True
  | .fvar _ => True
  | .era => False
  | .app l r => LiveNoEra l ∧ LiveNoEra r
  | .abs body => LiveNoEra body
  | .dead body _ => LiveNoEra body

/-- Projection of the live $\lambda$-term (discarding pending dead subterms). -/
@[expose] def liveTerm {Var : Type u} : AffTerm Var → Term Var
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .era => .bvar 0
  | .app l r => .app (liveTerm l) (liveTerm r)
  | .abs body => .abs (liveTerm body)
  | .dead body _ => liveTerm body

/-- Canonical embedding of a $\lambda A$-term into `AffTerm` (attaching `.dead _ (.bvar 0)` to
every unused abstraction so every `abs` has `countBVarAff 0 = 1`). -/
@[expose] def toAffTerm {Var : Type u} : Term Var → AffTerm Var
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .app l r => .app (toAffTerm l) (toAffTerm r)
  | .abs body =>
    if countBVar 0 body = 0 then .abs (.dead (toAffTerm body) (.bvar 0))
    else .abs (toAffTerm body)

/-- `liveTerm` is a left inverse of `toAffTerm`. -/
theorem liveTerm_toAffTerm {Var : Type u} : ∀ t : Term Var, liveTerm (toAffTerm t) = t
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .app l r => by simp [toAffTerm, liveTerm, liveTerm_toAffTerm l, liveTerm_toAffTerm r]
  | .abs body => by
    simp only [toAffTerm]
    split_ifs <;> simp [liveTerm, liveTerm_toAffTerm body]

/-- `toAffTerm t` has no negative erasers in its live spine. -/
theorem liveNoEra_toAffTerm {Var : Type u} : ∀ t : Term Var, LiveNoEra (toAffTerm t)
  | .bvar _ => trivial
  | .fvar _ => trivial
  | .app l r => ⟨liveNoEra_toAffTerm l, liveNoEra_toAffTerm r⟩
  | .abs body => by
    simp only [toAffTerm]
    split_ifs <;> exact liveNoEra_toAffTerm body

/-- `countBVarAff` agrees with `countBVar` on `toAffTerm t`. -/
theorem countBVarAff_toAffTerm {Var : Type u} :
    ∀ (t : Term Var) (k : ℕ), countBVarAff k (toAffTerm t) = countBVar k t
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .app l r, k => by
    simp [toAffTerm, countBVarAff, countBVarAff_toAffTerm l k, countBVarAff_toAffTerm r k]
  | .abs body, k => by
    simp only [toAffTerm]
    split_ifs
    · simp [countBVarAff, countBVarAff_toAffTerm body (k + 1)]
    · simp [countBVarAff, countBVarAff_toAffTerm body (k + 1)]

/-- Bound-variable occurrences in `liveTerm T` are bounded by `countBVarAff` when `LiveNoEra T`. -/
theorem countBVar_liveTerm_le {Var : Type u} {T : AffTerm Var} (k : ℕ) (h : LiveNoEra T) :
    countBVar k (liveTerm T) ≤ countBVarAff k T := by
  induction T generalizing k with
  | bvar _ => exact le_refl _
  | fvar _ => exact le_refl _
  | era => exact False.elim h
  | app l r ihl ihr => exact Nat.add_le_add (ihl k h.1) (ihr k h.2)
  | abs b ih => exact ih (k + 1) h
  | dead b _ ihb _ => exact le_trans (ihb k h) (Nat.le_add_right _ _)

/-- Shifting above `c` eliminates `countBVarAff c`. -/
theorem countBVarAff_dbShiftAff_eq {Var : Type u} :
    ∀ (T : AffTerm Var) (c : ℕ), countBVarAff c (dbShiftAff c T) = 0
  | .bvar i, c => by
    simp only [dbShiftAff]
    split_ifs with hci <;> simp only [countBVarAff, ite_eq_right_iff] <;> omega
  | .fvar _, _ => rfl
  | .era, _ => rfl
  | .app l r, c => by
    simp [dbShiftAff, countBVarAff, countBVarAff_dbShiftAff_eq l c, countBVarAff_dbShiftAff_eq r c]
  | .abs b, c => countBVarAff_dbShiftAff_eq b (c + 1)
  | .dead b a, c => by
    simp [dbShiftAff, countBVarAff, countBVarAff_dbShiftAff_eq b c, countBVarAff_dbShiftAff_eq a c]

/-- Shifting above `c` preserves `countBVarAff k` for `k < c`. -/
theorem countBVarAff_dbShiftAff_lt {Var : Type u} :
    ∀ (T : AffTerm Var) (c k : ℕ), k < c → countBVarAff k (dbShiftAff c T) = countBVarAff k T
  | .bvar i, c, k, hkc => by
    simp only [dbShiftAff]
    by_cases hci : c ≤ i
    · have h1 : i + 1 ≠ k := by omega
      have h2 : i ≠ k := by omega
      simp [hci, countBVarAff, h1, h2]
    · simp [hci]
  | .fvar _, _, _, _ => rfl
  | .era, _, _, _ => rfl
  | .app l r, c, k, hkc => by
    simp [dbShiftAff, countBVarAff, countBVarAff_dbShiftAff_lt l c k hkc,
      countBVarAff_dbShiftAff_lt r c k hkc]
  | .abs b, c, k, hkc => countBVarAff_dbShiftAff_lt b (c + 1) (k + 1) (by omega)
  | .dead b a, c, k, hkc => by
    simp [dbShiftAff, countBVarAff, countBVarAff_dbShiftAff_lt b c k hkc,
      countBVarAff_dbShiftAff_lt a c k hkc]

/-- Shifting above `c` shifts `countBVarAff` indices `m ≥ c` by `+1`. -/
theorem countBVarAff_dbShiftAff_ge {Var : Type u} :
    ∀ (T : AffTerm Var) (c m : ℕ), c ≤ m → countBVarAff (m + 1) (dbShiftAff c T) = countBVarAff m T
  | .bvar i, c, m, hcm => by
    simp only [dbShiftAff]
    split_ifs with hci
    · simp only [countBVarAff]
      by_cases him : i = m
      · subst him; simp
      · simp [him]
    · simp only [countBVarAff]
      have h1 : i ≠ m + 1 := by omega
      have h2 : i ≠ m := by omega
      simp [h1, h2]
  | .fvar _, _, _, _ => rfl
  | .era, _, _, _ => rfl
  | .app l r, c, m, hcm => by
    simp [dbShiftAff, countBVarAff, countBVarAff_dbShiftAff_ge l c m hcm,
      countBVarAff_dbShiftAff_ge r c m hcm]
  | .abs b, c, m, hcm => countBVarAff_dbShiftAff_ge b (c + 1) (m + 1) (by omega)
  | .dead b a, c, m, hcm => by
    simp [dbShiftAff, countBVarAff, countBVarAff_dbShiftAff_ge b c m hcm,
      countBVarAff_dbShiftAff_ge a c m hcm]

/-- Bound-variable count for `j < k` after `dbSubstAff k arg body`. -/
theorem countBVarAff_dbSubstAff_lt {Var : Type u} :
    ∀ (body arg : AffTerm Var) (k j : ℕ), j < k →
      countBVarAff j (dbSubstAff k arg body) =
        countBVarAff j body + countBVarAff k body * countBVarAff j arg
  | .bvar i, arg, k, j, hjk => by
    simp only [dbSubstAff]
    by_cases hik : i = k
    · subst hik
      have hne : i ≠ j := by omega
      simp [countBVarAff, hne]
    · by_cases hlt : k < i
      · have h1 : i - 1 ≠ j := by omega
        have h2 : i ≠ j := by omega
        simp [hik, hlt, countBVarAff, h1, h2]
      · simp [hik, hlt, countBVarAff]
  | .fvar _, _, _, _, _ => by simp [dbSubstAff, countBVarAff]
  | .era, _, _, _, _ => by simp [dbSubstAff, countBVarAff]
  | .app l r, arg, k, j, hjk => by
    simp only [dbSubstAff, countBVarAff, countBVarAff_dbSubstAff_lt l arg k j hjk,
      countBVarAff_dbSubstAff_lt r arg k j hjk, Nat.add_mul]
    omega
  | .abs b, arg, k, j, hjk => by
    simp only [dbSubstAff, countBVarAff,
      countBVarAff_dbSubstAff_lt b (dbShiftAff 0 arg) (k + 1) (j + 1) (by omega),
      countBVarAff_dbShiftAff_ge arg 0 j (Nat.zero_le j)]
  | .dead b a, arg, k, j, hjk => by
    simp only [dbSubstAff, countBVarAff, countBVarAff_dbSubstAff_lt b arg k j hjk,
      countBVarAff_dbSubstAff_lt a arg k j hjk, Nat.add_mul]
    omega

/-- Bound-variable count for `j ≥ k` after `dbSubstAff k arg body`. -/
theorem countBVarAff_dbSubstAff_ge {Var : Type u} :
    ∀ (body arg : AffTerm Var) (k j : ℕ), k ≤ j →
      countBVarAff j (dbSubstAff k arg body) =
        countBVarAff (j + 1) body + countBVarAff k body * countBVarAff j arg
  | .bvar i, arg, k, j, hkj => by
    simp only [dbSubstAff]
    by_cases hik : i = k
    · subst hik
      have h1 : i ≠ j + 1 := by omega
      simp [countBVarAff, h1]
    · by_cases hlt : k < i
      · simp only [hik, hlt, ↓reduceIte, countBVarAff]
        by_cases hj : i - 1 = j
        · have h3 : i = j + 1 := by omega
          simp [h3]
        · have h3 : i ≠ j + 1 := by omega
          simp [hj, h3]
      · have h1 : i ≠ j := by omega
        have h2 : i ≠ j + 1 := by omega
        simp [hik, hlt, countBVarAff, h1, h2]
  | .fvar _, _, _, _, _ => by simp [dbSubstAff, countBVarAff]
  | .era, _, _, _, _ => by simp [dbSubstAff, countBVarAff]
  | .app l r, arg, k, j, hkj => by
    simp only [dbSubstAff, countBVarAff, countBVarAff_dbSubstAff_ge l arg k j hkj,
      countBVarAff_dbSubstAff_ge r arg k j hkj, Nat.add_mul]
    omega
  | .abs b, arg, k, j, hkj => by
    simp only [dbSubstAff, countBVarAff,
      countBVarAff_dbSubstAff_ge b (dbShiftAff 0 arg) (k + 1) (j + 1) (by omega),
      countBVarAff_dbShiftAff_ge arg 0 j (Nat.zero_le j)]
  | .dead b a, arg, k, j, hkj => by
    simp only [dbSubstAff, countBVarAff, countBVarAff_dbSubstAff_ge b arg k j hkj,
      countBVarAff_dbSubstAff_ge a arg k j hkj, Nat.add_mul]
    omega

/-- `LiveNoEra` is preserved by `dbShiftAff`. -/
theorem liveNoEra_dbShiftAff {Var : Type u} {T : AffTerm Var} {c : ℕ} (h : LiveNoEra T) :
    LiveNoEra (dbShiftAff c T) := by
  induction T generalizing c with
  | bvar _ => simp only [dbShiftAff]; split_ifs <;> trivial
  | fvar _ => trivial
  | era => exact False.elim h
  | app l r ihl ihr => exact ⟨ihl h.1, ihr h.2⟩
  | abs b ih => exact ih h
  | dead b _ ihb _ => exact ihb h

/-- `LiveNoEra` is preserved by `dbSubstAff` when both `body` and `arg` satisfy `LiveNoEra`. -/
theorem liveNoEra_dbSubstAff {Var : Type u} {body arg : AffTerm Var} {k : ℕ}
    (hb : LiveNoEra body) (harg : LiveNoEra arg) : LiveNoEra (dbSubstAff k arg body) := by
  induction body generalizing arg k with
  | bvar i =>
    simp only [dbSubstAff]
    split_ifs
    · exact harg
    · trivial
    · trivial
  | fvar _ => trivial
  | era => exact False.elim hb
  | app l r ihl ihr => exact ⟨ihl hb.1 harg, ihr hb.2 harg⟩
  | abs b ih => exact ih hb (liveNoEra_dbShiftAff harg)
  | dead b _ ihb _ => exact ihb hb harg

/-- `liveTerm` commutes with `dbShiftAff` on `LiveNoEra` terms. -/
theorem liveTerm_dbShiftAff {Var : Type u} {T : AffTerm Var} {c : ℕ} (h : LiveNoEra T) :
    liveTerm (dbShiftAff c T) = dbShift c (liveTerm T) := by
  induction T generalizing c with
  | bvar i => simp only [dbShiftAff, liveTerm, dbShift_bvar]; split_ifs <;> rfl
  | fvar _ => rfl
  | era => exact False.elim h
  | app l r ihl ihr => simp [dbShiftAff, liveTerm, ihl h.1, ihr h.2]
  | abs b ih => simp [dbShiftAff, liveTerm, ih h]
  | dead b _ ihb _ => exact ihb h

/-- `liveTerm` commutes with `dbSubstAff` on `LiveNoEra` terms. -/
theorem liveTerm_dbSubstAff {Var : Type u} {body arg : AffTerm Var} {k : ℕ}
    (hb : LiveNoEra body) (harg : LiveNoEra arg) :
    liveTerm (dbSubstAff k arg body) = dbSubst k (liveTerm arg) (liveTerm body) := by
  induction body generalizing arg k with
  | bvar i => simp only [dbSubstAff, liveTerm, dbSubst_bvar]; split_ifs <;> rfl
  | fvar _ => rfl
  | era => exact False.elim hb
  | app l r ihl ihr => simp [dbSubstAff, liveTerm, ihl hb.1 harg, ihr hb.2 harg]
  | abs b ih =>
    simp [dbSubstAff, liveTerm, ih hb (liveNoEra_dbShiftAff harg),
      liveTerm_dbShiftAff harg]
  | dead b _ ihb _ => exact ihb hb harg

/-- Dropping an unused variable (`countBVarAff k body = 0`) preserves `LiveNoEra` even when
substituting `.era`. -/
theorem liveNoEra_dbSubstAff_unused {Var : Type u} {body arg : AffTerm Var} {k : ℕ}
    (hb : LiveNoEra body) (h0 : countBVarAff k body = 0) :
    LiveNoEra (dbSubstAff k arg body) := by
  induction body generalizing arg k with
  | bvar i =>
    have hne : i ≠ k := by intro h; subst h; simp [countBVarAff] at h0
    simp only [dbSubstAff, hne, ↓reduceIte]
    split_ifs <;> trivial
  | fvar _ => trivial
  | era => exact False.elim hb
  | app l r ihl ihr =>
    simp only [countBVarAff] at h0
    exact ⟨ihl hb.1 (by omega), ihr hb.2 (by omega)⟩
  | abs b ih => exact ih hb h0
  | dead b _ ihb _ =>
    simp only [countBVarAff] at h0
    exact ihb hb (by omega)

/-- `liveTerm` of a dropped unused variable agrees with `dbSubst`. -/
theorem liveTerm_dbSubstAff_unused {Var : Type u} {body arg : AffTerm Var} {k : ℕ}
    (a₀ : Term Var) (hb : LiveNoEra body) (h0 : countBVarAff k body = 0) :
    liveTerm (dbSubstAff k arg body) = dbSubst k a₀ (liveTerm body) := by
  induction body generalizing arg k a₀ with
  | bvar i =>
    have hne : i ≠ k := by intro h; subst h; simp [countBVarAff] at h0
    simp only [dbSubstAff, liveTerm, dbSubst_bvar, hne, ↓reduceIte]
    split_ifs <;> rfl
  | fvar _ => rfl
  | era => exact False.elim hb
  | app l r ihl ihr =>
    simp only [countBVarAff] at h0
    simp [dbSubstAff, liveTerm, ihl (k := k) a₀ hb.1 (by omega),
      ihr (k := k) a₀ hb.2 (by omega)]
  | abs b ih =>
    simp [dbSubstAff, liveTerm, ih (dbShift 0 a₀) hb h0]
  | dead b _ ihb _ =>
    simp only [countBVarAff] at h0
    exact ihb a₀ hb (by omega)

/-! ### Inductive Graph Invariant (`AffNet` and `AffRootedNet`) -/

/-- Structural decomposition of an affine $\Delta A$-net fragment encoding `T : AffTerm Var` on
node set `V`, entered via `entry` under bound-variable environment `env`. -/
inductive AffNet {Var : Type u} (N : DeltaNet Var) :
    Finset ℕ → Port → List Port → AffTerm Var → Prop
  | bvar {entry : Port} {env : List Port} {i : ℕ} {p : Port} :
      env[i]? = some p → N.mate entry = p →
      AffNet N ∅ entry env (.bvar i)
  | fvar {entry : Port} {env : List Port} {x : Var} {v : ℕ} :
      v ∈ N.nodes → N.kind v = .fvar x → N.mate entry = (v, 0) →
      AffNet N {v} entry env (.fvar x)
  | era {entry : Port} {env : List Port} {e : ℕ} :
      e ∈ N.nodes → N.kind e = .eraser → N.mate entry = (e, 0) →
      AffNet N {e} entry env .era
  | app {entry : Port} {env : List Port} {M Nterm : AffTerm Var} {v : ℕ} {VM VN : Finset ℕ} :
      v ∈ N.nodes → N.kind v = .fan → N.mate entry = (v, 1) →
      v ∉ VM → v ∉ VN → Disjoint VM VN →
      AffNet N VM (v, 0) env M → AffNet N VN (v, 2) env Nterm →
      AffNet N (insert v (VM ∪ VN)) entry env (.app M Nterm)
  | abs {entry : Port} {env : List Port} {body : AffTerm Var} {v : ℕ} {VB : Finset ℕ} :
      v ∈ N.nodes → N.kind v = .fan → N.mate entry = (v, 0) →
      v ∉ VB → countBVarAff 0 body = 1 →
      AffNet N VB (v, 1) ((v, 2) :: env) body →
      AffNet N (insert v VB) entry env (.abs body)
  | dead {entry : Port} {env : List Port} {body arg : AffTerm Var} {e : ℕ} {VB VA : Finset ℕ} :
      e ∈ N.nodes → N.kind e = .eraser →
      e ∉ VB → e ∉ VA → Disjoint VB VA →
      AffNet N VB entry env body → AffNet N VA (e, 0) env arg →
      AffNet N (insert e (VB ∪ VA)) entry env (.dead body arg)

/-- Complete rooted $\Delta A$-net invariant: `N` has a unique root `r`, zero closed loops, and
its remaining nodes form an `AffNet` encoding `T`. -/
@[expose] def AffRootedNet {Var : Type u} (N : DeltaNet Var) (T : AffTerm Var) : Prop :=
  ∃ (r : ℕ) (V : Finset ℕ),
    r ∈ N.nodes ∧ N.kind r = .root ∧ r ∉ V ∧
    N.nodes = insert r V ∧ N.loops = 0 ∧ AffNet N V (r, 0) [] T

/-- Every node in an `AffNet` belongs to `N.nodes`. -/
theorem affNet_subset_nodes {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N V entry env T) : V ⊆ N.nodes := by
  induction h with
  | bvar => exact Finset.empty_subset _
  | fvar hv => exact Finset.singleton_subset_iff.2 hv
  | era he => exact Finset.singleton_subset_iff.2 he
  | app hv _ _ _ _ _ _ _ ihM ihN =>
    exact Finset.insert_subset_iff.2 ⟨hv, Finset.union_subset ihM ihN⟩
  | abs hv _ _ _ _ _ ihB => exact Finset.insert_subset_iff.2 ⟨hv, ihB⟩
  | dead he _ _ _ _ _ _ ihB ihA =>
    exact Finset.insert_subset_iff.2 ⟨he, Finset.union_subset ihB ihA⟩

/-- Every node in an `AffNet` satisfies `InSystemKind .A`. -/
theorem affNet_inSystemKind_A {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N V entry env T) : ∀ v ∈ V, InSystemKind .A (N.kind v) := by
  induction h with
  | bvar => intro _ hv; cases hv
  | fvar _ hk =>
    intro v hv; rw [Finset.mem_singleton.1 hv, hk]; simp
  | era _ hk =>
    intro v hv; rw [Finset.mem_singleton.1 hv, hk]; simp [inSystemKind_eraser_iff]
  | app _ hk _ _ _ _ _ _ ihM ihN =>
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hM | hN
    · rw [hk]; simp
    · exact ihM v hM
    · exact ihN v hN
  | abs _ hk _ _ _ _ ihB =>
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hB
    · rw [hk]; simp
    · exact ihB v hB
  | dead _ hk _ _ _ _ _ ihB ihA =>
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hB | hA
    · rw [hk]; simp [inSystemKind_eraser_iff]
    · exact ihB v hB
    · exact ihA v hA

/-- Every `AffRootedNet` belongs to $\Delta_A$. -/
theorem inSystem_A_of_affRootedNet {Var : Type u} {N : DeltaNet Var} {T : AffTerm Var}
    (h : AffRootedNet N T) : InSystem .A N := by
  obtain ⟨r, V, _, hkr, _, hnodes, _, hnet⟩ := h
  intro v hv
  rw [hnodes] at hv
  rcases Finset.mem_insert.1 hv with rfl | hvV
  · rw [hkr]; simp
  · exact affNet_inSystemKind_A hnet v hvV

/-- Every `AffNet` with `LiveNoEra T` projects to a $\lambda A$-term (`IsCalculusTerm .A` and
`LcAt env.length`). -/
theorem affNet_liveTerm_inA {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N V entry env T) (hlive : LiveNoEra T) :
    IsCalculusTerm .A (liveTerm T) ∧ Term.LcAt env.length (liveTerm T) = true := by
  induction h with
  | @bvar _ env i p hget =>
    have hlt : i < env.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
    exact ⟨trivial, by simp [liveTerm, hlt]⟩
  | fvar => exact ⟨trivial, rfl⟩
  | era => exact False.elim hlive
  | app _ _ _ _ _ _ _ _ ihM ihN =>
    have h1 := ihM hlive.1
    have h2 := ihN hlive.2
    exact ⟨⟨h1.1, h2.1⟩, by simp [liveTerm, h1.2, h2.2]⟩
  | @abs _ _ body _ _ _ _ _ _ hcnt _ ihB =>
    have hB := ihB hlive
    have hle : countBVar 0 (liveTerm body) ≤ 1 :=
      (countBVar_liveTerm_le (T := body) 0 hlive).trans (Nat.le_of_eq hcnt)
    exact ⟨⟨hle, hB.1⟩, by simpa [liveTerm, term_lcAt_abs] using hB.2⟩
  | dead _ _ _ _ _ _ _ ihB _ => exact ihB hlive

/-- The mate of `entry` in an `AffNet` either lies in `V` or in `env`. -/
theorem affNet_top_mate {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N V entry env T) : (N.mate entry).1 ∈ V ∨ N.mate entry ∈ env := by
  induction h with
  | bvar hget hm => exact Or.inr (hm ▸ List.mem_of_getElem? hget)
  | fvar _ _ hm => exact Or.inl (by rw [hm]; exact Finset.mem_singleton_self _)
  | era _ _ hm => exact Or.inl (by rw [hm]; exact Finset.mem_singleton_self _)
  | app _ _ hm => exact Or.inl (by rw [hm]; exact Finset.mem_insert_self _ _)
  | abs _ _ hm => exact Or.inl (by rw [hm]; exact Finset.mem_insert_self _ _)
  | dead _ _ _ _ _ _ _ ihB _ =>
    rcases ihB with h1 | h2
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1))
    · exact Or.inr h2

/-- A `bvar` of index `k` with `countBVarAff k T = 1` gives a unique port wired to `env[k]`. -/
theorem affNet_bvar_port {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N V entry env T) {k : ℕ} {p : Port}
    (hcnt : countBVarAff k T = 1) (hget : env[k]? = some p) :
    ∃ q : Port, (q = entry ∨ q.1 ∈ V) ∧ N.mate q = p := by
  induction h generalizing k with
  | @bvar entry env i p' hget' hm =>
    have hik : i = k := by by_contra hne; simp [countBVarAff, hne] at hcnt
    subst hik
    have hp : p' = p := Option.some.inj (hget'.symm.trans hget)
    subst hp; exact ⟨entry, Or.inl rfl, hm⟩
  | fvar => simp [countBVarAff] at hcnt
  | era => simp [countBVarAff] at hcnt
  | @app entry env M Nterm v VM VN _ _ _ _ _ _ _ _ ihM ihN =>
    simp only [countBVarAff] at hcnt
    by_cases hM : countBVarAff k M = 1
    · obtain ⟨q, hq, hmq⟩ := ihM hM hget
      refine ⟨q, Or.inr ?_, hmq⟩
      rcases hq with rfl | hqM
      · exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hqM)
    · have hN : countBVarAff k Nterm = 1 := by omega
      obtain ⟨q, hq, hmq⟩ := ihN hN hget
      refine ⟨q, Or.inr ?_, hmq⟩
      rcases hq with rfl | hqN
      · exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hqN)
  | @abs entry env body v VB _ _ _ _ _ _ ihB =>
    obtain ⟨q, hq, hmq⟩ := ihB hcnt (by simpa using hget)
    refine ⟨q, Or.inr ?_, hmq⟩
    rcases hq with rfl | hqB
    · exact Finset.mem_insert_self v _
    · exact Finset.mem_insert_of_mem hqB
  | @dead entry env body arg e VB VA _ _ _ _ _ _ _ ihB ihA =>
    simp only [countBVarAff] at hcnt
    by_cases hB : countBVarAff k body = 1
    · obtain ⟨q, hq, hmq⟩ := ihB hB hget
      refine ⟨q, ?_, hmq⟩
      rcases hq with rfl | hqB
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_left _ hqB))
    · have hA : countBVarAff k arg = 1 := by omega
      obtain ⟨q, hq, hmq⟩ := ihA hA hget
      refine ⟨q, Or.inr ?_, hmq⟩
      rcases hq with rfl | hqA
      · exact Finset.mem_insert_self e _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hqA)

/-- Every live port of a node in `V` connects either to `entry`, inside `V`, or into `env`. -/
theorem affNet_mate_mem {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N V entry env T) {p : Port} (hp : p.1 ∈ V) (hj : p.2 < (N.kind p.1).numPorts) :
    N.mate p = entry ∨ (N.mate p).1 ∈ V ∨ N.mate p ∈ env := by
  induction h generalizing p with
  | bvar => cases hp
  | @fvar entry env x v _ hk hm =>
    have hv : p.1 = v := Finset.mem_singleton.1 hp
    have h0 : p.2 = 0 := by rw [hv, hk] at hj; simp at hj; omega
    have hpeq : p = (v, 0) := Prod.ext hv h0
    rw [hpeq, ← hm, N.mate_involutive]; exact Or.inl rfl
  | @era entry env e _ hk hm =>
    have he : p.1 = e := Finset.mem_singleton.1 hp
    have h0 : p.2 = 0 := by rw [he, hk] at hj; simp at hj; omega
    have hpeq : p = (e, 0) := Prod.ext he h0
    rw [hpeq, ← hm, N.mate_involutive]; exact Or.inl rfl
  | @app entry env M Nterm v VM VN _ hk hm _ _ _ hM hN ihM ihN =>
    simp only [Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with hv | hM' | hN'
    · have hj3 : p.2 < 3 := by rw [hv, hk] at hj; exact hj
      have hc : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
      rcases hc with h0 | h1 | h2
      · have hpeq : p = (v, 0) := Prod.ext hv h0; rw [hpeq]
        rcases affNet_top_mate hM with h1' | h2'
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1')))
        · exact Or.inr (Or.inr h2')
      · have hpeq : p = (v, 1) := Prod.ext hv h1; rw [hpeq, ← hm, N.mate_involutive]
        exact Or.inl rfl
      · have hpeq : p = (v, 2) := Prod.ext hv h2; rw [hpeq]
        rcases affNet_top_mate hN with h1' | h2'
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1')))
        · exact Or.inr (Or.inr h2')
    · rcases ihM hM' hj with h0 | h1 | h2
      · exact Or.inr (Or.inl (by rw [h0]; exact Finset.mem_insert_self v _))
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)))
      · exact Or.inr (Or.inr h2)
    · rcases ihN hN' hj with h0 | h1 | h2
      · exact Or.inr (Or.inl (by rw [h0]; exact Finset.mem_insert_self v _))
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1)))
      · exact Or.inr (Or.inr h2)
  | @abs entry env body v VB _ hk hm _ hcnt hB ihB =>
    rcases Finset.mem_insert.1 hp with hv | hB'
    · have hj3 : p.2 < 3 := by rw [hv, hk] at hj; exact hj
      have hc : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
      rcases hc with h0 | h1 | h2
      · have hpeq : p = (v, 0) := Prod.ext hv h0; rw [hpeq, ← hm, N.mate_involutive]
        exact Or.inl rfl
      · have hpeq : p = (v, 1) := Prod.ext hv h1; rw [hpeq]
        rcases affNet_top_mate hB with h1' | h2'
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h1'))
        · simp only [List.mem_cons] at h2'
          rcases h2' with h2' | h2'
          · exact Or.inr (Or.inl (by rw [h2']; exact Finset.mem_insert_self v _))
          · exact Or.inr (Or.inr h2')
      · have hpeq : p = (v, 2) := Prod.ext hv h2; rw [hpeq]
        obtain ⟨q, hq, hmq⟩ := affNet_bvar_port hB hcnt rfl
        have hm2 : N.mate (v, 2) = q := by rw [← hmq, N.mate_involutive]
        rw [hm2]
        rcases hq with rfl | hqB
        · exact Or.inr (Or.inl (Finset.mem_insert_self v _))
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hqB))
    · rcases ihB hB' hj with h0 | h1 | h2
      · exact Or.inr (Or.inl (by rw [h0]; exact Finset.mem_insert_self v _))
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h1))
      · simp only [List.mem_cons] at h2
        rcases h2 with h2 | h2
        · exact Or.inr (Or.inl (by rw [h2]; exact Finset.mem_insert_self v _))
        · exact Or.inr (Or.inr h2)
  | @dead entry env body arg e VB VA _ hk _ _ _ _ hA ihB ihA =>
    simp only [Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with he | hB' | hA'
    · have h0 : p.2 = 0 := by rw [he, hk] at hj; simp at hj; omega
      have hpeq : p = (e, 0) := Prod.ext he h0; rw [hpeq]
      rcases affNet_top_mate hA with h1 | h2
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1)))
      · exact Or.inr (Or.inr h2)
    · rcases ihB hB' hj with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)))
      · exact Or.inr (Or.inr h2)
    · rcases ihA hA' hj with h0 | h1 | h2
      · exact Or.inr (Or.inl (by rw [h0]; exact Finset.mem_insert_self e _))
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1)))
      · exact Or.inr (Or.inr h2)

/-- Frame-transport lemma for `AffNet`: unchanged nodes, kinds, top wire, and internal wires
preserve `AffNet` in a modified net `N'`, allowing a renamed entry port `e'`. -/
theorem affNet_reentry {Var : Type u} {N N' : DeltaNet Var}
    {V : Finset ℕ} {e e' : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N V e env T)
    (henv : ∀ p ∈ env, p.1 ∉ V)
    (hn : ∀ v ∈ V, v ∈ N'.nodes)
    (hk : ∀ v ∈ V, N'.kind v = N.kind v)
    (htop : N'.mate e' = N.mate e)
    (hin : ∀ v ∈ V, ∀ j < (N.kind v).numPorts,
      (v, j) ≠ N.mate e → N'.mate (v, j) = N.mate (v, j)) :
    AffNet N' V e' env T := by
  induction h generalizing e' with
  | bvar hget hm => exact AffNet.bvar hget (htop.trans hm)
  | fvar _ hk' hm =>
    exact AffNet.fvar (hn _ (Finset.mem_singleton_self _))
      (by rw [hk _ (Finset.mem_singleton_self _), hk']) (htop.trans hm)
  | era _ hk' hm =>
    exact AffNet.era (hn _ (Finset.mem_singleton_self _))
      (by rw [hk _ (Finset.mem_singleton_self _), hk']) (htop.trans hm)
  | @app entry env M Nterm v VM VN _ hk' hm hvM hvN hdisj _ _ ihM ihN =>
    have hv : v ∈ insert v (VM ∪ VN) := Finset.mem_insert_self v _
    exact AffNet.app (hn v hv) (by rw [hk v hv, hk']) (htop.trans hm) hvM hvN hdisj
      (ihM (fun p hp hpM ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
        (fun w hw ↦ hn w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun w hw ↦ hk w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (hin v hv 0 (by simp [hk']) (by rw [hm]; simp))
        (fun w hw j hj _ ↦ hin w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)) j hj
          (by rw [hm]; intro h; exact hvM ((Prod.mk.inj h).1 ▸ hw))))
      (ihN (fun p hp hpN ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
        (fun w hw ↦ hn w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun w hw ↦ hk w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (hin v hv 2 (by simp [hk']) (by rw [hm]; simp))
        (fun w hw j hj _ ↦ hin w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)) j hj
          (by rw [hm]; intro h; exact hvN ((Prod.mk.inj h).1 ▸ hw))))
  | @abs entry env body v VB _ hk' hm hvB hcnt _ ihB =>
    have hv : v ∈ insert v VB := Finset.mem_insert_self v _
    exact AffNet.abs (hn v hv) (by rw [hk v hv, hk']) (htop.trans hm) hvB hcnt
      (ihB (fun p hp hpB ↦ by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hvB hpB
          · exact henv p hp' (Finset.mem_insert_of_mem hpB))
        (fun w hw ↦ hn w (Finset.mem_insert_of_mem hw))
        (fun w hw ↦ hk w (Finset.mem_insert_of_mem hw))
        (hin v hv 1 (by simp [hk']) (by rw [hm]; simp))
        (fun w hw j hj _ ↦ hin w (Finset.mem_insert_of_mem hw) j hj
          (by rw [hm]; intro h; exact hvB ((Prod.mk.inj h).1 ▸ hw))))
  | @dead entry env body arg e_d VB VA _ hk' heB heA hdisj hB _ ihB ihA =>
    have he : e_d ∈ insert e_d (VB ∪ VA) := Finset.mem_insert_self e_d _
    have hme_ne : (e_d, 0) ≠ N.mate entry := by
      intro h; rcases affNet_top_mate hB with h1 | h2
      · rw [← h] at h1; exact heB h1
      · exact henv _ h2 (by rw [← h]; exact he)
    have hwa_ne : ∀ w ∈ VA, ∀ j, (w, j) ≠ N.mate entry := by
      intro w hw j h; rcases affNet_top_mate hB with h1 | h2
      · rw [← h] at h1; exact Finset.disjoint_left.1 hdisj h1 hw
      · exact henv _ h2 (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
    exact AffNet.dead (hn e_d he) (by rw [hk e_d he, hk']) heB heA hdisj
      (ihB (fun p hp hpB ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
        (fun w hw ↦ hn w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun w hw ↦ hk w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        htop
        (fun w hw j hj hne ↦ hin w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)) j hj
          hne))
      (ihA (fun p hp hpA ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
        (fun w hw ↦ hn w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun w hw ↦ hk w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (hin e_d he 0 (by simp [hk']) hme_ne)
        (fun w hw j hj _ ↦ hin w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)) j hj
          (hwa_ne w hw j)))

/-- Inserting an unused port `q` into `env` corresponds to `dbShiftAff`. -/
theorem affNet_dbShift {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env_pre env_suf : List Port} {q : Port} {T : AffTerm Var}
    (h : AffNet N V entry (env_pre ++ env_suf) T) :
    AffNet N V entry (env_pre ++ q :: env_suf) (dbShiftAff env_pre.length T) := by
  generalize heq : env_pre ++ env_suf = env at h
  induction h generalizing env_pre with
  | @bvar entry env i p hget hm =>
    subst heq
    simp only [dbShiftAff]
    by_cases hle : env_pre.length ≤ i
    · simp only [hle, ↓reduceIte]
      refine AffNet.bvar (p := p) ?_ hm
      rw [List.getElem?_append_right (by omega)] at hget ⊢
      have hsub : i + 1 - env_pre.length = (i - env_pre.length) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]; exact hget
    · simp only [hle, ↓reduceIte]
      have hlt : i < env_pre.length := Nat.lt_of_not_le hle
      refine AffNet.bvar (p := p) ?_ hm
      simpa [List.getElem?_append_left hlt] using hget
  | fvar hv hk hm => exact AffNet.fvar hv hk hm
  | era he hk hm => exact AffNet.era he hk hm
  | app hv hk hm hvM hvN hdisj _ _ ihM ihN =>
    exact AffNet.app hv hk hm hvM hvN hdisj (ihM heq) (ihN heq)
  | @abs _ _ body v VB hv hk hm hvB hcnt _ ihB =>
    have hcnt' : countBVarAff 0 (dbShiftAff (env_pre.length + 1) body) = 1 := by
      rw [countBVarAff_dbShiftAff_lt body (env_pre.length + 1) 0 (Nat.zero_lt_succ _), hcnt]
    exact AffNet.abs hv hk hm hvB hcnt' (ihB (env_pre := (v, 2) :: env_pre) (by simp [heq]))
  | dead he hk heB heA hdisj _ _ ihB ihA =>
    exact AffNet.dead he hk heB heA hdisj (ihB heq) (ihA heq)

/-- Transport of `AffNet` along a `NetIso`. -/
theorem affNet_of_netIso {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂)
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N₁ V entry env T) (hentry : N₁.livePort entry) :
    AffNet N₂ (V.image e.toFun) (e.toFun entry.1, entry.2)
      (env.map fun p ↦ (e.toFun p.1, p.2)) T := by
  induction h with
  | @bvar entry env i p hget hm =>
    exact AffNet.bvar (p := (e.toFun p.1, p.2)) (by simp [List.getElem?_map, hget])
      (by simpa [hm] using e.map_mate entry hentry)
  | @fvar entry env x v hv hk hm =>
    simpa [Finset.image_singleton] using
      AffNet.fvar (v := e.toFun v) (e.map_mem v hv) (by rw [e.map_kind v hv, hk])
        (by simpa [hm] using e.map_mate entry hentry)
  | @era entry env ed hed hk hm =>
    simpa [Finset.image_singleton] using
      AffNet.era (e := e.toFun ed) (e.map_mem ed hed) (by rw [e.map_kind ed hed, hk])
        (by simpa [hm] using e.map_mate entry hentry)
  | @app entry env M Nterm v VM VN hv hk hm hvM hvN hdisj hM hN ihM ihN =>
    have hM_sub := affNet_subset_nodes hM
    have hN_sub := affNet_subset_nodes hN
    have hvM' : e.toFun v ∉ VM.image e.toFun := by
      intro hmem; obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hmem
      exact hvM (by rw [← e.left_inv v hv, ← hEq, e.left_inv w (hM_sub hw)]; exact hw)
    have hvN' : e.toFun v ∉ VN.image e.toFun := by
      intro hmem; obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hmem
      exact hvN (by rw [← e.left_inv v hv, ← hEq, e.left_inv w (hN_sub hw)]; exact hw)
    have hdisj' : Disjoint (VM.image e.toFun) (VN.image e.toFun) := by
      rw [Finset.disjoint_left]
      intro x hxM hxN
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.1 hxM
      obtain ⟨w₂, hw₂, hEq⟩ := Finset.mem_image.1 hxN
      have hww : w₁ = w₂ := by rw [← e.left_inv w₁ (hM_sub hw₁), ← hEq, e.left_inv w₂ (hN_sub hw₂)]
      exact Finset.disjoint_left.1 hdisj hw₁ (hww ▸ hw₂)
    have hL0 : N₁.livePort (v, 0) := ⟨hv, by simp [hk]⟩
    have hL2 : N₁.livePort (v, 2) := ⟨hv, by simp [hk]⟩
    simpa [Finset.image_insert, Finset.image_union] using
      AffNet.app (e.map_mem v hv) (by rw [e.map_kind v hv, hk])
        (by simpa [hm] using e.map_mate entry hentry) hvM' hvN' hdisj' (ihM hL0) (ihN hL2)
  | @abs entry env body v VB hv hk hm hvB hcnt hB ihB =>
    have hB_sub := affNet_subset_nodes hB
    have hvB' : e.toFun v ∉ VB.image e.toFun := by
      intro hmem; obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hmem
      exact hvB (by rw [← e.left_inv v hv, ← hEq, e.left_inv w (hB_sub hw)]; exact hw)
    have hL1 : N₁.livePort (v, 1) := ⟨hv, by simp [hk]⟩
    simpa [Finset.image_insert] using
      AffNet.abs (e.map_mem v hv) (by rw [e.map_kind v hv, hk])
        (by simpa [hm] using e.map_mate entry hentry) hvB' hcnt (ihB hL1)
  | @dead entry env body arg ed VB VA hed hk heB heA hdisj hB hA ihB ihA =>
    have hB_sub := affNet_subset_nodes hB
    have hA_sub := affNet_subset_nodes hA
    have heB' : e.toFun ed ∉ VB.image e.toFun := by
      intro hmem; obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hmem
      exact heB (by rw [← e.left_inv ed hed, ← hEq, e.left_inv w (hB_sub hw)]; exact hw)
    have heA' : e.toFun ed ∉ VA.image e.toFun := by
      intro hmem; obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hmem
      exact heA (by rw [← e.left_inv ed hed, ← hEq, e.left_inv w (hA_sub hw)]; exact hw)
    have hdisj' : Disjoint (VB.image e.toFun) (VA.image e.toFun) := by
      rw [Finset.disjoint_left]
      intro x hxB hxA
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.1 hxB
      obtain ⟨w₂, hw₂, hEq⟩ := Finset.mem_image.1 hxA
      have hww : w₁ = w₂ := by rw [← e.left_inv w₁ (hB_sub hw₁), ← hEq, e.left_inv w₂ (hA_sub hw₂)]
      exact Finset.disjoint_left.1 hdisj hw₁ (hww ▸ hw₂)
    have hLe : N₁.livePort (ed, 0) := ⟨hed, by simp [hk]⟩
    simpa [Finset.image_insert, Finset.image_union] using
      AffNet.dead (e.map_mem ed hed) (by rw [e.map_kind ed hed, hk])
        heB' heA' hdisj' (ihB hentry) (ihA hLe)

/-- `AffRootedNet` is invariant under net isomorphism. -/
theorem affRootedNet_of_netIso {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂)
    {T : AffTerm Var} (h : AffRootedNet N₁ T) : AffRootedNet N₂ T := by
  obtain ⟨r, V, hr, hkr, hrV, hnodes, hloops, hnet⟩ := h
  have hV_sub := affNet_subset_nodes hnet
  refine ⟨e.toFun r, V.image e.toFun, e.map_mem r hr, by rw [e.map_kind r hr, hkr], ?_, ?_,
    e.map_loops.symm.trans hloops, ?_⟩
  · intro hmem; obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hmem
    exact hrV (by rw [← e.left_inv r hr, ← hEq, e.left_inv w (hV_sub hw)]; exact hw)
  · ext w; simp only [Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hw
      have hinv := e.inv_mem w hw
      rw [hnodes] at hinv
      rcases Finset.mem_insert.1 hinv with h1 | h2
      · exact Or.inl (by rw [← e.right_inv w hw, h1])
      · exact Or.inr ⟨e.invFun w, h2, e.right_inv w hw⟩
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact e.map_mem r hr
      · exact e.map_mem v (hV_sub hv)
  · exact affNet_of_netIso e hnet ⟨hr, by simp [hkr]⟩

/-! ### Dropping Unused Variables and Linear Substitution on `AffNet` -/

/-- Dropping an unused environment slot (`countBVarAff pre.length T = 0`) preserves `AffNet`. -/
theorem affNet_drop_unused {Var : Type u} {N N' : DeltaNet Var}
    {W : Finset ℕ} {e e' : Port} {pre suf : List Port} {p_drop : Port} {T a : AffTerm Var}
    (ht : AffNet N W e (pre ++ p_drop :: suf) T) (h0 : countBVarAff pre.length T = 0)
    (henv : ∀ p ∈ pre ++ p_drop :: suf, p.1 ∉ W)
    (hn : ∀ w ∈ W, w ∈ N'.nodes) (hk' : ∀ w ∈ W, N'.kind w = N.kind w)
    (htop : N'.mate e' = N.mate e)
    (hin : ∀ w ∈ W, ∀ j < (N.kind w).numPorts,
      (w, j) ≠ N.mate e → N'.mate (w, j) = N.mate (w, j)) :
    AffNet N' W e' (pre ++ suf) (dbSubstAff pre.length a T) := by
  generalize heq : pre ++ p_drop :: suf = eL at ht
  induction ht generalizing pre a e' with
  | @bvar e eL i p hget hme =>
    subst heq
    have hne : i ≠ pre.length := by intro h; subst h; simp [countBVarAff] at h0
    simp only [dbSubstAff, hne, ↓reduceIte]
    by_cases hlt : pre.length < i
    · simp only [hlt, ↓reduceIte]
      refine AffNet.bvar (p := p) ?_ (htop.trans hme)
      rw [List.getElem?_append_right (by omega)] at hget ⊢
      have : i - pre.length = (i - 1 - pre.length) + 1 := by omega
      rw [this, List.getElem?_cons_succ] at hget; exact hget
    · simp only [hlt, ↓reduceIte]
      refine AffNet.bvar (p := p) ?_ (htop.trans hme)
      have hi : i < pre.length := by omega
      rw [List.getElem?_append_left hi] at hget ⊢; exact hget
  | fvar _ hk hme =>
    exact AffNet.fvar (hn _ (Finset.mem_singleton_self _))
      (by rw [hk' _ (Finset.mem_singleton_self _), hk]) (htop.trans hme)
  | era _ hk hme =>
    exact AffNet.era (hn _ (Finset.mem_singleton_self _))
      (by rw [hk' _ (Finset.mem_singleton_self _), hk]) (htop.trans hme)
  | @app e eL L R w WL WR _ hk hme hwL hwR hdj _ _ ihL ihR =>
    subst heq
    simp only [countBVarAff] at h0
    have hw : w ∈ insert w (WL ∪ WR) := Finset.mem_insert_self w _
    have hnp0 : 0 < (N.kind w).numPorts := by simp only [hk, AgentKind.numPorts_fan]; omega
    have hnp2 : 2 < (N.kind w).numPorts := by simp only [hk, AgentKind.numPorts_fan]; omega
    refine AffNet.app (hn w hw) (by rw [hk' w hw, hk]) (htop.trans hme) hwL hwR hdj
      (ihL (by omega)
        (fun p hp hpL ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpL)))
        (fun z hz ↦ hn z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)))
        (fun z hz ↦ hk' z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)))
        (hin w hw 0 hnp0 (by rw [hme]; intro h; exact absurd (Prod.mk.inj h).2 (by omega)))
        (fun z hz j hj _ ↦ hin z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)) j hj
          (by rw [hme]; intro heq'; exact hwL ((Prod.mk.inj heq').1 ▸ hz))) rfl)
      (ihR (by omega)
        (fun p hp hpR ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpR)))
        (fun z hz ↦ hn z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)))
        (fun z hz ↦ hk' z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)))
        (hin w hw 2 hnp2 (by rw [hme]; intro h; exact absurd (Prod.mk.inj h).2 (by omega)))
        (fun z hz j hj _ ↦ hin z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)) j hj
          (by rw [hme]; intro heq'; exact hwR ((Prod.mk.inj heq').1 ▸ hz))) rfl)
  | @abs e eL bd w WB' _ hk hme hwB hcnt0 _ ihbd =>
    subst heq
    simp only [countBVarAff] at h0
    have hw : w ∈ insert w WB' := Finset.mem_insert_self w _
    have hnp1 : 1 < (N.kind w).numPorts := by simp only [hk, AgentKind.numPorts_fan]; omega
    have hcnt' : countBVarAff 0 (dbSubstAff (pre.length + 1) (dbShiftAff 0 a) bd) = 1 := by
      rw [countBVarAff_dbSubstAff_lt bd _ (pre.length + 1) 0 (Nat.zero_lt_succ _),
        h0, zero_mul, add_zero, hcnt0]
    exact AffNet.abs (hn w hw) (by rw [hk' w hw, hk]) (htop.trans hme) hwB hcnt'
      (ihbd (pre := (w, 2) :: pre) (a := dbShiftAff 0 a) h0
        (fun p hp hpB ↦ by
          simp only [List.cons_append, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hwB hpB
          · exact henv p hp' (Finset.mem_insert_of_mem hpB))
        (fun z hz ↦ hn z (Finset.mem_insert_of_mem hz))
        (fun z hz ↦ hk' z (Finset.mem_insert_of_mem hz))
        (hin w hw 1 hnp1 (by rw [hme]; intro h; exact absurd (Prod.mk.inj h).2 (by omega)))
        (fun z hz j hj _ ↦ hin z (Finset.mem_insert_of_mem hz) j hj
          (by rw [hme]; intro heq'; exact hwB ((Prod.mk.inj heq').1 ▸ hz))) (by simp))
  | @dead e eL bd ag ed VB VA _ hk hedB hedA hdj hB _ ihB ihA =>
    subst heq
    simp only [countBVarAff] at h0
    have hed : ed ∈ insert ed (VB ∪ VA) := Finset.mem_insert_self ed _
    have hnp0 : 0 < (N.kind ed).numPorts := by simp only [hk, AgentKind.numPorts_eraser]; omega
    have hme_ne : (ed, 0) ≠ N.mate e := by
      intro h; rcases affNet_top_mate hB with h1 | h2
      · rw [← h] at h1; exact hedB h1
      · exact henv _ h2 (by rw [← h]; exact hed)
    have hwa_ne : ∀ w ∈ VA, ∀ j, (w, j) ≠ N.mate e := by
      intro w hw j h; rcases affNet_top_mate hB with h1 | h2
      · rw [← h] at h1; exact Finset.disjoint_left.1 hdj h1 hw
      · exact henv _ h2 (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
    refine AffNet.dead (hn ed hed) (by rw [hk' ed hed, hk]) hedB hedA hdj
      (ihB (by omega)
        (fun p hp hpB ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
        (fun z hz ↦ hn z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)))
        (fun z hz ↦ hk' z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)))
        htop
        (fun z hz j hj hne ↦ hin z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)) j hj
          hne) rfl)
      (ihA (by omega)
        (fun p hp hpA ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
        (fun z hz ↦ hn z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)))
        (fun z hz ↦ hk' z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)))
        (hin ed hed 0 hnp0 hme_ne)
        (fun z hz j hj _ ↦ hin z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)) j hj
          (hwa_ne z hz j)) rfl)

/-- Linear substitution of an `AffNet` argument `arg` into a unique variable occurrence
`countBVarAff env_pre.length body = 1` bound to port `p_bind`. -/
theorem affNet_subst_var {Var : Type u} {N N' : DeltaNet Var}
    {VB VN : Finset ℕ} {e_old e_new p_var p_bind : Port} {env_pre env_suf : List Port}
    {body arg : AffTerm Var}
    (hB : AffNet N VB e_old (env_pre ++ p_bind :: env_suf) body)
    (hcnt : countBVarAff env_pre.length body = 1)
    (hpv : N.mate p_var = p_bind)
    (harg : AffNet N' VN (if e_old = p_var then e_new else p_var) (env_pre ++ env_suf) arg)
    (hdisj : Disjoint VB VN)
    (hnodes : ∀ v ∈ VB, v ∈ N'.nodes)
    (hkind : ∀ v ∈ VB, N'.kind v = N.kind v)
    (hm_top : e_old ≠ p_var → N'.mate e_new = N.mate e_old)
    (hm_inner : ∀ v ∈ VB, ∀ j < (N.kind v).numPorts,
      (v, j) ≠ N.mate e_old → (v, j) ≠ p_var → N'.mate (v, j) = N.mate (v, j))
    (he_out : e_old.1 ∉ VB)
    (henv_out : ∀ p ∈ env_pre ++ p_bind :: env_suf, p.1 ∉ VB) :
    AffNet N' (VB ∪ VN) e_new (env_pre ++ env_suf) (dbSubstAff env_pre.length arg body) := by
  generalize henv : env_pre ++ p_bind :: env_suf = env at hB
  induction hB generalizing env_pre arg e_new with
  | @bvar e_old env i p hget hm =>
    subst henv
    have hik : i = env_pre.length := by by_contra h; simp [countBVarAff, h] at hcnt
    subst hik
    have hp_eq : p = p_bind := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
      exact Option.some.inj hget.symm
    subst hp_eq
    have heq_pv : e_old = p_var := by
      have := congrArg N.mate (hm.trans hpv.symm)
      rwa [N.mate_involutive, N.mate_involutive] at this
    simp only [heq_pv, ↓reduceIte] at harg
    simpa [dbSubstAff] using harg
  | fvar => simp [countBVarAff] at hcnt
  | era => simp [countBVarAff] at hcnt
  | @app e_old env M Nterm v VM VN_r hv hk hm hvM hvN hdisjMN hM hN ihM ihN =>
    subst henv
    simp only [countBVarAff] at hcnt
    have hdisj_sub : Disjoint VM VN ∧ Disjoint VN_r VN :=
      ⟨Finset.disjoint_of_subset_left
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) hdisj,
       Finset.disjoint_of_subset_left
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) hdisj⟩
    have hv_mem : v ∈ insert v (VM ∪ VN_r) := Finset.mem_insert_self v _
    have hv_not_VN : v ∉ VN := Finset.disjoint_left.1 hdisj hv_mem
    have hpv_ne_old : e_old ≠ p_var := by
      intro h; subst h; rw [hm] at hpv
      exact henv_out p_bind (by simp) (by rw [← congrArg Prod.fst hpv]; exact hv_mem)
    simp only [hpv_ne_old, ↓reduceIte] at harg
    have hget_pb : (env_pre ++ p_bind :: env_suf)[env_pre.length]? = some p_bind := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have hne01 : (v, 0) ≠ N.mate e_old := by
      rw [hm]; intro h; exact absurd (Prod.mk.inj h).2 (by omega)
    have hne21 : (v, 2) ≠ N.mate e_old := by
      rw [hm]; intro h; exact absurd (Prod.mk.inj h).2 (by omega)
    have hnp0 : 0 < (N.kind v).numPorts := by simp only [hk, AgentKind.numPorts_fan]; omega
    have hnp2 : 2 < (N.kind v).numPorts := by simp only [hk, AgentKind.numPorts_fan]; omega
    have hcases : (countBVarAff env_pre.length M = 1 ∧ countBVarAff env_pre.length Nterm = 0) ∨
        (countBVarAff env_pre.length M = 0 ∧ countBVarAff env_pre.length Nterm = 1) := by omega
    rcases hcases with ⟨hM1, hN0⟩ | ⟨hM0, hN1⟩
    · obtain ⟨q, hq, hmq⟩ := affNet_bvar_port hM hM1 hget_pb
      have hpv_eq_q : p_var = q := by
        have := congrArg N.mate (hpv.trans hmq.symm)
        rwa [N.mate_involutive, N.mate_involutive] at this
      have hpv_ne_v2 : (v, 2) ≠ p_var := by
        rw [hpv_eq_q]; rcases hq with rfl | hqM
        · intro h; exact absurd (Prod.mk.inj h).2 (by omega)
        · intro h; exact hvM (by rw [show v = q.1 from congrArg Prod.fst h]; exact hqM)
      have hpv_not_VN_r : ∀ w ∈ VN_r, ∀ j, (w, j) ≠ p_var := by
        rw [hpv_eq_q]; intro w hw j heq
        rcases hq with hq0 | hqM
        · exact hvN ((Prod.mk.inj (heq.trans hq0)).1 ▸ hw)
        · exact Finset.disjoint_left.1 hdisjMN
            (by rw [show w = q.1 from congrArg Prod.fst heq]; exact hqM) hw
      have hN_unch := affNet_drop_unused (a := arg) hN hN0
        (fun p hp hpN ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (hm_inner v hv_mem 2 hnp2 hne21 hpv_ne_v2)
        (fun w hw j hj _ ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
          j hj (by rw [hm]; intro h; exact hvN ((Prod.mk.inj h).1 ▸ hw)) (hpv_not_VN_r w hw j))
      have hargM : AffNet N' VN (if (v, 0) = p_var then (v, 0) else p_var)
          (env_pre ++ env_suf) arg := by
        split_ifs with h0
        · rwa [h0]
        · exact harg
      have hM_rec := ihM (e_new := (v, 0)) hM1 hargM hdisj_sub.1
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun hne ↦ hm_inner v hv_mem 0 hnp0 hne01 hne)
        (fun w hw j hj _ hnpv ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
          j hj (by rw [hm]; intro h; exact hvM ((Prod.mk.inj h).1 ▸ hw)) hnpv) hvM
        (fun p hp hpM ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM))) rfl
      rw [Finset.insert_union, Finset.union_right_comm]
      exact AffNet.app (hnodes v hv_mem) (by rw [hkind v hv_mem, hk])
        ((hm_top hpv_ne_old).trans hm)
        (Finset.notMem_union.2 ⟨hvM, hv_not_VN⟩) hvN
        (Finset.disjoint_union_left.2 ⟨hdisjMN, hdisj_sub.2.symm⟩) hM_rec hN_unch
    · obtain ⟨q, hq, hmq⟩ := affNet_bvar_port hN hN1 hget_pb
      have hpv_eq_q : p_var = q := by
        have := congrArg N.mate (hpv.trans hmq.symm)
        rwa [N.mate_involutive, N.mate_involutive] at this
      have hpv_ne_v0 : (v, 0) ≠ p_var := by
        rw [hpv_eq_q]; rcases hq with rfl | hqN
        · intro h; exact absurd (Prod.mk.inj h).2 (by omega)
        · intro h; exact hvN (by rw [show v = q.1 from congrArg Prod.fst h]; exact hqN)
      have hpv_not_VM : ∀ w ∈ VM, ∀ j, (w, j) ≠ p_var := by
        rw [hpv_eq_q]; intro w hw j heq
        rcases hq with hq2 | hqN
        · exact hvM ((Prod.mk.inj (heq.trans hq2)).1 ▸ hw)
        · exact Finset.disjoint_left.1 hdisjMN hw
            (by rw [show w = q.1 from congrArg Prod.fst heq]; exact hqN)
      have hM_unch := affNet_drop_unused (a := arg) hM hM0
        (fun p hp hpM ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (hm_inner v hv_mem 0 hnp0 hne01 hpv_ne_v0)
        (fun w hw j hj _ ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
          j hj (by rw [hm]; intro h; exact hvM ((Prod.mk.inj h).1 ▸ hw)) (hpv_not_VM w hw j))
      have hargN : AffNet N' VN (if (v, 2) = p_var then (v, 2) else p_var)
          (env_pre ++ env_suf) arg := by
        split_ifs with h2
        · rwa [h2]
        · exact harg
      have hN_rec := ihN (e_new := (v, 2)) hN1 hargN hdisj_sub.2
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun hne ↦ hm_inner v hv_mem 2 hnp2 hne21 hne)
        (fun w hw j hj _ hnpv ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
          j hj (by rw [hm]; intro h; exact hvN ((Prod.mk.inj h).1 ▸ hw)) hnpv) hvN
        (fun p hp hpN ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
        rfl
      rw [Finset.insert_union, Finset.union_assoc]
      exact AffNet.app (hnodes v hv_mem) (by rw [hkind v hv_mem, hk])
        ((hm_top hpv_ne_old).trans hm)
        hvM (Finset.notMem_union.2 ⟨hvN, hv_not_VN⟩)
        (Finset.disjoint_union_right.2 ⟨hdisjMN, hdisj_sub.1⟩) hM_unch hN_rec
  | @abs e_old env bd v VB' hv hk hm hvB hcnt0 hbd ihB =>
    subst henv
    have hv_mem : v ∈ insert v VB' := Finset.mem_insert_self v _
    have hv_not_VN : v ∉ VN := Finset.disjoint_left.1 hdisj hv_mem
    have hdisj' : Disjoint VB' VN :=
      Finset.disjoint_of_subset_left (fun x hx ↦ Finset.mem_insert_of_mem hx) hdisj
    have hpv_ne_old : e_old ≠ p_var := by
      intro h; subst h; rw [hm] at hpv
      exact henv_out p_bind (by simp) (by rw [← congrArg Prod.fst hpv]; exact hv_mem)
    simp only [hpv_ne_old, ↓reduceIte] at harg
    have harg_shift : AffNet N' VN p_var ((v, 2) :: (env_pre ++ env_suf)) (dbShiftAff 0 arg) :=
      affNet_dbShift (env_pre := []) (env_suf := env_pre ++ env_suf) (q := (v, 2)) harg
    have hcnt' : countBVarAff 0 (dbSubstAff (env_pre.length + 1) (dbShiftAff 0 arg) bd) = 1 := by
      rw [countBVarAff_dbSubstAff_lt bd (dbShiftAff 0 arg) (env_pre.length + 1) 0
        (Nat.zero_lt_succ _), countBVarAff_dbShiftAff_eq arg 0, mul_zero, add_zero, hcnt0]
    have hargB : AffNet N' VN (if (v, 1) = p_var then (v, 1) else p_var)
        (((v, 2) :: env_pre) ++ env_suf) (dbShiftAff 0 arg) := by
      split_ifs with h1
      · rwa [h1]
      · exact harg_shift
    have hne10 : (v, 1) ≠ N.mate e_old := by
      rw [hm]; intro h; exact absurd (Prod.mk.inj h).2 (by omega)
    have hnp1 : 1 < (N.kind v).numPorts := by simp only [hk, AgentKind.numPorts_fan]; omega
    have hrec := ihB (env_pre := (v, 2) :: env_pre) (arg := dbShiftAff 0 arg) (e_new := (v, 1))
      hcnt hargB hdisj'
      (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem hw))
      (fun w hw ↦ hkind w (Finset.mem_insert_of_mem hw))
      (fun hne ↦ hm_inner v hv_mem 1 hnp1 hne10 hne)
      (fun w hw j hj _ hnpv ↦ hm_inner w (Finset.mem_insert_of_mem hw) j hj
        (by rw [hm]; intro h; exact hvB ((Prod.mk.inj h).1 ▸ hw)) hnpv) hvB
      (fun p hp hpB ↦ by
        simp only [List.cons_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hvB hpB
        · exact henv_out p hp' (Finset.mem_insert_of_mem hpB)) (by simp)
    rw [Finset.insert_union]
    exact AffNet.abs (hnodes v hv_mem) (by rw [hkind v hv_mem, hk])
      ((hm_top hpv_ne_old).trans hm) (Finset.notMem_union.2 ⟨hvB, hv_not_VN⟩) hcnt' hrec
  | @dead e_old env bd ag ed VB' VA hed hk hedB hedA hdisjBA hB hA ihB ihA =>
    subst henv
    simp only [countBVarAff] at hcnt
    have hdisj_sub : Disjoint VB' VN ∧ Disjoint VA VN :=
      ⟨Finset.disjoint_of_subset_left
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) hdisj,
       Finset.disjoint_of_subset_left
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) hdisj⟩
    have hed_mem : ed ∈ insert ed (VB' ∪ VA) := Finset.mem_insert_self ed _
    have hed_not_VN : ed ∉ VN := Finset.disjoint_left.1 hdisj hed_mem
    have hget_pb : (env_pre ++ p_bind :: env_suf)[env_pre.length]? = some p_bind := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have hnp0 : 0 < (N.kind ed).numPorts := by simp only [hk, AgentKind.numPorts_eraser]; omega
    have hme_ne : (ed, 0) ≠ N.mate e_old := by
      intro h; rcases affNet_top_mate hB with h1 | h2
      · rw [← h] at h1; exact hedB h1
      · exact henv_out _ h2 (by rw [← h]; exact hed_mem)
    have hwa_ne : ∀ w ∈ VA, ∀ j, (w, j) ≠ N.mate e_old := by
      intro w hw j h; rcases affNet_top_mate hB with h1 | h2
      · rw [← h] at h1; exact Finset.disjoint_left.1 hdisjBA h1 hw
      · exact henv_out _ h2
          (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
    have hcases : (countBVarAff env_pre.length bd = 1 ∧ countBVarAff env_pre.length ag = 0) ∨
        (countBVarAff env_pre.length bd = 0 ∧ countBVarAff env_pre.length ag = 1) := by omega
    rcases hcases with ⟨hB1, hA0⟩ | ⟨hB0, hA1⟩
    · obtain ⟨q, hq, hmq⟩ := affNet_bvar_port hB hB1 hget_pb
      have hpv_eq_q : p_var = q := by
        have := congrArg N.mate (hpv.trans hmq.symm)
        rwa [N.mate_involutive, N.mate_involutive] at this
      have hpv_ne_ed0 : (ed, 0) ≠ p_var := by
        rw [hpv_eq_q]; rcases hq with rfl | hqB
        · intro h
          exact he_out (by rw [show q.1 = ed from (congrArg Prod.fst h).symm]; exact hed_mem)
        · intro h; exact hedB (by rw [show ed = q.1 from congrArg Prod.fst h]; exact hqB)
      have hpv_not_VA : ∀ w ∈ VA, ∀ j, (w, j) ≠ p_var := by
        rw [hpv_eq_q]; intro w hw j heq
        rcases hq with rfl | hqB
        · exact he_out (by
            rw [show q.1 = w from (congrArg Prod.fst heq).symm]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
        · exact Finset.disjoint_left.1 hdisjBA
            (by rw [show w = q.1 from congrArg Prod.fst heq]; exact hqB) hw
      have hA_unch := affNet_drop_unused (a := arg) hA hA0
        (fun p hp hpA ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (hm_inner ed hed_mem 0 hnp0 hme_ne hpv_ne_ed0)
        (fun w hw j hj _ ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
          j hj (hwa_ne w hw j) (hpv_not_VA w hw j))
      have hB_rec := ihB (e_new := e_new) hB1 harg hdisj_sub.1
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        hm_top
        (fun w hw j hj hne hnpv ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
          j hj hne hnpv)
        (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
        (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB))) rfl
      rw [Finset.insert_union, Finset.union_right_comm]
      exact AffNet.dead (hnodes ed hed_mem) (by rw [hkind ed hed_mem, hk])
        (Finset.notMem_union.2 ⟨hedB, hed_not_VN⟩) hedA
        (Finset.disjoint_union_left.2 ⟨hdisjBA, hdisj_sub.2.symm⟩) hB_rec hA_unch
    · obtain ⟨q, hq, hmq⟩ := affNet_bvar_port hA hA1 hget_pb
      have hpv_eq_q : p_var = q := by
        have := congrArg N.mate (hpv.trans hmq.symm)
        rwa [N.mate_involutive, N.mate_involutive] at this
      have hpv_ne_old : e_old ≠ p_var := by
        rw [hpv_eq_q]; rcases hq with rfl | hqA
        · intro h; exact he_out (by rw [show e_old.1 = ed from congrArg Prod.fst h]; exact hed_mem)
        · intro h; exact he_out (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (by rw [show e_old.1 = q.1 from congrArg Prod.fst h]; exact hqA)))
      simp only [hpv_ne_old, ↓reduceIte] at harg
      have hpv_not_VB' : ∀ w ∈ VB', ∀ j, (w, j) ≠ p_var := by
        rw [hpv_eq_q]; intro w hw j heq
        rcases hq with hq0 | hqA
        · exact hedB ((Prod.mk.inj (heq.trans hq0)).1 ▸ hw)
        · exact Finset.disjoint_left.1 hdisjBA hw
            (by rw [show w = q.1 from congrArg Prod.fst heq]; exact hqA)
      have hB_unch := affNet_drop_unused (a := arg) hB hB0
        (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (hm_top hpv_ne_old)
        (fun w hw j hj hne ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
          j hj hne (hpv_not_VB' w hw j))
      have hargA : AffNet N' VN (if (ed, 0) = p_var then (ed, 0) else p_var)
          (env_pre ++ env_suf) arg := by
        split_ifs with h0
        · rwa [h0]
        · exact harg
      have hA_rec := ihA (e_new := (ed, 0)) hA1 hargA hdisj_sub.2
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun hne ↦ hm_inner ed hed_mem 0 hnp0 hme_ne hne)
        (fun w hw j hj _ hnpv ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
          j hj (hwa_ne w hw j) hnpv) hedA
        (fun p hp hpA ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
        rfl
      rw [Finset.insert_union, Finset.union_assoc]
      exact AffNet.dead (hnodes ed hed_mem) (by rw [hkind ed hed_mem, hk])
        hedB (Finset.notMem_union.2 ⟨hedA, hed_not_VN⟩)
        (Finset.disjoint_union_right.2 ⟨hdisjBA, hdisj_sub.1⟩) hB_unch hA_rec

/-! ### Dead-Floating Equivalences on `AffNet` -/

/-- Float a `dead` wrapper out of the left child of `app` without changing `V` or `N`. -/
theorem affNet_float_app_left {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {M d R : AffTerm Var}
    (h : AffNet N V entry env (.app (.dead M d) R)) :
    AffNet N V entry env (.dead (.app M R) d) := by
  cases h with
  | @app _ _ _ _ v VM VR hv hkv hmv hvM hvR hdisjMR hM hR =>
    cases hM with
    | @dead _ _ _ _ e VM' VD he hke heM heD hdisjMD hM' hD =>
      have hne : v ≠ e := fun h ↦ hvM (by rw [h]; exact Finset.mem_insert_self e _)
      have hvM' : v ∉ VM' := fun h ↦ hvM (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have heR : e ∉ VR := Finset.disjoint_left.1 hdisjMR (Finset.mem_insert_self e _)
      have hdisjM'R : Disjoint VM' VR := Finset.disjoint_of_subset_left
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) hdisjMR
      have hdisjDR : Disjoint VD VR := Finset.disjoint_of_subset_left
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) hdisjMR
      have hSet : insert v (insert e (VM' ∪ VD) ∪ VR) = insert e (insert v (VM' ∪ VR) ∪ VD) := by
        rw [Finset.insert_union, Finset.insert_comm, Finset.insert_union, Finset.union_right_comm]
      rw [hSet]
      exact AffNet.dead he hke
        (by simp [hne.symm, heM, heR]) heD
        (Finset.disjoint_insert_left.2 ⟨fun h ↦ hvM (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ h)), Finset.disjoint_union_left.2 ⟨hdisjMD, hdisjDR.symm⟩⟩)
        (AffNet.app hv hkv hmv hvM' hvR hdisjM'R hM' hR) hD

/-- Float a `dead` wrapper out of the right child of `app` without changing `V` or `N`. -/
theorem affNet_float_app_right {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {M R d : AffTerm Var}
    (h : AffNet N V entry env (.app M (.dead R d))) :
    AffNet N V entry env (.dead (.app M R) d) := by
  cases h with
  | @app _ _ _ _ v VM VR hv hkv hmv hvM hvR hdisjMR hM hR =>
    cases hR with
    | @dead _ _ _ _ e VR' VD he hke heR heD hdisjRD hR' hD =>
      have hne : v ≠ e := fun h ↦ hvR (by rw [h]; exact Finset.mem_insert_self e _)
      have hvR' : v ∉ VR' := fun h ↦ hvR (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have heM : e ∉ VM := Finset.disjoint_right.1 hdisjMR (Finset.mem_insert_self e _)
      have hdisjMR' : Disjoint VM VR' := Finset.disjoint_of_subset_right
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) hdisjMR
      have hdisjMD : Disjoint VM VD := Finset.disjoint_of_subset_right
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) hdisjMR
      have hSet : insert v (VM ∪ insert e (VR' ∪ VD)) = insert e (insert v (VM ∪ VR') ∪ VD) := by
        rw [Finset.union_insert, Finset.insert_comm, Finset.insert_union, Finset.union_assoc]
      rw [hSet]
      exact AffNet.dead he hke
        (by simp [hne.symm, heM, heR]) heD
        (Finset.disjoint_insert_left.2 ⟨fun h ↦ hvR (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ h)), Finset.disjoint_union_left.2 ⟨hdisjMD, hdisjRD⟩⟩)
        (AffNet.app hv hkv hmv hvM hvR' hdisjMR' hM hR') hD

/-- Float an inner `dead` wrapper out of the `arg` of an outer `dead`. -/
theorem affNet_float_dead_arg {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {body a d : AffTerm Var}
    (h : AffNet N V entry env (.dead body (.dead a d))) :
    AffNet N V entry env (.dead (.dead body d) a) := by
  cases h with
  | @dead _ _ _ _ e₁ VB VA he₁ hke₁ he₁B he₁A hdisjBA hB hA =>
    cases hA with
    | @dead _ _ _ _ e₂ VA' VD he₂ hke₂ he₂A he₂D hdisjAD hA' hD =>
      have hne : e₁ ≠ e₂ := fun h ↦ he₁A (by rw [h]; exact Finset.mem_insert_self e₂ _)
      have he₁A' : e₁ ∉ VA' := fun h ↦ he₁A (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have he₁D : e₁ ∉ VD := fun h ↦ he₁A (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have he₂B : e₂ ∉ VB := Finset.disjoint_right.1 hdisjBA (Finset.mem_insert_self e₂ _)
      have hdisjBA' : Disjoint VB VA' := Finset.disjoint_of_subset_right
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) hdisjBA
      have hdisjBD : Disjoint VB VD := Finset.disjoint_of_subset_right
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) hdisjBA
      have hSet : insert e₁ (VB ∪ insert e₂ (VA' ∪ VD)) =
          insert e₁ (insert e₂ (VB ∪ VD) ∪ VA') := by
        rw [Finset.union_insert, Finset.insert_union, Finset.union_right_comm, Finset.union_assoc]
      rw [hSet]
      exact AffNet.dead he₁ hke₁
        (by simp [hne, he₁B, he₁D]) he₁A'
        (Finset.disjoint_insert_left.2 ⟨he₂A, Finset.disjoint_union_left.2 ⟨hdisjBA',
          hdisjAD.symm⟩⟩)
        (AffNet.dead he₂ hke₂ he₂B he₂D hdisjBD hB hD) hA'

/-- Swap two adjacent `dead` wrappers without changing `V` or `N`. -/
theorem affNet_dead_comm {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {body d₁ d₂ : AffTerm Var}
    (h : AffNet N V entry env (.dead (.dead body d₁) d₂)) :
    AffNet N V entry env (.dead (.dead body d₂) d₁) := by
  cases h with
  | @dead _ _ _ _ e₂ VB VD₂ he₂ hke₂ he₂B he₂D₂ hdisjBD₂ hB hD₂ =>
    cases hB with
    | @dead _ _ _ _ e₁ VB' VD₁ he₁ hke₁ he₁B he₁D₁ hdisjBD₁ hB' hD₁ =>
      have hne : e₂ ≠ e₁ := fun h ↦ he₂B (by rw [h]; exact Finset.mem_insert_self e₁ _)
      have he₂B' : e₂ ∉ VB' := fun h ↦ he₂B (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have he₂D₁ : e₂ ∉ VD₁ := fun h ↦ he₂B (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have he₁D₂ : e₁ ∉ VD₂ := Finset.disjoint_left.1 hdisjBD₂ (Finset.mem_insert_self e₁ _)
      have hdisjB'D₂ : Disjoint VB' VD₂ := Finset.disjoint_of_subset_left
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) hdisjBD₂
      have hdisjD₁D₂ : Disjoint VD₁ VD₂ := Finset.disjoint_of_subset_left
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) hdisjBD₂
      have hSet : insert e₂ (insert e₁ (VB' ∪ VD₁) ∪ VD₂) =
          insert e₁ (insert e₂ (VB' ∪ VD₂) ∪ VD₁) := by
        rw [Finset.insert_union, Finset.insert_comm, Finset.insert_union, Finset.union_right_comm]
      rw [hSet]
      exact AffNet.dead he₁ hke₁
        (by simp [hne.symm, he₁B, he₁D₂]) he₁D₁
        (Finset.disjoint_insert_left.2 ⟨he₂D₁, Finset.disjoint_union_left.2 ⟨hdisjBD₁,
          hdisjD₁D₂.symm⟩⟩)
        (AffNet.dead he₂ hke₂ he₂B' he₂D₂ hdisjB'D₂ hB' hD₂) hD₁

/-- Float a `dead` wrapper out of `abs` when its dead argument does not mention `bvar 0`. -/
theorem affNet_float_abs {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {body d : AffTerm Var}
    (h : AffNet N V entry env (.abs (.dead body d))) (h0 : countBVarAff 0 d = 0)
    (henv : ∀ p ∈ env, p.1 ∉ V) :
    AffNet N V entry env (.dead (.abs body) (dbSubstAff 0 .era d)) := by
  cases h with
  | @abs _ _ _ v VB hv hkv hmv hvB hcnt hB =>
    cases hB with
    | @dead _ _ _ _ e VB' VD he hke heB heD hdisjBD hB' hD =>
      simp only [countBVarAff] at hcnt
      have hcntB' : countBVarAff 0 body = 1 := by omega
      have hne : v ≠ e := fun h ↦ hvB (by rw [h]; exact Finset.mem_insert_self e _)
      have hvB' : v ∉ VB' := fun h ↦ hvB (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have hvD : v ∉ VD := fun h ↦ hvB (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have hD' : AffNet N VD (e, 0) env (dbSubstAff 0 .era d) :=
        affNet_drop_unused (pre := []) (suf := env) (p_drop := (v, 2)) hD h0
          (fun p hp hpD ↦ by
            simp only [List.nil_append, List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact hvD hpD
            · exact henv p hp' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ hpD))))
          (fun w hw ↦ affNet_subset_nodes hD hw) (fun _ _ ↦ rfl) rfl (fun _ _ _ _ _ ↦ rfl)
      have hSet : insert v (insert e (VB' ∪ VD)) = insert e (insert v VB' ∪ VD) := by
        rw [Finset.insert_comm, Finset.insert_union]
      rw [hSet]
      exact AffNet.dead he hke
        (by simp [hne.symm, heB]) heD
        (Finset.disjoint_insert_left.2 ⟨hvD, hdisjBD⟩)
        (AffNet.abs hv hkv hmv hvB' hcntB' hB') hD'

section AffineTreeAPI

variable {Var : Type u}

/-- `countBVarAff` on a bound variable. -/
@[simp] theorem countBVarAff_bvar (k i : ℕ) :
    countBVarAff k (AffTerm.bvar i : AffTerm Var) = if i = k then 1 else 0 := rfl

/-- `countBVarAff` on a free variable. -/
@[simp] theorem countBVarAff_fvar (k : ℕ) (x : Var) : countBVarAff k (AffTerm.fvar x) = 0 := rfl

/-- `countBVarAff` on `.era`. -/
@[simp] theorem countBVarAff_era (k : ℕ) : countBVarAff k (AffTerm.era : AffTerm Var) = 0 := rfl

/-- `countBVarAff` on an application. -/
@[simp] theorem countBVarAff_app (k : ℕ) (l r : AffTerm Var) :
    countBVarAff k (.app l r) = countBVarAff k l + countBVarAff k r := rfl

/-- `countBVarAff` on an abstraction. -/
@[simp] theorem countBVarAff_abs (k : ℕ) (body : AffTerm Var) :
    countBVarAff k (.abs body) = countBVarAff (k + 1) body := rfl

/-- `countBVarAff` on a `.dead` wrapper. -/
@[simp] theorem countBVarAff_dead (k : ℕ) (body arg : AffTerm Var) :
    countBVarAff k (.dead body arg) = countBVarAff k body + countBVarAff k arg := rfl

/-- `liveTerm` on a bound variable. -/
@[simp] theorem liveTerm_bvar (i : ℕ) : liveTerm (AffTerm.bvar i : AffTerm Var) = .bvar i := rfl

/-- `liveTerm` on a free variable. -/
@[simp] theorem liveTerm_fvar (x : Var) : liveTerm (AffTerm.fvar x) = .fvar x := rfl

/-- `liveTerm` on `.era`. -/
@[simp] theorem liveTerm_era : liveTerm (AffTerm.era : AffTerm Var) = .bvar 0 := rfl

/-- `liveTerm` on an application. -/
@[simp] theorem liveTerm_app (l r : AffTerm Var) :
    liveTerm (.app l r) = .app (liveTerm l) (liveTerm r) := rfl

/-- `liveTerm` on an abstraction. -/
@[simp] theorem liveTerm_abs (body : AffTerm Var) :
    liveTerm (.abs body) = .abs (liveTerm body) := rfl

/-- `liveTerm` on a `.dead` wrapper. -/
@[simp] theorem liveTerm_dead (body arg : AffTerm Var) :
    liveTerm (.dead body arg) = liveTerm body := rfl

/-- `toAffTerm` on a bound variable. -/
@[simp] theorem toAffTerm_bvar (i : ℕ) : toAffTerm (Term.bvar i : Term Var) = .bvar i := rfl

/-- `toAffTerm` on a free variable. -/
@[simp] theorem toAffTerm_fvar (x : Var) : toAffTerm (Term.fvar x) = .fvar x := rfl

/-- `toAffTerm` on an application. -/
@[simp] theorem toAffTerm_app (l r : Term Var) :
    toAffTerm (.app l r) = .app (toAffTerm l) (toAffTerm r) := rfl

/-- `toAffTerm` on an abstraction. -/
theorem toAffTerm_abs (body : Term Var) :
    toAffTerm (.abs body) =
      if countBVar 0 body = 0 then .abs (.dead (toAffTerm body) (.bvar 0))
      else .abs (toAffTerm body) := rfl

/-- `dbSubstAff` on a bound variable. -/
@[simp] theorem dbSubstAff_bvar (k i : ℕ) (arg : AffTerm Var) :
    dbSubstAff k arg (.bvar i) =
      if i = k then arg else if k < i then .bvar (i - 1) else .bvar i := rfl

/-- `dbSubstAff` on a free variable. -/
@[simp] theorem dbSubstAff_fvar (k : ℕ) (arg : AffTerm Var) (x : Var) :
    dbSubstAff k arg (.fvar x) = .fvar x := rfl

/-- `dbSubstAff` on `.era`. -/
@[simp] theorem dbSubstAff_era (k : ℕ) (arg : AffTerm Var) :
    dbSubstAff k arg .era = .era := rfl

/-- `dbSubstAff` on an application. -/
@[simp] theorem dbSubstAff_app (k : ℕ) (arg l r : AffTerm Var) :
    dbSubstAff k arg (.app l r) = .app (dbSubstAff k arg l) (dbSubstAff k arg r) := rfl

/-- `dbSubstAff` on an abstraction. -/
@[simp] theorem dbSubstAff_abs (k : ℕ) (arg body : AffTerm Var) :
    dbSubstAff k arg (.abs body) = .abs (dbSubstAff (k + 1) (dbShiftAff 0 arg) body) := rfl

/-- `dbSubstAff` on a `.dead` wrapper. -/
@[simp] theorem dbSubstAff_dead (k : ℕ) (arg body a : AffTerm Var) :
    dbSubstAff k arg (.dead body a) = .dead (dbSubstAff k arg body) (dbSubstAff k arg a) := rfl

/-- `LiveNoEra` on a bound variable. -/
@[simp] theorem liveNoEra_bvar (i : ℕ) : LiveNoEra (AffTerm.bvar i : AffTerm Var) := trivial

/-- `LiveNoEra` on a free variable. -/
@[simp] theorem liveNoEra_fvar (x : Var) : LiveNoEra (AffTerm.fvar x) := trivial

/-- `LiveNoEra` is false on `.era`. -/
@[simp] theorem liveNoEra_era : ¬ LiveNoEra (AffTerm.era : AffTerm Var) := id

/-- `LiveNoEra` on an application. -/
theorem liveNoEra_app_iff (l r : AffTerm Var) :
    LiveNoEra (.app l r) ↔ LiveNoEra l ∧ LiveNoEra r := Iff.rfl

/-- `LiveNoEra` on an abstraction. -/
@[simp] theorem liveNoEra_abs (body : AffTerm Var) :
    LiveNoEra (.abs body) ↔ LiveNoEra body := Iff.rfl

/-- `LiveNoEra` on a `.dead` wrapper. -/
@[simp] theorem liveNoEra_dead (body arg : AffTerm Var) :
    LiveNoEra (.dead body arg) ↔ LiveNoEra body := Iff.rfl

end AffineTreeAPI

end Papers.arxiv_2505_20314

end

