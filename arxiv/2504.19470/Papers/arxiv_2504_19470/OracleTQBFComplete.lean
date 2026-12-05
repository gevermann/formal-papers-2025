module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.OracleTQBFMembership
import Papers.arxiv_2504_19470.OracleConfigEncoding

import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Formula
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Correctness
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Run
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Relativized `TQBF` Completeness for `PSPACE` (Lemma 3.1)

This module completes **Lemma 3.1** of Agarwal and Kundu, *Non-Standard Oracles for Bounded-Error
Complexity Classes* (`arXiv:2504.19470`): every `A ∈ PSPACEWithOracle O` reduces via an
oracle-independent polynomial-time reduction to `OracleTQBF O`, establishing `PSPACE^O`-completeness
of `OracleTQBF O` for every classical oracle `O`.

## Main results

* `Papers.arxiv_2504_19470.exists_polyTime_reduction_to_OracleTQBF`: oracle-independent uniform
  polynomial-time reduction from any `OracleSpaceMachine` to `OracleTQBF`.
* `Papers.arxiv_2504_19470.OracleTQBF_pspaceHard`: `PSPACE^O`-hardness of `OracleTQBF O`.
* `Papers.arxiv_2504_19470.OracleTQBF_pspaceComplete`: combined relativized `PSPACE^O`
  completeness of `OracleTQBF O` for every classical oracle `O`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Complexity Cslib.Logic.PL Cslib.Reachability Turing Turing.MultiTapeTM

/-! ### Relativized Hardness: `PSPACE^O` Reduces Uniformly to `OracleTQBF O` -/

private def OracleQBF.exs : List ℕ → OracleQBF → OracleQBF
  | [], φ => φ
  | v :: vs, φ => .ex v (OracleQBF.exs vs φ)

private def OracleQBF.alls : List ℕ → OracleQBF → OracleQBF
  | [], φ => φ
  | v :: vs, φ => .all v (OracleQBF.alls vs φ)

private def OracleQBF.conj : List OracleQBF → OracleQBF
  | [] => .top
  | φ :: l => .and φ (OracleQBF.conj l)

private def OracleQBF.imp (φ ψ : OracleQBF) : OracleQBF := .or (.not φ) ψ

private def OracleQBF.iff (φ ψ : OracleQBF) : OracleQBF :=
  .or (.and φ ψ) (.and (.not φ) (.not ψ))

private def OracleQBF.lit (v : ℕ) (b : Bool) : OracleQBF :=
  if b then .var v else .not (.var v)

private def OracleQBF.ofClause : Clause ℕ → OracleQBF
  | [] => .bot
  | l :: c => .or (OracleQBF.lit l.1 l.2) (OracleQBF.ofClause c)

private def OracleQBF.ofCNF : CNF ℕ → OracleQBF
  | [] => .top
  | c :: φ => .and (OracleQBF.ofClause c) (OracleQBF.ofCNF φ)

private theorem evalOracleQBF_exs_eq_true (O : ClassicalOracle) (vs : List ℕ) (φ : OracleQBF)
    (σ : ℕ → Bool) :
    evalOracleQBF O σ (OracleQBF.exs vs φ) = true ↔
      ∃ τ : ℕ → Bool, (∀ x ∉ vs, τ x = σ x) ∧ evalOracleQBF O τ φ = true := by
  induction vs generalizing σ with
  | nil =>
    simp only [OracleQBF.exs, List.not_mem_nil, not_false_eq_true, forall_const]
    exact ⟨fun h => ⟨σ, fun _ => rfl, h⟩, fun ⟨τ, hτ, h⟩ => (funext hτ) ▸ h⟩
  | cons v vs ih =>
    simp only [OracleQBF.exs,
      evalOracleQBF_ex,
        Bool.or_eq_true, ih, List.mem_cons, not_or]
    constructor
    · rintro (⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩) <;>
        exact ⟨τ, fun x ⟨hxv, hxvs⟩ => by rw [hτ x hxvs, Function.update_of_ne hxv], h⟩
    · rintro ⟨τ, hτ, h⟩
      cases hv : τ v
      · exact Or.inl ⟨τ, fun x hx => by
          by_cases hxv : x = v
          · subst hxv; simp [hv]
          · rw [Function.update_of_ne hxv]; exact hτ x ⟨hxv, hx⟩, h⟩
      · exact Or.inr ⟨τ, fun x hx => by
          by_cases hxv : x = v
          · subst hxv; simp [hv]
          · rw [Function.update_of_ne hxv]; exact hτ x ⟨hxv, hx⟩, h⟩

private theorem evalOracleQBF_alls_eq_true (O : ClassicalOracle) (vs : List ℕ) (φ : OracleQBF)
    (σ : ℕ → Bool) :
    evalOracleQBF O σ (OracleQBF.alls vs φ) = true ↔
      ∀ τ : ℕ → Bool, (∀ x ∉ vs, τ x = σ x) → evalOracleQBF O τ φ = true := by
  induction vs generalizing σ with
  | nil =>
    simp only [OracleQBF.alls, List.not_mem_nil, not_false_eq_true, forall_const]
    exact ⟨fun h τ hτ => (funext hτ).symm ▸ h, fun h => h σ fun _ => rfl⟩
  | cons v vs ih =>
    simp only [OracleQBF.alls,
      evalOracleQBF_all,
        Bool.and_eq_true, ih, List.mem_cons, not_or]
    constructor
    · rintro ⟨hf, ht⟩ τ hτ
      cases hv : τ v
      · exact hf τ fun x hx => by
          by_cases hxv : x = v
          · subst hxv; simp [hv]
          · rw [Function.update_of_ne hxv]; exact hτ x ⟨hxv, hx⟩
      · exact ht τ fun x hx => by
          by_cases hxv : x = v
          · subst hxv; simp [hv]
          · rw [Function.update_of_ne hxv]; exact hτ x ⟨hxv, hx⟩
    · intro h
      refine ⟨fun τ hτ => h τ fun x ⟨hxv, hxvs⟩ => ?_, fun τ hτ => h τ fun x ⟨hxv, hxvs⟩ => ?_⟩
      · rw [hτ x hxvs, Function.update_of_ne hxv]
      · rw [hτ x hxvs, Function.update_of_ne hxv]

private theorem evalOracleQBF_conj (O : ClassicalOracle) (σ : ℕ → Bool) (l : List OracleQBF) :
    evalOracleQBF O σ (OracleQBF.conj l) = l.all (evalOracleQBF O σ) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [OracleQBF.conj,
    evalOracleQBF_and,
      ih]

private theorem evalOracleQBF_ofCNF (O : ClassicalOracle) (σ : ℕ → Bool) (φ : CNF ℕ) :
    evalOracleQBF O σ (OracleQBF.ofCNF φ) = φ.eval σ := by
  have hc (c : Clause ℕ) : evalOracleQBF O σ (OracleQBF.ofClause c) = c.eval σ := by
    induction c with
    | nil => rfl
    | cons l c ih =>
      simp only [OracleQBF.ofClause,
        evalOracleQBF_or,
          ih, Clause.eval, List.any_cons]
      cases hl : l.2 <;> simp [OracleQBF.lit, evalOracleQBF_var,
        evalOracleQBF_not,
          Literal.eval, hl]
  induction φ with
  | nil => rfl
  | cons c φ ih => simp [OracleQBF.ofCNF,
    evalOracleQBF_and,
      hc, ih, CNF.eval]

private theorem tokens_exs (vs : List ℕ) (φ : OracleQBF) :
    (OracleQBF.exs vs φ).tokens = vs.map (fun v => (.ex, [v])) ++ φ.tokens := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => simp [OracleQBF.exs,
      OracleQBF.tokens_ex, ih]

private theorem tokens_alls (vs : List ℕ) (φ : OracleQBF) :
    (OracleQBF.alls vs φ).tokens = vs.map (fun v => (.all, [v])) ++ φ.tokens := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => simp [OracleQBF.alls,
      OracleQBF.tokens_all, ih]

private theorem tokens_conj (l : List OracleQBF) :
    (OracleQBF.conj l).tokens = l.flatMap (fun φ => (.and, []) :: φ.tokens) ++ [(.top, [])] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [OracleQBF.conj,
    OracleQBF.tokens_and,
      ih]

private theorem tokens_ofCNF (φ : CNF ℕ) :
    (OracleQBF.ofCNF φ).tokens =
      φ.flatMap (fun c => (.and, []) ::
        (c.flatMap (fun l => (.or, []) :: (OracleQBF.lit l.1 l.2).tokens) ++ [(.bot, [])])) ++
      [(.top, [])] := by
  have hc (c : Clause ℕ) : (OracleQBF.ofClause c).tokens =
      c.flatMap (fun l => (.or, []) :: (OracleQBF.lit l.1 l.2).tokens) ++ [(.bot, [])] := by
    induction c with
    | nil => rfl
    | cons _ _ ih => simp [OracleQBF.ofClause,
      OracleQBF.tokens_or,
        ih]
  induction φ with
  | nil => rfl
  | cons _ _ ih => simp [OracleQBF.ofCNF,
    OracleQBF.tokens_and,
      hc, ih]

-- Polynomial-time constructors for `encOracleQBF`.

private theorem computableInPolyTime_of_oracleTokens {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → OracleQBF} {l : γ → List OracleQBFToken}
    (hl : ComputableInPolyTime l encIn (encList encOracleQBFToken))
    (h : ∀ x, (f x).tokens = l x) :
    ComputableInPolyTime f encIn encOracleQBF :=
  hl.of_enc_eq fun x => congrArg (encList encOracleQBFToken) (h x)

@[local fun_prop] private theorem pt_oracleTokens :
    ComputableInPolyTime OracleQBF.tokens encOracleQBF (encList encOracleQBFToken) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop] private theorem pt_oVar {γ : Type} {encIn : γ ↪ List Bool} {v : γ → ℕ}
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => OracleQBF.var (v x)) encIn encOracleQBF :=
  computableInPolyTime_of_oracleTokens (l := fun x => [(.var, [v x])]) (by fun_prop) fun _ => rfl

@[local fun_prop] private theorem pt_oNot {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → OracleQBF}
    (hφ : ComputableInPolyTime φ encIn encOracleQBF) :
    ComputableInPolyTime (fun x => OracleQBF.not (φ x)) encIn encOracleQBF :=
  computableInPolyTime_of_oracleTokens (l := fun x => (.not, []) :: (φ x).tokens) (by fun_prop)
    fun _ => rfl

@[local fun_prop] private theorem pt_oAnd {γ : Type} {encIn : γ ↪ List Bool}
    {φ ψ : γ → OracleQBF}
    (hφ : ComputableInPolyTime φ encIn encOracleQBF)
    (hψ : ComputableInPolyTime ψ encIn encOracleQBF) :
    ComputableInPolyTime (fun x => OracleQBF.and (φ x) (ψ x)) encIn encOracleQBF :=
  computableInPolyTime_of_oracleTokens (l := fun x => (.and, []) :: ((φ x).tokens ++ (ψ x).tokens))
    (by fun_prop) fun _ => rfl

@[local fun_prop] private theorem pt_oOr {γ : Type} {encIn : γ ↪ List Bool}
    {φ ψ : γ → OracleQBF}
    (hφ : ComputableInPolyTime φ encIn encOracleQBF)
    (hψ : ComputableInPolyTime ψ encIn encOracleQBF) :
    ComputableInPolyTime (fun x => OracleQBF.or (φ x) (ψ x)) encIn encOracleQBF :=
  computableInPolyTime_of_oracleTokens (l := fun x => (.or, []) :: ((φ x).tokens ++ (ψ x).tokens))
    (by fun_prop) fun _ => rfl

@[local fun_prop] private theorem pt_oOracle {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ}
    (hvs : ComputableInPolyTime vs encIn (encList encNat)) :
    ComputableInPolyTime (fun x => OracleQBF.oracle (vs x)) encIn encOracleQBF :=
  computableInPolyTime_of_oracleTokens (l := fun x => [(.oracle, vs x)]) (by fun_prop) fun _ => rfl

@[local fun_prop] private theorem pt_oExs {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {φ : γ → OracleQBF}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hφ : ComputableInPolyTime φ encIn encOracleQBF) :
    ComputableInPolyTime (fun x => OracleQBF.exs (vs x) (φ x)) encIn encOracleQBF :=
  computableInPolyTime_of_oracleTokens
    (l := fun x => (vs x).map (fun v => (.ex, [v])) ++ (φ x).tokens) (by fun_prop)
    fun _ => tokens_exs ..

@[local fun_prop] private theorem pt_oAlls {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {φ : γ → OracleQBF}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hφ : ComputableInPolyTime φ encIn encOracleQBF) :
    ComputableInPolyTime (fun x => OracleQBF.alls (vs x) (φ x)) encIn encOracleQBF :=
  computableInPolyTime_of_oracleTokens
    (l := fun x => (vs x).map (fun v => (.all, [v])) ++ (φ x).tokens) (by fun_prop)
    fun _ => tokens_alls ..

@[local fun_prop] private theorem pt_oConj {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List OracleQBF}
    (hl : ComputableInPolyTime l encIn (encList encOracleQBF)) :
    ComputableInPolyTime (fun x => OracleQBF.conj (l x)) encIn encOracleQBF :=
  computableInPolyTime_of_oracleTokens
    (l := fun x => (l x).flatMap (fun φ => (.and, []) :: φ.tokens) ++ [(.top, [])])
    (by fun_prop) fun _ => tokens_conj ..

@[local fun_prop] private theorem pt_oImp {γ : Type} {encIn : γ ↪ List Bool}
    {φ ψ : γ → OracleQBF}
    (hφ : ComputableInPolyTime φ encIn encOracleQBF)
    (hψ : ComputableInPolyTime ψ encIn encOracleQBF) :
    ComputableInPolyTime (fun x => OracleQBF.imp (φ x) (ψ x)) encIn encOracleQBF := by
  unfold OracleQBF.imp; fun_prop

@[local fun_prop] private theorem pt_oIff {γ : Type} {encIn : γ ↪ List Bool}
    {φ ψ : γ → OracleQBF}
    (hφ : ComputableInPolyTime φ encIn encOracleQBF)
    (hψ : ComputableInPolyTime ψ encIn encOracleQBF) :
    ComputableInPolyTime (fun x => OracleQBF.iff (φ x) (ψ x)) encIn encOracleQBF := by
  unfold OracleQBF.iff; fun_prop

@[local fun_prop] private theorem pt_oLit {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → ℕ} {b : γ → Bool}
    (hv : ComputableInPolyTime v encIn encNat)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => OracleQBF.lit (v x) (b x)) encIn encOracleQBF := by
  unfold OracleQBF.lit; fun_prop

@[local fun_prop] private theorem pt_oOfCNF {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn (encCNFOver encNat)) :
    ComputableInPolyTime (fun x => OracleQBF.ofCNF (φ x)) encIn encOracleQBF :=
  have hφ' : ComputableInPolyTime φ encIn (encList (encList (encPair encNat encBool))) := hφ
  computableInPolyTime_of_oracleTokens
    (l := fun x => (φ x).flatMap (fun c => (.and, []) ::
      (c.flatMap (fun l => (.or, []) :: (OracleQBF.lit l.1 l.2).tokens) ++ [(.bot, [])])) ++
      [(.top, [])])
    (by fun_prop) fun _ => tokens_ofCNF _

-- Savitch midpoint formulas for `OracleQBF` over `TQBF.blockVar`.
private def oEqBlock (w k i k' i' : ℕ) : OracleQBF :=
  OracleQBF.conj ((List.range w).map fun j =>
    OracleQBF.iff (.var (TQBF.blockVar k i j)) (.var (TQBF.blockVar k' i' j)))

private def oIsBlock (w k i : ℕ) (u : List Bool) : OracleQBF :=
  OracleQBF.conj ((List.range w).map fun j =>
    OracleQBF.lit (TQBF.blockVar k i j) (u.getD j false))

private def oHalves (w i : ℕ) : OracleQBF :=
  .or (.and (oEqBlock w 0 i 0 (i + 1)) (oEqBlock w 1 i 2 (i + 1)))
    (.and (oEqBlock w 0 i 2 (i + 1)) (oEqBlock w 1 i 1 (i + 1)))

private def oMidpoint (w : ℕ) (base : OracleQBF) : ℕ → OracleQBF
  | 0 => base
  | i + 1 => OracleQBF.exs (TQBF.blockVars w 2 (i + 1))
      (OracleQBF.alls (TQBF.blockVars w 0 i ++ TQBF.blockVars w 1 i)
        (OracleQBF.imp (oHalves w i) (oMidpoint w base i)))

private def oSavitchFormula (w d : ℕ) (base : OracleQBF) (u v : List Bool) : OracleQBF :=
  OracleQBF.exs (TQBF.blockVars w 0 d ++ TQBF.blockVars w 1 d)
    (.and (oIsBlock w 0 d u) (.and (oIsBlock w 1 d v) (oMidpoint w base d)))

private theorem evalOracleQBF_oEqBlock (O : ClassicalOracle) (σ : ℕ → Bool) (w k i k' i' : ℕ) :
    evalOracleQBF O σ (oEqBlock w k i k' i') =
      decide (TQBF.block σ w k i = TQBF.block σ w k' i') := by
  simp only [oEqBlock, evalOracleQBF_conj, List.all_map, TQBF.block, TQBF.blockVars, List.map_map]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.map_inj_left]
  simp only [Function.comp_apply, OracleQBF.iff, evalOracleQBF_var,
    evalOracleQBF_not, evalOracleQBF_and, evalOracleQBF_or,
      List.mem_range]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  cases σ (TQBF.blockVar k i j) <;> cases σ (TQBF.blockVar k' i' j) <;> simp

private theorem evalOracleQBF_oIsBlock (O : ClassicalOracle) (σ : ℕ → Bool) {w : ℕ} (k i : ℕ)
    {u : List Bool} (hu : u.length = w) :
    evalOracleQBF O σ (oIsBlock w k i u) = decide (TQBF.block σ w k i = u) := by
  have hu' : u = (List.range w).map fun j => u.getD j false :=
    List.ext_getElem (by simp [hu]) fun j h₁ _ => by simp [List.getD_eq_getElem?_getD, h₁]
  simp only [oIsBlock, evalOracleQBF_conj, List.all_map, TQBF.block, TQBF.blockVars, List.map_map]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  conv_rhs => rw [hu', List.map_inj_left]
  simp only [Function.comp_apply, List.mem_range]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  cases h1 : u.getD j false <;> cases h2 : σ (TQBF.blockVar k i j) <;>
    simp [OracleQBF.lit, evalOracleQBF_var, evalOracleQBF_not,
        h2]

private theorem exists_agree_list (σ : ℕ → Bool) {vs : List ℕ} (hvs : vs.Nodup) {bs : List Bool}
    (hbs : bs.length = vs.length) : ∃ τ, (∀ x ∉ vs, τ x = σ x) ∧ vs.map τ = bs := by
  classical
  refine ⟨fun x => if x ∈ vs then bs.getD (vs.idxOf x) false else σ x, fun x hx => by simp [hx], ?_⟩
  refine List.ext_getElem (by simp [hbs]) fun j _ h₂ => ?_
  simp only [List.getElem_map, List.getElem_mem, ite_true, hvs.idxOf_getElem,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

private theorem evalOracleQBF_oMidpoint (O : ClassicalOracle) {e : List Bool → List Bool → Bool}
    {w : ℕ} {base : OracleQBF}
    (hbase : ∀ σ, evalOracleQBF O σ base = reach e w 0 (TQBF.block σ w 0 0) (TQBF.block σ w 1 0))
    (i : ℕ) (σ : ℕ → Bool) :
    evalOracleQBF O σ (oMidpoint w base i) =
      reach e w i (TQBF.block σ w 0 i) (TQBF.block σ w 1 i) := by
  induction i generalizing σ with
  | zero => exact hbase σ
  | succ i ih =>
    have hvar_mem {k k' a a' j : ℕ} (hk : k < 3) (hk' : k' < 3) :
        TQBF.blockVar k a j ∈ TQBF.blockVars w k' a' ↔ k = k' ∧ a = a' ∧ j < w := by
      simp only [TQBF.blockVars, List.mem_map, List.mem_range]
      refine ⟨fun ⟨j', hj', h⟩ => ?_, fun ⟨rfl, rfl, hj⟩ => ⟨j, hj, rfl⟩⟩
      obtain ⟨rfl, rfl, rfl⟩ := TQBF.blockVar_inj hk' hk h
      exact ⟨rfl, rfl, hj'⟩
    have hblock_agree {σ₁ τ₁ : ℕ → Bool} {vs : List ℕ} (h : ∀ x ∉ vs, τ₁ x = σ₁ x) {k a : ℕ}
        (hvs : ∀ j < w, TQBF.blockVar k a j ∉ vs) :
        TQBF.block τ₁ w k a = TQBF.block σ₁ w k a := by
      simp only [TQBF.block, TQBF.blockVars, List.map_map]
      exact List.map_inj_left.mpr fun j hj => h _ (hvs j (List.mem_range.mp hj))
    have hlow (k : ℕ) (hk : k < 3) {j : ℕ} (_ : j < w)
        (h : TQBF.blockVar k (i + 1) j ∈ TQBF.blockVars w 0 i ++ TQBF.blockVars w 1 i) : False := by
      rcases List.mem_append.mp h with h | h <;>
        exact absurd ((hvar_mem hk (by omega)).mp h).2.1 (by omega)
    have hmid (k : ℕ) (_ : k < 2) {j : ℕ} (_ : j < w)
        (h : TQBF.blockVar k (i + 1) j ∈ TQBF.blockVars w 2 (i + 1)) : False := by
      rw [hvar_mem (by omega) (by omega)] at h; omega
    have hnodup2 : (TQBF.blockVars w 2 (i + 1)).Nodup :=
      List.nodup_range.map fun _ _ h => (TQBF.blockVar_inj (by omega) (by omega) h).2.2
    rw [Bool.eq_iff_iff, oMidpoint, evalOracleQBF_exs_eq_true]
    simp only [reach, List.any_eq_true, Bool.and_eq_true, Cslib.BitString.mem_enumList]
    constructor
    · rintro ⟨τ₁, hτ₁, h⟩
      rw [evalOracleQBF_alls_eq_true] at h
      have hsrc := hblock_agree hτ₁ (fun _ => hmid 0 (by omega))
      have hdst := hblock_agree hτ₁ (fun _ => hmid 1 (by omega))
      have hhalf : ∀ u v, u.length = w → v.length = w →
          ((u = TQBF.block σ w 0 (i + 1) ∧ v = TQBF.block τ₁ w 2 (i + 1)) ∨
            (u = TQBF.block τ₁ w 2 (i + 1) ∧ v = TQBF.block σ w 1 (i + 1))) →
          reach e w i u v = true := by
        intro u v hu hv huv
        obtain ⟨τ₂, hτ₂, h2⟩ := exists_agree_list τ₁ (TQBF.nodup_blockVars_append w i)
          (bs := u ++ v) (by simp [TQBF.blockVars, hu, hv])
        obtain ⟨hb0, hb1⟩ := List.append_inj (List.map_append .. ▸ h2)
          (by simp [TQBF.blockVars, hu])
        have ht := h τ₂ hτ₂
        simp only [OracleQBF.imp,
          evalOracleQBF_not, evalOracleQBF_or,
            Bool.or_eq_true, Bool.not_eq_true', ih,
          TQBF.block, hb0, hb1] at ht
        refine ht.resolve_left ?_
        simp only [oHalves,
          evalOracleQBF_and, evalOracleQBF_or,
            evalOracleQBF_oEqBlock, TQBF.block, hb0, hb1]
        have he0 := hblock_agree hτ₂ (fun _ => hlow 0 (by omega))
        have he1 := hblock_agree hτ₂ (fun _ => hlow 1 (by omega))
        have he2 := hblock_agree hτ₂ (fun _ => hlow 2 (by omega))
        simp only [TQBF.block] at he0 he1 he2 hsrc hdst huv
        rw [he0, he1, he2, hsrc, hdst]
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      exact ⟨TQBF.block τ₁ w 2 (i + 1), TQBF.length_block ..,
        hhalf _ _ (TQBF.length_block ..) (TQBF.length_block ..) (.inl ⟨rfl, rfl⟩),
        hhalf _ _ (TQBF.length_block ..) (TQBF.length_block ..) (.inr ⟨rfl, rfl⟩)⟩
    · rintro ⟨m, hm, h₁, h₂⟩
      obtain ⟨τ₁, hτ₁, hτm⟩ := exists_agree_list σ hnodup2 (bs := m) (by simp [TQBF.blockVars, hm])
      refine ⟨τ₁, hτ₁, (evalOracleQBF_alls_eq_true ..).mpr fun τ₂ hτ₂ => ?_⟩
      simp only [OracleQBF.imp,
        evalOracleQBF_not, evalOracleQBF_or,
          Bool.or_eq_true, Bool.not_eq_true', ih]
      by_cases hh : evalOracleQBF O τ₂ (oHalves w i) = true
      · simp only [oHalves,
        evalOracleQBF_and, evalOracleQBF_or,
          evalOracleQBF_oEqBlock,
          hblock_agree hτ₂ (fun _ => hlow 0 (by omega)),
          hblock_agree hτ₂ (fun _ => hlow 1 (by omega)),
          hblock_agree hτ₂ (fun _ => hlow 2 (by omega)),
          hblock_agree hτ₁ (fun _ => hmid 0 (by omega)),
          hblock_agree hτ₁ (fun _ => hmid 1 (by omega)),
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
        have hm' : TQBF.block τ₁ w 2 (i + 1) = m := hτm
        rw [hm'] at hh
        exact .inr (hh.elim (fun ⟨ha, hb⟩ => ha ▸ hb ▸ h₁) fun ⟨ha, hb⟩ => ha ▸ hb ▸ h₂)
      · exact .inl (Bool.eq_false_iff.mpr hh)

private theorem evalOracleQBF_oSavitchFormula (O : ClassicalOracle)
    {e : List Bool → List Bool → Bool} {w : ℕ} {base : OracleQBF}
    (hbase : ∀ σ, evalOracleQBF O σ base = reach e w 0 (TQBF.block σ w 0 0) (TQBF.block σ w 1 0))
    (d : ℕ) {u v : List Bool} (hu : u.length = w) (hv : v.length = w) (σ : ℕ → Bool) :
    evalOracleQBF O σ (oSavitchFormula w d base u v) = reach e w d u v := by
  rw [Bool.eq_iff_iff, oSavitchFormula, evalOracleQBF_exs_eq_true]
  simp only [
    evalOracleQBF_and,
      Bool.and_eq_true, evalOracleQBF_oIsBlock _ _ _ _ hu,
    evalOracleQBF_oIsBlock _ _ _ _ hv, decide_eq_true_eq, evalOracleQBF_oMidpoint O hbase]
  constructor
  · rintro ⟨_, _, h1, h2, h⟩; exact h1 ▸ h2 ▸ h
  · intro h
    obtain ⟨τ, hτ, h2⟩ := exists_agree_list σ (TQBF.nodup_blockVars_append w d)
      (bs := u ++ v) (by simp [TQBF.blockVars, hu, hv])
    obtain ⟨hb0, hb1⟩ := List.append_inj (List.map_append .. ▸ h2)
      (by simp [TQBF.blockVars, hu])
    exact ⟨τ, hτ, hb0, hb1, by rw [TQBF.block, hb0, TQBF.block, hb1]; exact h⟩

private def oLevelTokens (w i : ℕ) : List OracleQBFToken :=
  (TQBF.blockVars w 2 (i + 1)).map (fun v => (.ex, [v])) ++
    (TQBF.blockVars w 0 i ++ TQBF.blockVars w 1 i).map (fun v => (.all, [v])) ++
    [(.or, []), (.not, [])] ++ (oHalves w i).tokens

private theorem tokens_oMidpoint (w : ℕ) (base : OracleQBF) (d : ℕ) :
    (oMidpoint w base d).tokens =
      (List.range d).reverse.flatMap (oLevelTokens w) ++ base.tokens := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [oMidpoint, tokens_exs, tokens_alls, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.flatMap_cons]
    simp only [OracleQBF.imp,
      OracleQBF.tokens_not, OracleQBF.tokens_or,
        ih, oLevelTokens, List.append_assoc,
      List.cons_append, List.nil_append]

private theorem computableInPolyTime_oSavitchFormula {γ : Type} {encIn : γ ↪ List Bool}
    {w d : γ → ℕ} {base : γ → OracleQBF} {u v : γ → List Bool}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hbase : ComputableInPolyTime base encIn encOracleQBF)
    (hu : ComputableInPolyTime u encIn encBits)
    (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun x => oSavitchFormula (w x) (d x) (base x) (u x) (v x))
      encIn encOracleQBF := by
  have heqB {k i k' i' : γ → ℕ}
      (hk : ComputableInPolyTime k encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
      (hk' : ComputableInPolyTime k' encIn encUnary)
      (hi' : ComputableInPolyTime i' encIn encUnary) :
      ComputableInPolyTime (fun x => oEqBlock (w x) (k x) (i x) (k' x) (i' x))
        encIn encOracleQBF := by unfold oEqBlock; fun_prop
  have hisB {k i : γ → ℕ} {s : γ → List Bool}
      (hk : ComputableInPolyTime k encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
      (hs : ComputableInPolyTime s encIn encBits) :
      ComputableInPolyTime (fun x => oIsBlock (w x) (k x) (i x) (s x)) encIn encOracleQBF := by
    unfold oIsBlock; fun_prop
  have hlev : ComputableInPolyTime (fun p : ℕ × ℕ => oLevelTokens p.1 p.2)
      (encPair encUnary encUnary) (encList encOracleQBFToken) := by
    unfold oLevelTokens oHalves oEqBlock; fun_prop
  have hmid : ComputableInPolyTime (fun x => oMidpoint (w x) (base x) (d x))
      encIn encOracleQBF :=
    computableInPolyTime_of_oracleTokens
      (l := fun x => (List.range (d x)).reverse.flatMap (oLevelTokens (w x)) ++ (base x).tokens)
      (by
        have hfm := ComputableInPolyTime.flatMapWith hlev hw
          (by fun_prop : ComputableInPolyTime (fun x => (List.range (d x)).reverse)
            encIn (encList encUnary))
        fun_prop)
      fun _ => tokens_oMidpoint ..
  unfold oSavitchFormula
  have h1 := hisB (ComputableInPolyTime.const 0) hd hu
  have h2 := hisB (ComputableInPolyTime.const 1) hd hv
  fun_prop

-- Base formula of level 0 for an oracle space machine: Cook–Levin tableau + oracle consistency.
private noncomputable def oracleBaseVars {k : ℕ} {State : Type} [Fintype State]
    (tab : CNF (CookLevin.Var k State)) (certW : ℕ) : List ℕ :=
  tab.vars.map TQBF.tabVar ++
    (List.range certW).map fun j => TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)

private noncomputable def oracleBaseFormula {k : ℕ} {State : Type} [Fintype State]
    (tab : CNF (CookLevin.Var k State)) (s : ℕ) : OracleQBF :=
  let w := s + 3
  let certW := 2 * w + 1 + s + (s + 1)
  let cLinks := OracleQBF.conj ((List.range (2 * w)).map fun j =>
    OracleQBF.iff (.var (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)))
      (.var (TQBF.certVar w j)))
  let oLinks := OracleQBF.conj ((List.range (s + 1)).map fun len =>
    OracleQBF.imp
      (.var (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (2 * w + 1 + s + len))))
      (OracleQBF.iff
        (.var (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (2 * w))))
        (.oracle ((List.range len).map fun j =>
          TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (2 * w + 1 + j))))))
  OracleQBF.exs (oracleBaseVars tab certW)
    (.and cLinks (.and oLinks (OracleQBF.ofCNF (tab.relabel TQBF.tabVar))))

private theorem evalOracleQBF_oracleBaseFormula {k : ℕ} {State : Type} [Fintype State]
    (O : ClassicalOracle) (tab : CNF (CookLevin.Var k State)) (s : ℕ) (σ : ℕ → Bool) :
    evalOracleQBF O σ (oracleBaseFormula tab s) = true ↔
      ∃ τ : CookLevin.Var k State → Bool,
        CookLevin.certWord τ (2 * (s + 3)) =
          TQBF.block σ (s + 3) 0 0 ++ TQBF.block σ (s + 3) 1 0 ∧
        (∀ len ≤ s, τ (.cert (2 * (s + 3) + 1 + s + len)) = true →
          τ (.cert (2 * (s + 3))) =
            O ((List.range len).map fun j => τ (.cert (2 * (s + 3) + 1 + j)))) ∧
        tab.eval τ = true := by
  classical
  let w := s + 3
  let certW := 2 * w + 1 + s + (s + 1)
  have hcert_notMem (j : ℕ) : TQBF.certVar w j ∉ oracleBaseVars tab certW := by
    have hev : TQBF.certVar w j % 2 = 0 := by
      unfold TQBF.certVar; split_ifs <;> exact TQBF.blockVar_mod_two ..
    simp only [oracleBaseVars, List.mem_append, List.mem_map, not_or, not_exists, not_and]
    exact ⟨fun v _ hv => by have := TQBF.tabVar_mod_two v; omega,
      fun i _ hv => by have := TQBF.tabVar_mod_two (CookLevin.Var.cert (k := k) (State := State) i)
                       omega⟩
  have hmap_cert : (List.range (2 * w)).map (fun j => σ (TQBF.certVar w j)) =
      TQBF.block σ w 0 0 ++ TQBF.block σ w 1 0 := by
    refine List.ext_getElem (by simp [TQBF.block, TQBF.blockVars]; omega) fun j h1 _ => ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, TQBF.certVar]
    by_cases hj : j < w
    · rw [List.getElem_append_left (by simp [TQBF.block, TQBF.blockVars, hj])]
      simp [hj, TQBF.block, TQBF.blockVars]
    · rw [List.getElem_append_right (by simp [TQBF.block, TQBF.blockVars]; omega)]
      simp [hj, TQBF.block, TQBF.blockVars]
  rw [oracleBaseFormula, evalOracleQBF_exs_eq_true]
  constructor
  · rintro ⟨σ', hσ', h⟩
    simp only [
      evalOracleQBF_and,
        Bool.and_eq_true, evalOracleQBF_conj, List.all_map,
      List.all_eq_true, List.mem_range, Function.comp_apply, evalOracleQBF_ofCNF,
      CNF.eval_relabel] at h
    obtain ⟨hlink, holink, htab⟩ := h
    refine ⟨σ' ∘ TQBF.tabVar, ?_, ?_, htab⟩
    · rw [← hmap_cert]
      simp only [CookLevin.certWord, Function.comp_apply]
      refine List.map_inj_left.mpr fun j hj => ?_
      have hlj := hlink j (List.mem_range.mp hj)
      have heq : σ' (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)) =
          σ' (TQBF.certVar w j) := by
        dsimp only [w] at hlj ⊢
        simp only [OracleQBF.iff, evalOracleQBF_var,
          evalOracleQBF_not, evalOracleQBF_and, evalOracleQBF_or] at hlj
        cases h1 : σ' (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)) <;>
          cases h2 : σ' (TQBF.certVar (s + 3) j) <;>
          simp [h1, h2] at hlj ⊢
      exact heq.trans (hσ' _ (hcert_notMem j))
    · intro len hlen htrig
      dsimp only [Function.comp_apply] at htrig
      have ho := holink len (by omega)
      simp only [OracleQBF.imp, OracleQBF.iff, evalOracleQBF_var,
        evalOracleQBF_not, evalOracleQBF_and, evalOracleQBF_or,
          evalOracleQBF_oracle, List.map_map] at ho
      have htrig' : σ' (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State)
          (2 * (s + 3) + 1 + s + len))) = true := htrig
      rw [htrig'] at ho
      simp only [Bool.not_true, Bool.false_or] at ho
      have hmap_eq : (List.map (σ' ∘ fun j =>
          TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (2 * (s + 3) + 1 + j)))
          (List.range len)) =
          (List.range len).map fun j =>
            (σ' ∘ TQBF.tabVar) (CookLevin.Var.cert (k := k) (State := State) (2 * w + 1 + j)) := by
        rfl
      rw [hmap_eq] at ho
      dsimp only [Function.comp_apply] at ho ⊢
      cases h1 : σ' (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (2 * (s + 3)))) <;>
        cases h2 : O ((List.range len).map fun j =>
          σ' (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (2 * (s + 3) + 1 + j))))
      · rfl
      · rw [h1, h2] at ho; simp at ho
      · rw [h1, h2] at ho; simp at ho
      · rfl
  · rintro ⟨τ, hcert, holink, htab⟩
    let σ' : ℕ → Bool := fun x =>
      if h : x ∈ oracleBaseVars tab certW ∧ ∃ v, TQBF.tabVar v = x then τ h.2.choose else σ x
    have hσ' (v : CookLevin.Var k State) (hv : TQBF.tabVar v ∈ oracleBaseVars tab certW) :
        σ' (TQBF.tabVar v) = τ v := by
      have h : TQBF.tabVar v ∈ oracleBaseVars tab certW ∧ ∃ v', TQBF.tabVar v' = TQBF.tabVar v :=
        ⟨hv, v, rfl⟩
      simp only [σ', h]
      exact congrArg τ (TQBF.tabVar_injective h.2.choose_spec)
    have hcert_mem (j : ℕ) (hj : j < certW) :
        TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j) ∈ oracleBaseVars tab certW :=
      List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    refine ⟨σ', fun x hx => by dsimp only [σ']; exact dite_eq_right_iff.mpr fun h => (hx h.1).elim,
      ?_⟩
    simp only [
      evalOracleQBF_and,
        Bool.and_eq_true, evalOracleQBF_conj, List.all_map,
      List.all_eq_true, List.mem_range, Function.comp_apply, evalOracleQBF_ofCNF,
      CNF.eval_relabel]
    refine ⟨fun j hj => ?_, fun len hlen => ?_, ?_⟩
    · simp only [OracleQBF.iff, evalOracleQBF_var,
      evalOracleQBF_not, evalOracleQBF_and, evalOracleQBF_or]
      rw [hσ' _ (hcert_mem j (by omega)),
        show σ' (TQBF.certVar w j) = σ (TQBF.certVar w j) by
          dsimp only [σ']; exact dite_eq_right_iff.mpr fun h => (hcert_notMem j h.1).elim]
      have hbit := congrArg (fun l => l[j]?) (hcert.trans hmap_cert.symm)
      dsimp only [w] at hbit ⊢
      simp only [CookLevin.certWord, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.some.injEq] at hbit
      simp [hbit]
    · simp only [OracleQBF.imp, OracleQBF.iff, evalOracleQBF_var,
      evalOracleQBF_not, evalOracleQBF_and, evalOracleQBF_or,
        evalOracleQBF_oracle, List.map_map]
      rw [hσ' _ (hcert_mem (2 * w + 1 + s + len) (by omega)),
        hσ' _ (hcert_mem (2 * w) (by omega))]
      have hmap : ((List.range len).map (σ' ∘ fun x =>
          TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (2 * w + 1 + x)))) =
          (List.range len).map fun x => τ (.cert (2 * w + 1 + x)) :=
        List.map_congr_left fun j hj =>
          hσ' _ (hcert_mem (2 * w + 1 + j) (by rw [List.mem_range] at hj; omega))
      rw [hmap]
      cases htr : τ (.cert (2 * w + 1 + s + len))
      · simp
      · rw [holink len (by omega) htr]; cases O _ <;> simp
    · rw [← htab]
      exact CNF.eval_congr fun v hv => hσ' v (List.mem_append_left _ (List.mem_map_of_mem hv))

private theorem computableInPolyTime_oracleBaseFormula {k : ℕ} {State : Type} [Fintype State]
    {γ : Type} {encIn : γ ↪ List Bool}
    {tab : γ → CNF (CookLevin.Var k State)} {s : γ → ℕ}
    (htab : ComputableInPolyTime tab encIn (encCNFOver CookLevin.encVar))
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => oracleBaseFormula (tab x) (s x)) encIn encOracleQBF := by
  have hcertVar_pt : ComputableInPolyTime
      (fun j : ℕ => TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j))
      encUnary encNat := by
    have h1 : ComputableInPolyTime (fun j : ℕ => CookLevin.Var.cert (k := k) (State := State) j)
        encUnary CookLevin.encVar := by fun_prop
    exact TQBF.computableInPolyTime_tabVar.comp h1
  have hrelabel := (CNF.computableInPolyTime_relabel
    (TQBF.computableInPolyTime_tabVar (k := k) (State := State))).comp htab
  have hvars : ComputableInPolyTime (fun x => (tab x).vars) encIn (encList CookLevin.encVar) :=
    (CNF.computableInPolyTime_vars CookLevin.encVar).comp htab
  have hbv : ComputableInPolyTime
      (fun x => oracleBaseVars (tab x) (2 * (s x + 3) + 1 + s x + (s x + 1)))
      encIn (encList encNat) := by
    unfold oracleBaseVars
    have h1 : ComputableInPolyTime (fun x => (tab x).vars.map TQBF.tabVar) encIn (encList encNat) :=
      (ComputableInPolyTime.map TQBF.computableInPolyTime_tabVar).comp hvars
    have h2 : ComputableInPolyTime
        (fun x => (List.range (2 * (s x + 3) + 1 + s x + (s x + 1))).map
          fun j => TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j))
        encIn (encList encNat) :=
      (ComputableInPolyTime.map hcertVar_pt).comp (by fun_prop)
    exact (ComputableInPolyTime.listAppend encNat).comp (h1.prod h2)
  have hcLinks : ComputableInPolyTime
      (fun x => OracleQBF.conj ((List.range (2 * (s x + 3))).map fun j =>
        OracleQBF.iff (.var (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)))
          (.var (TQBF.certVar (s x + 3) j)))) encIn encOracleQBF := by
    have hbody : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          OracleQBF.iff (.var (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) p.2)))
            (.var (TQBF.certVar p.1 p.2)))
        (encPair encUnary encUnary) encOracleQBF := by
      have hv1 := hcertVar_pt.comp (ComputableInPolyTime.snd encUnary encUnary)
      have hv2 : ComputableInPolyTime (fun p : ℕ × ℕ => TQBF.certVar p.1 p.2)
          (encPair encUnary encUnary) encNat := by fun_prop
      fun_prop
    have hm := ComputableInPolyTime.mapWith hbody
      (by fun_prop : ComputableInPolyTime (fun x => s x + 3) encIn encUnary)
      (by fun_prop : ComputableInPolyTime (fun x => List.range (2 * (s x + 3)))
        encIn (encList encUnary))
    fun_prop
  have hoLinks : ComputableInPolyTime
      (fun x => OracleQBF.conj ((List.range (s x + 1)).map fun len =>
        OracleQBF.imp
          (.var (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State)
            (2 * (s x + 3) + 1 + s x + len))))
          (OracleQBF.iff
            (.var (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (2 * (s x + 3)))))
            (.oracle ((List.range len).map fun j =>
              TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State)
                (2 * (s x + 3) + 1 + j))))))) encIn encOracleQBF := by
    have hinner : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          (List.range p.2).map fun j =>
            TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (2 * (p.1 + 3) + 1 + j)))
        (encPair encUnary encUnary) (encList encNat) :=
      ComputableInPolyTime.mapWith
        (hcertVar_pt.comp (by fun_prop : ComputableInPolyTime
          (fun q : ℕ × ℕ => 2 * (q.1 + 3) + 1 + q.2) (encPair encUnary encUnary) encUnary))
        (ComputableInPolyTime.fst encUnary encUnary)
        (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.2)
          (encPair encUnary encUnary) (encList encUnary))
    have hbody : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          OracleQBF.imp
            (.var (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State)
              (2 * (p.1 + 3) + 1 + p.1 + p.2))))
            (OracleQBF.iff
              (.var (TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (2 * (p.1 + 3)))))
              (.oracle ((List.range p.2).map fun j =>
                TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State)
                  (2 * (p.1 + 3) + 1 + j))))))
        (encPair encUnary encUnary) encOracleQBF := by
      have hv1 := hcertVar_pt.comp (by fun_prop : ComputableInPolyTime
        (fun p : ℕ × ℕ => 2 * (p.1 + 3) + 1 + p.1 + p.2) (encPair encUnary encUnary) encUnary)
      have hv2 := hcertVar_pt.comp (by fun_prop : ComputableInPolyTime
        (fun p : ℕ × ℕ => 2 * (p.1 + 3)) (encPair encUnary encUnary) encUnary)
      fun_prop
    have hm := ComputableInPolyTime.mapWith hbody hs
      (by fun_prop : ComputableInPolyTime (fun x => List.range (s x + 1)) encIn (encList encUnary))
    exact pt_oConj hm
  unfold oracleBaseFormula
  exact pt_oExs hbv (pt_oAnd hcLinks (pt_oAnd hoLinks (pt_oOfCNF hrelabel)))

private theorem computableInPolyTime_tableau_comp {k : ℕ} {State : Type}
    [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State)
    {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c t : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encBits)
    (hc : ComputableInPolyTime c encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => CookLevin.tableau tm (f x) (c x) (t x))
      encIn (encCNFOver CookLevin.encVar) :=
  ((CookLevin.computableInPolyTime_tableau tm).comp (hf.prod (hc.prod ht))).of_enc_eq fun _ =>
    congrArg _ rfl

/-- **Lemma 3.1 (relativized hardness — uniform)**: for every `OracleSpaceMachine` `M`, there is a
single oracle-independent polynomial-time reduction `f : List Bool → OracleQBF` such that for EVERY
classical oracle `O` and input `x`, `M.run O x = some true → f x ∈ OracleTQBF O` and
`M.run O x = some false → f x ∉ OracleTQBF O`. -/
theorem exists_polyTime_reduction_to_OracleTQBF (M : OracleSpaceMachine) :
    ∃ f : List Bool → OracleQBF,
      ComputableInPolyTime f encBits encOracleQBF ∧
      ∀ (O : ClassicalOracle) (x : List Bool),
        (M.run O x = some true → f x ∈ OracleTQBF O) ∧
        (M.run O x = some false → f x ∉ OracleTQBF O) := by
  obtain ⟨P, hP⟩ := M.polySpace
  let c : ℕ := P.eval 1 + 1
  let d : ℕ := P.natDegree
  let S : ℕ → ℕ := fun n => c * (n + 1) ^ d
  have hMS : ∀ n, M.space n ≤ S n := fun n => by
    refine (hP n).trans ?_
    have hp : P.eval n ≤ P.eval 1 * (n + 1) ^ P.natDegree := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj; simp only [one_pow, mul_one]
      exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ n) j).trans
          (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
    exact hp.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨cV, dV, kV, StateV, hfinV, tmV, htmV⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.polyTime (computableInPolyTime_edgeTestMachine M c d)
  classical
  obtain ⟨_⟩ : Nonempty (Fintype StateV) := ⟨Fintype.ofFinite StateV⟩
  let edgeT (x : List Bool) : ℕ :=
    let s := S x.length
    let w := s + 3
    let certW := 2 * w + 1 + s + (s + 1)
    cV * (2 * x.length + 1 + certW + 1) ^ dV
  let reduce (x : List Bool) : OracleQBF :=
    let s := S x.length
    let w := s + 3
    let certW := 2 * w + 1 + s + (s + 1)
    let tab := CookLevin.tableau tmV (frame x) certW (edgeT x)
    oSavitchFormula w (s + 1) (oracleBaseFormula tab s)
      (cfgOfMem s (M.initMem x)) (haltCfg s true)
  refine ⟨reduce, ?_, ?_⟩
  · have hs_pt : ComputableInPolyTime (fun x : List Bool => S x.length) encBits encUnary := by
      unfold S; fun_prop
    have hw_pt : ComputableInPolyTime (fun x : List Bool => S x.length + 3) encBits encUnary := by
      fun_prop
    have hcw_pt : ComputableInPolyTime
        (fun x : List Bool => 2 * (S x.length + 3) + 1 + S x.length + (S x.length + 1))
        encBits encUnary := by fun_prop
    have ht_pt : ComputableInPolyTime edgeT encBits encUnary := by
      have harg : ComputableInPolyTime
          (fun x : List Bool =>
            2 * x.length + 1 +
              (2 * (S x.length + 3) + 1 + S x.length + (S x.length + 1)) + 1)
          encBits encUnary := by fun_prop
      unfold edgeT
      dsimp only
      fun_prop
    have hfr_pt : ComputableInPolyTime (fun x : List Bool => frame x) encBits encBits :=
      ComputableInPolyTime.bitsFrame encBits
    have htab_pt : ComputableInPolyTime
        (fun x : List Bool => CookLevin.tableau tmV (frame x)
          (2 * (S x.length + 3) + 1 + S x.length + (S x.length + 1)) (edgeT x))
        encBits (encCNFOver CookLevin.encVar) :=
      computableInPolyTime_tableau_comp tmV hfr_pt hcw_pt ht_pt
    have hbase_pt := computableInPolyTime_oracleBaseFormula htab_pt hs_pt
    have hinit_pt : ComputableInPolyTime (fun x => cfgOfMem (S x.length) (M.initMem x))
        encBits encBits :=
      computableInPolyTime_cfgOfMem hs_pt M.computableInPolyTime_initMem
    have hacc_pt : ComputableInPolyTime (fun x => haltCfg (S x.length) true) encBits encBits := by
      simp only [haltCfg_eq]
      exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true, true])
        (by fun_prop : ComputableInPolyTime
          (fun x : List Bool => List.replicate (S x.length + 1) false) encBits encBits)
    exact computableInPolyTime_oSavitchFormula hw_pt (by fun_prop) hbase_pt hinit_pt hacc_pt
  · intro O x
    set s := S x.length
    set w := s + 3
    set certW := 2 * w + 1 + s + (s + 1)
    set tab := CookLevin.tableau tmV (frame x) certW (edgeT x)
    -- Step 1: level-0 base formula matches `reach (stepEdgeOfMachine M S O x) w 0`.
    have hbase : ∀ σ, evalOracleQBF O σ (oracleBaseFormula tab s) =
        reach (stepEdgeOfMachine M S O x) w 0 (TQBF.block σ w 0 0) (TQBF.block σ w 1 0) := by
      intro σ
      rw [Bool.eq_iff_iff, evalOracleQBF_oracleBaseFormula]
      set u := TQBF.block σ w 0 0
      set v := TQBF.block σ w 1 0
      have hu_len : u.length = w := TQBF.length_block ..
      have hv_len : v.length = w := TQBF.length_block ..
      have htab_iff (z : List Bool) (hz : z.length = certW) :
          (∃ τ, CookLevin.certWord τ certW = z ∧ tab.eval τ = true) ↔
            edgeTestMachine M c d (x, z) = true := by
        have hcomp := htmV (x, z)
        have hlen_in : (encPair encBits encBits (x, z)).length = 2 * x.length + 1 + certW := by
          simp [encPair_apply, frame, hz]; omega
        have hT_eq : cV * ((encPair encBits encBits (x, z)).length + 1) ^ dV = edgeT x := by
          rw [hlen_in]
        have hrun := hcomp.runFrom_initCfg
        rw [hT_eq] at hrun
        have hstate : (tmV.runFrom (tmV.initCfg (frame x ++ z)) (edgeT x)).state = none := hrun.1
        have hout : (tmV.runFrom (tmV.initCfg (frame x ++ z)) (edgeT x)).output =
            encBool (edgeTestMachine M c d (x, z)) := hrun.2
        have hex := (CookLevin.exists_eval_tableau_iff (tm := tmV) (u := frame x) (T := edgeT x)
          (z := z)).trans (show _ ↔ edgeTestMachine M c d (x, z) = true by
            rw [hstate, hout]
            cases edgeTestMachine M c d (x, z) <;> simp [encBool_apply])
        simpa [hz, tab] using hex
      constructor
      · rintro ⟨τ, hτ_uv, hτ_o, hτ_tab⟩
        set z := CookLevin.certWord τ certW
        have hz_len : z.length = certW := CookLevin.length_certWord τ certW
        have hedge : edgeTestMachine M c d (x, z) = true :=
          (htab_iff z hz_len).mp ⟨τ, rfl, hτ_tab⟩
        have hz_u : z.take w = u := by
          have : z.take (2 * w) = u ++ v := by
            rw [← hτ_uv]; refine List.ext_getElem (by simp [z]; omega) fun j hj _ => ?_
            simp [z, CookLevin.certWord]
          rw [show w = min w (2 * w) by omega, ← List.take_take, this,
            List.take_append_of_le_length hu_len.ge, List.take_of_length_le hu_len.le]
        have hz_v : (z.drop w).take w = v := by
          have : z.take (2 * w) = u ++ v := by
            rw [← hτ_uv]; refine List.ext_getElem (by simp [z]; omega) fun j hj _ => ?_
            simp [z, CookLevin.certWord]
          have h1 : (z.drop w).take w = (z.take (2 * w)).drop w := by
            rw [List.drop_take]; congr 1; omega
          rw [h1, this, List.drop_append, List.drop_eq_nil_of_le hu_len.le, List.nil_append, hu_len,
            Nat.sub_self, List.drop_zero]
        have hz_b : z.getD (2 * w) false = τ (.cert (2 * w)) := by
          simp [z, CookLevin.certWord, List.getD_eq_getElem?_getD,
            show 2 * w < certW by omega]
        simp only [edgeTestMachine_eq, show c * (x.length + 1) ^ d = s from rfl,
          show s + 3 = w from rfl, hz_u, hz_v, hz_b] at hedge
        simp only [reach, Bool.or_eq_true, decide_eq_true_eq]
        by_cases huv : u = v
        · exact Or.inl huv
        · right
          have hbeq : (u == v) = false := beq_false_of_ne huv
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hedge
          simp only [stepEdgeOfMachine_eq, show S x.length = s from rfl]
          by_cases hrun : isRunningCfg s u = true
          · simp only [hrun, ↓reduceIte] at hedge ⊢
            cases hst : M.step (x, decodeRunningMem u) with
            | halt a =>
              rw [hst] at hedge; dsimp only at hedge
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hedge ⊢
              exact hedge.1
            | next mem' =>
              rw [hst] at hedge; dsimp only at hedge
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hedge ⊢
              exact hedge.1
            | query q₀ m0 m1 =>
              rw [hst] at hedge; dsimp only at hedge
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hedge ⊢
              obtain ⟨⟨⟨⟨⟨hq0, hm0⟩, hm1⟩, hq_eq⟩, hulen_eq⟩, hv_eq⟩ := hedge
              have htrig : τ (.cert (2 * w + 1 + s + q₀.length)) = true := by
                have hget := congrArg (fun l => l[q₀.length]?) hulen_eq
                simp only [List.getElem?_take, show q₀.length < s + 1 by omega, ↓reduceIte,
                  List.getElem?_drop, z, CookLevin.certWord, List.getElem?_map,
                  List.getElem?_range (show 2 * w + 1 + s + q₀.length < certW by omega),
                  List.getElem?_range (show q₀.length < s + 1 by omega), Option.map_some,
                  decide_true, Option.some.injEq] at hget
                exact hget
              have hq_bits :
                  (List.range q₀.length).map (fun j => τ (.cert (2 * w + 1 + j))) = q₀ := by
                refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
                have hget := congrArg (fun l => l[j]?) hq_eq
                simp only [List.getElem?_take, show j < s by simp at hj1; omega, ↓reduceIte,
                  List.getElem?_drop, z, CookLevin.certWord, List.getElem?_map,
                  List.getElem?_range (show 2 * w + 1 + j < certW by simp at hj1; omega),
                  Option.map_some, List.getElem?_append_left hj2, List.getElem?_eq_getElem hj2,
                  Option.some.injEq] at hget
                simpa using hget
              have hb_eq : τ (.cert (2 * w)) = O q₀ := by
                rw [hτ_o q₀.length hq0 htrig, hq_bits]
              rw [hb_eq] at hv_eq
              exact ⟨hq0, hm0, hm1, hv_eq⟩
          · simp only [hrun, Bool.false_eq_true, ↓reduceIte] at hedge
      · intro hreach
        simp only [reach, Bool.or_eq_true, decide_eq_true_eq] at hreach
        -- Choose `(b, q, ulen)` depending on whether `u = v` or a query step occurs.
        have hex_z : ∃ (b : Bool) (q ulen : List Bool),
            q.length = s ∧ ulen.length = s + 1 ∧
            edgeTestMachine M c d (x, u ++ v ++ [b] ++ q ++ ulen) = true ∧
            (∀ len ≤ s, ulen.getD len false = true → b = O (q.take len)) := by
          by_cases huv : u = v
          · refine ⟨false, List.replicate s false, List.replicate (s + 1) false,
              List.length_replicate, List.length_replicate, ?_, fun len hlen htr => by
                simp [List.getD_eq_getElem?_getD, show len < s + 1 by omega] at htr⟩
            have htk_u :
                (u ++ v ++ [false] ++ List.replicate s false ++ List.replicate (s + 1) false).take w
                  = u := by
              rw [List.append_assoc, List.append_assoc, List.append_assoc,
                List.take_append_of_le_length hu_len.ge, List.take_of_length_le hu_len.le]
            have htk_v :
                ((u ++ v ++ [false] ++ List.replicate s false ++
                  List.replicate (s + 1) false).drop w).take w = v := by
              rw [List.append_assoc, List.append_assoc, List.append_assoc,
                List.drop_append, List.drop_eq_nil_of_le hu_len.le, List.nil_append, hu_len,
                Nat.sub_self, List.drop_zero,
                List.take_append_of_le_length hv_len.ge, List.take_of_length_le hv_len.le]
            simp only [edgeTestMachine_eq]
            rw [show c * (x.length + 1) ^ d = s from rfl, show s + 3 = w from rfl,
              htk_u, htk_v, huv, beq_self_eq_true]
            simp only [↓reduceIte]
            have hgb :
                (v ++ v ++ [false] ++ List.replicate s false ++
                  List.replicate (s + 1) false).getD (2 * w) false = false := by
              rw [show v ++ v ++ [false] ++ List.replicate s false ++ List.replicate (s + 1) false =
                (v ++ v) ++ (false :: (List.replicate s false ++ List.replicate (s + 1) false)) by
                  simp [List.append_assoc], List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by simp [hv_len]; omega)]
              simp [hv_len, two_mul]
            have hq0 :
                ((v ++ v ++ [false] ++ List.replicate s false ++
                  List.replicate (s + 1) false).drop (2 * w + 1)).take s =
                List.replicate s false := by
              rw [show v ++ v ++ [false] ++ List.replicate s false ++ List.replicate (s + 1) false =
                (v ++ v ++ [false]) ++ (List.replicate s false ++ List.replicate (s + 1) false) by
                  simp [List.append_assoc],
                List.drop_append, List.drop_eq_nil_of_le (by simp [hv_len]; omega),
                List.nil_append]
              simp [hv_len, two_mul]
            have hu0 :
                ((v ++ v ++ [false] ++ List.replicate s false ++
                  List.replicate (s + 1) false).drop (2 * w + 1 + s)).take (s + 1) =
                List.replicate (s + 1) false := by
              rw [show v ++ v ++ [false] ++ List.replicate s false ++ List.replicate (s + 1) false =
                (v ++ v ++ [false] ++ List.replicate s false) ++ List.replicate (s + 1) false by
                  simp [List.append_assoc],
                List.drop_append, List.drop_eq_nil_of_le (by simp [hv_len]; omega),
                List.nil_append,
                show 2 * w + 1 + s - (v ++ v ++ [false] ++ List.replicate s false).length = 0 by
                  simp [hv_len]; omega,
                List.drop_zero, List.take_of_length_le (by simp)]
            rw [hgb, hq0, hu0]; simp
          · have hedge : stepEdgeOfMachine M S O x u v = true := hreach.resolve_left huv
            simp only [stepEdgeOfMachine_eq, show S x.length = s from rfl] at hedge
            by_cases hrun : isRunningCfg s u = true
            · simp only [hrun, ↓reduceIte] at hedge
              have hslice (b : Bool) (q ulen : List Bool) (hqL : q.length = s)
                  (huL : ulen.length = s + 1) :
                  (u ++ v ++ [b] ++ q ++ ulen).take w = u ∧
                  ((u ++ v ++ [b] ++ q ++ ulen).drop w).take w = v ∧
                  (u ++ v ++ [b] ++ q ++ ulen).getD (2 * w) false = b ∧
                  ((u ++ v ++ [b] ++ q ++ ulen).drop (2 * w + 1)).take s = q ∧
                  ((u ++ v ++ [b] ++ q ++ ulen).drop (2 * w + 1 + s)).take (s + 1) = ulen := by
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · rw [List.append_assoc, List.append_assoc, List.append_assoc,
                    List.take_append_of_le_length hu_len.ge, List.take_of_length_le hu_len.le]
                · rw [List.append_assoc, List.append_assoc, List.append_assoc,
                    List.drop_append, List.drop_eq_nil_of_le hu_len.le, List.nil_append, hu_len,
                    Nat.sub_self, List.drop_zero,
                    List.take_append_of_le_length hv_len.ge, List.take_of_length_le hv_len.le]
                · rw [show u ++ v ++ [b] ++ q ++ ulen = (u ++ v) ++ (b :: (q ++ ulen)) by
                      simp [List.append_assoc], List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (by simp [hu_len, hv_len]; omega)]
                  simp [hu_len, hv_len, two_mul]
                · rw [show u ++ v ++ [b] ++ q ++ ulen = (u ++ v ++ [b]) ++ (q ++ ulen) by
                      simp [List.append_assoc],
                    List.drop_append, List.drop_eq_nil_of_le (by simp [hu_len, hv_len]; omega),
                    List.nil_append,
                    show 2 * w + 1 - (u ++ v ++ [b]).length = 0 by simp [hu_len, hv_len]; omega,
                    List.drop_zero, List.take_append_of_le_length hqL.ge,
                    List.take_of_length_le hqL.le]
                · rw [show u ++ v ++ [b] ++ q ++ ulen = (u ++ v ++ [b] ++ q) ++ ulen by
                      simp [List.append_assoc],
                    List.drop_append,
                    List.drop_eq_nil_of_le (by simp [hu_len, hv_len, hqL]; omega),
                    List.nil_append,
                    show 2 * w + 1 + s - (u ++ v ++ [b] ++ q).length = 0 by
                      simp [hu_len, hv_len, hqL]; omega,
                    List.drop_zero, List.take_of_length_le huL.le]
              cases hst : M.step (x, decodeRunningMem u) with
              | halt a =>
                rw [hst, decide_eq_true_eq] at hedge
                refine ⟨false, List.replicate s false, List.replicate (s + 1) false,
                  List.length_replicate, List.length_replicate, ?_, fun len hlen htr => by
                    simp [List.getD_eq_getElem?_getD, show len < s + 1 by omega] at htr⟩
                obtain ⟨h1, h2, h3, h4, h5⟩ := hslice false _ _ List.length_replicate
                  List.length_replicate
                simp only [edgeTestMachine_eq]
                rw [show c * (x.length + 1) ^ d = s from rfl, show s + 3 = w from rfl,
                  h1, h2, h3, h4, h5, beq_false_of_ne huv]
                simp [hrun, hst, hedge]
              | next mem' =>
                rw [hst, decide_eq_true_eq] at hedge
                refine ⟨false, List.replicate s false, List.replicate (s + 1) false,
                  List.length_replicate, List.length_replicate, ?_, fun len hlen htr => by
                    simp [List.getD_eq_getElem?_getD, show len < s + 1 by omega] at htr⟩
                obtain ⟨h1, h2, h3, h4, h5⟩ := hslice false _ _ List.length_replicate
                  List.length_replicate
                simp only [edgeTestMachine_eq]
                rw [show c * (x.length + 1) ^ d = s from rfl, show s + 3 = w from rfl,
                  h1, h2, h3, h4, h5, beq_false_of_ne huv]
                simp [hrun, hst, hedge.1, hedge.2]
              | query q₀ m0 m1 =>
                rw [hst, decide_eq_true_eq] at hedge
                obtain ⟨hq0, hm0, hm1, hv_eq⟩ := hedge
                let q := q₀ ++ List.replicate (s - q₀.length) false
                let ulen := (List.range (s + 1)).map fun k => decide (k = q₀.length)
                have hqL : q.length = s := by simp [q]; omega
                have huL : ulen.length = s + 1 := by simp [ulen]
                refine ⟨O q₀, q, ulen, hqL, huL, ?_, fun len hlen htr => ?_⟩
                · obtain ⟨h1, h2, h3, h4, h5⟩ := hslice (O q₀) q ulen hqL huL
                  simp only [edgeTestMachine_eq]
                  rw [show c * (x.length + 1) ^ d = s from rfl, show s + 3 = w from rfl,
                    h1, h2, h3, h4, h5, beq_false_of_ne huv]
                  simp [hrun, hst, hq0, hm0, hm1, q, ulen, hv_eq]
                · have hlen_eq : len = q₀.length := by
                    simp only [ulen, List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_range (by omega : len < s + 1), Option.map_some,
                      Option.getD_some, decide_eq_true_eq] at htr
                    exact htr
                  subst hlen_eq
                  simp [q]
            · simp only [hrun, Bool.false_eq_true, ↓reduceIte] at hedge
        obtain ⟨b, q, ulen, hqL, huL, hedge, ho⟩ := hex_z
        set z := u ++ v ++ [b] ++ q ++ ulen
        have hz_len : z.length = certW := by simp [z, hu_len, hv_len, hqL, huL]; omega
        obtain ⟨τ, hτ_z, hτ_tab⟩ := (htab_iff z hz_len).mpr hedge
        refine ⟨τ, ?_, ?_, hτ_tab⟩
        · have h1 := congrArg (List.take (2 * w)) hτ_z
          have hl : (CookLevin.certWord τ certW).take (2 * w) = CookLevin.certWord τ (2 * w) := by
            refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
            simp [CookLevin.certWord]
          have hr : z.take (2 * w) = u ++ v := by
            rw [show z = (u ++ v) ++ ([b] ++ q ++ ulen) by simp [z, List.append_assoc],
              List.take_append_of_le_length (by simp [hu_len, hv_len]; omega),
              List.take_of_length_le (by simp [hu_len, hv_len]; omega)]
          rw [hl, hr] at h1; exact h1
        · intro len hlen htrig
          have hget (j : ℕ) (hj : j < certW) : τ (.cert j) = z.getD j false := by
            have := congrArg (fun l => l[j]?) hτ_z
            simp only [CookLevin.certWord, List.getElem?_map, List.getElem?_range hj,
              Option.map_some, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : j < z.length), Option.some.injEq] at this ⊢
            exact this
          have hu_at : ulen.getD len false = true := by
            rw [← htrig, hget (2 * w + 1 + s + len) (by omega)]
            rw [show z = (u ++ v ++ [b] ++ q) ++ ulen by simp [z, List.append_assoc],
              List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp [hu_len, hv_len, hqL]; omega),
              show 2 * w + 1 + s + len - (u ++ v ++ [b] ++ q).length = len by
                simp [hu_len, hv_len, hqL]; omega]
          have hb_at : τ (.cert (2 * w)) = b := by
            rw [hget (2 * w) (by omega),
              show z = (u ++ v) ++ (b :: (q ++ ulen)) by simp [z, List.append_assoc],
              List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp [hu_len, hv_len]; omega)]
            simp [hu_len, hv_len, two_mul]
          have hq_take :
              (List.range len).map (fun j => τ (.cert (2 * w + 1 + j))) = q.take len := by
            refine List.ext_getElem (by simp; omega) fun j hj1 _ => ?_
            simp only [List.length_map, List.length_range] at hj1
            simp only [List.getElem_map, List.getElem_range, List.getElem_take]
            rw [hget (2 * w + 1 + j) (by omega),
              show z = (u ++ v ++ [b]) ++ (q ++ ulen) by simp [z, List.append_assoc],
              List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp [hu_len, hv_len]; omega),
              show 2 * w + 1 + j - (u ++ v ++ [b]).length = j by simp [hu_len, hv_len]; omega,
              List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
            rfl
          rw [hb_at, hq_take]
          exact ho len hlen hu_at
    -- Step 2: evaluate `reduce x` via `evalOracleQBF_oSavitchFormula` and `reach_iff`.
    have heval : evalOracleQBF O (fun _ => false) (reduce x) = true ↔
        Relation.RelatesWithinSteps
          (fun a b => a.length = w ∧ b.length = w ∧ stepEdgeOfMachine M S O x a b = true)
          (cfgOfMem s (M.initMem x)) (haltCfg s true) (2 ^ (s + 1)) := by
      have hinit_le : (M.initMem x).length ≤ s := (M.initMem_len x).trans (hMS x.length)
      rw [evalOracleQBF_oSavitchFormula O hbase (s + 1) (length_cfgOfMem hinit_le)
        (length_haltCfg s true)]
      exact reach_iff (length_cfgOfMem hinit_le) (length_haltCfg s true)
    -- Step 3: connect `M.runSteps O x t mem` to `RelatesWithinSteps`.
    let R := fun a b : List Bool =>
      a.length = w ∧ b.length = w ∧ stepEdgeOfMachine M S O x a b = true
    have hR_step (mem : List Bool) (hm : mem.length ≤ M.space x.length) :
        match M.step (x, mem) with
        | .halt a => R (cfgOfMem s mem) (haltCfg s a)
        | .next mem' => R (cfgOfMem s mem) (cfgOfMem s mem')
        | .query q₀ m0 m1 => R (cfgOfMem s mem) (cfgOfMem s (if O q₀ then m1 else m0)) := by
      have hms : mem.length ≤ s := hm.trans (hMS x.length)
      have hwf := M.step_len x mem hm
      cases hst : M.step (x, mem) with
      | halt a =>
        exact ⟨length_cfgOfMem hms, length_haltCfg s a, by
          simp [stepEdgeOfMachine_eq, show S x.length = s from rfl, isRunningCfg_cfgOfMem hms,
            decodeRunningMem_cfgOfMem hms, hst]⟩
      | next mem' =>
        rw [hst] at hwf
        have hm' : mem'.length ≤ s := hwf.trans (hMS x.length)
        exact ⟨length_cfgOfMem hms, length_cfgOfMem hm', by
          simp [stepEdgeOfMachine_eq, show S x.length = s from rfl, isRunningCfg_cfgOfMem hms,
            decodeRunningMem_cfgOfMem hms, hst, hm']⟩
      | query q₀ m0 m1 =>
        rw [hst] at hwf
        have hq0 : q₀.length ≤ s := hwf.1.trans (hMS x.length)
        have hm0 : m0.length ≤ s := hwf.2.1.trans (hMS x.length)
        have hm1 : m1.length ≤ s := hwf.2.2.trans (hMS x.length)
        have hmb : (if O q₀ then m1 else m0).length ≤ s := by
          by_cases ho : O q₀ = true
          · simp [ho, hm1]
          · simp [ho, hm0]
        exact ⟨length_cfgOfMem hms, length_cfgOfMem hmb, by
          simp [stepEdgeOfMachine_eq, show S x.length = s from rfl, isRunningCfg_cfgOfMem hms,
            decodeRunningMem_cfgOfMem hms, hst, hq0, hm0, hm1]⟩
    have hR_det (a b₁ b₂ : List Bool) (h1 : R a b₁) (h2 : R a b₂) : b₁ = b₂ := by
      have he1 := h1.2.2; have he2 := h2.2.2
      simp only [stepEdgeOfMachine_eq, show S x.length = s from rfl] at he1 he2
      by_cases hr : isRunningCfg s a = true
      · simp only [hr, ↓reduceIte] at he1 he2
        cases hst : M.step (x, decodeRunningMem a) with
        | halt c =>
          rw [hst] at he1 he2
          simp only [decide_eq_true_eq] at he1 he2; rw [he1, he2]
        | next m =>
          rw [hst] at he1 he2
          simp only [decide_eq_true_eq] at he1 he2; rw [he1.2, he2.2]
        | query q0 m0 m1 =>
          rw [hst] at he1 he2
          simp only [decide_eq_true_eq] at he1 he2
          rw [he1.2.2.2, he2.2.2.2]
      · simp [hr] at he1
    have hR_halt_no_out (c : List Bool) (a : Bool) (h : R (haltCfg s a) c) : False := by
      have he := h.2.2
      simp [stepEdgeOfMachine_eq, show S x.length = s from rfl, isRunningCfg_haltCfg] at he
    have hrun_rel : ∀ (t : ℕ) (mem : List Bool) (b : Bool), mem.length ≤ M.space x.length →
        M.runSteps O x t mem = some b →
        Relation.RelatesWithinSteps R (cfgOfMem s mem) (haltCfg s b) t := by
      intro t
      induction t with
      | zero => intro _ _ _ h; simp [OracleSpaceMachine.runSteps_zero] at h
      | succ t ih =>
        intro mem b hm hrun
        simp only [OracleSpaceMachine.runSteps_succ] at hrun
        have hwf := M.step_len x mem hm
        have hstep := hR_step mem hm
        cases hst : M.step (x, mem) with
        | halt a =>
          rw [hst] at hrun hstep
          obtain rfl := Option.some.inj hrun
          exact Relation.RelatesWithinSteps.mono (by omega : 1 ≤ t + 1)
            (Relation.RelatesWithinSteps.single (r := R) hstep)
        | next mem' =>
          rw [hst] at hrun hwf hstep
          rw [show t + 1 = 1 + t by omega]
          exact (Relation.RelatesWithinSteps.single (r := R) hstep).trans (ih mem' b hwf hrun)
        | query q₀ m0 m1 =>
          rw [hst] at hrun hwf hstep
          have hmb : (if O q₀ then m1 else m0).length ≤ M.space x.length := by
            by_cases ho : O q₀ = true
            · simp [ho, hwf.2.2]
            · simp [ho, hwf.2.1]
          rw [show t + 1 = 1 + t by omega]
          exact (Relation.RelatesWithinSteps.single (r := R) hstep).trans (ih _ b hmb hrun)
    -- Determinism + sink: reaching both `haltCfg s false` and `haltCfg s true` is impossible.
    have hdet_sink : ∀ (n₁ n₂ : ℕ) (u v₁ v₂ : List Bool),
        Relation.RelatesWithinSteps R u v₁ n₁ → Relation.RelatesWithinSteps R u v₂ n₂ →
        (∀ c, ¬R v₁ c) → (∀ c, ¬R v₂ c) → v₁ = v₂ := by
      intro n₁
      induction n₁ with
      | zero =>
        intro n₂ u v₁ v₂ h1 h2 hs1 _
        obtain rfl : u = v₁ := Relation.RelatesWithinSteps.zero h1
        clear h1
        induction n₂ generalizing u with
        | zero => exact Relation.RelatesWithinSteps.zero h2
        | succ n₂ ih2 =>
          rw [show n₂ + 1 = 1 + n₂ by omega, Relation.RelatesWithinSteps.add_iff] at h2
          obtain ⟨w, h1w, hrest⟩ := h2
          rw [Relation.RelatesWithinSteps.one_iff] at h1w
          cases h1w with
          | refl => exact ih2 u hrest hs1
          | single hw => exact absurd hw (hs1 w)
      | succ n₁ ih =>
        intro n₂ u v₁ v₂ h1 h2 hs1 hs2
        rw [show n₁ + 1 = 1 + n₁ by omega, Relation.RelatesWithinSteps.add_iff] at h1
        obtain ⟨w₁, h1w, hr₁⟩ := h1
        rw [Relation.RelatesWithinSteps.one_iff] at h1w
        cases h1w with
        | refl => exact ih n₂ u v₁ v₂ hr₁ h2 hs1 hs2
        | single hw₁ =>
          induction n₂ with
          | zero =>
            obtain rfl : u = v₂ := Relation.RelatesWithinSteps.zero h2
            exact absurd hw₁ (hs2 w₁)
          | succ n₂ ih2 =>
            rw [show n₂ + 1 = 1 + n₂ by omega, Relation.RelatesWithinSteps.add_iff] at h2
            obtain ⟨w₂, h2w, hr₂⟩ := h2
            rw [Relation.RelatesWithinSteps.one_iff] at h2w
            cases h2w with
            | refl => exact ih2 hr₂
            | single hw₂ =>
              obtain rfl : w₁ = w₂ := hR_det u w₁ w₂ hw₁ hw₂
              exact ih n₂ w₁ v₁ v₂ hr₁ hr₂ hs1 hs2
    constructor
    · intro htrue
      change evalOracleQBF O (fun _ => false) (reduce x) = true
      rw [heval]
      have hrel := hrun_rel (M.maxSteps x.length) (M.initMem x) true (M.initMem_len x) htrue
      refine Relation.RelatesWithinSteps.mono ?_ hrel
      exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (hMS x.length) 1)
    · intro hfalse hmem
      have hrel_true := heval.mp hmem
      have hrel_false := hrun_rel (M.maxSteps x.length) (M.initMem x) false (M.initMem_len x) hfalse
      have heq := hdet_sink _ _ _ _ _ hrel_true hrel_false
        (fun c hc => hR_halt_no_out c true hc) (fun c hc => hR_halt_no_out c false hc)
      simp [haltCfg_eq] at heq

/-- **Lemma 3.1 (relativized `PSPACE^O`-hardness)**: every `A ∈ PSPACEWithOracle O` reduces in
polynomial time to `OracleTQBF O`. -/
theorem OracleTQBF_pspaceHard (O : ClassicalOracle) :
    ∀ A ∈ PSPACEWithOracle O, PolyTimeReducible encBits encOracleQBF A (OracleTQBF O) := by
  rintro A ⟨M, hyes, hno⟩
  obtain ⟨f, hf_pt, hf_spec⟩ := exists_polyTime_reduction_to_OracleTQBF M
  refine ⟨f, hf_pt, fun x => ⟨fun hx => (hf_spec O x).1 (hyes x hx), fun hfx => ?_⟩⟩
  by_contra hx
  exact (hf_spec O x).2 (hno x hx) hfx

/-- **Lemma 3.1 (relativized `PSPACE^O`-completeness)**: for every classical oracle `O`,
`OracleTQBF O` is complete for `PSPACEWithOracle O`. -/
theorem OracleTQBF_pspaceComplete (O : ClassicalOracle) :
    OracleTQBFBitLang O ∈ PSPACEWithOracle O ∧
      ∀ A ∈ PSPACEWithOracle O, PolyTimeReducible encBits encOracleQBF A (OracleTQBF O) :=
  ⟨OracleTQBFBitLang_mem_PSPACEWithOracle O, OracleTQBF_pspaceHard O⟩

end Papers.arxiv_2504_19470
