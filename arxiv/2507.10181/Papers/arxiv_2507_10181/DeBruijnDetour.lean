module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalmer Apinis, Danel Ahman, "A simple
   formalization of alpha-equivalence", arXiv:2507.10181 (v7), https://arxiv.org/abs/2507.10181,
   DOI: https://doi.org/10.46298/lmcs-22(4:15)2026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10181.Defs
public import Papers.arxiv_2507_10181.DeBruijn
import Papers.arxiv_2507_10181.SyntaxAlpha
import Papers.arxiv_2507_10181.SubstitutionProps
import Papers.arxiv_2507_10181.Substitution
import Papers.arxiv_2507_10181.BVC

/-!
# De Bruijn Detour Decision Procedure, Substitution Laws, and Equivalence

Formalization of the remaining de Bruijn detour development in Sections 11.2–11.3
(`\ref{s:debruijn}`) and `LamDBdetour.v` (lines 240–328, 965–1536) of Apinis and Ahman
(*A simple formalization of alpha-equivalence*, `arXiv:2507.10181v7`, LMCS 22(4:15), 2026) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions & results

- Decision procedure (`LamDBdetour.v:240-252, 967-993`): `eqDB`, `eqDB_spec`, `decAlphaDB`,
  `decAlphaDBSpec`, and concrete worked decision examples `test1_db` and `test2_db`.
- Executable substitution and Barendregt's Variable Convention via the de Bruijn detour
  (`LamDBdetour.v:307-326, 1119-1533`): `alphaDBSubstFreshVarAlpha`, `alphaDBSubstFresh`,
  `alphaDBVcRefresh`, `alphaDBVcEq`, `alphaDBSubstFun`, `alphaDBSubst2SubstFn`,
  `alphaDBSubstExists`, and `alphaDBSubstSwap`.
- Correspondence with direct inductive $\alpha$-equivalence (`main.tex:1250-1254`,
  `LamDBdetour.v:15-21`): `varAlpha_iff_findVar_of_length_eq`,
  `alpha_iff_alphaDB_of_length_eq`, `alpha_iff_alphaDB`, and
  `alphaDB_not_implies_alpha_diff_length`.

## Source correspondence

- `LamDBdetour.v:240-252, 967-993`: `eqDB`, `eqDB_spec`, `decAlphaDB`, `decAlphaDBSpec`; worked
  examples `test1_db`, `test2_db` matching `main.tex:1025-1039`.
- `LamDBdetour.v:307-326, 1119-1533`: `alphaDBSubstFreshVarAlpha` (`SubstFreshVarAlpha`),
  `alphaDBSubstFresh` (`AlphaSubstFresh`), `alphaDBVcRefresh` (`AlphaVcRefresh`),
  `alphaDBVcEq` (`vcEq`), `alphaDBSubstFun` (`AlphaSubstFun`), `alphaDBSubst2SubstFn`
  (`Subst2SubstFn`), `alphaDBSubstExists` (`SubstExists`), and `alphaDBSubstSwap` (`SubstSwap`).
- Section 11.2 (`main.tex:1250-1254`, `LamDBdetour.v:15-21`): equivalence of `Alpha` and
  `AlphaDB` at equal-length and empty contexts, and separation at unequal context lengths.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_10181

open scoped Papers.arxiv_2507_10181

/-! ### Decision Procedure for De Bruijn Terms and Detour Alpha-Equivalence -/

/-- Structural Boolean equality on locally nameless de Bruijn $\lambda$-terms `LamDB V`. -/
@[expose] def eqDB {V : Type*} [DecidableEq V] : LamDB V → LamDB V → Bool
  | .varDB x, .varDB y => decide (x = y)
  | .relDB i, .relDB j => decide (i = j)
  | .appDB f a, .appDB g b => eqDB f g && eqDB a b
  | .absDB b, .absDB c => eqDB b c
  | _, _ => false

/-- Boolean equality of two named de Bruijn variable nodes reduces to decidable equality. -/
@[simp] theorem eqDB_varDB_varDB {V : Type*} [DecidableEq V] (x y : V) :
    eqDB (.varDB x) (.varDB y) = decide (x = y) := rfl
/-- A named variable node and a relative index are unequal under `eqDB`. -/
@[simp] theorem eqDB_varDB_relDB {V : Type*} [DecidableEq V] (x : V) (j : ℕ) :
    eqDB (.varDB x) (.relDB j) = false := rfl
/-- A named variable node and an application node are unequal under `eqDB`. -/
@[simp] theorem eqDB_varDB_appDB {V : Type*} [DecidableEq V] (x : V) (g b : LamDB V) :
    eqDB (.varDB x) (.appDB g b) = false := rfl
/-- A named variable node and an abstraction node are unequal under `eqDB`. -/
@[simp] theorem eqDB_varDB_absDB {V : Type*} [DecidableEq V] (x : V) (c : LamDB V) :
    eqDB (.varDB x) (.absDB c) = false := rfl
/-- A relative index and a named variable node are unequal under `eqDB`. -/
@[simp] theorem eqDB_relDB_varDB {V : Type*} [DecidableEq V] (i : ℕ) (y : V) :
    eqDB (.relDB i) (.varDB y) = false := rfl
/-- Boolean equality of two relative de Bruijn indices reduces to decidable equality. -/
@[simp] theorem eqDB_relDB_relDB {V : Type*} [DecidableEq V] (i j : ℕ) :
    eqDB (.relDB i : LamDB V) (.relDB j) = decide (i = j) := rfl
/-- A relative index and an application node are unequal under `eqDB`. -/
@[simp] theorem eqDB_relDB_appDB {V : Type*} [DecidableEq V] (i : ℕ) (g b : LamDB V) :
    eqDB (.relDB i) (.appDB g b) = false := rfl
/-- A relative index and an abstraction node are unequal under `eqDB`. -/
@[simp] theorem eqDB_relDB_absDB {V : Type*} [DecidableEq V] (i : ℕ) (c : LamDB V) :
    eqDB (.relDB i) (.absDB c) = false := rfl
/-- An application node and a named variable node are unequal under `eqDB`. -/
@[simp] theorem eqDB_appDB_varDB {V : Type*} [DecidableEq V] (f a : LamDB V) (y : V) :
    eqDB (.appDB f a) (.varDB y) = false := rfl
/-- An application node and a relative index are unequal under `eqDB`. -/
@[simp] theorem eqDB_appDB_relDB {V : Type*} [DecidableEq V] (f a : LamDB V) (j : ℕ) :
    eqDB (.appDB f a) (.relDB j) = false := rfl
/-- Boolean equality of application nodes is the conjunction of component equalities. -/
@[simp] theorem eqDB_appDB_appDB {V : Type*} [DecidableEq V] (f a g b : LamDB V) :
    eqDB (.appDB f a) (.appDB g b) = (eqDB f g && eqDB a b) := rfl
/-- An application node and an abstraction node are unequal under `eqDB`. -/
@[simp] theorem eqDB_appDB_absDB {V : Type*} [DecidableEq V] (f a c : LamDB V) :
    eqDB (.appDB f a) (.absDB c) = false := rfl
/-- An abstraction node and a named variable node are unequal under `eqDB`. -/
@[simp] theorem eqDB_absDB_varDB {V : Type*} [DecidableEq V] (b : LamDB V) (y : V) :
    eqDB (.absDB b) (.varDB y) = false := rfl
/-- An abstraction node and a relative index are unequal under `eqDB`. -/
@[simp] theorem eqDB_absDB_relDB {V : Type*} [DecidableEq V] (b : LamDB V) (j : ℕ) :
    eqDB (.absDB b) (.relDB j) = false := rfl
/-- An abstraction node and an application node are unequal under `eqDB`. -/
@[simp] theorem eqDB_absDB_appDB {V : Type*} [DecidableEq V] (b g a : LamDB V) :
    eqDB (.absDB b) (.appDB g a) = false := rfl
/-- Boolean equality of abstraction nodes reduces to equality of their bodies. -/
@[simp] theorem eqDB_absDB_absDB {V : Type*} [DecidableEq V] (b c : LamDB V) :
    eqDB (.absDB b) (.absDB c) = eqDB b c := rfl

/-- Soundness and completeness of `eqDB` with respect to propositional equality on `LamDB V`. -/
theorem eqDB_spec {V : Type*} [DecidableEq V] (t u : LamDB V) : eqDB t u = true ↔ t = u := by
  induction t generalizing u with
  | varDB x => cases u <;> simp
  | relDB i => cases u <;> simp
  | appDB f a ihf iha => cases u <;> simp [Bool.and_eq_true, ihf, iha]
  | absDB b ih => cases u <;> simp [ih]

/-- Executable decision procedure for de Bruijn translation-induced $\alpha$-equivalence
`AlphaDB xs ys t u`. -/
@[expose] def decAlphaDB {V : Type*} [DecidableEq V] (xs ys : List V) (t u : Lam V) : Bool :=
  eqDB (lam2DB xs t) (lam2DB ys u)

/-- Soundness and completeness of `decAlphaDB` with respect to `AlphaDB`. -/
theorem decAlphaDBSpec {V : Type*} [DecidableEq V] (xs ys : List V) (t u : Lam V) :
    decAlphaDB xs ys t u = true ↔ AlphaDB xs ys t u :=
  eqDB_spec (lam2DB xs t) (lam2DB ys u)

/-- Positive de Bruijn decision example:
$(\lambda \text{"q"}.\ \text{"z"})\ \text{"y"} =_{\alpha_d}
(\lambda \text{"w"}.\ \text{"z"})\ \text{"y"}$. -/
theorem test1_db :
    AlphaDB [] [] (.app (.abs "q" (.var "z")) (.var "y"))
      (.app (.abs "w" (.var "z")) (.var "y")) := by
  rw [← decAlphaDBSpec]
  decide

/-- Negative de Bruijn decision example:
$(\lambda \text{"z"}.\ \text{"z"})\ \text{"y"} \neq_{\alpha_d}
(\lambda \text{"q"}.\ \text{"z"})\ \text{"y"}$. -/
theorem test2_db :
    ¬ AlphaDB [] [] (.app (.abs "z" (.var "z")) (.var "y"))
      (.app (.abs "q" (.var "z")) (.var "y")) := by
  rw [← decAlphaDBSpec]
  decide

/-! ### Executable Substitution and Variable Convention via the De Bruijn Detour -/

private lemma bindGlobal_substDBCtx_cancel {V : Type*} [DecidableEq V]
    (t : LamDB V) (x : V) (k : ℕ) (hx : x ∉ globals t) :
    bindGlobal x k (substDBCtx (.varDB x) k t) = t := by
  induction t generalizing k with
  | varDB v =>
    simp only [globals_varDB, List.mem_singleton] at hx
    simp [Ne.symm hx]
  | relDB i =>
    simp only [substDBCtx_relDB]
    split_ifs with hlt heq
    · simp [hlt]
    · subst heq; simp
    · have hpred : ¬ i - 1 < k := by omega
      simp [hpred]
      omega
  | appDB f a ihf iha =>
    simp only [globals_appDB, List.mem_append, not_or] at hx
    simp [ihf k hx.1, iha k hx.2]
  | absDB b ih =>
    simp only [globals_absDB] at hx
    simp [ih (k + 1) hx]

private lemma bvc_of_not_mem_vars {V : Type*} (t : Lam V) (q : V) (hq : q ∉ vars t) :
    BVC [q] t := by
  induction t with
  | var v => exact .var v
  | app f a ihf iha =>
    simp only [vars_app, List.mem_append, not_or] at hq
    exact .app f a (ihf hq.1) (iha hq.2)
  | abs x b ih =>
    simp only [vars_abs, List.mem_append, List.mem_singleton, not_or] at hq
    exact .abs x b (by simp [Ne.symm hq.2]) (ih hq.1)

/-- Fresh renaming rule under `AlphaDB`: if `y ∉ fv t` and `Subst x (.var y) t t'`, then
`λx. t` and `λy. t'` are `AlphaDB`-equivalent in empty contexts. -/
theorem alphaDBSubstFreshVarAlpha {V : Type*} [DecidableEq V]
    (t t' : Lam V) (x y : V) (hy : y ∉ fv t) (h : Subst x (.var y) t t') :
    AlphaDB [] [] (.abs x t) (.abs y t') := by
  change lam2DB [] (.abs x t) = lam2DB [] (.abs y t')
  simp only [lam2DB_abs, List.nil_append, LamDB.absDB.injEq]
  have e := subst_lam2DB_contextual [] [] x t (.var y) t' (by simp) h
  simp only [List.nil_append, List.append_nil, List.length_nil, lam2DB_var, findVar_nil] at e
  rw [lam2DB_singleton y t', ← e]
  symm
  apply bindGlobal_substDBCtx_cancel
  rw [globals_lam2DB]
  intro hin
  exact hy (List.mem_filter.mp hin).1

/-- Renaming `x` to a variable `y` not occurring in `t` preserves `AlphaDB`-equivalence under
abstractions. -/
theorem alphaDBSubstFresh {V : Type*} [DecidableEq V]
    (t : Lam V) (x y : V) (hy : y ∉ vars t) :
    AlphaDB [] [] (.abs x t) (.abs y (ssubst t x (.var y))) := by
  apply alphaDBSubstFreshVarAlpha
  · exact fun h => hy (fv_subset_vars t h)
  · exact bvcProp t x (.var y) [y] (fun _ hw => hw) (bvc_of_not_mem_vars t y hy)

/-- `vcRefresh t avoid` is `AlphaDB`-equivalent to `t` in empty contexts. -/
theorem alphaDBVcRefresh {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (avoid : List V) : AlphaDB [] [] t (vcRefresh t avoid) := by
  suffices ∀ n (t : Lam V), height t = n → AlphaDB [] [] t (vcRefresh t avoid) from
    this (height t) t rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn
    cases t with
    | var x =>
      simp only [vcRefresh_var]
      exact alphaDBRefl [] (.var x)
    | app f a =>
      simp only [height_app] at hn
      simp only [vcRefresh_app]
      exact alphaDBConvApp
        (ih (height f) (by omega) f rfl)
        (ih (height a) (by omega) a rfl)
    | abs x b =>
      simp only [height_abs] at hn
      simp only [vcRefresh_abs]
      split_ifs with hx
      · have hfresh := FreshSupply.fresh_not_mem ((vars b ++ avoid) ++ [x])
        simp only [List.mem_append, List.mem_singleton, not_or] at hfresh
        set y := FreshSupply.fresh ((vars b ++ avoid) ++ [x])
        have h1 : AlphaDB [] [] (.abs x b) (.abs y (ssubst b x (.var y))) :=
          alphaDBSubstFresh b x y hfresh.1.1
        have hb' : height (ssubst b x (.var y)) < n := by
          rw [ssubst_height]
          omega
        have h2 : AlphaDB [] [] (.abs y (ssubst b x (.var y)))
            (.abs y (vcRefresh (ssubst b x (.var y)) avoid)) :=
          alphaDBConvAbs y (ih _ hb' (ssubst b x (.var y)) rfl)
        exact alphaDBTrans h1 h2
      · exact alphaDBConvAbs x (ih (height b) (by omega) b rfl)

private lemma alphaDBSubstRefresh {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (protectedVar : Option V) (avoid : List V) :
    AlphaDB [] [] t (substRefresh t protectedVar avoid) := by
  suffices ∀ n (t : Lam V), height t = n →
      AlphaDB [] [] t (substRefresh t protectedVar avoid) from
    this (height t) t rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn
    cases t with
    | var x =>
      simp only [substRefresh_var]
      exact alphaDBRefl [] (.var x)
    | app f a =>
      simp only [height_app] at hn
      simp only [substRefresh_app]
      exact alphaDBConvApp
        (ih (height f) (by omega) f rfl)
        (ih (height a) (by omega) a rfl)
    | abs x b =>
      simp only [height_abs] at hn
      simp only [substRefresh_abs]
      split_ifs with hprot havoid
      · exact alphaDBRefl [] (.abs x b)
      · have hfresh := FreshSupply.fresh_not_mem (vars b ++ avoid ++ x :: protectedVar.toList)
        simp only [List.mem_append, List.mem_cons, not_or] at hfresh
        set y := FreshSupply.fresh (vars b ++ avoid ++ x :: protectedVar.toList)
        have h1 : AlphaDB [] [] (.abs x b) (.abs y (ssubst b x (.var y))) :=
          alphaDBSubstFresh b x y hfresh.1.1
        have hb' : height (ssubst b x (.var y)) < n := by
          rw [ssubst_height]
          omega
        have h2 : AlphaDB [] [] (.abs y (ssubst b x (.var y)))
            (.abs y (substRefresh (ssubst b x (.var y)) protectedVar avoid)) :=
          alphaDBConvAbs y (ih _ hb' (ssubst b x (.var y)) rfl)
        exact alphaDBTrans h1 h2
      · exact alphaDBConvAbs x (ih (height b) (by omega) b rfl)

/-- Congruence of `subst` with respect to closed-context `AlphaDB`. -/
theorem alphaDBSubstFun {V : Type*} [DecidableEq V] [FreshSupply V]
    (t t' : Lam V) (x : V) (u u' : Lam V)
    (hu : AlphaDB [] [] u u') (ht : AlphaDB [] [] t t') :
    AlphaDB [] [] (subst t x u) (subst t' x u') := by
  rw [substRefreshInvariant t x u, substRefreshInvariant t' x u']
  set r := substRefresh t (some x) (fv u)
  set r' := substRefresh t' (some x) (fv u')
  have hrr' : AlphaDB [] [] r r' :=
    alphaDBTrans (alphaDBSym (alphaDBSubstRefresh t (some x) (fv u)))
      (alphaDBTrans ht (alphaDBSubstRefresh t' (some x) (fv u')))
  exact alphaDBSubstAlpha r r' u u' (subst r x u) (subst r' x u') [] [] x x
    hu (alphaDBConvAbs x hrr') (substRefreshSpec t x u) (substRefreshSpec t' x u')

/-- Soundness of `subst` against relational substitution `Subst` under `AlphaDB`. -/
theorem alphaDBSubst2SubstFn {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (x : V) (u v : Lam V) (h : Subst x u t v) :
    AlphaDB [] [] (subst t x u) v := by
  rw [substRefreshInvariant t x u]
  set r := substRefresh t (some x) (fv u)
  have hrt : AlphaDB [] [] r t := alphaDBSym (alphaDBSubstRefresh t (some x) (fv u))
  exact alphaDBSubstAlpha r t u u (subst r x u) v [] [] x x
    (alphaDBRefl [] u) (alphaDBConvAbs x hrt) (substRefreshSpec t x u) h

private def localSubstRefresh {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (protectedVar : Option V) (avoid : List V) : Lam V :=
  match t with
  | .var x => .var x
  | .app f u => .app (localSubstRefresh f protectedVar avoid)
    (localSubstRefresh u protectedVar avoid)
  | .abs y u =>
    if y ∈ protectedVar.toList then
      .abs y u
    else if y ∈ avoid then
      let y' := FreshSupply.fresh (vars u ++ avoid ++ y :: protectedVar.toList)
      .abs y' (localSubstRefresh (ssubst u y (.var y')) protectedVar avoid)
    else
      .abs y (localSubstRefresh u protectedVar avoid)
termination_by height t
decreasing_by
  all_goals simp [height_app, height_abs, ssubst_height]
  all_goals omega

private lemma localSubstRefresh_eq {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (protectedVar : Option V) (avoid : List V) :
    localSubstRefresh t protectedVar avoid = substRefresh t protectedVar avoid := by
  suffices ∀ n (t : Lam V), height t = n →
      localSubstRefresh t protectedVar avoid = substRefresh t protectedVar avoid from
    this (height t) t rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn
    cases t with
    | var x =>
      simp only [substRefresh_var]
      rw [localSubstRefresh]
    | app f u =>
      simp only [height_app] at hn
      simp only [substRefresh_app]
      conv_lhs => rw [localSubstRefresh]
      rw [ih (height f) (by omega) f rfl, ih (height u) (by omega) u rfl]
    | abs y u =>
      simp only [height_abs] at hn
      simp only [substRefresh_abs]
      conv_lhs => rw [localSubstRefresh]
      split_ifs
      · rfl
      · set y' := FreshSupply.fresh (vars u ++ avoid ++ y :: protectedVar.toList)
        have hu' : height (ssubst u y (.var y')) < n := by rw [ssubst_height]; omega
        exact congrArg (Lam.abs y') (ih _ hu' _ rfl)
      · rw [ih (height u) (by omega) u rfl]

/-- Constructive specification witness for `subst` under `AlphaDB`: for all `t`, `u`, `x`, there
exists an `AlphaDB`-equivalent representative `t'` such that `Subst x u t' (subst t x u)`. -/
def alphaDBSubstExists {V : Type*} [DecidableEq V] [FreshSupply V]
    (t u : Lam V) (x : V) :
    { t' : Lam V // AlphaDB [] [] t' t ∧ Subst x u t' (subst t x u) } :=
  ⟨localSubstRefresh t (some x) (fv u), by
    rw [localSubstRefresh_eq]
    exact ⟨alphaDBSym (alphaDBSubstRefresh t (some x) (fv u)),
      by rw [substRefreshInvariant]; exact substRefreshSpec t x u⟩⟩

/-- Under `BVC xs t` and `fv u ⊆ xs`, pure capture-avoiding substitution `subst t x u` is
`AlphaDB`-equivalent to simple substitution `ssubst t x u`. -/
theorem alphaDBVcEq {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (x : V) (xs : List V) (u : Lam V)
    (hfu : fv u ⊆ xs) (hbvc : BVC xs t) :
    AlphaDB [] [] (subst t x u) (ssubst t x u) :=
  alphaDBSubst2SubstFn t x u (ssubst t x u) (bvcProp t x u xs (fun _ hw => hfu hw) hbvc)

/-- Computational Substitution Lemma under `AlphaDB`: if `x ≠ y` and `x ∉ fv v`, then
`subst (subst t x u) y v` is `AlphaDB`-equivalent to `subst (subst t y v) x (subst u y v)`. -/
theorem alphaDBSubstSwap {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (x : V) (u : Lam V) (y : V) (v : Lam V)
    (hxy : x ≠ y) (hx : x ∉ fv v) :
    AlphaDB [] [] (subst (subst t x u) y v) (subst (subst t y v) x (subst u y v)) := by
  set avoid : List V := fv v ++ fv u ++ [y, x]
  set t' : Lam V := vcRefresh t avoid
  set u' : Lam V := vcRefresh u avoid
  set v' : Lam V := vcRefresh v avoid
  have htα : AlphaDB [] [] t t' := alphaDBVcRefresh t avoid
  have huα : AlphaDB [] [] u u' := alphaDBVcRefresh u avoid
  have hvα : AlphaDB [] [] v v' := alphaDBVcRefresh v avoid
  have hbvct' : BVC avoid t' := vcRefreshProp t avoid
  have hbvcu' : BVC avoid u' := vcRefreshProp u avoid
  have hbvcv' : BVC avoid v' := vcRefreshProp v avoid
  have hsub_u' : fv u' ⊆ avoid := by
    intro w hw
    have hfv : fv u = fv u' := by simpa using alphaDBFV huα
    rw [← hfv] at hw
    simp [avoid, hw]
  have hsub_v' : fv v' ⊆ avoid := by
    intro w hw
    have hfv : fv v = fv v' := by simpa using alphaDBFV hvα
    rw [← hfv] at hw
    simp [avoid, hw]
  have hxv' : x ∉ fv v' := by
    have hfv : fv v = fv v' := by simpa using alphaDBFV hvα
    rw [← hfv]
    exact hx
  have h1 : AlphaDB [] [] (subst t' x u') (ssubst t' x u') :=
    alphaDBVcEq t' x avoid u' hsub_u' hbvct'
  have h2 : AlphaDB [] [] (subst t' y v') (ssubst t' y v') :=
    alphaDBVcEq t' y avoid v' hsub_v' hbvct'
  have h3 : AlphaDB [] [] (subst u' y v') (ssubst u' y v') :=
    alphaDBVcEq u' y avoid v' hsub_v' hbvcu'
  have hbvc_s1 : BVC avoid (ssubst t' x u') := bvcSsubst t' x avoid u' hbvcu' hbvct'
  have hbvc_s2 : BVC avoid (ssubst t' y v') := bvcSsubst t' y avoid v' hbvcv' hbvct'
  have hsub_s3 : fv (ssubst u' y v') ⊆ avoid := by
    intro w hw
    rcases fv_ssubst_subset u' y v' w hw with ⟨hw1, _⟩ | hw2
    · exact hsub_u' hw1
    · exact hsub_v' hw2
  have h_lhs1 : AlphaDB [] [] (subst (subst t x u) y v) (subst (subst t' x u') y v') :=
    alphaDBSubstFun _ _ y _ _ hvα (alphaDBSubstFun _ _ x _ _ huα htα)
  have h_lhs2 : AlphaDB [] [] (subst (subst t' x u') y v')
      (subst (ssubst t' x u') y v') :=
    alphaDBSubstFun _ _ y _ _ (alphaDBRefl [] v') h1
  have h_lhs3 : AlphaDB [] [] (subst (ssubst t' x u') y v')
      (ssubst (ssubst t' x u') y v') :=
    alphaDBVcEq (ssubst t' x u') y avoid v' hsub_v' hbvc_s1
  have h_swap : ssubst (ssubst t' x u') y v' =
      ssubst (ssubst t' y v') x (ssubst u' y v') :=
    ssubstSwap t' x y u' v' hxy
      (bvc_mono (fun _ hw => by simp only [List.mem_singleton] at hw; subst hw; simp [avoid])
        hbvct')
      hxv'
  have h_rhs1 : AlphaDB [] [] (subst (subst t y v) x (subst u y v))
      (subst (subst t' y v') x (subst u' y v')) :=
    alphaDBSubstFun _ _ x _ _ (alphaDBSubstFun _ _ y _ _ hvα huα)
      (alphaDBSubstFun _ _ y _ _ hvα htα)
  have h_rhs2 : AlphaDB [] [] (subst (subst t' y v') x (subst u' y v'))
      (subst (ssubst t' y v') x (ssubst u' y v')) :=
    alphaDBSubstFun _ _ x _ _ h3 h2
  have h_rhs3 : AlphaDB [] [] (subst (ssubst t' y v') x (ssubst u' y v'))
      (ssubst (ssubst t' y v') x (ssubst u' y v')) :=
    alphaDBVcEq (ssubst t' y v') x avoid (ssubst u' y v') hsub_s3 hbvc_s2
  have h_lhs : AlphaDB [] [] (subst (subst t x u) y v) (ssubst (ssubst t' x u') y v') :=
    alphaDBTrans h_lhs1 (alphaDBTrans h_lhs2 h_lhs3)
  have h_rhs : AlphaDB [] [] (subst (subst t y v) x (subst u y v))
      (ssubst (ssubst t' y v') x (ssubst u' y v')) :=
    alphaDBTrans h_rhs1 (alphaDBTrans h_rhs2 h_rhs3)
  rw [← h_swap] at h_rhs
  exact alphaDBTrans h_lhs (alphaDBSym h_rhs)

/-! ### Equivalence with Direct Inductive Alpha-Equivalence and Contextual Divergence -/

private lemma findVar_relDB_le {V : Type*} [DecidableEq V]
    (ctx : List V) (k m : ℕ) (z : V) (h : findVar ctx k z = .relDB m) : k ≤ m := by
  induction ctx using List.reverseRecOn generalizing k with
  | nil => simp at h
  | append_singleton ctx' c ih =>
    rw [findVar_snoc] at h
    by_cases hzc : z = c
    · simp only [hzc, ite_true, LamDB.relDB.injEq] at h
      omega
    · simp only [hzc, ite_false] at h
      have hle := ih (k + 1) h
      omega

private lemma findVar_eq_varDB_or_relDB {V : Type*} [DecidableEq V]
    (ctx : List V) (n : ℕ) (x : V) :
    (∃ v, findVar ctx n x = .varDB v) ∨ (∃ i, findVar ctx n x = .relDB i) := by
  induction ctx using List.reverseRecOn generalizing n with
  | nil => exact Or.inl ⟨x, rfl⟩
  | append_singleton ctx' y ih =>
    rw [findVar_snoc]
    split_ifs
    · exact Or.inr ⟨n, rfl⟩
    · exact ih (n + 1)

/-- At equal context lengths, `VarAlpha xs ys x y` coincides with equality of de Bruijn variable
lookups `findVar xs n x = findVar ys n y`. -/
theorem varAlpha_iff_findVar_of_length_eq {V : Type*} [DecidableEq V]
    {xs ys : List V} (hlen : xs.length = ys.length) (n : ℕ) (x y : V) :
    VarAlpha xs ys x y ↔ findVar xs n x = findVar ys n y := by
  induction xs using List.reverseRecOn generalizing ys n with
  | nil =>
    cases ys with
    | nil => simp
    | cons => simp at hlen
  | append_singleton xs' a ih =>
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys', b, rfl⟩
    · simp at hlen
    · rw [List.concat_eq_append] at hlen ⊢
      have hlen' : xs'.length = ys'.length := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      rw [varAlpha_snoc_iff, findVar_snoc, findVar_snoc]
      by_cases hxa : x = a <;> by_cases hyb : y = b
      · simp [hxa, hyb]
      · simp only [hxa, hyb, ite_true, ite_false, true_and, ne_eq, not_true_eq_false, false_and,
          or_false, false_iff]
        intro heq
        have hle := findVar_relDB_le ys' (n + 1) n y heq.symm
        omega
      · simp only [hxa, hyb, ite_false, ite_true, and_false, ne_eq, not_true_eq_false, false_and,
          or_self, false_iff]
        intro heq
        have hle := findVar_relDB_le xs' (n + 1) n x heq
        omega
      · simp [hxa, hyb, ih hlen' (n + 1)]

/-- At equal context lengths, direct inductive $\alpha$-equivalence `Alpha xs ys t u` coincides
with de Bruijn translation $\alpha$-equivalence `AlphaDB xs ys t u`. -/
theorem alpha_iff_alphaDB_of_length_eq {V : Type*} [DecidableEq V]
    {xs ys : List V} (hlen : xs.length = ys.length) (t u : Lam V) :
    Alpha xs ys t u ↔ AlphaDB xs ys t u := by
  induction t generalizing xs ys u with
  | var x =>
    cases u with
    | var y =>
      rw [alpha_var_iff]
      exact varAlpha_iff_findVar_of_length_eq hlen 0 x y
    | app g a =>
      simp only [alpha_var_app, false_iff]
      intro h
      change findVar xs 0 x = LamDB.appDB (lam2DB ys g) (lam2DB ys a) at h
      rcases findVar_eq_varDB_or_relDB xs 0 x with ⟨_, h0⟩ | ⟨_, h0⟩ <;> simp [h0] at h
    | abs b body =>
      simp only [alpha_var_abs, false_iff]
      intro h
      change findVar xs 0 x = LamDB.absDB (lam2DB (ys ++ [b]) body) at h
      rcases findVar_eq_varDB_or_relDB xs 0 x with ⟨_, h0⟩ | ⟨_, h0⟩ <;> simp [h0] at h
  | app f a ihf iha =>
    cases u with
    | var y =>
      simp only [alpha_app_var, false_iff]
      intro h
      change LamDB.appDB (lam2DB xs f) (lam2DB xs a) = findVar ys 0 y at h
      rcases findVar_eq_varDB_or_relDB ys 0 y with ⟨_, h0⟩ | ⟨_, h0⟩ <;> simp [h0] at h
    | app g b =>
      rw [alpha_app_iff]
      change (Alpha xs ys f g ∧ Alpha xs ys a b) ↔
        LamDB.appDB (lam2DB xs f) (lam2DB xs a) = LamDB.appDB (lam2DB ys g) (lam2DB ys b)
      simp only [LamDB.appDB.injEq]
      exact and_congr (ihf hlen g) (iha hlen b)
    | abs b body =>
      simp only [alpha_app_abs, false_iff]
      intro h
      change LamDB.appDB (lam2DB xs f) (lam2DB xs a) = LamDB.absDB (lam2DB (ys ++ [b]) body) at h
      simp at h
  | abs x body ih =>
    cases u with
    | var y =>
      simp only [alpha_abs_var, false_iff]
      intro h
      change LamDB.absDB (lam2DB (xs ++ [x]) body) = findVar ys 0 y at h
      rcases findVar_eq_varDB_or_relDB ys 0 y with ⟨_, h0⟩ | ⟨_, h0⟩ <;> simp [h0] at h
    | app g b =>
      simp only [alpha_abs_app, false_iff]
      intro h
      change LamDB.absDB (lam2DB (xs ++ [x]) body) = LamDB.appDB (lam2DB ys g) (lam2DB ys b) at h
      simp at h
    | abs y body' =>
      rw [alpha_abs_iff]
      change Alpha (xs ++ [x]) (ys ++ [y]) body body' ↔
        LamDB.absDB (lam2DB (xs ++ [x]) body) = LamDB.absDB (lam2DB (ys ++ [y]) body')
      simp only [LamDB.absDB.injEq]
      exact ih (by simp [hlen]) body'

/-- On empty contexts, direct inductive $\alpha$-equivalence `Alpha [] [] t u` coincides with
de Bruijn translation $\alpha$-equivalence `AlphaDB [] [] t u`. -/
theorem alpha_iff_alphaDB {V : Type*} [DecidableEq V] (t u : Lam V) :
    Alpha [] [] t u ↔ AlphaDB [] [] t u :=
  alpha_iff_alphaDB_of_length_eq rfl t u

/-- Counterexample showing that at contexts of different lengths, `AlphaDB xs ys t u` can hold
even when `Alpha xs ys t u` fails (because unused outer context entries disappear under
`lam2DB`). -/
theorem alphaDB_not_implies_alpha_diff_length :
    ∃ (xs ys : List ℕ) (t u : Lam ℕ), AlphaDB xs ys t u ∧ ¬ Alpha xs ys t u := by
  refine ⟨[0], [], .var 1, .var 1, ?_, ?_⟩
  · rw [← decAlphaDBSpec]
    decide
  · simp [alpha_var_iff]

end Papers.arxiv_2507_10181
