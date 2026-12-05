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
import Papers.arxiv_2507_10181.SyntaxAlpha
import Papers.arxiv_2507_10181.SubstitutionProps

/-!
# Capture-Avoiding Substitution Function

This module defines the variable-refreshing auxiliary procedure `substRefresh` and verifies the
total well-founded capture-avoiding substitution function `subst` (defined in `Defs`) against the
relational specification `Subst` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), following Section 7 (`\ref{s:subst_impl}`) and `LamDirect.v` of Apinis and Ahman
(*A simple formalization of alpha-equivalence*, `arXiv:2507.10181v7`, LMCS 22(4:15), 2026).

## Main declarations

- `alphaSubstFresh'`, `alphaSubstFresh`: freshness-preserving $\alpha$-equivalence under simple
  variable renaming `ssubst t x (.var y)`.
- `substIsSimpleSubst`: agreement of relational substitution `Subst x u t v` with simple
  substitution `ssubst t x u`.
- `substRefresh`, `substRefresh_var`, `substRefresh_app`, `substRefresh_abs`: well-founded
  binder-refreshing procedure avoiding `avoid` while preserving `protectedVar`, together with
  `@[simp]` equational lemmas.
- `alphaSubstRefresh`, `substRefreshSpec`, `substRefreshInvariant`: $\alpha$-equivalence
  preservation, relational soundness on refreshed terms, and invariance of `subst` under
  `substRefresh`.
- `alphaSubstFun`, `subst2SubstFn`, `substExists`: congruence of `subst` under
  $\alpha$-equivalence, soundness against `Subst`, and existence of an $\alpha$-equivalent
  representative realizing `Subst`.
- `subst_string_benchmark`: benchmark sanity check on `Lam String`.

## Source correspondence

- Section `\ref{s:subst_impl}` and `LamDirect.v`: `alphaSubstFresh'` (`AlphaSubstFresh'`),
  `alphaSubstFresh` (`AlphaSubstFresh`), `substIsSimpleSubst` (`SubstIsSimpleSubst`),
  `substRefresh`, `alphaSubstRefresh` (`AlphaSubstRefresh`), `substRefreshSpec`
  (`SubstRefreshSpec`), `substRefreshInvariant` (`SubstRefreshInvariant`), `alphaSubstFun`
  (`AlphaSubstFun`), `subst2SubstFn` (`Subst2SubstFn`), and `substExists` (`SubstExists`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_10181

open scoped Papers.arxiv_2507_10181

/-! ### Fresh Renaming and Relational-to-Simple Equivalence -/

private lemma varAlpha_fresh_head {V : Type*} (x y : V) (ys : List V)
    (hx : x ∉ ys) (hy : y ∉ ys) : VarAlpha ([x] ++ ys) ([y] ++ ys) x y := by
  induction ys using List.reverseRecOn with
  | nil => exact .here [] [] x y
  | append_singleton ys' a ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at hx hy
    simp only [← List.append_assoc]
    exact .there _ _ x y a a hx.2 hy.2 (ih hx.1 hy.1)

/-- Contextual $\alpha$-equivalence between a term under context `[x] ++ ys` and its simple
fresh renaming `ssubst t x (.var y)` under context `[y] ++ ys`, whenever `x, y ∉ ys` and
`y ∉ vars t`. -/
theorem alphaSubstFresh' {V : Type*} [DecidableEq V] (t : Lam V) (x y : V) (ys : List V)
    (hx : x ∉ ys) (hy : y ∉ ys) (hyt : y ∉ vars t) :
    Alpha ([x] ++ ys) ([y] ++ ys) t (ssubst t x (.var y)) := by
  induction t generalizing ys with
  | var v =>
    simp only [vars_var, List.mem_singleton] at hyt
    by_cases hvx : v = x
    · rcases hvx with rfl
      simp only [ssubst_var, ite_true]
      exact .var _ _ v y (varAlpha_fresh_head v y ys hx hy)
    · simp only [ssubst_var, hvx, ite_false]
      have hα := alphaCtxWeaken (.var v) (.var v) ys [] ys [] x y rfl
        (alphaRefl (.var v) ys)
        ⟨Or.inl (by simp [Ne.symm hvx]), Or.inl (by simp [hyt])⟩
      simpa using hα
  | app f u ihf ihu =>
    simp only [vars_app, List.mem_append, not_or] at hyt
    simp only [ssubst_app]
    exact .app _ _ _ _ _ _ (ihf ys hx hy hyt.1) (ihu ys hx hy hyt.2)
  | abs z u ih =>
    simp only [vars_abs, List.mem_append, List.mem_singleton, not_or] at hyt
    by_cases hzx : z = x
    · rcases hzx with rfl
      simp only [ssubst_abs, ite_true]
      rw [alpha_abs_iff]
      have hyu : y ∉ fv u := fun hmem => hyt.1 (fv_subset_vars u hmem)
      have hα := alphaCtxWeaken u u (ys ++ [z]) [] (ys ++ [z]) [] z y rfl
        (alphaRefl u (ys ++ [z])) ⟨Or.inr (by simp), Or.inl hyu⟩
      simpa [List.append_assoc] using hα
    · simp only [ssubst_abs, hzx, ite_false]
      rw [alpha_abs_iff]
      have hxz' : x ∉ ys ++ [z] := by simp [hx, Ne.symm hzx]
      have hyz' : y ∉ ys ++ [z] := by simp [hy, hyt.2]
      simpa [List.append_assoc] using ih (ys ++ [z]) hxz' hyz' hyt.1

/-- Renaming `x` to a variable `y` not occurring in `t` yields an $\alpha$-equivalent term under
singleton contexts `[x]` and `[y]`. -/
theorem alphaSubstFresh {V : Type*} [DecidableEq V] (t : Lam V) (x y : V)
    (hyt : y ∉ vars t) : Alpha [x] [y] t (ssubst t x (.var y)) :=
  alphaSubstFresh' t x y [] List.not_mem_nil List.not_mem_nil hyt

/-- Whenever relational capture-avoiding substitution `Subst x u t v` holds, simple
substitution `ssubst t x u` already produces `v`. -/
theorem substIsSimpleSubst {V : Type*} [DecidableEq V] (t : Lam V) (x : V) (u v : Lam V)
    (h : Subst x u t v) : ssubst t x u = v := by
  induction h with
  | varEq => simp
  | varNeq w hwx => simp [hwx]
  | app _ _ _ _ _ _ ihf iht => simp [ihf, iht]
  | absEq _ => simp
  | absNF y _ _ hyx _ _ ih => simp [hyx, ih]

/-! ### Variable Refreshing for Capture-Avoiding Substitution -/

/-- Well-founded binder-refreshing procedure `substRefresh t protectedVar avoid`, renaming
abstraction binders in `avoid` (unless shadowed by `protectedVar`) to fresh variables not
occurring in the body, `avoid`, or `protectedVar`. -/
def substRefresh {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (protectedVar : Option V) (avoid : List V) : Lam V :=
  match t with
  | .var x => .var x
  | .app f u => .app (substRefresh f protectedVar avoid) (substRefresh u protectedVar avoid)
  | .abs y u =>
    if y ∈ protectedVar.toList then
      .abs y u
    else if y ∈ avoid then
      let y' := FreshSupply.fresh (vars u ++ avoid ++ y :: protectedVar.toList)
      .abs y' (substRefresh (ssubst u y (.var y')) protectedVar avoid)
    else
      .abs y (substRefresh u protectedVar avoid)
termination_by height t
decreasing_by
  all_goals simp [height_app, height_abs, ssubst_height]
  all_goals omega

/-- Unfolding equation for `substRefresh` on a variable term. -/
@[simp] theorem substRefresh_var {V : Type*} [DecidableEq V] [FreshSupply V]
    (x : V) (protectedVar : Option V) (avoid : List V) :
    substRefresh (.var x) protectedVar avoid = .var x := by
  rw [substRefresh]

/-- Unfolding equation for `substRefresh` on an application term. -/
@[simp] theorem substRefresh_app {V : Type*} [DecidableEq V] [FreshSupply V]
    (f u : Lam V) (protectedVar : Option V) (avoid : List V) :
    substRefresh (.app f u) protectedVar avoid =
      .app (substRefresh f protectedVar avoid) (substRefresh u protectedVar avoid) := by
  rw [substRefresh]

/-- Unfolding equation for `substRefresh` on an abstraction term. -/
@[simp] theorem substRefresh_abs {V : Type*} [DecidableEq V] [FreshSupply V]
    (y : V) (u : Lam V) (protectedVar : Option V) (avoid : List V) :
    substRefresh (.abs y u) protectedVar avoid =
      if y ∈ protectedVar.toList then
        .abs y u
      else if y ∈ avoid then
        let y' := FreshSupply.fresh (vars u ++ avoid ++ y :: protectedVar.toList)
        .abs y' (substRefresh (ssubst u y (.var y')) protectedVar avoid)
      else
        .abs y (substRefresh u protectedVar avoid) := by
  conv_lhs => rw [substRefresh]

/-- Binder refreshing via `substRefresh` preserves closed-context $\alpha$-equivalence. -/
theorem alphaSubstRefresh {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (protectedVar : Option V) (avoid : List V) :
    Alpha [] [] t (substRefresh t protectedVar avoid) := by
  suffices ∀ n (t : Lam V), height t = n →
      Alpha [] [] t (substRefresh t protectedVar avoid) from
    this (height t) t rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn
    cases t with
    | var x =>
      simp only [substRefresh_var]
      exact alphaRefl (.var x) []
    | app f u =>
      simp only [height_app] at hn
      simp only [substRefresh_app]
      have hf : height f < n := by omega
      have hu : height u < n := by omega
      exact .app [] [] f _ u _ (ih (height f) hf f rfl) (ih (height u) hu u rfl)
    | abs y u =>
      simp only [height_abs] at hn
      simp only [substRefresh_abs]
      split_ifs with hyp hya
      · exact alphaRefl (.abs y u) []
      · have hfresh := FreshSupply.fresh_not_mem (vars u ++ avoid ++ y :: protectedVar.toList)
        simp only [List.mem_append, List.mem_cons, not_or] at hfresh
        set y' := FreshSupply.fresh (vars u ++ avoid ++ y :: protectedVar.toList)
        have hy'u : y' ∉ vars u := hfresh.1.1
        have h1 : Alpha [y] [y'] u (ssubst u y (.var y')) := alphaSubstFresh u y y' hy'u
        have hu' : height (ssubst u y (.var y')) < n := by
          rw [ssubst_height]
          omega
        have h2 : Alpha [] [] (ssubst u y (.var y'))
            (substRefresh (ssubst u y (.var y')) protectedVar avoid) :=
          ih (height (ssubst u y (.var y'))) hu' (ssubst u y (.var y')) rfl
        have h2' : Alpha [y'] [y'] (ssubst u y (.var y'))
            (substRefresh (ssubst u y (.var y')) protectedVar avoid) :=
          (alphaCtxImplGlobs _ _ [] [] [y'] rfl).mp h2
        exact .abs [] [] y y' _ _ (alphaTrans h1 h2')
      · have hu : height u < n := by omega
        exact alphaConvAbs y (ih (height u) hu u rfl)

/-! ### Specification and Soundness of `subst` -/

/-- After refreshing `t` with `substRefresh t (some y) (fv u)`, relational substitution `Subst`
holds directly for `subst ... y u`. -/
theorem substRefreshSpec {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (y : V) (u : Lam V) :
    Subst y u (substRefresh t (some y) (fv u))
      (subst (substRefresh t (some y) (fv u)) y u) := by
  suffices ∀ n (t : Lam V), height t = n →
      Subst y u (substRefresh t (some y) (fv u))
        (subst (substRefresh t (some y) (fv u)) y u) from
    this (height t) t rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn
    cases t with
    | var x =>
      simp only [substRefresh_var, subst_var]
      by_cases hxy : x = y
      · subst hxy; simp only [ite_true]; exact .varEq
      · simp only [hxy, ite_false]; exact .varNeq x hxy
    | app f v =>
      simp only [height_app] at hn
      simp only [substRefresh_app, subst_app]
      have hf : height f < n := by omega
      have hv : height v < n := by omega
      exact .app _ _ _ _ (ih (height f) hf f rfl) (ih (height v) hv v rfl)
    | abs z v =>
      simp only [height_abs] at hn
      simp only [substRefresh_abs, Option.toList_some, List.mem_singleton]
      by_cases hzy : z = y
      · subst hzy
        simp only [ite_true, subst_abs]
        exact .absEq v
      · simp only [hzy, ite_false]
        by_cases hzf : z ∈ fv u
        · simp only [hzf, ite_true, subst_abs]
          have hfresh := FreshSupply.fresh_not_mem (vars v ++ fv u ++ [z, y])
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            not_or] at hfresh
          set q := FreshSupply.fresh (vars v ++ fv u ++ [z, y])
          have hqy : q ≠ y := hfresh.2.2
          have hqfu : q ∉ fv u := hfresh.1.2
          simp only [hqy, hqfu, ite_false]
          have hv' : height (ssubst v z (.var q)) < n := by
            rw [ssubst_height]; omega
          exact .absNF q _ _ hqy hqfu (ih _ hv' (ssubst v z (.var q)) rfl)
        · simp only [hzf, ite_false, subst_abs, hzy]
          have hv : height v < n := by omega
          exact .absNF z _ _ hzy hzf (ih _ hv v rfl)

/-- Running `subst` on `t` produces the exact same term as running `subst` on the refreshed term
`substRefresh t (some x) (fv u)`. -/
theorem substRefreshInvariant {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (x : V) (u : Lam V) :
    subst t x u = subst (substRefresh t (some x) (fv u)) x u := by
  suffices ∀ n (t : Lam V), height t = n →
      subst t x u = subst (substRefresh t (some x) (fv u)) x u from
    this (height t) t rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn
    cases t with
    | var v => simp
    | app f v =>
      simp only [height_app] at hn
      simp only [substRefresh_app, subst_app]
      have hf : height f < n := by omega
      have hv : height v < n := by omega
      rw [ih (height f) hf f rfl, ih (height v) hv v rfl]
    | abs y v =>
      simp only [height_abs] at hn
      simp only [substRefresh_abs, Option.toList_some, List.mem_singleton]
      by_cases hyx : y = x
      · subst hyx
        simp [subst_abs]
      · simp only [hyx, ite_false]
        by_cases hyf : y ∈ fv u
        · simp only [hyf, ite_true, subst_abs, hyx, ite_false]
          have hfresh := FreshSupply.fresh_not_mem (vars v ++ fv u ++ [y, x])
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            not_or] at hfresh
          set q := FreshSupply.fresh (vars v ++ fv u ++ [y, x])
          have hqx : q ≠ x := hfresh.2.2
          have hqfu : q ∉ fv u := hfresh.1.2
          simp only [hqx, hqfu, ite_false]
          have hv' : height (ssubst v y (.var q)) < n := by
            rw [ssubst_height]; omega
          exact congrArg (Lam.abs q) (ih _ hv' (ssubst v y (.var q)) rfl)
        · simp only [hyf, ite_false, subst_abs, hyx]
          have hv : height v < n := by omega
          exact congrArg (Lam.abs y) (ih _ hv v rfl)

/-- Congruence of the capture-avoiding substitution function `subst` with respect to
closed-context $\alpha$-equivalence. -/
theorem alphaSubstFun {V : Type*} [DecidableEq V] [FreshSupply V]
    (t t' : Lam V) (x : V) (u u' : Lam V)
    (hu : Alpha [] [] u u') (ht : Alpha [] [] t t') :
    Alpha [] [] (subst t x u) (subst t' x u') := by
  rw [substRefreshInvariant t x u, substRefreshInvariant t' x u']
  set r := substRefresh t (some x) (fv u)
  set r' := substRefresh t' (some x) (fv u')
  have hrr' : Alpha [] [] r r' :=
    alphaTrans (alphaSym (alphaSubstRefresh t (some x) (fv u)))
      (alphaTrans ht (alphaSubstRefresh t' (some x) (fv u')))
  exact substAlpha r r' u u' (subst r x u) (subst r' x u') [] [] x x
    hu (alphaConvAbs x hrr') (substRefreshSpec t x u) (substRefreshSpec t' x u')

/-- Soundness of `subst` against relational substitution: if `Subst x u t t'`, then
`subst t x u` is $\alpha$-equivalent to `t'`. -/
theorem subst2SubstFn {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (x : V) (u t' : Lam V) (h : Subst x u t t') :
    Alpha [] [] (subst t x u) t' := by
  rw [substRefreshInvariant t x u]
  set r := substRefresh t (some x) (fv u)
  have hrt : Alpha [] [] r t := alphaSym (alphaSubstRefresh t (some x) (fv u))
  exact substAlpha r t u u (subst r x u) t' [] [] x x
    (alphaRefl u []) (alphaConvAbs x hrt) (substRefreshSpec t x u) h

/-- Constructive specification witness for `subst`: for every `t`, `u`, and `x`, there exists an
$\alpha$-equivalent representative `t'` such that `Subst x u t' (subst t x u)`. -/
def substExists {V : Type*} [DecidableEq V] [FreshSupply V] (t u : Lam V) (x : V) :
    { t' : Lam V // Alpha [] [] t' t ∧ Subst x u t' (subst t x u) } :=
  ⟨substRefresh t (some x) (fv u),
    alphaSym (alphaSubstRefresh t (some x) (fv u)),
    by rw [substRefreshInvariant]; exact substRefreshSpec t x u⟩

/-- Benchmark sanity check on `Lam String`: `subst (.abs "z" (.var "x")) "x" (.var "z")` is
$\alpha$-equivalent to `.abs "q" (.var "z")`. -/
theorem subst_string_benchmark :
    Alpha ([] : List String) []
      (subst (.abs "z" (.var "x")) "x" (.var "z")) (.abs "q" (.var "z")) := by
  simp only [subst_abs, vars_var, fv_var, List.mem_singleton,
    show ("z" : String) ≠ "x" by decide, ite_false, ite_true,
    ssubst_var, show ("x" : String) ≠ "z" by decide, subst_var]
  have hfresh := FreshSupply.fresh_not_mem (["x"] ++ ["z"] ++ ["z", "x"])
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hfresh
  set q := FreshSupply.fresh (["x"] ++ ["z"] ++ ["z", "x"])
  have hqz : "z" ≠ q := Ne.symm hfresh.2.1
  rw [alpha_abs_iff, alpha_var_iff]
  rw [varAlpha_snoc_iff]
  exact Or.inr ⟨hqz, by decide, .global "z"⟩

end Papers.arxiv_2507_10181
