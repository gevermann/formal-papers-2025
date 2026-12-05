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
import Papers.arxiv_2507_10181.Substitution

/-!
# Barendregt's Variable Convention and the Substitution Lemma

This module formalizes Barendregt's Variable Convention (`BVC`), the binder-refreshing properties
of `vcRefresh` (defined in `Defs`), and both the computational and relational forms of
Barendregt's Substitution Lemma under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), following Sections 9 and 10 (`\ref{s:bvc}` and `\ref{s:subst_lemma}`) and
`LamDirect.v` of Apinis and Ahman (*A simple formalization of alpha-equivalence*,
`arXiv:2507.10181v7`, LMCS 22(4:15), 2026).

Following the paper's approach, `BVC xs t` (defined in `Defs`) states that no variable in `xs`
occurs as a $\lambda$-abstraction binder in `t`. Under `BVC xs t` and `fv v ⊆ xs`, capture-avoiding
substitution `subst t x v` agrees up to $\alpha$-equivalence with simple (non-capture-avoiding)
substitution `ssubst t x v` (`vcEq`), without requiring `x ∈ xs`. The well-founded refreshing
procedure `vcRefresh t xs` (defined in `Defs`) renames binders in `xs` via `FreshSupply`,
preserving $\alpha$-equivalence (`alphaVcRefresh`) and establishing `BVC xs` (`vcRefreshProp`).
Refreshing all free variables reduces the computational Substitution Lemma (`substComm`) to the
structural commutation law `ssubstSwap` for simple substitution, while the relational Substitution
Lemma (`substSwap`) is proved directly by structural induction on terms.

## Main declarations

- `bvc_var`, `bvc_app_iff`, `bvc_abs_iff`, `bvc_mono`: inversion lemmas and context
  antitonicity for Barendregt's Variable Convention `BVC`.
- `bvcProp`, `vcEq`, `bvcSsubst`, `ssubstSwap`: soundness of simple substitution under `BVC`,
  equivalence between `subst` and `ssubst`, preservation of `BVC` under `ssubst`, and the
  commutation identity for simple substitution.
- `alphaVcRefresh`, `vcRefreshProp`: $\alpha$-equivalence preservation and `BVC` establishment for
  `vcRefresh`.
- `substComm`, `substSwap`: computational and relational Substitution Lemmas.
- `intendedDomainWitness`: concrete non-degenerate witness on `Lam String` verifying joint
  satisfiability of 5-constructor `Subst`, `vcRefresh`, `alphaVcRefresh`, `vcRefreshProp`, `vcEq`,
  `substExists`, `substComm`, and `substSwap` on terms with capture and shadowing.

## Source correspondence

- Section `\ref{s:bvc}` and `LamDirect.v`: `bvcProp` (`VCprop`), `vcEq` (`vcEq`), `bvcSsubst`
  (`VCssubst`), `ssubstSwap` (`SSubstSwap`), `alphaVcRefresh` (`AlphaVcRefresh`), `vcRefreshProp`
  (`vcRefreshProp`).
- Section `\ref{s:subst_lemma}` and `LamDirect.v`: `substComm` (`SubstSwap`) and `substSwap`
  (`SubstSwapRel`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_10181

open scoped Papers.arxiv_2507_10181

/-! ### Barendregt's Variable Convention -/

/-- Every variable term satisfies `BVC xs`. -/
@[simp]
theorem bvc_var {V : Type*} (xs : List V) (v : V) : BVC xs (.var v) :=
  .var v

/-- Inversion of `BVC` on an application term. -/
theorem bvc_app_iff {V : Type*} (xs : List V) (f t : Lam V) :
    BVC xs (.app f t) ↔ BVC xs f ∧ BVC xs t := by
  constructor
  · intro h
    cases h with
    | app _ _ hf ht => exact ⟨hf, ht⟩
  · exact fun ⟨hf, ht⟩ => .app f t hf ht

/-- Inversion of `BVC` on an abstraction term. -/
theorem bvc_abs_iff {V : Type*} (xs : List V) (v : V) (t : Lam V) :
    BVC xs (.abs v t) ↔ v ∉ xs ∧ BVC xs t := by
  constructor
  · intro h
    cases h with
    | abs _ _ hv ht => exact ⟨hv, ht⟩
  · exact fun ⟨hv, ht⟩ => .abs v t hv ht

/-- Antitonicity (contravariance) of `BVC` under inclusion of forbidden binder lists: if
`xs ⊆ ys` and no variable in `ys` is used as a binder in `t`, then neither is any variable
in `xs`. -/
theorem bvc_mono {V : Type*} {xs ys : List V} {t : Lam V}
    (hsub : xs ⊆ ys) (ht : BVC ys t) : BVC xs t := by
  induction ht with
  | var v => exact .var v
  | app f t _ _ ihf iht => exact .app f t ihf iht
  | abs v t hv _ ih => exact .abs v t (fun h => hv (@hsub v h)) ih

/-- Under `BVC ts t`, if every free variable of `v` belongs to `ts`, then simple substitution
`ssubst t x v` is a valid derivation of relational capture-avoiding substitution
`Subst x v t (ssubst t x v)`. -/
theorem bvcProp {V : Type*} [DecidableEq V] (t : Lam V) (x : V) (v : Lam V) (ts : List V) :
    (∀ w ∈ fv v, w ∈ ts) → BVC ts t → Subst x v t (ssubst t x v) := by
  intro hv hbvc
  induction t with
  | var w =>
    by_cases hwx : w = x
    · subst hwx
      simp only [ssubst_var, ite_true]
      exact .varEq
    · simp only [ssubst_var, hwx, ite_false]
      exact .varNeq w hwx
  | app f u ihf ihu =>
    rw [bvc_app_iff] at hbvc
    simp only [ssubst_app]
    exact .app f (ssubst f x v) u (ssubst u x v) (ihf hbvc.1) (ihu hbvc.2)
  | abs y u ih =>
    rw [bvc_abs_iff] at hbvc
    rcases hbvc with ⟨hy_not_mem, hbvc_u⟩
    by_cases hyx : y = x
    · subst hyx
      simp only [ssubst_abs, ite_true]
      exact .absEq u
    · have hyv : y ∉ fv v := fun h => hy_not_mem (hv y h)
      simp only [ssubst_abs, hyx, ite_false]
      exact .absNF y u (ssubst u x v) hyx hyv (ih hbvc_u)

/-- Under `BVC xs t` and `fv v ⊆ xs`, pure capture-avoiding substitution `subst t x v` is
$\alpha$-equivalent to simple substitution `ssubst t x v`. -/
theorem vcEq {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (x : V) (xs : List V) (v : Lam V) :
    fv v ⊆ xs → BVC xs t → Alpha [] [] (subst t x v) (ssubst t x v) :=
  fun hv hbvc => subst2SubstFn t x v (ssubst t x v) (bvcProp t x v xs (fun _ hw => hv hw) hbvc)

/-- Simple substitution preserves `BVC xs` whenever both the target term and the substituted term
satisfy `BVC xs`. -/
theorem bvcSsubst {V : Type*} [DecidableEq V] (t : Lam V) (x : V) (xs : List V) (v : Lam V) :
    BVC xs v → BVC xs t → BVC xs (ssubst t x v) := by
  intro hv ht
  induction t with
  | var w =>
    by_cases hwx : w = x
    · simp [hwx, hv]
    · simp [hwx]
  | app f u ihf ihu =>
    rw [bvc_app_iff] at ht
    simp [bvc_app_iff, ihf ht.1, ihu ht.2]
  | abs y u ih =>
    rw [bvc_abs_iff] at ht
    by_cases hyx : y = x
    · subst hyx
      simp [bvc_abs_iff, ht.1, ht.2]
    · simp [bvc_abs_iff, hyx, ht.1, ih ht.2]

/-- Commutation law for simple substitution: if `x ≠ y`, `y` is not used as a binder in `t`, and
`x ∉ fv u2`, then `ssubst (ssubst t x u1) y u2 = ssubst (ssubst t y u2) x (ssubst u1 y u2)`. -/
theorem ssubstSwap {V : Type*} [DecidableEq V] (t : Lam V) (x y : V) (u1 u2 : Lam V) :
    x ≠ y → BVC [y] t → x ∉ fv u2 →
    ssubst (ssubst t x u1) y u2 = ssubst (ssubst t y u2) x (ssubst u1 y u2) := by
  intro hxy hbvc hxu2
  induction t with
  | var w =>
    by_cases hwx : w = x
    · subst hwx
      simp only [ssubst_var, ite_true, hxy, ite_false]
    · by_cases hwy : w = y
      · subst hwy
        simp only [ssubst_var, hxy.symm, ite_false, ite_true]
        exact (ssubst_unused u2 x (ssubst u1 w u2) hxu2).symm
      · simp [hwx, hwy]
  | app f u ihf ihu =>
    rw [bvc_app_iff] at hbvc
    simp only [ssubst_app, ihf hbvc.1, ihu hbvc.2]
  | abs z t₁ ih =>
    rw [bvc_abs_iff] at hbvc
    have hzy : z ≠ y := by simpa using hbvc.1
    by_cases hzx : z = x
    · subst hzx
      simp only [ssubst_abs, ite_true, hxy, ite_false]
    · simp only [ssubst_abs, hzx, ite_false, hzy, ih hbvc.2]

/-! ### Refreshing Binders to Re-establish `BVC` -/

/-- `vcRefresh t xs` is $\alpha$-equivalent to `t` in empty contexts. -/
theorem alphaVcRefresh {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (xs : List V) : Alpha [] [] t (vcRefresh t xs) := by
  suffices ∀ n (t : Lam V), height t = n → Alpha [] [] t (vcRefresh t xs) from
    this (height t) t rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn
    cases t with
    | var x =>
      simp only [vcRefresh_var]
      exact alphaRefl (.var x) []
    | app f u =>
      simp only [height_app] at hn
      simp only [vcRefresh_app]
      have hf : height f < n := by omega
      have hu : height u < n := by omega
      exact .app [] [] f _ u _ (ih (height f) hf f rfl) (ih (height u) hu u rfl)
    | abs y u =>
      simp only [height_abs] at hn
      simp only [vcRefresh_abs]
      split_ifs with hyxs
      · have hfresh := FreshSupply.fresh_not_mem ((vars u ++ xs) ++ [y])
        simp only [List.mem_append, List.mem_singleton, not_or] at hfresh
        set y' := FreshSupply.fresh ((vars u ++ xs) ++ [y])
        have hy'u : y' ∉ vars u := hfresh.1.1
        have h1 : Alpha [y] [y'] u (ssubst u y (.var y')) := alphaSubstFresh u y y' hy'u
        have hu' : height (ssubst u y (.var y')) < n := by
          rw [ssubst_height]
          omega
        have h2 : Alpha [] [] (ssubst u y (.var y')) (vcRefresh (ssubst u y (.var y')) xs) :=
          ih (height (ssubst u y (.var y'))) hu' (ssubst u y (.var y')) rfl
        have h2' : Alpha [y'] [y'] (ssubst u y (.var y'))
            (vcRefresh (ssubst u y (.var y')) xs) :=
          (alphaCtxImplGlobs _ _ [] [] [y'] rfl).mp h2
        exact .abs [] [] y y' _ _ (alphaTrans h1 h2')
      · have hu : height u < n := by omega
        exact alphaConvAbs y (ih (height u) hu u rfl)

/-- `vcRefresh t xs` satisfies Barendregt's Variable Convention `BVC xs`. -/
theorem vcRefreshProp {V : Type*} [DecidableEq V] [FreshSupply V]
    (t : Lam V) (xs : List V) : BVC xs (vcRefresh t xs) := by
  suffices ∀ n (t : Lam V), height t = n → BVC xs (vcRefresh t xs) from
    this (height t) t rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn
    cases t with
    | var x =>
      simp only [vcRefresh_var]
      exact .var x
    | app f u =>
      simp only [height_app] at hn
      simp only [vcRefresh_app]
      have hf : height f < n := by omega
      have hu : height u < n := by omega
      exact .app _ _ (ih (height f) hf f rfl) (ih (height u) hu u rfl)
    | abs y u =>
      simp only [height_abs] at hn
      simp only [vcRefresh_abs]
      split_ifs with hyxs
      · have hfresh := FreshSupply.fresh_not_mem ((vars u ++ xs) ++ [y])
        simp only [List.mem_append, List.mem_singleton, not_or] at hfresh
        set y' := FreshSupply.fresh ((vars u ++ xs) ++ [y])
        have hy'xs : y' ∉ xs := hfresh.1.2
        have hu' : height (ssubst u y (.var y')) < n := by
          rw [ssubst_height]
          omega
        exact .abs y' _ hy'xs (ih (height (ssubst u y (.var y'))) hu' (ssubst u y (.var y')) rfl)
      · have hu : height u < n := by omega
        exact .abs y _ hyxs (ih (height u) hu u rfl)

/-! ### Barendregt's Substitution Lemma -/

/-- Computational Substitution Lemma: if `x ≠ y` and `x ∉ fv u2`, then
`subst (subst t1 x u1) y u2` is $\alpha$-equivalent to
`subst (subst t1 y u2) x (subst u1 y u2)`. -/
theorem substComm {V : Type*} [DecidableEq V] [FreshSupply V]
    (t1 u1 u2 : Lam V) (x y : V) :
    x ≠ y → x ∉ fv u2 →
    Alpha [] [] (subst (subst t1 x u1) y u2) (subst (subst t1 y u2) x (subst u1 y u2)) := by
  intro hxy hxu2
  set xs : List V := fv u2 ++ fv u1 ++ [y, x]
  set t1' : Lam V := vcRefresh t1 xs
  set u1' : Lam V := vcRefresh u1 xs
  set u2' : Lam V := vcRefresh u2 xs
  have ht1α : Alpha [] [] t1 t1' := alphaVcRefresh t1 xs
  have hu1α : Alpha [] [] u1 u1' := alphaVcRefresh u1 xs
  have hu2α : Alpha [] [] u2 u2' := alphaVcRefresh u2 xs
  have hbvct1' : BVC xs t1' := vcRefreshProp t1 xs
  have hbvcu1' : BVC xs u1' := vcRefreshProp u1 xs
  have hbvcu2' : BVC xs u2' := vcRefreshProp u2 xs
  have hy_xs : y ∈ xs := by simp [xs]
  have hsub_u1' : fv u1' ⊆ xs := by
    intro w hw
    rw [← alphaFV' hu1α] at hw
    simp [xs, hw]
  have hsub_u2' : fv u2' ⊆ xs := by
    intro w hw
    rw [← alphaFV' hu2α] at hw
    simp [xs, hw]
  have hxu2' : x ∉ fv u2' := by
    rw [← alphaFV' hu2α]
    exact hxu2
  have h1 : Alpha [] [] (subst t1' x u1') (ssubst t1' x u1') :=
    vcEq t1' x xs u1' hsub_u1' hbvct1'
  have h2 : Alpha [] [] (subst t1' y u2') (ssubst t1' y u2') :=
    vcEq t1' y xs u2' hsub_u2' hbvct1'
  have h3 : Alpha [] [] (subst u1' y u2') (ssubst u1' y u2') :=
    vcEq u1' y xs u2' hsub_u2' hbvcu1'
  have hbvc_s1 : BVC xs (ssubst t1' x u1') := bvcSsubst t1' x xs u1' hbvcu1' hbvct1'
  have hbvc_s2 : BVC xs (ssubst t1' y u2') := bvcSsubst t1' y xs u2' hbvcu2' hbvct1'
  have hsub_s3 : fv (ssubst u1' y u2') ⊆ xs := by
    intro w hw
    rcases fv_ssubst_subset u1' y u2' w hw with ⟨hw1, _⟩ | hw2
    · exact hsub_u1' hw1
    · exact hsub_u2' hw2
  have h_lhs1 : Alpha [] [] (subst (subst t1 x u1) y u2) (subst (subst t1' x u1') y u2') :=
    alphaSubstFun _ _ y _ _ hu2α (alphaSubstFun _ _ x _ _ hu1α ht1α)
  have h_lhs2 : Alpha [] [] (subst (subst t1' x u1') y u2')
      (subst (ssubst t1' x u1') y u2') :=
    alphaSubstFun _ _ y _ _ (alphaRefl u2' []) h1
  have h_lhs3 : Alpha [] [] (subst (ssubst t1' x u1') y u2')
      (ssubst (ssubst t1' x u1') y u2') :=
    vcEq (ssubst t1' x u1') y xs u2' hsub_u2' hbvc_s1
  have h_swap : ssubst (ssubst t1' x u1') y u2' =
      ssubst (ssubst t1' y u2') x (ssubst u1' y u2') :=
    ssubstSwap t1' x y u1' u2' hxy
      (bvc_mono (fun _ hw => by simp only [List.mem_singleton] at hw; subst hw; exact hy_xs)
        hbvct1')
      hxu2'
  have h_rhs1 : Alpha [] [] (subst (subst t1 y u2) x (subst u1 y u2))
      (subst (subst t1' y u2') x (subst u1' y u2')) :=
    alphaSubstFun _ _ x _ _ (alphaSubstFun _ _ y _ _ hu2α hu1α)
      (alphaSubstFun _ _ y _ _ hu2α ht1α)
  have h_rhs2 : Alpha [] [] (subst (subst t1' y u2') x (subst u1' y u2'))
      (subst (ssubst t1' y u2') x (ssubst u1' y u2')) :=
    alphaSubstFun _ _ x _ _ h3 h2
  have h_rhs3 : Alpha [] [] (subst (ssubst t1' y u2') x (ssubst u1' y u2'))
      (ssubst (ssubst t1' y u2') x (ssubst u1' y u2')) :=
    vcEq (ssubst t1' y u2') x xs (ssubst u1' y u2') hsub_s3 hbvc_s2
  have h_lhs : Alpha [] [] (subst (subst t1 x u1) y u2)
      (ssubst (ssubst t1' x u1') y u2') :=
    alphaTrans h_lhs1 (alphaTrans h_lhs2 h_lhs3)
  have h_rhs : Alpha [] [] (subst (subst t1 y u2) x (subst u1 y u2))
      (ssubst (ssubst t1' y u2') x (ssubst u1' y u2')) :=
    alphaTrans h_rhs1 (alphaTrans h_rhs2 h_rhs3)
  rw [← h_swap] at h_rhs
  exact alphaTrans h_lhs (alphaSym h_rhs)

/-- Relational Substitution Lemma: for any type `V` with decidable equality, if `x ≠ y` and
`x ∉ fv u2`, then any two derivations of `t1[x → u1][y → u2]` and
`t1[y → u2][x → u1[y → u2]]` under `Subst` yield $\alpha$-equivalent results. -/
theorem substSwap {V : Type*} [DecidableEq V]
    (t1 t2 t3 u1 u2 : Lam V) (x y : V) (u1' t2' t3' : Lam V) :
    x ≠ y → x ∉ fv u2 →
    Subst x u1 t1 t2 → Subst y u2 t2 t3 →
    Subst y u2 u1 u1' →
    Subst y u2 t1 t2' → Subst x u1' t2' t3' →
    Alpha [] [] t3 t3' := by
  intro hxy hxu2 ht12 ht23 hu1' ht12' ht2'3'
  induction t1 generalizing t2 t3 t2' t3' with
  | var w =>
    cases ht12 with
    | varEq =>
      cases ht12' with
      | varEq => exact absurd rfl hxy
      | varNeq =>
        cases ht2'3' with
        | varEq => exact substFunctional u1 y u2 t3 u1' ht23 hu1'
        | varNeq _ hxx => exact absurd rfl hxx
    | varNeq _ hwx =>
      cases ht12' with
      | varEq =>
        cases ht23 with
        | varEq =>
          have hu2_eq : u2 = t3' := alphaSubstUnusedVar u2 x u1' t3' hxu2 ht2'3'
          rw [← hu2_eq]
          exact alphaRefl u2 []
        | varNeq _ hyy => exact absurd rfl hyy
      | varNeq _ hwy =>
        cases ht23 with
        | varEq => exact absurd rfl hwy
        | varNeq =>
          cases ht2'3' with
          | varEq => exact absurd rfl hwx
          | varNeq => exact alphaRefl (.var w) []
  | app f a ihf iha =>
    cases ht12 with
    | app _ f2 _ a2 hf12 ha12 =>
      cases ht12' with
      | app _ f2' _ a2' hf12' ha12' =>
        cases ht23 with
        | app _ f3 _ a3 hf23 ha23 =>
          cases ht2'3' with
          | app _ f3' _ a3' hf2'3' ha2'3' =>
            exact .app [] [] f3 f3' a3 a3'
              (ihf f2 f3 f2' f3' hf12 hf23 hf12' hf2'3')
              (iha a2 a3 a2' a3' ha12 ha23 ha12' ha2'3')
  | abs v body ih =>
    cases ht12 with
    | absEq =>
      cases ht12' with
      | absEq => exact absurd rfl hxy
      | absNF _ _ b2' _ _ hb12' =>
        cases ht23 with
        | absEq => exact absurd rfl hxy
        | absNF _ _ b3 _ _ hb23 =>
          cases ht2'3' with
          | absEq => exact alphaConvAbs _ (substFunctional body y u2 b3 b2' hb23 hb12')
          | absNF _ _ _ hxx _ _ => exact absurd rfl hxx
    | absNF _ _ b2 hvx hvfu1 hb12 =>
      cases ht12' with
      | absEq =>
        cases ht23 with
        | absEq =>
          cases ht2'3' with
          | absEq => exact absurd rfl hvx
          | absNF _ _ b3' _ _ hb2'3' =>
            have hu1_eq : u1 = u1' := alphaSubstUnusedVar u1 _ u2 u1' hvfu1 hu1'
            rw [← hu1_eq] at hb2'3'
            exact alphaConvAbs _ (substFunctional body _ u1 b2 b3' hb12 hb2'3')
        | absNF _ _ _ hyy _ _ => exact absurd rfl hyy
      | absNF _ _ b2' hvy _ hb12' =>
        cases ht23 with
        | absEq => exact absurd rfl hvy
        | absNF _ _ b3 _ _ hb23 =>
          cases ht2'3' with
          | absEq => exact absurd rfl hvx
          | absNF _ _ b3' _ _ hb2'3' =>
            exact alphaConvAbs v (ih b2 b3 b2' b3' hb12 hb23 hb12' hb2'3')

/-! ### Concrete Intended-Domain Witness -/

/-- Concrete non-degenerate intended-domain witness on `Lam String` verifying joint
satisfiability of 5-constructor `Subst`, `vcRefresh`, `alphaVcRefresh`, `vcRefreshProp`, `vcEq`,
`substExists`, `substComm`, and `substSwap` on terms with capture and nested shadowing. -/
theorem intendedDomainWitness :
    let t1 : Lam String := .abs "z" (.app (.var "x") (.var "z"))
    let u1 : Lam String := .abs "w" (.app (.var "y") (.var "w"))
    let u2 : Lam String := .var "z"
    let x : String := "x"
    let y : String := "y"
    let vs : List String := fv u2 ++ fv u1 ++ [y, x]
    let r1 : Lam String := .abs "q" (.app (.var "x") (.abs "x" (.app (.var "x") (.var "y"))))
    let r2 : Lam String := .abs "q" (.app u1 (.abs "x" (.app (.var "x") (.var "y"))))
    let u1' : Lam String := .abs "w" (.app (.var "z") (.var "w"))
    let r3 : Lam String := .abs "q" (.app u1' (.abs "x" (.app (.var "x") u2)))
    let r2' : Lam String := .abs "q" (.app (.var "x") (.abs "x" (.app (.var "x") u2)))
    let tShadow : Lam String := .abs "z" (.app (.var "x") (.abs "z" (.var "z")))
    (x ≠ y ∧ x ∉ fv u2 ∧
      Subst x u1 r1 r2 ∧ Subst y u2 r2 r3 ∧
      Subst y u2 u1 u1' ∧ Subst y u2 r1 r2' ∧ Subst x u1' r2' r3 ∧
      Alpha [] [] r3 r3) ∧
    (Alpha [] [] t1 (vcRefresh t1 vs) ∧ BVC vs (vcRefresh t1 vs) ∧
      Alpha [] [] (subst (vcRefresh t1 vs) y u2) (ssubst (vcRefresh t1 vs) y u2) ∧
      Alpha [] [] (subst (vcRefresh t1 vs) "k" u2) (ssubst (vcRefresh t1 vs) "k" u2)) ∧
    (∃ t1Rep : Lam String, Alpha [] [] t1Rep t1 ∧ Subst y u2 t1Rep (subst t1 y u2)) ∧
    Alpha [] [] (subst (subst t1 x u1) y u2) (subst (subst t1 y u2) x (subst u1 y u2)) ∧
    (Alpha [] [] tShadow (vcRefresh tShadow vs) ∧ BVC vs (vcRefresh tShadow vs) ∧
      Alpha [] [] (subst (vcRefresh tShadow vs) y u2) (ssubst (vcRefresh tShadow vs) y u2) ∧
      Alpha [] [] (subst (subst tShadow x u1) y u2)
        (subst (subst tShadow y u2) x (subst u1 y u2))) := by
  intro t1 u1 u2 x y vs r1 r2 u1' r3 r2' tShadow
  have hxy : x ≠ y := by decide
  have hxu2 : x ∉ fv u2 := by simp [x, u2]
  have hu1' : Subst y u2 u1 u1' :=
    .absNF "w" _ _ (by decide) (by simp [u2]) (.app _ _ _ _ .varEq (.varNeq "w" (by decide)))
  have hr12 : Subst x u1 r1 r2 :=
    .absNF "q" _ _ (by decide) (by simp [u1])
      (.app _ _ _ _ .varEq (.absEq (.app (.var "x") (.var "y"))))
  have hr23 : Subst y u2 r2 r3 :=
    .absNF "q" _ _ (by decide) (by simp [u2])
      (.app _ _ _ _ hu1'
        (.absNF "x" _ _ (by decide) (by simp [u2])
          (.app _ _ _ _ (.varNeq "x" (by decide)) .varEq)))
  have hr12' : Subst y u2 r1 r2' :=
    .absNF "q" _ _ (by decide) (by simp [u2])
      (.app _ _ _ _ (.varNeq "x" (by decide))
        (.absNF "x" _ _ (by decide) (by simp [u2])
          (.app _ _ _ _ (.varNeq "x" (by decide)) .varEq)))
  have hr2'3 : Subst x u1' r2' r3 :=
    .absNF "q" _ _ (by decide) (by simp [u1'])
      (.app _ _ _ _ .varEq (.absEq (.app (.var "x") u2)))
  have hα : Alpha [] [] r3 r3 :=
    substSwap r1 r2 r3 u1 u2 x y u1' r2' r3 hxy hxu2 hr12 hr23 hu1' hr12' hr2'3
  have hfv_u2 : fv u2 ⊆ vs := fun w hw => by simp [vs, hw]
  have h_ex := substExists t1 u2 y
  refine ⟨⟨hxy, hxu2, hr12, hr23, hu1', hr12', hr2'3, hα⟩,
    ⟨alphaVcRefresh t1 vs, vcRefreshProp t1 vs,
      vcEq (vcRefresh t1 vs) y vs u2 hfv_u2 (vcRefreshProp t1 vs),
      vcEq (vcRefresh t1 vs) "k" vs u2 hfv_u2 (vcRefreshProp t1 vs)⟩,
    ⟨h_ex.1, h_ex.2⟩,
    substComm t1 u1 u2 x y hxy hxu2,
    ⟨alphaVcRefresh tShadow vs, vcRefreshProp tShadow vs,
      vcEq (vcRefresh tShadow vs) y vs u2 hfv_u2 (vcRefreshProp tShadow vs),
      substComm tShadow u1 u2 x y hxy hxu2⟩⟩

end Papers.arxiv_2507_10181
