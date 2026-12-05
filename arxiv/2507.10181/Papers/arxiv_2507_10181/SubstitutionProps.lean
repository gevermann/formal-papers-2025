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

/-!
# Properties of Simple and Capture-Avoiding Substitution

This module establishes the free-variable, structural, $\alpha$-equivalence, contraction, and
substitutivity properties of simple (`ssubst`) and relational capture-avoiding (`Subst`)
substitution under standard Lean axioms, following Sections 5 and 6 of Apinis and Ahman (*A simple
formalization of alpha-equivalence*, `arXiv:2507.10181v7`, LMCS 22(4:15), 2026).

## Main declarations

- `ssubst_unused`, `fv_ssubst_subset`: free-variable invariants of non-capture-avoiding
  substitution `ssubst`.
- `subst_var_iff`, `subst_app_iff`, `subst_abs_iff`, `fv_subst_subset`, `subst_height_var`,
  `subst_map_of_injective`: inversion lemmas, free-variable inclusion, height preservation under
  variable renaming, and equivariance under injective variable maps for `Subst`.
- `example_subst_capture`, `example_subst_capture_not_direct`: worked capture-avoiding
  substitution example for $(\lambda z.\ x)\ y[x \to z]$ via $\alpha$-equivalent renaming to
  fresh binders `"q"` and `"w"`, together with direct non-derivability before renaming.
- `substFreshVarAlpha`, `alphaSubstUnusedVar`, `substAlphaMain`, `substAlpha`,
  `substAlphaSimple`, `substFunctional`, `contraction`, `substitutivity`, `congruence`:
  Barendregt–Barendsen freshness rule, unused-variable identity, context-indexed congruence under
  $\alpha$-equivalence, functionality, contraction, and substitutivity.

## Source correspondence

- Section `\ref{s:ssubst}` and Example `\ref{e:subst}`: `Subst` inversion/structural lemmas
  (`subst_var_iff`, `subst_app_iff`, `subst_abs_iff`, `fv_subst_subset`, `subst_height_var`,
  `subst_map_of_injective`) and capture-avoidance examples `example_subst_capture`,
  `example_subst_capture_not_direct`.
- Section `\ref{s:sprop}` and `LamDirect.v`: `substFreshVarAlpha` (`SubstFreshVarAlpha`),
  `alphaSubstUnusedVar` (`AlphaSubstUnusedVar`), `substAlphaMain` (`SubstAlphaMain`),
  `substAlpha` (`SubstAlpha`), `substAlphaSimple` (`SubstAlpha_Simple`), `contraction`
  (`Contraction`), `substitutivity` (`Substitutivity`), `congruence` (`Congruence`), plus
  `ssubst_unused` (`SSubstIdUnusedVar`) and `fv_ssubst_subset` (cf. `FVssubst`).
- `LamDBdetour.v:960`: `substFunctional` (direct analogue of `SubstFunctional`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_10181

open scoped Papers.arxiv_2507_10181

/-! ### Simple Substitution Properties -/

/-- Simple substitution for a variable not free in `t` leaves `t` unchanged. -/
theorem ssubst_unused {V : Type*} [DecidableEq V] (t : Lam V) (x : V) (u : Lam V)
    (hx : x ∉ fv t) : ssubst t x u = t := by
  induction t with
  | var v =>
    simp only [fv_var, List.mem_singleton] at hx
    simp [Ne.symm hx]
  | app f v ihf ihv =>
    simp only [fv_app, List.mem_append, not_or] at hx
    simp [ihf hx.1, ihv hx.2]
  | abs y v ih =>
    simp only [fv_abs, List.mem_filter, decide_eq_true_eq, not_and, not_not] at hx
    by_cases hyx : y = x
    · simp [hyx]
    · simp [hyx, ih (fun h => hyx (hx h))]

/-- Every free variable of `ssubst t x u` either is a free variable of `t` distinct from `x` or
is a free variable of `u`. -/
theorem fv_ssubst_subset {V : Type*} [DecidableEq V] (t : Lam V) (x : V) (u : Lam V) :
    ∀ w ∈ fv (ssubst t x u), (w ∈ fv t ∧ w ≠ x) ∨ w ∈ fv u := by
  intro w hw
  induction t with
  | var v =>
    by_cases hvx : v = x
    · subst hvx; simp only [ssubst_var, ite_true] at hw; exact Or.inr hw
    · simp only [ssubst_var, hvx, ite_false, fv_var, List.mem_singleton] at hw
      subst hw; simp [hvx]
  | app f v ihf ihv =>
    simp only [ssubst_app, fv_app, List.mem_append] at hw ⊢
    rcases hw with hw | hw
    · rcases ihf hw with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr h1
    · rcases ihv hw with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr h1
  | abs y v ih =>
    by_cases hyx : y = x
    · subst hyx
      simp only [ssubst_abs, ite_true, fv_abs, List.mem_filter, decide_eq_true_eq] at hw ⊢
      exact Or.inl ⟨hw, hw.2.symm⟩
    · simp only [ssubst_abs, hyx, ite_false, fv_abs, List.mem_filter, decide_eq_true_eq] at hw ⊢
      rcases ih hw.1 with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨⟨h1, hw.2⟩, h2⟩
      · exact Or.inr h1

/-! ### Relational Capture-Avoiding Substitution Properties -/

/-- Inversion of `Subst` on a variable term. -/
theorem subst_var_iff {V : Type*} [DecidableEq V] (y : V) (u : Lam V) (x : V) (v : Lam V) :
    Subst y u (.var x) v ↔ (x = y ∧ v = u) ∨ (x ≠ y ∧ v = .var x) := by
  constructor
  · intro h
    cases h with
    | varEq => exact Or.inl ⟨rfl, rfl⟩
    | varNeq _ hxy => exact Or.inr ⟨hxy, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hxy, rfl⟩)
    · exact .varEq
    · exact .varNeq x hxy

/-- Inversion of `Subst` on an application term. -/
theorem subst_app_iff {V : Type*} [DecidableEq V] (y : V) (u f t v : Lam V) :
    Subst y u (.app f t) v ↔ ∃ f' t', v = .app f' t' ∧ Subst y u f f' ∧ Subst y u t t' := by
  constructor
  · intro h
    cases h with
    | app _ f' _ t' hf ht => exact ⟨f', t', rfl, hf, ht⟩
  · rintro ⟨f', t', rfl, hf, ht⟩
    exact .app f f' t t' hf ht

/-- Inversion of `Subst` on an abstraction term. -/
theorem subst_abs_iff {V : Type*} [DecidableEq V] (y : V) (u : Lam V) (x : V) (t v : Lam V) :
    Subst y u (.abs x t) v ↔
      (x = y ∧ v = .abs y t) ∨
      (x ≠ y ∧ x ∉ fv u ∧ ∃ t', v = .abs x t' ∧ Subst y u t t') := by
  constructor
  · intro h
    cases h with
    | absEq => exact Or.inl ⟨rfl, rfl⟩
    | absNF _ _ t' hxy hxfu h1 => exact Or.inr ⟨hxy, hxfu, t', rfl, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hxy, hxfu, t', rfl, h1⟩)
    · exact .absEq t
    · exact .absNF x t t' hxy hxfu h1

/-- Free-variable inclusion for relational capture-avoiding substitution. -/
theorem fv_subst_subset {V : Type*} [DecidableEq V] {y : V} {u t v : Lam V}
    (h : Subst y u t v) : ∀ w ∈ fv v, (w ∈ fv t ∧ w ≠ y) ∨ w ∈ fv u := by
  induction h with
  | varEq => intro w hw; exact Or.inr hw
  | varNeq x hxy =>
    intro w hw; simp only [fv_var, List.mem_singleton] at hw ⊢; subst hw
    exact Or.inl ⟨rfl, hxy⟩
  | app f f' t t' _ _ ihf iht =>
    intro w hw; simp only [fv_app, List.mem_append] at hw ⊢
    rcases hw with hw | hw
    · rcases ihf w hw with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr h1
    · rcases iht w hw with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr h1
  | absEq t =>
    intro w hw; simp only [fv_abs, List.mem_filter, decide_eq_true_eq] at hw ⊢
    exact Or.inl ⟨hw, hw.2.symm⟩
  | absNF x t t' _ _ _ ih =>
    intro w hw; simp only [fv_abs, List.mem_filter, decide_eq_true_eq] at hw ⊢
    rcases ih w hw.1 with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨⟨h1, hw.2⟩, h2⟩
    · exact Or.inr h1

/-- Substituting a variable for a variable preserves syntactic term height. -/
theorem subst_height_var {V : Type*} [DecidableEq V] {x y : V} {t v : Lam V}
    (h : Subst x (.var y) t v) : height v = height t := by
  suffices ∀ x u t v, Subst x u t v → ∀ y, u = .var y → height v = height t from
    this x (.var y) t v h y rfl
  intro x u t v hu
  induction hu with
  | varEq => rintro y rfl; rfl
  | varNeq _ _ => intro _ _; rfl
  | app _ _ _ _ _ _ ihf iht => rintro y rfl; simp [ihf y rfl, iht y rfl]
  | absEq _ => intro _ _; rfl
  | absNF _ _ _ _ _ _ ih => rintro y rfl; simp [ih y rfl]

/-- Relational capture-avoiding substitution is equivariant under injective variable maps. -/
theorem subst_map_of_injective {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) {y : V} {u t v : Lam V}
    (h : Subst y u t v) : Subst (f y) (u.map f) (t.map f) (v.map f) := by
  induction h with
  | varEq => exact Subst.varEq
  | varNeq x hxy => exact Subst.varNeq (f x) (hf.ne hxy)
  | app _ _ _ _ _ _ ih1 ih2 => exact Subst.app _ _ _ _ ih1 ih2
  | absEq t₁ => simpa using Subst.absEq (t₁.map f)
  | absNF x t₁ t' hxy hxfu _ ih =>
    refine Subst.absNF (f x) (t₁.map f) (t'.map f) (hf.ne hxy) ?_ ih
    rw [fv_map_of_injective hf, List.mem_map]
    rintro ⟨w, hw, hfw⟩; exact hxfu (hf hfw ▸ hw)

/-- Worked capture-avoiding substitution example on `Lam String`: renaming the bound variable
`"z"` in $(\lambda \text{"z"}.\ \text{"x"})\ \text{"y"}$ to either `"q"` or `"w"` avoids capture
when substituting `.var "z"` for `"x"`, yielding $\alpha$-equivalent results. -/
theorem example_subst_capture :
    Alpha [] [] (.app (.abs "z" (.var "x")) (.var "y"))
      (.app (.abs "q" (.var "x")) (.var "y")) ∧
    Alpha [] [] (.app (.abs "q" (.var "x")) (.var "y"))
      (.app (.abs "w" (.var "x")) (.var "y")) ∧
    Subst "x" (.var "z") (.app (.abs "q" (.var "x")) (.var "y"))
      (.app (.abs "q" (.var "z")) (.var "y")) ∧
    Subst "x" (.var "z") (.app (.abs "w" (.var "x")) (.var "y"))
      (.app (.abs "w" (.var "z")) (.var "y")) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .app [] [] _ _ _ _
      (.abs [] [] "z" "q" (.var "x") (.var "x")
        (.var ["z"] ["q"] "x" "x"
          (.there [] [] "x" "x" "z" "q" (by decide) (by decide) (.global "x"))))
      (.var [] [] "y" "y" (.global "y"))
  · exact .app [] [] _ _ _ _
      (.abs [] [] "q" "w" (.var "x") (.var "x")
        (.var ["q"] ["w"] "x" "x"
          (.there [] [] "x" "x" "q" "w" (by decide) (by decide) (.global "x"))))
      (.var [] [] "y" "y" (.global "y"))
  · exact Subst.app _ _ _ _
      (Subst.absNF "q" (.var "x") (.var "z") (by decide) (by simp) Subst.varEq)
      (Subst.varNeq "y" (by decide))
  · exact Subst.app _ _ _ _
      (Subst.absNF "w" (.var "x") (.var "z") (by decide) (by simp) Subst.varEq)
      (Subst.varNeq "y" (by decide))

/-- Direct relational substitution of `.var "z"` for `"x"` in
$(\lambda \text{"z"}.\ \text{"x"})\ \text{"y"}$ has no derivation because `"z"` occurs free in
`.var "z"`. -/
theorem example_subst_capture_not_direct :
    ¬ ∃ v : Lam String,
      Subst "x" (.var "z") (.app (.abs "z" (.var "x")) (.var "y")) v := by
  rintro ⟨v, hv⟩
  rw [subst_app_iff] at hv
  rcases hv with ⟨f', _, _, hf, _⟩
  rw [subst_abs_iff] at hf
  rcases hf with ⟨h, _⟩ | ⟨_, hnz, _⟩
  · exact absurd h (by decide)
  · exact hnz (by simp)

/-! ### Properties of Capture-Avoiding Substitution -/

private lemma varAlpha_fresh_var {V : Type*} (xs ys : List V) (x y : V)
    (hx : x ∉ ys) (hy : y ∉ ys) :
    VarAlpha (xs ++ [x] ++ ys) (xs ++ [y] ++ ys) x y := by
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys' a ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at hx hy
    simp only [← List.append_assoc]
    exact .there _ _ x y a a hx.2 hy.2 (ih hx.1 hy.1)

private lemma subst_fresh_var_alpha_aux {V : Type*} [DecidableEq V]
    {x : V} {w u v : Lam V} (h : Subst x w u v) :
    ∀ {y : V} (xs ys : List V),
      w = .var y → x ∉ ys → y ∉ ys → y ∉ fv u →
      Alpha (xs ++ [x] ++ ys) (xs ++ [y] ++ ys) u v := by
  induction h with
  | varEq =>
    intro y xs ys hw hx hy _
    cases hw
    exact .var _ _ x y (varAlpha_fresh_var xs ys x y hx hy)
  | varNeq z hzx =>
    intro y xs ys hw _ _ hyu
    subst hw
    have hα := alphaCtxWeaken (.var z) (.var z) ys xs ys xs x y rfl
      (alphaRefl (.var z) (xs ++ ys))
      ⟨Or.inl (by simp [hzx.symm]), Or.inl hyu⟩
    simpa [List.append_assoc] using hα
  | app f f' t t' _ _ ihf iht =>
    intro y xs ys hw hx hy hyu
    simp only [fv_app, List.mem_append, not_or] at hyu
    exact .app _ _ f f' t t' (ihf xs ys hw hx hy hyu.1) (iht xs ys hw hx hy hyu.2)
  | absEq t =>
    intro y xs ys hw _ _ hyu
    subst hw
    by_cases hxy : x = y
    · subst hxy; exact alphaRefl (.abs x t) (xs ++ [x] ++ ys)
    · have hyt : y ∉ fv t := fun hmem => hyu (by simp [fv_abs, hmem, hxy])
      rw [alpha_abs_iff]
      have hα := alphaCtxWeaken t t (ys ++ [x]) xs (ys ++ [x]) xs x y rfl
        (alphaRefl t (xs ++ (ys ++ [x])))
        ⟨Or.inr (by simp), Or.inl hyt⟩
      simpa [List.append_assoc] using hα
  | absNF a t t' hax haw _ ih =>
    intro y xs ys hw hx hy hyu
    subst hw
    simp only [fv_var, List.mem_singleton] at haw
    have hyt : y ∉ fv t := fun hmem => hyu (by simp [fv_abs, hmem, haw])
    rw [alpha_abs_iff]
    have ih' := ih xs (ys ++ [a]) rfl (by simp [hx, hax.symm]) (by simp [hy, Ne.symm haw]) hyt
    simpa [List.append_assoc] using ih'

/-- Barendregt–Barendsen freshness rule: if `y ∉ fv u` and `Subst x (.var y) u v`, then
`λx. u` and `λy. v` are $\alpha$-equivalent in empty contexts. -/
theorem substFreshVarAlpha {V : Type*} [DecidableEq V] (u v : Lam V) (x y : V)
    (hy : y ∉ fv u) (h : Subst x (.var y) u v) : Alpha [] [] (.abs x u) (.abs y v) :=
  .abs [] [] x y u v (subst_fresh_var_alpha_aux h [] [] rfl (by simp) (by simp) hy)

/-- Substituting for a variable not free in `t` leaves `t` unchanged. -/
theorem alphaSubstUnusedVar {V : Type*} [DecidableEq V] (t : Lam V) (x : V) (u v : Lam V)
    (hx : x ∉ fv t) (h : Subst x u t v) : t = v := by
  induction h with
  | varEq => exact absurd (by simp) hx
  | varNeq _ _ => rfl
  | app _ _ _ _ _ _ ihf iht =>
    simp only [fv_app, List.mem_append, not_or] at hx
    rw [ihf hx.1, iht hx.2]
  | absEq _ => rfl
  | absNF a t₁ _ hax _ _ ih =>
    have hxt₁ : x ∉ fv t₁ := fun hf => hx (by simp [fv_abs, hf, hax])
    rw [ih hxt₁]

private lemma varAlpha_subst_cases {V : Type*} (xs ys xs' ys' : List V) (x y a b : V)
    (hlen : xs'.length = ys'.length) (hx : x ∉ xs') (hy : y ∉ ys')
    (h : VarAlpha (xs ++ [x] ++ xs') (ys ++ [y] ++ ys') a b) :
    (a = x ∧ b = y) ∨ (a ≠ x ∧ b ≠ y ∧ VarAlpha (xs ++ xs') (ys ++ ys') a b) := by
  induction xs' using List.reverseRecOn generalizing ys' with
  | nil =>
    cases ys' with
    | nil =>
      simp only [List.append_nil] at h ⊢
      exact (varAlpha_snoc_iff xs ys a b x y).mp h
    | cons => simp at hlen
  | append_singleton xs₁ c ih =>
    rcases List.eq_nil_or_concat ys' with rfl | ⟨ys₁, d, rfl⟩
    · simp at hlen
    · rw [List.concat_eq_append] at hlen hy h ⊢
      have hlen₁ : xs₁.length = ys₁.length := by simpa using hlen
      simp only [List.mem_append, List.mem_singleton, not_or] at hx hy
      simp only [← List.append_assoc] at h ⊢
      rw [varAlpha_snoc_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨hac, hbd, h'⟩
      · exact Or.inr ⟨Ne.symm hx.2, Ne.symm hy.2, .here (xs ++ xs₁) (ys ++ ys₁) a b⟩
      · rcases ih ys₁ hlen₁ hx.1 hy.1 h' with ⟨rfl, rfl⟩ | ⟨hax, hby, h''⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hax, hby, .there (xs ++ xs₁) (ys ++ ys₁) a b c d hac hbd h''⟩

private lemma varAlpha_eq_right_imp {V : Type*} (xs ys xs' ys' : List V) (x y w : V)
    (hlen : xs'.length = ys'.length) (hy : y ∉ ys')
    (h : VarAlpha (xs ++ [x] ++ xs') (ys ++ [y] ++ ys') w y) : w = x := by
  induction xs' using List.reverseRecOn generalizing ys' with
  | nil =>
    cases ys' with
    | nil =>
      simp only [List.append_nil, varAlpha_snoc_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨_, hyy, _⟩
      · rfl
      · exact absurd rfl hyy
    | cons => simp at hlen
  | append_singleton xs₁ a ih =>
    rcases List.eq_nil_or_concat ys' with rfl | ⟨ys₁, b, rfl⟩
    · simp at hlen
    · rw [List.concat_eq_append] at hlen hy h
      have hlen₁ : xs₁.length = ys₁.length := by simpa using hlen
      simp only [List.mem_append, List.mem_singleton, not_or] at hy
      simp only [← List.append_assoc, varAlpha_snoc_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨_, _, h'⟩
      · exact absurd rfl hy.2
      · exact ih ys₁ hlen₁ hy.1 h'

private lemma varAlpha_shadowed_contra {V : Type*} (xs ys xs₁ ys₁ xs₂ ys₂ : List V)
    (x y d w : V) (hlen1 : xs₁.length = ys₁.length) (hlen2 : xs₂.length = ys₂.length)
    (hy1 : y ∉ ys₁) (hy2 : y ∉ ys₂) (hyd : y ≠ d)
    (h : VarAlpha (xs ++ [x] ++ xs₁ ++ [x] ++ xs₂) (ys ++ [y] ++ ys₁ ++ [d] ++ ys₂) w y) :
    False := by
  induction xs₂ using List.reverseRecOn generalizing ys₂ with
  | nil =>
    cases ys₂ with
    | nil =>
      simp only [List.append_nil, varAlpha_snoc_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨hwx, _, h'⟩
      · exact hyd rfl
      · exact hwx (varAlpha_eq_right_imp xs ys xs₁ ys₁ x y w hlen1 hy1 h')
    | cons => simp at hlen2
  | append_singleton xs₃ a ih =>
    rcases List.eq_nil_or_concat ys₂ with rfl | ⟨ys₃, b, rfl⟩
    · simp at hlen2
    · rw [List.concat_eq_append] at hlen2 hy2 h
      have hlen₃ : xs₃.length = ys₃.length := by simpa using hlen2
      simp only [List.mem_append, List.mem_singleton, not_or] at hy2
      simp only [← List.append_assoc, varAlpha_snoc_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨_, _, h'⟩
      · exact hy2.2 rfl
      · exact ih ys₃ hlen₃ hy2.1 h'

private lemma not_mem_fv_of_alpha_shadowed {V : Type*} [DecidableEq V]
    (t₁ t₂ : Lam V) (xs ys xs₁ ys₁ xs₂ ys₂ : List V) (x y d : V)
    (hlen1 : xs₁.length = ys₁.length) (hlen2 : xs₂.length = ys₂.length)
    (hy1 : y ∉ ys₁) (hy2 : y ∉ ys₂) (hyd : y ≠ d)
    (h : Alpha (xs ++ [x] ++ xs₁ ++ [x] ++ xs₂) (ys ++ [y] ++ ys₁ ++ [d] ++ ys₂) t₁ t₂) :
    y ∉ fv t₂ := by
  induction t₁ generalizing t₂ xs₂ ys₂ with
  | var w =>
    cases t₂ with
    | var z =>
      rw [alpha_var_iff] at h
      simp only [fv_var, List.mem_singleton]
      rintro rfl
      exact varAlpha_shadowed_contra xs ys xs₁ ys₁ xs₂ ys₂ x y d w hlen1 hlen2 hy1 hy2 hyd h
    | app => simp at h
    | abs => simp at h
  | app f₁ u₁ ihf ihu =>
    cases t₂ with
    | var => simp at h
    | app f₂ u₂ =>
      rw [alpha_app_iff] at h
      simp only [fv_app, List.mem_append, not_or]
      exact ⟨ihf f₂ xs₂ ys₂ hlen2 hy2 h.1, ihu u₂ xs₂ ys₂ hlen2 hy2 h.2⟩
    | abs => simp at h
  | abs a u₁ ih =>
    cases t₂ with
    | var => simp at h
    | app => simp at h
    | abs b u₂ =>
      rw [alpha_abs_iff] at h
      simp only [fv_abs, List.mem_filter, decide_eq_true_eq, not_and]
      intro hyu₂ hby
      have hy2' : y ∉ ys₂ ++ [b] := by simp [hy2, Ne.symm hby]
      rw [List.append_assoc (xs ++ [x] ++ xs₁ ++ [x]) xs₂ [a],
        List.append_assoc (ys ++ [y] ++ ys₁ ++ [d]) ys₂ [b]] at h
      exact ih u₂ (xs₂ ++ [a]) (ys₂ ++ [b]) (by simp [hlen2]) hy2' h hyu₂

private lemma alpha_mem_fv_iff {V : Type*} [DecidableEq V]
    (t t' : Lam V) (xs ys xs' ys' : List V) (x y : V)
    (hlen : xs'.length = ys'.length) (hx : x ∉ xs') (hy : y ∉ ys')
    (h : Alpha (xs ++ [x] ++ xs') (ys ++ [y] ++ ys') t t') :
    x ∈ fv t ↔ y ∈ fv t' := by
  induction t generalizing t' xs' ys' with
  | var a =>
    cases t' with
    | var b =>
      rw [alpha_var_iff] at h
      simp only [fv_var, List.mem_singleton]
      rcases varAlpha_subst_cases xs ys xs' ys' x y a b hlen hx hy h with
        ⟨rfl, rfl⟩ | ⟨hax, hby, _⟩
      · simp
      · simp [Ne.symm hax, Ne.symm hby]
    | app | abs => simp at h
  | app f₁ t₁ ihf iht =>
    cases t' with
    | var | abs => simp at h
    | app f₂ t₂ =>
      rw [alpha_app_iff] at h
      simp only [fv_app, List.mem_append, ihf f₂ xs' ys' hlen hx hy h.1,
        iht t₂ xs' ys' hlen hx hy h.2]
  | abs c t₁ ih =>
    cases t' with
    | var | app => simp at h
    | abs d t₂ =>
      rw [alpha_abs_iff] at h
      simp only [fv_abs, List.mem_filter, decide_eq_true_eq]
      by_cases hcx : c = x <;> by_cases hdy : d = y
      · subst hcx hdy; simp
      · subst hcx
        have hy_not_fv : y ∉ fv t₂ := by
          have h' : Alpha (xs ++ [c] ++ xs' ++ [c] ++ []) (ys ++ [y] ++ ys' ++ [d] ++ []) t₁ t₂ :=
            by simpa [List.append_assoc] using h
          exact not_mem_fv_of_alpha_shadowed t₁ t₂ xs ys xs' ys' [] [] c y d
            hlen rfl hy (by simp) (Ne.symm hdy) h'
        simp [hy_not_fv]
      · subst hdy
        have hx_not_fv : x ∉ fv t₁ := by
          have h' : Alpha (ys ++ [d] ++ ys' ++ [d] ++ []) (xs ++ [x] ++ xs' ++ [c] ++ []) t₂ t₁ :=
            by simpa [List.append_assoc] using alphaSym h
          exact not_mem_fv_of_alpha_shadowed t₂ t₁ ys xs ys' xs' [] [] d x c
            hlen.symm rfl hx (by simp) (Ne.symm hcx) h'
        simp [hx_not_fv]
      · have ih' := ih t₂ (xs' ++ [c]) (ys' ++ [d]) (by simp [hlen])
          (by simp [hx, Ne.symm hcx]) (by simp [hy, Ne.symm hdy])
          (by simpa [List.append_assoc] using h)
        simp [hcx, hdy, ih']

private lemma substAlphaMain_abs_eq {V : Type*} [DecidableEq V]
    (a b : V) (t₁ t₂ u u' v v' : Lam V) (xs ys : List V) (x y : V) (xs' ys' : List V)
    (hlen : xs'.length = ys'.length) (hx : x ∉ xs') (hy : y ∉ ys')
    (ht : Alpha (xs ++ [x] ++ xs') (ys ++ [y] ++ ys') (.abs a t₁) (.abs b t₂))
    (hv : Subst x u (.abs a t₁) v) (hv' : Subst y u' (.abs b t₂) v')
    (hab : a = x ∨ b = y) :
    Alpha (xs ++ xs') (ys ++ ys') v v' := by
  have hiff := alpha_mem_fv_iff (.abs a t₁) (.abs b t₂) xs ys xs' ys' x y hlen hx hy ht
  have hx_not : x ∉ fv (.abs a t₁) := by
    rcases hab with rfl | rfl
    · simp [fv_abs]
    · exact fun hmem => (by simp [fv_abs] : b ∉ fv (.abs b t₂)) (hiff.mp hmem)
  have hy_not : y ∉ fv (.abs b t₂) := fun hmem => hx_not (hiff.mpr hmem)
  have hv_eq : Lam.abs a t₁ = v := alphaSubstUnusedVar (.abs a t₁) x u v hx_not hv
  have hv'_eq : Lam.abs b t₂ = v' := alphaSubstUnusedVar (.abs b t₂) y u' v' hy_not hv'
  subst hv_eq hv'_eq
  rw [alpha_abs_iff] at ht ⊢
  simpa [List.append_assoc] using
    alphaRemShadowed t₁ [] [] t₂ a x b y xs' xs ys' ys hab rfl hlen
      (by simpa [List.append_assoc] using ht)

/-- Main context-indexed congruence property for capture-avoiding substitution: substituting
$\alpha$-equivalent terms for aligned binder parameters in $\alpha$-equivalent terms yields
$\alpha$-equivalent results. -/
theorem substAlphaMain {V : Type*} [DecidableEq V]
    (t t' u u' v v' : Lam V) (xs ys : List V) (x y : V) (xs' ys' : List V) :
    xs'.length = ys'.length →
    x ∉ xs' →
    y ∉ ys' →
    Alpha (xs ++ xs') (ys ++ ys') u u' →
    Alpha (xs ++ [x] ++ xs') (ys ++ [y] ++ ys') t t' →
    Subst x u t v →
    Subst y u' t' v' →
    Alpha (xs ++ xs') (ys ++ ys') v v' := by
  induction t generalizing t' u u' v v' xs' ys' with
  | var a =>
    intro hlen hx hy hu ht hv hv'
    cases t' with
    | var b =>
      rw [alpha_var_iff] at ht
      rcases varAlpha_subst_cases xs ys xs' ys' x y a b hlen hx hy ht with
        ⟨rfl, rfl⟩ | ⟨hax, hby, hva⟩
      · rw [subst_var_iff] at hv hv'
        rcases hv with ⟨_, rfl⟩ | ⟨hxx, _⟩
        · rcases hv' with ⟨_, rfl⟩ | ⟨hyy, _⟩
          · exact hu
          · exact absurd rfl hyy
        · exact absurd rfl hxx
      · rw [subst_var_iff] at hv hv'
        rcases hv with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd rfl hax
        · rcases hv' with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd rfl hby
          · exact .var _ _ a b hva
    | app | abs => simp at ht
  | app f₁ t₁ ihf iht =>
    intro hlen hx hy hu ht hv hv'
    cases t' with
    | var | abs => simp at ht
    | app f₂ t₂ =>
      rw [alpha_app_iff] at ht
      rw [subst_app_iff] at hv hv'
      rcases hv with ⟨f₁', t₁', rfl, hf₁, ht₁⟩
      rcases hv' with ⟨f₂', t₂', rfl, hf₂, ht₂⟩
      exact .app _ _ f₁' f₂' t₁' t₂'
        (ihf f₂ u u' f₁' f₂' xs' ys' hlen hx hy hu ht.1 hf₁ hf₂)
        (iht t₂ u u' t₁' t₂' xs' ys' hlen hx hy hu ht.2 ht₁ ht₂)
  | abs a t₁ ih =>
    intro hlen hx hy hu ht hv hv'
    cases t' with
    | var | app => simp at ht
    | abs b t₂ =>
      by_cases hax : a = x
      · exact substAlphaMain_abs_eq a b t₁ t₂ u u' v v' xs ys x y xs' ys'
          hlen hx hy ht hv hv' (Or.inl hax)
      · by_cases hby : b = y
        · exact substAlphaMain_abs_eq a b t₁ t₂ u u' v v' xs ys x y xs' ys'
            hlen hx hy ht hv hv' (Or.inr hby)
        · rw [alpha_abs_iff] at ht
          rcases (subst_abs_iff x u a t₁ v).mp hv with
            ⟨rfl, _⟩ | ⟨_, hafu, v₁, rfl, h1⟩
          · exact absurd rfl hax
          · rcases (subst_abs_iff y u' b t₂ v').mp hv' with
              ⟨rfl, _⟩ | ⟨_, hbfu', v₂, rfl, h2⟩
            · exact absurd rfl hby
            · rw [alpha_abs_iff]
              have hu' : Alpha (xs ++ (xs' ++ [a])) (ys ++ (ys' ++ [b])) u u' := by
                simpa [List.append_assoc] using alphaCtxWeakenLeft hu hafu hbfu'
              simpa [List.append_assoc] using
                ih t₂ u u' v₁ v₂ (xs' ++ [a]) (ys' ++ [b]) (by simp [hlen])
                  (by simp [hx, Ne.symm hax]) (by simp [hy, Ne.symm hby])
                  hu' (by simpa [List.append_assoc] using ht) h1 h2

/-- Context-indexed congruence of capture-avoiding substitution under $\alpha$-equivalence. -/
theorem substAlpha {V : Type*} [DecidableEq V]
    (t t' u u' v v' : Lam V) (xs ys : List V) (x y : V) :
    Alpha xs ys u u' → Alpha xs ys (.abs x t) (.abs y t') →
    Subst x u t v → Subst y u' t' v' → Alpha xs ys v v' := by
  intro hu habs hv hv'
  rw [alpha_abs_iff] at habs
  simpa using substAlphaMain t t' u u' v v' xs ys x y [] [] rfl (by simp) (by simp)
    (by simpa using hu) (by simpa using habs) hv hv'

/-- Context-free specialization of `substAlpha`: substituting the same term `u` for `x` in
closed-context $\alpha$-equivalent terms yields $\alpha$-equivalent results. -/
theorem substAlphaSimple {V : Type*} [DecidableEq V]
    (t t' : Lam V) (x : V) (u v v' : Lam V)
    (ht : Alpha [] [] t t') (hv : Subst x u t v) (hv' : Subst x u t' v') :
    Alpha [] [] v v' :=
  substAlpha t t' u u v v' [] [] x x (alphaRefl u []) (alphaConvAbs x ht) hv hv'

/-- Functionality up to $\alpha$-equivalence: any two derivations of `Subst x u t` yield
$\alpha$-equivalent results in empty contexts. -/
theorem substFunctional {V : Type*} [DecidableEq V]
    (t : Lam V) (x : V) (u v v' : Lam V)
    (hv : Subst x u t v) (hv' : Subst x u t v') : Alpha [] [] v v' :=
  substAlphaSimple t t x u v v' (alphaRefl t []) hv hv'

private lemma varAlpha_contraction_arg {V : Type*} (xs2 ys2 xs ys : List V) (x1 y1 : V)
    (hlen : xs.length = ys.length) (hx1 : x1 ∉ xs) (hy1 : y1 ∉ ys) :
    VarAlpha (xs2 ++ [x1] ++ xs) (ys2 ++ [y1] ++ ys) x1 y1 := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys with
    | nil => rw [List.append_nil, List.append_nil]; exact .here xs2 ys2 x1 y1
    | cons => simp at hlen
  | append_singleton xs' a ih =>
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys', b, rfl⟩
    · simp at hlen
    · rw [List.concat_eq_append] at hlen hy1 ⊢
      have hlen' : xs'.length = ys'.length := by simpa using hlen
      simp only [List.mem_append, List.mem_singleton, not_or] at hx1 hy1
      simp only [← List.append_assoc]
      exact .there _ _ x1 y1 a b hx1.2 hy1.2 (ih ys' hlen' hx1.1 hy1.1)

/-- Contraction rule for capture-avoiding substitution: replacing two adjacent binders with a
single variable preserves $\alpha$-equivalence. -/
theorem contraction {V : Type*} [DecidableEq V]
    (t : Lam V) (xs : List V) (x1 x2 : V) (xs2 ys : List V) (y1 y2 : V) (ys2 : List V)
    (t' v v' : Lam V) :
    xs.length = ys.length → x1 ∉ xs → y1 ∉ ys →
    x2 ∉ ([x1] ++ xs) → y2 ∉ ([y1] ++ ys) →
    Alpha (xs2 ++ [x2, x1] ++ xs) (ys2 ++ [y2, y1] ++ ys) t t' →
    Subst x2 (.var x1) t v → Subst y2 (.var y1) t' v' →
    Alpha (xs2 ++ [x1] ++ xs) (ys2 ++ [y1] ++ ys) v v' := by
  intro hlen hx1 hy1 hx2 hy2 ht hv hv'
  have hu : Alpha (xs2 ++ ([x1] ++ xs)) (ys2 ++ ([y1] ++ ys)) (.var x1) (.var y1) := by
    rw [alpha_var_iff]
    simpa [List.append_assoc] using varAlpha_contraction_arg xs2 ys2 xs ys x1 y1 hlen hx1 hy1
  have ht' : Alpha (xs2 ++ [x2] ++ ([x1] ++ xs)) (ys2 ++ [y2] ++ ([y1] ++ ys)) t t' := by
    simpa [List.append_assoc] using ht
  simpa [List.append_assoc] using
    substAlphaMain t t' (.var x1) (.var y1) v v' xs2 ys2 x2 y2 ([x1] ++ xs) ([y1] ++ ys)
      (by simp [hlen]) hx2 hy2 hu ht' hv hv'

/-- Substitutivity: substituting $\alpha$-equivalent terms into `t` for `x` produces
$\alpha$-equivalent terms. -/
theorem substitutivity {V : Type*} [DecidableEq V]
    (t : Lam V) (x : V) (u u' v v' : Lam V) :
    Alpha [] [] u u' → Subst x u t v → Subst x u' t v' → Alpha [] [] v v' :=
  fun hu hv hv' => substAlpha t t u u' v v' [] [] x x hu (alphaRefl (.abs x t) []) hv hv'

/-- General congruence rule: substituting a term `u` into $\alpha$-equivalent terms yields
$\alpha$-equivalent results. -/
theorem congruence {V : Type*} [DecidableEq V]
    (t t' u v v' : Lam V) (xs ys : List V) (x y : V) (xs' ys' : List V) :
    xs'.length = ys'.length → x ∉ xs' → y ∉ ys' →
    Alpha (xs ++ xs') (ys ++ ys') u u →
    Alpha (xs ++ [x] ++ xs') (ys ++ [y] ++ ys') t t' →
    Subst x u t v → Subst y u t' v' →
    Alpha (xs ++ xs') (ys ++ ys') v v' :=
  fun hlen hx hy hu ht hv hv' =>
    substAlphaMain t t' u u v v' xs ys x y xs' ys' hlen hx hy hu ht hv hv'

end Papers.arxiv_2507_10181
