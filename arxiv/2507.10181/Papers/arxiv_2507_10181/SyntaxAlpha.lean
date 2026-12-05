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

/-!
# Properties of Syntax and Inductive Alpha-Equivalence

This module formalizes the structural lemmas, inversion rules, equivariance theorems, worked
examples, and equivalence, congruence, and context-manipulation properties of context-indexed
$\alpha$-equivalence from Apinis and Ahman (*A simple formalization of alpha-equivalence*,
`arXiv:2507.10181 (v7)`, LMCS 22(4:15), 2026), building on the shared definitions in
`Papers.arxiv_2507_10181.Defs`.

## Main declarations

- `mem_fv_iff`, `mem_vars_iff`, `fv_subset_vars`, `height_pos`, `fv_map_of_injective`, `vars_map`,
  `height_map`: membership, subset, positivity, and renaming properties of `fv`, `vars`, and
  `height`.
- `not_varAlpha_length_eq`, `varAlpha_nil_left`, `varAlpha_nil_right`, `varAlpha_snoc_iff`,
  `varAlpha_refl`, `varAlpha_symm`, `varAlpha_trans`, `varAlpha_map_iff_of_injective`: inversion,
  equivalence, and renaming invariance for `VarAlpha`.
- `alpha_var_iff`, `alpha_app_iff`, `alpha_abs_iff`, `alpha_var_app`, `alpha_var_abs`,
  `alpha_app_var`, `alpha_app_abs`, `alpha_abs_var`, `alpha_abs_app`, `not_alpha_length_eq`,
  `alpha_map_iff_of_injective`: inversion, mismatch, and renaming invariance for `Alpha`.
- `alpha_const_second`, `shadow_example`, `shadow_example_string`: worked derivations of
  $\lambda x.\ \lambda y.\ y =_\alpha \lambda a.\ \lambda b.\ b$ and
  $\lambda x.\ x\ (\lambda x.\ y\ x) =_\alpha \lambda a.\ a\ (\lambda b.\ y\ b)$.
- `alphaRefl`, `alphaSym`, `alphaTrans`, `alphaFV`, `alphaFV'`, `alphaCtxImplGlobs`,
  `alphaConvAppR`, `alphaConvAppL`, `alphaConvAbs`, `alphaRemShadowed`, `alphaCtxWeaken`,
  `alphaCtxWeakenLeft`, `alphaCtxStrengthen`, `alphaSwap`: equivalence, congruence, and structural
  properties of $\alpha$-equivalence.

## Source correspondence

- Section `\ref{s:lam}`: `mem_fv_iff`, `mem_vars_iff`, `fv_subset_vars`, `height_pos`,
  `fv_map_of_injective`, `vars_map`, `height_map`.
- Section `\ref{s:alpha}` and Example `\ref{ex:shadow}`: `alpha_const_second`, `shadow_example`,
  `shadow_example_string`, and inversion/equivalence lemmas for `VarAlpha` and `Alpha`.
- Section `\ref{s:aprop}`: `alphaRefl`, `alphaSym`, `alphaTrans`, `alphaFV`, `alphaFV'`,
  `alphaCtxImplGlobs`, `alphaConvAppR`, `alphaConvAppL`, `alphaConvAbs`, `alphaRemShadowed`,
  `alphaCtxWeaken`, `alphaCtxWeakenLeft`, `alphaCtxStrengthen`, `alphaSwap`.
-/

public section

namespace Papers.arxiv_2507_10181

/-! ### Properties of Free Variables, Occurring Variables, and Height -/

/-- Membership characterization for `fv t`. -/
theorem mem_fv_iff {V : Type*} [DecidableEq V] (t : Lam V) (x : V) :
    x ∈ fv t ↔ match t with
      | .var v => x = v
      | .app f u => x ∈ fv f ∨ x ∈ fv u
      | .abs y u => x ∈ fv u ∧ x ≠ y := by
  cases t with
  | var v => simp
  | app f u => simp
  | abs y u => simp [ne_comm]

/-- Membership characterization for `vars t`. -/
theorem mem_vars_iff {V : Type*} (t : Lam V) (x : V) :
    x ∈ vars t ↔ match t with
      | .var v => x = v
      | .app f u => x ∈ vars f ∨ x ∈ vars u
      | .abs y u => x ∈ vars u ∨ x = y := by
  cases t with
  | var v => simp
  | app f u => simp
  | abs y u => simp

/-- Every free variable of a term occurs in `vars t`. -/
theorem fv_subset_vars {V : Type*} [DecidableEq V] (t : Lam V) : fv t ⊆ vars t := by
  intro x hx
  induction t with
  | var v => simpa using hx
  | app f u ihf ihu =>
    simp only [fv_app, vars_app, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (ihf hx)
    · exact Or.inr (ihu hx)
  | abs y u ih =>
    simp only [fv_abs, vars_abs, List.mem_filter, List.mem_append] at hx ⊢
    exact Or.inl (ih hx.1)

/-- Every $\lambda$-term has strictly positive height. -/
@[simp] theorem height_pos {V : Type*} (t : Lam V) : 0 < height t := by
  cases t <;> simp <;> omega

/-- Free variables commute with `Lam.map` for an injective renaming. -/
@[simp] theorem fv_map_of_injective {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (t : Lam V) :
    fv (t.map f) = (fv t).map f := by
  induction t with
  | var v => simp
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | abs x u ih =>
    simp only [Lam.map_abs, fv_abs, ih, List.filter_map]
    have hp : ((fun y => decide (f x ≠ y)) ∘ f) = (fun y => decide (x ≠ y)) := by
      funext y; simp [hf.eq_iff]
    rw [hp]

/-- Occurring variables commute with `Lam.map`. -/
@[simp] theorem vars_map {V W : Type*} (f : V → W) (t : Lam V) :
    vars (t.map f) = (vars t).map f := by
  induction t with
  | var v => simp
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | abs x u ih => simp [ih]

/-- Term height is invariant under `Lam.map`. -/
@[simp] theorem height_map {V W : Type*} (f : V → W) (t : Lam V) :
    height (t.map f) = height t := by
  induction t with
  | var _ => rfl
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | abs _ u ih => simp [ih]

/-! ### Inversion and Equivalence Properties of `VarAlpha` -/

private lemma eq_snoc_of_length_eq_snoc {α : Type*} {xs ys : List α} {a : α}
    (h : (xs ++ [a]).length = ys.length) :
    ∃ ys' b, ys = ys' ++ [b] ∧ xs.length = ys'.length := by
  rcases List.eq_nil_or_concat ys with rfl | ⟨ys', b, rfl⟩
  · simp at h
  · rw [List.concat_eq_append] at h ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    exact ⟨ys', b, rfl, by omega⟩

/-- Counterexample showing `VarAlpha s l x y` does not force `s.length = l.length`, because
`VarAlpha.here` allows prefix contexts of different lengths. -/
theorem not_varAlpha_length_eq :
    ¬ ∀ {V : Type} {s l : List V} {x y : V}, VarAlpha s l x y → s.length = l.length := by
  intro h
  have hlen := h (VarAlpha.here ([0] : List ℕ) ([] : List ℕ) 1 2)
  simp at hlen

/-- Inversion of `VarAlpha [] l x y`. -/
@[simp] theorem varAlpha_nil_left {V : Type*} (l : List V) (x y : V) :
    VarAlpha [] l x y ↔ l = [] ∧ x = y := by
  constructor
  · intro h
    suffices ∀ s l' : List V, VarAlpha s l' x y → s = [] → l' = [] ∧ x = y from
      this [] l h rfl
    intro s l' h' hs
    cases h' with
    | global => exact ⟨rfl, rfl⟩
    | here s' _ _ _ => simp at hs
    | there s' _ _ _ _ _ => simp at hs
  · rintro ⟨rfl, rfl⟩; exact .global x

/-- Inversion of `VarAlpha s [] x y`. -/
@[simp] theorem varAlpha_nil_right {V : Type*} (s : List V) (x y : V) :
    VarAlpha s [] x y ↔ s = [] ∧ x = y := by
  constructor
  · intro h
    suffices ∀ s' l : List V, VarAlpha s' l x y → l = [] → s' = [] ∧ x = y from
      this s [] h rfl
    intro s' l h' hl
    cases h' with
    | global => exact ⟨rfl, rfl⟩
    | here _ l' _ _ => simp at hl
    | there _ l' _ _ _ _ => simp at hl
  · rintro ⟨rfl, rfl⟩; exact .global x

/-- Snoc-inversion equivalence for `VarAlpha (s ++ [a]) (l ++ [b]) x y`. -/
@[simp] theorem varAlpha_snoc_iff {V : Type*} (s l : List V) (x y a b : V) :
    VarAlpha (s ++ [a]) (l ++ [b]) x y ↔
      (x = a ∧ y = b) ∨ (x ≠ a ∧ y ≠ b ∧ VarAlpha s l x y) := by
  constructor
  · intro h
    suffices ∀ s₀ l₀ : List V, VarAlpha s₀ l₀ x y →
        s₀ = s ++ [a] → l₀ = l ++ [b] →
        (x = a ∧ y = b) ∨ (x ≠ a ∧ y ≠ b ∧ VarAlpha s l x y) from
      this (s ++ [a]) (l ++ [b]) h rfl rfl
    intro s₀ l₀ h' hs hl
    cases h' with
    | global => simp at hs
    | here s' l' _ _ =>
      have ⟨rfl, rfl⟩ : s' = s ∧ x = a := by simpa using hs
      have ⟨rfl, rfl⟩ : l' = l ∧ y = b := by simpa using hl
      exact Or.inl ⟨rfl, rfl⟩
    | there s' l' _ _ a' b' hxa' hyb' h'' =>
      have ⟨rfl, rfl⟩ : s' = s ∧ a' = a := by simpa using hs
      have ⟨rfl, rfl⟩ : l' = l ∧ b' = b := by simpa using hl
      exact Or.inr ⟨hxa', hyb', h''⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hxa, hyb, h⟩)
    · exact .here s l x y
    · exact .there s l x y a b hxa hyb h

/-- Reflexivity of `VarAlpha` in identical contexts. -/
@[simp] theorem varAlpha_refl {V : Type*} (s : List V) (x : V) : VarAlpha s s x x := by
  classical
  induction s using List.reverseRecOn with
  | nil => exact .global x
  | append_singleton s a ih =>
    by_cases hxa : x = a
    · subst hxa; exact .here s s x x
    · exact .there s s x x a a hxa hxa ih

/-- Symmetry of `VarAlpha`. -/
theorem varAlpha_symm {V : Type*} {s l : List V} {x y : V} (h : VarAlpha s l x y) :
    VarAlpha l s y x := by
  induction h with
  | global x => exact .global x
  | here s l x y => exact .here l s y x
  | there s l x y a b hxa hyb _ ih => exact .there l s y x b a hyb hxa ih

/-- Transitivity of `VarAlpha`. -/
theorem varAlpha_trans {V : Type*} {s l k : List V} {x y z : V}
    (h1 : VarAlpha s l x y) (h2 : VarAlpha l k y z) : VarAlpha s k x z := by
  induction h1 generalizing k z with
  | global x =>
    rw [varAlpha_nil_left] at h2; rcases h2 with ⟨rfl, rfl⟩; exact .global x
  | here s l x y =>
    rcases List.eq_nil_or_concat k with rfl | ⟨k', c, rfl⟩
    · simp at h2
    · rw [List.concat_eq_append, varAlpha_snoc_iff] at h2
      rw [List.concat_eq_append]
      rcases h2 with ⟨_, hzc⟩ | ⟨hyy, _, _⟩
      · subst hzc; exact .here s k' x z
      · exact absurd rfl hyy
  | there s l x y a b hxa hyb _ ih =>
    rcases List.eq_nil_or_concat k with rfl | ⟨k', c, rfl⟩
    · simp at h2
    · rw [List.concat_eq_append, varAlpha_snoc_iff] at h2
      rw [List.concat_eq_append]
      rcases h2 with ⟨hyb', _⟩ | ⟨_, hzc, h2'⟩
      · exact absurd hyb' hyb
      · exact .there s k' x z a c hxa hzc (ih h2')

/-- Invariance of `VarAlpha` under injective variable renaming. -/
@[simp] theorem varAlpha_map_iff_of_injective {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (s l : List V) (x y : V) :
    VarAlpha (s.map f) (l.map f) (f x) (f y) ↔ VarAlpha s l x y := by
  induction s using List.reverseRecOn generalizing l with
  | nil => simp only [List.map_nil, varAlpha_nil_left, List.map_eq_nil_iff, hf.eq_iff]
  | append_singleton s a ih =>
    rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
    · simp
    · rw [List.concat_eq_append]
      simp only [List.map_append, List.map_cons, List.map_nil, varAlpha_snoc_iff,
        hf.eq_iff, hf.ne_iff, ih l']

/-! ### Inversion Rules and Renaming Invariance for `Alpha` -/

/-- Inversion of `Alpha` for two variable terms. -/
@[simp] theorem alpha_var_iff {V : Type*} (s l : List V) (x y : V) :
    Alpha s l (.var x) (.var y) ↔ VarAlpha s l x y :=
  ⟨fun h => by cases h with | var _ _ _ _ hv => exact hv, Alpha.var s l x y⟩

/-- Inversion of `Alpha` for two application terms. -/
@[simp] theorem alpha_app_iff {V : Type*} (s l : List V) (f g t u : Lam V) :
    Alpha s l (.app f t) (.app g u) ↔ Alpha s l f g ∧ Alpha s l t u :=
  ⟨fun h => by cases h with | app _ _ _ _ _ _ hf ht => exact ⟨hf, ht⟩,
   fun ⟨hf, ht⟩ => Alpha.app s l f g t u hf ht⟩

/-- Inversion of `Alpha` for two abstraction terms. -/
@[simp] theorem alpha_abs_iff {V : Type*} (s l : List V) (x y : V) (t u : Lam V) :
    Alpha s l (.abs x t) (.abs y u) ↔ Alpha (s ++ [x]) (l ++ [y]) t u :=
  ⟨fun h => by cases h with | abs _ _ _ _ _ _ hb => exact hb, Alpha.abs s l x y t u⟩

/-- Mismatched variable and application terms are never $\alpha$-equivalent. -/
@[simp] theorem alpha_var_app {V : Type*} (s l : List V) (x : V) (g u : Lam V) :
    ¬ Alpha s l (.var x) (.app g u) := fun h => by cases h

/-- Mismatched variable and abstraction terms are never $\alpha$-equivalent. -/
@[simp] theorem alpha_var_abs {V : Type*} (s l : List V) (x y : V) (u : Lam V) :
    ¬ Alpha s l (.var x) (.abs y u) := fun h => by cases h

/-- Mismatched application and variable terms are never $\alpha$-equivalent. -/
@[simp] theorem alpha_app_var {V : Type*} (s l : List V) (f t : Lam V) (y : V) :
    ¬ Alpha s l (.app f t) (.var y) := fun h => by cases h

/-- Mismatched application and abstraction terms are never $\alpha$-equivalent. -/
@[simp] theorem alpha_app_abs {V : Type*} (s l : List V) (f t : Lam V) (y : V) (u : Lam V) :
    ¬ Alpha s l (.app f t) (.abs y u) := fun h => by cases h

/-- Mismatched abstraction and variable terms are never $\alpha$-equivalent. -/
@[simp] theorem alpha_abs_var {V : Type*} (s l : List V) (x : V) (t : Lam V) (y : V) :
    ¬ Alpha s l (.abs x t) (.var y) := fun h => by cases h

/-- Mismatched abstraction and application terms are never $\alpha$-equivalent. -/
@[simp] theorem alpha_abs_app {V : Type*} (s l : List V) (x : V) (t g u : Lam V) :
    ¬ Alpha s l (.abs x t) (.app g u) := fun h => by cases h

/-- Counterexample showing `Alpha s l t u` does not force `s.length = l.length`, inherited from
`VarAlpha.here`. -/
theorem not_alpha_length_eq :
    ¬ ∀ {V : Type} [DecidableEq V] [VarSupply V] {s l : List V} {t u : Lam V},
      Alpha s l t u → s.length = l.length := by
  intro h
  have hlen := h (Alpha.var ([0, 1] : List ℕ) ([2] : List ℕ) 1 2 (VarAlpha.here [0] [] 1 2))
  simp at hlen

/-- Invariance of `Alpha` under injective variable renaming. -/
@[simp] theorem alpha_map_iff_of_injective {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (s l : List V) (t u : Lam V) :
    Alpha (s.map f) (l.map f) (t.map f) (u.map f) ↔ Alpha s l t u := by
  induction t generalizing s l u with
  | var x =>
    cases u with
    | var y => simp [hf]
    | app => simp
    | abs => simp
  | app t1 t2 ih1 ih2 =>
    cases u with
    | var => simp
    | app u1 u2 => simp [ih1, ih2]
    | abs => simp
  | abs x t1 ih =>
    cases u with
    | var => simp
    | app => simp
    | abs y u1 =>
      simp only [Lam.map_abs, alpha_abs_iff]
      simpa [List.map_append] using ih (s ++ [x]) (l ++ [y]) u1

/-! ### Worked Examples -/

/-- Worked example: $\lambda x.\ \lambda y.\ y =_\alpha \lambda a.\ \lambda b.\ b$. -/
theorem alpha_const_second {V : Type*} (x y a b : V) :
    Alpha [] [] (.abs x (.abs y (.var y))) (.abs a (.abs b (.var b))) :=
  .abs [] [] x a _ _ (.abs [x] [a] y b _ _ (.var [x, y] [a, b] y b (.here [x] [a] y b)))

/-- Parametric shadowing example: $\lambda x.\ x\ (\lambda x.\ y\ x) =_\alpha
\lambda a.\ a\ (\lambda b.\ y\ b)$ whenever $x, a, b \neq y$. -/
theorem shadow_example {V : Type*} (x y a b : V) (hxy : x ≠ y) (hay : a ≠ y) (hby : b ≠ y) :
    Alpha [] [] (.abs x (.app (.var x) (.abs x (.app (.var y) (.var x)))))
      (.abs a (.app (.var a) (.abs b (.app (.var y) (.var b))))) := by
  refine .abs [] [] x a _ _ (.app [x] [a] _ _ _ _ (.var [x] [a] x a (.here [] [] x a)) ?_)
  refine .abs [x] [a] x b _ _
    (.app [x, x] [a, b] _ _ _ _ ?_ (.var [x, x] [a, b] x b (.here [x] [a] x b)))
  exact .var [x, x] [a, b] y y
    (.there [x] [a] y y x b hxy.symm hby.symm (.there [] [] y y x a hxy.symm hay.symm (.global y)))

/-- Concrete string instantiation of `shadow_example`:
$\lambda \text{"x"}.\ \text{"x"}\ (\lambda \text{"x"}.\ \text{"y"}\ \text{"x"}) =_\alpha
\lambda \text{"a"}.\ \text{"a"}\ (\lambda \text{"b"}.\ \text{"y"}\ \text{"b"})$. -/
theorem shadow_example_string :
    Alpha [] [] (.abs "x" (.app (.var "x") (.abs "x" (.app (.var "y") (.var "x")))))
      (.abs "a" (.app (.var "a") (.abs "b" (.app (.var "y") (.var "b"))))) :=
  shadow_example "x" "y" "a" "b" (by decide) (by decide) (by decide)

/-! ### Properties of Alpha-Equivalence -/

/-- Reflexivity of `Alpha` in identical contexts. -/
theorem alphaRefl {V : Type*} (a : Lam V) (s : List V) : Alpha s s a a := by
  induction a generalizing s with
  | var x => exact .var s s x x (varAlpha_refl s x)
  | app f t ihf iht => exact .app s s f f t t (ihf s) (iht s)
  | abs x t ih => exact .abs s s x x t t (ih (s ++ [x]))

/-- Symmetry of `Alpha`. -/
theorem alphaSym {V : Type*} {a b : Lam V} {s l : List V} : Alpha s l a b → Alpha l s b a := by
  intro h
  induction h with
  | var s l x y hv => exact .var l s y x (varAlpha_symm hv)
  | app s l f g t u _ _ ihf iht => exact .app l s g f u t ihf iht
  | abs s l x y t u _ ih => exact .abs l s y x u t ih

/-- Transitivity of `Alpha`. -/
theorem alphaTrans {V : Type*} {a b c : Lam V} {s l k : List V} :
    Alpha s l a b → Alpha l k b c → Alpha s k a c := by
  intro h1 h2
  induction h1 generalizing k c with
  | var s l x y hv1 =>
    cases c with
    | var z => rw [alpha_var_iff] at h2 ⊢; exact varAlpha_trans hv1 h2
    | app => simp at h2
    | abs => simp at h2
  | app s l f g t u _ _ ihf iht =>
    cases c with
    | var => simp at h2
    | app g' u' => rw [alpha_app_iff] at h2 ⊢; exact ⟨ihf h2.1, iht h2.2⟩
    | abs => simp at h2
  | abs s l x y t u _ ih =>
    cases c with
    | var => simp at h2
    | app => simp at h2
    | abs z d => rw [alpha_abs_iff] at h2 ⊢; exact ih h2

private lemma varAlpha_fv_filter {V : Type*} [DecidableEq V] {s l : List V} {x y : V}
    (h : VarAlpha s l x y) :
    ([x].filter (fun v => decide (v ∉ s))) = [y].filter (fun w => decide (w ∉ l)) := by
  induction h with
  | global x => rfl
  | here s l x y => simp
  | there s l x y a b hxa hyb _ ih =>
    have hs : [x].filter (fun v => decide (v ∉ s ++ [a])) =
        [x].filter (fun v => decide (v ∉ s)) := by
      rw [List.filter_cons, List.filter_cons]; simp [List.mem_append, hxa]
    have hl : [y].filter (fun w => decide (w ∉ l ++ [b])) =
        [y].filter (fun w => decide (w ∉ l)) := by
      rw [List.filter_cons, List.filter_cons]; simp [List.mem_append, hyb]
    rw [hs, hl, ih]

private lemma alpha_fv_filter {V : Type*} [DecidableEq V] {s l : List V} {t u : Lam V}
    (h : Alpha s l t u) :
    (fv t).filter (fun v => decide (v ∉ s)) = (fv u).filter (fun w => decide (w ∉ l)) := by
  induction h with
  | var _ _ _ _ hv => exact varAlpha_fv_filter hv
  | app _ _ _ _ _ _ _ _ ihf iht => simp only [fv_app, List.filter_append, ihf, iht]
  | abs s l x y t u _ ih =>
    simp only [fv_abs, List.filter_filter]
    have hs : (fun v => decide (v ∉ s) && decide (x ≠ v)) =
        (fun v => decide (v ∉ s ++ [x])) := by ext v; simp [List.mem_append, ne_comm]
    have hl : (fun w => decide (w ∉ l) && decide (y ≠ w)) =
        (fun w => decide (w ∉ l ++ [y])) := by ext w; simp [List.mem_append, ne_comm]
    rw [hs, hl]; exact ih

/-- Contextual $\alpha$-equivalence preserves free variables after removing the variables bound by
each context. -/
theorem alphaFV {V : Type*} [DecidableEq V] {t u : Lam V} {xs ys : List V}
    (h : Alpha xs ys t u) : listDiff (fv t) xs = listDiff (fv u) ys :=
  alpha_fv_filter h

/-- Closed-context $\alpha$-equivalent terms have identical free-variable lists. -/
theorem alphaFV' {V : Type*} [DecidableEq V] {t u : Lam V} (h : Alpha [] [] t u) :
    fv t = fv u := by
  simpa using alphaFV h

private lemma varAlpha_append_left {V : Type*} (xs ys zs : List V) (x y : V)
    (hlen : xs.length = ys.length) :
    VarAlpha xs ys x y ↔ VarAlpha (zs ++ xs) (zs ++ ys) x y := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [List.append_nil, varAlpha_nil_left, true_and]
      constructor
      · rintro rfl; exact varAlpha_refl zs x
      · intro h
        induction zs using List.reverseRecOn with
        | nil => simpa using h
        | append_singleton zs' a ih =>
          rw [varAlpha_snoc_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨_, _, h'⟩
          · rfl
          · exact ih h'
    | cons => simp at hlen
  | append_singleton xs' a ih =>
    obtain ⟨ys', b, rfl, hlen'⟩ := eq_snoc_of_length_eq_snoc hlen
    simp only [← List.append_assoc, varAlpha_snoc_iff, ih ys' hlen']

/-- Prepending identical variable prefixes to equal-length contexts preserves and reflects
$\alpha$-equivalence. -/
theorem alphaCtxImplGlobs {V : Type*} (t t' : Lam V) (xs ys zs : List V) :
    xs.length = ys.length → (Alpha xs ys t t' ↔ Alpha (zs ++ xs) (zs ++ ys) t t') := by
  intro hlen
  induction t generalizing t' xs ys with
  | var x =>
    cases t' with
    | var y => simp [varAlpha_append_left xs ys zs x y hlen]
    | app => simp
    | abs => simp
  | app f u ihf ihu =>
    cases t' with
    | var => simp
    | app g u' => simp [ihf g xs ys hlen, ihu u' xs ys hlen]
    | abs => simp
  | abs x u ih =>
    cases t' with
    | var => simp
    | app => simp
    | abs y u' =>
      simp only [alpha_abs_iff, List.append_assoc]
      exact ih u' (xs ++ [x]) (ys ++ [y]) (by simp [hlen])

/-- Right congruence of closed-context $\alpha$-equivalence under application. -/
theorem alphaConvAppR {V : Type*} {m m' z : Lam V} :
    Alpha [] [] m m' → Alpha [] [] (.app m z) (.app m' z) :=
  fun h => .app [] [] m m' z z h (alphaRefl z [])

/-- Left congruence of closed-context $\alpha$-equivalence under application. -/
theorem alphaConvAppL {V : Type*} {m m' z : Lam V} :
    Alpha [] [] m m' → Alpha [] [] (.app z m) (.app z m') :=
  fun h => .app [] [] z z m m' (alphaRefl z []) h

/-- Congruence of closed-context $\alpha$-equivalence under $\lambda$-abstraction. -/
theorem alphaConvAbs {V : Type*} {m m' : Lam V} (x : V) :
    Alpha [] [] m m' → Alpha [] [] (.abs x m) (.abs x m') :=
  fun h => .abs [] [] x x m m' ((alphaCtxImplGlobs m m' [] [] [x] rfl).mp h)

private lemma varAlpha_drop_shadow {V : Type*} (xs1 xs2 ys1 ys2 : List V) (x y' v w : V)
    (hlen : xs2.length = ys2.length) (hvx : v ≠ x)
    (h : VarAlpha (xs1 ++ [x] ++ xs2) (ys1 ++ [y'] ++ ys2) v w) :
    VarAlpha (xs1 ++ xs2) (ys1 ++ ys2) v w := by
  induction xs2 using List.reverseRecOn generalizing ys2 with
  | nil =>
    cases ys2 with
    | nil =>
      simp only [List.append_nil] at h ⊢
      rw [varAlpha_snoc_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨_, _, h'⟩
      · exact absurd rfl hvx
      · exact h'
    | cons => simp at hlen
  | append_singleton xs2' a ih =>
    obtain ⟨ys2', b, rfl, hlen'⟩ := eq_snoc_of_length_eq_snoc hlen
    simp only [← List.append_assoc, varAlpha_snoc_iff] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨hva, hwb, h'⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hva, hwb, ih ys2' hlen' h'⟩

private lemma varAlpha_rem_shadowed {V : Type*} (xs3 ys3 : List V) (v w x y y' : V)
    (xs2 xs1 ys2 ys1 : List V) (hlen3 : xs3.length = ys3.length)
    (hlen2 : xs2.length = ys2.length)
    (h : VarAlpha (xs1 ++ [x] ++ xs2 ++ [x] ++ xs3) (ys1 ++ [y'] ++ ys2 ++ [y] ++ ys3) v w) :
    VarAlpha (xs1 ++ xs2 ++ [x] ++ xs3) (ys1 ++ ys2 ++ [y] ++ ys3) v w := by
  induction xs3 using List.reverseRecOn generalizing ys3 with
  | nil =>
    cases ys3 with
    | nil =>
      simp only [List.append_nil] at h ⊢
      rw [varAlpha_snoc_iff] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨hvx, hwy, h'⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hvx, hwy, varAlpha_drop_shadow xs1 xs2 ys1 ys2 x y' v w hlen2 hvx h'⟩
    | cons => simp at hlen3
  | append_singleton xs3' a ih =>
    obtain ⟨ys3', b, rfl, hlen3'⟩ := eq_snoc_of_length_eq_snoc hlen3
    simp only [← List.append_assoc, varAlpha_snoc_iff] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨hva, hwb, h'⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hva, hwb, ih ys3' hlen3' h'⟩

private lemma alphaRemShadowed_left {V : Type*} (t : Lam V) (xs3 ys3 : List V) (u : Lam V)
    (x y y' : V) (xs2 xs1 ys2 ys1 : List V) :
    xs3.length = ys3.length →
    xs2.length = ys2.length →
    Alpha (xs1 ++ [x] ++ xs2 ++ [x] ++ xs3) (ys1 ++ [y'] ++ ys2 ++ [y] ++ ys3) t u →
    Alpha (xs1 ++ xs2 ++ [x] ++ xs3) (ys1 ++ ys2 ++ [y] ++ ys3) t u := by
  intro hlen3 hlen2 h
  revert h
  induction t generalizing xs3 ys3 u with
  | var v =>
    intro h
    cases u with
    | var w =>
      rw [alpha_var_iff] at h ⊢
      exact varAlpha_rem_shadowed xs3 ys3 v w x y y' xs2 xs1 ys2 ys1 hlen3 hlen2 h
    | app => simp at h
    | abs => simp at h
  | app f1 t1 ih1 ih2 =>
    intro h
    cases u with
    | var => simp at h
    | app f2 t2 =>
      rw [alpha_app_iff] at h ⊢
      exact ⟨ih1 xs3 ys3 f2 hlen3 h.1, ih2 xs3 ys3 t2 hlen3 h.2⟩
    | abs => simp at h
  | abs a t1 ih =>
    intro h
    cases u with
    | var => simp at h
    | app => simp at h
    | abs b t2 =>
      rw [alpha_abs_iff] at h ⊢
      rw [List.append_assoc (xs1 ++ [x] ++ xs2 ++ [x]) xs3 [a],
        List.append_assoc (ys1 ++ [y'] ++ ys2 ++ [y]) ys3 [b]] at h
      rw [List.append_assoc (xs1 ++ xs2 ++ [x]) xs3 [a],
        List.append_assoc (ys1 ++ ys2 ++ [y]) ys3 [b]]
      exact ih (xs3 ++ [a]) (ys3 ++ [b]) t2 (by simp [hlen3]) h

/-- Removing a shadowed outer binder occurrence (`x'` on the left and `y'` on the right, whenever
`x = x' ∨ y = y'`) from contexts preserves $\alpha$-equivalence. -/
theorem alphaRemShadowed {V : Type*} (t : Lam V) (xs3 ys3 : List V) (u : Lam V)
    (x x' y y' : V) (xs2 xs1 ys2 ys1 : List V) :
    (x = x' ∨ y = y') →
    xs3.length = ys3.length →
    xs2.length = ys2.length →
    Alpha (xs1 ++ [x'] ++ xs2 ++ [x] ++ xs3) (ys1 ++ [y'] ++ ys2 ++ [y] ++ ys3) t u →
    Alpha (xs1 ++ xs2 ++ [x] ++ xs3) (ys1 ++ ys2 ++ [y] ++ ys3) t u := by
  rintro (rfl | rfl) hlen3 hlen2 h
  · exact alphaRemShadowed_left t xs3 ys3 u x y y' xs2 xs1 ys2 ys1 hlen3 hlen2 h
  · exact alphaSym (alphaRemShadowed_left u ys3 xs3 t y x x' ys2 ys1 xs2 xs1
      hlen3.symm hlen2.symm (alphaSym h))

private lemma ne_or_mem_of_mem_snoc {V : Type*} {v x a : V} {xs : List V}
    (hv : v ≠ x ∨ v ∈ xs ++ [a]) (hxa : x ≠ a) : v ≠ x ∨ v ∈ xs := by
  rcases hv with hv | hv
  · exact Or.inl hv
  · simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact Or.inr hv
    · exact Or.inl hxa.symm

private lemma varAlpha_ctx_insert_iff {V : Type*} (x z : V) (xs xs' ys ys' : List V) (v y : V)
    (hlen : xs.length = ys.length) (hv : v ≠ x ∨ v ∈ xs) (hy : y ≠ z ∨ y ∈ ys) :
    VarAlpha (xs' ++ xs) (ys' ++ ys) x z ↔
      VarAlpha (xs' ++ [v] ++ xs) (ys' ++ [y] ++ ys) x z := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [List.not_mem_nil, or_false] at hv hy
      simp [hv.symm, hy.symm]
    | cons => simp at hlen
  | append_singleton xs₁ a ih =>
    obtain ⟨ys₁, b, rfl, hlen₁⟩ := eq_snoc_of_length_eq_snoc hlen
    simp only [← List.append_assoc, varAlpha_snoc_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hxa, hzb, h'⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hxa, hzb,
          (ih ys₁ hlen₁ (ne_or_mem_of_mem_snoc hv hxa) (ne_or_mem_of_mem_snoc hy hzb)).mp h'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hxa, hzb, h'⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hxa, hzb,
          (ih ys₁ hlen₁ (ne_or_mem_of_mem_snoc hv hxa) (ne_or_mem_of_mem_snoc hy hzb)).mpr h'⟩

private lemma alpha_ctx_insert_iff {V : Type*} [DecidableEq V] (u u' : Lam V)
    (xs xs' ys ys' : List V) (v y : V) (hlen : xs.length = ys.length)
    (hv : v ∉ fv u ∨ v ∈ xs) (hy : y ∉ fv u' ∨ y ∈ ys) :
    Alpha (xs' ++ xs) (ys' ++ ys) u u' ↔
      Alpha (xs' ++ [v] ++ xs) (ys' ++ [y] ++ ys) u u' := by
  induction u generalizing u' xs ys with
  | var x =>
    cases u' with
    | var z =>
      simp only [fv_var, List.mem_singleton] at hv hy
      simp only [alpha_var_iff]
      exact varAlpha_ctx_insert_iff x z xs xs' ys ys' v y hlen hv hy
    | app => simp
    | abs => simp
  | app f t ihf iht =>
    cases u' with
    | var => simp
    | app g t' =>
      simp only [fv_app, List.mem_append, not_or] at hv hy
      have hvf : v ∉ fv f ∨ v ∈ xs := hv.imp And.left id
      have hvt : v ∉ fv t ∨ v ∈ xs := hv.imp And.right id
      have hyg : y ∉ fv g ∨ y ∈ ys := hy.imp And.left id
      have hyt : y ∉ fv t' ∨ y ∈ ys := hy.imp And.right id
      simp only [alpha_app_iff, ihf g xs ys hlen hvf hyg, iht t' xs ys hlen hvt hyt]
    | abs => simp
  | abs a t ih =>
    cases u' with
    | var => simp
    | app => simp
    | abs b t' =>
      simp only [fv_abs, List.mem_filter, decide_eq_true_eq, not_and, not_not] at hv hy
      have hvt : v ∉ fv t ∨ v ∈ xs ++ [a] := by
        rcases hv with hv | hv
        · by_cases hvt : v ∈ fv t
          · exact Or.inr (by simp [hv hvt])
          · exact Or.inl hvt
        · exact Or.inr (by simp [hv])
      have hyt : y ∉ fv t' ∨ y ∈ ys ++ [b] := by
        rcases hy with hy | hy
        · by_cases hyt : y ∈ fv t'
          · exact Or.inr (by simp [hy hyt])
          · exact Or.inl hyt
        · exact Or.inr (by simp [hy])
      simp only [alpha_abs_iff]
      rw [List.append_assoc xs' xs [a], List.append_assoc ys' ys [b],
        List.append_assoc (xs' ++ [v]) xs [a], List.append_assoc (ys' ++ [y]) ys [b]]
      exact ih t' (xs ++ [a]) (ys ++ [b]) (by simp [hlen]) hvt hyt

/-- Weakening of $\alpha$-equivalence contexts: inserting `v` and `y` at matching positions
preserves $\alpha$-equivalence provided `v` (resp. `y`) is either not free in `u` (resp. `u'`) or
already shadowed in `xs` (resp. `ys`). -/
theorem alphaCtxWeaken {V : Type*} [DecidableEq V] (u u' : Lam V) (xs xs' ys ys' : List V)
    (v y : V) :
    xs.length = ys.length →
    Alpha (xs' ++ xs) (ys' ++ ys) u u' →
    (v ∉ fv u ∨ v ∈ xs) ∧ (y ∉ fv u' ∨ y ∈ ys) →
    Alpha (xs' ++ [v] ++ xs) (ys' ++ [y] ++ ys) u u' :=
  fun hlen hα ⟨hv, hy⟩ => (alpha_ctx_insert_iff u u' xs xs' ys ys' v y hlen hv hy).mp hα

/-- Left-context weakening: appending variables not free in the respective terms to the innermost
positions of contexts preserves $\alpha$-equivalence. -/
theorem alphaCtxWeakenLeft {V : Type*} [DecidableEq V] {t u : Lam V} {xs ys : List V} {x y : V}
    (h : Alpha xs ys t u) (hx : x ∉ fv t) (hy : y ∉ fv u) :
    Alpha (xs ++ [x]) (ys ++ [y]) t u := by
  simpa using alphaCtxWeaken t u [] xs [] ys x y rfl (by simpa using h) ⟨Or.inl hx, Or.inl hy⟩

/-- Strengthening of $\alpha$-equivalence contexts: removing `v` and `y` from matching positions
preserves $\alpha$-equivalence provided `v` (resp. `y`) is either not free in `u` (resp. `u'`) or
already shadowed in `xs` (resp. `ys`). -/
theorem alphaCtxStrengthen {V : Type*} [DecidableEq V] (u u' : Lam V) (xs xs' ys ys' : List V)
    (v y : V) :
    xs.length = ys.length →
    Alpha (xs' ++ [v] ++ xs) (ys' ++ [y] ++ ys) u u' →
    (v ∉ fv u ∨ v ∈ xs) ∧ (y ∉ fv u' ∨ y ∈ ys) →
    Alpha (xs' ++ xs) (ys' ++ ys) u u' :=
  fun hlen hα ⟨hv, hy⟩ => (alpha_ctx_insert_iff u u' xs xs' ys ys' v y hlen hv hy).mpr hα

private lemma varAlpha_swap {V : Type*} (w z : V) (xs ys : List V) (v x y b : V)
    (xs' ys' : List V) (hlen : xs.length = ys.length)
    (h : VarAlpha (xs' ++ [v, x] ++ xs) (ys' ++ [b, y] ++ ys) w z) (hvx : v ≠ x) (hby : b ≠ y) :
    VarAlpha (xs' ++ [x, v] ++ xs) (ys' ++ [y, b] ++ ys) w z := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      have h1 : xs' ++ [v, x] ++ [] = (xs' ++ [v]) ++ [x] := by simp
      have h2 : ys' ++ [b, y] ++ [] = (ys' ++ [b]) ++ [y] := by simp
      have h3 : xs' ++ [x, v] ++ [] = (xs' ++ [x]) ++ [v] := by simp
      have h4 : ys' ++ [y, b] ++ [] = (ys' ++ [y]) ++ [b] := by simp
      rw [h1, h2] at h; rw [h3, h4]
      rw [varAlpha_snoc_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨hwx, hzy, h'⟩
      · exact .there (xs' ++ [w]) (ys' ++ [z]) w z v b hvx.symm hby.symm (.here xs' ys' w z)
      · rw [varAlpha_snoc_iff] at h'
        rcases h' with ⟨rfl, rfl⟩ | ⟨hwv, hzb, h''⟩
        · exact .here (xs' ++ [x]) (ys' ++ [y]) w z
        · exact .there (xs' ++ [x]) (ys' ++ [y]) w z v b hwv hzb
            (.there xs' ys' w z x y hwx hzy h'')
    | cons => simp at hlen
  | append_singleton xs₁ a ih =>
    obtain ⟨ys₁, c, rfl, hlen₁⟩ := eq_snoc_of_length_eq_snoc hlen
    simp only [← List.append_assoc, varAlpha_snoc_iff] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨hwa, hzc, h'⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hwa, hzc, ih ys₁ hlen₁ h'⟩

/-- Exchange rule for $\alpha$-equivalence contexts (parameterized by equal suffix lengths):
swapping two adjacent distinct binders at matching positions preserves $\alpha$-equivalence. -/
theorem alphaSwap {V : Type*} (t : Lam V) (xs ys : List V) (u : Lam V) (v x y b : V)
    (xs' ys' : List V) :
    xs.length = ys.length →
    Alpha (xs' ++ [v, x] ++ xs) (ys' ++ [b, y] ++ ys) t u →
    v ≠ x →
    b ≠ y →
    Alpha (xs' ++ [x, v] ++ xs) (ys' ++ [y, b] ++ ys) t u := by
  intro hlen h hvx hby
  revert h
  induction t generalizing xs ys u with
  | var w =>
    intro h
    cases u with
    | var z =>
      rw [alpha_var_iff] at h ⊢; exact varAlpha_swap w z xs ys v x y b xs' ys' hlen h hvx hby
    | app => simp at h
    | abs => simp at h
  | app f1 t1 ih1 ih2 =>
    intro h
    cases u with
    | var => simp at h
    | app f2 t2 => rw [alpha_app_iff] at h ⊢; exact ⟨ih1 xs ys f2 hlen h.1, ih2 xs ys t2 hlen h.2⟩
    | abs => simp at h
  | abs a t1 ih =>
    intro h
    cases u with
    | var => simp at h
    | app => simp at h
    | abs c t2 =>
      rw [alpha_abs_iff] at h ⊢
      rw [List.append_assoc (xs' ++ [v, x]) xs [a], List.append_assoc (ys' ++ [b, y]) ys [c]] at h
      rw [List.append_assoc (xs' ++ [x, v]) xs [a], List.append_assoc (ys' ++ [y, b]) ys [c]]
      exact ih (xs ++ [a]) (ys ++ [c]) t2 (by simp [hlen]) h

end Papers.arxiv_2507_10181
