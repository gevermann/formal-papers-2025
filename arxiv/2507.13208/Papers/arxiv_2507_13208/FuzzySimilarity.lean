module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besik Dundua, Temur Kutsia, "Higher-Order
   Pattern Unification Modulo Similarity Relations", arXiv:2507.13208 (v1),
   https://arxiv.org/abs/2507.13208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13208.NormalForm
public import PaperLib.Order.Lattice.TriangularNormDuality

/-!
# Fuzzy Similarity Relations on Simply-Typed Lambda-Terms and Unification Problems

This module formalizes fuzzy relations, cut relations, proximity and $\wedge$-similarity
relations, the extension $\mathcal{R}$ of an alphabet fuzzy relation $\mathcal{R}_A$ to
simply-typed $\lambda$-terms via $\eta$-long $\beta$-normal forms, preservation of similarity
(Theorem 1), structural agreement under positive similarity, a compiling counterexample to
literal Proposition 1(a) for erasing substitutions under idempotent T-norms, and
$(\mathcal{R}, \mu)$-unification problems, unifiers, generality ordering, and most general
unifiers.

## Main declarations

- `FuzzyRel`, `FuzzyRel.cut`, `IsProximityRel`, `IsSimilarityRel`: fuzzy relations on a carrier
  `S`, $\mu$-cuts, proximity relations, and $\wedge$-transitive similarity relations.
- `IsAlphabetFuzzyRel`, `normalTermSim`, `termSim`: alphabet compatibility and recursive extension
  of $\mathcal{R}_A$ to $\eta$-long $\beta$-normal forms and general simply-typed terms.
- `normalTermSim_similarity`, `termSim_similarity`: Theorem 1 — if $\mathcal{R}_A$ is a similarity
  relation on the alphabet, then $\mathcal{R}$ is a similarity relation on simply-typed
  $\lambda$-terms for any T-norm.
- `normalTermSim_pos_type_eq`, `normalTermSim_pos_fv_eq`, `boundVarNormal_eq_of_sim_pos`:
  structural agreement of types, free variables, and $\eta$-expanded bound variables under
  positive similarity.
- `prop1_idempotent_counterexample`: compiling counterexample to literal Proposition 1(a) for
  the minimum T-norm and erasing substitution $\sigma = \{X \mapsto \lambda x.\, c\}$.
- `SimEquiv`, `MoreGeneral`, `UnifEq`, `UnifProb`, `unifDegree`, `IsUnifier`, `IsMGU`:
  $(\mathcal{R}, \mu)$-equivalence, generality preorder, unification problems, unification
  degree, and most general unifiers.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2 (`\label{sect:prelim}`, Fuzzy Relations, Definition of Similarity relation, Definition
  of Fuzzy relation on terms, Proposition 1, Theorem 1, Definition of Unification problem, unifier,
  unification degree, mgu): `FuzzyRel`, `IsSimilarityRel`, `normalTermSim`, `termSim`,
  `termSim_similarity`, `prop1_idempotent_counterexample`, `SimEquiv`, `MoreGeneral`, `UnifProb`,
  `IsUnifier`, `IsMGU`.

## Formalization notes

- Proposition 1(a) (`TR-DK-Fuzzy-hopu.tex`, lines 289–294) states $\mathcal{R}(t, s) =
  \mathcal{R}(t\sigma, s\sigma)$ whenever $\mathcal{R}(t, s) > 0$ and $\wedge$ is idempotent.
  For erasing substitutions such as $\sigma = \{X \mapsto \lambda x.\, c\}$ with $\wedge = \min$,
  $t = X(a)$, $s = X(b)$, and $\mathcal{R}_A(a, b) = 1/2$, we have $\mathcal{R}(t, s) = 1/2 > 0$
  but $\mathcal{R}(t\sigma, s\sigma) = \mathcal{R}(c, c) = 1 \neq 1/2$
  (`prop1_idempotent_counterexample`). The sharp true inequality $\mathcal{R}(t, s) \le
  \mathcal{R}(t\sigma, s\sigma)$ is proved in `Proposition1.lean`.
- Definition 4 (`TR-DK-Fuzzy-hopu.tex`, line 343) writes
  $\{t_1 \simeq_{\mathcal{R},\mu}^? s_1, \ldots, t_1 \simeq_{\mathcal{R},\mu}^? s_1\}$ with
  repeated subscript $1$ instead of $1 \ldots n$; formalized as a list of equations $1 \ldots n$.
- Notice: `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`) is licensed
  under CC BY 4.0.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

/-! ### Fuzzy Relations, Cuts, and Similarity Relations -/

section FuzzyRelations

variable {S : Type*}

/-- A binary fuzzy relation on a set `S` maps pairs `(s₁, s₂)` to `[0, 1]`. -/
abbrev FuzzyRel (S : Type*) := S → S → unitInterval

/-- The crisp `μ`-cut relation `R_μ = {(s₁, s₂) | R(s₁, s₂) ≥ μ}` for `0 < μ ≤ 1`. -/
@[expose] def FuzzyRel.cut (R : FuzzyRel S) (μ : unitInterval) (s₁ s₂ : S) : Prop :=
  μ ≤ R s₁ s₂

@[simp]
lemma FuzzyRel.cut_iff (R : FuzzyRel S) (μ : unitInterval) (s₁ s₂ : S) :
    R.cut μ s₁ s₂ ↔ μ ≤ R s₁ s₂ := Iff.rfl

/-- A fuzzy relation `R` is a proximity relation if it is reflexive and symmetric. -/
@[expose] def IsProximityRel (R : FuzzyRel S) : Prop :=
  (∀ s : S, R s s = 1) ∧ (∀ s₁ s₂ : S, R s₁ s₂ = R s₂ s₁)

/-- A proximity relation is a `T`-similarity relation if it is `T`-transitive:
`T (R s₁ s₂) (R s₂ s₃) ≤ R s₁ s₃`. -/
@[expose] def IsSimilarityRel (T : TNorm) (R : FuzzyRel S) : Prop :=
  IsProximityRel R ∧ ∀ s₁ s₂ s₃ : S, T (R s₁ s₂) (R s₂ s₃) ≤ R s₁ s₃

/-- Every `T`-similarity relation is a proximity relation. -/
lemma IsSimilarityRel.isProximityRel {T : TNorm} {R : FuzzyRel S} (hR : IsSimilarityRel T R) :
    IsProximityRel R :=
  hR.1

/-- Reflexivity of a proximity relation. -/
lemma IsProximityRel.refl {R : FuzzyRel S} (hR : IsProximityRel R) (s : S) : R s s = 1 :=
  hR.1 s

/-- Symmetry of a proximity relation. -/
lemma IsProximityRel.symm {R : FuzzyRel S} (hR : IsProximityRel R) (s₁ s₂ : S) :
    R s₁ s₂ = R s₂ s₁ :=
  hR.2 s₁ s₂

/-- Transitivity of a `T`-similarity relation. -/
lemma IsSimilarityRel.trans {T : TNorm} {R : FuzzyRel S} (hR : IsSimilarityRel T R)
    (s₁ s₂ s₃ : S) : T (R s₁ s₂) (R s₂ s₃) ≤ R s₁ s₃ :=
  hR.2 s₁ s₂ s₃

/-- For the Gödel (minimum) T-norm, every `μ`-cut of a similarity relation is an equivalence
relation. -/
theorem IsSimilarityRel.equivalence_cut_godel {R : FuzzyRel S}
    (hR : IsSimilarityRel TNorm.godel R) (μ : unitInterval) :
    Equivalence (R.cut μ) where
  refl s := by
    rw [FuzzyRel.cut_iff, hR.isProximityRel.refl s]
    exact le_top
  symm h := by simpa [FuzzyRel.cut, hR.isProximityRel.symm] using h
  trans {s₁ s₂ s₃} h₁₂ h₂₃ := by
    have htr := hR.trans s₁ s₂ s₃
    rw [TNorm.godel_apply] at htr
    exact le_trans (le_min h₁₂ h₂₃) htr

end FuzzyRelations

/-! ### T-Norm Fold Helper -/

section TNormFold

/-- Fold a T-norm `T` over a finite list of truth values in `[0, 1]` with unit `1`. -/
@[expose] def foldTNorm (T : TNorm) : List unitInterval → unitInterval
  | [] => 1
  | x :: xs => T x (foldTNorm T xs)

@[simp]
lemma foldTNorm_nil (T : TNorm) : foldTNorm T [] = 1 := rfl

@[simp]
lemma foldTNorm_cons (T : TNorm) (x : unitInterval) (xs : List unitInterval) :
    foldTNorm T (x :: xs) = T x (foldTNorm T xs) := rfl

/-- Folding a T-norm distributes over list concatenation. -/
lemma foldTNorm_append (T : TNorm) (xs ys : List unitInterval) :
    foldTNorm T (xs ++ ys) = T (foldTNorm T xs) (foldTNorm T ys) := by
  induction xs with
  | nil => simp [T.one_left]
  | cons x xs ih => simp [ih, T.assoc]

/-- Folding a T-norm over all `1`s yields `1`. -/
lemma foldTNorm_eq_one_of_forall (T : TNorm) {xs : List unitInterval}
    (h : ∀ x ∈ xs, x = 1) : foldTNorm T xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [foldTNorm_cons, h x List.mem_cons_self, T.one_left,
      ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))]

/-- Monotonicity of `foldTNorm` under pointwise `≤`. -/
lemma foldTNorm_mono (T : TNorm) {xs ys : List unitInterval}
    (h : List.Forall₂ (· ≤ ·) xs ys) : foldTNorm T xs ≤ foldTNorm T ys := by
  induction h with
  | nil => exact le_rfl
  | cons hxy _ ih => exact T.mono hxy ih

/-- Every entry in a list with positive `foldTNorm` is strictly positive. -/
lemma pos_of_foldTNorm_pos (T : TNorm) {xs : List unitInterval}
    (hpos : 0 < foldTNorm T xs) {x : unitInterval} (hx : x ∈ xs) : 0 < x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [foldTNorm_cons] at hpos
    rcases List.mem_cons.mp hx with rfl | hmem
    · by_contra hle
      have h0 : x = 0 := le_antisymm (not_lt.mp hle) bot_le
      rw [h0, T.zero_left] at hpos
      exact lt_irrefl 0 hpos
    · apply ih _ hmem
      by_contra hle
      have h0 : foldTNorm T ys = 0 := le_antisymm (not_lt.mp hle) bot_le
      rw [h0, T.zero_right] at hpos
      exact lt_irrefl 0 hpos

/-- `foldTNorm T xs` is bounded above by every element `x ∈ xs`. -/
lemma foldTNorm_le_of_mem (T : TNorm) {xs : List unitInterval} {x : unitInterval}
    (hx : x ∈ xs) : foldTNorm T xs ≤ x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [foldTNorm_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact T.le_left x (foldTNorm T ys)
    · exact (T.le_right y (foldTNorm T ys)).trans (ih hmem)

/-- Lower bound on `foldTNorm` when every element is at least `d` and `T` is idempotent. -/
lemma le_foldTNorm_of_idem (T : TNorm) (hidem : ∀ x : unitInterval, T x x = x)
    (d : unitInterval) {xs : List unitInterval} (h : ∀ x ∈ xs, d ≤ x) :
    d ≤ foldTNorm T xs := by
  induction xs with
  | nil => exact le_top
  | cons x xs ih =>
    rw [foldTNorm_cons, ← hidem d]
    exact T.mono (h x List.mem_cons_self) (ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))

/-- Multiplicativity bound for `foldTNorm` across two equal-length lists under pointwise `T`. -/
lemma foldTNorm_trans (T : TNorm) :
    ∀ {xs ys : List unitInterval}, xs.length = ys.length →
      T (foldTNorm T xs) (foldTNorm T ys) ≤ foldTNorm T (List.zipWith T xs ys)
  | [], [], _ => by simp [T.one_left]
  | x :: xs, y :: ys, hxy => by
    simp only [foldTNorm_cons, List.zipWith_cons_cons]
    have ih := foldTNorm_trans T (Nat.succ.inj hxy)
    calc
      T (T x (foldTNorm T xs)) (T y (foldTNorm T ys))
        = T (T x y) (T (foldTNorm T xs) (foldTNorm T ys)) := by
            rw [← T.assoc, ← T.assoc]
            congr 1
            rw [T.assoc, T.comm (foldTNorm T xs) y, ← T.assoc]
      _ ≤ T (T x y) (foldTNorm T (List.zipWith T xs ys)) := T.mono le_rfl ih

end TNormFold

/-! ### Alphabet Fuzzy Relations and Extension to Lambda-Terms -/

section TermSimilarity

variable {B : Type u} {F : Type v} {V : Type w}

/-- Alphabet fuzzy relation conditions on constants, free variables, and bound variables:
distinct variables have similarity `0`, constants of distinct types have similarity `0`, and
symbols from disjoint syntactic classes have similarity `0`. -/
structure IsAlphabetFuzzyRel (sig : Signature B F V) (R_A : FuzzyRel (HeadAtom F V)) : Prop where
  /-- Distinct bound variables have similarity `0`. -/
  bvar_ne : ∀ i j : ℕ, i ≠ j → R_A (.bvar i) (.bvar j) = 0
  /-- Distinct free variables have similarity `0`. -/
  fvar_ne : ∀ X Y : V, X ≠ Y → R_A (.fvar X) (.fvar Y) = 0
  /-- Constants of distinct types have similarity `0`. -/
  const_type : ∀ f g : F, sig.constType f ≠ sig.constType g → R_A (.const f) (.const g) = 0
  /-- Bound and free variables have similarity `0`. -/
  bvar_fvar : ∀ (i : ℕ) (X : V), R_A (.bvar i) (.fvar X) = 0
  /-- Free and bound variables have similarity `0`. -/
  fvar_bvar : ∀ (X : V) (i : ℕ), R_A (.fvar X) (.bvar i) = 0
  /-- Bound variables and constants have similarity `0`. -/
  bvar_const : ∀ (i : ℕ) (f : F), R_A (.bvar i) (.const f) = 0
  /-- Constants and bound variables have similarity `0`. -/
  const_bvar : ∀ (f : F) (i : ℕ), R_A (.const f) (.bvar i) = 0
  /-- Free variables and constants have similarity `0`. -/
  fvar_const : ∀ (X : V) (f : F), R_A (.fvar X) (.const f) = 0
  /-- Constants and free variables have similarity `0`. -/
  const_fvar : ∀ (f : F) (X : V), R_A (.const f) (.fvar X) = 0

private lemma headAtom_hasType_bvar (sig : Signature B F V) (Γ : List (SimpleType B))
    (i : ℕ) (τ : SimpleType B) :
    (HeadAtom.bvar i : HeadAtom F V).hasType sig Γ τ ↔ Γ[i]? = some τ := Iff.rfl

private lemma headAtom_hasType_fvar (sig : Signature B F V) (Γ : List (SimpleType B))
    (X : V) (τ : SimpleType B) :
    (HeadAtom.fvar X : HeadAtom F V).hasType sig Γ τ ↔ sig.varType X = τ := Iff.rfl

private lemma headAtom_hasType_const (sig : Signature B F V) (Γ : List (SimpleType B))
    (c : F) (τ : SimpleType B) :
    (HeadAtom.const c : HeadAtom F V).hasType sig Γ τ ↔ sig.constType c = τ := Iff.rfl

private lemma headAtom_toTerm_fvar (X : V) :
    (HeadAtom.fvar X : HeadAtom F V).toTerm = (Term.fvar X : Term B F V) := rfl

private lemma headAtom_toTerm_const (c : F) :
    (HeadAtom.const c : HeadAtom F V).toTerm = (Term.const c : Term B F V) := rfl

private lemma etaLongBetaNorm_eq_reify {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : Term B F V} {τ : SimpleType B} (ht : HasType sig Γ t τ) :
    etaLongBetaNorm ht = reify B F V τ (eval ht (idSemEnv B F V Γ)) Γ.length := rfl

/-- Helper bounding the size of elements in a list of normal terms by the neutral parent size. -/
private lemma size_lt_neutral_of_mem {args : List (NormalTerm B F V)}
    {a : NormalTerm B F V} (ha : a ∈ args) :
    a.size < 1 + (args.map NormalTerm.size).sum := by
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := NormalTerm.size) ha)
  omega

/-- Recursive extension of an alphabet fuzzy relation `R_A` to $\eta$-long $\beta$-normal forms
using T-norm `T` (Definition 3, part 1). -/
@[expose] def normalTermSim [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V)) :
    NormalTerm B F V → NormalTerm B F V → unitInterval
  | .lam τ₁ body₁, .lam τ₂ body₂ =>
      if τ₁ = τ₂ then normalTermSim T R_A body₁ body₂ else 0
  | .neutral h₁ args₁, .neutral h₂ args₂ =>
      if args₁.length = args₂.length then
        T (R_A h₁ h₂) (foldTNorm T (zipArgs args₁ args₂))
      else 0
  | _, _ => 0
where
  /-- Helper mapping `normalTermSim T R_A` over two argument lists. -/
  zipArgs : List (NormalTerm B F V) → List (NormalTerm B F V) → List unitInterval
    | a₁ :: as₁, a₂ :: as₂ => normalTermSim T R_A a₁ a₂ :: zipArgs as₁ as₂
    | _, _ => []

private lemma normalTermSim_zipArgs_eq [DecidableEq B] (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) :
    ∀ (as₁ as₂ : List (NormalTerm B F V)),
      normalTermSim.zipArgs T R_A as₁ as₂ = List.zipWith (normalTermSim T R_A) as₁ as₂
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a₁ :: as₁, a₂ :: as₂ => by
    simp only [normalTermSim.zipArgs, List.zipWith_cons_cons,
      normalTermSim_zipArgs_eq T R_A as₁ as₂]

@[simp]
lemma normalTermSim_lam_lam [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    (τ₁ τ₂ : SimpleType B) (body₁ body₂ : NormalTerm B F V) :
    normalTermSim T R_A (.lam τ₁ body₁) (.lam τ₂ body₂) =
      if τ₁ = τ₂ then normalTermSim T R_A body₁ body₂ else 0 := by
  rw [normalTermSim]

@[simp]
lemma normalTermSim_neutral_neutral [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    (h₁ h₂ : HeadAtom F V) (args₁ args₂ : List (NormalTerm B F V)) :
    normalTermSim T R_A (.neutral h₁ args₁) (.neutral h₂ args₂) =
      if args₁.length = args₂.length then
        T (R_A h₁ h₂) (foldTNorm T (List.zipWith (normalTermSim T R_A) args₁ args₂))
      else 0 := by
  rw [normalTermSim, normalTermSim_zipArgs_eq]

@[simp]
lemma normalTermSim_lam_neutral [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    (τ : SimpleType B) (body : NormalTerm B F V)
    (h : HeadAtom F V) (args : List (NormalTerm B F V)) :
    normalTermSim T R_A (.lam τ body) (.neutral h args) = 0 := by
  rw [normalTermSim]
  · intro _ _ _ _ _ h₂; cases h₂
  · intro _ _ _ _ h₁ _; cases h₁

@[simp]
lemma normalTermSim_neutral_lam [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    (h : HeadAtom F V) (args : List (NormalTerm B F V))
    (τ : SimpleType B) (body : NormalTerm B F V) :
    normalTermSim T R_A (.neutral h args) (.lam τ body) = 0 := by
  rw [normalTermSim]
  · intro _ _ _ _ h₁ _; cases h₁
  · intro _ _ _ _ _ h₂; cases h₂

/-- Fuzzy relation `R(t₁, t₂)` on arbitrary well-typed terms `t₁, t₂` via their $\eta$-long
$\beta$-normal forms (Definition 3, part 2). -/
@[expose] noncomputable def termSim [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (ht₁ : HasType sig Γ t₁ τ₁) (ht₂ : HasType sig Γ t₂ τ₂) : unitInterval :=
  normalTermSim T R_A (etaLongBetaNorm ht₁) (etaLongBetaNorm ht₂)

/-- Reflexivity of `normalTermSim` when `R_A` is reflexive. -/
private lemma normalTermSim_refl [DecidableEq B] (T : TNorm) {R_A : FuzzyRel (HeadAtom F V)}
    (hrefl : ∀ h, R_A h h = 1) :
    ∀ nt : NormalTerm B F V, normalTermSim T R_A nt nt = 1
  | .lam τ body => by
    have hlt_sz : body.size < (NormalTerm.lam τ body).size := by
      rw [NormalTerm.size_lam]; omega
    have ih := normalTermSim_refl T hrefl body
    simp only [normalTermSim_lam_lam, ↓reduceIte, ih]
  | .neutral h args => by
    simp only [normalTermSim_neutral_neutral, ↓reduceIte, hrefl h]
    rw [T.one_left]
    apply foldTNorm_eq_one_of_forall
    intro x hx
    obtain ⟨i, hi, hith⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_zipWith, min_self] at hi
    simp only [List.getElem_zipWith] at hith
    have hlt_sz := size_lt_neutral_of_mem (List.getElem_mem hi)
    rw [← hith]
    exact normalTermSim_refl T hrefl args[i]
termination_by nt => nt.size

/-- Symmetry of `normalTermSim` when `R_A` is symmetric. -/
private lemma normalTermSim_symm [DecidableEq B] (T : TNorm) {R_A : FuzzyRel (HeadAtom F V)}
    (hsymm : ∀ h₁ h₂, R_A h₁ h₂ = R_A h₂ h₁) :
    ∀ nt₁ nt₂ : NormalTerm B F V, normalTermSim T R_A nt₁ nt₂ = normalTermSim T R_A nt₂ nt₁
  | .lam τ₁ body₁, .lam τ₂ body₂ => by
    simp only [normalTermSim_lam_lam]
    by_cases hτ : τ₁ = τ₂
    · subst hτ
      have hlt_sz : body₁.size < (NormalTerm.lam τ₁ body₁).size := by
        rw [NormalTerm.size_lam]; omega
      have ih := normalTermSim_symm T hsymm body₁ body₂
      simp only [↓reduceIte, ih]
    · have hτ' : τ₂ ≠ τ₁ := Ne.symm hτ
      rw [ite_eq_right hτ, ite_eq_right hτ']
  | .lam _ _, .neutral _ _ => by
    rw [normalTermSim_lam_neutral, normalTermSim_neutral_lam]
  | .neutral _ _, .lam _ _ => by
    rw [normalTermSim_neutral_lam, normalTermSim_lam_neutral]
  | .neutral h₁ args₁, .neutral h₂ args₂ => by
    simp only [normalTermSim_neutral_neutral]
    by_cases hlen : args₁.length = args₂.length
    · simp only [hlen, ↓reduceIte, hsymm h₁ h₂]
      congr 2
      refine List.ext_getElem
        (by simp only [List.length_zipWith, hlen, min_self]) fun k hk₁ hk₂ ↦ ?_
      simp only [List.getElem_zipWith]
      have hk1' : k < args₁.length := by
        simp only [List.length_zipWith, hlen, min_self] at hk₁
        exact hlen ▸ hk₁
      have hlt_sz := size_lt_neutral_of_mem (List.getElem_mem hk1')
      exact normalTermSim_symm T hsymm args₁[k] args₂[k]
    · have hlen' : args₂.length ≠ args₁.length := Ne.symm hlen
      rw [ite_eq_right hlen, ite_eq_right hlen']
termination_by nt₁ => nt₁.size

/-- Proximity of `normalTermSim` when `R_A` is a proximity relation. -/
theorem normalTermSim_proximity [DecidableEq B] (T : TNorm) {R_A : FuzzyRel (HeadAtom F V)}
    (hR : IsProximityRel R_A) :
    IsProximityRel (normalTermSim (B := B) T R_A) :=
  ⟨normalTermSim_refl T hR.refl, normalTermSim_symm T hR.symm⟩

/-- Proximity of `termSim` for well-typed terms. -/
theorem termSim_proximity [DecidableEq B] (T : TNorm) {R_A : FuzzyRel (HeadAtom F V)}
    (hR : IsProximityRel R_A) {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (ht₁ : HasType sig Γ t₁ τ₁) (ht₂ : HasType sig Γ t₂ τ₂) :
    termSim T R_A ht₁ ht₁ = 1 ∧ termSim T R_A ht₁ ht₂ = termSim T R_A ht₂ ht₁ :=
  ⟨(normalTermSim_proximity T hR).refl _, (normalTermSim_proximity T hR).symm _ _⟩

/-- `T`-transitivity of `normalTermSim` when `R_A` is `T`-transitive. -/
private lemma normalTermSim_trans [DecidableEq B] (T : TNorm) {R_A : FuzzyRel (HeadAtom F V)}
    (htrans : ∀ h₁ h₂ h₃, T (R_A h₁ h₂) (R_A h₂ h₃) ≤ R_A h₁ h₃) :
    ∀ nt₁ nt₂ nt₃ : NormalTerm B F V,
      T (normalTermSim T R_A nt₁ nt₂) (normalTermSim T R_A nt₂ nt₃) ≤
        normalTermSim T R_A nt₁ nt₃
  | .lam τ₁ body₁, .neutral _ _, _ => by simp [T.zero_left]
  | .lam τ₁ body₁, .lam τ₂ body₂, .neutral _ _ => by simp [T.zero_right]
  | .lam τ₁ body₁, .lam τ₂ body₂, .lam τ₃ body₃ => by
    simp only [normalTermSim_lam_lam]
    by_cases h12 : τ₁ = τ₂
    · subst h12
      by_cases h23 : τ₁ = τ₃
      · subst h23
        have hlt_sz : body₁.size < (NormalTerm.lam τ₁ body₁).size := by
          rw [NormalTerm.size_lam]; omega
        have ih := normalTermSim_trans T htrans body₁ body₂ body₃
        simp only [↓reduceIte, ih]
      · simp [h23, T.zero_right]
    · simp [h12, T.zero_left]
  | .neutral _ _, .lam _ _, _ => by simp [T.zero_left]
  | .neutral _ _, .neutral _ _, .lam _ _ => by simp [T.zero_right]
  | .neutral h₁ args₁, .neutral h₂ args₂, .neutral h₃ args₃ => by
    simp only [normalTermSim_neutral_neutral]
    by_cases h12 : args₁.length = args₂.length
    · by_cases h23 : args₂.length = args₃.length
      · have h13 : args₁.length = args₃.length := h12.trans h23
        simp only [h12, h23, ↓reduceIte]
        have hzip :
            List.Forall₂ (· ≤ ·)
              (List.zipWith T
                (List.zipWith (normalTermSim T R_A) args₁ args₂)
                (List.zipWith (normalTermSim T R_A) args₂ args₃))
              (List.zipWith (normalTermSim T R_A) args₁ args₃) := by
          rw [List.forall₂_iff_get]
          refine ⟨by simp only [List.length_zipWith, h12, h23, min_self], fun k _ hk₂ ↦ ?_⟩
          simp only [List.get_eq_getElem, List.getElem_zipWith]
          have hk1' : k < args₁.length := by
            simp only [List.length_zipWith, h13, min_self] at hk₂
            exact h13 ▸ hk₂
          have hlt_sz := size_lt_neutral_of_mem (List.getElem_mem hk1')
          exact normalTermSim_trans T htrans args₁[k] args₂[k] args₃[k]
        have hargs_le :
            T (foldTNorm T (List.zipWith (normalTermSim T R_A) args₁ args₂))
              (foldTNorm T (List.zipWith (normalTermSim T R_A) args₂ args₃)) ≤
            foldTNorm T (List.zipWith (normalTermSim T R_A) args₁ args₃) :=
          (foldTNorm_trans T
            (by simp only [List.length_zipWith, h12, h23, min_self])).trans
            (foldTNorm_mono T hzip)
        calc
          T (T (R_A h₁ h₂) (foldTNorm T (List.zipWith (normalTermSim T R_A) args₁ args₂)))
            (T (R_A h₂ h₃) (foldTNorm T (List.zipWith (normalTermSim T R_A) args₂ args₃)))
            = T (T (R_A h₁ h₂) (R_A h₂ h₃))
                (T (foldTNorm T (List.zipWith (normalTermSim T R_A) args₁ args₂))
                  (foldTNorm T (List.zipWith (normalTermSim T R_A) args₂ args₃))) := by
                rw [← T.assoc, ← T.assoc]
                congr 1
                rw [T.assoc, T.comm _ (R_A h₂ h₃), ← T.assoc]
          _ ≤ T (R_A h₁ h₃) (foldTNorm T (List.zipWith (normalTermSim T R_A) args₁ args₃)) :=
                T.mono (htrans h₁ h₂ h₃) hargs_le
      · simp [h23, T.zero_right]
    · simp [h12, T.zero_left]
termination_by nt₁ => nt₁.size

/-- Theorem 1: If `R_A` is a similarity relation on the alphabet, then
`normalTermSim T R_A` is a similarity relation on $\eta$-long $\beta$-normal forms for any
T-norm `T`. -/
theorem normalTermSim_similarity [DecidableEq B] (T : TNorm) {R_A : FuzzyRel (HeadAtom F V)}
    (hR : IsSimilarityRel T R_A) :
    IsSimilarityRel T (normalTermSim (B := B) T R_A) :=
  ⟨normalTermSim_proximity T hR.isProximityRel, normalTermSim_trans T hR.trans⟩

/-- Theorem 1 on arbitrary well-typed terms: if `R_A` is a similarity
relation on the alphabet, then `termSim` satisfies reflexivity, symmetry, and `T`-transitivity. -/
theorem termSim_similarity [DecidableEq B] (T : TNorm) {R_A : FuzzyRel (HeadAtom F V)}
    (hR : IsSimilarityRel T R_A) {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ t₃ : Term B F V} {τ₁ τ₂ τ₃ : SimpleType B}
    (ht₁ : HasType sig Γ t₁ τ₁) (ht₂ : HasType sig Γ t₂ τ₂) (ht₃ : HasType sig Γ t₃ τ₃) :
    termSim T R_A ht₁ ht₁ = 1 ∧
      termSim T R_A ht₁ ht₂ = termSim T R_A ht₂ ht₁ ∧
      T (termSim T R_A ht₁ ht₂) (termSim T R_A ht₂ ht₃) ≤ termSim T R_A ht₁ ht₃ :=
  ⟨(normalTermSim_similarity T hR).isProximityRel.refl _,
   (normalTermSim_similarity T hR).isProximityRel.symm _ _,
   (normalTermSim_similarity T hR).trans _ _ _⟩

/-! ### Structural Agreement When Similarity is Positive -/

/-- If two head atoms have positive similarity under an alphabet fuzzy relation, then either both
are the same bound variable, both are the same free variable, or both are constants of the same
type. -/
lemma headAtom_eq_of_sim_pos {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) {h₁ h₂ : HeadAtom F V} (hpos : 0 < R_A h₁ h₂) :
    (∃ i, h₁ = .bvar i ∧ h₂ = .bvar i) ∨
      (∃ X, h₁ = .fvar X ∧ h₂ = .fvar X) ∨
      (∃ f g, h₁ = .const f ∧ h₂ = .const g ∧ sig.constType f = sig.constType g) := by
  cases h₁ with
  | bvar i =>
    cases h₂ with
    | bvar j =>
      by_cases hij : i = j
      · exact Or.inl ⟨i, rfl, by rw [hij]⟩
      · rw [hA.bvar_ne i j hij] at hpos
        exact absurd hpos (lt_irrefl 0)
    | fvar X => rw [hA.bvar_fvar] at hpos; exact absurd hpos (lt_irrefl 0)
    | const f => rw [hA.bvar_const] at hpos; exact absurd hpos (lt_irrefl 0)
  | fvar X =>
    cases h₂ with
    | bvar i => rw [hA.fvar_bvar] at hpos; exact absurd hpos (lt_irrefl 0)
    | fvar Y =>
      by_cases hXY : X = Y
      · exact Or.inr (Or.inl ⟨X, rfl, by rw [hXY]⟩)
      · rw [hA.fvar_ne X Y hXY] at hpos
        exact absurd hpos (lt_irrefl 0)
    | const f => rw [hA.fvar_const] at hpos; exact absurd hpos (lt_irrefl 0)
  | const f =>
    cases h₂ with
    | bvar i => rw [hA.const_bvar] at hpos; exact absurd hpos (lt_irrefl 0)
    | fvar X => rw [hA.const_fvar] at hpos; exact absurd hpos (lt_irrefl 0)
    | const g =>
      by_cases hty : sig.constType f = sig.constType g
      · exact Or.inr (Or.inr ⟨f, g, rfl, rfl, hty⟩)
      · rw [hA.const_type f g hty] at hpos
        exact absurd hpos (lt_irrefl 0)

/-- Extract positive head and argument similarity from positive neutral similarity. -/
lemma neutral_sim_pos_parts [DecidableEq B] {T : TNorm} {R_A : FuzzyRel (HeadAtom F V)}
    {h₁ h₂ : HeadAtom F V} {args₁ args₂ : List (NormalTerm B F V)}
    (hpos : 0 < normalTermSim T R_A (.neutral h₁ args₁) (.neutral h₂ args₂)) :
    args₁.length = args₂.length ∧ 0 < R_A h₁ h₂ ∧
      ∀ (k : ℕ) (hk₁ : k < args₁.length) (hk₂ : k < args₂.length),
        0 < normalTermSim T R_A args₁[k] args₂[k] := by
  rw [normalTermSim_neutral_neutral] at hpos
  split_ifs at hpos with hlen
  · have hh_pos : 0 < R_A h₁ h₂ := by
      by_contra hle
      have h0 : R_A h₁ h₂ = 0 := le_antisymm (not_lt.mp hle) bot_le
      rw [h0, T.zero_left] at hpos
      exact lt_irrefl 0 hpos
    have hargs_pos :
        0 < foldTNorm T (List.zipWith (normalTermSim T R_A) args₁ args₂) := by
      by_contra hle
      have h0 : foldTNorm T (List.zipWith (normalTermSim T R_A) args₁ args₂) = 0 :=
        le_antisymm (not_lt.mp hle) bot_le
      rw [h0, T.zero_right] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨hlen, hh_pos, fun k _ hk₂ ↦ ?_⟩
    apply pos_of_foldTNorm_pos T hargs_pos
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp only [List.length_zipWith, hlen, min_self]; exact hk₂, by simp⟩
  · exact absurd hpos (lt_irrefl 0)

/-- If two well-typed `NormalTerm`s have positive similarity, then they have the same simple
type. -/
theorem normalTermSim_pos_type_eq [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A) (T : TNorm)
    {Γ : List (SimpleType B)} {nt₁ nt₂ : NormalTerm B F V} {τ₁ τ₂ : SimpleType B}
    (hnt₁ : NormalTerm.WellTyped sig Γ nt₁ τ₁) (hnt₂ : NormalTerm.WellTyped sig Γ nt₂ τ₂)
    (hpos : 0 < normalTermSim T R_A nt₁ nt₂) :
    τ₁ = τ₂ := by
  induction hnt₁ generalizing nt₂ τ₂ with
  | @lam Γ σ₁ ρ₁ body₁ _ ih =>
    cases hnt₂ with
    | neutral _ _ _ => simp at hpos
    | @lam _ σ₂ ρ₂ body₂ hbody₂ =>
      rw [normalTermSim_lam_lam] at hpos
      split_ifs at hpos with hσ
      · subst hσ; rw [ih hbody₂ hpos]
      · exact absurd hpos (lt_irrefl 0)
  | @neutral Γ ha₁ τs₁ δ₁ args₁ hh₁ _ _ =>
    cases hnt₂ with
    | lam _ => simp at hpos
    | @neutral _ ha₂ τs₂ δ₂ args₂ hh₂ _ _ =>
      obtain ⟨_, hh_pos, _⟩ := neutral_sim_pos_parts hpos
      have hhead_ty : mkArrow τs₁ (.base δ₁) = mkArrow τs₂ (.base δ₂) := by
        rcases headAtom_eq_of_sim_pos hA hh_pos with
          ⟨i, rfl, rfl⟩ | ⟨X, rfl, rfl⟩ | ⟨f, g, rfl, rfl, hfg⟩
        · rw [headAtom_hasType_bvar] at hh₁ hh₂
          rw [hh₁] at hh₂
          exact Option.some.inj hh₂
        · rw [headAtom_hasType_fvar] at hh₁ hh₂
          rw [← hh₁, ← hh₂]
        · rw [headAtom_hasType_const] at hh₁ hh₂
          rw [← hh₁, ← hh₂, hfg]
      exact congrArg SimpleType.base (mkArrow_base_inj hhead_ty).2

/-- If two `NormalTerm`s have positive similarity, then they have the exact same free
variables. -/
theorem normalTermSim_pos_fv_eq [DecidableEq B] [DecidableEq V] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A) (T : TNorm) :
    ∀ (nt₁ nt₂ : NormalTerm B F V), 0 < normalTermSim T R_A nt₁ nt₂ → nt₁.fv = nt₂.fv
  | .lam τ₁ body₁, .neutral _ _, hpos => by simp at hpos
  | .neutral _ _, .lam _ _, hpos => by simp at hpos
  | .lam τ₁ body₁, .lam τ₂ body₂, hpos => by
    rw [normalTermSim_lam_lam] at hpos
    split_ifs at hpos with hτ
    · have hlt_sz : body₁.size < (NormalTerm.lam τ₁ body₁).size := by
        rw [NormalTerm.size_lam]; omega
      rw [NormalTerm.fv_lam, NormalTerm.fv_lam]
      exact normalTermSim_pos_fv_eq hA T body₁ body₂ hpos
    · exact absurd hpos (lt_irrefl 0)
  | .neutral h₁ args₁, .neutral h₂ args₂, hpos => by
    obtain ⟨hlen, hh_pos, hk_pos⟩ := neutral_sim_pos_parts hpos
    have hfv_head : h₁.fv = h₂.fv := by
      rcases headAtom_eq_of_sim_pos hA hh_pos with
        ⟨i, rfl, rfl⟩ | ⟨X, rfl, rfl⟩ | ⟨f, g, rfl, rfl, _⟩ <;> rfl
    have hfv_args :
        ∀ (as₁ as₂ : List (NormalTerm B F V)),
          (∀ a ∈ as₁, a.size < 1 + (args₁.map NormalTerm.size).sum) →
          as₁.length = as₂.length →
          (∀ (k : ℕ) (hk₁ : k < as₁.length) (hk₂ : k < as₂.length),
            0 < normalTermSim T R_A as₁[k] as₂[k]) →
          as₁.foldr (fun a acc ↦ a.fv ∪ acc) ∅ = as₂.foldr (fun a acc ↦ a.fv ∪ acc) ∅ := by
      intro as₁
      induction as₁ with
      | nil =>
        intro as₂ _ hlen' _
        cases as₂ with
        | nil => rfl
        | cons _ _ => simp at hlen'
      | cons a₁ as₁ iha =>
        intro as₂ hsz hlen' hk'
        cases as₂ with
        | nil => simp at hlen'
        | cons a₂ as₂ =>
          simp only [List.foldr_cons]
          have hlt_sz := hsz a₁ List.mem_cons_self
          have ha0 := hk' 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at ha0
          rw [normalTermSim_pos_fv_eq hA T a₁ a₂ ha0,
            iha as₂ (fun b hb ↦ hsz b (List.mem_cons_of_mem _ hb)) (Nat.succ.inj hlen')
              (fun k hk₁ hk₂ ↦ hk' (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂))]
    rw [NormalTerm.fv_neutral, NormalTerm.fv_neutral, hfv_head,
      hfv_args args₁ args₂ (fun a ha ↦ size_lt_neutral_of_mem ha) hlen hk_pos]
termination_by nt₁ => nt₁.size

private def bvarSpineFamily (k : ℕ) (args : ℕ → List (NormalTerm B F V)) :
    ℕ → NormalTerm B F V :=
  fun l ↦ .neutral (.bvar (l - 1 - k)) (args l)

private lemma bvarSpineFamily_sim_pos [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A) (T : TNorm)
    (τ₁ : SimpleType B) :
    ∀ (τ₂ : SimpleType B) (k₁ k₂ lvl : ℕ)
      (args₁ args₂ : ℕ → List (NormalTerm B F V)),
      0 < normalTermSim T R_A
        (reify B F V τ₁ (reflect B F V τ₁ (bvarSpineFamily k₁ args₁)) lvl)
        (reify B F V τ₂ (reflect B F V τ₂ (bvarSpineFamily k₂ args₂)) lvl) →
      (lvl + τ₁.argTypes.length) - 1 - k₁ = (lvl + τ₁.argTypes.length) - 1 - k₂ ∧
        τ₁.argTypes = τ₂.argTypes := by
  induction τ₁ with
  | base δ₁ =>
    intro τ₂ k₁ k₂ lvl args₁ args₂ hpos
    cases τ₂ with
    | arrow _ _ =>
      dsimp only [reify, reflect, bvarSpineFamily] at hpos
      rw [normalTermSim_neutral_lam] at hpos
      exact absurd hpos (lt_irrefl 0)
    | base δ₂ =>
      dsimp only [reify, reflect, bvarSpineFamily] at hpos
      obtain ⟨_, hh_pos, _⟩ := neutral_sim_pos_parts hpos
      by_cases hidx : lvl - 1 - k₁ = lvl - 1 - k₂
      · exact ⟨by simpa using hidx, rfl⟩
      · rw [hA.bvar_ne _ _ hidx] at hh_pos
        exact absurd hh_pos (lt_irrefl 0)
  | arrow σ₁ ρ₁ _ ihρ =>
    intro τ₂ k₁ k₂ lvl args₁ args₂ hpos
    cases τ₂ with
    | base _ =>
      dsimp only [reify, reflect, bvarSpineFamily] at hpos
      rw [normalTermSim_lam_neutral] at hpos
      exact absurd hpos (lt_irrefl 0)
    | arrow σ₂ ρ₂ =>
      dsimp only [reify, reflect] at hpos
      rw [normalTermSim_lam_lam] at hpos
      split_ifs at hpos with hσ
      · subst hσ
        have happ₁ :
            (fun l ↦ (bvarSpineFamily (B := B) (F := F) (V := V) k₁ args₁ l).appendArg
              (reify B F V σ₁ (reflect B F V σ₁
                (fun lvl' ↦ .neutral (.bvar (lvl' - 1 - lvl)) [])) l)) =
            bvarSpineFamily k₁ (fun l ↦ args₁ l ++
              [reify B F V σ₁ (reflect B F V σ₁
                (fun lvl' ↦ .neutral (.bvar (lvl' - 1 - lvl)) [])) l]) := by
          funext l; rfl
        have happ₂ :
            (fun l ↦ (bvarSpineFamily (B := B) (F := F) (V := V) k₂ args₂ l).appendArg
              (reify B F V σ₁ (reflect B F V σ₁
                (fun lvl' ↦ .neutral (.bvar (lvl' - 1 - lvl)) [])) l)) =
            bvarSpineFamily k₂ (fun l ↦ args₂ l ++
              [reify B F V σ₁ (reflect B F V σ₁
                (fun lvl' ↦ .neutral (.bvar (lvl' - 1 - lvl)) [])) l]) := by
          funext l; rfl
        rw [happ₁, happ₂] at hpos
        obtain ⟨hidx, hargs⟩ := ihρ ρ₂ k₁ k₂ (lvl + 1) _ _ hpos
        simp only [SimpleType.argTypes_arrow, List.length_cons]
        refine ⟨?_, congrArg (σ₁ :: ·) hargs⟩
        have hlen : lvl + (ρ₁.argTypes.length + 1) = (lvl + 1) + ρ₁.argTypes.length := by omega
        rw [hlen]
        exact hidx
      · exact absurd hpos (lt_irrefl 0)

private lemma reify_reflect_bvarSpineFamily_eq_of_argTypes (k : ℕ)
    (args : ℕ → List (NormalTerm B F V)) (lvl : ℕ) :
    ∀ {τ₁ τ₂ : SimpleType B}, τ₁.argTypes = τ₂.argTypes →
      reify B F V τ₁ (reflect B F V τ₁ (bvarSpineFamily k args)) lvl =
      reify B F V τ₂ (reflect B F V τ₂ (bvarSpineFamily k args)) lvl
  | .base _, .base _, _ => rfl
  | .arrow _ _, .base _, h => by simp at h
  | .base _, .arrow _ _, h => by simp at h
  | .arrow σ₁ ρ₁, .arrow σ₂ ρ₂, h => by
    simp only [SimpleType.argTypes_arrow, List.cons.injEq] at h
    obtain ⟨hσ, hρ⟩ := h
    subst hσ
    dsimp only [reify, reflect]
    congr 1
    exact reify_reflect_bvarSpineFamily_eq_of_argTypes k _ (lvl + 1) hρ

/-- If two $\eta$-expanded bound variables `boundVarNormal` (with `i₁, i₂ < lvl`) have positive
similarity, then they are identically equal. -/
theorem boundVarNormal_eq_of_sim_pos [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A) (T : TNorm)
    {τ₁ τ₂ : SimpleType B} {i₁ i₂ lvl : ℕ} (hi₁ : i₁ < lvl) (hi₂ : i₂ < lvl)
    (hpos : 0 < normalTermSim T R_A
      (boundVarNormal B F V τ₁ i₁ lvl) (boundVarNormal B F V τ₂ i₂ lvl)) :
    boundVarNormal B F V τ₁ i₁ lvl = boundVarNormal B F V τ₂ i₂ lvl := by
  have h1 : boundVarNormal B F V τ₁ i₁ lvl =
      reify B F V τ₁ (reflect B F V τ₁ (bvarSpineFamily (lvl - 1 - i₁) (fun _ ↦ []))) lvl := rfl
  have h2 : boundVarNormal B F V τ₂ i₂ lvl =
      reify B F V τ₂ (reflect B F V τ₂ (bvarSpineFamily (lvl - 1 - i₂) (fun _ ↦ []))) lvl := rfl
  rw [h1, h2] at hpos ⊢
  obtain ⟨hidx, hargs⟩ := bvarSpineFamily_sim_pos hA T τ₁ τ₂ (lvl - 1 - i₁) (lvl - 1 - i₂) lvl
    (fun _ ↦ []) (fun _ ↦ []) hpos
  have hi_eq : i₁ = i₂ := by omega
  subst hi_eq
  exact reify_reflect_bvarSpineFamily_eq_of_argTypes (lvl - 1 - i₁) (fun _ ↦ []) lvl hargs

/-! ### Counterexample to Literal Proposition 1(a) -/

section Prop1Counterexample

/-- Three base constants `a`, `b`, `c` for the Proposition 1(a) counterexample. -/
inductive CexConst
  | a | b | c
  deriving DecidableEq

private def cexConstToNat : CexConst → ℕ
  | .a => 0
  | .b => 1
  | .c => 2

private lemma cexConstToNat_inj : Function.Injective cexConstToNat := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

private def simpleTypeUnitToNat : SimpleType Unit → ℕ
  | .base _ => 0
  | .arrow a b => Nat.pair (simpleTypeUnitToNat a) (simpleTypeUnitToNat b) + 1

private lemma simpleTypeUnitToNat_inj : Function.Injective simpleTypeUnitToNat
  | .base _, .base _, _ => rfl
  | .base _, .arrow _ _, h => by simp [simpleTypeUnitToNat] at h
  | .arrow _ _, .base _, h => by simp [simpleTypeUnitToNat] at h
  | .arrow a₁ b₁, .arrow a₂ b₂, h => by
    simp only [simpleTypeUnitToNat, Nat.add_right_cancel_iff] at h
    have hp := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
    exact congrArg₂ SimpleType.arrow
      (simpleTypeUnitToNat_inj hp.1) (simpleTypeUnitToNat_inj hp.2)

/-- Countably infinite signature with base constants and infinitely many variables of each simple
type (`HasFreshVars`). -/
@[expose] def cexSig : Signature Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) where
  constType _ := .base ()
  varType x := x.1

/-- Alphabet fuzzy relation with `R_A(a, b) = 1/2`, `1` on the diagonal, and `0` elsewhere. -/
@[expose] noncomputable def cexRel : FuzzyRel (HeadAtom (CexConst ⊕ ℕ) (SimpleType Unit × ℕ))
  | .const (.inl .a), .const (.inl .b) => halfUnitInterval
  | .const (.inl .b), .const (.inl .a) => halfUnitInterval
  | h₁, h₂ => if h₁ = h₂ then 1 else 0

private lemma cexRel_alphabet : IsAlphabetFuzzyRel cexSig cexRel where
  bvar_ne _ _ h := by simp [cexRel, h]
  fvar_ne _ _ h := by simp [cexRel, h]
  const_type _ _ h := by simp [cexSig] at h
  bvar_fvar _ _ := by simp [cexRel]
  fvar_bvar _ _ := by simp [cexRel]
  bvar_const _ _ := by simp [cexRel]
  const_bvar _ _ := by simp [cexRel]
  fvar_const _ _ := by simp [cexRel]
  const_fvar _ _ := by simp [cexRel]

private lemma cexRel_similarity : IsSimilarityRel TNorm.godel cexRel := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h; cases h with
    | bvar _ | fvar _ => simp [cexRel]
    | const c₀ => cases c₀ with
      | inl c₀ => cases c₀ <;> simp [cexRel]
      | inr _ => simp [cexRel]
  · intro h₁ h₂
    cases h₁ with
    | bvar i => cases h₂ with
      | bvar j => simp only [cexRel]; by_cases h : i = j <;> simp [h, eq_comm]
      | fvar _ | const _ => simp [cexRel]
    | fvar x => cases h₂ with
      | fvar y => simp only [cexRel]; by_cases h : x = y <;> simp [h, eq_comm]
      | bvar _ | const _ => simp [cexRel]
    | const c₁ => cases h₂ with
      | bvar _ | fvar _ => simp [cexRel]
      | const c₂ =>
        cases c₁ with
        | inr n₁ => cases c₂ with
          | inl _ => simp [cexRel]
          | inr n₂ => simp only [cexRel]; by_cases h : n₁ = n₂ <;> simp [h, eq_comm]
        | inl c₁ => cases c₂ with
          | inr _ => simp [cexRel]
          | inl c₂ => cases c₁ <;> cases c₂ <;> simp [cexRel]
  · intro h₁ h₂ h₃
    rw [TNorm.godel_apply]
    cases h₁ with
    | bvar i => cases h₂ with
      | bvar j => cases h₃ with
        | bvar k =>
          simp only [cexRel]
          by_cases hij : i = j
          · subst hij; by_cases hjk : i = k <;> simp [hjk]
          · simp [hij]
        | fvar _ | const _ => simp [cexRel]
      | fvar _ | const _ => simp [cexRel]
    | fvar x => cases h₂ with
      | fvar y => cases h₃ with
        | fvar z =>
          simp only [cexRel]
          by_cases hxy : x = y
          · subst hxy; by_cases hyz : x = z <;> simp [hyz]
          · simp [hxy]
        | bvar _ | const _ => simp [cexRel]
      | bvar _ | const _ => simp [cexRel]
    | const c₁ => cases h₂ with
      | bvar _ | fvar _ => simp [cexRel]
      | const c₂ => cases h₃ with
        | bvar _ | fvar _ => simp [cexRel]
        | const c₃ =>
          cases c₁ with
          | inr n₁ => cases c₂ with
            | inl _ => simp [cexRel]
            | inr n₂ => cases c₃ with
              | inl _ => simp [cexRel]
              | inr n₃ =>
                simp only [cexRel]
                by_cases h12 : n₁ = n₂
                · subst h12; by_cases h23 : n₁ = n₃ <;> simp [h23]
                · simp [h12]
          | inl c₁ => cases c₂ with
            | inr _ => simp [cexRel]
            | inl c₂ => cases c₃ with
              | inr _ => simp [cexRel]
              | inl c₃ =>
                cases c₁ <;> cases c₂ <;> cases c₃ <;>
                  simp only [cexRel, HeadAtom.const.injEq, Sum.inl.injEq, reduceCtorEq,
                    ↓reduceIte, min_self, min_le_iff, le_refl, true_or, or_true]
                all_goals first | exact bot_le | exact le_top

/-- Counterexample refuting literal Proposition 1(a) (`TR-DK-Fuzzy-hopu.tex`, lines 289–294)
under all standing paper assumptions (countably infinite constant and variable alphabets,
non-empty basic types, infinitely many variables of every simple type, finite-support
substitution, alphabet fuzzy relation, and Gödel similarity relation): for `t = X(a)`, `s = X(b)`
with `R_A(a, b) = 1/2 > 0` and erasing substitution `σ = {X ↦ λ x. c}`, we have
`R(t, s) = 1/2 > 0`, whereas `R(tσ, sσ) = R(c, c) = 1 ≠ 1/2`. -/
theorem prop1_idempotent_counterexample :
    ∃ (sig : Signature Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ))
      (R_A : FuzzyRel (HeadAtom (CexConst ⊕ ℕ) (SimpleType Unit × ℕ)))
      (σ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ))
      (hσ : IsWellTypedSubst sig σ)
      (t s : Term Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ))
      (ht : HasType sig [] t (.base ()))
      (hs : HasType sig [] s (.base ())),
      Infinite (CexConst ⊕ ℕ) ∧
      Countable (CexConst ⊕ ℕ) ∧
      Infinite (SimpleType Unit × ℕ) ∧
      Countable (SimpleType Unit × ℕ) ∧
      (∀ δ : Unit, ∃ c : CexConst ⊕ ℕ, sig.constType c = .base δ) ∧
      (∀ τ : SimpleType Unit, Infinite { X : SimpleType Unit × ℕ // sig.varType X = τ }) ∧
      { X : SimpleType Unit × ℕ | σ X ≠ .fvar X }.Finite ∧
      IsAlphabetFuzzyRel sig R_A ∧
      IsSimilarityRel TNorm.godel R_A ∧
      (∀ x : unitInterval, TNorm.godel x x = x) ∧
      0 < termSim TNorm.godel R_A ht hs ∧
      termSim TNorm.godel R_A (hasType_subst hσ ht) (hasType_subst hσ hs) ≠
        termSim TNorm.godel R_A ht hs := by
  let X₀ : SimpleType Unit × ℕ := (.base () ⟹ .base (), 0)
  let t : Term Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) := .app (.fvar X₀) (.const (.inl .a))
  let s : Term Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) := .app (.fvar X₀) (.const (.inl .b))
  let σ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) :=
    fun X ↦ if X = X₀ then .lam (.base ()) (.const (.inl .c)) else .fvar X
  have hσ : IsWellTypedSubst cexSig σ := fun X ↦ by
    dsimp only [σ]
    split_ifs with hX
    · subst hX; exact HasType.lam HasType.const
    · exact HasType.fvar
  have ht : HasType cexSig [] t (.base ()) :=
    HasType.app (HasType.fvar (X := X₀)) (HasType.const (c := Sum.inl CexConst.a))
  have hs : HasType cexSig [] s (.base ()) :=
    HasType.app (HasType.fvar (X := X₀)) (HasType.const (c := Sum.inl CexConst.b))
  have hwt_a : NormalTerm.WellTyped cexSig []
      (.neutral (.fvar X₀) [.neutral (.const (.inl .a)) []]) (.base ()) :=
    NormalTerm.WellTyped.neutral (τs := [.base ()]) rfl rfl
      (fun k hk ↦ by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        exact NormalTerm.WellTyped.neutral (τs := []) rfl rfl
          (fun _ hk' ↦ absurd hk' (Nat.not_lt_zero _)))
  have hwt_b : NormalTerm.WellTyped cexSig []
      (.neutral (.fvar X₀) [.neutral (.const (.inl .b)) []]) (.base ()) :=
    NormalTerm.WellTyped.neutral (τs := [.base ()]) rfl rfl
      (fun k hk ↦ by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        exact NormalTerm.WellTyped.neutral (τs := []) rfl rfl
          (fun _ hk' ↦ absurd hk' (Nat.not_lt_zero _)))
  have hnt : etaLongBetaNorm ht = .neutral (.fvar X₀) [.neutral (.const (.inl .a)) []] :=
    (etaLongBetaNorm_congr_term
      (by simp only [NormalTerm.toTerm_neutral, List.map_cons, List.map_nil,
        headAtom_toTerm_fvar, headAtom_toTerm_const, Term.apps_nil, Term.apps_cons, t])
      ht hwt_a.toTerm_hasType).trans (etaLongBetaNorm_eq_self hwt_a)
  have hns : etaLongBetaNorm hs = .neutral (.fvar X₀) [.neutral (.const (.inl .b)) []] :=
    (etaLongBetaNorm_congr_term
      (by simp only [NormalTerm.toTerm_neutral, List.map_cons, List.map_nil,
        headAtom_toTerm_fvar, headAtom_toTerm_const, Term.apps_nil, Term.apps_cons, s])
      hs hwt_b.toTerm_hasType).trans (etaLongBetaNorm_eq_self hwt_b)
  have hconst_c : HasType cexSig [.base ()] (.const (Sum.inl CexConst.c)) (.base ()) :=
    HasType.const (c := Sum.inl CexConst.c)
  have hlam_c : HasType cexSig [] (.lam (.base ()) (.const (Sum.inl CexConst.c)))
      (.base () ⟹ .base ()) :=
    HasType.lam hconst_c
  have hconst_a : HasType cexSig [] (.const (Sum.inl CexConst.a)) (.base ()) :=
    HasType.const (c := Sum.inl CexConst.a)
  have hconst_b : HasType cexSig [] (.const (Sum.inl CexConst.b)) (.base ()) :=
    HasType.const (c := Sum.inl CexConst.b)
  have heval_ca :
      etaLongBetaNorm (HasType.app hlam_c hconst_a) = .neutral (.const (.inl .c)) [] := by
    rw [etaLongBetaNorm_eq_reify]
    dsimp only [reify]
    rw [eval_app hlam_c hconst_a, eval_lam hconst_c]
    dsimp only
    let env_a :=
      SemEnv.cons (eval hconst_a (idSemEnv Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) []))
        (idSemEnv Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) [])
    have hc_eq : eval hconst_c env_a =
        eval (HasType.const : HasType cexSig [.base ()] (.const (Sum.inl CexConst.c))
          (cexSig.constType (Sum.inl CexConst.c))) env_a := by
      congr 1
    rw [hc_eq, eval_const]; rfl
  have heval_cb :
      etaLongBetaNorm (HasType.app hlam_c hconst_b) = .neutral (.const (.inl .c)) [] := by
    rw [etaLongBetaNorm_eq_reify]
    dsimp only [reify]
    rw [eval_app hlam_c hconst_b, eval_lam hconst_c]
    dsimp only
    let env_b :=
      SemEnv.cons (eval hconst_b (idSemEnv Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) []))
        (idSemEnv Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) [])
    have hc_eq : eval hconst_c env_b =
        eval (HasType.const : HasType cexSig [.base ()] (.const (Sum.inl CexConst.c))
          (cexSig.constType (Sum.inl CexConst.c))) env_b := by
      congr 1
    rw [hc_eq, eval_const]; rfl
  have htsub_eq : t.subst σ = .app (.lam (.base ()) (.const (.inl .c))) (.const (.inl .a)) := by
    simp [t, σ]
  have hssub_eq : s.subst σ = .app (.lam (.base ()) (.const (.inl .c))) (.const (.inl .b)) := by
    simp [s, σ]
  have hsub_t : etaLongBetaNorm (hasType_subst hσ ht) = .neutral (.const (.inl .c)) [] :=
    (etaLongBetaNorm_congr_term htsub_eq (hasType_subst hσ ht)
      (HasType.app hlam_c hconst_a)).trans heval_ca
  have hsub_s : etaLongBetaNorm (hasType_subst hσ hs) = .neutral (.const (.inl .c)) [] :=
    (etaLongBetaNorm_congr_term hssub_eq (hasType_subst hσ hs)
      (HasType.app hlam_c hconst_b)).trans heval_cb
  have hcnt_F : Countable (CexConst ⊕ ℕ) :=
    @instCountableSum _ _ cexConstToNat_inj.countable inferInstance
  have hcnt_V : Countable (SimpleType Unit × ℕ) :=
    @instCountableProd _ _ simpleTypeUnitToNat_inj.countable inferInstance
  have hfresh : ∀ τ : SimpleType Unit,
      Infinite { X : SimpleType Unit × ℕ // cexSig.varType X = τ } := fun τ ↦ by
    refine (Equiv.infinite_iff (α := ℕ)
      { toFun := fun n ↦ ⟨(τ, n), rfl⟩
        invFun := fun x ↦ x.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨τ', n⟩, h⟩ ↦ by cases h; rfl }).mp inferInstance
  have hinf_V : Infinite (SimpleType Unit × ℕ) :=
    @Prod.infinite_of_right _ _ ⟨.base ()⟩ inferInstance
  have hfin : { X : SimpleType Unit × ℕ | σ X ≠ .fvar X }.Finite :=
    (Set.finite_singleton X₀).subset fun X hX ↦ by
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      exact hX (by simp [σ, hne])
  refine ⟨cexSig, cexRel, σ, hσ, t, s, ht, hs, inferInstance, hcnt_F, hinf_V, hcnt_V,
    fun ⟨⟩ ↦ ⟨.inl .a, rfl⟩, hfresh, hfin, cexRel_alphabet, cexRel_similarity,
    fun x ↦ by simp [TNorm.godel_apply], ?_, ?_⟩
  · rw [termSim, hnt, hns]
    simp only [normalTermSim_neutral_neutral, List.length_singleton, ↓reduceIte, cexRel,
      List.zipWith_cons_cons, List.zipWith_nil_left, foldTNorm_cons, foldTNorm_nil, TNorm.one_left,
      TNorm.one_right]
    exact Subtype.mk_lt_mk.mpr (by norm_num)
  · rw [termSim, termSim, hsub_t, hsub_s, hnt, hns]
    simp only [normalTermSim_neutral_neutral, List.length_nil, List.length_singleton, ↓reduceIte,
      cexRel, List.zipWith_nil_left, List.zipWith_cons_cons, foldTNorm_nil, foldTNorm_cons,
      TNorm.one_left, TNorm.one_right]
    exact halfUnitInterval_ne_one.symm

end Prop1Counterexample

/-! ### Unification Equivalence, Generality Ordering, and Unification Problems -/

section UnificationDefinitions

/-- `(R, μ)`-equivalence `t₁ ≃_{R, μ} t₂` holds when `R(t₁, t₂) ≥ μ` (Section 2, line 336). -/
@[expose] noncomputable def SimEquiv [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    (μ : unitInterval) {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (ht₁ : HasType sig Γ t₁ τ₁) (ht₂ : HasType sig Γ t₂ τ₂) : Prop :=
  μ ≤ termSim T R_A ht₁ ht₂

/-- Substitution `σ` is `(R, μ)`-more general than `ϑ` on variable set `V₀`, written
`σ ≼_{R, μ}^{V₀} ϑ`, if there exists a well-typed substitution `τ` such that
`X σ τ ≃_{R, μ} X ϑ` for all `X ∈ V₀` (Section 2, line 338). -/
@[expose] noncomputable def MoreGeneral [DecidableEq B] (sig : Signature B F V) (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ : unitInterval) (V₀ : Finset V)
    (σ ϑ : Subst B F V) : Prop :=
  ∃ τ : Subst B F V, IsWellTypedSubst sig τ ∧
    ∀ X ∈ V₀,
      ∃ (h1 : HasType sig [] ((σ X).subst τ) (sig.varType X))
        (h2 : HasType sig [] (ϑ X) (sig.varType X)),
        SimEquiv T R_A μ h1 h2

/-- An `(R, μ)`-unification equation `t ≃_{R, μ}^? s` between two well-typed terms in context
`Γ` (Definition 4). -/
structure UnifEq (sig : Signature B F V) where
  /-- Enclosing typing context. -/
  ctx : List (SimpleType B)
  /-- Left-hand side term. -/
  lhs : Term B F V
  /-- Right-hand side term. -/
  rhs : Term B F V
  /-- Common simple type. -/
  ty : SimpleType B
  /-- Typing derivation for `lhs`. -/
  lhs_wt : HasType sig ctx lhs ty
  /-- Typing derivation for `rhs`. -/
  rhs_wt : HasType sig ctx rhs ty

/-- A finite `(R, μ)`-unification problem `P` is a finite list of unification equations
(Definition 4). -/
abbrev UnifProb (sig : Signature B F V) := List (UnifEq sig)

/-- Free variables occurring in a unification problem `P`. -/
@[expose] def UnifProb.fv [DecidableEq V] {sig : Signature B F V} (P : UnifProb sig) : Finset V :=
  P.foldr (fun eq acc ↦ eq.lhs.fv ∪ eq.rhs.fv ∪ acc) ∅

/-- Unification degree `R(t₁σ, s₁σ) ∧ ⋯ ∧ R(tₙσ, sₙσ)` of a well-typed substitution `σ` on a
unification problem `P` (Definition 4). -/
@[expose] noncomputable def unifDegree [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    {sig : Signature B F V} (P : UnifProb sig) {σ : Subst B F V}
    (hσ : IsWellTypedSubst sig σ) : unitInterval :=
  foldTNorm T
    (P.map fun eq ↦ termSim T R_A (hasType_subst hσ eq.lhs_wt) (hasType_subst hσ eq.rhs_wt))

/-- A well-typed substitution `σ` is an `(R, μ)`-unifier of `P` with unification degree `deg` if
`unifDegree T R_A P hσ = deg` and `μ ≤ deg` (Definition 4). -/
@[expose] noncomputable def IsUnifier [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    (μ : unitInterval) {sig : Signature B F V} (P : UnifProb sig)
    (σ : Subst B F V) (deg : unitInterval) : Prop :=
  ∃ hσ : IsWellTypedSubst sig σ, unifDegree T R_A P hσ = deg ∧ μ ≤ deg

/-- An `(R, μ)`-unifier `σ` of `P` is a most general `(R, μ)`-unifier (mgu) if
`σ ≼_{R, μ}^{fv(P)} ϑ` for every `(R, μ)`-unifier `ϑ` of `P` (Definition 4). -/
@[expose] noncomputable def IsMGU [DecidableEq B] [DecidableEq V] (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ : unitInterval) {sig : Signature B F V}
    (P : UnifProb sig) (σ : Subst B F V) : Prop :=
  (∃ deg, IsUnifier T R_A μ P σ deg) ∧
    ∀ ϑ deg', IsUnifier T R_A μ P ϑ deg' → MoreGeneral sig T R_A μ P.fv σ ϑ

end UnificationDefinitions

end TermSimilarity

end Papers.arxiv_2507_13208
