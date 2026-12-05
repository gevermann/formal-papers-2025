module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Guo, "First-Order Axiom Systems
   $\mathscr{E}_{d}$ and $\mathscr{E}_{da}$ Extending Tarski's $\mathscr{E}_{2}$ with Distance
   and Angle Function Symbols for Quantitative Euclidean Geometry", arXiv:2511.08494 (v1),
   https://arxiv.org/abs/2511.08494v1, DOI: https://doi.org/10.3390/math13213462. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.MultiSorted.Syntax

/-!
# Two-Sorted Languages, Terms, and Section 2 Definitions

This module defines the two-sorted first-order languages $L(\mathscr{E}_d)$ and
$L(\mathscr{E}_{da})$ with point and number sorts, structure extraction operations, term/variable
combinators, and Section 2 geometric definitions (Definitions 1–8), together with `@[simp]`
realization characterizations.

## Main declarations

- `Papers.arxiv_2511_08494.GeomSort`, `edLang`, `edaLang`, `edToEda`: two-sorted languages and
  canonical inclusion.
- `Papers.arxiv_2511_08494.geomDist`, `geomAdd`, `geomMul`, `geomZero`, `geomOne`, `geomLt`,
  `geomLe`, `geomAngle`: structure operations.
- `Papers.arxiv_2511_08494.betweenFml` .. `rightAngleFml` and
  `geomBetween` .. `geomRightAngle`: syntactic and semantic Section 2 Definitions 1–8.
-/

@[expose] public section

namespace Papers.arxiv_2511_08494

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

/-- Two sorts of `L(E_d)` and `L(E_{da})`: points and numbers. -/
inductive GeomSort : Type
  | point
  | num
  deriving DecidableEq

/-- Function symbols of `L(E_d) = L(d; =, +, ·, <, 0, 1)`. -/
inductive EdFunc : (n : ℕ) → (Fin n → GeomSort) → GeomSort → Type
  | d : EdFunc 2 ![.point, .point] .num
  | zero : EdFunc 0 Fin.elim0 .num
  | one : EdFunc 0 Fin.elim0 .num
  | add : EdFunc 2 ![.num, .num] .num
  | mul : EdFunc 2 ![.num, .num] .num

/-- Relation symbols of `L(E_d)` and `L(E_{da})`: numerical order `<` (equality is logical). -/
inductive EdRel : (n : ℕ) → (Fin n → GeomSort) → Type
  | lt : EdRel 2 ![.num, .num]

/-- The two-sorted first-order language `L(E_d) = L(d; =, +, ·, <, 0, 1)`. -/
abbrev edLang : MSLanguage GeomSort where
  Functions := EdFunc
  Relations := EdRel

/-- Function symbols of `L(E_{da}) = L(d, a; =, +, ·, <, 0, 1)`. -/
inductive EdaFunc : (n : ℕ) → (Fin n → GeomSort) → GeomSort → Type
  | d : EdaFunc 2 ![.point, .point] .num
  | a : EdaFunc 3 ![.point, .point, .point] .num
  | zero : EdaFunc 0 Fin.elim0 .num
  | one : EdaFunc 0 Fin.elim0 .num
  | add : EdaFunc 2 ![.num, .num] .num
  | mul : EdaFunc 2 ![.num, .num] .num

/-- The two-sorted first-order language `L(E_{da}) = L(d, a; =, +, ·, <, 0, 1)`. -/
abbrev edaLang : MSLanguage GeomSort where
  Functions := EdaFunc
  Relations := EdRel

/-- Canonical inclusion morphism from `edLang` into `edaLang`. -/
def edToEda : edLang →ᴸ edaLang where
  onFunction
    | .d => .d
    | .zero => .zero
    | .one => .one
    | .add => .add
    | .mul => .mul
  onRelation | .lt => .lt

/-- Bound variable `0` as a term. -/
abbrev bv0 {α : GeomSort → Type*} {Γ : List GeomSort} {s : GeomSort} :
    edLang.MSTerm (fun t ↦ α t ⊕ BVar (s :: Γ) t) s :=
  .var (.inr .zero)

/-- Bound variable `1` as a term. -/
abbrev bv1 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s : GeomSort} :
    edLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s :: Γ) t) s :=
  .var (.inr (.succ .zero))

/-- Bound variable `2` as a term. -/
abbrev bv2 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s₁ s : GeomSort} :
    edLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s₁ :: s :: Γ) t) s :=
  .var (.inr (.succ (.succ .zero)))

/-- Bound variable `3` as a term. -/
abbrev bv3 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s₁ s₂ s : GeomSort} :
    edLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s₁ :: s₂ :: s :: Γ) t) s :=
  .var (.inr (.succ (.succ (.succ .zero))))

/-- Bound variable `4` as a term. -/
abbrev bv4 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s₁ s₂ s₃ s : GeomSort} :
    edLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s₁ :: s₂ :: s₃ :: s :: Γ) t) s :=
  .var (.inr (.succ (.succ (.succ (.succ .zero)))))

/-- Bound variable `5` as a term. -/
abbrev bv5 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s₁ s₂ s₃ s₄ s : GeomSort} :
    edLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s₁ :: s₂ :: s₃ :: s₄ :: s :: Γ) t) s :=
  .var (.inr (.succ (.succ (.succ (.succ (.succ .zero))))))

/-- Bound variable `6` as a term. -/
abbrev bv6 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s₁ s₂ s₃ s₄ s₅ s : GeomSort} :
    edLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s₁ :: s₂ :: s₃ :: s₄ :: s₅ :: s :: Γ) t) s :=
  .var (.inr (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

/-- Bound variable `7` as a term. -/
abbrev bv7 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s₁ s₂ s₃ s₄ s₅ s₆ s : GeomSort} :
    edLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s₁ :: s₂ :: s₃ :: s₄ :: s₅ :: s₆ :: s :: Γ) t) s :=
  .var (.inr (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

/-- Canonical 2-element sort-dependent vector. -/
abbrev vec2 {β : GeomSort → Type*} {s₀ s₁ : GeomSort} (x₀ : β s₀) (x₁ : β s₁) :
    ∀ i : Fin 2, β (![s₀, s₁] i)
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁

/-- Canonical 3-element sort-dependent vector. -/
abbrev vec3 {β : GeomSort → Type*} {s₀ s₁ s₂ : GeomSort}
    (x₀ : β s₀) (x₁ : β s₁) (x₂ : β s₂) :
    ∀ i : Fin 3, β (![s₀, s₁, s₂] i)
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂

end Papers.arxiv_2511_08494

public section

namespace Papers.arxiv_2511_08494

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

section StructureOps

lemma vec2_eq_iff {β : GeomSort → Type*} {s₀ s₁ : GeomSort}
    (f g : ∀ i : Fin 2, β (![s₀, s₁] i)) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  funext i
  rcases i with ⟨_ | _ | _, hi⟩
  · exact h0
  · exact h1
  · omega

lemma vec3_eq_iff {β : GeomSort → Type*} {s₀ s₁ s₂ : GeomSort}
    (f g : ∀ i : Fin 3, β (![s₀, s₁, s₂] i)) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  funext i
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

/-- Extracts the distance operation of an `edLang`-structure. -/
def geomDist {M : GeomSort → Type*} [edLang.MSStructure M] (p q : M .point) : M .num :=
  MSStructure.funMap (L := edLang) EdFunc.d (vec2 p q)

/-- Unfolding lemma for `geomDist`. -/
lemma geomDist_def {M : GeomSort → Type*} [edLang.MSStructure M] (p q : M .point) :
    geomDist p q = MSStructure.funMap (L := edLang) EdFunc.d (vec2 p q) := rfl

/-- Extracts addition on numbers in an `edLang`-structure. -/
def geomAdd {M : GeomSort → Type*} [edLang.MSStructure M] (x y : M .num) : M .num :=
  MSStructure.funMap (L := edLang) EdFunc.add (vec2 x y)

/-- Unfolding lemma for `geomAdd`. -/
lemma geomAdd_def {M : GeomSort → Type*} [edLang.MSStructure M] (x y : M .num) :
    geomAdd x y = MSStructure.funMap (L := edLang) EdFunc.add (vec2 x y) := rfl

/-- Extracts multiplication on numbers in an `edLang`-structure. -/
def geomMul {M : GeomSort → Type*} [edLang.MSStructure M] (x y : M .num) : M .num :=
  MSStructure.funMap (L := edLang) EdFunc.mul (vec2 x y)

/-- Unfolding lemma for `geomMul`. -/
lemma geomMul_def {M : GeomSort → Type*} [edLang.MSStructure M] (x y : M .num) :
    geomMul x y = MSStructure.funMap (L := edLang) EdFunc.mul (vec2 x y) := rfl

/-- Extracts `0` on numbers in an `edLang`-structure. -/
def geomZero {M : GeomSort → Type*} [edLang.MSStructure M] : M .num :=
  MSStructure.funMap (L := edLang) EdFunc.zero (fun i ↦ i.elim0)

/-- Unfolding lemma for `geomZero`. -/
lemma geomZero_def {M : GeomSort → Type*} [edLang.MSStructure M] :
    geomZero (M := M) = MSStructure.funMap (L := edLang) EdFunc.zero (fun i ↦ i.elim0) := rfl

/-- Extracts `1` on numbers in an `edLang`-structure. -/
def geomOne {M : GeomSort → Type*} [edLang.MSStructure M] : M .num :=
  MSStructure.funMap (L := edLang) EdFunc.one (fun i ↦ i.elim0)

/-- Unfolding lemma for `geomOne`. -/
lemma geomOne_def {M : GeomSort → Type*} [edLang.MSStructure M] :
    geomOne (M := M) = MSStructure.funMap (L := edLang) EdFunc.one (fun i ↦ i.elim0) := rfl

/-- Extracts `<` on numbers in an `edLang`-structure. -/
def geomLt {M : GeomSort → Type*} [edLang.MSStructure M] (x y : M .num) : Prop :=
  vec2 x y ∈ MSStructure.relMap (L := edLang) EdRel.lt

/-- Unfolding characterization of `geomLt`. -/
lemma geomLt_iff {M : GeomSort → Type*} [edLang.MSStructure M] (x y : M .num) :
    geomLt x y ↔ vec2 x y ∈ MSStructure.relMap (L := edLang) EdRel.lt := Iff.rfl

/-- Extracts `≤` on numbers as `x < y ∨ x = y`. -/
def geomLe {M : GeomSort → Type*} [edLang.MSStructure M] (x y : M .num) : Prop :=
  geomLt x y ∨ x = y

/-- Unfolding characterization of `geomLe`. -/
lemma geomLe_iff {M : GeomSort → Type*} [edLang.MSStructure M] (x y : M .num) :
    geomLe x y ↔ geomLt x y ∨ x = y := Iff.rfl

/-- Extracts the angle function `a(p, v, q)` of an `edaLang`-structure. -/
def geomAngle {M : GeomSort → Type*} [edaLang.MSStructure M]
    (p v q : M .point) : M .num :=
  MSStructure.funMap (L := edaLang) EdaFunc.a (vec3 p v q)

/-- Unfolding lemma for `geomAngle`. -/
lemma geomAngle_def {M : GeomSort → Type*} [edaLang.MSStructure M] (p v q : M .point) :
    geomAngle p v q = MSStructure.funMap (L := edaLang) EdaFunc.a (vec3 p v q) := rfl

/-- Embeds a natural number `n` into `M .num` using `0`, `1`, and `+`. -/
def geomNat {M : GeomSort → Type*} [edLang.MSStructure M] : ℕ → M .num
  | 0 => geomZero
  | 1 => geomOne
  | n + 2 => geomAdd (geomNat (n + 1)) geomOne

lemma geomNat_zero {M : GeomSort → Type*} [edLang.MSStructure M] :
    geomNat (M := M) 0 = geomZero := rfl

lemma geomNat_one {M : GeomSort → Type*} [edLang.MSStructure M] :
    geomNat (M := M) 1 = geomOne := rfl

lemma geomNat_add_two {M : GeomSort → Type*} [edLang.MSStructure M] (n : ℕ) :
    geomNat (M := M) (n + 2) = geomAdd (geomNat (n + 1)) geomOne := rfl

end StructureOps

section TermBuilders

variable {α : GeomSort → Type*} {Γ : List GeomSort}

/-- Distance term `d(t₁, t₂)` in `edLang`. -/
def dTerm (t₁ t₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num :=
  .func EdFunc.d (vec2 t₁ t₂)

/-- Addition term `t₁ + t₂` in `edLang`. -/
def addTerm (t₁ t₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num) :
    edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num :=
  .func EdFunc.add (vec2 t₁ t₂)

/-- Multiplication term `t₁ · t₂` in `edLang`. -/
def mulTerm (t₁ t₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num) :
    edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num :=
  .func EdFunc.mul (vec2 t₁ t₂)

/-- Zero constant term `0` in `edLang`. -/
def zeroTerm : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num :=
  .func EdFunc.zero (fun i ↦ i.elim0)

/-- Unit constant term `1` in `edLang`. -/
def oneTerm : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num :=
  .func EdFunc.one (fun i ↦ i.elim0)

/-- Numeral term `1 + ... + 1` in `edLang`. -/
def natTerm : ℕ → edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num
  | 0 => zeroTerm
  | 1 => oneTerm
  | n + 2 => addTerm (natTerm (n + 1)) oneTerm

/-- Strict inequality formula `t₁ < t₂` in `edLang`. -/
def ltFml (t₁ t₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num) :
    edLang.MSBoundedFormula α Γ :=
  .rel EdRel.lt (vec2 t₁ t₂)

/-- Weak inequality abbreviation `t₁ ≤ t₂ := t₁ < t₂ ∨ t₁ = t₂`. -/
def leFml (t₁ t₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num) :
    edLang.MSBoundedFormula α Γ :=
  ltFml t₁ t₂ ⊔ .equal t₁ t₂

/-- Angle measure term `a(t₁, t₂, t₃)` in `edaLang`. -/
def aTerm (t₁ t₂ t₃ : edaLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edaLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num :=
  .func EdaFunc.a (vec3 t₁ t₂ t₃)

/-- Bound variable `0` as an `edaLang` term. -/
abbrev abv0 {α : GeomSort → Type*} {Γ : List GeomSort} {s : GeomSort} :
    edaLang.MSTerm (fun t ↦ α t ⊕ BVar (s :: Γ) t) s :=
  .var (.inr .zero)

/-- Bound variable `1` as an `edaLang` term. -/
abbrev abv1 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s : GeomSort} :
    edaLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s :: Γ) t) s :=
  .var (.inr (.succ .zero))

/-- Bound variable `2` as an `edaLang` term. -/
abbrev abv2 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s₁ s : GeomSort} :
    edaLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s₁ :: s :: Γ) t) s :=
  .var (.inr (.succ (.succ .zero)))

/-- Bound variable `3` as an `edaLang` term. -/
abbrev abv3 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s₁ s₂ s : GeomSort} :
    edaLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s₁ :: s₂ :: s :: Γ) t) s :=
  .var (.inr (.succ (.succ (.succ .zero))))

/-- Bound variable `4` as an `edaLang` term. -/
abbrev abv4 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s₁ s₂ s₃ s : GeomSort} :
    edaLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s₁ :: s₂ :: s₃ :: s :: Γ) t) s :=
  .var (.inr (.succ (.succ (.succ (.succ .zero)))))

/-- Bound variable `5` as an `edaLang` term. -/
abbrev abv5 {α : GeomSort → Type*} {Γ : List GeomSort} {s₀ s₁ s₂ s₃ s₄ s : GeomSort} :
    edaLang.MSTerm (fun t ↦ α t ⊕ BVar (s₀ :: s₁ :: s₂ :: s₃ :: s₄ :: s :: Γ) t) s :=
  .var (.inr (.succ (.succ (.succ (.succ (.succ .zero))))))

/-- Universal closure over a list of sorts `Γ`. -/
def allList : ∀ (Γ : List GeomSort),
    edLang.MSBoundedFormula α Γ → edLang.MSFormula α
  | [], φ => φ
  | s :: Γ, φ => allList Γ (.all s φ)

@[simp] lemma realize_dTerm {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (t₁ t₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (dTerm t₁ t₂).realize (fun s ↦ Sum.elim (v s) (@xs s)) =
      geomDist (t₁.realize (fun s ↦ Sum.elim (v s) (@xs s)))
        (t₂.realize (fun s ↦ Sum.elim (v s) (@xs s))) := by
  rw [dTerm, MSTerm.realize_func, geomDist]
  congr 1; exact (vec2_eq_iff _ _).mpr ⟨rfl, rfl⟩

@[simp] lemma realize_addTerm {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (t₁ t₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num) :
    (addTerm t₁ t₂).realize (fun s ↦ Sum.elim (v s) (@xs s)) =
      geomAdd (t₁.realize (fun s ↦ Sum.elim (v s) (@xs s)))
        (t₂.realize (fun s ↦ Sum.elim (v s) (@xs s))) := by
  rw [addTerm, MSTerm.realize_func, geomAdd]
  congr 1; exact (vec2_eq_iff _ _).mpr ⟨rfl, rfl⟩

@[simp] lemma realize_mulTerm {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (t₁ t₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num) :
    (mulTerm t₁ t₂).realize (fun s ↦ Sum.elim (v s) (@xs s)) =
      geomMul (t₁.realize (fun s ↦ Sum.elim (v s) (@xs s)))
        (t₂.realize (fun s ↦ Sum.elim (v s) (@xs s))) := by
  rw [mulTerm, MSTerm.realize_func, geomMul]
  congr 1; exact (vec2_eq_iff _ _).mpr ⟨rfl, rfl⟩

@[simp] lemma realize_zeroTerm {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s} :
    (zeroTerm (α := α) (Γ := Γ)).realize (fun s ↦ Sum.elim (v s) (@xs s)) =
      geomZero (M := M) := by
  rw [zeroTerm, MSTerm.realize_func, geomZero]
  congr 1; funext i; exact i.elim0

@[simp] lemma realize_oneTerm {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s} :
    (oneTerm (α := α) (Γ := Γ)).realize (fun s ↦ Sum.elim (v s) (@xs s)) =
      geomOne (M := M) := by
  rw [oneTerm, MSTerm.realize_func, geomOne]
  congr 1; funext i; exact i.elim0

@[simp] lemma realize_natTerm {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s} (n : ℕ) :
    (natTerm (α := α) (Γ := Γ) n).realize (fun s ↦ Sum.elim (v s) (@xs s)) =
      geomNat (M := M) n := by
  match n with
  | 0 => exact realize_zeroTerm
  | 1 => exact realize_oneTerm
  | k + 2 => simp [natTerm, geomNat, realize_natTerm (k + 1)]

@[simp] lemma realize_ltFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (t₁ t₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num) :
    (ltFml t₁ t₂).Realize v xs ↔
      geomLt (t₁.realize (fun s ↦ Sum.elim (v s) (@xs s)))
        (t₂.realize (fun s ↦ Sum.elim (v s) (@xs s))) := by
  rw [ltFml, MSBoundedFormula.realize_rel, geomLt]
  refine iff_of_eq (congrArg (· ∈ _) ((vec2_eq_iff _ _).mpr ⟨rfl, rfl⟩))

@[simp] lemma realize_leFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (t₁ t₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .num) :
    (leFml t₁ t₂).Realize v xs ↔
      geomLe (t₁.realize (fun s ↦ Sum.elim (v s) (@xs s)))
        (t₂.realize (fun s ↦ Sum.elim (v s) (@xs s))) := by
  simp [leFml, geomLe]

@[simp] lemma realize_aTerm {M : GeomSort → Type*} [edaLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (t₁ t₂ t₃ : edaLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (aTerm t₁ t₂ t₃).realize (fun s ↦ Sum.elim (v s) (@xs s)) =
      geomAngle (t₁.realize (fun s ↦ Sum.elim (v s) (@xs s)))
        (t₂.realize (fun s ↦ Sum.elim (v s) (@xs s)))
        (t₃.realize (fun s ↦ Sum.elim (v s) (@xs s))) := by
  rw [aTerm, MSTerm.realize_func, geomAngle]
  congr 1; exact (vec3_eq_iff _ _).mpr ⟨rfl, rfl, rfl⟩

lemma realize_allList {M : GeomSort → Type*} [edLang.MSStructure M] {v : ∀ s, α s → M s} :
    ∀ {Γ : List GeomSort} (φ : edLang.MSBoundedFormula α Γ),
      MSBoundedFormula.Realize (allList Γ φ) v BVar.elimNil ↔
        ∀ xs : ∀ ⦃s⦄, BVar Γ s → M s, φ.Realize v xs
  | [], φ => ⟨fun h xs ↦ BVar.eq_elimNil xs ▸ h, fun h ↦ h BVar.elimNil⟩
  | s :: Γ, φ => by
    simp only [allList, realize_allList (Γ := Γ) (.all s φ), MSBoundedFormula.realize_all]
    refine ⟨fun h xs ↦ ?_, fun h xs a ↦ h (BVar.cons a xs)⟩
    have hcons : BVar.cons (xs .zero) (fun ⦃t⦄ (u : BVar Γ t) ↦ xs (.succ u)) = xs := by
      funext t u; cases u <;> rfl
    simpa [hcons] using h (fun ⦃t⦄ u ↦ xs (.succ u)) (xs .zero)

lemma realize_map_succ {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {s₀ s : GeomSort} {a : M s₀} {xs : ∀ ⦃t⦄, BVar Γ t → M t}
    (t : edLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    t.realize (fun r x ↦ Sum.elim (v r) (fun u ↦ BVar.cons a xs u) (Sum.map id BVar.succ x)) =
      t.realize (fun r ↦ Sum.elim (v r) (@xs r)) := by
  congr 1; funext r x; cases x <;> rfl

lemma realize_map_succ₂ {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {s₀ s₁ s : GeomSort} {a₀ : M s₀} {a₁ : M s₁}
    {xs : ∀ ⦃t⦄, BVar Γ t → M t}
    (t : edLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    t.realize
        (fun r x ↦ Sum.elim (v r) (fun u ↦ BVar.cons a₀ (BVar.cons a₁ xs) u)
          (Sum.map id (fun u ↦ BVar.succ (BVar.succ u)) x)) =
      t.realize (fun r ↦ Sum.elim (v r) (@xs r)) := by
  congr 1; funext r x; cases x <;> rfl

lemma realize_map_succ₃ {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {s₀ s₁ s₂ s : GeomSort} {a₀ : M s₀} {a₁ : M s₁} {a₂ : M s₂}
    {xs : ∀ ⦃t⦄, BVar Γ t → M t}
    (t : edLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    t.realize
        (fun r x ↦ Sum.elim (v r) (fun u ↦ BVar.cons a₀ (BVar.cons a₁ (BVar.cons a₂ xs)) u)
          (Sum.map id (fun u ↦ BVar.succ (BVar.succ (BVar.succ u))) x)) =
      t.realize (fun r ↦ Sum.elim (v r) (@xs r)) := by
  congr 1; funext r x; cases x <;> rfl

lemma realize_map_succ₄ {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {s₀ s₁ s₂ s₃ s : GeomSort}
    {a₀ : M s₀} {a₁ : M s₁} {a₂ : M s₂} {a₃ : M s₃}
    {xs : ∀ ⦃t⦄, BVar Γ t → M t}
    (t : edLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    t.realize
        (fun r x ↦ Sum.elim (v r)
          (fun u ↦ BVar.cons a₀ (BVar.cons a₁ (BVar.cons a₂ (BVar.cons a₃ xs))) u)
          (Sum.map id (fun u ↦ BVar.succ (BVar.succ (BVar.succ (BVar.succ u)))) x)) =
      t.realize (fun r ↦ Sum.elim (v r) (@xs r)) := by
  congr 1; funext r x; cases x <;> rfl

end TermBuilders

section Section2Definitions

variable {α : GeomSort → Type*} {Γ : List GeomSort}

/-- Definition 1 (`def:Between`): `B(a, b, c) := d(a, c) = d(a, b) + d(b, c)`. -/
def betweenFml (a b c : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSBoundedFormula α Γ :=
  .equal (dTerm a c) (addTerm (dTerm a b) (dTerm b c))

/-- Definition 2 (`def:Collinear`): `L(a, b, c) := B(a, b, c) ∨ B(b, c, a) ∨ B(c, a, b)`. -/
def collinearFml (a b c : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSBoundedFormula α Γ :=
  betweenFml a b c ⊔ (betweenFml b c a ⊔ betweenFml c a b)

/-- Definition 3 (`def:TriAngle-congruence`): `△abc ≡ △a'b'c'`. -/
def triCongFml (a b c a' b' c' : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSBoundedFormula α Γ :=
  .equal (dTerm a b) (dTerm a' b') ⊓
    (.equal (dTerm b c) (dTerm b' c') ⊓ .equal (dTerm c a) (dTerm c' a'))

/-- Definition 4 (`def:Similar-triangles`): `△abc ∼ △a'b'c'`. -/
def triSimFml (a b c a' b' c' : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSBoundedFormula α Γ :=
  let s (t : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :=
    t.relabel fun _ x ↦ x.map id .succ
  .ex .num
    ((∼(.equal bv0 zeroTerm)) ⊓
      (.equal (dTerm (s a) (s b)) (mulTerm bv0 (dTerm (s a') (s b'))) ⊓
        (.equal (dTerm (s b) (s c)) (mulTerm bv0 (dTerm (s b') (s c'))) ⊓
          .equal (dTerm (s c) (s a)) (mulTerm bv0 (dTerm (s c') (s a'))))))

/-- Definition 5 (`def:Angle-congruence`): `∠pvq ≡ ∠p'v'q'` by docking congruent triangles. -/
def angleCongFml (p v q p' v' q' : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSBoundedFormula α Γ :=
  let l₂ (t : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :=
    t.relabel fun _ x ↦ x.map id (fun u ↦ u.succ.succ)
  .ex .point (.ex .point
    (triCongFml bv1 (l₂ v') bv0 (l₂ p) (l₂ v) (l₂ q) ⊓
      ((betweenFml (l₂ v') bv1 (l₂ p') ⊔ betweenFml (l₂ v') (l₂ p') bv1) ⊓
        (betweenFml (l₂ v') bv0 (l₂ q') ⊔ betweenFml (l₂ v') (l₂ q') bv0))))

/-- Definition 6 (`def:Sum-angles`), common-vertex case: `∠pvq ≡ ∠pvt +̃ ∠tvq`. -/
def angleAddCommonFml (p v q t : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSBoundedFormula α Γ :=
  let l₂ (w : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :=
    w.relabel fun _ x ↦ x.map id (fun u ↦ u.succ.succ)
  ((∼(betweenFml p v q)) ⊓
    .ex .point (.ex .point
      (betweenFml bv1 (l₂ t) bv0 ⊓
        ((betweenFml (l₂ v) bv1 (l₂ p) ⊔ betweenFml (l₂ v) (l₂ p) bv1) ⊓
          (betweenFml (l₂ v) bv0 (l₂ q) ⊔ betweenFml (l₂ v) (l₂ q) bv0))))) ⊔
  (betweenFml p v q ⊓ ((∼(.equal p v)) ⊓ ((∼(.equal q v)) ⊓ (∼(.equal t v)))))

/-- Definition 6 (`def:Sum-angles`), general-vertex case: `∠u₁au₂ ≡ ∠p₁bp₂ +̃ ∠q₁cq₂`. -/
def angleAddFml (u₁ a u₂ p₁ b p₂ q₁ c q₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSBoundedFormula α Γ :=
  let l₄ (w : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :=
    w.relabel fun _ x ↦ x.map id (fun u ↦ u.succ.succ.succ.succ)
  .ex .point (.ex .point (.ex .point (.ex .point
    (angleCongFml (l₄ p₁) (l₄ b) (l₄ p₂) bv3 bv2 bv0 ⊓
      (angleCongFml (l₄ q₁) (l₄ c) (l₄ q₂) bv0 bv2 bv1 ⊓
        (angleCongFml (l₄ u₁) (l₄ a) (l₄ u₂) bv3 bv2 bv1 ⊓
          angleAddCommonFml bv3 bv2 bv1 bv0))))))

/-- Definition 7 (`def:Angles-comparison`): `∠p₁bp₂ ≤̃ ∠u₁au₂`. -/
def angleLeFml (p₁ b p₂ u₁ a u₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSBoundedFormula α Γ :=
  let l₃ (w : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :=
    w.relabel fun _ x ↦ x.map id (fun u ↦ u.succ.succ.succ)
  .ex .point (.ex .point (.ex .point
    (angleAddFml (l₃ u₁) (l₃ a) (l₃ u₂) (l₃ p₁) (l₃ b) (l₃ p₂) bv2 bv1 bv0)))

/-- Definition 7 (`def:Angles-comparison`): strict angle inequality `∠p₁bp₂ <̃ ∠u₁au₂`. -/
def angleLtFml (p₁ b p₂ u₁ a u₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSBoundedFormula α Γ :=
  angleLeFml p₁ b p₂ u₁ a u₂ ⊓ (∼(angleCongFml p₁ b p₂ u₁ a u₂))

/-- Definition 8 (`def:Perpendicular`): right angle predicate `R(a, b, c)`. -/
def rightAngleFml (a b c : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    edLang.MSBoundedFormula α Γ :=
  let l₁ (w : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :=
    w.relabel fun _ x ↦ x.map id .succ
  (∼(.equal a b)) ⊓ ((∼(.equal a c)) ⊓ ((∼(.equal b c)) ⊓
    .ex .point
      (betweenFml (l₁ a) (l₁ b) bv0 ⊓
        (.equal (dTerm (l₁ b) (l₁ a)) (dTerm (l₁ b) bv0) ⊓
          .equal (dTerm (l₁ c) (l₁ a)) (dTerm (l₁ c) bv0)))))

section SemanticSection2

variable {M : GeomSort → Type*} [edLang.MSStructure M]

/-- Semantic betweenness `B(a, b, c) := d(a, c) = d(a, b) + d(b, c)` (Def. 1). -/
def geomBetween (a b c : M .point) : Prop :=
  geomDist a c = geomAdd (geomDist a b) (geomDist b c)

lemma geomBetween_iff (a b c : M .point) :
    geomBetween a b c ↔ geomDist a c = geomAdd (geomDist a b) (geomDist b c) := Iff.rfl

/-- Semantic collinearity `L(a, b, c)` (Def. 2). -/
def geomCollinear (a b c : M .point) : Prop :=
  geomBetween a b c ∨ geomBetween b c a ∨ geomBetween c a b

lemma geomCollinear_iff (a b c : M .point) :
    geomCollinear a b c ↔ geomBetween a b c ∨ geomBetween b c a ∨ geomBetween c a b := Iff.rfl

/-- Semantic triangle congruence `△abc ≡ △a'b'c'` (Def. 3). -/
def geomTriCong (a b c a' b' c' : M .point) : Prop :=
  geomDist a b = geomDist a' b' ∧ geomDist b c = geomDist b' c' ∧ geomDist c a = geomDist c' a'

lemma geomTriCong_iff (a b c a' b' c' : M .point) :
    geomTriCong a b c a' b' c' ↔
      geomDist a b = geomDist a' b' ∧ geomDist b c = geomDist b' c' ∧
        geomDist c a = geomDist c' a' := Iff.rfl

/-- Semantic triangle similarity `△abc ∼ △a'b'c'` (Def. 4). -/
def geomTriSim (a b c a' b' c' : M .point) : Prop :=
  ∃ k : M .num, k ≠ geomZero ∧
    geomDist a b = geomMul k (geomDist a' b') ∧
    geomDist b c = geomMul k (geomDist b' c') ∧
    geomDist c a = geomMul k (geomDist c' a')

lemma geomTriSim_iff (a b c a' b' c' : M .point) :
    geomTriSim a b c a' b' c' ↔
      ∃ k : M .num, k ≠ geomZero ∧
        geomDist a b = geomMul k (geomDist a' b') ∧
        geomDist b c = geomMul k (geomDist b' c') ∧
        geomDist c a = geomMul k (geomDist c' a') := Iff.rfl

/-- Semantic angle congruence `∠pvq ≡ ∠p'v'q'` (Def. 5). -/
def geomAngleCong (p v q p' v' q' : M .point) : Prop :=
  ∃ p'' q'' : M .point,
    geomTriCong p'' v' q'' p v q ∧
    (geomBetween v' p'' p' ∨ geomBetween v' p' p'') ∧
    (geomBetween v' q'' q' ∨ geomBetween v' q' q'')

lemma geomAngleCong_iff (p v q p' v' q' : M .point) :
    geomAngleCong p v q p' v' q' ↔
      ∃ p'' q'' : M .point,
        geomTriCong p'' v' q'' p v q ∧
        (geomBetween v' p'' p' ∨ geomBetween v' p' p'') ∧
        (geomBetween v' q'' q' ∨ geomBetween v' q' q'') := Iff.rfl

/-- Semantic common-vertex angle addition `∠pvq ≡ ∠pvt +̃ ∠tvq` (Def. 6). -/
def geomAngleAddCommon (p v q t : M .point) : Prop :=
  (¬ geomBetween p v q ∧
    ∃ a b : M .point, geomBetween a t b ∧
      (geomBetween v a p ∨ geomBetween v p a) ∧
      (geomBetween v b q ∨ geomBetween v q b)) ∨
  (geomBetween p v q ∧ p ≠ v ∧ q ≠ v ∧ t ≠ v)

lemma geomAngleAddCommon_iff (p v q t : M .point) :
    geomAngleAddCommon p v q t ↔
      (¬ geomBetween p v q ∧
        ∃ a b : M .point, geomBetween a t b ∧
          (geomBetween v a p ∨ geomBetween v p a) ∧
          (geomBetween v b q ∨ geomBetween v q b)) ∨
      (geomBetween p v q ∧ p ≠ v ∧ q ≠ v ∧ t ≠ v) := Iff.rfl

/-- Semantic general-vertex angle addition `∠u₁au₂ ≡ ∠p₁bp₂ +̃ ∠q₁cq₂` (Def. 6). -/
def geomAngleAdd (u₁ a u₂ p₁ b p₂ q₁ c q₂ : M .point) : Prop :=
  ∃ p v q t : M .point,
    geomAngleCong p₁ b p₂ p v t ∧ geomAngleCong q₁ c q₂ t v q ∧
      geomAngleCong u₁ a u₂ p v q ∧ geomAngleAddCommon p v q t

lemma geomAngleAdd_iff (u₁ a u₂ p₁ b p₂ q₁ c q₂ : M .point) :
    geomAngleAdd u₁ a u₂ p₁ b p₂ q₁ c q₂ ↔
      ∃ p v q t : M .point,
        geomAngleCong p₁ b p₂ p v t ∧ geomAngleCong q₁ c q₂ t v q ∧
          geomAngleCong u₁ a u₂ p v q ∧ geomAngleAddCommon p v q t := Iff.rfl

/-- Semantic angle comparison `∠p₁bp₂ ≤̃ ∠u₁au₂` (Def. 7). -/
def geomAngleLe (p₁ b p₂ u₁ a u₂ : M .point) : Prop :=
  ∃ q₁ c q₂ : M .point, geomAngleAdd u₁ a u₂ p₁ b p₂ q₁ c q₂

lemma geomAngleLe_iff (p₁ b p₂ u₁ a u₂ : M .point) :
    geomAngleLe p₁ b p₂ u₁ a u₂ ↔
      ∃ q₁ c q₂ : M .point, geomAngleAdd u₁ a u₂ p₁ b p₂ q₁ c q₂ := Iff.rfl

/-- Semantic strict angle comparison `∠p₁bp₂ <̃ ∠u₁au₂` (Def. 7). -/
def geomAngleLt (p₁ b p₂ u₁ a u₂ : M .point) : Prop :=
  geomAngleLe p₁ b p₂ u₁ a u₂ ∧ ¬ geomAngleCong p₁ b p₂ u₁ a u₂

lemma geomAngleLt_iff (p₁ b p₂ u₁ a u₂ : M .point) :
    geomAngleLt p₁ b p₂ u₁ a u₂ ↔
      geomAngleLe p₁ b p₂ u₁ a u₂ ∧ ¬ geomAngleCong p₁ b p₂ u₁ a u₂ := Iff.rfl

/-- Semantic right-angle predicate `R(a, b, c)` (Def. 8). -/
def geomRightAngle (a b c : M .point) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ a' : M .point, geomBetween a b a' ∧ geomDist b a = geomDist b a' ∧
      geomDist c a = geomDist c a'

lemma geomRightAngle_iff (a b c : M .point) :
    geomRightAngle a b c ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∃ a' : M .point, geomBetween a b a' ∧ geomDist b a = geomDist b a' ∧
          geomDist c a = geomDist c a' := Iff.rfl

end SemanticSection2

@[simp] lemma realize_betweenFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (a b c : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (betweenFml a b c).Realize v xs ↔
      let e := fun s ↦ Sum.elim (v s) (@xs s)
      geomBetween (a.realize e) (b.realize e) (c.realize e) := by
  simp [betweenFml, geomBetween]

@[simp] lemma realize_collinearFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (a b c : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (collinearFml a b c).Realize v xs ↔
      let e := fun s ↦ Sum.elim (v s) (@xs s)
      geomCollinear (a.realize e) (b.realize e) (c.realize e) := by
  simp [collinearFml, geomCollinear]

@[simp] lemma realize_triCongFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (a b c a' b' c' : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (triCongFml a b c a' b' c').Realize v xs ↔
      let e := fun s ↦ Sum.elim (v s) (@xs s)
      geomTriCong (a.realize e) (b.realize e) (c.realize e)
        (a'.realize e) (b'.realize e) (c'.realize e) := by
  simp [triCongFml, geomTriCong]

@[simp] lemma realize_triSimFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (a b c a' b' c' : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (triSimFml a b c a' b' c').Realize v xs ↔
      let e := fun s ↦ Sum.elim (v s) (@xs s)
      geomTriSim (a.realize e) (b.realize e) (c.realize e)
        (a'.realize e) (b'.realize e) (c'.realize e) := by
  simp [triSimFml, geomTriSim, realize_map_succ]

@[simp] lemma realize_angleCongFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (p v₀ q p' v' q' : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (angleCongFml p v₀ q p' v' q').Realize v xs ↔
      let e := fun s ↦ Sum.elim (v s) (@xs s)
      geomAngleCong (p.realize e) (v₀.realize e) (q.realize e)
        (p'.realize e) (v'.realize e) (q'.realize e) := by
  simp [angleCongFml, geomAngleCong, realize_map_succ₂]

@[simp] lemma realize_angleAddCommonFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (p v₀ q t : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (angleAddCommonFml p v₀ q t).Realize v xs ↔
      let e := fun s ↦ Sum.elim (v s) (@xs s)
      geomAngleAddCommon (p.realize e) (v₀.realize e) (q.realize e) (t.realize e) := by
  simp [angleAddCommonFml, geomAngleAddCommon, realize_map_succ₂]

@[simp] lemma realize_angleAddFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (u₁ a u₂ p₁ b p₂ q₁ c q₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (angleAddFml u₁ a u₂ p₁ b p₂ q₁ c q₂).Realize v xs ↔
      let e := fun s ↦ Sum.elim (v s) (@xs s)
      geomAngleAdd (u₁.realize e) (a.realize e) (u₂.realize e)
        (p₁.realize e) (b.realize e) (p₂.realize e)
        (q₁.realize e) (c.realize e) (q₂.realize e) := by
  simp [angleAddFml, geomAngleAdd, realize_map_succ₄]

@[simp] lemma realize_angleLeFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (p₁ b p₂ u₁ a u₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (angleLeFml p₁ b p₂ u₁ a u₂).Realize v xs ↔
      let e := fun s ↦ Sum.elim (v s) (@xs s)
      geomAngleLe (p₁.realize e) (b.realize e) (p₂.realize e)
        (u₁.realize e) (a.realize e) (u₂.realize e) := by
  simp [angleLeFml, geomAngleLe, realize_map_succ₃]

@[simp] lemma realize_angleLtFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (p₁ b p₂ u₁ a u₂ : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (angleLtFml p₁ b p₂ u₁ a u₂).Realize v xs ↔
      let e := fun s ↦ Sum.elim (v s) (@xs s)
      geomAngleLt (p₁.realize e) (b.realize e) (p₂.realize e)
        (u₁.realize e) (a.realize e) (u₂.realize e) := by
  simp [angleLtFml, geomAngleLt]

@[simp] lemma realize_rightAngleFml {M : GeomSort → Type*} [edLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (a b c : edLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .point) :
    (rightAngleFml a b c).Realize v xs ↔
      let e := fun s ↦ Sum.elim (v s) (@xs s)
      geomRightAngle (a.realize e) (b.realize e) (c.realize e) := by
  simp [rightAngleFml, geomRightAngle, realize_map_succ]

end Section2Definitions

end Papers.arxiv_2511_08494
