module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Topological persistence of
   configuration spaces and independence complexes for digraphs", arXiv:2504.15126,
   https://arxiv.org/abs/2504.15126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2504_15126.DigraphExamples

/-!
# Constraint Configuration Spaces and Quotient Projections for Digraphs

Formalization of the ordered and unordered constraint configuration spaces, double filtrations,
and symmetric-group orbit quotient projections from Section 3.1 (`\label{ssa-3.1}`, Lemmas 3.1
and 3.5, Corollaries 3.2, 3.3, and 3.6) of Shiquan Ren, *Topological persistence of configuration
spaces and independence complexes for digraphs* (`arXiv:2504.15126`), under standard Lean axioms
on canonical `Digraph` and `SimpleGraph` carriers.

## Main declarations

- `Papers.«arxiv-2504.15126».digraphConfSpace`, `Papers.«arxiv-2504.15126».graphConfSpace`,
  `Papers.«arxiv-2504.15126».tuplePermAct`,
  `Papers.«arxiv-2504.15126».digraphConfInclLeft`,
  `Papers.«arxiv-2504.15126».digraphConfInclRight`,
  `Papers.«arxiv-2504.15126».graphConfInclLeft`,
  `Papers.«arxiv-2504.15126».graphConfInclRight`,
  `Papers.«arxiv-2504.15126».confSpace_doubleFiltration_spec`
- `Papers.«arxiv-2504.15126».digraphUnorderedConfSpace`,
  `Papers.«arxiv-2504.15126».graphUnorderedConfSpace`,
  `Papers.«arxiv-2504.15126».digraphUnorderedConfEdist`,
  `Papers.«arxiv-2504.15126».graphUnorderedConfEdist`,
  `Papers.«arxiv-2504.15126».unorderedConfSpace_doubleFiltration_spec`
- `Papers.«arxiv-2504.15126».digraphConfQuotProj`, `Papers.«arxiv-2504.15126».graphConfQuotProj`,
  `Papers.«arxiv-2504.15126».digraphConfQuotProj_spec`,
  `Papers.«arxiv-2504.15126».graphConfQuotProj_spec`

## Source correspondence

- `independence_complex_for_digraphs_2025may.tex`
  (`arXiv:2504.15126`):
  - `\label{le-2503a1z}`, `\label{le-2503b2z}`: `digraphConfSpace`, `graphConfSpace`,
    `confSpace_doubleFiltration_spec`.
  - `\label{co-2503-bma1}`: `digraphUnorderedConfSpace`, `graphUnorderedConfSpace`,
    `unorderedConfSpace_doubleFiltration_spec`.
  - `\label{co-250328-cv}`, `\label{co-250328-cv-a}`: `digraphConfQuotProj_spec`,
    `graphConfQuotProj_spec`.
-/

public section

namespace Papers.arxiv_2504_15126

open Function

/-! ### 1. Ordered and Unordered Constraint Configuration Spaces -/

section ConfSpaces
variable {V : Type*} {D : Digraph V} {G : SimpleGraph V} {k n n₁ n₂ : ℕ} {m m₁ m₂ : ℕ∞}

/-- Ordered `k`-th constraint configuration space of `D` with window `(n / 2, m / 2]`. -/
def digraphConfSpace (D : Digraph V) (k n : ℕ) (m : ℕ∞) : Set (Fin k → V) :=
  {v | ∀ i j : Fin k, i ≠ j →
    (n : ℕ∞) < symmEdist D (v i) (v j) ∧ symmEdist D (v i) (v j) ≤ m}
lemma digraphConfSpace_def (D : Digraph V) (k n : ℕ) (m : ℕ∞) :
    digraphConfSpace D k n m = {v | ∀ i j : Fin k, i ≠ j →
      (n : ℕ∞) < symmEdist D (v i) (v j) ∧ symmEdist D (v i) (v j) ≤ m} := by
  rw [digraphConfSpace]
@[simp, grind =] theorem mem_digraphConfSpace_iff {v : Fin k → V} :
    v ∈ digraphConfSpace D k n m ↔ ∀ i j : Fin k, i ≠ j →
      (n : ℕ∞) < symmEdist D (v i) (v j) ∧ symmEdist D (v i) (v j) ≤ m := by
  rw [digraphConfSpace_def]; rfl

/-- Ordered `k`-th constraint configuration space of `G` with window `(n / 2, m / 2]`. -/
def graphConfSpace (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) : Set (Fin k → V) :=
  {v | ∀ i j : Fin k, i ≠ j → (n : ℕ∞) < G.edist (v i) (v j) ∧ G.edist (v i) (v j) ≤ m}
lemma graphConfSpace_def (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :
    graphConfSpace G k n m = {v | ∀ i j : Fin k, i ≠ j →
      (n : ℕ∞) < G.edist (v i) (v j) ∧ G.edist (v i) (v j) ≤ m} := by rw [graphConfSpace]
@[simp, grind =] theorem mem_graphConfSpace_iff {v : Fin k → V} :
    v ∈ graphConfSpace G k n m ↔ ∀ i j : Fin k, i ≠ j →
      (n : ℕ∞) < G.edist (v i) (v j) ∧ G.edist (v i) (v j) ≤ m := by rw [graphConfSpace_def]; rfl
@[simp] theorem digraphConfSpace_toDigraph (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :
    digraphConfSpace G.toDigraph k n m = graphConfSpace G k n m := by ext v; simp

/-- Every tuple in `digraphConfSpace D k n m` is injective. -/
theorem injective_of_mem_digraphConfSpace {v : Fin k → V} (hv : v ∈ digraphConfSpace D k n m) :
    Injective v := fun i j heq ↦ by
  by_contra hne; have hlt := ((mem_digraphConfSpace_iff.mp hv) i j hne).1
  rw [heq, symmEdist_self] at hlt; exact not_lt_zero hlt
/-- Every tuple in `graphConfSpace G k n m` is injective. -/
theorem injective_of_mem_graphConfSpace {v : Fin k → V} (hv : v ∈ graphConfSpace G k n m) :
    Injective v :=
  injective_of_mem_digraphConfSpace ((digraphConfSpace_toDigraph G k n m).symm ▸ hv)

/-- Left action `(σ • v) i = v (σ⁻¹ i)` of `Equiv.Perm (Fin k)` on `Fin k → V`. -/
def tuplePermAct (σ : Equiv.Perm (Fin k)) (v : Fin k → V) : Fin k → V := v ∘ ⇑σ⁻¹
lemma tuplePermAct_def (σ : Equiv.Perm (Fin k)) (v : Fin k → V) :
    tuplePermAct σ v = v ∘ ⇑σ⁻¹ := by rw [tuplePermAct]
@[simp] theorem tuplePermAct_apply (σ : Equiv.Perm (Fin k)) (v : Fin k → V) (i : Fin k) :
    tuplePermAct σ v i = v (σ⁻¹ i) := by rw [tuplePermAct_def]; rfl
@[simp] theorem tuplePermAct_one (v : Fin k → V) : tuplePermAct 1 v = v := by ext i; simp
theorem tuplePermAct_mul (σ τ : Equiv.Perm (Fin k)) (v : Fin k → V) :
    tuplePermAct (σ * τ) v = tuplePermAct σ (tuplePermAct τ v) := by ext i; simp [tuplePermAct_def]
@[simp] theorem comp_tuplePermAct {V' : Type*} (f : V → V') (σ : Equiv.Perm (Fin k))
    (v : Fin k → V) : f ∘ tuplePermAct σ v = tuplePermAct σ (f ∘ v) := by
  ext i; simp [tuplePermAct_def]

@[simp] theorem digraphTupleEdist_tuplePermAct (D : Digraph V) (σ : Equiv.Perm (Fin k))
    (u v : Fin k → V) :
    digraphTupleEdist D (tuplePermAct σ u) (tuplePermAct σ v) = digraphTupleEdist D u v := by
  rw [tuplePermAct_def, tuplePermAct_def]
  exact digraphTupleEdist_comp_equiv D (σ⁻¹ : Equiv.Perm (Fin k)) u v
@[simp] theorem graphTupleEdist_tuplePermAct (G : SimpleGraph V) (σ : Equiv.Perm (Fin k))
    (u v : Fin k → V) :
    graphTupleEdist G (tuplePermAct σ u) (tuplePermAct σ v) = graphTupleEdist G u v := by
  rw [tuplePermAct_def, tuplePermAct_def]
  exact graphTupleEdist_comp_equiv G (σ⁻¹ : Equiv.Perm (Fin k)) u v

theorem tuplePermAct_mem_digraphConfSpace_iff (σ : Equiv.Perm (Fin k)) {v : Fin k → V} :
    tuplePermAct σ v ∈ digraphConfSpace D k n m ↔ v ∈ digraphConfSpace D k n m := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin k)) {w : Fin k → V}, w ∈ digraphConfSpace D k n m →
      tuplePermAct τ w ∈ digraphConfSpace D k n m := fun τ w hw ↦ by
    rw [mem_digraphConfSpace_iff] at hw ⊢
    intro i j hij; simpa [tuplePermAct_def] using hw (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹.injective.ne hij)
  exact ⟨fun h ↦ by simpa [← tuplePermAct_mul] using hfwd σ⁻¹ h, hfwd σ⟩
theorem tuplePermAct_mem_graphConfSpace_iff (σ : Equiv.Perm (Fin k)) {v : Fin k → V} :
    tuplePermAct σ v ∈ graphConfSpace G k n m ↔ v ∈ graphConfSpace G k n m := by
  rw [← digraphConfSpace_toDigraph, tuplePermAct_mem_digraphConfSpace_iff,
    digraphConfSpace_toDigraph]

/-- Left `Equiv.Perm (Fin k)`-action on `digraphConfSpace D k n m`. -/
instance instMulActionDigraphConfSpace (D : Digraph V) (k n : ℕ) (m : ℕ∞) :
    MulAction (Equiv.Perm (Fin k)) (digraphConfSpace D k n m) where
  smul σ x := ⟨tuplePermAct σ x.1, (tuplePermAct_mem_digraphConfSpace_iff σ).mpr x.2⟩
  one_smul x := Subtype.ext (tuplePermAct_one x.1)
  mul_smul σ τ x := Subtype.ext (tuplePermAct_mul σ τ x.1)
@[simp] theorem val_smul_digraphConfSpace (σ : Equiv.Perm (Fin k))
    (x : digraphConfSpace D k n m) : (σ • x).1 = tuplePermAct σ x.1 := rfl
/-- Left `Equiv.Perm (Fin k)`-action on `graphConfSpace G k n m`. -/
instance instMulActionGraphConfSpace (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :
    MulAction (Equiv.Perm (Fin k)) (graphConfSpace G k n m) where
  smul σ x := ⟨tuplePermAct σ x.1, (tuplePermAct_mem_graphConfSpace_iff σ).mpr x.2⟩
  one_smul x := Subtype.ext (tuplePermAct_one x.1)
  mul_smul σ τ x := Subtype.ext (tuplePermAct_mul σ τ x.1)
@[simp] theorem val_smul_graphConfSpace (σ : Equiv.Perm (Fin k))
    (x : graphConfSpace G k n m) : (σ • x).1 = tuplePermAct σ x.1 := rfl

/-- The `Equiv.Perm (Fin k)`-action on `digraphConfSpace` is free. -/
theorem digraphConfSpace_smul_eq_iff {σ τ : Equiv.Perm (Fin k)} {x : digraphConfSpace D k n m} :
    σ • x = τ • x ↔ σ = τ :=
  ⟨fun h ↦ inv_injective <| Equiv.Perm.ext fun i ↦
      injective_of_mem_digraphConfSpace x.2 (congrFun (congrArg Subtype.val h) i),
    fun h ↦ h ▸ rfl⟩
/-- The `Equiv.Perm (Fin k)`-action on `graphConfSpace` is free. -/
theorem graphConfSpace_smul_eq_iff {σ τ : Equiv.Perm (Fin k)} {x : graphConfSpace G k n m} :
    σ • x = τ • x ↔ σ = τ :=
  ⟨fun h ↦ inv_injective <| Equiv.Perm.ext fun i ↦
      injective_of_mem_graphConfSpace x.2 (congrFun (congrArg Subtype.val h) i),
    fun h ↦ h ▸ rfl⟩
theorem digraphTupleEdist_smul_confSpace (D : Digraph V) (σ : Equiv.Perm (Fin k))
    (x y : digraphConfSpace D k n m) :
    digraphTupleEdist D (σ • x).1 (σ • y).1 = digraphTupleEdist D x.1 y.1 :=
  digraphTupleEdist_tuplePermAct D σ x.1 y.1
theorem graphTupleEdist_smul_confSpace (G : SimpleGraph V) (σ : Equiv.Perm (Fin k))
    (x y : graphConfSpace G k n m) :
    graphTupleEdist G (σ • x).1 (σ • y).1 = graphTupleEdist G x.1 y.1 :=
  graphTupleEdist_tuplePermAct G σ x.1 y.1
private lemma digraphTupleEdist_smul_right (D : Digraph V) (σ : Equiv.Perm (Fin k))
    (x y : digraphConfSpace D k n m) :
    digraphTupleEdist D x.1 (σ • y).1 = digraphTupleEdist D (σ⁻¹ • x).1 y.1 := by
  rw [← digraphTupleEdist_smul_confSpace D σ (σ⁻¹ • x) y, ← mul_smul, mul_inv_cancel, one_smul]

theorem digraphConfSpace_anti_left (hn : n₁ ≤ n₂) :
    digraphConfSpace D k n₂ m ⊆ digraphConfSpace D k n₁ m := fun _ hv ↦ by
  rw [mem_digraphConfSpace_iff] at hv ⊢
  exact fun i j hij ↦ ⟨(Nat.cast_le.mpr hn).trans_lt (hv i j hij).1, (hv i j hij).2⟩
theorem digraphConfSpace_mono_right (hm : m₁ ≤ m₂) :
    digraphConfSpace D k n m₁ ⊆ digraphConfSpace D k n m₂ := fun _ hv ↦ by
  rw [mem_digraphConfSpace_iff] at hv ⊢
  exact fun i j hij ↦ ⟨(hv i j hij).1, (hv i j hij).2.trans hm⟩
theorem graphConfSpace_anti_left (hn : n₁ ≤ n₂) :
    graphConfSpace G k n₂ m ⊆ graphConfSpace G k n₁ m := by
  rw [← digraphConfSpace_toDigraph, ← digraphConfSpace_toDigraph]
  exact digraphConfSpace_anti_left hn
theorem graphConfSpace_mono_right (hm : m₁ ≤ m₂) :
    graphConfSpace G k n m₁ ⊆ graphConfSpace G k n m₂ := by
  rw [← digraphConfSpace_toDigraph, ← digraphConfSpace_toDigraph]
  exact digraphConfSpace_mono_right hm

/-- Contravariant lower-threshold inclusion on `digraphConfSpace`. -/
def digraphConfInclLeft (hn : n₁ ≤ n₂) : digraphConfSpace D k n₂ m → digraphConfSpace D k n₁ m :=
  Set.inclusion (digraphConfSpace_anti_left hn)
/-- Covariant upper-threshold inclusion on `digraphConfSpace`. -/
def digraphConfInclRight (hm : m₁ ≤ m₂) : digraphConfSpace D k n m₁ → digraphConfSpace D k n m₂ :=
  Set.inclusion (digraphConfSpace_mono_right hm)
/-- Contravariant lower-threshold inclusion on `graphConfSpace`. -/
def graphConfInclLeft (hn : n₁ ≤ n₂) : graphConfSpace G k n₂ m → graphConfSpace G k n₁ m :=
  Set.inclusion (graphConfSpace_anti_left hn)
/-- Covariant upper-threshold inclusion on `graphConfSpace`. -/
def graphConfInclRight (hm : m₁ ≤ m₂) : graphConfSpace G k n m₁ → graphConfSpace G k n m₂ :=
  Set.inclusion (graphConfSpace_mono_right hm)
@[simp] theorem val_digraphConfInclLeft (hn : n₁ ≤ n₂) (x : digraphConfSpace D k n₂ m) :
    (digraphConfInclLeft hn x).1 = x.1 := by rw [digraphConfInclLeft]
@[simp] theorem val_digraphConfInclRight (hm : m₁ ≤ m₂) (x : digraphConfSpace D k n m₁) :
    (digraphConfInclRight hm x).1 = x.1 := by rw [digraphConfInclRight]
@[simp] theorem val_graphConfInclLeft (hn : n₁ ≤ n₂) (x : graphConfSpace G k n₂ m) :
    (graphConfInclLeft hn x).1 = x.1 := by rw [graphConfInclLeft]
@[simp] theorem val_graphConfInclRight (hm : m₁ ≤ m₂) (x : graphConfSpace G k n m₁) :
    (graphConfInclRight hm x).1 = x.1 := by rw [graphConfInclRight]

/-- Lemmas 3.1 and 3.5 (`\label{le-2503a1z}`, `\label{le-2503b2z}`): double-filtration inclusions
on `digraphConfSpace` and `graphConfSpace` are injective, `Σ_k`-equivariant, and isometric. -/
theorem confSpace_doubleFiltration_spec (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    Injective (digraphConfInclLeft (D := D) (k := k) (m := m₁) hn) ∧
    Injective (digraphConfInclRight (D := D) (k := k) (n := n₁) hm) ∧
    Injective (graphConfInclLeft (G := G) (k := k) (m := m₁) hn) ∧
    Injective (graphConfInclRight (G := G) (k := k) (n := n₁) hm) ∧
    (∀ (σ : Equiv.Perm (Fin k)) (x : digraphConfSpace D k n₂ m₁),
      digraphConfInclLeft hn (σ • x) = σ • digraphConfInclLeft hn x) ∧
    (∀ (σ : Equiv.Perm (Fin k)) (x : digraphConfSpace D k n₁ m₁),
      digraphConfInclRight hm (σ • x) = σ • digraphConfInclRight hm x) ∧
    (∀ (σ : Equiv.Perm (Fin k)) (x : graphConfSpace G k n₂ m₁),
      graphConfInclLeft hn (σ • x) = σ • graphConfInclLeft hn x) ∧
    (∀ (σ : Equiv.Perm (Fin k)) (x : graphConfSpace G k n₁ m₁),
      graphConfInclRight hm (σ • x) = σ • graphConfInclRight hm x) ∧
    (∀ (x y : digraphConfSpace D k n₂ m₁),
      digraphTupleEdist D (digraphConfInclLeft hn x).1 (digraphConfInclLeft hn y).1 =
        digraphTupleEdist D x.1 y.1) ∧
    (∀ (x y : digraphConfSpace D k n₁ m₁),
      digraphTupleEdist D (digraphConfInclRight hm x).1 (digraphConfInclRight hm y).1 =
        digraphTupleEdist D x.1 y.1) ∧
    (∀ (x y : graphConfSpace G k n₂ m₁),
      graphTupleEdist G (graphConfInclLeft hn x).1 (graphConfInclLeft hn y).1 =
        graphTupleEdist G x.1 y.1) ∧
    (∀ (x y : graphConfSpace G k n₁ m₁),
      graphTupleEdist G (graphConfInclRight hm x).1 (graphConfInclRight hm y).1 =
        graphTupleEdist G x.1 y.1) :=
  ⟨fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h),
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h),
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h),
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h),
    fun _ _ ↦ Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl,
    fun _ _ ↦ Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Unordered `k`-th constraint configuration space of `D` as the `Σ_k`-orbit space. -/
abbrev digraphUnorderedConfSpace (D : Digraph V) (k n : ℕ) (m : ℕ∞) :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (digraphConfSpace D k n m)
/-- Unordered `k`-th constraint configuration space of `G` as the `Σ_k`-orbit space. -/
abbrev graphUnorderedConfSpace (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (graphConfSpace G k n m)

private def permQuotMap {W W' : Type*} {S₁ : Set (Fin k → W)} {S₂ : Set (Fin k → W')}
    [MulAction (Equiv.Perm (Fin k)) S₁] [MulAction (Equiv.Perm (Fin k)) S₂]
    (f : S₁ → S₂) (hact : ∀ (σ : Equiv.Perm (Fin k)) (x : S₁), f (σ • x) = σ • f x) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) S₁ →
      MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) S₂ :=
  Quotient.map' f fun _ _ ⟨σ, hσ⟩ ↦ ⟨σ, (hact σ _).symm.trans (congrArg f hσ)⟩
private lemma permQuotMap_mk {W W' : Type*} {S₁ : Set (Fin k → W)} {S₂ : Set (Fin k → W')}
    [MulAction (Equiv.Perm (Fin k)) S₁] [MulAction (Equiv.Perm (Fin k)) S₂]
    (f : S₁ → S₂) (hact : ∀ (σ : Equiv.Perm (Fin k)) (x : S₁), f (σ • x) = σ • f x) (x : S₁) :
    permQuotMap f hact (Quotient.mk'' x) = Quotient.mk'' (f x) := rfl
private lemma permQuotMap_inj {W W' : Type*} {S₁ : Set (Fin k → W)} {S₂ : Set (Fin k → W')}
    [MulAction (Equiv.Perm (Fin k)) S₁] [MulAction (Equiv.Perm (Fin k)) S₂]
    {f : S₁ → S₂} {hact : ∀ (σ : Equiv.Perm (Fin k)) (x : S₁), f (σ • x) = σ • f x}
    (hf : Injective f) : Injective (permQuotMap f hact) :=
  Quotient.ind₂' fun _ y hxy ↦
    let ⟨σ, hσ⟩ := Quotient.exact' hxy; Quotient.sound' ⟨σ, hf ((hact σ y).trans hσ)⟩

private lemma iInf_perm_digraphTupleEdist_congr {x₁ x₂ y₁ y₂ : digraphConfSpace D k n m}
    (hx : MulAction.orbitRel (Equiv.Perm (Fin k)) (digraphConfSpace D k n m) x₁ x₂)
    (hy : MulAction.orbitRel (Equiv.Perm (Fin k)) (digraphConfSpace D k n m) y₁ y₂) :
    (⨅ σ : Equiv.Perm (Fin k), digraphTupleEdist D x₁.1 (σ • y₁).1) =
      ⨅ σ : Equiv.Perm (Fin k), digraphTupleEdist D x₂.1 (σ • y₂).1 := by
  obtain ⟨α, rfl⟩ := hx; obtain ⟨β, rfl⟩ := hy
  refine le_antisymm
    (le_iInf fun τ ↦ (iInf_le _ (α * τ * β⁻¹)).trans_eq <| by
      rw [mul_smul, mul_smul, ← mul_smul β⁻¹ β y₂, inv_mul_cancel, one_smul,
        digraphTupleEdist_smul_confSpace])
    (le_iInf fun σ ↦ (iInf_le _ (α⁻¹ * σ * β)).trans_eq <| by
      rw [mul_assoc, mul_smul, mul_smul, digraphTupleEdist_smul_right D α⁻¹ x₂ (σ • (β • y₂)),
        inv_inv])

/-- Induced quotient extended semimetric `(d_{\vec G})^k / Σ_k` on `digraphUnorderedConfSpace`. -/
noncomputable def digraphUnorderedConfEdist (D : Digraph V)
    (a b : digraphUnorderedConfSpace D k n m) : ℕ∞ :=
  Quotient.liftOn₂ a b (fun x y ↦ ⨅ σ : Equiv.Perm (Fin k), digraphTupleEdist D x.1 (σ • y).1)
    fun _ _ _ _ hx hy ↦ iInf_perm_digraphTupleEdist_congr hx hy
theorem digraphUnorderedConfEdist_mk (D : Digraph V) (x y : digraphConfSpace D k n m) :
    digraphUnorderedConfEdist D (Quotient.mk'' x) (Quotient.mk'' y) =
      ⨅ σ : Equiv.Perm (Fin k), digraphTupleEdist D x.1 (σ • y).1 := by
  rw [digraphUnorderedConfEdist]; rfl
theorem digraphUnorderedConfEdist_mk_le (D : Digraph V) (x y : digraphConfSpace D k n m) :
    digraphUnorderedConfEdist D (Quotient.mk'' x) (Quotient.mk'' y) ≤
      digraphTupleEdist D x.1 y.1 := by
  rw [digraphUnorderedConfEdist_mk]; exact (iInf_le _ 1).trans_eq (by rw [one_smul])
@[simp] theorem digraphUnorderedConfEdist_self (D : Digraph V)
    (a : digraphUnorderedConfSpace D k n m) : digraphUnorderedConfEdist D a a = 0 :=
  Quotient.inductionOn' a fun x ↦
    le_antisymm (by simpa using digraphUnorderedConfEdist_mk_le D x x) zero_le
theorem digraphUnorderedConfEdist_comm (D : Digraph V) (a b : digraphUnorderedConfSpace D k n m) :
    digraphUnorderedConfEdist D a b = digraphUnorderedConfEdist D b a :=
  Quotient.ind₂' (fun x y ↦ by
    have hs : ∀ u v : digraphConfSpace D k n m,
        (⨅ σ : Equiv.Perm (Fin k), digraphTupleEdist D u.1 (σ • v).1) ≤
          ⨅ σ : Equiv.Perm (Fin k), digraphTupleEdist D v.1 (σ • u).1 := fun u v ↦
      le_iInf fun σ ↦ (iInf_le _ σ⁻¹).trans_eq <| by
        rw [digraphTupleEdist_smul_right, inv_inv, digraphTupleEdist_comm]
    rw [digraphUnorderedConfEdist_mk, digraphUnorderedConfEdist_mk]
    exact le_antisymm (hs x y) (hs y x)) a b
@[simp] theorem digraphUnorderedConfEdist_eq_zero_iff (D : Digraph V)
    {a b : digraphUnorderedConfSpace D k n m} : digraphUnorderedConfEdist D a b = 0 ↔ a = b := by
  refine Quotient.ind₂' (fun x y ↦
    ⟨fun h ↦ ?_, fun heq ↦ heq ▸ digraphUnorderedConfEdist_self _ _⟩) a b
  rw [digraphUnorderedConfEdist_mk] at h
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin k), digraphTupleEdist D x.1 (σ • y).1 = 0 := by
    by_contra hne; push Not at hne
    have h1 : (1 : ℕ∞) ≤ ⨅ σ : Equiv.Perm (Fin k), digraphTupleEdist D x.1 (σ • y).1 :=
      le_iInf fun σ ↦ Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (hne σ))
    rw [h] at h1; exact absurd h1 (by decide)
  exact Quotient.sound' ⟨σ, Subtype.ext (digraphTupleEdist_eq_zero_iff.mp hσ).symm⟩

private def graphUnorderedToDigraph (G : SimpleGraph V) :
    graphUnorderedConfSpace G k n m → digraphUnorderedConfSpace G.toDigraph k n m :=
  permQuotMap (fun x ↦ ⟨x.1, (digraphConfSpace_toDigraph G k n m).symm ▸ x.2⟩)
    (fun _ _ ↦ Subtype.ext rfl)
private lemma graphUnorderedToDigraph_inj (G : SimpleGraph V) :
    Injective (graphUnorderedToDigraph G (k := k) (n := n) (m := m)) :=
  permQuotMap_inj fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _)

/-- Induced quotient extended metric `(d_G)^k / Σ_k` on `graphUnorderedConfSpace`. -/
noncomputable def graphUnorderedConfEdist (G : SimpleGraph V)
    (a b : graphUnorderedConfSpace G k n m) : ℕ∞ :=
  digraphUnorderedConfEdist G.toDigraph (graphUnorderedToDigraph G a)
    (graphUnorderedToDigraph G b)
theorem graphUnorderedConfEdist_mk (G : SimpleGraph V) (x y : graphConfSpace G k n m) :
    graphUnorderedConfEdist G (Quotient.mk'' x) (Quotient.mk'' y) =
      ⨅ σ : Equiv.Perm (Fin k), graphTupleEdist G x.1 (σ • y).1 := by
  simp only [graphUnorderedConfEdist, graphUnorderedToDigraph, permQuotMap, Quotient.map'_mk'',
    digraphUnorderedConfEdist_mk, graphTupleEdist_toDigraph]
  exact iInf_congr fun _ ↦ rfl
theorem graphUnorderedConfEdist_mk_le (G : SimpleGraph V) (x y : graphConfSpace G k n m) :
    graphUnorderedConfEdist G (Quotient.mk'' x) (Quotient.mk'' y) ≤
      graphTupleEdist G x.1 y.1 := by
  rw [graphUnorderedConfEdist_mk]; exact (iInf_le _ 1).trans_eq (by rw [one_smul])
@[simp] theorem graphUnorderedConfEdist_self (G : SimpleGraph V)
    (a : graphUnorderedConfSpace G k n m) : graphUnorderedConfEdist G a a = 0 :=
  digraphUnorderedConfEdist_self G.toDigraph (graphUnorderedToDigraph G a)
theorem graphUnorderedConfEdist_comm (G : SimpleGraph V) (a b : graphUnorderedConfSpace G k n m) :
    graphUnorderedConfEdist G a b = graphUnorderedConfEdist G b a :=
  digraphUnorderedConfEdist_comm G.toDigraph _ _
theorem graphUnorderedConfEdist_triangle (G : SimpleGraph V)
    (a b c : graphUnorderedConfSpace G k n m) :
    graphUnorderedConfEdist G a c ≤
      graphUnorderedConfEdist G a b + graphUnorderedConfEdist G b c :=
  Quotient.inductionOn' a fun x ↦ Quotient.inductionOn' b fun y ↦ Quotient.inductionOn' c fun z ↦ by
    simp only [graphUnorderedConfEdist_mk]
    obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin k)))
      (fun ρ ↦ graphTupleEdist G x.1 (ρ • y).1) Finset.univ_nonempty
    obtain ⟨τ, _, hτ⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin k)))
      (fun ρ ↦ graphTupleEdist G y.1 (ρ • z).1) Finset.univ_nonempty
    exact (iInf_le _ (σ * τ)).trans <| (graphTupleEdist_triangle G _ (σ • y).1 _).trans <| by
      rw [mul_smul, graphTupleEdist_smul_confSpace G σ y (τ • z)]
      exact add_le_add (le_iInf fun ρ ↦ hσ ρ (Finset.mem_univ ρ))
        (le_iInf fun ρ ↦ hτ ρ (Finset.mem_univ ρ))
@[simp] theorem graphUnorderedConfEdist_eq_zero_iff (G : SimpleGraph V)
    {a b : graphUnorderedConfSpace G k n m} : graphUnorderedConfEdist G a b = 0 ↔ a = b := by
  rw [graphUnorderedConfEdist, digraphUnorderedConfEdist_eq_zero_iff,
    (graphUnorderedToDigraph_inj G).eq_iff]

/-- Contravariant lower-threshold inclusion on `digraphUnorderedConfSpace`. -/
def digraphUnorderedConfInclLeft (hn : n₁ ≤ n₂) :
    digraphUnorderedConfSpace D k n₂ m → digraphUnorderedConfSpace D k n₁ m :=
  permQuotMap (digraphConfInclLeft hn) fun _ _ ↦ Subtype.ext rfl
/-- Covariant upper-threshold inclusion on `digraphUnorderedConfSpace`. -/
def digraphUnorderedConfInclRight (hm : m₁ ≤ m₂) :
    digraphUnorderedConfSpace D k n m₁ → digraphUnorderedConfSpace D k n m₂ :=
  permQuotMap (digraphConfInclRight hm) fun _ _ ↦ Subtype.ext rfl
/-- Contravariant lower-threshold inclusion on `graphUnorderedConfSpace`. -/
def graphUnorderedConfInclLeft (hn : n₁ ≤ n₂) :
    graphUnorderedConfSpace G k n₂ m → graphUnorderedConfSpace G k n₁ m :=
  permQuotMap (graphConfInclLeft hn) fun _ _ ↦ Subtype.ext rfl
/-- Covariant upper-threshold inclusion on `graphUnorderedConfSpace`. -/
def graphUnorderedConfInclRight (hm : m₁ ≤ m₂) :
    graphUnorderedConfSpace G k n m₁ → graphUnorderedConfSpace G k n m₂ :=
  permQuotMap (graphConfInclRight hm) fun _ _ ↦ Subtype.ext rfl
@[simp] theorem digraphUnorderedConfInclLeft_mk (hn : n₁ ≤ n₂) (x : digraphConfSpace D k n₂ m) :
    digraphUnorderedConfInclLeft hn (Quotient.mk'' x) =
      Quotient.mk'' (digraphConfInclLeft hn x) := by
  rw [digraphUnorderedConfInclLeft, permQuotMap_mk]
@[simp] theorem digraphUnorderedConfInclRight_mk (hm : m₁ ≤ m₂) (x : digraphConfSpace D k n m₁) :
    digraphUnorderedConfInclRight hm (Quotient.mk'' x) =
      Quotient.mk'' (digraphConfInclRight hm x) := by
  rw [digraphUnorderedConfInclRight, permQuotMap_mk]
@[simp] theorem graphUnorderedConfInclLeft_mk (hn : n₁ ≤ n₂) (x : graphConfSpace G k n₂ m) :
    graphUnorderedConfInclLeft hn (Quotient.mk'' x) =
      Quotient.mk'' (graphConfInclLeft hn x) := by rw [graphUnorderedConfInclLeft, permQuotMap_mk]
@[simp] theorem graphUnorderedConfInclRight_mk (hm : m₁ ≤ m₂) (x : graphConfSpace G k n m₁) :
    graphUnorderedConfInclRight hm (Quotient.mk'' x) =
      Quotient.mk'' (graphConfInclRight hm x) := by
  rw [graphUnorderedConfInclRight, permQuotMap_mk]

/-- Corollary 3.2 and Lemma 3.5 (`\label{co-2503-bma1}`, `\label{le-2503b2z}`): double-filtration
inclusions on unordered configuration spaces are injective and preserve quotient distances. -/
theorem unorderedConfSpace_doubleFiltration_spec (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    Injective (digraphUnorderedConfInclLeft (D := D) (k := k) (m := m₁) hn) ∧
    Injective (digraphUnorderedConfInclRight (D := D) (k := k) (n := n₁) hm) ∧
    Injective (graphUnorderedConfInclLeft (G := G) (k := k) (m := m₁) hn) ∧
    Injective (graphUnorderedConfInclRight (G := G) (k := k) (n := n₁) hm) ∧
    (∀ a b, digraphUnorderedConfEdist D (digraphUnorderedConfInclLeft (D := D) (k := k) (m := m₁)
      hn a) (digraphUnorderedConfInclLeft hn b) = digraphUnorderedConfEdist D a b) ∧
    (∀ a b, digraphUnorderedConfEdist D (digraphUnorderedConfInclRight (D := D) (k := k) (n := n₁)
      hm a) (digraphUnorderedConfInclRight hm b) = digraphUnorderedConfEdist D a b) ∧
    (∀ a b, graphUnorderedConfEdist G (graphUnorderedConfInclLeft (G := G) (k := k) (m := m₁)
      hn a) (graphUnorderedConfInclLeft hn b) = graphUnorderedConfEdist G a b) ∧
    (∀ a b, graphUnorderedConfEdist G (graphUnorderedConfInclRight (G := G) (k := k) (n := n₁)
      hm a) (graphUnorderedConfInclRight hm b) = graphUnorderedConfEdist G a b) :=
  ⟨permQuotMap_inj (confSpace_doubleFiltration_spec (D := D) (G := G) hn hm).1,
    permQuotMap_inj (confSpace_doubleFiltration_spec (D := D) (G := G) hn hm).2.1,
    permQuotMap_inj (confSpace_doubleFiltration_spec (D := D) (G := G) hn hm).2.2.1,
    permQuotMap_inj (confSpace_doubleFiltration_spec (D := D) (G := G) hn hm).2.2.2.1,
    Quotient.ind₂' (fun _ _ ↦ by simp [digraphUnorderedConfEdist_mk, digraphTupleEdist_def]),
    Quotient.ind₂' (fun _ _ ↦ by simp [digraphUnorderedConfEdist_mk, digraphTupleEdist_def]),
    Quotient.ind₂' (fun _ _ ↦ by simp [graphUnorderedConfEdist_mk, graphTupleEdist_def]),
    Quotient.ind₂' (fun _ _ ↦ by simp [graphUnorderedConfEdist_mk, graphTupleEdist_def])⟩

/-- Orbit quotient covering projection `π_{\vec G, k}(n / 2, m / 2)` for digraphs. -/
def digraphConfQuotProj (D : Digraph V) (k n : ℕ) (m : ℕ∞) :
    digraphConfSpace D k n m → digraphUnorderedConfSpace D k n m := Quotient.mk''
/-- Orbit quotient covering projection `π_{G, k}(n / 2, m / 2)` for simple graphs. -/
def graphConfQuotProj (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :
    graphConfSpace G k n m → graphUnorderedConfSpace G k n m := Quotient.mk''
lemma digraphConfQuotProj_def (D : Digraph V) (k n : ℕ) (m : ℕ∞) :
    digraphConfQuotProj D k n m = Quotient.mk'' := by rw [digraphConfQuotProj]
lemma graphConfQuotProj_def (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :
    graphConfQuotProj G k n m = Quotient.mk'' := by rw [graphConfQuotProj]
@[simp] theorem digraphConfQuotProj_apply (D : Digraph V) (k n : ℕ) (m : ℕ∞)
    (x : digraphConfSpace D k n m) : digraphConfQuotProj D k n m x = Quotient.mk'' x := by
  rw [digraphConfQuotProj_def]
@[simp] theorem graphConfQuotProj_apply (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞)
    (x : graphConfSpace G k n m) : graphConfQuotProj G k n m x = Quotient.mk'' x := by
  rw [graphConfQuotProj_def]

/-- Corollary 3.3 (`\label{co-250328-cv}`): `digraphConfQuotProj` is a surjective,
`Σ_k`-invariant, `1`-Lipschitz orbit quotient covering projection with free orbit fibers,
commuting filtration squares, and local metric isometry under the triangle inequality. -/
theorem digraphConfQuotProj_spec (D : Digraph V) (k n : ℕ) (m : ℕ∞) :
    Surjective (digraphConfQuotProj D k n m) ∧
    (∀ (σ : Equiv.Perm (Fin k)) (x : digraphConfSpace D k n m),
      digraphConfQuotProj D k n m (σ • x) = digraphConfQuotProj D k n m x) ∧
    (∀ x y, digraphConfQuotProj D k n m x = digraphConfQuotProj D k n m y ↔
      ∃! σ : Equiv.Perm (Fin k), σ • y = x) ∧
    (∀ x y, digraphUnorderedConfEdist D (digraphConfQuotProj D k n m x)
      (digraphConfQuotProj D k n m y) ≤ digraphTupleEdist D x.1 y.1) ∧
    ((∀ u v w, symmEdist D u w ≤ symmEdist D u v + symmEdist D v w) →
      ∀ x y, 2 * digraphTupleEdist D x.1 y.1 ≤ n →
        digraphUnorderedConfEdist D (digraphConfQuotProj D k n m x)
          (digraphConfQuotProj D k n m y) = digraphTupleEdist D x.1 y.1) ∧
    (∀ {n₁ n₂} (hn : n₁ ≤ n₂) x, digraphConfQuotProj D k n₁ m (digraphConfInclLeft hn x) =
      digraphUnorderedConfInclLeft hn (digraphConfQuotProj D k n₂ m x)) ∧
    (∀ {m₁ m₂} (hm : m₁ ≤ m₂) x, digraphConfQuotProj D k n m₂ (digraphConfInclRight hm x) =
      digraphUnorderedConfInclRight hm (digraphConfQuotProj D k n m₁ x)) := by
  refine ⟨Quotient.mk''_surjective, fun σ x ↦ Quotient.sound' ⟨σ, rfl⟩,
    fun x y ↦ ⟨fun h ↦ let ⟨σ, hσ⟩ := Quotient.exact' h
        ⟨σ, hσ, fun _ hτ ↦ digraphConfSpace_smul_eq_iff.mp (hτ.trans hσ.symm)⟩,
      fun ⟨σ, hσ, _⟩ ↦ Quotient.sound' ⟨σ, hσ⟩⟩,
    fun x y ↦ digraphUnorderedConfEdist_mk_le D x y, fun htri x y hball ↦ ?_,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  refine le_antisymm (digraphUnorderedConfEdist_mk_le D x y) ?_
  rw [digraphConfQuotProj_apply, digraphConfQuotProj_apply, digraphUnorderedConfEdist_mk]
  refine le_iInf fun σ ↦ ?_
  by_cases hσ : σ = 1
  · subst hσ; rw [one_smul]
  · obtain ⟨j, hj⟩ : ∃ j : Fin k, σ⁻¹ j ≠ j := by
      by_contra hall; push Not at hall; exact hσ (inv_injective (Equiv.Perm.ext hall))
    have hgt := ((mem_digraphConfSpace_iff.mp y.2) j (σ⁻¹ j) hj.symm).1
    have hle : symmEdist D (y.1 j) (y.1 (σ⁻¹ j)) ≤
        digraphTupleEdist D x.1 y.1 + digraphTupleEdist D x.1 (σ • y).1 := by
      have h1 := htri (y.1 j) (x.1 j) (y.1 (σ⁻¹ j)); rw [symmEdist_comm D (y.1 j) (x.1 j)] at h1
      exact h1.trans (add_le_add (le_iSup (fun i : Fin k ↦ symmEdist D (x.1 i) (y.1 i)) j)
        (le_iSup (fun i : Fin k ↦ symmEdist D (x.1 i) ((σ • y).1 i)) j))
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge ((show digraphTupleEdist D x.1 y.1 + digraphTupleEdist D x.1 (σ • y).1 ≤
        2 * digraphTupleEdist D x.1 y.1 by rw [two_mul]; exact add_le_add le_rfl hlt.le).trans
      hball) (hgt.trans_le hle)

/-- Corollary 3.6 (`\label{co-250328-cv-a}`): `graphConfQuotProj` is a surjective,
`Σ_k`-invariant, `1`-Lipschitz orbit quotient covering projection with unconditional local
isometry on `2 * graphTupleEdist G x.1 y.1 ≤ n` and commuting filtration squares. -/
theorem graphConfQuotProj_spec (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :
    Surjective (graphConfQuotProj G k n m) ∧
    (∀ (σ : Equiv.Perm (Fin k)) (x : graphConfSpace G k n m),
      graphConfQuotProj G k n m (σ • x) = graphConfQuotProj G k n m x) ∧
    (∀ x y, graphConfQuotProj G k n m x = graphConfQuotProj G k n m y ↔
      ∃! σ : Equiv.Perm (Fin k), σ • y = x) ∧
    (∀ x y, graphUnorderedConfEdist G (graphConfQuotProj G k n m x)
      (graphConfQuotProj G k n m y) ≤ graphTupleEdist G x.1 y.1) ∧
    (∀ x y, 2 * graphTupleEdist G x.1 y.1 ≤ n →
      graphUnorderedConfEdist G (graphConfQuotProj G k n m x)
        (graphConfQuotProj G k n m y) = graphTupleEdist G x.1 y.1) ∧
    (∀ {n₁ n₂} (hn : n₁ ≤ n₂) x, graphConfQuotProj G k n₁ m (graphConfInclLeft hn x) =
      graphUnorderedConfInclLeft hn (graphConfQuotProj G k n₂ m x)) ∧
    (∀ {m₁ m₂} (hm : m₁ ≤ m₂) x, graphConfQuotProj G k n m₂ (graphConfInclRight hm x) =
      graphUnorderedConfInclRight hm (graphConfQuotProj G k n m₁ x)) := by
  refine ⟨Quotient.mk''_surjective, fun σ x ↦ Quotient.sound' ⟨σ, rfl⟩,
    fun x y ↦ ⟨fun h ↦ let ⟨σ, hσ⟩ := Quotient.exact' h
        ⟨σ, hσ, fun _ hτ ↦ graphConfSpace_smul_eq_iff.mp (hτ.trans hσ.symm)⟩,
      fun ⟨σ, hσ, _⟩ ↦ Quotient.sound' ⟨σ, hσ⟩⟩,
    fun x y ↦ graphUnorderedConfEdist_mk_le G x y, fun x y hball ↦ ?_,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  let x' : digraphConfSpace G.toDigraph k n m :=
    ⟨x.1, (digraphConfSpace_toDigraph G k n m).symm ▸ x.2⟩
  let y' : digraphConfSpace G.toDigraph k n m :=
    ⟨y.1, (digraphConfSpace_toDigraph G k n m).symm ▸ y.2⟩
  have hdig := (digraphConfQuotProj_spec G.toDigraph k n m).2.2.2.2.1
    (fun u v w ↦ by simpa only [symmEdist_toDigraph] using SimpleGraph.edist_triangle)
    x' y' (by simpa [graphTupleEdist_toDigraph, x', y'] using hball)
  refine le_antisymm (graphUnorderedConfEdist_mk_le G x y) ?_
  rw [graphConfQuotProj_apply, graphConfQuotProj_apply, graphUnorderedConfEdist_mk]
  rw [digraphConfQuotProj_apply, digraphConfQuotProj_apply, digraphUnorderedConfEdist_mk] at hdig
  simpa [graphTupleEdist_toDigraph, x', y'] using hdig.ge

end ConfSpaces

end Papers.arxiv_2504_15126
