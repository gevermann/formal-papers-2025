module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, "On second-order
   Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector optimization problems",
   arXiv:2503.00927, https://arxiv.org/abs/2503.00927. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00927.Preliminaries

import PaperLib.Optimization.VariationalAnalysis.SecondOrderTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Abadie Second-Order Constraint Qualification (`arXiv:2503.00927`, Section 3.1)

Formalizes the constrained $C^{1,1}$ vector optimization problem `(VOP)` (`main.tex:275-280`) and
Section 3.1 of N. V. Tuyen (*On second-order Karush--Kuhn--Tucker optimality conditions for
$C^{1,1}$ vector optimization problems*, `arXiv:2503.00927v1`):

- The feasible set `feasibleSet g = {x | ∀ i, g x i ≤ 0}`, active index set `activeIndices g xBar`,
  and directional active index set `dirActiveIndices g xBar u`.
- Lexicographic orders `lexLE` (`≦_lex`) and `lexLT` (`<_lex`) on `ℝ × ℝ`.
- Compact extremal second-order inner-product selectors `maxSecondOrderInner`
  ($\langle \xi^{*l}, u\rangle$) and `minSecondOrderInner` ($\langle \xi_*^l, u\rangle$), proved
  well-defined and realized by actual elements $\xi^{*l}, \xi_*^l \in \partial^2 f_l(\bar{x})(u)$
  and $\zeta^{*i}, \zeta_*^i \in \partial^2 g_i(\bar{x})(u)$ via Proposition 2.8 `(ii)`.
- Linearized second-order directional pairs `F2`, `F2Minus`, `G2`, `G2Minus`, and second-order
  linearized tangent sets `L2` ($L^2(X; \bar{x}, u)$) and `L2Minus` ($L^{2-}(X; \bar{x}, u)$),
  including `L2 ⊆ L2Minus`.
- **Proposition 3.1 (`main.tex:321-324`)**: `secondOrderTangent_subset_L2Minus`
  ($T^2(X; \bar{x}, u) \subseteq L^{2-}(X; \bar{x}, u)$).
- **Definition 3.2 (`main.tex:365-369`)**: Abadie second-order constraint qualification
  `SatisfiesASOCQ` ($L^2(X; \bar{x}, u) \subseteq T^2(X; \bar{x}, u)$), and Remark 3.3
  specialization `u = 0` recovering the first-order Abadie constraint qualification `SatisfiesACQ`
  (`{v | ∀ i ∈ I(xBar), ⟪∇g_i(xBar), v⟫ ≤ 0} ⊆ T(X; xBar)`).
- **Theorem 3.4 (`main.tex:373-380`)**: `satisfiesASOCQ_of_exists_strict_secondOrder_dir` — if
  $\langle \nabla g_i(\bar{x}), w \rangle + \langle \zeta^{*i}, u \rangle < 0$ for
  $i \in I(\bar{x}; u)$ has a solution $w$, then `(ASCQ)` holds at $\bar{x}$ with respect to $u$.

## Source correspondence

- Section 3 (`main.tex:272-425`): `(VOP)`, Section 3.1, Proposition 3.1 (`main.tex:321-324`),
  Definition 3.2 (`main.tex:365-369`), Remark 3.3 (`main.tex:370-371`), Theorem 3.4
  (`main.tex:373-380`).
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2503_00927

section LexOrder

/-- Lexicographic weak order `a ≦_lex b` on `ℝ × ℝ` (`a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)`). -/
@[expose, nolint defsWithUnderscore]
def lexLE (a b : ℝ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Lexicographic strict order `a <_lex b` on `ℝ × ℝ` (`a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)`). -/
@[expose, nolint defsWithUnderscore]
def lexLT (a b : ℝ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

@[simp, grind =]
lemma lexLE_iff {a b : ℝ × ℝ} : lexLE a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := Iff.rfl

@[simp, grind =]
lemma lexLT_iff {a b : ℝ × ℝ} : lexLT a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := Iff.rfl

lemma lexLE_of_lexLT {a b : ℝ × ℝ} (h : lexLT a b) : lexLE a b :=
  h.imp id fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩

lemma lexLT_zero_iff {a₁ a₂ : ℝ} :
    lexLT (a₁, a₂) (0, 0) ↔ a₁ ≤ 0 ∧ (a₁ = 0 → a₂ < 0) := by
  simp only [lexLT_iff]
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact ⟨h.le, fun h0 ↦ (h.ne h0).elim⟩
    · exact ⟨le_rfl, fun _ ↦ h⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le h1 with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, h2 rfl⟩

lemma lexLE_zero_iff {a₁ a₂ : ℝ} :
    lexLE (a₁, a₂) (0, 0) ↔ a₁ ≤ 0 ∧ (a₁ = 0 → a₂ ≤ 0) := by
  simp only [lexLE_iff]
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact ⟨h.le, fun h0 ↦ (h.ne h0).elim⟩
    · exact ⟨le_rfl, fun _ ↦ h⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le h1 with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, h2 rfl⟩

end LexOrder

section ProblemData

/-- Feasible set `X = {x ∈ ℝⁿ | ∀ i, g x i ≤ 0}` of `(VOP)`. -/
@[expose, nolint defsWithUnderscore]
def feasibleSet {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, g x i ≤ 0}

@[simp, grind =]
lemma mem_feasibleSet_iff {n p : ℕ} {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ feasibleSet g ↔ ∀ i, g x i ≤ 0 := Iff.rfl

/-- Active constraint index set `I(xBar) = {i | g xBar i = 0}`. -/
@[nolint defsWithUnderscore]
noncomputable def activeIndices {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ g xBar i = 0

@[simp, grind =]
lemma mem_activeIndices_iff {n p : ℕ} {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {i : Fin p} :
    i ∈ activeIndices g xBar ↔ g xBar i = 0 := by
  simp [activeIndices]

/-- Directionally active index set `I(xBar; u) = {i ∈ I(xBar) | ⟪∇g_i(xBar), u⟫ = 0}`. -/
@[nolint defsWithUnderscore]
noncomputable def dirActiveIndices {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar u : EuclideanSpace ℝ (Fin n)) : Finset (Fin p) :=
  (activeIndices g xBar).filter fun i ↦ ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ = 0

@[simp, grind =]
lemma mem_dirActiveIndices_iff {n p : ℕ} {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {xBar u : EuclideanSpace ℝ (Fin n)} {i : Fin p} :
    i ∈ dirActiveIndices g xBar u ↔
      g xBar i = 0 ∧ ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ = 0 := by
  simp [dirActiveIndices]

lemma dirActiveIndices_subset {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar u : EuclideanSpace ℝ (Fin n)) : dirActiveIndices g xBar u ⊆ activeIndices g xBar :=
  Finset.filter_subset _ _

/-- Extremal maximum inner product `max {⟪ξ, u⟫ | ξ ∈ ∂²φ(xBar)(u)} = ⟪ξ*, u⟫`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxSecondOrderInner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H → ℝ) (xBar u : H) : ℝ :=
  sSup ((fun ξ : H ↦ ⟪ξ, u⟫_ℝ) ''
    VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar (gradient φ xBar) u)

lemma maxSecondOrderInner_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H → ℝ) (xBar u : H) :
    maxSecondOrderInner φ xBar u =
      sSup ((fun ξ : H ↦ ⟪ξ, u⟫_ℝ) ''
        VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar
          (gradient φ xBar) u) := rfl

/-- Extremal minimum inner product `min {⟪ξ, u⟫ | ξ ∈ ∂²φ(xBar)(u)} = ⟪ξ_*, u⟫`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def minSecondOrderInner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H → ℝ) (xBar u : H) : ℝ :=
  sInf ((fun ξ : H ↦ ⟪ξ, u⟫_ℝ) ''
    VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar (gradient φ xBar) u)

lemma minSecondOrderInner_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H → ℝ) (xBar u : H) :
    minSecondOrderInner φ xBar u =
      sInf ((fun ξ : H ↦ ⟪ξ, u⟫_ℝ) ''
        VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar
          (gradient φ xBar) u) := rfl

theorem exists_eq_maxSecondOrderInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ) (xBar u : H) :
    ∃ ξ ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar
        (gradient φ xBar) u,
      ⟪ξ, u⟫_ℝ = maxSecondOrderInner φ xBar u ∧
      ∀ η ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar
        (gradient φ xBar) u, ⟪η, u⟫_ℝ ≤ ⟪ξ, u⟫_ℝ := by
  obtain ⟨ξ, hξ, hmax⟩ :=
    VariationalAnalysis.exists_mem_innerSecondOrderSubdiff_isMaxOn hφ.1.contDiffAt (hφ.2 xBar) u u
  have hsSup : maxSecondOrderInner φ xBar u = ⟪ξ, u⟫_ℝ := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨⟪ξ, u⟫_ℝ, ⟨ξ, hξ, rfl⟩⟩ ?_
      rintro _ ⟨η, hη, rfl⟩
      exact hmax η hη
    · refine le_csSup ?_ ⟨ξ, hξ, rfl⟩
      exact ⟨⟪ξ, u⟫_ℝ, by rintro _ ⟨η, hη, rfl⟩; exact hmax η hη⟩
  exact ⟨ξ, hξ, hsSup.symm, hmax⟩

theorem exists_eq_minSecondOrderInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ) (xBar u : H) :
    ∃ ξ ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar
        (gradient φ xBar) u,
      ⟪ξ, u⟫_ℝ = minSecondOrderInner φ xBar u ∧
      ∀ η ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar
        (gradient φ xBar) u, ⟪ξ, u⟫_ℝ ≤ ⟪η, u⟫_ℝ := by
  obtain ⟨ξ, hξ, hmin⟩ :=
    VariationalAnalysis.exists_mem_innerSecondOrderSubdiff_isMinOn hφ.1.contDiffAt (hφ.2 xBar) u u
  have hsInf : minSecondOrderInner φ xBar u = ⟪ξ, u⟫_ℝ := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ?_ ⟨ξ, hξ, rfl⟩
      exact ⟨⟪ξ, u⟫_ℝ, by rintro _ ⟨η, hη, rfl⟩; exact hmin η hη⟩
    · refine le_csInf ⟨⟪ξ, u⟫_ℝ, ⟨ξ, hξ, rfl⟩⟩ ?_
      rintro _ ⟨η, hη, rfl⟩
      exact hmin η hη
  exact ⟨ξ, hξ, hsInf.symm, hmin⟩

theorem le_maxSecondOrderInner_of_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ) {xBar u η : H}
    (hη : η ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar
      (gradient φ xBar) u) :
    ⟪η, u⟫_ℝ ≤ maxSecondOrderInner φ xBar u := by
  obtain ⟨ξ, _, hξeq, hmax⟩ := exists_eq_maxSecondOrderInner hφ xBar u
  exact hξeq ▸ hmax η hη

theorem minSecondOrderInner_le_of_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ) {xBar u η : H}
    (hη : η ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar
      (gradient φ xBar) u) :
    minSecondOrderInner φ xBar u ≤ ⟪η, u⟫_ℝ := by
  obtain ⟨ξ, _, hξeq, hmin⟩ := exists_eq_minSecondOrderInner hφ xBar u
  exact hξeq ▸ hmin η hη

theorem minSecondOrderInner_le_maxSecondOrderInner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ) (xBar u : H) :
    minSecondOrderInner φ xBar u ≤ maxSecondOrderInner φ xBar u := by
  obtain ⟨η, hη⟩ :=
    VariationalAnalysis.nonempty_innerSecondOrderSubdiff_coe hφ.1.contDiffAt (hφ.2 xBar) u
  exact (minSecondOrderInner_le_of_mem hφ hη).trans (le_maxSecondOrderInner_of_mem hφ hη)

@[simp]
lemma maxSecondOrderInner_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ) (xBar : H) :
    maxSecondOrderInner φ xBar 0 = 0 := by
  obtain ⟨ξ, _, hξ, _⟩ := exists_eq_maxSecondOrderInner hφ xBar 0
  rw [← hξ, inner_zero_right]

@[simp]
lemma minSecondOrderInner_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ) (xBar : H) :
    minSecondOrderInner φ xBar 0 = 0 := by
  obtain ⟨ξ, _, hξ, _⟩ := exists_eq_minSecondOrderInner hφ xBar 0
  rw [← hξ, inner_zero_right]

/-- Second-order pair `F²_l(u, v) = (⟪∇f_l(xBar), u⟫, ⟪∇f_l(xBar), v⟫ + max_{∂²f_l} ⟨·, u⟩)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def F2 {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xBar u v : EuclideanSpace ℝ (Fin n)) (l : Fin m) : ℝ × ℝ :=
  (⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ,
   ⟪gradient (fun x ↦ f x l) xBar, v⟫_ℝ + maxSecondOrderInner (fun x ↦ f x l) xBar u)

lemma F2_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xBar u v : EuclideanSpace ℝ (Fin n)) (l : Fin m) :
    F2 f xBar u v l =
      (⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ,
       ⟪gradient (fun x ↦ f x l) xBar, v⟫_ℝ + maxSecondOrderInner (fun x ↦ f x l) xBar u) := rfl

/-- Second-order pair `G²_i(u, v) = (⟪∇g_i(xBar), u⟫, ⟪∇g_i(xBar), v⟫ + max_{∂²g_i} ⟨·, u⟩)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def G2 {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar u v : EuclideanSpace ℝ (Fin n)) (i : Fin p) : ℝ × ℝ :=
  (⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ,
   ⟪gradient (fun x ↦ g x i) xBar, v⟫_ℝ + maxSecondOrderInner (fun x ↦ g x i) xBar u)

lemma G2_def {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar u v : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    G2 g xBar u v i =
      (⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ,
       ⟪gradient (fun x ↦ g x i) xBar, v⟫_ℝ + maxSecondOrderInner (fun x ↦ g x i) xBar u) := rfl

/-- Lower second-order pair
`F^{2-}_l(u, v) = (⟪∇f_l(xBar), u⟫, ⟪∇f_l(xBar), v⟫ + min_{∂²f_l} ⟨·, u⟩)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def F2Minus {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xBar u v : EuclideanSpace ℝ (Fin n)) (l : Fin m) : ℝ × ℝ :=
  (⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ,
   ⟪gradient (fun x ↦ f x l) xBar, v⟫_ℝ + minSecondOrderInner (fun x ↦ f x l) xBar u)

/-- Lower second-order pair
`G^{2-}_i(u, v) = (⟪∇g_i(xBar), u⟫, ⟪∇g_i(xBar), v⟫ + min_{∂²g_i} ⟨·, u⟩)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def G2Minus {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar u v : EuclideanSpace ℝ (Fin n)) (i : Fin p) : ℝ × ℝ :=
  (⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ,
   ⟪gradient (fun x ↦ g x i) xBar, v⟫_ℝ + minSecondOrderInner (fun x ↦ g x i) xBar u)

/-- Second-order upper linearized cone
`L²(X; xBar, u) = {v | ∀ i ∈ I(xBar), G²_i(u, v) ≦_lex (0, 0)}`. -/
@[expose, nolint defsWithUnderscore]
def L2 {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar u : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∀ i ∈ activeIndices g xBar, lexLE (G2 g xBar u v i) (0, 0)}

/-- Second-order lower linearized cone `L^{2-}(X; xBar, u) =
{v | ∀ i ∈ I(xBar), G^{2-}_i(u, v) ≦_lex (0, 0)}`. -/
@[expose, nolint defsWithUnderscore]
def L2Minus {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar u : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∀ i ∈ activeIndices g xBar, lexLE (G2Minus g xBar u v i) (0, 0)}

lemma L2_subset_L2Minus {n p : ℕ} {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    (hg : ∀ i, IsC11 (fun x ↦ g x i)) (xBar u : EuclideanSpace ℝ (Fin n)) :
    L2 g xBar u ⊆ L2Minus g xBar u := fun v hv i hi ↦ by
  rcases hv i hi with hlt | ⟨heq, hle⟩
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    dsimp only [G2, G2Minus] at hle ⊢
    linarith [minSecondOrderInner_le_maxSecondOrderInner (hg i) xBar u]

end ProblemData

section AbadieCQ

private lemma hasDerivAt_comp_line {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : H) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • (y - x))) (⟪gradient φ (x + s • (y - x)), y - x⟫_ℝ) s := by
  have hf : HasFDerivAt φ (innerSL ℝ (gradient φ (x + s • (y - x)))) (x + s • (y - x)) := by
    have hd := (hφ.differentiable one_ne_zero (x + s • (y - x))).hasFDerivAt
    rwa [show innerSL ℝ (gradient φ (x + s • (y - x))) = fderiv ℝ φ (x + s • (y - x)) by
      change (InnerProductSpace.toDual ℝ H)
          ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ φ (x + s • (y - x)))) = _
      simp]
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) s := by
    simpa only [zero_add, one_smul] using ((hasDerivAt_id' s).smul_const (y - x)).const_add x
  have hcomp := hf.comp_hasDerivAt s hl
  simpa only [Function.comp_def, innerSL_apply_apply] using hcomp

/-- Mean-value theorem along the segment `[x, y]` producing `θ ∈ (0, 1)` with
`φ y - φ x = ⟪∇φ (x + θ • (y - x)), y - x⟫`. -/
lemma exists_mvt_gradient_open {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : H) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, φ y - φ x = ⟪gradient φ (x + θ • (y - x)), y - x⟫_ℝ := by
  let ψ : ℝ → ℝ := fun t ↦ φ (x + t • (y - x))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (⟪gradient φ (x + t • (y - x)), y - x⟫_ℝ) t :=
    fun t _ ↦ hasDerivAt_comp_line hφ x y t
  obtain ⟨θ, hθ_ioo, hθ_eq⟩ := exists_hasDerivAt_eq_slope ψ _ zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  have hψ1 : ψ 1 = φ y := by simp [ψ]
  have hψ0 : ψ 0 = φ x := by simp [ψ]
  rw [hψ1, hψ0, sub_zero, div_one] at hθ_eq
  exact ⟨θ, hθ_ioo, hθ_eq.symm⟩

/-- Second-order Taylor bound from below along `[x, x + t • u]` for `t > 0` and `φ ∈ C^{1,1}`:
there exist `σ ∈ segment ℝ x (x + t • u)` and `ζ ∈ ∂²φ(σ)(u)` with
`φ (x + t • u) - φ x - t * ⟪∇φ(x), u⟫ ≥ (1 / 2) * t ^ 2 * ⟪ζ, u⟫`. -/
lemma exists_secondOrderTaylor_lower_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ)
    (x u : H) {t : ℝ} (ht : 0 < t) :
    ∃ σ ∈ segment ℝ x (x + t • u),
      ∃ ζ ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal)) σ
        (gradient φ σ) u,
      (1 / 2 : ℝ) * t ^ 2 * ⟪ζ, u⟫_ℝ ≤ φ (x + t • u) - φ x - t * ⟪gradient φ x, u⟫_ℝ := by
  obtain ⟨_, _, _, _, σ, hσ, z', hz', hle, _⟩ := secondOrderTaylor_inequality hφ x (x + t • u)
  have hsub : (x + t • u) - x = t • u := by abel
  rw [hsub] at hz' hle
  have hhom :
      VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal)) σ (gradient φ σ)
        (t • u) =
      t • VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal)) σ
        (gradient φ σ) u :=
    (secondOrderSubdiff_properties hφ σ).1 t ht.le u
  rw [hhom] at hz'
  obtain ⟨ζ, hζ, rfl⟩ := hz'
  refine ⟨σ, hσ, ζ, hζ, ?_⟩
  have h1 : (1 / 2 : ℝ) * ⟪t • ζ, t • u⟫_ℝ = (1 / 2 : ℝ) * t ^ 2 * ⟪ζ, u⟫_ℝ := by
    rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
  have h2 : ⟪gradient φ x, t • u⟫_ℝ = t * ⟪gradient φ x, u⟫_ℝ := inner_smul_right _ _ _
  linarith

/-- Symmetric upper second-order Taylor bound along `[x, x + t • u]` for `t > 0` and `φ ∈ C^{1,1}`.
-/
lemma exists_secondOrderTaylor_upper_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ)
    (x u : H) {t : ℝ} (ht : 0 < t) :
    ∃ σ ∈ segment ℝ x (x + t • u),
      ∃ ζ ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal)) σ
        (gradient φ σ) u,
      φ (x + t • u) - φ x - t * ⟪gradient φ x, u⟫_ℝ ≤ (1 / 2 : ℝ) * t ^ 2 * ⟪ζ, u⟫_ℝ := by
  obtain ⟨σ, hσ, z, hz, _, _, _, _, _, hge⟩ := secondOrderTaylor_inequality hφ x (x + t • u)
  have hsub : (x + t • u) - x = t • u := by abel
  rw [hsub] at hz hge
  have hhom :
      VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal)) σ (gradient φ σ)
        (t • u) =
      t • VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal)) σ
        (gradient φ σ) u :=
    (secondOrderSubdiff_properties hφ σ).1 t ht.le u
  rw [hhom] at hz
  obtain ⟨ζ, hζ, rfl⟩ := hz
  refine ⟨σ, hσ, ζ, hζ, ?_⟩
  have h1 : (1 / 2 : ℝ) * ⟪t • ζ, t • u⟫_ℝ = (1 / 2 : ℝ) * t ^ 2 * ⟪ζ, u⟫_ℝ := by
    rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
  have h2 : ⟪gradient φ x, t • u⟫_ℝ = t * ⟪gradient φ x, u⟫_ℝ := inner_smul_right _ _ _
  linarith

/-- **Proposition 3.1 (`main.tex:321-324`)**: For any `xBar ∈ X` and `u ∈ ℝⁿ`,
`T²(X; xBar, u) ⊆ L^{2-}(X; xBar, u)`. -/
theorem secondOrderTangent_subset_L2Minus {n p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    (hg : ∀ i, IsC11 (fun x ↦ g x i)) (xBar u : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.secondOrderTangentSet (feasibleSet g) xBar u ⊆
      L2Minus g xBar u := by
  intro v hv
  rw [VariationalAnalysis.mem_secondOrderTangentSet_iff] at hv
  rcases hv with ⟨tSeq, vSeq, ht_pos, ht_lim, hv_lim, hmem⟩
  intro i hi
  have hgi0 : g xBar i = 0 := mem_activeIndices_iff.1 hi
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    xBar + tSeq k • u + (tSeq k ^ 2 / 2) • vSeq k
  have hmem' (k : ℕ) : xSeq k ∈ feasibleSet g := by
    convert hmem k using 3
    ring
  have hx_lim : Tendsto xSeq atTop (𝓝 xBar) := by
    have h1 := (ht_lim.smul_const u).add (((ht_lim.pow 2).div_const 2).smul hv_lim)
    simpa only [xSeq, zero_pow two_ne_zero, zero_smul, zero_div, add_zero, add_assoc] using
      (tendsto_const_nhds (x := xBar)).add h1
  have hgu_le : ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ ≤ 0 := by
    have hex_mvt : ∀ k : ℕ, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        g (xSeq k) i - g xBar i =
          ⟪gradient (fun x ↦ g x i) (xBar + θ • (xSeq k - xBar)), xSeq k - xBar⟫_ℝ :=
      fun k ↦ exists_mvt_gradient_open (hg i).1 xBar (xSeq k)
    choose θSeq hθ_mem hθ_eq using hex_mvt
    let ptSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xBar + θSeq k • (xSeq k - xBar)
    have hpt_lim : Tendsto ptSeq atTop (𝓝 xBar) := by
      have hdiff_lim : Tendsto (fun k ↦ θSeq k • (xSeq k - xBar)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa [sub_self] using (hx_lim.sub (tendsto_const_nhds (x := xBar))).norm)
        rw [norm_smul, Real.norm_of_nonneg (hθ_mem k).1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) (hθ_mem k).2.le
      simpa only [ptSeq, add_zero] using (tendsto_const_nhds (x := xBar)).add hdiff_lim
    have hdir_lim : Tendsto (fun k ↦ u + (tSeq k / 2) • vSeq k) atTop (𝓝 u) := by
      have h0 := (ht_lim.div_const 2).smul hv_lim
      simpa only [zero_div, zero_smul, add_zero] using (tendsto_const_nhds (x := u)).add h0
    have hgrad_cont : Continuous (gradient (fun x ↦ g x i)) := (hg i).2.continuous
    have hinn_lim : Tendsto (fun k ↦
        ⟪gradient (fun x ↦ g x i) (ptSeq k), u + (tSeq k / 2) • vSeq k⟫_ℝ)
        atTop (𝓝 ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ) :=
      (hgrad_cont.continuousAt.tendsto.comp hpt_lim).inner hdir_lim
    refine le_of_tendsto hinn_lim (Eventually.of_forall fun k ↦ ?_)
    have hx_sub : xSeq k - xBar = tSeq k • (u + (tSeq k / 2) • vSeq k) := by
      have h1 : xSeq k - xBar = tSeq k • u + (tSeq k ^ 2 / 2) • vSeq k := by
        dsimp [xSeq]; abel
      rw [h1, smul_add, smul_smul]; congr 1
      ring_nf
    have hgk_le : g (xSeq k) i - g xBar i ≤ 0 := by linarith [(hmem' k) i]
    have hmvt : tSeq k * ⟪gradient (fun x ↦ g x i) (ptSeq k), u + (tSeq k / 2) • vSeq k⟫_ℝ ≤ 0 := by
      have heq : g (xSeq k) i - g xBar i =
          ⟪gradient (fun x ↦ g x i) (ptSeq k), xSeq k - xBar⟫_ℝ := hθ_eq k
      rw [hx_sub, inner_smul_right] at heq
      linarith
    exact nonpos_of_mul_nonpos_right hmvt (ht_pos k)
  rw [G2Minus, lexLE_zero_iff]
  refine ⟨hgu_le, fun hgu0 ↦ ?_⟩
  have hex_mvt2 : ∀ k : ℕ, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      g (xSeq k) i - g (xBar + tSeq k • u) i =
        ⟪gradient (fun x ↦ g x i) ((xBar + tSeq k • u) + γ • (xSeq k - (xBar + tSeq k • u))),
          xSeq k - (xBar + tSeq k • u)⟫_ℝ :=
    fun k ↦ exists_mvt_gradient_open (hg i).1 (xBar + tSeq k • u) (xSeq k)
  choose γSeq hγ_mem hγ_eq using hex_mvt2
  let γPt : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    (xBar + tSeq k • u) + γSeq k • (xSeq k - (xBar + tSeq k • u))
  have hγPt_lim : Tendsto γPt atTop (𝓝 xBar) := by
    have h1 : Tendsto (fun k ↦ xBar + tSeq k • u) atTop (𝓝 xBar) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := xBar)).add (ht_lim.smul_const u)
    have hdiff : Tendsto (fun k ↦ γSeq k • (xSeq k - (xBar + tSeq k • u))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa [sub_self] using (hx_lim.sub h1).norm)
      rw [norm_smul, Real.norm_of_nonneg (hγ_mem k).1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (hγ_mem k).2.le
    simpa only [γPt, add_zero] using h1.add hdiff
  have hex_tay : ∀ k : ℕ, ∃ σ ∈ segment ℝ xBar (xBar + tSeq k • u),
      ∃ ζ ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (g y i : EReal)) σ
        (gradient (fun x ↦ g x i) σ) u,
      (1 / 2 : ℝ) * tSeq k ^ 2 * ⟪ζ, u⟫_ℝ ≤
        g (xBar + tSeq k • u) i - g xBar i - tSeq k * ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ :=
    fun k ↦ exists_secondOrderTaylor_lower_step (hg i) xBar u (ht_pos k)
  choose σSeq hσ_mem ζSeq hζ_mem htay_le using hex_tay
  have hσ_lim : Tendsto σSeq atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa [zero_mul] using ht_lim.mul_const ‖u‖)
    rcases hσ_mem k with ⟨a, b, ha, hb, hab, heq⟩
    have hsub : σSeq k - xBar = b • (tSeq k • u) := by
      have : a • xBar + b • (xBar + tSeq k • u) = (a + b) • xBar + b • (tSeq k • u) := by
        rw [smul_add, add_smul]; abel
      rw [hab, one_smul] at this
      rw [← heq, this, add_sub_cancel_left]
    have htk_pos := ht_pos k
    rw [hsub, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg htk_pos.le]
    have hb1 : b ≤ 1 := by linarith
    calc b * (tSeq k * ‖u‖) ≤ 1 * (tSeq k * ‖u‖) :=
          mul_le_mul_of_nonneg_right hb1 (by positivity)
      _ = tSeq k * ‖u‖ := one_mul _
  obtain ⟨U, hU, R, hR0, hbd⟩ :=
    ((secondOrderSubdiff_properties (hg i) xBar).2.2 u).1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ_lim.eventually hU)
  let tail : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ζSeq (k + N)
  have htail_bd : ∀ k, tail k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbd (σSeq (k + N)) (hN (k + N) (Nat.le_add_left N k)) (tail k) (hζ_mem (k + N))
  obtain ⟨ζBar, _, φ, hφ_mono, hζ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq htail_bd
  let ψ : ℕ → ℕ := fun k ↦ φ k + N
  have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) N
  have hζBar_mem : ζBar ∈ VariationalAnalysis.innerSecondOrderSubdiff
      (fun y ↦ (g y i : EReal)) xBar (gradient (fun x ↦ g x i) xBar) u :=
    ((secondOrderSubdiff_properties (hg i) xBar).2.2 u).2 (σSeq ∘ ψ) (ζSeq ∘ ψ) ζBar
      (hσ_lim.comp hψ_mono.tendsto_atTop) hζ_lim (fun k ↦ hζ_mem (ψ k))
  have hcomb_lim : Tendsto (fun k ↦
      ⟪gradient (fun x ↦ g x i) (γPt (ψ k)), vSeq (ψ k)⟫_ℝ + ⟪ζSeq (ψ k), u⟫_ℝ)
      atTop (𝓝 (⟪gradient (fun x ↦ g x i) xBar, v⟫_ℝ + ⟪ζBar, u⟫_ℝ)) := by
    have hgrad_cont : Continuous (gradient (fun x ↦ g x i)) := (hg i).2.continuous
    have h1 := ((hgrad_cont.continuousAt.tendsto.comp
      (hγPt_lim.comp hψ_mono.tendsto_atTop)).inner (𝕜 := ℝ) (hv_lim.comp hψ_mono.tendsto_atTop))
    have h2 := hζ_lim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u))
    exact h1.add h2
  have hcomb_le : ⟪gradient (fun x ↦ g x i) xBar, v⟫_ℝ + ⟪ζBar, u⟫_ℝ ≤ 0 := by
    refine le_of_tendsto hcomb_lim (Eventually.of_forall fun k ↦ ?_)
    let m : ℕ := ψ k
    have hsub_t : xSeq m - (xBar + tSeq m • u) = (tSeq m ^ 2 / 2) • vSeq m := by
      dsimp [xSeq]; abel
    have h1 : g (xSeq m) i - g (xBar + tSeq m • u) i =
        (1 / 2 : ℝ) * tSeq m ^ 2 * ⟪gradient (fun x ↦ g x i) (γPt m), vSeq m⟫_ℝ := by
      have heq : g (xSeq m) i - g (xBar + tSeq m • u) i =
          ⟪gradient (fun x ↦ g x i) (γPt m), xSeq m - (xBar + tSeq m • u)⟫_ℝ := hγ_eq m
      rw [hsub_t, inner_smul_right] at heq
      rw [heq]; ring
    have h2 := htay_le m
    rw [hgu0, mul_zero, sub_zero] at h2
    have hgk_le : g (xSeq m) i - g xBar i ≤ 0 := by linarith [(hmem' m) i]
    have hhalf_pos : 0 < (1 / 2 : ℝ) * tSeq m ^ 2 := by positivity [ht_pos m]
    have hmul_le : (1 / 2 : ℝ) * tSeq m ^ 2 *
        (⟪gradient (fun x ↦ g x i) (γPt m), vSeq m⟫_ℝ + ⟪ζSeq m, u⟫_ℝ) ≤ 0 := by
      linarith
    exact nonpos_of_mul_nonpos_right hmul_le hhalf_pos
  have hmin_le := minSecondOrderInner_le_of_mem (hg i) hζBar_mem
  linarith

/-- **Definition 3.2 (`main.tex:365-369`)**: `xBar ∈ feasibleSet g` satisfies the Abadie
second-order constraint qualification `(ASCQ)` with respect to direction `u` if
`L²(X; xBar, u) ⊆ T²(X; xBar, u)`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesASOCQ {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar u : EuclideanSpace ℝ (Fin n)) : Prop :=
  L2 g xBar u ⊆ VariationalAnalysis.secondOrderTangentSet (feasibleSet g) xBar u

/-- First-order Abadie constraint qualification `(ACQ)` at `xBar`:
`{v | ∀ i ∈ I(xBar), ⟪∇g_i(xBar), v⟫ ≤ 0} ⊆ T(X; xBar)`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesACQ {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  {v | ∀ i ∈ activeIndices g xBar, ⟪gradient (fun x ↦ g x i) xBar, v⟫_ℝ ≤ 0} ⊆
    posTangentConeAt (feasibleSet g) xBar

/-- Remark 3.3: `(ASCQ)` at `xBar` with respect to `u = 0` is equivalent to the classical
first-order Abadie constraint qualification `(ACQ)` at `xBar`. -/
theorem satisfiesASOCQ_zero_iff_satisfiesACQ {n p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hg : ∀ i, IsC11 (fun x ↦ g x i))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    SatisfiesASOCQ g xBar 0 ↔ SatisfiesACQ g xBar := by
  have hL2 : L2 g xBar 0 =
      {v | ∀ i ∈ activeIndices g xBar, ⟪gradient (fun x ↦ g x i) xBar, v⟫_ℝ ≤ 0} := by
    ext v
    simp only [L2, G2, Set.mem_ofPred_eq, inner_zero_right, maxSecondOrderInner_zero (hg _),
      add_zero, lexLE_zero_iff, le_refl, true_and, forall_true_left]
  have hT2 : VariationalAnalysis.secondOrderTangentSet (feasibleSet g) xBar 0 =
      posTangentConeAt (feasibleSet g) xBar :=
    VariationalAnalysis.secondOrderTangentSet_zero_eq_posTangentConeAt
      (feasibleSet g) xBar
  rw [SatisfiesASOCQ, SatisfiesACQ, hL2, hT2]

/-- **Theorem 3.4 (`main.tex:373-380`)**: If there exists `wBar : EuclideanSpace ℝ (Fin n)` solving
`⟪∇g_i(xBar), wBar⟫ + max_{∂²g_i} ⟨·, u⟩ < 0` for all `i ∈ I(xBar; u)`, then `(ASCQ)` holds at
`xBar` with respect to `u`. -/
theorem satisfiesASOCQ_of_exists_strict_secondOrder_dir {n p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    (hg : ∀ i, IsC11 (fun x ↦ g x i)) {xBar u : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ feasibleSet g)
    (hw : ∃ wBar : EuclideanSpace ℝ (Fin n), ∀ i ∈ dirActiveIndices g xBar u,
      ⟪gradient (fun x ↦ g x i) xBar, wBar⟫_ℝ + maxSecondOrderInner (fun x ↦ g x i) xBar u < 0) :
    SatisfiesASOCQ g xBar u := by
  obtain ⟨wBar, hw⟩ := hw
  intro v hv
  have hgu_le : ∀ i ∈ activeIndices g xBar, ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ ≤ 0 :=
    fun i hi ↦ (lexLE_zero_iff.1 (hv i hi)).1
  have hstep : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
      xBar + t • u + (t ^ 2 / 2) •
        ((1 / ((k : ℝ) + 1) : ℝ) • wBar + (1 - 1 / ((k : ℝ) + 1) : ℝ) • v) ∈ feasibleSet g := by
    intro k
    let r : ℝ := 1 / ((k : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 := by
      dsimp [r]; rw [div_le_one (by positivity)]; linarith
    let vK : EuclideanSpace ℝ (Fin n) := r • wBar + (1 - r) • v
    have hidx : ∀ i : Fin p, ∃ N : ℕ, ∀ j ≥ N,
        g (xBar + (1 / ((j : ℝ) + 1)) • u + ((1 / ((j : ℝ) + 1)) ^ 2 / 2) • vK) i ≤ 0 := by
      intro i
      let tSeq : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
      have ht_pos : ∀ j : ℕ, 0 < tSeq j := fun _ ↦ by positivity
      have ht_lim : Tendsto tSeq atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
        xBar + tSeq j • u + (tSeq j ^ 2 / 2) • vK
      have hx_lim : Tendsto xSeq atTop (𝓝 xBar) := by
        have h1 := (ht_lim.smul_const u).add (((ht_lim.pow 2).div_const 2).smul_const vK)
        simpa only [xSeq, zero_pow two_ne_zero, zero_smul, zero_div, add_zero, add_assoc] using
          (tendsto_const_nhds (x := xBar)).add h1
      by_cases hi_act : g xBar i = 0
      · have hi_mem : i ∈ activeIndices g xBar := mem_activeIndices_iff.2 hi_act
        by_cases hgu0 : ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ = 0
        · have hi_dir : i ∈ dirActiveIndices g xBar u :=
            mem_dirActiveIndices_iff.2 ⟨hi_act, hgu0⟩
          have hv_ineq : ⟪gradient (fun x ↦ g x i) xBar, v⟫_ℝ +
              maxSecondOrderInner (fun x ↦ g x i) xBar u ≤ 0 :=
            (lexLE_zero_iff.1 (hv i hi_mem)).2 hgu0
          have hvK_lt : ⟪gradient (fun x ↦ g x i) xBar, vK⟫_ℝ +
              maxSecondOrderInner (fun x ↦ g x i) xBar u < 0 := by
            have hlin : ⟪gradient (fun x ↦ g x i) xBar, vK⟫_ℝ =
                r * ⟪gradient (fun x ↦ g x i) xBar, wBar⟫_ℝ +
                  (1 - r) * ⟪gradient (fun x ↦ g x i) xBar, v⟫_ℝ := by
              simp [vK, inner_add_right, inner_smul_right]
            have hw_lt := hw i hi_dir
            nlinarith [sub_nonneg.2 hr_le]
          have hex_mvt2 : ∀ j : ℕ, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
              g (xSeq j) i - g (xBar + tSeq j • u) i =
                ⟪gradient (fun x ↦ g x i)
                    ((xBar + tSeq j • u) + γ • (xSeq j - (xBar + tSeq j • u))),
                  xSeq j - (xBar + tSeq j • u)⟫_ℝ :=
            fun j ↦ exists_mvt_gradient_open (hg i).1 (xBar + tSeq j • u) (xSeq j)
          choose γSeq hγ_mem hγ_eq using hex_mvt2
          let γPt : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
            (xBar + tSeq j • u) + γSeq j • (xSeq j - (xBar + tSeq j • u))
          have hγPt_lim : Tendsto γPt atTop (𝓝 xBar) := by
            have h1 : Tendsto (fun j ↦ xBar + tSeq j • u) atTop (𝓝 xBar) := by
              simpa only [zero_smul, add_zero] using
                (tendsto_const_nhds (x := xBar)).add (ht_lim.smul_const u)
            have hdiff : Tendsto (fun j ↦ γSeq j • (xSeq j - (xBar + tSeq j • u))) atTop (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]
              refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
                (by simpa [sub_self] using (hx_lim.sub h1).norm)
              rw [norm_smul, Real.norm_of_nonneg (hγ_mem j).1.le]
              exact mul_le_of_le_one_left (norm_nonneg _) (hγ_mem j).2.le
            simpa only [γPt, add_zero] using h1.add hdiff
          have hex_tay : ∀ j : ℕ, ∃ σ ∈ segment ℝ xBar (xBar + tSeq j • u),
              ∃ ζ ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (g y i : EReal)) σ
                (gradient (fun x ↦ g x i) σ) u,
              g (xBar + tSeq j • u) i - g xBar i -
                  tSeq j * ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ ≤
                (1 / 2 : ℝ) * tSeq j ^ 2 * ⟪ζ, u⟫_ℝ :=
            fun j ↦ exists_secondOrderTaylor_upper_step (hg i) xBar u (ht_pos j)
          choose σSeq hσ_mem ζSeq hζ_mem htay_ub using hex_tay
          have hσ_lim : Tendsto σSeq atTop (𝓝 xBar) := by
            rw [tendsto_iff_norm_sub_tendsto_zero]
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
              (by simpa [zero_mul] using ht_lim.mul_const ‖u‖)
            rcases hσ_mem j with ⟨a, b, ha, hb, hab, heq⟩
            have hsub : σSeq j - xBar = b • (tSeq j • u) := by
              have : a • xBar + b • (xBar + tSeq j • u) =
                  (a + b) • xBar + b • (tSeq j • u) := by
                rw [smul_add, add_smul]; abel
              rw [hab, one_smul] at this
              rw [← heq, this, add_sub_cancel_left]
            have htj_pos := ht_pos j
            rw [hsub, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg htj_pos.le]
            have hb1 : b ≤ 1 := by linarith
            calc b * (tSeq j * ‖u‖) ≤ 1 * (tSeq j * ‖u‖) :=
                  mul_le_mul_of_nonneg_right hb1 (by positivity)
              _ = tSeq j * ‖u‖ := one_mul _
          obtain ⟨U, hU, R, _, hbd⟩ :=
            ((secondOrderSubdiff_properties (hg i) xBar).2.2 u).1
          let ε : ℝ := -(⟪gradient (fun x ↦ g x i) xBar, vK⟫_ℝ +
              maxSecondOrderInner (fun x ↦ g x i) xBar u) / 2
          have hε : 0 < ε := by dsimp [ε]; linarith
          have hev_grad : ∀ᶠ j in atTop,
              ⟪gradient (fun x ↦ g x i) (γPt j), vK⟫_ℝ <
                ⟪gradient (fun x ↦ g x i) xBar, vK⟫_ℝ + ε :=
            (((hg i).2.continuous.continuousAt.tendsto.comp hγPt_lim).inner (𝕜 := ℝ)
              tendsto_const_nhds).eventually (Iio_mem_nhds (by linarith))
          have hev_ζ : ∀ᶠ j in atTop,
              ⟪ζSeq j, u⟫_ℝ < maxSecondOrderInner (fun x ↦ g x i) xBar u + ε := by
            by_contra hnot
            rw [Filter.not_eventually] at hnot
            obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ_lim.eventually hU)
            have hfreq : ∃ᶠ j in atTop, N ≤ j ∧
                maxSecondOrderInner (fun x ↦ g x i) xBar u + ε ≤ ⟪ζSeq j, u⟫_ℝ := by
              rw [Filter.frequently_atTop] at hnot ⊢
              intro M
              obtain ⟨j, hjM, hj⟩ := hnot (max M N)
              exact ⟨j, (le_max_left M N).trans hjM, ⟨(le_max_right M N).trans hjM, not_lt.1 hj⟩⟩
            obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop hfreq
            have hφ_bd : ∀ j, ζSeq (φ j) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
              fun j ↦ by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact hbd (σSeq (φ j)) (hN (φ j) (hφ_prop j).1) (ζSeq (φ j)) (hζ_mem (φ j))
            obtain ⟨ζBar, _, ψ, hψ_mono, hζ_lim⟩ :=
              (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq hφ_bd
            have hζBar_mem : ζBar ∈ VariationalAnalysis.innerSecondOrderSubdiff
                (fun y ↦ (g y i : EReal)) xBar (gradient (fun x ↦ g x i) xBar) u :=
              ((secondOrderSubdiff_properties (hg i) xBar).2.2 u).2
                (fun j ↦ σSeq (φ (ψ j))) (fun j ↦ ζSeq (φ (ψ j))) ζBar
                (hσ_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hζ_lim
                (fun j ↦ hζ_mem (φ (ψ j)))
            have hlim_inn := hζ_lim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u))
            have hge_inn : maxSecondOrderInner (fun x ↦ g x i) xBar u + ε ≤ ⟪ζBar, u⟫_ℝ :=
              ge_of_tendsto' hlim_inn fun j ↦ (hφ_prop (ψ j)).2
            linarith [le_maxSecondOrderInner_of_mem (hg i) hζBar_mem]
          obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_grad.and hev_ζ)
          refine ⟨N, fun j hj ↦ ?_⟩
          have ⟨hj1, hj2⟩ := hN j hj
          have hsub_t : xSeq j - (xBar + tSeq j • u) = (tSeq j ^ 2 / 2) • vK := by
            dsimp [xSeq]; abel
          have hg1 : g (xSeq j) i - g (xBar + tSeq j • u) i =
              (1 / 2 : ℝ) * tSeq j ^ 2 * ⟪gradient (fun x ↦ g x i) (γPt j), vK⟫_ℝ := by
            have heq : g (xSeq j) i - g (xBar + tSeq j • u) i =
                ⟪gradient (fun x ↦ g x i) (γPt j), xSeq j - (xBar + tSeq j • u)⟫_ℝ := hγ_eq j
            rw [hsub_t, inner_smul_right] at heq
            rw [heq]; ring
          have hg2 := htay_ub j
          rw [hgu0, mul_zero, sub_zero] at hg2
          have hsum_neg : ⟪gradient (fun x ↦ g x i) (γPt j), vK⟫_ℝ + ⟪ζSeq j, u⟫_ℝ ≤ 0 := by
            dsimp [ε] at hj1 hj2; linarith
          have hmul_le : (1 / 2 : ℝ) * tSeq j ^ 2 *
              (⟪gradient (fun x ↦ g x i) (γPt j), vK⟫_ℝ + ⟪ζSeq j, u⟫_ℝ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum_neg
          linarith [hi_act]
        · have hgu_lt : ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ < 0 :=
            lt_of_le_of_ne (hgu_le i hi_mem) hgu0
          have hex_mvt : ∀ j : ℕ, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
              g (xSeq j) i - g xBar i =
                ⟪gradient (fun x ↦ g x i) (xBar + θ • (xSeq j - xBar)), xSeq j - xBar⟫_ℝ :=
            fun j ↦ exists_mvt_gradient_open (hg i).1 xBar (xSeq j)
          choose θSeq hθ_mem hθ_eq using hex_mvt
          let ptSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ xBar + θSeq j • (xSeq j - xBar)
          have hpt_lim : Tendsto ptSeq atTop (𝓝 xBar) := by
            have hdiff_lim : Tendsto (fun j ↦ θSeq j • (xSeq j - xBar)) atTop (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]
              refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
                (by simpa [sub_self] using (hx_lim.sub (tendsto_const_nhds (x := xBar))).norm)
              rw [norm_smul, Real.norm_of_nonneg (hθ_mem j).1.le]
              exact mul_le_of_le_one_left (norm_nonneg _) (hθ_mem j).2.le
            simpa only [ptSeq, add_zero] using (tendsto_const_nhds (x := xBar)).add hdiff_lim
          have hdir_lim : Tendsto (fun j ↦ u + (tSeq j / 2) • vK) atTop (𝓝 u) := by
            have h0 := (ht_lim.div_const 2).smul_const vK
            simpa only [zero_div, zero_smul, add_zero] using (tendsto_const_nhds (x := u)).add h0
          have hinn_lim : Tendsto (fun j ↦
              ⟪gradient (fun x ↦ g x i) (ptSeq j), u + (tSeq j / 2) • vK⟫_ℝ)
              atTop (𝓝 ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ) :=
            (((hg i).2.continuous.continuousAt.tendsto.comp hpt_lim).inner hdir_lim)
          obtain ⟨N, hN⟩ := eventually_atTop.1 (hinn_lim.eventually (Iio_mem_nhds hgu_lt))
          refine ⟨N, fun j hj ↦ ?_⟩
          have hx_sub : xSeq j - xBar = tSeq j • (u + (tSeq j / 2) • vK) := by
            have h1 : xSeq j - xBar = tSeq j • u + (tSeq j ^ 2 / 2) • vK := by
              dsimp [xSeq]; abel
            have hsc : tSeq j ^ 2 / 2 = tSeq j * (tSeq j / 2) := by
              rw [sq, ← mul_div_assoc (tSeq j) (tSeq j) 2]
            rw [h1, smul_add (tSeq j) u ((tSeq j / 2) • vK), smul_smul, hsc]
          have heq : g (xSeq j) i - g xBar i =
              ⟪gradient (fun x ↦ g x i) (ptSeq j), xSeq j - xBar⟫_ℝ := hθ_eq j
          rw [hx_sub, inner_smul_right] at heq
          have hprod : tSeq j *
              ⟪gradient (fun x ↦ g x i) (ptSeq j), u + (tSeq j / 2) • vK⟫_ℝ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (ht_pos j).le (hN j hj).le
          linarith [hi_act]
      · have hgi_lt : g xBar i < 0 := lt_of_le_of_ne (hxBar i) hi_act
        have hg_cont : ContinuousAt (fun x ↦ g x i) xBar := (hg i).1.continuous.continuousAt
        obtain ⟨N, hN⟩ := eventually_atTop.1 ((hg_cont.tendsto.comp hx_lim).eventually
          (Iio_mem_nhds hgi_lt))
        exact ⟨N, fun j hj ↦ (hN j hj).le⟩
    choose N_i hN_i using hidx
    let J : ℕ := max k (Finset.univ.sup N_i) + 1
    have hJk : k < J := by omega
    have hJ_mem : xBar + (1 / ((J : ℝ) + 1)) • u +
        ((1 / ((J : ℝ) + 1)) ^ 2 / 2) • vK ∈ feasibleSet g := fun i ↦
      hN_i i J (Nat.le_succ_of_le ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)))
    refine ⟨1 / ((J : ℝ) + 1), by positivity, ?_, hJ_mem⟩
    have hJ_gt : (k : ℝ) + 1 < (J : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hJk 1
    exact one_div_lt_one_div_of_lt (by positivity) hJ_gt
  choose tSeq ht_pos ht_lt hx_mem using hstep
  refine ⟨tSeq, fun k ↦ (1 / ((k : ℝ) + 1) : ℝ) • wBar + (1 - 1 / ((k : ℝ) + 1) : ℝ) • v,
    ht_pos, ?_, ?_, fun k ↦ by convert hx_mem k using 3; ring⟩
  · exact squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const wBar
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat).smul_const v
    simpa only [zero_smul, sub_zero, one_smul, zero_add] using h1.add h2

end AbadieCQ

end Papers.arxiv_2503_00927
