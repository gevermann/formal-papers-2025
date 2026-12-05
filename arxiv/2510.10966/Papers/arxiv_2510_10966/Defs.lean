module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Frédéric Meunier, Diego
   Moran Ramirez, "Geoffrion's theorem beyond finiteness and rationality", arXiv:2510.10966,
   https://arxiv.org/abs/2510.10966. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.RealPolyhedra
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology

/-!
# Lagrangian Relaxation, Convex-Hull Relaxations, and Weak Ordering (`arXiv:2510.10966`)

This module formalizes the foundational optimization programs, dual functions, optimal-value
quantities, and geometric predicates of Santanu S. Dey, Frédéric Meunier, and Diego A. Morán R.,
*Geoffrion's theorem beyond finiteness and rationality* (`arXiv:2510.10966`), together with the
preliminary weak-duality ordering $v^L \le \bar v^\star \le v^\star$.

## Main declarations

- `Papers.arxiv_2510_10966.masterFeasible`, `Papers.arxiv_2510_10966.masterVal`:
  feasible region and optimal value of the master program `(1)`.
- `Papers.arxiv_2510_10966.geoffrionFeasible`, `Papers.arxiv_2510_10966.geoffrionVal`:
  feasible region and optimal value $v^\star$ of the convex-hull relaxation `(2)`.
- `Papers.arxiv_2510_10966.closedGeoffrionFeasible`,
  `Papers.arxiv_2510_10966.closedGeoffrionVal`,
  `Papers.arxiv_2510_10966.IsClosedGeoffrionOptimal`:
  feasible region, optimal value $\bar v^\star$, and optimality predicate of the closed
  convex-hull relaxation `(3)`.
- `Papers.arxiv_2510_10966.dualFun`, `Papers.arxiv_2510_10966.lagrangianVal`:
  Lagrangian dual function $\mathcal{G}(\lambda)$ and Lagrangian dual value $v^L$.
- `Papers.arxiv_2510_10966.IsLocallyPolyhedral`, `Papers.arxiv_2510_10966.IsRationalSystem`:
  local polyhedrality (via `Convex.IsPolytope`) and rational linear system predicates.
- `Papers.arxiv_2510_10966.lagrangianVal_le_closedGeoffrionVal`,
  `Papers.arxiv_2510_10966.closedGeoffrionVal_le_geoffrionVal`,
  `Papers.arxiv_2510_10966.lagrangianVal_le_closedGeoffrionVal_and_le_geoffrionVal`:
  the ordering $v^L \le \bar v^\star \le v^\star$.

## Source correspondence

- `\label{eq:master}` (`main.tex:110-116`): `Papers.arxiv_2510_10966.masterFeasible`,
  `Papers.arxiv_2510_10966.masterVal`.
- Dual function $\mathcal{G}$ and Lagrangian bound $v^L$ (`main.tex:118-126`):
  `Papers.arxiv_2510_10966.dualFun`, `Papers.arxiv_2510_10966.lagrangianVal`.
- `\label{eq:geoffrion}` (`main.tex:129-136`): `Papers.arxiv_2510_10966.geoffrionFeasible`,
  `Papers.arxiv_2510_10966.geoffrionVal`.
- `\label{eq:geoffrion-closed}` (`main.tex:158-165`):
  `Papers.arxiv_2510_10966.closedGeoffrionFeasible`,
  `Papers.arxiv_2510_10966.closedGeoffrionVal`,
  `Papers.arxiv_2510_10966.IsClosedGeoffrionOptimal`.
- Locally polyhedral definition (`main.tex:272`):
  `Papers.arxiv_2510_10966.IsLocallyPolyhedral` (built on `Convex.IsPolytope`).
- `\label{prop:ineq}` (`main.tex:315-324`):
  `Papers.arxiv_2510_10966.lagrangianVal_le_closedGeoffrionVal`,
  `Papers.arxiv_2510_10966.closedGeoffrionVal_le_geoffrionVal`,
  `Papers.arxiv_2510_10966.lagrangianVal_le_closedGeoffrionVal_and_le_geoffrionVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10966

open Matrix Set

section Programs

variable {m n : ℕ}

/-- The feasible set $\{x \in X \mid A x \ge b\}$ of the master program. -/
def masterFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ X | b ≤ A *ᵥ x}

lemma masterFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ)) :
    masterFeasible A b X = {x ∈ X | b ≤ A *ᵥ x} := by rfl

@[simp]
lemma mem_masterFeasible_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ masterFeasible A b X ↔ x ∈ X ∧ b ≤ A *ᵥ x := by rfl

/-- The optimal value $\inf \{c \cdot x \mid A x \ge b, \, x \in X\} \in \overline{\mathbb{R}}$
of the master program. -/
noncomputable def masterVal (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) : EReal :=
  sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' masterFeasible A b X)

lemma masterVal_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) :
    masterVal A b c X =
      sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' masterFeasible A b X) := by rfl

/-- The feasible set $\{x \in \mathrm{conv}(X) \mid A x \ge b\}$ of Geoffrion's convex-hull
relaxation. -/
def geoffrionFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ convexHull ℝ X | b ≤ A *ᵥ x}

lemma geoffrionFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ)) :
    geoffrionFeasible A b X = {x ∈ convexHull ℝ X | b ≤ A *ᵥ x} := by rfl

@[simp]
lemma mem_geoffrionFeasible_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ geoffrionFeasible A b X ↔ x ∈ convexHull ℝ X ∧ b ≤ A *ᵥ x := by rfl

/-- The optimal value $v^\star = \inf \{c \cdot x \mid A x \ge b, \, x \in \mathrm{conv}(X)\}$
in $\overline{\mathbb{R}}$. -/
noncomputable def geoffrionVal (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) : EReal :=
  sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' geoffrionFeasible A b X)

lemma geoffrionVal_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) :
    geoffrionVal A b c X =
      sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' geoffrionFeasible A b X) := by rfl

/-- The feasible set $\{x \in \overline{\mathrm{conv}}(X) \mid A x \ge b\}$ of the closed
convex-hull relaxation. -/
def closedGeoffrionFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ closure (convexHull ℝ X) | b ≤ A *ᵥ x}

lemma closedGeoffrionFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ)) :
    closedGeoffrionFeasible A b X = {x ∈ closure (convexHull ℝ X) | b ≤ A *ᵥ x} := by rfl

@[simp]
lemma mem_closedGeoffrionFeasible_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ closedGeoffrionFeasible A b X ↔ x ∈ closure (convexHull ℝ X) ∧ b ≤ A *ᵥ x := by rfl

/-- The optimal value
$\bar v^\star = \inf \{c \cdot x \mid A x \ge b, \, x \in \overline{\mathrm{conv}}(X)\}$
in $\overline{\mathbb{R}}$. -/
noncomputable def closedGeoffrionVal (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) : EReal :=
  sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' closedGeoffrionFeasible A b X)

lemma closedGeoffrionVal_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) :
    closedGeoffrionVal A b c X =
      sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
        closedGeoffrionFeasible A b X) := by rfl

/-- A point $x^\star$ is an optimal solution of the closed convex-hull relaxation if it is
feasible and minimizes $c \cdot x$ over all feasible points of the closed convex-hull
relaxation. -/
def IsClosedGeoffrionOptimal (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) (xStar : Fin n → ℝ) : Prop :=
  xStar ∈ closedGeoffrionFeasible A b X ∧
    ∀ x ∈ closedGeoffrionFeasible A b X, c ⬝ᵥ xStar ≤ c ⬝ᵥ x

lemma isClosedGeoffrionOptimal_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) (xStar : Fin n → ℝ) :
    IsClosedGeoffrionOptimal A b c X xStar =
      (xStar ∈ closedGeoffrionFeasible A b X ∧
        ∀ x ∈ closedGeoffrionFeasible A b X, c ⬝ᵥ xStar ≤ c ⬝ᵥ x) := by rfl

@[simp]
lemma isClosedGeoffrionOptimal_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {X : Set (Fin n → ℝ)} {xStar : Fin n → ℝ} :
    IsClosedGeoffrionOptimal A b c X xStar ↔
      xStar ∈ closedGeoffrionFeasible A b X ∧
        ∀ x ∈ closedGeoffrionFeasible A b X, c ⬝ᵥ xStar ≤ c ⬝ᵥ x := by rfl

/-- Characterization of an optimal solution of the closed convex-hull relaxation by attainment
of the optimal value $\bar v^\star$. -/
theorem isClosedGeoffrionOptimal_iff_closedGeoffrionVal_eq
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {X : Set (Fin n → ℝ)} {xStar : Fin n → ℝ} :
    IsClosedGeoffrionOptimal A b c X xStar ↔
      xStar ∈ closedGeoffrionFeasible A b X ∧
        ((c ⬝ᵥ xStar : ℝ) : EReal) = closedGeoffrionVal A b c X := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, le_antisymm ?_ ?_⟩
    · refine le_sInf ?_
      rintro _ ⟨x, hx', rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hmin x hx')
    · exact sInf_le ⟨xStar, hx, rfl⟩
  · rintro ⟨hx, hval⟩
    refine ⟨hx, fun x hx' ↦ ?_⟩
    have hle : ((c ⬝ᵥ xStar : ℝ) : EReal) ≤ ((c ⬝ᵥ x : ℝ) : EReal) := by
      rw [hval]
      exact sInf_le ⟨x, hx', rfl⟩
    exact EReal.coe_le_coe_iff.mp hle

/-- The Lagrangian dual function
$\mathcal{G}(\lambda) = \inf \{c \cdot x + \lambda \cdot (b - A x) \mid x \in X\}
\in \overline{\mathbb{R}}$. -/
noncomputable def dualFun (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) (lam : Fin m → ℝ) : EReal :=
  sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x + lam ⬝ᵥ (b - A *ᵥ x) : ℝ) : EReal)) '' X)

lemma dualFun_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) (lam : Fin m → ℝ) :
    dualFun A b c X lam =
      sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x + lam ⬝ᵥ (b - A *ᵥ x) : ℝ) : EReal)) '' X) := by rfl

/-- The Lagrangian dual value $v^L = \sup \{\mathcal{G}(\lambda) \mid \lambda \in \mathbb{R}_+^m\}
\in \overline{\mathbb{R}}$. -/
noncomputable def lagrangianVal (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) : EReal :=
  sSup (dualFun A b c X '' {lam : Fin m → ℝ | 0 ≤ lam})

lemma lagrangianVal_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) :
    lagrangianVal A b c X =
      sSup (dualFun A b c X '' {lam : Fin m → ℝ | 0 ≤ lam}) := by rfl

/-- A subset $K \subseteq \mathbb{R}^n$ is locally polyhedral if its intersection with every
axis-aligned box $[l, u]$ is a polytope. -/
def IsLocallyPolyhedral (K : Set (Fin n → ℝ)) : Prop :=
  ∀ l u : Fin n → ℝ, Convex.IsPolytope (K ∩ Set.Icc l u)

lemma isLocallyPolyhedral_def (K : Set (Fin n → ℝ)) :
    IsLocallyPolyhedral K = ∀ l u : Fin n → ℝ, Convex.IsPolytope (K ∩ Set.Icc l u) := by rfl

@[simp]
lemma isLocallyPolyhedral_iff {K : Set (Fin n → ℝ)} :
    IsLocallyPolyhedral K ↔ ∀ l u : Fin n → ℝ, Convex.IsPolytope (K ∩ Set.Icc l u) := by rfl

/-- A linear inequality system $A x \ge b$ has rational data if every entry of $A$ and $b$ is a
rational number. -/
def IsRationalSystem (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Prop :=
  (∀ i j, ∃ q : ℚ, A i j = (q : ℝ)) ∧ (∀ i, ∃ q : ℚ, b i = (q : ℝ))

lemma isRationalSystem_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsRationalSystem A b =
      ((∀ i j, ∃ q : ℚ, A i j = (q : ℝ)) ∧ (∀ i, ∃ q : ℚ, b i = (q : ℝ))) := by rfl

@[simp]
lemma isRationalSystem_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} :
    IsRationalSystem A b ↔
      (∀ i j, ∃ q : ℚ, A i j = (q : ℝ)) ∧ (∀ i, ∃ q : ℚ, b i = (q : ℝ)) := by rfl

end Programs

section WeakOrdering

variable {m n : ℕ}

/-- Every feasible point of the master program is feasible for the convex-hull relaxation. -/
theorem masterFeasible_subset_geoffrionFeasible
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (X : Set (Fin n → ℝ)) :
    masterFeasible A b X ⊆ geoffrionFeasible A b X :=
  fun _ ⟨hx, hAx⟩ ↦ ⟨subset_convexHull ℝ X hx, hAx⟩

/-- Every feasible point of the convex-hull relaxation is feasible for the closed convex-hull
relaxation. -/
theorem geoffrionFeasible_subset_closedGeoffrionFeasible
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (X : Set (Fin n → ℝ)) :
    geoffrionFeasible A b X ⊆ closedGeoffrionFeasible A b X :=
  fun _ ⟨hx, hAx⟩ ↦ ⟨subset_closure hx, hAx⟩

/-- Every feasible point of the master program is feasible for the closed convex-hull
relaxation. -/
theorem masterFeasible_subset_closedGeoffrionFeasible
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (X : Set (Fin n → ℝ)) :
    masterFeasible A b X ⊆ closedGeoffrionFeasible A b X :=
  (masterFeasible_subset_geoffrionFeasible A b X).trans
    (geoffrionFeasible_subset_closedGeoffrionFeasible A b X)

/-- The convex-hull relaxation value $v^\star$ is a lower bound on the master optimal value. -/
theorem geoffrionVal_le_masterVal
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) :
    geoffrionVal A b c X ≤ masterVal A b c X :=
  sInf_le_sInf (image_mono (masterFeasible_subset_geoffrionFeasible A b X))

/-- The closed convex-hull relaxation value $\bar v^\star$ is at most the convex-hull relaxation
value $v^\star$. -/
theorem closedGeoffrionVal_le_geoffrionVal
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (X : Set (Fin n → ℝ)) :
    closedGeoffrionVal A b c X ≤ geoffrionVal A b c X :=
  sInf_le_sInf (image_mono (geoffrionFeasible_subset_closedGeoffrionFeasible A b X))

/-- Rewriting the Lagrangian objective $c \cdot x + \lambda \cdot (b - A x)$ as an affine
functional $(c - A^T \lambda) \cdot x + \lambda \cdot b$. -/
lemma lagrangianObj_eq_dotProduct_add
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (lam : Fin m → ℝ) (x : Fin n → ℝ) :
    c ⬝ᵥ x + lam ⬝ᵥ (b - A *ᵥ x) = (c - Aᵀ *ᵥ lam) ⬝ᵥ x + lam ⬝ᵥ b := by
  rw [dotProduct_sub, sub_dotProduct, dotProduct_mulVec, ← mulVec_transpose]
  ring

/-- The infimum of an affine functional $w \cdot x + \alpha$ over $\mathrm{conv}(X)$ equals its
infimum over $X$. -/
theorem sInf_affine_convexHull_eq
    (w : Fin n → ℝ) (α : ℝ) (X : Set (Fin n → ℝ)) :
    sInf ((fun x : Fin n → ℝ ↦ ((w ⬝ᵥ x + α : ℝ) : EReal)) '' convexHull ℝ X) =
      sInf ((fun x : Fin n → ℝ ↦ ((w ⬝ᵥ x + α : ℝ) : EReal)) '' X) := by
  refine le_antisymm (sInf_le_sInf (image_mono (subset_convexHull ℝ X))) (le_sInf ?_)
  rintro _ ⟨x, hx, rfl⟩
  by_cases hbot :
      sInf ((fun y : Fin n → ℝ ↦ ((w ⬝ᵥ y + α : ℝ) : EReal)) '' X) = ⊥
  · rw [hbot]
    exact bot_le
  have hne : X.Nonempty := by
    rcases X.eq_empty_or_nonempty with rfl | hne
    · simp at hx
    · exact hne
  rcases hne with ⟨x₀, hx₀⟩
  have htop :
      sInf ((fun y : Fin n → ℝ ↦ ((w ⬝ᵥ y + α : ℝ) : EReal)) '' X) ≠ ⊤ := by
    intro h
    have hle :
        sInf ((fun y : Fin n → ℝ ↦ ((w ⬝ᵥ y + α : ℝ) : EReal)) '' X) ≤
          ((w ⬝ᵥ x₀ + α : ℝ) : EReal) :=
      sInf_le ⟨x₀, hx₀, rfl⟩
    rw [h] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  lift sInf ((fun y : Fin n → ℝ ↦ ((w ⬝ᵥ y + α : ℝ) : EReal)) '' X) to ℝ
    using ⟨htop, hbot⟩ with r hr
  have hX : X ⊆ {y : Fin n → ℝ | r ≤ w ⬝ᵥ y + α} := by
    intro y hy
    have hle : (r : EReal) ≤ ((w ⬝ᵥ y + α : ℝ) : EReal) := by
      rw [hr]
      exact sInf_le ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mp hle
  have hconv : Convex ℝ {y : Fin n → ℝ | r ≤ w ⬝ᵥ y + α} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change r ≤ w ⬝ᵥ (a • y₁ + b • y₂) + α
    have h1 : r ≤ w ⬝ᵥ y₁ + α := hy₁
    have h2 : r ≤ w ⬝ᵥ y₂ + α := hy₂
    calc
      r = a * r + b * r := by linear_combination -r * hab
      _ ≤ a * (w ⬝ᵥ y₁ + α) + b * (w ⬝ᵥ y₂ + α) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = w ⬝ᵥ (a • y₁ + b • y₂) + (a + b) * α := by
        simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      _ = w ⬝ᵥ (a • y₁ + b • y₂) + α := by rw [hab, one_mul]
  have hx_mem : x ∈ {y : Fin n → ℝ | r ≤ w ⬝ᵥ y + α} :=
    convexHull_min hX hconv hx
  exact EReal.coe_le_coe_iff.mpr hx_mem

/-- The infimum of an affine functional $w \cdot x + \alpha$ over $\overline{\mathrm{conv}}(X)$
equals its infimum over $X$. -/
theorem sInf_affine_closure_convexHull_eq
    (w : Fin n → ℝ) (α : ℝ) (X : Set (Fin n → ℝ)) :
    sInf ((fun x : Fin n → ℝ ↦ ((w ⬝ᵥ x + α : ℝ) : EReal)) '' closure (convexHull ℝ X)) =
      sInf ((fun x : Fin n → ℝ ↦ ((w ⬝ᵥ x + α : ℝ) : EReal)) '' X) := by
  rw [← sInf_affine_convexHull_eq w α X]
  refine le_antisymm (sInf_le_sInf (image_mono subset_closure)) (le_sInf ?_)
  rintro _ ⟨x, hx, rfl⟩
  by_cases hbot :
      sInf ((fun y : Fin n → ℝ ↦ ((w ⬝ᵥ y + α : ℝ) : EReal)) '' convexHull ℝ X) = ⊥
  · rw [hbot]
    exact bot_le
  have hne : (convexHull ℝ X).Nonempty := by
    rcases (convexHull ℝ X).eq_empty_or_nonempty with h | hne
    · simp [h] at hx
    · exact hne
  rcases hne with ⟨x₀, hx₀⟩
  have htop :
      sInf ((fun y : Fin n → ℝ ↦ ((w ⬝ᵥ y + α : ℝ) : EReal)) '' convexHull ℝ X) ≠ ⊤ := by
    intro h
    have hle :
        sInf ((fun y : Fin n → ℝ ↦ ((w ⬝ᵥ y + α : ℝ) : EReal)) '' convexHull ℝ X) ≤
          ((w ⬝ᵥ x₀ + α : ℝ) : EReal) :=
      sInf_le ⟨x₀, hx₀, rfl⟩
    rw [h] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  lift sInf ((fun y : Fin n → ℝ ↦ ((w ⬝ᵥ y + α : ℝ) : EReal)) '' convexHull ℝ X) to ℝ
    using ⟨htop, hbot⟩ with r hr
  have hsub : convexHull ℝ X ⊆ {y : Fin n → ℝ | r ≤ w ⬝ᵥ y + α} := by
    intro y hy
    have hle : (r : EReal) ≤ ((w ⬝ᵥ y + α : ℝ) : EReal) := by
      rw [hr]
      exact sInf_le ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mp hle
  have hclosed : IsClosed {y : Fin n → ℝ | r ≤ w ⬝ᵥ y + α} := by
    have hcont : Continuous (fun y : Fin n → ℝ ↦ w ⬝ᵥ y + α) :=
      (continuous_const.dotProduct continuous_id).add continuous_const
    exact isClosed_le continuous_const hcont
  have hx_mem : x ∈ {y : Fin n → ℝ | r ≤ w ⬝ᵥ y + α} :=
    closure_minimal hsub hclosed hx
  exact EReal.coe_le_coe_iff.mpr hx_mem

/-- The dual function $\mathcal{G}(\lambda)$ is unchanged when $X$ is replaced by
$\mathrm{conv}(X)$. -/
theorem dualFun_convexHull_eq
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ)) (lam : Fin m → ℝ) :
    dualFun A b c (convexHull ℝ X) lam = dualFun A b c X lam := by
  simp only [dualFun_def, lagrangianObj_eq_dotProduct_add]
  exact sInf_affine_convexHull_eq (c - Aᵀ *ᵥ lam) (lam ⬝ᵥ b) X

/-- The dual function $\mathcal{G}(\lambda)$ is unchanged when $X$ is replaced by
$\overline{\mathrm{conv}}(X)$. -/
theorem dualFun_closure_convexHull_eq
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ)) (lam : Fin m → ℝ) :
    dualFun A b c (closure (convexHull ℝ X)) lam = dualFun A b c X lam := by
  simp only [dualFun_def, lagrangianObj_eq_dotProduct_add]
  exact sInf_affine_closure_convexHull_eq (c - Aᵀ *ᵥ lam) (lam ⬝ᵥ b) X

/-- Pointwise weak duality on $\overline{\mathrm{conv}}(X)$: for every feasible point $x$ of
the closed convex-hull relaxation and every multiplier $\lambda \in \mathbb{R}_+^m$,
$\mathcal{G}(\lambda) \le c \cdot x$. -/
theorem dualFun_le_of_mem_closedGeoffrionFeasible
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ closedGeoffrionFeasible A b X)
    {lam : Fin m → ℝ} (hlam : 0 ≤ lam) :
    dualFun A b c X lam ≤ ((c ⬝ᵥ x : ℝ) : EReal) := by
  rw [← dualFun_closure_convexHull_eq A b c X lam, dualFun_def]
  have hmem :
      ((c ⬝ᵥ x + lam ⬝ᵥ (b - A *ᵥ x) : ℝ) : EReal) ∈
        (fun y : Fin n → ℝ ↦ ((c ⬝ᵥ y + lam ⬝ᵥ (b - A *ᵥ y) : ℝ) : EReal)) ''
          closure (convexHull ℝ X) :=
    ⟨x, hx.1, rfl⟩
  refine (sInf_le hmem).trans ?_
  rw [EReal.coe_le_coe_iff]
  have hnonpos : lam ⬝ᵥ (b - A *ᵥ x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (sub_nonpos.mpr (hx.2 i))
  linarith

/-- For every $\lambda \in \mathbb{R}_+^m$, $\mathcal{G}(\lambda) \le \bar v^\star$. -/
theorem dualFun_le_closedGeoffrionVal
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ)) {lam : Fin m → ℝ} (hlam : 0 ≤ lam) :
    dualFun A b c X lam ≤ closedGeoffrionVal A b c X := by
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  exact dualFun_le_of_mem_closedGeoffrionFeasible hx hlam

/-- The Lagrangian dual bound satisfies $v^L \le \bar v^\star$. -/
theorem lagrangianVal_le_closedGeoffrionVal
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ)) :
    lagrangianVal A b c X ≤ closedGeoffrionVal A b c X := by
  refine sSup_le ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact dualFun_le_closedGeoffrionVal A b c X hlam

/-- The Lagrangian dual bound satisfies $v^L \le v^\star$. -/
theorem lagrangianVal_le_geoffrionVal
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ)) :
    lagrangianVal A b c X ≤ geoffrionVal A b c X :=
  (lagrangianVal_le_closedGeoffrionVal A b c X).trans
    (closedGeoffrionVal_le_geoffrionVal A b c X)

/-- The weak-duality ordering $v^L \le \bar v^\star \le v^\star$ always holds. -/
theorem lagrangianVal_le_closedGeoffrionVal_and_le_geoffrionVal
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ)) :
    lagrangianVal A b c X ≤ closedGeoffrionVal A b c X ∧
      closedGeoffrionVal A b c X ≤ geoffrionVal A b c X :=
  ⟨lagrangianVal_le_closedGeoffrionVal A b c X,
    closedGeoffrionVal_le_geoffrionVal A b c X⟩

/-- If $v^\star = -\infty$, then $v^L = \bar v^\star = v^\star = -\infty$. -/
theorem lagrangianVal_eq_closedGeoffrionVal_eq_geoffrionVal_of_eq_bot
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {X : Set (Fin n → ℝ)} (hbot : geoffrionVal A b c X = ⊥) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X ∧
      closedGeoffrionVal A b c X = geoffrionVal A b c X := by
  have h1 := lagrangianVal_le_closedGeoffrionVal A b c X
  have h2 := closedGeoffrionVal_le_geoffrionVal A b c X
  rw [hbot] at h2 ⊢
  have h2' : closedGeoffrionVal A b c X = ⊥ := le_bot_iff.mp h2
  rw [h2'] at h1 ⊢
  exact ⟨le_bot_iff.mp h1, rfl⟩

/-- If $\bar v^\star = -\infty$, then $v^L = \bar v^\star = -\infty$. -/
theorem lagrangianVal_eq_closedGeoffrionVal_of_eq_bot
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {X : Set (Fin n → ℝ)} (hbot : closedGeoffrionVal A b c X = ⊥) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X := by
  have h1 := lagrangianVal_le_closedGeoffrionVal A b c X
  rw [hbot] at h1 ⊢
  exact le_bot_iff.mp h1

/-- Every polytope in $\mathbb{R}^n$ can be represented as a finite half-space intersection
$\{x \in \mathbb{R}^n \mid D x \ge e\}$. -/
theorem exists_matrix_ge_of_isPolytope {P : Set (Fin n → ℝ)} (hP : Convex.IsPolytope P) :
    ∃ (k : ℕ) (D : Matrix (Fin k) (Fin n) ℝ) (e : Fin k → ℝ),
      P = {x : Fin n → ℝ | e ≤ D *ᵥ x} := by
  open scoped Pointwise in
  rcases Convex.isPolytope_iff.mp hP with ⟨V, rfl⟩
  open scoped Pointwise in
  rcases Optimization.exists_halfspacePolyhedron_of_conv_add_cone V ∅ with ⟨k, M, d, hM⟩
  open scoped Pointwise in
  have hM' : convexHull ℝ (V : Set (Fin n → ℝ)) = M.halfspacePolyhedron d := by
    simpa using hM
  refine ⟨k, -M, -d, ?_⟩
  rw [hM']
  ext x
  simp only [Matrix.mem_halfspacePolyhedron_iff, mem_ofPred_eq, neg_mulVec]
  constructor
  · intro hx i
    exact neg_le_neg (hx i)
  · intro hx i
    exact le_of_neg_le_neg (hx i)

end WeakOrdering

end Papers.arxiv_2510_10966

