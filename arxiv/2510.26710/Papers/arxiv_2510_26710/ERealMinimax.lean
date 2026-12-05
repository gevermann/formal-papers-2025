module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Nang Thieu, Nguyen Dong Yen,
   "Minimax Theorems for Possibly Nonconvex Functions", arXiv:2510.26710,
   https://arxiv.org/abs/2510.26710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Data.EReal.Operations

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Extended-Real Minimax Functionals and Saddle-Point Duality

This module develops the extended-real image extrema, maximin/minimax functionals, weak minimax
inequality, saddle-point duality, topological-closure invariance, and real-value bridges
underlying the minimax framework of Nguyen Nang Thieu and Nguyen Dong Yen (`arXiv:2510.26710`):

- **Extended-real set-image suprema and infima** (`erealSupOn`, `erealInfOn`): `EReal`-valued
  suprema and infima of real-valued functions over arbitrary subsets (avoiding real `sSup`/`sInf`
  clamping when slices are unbounded or domains are empty), together with order characterizations,
  attainment at maximizers/minimizers, bridges to real `sSup`/`sInf` under nonemptiness and
  boundedness, invariance under topological closure for continuous functions, additive translation,
  and sign/scaling duality.
- **Extended-real maximin and minimax functionals and saddle-point duality** (`erealMaximinOn`,
  `erealMinimaxOn`): unconditional weak minimax inequality
  $\sup_{y \in Y} \inf_{x \in X} f(x, y) \le \inf_{x \in X} \sup_{y \in Y} f(x, y)$ in `EReal`,
  equivalence between `IsSaddlePointOn` and the two-sided saddle-point inequalities, unconditional
  saddle-value identities at any feasible saddle point, closure invariance in the maximizing
  variable, and bridges to `GameTheory.maximinValue` and `GameTheory.minimaxValue`.

## Main declarations

- `Papers.arxiv_2510_26710.erealSupOn`, `Papers.arxiv_2510_26710.erealInfOn`: extended-real
  supremum and infimum of a real-valued function over a subset, with order, attainment, real
  `sSup`/`sInf`, closure, translation, and scaling API (`erealSupOn_eq_coe_of_isMaxOn`,
  `erealSupOn_eq_coe_sSup`, `erealSupOn_closure_eq`, `erealSupOn_const_add`, `erealSupOn_neg_mul`,
  `erealSupOn_neg_mul_eq_neg_mul_erealInfOn`, `erealInfOn_eq_coe_of_isMinOn`,
  `erealInfOn_eq_coe_sInf`, `erealInfOn_closure_eq`, `erealInfOn_univ_add_right`,
  `erealInfOn_add_const`).
- `Papers.arxiv_2510_26710.erealMaximinOn`, `Papers.arxiv_2510_26710.erealMinimaxOn`,
  `Papers.arxiv_2510_26710.erealMaximinOn_le_erealMinimaxOn`,
  `Papers.arxiv_2510_26710.isSaddlePointOn_iff_forall_le_and_forall_ge`,
  `Papers.arxiv_2510_26710.isSaddlePointOn_iff_isMaxOn_and_isMinOn`,
  `Papers.arxiv_2510_26710.erealMaximinOn_eq_and_erealMinimaxOn_eq_of_isSaddlePointOn`,
  `Papers.arxiv_2510_26710.erealMaximinOn_eq_erealMinimaxOn_of_isSaddlePointOn`,
  `Papers.arxiv_2510_26710.erealMinimaxOn_closure_right`,
  `Papers.arxiv_2510_26710.erealMaximinOn_eq_coe_maximinValue`,
  `Papers.arxiv_2510_26710.erealMinimaxOn_eq_coe_minimaxValue`: extended-real maximin/minimax
  values, weak minimax inequality, saddle-point duality, closure invariance, and real-value
  bridges.

## Source correspondence

Anchored to `Arxiv_Catania_p2_251030a.tex`:

- `\label{minimax_eq}`: `erealMaximinOn`, `erealMinimaxOn`,
  `erealMaximinOn_eq_erealMinimaxOn_of_isSaddlePointOn`,
  `erealMaximinOn_eq_coe_maximinValue`, `erealMinimaxOn_eq_coe_minimaxValue`.
- `\label{minimax_ine}`: `erealMaximinOn_le_erealMinimaxOn`.
- `\label{saddle_point}`: `isSaddlePointOn_iff_forall_le_and_forall_ge`,
  `isSaddlePointOn_iff_isMaxOn_and_isMinOn`.
- `\label{minimax_eq1c}`: `erealMaximinOn_eq_and_erealMinimaxOn_eq_of_isSaddlePointOn`.
- `\label{Sect-2}` (closure and empty-set remarks): `erealSupOn_empty`, `erealInfOn_empty`,
  `erealSupOn_closure_eq`, `erealInfOn_closure_eq`, `erealMinimaxOn_empty_right`,
  `erealMinimaxOn_closure_right`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_26710

open GameTheory

/-! ### Extended-real image supremum and infimum -/

section ERealSupInf

/-- Extended-real supremum $\sup_{y \in Y} g(y) \in [-\infty, +\infty]$ of a real-valued function
$g : \beta \to \mathbb{R}$ over a subset $Y \subseteq \beta$, defined as the `EReal` supremum of the
coerced set image. -/
noncomputable def erealSupOn {β : Type*} (Y : Set β) (g : β → ℝ) : EReal :=
  sSup ((fun y ↦ (g y : EReal)) '' Y)

/-- Definitional unfolding of `erealSupOn`. -/
theorem erealSupOn_def {β : Type*} (Y : Set β) (g : β → ℝ) :
    erealSupOn Y g = sSup ((fun y ↦ (g y : EReal)) '' Y) :=
  rfl

/-- The extended-real supremum of any real-valued function over the empty set is `⊥` ($-\infty$). -/
@[simp, grind =]
theorem erealSupOn_empty {β : Type*} (g : β → ℝ) :
    erealSupOn (∅ : Set β) g = ⊥ := by
  simp [erealSupOn_def]

/-- The extended-real supremum over a singleton $\{y\}$ equals $(g(y) : \mathrm{EReal})$. -/
@[simp, grind =]
theorem erealSupOn_singleton {β : Type*} (y : β) (g : β → ℝ) :
    erealSupOn {y} g = (g y : EReal) := by
  simp [erealSupOn_def]

/-- Every element $y \in Y$ satisfies $(g(y) : \mathrm{EReal}) \le \sup_{Y} g$. -/
theorem le_erealSupOn_of_mem {β : Type*} {Y : Set β} {g : β → ℝ} {y : β} (hy : y ∈ Y) :
    (g y : EReal) ≤ erealSupOn Y g :=
  le_sSup ⟨y, hy, rfl⟩

/-- Least-upper-bound characterization of `erealSupOn`: $\sup_{y \in Y} g(y) \le c$ if and only
if $(g(y) : \mathrm{EReal}) \le c$ for every $y \in Y$. -/
theorem erealSupOn_le_iff {β : Type*} {Y : Set β} {g : β → ℝ} {c : EReal} :
    erealSupOn Y g ≤ c ↔ ∀ y ∈ Y, (g y : EReal) ≤ c := by
  rw [erealSupOn_def, sSup_le_iff]
  simp

/-- Strict lower-bound characterization of `erealSupOn`: $c < \sup_{y \in Y} g(y)$ if and only
if $c < (g(y) : \mathrm{EReal})$ for some $y \in Y$. -/
theorem lt_erealSupOn_iff {β : Type*} {Y : Set β} {g : β → ℝ} {c : EReal} :
    c < erealSupOn Y g ↔ ∃ y ∈ Y, c < (g y : EReal) := by
  rw [erealSupOn_def, lt_sSup_iff]
  simp

/-- The extended-real supremum of $g$ over $Y$ is distinct from `⊥` if and only if $Y$ is
nonempty. -/
theorem erealSupOn_ne_bot_iff {β : Type*} {Y : Set β} {g : β → ℝ} :
    erealSupOn Y g ≠ ⊥ ↔ Y.Nonempty := by
  rw [← bot_lt_iff_ne_bot, lt_erealSupOn_iff]
  simp [Set.Nonempty]

/-- Domain monotonicity of `erealSupOn`: if $Y_1 \subseteq Y_2$, then
$\sup_{Y_1} g \le \sup_{Y_2} g$. -/
theorem erealSupOn_mono_set {β : Type*} {Y₁ Y₂ : Set β} (h : Y₁ ⊆ Y₂) (g : β → ℝ) :
    erealSupOn Y₁ g ≤ erealSupOn Y₂ g :=
  erealSupOn_le_iff.2 fun _ hy ↦ le_erealSupOn_of_mem (h hy)

/-- Pointwise monotonicity of `erealSupOn` on $Y$. -/
theorem erealSupOn_mono {β : Type*} {Y : Set β} {g₁ g₂ : β → ℝ}
    (h : ∀ y ∈ Y, g₁ y ≤ g₂ y) :
    erealSupOn Y g₁ ≤ erealSupOn Y g₂ :=
  erealSupOn_le_iff.2 fun y hy ↦
    (EReal.coe_le_coe_iff.2 (h y hy)).trans (le_erealSupOn_of_mem hy)

/-- Pointwise congruence of `erealSupOn` for functions agreeing on $Y$. -/
theorem erealSupOn_congr {β : Type*} {Y : Set β} {g₁ g₂ : β → ℝ}
    (h : ∀ y ∈ Y, g₁ y = g₂ y) :
    erealSupOn Y g₁ = erealSupOn Y g₂ :=
  le_antisymm (erealSupOn_mono fun y hy ↦ (h y hy).le)
    (erealSupOn_mono fun y hy ↦ (h y hy).ge)

/-- If $\bar{y} \in Y$ maximizes $g$ on $Y$, then $\sup_{y \in Y} g(y) = g(\bar{y})$ in `EReal`. -/
theorem erealSupOn_eq_coe_of_isMaxOn {β : Type*} {Y : Set β} {g : β → ℝ} {yBar : β}
    (hy : yBar ∈ Y) (hmax : IsMaxOn g Y yBar) :
    erealSupOn Y g = (g yBar : EReal) :=
  le_antisymm (erealSupOn_le_iff.2 fun _ hy' ↦ EReal.coe_le_coe_iff.2 (hmax hy'))
    (le_erealSupOn_of_mem hy)

/-- When $Y$ is nonempty and $g '' Y$ is bounded above in $\mathbb{R}$, `erealSupOn` coincides with
the coerced real supremum `((sSup (g '' Y) : ℝ) : EReal)`. -/
theorem erealSupOn_eq_coe_sSup {β : Type*} {Y : Set β} {g : β → ℝ}
    (hne : Y.Nonempty) (hbdd : BddAbove (g '' Y)) :
    erealSupOn Y g = ((sSup (g '' Y) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · exact erealSupOn_le_iff.2 fun y hy ↦
      EReal.coe_le_coe_iff.2 (le_csSup hbdd ⟨y, hy, rfl⟩)
  · generalize h : erealSupOn Y g = z
    induction z with
    | bot => exact absurd h (erealSupOn_ne_bot_iff.2 hne)
    | coe r =>
      refine EReal.coe_le_coe_iff.2 (csSup_le (hne.image g) ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact EReal.coe_le_coe_iff.1 (h ▸ le_erealSupOn_of_mem hy)
    | top => exact le_top

/-- Invariance of `erealSupOn` under topological closure for a continuous real-valued function
$g : \beta \to \mathbb{R}$. -/
theorem erealSupOn_closure_eq {β : Type*} [TopologicalSpace β] {Y : Set β}
    (g : β → ℝ) (hg : Continuous g) :
    erealSupOn (closure Y) g = erealSupOn Y g := by
  refine le_antisymm (erealSupOn_le_iff.2 ?_) (erealSupOn_mono_set subset_closure g)
  have hclosed : IsClosed {y : β | (g y : EReal) ≤ erealSupOn Y g} :=
    isClosed_Iic.preimage (continuous_coe_real_ereal.comp hg)
  exact closure_minimal (fun _ hy ↦ le_erealSupOn_of_mem hy) hclosed

/-- Pulling a finite real constant $c$ out of `erealSupOn` on the left over a nonempty set $Y$:
$\sup_{y \in Y} (c + g(y)) = c + \sup_{y \in Y} g(y)$. -/
theorem erealSupOn_const_add {β : Type*} {Y : Set β} (hne : Y.Nonempty) (c : ℝ) (g : β → ℝ) :
    erealSupOn Y (fun y ↦ c + g y) = (c : EReal) + erealSupOn Y g := by
  rcases eq_top_or_lt_top (erealSupOn Y g) with htop | hlt
  · rw [htop, EReal.coe_add_top, eq_top_iff]
    refine EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_
    obtain ⟨y, hy, hyr⟩ := lt_erealSupOn_iff.1 (htop ▸ EReal.coe_lt_top (r - c))
    have hlt' : r < c + g y := by linarith [EReal.coe_lt_coe_iff.1 hyr]
    exact (EReal.coe_le_coe_iff.2 hlt'.le).trans
      (le_erealSupOn_of_mem (g := fun y ↦ c + g y) hy)
  · lift erealSupOn Y g to ℝ using ⟨hlt.ne, erealSupOn_ne_bot_iff.2 hne⟩ with s hs
    refine le_antisymm ?_ ?_
    · refine erealSupOn_le_iff.2 fun y hy ↦ ?_
      rw [EReal.coe_add]
      have hys : (g y : EReal) ≤ (s : EReal) := hs.symm ▸ le_erealSupOn_of_mem hy
      exact add_le_add_right hys (c : EReal)
    · have hle : (s : EReal) ≤ (-c : EReal) + erealSupOn Y (fun y ↦ c + g y) := by
        rw [hs]
        refine erealSupOn_le_iff.2 fun y hy ↦ ?_
        have heq : (g y : EReal) = (-c : EReal) + ((c + g y : ℝ) : EReal) := by
          rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel_left]
        rw [heq]
        exact add_le_add_right (le_erealSupOn_of_mem (g := fun y ↦ c + g y) hy) (-c : EReal)
      have hadd := add_le_add_right hle (c : EReal)
      have hcancel : (c : EReal) + (-c : EReal) = 0 := by
        rw [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
      rwa [← add_assoc, hcancel, zero_add] at hadd

/-- Pulling a finite real constant $c$ out of `erealSupOn` on the right over a nonempty set $Y$:
$\sup_{y \in Y} (g(y) + c) = \sup_{y \in Y} g(y) + c$. -/
theorem erealSupOn_add_const {β : Type*} {Y : Set β} (hne : Y.Nonempty) (g : β → ℝ) (c : ℝ) :
    erealSupOn Y (fun y ↦ g y + c) = erealSupOn Y g + (c : EReal) := by
  have hcongr : erealSupOn Y (fun y ↦ g y + c) = erealSupOn Y (fun y ↦ c + g y) :=
    erealSupOn_congr fun _ _ ↦ add_comm _ _
  rw [hcongr, erealSupOn_const_add hne c g, add_comm]

/-- Extended-real infimum $\inf_{x \in X} g(x) \in [-\infty, +\infty]$ of a real-valued function
$g : \alpha \to \mathbb{R}$ over a subset $X \subseteq \alpha$, defined as the `EReal` infimum of
the coerced set image. -/
noncomputable def erealInfOn {α : Type*} (X : Set α) (g : α → ℝ) : EReal :=
  sInf ((fun x ↦ (g x : EReal)) '' X)

/-- Definitional unfolding of `erealInfOn`. -/
theorem erealInfOn_def {α : Type*} (X : Set α) (g : α → ℝ) :
    erealInfOn X g = sInf ((fun x ↦ (g x : EReal)) '' X) :=
  rfl

/-- The extended-real infimum of any real-valued function over the empty set is `⊤` ($+\infty$). -/
@[simp, grind =]
theorem erealInfOn_empty {α : Type*} (g : α → ℝ) :
    erealInfOn (∅ : Set α) g = ⊤ := by
  simp [erealInfOn_def]

/-- The extended-real infimum over a singleton $\{x\}$ equals $(g(x) : \mathrm{EReal})$. -/
@[simp, grind =]
theorem erealInfOn_singleton {α : Type*} (x : α) (g : α → ℝ) :
    erealInfOn {x} g = (g x : EReal) := by
  simp [erealInfOn_def]

/-- Every element $x \in X$ satisfies $\inf_{X} g \le (g(x) : \mathrm{EReal})$. -/
theorem erealInfOn_le_of_mem {α : Type*} {X : Set α} {g : α → ℝ} {x : α} (hx : x ∈ X) :
    erealInfOn X g ≤ (g x : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

/-- Greatest-lower-bound characterization of `erealInfOn`: $c \le \inf_{x \in X} g(x)$ if and only
if $c \le (g(x) : \mathrm{EReal})$ for every $x \in X$. -/
theorem le_erealInfOn_iff {α : Type*} {X : Set α} {g : α → ℝ} {c : EReal} :
    c ≤ erealInfOn X g ↔ ∀ x ∈ X, c ≤ (g x : EReal) := by
  rw [erealInfOn_def, le_sInf_iff]
  simp

/-- Strict upper-bound characterization of `erealInfOn`: $\inf_{x \in X} g(x) < c$ if and only
if $(g(x) : \mathrm{EReal}) < c$ for some $x \in X$. -/
theorem erealInfOn_lt_iff {α : Type*} {X : Set α} {g : α → ℝ} {c : EReal} :
    erealInfOn X g < c ↔ ∃ x ∈ X, (g x : EReal) < c := by
  rw [erealInfOn_def, sInf_lt_iff]
  simp

/-- The extended-real infimum of $g$ over $X$ is distinct from `⊤` if and only if $X$ is
nonempty. -/
theorem erealInfOn_ne_top_iff {α : Type*} {X : Set α} {g : α → ℝ} :
    erealInfOn X g ≠ ⊤ ↔ X.Nonempty := by
  rw [← lt_top_iff_ne_top, erealInfOn_lt_iff]
  simp [Set.Nonempty]

/-- Antitone domain monotonicity of `erealInfOn`: if $X_1 \subseteq X_2$, then
$\inf_{X_2} g \le \inf_{X_1} g$. -/
theorem erealInfOn_mono_set {α : Type*} {X₁ X₂ : Set α} (h : X₁ ⊆ X₂) (g : α → ℝ) :
    erealInfOn X₂ g ≤ erealInfOn X₁ g :=
  le_erealInfOn_iff.2 fun _ hx ↦ erealInfOn_le_of_mem (h hx)

/-- Pointwise monotonicity of `erealInfOn` on $X$. -/
theorem erealInfOn_mono {α : Type*} {X : Set α} {g₁ g₂ : α → ℝ}
    (h : ∀ x ∈ X, g₁ x ≤ g₂ x) :
    erealInfOn X g₁ ≤ erealInfOn X g₂ :=
  le_erealInfOn_iff.2 fun x hx ↦
    (erealInfOn_le_of_mem hx).trans (EReal.coe_le_coe_iff.2 (h x hx))

/-- Pointwise congruence of `erealInfOn` for functions agreeing on $X$. -/
theorem erealInfOn_congr {α : Type*} {X : Set α} {g₁ g₂ : α → ℝ}
    (h : ∀ x ∈ X, g₁ x = g₂ x) :
    erealInfOn X g₁ = erealInfOn X g₂ :=
  le_antisymm (erealInfOn_mono fun x hx ↦ (h x hx).le)
    (erealInfOn_mono fun x hx ↦ (h x hx).ge)

/-- If $\bar{x} \in X$ minimizes $g$ on $X$, then $\inf_{x \in X} g(x) = g(\bar{x})$ in `EReal`. -/
theorem erealInfOn_eq_coe_of_isMinOn {α : Type*} {X : Set α} {g : α → ℝ} {xBar : α}
    (hx : xBar ∈ X) (hmin : IsMinOn g X xBar) :
    erealInfOn X g = (g xBar : EReal) :=
  le_antisymm (erealInfOn_le_of_mem hx)
    (le_erealInfOn_iff.2 fun _ hx' ↦ EReal.coe_le_coe_iff.2 (hmin hx'))

/-- When $X$ is nonempty and $g '' X$ is bounded below in $\mathbb{R}$, `erealInfOn` coincides with
the coerced real infimum `((sInf (g '' X) : ℝ) : EReal)`. -/
theorem erealInfOn_eq_coe_sInf {α : Type*} {X : Set α} {g : α → ℝ}
    (hne : X.Nonempty) (hbdd : BddBelow (g '' X)) :
    erealInfOn X g = ((sInf (g '' X) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · generalize h : erealInfOn X g = z
    induction z with
    | bot => exact bot_le
    | coe r =>
      refine EReal.coe_le_coe_iff.2 (le_csInf (hne.image g) ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.1 (h ▸ erealInfOn_le_of_mem hx)
    | top => exact absurd h (erealInfOn_ne_top_iff.2 hne)
  · exact le_erealInfOn_iff.2 fun x hx ↦
      EReal.coe_le_coe_iff.2 (csInf_le hbdd ⟨x, hx, rfl⟩)

/-- Over `Set.univ` on a nonempty type, when `Set.range g` is bounded below, `erealInfOn` equals
`((sInf (Set.range g) : ℝ) : EReal)`. -/
theorem erealInfOn_univ_eq_coe_sInf_range {α : Type*} [Nonempty α] {g : α → ℝ}
    (hbdd : BddBelow (Set.range g)) :
    erealInfOn Set.univ g = ((sInf (Set.range g) : ℝ) : EReal) := by
  rw [erealInfOn_eq_coe_sInf Set.univ_nonempty (by simpa [Set.image_univ] using hbdd),
    Set.image_univ]

/-- Invariance of `erealInfOn` under topological closure for a continuous real-valued function
$g : \alpha \to \mathbb{R}$. -/
theorem erealInfOn_closure_eq {α : Type*} [TopologicalSpace α] {X : Set α}
    (g : α → ℝ) (hg : Continuous g) :
    erealInfOn (closure X) g = erealInfOn X g := by
  refine le_antisymm (erealInfOn_mono_set subset_closure g) (le_erealInfOn_iff.2 ?_)
  have hclosed : IsClosed {x : α | erealInfOn X g ≤ (g x : EReal)} :=
    isClosed_Ici.preimage (continuous_coe_real_ereal.comp hg)
  exact closure_minimal (fun _ hx ↦ erealInfOn_le_of_mem hx) hclosed

/-- Right-translation invariance of `erealInfOn` over `Set.univ` on an additive group:
$\inf_{x} g(x + y) = \inf_{x} g(x)$. -/
theorem erealInfOn_univ_add_right {G : Type*} [AddGroup G] (g : G → ℝ) (y : G) :
    erealInfOn Set.univ (fun x ↦ g (x + y)) = erealInfOn Set.univ g := by
  rw [erealInfOn_def, erealInfOn_def]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x + y, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x - y, by simpa [sub_add_cancel] using hx⟩⟩

/-- Order-reversing duality between `erealSupOn` of $-g$ and `-erealInfOn` of $g$ over any
subset $Y$. -/
theorem erealSupOn_neg {β : Type*} (Y : Set β) (g : β → ℝ) :
    erealSupOn Y (fun y ↦ -g y) = -erealInfOn Y g := by
  refine le_antisymm ?_ ?_
  · refine erealSupOn_le_iff.2 fun y hy ↦ ?_
    rw [EReal.coe_neg, EReal.neg_le_neg_iff]
    exact erealInfOn_le_of_mem hy
  · rw [EReal.neg_le]
    refine le_erealInfOn_iff.2 fun y hy ↦ ?_
    rw [EReal.neg_le]
    simpa [EReal.coe_neg] using le_erealSupOn_of_mem (Y := Y) (g := fun z ↦ -g z) hy

/-- Order-reversing duality between `erealInfOn` of $-g$ and `-erealSupOn` of $g$ over any
subset $X$. -/
theorem erealInfOn_neg {α : Type*} (X : Set α) (g : α → ℝ) :
    erealInfOn X (fun x ↦ -g x) = -erealSupOn X g := by
  have h := congrArg Neg.neg (erealSupOn_neg X (fun x ↦ -g x))
  simpa [neg_neg] using h.symm

/-- Pulling a finite real constant $c$ out of `erealInfOn` on the right over a nonempty set $X$:
$\inf_{x \in X} (g(x) + c) = \inf_{x \in X} g(x) + c$. -/
theorem erealInfOn_add_const {α : Type*} {X : Set α} (hne : X.Nonempty) (g : α → ℝ) (c : ℝ) :
    erealInfOn X (fun x ↦ g x + c) = erealInfOn X g + (c : EReal) := by
  have hcongr : (fun x ↦ -(g x + c)) = fun x ↦ -c + -g x := by
    funext x
    ring
  have hsup := erealSupOn_const_add hne (-c) (fun x ↦ -g x)
  rw [← hcongr, erealSupOn_neg, erealSupOn_neg] at hsup
  have hneg := congrArg Neg.neg hsup
  rw [neg_neg, EReal.neg_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))] at hneg
  simpa [sub_eq_add_neg, add_comm] using hneg

/-- Pulling a subtracted real constant $c$ out of `erealInfOn` over a nonempty set $X$:
$\inf_{x \in X} (g(x) - c) = \inf_{x \in X} g(x) - c$. -/
theorem erealInfOn_sub_const {α : Type*} {X : Set α} (hne : X.Nonempty) (g : α → ℝ) (c : ℝ) :
    erealInfOn X (fun x ↦ g x - c) = erealInfOn X g - (c : EReal) := by
  simpa [sub_eq_add_neg] using erealInfOn_add_const hne g (-c)

/-- Nonnegative negative-scaling duality between `erealSupOn` and `erealInfOn` in `EReal`: for
nonempty $Y$ and $0 \le c$, $\sup_{y \in Y} (-(c \, g(y))) = -(c : \mathrm{EReal}) \cdot
\inf_{y \in Y} g(y)$ without boundedness assumptions on $g$. -/
theorem erealSupOn_neg_mul {β : Type*} {Y : Set β} (hne : Y.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (g : β → ℝ) :
    erealSupOn Y (fun y ↦ -(c * g y)) = -(c : EReal) * erealInfOn Y g := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨y₀, hy₀⟩ := hne
    simp only [zero_mul, neg_zero, EReal.coe_zero]
    exact erealSupOn_eq_coe_of_isMaxOn hy₀ fun _ _ ↦ le_rfl
  · generalize hinf : erealInfOn Y g = z
    induction z with
    | bot =>
      rw [EReal.neg_mul, EReal.coe_mul_bot_of_pos hc_pos, EReal.neg_bot, eq_top_iff]
      refine EReal.ge_of_forall_gt_iff_ge.1 fun M _ ↦ ?_
      obtain ⟨y, hy, hyM⟩ :=
        erealInfOn_lt_iff.1 (hinf ▸ EReal.bot_lt_coe (-M / c))
      have hlt : M < -(c * g y) := by
        have hgy : g y < -M / c := EReal.coe_lt_coe_iff.1 hyM
        have hmul : c * g y < -M := (lt_div_iff₀' hc_pos).1 hgy
        linarith
      exact (EReal.coe_le_coe_iff.2 hlt.le).trans
        (le_erealSupOn_of_mem (g := fun y ↦ -(c * g y)) hy)
    | coe r =>
      rw [EReal.neg_mul, ← EReal.coe_mul, ← EReal.coe_neg]
      refine le_antisymm ?_ ?_
      · refine erealSupOn_le_iff.2 fun y hy ↦ EReal.coe_le_coe_iff.2 ?_
        have hry : r ≤ g y := EReal.coe_le_coe_iff.1 (hinf ▸ erealInfOn_le_of_mem hy)
        exact neg_le_neg (mul_le_mul_of_nonneg_left hry hc_pos.le)
      · generalize hsup : erealSupOn Y (fun y ↦ -(c * g y)) = w
        induction w with
        | bot => exact absurd hsup (erealSupOn_ne_bot_iff.2 hne)
        | coe s =>
          refine EReal.coe_le_coe_iff.2 ?_
          have hsr : (-s / c : ℝ) ≤ r := by
            refine EReal.coe_le_coe_iff.1 (hinf ▸ le_erealInfOn_iff.2 fun y hy ↦ ?_)
            have hys : -(c * g y) ≤ s :=
              EReal.coe_le_coe_iff.1
                (hsup ▸ le_erealSupOn_of_mem (g := fun y ↦ -(c * g y)) hy)
            exact EReal.coe_le_coe_iff.2 ((div_le_iff₀' hc_pos).2 (by linarith))
          have hmul := (div_le_iff₀' hc_pos).1 hsr
          linarith
        | top => exact le_top
    | top => exact absurd hinf (erealInfOn_ne_top_iff.2 hne)

/-- Nonnegative negative-scaling identity for `erealSupOn` when $g '' Y$ is bounded below: for
nonempty $Y$ and $0 \le c$, $\sup_{y \in Y} (-(c \, g(y))) = -(c : \mathrm{EReal}) \cdot
\inf_{y \in Y} g(y)$. -/
theorem erealSupOn_neg_mul_eq_neg_mul_erealInfOn {β : Type*} {Y : Set β} (hne : Y.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (g : β → ℝ) (hbdd : BddBelow (g '' Y)) :
    erealSupOn Y (fun y ↦ -(c * g y)) = -(c : EReal) * erealInfOn Y g := by
  rw [erealInfOn_eq_coe_sInf hne hbdd]
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_sup : BddAbove ((fun y ↦ -(c * g y)) '' Y) := by
    refine ⟨-(c * m), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hm ⟨y, hy, rfl⟩) hc)
  rw [erealSupOn_eq_coe_sSup hne hbdd_sup, EReal.neg_mul, ← EReal.coe_mul, ← EReal.coe_neg]
  congr 1
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨y₀, hy₀⟩ := hne
    have himg : (fun y : β ↦ (0 : ℝ)) '' Y = {0} := by
      ext z
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨y₀, hy₀, hz.symm⟩⟩
    simp only [zero_mul, neg_zero, himg, csSup_singleton]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact neg_le_neg (mul_le_mul_of_nonneg_left (csInf_le ⟨m, hm⟩ ⟨y, hy, rfl⟩) hc)
    · have hle_inf : (-sSup ((fun y ↦ -(c * g y)) '' Y)) / c ≤ sInf (g '' Y) := by
        refine le_csInf (hne.image g) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hys : -(c * g y) ≤ sSup ((fun y ↦ -(c * g y)) '' Y) :=
          le_csSup hbdd_sup ⟨y, hy, rfl⟩
        exact (div_le_iff₀' hc_pos).2 (by linarith)
      have hmul := (div_le_iff₀' hc_pos).1 hle_inf
      linarith

end ERealSupInf

/-! ### Extended-real maximin and minimax functionals and saddle-point duality -/

section ERealMinimax

/-- Extended-real lower (maximin) value
$\sup_{y \in Y} \inf_{x \in X} f(x, y) \in [-\infty, +\infty]$ of a kernel
$f : \alpha \to \beta \to \mathbb{R}$ over $X \times Y$. -/
noncomputable def erealMaximinOn {α β : Type*} (X : Set α) (Y : Set β) (f : α → β → ℝ) : EReal :=
  sSup ((fun y ↦ erealInfOn X (fun x ↦ f x y)) '' Y)

/-- Definitional unfolding of `erealMaximinOn`. -/
theorem erealMaximinOn_def {α β : Type*} (X : Set α) (Y : Set β) (f : α → β → ℝ) :
    erealMaximinOn X Y f = sSup ((fun y ↦ erealInfOn X (fun x ↦ f x y)) '' Y) :=
  rfl

/-- When the maximizing set is empty, `erealMaximinOn` equals `⊥` ($-\infty$). -/
@[simp, grind =]
theorem erealMaximinOn_empty_right {α β : Type*} (X : Set α) (f : α → β → ℝ) :
    erealMaximinOn X (∅ : Set β) f = ⊥ := by
  simp [erealMaximinOn_def]

/-- Every $y \in Y$ bounds `erealMaximinOn` below by $\inf_{x \in X} f(x, y)$. -/
theorem le_erealMaximinOn_of_mem {α β : Type*} {X : Set α} {Y : Set β} {f : α → β → ℝ} {y : β}
    (hy : y ∈ Y) :
    erealInfOn X (fun x ↦ f x y) ≤ erealMaximinOn X Y f :=
  le_sSup ⟨y, hy, rfl⟩

/-- When the minimizing set is empty and $Y$ is nonempty, `erealMaximinOn` equals `⊤`
($+\infty$). -/
theorem erealMaximinOn_empty_left {α β : Type*} {Y : Set β} (hY : Y.Nonempty) (f : α → β → ℝ) :
    erealMaximinOn (∅ : Set α) Y f = ⊤ := by
  obtain ⟨y₀, hy₀⟩ := hY
  rw [eq_top_iff]
  simpa using le_erealMaximinOn_of_mem (X := (∅ : Set α)) (f := f) hy₀

/-- Universal upper-bound property of `erealMaximinOn`. -/
theorem erealMaximinOn_le_iff {α β : Type*} {X : Set α} {Y : Set β} {f : α → β → ℝ} {c : EReal} :
    erealMaximinOn X Y f ≤ c ↔ ∀ y ∈ Y, erealInfOn X (fun x ↦ f x y) ≤ c := by
  rw [erealMaximinOn_def, sSup_le_iff]
  simp

/-- Pointwise congruence of `erealMaximinOn` on $X \times Y$. -/
theorem erealMaximinOn_congr {α β : Type*} {X : Set α} {Y : Set β} {f₁ f₂ : α → β → ℝ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, f₁ x y = f₂ x y) :
    erealMaximinOn X Y f₁ = erealMaximinOn X Y f₂ := by
  refine le_antisymm ?_ ?_
  · refine erealMaximinOn_le_iff.2 fun y hy ↦ ?_
    rw [erealInfOn_congr fun x hx ↦ h x hx y hy]
    exact le_erealMaximinOn_of_mem hy
  · refine erealMaximinOn_le_iff.2 fun y hy ↦ ?_
    rw [← erealInfOn_congr fun x hx ↦ h x hx y hy]
    exact le_erealMaximinOn_of_mem hy

/-- Extended-real upper (minimax) value
$\inf_{x \in X} \sup_{y \in Y} f(x, y) \in [-\infty, +\infty]$ of a kernel
$f : \alpha \to \beta \to \mathbb{R}$ over $X \times Y$. -/
noncomputable def erealMinimaxOn {α β : Type*} (X : Set α) (Y : Set β) (f : α → β → ℝ) : EReal :=
  sInf ((fun x ↦ erealSupOn Y (f x)) '' X)

/-- Definitional unfolding of `erealMinimaxOn`. -/
theorem erealMinimaxOn_def {α β : Type*} (X : Set α) (Y : Set β) (f : α → β → ℝ) :
    erealMinimaxOn X Y f = sInf ((fun x ↦ erealSupOn Y (f x)) '' X) :=
  rfl

/-- When the minimizing set is empty, `erealMinimaxOn` equals `⊤` ($+\infty$). -/
@[simp, grind =]
theorem erealMinimaxOn_empty_left {α β : Type*} (Y : Set β) (f : α → β → ℝ) :
    erealMinimaxOn (∅ : Set α) Y f = ⊤ := by
  simp [erealMinimaxOn_def]

/-- Every $x \in X$ bounds `erealMinimaxOn` above by $\sup_{y \in Y} f(x, y)$. -/
theorem erealMinimaxOn_le_of_mem {α β : Type*} {X : Set α} {Y : Set β} {f : α → β → ℝ} {x : α}
    (hx : x ∈ X) :
    erealMinimaxOn X Y f ≤ erealSupOn Y (f x) :=
  sInf_le ⟨x, hx, rfl⟩

/-- When $X$ is nonempty and the maximizing set is empty, `erealMinimaxOn` equals `⊥`
($-\infty$). -/
theorem erealMinimaxOn_empty_right {α β : Type*} {X : Set α} (hX : X.Nonempty) (f : α → β → ℝ) :
    erealMinimaxOn X (∅ : Set β) f = ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hX
  rw [← le_bot_iff]
  simpa using erealMinimaxOn_le_of_mem (Y := (∅ : Set β)) (f := f) hx₀

/-- Universal lower-bound property of `erealMinimaxOn`. -/
theorem le_erealMinimaxOn_iff {α β : Type*} {X : Set α} {Y : Set β} {f : α → β → ℝ} {c : EReal} :
    c ≤ erealMinimaxOn X Y f ↔ ∀ x ∈ X, c ≤ erealSupOn Y (f x) := by
  rw [erealMinimaxOn_def, le_sInf_iff]
  simp

/-- Pointwise congruence of `erealMinimaxOn` on $X \times Y$. -/
theorem erealMinimaxOn_congr {α β : Type*} {X : Set α} {Y : Set β} {f₁ f₂ : α → β → ℝ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, f₁ x y = f₂ x y) :
    erealMinimaxOn X Y f₁ = erealMinimaxOn X Y f₂ := by
  refine le_antisymm ?_ ?_
  · refine le_erealMinimaxOn_iff.2 fun x hx ↦ ?_
    rw [← erealSupOn_congr fun y hy ↦ h x hx y hy]
    exact erealMinimaxOn_le_of_mem hx
  · refine le_erealMinimaxOn_iff.2 fun x hx ↦ ?_
    rw [erealSupOn_congr fun y hy ↦ h x hx y hy]
    exact erealMinimaxOn_le_of_mem hx

/-- Replacing $Y$ by $\overline{Y}$ leaves `erealMinimaxOn` unchanged whenever each row slice
$y \mapsto f(x, y)$ ($x \in X$) is continuous. -/
theorem erealMinimaxOn_closure_right {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ} (hf : ∀ x ∈ X, Continuous (f x)) :
    erealMinimaxOn X (closure Y) f = erealMinimaxOn X Y f := by
  refine le_antisymm ?_ ?_
  · refine le_erealMinimaxOn_iff.2 fun x hx ↦ ?_
    rw [← erealSupOn_closure_eq (f x) (hf x hx)]
    exact erealMinimaxOn_le_of_mem hx
  · refine le_erealMinimaxOn_iff.2 fun x hx ↦ ?_
    rw [erealSupOn_closure_eq (f x) (hf x hx)]
    exact erealMinimaxOn_le_of_mem hx

/-- **Weak minimax inequality in `EReal`**: for arbitrary sets $X \subseteq \alpha$,
$Y \subseteq \beta$, and any real-valued kernel $f : \alpha \to \beta \to \mathbb{R}$,
$\sup_{y \in Y} \inf_{x \in X} f(x, y) \le \inf_{x \in X} \sup_{y \in Y} f(x, y)$ holds without
nonemptiness or boundedness assumptions. -/
theorem erealMaximinOn_le_erealMinimaxOn {α β : Type*} (X : Set α) (Y : Set β) (f : α → β → ℝ) :
    erealMaximinOn X Y f ≤ erealMinimaxOn X Y f :=
  erealMaximinOn_le_iff.2 fun _ hy ↦
    le_erealMinimaxOn_iff.2 fun _ hx ↦
      (erealInfOn_le_of_mem hx).trans (le_erealSupOn_of_mem hy)

/-- For a feasible pair $(\bar{x}, \bar{y}) \in X \times Y$, `IsSaddlePointOn X Y f xBar yBar` is
equivalent to the two-sided saddle-point inequalities $f(\bar{x}, y) \le f(\bar{x}, \bar{y})$ for
all $y \in Y$ and $f(\bar{x}, \bar{y}) \le f(x, \bar{y})$ for all $x \in X$. -/
theorem isSaddlePointOn_iff_forall_le_and_forall_ge {α β γ : Type*} [Preorder γ]
    {X : Set α} {Y : Set β} {f : α → β → γ} {xBar : α} {yBar : β}
    (hx : xBar ∈ X) (hy : yBar ∈ Y) :
    IsSaddlePointOn X Y f xBar yBar ↔
      (∀ y ∈ Y, f xBar y ≤ f xBar yBar) ∧ (∀ x ∈ X, f xBar yBar ≤ f x yBar) :=
  ⟨fun h ↦ ⟨fun y hy' ↦ h xBar hx y hy', fun x hx' ↦ h x hx' yBar hy⟩,
    fun ⟨hmax, hmin⟩ x hx' y hy' ↦ (hmax y hy').trans (hmin x hx')⟩

/-- Equivalent formulation of a feasible saddle point $(\bar{x}, \bar{y}) \in X \times Y$ as a
simultaneous row maximizer `IsMaxOn (f xBar) Y yBar` and column minimizer
`IsMinOn (fun x ↦ f x yBar) X xBar`. -/
theorem isSaddlePointOn_iff_isMaxOn_and_isMinOn {α β γ : Type*} [Preorder γ]
    {X : Set α} {Y : Set β} {f : α → β → γ} {xBar : α} {yBar : β}
    (hx : xBar ∈ X) (hy : yBar ∈ Y) :
    IsSaddlePointOn X Y f xBar yBar ↔
      IsMaxOn (f xBar) Y yBar ∧ IsMinOn (fun x ↦ f x yBar) X xBar :=
  isSaddlePointOn_iff_forall_le_and_forall_ge hx hy

/-- **Unconditional extended-real saddle-value identity**: at any feasible saddle point
$(\bar{x}, \bar{y}) \in X \times Y$ of $f : \alpha \to \beta \to \mathbb{R}$, both the maximin and
minimax values in `EReal` coincide with $(f(\bar{x}, \bar{y}) : \mathrm{EReal})$, even when away
from $(\bar{x}, \bar{y})$ individual slices are unbounded. -/
theorem erealMaximinOn_eq_and_erealMinimaxOn_eq_of_isSaddlePointOn
    {α β : Type*} {X : Set α} {Y : Set β} {f : α → β → ℝ} {xBar : α} {yBar : β}
    (hx : xBar ∈ X) (hy : yBar ∈ Y) (hsaddle : IsSaddlePointOn X Y f xBar yBar) :
    erealMaximinOn X Y f = (f xBar yBar : EReal) ∧
      (f xBar yBar : EReal) = erealMinimaxOn X Y f := by
  obtain ⟨hmax, hmin⟩ := (isSaddlePointOn_iff_isMaxOn_and_isMinOn hx hy).1 hsaddle
  have hle_maximin : (f xBar yBar : EReal) ≤ erealMaximinOn X Y f :=
    erealInfOn_eq_coe_of_isMinOn hx hmin ▸ le_erealMaximinOn_of_mem hy
  have hminimax_le : erealMinimaxOn X Y f ≤ (f xBar yBar : EReal) :=
    erealSupOn_eq_coe_of_isMaxOn hy hmax ▸ erealMinimaxOn_le_of_mem hx
  have hweak : erealMaximinOn X Y f ≤ erealMinimaxOn X Y f :=
    erealMaximinOn_le_erealMinimaxOn X Y f
  exact ⟨le_antisymm (hweak.trans hminimax_le) hle_maximin,
    le_antisymm (hle_maximin.trans hweak) hminimax_le⟩

/-- Existence of a feasible saddle point $(\bar{x}, \bar{y}) \in X \times Y$ implies strong minimax
equality $\sup_{y \in Y} \inf_{x \in X} f(x, y) = \inf_{x \in X} \sup_{y \in Y} f(x, y)$ in
`EReal`. -/
theorem erealMaximinOn_eq_erealMinimaxOn_of_isSaddlePointOn
    {α β : Type*} {X : Set α} {Y : Set β} {f : α → β → ℝ} {xBar : α} {yBar : β}
    (hx : xBar ∈ X) (hy : yBar ∈ Y) (hsaddle : IsSaddlePointOn X Y f xBar yBar) :
    erealMaximinOn X Y f = erealMinimaxOn X Y f :=
  let h := erealMaximinOn_eq_and_erealMinimaxOn_eq_of_isSaddlePointOn hx hy hsaddle
  h.1.trans h.2

/-- When $X$ and $Y$ are nonempty, every column slice $x \mapsto f(x, y)$ ($y \in Y$) is bounded
below on $X$, and every row slice $y \mapsto f(x, y)$ ($x \in X$) is bounded above on $Y$,
`erealMaximinOn` equals the coerced real `GameTheory.maximinValue`. -/
theorem erealMaximinOn_eq_coe_maximinValue {α β : Type*} {X : Set α} {Y : Set β}
    {f : α → β → ℝ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    erealMaximinOn X Y f = (maximinValue X Y f : EReal) := by
  have himg : (fun y ↦ erealInfOn X (fun x ↦ f x y)) '' Y =
      (fun y ↦ ((sInf ((fun x ↦ f x y) '' X) : ℝ) : EReal)) '' Y :=
    Set.image_congr fun y hy ↦ erealInfOn_eq_coe_sInf hX (hbdd_below y hy)
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨M, hM⟩ := hbdd_above x₀ hx₀
  have hbdd_sup : BddAbove ((fun y ↦ sInf ((fun x ↦ f x y) '' X)) '' Y) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (csInf_le (hbdd_below y hy) ⟨x₀, hx₀, rfl⟩).trans (hM ⟨y, hy, rfl⟩)
  rw [erealMaximinOn_def, himg, ← erealSupOn_def, erealSupOn_eq_coe_sSup hY hbdd_sup,
    maximinValue_def]

/-- When $X$ and $Y$ are nonempty, every column slice $x \mapsto f(x, y)$ ($y \in Y$) is bounded
below on $X$, and every row slice $y \mapsto f(x, y)$ ($x \in X$) is bounded above on $Y$,
`erealMinimaxOn` equals the coerced real `GameTheory.minimaxValue`. -/
theorem erealMinimaxOn_eq_coe_minimaxValue {α β : Type*} {X : Set α} {Y : Set β}
    {f : α → β → ℝ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    erealMinimaxOn X Y f = (minimaxValue X Y f : EReal) := by
  have himg : (fun x ↦ erealSupOn Y (f x)) '' X =
      (fun x ↦ ((sSup ((fun y ↦ f x y) '' Y) : ℝ) : EReal)) '' X :=
    Set.image_congr fun x hx ↦ erealSupOn_eq_coe_sSup hY (hbdd_above x hx)
  obtain ⟨y₀, hy₀⟩ := hY
  obtain ⟨m, hm⟩ := hbdd_below y₀ hy₀
  have hbdd_inf : BddBelow ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hm ⟨x, hx, rfl⟩).trans (le_csSup (hbdd_above x hx) ⟨y₀, hy₀, rfl⟩)
  rw [erealMinimaxOn_def, himg, ← erealInfOn_def, erealInfOn_eq_coe_sInf hX hbdd_inf,
    minimaxValue_def]

end ERealMinimax

end Papers.arxiv_2510_26710
