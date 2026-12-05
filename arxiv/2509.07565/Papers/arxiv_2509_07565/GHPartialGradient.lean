module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Suhail, Tauheed, Akhlad Iqbal, "On the
   Characterization of gH-partial derivatives and gH-Product for Interval-Valued Functions",
   arXiv:2509.07565, https://arxiv.org/abs/2509.07565v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07565.GHDifferentiability1D

/-!
# Generalized Hukuhara Partial Derivatives, gH-Gradient, and Characterization

This module formalizes the core definitions and main results of Section 3.1 of Suhail, Tauheed,
and Iqbal (`arXiv:2509.07565`), recalling the canonical gH-partial derivative and gH-gradient from
`PaperLib.Analysis.IntervalCalculus.Subdifferential` (`NonemptyInterval.HasGHPartialDerivAt`,
`NonemptyInterval.ghPartialDeriv`, `NonemptyInterval.ghGrad`), defining coordinate slices,
open-domain gH-partial differentiability `HasGHPartialDerivWithinAt`, and one-sided gH-partial
derivatives (Definition 3.1), and proving the complete four-case characterization in both
unrestricted and open-domain forms (Theorem 3.1) together with the differentiable-endpoint
criterion (Proposition 3.1).

## Main declarations

* `Papers.arxiv_2509_07565.coordSlice`: Coordinate slice
  $\Phi(\zeta) = \tilde{h}(x_1, \dots, x_{i-1}, \zeta, x_{i+1}, \dots, x_n)$.
* `Papers.arxiv_2509_07565.HasGHPartialDerivAt` and
  `Papers.arxiv_2509_07565.hasGHPartialDerivAt_iff_coordSlice`: Two-sided gH-partial
  differentiability with respect to $x_i$ at $x$ (recalled from
  `NonemptyInterval.HasGHPartialDerivAt`) and its equivalence with 1D gH-differentiability of the
  coordinate slice.
* `Papers.arxiv_2509_07565.HasGHPartialDerivWithinAt` and
  `Papers.arxiv_2509_07565.hasGHPartialDerivWithinAt_iff_hasGHPartialDerivAt`: Open-domain
  gH-partial differentiability on $\mathcal{S} \subseteq \mathbb{R}^n$ and its equivalence with
  `HasGHPartialDerivAt` at interior points.
* `Papers.arxiv_2509_07565.HasRightGHPartialDerivAt` and
  `Papers.arxiv_2509_07565.HasLeftGHPartialDerivAt`: One-sided gH-partial differentiability
  with respect to $x_i$ at $x$.
* `Papers.arxiv_2509_07565.ghPartialDeriv` and `Papers.arxiv_2509_07565.ghGradient`:
  The gH-partial derivative $\frac{\partial \tilde{h}}{\partial x_i}(x)$ and gH-gradient
  $\nabla_{gH} \tilde{h}(x)$ (recalled from `NonemptyInterval.ghPartialDeriv` and
  `NonemptyInterval.ghGrad`).
* `Papers.arxiv_2509_07565.HasRightPartialDerivAt`,
  `Papers.arxiv_2509_07565.HasLeftPartialDerivAt`,
  `Papers.arxiv_2509_07565.HasPartialDerivAt`, and
  `Papers.arxiv_2509_07565.hasPartialDerivAt_iff_hasDerivAt`: One-sided and two-sided scalar
  partial derivatives along coordinate slices.
* `Papers.arxiv_2509_07565.hasGHPartialDerivAt_iff`,
  `Papers.arxiv_2509_07565.exists_hasGHPartialDerivAt_iff`,
  `Papers.arxiv_2509_07565.hasGHPartialDerivWithinAt_iff`, and
  `Papers.arxiv_2509_07565.exists_hasGHPartialDerivWithinAt_iff`: Complete four-case
  characterization of the gH-partial derivative (Theorem 3.1).
* `Papers.arxiv_2509_07565.hasGHPartialDerivAt_of_endpoint_partial_derivs`: Existence and
  formula when both endpoint partial derivatives exist (Proposition 3.1).

## Source correspondence

* Section 3.1, gH-partial derivatives, gH-gradient, Definition 3.1, and one-sided gH-partial
  derivatives (`Gradient.tex`, lines 238–299).
* Theorem 3.1 (`\label{theorem 3.1 p3}`, `Gradient.tex`, lines 325–368).
* Proposition 3.1 (`Gradient.tex`, lines 452–459).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2509_07565

open Filter Set Topology
open scoped NonemptyInterval

/-! ### Coordinate slices, gH-partial derivatives, and gH-gradient (Definition 3.1) -/

/-- Coordinate slice $\Phi(\zeta) = \tilde{h}(x_1, \dots, x_{i-1}, \zeta, x_{i+1}, \dots, x_n)$
obtained by varying the $i$-th coordinate of $x \in \mathbb{R}^n$ (`Gradient.tex`,
lines 262–264). -/
def coordSlice {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (x : Fin n → ℝ) (i : Fin n) (ζ : ℝ) : NonemptyInterval ℝ :=
  h (Function.update x i ζ)

theorem coordSlice_def {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (x : Fin n → ℝ) (i : Fin n) (ζ : ℝ) :
    coordSlice h x i ζ = h (Function.update x i ζ) := by
  rfl

@[simp]
theorem coordSlice_self {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    coordSlice h x i (x i) = h x := by
  simp [coordSlice]

/-- **Definition 3.1** (Ghosh 2017; Stefanini & Arana-Jiménez 2019; `Gradient.tex`,
lines 260–275): $\tilde{h}$ has gH-partial derivative $L \in \mathcal{I}(\mathbb{R})$ with
respect to $x_i$ at $x$ if the coordinate slice $\Phi(\zeta) = \tilde{h}(x[i \mapsto \zeta])$ is
gH-differentiable at $\zeta = x_i$ with gH-derivative $L$, recalled from
`NonemptyInterval.HasGHPartialDerivAt`. -/
abbrev HasGHPartialDerivAt {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (L : NonemptyInterval ℝ) (x : Fin n → ℝ) : Prop :=
  NonemptyInterval.HasGHPartialDerivAt h L x i

/-- Equivalence between `HasGHPartialDerivAt h i L x` and 1D gH-differentiability of the
coordinate slice `coordSlice h x i` at `x i`. -/
theorem hasGHPartialDerivAt_iff_coordSlice {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (L : NonemptyInterval ℝ) (x : Fin n → ℝ) :
    HasGHPartialDerivAt h i L x ↔ HasGHDerivAt (coordSlice h x i) L (x i) := by
  rw [HasGHPartialDerivAt, NonemptyInterval.hasGHPartialDerivAt_def,
    HasGHDerivAt, NonemptyInterval.hasGHDerivAt_def]
  have hup : ∀ t : ℝ,
      @Function.update _ _ (Classical.decEq (Fin n)) x i (x i + t) =
        Function.update x i (x i + t) := fun t => by
    funext j
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hup, coordSlice_def, Function.update_eq_self]

/-- Open-domain gH-partial differentiability of $\tilde{h}$ within $\mathcal{S} \subseteq
\mathbb{R}^n$ with respect to $x_i$ at $x$: the gH-difference quotient of the coordinate slice
converges to $L$ along increments $t \ne 0$ for which $x[i \mapsto x_i + t] \in \mathcal{S}$. -/
def HasGHPartialDerivWithinAt {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (S : Set (Fin n → ℝ)) (i : Fin n) (L : NonemptyInterval ℝ) (x : Fin n → ℝ) : Prop :=
  Tendsto (ghDiffQuot (coordSlice h x i) (x i))
    (𝓝[{t : ℝ | Function.update x i (x i + t) ∈ S ∧ t ≠ 0}] 0) (𝓝 L)

theorem HasGHPartialDerivWithinAt_def {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (S : Set (Fin n → ℝ)) (i : Fin n) (L : NonemptyInterval ℝ) (x : Fin n → ℝ) :
    HasGHPartialDerivWithinAt h S i L x ↔
      Tendsto (ghDiffQuot (coordSlice h x i) (x i))
        (𝓝[{t : ℝ | Function.update x i (x i + t) ∈ S ∧ t ≠ 0}] 0) (𝓝 L) := by
  exact Iff.rfl

private lemma nhdsWithin_update_ne_zero {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsOpen S)
    {x : Fin n → ℝ} (hx : x ∈ S) (i : Fin n) :
    𝓝[{t : ℝ | Function.update x i (x i + t) ∈ S ∧ t ≠ 0}] (0 : ℝ) = 𝓝[≠] 0 := by
  have hcont : Continuous (fun t : ℝ => Function.update x i (x i + t)) := by
    rw [continuous_pi_iff]
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne hj]
      fun_prop
  have hmem : {t : ℝ | Function.update x i (x i + t) ∈ S} ∈ 𝓝 (0 : ℝ) := by
    have hat : Tendsto (fun t : ℝ => Function.update x i (x i + t)) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero, Function.update_eq_self] using hcont.tendsto 0
    exact hat (hS.mem_nhds hx)
  have hset :
      {t : ℝ | Function.update x i (x i + t) ∈ S ∧ t ≠ 0} =
        {0}ᶜ ∩ {t : ℝ | Function.update x i (x i + t) ∈ S} := by
    ext t
    simp [mem_compl_iff, and_comm]
  rw [hset, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hmem)]

/-- At any point $x \in \mathcal{S}$ of an open set $\mathcal{S} \subseteq \mathbb{R}^n$,
gH-partial differentiability within $\mathcal{S}$ coincides with unrestricted
`HasGHPartialDerivAt`. -/
theorem hasGHPartialDerivWithinAt_iff_hasGHPartialDerivAt {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsOpen S) {x : Fin n → ℝ} (hx : x ∈ S) (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (L : NonemptyInterval ℝ) :
    HasGHPartialDerivWithinAt h S i L x ↔ HasGHPartialDerivAt h i L x := by
  rw [HasGHPartialDerivWithinAt_def, nhdsWithin_update_ne_zero hS hx i,
    hasGHPartialDerivAt_iff_coordSlice, HasGHDerivAt, NonemptyInterval.hasGHDerivAt_def]
  have hfun :
      ghDiffQuot (coordSlice h x i) (x i) = fun t : ℝ =>
        ((coordSlice h x i (x i + t)).ghSub (coordSlice h x i (x i))).smulReal t⁻¹ := by
    funext t
    exact ghDiffQuot_def (coordSlice h x i) (x i) t
  rw [hfun]

/-- Right gH-partial derivative $\frac{\partial \tilde{h}_+}{\partial x_i}(x)$ (`Gradient.tex`,
lines 286–291). -/
def HasRightGHPartialDerivAt {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (L : NonemptyInterval ℝ) (x : Fin n → ℝ) : Prop :=
  HasRightGHDerivAt (coordSlice h x i) L (x i)

theorem HasRightGHPartialDerivAt_def {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (L : NonemptyInterval ℝ) (x : Fin n → ℝ) :
    HasRightGHPartialDerivAt h i L x ↔ HasRightGHDerivAt (coordSlice h x i) L (x i) := by
  exact Iff.rfl

/-- Left gH-partial derivative $\frac{\partial \tilde{h}_-}{\partial x_i}(x)$ (`Gradient.tex`,
lines 293–298). -/
def HasLeftGHPartialDerivAt {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (L : NonemptyInterval ℝ) (x : Fin n → ℝ) : Prop :=
  HasLeftGHDerivAt (coordSlice h x i) L (x i)

theorem HasLeftGHPartialDerivAt_def {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (L : NonemptyInterval ℝ) (x : Fin n → ℝ) :
    HasLeftGHPartialDerivAt h i L x ↔ HasLeftGHDerivAt (coordSlice h x i) L (x i) := by
  exact Iff.rfl

/-- The gH-partial derivative $\frac{\partial \tilde{h}}{\partial x_i}(x)$ when it exists
(defaulting to `0` otherwise), recalled from `NonemptyInterval.ghPartialDeriv`. -/
noncomputable abbrev ghPartialDeriv {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (x : Fin n → ℝ) : NonemptyInterval ℝ :=
  NonemptyInterval.ghPartialDeriv h x i

/-- Uniqueness and exact value of `ghPartialDeriv` whenever `HasGHPartialDerivAt h i L x`
holds. -/
theorem ghPartialDeriv_eq_of_hasGHPartialDerivAt {n : ℕ}
    {h : (Fin n → ℝ) → NonemptyInterval ℝ} {i : Fin n} {L : NonemptyInterval ℝ}
    {x : Fin n → ℝ} (hL : HasGHPartialDerivAt h i L x) :
    ghPartialDeriv h i x = L :=
  hL.ghPartialDeriv_eq

/-- The gH-gradient $\nabla_{gH} \tilde{h}(x) =
\left(\frac{\partial \tilde{h}}{\partial x_1}(x), \dots,
\frac{\partial \tilde{h}}{\partial x_n}(x)\right)$ (`Gradient.tex`, lines 248–251),
recalled from `NonemptyInterval.ghGrad`. -/
noncomputable abbrev ghGradient {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (x : Fin n → ℝ) : Fin n → NonemptyInterval ℝ :=
  NonemptyInterval.ghGrad h x

/-! ### Scalar one-sided and two-sided partial derivatives -/

/-- Right partial derivative $\frac{\partial f_+}{\partial x_i}(x)$ of a scalar function
$f : \mathbb{R}^n \to \mathbb{R}$. -/
def HasRightPartialDerivAt {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (d : ℝ)
    (x : Fin n → ℝ) : Prop :=
  HasRightDerivAt (fun ζ => f (Function.update x i ζ)) d (x i)

theorem HasRightPartialDerivAt_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (d : ℝ)
    (x : Fin n → ℝ) :
    HasRightPartialDerivAt f i d x ↔
      HasRightDerivAt (fun ζ => f (Function.update x i ζ)) d (x i) :=
  Iff.rfl

/-- Left partial derivative $\frac{\partial f_-}{\partial x_i}(x)$ of a scalar function
$f : \mathbb{R}^n \to \mathbb{R}$. -/
def HasLeftPartialDerivAt {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (d : ℝ)
    (x : Fin n → ℝ) : Prop :=
  HasLeftDerivAt (fun ζ => f (Function.update x i ζ)) d (x i)

theorem HasLeftPartialDerivAt_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (d : ℝ)
    (x : Fin n → ℝ) :
    HasLeftPartialDerivAt f i d x ↔
      HasLeftDerivAt (fun ζ => f (Function.update x i ζ)) d (x i) :=
  Iff.rfl

/-- Partial derivative $\frac{\partial f}{\partial x_i}(x)$ of a scalar function
$f : \mathbb{R}^n \to \mathbb{R}$. -/
def HasPartialDerivAt {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (d : ℝ)
    (x : Fin n → ℝ) : Prop :=
  Tendsto (diffQuot (fun ζ => f (Function.update x i ζ)) (x i))
    (nhdsWithin 0 {0}ᶜ) (nhds d)

theorem HasPartialDerivAt_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (d : ℝ)
    (x : Fin n → ℝ) :
    HasPartialDerivAt f i d x ↔
      Tendsto (diffQuot (fun ζ => f (Function.update x i ζ)) (x i))
        (nhdsWithin 0 {0}ᶜ) (nhds d) :=
  Iff.rfl

/-- Bridge between `HasPartialDerivAt` and Mathlib's `HasDerivAt` along the $i$-th coordinate
slice. -/
theorem hasPartialDerivAt_iff_hasDerivAt {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (d : ℝ)
    (x : Fin n → ℝ) :
    HasPartialDerivAt f i d x ↔ HasDerivAt (fun ζ => f (Function.update x i ζ)) d (x i) :=
  tendsto_diffQuot_iff_hasDerivAt

/-! ### Theorem 3.1 and Proposition 3.1 -/

/-- **Theorem 3.1 (value and existence characterization)** (`\label{theorem 3.1 p3}`,
`Gradient.tex`, lines 325–368): For $\tilde{h} : \mathbb{R}^n \to \mathcal{I}(\mathbb{R})$,
$x \in \mathbb{R}^n$, and coordinate $i$, $L \in \mathcal{I}(\mathbb{R})$ is the gH-partial
derivative of $\tilde{h}$ with respect to $x_i$ at $x$ if and only if one of the four cases
(i)–(iv) holds for the coordinate slice $\Phi(\zeta) = \tilde{h}(x[i \mapsto \zeta])$ at
$\zeta = x_i$. -/
theorem hasGHPartialDerivAt_iff {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (L : NonemptyInterval ℝ) (x : Fin n → ℝ) :
    HasGHPartialDerivAt h i L x ↔
      (∃ dLp dUp dLm dUm,
        HasRightPartialDerivAt (fun y => (h y).fst) i dLp x ∧
        HasRightPartialDerivAt (fun y => (h y).snd) i dUp x ∧
        HasLeftPartialDerivAt (fun y => (h y).fst) i dLm x ∧
        HasLeftPartialDerivAt (fun y => (h y).snd) i dUm x ∧
        L = ⟨(min dLp dUp, max dLp dUp), min_le_max⟩ ∧
        L = ⟨(min dLm dUm, max dLm dUm), min_le_max⟩) ∨
      (∃ dLp dUp kL kU,
        HasRightPartialDerivAt (fun y => (h y).fst) i dLp x ∧
        HasRightPartialDerivAt (fun y => (h y).snd) i dUp x ∧
        IsLeftComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        L = ⟨(min dLp dUp, max dLp dUp), min_le_max⟩ ∧
        L.fst = kL ∧ L.snd = kU) ∨
      (∃ dLm dUm kL kU,
        HasLeftPartialDerivAt (fun y => (h y).fst) i dLm x ∧
        HasLeftPartialDerivAt (fun y => (h y).snd) i dUm x ∧
        IsRightComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        L = ⟨(min dLm dUm, max dLm dUm), min_le_max⟩ ∧
        L.fst = kL ∧ L.snd = kU) ∨
      (∃ kL kU,
        IsRightComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        IsLeftComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        L.fst = kL ∧ L.snd = kU) := by
  rw [hasGHPartialDerivAt_iff_coordSlice]
  exact hasGHDerivAt_iff (coordSlice h x i) L (x i)

/-- **Theorem 3.1 (existence form)** (`\label{theorem 3.1 p3}`, `Gradient.tex`,
lines 325–362): The gH-partial derivative of $\tilde{h}$ with respect to $x_i$ exists at $x$ if
and only if one of the four cases (i)–(iv) holds. -/
theorem exists_hasGHPartialDerivAt_iff {n : ℕ} (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    (∃ L, HasGHPartialDerivAt h i L x) ↔
      (∃ dLp dUp dLm dUm,
        HasRightPartialDerivAt (fun y => (h y).fst) i dLp x ∧
        HasRightPartialDerivAt (fun y => (h y).snd) i dUp x ∧
        HasLeftPartialDerivAt (fun y => (h y).fst) i dLm x ∧
        HasLeftPartialDerivAt (fun y => (h y).snd) i dUm x ∧
        (⟨(min dLp dUp, max dLp dUp), min_le_max⟩ : NonemptyInterval ℝ) =
          ⟨(min dLm dUm, max dLm dUm), min_le_max⟩) ∨
      (∃ dLp dUp kL kU,
        HasRightPartialDerivAt (fun y => (h y).fst) i dLp x ∧
        HasRightPartialDerivAt (fun y => (h y).snd) i dUp x ∧
        IsLeftComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        min dLp dUp = kL ∧ max dLp dUp = kU) ∨
      (∃ dLm dUm kL kU,
        HasLeftPartialDerivAt (fun y => (h y).fst) i dLm x ∧
        HasLeftPartialDerivAt (fun y => (h y).snd) i dUm x ∧
        IsRightComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        min dLm dUm = kL ∧ max dLm dUm = kU) ∨
      (∃ kL kU,
        IsRightComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        IsLeftComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU) := by
  constructor
  · rintro ⟨L, hL⟩
    rw [hasGHPartialDerivAt_iff h i L x] at hL
    rcases hL with ⟨dLp, dUp, dLm, dUm, h1, h2, h3, h4, hLr, hLl⟩ |
      ⟨dLp, dUp, kL, kU, h1, h2, hcomp, hLr, hkL, hkU⟩ |
      ⟨dLm, dUm, kL, kU, h1, h2, hcomp, hLr, hkL, hkU⟩ |
      ⟨kL, kU, hcompR, hcompL, _, _⟩
    · left
      exact ⟨dLp, dUp, dLm, dUm, h1, h2, h3, h4, hLr.symm.trans hLl⟩
    · right; left
      refine ⟨dLp, dUp, kL, kU, h1, h2, hcomp, ?_, ?_⟩
      · rw [← hkL, hLr]
      · rw [← hkU, hLr]
    · right; right; left
      refine ⟨dLm, dUm, kL, kU, h1, h2, hcomp, ?_, ?_⟩
      · rw [← hkL, hLr]
      · rw [← hkU, hLr]
    · right; right; right
      exact ⟨kL, kU, hcompR, hcompL⟩
  · rintro (⟨dLp, dUp, dLm, dUm, h1, h2, h3, h4, heq⟩ |
      ⟨dLp, dUp, kL, kU, h1, h2, hcomp, hkL, hkU⟩ |
      ⟨dLm, dUm, kL, kU, h1, h2, hcomp, hkL, hkU⟩ |
      ⟨kL, kU, hcompR, hcompL⟩)
    · refine ⟨⟨(min dLp dUp, max dLp dUp), min_le_max⟩, ?_⟩
      rw [hasGHPartialDerivAt_iff h i]
      left
      exact ⟨dLp, dUp, dLm, dUm, h1, h2, h3, h4, rfl, heq⟩
    · refine ⟨⟨(kL, kU), hcomp.lt.le⟩, ?_⟩
      rw [hasGHPartialDerivAt_iff h i]
      right; left
      refine ⟨dLp, dUp, kL, kU, h1, h2, hcomp, ?_, rfl, rfl⟩
      ext <;> simp [hkL, hkU]
    · refine ⟨⟨(kL, kU), hcomp.lt.le⟩, ?_⟩
      rw [hasGHPartialDerivAt_iff h i]
      right; right; left
      refine ⟨dLm, dUm, kL, kU, h1, h2, hcomp, ?_, rfl, rfl⟩
      ext <;> simp [hkL, hkU]
    · refine ⟨⟨(kL, kU), hcompR.lt.le⟩, ?_⟩
      rw [hasGHPartialDerivAt_iff h i]
      right; right; right
      exact ⟨kL, kU, hcompR, hcompL, rfl, rfl⟩

/-- **Theorem 3.1 (open-domain value and existence characterization)**
(`\label{theorem 3.1 p3}`, `Gradient.tex`, lines 325–368): For $\tilde{h} : \mathcal{S}
\overset{\text{open}}{\subseteq} \mathbb{R}^n \to \mathcal{I}(\mathbb{R})$, $x \in \mathcal{S}$,
and coordinate $i$, $L \in \mathcal{I}(\mathbb{R})$ is the gH-partial derivative of $\tilde{h}$
within $\mathcal{S}$ with respect to $x_i$ at $x$ if and only if one of the four cases (i)–(iv)
holds. -/
theorem hasGHPartialDerivWithinAt_iff {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsOpen S)
    {x : Fin n → ℝ} (hx : x ∈ S) (h : (Fin n → ℝ) → NonemptyInterval ℝ)
    (i : Fin n) (L : NonemptyInterval ℝ) :
    HasGHPartialDerivWithinAt h S i L x ↔
      (∃ dLp dUp dLm dUm,
        HasRightPartialDerivAt (fun y => (h y).fst) i dLp x ∧
        HasRightPartialDerivAt (fun y => (h y).snd) i dUp x ∧
        HasLeftPartialDerivAt (fun y => (h y).fst) i dLm x ∧
        HasLeftPartialDerivAt (fun y => (h y).snd) i dUm x ∧
        L = ⟨(min dLp dUp, max dLp dUp), min_le_max⟩ ∧
        L = ⟨(min dLm dUm, max dLm dUm), min_le_max⟩) ∨
      (∃ dLp dUp kL kU,
        HasRightPartialDerivAt (fun y => (h y).fst) i dLp x ∧
        HasRightPartialDerivAt (fun y => (h y).snd) i dUp x ∧
        IsLeftComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        L = ⟨(min dLp dUp, max dLp dUp), min_le_max⟩ ∧
        L.fst = kL ∧ L.snd = kU) ∨
      (∃ dLm dUm kL kU,
        HasLeftPartialDerivAt (fun y => (h y).fst) i dLm x ∧
        HasLeftPartialDerivAt (fun y => (h y).snd) i dUm x ∧
        IsRightComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        L = ⟨(min dLm dUm, max dLm dUm), min_le_max⟩ ∧
        L.fst = kL ∧ L.snd = kU) ∨
      (∃ kL kU,
        IsRightComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        IsLeftComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        L.fst = kL ∧ L.snd = kU) := by
  rw [hasGHPartialDerivWithinAt_iff_hasGHPartialDerivAt hS hx, hasGHPartialDerivAt_iff]

/-- **Theorem 3.1 (open-domain existence form)** (`\label{theorem 3.1 p3}`, `Gradient.tex`,
lines 325–362): For $\mathcal{S} \overset{\text{open}}{\subseteq} \mathbb{R}^n$ and
$x \in \mathcal{S}$, the gH-partial derivative of $\tilde{h}$ within $\mathcal{S}$ with respect
to $x_i$ exists at $x$ if and only if one of the four cases (i)–(iv) holds. -/
theorem exists_hasGHPartialDerivWithinAt_iff {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsOpen S)
    {x : Fin n → ℝ} (hx : x ∈ S) (h : (Fin n → ℝ) → NonemptyInterval ℝ) (i : Fin n) :
    (∃ L, HasGHPartialDerivWithinAt h S i L x) ↔
      (∃ dLp dUp dLm dUm,
        HasRightPartialDerivAt (fun y => (h y).fst) i dLp x ∧
        HasRightPartialDerivAt (fun y => (h y).snd) i dUp x ∧
        HasLeftPartialDerivAt (fun y => (h y).fst) i dLm x ∧
        HasLeftPartialDerivAt (fun y => (h y).snd) i dUm x ∧
        (⟨(min dLp dUp, max dLp dUp), min_le_max⟩ : NonemptyInterval ℝ) =
          ⟨(min dLm dUm, max dLm dUm), min_le_max⟩) ∨
      (∃ dLp dUp kL kU,
        HasRightPartialDerivAt (fun y => (h y).fst) i dLp x ∧
        HasRightPartialDerivAt (fun y => (h y).snd) i dUp x ∧
        IsLeftComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        min dLp dUp = kL ∧ max dLp dUp = kU) ∨
      (∃ dLm dUm kL kU,
        HasLeftPartialDerivAt (fun y => (h y).fst) i dLm x ∧
        HasLeftPartialDerivAt (fun y => (h y).snd) i dUm x ∧
        IsRightComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        min dLm dUm = kL ∧ max dLm dUm = kU) ∨
      (∃ kL kU,
        IsRightComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU ∧
        IsLeftComplementary
          (diffQuot (fun ζ => (coordSlice h x i ζ).fst) (x i))
          (diffQuot (fun ζ => (coordSlice h x i ζ).snd) (x i)) 0 kL kU) := by
  simp_rw [hasGHPartialDerivWithinAt_iff_hasGHPartialDerivAt hS hx]
  exact exists_hasGHPartialDerivAt_iff h i x

/-- **Proposition 3.1** (`Gradient.tex`, lines 452–459):
If the ordinary partial derivatives $\frac{\partial \tilde{h}^L}{\partial x_i}(x)$ and
$\frac{\partial \tilde{h}^U}{\partial x_i}(x)$ both exist, then the gH-partial derivative
$\frac{\partial \tilde{h}}{\partial x_i}(x)$ exists and equals
$\left[\min\left\{\frac{\partial \tilde{h}^L}{\partial x_i}(x),
\frac{\partial \tilde{h}^U}{\partial x_i}(x)\right\},
\max\left\{\frac{\partial \tilde{h}^L}{\partial x_i}(x),
\frac{\partial \tilde{h}^U}{\partial x_i}(x)\right\}\right]$. -/
theorem hasGHPartialDerivAt_of_endpoint_partial_derivs {n : ℕ}
    {h : (Fin n → ℝ) → NonemptyInterval ℝ} {i : Fin n} {dL dU : ℝ} {x : Fin n → ℝ}
    (hL : HasPartialDerivAt (fun y => (h y).fst) i dL x)
    (hU : HasPartialDerivAt (fun y => (h y).snd) i dU x) :
    HasGHPartialDerivAt h i ⟨(min dL dU, max dL dU), min_le_max⟩ x := by
  rw [hasGHPartialDerivAt_iff_coordSlice]
  exact NonemptyInterval.hasGHDerivAt_of_hasDerivAt
    ((hasPartialDerivAt_iff_hasDerivAt _ i dL x).mp hL)
    ((hasPartialDerivAt_iff_hasDerivAt _ i dU x).mp hU)

end Papers.arxiv_2509_07565
