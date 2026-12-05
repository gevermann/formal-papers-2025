module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Phuc Nguyen, Thai-Hung Nguyen,
   Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, Trung-Hieu Huynh, "Applications of optimal error
   bounds for some generalized two-step iterative processes in Banach spaces", arXiv:2510.16403
   (v1), https://arxiv.org/abs/2510.16403. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.IterativeSchemes
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Generalized Two-Step Iterative Processes and Optimal Error Bounds: Definitions

Core definitions, iterative schemes, explicit optimal bound sequences, and convergence-rate
comparison relations for `arXiv:2510.16403v1`, proved under standard Lean axioms.

## Source correspondence
- `OEB-2024-final.tex` §2 (`\label{Sec2}`, lines 93–146): Definitions 2.1–2.3 and processes `(I)`,
  `(IM)`, `(IG)`, `(G)`.
- `OEB-2024-final.tex` §3–§4 (lines 168–560): bound sequences `(3.3)`, `(3.8)`, `(3.10)`, `(3.13)`,
  `(4.5)`, `(4.8)`, ratio `\label{ratio-R}`, and Definition 4.1 (`\label{def-conv-rate}`).
-/

public section

namespace Papers.arxiv_2510_16403

open Filter Function Set
open scoped BigOperators Topology

section NonexpansiveClasses
variable {X : Type*} [NormedAddCommGroup X]

/-- $(\kappa, \alpha)$-nonexpansive mapping on $\Omega \subseteq X$:
$0 \le \kappa \le \alpha \le 1$, $T(\Omega) \subseteq \Omega$, and
$\kappa \|\xi - \eta\| \le \|T\xi - T\eta\| \le \alpha \|\xi - \eta\|$. -/
def IsKappaAlphaNonexpansiveOn (Ω : Set X) (κ α : ℝ) (T : X → X) : Prop :=
  0 ≤ κ ∧ κ ≤ α ∧ α ≤ 1 ∧ MapsTo T Ω Ω ∧
    ∀ ⦃ξ⦄, ξ ∈ Ω → ∀ ⦃η⦄, η ∈ Ω → κ * ‖ξ - η‖ ≤ ‖T ξ - T η‖ ∧ ‖T ξ - T η‖ ≤ α * ‖ξ - η‖
/-- Definitional equality for `IsKappaAlphaNonexpansiveOn`. -/
theorem isKappaAlphaNonexpansiveOn_def (Ω : Set X) (κ α : ℝ) (T : X → X) :
    IsKappaAlphaNonexpansiveOn Ω κ α T =
      (0 ≤ κ ∧ κ ≤ α ∧ α ≤ 1 ∧ MapsTo T Ω Ω ∧
        ∀ ⦃ξ⦄, ξ ∈ Ω → ∀ ⦃η⦄, η ∈ Ω →
          κ * ‖ξ - η‖ ≤ ‖T ξ - T η‖ ∧ ‖T ξ - T η‖ ≤ α * ‖ξ - η‖) := by rfl
/-- Unfolding equivalence for `IsKappaAlphaNonexpansiveOn`. -/
@[simp, grind =] theorem isKappaAlphaNonexpansiveOn_iff {Ω : Set X} {κ α : ℝ} {T : X → X} :
    IsKappaAlphaNonexpansiveOn Ω κ α T ↔
      0 ≤ κ ∧ κ ≤ α ∧ α ≤ 1 ∧ MapsTo T Ω Ω ∧
        ∀ ⦃ξ⦄, ξ ∈ Ω → ∀ ⦃η⦄, η ∈ Ω →
          κ * ‖ξ - η‖ ≤ ‖T ξ - T η‖ ∧ ‖T ξ - T η‖ ≤ α * ‖ξ - η‖ := Iff.rfl
/-- Nonnegativity of $\kappa$ for a $(\kappa, \alpha)$-nonexpansive mapping. -/
theorem IsKappaAlphaNonexpansiveOn.nonneg_kappa {Ω : Set X} {κ α : ℝ} {T : X → X}
    (h : IsKappaAlphaNonexpansiveOn Ω κ α T) : 0 ≤ κ := h.1
/-- Ordering $\kappa \le \alpha$ for a $(\kappa, \alpha)$-nonexpansive mapping. -/
theorem IsKappaAlphaNonexpansiveOn.kappa_le_alpha {Ω : Set X} {κ α : ℝ} {T : X → X}
    (h : IsKappaAlphaNonexpansiveOn Ω κ α T) : κ ≤ α := h.2.1
/-- Upper bound $\alpha \le 1$ for a $(\kappa, \alpha)$-nonexpansive mapping. -/
theorem IsKappaAlphaNonexpansiveOn.alpha_le_one {Ω : Set X} {κ α : ℝ} {T : X → X}
    (h : IsKappaAlphaNonexpansiveOn Ω κ α T) : α ≤ 1 := h.2.2.1
/-- Self-mapping invariance $T(\Omega) \subseteq \Omega$ for $(\kappa, \alpha)$-nonexpansive
mappings. -/
theorem IsKappaAlphaNonexpansiveOn.mapsTo {Ω : Set X} {κ α : ℝ} {T : X → X}
    (h : IsKappaAlphaNonexpansiveOn Ω κ α T) : MapsTo T Ω Ω := h.2.2.2.1

/-- $(\kappa, \alpha)$-contraction on $\Omega$: $(\kappa, \alpha)$-nonexpansive with
$\alpha < 1$. -/
def IsKappaAlphaContractionOn (Ω : Set X) (κ α : ℝ) (T : X → X) : Prop :=
  IsKappaAlphaNonexpansiveOn Ω κ α T ∧ α < 1
/-- Definitional equality for `IsKappaAlphaContractionOn`. -/
theorem isKappaAlphaContractionOn_def (Ω : Set X) (κ α : ℝ) (T : X → X) :
    IsKappaAlphaContractionOn Ω κ α T = (IsKappaAlphaNonexpansiveOn Ω κ α T ∧ α < 1) := by rfl
/-- Unfolding equivalence for `IsKappaAlphaContractionOn`. -/
@[simp, grind =] theorem isKappaAlphaContractionOn_iff {Ω : Set X} {κ α : ℝ} {T : X → X} :
    IsKappaAlphaContractionOn Ω κ α T ↔ IsKappaAlphaNonexpansiveOn Ω κ α T ∧ α < 1 := Iff.rfl

/-- $\alpha$-nonexpansive mapping on $\Omega$: $(0, \alpha)$-nonexpansive on $\Omega$. -/
def IsAlphaNonexpansiveOn (Ω : Set X) (α : ℝ) (T : X → X) : Prop :=
  IsKappaAlphaNonexpansiveOn Ω 0 α T
/-- Definitional equality for `IsAlphaNonexpansiveOn`. -/
theorem isAlphaNonexpansiveOn_def (Ω : Set X) (α : ℝ) (T : X → X) :
    IsAlphaNonexpansiveOn Ω α T = IsKappaAlphaNonexpansiveOn Ω 0 α T := by rfl
/-- Unfolding equivalence for `IsAlphaNonexpansiveOn`. -/
@[simp, grind =] theorem isAlphaNonexpansiveOn_iff {Ω : Set X} {α : ℝ} {T : X → X} :
    IsAlphaNonexpansiveOn Ω α T ↔
      0 ≤ α ∧ α ≤ 1 ∧ MapsTo T Ω Ω ∧
        ∀ ⦃ξ⦄, ξ ∈ Ω → ∀ ⦃η⦄, η ∈ Ω → ‖T ξ - T η‖ ≤ α * ‖ξ - η‖ := by
  simp only [IsAlphaNonexpansiveOn, isKappaAlphaNonexpansiveOn_iff, le_refl, true_and, zero_mul]
  exact ⟨fun ⟨hα0, hα1, hmap, h⟩ ↦ ⟨hα0, hα1, hmap, fun _ hξ _ hη ↦ (h hξ hη).2⟩,
    fun ⟨hα0, hα1, hmap, h⟩ ↦ ⟨hα0, hα1, hmap, fun _ hξ _ hη ↦ ⟨norm_nonneg _, h hξ hη⟩⟩⟩

/-- $\alpha$-contraction on $\Omega$: $(0, \alpha)$-contraction on $\Omega$. -/
def IsAlphaContractionOn (Ω : Set X) (α : ℝ) (T : X → X) : Prop :=
  IsKappaAlphaContractionOn Ω 0 α T
/-- Definitional equality for `IsAlphaContractionOn`. -/
theorem isAlphaContractionOn_def (Ω : Set X) (α : ℝ) (T : X → X) :
    IsAlphaContractionOn Ω α T = IsKappaAlphaContractionOn Ω 0 α T := by rfl
/-- Unfolding equivalence for `IsAlphaContractionOn`. -/
@[simp, grind =] theorem isAlphaContractionOn_iff {Ω : Set X} {α : ℝ} {T : X → X} :
    IsAlphaContractionOn Ω α T ↔ IsAlphaNonexpansiveOn Ω α T ∧ α < 1 := Iff.rfl

/-- Inclusion of $(\kappa, \alpha)$-contractions into $\alpha$-contractions and
$(\kappa, \alpha)$-nonexpansive maps. -/
theorem IsKappaAlphaContractionOn.mem_inter {Ω : Set X} {κ α : ℝ} {T : X → X}
    (h : IsKappaAlphaContractionOn Ω κ α T) :
    IsAlphaContractionOn Ω α T ∧ IsKappaAlphaNonexpansiveOn Ω κ α T := by
  obtain ⟨⟨hκ0, hκα, hα1, hmap, hlip⟩, hlt⟩ := h
  refine ⟨⟨?_, hlt⟩, ⟨hκ0, hκα, hα1, hmap, hlip⟩⟩
  rw [isKappaAlphaNonexpansiveOn_iff]
  exact ⟨le_rfl, hκ0.trans hκα, hα1, hmap, fun _ hξ _ hη ↦
    ⟨by simpa only [zero_mul] using norm_nonneg _, (hlip hξ hη).2⟩⟩

/-- Every $(\kappa, \alpha)$-nonexpansive mapping is $\alpha$-nonexpansive. -/
theorem IsKappaAlphaNonexpansiveOn.isAlphaNonexpansiveOn {Ω : Set X} {κ α : ℝ} {T : X → X}
    (h : IsKappaAlphaNonexpansiveOn Ω κ α T) : IsAlphaNonexpansiveOn Ω α T := by
  obtain ⟨hκ0, hκα, hα1, hmap, hlip⟩ := h
  rw [isAlphaNonexpansiveOn_iff]
  exact ⟨hκ0.trans hκα, hα1, hmap, fun _ hξ _ hη ↦ (hlip hξ hη).2⟩

/-- Every $\alpha$-contraction or $(\kappa, \alpha)$-nonexpansive map is $\alpha$-nonexpansive. -/
theorem isAlphaNonexpansiveOn_of_contraction_or_nonexpansive {Ω : Set X} {κ α : ℝ} {T : X → X}
    (h : IsAlphaContractionOn Ω α T ∨ IsKappaAlphaNonexpansiveOn Ω κ α T) :
    IsAlphaNonexpansiveOn Ω α T :=
  h.elim (fun hC ↦ hC.1) IsKappaAlphaNonexpansiveOn.isAlphaNonexpansiveOn

/-- Bridge between $1$-nonexpansive mappings on $\Omega$ and canonical `IsNonexpansiveOn Ω T`. -/
theorem isAlphaNonexpansiveOn_one_iff {Ω : Set X} {T : X → X} :
    IsAlphaNonexpansiveOn Ω 1 T ↔ MapsTo T Ω Ω ∧ IsNonexpansiveOn Ω T := by
  simp [isAlphaNonexpansiveOn_iff, isNonexpansiveOn_iff]

/-- Distance bounds at a fixed point $x^* \in \Omega$ for a $(\kappa, \alpha)$-nonexpansive map. -/
theorem IsKappaAlphaNonexpansiveOn.bounds_fixedPt {Ω : Set X} {κ α : ℝ} {T : X → X}
    (hT : IsKappaAlphaNonexpansiveOn Ω κ α T) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStar : IsFixedPt T xStar) {ξ : X} (hξ : ξ ∈ Ω) :
    κ * ‖ξ - xStar‖ ≤ ‖T ξ - xStar‖ ∧ ‖T ξ - xStar‖ ≤ α * ‖ξ - xStar‖ := by
  simpa [hxStar.eq] using hT.2.2.2.2 hξ hxStarΩ

/-- Upper distance bound at a fixed point $x^* \in \Omega$ for an $\alpha$-nonexpansive mapping. -/
theorem IsAlphaNonexpansiveOn.norm_sub_fixedPt_le {Ω : Set X} {α : ℝ} {T : X → X}
    (hT : IsAlphaNonexpansiveOn Ω α T) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStar : IsFixedPt T xStar) {ξ : X} (hξ : ξ ∈ Ω) :
    ‖T ξ - xStar‖ ≤ α * ‖ξ - xStar‖ :=
  (hT.bounds_fixedPt hxStarΩ hxStar hξ).2

end NonexpansiveClasses

section AbstractIteration
variable {X : Type*}

/-- Abstract iterative process: $x_0$ given and $x_{n+1} = \mathcal{P}(x_n)$ for all $n$. -/
def abstractIterSeq (P : X → X) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => P (abstractIterSeq P x₀ n)
/-- Initial value of `abstractIterSeq`. -/
@[simp, grind =] theorem abstractIterSeq_zero (P : X → X) (x₀ : X) :
    abstractIterSeq P x₀ 0 = x₀ := by rfl
/-- Step recurrence of `abstractIterSeq`. -/
@[simp, grind =] theorem abstractIterSeq_succ (P : X → X) (x₀ : X) (n : ℕ) :
    abstractIterSeq P x₀ (n + 1) = P (abstractIterSeq P x₀ n) := by rfl
/-- Bridge identifying `abstractIterSeq` with canonical `picardIter`. -/
theorem abstractIterSeq_eq_picardIter (P : X → X) (x₀ : X) (n : ℕ) :
    abstractIterSeq P x₀ n = picardIter P x₀ n := by
  induction n with
  | zero => rw [abstractIterSeq_zero, picardIter_zero]
  | succ n ih => rw [abstractIterSeq_succ, picardIter_succ, ih]
/-- If $x_0 = x^*$ and $\mathcal{P}(x^*) = x^*$, then $x_n = x^*$ for all $n \in \mathbb{N}$. -/
theorem abstractIterSeq_eq_of_isFixedPt {P : X → X} {xStar : X} (hP : IsFixedPt P xStar) (n : ℕ) :
    abstractIterSeq P xStar n = xStar := by
  rw [abstractIterSeq_eq_picardIter]; exact picardIter_eq_of_isFixedPt hP n

end AbstractIteration

section TwoStepIterations
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Improved Ishikawa iteration `(I)`: $y_n = (1 - a_n) x_n + a_n T_1(x_n)$,
$x_{n+1} = (1 - b_n) x_n + b_n T_2(y_n)$. -/
def ishikawaIterI (T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    let xn := ishikawaIterI T₁ T₂ a b x₀ n
    (1 - b n) • xn + b n • T₂ (krasnoselskiiAvg (a n) T₁ xn)
/-- Initial value of `ishikawaIterI`. -/
@[simp, grind =] theorem ishikawaIterI_zero (T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) :
    ishikawaIterI T₁ T₂ a b x₀ 0 = x₀ := by rfl
/-- Step recurrence of `ishikawaIterI`. -/
@[simp, grind =] theorem ishikawaIterI_succ (T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    ishikawaIterI T₁ T₂ a b x₀ (n + 1) =
      (1 - b n) • ishikawaIterI T₁ T₂ a b x₀ n +
        b n • T₂ ((1 - a n) • ishikawaIterI T₁ T₂ a b x₀ n +
          a n • T₁ (ishikawaIterI T₁ T₂ a b x₀ n)) := by rfl
/-- One-step operator $\mathcal{P}_{T_1, T_2}(\xi) = (1 - b)\xi + b T_2((1 - a)\xi + a T_1(\xi))$
for `(I)`. -/
def ishikawaIterIStep (T₁ T₂ : X → X) (a b : ℝ) (ξ : X) : X :=
  (1 - b) • ξ + b • T₂ ((1 - a) • ξ + a • T₁ ξ)
/-- Evaluation formula for `ishikawaIterIStep`. -/
@[simp, grind =] theorem ishikawaIterIStep_apply (T₁ T₂ : X → X) (a b : ℝ) (ξ : X) :
    ishikawaIterIStep T₁ T₂ a b ξ = (1 - b) • ξ + b • T₂ ((1 - a) • ξ + a • T₁ ξ) := by rfl
/-- Each step of `ishikawaIterI` matches `ishikawaIterIStep`. -/
theorem ishikawaIterI_succ_eq_step (T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    ishikawaIterI T₁ T₂ a b x₀ (n + 1) =
      ishikawaIterIStep T₁ T₂ (a n) (b n) (ishikawaIterI T₁ T₂ a b x₀ n) := by rfl
/-- Bridge identifying single-operator `ishikawaIterI` with canonical `ishikawaIter`. -/
theorem ishikawaIterI_self_eq_ishikawaIter (T : X → X) (a b : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    ishikawaIterI T T a b x₀ n = ishikawaIter b a T x₀ n := by
  induction n with
  | zero => rw [ishikawaIterI_zero, ishikawaIter_zero]
  | succ n ih => rw [ishikawaIterI_succ, ishikawaIter_succ, ih]

/-- Modified Ishikawa iteration `(IM)`: $y_n = (1 - a_n) x_n + a_n T_1(x_n)$,
$x_{n+1} = (1 - b_n) y_n + b_n T_2(y_n)$. -/
def ishikawaIterIM (T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => krasnoselskiiAvg (b n) T₂ (krasnoselskiiAvg (a n) T₁ (ishikawaIterIM T₁ T₂ a b x₀ n))
/-- Initial value of `ishikawaIterIM`. -/
@[simp, grind =] theorem ishikawaIterIM_zero (T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) :
    ishikawaIterIM T₁ T₂ a b x₀ 0 = x₀ := by rfl
/-- Step recurrence of `ishikawaIterIM`. -/
@[simp, grind =] theorem ishikawaIterIM_succ (T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    ishikawaIterIM T₁ T₂ a b x₀ (n + 1) =
      krasnoselskiiAvg (b n) T₂ (krasnoselskiiAvg (a n) T₁ (ishikawaIterIM T₁ T₂ a b x₀ n)) := by
  rfl

/-- Generalized Ishikawa iteration `(IG)`: $y_n = (1 - a_n) x_n + a_n T_1(x_n)$,
$x_{n+1} = (1 - b_n) T_1(y_n) + b_n T_2(y_n)$. -/
def ishikawaIterIG (T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    let yn := krasnoselskiiAvg (a n) T₁ (ishikawaIterIG T₁ T₂ a b x₀ n)
    (1 - b n) • T₁ yn + b n • T₂ yn
/-- Initial value of `ishikawaIterIG`. -/
@[simp, grind =] theorem ishikawaIterIG_zero (T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) :
    ishikawaIterIG T₁ T₂ a b x₀ 0 = x₀ := by rfl
/-- Step recurrence of `ishikawaIterIG`. -/
@[simp, grind =] theorem ishikawaIterIG_succ (T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    ishikawaIterIG T₁ T₂ a b x₀ (n + 1) =
      (1 - b n) • T₁ (krasnoselskiiAvg (a n) T₁ (ishikawaIterIG T₁ T₂ a b x₀ n)) +
        b n • T₂ (krasnoselskiiAvg (a n) T₁ (ishikawaIterIG T₁ T₂ a b x₀ n)) := by rfl

/-- Generalized two-step iteration `(G)`: $y_n = (1 - a_n) S_1(x_n) + a_n T_1(x_n)$,
$x_{n+1} = (1 - b_n) S_2(y_n) + b_n T_2(y_n)$. -/
def generalizedIterG (S₁ S₂ T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    let xn := generalizedIterG S₁ S₂ T₁ T₂ a b x₀ n
    let yn := (1 - a n) • S₁ xn + a n • T₁ xn
    (1 - b n) • S₂ yn + b n • T₂ yn
/-- Initial value of `generalizedIterG`. -/
@[simp, grind =] theorem generalizedIterG_zero (S₁ S₂ T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X) :
    generalizedIterG S₁ S₂ T₁ T₂ a b x₀ 0 = x₀ := by rfl
/-- Step recurrence of `generalizedIterG`. -/
@[simp, grind =] theorem generalizedIterG_succ (S₁ S₂ T₁ T₂ : X → X) (a b : ℕ → ℝ) (x₀ : X)
    (n : ℕ) :
    generalizedIterG S₁ S₂ T₁ T₂ a b x₀ (n + 1) =
      (1 - b n) • S₂ ((1 - a n) • S₁ (generalizedIterG S₁ S₂ T₁ T₂ a b x₀ n) +
        a n • T₁ (generalizedIterG S₁ S₂ T₁ T₂ a b x₀ n)) +
      b n • T₂ ((1 - a n) • S₁ (generalizedIterG S₁ S₂ T₁ T₂ a b x₀ n) +
        a n • T₁ (generalizedIterG S₁ S₂ T₁ T₂ a b x₀ n)) := by rfl

end TwoStepIterations

section OptimalErrorBoundsAndSequences
variable {X : Type*} [NormedAddCommGroup X]

/-- Lower error bound predicate: $L_n \ge 0$ and $L_n \|x_0 - x^*\| \le \|x_{n+1} - x^*\|$. -/
def IsLowerErrorBound (L : ℕ → ℝ) (x : ℕ → X) (xStar : X) : Prop :=
  (∀ n, 0 ≤ L n) ∧ ∀ n, L n * ‖x 0 - xStar‖ ≤ ‖x (n + 1) - xStar‖
/-- Unfolding equivalence for `IsLowerErrorBound`. -/
@[simp, grind =] theorem isLowerErrorBound_iff {L : ℕ → ℝ} {x : ℕ → X} {xStar : X} :
    IsLowerErrorBound L x xStar ↔
      (∀ n, 0 ≤ L n) ∧ ∀ n, L n * ‖x 0 - xStar‖ ≤ ‖x (n + 1) - xStar‖ := Iff.rfl

/-- Upper error bound predicate: $U_n \ge 0$ and $\|x_{n+1} - x^*\| \le U_n \|x_0 - x^*\|$. -/
def IsUpperErrorBound (U : ℕ → ℝ) (x : ℕ → X) (xStar : X) : Prop :=
  (∀ n, 0 ≤ U n) ∧ ∀ n, ‖x (n + 1) - xStar‖ ≤ U n * ‖x 0 - xStar‖
/-- Unfolding equivalence for `IsUpperErrorBound`. -/
@[simp, grind =] theorem isUpperErrorBound_iff {U : ℕ → ℝ} {x : ℕ → X} {xStar : X} :
    IsUpperErrorBound U x xStar ↔
      (∀ n, 0 ≤ U n) ∧ ∀ n, ‖x (n + 1) - xStar‖ ≤ U n * ‖x 0 - xStar‖ := Iff.rfl

/-- Optimal lower error bound over an admissible family `Adm` with equality on a witness
$x_0 \ne x^*$. -/
def IsOptimalLowerErrorBound {ι : Type*} (Adm : ι → Prop) (seq : ι → ℕ → X) (fixed : ι → X)
    (L : ℕ → ℝ) : Prop :=
  (∀ i, Adm i → IsLowerErrorBound L (seq i) (fixed i)) ∧
    ∃ i, Adm i ∧ seq i 0 ≠ fixed i ∧ ∀ n, ‖seq i (n + 1) - fixed i‖ = L n * ‖seq i 0 - fixed i‖
/-- Unfolding equivalence for `IsOptimalLowerErrorBound`. -/
@[simp, grind =] theorem isOptimalLowerErrorBound_iff {ι : Type*} {Adm : ι → Prop}
    {seq : ι → ℕ → X} {fixed : ι → X} {L : ℕ → ℝ} :
    IsOptimalLowerErrorBound Adm seq fixed L ↔
      (∀ i, Adm i → IsLowerErrorBound L (seq i) (fixed i)) ∧
        ∃ i, Adm i ∧ seq i 0 ≠ fixed i ∧
          ∀ n, ‖seq i (n + 1) - fixed i‖ = L n * ‖seq i 0 - fixed i‖ := Iff.rfl

/-- Optimal upper error bound over an admissible family `Adm` with equality on a witness
$x_0 \ne x^*$. -/
def IsOptimalUpperErrorBound {ι : Type*} (Adm : ι → Prop) (seq : ι → ℕ → X) (fixed : ι → X)
    (U : ℕ → ℝ) : Prop :=
  (∀ i, Adm i → IsUpperErrorBound U (seq i) (fixed i)) ∧
    ∃ i, Adm i ∧ seq i 0 ≠ fixed i ∧ ∀ n, ‖seq i (n + 1) - fixed i‖ = U n * ‖seq i 0 - fixed i‖
/-- Unfolding equivalence for `IsOptimalUpperErrorBound`. -/
@[simp, grind =] theorem isOptimalUpperErrorBound_iff {ι : Type*} {Adm : ι → Prop}
    {seq : ι → ℕ → X} {fixed : ι → X} {U : ℕ → ℝ} :
    IsOptimalUpperErrorBound Adm seq fixed U ↔
      (∀ i, Adm i → IsUpperErrorBound U (seq i) (fixed i)) ∧
        ∃ i, Adm i ∧ seq i 0 ≠ fixed i ∧
          ∀ n, ‖seq i (n + 1) - fixed i‖ = U n * ‖seq i 0 - fixed i‖ := Iff.rfl

/-- Explicit optimal upper bound sequence $\mathcal{U}_n^{IG}$ for `(IG)`. -/
def upperBoundIG (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), ((1 - (1 - α₁) * a k) * (α₁ + (α₂ - α₁) * b k))
/-- Definitional equality for `upperBoundIG`. -/
theorem upperBoundIG_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    upperBoundIG α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), ((1 - (1 - α₁) * a k) * (α₁ + (α₂ - α₁) * b k)) := by rfl

/-- Explicit optimal lower bound sequence $\mathcal{L}_n^{IG}$ for `(IG)`. -/
def lowerBoundIG (κ₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), ((1 - (1 + κ₁) * a k) * (κ₁ - (κ₁ + α₂) * b k))
/-- Definitional equality for `lowerBoundIG`. -/
theorem lowerBoundIG_def (κ₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    lowerBoundIG κ₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), ((1 - (1 + κ₁) * a k) * (κ₁ - (κ₁ + α₂) * b k)) := by rfl

/-- Explicit optimal upper bound sequence $\mathcal{U}_n^G$ for `(G)`. -/
def upperBoundG (α₁ α₂ β₁ β₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), ((β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k))
/-- Definitional equality for `upperBoundG`. -/
theorem upperBoundG_def (α₁ α₂ β₁ β₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    upperBoundG α₁ α₂ β₁ β₂ a b n =
      ∏ k ∈ Finset.range (n + 1), ((β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k)) := by rfl

/-- Explicit optimal lower bound sequence $\mathcal{L}_n^G$ for `(G)`. -/
def lowerBoundG (κ₁ κ₂ α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), ((κ₁ - (κ₁ + α₁) * a k) * (κ₂ - (κ₂ + α₂) * b k))
/-- Definitional equality for `lowerBoundG`. -/
theorem lowerBoundG_def (κ₁ κ₂ α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    lowerBoundG κ₁ κ₂ α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), ((κ₁ - (κ₁ + α₁) * a k) * (κ₂ - (κ₂ + α₂) * b k)) := by rfl

/-- Lower error bound sequence $\mathcal{L}_n^I$ for `(I)`. -/
def lowerBoundI (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), (1 - b k - α₂ * b k * (1 - (1 - α₁) * a k))
/-- Definitional equality for `lowerBoundI`. -/
theorem lowerBoundI_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    lowerBoundI α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), (1 - b k - α₂ * b k * (1 - (1 - α₁) * a k)) := by rfl

/-- Lower error bound sequence $\mathcal{L}_n^{IM}$ for `(IM)`. -/
def lowerBoundIM (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), ((1 - (1 + α₁) * a k) * (1 - (1 + α₂) * b k))
/-- Definitional equality for `lowerBoundIM`. -/
theorem lowerBoundIM_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    lowerBoundIM α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), ((1 - (1 + α₁) * a k) * (1 - (1 + α₂) * b k)) := by rfl

/-- Convergence-rate ratio $\mathcal{R}(x, u, x^*)$: $0$ if $x = u = x^*$, $1$ if $u = x^*$ and
$x \ne x^*$, and $\|x - x^*\| / \|u - x^*\|$ otherwise. -/
noncomputable def convRateRatio (x u xStar : X) : ℝ := by
  classical
  exact if u = xStar then (if x = xStar then 0 else 1) else ‖x - xStar‖ / ‖u - xStar‖
/-- When $x = u = x^*$, `convRateRatio x u xStar` equals $0$. -/
theorem convRateRatio_of_eq_of_eq {x u xStar : X} (hx : x = xStar) (hu : u = xStar) :
    convRateRatio x u xStar = 0 := by classical unfold convRateRatio; simp [hx, hu]
/-- When $u = x^*$ and $x \ne x^*$, `convRateRatio x u xStar` equals $1$. -/
theorem convRateRatio_of_ne_of_eq {x u xStar : X} (hx : x ≠ xStar) (hu : u = xStar) :
    convRateRatio x u xStar = 1 := by classical unfold convRateRatio; simp [hx, hu]
/-- When $u \ne x^*$, `convRateRatio x u xStar` equals $\|x - x^*\| / \|u - x^*\|$. -/
theorem convRateRatio_of_ne {x u xStar : X} (hu : u ≠ xStar) :
    convRateRatio x u xStar = ‖x - xStar‖ / ‖u - xStar‖ := by
  classical unfold convRateRatio; simp [hu]
/-- Nonnegativity of `convRateRatio`. -/
theorem convRateRatio_nonneg (x u xStar : X) : 0 ≤ convRateRatio x u xStar := by
  by_cases hu : u = xStar
  · by_cases hx : x = xStar
    · rw [convRateRatio_of_eq_of_eq hx hu]
    · rw [convRateRatio_of_ne_of_eq hx hu]; exact zero_le_one
  · rw [convRateRatio_of_ne hu]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- At $x = u = x^*$, `convRateRatio` vanishes. -/
@[simp] theorem convRateRatio_self_right (xStar : X) : convRateRatio xStar xStar xStar = 0 :=
  convRateRatio_of_eq_of_eq rfl rfl

/-- Faster convergence relation: $(x_n)$ converges to $x^*$ faster than $(u_n)$ if
$\lim_{n \to \infty} \mathcal{R}(x_n, u_n, x^*) = 0$. -/
def ConvergesFasterThan (x u : ℕ → X) (xStar : X) : Prop :=
  Tendsto (fun n ↦ convRateRatio (x n) (u n) xStar) atTop (nhds 0)
/-- Definitional equality for `ConvergesFasterThan`. -/
theorem convergesFasterThan_def (x u : ℕ → X) (xStar : X) :
    ConvergesFasterThan x u xStar =
      Tendsto (fun n ↦ convRateRatio (x n) (u n) xStar) atTop (nhds 0) := by rfl
/-- Unfolding equivalence for `ConvergesFasterThan`. -/
@[simp, grind =] theorem convergesFasterThan_iff {x u : ℕ → X} {xStar : X} :
    ConvergesFasterThan x u xStar ↔
      Tendsto (fun n ↦ convRateRatio (x n) (u n) xStar) atTop (nhds 0) := Iff.rfl

end OptimalErrorBoundsAndSequences

end Papers.arxiv_2510_16403
