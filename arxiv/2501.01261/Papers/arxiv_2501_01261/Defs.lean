module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Anastasiia Lianha,
   "On stable pairs of Hahn and extremal sections of separately continuous functions on the
   products with a scattered multiplier", arXiv:2501.01261, https://arxiv.org/abs/2501.01261v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.Eberlein.Namioka
public import PaperLib.Topology.UniformSpace.ExtendedRealCompression
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Separation.GDelta

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# Core Definitions for Stable Pairs of Hahn and Extremal Sections

This module defines the fundamental notions from Maslyuchenko and Lianha (`arXiv:2501.01261`),
Section 1–2: minimal and maximal sections $\wedge_f$ and $\vee_f$, pairs of Hahn, countable pairs
of Hahn, stable pairs of Hahn, stable convergence and the first stable Baire class, functionally
closed sets, and $\sigma$-continuous functions, together with order-homeomorphism bridges between
`EReal` and `[0, 1]`.

## Main declarations

- `Papers.arxiv_2501_01261.erealOrderIsoUnit`,
  `Papers.arxiv_2501_01261.erealHomeomorphUnit`: order isomorphism and homeomorphism between
  `EReal` and `Set.Icc (0 : ℝ) 1`.
- `Papers.arxiv_2501_01261.minSection`, `Papers.arxiv_2501_01261.maxSection`,
  `Papers.arxiv_2501_01261.minSectionReal`, `Papers.arxiv_2501_01261.maxSectionReal`,
  `Papers.arxiv_2501_01261.minSectionUnit`, `Papers.arxiv_2501_01261.maxSectionUnit`:
  minimal and maximal sections $\wedge_f$ and $\vee_f$ for `EReal`-, `ℝ`-, and `[0, 1]`-valued
  functions.
- `Papers.arxiv_2501_01261.IsPairOfHahn`,
  `Papers.arxiv_2501_01261.IsCountablePairOfHahn`,
  `Papers.arxiv_2501_01261.IsStablePairOfHahn`,
  `Papers.arxiv_2501_01261.IsStablePairOfHahnUnit`: pairs of Hahn, countable pairs of Hahn, and
  stable pairs of Hahn on `EReal` and `[0, 1]`.
- `Papers.arxiv_2501_01261.TendstoStably`,
  `Papers.arxiv_2501_01261.IsFirstStableBaireClass`,
  `Papers.arxiv_2501_01261.IsFunctionallyClosed`,
  `Papers.arxiv_2501_01261.IsSigmaContinuous`: stable convergence, first stable Baire class,
  functionally closed subsets, and $\sigma$-continuous maps.

## Source correspondence

- `main.tex` (`arXiv:2501.01261`):
  - Section 1 (`Introduction`, lines 145–163): `minSection`, `maxSection`, `IsPairOfHahn`,
    `IsCountablePairOfHahn`, `IsStablePairOfHahn`.
  - Section 2 (`\label{secStablePairs}`, lines 167–309): `TendstoStably`,
    `IsFirstStableBaireClass`, `IsFunctionallyClosed`, `IsSigmaContinuous`, and order-homeomorphism
    reduction `EReal ≃ₜ [0, 1]`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology

namespace Papers.arxiv_2501_01261

section ERealUnitBridge

/-- Canonical order isomorphism between `EReal` and `Set.Icc (0 : ℝ) 1`. -/
noncomputable def erealOrderIsoUnit : EReal ≃o Icc (0 : ℝ) 1 :=
  EReal.orderIsoIccNegOneOne.trans
    { toFun := fun y ↦ ⟨((y : ℝ) + 1) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
      invFun := fun y ↦ ⟨2 * (y : ℝ) - 1, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
      left_inv := fun y ↦ by ext; dsimp; ring
      right_inv := fun y ↦ by ext; dsimp; ring
      map_rel_iff' := fun {a b} ↦ by
        change ((a : ℝ) + 1) / 2 ≤ ((b : ℝ) + 1) / 2 ↔ (a : ℝ) ≤ (b : ℝ)
        constructor <;> intro h <;> linarith }

/-- Canonical homeomorphism between `EReal` and `Set.Icc (0 : ℝ) 1`. -/
noncomputable def erealHomeomorphUnit : EReal ≃ₜ Icc (0 : ℝ) 1 :=
  EReal.homeomorphIccNegOneOne.trans
    { toEquiv :=
        { toFun := fun y ↦ ⟨((y : ℝ) + 1) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
          invFun := fun y ↦ ⟨2 * (y : ℝ) - 1, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
          left_inv := fun y ↦ by ext; dsimp; ring
          right_inv := fun y ↦ by ext; dsimp; ring }
      continuous_toFun :=
        ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _
      continuous_invFun :=
        ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _ }

@[simp]
theorem erealHomeomorphUnit_apply (y : EReal) :
    erealHomeomorphUnit y = erealOrderIsoUnit y :=
  rfl

@[simp]
theorem erealHomeomorphUnit_symm_apply (y : Icc (0 : ℝ) 1) :
    erealHomeomorphUnit.symm y = erealOrderIsoUnit.symm y :=
  rfl

theorem erealOrderIsoUnit_le_iff {a b : EReal} :
    erealOrderIsoUnit a ≤ erealOrderIsoUnit b ↔ a ≤ b :=
  erealOrderIsoUnit.le_iff_le

theorem erealOrderIsoUnit_symm_le_iff {a b : Icc (0 : ℝ) 1} :
    erealOrderIsoUnit.symm a ≤ erealOrderIsoUnit.symm b ↔ a ≤ b :=
  erealOrderIsoUnit.symm.le_iff_le

end ERealUnitBridge

section ExtremalSections

/-- The minimal section $\wedge_f(x) = \inf_{y \in Y} f(x, y)$ of
$f : X \to Y \to \overline{\mathbb{R}}$. -/
noncomputable def minSection {X Y : Type*} (f : X → Y → EReal) (x : X) : EReal :=
  ⨅ y : Y, f x y

/-- Definitional unfolding of `minSection`. -/
theorem minSection_def {X Y : Type*} (f : X → Y → EReal) :
    minSection f = fun x ↦ ⨅ y : Y, f x y :=
  rfl

@[simp]
theorem minSection_apply {X Y : Type*} (f : X → Y → EReal) (x : X) :
    minSection f x = ⨅ y : Y, f x y :=
  rfl

/-- The maximal section $\vee_f(x) = \sup_{y \in Y} f(x, y)$ of
$f : X \to Y \to \overline{\mathbb{R}}$. -/
noncomputable def maxSection {X Y : Type*} (f : X → Y → EReal) (x : X) : EReal :=
  ⨆ y : Y, f x y

/-- Definitional unfolding of `maxSection`. -/
theorem maxSection_def {X Y : Type*} (f : X → Y → EReal) :
    maxSection f = fun x ↦ ⨆ y : Y, f x y :=
  rfl

@[simp]
theorem maxSection_apply {X Y : Type*} (f : X → Y → EReal) (x : X) :
    maxSection f x = ⨆ y : Y, f x y :=
  rfl

theorem minSection_le_apply {X Y : Type*} (f : X → Y → EReal) (x : X) (y : Y) :
    minSection f x ≤ f x y :=
  iInf_le (f x) y

theorem apply_le_maxSection {X Y : Type*} (f : X → Y → EReal) (x : X) (y : Y) :
    f x y ≤ maxSection f x :=
  le_iSup (f x) y

theorem minSection_le_maxSection {X Y : Type*} [Nonempty Y] (f : X → Y → EReal) (x : X) :
    minSection f x ≤ maxSection f x := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact (minSection_le_apply f x y).trans (apply_le_maxSection f x y)

/-- The minimal section $\wedge_f(x) = \inf_{y \in Y} f(x, y)$ of $f : X \to Y \to \mathbb{R}$. -/
noncomputable def minSectionReal {X Y : Type*} (f : X → Y → ℝ) (x : X) : ℝ :=
  ⨅ y : Y, f x y

/-- Definitional unfolding of `minSectionReal`. -/
theorem minSectionReal_def {X Y : Type*} (f : X → Y → ℝ) :
    minSectionReal f = fun x ↦ ⨅ y : Y, f x y :=
  rfl

@[simp]
theorem minSectionReal_apply {X Y : Type*} (f : X → Y → ℝ) (x : X) :
    minSectionReal f x = ⨅ y : Y, f x y :=
  rfl

/-- The maximal section $\vee_f(x) = \sup_{y \in Y} f(x, y)$ of $f : X \to Y \to \mathbb{R}$. -/
noncomputable def maxSectionReal {X Y : Type*} (f : X → Y → ℝ) (x : X) : ℝ :=
  ⨆ y : Y, f x y

/-- Definitional unfolding of `maxSectionReal`. -/
theorem maxSectionReal_def {X Y : Type*} (f : X → Y → ℝ) :
    maxSectionReal f = fun x ↦ ⨆ y : Y, f x y :=
  rfl

@[simp]
theorem maxSectionReal_apply {X Y : Type*} (f : X → Y → ℝ) (x : X) :
    maxSectionReal f x = ⨆ y : Y, f x y :=
  rfl

/-- The minimal section $\wedge_f(x) = \inf_{y \in Y} f(x, y)$ of $f : X \to Y \to [0, 1]$. -/
noncomputable def minSectionUnit {X Y : Type*} (f : X → Y → Icc (0 : ℝ) 1) (x : X) :
    Icc (0 : ℝ) 1 :=
  ⨅ y : Y, f x y

/-- Definitional unfolding of `minSectionUnit`. -/
theorem minSectionUnit_def {X Y : Type*} (f : X → Y → Icc (0 : ℝ) 1) :
    minSectionUnit f = fun x ↦ ⨅ y : Y, f x y :=
  rfl

@[simp]
theorem minSectionUnit_apply {X Y : Type*} (f : X → Y → Icc (0 : ℝ) 1) (x : X) :
    minSectionUnit f x = ⨅ y : Y, f x y :=
  rfl

/-- The maximal section $\vee_f(x) = \sup_{y \in Y} f(x, y)$ of $f : X \to Y \to [0, 1]$. -/
noncomputable def maxSectionUnit {X Y : Type*} (f : X → Y → Icc (0 : ℝ) 1) (x : X) :
    Icc (0 : ℝ) 1 :=
  ⨆ y : Y, f x y

/-- Definitional unfolding of `maxSectionUnit`. -/
theorem maxSectionUnit_def {X Y : Type*} (f : X → Y → Icc (0 : ℝ) 1) :
    maxSectionUnit f = fun x ↦ ⨆ y : Y, f x y :=
  rfl

@[simp]
theorem maxSectionUnit_apply {X Y : Type*} (f : X → Y → Icc (0 : ℝ) 1) (x : X) :
    maxSectionUnit f x = ⨆ y : Y, f x y :=
  rfl

theorem erealOrderIsoUnit_minSection {X Y : Type*} (f : X → Y → EReal) (x : X) :
    erealOrderIsoUnit (minSection f x) =
      minSectionUnit (fun x' y' ↦ erealOrderIsoUnit (f x' y')) x :=
  erealOrderIsoUnit.map_iInf (f x)

theorem erealOrderIsoUnit_maxSection {X Y : Type*} (f : X → Y → EReal) (x : X) :
    erealOrderIsoUnit (maxSection f x) =
      maxSectionUnit (fun x' y' ↦ erealOrderIsoUnit (f x' y')) x :=
  erealOrderIsoUnit.map_iSup (f x)

theorem minSection_comp_left {X X' Y : Type*} (f : X → Y → EReal) (φ : X' → X) (x' : X') :
    minSection (fun a y ↦ f (φ a) y) x' = minSection f (φ x') :=
  rfl

theorem maxSection_comp_left {X X' Y : Type*} (f : X → Y → EReal) (φ : X' → X) (x' : X') :
    maxSection (fun a y ↦ f (φ a) y) x' = maxSection f (φ x') :=
  rfl

end ExtremalSections

section HahnPairs

variable {X : Type*} [TopologicalSpace X]

/-- A pair of functions $g, h : X \to \overline{\mathbb{R}}$ is a *pair of Hahn* on $X$ if
$g \le h$, $g$ is upper semicontinuous, and $h$ is lower semicontinuous. -/
def IsPairOfHahn (g h : X → EReal) : Prop :=
  g ≤ h ∧ UpperSemicontinuous g ∧ LowerSemicontinuous h

/-- Definitional unfolding of `IsPairOfHahn`. -/
theorem isPairOfHahn_def (g h : X → EReal) :
    IsPairOfHahn g h = (g ≤ h ∧ UpperSemicontinuous g ∧ LowerSemicontinuous h) :=
  rfl

@[simp]
theorem isPairOfHahn_iff {g h : X → EReal} :
    IsPairOfHahn g h ↔ g ≤ h ∧ UpperSemicontinuous g ∧ LowerSemicontinuous h :=
  Iff.rfl

/-- A pair of functions $g, h : X \to \overline{\mathbb{R}}$ is a *countable pair of Hahn* on $X$
if $g \le h$, $g$ is the pointwise infimum of a sequence of continuous functions, and $h$ is the
pointwise supremum of a sequence of continuous functions. -/
def IsCountablePairOfHahn (g h : X → EReal) : Prop :=
  g ≤ h ∧
    (∃ u : ℕ → C(X, EReal), Antitone u ∧ ∀ x, (⨅ n, u n x) = g x) ∧
    (∃ v : ℕ → C(X, EReal), Monotone v ∧ ∀ x, (⨆ n, v n x) = h x)

/-- Definitional unfolding of `IsCountablePairOfHahn`. -/
theorem isCountablePairOfHahn_def (g h : X → EReal) :
    IsCountablePairOfHahn g h =
      (g ≤ h ∧
        (∃ u : ℕ → C(X, EReal), Antitone u ∧ ∀ x, (⨅ n, u n x) = g x) ∧
        (∃ v : ℕ → C(X, EReal), Monotone v ∧ ∀ x, (⨆ n, v n x) = h x)) :=
  rfl

@[simp]
theorem isCountablePairOfHahn_iff {g h : X → EReal} :
    IsCountablePairOfHahn g h ↔
      g ≤ h ∧
        (∃ u : ℕ → C(X, EReal), Antitone u ∧ ∀ x, (⨅ n, u n x) = g x) ∧
        (∃ v : ℕ → C(X, EReal), Monotone v ∧ ∀ x, (⨆ n, v n x) = h x) :=
  Iff.rfl

private noncomputable def prefixInfCont : (ℕ → C(X, EReal)) → ℕ → C(X, EReal)
  | u, 0 => u 0
  | u, n + 1 =>
    ⟨fun x ↦ min (prefixInfCont u n x) (u (n + 1) x),
      (prefixInfCont u n).continuous.min (u (n + 1)).continuous⟩

private lemma prefixInfCont_antitone (u : ℕ → C(X, EReal)) : Antitone (prefixInfCont u) := by
  refine antitone_nat_of_succ_le fun n x ↦ ?_
  simp only [prefixInfCont]
  exact min_le_left _ _

private lemma prefixInfCont_le_apply (u : ℕ → C(X, EReal)) {k n : ℕ} (hkn : k ≤ n) (x : X) :
    prefixInfCont u n x ≤ u k x := by
  induction n, hkn using Nat.le_induction with
  | base => cases k <;> simp [prefixInfCont]
  | succ n hkn ih =>
    simp only [prefixInfCont]
    exact (min_le_left _ _).trans ih

private lemma le_prefixInfCont (u : ℕ → C(X, EReal)) {x : X} {y : EReal}
    (hy : ∀ k, y ≤ u k x) (n : ℕ) : y ≤ prefixInfCont u n x := by
  induction n with
  | zero => exact hy 0
  | succ n ih =>
    simp only [prefixInfCont, ContinuousMap.coe_mk]
    exact le_min ih (hy (n + 1))

private noncomputable def prefixSupCont : (ℕ → C(X, EReal)) → ℕ → C(X, EReal)
  | v, 0 => v 0
  | v, n + 1 =>
    ⟨fun x ↦ max (prefixSupCont v n x) (v (n + 1) x),
      (prefixSupCont v n).continuous.max (v (n + 1)).continuous⟩

private lemma prefixSupCont_monotone (v : ℕ → C(X, EReal)) : Monotone (prefixSupCont v) := by
  refine monotone_nat_of_le_succ fun n x ↦ ?_
  simp only [prefixSupCont]
  exact le_max_left _ _

private lemma apply_le_prefixSupCont (v : ℕ → C(X, EReal)) {k n : ℕ} (hkn : k ≤ n) (x : X) :
    v k x ≤ prefixSupCont v n x := by
  induction n, hkn using Nat.le_induction with
  | base => cases k <;> simp [prefixSupCont]
  | succ n hkn ih =>
    simp only [prefixSupCont]
    exact ih.trans (le_max_left _ _)

private lemma prefixSupCont_le (v : ℕ → C(X, EReal)) {x : X} {y : EReal}
    (hy : ∀ k, v k x ≤ y) (n : ℕ) : prefixSupCont v n x ≤ y := by
  induction n with
  | zero => exact hy 0
  | succ n ih =>
    simp only [prefixSupCont, ContinuousMap.coe_mk]
    exact max_le ih (hy (n + 1))

/-- Any pair of pointwise infimum and supremum of arbitrary sequences of continuous functions
yields a countable pair of Hahn (by passing to running minima and maxima). -/
theorem isCountablePairOfHahn_of_iInf_iSup {g h : X → EReal} (hle : g ≤ h)
    (u : ℕ → C(X, EReal)) (hu : ∀ x, (⨅ n, u n x) = g x)
    (v : ℕ → C(X, EReal)) (hv : ∀ x, (⨆ n, v n x) = h x) :
    IsCountablePairOfHahn g h := by
  refine ⟨hle, ⟨prefixInfCont u, prefixInfCont_antitone u, fun x ↦ ?_⟩,
    ⟨prefixSupCont v, prefixSupCont_monotone v, fun x ↦ ?_⟩⟩
  · refine le_antisymm ?_ ?_
    · rw [← hu x]
      exact le_iInf fun k ↦
        (iInf_le (fun n ↦ prefixInfCont u n x) k).trans (prefixInfCont_le_apply u le_rfl x)
    · exact le_iInf fun n ↦ le_prefixInfCont u (fun k ↦ hu x ▸ iInf_le (fun m ↦ u m x) k) n
  · refine le_antisymm ?_ ?_
    · exact iSup_le fun n ↦ prefixSupCont_le v (fun k ↦ hv x ▸ le_iSup (fun m ↦ v m x) k) n
    · rw [← hv x]
      exact iSup_le fun k ↦
        (apply_le_prefixSupCont v le_rfl x).trans (le_iSup (fun n ↦ prefixSupCont v n x) k)

/-- Every countable pair of Hahn is a pair of Hahn. -/
theorem IsCountablePairOfHahn.isPairOfHahn {g h : X → EReal} (hgh : IsCountablePairOfHahn g h) :
    IsPairOfHahn g h := by
  rcases hgh with ⟨hle, ⟨u, _, hu⟩, ⟨v, _, hv⟩⟩
  refine ⟨hle, ?_, ?_⟩
  · have hg : g = fun x ↦ ⨅ n, u n x := funext fun x ↦ (hu x).symm
    rw [hg]
    exact upperSemicontinuous_iInf fun n ↦ (u n).continuous.upperSemicontinuous
  · have hh : h = fun x ↦ ⨆ n, v n x := funext fun x ↦ (hv x).symm
    rw [hh]
    exact lowerSemicontinuous_iSup fun n ↦ (v n).continuous.lowerSemicontinuous

/-- A pair of functions $g, h : X \to \overline{\mathbb{R}}$ is a *stable pair of Hahn* on $X$ if
there exists a sequence of continuous functions $u_n : X \to \overline{\mathbb{R}}$ such that
$g(x) = \min_{n \in \mathbb{N}} u_n(x)$ and $h(x) = \max_{n \in \mathbb{N}} u_n(x)$ for every
$x \in X$. -/
def IsStablePairOfHahn (g h : X → EReal) : Prop :=
  ∃ u : ℕ → C(X, EReal),
    ∀ x : X, (∀ n : ℕ, g x ≤ u n x ∧ u n x ≤ h x) ∧ (∃ n : ℕ, u n x = g x) ∧ (∃ m : ℕ, u m x = h x)

/-- Definitional unfolding of `IsStablePairOfHahn`. -/
theorem isStablePairOfHahn_def (g h : X → EReal) :
    IsStablePairOfHahn g h =
      ∃ u : ℕ → C(X, EReal),
        ∀ x : X, (∀ n : ℕ, g x ≤ u n x ∧ u n x ≤ h x) ∧
          (∃ n : ℕ, u n x = g x) ∧ (∃ m : ℕ, u m x = h x) :=
  rfl

@[simp]
theorem isStablePairOfHahn_iff {g h : X → EReal} :
    IsStablePairOfHahn g h ↔
      ∃ u : ℕ → C(X, EReal),
        ∀ x : X, (∀ n : ℕ, g x ≤ u n x ∧ u n x ≤ h x) ∧
          (∃ n : ℕ, u n x = g x) ∧ (∃ m : ℕ, u m x = h x) :=
  Iff.rfl

theorem IsStablePairOfHahn.le {g h : X → EReal} (hgh : IsStablePairOfHahn g h) : g ≤ h := by
  intro x
  obtain ⟨u, hu⟩ := hgh
  exact (hu x).1 0 |>.1.trans ((hu x).1 0 |>.2)

/-- Every stable pair of Hahn is a countable pair of Hahn. -/
theorem IsStablePairOfHahn.isCountablePairOfHahn {g h : X → EReal} (hgh : IsStablePairOfHahn g h) :
    IsCountablePairOfHahn g h := by
  have hle := hgh.le
  obtain ⟨u, hu⟩ := hgh
  refine isCountablePairOfHahn_of_iInf_iSup hle u (fun x ↦ ?_) u (fun x ↦ ?_)
  · refine le_antisymm ?_ (le_iInf fun n ↦ (hu x).1 n |>.1)
    obtain ⟨n, hn⟩ := (hu x).2.1
    exact hn ▸ iInf_le (fun k ↦ u k x) n
  · refine le_antisymm (iSup_le fun n ↦ (hu x).1 n |>.2) ?_
    obtain ⟨m, hm⟩ := (hu x).2.2
    exact hm ▸ le_iSup (fun k ↦ u k x) m

/-- Every stable pair of Hahn is a pair of Hahn. -/
theorem IsStablePairOfHahn.isPairOfHahn {g h : X → EReal} (hgh : IsStablePairOfHahn g h) :
    IsPairOfHahn g h :=
  hgh.isCountablePairOfHahn.isPairOfHahn

/-- Precomposition with a continuous map preserves stable pairs of Hahn. -/
theorem IsStablePairOfHahn.comp_continuous {X' : Type*} [TopologicalSpace X']
    {g h : X → EReal} (hgh : IsStablePairOfHahn g h) {φ : X' → X} (hφ : Continuous φ) :
    IsStablePairOfHahn (g ∘ φ) (h ∘ φ) := by
  obtain ⟨u, hu⟩ := hgh
  refine ⟨fun n ↦ ⟨fun x' ↦ u n (φ x'), (u n).continuous.comp hφ⟩, fun x' ↦ ?_⟩
  exact hu (φ x')

/-- `[0, 1]`-valued version of `IsStablePairOfHahn`. -/
def IsStablePairOfHahnUnit (g h : X → Icc (0 : ℝ) 1) : Prop :=
  ∃ u : ℕ → C(X, Icc (0 : ℝ) 1),
    ∀ x : X, (∀ n : ℕ, g x ≤ u n x ∧ u n x ≤ h x) ∧ (∃ n : ℕ, u n x = g x) ∧ (∃ m : ℕ, u m x = h x)

/-- Definitional unfolding of `IsStablePairOfHahnUnit`. -/
theorem isStablePairOfHahnUnit_def (g h : X → Icc (0 : ℝ) 1) :
    IsStablePairOfHahnUnit g h =
      ∃ u : ℕ → C(X, Icc (0 : ℝ) 1),
        ∀ x : X, (∀ n : ℕ, g x ≤ u n x ∧ u n x ≤ h x) ∧
          (∃ n : ℕ, u n x = g x) ∧ (∃ m : ℕ, u m x = h x) :=
  rfl

@[simp]
theorem isStablePairOfHahnUnit_iff {g h : X → Icc (0 : ℝ) 1} :
    IsStablePairOfHahnUnit g h ↔
      ∃ u : ℕ → C(X, Icc (0 : ℝ) 1),
        ∀ x : X, (∀ n : ℕ, g x ≤ u n x ∧ u n x ≤ h x) ∧
          (∃ n : ℕ, u n x = g x) ∧ (∃ m : ℕ, u m x = h x) :=
  Iff.rfl

theorem isStablePairOfHahn_iff_unit {g h : X → EReal} :
    IsStablePairOfHahn g h ↔
      IsStablePairOfHahnUnit (fun x ↦ erealHomeomorphUnit (g x))
        (fun x ↦ erealHomeomorphUnit (h x)) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun n ↦ ⟨fun x ↦ erealHomeomorphUnit (u n x),
      erealHomeomorphUnit.continuous.comp (u n).continuous⟩, fun x ↦ ?_⟩
    rcases hu x with ⟨hb, ⟨n, hn⟩, ⟨m, hm⟩⟩
    exact ⟨fun k ↦ ⟨erealOrderIsoUnit.monotone (hb k).1, erealOrderIsoUnit.monotone (hb k).2⟩,
      ⟨n, by simp [hn]⟩, ⟨m, by simp [hm]⟩⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun n ↦ ⟨fun x ↦ erealHomeomorphUnit.symm (u n x),
      erealHomeomorphUnit.symm.continuous.comp (u n).continuous⟩, fun x ↦ ?_⟩
    rcases hu x with ⟨hb, ⟨n, hn⟩, ⟨m, hm⟩⟩
    refine ⟨fun k ↦ ⟨?_, ?_⟩, ⟨n, ?_⟩, ⟨m, ?_⟩⟩
    · have := erealOrderIsoUnit.symm.monotone (hb k).1
      simpa using this
    · have := erealOrderIsoUnit.symm.monotone (hb k).2
      simpa using this
    · simp [hn]
    · simp [hm]

end HahnPairs

section StableConvergenceAndSubsets

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A sequence of functions $u_n : X \to Y$ *stably converges* (or converges discretely,
$u_n \xrightarrow{d} f$) to $f : X \to Y$ if for every $x \in X$ there exists $N \in \mathbb{N}$
such that $u_k(x) = f(x)$ for all $k \ge N$. -/
def TendstoStably {α β : Type*} (u : ℕ → α → β) (f : α → β) : Prop :=
  ∀ x : α, ∃ N : ℕ, ∀ k ≥ N, u k x = f x

/-- Definitional unfolding of `TendstoStably`. -/
theorem tendstoStably_def {α β : Type*} (u : ℕ → α → β) (f : α → β) :
    TendstoStably u f = ∀ x : α, ∃ N : ℕ, ∀ k ≥ N, u k x = f x :=
  rfl

@[simp]
theorem tendstoStably_iff {α β : Type*} {u : ℕ → α → β} {f : α → β} :
    TendstoStably u f ↔ ∀ x : α, ∃ N : ℕ, ∀ k ≥ N, u k x = f x :=
  Iff.rfl

/-- A function $f : X \to Y$ belongs to the *first stable Baire class* if there exists a sequence
of continuous functions $u_n : X \to Y$ converging stably to $f$. -/
def IsFirstStableBaireClass (f : X → Y) : Prop :=
  ∃ u : ℕ → C(X, Y), TendstoStably (fun n x ↦ u n x) f

/-- Definitional unfolding of `IsFirstStableBaireClass`. -/
theorem isFirstStableBaireClass_def (f : X → Y) :
    IsFirstStableBaireClass f = ∃ u : ℕ → C(X, Y), TendstoStably (fun n x ↦ u n x) f :=
  rfl

@[simp]
theorem isFirstStableBaireClass_iff {f : X → Y} :
    IsFirstStableBaireClass f ↔ ∃ u : ℕ → C(X, Y), TendstoStably (fun n x ↦ u n x) f :=
  Iff.rfl

/-- A subset $A \subseteq X$ is *functionally closed* (a zero set) if there exists a continuous
function $\alpha : X \to [0, 1]$ such that $A = \alpha^{-1}(0)$. -/
def IsFunctionallyClosed (A : Set X) : Prop :=
  ∃ α : C(X, Icc (0 : ℝ) 1), A = {x : X | (α x : ℝ) = 0}

/-- Definitional unfolding of `IsFunctionallyClosed`. -/
theorem isFunctionallyClosed_def (A : Set X) :
    IsFunctionallyClosed A = ∃ α : C(X, Icc (0 : ℝ) 1), A = {x : X | (α x : ℝ) = 0} :=
  rfl

@[simp]
theorem isFunctionallyClosed_iff {A : Set X} :
    IsFunctionallyClosed A ↔ ∃ α : C(X, Icc (0 : ℝ) 1), A = {x : X | (α x : ℝ) = 0} :=
  Iff.rfl

theorem IsFunctionallyClosed.isClosed {A : Set X} (hA : IsFunctionallyClosed A) : IsClosed A := by
  obtain ⟨α, rfl⟩ := hA
  exact isClosed_singleton.preimage (continuous_subtype_val.comp α.continuous)

theorem isFunctionallyClosed_of_continuous_real {A : Set X} (α : C(X, ℝ))
    (hA : A = α ⁻¹' {0}) : IsFunctionallyClosed A := by
  let β : C(X, Icc (0 : ℝ) 1) :=
    ⟨fun x ↦ ⟨min 1 |α x|, ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩⟩,
      (continuous_const.min α.continuous.abs).subtype_mk _⟩
  refine ⟨β, ?_⟩
  ext x
  rw [hA]
  simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq, β, ContinuousMap.coe_mk]
  constructor
  · intro hx
    simp [hx]
  · intro h
    by_cases h1 : 1 ≤ |α x|
    · rw [min_eq_left h1] at h
      norm_num at h
    · push Not at h1
      rw [min_eq_right h1.le, abs_eq_zero] at h
      exact h

/-- A countable intersection of functionally closed sets is functionally closed. -/
theorem IsFunctionallyClosed.iInter_nat {A : ℕ → Set X}
    (hA : ∀ n, IsFunctionallyClosed (A n)) :
    IsFunctionallyClosed (⋂ n, A n) := by
  choose α hα using hA
  let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hsum_bdd : Summable w := by
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa [w, pow_succ'] using hgeom.mul_left (1 / 2 : ℝ)
  let term : ℕ → X → ℝ := fun n x ↦ w n * (α n x : ℝ)
  have hcont : Continuous (fun x ↦ ∑' n : ℕ, term n x) := by
    refine continuous_tsum (f := term) (u := w)
      (fun n ↦ continuous_const.mul (continuous_subtype_val.comp (α n).continuous))
      hsum_bdd (fun n x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (α n x).2.1)]
    exact mul_le_of_le_one_right (by positivity) (α n x).2.2
  refine isFunctionallyClosed_of_continuous_real ⟨fun x ↦ ∑' n : ℕ, term n x, hcont⟩ ?_
  ext x
  have hsumm : Summable (fun n ↦ term n x) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (α n x).2.1)
      (fun n ↦ mul_le_of_le_one_right (by positivity) (α n x).2.2) hsum_bdd
  have hnonneg : ∀ n, 0 ≤ term n x := fun n ↦ mul_nonneg (by positivity) (α n x).2.1
  simp only [mem_iInter, mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk]
  refine ⟨fun hx ↦ ?_, fun h n ↦ ?_⟩
  · have hall0 : (fun n ↦ term n x) = fun _ ↦ 0 := by
      ext n
      have hmem : x ∈ {y | (α n y : ℝ) = 0} := hα n ▸ hx n
      simp [term, Set.mem_ofPred_eq.mp hmem]
    simp [hall0]
  · rw [hα n, Set.mem_ofPred_eq]
    have hle0 : term n x ≤ 0 := h ▸ hsumm.le_tsum n (fun m _ ↦ hnonneg m)
    have h0 : term n x = 0 := le_antisymm hle0 (hnonneg n)
    simp only [term, w, mul_eq_zero, pow_eq_zero_iff', one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
      ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, and_true,
      false_or] at h0
    exact h0

/-- In a perfectly normal space, every closed set is functionally closed. -/
theorem IsClosed.isFunctionallyClosed [PerfectlyNormalSpace X] {A : Set X} (hA : IsClosed A) :
    IsFunctionallyClosed A := by
  obtain ⟨α, hα, _⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp inferInstance A hA
  exact isFunctionallyClosed_of_continuous_real α hα

/-- A function $f : X \to Y$ is *$\sigma$-continuous* if there exists a sequence of closed subsets
$X_n \subseteq X$ covering $X$ such that the restriction $f|_{X_n}$ is continuous for every
$n \in \mathbb{N}$. -/
def IsSigmaContinuous (f : X → Y) : Prop :=
  ∃ F : ℕ → Set X, (∀ n : ℕ, IsClosed (F n)) ∧ (⋃ n : ℕ, F n) = Set.univ ∧
    ∀ n : ℕ, ContinuousOn f (F n)

/-- Definitional unfolding of `IsSigmaContinuous`. -/
theorem isSigmaContinuous_def (f : X → Y) :
    IsSigmaContinuous f =
      ∃ F : ℕ → Set X, (∀ n : ℕ, IsClosed (F n)) ∧ (⋃ n : ℕ, F n) = Set.univ ∧
        ∀ n : ℕ, ContinuousOn f (F n) :=
  rfl

@[simp]
theorem isSigmaContinuous_iff {f : X → Y} :
    IsSigmaContinuous f ↔
      ∃ F : ℕ → Set X, (∀ n : ℕ, IsClosed (F n)) ∧ (⋃ n : ℕ, F n) = Set.univ ∧
        ∀ n : ℕ, ContinuousOn f (F n) :=
  Iff.rfl

end StableConvergenceAndSubsets

end Papers.arxiv_2501_01261
