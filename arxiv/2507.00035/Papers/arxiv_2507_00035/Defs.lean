module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemayehu Negash, Meaza Bogale, "Weakly
   Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions",
   arXiv:2507.00035 (v1), https://arxiv.org/abs/2507.00035v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import PaperLib.Topology.FixedPoint.WeakContraction
public import PaperLib.Topology.FixedPoint.JungckContraction
public import PaperLib.Topology.FixedPoint.PropertyEA

/-!
# Definitions for Weakly Compatible Mappings and Generalized Contractive Conditions

This module formalizes the core definitions from Sections 1–4 of Alemayehu Negash and
Meaza Bogale, *"Weakly Compatible Mappings and Common Fixed Points Under Generalized
Contractive Conditions"* (`arXiv:2507.00035v1`):

* Subset-relative fixed-point sets $F(T) = \{x \in K : Tx = x\}$ and coincidence-point sets
  $C(T, f) = \{x \in K : Tx = fx\}$.
* Compatibility (Definition 1.3, Jungck 1986), reciprocal continuity (Definition 1.4, Pant 1998),
  and weak compatibility (Definition 2.1, Jungck et al. 1998), both globally on $X$ and
  restricted to a subset $K \subseteq X$.
* Control functions $\psi : \mathbb{R}_+ \to \mathbb{R}_+$ (monotone increasing, continuous,
  $0 \le \psi(t) < t$ for $t > 0$) and upper semicontinuous control functions
  $\varphi : \mathbb{R}_+ \to \mathbb{R}_+$ ($0 \le \varphi(t) < t$ for $t > 0$).
* $(f, g)$-Boyd–Wong contractions (Definition 2.2, Zhang et al. 2008), $(f, g)$-contractions,
  $f$-contractions (Equation (1.1.2) and Definition 2.2), generalized $(f, g)$-contractions
  (Definition 2.5, Song 2007), and the generalized contractive quantities occurring in
  Equations (2.7.4), (2.7.5), (3.1.1), (3.4.1), (4.1.1), and (4.5.2).
-/

public noncomputable section

namespace Papers.arxiv_2507_00035

open Filter Topology Set Function

variable {X : Type*}

/-! ## Subset-Relative Fixed Points, Coincidence Points, and Commutativity -/

/-- The set of fixed points of `T` inside a subset `K ⊆ X`, written
$F(T) = \{x \in K : Tx = x\}$ in Section 2 (p. 3, l. 152). -/
def fixedPointsOn (K : Set X) (T : X → X) : Set X :=
  {x ∈ K | T x = x}

lemma fixedPointsOn_def (K : Set X) (T : X → X) :
    fixedPointsOn K T = {x ∈ K | T x = x} := by rfl

@[simp]
lemma mem_fixedPointsOn_iff {K : Set X} {T : X → X} {x : X} :
    x ∈ fixedPointsOn K T ↔ x ∈ K ∧ T x = x := by rfl

@[simp]
lemma fixedPointsOn_univ (T : X → X) :
    fixedPointsOn univ T = Function.fixedPoints T := by
  ext x
  simp [fixedPointsOn, Function.IsFixedPt]

lemma fixedPointsOn_eq_inter (K : Set X) (T : X → X) :
    fixedPointsOn K T = K ∩ Function.fixedPoints T := by rfl

/-- The set of coincidence points of `T` and `f` in `X`, $C(T, f) = \{x \in X : Tx = fx\}$. -/
def coincidencePoints (T f : X → X) : Set X :=
  {x : X | T x = f x}

lemma coincidencePoints_def (T f : X → X) :
    coincidencePoints T f = {x : X | T x = f x} := by rfl

@[simp]
lemma mem_coincidencePoints_iff {T f : X → X} {x : X} :
    x ∈ coincidencePoints T f ↔ T x = f x := by rfl

/-- The set of coincidence points of `T` and `f` inside a subset `K ⊆ X`,
$C(T, f) = \{x \in K : Tx = fx\}$ (Theorem 2.6, p. 4, l. 199). -/
def coincidencePointsOn (K : Set X) (T f : X → X) : Set X :=
  {x ∈ K | T x = f x}

lemma coincidencePointsOn_def (K : Set X) (T f : X → X) :
    coincidencePointsOn K T f = {x ∈ K | T x = f x} := by rfl

@[simp]
lemma mem_coincidencePointsOn_iff {K : Set X} {T f : X → X} {x : X} :
    x ∈ coincidencePointsOn K T f ↔ x ∈ K ∧ T x = f x := by rfl

@[simp]
lemma coincidencePointsOn_univ (T f : X → X) :
    coincidencePointsOn univ T f = coincidencePoints T f := by
  ext x
  simp

/-- Two mappings `T` and `f` commute on a subset `S ⊆ X` if $T(fx) = f(Tx)$ for all $x \in S$
(used in Theorem 4.1 on $S = F(T^m) \cap F(f)$). -/
def CommuteOn (S : Set X) (T f : X → X) : Prop :=
  ∀ x ∈ S, T (f x) = f (T x)

lemma commuteOn_def (S : Set X) (T f : X → X) :
    CommuteOn S T f = ∀ x ∈ S, T (f x) = f (T x) := by rfl

@[simp]
lemma commuteOn_iff {S : Set X} {T f : X → X} :
    CommuteOn S T f ↔ ∀ x ∈ S, T (f x) = f (T x) := by rfl

/-- Definition 2.1 (Jungck et al. 1998, p. 3, l. 156) restricted to a subset `K ⊆ X`:
two mappings `f` and `T` are weakly compatible on `K` if they commute at their coincidence
points in `K`, i.e., for all $x \in K$, $fx = Tx \implies f(Tx) = T(fx)$. -/
def WeaklyCompatibleOn (K : Set X) (f T : X → X) : Prop :=
  ∀ x ∈ K, f x = T x → f (T x) = T (f x)

lemma weaklyCompatibleOn_def (K : Set X) (f T : X → X) :
    WeaklyCompatibleOn K f T = ∀ x ∈ K, f x = T x → f (T x) = T (f x) := by rfl

@[simp]
lemma weaklyCompatibleOn_iff {K : Set X} {f T : X → X} :
    WeaklyCompatibleOn K f T ↔ ∀ x ∈ K, f x = T x → f (T x) = T (f x) := by rfl

lemma WeaklyCompatibleOn.symm {K : Set X} {f T : X → X} (h : WeaklyCompatibleOn K f T) :
    WeaklyCompatibleOn K T f := by
  intro x hx hTx
  exact (h x hx hTx.symm).symm

lemma weaklyCompatibleOn_comm {K : Set X} {f T : X → X} :
    WeaklyCompatibleOn K f T ↔ WeaklyCompatibleOn K T f :=
  ⟨WeaklyCompatibleOn.symm, WeaklyCompatibleOn.symm⟩

lemma weaklyCompatibleOn_univ_iff {f T : X → X} :
    WeaklyCompatibleOn univ f T ↔ Function.WeaklyCompatible f T := by
  simp [WeaklyCompatibleOn, Function.weaklyCompatible_iff]

lemma weaklyCompatibleOn_of_weaklyCompatible {f T : X → X}
    (h : Function.WeaklyCompatible f T) (K : Set X) :
    WeaklyCompatibleOn K f T := by
  intro x _ hfx
  exact h x hfx

/-! ## Metric Compatibility and Reciprocal Continuity -/

section MetricDefs

variable [PseudoMetricSpace X]

/-- Definition 1.3 (Jungck 1986, p. 2, l. 93): two mappings `f` and `T` of a metric space
$(X, d)$ are called *compatible* if $\lim_{n\to\infty} d(fTx_n, Tfx_n) = 0$ whenever $\{x_n\}$
is a sequence in $X$ such that $\lim_{n\to\infty} fx_n = \lim_{n\to\infty} Tx_n = t$ for some
$t \in X$. This coincides with `Function.MetricCompatible`. -/
def Compatible (f T : X → X) : Prop :=
  Function.MetricCompatible f T

lemma compatible_def (f T : X → X) :
    Compatible f T = Function.MetricCompatible f T := by rfl

@[simp]
lemma compatible_iff {f T : X → X} :
    Compatible f T ↔
      ∀ (x : ℕ → X) (t : X),
        Tendsto (fun n ↦ f (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ dist (f (T (x n))) (T (f (x n)))) atTop (𝓝 0) := by
  exact Function.metricCompatible_iff

/-- Subset-relative version of Definition 1.3 (Jungck 1986) for self-maps of $K \subseteq X$:
`f` and `T` are compatible on `K` if $\lim_{n\to\infty} d(fTx_n, Tfx_n) = 0$ whenever $\{x_n\}$
is a sequence in $K$ with $\lim_{n\to\infty} fx_n = \lim_{n\to\infty} Tx_n = t$ for some
$t \in K$. -/
def CompatibleOn (K : Set X) (f T : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X),
    (∀ n, x n ∈ K) → t ∈ K →
    Tendsto (fun n ↦ f (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ dist (f (T (x n))) (T (f (x n)))) atTop (𝓝 0)

lemma compatibleOn_def (K : Set X) (f T : X → X) :
    CompatibleOn K f T =
      ∀ (x : ℕ → X) (t : X),
        (∀ n, x n ∈ K) → t ∈ K →
        Tendsto (fun n ↦ f (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ dist (f (T (x n))) (T (f (x n)))) atTop (𝓝 0) := by rfl

@[simp]
lemma compatibleOn_iff {K : Set X} {f T : X → X} :
    CompatibleOn K f T ↔
      ∀ (x : ℕ → X) (t : X),
        (∀ n, x n ∈ K) → t ∈ K →
        Tendsto (fun n ↦ f (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ dist (f (T (x n))) (T (f (x n)))) atTop (𝓝 0) := by rfl

lemma compatibleOn_univ_iff {f T : X → X} :
    CompatibleOn univ f T ↔ Compatible f T := by
  simp [CompatibleOn, Compatible, Function.metricCompatible_iff]

/-- Definition 1.4 (Pant 1998, p. 2, l. 97): two mappings `f` and `T` of a metric space
$(X, d)$ are called *reciprocally continuous* on $X$ if $\lim_{n\to\infty} fTx_n = ft$ and
$\lim_{n\to\infty} Tfx_n = Tt$ whenever $\{x_n\}$ is a sequence in $X$ such that
$\lim_{n\to\infty} fx_n = \lim_{n\to\infty} Tx_n = t$ for some $t \in X$. -/
def ReciprocalContinuous (f T : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X),
    Tendsto (fun n ↦ f (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ f (T (x n))) atTop (𝓝 (f t)) ∧
      Tendsto (fun n ↦ T (f (x n))) atTop (𝓝 (T t))

lemma reciprocalContinuous_def (f T : X → X) :
    ReciprocalContinuous f T =
      ∀ (x : ℕ → X) (t : X),
        Tendsto (fun n ↦ f (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ f (T (x n))) atTop (𝓝 (f t)) ∧
          Tendsto (fun n ↦ T (f (x n))) atTop (𝓝 (T t)) := by rfl

@[simp]
lemma reciprocalContinuous_iff {f T : X → X} :
    ReciprocalContinuous f T ↔
      ∀ (x : ℕ → X) (t : X),
        Tendsto (fun n ↦ f (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ f (T (x n))) atTop (𝓝 (f t)) ∧
          Tendsto (fun n ↦ T (f (x n))) atTop (𝓝 (T t)) := by rfl

/-- Subset-relative version of Definition 1.4 (Pant 1998) for self-maps of $K \subseteq X$:
`f` and `T` are reciprocally continuous on `K` if $\lim_{n\to\infty} fTx_n = ft$ and
$\lim_{n\to\infty} Tfx_n = Tt$ whenever $\{x_n\}$ is a sequence in $K$ such that
$\lim_{n\to\infty} fx_n = \lim_{n\to\infty} Tx_n = t$ for some $t \in K$. -/
def ReciprocalContinuousOn (K : Set X) (f T : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X),
    (∀ n, x n ∈ K) → t ∈ K →
    Tendsto (fun n ↦ f (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ f (T (x n))) atTop (𝓝 (f t)) ∧
      Tendsto (fun n ↦ T (f (x n))) atTop (𝓝 (T t))

lemma reciprocalContinuousOn_def (K : Set X) (f T : X → X) :
    ReciprocalContinuousOn K f T =
      ∀ (x : ℕ → X) (t : X),
        (∀ n, x n ∈ K) → t ∈ K →
        Tendsto (fun n ↦ f (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ f (T (x n))) atTop (𝓝 (f t)) ∧
          Tendsto (fun n ↦ T (f (x n))) atTop (𝓝 (T t)) := by rfl

@[simp]
lemma reciprocalContinuousOn_iff {K : Set X} {f T : X → X} :
    ReciprocalContinuousOn K f T ↔
      ∀ (x : ℕ → X) (t : X),
        (∀ n, x n ∈ K) → t ∈ K →
        Tendsto (fun n ↦ f (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
        Tendsto (fun n ↦ f (T (x n))) atTop (𝓝 (f t)) ∧
          Tendsto (fun n ↦ T (f (x n))) atTop (𝓝 (T t)) := by rfl

lemma reciprocalContinuousOn_univ_iff {f T : X → X} :
    ReciprocalContinuousOn univ f T ↔ ReciprocalContinuous f T := by
  simp [ReciprocalContinuousOn, ReciprocalContinuous]

end MetricDefs

/-! ## Control Functions on $\mathbb{R}_+ = [0, \infty)$ -/

/-- A continuous monotone control function $\psi : \mathbb{R}_+ \to \mathbb{R}_+$ as in
Lemma 2.9, Lemma 2.10, Theorem 3.1, Corollary 3.4, Theorem 4.1, and Theorem 4.5:
$\psi$ maps $[0, \infty)$ into $[0, \infty)$, is monotone increasing and continuous on
$[0, \infty)$, and satisfies $\psi(t) < t$ for all $t > 0$. -/
def IsControlFunction (ψ : ℝ → ℝ) : Prop :=
  MapsTo ψ (Ici 0) (Ici 0) ∧
    MonotoneOn ψ (Ici 0) ∧
    ContinuousOn ψ (Ici 0) ∧
    ∀ t > 0, ψ t < t

lemma isControlFunction_def (ψ : ℝ → ℝ) :
    IsControlFunction ψ =
      (MapsTo ψ (Ici 0) (Ici 0) ∧
        MonotoneOn ψ (Ici 0) ∧
        ContinuousOn ψ (Ici 0) ∧
        ∀ t > 0, ψ t < t) := by rfl

@[simp]
lemma isControlFunction_iff {ψ : ℝ → ℝ} :
    IsControlFunction ψ ↔
      MapsTo ψ (Ici 0) (Ici 0) ∧
        MonotoneOn ψ (Ici 0) ∧
        ContinuousOn ψ (Ici 0) ∧
        ∀ t > 0, ψ t < t := by rfl

lemma IsControlFunction.mapsTo {ψ : ℝ → ℝ} (hψ : IsControlFunction ψ) :
    MapsTo ψ (Ici 0) (Ici 0) := hψ.1

lemma IsControlFunction.monotoneOn {ψ : ℝ → ℝ} (hψ : IsControlFunction ψ) :
    MonotoneOn ψ (Ici 0) := hψ.2.1

lemma IsControlFunction.continuousOn {ψ : ℝ → ℝ} (hψ : IsControlFunction ψ) :
    ContinuousOn ψ (Ici 0) := hψ.2.2.1

lemma IsControlFunction.lt_self {ψ : ℝ → ℝ} (hψ : IsControlFunction ψ) {t : ℝ} (ht : 0 < t) :
    ψ t < t := hψ.2.2.2 t ht

lemma IsControlFunction.nonneg {ψ : ℝ → ℝ} (hψ : IsControlFunction ψ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ψ t := hψ.mapsTo ht

lemma IsControlFunction.map_zero {ψ : ℝ → ℝ} (hψ : IsControlFunction ψ) :
    ψ 0 = 0 := by
  have h0 : 0 ≤ ψ 0 := hψ.nonneg le_rfl
  by_contra hne
  have hpos : 0 < ψ 0 := lt_of_le_of_ne h0 (Ne.symm hne)
  have hle : ∀ t > (0 : ℝ), ψ 0 ≤ t := by
    intro t ht
    exact le_of_lt (lt_of_le_of_lt (hψ.monotoneOn (le_refl (0 : ℝ)) (le_of_lt ht) (le_of_lt ht))
      (hψ.lt_self ht))
  have hhalf : ψ 0 ≤ ψ 0 / 2 := hle (ψ 0 / 2) (half_pos hpos)
  linarith

lemma IsControlFunction.le_self {ψ : ℝ → ℝ} (hψ : IsControlFunction ψ) {t : ℝ} (ht : 0 ≤ t) :
    ψ t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [hψ.map_zero]
  · exact le_of_lt (hψ.lt_self hpos)

lemma IsControlFunction.eq_zero_of_le {ψ : ℝ → ℝ} (hψ : IsControlFunction ψ)
    {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ ψ t) : t = 0 := by
  by_contra hne
  have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
  exact absurd (hψ.lt_self hpos) (not_lt_of_ge hle)

lemma isControlFunction_const_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsControlFunction (fun t ↦ r * t) := by
  refine ⟨fun t ht ↦ mul_nonneg hr0 ht, ?_, (continuous_const.mul continuous_id).continuousOn, ?_⟩
  · intro a _ b _ hab
    exact mul_le_mul_of_nonneg_left hab hr0
  · intro t ht
    nlinarith

/-- An upper semicontinuous control function $\varphi : \mathbb{R}_+ \to \mathbb{R}_+$ as in
Definition 2.2, Lemma 2.10, and Corollary 3.2: $\varphi$ maps $[0, \infty)$ into $[0, \infty)$,
is upper semicontinuous on $[0, \infty)$, and satisfies $\varphi(t) < t$ for all $t > 0$. -/
def IsUSCControlFunction (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧
    UpperSemicontinuousOn φ (Ici 0) ∧
    ∀ t > 0, φ t < t

lemma isUSCControlFunction_def (φ : ℝ → ℝ) :
    IsUSCControlFunction φ =
      (MapsTo φ (Ici 0) (Ici 0) ∧
        UpperSemicontinuousOn φ (Ici 0) ∧
        ∀ t > 0, φ t < t) := by rfl

@[simp]
lemma isUSCControlFunction_iff {φ : ℝ → ℝ} :
    IsUSCControlFunction φ ↔
      MapsTo φ (Ici 0) (Ici 0) ∧
        UpperSemicontinuousOn φ (Ici 0) ∧
        ∀ t > 0, φ t < t := by rfl

lemma IsControlFunction.isUSCControlFunction {ψ : ℝ → ℝ} (hψ : IsControlFunction ψ) :
    IsUSCControlFunction ψ :=
  ⟨hψ.mapsTo, hψ.continuousOn.upperSemicontinuousOn, hψ.2.2.2⟩

/-! ## Contractive Quantities and Contraction Classes -/

section ContractionDefs

variable [PseudoMetricSpace X]

/-- Global $f$-contraction predicate (Section 1, Equation (1.1.2) and p. 2, l. 79):
$d(Tx, Ty) \le r \, d(fx, fy)$ for all $x, y \in X$ with $r \in [0, 1)$. -/
def IsFContraction (r : ℝ) (T f : X → X) : Prop :=
  0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ r * dist (f x) (f y)

lemma isFContraction_def (r : ℝ) (T f : X → X) :
    IsFContraction r T f =
      (0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ r * dist (f x) (f y)) := by rfl

@[simp]
lemma isFContraction_iff {r : ℝ} {T f : X → X} :
    IsFContraction r T f ↔
      0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ r * dist (f x) (f y) := by rfl

/-- Subset-relative $(f, g)$-Boyd–Wong contraction (Definition 2.2, Zhang et al. 2008,
Equation (2.2.1)): $d(Tx, Ty) \le \varphi(d(fx, gy))$ for all $x, y \in K$, where
$\varphi : \mathbb{R}_+ \to \mathbb{R}_+$ is upper semicontinuous with
$0 \le \varphi(t) < t$ for all $t > 0$. -/
def IsFGBoydWongContractionOn (K : Set X) (φ : ℝ → ℝ) (T f g : X → X) : Prop :=
  IsUSCControlFunction φ ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ φ (dist (f x) (g y))

lemma isFGBoydWongContractionOn_def (K : Set X) (φ : ℝ → ℝ) (T f g : X → X) :
    IsFGBoydWongContractionOn K φ T f g =
      (IsUSCControlFunction φ ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ φ (dist (f x) (g y))) := by rfl

@[simp]
lemma isFGBoydWongContractionOn_iff {K : Set X} {φ : ℝ → ℝ} {T f g : X → X} :
    IsFGBoydWongContractionOn K φ T f g ↔
      IsUSCControlFunction φ ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ φ (dist (f x) (g y)) := by rfl

/-- Subset-relative $(f, g)$-contraction (Definition 2.2, p. 3, l. 167):
$d(Tx, Ty) \le \beta \, d(fx, gy)$ for all $x, y \in K$ with $\beta \in [0, 1)$. -/
def IsFGContractionOn (K : Set X) (β : ℝ) (T f g : X → X) : Prop :=
  0 ≤ β ∧ β < 1 ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ β * dist (f x) (g y)

lemma isFGContractionOn_def (K : Set X) (β : ℝ) (T f g : X → X) :
    IsFGContractionOn K β T f g =
      (0 ≤ β ∧ β < 1 ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ β * dist (f x) (g y)) := by rfl

@[simp]
lemma isFGContractionOn_iff {K : Set X} {β : ℝ} {T f g : X → X} :
    IsFGContractionOn K β T f g ↔
      0 ≤ β ∧ β < 1 ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ β * dist (f x) (g y) := by rfl

/-- Subset-relative $f$-contraction (Definition 2.2, p. 3, l. 167 and Theorem 2.3):
an $(f, f)$-contraction on $K$, i.e., $d(Tx, Ty) \le \beta \, d(fx, fy)$ for all $x, y \in K$
with $\beta \in [0, 1)$. -/
def IsFContractionOn (K : Set X) (β : ℝ) (T f : X → X) : Prop :=
  IsFGContractionOn K β T f f

lemma isFContractionOn_def (K : Set X) (β : ℝ) (T f : X → X) :
    IsFContractionOn K β T f = IsFGContractionOn K β T f f := by rfl

@[simp]
lemma isFContractionOn_iff {K : Set X} {β : ℝ} {T f : X → X} :
    IsFContractionOn K β T f ↔
      0 ≤ β ∧ β < 1 ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ β * dist (f x) (f y) := by rfl

/-- The four-term hybrid maximum
$$\max\left\{d(fx, gy), d(Tx, fx), d(Ty, gy), \tfrac{1}{2}[d(Tx, gy) + d(Ty, fx)]\right\}$$
occurring in Definition 2.5 (Equation (2.5.1)) and as the first branch of Equation (3.1.1). -/
def hybridMax (T f g : X → X) (x y : X) : ℝ :=
  max (dist (f x) (g y))
    (max (dist (T x) (f x))
      (max (dist (T y) (g y)) ((dist (T x) (g y) + dist (T y) (f x)) / 2)))

lemma hybridMax_def (T f g : X → X) (x y : X) :
    hybridMax T f g x y =
      max (dist (f x) (g y))
        (max (dist (T x) (f x))
          (max (dist (T y) (g y)) ((dist (T x) (g y) + dist (T y) (f x)) / 2))) := by rfl

@[simp]
lemma hybridMax_apply (T f g : X → X) (x y : X) :
    hybridMax T f g x y =
      max (dist (f x) (g y))
        (max (dist (T x) (f x))
          (max (dist (T y) (g y)) ((dist (T x) (g y) + dist (T y) (f x)) / 2))) := by rfl

lemma hybridMax_nonneg (T f g : X → X) (x y : X) :
    0 ≤ hybridMax T f g x y :=
  le_trans dist_nonneg (le_max_left _ _)

lemma dist_fg_le_hybridMax (T f g : X → X) (x y : X) :
    dist (f x) (g y) ≤ hybridMax T f g x y :=
  le_max_left _ _

lemma dist_Tf_le_hybridMax (T f g : X → X) (x y : X) :
    dist (T x) (f x) ≤ hybridMax T f g x y :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma dist_Tg_le_hybridMax (T f g : X → X) (x y : X) :
    dist (T y) (g y) ≤ hybridMax T f g x y :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

lemma half_add_dist_le_hybridMax (T f g : X → X) (x y : X) :
    (dist (T x) (g y) + dist (T y) (f x)) / 2 ≤ hybridMax T f g x y :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- The swapped four-term hybrid maximum
$$\max\left\{d(fy, gx), d(Tx, gx), d(Ty, fy), \tfrac{1}{2}[d(Tx, fy) + d(Ty, gx)]\right\}$$
occurring as the second branch of Equation (3.1.1) and Corollary 3.2. -/
def hybridMaxSwap (T f g : X → X) (x y : X) : ℝ :=
  max (dist (f y) (g x))
    (max (dist (T x) (g x))
      (max (dist (T y) (f y)) ((dist (T x) (f y) + dist (T y) (g x)) / 2)))

lemma hybridMaxSwap_def (T f g : X → X) (x y : X) :
    hybridMaxSwap T f g x y =
      max (dist (f y) (g x))
        (max (dist (T x) (g x))
          (max (dist (T y) (f y)) ((dist (T x) (f y) + dist (T y) (g x)) / 2))) := by rfl

@[simp]
lemma hybridMaxSwap_apply (T f g : X → X) (x y : X) :
    hybridMaxSwap T f g x y =
      max (dist (f y) (g x))
        (max (dist (T x) (g x))
          (max (dist (T y) (f y)) ((dist (T x) (f y) + dist (T y) (g x)) / 2))) := by rfl

lemma hybridMaxSwap_eq_hybridMax (T f g : X → X) (x y : X) :
    hybridMaxSwap T f g x y = hybridMax T g f x y := by
  simp only [hybridMaxSwap, hybridMax, dist_comm (f y) (g x)]

lemma hybridMaxSwap_nonneg (T f g : X → X) (x y : X) :
    0 ≤ hybridMaxSwap T f g x y :=
  le_trans dist_nonneg (le_max_left _ _)

/-- The symmetric min-max contractive argument
$$\min\{\mathrm{hybridMax}(T,f,g,x,y), \mathrm{hybridMaxSwap}(T,f,g,x,y)\}$$
appearing in Theorem 3.1 (Equation (3.1.1)) and Corollary 3.2. -/
def negashBogaleMinMax (T f g : X → X) (x y : X) : ℝ :=
  min (hybridMax T f g x y) (hybridMaxSwap T f g x y)

lemma negashBogaleMinMax_def (T f g : X → X) (x y : X) :
    negashBogaleMinMax T f g x y =
      min (hybridMax T f g x y) (hybridMaxSwap T f g x y) := by rfl

@[simp]
lemma negashBogaleMinMax_apply (T f g : X → X) (x y : X) :
    negashBogaleMinMax T f g x y =
      min (hybridMax T f g x y) (hybridMaxSwap T f g x y) := by rfl

lemma negashBogaleMinMax_nonneg (T f g : X → X) (x y : X) :
    0 ≤ negashBogaleMinMax T f g x y :=
  le_min (hybridMax_nonneg T f g x y) (hybridMaxSwap_nonneg T f g x y)

lemma negashBogaleMinMax_le_left (T f g : X → X) (x y : X) :
    negashBogaleMinMax T f g x y ≤ hybridMax T f g x y :=
  min_le_left _ _

lemma negashBogaleMinMax_le_right (T f g : X → X) (x y : X) :
    negashBogaleMinMax T f g x y ≤ hybridMaxSwap T f g x y :=
  min_le_right _ _

/-- Definition 2.5 (Song 2007, Equation (2.5.1)): a mapping $T : K \to K$ is called a
*generalized $(f, g)$-contraction* on $K$ if there exists $r \in [0, 1)$ such that
$d(Tx, Ty) \le r \, \mathrm{hybridMax}(T, f, g, x, y)$ for all $x, y \in K$. -/
def IsGeneralizedFGContractionOn (K : Set X) (r : ℝ) (T f g : X → X) : Prop :=
  0 ≤ r ∧ r < 1 ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ r * hybridMax T f g x y

lemma isGeneralizedFGContractionOn_def (K : Set X) (r : ℝ) (T f g : X → X) :
    IsGeneralizedFGContractionOn K r T f g =
      (0 ≤ r ∧ r < 1 ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ r * hybridMax T f g x y) := by rfl

@[simp]
lemma isGeneralizedFGContractionOn_iff {K : Set X} {r : ℝ} {T f g : X → X} :
    IsGeneralizedFGContractionOn K r T f g ↔
      0 ≤ r ∧ r < 1 ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ r * hybridMax T f g x y := by rfl

/-- The two-map contractive maximum
$$\max\left\{d(fx, fy), d(Tx, fx), d(Ty, fy), \tfrac{1}{2}[d(Tx, fy) + d(Ty, fx)]\right\}$$
occurring in Theorem 1.5, Theorem 1.8, Corollary 3.4 (Equation (3.4.1)), and Theorem 4.1
(Equation (4.1.1), with $T^m$ in place of $T$). -/
def pairMax (T f : X → X) (x y : X) : ℝ :=
  hybridMax T f f x y

lemma pairMax_def (T f : X → X) (x y : X) :
    pairMax T f x y = hybridMax T f f x y := by rfl

@[simp]
lemma pairMax_apply (T f : X → X) (x y : X) :
    pairMax T f x y =
      max (dist (f x) (f y))
        (max (dist (T x) (f x))
          (max (dist (T y) (f y)) ((dist (T x) (f y) + dist (T y) (f x)) / 2))) := by rfl

lemma pairMax_nonneg (T f : X → X) (x y : X) :
    0 ≤ pairMax T f x y :=
  hybridMax_nonneg T f f x y

lemma negashBogaleMinMax_self (T f : X → X) (x y : X) :
    negashBogaleMinMax T f f x y = pairMax T f x y := by
  rw [negashBogaleMinMax, pairMax, hybridMaxSwap_eq_hybridMax, min_self]

/-- The sequence-pair contractive maximum
$$\max\left\{d(fx, fy), d(T_1 x, fx), d(T_j y, fy),
  \tfrac{1}{2}[d(T_1 x, fy) + d(T_j y, fx)]\right\}$$
occurring in Theorem 4.5 (Equation (4.5.2)). -/
def seqPairMax (T₁ Tⱼ f : X → X) (x y : X) : ℝ :=
  max (dist (f x) (f y))
    (max (dist (T₁ x) (f x))
      (max (dist (Tⱼ y) (f y)) ((dist (T₁ x) (f y) + dist (Tⱼ y) (f x)) / 2)))

lemma seqPairMax_def (T₁ Tⱼ f : X → X) (x y : X) :
    seqPairMax T₁ Tⱼ f x y =
      max (dist (f x) (f y))
        (max (dist (T₁ x) (f x))
          (max (dist (Tⱼ y) (f y)) ((dist (T₁ x) (f y) + dist (Tⱼ y) (f x)) / 2))) := by rfl

@[simp]
lemma seqPairMax_apply (T₁ Tⱼ f : X → X) (x y : X) :
    seqPairMax T₁ Tⱼ f x y =
      max (dist (f x) (f y))
        (max (dist (T₁ x) (f x))
          (max (dist (Tⱼ y) (f y)) ((dist (T₁ x) (f y) + dist (Tⱼ y) (f x)) / 2))) := by rfl

lemma seqPairMax_self (T₁ f : X → X) (x y : X) :
    seqPairMax T₁ T₁ f x y = pairMax T₁ f x y := by rfl

lemma seqPairMax_nonneg (T₁ Tⱼ f : X → X) (x y : X) :
    0 ≤ seqPairMax T₁ Tⱼ f x y :=
  le_trans dist_nonneg (le_max_left _ _)

end ContractionDefs

end Papers.arxiv_2507_00035
