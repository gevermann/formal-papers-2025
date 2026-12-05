module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Learning the Maximum of a
   Hölder Function from Inexact Data", arXiv:2509.25209 (v1), https://arxiv.org/abs/2509.25209.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.NumericalAnalysis.OptimalRecovery.InformationRadius
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Core Definitions for Optimal Recovery of Hölder Functions from Inexact Data

This module defines the canonical spaces, observation operators, McShane-type lower and upper
envelopes, and local and global worst-case errors for learning a quantity of interest `Γ` on a
compact metric space `X` from inexact point evaluations of an `α`-Hölder function.

## Main declarations

* `Papers.arxiv_2509_25209.BoundedFun`: canonical Banach lattice `ℓ^∞(X, ℝ)`
  (`lp (fun _ : X ↦ ℝ) ∞`) of bounded real-valued functions on `X`, together with
  `BoundedFun.maxVal` and constructors `BoundedFun.ofBounded`, `BoundedFun.ofContinuous`,
  `BoundedFun.ofHolder`, and `BoundedFun.indicator`.
* `Papers.arxiv_2509_25209.evalAt`, `Papers.arxiv_2509_25209.noiseBox`,
  `Papers.arxiv_2509_25209.IsDataConsistent`: the inexact observation model
  `y_m = f(x^{(m)}) + e_m` with `|e_m| ≤ ε_m`.
* `Papers.arxiv_2509_25209.lowerBoundFun`, `Papers.arxiv_2509_25209.upperBoundFun`,
  `Papers.arxiv_2509_25209.zeroDataUpperFun`, `Papers.arxiv_2509_25209.fillEnvelope`: the
  McShane-type envelopes `ℓ_{y,ε}`, `u_{y,ε}`, `u_{0,ε}`, and `U = u_{0,0}`.
* `Papers.arxiv_2509_25209.lwce`, `Papers.arxiv_2509_25209.gwce`,
  `Papers.arxiv_2509_25209.egwce`, `Papers.arxiv_2509_25209.localRecoveryPoint`,
  `Papers.arxiv_2509_25209.localRecoveryRadius`: local and global worst-case errors, bridge to
  `NumericalAnalysis.OptimalRecovery.recoveryError`, and the Chebyshev center and radius.

## Source correspondence

* `OR_Max_final.tex` (`arXiv:2509.25209v1`): Equations (1)–(4), line 406 identity
  `gwce = sup_y lwce`, Equations (5)–(10).

## Formalization notes

* See `Papers/arxiv_2509_25209/README.md` (`## Formalization Notes`) for details on boundary
  terms in Proposition 2, Voronoi tie-breaking in Theorem 3, and the
  jitter exponent in the Section 3.2 jittered observation remark.
-/

@[expose] public section

open Filter Set Metric
open scoped NNReal ENNReal Pointwise

namespace Papers.arxiv_2509_25209

/-- The canonical Banach lattice `B(X) = ℓ^∞(X, ℝ)` of bounded real-valued functions on `X`,
equipped via `PaperLib.Analysis.Normed.BanachLattice.LpOrder` with its pointwise order, lattice
operations, solid `sup`-norm, and Dedekind completeness. -/
abbrev BoundedFun (X : Type*) := lp (fun _ : X ↦ ℝ) ∞

namespace BoundedFun

variable {X : Type*}

/-- Construct an element of `BoundedFun X = ℓ^∞(X, ℝ)` from a function with bounded range. -/
noncomputable def ofBounded (f : X → ℝ) (hf : Bornology.IsBounded (Set.range f)) :
    BoundedFun X :=
  ⟨f, memℓp_infty (by
    obtain ⟨C, hC⟩ := hf.subset_closedBall 0
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [Metric.mem_closedBall, Real.dist_eq] using hC ⟨x, rfl⟩)⟩

@[simp]
theorem ofBounded_apply (f : X → ℝ) (hf : Bornology.IsBounded (Set.range f)) (x : X) :
    ofBounded f hf x = f x := rfl

/-- Construct a bounded function from a continuous function on a compact space. -/
noncomputable def ofContinuous [TopologicalSpace X] [CompactSpace X]
    (f : X → ℝ) (hf : Continuous f) : BoundedFun X :=
  ofBounded f (isCompact_range hf).isBounded

@[simp]
theorem ofContinuous_apply [TopologicalSpace X] [CompactSpace X] (f : X → ℝ)
    (hf : Continuous f) (x : X) :
    ofContinuous f hf x = f x := rfl

/-- Construct a bounded function from an `α`-Hölder function on a compact metric space. -/
noncomputable def ofHolder [MetricSpace X] [CompactSpace X] {α : ℝ≥0} (hα : 0 < α)
    {f : X → ℝ} (hf : HolderWith 1 α f) : BoundedFun X :=
  ofContinuous f (hf.continuous hα)

@[simp]
theorem ofHolder_apply [MetricSpace X] [CompactSpace X] {α : ℝ≥0} (hα : 0 < α) {f : X → ℝ}
    (hf : HolderWith 1 α f) (x : X) :
    ofHolder hα hf x = f x := rfl

/-- The indicator function `1_S` of a subset `S ⊆ X` as an element of `BoundedFun X`. -/
noncomputable def indicator (S : Set X) : BoundedFun X :=
  ofBounded (S.indicator 1) ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset (by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ S <;> simp [hx]))

@[simp]
theorem indicator_apply (S : Set X) (x : X) :
    indicator S x = S.indicator 1 x := rfl

/-- The supremum `max[f] = sup_{x ∈ X} f(x)` of a bounded real-valued function. -/
noncomputable def maxVal (f : BoundedFun X) : ℝ :=
  sSup (Set.range f)

theorem maxVal_def (f : BoundedFun X) :
    maxVal f = sSup (Set.range f) := rfl

theorem bddAbove_range (f : BoundedFun X) :
    BddAbove (Set.range f) := by
  obtain ⟨C, hC⟩ := (lp.memℓp f).bddAbove
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using hC ⟨x, rfl⟩)

theorem le_maxVal (f : BoundedFun X) (x : X) :
    f x ≤ maxVal f :=
  le_csSup (bddAbove_range f) ⟨x, rfl⟩

theorem maxVal_le [Nonempty X] (f : BoundedFun X) {c : ℝ} (hc : ∀ x, f x ≤ c) :
    maxVal f ≤ c :=
  csSup_le (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hc x)

theorem maxVal_le_iff [Nonempty X] (f : BoundedFun X) {c : ℝ} :
    maxVal f ≤ c ↔ ∀ x, f x ≤ c :=
  ⟨fun h x ↦ (le_maxVal f x).trans h, maxVal_le f⟩

theorem monotone_maxVal [Nonempty X] : Monotone (maxVal : BoundedFun X → ℝ) :=
  fun _ g hfg ↦ maxVal_le _ fun x ↦ (hfg x).trans (le_maxVal g x)

@[simp]
theorem maxVal_zero [Nonempty X] : maxVal (0 : BoundedFun X) = 0 :=
  le_antisymm (maxVal_le _ fun _ ↦ le_rfl) (le_maxVal (0 : BoundedFun X) (Classical.arbitrary X))

@[simp]
theorem maxVal_neg (f : BoundedFun X) :
    maxVal (-f) = -sInf (Set.range f) := by
  have hset : Set.range (-f) = -Set.range f := by
    ext y
    simp only [Set.mem_range, lp.coeFn_neg, Pi.neg_apply, Set.mem_neg]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, neg_eq_iff_eq_neg.mp hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, neg_eq_iff_eq_neg.mpr hx⟩⟩
  rw [maxVal_def, hset, Real.sSup_neg]

theorem maxVal_add_le [Nonempty X] (f g : BoundedFun X) :
    maxVal (f + g) ≤ maxVal f + maxVal g := by
  refine maxVal_le (f + g) fun x ↦ ?_
  rw [lp.coeFn_add, Pi.add_apply]
  exact add_le_add (le_maxVal f x) (le_maxVal g x)

theorem maxVal_smul_of_nonneg [Nonempty X] (f : BoundedFun X) {c : ℝ} (hc : 0 ≤ c) :
    maxVal (c • f) = c * maxVal f := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp
  · refine le_antisymm ?_ ?_
    · refine maxVal_le (c • f) fun x ↦ ?_
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_maxVal f x) hc
    · rw [← le_div_iff₀' hc']
      refine maxVal_le f fun x ↦ (le_div_iff₀' hc').mpr ?_
      have h := le_maxVal (c • f) x
      rwa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h

theorem maxVal_le_norm [Nonempty X] (f : BoundedFun X) :
    maxVal f ≤ ‖f‖ :=
  maxVal_le f fun x ↦ (le_abs_self (f x)).trans
    (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f x)

theorem norm_eq_maxVal_of_nonneg [Nonempty X] {f : BoundedFun X} (hf : 0 ≤ f) :
    ‖f‖ = maxVal f := by
  refine le_antisymm ?_ (maxVal_le_norm f)
  refine lp.norm_le_of_forall_le' (maxVal f) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hf x)]
  exact le_maxVal f x

theorem exists_eq_maxVal_of_continuous [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f : BoundedFun X) (hf : Continuous f) :
    ∃ x : X, f x = maxVal f := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  refine ⟨x, le_antisymm (le_maxVal f x) ?_⟩
  exact maxVal_le f fun y ↦ hx (Set.mem_univ y)

end BoundedFun

section OptimalRecoveryDefs

/-- Point-evaluation operator `Λ_x(f) = (f(x^{(1)}), ..., f(x^{(M)}))` at prescribed datasites. -/
def evalAt {X : Type*} {M : ℕ} (sites : Fin M → X) (f : X → ℝ) : Fin M → ℝ :=
  fun m ↦ f (sites m)

@[simp]
theorem evalAt_apply {X : Type*} {M : ℕ} (sites : Fin M → X) (f : X → ℝ) (m : Fin M) :
    evalAt sites f m = f (sites m) := rfl

/-- The coordinatewise noise box `E_ε = [-ε_1, ε_1] × ... × [-ε_M, ε_M]`. -/
def noiseBox {M : ℕ} (ε : Fin M → ℝ≥0) : Set (Fin M → ℝ) :=
  {e | ∀ m, |e m| ≤ ε m}

@[simp]
theorem mem_noiseBox_iff {M : ℕ} {ε : Fin M → ℝ≥0} {e : Fin M → ℝ} :
    e ∈ noiseBox ε ↔ ∀ m, |e m| ≤ ε m := Iff.rfl

theorem zero_mem_noiseBox {M : ℕ} (ε : Fin M → ℝ≥0) : (0 : Fin M → ℝ) ∈ noiseBox ε := by
  intro m
  simp

/-- Data consistency `y - Λ_x(f) ∈ E_ε`, i.e., `|y_m - f(x^{(m)})| ≤ ε_m` for all `m`. -/
def IsDataConsistent {X : Type*} {M : ℕ} (sites : Fin M → X) (ε : Fin M → ℝ≥0)
    (y : Fin M → ℝ) (f : X → ℝ) : Prop :=
  y - evalAt sites f ∈ noiseBox ε

@[simp]
theorem isDataConsistent_iff {X : Type*} {M : ℕ} {sites : Fin M → X} {ε : Fin M → ℝ≥0}
    {y : Fin M → ℝ} {f : X → ℝ} :
    IsDataConsistent sites ε y f ↔ ∀ m, |y m - f (sites m)| ≤ ε m := Iff.rfl

variable {X : Type*} [MetricSpace X]

/-- The McShane-type lower envelope `ℓ_{y,ε}(x) = max_m (y_m - ε_m - dist(x, x^{(m)})^α)`. -/
noncomputable def lowerBoundFun {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m ↦ y m - ε m - dist x (sites m) ^ (α : ℝ)

theorem lowerBoundFun_def {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) :
    lowerBoundFun sites α ε y x =
      Finset.univ.sup' Finset.univ_nonempty fun m ↦ y m - ε m - dist x (sites m) ^ (α : ℝ) := rfl

theorem le_lowerBoundFun {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) (m : Fin M) :
    y m - ε m - dist x (sites m) ^ (α : ℝ) ≤ lowerBoundFun sites α ε y x :=
  Finset.le_sup' (fun m ↦ y m - ε m - dist x (sites m) ^ (α : ℝ)) (Finset.mem_univ m)

theorem lowerBoundFun_le {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) {c : ℝ}
    (hc : ∀ m, y m - ε m - dist x (sites m) ^ (α : ℝ) ≤ c) :
    lowerBoundFun sites α ε y x ≤ c :=
  Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ hc m

/-- The McShane-type upper envelope `u_{y,ε}(x) = min_m (y_m + ε_m + dist(x, x^{(m)})^α)`. -/
noncomputable def upperBoundFun {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun m ↦ y m + ε m + dist x (sites m) ^ (α : ℝ)

theorem upperBoundFun_def {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) :
    upperBoundFun sites α ε y x =
      Finset.univ.inf' Finset.univ_nonempty fun m ↦ y m + ε m + dist x (sites m) ^ (α : ℝ) := rfl

theorem upperBoundFun_le {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) (m : Fin M) :
    upperBoundFun sites α ε y x ≤ y m + ε m + dist x (sites m) ^ (α : ℝ) :=
  Finset.inf'_le (fun m ↦ y m + ε m + dist x (sites m) ^ (α : ℝ)) (Finset.mem_univ m)

theorem le_upperBoundFun {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) {c : ℝ}
    (hc : ∀ m, c ≤ y m + ε m + dist x (sites m) ^ (α : ℝ)) :
    c ≤ upperBoundFun sites α ε y x :=
  Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ hc m

/-- The zero-data upper envelope `u_{0,ε}(x) = min_m (ε_m + dist(x, x^{(m)})^α)`. -/
noncomputable def zeroDataUpperFun {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (x : X) : ℝ :=
  upperBoundFun sites α ε 0 x

theorem zeroDataUpperFun_def {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (x : X) :
    zeroDataUpperFun sites α ε x =
      Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ) + dist x (sites m) ^ (α : ℝ) := by
  simp [zeroDataUpperFun, upperBoundFun]

/-- The fill-distance envelope `U(x) = u_{0,0}(x) = min_m dist(x, x^{(m)})^α`. -/
noncomputable def fillEnvelope {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0) (x : X) : ℝ :=
  zeroDataUpperFun sites α 0 x

theorem fillEnvelope_def {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0) (x : X) :
    fillEnvelope sites α x =
      Finset.univ.inf' Finset.univ_nonempty fun m ↦ dist x (sites m) ^ (α : ℝ) := by
  simp [fillEnvelope, zeroDataUpperFun_def]

theorem lowerBoundFun_zero_eq_neg_zeroDataUpperFun {M : ℕ} [NeZero M]
    (sites : Fin M → X) (α : ℝ≥0) (ε : Fin M → ℝ≥0) :
    lowerBoundFun sites α ε 0 = -zeroDataUpperFun sites α ε := by
  ext x
  apply le_antisymm
  · refine lowerBoundFun_le sites α ε 0 x fun m ↦ ?_
    simp only [Pi.neg_apply, zeroDataUpperFun_def, Pi.zero_apply, zero_sub]
    have hm := Finset.inf'_le
      (fun k ↦ (ε k : ℝ) + dist x (sites k) ^ (α : ℝ)) (Finset.mem_univ m)
    linarith
  · rw [Pi.neg_apply, neg_le]
    refine le_upperBoundFun sites α ε 0 x fun m ↦ ?_
    simp only [Pi.zero_apply, zero_add]
    have hm := le_lowerBoundFun sites α ε 0 x m
    simp only [Pi.zero_apply, zero_sub] at hm
    linarith

/-- Sandwich inequality (Equation (10)): `ℓ_{y,ε}(x) ≤ f(x)` for all `f ∈ H_α`
consistent with `(y, ε)`. -/
theorem lowerBoundFun_le_of_consistent {M : ℕ} [NeZero M] {sites : Fin M → X} {α : ℝ≥0}
    {ε : Fin M → ℝ≥0} {y : Fin M → ℝ} {f : X → ℝ}
    (hf : HolderWith 1 α f) (hcons : IsDataConsistent sites ε y f) (x : X) :
    lowerBoundFun sites α ε y x ≤ f x := by
  refine lowerBoundFun_le sites α ε y x fun m ↦ ?_
  have hy : |y m - f (sites m)| ≤ ε m := hcons m
  have hlip : |f x - f (sites m)| ≤ dist x (sites m) ^ (α : ℝ) := by
    simpa [Real.dist_eq] using hf.dist_le x (sites m)
  linarith [(abs_le.mp hy).2, (abs_le.mp hlip).1]

/-- Upper sandwich inequality (Equation (10)): `f(x) ≤ u_{y,ε}(x)` for all `f ∈ H_α`
consistent with `(y, ε)`. -/
theorem le_upperBoundFun_of_consistent {M : ℕ} [NeZero M] {sites : Fin M → X} {α : ℝ≥0}
    {ε : Fin M → ℝ≥0} {y : Fin M → ℝ} {f : X → ℝ}
    (hf : HolderWith 1 α f) (hcons : IsDataConsistent sites ε y f) (x : X) :
    f x ≤ upperBoundFun sites α ε y x := by
  refine le_upperBoundFun sites α ε y x fun m ↦ ?_
  have hy : |y m - f (sites m)| ≤ ε m := hcons m
  have hlip : |f x - f (sites m)| ≤ dist x (sites m) ^ (α : ℝ) := by
    simpa [Real.dist_eq] using hf.dist_le x (sites m)
  linarith [(abs_le.mp hy).1, (abs_le.mp hlip).2]

private lemma rpow_add_le_of_le_one {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (a + b) ^ r ≤ a ^ r + b ^ r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [Real.zero_rpow hr0'.ne']
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [Real.zero_rpow hr0'.ne']
  have hab : 0 < a + b := add_pos ha' hb'
  have step : ∀ u v : ℝ, 0 < u → 0 < v → u * (u + v) ^ r ≤ (u + v) * u ^ r := by
    intro u v hu hv
    have huv : 0 < u + v := add_pos hu hv
    have hge1 : 1 ≤ (u + v) / u := (one_le_div hu).2 (by linarith)
    have hpow := Real.rpow_le_rpow_of_exponent_le hge1 hr1
    rw [Real.rpow_one, Real.div_rpow huv.le hu.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hu r) hu]
      at hpow
    linarith
  have h1 := step a b ha' hb'
  have h2 : b * (a + b) ^ r ≤ (a + b) * b ^ r := by simpa [add_comm] using step b a hb' ha'
  have hsum : (a + b) * (a + b) ^ r ≤ (a + b) * (a ^ r + b ^ r) := by linarith
  exact (mul_le_mul_iff_of_pos_left hab).mp hsum

private lemma rpow_dist_sub_le {α : ℝ≥0} (hα : α ≤ 1) (x x' z : X) :
    dist x' z ^ (α : ℝ) - dist x z ^ (α : ℝ) ≤ dist x x' ^ (α : ℝ) := by
  have hdx : 0 ≤ dist x x' := dist_nonneg
  have hdz : 0 ≤ dist x z := dist_nonneg
  have htri : dist x' z ≤ dist x x' + dist x z := by
    simpa [dist_comm] using dist_triangle x' x z
  have hmono : dist x' z ^ (α : ℝ) ≤ (dist x x' + dist x z) ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg htri α.coe_nonneg
  have hsub := rpow_add_le_of_le_one hdx hdz α.coe_nonneg hα
  linarith

/-- Model consistency of `ℓ_{y,ε}`: for `α ∈ (0, 1]`, `ℓ_{y,ε} ∈ H_α`. -/
theorem lowerBoundFun_holderWith {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0}
    (hα : α ≤ 1) (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) :
    HolderWith 1 α (lowerBoundFun sites α ε y) := by
  intro x x'
  have hd0 : 0 ≤ dist x x' := dist_nonneg
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg hd0 α.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal (abs_le.mpr ?_)
  have h1 : ∀ a b : X, lowerBoundFun sites α ε y a - lowerBoundFun sites α ε y b ≤
      dist a b ^ (α : ℝ) := by
    intro a b
    refine sub_le_iff_le_add.mpr (lowerBoundFun_le sites α ε y a fun m ↦ ?_)
    have hm := le_lowerBoundFun sites α ε y b m
    have htri := rpow_dist_sub_le hα a b (sites m)
    linarith
  exact ⟨by have h := h1 x' x; rw [dist_comm] at h; linarith, h1 x x'⟩

/-- Model consistency of `u_{y,ε}`: for `α ∈ (0, 1]`, `u_{y,ε} ∈ H_α`. -/
theorem upperBoundFun_holderWith {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0}
    (hα : α ≤ 1) (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) :
    HolderWith 1 α (upperBoundFun sites α ε y) := by
  intro x x'
  have hd0 : 0 ≤ dist x x' := dist_nonneg
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg hd0 α.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal (abs_le.mpr ?_)
  have h1 : ∀ a b : X, upperBoundFun sites α ε y a - upperBoundFun sites α ε y b ≤
      dist a b ^ (α : ℝ) := by
    intro a b
    have hbound : upperBoundFun sites α ε y a - dist a b ^ (α : ℝ) ≤
        upperBoundFun sites α ε y b := by
      refine le_upperBoundFun sites α ε y b fun m ↦ ?_
      have hm := upperBoundFun_le sites α ε y a m
      have htri := rpow_dist_sub_le hα b a (sites m)
      rw [dist_comm b a] at htri
      linarith
    linarith
  exact ⟨by have h := h1 x' x; rw [dist_comm] at h; linarith, h1 x x'⟩

/-- Data consistency of `ℓ_{y,ε}` when `y` is generated by some consistent `f₀ ∈ H_α`. -/
theorem lowerBoundFun_consistent {M : ℕ} [NeZero M] {sites : Fin M → X} {α : ℝ≥0}
    (hα : 0 < α) {ε : Fin M → ℝ≥0} {y : Fin M → ℝ} {f₀ : X → ℝ}
    (hf₀ : HolderWith 1 α f₀) (hcons₀ : IsDataConsistent sites ε y f₀) :
    IsDataConsistent sites ε y (lowerBoundFun sites α ε y) := by
  rw [isDataConsistent_iff] at hcons₀ ⊢
  intro m
  have hm := abs_le.mp (hcons₀ m)
  have hlo : y m - ε m ≤ lowerBoundFun sites α ε y (sites m) := by
    have h0 := le_lowerBoundFun sites α ε y (sites m) m
    rw [dist_self, Real.zero_rpow (NNReal.coe_ne_zero.mpr hα.ne'), sub_zero] at h0
    exact h0
  have hhi : lowerBoundFun sites α ε y (sites m) ≤ y m + ε m :=
    (lowerBoundFun_le_of_consistent hf₀ hcons₀ (sites m)).trans (by linarith [hm.1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Data consistency of `u_{y,ε}` when `y` is generated by some consistent `f₀ ∈ H_α`. -/
theorem upperBoundFun_consistent {M : ℕ} [NeZero M] {sites : Fin M → X} {α : ℝ≥0}
    (hα : 0 < α) {ε : Fin M → ℝ≥0} {y : Fin M → ℝ} {f₀ : X → ℝ}
    (hf₀ : HolderWith 1 α f₀) (hcons₀ : IsDataConsistent sites ε y f₀) :
    IsDataConsistent sites ε y (upperBoundFun sites α ε y) := by
  rw [isDataConsistent_iff] at hcons₀ ⊢
  intro m
  have hm := abs_le.mp (hcons₀ m)
  have hlo : y m - ε m ≤ upperBoundFun sites α ε y (sites m) :=
    (by linarith [hm.2] : y m - ε m ≤ f₀ (sites m)).trans
      (le_upperBoundFun_of_consistent hf₀ hcons₀ (sites m))
  have hhi : upperBoundFun sites α ε y (sites m) ≤ y m + ε m := by
    have h0 := upperBoundFun_le sites α ε y (sites m) m
    rw [dist_self, Real.zero_rpow (NNReal.coe_ne_zero.mpr hα.ne'), add_zero] at h0
    exact h0
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Model consistency of `u_{0,ε}`: for `α ∈ (0, 1]`, `u_{0,ε} ∈ H_α`. -/
theorem zeroDataUpperFun_holderWith {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0}
    (hα : α ≤ 1) (ε : Fin M → ℝ≥0) :
    HolderWith 1 α (zeroDataUpperFun sites α ε) :=
  upperBoundFun_holderWith sites hα ε 0

/-- Data consistency of `u_{0,ε}` at `y = 0`. -/
theorem zeroDataUpperFun_consistent {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0}
    (hα0 : 0 < α) (ε : Fin M → ℝ≥0) :
    IsDataConsistent sites ε 0 (zeroDataUpperFun sites α ε) :=
  upperBoundFun_consistent hα0 (HolderWith.zero (C := 1) (r := α)) (by
    intro m; simp)

/-- Lower envelope `ℓ_{y,ε}` bundled as an element of `BoundedFun X = ℓ^∞(X, ℝ)`. -/
noncomputable def lowerBoundedFun [CompactSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) : BoundedFun X :=
  BoundedFun.ofHolder hα0 (lowerBoundFun_holderWith sites hα1 ε y)

@[simp]
theorem lowerBoundedFun_apply [CompactSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) :
    lowerBoundedFun sites hα0 hα1 ε y x = lowerBoundFun sites α ε y x := rfl

/-- Upper envelope `u_{y,ε}` bundled as an element of `BoundedFun X = ℓ^∞(X, ℝ)`. -/
noncomputable def upperBoundedFun [CompactSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) : BoundedFun X :=
  BoundedFun.ofHolder hα0 (upperBoundFun_holderWith sites hα1 ε y)

@[simp]
theorem upperBoundedFun_apply [CompactSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) :
    upperBoundedFun sites hα0 hα1 ε y x = upperBoundFun sites α ε y x := rfl

/-- Zero-data upper envelope `u_{0,ε}` bundled as an element of `BoundedFun X = ℓ^∞(X, ℝ)`. -/
noncomputable def zeroDataUpperBoundedFun [CompactSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) : BoundedFun X :=
  BoundedFun.ofHolder hα0 (zeroDataUpperFun_holderWith sites hα1 ε)

@[simp]
theorem zeroDataUpperBoundedFun_apply [CompactSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (x : X) :
    zeroDataUpperBoundedFun sites hα0 hα1 ε x = zeroDataUpperFun sites α ε x := rfl

/-- Fill envelope `U = u_{0,0}` bundled as an element of `BoundedFun X = ℓ^∞(X, ℝ)`. -/
noncomputable def fillBoundedFun [CompactSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) : BoundedFun X :=
  zeroDataUpperBoundedFun sites hα0 hα1 0

@[simp]
theorem fillBoundedFun_apply [CompactSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : X) :
    fillBoundedFun sites hα0 hα1 x = fillEnvelope sites α x := rfl

/-- Local worst-case error (Equation (3)) at observation `y` for candidate output `z ∈ Z`. -/
noncomputable def lwce [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α) (ε : Fin M → ℝ≥0)
    (Γ : BoundedFun X → Z) (y : Fin M → ℝ) (z : Z) : ℝ :=
  sSup { ‖Γ (BoundedFun.ofHolder hα hf) - z‖ |
    (f : X → ℝ) (hf : HolderWith 1 α f) (_ : IsDataConsistent sites ε y f) }

theorem lwce_def [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α) (ε : Fin M → ℝ≥0)
    (Γ : BoundedFun X → Z) (y : Fin M → ℝ) (z : Z) :
    lwce sites α hα ε Γ y z =
      sSup { ‖Γ (BoundedFun.ofHolder hα hf) - z‖ |
        (f : X → ℝ) (hf : HolderWith 1 α f) (_ : IsDataConsistent sites ε y f) } := rfl

/-- The set of worst-case error values `‖Γ(f) - Δ(Λ_x f + e)‖` over `f ∈ H_α` and
`e ∈ E_ε`. -/
def gwceSet [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α) (ε : Fin M → ℝ≥0)
    (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z) : Set ℝ :=
  { ‖Γ (BoundedFun.ofHolder hα hf) - Δ (evalAt sites f + e)‖ |
    (f : X → ℝ) (hf : HolderWith 1 α f) (e : Fin M → ℝ) (_ : e ∈ noiseBox ε) }

theorem gwceSet_def [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α) (ε : Fin M → ℝ≥0)
    (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z) :
    gwceSet sites α hα ε Γ Δ =
      { ‖Γ (BoundedFun.ofHolder hα hf) - Δ (evalAt sites f + e)‖ |
        (f : X → ℝ) (hf : HolderWith 1 α f) (e : Fin M → ℝ) (_ : e ∈ noiseBox ε) } := rfl

/-- Global worst-case error (Equation (4)) of a recovery map `Δ : ℝ^M → Z`. -/
noncomputable def gwce [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α) (ε : Fin M → ℝ≥0)
    (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z) : ℝ :=
  sSup (gwceSet sites α hα ε Γ Δ)

theorem gwce_def [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α) (ε : Fin M → ℝ≥0)
    (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z) :
    gwce sites α hα ε Γ Δ = sSup (gwceSet sites α hα ε Γ Δ) := rfl

/-- Extended-real (`[0, ∞]`) global worst-case error of a recovery map `Δ : ℝ^M → Z`, avoiding
real `sSup` totalization on unbounded recovery maps. -/
noncomputable def egwce [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α) (ε : Fin M → ℝ≥0)
    (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z) : ℝ≥0∞ :=
  ⨆ (f : {f : X → ℝ // HolderWith 1 α f}) (e : {e : Fin M → ℝ // e ∈ noiseBox ε}),
    edist (Γ (BoundedFun.ofHolder hα f.2)) (Δ (evalAt sites f.1 + e.1))

theorem egwce_def [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α) (ε : Fin M → ℝ≥0)
    (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z) :
    egwce sites α hα ε Γ Δ =
      ⨆ (f : {f : X → ℝ // HolderWith 1 α f}) (e : {e : Fin M → ℝ // e ∈ noiseBox ε}),
        edist (Γ (BoundedFun.ofHolder hα f.2)) (Δ (evalAt sites f.1 + e.1)) := rfl

theorem gwceSet_nonempty [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z) :
    (gwceSet sites α hα ε Γ Δ).Nonempty :=
  ⟨‖Γ (BoundedFun.ofHolder hα (HolderWith.zero (C := 1) (r := α))) -
      Δ (evalAt sites 0 + 0)‖,
    0, HolderWith.zero (C := 1) (r := α), 0, zero_mem_noiseBox ε, rfl⟩

theorem gwce_le_of_forall [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z) {c : ℝ}
    (hc : ∀ (f : X → ℝ) (hf : HolderWith 1 α f) (e : Fin M → ℝ),
      e ∈ noiseBox ε → ‖Γ (BoundedFun.ofHolder hα hf) - Δ (evalAt sites f + e)‖ ≤ c) :
    gwce sites α hα ε Γ Δ ≤ c := by
  refine csSup_le (gwceSet_nonempty sites α hα ε Γ Δ) ?_
  rintro _ ⟨f, hf, e, he, rfl⟩
  exact hc f hf e he

theorem le_gwce_of_mem [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} {sites : Fin M → X} {α : ℝ≥0} {hα : 0 < α}
    {ε : Fin M → ℝ≥0} {Γ : BoundedFun X → Z} {Δ : (Fin M → ℝ) → Z}
    (hbdd : BddAbove (gwceSet sites α hα ε Γ Δ))
    {f : X → ℝ} (hf : HolderWith 1 α f) {e : Fin M → ℝ} (he : e ∈ noiseBox ε) :
    ‖Γ (BoundedFun.ofHolder hα hf) - Δ (evalAt sites f + e)‖ ≤
      gwce sites α hα ε Γ Δ :=
  le_csSup hbdd ⟨f, hf, e, he, rfl⟩

theorem egwce_le_of_forall [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z) {c : ℝ}
    (hc : ∀ (f : X → ℝ) (hf : HolderWith 1 α f) (e : Fin M → ℝ),
      e ∈ noiseBox ε → ‖Γ (BoundedFun.ofHolder hα hf) - Δ (evalAt sites f + e)‖ ≤ c) :
    egwce sites α hα ε Γ Δ ≤ ENNReal.ofReal c := by
  refine iSup_le fun f ↦ iSup_le fun e ↦ ?_
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (hc f.1 f.2 e.1 e.2)

theorem ofReal_le_egwce_of_mem [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z)
    {f : X → ℝ} (hf : HolderWith 1 α f) {e : Fin M → ℝ} (he : e ∈ noiseBox ε) :
    ENNReal.ofReal ‖Γ (BoundedFun.ofHolder hα hf) - Δ (evalAt sites f + e)‖ ≤
      egwce sites α hα ε Γ Δ := by
  rw [← dist_eq_norm, ← edist_dist]
  exact le_iSup_of_le ⟨f, hf⟩ (le_iSup_of_le ⟨e, he⟩ le_rfl)

theorem ofReal_gwce_eq_egwce [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} {sites : Fin M → X} {α : ℝ≥0} {hα : 0 < α}
    {ε : Fin M → ℝ≥0} {Γ : BoundedFun X → Z} {Δ : (Fin M → ℝ) → Z}
    (hbdd : BddAbove (gwceSet sites α hα ε Γ Δ)) :
    ENNReal.ofReal (gwce sites α hα ε Γ Δ) = egwce sites α hα ε Γ Δ := by
  have hg_nonneg : 0 ≤ gwce sites α hα ε Γ Δ := by
    obtain ⟨x, hx⟩ := gwceSet_nonempty sites α hα ε Γ Δ
    rcases hx with ⟨f, hf, e, he, rfl⟩
    exact (norm_nonneg _).trans (le_csSup hbdd ⟨f, hf, e, he, rfl⟩)
  have hne_top : egwce sites α hα ε Γ Δ ≠ ⊤ := by
    obtain ⟨C, hC⟩ := hbdd
    exact (lt_of_le_of_lt (egwce_le_of_forall sites α hα ε Γ Δ fun f hf e he ↦
      hC ⟨f, hf, e, he, rfl⟩) ENNReal.ofReal_lt_top).ne
  refine le_antisymm ?_ ?_
  · rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
    refine csSup_le (gwceSet_nonempty sites α hα ε Γ Δ) ?_
    rintro _ ⟨f, hf, e, he, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp
      (ofReal_le_egwce_of_mem sites α hα ε Γ Δ hf he)
  · exact egwce_le_of_forall sites α hα ε Γ Δ fun f hf e he ↦
      le_gwce_of_mem hbdd hf he

/-- Global worst-case error equals the supremum of local worst-case errors over all feasible
observation vectors `y ∈ Λ_x(H_α) + E_ε` (`OR_Max_final.tex`, line 406 and line 899). -/
theorem gwce_eq_sSup_lwce [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z)
    (hbdd : BddAbove (gwceSet sites α hα ε Γ Δ)) :
    gwce sites α hα ε Γ Δ =
      sSup { lwce sites α hα ε Γ y (Δ y) |
        (y : Fin M → ℝ)
        (_ : ∃ f₀ : X → ℝ, HolderWith 1 α f₀ ∧ IsDataConsistent sites ε y f₀) } := by
  let L : Set ℝ := { lwce sites α hα ε Γ y (Δ y) |
    (y : Fin M → ℝ) (_ : ∃ f₀ : X → ℝ, HolderWith 1 α f₀ ∧ IsDataConsistent sites ε y f₀) }
  have hL_ne : L.Nonempty :=
    ⟨lwce sites α hα ε Γ (evalAt sites 0) (Δ (evalAt sites 0)),
      evalAt sites 0, ⟨0, HolderWith.zero (C := 1) (r := α), fun m ↦ by simp⟩, rfl⟩
  have hbdd_y : ∀ y : Fin M → ℝ,
      BddAbove { ‖Γ (BoundedFun.ofHolder hα hf) - Δ y‖ |
        (f : X → ℝ) (hf : HolderWith 1 α f) (_ : IsDataConsistent sites ε y f) } := by
    intro y
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, ?_⟩
    rintro _ ⟨f, hf, hcons, rfl⟩
    have he : y - evalAt sites f ∈ noiseBox ε := hcons
    have hy : evalAt sites f + (y - evalAt sites f) = y := add_sub_cancel _ _
    have hmem := hC ⟨f, hf, y - evalAt sites f, he, rfl⟩
    rwa [hy] at hmem
  refine le_antisymm ?_ ?_
  · refine gwce_le_of_forall sites α hα ε Γ Δ fun f hf e he ↦ ?_
    let y : Fin M → ℝ := evalAt sites f + e
    have hcons : IsDataConsistent sites ε y f := by
      intro m
      simp [y, he m]
    have h1 : ‖Γ (BoundedFun.ofHolder hα hf) - Δ y‖ ≤ lwce sites α hα ε Γ y (Δ y) :=
      le_csSup (hbdd_y y) ⟨f, hf, hcons, rfl⟩
    have hbdd_L : BddAbove L := by
      obtain ⟨C, hC⟩ := hbdd
      refine ⟨C, ?_⟩
      rintro _ ⟨y', ⟨f₀, hf₀, hcons₀⟩, rfl⟩
      refine csSup_le ⟨‖Γ (BoundedFun.ofHolder hα hf₀) - Δ y'‖,
        ⟨f₀, hf₀, hcons₀, rfl⟩⟩ ?_
      rintro _ ⟨f', hf', hcons', rfl⟩
      have he' : y' - evalAt sites f' ∈ noiseBox ε := hcons'
      have hy' : evalAt sites f' + (y' - evalAt sites f') = y' := add_sub_cancel _ _
      have hmem := hC ⟨f', hf', y' - evalAt sites f', he', rfl⟩
      rwa [hy'] at hmem
    exact h1.trans (le_csSup hbdd_L ⟨y, ⟨f, hf, hcons⟩, rfl⟩)
  · refine csSup_le hL_ne ?_
    rintro _ ⟨y, ⟨f₀, hf₀, hcons₀⟩, rfl⟩
    refine csSup_le ⟨‖Γ (BoundedFun.ofHolder hα hf₀) - Δ y‖, ⟨f₀, hf₀, hcons₀, rfl⟩⟩ ?_
    rintro _ ⟨f, hf, hcons, rfl⟩
    have he : y - evalAt sites f ∈ noiseBox ε := hcons
    have hy : evalAt sites f + (y - evalAt sites f) = y := add_sub_cancel _ _
    have hmem := le_gwce_of_mem hbdd hf he
    rwa [hy] at hmem

/-- Bridge to `PaperLib.NumericalAnalysis.OptimalRecovery.recoveryError`: `egwce` coincides
with the extended worst-case recovery error on the Hölder-noise model set
`W = {(f, e) | f ∈ H_α, e ∈ E_ε}` with observation operator `I(f, e) = Λ_x(f) + e`. -/
theorem egwce_eq_recoveryError [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → X) (α : ℝ≥0) (hα : 0 < α) (ε : Fin M → ℝ≥0)
    (Γ : BoundedFun X → Z) (Δ : (Fin M → ℝ) → Z) :
    let W : Set (BoundedFun X × (Fin M → ℝ)) :=
      { p | HolderWith 1 α (p.1 : X → ℝ) ∧ p.2 ∈ noiseBox ε }
    let I : BoundedFun X × (Fin M → ℝ) → (Fin M → ℝ) := fun p ↦ evalAt sites p.1 + p.2
    let S : BoundedFun X × (Fin M → ℝ) → Z := fun p ↦ Γ p.1
    egwce sites α hα ε Γ Δ = NumericalAnalysis.OptimalRecovery.recoveryError S I W Δ := by
  intro W I S
  rw [NumericalAnalysis.OptimalRecovery.recoveryError_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f ↦ iSup_le fun e ↦ ?_
    let p : BoundedFun X × (Fin M → ℝ) := (BoundedFun.ofHolder hα f.2, e.1)
    have hp : p ∈ W := ⟨f.2, e.2⟩
    exact le_iSup₂ (f := fun p (_ : p ∈ W) ↦ edist (S p) (Δ (I p))) p hp
  · refine iSup₂_le fun p hp ↦ ?_
    have hsub : BoundedFun.ofHolder hα hp.1 = p.1 := by
      ext x
      rfl
    have hle := ofReal_le_egwce_of_mem sites α hα ε Γ Δ hp.1 hp.2
    rwa [← dist_eq_norm, ← edist_dist, hsub] at hle

/-- Locally optimal Chebyshev center `\hat{z}_{y,ε} = (Γ(ℓ_{y,ε}) + Γ(u_{y,ε})) / 2`. -/
noncomputable def localRecoveryPoint [CompactSpace X] {Z : Type*}
    [AddCommGroup Z] [Module ℝ Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (y : Fin M → ℝ) : Z :=
  (1 / 2 : ℝ) •
    (Γ (lowerBoundedFun sites hα0 hα1 ε y) + Γ (upperBoundedFun sites hα0 hα1 ε y))

theorem localRecoveryPoint_def [CompactSpace X] {Z : Type*}
    [AddCommGroup Z] [Module ℝ Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (y : Fin M → ℝ) :
    localRecoveryPoint sites α hα0 hα1 ε Γ y =
      (1 / 2 : ℝ) •
        (Γ (lowerBoundedFun sites hα0 hα1 ε y) + Γ (upperBoundedFun sites hα0 hα1 ε y)) := rfl

/-- Minimal local worst-case error `\hat{r}_{y,ε} = ‖Γ(u_{y,ε}) - Γ(ℓ_{y,ε})‖ / 2`. -/
noncomputable def localRecoveryRadius [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (y : Fin M → ℝ) : ℝ :=
  ‖Γ (upperBoundedFun sites hα0 hα1 ε y) - Γ (lowerBoundedFun sites hα0 hα1 ε y)‖ / 2

theorem localRecoveryRadius_def [CompactSpace X] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (y : Fin M → ℝ) :
    localRecoveryRadius sites α hα0 hα1 ε Γ y =
      ‖Γ (upperBoundedFun sites hα0 hα1 ε y) - Γ (lowerBoundedFun sites hα0 hα1 ε y)‖ / 2 := rfl

end OptimalRecoveryDefs

end Papers.arxiv_2509_25209
