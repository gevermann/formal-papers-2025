module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.InformationTheory.DifferentialPrivacy.TotalVariationAmplification

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Preliminaries: Pure DP, Sensitivity, Laplace Mechanism, and ADP

This module formalizes the differential privacy preliminaries from Sections III.A and III.C of
Luo, Zhang, Xu, Chen, and Huang, *Correlated-Sequence Differential Privacy* (`arXiv:2511.18025v1`),
under standard Lean axioms:

1. **Pure differential privacy (Definition 1)**: `IsPureDPAdj` over an arbitrary adjacency relation
   `Adj`, its single-sided probability-ratio characterization `isPureDPAdj_iff_measureReal` for
   symmetric adjacency on finite-measure mechanisms, and its equivalence
   `isPureDPAdj_adjacentDatasets_iff` with `InformationTheory.IsDifferentiallyPrivate`.
2. **Vector $\ell_1$-distance and $\ell_1$-sensitivity (Definition 2)**: `l1DistVec`,
   `HasL1Sensitivity`, and `l1Sensitivity`, with metric properties, `[Finite]` supremum
   realization `hasL1Sensitivity_l1Sensitivity`, and equivalence between `HammingDistOne` and
   `AdjacentDatasets`.
3. **Laplace mechanism (Definition 3)**: `laplaceMechanism` built on
   `InformationTheory.laplacePiMeasure`, translation-of-noise representation
   `laplaceMechanism_eq_map_add_const`, mean and expected squared $\ell_2$-error formulas
   (`integral_id_laplaceMechanism`, `integral_sum_sq_sub_laplaceMechanism`), pure $\varepsilon$-DP
   (`isPureDPAdj_laplaceMechanism`, `isDifferentiallyPrivate_laplaceMechanism_paper`), and
   `Bool` sharpness witnesses.
4. **Age-dependent differential privacy (Definition 4 and Proposition 1)**: `IsADP` and the
   total-variation privacy-leakage bound
   $\varepsilon(t) = \ln(1 + \Delta(t)(e^{\varepsilon_C} - 1))$ in both general form
   (`adp_leakage_level`) and multi-user independent-evolution form (`adp_leakage_level_pi`).
-/

public section

namespace Papers.arxiv_2511_18025

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### Pure differential privacy (Definition 1) -/

section PureDP

/-- Pure $\varepsilon$-differential privacy with respect to an arbitrary adjacency relation `Adj`
on the dataset space `D`, expressed via `(ε, 0)`-indistinguishability of output measures. -/
def IsPureDPAdj {D Y : Type*} [MeasurableSpace Y] (Adj : D → D → Prop)
    (M : D → Measure Y) (ε : ℝ) : Prop :=
  ∀ ⦃x x' : D⦄, Adj x x' → IsApproxIndistinguishable ε 0 (M x) (M x')

/-- Unfolding formula for `IsPureDPAdj`. -/
lemma isPureDPAdj_def {D Y : Type*} [MeasurableSpace Y] (Adj : D → D → Prop)
    (M : D → Measure Y) (ε : ℝ) :
    IsPureDPAdj Adj M ε =
      (∀ ⦃x x' : D⦄, Adj x x' → IsApproxIndistinguishable ε 0 (M x) (M x')) := by
  rfl

/-- Characterization of `IsPureDPAdj` via `IsApproxIndistinguishable`. -/
@[simp, grind =]
lemma isPureDPAdj_iff {D Y : Type*} [MeasurableSpace Y] (Adj : D → D → Prop)
    (M : D → Measure Y) (ε : ℝ) :
    IsPureDPAdj Adj M ε ↔
      ∀ ⦃x x' : D⦄, Adj x x' → IsApproxIndistinguishable ε 0 (M x) (M x') :=
  Iff.rfl

/-- For symmetric adjacency and finite-measure mechanisms, `IsPureDPAdj` is equivalent to the
standard one-sided probability-ratio bound $\Pr[M(x) \in S] \le e^\varepsilon \Pr[M(x') \in S]$
over all measurable events $S$. -/
theorem isPureDPAdj_iff_measureReal {D Y : Type*} [MeasurableSpace Y] {Adj : D → D → Prop}
    (hSymm : ∀ ⦃x x' : D⦄, Adj x x' → Adj x' x) (M : D → Measure Y)
    [∀ x, IsFiniteMeasure (M x)] (ε : ℝ) :
    IsPureDPAdj Adj M ε ↔
      ∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
        (M x).real S ≤ Real.exp ε * (M x').real S := by
  rw [isPureDPAdj_iff]
  refine ⟨fun h x x' hx S hS ↦ ?_, fun h x x' hx ↦ ?_⟩
  · simpa using ((h hx).approxIndistinguishableReal hS).1
  · rw [isApproxIndistinguishable_iff_forall]
    intro S hS
    rw [approxIndistinguishableReal_iff, add_zero, add_zero]
    exact ⟨h hx S hS, h (hSymm hx) S hS⟩

/-- Equivalence between `IsPureDPAdj AdjacentDatasets M ε` and `IsDifferentiallyPrivate M ε 0`. -/
theorem isPureDPAdj_adjacentDatasets_iff {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (M : (Fin n → Z) → Measure Y) (ε : ℝ) :
    IsPureDPAdj AdjacentDatasets M ε ↔ IsDifferentiallyPrivate M ε 0 := by
  rw [isPureDPAdj_iff, isDifferentiallyPrivate_iff]

/-- Equivalence between `IsPureDPAdj HammingDistOne M ε` and `IsPureDPAdj AdjacentDatasets M ε`
for finite-measure mechanisms when $\varepsilon \ge 0$. -/
theorem isPureDPAdj_iff_hammingDistOne {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (M : (Fin n → Z) → Measure Y) [∀ x, IsFiniteMeasure (M x)] {ε : ℝ} (hε : 0 ≤ ε) :
    IsPureDPAdj HammingDistOne M ε ↔ IsPureDPAdj AdjacentDatasets M ε := by
  rw [isPureDPAdj_iff, isPureDPAdj_iff]
  refine ⟨fun h x x' hx ↦ ?_, fun h _ _ hx ↦ h hx.adjacentDatasets⟩
  rcases hx.eq_or_hammingDistOne with rfl | hHam
  · exact isApproxIndistinguishable_refl (M x) hε le_rfl
  · exact h hHam

/-- Monotonicity of `IsPureDPAdj` in the privacy budget $\varepsilon$. -/
lemma IsPureDPAdj.mono {D Y : Type*} [MeasurableSpace Y] {Adj : D → D → Prop}
    {M : D → Measure Y} {ε₁ ε₂ : ℝ} (hM : IsPureDPAdj Adj M ε₁) (hε : ε₁ ≤ ε₂) :
    IsPureDPAdj Adj M ε₂ :=
  fun _ _ hx ↦ (hM hx).mono hε le_rfl

/-- Measurable post-processing invariance for `IsPureDPAdj`. -/
theorem IsPureDPAdj.map {D Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {Adj : D → D → Prop} {M : D → Measure Y} {ε : ℝ} (hM : IsPureDPAdj Adj M ε)
    {g : Y → Y'} (hg : Measurable g) :
    IsPureDPAdj Adj (fun x ↦ (M x).map g) ε :=
  fun _ _ hx ↦ (hM hx).map hg

/-- A constant finite-measure mechanism satisfies `0`-pure differential privacy. -/
lemma isPureDPAdj_const {D Y : Type*} [MeasurableSpace Y] (Adj : D → D → Prop)
    (P : Measure Y) [IsFiniteMeasure P] :
    IsPureDPAdj Adj (fun _ ↦ P) 0 :=
  fun _ _ _ ↦ isApproxIndistinguishable_zero_zero_refl P

end PureDP

/-! ### $\ell_1$-distance and $\ell_1$-sensitivity (Definition 2) -/

section L1Sensitivity

/-- Vector $\ell_1$-distance $\|u - v\|_1 = \sum_{j=0}^{d-1} |u_j - v_j|$ on `Fin d → ℝ`. -/
def l1DistVec {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, |u j - v j|

/-- Unfolding formula for `l1DistVec`. -/
lemma l1DistVec_def {d : ℕ} :
    (l1DistVec : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) = fun u v ↦ ∑ j : Fin d, |u j - v j| := by
  rfl

/-- Coordinatewise evaluation of `l1DistVec`. -/
@[simp, grind =]
lemma l1DistVec_apply {d : ℕ} (u v : Fin d → ℝ) :
    l1DistVec u v = ∑ j : Fin d, |u j - v j| := by
  rfl

/-- Nonnegativity of `l1DistVec`. -/
lemma l1DistVec_nonneg {d : ℕ} (u v : Fin d → ℝ) : 0 ≤ l1DistVec u v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Self-distance under `l1DistVec` is zero. -/
lemma l1DistVec_self {d : ℕ} (u : Fin d → ℝ) : l1DistVec u u = 0 := by
  simp [l1DistVec_apply]

/-- Symmetry of `l1DistVec`. -/
lemma l1DistVec_comm {d : ℕ} (u v : Fin d → ℝ) : l1DistVec u v = l1DistVec v u := by
  simp only [l1DistVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _

/-- Triangle inequality for `l1DistVec`. -/
theorem l1DistVec_triangle {d : ℕ} (u v w : Fin d → ℝ) :
    l1DistVec u w ≤ l1DistVec u v + l1DistVec v w := by
  simp only [l1DistVec_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_sub_le (u j) (v j) (w j)

/-- Definiteness of `l1DistVec`: `l1DistVec u v = 0 ↔ u = v`. -/
lemma l1DistVec_eq_zero_iff {d : ℕ} (u v : Fin d → ℝ) : l1DistVec u v = 0 ↔ u = v := by
  simp only [l1DistVec_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [funext_iff, sub_eq_zero]

/-- Predicate asserting that `f : D → (Fin d → ℝ)` has global $\ell_1$-sensitivity bounded by
`Δ ≥ 0` with respect to `Adj`. -/
def HasL1Sensitivity {D : Type*} {d : ℕ} (Adj : D → D → Prop)
    (f : D → (Fin d → ℝ)) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∀ ⦃x x' : D⦄, Adj x x' → l1DistVec (f x) (f x') ≤ Δ

/-- Unfolding formula for `HasL1Sensitivity`. -/
lemma hasL1Sensitivity_def {D : Type*} {d : ℕ} (Adj : D → D → Prop)
    (f : D → (Fin d → ℝ)) (Δ : ℝ) :
    HasL1Sensitivity Adj f Δ =
      (0 ≤ Δ ∧ ∀ ⦃x x' : D⦄, Adj x x' → l1DistVec (f x) (f x') ≤ Δ) := by
  rfl

/-- Characterization of `HasL1Sensitivity`. -/
@[simp, grind =]
lemma hasL1Sensitivity_iff {D : Type*} {d : ℕ} (Adj : D → D → Prop)
    (f : D → (Fin d → ℝ)) (Δ : ℝ) :
    HasL1Sensitivity Adj f Δ ↔
      0 ≤ Δ ∧ ∀ ⦃x x' : D⦄, Adj x x' → l1DistVec (f x) (f x') ≤ Δ :=
  Iff.rfl

/-- Nonnegativity projection from `HasL1Sensitivity`. -/
lemma HasL1Sensitivity.nonneg {D : Type*} {d : ℕ} {Adj : D → D → Prop}
    {f : D → (Fin d → ℝ)} {Δ : ℝ} (h : HasL1Sensitivity Adj f Δ) : 0 ≤ Δ :=
  h.1

/-- Pairwise $\ell_1$-bound projection from `HasL1Sensitivity`. -/
lemma HasL1Sensitivity.le {D : Type*} {d : ℕ} {Adj : D → D → Prop}
    {f : D → (Fin d → ℝ)} {Δ : ℝ} (h : HasL1Sensitivity Adj f Δ)
    {x x' : D} (hx : Adj x x') : l1DistVec (f x) (f x') ≤ Δ :=
  h.2 hx

/-- Monotonicity of `HasL1Sensitivity` in the upper bound `Δ`. -/
lemma HasL1Sensitivity.mono {D : Type*} {d : ℕ} {Adj : D → D → Prop}
    {f : D → (Fin d → ℝ)} {Δ₁ Δ₂ : ℝ} (h : HasL1Sensitivity Adj f Δ₁) (hΔ : Δ₁ ≤ Δ₂) :
    HasL1Sensitivity Adj f Δ₂ :=
  ⟨h.1.trans hΔ, fun _ _ hx ↦ (h.2 hx).trans hΔ⟩

/-- Exact global $\ell_1$-sensitivity $\Delta f = \sup_{x \sim x'} \|f(x) - f(x')\|_1$
(equal to $0$ when the set of adjacent pairs is empty or unbounded above). -/
noncomputable def l1Sensitivity {D : Type*} {d : ℕ} (Adj : D → D → Prop)
    (f : D → (Fin d → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x x' : D, Adj x x' ∧ r = l1DistVec (f x) (f x')}

/-- Unfolding formula for `l1Sensitivity`. -/
lemma l1Sensitivity_def {D : Type*} {d : ℕ} :
    (l1Sensitivity (D := D) (d := d)) =
      fun Adj f ↦ sSup {r : ℝ | ∃ x x' : D, Adj x x' ∧ r = l1DistVec (f x) (f x')} := by
  rfl

/-- Evaluation formula for `l1Sensitivity`. -/
@[simp, grind =]
lemma l1Sensitivity_apply {D : Type*} {d : ℕ} (Adj : D → D → Prop) (f : D → (Fin d → ℝ)) :
    l1Sensitivity Adj f = sSup {r : ℝ | ∃ x x' : D, Adj x x' ∧ r = l1DistVec (f x) (f x')} := by
  rfl

/-- Nonnegativity of `l1Sensitivity`. -/
lemma l1Sensitivity_nonneg {D : Type*} {d : ℕ} (Adj : D → D → Prop) (f : D → (Fin d → ℝ)) :
    0 ≤ l1Sensitivity Adj f := by
  rw [l1Sensitivity_apply]
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, x', _, rfl⟩
  exact l1DistVec_nonneg (f x) (f x')

/-- Any sensitivity upper bound `Δ` dominates `l1Sensitivity`. -/
lemma l1Sensitivity_le_of_hasL1Sensitivity {D : Type*} {d : ℕ} {Adj : D → D → Prop}
    {f : D → (Fin d → ℝ)} {Δ : ℝ} (h : HasL1Sensitivity Adj f Δ) :
    l1Sensitivity Adj f ≤ Δ := by
  rw [l1Sensitivity_apply]
  refine Real.sSup_le ?_ h.1
  rintro r ⟨x, x', hx, rfl⟩
  exact h.2 hx

/-- On a finite dataset domain `D`, `l1Sensitivity Adj f` is a valid global
$\ell_1$-sensitivity bound for `f`. -/
theorem hasL1Sensitivity_l1Sensitivity {D : Type*} [Finite D] {d : ℕ}
    (Adj : D → D → Prop) (f : D → (Fin d → ℝ)) :
    HasL1Sensitivity Adj f (l1Sensitivity Adj f) := by
  refine ⟨l1Sensitivity_nonneg Adj f, fun x x' hx ↦ ?_⟩
  rw [l1Sensitivity_apply]
  have hbdd : BddAbove {r : ℝ | ∃ y y' : D, Adj y y' ∧ r = l1DistVec (f y) (f y')} := by
    refine (Set.finite_range fun p : D × D ↦ l1DistVec (f p.1) (f p.2)).bddAbove.mono ?_
    rintro r ⟨y, y', _, rfl⟩
    exact ⟨(y, y'), rfl⟩
  exact le_csSup hbdd ⟨x, x', hx, rfl⟩

/-- On a finite dataset domain `D`, `l1Sensitivity Adj f ≤ Δ ↔ HasL1Sensitivity Adj f Δ`. -/
theorem l1Sensitivity_le_iff {D : Type*} [Finite D] {d : ℕ} (Adj : D → D → Prop)
    (f : D → (Fin d → ℝ)) (Δ : ℝ) :
    l1Sensitivity Adj f ≤ Δ ↔ HasL1Sensitivity Adj f Δ :=
  ⟨fun h ↦ (hasL1Sensitivity_l1Sensitivity Adj f).mono h,
    l1Sensitivity_le_of_hasL1Sensitivity⟩

/-- Equivalence of `HasL1Sensitivity` under `HammingDistOne` and `AdjacentDatasets`. -/
theorem hasL1Sensitivity_hammingDistOne_iff_adjacentDatasets {Z : Type*} {n d : ℕ}
    (f : (Fin n → Z) → (Fin d → ℝ)) (Δ : ℝ) :
    HasL1Sensitivity HammingDistOne f Δ ↔ HasL1Sensitivity AdjacentDatasets f Δ := by
  rw [hasL1Sensitivity_iff, hasL1Sensitivity_iff]
  refine ⟨fun ⟨hΔ, h⟩ ↦ ⟨hΔ, fun x x' hx ↦ ?_⟩,
    fun ⟨hΔ, h⟩ ↦ ⟨hΔ, fun x x' hx ↦ h hx.adjacentDatasets⟩⟩
  rcases hx.eq_or_hammingDistOne with rfl | hHam
  · simpa using hΔ
  · exact h hHam

/-- Equality of exact `l1Sensitivity` under `HammingDistOne` and `AdjacentDatasets`. -/
theorem l1Sensitivity_hammingDistOne_eq_adjacentDatasets {Z : Type*} {n d : ℕ}
    (f : (Fin n → Z) → (Fin d → ℝ)) :
    l1Sensitivity HammingDistOne f = l1Sensitivity AdjacentDatasets f := by
  rw [l1Sensitivity_apply, l1Sensitivity_apply]
  set S₁ : Set ℝ :=
    {r : ℝ | ∃ x x' : Fin n → Z, HammingDistOne x x' ∧ r = l1DistVec (f x) (f x')}
  set S₂ : Set ℝ :=
    {r : ℝ | ∃ x x' : Fin n → Z, AdjacentDatasets x x' ∧ r = l1DistVec (f x) (f x')}
  have hS₁_nn : ∀ r ∈ S₁, 0 ≤ r := by
    rintro r ⟨x, x', _, rfl⟩
    exact l1DistVec_nonneg _ _
  have hS₂_nn : ∀ r ∈ S₂, 0 ≤ r := by
    rintro r ⟨x, x', _, rfl⟩
    exact l1DistVec_nonneg _ _
  have hsub₁ : S₁ ⊆ S₂ := by
    rintro r ⟨x, x', hx, rfl⟩
    exact ⟨x, x', hx.adjacentDatasets, rfl⟩
  have hsub₂ : S₂ ⊆ insert 0 S₁ := by
    rintro r ⟨x, x', hx, rfl⟩
    rcases hx.eq_or_hammingDistOne with rfl | hHam
    · left
      exact l1DistVec_self (f x)
    · right
      exact ⟨x, x', hHam, rfl⟩
  by_cases hbdd₂ : BddAbove S₂
  · have hbdd₁ : BddAbove S₁ := hbdd₂.mono hsub₁
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (Real.sSup_nonneg hS₂_nn)
      intro r hr
      exact le_csSup hbdd₂ (hsub₁ hr)
    · refine Real.sSup_le ?_ (Real.sSup_nonneg hS₁_nn)
      intro r hr
      rcases hsub₂ hr with rfl | hr₁
      · exact Real.sSup_nonneg hS₁_nn
      · exact le_csSup hbdd₁ hr₁
  · have hbdd₁ : ¬ BddAbove S₁ := fun h ↦ hbdd₂ ((bddAbove_insert.mpr h).mono hsub₂)
    rw [Real.sSup_of_not_bddAbove hbdd₁, Real.sSup_of_not_bddAbove hbdd₂]

end L1Sensitivity

/-! ### Laplace mechanism (Definition 3) -/

section LaplaceMechanism

/-- Vector Laplace mechanism adding i.i.d. `Lap(Δ / ε)` noise to each coordinate of `f x`. -/
noncomputable def laplaceMechanism {D : Type*} {d : ℕ} (f : D → (Fin d → ℝ))
    (Δ ε : ℝ) (x : D) : Measure (Fin d → ℝ) :=
  laplacePiMeasure (f x) (Δ / ε)

/-- Unfolding formula for `laplaceMechanism`. -/
lemma laplaceMechanism_def {D : Type*} {d : ℕ} (f : D → (Fin d → ℝ)) (Δ ε : ℝ) :
    laplaceMechanism f Δ ε = fun x ↦ laplacePiMeasure (f x) (Δ / ε) := by
  rfl

/-- Evaluation formula for `laplaceMechanism`. -/
@[simp, grind =]
lemma laplaceMechanism_apply {D : Type*} {d : ℕ} (f : D → (Fin d → ℝ)) (Δ ε : ℝ) (x : D) :
    laplaceMechanism f Δ ε x = laplacePiMeasure (f x) (Δ / ε) := by
  rfl

/-- Every output measure of `laplaceMechanism` is finite. -/
scoped instance isFiniteMeasure_laplaceMechanism {D : Type*} {d : ℕ} (f : D → (Fin d → ℝ))
    (Δ ε : ℝ) (x : D) : IsFiniteMeasure (laplaceMechanism f Δ ε x) := by
  rw [laplaceMechanism_apply]
  infer_instance

/-- For positive sensitivity parameter `Δ > 0` and privacy budget `ε > 0`, `laplaceMechanism`
produces a probability measure on `Fin d → ℝ`. -/
theorem isProbabilityMeasure_laplaceMechanism {D : Type*} {d : ℕ} (f : D → (Fin d → ℝ))
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (x : D) :
    IsProbabilityMeasure (laplaceMechanism f Δ ε x) := by
  rw [laplaceMechanism_apply]
  exact isProbabilityMeasure_laplacePiMeasure (div_pos hΔ hε) (f x)

/-- Translation-of-noise representation $M_L(x) = f(x) + \mathrm{Lap}^{\otimes d}(\Delta /
\varepsilon)$. -/
lemma laplaceMechanism_eq_map_add_const {D : Type*} {d : ℕ} (f : D → (Fin d → ℝ))
    (Δ ε : ℝ) (x : D) :
    laplaceMechanism f Δ ε x = (laplacePiMeasure 0 (Δ / ε)).map (· + f x) := by
  rw [laplaceMechanism_apply, laplacePiMeasure_map_add_const, zero_add]

/-- The mean of `laplaceMechanism f Δ ε x` equals `f x` whenever `0 < Δ` and `0 < ε`. -/
theorem integral_id_laplaceMechanism {D : Type*} {d : ℕ} (f : D → (Fin d → ℝ))
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (x : D) :
    ∫ y, y ∂laplaceMechanism f Δ ε x = f x := by
  rw [laplaceMechanism_apply]
  exact integral_id_laplacePiMeasure (div_pos hΔ hε) (f x)

/-- The expected squared $\ell_2$-error of `laplaceMechanism f Δ ε x` around `f x` equals
$2 d (\Delta / \varepsilon)^2$ whenever `0 < Δ` and `0 < ε`. -/
theorem integral_sum_sq_sub_laplaceMechanism {D : Type*} {d : ℕ} (f : D → (Fin d → ℝ))
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (x : D) :
    ∫ y, ∑ j : Fin d, (y j - f x j) ^ 2 ∂laplaceMechanism f Δ ε x =
      2 * (d : ℝ) * (Δ / ε) ^ 2 := by
  rw [laplaceMechanism_apply]
  simpa using integral_sum_sq_sub_laplacePiMeasure (div_pos hΔ hε) (f x)

/-- Privacy guarantee of the Laplace mechanism with respect to an arbitrary adjacency relation
`Adj`: if `0 < Δ`, `0 < ε`, and `HasL1Sensitivity Adj f Δ`, then `laplaceMechanism f Δ ε` is
`ε`-pure differentially private under `Adj`. -/
theorem isPureDPAdj_laplaceMechanism {D : Type*} {d : ℕ} {Adj : D → D → Prop}
    (f : D → (Fin d → ℝ)) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hf : HasL1Sensitivity Adj f Δ) :
    IsPureDPAdj Adj (laplaceMechanism f Δ ε) ε := by
  rw [isPureDPAdj_iff]
  intro x x' hx
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hle : (∑ j : Fin d, |f x j - f x' j|) / (Δ / ε) ≤ ε := by
    rw [div_le_iff₀ hb]
    calc
      ∑ j : Fin d, |f x j - f x' j| = l1DistVec (f x) (f x') := rfl
      _ ≤ Δ := hf.le hx
      _ = ε * (Δ / ε) := by field_simp [hε.ne']
  rw [laplaceMechanism_apply, laplaceMechanism_apply]
  exact (isApproxIndistinguishable_laplacePiMeasure hb (f x) (f x')).mono hle le_rfl

/-- Dataset privacy guarantee of the Laplace mechanism: under `AdjacentDatasets`,
`laplaceMechanism f Δ ε` satisfies `InformationTheory.IsDifferentiallyPrivate _ ε 0`. -/
theorem isDifferentiallyPrivate_laplaceMechanism_paper {Z : Type*} {n d : ℕ}
    (f : (Fin n → Z) → (Fin d → ℝ)) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hf : HasL1Sensitivity AdjacentDatasets f Δ) :
    IsDifferentiallyPrivate (laplaceMechanism f Δ ε) ε 0 := by
  rw [laplaceMechanism_def]
  exact InformationTheory.isDifferentiallyPrivate_laplaceMechanism hΔ hε fun x x' hx ↦ hf.le hx

/-- Non-vacuity witness on `Fin 2 → Bool`: the coordinatewise indicator embedding satisfies
`IsPureDPAdj AdjacentDatasets (laplaceMechanism _ 1 ε) ε` for `0 < ε`, yet fails at `ε / 2`. -/
lemma isPureDPAdj_bool_laplaceMechanism_witness {ε : ℝ} (hε : 0 < ε) :
    IsPureDPAdj AdjacentDatasets
        (laplaceMechanism (fun (x : Fin 2 → Bool) (j : Fin 2) ↦ if x j then (1 : ℝ) else 0) 1 ε)
        ε ∧
      ¬ IsPureDPAdj AdjacentDatasets
          (laplaceMechanism (fun (x : Fin 2 → Bool) (j : Fin 2) ↦ if x j then (1 : ℝ) else 0)
            1 ε)
          (ε / 2) := by
  refine ⟨?_, ?_⟩
  · refine isPureDPAdj_laplaceMechanism _ zero_lt_one hε ⟨zero_le_one, fun x x' hx ↦ ?_⟩
    rw [adjacentDatasets_iff] at hx
    rcases hx with ⟨i₀, hEq⟩
    rw [l1DistVec_apply, Finset.sum_eq_single i₀]
    · dsimp only
      cases x i₀ <;> cases x' i₀ <;> norm_num
    · intro j _ hj
      dsimp only
      rw [hEq j hj, sub_self, abs_zero]
    · simp
  · rw [isPureDPAdj_adjacentDatasets_iff, laplaceMechanism_def]
    simpa [one_div] using not_isDifferentiallyPrivate_bool_laplaceMechanism_half hε

end LaplaceMechanism

/-! ### Age-dependent differential privacy (Definition 4 and Proposition 1) -/

section ADP

/-- Age-dependent differential privacy (`(ε_t, t)`-ADP, Zhang 2023): conditioned on the time-`t`
dataset `x_t`, releasing `M(X₀)` via `X₀ ~ condPrev x_t` is `ε_t`-pure differentially private
with respect to `Adj_t`. -/
def IsADP {𝒳₀ 𝒳_t Y : Type*} [MeasurableSpace 𝒳₀] [MeasurableSpace Y]
    (Adj_t : 𝒳_t → 𝒳_t → Prop) (condPrev : 𝒳_t → Measure 𝒳₀)
    (M : 𝒳₀ → Measure Y) (ε_t : ℝ) : Prop :=
  IsPureDPAdj Adj_t (fun x_t ↦ (condPrev x_t).bind M) ε_t

/-- Unfolding formula for `IsADP`. -/
lemma isADP_def {𝒳₀ 𝒳_t Y : Type*} [MeasurableSpace 𝒳₀] [MeasurableSpace Y]
    (Adj_t : 𝒳_t → 𝒳_t → Prop) (condPrev : 𝒳_t → Measure 𝒳₀)
    (M : 𝒳₀ → Measure Y) (ε_t : ℝ) :
    IsADP Adj_t condPrev M ε_t =
      IsPureDPAdj Adj_t (fun x_t ↦ (condPrev x_t).bind M) ε_t := by
  rfl

/-- Characterization of `IsADP` in terms of `IsPureDPAdj`. -/
@[simp, grind =]
lemma isADP_iff {𝒳₀ 𝒳_t Y : Type*} [MeasurableSpace 𝒳₀] [MeasurableSpace Y]
    (Adj_t : 𝒳_t → 𝒳_t → Prop) (condPrev : 𝒳_t → Measure 𝒳₀)
    (M : 𝒳₀ → Measure Y) (ε_t : ℝ) :
    IsADP Adj_t condPrev M ε_t ↔
      IsPureDPAdj Adj_t (fun x_t ↦ (condPrev x_t).bind M) ε_t :=
  Iff.rfl

/-- Probability-ratio characterization of `IsADP` matching equation (4) in the paper:
$\Pr[M(X_0) \in S \mid X_t] \le e^{\varepsilon(t)} \Pr[M(X_0) \in S \mid X_t']$. -/
theorem isADP_iff_measureReal {𝒳₀ 𝒳_t Y : Type*} [MeasurableSpace 𝒳₀] [MeasurableSpace Y]
    {Adj_t : 𝒳_t → 𝒳_t → Prop} (hSymm : ∀ ⦃x x' : 𝒳_t⦄, Adj_t x x' → Adj_t x' x)
    (condPrev : 𝒳_t → Measure 𝒳₀) (hCondProb : ∀ x_t, IsProbabilityMeasure (condPrev x_t))
    (M : 𝒳₀ → Measure Y) (hMm : Measurable M) (hMprob : ∀ z, IsProbabilityMeasure (M z))
    (ε_t : ℝ) :
    IsADP Adj_t condPrev M ε_t ↔
      ∀ ⦃x x' : 𝒳_t⦄, Adj_t x x' → ∀ S : Set Y, MeasurableSet S →
        ((condPrev x).bind M).real S ≤ Real.exp ε_t * ((condPrev x').bind M).real S := by
  have hfin : ∀ x_t, IsFiniteMeasure ((condPrev x_t).bind M) := fun x_t ↦ by
    have _ := hCondProb x_t
    have _ : IsProbabilityMeasure ((condPrev x_t).bind M) :=
      isProbabilityMeasure_bind hMm.aemeasurable (ae_of_all (condPrev x_t) hMprob)
    infer_instance
  rw [isADP_iff]
  exact isPureDPAdj_iff_measureReal hSymm (fun x_t ↦ (condPrev x_t).bind M) ε_t

/-- Monotonicity of `IsADP` in the privacy budget `ε_t`. -/
lemma IsADP.mono {𝒳₀ 𝒳_t Y : Type*} [MeasurableSpace 𝒳₀] [MeasurableSpace Y]
    {Adj_t : 𝒳_t → 𝒳_t → Prop} {condPrev : 𝒳_t → Measure 𝒳₀}
    {M : 𝒳₀ → Measure Y} {ε₁ ε₂ : ℝ} (h : IsADP Adj_t condPrev M ε₁) (hε : ε₁ ≤ ε₂) :
    IsADP Adj_t condPrev M ε₂ :=
  IsPureDPAdj.mono h hε

/-- Post-processing invariance of `IsADP` under measurable maps. -/
theorem IsADP.map {𝒳₀ 𝒳_t Y Y' : Type*} [MeasurableSpace 𝒳₀] [MeasurableSpace Y]
    [MeasurableSpace Y'] {Adj_t : 𝒳_t → 𝒳_t → Prop} {condPrev : 𝒳_t → Measure 𝒳₀}
    {M : 𝒳₀ → Measure Y} {ε_t : ℝ} (h : IsADP Adj_t condPrev M ε_t)
    (hMm : Measurable M) {g : Y → Y'} (hg : Measurable g) :
    IsADP Adj_t condPrev (fun z ↦ (M z).map g) ε_t := by
  rw [isADP_iff, isPureDPAdj_iff] at h ⊢
  intro x x' hx
  have hmap (u : 𝒳_t) :
      (condPrev u).bind (fun z ↦ (M z).map g) = ((condPrev u).bind M).map g :=
    (Measure.map_bind hMm.aemeasurable hg.aemeasurable).symm
  rw [hmap x, hmap x']
  exact (h hx).map hg

/-- **Proposition 1 (Zhang 2023), general TV version**: if the mechanism `M` has pairwise
`(ε_C, 0)`-indistinguishable outputs and the lag-`t` conditional distributions `condPrev x_t`
satisfy `probTvDist (condPrev x) (condPrev x') ≤ Δ` across `Adj_t`-neighbors, then `M`
satisfies `IsADP` with leakage budget $\ln(1 + \Delta (e^{\varepsilon_C} - 1))$. -/
theorem adp_leakage_level {𝒳₀ 𝒳_t Y : Type*} [MeasurableSpace 𝒳₀] [MeasurableSpace Y]
    {Adj_t : 𝒳_t → 𝒳_t → Prop} {condPrev : 𝒳_t → Measure 𝒳₀} {M : 𝒳₀ → Measure Y}
    (hCondProb : ∀ x_t, IsProbabilityMeasure (condPrev x_t))
    (hMm : Measurable M) (hMprob : ∀ z, IsProbabilityMeasure (M z))
    {ε_C Δ : ℝ} (hε : 0 ≤ ε_C)
    (hM : ∀ z z', IsApproxIndistinguishable ε_C 0 (M z) (M z'))
    (hTV : ∀ ⦃x x' : 𝒳_t⦄, Adj_t x x' → probTvDist (condPrev x) (condPrev x') ≤ Δ) :
    IsADP Adj_t condPrev M (Real.log (1 + Δ * (Real.exp ε_C - 1))) := by
  rw [isADP_iff, isPureDPAdj_iff]
  intro x x' hx
  have _ := hCondProb x
  have _ := hCondProb x'
  exact PaperLib.InformationTheory.IsApproxIndistinguishable.bind_of_probTvDist_le
    hMm hMprob hε (hTV hx) hM

private lemma measurable_bind_prod_left {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (ν : Measure α) [IsProbabilityMeasure ν]
    {K : α × β → Measure γ} (hKm : Measurable K) :
    Measurable fun w : β ↦ ν.bind (fun z ↦ K (z, w)) := by
  rw [Measure.measurable_measure]
  intro E hE
  have hfun : (fun w : β ↦ (ν.bind fun z ↦ K (z, w)) E) =
      fun w : β ↦ ∫⁻ z : α, K (z, w) E ∂ν := by
    ext w
    exact Measure.bind_apply hE (hKm.comp (measurable_id.prodMk measurable_const)).aemeasurable
  rw [hfun]
  exact Measurable.lintegral_prod_left (f := fun z w ↦ K (z, w) E)
    ((Measure.measurable_coe hE).comp hKm)

private lemma prod_map_bind_eq_bind_bind {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {δ : Type*} [MeasurableSpace δ]
    (ν : Measure α) [IsProbabilityMeasure ν] (ρ : Measure β) [IsProbabilityMeasure ρ]
    {f : α × β → δ} (hf : Measurable f) {M : δ → Measure γ} (hMm : Measurable M) :
    ((ν.prod ρ).map f).bind M = ρ.bind (fun w ↦ ν.bind (fun z ↦ M (f (z, w)))) := by
  let K : α × β → Measure γ := fun p ↦ M (f p)
  have hKm : Measurable K := hMm.comp hf
  have hFm : Measurable fun w : β ↦ ν.bind (fun z ↦ K (z, w)) :=
    measurable_bind_prod_left ν hKm
  rw [Measure.bind_map hf.aemeasurable hMm.aemeasurable]
  ext E hE
  rw [Measure.bind_apply hE hKm.aemeasurable, Measure.bind_apply hE hFm.aemeasurable]
  have hswap := lintegral_prod_symm' (μ := ν) (ν := ρ) (fun p ↦ K p E)
    ((Measure.measurable_coe hE).comp hKm)
  rw [hswap]
  refine lintegral_congr fun w ↦ ?_
  exact (Measure.bind_apply hE
    (hKm.comp (measurable_id.prodMk measurable_const)).aemeasurable).symm

private lemma isApproxIndistinguishable_bind_prod_left {Z W Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Y]
    (μ₀ μ₀' : Measure Z) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₀']
    (ρ : Measure W) [IsProbabilityMeasure ρ]
    {K : Z × W → Measure Y} (hKm : Measurable K)
    (hKprob : ∀ p, IsProbabilityMeasure (K p))
    {ε_C Δ : ℝ} (hε : 0 ≤ ε_C) (hTV : probTvDist μ₀ μ₀' ≤ Δ)
    (hKdp : ∀ w z₀ z₀', IsApproxIndistinguishable ε_C 0 (K (z₀, w)) (K (z₀', w))) :
    IsApproxIndistinguishable (Real.log (1 + Δ * (Real.exp ε_C - 1))) 0
      (ρ.bind fun w ↦ μ₀.bind fun z₀ ↦ K (z₀, w))
      (ρ.bind fun w ↦ μ₀'.bind fun z₀ ↦ K (z₀, w)) := by
  let P : W → Measure Y := fun w ↦ μ₀.bind (fun z₀ ↦ K (z₀, w))
  let Q : W → Measure Y := fun w ↦ μ₀'.bind (fun z₀ ↦ K (z₀, w))
  have hKwm (w : W) : Measurable (fun z₀ : Z ↦ K (z₀, w)) :=
    hKm.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Z ↦ w))
  have hPm : Measurable P := measurable_bind_prod_left μ₀ hKm
  have hQm : Measurable Q := measurable_bind_prod_left μ₀' hKm
  have hPprob : ∀ᵐ w ∂ρ, IsProbabilityMeasure (P w) := ae_of_all ρ fun w ↦
    isProbabilityMeasure_bind (hKwm w).aemeasurable (ae_of_all μ₀ fun z₀ ↦ hKprob (z₀, w))
  have hQprob : ∀ᵐ w ∂ρ, IsProbabilityMeasure (Q w) := ae_of_all ρ fun w ↦
    isProbabilityMeasure_bind (hKwm w).aemeasurable (ae_of_all μ₀' fun z₀ ↦ hKprob (z₀, w))
  have hPQ : ∀ᵐ w ∂ρ,
      IsApproxIndistinguishable (Real.log (1 + Δ * (Real.exp ε_C - 1))) 0 (P w) (Q w) :=
    ae_of_all ρ fun w ↦
      PaperLib.InformationTheory.IsApproxIndistinguishable.bind_of_probTvDist_le (hKwm w)
        (fun z₀ ↦ hKprob (z₀, w)) hε hTV (hKdp w)
  exact IsApproxIndistinguishable.bind_of_isProbabilityMeasure
    hPm.aemeasurable hQm.aemeasurable hPprob hQprob hPQ

private lemma adp_leakage_level_pi_succ {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {m : ℕ} (condUser : Fin (m + 1) → Z → Measure Z)
    (hUserProb : ∀ i z, IsProbabilityMeasure (condUser i z))
    {M : (Fin (m + 1) → Z) → Measure Y} (hMm : Measurable M)
    (hMprob : ∀ z, IsProbabilityMeasure (M z))
    {ε_C Δ : ℝ} (hε : 0 ≤ ε_C) (hDP : IsDifferentiallyPrivate M ε_C 0)
    (hTV : ∀ i u u', probTvDist (condUser i u) (condUser i u') ≤ Δ)
    (x x' : Fin (m + 1) → Z) (i₀ : Fin (m + 1)) (hEq : ∀ i, i ≠ i₀ → x i = x' i) :
    IsApproxIndistinguishable (Real.log (1 + Δ * (Real.exp ε_C - 1))) 0
      ((Measure.pi fun i ↦ condUser i (x i)).bind M)
      ((Measure.pi fun i ↦ condUser i (x' i)).bind M) := by
  let e : (Fin (m + 1) → Z) ≃ᵐ Z × (Fin m → Z) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ Z) i₀
  let μ₀ : Measure Z := condUser i₀ (x i₀)
  let μ₀' : Measure Z := condUser i₀ (x' i₀)
  let ρ : Measure (Fin m → Z) :=
    Measure.pi fun j ↦ condUser (i₀.succAbove j) (x (i₀.succAbove j))
  have _ : IsProbabilityMeasure μ₀ := hUserProb i₀ (x i₀)
  have _ : IsProbabilityMeasure μ₀' := hUserProb i₀ (x' i₀)
  have _ : ∀ i, IsProbabilityMeasure (condUser i (x i)) := fun i ↦ hUserProb i (x i)
  have _ : ∀ i, IsProbabilityMeasure (condUser i (x' i)) := fun i ↦ hUserProb i (x' i)
  have _ : ∀ j, IsProbabilityMeasure (condUser (i₀.succAbove j) (x (i₀.succAbove j))) :=
    fun j ↦ hUserProb (i₀.succAbove j) (x (i₀.succAbove j))
  have _ : IsProbabilityMeasure ρ := inferInstance
  have hpi_x : (Measure.pi fun i ↦ condUser i (x i)) = (μ₀.prod ρ).map e.symm :=
    ((measurePreserving_piFinSuccAbove (fun i ↦ condUser i (x i)) i₀).symm.map_eq).symm
  have hρ' :
      (Measure.pi fun j : Fin m ↦ condUser (i₀.succAbove j) (x' (i₀.succAbove j))) = ρ := by
    congr 1
    ext1 j
    rw [hEq (i₀.succAbove j) (Fin.succAbove_ne i₀ j)]
  have hpi_x' : (Measure.pi fun i ↦ condUser i (x' i)) = (μ₀'.prod ρ).map e.symm := by
    have hm :=
      ((measurePreserving_piFinSuccAbove (fun i ↦ condUser i (x' i)) i₀).symm.map_eq).symm
    rw [hρ'] at hm
    exact hm
  rw [hpi_x, hpi_x', prod_map_bind_eq_bind_bind μ₀ ρ e.symm.measurable hMm,
    prod_map_bind_eq_bind_bind μ₀' ρ e.symm.measurable hMm]
  refine isApproxIndistinguishable_bind_prod_left μ₀ μ₀' ρ (hMm.comp e.symm.measurable)
    (fun _ ↦ hMprob _) hε (hTV i₀ (x i₀) (x' i₀)) fun w z₀ z₀' ↦ ?_
  refine (isDifferentiallyPrivate_iff _ _ _).mp hDP _ _ ?_
  rw [adjacentDatasets_iff]
  refine ⟨i₀, fun i hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
  change Fin.insertNth (α := fun _ ↦ Z) i₀ z₀ w (i₀.succAbove j) =
    Fin.insertNth (α := fun _ ↦ Z) i₀ z₀' w (i₀.succAbove j)
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- **Proposition 1 (Zhang 2023), multi-user independent-evolution version**: for `n` users
whose individual lag-`t` posterior distributions `condUser i (x_t i)` evolve independently and
each satisfy `probTvDist (condUser i u) (condUser i u') ≤ Δ`, any measurable `ε_C`-pure
differentially private mechanism `M` on `Fin n → Z` satisfies `IsADP AdjacentDatasets` with
leakage budget $\ln(1 + \Delta (e^{\varepsilon_C} - 1))$. -/
theorem adp_leakage_level_pi {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] {n : ℕ}
    (condUser : Fin n → Z → Measure Z)
    (hUserProb : ∀ i z, IsProbabilityMeasure (condUser i z))
    {M : (Fin n → Z) → Measure Y} (hMm : Measurable M)
    (hMprob : ∀ z, IsProbabilityMeasure (M z))
    {ε_C Δ : ℝ} (hε : 0 ≤ ε_C)
    (hDP : IsDifferentiallyPrivate M ε_C 0)
    (hTV : ∀ i u u', probTvDist (condUser i u) (condUser i u') ≤ Δ) :
    IsADP AdjacentDatasets (fun x_t ↦ Measure.pi fun i ↦ condUser i (x_t i)) M
      (Real.log (1 + Δ * (Real.exp ε_C - 1))) := by
  rw [isADP_iff, isPureDPAdj_iff]
  intro x x' hAdj
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    exact adp_leakage_level_pi_succ condUser hUserProb hMm hMprob hε hDP hTV x x' i₀ hEq

end ADP

end Papers.arxiv_2511_18025
