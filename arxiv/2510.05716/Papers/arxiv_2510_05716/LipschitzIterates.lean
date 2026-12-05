module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Krabbe, "A Note on
   "Quasi-Maximum-Likelihood Estimation in Conditionally Heteroscedastic Time Series: A
   Stochastic Recurrence Equations Approach"", arXiv:2510.05716,
   https://arxiv.org/abs/2510.05716. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Bases

/-!
# Restricted Lipschitz Constants and Backward Iterated Compositions

This module formalizes the Lipschitz constant `Λ(f)` on a subset `Y` of a normed space `B` and the
backward iterated random map compositions `Φ_t^{(n)}` from Frederik Krabbe's note on stochastic
recurrence equations (`arXiv:2510.05716`, `note_3.tex`,
Equations (9) and (10)):

1. **Restricted Lipschitz constant (`lipConstOn`)**:
   `Λ(f) = sup { ‖f x - f y‖ / ‖x - y‖ | x ∈ Y, y ∈ Y, x ≠ y }`, together with nonnegativity,
   `LipschitzOnWith` upper bounds, fundamental pairwise norm estimate, subadditivity under
   addition and subtraction, reverse triangle inequality `|Λ(f) - Λ(g)| ≤ Λ(f - g)`,
   submultiplicativity `Λ(f ∘ g) ≤ Λ(f) Λ(g)` and `Λ(f₁ ∘ g - f₂ ∘ g) ≤ Λ(f₁ - f₂) Λ(g)`, and
   Borel measurability when `Y` is separable.
2. **Backward iterated compositions (`iterBackward`)**:
   `Φ_t^{(n)} = Φ_t ∘ Φ_{t-1} ∘ ⋯ ∘ Φ_{t-n+1}` for `n : ℕ` and `t : ℤ`, with left- and
   right-associative recurrence identities, additive composition splitting
   `Φ_t^{(a + b)} = Φ_t^{(a)} ∘ Φ_{t - a}^{(b)}`, submultiplicative `lipConstOn` product
   bounds, Carathéodory measurability on separable subsets, and measurability of `Φ_t^{(n)}(x)`.

## Main declarations

- `Papers.«arxiv-2510.05716».lipConstOn`
- `Papers.«arxiv-2510.05716».lipConstOn_nonneg`
- `Papers.«arxiv-2510.05716».norm_sub_le_lipConstOn_mul`
- `Papers.«arxiv-2510.05716».abs_lipConstOn_sub_le`
- `Papers.«arxiv-2510.05716».lipConstOn_comp_le`
- `Papers.«arxiv-2510.05716».lipConstOn_comp_sub_comp_le`
- `Papers.«arxiv-2510.05716».measurable_lipConstOn`
- `Papers.«arxiv-2510.05716».iterBackward`
- `Papers.«arxiv-2510.05716».iterBackward_add`
- `Papers.«arxiv-2510.05716».lipConstOn_iterBackward_le_prod`
- `Papers.«arxiv-2510.05716».measurable_iterBackward_apply`

## Source correspondence

- `note_3.tex`, Section `\ref{sec:results}`, Equation (9)
  (line 127): `lipConstOn`.
- `note_3.tex`, Section `\ref{sec:results}`, Equation (10)
  (line 139): `iterBackward`.
- `note_3.tex`, Section `\ref{sec:proofs}`, lines 203–217 &
  242: `abs_lipConstOn_sub_le`, `lipConstOn_comp_le`, `lipConstOn_comp_sub_comp_le`.

-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_05716

/-! ### 1. Restricted Lipschitz constant `Λ(f)` on a subset `Y ⊆ B` -/

section LipConstOn

variable {B : Type*} [NormedAddCommGroup B]

/-- Minimal Lipschitz constant of `f : B → B` restricted to a subset `Y : Set B`:
`Λ(f) = sup { ‖f x - f y‖ / ‖x - y‖ | x ∈ Y, y ∈ Y, x ≠ y }`, which equals `0` when `Y` has at
most one point and equals the smallest `K ≥ 0` such that `LipschitzOnWith K f Y` when `f` is
Lipschitz on `Y`. -/
noncomputable def lipConstOn (Y : Set B) (f : B → B) : ℝ :=
  sSup ((fun p : B × B ↦ ‖f p.1 - f p.2‖ / ‖p.1 - p.2‖) ''
    {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2})

/-- Definitional unfolding of `lipConstOn`. -/
theorem lipConstOn_def (Y : Set B) (f : B → B) :
    lipConstOn Y f = sSup ((fun p : B × B ↦ ‖f p.1 - f p.2‖ / ‖p.1 - p.2‖) ''
      {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2}) :=
  rfl

private lemma bddAbove_lipQuotients {Y : Set B} {f : B → B} {K : ℝ≥0}
    (hf : LipschitzOnWith K f Y) :
    BddAbove ((fun p : B × B ↦ ‖f p.1 - f p.2‖ / ‖p.1 - p.2‖) ''
      {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2}) := by
  refine ⟨(K : ℝ), ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
  have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [div_le_iff₀ hdist_pos]
  simpa [dist_eq_norm] using hf.dist_le_mul x hx y hy

/-- If `LipschitzOnWith K f Y`, then `lipConstOn Y f ≤ K`. -/
theorem lipConstOn_le_of_lipschitzOnWith {Y : Set B} {f : B → B} {K : ℝ≥0}
    (hf : LipschitzOnWith K f Y) : lipConstOn Y f ≤ K := by
  let S := (fun p : B × B ↦ ‖f p.1 - f p.2‖ / ‖p.1 - p.2‖) ''
    {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2}
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [lipConstOn, S, hS]
  · refine csSup_le hS ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [div_le_iff₀ hdist_pos]
    simpa [dist_eq_norm] using hf.dist_le_mul x hx y hy

/-- `lipConstOn Y f` is always nonnegative. -/
theorem lipConstOn_nonneg (Y : Set B) (f : B → B) : 0 ≤ lipConstOn Y f := by
  let S := (fun p : B × B ↦ ‖f p.1 - f p.2‖ / ‖p.1 - p.2‖) ''
    {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2}
  rcases S.eq_empty_or_nonempty with hS | ⟨_, ⟨p, hp, rfl⟩⟩
  · simp [lipConstOn, S, hS]
  · by_cases hbdd : BddAbove S
    · exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans
        (le_csSup hbdd ⟨p, hp, rfl⟩)
    · simp [lipConstOn, S, Real.sSup_of_not_bddAbove hbdd]

/-- Fundamental Lipschitz bound on `Y`: `‖f x - f y‖ ≤ lipConstOn Y f * ‖x - y‖` for all
`x, y ∈ Y` whenever `f` is Lipschitz on `Y`. -/
theorem norm_sub_le_lipConstOn_mul {Y : Set B} {f : B → B}
    (hf : ∃ K : ℝ≥0, LipschitzOnWith K f Y) {x y : B} (hx : x ∈ Y) (hy : y ∈ Y) :
    ‖f x - f y‖ ≤ lipConstOn Y f * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := hf
  by_cases hxy : x = y
  · simp [hxy]
  · have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hmem : ‖f x - f y‖ / ‖x - y‖ ∈
        (fun p : B × B ↦ ‖f p.1 - f p.2‖ / ‖p.1 - p.2‖) ''
          {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2} :=
      ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩
    exact (div_le_iff₀ hdist_pos).mp (le_csSup (bddAbove_lipQuotients hK) hmem)

/-- Every map `f` that is Lipschitz on `Y` is `LipschitzOnWith (Real.toNNReal (lipConstOn Y f))`
on `Y`. -/
theorem lipschitzOnWith_lipConstOn {Y : Set B} {f : B → B}
    (hf : ∃ K : ℝ≥0, LipschitzOnWith K f Y) :
    LipschitzOnWith (Real.toNNReal (lipConstOn Y f)) f Y := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (lipConstOn_nonneg Y f), dist_eq_norm, dist_eq_norm]
  exact norm_sub_le_lipConstOn_mul hf hx hy

/-- Pointwise sum of two maps Lipschitz on `Y` is Lipschitz on `Y`. -/
theorem exists_lipschitzOnWith_add {Y : Set B} {f g : B → B}
    (hf : ∃ K : ℝ≥0, LipschitzOnWith K f Y) (hg : ∃ K : ℝ≥0, LipschitzOnWith K g Y) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ f x + g x) Y := by
  obtain ⟨Kf, hKf⟩ := hf
  obtain ⟨Kg, hKg⟩ := hg
  refine ⟨Kf + Kg, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simp only [dist_eq_norm, NNReal.coe_add, add_mul]
  calc ‖(f x + g x) - (f y + g y)‖
      = ‖(f x - f y) + (g x - g y)‖ := by congr 1; abel
    _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
    _ ≤ Kf * ‖x - y‖ + Kg * ‖x - y‖ :=
        add_le_add (by simpa [dist_eq_norm] using hKf.dist_le_mul x hx y hy)
          (by simpa [dist_eq_norm] using hKg.dist_le_mul x hx y hy)

/-- Pointwise difference of two maps Lipschitz on `Y` is Lipschitz on `Y`. -/
theorem exists_lipschitzOnWith_sub {Y : Set B} {f g : B → B}
    (hf : ∃ K : ℝ≥0, LipschitzOnWith K f Y) (hg : ∃ K : ℝ≥0, LipschitzOnWith K g Y) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ f x - g x) Y := by
  obtain ⟨Kf, hKf⟩ := hf
  obtain ⟨Kg, hKg⟩ := hg
  refine ⟨Kf + Kg, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simp only [dist_eq_norm, NNReal.coe_add, add_mul]
  calc ‖(f x - g x) - (f y - g y)‖
      = ‖(f x - f y) - (g x - g y)‖ := by congr 1; abel
    _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_sub_le _ _
    _ ≤ Kf * ‖x - y‖ + Kg * ‖x - y‖ :=
        add_le_add (by simpa [dist_eq_norm] using hKf.dist_le_mul x hx y hy)
          (by simpa [dist_eq_norm] using hKg.dist_le_mul x hx y hy)

/-- Subadditivity of `lipConstOn` under addition. -/
theorem lipConstOn_add_le {Y : Set B} {f g : B → B}
    (hf : ∃ K : ℝ≥0, LipschitzOnWith K f Y) (hg : ∃ K : ℝ≥0, LipschitzOnWith K g Y) :
    lipConstOn Y (fun x ↦ f x + g x) ≤ lipConstOn Y f + lipConstOn Y g := by
  let S := (fun p : B × B ↦ ‖(f p.1 + g p.1) - (f p.2 + g p.2)‖ / ‖p.1 - p.2‖) ''
    {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [lipConstOn_def]
    change sSup S ≤ _
    rw [hS, Real.sSup_empty]
    exact add_nonneg (lipConstOn_nonneg Y f) (lipConstOn_nonneg Y g)
  · refine csSup_le hS ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [div_le_iff₀ hdist_pos, add_mul]
    calc ‖(f x + g x) - (f y + g y)‖
        = ‖(f x - f y) + (g x - g y)‖ := by congr 1; abel
      _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
      _ ≤ lipConstOn Y f * ‖x - y‖ + lipConstOn Y g * ‖x - y‖ :=
          add_le_add (norm_sub_le_lipConstOn_mul hf hx hy) (norm_sub_le_lipConstOn_mul hg hx hy)

/-- Subadditivity of `lipConstOn` under subtraction. -/
theorem lipConstOn_sub_le {Y : Set B} {f g : B → B}
    (hf : ∃ K : ℝ≥0, LipschitzOnWith K f Y) (hg : ∃ K : ℝ≥0, LipschitzOnWith K g Y) :
    lipConstOn Y (fun x ↦ f x - g x) ≤ lipConstOn Y f + lipConstOn Y g := by
  let S := (fun p : B × B ↦ ‖(f p.1 - g p.1) - (f p.2 - g p.2)‖ / ‖p.1 - p.2‖) ''
    {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [lipConstOn_def]
    change sSup S ≤ _
    rw [hS, Real.sSup_empty]
    exact add_nonneg (lipConstOn_nonneg Y f) (lipConstOn_nonneg Y g)
  · refine csSup_le hS ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [div_le_iff₀ hdist_pos, add_mul]
    calc ‖(f x - g x) - (f y - g y)‖
        = ‖(f x - f y) - (g x - g y)‖ := by congr 1; abel
      _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_sub_le _ _
      _ ≤ lipConstOn Y f * ‖x - y‖ + lipConstOn Y g * ‖x - y‖ :=
          add_le_add (norm_sub_le_lipConstOn_mul hf hx hy) (norm_sub_le_lipConstOn_mul hg hx hy)

/-- Reverse triangle inequality for `lipConstOn`:
`|lipConstOn Y f - lipConstOn Y g| ≤ lipConstOn Y (f - g)`. -/
theorem abs_lipConstOn_sub_le {Y : Set B} {f g : B → B}
    (hf : ∃ K : ℝ≥0, LipschitzOnWith K f Y) (hg : ∃ K : ℝ≥0, LipschitzOnWith K g Y) :
    |lipConstOn Y f - lipConstOn Y g| ≤ lipConstOn Y (fun x ↦ f x - g x) := by
  have hfg := exists_lipschitzOnWith_sub hf hg
  have h1 : lipConstOn Y f ≤ lipConstOn Y (fun x ↦ f x - g x) + lipConstOn Y g := by
    have heq : f = fun x ↦ (f x - g x) + g x := funext fun x ↦ (sub_add_cancel _ _).symm
    conv_lhs => rw [heq]
    exact lipConstOn_add_le hfg hg
  have h2 : lipConstOn Y g ≤ lipConstOn Y (fun x ↦ f x - g x) + lipConstOn Y f := by
    have heq : g = fun x ↦ f x - (f x - g x) := funext fun x ↦ (sub_sub_cancel _ _).symm
    conv_lhs => rw [heq]
    rw [add_comm]
    exact lipConstOn_sub_le hf hfg
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Submultiplicativity of `lipConstOn` under composition when `MapsTo g Y Y`. -/
theorem lipConstOn_comp_le {Y : Set B} {f g : B → B} (hg_maps : MapsTo g Y Y)
    (hf : ∃ K : ℝ≥0, LipschitzOnWith K f Y) (hg : ∃ K : ℝ≥0, LipschitzOnWith K g Y) :
    lipConstOn Y (f ∘ g) ≤ lipConstOn Y f * lipConstOn Y g := by
  let S := (fun p : B × B ↦ ‖(f ∘ g) p.1 - (f ∘ g) p.2‖ / ‖p.1 - p.2‖) ''
    {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [lipConstOn_def]
    change sSup S ≤ _
    rw [hS, Real.sSup_empty]
    exact mul_nonneg (lipConstOn_nonneg Y f) (lipConstOn_nonneg Y g)
  · refine csSup_le hS ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [div_le_iff₀ hdist_pos, mul_assoc]
    calc ‖f (g x) - f (g y)‖
        ≤ lipConstOn Y f * ‖g x - g y‖ :=
          norm_sub_le_lipConstOn_mul hf (hg_maps hx) (hg_maps hy)
      _ ≤ lipConstOn Y f * (lipConstOn Y g * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_lipConstOn_mul hg hx hy) (lipConstOn_nonneg Y f)

/-- Submultiplicativity for differences of precomposed maps:
`lipConstOn Y (f₁ ∘ g - f₂ ∘ g) ≤ lipConstOn Y (f₁ - f₂) * lipConstOn Y g`. -/
theorem lipConstOn_comp_sub_comp_le {Y : Set B} {f₁ f₂ g : B → B} (hg_maps : MapsTo g Y Y)
    (hf₁ : ∃ K : ℝ≥0, LipschitzOnWith K f₁ Y) (hf₂ : ∃ K : ℝ≥0, LipschitzOnWith K f₂ Y)
    (hg : ∃ K : ℝ≥0, LipschitzOnWith K g Y) :
    lipConstOn Y (fun x ↦ f₁ (g x) - f₂ (g x)) ≤
      lipConstOn Y (fun x ↦ f₁ x - f₂ x) * lipConstOn Y g := by
  have hdiff := exists_lipschitzOnWith_sub hf₁ hf₂
  exact lipConstOn_comp_le hg_maps hdiff hg

/-- If `Y ⊆ B` is separable and `f : Ω → B → B` is measurable at each `y ∈ Y` and Lipschitz on `Y`
for every `ω`, then `ω ↦ lipConstOn Y (f ω)` is Borel measurable. -/
theorem measurable_lipConstOn {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} {f : Ω → B → B}
    (hmeas : ∀ x ∈ Y, Measurable (fun ω ↦ f ω x))
    (hlip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (f ω) Y) :
    Measurable (fun ω ↦ lipConstOn Y (f ω)) := by
  have : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense Y
  let D_B : Set B := Subtype.val '' D
  have hDB_count : D_B.Countable := hD_count.image Subtype.val
  have hDB_sub : D_B ⊆ Y := by
    rintro _ ⟨u, _, rfl⟩
    exact u.2
  let P : Set (B × B) := {p : B × B | p.1 ∈ D_B ∧ p.2 ∈ D_B ∧ p.1 ≠ p.2}
  have hP_sub : P ⊆ D_B ×ˢ D_B := fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hP_count : P.Countable := (hDB_count.prod hDB_count).mono hP_sub
  have : Countable P := hP_count.to_subtype
  let q : P → Ω → ℝ := fun p ω ↦ ‖f ω p.1.1 - f ω p.1.2‖ / ‖p.1.1 - p.1.2‖
  have hq_meas : ∀ p : P, Measurable (q p) := by
    intro p
    have hp1 : p.1.1 ∈ Y := hDB_sub p.2.1
    have hp2 : p.1.2 ∈ Y := hDB_sub p.2.2.1
    exact ((hmeas p.1.1 hp1).sub (hmeas p.1.2 hp2)).norm.div measurable_const
  by_cases hP_empty : IsEmpty P
  · have hY_subsingleton : Y.Subsingleton := by
      intro x hx y hy
      by_contra hxy
      obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hxy
      have hU' : IsOpen (Subtype.val ⁻¹' U : Set Y) := hU.preimage continuous_subtype_val
      have hV' : IsOpen (Subtype.val ⁻¹' V : Set Y) := hV.preimage continuous_subtype_val
      obtain ⟨u, huU, huD⟩ := hD_dense.inter_open_nonempty _ hU' ⟨⟨x, hx⟩, hxU⟩
      obtain ⟨v, hvV, hvD⟩ := hD_dense.inter_open_nonempty _ hV' ⟨⟨y, hy⟩, hyV⟩
      have huv_ne : (u : B) ≠ (v : B) := fun h ↦ by
        have hvU : (v : B) ∈ U := h ▸ huU
        exact Set.disjoint_left.mp hdisj hvU hvV
      exact hP_empty.false ⟨((u : B), (v : B)),
        ⟨⟨u, huD, rfl⟩, ⟨v, hvD, rfl⟩, huv_ne⟩⟩
    have hzero : (fun ω ↦ lipConstOn Y (f ω)) = fun _ ↦ (0 : ℝ) := by
      ext ω
      have hempty : {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx hy hne
        exact hne (hY_subsingleton hx hy)
      simp [lipConstOn_def, hempty]
    rw [hzero]
    exact measurable_const
  · have : Nonempty P := not_isEmpty_iff.mp hP_empty
    have heq : (fun ω ↦ lipConstOn Y (f ω)) = fun ω ↦ ⨆ p : P, q p ω := by
      ext ω
      obtain ⟨K, hK⟩ := hlip ω
      have hbdd_P : BddAbove (range fun p : P ↦ q p ω) := by
        refine ⟨(K : ℝ), ?_⟩
        rintro _ ⟨p, rfl⟩
        have hp1 : p.1.1 ∈ Y := hDB_sub p.2.1
        have hp2 : p.1.2 ∈ Y := hDB_sub p.2.2.1
        have hdist_pos : 0 < ‖p.1.1 - p.1.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr p.2.2.2)
        rw [div_le_iff₀ hdist_pos]
        simpa [dist_eq_norm] using hK.dist_le_mul p.1.1 hp1 p.1.2 hp2
      apply le_antisymm
      · let S := (fun p : B × B ↦ ‖f ω p.1 - f ω p.2‖ / ‖p.1 - p.2‖) ''
          {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2}
        rcases S.eq_empty_or_nonempty with hS | hS
        · rw [lipConstOn_def]
          change sSup S ≤ _
          rw [hS, Real.sSup_empty]
          obtain ⟨p₀⟩ := ‹Nonempty P›
          exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_ciSup hbdd_P p₀)
        · refine csSup_le hS ?_
          rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
          have hcont_f : ContinuousOn (f ω) Y := hK.continuousOn
          have hux : ∃ u : ℕ → Y, (∀ n, u n ∈ D) ∧ Tendsto u atTop (𝓝 ⟨x, hx⟩) :=
            mem_closure_iff_seq_limit.mp (hD_dense ⟨x, hx⟩)
          have huy : ∃ v : ℕ → Y, (∀ n, v n ∈ D) ∧ Tendsto v atTop (𝓝 ⟨y, hy⟩) :=
            mem_closure_iff_seq_limit.mp (hD_dense ⟨y, hy⟩)
          obtain ⟨u, huD, hu_tend⟩ := hux
          obtain ⟨v, hvD, hv_tend⟩ := huy
          have hu_val : Tendsto (fun n ↦ (u n : B)) atTop (𝓝 x) :=
            continuous_subtype_val.continuousAt.tendsto.comp hu_tend
          have hv_val : Tendsto (fun n ↦ (v n : B)) atTop (𝓝 y) :=
            continuous_subtype_val.continuousAt.tendsto.comp hv_tend
          have hfu : Tendsto (fun n ↦ f ω (u n : B)) atTop (𝓝 (f ω x)) :=
            (hcont_f.continuousWithinAt hx).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_val
                (Eventually.of_forall fun n ↦ (u n).2))
          have hfv : Tendsto (fun n ↦ f ω (v n : B)) atTop (𝓝 (f ω y)) :=
            (hcont_f.continuousWithinAt hy).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_val
                (Eventually.of_forall fun n ↦ (v n).2))
          have hden_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
          have hquot_tend :
              Tendsto (fun n ↦ ‖f ω (u n : B) - f ω (v n : B)‖ / ‖(u n : B) - (v n : B)‖)
                atTop (𝓝 (‖f ω x - f ω y‖ / ‖x - y‖)) :=
            ((hfu.sub hfv).norm).div ((hu_val.sub hv_val).norm) hden_ne
          refine le_of_tendsto' hquot_tend fun n ↦ ?_
          by_cases hne_n : (u n : B) = (v n : B)
          · simp only [hne_n, sub_self, norm_zero, zero_div]
            obtain ⟨p₀⟩ := ‹Nonempty P›
            exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_ciSup hbdd_P p₀)
          · let p_n : P := ⟨((u n : B), (v n : B)),
              ⟨⟨u n, huD n, rfl⟩, ⟨v n, hvD n, rfl⟩, hne_n⟩⟩
            exact le_ciSup hbdd_P p_n
      · refine ciSup_le fun p ↦ ?_
        have hp1 : p.1.1 ∈ Y := hDB_sub p.2.1
        have hp2 : p.1.2 ∈ Y := hDB_sub p.2.2.1
        have hmem : q p ω ∈ (fun p : B × B ↦ ‖f ω p.1 - f ω p.2‖ / ‖p.1 - p.2‖) ''
            {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2} :=
          ⟨p.1, ⟨hp1, hp2, p.2.2.2⟩, rfl⟩
        exact le_csSup (bddAbove_lipQuotients hK) hmem
    rw [heq]
    exact Measurable.iSup hq_meas

end LipConstOn

/-! ### 2. Backward iterated compositions `Φ_t^{(n)}` -/

section IterBackward

/-- Backward iterated composition `Φ_t^{(n)} = Φ_t ∘ Φ_{t-1} ∘ ⋯ ∘ Φ_{t-n+1}` for `n : ℕ` and
`t : ℤ`, with `iterBackward Φ 0 t = id` and
`iterBackward Φ (n + 1) t = Φ t ∘ iterBackward Φ n (t - 1)`. -/
def iterBackward {B : Type*} (Φ : ℤ → B → B) : ℕ → ℤ → B → B
  | 0, _ => id
  | n + 1, t => Φ t ∘ iterBackward Φ n (t - 1)

@[simp]
theorem iterBackward_zero {B : Type*} (Φ : ℤ → B → B) (t : ℤ) : iterBackward Φ 0 t = id :=
  rfl

@[simp]
theorem iterBackward_succ {B : Type*} (Φ : ℤ → B → B) (n : ℕ) (t : ℤ) :
    iterBackward Φ (n + 1) t = Φ t ∘ iterBackward Φ n (t - 1) :=
  rfl

@[simp]
theorem iterBackward_one {B : Type*} (Φ : ℤ → B → B) (t : ℤ) : iterBackward Φ 1 t = Φ t :=
  rfl

/-- Splitting identity `Φ_t^{(a + b)} = Φ_t^{(a)} ∘ Φ_{t - a}^{(b)}`. -/
theorem iterBackward_add {B : Type*} (Φ : ℤ → B → B) (a b : ℕ) (t : ℤ) :
    iterBackward Φ (a + b) t = iterBackward Φ a t ∘ iterBackward Φ b (t - a) := by
  induction a generalizing t with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, iterBackward_succ, iterBackward_succ, ih (t - 1)]
    have hsub : t - 1 - (a : ℤ) = t - ((a + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hsub, Function.comp_assoc]

/-- Right-associative step `Φ_t^{(n + 1)} = Φ_t^{(n)} ∘ Φ_{t - n}`. -/
theorem iterBackward_succ_right {B : Type*} (Φ : ℤ → B → B) (n : ℕ) (t : ℤ) :
    iterBackward Φ (n + 1) t = iterBackward Φ n t ∘ Φ (t - n) := by
  simpa using iterBackward_add Φ n 1 t

/-- If every `Φ s` maps `Y` into `Y`, then `iterBackward Φ n t` maps `Y` into `Y`. -/
theorem iterBackward_mapsTo {B : Type*} {Φ : ℤ → B → B} {Y : Set B}
    (hmaps : ∀ s : ℤ, MapsTo (Φ s) Y Y) (n : ℕ) (t : ℤ) :
    MapsTo (iterBackward Φ n t) Y Y := by
  induction n generalizing t with
  | zero => exact mapsTo_id Y
  | succ n ih => exact (hmaps t).comp (ih (t - 1))

variable {B : Type*} [NormedAddCommGroup B]

/-- If every `Φ s` maps `Y` into `Y` and is Lipschitz on `Y`, then `iterBackward Φ n t` is
Lipschitz on `Y`. -/
theorem iterBackward_exists_lipschitzOnWith {Φ : ℤ → B → B} {Y : Set B}
    (hmaps : ∀ s : ℤ, MapsTo (Φ s) Y Y)
    (hlip : ∀ s : ℤ, ∃ K : ℝ≥0, LipschitzOnWith K (Φ s) Y) (n : ℕ) (t : ℤ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (iterBackward Φ n t) Y := by
  induction n generalizing t with
  | zero => exact ⟨1, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨K₁, hK₁⟩ := hlip t
    obtain ⟨K₂, hK₂⟩ := ih (t - 1)
    exact ⟨K₁ * K₂, hK₁.comp hK₂ (iterBackward_mapsTo hmaps n (t - 1))⟩

/-- Submultiplicative bound `Λ(Φ_t^{(n)}) ≤ ∏_{i ∈ range n} Λ(Φ_{t - i})`. -/
theorem lipConstOn_iterBackward_le_prod {Φ : ℤ → B → B} {Y : Set B}
    (hmaps : ∀ s : ℤ, MapsTo (Φ s) Y Y)
    (hlip : ∀ s : ℤ, ∃ K : ℝ≥0, LipschitzOnWith K (Φ s) Y) (n : ℕ) (t : ℤ) :
    lipConstOn Y (iterBackward Φ n t) ≤ ∏ i ∈ Finset.range n, lipConstOn Y (Φ (t - i)) := by
  induction n generalizing t with
  | zero =>
    simp only [iterBackward_zero, Finset.range_zero, Finset.prod_empty]
    exact (lipConstOn_le_of_lipschitzOnWith (K := 1)
      (LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp)).trans_eq (by simp)
  | succ n ih =>
    rw [iterBackward_succ, Finset.prod_range_succ']
    have hcomp := lipConstOn_comp_le (iterBackward_mapsTo hmaps n (t - 1))
      (hlip t) (iterBackward_exists_lipschitzOnWith hmaps hlip n (t - 1))
    have hih := ih (t - 1)
    have hprod : ∏ i ∈ Finset.range n, lipConstOn Y (Φ (t - 1 - i)) =
        ∏ i ∈ Finset.range n, lipConstOn Y (Φ (t - ((i + 1 : ℕ) : ℤ))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 2
      push_cast
      ring
    rw [hprod] at hih
    calc lipConstOn Y (Φ t ∘ iterBackward Φ n (t - 1))
        ≤ lipConstOn Y (Φ t) * lipConstOn Y (iterBackward Φ n (t - 1)) := hcomp
      _ ≤ lipConstOn Y (Φ t) * ∏ i ∈ Finset.range n, lipConstOn Y (Φ (t - ((i + 1 : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_left hih (lipConstOn_nonneg Y (Φ t))
      _ = (∏ i ∈ Finset.range n, lipConstOn Y (Φ (t - ((i + 1 : ℕ) : ℤ)))) *
            lipConstOn Y (Φ (t - (0 : ℕ))) := by
          simp [mul_comm]

/-- Carathéodory measurability on a separable subset `Y ⊆ B`: if `f : Ω → B → B` is measurable at
each point of `Y` and continuous on `Y` for every `ω`, and `g : Ω → B` is measurable and takes
values in `Y`, then `ω ↦ f ω (g ω)` is Borel measurable. -/
theorem measurable_caratheodory_on {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} {f : Ω → B → B}
    (hmeas : ∀ x ∈ Y, Measurable (fun ω ↦ f ω x))
    (hcont : ∀ ω, ContinuousOn (f ω) Y)
    {g : Ω → B} (hg_meas : Measurable g) (hg_mem : ∀ ω, g ω ∈ Y) :
    Measurable (fun ω ↦ f ω (g ω)) := by
  classical
  have : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense Y
  by_cases hΩ_empty : IsEmpty Ω
  · exact measurable_of_empty _
  · have : Nonempty Ω := not_isEmpty_iff.mp hΩ_empty
    have hD_ne : D.Nonempty := by
      have : Nonempty Y := ⟨⟨g (Classical.arbitrary Ω), hg_mem _⟩⟩
      exact hD_dense.nonempty
    obtain ⟨d, hd_surj⟩ := hD_count.exists_eq_range hD_ne
    let u : ℕ → B := fun m ↦ (d m).1
    have hu_mem : ∀ m, u m ∈ Y := fun m ↦ (d m).2
    have hu_dense : ∀ (ω : Ω) (k : ℕ), ∃ m : ℕ, dist (g ω) (u m) < 1 / ((k : ℝ) + 1) := by
      intro ω k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hmem : (⟨g ω, hg_mem ω⟩ : Y) ∈ closure D := hD_dense ⟨g ω, hg_mem ω⟩
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨v, hvD, hvdist⟩ := hmem (1 / ((k : ℝ) + 1)) hpos
      rw [hd_surj] at hvD
      obtain ⟨m, rfl⟩ := hvD
      exact ⟨m, hvdist⟩
    let idx : ℕ → Ω → ℕ := fun k ω ↦ Nat.find (hu_dense ω k)
    have hidx_meas : ∀ k : ℕ, Measurable (idx k) := by
      intro k
      have hpre : ∀ m : ℕ, MeasurableSet (idx k ⁻¹' {m}) := by
        intro m
        have hset : idx k ⁻¹' {m} =
            {ω : Ω | dist (g ω) (u m) < 1 / ((k : ℝ) + 1)} \
              ⋃ j < m, {ω : Ω | dist (g ω) (u j) < 1 / ((k : ℝ) + 1)} := by
          ext ω
          simp only [idx, mem_preimage, mem_singleton_iff, Nat.find_eq_iff, Set.mem_sdiff,
            Set.mem_ofPred_eq, mem_iUnion, exists_prop, not_exists, not_and]
        rw [hset]
        refine MeasurableSet.diff ?_ (MeasurableSet.biUnion (to_countable _) fun j _ ↦ ?_)
        · exact measurableSet_lt (hg_meas.dist measurable_const) measurable_const
        · exact measurableSet_lt (hg_meas.dist measurable_const) measurable_const
      intro S _
      rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
      exact MeasurableSet.biUnion (to_countable S) fun m _ ↦ hpre m
    let approx : ℕ → Ω → B := fun k ω ↦ f ω (u (idx k ω))
    have happrox_meas : ∀ k : ℕ, Measurable (approx k) := by
      intro k
      have hjoint : Measurable (Function.uncurry (fun (m : ℕ) (ω : Ω) ↦ f ω (u m))) :=
        measurable_from_prod_countable_right fun (m : ℕ) ↦ hmeas (u m) (hu_mem m)
      exact hjoint.comp ((hidx_meas k).prodMk measurable_id)
    refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    have hu_tend : Tendsto (fun k ↦ u (idx k ω)) atTop (𝓝 (g ω)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      refine ⟨K, fun k hk ↦ ?_⟩
      have h1 : dist (u (idx k ω)) (g ω) < 1 / ((k : ℝ) + 1) := by
        rw [dist_comm]
        exact Nat.find_spec (hu_dense ω k)
      have h2 : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hK_lt : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
        have hKk : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        nlinarith
      exact lt_trans h1 h2
    exact (hcont ω (g ω) (hg_mem ω)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Eventually.of_forall fun k ↦ hu_mem (idx k ω)))

/-- Measurability of `ω ↦ iterBackward (fun s ↦ Φ s ω) n t x` for all `x ∈ Y`. -/
theorem measurable_iterBackward_apply {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
    {Φ : ℤ → Ω → B → B} {Y : Set B}
    (hmaps : ∀ s ω, MapsTo (Φ s ω) Y Y)
    (hmeas : ∀ s : ℤ, ∀ x ∈ Y, Measurable (fun ω ↦ Φ s ω x))
    (hlip : ∀ s ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ s ω) Y)
    (n : ℕ) (t : ℤ) {x : B} (hx : x ∈ Y) :
    Measurable (fun ω ↦ iterBackward (fun s ↦ Φ s ω) n t x) := by
  induction n generalizing t with
  | zero => exact measurable_const
  | succ n ih =>
    simpa [iterBackward_succ] using measurable_caratheodory_on (hmeas t)
      (fun ω ↦ (hlip t ω).choose_spec.continuousOn) (ih (t - 1))
      (fun ω ↦ iterBackward_mapsTo (fun s ↦ hmaps s ω) n (t - 1) hx)

end IterBackward

end Papers.arxiv_2510_05716
