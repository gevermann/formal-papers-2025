module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: G. V. R. Babu and Alemayehu G. Negash
(G. N. Alemayehu), "A Common Fixed Point Theorem For Weakly Compatible Mappings Satisfying
Property (E. A)", arXiv:2508.00839 (v1), https://arxiv.org/abs/2508.00839 (Applied Mathematics
E-Notes, 10 (2010), 167-174). Original paper copyright (c) 2010, 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.PropertyEA

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compatibility, Weak Compatibility, and Property (E.A) Examples and Independence

Formalization in Lean 4 with standard axioms of the compatibility hierarchy, examples, and
counterexamples from Section 1 of G. V. R. Babu and Alemayehu G. Negash (G. N. Alemayehu),
*A Common Fixed Point Theorem For Weakly Compatible Mappings Satisfying Property (E. A)*
(`arXiv:2508.00839v1`, Section 1: Definition 1.1, Remark 1.2, Example 1.3, Remark 1.4):

1. **Piecewise pair on `[0, 1)`**: the self-maps `halfOpenCompatF` and `halfOpenCompatT` on
   `Set.Ico (0 : ℝ) 1`, their invariant compositions both equal identically to `2 / 3`,
   convergence of any common sequence limit `(f (u_n), T (u_n)) → (z, z)` to `2 / 3`, Jungck
   compatibility, non-noncompatibility, and property (E.A).
2. **Noncompatibility vs. property (E.A)**: every noncompatible pair satisfies property (E.A), while
   the converse fails as witnessed on `Set.Ico (0 : ℝ) 1`.
3. **Mutual independence of weak compatibility and property (E.A)**: the affine pair
   `(1 - x, 1 + x)` on `ℝ` satisfies property (E.A) without weak compatibility, whereas the shift
   pair `(x, x + 1)` on `ℝ` is vacuously weakly compatible without property (E.A).
4. **Compatibility vs. weak compatibility**: every compatible pair on a metric space is weakly
   compatible, while the converse fails as witnessed by the piecewise pair
   `(stepWeakCompatF, stepWeakCompatT)` on `ℝ` along `u_n = 1 / (n + 1)`.

## Main declarations

- `halfOpenCompatF`, `halfOpenCompatT`, `coe_halfOpenCompatF_apply`,
  `coe_halfOpenCompatT_apply`: piecewise self-maps on `Set.Ico (0 : ℝ) 1`.
- `two_thirds_sub_coe_halfOpenCompatF_eq`, `halfOpenCompatT_halfOpenCompatF_eq`,
  `halfOpenCompatF_halfOpenCompatT_eq`: algebraic and compositional identities on `[0, 1)`.
- `eq_two_thirds_and_tendsto_of_tendsto_halfOpenCompat`: convergence of any common limit in
  `[0, 1)` to `2 / 3` and of `d(T(f(u_n)), f(T(u_n)))` to `0`.
- `metricCompatible_halfOpenCompat`, `not_isNoncompatiblePair_halfOpenCompat`,
  `hasPropertyEA_halfOpenCompat`: compatibility and property (E.A) on `[0, 1)`.
- `not_forall_isNoncompatiblePair_of_hasPropertyEA`,
  `noncompatible_imp_hasPropertyEA_and_not_converse`: strictness of noncompatibility
  relative to property (E.A).
- `affineNonWeakCompatF`, `affineNonWeakCompatT`,
  `hasPropertyEA_affineNonWeakCompat`, `not_weaklyCompatible_affineNonWeakCompat`:
  property (E.A) without weak compatibility on `ℝ`.
- `shiftWeakCompatF`, `shiftWeakCompatT`,
  `weaklyCompatible_shiftWeakCompat`, `not_hasPropertyEA_shiftWeakCompat`:
  weak compatibility without property (E.A) on `ℝ`.
- `exists_hasPropertyEA_not_weaklyCompatible_and_conversely`: mutual independence of
  property (E.A) and weak compatibility.
- `stepWeakCompatF`, `stepWeakCompatT`,
  `weaklyCompatible_stepWeakCompat`, `not_metricCompatible_stepWeakCompat`,
  `metricCompatible_imp_weaklyCompatible_and_not_converse`: strictness of compatibility
  relative to weak compatibility.

## Source correspondence

- `arXiv:2508.00839v1`, Section 1 (`AMEN__090818__Final_version.tex`, lines 43–105):
  - Definition 1.1 (`lines 48–63`): `Function.MetricCompatible`, `Metric.IsNoncompatiblePair`,
    `Topology.HasPropertyEA`, `Function.WeaklyCompatible` (imported from
    `PaperLib.Topology.FixedPoint.PropertyEA`).
  - Remark 1.2 (`lines 68–70`): `not_forall_isNoncompatiblePair_of_hasPropertyEA`,
    `noncompatible_imp_hasPropertyEA_and_not_converse`.
  - Example 1.3 (`lines 75–97`): `halfOpenCompatF`, `halfOpenCompatT`,
    `two_thirds_sub_coe_halfOpenCompatF_eq`, `halfOpenCompatT_halfOpenCompatF_eq`,
    `halfOpenCompatF_halfOpenCompatT_eq`,
    `eq_two_thirds_and_tendsto_of_tendsto_halfOpenCompat`,
    `metricCompatible_halfOpenCompat`, `not_isNoncompatiblePair_halfOpenCompat`,
    `hasPropertyEA_halfOpenCompat`.
  - Remark 1.4(i) (`lines 100–101`): `affineNonWeakCompatF`, `affineNonWeakCompatT`,
    `hasPropertyEA_affineNonWeakCompat`, `not_weaklyCompatible_affineNonWeakCompat`,
    `shiftWeakCompatF`, `shiftWeakCompatT`,
    `weaklyCompatible_shiftWeakCompat`, `not_hasPropertyEA_shiftWeakCompat`,
    `exists_hasPropertyEA_not_weaklyCompatible_and_conversely`.
  - Remark 1.4(ii) (`lines 102–103`): `stepWeakCompatF`, `stepWeakCompatT`,
    `weaklyCompatible_stepWeakCompat`, `not_metricCompatible_stepWeakCompat`,
    `metricCompatible_imp_weaklyCompatible_and_not_converse`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2508_00839

open Filter Metric

/-! ### 1. Piecewise Compatible Pair on `[0, 1)` -/

section HalfOpenCompat

/-- Membership in `[0, 1)` for the piecewise value of `halfOpenCompatF`. -/
theorem halfOpenCompatF_mem {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (if x < 2 / 3 then (2 / 3 : ℝ) else 1 - (1 / 2 : ℝ) * x) ∈ Set.Ico (0 : ℝ) 1 := by
  by_cases hlt : x < 2 / 3
  · simp only [hlt, ↓reduceIte]
    exact ⟨by norm_num, by norm_num⟩
  · simp only [hlt, ↓reduceIte]
    have hxge : 2 / 3 ≤ x := le_of_not_gt hlt
    have hxlt : x < 1 := hx.2
    exact ⟨by linarith, by linarith⟩

/-- Membership in `[0, 1)` for the piecewise value of `halfOpenCompatT`. -/
theorem halfOpenCompatT_mem {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (if x < 2 / 3 then (2 / 3 : ℝ) else (4 / 3 : ℝ) - x) ∈ Set.Ico (0 : ℝ) 1 := by
  by_cases hlt : x < 2 / 3
  · simp only [hlt, ↓reduceIte]
    exact ⟨by norm_num, by norm_num⟩
  · simp only [hlt, ↓reduceIte]
    have hxge : 2 / 3 ≤ x := le_of_not_gt hlt
    have hxlt : x < 1 := hx.2
    exact ⟨by linarith, by linarith⟩

/-- Piecewise self-map on `[0, 1)` sending $x < 2/3$ to $2/3$ and $x \ge 2/3$ to
$1 - \frac{1}{2} x$. -/
noncomputable def halfOpenCompatF (x : Set.Ico (0 : ℝ) 1) : Set.Ico (0 : ℝ) 1 :=
  ⟨if (x : ℝ) < 2 / 3 then (2 / 3 : ℝ) else 1 - (1 / 2 : ℝ) * (x : ℝ),
    halfOpenCompatF_mem x.2⟩

/-- Explicit unfolding identity for `halfOpenCompatF`. -/
lemma halfOpenCompatF_def (x : Set.Ico (0 : ℝ) 1) :
    halfOpenCompatF x =
      ⟨if (x : ℝ) < 2 / 3 then (2 / 3 : ℝ) else 1 - (1 / 2 : ℝ) * (x : ℝ),
        halfOpenCompatF_mem x.2⟩ := rfl

/-- Underlying real value of `halfOpenCompatF x`. -/
@[simp, grind =]
theorem coe_halfOpenCompatF_apply (x : Set.Ico (0 : ℝ) 1) :
    (halfOpenCompatF x : ℝ) =
      if (x : ℝ) < 2 / 3 then (2 / 3 : ℝ) else 1 - (1 / 2 : ℝ) * (x : ℝ) := rfl

/-- On $[0, 2/3)$, `halfOpenCompatF` takes the constant value $2/3$. -/
theorem coe_halfOpenCompatF_of_lt {x : Set.Ico (0 : ℝ) 1} (hx : (x : ℝ) < 2 / 3) :
    (halfOpenCompatF x : ℝ) = 2 / 3 := by
  simp [hx]

/-- On $[2/3, 1)$, `halfOpenCompatF` takes the value $1 - \frac{1}{2} x$. -/
theorem coe_halfOpenCompatF_of_le {x : Set.Ico (0 : ℝ) 1} (hx : 2 / 3 ≤ (x : ℝ)) :
    (halfOpenCompatF x : ℝ) = 1 - (1 / 2 : ℝ) * (x : ℝ) := by
  simp [not_lt_of_ge hx]

/-- Piecewise self-map on `[0, 1)` sending $x < 2/3$ to $2/3$ and $x \ge 2/3$ to
$\frac{4}{3} - x$. -/
noncomputable def halfOpenCompatT (x : Set.Ico (0 : ℝ) 1) : Set.Ico (0 : ℝ) 1 :=
  ⟨if (x : ℝ) < 2 / 3 then (2 / 3 : ℝ) else (4 / 3 : ℝ) - (x : ℝ),
    halfOpenCompatT_mem x.2⟩

/-- Explicit unfolding identity for `halfOpenCompatT`. -/
lemma halfOpenCompatT_def (x : Set.Ico (0 : ℝ) 1) :
    halfOpenCompatT x =
      ⟨if (x : ℝ) < 2 / 3 then (2 / 3 : ℝ) else (4 / 3 : ℝ) - (x : ℝ),
        halfOpenCompatT_mem x.2⟩ := rfl

/-- Underlying real value of `halfOpenCompatT x`. -/
@[simp, grind =]
theorem coe_halfOpenCompatT_apply (x : Set.Ico (0 : ℝ) 1) :
    (halfOpenCompatT x : ℝ) =
      if (x : ℝ) < 2 / 3 then (2 / 3 : ℝ) else (4 / 3 : ℝ) - (x : ℝ) := rfl

/-- On $[0, 2/3)$, `halfOpenCompatT` takes the constant value $2/3$. -/
theorem coe_halfOpenCompatT_of_lt {x : Set.Ico (0 : ℝ) 1} (hx : (x : ℝ) < 2 / 3) :
    (halfOpenCompatT x : ℝ) = 2 / 3 := by
  simp [hx]

/-- On $[2/3, 1)$, `halfOpenCompatT` takes the value $\frac{4}{3} - x$. -/
theorem coe_halfOpenCompatT_of_le {x : Set.Ico (0 : ℝ) 1} (hx : 2 / 3 ≤ (x : ℝ)) :
    (halfOpenCompatT x : ℝ) = (4 / 3 : ℝ) - (x : ℝ) := by
  simp [not_lt_of_ge hx]

/-- Pointwise algebraic relation $\frac{2}{3} - f(x) = f(x) - T(x)$ on `[0, 1)`. -/
theorem two_thirds_sub_coe_halfOpenCompatF_eq (x : Set.Ico (0 : ℝ) 1) :
    (2 / 3 : ℝ) - (halfOpenCompatF x : ℝ) =
      (halfOpenCompatF x : ℝ) - (halfOpenCompatT x : ℝ) := by
  by_cases hlt : (x : ℝ) < 2 / 3
  · simp [hlt]
  · simp only [coe_halfOpenCompatF_apply, coe_halfOpenCompatT_apply, hlt, ↓reduceIte]
    ring

/-- The composite `T ∘ f` on `[0, 1)` is identically equal to $2/3$. -/
theorem halfOpenCompatT_halfOpenCompatF_eq (x : Set.Ico (0 : ℝ) 1) :
    halfOpenCompatT (halfOpenCompatF x) = ⟨2 / 3, by norm_num⟩ := by
  apply Subtype.ext
  by_cases hlt : (x : ℝ) < 2 / 3
  · rw [coe_halfOpenCompatT_apply, coe_halfOpenCompatF_of_lt hlt]
    norm_num
  · have hxge : 2 / 3 ≤ (x : ℝ) := le_of_not_gt hlt
    have hfx_le : (halfOpenCompatF x : ℝ) ≤ 2 / 3 := by
      rw [coe_halfOpenCompatF_of_le hxge]
      linarith
    rcases lt_or_eq_of_le hfx_le with hfx_lt | hfx_eq
    · rw [coe_halfOpenCompatT_of_lt hfx_lt]
    · rw [coe_halfOpenCompatT_of_le (le_of_eq hfx_eq.symm), hfx_eq]
      norm_num

/-- The composite `f ∘ T` on `[0, 1)` is identically equal to $2/3$. -/
theorem halfOpenCompatF_halfOpenCompatT_eq (x : Set.Ico (0 : ℝ) 1) :
    halfOpenCompatF (halfOpenCompatT x) = ⟨2 / 3, by norm_num⟩ := by
  apply Subtype.ext
  by_cases hlt : (x : ℝ) < 2 / 3
  · rw [coe_halfOpenCompatF_apply, coe_halfOpenCompatT_of_lt hlt]
    norm_num
  · have hxge : 2 / 3 ≤ (x : ℝ) := le_of_not_gt hlt
    have hTx_le : (halfOpenCompatT x : ℝ) ≤ 2 / 3 := by
      rw [coe_halfOpenCompatT_of_le hxge]
      linarith
    rcases lt_or_eq_of_le hTx_le with hTx_lt | hTx_eq
    · rw [coe_halfOpenCompatF_of_lt hTx_lt]
    · rw [coe_halfOpenCompatF_of_le (le_of_eq hTx_eq.symm), hTx_eq]
      norm_num

/-- Whenever $f(u_n) \to z$ and $T(u_n) \to z$ in `[0, 1)`, necessarily $z = 2/3$, both
composed sequences $T(f(u_n))$ and $f(T(u_n))$ converge to $2/3$, and their mutual distance
converges to $0$. -/
theorem eq_two_thirds_and_tendsto_of_tendsto_halfOpenCompat
    (u : ℕ → Set.Ico (0 : ℝ) 1) (z : Set.Ico (0 : ℝ) 1)
    (hf : Tendsto (fun n ↦ halfOpenCompatF (u n)) atTop (nhds z))
    (hT : Tendsto (fun n ↦ halfOpenCompatT (u n)) atTop (nhds z)) :
    z = ⟨2 / 3, by norm_num⟩ ∧
      Tendsto (fun n ↦ halfOpenCompatT (halfOpenCompatF (u n))) atTop
        (nhds ⟨2 / 3, by norm_num⟩) ∧
      Tendsto (fun n ↦ halfOpenCompatF (halfOpenCompatT (u n))) atTop
        (nhds ⟨2 / 3, by norm_num⟩) ∧
      Tendsto
        (fun n ↦ dist (halfOpenCompatT (halfOpenCompatF (u n)))
          (halfOpenCompatF (halfOpenCompatT (u n))))
        atTop (nhds 0) := by
  have hf_val : Tendsto (fun n ↦ (halfOpenCompatF (u n) : ℝ)) atTop (nhds (z : ℝ)) :=
    (continuous_subtype_val.tendsto z).comp hf
  have hT_val : Tendsto (fun n ↦ (halfOpenCompatT (u n) : ℝ)) atTop (nhds (z : ℝ)) :=
    (continuous_subtype_val.tendsto z).comp hT
  have hsub :
      Tendsto (fun n ↦ (2 / 3 : ℝ) - (halfOpenCompatF (u n) : ℝ)) atTop
        (nhds ((2 / 3 : ℝ) - (z : ℝ))) :=
    tendsto_const_nhds.sub hf_val
  have hdiff :
      Tendsto (fun n ↦ (halfOpenCompatF (u n) : ℝ) - (halfOpenCompatT (u n) : ℝ)) atTop
        (nhds ((z : ℝ) - (z : ℝ))) :=
    hf_val.sub hT_val
  have hsub_eq :
      (fun n ↦ (2 / 3 : ℝ) - (halfOpenCompatF (u n) : ℝ)) =
        (fun n ↦ (halfOpenCompatF (u n) : ℝ) - (halfOpenCompatT (u n) : ℝ)) :=
    funext fun n ↦ two_thirds_sub_coe_halfOpenCompatF_eq (u n)
  rw [hsub_eq] at hsub
  have hz_eq : (z : ℝ) - (z : ℝ) = (2 / 3 : ℝ) - (z : ℝ) :=
    tendsto_nhds_unique hdiff hsub
  have hz_val : (z : ℝ) = 2 / 3 := by linarith
  have hz : z = ⟨2 / 3, by norm_num⟩ := Subtype.ext hz_val
  have hTf_eq :
      (fun n ↦ halfOpenCompatT (halfOpenCompatF (u n))) =
        fun _ ↦ (⟨2 / 3, by norm_num⟩ : Set.Ico (0 : ℝ) 1) :=
    funext fun n ↦ halfOpenCompatT_halfOpenCompatF_eq (u n)
  have hfT_eq :
      (fun n ↦ halfOpenCompatF (halfOpenCompatT (u n))) =
        fun _ ↦ (⟨2 / 3, by norm_num⟩ : Set.Ico (0 : ℝ) 1) :=
    funext fun n ↦ halfOpenCompatF_halfOpenCompatT_eq (u n)
  have hdist_eq :
      (fun n ↦ dist (halfOpenCompatT (halfOpenCompatF (u n)))
        (halfOpenCompatF (halfOpenCompatT (u n)))) = fun _ ↦ (0 : ℝ) :=
    funext fun n ↦ by
      rw [halfOpenCompatT_halfOpenCompatF_eq, halfOpenCompatF_halfOpenCompatT_eq, dist_self]
  refine ⟨hz, ?_, ?_, ?_⟩
  · rw [hTf_eq]
    exact tendsto_const_nhds
  · rw [hfT_eq]
    exact tendsto_const_nhds
  · rw [hdist_eq]
    exact tendsto_const_nhds

/-- The pair `(halfOpenCompatF, halfOpenCompatT)` on `[0, 1)` is Jungck compatible. -/
theorem metricCompatible_halfOpenCompat :
    Function.MetricCompatible halfOpenCompatF halfOpenCompatT := by
  rw [Function.metricCompatible_iff]
  intro u z hf hT
  have hdist := (eq_two_thirds_and_tendsto_of_tendsto_halfOpenCompat u z hf hT).2.2.2
  simpa only [dist_comm] using hdist

/-- The pair `(halfOpenCompatF, halfOpenCompatT)` on `[0, 1)` is not noncompatible. -/
theorem not_isNoncompatiblePair_halfOpenCompat :
    ¬ IsNoncompatiblePair halfOpenCompatF halfOpenCompatT := by
  rw [isNoncompatiblePair_iff_not_metricCompatible]
  exact not_not.mpr metricCompatible_halfOpenCompat

/-- The pair `(halfOpenCompatF, halfOpenCompatT)` on `[0, 1)` satisfies property (E.A). -/
theorem hasPropertyEA_halfOpenCompat :
    Topology.HasPropertyEA halfOpenCompatF halfOpenCompatT := by
  refine Topology.HasPropertyEA.of_isCoincidencePt (x := ⟨2 / 3, by norm_num⟩) ?_
  rw [Function.isCoincidencePt_iff]
  apply Subtype.ext
  norm_num

end HalfOpenCompat

/-! ### 2. Noncompatibility vs. Property (E.A) -/

section NoncompatibilityVsEA

/-- The converse to `Metric.IsNoncompatiblePair.hasPropertyEA` fails: property (E.A) does not
imply noncompatibility in general. -/
theorem not_forall_isNoncompatiblePair_of_hasPropertyEA :
    ¬ ∀ (X : Type) [MetricSpace X] (f T : X → X),
      Topology.HasPropertyEA f T → IsNoncompatiblePair f T := by
  intro h
  exact not_isNoncompatiblePair_halfOpenCompat
    (h (Set.Ico (0 : ℝ) 1) halfOpenCompatF halfOpenCompatT hasPropertyEA_halfOpenCompat)

/-- Every noncompatible pair of self-maps on a metric space satisfies property (E.A), whereas the
converse implication does not hold in general. -/
theorem noncompatible_imp_hasPropertyEA_and_not_converse :
    (∀ {X : Type*} [MetricSpace X] {f T : X → X},
      IsNoncompatiblePair f T → Topology.HasPropertyEA f T) ∧
      ¬ (∀ (X : Type) [MetricSpace X] (f T : X → X),
        Topology.HasPropertyEA f T → IsNoncompatiblePair f T) :=
  ⟨fun h ↦ h.hasPropertyEA, not_forall_isNoncompatiblePair_of_hasPropertyEA⟩

end NoncompatibilityVsEA

/-! ### 3. Mutual Independence of Weak Compatibility and Property (E.A) -/

section WeakCompatibilityVsEA

/-- Real self-map $x \mapsto 1 - x$ witnessing property (E.A) without weak compatibility when
paired with `affineNonWeakCompatT`. -/
def affineNonWeakCompatF (x : ℝ) : ℝ := 1 - x

/-- Explicit unfolding identity for `affineNonWeakCompatF`. -/
lemma affineNonWeakCompatF_def : affineNonWeakCompatF = fun x : ℝ ↦ 1 - x := rfl

/-- Evaluation formula for `affineNonWeakCompatF`. -/
@[simp, grind =]
theorem affineNonWeakCompatF_apply (x : ℝ) : affineNonWeakCompatF x = 1 - x := rfl

/-- Real self-map $x \mapsto 1 + x$ witnessing property (E.A) without weak compatibility when
paired with `affineNonWeakCompatF`. -/
def affineNonWeakCompatT (x : ℝ) : ℝ := 1 + x

/-- Explicit unfolding identity for `affineNonWeakCompatT`. -/
lemma affineNonWeakCompatT_def : affineNonWeakCompatT = fun x : ℝ ↦ 1 + x := rfl

/-- Evaluation formula for `affineNonWeakCompatT`. -/
@[simp, grind =]
theorem affineNonWeakCompatT_apply (x : ℝ) : affineNonWeakCompatT x = 1 + x := rfl

/-- The pair `(affineNonWeakCompatF, affineNonWeakCompatT)` satisfies property (E.A) on `ℝ`. -/
theorem hasPropertyEA_affineNonWeakCompat :
    Topology.HasPropertyEA affineNonWeakCompatF affineNonWeakCompatT := by
  refine Topology.HasPropertyEA.of_isCoincidencePt (x := 0) ?_
  rw [Function.isCoincidencePt_iff]
  norm_num

/-- The pair `(affineNonWeakCompatF, affineNonWeakCompatT)` is not weakly compatible on `ℝ`. -/
theorem not_weaklyCompatible_affineNonWeakCompat :
    ¬ Function.WeaklyCompatible affineNonWeakCompatF affineNonWeakCompatT := by
  rw [Function.weaklyCompatible_iff]
  intro h
  have h0 := h 0 (by norm_num)
  norm_num at h0

/-- Identity self-map $x \mapsto x$ on `ℝ`, paired with `shiftWeakCompatT` to witness weak
compatibility without property (E.A). -/
def shiftWeakCompatF (x : ℝ) : ℝ := x

/-- Explicit unfolding identity for `shiftWeakCompatF`. -/
lemma shiftWeakCompatF_def : shiftWeakCompatF = fun x : ℝ ↦ x := rfl

/-- Evaluation formula for `shiftWeakCompatF`. -/
@[simp, grind =]
theorem shiftWeakCompatF_apply (x : ℝ) : shiftWeakCompatF x = x := rfl

/-- Unit-shift self-map $x \mapsto x + 1$ on `ℝ`, paired with `shiftWeakCompatF` to witness weak
compatibility without property (E.A). -/
def shiftWeakCompatT (x : ℝ) : ℝ := x + 1

/-- Explicit unfolding identity for `shiftWeakCompatT`. -/
lemma shiftWeakCompatT_def : shiftWeakCompatT = fun x : ℝ ↦ x + 1 := rfl

/-- Evaluation formula for `shiftWeakCompatT`. -/
@[simp, grind =]
theorem shiftWeakCompatT_apply (x : ℝ) : shiftWeakCompatT x = x + 1 := rfl

/-- The pair `(shiftWeakCompatF, shiftWeakCompatT)` is vacuously weakly compatible on `ℝ`. -/
theorem weaklyCompatible_shiftWeakCompat :
    Function.WeaklyCompatible shiftWeakCompatF shiftWeakCompatT := by
  rw [Function.weaklyCompatible_iff]
  intro x hx
  simp only [shiftWeakCompatF_apply, shiftWeakCompatT_apply] at hx
  linarith

/-- The pair `(shiftWeakCompatF, shiftWeakCompatT)` fails property (E.A) on `ℝ`. -/
theorem not_hasPropertyEA_shiftWeakCompat :
    ¬ Topology.HasPropertyEA shiftWeakCompatF shiftWeakCompatT := by
  rw [Topology.hasPropertyEA_iff]
  rintro ⟨u, t, hf, hT⟩
  have hdiff : Tendsto (fun n ↦ shiftWeakCompatT (u n) - shiftWeakCompatF (u n)) atTop
      (nhds (t - t)) :=
    hT.sub hf
  have hconst : (fun n ↦ shiftWeakCompatT (u n) - shiftWeakCompatF (u n)) = fun _ ↦ (1 : ℝ) :=
    funext fun n ↦ by simp
  rw [hconst, sub_self] at hdiff
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hdiff
  norm_num at h10

/-- Weak compatibility and property (E.A) are mutually independent on metric spaces: there exist a
pair on `ℝ` satisfying property (E.A) without weak compatibility, and another pair on `ℝ` that is
weakly compatible without property (E.A). -/
theorem exists_hasPropertyEA_not_weaklyCompatible_and_conversely :
    (∃ (X : Type) (_ : MetricSpace X) (f T : X → X),
      Topology.HasPropertyEA f T ∧ ¬ Function.WeaklyCompatible f T) ∧
    (∃ (X : Type) (_ : MetricSpace X) (f T : X → X),
      Function.WeaklyCompatible f T ∧ ¬ Topology.HasPropertyEA f T) :=
  ⟨⟨ℝ, inferInstance, affineNonWeakCompatF, affineNonWeakCompatT,
      hasPropertyEA_affineNonWeakCompat, not_weaklyCompatible_affineNonWeakCompat⟩,
   ⟨ℝ, inferInstance, shiftWeakCompatF, shiftWeakCompatT,
      weaklyCompatible_shiftWeakCompat, not_hasPropertyEA_shiftWeakCompat⟩⟩

end WeakCompatibilityVsEA

/-! ### 4. Compatibility vs. Weak Compatibility -/

section CompatibilityVsWeakCompatibility

/-- Real piecewise map equal to $1$ on $(-\infty, 0)$ and $x$ on $[0, \infty)$. -/
noncomputable def stepWeakCompatF (x : ℝ) : ℝ := if x < 0 then 1 else x

/-- Explicit unfolding identity for `stepWeakCompatF`. -/
lemma stepWeakCompatF_def :
    stepWeakCompatF = fun x : ℝ ↦ if x < 0 then 1 else x := rfl

/-- Evaluation formula for `stepWeakCompatF`. -/
@[simp, grind =]
theorem stepWeakCompatF_apply (x : ℝ) :
    stepWeakCompatF x = if x < 0 then 1 else x := rfl

/-- Real piecewise map equal to $-1$ on $(-\infty, 0)$ and $-x$ on $[0, \infty)$. -/
noncomputable def stepWeakCompatT (x : ℝ) : ℝ := if x < 0 then -1 else -x

/-- Explicit unfolding identity for `stepWeakCompatT`. -/
lemma stepWeakCompatT_def :
    stepWeakCompatT = fun x : ℝ ↦ if x < 0 then -1 else -x := rfl

/-- Evaluation formula for `stepWeakCompatT`. -/
@[simp, grind =]
theorem stepWeakCompatT_apply (x : ℝ) :
    stepWeakCompatT x = if x < 0 then -1 else -x := rfl

/-- The pair `(stepWeakCompatF, stepWeakCompatT)` is weakly compatible on `ℝ`, with unique
coincidence point $0$. -/
theorem weaklyCompatible_stepWeakCompat :
    Function.WeaklyCompatible stepWeakCompatF stepWeakCompatT := by
  rw [Function.weaklyCompatible_iff]
  intro x hx
  simp only [stepWeakCompatF_apply, stepWeakCompatT_apply] at hx
  by_cases hlt : x < 0
  · simp [hlt] at hx
    linarith
  · simp only [hlt, ↓reduceIte] at hx
    have hx0 : x = 0 := by linarith
    subst hx0
    norm_num

/-- The pair `(stepWeakCompatF, stepWeakCompatT)` is not Jungck compatible on `ℝ`, witnessed by
the sequence $u_n = 1 / (n + 1)$. -/
theorem not_metricCompatible_stepWeakCompat :
    ¬ Function.MetricCompatible stepWeakCompatF stepWeakCompatT := by
  rw [Function.metricCompatible_iff]
  intro hcompat
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by
    dsimp only [u]
    positivity
  have hf_eq : (fun n ↦ stepWeakCompatF (u n)) = u := funext fun n ↦ by
    simp [not_lt_of_gt (hu_pos n)]
  have hT_eq : (fun n ↦ stepWeakCompatT (u n)) = fun n ↦ -u n := funext fun n ↦ by
    simp [not_lt_of_gt (hu_pos n)]
  have hF_tend : Tendsto (fun n ↦ stepWeakCompatF (u n)) atTop (nhds 0) := by
    rw [hf_eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hT_tend : Tendsto (fun n ↦ stepWeakCompatT (u n)) atTop (nhds 0) := by
    rw [hT_eq]
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hdist_tend := hcompat u 0 hF_tend hT_tend
  have hdist_val :
      (fun n ↦ dist (stepWeakCompatF (stepWeakCompatT (u n)))
        (stepWeakCompatT (stepWeakCompatF (u n)))) =
      fun n ↦ 1 + u n := by
    ext n
    have hun := hu_pos n
    have hneg : -u n < 0 := neg_lt_zero.mpr hun
    simp only [stepWeakCompatT_apply, stepWeakCompatF_apply, not_lt_of_gt hun, ↓reduceIte,
      hneg, Real.dist_eq, abs_of_pos (by linarith : 0 < 1 - -u n)]
    ring
  have hlim : Tendsto (fun n ↦ 1 + u n) atTop (nhds 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [hdist_val] at hdist_tend
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hlim hdist_tend
  norm_num at h10

/-- Every Jungck compatible pair of self-maps on a metric space is weakly compatible, whereas the
converse implication fails in general. -/
theorem metricCompatible_imp_weaklyCompatible_and_not_converse :
    (∀ {X : Type*} [MetricSpace X] {f T : X → X},
      Function.MetricCompatible f T → Function.WeaklyCompatible f T) ∧
      ¬ (∀ (X : Type) [MetricSpace X] (f T : X → X),
        Function.WeaklyCompatible f T → Function.MetricCompatible f T) := by
  refine ⟨fun h ↦ h.weaklyCompatible, fun h ↦ ?_⟩
  exact not_metricCompatible_stepWeakCompat
    (h ℝ stepWeakCompatF stepWeakCompatT weaklyCompatible_stepWeakCompat)

end CompatibilityVsWeakCompatibility

end Papers.arxiv_2508_00839
