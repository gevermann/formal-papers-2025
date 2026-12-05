module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Raunig, "Almost-invariant elements of
   group actions on Lip$_0$ spaces", arXiv:2506.06770, https://arxiv.org/abs/2506.06770v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomáš Raunig,
"Almost-invariant elements of group actions on Lip_0 spaces", arXiv:2506.06770 (v1),
https://arxiv.org/abs/2506.06770v1. Original paper copyright (c) 2025 Tomáš Raunig, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2506_06770/README.md.
-/

public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism
public import Papers.arxiv_2506_06770.MetricAndWord
public import Papers.arxiv_2506_06770.AlmostInvariant

/-!
# Partial Quasimorphisms and Almost-Invariant Lipschitz Functions on Groups

This module formalizes Section 4 of `arXiv:2506.06770v1` inside
`namespace Papers.arxiv_2506_06770`:

1. **Partial quasimorphisms (`IsPartialQuasimorphismWith`, `IsPartialQuasimorphism`)**:
   real-valued functions `f : G → ℝ` on a group equipped with a pseudometric satisfying
   `|f (g * h) - f g - f h| ≤ D * min (dist g 1) (dist h 1)` for all `g, h : G`, together with
   their algebraic and monotonicity properties, `0`-constant characterization as homomorphisms,
   and comparison with `Group.IsQuasimorphism`.
2. **Almost-invariance under left and right translations vs. partial quasimorphisms**:
   for a group `G` equipped with a bi-invariant pseudometric and `f : LipZeroMap G 1 ℝ`,
   `(δ / 2)`-partial quasimorphism implies `δ`-almost-invariance for both left translations
   (`MulAction G G`) and right translations (`MulAction Gᵐᵒᵖ G`), which in turn implies
   `δ`-partial quasimorphism.
3. **Lipschitz maps on uniformly discrete bi-invariant groups and word metrics**:
   for a globally Lipschitz function `f : G → ℝ` on a group with a uniformly discrete bi-invariant
   pseudometric (`∀ g ≠ 1, A ≤ dist g 1` with `0 < A`), `f` satisfies the partial quasimorphism
   bound with constant `2 * lipschitzSeminorm f + |f 1| / A` on all pairs `g ≠ 1, h ≠ 1` (and
   everywhere on `G` when `f 1 = 0`, with constant `2 * lipschitzSeminorm f`). Specializing to
   `Group.WithWordDist S` for a conjugation-invariant generating set `S` (`A = 1`) yields the
   constant `2 * lipschitzSeminorm f + |f 1|` and generator bound
   `|f (.ofGroup s)| ≤ lipschitzSeminorm f + |f 1|` for `s ∈ S`.

## Main declarations

* `Papers.arxiv_2506_06770.IsPartialQuasimorphismWith`,
  `Papers.arxiv_2506_06770.IsPartialQuasimorphism`,
  `Papers.arxiv_2506_06770.isPartialQuasimorphismWith_zero_iff`.
* `Papers.arxiv_2506_06770.isAlmostInvariant_of_isPartialQuasimorphismWith_half`,
  `Papers.arxiv_2506_06770.isAlmostInvariant_op_of_isPartialQuasimorphismWith_half`,
  `Papers.arxiv_2506_06770.isPartialQuasimorphismWith_of_isAlmostInvariant`,
  `Papers.arxiv_2506_06770.prop_invVsPQM`.
* `Papers.arxiv_2506_06770.abs_map_mul_sub_le_of_ne_one`,
  `Papers.arxiv_2506_06770.isPartialQuasimorphismWith_of_isLipschitz`,
  `Papers.arxiv_2506_06770.isPartialQuasimorphism_of_isLipschitz`,
  `Papers.arxiv_2506_06770.withWordDist_abs_map_mul_sub_le_of_ne_one`,
  `Papers.arxiv_2506_06770.withWordDist_isPartialQuasimorphismWith_of_isLipschitz`,
  `Papers.arxiv_2506_06770.withWordDist_abs_apply_ofGroup_le`.

## Source correspondence

Corresponds to `clanek.tex` (`arXiv:2506.06770v1`), Section 4:
* `\label{sect:quasimorphisms}` — section setup (`Group.IsQuasimorphismWith`,
  `Group.IsQuasimorphism`, `IsPartialQuasimorphismWith`, `IsPartialQuasimorphism`).
* `\label{prop:InvVsPQM}` — `isAlmostInvariant_of_isPartialQuasimorphismWith_half`,
  `isAlmostInvariant_op_of_isPartialQuasimorphismWith_half`,
  `isPartialQuasimorphismWith_of_isAlmostInvariant`, `prop_invVsPQM`.
* Section 4 main theorem and word-metric specialization (`clanek.tex:926–940`) —
  `abs_map_mul_sub_le_of_ne_one`, `isPartialQuasimorphismWith_of_isLipschitz`,
  `isPartialQuasimorphism_of_isLipschitz`, `withWordDist_abs_map_mul_sub_le_of_ne_one`,
  `withWordDist_isPartialQuasimorphismWith_of_isLipschitz`,
  `withWordDist_abs_apply_ofGroup_le`.

## Formalization Notes

* In Section 4 (`clanek.tex:927–938`), the theorem states that every Lipschitz function `f : G → ℝ`
  on a group with a uniformly discrete invariant metric is a partial quasimorphism, assuming
  `A ≤ dist g 1` for all `g : G` (which fails at `g = 1` where `dist 1 1 = 0`). When `f 1 ≠ 0`,
  `f` cannot be a partial quasimorphism because `|f (1 * 1) - f 1 - f 1| = |f 1| > 0` while
  `D * min (dist 1 1) (dist 1 1) = 0`. Both the valid estimate on `g ≠ 1, h ≠ 1` with constant
  `2 * lipschitzSeminorm f + |f 1| / A` and the exact partial quasimorphism theorem under `f 1 = 0`
  are formalized below; see `Papers/arxiv_2506_06770/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2506_06770

open Function Set Group Metric
open scoped NNReal

/-! ### 1. Partial Quasimorphisms -/

section PartialQuasimorphism

variable {G : Type*} [Group G] [PseudoMetricSpace G]

/-- A function `f : G → ℝ` on a group `G` equipped with a pseudometric is a
`D`-partial quasimorphism if `0 ≤ D` and
`|f (g * h) - f g - f h| ≤ D * min (dist g 1) (dist h 1)` for all `g, h : G`. -/
def IsPartialQuasimorphismWith (D : ℝ) (f : G → ℝ) : Prop :=
  0 ≤ D ∧ ∀ g h : G, |f (g * h) - f g - f h| ≤ D * min (dist g 1) (dist h 1)

/-- Definitional unfolding of `IsPartialQuasimorphismWith`. -/
theorem isPartialQuasimorphismWith_def (D : ℝ) (f : G → ℝ) :
    IsPartialQuasimorphismWith D f =
      (0 ≤ D ∧ ∀ g h : G, |f (g * h) - f g - f h| ≤ D * min (dist g 1) (dist h 1)) := rfl

/-- Logical characterization of `IsPartialQuasimorphismWith`. -/
@[simp, grind =]
theorem isPartialQuasimorphismWith_iff {D : ℝ} {f : G → ℝ} :
    IsPartialQuasimorphismWith D f ↔
      0 ≤ D ∧ ∀ g h : G, |f (g * h) - f g - f h| ≤ D * min (dist g 1) (dist h 1) := Iff.rfl

/-- A function `f : G → ℝ` on a group `G` equipped with a pseudometric is a partial quasimorphism
if it is a `D`-partial quasimorphism for some `D : ℝ`. -/
def IsPartialQuasimorphism (f : G → ℝ) : Prop :=
  ∃ D : ℝ, IsPartialQuasimorphismWith D f

/-- Definitional unfolding of `IsPartialQuasimorphism`. -/
theorem isPartialQuasimorphism_def (f : G → ℝ) :
    IsPartialQuasimorphism f = ∃ D : ℝ, IsPartialQuasimorphismWith D f := rfl

/-- Logical characterization of `IsPartialQuasimorphism`. -/
@[simp, grind =]
theorem isPartialQuasimorphism_iff {f : G → ℝ} :
    IsPartialQuasimorphism f ↔ ∃ D : ℝ, IsPartialQuasimorphismWith D f := Iff.rfl

/-- The constant `D` of a `D`-partial quasimorphism is nonnegative. -/
theorem IsPartialQuasimorphismWith.nonneg {D : ℝ} {f : G → ℝ}
    (hf : IsPartialQuasimorphismWith D f) : 0 ≤ D := hf.1

/-- Pointwise coboundary defect bound for a `D`-partial quasimorphism. -/
theorem IsPartialQuasimorphismWith.abs_map_mul_sub_le {D : ℝ} {f : G → ℝ}
    (hf : IsPartialQuasimorphismWith D f) (g h : G) :
    |f (g * h) - f g - f h| ≤ D * min (dist g 1) (dist h 1) := hf.2 g h

/-- Left distance bound `|f (g * h) - f g - f h| ≤ D * dist g 1` for a
`D`-partial quasimorphism. -/
theorem IsPartialQuasimorphismWith.abs_map_mul_sub_le_left {D : ℝ} {f : G → ℝ}
    (hf : IsPartialQuasimorphismWith D f) (g h : G) :
    |f (g * h) - f g - f h| ≤ D * dist g 1 :=
  (hf.2 g h).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hf.1)

/-- Right distance bound `|f (g * h) - f g - f h| ≤ D * dist h 1` for a
`D`-partial quasimorphism. -/
theorem IsPartialQuasimorphismWith.abs_map_mul_sub_le_right {D : ℝ} {f : G → ℝ}
    (hf : IsPartialQuasimorphismWith D f) (g h : G) :
    |f (g * h) - f g - f h| ≤ D * dist h 1 :=
  (hf.2 g h).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.1)

/-- Every `D`-partial quasimorphism is a partial quasimorphism. -/
theorem IsPartialQuasimorphismWith.isPartialQuasimorphism {D : ℝ} {f : G → ℝ}
    (hf : IsPartialQuasimorphismWith D f) : IsPartialQuasimorphism f := ⟨D, hf⟩

/-- Monotonicity of `IsPartialQuasimorphismWith` in the constant `D₁ ≤ D₂`. -/
theorem IsPartialQuasimorphismWith.mono {D₁ D₂ : ℝ} {f : G → ℝ}
    (hf : IsPartialQuasimorphismWith D₁ f) (hD : D₁ ≤ D₂) :
    IsPartialQuasimorphismWith D₂ f :=
  ⟨hf.1.trans hD, fun g h ↦ (hf.2 g h).trans
    (mul_le_mul_of_nonneg_right hD (le_min dist_nonneg dist_nonneg))⟩

/-- Every `D`-partial quasimorphism vanishes at `1`. -/
theorem IsPartialQuasimorphismWith.map_one {D : ℝ} {f : G → ℝ}
    (hf : IsPartialQuasimorphismWith D f) : f 1 = 0 := by
  have h1 := hf.2 1 1
  simp only [mul_one, dist_self, min_self, mul_zero, sub_self, zero_sub, abs_neg,
    abs_nonpos_iff] at h1
  exact h1

/-- Every partial quasimorphism vanishes at `1`. -/
theorem IsPartialQuasimorphism.map_one {f : G → ℝ} (hf : IsPartialQuasimorphism f) : f 1 = 0 :=
  let ⟨_, hD⟩ := hf; hD.map_one

/-- The zero function is a `D`-partial quasimorphism for every `0 ≤ D`. -/
theorem IsPartialQuasimorphismWith.zero {D : ℝ} (hD : 0 ≤ D) :
    IsPartialQuasimorphismWith D (0 : G → ℝ) :=
  ⟨hD, fun g h ↦ by
    simp only [Pi.zero_apply, sub_zero, abs_zero]
    exact mul_nonneg hD (le_min dist_nonneg dist_nonneg)⟩

/-- Negation preserves `D`-partial quasimorphisms. -/
theorem IsPartialQuasimorphismWith.neg {D : ℝ} {f : G → ℝ}
    (hf : IsPartialQuasimorphismWith D f) : IsPartialQuasimorphismWith D (-f) :=
  ⟨hf.1, fun g h ↦ by
    have heq : (-f) (g * h) - (-f) g - (-f) h = -(f (g * h) - f g - f h) := by
      simp only [Pi.neg_apply]; ring
    rw [heq, abs_neg]
    exact hf.2 g h⟩

/-- Pointwise sum of `D₁`- and `D₂`-partial quasimorphisms is a
`(D₁ + D₂)`-partial quasimorphism. -/
theorem IsPartialQuasimorphismWith.add {D₁ D₂ : ℝ} {f₁ f₂ : G → ℝ}
    (hf₁ : IsPartialQuasimorphismWith D₁ f₁) (hf₂ : IsPartialQuasimorphismWith D₂ f₂) :
    IsPartialQuasimorphismWith (D₁ + D₂) (f₁ + f₂) :=
  ⟨add_nonneg hf₁.1 hf₂.1, fun g h ↦ by
    have heq : (f₁ + f₂) (g * h) - (f₁ + f₂) g - (f₁ + f₂) h =
        (f₁ (g * h) - f₁ g - f₁ h) + (f₂ (g * h) - f₂ g - f₂ h) := by
      simp only [Pi.add_apply]; ring
    rw [heq, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf₁.2 g h) (hf₂.2 g h))⟩

/-- Pointwise difference of `D₁`- and `D₂`-partial quasimorphisms is a
`(D₁ + D₂)`-partial quasimorphism. -/
theorem IsPartialQuasimorphismWith.sub {D₁ D₂ : ℝ} {f₁ f₂ : G → ℝ}
    (hf₁ : IsPartialQuasimorphismWith D₁ f₁) (hf₂ : IsPartialQuasimorphismWith D₂ f₂) :
    IsPartialQuasimorphismWith (D₁ + D₂) (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact hf₁.add hf₂.neg

/-- Scaling a `D`-partial quasimorphism by `c : ℝ` yields a `(|c| * D)`-partial quasimorphism. -/
theorem IsPartialQuasimorphismWith.const_smul {D : ℝ} {f : G → ℝ}
    (hf : IsPartialQuasimorphismWith D f) (c : ℝ) :
    IsPartialQuasimorphismWith (|c| * D) (c • f) :=
  ⟨mul_nonneg (abs_nonneg c) hf.1, fun g h ↦ by
    have heq : (c • f) (g * h) - (c • f) g - (c • f) h = c * (f (g * h) - f g - f h) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.2 g h) (abs_nonneg c)⟩

/-- A function `f : G → ℝ` is a `0`-partial quasimorphism if and only if
`f (g * h) = f g + f h` for all `g, h : G`. -/
theorem isPartialQuasimorphismWith_zero_iff {f : G → ℝ} :
    IsPartialQuasimorphismWith 0 f ↔ ∀ g h : G, f (g * h) = f g + f h := by
  simp only [isPartialQuasimorphismWith_iff, le_refl, true_and, zero_mul, abs_nonpos_iff,
    sub_eq_zero]
  refine ⟨fun h g k ↦ ?_, fun h g k ↦ ?_⟩ <;> linarith [h g k]

/-- On a group of bounded diameter (`∀ g : G, dist g 1 ≤ R`), every `D`-partial quasimorphism is a
`(D * R)`-quasimorphism in the sense of `Group.IsQuasimorphismWith`. -/
theorem IsPartialQuasimorphismWith.isQuasimorphismWith_of_dist_le {D R : ℝ} {f : G → ℝ}
    (hf : IsPartialQuasimorphismWith D f) (hR : ∀ g : G, dist g 1 ≤ R) :
    Group.IsQuasimorphismWith (D * max R 0) f :=
  ⟨mul_nonneg hf.1 (le_max_right R 0), fun g h ↦
    (hf.abs_map_mul_sub_le_left g h).trans
      (mul_le_mul_of_nonneg_left ((hR g).trans (le_max_left R 0)) hf.1)⟩

end PartialQuasimorphism

/-! ### 2. Almost-Invariance Under Translations vs. Partial Quasimorphisms -/

section LeftTranslation

variable {G : Type*} [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]

private lemma dist_inv_mul_one_bi (y x : G) : dist (y⁻¹ * x) 1 = dist x y := by
  calc dist (y⁻¹ * x) 1 = dist (y * (y⁻¹ * x)) (y * 1) := (dist_smul y (y⁻¹ * x) 1).symm
    _ = dist x y := by rw [mul_inv_cancel_left, mul_one]

/-- If `f : LipZeroMap G 1 ℝ` is a `(δ / 2)`-partial quasimorphism on a group with a left-invariant
pseudometric, then `f` is `δ`-almost-invariant under left translations (`MulAction G G`). -/
theorem isAlmostInvariant_of_isPartialQuasimorphismWith_half {δ : ℝ} {f : LipZeroMap G 1 ℝ}
    (hf : IsPartialQuasimorphismWith (δ / 2) f) :
    IsAlmostInvariant G δ f := by
  have hδ : 0 ≤ δ := by linarith [hf.1]
  refine (isAlmostInvariant_iff_forall_abs_smul_sub_sub_le hδ).mpr fun g x y ↦ ?_
  have hid : (f (g • x) - f x) - (f (g • y) - f y) =
      (f ((g * y) * (y⁻¹ * x)) - f (g * y) - f (y⁻¹ * x)) -
        (f (y * (y⁻¹ * x)) - f y - f (y⁻¹ * x)) := by
    simp only [smul_eq_mul, mul_assoc, mul_inv_cancel_left]
    ring
  calc |(f (g • x) - f x) - (f (g • y) - f y)|
    _ ≤ |f ((g * y) * (y⁻¹ * x)) - f (g * y) - f (y⁻¹ * x)| +
          |f (y * (y⁻¹ * x)) - f y - f (y⁻¹ * x)| := by
        rw [hid, sub_eq_add_neg, ← abs_neg (f (y * (y⁻¹ * x)) - f y - f (y⁻¹ * x))]
        exact abs_add_le _ _
    _ ≤ (δ / 2) * min (dist (g * y) 1) (dist (y⁻¹ * x) 1) +
          (δ / 2) * min (dist y 1) (dist (y⁻¹ * x) 1) :=
        add_le_add (hf.2 (g * y) (y⁻¹ * x)) (hf.2 y (y⁻¹ * x))
    _ ≤ (δ / 2) * dist (y⁻¹ * x) 1 + (δ / 2) * dist (y⁻¹ * x) 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.1)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.1)
    _ = δ * dist x y := by rw [dist_inv_mul_one_bi y x]; ring

end LeftTranslation

section RightTranslation

variable {G : Type*} [Group G] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]

private lemma dist_mul_inv_one_bi (x y : G) : dist (x * y⁻¹) 1 = dist x y := by
  calc dist (x * y⁻¹) 1 = dist ((x * y⁻¹) * y) (1 * y) :=
        (dist_smul (MulOpposite.op y) (x * y⁻¹) 1).symm
    _ = dist x y := by rw [inv_mul_cancel_right, one_mul]

/-- If `f : LipZeroMap G 1 ℝ` is a `(δ / 2)`-partial quasimorphism on a group with a
right-invariant pseudometric, then `f` is `δ`-almost-invariant under right translations
(`MulAction Gᵐᵒᵖ G`). -/
theorem isAlmostInvariant_op_of_isPartialQuasimorphismWith_half {δ : ℝ} {f : LipZeroMap G 1 ℝ}
    (hf : IsPartialQuasimorphismWith (δ / 2) f) :
    IsAlmostInvariant Gᵐᵒᵖ δ f := by
  have hδ : 0 ≤ δ := by linarith [hf.1]
  refine (isAlmostInvariant_iff_forall_abs_smul_sub_sub_le hδ).mpr fun c x y ↦ ?_
  set u : G := MulOpposite.unop c
  have hid : (f (c • x) - f x) - (f (c • y) - f y) =
      (f ((x * y⁻¹) * (y * u)) - f (x * y⁻¹) - f (y * u)) -
        (f ((x * y⁻¹) * y) - f (x * y⁻¹) - f y) := by
    simp only [MulOpposite.smul_eq_mul_unop, u, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
      mul_one]
    ring
  calc |(f (c • x) - f x) - (f (c • y) - f y)|
    _ ≤ |f ((x * y⁻¹) * (y * u)) - f (x * y⁻¹) - f (y * u)| +
          |f ((x * y⁻¹) * y) - f (x * y⁻¹) - f y| := by
        rw [hid, sub_eq_add_neg, ← abs_neg (f ((x * y⁻¹) * y) - f (x * y⁻¹) - f y)]
        exact abs_add_le _ _
    _ ≤ (δ / 2) * min (dist (x * y⁻¹) 1) (dist (y * u) 1) +
          (δ / 2) * min (dist (x * y⁻¹) 1) (dist y 1) :=
        add_le_add (hf.2 (x * y⁻¹) (y * u)) (hf.2 (x * y⁻¹) y)
    _ ≤ (δ / 2) * dist (x * y⁻¹) 1 + (δ / 2) * dist (x * y⁻¹) 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hf.1)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hf.1)
    _ = δ * dist x y := by rw [dist_mul_inv_one_bi x y]; ring

end RightTranslation

section BiInvariantTranslations

variable {G : Type*} [Group G] [PseudoMetricSpace G]
  [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]

/-- If `f : LipZeroMap G 1 ℝ` is `δ`-almost-invariant under both left and right translations on a
group with a bi-invariant pseudometric, then `f` is a `δ`-partial quasimorphism. -/
theorem isPartialQuasimorphismWith_of_isAlmostInvariant {δ : ℝ} {f : LipZeroMap G 1 ℝ}
    (hl : IsAlmostInvariant G δ f) (hr : IsAlmostInvariant Gᵐᵒᵖ δ f) :
    IsPartialQuasimorphismWith δ f := by
  refine ⟨hl.nonneg, fun g h ↦ ?_⟩
  have hright : |f (g * h) - f g - f h| ≤ δ * dist h 1 := by
    have h1 := hl.abs_smul_sub_sub_le g h 1
    simp only [smul_eq_mul, mul_one, f.map_basepoint, sub_zero] at h1
    rwa [show f (g * h) - f g - f h = f (g * h) - f h - f g by ring]
  have hleft : |f (g * h) - f g - f h| ≤ δ * dist g 1 := by
    have h2 := hr.abs_smul_sub_sub_le (MulOpposite.op h) g 1
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, f.map_basepoint,
      sub_zero] using h2
  rw [mul_min_of_nonneg _ _ hl.nonneg]
  exact le_min hleft hright

/-- Combined equivalence chain relating `(δ / 2)`-partial quasimorphisms, `δ`-almost-invariance
under left and right translations, and `δ`-partial quasimorphisms for any `δ : ℝ`. -/
theorem prop_invVsPQM (δ : ℝ) (f : LipZeroMap G 1 ℝ) :
    (IsPartialQuasimorphismWith (δ / 2) f →
      IsAlmostInvariant G δ f ∧ IsAlmostInvariant Gᵐᵒᵖ δ f) ∧
    (IsAlmostInvariant G δ f ∧ IsAlmostInvariant Gᵐᵒᵖ δ f →
      IsPartialQuasimorphismWith δ f) :=
  ⟨fun hf ↦ ⟨isAlmostInvariant_of_isPartialQuasimorphismWith_half hf,
      isAlmostInvariant_op_of_isPartialQuasimorphismWith_half hf⟩,
    fun ⟨hl, hr⟩ ↦ isPartialQuasimorphismWith_of_isAlmostInvariant hl hr⟩

end BiInvariantTranslations

/-! ### 3. Lipschitz Functions on Uniformly Discrete Bi-Invariant Groups -/

section UniformlyDiscrete

variable {G : Type*} [Group G] [PseudoMetricSpace G]
  [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]

omit [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] in
private noncomputable def shiftBasepointLipZero (f : G → ℝ) (hf : IsLipschitz f) :
    LipZeroMap G 1 ℝ :=
  LipZeroMap.mkOfIsLipschitz (fun g ↦ f g - f 1) (hf.sub (isLipschitz_const (f 1))) (sub_self (f 1))

omit [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] in
private lemma shiftBasepointLipZero_apply (f : G → ℝ) (hf : IsLipschitz f) (g : G) :
    shiftBasepointLipZero f hf g = f g - f 1 := rfl

omit [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] in
private lemma norm_shiftBasepointLipZero (f : G → ℝ) (hf : IsLipschitz f) :
    ‖shiftBasepointLipZero f hf‖ = lipschitzSeminorm f := by
  rw [LipZeroMap.norm_def]
  apply le_antisymm
  · refine lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg f) fun x y ↦ ?_
    have hdist : dist (shiftBasepointLipZero f hf x) (shiftBasepointLipZero f hf y) =
        dist (f x) (f y) := by
      simp only [shiftBasepointLipZero_apply, Real.dist_eq]
      congr 1; ring
    rw [hdist]
    exact dist_le_lipschitzSeminorm_mul_dist hf x y
  · refine lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg _) fun x y ↦ ?_
    have hdist : dist (f x) (f y) =
        dist (shiftBasepointLipZero f hf x) (shiftBasepointLipZero f hf y) := by
      simp only [shiftBasepointLipZero_apply, Real.dist_eq]
      congr 1; ring
    rw [hdist]
    exact dist_le_lipschitzSeminorm_mul_dist (shiftBasepointLipZero f hf).isLipschitz x y

private lemma shiftBasepointLipZero_isPartialQuasimorphismWith (f : G → ℝ) (hf : IsLipschitz f) :
    IsPartialQuasimorphismWith (2 * lipschitzSeminorm f) (shiftBasepointLipZero f hf) := by
  rw [← norm_shiftBasepointLipZero f hf]
  exact isPartialQuasimorphismWith_of_isAlmostInvariant
    (isAlmostInvariant_two_mul_norm (shiftBasepointLipZero f hf))
    (isAlmostInvariant_two_mul_norm (shiftBasepointLipZero f hf))

/-- On a group `G` equipped with a uniformly discrete bi-invariant pseudometric (`0 < A` and
`A ≤ dist g 1` for all `g ≠ 1`), every globally Lipschitz map `f : G → ℝ` satisfies the
`(2 * lipschitzSeminorm f + |f 1| / A)`-partial quasimorphism inequality on all `g ≠ 1, h ≠ 1`. -/
theorem abs_map_mul_sub_le_of_ne_one {A : ℝ} (hA_pos : 0 < A)
    (hA : ∀ g : G, g ≠ 1 → A ≤ dist g 1) {f : G → ℝ} (hf : IsLipschitz f)
    {g h : G} (hg : g ≠ 1) (hh : h ≠ 1) :
    |f (g * h) - f g - f h| ≤
      (2 * lipschitzSeminorm f + |f 1| / A) * min (dist g 1) (dist h 1) := by
  have hpqm := shiftBasepointLipZero_isPartialQuasimorphismWith f hf
  have hid : f (g * h) - f g - f h =
      (shiftBasepointLipZero f hf (g * h) - shiftBasepointLipZero f hf g -
        shiftBasepointLipZero f hf h) - f 1 := by
    simp only [shiftBasepointLipZero_apply]; ring
  have hmin : A ≤ min (dist g 1) (dist h 1) := le_min (hA g hg) (hA h hh)
  have hf1_le : |f 1| ≤ (|f 1| / A) * min (dist g 1) (dist h 1) := by
    calc |f 1| = (|f 1| / A) * A := by field_simp [hA_pos.ne']
      _ ≤ (|f 1| / A) * min (dist g 1) (dist h 1) :=
        mul_le_mul_of_nonneg_left hmin (div_nonneg (abs_nonneg _) hA_pos.le)
  calc |f (g * h) - f g - f h|
    _ ≤ |shiftBasepointLipZero f hf (g * h) - shiftBasepointLipZero f hf g -
          shiftBasepointLipZero f hf h| + |f 1| := by
        rw [hid, sub_eq_add_neg, ← abs_neg (f 1)]
        exact abs_add_le _ _
    _ ≤ 2 * lipschitzSeminorm f * min (dist g 1) (dist h 1) +
          (|f 1| / A) * min (dist g 1) (dist h 1) :=
        add_le_add (hpqm.2 g h) hf1_le
    _ = (2 * lipschitzSeminorm f + |f 1| / A) * min (dist g 1) (dist h 1) := by ring

/-- Every globally Lipschitz map `f : G → ℝ` vanishing at `1` on a group with a bi-invariant
pseudometric is a `(2 * lipschitzSeminorm f)`-partial quasimorphism. -/
theorem isPartialQuasimorphismWith_of_isLipschitz {f : G → ℝ} (hf : IsLipschitz f)
    (hf1 : f 1 = 0) :
    IsPartialQuasimorphismWith (2 * lipschitzSeminorm f) f := by
  have hpqm := shiftBasepointLipZero_isPartialQuasimorphismWith f hf
  refine ⟨hpqm.1, fun g h ↦ ?_⟩
  have h2 := hpqm.2 g h
  simpa only [shiftBasepointLipZero_apply, hf1, sub_zero] using h2

/-- Every globally Lipschitz map `f : G → ℝ` vanishing at `1` on a group with a bi-invariant
pseudometric is a partial quasimorphism. -/
theorem isPartialQuasimorphism_of_isLipschitz {f : G → ℝ} (hf : IsLipschitz f)
    (hf1 : f 1 = 0) :
    IsPartialQuasimorphism f :=
  (isPartialQuasimorphismWith_of_isLipschitz hf hf1).isPartialQuasimorphism

/-- Corollary for `Metric.IsSeparatedBy A (Set.univ : Set G)`: on a uniformly `A`-separated
bi-invariant group (`0 < A`), every globally Lipschitz `f : G → ℝ` satisfies the
`(2 * lipschitzSeminorm f + |f 1| / A)`-partial quasimorphism inequality on all `g ≠ 1, h ≠ 1`. -/
theorem abs_map_mul_sub_le_of_isSeparatedBy {A : ℝ} (hA_pos : 0 < A)
    (hsep : _root_.Metric.IsSeparatedBy A (Set.univ : Set G)) {f : G → ℝ} (hf : IsLipschitz f)
    {g h : G} (hg : g ≠ 1) (hh : h ≠ 1) :
    |f (g * h) - f g - f h| ≤
      (2 * lipschitzSeminorm f + |f 1| / A) * min (dist g 1) (dist h 1) :=
  abs_map_mul_sub_le_of_ne_one hA_pos
    (fun x hx ↦ _root_.Metric.isSeparatedBy_iff.mp hsep x trivial 1 trivial hx) hf hg hh

end UniformlyDiscrete

/-! ### 4. Specialization to Word Metrics from Conjugation-Invariant Generating Sets -/

section WordMetricSpecialization

variable {G : Type*} [Group G]

/-- On `Group.WithWordDist S` for a conjugation-invariant generating set `S ⊆ G`, every globally
Lipschitz `f : WithWordDist S → ℝ` satisfies the `(2 * lipschitzSeminorm f + |f 1|)`-partial
quasimorphism inequality on all `g ≠ 1, h ≠ 1`. -/
theorem withWordDist_abs_map_mul_sub_le_of_ne_one (S : Set G) [Fact (Subgroup.closure S = ⊤)]
    (hConj : ∀ (g : G), ∀ a ∈ S, g * a * g⁻¹ ∈ S)
    {f : WithWordDist S → ℝ} (hf : IsLipschitz f)
    {g h : WithWordDist S} (hg : g ≠ 1) (hh : h ≠ 1) :
    |f (g * h) - f g - f h| ≤
      (2 * lipschitzSeminorm f + |f 1|) * min (dist g 1) (dist h 1) := by
  let _ : IsIsometricSMul (WithWordDist S)ᵐᵒᵖ (WithWordDist S) :=
    isIsometricSMul_op_withWordDist S hConj
  simpa only [div_one] using
    abs_map_mul_sub_le_of_ne_one (G := WithWordDist S) zero_lt_one
      (fun x hx ↦ one_le_dist_withWordDist_of_ne S x 1 hx) hf hg hh

/-- On `Group.WithWordDist S` for a conjugation-invariant generating set `S ⊆ G`, every globally
Lipschitz `f : WithWordDist S → ℝ` with `f 1 = 0` is a `(2 * lipschitzSeminorm f)`-partial
quasimorphism. -/
theorem withWordDist_isPartialQuasimorphismWith_of_isLipschitz (S : Set G)
    [Fact (Subgroup.closure S = ⊤)]
    (hConj : ∀ (g : G), ∀ a ∈ S, g * a * g⁻¹ ∈ S)
    {f : WithWordDist S → ℝ} (hf : IsLipschitz f) (hf1 : f 1 = 0) :
    IsPartialQuasimorphismWith (2 * lipschitzSeminorm f) f := by
  let _ : IsIsometricSMul (WithWordDist S)ᵐᵒᵖ (WithWordDist S) :=
    isIsometricSMul_op_withWordDist S hConj
  exact isPartialQuasimorphismWith_of_isLipschitz hf hf1

/-- On `Group.WithWordDist S`, every globally Lipschitz `f : WithWordDist S → ℝ` is bounded on the
generating set `S` by `|f (.ofGroup s)| ≤ lipschitzSeminorm f + |f 1|`. -/
theorem withWordDist_abs_apply_ofGroup_le (S : Set G) [Fact (Subgroup.closure S = ⊤)]
    {f : WithWordDist S → ℝ} (hf : IsLipschitz f) {s : G} (hs : s ∈ S) :
    |f (.ofGroup s)| ≤ lipschitzSeminorm f + |f 1| := by
  have hdist_le : dist (WithWordDist.ofGroup (A := S) s) 1 ≤ 1 := by
    rw [dist_withWordDist, withWordDist_toGroup_one, wordDist_def, mul_one, wordLength_inv,
      wordLength_def]
    exact_mod_cast Monoid.setWordLength_le_one_of_mem (subset_symmUnit S hs)
  have hdiff : |f (.ofGroup s) - f 1| ≤ lipschitzSeminorm f := by
    calc |f (.ofGroup s) - f 1|
      _ = dist (f (.ofGroup s)) (f 1) := (Real.dist_eq _ _).symm
      _ ≤ lipschitzSeminorm f * dist (WithWordDist.ofGroup (A := S) s) 1 :=
        dist_le_lipschitzSeminorm_mul_dist hf _ _
      _ ≤ lipschitzSeminorm f * 1 :=
        mul_le_mul_of_nonneg_left hdist_le (lipschitzSeminorm_nonneg f)
      _ = lipschitzSeminorm f := mul_one _
  have hid : f (.ofGroup s) = (f (.ofGroup s) - f 1) + f 1 := by ring
  calc |f (.ofGroup s)|
    _ ≤ |f (.ofGroup s) - f 1| + |f 1| := by
        conv_lhs => rw [hid]
        exact abs_add_le (f (.ofGroup s) - f 1) (f 1)
    _ ≤ lipschitzSeminorm f + |f 1| := by linarith

end WordMetricSpecialization

end Papers.arxiv_2506_06770
