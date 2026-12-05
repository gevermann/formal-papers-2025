module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengcheng Xie, Zihao Zhou, Zijian Zhou,
   "Objective Value Change and Shape-Based Accelerated Optimization for the Neural Network
   Approximation", arXiv:2508.20290 (v1), https://arxiv.org/abs/2508.20290v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20290.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

/-!
# Theoretical Properties, Derivative Formula, and Concrete Examples of Value Change

This module formalizes the theoretical properties and concrete calculations of local Value Change
(`VC`) from Sections 2 and 3 of Xie–Zhou–Zhou (`arXiv:2508.20290v1`):

1. **Boundedness remark** (`ex_article.tex:274-276`): boundedness of `f` on `closedBox a b`
   implies uniform boundedness of `anisoValueChange a b L f x` by
   `Metric.diam (f '' closedBox a b)`.
2. **Affine invariance** (`ex_article.tex:352-381`):
   `anisoValueChange a b L (fun y ↦ κ * f y + c) x = |κ| * anisoValueChange a b L f x` and its
   isotropic specialization.
3. **Uniqueness of `VC`** (`ex_article.tex:392-409`): for bounded `f`,
   `anisoValueChange a b L f x` is the unique real number satisfying the supremum (`IsLUB`)
   characterization when the local slice is nonempty.
4. **Symmetric invariance** (`ex_article.tex:415-443`): when `closedBox a b` is symmetric about
   `d` (`∀ i, a i + b i = 2 * d i`) and `f` satisfies `∀ y, f y = f (2 * d - y)` on
   `closedBox a b`, `anisoValueChange a b L f x = anisoValueChange a b L f (2 * d - x)`.
5. **1D right-hand derivative at `L = 0`** (`ex_article.tex:223-253`): corrected and strengthened
   exact formulas showing that if `HasDerivAt f f' x₀` on `1D` domain `[a, b]`, then
   - for interior points `x₀ ∈ Set.Ioo a b`,
     `HasDerivWithinAt (fun L ↦ VC_L(f, x₀)) |f'| (Ioi 0) 0`,
   - for endpoints `x₀ = a` or `x₀ = b` (with `a < b`), the right derivative is `|f'| / 2`.
6. **Exact examples**: linear `f(x) = x - 1` (`ex_article.tex:269`), 3D linear `κ(x + y + z)`
   (`ex_article.tex:140-144`), and 1D piecewise linear `f₁, f₂` (`ex_article.tex:168-179`).

## Source correspondence

- `ex_article.tex:140-144` (Example 1): `valueChange_threeDimLinear_of_subset`,
  `valueChange_threeDimLinear_one_lt_ten`.
- `ex_article.tex:168-179`: `pwFunc1`, `pwFunc2`,
  `valueChange_pwFunc1_left`, `valueChange_pwFunc_right`.
- `ex_article.tex:223-253` (1D derivative Proposition):
  `hasDerivWithinAt_valueChange_Ioi_zero_of_mem_Ioo`,
  `hasDerivWithinAt_valueChange_Ioi_zero_of_left_endpoint`,
  `hasDerivWithinAt_valueChange_Ioi_zero_of_right_endpoint`.
- `ex_article.tex:269` (linear `x - 1`): `valueChange_linear_sub_one_of_subset`,
  `valueChange_linear_sub_one_eq`.
- `ex_article.tex:274-276` (boundedness): `anisoValueChange_le_diam_box`, `valueChange_le_diam_box`.
- `ex_article.tex:352-381` (Affine invariance): `anisoValueChange_affine`, `valueChange_affine`.
- `ex_article.tex:392-409` (Uniqueness): `anisoValueChange_isLUB`, `anisoValueChange_unique`.
- `ex_article.tex:415-443` (Symmetric invariance): `anisoValueChange_symmetric`,
  `valueChange_symmetric`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2508_20290/Errata.lean` for the
missing absolute value and interior hypothesis in `ex_article.tex:223-225`, the missing domain
containment condition in `ex_article.tex:269`, and the missing box symmetry condition in
`ex_article.tex:415-420`.
-/

public section

namespace Papers.arxiv_2508_20290

open Filter Metric Set Topology

section BoundednessAndAffine

variable {n : ℕ}

/-- Remark (`ex_article.tex:274-276`): if `f` is bounded on `closedBox a b`, then
`anisoValueChange a b L f x` is uniformly bounded by the global oscillation
`Metric.diam (f '' closedBox a b)`. -/
theorem anisoValueChange_le_diam_box {a b : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : Bornology.IsBounded (f '' closedBox a b)) (L x : Fin n → ℝ) :
    anisoValueChange a b L f x ≤ Metric.diam (f '' closedBox a b) := by
  rw [anisoValueChange_def]
  exact Metric.diam_mono (Set.image_mono Set.inter_subset_left) hf

/-- Isotropic version of `anisoValueChange_le_diam_box`. -/
theorem valueChange_le_diam_box {a b : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : Bornology.IsBounded (f '' closedBox a b)) (L : ℝ) (x : Fin n → ℝ) :
    valueChange a b L f x ≤ Metric.diam (f '' closedBox a b) := by
  rw [valueChange_def]
  exact anisoValueChange_le_diam_box hf (fun _ ↦ L) x

/-- Boundedness of `f` on `closedBox a b` implies `anisoValueChange` is bounded uniformly in `L`
and `x`, with explicit uniform bound `2 * R` whenever `|f y| ≤ R` on `closedBox a b`. -/
theorem anisoValueChange_le_two_mul_of_abs_le {a b : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ y ∈ closedBox a b, |f y| ≤ R) (L x : Fin n → ℝ) :
    anisoValueChange a b L f x ≤ 2 * R := by
  refine anisoValueChange_le_of_forall (by linarith) fun y₁ hy₁ y₂ hy₂ ↦ ?_
  calc
    |f y₁ - f y₂| ≤ |f y₁| + |f y₂| := abs_sub _ _
    _ ≤ R + R := add_le_add (hf y₁ hy₁.1) (hf y₂ hy₂.1)
    _ = 2 * R := by ring

private lemma isBounded_affine_image {S : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (κ c : ℝ) (hf : Bornology.IsBounded (f '' S)) :
    Bornology.IsBounded ((fun y ↦ κ * f y + c) '' S) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hf
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨|κ| * r + |c|, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hry : |f y| ≤ r := by
    have hmem := hr ⟨y, hy, rfl⟩
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  calc
    |κ * f y + c| ≤ |κ * f y| + |c| := abs_add_le _ _
    _ = |κ| * |f y| + |c| := by rw [abs_mul]
    _ ≤ |κ| * r + |c| := add_le_add_left (mul_le_mul_of_nonneg_left hry (abs_nonneg κ)) _

/-- Theorem (Affine invariance with respect to `f`, `ex_article.tex:352-381`):
For any bounded function `f` on `closedBox a b` and any `κ, c ∈ ℝ`,
`VC_L(κ f + c, x) = |κ| * VC_L(f, x)` (stated for general anisotropic scales `L`). -/
theorem anisoValueChange_affine (a b L : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : Bornology.IsBounded (f '' closedBox a b)) (κ c : ℝ) (x : Fin n → ℝ) :
    anisoValueChange a b L (fun y ↦ κ * f y + c) x = |κ| * anisoValueChange a b L f x := by
  by_cases hκ : κ = 0
  · subst hκ
    simp only [zero_mul, zero_add, abs_zero]
    exact anisoValueChange_const a b L c x
  · have hbdd_f : Bornology.IsBounded (f '' (closedBox a b ∩ localBox x L)) :=
      hf.subset (Set.image_mono Set.inter_subset_left)
    have hbdd_af : Bornology.IsBounded
        ((fun y ↦ κ * f y + c) '' (closedBox a b ∩ localBox x L)) :=
      isBounded_affine_image κ c hbdd_f
    refine le_antisymm ?_ ?_
    · refine anisoValueChange_le_of_forall
        (mul_nonneg (abs_nonneg κ) (anisoValueChange_nonneg _ _ _ _ _)) fun y₁ hy₁ y₂ hy₂ ↦ ?_
      have heq : |(κ * f y₁ + c) - (κ * f y₂ + c)| = |κ| * |f y₁ - f y₂| := by
        rw [show (κ * f y₁ + c) - (κ * f y₂ + c) = κ * (f y₁ - f y₂) by ring, abs_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_anisoValueChange hf hy₁ hy₂) (abs_nonneg κ)
    · have hinv : anisoValueChange a b L f x ≤
          |κ|⁻¹ * anisoValueChange a b L (fun y ↦ κ * f y + c) x := by
        refine anisoValueChange_le_of_forall
          (mul_nonneg (inv_nonneg.mpr (abs_nonneg κ)) (anisoValueChange_nonneg _ _ _ _ _))
          fun y₁ hy₁ y₂ hy₂ ↦ ?_
        have hdist : |(κ * f y₁ + c) - (κ * f y₂ + c)| ≤
            anisoValueChange a b L (fun y ↦ κ * f y + c) x := by
          rw [anisoValueChange_def]
          simpa only [Real.dist_eq] using
            Metric.dist_le_diam_of_mem hbdd_af ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        have heq : |f y₁ - f y₂| = |κ|⁻¹ * |(κ * f y₁ + c) - (κ * f y₂ + c)| := by
          rw [show (κ * f y₁ + c) - (κ * f y₂ + c) = κ * (f y₁ - f y₂) by ring, abs_mul,
            inv_mul_cancel_left₀ (abs_ne_zero.mpr hκ)]
        rw [heq]
        exact mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (abs_nonneg κ))
      calc
        |κ| * anisoValueChange a b L f x
            ≤ |κ| * (|κ|⁻¹ * anisoValueChange a b L (fun y ↦ κ * f y + c) x) :=
              mul_le_mul_of_nonneg_left hinv (abs_nonneg κ)
        _ = anisoValueChange a b L (fun y ↦ κ * f y + c) x :=
            mul_inv_cancel_left₀ (abs_ne_zero.mpr hκ) _

/-- Isotropic affine invariance (`ex_article.tex:352-357`):
`valueChange a b L (fun y ↦ κ * f y + c) x = |κ| * valueChange a b L f x`. -/
theorem valueChange_affine (a b : Fin n → ℝ) (L : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : Bornology.IsBounded (f '' closedBox a b)) (κ c : ℝ) (x : Fin n → ℝ) :
    valueChange a b L (fun y ↦ κ * f y + c) x = |κ| * valueChange a b L f x := by
  rw [valueChange_def, valueChange_def]
  exact anisoValueChange_affine a b (fun _ ↦ L) hf κ c x

end BoundednessAndAffine

section UniquenessAndSymmetry

variable {n : ℕ}

/-- Pairwise difference set `{|f y₁ - f y₂| | y₁, y₂ ∈ closedBox a b ∩ localBox x L}`. -/
def valueChangeDiffSet (a b L : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Set ℝ :=
  {r : ℝ | ∃ y₁ ∈ closedBox a b ∩ localBox x L,
    ∃ y₂ ∈ closedBox a b ∩ localBox x L, |f y₁ - f y₂| = r}

lemma valueChangeDiffSet_def (a b L : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    valueChangeDiffSet a b L f x =
      {r : ℝ | ∃ y₁ ∈ closedBox a b ∩ localBox x L,
        ∃ y₂ ∈ closedBox a b ∩ localBox x L, |f y₁ - f y₂| = r} := by rfl

/-- Supremum (`IsLUB`) characterization of `anisoValueChange` when the local slice is nonempty and
`f` is bounded on `closedBox a b`. -/
theorem anisoValueChange_isLUB {a b L : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : Bornology.IsBounded (f '' closedBox a b))
    (hne : (closedBox a b ∩ localBox x L).Nonempty) :
    IsLUB (valueChangeDiffSet a b L f x) (anisoValueChange a b L f x) := by
  constructor
  · rintro r ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    exact abs_sub_le_anisoValueChange hf hy₁ hy₂
  · intro u hu
    obtain ⟨y₀, hy₀⟩ := hne
    have h0_mem : (0 : ℝ) ∈ valueChangeDiffSet a b L f x :=
      ⟨y₀, hy₀, y₀, hy₀, by simp only [sub_self, abs_zero]⟩
    have hu0 : 0 ≤ u := hu h0_mem
    refine anisoValueChange_le_of_forall hu0 fun y₁ hy₁ y₂ hy₂ ↦ ?_
    exact hu ⟨y₁, hy₁, y₂, hy₂, rfl⟩

/-- Theorem (Uniqueness of `VC`, `ex_article.tex:392-409`):
any two real numbers satisfying the `IsLUB` supremum specification over `valueChangeDiffSet`
are equal. -/
theorem anisoValueChange_unique {a b L : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {v₁ v₂ : ℝ}
    (h₁ : IsLUB (valueChangeDiffSet a b L f x) v₁)
    (h₂ : IsLUB (valueChangeDiffSet a b L f x) v₂) : v₁ = v₂ :=
  h₁.unique h₂

/-- Uniqueness for isotropic `valueChange`: if `v` is a least upper bound of
`valueChangeDiffSet a b (fun _ ↦ L) f x` (when the slice is nonempty and `f` is bounded),
then `v = valueChange a b L f x`. -/
theorem valueChange_eq_of_isLUB {a b : Fin n → ℝ} {L : ℝ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {v : ℝ}
    (hf : Bornology.IsBounded (f '' closedBox a b))
    (hne : (closedBox a b ∩ localBox x (fun _ ↦ L)).Nonempty)
    (hv : IsLUB (valueChangeDiffSet a b (fun _ ↦ L) f x) v) :
    v = valueChange a b L f x := by
  rw [valueChange_def]
  exact hv.unique (anisoValueChange_isLUB hf hne)

/-- Theorem (Symmetric invariance with respect to `x`, `ex_article.tex:415-443`, corrected with
box symmetry `a + b = 2 d`): if the domain box `closedBox a b` is symmetric about `d` and `f`
satisfies `f y = f (2 d - y)` on `closedBox a b`, then
`anisoValueChange a b L f x = anisoValueChange a b L f (2 d - x)`. -/
theorem anisoValueChange_symmetric {a b L d : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hsym_box : ∀ i, a i + b i = 2 * d i)
    (hsym_f : ∀ y ∈ closedBox a b, f y = f (fun i ↦ 2 * d i - y i))
    (x : Fin n → ℝ) :
    anisoValueChange a b L f x = anisoValueChange a b L f (fun i ↦ 2 * d i - x i) := by
  rw [anisoValueChange_def, anisoValueChange_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨y, ⟨hy_box, hy_loc⟩, rfl⟩
    have hy_mem_box : (fun i ↦ 2 * d i - y i) ∈ closedBox a b := mem_closedBox.mpr fun i ↦ by
      have hi := mem_closedBox.mp hy_box i
      exact ⟨by linarith [hsym_box i, hi.1, hi.2], by linarith [hsym_box i, hi.1, hi.2]⟩
    have hy_mem_loc : (fun i ↦ 2 * d i - y i) ∈ localBox (fun i ↦ 2 * d i - x i) L :=
      mem_localBox.mpr fun i ↦ by
        have hi := mem_localBox.mp hy_loc i
        exact ⟨by linarith [hi.1, hi.2], by linarith [hi.1, hi.2]⟩
    exact ⟨fun i ↦ 2 * d i - y i, ⟨hy_mem_box, hy_mem_loc⟩, (hsym_f y hy_box).symm⟩
  · rintro ⟨y, ⟨hy_box, hy_loc⟩, rfl⟩
    have hy_mem_box : (fun i ↦ 2 * d i - y i) ∈ closedBox a b := mem_closedBox.mpr fun i ↦ by
      have hi := mem_closedBox.mp hy_box i
      exact ⟨by linarith [hsym_box i, hi.1, hi.2], by linarith [hsym_box i, hi.1, hi.2]⟩
    have hy_mem_loc : (fun i ↦ 2 * d i - y i) ∈ localBox x L := mem_localBox.mpr fun i ↦ by
      have hi := mem_localBox.mp hy_loc i
      exact ⟨by linarith [hi.1, hi.2], by linarith [hi.1, hi.2]⟩
    exact ⟨fun i ↦ 2 * d i - y i, ⟨hy_mem_box, hy_mem_loc⟩, (hsym_f y hy_box).symm⟩

/-- Isotropic symmetric invariance (`ex_article.tex:415-420`, corrected with box symmetry). -/
theorem valueChange_symmetric {a b d : Fin n → ℝ} (L : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hsym_box : ∀ i, a i + b i = 2 * d i)
    (hsym_f : ∀ y ∈ closedBox a b, f y = f (fun i ↦ 2 * d i - y i))
    (x : Fin n → ℝ) :
    valueChange a b L f x = valueChange a b L f (fun i ↦ 2 * d i - x i) := by
  rw [valueChange_def, valueChange_def]
  exact anisoValueChange_symmetric hsym_box hsym_f x

end UniquenessAndSymmetry

section OneDimCalculus

/-- Convenience 1D scalar specialization of `valueChange` on domain `[a, b] ⊂ ℝ`. -/
noncomputable def valueChange1D (a b L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L (fun v ↦ f (v 0)) (fun _ ↦ x)

lemma valueChange1D_def (a b L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    valueChange1D a b L f x =
      valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L (fun v ↦ f (v 0)) (fun _ ↦ x) := by
  rfl

/-- Exact 1D diameter expression for `valueChange1D`:
`Metric.diam (f '' (Set.Icc a b ∩ Set.Icc (x - L / 2) (x + L / 2)))`. -/
lemma valueChange1D_eq_diam (a b L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    valueChange1D a b L f x =
      Metric.diam (f '' (Set.Icc a b ∩ Set.Icc (x - L / 2) (x + L / 2))) := by
  rw [valueChange1D_def, valueChange_eq_diam]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_inter_iff, mem_closedBox, mem_localBox]
  constructor
  · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
    exact ⟨v 0, ⟨hv1 0, hv2 0⟩, rfl⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨fun _ ↦ t, ⟨fun _ ↦ ht1, fun _ ↦ ht2⟩, rfl⟩

/-- Exact formula for `valueChange1D a b L f x` via the intersected interval:
`Metric.diam (f '' Set.Icc (max a (x - L / 2)) (min b (x + L / 2)))`. -/
lemma valueChange1D_eq_diam_Icc (a b L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    valueChange1D a b L f x =
      Metric.diam (f '' Set.Icc (max a (x - L / 2)) (min b (x + L / 2))) := by
  rw [valueChange1D_eq_diam, Set.Icc_inter_Icc]

lemma valueChange1D_nonneg (a b L : ℝ) (f : ℝ → ℝ) (x : ℝ) : 0 ≤ valueChange1D a b L f x :=
  valueChange_nonneg _ _ _ _ _

lemma valueChange1D_zero (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : valueChange1D a b 0 f x = 0 :=
  valueChange_zero _ _ _ _

lemma valueChange1D_le_of_forall {a b L : ℝ} {f : ℝ → ℝ} {x C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y₁ ∈ Set.Icc a b ∩ Set.Icc (x - L / 2) (x + L / 2),
      ∀ y₂ ∈ Set.Icc a b ∩ Set.Icc (x - L / 2) (x + L / 2), |f y₁ - f y₂| ≤ C) :
    valueChange1D a b L f x ≤ C := by
  rw [valueChange1D_eq_diam]
  refine Metric.diam_le_of_forall_dist_le hC ?_
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
  simpa only [Real.dist_eq] using h y₁ hy₁ y₂ hy₂

lemma abs_sub_le_valueChange1D {a b L : ℝ} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) {x y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Icc a b ∩ Set.Icc (x - L / 2) (x + L / 2))
    (hy₂ : y₂ ∈ Set.Icc a b ∩ Set.Icc (x - L / 2) (x + L / 2)) :
    |f y₁ - f y₂| ≤ valueChange1D a b L f x := by
  rw [valueChange1D_eq_diam]
  have hbdd : Bornology.IsBounded (f '' (Set.Icc a b ∩ Set.Icc (x - L / 2) (x + L / 2))) :=
    hf.subset (Set.image_mono Set.inter_subset_left)
  simpa only [Real.dist_eq] using Metric.dist_le_diam_of_mem hbdd ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩

/-- Exact formula for the 1D linear function `f(x) = x - 1` (`ex_article.tex:269`):
when `[x - L / 2, x + L / 2] ⊆ [a, b]` and `0 ≤ L`, `VC_L(fun t ↦ t - 1, x) = L`. -/
theorem valueChange_linear_sub_one_of_subset {a b L x : ℝ} (hL : 0 ≤ L)
    (hsub : Set.Icc (x - L / 2) (x + L / 2) ⊆ Set.Icc a b) :
    valueChange1D a b L (fun t ↦ t - 1) x = L := by
  rw [valueChange1D_eq_diam, Set.inter_eq_right.mpr hsub]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le hL ?_
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    rw [Real.dist_eq, show (y₁ - 1) - (y₂ - 1) = y₁ - y₂ by ring, abs_le]
    exact ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
  · have hbdd : Bornology.IsBounded
        ((fun t : ℝ ↦ t - 1) '' Set.Icc (x - L / 2) (x + L / 2)) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨|x| + L / 2 + 1, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h1 : |y| ≤ |x| + L / 2 := abs_le.mpr ⟨by linarith [hy.1, neg_abs_le x],
        by linarith [hy.2, le_abs_self x]⟩
      linarith [abs_sub y 1, show |(1 : ℝ)| = 1 by norm_num]
    have hlo : x - L / 2 ∈ Set.Icc (x - L / 2) (x + L / 2) := ⟨le_rfl, by linarith⟩
    have hhi : x + L / 2 ∈ Set.Icc (x - L / 2) (x + L / 2) := ⟨by linarith, le_rfl⟩
    have hd := Metric.dist_le_diam_of_mem hbdd ⟨x + L / 2, hhi, rfl⟩ ⟨x - L / 2, hlo, rfl⟩
    rw [Real.dist_eq, show (x + L / 2 - 1) - (x - L / 2 - 1) = L by ring,
      abs_of_nonneg hL] at hd
    exact hd

/-- General exact formula for `valueChange1D a b L (fun t ↦ t - 1) x` for arbitrary `a, b, L, x`. -/
theorem valueChange_linear_sub_one_eq (a b L x : ℝ) :
    valueChange1D a b L (fun t ↦ t - 1) x =
      max 0 (min b (x + L / 2) - max a (x - L / 2)) := by
  rw [valueChange1D_eq_diam_Icc]
  set p := max a (x - L / 2)
  set q := min b (x + L / 2)
  by_cases hpq : p ≤ q
  · rw [max_eq_right (sub_nonneg.mpr hpq)]
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hpq) ?_
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      rw [Real.dist_eq, show (y₁ - 1) - (y₂ - 1) = y₁ - y₂ by ring, abs_le]
      exact ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
    · have hbdd : Bornology.IsBounded ((fun t : ℝ ↦ t - 1) '' Set.Icc p q) := by
        refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨max |p| |q| + 1, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        have hyabs : |y| ≤ max |p| |q| := abs_le.mpr
          ⟨by linarith [hy.1, neg_abs_le p, le_max_left |p| |q|],
            by linarith [hy.2, le_abs_self q, le_max_right |p| |q|]⟩
        linarith [abs_sub y 1, show |(1 : ℝ)| = 1 by norm_num]
      have hd := Metric.dist_le_diam_of_mem hbdd ⟨q, ⟨hpq, le_rfl⟩, rfl⟩ ⟨p, ⟨le_rfl, hpq⟩, rfl⟩
      rw [Real.dist_eq, show (q - 1) - (p - 1) = q - p by ring,
        abs_of_nonneg (sub_nonneg.mpr hpq)] at hd
      exact hd
  · have hlt : q < p := lt_of_not_ge hpq
    rw [max_eq_left (sub_nonpos.mpr hlt.le), Set.Icc_eq_empty hpq, Set.image_empty,
      Metric.diam_empty]

private lemma valueChange1D_hasDerivWithinAt_littleO_bound {f : ℝ → ℝ} {f' a b x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) (hx₀ : x₀ ∈ Set.Icc a b) :
    ∃ (δ : ℝ), 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ∈ Set.Ioo 0 L₀,
      Bornology.IsBounded (f '' Set.Icc (max a (x₀ - L / 2)) (min b (x₀ + L / 2))) ∧
      abs (valueChange1D a b L f x₀ -
        (min b (x₀ + L / 2) - max a (x₀ - L / 2)) * |f'|) ≤ ε * L := by
  have hcont : ContinuousAt f x₀ := hf.continuousAt
  obtain ⟨δ₁, hδ₁, hbound⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  refine ⟨δ₁, hδ₁, fun ε hε ↦ ?_⟩
  have hlo := (hasDerivAt_iff_isLittleO.mp hf).bound (div_pos hε zero_lt_two)
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨δ₂, hδ₂, hrem⟩ := hlo
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun L hL ↦ ?_⟩
  have hL_pos : 0 < L := hL.1
  have hL_lt₁ : L < δ₁ := lt_of_lt_of_le hL.2 (min_le_left _ _)
  have hL_lt₂ : L < δ₂ := lt_of_lt_of_le hL.2 (min_le_right _ _)
  set p := max a (x₀ - L / 2)
  set q := min b (x₀ + L / 2)
  have hp_le : p ≤ x₀ := max_le hx₀.1 (by linarith)
  have hq_ge : x₀ ≤ q := le_min hx₀.2 (by linarith)
  have hdist_sub : ∀ y ∈ Set.Icc p q, dist y x₀ ≤ L / 2 := fun y hy ↦ by
    rw [Real.dist_eq, abs_le]
    have hp1 : x₀ - L / 2 ≤ p := le_max_right _ _
    have hq1 : q ≤ x₀ + L / 2 := min_le_right _ _
    exact ⟨by linarith [hy.1, hp1], by linarith [hy.2, hq1]⟩
  have hbdd : Bornology.IsBounded (f '' Set.Icc p q) := by
    refine (Metric.isBounded_iff_subset_closedBall (f x₀)).mpr ⟨1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall]
    exact (hbound (lt_of_le_of_lt (hdist_sub y hy) (by linarith))).le
  refine ⟨hbdd, ?_⟩
  have hrem_y : ∀ y ∈ Set.Icc p q, |f y - f x₀ - f' * (y - x₀)| ≤ (ε / 2) * |y - x₀| := by
    intro y hy
    have hlt2 : dist y x₀ < δ₂ := lt_of_le_of_lt (hdist_sub y hy) (by linarith)
    simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (y - x₀) f'] using hrem hlt2
  have hupper : valueChange1D a b L f x₀ ≤ (q - p) * |f'| + ε * L := by
    rw [valueChange1D_eq_diam_Icc]
    refine Metric.diam_le_of_forall_dist_le
      (add_nonneg (mul_nonneg (sub_nonneg.mpr (le_trans hp_le hq_ge)) (abs_nonneg _))
        (mul_nonneg hε.le hL_pos.le)) ?_
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    rw [Real.dist_eq]
    have hr1 := hrem_y y₁ hy₁
    have hr2 := hrem_y y₂ hy₂
    have hy1_half : |y₁ - x₀| ≤ L / 2 := by simpa only [Real.dist_eq] using hdist_sub y₁ hy₁
    have hy2_half : |y₂ - x₀| ≤ L / 2 := by simpa only [Real.dist_eq] using hdist_sub y₂ hy₂
    have hy_diff : |y₁ - y₂| ≤ q - p := abs_le.mpr
      ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
    calc
      |f y₁ - f y₂|
          = |(f' * (y₁ - y₂)) + ((f y₁ - f x₀ - f' * (y₁ - x₀)) -
              (f y₂ - f x₀ - f' * (y₂ - x₀)))| := by ring_nf
      _ ≤ |f' * (y₁ - y₂)| +
            |(f y₁ - f x₀ - f' * (y₁ - x₀)) - (f y₂ - f x₀ - f' * (y₂ - x₀))| := abs_add_le _ _
      _ ≤ |f'| * |y₁ - y₂| +
            (|f y₁ - f x₀ - f' * (y₁ - x₀)| + |f y₂ - f x₀ - f' * (y₂ - x₀)|) := by
          rw [abs_mul]; exact add_le_add le_rfl (abs_sub _ _)
      _ ≤ |f'| * (q - p) + ((ε / 2) * (L / 2) + (ε / 2) * (L / 2)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hy_diff (abs_nonneg _)) (add_le_add ?_ ?_)
          · exact hr1.trans (mul_le_mul_of_nonneg_left hy1_half (by positivity))
          · exact hr2.trans (mul_le_mul_of_nonneg_left hy2_half (by positivity))
      _ ≤ (q - p) * |f'| + ε * L := by
          have : (ε / 2) * (L / 2) + (ε / 2) * (L / 2) = ε * L / 2 := by ring
          linarith [mul_pos hε hL_pos]
  have hlower : (q - p) * |f'| - ε * L ≤ valueChange1D a b L f x₀ := by
    have hp_mem : p ∈ Set.Icc p q := ⟨le_rfl, le_trans hp_le hq_ge⟩
    have hq_mem : q ∈ Set.Icc p q := ⟨le_trans hp_le hq_ge, le_rfl⟩
    have hdiam : |f q - f p| ≤ valueChange1D a b L f x₀ := by
      rw [valueChange1D_eq_diam_Icc]
      simpa only [Real.dist_eq] using
        Metric.dist_le_diam_of_mem hbdd ⟨q, hq_mem, rfl⟩ ⟨p, hp_mem, rfl⟩
    have hrp := hrem_y p hp_mem
    have hrq := hrem_y q hq_mem
    have hp_half : |p - x₀| ≤ L / 2 := by simpa only [Real.dist_eq] using hdist_sub p hp_mem
    have hq_half : |q - x₀| ≤ L / 2 := by simpa only [Real.dist_eq] using hdist_sub q hq_mem
    have htri : |f' * (q - p)| ≤ |f q - f p| +
        (|f q - f x₀ - f' * (q - x₀)| + |f p - f x₀ - f' * (p - x₀)|) := by
      calc
        |f' * (q - p)|
            = |(f q - f p) - ((f q - f x₀ - f' * (q - x₀)) -
                (f p - f x₀ - f' * (p - x₀)))| := by ring_nf
        _ ≤ |f q - f p| +
              |(f q - f x₀ - f' * (q - x₀)) - (f p - f x₀ - f' * (p - x₀))| := abs_sub _ _
        _ ≤ |f q - f p| +
              (|f q - f x₀ - f' * (q - x₀)| + |f p - f x₀ - f' * (p - x₀)|) :=
            add_le_add le_rfl (abs_sub _ _)
    have hprod : |f' * (q - p)| = (q - p) * |f'| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (le_trans hp_le hq_ge)), mul_comm]
    have hrem_sum : |f q - f x₀ - f' * (q - x₀)| + |f p - f x₀ - f' * (p - x₀)| ≤ ε * L := by
      have h1 : |f q - f x₀ - f' * (q - x₀)| ≤ (ε / 2) * (L / 2) :=
        hrq.trans (mul_le_mul_of_nonneg_left hq_half (by positivity))
      have h2 : |f p - f x₀ - f' * (p - x₀)| ≤ (ε / 2) * (L / 2) :=
        hrp.trans (mul_le_mul_of_nonneg_left hp_half (by positivity))
      have : (ε / 2) * (L / 2) + (ε / 2) * (L / 2) = ε * L / 2 := by ring
      linarith [mul_pos hε hL_pos]
    linarith [htri, hprod, hdiam, hrem_sum]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Corrected and strengthened 1D right-hand derivative Proposition (`ex_article.tex:223-253`):
for any function `f` differentiable at an interior point `x₀ ∈ Set.Ioo a b` with derivative `f'`,
the right-hand derivative of `L ↦ valueChange1D a b L f x₀` at `L = 0` equals `|f'|`
(not `f'` as stated without absolute value in the paper). -/
theorem hasDerivWithinAt_valueChange_Ioi_zero_of_mem_Ioo {f : ℝ → ℝ} {f' a b x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) (hx₀ : x₀ ∈ Set.Ioo a b) :
    HasDerivWithinAt (fun L ↦ valueChange1D a b L f x₀) |f'| (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0), Metric.tendsto_nhdsWithin_nhds]
  obtain ⟨δ, _, hmain⟩ :=
    valueChange1D_hasDerivWithinAt_littleO_bound hf (Set.Ioo_subset_Icc_self hx₀)
  intro ε hε
  obtain ⟨L₀, hL₀, hbound⟩ := hmain (ε / 2) (div_pos hε zero_lt_two)
  refine ⟨min L₀ (2 * min (x₀ - a) (b - x₀)),
    lt_min hL₀ (mul_pos zero_lt_two (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))), ?_⟩
  intro L hL_mem hL_dist
  have hL_pos : 0 < L := hL_mem
  have hL_norm : L < min L₀ (2 * min (x₀ - a) (b - x₀)) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hL_pos] using hL_dist
  have hL_L0 : L < L₀ := lt_of_lt_of_le hL_norm (min_le_left _ _)
  have hL_box : L < 2 * min (x₀ - a) (b - x₀) := lt_of_lt_of_le hL_norm (min_le_right _ _)
  have ha_le : a ≤ x₀ - L / 2 := by
    linarith [lt_of_lt_of_le hL_box (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)]
  have hb_ge : x₀ + L / 2 ≤ b := by
    linarith [lt_of_lt_of_le hL_box (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)]
  have hwidth : min b (x₀ + L / 2) - max a (x₀ - L / 2) = L := by
    rw [min_eq_right hb_ge, max_eq_right ha_le]
    ring
  have hvc_bd := (hbound L ⟨hL_pos, hL_L0⟩).2
  rw [hwidth] at hvc_bd
  rw [Real.dist_eq, slope_def_field, sub_zero, valueChange1D_zero, sub_zero]
  rw [show valueChange1D a b L f x₀ / L - |f'| = (valueChange1D a b L f x₀ - L * |f'|) / L by
    field_simp [hL_pos.ne']]
  rw [abs_div, abs_of_pos hL_pos, div_lt_iff₀ hL_pos]
  linarith [mul_pos hε hL_pos]

/-- Left-endpoint correction to `ex_article.tex:223-225`: at `x₀ = a` (with `a < b`), the
right-hand derivative of `L ↦ valueChange1D a b L f a` at `L = 0` equals `|f'| / 2`. -/
theorem hasDerivWithinAt_valueChange_Ioi_zero_of_left_endpoint {f : ℝ → ℝ} {f' a b : ℝ}
    (hf : HasDerivAt f f' a) (hab : a < b) :
    HasDerivWithinAt (fun L ↦ valueChange1D a b L f a) (|f'| / 2) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0), Metric.tendsto_nhdsWithin_nhds]
  obtain ⟨δ, _, hmain⟩ := valueChange1D_hasDerivWithinAt_littleO_bound hf ⟨le_rfl, hab.le⟩
  intro ε hε
  obtain ⟨L₀, hL₀, hbound⟩ := hmain (ε / 2) (div_pos hε zero_lt_two)
  refine ⟨min L₀ (2 * (b - a)), lt_min hL₀ (mul_pos zero_lt_two (sub_pos.mpr hab)), ?_⟩
  intro L hL_mem hL_dist
  have hL_pos : 0 < L := hL_mem
  have hL_norm : L < min L₀ (2 * (b - a)) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hL_pos] using hL_dist
  have hL_L0 : L < L₀ := lt_of_lt_of_le hL_norm (min_le_left _ _)
  have hL_box : L < 2 * (b - a) := lt_of_lt_of_le hL_norm (min_le_right _ _)
  have hwidth : min b (a + L / 2) - max a (a - L / 2) = L / 2 := by
    rw [min_eq_right (by linarith : a + L / 2 ≤ b), max_eq_left (by linarith : a - L / 2 ≤ a)]
    ring
  have hvc_bd := (hbound L ⟨hL_pos, hL_L0⟩).2
  rw [hwidth] at hvc_bd
  rw [Real.dist_eq, slope_def_field, sub_zero, valueChange1D_zero, sub_zero]
  rw [show valueChange1D a b L f a / L - |f'| / 2 =
      (valueChange1D a b L f a - (L / 2) * |f'|) / L by field_simp [hL_pos.ne']]
  rw [abs_div, abs_of_pos hL_pos, div_lt_iff₀ hL_pos]
  linarith [mul_pos hε hL_pos]

/-- Right-endpoint correction to `ex_article.tex:223-225`: at `x₀ = b` (with `a < b`), the
right-hand derivative of `L ↦ valueChange1D a b L f b` at `L = 0` equals `|f'| / 2`. -/
theorem hasDerivWithinAt_valueChange_Ioi_zero_of_right_endpoint {f : ℝ → ℝ} {f' a b : ℝ}
    (hf : HasDerivAt f f' b) (hab : a < b) :
    HasDerivWithinAt (fun L ↦ valueChange1D a b L f b) (|f'| / 2) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0), Metric.tendsto_nhdsWithin_nhds]
  obtain ⟨δ, _, hmain⟩ := valueChange1D_hasDerivWithinAt_littleO_bound hf ⟨hab.le, le_rfl⟩
  intro ε hε
  obtain ⟨L₀, hL₀, hbound⟩ := hmain (ε / 2) (div_pos hε zero_lt_two)
  refine ⟨min L₀ (2 * (b - a)), lt_min hL₀ (mul_pos zero_lt_two (sub_pos.mpr hab)), ?_⟩
  intro L hL_mem hL_dist
  have hL_pos : 0 < L := hL_mem
  have hL_norm : L < min L₀ (2 * (b - a)) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hL_pos] using hL_dist
  have hL_L0 : L < L₀ := lt_of_lt_of_le hL_norm (min_le_left _ _)
  have hL_box : L < 2 * (b - a) := lt_of_lt_of_le hL_norm (min_le_right _ _)
  have hwidth : min b (b + L / 2) - max a (b - L / 2) = L / 2 := by
    rw [min_eq_left (by linarith : b ≤ b + L / 2), max_eq_right (by linarith : a ≤ b - L / 2)]
    ring
  have hvc_bd := (hbound L ⟨hL_pos, hL_L0⟩).2
  rw [hwidth] at hvc_bd
  rw [Real.dist_eq, slope_def_field, sub_zero, valueChange1D_zero, sub_zero]
  rw [show valueChange1D a b L f b / L - |f'| / 2 =
      (valueChange1D a b L f b - (L / 2) * |f'|) / L by field_simp [hL_pos.ne']]
  rw [abs_div, abs_of_pos hL_pos, div_lt_iff₀ hL_pos]
  linarith [mul_pos hε hL_pos]

end OneDimCalculus

section MotivationExamples

/-- Three-dimensional linear objective from Example 1 (`ex_article.tex:140-144`):
`f_κ(x, y, z) = κ (x + y + z)`. -/
def threeDimLinear (κ : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  κ * (v 0 + v 1 + v 2)

/-- Definitional unfolding of `threeDimLinear`. -/
lemma threeDimLinear_def (κ : ℝ) (v : Fin 3 → ℝ) :
    threeDimLinear κ v = κ * (v 0 + v 1 + v 2) := by rfl

/-- Pointwise evaluation of `threeDimLinear`. -/
@[simp, grind =]
lemma threeDimLinear_apply (κ : ℝ) (v : Fin 3 → ℝ) :
    threeDimLinear κ v = κ * (v 0 + v 1 + v 2) := by rfl

/-- Exact Value Change of the 3D linear function `κ(x + y + z)` on `[-1, 1]^3` when the local
box `localBox x (fun _ ↦ L)` stays inside `[-1, 1]^3`: `VC_L(f_κ, x) = 3 * |κ| * L`. -/
theorem valueChange_threeDimLinear_of_subset (κ : ℝ) {L : ℝ} (hL : 0 ≤ L) {x : Fin 3 → ℝ}
    (hsub : localBox x (fun _ ↦ L) ⊆ closedBox (fun _ ↦ -1) (fun _ ↦ 1)) :
    valueChange (fun _ : Fin 3 ↦ -1) (fun _ : Fin 3 ↦ 1) L (threeDimLinear κ) x =
      3 * |κ| * L := by
  rw [valueChange_eq_diam, Set.inter_eq_right.mpr hsub]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    rw [mem_localBox] at hy₁ hy₂
    have hdiff : threeDimLinear κ y₁ - threeDimLinear κ y₂ =
        κ * ((y₁ 0 - y₂ 0) + (y₁ 1 - y₂ 1) + (y₁ 2 - y₂ 2)) := by
      simp only [threeDimLinear]; ring
    rw [Real.dist_eq, hdiff, abs_mul]
    have h0 : |y₁ 0 - y₂ 0| ≤ L := abs_le.mpr
      ⟨by linarith [(hy₁ 0).1, (hy₂ 0).2], by linarith [(hy₁ 0).2, (hy₂ 0).1]⟩
    have h1 : |y₁ 1 - y₂ 1| ≤ L := abs_le.mpr
      ⟨by linarith [(hy₁ 1).1, (hy₂ 1).2], by linarith [(hy₁ 1).2, (hy₂ 1).1]⟩
    have h2 : |y₁ 2 - y₂ 2| ≤ L := abs_le.mpr
      ⟨by linarith [(hy₁ 2).1, (hy₂ 2).2], by linarith [(hy₁ 2).2, (hy₂ 2).1]⟩
    have hsum : |(y₁ 0 - y₂ 0) + (y₁ 1 - y₂ 1) + (y₁ 2 - y₂ 2)| ≤ 3 * L := by
      calc
        |(y₁ 0 - y₂ 0) + (y₁ 1 - y₂ 1) + (y₁ 2 - y₂ 2)|
            ≤ |(y₁ 0 - y₂ 0) + (y₁ 1 - y₂ 1)| + |y₁ 2 - y₂ 2| := abs_add_le _ _
        _ ≤ (|y₁ 0 - y₂ 0| + |y₁ 1 - y₂ 1|) + |y₁ 2 - y₂ 2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ L + L + L := add_le_add (add_le_add h0 h1) h2
        _ = 3 * L := by ring
    calc
      |κ| * |(y₁ 0 - y₂ 0) + (y₁ 1 - y₂ 1) + (y₁ 2 - y₂ 2)| ≤ |κ| * (3 * L) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg κ)
      _ = 3 * |κ| * L := by ring
  · have hbdd : Bornology.IsBounded (threeDimLinear κ '' localBox x fun _ ↦ L) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr
        ⟨|κ| * (|x 0| + |x 1| + |x 2| + 3 * (L / 2)), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_localBox] at hy
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, threeDimLinear, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
      have hb : ∀ i : Fin 3, |y i| ≤ |x i| + L / 2 := fun i ↦ abs_le.mpr
        ⟨by linarith [(hy i).1, neg_abs_le (x i)], by linarith [(hy i).2, le_abs_self (x i)]⟩
      calc
        |y 0 + y 1 + y 2| ≤ |y 0 + y 1| + |y 2| := abs_add_le _ _
        _ ≤ |y 0| + |y 1| + |y 2| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (|x 0| + L / 2 + (|x 1| + L / 2)) + (|x 2| + L / 2) :=
            add_le_add (add_le_add (hb 0) (hb 1)) (hb 2)
        _ = |x 0| + |x 1| + |x 2| + 3 * (L / 2) := by ring
    let yLo : Fin 3 → ℝ := fun i ↦ x i - L / 2
    let yHi : Fin 3 → ℝ := fun i ↦ x i + L / 2
    have hLo : yLo ∈ localBox x fun _ ↦ L := mem_localBox.mpr fun _ ↦
      ⟨le_rfl, by dsimp [yLo]; linarith⟩
    have hHi : yHi ∈ localBox x fun _ ↦ L := mem_localBox.mpr fun _ ↦
      ⟨by dsimp [yHi]; linarith, le_rfl⟩
    have hd := Metric.dist_le_diam_of_mem hbdd ⟨yHi, hHi, rfl⟩ ⟨yLo, hLo, rfl⟩
    have hcalc : |threeDimLinear κ yHi - threeDimLinear κ yLo| = 3 * |κ| * L := by
      have heq : threeDimLinear κ yHi - threeDimLinear κ yLo = κ * (3 * L) := by
        simp only [threeDimLinear, yHi, yLo]; ring
      rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hL)]
      ring
    simpa only [Real.dist_eq, hcalc] using hd

/-- Slope comparison for Example 1 (`κ = 1` vs `κ = 10` on `[-1, 1]^3`): `κ = 10` gives
`10`-fold larger local Value Change than `κ = 1` (`30 * L` vs `3 * L`). -/
theorem valueChange_threeDimLinear_one_lt_ten {L : ℝ} (hL : 0 < L) {x : Fin 3 → ℝ}
    (hsub : localBox x (fun _ ↦ L) ⊆ closedBox (fun _ ↦ -1) (fun _ ↦ 1)) :
    valueChange (fun _ : Fin 3 ↦ -1) (fun _ : Fin 3 ↦ 1) L (threeDimLinear 1) x <
      valueChange (fun _ : Fin 3 ↦ -1) (fun _ : Fin 3 ↦ 1) L (threeDimLinear 10) x := by
  rw [valueChange_threeDimLinear_of_subset 1 hL.le hsub,
    valueChange_threeDimLinear_of_subset 10 hL.le hsub]
  simp only [abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  linarith

/-- First piecewise objective `f₁` from Example 2 (`ex_article.tex:168-176`):
`2x + 2` for `x ≤ 0` and `0` for `x > 0`. -/
noncomputable def pwFunc1 (x : ℝ) : ℝ :=
  if x ≤ 0 then 2 * x + 2 else 0

/-- Second piecewise objective `f₂` from Example 2 (`ex_article.tex:168-176`):
`2x + 2` for `x ≤ 0` and `-x + 1` for `x > 0`. -/
noncomputable def pwFunc2 (x : ℝ) : ℝ :=
  if x ≤ 0 then 2 * x + 2 else -x + 1

private lemma valueChange1D_linear_subBox {a b L x c d : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc (x - L / 2) (x + L / 2), f t = c * t + d)
    (hsub : Set.Icc (x - L / 2) (x + L / 2) ⊆ Set.Icc a b) :
    valueChange1D a b L f x = |c| * L := by
  rw [valueChange1D_eq_diam, Set.inter_eq_right.mpr hsub]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (mul_nonneg (abs_nonneg c) hL) ?_
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    rw [Real.dist_eq, hf y₁ hy₁, hf y₂ hy₂,
      show (c * y₁ + d) - (c * y₂ + d) = c * (y₁ - y₂) by ring, abs_mul]
    have hdiff : |y₁ - y₂| ≤ L := abs_le.mpr
      ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
    exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg c)
  · have hbdd : Bornology.IsBounded (f '' Set.Icc (x - L / 2) (x + L / 2)) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr
        ⟨|c| * (|x| + L / 2) + |d|, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hf y hy]
      have hyabs : |y| ≤ |x| + L / 2 := abs_le.mpr
        ⟨by linarith [hy.1, neg_abs_le x], by linarith [hy.2, le_abs_self x]⟩
      calc
        |c * y + d| ≤ |c * y| + |d| := abs_add_le _ _
        _ = |c| * |y| + |d| := by rw [abs_mul]
        _ ≤ |c| * (|x| + L / 2) + |d| :=
            add_le_add_left (mul_le_mul_of_nonneg_left hyabs (abs_nonneg c)) _
    have hlo : x - L / 2 ∈ Set.Icc (x - L / 2) (x + L / 2) := ⟨le_rfl, by linarith⟩
    have hhi : x + L / 2 ∈ Set.Icc (x - L / 2) (x + L / 2) := ⟨by linarith, le_rfl⟩
    have hd := Metric.dist_le_diam_of_mem hbdd ⟨x + L / 2, hhi, rfl⟩ ⟨x - L / 2, hlo, rfl⟩
    rw [Real.dist_eq, hf (x + L / 2) hhi, hf (x - L / 2) hlo,
      show (c * (x + L / 2) + d) - (c * (x - L / 2) + d) = c * L by ring,
      abs_mul, abs_of_nonneg hL] at hd
    exact hd

/-- Value Change of `pwFunc1` and `pwFunc2` on the left segment `[-1.5, -0.5]` for small scale
`L ∈ [0, 1]`: both equal `2 * L` (matching the peak at `0.04` for `L = 0.01` in Fig. 3). -/
theorem valueChange_pwFunc1_left {L x : ℝ} (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hx : x ∈ Set.Icc (-3 / 2 : ℝ) (-1 / 2)) :
    valueChange1D (-2) 2 L pwFunc1 x = 2 * L ∧ valueChange1D (-2) 2 L pwFunc2 x = 2 * L := by
  have hsub : Set.Icc (x - L / 2) (x + L / 2) ⊆ Set.Icc (-2 : ℝ) 2 := fun y hy ↦
    ⟨by linarith [hx.1, hy.1, hL1], by linarith [hx.2, hy.2, hL1]⟩
  have h1 : ∀ t ∈ Set.Icc (x - L / 2) (x + L / 2), pwFunc1 t = 2 * t + 2 := fun t ht ↦ by
    have ht0 : t ≤ 0 := by linarith [ht.2, hx.2, hL1]
    rw [pwFunc1]; split_ifs; rfl
  have h2 : ∀ t ∈ Set.Icc (x - L / 2) (x + L / 2), pwFunc2 t = 2 * t + 2 := fun t ht ↦ by
    have ht0 : t ≤ 0 := by linarith [ht.2, hx.2, hL1]
    rw [pwFunc2]; split_ifs; rfl
  refine ⟨?_, ?_⟩
  · simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      valueChange1D_linear_subBox hL pwFunc1 h1 hsub
  · simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      valueChange1D_linear_subBox hL pwFunc2 h2 hsub

/-- Value Change of `pwFunc1` and `pwFunc2` on the right segment `[0.5, 1.5]` for small scale
`L ∈ [0, 1)`: `pwFunc1` has `VC = 0` while `pwFunc2` has `VC = L` (matching the peaks at `0` and
`0.02` for `L = 0.01` in Fig. 3). -/
theorem valueChange_pwFunc_right {L x : ℝ} (hL : 0 ≤ L) (hL1 : L < 1)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    valueChange1D (-2) 2 L pwFunc1 x = 0 ∧ valueChange1D (-2) 2 L pwFunc2 x = L := by
  have hsub : Set.Icc (x - L / 2) (x + L / 2) ⊆ Set.Icc (-2 : ℝ) 2 := fun y hy ↦
    ⟨by linarith [hx.1, hy.1, hL1], by linarith [hx.2, hy.2, hL1]⟩
  have h1 : ∀ t ∈ Set.Icc (x - L / 2) (x + L / 2), pwFunc1 t = 0 * t + 0 := fun t ht ↦ by
    have ht0 : ¬ t ≤ 0 := by linarith [ht.1, hx.1, hL1]
    rw [pwFunc1]; split_ifs; simp only [zero_mul, add_zero]
  have h2 : ∀ t ∈ Set.Icc (x - L / 2) (x + L / 2), pwFunc2 t = (-1) * t + 1 := fun t ht ↦ by
    have ht0 : ¬ t ≤ 0 := by linarith [ht.1, hx.1, hL1]
    rw [pwFunc2]; split_ifs; ring
  refine ⟨?_, ?_⟩
  · simpa only [abs_zero, zero_mul] using valueChange1D_linear_subBox hL pwFunc1 h1 hsub
  · simpa only [abs_neg, abs_one, one_mul] using valueChange1D_linear_subBox hL pwFunc2 h2 hsub

end MotivationExamples

end Papers.arxiv_2508_20290
