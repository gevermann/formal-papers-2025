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

public import PaperLib.Analysis.LipschitzFree.GroupAction

/-!
# Invariance, Almost-Invariance, and Directional Growth on Pointed Lipschitz Spaces

This module develops `G`-invariant and `δ`-almost-invariant pointed Lipschitz maps in
`LipZeroMap M o X` ($\mathrm{Lip}_0(M, X)$) for groups acting by isometries on pointed pseudometric
and metric spaces, directional growth functionals, and optimal Lipschitz norms of homomorphisms.

## Main declarations

* `Papers.arxiv_2506_06770.IsInvariant`, `Papers.arxiv_2506_06770.IsAlmostInvariant`,
  `Papers.arxiv_2506_06770.isAlmostInvariant_zero_iff`,
  `Papers.arxiv_2506_06770.isInvariant_iff_forall_pos_isAlmostInvariant`,
  `Papers.arxiv_2506_06770.isAlmostInvariant_two_mul_norm`.
* `Papers.arxiv_2506_06770.IsAlmostInvariant.abs_smul_sub_sub_le`,
  `Papers.arxiv_2506_06770.tfae_isAlmostInvariant`,
  `Papers.arxiv_2506_06770.tfae_isInvariant`.
* `Papers.arxiv_2506_06770.isInvariant_iff_map_mul`,
  `Papers.arxiv_2506_06770.IsInvariant.toAddMonoidHom`,
  `Papers.arxiv_2506_06770.ofAddMonoidHom`,
  `Papers.arxiv_2506_06770.isInvariant_ofAddMonoidHom`,
  `Papers.arxiv_2506_06770.norm_ofAddMonoidHom_le`.
* `Papers.arxiv_2506_06770.upperDirGrowth`, `Papers.arxiv_2506_06770.lowerDirGrowth`,
  `Papers.arxiv_2506_06770.meanDirGrowth`,
  `Papers.arxiv_2506_06770.IsAlmostInvariant.upperDirGrowth_sub_lowerDirGrowth_le`,
  `Papers.arxiv_2506_06770.IsAlmostInvariant.abs_sub_meanDirGrowth_le`,
  `Papers.arxiv_2506_06770.isAlmostInvariant_iff_upperDirGrowth_sub_lowerDirGrowth_le`.
* `Papers.arxiv_2506_06770.sSup_edist_div_eq_sSup_edist_one`,
  `Papers.arxiv_2506_06770.isLipschitz_ofMul_iff_bddAbove`,
  `Papers.arxiv_2506_06770.bddAbove_image_abs_div_dist_one`,
  `Papers.arxiv_2506_06770.norm_eq_sSup_abs_div_dist_one`,
  `Papers.arxiv_2506_06770.IsInvariant.norm_eq_sSup_abs_div_dist_one`.

## Source correspondence

Corresponds to `clanek.tex` (`arXiv:2506.06770v1`):
* `\label{que:KYDLip}` — `IsInvariant`, `IsAlmostInvariant`,
  `isInvariant_iff_isContragredientInvariant_dualEquiv_symm`,
  `isAlmostInvariant_iff_isContragredientAlmostInvariant_dualEquiv_symm`.
* `\label{lma:LipDeltaInv}` — `IsAlmostInvariant.abs_smul_sub_sub_le`,
  `isAlmostInvariant_iff_forall_abs_smul_sub_sub_le`,
  `isAlmostInvariant_iff_forall_lipschitzWith_sub_smul`,
  `isAlmostInvariant_iff_forall_lipschitzWith_smul_sub`,
  `isAlmostInvariant_iff_forall_abs_prod_smul_sub_sum_le`,
  `tfae_isAlmostInvariant`.
* `\label{cor:LipInv}` — `isInvariant_iff_forall_exists_const_sub_smul`,
  `isInvariant_iff_forall_sub_smul_eq`,
  `isInvariant_iff_forall_exists_const_smul_sub`,
  `isInvariant_iff_forall_smul_sub_eq`,
  `isInvariant_iff_exists_addMonoidHom_smul`, `tfae_isInvariant`.
* `\label{cor:InvForLeftTranslation}` — `isInvariant_iff_map_mul`,
  `isInvariant_iff_exists_addMonoidHom`, `IsInvariant.toAddMonoidHom`,
  `ofAddMonoidHom`, `isInvariant_ofAddMonoidHom`,
  `norm_ofAddMonoidHom_le`.
* `\label{rem:everythingIsDeltaInv}` — `isAlmostInvariant_two_mul_norm`.
* `\label{prop:meanProps}` — `upperDirGrowth`, `lowerDirGrowth`,
  `meanDirGrowth`, `bddAbove_range_dirGrowth`,
  `bddBelow_range_dirGrowth`, `upperDirGrowth_inv`,
  `lowerDirGrowth_inv`, `meanDirGrowth_inv`,
  `IsAlmostInvariant.upperDirGrowth_sub_lowerDirGrowth_le`,
  `IsAlmostInvariant.meanDirGrowth_bounds`,
  `IsAlmostInvariant.abs_sub_meanDirGrowth_le`.
* `\label{prop:deltaInvEquivToDeltaC}` —
  `isAlmostInvariant_iff_upperDirGrowth_sub_lowerDirGrowth_le`.
* `\label{lma:LNforHomo}` — `sSup_edist_div_eq_sSup_edist_one`,
  `isLipschitz_ofMul_iff_bddAbove`, `bddAbove_image_abs_div_dist_one`,
  `norm_eq_sSup_abs_div_dist_one`,
  `IsInvariant.norm_eq_sSup_abs_div_dist_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_06770

open Metric Set
open scoped BigOperators ENNReal NNReal

private lemma tfae_four {P₁ P₂ P₃ P₄ : Prop}
    (h₂ : P₁ ↔ P₂) (h₃ : P₁ ↔ P₃) (h₄ : P₁ ↔ P₄) : List.TFAE [P₁, P₂, P₃, P₄] := by
  have heq : ∀ P ∈ [P₁, P₂, P₃, P₄], P ↔ P₁ := by
    intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl; exacts [Iff.rfl, h₂.symm, h₃.symm, h₄.symm]
  exact fun a ha b hb ↦ (heq a ha).trans (heq b hb).symm

/-! ### 1. Invariance and `δ`-Almost-Invariance on `LipZeroMap M o X` -/

section InvarianceSeminormed

/-- `f : LipZeroMap M o X` is `G`-invariant under `(g • f) x = f (g⁻¹ • x) - f (g⁻¹ • o)` if
`g • f = f` for every `g : G`. -/
def IsInvariant (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Group G] [MulAction G M] [IsIsometricSMul G M] (f : LipZeroMap M o X) : Prop :=
  ∀ g : G, g • f = f

theorem isInvariant_def (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Group G] [MulAction G M] [IsIsometricSMul G M] (f : LipZeroMap M o X) :
    IsInvariant G f = ∀ g : G, g • f = f := rfl

@[simp, grind =]
theorem isInvariant_iff {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M}
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Group G] [MulAction G M] [IsIsometricSMul G M] {f : LipZeroMap M o X} :
    IsInvariant G f ↔ ∀ g : G, g • f = f := Iff.rfl

/-- `f : LipZeroMap M o X` is `δ`-almost-invariant if `‖g • f - f‖ ≤ δ` for every `g : G`. -/
def IsAlmostInvariant (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Group G] [MulAction G M] [IsIsometricSMul G M] (δ : ℝ) (f : LipZeroMap M o X) : Prop :=
  ∀ g : G, ‖g • f - f‖ ≤ δ

theorem isAlmostInvariant_def (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Group G] [MulAction G M] [IsIsometricSMul G M] (δ : ℝ) (f : LipZeroMap M o X) :
    IsAlmostInvariant G δ f = ∀ g : G, ‖g • f - f‖ ≤ δ := rfl

@[simp, grind =]
theorem isAlmostInvariant_iff {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M}
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Group G] [MulAction G M] [IsIsometricSMul G M] {δ : ℝ} {f : LipZeroMap M o X} :
    IsAlmostInvariant G δ f ↔ ∀ g : G, ‖g • f - f‖ ≤ δ := Iff.rfl

variable {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M}
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [Group G] [MulAction G M] [IsIsometricSMul G M]

/-- Applying `g : G` to a `G`-invariant map `f` returns `f`. -/
theorem IsInvariant.smul_eq {f : LipZeroMap M o X} (hf : IsInvariant G f) (g : G) : g • f = f :=
  hf g

/-- For a `G`-invariant map `f`, `f (g • x) - f x = f (g • o)` for all `g : G` and `x : M`. -/
theorem IsInvariant.apply_smul_sub_apply {f : LipZeroMap M o X} (hf : IsInvariant G f)
    (g : G) (x : M) : f (g • x) - f x = f (g • o) := by
  have h := DFunLike.congr_fun (hf g⁻¹) x
  rw [LipZeroMap.isomSMul_apply, inv_inv] at h; exact sub_eq_of_eq_add' (eq_add_of_sub_eq h)

/-- For a `G`-invariant map `f`, `f (g • x) = f x + f (g • o)` for all `g : G` and `x : M`. -/
theorem IsInvariant.apply_smul {f : LipZeroMap M o X} (hf : IsInvariant G f) (g : G) (x : M) :
    f (g • x) = f x + f (g • o) := by rw [← hf.apply_smul_sub_apply g x, add_sub_cancel]

/-- Any pointed Lipschitz map constant along `G`-orbits (`f (g • x) = f x`) is `G`-invariant. -/
theorem isInvariant_of_forall_apply_smul {f : LipZeroMap M o X}
    (h : ∀ (g : G) (x : M), f (g • x) = f x) : IsInvariant G f := fun g ↦ by
  ext x; rw [LipZeroMap.isomSMul_apply, h g⁻¹ x, h g⁻¹ o, f.map_basepoint, sub_zero]

/-- The zero pointed Lipschitz map is `G`-invariant. -/
theorem IsInvariant.zero : IsInvariant G (0 : LipZeroMap M o X) := fun g ↦ smul_zero g

/-- Pointwise sum of two `G`-invariant pointed Lipschitz maps is `G`-invariant. -/
theorem IsInvariant.add {f₁ f₂ : LipZeroMap M o X}
    (hf₁ : IsInvariant G f₁) (hf₂ : IsInvariant G f₂) : IsInvariant G (f₁ + f₂) :=
  fun g ↦ by rw [smul_add, hf₁ g, hf₂ g]

/-- Negation of a `G`-invariant pointed Lipschitz map is `G`-invariant. -/
theorem IsInvariant.neg {f : LipZeroMap M o X} (hf : IsInvariant G f) : IsInvariant G (-f) :=
  fun g ↦ by rw [smul_neg, hf g]

/-- Difference of two `G`-invariant pointed Lipschitz maps is `G`-invariant. -/
theorem IsInvariant.sub {f₁ f₂ : LipZeroMap M o X}
    (hf₁ : IsInvariant G f₁) (hf₂ : IsInvariant G f₂) : IsInvariant G (f₁ - f₂) :=
  fun g ↦ by rw [smul_sub, hf₁ g, hf₂ g]

/-- Real scalar multiple of a `G`-invariant pointed Lipschitz map is `G`-invariant. -/
theorem IsInvariant.const_smul {f : LipZeroMap M o X} (hf : IsInvariant G f) (c : ℝ) :
    IsInvariant G (c • f) := fun g ↦ by rw [smul_comm g c f, hf g]

/-- Direct norm bound `‖g • f - f‖ ≤ δ` for a `δ`-almost-invariant map `f`. -/
theorem IsAlmostInvariant.norm_smul_sub_le {δ : ℝ} {f : LipZeroMap M o X}
    (hf : IsAlmostInvariant G δ f) (g : G) : ‖g • f - f‖ ≤ δ := hf g

/-- Symmetric norm bound `‖f - g • f‖ ≤ δ` for a `δ`-almost-invariant map `f`. -/
theorem IsAlmostInvariant.norm_sub_smul_le {δ : ℝ} {f : LipZeroMap M o X}
    (hf : IsAlmostInvariant G δ f) (g : G) : ‖f - g • f‖ ≤ δ := by rw [norm_sub_rev]; exact hf g

/-- Any `δ`-almost-invariant pointed Lipschitz map forces `0 ≤ δ` by evaluating at `g = 1`. -/
theorem IsAlmostInvariant.nonneg {δ : ℝ} {f : LipZeroMap M o X}
    (hf : IsAlmostInvariant G δ f) : 0 ≤ δ := by simpa using hf 1

/-- Monotonicity of `IsAlmostInvariant` in the threshold `δ`. -/
theorem IsAlmostInvariant.mono {δ δ' : ℝ} {f : LipZeroMap M o X}
    (hf : IsAlmostInvariant G δ f) (hδ : δ ≤ δ') : IsAlmostInvariant G δ' f :=
  fun g ↦ (hf g).trans hδ

/-- Negation preserves `δ`-almost-invariance. -/
theorem IsAlmostInvariant.neg {δ : ℝ} {f : LipZeroMap M o X}
    (hf : IsAlmostInvariant G δ f) : IsAlmostInvariant G δ (-f) := fun g ↦ by
  have heq : g • (-f) - (-f) = -(g • f - f) := by rw [smul_neg]; abel
  rw [heq, norm_neg]; exact hf g

/-- Sum of `δ₁`- and `δ₂`-almost-invariant maps is `(δ₁ + δ₂)`-almost-invariant. -/
theorem IsAlmostInvariant.add {δ₁ δ₂ : ℝ} {f₁ f₂ : LipZeroMap M o X}
    (hf₁ : IsAlmostInvariant G δ₁ f₁) (hf₂ : IsAlmostInvariant G δ₂ f₂) :
    IsAlmostInvariant G (δ₁ + δ₂) (f₁ + f₂) := fun g ↦ by
  have heq : g • (f₁ + f₂) - (f₁ + f₂) = (g • f₁ - f₁) + (g • f₂ - f₂) := by rw [smul_add]; abel
  rw [heq]; exact (norm_add_le _ _).trans (add_le_add (hf₁ g) (hf₂ g))

/-- Difference of `δ₁`- and `δ₂`-almost-invariant maps is `(δ₁ + δ₂)`-almost-invariant. -/
theorem IsAlmostInvariant.sub {δ₁ δ₂ : ℝ} {f₁ f₂ : LipZeroMap M o X}
    (hf₁ : IsAlmostInvariant G δ₁ f₁) (hf₂ : IsAlmostInvariant G δ₂ f₂) :
    IsAlmostInvariant G (δ₁ + δ₂) (f₁ - f₂) := by rw [sub_eq_add_neg]; exact hf₁.add hf₂.neg

/-- Scaling a `δ`-almost-invariant map by `c : ℝ` yields a `(|c| * δ)`-almost-invariant map. -/
theorem IsAlmostInvariant.const_smul {δ : ℝ} {f : LipZeroMap M o X}
    (hf : IsAlmostInvariant G δ f) (c : ℝ) : IsAlmostInvariant G (|c| * δ) (c • f) := fun g ↦ by
  have heq : g • (c • f) - c • f = c • (g • f - f) := by rw [smul_comm g c f, smul_sub]
  rw [heq, norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hf g) (abs_nonneg c)

/-- Every `G`-invariant map is `δ`-almost-invariant for any `0 ≤ δ`. -/
theorem IsInvariant.isAlmostInvariant {f : LipZeroMap M o X} (hf : IsInvariant G f)
    {δ : ℝ} (hδ : 0 ≤ δ) : IsAlmostInvariant G δ f :=
  fun g ↦ by rw [hf g, sub_self, norm_zero]; exact hδ

/-- Every `f : LipZeroMap M o X` is `(2 * ‖f‖)`-almost-invariant under any isometric action. -/
theorem isAlmostInvariant_two_mul_norm (f : LipZeroMap M o X) :
    IsAlmostInvariant G (2 * ‖f‖) f := fun g ↦
  calc ‖g • f - f‖
    _ ≤ ‖g • f‖ + ‖f‖ := norm_sub_le _ _
    _ = ‖f‖ + ‖f‖ := by rw [LipZeroMap.isomSMul_def, (LipZeroMap.isomAct g).norm_map]
    _ = 2 * ‖f‖ := (two_mul ‖f‖).symm

end InvarianceSeminormed

section InvarianceNormed

variable {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Group G] [MulAction G M] [IsIsometricSMul G M]

/-- Into a normed space `X`, `f` is `0`-almost-invariant if and only if `f` is `G`-invariant. -/
theorem isAlmostInvariant_zero_iff {f : LipZeroMap M o X} :
    IsAlmostInvariant G 0 f ↔ IsInvariant G f := by
  rw [isAlmostInvariant_iff, isInvariant_iff]
  exact forall_congr' fun g ↦ by rw [norm_le_zero_iff, sub_eq_zero]

/-- Into a normed space `X`, `f` is `G`-invariant iff it is `δ`-almost-invariant for all `δ > 0`. -/
theorem isInvariant_iff_forall_pos_isAlmostInvariant {f : LipZeroMap M o X} :
    IsInvariant G f ↔ ∀ δ > 0, IsAlmostInvariant G δ f := by
  refine ⟨fun hf δ hδ ↦ hf.isAlmostInvariant hδ.le, fun h g ↦ ?_⟩
  have h0 : ‖g • f - f‖ ≤ 0 := by
    by_contra! hpos; linarith [h (‖g • f - f‖ / 2) (half_pos hpos) g]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end InvarianceNormed

section DualityBridge

variable {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M}
  [Group G] [MulAction G M] [IsIsometricSMul G M]

/-- `f : LipZeroMap M o ℝ` is `G`-invariant iff `(LipschitzFree.dualEquiv M o).symm f` is
contragredient-invariant on `LipschitzFree M o`. -/
theorem isInvariant_iff_isContragredientInvariant_dualEquiv_symm {f : LipZeroMap M o ℝ} :
    IsInvariant G f ↔
      StrongDual.IsContragredientInvariant G ((LipschitzFree.dualEquiv M o).symm f) :=
  (LipschitzFree.isContragredientInvariant_dualEquiv_symm_iff o G f).symm

/-- `f : LipZeroMap M o ℝ` is `δ`-almost-invariant iff `(LipschitzFree.dualEquiv M o).symm f` is
contragredient `δ`-almost-invariant. -/
theorem isAlmostInvariant_iff_isContragredientAlmostInvariant_dualEquiv_symm
    {δ : ℝ} {f : LipZeroMap M o ℝ} :
    IsAlmostInvariant G δ f ↔
      StrongDual.IsContragredientAlmostInvariant G δ ((LipschitzFree.dualEquiv M o).symm f) :=
  (LipschitzFree.isContragredientAlmostInvariant_dualEquiv_symm_iff o G δ f).symm

end DualityBridge

/-! ### 2. Equivalent Characterizations of `δ`-Almost-Invariance -/

section AlmostInvariantEquiv

variable {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M}
  [Group G] [MulAction G M] [IsIsometricSMul G M]

/-- Pointwise second-difference bound `|(f (g • x) - f x) - (f (g • y) - f y)| ≤ δ * dist x y` for
any `δ`-almost-invariant `f : LipZeroMap M o ℝ`. -/
theorem IsAlmostInvariant.abs_smul_sub_sub_le {δ : ℝ} {f : LipZeroMap M o ℝ}
    (hf : IsAlmostInvariant G δ f) (g : G) (x y : M) :
    |(f (g • x) - f x) - (f (g • y) - f y)| ≤ δ * dist x y := by
  have heq : (f (g • x) - f x) - (f (g • y) - f y) = (g⁻¹ • f - f) x - (g⁻¹ • f - f) y := by
    simp only [LipZeroMap.sub_apply, LipZeroMap.isomSMul_apply, inv_inv]; ring
  rw [heq, ← Real.norm_eq_abs]
  exact ((g⁻¹ • f - f).norm_sub_apply_le x y).trans
    (mul_le_mul_of_nonneg_right (hf g⁻¹) dist_nonneg)

/-- For `0 ≤ δ`, `f : LipZeroMap M o ℝ` is `δ`-almost-invariant iff
`|(f (g • x) - f x) - (f (g • y) - f y)| ≤ δ * dist x y` for all `g : G` and `x, y : M`. -/
theorem isAlmostInvariant_iff_forall_abs_smul_sub_sub_le {δ : ℝ} (hδ : 0 ≤ δ)
    {f : LipZeroMap M o ℝ} :
    IsAlmostInvariant G δ f ↔
      ∀ (g : G) (x y : M), |(f (g • x) - f x) - (f (g • y) - f y)| ≤ δ * dist x y := by
  refine ⟨fun hf ↦ hf.abs_smul_sub_sub_le, fun h g ↦ (LipZeroMap.norm_le_iff hδ).mpr fun x y ↦ ?_⟩
  have heq : (g • f - f) x - (g • f - f) y = (f (g⁻¹ • x) - f x) - (f (g⁻¹ • y) - f y) := by
    simp only [LipZeroMap.sub_apply, LipZeroMap.isomSMul_apply]; ring
  rw [Real.norm_eq_abs, heq]; exact h g⁻¹ x y

/-- For `0 ≤ δ`, `f : LipZeroMap M o ℝ` is `δ`-almost-invariant iff `f - g • f` is
`δ.toNNReal`-Lipschitz for every `g : G`. -/
theorem isAlmostInvariant_iff_forall_lipschitzWith_sub_smul {δ : ℝ} (hδ : 0 ≤ δ)
    {f : LipZeroMap M o ℝ} :
    IsAlmostInvariant G δ f ↔
      ∀ g : G, LipschitzWith δ.toNNReal ((f - g • f : LipZeroMap M o ℝ) : M → ℝ) := by
  rw [isAlmostInvariant_iff]; refine forall_congr' fun g ↦ ?_
  rw [norm_sub_rev, LipZeroMap.norm_le_iff hδ, lipschitzWith_iff_dist_le_mul]
  simp only [Real.coe_toNNReal δ hδ, dist_eq_norm]

/-- `f - g • f` is `K`-Lipschitz for all `g : G` iff `x ↦ f (g • x) - f x` is `K`-Lipschitz for
all `g : G`. -/
theorem forall_lipschitzWith_sub_smul_iff_smul_sub {K : ℝ≥0} {f : LipZeroMap M o ℝ} :
    (∀ g : G, LipschitzWith K ((f - g • f : LipZeroMap M o ℝ) : M → ℝ)) ↔
      ∀ g : G, LipschitzWith K (fun x : M ↦ f (g • x) - f x) := by
  refine ⟨fun h g ↦ lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_,
    fun h g ↦ lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  · have hxy := (lipschitzWith_iff_dist_le_mul.mp (h g⁻¹)) x y
    have heq : dist ((f - g⁻¹ • f) x) ((f - g⁻¹ • f) y) =
        dist (f (g • x) - f x) (f (g • y) - f y) := by
      simp only [Real.dist_eq, LipZeroMap.sub_apply, LipZeroMap.isomSMul_apply, inv_inv]
      rw [← abs_neg]; congr 1; ring
    rwa [heq] at hxy
  · have hxy := (lipschitzWith_iff_dist_le_mul.mp (h g⁻¹)) x y
    have heq : dist ((f - g • f) x) ((f - g • f) y) =
        dist (f (g⁻¹ • x) - f x) (f (g⁻¹ • y) - f y) := by
      simp only [Real.dist_eq, LipZeroMap.sub_apply, LipZeroMap.isomSMul_apply]
      rw [← abs_neg]; congr 1; ring
    rw [heq]; exact hxy

/-- For `0 ≤ δ`, `f : LipZeroMap M o ℝ` is `δ`-almost-invariant iff `x ↦ f (g • x) - f x` is
`δ.toNNReal`-Lipschitz for every `g : G`. -/
theorem isAlmostInvariant_iff_forall_lipschitzWith_smul_sub {δ : ℝ} (hδ : 0 ≤ δ)
    {f : LipZeroMap M o ℝ} :
    IsAlmostInvariant G δ f ↔
      ∀ g : G, LipschitzWith δ.toNNReal (fun x : M ↦ f (g • x) - f x) :=
  (isAlmostInvariant_iff_forall_lipschitzWith_sub_smul hδ).trans
    forall_lipschitzWith_sub_smul_iff_smul_sub

private lemma take_succ_ofFn_prod {n : ℕ} (g : Fin n → G) (i : Fin n) :
    ((List.ofFn g).take (i.1 + 1)).prod = ((List.ofFn g).take i.1).prod * g i := by
  have hi : i.1 < (List.ofFn g).length := by simp
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.prod_append,
    List.prod_singleton, List.getElem_ofFn]

/-- Finite word-product cocycle deviation estimate for any `δ`-almost-invariant `f`. -/
theorem IsAlmostInvariant.abs_prod_smul_sub_sum_le {δ : ℝ} {f : LipZeroMap M o ℝ}
    (hf : IsAlmostInvariant G δ f) (n : ℕ) (g : Fin n → G) (x y : M) :
    |f ((List.ofFn g).prod • x) - f x - ∑ i : Fin n, (f (g i • y) - f y)| ≤
      δ * ((n : ℝ) * dist x y +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < (i : ℕ)), dist (g i • x) x) := by
  let P : ℕ → G := fun k ↦ ((List.ofFn g).take k).prod
  have hP0 : P 0 = 1 := rfl
  have hPn : P n = (List.ofFn g).prod := by dsimp [P]; rw [List.take_of_length_le (by simp)]
  have hPs : ∀ i : Fin n, P (i.1 + 1) = P i.1 * g i := take_succ_ofFn_prod g
  have htele : f ((List.ofFn g).prod • x) - f x =
      ∑ i : Fin n, (f (P (i.1 + 1) • x) - f (P i.1 • x)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (P (k + 1) • x) - f (P k • x)) n,
      Finset.sum_range_sub (fun k ↦ f (P k • x)) n, hPn, hP0, one_smul]
  have hpart1 : |f ((List.ofFn g).prod • x) - f x - ∑ i : Fin n, (f (g i • x) - f x)| ≤
      δ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < (i : ℕ)), dist (g i • x) x := by
    rw [htele, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin n,
        |(f (P (i.1 + 1) • x) - f (P i.1 • x)) - (f (g i • x) - f x)| ≤
          if 0 < (i : ℕ) then δ * dist (g i • x) x else 0 := fun i ↦ by
      split_ifs with hi
      · rw [hPs i, mul_smul,
          show (f (P i.1 • (g i • x)) - f (P i.1 • x)) - (f (g i • x) - f x) =
            (f (P i.1 • (g i • x)) - f (g i • x)) - (f (P i.1 • x) - f x) by ring]
        exact hf.abs_smul_sub_sub_le (P i.1) (g i • x) x
      · rw [hPs i, Nat.eq_zero_of_not_pos hi, hP0, one_mul, one_smul, sub_self, abs_zero]
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (Finset.sum_filter _ _).symm
  have hpart2 : |∑ i : Fin n, ((f (g i • x) - f x) - (f (g i • y) - f y))| ≤
      δ * ((n : ℝ) * dist x y) := by
    calc |∑ i : Fin n, ((f (g i • x) - f x) - (f (g i • y) - f y))|
      _ ≤ ∑ i : Fin n, |(f (g i • x) - f x) - (f (g i • y) - f y)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, δ * dist x y :=
        Finset.sum_le_sum fun i _ ↦ hf.abs_smul_sub_sub_le (g i) x y
      _ = δ * ((n : ℝ) * dist x y) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsplit : ∑ i : Fin n, ((f (g i • x) - f x) - (f (g i • y) - f y)) =
      (∑ i : Fin n, (f (g i • x) - f x)) - ∑ i : Fin n, (f (g i • y) - f y) :=
    Finset.sum_sub_distrib _ _
  calc |f ((List.ofFn g).prod • x) - f x - ∑ i : Fin n, (f (g i • y) - f y)|
    _ = |(f ((List.ofFn g).prod • x) - f x - ∑ i : Fin n, (f (g i • x) - f x)) +
          ∑ i : Fin n, ((f (g i • x) - f x) - (f (g i • y) - f y))| := by congr 1; linarith
    _ ≤ |f ((List.ofFn g).prod • x) - f x - ∑ i : Fin n, (f (g i • x) - f x)| +
          |∑ i : Fin n, ((f (g i • x) - f x) - (f (g i • y) - f y))| := abs_add_le _ _
    _ ≤ δ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < (i : ℕ)), dist (g i • x) x +
          δ * ((n : ℝ) * dist x y) := add_le_add hpart1 hpart2
    _ = δ * ((n : ℝ) * dist x y +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < (i : ℕ)), dist (g i • x) x) := by ring

/-- For `0 ≤ δ`, `f : LipZeroMap M o ℝ` is `δ`-almost-invariant iff the finite word-product cocycle
deviation estimate holds for all `n : ℕ`, `g : Fin n → G`, and `x, y : M`. -/
theorem isAlmostInvariant_iff_forall_abs_prod_smul_sub_sum_le {δ : ℝ} (hδ : 0 ≤ δ)
    {f : LipZeroMap M o ℝ} :
    IsAlmostInvariant G δ f ↔
      ∀ (n : ℕ) (g : Fin n → G) (x y : M),
        |f ((List.ofFn g).prod • x) - f x - ∑ i : Fin n, (f (g i • y) - f y)| ≤
          δ * ((n : ℝ) * dist x y +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < (i : ℕ)), dist (g i • x) x) := by
  refine ⟨fun hf ↦ hf.abs_prod_smul_sub_sum_le, fun h ↦ ?_⟩
  rw [isAlmostInvariant_iff_forall_abs_smul_sub_sub_le hδ]; intro g₀ x y
  have h1 := h 1 (fun _ ↦ g₀) x y
  have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ 0 < (i : ℕ)) = ∅ := by
    ext i; simp [Fin.eq_zero i]
  simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.sum_univ_one, Nat.cast_one, one_mul, hfilt, Finset.sum_empty, add_zero] using h1

end AlmostInvariantEquiv

/-- Equivalent characterizations of `δ`-almost-invariance for `f : LipZeroMap M o ℝ` and `0 ≤ δ`. -/
theorem tfae_isAlmostInvariant (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    [Group G] [MulAction G M] [IsIsometricSMul G M] {δ : ℝ} (hδ : 0 ≤ δ)
    (f : LipZeroMap M o ℝ) :
    List.TFAE
      [IsAlmostInvariant G δ f,
       ∀ g : G, LipschitzWith δ.toNNReal ((f - g • f : LipZeroMap M o ℝ) : M → ℝ),
       ∀ g : G, LipschitzWith δ.toNNReal (fun x : M ↦ f (g • x) - f x),
       ∀ (n : ℕ) (g : Fin n → G) (x y : M),
         |f ((List.ofFn g).prod • x) - f x - ∑ i : Fin n, (f (g i • y) - f y)| ≤
           δ * ((n : ℝ) * dist x y +
             ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < (i : ℕ)), dist (g i • x) x)] :=
  tfae_four (isAlmostInvariant_iff_forall_lipschitzWith_sub_smul hδ)
    (isAlmostInvariant_iff_forall_lipschitzWith_smul_sub hδ)
    (isAlmostInvariant_iff_forall_abs_prod_smul_sub_sum_le hδ)

/-! ### 3. Equivalent Characterizations of Invariance -/

section InvariantEquiv

variable {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M}
  [Group G] [MulAction G M] [IsIsometricSMul G M]

/-- `f : LipZeroMap M o ℝ` is `G`-invariant iff `f - g • f` is constant for every `g : G`. -/
theorem isInvariant_iff_forall_exists_const_sub_smul {f : LipZeroMap M o ℝ} :
    IsInvariant G f ↔ ∀ g : G, ∃ c : ℝ, ∀ x : M, (f - g • f) x = c := by
  refine ⟨fun hf g ↦ ⟨0, fun x ↦ by rw [hf g, sub_self, LipZeroMap.zero_apply]⟩, fun h g ↦ ?_⟩
  obtain ⟨c, hc⟩ := h g
  have hc0 : c = 0 := by simpa only [LipZeroMap.map_basepoint] using (hc o).symm
  ext x; have hx := hc x; rw [hc0, LipZeroMap.sub_apply, sub_eq_zero] at hx; exact hx.symm

/-- `f : LipZeroMap M o ℝ` is `G`-invariant iff `(f - g • f) x = (f - g • f) y` everywhere. -/
theorem isInvariant_iff_forall_sub_smul_eq {f : LipZeroMap M o ℝ} :
    IsInvariant G f ↔ ∀ (g : G) (x y : M), (f - g • f) x = (f - g • f) y := by
  rw [isInvariant_iff_forall_exists_const_sub_smul]
  exact forall_congr' fun g ↦
    ⟨fun ⟨c, hc⟩ x y ↦ (hc x).trans (hc y).symm, fun h ↦ ⟨(f - g • f) o, fun x ↦ h x o⟩⟩

/-- `f : LipZeroMap M o ℝ` is `G`-invariant iff `x ↦ f (g • x) - f x` is constant for each `g`. -/
theorem isInvariant_iff_forall_exists_const_smul_sub {f : LipZeroMap M o ℝ} :
    IsInvariant G f ↔ ∀ g : G, ∃ c : ℝ, ∀ x : M, f (g • x) - f x = c := by
  refine ⟨fun hf g ↦ ⟨f (g • o), hf.apply_smul_sub_apply g⟩, fun h g ↦ ?_⟩
  obtain ⟨c, hc⟩ := h g⁻¹
  have hc_eq : f (g⁻¹ • o) = c := by simpa only [f.map_basepoint, sub_zero] using hc o
  ext x; rw [LipZeroMap.isomSMul_apply, hc_eq, ← hc x, sub_sub_cancel]

/-- `f : LipZeroMap M o ℝ` is `G`-invariant iff `f (g • x) - f x = f (g • y) - f y` everywhere. -/
theorem isInvariant_iff_forall_smul_sub_eq {f : LipZeroMap M o ℝ} :
    IsInvariant G f ↔ ∀ (g : G) (x y : M), f (g • x) - f x = f (g • y) - f y := by
  rw [isInvariant_iff_forall_exists_const_smul_sub]
  exact forall_congr' fun g ↦
    ⟨fun ⟨c, hc⟩ x y ↦ (hc x).trans (hc y).symm, fun h ↦ ⟨f (g • o) - f o, fun x ↦ h x o⟩⟩

/-- `f : LipZeroMap M o ℝ` is `G`-invariant iff there exists `H : Additive G →+ ℝ` with
`f (g • x) = f x + H (Additive.ofMul g)` for all `g : G` and `x : M`. -/
theorem isInvariant_iff_exists_addMonoidHom_smul {f : LipZeroMap M o ℝ} :
    IsInvariant G f ↔
      ∃ H : Additive G →+ ℝ, ∀ (g : G) (x : M), f (g • x) = f x + H (Additive.ofMul g) := by
  refine ⟨fun hf ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
  · refine ⟨{
      toFun := fun a ↦ f (Additive.toMul a • o)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        change f ((Additive.toMul a * Additive.toMul b) • o) =
          f (Additive.toMul a • o) + f (Additive.toMul b • o)
        rw [mul_smul, hf.apply_smul (Additive.toMul a) (Additive.toMul b • o), add_comm] },
      fun g x ↦ hf.apply_smul g x⟩
  · rw [isInvariant_iff_forall_exists_const_smul_sub]
    exact fun g ↦ ⟨H (Additive.ofMul g), fun x ↦ by rw [hH g x, add_sub_cancel_left]⟩

end InvariantEquiv

/-- Equivalent characterizations of `G`-invariance for `f : LipZeroMap M o ℝ`. -/
theorem tfae_isInvariant (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    [Group G] [MulAction G M] [IsIsometricSMul G M] (f : LipZeroMap M o ℝ) :
    List.TFAE
      [IsInvariant G f,
       ∀ g : G, ∃ c : ℝ, ∀ x : M, (f - g • f) x = c,
       ∀ g : G, ∃ c : ℝ, ∀ x : M, f (g • x) - f x = c,
       ∃ H : Additive G →+ ℝ, ∀ (g : G) (x : M), f (g • x) = f x + H (Additive.ofMul g)] :=
  tfae_four isInvariant_iff_forall_exists_const_sub_smul
    isInvariant_iff_forall_exists_const_smul_sub isInvariant_iff_exists_addMonoidHom_smul

/-! ### 4. Invariance Under Left Translations on Groups -/

private lemma abs_ofMul_sub_eq_abs_inv_mul {G : Type*} [Group G] (h : Additive G →+ ℝ) (x y : G) :
    |h (Additive.ofMul x) - h (Additive.ofMul y)| = |h (Additive.ofMul (x⁻¹ * y))| := by
  have heq : h (Additive.ofMul (x⁻¹ * y)) = h (Additive.ofMul y) - h (Additive.ofMul x) := by
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, neg_add_eq_sub]
  rw [heq, abs_sub_comm]

section LeftTranslationInvariance

variable {G : Type*} [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]

/-- On a group `G` with a left-invariant pseudometric, `f : LipZeroMap G 1 ℝ` is invariant under
left translations iff `f (g * h) = f g + f h` for all `g, h : G`. -/
theorem isInvariant_iff_map_mul {f : LipZeroMap G 1 ℝ} :
    IsInvariant G f ↔ ∀ g h : G, f (g * h) = f g + f h := by
  refine ⟨fun hf g h ↦ ?_, fun hmul g ↦ ?_⟩
  · simpa only [smul_eq_mul, mul_one, add_comm (f h) (f g)] using hf.apply_smul g h
  · ext x
    rw [LipZeroMap.isomSMul_apply, smul_eq_mul, smul_eq_mul, mul_one, hmul g⁻¹ x,
      add_sub_cancel_left]

/-- Every left-translation-invariant `f : LipZeroMap G 1 ℝ` satisfies `f (g * h) = f g + f h`. -/
theorem IsInvariant.map_mul {f : LipZeroMap G 1 ℝ} (hf : IsInvariant G f) (g h : G) :
    f (g * h) = f g + f h := isInvariant_iff_map_mul.mp hf g h

/-- Bundled homomorphism `Additive G →+ ℝ` associated with a left-translation-invariant `f`. -/
noncomputable def IsInvariant.toAddMonoidHom {f : LipZeroMap G 1 ℝ} (hf : IsInvariant G f) :
    Additive G →+ ℝ where
  toFun a := f (Additive.toMul a)
  map_zero' := f.map_basepoint
  map_add' a b := hf.map_mul (Additive.toMul a) (Additive.toMul b)

theorem toAddMonoidHom_def {f : LipZeroMap G 1 ℝ} (hf : IsInvariant G f) :
    hf.toAddMonoidHom =
      { toFun := fun a ↦ f (Additive.toMul a)
        map_zero' := f.map_basepoint
        map_add' := fun a b ↦ hf.map_mul (Additive.toMul a) (Additive.toMul b) } := rfl

@[simp, grind =]
theorem toAddMonoidHom_ofMul {f : LipZeroMap G 1 ℝ} (hf : IsInvariant G f) (g : G) :
    hf.toAddMonoidHom (Additive.ofMul g) = f g := rfl

/-- Every left-translation-invariant `f : LipZeroMap G 1 ℝ` satisfies `f g⁻¹ = -f g`. -/
theorem IsInvariant.map_inv {f : LipZeroMap G 1 ℝ} (hf : IsInvariant G f) (g : G) :
    f g⁻¹ = -f g := by
  simpa only [← ofMul_inv, toAddMonoidHom_ofMul] using map_neg hf.toAddMonoidHom (Additive.ofMul g)

/-- Every left-translation-invariant `f : LipZeroMap G 1 ℝ` maps powers as `f (g ^ n) = n * f g`. -/
theorem IsInvariant.map_pow {f : LipZeroMap G 1 ℝ} (hf : IsInvariant G f) (g : G) (n : ℕ) :
    f (g ^ n) = (n : ℝ) * f g := by
  simpa only [← ofMul_pow, toAddMonoidHom_ofMul, nsmul_eq_mul] using
    map_nsmul hf.toAddMonoidHom n (Additive.ofMul g)

/-- Left-translation-invariant `f : LipZeroMap G 1 ℝ` maps `ℤ`-powers as `f (g ^ z) = z * f g`. -/
theorem IsInvariant.map_zpow {f : LipZeroMap G 1 ℝ} (hf : IsInvariant G f) (g : G) (z : ℤ) :
    f (g ^ z) = (z : ℝ) * f g := by
  simpa only [← ofMul_zpow, toAddMonoidHom_ofMul, zsmul_eq_mul] using
    map_zsmul hf.toAddMonoidHom z (Additive.ofMul g)

/-- `f : LipZeroMap G 1 ℝ` is left-translation-invariant iff it comes from `Additive G →+ ℝ`. -/
theorem isInvariant_iff_exists_addMonoidHom {f : LipZeroMap G 1 ℝ} :
    IsInvariant G f ↔ ∃ H : Additive G →+ ℝ, ∀ g : G, f g = H (Additive.ofMul g) := by
  refine ⟨fun hf ↦ ⟨hf.toAddMonoidHom, fun _ ↦ rfl⟩, fun ⟨H, hH⟩ ↦ ?_⟩
  rw [isInvariant_iff_map_mul]
  exact fun g k ↦ by rw [hH (g * k), ofMul_mul, map_add, ← hH g, ← hH k]

private lemma dist_inv_mul_one (x y : G) : dist (x⁻¹ * y) 1 = dist x y := by
  calc dist (x⁻¹ * y) 1
    _ = dist (x • (x⁻¹ * y)) (x • (1 : G)) := (dist_smul x (x⁻¹ * y) 1).symm
    _ = dist y x := by simp
    _ = dist x y := dist_comm y x

/-- Build `LipZeroMap G 1 ℝ` from `h : Additive G →+ ℝ` bounded by `C * dist g 1` (`0 ≤ C`). -/
noncomputable def ofAddMonoidHom (h : Additive G →+ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ g : G, |h (Additive.ofMul g)| ≤ C * dist g 1) : LipZeroMap G 1 ℝ :=
  LipZeroMap.mkOfIsLipschitz (fun g ↦ h (Additive.ofMul g))
    (isLipschitz_iff_exists_real.mpr ⟨C, hC, fun x y ↦ by
      rw [Real.dist_eq, abs_ofMul_sub_eq_abs_inv_mul, ← dist_inv_mul_one x y]
      exact hb (x⁻¹ * y)⟩)
    (map_zero h)

theorem ofAddMonoidHom_def (h : Additive G →+ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ g : G, |h (Additive.ofMul g)| ≤ C * dist g 1) :
    (ofAddMonoidHom h hC hb : G → ℝ) = fun g ↦ h (Additive.ofMul g) := rfl

@[simp, grind =]
theorem ofAddMonoidHom_apply (h : Additive G →+ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ g : G, |h (Additive.ofMul g)| ≤ C * dist g 1) (g : G) :
    ofAddMonoidHom h hC hb g = h (Additive.ofMul g) := rfl

/-- Every map constructed via `ofAddMonoidHom` is invariant under left translations. -/
theorem isInvariant_ofAddMonoidHom (h : Additive G →+ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ g : G, |h (Additive.ofMul g)| ≤ C * dist g 1) :
    IsInvariant G (ofAddMonoidHom h hC hb) :=
  isInvariant_iff_exists_addMonoidHom.mpr ⟨h, fun _ ↦ rfl⟩

/-- Optimal Lipschitz norm bound `‖ofAddMonoidHom h hC hb‖ ≤ C`. -/
theorem norm_ofAddMonoidHom_le (h : Additive G →+ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ g : G, |h (Additive.ofMul g)| ≤ C * dist g 1) :
    ‖ofAddMonoidHom h hC hb‖ ≤ C := by
  refine (LipZeroMap.norm_le_iff hC).mpr fun x y ↦ ?_
  rw [ofAddMonoidHom_apply, ofAddMonoidHom_apply, Real.norm_eq_abs,
    abs_ofMul_sub_eq_abs_inv_mul, ← dist_inv_mul_one x y]; exact hb (x⁻¹ * y)

end LeftTranslationInvariance

/-! ### 5. Directional Growth and Oscillation Characterizations -/

section DirectionalGrowth

/-- Upper directional growth $c^+_f(s, x) = \sup_{g \in G} (f((g s) \cdot x) - f(g \cdot x))$. -/
@[nolint unusedArguments]
noncomputable def upperDirGrowth (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    [Group G] [MulAction G M] [IsIsometricSMul G M] (f : LipZeroMap M o ℝ) (s : G) (x : M) : ℝ :=
  sSup (Set.range fun g : G ↦ f ((g * s) • x) - f (g • x))

/-- Lower directional growth $c^-_f(s, x) = \inf_{g \in G} (f((g s) \cdot x) - f(g \cdot x))$. -/
@[nolint unusedArguments]
noncomputable def lowerDirGrowth (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    [Group G] [MulAction G M] [IsIsometricSMul G M] (f : LipZeroMap M o ℝ) (s : G) (x : M) : ℝ :=
  sInf (Set.range fun g : G ↦ f ((g * s) • x) - f (g • x))

/-- Mean directional growth $c_f(s, x) = (c^+_f(s, x) + c^-_f(s, x)) / 2$. -/
noncomputable def meanDirGrowth (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    [Group G] [MulAction G M] [IsIsometricSMul G M] (f : LipZeroMap M o ℝ) (s : G) (x : M) : ℝ :=
  (upperDirGrowth G f s x + lowerDirGrowth G f s x) / 2

theorem upperDirGrowth_def (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    [Group G] [MulAction G M] [IsIsometricSMul G M] (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    upperDirGrowth G f s x = sSup (Set.range fun g : G ↦ f ((g * s) • x) - f (g • x)) := rfl

theorem lowerDirGrowth_def (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    [Group G] [MulAction G M] [IsIsometricSMul G M] (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    lowerDirGrowth G f s x = sInf (Set.range fun g : G ↦ f ((g * s) • x) - f (g • x)) := rfl

theorem meanDirGrowth_def (G : Type*) {M : Type*} [PseudoMetricSpace M] {o : M}
    [Group G] [MulAction G M] [IsIsometricSMul G M] (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    meanDirGrowth G f s x = (upperDirGrowth G f s x + lowerDirGrowth G f s x) / 2 := rfl

variable {G : Type*} {M : Type*} [PseudoMetricSpace M] {o : M}
  [Group G] [MulAction G M] [IsIsometricSMul G M]

/-- Uniform Lipschitz bound `|f ((g * s) • x) - f (g • x)| ≤ ‖f‖ * dist (s • x) x`. -/
theorem abs_apply_mul_smul_sub_le (f : LipZeroMap M o ℝ) (g s : G) (x : M) :
    |f ((g * s) • x) - f (g • x)| ≤ ‖f‖ * dist (s • x) x := by
  rw [← Real.norm_eq_abs]
  exact (f.norm_sub_apply_le ((g * s) • x) (g • x)).trans_eq (by rw [mul_smul, dist_smul])

/-- `{f ((g * s) • x) - f (g • x) | g : G}` is bounded above for every `f : LipZeroMap M o ℝ`. -/
theorem bddAbove_range_dirGrowth (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    BddAbove (Set.range fun g : G ↦ f ((g * s) • x) - f (g • x)) :=
  ⟨‖f‖ * dist (s • x) x, fun _ ⟨g, hg⟩ ↦ hg ▸ (le_abs_self _).trans
    (abs_apply_mul_smul_sub_le f g s x)⟩

/-- `{f ((g * s) • x) - f (g • x) | g : G}` is bounded below for every `f : LipZeroMap M o ℝ`. -/
theorem bddBelow_range_dirGrowth (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    BddBelow (Set.range fun g : G ↦ f ((g * s) • x) - f (g • x)) :=
  ⟨-(‖f‖ * dist (s • x) x), fun _ ⟨g, hg⟩ ↦ hg ▸ (abs_le.mp (abs_apply_mul_smul_sub_le f g s x)).1⟩

/-- Every orbit increment `f ((g * s) • x) - f (g • x)` is at most `upperDirGrowth G f s x`. -/
theorem le_upperDirGrowth (f : LipZeroMap M o ℝ) (g s : G) (x : M) :
    f ((g * s) • x) - f (g • x) ≤ upperDirGrowth G f s x :=
  le_csSup (bddAbove_range_dirGrowth f s x) ⟨g, rfl⟩

/-- Every orbit increment `f ((g * s) • x) - f (g • x)` is at least `lowerDirGrowth G f s x`. -/
theorem lowerDirGrowth_le (f : LipZeroMap M o ℝ) (g s : G) (x : M) :
    lowerDirGrowth G f s x ≤ f ((g * s) • x) - f (g • x) :=
  csInf_le (bddBelow_range_dirGrowth f s x) ⟨g, rfl⟩

/-- Lower directional growth never exceeds upper directional growth. -/
theorem lowerDirGrowth_le_upperDirGrowth (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    lowerDirGrowth G f s x ≤ upperDirGrowth G f s x :=
  (lowerDirGrowth_le f 1 s x).trans (le_upperDirGrowth f 1 s x)

/-- Lower directional growth is at most mean directional growth. -/
theorem lowerDirGrowth_le_meanDirGrowth (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    lowerDirGrowth G f s x ≤ meanDirGrowth G f s x := by
  have h := lowerDirGrowth_le_upperDirGrowth (G := G) f s x; rw [meanDirGrowth_def]; linarith

/-- Mean directional growth is at most upper directional growth. -/
theorem meanDirGrowth_le_upperDirGrowth (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    meanDirGrowth G f s x ≤ upperDirGrowth G f s x := by
  have h := lowerDirGrowth_le_upperDirGrowth (G := G) f s x; rw [meanDirGrowth_def]; linarith

/-- Pointwise deviation from `meanDirGrowth G f s x` is bounded by half the oscillation. -/
theorem abs_sub_meanDirGrowth_le_half_sub (f : LipZeroMap M o ℝ) (g s : G) (x : M) :
    |f ((g * s) • x) - f (g • x) - meanDirGrowth G f s x| ≤
      (upperDirGrowth G f s x - lowerDirGrowth G f s x) / 2 := by
  rw [meanDirGrowth_def, abs_le]
  constructor <;> linarith [lowerDirGrowth_le f g s x, le_upperDirGrowth f g s x]

/-- Norm-displacement bound `|upperDirGrowth G f s x| ≤ ‖f‖ * dist (s • x) x`. -/
theorem abs_upperDirGrowth_le (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    |upperDirGrowth G f s x| ≤ ‖f‖ * dist (s • x) x := by
  refine abs_le.mpr ⟨(abs_le.mp (abs_apply_mul_smul_sub_le f 1 s x)).1.trans
    (le_upperDirGrowth f 1 s x), csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨g, rfl⟩; exact (le_abs_self _).trans (abs_apply_mul_smul_sub_le f g s x)

/-- Norm-displacement bound `|lowerDirGrowth G f s x| ≤ ‖f‖ * dist (s • x) x`. -/
theorem abs_lowerDirGrowth_le (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    |lowerDirGrowth G f s x| ≤ ‖f‖ * dist (s • x) x := by
  refine abs_le.mpr ⟨le_csInf (Set.range_nonempty _) ?_,
    (lowerDirGrowth_le f 1 s x).trans ((le_abs_self _).trans (abs_apply_mul_smul_sub_le f 1 s x))⟩
  rintro _ ⟨g, rfl⟩; exact (abs_le.mp (abs_apply_mul_smul_sub_le f g s x)).1

/-- Norm-displacement bound `|meanDirGrowth G f s x| ≤ ‖f‖ * dist (s • x) x`. -/
theorem abs_meanDirGrowth_le (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    |meanDirGrowth G f s x| ≤ ‖f‖ * dist (s • x) x := by
  have hup := abs_le.mp (abs_upperDirGrowth_le (G := G) f s x)
  have hlo := abs_le.mp (abs_lowerDirGrowth_le (G := G) f s x)
  rw [meanDirGrowth_def, abs_le]; constructor <;> linarith

@[simp, grind =]
theorem upperDirGrowth_one (f : LipZeroMap M o ℝ) (x : M) : upperDirGrowth G f 1 x = 0 := by
  have hrng : (Set.range fun g : G ↦ f ((g * 1) • x) - f (g • x)) = {0} := by ext; simp
  rw [upperDirGrowth_def, hrng, csSup_singleton]

@[simp, grind =]
theorem lowerDirGrowth_one (f : LipZeroMap M o ℝ) (x : M) : lowerDirGrowth G f 1 x = 0 := by
  have hrng : (Set.range fun g : G ↦ f ((g * 1) • x) - f (g • x)) = {0} := by ext; simp
  rw [lowerDirGrowth_def, hrng, csInf_singleton]

@[simp, grind =]
theorem meanDirGrowth_one (f : LipZeroMap M o ℝ) (x : M) : meanDirGrowth G f 1 x = 0 := by
  rw [meanDirGrowth_def, upperDirGrowth_one, lowerDirGrowth_one]; norm_num

/-- Inversion symmetry `upperDirGrowth G f s⁻¹ x = -lowerDirGrowth G f s x`. -/
theorem upperDirGrowth_inv (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    upperDirGrowth G f s⁻¹ x = -lowerDirGrowth G f s x := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨g, rfl⟩
    have hlo := lowerDirGrowth_le f (g * s⁻¹) s x; rw [inv_mul_cancel_right] at hlo; linarith
  · rw [neg_le]; refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨h, rfl⟩
    have hhi := le_upperDirGrowth f (h * s) s⁻¹ x; rw [mul_inv_cancel_right] at hhi; linarith

/-- Inversion symmetry `lowerDirGrowth G f s⁻¹ x = -upperDirGrowth G f s x`. -/
theorem lowerDirGrowth_inv (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    lowerDirGrowth G f s⁻¹ x = -upperDirGrowth G f s x := by
  have h := upperDirGrowth_inv (G := G) f s⁻¹ x; rw [inv_inv] at h; linarith

/-- Antisymmetry `meanDirGrowth G f s⁻¹ x = -meanDirGrowth G f s x` under group inversion. -/
theorem meanDirGrowth_inv (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    meanDirGrowth G f s⁻¹ x = -meanDirGrowth G f s x := by
  rw [meanDirGrowth_def, meanDirGrowth_def, upperDirGrowth_inv, lowerDirGrowth_inv]; ring

/-- Equivalent inversion antisymmetry form `meanDirGrowth G f s x = -meanDirGrowth G f s⁻¹ x`. -/
theorem eq_neg_meanDirGrowth_inv (f : LipZeroMap M o ℝ) (s : G) (x : M) :
    meanDirGrowth G f s x = -meanDirGrowth G f s⁻¹ x := by rw [meanDirGrowth_inv, neg_neg]

/-- For a `G`-invariant map `f : LipZeroMap M o ℝ`, `meanDirGrowth G f s x = f (s • o)`. -/
theorem IsInvariant.meanDirGrowth_eq {f : LipZeroMap M o ℝ} (hf : IsInvariant G f)
    (s : G) (x : M) : meanDirGrowth G f s x = f (s • o) := by
  have hrng : (Set.range fun g : G ↦ f ((g * s) • x) - f (g • x)) = {f (s • o)} := by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hr ↦ ⟨1, ?_⟩⟩
    · rw [← hg, mul_smul, hf.apply_smul g (s • x), hf.apply_smul s x, hf.apply_smul g x]; ring
    · rw [hr, one_mul, one_smul, hf.apply_smul_sub_apply s x]
  rw [meanDirGrowth_def, upperDirGrowth_def, lowerDirGrowth_def, hrng, csSup_singleton,
    csInf_singleton]; ring

/-- Directional oscillation bound `upperDirGrowth G f s x - lowerDirGrowth G f s x ≤
δ * dist (s • x) x` for a `δ`-almost-invariant map `f : LipZeroMap M o ℝ`. -/
theorem IsAlmostInvariant.upperDirGrowth_sub_lowerDirGrowth_le {δ : ℝ} {f : LipZeroMap M o ℝ}
    (hf : IsAlmostInvariant G δ f) (s : G) (x : M) :
    upperDirGrowth G f s x - lowerDirGrowth G f s x ≤ δ * dist (s • x) x := by
  rw [sub_le_iff_le_add]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨g, rfl⟩; rw [add_comm, ← sub_le_iff_le_add]
  refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨h, rfl⟩; dsimp only
  have h1 : (g * h⁻¹) • ((h * s) • x) = (g * s) • x := by
    rw [← mul_smul, show g * h⁻¹ * (h * s) = g * s by group]
  have h2 : (g * h⁻¹) • (h • x) = g • x := by rw [← mul_smul, inv_mul_cancel_right]
  have hd : dist ((h * s) • x) (h • x) = dist (s • x) x := by rw [mul_smul, dist_smul]
  have hlip := hf.abs_smul_sub_sub_le (g * h⁻¹) ((h * s) • x) (h • x)
  rw [h1, h2, hd] at hlip
  linarith [le_abs_self ((f ((g * s) • x) - f ((h * s) • x)) - (f (g • x) - f (h • x)))]

/-- Lower sandwich `meanDirGrowth G f s x - (δ / 2) * dist (s • x) x ≤ lowerDirGrowth G f s x`. -/
theorem IsAlmostInvariant.meanDirGrowth_sub_le_lowerDirGrowth {δ : ℝ} {f : LipZeroMap M o ℝ}
    (hf : IsAlmostInvariant G δ f) (s : G) (x : M) :
    meanDirGrowth G f s x - (δ / 2) * dist (s • x) x ≤ lowerDirGrowth G f s x := by
  have h := hf.upperDirGrowth_sub_lowerDirGrowth_le s x; rw [meanDirGrowth_def]; linarith

/-- Upper sandwich `upperDirGrowth G f s x ≤ meanDirGrowth G f s x + (δ / 2) * dist (s • x) x`. -/
theorem IsAlmostInvariant.upperDirGrowth_le_meanDirGrowth_add {δ : ℝ} {f : LipZeroMap M o ℝ}
    (hf : IsAlmostInvariant G δ f) (s : G) (x : M) :
    upperDirGrowth G f s x ≤ meanDirGrowth G f s x + (δ / 2) * dist (s • x) x := by
  have h := hf.upperDirGrowth_sub_lowerDirGrowth_le s x; rw [meanDirGrowth_def]; linarith

/-- Combined directional growth sandwich inequalities and inversion antisymmetry for `f`. -/
theorem IsAlmostInvariant.meanDirGrowth_bounds {δ : ℝ} {f : LipZeroMap M o ℝ}
    (hf : IsAlmostInvariant G δ f) (s : G) (x : M) :
    meanDirGrowth G f s x - (δ / 2) * dist (s • x) x ≤ lowerDirGrowth G f s x ∧
      lowerDirGrowth G f s x ≤ meanDirGrowth G f s x ∧
      meanDirGrowth G f s x ≤ upperDirGrowth G f s x ∧
      upperDirGrowth G f s x ≤ meanDirGrowth G f s x + (δ / 2) * dist (s • x) x ∧
      meanDirGrowth G f s x = -meanDirGrowth G f s⁻¹ x :=
  ⟨hf.meanDirGrowth_sub_le_lowerDirGrowth s x, lowerDirGrowth_le_meanDirGrowth f s x,
   meanDirGrowth_le_upperDirGrowth f s x, hf.upperDirGrowth_le_meanDirGrowth_add s x,
   eq_neg_meanDirGrowth_inv f s x⟩

/-- Pointwise orbit-increment deviation `|f ((g * s) • x) - f (g • x) - meanDirGrowth G f s x| ≤
(δ / 2) * dist (s • x) x` for a `δ`-almost-invariant map `f : LipZeroMap M o ℝ`. -/
theorem IsAlmostInvariant.abs_sub_meanDirGrowth_le {δ : ℝ} {f : LipZeroMap M o ℝ}
    (hf : IsAlmostInvariant G δ f) (g s : G) (x : M) :
    |f ((g * s) • x) - f (g • x) - meanDirGrowth G f s x| ≤ (δ / 2) * dist (s • x) x := by
  linarith [abs_sub_meanDirGrowth_le_half_sub (G := G) f g s x,
    hf.upperDirGrowth_sub_lowerDirGrowth_le s x]

end DirectionalGrowth

section GroupDirectionalOscillation

variable {G : Type*} [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]

/-- On a group `G` with a left-invariant pseudometric and `0 ≤ δ`, `f : LipZeroMap G 1 ℝ` is
`δ`-almost-invariant iff `upperDirGrowth G f s 1 - lowerDirGrowth G f s 1 ≤ δ * dist s 1` for all
`s : G`. -/
theorem isAlmostInvariant_iff_upperDirGrowth_sub_lowerDirGrowth_le {δ : ℝ} (hδ : 0 ≤ δ)
    {f : LipZeroMap G 1 ℝ} :
    IsAlmostInvariant G δ f ↔
      ∀ s : G, upperDirGrowth G f s 1 - lowerDirGrowth G f s 1 ≤ δ * dist s 1 := by
  refine ⟨fun hf s ↦ by simpa only [smul_eq_mul, mul_one] using
      hf.upperDirGrowth_sub_lowerDirGrowth_le s 1,
    fun h ↦ (isAlmostInvariant_iff_forall_abs_smul_sub_sub_le hδ).mpr fun g x y ↦ ?_⟩
  let s : G := y⁻¹ * x
  have hlo1 : lowerDirGrowth G f s 1 ≤ f (g * x) - f (g * y) := by
    simpa only [smul_eq_mul, mul_one, s, mul_assoc, mul_inv_cancel_left] using
      lowerDirGrowth_le (G := G) f (g * y) s 1
  have hhi1 : f (g * x) - f (g * y) ≤ upperDirGrowth G f s 1 := by
    simpa only [smul_eq_mul, mul_one, s, mul_assoc, mul_inv_cancel_left] using
      le_upperDirGrowth (G := G) f (g * y) s 1
  have hlo2 : lowerDirGrowth G f s 1 ≤ f x - f y := by
    simpa only [smul_eq_mul, mul_one, s, mul_inv_cancel_left] using
      lowerDirGrowth_le (G := G) f y s 1
  have hhi2 : f x - f y ≤ upperDirGrowth G f s 1 := by
    simpa only [smul_eq_mul, mul_one, s, mul_inv_cancel_left] using
      le_upperDirGrowth (G := G) f y s 1
  have hwidth : upperDirGrowth G f s 1 - lowerDirGrowth G f s 1 ≤ δ * dist x y := by
    have hs := h s; rwa [show dist s 1 = dist x y by rw [dist_inv_mul_one y x, dist_comm]] at hs
  simp only [smul_eq_mul]; rw [abs_le]; constructor <;> linarith

end GroupDirectionalOscillation

/-! ### 6. Optimal Lipschitz Norm of Group Homomorphisms -/

section IdentityRayBounds

variable {G : Type*} [Group G] [MetricSpace G]

/-- For any `f : LipZeroMap G 1 ℝ`, `{|f g| / dist g 1 | g ≠ 1}` is bounded above by `‖f‖`. -/
theorem bddAbove_image_abs_div_dist_one (f : LipZeroMap G 1 ℝ) :
    BddAbove ((fun g : G ↦ |f g| / dist g 1) '' {g : G | g ≠ 1}) :=
  ⟨‖f‖, fun _ ⟨g, hg, hr⟩ ↦ hr ▸ (div_le_iff₀ (dist_pos.mpr hg)).mpr
    (by simpa only [Real.norm_eq_abs] using f.norm_apply_le g)⟩

/-- For any `f : LipZeroMap G 1 ℝ`, `sSup ((fun g ↦ |f g| / dist g 1) '' {g | g ≠ 1}) ≤ ‖f‖`. -/
theorem sSup_abs_div_dist_one_le_norm (f : LipZeroMap G 1 ℝ) :
    sSup ((fun g : G ↦ |f g| / dist g 1) '' {g : G | g ≠ 1}) ≤ ‖f‖ := by
  set S : Set ℝ := (fun g : G ↦ |f g| / dist g 1) '' {g : G | g ≠ 1}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]; exact norm_nonneg f
  · refine csSup_le hS fun _ ⟨g, hg, hr⟩ ↦ hr ▸ (div_le_iff₀ (dist_pos.mpr hg)).mpr
      (by simpa only [Real.norm_eq_abs] using f.norm_apply_le g)

end IdentityRayBounds

section HomomorphismNorm

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]

/-- For `h : Additive G →+ ℝ` on a group `G` with a left-invariant metric, the `ℝ≥0∞` Lipschitz
supremum over distinct pairs equals the supremum along rays from `1`. -/
theorem sSup_edist_div_eq_sSup_edist_one (h : Additive G →+ ℝ) :
    sSup ((fun p : G × G ↦ edist (h (Additive.ofMul p.1)) (h (Additive.ofMul p.2)) /
        edist p.1 p.2) '' {p : G × G | p.1 ≠ p.2}) =
      sSup ((fun g : G ↦ edist (h (Additive.ofMul g)) 0 / edist g 1) '' {g : G | g ≠ 1}) := by
  refine congr_arg sSup (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨x, y⟩, hxy : x ≠ y, rfl⟩
    refine ⟨x⁻¹ * y, fun heq ↦ hxy (inv_mul_eq_one.mp heq), ?_⟩
    have hed1 : edist (h (Additive.ofMul (x⁻¹ * y))) 0 =
        edist (h (Additive.ofMul x)) (h (Additive.ofMul y)) := by
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, sub_zero,
        abs_ofMul_sub_eq_abs_inv_mul]
    have hed2 : edist (x⁻¹ * y) 1 = edist x y := by rw [edist_dist, edist_dist, dist_inv_mul_one]
    dsimp only; rw [hed1, hed2]
  · rintro _ ⟨g, hg : g ≠ 1, rfl⟩; exact ⟨(g, 1), hg, by simp⟩

/-- A homomorphism `h : Additive G →+ ℝ` on a group `G` with a left-invariant metric is globally
Lipschitz iff `{|h (Additive.ofMul g)| / dist g 1 | g ≠ 1}` is bounded above in `ℝ`. -/
theorem isLipschitz_ofMul_iff_bddAbove (h : Additive G →+ ℝ) :
    IsLipschitz (fun g : G ↦ h (Additive.ofMul g)) ↔
      BddAbove ((fun g : G ↦ |h (Additive.ofMul g)| / dist g 1) '' {g : G | g ≠ 1}) := by
  constructor
  · intro hf; obtain ⟨L, _, hL⟩ := isLipschitz_iff_exists_real.mp hf
    refine ⟨L, fun _ ⟨g, hg, hr⟩ ↦ hr ▸ (div_le_iff₀ (dist_pos.mpr hg)).mpr ?_⟩
    simpa only [Real.dist_eq, ofMul_one, map_zero, sub_zero] using hL g 1
  · rintro ⟨M, hM⟩
    have hb : ∀ g : G, |h (Additive.ofMul g)| ≤ max M 0 * dist g 1 := fun g ↦ by
      by_cases hg : g = 1
      · subst hg; simp
      · exact (div_le_iff₀ (dist_pos.mpr hg)).mp ((hM ⟨g, hg, rfl⟩).trans (le_max_left M 0))
    exact (ofAddMonoidHom h (le_max_right M 0) hb).isLipschitz

/-- On a group `G` with a left-invariant metric, any homomorphism `f : LipZeroMap G 1 ℝ`
(`∀ g k, f (g * k) = f g + f k`) satisfies `‖f‖ = sSup ((fun g ↦ |f g| / dist g 1) '' {g | g ≠ 1})`.
-/
theorem norm_eq_sSup_abs_div_dist_one {f : LipZeroMap G 1 ℝ}
    (hf : ∀ g k : G, f (g * k) = f g + f k) :
    ‖f‖ = sSup ((fun g : G ↦ |f g| / dist g 1) '' {g : G | g ≠ 1}) := by
  set S : Set ℝ := (fun g : G ↦ |f g| / dist g 1) '' {g : G | g ≠ 1}
  refine le_antisymm ?_ (sSup_abs_div_dist_one_le_norm f)
  rcases S.eq_empty_or_nonempty with hS | ⟨_, g₀, hg₀ : g₀ ≠ 1, rfl⟩
  · rw [hS, Real.sSup_empty]; refine (LipZeroMap.norm_le_iff le_rfl).mpr fun x y ↦ ?_
    have h1 : ∀ g : G, g = 1 := fun g ↦ by
      by_contra hg; exact Set.notMem_empty (|f g| / dist g 1) (hS ▸ ⟨g, hg, rfl⟩)
    rw [h1 x, h1 y, sub_self, norm_zero, zero_mul]
  · have h0_sSup : 0 ≤ sSup S := (div_nonneg (abs_nonneg _) dist_nonneg).trans
      (le_csSup (bddAbove_image_abs_div_dist_one f) ⟨g₀, hg₀, rfl⟩)
    refine (LipZeroMap.norm_le_iff h0_sSup).mpr fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · have hk : x⁻¹ * y ≠ 1 := fun heq ↦ hxy (inv_mul_eq_one.mp heq)
      have hfy : f y = f x + f (x⁻¹ * y) := by simpa only [mul_inv_cancel_left] using hf x (x⁻¹ * y)
      have hdiff : ‖f x - f y‖ = |f (x⁻¹ * y)| := by
        rw [Real.norm_eq_abs, hfy, show f x - (f x + f (x⁻¹ * y)) = -f (x⁻¹ * y) by ring, abs_neg]
      rw [hdiff, ← dist_inv_mul_one x y]
      exact (div_le_iff₀ (dist_pos.mpr hk)).mp
        (le_csSup (bddAbove_image_abs_div_dist_one f) ⟨x⁻¹ * y, hk, rfl⟩)

/-- Optimal Lipschitz norm `‖f‖ = sSup ((fun g ↦ |f g| / dist g 1) '' {g | g ≠ 1})` for any
left-translation-invariant `f : LipZeroMap G 1 ℝ`. -/
theorem IsInvariant.norm_eq_sSup_abs_div_dist_one {f : LipZeroMap G 1 ℝ}
    (hf : IsInvariant G f) :
    ‖f‖ = sSup ((fun g : G ↦ |f g| / dist g 1) '' {g : G | g ≠ 1}) :=
  Papers.arxiv_2506_06770.norm_eq_sSup_abs_div_dist_one hf.map_mul

/-- Norm bound criterion for left-translation-invariant `f : LipZeroMap G 1 ℝ`: if `0 ≤ C` and
`|f g| / dist g 1 ≤ C` for every `g ≠ 1`, then `‖f‖ ≤ C`. -/
theorem IsInvariant.norm_le_of_forall_ne_one {f : LipZeroMap G 1 ℝ} (hf : IsInvariant G f)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ g : G, g ≠ 1 → |f g| / dist g 1 ≤ C) : ‖f‖ ≤ C := by
  rw [hf.norm_eq_sSup_abs_div_dist_one]
  set S : Set ℝ := (fun g : G ↦ |f g| / dist g 1) '' {g : G | g ≠ 1}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]; exact hC
  · exact csSup_le hS fun _ ⟨g, hg, hr⟩ ↦ hr ▸ h g hg

end HomomorphismNorm

end Papers.arxiv_2506_06770
