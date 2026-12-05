module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.MetricComplements
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Planar Lines, Orthogonal Projection, Unique Intersection, and Half-Planes

This module formalizes planar lines, orthogonal projections, distance to a line, unique line
intersection, and open half-plane separation in `ℂ` from Sections 2 and 4 of Douglas S. Bridges,
*On the Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`), proved in Lean with standard
Lean axioms on canonical `Mathlib` complex and affine-space carriers.

## Main declarations

- **Planar lines and orthogonal projection**: `lineThrough`, `lineProj`, `norm_sub_lineProj`,
  `norm_sub_lineProj_le_of_mem`, `infDist_lineThrough`, `mem_lineThrough_iff_im_mul_star_eq_zero`,
  `isClosed_lineThrough`, `IsLine`, `isLine_iff_exists_affineSubspace`,
  `IsLine.exists_mem_norm_sub_le_three_mul`, `IsLine.exists_mem_ne_imp_infDist_pos`.
- **Unique intersection**: `IntersectsUniquelyAt`, `IntersectsUniquelyAt.inter_eq_singleton`,
  `intersectsUniquelyAt_lineThrough_iff`, `IntersectsUniquelyAt.symm`,
  `intersectsUniquelyAt_comm`, `exists_intersectsUniquelyAt_lineThrough`.
- **Opposite sides and open half-planes**: `OppositeSidesOfLine`,
  `oppositeSidesOfLine_lineThrough_iff`, `posHalfPlane`, `negHalfPlane`,
  `posHalfPlane_union_negHalfPlane_eq_metricCompl`, and half-plane separation lemmas.

## Source correspondence

- Section 2, `\label{jan01l1}` (`main.tex`, lines 203–232):
  `IsLine.exists_mem_norm_sub_le_three_mul`.
- Section 4 (`main.tex`, lines 1689–1743):
  `IntersectsUniquelyAt`, `\label{dec27l1}` (`IsLine.exists_mem_ne_imp_infDist_pos`), and
  `\label{dec27p1}` (`IntersectsUniquelyAt.symm`, `intersectsUniquelyAt_comm`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open scoped ComplexConjugate

/-! ### 1. Planar lines and orthogonal projection -/

/-- The real affine line $z_0 + \mathbb{R} v = \{z_0 + t \cdot v : t \in \mathbb{R}\}$ in
$\mathbb{C}$. -/
def lineThrough (z₀ v : ℂ) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ, z = z₀ + t • v}

theorem lineThrough_def (z₀ v : ℂ) :
    lineThrough z₀ v = {z : ℂ | ∃ t : ℝ, z = z₀ + t • v} := by rfl

@[simp, grind =]
theorem mem_lineThrough_iff {z₀ v z : ℂ} :
    z ∈ lineThrough z₀ v ↔ ∃ t : ℝ, z = z₀ + t • v := by rfl

/-- The basepoint $z_0$ belongs to `lineThrough z₀ v`. -/
theorem self_mem_lineThrough (z₀ v : ℂ) : z₀ ∈ lineThrough z₀ v := ⟨0, by simp⟩

/-- Any point of the form $z_0 + t \cdot v$ belongs to `lineThrough z₀ v`. -/
theorem add_smul_mem_lineThrough (z₀ v : ℂ) (t : ℝ) : z₀ + t • v ∈ lineThrough z₀ v := ⟨t, rfl⟩

/-- The displaced point $z_0 + v$ belongs to `lineThrough z₀ v`. -/
theorem add_mem_lineThrough (z₀ v : ℂ) : z₀ + v ∈ lineThrough z₀ v := ⟨1, by simp⟩

/-- `lineThrough z₀ v` is nonempty for all $z_0, v \in \mathbb{C}$. -/
theorem nonempty_lineThrough (z₀ v : ℂ) : (lineThrough z₀ v).Nonempty :=
  ⟨z₀, self_mem_lineThrough z₀ v⟩

/-- `lineThrough z₀ v` is convex over $\mathbb{R}$. -/
theorem convex_lineThrough (z₀ v : ℂ) : Convex ℝ (lineThrough z₀ v) := by
  rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ a b _ _ hab
  refine ⟨a * t₁ + b * t₂, ?_⟩
  have habC : (a : ℂ) + b = 1 := by exact_mod_cast hab
  simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination z₀ * habC

@[simp]
theorem lineThrough_neg (z₀ v : ℂ) : lineThrough z₀ (-v) = lineThrough z₀ v := by
  ext z
  constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨-t, by simp⟩

/-- Scaling the direction vector by a nonzero real scalar preserves `lineThrough z₀ v`. -/
theorem lineThrough_smul (z₀ v : ℂ) {c : ℝ} (hc : c ≠ 0) :
    lineThrough z₀ (c • v) = lineThrough z₀ v := by
  ext z
  constructor <;> rintro ⟨t, rfl⟩
  · exact ⟨t * c, by rw [mul_smul]⟩
  · exact ⟨t * c⁻¹, by rw [mul_smul, inv_smul_smul₀ hc]⟩

/-- Replacing the basepoint of `lineThrough z₀ v` by any point on the line preserves it. -/
theorem lineThrough_eq_of_mem {z₀ v z₁ : ℂ} (hz₁ : z₁ ∈ lineThrough z₀ v) :
    lineThrough z₁ v = lineThrough z₀ v := by
  rcases hz₁ with ⟨t₀, rfl⟩
  ext z
  constructor <;> rintro ⟨t, rfl⟩
  · exact ⟨t₀ + t, by rw [add_smul, add_assoc]⟩
  · exact ⟨t - t₀, by rw [sub_smul]; abel⟩

/-- If `lineThrough z₁ v₁ = lineThrough z₂ v₂` with $v_1 \ne 0$, then $v_1 = c \cdot v_2$ for some
$c \in \mathbb{R} \setminus \{0\}$. -/
theorem exists_smul_eq_of_lineThrough_eq {z₁ v₁ z₂ v₂ : ℂ} (hv₁ : v₁ ≠ 0)
    (h : lineThrough z₁ v₁ = lineThrough z₂ v₂) :
    ∃ c : ℝ, c ≠ 0 ∧ v₁ = c • v₂ := by
  rcases (h ▸ self_mem_lineThrough z₁ v₁ : z₁ ∈ lineThrough z₂ v₂) with ⟨t₀, ht₀⟩
  rcases (h ▸ add_mem_lineThrough z₁ v₁ : z₁ + v₁ ∈ lineThrough z₂ v₂) with ⟨t₁, ht₁⟩
  have hv_eq : v₁ = (t₁ - t₀) • v₂ := by
    calc
      v₁ = (z₁ + v₁) - z₁ := by abel
      _ = (z₂ + t₁ • v₂) - (z₂ + t₀ • v₂) := by rw [ht₁, ht₀]
      _ = (t₁ - t₀) • v₂ := by rw [sub_smul]; abel
  refine ⟨t₁ - t₀, fun hc ↦ ?_, hv_eq⟩
  rw [hc, zero_smul] at hv_eq
  exact hv₁ hv_eq

/-- Orthogonal projection of $z \in \mathbb{C}$ onto `lineThrough z₀ v`. -/
def lineProj (z₀ v z : ℂ) : ℂ :=
  z₀ + (((z - z₀) * star v).re / ‖v‖ ^ 2) • v

theorem lineProj_def (z₀ v z : ℂ) :
    lineProj z₀ v z = z₀ + (((z - z₀) * star v).re / ‖v‖ ^ 2) • v := by rfl

/-- `lineProj z₀ v z` lies on `lineThrough z₀ v`. -/
theorem lineProj_mem_lineThrough (z₀ v z : ℂ) : lineProj z₀ v z ∈ lineThrough z₀ v :=
  ⟨((z - z₀) * star v).re / ‖v‖ ^ 2, rfl⟩

private lemma mul_star_decomp {v : ℂ} (hv : v ≠ 0) (u : ℂ) :
    u = ((u * star v).re / ‖v‖ ^ 2) • v + ((u * star v).im / ‖v‖ ^ 2) • (Complex.I * v) := by
  have hv_c : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  have hv_sq : (‖v‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hv_c
  have hmul : u * (‖v‖ : ℂ) ^ 2 =
      ((u * star v).re : ℂ) * v + ((u * star v).im : ℂ) * (Complex.I * v) := by
    calc
      u * (‖v‖ : ℂ) ^ 2 = u * (star v * v) := by
        rw [Complex.star_def, mul_comm (conj v) v, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      _ = (u * star v) * v := (mul_assoc u (star v) v).symm
      _ = (((u * star v).re : ℂ) + ((u * star v).im : ℂ) * Complex.I) * v := by
        rw [Complex.re_add_im]
      _ = ((u * star v).re : ℂ) * v + ((u * star v).im : ℂ) * (Complex.I * v) := by ring
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
  apply mul_right_cancel₀ hv_sq
  rw [hmul]
  field_simp [hv_c]

/-- For $v \ne 0$, $\lVert z - \mathrm{lineProj}\ z_0\ v\ z \rVert =
\lvert \mathrm{Im}((z - z_0) \overline{v}) \rvert / \lVert v \rVert$. -/
theorem norm_sub_lineProj {z₀ v : ℂ} (hv : v ≠ 0) (z : ℂ) :
    ‖z - lineProj z₀ v z‖ = |((z - z₀) * star v).im| / ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdiff : z - lineProj z₀ v z =
      (((z - z₀) * star v).im / ‖v‖ ^ 2) • (Complex.I * v) := by
    have hdec := mul_star_decomp hv (z - z₀)
    rw [lineProj_def]
    calc
      z - (z₀ + (((z - z₀) * star v).re / ‖v‖ ^ 2) • v)
          = (z - z₀) - (((z - z₀) * star v).re / ‖v‖ ^ 2) • v := by abel
      _ = (((z - z₀) * star v).im / ‖v‖ ^ 2) • (Complex.I * v) := by nth_rw 1 [hdec]; abel
  have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
  rw [hdiff, norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, abs_div,
    abs_of_pos (sq_pos_of_pos hv_pos)]
  field_simp [hv_ne]

/-- For $v \ne 0$, `lineProj z₀ v z` minimizes distance from $z$ among all points on
`lineThrough z₀ v`. -/
theorem norm_sub_lineProj_le_of_mem {z₀ v z : ℂ} (hv : v ≠ 0) {w : ℂ}
    (hw : w ∈ lineThrough z₀ v) :
    ‖z - lineProj z₀ v z‖ ≤ ‖z - w‖ := by
  rcases hw with ⟨t, rfl⟩
  rw [norm_sub_lineProj hv z]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have him_v : (v * star v).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  have him_eq : ((z - (z₀ + t • v)) * star v).im = ((z - z₀) * star v).im := by
    have hexp : (z - (z₀ + t • v)) * star v = (z - z₀) * star v - t • (v * star v) := by
      simp only [Complex.real_smul]; ring
    rw [hexp, Complex.sub_im, Complex.smul_im, him_v, smul_zero, sub_zero]
  rw [div_le_iff₀ hv_pos, ← him_eq]
  calc
    |((z - (z₀ + t • v)) * star v).im| ≤ ‖(z - (z₀ + t • v)) * star v‖ := Complex.abs_im_le_norm _
    _ = ‖z - (z₀ + t • v)‖ * ‖v‖ := by rw [norm_mul, norm_star]

@[simp]
theorem infDist_lineThrough {z₀ v : ℂ} (hv : v ≠ 0) (z : ℂ) :
    Metric.infDist z (lineThrough z₀ v) = |((z - z₀) * star v).im| / ‖v‖ := by
  apply le_antisymm
  · calc
      Metric.infDist z (lineThrough z₀ v) ≤ dist z (lineProj z₀ v z) :=
        Metric.infDist_le_dist_of_mem (lineProj_mem_lineThrough z₀ v z)
      _ = |((z - z₀) * star v).im| / ‖v‖ := by rw [dist_eq_norm, norm_sub_lineProj hv z]
  · rw [Metric.le_infDist (nonempty_lineThrough z₀ v), ← norm_sub_lineProj hv z]
    intro w hw
    rw [dist_eq_norm]
    exact norm_sub_lineProj_le_of_mem hv hw

/-- For $v \ne 0$, $z \in \mathrm{lineThrough}\ z_0\ v$ iff
$\mathrm{Im}((z - z_0) \overline{v}) = 0$. -/
theorem mem_lineThrough_iff_im_mul_star_eq_zero {z₀ v z : ℂ} (hv : v ≠ 0) :
    z ∈ lineThrough z₀ v ↔ ((z - z₀) * star v).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    have him_v : (v * star v).im = 0 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    rw [add_sub_cancel_left, smul_mul_assoc, Complex.smul_im, him_v, smul_zero]
  · intro him
    have hnorm : ‖z - lineProj z₀ v z‖ = 0 := by
      rw [norm_sub_lineProj hv z, him, abs_zero, zero_div]
    rw [sub_eq_zero.mp (norm_eq_zero.mp hnorm)]
    exact lineProj_mem_lineThrough z₀ v z

/-- For $v \ne 0$, `lineThrough z₀ v` is closed in $\mathbb{C}$. -/
theorem isClosed_lineThrough {z₀ v : ℂ} (hv : v ≠ 0) : IsClosed (lineThrough z₀ v) := by
  have heq : lineThrough z₀ v = {z : ℂ | ((z - z₀) * star v).im = 0} := by
    ext z
    exact mem_lineThrough_iff_im_mul_star_eq_zero hv
  rw [heq]
  exact isClosed_eq
    (Complex.continuous_im.comp ((continuous_id.sub continuous_const).mul continuous_const))
    continuous_const

/-- A subset $L \subseteq \mathbb{C}$ is a **planar line** if $L = \mathrm{lineThrough}\ z_0\ v$
for some $z_0 \in \mathbb{C}$ and $v \ne 0$. -/
def IsLine (L : Set ℂ) : Prop :=
  ∃ z₀ v : ℂ, v ≠ 0 ∧ L = lineThrough z₀ v

theorem isLine_def (L : Set ℂ) :
    IsLine L ↔ ∃ z₀ v : ℂ, v ≠ 0 ∧ L = lineThrough z₀ v := by rfl

@[grind =]
theorem isLine_iff {L : Set ℂ} :
    IsLine L ↔ ∃ z₀ v : ℂ, v ≠ 0 ∧ L = lineThrough z₀ v := by rfl

/-- `lineThrough z₀ v` is a planar line whenever $v \ne 0$. -/
theorem isLine_lineThrough {z₀ v : ℂ} (hv : v ≠ 0) : IsLine (lineThrough z₀ v) :=
  ⟨z₀, v, hv, rfl⟩

/-- Every planar line is nonempty. -/
theorem IsLine.nonempty {L : Set ℂ} (hL : IsLine L) : L.Nonempty := by
  rcases hL with ⟨z₀, v, -, rfl⟩
  exact nonempty_lineThrough z₀ v

/-- Every planar line is closed in $\mathbb{C}$. -/
theorem IsLine.isClosed {L : Set ℂ} (hL : IsLine L) : IsClosed L := by
  rcases hL with ⟨z₀, v, hv, rfl⟩
  exact isClosed_lineThrough hv

/-- Every planar line is complete in $\mathbb{C}$. -/
theorem IsLine.isComplete {L : Set ℂ} (hL : IsLine L) : IsComplete L := hL.isClosed.isComplete

/-- Every planar line is located in $\mathbb{C}$. -/
theorem IsLine.isLocated {L : Set ℂ} (hL : IsLine L) : IsLocated L :=
  IsLocated.of_nonempty hL.nonempty

/-- Every planar line is convex over $\mathbb{R}$. -/
theorem IsLine.convex {L : Set ℂ} (hL : IsLine L) : Convex ℝ L := by
  rcases hL with ⟨z₀, v, -, rfl⟩
  exact convex_lineThrough z₀ v

/-- Any planar line $L$ containing $z_0$ has the form `lineThrough z₀ v` with $v \ne 0$. -/
theorem IsLine.exists_mem_eq_lineThrough {L : Set ℂ} (hL : IsLine L) {z₀ : ℂ} (hz₀ : z₀ ∈ L) :
    ∃ v : ℂ, v ≠ 0 ∧ L = lineThrough z₀ v := by
  rcases hL with ⟨_, v, hv, rfl⟩
  exact ⟨v, hv, (lineThrough_eq_of_mem hz₀).symm⟩

/-- Equivalence between `IsLine` and nonempty $1$-dimensional real affine subspaces of
$\mathbb{C}$. -/
theorem isLine_iff_exists_affineSubspace {L : Set ℂ} :
    IsLine L ↔ ∃ S : AffineSubspace ℝ ℂ,
      (S : Set ℂ).Nonempty ∧ Module.finrank ℝ S.direction = 1 ∧ L = (S : Set ℂ) := by
  constructor
  · rintro ⟨z₀, v, hv, rfl⟩
    refine ⟨AffineSubspace.mk' z₀ (ℝ ∙ v), ⟨z₀, AffineSubspace.self_mem_mk' z₀ (ℝ ∙ v)⟩, ?_, ?_⟩
    · rw [AffineSubspace.direction_mk', finrank_eq_one_iff']
      refine ⟨⟨v, Submodule.mem_span_singleton_self v⟩, fun hv₀ ↦ hv (congr_arg Subtype.val hv₀),
        fun ⟨w, hw⟩ ↦ ?_⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · ext z
      simp only [mem_lineThrough_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        Submodule.mem_span_singleton]
      constructor <;> rintro ⟨t, ht⟩
      · exact ⟨t, by rw [ht]; abel⟩
      · exact ⟨t, eq_add_of_sub_eq' ht.symm⟩
  · rintro ⟨S, ⟨z₀, hz₀⟩, hdim, rfl⟩
    obtain ⟨⟨v, hvS⟩, hv_ne, hspan⟩ := finrank_eq_one_iff'.mp hdim
    refine ⟨z₀, v, fun h0 ↦ hv_ne (Subtype.ext h0), ?_⟩
    ext z
    simp only [SetLike.mem_coe, mem_lineThrough_iff]
    constructor
    · intro hz
      obtain ⟨t, ht⟩ := hspan ⟨z -ᵥ z₀, S.vsub_mem_direction hz hz₀⟩
      exact ⟨t, eq_add_of_sub_eq' (congr_arg Subtype.val ht).symm⟩
    · rintro ⟨t, rfl⟩
      simpa only [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem t hvS) hz₀

/-- If $L$ is a planar line in $\mathbb{C}$, $\zeta_0 \in L$, and $\zeta \ne \zeta_0$, then there
exists $\zeta' \in L$ with $\lVert \zeta' - \zeta_0 \rVert \le 3 \lVert \zeta - \zeta_0 \rVert$
such that $\zeta \ne \zeta'$ implies $0 < \mathrm{infDist}\ \zeta\ L$. -/
theorem IsLine.exists_mem_norm_sub_le_three_mul {L : Set ℂ} (hL : IsLine L) {ζ₀ ζ : ℂ}
    (hζ₀ : ζ₀ ∈ L) (hζ : ζ ≠ ζ₀) :
    ∃ ζ' ∈ L, ‖ζ' - ζ₀‖ ≤ 3 * ‖ζ - ζ₀‖ ∧ (ζ ≠ ζ' → 0 < Metric.infDist ζ L) := by
  let A : Set ℂ := L ∩ Metric.closedBall ζ₀ (3 * ‖ζ - ζ₀‖)
  have hA_comp : IsCompact A :=
    (isCompact_closedBall ζ₀ (3 * ‖ζ - ζ₀‖)).inter_left hL.isClosed
  have hζ₀_A : ζ₀ ∈ A := ⟨hζ₀, by rw [Metric.mem_closedBall, dist_self]; positivity⟩
  have hA_ne : A.Nonempty := ⟨ζ₀, hζ₀_A⟩
  have h_inf_eq : Metric.infDist ζ A = Metric.infDist ζ L := by
    apply le_antisymm
    · rw [Metric.le_infDist hL.nonempty]
      intro z hzL
      by_cases hzB : ‖z - ζ₀‖ ≤ 3 * ‖ζ - ζ₀‖
      · exact Metric.infDist_le_dist_of_mem ⟨hzL, by rwa [Metric.mem_closedBall, dist_eq_norm]⟩
      · push Not at hzB
        have hlt : Metric.infDist ζ A < dist ζ z := by
          calc
            Metric.infDist ζ A ≤ dist ζ ζ₀ := Metric.infDist_le_dist_of_mem hζ₀_A
            _ = ‖ζ - ζ₀‖ := dist_eq_norm ζ ζ₀
            _ < 2 * ‖ζ - ζ₀‖ := lt_two_mul_self (norm_pos_iff.mpr (sub_ne_zero.mpr hζ))
            _ < ‖z - ζ₀‖ - ‖ζ - ζ₀‖ := by linarith
            _ ≤ ‖(z - ζ₀) - (ζ - ζ₀)‖ := norm_sub_norm_le (z - ζ₀) (ζ - ζ₀)
            _ = dist ζ z := by rw [sub_sub_sub_cancel_right, dist_comm, dist_eq_norm]
        exact hlt.le
    · exact Metric.infDist_le_infDist_of_subset Set.inter_subset_left hA_ne
  obtain ⟨ζ', ⟨hζ'L, hζ'B⟩, hpos⟩ :=
    exists_mem_imp_infDist_pos hA_comp.isComplete (isLocated_of_isCompact hA_comp hA_ne) ζ
  rw [Metric.mem_closedBall, dist_eq_norm] at hζ'B
  exact ⟨ζ', hζ'L, hζ'B, fun hne ↦ h_inf_eq ▸ hpos hne⟩

/-- For every planar line $L \subseteq \mathbb{C}$ and every $\zeta \in \mathbb{C}$, there exists
$a \in L$ such that $\zeta \ne a$ implies $0 < \mathrm{infDist}\ \zeta\ L$. -/
theorem IsLine.exists_mem_ne_imp_infDist_pos {L : Set ℂ} (hL : IsLine L) (ζ : ℂ) :
    ∃ a ∈ L, ζ ≠ a → 0 < Metric.infDist ζ L := by
  rcases hL with ⟨z₀, v, hv, rfl⟩
  refine ⟨lineProj z₀ v ζ, lineProj_mem_lineThrough z₀ v ζ, fun hne ↦ ?_⟩
  rw [infDist_lineThrough hv ζ, ← norm_sub_lineProj hv ζ]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)

/-! ### 2. Unique intersection of planar lines -/

/-- A subset $L_1 \subseteq \mathbb{C}$ **intersects** $L_2 \subseteq \mathbb{C}$ **uniquely** at
$\zeta$ if $\zeta \in L_1 \cap L_2$ and $0 < \mathrm{infDist}\ z\ L_2$ for every
$z \in L_1 \setminus \{\zeta\}$. -/
def IntersectsUniquelyAt (L₁ L₂ : Set ℂ) (ζ : ℂ) : Prop :=
  ζ ∈ L₁ ∩ L₂ ∧ ∀ z ∈ L₁ \ {ζ}, 0 < Metric.infDist z L₂

theorem intersectsUniquelyAt_def (L₁ L₂ : Set ℂ) (ζ : ℂ) :
    IntersectsUniquelyAt L₁ L₂ ζ ↔ ζ ∈ L₁ ∩ L₂ ∧ ∀ z ∈ L₁ \ {ζ}, 0 < Metric.infDist z L₂ := by
  rfl

@[grind =]
theorem intersectsUniquelyAt_iff {L₁ L₂ : Set ℂ} {ζ : ℂ} :
    IntersectsUniquelyAt L₁ L₂ ζ ↔ ζ ∈ L₁ ∩ L₂ ∧ ∀ z ∈ L₁ \ {ζ}, 0 < Metric.infDist z L₂ := by
  rfl

/-- If $L_1$ intersects $L_2$ uniquely at $\zeta$, then $L_1 \cap L_2 = \{\zeta\}$. -/
theorem IntersectsUniquelyAt.inter_eq_singleton {L₁ L₂ : Set ℂ} {ζ : ℂ}
    (h : IntersectsUniquelyAt L₁ L₂ ζ) : L₁ ∩ L₂ = {ζ} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz₁, hz₂⟩ ↦ ?_, fun h_eq ↦ h_eq ▸ h.1⟩
  by_contra hzζ
  have hpos : 0 < Metric.infDist z L₂ := h.2 z ⟨hz₁, hzζ⟩
  rw [Metric.infDist_zero_of_mem hz₂] at hpos
  exact lt_irrefl 0 hpos

/-- Two lines `lineThrough ζ v₁` and `lineThrough ζ v₂` ($v_1, v_2 \ne 0$) intersect uniquely at
$\zeta$ if and only if $\mathrm{Im}(v_1 \overline{v_2}) \ne 0$. -/
theorem intersectsUniquelyAt_lineThrough_iff {ζ v₁ v₂ : ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    IntersectsUniquelyAt (lineThrough ζ v₁) (lineThrough ζ v₂) ζ ↔ (v₁ * star v₂).im ≠ 0 := by
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂
  constructor
  · intro h
    have hz_mem : ζ + v₁ ∈ lineThrough ζ v₁ \ {ζ} := ⟨add_mem_lineThrough ζ v₁, by simp [hv₁]⟩
    have hpos := h.2 (ζ + v₁) hz_mem
    rwa [infDist_lineThrough hv₂ (ζ + v₁), add_sub_cancel_left, div_pos_iff_of_pos_right hv₂_pos,
      abs_pos] at hpos
  · intro him
    refine ⟨⟨self_mem_lineThrough ζ v₁, self_mem_lineThrough ζ v₂⟩, ?_⟩
    rintro z ⟨⟨t, rfl⟩, hzζ⟩
    have ht : t ≠ 0 := by rintro rfl; simp at hzζ
    rw [infDist_lineThrough hv₂ (ζ + t • v₁), add_sub_cancel_left, smul_mul_assoc,
      Complex.smul_im, smul_eq_mul, abs_mul, div_pos_iff_of_pos_right hv₂_pos]
    exact mul_pos (abs_pos.mpr ht) (abs_pos.mpr him)

/-- Symmetry of unique intersection for planar lines in $\mathbb{C}$. -/
theorem IntersectsUniquelyAt.symm {L₁ L₂ : Set ℂ} {ζ : ℂ}
    (h₁ : IsLine L₁) (h₂ : IsLine L₂) (h : IntersectsUniquelyAt L₁ L₂ ζ) :
    IntersectsUniquelyAt L₂ L₁ ζ := by
  obtain ⟨v₁, hv₁, hL₁⟩ := h₁.exists_mem_eq_lineThrough h.1.1
  obtain ⟨v₂, hv₂, hL₂⟩ := h₂.exists_mem_eq_lineThrough h.1.2
  rw [hL₁, hL₂] at h ⊢
  rw [intersectsUniquelyAt_lineThrough_iff hv₁ hv₂] at h
  rw [intersectsUniquelyAt_lineThrough_iff hv₂ hv₁]
  have hstar : (v₂ * star v₁).im = -(v₁ * star v₂).im := by
    have hconj : star (v₁ * star v₂) = v₂ * star v₁ := by simp [mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_im]
  rwa [hstar, neg_ne_zero]

/-- Commutativity equivalence of `IntersectsUniquelyAt` for planar lines. -/
theorem intersectsUniquelyAt_comm {L₁ L₂ : Set ℂ} {ζ : ℂ}
    (h₁ : IsLine L₁) (h₂ : IsLine L₂) :
    IntersectsUniquelyAt L₁ L₂ ζ ↔ IntersectsUniquelyAt L₂ L₁ ζ :=
  ⟨IntersectsUniquelyAt.symm h₁ h₂, IntersectsUniquelyAt.symm h₂ h₁⟩

/-- Any two lines `lineThrough z₁ v₁` and `lineThrough z₂ v₂` with
$\mathrm{Im}(v_1 \overline{v_2}) \ne 0$ intersect uniquely at some $\zeta \in \mathbb{C}$. -/
theorem exists_intersectsUniquelyAt_lineThrough (z₁ : ℂ) {v₁ : ℂ} (z₂ : ℂ) {v₂ : ℂ}
    (him : (v₁ * star v₂).im ≠ 0) :
    ∃ ζ : ℂ, IntersectsUniquelyAt (lineThrough z₁ v₁) (lineThrough z₂ v₂) ζ := by
  have hv₁ : v₁ ≠ 0 := by rintro rfl; simp at him
  have hv₂ : v₂ ≠ 0 := by rintro rfl; simp at him
  let t : ℝ := -((z₁ - z₂) * star v₂).im / (v₁ * star v₂).im
  let ζ : ℂ := z₁ + t • v₁
  have hζ₁ : ζ ∈ lineThrough z₁ v₁ := add_smul_mem_lineThrough z₁ v₁ t
  have hζ₂ : ζ ∈ lineThrough z₂ v₂ := by
    rw [mem_lineThrough_iff_im_mul_star_eq_zero hv₂]
    have hexp : (ζ - z₂) * star v₂ = (z₁ - z₂) * star v₂ + t • (v₁ * star v₂) := by
      dsimp only [ζ]; simp only [Complex.real_smul]; ring
    rw [hexp, Complex.add_im, Complex.smul_im, smul_eq_mul]
    dsimp only [t]
    rw [div_mul_cancel₀ _ him]
    ring
  refine ⟨ζ, ?_⟩
  rwa [← lineThrough_eq_of_mem hζ₁, ← lineThrough_eq_of_mem hζ₂,
    intersectsUniquelyAt_lineThrough_iff hv₁ hv₂]

/-! ### 3. Opposite sides and open half-planes -/

/-- Two points $w_1, w_2 \in \mathbb{C}$ lie on **opposite sides** of $L \subseteq \mathbb{C}$ if
$w_1 \notin L$, $w_2 \notin L$, and $[w_1, w_2] \cap L$ is nonempty. -/
def OppositeSidesOfLine (L : Set ℂ) (w₁ w₂ : ℂ) : Prop :=
  w₁ ∉ L ∧ w₂ ∉ L ∧ (segment ℝ w₁ w₂ ∩ L).Nonempty

theorem oppositeSidesOfLine_def (L : Set ℂ) (w₁ w₂ : ℂ) :
    OppositeSidesOfLine L w₁ w₂ ↔ w₁ ∉ L ∧ w₂ ∉ L ∧ (segment ℝ w₁ w₂ ∩ L).Nonempty := by rfl

@[grind =]
theorem oppositeSidesOfLine_iff {L : Set ℂ} {w₁ w₂ : ℂ} :
    OppositeSidesOfLine L w₁ w₂ ↔ w₁ ∉ L ∧ w₂ ∉ L ∧ (segment ℝ w₁ w₂ ∩ L).Nonempty := by rfl

@[symm]
theorem OppositeSidesOfLine.symm {L : Set ℂ} {w₁ w₂ : ℂ} (h : OppositeSidesOfLine L w₁ w₂) :
    OppositeSidesOfLine L w₂ w₁ := by
  refine ⟨h.2.1, h.1, ?_⟩
  rw [segment_symm]
  exact h.2.2

/-- Commutativity of `OppositeSidesOfLine`. -/
theorem oppositeSidesOfLine_comm {L : Set ℂ} {w₁ w₂ : ℂ} :
    OppositeSidesOfLine L w₁ w₂ ↔ OppositeSidesOfLine L w₂ w₁ :=
  ⟨OppositeSidesOfLine.symm, OppositeSidesOfLine.symm⟩

/-- First-point non-membership for `OppositeSidesOfLine`. -/
theorem OppositeSidesOfLine.left_notMem {L : Set ℂ} {w₁ w₂ : ℂ}
    (h : OppositeSidesOfLine L w₁ w₂) : w₁ ∉ L := h.1

/-- Second-point non-membership for `OppositeSidesOfLine`. -/
theorem OppositeSidesOfLine.right_notMem {L : Set ℂ} {w₁ w₂ : ℂ}
    (h : OppositeSidesOfLine L w₁ w₂) : w₂ ∉ L := h.2.1

/-- Points lying on opposite sides of $L$ are distinct. -/
theorem OppositeSidesOfLine.ne {L : Set ℂ} {w₁ w₂ : ℂ}
    (h : OppositeSidesOfLine L w₁ w₂) : w₁ ≠ w₂ := by
  rintro rfl
  rcases h.2.2 with ⟨z, hz_seg, hz_L⟩
  rw [segment_same, Set.mem_singleton_iff] at hz_seg
  exact h.1 (hz_seg ▸ hz_L)

private lemma im_affine_comb_sub_mul_star (z₀ v w₁ w₂ : ℂ) (t : ℝ) :
    ((((1 - t) • w₁ + t • w₂) - z₀) * star v).im =
      (1 - t) * ((w₁ - z₀) * star v).im + t * ((w₂ - z₀) * star v).im := by
  have hexp : (((1 - t) • w₁ + t • w₂) - z₀) * star v =
      (1 - t) • ((w₁ - z₀) * star v) + t • ((w₂ - z₀) * star v) := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hexp, Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]

/-- Algebraic criterion for opposite sides of `lineThrough z₀ v` ($v \ne 0$). -/
theorem oppositeSidesOfLine_lineThrough_iff {z₀ v w₁ w₂ : ℂ} (hv : v ≠ 0) :
    OppositeSidesOfLine (lineThrough z₀ v) w₁ w₂ ↔
      ((w₁ - z₀) * star v).im * ((w₂ - z₀) * star v).im < 0 := by
  set a := ((w₁ - z₀) * star v).im
  set b := ((w₂ - z₀) * star v).im
  constructor
  · rintro ⟨hw₁, hw₂, ⟨p, hp_seg, hp_L⟩⟩
    rw [mem_lineThrough_iff_im_mul_star_eq_zero hv] at hw₁ hw₂ hp_L
    change a ≠ 0 at hw₁
    change b ≠ 0 at hw₂
    rw [segment_eq_image_Icc] at hp_seg
    rcases hp_seg with ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    rw [im_affine_comb_sub_mul_star] at hp_L
    change (1 - t) * a + t * b = 0 at hp_L
    have ht_ne_zero : t ≠ 0 := by
      rintro rfl
      rw [sub_zero, one_mul, zero_mul, add_zero] at hp_L
      exact hw₁ hp_L
    have ht_ne_one : t ≠ 1 := by
      rintro rfl
      rw [sub_self, zero_mul, one_mul, zero_add] at hp_L
      exact hw₂ hp_L
    have ht_pos : 0 < t := lt_of_le_of_ne ht₀ ht_ne_zero.symm
    have ht_lt_one : t < 1 := lt_of_le_of_ne ht₁ ht_ne_one
    have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero hw₁
    have hmul : (1 - t) * a ^ 2 + t * (a * b) = 0 := by linear_combination a * hp_L
    nlinarith
  · intro hab
    have ha_ne : a ≠ 0 := fun ha ↦ by simp [ha] at hab
    have hb_ne : b ≠ 0 := fun hb ↦ by simp [hb] at hab
    have hsub_ne : a - b ≠ 0 := by
      intro hsub
      rw [sub_eq_zero.mp hsub] at hab
      nlinarith [sq_nonneg b]
    refine ⟨(mem_lineThrough_iff_im_mul_star_eq_zero hv).not.mpr ha_ne,
      (mem_lineThrough_iff_im_mul_star_eq_zero hv).not.mpr hb_ne, ?_⟩
    let t : ℝ := a / (a - b)
    have ht_prod : 0 < t * (1 - t) := by
      have h1mt : 1 - t = -b / (a - b) := by dsimp only [t]; field_simp [hsub_ne]; ring
      have hprod_eq : t * (1 - t) = -(a * b) / (a - b) ^ 2 := by
        rw [h1mt]
        dsimp only [t]
        rw [div_mul_div_comm, ← sq, mul_neg]
      rw [hprod_eq]
      exact div_pos (neg_pos.mpr hab) (sq_pos_of_ne_zero hsub_ne)
    refine ⟨(1 - t) • w₁ + t • w₂, ?_, ?_⟩
    · rw [segment_eq_image_Icc]
      exact ⟨t, ⟨by nlinarith, by nlinarith⟩, rfl⟩
    · rw [mem_lineThrough_iff_im_mul_star_eq_zero hv, im_affine_comb_sub_mul_star]
      change (1 - t) * a + t * b = 0
      dsimp only [t]
      field_simp [hsub_ne]
      ring

/-- The positive open half-plane
$\{z \in \mathbb{C} : 0 < \mathrm{Im}((z - z_0) \overline{v})\}$. -/
def posHalfPlane (z₀ v : ℂ) : Set ℂ :=
  {z : ℂ | 0 < ((z - z₀) * star v).im}

/-- The negative open half-plane
$\{z \in \mathbb{C} : \mathrm{Im}((z - z_0) \overline{v}) < 0\}$. -/
def negHalfPlane (z₀ v : ℂ) : Set ℂ :=
  {z : ℂ | ((z - z₀) * star v).im < 0}

theorem posHalfPlane_def (z₀ v : ℂ) :
    posHalfPlane z₀ v = {z : ℂ | 0 < ((z - z₀) * star v).im} := by rfl

theorem negHalfPlane_def (z₀ v : ℂ) :
    negHalfPlane z₀ v = {z : ℂ | ((z - z₀) * star v).im < 0} := by rfl

@[simp, grind =]
theorem mem_posHalfPlane_iff {z₀ v z : ℂ} :
    z ∈ posHalfPlane z₀ v ↔ 0 < ((z - z₀) * star v).im := by rfl

@[simp, grind =]
theorem mem_negHalfPlane_iff {z₀ v z : ℂ} :
    z ∈ negHalfPlane z₀ v ↔ ((z - z₀) * star v).im < 0 := by rfl

/-- `posHalfPlane z₀ v` is open in $\mathbb{C}$. -/
theorem isOpen_posHalfPlane (z₀ v : ℂ) : IsOpen (posHalfPlane z₀ v) :=
  isOpen_lt continuous_const
    (Complex.continuous_im.comp ((continuous_id.sub continuous_const).mul continuous_const))

/-- `negHalfPlane z₀ v` is open in $\mathbb{C}$. -/
theorem isOpen_negHalfPlane (z₀ v : ℂ) : IsOpen (negHalfPlane z₀ v) :=
  isOpen_lt
    (Complex.continuous_im.comp ((continuous_id.sub continuous_const).mul continuous_const))
    continuous_const

/-- `posHalfPlane z₀ v` is convex over $\mathbb{R}$. -/
theorem convex_posHalfPlane (z₀ v : ℂ) : Convex ℝ (posHalfPlane z₀ v) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_posHalfPlane_iff] at hw₁ hw₂ ⊢
  have hb_eq : a = 1 - b := eq_sub_of_add_eq hab
  rw [hb_eq, im_affine_comb_sub_mul_star]
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [sub_zero, one_mul, zero_mul, add_zero]; exact hw₁
  · have ha' : 0 ≤ 1 - b := hb_eq ▸ ha
    nlinarith

/-- `negHalfPlane z₀ v` is convex over $\mathbb{R}$. -/
theorem convex_negHalfPlane (z₀ v : ℂ) : Convex ℝ (negHalfPlane z₀ v) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_negHalfPlane_iff] at hw₁ hw₂ ⊢
  have hb_eq : a = 1 - b := eq_sub_of_add_eq hab
  rw [hb_eq, im_affine_comb_sub_mul_star]
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [sub_zero, one_mul, zero_mul, add_zero]; exact hw₁
  · have ha' : 0 ≤ 1 - b := hb_eq ▸ ha
    nlinarith

/-- `posHalfPlane z₀ v` and `negHalfPlane z₀ v` are disjoint. -/
theorem disjoint_posHalfPlane_negHalfPlane (z₀ v : ℂ) :
    Disjoint (posHalfPlane z₀ v) (negHalfPlane z₀ v) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦
    lt_asymm (mem_posHalfPlane_iff.mp hz₁) (mem_negHalfPlane_iff.mp hz₂)

/-- `posHalfPlane z₀ v` is disjoint from `lineThrough z₀ v`. -/
theorem disjoint_posHalfPlane_lineThrough (z₀ v : ℂ) :
    Disjoint (posHalfPlane z₀ v) (lineThrough z₀ v) := by
  refine Set.disjoint_left.mpr ?_
  rintro z hzpos ⟨t, rfl⟩
  rw [mem_posHalfPlane_iff] at hzpos
  have him_v : (v * star v).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  rw [add_sub_cancel_left, smul_mul_assoc, Complex.smul_im, him_v, smul_zero] at hzpos
  exact lt_irrefl 0 hzpos

/-- `negHalfPlane z₀ v` is disjoint from `lineThrough z₀ v`. -/
theorem disjoint_negHalfPlane_lineThrough (z₀ v : ℂ) :
    Disjoint (negHalfPlane z₀ v) (lineThrough z₀ v) := by
  refine Set.disjoint_left.mpr ?_
  rintro z hzneg ⟨t, rfl⟩
  rw [mem_negHalfPlane_iff] at hzneg
  have him_v : (v * star v).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  rw [add_sub_cancel_left, smul_mul_assoc, Complex.smul_im, him_v, smul_zero] at hzneg
  exact lt_irrefl 0 hzneg

/-- For $v \ne 0$, the union of the two open half-planes is `(lineThrough z₀ v)ᶜ`. -/
theorem posHalfPlane_union_negHalfPlane {z₀ v : ℂ} (hv : v ≠ 0) :
    posHalfPlane z₀ v ∪ negHalfPlane z₀ v = (lineThrough z₀ v)ᶜ := by
  ext z
  rw [Set.mem_union, mem_posHalfPlane_iff, mem_negHalfPlane_iff, Set.mem_compl_iff,
    mem_lineThrough_iff_im_mul_star_eq_zero hv]
  exact ⟨fun h h0 ↦ h.elim (fun hp ↦ lt_irrefl 0 (h0 ▸ hp)) (fun hn ↦ lt_irrefl 0 (h0 ▸ hn)),
    fun hne ↦ (Ne.lt_or_gt hne).symm⟩

/-- For $v \ne 0$, `metricCompl (lineThrough z₀ v)` equals `(lineThrough z₀ v)ᶜ`. -/
theorem metricCompl_lineThrough {z₀ v : ℂ} (hv : v ≠ 0) :
    metricCompl (lineThrough z₀ v) = (lineThrough z₀ v)ᶜ := by
  rw [metricCompl_eq_compl_closure, (isClosed_lineThrough hv).closure_eq]

/-- For $v \ne 0$, the union of the two open half-planes equals
`metricCompl (lineThrough z₀ v)`. -/
theorem posHalfPlane_union_negHalfPlane_eq_metricCompl {z₀ v : ℂ} (hv : v ≠ 0) :
    posHalfPlane z₀ v ∪ negHalfPlane z₀ v = metricCompl (lineThrough z₀ v) := by
  rw [posHalfPlane_union_negHalfPlane hv, metricCompl_lineThrough hv]

/-- Two points in `posHalfPlane z₀ v` do not lie on opposite sides of `lineThrough z₀ v`. -/
theorem not_oppositeSidesOfLine_of_mem_posHalfPlane {z₀ v w₁ w₂ : ℂ}
    (h₁ : w₁ ∈ posHalfPlane z₀ v) (h₂ : w₂ ∈ posHalfPlane z₀ v) :
    ¬ OppositeSidesOfLine (lineThrough z₀ v) w₁ w₂ := by
  rintro ⟨-, -, ⟨p, hp_seg, hp_L⟩⟩
  exact Set.disjoint_left.mp (disjoint_posHalfPlane_lineThrough z₀ v)
    ((convex_posHalfPlane z₀ v).segment_subset h₁ h₂ hp_seg) hp_L

/-- Two points in `negHalfPlane z₀ v` do not lie on opposite sides of `lineThrough z₀ v`. -/
theorem not_oppositeSidesOfLine_of_mem_negHalfPlane {z₀ v w₁ w₂ : ℂ}
    (h₁ : w₁ ∈ negHalfPlane z₀ v) (h₂ : w₂ ∈ negHalfPlane z₀ v) :
    ¬ OppositeSidesOfLine (lineThrough z₀ v) w₁ w₂ := by
  rintro ⟨-, -, ⟨p, hp_seg, hp_L⟩⟩
  exact Set.disjoint_left.mp (disjoint_negHalfPlane_lineThrough z₀ v)
    ((convex_negHalfPlane z₀ v).segment_subset h₁ h₂ hp_seg) hp_L

/-- For $v \ne 0$, points in opposite open half-planes lie on opposite sides of
`lineThrough z₀ v`. -/
theorem oppositeSidesOfLine_of_mem_posHalfPlane_of_mem_negHalfPlane {z₀ v w₁ w₂ : ℂ}
    (hv : v ≠ 0) (h₁ : w₁ ∈ posHalfPlane z₀ v) (h₂ : w₂ ∈ negHalfPlane z₀ v) :
    OppositeSidesOfLine (lineThrough z₀ v) w₁ w₂ :=
  (oppositeSidesOfLine_lineThrough_iff hv).mpr (mul_neg_of_pos_of_neg h₁ h₂)

/-- Symmetric form of `oppositeSidesOfLine_of_mem_posHalfPlane_of_mem_negHalfPlane`. -/
theorem oppositeSidesOfLine_of_mem_negHalfPlane_of_mem_posHalfPlane {z₀ v w₁ w₂ : ℂ}
    (hv : v ≠ 0) (h₁ : w₁ ∈ negHalfPlane z₀ v) (h₂ : w₂ ∈ posHalfPlane z₀ v) :
    OppositeSidesOfLine (lineThrough z₀ v) w₁ w₂ :=
  (oppositeSidesOfLine_lineThrough_iff hv).mpr (mul_neg_of_neg_of_pos h₁ h₂)

end Papers.arxiv_2502_09784

end

end
