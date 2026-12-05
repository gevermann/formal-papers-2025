module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi and Chengjie Yu,
   "Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on graphs",
   arXiv:2504.07361 (v1), https://arxiv.org/abs/2504.07361v1.
   Original paper copyright (c) 2025 Yongjie Shi and Chengjie Yu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_07361.SteklovSpectrum

/-!
# Boundary Extrema and Oscillation Estimates for Steklov Eigenfunctions

This module establishes the boundary maximum/minimum oscillation lower bound
$f(x_1) - f(x_0) \ge \sqrt{V_B} / (V_B - m_0)$ for a unit-norm zero-mean second Steklov
eigenfunction $f \in \mathbb{R}^B$, together with the two-point equal-measure rigidity
characterization when equality is attained.

## Main declarations

- `WeightedBoundaryGraph.exists_signed_eigenfunction_extrema`: existence of a unit-norm zero-mean
  $\sigma_2$-eigenfunction attaining a positive maximum of $|f|$ at $x_1$ and minimum at $x_0$.
- `WeightedBoundaryGraph.one_div_sqrt_boundaryVolume_le_of_abs_le`,
  `WeightedBoundaryGraph.eq_one_div_sqrt_boundaryVolume_iff`: lower bound
  $f(x_1) \ge 1 / \sqrt{V_B}$ and constant-modulus equality criterion.
- `WeightedBoundaryGraph.min_le_neg_mul_div_boundaryVolume_sub`,
  `WeightedBoundaryGraph.min_boundary_chain_le`,
  `WeightedBoundaryGraph.sqrt_boundaryVolume_div_le_sub`,
  `WeightedBoundaryGraph.ncard_eq_two_of_sub_eq_sqrt_boundaryVolume_div`: upper-bound chain for
  $f(x_0)$, oscillation bound $f(x_1) - f(x_0) \ge \sqrt{V_B} / (V_B - m_0)$, and two-point
  equal-measure rigidity at equality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.07361v1`, Section 3,
lines 266–296 and 330–339): boundary eigenfunction normalization and extrema `\label{eq-f-1}`,
maximum bound `\label{eq-f-max}`, minimum bound
`\label{eq-f-min}`, and equality characterization $|B| = 2$, $m_{x_0} = m_{x_1} = m_0$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
attribute [local instance] Classical.propDecidable

namespace Papers.arxiv_2504_07361

open SimpleGraph

namespace WeightedBoundaryGraph

/-! ### Boundary Extrema and Oscillation Estimates -/

section EigenfunctionExtrema

variable {V : Type*} [Finite V]

/-- When $|B| \ge 2$, there exist a unit-norm second Steklov eigenfunction $f \in \mathbb{R}^B$
orthogonal to $\mathbf{1}$ and boundary vertices $x_0, x_1 \in B$ such that $f(x_1) > 0$,
$|f(x)| \le f(x_1)$ for all $x \in B$, and $f(x_0) \le f(x)$ for all $x \in B$. -/
theorem exists_signed_eigenfunction_extrema (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) :
    ∃ (f : W.BoundarySpace) (x₀ x₁ : W.boundary),
      W.steklovOp hconn f = W.steklovEigenvalueFin hconn ⟨1, hB⟩ • f ∧
        ⟪f, W.constBoundary 1⟫_ℝ = 0 ∧
        ⟪f, f⟫_ℝ = 1 ∧
        ⟪W.differential (W.harmonicExtension hconn f),
          W.differential (W.harmonicExtension hconn f)⟫_ℝ =
            W.steklovEigenvalueFin hconn ⟨1, hB⟩ ∧
        0 < f x₁ ∧
        (∀ x : W.boundary, |f x| ≤ f x₁) ∧
        (∀ x : W.boundary, f x₀ ≤ f x) := by
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  obtain ⟨f₀, heig₀, horth₀, hnorm₀, henergy₀⟩ :=
    W.exists_norm_one_eigenfunction_secondSteklov hconn hB
  obtain ⟨b₀, hb₀⟩ := W.boundary_nonempty_of_two_le_ncard hB
  have huniv : (Finset.univ : Finset W.boundary).Nonempty := ⟨⟨b₀, hb₀⟩, Finset.mem_univ _⟩
  obtain ⟨x₁, -, hx₁_max⟩ :=
    Finset.exists_max_image Finset.univ (fun x : W.boundary ↦ |f₀ x|) huniv
  have hx₁_abs_pos : 0 < |f₀ x₁| := by
    refine lt_of_le_of_ne (abs_nonneg _) fun h0 ↦ ?_
    have hf₀_zero : f₀ = 0 := by
      ext x
      exact abs_eq_zero.mp
        (le_antisymm ((hx₁_max x (Finset.mem_univ x)).trans h0.symm.le) (abs_nonneg _))
    rw [hf₀_zero, inner_zero_left] at hnorm₀
    exact zero_ne_one hnorm₀
  let f : W.BoundarySpace := if 0 < f₀ x₁ then f₀ else -f₀
  obtain ⟨x₀, -, hx₀_min⟩ := Finset.exists_min_image Finset.univ (fun x : W.boundary ↦ f x) huniv
  refine ⟨f, x₀, x₁, ?_, ?_, ?_, ?_, ?_, ?_, fun x ↦ hx₀_min x (Finset.mem_univ x)⟩
  · dsimp only [f]; split_ifs <;> [exact heig₀; rw [map_neg, heig₀, smul_neg]]
  · dsimp only [f]; split_ifs <;> [exact horth₀; rw [inner_neg_left, horth₀, neg_zero]]
  · dsimp only [f]
    split_ifs <;> [exact hnorm₀; rw [inner_neg_left, inner_neg_right, neg_neg, hnorm₀]]
  · dsimp only [f]
    split_ifs
    · exact henergy₀
    · rw [map_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg, henergy₀]
  · dsimp only [f]
    split_ifs with hpos
    · exact hpos
    · rw [BoundarySpace.neg_apply]
      linarith [lt_of_le_of_ne (not_lt.mp hpos) (abs_pos.mp hx₁_abs_pos)]
  · intro x
    have hle := hx₁_max x (Finset.mem_univ x)
    dsimp only [f]
    split_ifs with hpos
    · rwa [abs_of_pos hpos] at hle
    · rw [BoundarySpace.neg_apply, BoundarySpace.neg_apply, abs_neg]
      rwa [abs_of_nonpos (not_lt.mp hpos)] at hle

end EigenfunctionExtrema

section BoundaryEstimates

variable {V : Type*} [Fintype V]

private lemma finsum_vertexMeasure_boundary (W : WeightedBoundaryGraph V) :
    (∑ᶠ x : W.boundary, W.vertexMeasure x.1) = W.boundaryVolume := by
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  rw [finsum_eq_sum_of_fintype, W.boundaryVolume_eq_sum]
  let emb : W.boundary ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (∑ x : W.boundary, W.vertexMeasure x.1) =
      ∑ x ∈ (Finset.univ : Finset W.boundary).map emb,
        if x ∈ W.boundary then W.vertexMeasure x else 0 := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [emb, x.2]
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxnot ↦ ?_
  have hxB : x ∉ W.boundary := fun hx ↦
    hxnot (Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
  simp only [hxB, ↓reduceIte]

private lemma oscillation_bound_identity (W : WeightedBoundaryGraph V)
    (hVB_pos : 0 < W.boundaryVolume) (hB : 2 ≤ W.boundary.ncard) :
    1 / √W.boundaryVolume -
        (-W.minBoundaryMeasure /
          ((W.boundaryVolume - W.minBoundaryMeasure) * √W.boundaryVolume)) =
      √W.boundaryVolume / (W.boundaryVolume - W.minBoundaryMeasure) := by
  have hsqrt_ne : √W.boundaryVolume ≠ 0 := (Real.sqrt_pos.mpr hVB_pos).ne'
  have hsub0_ne : W.boundaryVolume - W.minBoundaryMeasure ≠ 0 :=
    (W.boundaryVolume_sub_minBoundaryMeasure_pos hB).ne'
  field_simp
  rw [Real.sq_sqrt hVB_pos.le]
  ring

/-- If $f \in \mathbb{R}^B$ has unit norm $\langle f, f \rangle_B = 1$ and $|f(x)| \le f(x_1)$ for
all $x \in B$, then $f(x_1) \ge 1 / \sqrt{V_B}$. -/
theorem one_div_sqrt_boundaryVolume_le_of_abs_le (W : WeightedBoundaryGraph V)
    {f : W.BoundarySpace} (hf_norm : ⟪f, f⟫_ℝ = 1) {x₁ : W.boundary}
    (hx₁_max : ∀ x : W.boundary, |f x| ≤ f x₁) :
    1 / √W.boundaryVolume ≤ f x₁ := by
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  have hx₁_nn : 0 ≤ f x₁ := (abs_nonneg (f x₁)).trans (hx₁_max x₁)
  have hVB_pos : 0 < W.boundaryVolume := W.boundaryVolume_pos_of_nonempty ⟨x₁.1, x₁.2⟩
  have hsum_measure : (∑ x : W.boundary, W.vertexMeasure x.1) = W.boundaryVolume := by
    rw [← W.finsum_vertexMeasure_boundary, finsum_eq_sum_of_fintype]
  have h1_le : 1 ≤ f x₁ ^ 2 * W.boundaryVolume := by
    rw [← hf_norm, W.inner_boundarySpace_eq_finsum, finsum_eq_sum_of_fintype, ← hsum_measure,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hsq : f x ^ 2 ≤ f x₁ ^ 2 := by
      rw [← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx₁_max x) 2
    simpa only [sq] using mul_le_mul_of_nonneg_right hsq (W.vertexMeasure_pos x.1).le
  have hsqrt_pos : 0 < √W.boundaryVolume := Real.sqrt_pos.mpr hVB_pos
  rw [div_le_iff₀ hsqrt_pos]
  have hsq_le : 1 ^ 2 ≤ (f x₁ * √W.boundaryVolume) ^ 2 := by
    rw [one_pow, mul_pow, Real.sq_sqrt hVB_pos.le]; exact h1_le
  exact (sq_le_sq₀ zero_le_one (mul_nonneg hx₁_nn hsqrt_pos.le)).mp hsq_le

/-- Under $\langle f, f \rangle_B = 1$ and $|f(x)| \le f(x_1)$ for all $x \in B$, equality
$f(x_1) = 1 / \sqrt{V_B}$ holds if and only if $|f(x)| = 1 / \sqrt{V_B}$ for every $x \in B$. -/
theorem eq_one_div_sqrt_boundaryVolume_iff (W : WeightedBoundaryGraph V)
    {f : W.BoundarySpace} (hf_norm : ⟪f, f⟫_ℝ = 1) {x₁ : W.boundary}
    (hx₁_max : ∀ x : W.boundary, |f x| ≤ f x₁) :
    f x₁ = 1 / √W.boundaryVolume ↔
      ∀ x : W.boundary, |f x| = 1 / √W.boundaryVolume := by
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  have hx₁_nn : 0 ≤ f x₁ := (abs_nonneg (f x₁)).trans (hx₁_max x₁)
  refine ⟨fun heq x ↦ ?_, fun hall ↦ by rw [← abs_of_nonneg hx₁_nn]; exact hall x₁⟩
  have hVB_pos : 0 < W.boundaryVolume := W.boundaryVolume_pos_of_nonempty ⟨x₁.1, x₁.2⟩
  have hsum_measure : (∑ y : W.boundary, W.vertexMeasure y.1) = W.boundaryVolume := by
    rw [← W.finsum_vertexMeasure_boundary, finsum_eq_sum_of_fintype]
  have hfx₁_sq : f x₁ ^ 2 * W.boundaryVolume = 1 := by
    rw [heq, div_pow, one_pow, Real.sq_sqrt hVB_pos.le, one_div_mul_cancel hVB_pos.ne']
  have hnorm_sum : ∑ y : W.boundary, f y ^ 2 * W.vertexMeasure y.1 = 1 := by
    rw [← hf_norm, W.inner_boundarySpace_eq_finsum, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff_zero : ∑ y : W.boundary, (f x₁ ^ 2 - |f y| ^ 2) * W.vertexMeasure y.1 = 0 := by
    have hrew : (∑ y : W.boundary, (f x₁ ^ 2 - |f y| ^ 2) * W.vertexMeasure y.1) =
        f x₁ ^ 2 * (∑ y : W.boundary, W.vertexMeasure y.1) -
          ∑ y : W.boundary, f y ^ 2 * W.vertexMeasure y.1 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [sq_abs]; ring
    rw [hrew, hsum_measure, hfx₁_sq, hnorm_sum, sub_self]
  have hterm_nn : ∀ y ∈ (Finset.univ : Finset W.boundary),
      0 ≤ (f x₁ ^ 2 - |f y| ^ 2) * W.vertexMeasure y.1 := fun y _ ↦
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) (hx₁_max y) 2))
      (W.vertexMeasure_pos y.1).le
  have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero x (Finset.mem_univ x)
  have hsq_eq : |f x| ^ 2 = f x₁ ^ 2 := by
    linarith [(mul_eq_zero.mp hx_zero).resolve_right (W.vertexMeasure_pos x.1).ne']
  have hle2 : f x₁ ≤ |f x| := (sq_le_sq₀ hx₁_nn (abs_nonneg _)).mp hsq_eq.symm.le
  exact (le_antisymm (hx₁_max x) hle2).trans heq

/-- If $|B| \ge 2$, $\langle f, \mathbf{1} \rangle_B = 0$, $x_1 \in B$, and $f(x_0) \le f(x)$ for
all $x \in B$, then $f(x_0) \le -f(x_1) m_{x_1} / (V_B - m_{x_1})$. -/
theorem min_le_neg_mul_div_boundaryVolume_sub (W : WeightedBoundaryGraph V)
    (hB : 2 ≤ W.boundary.ncard) {f : W.BoundarySpace}
    (hf_orth : ⟪f, W.constBoundary 1⟫_ℝ = 0) (x₁ : W.boundary) {x₀ : W.boundary}
    (hx₀_min : ∀ x : W.boundary, f x₀ ≤ f x) :
    f x₀ ≤ -f x₁ * W.vertexMeasure x₁.1 / (W.boundaryVolume - W.vertexMeasure x₁.1) := by
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  have hsub_pos : 0 < W.boundaryVolume - W.vertexMeasure x₁.1 :=
    W.boundaryVolume_sub_vertexMeasure_pos x₁.2 hB
  have hsum_measure : (∑ x : W.boundary, W.vertexMeasure x.1) = W.boundaryVolume := by
    rw [← W.finsum_vertexMeasure_boundary, finsum_eq_sum_of_fintype]
  have horth_sum : ∑ x : W.boundary, f x * W.vertexMeasure x.1 = 0 := by
    rw [← hf_orth, W.inner_boundarySpace_eq_finsum, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have herase_f := Finset.add_sum_erase (Finset.univ : Finset W.boundary)
    (fun x : W.boundary ↦ f x * W.vertexMeasure x.1) (Finset.mem_univ x₁)
  have herase_m :
      ∑ x ∈ (Finset.univ : Finset W.boundary).erase x₁, W.vertexMeasure x.1 =
        W.boundaryVolume - W.vertexMeasure x₁.1 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset W.boundary)
      (fun x : W.boundary ↦ W.vertexMeasure x.1) (Finset.mem_univ x₁)
    linarith [hsum_measure]
  refine (le_div_iff₀ hsub_pos).mpr ?_
  calc
    f x₀ * (W.boundaryVolume - W.vertexMeasure x₁.1)
      = ∑ x ∈ (Finset.univ : Finset W.boundary).erase x₁, f x₀ * W.vertexMeasure x.1 := by
          rw [← Finset.mul_sum, herase_m]
    _ ≤ ∑ x ∈ (Finset.univ : Finset W.boundary).erase x₁, f x * W.vertexMeasure x.1 :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_right (hx₀_min x) (W.vertexMeasure_pos x.1).le
    _ = -f x₁ * W.vertexMeasure x₁.1 := by linarith [herase_f, horth_sum]

/-- Chain of upper bounds on the minimum $f(x_0)$ of a unit-norm zero-mean boundary function $f$
with $|f(x)| \le f(x_1)$:
$f(x_0) \le -\frac{f(x_1) m_{x_1}}{V_B - m_{x_1}} \le -\frac{m_{x_1}}{(V_B - m_{x_1})\sqrt{V_B}}
\le -\frac{m_0}{(V_B - m_0)\sqrt{V_B}}$. -/
theorem min_boundary_chain_le (W : WeightedBoundaryGraph V)
    (hB : 2 ≤ W.boundary.ncard) {f : W.BoundarySpace}
    (hf_orth : ⟪f, W.constBoundary 1⟫_ℝ = 0) (hf_norm : ⟪f, f⟫_ℝ = 1)
    {x₁ x₀ : W.boundary} (hx₁_max : ∀ x : W.boundary, |f x| ≤ f x₁)
    (hx₀_min : ∀ x : W.boundary, f x₀ ≤ f x) :
    f x₀ ≤ -f x₁ * W.vertexMeasure x₁.1 / (W.boundaryVolume - W.vertexMeasure x₁.1) ∧
      -f x₁ * W.vertexMeasure x₁.1 / (W.boundaryVolume - W.vertexMeasure x₁.1) ≤
        -W.vertexMeasure x₁.1 /
          ((W.boundaryVolume - W.vertexMeasure x₁.1) * √W.boundaryVolume) ∧
      -W.vertexMeasure x₁.1 /
          ((W.boundaryVolume - W.vertexMeasure x₁.1) * √W.boundaryVolume) ≤
        -W.minBoundaryMeasure /
          ((W.boundaryVolume - W.minBoundaryMeasure) * √W.boundaryVolume) := by
  have h1 := W.min_le_neg_mul_div_boundaryVolume_sub hB hf_orth x₁ hx₀_min
  have hmax := W.one_div_sqrt_boundaryVolume_le_of_abs_le hf_norm hx₁_max
  have hVB_pos : 0 < W.boundaryVolume := W.boundaryVolume_pos_of_nonempty ⟨x₁.1, x₁.2⟩
  have hsqrt_pos : 0 < √W.boundaryVolume := Real.sqrt_pos.mpr hVB_pos
  have hsub1_pos : 0 < W.boundaryVolume - W.vertexMeasure x₁.1 :=
    W.boundaryVolume_sub_vertexMeasure_pos x₁.2 hB
  have hsub0_pos : 0 < W.boundaryVolume - W.minBoundaryMeasure :=
    W.boundaryVolume_sub_minBoundaryMeasure_pos hB
  have hm1_pos : 0 < W.vertexMeasure x₁.1 := W.vertexMeasure_pos x₁.1
  refine ⟨h1, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hmax (div_pos hm1_pos hsub1_pos).le
    have hrew_l :
        -(f x₁ * (W.vertexMeasure x₁.1 / (W.boundaryVolume - W.vertexMeasure x₁.1))) =
          -f x₁ * W.vertexMeasure x₁.1 / (W.boundaryVolume - W.vertexMeasure x₁.1) := by ring
    have hrew_r :
        -(1 / √W.boundaryVolume *
            (W.vertexMeasure x₁.1 / (W.boundaryVolume - W.vertexMeasure x₁.1))) =
          -W.vertexMeasure x₁.1 /
            ((W.boundaryVolume - W.vertexMeasure x₁.1) * √W.boundaryVolume) := by field_simp
    linarith
  · have hm0_le : W.minBoundaryMeasure ≤ W.vertexMeasure x₁.1 := W.minBoundaryMeasure_le x₁.2
    have hfrac :
        W.minBoundaryMeasure /
            ((W.boundaryVolume - W.minBoundaryMeasure) * √W.boundaryVolume) ≤
          W.vertexMeasure x₁.1 /
            ((W.boundaryVolume - W.vertexMeasure x₁.1) * √W.boundaryVolume) := by
      rw [div_le_div_iff₀ (mul_pos hsub0_pos hsqrt_pos) (mul_pos hsub1_pos hsqrt_pos)]
      have hvb_mul := mul_le_mul_of_nonneg_right hm0_le hVB_pos.le
      have hdiff := mul_nonneg (sub_nonneg.mpr hvb_mul) hsqrt_pos.le
      linarith
    linarith [neg_div ((W.boundaryVolume - W.vertexMeasure x₁.1) * √W.boundaryVolume)
        (W.vertexMeasure x₁.1),
      neg_div ((W.boundaryVolume - W.minBoundaryMeasure) * √W.boundaryVolume)
        W.minBoundaryMeasure]

/-- Oscillation lower bound $f(x_1) - f(x_0) \ge \sqrt{V_B} / (V_B - m_0)$ for a unit-norm
zero-mean boundary function $f \in \mathbb{R}^B$ with $|f(x)| \le f(x_1)$ and $f(x_0) \le f(x)$. -/
theorem sqrt_boundaryVolume_div_le_sub (W : WeightedBoundaryGraph V)
    (hB : 2 ≤ W.boundary.ncard) {f : W.BoundarySpace}
    (hf_orth : ⟪f, W.constBoundary 1⟫_ℝ = 0) (hf_norm : ⟪f, f⟫_ℝ = 1)
    {x₁ x₀ : W.boundary} (hx₁_max : ∀ x : W.boundary, |f x| ≤ f x₁)
    (hx₀_min : ∀ x : W.boundary, f x₀ ≤ f x) :
    √W.boundaryVolume / (W.boundaryVolume - W.minBoundaryMeasure) ≤ f x₁ - f x₀ := by
  have hmax := W.one_div_sqrt_boundaryVolume_le_of_abs_le hf_norm hx₁_max
  obtain ⟨hmin1, hmin2, hmin3⟩ := W.min_boundary_chain_le hB hf_orth hf_norm hx₁_max hx₀_min
  have hVB_pos : 0 < W.boundaryVolume := W.boundaryVolume_pos_of_nonempty ⟨x₁.1, x₁.2⟩
  linarith [W.oscillation_bound_identity hVB_pos hB]

/-- If the oscillation $f(x_1) - f(x_0)$ of a unit-norm zero-mean boundary function attains the
lower bound $\sqrt{V_B} / (V_B - m_0)$, then $|B| = 2$, $m_x = m_0$ for all $x \in B$, and
$B = \{x_0, x_1\}$. -/
theorem ncard_eq_two_of_sub_eq_sqrt_boundaryVolume_div (W : WeightedBoundaryGraph V)
    (hB : 2 ≤ W.boundary.ncard) {f : W.BoundarySpace}
    (hf_orth : ⟪f, W.constBoundary 1⟫_ℝ = 0) (hf_norm : ⟪f, f⟫_ℝ = 1)
    {x₁ x₀ : W.boundary} (hx₁_max : ∀ x : W.boundary, |f x| ≤ f x₁)
    (hx₀_min : ∀ x : W.boundary, f x₀ ≤ f x)
    (heq : f x₁ - f x₀ = √W.boundaryVolume / (W.boundaryVolume - W.minBoundaryMeasure)) :
    W.boundary.ncard = 2 ∧
      (∀ x ∈ W.boundary, W.vertexMeasure x = W.minBoundaryMeasure) ∧
      W.boundary = {x₀.1, x₁.1} := by
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  have hmax := W.one_div_sqrt_boundaryVolume_le_of_abs_le hf_norm hx₁_max
  obtain ⟨hmin1, hmin2, hmin3⟩ := W.min_boundary_chain_le hB hf_orth hf_norm hx₁_max hx₀_min
  have hVB_pos : 0 < W.boundaryVolume := W.boundaryVolume_pos_of_nonempty ⟨x₁.1, x₁.2⟩
  have hsqrt_pos : 0 < √W.boundaryVolume := Real.sqrt_pos.mpr hVB_pos
  have hsqrt_ne : √W.boundaryVolume ≠ 0 := hsqrt_pos.ne'
  have hsub0_pos : 0 < W.boundaryVolume - W.minBoundaryMeasure :=
    W.boundaryVolume_sub_minBoundaryMeasure_pos hB
  have hsub0_ne : W.boundaryVolume - W.minBoundaryMeasure ≠ 0 := hsub0_pos.ne'
  have hm0_pos : 0 < W.minBoundaryMeasure := W.minBoundaryMeasure_pos ⟨x₁.1, x₁.2⟩
  have hcomb := W.oscillation_bound_identity hVB_pos hB
  have hfx₁_eq : f x₁ = 1 / √W.boundaryVolume := by linarith
  have hfx₀_eq :
      f x₀ = -W.minBoundaryMeasure /
        ((W.boundaryVolume - W.minBoundaryMeasure) * √W.boundaryVolume) := by linarith
  have habs_all := (W.eq_one_div_sqrt_boundaryVolume_iff hf_norm hx₁_max).mp hfx₁_eq
  have hfx₀_neg : f x₀ < 0 := by
    rw [hfx₀_eq, neg_div]
    exact neg_lt_zero.mpr (div_pos hm0_pos (mul_pos hsub0_pos hsqrt_pos))
  have hfx₀_abs : f x₀ = -(1 / √W.boundaryVolume) := by
    have h := habs_all x₀; rw [abs_of_neg hfx₀_neg] at h; linarith
  have hVB_eq_two : W.boundaryVolume = 2 * W.minBoundaryMeasure := by
    have heq0 := hfx₀_abs.symm.trans hfx₀_eq
    field_simp at heq0
    linarith
  have hsum_measure : (∑ x : W.boundary, W.vertexMeasure x.1) = W.boundaryVolume := by
    rw [← W.finsum_vertexMeasure_boundary, finsum_eq_sum_of_fintype]
  have hcard_eq : Fintype.card W.boundary = W.boundary.ncard := by
    rw [← Nat.card_eq_fintype_card, _root_.Nat.card_coe_set_eq]
  have hncard_le : W.boundary.ncard ≤ 2 := by
    have hle_sum : (W.boundary.ncard : ℝ) * W.minBoundaryMeasure ≤ W.boundaryVolume := by
      calc
        (W.boundary.ncard : ℝ) * W.minBoundaryMeasure
          = ∑ _x : W.boundary, W.minBoundaryMeasure := by
              rw [Finset.sum_const, Finset.card_univ, hcard_eq, nsmul_eq_mul]
        _ ≤ ∑ x : W.boundary, W.vertexMeasure x.1 :=
              Finset.sum_le_sum fun x _ ↦ W.minBoundaryMeasure_le x.2
        _ = W.boundaryVolume := hsum_measure
    have hmul2 :
        (W.boundary.ncard : ℝ) * W.minBoundaryMeasure ≤ ((2 : ℕ) : ℝ) * W.minBoundaryMeasure := by
      push_cast; linarith
    exact Nat.cast_le.mp (le_of_mul_le_mul_right hmul2 hm0_pos)
  have hncard_eq : W.boundary.ncard = 2 := le_antisymm hncard_le hB
  have hm_eq : ∀ x ∈ W.boundary, W.vertexMeasure x = W.minBoundaryMeasure := by
    have hdiff0 : ∑ x : W.boundary, (W.vertexMeasure x.1 - W.minBoundaryMeasure) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_measure, Finset.sum_const, Finset.card_univ, hcard_eq,
        hncard_eq, nsmul_eq_mul, hVB_eq_two]
      norm_num
    intro x hx
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ ↦ sub_nonneg.mpr (W.minBoundaryMeasure_le y.2))).mp hdiff0 ⟨x, hx⟩
      (Finset.mem_univ _)
    linarith
  have hx₀x₁_ne : x₀.1 ≠ x₁.1 := fun hval ↦ by
    have hsub_pos : 0 < f x₁ - f x₀ := heq ▸ div_pos hsqrt_pos hsub0_pos
    rw [Subtype.ext hval, sub_self] at hsub_pos
    exact lt_irrefl 0 hsub_pos
  have hB_pair : W.boundary = {x₀.1, x₁.1} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ W.boundary.toFinite).symm
    · rintro z (rfl | rfl) <;> [exact x₀.2; exact x₁.2]
    · rw [Set.ncard_pair hx₀x₁_ne, hncard_eq]
  exact ⟨hncard_eq, hm_eq, hB_pair⟩

end BoundaryEstimates

end WeightedBoundaryGraph

end Papers.arxiv_2504_07361
