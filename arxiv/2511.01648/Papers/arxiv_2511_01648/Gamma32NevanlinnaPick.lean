module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import «Papers».arxiv_2511_01648.«TetrablockRealization»

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz

/-!
# Section 5: $2 \times 2$ Schur Realization and Nevanlinna–Pick Reduction for $\Gamma_{E(3;2;1,2)}$

This module formalizes the Grace quadratic-polarization characterization of $\Gamma_{E(3;2;1,2)}$
together with Theorems 5.3 (`\label{nevalina1}`) and 5.4 of Keshari, Mandal, and Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
(`arXiv:2511.01648`, Section 5, lines 1423–1442), including exact counterexamples and sharp repairs
for the typos in the source statements:

1. **Tetrablock-slice characterization (`mem_closedGamma32_iff_tetrablockSlice`)**:
   $s \in \Gamma_{E(3;2;1,2)}$ if and only if $2 - z s_1 \neq 0$ and `gamma32PickSlice s z ∈
   closedTetrablock` for every $z \in \mathbb{D}$ (also transferred to the Section 1 coordinate
   ordering `closedGamma32Intro` via `gamma32PermCLE`).
2. **Theorem 5.3 (`gamma32_schur_realization`, `gamma32_psi_defect_identity`)**:
   For $s \in \mathcal{O}(\mathbb{D}, \Gamma_{E(3;2;1,2)})$ and every $z \in \mathbb{D}$, there
   exists a unique (on $\mathbb{D}$) $F^{(z)} \in \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$
   realizing `gamma32PickSlice (s ·) z` with per-$z$ boundary-modulus balance,
   $F^{(z)}_{10} \equiv 0$ or outer, and $F^{(z)}_{10}(0) \ge 0$, satisfying the exact two-point
   defect identity for $\Psi_{(3)}(s(\lambda), z)$ (`gamma32Pencil`).
   *Counterexamples (`counterexample_thm53_det_denom_typo`,
   `counterexample_thm53_sup_uniqueness`)*: line 1425 of the source writes denominator
   $1 - x_2(\lambda) z$ instead of $2 - x_2(\lambda) z$ for $\det \mathcal{F}^{(z)}$ (which
   exceeds $1$ in modulus on $G_{E(3;2;1,2)}$), and line 1426's global $\sup_{|z|<1}$ boundary
   equality fails uniqueness without per-$z$ balance.
3. **Theorem 5.4 (`gamma32_nevanlinnaPick_forward`, `gamma32_nevanlinnaPick_slice_iff`,
   `gamma32_nevanlinnaPick_coherent_iff`)**:
   Proves the forward direction `(1) → (2)` cleanly, disproves the source typo
   $p_{2j}^{(z)} = \frac{x_{2j} - 2 z x_{3j}}{2 - z x_{2j}}$ (`x_{3j}` instead of `x_{4j}`,
   `counterexample_thm54_p2_typo`, failing even for $n = 1$), disproves the unguarded `(2) → (1)`
   converse even for the repaired slice (`counterexample_thm54_reverse_unguarded`, for $n = 2$
   distinct nodes in $G_{E(3;2;1,2)}$), provides both the per-$z$ tetrablock equivalence
   (`gamma32_nevanlinnaPick_slice_iff`) and the coherent holomorphic equivalence
   (`gamma32_nevanlinnaPick_coherent_iff`), and constructs a non-constant holomorphic witness into
   $G_{E(3;2;1,2)}$ (`exists_nonconst_holomorphic_openGamma32`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2511_01648

/-! ### 1. Tetrablock Slice of $\Gamma_{E(3;2;1,2)}$ and Quadratic Polarization -/

/-- The Section 5 tetrablock slice of $s \in \mathbb{C}^5$ at $z \in \mathbb{D}$:
`gamma32PickSlice s z` $= \left(\frac{2 s_0 - z s_2}{2 - z s_1},\ \frac{s_1 - 2 z s_3}{2 - z s_1},\
\frac{s_2 - 2 z s_4}{2 - z s_1}\right)$ (`Rich_Structure-2.tex` line 1440 with $x_{3j}$
repaired to $x_{4j}$, i.e., `s 3` in $0$-based indexing). -/
def gamma32PickSlice (s : Fin 5 → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  ![(2 * s 0 - z * s 2) / (2 - z * s 1),
    (s 1 - 2 * z * s 3) / (2 - z * s 1),
    (s 2 - 2 * z * s 4) / (2 - z * s 1)]

theorem gamma32PickSlice_def (s : Fin 5 → ℂ) (z : ℂ) :
    gamma32PickSlice s z =
      ![(2 * s 0 - z * s 2) / (2 - z * s 1),
        (s 1 - 2 * z * s 3) / (2 - z * s 1),
        (s 2 - 2 * z * s 4) / (2 - z * s 1)] := rfl

private lemma exists_add_and_mul_eq_complex (Δ P : ℂ) : ∃ u v : ℂ, u + v = Δ ∧ u * v = P := by
  let q : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (Δ ^ 2 - 4 * P)
  have hdeg : q.degree ≠ 0 := by
    have hd : q.degree = 2 := Polynomial.degree_X_pow_sub_C (by decide) _
    rw [hd]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg
  have hr2 : r ^ 2 = Δ ^ 2 - 4 * P := by
    have h0 : r ^ 2 - (Δ ^ 2 - 4 * P) = 0 := by simpa [q, Polynomial.IsRoot] using hr
    exact sub_eq_zero.mp h0
  refine ⟨(Δ + r) / 2, (Δ - r) / 2, by ring, ?_⟩
  calc (Δ + r) / 2 * ((Δ - r) / 2) = (Δ ^ 2 - r ^ 2) / 4 := by ring
    _ = (Δ ^ 2 - (Δ ^ 2 - 4 * P)) / 4 := by rw [hr2]
    _ = P := by ring

private lemma norm_le_one_of_one_sub_mul_ne_zero {a : ℂ}
    (h : ∀ z ∈ unitDisc, 1 - a * z ≠ 0) : ‖a‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hgt; linarith
  have hz : a⁻¹ ∈ unitDisc := by
    rw [mem_unitDisc_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt
  exact h a⁻¹ hz (by simp [mul_inv_cancel₀ ha0])

private lemma quad_ne_zero_unitDisc_bounds {s₁ s₃ : ℂ}
    (hden : ∀ z ∈ unitDisc, 1 - s₁ * z + s₃ * z ^ 2 ≠ 0) :
    ‖s₁‖ ≤ 2 ∧ ∀ z ∈ unitDisc, 2 - z * s₁ ≠ 0 := by
  obtain ⟨u, v, huv_sum, huv_mul⟩ := exists_add_and_mul_eq_complex s₁ s₃
  have hfact : ∀ z : ℂ, 1 - s₁ * z + s₃ * z ^ 2 = (1 - u * z) * (1 - v * z) := fun z ↦ by
    rw [← huv_sum, ← huv_mul]; ring
  have hu_le : ‖u‖ ≤ 1 := norm_le_one_of_one_sub_mul_ne_zero fun z hz h0 ↦
    hden z hz (by rw [hfact z, h0, zero_mul])
  have hv_le : ‖v‖ ≤ 1 := norm_le_one_of_one_sub_mul_ne_zero fun z hz h0 ↦
    hden z hz (by rw [hfact z, h0, mul_zero])
  have hs1 : ‖s₁‖ ≤ 2 := by
    calc ‖s₁‖ = ‖u + v‖ := by rw [huv_sum]
      _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ ≤ 1 + 1 := add_le_add hu_le hv_le
      _ = 2 := by norm_num
  refine ⟨hs1, fun z hz h2 ↦ ?_⟩
  have hlt : ‖z * s₁‖ < 2 := by
    rw [norm_mul]
    have hz1 : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
    calc ‖z‖ * ‖s₁‖ ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left hs1 (norm_nonneg _)
      _ < 1 * 2 := mul_lt_mul_of_pos_right hz1 (by norm_num)
      _ = 2 := one_mul 2
  have heq : z * s₁ = 2 := by linear_combination -h2
  rw [heq, Complex.norm_ofNat] at hlt
  exact lt_irrefl 2 hlt

private lemma norm_mobius_pair_sq_diff (z u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖2 - z * (u + v)‖ ^ 2 - ‖u + v - 2 * z * u * v‖ ^ 2 = (1 - ‖z‖ ^ 2) * ‖u - v‖ ^ 2 := by
  have hu0 : u.re * u.re + u.im * u.im - 1 = 0 := by
    have := congrArg (· ^ 2) hu
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    linarith
  have hv0 : v.re * v.re + v.im * v.im - 1 = 0 := by
    have := congrArg (· ^ 2) hv
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    linarith
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat]
  linear_combination
    (-4 * (z.re * z.re + z.im * z.im) * (v.re * v.re + v.im * v.im) +
        4 * (z.re * v.re - z.im * v.im) + 2 * (z.re * z.re + z.im * z.im) - 2) * hu0 +
      (4 * (z.re * u.re - z.im * u.im) - 2 * (z.re * z.re + z.im * z.im) - 2) * hv0

private lemma norm_mobius_pair_le_of_norm_eq_one {z : ℂ} (hz : z ∈ unitDisc)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u + v - 2 * z * u * v‖ ≤ ‖2 - z * (u + v)‖ := by
  have hz1 : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
  have hz2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdiff := norm_mobius_pair_sq_diff z u v hu hv
  have hnonneg : 0 ≤ ‖2 - z * (u + v)‖ ^ 2 - ‖u + v - 2 * z * u * v‖ ^ 2 := by
    rw [hdiff]; exact mul_nonneg hz2 (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hnonneg)

private lemma norm_two_sub_mul_add_pos {z : ℂ} (hz : z ∈ unitDisc) {β₁ β₂ : ℂ}
    (h1 : ‖β₁‖ ≤ 1) (h2 : ‖β₂‖ ≤ 1) : 2 - z * (β₁ + β₂) ≠ 0 := by
  intro h0
  have hz1 : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
  have hlt : ‖z * (β₁ + β₂)‖ < 2 := by
    rw [norm_mul]
    have hsum : ‖β₁ + β₂‖ ≤ 2 := (norm_add_le β₁ β₂).trans (by linarith)
    calc ‖z‖ * ‖β₁ + β₂‖ ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ < 1 * 2 := mul_lt_mul_of_pos_right hz1 (by norm_num)
      _ = 2 := one_mul 2
  have heq : z * (β₁ + β₂) = 2 := by linear_combination -h0
  rw [heq, Complex.norm_ofNat] at hlt
  exact lt_irrefl 2 hlt

private lemma norm_mobius_pair_ratio_le_one_left {z : ℂ} (hz : z ∈ unitDisc)
    {u β₂ : ℂ} (hu : ‖u‖ = 1) (hβ₂ : ‖β₂‖ ≤ 1) :
    ‖(u + β₂ - 2 * z * u * β₂) / (2 - z * (u + β₂))‖ ≤ 1 := by
  let f : ℂ → ℂ := fun t ↦ (u + t - 2 * z * u * t) / (2 - z * (u + t))
  have hf_diff : DiffContOnCl ℂ f (ball (0 : ℂ) 1) := by
    have hden_nz : ∀ t ∈ closure (ball (0 : ℂ) 1), 2 - z * (u + t) ≠ 0 := fun t ht ↦ by
      rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff] at ht
      exact norm_two_sub_mul_add_pos hz hu.le ht
    have hnum_hol : Differentiable ℂ (fun t : ℂ ↦ u + t - 2 * z * u * t) :=
      ((differentiable_const u).add differentiable_id).sub
        ((differentiable_const (2 * z * u)).mul differentiable_id)
    have hden_hol : Differentiable ℂ (fun t : ℂ ↦ 2 - z * (u + t)) :=
      (differentiable_const 2).sub ((differentiable_const z).mul
        ((differentiable_const u).add differentiable_id))
    have hf_diffOn : DifferentiableOn ℂ f (closure (ball (0 : ℂ) 1)) :=
      hnum_hol.differentiableOn.div hden_hol.differentiableOn hden_nz
    exact ⟨hf_diffOn.mono subset_closure, hf_diffOn.continuousOn⟩
  have hfr : ∀ t ∈ frontier (ball (0 : ℂ) 1), ‖f t‖ ≤ 1 := fun t ht ↦ by
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at ht
    have hden : 2 - z * (u + t) ≠ 0 := norm_two_sub_mul_add_pos hz hu.le ht.le
    dsimp only [f]
    rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
    exact norm_mobius_pair_le_of_norm_eq_one hz hu ht
  have hmem : β₂ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
    exact hβ₂
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf_diff hfr hmem

private lemma norm_mobius_pair_le {z : ℂ} (hz : z ∈ unitDisc)
    {β₁ β₂ : ℂ} (hβ₁ : ‖β₁‖ ≤ 1) (hβ₂ : ‖β₂‖ ≤ 1) :
    ‖β₁ + β₂ - 2 * z * β₁ * β₂‖ ≤ ‖2 - z * (β₁ + β₂)‖ := by
  let f : ℂ → ℂ := fun t ↦ (t + β₂ - 2 * z * t * β₂) / (2 - z * (t + β₂))
  have hf_diff : DiffContOnCl ℂ f (ball (0 : ℂ) 1) := by
    have hden_nz : ∀ t ∈ closure (ball (0 : ℂ) 1), 2 - z * (t + β₂) ≠ 0 := fun t ht ↦ by
      rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff] at ht
      exact norm_two_sub_mul_add_pos hz ht hβ₂
    have hnum_hol : Differentiable ℂ (fun t : ℂ ↦ t + β₂ - 2 * z * t * β₂) :=
      (differentiable_id.add (differentiable_const β₂)).sub
        (((differentiable_const (2 * z)).mul differentiable_id).mul (differentiable_const β₂))
    have hden_hol : Differentiable ℂ (fun t : ℂ ↦ 2 - z * (t + β₂)) :=
      (differentiable_const 2).sub ((differentiable_const z).mul
        (differentiable_id.add (differentiable_const β₂)))
    have hf_diffOn : DifferentiableOn ℂ f (closure (ball (0 : ℂ) 1)) :=
      hnum_hol.differentiableOn.div hden_hol.differentiableOn hden_nz
    exact ⟨hf_diffOn.mono subset_closure, hf_diffOn.continuousOn⟩
  have hfr : ∀ t ∈ frontier (ball (0 : ℂ) 1), ‖f t‖ ≤ 1 := fun t ht ↦ by
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at ht
    exact norm_mobius_pair_ratio_le_one_left hz ht hβ₂
  have hmem : β₁ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
    exact hβ₁
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf_diff hfr hmem
  have hden := norm_two_sub_mul_add_pos hz hβ₁ hβ₂
  dsimp only [f] at hle
  rwa [norm_div, div_le_one (norm_pos_iff.mpr hden)] at hle

/-- **Grace quadratic polarization equivalence for $\Gamma_{E(3;2;1,2)}$**:
$s \in \Gamma_{E(3;2;1,2)}$ if and only if $2 - z s_1 \neq 0$ and
`gamma32PickSlice s z ∈ closedTetrablock` for every $z \in \mathbb{D}$. -/
theorem mem_closedGamma32_iff_tetrablockSlice {s : Fin 5 → ℂ} :
    s ∈ closedGamma32 ↔
      (∀ z ∈ unitDisc, 2 - z * s 1 ≠ 0) ∧
        (∀ z ∈ unitDisc, gamma32PickSlice s z ∈ closedTetrablock) := by
  have hid_main (z₁ z : ℂ) (h2 : 2 - z * s 1 ≠ 0) :
      (1 - (2 * s 0 - z * s 2) / (2 - z * s 1) * z₁ -
          (s 1 - 2 * z * s 3) / (2 - z * s 1) * z +
          (s 2 - 2 * z * s 4) / (2 - z * s 1) * z₁ * z) *
        (2 - z * s 1) =
        2 * ((1 - s 1 * z + s 3 * z ^ 2) - z₁ * (s 0 - s 2 * z + s 4 * z ^ 2)) := by
    field_simp [h2]
    ring
  constructor
  · intro hs
    obtain ⟨hden, _⟩ := mem_closedGamma32_iff_pencil.mp hs
    obtain ⟨_, h2nz⟩ := quad_ne_zero_unitDisc_bounds hden
    refine ⟨h2nz, fun z hz ↦ ?_⟩
    rw [mem_closedTetrablock_iff]
    intro z₁ hz₁ z₃ hz₃ hzero
    let c₀ : ℂ := 1 - s 1 * z + s 3 * z ^ 2 - z₁ * (s 0 - s 2 * z + s 4 * z ^ 2)
    let c₁ : ℂ := s 1 - 2 * s 3 * z - z₁ * (s 2 - 2 * s 4 * z)
    let c₂ : ℂ := s 3 - z₁ * s 4
    let f : ℂ → ℂ := fun w ↦ c₀ - c₁ * w + c₂ * w ^ 2
    have hf_quad : ∀ w : ℂ,
        1 - s 1 * (z + w) + s 3 * (z + w) ^ 2 -
          z₁ * (s 0 - s 2 * (z + w) + s 4 * (z + w) ^ 2) = f w := fun w ↦ by
      dsimp only [f, c₀, c₁, c₂]; ring
    have hpoly_zero : 2 * c₀ - c₁ * (z₃ - z) = 0 := by
      have hlhs : (1 - gamma32PickSlice s z 0 * z₁ - gamma32PickSlice s z 1 * z₃ +
            gamma32PickSlice s z 2 * z₁ * z₃) * (2 - z * s 1) =
          2 * c₀ - c₁ * (z₃ - z) := by
        simp only [gamma32PickSlice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [h2nz z hz]
        dsimp only [c₀, c₁]
        ring
      rw [← hlhs, hzero, zero_mul]
    have hc₀_nz : c₀ ≠ 0 := (mem_closedGamma32_iff.mp hs) z₁ hz₁ z hz
    have hc₁_nz : c₁ ≠ 0 := by
      intro hc1_0
      rw [hc1_0, zero_mul, sub_zero] at hpoly_zero
      have htwo : (2 : ℂ) ≠ 0 := by norm_num
      exact hc₀_nz ((mul_eq_zero.mp hpoly_zero).resolve_left htwo)
    obtain ⟨w₁, w₂, hw_sum, hw_mul⟩ := exists_add_and_mul_eq_complex (c₁ / c₀) (c₂ / c₀)
    have hf_fact : ∀ w : ℂ, f w = c₀ * ((1 - w₁ * w) * (1 - w₂ * w)) := fun w ↦ by
      calc f w = c₀ - c₁ * w + c₂ * w ^ 2 := rfl
        _ = c₀ * (1 - (c₁ / c₀) * w + (c₂ / c₀) * w ^ 2) := by
            field_simp [hc₀_nz]
        _ = c₀ * ((1 - w₁ * w) * (1 - w₂ * w)) := by
            rw [← hw_sum, ← hw_mul]; ring
    have hroot_out (w₀ : ℂ) (hw₀ : w₀ ∈ unitDisc) :
        1 - w₁ * (w₀ - z) ≠ 0 ∧ 1 - w₂ * (w₀ - z) ≠ 0 := by
      have hnz : f (w₀ - z) ≠ 0 := by
        rw [← hf_quad (w₀ - z)]
        simpa [add_sub_cancel] using (mem_closedGamma32_iff.mp hs) z₁ hz₁ w₀ hw₀
      rw [hf_fact] at hnz
      exact mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp hnz).2)
    have hw_disc (r : ℂ) (hr : ∀ w₀ ∈ unitDisc, 1 - r * (w₀ - z) ≠ 0) :
        1 + r * z ≠ 0 ∧ ∀ ζ ∈ unitDisc, 1 - (r / (1 + r * z)) * ζ ≠ 0 := by
      have h0 := hr 0 zero_mem_unitDisc
      have h1rz : 1 + r * z ≠ 0 := by convert h0 using 1; ring
      refine ⟨h1rz, fun ζ hζ hzero ↦ ?_⟩
      apply hr ζ hζ
      have hid : 1 - r * (ζ - z) = (1 + r * z) * (1 - (r / (1 + r * z)) * ζ) := by
        set d : ℂ := 1 + r * z
        field_simp [show d ≠ 0 from h1rz]
        dsimp only [d]; ring
      rw [hid, hzero, mul_zero]
    obtain ⟨h1z, hr₁⟩ := hw_disc w₁ fun w₀ hw₀ ↦ (hroot_out w₀ hw₀).1
    obtain ⟨h2z, hr₂⟩ := hw_disc w₂ fun w₀ hw₀ ↦ (hroot_out w₀ hw₀).2
    let β₁ : ℂ := w₁ / (1 + w₁ * z)
    let β₂ : ℂ := w₂ / (1 + w₂ * z)
    have hβ₁_le : ‖β₁‖ ≤ 1 := norm_le_one_of_one_sub_mul_ne_zero hr₁
    have hβ₂_le : ‖β₂‖ ≤ 1 := norm_le_one_of_one_sub_mul_ne_zero hr₂
    have hw_z₃ : (w₁ + w₂) * (z₃ - z) = 2 := by
      have hid : 2 - (c₁ / c₀) * (z₃ - z) = 0 := by
        calc 2 - (c₁ / c₀) * (z₃ - z) = (2 * c₀ - c₁ * (z₃ - z)) / c₀ := by
              field_simp [hc₀_nz]
          _ = 0 / c₀ := by rw [hpoly_zero]
          _ = 0 := zero_div _
      rw [← hw_sum] at hid
      linear_combination -hid
    have hnum_eq : (β₁ + β₂ - 2 * z * β₁ * β₂) * z₃ = 2 - z * (β₁ + β₂) := by
      set d₁ : ℂ := 1 + w₁ * z
      set d₂ : ℂ := 1 + w₂ * z
      have hd₁ : d₁ ≠ 0 := h1z
      have hd₂ : d₂ ≠ 0 := h2z
      have hβ₁_d : β₁ = w₁ / d₁ := rfl
      have hβ₂_d : β₂ = w₂ / d₂ := rfl
      have hid_sum : β₁ + β₂ - 2 * z * β₁ * β₂ = (w₁ + w₂) / (d₁ * d₂) := by
        rw [hβ₁_d, hβ₂_d]
        field_simp [hd₁, hd₂]
        dsimp only [d₁, d₂]
        ring
      have hid_den : 2 - z * (β₁ + β₂) = (z * (w₁ + w₂) + 2) / (d₁ * d₂) := by
        rw [hβ₁_d, hβ₂_d]
        field_simp [hd₁, hd₂]
        dsimp only [d₁, d₂]
        ring
      have hzw : (w₁ + w₂) * z₃ = z * (w₁ + w₂) + 2 := by linear_combination hw_z₃
      rw [hid_sum, hid_den]
      calc (w₁ + w₂) / (d₁ * d₂) * z₃
          = ((w₁ + w₂) * z₃) / (d₁ * d₂) := by ring
        _ = (z * (w₁ + w₂) + 2) / (d₁ * d₂) := by rw [hzw]
    have hden_pos : 0 < ‖2 - z * (β₁ + β₂)‖ :=
      norm_pos_iff.mpr (norm_two_sub_mul_add_pos hz hβ₁_le hβ₂_le)
    have hle_mob := norm_mobius_pair_le hz hβ₁_le hβ₂_le
    have hlt_z₃ : ‖z₃‖ < 1 := mem_unitDisc_iff.mp hz₃
    have hnorm_eq := congrArg norm hnum_eq
    rw [norm_mul] at hnorm_eq
    have hcontra : ‖2 - z * (β₁ + β₂)‖ < ‖2 - z * (β₁ + β₂)‖ := by
      calc ‖2 - z * (β₁ + β₂)‖ = ‖β₁ + β₂ - 2 * z * β₁ * β₂‖ * ‖z₃‖ := hnorm_eq.symm
        _ ≤ ‖2 - z * (β₁ + β₂)‖ * ‖z₃‖ := mul_le_mul_of_nonneg_right hle_mob (norm_nonneg _)
        _ < ‖2 - z * (β₁ + β₂)‖ * 1 := mul_lt_mul_of_pos_left hlt_z₃ hden_pos
        _ = ‖2 - z * (β₁ + β₂)‖ := mul_one _
    exact lt_irrefl _ hcontra
  · rintro ⟨h2nz, htet⟩
    rw [mem_closedGamma32_iff]
    intro z₁ hz₁ z hz
    have hnz := (mem_closedTetrablock_iff.mp (htet z hz)) z₁ hz₁ z hz
    have hid := hid_main z₁ z (h2nz z hz)
    intro h0
    rw [h0, mul_zero] at hid
    exact mul_ne_zero hnz (h2nz z hz) hid

/-- Coordinate-permutation transfer of the Grace quadratic polarization characterization to the
Section 1 coordinate ordering `closedGamma32Intro`. -/
theorem mem_closedGamma32Intro_iff_tetrablockSlice {x : Fin 5 → ℂ} :
    x ∈ closedGamma32Intro ↔
      let s : Fin 5 → ℂ := ![x 0, x 3, x 1, x 4, x 2]
      (∀ z ∈ unitDisc, 2 - z * s 1 ≠ 0) ∧
        (∀ z ∈ unitDisc, gamma32PickSlice s z ∈ closedTetrablock) := by
  let s : Fin 5 → ℂ := ![x 0, x 3, x 1, x 4, x 2]
  have hs_eq : gamma32PermCLE s = x := by
    ext i
    fin_cases i <;> rfl
  have hmem : x ∈ closedGamma32Intro ↔ s ∈ closedGamma32 := by
    rw [closedGamma32Intro_eq_image]
    constructor
    · rintro ⟨s', hs', hs'x⟩
      have hss' : s' = s := gamma32PermCLE.injective (hs'x.trans hs_eq.symm)
      rwa [← hss']
    · intro hs
      exact ⟨s, hs, hs_eq⟩
  exact hmem.trans mem_closedGamma32_iff_tetrablockSlice

private lemma differentiableOn_gamma32PickSlice {s : ℂ → Fin 5 → ℂ}
    (hs_hol : DifferentiableOn ℂ s unitDisc) (hs_mem : ∀ w ∈ unitDisc, s w ∈ closedGamma32)
    {z : ℂ} (hz : z ∈ unitDisc) :
    DifferentiableOn ℂ (fun w ↦ gamma32PickSlice (s w) z) unitDisc := by
  have hcoord (k : Fin 5) : DifferentiableOn ℂ (fun w ↦ s w k) unitDisc :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 ↦ ℂ) k).differentiableOn.comp
      hs_hol (mapsTo_univ _ _)
  have hden_nz : ∀ w ∈ unitDisc, 2 - z * s w 1 ≠ 0 := fun w hw ↦
    (mem_closedGamma32_iff_tetrablockSlice.mp (hs_mem w hw)).1 z hz
  have hden_hol : DifferentiableOn ℂ (fun w ↦ 2 - z * s w 1) unitDisc :=
    (differentiableOn_const 2).sub ((differentiableOn_const z).mul (hcoord 1))
  rw [differentiableOn_pi]; intro i; fin_cases i
  · exact (((differentiableOn_const 2).mul (hcoord 0)).sub
      ((differentiableOn_const z).mul (hcoord 2))).div hden_hol hden_nz
  · exact ((hcoord 1).sub ((differentiableOn_const (2 * z)).mul (hcoord 3))).div hden_hol hden_nz
  · exact ((hcoord 2).sub ((differentiableOn_const (2 * z)).mul (hcoord 4))).div hden_hol hden_nz

private lemma lftValue2_gamma32PickSlice_eq {s : Fin 5 → ℂ} {F : Matrix (Fin 2) (Fin 2) ℂ}
    {z : ℂ} (hF : tetrablockMap F = gamma32PickSlice s z) (h2s : 2 - z * s 1 ≠ 0)
    (hden : lftDenominator2 F z ≠ 0) :
    lftValue2 F z = gamma32Pencil s z := by
  set d : ℂ := 2 - z * s 1
  have hF00 : F 0 0 = (2 * s 0 - z * s 2) / d := congrFun hF 0
  have hF11 : F 1 1 = (s 1 - 2 * z * s 3) / d := congrFun hF 1
  have hFdet : F 0 0 * F 1 1 - F 0 1 * F 1 0 = (s 2 - 2 * z * s 4) / d := by
    simpa [tetrablockMap, gamma32PickSlice, Matrix.det_fin_two] using congrFun hF 2
  have hFprod : F 0 1 * F 1 0 = F 0 0 * F 1 1 - (s 2 - 2 * z * s 4) / d := by
    linear_combination -hFdet
  set q : ℂ := 1 - s 1 * z + s 3 * z ^ 2
  have hF11_den : 1 - F 1 1 * z = (2 * q) / d := by
    rw [hF11]
    field_simp [h2s]
    dsimp only [q, d]
    ring
  have hq_nz : q ≠ 0 := by
    intro hq0
    apply hden
    change 1 - F 1 1 * z = 0
    rw [hF11_den, hq0, mul_zero, zero_div]
  dsimp only [lftValue2, gamma32Pencil]
  rw [show lftDenominator2 F z = (2 * q) / d from hF11_den]
  calc F 0 0 + F 0 1 * z * ((2 * q) / d)⁻¹ * F 1 0
      = F 0 0 + (F 0 1 * F 1 0) * z * ((2 * q) / d)⁻¹ := by ring
    _ = (2 * s 0 - z * s 2) / d +
          ((2 * s 0 - z * s 2) / d * ((s 1 - 2 * z * s 3) / d) - (s 2 - 2 * z * s 4) / d) *
            z * ((2 * q) / d)⁻¹ := by rw [hFprod, hF00, hF11]
    _ = (s 0 - s 2 * z + s 4 * z ^ 2) / q := by
        have h2q : 2 * q ≠ 0 := mul_ne_zero (by norm_num) hq_nz
        field_simp [h2s, h2q]
        dsimp only [q, d]
        ring

/-! ### 2. Theorem 5.3: Schur Realization & Defect Identity on $\Gamma_{E(3;2;1,2)}$ -/

/-- **Theorem 5.3 (`\label{nevalina1}`, realization part, sharp form)**:
For any holomorphic map $s : \mathbb{D} \to \Gamma_{E(3;2;1,2)}$ and every $z \in \mathbb{D}$, there
exists a unique (on $\mathbb{D}$) $F^{(z)} \in \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$
satisfying `IsCanonicalTetrablockRealization (fun w ↦ gamma32PickSlice (s w) z) F`, i.e.,
$F^{(z)}_{00}(\lambda) = \frac{2 s_0(\lambda) - z s_2(\lambda)}{2 - z s_1(\lambda)}$,
$F^{(z)}_{11}(\lambda) = \frac{s_1(\lambda) - 2 z s_3(\lambda)}{2 - z s_1(\lambda)}$,
$\det F^{(z)}(\lambda) = \frac{s_2(\lambda) - 2 z s_4(\lambda)}{2 - z s_1(\lambda)}$
(fixing the source typo $1 - x_2(\lambda) z$ at `Rich_Structure-2.tex` line 1425 to
$2 - z x_2(\lambda)$), per-$z$ boundary-modulus balance $\|F^{(z),*}_{01}\| = \|F^{(z),*}_{10}\|$
a.e. on $\mathbb{T}$, $F^{(z)}_{10} \equiv 0$ or outer, and $F^{(z)}_{10}(0) \ge 0$. -/
theorem gamma32_schur_realization {s : ℂ → Fin 5 → ℂ}
    (hs_hol : DifferentiableOn ℂ s unitDisc) (hs_mem : ∀ w ∈ unitDisc, s w ∈ closedGamma32)
    {z : ℂ} (hz : z ∈ unitDisc) :
    (∃ F : MatricialSchur 2,
      IsCanonicalTetrablockRealization (fun w ↦ gamma32PickSlice (s w) z) F) ∧
      ∀ F₁ F₂ : MatricialSchur 2,
        IsCanonicalTetrablockRealization (fun w ↦ gamma32PickSlice (s w) z) F₁ →
        IsCanonicalTetrablockRealization (fun w ↦ gamma32PickSlice (s w) z) F₂ →
        Set.EqOn F₁ F₂ unitDisc :=
  exists_unique_tetrablock_schur_realization (differentiableOn_gamma32PickSlice hs_hol hs_mem hz)
    fun w hw ↦ (mem_closedGamma32_iff_tetrablockSlice.mp (hs_mem w hw)).2 z hz

/-- **Theorem 5.3 (`\label{nevalina1}`, defect identity)**:
For $s \in \mathcal{O}(\mathbb{D}, \Gamma_{E(3;2;1,2)})$ and any family $F^{(z)} \in
\mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$ realizing `gamma32PickSlice (s ·) z`, the exact
two-point defect identity for $\Psi_{(3)}(s(\lambda), z) =
\frac{s_0(\lambda) - s_2(\lambda) z + s_4(\lambda) z^2}{1 - s_1(\lambda) z + s_3(\lambda) z^2}$
holds for all $\lambda, \mu, z, w \in \mathbb{D}$ (matching line 1428 with the source's stray
`w₁` corrected to `w`). -/
theorem gamma32_psi_defect_identity {s : ℂ → Fin 5 → ℂ}
    (hs_mem : ∀ u ∈ unitDisc, s u ∈ closedGamma32)
    {F : ℂ → MatricialSchur 2}
    (hF : ∀ z ∈ unitDisc, ∀ u ∈ unitDisc, tetrablockMap (F z u) = gamma32PickSlice (s u) z)
    {lam mu z w : ℂ} (hlam : lam ∈ unitDisc) (hmu : mu ∈ unitDisc)
    (hz : z ∈ unitDisc) (hw : w ∈ unitDisc) :
    1 - starRingEnd ℂ (gamma32Pencil (s mu) w) * gamma32Pencil (s lam) z =
      (1 - starRingEnd ℂ w * z) * starRingEnd ℂ (lftGamma2 (F w mu) w) *
          lftGamma2 (F z lam) z +
        dotProduct (star (lftEta2 (F w mu) w))
          ((1 - (F w mu)ᴴ * F z lam) *ᵥ lftEta2 (F z lam) z) := by
  have h2_lam : 2 - z * s lam 1 ≠ 0 :=
    (mem_closedGamma32_iff_tetrablockSlice.mp (hs_mem lam hlam)).1 z hz
  have h2_mu : 2 - w * s mu 1 ≠ 0 :=
    (mem_closedGamma32_iff_tetrablockSlice.mp (hs_mem mu hmu)).1 w hw
  have hden_lam : lftDenominator2 (F z lam) z ≠ 0 :=
    lftDenominator2_ne_zero_of_norm_le_one ((F z).norm_le_one hlam) hz
  have hden_mu : lftDenominator2 (F w mu) w ≠ 0 :=
    lftDenominator2_ne_zero_of_norm_le_one ((F w).norm_le_one hmu) hw
  rw [← lftValue2_gamma32PickSlice_eq (hF z hz lam hlam) h2_lam hden_lam,
    ← lftValue2_gamma32PickSlice_eq (hF w hw mu hmu) h2_mu hden_mu]
  exact lftDefectIdentity2 (F z lam) (F w mu) hden_lam hden_mu

/-- **Counterexample to the Theorem 5.3 determinant denominator typo (`Rich_Structure-2.tex`
line 1425)**: the source formula writes $\det \mathcal{F}^{(z)}(\lambda) =
\frac{x_3(\lambda) - 2 z x_5(\lambda)}{1 - x_2(\lambda) z}$ instead of denominator
$2 - x_2(\lambda) z$. On the constant map $s(\lambda) \equiv \pi_{3,2}(\tfrac{1}{2} I_3) =
(1/2, 1, 1/2, 1/4, 1/8) \in G_{E(3;2;1,2)}$ and $z = 4/5 \in \mathbb{D}$, the written formula
equals $3/2$ (modulus $> 1$), impossible for the determinant of a $2 \times 2$ contraction. -/
theorem counterexample_thm53_det_denom_typo :
    ∃ (s : ℂ → Fin 5 → ℂ) (z : ℂ),
      DifferentiableOn ℂ s unitDisc ∧
      (∀ w ∈ unitDisc, s w ∈ openGamma32) ∧
      z ∈ unitDisc ∧
      1 < ‖(s 0 2 - 2 * z * s 0 4) / (1 - s 0 1 * z)‖ := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let s₀ : Fin 5 → ℂ := gamma32Map A
  have hs₀_open : s₀ ∈ openGamma32 := by
    refine ⟨A, ?_, rfl⟩
    have hA_norm : ‖A‖ ≤ (1 / 2 : ℝ) := by
      have hdiag : A = Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ), (1 / 2 : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A]
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      fin_cases i <;> simp
    exact (structuredSingularValue_le_opNorm blockDiagSubspace12 A).trans_lt
      (hA_norm.trans_lt (by norm_num))
  have hs₀_vals : s₀ = ![(1 / 2 : ℂ), 1, (1 / 2 : ℂ), (1 / 4 : ℂ), (1 / 8 : ℂ)] := by
    ext k
    fin_cases k
    · simp [s₀, gamma32Map, A]
    · simp [s₀, gamma32Map, A]; norm_num
    · simp [s₀, gamma32Map, A]; norm_num
    · simp [s₀, gamma32Map, A]; norm_num
    · simp [s₀, gamma32Map, A]; norm_num
  refine ⟨fun _ ↦ s₀, (4 / 5 : ℂ), differentiableOn_const _, fun _ _ ↦ hs₀_open,
    by simp; norm_num, ?_⟩
  rw [hs₀_vals]
  have hval : ((1 / 2 : ℂ) - 2 * (4 / 5 : ℂ) * (1 / 8 : ℂ)) / (1 - 1 * (4 / 5 : ℂ)) =
      ((3 / 2 : ℝ) : ℂ) := by
    norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  norm_num

/-! ### 3. Theorem 5.4: Nevanlinna–Pick Reduction for $\Gamma_{E(3;2;1,2)}$ -/

/-- **Theorem 5.4, `(1) → (2)` (unconditional forward direction, repaired slice)**:
if $s : \mathbb{D} \to \Gamma_{E(3;2;1,2)}$ is holomorphic and interpolates $s(\lambda_j) = s_j$,
then for every $z \in \mathbb{D}$ there exist $\tilde{b}_j^{(z)}, \tilde{c}_j^{(z)}$ solving the
$2 \times 2$ matricial Nevanlinna–Pick problem for `gamma32PickSlice (ss j) z`. -/
theorem gamma32_nevanlinnaPick_forward {n : ℕ} {pts : Fin n → ℂ}
    (hpts : ∀ j, pts j ∈ unitDisc) {ss : Fin n → Fin 5 → ℂ}
    (hs : ∃ s : ℂ → Fin 5 → ℂ,
      DifferentiableOn ℂ s unitDisc ∧
      (∀ w ∈ unitDisc, s w ∈ closedGamma32) ∧
      (∀ j, s (pts j) = ss j)) :
    ∀ z ∈ unitDisc, ∃ b c : Fin n → ℂ,
      (∀ j, b j * c j =
        gamma32PickSlice (ss j) z 0 * gamma32PickSlice (ss j) z 1 -
          gamma32PickSlice (ss j) z 2) ∧
      ∃ F : MatricialSchur 2,
        ∀ j, F (pts j) =
          !![gamma32PickSlice (ss j) z 0, b j; c j, gamma32PickSlice (ss j) z 1] := by
  obtain ⟨s, hs_hol, hs_mem, hs_interp⟩ := hs
  intro z hz
  let y : ℂ → Fin 3 → ℂ := fun w ↦ gamma32PickSlice (s w) z
  exact (tetrablock_nevanlinnaPick_iff hpts).mp
    ⟨y, differentiableOn_gamma32PickSlice hs_hol hs_mem hz,
      fun w hw ↦ (mem_closedGamma32_iff_tetrablockSlice.mp (hs_mem w hw)).2 z hz,
      fun j ↦ by dsimp only [y]; rw [hs_interp j]⟩

/-- **Counterexample to the Theorem 5.4 $p_{2j}^{(z)}$ typo (`Rich_Structure-2.tex` line 1440)**:
line 1440 prints $p_{2j}^{(z)} = \frac{x_{2j} - 2 z x_{3j}}{2 - z x_{2j}}$ (`x_{3j}` instead of
`x_{4j}`, i.e., `s 2` instead of `s 3`). Already for $n = 1$ at node $\lambda_1 = 0 \in \mathbb{D}$,
with $s_1 = \pi_{3,2}(\tfrac{3}{4} I_3) = (3/4, 3/2, 9/8, 9/16, 27/64) \in G_{E(3;2;1,2)}$ and
$z = -3/4 \in \mathbb{D}$, the typo yields $p_{2,1}^{(z)} = 51/50$ with $|p_{2,1}^{(z)}| > 1$, so no
$2 \times 2$ Schur function can have $(1, 1)$-entry $p_{2,1}^{(z)}$ at $\lambda_1$. -/
theorem counterexample_thm54_p2_typo :
    ∃ (pts : Fin 1 → ℂ) (ss : Fin 1 → Fin 5 → ℂ) (z : ℂ),
      (∀ j, pts j ∈ unitDisc) ∧
      (∀ j, ss j ∈ openGamma32) ∧
      z ∈ unitDisc ∧
      1 < ‖(ss 0 1 - 2 * z * ss 0 2) / (2 - z * ss 0 1)‖ := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := (3 / 4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let s₀ : Fin 5 → ℂ := gamma32Map A
  have hs₀_open : s₀ ∈ openGamma32 := by
    refine ⟨A, ?_, rfl⟩
    have hA_norm : ‖A‖ ≤ (3 / 4 : ℝ) := by
      have hdiag : A = Matrix.diagonal ![(3 / 4 : ℂ), (3 / 4 : ℂ), (3 / 4 : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A]
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      fin_cases i <;> simp
    exact (structuredSingularValue_le_opNorm blockDiagSubspace12 A).trans_lt
      (hA_norm.trans_lt (by norm_num))
  have hs₀_vals : s₀ = ![(3 / 4 : ℂ), (3 / 2 : ℂ), (9 / 8 : ℂ), (9 / 16 : ℂ), (27 / 64 : ℂ)] := by
    ext k
    fin_cases k
    · simp [s₀, gamma32Map, A]
    · simp [s₀, gamma32Map, A]; norm_num
    · simp [s₀, gamma32Map, A]; norm_num
    · simp [s₀, gamma32Map, A]; norm_num
    · simp [s₀, gamma32Map, A]; norm_num
  refine ⟨![0], ![s₀], (-3 / 4 : ℂ), fun j ↦ by fin_cases j; exact zero_mem_unitDisc,
    fun j ↦ by fin_cases j; exact hs₀_open, by simp; norm_num, ?_⟩
  simp only [Matrix.cons_val_zero]
  rw [hs₀_vals]
  have hval : ((3 / 2 : ℂ) - 2 * (-3 / 4 : ℂ) * (9 / 8 : ℂ)) / (2 - (-3 / 4 : ℂ) * (3 / 2 : ℂ)) =
      ((51 / 50 : ℝ) : ℂ) := by
    norm_num
  simp only [Matrix.cons_val_one, Matrix.cons_val]
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- **Counterexample to the unguarded `(2) → (1)` converse of Theorem 5.4**:
for $n = 2$ distinct nodes $\lambda_1 = 0, \lambda_2 = 1/2 \in \mathbb{D}$ and values
$\tilde{x}_1 = (0, 0, -1/2, 0, 0), \tilde{x}_2 = (13/50, 0, -1/2, 0, 0) \in G_{E(3;2;1,2)}$,
the repaired $2 \times 2$ Pick conditions `(2)` hold for every $z \in \mathbb{D}$ via explicit
$2 \times 2$ Schur interpolants, yet no holomorphic $s : \mathbb{D} \to \Gamma_{E(3;2;1,2)}$
can satisfy $s(0) = \tilde{x}_1$ and $s(1/2) = \tilde{x}_2$ because $g(\lambda) :=
\Psi_{(3)}(s(\lambda), \lambda)$ maps $\mathbb{D} \to \overline{\mathbb{D}}$ with $g(0) = 0$
and $g(1/2) = 51/100 > 1/2$, contradicting the Schwarz lemma. -/
theorem counterexample_thm54_reverse_unguarded :
    ∃ (pts : Fin 2 → ℂ) (ss : Fin 2 → Fin 5 → ℂ),
      (∀ j, pts j ∈ unitDisc) ∧
      pts 0 ≠ pts 1 ∧
      (∀ j, ss j ∈ openGamma32) ∧
      (∀ z ∈ unitDisc, ∃ b c : Fin 2 → ℂ,
        (∀ j, b j * c j =
          gamma32PickSlice (ss j) z 0 * gamma32PickSlice (ss j) z 1 -
            gamma32PickSlice (ss j) z 2) ∧
        ∃ F : MatricialSchur 2,
          ∀ j, F (pts j) =
            !![gamma32PickSlice (ss j) z 0, b j; c j, gamma32PickSlice (ss j) z 1]) ∧
      ¬ (∃ s : ℂ → Fin 5 → ℂ,
        DifferentiableOn ℂ s unitDisc ∧
        (∀ w ∈ unitDisc, s w ∈ closedGamma32) ∧
        (∀ j, s (pts j) = ss j)) := by
  let pts : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
  let s₁ : Fin 5 → ℂ := ![0, 0, -(1 / 2 : ℂ), 0, 0]
  let s₂ : Fin 5 → ℂ := ![(13 / 50 : ℂ), 0, -(1 / 2 : ℂ), 0, 0]
  let ss : Fin 2 → Fin 5 → ℂ := ![s₁, s₂]
  have hpts : ∀ j, pts j ∈ unitDisc := fun j ↦ by
    fin_cases j <;> simp [pts]; norm_num
  have hdiff : pts 0 ≠ pts 1 := by simp [pts]
  let A₀ : Matrix (Fin 3) (Fin 3) ℂ := !![0, (3 / 4 : ℂ), 0; (2 / 3 : ℂ), 0, 0; 0, 0, 0]
  let A₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(13 / 50 : ℂ), (3 / 4 : ℂ), 0; (2 / 3 : ℂ), 0, 0; 0, 0, 0]
  have hs₁_map : gamma32Map A₀ = s₁ := by
    ext k; fin_cases k <;> simp [s₁, gamma32Map, A₀, Matrix.det_fin_three]; norm_num
  have hs₂_map : gamma32Map A₁ = s₂ := by
    ext k; fin_cases k <;> simp [s₂, gamma32Map, A₁, Matrix.det_fin_three]; norm_num
  have hop1 : s₁ ∈ openGamma32 := by
    refine ⟨A₀, ?_, hs₁_map.symm⟩
    rw [structuredSingularValue_lt_one_iff]
    intro X hXE hXle
    obtain ⟨z₁, z, rfl⟩ := mem_blockDiagSubspace12_iff.mp hXE
    rw [opNorm_diagonal_block12, max_le_iff] at hXle
    rw [det_one_sub_mul_blockDiag12, hs₁_map]
    simp only [s₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, sub_zero,
      add_zero]
    intro h0
    have h1 : (1 : ℂ) = (1 / 2 : ℂ) * z * z₁ := by
      linear_combination h0
    have hnorm : (1 : ℝ) = ‖(1 / 2 : ℂ) * z * z₁‖ :=
      norm_one.symm.trans (congrArg norm h1)
    have hlt : ‖(1 / 2 : ℂ) * z * z₁‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
      calc (1 / 2 : ℝ) * ‖z‖ * ‖z₁‖ ≤ (1 / 2 : ℝ) * 1 * 1 := by
            gcongr
            · exact hXle.2
            · exact hXle.1
        _ = 1 / 2 := by ring
    linarith
  have hop2 : s₂ ∈ openGamma32 := by
    refine ⟨A₁, ?_, hs₂_map.symm⟩
    rw [structuredSingularValue_lt_one_iff]
    intro X hXE hXle
    obtain ⟨z₁, z, rfl⟩ := mem_blockDiagSubspace12_iff.mp hXE
    rw [opNorm_diagonal_block12, max_le_iff] at hXle
    rw [det_one_sub_mul_blockDiag12, hs₂_map]
    simp only [s₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, sub_zero,
      add_zero]
    intro h0
    have h1 : (1 : ℂ) = (13 / 50 : ℂ) * z₁ + (1 / 2 : ℂ) * z * z₁ := by
      linear_combination h0
    have hle : (1 : ℝ) ≤ 19 / 25 := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖(13 / 50 : ℂ) * z₁ + (1 / 2 : ℂ) * z * z₁‖ := congrArg norm h1
        _ ≤ ‖(13 / 50 : ℂ) * z₁‖ + ‖(1 / 2 : ℂ) * z * z₁‖ := norm_add_le _ _
        _ ≤ 13 / 50 + 1 / 2 := by
            have h13 : ‖(13 / 50 : ℂ) * z₁‖ ≤ 13 / 50 := by
              have hq : ‖(13 / 50 : ℂ)‖ = 13 / 50 := by norm_num
              rw [norm_mul, hq]
              exact mul_le_of_le_one_right (by norm_num) hXle.1
            have h12 : ‖(1 / 2 : ℂ) * z * z₁‖ ≤ 1 / 2 := by
              rw [norm_mul, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
              calc (1 / 2 : ℝ) * ‖z‖ * ‖z₁‖ ≤ (1 / 2 : ℝ) * 1 * 1 := by
                    gcongr
                    · exact hXle.2
                    · exact hXle.1
                _ = 1 / 2 := by ring
            linarith
        _ = 19 / 25 := by norm_num
    norm_num at hle
  have hss_open : ∀ j, ss j ∈ openGamma32 := fun j ↦ by
    fin_cases j
    · exact hop1
    · exact hop2
  have hpick : ∀ z ∈ unitDisc, ∃ b c : Fin 2 → ℂ,
      (∀ j, b j * c j =
        gamma32PickSlice (ss j) z 0 * gamma32PickSlice (ss j) z 1 -
          gamma32PickSlice (ss j) z 2) ∧
      ∃ F : MatricialSchur 2,
        ∀ j, F (pts j) =
          !![gamma32PickSlice (ss j) z 0, b j; c j, gamma32PickSlice (ss j) z 1] := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
    let u : ℂ := z / 3
    let v : ℂ := 26 / 75 + z / 3
    have hu_lt : ‖u‖ < 1 / 3 := by
      dsimp only [u]; rw [norm_div, Complex.norm_ofNat]; linarith
    have hv_lt : ‖v‖ < 51 / 75 := by
      dsimp only [v]
      calc ‖(26 / 75 : ℂ) + z / 3‖ ≤ ‖(26 / 75 : ℂ)‖ + ‖z / 3‖ := norm_add_le _ _
        _ < 26 / 75 + 1 / 3 := by
            have hc : ‖(26 / 75 : ℂ)‖ = 26 / 75 := by norm_num
            linarith
        _ = 51 / 75 := by norm_num
    have hden_lb : (58 / 75 : ℝ) < ‖1 - starRingEnd ℂ u * v‖ := by
      have hmul : ‖starRingEnd ℂ u * v‖ < 17 / 75 := by
        rw [norm_mul, Complex.norm_conj]
        calc ‖u‖ * ‖v‖ < (1 / 3) * (51 / 75) :=
              mul_lt_mul' hu_lt.le hv_lt (norm_nonneg _) (by norm_num)
          _ = 17 / 75 := by norm_num
      have hsub := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ u * v)
      rw [norm_one] at hsub
      linarith
    have hden_ne : 1 - starRingEnd ℂ u * v ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith)
    let α : ℂ := (v - u) / (1 - starRingEnd ℂ u * v)
    have hα_lt : ‖α‖ < 1 / 2 := by
      dsimp only [α]
      rw [norm_div, div_lt_iff₀ (by linarith)]
      have hnum : ‖v - u‖ = 26 / 75 := by
        have : v - u = (26 / 75 : ℂ) := by dsimp [u, v]; ring
        rw [this]; norm_num
      rw [hnum]
      linarith
    let β : ℂ := 2 * α
    have hβ_lt : ‖β‖ < 1 := by
      dsimp only [β]
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    let h : ℂ → ℂ := fun w ↦ (u + β * w) / (1 + starRingEnd ℂ u * β * w)
    have hmob_den : ∀ w ∈ unitDisc, 1 + starRingEnd ℂ u * β * w ≠ 0 := fun w hw ↦ by
      have hw1 : ‖w‖ < 1 := mem_unitDisc_iff.mp hw
      have hlt : ‖starRingEnd ℂ u * β * w‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        calc ‖u‖ * ‖β‖ * ‖w‖ ≤ (1 / 3) * 1 * 1 := by gcongr
          _ < 1 := by norm_num
      intro h0
      have h1 : (1 : ℂ) = -(starRingEnd ℂ u * β * w) := eq_neg_of_add_eq_zero_left h0
      have hnorm : ‖(1 : ℂ)‖ = ‖-(starRingEnd ℂ u * β * w)‖ := congrArg norm h1
      rw [norm_one, norm_neg] at hnorm
      linarith
    have hh_diff : DifferentiableOn ℂ h unitDisc :=
      ((differentiableOn_const u).add ((differentiableOn_const β).mul differentiableOn_id)).div
        ((differentiableOn_const 1).add (((differentiableOn_const (starRingEnd ℂ u * β)).mul
          differentiableOn_id).congr fun w _ ↦ by dsimp))
        hmob_den
    have hh_norm : ∀ w ∈ unitDisc, ‖h w‖ ≤ 1 := fun w hw ↦ by
      have hw1 : ‖w‖ < 1 := mem_unitDisc_iff.mp hw
      have hbw_lt : ‖β * w‖ < 1 := by
        rw [norm_mul]
        calc ‖β‖ * ‖w‖ ≤ 1 * ‖w‖ := by gcongr
          _ = ‖w‖ := one_mul _
          _ < 1 := hw1
      have hsq : ‖1 + starRingEnd ℂ u * (β * w)‖ ^ 2 - ‖u + β * w‖ ^ 2 =
          (1 - ‖u‖ ^ 2) * (1 - ‖β * w‖ ^ 2) := by
        have hre : ∀ a : ℂ, ‖a‖ ^ 2 = (a * starRingEnd ℂ a).re := fun a ↦ by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hre, hre, hre, hre]
        have hcalc : (1 + starRingEnd ℂ u * (β * w)) *
              starRingEnd ℂ (1 + starRingEnd ℂ u * (β * w)) -
            (u + β * w) * starRingEnd ℂ (u + β * w) =
            (1 - u * starRingEnd ℂ u) * (1 - (β * w) * starRingEnd ℂ (β * w)) := by
          simp only [map_add, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        rw [← Complex.sub_re, hcalc]
        have hu_im : (1 - u * starRingEnd ℂ u).im = 0 := by
          rw [Complex.mul_conj', Complex.sub_im, Complex.one_im, ← Complex.ofReal_pow,
            Complex.ofReal_im, sub_zero]
        have hbw_im : (1 - (β * w) * starRingEnd ℂ (β * w)).im = 0 := by
          rw [Complex.mul_conj', Complex.sub_im, Complex.one_im, ← Complex.ofReal_pow,
            Complex.ofReal_im, sub_zero]
        rw [Complex.mul_re, hu_im, hbw_im, mul_zero, sub_zero, Complex.mul_conj',
          Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow]
        simp [Complex.sub_re]
      have hpos_rhs : 0 ≤ (1 - ‖u‖ ^ 2) * (1 - ‖β * w‖ ^ 2) := by
        refine mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr ?_)
        · exact (sq_le_one_iff₀ (norm_nonneg _)).mpr (by linarith)
        · exact (sq_le_one_iff₀ (norm_nonneg _)).mpr hbw_lt.le
      have hle_num_den : ‖u + β * w‖ ≤ ‖1 + starRingEnd ℂ u * β * w‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have hnorm_eq : ‖1 + starRingEnd ℂ u * β * w‖ = ‖1 + starRingEnd ℂ u * (β * w)‖ := by
          ring_nf
        rw [hnorm_eq]
        linarith
      dsimp only [h]
      rw [norm_div]
      exact div_le_one_of_le₀ hle_num_den (norm_nonneg _)
    let Fmat : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦
      Matrix.of ![![(3 / 4 : ℂ) * h w, (1 / 2 : ℂ)], ![(1 / 2 : ℂ), 0]]
    let F : MatricialSchur 2 :=
      { toFun := Fmat
        differentiableOn' := by
          change DifferentiableOn ℂ (fun (w : ℂ) (i j : Fin 2) ↦ Fmat w i j) unitDisc
          rw [differentiableOn_pi]; intro i; rw [differentiableOn_pi]; intro j
          fin_cases i <;> fin_cases j
          · exact ((differentiableOn_const (3 / 4 : ℂ)).mul hh_diff).congr fun w _ ↦ rfl
          · exact differentiableOn_const _
          · exact differentiableOn_const _
          · exact differentiableOn_const _
        norm_le_one' := fun w hw ↦ by
          rw [Matrix.cstar_norm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun vec ↦ ?_
          rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Fmat, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
          have htri : ‖(3 / 4 : ℂ) * h w * vec.ofLp 0 + (1 / 2 : ℂ) * vec.ofLp 1‖ ≤
              (3 / 4 : ℝ) * ‖vec.ofLp 0‖ + (1 / 2 : ℝ) * ‖vec.ofLp 1‖ := by
            refine (norm_add_le _ _).trans ?_
            have h0 : ‖(3 / 4 : ℂ) * h w * vec.ofLp 0‖ ≤ (3 / 4 : ℝ) * ‖vec.ofLp 0‖ := by
              rw [norm_mul, norm_mul]
              have h34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
              rw [h34]
              exact mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right (by norm_num) (hh_norm w hw)) (norm_nonneg _)
            have h1 : ‖(1 / 2 : ℂ) * vec.ofLp 1‖ = (1 / 2 : ℝ) * ‖vec.ofLp 1‖ := by
              rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
            linarith
          have hsq1 : ‖(3 / 4 : ℂ) * h w * vec.ofLp 0 + (1 / 2 : ℂ) * vec.ofLp 1‖ ^ 2 ≤
              ((3 / 4 : ℝ) * ‖vec.ofLp 0‖ + (1 / 2 : ℝ) * ‖vec.ofLp 1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          have hsq2 : ‖(1 / 2 : ℂ) * vec.ofLp 0‖ ^ 2 = (1 / 4 : ℝ) * ‖vec.ofLp 0‖ ^ 2 := by
            rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]; ring
          have hcross : (3 / 4 : ℝ) * ‖vec.ofLp 0‖ * ‖vec.ofLp 1‖ ≤
              (3 / 16 : ℝ) * ‖vec.ofLp 0‖ ^ 2 + (3 / 4 : ℝ) * ‖vec.ofLp 1‖ ^ 2 := by
            nlinarith [sq_nonneg (‖vec.ofLp 0‖ / 2 - ‖vec.ofLp 1‖)]
          have hquad : ((3 / 4 : ℝ) * ‖vec.ofLp 0‖ + (1 / 2 : ℝ) * ‖vec.ofLp 1‖) ^ 2 +
              (1 / 4 : ℝ) * ‖vec.ofLp 0‖ ^ 2 ≤ ‖vec.ofLp 0‖ ^ 2 + ‖vec.ofLp 1‖ ^ 2 := by
            nlinarith [sq_nonneg ‖vec.ofLp 0‖, sq_nonneg ‖vec.ofLp 1‖, hcross]
          linarith }
    have hs₀_slice : gamma32PickSlice (ss 0) z = ![z / 4, 0, -(1 / 4 : ℂ)] := by
      ext k; fin_cases k <;> simp [ss, s₁, gamma32PickSlice] <;> ring
    have hs₁_slice : gamma32PickSlice (ss 1) z = ![(13 / 50 : ℂ) + z / 4, 0, -(1 / 4 : ℂ)] := by
      ext k; fin_cases k <;> simp [ss, s₂, gamma32PickSlice] <;> ring
    have hh0 : (3 / 4 : ℂ) * h (pts 0) = gamma32PickSlice (ss 0) z 0 := by
      simp [h, pts, u, hs₀_slice]
    have hh1 : (3 / 4 : ℂ) * h (pts 1) = gamma32PickSlice (ss 1) z 0 := by
      have hh_half : h (pts 1) = v := by
        have hpt1 : pts 1 = (1 / 2 : ℂ) := rfl
        have hβ2 : β * (1 / 2 : ℂ) = α := by dsimp [β]; ring
        have hnum : u + β * (1 / 2 : ℂ) = (u + α) := by rw [hβ2]
        have hden_p : 1 + starRingEnd ℂ u * β * (1 / 2 : ℂ) = 1 + starRingEnd ℂ u * α := by
          rw [mul_assoc, hβ2]
        dsimp only [h]
        rw [hpt1, hnum, hden_p]
        have hu_norm_ne : (1 : ℂ) - starRingEnd ℂ u * u ≠ 0 := by
          have hlt : ‖starRingEnd ℂ u * u‖ < 1 := by
            rw [norm_mul, Complex.norm_conj]
            calc ‖u‖ * ‖u‖ ≤ (1 / 3) * (1 / 3) := by gcongr
              _ < 1 := by norm_num
          intro h0
          have h1 : (1 : ℂ) = starRingEnd ℂ u * u := eq_of_sub_eq_zero h0
          have hnorm : ‖(1 : ℂ)‖ = ‖starRingEnd ℂ u * u‖ := congrArg norm h1
          rw [norm_one] at hnorm
          linarith
        have hden_mob : 1 + starRingEnd ℂ u * α ≠ 0 := by
          have hlt : ‖starRingEnd ℂ u * α‖ < 1 := by
            rw [norm_mul, Complex.norm_conj]
            calc ‖u‖ * ‖α‖ ≤ (1 / 3) * (1 / 2) := by gcongr
              _ < 1 := by norm_num
          intro h0
          have h1 : (1 : ℂ) = -(starRingEnd ℂ u * α) := eq_neg_of_add_eq_zero_left h0
          have hnorm : ‖(1 : ℂ)‖ = ‖-(starRingEnd ℂ u * α)‖ := congrArg norm h1
          rw [norm_one, norm_neg] at hnorm
          linarith
        have hden_ne' : 1 - v * starRingEnd ℂ u ≠ 0 := by rwa [mul_comm v]
        have hu_norm_ne' : 1 - u * starRingEnd ℂ u ≠ 0 := by rwa [mul_comm u]
        have hnum_eq : u + α = (v * (1 - starRingEnd ℂ u * u)) / (1 - starRingEnd ℂ u * v) := by
          dsimp only [α]
          field_simp [hden_ne, hden_ne']
          ring
        have hden_eq : 1 + starRingEnd ℂ u * α =
            (1 - starRingEnd ℂ u * u) / (1 - starRingEnd ℂ u * v) := by
          dsimp only [α]
          field_simp [hden_ne, hden_ne']
          ring
        rw [hnum_eq, hden_eq]
        field_simp [hden_ne, hden_ne', hu_norm_ne, hu_norm_ne']
      rw [hh_half, hs₁_slice]
      dsimp only [v]
      simp only [Matrix.cons_val_zero]
      ring
    refine ⟨![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![(1 / 2 : ℂ), (1 / 2 : ℂ)], fun j ↦ ?_, F, fun j ↦ ?_⟩
    · fin_cases j
      · change (1 / 2 : ℂ) * (1 / 2 : ℂ) = gamma32PickSlice (ss 0) z 0 *
            gamma32PickSlice (ss 0) z 1 - gamma32PickSlice (ss 0) z 2
        rw [hs₀_slice]; norm_num
      · change (1 / 2 : ℂ) * (1 / 2 : ℂ) = gamma32PickSlice (ss 1) z 0 *
            gamma32PickSlice (ss 1) z 1 - gamma32PickSlice (ss 1) z 2
        rw [hs₁_slice]; norm_num
    · fin_cases j
      · change Fmat (pts 0) = !![gamma32PickSlice (ss 0) z 0, (1 / 2 : ℂ);
            (1 / 2 : ℂ), gamma32PickSlice (ss 0) z 1]
        ext r s; fin_cases r <;> fin_cases s
        · exact hh0
        · rfl
        · rfl
        · dsimp only [Fmat]
          rw [hs₀_slice]; rfl
      · change Fmat (pts 1) = !![gamma32PickSlice (ss 1) z 0, (1 / 2 : ℂ);
            (1 / 2 : ℂ), gamma32PickSlice (ss 1) z 1]
        ext r s; fin_cases r <;> fin_cases s
        · exact hh1
        · rfl
        · rfl
        · dsimp only [Fmat]
          rw [hs₁_slice]; rfl
  refine ⟨pts, ss, hpts, hdiff, hss_open, hpick, ?_⟩
  rintro ⟨s, hs_hol, hs_mem, hs_interp⟩
  let g : ℂ → ℂ := fun w ↦ gamma32Pencil (s w) w
  have hg_den : ∀ w ∈ unitDisc, 1 - s w 1 * w + s w 3 * w ^ 2 ≠ 0 := fun w hw ↦
    (mem_closedGamma32_iff_pencil.mp (hs_mem w hw)).1 w hw
  have hs_coord : ∀ k : Fin 5, DifferentiableOn ℂ (fun w ↦ s w k) unitDisc := fun k ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 ↦ ℂ) k).differentiableOn.comp
      hs_hol (mapsTo_univ _ _)
  have hg_hol : DifferentiableOn ℂ g unitDisc := by
    refine (((hs_coord 0).sub ((hs_coord 2).mul differentiableOn_id)).add
      ((hs_coord 4).mul (differentiableOn_id.pow 2))).div ?_ hg_den
    exact ((differentiableOn_const 1).sub ((hs_coord 1).mul differentiableOn_id)).add
      ((hs_coord 3).mul (differentiableOn_id.pow 2))
  have hg_bd : ∀ w ∈ unitDisc, ‖g w‖ ≤ 1 := fun w hw ↦
    (mem_closedGamma32_iff_pencil.mp (hs_mem w hw)).2 w hw
  have hg0 : g 0 = 0 := by
    have h0 := hs_interp 0
    change gamma32Pencil (s (pts 0)) 0 = 0
    rw [h0]
    simp [ss, s₁, gamma32Pencil]
  have hle_half : ‖g (1 / 2 : ℂ)‖ ≤ ‖(1 / 2 : ℂ)‖ :=
    Complex.norm_le_norm_of_mapsTo_ball (hg_hol.mono fun _ hw ↦ hw)
      (fun w hw ↦ mem_closedBall_zero_iff.mpr (hg_bd w hw)) hg0 (by simp; norm_num)
  have hg_half : g (1 / 2 : ℂ) = (51 / 100 : ℂ) := by
    have h1 := hs_interp 1
    change gamma32Pencil (s (pts 1)) (1 / 2 : ℂ) = (51 / 100 : ℂ)
    rw [h1]
    simp [ss, s₂, gamma32Pencil]
    norm_num
  rw [hg_half] at hle_half
  norm_num at hle_half

/-- **Theorem 5.4 (per-$z$ tetrablock equivalence)**:
the $2 \times 2$ matricial Nevanlinna–Pick conditions for `gamma32PickSlice (ss j) z` hold at
every $z \in \mathbb{D}$ if and only if, for each $z \in \mathbb{D}$, there exists a holomorphic
tetrablock map $y^{(z)} : \mathbb{D} \to \Gamma_{E(2;2;1,1)}$ interpolating
`gamma32PickSlice (ss j) z` at $\lambda_j$. -/
theorem gamma32_nevanlinnaPick_slice_iff {n : ℕ} {pts : Fin n → ℂ}
    (hpts : ∀ j, pts j ∈ unitDisc) {ss : Fin n → Fin 5 → ℂ} :
    (∀ z ∈ unitDisc, ∃ y : ℂ → Fin 3 → ℂ,
      DifferentiableOn ℂ y unitDisc ∧
      (∀ w ∈ unitDisc, y w ∈ closedTetrablock) ∧
      (∀ j, y (pts j) = gamma32PickSlice (ss j) z)) ↔
    (∀ z ∈ unitDisc, ∃ b c : Fin n → ℂ,
      (∀ j, b j * c j =
        gamma32PickSlice (ss j) z 0 * gamma32PickSlice (ss j) z 1 -
          gamma32PickSlice (ss j) z 2) ∧
      ∃ F : MatricialSchur 2,
        ∀ j, F (pts j) =
          !![gamma32PickSlice (ss j) z 0, b j; c j, gamma32PickSlice (ss j) z 1]) :=
  forall₂_congr fun _ _ ↦ tetrablock_nevanlinnaPick_iff hpts

/-- **Theorem 5.4 (sharp coherent equivalence)**:
there exists a holomorphic map $s : \mathbb{D} \to \Gamma_{E(3;2;1,2)}$ interpolating
$s(\lambda_j) = s_j$ if and only if there exist a holomorphic map $s : \mathbb{D} \to \mathbb{C}^5$
with $s(\lambda_j) = s_j$ and $2 - z s(\lambda)_1 \neq 0$ for all $\lambda, z \in \mathbb{D}$
together with a family of $2 \times 2$ matricial Schur solutions $F^{(z)} \in
\mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$ ($z \in \mathbb{D}$) realizing
`gamma32PickSlice (s ·) z` on $\mathbb{D}$ (in particular solving the matricial Nevanlinna–Pick
problem at every node $\lambda_j$). -/
theorem gamma32_nevanlinnaPick_coherent_iff {n : ℕ} {pts : Fin n → ℂ}
    (hpts : ∀ j, pts j ∈ unitDisc) {ss : Fin n → Fin 5 → ℂ} :
    (∃ s : ℂ → Fin 5 → ℂ,
      DifferentiableOn ℂ s unitDisc ∧
      (∀ w ∈ unitDisc, s w ∈ closedGamma32) ∧
      (∀ j, s (pts j) = ss j)) ↔
    (∃ s : ℂ → Fin 5 → ℂ,
      DifferentiableOn ℂ s unitDisc ∧
      (∀ w ∈ unitDisc, ∀ z ∈ unitDisc, 2 - z * s w 1 ≠ 0) ∧
      (∀ j, s (pts j) = ss j) ∧
      ∀ z ∈ unitDisc, ∃ F : MatricialSchur 2,
        (∀ w ∈ unitDisc,
          F w 0 0 = gamma32PickSlice (s w) z 0 ∧
          F w 1 1 = gamma32PickSlice (s w) z 1 ∧
          (F w).det = gamma32PickSlice (s w) z 2) ∧
        ∀ j,
          F (pts j) = !![gamma32PickSlice (ss j) z 0, F (pts j) 0 1;
            F (pts j) 1 0, gamma32PickSlice (ss j) z 1] ∧
          F (pts j) 0 1 * F (pts j) 1 0 =
            gamma32PickSlice (ss j) z 0 * gamma32PickSlice (ss j) z 1 -
              gamma32PickSlice (ss j) z 2) := by
  constructor
  · rintro ⟨s, hs_hol, hs_mem, hs_interp⟩
    refine ⟨s, hs_hol, fun w hw z hz ↦
      (mem_closedGamma32_iff_tetrablockSlice.mp (hs_mem w hw)).1 z hz, hs_interp, fun z hz ↦ ?_⟩
    obtain ⟨⟨F, htet, -, -, -⟩, -⟩ := exists_unique_tetrablock_schur_realization
      (differentiableOn_gamma32PickSlice hs_hol hs_mem hz)
      fun w hw ↦ (mem_closedGamma32_iff_tetrablockSlice.mp (hs_mem w hw)).2 z hz
    refine ⟨F, fun w hw ↦ ?_, fun j ↦ ?_⟩
    · exact ⟨congrFun (htet w hw) 0, congrFun (htet w hw) 1, congrFun (htet w hw) 2⟩
    · have hj0 : F (pts j) 0 0 = gamma32PickSlice (ss j) z 0 := by
        simpa [hs_interp j] using congrFun (htet (pts j) (hpts j)) 0
      have hj1 : F (pts j) 1 1 = gamma32PickSlice (ss j) z 1 := by
        simpa [hs_interp j] using congrFun (htet (pts j) (hpts j)) 1
      have hj2 : (F (pts j)).det = gamma32PickSlice (ss j) z 2 := by
        simpa [hs_interp j] using congrFun (htet (pts j) (hpts j)) 2
      refine ⟨?_, ?_⟩
      · ext r s; fin_cases r <;> fin_cases s <;> simp [hj0, hj1]
      · rw [Matrix.det_fin_two] at hj2
        rw [← hj0, ← hj1, ← hj2]
        ring
  · rintro ⟨s, hs_hol, hs_den, hs_interp, hF_all⟩
    refine ⟨s, hs_hol, fun w hw ↦ ?_, hs_interp⟩
    rw [mem_closedGamma32_iff_tetrablockSlice]
    refine ⟨fun z hz ↦ hs_den w hw z hz, fun z hz ↦ ?_⟩
    obtain ⟨F, hFw, -⟩ := hF_all z hz
    obtain ⟨h0, h1, h2⟩ := hFw w hw
    have hmem : tetrablockMap (F w) ∈ closedTetrablock :=
      ⟨F w, (structuredSingularValue_le_opNorm diagSubspace2 (F w)).trans (F.norm_le_one hw), rfl⟩
    have heq : tetrablockMap (F w) = gamma32PickSlice (s w) z := by
      ext k; fin_cases k <;> assumption
    rwa [← heq]

private lemma norm_diag0_antidiag2_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖!![(0 : ℂ), a; b, 0]‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero,
    norm_mul]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr ha
  have hb2 : ‖b‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr hb
  nlinarith [mul_le_mul_of_nonneg_right hb2 (sq_nonneg ‖v.ofLp 0‖),
    mul_le_mul_of_nonneg_right ha2 (sq_nonneg ‖v.ofLp 1‖)]

/-- **Counterexample to Theorem 5.3 (`Rich_Structure-2.tex` line 1426) with global $\sup_{|z|<1}$
boundary-modulus condition**:
on the constant map $s(\lambda) \equiv (0, 0, 0, 0, 1/4) \in \mathcal{O}(\mathbb{D},
G_{E(3;2;1,2)})$, `gamma32PickSlice (s λ) z = (0, 0, -z/4)` for all $z \in \mathbb{D}$. Two
distinct $z$-families $F_1^{(z)}, F_2^{(z)} \in \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$ both
realize `gamma32PickSlice (s ·) z`, satisfy $F_{10}^{(z)} \equiv 0$ (at $z = 0$) or
$F_{10}^{(z)}$ outer with $F_{10}^{(z)}(0) \ge 0$, and satisfy
$\sup_{z \in \mathbb{D}} \|F_{01}^{(z),*}(t)\| = \sup_{z \in \mathbb{D}} \|F_{10}^{(z),*}(t)\|$
for all $t \in \mathbb{T}$, yet $F_1^{(1/2)}(0) \neq F_2^{(1/2)}(0)$. -/
theorem counterexample_thm53_sup_uniqueness :
    ∃ (s : ℂ → Fin 5 → ℂ) (F₁ F₂ : ℂ → MatricialSchur 2),
      DifferentiableOn ℂ s unitDisc ∧
      (∀ w ∈ unitDisc, s w ∈ openGamma32) ∧
      (∀ z ∈ unitDisc, ∀ w ∈ unitDisc, tetrablockMap (F₁ z w) = gamma32PickSlice (s w) z) ∧
      (∀ z ∈ unitDisc, ∀ w ∈ unitDisc, tetrablockMap (F₂ z w) = gamma32PickSlice (s w) z) ∧
      (∀ z ∈ unitDisc,
        (((∀ w ∈ unitDisc, F₁ z w 1 0 = 0) ∨ Complex.IsOuterElement ((F₁ z).entryHInfty 1 0)) ∧
          0 ≤ (F₁ z 0 1 0).re ∧ (F₁ z 0 1 0).im = 0) ∧
        (((∀ w ∈ unitDisc, F₂ z w 1 0 = 0) ∨ Complex.IsOuterElement ((F₂ z).entryHInfty 1 0)) ∧
          0 ≤ (F₂ z 0 1 0).re ∧ (F₂ z 0 1 0).im = 0)) ∧
      (∀ t : UnitAddCircle,
        (⨆ z : unitDisc, ‖Complex.radialBoundaryValue ((F₁ z.1).entryHInfty 0 1) t‖) =
          (⨆ z : unitDisc, ‖Complex.radialBoundaryValue ((F₁ z.1).entryHInfty 1 0) t‖) ∧
        (⨆ z : unitDisc, ‖Complex.radialBoundaryValue ((F₂ z.1).entryHInfty 0 1) t‖) =
          (⨆ z : unitDisc, ‖Complex.radialBoundaryValue ((F₂ z.1).entryHInfty 1 0) t‖)) ∧
      F₁ (1 / 2 : ℂ) 0 ≠ F₂ (1 / 2 : ℂ) 0 := by
  let A₀ : Matrix (Fin 3) (Fin 3) ℂ := !![0, (1 : ℂ), 0; 0, 0, (1 : ℂ); (1 / 4 : ℂ), 0, 0]
  let s₀ : Fin 5 → ℂ := ![0, 0, 0, 0, (1 / 4 : ℂ)]
  have hs₀_map : gamma32Map A₀ = s₀ := by
    ext k; fin_cases k
    · simp [gamma32Map, A₀, s₀]
    · simp [gamma32Map, A₀, s₀]
    · simp [gamma32Map, A₀, s₀]
    · simp [gamma32Map, A₀, s₀]
    · simp [gamma32Map, A₀, s₀, Matrix.det_fin_three]
  have hs₀_open : s₀ ∈ openGamma32 := by
    refine ⟨A₀, ?_, hs₀_map.symm⟩
    rw [structuredSingularValue_lt_one_iff]
    intro X hXE hXle
    obtain ⟨z₁, z, rfl⟩ := mem_blockDiagSubspace12_iff.mp hXE
    rw [opNorm_diagonal_block12, max_le_iff] at hXle
    rw [det_one_sub_mul_blockDiag12, hs₀_map]
    simp only [s₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, sub_zero,
      add_zero]
    intro h0
    have hlt : ‖z₁ * ((1 / 4 : ℂ) * z ^ 2)‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_mul, norm_pow]
      have hz2 : ‖z‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg z)).mpr hXle.2
      have hq : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
      rw [hq]
      nlinarith [hXle.1, norm_nonneg z₁, sq_nonneg ‖z‖]
    have heq : z₁ * ((1 / 4 : ℂ) * z ^ 2) = 1 := by linear_combination -h0
    rw [heq, norm_one] at hlt
    norm_num at hlt
  let makeConst (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : MatricialSchur 2 :=
    { toFun := fun _ ↦ !![(0 : ℂ), a; b, 0]
      differentiableOn' := differentiableOn_const _
      norm_le_one' := fun _ _ ↦ norm_diag0_antidiag2_le_one ha hb }
  have outer_posConst (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
      Complex.IsOuterElement
        (toHInftyOfBounded (differentiableOn_const (c : ℂ))
          (fun _ _ ↦ by simpa [Real.norm_of_nonneg hc.le] using hc1)) := by
    let f := toHInftyOfBounded (differentiableOn_const (c : ℂ))
      (fun _ _ ↦ by simpa [Real.norm_of_nonneg hc.le] using hc1)
    have hbd_lim : ∀ t : UnitAddCircle, Complex.HasRadialBoundaryLimitAt f t (c : ℂ) := fun t ↦ by
      rw [Complex.hasRadialBoundaryLimitAt_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]
        exact hr1
      rw [Complex.bcfZeroExtend_of_mem _ hmem]; rfl
    have hconst : ∀ t : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue f t‖ = Real.log c :=
      fun t ↦ by rw [(hbd_lim t).radialBoundaryValue_eq, Complex.norm_real,
        Real.norm_of_nonneg hc.le]
    rw [Complex.isOuterElement_iff]
    refine ⟨fun _ ↦ Complex.ofReal_ne_zero.mpr hc.ne',
      Eventually.of_forall fun t ↦ ⟨(c : ℂ), hbd_lim t⟩,
      Eventually.of_forall fun t ↦ by
        rw [(hbd_lim t).radialBoundaryValue_eq]
        exact Complex.ofReal_ne_zero.mpr hc.ne',
      (integrable_const (Real.log c)).congr (Eventually.of_forall fun t ↦ (hconst t).symm), ?_⟩
    have hint_eq : (∫ t : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue f t‖) =
        ∫ _ : UnitAddCircle, Real.log c :=
      integral_congr_ae (Eventually.of_forall hconst)
    rw [hint_eq, MeasureTheory.integral_const, smul_eq_mul]
    have hf0 : f.1 ⟨0, zero_mem_unitDisc⟩ = (c : ℂ) := rfl
    rw [hf0, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have hvol : volume.real (univ : Set UnitAddCircle) = 1 := by
      simp [Measure.real_def, AddCircle.volume_eq_smul_haarAddCircle]
    rw [hvol, one_mul]
  have houter_mk (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
      (hbr : b = (r : ℂ)) :
      Complex.IsOuterElement ((makeConst a b ha hb).entryHInfty 1 0) := by
    have heq : (makeConst a b ha hb).entryHInfty 1 0 =
        toHInftyOfBounded (differentiableOn_const (r : ℂ))
          (fun _ _ ↦ by simpa [Real.norm_of_nonneg hr0.le] using hr1) := by
      apply Subtype.ext; ext z
      change (makeConst a b ha hb).toFun z.1 1 0 = (r : ℂ)
      dsimp only [makeConst]; simp [hbr]
    rw [heq]; exact outer_posConst r hr0 hr1
  have hbd_const_val (M : MatricialSchur 2) (i j : Fin 2) (c : ℂ)
      (hc : ∀ w ∈ unitDisc, M w i j = c) (t : UnitAddCircle) :
      ‖Complex.radialBoundaryValue (M.entryHInfty i j) t‖ = ‖c‖ := by
    have hlim : Complex.HasRadialBoundaryLimitAt (M.entryHInfty i j) t c := by
      rw [Complex.hasRadialBoundaryLimitAt_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]
        exact hr1
      rw [Complex.bcfZeroExtend_of_mem _ hmem]
      exact (hc _ hmem).symm
    rw [hlim.radialBoundaryValue_eq]
  let S₀ : MatricialSchur 2 := makeConst 0 0 (by norm_num) (by norm_num)
  let S₂a : MatricialSchur 2 := makeConst (1 / 6 : ℂ) (3 / 4 : ℂ) (by norm_num) (by norm_num)
  have hdiv2_bd {z : ℂ} (hz : ‖z‖ < 1 ∧ z ≠ 0) : ‖z / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat]; linarith [hz.1]
  have hmul34_bd {z : ℂ} (hz : ‖z‖ < 1 ∧ z ≠ 0) : ‖(3 / 4 : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul]; have hq : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
    rw [hq]; linarith [hz.1]
  let F₁ : ℂ → MatricialSchur 2 := fun z ↦
    if hz : ‖z‖ < 1 ∧ z ≠ 0 then
      makeConst (z / 2) (1 / 2 : ℂ) (hdiv2_bd hz) (by norm_num)
    else S₀
  let F₂ : ℂ → MatricialSchur 2 := fun z ↦
    if z = (1 / 2 : ℂ) then S₂a
    else if hz : ‖z‖ < 1 ∧ z ≠ 0 then
      makeConst ((3 / 4 : ℂ) * z) (1 / 3 : ℂ) (hmul34_bd hz) (by norm_num)
    else S₀
  have hF₁_zero : F₁ 0 = S₀ := dite_eq_right fun h ↦ h.2 rfl
  have hF₁_pos {z : ℂ} (hc : ‖z‖ < 1 ∧ z ≠ 0) :
      F₁ z = makeConst (z / 2) (1 / 2 : ℂ) (hdiv2_bd hc) (by norm_num) := dite_eq_left hc
  have hF₂_half : F₂ (1 / 2 : ℂ) = S₂a := ite_eq_left rfl
  have hF₂_zero : F₂ 0 = S₀ := by
    dsimp only [F₂]
    rw [ite_eq_right (by norm_num), dite_eq_right (fun h ↦ h.2 rfl)]
  have hF₂_pos {z : ℂ} (hzh : z ≠ (1 / 2 : ℂ)) (hc : ‖z‖ < 1 ∧ z ≠ 0) :
      F₂ z = makeConst ((3 / 4 : ℂ) * z) (1 / 3 : ℂ) (hmul34_bd hc) (by norm_num) := by
    dsimp only [F₂]
    rw [ite_eq_right hzh, dite_eq_left hc]
  refine ⟨fun _ ↦ s₀, F₁, F₂, differentiableOn_const _, fun _ _ ↦ hs₀_open, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w _
    have hz1 : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hF₁_zero]
      ext k; fin_cases k <;> simp [S₀, makeConst, tetrablockMap, gamma32PickSlice, s₀,
        Matrix.det_fin_two]
    · rw [hF₁_pos ⟨hz1, hz0⟩]
      ext k; fin_cases k
      · simp [makeConst, tetrablockMap, gamma32PickSlice, s₀]
      · simp [makeConst, tetrablockMap, gamma32PickSlice, s₀]
      · simp [makeConst, tetrablockMap, gamma32PickSlice, s₀, Matrix.det_fin_two]; ring
  · intro z hz w _
    have hz1 : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
    by_cases hzh : z = (1 / 2 : ℂ)
    · subst hzh; rw [hF₂_half]
      ext k; fin_cases k
      · simp [S₂a, makeConst, tetrablockMap, gamma32PickSlice, s₀]
      · simp [S₂a, makeConst, tetrablockMap, gamma32PickSlice, s₀]
      · simp [S₂a, makeConst, tetrablockMap, gamma32PickSlice, s₀, Matrix.det_fin_two]; norm_num
    · by_cases hz0 : z = 0
      · subst hz0; rw [hF₂_zero]
        ext k; fin_cases k <;> simp [S₀, makeConst, tetrablockMap, gamma32PickSlice, s₀,
          Matrix.det_fin_two]
      · rw [hF₂_pos hzh ⟨hz1, hz0⟩]
        ext k; fin_cases k
        · simp [makeConst, tetrablockMap, gamma32PickSlice, s₀]
        · simp [makeConst, tetrablockMap, gamma32PickSlice, s₀]
        · simp [makeConst, tetrablockMap, gamma32PickSlice, s₀, Matrix.det_fin_two]; ring
  · intro z hz
    have hz1 : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
    refine ⟨?_, ?_⟩
    · by_cases hz0 : z = 0
      · subst hz0; rw [hF₁_zero]
        exact ⟨Or.inl fun _ _ ↦ by simp [S₀, makeConst], by simp [S₀, makeConst]⟩
      · rw [hF₁_pos ⟨hz1, hz0⟩]
        exact ⟨Or.inr (houter_mk _ _ (hdiv2_bd ⟨hz1, hz0⟩) (by norm_num) (1 / 2)
          (by norm_num) (by norm_num) (by push_cast; rfl)), by simp [makeConst]⟩
    · by_cases hzh : z = (1 / 2 : ℂ)
      · subst hzh; rw [hF₂_half]
        exact ⟨Or.inr (houter_mk _ _ (by norm_num) (by norm_num) (3 / 4)
          (by norm_num) (by norm_num) (by push_cast; rfl)), by simp [S₂a, makeConst]; norm_num⟩
      · by_cases hz0 : z = 0
        · subst hz0; rw [hF₂_zero]
          exact ⟨Or.inl fun _ _ ↦ by simp [S₀, makeConst], by simp [S₀, makeConst]⟩
        · rw [hF₂_pos hzh ⟨hz1, hz0⟩]
          exact ⟨Or.inr (houter_mk _ _ (hmul34_bd ⟨hz1, hz0⟩) (by norm_num) (1 / 3)
            (by norm_num) (by norm_num) (by push_cast; rfl)), by simp [makeConst]⟩
  · intro t
    have : Nonempty unitDisc := ⟨⟨0, zero_mem_unitDisc⟩⟩
    have hbdd (G : ℂ → MatricialSchur 2) (i j : Fin 2) :
        BddAbove (Set.range fun z : unitDisc ↦
          ‖Complex.radialBoundaryValue ((G z.1).entryHInfty i j) t‖) :=
      ⟨1, by
        rintro _ ⟨z, rfl⟩
        exact (Complex.norm_radialBoundaryValue_le_norm _ t).trans
          ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun w ↦
            (G z.1).norm_entry_le_one w.2 i j)⟩
    have hF1_01 : (⨆ z : unitDisc, ‖Complex.radialBoundaryValue ((F₁ z.1).entryHInfty 0 1) t‖) =
        (1 / 2 : ℝ) := by
      refine le_antisymm (ciSup_le fun z ↦ ?_) ?_
      · have hz1 : ‖z.1‖ < 1 := mem_unitDisc_iff.mp z.2
        by_cases hz0 : z.1 = 0
        · rw [hz0, hF₁_zero, hbd_const_val S₀ 0 1 0 (fun _ _ ↦ by simp [S₀, makeConst]) t]
          norm_num
        · rw [hF₁_pos ⟨hz1, hz0⟩, hbd_const_val _ 0 1 (z.1 / 2)
            (fun _ _ ↦ by simp [makeConst]) t, norm_div, Complex.norm_ofNat]
          linarith
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set r : ℝ := max (1 / 2) (1 - ε)
        have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
        let zr : unitDisc := ⟨(r : ℂ), by
          rw [mem_unitDisc_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1⟩
        have hcond : ‖zr.1‖ < 1 ∧ zr.1 ≠ 0 :=
          ⟨mem_unitDisc_iff.mp zr.2, Complex.ofReal_ne_zero.mpr hr0.ne'⟩
        have hv : ‖Complex.radialBoundaryValue ((F₁ zr.1).entryHInfty 0 1) t‖ = ‖zr.1 / 2‖ := by
          rw [hF₁_pos hcond]
          exact hbd_const_val _ 0 1 (zr.1 / 2) (fun _ _ ↦ by simp [makeConst]) t
        have hval : ‖zr.1 / 2‖ = r / 2 := by
          rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have hle := le_ciSup (hbdd F₁ 0 1) zr
        rw [hv, hval] at hle
        have hr_ge : 1 - ε ≤ r := le_max_right _ _
        linarith
    have hF1_10 : (⨆ z : unitDisc, ‖Complex.radialBoundaryValue ((F₁ z.1).entryHInfty 1 0) t‖) =
        (1 / 2 : ℝ) := by
      refine le_antisymm (ciSup_le fun z ↦ ?_) ?_
      · have hz1 : ‖z.1‖ < 1 := mem_unitDisc_iff.mp z.2
        by_cases hz0 : z.1 = 0
        · rw [hz0, hF₁_zero, hbd_const_val S₀ 1 0 0 (fun _ _ ↦ by simp [S₀, makeConst]) t]
          norm_num
        · rw [hF₁_pos ⟨hz1, hz0⟩, hbd_const_val _ 1 0 (1 / 2 : ℂ)
            (fun _ _ ↦ by simp [makeConst]) t]
          norm_num
      · let z₁₂ : unitDisc := ⟨(1 / 2 : ℂ), by simp; norm_num⟩
        have hcond : ‖z₁₂.1‖ < 1 ∧ z₁₂.1 ≠ 0 := ⟨mem_unitDisc_iff.mp z₁₂.2, by simp [z₁₂]⟩
        have hv : ‖Complex.radialBoundaryValue ((F₁ z₁₂.1).entryHInfty 1 0) t‖ =
            ‖(1 / 2 : ℂ)‖ := by
          rw [hF₁_pos hcond]
          exact hbd_const_val _ 1 0 (1 / 2 : ℂ) (fun _ _ ↦ by simp [makeConst]) t
        have hle := le_ciSup (hbdd F₁ 1 0) z₁₂
        rw [hv] at hle; norm_num at hle; exact hle
    have hF2_01 : (⨆ z : unitDisc, ‖Complex.radialBoundaryValue ((F₂ z.1).entryHInfty 0 1) t‖) =
        (3 / 4 : ℝ) := by
      refine le_antisymm (ciSup_le fun z ↦ ?_) ?_
      · have hz1 : ‖z.1‖ < 1 := mem_unitDisc_iff.mp z.2
        by_cases hzh : z.1 = (1 / 2 : ℂ)
        · rw [hzh, hF₂_half, hbd_const_val S₂a 0 1 (1 / 6 : ℂ)
            (fun _ _ ↦ by simp [S₂a, makeConst]) t]
          norm_num
        · by_cases hz0 : z.1 = 0
          · rw [hz0, hF₂_zero, hbd_const_val S₀ 0 1 0 (fun _ _ ↦ by simp [S₀, makeConst]) t]
            norm_num
          · rw [hF₂_pos hzh ⟨hz1, hz0⟩, hbd_const_val _ 0 1 ((3 / 4 : ℂ) * z.1)
              (fun _ _ ↦ by simp [makeConst]) t, norm_mul]
            have hq : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
            rw [hq]; linarith
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set r : ℝ := max (3 / 4) (1 - ε)
        have hr_gt_half : (1 / 2 : ℝ) < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hr0 : 0 < r := by linarith
        have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
        let zr : unitDisc := ⟨(r : ℂ), by
          rw [mem_unitDisc_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1⟩
        have hzh : zr.1 ≠ (1 / 2 : ℂ) := fun h ↦ by
          have := congrArg Complex.re h
          simp [zr] at this; linarith
        have hcond : ‖zr.1‖ < 1 ∧ zr.1 ≠ 0 :=
          ⟨mem_unitDisc_iff.mp zr.2, Complex.ofReal_ne_zero.mpr hr0.ne'⟩
        have hv : ‖Complex.radialBoundaryValue ((F₂ zr.1).entryHInfty 0 1) t‖ =
            ‖(3 / 4 : ℂ) * zr.1‖ := by
          rw [hF₂_pos hzh hcond]
          exact hbd_const_val _ 0 1 ((3 / 4 : ℂ) * zr.1) (fun _ _ ↦ by simp [makeConst]) t
        have hval : ‖(3 / 4 : ℂ) * zr.1‖ = 3 / 4 * r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]; norm_num
        have hle := le_ciSup (hbdd F₂ 0 1) zr
        rw [hv, hval] at hle
        have hr_ge : 1 - ε ≤ r := le_max_right _ _
        linarith
    have hF2_10 : (⨆ z : unitDisc, ‖Complex.radialBoundaryValue ((F₂ z.1).entryHInfty 1 0) t‖) =
        (3 / 4 : ℝ) := by
      refine le_antisymm (ciSup_le fun z ↦ ?_) ?_
      · have hz1 : ‖z.1‖ < 1 := mem_unitDisc_iff.mp z.2
        by_cases hzh : z.1 = (1 / 2 : ℂ)
        · rw [hzh, hF₂_half, hbd_const_val S₂a 1 0 (3 / 4 : ℂ)
            (fun _ _ ↦ by simp [S₂a, makeConst]) t]
          norm_num
        · by_cases hz0 : z.1 = 0
          · rw [hz0, hF₂_zero, hbd_const_val S₀ 1 0 0 (fun _ _ ↦ by simp [S₀, makeConst]) t]
            norm_num
          · rw [hF₂_pos hzh ⟨hz1, hz0⟩, hbd_const_val _ 1 0 (1 / 3 : ℂ)
              (fun _ _ ↦ by simp [makeConst]) t]
            norm_num
      · let z₁₂ : unitDisc := ⟨(1 / 2 : ℂ), by simp; norm_num⟩
        have hv : ‖Complex.radialBoundaryValue ((F₂ z₁₂.1).entryHInfty 1 0) t‖ =
            ‖(3 / 4 : ℂ)‖ := by
          rw [show z₁₂.1 = (1 / 2 : ℂ) from rfl, hF₂_half]
          exact hbd_const_val S₂a 1 0 (3 / 4 : ℂ) (fun _ _ ↦ by simp [S₂a, makeConst]) t
        have hle := le_ciSup (hbdd F₂ 1 0) z₁₂
        rw [hv] at hle; norm_num at hle; exact hle
    exact ⟨hF1_01.trans hF1_10.symm, hF2_01.trans hF2_10.symm⟩
  · intro h
    have hcond : ‖(1 / 2 : ℂ)‖ < 1 ∧ (1 / 2 : ℂ) ≠ 0 := ⟨by norm_num, by norm_num⟩
    rw [hF₁_pos hcond, hF₂_half] at h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
    simp only [S₂a, makeConst, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h10
    norm_num at h10

/-- Non-constant holomorphic intended-domain witness into $G_{E(3;2;1,2)}$:
$w \mapsto \pi_{3,2}(w I_3) = (w, 2 w, 2 w^2, w^2, w^3)$ maps $\mathbb{D}$ holomorphically into
$G_{E(3;2;1,2)}$ and separates distinct nodes in $\mathbb{D}$. -/
theorem exists_nonconst_holomorphic_openGamma32 :
    ∃ (pts : Fin 2 → ℂ) (s : ℂ → Fin 5 → ℂ),
      pts 0 ∈ unitDisc ∧ pts 1 ∈ unitDisc ∧ pts 0 ≠ pts 1 ∧
      DifferentiableOn ℂ s unitDisc ∧
      (∀ w ∈ unitDisc, s w ∈ openGamma32) ∧
      s (pts 0) ≠ s (pts 1) := by
  let s : ℂ → Fin 5 → ℂ := fun w ↦ gamma32Map (w • (1 : Matrix (Fin 3) (Fin 3) ℂ))
  refine ⟨![0, (1 / 2 : ℂ)], s, zero_mem_unitDisc, by simp; norm_num, by simp, ?_, ?_, ?_⟩
  · have hs_eq : s = fun w ↦ ![w, 2 * w, 2 * w ^ 2, w ^ 2, w ^ 3] := by
      ext w k
      fin_cases k
      · simp [s, gamma32Map]
      · simp [s, gamma32Map]; ring
      · simp [s, gamma32Map]; ring
      · simp [s, gamma32Map]; ring
      · simp [s, gamma32Map]
    rw [hs_eq]
    rw [differentiableOn_pi]; intro k; fin_cases k
    · exact differentiableOn_id
    · exact (differentiableOn_const 2).mul differentiableOn_id
    · exact (differentiableOn_const 2).mul (differentiableOn_id.pow 2)
    · exact differentiableOn_id.pow 2
    · exact differentiableOn_id.pow 3
  · intro w hw
    refine ⟨w • (1 : Matrix (Fin 3) (Fin 3) ℂ), ?_, rfl⟩
    have hdiag : (w • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = Matrix.diagonal ![w, w, w] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hnorm : ‖w • (1 : Matrix (Fin 3) (Fin 3) ℂ)‖ = ‖w‖ := by
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i ↦ ?_
        fin_cases i <;> simp
      · exact norm_le_pi_norm ![w, w, w] 0
    exact (structuredSingularValue_le_opNorm blockDiagSubspace12 _).trans_lt
      (hnorm.symm ▸ mem_unitDisc_iff.mp hw)
  · intro heq
    have h0 := congrFun heq 0
    simp [s, gamma32Map] at h0

end Papers.arxiv_2511_01648

