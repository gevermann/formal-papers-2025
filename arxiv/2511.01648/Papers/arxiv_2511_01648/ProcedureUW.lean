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

public import «Papers».arxiv_2511_01648.«BlockColligation»

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Procedure $UW$ and Diagonal Unitary Gauge Uniqueness

This module formalizes Theorem 4.1 (`\label{UW}`) and Proposition 4.2 (`\label{eq1,eq2,eq3}`)
(together with the $\tilde{\mathcal{S}}_{11}$ analogue) of Section 4 of Keshari, Mandal, and Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
(`arXiv:2511.01648`):

1. **Procedure $UW$**: construction of $\Xi \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$ on
   $\tilde{\mathcal{R}}_{11}$ (`procedureUW`) and $\tilde{\mathcal{S}}_{11}$ (`procedureUW_S11`)
   via `lurkingContraction` on the Kolmogorov space of $(N^{(3)})^T$.
2. **Factor recovery & gauge uniqueness**: Cramer-rule recovery (`uw_factors_eq_lft`), bivariate
   monomial + isolated-zero uniqueness (`uw_unique_of_same_factors`), and diagonal $\mathbb{T}^3$
   gauge uniqueness (`uw_gauge_unique_of_factors`, `uw_gauge_unique`).

## Source correspondence

- `Rich_Structure-2.tex`, Section 4:
  Theorem 4.1 (`\label{UW}`), Proposition 4.2 (`\label{eq1,eq2,eq3}`).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2511_01648

/-! ### 1. Procedure $UW$ on $\tilde{\mathcal{R}}_{11}$ and $\tilde{\mathcal{S}}_{11}$ -/

section ProcedureUW

/-- Input family $((1, z_1 f_1(p), z_2 f_2(p))^T, \lambda v_p) \in \mathbb{C}^3 \oplus H$. -/
def uwInputVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f₁ f₂ : (Fin 3 → ℂ) → ℂ) (v : unitPolydisc 3 → H) (p : unitPolydisc 3) :
    ColligationSpace H :=
  WithLp.toLp 2 (WithLp.toLp 2 ![1, p.1 0 * f₁ p.1, p.1 1 * f₂ p.1], p.1 2 • v p)

/-- Output family $((g(p), f_1(p), f_2(p))^T, v_p) \in \mathbb{C}^3 \oplus H$. -/
def uwOutputVec {H : Type*}
    (f₁ f₂ g : (Fin 3 → ℂ) → ℂ) (v : unitPolydisc 3 → H) (p : unitPolydisc 3) :
    ColligationSpace H :=
  WithLp.toLp 2 (WithLp.toLp 2 ![g p.1, f₁ p.1, f₂ p.1], v p)

/-- Equal-Gramian identity between `uwInputVec` and `uwOutputVec`. -/
theorem inner_uwInputVec_eq_uwOutputVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {N₁ N₂ N₃ : KernelFn 3}
    {f₁ f₂ g : (Fin 3 → ℂ) → ℂ} {v : unitPolydisc 3 → H}
    (hfac : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      N₁ p q = starRingEnd ℂ (f₁ q) * f₁ p ∧ N₂ p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
      defectKernel N₁ N₂ N₃ p q = starRingEnd ℂ (g q) * g p)
    (hv : ∀ p q : unitPolydisc 3, ⟪v q, v p⟫_ℂ = N₃ p.1 q.1) (q p : unitPolydisc 3) :
    ⟪uwInputVec f₁ f₂ v q, uwInputVec f₁ f₂ v p⟫_ℂ =
      ⟪uwOutputVec f₁ f₂ g v q, uwOutputVec f₁ f₂ g v p⟫_ℂ := by
  obtain ⟨h1, h2, hdef⟩ := hfac p.1 p.2 q.1 q.2
  rw [defectKernel_def, h1, h2, ← hv p q] at hdef
  simp only [uwInputVec, uwOutputVec, WithLp.prod_inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, RCLike.inner_apply', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_one, one_mul, map_mul, inner_smul_left, inner_smul_right]
  linear_combination hdef

/-- Canonical Procedure-$UW$ Schur transfer function built from rank-one factors $(f_1, f_2, g)$
and a Hilbert-space realization $v : \mathbb{D}^3 \to H$ of $N^{(3)}$ via `lurkingContraction`. -/
def uwTransfer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {t : KernelFn 3 × KernelFn 3 × KernelFn 3} {f₁ f₂ g : (Fin 3 → ℂ) → ℂ}
    {v : unitPolydisc 3 → H}
    (hfac : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      t.1 p q = starRingEnd ℂ (f₁ q) * f₁ p ∧ t.2.1 p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
      defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (g q) * g p)
    (hv : ∀ p q : unitPolydisc 3, ⟪v q, v p⟫_ℂ = t.2.2 p.1 q.1) : MatricialSchur 3 :=
  colligationTransfer (lurkingContraction (uwInputVec f₁ f₂ v) (uwOutputVec f₁ f₂ g v))
    (norm_lurkingContraction_le (inner_uwInputVec_eq_uwOutputVec hfac hv))

theorem uwTransfer_mulVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {t : KernelFn 3 × KernelFn 3 × KernelFn 3}
    {f₁ f₂ g : (Fin 3 → ℂ) → ℂ} {v : unitPolydisc 3 → H}
    (hfac : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      t.1 p q = starRingEnd ℂ (f₁ q) * f₁ p ∧ t.2.1 p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
      defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (g q) * g p)
    (hv : ∀ p q : unitPolydisc 3, ⟪v q, v p⟫_ℂ = t.2.2 p.1 q.1)
    {p : Fin 3 → ℂ} (hp : p ∈ unitPolydisc 3) :
    uwTransfer hfac hv (p 2) *ᵥ ![1, p 0 * f₁ p, p 1 * f₂ p] = ![g p, f₁ p, f₂ p] := by
  exact colligationTransfer_mulVec_of_eq
    (V := lurkingContraction (uwInputVec f₁ f₂ v) (uwOutputVec f₁ f₂ g v))
    (norm_lurkingContraction_le (inner_uwInputVec_eq_uwOutputVec hfac hv))
    (mem_unitDisc_iff.mpr (hp 2))
    (by simpa [uwInputVec, uwOutputVec] using
      lurkingContraction_apply (inner_uwInputVec_eq_uwOutputVec hfac hv) ⟨p, hp⟩)

/-- **Procedure $UW$ on $\tilde{\mathcal{R}}_{11}$**: for every kernel triple
$t = (N^{(1)}, N^{(2)}, N^{(3)}) \in \tilde{\mathcal{R}}_{11}$, there exist nonvanishing
holomorphic factors $f_1, f_2, g$ on $\mathbb{D}^3$ and $\Xi \in \mathcal{S}_1(\mathbb{C}^3,
\mathbb{C}^3)$ satisfying $\Xi(p_2)(1, p_0 f_1(p), p_1 f_2(p))^T = (g(p), f_1(p), f_2(p))^T$ on
$\mathbb{D}^3$. -/
theorem procedureUW {t : KernelFn 3 × KernelFn 3 × KernelFn 3} (ht : t ∈ R11Tilde) :
    ∃ (f₁ f₂ g : (Fin 3 → ℂ) → ℂ) (Ξ : MatricialSchur 3),
      (∃ p ∈ unitPolydisc 3, f₁ p ≠ 0) ∧ (∃ p ∈ unitPolydisc 3, f₂ p ≠ 0) ∧
      (∃ p ∈ unitPolydisc 3, g p ≠ 0) ∧
      DifferentiableOn ℂ f₁ (unitPolydisc 3) ∧ DifferentiableOn ℂ f₂ (unitPolydisc 3) ∧
      DifferentiableOn ℂ g (unitPolydisc 3) ∧
      (∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
        t.1 p q = starRingEnd ℂ (f₁ q) * f₁ p ∧
        t.2.1 p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
        defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (g q) * g p) ∧
      (∀ p ∈ unitPolydisc 3,
        Ξ (p 2) *ᵥ ![1, p 0 * f₁ p, p 1 * f₂ p] = ![g p, f₁ p, f₂ p]) := by
  obtain ⟨⟨_, _, hN₃, hK⟩, hr₁, hr₂⟩ := ht
  obtain ⟨f₁, hf₁_ne, hf₁_diff, hf₁_eq⟩ := isRankOneKernel_iff_exists_holomorphic_factor.mp hr₁
  obtain ⟨f₂, hf₂_ne, hf₂_diff, hf₂_eq⟩ := isRankOneKernel_iff_exists_holomorphic_factor.mp hr₂
  obtain ⟨g, hg_ne, hg_diff, hg_eq⟩ := isRankOneKernel_iff_exists_holomorphic_factor.mp hK
  have hfac : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      t.1 p q = starRingEnd ℂ (f₁ q) * f₁ p ∧
      t.2.1 p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
      defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (g q) * g p :=
    fun p hp q hq ↦ ⟨hf₁_eq p hp q hq, hf₂_eq p hp q hq, hg_eq p hp q hq⟩
  have hpsdT := posSemidef_transpose_analyticKernel hN₃
  have hv : ∀ p q : unitPolydisc 3,
      ⟪hpsdT.kolmogorovFeature q, hpsdT.kolmogorovFeature p⟫_ℂ = t.2.2 p.1 q.1 :=
    fun p q ↦ Matrix.PosSemidef.inner_kolmogorovFeature hpsdT q p
  exact ⟨f₁, f₂, g, uwTransfer hfac hv, hf₁_ne, hf₂_ne, hg_ne,
    hf₁_diff, hf₂_diff, hg_diff, hfac, fun _ hp ↦ uwTransfer_mulVec hfac hv hp⟩

private def uwInputVec2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f₁ f₂ : (Fin 2 → ℂ) → ℂ) (v : unitPolydisc 2 → H) (p : unitPolydisc 2) :
    ColligationSpace H :=
  WithLp.toLp 2 (WithLp.toLp 2 ![1, p.1 0 * f₁ p.1, p.1 0 * f₂ p.1], p.1 1 • v p)

private def uwOutputVec2 {H : Type*}
    (f₁ f₂ g : (Fin 2 → ℂ) → ℂ) (v : unitPolydisc 2 → H) (p : unitPolydisc 2) :
    ColligationSpace H :=
  WithLp.toLp 2 (WithLp.toLp 2 ![g p.1, f₁ p.1, f₂ p.1], v p)

private lemma inner_uwInputVec2_eq_uwOutputVec2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {N₁ N₂ N₃ : KernelFn 2}
    {f₁ f₂ g : (Fin 2 → ℂ) → ℂ} {v : unitPolydisc 2 → H}
    (hfac : ∀ p ∈ unitPolydisc 2, ∀ q ∈ unitPolydisc 2,
      N₁ p q = starRingEnd ℂ (f₁ q) * f₁ p ∧
      N₂ p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
      defectKernel2 (fun a b ↦ N₁ a b + N₂ a b) N₃ p q = starRingEnd ℂ (g q) * g p)
    (hv : ∀ p q : unitPolydisc 2, ⟪v q, v p⟫_ℂ = N₃ p.1 q.1)
    (q p : unitPolydisc 2) :
    ⟪uwInputVec2 f₁ f₂ v q, uwInputVec2 f₁ f₂ v p⟫_ℂ =
      ⟪uwOutputVec2 f₁ f₂ g v q, uwOutputVec2 f₁ f₂ g v p⟫_ℂ := by
  obtain ⟨h1, h2, hdef⟩ := hfac p.1 p.2 q.1 q.2
  rw [defectKernel2_def, h1, h2, ← hv p q] at hdef
  simp only [uwInputVec2, uwOutputVec2, WithLp.prod_inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, RCLike.inner_apply', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_one, one_mul, map_mul, inner_smul_left, inner_smul_right]
  linear_combination hdef

/-- **Procedure $UW$ on $\tilde{\mathcal{S}}_{11}$**: for every $s \in \tilde{\mathcal{S}}_{11}$,
there exist rank-one kernels $N^{(1)}, N^{(2)}$, an analytic kernel $N^{(3)}$ on $\mathbb{D}^2$
with $s = (N^{(1)} + N^{(2)}, N^{(3)})$, nonvanishing holomorphic factors $f_1, f_2, g$ on
$\mathbb{D}^2$, and $\Xi \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$ satisfying
$\Xi(p_1)(1, p_0 f_1(p), p_0 f_2(p))^T = (g(p), f_1(p), f_2(p))^T$ on $\mathbb{D}^2$. -/
theorem procedureUW_S11 {s : KernelFn 2 × KernelFn 2} (hs : s ∈ S11Tilde) :
    ∃ (N₁ N₂ N₃ : KernelFn 2) (f₁ f₂ g : (Fin 2 → ℂ) → ℂ) (Ξ : MatricialSchur 3),
      s = (fun p q ↦ N₁ p q + N₂ p q, N₃) ∧
      IsRankOneKernel 2 N₁ ∧ IsRankOneKernel 2 N₂ ∧ IsAnalyticKernel 2 N₃ ∧
      (∃ p ∈ unitPolydisc 2, f₁ p ≠ 0) ∧ (∃ p ∈ unitPolydisc 2, f₂ p ≠ 0) ∧
      (∃ p ∈ unitPolydisc 2, g p ≠ 0) ∧
      DifferentiableOn ℂ f₁ (unitPolydisc 2) ∧ DifferentiableOn ℂ f₂ (unitPolydisc 2) ∧
      DifferentiableOn ℂ g (unitPolydisc 2) ∧
      (∀ p ∈ unitPolydisc 2, ∀ q ∈ unitPolydisc 2,
        N₁ p q = starRingEnd ℂ (f₁ q) * f₁ p ∧
        N₂ p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
        defectKernel2 (fun a b ↦ N₁ a b + N₂ a b) N₃ p q = starRingEnd ℂ (g q) * g p) ∧
      (∀ p ∈ unitPolydisc 2,
        Ξ (p 1) *ᵥ ![1, p 0 * f₁ p, p 0 * f₂ p] = ![g p, f₁ p, f₂ p]) := by
  obtain ⟨N₁, N₂, N₃, hr₁, hr₂, hN₃, hK, hs_eq⟩ := hs
  obtain ⟨f₁, hf₁_ne, hf₁_diff, hf₁_eq⟩ := isRankOneKernel_iff_exists_holomorphic_factor.mp hr₁
  obtain ⟨f₂, hf₂_ne, hf₂_diff, hf₂_eq⟩ := isRankOneKernel_iff_exists_holomorphic_factor.mp hr₂
  obtain ⟨g, hg_ne, hg_diff, hg_eq⟩ := isRankOneKernel_iff_exists_holomorphic_factor.mp hK
  have hfac : ∀ p ∈ unitPolydisc 2, ∀ q ∈ unitPolydisc 2,
      N₁ p q = starRingEnd ℂ (f₁ q) * f₁ p ∧
      N₂ p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
      defectKernel2 (fun a b ↦ N₁ a b + N₂ a b) N₃ p q = starRingEnd ℂ (g q) * g p :=
    fun p hp q hq ↦ ⟨hf₁_eq p hp q hq, hf₂_eq p hp q hq, hg_eq p hp q hq⟩
  have hpsdT := posSemidef_transpose_analyticKernel hN₃
  let v : unitPolydisc 2 → hpsdT.KolmogorovSpace := hpsdT.kolmogorovFeature
  have hv : ∀ p q : unitPolydisc 2, ⟪v q, v p⟫_ℂ = N₃ p.1 q.1 :=
    fun p q ↦ Matrix.PosSemidef.inner_kolmogorovFeature hpsdT q p
  have hgram := inner_uwInputVec2_eq_uwOutputVec2 hfac hv
  let V := lurkingContraction (uwInputVec2 f₁ f₂ v) (uwOutputVec2 f₁ f₂ g v)
  have hV : ‖V‖ ≤ 1 := norm_lurkingContraction_le hgram
  refine ⟨N₁, N₂, N₃, f₁, f₂, g, colligationTransfer V hV, hs_eq, hr₁, hr₂, hN₃,
    hf₁_ne, hf₂_ne, hg_ne, hf₁_diff, hf₂_diff, hg_diff, hfac, fun p hp ↦ ?_⟩
  exact colligationTransfer_mulVec_of_eq hV (mem_unitDisc_iff.mpr (hp 1))
    (lurkingContraction_apply hgram ⟨p, hp⟩)

end ProcedureUW

/-! ### 2. Rational Factor Recovery and Diagonal Unitary Gauge Uniqueness -/

section GaugeUniqueness

/-- Cramer-rule recovery of $(a, b, c)$ from $A (1, z_1 a, z_2 b)^T = (c, a, b)^T$ when
`lftDenominator3 A z₁ z₂ ≠ 0`. -/
theorem lft3_unique_of_mulVec_eq {A : Matrix (Fin 3) (Fin 3) ℂ} {z₁ z₂ a b c : ℂ}
    (hden : lftDenominator3 A z₁ z₂ ≠ 0)
    (h : A *ᵥ ![1, z₁ * a, z₂ * b] = ![c, a, b]) :
    a = lftGamma3 A z₁ z₂ 0 ∧ b = lftGamma3 A z₁ z₂ 1 ∧ c = lftValue3 A z₁ z₂ := by
  have hr0 : A 0 0 + A 0 1 * (z₁ * a) + A 0 2 * (z₂ * b) = c := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun h 0
  have hr1 : A 1 0 + A 1 1 * (z₁ * a) + A 1 2 * (z₂ * b) = a := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun h 1
  have hr2 : A 2 0 + A 2 1 * (z₁ * a) + A 2 2 * (z₂ * b) = b := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun h 2
  have hden_eq := lftDenominator3_eq A z₁ z₂
  have ha : a = lftGamma3 A z₁ z₂ 0 := by
    simp only [lftGamma3, Matrix.cons_val_zero]; rw [eq_div_iff hden]
    linear_combination a * hden_eq - (1 - A 2 2 * z₂) * hr1 - z₂ * A 1 2 * hr2
  have hb : b = lftGamma3 A z₁ z₂ 1 := by
    simp only [lftGamma3, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [eq_div_iff hden]
    linear_combination b * hden_eq - (1 - A 1 1 * z₁) * hr2 - z₁ * A 2 1 * hr1
  exact ⟨ha, hb, by rw [← hr0, ha, hb, lftValue3_def]⟩

/-- Rational solving of the $UW$ vector equation on $\mathbb{D}^3$: $f_1, f_2$ coincide with
$\tilde{\gamma}_1, \tilde{\gamma}_2$ and $g$ coincides with $\mathcal{G}_{\Xi(p_2)}(p_0, p_1) =
-SE(\Xi)(p)$. -/
theorem uw_factors_eq_lft (Ξ : MatricialSchur 3) {f₁ f₂ g : (Fin 3 → ℂ) → ℂ}
    (huw : ∀ p ∈ unitPolydisc 3,
      Ξ (p 2) *ᵥ ![1, p 0 * f₁ p, p 1 * f₂ p] = ![g p, f₁ p, f₂ p])
    {p : Fin 3 → ℂ} (hp : p ∈ unitPolydisc 3) :
    f₁ p = lftGamma3 (Ξ (p 2)) (p 0) (p 1) 0 ∧
      f₂ p = lftGamma3 (Ξ (p 2)) (p 0) (p 1) 1 ∧
      g p = lftValue3 (Ξ (p 2)) (p 0) (p 1) ∧
      g p = -seMap Ξ p := by
  have hden := lftDenominator3_ne_zero_of_norm_le_one
    (Ξ.norm_le_one (mem_unitDisc_iff.mpr (hp 2)))
    (mem_unitDisc_iff.mpr (hp 0)) (mem_unitDisc_iff.mpr (hp 1))
  obtain ⟨ha, hb, hc⟩ := lft3_unique_of_mulVec_eq hden (huw p hp)
  exact ⟨ha, hb, hc, by rw [seMap_def, neg_neg, hc]⟩

/-- Applying `diagGauge3 η₁ η₂ η₃` to $\Xi$ rotates $(g, f_1, f_2)$ to
$(\eta_1 g, \eta_2 f_1, \eta_3 f_2)$ in the $UW$ factor equation. -/
theorem diagGauge3_uw_eq (Ξ : MatricialSchur 3) (η₁ η₂ η₃ : Circle)
    {f₁ f₂ g : (Fin 3 → ℂ) → ℂ}
    (huw : ∀ p ∈ unitPolydisc 3,
      Ξ (p 2) *ᵥ ![1, p 0 * f₁ p, p 1 * f₂ p] = ![g p, f₁ p, f₂ p]) :
    ∀ p ∈ unitPolydisc 3,
      (Ξ.diagGauge3 η₁ η₂ η₃) (p 2) *ᵥ
        ![1, p 0 * ((η₂ : ℂ) * f₁ p), p 1 * ((η₃ : ℂ) * f₂ p)] =
        ![(η₁ : ℂ) * g p, (η₂ : ℂ) * f₁ p, (η₃ : ℂ) * f₂ p] := by
  have h2 : starRingEnd ℂ (η₂ : ℂ) * (η₂ : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj', Circle.norm_coe]; norm_num
  have h3 : starRingEnd ℂ (η₃ : ℂ) * (η₃ : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj', Circle.norm_coe]; norm_num
  intro p hp
  simp only [MatricialSchur.diagGauge3]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hright : Matrix.diagonal ![1, starRingEnd ℂ (η₂ : ℂ), starRingEnd ℂ (η₃ : ℂ)] *ᵥ
      ![1, p 0 * ((η₂ : ℂ) * f₁ p), p 1 * ((η₃ : ℂ) * f₂ p)] =
      ![1, p 0 * f₁ p, p 1 * f₂ p] := by
    ext i; rw [Matrix.mulVec_diagonal]; fin_cases i
    · simp
    · change starRingEnd ℂ (η₂ : ℂ) * (p 0 * ((η₂ : ℂ) * f₁ p)) = p 0 * f₁ p
      linear_combination p 0 * f₁ p * h2
    · change starRingEnd ℂ (η₃ : ℂ) * (p 1 * ((η₃ : ℂ) * f₂ p)) = p 1 * f₂ p
      linear_combination p 1 * f₂ p * h3
  rw [hright, huw p hp]
  ext i; rw [Matrix.mulVec_diagonal]; fin_cases i <;> rfl

private lemma half_mem_unitDisc : (1 / 2 : ℂ) ∈ unitDisc := by
  rw [mem_unitDisc_iff]; norm_num

private lemma eq_of_uw_at_point {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : ‖A‖ ≤ 1)
    {z10 z20 z11 z21 : ℂ}
    (hγ₀ : lftGamma3 A z10 z20 0 ≠ 0) (hγ₁ : lftGamma3 A z11 z21 1 ≠ 0)
    (hrel : ∀ z₁ ∈ unitDisc, ∀ z₂ ∈ unitDisc,
      (B - A) *ᵥ ![1, z₁ * lftGamma3 A z₁ z₂ 0, z₂ * lftGamma3 A z₁ z₂ 1] = 0) :
    B = A := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := B - A
  have hcol0 : ∀ i : Fin 3, M i 0 = 0 := fun i ↦ by
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      congrFun (hrel 0 zero_mem_unitDisc 0 zero_mem_unitDisc) i
  have hpoly : ∀ (i : Fin 3), ∀ z₁ ∈ unitDisc, ∀ z₂ ∈ unitDisc,
      (M i 1 * A 1 0) * z₁ + (M i 2 * A 2 0) * z₂ +
        (M i 1 * (A 1 2 * A 2 0 - A 2 2 * A 1 0) +
          M i 2 * (A 2 1 * A 1 0 - A 1 1 * A 2 0)) * z₁ * z₂ = 0 := by
    intro i z₁ hz₁ z₂ hz₂
    have hi := congrFun (hrel z₁ hz₁ z₂ hz₂) i
    change (M *ᵥ ![1, z₁ * lftGamma3 A z₁ z₂ 0, z₂ * lftGamma3 A z₁ z₂ 1]) i = 0 at hi
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hcol0 i, zero_mul, zero_add] at hi
    have hden := lftDenominator3_ne_zero_of_norm_le_one hA hz₁ hz₂
    have hmul := congrArg (· * lftDenominator3 A z₁ z₂) hi
    simp only [lftGamma3, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul] at hmul
    have h1 : M i 1 * (z₁ * (((1 - A 2 2 * z₂) * A 1 0 + z₂ * A 1 2 * A 2 0) /
          lftDenominator3 A z₁ z₂)) * lftDenominator3 A z₁ z₂ =
        M i 1 * z₁ * ((1 - A 2 2 * z₂) * A 1 0 + z₂ * A 1 2 * A 2 0) := by field_simp [hden]
    have h2 : M i 2 * (z₂ * (((1 - A 1 1 * z₁) * A 2 0 + z₁ * A 2 1 * A 1 0) /
          lftDenominator3 A z₁ z₂)) * lftDenominator3 A z₁ z₂ =
        M i 2 * z₂ * ((1 - A 1 1 * z₁) * A 2 0 + z₁ * A 2 1 * A 1 0) := by field_simp [hden]
    rw [add_mul, h1, h2] at hmul; linear_combination hmul
  have hcol12 : ∀ i : Fin 3, M i 1 = 0 ∧ M i 2 = 0 := fun i ↦ by
    have hc10 : M i 1 * A 1 0 = 0 := by
      linear_combination 2 * hpoly i (1 / 2) half_mem_unitDisc 0 zero_mem_unitDisc
    have hc01 : M i 2 * A 2 0 = 0 := by
      linear_combination 2 * hpoly i 0 zero_mem_unitDisc (1 / 2) half_mem_unitDisc
    have hc11 : M i 1 * (A 1 2 * A 2 0 - A 2 2 * A 1 0) +
        M i 2 * (A 2 1 * A 1 0 - A 1 1 * A 2 0) = 0 := by
      have h := hpoly i (1 / 2) half_mem_unitDisc (1 / 2) half_mem_unitDisc
      rw [hc10, hc01] at h; linear_combination 4 * h
    by_cases hA10 : A 1 0 = 0
    · by_cases hA20 : A 2 0 = 0
      · exact False.elim (hγ₀ (by simp [lftGamma3, hA10, hA20]))
      · have hMi2 : M i 2 = 0 := (mul_eq_zero.mp hc01).resolve_right hA20
        have hA12 : A 1 2 ≠ 0 := fun h0 ↦ hγ₀ (by simp [lftGamma3, hA10, h0])
        rw [hMi2, hA10] at hc11
        have hprod : M i 1 * (A 1 2 * A 2 0) = 0 := by linear_combination hc11
        exact ⟨(mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hA12 hA20), hMi2⟩
    · have hMi1 : M i 1 = 0 := (mul_eq_zero.mp hc10).resolve_right hA10
      by_cases hA20 : A 2 0 = 0
      · have hA21 : A 2 1 ≠ 0 := fun h0 ↦ hγ₁ (by simp [lftGamma3, hA20, h0])
        rw [hMi1, hA20] at hc11
        have hprod : M i 2 * (A 2 1 * A 1 0) = 0 := by linear_combination hc11
        exact ⟨hMi1, (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hA21 hA10)⟩
      · exact ⟨hMi1, (mul_eq_zero.mp hc01).resolve_right hA20⟩
  ext i j
  have hMij : B i j - A i j = 0 := by
    change M i j = 0; fin_cases j <;> simp [hcol0 i, (hcol12 i).1, (hcol12 i).2]
  exact sub_eq_zero.mp hMij

private lemma differentiableOn_slice_lftGamma3 (F : MatricialSchur 3) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ unitDisc) (hz₂ : z₂ ∈ unitDisc) (idx : Fin 2) :
    DifferentiableOn ℂ (fun w : ℂ ↦ lftGamma3 (F w) z₁ z₂ idx) unitDisc := by
  let ins : ℂ → (Fin 3 → ℂ) := fun w ↦ ![z₁, z₂, w]
  have hins_diff : DifferentiableOn ℂ ins unitDisc := by
    rw [differentiableOn_pi]; intro k; fin_cases k
    · exact differentiableOn_const z₁
    · exact differentiableOn_const z₂
    · exact differentiableOn_id
  have hins_maps : MapsTo ins unitDisc (unitPolydisc 3) := fun w hw k ↦ by
    fin_cases k
    · exact mem_unitDisc_iff.mp hz₁
    · exact mem_unitDisc_iff.mp hz₂
    · exact mem_unitDisc_iff.mp hw
  have hcomp : (fun w : ℂ ↦ lftGamma3 (F w) z₁ z₂ idx) =
      (fun p : Fin 3 → ℂ ↦ lftGamma3 (F (p 2)) (p 0) (p 1) idx) ∘ ins := rfl
  rw [hcomp]
  exact (differentiableOn_lftGamma3 F idx).comp hins_diff hins_maps

/-- Exact uniqueness on $\mathbb{D}$ when two Schur functions satisfy the $UW$ equation with the
same nonvanishing factors $(f_1, f_2, g)$. -/
theorem uw_unique_of_same_factors {Ξ₁ Ξ₂ : MatricialSchur 3}
    {f₁ f₂ g : (Fin 3 → ℂ) → ℂ}
    (hf₁_ne : ∃ p ∈ unitPolydisc 3, f₁ p ≠ 0) (hf₂_ne : ∃ p ∈ unitPolydisc 3, f₂ p ≠ 0)
    (huw₁ : ∀ p ∈ unitPolydisc 3,
      Ξ₁ (p 2) *ᵥ ![1, p 0 * f₁ p, p 1 * f₂ p] = ![g p, f₁ p, f₂ p])
    (huw₂ : ∀ p ∈ unitPolydisc 3,
      Ξ₂ (p 2) *ᵥ ![1, p 0 * f₁ p, p 1 * f₂ p] = ![g p, f₁ p, f₂ p]) :
    Set.EqOn Ξ₂ Ξ₁ unitDisc := by
  obtain ⟨p₁, hp₁, hfp₁⟩ := hf₁_ne
  obtain ⟨p₂, hp₂, hfp₂⟩ := hf₂_ne
  have hγ₀_p₁ : lftGamma3 (Ξ₁ (p₁ 2)) (p₁ 0) (p₁ 1) 0 ≠ 0 :=
    (uw_factors_eq_lft Ξ₁ huw₁ hp₁).1 ▸ hfp₁
  have hγ₁_p₂ : lftGamma3 (Ξ₁ (p₂ 2)) (p₂ 0) (p₂ 1) 1 ≠ 0 :=
    (uw_factors_eq_lft Ξ₁ huw₁ hp₂).2.1 ▸ hfp₂
  let φ₁ : ℂ → ℂ := fun w ↦ lftGamma3 (Ξ₁ w) (p₁ 0) (p₁ 1) 0
  let φ₂ : ℂ → ℂ := fun w ↦ lftGamma3 (Ξ₁ w) (p₂ 0) (p₂ 1) 1
  have hφ₁_an : AnalyticOnNhd ℂ φ₁ unitDisc :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_unitDisc).mpr
      (differentiableOn_slice_lftGamma3 Ξ₁
        (mem_unitDisc_iff.mpr (hp₁ 0)) (mem_unitDisc_iff.mpr (hp₁ 1)) 0)
  have hφ₂_an : AnalyticOnNhd ℂ φ₂ unitDisc :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_unitDisc).mpr
      (differentiableOn_slice_lftGamma3 Ξ₁
        (mem_unitDisc_iff.mpr (hp₂ 0)) (mem_unitDisc_iff.mpr (hp₂ 1)) 1)
  have hpt : ∀ w ∈ unitDisc, φ₁ w ≠ 0 → φ₂ w ≠ 0 → Ξ₂ w = Ξ₁ w := by
    intro w hw hφ₁w hφ₂w
    refine eq_of_uw_at_point (Ξ₁.norm_le_one hw) hφ₁w hφ₂w fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have hp : (![z₁, z₂, w] : Fin 3 → ℂ) ∈ unitPolydisc 3 := fun k ↦ by
      fin_cases k
      · exact mem_unitDisc_iff.mp hz₁
      · exact mem_unitDisc_iff.mp hz₂
      · exact mem_unitDisc_iff.mp hw
    obtain ⟨hf1_eq, hf2_eq, _, _⟩ := uw_factors_eq_lft Ξ₁ huw₁ hp
    have hdiff_vec : (Ξ₂ w - Ξ₁ w) *ᵥ
        ![1, z₁ * f₁ ![z₁, z₂, w], z₂ * f₂ ![z₁, z₂, w]] = 0 := by
      rw [Matrix.sub_mulVec]
      have h1 := huw₁ ![z₁, z₂, w] hp; have h2 := huw₂ ![z₁, z₂, w] hp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      rw [h1, h2, sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hf1_eq hf2_eq
    rwa [← hf1_eq, ← hf2_eq]
  have hpre : IsPreconnected unitDisc := (convex_ball (0 : ℂ) 1).isPreconnected
  have hall_entry : ∀ (i j : Fin 3), ∀ w ∈ unitDisc, Ξ₂ w i j - Ξ₁ w i j = 0 := by
    intro i j
    let m : ℂ → ℂ := fun w ↦ Ξ₂ w i j - Ξ₁ w i j
    have hm_an : AnalyticOnNhd ℂ m unitDisc :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_unitDisc).mpr
        ((Ξ₂.entry_differentiableOn i j).sub (Ξ₁.entry_differentiableOn i j))
    have hprod2 : ∀ w ∈ unitDisc, (m w * φ₁ w) * φ₂ w = 0 := fun w hw ↦ by
      by_cases h1 : φ₁ w = 0
      · simp [h1]
      · by_cases h2 : φ₂ w = 0
        · simp [h2]
        · simp [m, hpt w hw h1 h2]
    have hprod1 : ∀ w ∈ unitDisc, m w * φ₁ w = 0 := by
      rcases (hm_an.mul hφ₁_an).eq_zero_or_eq_zero_of_mul_eq_zero hφ₂_an hprod2 hpre with h | h
      · exact h
      · exact absurd (h (p₂ 2) (mem_unitDisc_iff.mpr (hp₂ 2))) hγ₁_p₂
    rcases hm_an.eq_zero_or_eq_zero_of_mul_eq_zero hφ₁_an hprod1 hpre with h | h
    · exact h
    · exact absurd (h (p₁ 2) (mem_unitDisc_iff.mpr (hp₁ 2))) hγ₀_p₁
  intro w hw; ext i j; exact sub_eq_zero.mp (hall_entry i j w hw)

/-- Any rank-one kernel factorization $K(p, q) = \overline{f(q)} f(p)$ on $\mathbb{D}^3$ has a
nonvanishing point on $\mathbb{D}^3$. -/
theorem exists_ne_zero_of_rankOne_factor {K : KernelFn 3} (hr : IsRankOneKernel 3 K)
    {f : (Fin 3 → ℂ) → ℂ}
    (hfac : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3, K p q = starRingEnd ℂ (f q) * f p) :
    ∃ p ∈ unitPolydisc 3, f p ≠ 0 := by
  obtain ⟨h, ⟨p₀, hp₀, hp₀_ne⟩, _, h_eq⟩ := isRankOneKernel_iff_exists_holomorphic_factor.mp hr
  refine ⟨p₀, hp₀, fun hf0 ↦ ?_⟩
  have heq := (h_eq p₀ hp₀ p₀ hp₀).symm.trans (hfac p₀ hp₀ p₀ hp₀)
  rw [hf0, mul_zero] at heq; exact mul_ne_zero (by simp [hp₀_ne]) hp₀_ne heq

/-- **Diagonal Unitary Gauge Uniqueness (Factor Form)**: any two Schur functions $\Xi_1, \Xi_2$
satisfying the $UW$ equations on $\mathbb{D}^3$ for rank-one factorizations of the same triple
$t \in \tilde{\mathcal{R}}_{11}$ differ on $\mathbb{D}$ by `diagGauge3 η₁ η₂ η₃` for some
$\eta_1, \eta_2, \eta_3 \in \mathbb{T}$. -/
theorem uw_gauge_unique_of_factors {t : KernelFn 3 × KernelFn 3 × KernelFn 3} (ht : t ∈ R11Tilde)
    {f₁ f₂ g f₁' f₂' g' : (Fin 3 → ℂ) → ℂ} {Ξ₁ Ξ₂ : MatricialSchur 3}
    (hfac₁ : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      t.1 p q = starRingEnd ℂ (f₁ q) * f₁ p ∧
      t.2.1 p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
      defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (g q) * g p)
    (hfac₂ : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      t.1 p q = starRingEnd ℂ (f₁' q) * f₁' p ∧
      t.2.1 p q = starRingEnd ℂ (f₂' q) * f₂' p ∧
      defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (g' q) * g' p)
    (huw₁ : ∀ p ∈ unitPolydisc 3,
      Ξ₁ (p 2) *ᵥ ![1, p 0 * f₁ p, p 1 * f₂ p] = ![g p, f₁ p, f₂ p])
    (huw₂ : ∀ p ∈ unitPolydisc 3,
      Ξ₂ (p 2) *ᵥ ![1, p 0 * f₁' p, p 1 * f₂' p] = ![g' p, f₁' p, f₂' p]) :
    ∃ η₁ η₂ η₃ : Circle, Set.EqOn Ξ₂ (Ξ₁.diagGauge3 η₁ η₂ η₃) unitDisc := by
  obtain ⟨⟨_, _, _, hK⟩, hr₁, hr₂⟩ := ht
  have hf₁_ne := exists_ne_zero_of_rankOne_factor hr₁ fun p hp q hq ↦ (hfac₁ p hp q hq).1
  have hf₂_ne := exists_ne_zero_of_rankOne_factor hr₂ fun p hp q hq ↦ (hfac₁ p hp q hq).2.1
  have hg_ne := exists_ne_zero_of_rankOne_factor hK fun p hp q hq ↦ (hfac₁ p hp q hq).2.2
  have hf₁'_ne := exists_ne_zero_of_rankOne_factor hr₁ fun p hp q hq ↦ (hfac₂ p hp q hq).1
  have hf₂'_ne := exists_ne_zero_of_rankOne_factor hr₂ fun p hp q hq ↦ (hfac₂ p hp q hq).2.1
  obtain ⟨η₁, hη₁, -⟩ := exists_unique_circle_smul_eq_of_star_mul_eq hg_ne fun p hp q hq ↦
    (hfac₂ p hp q hq).2.2.symm.trans (hfac₁ p hp q hq).2.2
  obtain ⟨η₂, hη₂, -⟩ := exists_unique_circle_smul_eq_of_star_mul_eq hf₁_ne fun p hp q hq ↦
    (hfac₂ p hp q hq).1.symm.trans (hfac₁ p hp q hq).1
  obtain ⟨η₃, hη₃, -⟩ := exists_unique_circle_smul_eq_of_star_mul_eq hf₂_ne fun p hp q hq ↦
    (hfac₂ p hp q hq).2.1.symm.trans (hfac₁ p hp q hq).2.1
  refine ⟨η₁, η₂, η₃, uw_unique_of_same_factors hf₁'_ne hf₂'_ne ?_ huw₂⟩
  intro p hp
  have h1 := diagGauge3_uw_eq Ξ₁ η₁ η₂ η₃ huw₁ p hp
  rwa [← hη₁ p hp, ← hη₂ p hp, ← hη₃ p hp] at h1

/-- **Diagonal Unitary Gauge Uniqueness (Hilbert-Space Realization Form)**: for any
$t \in \tilde{\mathcal{R}}_{11}$, any two rank-one factorizations $(f_1, f_2, g)$ and
$(f_1', f_2', g')$, and any two Hilbert-space realizations $(H_1, v_1)$ and $(H_2, v_2)$ of
$N^{(3)}$, `uwTransfer hfac₂ hv₂` and `uwTransfer hfac₁ hv₁` differ on $\mathbb{D}$ by
`diagGauge3 η₁ η₂ η₃` for some $\eta_1, \eta_2, \eta_3 \in \mathbb{T}$. -/
theorem uw_gauge_unique {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {t : KernelFn 3 × KernelFn 3 × KernelFn 3} (ht : t ∈ R11Tilde)
    {f₁ f₂ g f₁' f₂' g' : (Fin 3 → ℂ) → ℂ}
    {v₁ : unitPolydisc 3 → H₁} {v₂ : unitPolydisc 3 → H₂}
    (hfac₁ : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      t.1 p q = starRingEnd ℂ (f₁ q) * f₁ p ∧
      t.2.1 p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
      defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (g q) * g p)
    (hfac₂ : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      t.1 p q = starRingEnd ℂ (f₁' q) * f₁' p ∧
      t.2.1 p q = starRingEnd ℂ (f₂' q) * f₂' p ∧
      defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (g' q) * g' p)
    (hv₁ : ∀ p q : unitPolydisc 3, ⟪v₁ q, v₁ p⟫_ℂ = t.2.2 p.1 q.1)
    (hv₂ : ∀ p q : unitPolydisc 3, ⟪v₂ q, v₂ p⟫_ℂ = t.2.2 p.1 q.1) :
    ∃ η₁ η₂ η₃ : Circle,
      Set.EqOn (uwTransfer hfac₂ hv₂)
        ((uwTransfer hfac₁ hv₁).diagGauge3 η₁ η₂ η₃) unitDisc :=
  uw_gauge_unique_of_factors ht hfac₁ hfac₂
    (fun _ hp ↦ uwTransfer_mulVec hfac₁ hv₁ hp)
    (fun _ hp ↦ uwTransfer_mulVec hfac₂ hv₂ hp)

end GaugeUniqueness

end Papers.arxiv_2511_01648
