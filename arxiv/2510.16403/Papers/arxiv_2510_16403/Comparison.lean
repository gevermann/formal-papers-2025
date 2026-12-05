module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Phuc Nguyen, Thai-Hung Nguyen,
   Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, Trung-Hieu Huynh, "Applications of optimal error
   bounds for some generalized two-step iterative processes in Banach spaces", arXiv:2510.16403
   (v1), https://arxiv.org/abs/2510.16403. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16403.OptimalBoundsIG
public import Papers.arxiv_2510_16403.OptimalBoundsG

/-!
# Convergence-Rate Comparison Theorems for Generalized Two-Step Iterative Processes

Error-bound inequalities, strong convergence results, and convergence-rate comparison theorems
comparing the generalized Ishikawa process `(IG)`, the generalized two-step process `(G)`, the
improved Ishikawa process `(I)`, and the modified Ishikawa process `(IM)` on convex invariant
subsets of real normed spaces, verified under standard Lean axioms.

## Main declarations

- `ishikawaIterI_norm_sub_le`, `tendsto_ishikawaIterI_of_not_summable`: upper error bound and
  strong convergence for `(I)`.
- `ishikawaIterIM_norm_sub_le`, `tendsto_ishikawaIterIM_of_not_summable`: upper error bound and
  strong convergence for `(IM)`.
- `lowerBoundI_mul_le_ishikawaIterI_norm_sub`: explicit lower error bound $\mathcal{L}_n^I$ for
  `(I)`.
- `lowerBoundIM_mul_le_ishikawaIterIM_norm_sub`: explicit lower error bound $\mathcal{L}_n^{IM}$
  for `(IM)`.
- `ishikawaIterIGLowerBound`, `ishikawaIterIGLowerBound_def`,
  `ishikawaIterIGLowerBound_eq_lowerBoundG`,
  `ishikawaIterIGLowerBound_mul_le_ishikawaIterIG_norm_sub`: explicit lower error bound for
  `(IG)` with $T_1 \in \mathcal{N}_{\kappa_1,\alpha_1}(\Omega)$ and
  $T_2 \in \mathcal{N}_{\alpha_2}(\Omega)$.
- `ishikawaIterIG_convergesFasterThan_ishikawaIterI`, `theorem_4_2_IG_faster_than_I`: Theorem 4.2
  (`\label{theo-IG-and-I}`), establishing strong convergence and faster convergence of `(IG)` over
  `(I)`.
- `ishikawaIterIG_convergesFasterThan_ishikawaIterIM`, `theorem_4_3_IG_faster_than_IM`:
  Theorem 4.3 (`\label{theo-IG-and-IM}`), establishing strong convergence and faster convergence
  of `(IG)` over `(IM)`.
- `generalizedIterG_convergesFasterThan_ishikawaIterI`,
  `generalizedIterG_convergesFasterThan_ishikawaIterIM`: Theorem 4.4 (`OEB-2024-final.tex`
  lines 543–556), establishing that `(G)` converges faster than `(I)` and `(IM)`.
- `tendsto_prod_ratio_aStar_zero_iff`, `tendsto_prod_ratio_bStar_zero_iff`,
  `generalizedIterG_convergesFasterThan_ishikawaIterIG`: Theorem 4.5 (`OEB-2024-final.tex`
  lines 577–623), including the product-divergence equivalences `\eqref{conv-2.3.1}` and
  `\eqref{conv-2.3.2}` and faster convergence of `(G)` over `(IG)`.

## Source correspondence

- `OEB-2024-final.tex` Section 4.1 (lines 441–518): Theorem 4.2 (`\label{theo-IG-and-I}`) and
  Theorem 4.3 (`\label{theo-IG-and-IM}`).
- `OEB-2024-final.tex` Section 4.2 (lines 520–571): Theorem 4.4 (lines 543–556).
- `OEB-2024-final.tex` Section 4.3 (lines 574–623): Theorem 4.5 (lines 577–623).
-/

public section

namespace Papers.arxiv_2510_16403

open Filter Function Set
open scoped BigOperators Topology

section ErrorBoundEstimates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Upper error bound for the improved Ishikawa iteration `(I)`
(`OEB-2024-final.tex` line 460). -/
theorem ishikawaIterI_norm_sub_le {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} {T₁ T₂ : X → X}
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar) (n : ℕ) :
    ‖ishikawaIterI T₁ T₂ a b x₀ (n + 1) - xStar‖ ≤
      (∏ k ∈ Finset.range (n + 1),
        (1 - (1 - α₂) * b k - α₂ * (1 - α₁) * a k * b k)) * ‖x₀ - xStar‖ := by
  obtain ⟨hα₁0, hα₁1, hmap₁, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₁
  obtain ⟨hα₂0, _, hmap₂, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₂
  have hT₁κ : IsKappaAlphaNonexpansiveOn Ω 0 α₁ T₁ := (isAlphaNonexpansiveOn_def Ω α₁ T₁) ▸ hT₁
  have hfac_nn : ∀ k, 0 ≤ 1 - (1 - α₂) * b k - α₂ * (1 - α₁) * a k * b k := fun k ↦ by
    have h1 : 0 ≤ α₂ * b k * (1 - (1 - α₁) * a k) :=
      mul_nonneg (mul_nonneg hα₂0 (hb k).1) (by nlinarith [hα₁0, hα₁1, (ha k).1, (ha k).2])
    linarith [(hb k).2]
  have hstep : ∀ k,
      ‖ishikawaIterI T₁ T₂ a b x₀ (k + 1) - xStar‖ ≤
        (1 - (1 - α₂) * b k - α₂ * (1 - α₁) * a k * b k) *
          ‖ishikawaIterI T₁ T₂ a b x₀ k - xStar‖ := fun k ↦ by
    set xk := ishikawaIterI T₁ T₂ a b x₀ k
    set yk := krasnoselskiiAvg (a k) T₁ xk
    have hxk : xk ∈ Ω := ishikawaIterI_mem hΩ hmap₁ hmap₂ ha hb hx₀ k
    have hyk : yk ∈ Ω := mapsTo_krasnoselskiiAvg hΩ hmap₁ (ha k) hxk
    have hy_est := norm_krasnoselskiiAvg_sub_fixedPt_le hT₁κ hxStarΩ hxStar₁ (ha k) hxk
    have htri := norm_add_le ((1 - b k) • (xk - xStar)) (b k • (T₂ yk - xStar))
    rw [show (1 - b k) • (xk - xStar) + b k • (T₂ yk - xStar) =
          ishikawaIterI T₁ T₂ a b x₀ (k + 1) - xStar by
        rw [ishikawaIterI_succ, ← krasnoselskiiAvg_apply]; module,
      norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hb k).2),
      Real.norm_of_nonneg (hb k).1] at htri
    have hbT₂ : b k * ‖T₂ yk - xStar‖ ≤
        b k * (α₂ * ((1 - (1 - α₁) * a k) * ‖xk - xStar‖)) :=
      mul_le_mul_of_nonneg_left
        ((hT₂.norm_sub_fixedPt_le hxStarΩ hxStar₂ hyk).trans
          (mul_le_mul_of_nonneg_left hy_est hα₂0)) (hb k).1
    linarith [show (1 - (1 - α₂) * b k - α₂ * (1 - α₁) * a k * b k) * ‖xk - xStar‖ =
      (1 - b k) * ‖xk - xStar‖ + b k * (α₂ * ((1 - (1 - α₁) * a k) * ‖xk - xStar‖)) by ring]
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.prod_singleton]; simpa [ishikawaIterI_zero] using hstep 0
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact (hstep (n + 1)).trans
      ((mul_le_mul_of_nonneg_left ih (hfac_nn (n + 1))).trans_eq (by ring))

/-- Strong convergence of `(I)` to a common fixed point $x^*$ under series divergence
(`OEB-2024-final.tex` line 460). -/
theorem tendsto_ishikawaIterI_of_not_summable {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} {T₁ T₂ : X → X}
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    (hdiv : ¬ Summable (fun k ↦ (1 - α₂) * b k + α₂ * (1 - α₁) * a k * b k)) :
    Tendsto (ishikawaIterI T₁ T₂ a b x₀) atTop (nhds xStar) := by
  obtain ⟨hα₁0, hα₁1, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₁
  obtain ⟨hα₂0, hα₂1, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₂
  let f : ℕ → ℝ := fun k ↦ 1 - (1 - α₂) * b k - α₂ * (1 - α₁) * a k * b k
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ by
    have h1 : 0 ≤ α₂ * b k * (1 - (1 - α₁) * a k) :=
      mul_nonneg (mul_nonneg hα₂0 (hb k).1) (by nlinarith [hα₁0, hα₁1, (ha k).1, (ha k).2])
    dsimp [f]; linarith [(hb k).2]
  have hf1 : ∀ k, f k ≤ 1 := fun k ↦ by
    have h1 : 0 ≤ (1 - α₂) * b k := mul_nonneg (sub_nonneg.mpr hα₂1) (hb k).1
    have h2 : 0 ≤ α₂ * (1 - α₁) * a k * b k :=
      mul_nonneg (mul_nonneg (mul_nonneg hα₂0 (sub_nonneg.mpr hα₁1)) (ha k).1) (hb k).1
    dsimp [f]; linarith
  have hprod := tendsto_prod_range_succ_zero_of_not_summable_sub hf0 hf1
    (fun hsum ↦ hdiv (hsum.congr fun k ↦ by dsimp [f]; ring))
  rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (ishikawaIterI_norm_sub_le hΩ hT₁ hT₂ ha hb hx₀ hxStarΩ hxStar₁ hxStar₂)
    (by simpa using hprod.mul_const ‖x₀ - xStar‖)

/-- Upper error bound for the modified Ishikawa iteration `(IM)`
(`OEB-2024-final.tex` line 498). -/
theorem ishikawaIterIM_norm_sub_le {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} {T₁ T₂ : X → X}
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar) (n : ℕ) :
    ‖ishikawaIterIM T₁ T₂ a b x₀ (n + 1) - xStar‖ ≤
      (∏ k ∈ Finset.range (n + 1),
        ((1 - (1 - α₁) * a k) * (1 - (1 - α₂) * b k))) * ‖x₀ - xStar‖ := by
  obtain ⟨hα₁0, hα₁1, hmap₁, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₁
  obtain ⟨hα₂0, hα₂1, hmap₂, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₂
  have hT₁κ : IsKappaAlphaNonexpansiveOn Ω 0 α₁ T₁ := (isAlphaNonexpansiveOn_def Ω α₁ T₁) ▸ hT₁
  have hT₂κ : IsKappaAlphaNonexpansiveOn Ω 0 α₂ T₂ := (isAlphaNonexpansiveOn_def Ω α₂ T₂) ▸ hT₂
  have hfac_nn : ∀ k, 0 ≤ (1 - (1 - α₁) * a k) * (1 - (1 - α₂) * b k) := fun k ↦
    mul_nonneg (by nlinarith [hα₁0, hα₁1, (ha k).1, (ha k).2])
      (by nlinarith [hα₂0, hα₂1, (hb k).1, (hb k).2])
  have hstep : ∀ k,
      ‖ishikawaIterIM T₁ T₂ a b x₀ (k + 1) - xStar‖ ≤
        ((1 - (1 - α₁) * a k) * (1 - (1 - α₂) * b k)) *
          ‖ishikawaIterIM T₁ T₂ a b x₀ k - xStar‖ := fun k ↦ by
    have hxk := ishikawaIterIM_mem hΩ hmap₁ hmap₂ ha hb hx₀ k
    rw [ishikawaIterIM_succ, mul_comm (1 - (1 - α₁) * a k), mul_assoc]
    exact (norm_krasnoselskiiAvg_sub_fixedPt_le hT₂κ hxStarΩ hxStar₂ (hb k)
        (mapsTo_krasnoselskiiAvg hΩ hmap₁ (ha k) hxk)).trans
      (mul_le_mul_of_nonneg_left
        (norm_krasnoselskiiAvg_sub_fixedPt_le hT₁κ hxStarΩ hxStar₁ (ha k) hxk)
        (by nlinarith [hα₂0, hα₂1, (hb k).1, (hb k).2]))
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.prod_singleton]; simpa [ishikawaIterIM_zero] using hstep 0
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact (hstep (n + 1)).trans
      ((mul_le_mul_of_nonneg_left ih (hfac_nn (n + 1))).trans_eq (by ring))

/-- Strong convergence of `(IM)` to a common fixed point $x^*$ under series divergence
(`OEB-2024-final.tex` line 498). -/
theorem tendsto_ishikawaIterIM_of_not_summable {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} {T₁ T₂ : X → X}
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    (hdiv : ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k)) :
    Tendsto (ishikawaIterIM T₁ T₂ a b x₀) atTop (nhds xStar) := by
  obtain ⟨hα₁0, hα₁1, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₁
  obtain ⟨hα₂0, hα₂1, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₂
  let u : ℕ → ℝ := fun k ↦ (1 - α₁) * a k
  let v : ℕ → ℝ := fun k ↦ (1 - α₂) * b k
  let f : ℕ → ℝ := fun k ↦ (1 - u k) * (1 - v k)
  have hu : ∀ k, u k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨mul_nonneg (sub_nonneg.mpr hα₁1) (ha k).1, by nlinarith [hα₁0, hα₁1, (ha k).1, (ha k).2]⟩
  have hv : ∀ k, v k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨mul_nonneg (sub_nonneg.mpr hα₂1) (hb k).1, by nlinarith [hα₂0, hα₂1, (hb k).1, (hb k).2]⟩
  have hf1 : ∀ k, f k ≤ 1 := fun k ↦ by nlinarith [(hu k).1, (hu k).2, (hv k).1, (hv k).2]
  have hprod := tendsto_prod_range_succ_zero_of_not_summable_sub
    (fun k ↦ mul_nonneg (sub_nonneg.mpr (hu k).2) (sub_nonneg.mpr (hv k).2)) hf1 fun hsum ↦ hdiv <|
      Summable.of_nonneg_of_le (fun k ↦ add_nonneg (hu k).1 (hv k).1)
        (fun k ↦ by linarith [(one_sub_mul_bounds_of_mem_Icc (hu k) (hv k)).1]) (hsum.mul_left 2)
  rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (ishikawaIterIM_norm_sub_le hΩ hT₁ hT₂ ha hb hx₀ hxStarΩ hxStar₁ hxStar₂)
    (by simpa using hprod.mul_const ‖x₀ - xStar‖)

/-- Lower error bound $\mathcal{L}_n^I$ for `(I)` (equation 4.5). -/
theorem lowerBoundI_mul_le_ishikawaIterI_norm_sub {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} {T₁ T₂ : X → X}
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    (hnonneg : ∀ k, 0 ≤ 1 - b k - α₂ * b k * (1 - (1 - α₁) * a k)) (n : ℕ) :
    lowerBoundI α₁ α₂ a b n * ‖x₀ - xStar‖ ≤
      ‖ishikawaIterI T₁ T₂ a b x₀ (n + 1) - xStar‖ := by
  obtain ⟨_, _, hmap₁, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₁
  obtain ⟨hα₂0, _, hmap₂, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₂
  have hT₁κ : IsKappaAlphaNonexpansiveOn Ω 0 α₁ T₁ := (isAlphaNonexpansiveOn_def Ω α₁ T₁) ▸ hT₁
  have hstep : ∀ k,
      (1 - b k - α₂ * b k * (1 - (1 - α₁) * a k)) *
        ‖ishikawaIterI T₁ T₂ a b x₀ k - xStar‖ ≤
          ‖ishikawaIterI T₁ T₂ a b x₀ (k + 1) - xStar‖ := fun k ↦ by
    set xk := ishikawaIterI T₁ T₂ a b x₀ k
    set yk := krasnoselskiiAvg (a k) T₁ xk
    have hxk : xk ∈ Ω := ishikawaIterI_mem hΩ hmap₁ hmap₂ ha hb hx₀ k
    have hyk : yk ∈ Ω := mapsTo_krasnoselskiiAvg hΩ hmap₁ (ha k) hxk
    have hy_est := norm_krasnoselskiiAvg_sub_fixedPt_le hT₁κ hxStarΩ hxStar₁ (ha k) hxk
    have htri := norm_add_le (ishikawaIterI T₁ T₂ a b x₀ (k + 1) - xStar)
      (-(b k • (T₂ yk - xStar)))
    rw [show (ishikawaIterI T₁ T₂ a b x₀ (k + 1) - xStar) + -(b k • (T₂ yk - xStar)) =
          (1 - b k) • (xk - xStar) by
        rw [ishikawaIterI_succ, ← krasnoselskiiAvg_apply]; module,
      norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hb k).2),
      Real.norm_of_nonneg (hb k).1] at htri
    have hbT₂ : b k * ‖T₂ yk - xStar‖ ≤
        b k * (α₂ * ((1 - (1 - α₁) * a k) * ‖xk - xStar‖)) :=
      mul_le_mul_of_nonneg_left
        ((hT₂.norm_sub_fixedPt_le hxStarΩ hxStar₂ hyk).trans
          (mul_le_mul_of_nonneg_left hy_est hα₂0)) (hb k).1
    linarith [show (1 - b k - α₂ * b k * (1 - (1 - α₁) * a k)) * ‖xk - xStar‖ =
      (1 - b k) * ‖xk - xStar‖ - b k * (α₂ * ((1 - (1 - α₁) * a k) * ‖xk - xStar‖)) by ring]
  induction n with
  | zero =>
    rw [lowerBoundI_def, Finset.range_one, Finset.prod_singleton]
    simpa [ishikawaIterI_zero] using hstep 0
  | succ n ih =>
    rw [lowerBoundI_def, Finset.prod_range_succ, ← lowerBoundI_def]
    exact ((mul_le_mul_of_nonneg_left ih (hnonneg (n + 1))).trans_eq' (by ring)).trans
      (hstep (n + 1))

/-- Lower error bound $\mathcal{L}_n^{IM}$ for `(IM)` (equation 4.8). -/
theorem lowerBoundIM_mul_le_ishikawaIterIM_norm_sub {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} {T₁ T₂ : X → X}
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    (ha_nn : ∀ k, 0 ≤ 1 - (1 + α₁) * a k) (hb_nn : ∀ k, 0 ≤ 1 - (1 + α₂) * b k) (n : ℕ) :
    lowerBoundIM α₁ α₂ a b n * ‖x₀ - xStar‖ ≤
      ‖ishikawaIterIM T₁ T₂ a b x₀ (n + 1) - xStar‖ := by
  obtain ⟨_, _, hmap₁, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₁
  obtain ⟨_, _, hmap₂, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₂
  have hT₁κ : IsKappaAlphaNonexpansiveOn Ω 0 α₁ T₁ := (isAlphaNonexpansiveOn_def Ω α₁ T₁) ▸ hT₁
  have hT₂κ : IsKappaAlphaNonexpansiveOn Ω 0 α₂ T₂ := (isAlphaNonexpansiveOn_def Ω α₂ T₂) ▸ hT₂
  have hstep : ∀ k,
      ((1 - (1 + α₁) * a k) * (1 - (1 + α₂) * b k)) *
        ‖ishikawaIterIM T₁ T₂ a b x₀ k - xStar‖ ≤
          ‖ishikawaIterIM T₁ T₂ a b x₀ (k + 1) - xStar‖ := fun k ↦ by
    have hxk := ishikawaIterIM_mem hΩ hmap₁ hmap₂ ha hb hx₀ k
    rw [ishikawaIterIM_succ, mul_comm (1 - (1 + α₁) * a k), mul_assoc]
    exact (mul_le_mul_of_nonneg_left
        (le_norm_krasnoselskiiAvg_sub_fixedPt hT₁κ hxStarΩ hxStar₁ (ha k) hxk) (hb_nn k)).trans
      (le_norm_krasnoselskiiAvg_sub_fixedPt hT₂κ hxStarΩ hxStar₂ (hb k)
        (mapsTo_krasnoselskiiAvg hΩ hmap₁ (ha k) hxk))
  induction n with
  | zero =>
    rw [lowerBoundIM_def, Finset.range_one, Finset.prod_singleton]
    simpa [ishikawaIterIM_zero] using hstep 0
  | succ n ih =>
    rw [lowerBoundIM_def, Finset.prod_range_succ, ← lowerBoundIM_def]
    exact ((mul_le_mul_of_nonneg_left ih
      (mul_nonneg (ha_nn (n + 1)) (hb_nn (n + 1)))).trans_eq' (by ring)).trans (hstep (n + 1))

/-- Lower error bound sequence $\prod_{k=0}^n [1 - (1 + \alpha_1) a_k][\kappa_1 - (\kappa_1 +
\alpha_2) b_k]$ for `(IG)` when $T_1 \in \mathcal{N}_{\kappa_1,\alpha_1}(\Omega)$ and
$T_2 \in \mathcal{N}_{\alpha_2}(\Omega)$ (denominator of equation 4.14). -/
def ishikawaIterIGLowerBound (κ₁ α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), ((1 - (1 + α₁) * a k) * (κ₁ - (κ₁ + α₂) * b k))

/-- Definitional equality for `ishikawaIterIGLowerBound`. -/
theorem ishikawaIterIGLowerBound_def (κ₁ α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    ishikawaIterIGLowerBound κ₁ α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), ((1 - (1 + α₁) * a k) * (κ₁ - (κ₁ + α₂) * b k)) := by
  rfl

/-- Identification of `ishikawaIterIGLowerBound` with `lowerBoundG 1 κ₁ α₁ α₂`. -/
theorem ishikawaIterIGLowerBound_eq_lowerBoundG (κ₁ α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    ishikawaIterIGLowerBound κ₁ α₁ α₂ a b n = lowerBoundG 1 κ₁ α₁ α₂ a b n := by
  rw [ishikawaIterIGLowerBound_def, lowerBoundG_def]

/-- Lower error bound `ishikawaIterIGLowerBound` for `(IG)` when
$T_1 \in \mathcal{N}_{\kappa_1,\alpha_1}(\Omega)$ and $T_2 \in \mathcal{N}_{\alpha_2}(\Omega)$. -/
theorem ishikawaIterIGLowerBound_mul_le_ishikawaIterIG_norm_sub {Ω : Set X} (hΩ : Convex ℝ Ω)
    {κ₁ α₁ α₂ : ℝ} {T₁ T₂ : X → X}
    (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    (ha_nn : ∀ k, 0 ≤ 1 - (1 + α₁) * a k) (hb_nn : ∀ k, 0 ≤ κ₁ - (κ₁ + α₂) * b k) (n : ℕ) :
    ishikawaIterIGLowerBound κ₁ α₁ α₂ a b n * ‖x₀ - xStar‖ ≤
      ‖ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar‖ := by
  rw [ishikawaIterIGLowerBound_eq_lowerBoundG]
  exact lowerBoundG_mul_le_ishikawaIterIG_norm_sub_of_nonneg hΩ hT₁ hT₂ ha hb ha_nn hb_nn
    hxStarΩ hxStar₁ hxStar₂ hx₀ n

end ErrorBoundEstimates

section ComparisonTheorems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem log_upperBoundIG_factor_le {α₁ α₂ ak bk : ℝ}
    (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hak : ak ∈ Icc (0 : ℝ) 1)
    (hpos : 0 < (1 - (1 - α₁) * ak) * (α₁ + (α₂ - α₁) * bk)) :
    Real.log ((1 - (1 - α₁) * ak) * (α₁ + (α₂ - α₁) * bk)) ≤
      -(1 - α₁) * ak + ((α₁ + (α₂ - α₁) * bk) - 1) := by
  set p₁ : ℝ := 1 - (1 - α₁) * ak
  set p₂ : ℝ := α₁ + (α₂ - α₁) * bk
  have hp₁0 : 0 ≤ p₁ := by nlinarith [hα₁.1, hα₁.2, hak.1, hak.2]
  have hp₁_pos : 0 < p₁ := by
    by_contra hle; push Not at hle
    have : p₁ * p₂ = 0 := mul_eq_zero_of_left (le_antisymm hle hp₁0) p₂
    linarith
  have hp₂_pos : 0 < p₂ := by
    by_contra hle; push Not at hle
    nlinarith
  rw [Real.log_mul hp₁_pos.ne' hp₂_pos.ne']
  have h1 : Real.log p₁ ≤ -(1 - α₁) * ak := by
    have hp₁_eq : p₁ = 1 + (-(1 - α₁) * ak) := by dsimp [p₁]; ring
    rw [hp₁_eq]; exact log_one_add_le (by linarith [hp₁_pos, hp₁_eq])
  have h2 : Real.log p₂ ≤ p₂ - 1 := by
    have hp₂_eq : p₂ = 1 + (p₂ - 1) := by ring
    rw [hp₂_eq]; simpa [← hp₂_eq] using log_one_add_le (x := p₂ - 1) (by linarith [hp₂_pos])
  linarith

private theorem tendsto_ishikawaIterIG_of_case {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Icc (0 : ℝ) 1)
    {T₁ T₂ : X → X} (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    (hcase : (α₂ < 1 ∧ ¬ Summable b) ∨
      (α₁ < 1 ∧ α₂ = 1 ∧ ¬ Summable (fun k ↦ a k - b k + 1))) :
    Tendsto (ishikawaIterIG T₁ T₂ a b x₀) atTop (nhds xStar) := by
  have hT₁κ : IsKappaAlphaNonexpansiveOn Ω 0 α₁ T₁ := (isAlphaNonexpansiveOn_def Ω α₁ T₁) ▸ hT₁
  have hT₂κ : IsKappaAlphaNonexpansiveOn Ω 0 α₂ T₂ := (isAlphaNonexpansiveOn_def Ω α₂ T₂) ▸ hT₂
  refine tendsto_ishikawaIterIG_of_not_summable hΩ hT₁κ hT₂κ ha hb hxStarΩ hxStar₁ hxStar₂ hx₀ ?_
  rcases hcase with ⟨hα₂_lt, hb_div⟩ | ⟨hα₁_lt, hα₂_eq, hab_div⟩
  · intro hsum; apply hb_div
    have h1α₂ : 0 < 1 - α₂ := sub_pos.mpr hα₂_lt
    refine Summable.of_nonneg_of_le (fun k ↦ (hb k).1) (fun k ↦ ?_) (hsum.mul_left (1 - α₂)⁻¹)
    have hle : (1 - α₂) * b k ≤ (1 - α₁) * (a k + 1 - b k) + (1 - α₂) * b k :=
      le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hα₁.2) (by linarith [(ha k).1, (hb k).2]))
    calc b k = (1 - α₂)⁻¹ * ((1 - α₂) * b k) := (inv_mul_cancel_left₀ h1α₂.ne' _).symm
      _ ≤ (1 - α₂)⁻¹ * ((1 - α₁) * (a k + 1 - b k) + (1 - α₂) * b k) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1α₂.le)
  · intro hsum; apply hab_div
    have h1α₁ : 0 < 1 - α₁ := sub_pos.mpr hα₁_lt
    exact (hsum.mul_left (1 - α₁)⁻¹).congr fun k ↦ by
      simp only [hα₂_eq, sub_self, zero_mul, add_zero]
      rw [inv_mul_cancel_left₀ h1α₁.ne']; ring

/-- Ratio-convergence estimate in Theorem 4.2 (`\label{theo-IG-and-I}`): under the parameter and
series-divergence hypotheses, `(IG)` converges to $x^*$ faster than `(I)`. -/
theorem ishikawaIterIG_convergesFasterThan_ishikawaIterI {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    {T₁ T₂ : X → X} (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : ∀ k, δ ≤ 1 - b k - α₂ * b k * (1 - a k + α₁ * a k))
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      ((1 - α₁) * (a k + 1) + (α₁ - α₂ - (1 + α₂) / δ) * b k)) atTop atTop) :
    ConvergesFasterThan (ishikawaIterIG T₁ T₂ a b x₀) (ishikawaIterI T₁ T₂ a b x₀) xStar := by
  let u : ℕ → ℝ := fun k ↦ (1 - (1 - α₁) * a k) * (α₁ + (α₂ - α₁) * b k)
  let l : ℕ → ℝ := fun k ↦ 1 - b k - α₂ * b k * (1 - (1 - α₁) * a k)
  let g : ℕ → ℝ := fun k ↦ (1 - α₁) * (a k + 1) + (α₁ - α₂ - (1 + α₂) / δ) * b k
  have hu0 : ∀ k, 0 ≤ u k := fun k ↦ (upperBoundIG_factor_mem_Icc hα₁ hα₂ (ha k) (hb k)).1
  have hl_ge_δ : ∀ k, δ ≤ l k := fun k ↦ by
    have h1 := hδ k
    linarith [show l k = 1 - b k - α₂ * b k * (1 - a k + α₁ * a k) by dsimp [l]; ring]
  have hl_pos : ∀ k, 0 < l k := fun k ↦ lt_of_lt_of_le hδ_pos (hl_ge_δ k)
  have hlog : ∀ k, 0 < u k → Real.log (u k / l k) ≤ -g k := fun k huk ↦ by
    rw [Real.log_div huk.ne' (hl_pos k).ne']
    have hnum := log_upperBoundIG_factor_le hα₁ (ha k) huk
    have h3 : -Real.log (l k) ≤ ((1 + α₂) / δ) * b k := by
      have hinv : -Real.log (l k) = Real.log (1 + ((l k)⁻¹ - 1)) := by
        rw [← Real.log_inv]; congr 1; ring
      have h3a := log_one_add_le (x := (l k)⁻¹ - 1) (by linarith [inv_pos.mpr (hl_pos k)])
      have h3b : (l k)⁻¹ - 1 = (1 - l k) / l k := by field_simp [(hl_pos k).ne']
      rw [hinv, h3b]; rw [h3b] at h3a
      have h1ml : 1 - l k ≤ (1 + α₂) * b k := by
        have hp₁_le1 : 1 - (1 - α₁) * a k ≤ 1 := by nlinarith [hα₁.2, (ha k).1]
        have hα₂b : 0 ≤ α₂ * b k := mul_nonneg hα₂.1 (hb k).1
        dsimp [l]; nlinarith
      have h3c : (1 - l k) / l k ≤ ((1 + α₂) * b k) / δ :=
        (div_le_div_of_nonneg_right h1ml (hl_pos k).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg (by linarith [hα₂.1]) (hb k).1)
            hδ_pos (hl_ge_δ k))
      have h3d : ((1 + α₂) * b k) / δ = ((1 + α₂) / δ) * b k := by ring
      linarith
    have hcomb : -(1 - α₁) * a k + ((α₁ + (α₂ - α₁) * b k) - 1) + ((1 + α₂) / δ) * b k = -g k := by
      dsimp [g]; ring
    linarith
  refine convergesFasterThan_of_tendsto_succ ?_
  refine squeeze_zero (fun n ↦ convRateRatio_nonneg _ _ _) (fun n ↦ ?_)
    (tendsto_prod_div_range_succ_zero_of_tendsto_sum hu0 hl_pos hdiv hlog)
  have hratio := convRateRatio_succ_le_div
    (x := ishikawaIterIG T₁ T₂ a b x₀) (u := ishikawaIterI T₁ T₂ a b x₀) (xStar := xStar)
    (L := lowerBoundI α₁ α₂ a b) (by rw [ishikawaIterIG_zero, ishikawaIterI_zero])
    (upperBoundIG_nonneg hα₁ hα₂ ha hb)
    (fun m ↦ by
      rw [ishikawaIterIG_zero]
      exact ishikawaIterIG_norm_sub_le_upperBoundIG_of_alpha
        hΩ hT₁ hT₂ ha hb hxStarΩ hxStar₁ hxStar₂ hx₀ m)
    (fun k ↦ by rw [lowerBoundI_def]; exact Finset.prod_pos fun i _ ↦ hl_pos i)
    (fun m ↦ by
      rw [ishikawaIterI_zero]
      exact lowerBoundI_mul_le_ishikawaIterI_norm_sub hΩ hT₁ hT₂ ha hb hx₀ hxStarΩ hxStar₁ hxStar₂
        (fun k ↦ (hl_pos k).le) m) n
  refine hratio.trans_eq ?_
  rw [upperBoundIG_def, lowerBoundI_def, ← Finset.prod_div_distrib]

/-- Theorem 4.2 (`\label{theo-IG-and-I}`): under the parameter, lower-bound, series-divergence,
and case hypotheses `(i) ∨ (ii)`, both `(IG)` and `(I)` converge to $x^*$ and `(IG)` converges
faster than `(I)`. -/
theorem theorem_4_2_IG_faster_than_I {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    {T₁ T₂ : X → X} (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : ∀ k, δ ≤ 1 - b k - α₂ * b k * (1 - a k + α₁ * a k))
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      ((1 - α₁) * (a k + 1) + (α₁ - α₂ - (1 + α₂) / δ) * b k)) atTop atTop)
    (hcase : (α₂ < 1 ∧ ¬ Summable b) ∨
      (α₁ < 1 ∧ α₂ = 1 ∧ ¬ Summable (fun k ↦ a k - b k + 1) ∧
        ¬ Summable (fun k ↦ a k * b k))) :
    Tendsto (ishikawaIterIG T₁ T₂ a b x₀) atTop (nhds xStar) ∧
      Tendsto (ishikawaIterI T₁ T₂ a b x₀) atTop (nhds xStar) ∧
      ConvergesFasterThan (ishikawaIterIG T₁ T₂ a b x₀) (ishikawaIterI T₁ T₂ a b x₀) xStar := by
  refine ⟨tendsto_ishikawaIterIG_of_case hΩ hα₁ hT₁ hT₂ ha hb hx₀ hxStarΩ hxStar₁ hxStar₂
      (hcase.imp_right fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩), ?_,
    ishikawaIterIG_convergesFasterThan_ishikawaIterI hΩ hα₁ hα₂ hT₁ hT₂ ha hb
      hx₀ hxStarΩ hxStar₁ hxStar₂ hδ_pos hδ hdiv⟩
  refine tendsto_ishikawaIterI_of_not_summable hΩ hT₁ hT₂ ha hb hx₀ hxStarΩ hxStar₁ hxStar₂ ?_
  rcases hcase with ⟨hα₂_lt, hb_div⟩ | ⟨hα₁_lt, hα₂_eq, _, hab_prod_div⟩
  · intro hsum; apply hb_div
    have h1α₂ : 0 < 1 - α₂ := sub_pos.mpr hα₂_lt
    refine Summable.of_nonneg_of_le (fun k ↦ (hb k).1) (fun k ↦ ?_) (hsum.mul_left (1 - α₂)⁻¹)
    have hle : (1 - α₂) * b k ≤ (1 - α₂) * b k + α₂ * (1 - α₁) * a k * b k :=
      le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (mul_nonneg hα₂.1 (sub_nonneg.mpr hα₁.2)) (ha k).1) (hb k).1)
    calc b k = (1 - α₂)⁻¹ * ((1 - α₂) * b k) := (inv_mul_cancel_left₀ h1α₂.ne' _).symm
      _ ≤ (1 - α₂)⁻¹ * ((1 - α₂) * b k + α₂ * (1 - α₁) * a k * b k) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1α₂.le)
  · intro hsum; apply hab_prod_div
    have h1α₁ : 0 < 1 - α₁ := sub_pos.mpr hα₁_lt
    exact (hsum.mul_left (1 - α₁)⁻¹).congr fun k ↦ by
      simp only [hα₂_eq, sub_self, zero_mul, zero_add, one_mul]
      rw [← mul_assoc, inv_mul_cancel_left₀ h1α₁.ne']

/-- Ratio-convergence estimate in Theorem 4.3 (`\label{theo-IG-and-IM}`): under the parameter and
series-divergence hypotheses, `(IG)` converges to $x^*$ faster than `(IM)`. -/
theorem ishikawaIterIG_convergesFasterThan_ishikawaIterIM {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    {T₁ T₂ : X → X} (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    {ε τ : ℝ} (hε_pos : 0 < ε) (hτ_pos : 0 < τ)
    (hε : ∀ k, ε ≤ 1 - a k - α₁ * a k) (hτ : ∀ k, τ ≤ 1 - b k - α₂ * b k)
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      ((1 - α₁) * a k + ((α₁ - α₂) / (ε * τ)) * b k + 1 - α₁ / (ε * τ))) atTop atTop) :
    ConvergesFasterThan (ishikawaIterIG T₁ T₂ a b x₀) (ishikawaIterIM T₁ T₂ a b x₀) xStar := by
  let u : ℕ → ℝ := fun k ↦ (1 - (1 - α₁) * a k) * (α₁ + (α₂ - α₁) * b k)
  let l : ℕ → ℝ := fun k ↦ (1 - (1 + α₁) * a k) * (1 - (1 + α₂) * b k)
  let g : ℕ → ℝ := fun k ↦
    (1 - α₁) * a k + ((α₁ - α₂) / (ε * τ)) * b k + 1 - α₁ / (ε * τ)
  have hu0 : ∀ k, 0 ≤ u k := fun k ↦ (upperBoundIG_factor_mem_Icc hα₁ hα₂ (ha k) (hb k)).1
  have hl1_ge : ∀ k, ε ≤ 1 - (1 + α₁) * a k := fun k ↦ by linarith [hε k]
  have hl2_ge : ∀ k, τ ≤ 1 - (1 + α₂) * b k := fun k ↦ by linarith [hτ k]
  have hl_ge : ∀ k, ε * τ ≤ l k := fun k ↦
    mul_le_mul (hl1_ge k) (hl2_ge k) hτ_pos.le (le_trans hε_pos.le (hl1_ge k))
  have hl_pos : ∀ k, 0 < l k := fun k ↦ lt_of_lt_of_le (mul_pos hε_pos hτ_pos) (hl_ge k)
  have hlog : ∀ k, 0 < u k → Real.log (u k / l k) ≤ -g k := fun k huk ↦ by
    set p₁ : ℝ := 1 - (1 - α₁) * a k
    set p₂ : ℝ := α₁ + (α₂ - α₁) * b k
    have hp₁0 : 0 ≤ p₁ := by nlinarith [hα₁.1, hα₁.2, (ha k).1, (ha k).2]
    have hp₂0 : 0 ≤ p₂ := by nlinarith [hα₁.1, hα₂.1, (hb k).1, (hb k).2]
    have hp₁_pos : 0 < p₁ := by
      by_contra hle; push Not at hle
      have : u k = 0 := mul_eq_zero_of_left (le_antisymm hle hp₁0) p₂
      linarith
    have hp₂_pos : 0 < p₂ := by
      by_contra hle; push Not at hle
      have : u k = 0 := mul_eq_zero_of_right p₁ (le_antisymm hle hp₂0)
      linarith
    rw [show u k = p₁ * p₂ from rfl, Real.log_div (mul_pos hp₁_pos hp₂_pos).ne' (hl_pos k).ne',
      Real.log_mul hp₁_pos.ne' hp₂_pos.ne']
    have h1 : Real.log p₁ ≤ -(1 - α₁) * a k := by
      have hp₁_eq : p₁ = 1 + (-(1 - α₁) * a k) := by dsimp [p₁]; ring
      rw [hp₁_eq]; exact log_one_add_le (by linarith [hp₁_pos, hp₁_eq])
    have h2 : Real.log p₂ - Real.log (l k) ≤
        -(((α₁ - α₂) / (ε * τ)) * b k + 1 - α₁ / (ε * τ)) := by
      have h2a := log_sub_log_le_div hp₂_pos (hl_pos k)
      have h2b : (p₂ - l k) / l k = p₂ / l k - 1 := by field_simp [(hl_pos k).ne']
      have h2c : p₂ / l k ≤ p₂ / (ε * τ) :=
        div_le_div_of_nonneg_left hp₂0 (mul_pos hε_pos hτ_pos) (hl_ge k)
      have h2d : p₂ / (ε * τ) - 1 =
          -(((α₁ - α₂) / (ε * τ)) * b k + 1 - α₁ / (ε * τ)) := by dsimp [p₂]; ring
      linarith
    have hcomb : -(1 - α₁) * a k + -(((α₁ - α₂) / (ε * τ)) * b k + 1 - α₁ / (ε * τ)) = -g k := by
      dsimp [g]; ring
    linarith
  refine convergesFasterThan_of_tendsto_succ ?_
  refine squeeze_zero (fun n ↦ convRateRatio_nonneg _ _ _) (fun n ↦ ?_)
    (tendsto_prod_div_range_succ_zero_of_tendsto_sum hu0 hl_pos hdiv hlog)
  have hratio := convRateRatio_succ_le_div
    (x := ishikawaIterIG T₁ T₂ a b x₀) (u := ishikawaIterIM T₁ T₂ a b x₀) (xStar := xStar)
    (L := lowerBoundIM α₁ α₂ a b) (by rw [ishikawaIterIG_zero, ishikawaIterIM_zero])
    (upperBoundIG_nonneg hα₁ hα₂ ha hb)
    (fun m ↦ by
      rw [ishikawaIterIG_zero]
      exact ishikawaIterIG_norm_sub_le_upperBoundIG_of_alpha
        hΩ hT₁ hT₂ ha hb hxStarΩ hxStar₁ hxStar₂ hx₀ m)
    (fun k ↦ by rw [lowerBoundIM_def]; exact Finset.prod_pos fun i _ ↦ hl_pos i)
    (fun m ↦ by
      rw [ishikawaIterIM_zero]
      exact lowerBoundIM_mul_le_ishikawaIterIM_norm_sub hΩ hT₁ hT₂ ha hb hx₀ hxStarΩ hxStar₁ hxStar₂
        (fun k ↦ le_trans hε_pos.le (hl1_ge k)) (fun k ↦ le_trans hτ_pos.le (hl2_ge k)) m) n
  refine hratio.trans_eq ?_
  rw [upperBoundIG_def, lowerBoundIM_def, ← Finset.prod_div_distrib]

/-- Theorem 4.3 (`\label{theo-IG-and-IM}`): under the parameter, lower-bound, series-divergence,
and case hypotheses `(i) ∨ (ii)`, both `(IG)` and `(IM)` converge to $x^*$ and `(IG)` converges
faster than `(IM)`. -/
theorem theorem_4_3_IG_faster_than_IM {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    {T₁ T₂ : X → X} (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    {ε τ : ℝ} (hε_pos : 0 < ε) (hτ_pos : 0 < τ)
    (hε : ∀ k, ε ≤ 1 - a k - α₁ * a k) (hτ : ∀ k, τ ≤ 1 - b k - α₂ * b k)
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      ((1 - α₁) * a k + ((α₁ - α₂) / (ε * τ)) * b k + 1 - α₁ / (ε * τ))) atTop atTop)
    (hcase : (α₂ < 1 ∧ ¬ Summable b) ∨
      (α₁ < 1 ∧ α₂ = 1 ∧ ¬ Summable a ∧ ¬ Summable (fun k ↦ a k - b k + 1))) :
    Tendsto (ishikawaIterIG T₁ T₂ a b x₀) atTop (nhds xStar) ∧
      Tendsto (ishikawaIterIM T₁ T₂ a b x₀) atTop (nhds xStar) ∧
      ConvergesFasterThan (ishikawaIterIG T₁ T₂ a b x₀) (ishikawaIterIM T₁ T₂ a b x₀) xStar := by
  refine ⟨tendsto_ishikawaIterIG_of_case hΩ hα₁ hT₁ hT₂ ha hb hx₀ hxStarΩ hxStar₁ hxStar₂
      (hcase.imp_right fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩), ?_,
    ishikawaIterIG_convergesFasterThan_ishikawaIterIM hΩ hα₁ hα₂ hT₁ hT₂ ha hb
      hx₀ hxStarΩ hxStar₁ hxStar₂ hε_pos hτ_pos hε hτ hdiv⟩
  refine tendsto_ishikawaIterIM_of_not_summable hΩ hT₁ hT₂ ha hb hx₀ hxStarΩ hxStar₁ hxStar₂ ?_
  rcases hcase with ⟨hα₂_lt, hb_div⟩ | ⟨hα₁_lt, hα₂_eq, ha_div, _⟩
  · intro hsum; apply hb_div
    have h1α₂ : 0 < 1 - α₂ := sub_pos.mpr hα₂_lt
    refine Summable.of_nonneg_of_le (fun k ↦ (hb k).1) (fun k ↦ ?_) (hsum.mul_left (1 - α₂)⁻¹)
    have hle : (1 - α₂) * b k ≤ (1 - α₁) * a k + (1 - α₂) * b k :=
      le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hα₁.2) (ha k).1)
    calc b k = (1 - α₂)⁻¹ * ((1 - α₂) * b k) := (inv_mul_cancel_left₀ h1α₂.ne' _).symm
      _ ≤ (1 - α₂)⁻¹ * ((1 - α₁) * a k + (1 - α₂) * b k) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1α₂.le)
  · intro hsum; apply ha_div
    have h1α₁ : 0 < 1 - α₁ := sub_pos.mpr hα₁_lt
    exact (hsum.mul_left (1 - α₁)⁻¹).congr fun k ↦ by
      simp only [hα₂_eq, sub_self, zero_mul, add_zero]
      rw [inv_mul_cancel_left₀ h1α₁.ne']

private theorem prod_range_le_prod_range {f g : ℕ → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hfg : ∀ k, f k ≤ g k) (n : ℕ) :
    ∏ k ∈ Finset.range n, f k ≤ ∏ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hfg n) (hf0 n) (Finset.prod_nonneg fun k _ ↦ (hf0 k).trans (hfg k))

private theorem ratioFactor_bounds {κ α β t : ℝ}
    (hκ1 : κ ≤ 1) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht_le : t ≤ (κ - β) / (κ - β + 2 * α))
    (hD_pos : 0 < κ - β + 2 * α)
    (hpos_or : 0 < β + (α - β) * t ∨ t < (κ - β) / (κ - β + 2 * α)) :
    let D := κ - β + 2 * α
    let f := (β + (α - β) * t) / (κ - (κ + α) * t)
    0 ≤ β + (α - β) * t ∧ 0 < κ - (κ + α) * t ∧ κ - (κ + α) * t ≤ 1 ∧
      0 ≤ f ∧ f ≤ 1 ∧ D * ((κ - β) / D - t) ≤ 1 - f := by
  dsimp only
  set D : ℝ := κ - β + 2 * α
  set tStar : ℝ := (κ - β) / D - t
  have htStar_nn : 0 ≤ tStar := sub_nonneg.mpr ht_le
  have hdiff : (κ - (κ + α) * t) - (β + (α - β) * t) = D * tStar := by
    have hdiv_cancel : D * ((κ - β) / D) = κ - β := mul_div_cancel₀ _ hD_pos.ne'
    dsimp [tStar, D] at hdiv_cancel ⊢
    linarith [show (κ - (κ + α) * t) - (β + (α - β) * t) =
      (κ - β) - (κ - β + 2 * α) * t by ring]
  have hnum_nn : 0 ≤ β + (α - β) * t := by nlinarith
  have hden_pos : 0 < κ - (κ + α) * t := by
    rcases hpos_or with hnum_pos | ht_lt
    · linarith [mul_nonneg hD_pos.le htStar_nn]
    · linarith [mul_pos hD_pos (sub_pos.mpr ht_lt)]
  have hden_le1 : κ - (κ + α) * t ≤ 1 := by nlinarith
  refine ⟨hnum_nn, hden_pos, hden_le1, div_nonneg hnum_nn hden_pos.le,
    (div_le_one hden_pos).mpr (by linarith [mul_nonneg hD_pos.le htStar_nn]), ?_⟩
  rw [one_sub_div hden_pos.ne', hdiff]
  exact le_div_self (mul_nonneg hD_pos.le htStar_nn) hden_pos hden_le1

private theorem pos_of_lt_one_sub_div {α β t : ℝ}
    (hβ1 : β ≤ 1) (hα0 : 0 ≤ α) (ht0 : 0 ≤ t) (ht_lt : t < (1 - β) / (1 - β + 2 * α)) :
    0 < 1 - β + 2 * α := by
  have hD_nn : 0 ≤ 1 - β + 2 * α := by linarith
  have hq_pos : 0 < (1 - β) / (1 - β + 2 * α) := lt_of_le_of_lt ht0 ht_lt
  by_contra hle; push Not at hle
  simp [le_antisymm hle hD_nn] at hq_pos

private theorem generalizedIterG_convergesFasterThan_of_two_ratios {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ κ α₂ β₁ β₂ : ℝ}
    (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hκ : κ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    (hβ₁ : β₁ ∈ Icc (0 : ℝ) 1) (hβ₂ : β₂ ∈ Icc (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_le : ∀ n, a n ≤ (1 - β₁) / (1 - β₁ + 2 * α₁))
    (hb_le : ∀ n, b n ≤ (κ - β₂) / (κ - β₂ + 2 * α₂))
    (hD₁_pos : 0 < 1 - β₁ + 2 * α₁) (hD₂_pos : 0 < κ - β₂ + 2 * α₂)
    (hpos₁ : ∀ k, 0 < β₁ + (α₁ - β₁) * a k ∨ a k < (1 - β₁) / (1 - β₁ + 2 * α₁))
    (hpos₂ : ∀ k, 0 < β₂ + (α₂ - β₂) * b k ∨ b k < (κ - β₂) / (κ - β₂ + 2 * α₂))
    {S₁ S₂ T₁ T₂ : X → X}
    (hS₁ : IsAlphaNonexpansiveOn Ω β₁ S₁) (hS₂ : IsAlphaNonexpansiveOn Ω β₂ S₂)
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStarS₁ : IsFixedPt S₁ xStar) (hxStarS₂ : IsFixedPt S₂ xStar)
    (hxStarT₁ : IsFixedPt T₁ xStar) (hxStarT₂ : IsFixedPt T₂ xStar)
    {u : ℕ → X} (hu₀ : u 0 = x₀) {L : ℕ → ℝ}
    (hL_def : ∀ n, L n = ∏ k ∈ Finset.range (n + 1),
      ((1 - (1 + α₁) * a k) * (κ - (κ + α₂) * b k)))
    (hL_mul : (∀ k, 0 ≤ 1 - (1 + α₁) * a k) → (∀ k, 0 ≤ κ - (κ + α₂) * b k) →
      ∀ n, L n * ‖x₀ - xStar‖ ≤ ‖u (n + 1) - xStar‖)
    (hdiv : ¬ Summable (fun n ↦
      ((1 - β₁) / (1 - β₁ + 2 * α₁) - a n) + ((κ - β₂) / (κ - β₂ + 2 * α₂) - b n))) :
    ConvergesFasterThan (generalizedIterG S₁ S₂ T₁ T₂ a b x₀) u xStar := by
  let D₁ : ℝ := 1 - β₁ + 2 * α₁
  let D₂ : ℝ := κ - β₂ + 2 * α₂
  let aStar : ℕ → ℝ := fun k ↦ (1 - β₁) / D₁ - a k
  let bStar : ℕ → ℝ := fun k ↦ (κ - β₂) / D₂ - b k
  let f₁ : ℕ → ℝ := fun k ↦ (β₁ + (α₁ - β₁) * a k) / (1 - (1 + α₁) * a k)
  let f₂ : ℕ → ℝ := fun k ↦ (β₂ + (α₂ - β₂) * b k) / (κ - (κ + α₂) * b k)
  have hA : ∀ k, 0 ≤ β₁ + (α₁ - β₁) * a k ∧ 0 < 1 - (1 + α₁) * a k ∧
      1 - (1 + α₁) * a k ≤ 1 ∧ 0 ≤ f₁ k ∧ f₁ k ≤ 1 ∧ D₁ * aStar k ≤ 1 - f₁ k := fun k ↦
    ratioFactor_bounds le_rfl hα₁.1 hβ₁.1 (ha k).1 (ha k).2 (ha_le k) hD₁_pos (hpos₁ k)
  have hB : ∀ k, 0 ≤ β₂ + (α₂ - β₂) * b k ∧ 0 < κ - (κ + α₂) * b k ∧
      κ - (κ + α₂) * b k ≤ 1 ∧ 0 ≤ f₂ k ∧ f₂ k ≤ 1 ∧ D₂ * bStar k ≤ 1 - f₂ k := fun k ↦
    ratioFactor_bounds hκ.2 hα₂.1 hβ₂.1 (hb k).1 (hb k).2 (hb_le k) hD₂_pos (hpos₂ k)
  let c : ℝ := (1 / 2) * min D₁ D₂
  have hc_pos : 0 < c := mul_pos (by norm_num) (lt_min hD₁_pos hD₂_pos)
  have hf_tendsto :
      Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), (f₁ k * f₂ k)) atTop (nhds 0) :=
    tendsto_prod_range_succ_zero_of_not_summable_sub
      (fun k ↦ mul_nonneg (hA k).2.2.2.1 (hB k).2.2.2.1)
      (fun k ↦ (mul_le_mul_of_nonneg_left (hB k).2.2.2.2.1 (hA k).2.2.2.1).trans
        ((mul_one _).trans_le (hA k).2.2.2.2.1)) fun hsum ↦ hdiv <|
      Summable.of_nonneg_of_le
        (fun k ↦ add_nonneg (sub_nonneg.mpr (ha_le k)) (sub_nonneg.mpr (hb_le k)))
        (fun k ↦ by
          have hge₁ : 1 - f₁ k ≤ 1 - f₁ k * f₂ k := by nlinarith [(hA k).2.2.2.1, (hB k).2.2.2.2.1]
          have hge₂ : 1 - f₂ k ≤ 1 - f₁ k * f₂ k := by nlinarith [(hB k).2.2.2.1, (hA k).2.2.2.2.1]
          have hle_c : c * (aStar k + bStar k) ≤ 1 - f₁ k * f₂ k := by
            have hc1 : c ≤ (1 / 2) * D₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
            have hc2 : c ≤ (1 / 2) * D₂ :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
            nlinarith [sub_nonneg.mpr (ha_le k), sub_nonneg.mpr (hb_le k),
              (hA k).2.2.2.2.2, (hB k).2.2.2.2.2]
          calc aStar k + bStar k = c⁻¹ * (c * (aStar k + bStar k)) :=
                (inv_mul_cancel_left₀ hc_pos.ne' _).symm
            _ ≤ c⁻¹ * (1 - f₁ k * f₂ k) :=
              mul_le_mul_of_nonneg_left hle_c (inv_nonneg.mpr hc_pos.le))
        (hsum.mul_left c⁻¹)
  refine convergesFasterThan_of_tendsto_succ ?_
  refine squeeze_zero (fun n ↦ convRateRatio_nonneg _ _ _) (fun n ↦ ?_) hf_tendsto
  have hratio := convRateRatio_succ_le_div
    (x := generalizedIterG S₁ S₂ T₁ T₂ a b x₀) (u := u) (xStar := xStar) (L := L)
    (by rw [generalizedIterG_zero, hu₀])
    (upperBoundG_nonneg hα₁.1 hα₁.2 hα₂.1 hα₂.2 hβ₁.1 hβ₁.2 hβ₂.1 hβ₂.2 ha hb)
    (fun m ↦ by
      rw [generalizedIterG_zero]
      exact generalizedIterG_norm_sub_le_upperBoundG_of_alpha hΩ ha hb hS₁ hS₂ hT₁ hT₂
        hxStarΩ hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂ hx₀ m)
    (fun k ↦ by
      rw [hL_def k]; exact Finset.prod_pos fun i _ ↦ mul_pos (hA i).2.1 (hB i).2.1)
    (fun m ↦ by
      rw [hu₀]
      exact hL_mul (fun k ↦ (hA k).2.1.le) (fun k ↦ (hB k).2.1.le) m) n
  refine hratio.trans_eq ?_
  rw [upperBoundG_def, hL_def, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ mul_div_mul_comm _ _ _ _

/-- Theorem 4.4(i) (`OEB-2024-final.tex` lines 543–556): under the parameter range and
divergence hypothesis $\sum_{n \in \mathbb{N}} b_n^* = +\infty$, the generalized two-step
iteration `(G)` converges to $x^*$ faster than the improved Ishikawa iteration `(I)`. -/
theorem generalizedIterG_convergesFasterThan_ishikawaIterI {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ}
    (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    (hβ₁ : β₁ ∈ Icc (0 : ℝ) 1) (hβ₂ : β₂ ∈ Icc (0 : ℝ) 1)
    {S₁ S₂ T₁ T₂ : X → X}
    (hS₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁) (hS₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂)
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStarS₁ : IsFixedPt S₁ xStar) (hxStarS₂ : IsFixedPt S₂ xStar)
    (hxStarT₁ : IsFixedPt T₁ xStar) (hxStarT₂ : IsFixedPt T₂ xStar)
    (hb_lt : ∀ n, b n < (1 - β₂) / (1 - β₂ + 2 * α₂))
    (hdiv : ¬ Summable (fun n ↦ (1 - β₂) / (1 - β₂ + 2 * α₂) - b n)) :
    ConvergesFasterThan (generalizedIterG S₁ S₂ T₁ T₂ a b x₀)
      (ishikawaIterI T₁ T₂ a b x₀) xStar := by
  let D₂ : ℝ := 1 - β₂ + 2 * α₂
  have hD₂_pos : 0 < D₂ := pos_of_lt_one_sub_div hβ₂.2 hα₂.1 (hb 0).1 (hb_lt 0)
  let bStar : ℕ → ℝ := fun k ↦ (1 - β₂) / D₂ - b k
  let f₂ : ℕ → ℝ := fun k ↦ (β₂ + (α₂ - β₂) * b k) / (1 - (1 + α₂) * b k)
  have hB : ∀ k, 0 ≤ β₂ + (α₂ - β₂) * b k ∧ 0 < 1 - (1 + α₂) * b k ∧
      1 - (1 + α₂) * b k ≤ 1 ∧ 0 ≤ f₂ k ∧ f₂ k ≤ 1 ∧ D₂ * bStar k ≤ 1 - f₂ k := fun k ↦
    ratioFactor_bounds le_rfl hα₂.1 hβ₂.1 (hb k).1 (hb k).2 (hb_lt k).le hD₂_pos (Or.inr (hb_lt k))
  have hf₂_tendsto := tendsto_prod_range_succ_zero_of_not_summable_sub
    (fun k ↦ (hB k).2.2.2.1) (fun k ↦ (hB k).2.2.2.2.1) fun hsum ↦ hdiv <|
      Summable.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr (hb_lt k).le)
        (fun k ↦ by
          calc bStar k = D₂⁻¹ * (D₂ * bStar k) := (inv_mul_cancel_left₀ hD₂_pos.ne' _).symm
            _ ≤ D₂⁻¹ * (1 - f₂ k) :=
                mul_le_mul_of_nonneg_left (hB k).2.2.2.2.2 (inv_nonneg.mpr hD₂_pos.le))
        (hsum.mul_left D₂⁻¹)
  have hlI_ge : ∀ k, 1 - (1 + α₂) * b k ≤ 1 - b k - α₂ * b k * (1 - (1 - α₁) * a k) := fun k ↦ by
    have h1 : 0 ≤ α₂ * b k := mul_nonneg hα₂.1 (hb k).1
    have h2 : 0 ≤ (1 - α₁) * a k := mul_nonneg (sub_nonneg.mpr hα₁.2) (ha k).1
    nlinarith
  refine convergesFasterThan_of_tendsto_succ ?_
  refine squeeze_zero (fun n ↦ convRateRatio_nonneg _ _ _) (fun n ↦ ?_) hf₂_tendsto
  have hratio := convRateRatio_succ_le_div
    (x := generalizedIterG S₁ S₂ T₁ T₂ a b x₀) (u := ishikawaIterI T₁ T₂ a b x₀) (xStar := xStar)
    (L := lowerBoundI α₁ α₂ a b) (by rw [generalizedIterG_zero, ishikawaIterI_zero])
    (upperBoundG_nonneg hα₁.1 hα₁.2 hα₂.1 hα₂.2 hβ₁.1 hβ₁.2 hβ₂.1 hβ₂.2 ha hb)
    (fun m ↦ by
      rw [generalizedIterG_zero]
      exact generalizedIterG_norm_sub_le_upperBoundG_of_alpha hΩ ha hb hS₁.isAlphaNonexpansiveOn
        hS₂.isAlphaNonexpansiveOn hT₁ hT₂ hxStarΩ hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂ hx₀ m)
    (fun k ↦ by
      rw [lowerBoundI_def]
      exact Finset.prod_pos fun i _ ↦ lt_of_lt_of_le (hB i).2.1 (hlI_ge i))
    (fun m ↦ by
      rw [ishikawaIterI_zero]
      exact lowerBoundI_mul_le_ishikawaIterI_norm_sub hΩ hT₁ hT₂ ha hb hx₀ hxStarΩ hxStarT₁ hxStarT₂
        (fun k ↦ le_trans (hB k).2.1.le (hlI_ge k)) m) n
  refine hratio.trans ?_
  rw [upperBoundG_def, lowerBoundI_def, ← Finset.prod_div_distrib]
  refine prod_range_le_prod_range (fun k ↦ ?_) (fun k ↦ ?_) (n + 1)
  · exact div_nonneg (mul_nonneg (by nlinarith [hβ₁.1, hα₁.1, (ha k).1, (ha k).2]) (hB k).1)
      (le_trans (hB k).2.1.le (hlI_ge k))
  · have hnum₁_le1 : β₁ + (α₁ - β₁) * a k ≤ 1 := by nlinarith [hβ₁.2, hα₁.2, (ha k).1, (ha k).2]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum₁_le1 (hB k).1)
        (le_trans (hB k).2.1.le (hlI_ge k))).trans
      ((by ring : 1 * (β₂ + (α₂ - β₂) * b k) / (1 - b k - α₂ * b k * (1 - (1 - α₁) * a k)) =
          (β₂ + (α₂ - β₂) * b k) / (1 - b k - α₂ * b k * (1 - (1 - α₁) * a k))).trans_le
        (div_le_div_of_nonneg_left (hB k).1 (hB k).2.1 (hlI_ge k)))

/-- Theorem 4.4(ii) (`OEB-2024-final.tex` lines 543–556): under the parameter range and
divergence hypothesis $\sum_{n \in \mathbb{N}} (a_n^* + b_n^*) = +\infty$, the generalized
two-step iteration `(G)` converges to $x^*$ faster than the modified Ishikawa iteration `(IM)`. -/
theorem generalizedIterG_convergesFasterThan_ishikawaIterIM {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ}
    (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    (hβ₁ : β₁ ∈ Icc (0 : ℝ) 1) (hβ₂ : β₂ ∈ Icc (0 : ℝ) 1)
    {S₁ S₂ T₁ T₂ : X → X}
    (hS₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁) (hS₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂)
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStarS₁ : IsFixedPt S₁ xStar) (hxStarS₂ : IsFixedPt S₂ xStar)
    (hxStarT₁ : IsFixedPt T₁ xStar) (hxStarT₂ : IsFixedPt T₂ xStar)
    (ha_lt : ∀ n, a n < (1 - β₁) / (1 - β₁ + 2 * α₁))
    (hb_lt : ∀ n, b n < (1 - β₂) / (1 - β₂ + 2 * α₂))
    (hdiv : ¬ Summable (fun n ↦
      ((1 - β₁) / (1 - β₁ + 2 * α₁) - a n) + ((1 - β₂) / (1 - β₂ + 2 * α₂) - b n))) :
    ConvergesFasterThan (generalizedIterG S₁ S₂ T₁ T₂ a b x₀)
      (ishikawaIterIM T₁ T₂ a b x₀) xStar :=
  generalizedIterG_convergesFasterThan_of_two_ratios hΩ
    hα₁ ⟨zero_le_one, le_rfl⟩ hα₂ hβ₁ hβ₂ ha hb
    (fun n ↦ (ha_lt n).le) (fun n ↦ (hb_lt n).le)
    (pos_of_lt_one_sub_div hβ₁.2 hα₁.1 (ha 0).1 (ha_lt 0))
    (pos_of_lt_one_sub_div hβ₂.2 hα₂.1 (hb 0).1 (hb_lt 0))
    (fun k ↦ Or.inr (ha_lt k)) (fun k ↦ Or.inr (hb_lt k))
    hS₁.isAlphaNonexpansiveOn hS₂.isAlphaNonexpansiveOn hT₁ hT₂
    hx₀ hxStarΩ hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂
    (ishikawaIterIM_zero T₁ T₂ a b x₀) (lowerBoundIM_def α₁ α₂ a b)
    (fun h1 h2 n ↦ lowerBoundIM_mul_le_ishikawaIterIM_norm_sub hΩ hT₁ hT₂ ha hb
      hx₀ hxStarΩ hxStarT₁ hxStarT₂ h1 h2 n) hdiv

private theorem tendsto_prod_ratio_sub_zero_iff {κ α β : ℝ}
    (hκ : κ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) 1) (hβ : β ∈ Ioc (0 : ℝ) 1)
    (hβκ : β ≤ κ) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1)
    (ht_le : ∀ n, t n ≤ (κ - β) / (κ - β + 2 * α)) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1),
        ((β - (β - α) * t k) / (κ - (κ + α) * t k))) atTop (nhds 0) ↔
      ¬ Summable (fun n ↦ (κ - β) / (κ - β + 2 * α) - t n) := by
  let D : ℝ := κ - β + 2 * α
  have hD_pos : 0 < D := by dsimp [D]; linarith [hβκ, hα.1]
  let tStar : ℕ → ℝ := fun k ↦ (κ - β) / D - t k
  let f : ℕ → ℝ := fun k ↦ (β + (α - β) * t k) / (κ - (κ + α) * t k)
  let m : ℝ := min β α
  have hm_pos : 0 < m := lt_min hβ.1 hα.1
  have hnum_ge : ∀ k, m ≤ β + (α - β) * t k := fun k ↦ by
    have h1 := min_le_left β α; have h2 := min_le_right β α
    dsimp [m]; nlinarith [(ht k).1, (ht k).2]
  have hB : ∀ k, 0 ≤ β + (α - β) * t k ∧ 0 < κ - (κ + α) * t k ∧
      κ - (κ + α) * t k ≤ 1 ∧ 0 ≤ f k ∧ f k ≤ 1 ∧ D * tStar k ≤ 1 - f k := fun k ↦
    ratioFactor_bounds hκ.2 hα.1.le hβ.1.le (ht k).1 (ht k).2 (ht_le k) hD_pos
      (Or.inl (lt_of_lt_of_le hm_pos (hnum_ge k)))
  have hdiff : ∀ k, (κ - (κ + α) * t k) - (β + (α - β) * t k) = D * tStar k := fun k ↦ by
    have hdiv_cancel : D * ((κ - β) / D) = κ - β := mul_div_cancel₀ _ hD_pos.ne'
    dsimp [tStar, D] at hdiv_cancel ⊢
    linarith [show (κ - (κ + α) * t k) - (β + (α - β) * t k) =
      (κ - β) - (κ - β + 2 * α) * t k by ring]
  have hden_ge : ∀ k, m ≤ κ - (κ + α) * t k := fun k ↦ by
    linarith [hnum_ge k, hdiff k, mul_nonneg hD_pos.le (sub_nonneg.mpr (ht_le k))]
  simp_rw [show ∀ k, (β - (β - α) * t k) / (κ - (κ + α) * t k) = f k from fun k ↦ by
    dsimp [f]; congr 1; ring]
  rw [tendsto_prod_range_succ_zero_iff_not_summable_sub
    (fun k ↦ div_pos (lt_of_lt_of_le hm_pos (hnum_ge k)) (hB k).2.1)
    (fun k ↦ (hB k).2.2.2.2.1), not_iff_not]
  refine ⟨fun hsum ↦ Summable.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr (ht_le k)) (fun k ↦ ?_)
      (hsum.mul_left D⁻¹),
    fun hsum ↦ Summable.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr (hB k).2.2.2.2.1) (fun k ↦ ?_)
      (hsum.mul_left (D / m))⟩
  · calc tStar k = D⁻¹ * (D * tStar k) := (inv_mul_cancel_left₀ hD_pos.ne' _).symm
      _ ≤ D⁻¹ * (1 - f k) :=
          mul_le_mul_of_nonneg_left (hB k).2.2.2.2.2 (inv_nonneg.mpr hD_pos.le)
  · have h1 : 1 - f k = (D * tStar k) / (κ - (κ + α) * t k) := by
      dsimp [f]; rw [one_sub_div (hB k).2.1.ne', hdiff k]
    rw [h1]
    calc (D * tStar k) / (κ - (κ + α) * t k)
        ≤ (D * tStar k) / m :=
          div_le_div_of_nonneg_left (mul_nonneg hD_pos.le (sub_nonneg.mpr (ht_le k)))
            hm_pos (hden_ge k)
      _ = (D / m) * tStar k := by ring

/-- Equivalence `\eqref{conv-2.3.1}` in the proof of Theorem 4.5 (`OEB-2024-final.tex`
line 614). -/
theorem tendsto_prod_ratio_aStar_zero_iff {α₁ β₁ : ℝ}
    (hα₁ : α₁ ∈ Ioc (0 : ℝ) 1) (hβ₁ : β₁ ∈ Ioc (0 : ℝ) 1)
    {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (ha_le : ∀ n, a n ≤ (1 - β₁) / (1 - β₁ + 2 * α₁)) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1),
        ((β₁ - (β₁ - α₁) * a k) / (1 - (1 + α₁) * a k))) atTop (nhds 0) ↔
      ¬ Summable (fun n ↦ (1 - β₁) / (1 - β₁ + 2 * α₁) - a n) :=
  tendsto_prod_ratio_sub_zero_iff ⟨zero_lt_one, le_rfl⟩ hα₁ hβ₁ hβ₁.2 ha ha_le

/-- Equivalence `\eqref{conv-2.3.2}` in the proof of Theorem 4.5 (`OEB-2024-final.tex`
line 615). -/
theorem tendsto_prod_ratio_bStar_zero_iff {κ₁ α₂ β₂ : ℝ}
    (hκ₁ : κ₁ ∈ Ioc (0 : ℝ) 1) (hα₂ : α₂ ∈ Ioc (0 : ℝ) 1) (hβ₂ : β₂ ∈ Ioc (0 : ℝ) 1)
    (hβ₂κ₁ : β₂ ≤ κ₁) {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (hb_le : ∀ n, b n ≤ (κ₁ - β₂) / (κ₁ - β₂ + 2 * α₂)) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1),
        ((β₂ - (β₂ - α₂) * b k) / (κ₁ - (κ₁ + α₂) * b k))) atTop (nhds 0) ↔
      ¬ Summable (fun n ↦ (κ₁ - β₂) / (κ₁ - β₂ + 2 * α₂) - b n) :=
  tendsto_prod_ratio_sub_zero_iff hκ₁ hα₂ hβ₂ hβ₂κ₁ hb hb_le

/-- Theorem 4.5 (`OEB-2024-final.tex` lines 577–587): under the parameter range and
divergence hypothesis $\sum_{n \in \mathbb{N}} a_n^* + \sum_{n \in \mathbb{N}} b_n^* = +\infty$,
the generalized two-step iteration `(G)` converges to $x^*$ faster than the generalized Ishikawa
iteration `(IG)`. -/
theorem generalizedIterG_convergesFasterThan_ishikawaIterIG {Ω : Set X} (hΩ : Convex ℝ Ω)
    {α₁ κ₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : α₁ ∈ Ioc (0 : ℝ) 1) (hκ₁ : κ₁ ∈ Ioc (0 : ℝ) 1) (hα₂ : α₂ ∈ Ioc (0 : ℝ) 1)
    (hβ₁ : β₁ ∈ Ioc (0 : ℝ) 1) (hβ₂ : β₂ ∈ Ioc (0 : ℝ) 1)
    (hβ₂κ₁ : β₂ ≤ κ₁)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_le : ∀ n, a n ≤ (1 - β₁) / (1 - β₁ + 2 * α₁))
    (hb_le : ∀ n, b n ≤ (κ₁ - β₂) / (κ₁ - β₂ + 2 * α₂))
    {T₁ T₂ S₁ S₂ : X → X}
    (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    (hS₁ : IsAlphaNonexpansiveOn Ω β₁ S₁) (hS₂ : IsAlphaNonexpansiveOn Ω β₂ S₂)
    {x₀ xStar : X} (hx₀ : x₀ ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hxStarT₁ : IsFixedPt T₁ xStar) (hxStarT₂ : IsFixedPt T₂ xStar)
    (hxStarS₁ : IsFixedPt S₁ xStar) (hxStarS₂ : IsFixedPt S₂ xStar)
    (hdiv : ¬ Summable (fun n ↦
      ((1 - β₁) / (1 - β₁ + 2 * α₁) - a n) + ((κ₁ - β₂) / (κ₁ - β₂ + 2 * α₂) - b n))) :
    ConvergesFasterThan (generalizedIterG S₁ S₂ T₁ T₂ a b x₀)
      (ishikawaIterIG T₁ T₂ a b x₀) xStar :=
  generalizedIterG_convergesFasterThan_of_two_ratios hΩ
    ⟨hα₁.1.le, hα₁.2⟩ ⟨hκ₁.1.le, hκ₁.2⟩ ⟨hα₂.1.le, hα₂.2⟩
    ⟨hβ₁.1.le, hβ₁.2⟩ ⟨hβ₂.1.le, hβ₂.2⟩ ha hb ha_le hb_le
    (by linarith [hβ₁.2, hα₁.1]) (by linarith [hβ₂κ₁, hα₂.1])
    (fun k ↦ Or.inl <| by
      have h1 := min_le_left β₁ α₁; have h2 := min_le_right β₁ α₁
      exact lt_of_lt_of_le (lt_min hβ₁.1 hα₁.1) (by nlinarith [(ha k).1, (ha k).2]))
    (fun k ↦ Or.inl <| by
      have h1 := min_le_left β₂ α₂; have h2 := min_le_right β₂ α₂
      exact lt_of_lt_of_le (lt_min hβ₂.1 hα₂.1) (by nlinarith [(hb k).1, (hb k).2]))
    hS₁ hS₂ hT₁.isAlphaNonexpansiveOn hT₂
    hx₀ hxStarΩ hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂
    (ishikawaIterIG_zero T₁ T₂ a b x₀) (ishikawaIterIGLowerBound_def κ₁ α₁ α₂ a b)
    (fun h1 h2 n ↦ ishikawaIterIGLowerBound_mul_le_ishikawaIterIG_norm_sub hΩ hT₁ hT₂ ha hb
      hx₀ hxStarΩ hxStarT₁ hxStarT₂ h1 h2 n) hdiv

end ComparisonTheorems

end Papers.arxiv_2510_16403
