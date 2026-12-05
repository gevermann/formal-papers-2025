module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, Lei Ying, "Zero-Waiting Load
   Balancing with Heterogeneous Servers in Heavy Traffic", arXiv:2509.23918,
   https://arxiv.org/abs/2509.23918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_23918.Metrics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generator Approximation via Stein's Method and Iterative Moment Bounds

Stein's equation for the one-dimensional fluid limit `x' = -1 / N^α` with clipped `r`-th moment
test function `h^r(x) = max(x - η, 0)^r`, first and second derivative bounds (Lemmas
`\ref{lemma:g'}` and `\ref{lemma:g''}`), finite-difference Taylor error estimates, generator
comparison for the `N`-server JFSQ CTMC, and the iterative moment recursion (`arXiv:2509.23918v1`,
Section 3.3 and Appendix `\ref{app:stein}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_23918

/-! ### 1. Stein test function and closed-form solution to the fluid Stein equation -/

section SteinEquation

/-- Clipped `r`-th moment test function `h^r(x) = (max(x - η, 0))^r`. -/
def steinTestFun (η : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  (max (x - η) 0) ^ r

theorem steinTestFun_def (η : ℝ) (r : ℕ) (x : ℝ) :
    steinTestFun η r x = (max (x - η) 0) ^ r := by
  dsimp only [steinTestFun]

theorem steinTestFun_nonneg (η : ℝ) (r : ℕ) (x : ℝ) : 0 ≤ steinTestFun η r x :=
  pow_nonneg (le_max_right _ _) r

theorem steinTestFun_mono {η : ℝ} {r : ℕ} {x y : ℝ} (hxy : x ≤ y) :
    steinTestFun η r x ≤ steinTestFun η r y :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (sub_le_sub_right hxy η)) r

theorem steinTestFun_zero_of_le {η : ℝ} {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : x ≤ η) :
    steinTestFun η r x = 0 := by
  dsimp only [steinTestFun]
  rw [max_eq_right (sub_nonpos.mpr hx), zero_pow (by omega)]

theorem steinTestFun_eq_pow_of_ge {η : ℝ} (r : ℕ) {x : ℝ} (hx : η ≤ x) :
    steinTestFun η r x = (x - η) ^ r := by
  dsimp only [steinTestFun]
  rw [max_eq_left (sub_nonneg.mpr hx)]

/-- Solution `g(x) = -(N^α / (r + 1)) (x - η)^{r+1} 𝟙(x ≥ η)` to Stein's equation
`g'(x) (-1 / N^α) = h^r(x)` (`\eqref{eq:L}`). -/
def steinSol (N : ℕ) (α η : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  if η ≤ x then -((N : ℝ) ^ α / ((r : ℝ) + 1)) * (x - η) ^ (r + 1) else 0

/-- First derivative `g'(x) = -N^α (x - η)^r 𝟙(x ≥ η)` (`\eqref{eq:Lder}`). -/
def steinSolDeriv (N : ℕ) (α η : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  if η ≤ x then -((N : ℝ) ^ α) * (x - η) ^ r else 0

/-- Second derivative `g''(x) = -r N^α (x - η)^{r-1} 𝟙(x > η)` on `{x ≠ η}`. -/
def steinSolSecondDeriv (N : ℕ) (α η : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  if η < x then -(r : ℝ) * ((N : ℝ) ^ α) * (x - η) ^ (r - 1) else 0

theorem steinSol_of_lt {N : ℕ} {α η : ℝ} {r : ℕ} {x : ℝ} (hx : x < η) :
    steinSol N α η r x = 0 := by
  simp [steinSol, not_le.mpr hx]

theorem steinSolDeriv_of_lt {N : ℕ} {α η : ℝ} {r : ℕ} {x : ℝ} (hx : x < η) :
    steinSolDeriv N α η r x = 0 := by
  simp [steinSolDeriv, not_le.mpr hx]

theorem steinSolSecondDeriv_of_lt {N : ℕ} {α η : ℝ} {r : ℕ} {x : ℝ} (hx : x < η) :
    steinSolSecondDeriv N α η r x = 0 := by
  simp [steinSolSecondDeriv, not_lt.mpr hx.le]

/-- Stein's fluid generator identity `g'(x) (-1 / N^α) = h^r(x)` (`\eqref{Gen:L}`). -/
theorem steinSolDeriv_mul_neg_rpow_eq {N : ℕ} (hN : 0 < N) (α η : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (x : ℝ) :
    steinSolDeriv N α η r x * (-((N : ℝ) ^ (-α))) = steinTestFun η r x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  dsimp only [steinSolDeriv]
  by_cases hx : η ≤ x
  · simp only [hx, ↓reduceIte, steinTestFun_eq_pow_of_ge r hx]
    have hprod : (N : ℝ) ^ α * (N : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
    calc -((N : ℝ) ^ α) * (x - η) ^ r * -((N : ℝ) ^ (-α))
        = ((N : ℝ) ^ α * (N : ℝ) ^ (-α)) * (x - η) ^ r := by ring
      _ = (x - η) ^ r := by rw [hprod, one_mul]
  · simp only [hx, ↓reduceIte, zero_mul]
    exact (steinTestFun_zero_of_le hr (lt_of_not_ge hx).le).symm

/-- Differentiability of `steinSol` everywhere on `ℝ` for `r ≥ 1`. -/
theorem hasDerivAt_steinSol (N : ℕ) (α η : ℝ) {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    HasDerivAt (steinSol N α η r) (steinSolDeriv N α η r x) x := by
  let c : ℝ := -((N : ℝ) ^ α / ((r : ℝ) + 1))
  let f : ℝ → ℝ := fun t ↦ c * (t - η) ^ (r + 1)
  have hf : ∀ t : ℝ, η ≤ t → HasDerivAt f (steinSolDeriv N α η r t) t := by
    intro t ht
    have hsub : HasDerivAt (fun y : ℝ ↦ y - η) 1 t := (hasDerivAt_id t).sub_const η
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - η) ^ (r + 1))
        (((r + 1 : ℕ) : ℝ) * (t - η) ^ r * 1) t := hsub.pow (r + 1)
    have hmul := hpow.const_mul c
    have hderiv_eq : c * (((r + 1 : ℕ) : ℝ) * (t - η) ^ r * 1) = steinSolDeriv N α η r t := by
      simp only [c, steinSolDeriv, ht, ↓reduceIte]
      push_cast
      have hr_ne : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hr_ne]
    rwa [hderiv_eq] at hmul
  rcases lt_trichotomy x η with hlt | rfl | hgt
  · have hev : steinSol N α η r =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      exact steinSol_of_lt ht
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
    rw [steinSolDeriv_of_lt hlt]
    exact h0.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope]
    have h0 : HasDerivAt f (steinSolDeriv N α x r x) x := hf x le_rfl
    rw [hasDerivAt_iff_tendsto_slope] at h0
    refine tendsto_nhds.mpr fun U hU h0U ↦ ?_
    have hU' := tendsto_nhds.mp h0 U hU h0U
    have hd0 : steinSolDeriv N α x r x = 0 := by
      simp [steinSolDeriv, zero_pow (by omega : r ≠ 0)]
    rw [hd0] at h0U
    filter_upwards [hU'] with t ht
    rw [Set.mem_preimage] at ht ⊢
    by_cases hxt : x ≤ t
    · have hslope : slope (steinSol N α x r) x t = slope f x t := by
        simp only [slope, vsub_eq_sub, smul_eq_mul, steinSol, hxt, le_rfl, ↓reduceIte]
        rfl
      rwa [hslope]
    · have hslope : slope (steinSol N α x r) x t = 0 := by
        simp [slope, steinSol, hxt]
      rwa [hslope]
  · have hev : steinSol N α η r =ᶠ[nhds x] f := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      simp [steinSol, ht.le, f, c]
    exact (hf x hgt.le).congr_of_eventuallyEq hev

/-- Differentiability of `steinSolDeriv` on `{x | η < x}`. -/
theorem hasDerivAt_steinSolDeriv_of_gt (N : ℕ) (α η : ℝ) (r : ℕ) {x : ℝ}
    (hx : η < x) :
    HasDerivAt (steinSolDeriv N α η r) (steinSolSecondDeriv N α η r x) x := by
  let f : ℝ → ℝ := fun t ↦ -((N : ℝ) ^ α) * (t - η) ^ r
  have hsub : HasDerivAt (fun y : ℝ ↦ y - η) 1 x := (hasDerivAt_id x).sub_const η
  have hpow : HasDerivAt (fun y : ℝ ↦ (y - η) ^ r) ((r : ℝ) * (x - η) ^ (r - 1) * 1) x :=
    hsub.pow r
  have hmul := hpow.const_mul (-((N : ℝ) ^ α))
  have heq_val : -((N : ℝ) ^ α) * ((r : ℝ) * (x - η) ^ (r - 1) * 1) =
      steinSolSecondDeriv N α η r x := by
    simp only [steinSolSecondDeriv, hx, ↓reduceIte]
    ring
  rw [heq_val] at hmul
  have hev : steinSolDeriv N α η r =ᶠ[nhds x] f := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    simp [steinSolDeriv, ht.le, f]
  exact hmul.congr_of_eventuallyEq hev

end SteinEquation

/-! ### 2. Gradient bounds (Lemmas `\ref{lemma:g'}` and `\ref{lemma:g''}`) and Taylor estimates -/

section GradientBounds

/-- Lemma `\ref{lemma:g'}` (`arXiv:2509.23918v1`, Appendix `\ref{app:stein}`):
generalized from `x ∈ [η - 2 / N, η + 2 / N]` to all `x ≤ η + 2 / N`,
`|g'(x)| ≤ 2^r / N^{r - α}`. -/
theorem lemma_g_deriv_bound {N : ℕ} (hN : 0 < N) (α η : ℝ) (r : ℕ) {x : ℝ}
    (hx_hi : x ≤ η + 2 / (N : ℝ)) :
    |steinSolDeriv N α η r x| ≤ (2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  dsimp only [steinSolDeriv]
  by_cases hx : η ≤ x
  · simp only [hx, ↓reduceIte, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hN_pos α),
      abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx) r)]
    have hsub_le : x - η ≤ 2 / (N : ℝ) := by linarith
    calc (N : ℝ) ^ α * (x - η) ^ r
        ≤ (N : ℝ) ^ α * (2 / (N : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sub_nonneg.mpr hx) hsub_le r)
            (Real.rpow_pos_of_pos hN_pos α).le
      _ = (2 : ℝ) ^ r * ((N : ℝ) ^ α * ((N : ℝ) ^ (-(r : ℝ)))) := by
          rw [div_pow, Real.rpow_neg hN_pos.le, Real.rpow_natCast, div_eq_mul_inv]
          ring
      _ = (2 : ℝ) ^ r * (N : ℝ) ^ (α + -(r : ℝ)) := by
          rw [← Real.rpow_add hN_pos]
      _ = (2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
          ring_nf
  · simp only [hx, ↓reduceIte, abs_zero]
    positivity

/-- Lemma `\ref{lemma:g''}` (`arXiv:2509.23918v1`, Appendix `\ref{app:stein}`):
for `x > η`, `|g''(x)| ≤ r N^α h^{r-1}(x)`. -/
theorem lemma_g_second_deriv_bound {N : ℕ} (hN : 0 < N) (α η : ℝ) (r : ℕ) {x : ℝ}
    (hx : η < x) :
    |steinSolSecondDeriv N α η r x| ≤ (r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [steinSolSecondDeriv, hx, ↓reduceIte, steinTestFun_eq_pow_of_ge (r - 1) hx.le]
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg r),
    abs_of_pos (Real.rpow_pos_of_pos hN_pos α),
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.le) (r - 1))]

/-- Mean-value bound on `g(x + 1/N) - g(x)` for `x ≤ η + 1/N`. -/
theorem steinSol_add_inv_mid_bound {N : ℕ} (hN : 0 < N) (α η : ℝ) {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx_hi : x ≤ η + 1 / (N : ℝ)) :
    |steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x| ≤
      (2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) + 1 - α) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlt : x < x + 1 / (N : ℝ) := by linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (steinSol N α η r)
    (steinSolDeriv N α η r) hlt
    (fun t _ ↦ (hasDerivAt_steinSol N α η hr t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_steinSol N α η hr t)
  have hdiff : steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x =
      steinSolDeriv N α η r ξ * (1 / (N : ℝ)) := by
    have hsub : x + 1 / (N : ℝ) - x = 1 / (N : ℝ) := by ring
    rw [hsub] at hξ_eq
    have hne : (1 / (N : ℝ)) ≠ 0 := by positivity
    calc steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x
        = ((steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x) / (1 / (N : ℝ))) *
            (1 / (N : ℝ)) := by field_simp [hne]
      _ = steinSolDeriv N α η r ξ * (1 / (N : ℝ)) := by rw [hξ_eq]
  have h2N : (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
  have hξ_bound := lemma_g_deriv_bound hN α η r (x := ξ) (by linarith [hξ_mem.2])
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
  calc |steinSolDeriv N α η r ξ| * (1 / (N : ℝ))
      ≤ ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α)) * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hξ_bound (by positivity)
    _ = (2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) + 1 - α) := by
        rw [div_mul_div_comm, mul_one, ← Real.rpow_add_one hN_pos.ne']
        ring_nf

/-- Mean-value bound on `g(x - 1/N) - g(x)` for `x ≤ η + 1/N`. -/
theorem steinSol_sub_inv_mid_bound {N : ℕ} (hN : 0 < N) (α η : ℝ) {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx_hi : x ≤ η + 1 / (N : ℝ)) :
    |steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x| ≤
      (2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) + 1 - α) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlt : x - 1 / (N : ℝ) < x := by linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (steinSol N α η r)
    (steinSolDeriv N α η r) hlt
    (fun t _ ↦ (hasDerivAt_steinSol N α η hr t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_steinSol N α η hr t)
  have hdiff : steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x =
      -(steinSolDeriv N α η r ξ * (1 / (N : ℝ))) := by
    have hsub : x - (x - 1 / (N : ℝ)) = 1 / (N : ℝ) := by ring
    rw [hsub] at hξ_eq
    have hne : (1 / (N : ℝ)) ≠ 0 := by positivity
    calc steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x
        = -(((steinSol N α η r x - steinSol N α η r (x - 1 / (N : ℝ))) / (1 / (N : ℝ))) *
            (1 / (N : ℝ))) := by field_simp [hne]; ring
      _ = -(steinSolDeriv N α η r ξ * (1 / (N : ℝ))) := by rw [hξ_eq]
  have h12 : 1 / (N : ℝ) ≤ 2 / (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hN_pos.le
  have hξ_bound := lemma_g_deriv_bound hN α η r (x := ξ) (by linarith [hξ_mem.2])
  rw [hdiff, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
  calc |steinSolDeriv N α η r ξ| * (1 / (N : ℝ))
      ≤ ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α)) * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hξ_bound (by positivity)
    _ = (2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) + 1 - α) := by
        rw [div_mul_div_comm, mul_one, ← Real.rpow_add_one hN_pos.ne']
        ring_nf

/-- Second-order Taylor bound on `g(x + 1/N) - g(x) - g'(x)/N` for `x > η + 1/N`. -/
theorem steinSol_add_inv_high_bound {N : ℕ} (hN : 0 < N) (α η : ℝ) {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : η + 1 / (N : ℝ) < x) :
    |steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x -
        steinSolDeriv N α η r x / (N : ℝ)| ≤
      ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hinv_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  let φ : ℝ → ℝ := fun t ↦
    steinSol N α η r (x + t) - steinSol N α η r x - t * steinSolDeriv N α η r x -
      ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) * t ^ 2
  let φ' : ℝ → ℝ := fun t ↦
    steinSolDeriv N α η r (x + t) - steinSolDeriv N α η r x -
      ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hadd_t : HasDerivAt (fun y : ℝ ↦ x + y) 1 t := by
      simpa using (hasDerivAt_id t).const_add x
    have h1 : HasDerivAt (fun y : ℝ ↦ steinSol N α η r (x + y))
        (steinSolDeriv N α η r (x + t)) t := by
      simpa [Function.comp_def] using (hasDerivAt_steinSol N α η hr (x + t)).comp t hadd_t
    have h2 : HasDerivAt (fun y : ℝ ↦ steinSol N α η r x) 0 t := hasDerivAt_const t _
    have h3 : HasDerivAt (fun y : ℝ ↦ y * steinSolDeriv N α η r x)
        (steinSolDeriv N α η r x) t := by
      simpa using (hasDerivAt_id t).mul_const (steinSolDeriv N α η r x)
    have h4 : HasDerivAt (fun y : ℝ ↦
        ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) * y ^ 2)
        (((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t) t := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (((2 : ℕ) : ℝ) * t ^ 1 * 1) t :=
        (hasDerivAt_id t).pow 2
      have hmul := hp.const_mul
        ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2)
      have heq : ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) *
          (((2 : ℕ) : ℝ) * t ^ 1 * 1) =
          ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t := by
        push_cast; ring
      rwa [heq] at hmul
    exact (((h1.sub h2).sub h3).sub h4).congr_deriv (by dsimp only [φ']; ring)
  have hφ_le : φ (1 / (N : ℝ)) ≤ 0 := by
    obtain ⟨θ, hθ, hθ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hinv_pos
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hφ_deriv t)
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero, sub_zero] at hθ_eq
    have hθ_pos : 0 < θ := hθ.1
    have hθ_lt : θ < 1 / (N : ℝ) := hθ.2
    obtain ⟨ζ, hζ, hζ_eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ ↦ steinSolDeriv N α η r (x + t))
      (fun t : ℝ ↦ steinSolSecondDeriv N α η r (x + t)) hθ_pos
      (fun t ht ↦ by
        have hadd_t : HasDerivAt (fun y : ℝ ↦ x + y) 1 t := by
          simpa using (hasDerivAt_id t).const_add x
        exact ((hasDerivAt_steinSolDeriv_of_gt N α η r (by linarith [ht.1])).comp t
          hadd_t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have hadd_t : HasDerivAt (fun y : ℝ ↦ x + y) 1 t := by
          simpa using (hasDerivAt_id t).const_add x
        simpa [Function.comp_def] using
          (hasDerivAt_steinSolDeriv_of_gt N α η r (by linarith [ht.1])).comp t hadd_t)
    simp only [add_zero, sub_zero] at hζ_eq
    have hsec := lemma_g_second_deriv_bound hN α η r (x := x + ζ) (by linarith [hζ.1])
    have hsec_le : |steinSolSecondDeriv N α η r (x + ζ)| ≤
        (r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) :=
      hsec.trans (mul_le_mul_of_nonneg_left
        (steinTestFun_mono (by linarith [hζ.2])) (by positivity))
    have hdiff_le : steinSolDeriv N α η r (x + θ) - steinSolDeriv N α η r x ≤
        ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * θ := by
      have h1 : (steinSolDeriv N α η r (x + θ) - steinSolDeriv N α η r x) / θ ≤
          (r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
        rw [← hζ_eq]; exact (le_abs_self _).trans hsec_le
      exact (div_le_iff₀ hθ_pos).mp h1
    have hφ'_le : φ' θ ≤ 0 := by dsimp only [φ']; linarith
    have hφ_div : φ (1 / (N : ℝ)) / (1 / (N : ℝ)) ≤ 0 := by linarith
    exact (div_nonpos_iff.mp hφ_div).resolve_left (fun h ↦ by linarith) |>.1
  let ψ : ℝ → ℝ := fun t ↦
    steinSol N α η r (x + t) - steinSol N α η r x - t * steinSolDeriv N α η r x +
      ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦
    steinSolDeriv N α η r (x + t) - steinSolDeriv N α η r x +
      ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hadd_t : HasDerivAt (fun y : ℝ ↦ x + y) 1 t := by
      simpa using (hasDerivAt_id t).const_add x
    have h1 : HasDerivAt (fun y : ℝ ↦ steinSol N α η r (x + y))
        (steinSolDeriv N α η r (x + t)) t := by
      simpa [Function.comp_def] using (hasDerivAt_steinSol N α η hr (x + t)).comp t hadd_t
    have h2 : HasDerivAt (fun y : ℝ ↦ steinSol N α η r x) 0 t := hasDerivAt_const t _
    have h3 : HasDerivAt (fun y : ℝ ↦ y * steinSolDeriv N α η r x)
        (steinSolDeriv N α η r x) t := by
      simpa using (hasDerivAt_id t).mul_const (steinSolDeriv N α η r x)
    have h4 : HasDerivAt (fun y : ℝ ↦
        ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) * y ^ 2)
        (((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t) t := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (((2 : ℕ) : ℝ) * t ^ 1 * 1) t :=
        (hasDerivAt_id t).pow 2
      have hmul := hp.const_mul
        ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2)
      have heq : ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) *
          (((2 : ℕ) : ℝ) * t ^ 1 * 1) =
          ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t := by
        push_cast; ring
      rwa [heq] at hmul
    exact (((h1.sub h2).sub h3).add h4).congr_deriv (by dsimp only [ψ']; ring)
  have hψ_ge : 0 ≤ ψ (1 / (N : ℝ)) := by
    obtain ⟨θ, hθ, hθ_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hinv_pos
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hψ_deriv t)
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hψ0, sub_zero, sub_zero] at hθ_eq
    have hθ_pos : 0 < θ := hθ.1
    have hθ_lt : θ < 1 / (N : ℝ) := hθ.2
    obtain ⟨ζ, hζ, hζ_eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ ↦ steinSolDeriv N α η r (x + t))
      (fun t : ℝ ↦ steinSolSecondDeriv N α η r (x + t)) hθ_pos
      (fun t ht ↦ by
        have hadd_t : HasDerivAt (fun y : ℝ ↦ x + y) 1 t := by
          simpa using (hasDerivAt_id t).const_add x
        exact ((hasDerivAt_steinSolDeriv_of_gt N α η r (by linarith [ht.1])).comp t
          hadd_t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have hadd_t : HasDerivAt (fun y : ℝ ↦ x + y) 1 t := by
          simpa using (hasDerivAt_id t).const_add x
        simpa [Function.comp_def] using
          (hasDerivAt_steinSolDeriv_of_gt N α η r (by linarith [ht.1])).comp t hadd_t)
    simp only [add_zero, sub_zero] at hζ_eq
    have hsec := lemma_g_second_deriv_bound hN α η r (x := x + ζ) (by linarith [hζ.1])
    have hsec_le : |steinSolSecondDeriv N α η r (x + ζ)| ≤
        (r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) :=
      hsec.trans (mul_le_mul_of_nonneg_left
        (steinTestFun_mono (by linarith [hζ.2])) (by positivity))
    have hdiff_ge : -(((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * θ) ≤
        steinSolDeriv N α η r (x + θ) - steinSolDeriv N α η r x := by
      have h1 : -((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) ≤
          (steinSolDeriv N α η r (x + θ) - steinSolDeriv N α η r x) / θ := by
        rw [← hζ_eq]
        exact neg_le.mp ((neg_le_abs (steinSolSecondDeriv N α η r (x + ζ))).trans hsec_le)
      have h2 := (le_div_iff₀ hθ_pos).mp h1
      linarith
    have hψ'_ge : 0 ≤ ψ' θ := by dsimp only [ψ']; linarith
    have hψ_div : 0 ≤ ψ (1 / (N : ℝ)) / (1 / (N : ℝ)) := by linarith
    exact (div_nonneg_iff.mp hψ_div).resolve_right (fun h ↦ by linarith) |>.1
  rw [abs_le]
  dsimp only [φ, ψ] at hφ_le hψ_ge
  have h1 : steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x -
      steinSolDeriv N α η r x / (N : ℝ) ≤
      ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
    have h := hφ_le
    have hrew : (1 / (N : ℝ)) * steinSolDeriv N α η r x = steinSolDeriv N α η r x / (N : ℝ) := by
      ring
    have hrew2 : ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) *
        (1 / (N : ℝ)) ^ 2 =
        ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
      ring
    linarith
  have h2 : -(((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) *
      steinTestFun η (r - 1) (x + 1 / (N : ℝ))) ≤
      steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x -
        steinSolDeriv N α η r x / (N : ℝ) := by
    have h := hψ_ge
    have hrew : (1 / (N : ℝ)) * steinSolDeriv N α η r x = steinSolDeriv N α η r x / (N : ℝ) := by
      ring
    have hrew2 : ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) *
        (1 / (N : ℝ)) ^ 2 =
        ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
      ring
    linarith
  exact ⟨h2, h1⟩

/-- Second-order Taylor bound on `g(x - 1/N) - g(x) + g'(x)/N` for `x > η + 1/N`. -/
theorem steinSol_sub_inv_high_bound {N : ℕ} (hN : 0 < N) (α η : ℝ) {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : η + 1 / (N : ℝ) < x) :
    |steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x +
        steinSolDeriv N α η r x / (N : ℝ)| ≤
      ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hinv_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  let φ : ℝ → ℝ := fun t ↦
    steinSol N α η r (x - t) - steinSol N α η r x + t * steinSolDeriv N α η r x -
      ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) * t ^ 2
  let φ' : ℝ → ℝ := fun t ↦
    -steinSolDeriv N α η r (x - t) + steinSolDeriv N α η r x -
      ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hsub_t : HasDerivAt (fun y : ℝ ↦ x - y) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have h1 : HasDerivAt (fun y : ℝ ↦ steinSol N α η r (x - y))
        (-steinSolDeriv N α η r (x - t)) t := by
      simpa [Function.comp_def] using (hasDerivAt_steinSol N α η hr (x - t)).comp t hsub_t
    have h2 : HasDerivAt (fun y : ℝ ↦ steinSol N α η r x) 0 t := hasDerivAt_const t _
    have h3 : HasDerivAt (fun y : ℝ ↦ y * steinSolDeriv N α η r x)
        (steinSolDeriv N α η r x) t := by
      simpa using (hasDerivAt_id t).mul_const (steinSolDeriv N α η r x)
    have h4 : HasDerivAt (fun y : ℝ ↦
        ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) * y ^ 2)
        (((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t) t := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (((2 : ℕ) : ℝ) * t ^ 1 * 1) t :=
        (hasDerivAt_id t).pow 2
      have hmul := hp.const_mul
        ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2)
      have heq : ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) *
          (((2 : ℕ) : ℝ) * t ^ 1 * 1) =
          ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t := by
        push_cast; ring
      rwa [heq] at hmul
    exact (((h1.sub h2).add h3).sub h4).congr_deriv (by dsimp only [φ']; ring)
  have hφ_le : φ (1 / (N : ℝ)) ≤ 0 := by
    obtain ⟨θ, hθ, hθ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hinv_pos
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hφ_deriv t)
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero, sub_zero] at hθ_eq
    have hθ_pos : 0 < θ := hθ.1
    have hθ_lt : θ < 1 / (N : ℝ) := hθ.2
    obtain ⟨ζ, hζ, hζ_eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ ↦ steinSolDeriv N α η r (x - t))
      (fun t : ℝ ↦ -steinSolSecondDeriv N α η r (x - t)) hθ_pos
      (fun t ht ↦ by
        have hsub_t : HasDerivAt (fun y : ℝ ↦ x - y) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub x
        exact ((hasDerivAt_steinSolDeriv_of_gt N α η r (by linarith [ht.2])).comp t
          hsub_t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have hsub_t : HasDerivAt (fun y : ℝ ↦ x - y) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub x
        simpa [Function.comp_def] using
          (hasDerivAt_steinSolDeriv_of_gt N α η r (by linarith [ht.2])).comp t hsub_t)
    simp only [sub_zero] at hζ_eq
    have hsec := lemma_g_second_deriv_bound hN α η r (x := x - ζ) (by linarith [hζ.2])
    have hsec_le : |steinSolSecondDeriv N α η r (x - ζ)| ≤
        (r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) :=
      hsec.trans (mul_le_mul_of_nonneg_left
        (steinTestFun_mono (by linarith [hζ.1])) (by positivity))
    have hdiff_le : -steinSolDeriv N α η r (x - θ) + steinSolDeriv N α η r x ≤
        ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * θ := by
      have h2 : -((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) ≤
          (steinSolDeriv N α η r (x - θ) - steinSolDeriv N α η r x) / θ := by
        rw [← hζ_eq]
        exact neg_le_neg ((le_abs_self _).trans hsec_le)
      have h3 := (le_div_iff₀ hθ_pos).mp h2
      linarith
    have hφ'_le : φ' θ ≤ 0 := by dsimp only [φ']; linarith
    have hφ_div : φ (1 / (N : ℝ)) / (1 / (N : ℝ)) ≤ 0 := by linarith
    exact (div_nonpos_iff.mp hφ_div).resolve_left (fun h ↦ by linarith) |>.1
  let ψ : ℝ → ℝ := fun t ↦
    steinSol N α η r (x - t) - steinSol N α η r x + t * steinSolDeriv N α η r x +
      ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦
    -steinSolDeriv N α η r (x - t) + steinSolDeriv N α η r x +
      ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hsub_t : HasDerivAt (fun y : ℝ ↦ x - y) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have h1 : HasDerivAt (fun y : ℝ ↦ steinSol N α η r (x - y))
        (-steinSolDeriv N α η r (x - t)) t := by
      simpa [Function.comp_def] using (hasDerivAt_steinSol N α η hr (x - t)).comp t hsub_t
    have h2 : HasDerivAt (fun y : ℝ ↦ steinSol N α η r x) 0 t := hasDerivAt_const t _
    have h3 : HasDerivAt (fun y : ℝ ↦ y * steinSolDeriv N α η r x)
        (steinSolDeriv N α η r x) t := by
      simpa using (hasDerivAt_id t).mul_const (steinSolDeriv N α η r x)
    have h4 : HasDerivAt (fun y : ℝ ↦
        ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) * y ^ 2)
        (((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t) t := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (((2 : ℕ) : ℝ) * t ^ 1 * 1) t :=
        (hasDerivAt_id t).pow 2
      have hmul := hp.const_mul
        ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2)
      have heq : ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) *
          (((2 : ℕ) : ℝ) * t ^ 1 * 1) =
          ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * t := by
        push_cast; ring
      rwa [heq] at hmul
    exact (((h1.sub h2).add h3).add h4).congr_deriv (by dsimp only [ψ']; ring)
  have hψ_ge : 0 ≤ ψ (1 / (N : ℝ)) := by
    obtain ⟨θ, hθ, hθ_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hinv_pos
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hψ_deriv t)
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hψ0, sub_zero, sub_zero] at hθ_eq
    have hθ_pos : 0 < θ := hθ.1
    have hθ_lt : θ < 1 / (N : ℝ) := hθ.2
    obtain ⟨ζ, hζ, hζ_eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ ↦ steinSolDeriv N α η r (x - t))
      (fun t : ℝ ↦ -steinSolSecondDeriv N α η r (x - t)) hθ_pos
      (fun t ht ↦ by
        have hsub_t : HasDerivAt (fun y : ℝ ↦ x - y) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub x
        exact ((hasDerivAt_steinSolDeriv_of_gt N α η r (by linarith [ht.2])).comp t
          hsub_t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have hsub_t : HasDerivAt (fun y : ℝ ↦ x - y) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub x
        simpa [Function.comp_def] using
          (hasDerivAt_steinSolDeriv_of_gt N α η r (by linarith [ht.2])).comp t hsub_t)
    simp only [sub_zero] at hζ_eq
    have hsec := lemma_g_second_deriv_bound hN α η r (x := x - ζ) (by linarith [hζ.2])
    have hsec_le : |steinSolSecondDeriv N α η r (x - ζ)| ≤
        (r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) :=
      hsec.trans (mul_le_mul_of_nonneg_left
        (steinTestFun_mono (by linarith [hζ.1])) (by positivity))
    have hdiff_ge : -(((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ))) * θ) ≤
        -steinSolDeriv N α η r (x - θ) + steinSolDeriv N α η r x := by
      have h1 : (steinSolDeriv N α η r (x - θ) - steinSolDeriv N α η r x) / θ ≤
          (r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
        rw [← hζ_eq]
        exact (neg_le_abs (steinSolSecondDeriv N α η r (x - ζ))).trans hsec_le
      have h2 := (div_le_iff₀ hθ_pos).mp h1
      linarith
    have hψ'_ge : 0 ≤ ψ' θ := by dsimp only [ψ']; linarith
    have hψ_div : 0 ≤ ψ (1 / (N : ℝ)) / (1 / (N : ℝ)) := by linarith
    exact (div_nonneg_iff.mp hψ_div).resolve_right (fun h ↦ by linarith) |>.1
  rw [abs_le]
  dsimp only [φ, ψ] at hφ_le hψ_ge
  have h1 : steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x +
      steinSolDeriv N α η r x / (N : ℝ) ≤
      ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
    have h := hφ_le
    have hrew : (1 / (N : ℝ)) * steinSolDeriv N α η r x = steinSolDeriv N α η r x / (N : ℝ) := by
      ring
    have hrew2 : ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) *
        (1 / (N : ℝ)) ^ 2 =
        ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
      ring
    linarith
  have h2 : -(((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) *
      steinTestFun η (r - 1) (x + 1 / (N : ℝ))) ≤
      steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x +
        steinSolDeriv N α η r x / (N : ℝ) := by
    have h := hψ_ge
    have hrew : (1 / (N : ℝ)) * steinSolDeriv N α η r x = steinSolDeriv N α η r x / (N : ℝ) := by
      ring
    have hrew2 : ((r : ℝ) * (N : ℝ) ^ α * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) / 2) *
        (1 / (N : ℝ)) ^ 2 =
        ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
      ring
    linarith
  exact ⟨h2, h1⟩

end GradientBounds

/-! ### 3. Generator comparison and iterative moment bound
(`\eqref{eq: key}`--`\eqref{eq: key 1}`) -/

section GeneratorComparison

/-- Exact JFSQ generator evaluation on `q ↦ g(totalQueueLen q / N)`
(`\eqref{gen-diff-expand}`). -/
theorem jumpGenerator_steinSol_eq {N b : ℕ} (hN : 0 < N) {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hprob : IsJFSQRouting μ prob)
    (α η : ℝ) (r : ℕ) (q : QueueState N b) :
    ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob)
        (fun s : QueueState N b ↦ steinSol N α η r (totalQueueLen s / (N : ℝ))) q =
      lam * (N : ℝ) * (if minQueueLen q = b then 0 else 1) *
        (steinSol N α η r (totalQueueLen q / (N : ℝ) + 1 / (N : ℝ)) -
          steinSol N α η r (totalQueueLen q / (N : ℝ))) +
      (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) *
        (steinSol N α η r (totalQueueLen q / (N : ℝ) - 1 / (N : ℝ)) -
          steinSol N α η r (totalQueueLen q / (N : ℝ))) := by
  classical
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [jumpGenerator_jfsqRateKernel_eq]
  congr 1
  · by_cases hfull : minQueueLen q = b
    · simp only [hfull, ↓reduceIte, mul_zero, zero_mul]
      have hall : ∀ n : Fin N, (q n : ℕ) = b := (minQueueLen_eq_b_iff hN q).mp hfull
      have hzero : ∀ n : Fin N, addJob q n = q := fun n ↦ (addJob_eq_self_iff q n).mpr (hall n)
      simp [hzero]
    · simp only [hfull, ↓reduceIte, mul_one]
      have hex_lt : ∃ m : Fin N, (q m : ℕ) < b := by
        by_contra hno; push Not at hno
        have hall : ∀ n : Fin N, (q n : ℕ) = b := fun n ↦
          le_antisymm (Nat.lt_succ_iff.mp (q n).isLt) (hno n)
        exact hfull ((minQueueLen_eq_b_iff hN q).mpr hall)
      obtain ⟨m, hm_lt⟩ := hex_lt
      have hterm : ∀ n : Fin N,
          lam * (N : ℝ) * prob q n *
              (steinSol N α η r (totalQueueLen (addJob q n) / (N : ℝ)) -
                steinSol N α η r (totalQueueLen q / (N : ℝ))) =
            (lam * (N : ℝ) *
              (steinSol N α η r (totalQueueLen q / (N : ℝ) + 1 / (N : ℝ)) -
                steinSol N α η r (totalQueueLen q / (N : ℝ)))) * prob q n := by
        intro n
        by_cases hp : prob q n = 0
        · simp [hp]
        · have hp_pos : 0 < prob q n := lt_of_le_of_ne (hprob.nonneg q n) (Ne.symm hp)
          have hn_lt : (q n : ℕ) < b := lt_of_le_of_lt (hprob.shortest q n m hp_pos) hm_lt
          have hq_add : totalQueueLen (addJob q n) / (N : ℝ) =
              totalQueueLen q / (N : ℝ) + 1 / (N : ℝ) := by
            rw [totalQueueLen_addJob_of_lt q hn_lt, add_div]
          rw [hq_add]; ring
      simp_rw [hterm, ← Finset.mul_sum, hprob.sum_eq_one q, mul_one]
  · have hterm : ∀ n : Fin N,
        μ n * (steinSol N α η r (totalQueueLen (subJob q n) / (N : ℝ)) -
            steinSol N α η r (totalQueueLen q / (N : ℝ))) =
          (if 1 ≤ (q n : ℕ) then μ n else 0) *
            (steinSol N α η r (totalQueueLen q / (N : ℝ) - 1 / (N : ℝ)) -
              steinSol N α η r (totalQueueLen q / (N : ℝ))) := by
      intro n
      by_cases hn0 : (q n : ℕ) = 0
      · have hsub : subJob q n = q := (subJob_eq_self_iff q n).mpr hn0
        simp [hn0, hsub]
      · have h1 : 1 ≤ (q n : ℕ) := Nat.one_le_iff_ne_zero.mpr hn0
        have hq_sub : totalQueueLen (subJob q n) / (N : ℝ) =
            totalQueueLen q / (N : ℝ) - 1 / (N : ℝ) := by
          rw [totalQueueLen_subJob_of_pos q h1, sub_div]
        simp [h1, hq_sub]
    simp_rw [hterm, ← Finset.sum_mul]

/-- Pointwise Stein generator discrepancy inequality (`\eqref{G-expansion-SSC}`--`\eqref{Bound-2}`):
for every state `q`, `h^r(q̄) - (L g)(q)` is bounded by the heavy-traffic service-rate deficit on
`{q̄ > η + 1/N}` plus the gradient error `2^{r+1} / N^{r-α}` plus the second-derivative term
`(r / N^{1-α}) h^{r-1}(q̄ + 1/N)`. -/
theorem stein_pointwise_generator_bound {N b : ℕ} (hN : 0 < N) {lam α η : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 - (N : ℝ) ^ (-α))
    (hμ_pos : ∀ n, 0 < μ n) (hμ_sum : ∑ n : Fin N, μ n = (N : ℝ))
    (hprob : IsJFSQRouting μ prob) {r : ℕ} (hr : 1 ≤ r) (q : QueueState N b) :
    steinTestFun η r (totalQueueLen q / (N : ℝ)) -
        ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob)
          (fun s : QueueState N b ↦ steinSol N α η r (totalQueueLen s / (N : ℝ))) q ≤
      (if η + 1 / (N : ℝ) < totalQueueLen q / (N : ℝ) then
        (N : ℝ) ^ α * steinTestFun η r (totalQueueLen q / (N : ℝ)) *
          (lam + (N : ℝ) ^ (-α) -
            (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
      else 0) +
      (2 : ℝ) ^ (r + 1) / (N : ℝ) ^ ((r : ℝ) - α) +
      ((r : ℝ) / (N : ℝ) ^ (1 - α)) *
        steinTestFun η (r - 1) (totalQueueLen q / (N : ℝ) + 1 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let x : ℝ := totalQueueLen q / (N : ℝ)
  let σ : ℝ := (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ)
  let a : ℝ := lam * (if minQueueLen q = b then 0 else 1)
  have ha0 : 0 ≤ a := by dsimp only [a]; split_ifs <;> linarith
  have ha_le_lam : a ≤ lam := by dsimp only [a]; split_ifs <;> linarith
  have hσ0 : 0 ≤ σ := div_nonneg (Finset.sum_nonneg fun n _ ↦ by
    split_ifs <;> [exact (hμ_pos n).le; exact le_rfl]) hN_pos.le
  have hσ1 : σ ≤ 1 := by
    dsimp only [σ]
    rw [div_le_one hN_pos, ← hμ_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    split_ifs <;> [exact le_rfl; exact (hμ_pos n).le]
  have hcoeff_le_two : (N : ℝ) ^ (-α) + a + σ ≤ 2 := by linarith
  have hrewrite : steinTestFun η r x -
      ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob)
        (fun s : QueueState N b ↦ steinSol N α η r (totalQueueLen s / (N : ℝ))) q =
      steinSolDeriv N α η r x * (-((N : ℝ) ^ (-α))) -
        (a * ((N : ℝ) * (steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x)) +
         σ * ((N : ℝ) * (steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x))) := by
    rw [← steinSolDeriv_mul_neg_rpow_eq hN α η hr x, jumpGenerator_steinSol_eq hN hprob α η r q]
    dsimp only [x, a, σ]
    congr 1
    congr 1 <;> [ring; (field_simp [hN_pos.ne'])]
  rw [hrewrite]
  by_cases hlow : x < η - 1 / (N : ℝ)
  · have hinv_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    have hg0 : steinSolDeriv N α η r x = 0 := steinSolDeriv_of_lt (by linarith)
    have hg1 : steinSol N α η r (x + 1 / (N : ℝ)) = 0 := steinSol_of_lt (by linarith)
    have hg2 : steinSol N α η r x = 0 := steinSol_of_lt (by linarith)
    have hg3 : steinSol N α η r (x - 1 / (N : ℝ)) = 0 := steinSol_of_lt (by linarith)
    have hnot_hi : ¬ (η + 1 / (N : ℝ) < totalQueueLen q / (N : ℝ)) := by
      change ¬ (η + 1 / (N : ℝ) < x); linarith
    simp only [hg0, hg1, hg2, hg3, hnot_hi, ↓reduceIte, zero_mul, sub_self, mul_zero, add_zero,
      zero_add]
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (r + 1) / (N : ℝ) ^ ((r : ℝ) - α) := by positivity
    have h2 : (0 : ℝ) ≤ ((r : ℝ) / (N : ℝ) ^ (1 - α)) *
        steinTestFun η (r - 1) (x + 1 / (N : ℝ)) :=
      mul_nonneg (by positivity) (steinTestFun_nonneg _ _ _)
    linarith
  · by_cases hmid : x ≤ η + 1 / (N : ℝ)
    · have hnot_hi : ¬ (η + 1 / (N : ℝ) < totalQueueLen q / (N : ℝ)) := not_lt.mpr hmid
      simp only [hnot_hi, ↓reduceIte, zero_add]
      have h12 : 1 / (N : ℝ) ≤ 2 / (N : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hN_pos.le
      have hb0 := lemma_g_deriv_bound hN α η r (x := x) (by linarith)
      have hb1 := steinSol_add_inv_mid_bound hN α η hr hmid
      have hb2 := steinSol_sub_inv_mid_bound hN α η hr hmid
      have hterm0 : steinSolDeriv N α η r x * (-((N : ℝ) ^ (-α))) ≤
          ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α)) * (N : ℝ) ^ (-α) := by
        calc steinSolDeriv N α η r x * (-((N : ℝ) ^ (-α)))
            ≤ |steinSolDeriv N α η r x * (-((N : ℝ) ^ (-α)))| := le_abs_self _
          _ = |steinSolDeriv N α η r x| * (N : ℝ) ^ (-α) := by
              rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hN_pos _)]
          _ ≤ ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α)) * (N : ℝ) ^ (-α) :=
              mul_le_mul_of_nonneg_right hb0 (Real.rpow_pos_of_pos hN_pos _).le
      have hN_mul : (N : ℝ) * ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) + 1 - α)) =
          (2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α) := by
        have hrpow : (N : ℝ) ^ ((r : ℝ) + 1 - α) = (N : ℝ) * (N : ℝ) ^ ((r : ℝ) - α) := by
          have : (r : ℝ) + 1 - α = 1 + ((r : ℝ) - α) := by ring
          rw [this, Real.rpow_add hN_pos, Real.rpow_one]
        rw [hrpow]; field_simp [hN_pos.ne']
      have hterm1 : -(a * ((N : ℝ) * (steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x))) ≤
          a * ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α)) := by
        calc -(a * ((N : ℝ) * (steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x)))
            = a * ((N : ℝ) * -(steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x)) := by
              ring
          _ ≤ a * ((N : ℝ) * |steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (neg_le_abs _) hN_pos.le) ha0
          _ ≤ a * ((N : ℝ) * ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) + 1 - α))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb1 hN_pos.le) ha0
          _ = a * ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α)) := by rw [hN_mul]
      have hterm2 : -(σ * ((N : ℝ) * (steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x))) ≤
          σ * ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α)) := by
        calc -(σ * ((N : ℝ) * (steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x)))
            = σ * ((N : ℝ) * -(steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x)) := by
              ring
          _ ≤ σ * ((N : ℝ) * |steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (neg_le_abs _) hN_pos.le) hσ0
          _ ≤ σ * ((N : ℝ) * ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) + 1 - α))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 hN_pos.le) hσ0
          _ = σ * ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α)) := by rw [hN_mul]
      have hsum_le : ((N : ℝ) ^ (-α) + a + σ) * ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α)) ≤
          (2 : ℝ) ^ (r + 1) / (N : ℝ) ^ ((r : ℝ) - α) := by
        calc ((N : ℝ) ^ (-α) + a + σ) * ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α))
            ≤ 2 * ((2 : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α)) :=
              mul_le_mul_of_nonneg_right hcoeff_le_two (by positivity)
          _ = (2 : ℝ) ^ (r + 1) / (N : ℝ) ^ ((r : ℝ) - α) := by
              rw [pow_succ]; ring
      have h2_nonneg : (0 : ℝ) ≤ ((r : ℝ) / (N : ℝ) ^ (1 - α)) *
          steinTestFun η (r - 1) (x + 1 / (N : ℝ)) :=
        mul_nonneg (by positivity) (steinTestFun_nonneg _ _ _)
      linarith
    · have hhi : η + 1 / (N : ℝ) < totalQueueLen q / (N : ℝ) := lt_of_not_ge hmid
      simp only [hhi, ↓reduceIte]
      have hηx : η ≤ x := by linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
      have hg' : steinSolDeriv N α η r x = -((N : ℝ) ^ α) * steinTestFun η r x := by
        simp [steinSolDeriv, hηx, steinTestFun_eq_pow_of_ge r hηx]
      have hb1 := steinSol_add_inv_high_bound hN α η hr hhi
      have hb2 := steinSol_sub_inv_high_bound hN α η hr hhi
      have halg : steinSolDeriv N α η r x * (-((N : ℝ) ^ (-α))) -
          (a * ((N : ℝ) * (steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x)) +
           σ * ((N : ℝ) * (steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x))) =
          (N : ℝ) ^ α * steinTestFun η r x * ((N : ℝ) ^ (-α) + a - σ) -
          a * (N : ℝ) * (steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x -
            steinSolDeriv N α η r x / (N : ℝ)) -
          σ * (N : ℝ) * (steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x +
            steinSolDeriv N α η r x / (N : ℝ)) := by
        rw [hg']
        field_simp [hN_pos.ne']
        ring
      rw [halg]
      have hfirst : (N : ℝ) ^ α * steinTestFun η r x * ((N : ℝ) ^ (-α) + a - σ) ≤
          (N : ℝ) ^ α * steinTestFun η r x * (lam + (N : ℝ) ^ (-α) - σ) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (Real.rpow_pos_of_pos hN_pos _).le (steinTestFun_nonneg _ _ _))
      have hN_sec : (N : ℝ) * ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) =
          ((r : ℝ) / (N : ℝ) ^ (1 - α)) / 2 := by
        have hrpow : (N : ℝ) ^ (1 - α) = (N : ℝ) * ((N : ℝ) ^ α)⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one, Real.rpow_neg hN_pos.le]
        rw [hrpow]; field_simp [hN_pos.ne']
      have ht1 : -(a * (N : ℝ) * (steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x -
          steinSolDeriv N α η r x / (N : ℝ))) ≤
          a * (((r : ℝ) / (N : ℝ) ^ (1 - α)) / 2) *
            steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
        have h1 : -(a * (N : ℝ) * (steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x -
            steinSolDeriv N α η r x / (N : ℝ))) ≤
            a * ((N : ℝ) * (((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) *
              steinTestFun η (r - 1) (x + 1 / (N : ℝ)))) := by
          have h := (abs_le.mp hb1).1
          nlinarith [mul_nonneg ha0 hN_pos.le]
        calc -(a * (N : ℝ) * (steinSol N α η r (x + 1 / (N : ℝ)) - steinSol N α η r x -
              steinSolDeriv N α η r x / (N : ℝ)))
            ≤ a * ((N : ℝ) * (((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) *
                steinTestFun η (r - 1) (x + 1 / (N : ℝ)))) := h1
          _ = a * ((N : ℝ) * ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2))) *
                steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by ring
          _ = a * (((r : ℝ) / (N : ℝ) ^ (1 - α)) / 2) *
                steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by rw [hN_sec]
      have ht2 : -(σ * (N : ℝ) * (steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x +
          steinSolDeriv N α η r x / (N : ℝ))) ≤
          σ * (((r : ℝ) / (N : ℝ) ^ (1 - α)) / 2) *
            steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
        have h1 : -(σ * (N : ℝ) * (steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x +
            steinSolDeriv N α η r x / (N : ℝ))) ≤
            σ * ((N : ℝ) * (((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) *
              steinTestFun η (r - 1) (x + 1 / (N : ℝ)))) := by
          have h := (abs_le.mp hb2).1
          nlinarith [mul_nonneg hσ0 hN_pos.le]
        calc -(σ * (N : ℝ) * (steinSol N α η r (x - 1 / (N : ℝ)) - steinSol N α η r x +
              steinSolDeriv N α η r x / (N : ℝ)))
            ≤ σ * ((N : ℝ) * (((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2)) *
                steinTestFun η (r - 1) (x + 1 / (N : ℝ)))) := h1
          _ = σ * ((N : ℝ) * ((r : ℝ) * (N : ℝ) ^ α / (2 * (N : ℝ) ^ 2))) *
                steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by ring
          _ = σ * (((r : ℝ) / (N : ℝ) ^ (1 - α)) / 2) *
                steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by rw [hN_sec]
      have hsec_sum : (a + σ) * (((r : ℝ) / (N : ℝ) ^ (1 - α)) / 2) *
          steinTestFun η (r - 1) (x + 1 / (N : ℝ)) ≤
          ((r : ℝ) / (N : ℝ) ^ (1 - α)) * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
        have has2 : a + σ ≤ 2 := by linarith [Real.rpow_pos_of_pos hN_pos (-α)]
        have hnonneg : 0 ≤ (((r : ℝ) / (N : ℝ) ^ (1 - α)) / 2) *
            steinTestFun η (r - 1) (x + 1 / (N : ℝ)) :=
          mul_nonneg (by positivity) (steinTestFun_nonneg _ _ _)
        calc (a + σ) * (((r : ℝ) / (N : ℝ) ^ (1 - α)) / 2) *
              steinTestFun η (r - 1) (x + 1 / (N : ℝ))
            = (a + σ) * ((((r : ℝ) / (N : ℝ) ^ (1 - α)) / 2) *
                steinTestFun η (r - 1) (x + 1 / (N : ℝ))) := by ring
          _ ≤ 2 * ((((r : ℝ) / (N : ℝ) ^ (1 - α)) / 2) *
                steinTestFun η (r - 1) (x + 1 / (N : ℝ))) :=
              mul_le_mul_of_nonneg_right has2 hnonneg
          _ = ((r : ℝ) / (N : ℝ) ^ (1 - α)) * steinTestFun η (r - 1) (x + 1 / (N : ℝ)) := by
              ring
      have hgrad_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (r + 1) / (N : ℝ) ^ ((r : ℝ) - α) := by positivity
      linarith

/-- Stationary Stein moment inequality (`\eqref{eq: key}`--`\eqref{eq: key 1}` in
`arXiv:2509.23918v1`): taking expectations under `jfsqStationary` eliminates `𝔼[L g(Q)] = 0`. -/
theorem stein_stationary_moment_step {N b : ℕ} (hN : 0 < N) {lam α η : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 - (N : ℝ) ^ (-α))
    (hμ_pos : ∀ n, 0 < μ n) (hμ_sum : ∑ n : Fin N, μ n = (N : ℝ))
    (hprob : IsJFSQRouting μ prob) {r : ℕ} (hr : 1 ≤ r) :
    let π := jfsqStationary hlam_pos hμ_pos hprob
    ∑ q : QueueState N b, π.real {q} * steinTestFun η r (totalQueueLen q / (N : ℝ)) ≤
      (∑ q : QueueState N b, π.real {q} *
        (if η + 1 / (N : ℝ) < totalQueueLen q / (N : ℝ) then
          (N : ℝ) ^ α * steinTestFun η r (totalQueueLen q / (N : ℝ)) *
            (lam + (N : ℝ) ^ (-α) -
              (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
        else 0)) +
      (2 : ℝ) ^ (r + 1) / (N : ℝ) ^ ((r : ℝ) - α) +
      ((r : ℝ) / (N : ℝ) ^ (1 - α)) *
        (∑ q : QueueState N b, π.real {q} *
          steinTestFun η (r - 1) (totalQueueLen q / (N : ℝ) + 1 / (N : ℝ))) := by
  intro π
  have : IsProbabilityMeasure π := isProbabilityMeasure_jfsqStationary hlam_pos hμ_pos hprob
  have hinv := isJumpInvariant_jfsqStationary hlam_pos hμ_pos hprob
  have huniv : ∑ q : QueueState N b, π.real {q} = 1 := by
    simp only [Measure.real_def, ← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _),
      ← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
    simp [Set.iUnion_of_singleton]
  have hzero : ∑ q : QueueState N b, π.real {q} *
      ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob)
        (fun s : QueueState N b ↦ steinSol N α η r (totalQueueLen s / (N : ℝ))) q = 0 :=
    isJumpInvariant_iff_sum.mp hinv _
  have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left
      (stein_pointwise_generator_bound hN hlam_pos hlam_le hμ_pos hμ_sum hprob (η := η) hr q)
      (measureReal_nonneg (μ := π) (s := {q}))
  have h1 : (∑ q : QueueState N b, π.real {q} *
      (steinTestFun η r (totalQueueLen q / (N : ℝ)) -
        ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob)
          (fun s : QueueState N b ↦ steinSol N α η r (totalQueueLen s / (N : ℝ))) q)) =
      ∑ q : QueueState N b, π.real {q} * steinTestFun η r (totalQueueLen q / (N : ℝ)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hzero, sub_zero]
  have h2 : (∑ q : QueueState N b, π.real {q} *
      (((if η + 1 / (N : ℝ) < totalQueueLen q / (N : ℝ) then
          (N : ℝ) ^ α * steinTestFun η r (totalQueueLen q / (N : ℝ)) *
            (lam + (N : ℝ) ^ (-α) - (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
        else 0) +
        2 ^ (r + 1) / (N : ℝ) ^ ((r : ℝ) - α)) +
        ((r : ℝ) / (N : ℝ) ^ (1 - α)) *
          steinTestFun η (r - 1) (totalQueueLen q / (N : ℝ) + 1 / (N : ℝ)))) =
      (∑ q : QueueState N b, π.real {q} *
        (if η + 1 / (N : ℝ) < totalQueueLen q / (N : ℝ) then
          (N : ℝ) ^ α * steinTestFun η r (totalQueueLen q / (N : ℝ)) *
            (lam + (N : ℝ) ^ (-α) - (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
        else 0)) +
      2 ^ (r + 1) / (N : ℝ) ^ ((r : ℝ) - α) +
      ((r : ℝ) / (N : ℝ) ^ (1 - α)) *
        (∑ q : QueueState N b, π.real {q} *
          steinTestFun η (r - 1) (totalQueueLen q / (N : ℝ) + 1 / (N : ℝ))) := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (π.real _), ← Finset.sum_mul,
      ← Finset.mul_sum]
    rw [huniv, one_mul]
  rw [h1] at hsum
  exact hsum.trans_eq h2
end GeneratorComparison

/-! ### 4. Iterative moment recursion solver
(`\eqref{eq:rec_expand}`--`\eqref{eq:finalres sup}`) -/

section IterativeRecursion

/-- Geometric-sum iterative moment bound solver
(`\eqref{eq:rec_expand}`--`\eqref{eq:moment_bound_sum}`): if `M : ℕ → ℝ` satisfies `M 0 ≤ 1` and
`M j ≤ K * (2^{j+2} + 2) / N^{j - α} + (C * j / N^{1 - α}) * M (j - 1)` for `1 ≤ j ≤ r` with
`0 ≤ α`, then for all `j ≤ r`, `M j` is bounded by `(C * r / N^{1 - α})^j` plus
`5 * K * ∑ i ∈ range j, (C * r / N^{1 - α})^i * (2 / N^{1 - α})^{j - i}`. -/
theorem iterative_moment_bound_geom {N r : ℕ} (hN : 0 < N) {α K C : ℝ}
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hC : 0 < C)
    {M : ℕ → ℝ} (hM0 : M 0 ≤ 1)
    (hrec : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      M j ≤ K * ((2 : ℝ) ^ (j + 2) + 2) / (N : ℝ) ^ ((j : ℝ) - α) +
        (C * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1)) :
    ∀ j : ℕ, j ≤ r →
      M j ≤ (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ j +
        5 * K * ∑ i ∈ Finset.range j,
          (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (j - i) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  intro j
  induction j with
  | zero =>
    intro _
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    exact hM0
  | succ k ih =>
    intro hk1
    have hk : k ≤ r := Nat.le_of_succ_le hk1
    have hstep := hrec (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk1
    simp only [Nat.add_sub_cancel] at hstep
    have hM_k := ih hk
    have hM_k_nonneg : 0 ≤ (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ k +
        5 * K * ∑ i ∈ Finset.range k,
          (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i) := by
      positivity
    have hcoeff : C * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α) ≤
        C * (r : ℝ) / (N : ℝ) ^ (1 - α) := by
      apply div_le_div_of_nonneg_right _ hN1a_pos.le
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk1) hC.le
    have hprod_le : (C * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α)) * M k ≤
        (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) *
          ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ k +
            5 * K * ∑ i ∈ Finset.range k,
              (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i)) := by
      calc (C * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α)) * M k
          ≤ (C * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α)) *
              ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ k +
                5 * K * ∑ i ∈ Finset.range k,
                  (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                    ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i)) :=
            mul_le_mul_of_nonneg_left hM_k (by positivity)
        _ ≤ (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) *
              ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ k +
                5 * K * ∑ i ∈ Finset.range k,
                  (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                    ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i)) :=
            mul_le_mul_of_nonneg_right hcoeff hM_k_nonneg
    have hpow_two : (2 : ℝ) ^ (k + 1 + 2) + 2 ≤ 5 * (2 : ℝ) ^ (k + 1) := by
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        have h : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
        simpa using h
      have h2 : (2 : ℝ) ^ (k + 1 + 2) = 4 * (2 : ℝ) ^ (k + 1) := by
        rw [pow_add]; norm_num; ring
      linarith
    have hrpow_le : ((N : ℝ) ^ (1 - α)) ^ (k + 1) ≤ (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - α) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - α)) (k + 1),
        ← Real.rpow_mul hN_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      push_cast
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hterm1 : K * ((2 : ℝ) ^ (k + 1 + 2) + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - α) ≤
        5 * K * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) := by
      calc K * ((2 : ℝ) ^ (k + 1 + 2) + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - α)
          ≤ (5 * K * (2 : ℝ) ^ (k + 1)) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - α) := by
            apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hN_pos _).le
            nlinarith
        _ ≤ (5 * K * (2 : ℝ) ^ (k + 1)) / ((N : ℝ) ^ (1 - α)) ^ (k + 1) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hN1a_pos _) hrpow_le
        _ = 5 * K * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) := by
            rw [div_pow]; ring
    have hsum_split : ∑ i ∈ Finset.range (k + 1),
          (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1 - i) =
        ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) +
          (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) *
            ∑ i ∈ Finset.range k,
              (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ']
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc M (k + 1)
        ≤ K * ((2 : ℝ) ^ (k + 1 + 2) + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - α) +
            (C * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α)) * M k := hstep
      _ ≤ 5 * K * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) +
            (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) *
              ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ k +
                5 * K * ∑ i ∈ Finset.range k,
                  (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                    ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i)) := add_le_add hterm1 hprod_le
      _ = (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) +
            5 * K * (((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) +
              (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) *
                ∑ i ∈ Finset.range k,
                  (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                    ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i)) := by
            rw [pow_succ']; ring
      _ = (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) +
            5 * K * ∑ i ∈ Finset.range (k + 1),
              (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1 - i) := by
            rw [hsum_split]

/-- Sub-Halfin-Whitt specialization (`\eqref{eq:finalres sup}`): for `2 ≤ C` and `1 ≤ r`,
`M r ≤ 17 * (2 * C * r / N^{1 - α})^r`. -/
theorem iterative_moment_bound_sub {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r) {α C : ℝ}
    (hα : 0 ≤ α) (hC : 2 ≤ C)
    {M : ℕ → ℝ} (hM0 : M 0 ≤ 1)
    (hrec : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      M j ≤ ((2 : ℝ) ^ (j + 2) + 2) / (N : ℝ) ^ ((j : ℝ) - α) +
        (C * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1)) :
    M r ≤ 17 * (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hC_pos : 0 < C := by linarith
  have hgeom := iterative_moment_bound_geom hN hα zero_le_one hC_pos hM0
    (fun j hj1 hjr ↦ by simpa using hrec j hj1 hjr) r le_rfl
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h2_le_Cr : (2 : ℝ) / (N : ℝ) ^ (1 - α) ≤ C * (r : ℝ) / (N : ℝ) ^ (1 - α) := by
    apply div_le_div_of_nonneg_right _ hN1a_pos.le
    nlinarith
  have hterm : ∀ i ∈ Finset.range r,
      (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) ≤
        (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
    intro i hi
    have hir : i ≤ r := Nat.le_of_lt (Finset.mem_range.mp hi)
    calc (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)
        ≤ (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
            (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2_le_Cr _) (by positivity)
      _ = (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ (i + (r - i)) := (pow_add _ _ _).symm
      _ = (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by rw [Nat.add_sub_of_le hir]
  have hr_le_two : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
  have hbase : C * (r : ℝ) / (N : ℝ) ^ (1 - α) ≤ 2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α) := by
    apply div_le_div_of_nonneg_right _ hN1a_pos.le
    nlinarith
  have hsum_le : ∑ i ∈ Finset.range r,
      (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) ≤
      (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
    calc ∑ i ∈ Finset.range r,
          (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)
        ≤ ∑ _i ∈ Finset.range r, (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r :=
          Finset.sum_le_sum hterm
      _ = (r : ℝ) * (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by simp
      _ ≤ (2 : ℝ) ^ r * (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r :=
          mul_le_mul_of_nonneg_right hr_le_two (by positivity)
      _ = (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
          rw [← mul_pow]; congr 1; ring
  calc M r
      ≤ (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r +
          5 * 1 * ∑ i ∈ Finset.range r,
            (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) := hgeom
    _ ≤ (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r +
          5 * (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
        linarith [pow_le_pow_left₀ (by positivity) hbase r]
    _ = 6 * (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by ring
    _ ≤ 17 * (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
        nlinarith [show (0 : ℝ) ≤ (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r by positivity]

/-- Super-Halfin-Whitt specialization (`C = 2`): for `1 ≤ r`,
`M r ≤ 10 * (2 * r / N^{1 - α})^r`. -/
theorem iterative_moment_bound_super {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r) {α : ℝ}
    (hα : 0 ≤ α)
    {M : ℕ → ℝ} (hM0 : M 0 ≤ 1)
    (hrec : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      M j ≤ ((2 : ℝ) ^ (j + 2) + 2) / (N : ℝ) ^ ((j : ℝ) - α) +
        (2 * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1)) :
    M r ≤ 10 * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hgeom := iterative_moment_bound_geom hN hα zero_le_one (by norm_num : (0 : ℝ) < 2) hM0
    (fun j hj1 hjr ↦ by simpa using hrec j hj1 hjr) r le_rfl
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hterm : ∀ i ∈ Finset.range r,
      (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) ≤
        (r : ℝ) ^ (r - 1) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
    intro i hi
    have hir_lt : i < r := Finset.mem_range.mp hi
    have hir : i ≤ r := Nat.le_of_lt hir_lt
    have hi_le : i ≤ r - 1 := Nat.le_sub_one_of_lt hir_lt
    have hsplit_pow : (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i =
        (r : ℝ) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ i := by
      rw [← mul_pow]; congr 1; ring
    rw [hsplit_pow]
    calc (r : ℝ) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
            ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)
        = (r : ℝ) ^ i * (((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
            ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)) := by ring
      _ = (r : ℝ) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (i + (r - i)) := by rw [pow_add]
      _ = (r : ℝ) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by rw [Nat.add_sub_of_le hir]
      _ ≤ (r : ℝ) ^ (r - 1) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr_ge hi_le) (by positivity)
  have hsum_le : ∑ i ∈ Finset.range r,
      (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) ≤
      (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
    calc ∑ i ∈ Finset.range r,
          (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)
        ≤ ∑ _i ∈ Finset.range r, (r : ℝ) ^ (r - 1) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r :=
          Finset.sum_le_sum hterm
      _ = (r : ℝ) * ((r : ℝ) ^ (r - 1) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r) := by simp
      _ = ((r : ℝ) ^ 1 * (r : ℝ) ^ (r - 1)) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by ring
      _ = (r : ℝ) ^ (1 + (r - 1)) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by rw [pow_add]
      _ = (r : ℝ) ^ r * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by rw [Nat.add_sub_of_le hr]
      _ = (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by rw [← mul_pow]; congr 1; ring
  calc M r
      ≤ (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r +
          5 * 1 * ∑ i ∈ Finset.range r,
            (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) := hgeom
    _ ≤ (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r + 5 * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
        linarith
    _ = 6 * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by ring
    _ ≤ 10 * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
        nlinarith [show (0 : ℝ) ≤ (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r by positivity]

end IterativeRecursion

end Papers.arxiv_2509_23918
