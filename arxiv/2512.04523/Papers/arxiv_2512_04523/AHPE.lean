module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Thomas Madden, Yang Zheng,
   "An accelerated proximal bundle method for convex optimization", arXiv:2512.04523 (v2),
   https://arxiv.org/abs/2512.04523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04523.AHPEEstimateSeq

/-!
# Simplified Accelerated Hybrid Proximal Extragradient (A-HPE) Framework

Potential-function convergence proof (`lemma:key-identity`, `lemma:potential`,
`thm:monteiro-conv-main`), constructive sequence existence, and joint standing-hypothesis
non-vacuity witnesses for Simplified A-HPE (`alg:A-HPE-simplified`) from Feng-Yi Liao, Thomas
Madden, and Yang Zheng, *An accelerated proximal bundle method for convex optimization*
(`arXiv:2512.04523v2`), following Monteiro and Svaiter (2013).
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section SimplifiedAHPE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Appendix C: Alternative Potential-Function Proof of Simplified A-HPE -/

/-- Key inner-product identity (`lemma:key-identity`, Appendix C):
`a_k ⟪v_k, u - x_{k+1}⟫ + A_k ⟪v_k, x_k - x_{k+1}⟫ =
(ρ / 2) ‖z_{k+1} - u‖^2 + (A_{k+1} / (2 ρ)) ‖v_k‖^2 - (ρ / 2) ‖z_k - u‖^2`. -/
theorem ahpe_key_identity {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) (u : E) :
    ahpeStepA k * ⟪v k, u - x (k + 1)⟫ + ahpeCumA k * ⟪v k, x k - x (k + 1)⟫ =
      ρ / 2 * ‖z (k + 1) - u‖ ^ 2 + ahpeCumA (k + 1) / (2 * ρ) * ‖v k‖ ^ 2 -
        ρ / 2 * ‖z k - u‖ ^ 2 := by
  have hApos := (ahpeCumA_succ_pos k).ne'
  have hAx : ahpeCumA k • x k = ahpeCumA (k + 1) • y k - ahpeStepA k • z k := by
    have hy := hseq.y_eq k
    have hsmul : ahpeCumA (k + 1) • y k = ahpeCumA k • x k + ahpeStepA k • z k := by
      rw [hy, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hApos, mul_div_cancel₀ _ hApos]
    exact eq_sub_of_add_eq hsmul.symm
  have hcomb : ahpeStepA k • (u - x (k + 1)) + ahpeCumA k • (x k - x (k + 1)) =
      ahpeStepA k • (u - z k) + ahpeCumA (k + 1) • (y k - x (k + 1)) := by
    have hsum : ahpeCumA k + ahpeStepA k = ahpeCumA (k + 1) := (ahpeCumA_succ k).symm
    calc ahpeStepA k • (u - x (k + 1)) + ahpeCumA k • (x k - x (k + 1))
        = ahpeStepA k • u + ahpeCumA k • x k - (ahpeCumA k + ahpeStepA k) • x (k + 1) := by
            module
      _ = ahpeStepA k • u + (ahpeCumA (k + 1) • y k - ahpeStepA k • z k) -
            ahpeCumA (k + 1) • x (k + 1) := by
            rw [hAx, hsum]
      _ = ahpeStepA k • (u - z k) + ahpeCumA (k + 1) • (y k - x (k + 1)) := by
            module
  have hyx : y k - x (k + 1) = ρ⁻¹ • v k := by
    rw [hseq.x_succ_eq k]
    abel
  have hpart1 : ahpeStepA k * ⟪v k, u - x (k + 1)⟫ + ahpeCumA k * ⟪v k, x k - x (k + 1)⟫ =
      ahpeStepA k * ⟪v k, u - z k⟫ + ahpeCumA (k + 1) / ρ * ‖v k‖ ^ 2 := by
    calc ahpeStepA k * ⟪v k, u - x (k + 1)⟫ + ahpeCumA k * ⟪v k, x k - x (k + 1)⟫
        = ⟪v k, ahpeStepA k • (u - x (k + 1)) + ahpeCumA k • (x k - x (k + 1))⟫ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = ⟪v k, ahpeStepA k • (u - z k) + ahpeCumA (k + 1) • (y k - x (k + 1))⟫ := by
            rw [hcomb]
      _ = ahpeStepA k * ⟪v k, u - z k⟫ + ahpeCumA (k + 1) / ρ * ‖v k‖ ^ 2 := by
            rw [hyx, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_mul_inv]
            ring
  have hzdiff : z (k + 1) - u = -((ahpeStepA k * ρ⁻¹) • v k) + (z k - u) := by
    rw [hseq.z_succ_eq k, hyx, smul_smul]
    abel
  have hpart2 : ahpeStepA k * ⟪v k, u - z k⟫ =
      ρ / 2 * ‖z (k + 1) - u‖ ^ 2 - ahpeCumA (k + 1) / (2 * ρ) * ‖v k‖ ^ 2 -
        ρ / 2 * ‖z k - u‖ ^ 2 := by
    rw [hzdiff, norm_add_sq_real, norm_neg, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (ahpeStepA_pos k).le (inv_nonneg.2 hρ.le)),
      inner_neg_left, real_inner_smul_left, ahpeCumA_succ_eq_sq k]
    have hinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
    have h1 : ρ / 2 * (2 * -(ahpeStepA k * ρ⁻¹ * ⟪v k, z k - u⟫)) =
        -(ρ * ρ⁻¹) * ahpeStepA k * ⟪v k, z k - u⟫ := by ring
    have h2 : ρ / 2 * (ahpeStepA k * ρ⁻¹ * ‖v k‖) ^ 2 =
        (ρ * ρ⁻¹) * (ahpeStepA k ^ 2 / (2 * ρ) * ‖v k‖ ^ 2) := by
      field_simp
    have hneg : ⟪v k, u - z k⟫ = -⟪v k, z k - u⟫ := by
      have : u - z k = -(z k - u) := by abel
      rw [this, inner_neg_right]
    linear_combination h1 + h2 + (ahpeStepA k) * hneg +
      (ahpeStepA k * ⟪v k, z k - u⟫ - ahpeStepA k ^ 2 / (2 * ρ) * ‖v k‖ ^ 2) * hinv
  rw [hpart1, hpart2]
  have hhalf : ahpeCumA (k + 1) / ρ * ‖v k‖ ^ 2 - ahpeCumA (k + 1) / (2 * ρ) * ‖v k‖ ^ 2 =
      ahpeCumA (k + 1) / (2 * ρ) * ‖v k‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- Potential function decay (`lemma:potential`, Appendix C):
`A_{k+1} (f(x_{k+1}) - f(u)) + (ρ / 2) ‖z_{k+1} - u‖^2 ≤
A_k (f(x_k) - f(u)) + (ρ / 2) ‖z_k - u‖^2` for all `k : ℕ` and `u : E`. -/
theorem ahpe_potential_mono {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) (u : E) :
    ahpeCumA (k + 1) * (f (x (k + 1)) - f u) + ρ / 2 * ‖z (k + 1) - u‖ ^ 2 ≤
      ahpeCumA k * (f (x k) - f u) + ρ / 2 * ‖z k - u‖ ^ 2 := by
  have hv := mem_realEpsSubdiff_iff.mp (hseq.v_mem_epsSubdiff k)
  have h1 : f (x (k + 1)) - f u + ⟪v k, u - x (k + 1)⟫ - eps (k + 1) ≤ 0 := by linarith [hv u]
  have h2 : f (x (k + 1)) - f (x k) + ⟪v k, x k - x (k + 1)⟫ - eps (k + 1) ≤ 0 := by
    linarith [hv (x k)]
  have hsum : ahpeStepA k * (f (x (k + 1)) - f u + ⟪v k, u - x (k + 1)⟫ - eps (k + 1)) +
      ahpeCumA k * (f (x (k + 1)) - f (x k) + ⟪v k, x k - x (k + 1)⟫ - eps (k + 1)) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (ahpeStepA_pos k).le h1)
      (mul_nonpos_of_nonneg_of_nonpos (ahpeCumA_nonneg k) h2)
  have hkey := ahpe_key_identity hρ hseq k u
  have heps_term : ahpeCumA (k + 1) * eps (k + 1) ≤ ahpeCumA (k + 1) / (2 * ρ) * ‖v k‖ ^ 2 := by
    have heps := hseq.eps_bound k
    have hnorm : ‖x (k + 1) - y k‖ ^ 2 = (ρ⁻¹) ^ 2 * ‖v k‖ ^ 2 := by
      have : x (k + 1) - y k = -(ρ⁻¹ • v k) := by rw [hseq.x_succ_eq k]; abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
      ring
    rw [hnorm] at heps
    have hdiv : eps (k + 1) ≤ 1 / (2 * ρ) * ‖v k‖ ^ 2 := by
      have hmul : 2 * ρ * eps (k + 1) ≤ ‖v k‖ ^ 2 := by
        calc 2 * ρ * eps (k + 1) = ρ * (2 * eps (k + 1)) := by ring
          _ ≤ ρ * (ρ * (ρ⁻¹ ^ 2 * ‖v k‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left heps hρ.le
          _ = (ρ * ρ⁻¹) ^ 2 * ‖v k‖ ^ 2 := by ring
          _ = ‖v k‖ ^ 2 := by rw [mul_inv_cancel₀ hρ.ne', one_pow, one_mul]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    calc ahpeCumA (k + 1) * eps (k + 1)
        ≤ ahpeCumA (k + 1) * (1 / (2 * ρ) * ‖v k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv (ahpeCumA_succ_pos k).le
      _ = ahpeCumA (k + 1) / (2 * ρ) * ‖v k‖ ^ 2 := by ring
  have hA_fx : ahpeCumA (k + 1) * (f (x (k + 1)) - f u) =
      ahpeStepA k * (f (x (k + 1)) - f u) + ahpeCumA k * (f (x (k + 1)) - f u) := by
    rw [ahpeCumA_succ k]
    ring
  have hA_eps : ahpeCumA (k + 1) * eps (k + 1) =
      ahpeStepA k * eps (k + 1) + ahpeCumA k * eps (k + 1) := by
    rw [ahpeCumA_succ k]
    ring
  linarith

/-- Telescoping potential bound recovering `eq:key-2` from `lemma:potential`. -/
theorem ahpe_potential_telescope {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) (u : E) :
    ahpeCumA k * (f (x k) - f u) + ρ / 2 * ‖z k - u‖ ^ 2 ≤ ρ / 2 * ‖x 0 - u‖ ^ 2 := by
  induction k with
  | zero => simp [hseq.z_zero]
  | succ k ih => exact (ahpe_potential_mono hρ hseq k u).trans ih

/-- **Convergence of Simplified A-HPE** (`thm:monteiro-conv-main`, `thm:monteiro-conv-apx`,
Monteiro–Svaiter Theorem 3.8): for any sequence generated by `alg:A-HPE-simplified` on an
objective `f : E → ℝ` with nonempty minimizer set `S = optSet f`,
`f (x k) - optVal f ≤ 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / k ^ 2` for all `k ≥ 1`. -/
theorem simplified_ahpe_convergence {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hS : (optSet f).Nonempty) {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - optVal f ≤ 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hk)
  have ⟨x₀Star, hx₀Star⟩ := hS
  have hsub : 0 ≤ f (x k) - optVal f := sub_nonneg.mpr (optVal_le_of_mem_optSet hx₀Star (x k))
  have hpt : ∀ xStar ∈ optSet f,
      (f (x k) - optVal f) * (k : ℝ) ^ 2 ≤ 2 * ρ * dist (x 0) xStar ^ 2 := by
    intro xStar hxStar
    have hpot := ahpe_potential_telescope hρ hseq k xStar
    rw [eq_optVal_of_mem_optSet hxStar] at hpot
    have hnorm_nonneg : 0 ≤ ρ / 2 * ‖z k - xStar‖ ^ 2 := by positivity
    have hA_bound : ahpeCumA k * (f (x k) - optVal f) ≤ ρ / 2 * dist (x 0) xStar ^ 2 := by
      rw [dist_eq_norm]
      linarith
    have hmul : ((k : ℝ) ^ 2 / 4) * (f (x k) - optVal f) ≤ ahpeCumA k * (f (x k) - optVal f) :=
      mul_le_mul_of_nonneg_right (sq_div_four_le_ahpeCumA k) hsub
    linarith
  exact (le_div_iff₀ hk_pos).mpr
    (le_mul_infDist_sq_of_forall_mem hS (x 0) (by positivity) (by positivity) hpt)

/-! ### Constructive Existence and Joint Non-Vacuity Witnesses -/

private def ahpeConstructXZ (g : E → E) (ρ : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let (xk, zk) := ahpeConstructXZ g ρ x₀ k
    let yk := (ahpeCumA k / ahpeCumA (k + 1)) • xk + (ahpeStepA k / ahpeCumA (k + 1)) • zk
    let xNext := yk - ρ⁻¹ • g yk
    (xNext, zk - ahpeStepA k • (yk - xNext))

/-- Constructive existence and non-vacuity of a Simplified A-HPE trajectory for any convex
`M`-smooth function `f : E → ℝ` with Fréchet gradient `g : E → E` and `M ≤ ρ`. -/
theorem exists_simplifiedAHPESeq_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {M ρ : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hMρ : M ≤ ρ) (x₀ : E) :
    ∃ (x y z v : ℕ → E) (eps : ℕ → ℝ),
      x 0 = x₀ ∧ IsSimplifiedAHPESeq f ρ x y z v eps := by
  let x : ℕ → E := fun k ↦ (ahpeConstructXZ g ρ x₀ k).1
  let z : ℕ → E := fun k ↦ (ahpeConstructXZ g ρ x₀ k).2
  let y : ℕ → E := fun k ↦
    (ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • z k
  let v : ℕ → E := fun k ↦ g (y k)
  let eps : ℕ → ℝ := fun
    | 0 => 0
    | k + 1 => f (x (k + 1)) - f (y k) - ⟪g (y k), x (k + 1) - y k⟫
  refine ⟨x, y, z, v, eps, rfl, ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun k ↦ ?_, fun k ↦ ?_,
    fun _ ↦ rfl⟩⟩
  · refine mem_realEpsSubdiff_iff.mpr fun u ↦ ?_
    have hsub := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (y k)) u
    have hsplit : u - y k = (u - x (k + 1)) + (x (k + 1) - y k) := by abel
    have hinner : ⟪g (y k), u - y k⟫ =
        ⟪g (y k), u - x (k + 1)⟫ + ⟪g (y k), x (k + 1) - y k⟫ := by
      rw [hsplit, inner_add_right]
    dsimp [v, eps]
    linarith
  · have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (y k) (x (k + 1))
    have hnorm : M * ‖x (k + 1) - y k‖ ^ 2 ≤ ρ * ‖x (k + 1) - y k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hMρ (sq_nonneg _)
    dsimp [eps]
    linarith

/-- Standing-hypothesis non-vacuity witness for Simplified A-HPE (`alg:A-HPE-simplified`,
`thm:monteiro-conv-main`) at a given nonzero initial point `x₀`: for any `M > 0`, `ρ ≥ M`, and
`x₀ ≠ 0`, on `f x = (M / 2) * ‖x‖ ^ 2`, we have `0 < ρ`, `ConvexOn ℝ univ f`,
`TauCeti.HasLipschitzGrad M f (fun x ↦ M • x)`, `(optSet f).Nonempty`, and a Simplified A-HPE
trajectory starting at `x 0 = x₀` with `x 0 ∉ optSet f`. -/
theorem exists_simplifiedAHPESeq_nondegenerate_of_ne_zero {M ρ : ℝ} (hM : 0 < M) (hMρ : M ≤ ρ)
    {x₀ : E} (hx₀ : x₀ ≠ 0) :
    let f : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
    0 < ρ ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad M f (fun x ↦ M • x) ∧
      (optSet f).Nonempty ∧
      ∃ (x y z v : ℕ → E) (eps : ℕ → ℝ),
        x 0 = x₀ ∧ IsSimplifiedAHPESeq f ρ x y z v eps ∧ x 0 ∉ optSet f := by
  intro f
  have hρ : 0 < ρ := hM.trans_le hMρ
  have hconv : ConvexOn ℝ univ f := convexOn_half_mul_norm_sq hM.le
  have hsmooth : TauCeti.HasLipschitzGrad M f (fun x : E ↦ M • x) :=
    hasLipschitzGrad_half_mul_norm_sq hM.le
  obtain ⟨x, y, z, v, eps, hx0, hseq⟩ :=
    exists_simplifiedAHPESeq_of_hasLipschitzGrad hconv hsmooth hMρ x₀
  refine ⟨hρ, hconv, hsmooth, ⟨0, mem_optSet_iff.mpr fun y ↦ ?_⟩, x, y, z, v, eps, hx0, hseq, ?_⟩
  · dsimp only [f]
    exact (show (M / 2) * ‖(0 : E)‖ ^ 2 = 0 by simp).trans_le (by positivity)
  · intro hmem
    have hle := mem_optSet_iff.mp hmem 0
    rw [hx0] at hle
    dsimp only [f] at hle
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
    have hpos : 0 < (M / 2) * ‖x₀‖ ^ 2 :=
      mul_pos (half_pos hM) (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
    linarith

/-- Standing-hypothesis non-vacuity witness for Simplified A-HPE (`alg:A-HPE-simplified`,
`thm:monteiro-conv-main`) over any nontrivial real inner product space `E`: for any `M > 0` and
`ρ ≥ M`, on `f x = (M / 2) * ‖x‖ ^ 2`, we have `0 < ρ`, `ConvexOn ℝ univ f`,
`TauCeti.HasLipschitzGrad M f (fun x ↦ M • x)`, `(optSet f).Nonempty`, and there exist `x₀ ≠ 0`
and a Simplified A-HPE trajectory starting at `x 0 = x₀` with `x 0 ∉ optSet f`. -/
theorem exists_simplifiedAHPESeq_nondegenerate [Nontrivial E] {M ρ : ℝ}
    (hM : 0 < M) (hMρ : M ≤ ρ) :
    let f : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
    0 < ρ ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad M f (fun x ↦ M • x) ∧
      (optSet f).Nonempty ∧
      ∃ (x₀ : E) (x y z v : ℕ → E) (eps : ℕ → ℝ),
        x₀ ≠ 0 ∧ x 0 = x₀ ∧ IsSimplifiedAHPESeq f ρ x y z v eps ∧ x 0 ∉ optSet f := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  obtain ⟨hρ, hconv, hsmooth, hS, x, y, z, v, eps, hx0, hseq, hnot⟩ :=
    exists_simplifiedAHPESeq_nondegenerate_of_ne_zero hM hMρ hx₀
  exact ⟨hρ, hconv, hsmooth, hS, x₀, x, y, z, v, eps, hx₀, hx0, hseq, hnot⟩

end SimplifiedAHPE

end Papers.arxiv_2512_04523
