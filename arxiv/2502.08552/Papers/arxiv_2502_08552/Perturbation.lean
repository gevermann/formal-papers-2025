module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Nazerian, Sahand Tangerami,
   Malbor Asllani, David Phillips, Hernan Makse, Francesco Sorrentino, "Extreme vulnerability to
   intruder attacks destabilizes network dynamics", arXiv:2502.08552 (v5),
   https://arxiv.org/abs/2502.08552. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08552.Basic

/-!
# First-Order Rayleigh Perturbation Bounds on the Transverse Subspace

This module establishes a quantitative first-order Rayleigh perturbation theorem for the directed
algebraic connectivity `algConn` on the transverse subspace $\mathbf{1}^\perp$:

- `algConn_perturbation_bounds`: two-sided $O(\varepsilon^2)$ sandwich for
  `algConn (A₀ + ε • A₁)` around a simple lowest eigenvalue `lam0` of `symPart A₀` on
  $\mathbf{1}^\perp$ with strict spectral gap `Δ > 0`.
- `tendsto_algConn_add_smul_sub_div_nhdsGT`: exact right-derivative
  $\lim_{\varepsilon \to 0^+} (f(A_0 + \varepsilon A_1) - \lambda_0) / \varepsilon$
  $= u_0^\top A_1 u_0$.
- `tendsto_algConn_smul_add_sub_atTop`: exact large-parameter intercept
  $\lim_{c \to +\infty} (f(c A_0 + A_1) - c \lambda_0) = u_0^\top A_1 u_0$.
-/

public section

namespace Papers.arxiv_2502_08552

open Matrix Filter Topology
open scoped BigOperators InnerProductSpace

section MasterPerturbation

variable {ι : Type*} [Fintype ι]

/-- Cauchy-Schwarz inequality for real finite dot products. -/
lemma abs_dotProduct_le_sqrt_mul_sqrt (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  have hinner : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hnx : ‖WithLp.toLp 2 x‖ = Real.sqrt (x ⬝ᵥ x) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, sq]
  have hny : ‖WithLp.toLp 2 y‖ = Real.sqrt (y ⬝ᵥ y) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, sq]
  rwa [hinner, hnx, hny] at h

/-- Entrywise L1 bound on a real quadratic form. -/
lemma abs_dotProduct_mulVec_le_entry_sum (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    |w ⬝ᵥ (M *ᵥ w)| ≤ (∑ i : ι, ∑ j : ι, |M i j|) * (w ⬝ᵥ w) := by
  have h1 : |w ⬝ᵥ (M *ᵥ w)| ≤ ∑ i : ι, ∑ j : ι, |M i j| * |w i * w j| := by
    calc
      |w ⬝ᵥ (M *ᵥ w)| = |∑ i : ι, ∑ j : ι, M i j * (w i * w j)| := by
        congr 1
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ ≤ ∑ i : ι, |∑ j : ι, M i j * (w i * w j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |M i j * (w i * w j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, ∑ j : ι, |M i j| * |w i * w j| := by simp [abs_mul]
  have h2 : ∀ i j : ι, |w i * w j| ≤ w ⬝ᵥ w := fun i j ↦ by
    have hsq : ∀ k : ι, w k ^ 2 ≤ w ⬝ᵥ w := fun k ↦ by
      have hk := Finset.single_le_sum (f := fun r ↦ w r * w r)
        (fun r _ ↦ mul_self_nonneg (w r)) (Finset.mem_univ k)
      simpa [dotProduct, sq] using hk
    have hle : 2 * |w i * w j| ≤ w i ^ 2 + w j ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]
    linarith [hsq i, hsq j]
  calc
    |w ⬝ᵥ (M *ᵥ w)| ≤ ∑ i : ι, ∑ j : ι, |M i j| * (w ⬝ᵥ w) :=
      h1.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (h2 i j) (abs_nonneg _))
    _ = (∑ i : ι, ∑ j : ι, |M i j|) * (w ⬝ᵥ w) := by
      simp_rw [← Finset.sum_mul]

/-- Master Rayleigh perturbation bound on $\mathbf{1}^\perp$: if `u₀` is a unit zero-sum
eigenvector of `symPart A₀` restricted to $\mathbf{1}^\perp$ with eigenvalue `lam0` and strict
spectral gap `Δ > 0` on $u_0^\perp \cap \mathbf{1}^\perp$, then for every perturbation `A₁`
there exist `δ > 0` and `C ≥ 0` such that for all `ε ∈ [0, δ]`,
`lam0 + ε * (u₀ ⬝ᵥ (A₁ *ᵥ u₀)) - C * ε ^ 2 ≤ algConn (A₀ + ε • A₁)` and
`algConn (A₀ + ε • A₁) ≤ lam0 + ε * (u₀ ⬝ᵥ (A₁ *ᵥ u₀))`. -/
theorem algConn_perturbation_bounds [Nontrivial ι] (A₀ A₁ : Matrix ι ι ℝ) {u₀ : ι → ℝ}
    {lam0 Δ : ℝ} (hu₀_unit : u₀ ⬝ᵥ u₀ = 1) (hu₀_sum : ∑ i : ι, u₀ i = 0)
    (hu₀_val : u₀ ⬝ᵥ (A₀ *ᵥ u₀) = lam0)
    (hu₀_orth : ∀ w : ι → ℝ, ∑ i : ι, w i = 0 → u₀ ⬝ᵥ w = 0 → u₀ ⬝ᵥ (symPart A₀ *ᵥ w) = 0)
    (hΔ : 0 < Δ)
    (hgap : ∀ w : ι → ℝ, ∑ i : ι, w i = 0 → u₀ ⬝ᵥ w = 0 →
      (lam0 + Δ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A₀ *ᵥ w)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      lam0 + ε * (u₀ ⬝ᵥ (A₁ *ᵥ u₀)) - C * ε ^ 2 ≤ algConn (A₀ + ε • A₁) ∧
      algConn (A₀ + ε • A₁) ≤ lam0 + ε * (u₀ ⬝ᵥ (A₁ *ᵥ u₀)) := by
  set μ₁ : ℝ := u₀ ⬝ᵥ (A₁ *ᵥ u₀)
  set K : ℝ := Real.sqrt ((symPart A₁ *ᵥ u₀) ⬝ᵥ (symPart A₁ *ᵥ u₀))
  set R : ℝ := ∑ i : ι, ∑ j : ι, |symPart A₁ i j|
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set δ : ℝ := Δ / (2 * (|μ₁| + R + 1))
  have hden_pos : 0 < 2 * (|μ₁| + R + 1) := by positivity
  have hδ_pos : 0 < δ := div_pos hΔ hden_pos
  set C : ℝ := 2 * K ^ 2 / Δ
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨δ, hδ_pos, C, hC_nn, fun ε hε0 hεδ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy1, hy0, hval⟩ := exists_unit_zeroSum_eq_algConn (A₀ + ε • A₁)
    rw [← hval, ← dotProduct_symPart_mulVec]
    set α : ℝ := u₀ ⬝ᵥ y
    set w : ι → ℝ := y - α • u₀
    have hw_sum : ∑ i : ι, w i = 0 := by
      simp [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hy0, hu₀_sum]
    have hw_orth : u₀ ⬝ᵥ w = 0 := by
      simp [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu₀_unit, α]
    have hpyth : α ^ 2 + w ⬝ᵥ w = 1 := by
      have hy_eq : y = α • u₀ + w := by ext i; simp [w]
      have hww : y ⬝ᵥ y = α ^ 2 * (u₀ ⬝ᵥ u₀) + 2 * α * (u₀ ⬝ᵥ w) + w ⬝ᵥ w := by
        conv_lhs => rw [hy_eq]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm w u₀]
        ring
      rw [hy1, hu₀_unit, hw_orth] at hww
      linarith
    have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    have hα_abs : |α| ≤ 1 := by
      have hsq : α ^ 2 ≤ 1 := by linarith
      nlinarith [sq_abs α, abs_nonneg α]
    have hy_eq : y = α • u₀ + w := by ext i; simp [w]
    have hsym_quad : ∀ M : Matrix ι ι ℝ,
        y ⬝ᵥ (symPart M *ᵥ y) =
          α ^ 2 * (u₀ ⬝ᵥ (M *ᵥ u₀)) + 2 * α * (w ⬝ᵥ (symPart M *ᵥ u₀)) +
            w ⬝ᵥ (M *ᵥ w) := fun M ↦ by
      have hS := isSymm_symPart M
      have hcomm : u₀ ⬝ᵥ (symPart M *ᵥ w) = w ⬝ᵥ (symPart M *ᵥ u₀) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]
      calc
        y ⬝ᵥ (symPart M *ᵥ y)
            = (α • u₀ + w) ⬝ᵥ (symPart M *ᵥ (α • u₀ + w)) := by rw [hy_eq]
        _ = α ^ 2 * (u₀ ⬝ᵥ (symPart M *ᵥ u₀)) +
              α * (u₀ ⬝ᵥ (symPart M *ᵥ w)) + α * (w ⬝ᵥ (symPart M *ᵥ u₀)) +
              w ⬝ᵥ (symPart M *ᵥ w) := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        _ = α ^ 2 * (u₀ ⬝ᵥ (M *ᵥ u₀)) + 2 * α * (w ⬝ᵥ (symPart M *ᵥ u₀)) +
              w ⬝ᵥ (M *ᵥ w) := by
          rw [hcomm, dotProduct_symPart_mulVec, dotProduct_symPart_mulVec]; ring
    have hA₀ : y ⬝ᵥ (symPart A₀ *ᵥ y) ≥ lam0 + Δ * (w ⬝ᵥ w) := by
      rw [hsym_quad A₀, hu₀_val]
      have hS0 := isSymm_symPart A₀
      have hcross : w ⬝ᵥ (symPart A₀ *ᵥ u₀) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS0.eq, dotProduct_comm]
        exact hu₀_orth w hw_sum hw_orth
      rw [hcross]
      have hg := hgap w hw_sum hw_orth
      have hα2 : α ^ 2 = 1 - w ⬝ᵥ w := by linarith
      rw [hα2]
      linarith
    have hcross1 : |2 * α * (w ⬝ᵥ (symPart A₁ *ᵥ u₀))| ≤ 2 * K * Real.sqrt (w ⬝ᵥ w) := by
      have hcs := abs_dotProduct_le_sqrt_mul_sqrt w (symPart A₁ *ᵥ u₀)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        2 * |α| * |w ⬝ᵥ (symPart A₁ *ᵥ u₀)|
            ≤ 2 * 1 * (Real.sqrt (w ⬝ᵥ w) * K) := by
          gcongr
        _ = 2 * K * Real.sqrt (w ⬝ᵥ w) := by ring
    have hquad1 : |w ⬝ᵥ (A₁ *ᵥ w)| ≤ R * (w ⬝ᵥ w) := by
      rw [← dotProduct_symPart_mulVec]
      exact abs_dotProduct_mulVec_le_entry_sum (symPart A₁) w
    have hA₁ : y ⬝ᵥ (symPart A₁ *ᵥ y) ≥
        μ₁ - (|μ₁| + R) * (w ⬝ᵥ w) - 2 * K * Real.sqrt (w ⬝ᵥ w) := by
      rw [hsym_quad A₁]
      have hα2 : α ^ 2 = 1 - w ⬝ᵥ w := by linarith
      rw [hα2]
      have h1 : -(w ⬝ᵥ w * μ₁) ≥ -(|μ₁| * (w ⬝ᵥ w)) := by
        nlinarith [le_abs_self μ₁, neg_le_abs μ₁]
      have h2 : 2 * α * (w ⬝ᵥ (symPart A₁ *ᵥ u₀)) ≥ -(2 * K * Real.sqrt (w ⬝ᵥ w)) :=
        neg_le_of_abs_le hcross1
      have h3 : w ⬝ᵥ (A₁ *ᵥ w) ≥ -(R * (w ⬝ᵥ w)) := neg_le_of_abs_le hquad1
      linarith
    have hcoeff : Δ - ε * (|μ₁| + R) ≥ Δ / 2 := by
      have h1 : ε * (|μ₁| + R + 1) ≤ Δ / 2 := by
        calc
          ε * (|μ₁| + R + 1) ≤ δ * (|μ₁| + R + 1) := by gcongr
          _ = Δ / 2 := by simp only [δ]; field_simp
      nlinarith
    set t : ℝ := Real.sqrt (w ⬝ᵥ w)
    have ht2 : t ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hw_nn
    have hcomp_sq : 0 ≤ (Δ / 2) * t ^ 2 - 2 * ε * K * t + C * ε ^ 2 := by
      have heq : (Δ / 2) * t ^ 2 - 2 * ε * K * t + C * ε ^ 2 =
          (Δ / 2) * (t - 2 * ε * K / Δ) ^ 2 := by
        simp only [C]
        field_simp
        ring
      rw [heq]
      positivity
    rw [symPart_add, symPart_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hεA₁ : ε * (y ⬝ᵥ (symPart A₁ *ᵥ y)) ≥
        ε * (μ₁ - (|μ₁| + R) * (w ⬝ᵥ w) - 2 * K * t) :=
      mul_le_mul_of_nonneg_left hA₁ hε0
    have hrem : (Δ - ε * (|μ₁| + R)) * (w ⬝ᵥ w) ≥ (Δ / 2) * t ^ 2 := by
      rw [ht2]
      exact mul_le_mul_of_nonneg_right hcoeff hw_nn
    linarith
  · have hup := algConn_le_dotProduct (A₀ + ε • A₁) hu₀_unit hu₀_sum
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hu₀_val] using hup

/-- Exact right-derivative of `algConn (A₀ + ε • A₁)` at `ε = 0⁺`. -/
theorem tendsto_algConn_add_smul_sub_div_nhdsGT [Nontrivial ι] (A₀ A₁ : Matrix ι ι ℝ)
    {u₀ : ι → ℝ} {lam0 Δ : ℝ} (hu₀_unit : u₀ ⬝ᵥ u₀ = 1) (hu₀_sum : ∑ i : ι, u₀ i = 0)
    (hu₀_val : u₀ ⬝ᵥ (A₀ *ᵥ u₀) = lam0)
    (hu₀_orth : ∀ w : ι → ℝ, ∑ i : ι, w i = 0 → u₀ ⬝ᵥ w = 0 → u₀ ⬝ᵥ (symPart A₀ *ᵥ w) = 0)
    (hΔ : 0 < Δ)
    (hgap : ∀ w : ι → ℝ, ∑ i : ι, w i = 0 → u₀ ⬝ᵥ w = 0 →
      (lam0 + Δ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A₀ *ᵥ w)) :
    Tendsto (fun ε : ℝ ↦ (algConn (A₀ + ε • A₁) - lam0) / ε) (𝓝[>] 0)
      (𝓝 (u₀ ⬝ᵥ (A₁ *ᵥ u₀))) := by
  obtain ⟨δ, hδ, C, _, hbounds⟩ :=
    algConn_perturbation_bounds A₀ A₁ hu₀_unit hu₀_sum hu₀_val hu₀_orth hΔ hgap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun ε : ℝ ↦ u₀ ⬝ᵥ (A₁ *ᵥ u₀) - C * ε)
    (h := fun _ : ℝ ↦ u₀ ⬝ᵥ (A₁ *ᵥ u₀)) ?_ tendsto_const_nhds ?_ ?_
  · have h0 : Tendsto (fun ε : ℝ ↦ u₀ ⬝ᵥ (A₁ *ᵥ u₀) - C * ε) (𝓝[>] 0)
        (𝓝 (u₀ ⬝ᵥ (A₁ *ᵥ u₀) - C * 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).mono_left nhdsWithin_le_nhds
    simpa using h0
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have ⟨hlo, _⟩ := hbounds ε hε.1.le hε.2.le
    rw [le_div_iff₀ hε.1]
    nlinarith
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have ⟨_, hhi⟩ := hbounds ε hε.1.le hε.2.le
    rw [div_le_iff₀ hε.1]
    nlinarith

/-- Exact large-parameter asymptotic intercept of `algConn (c • A₀ + A₁)` as `c → +∞`. -/
theorem tendsto_algConn_smul_add_sub_atTop [Nontrivial ι] (A₀ A₁ : Matrix ι ι ℝ)
    {u₀ : ι → ℝ} {lam0 Δ : ℝ} (hu₀_unit : u₀ ⬝ᵥ u₀ = 1) (hu₀_sum : ∑ i : ι, u₀ i = 0)
    (hu₀_val : u₀ ⬝ᵥ (A₀ *ᵥ u₀) = lam0)
    (hu₀_orth : ∀ w : ι → ℝ, ∑ i : ι, w i = 0 → u₀ ⬝ᵥ w = 0 → u₀ ⬝ᵥ (symPart A₀ *ᵥ w) = 0)
    (hΔ : 0 < Δ)
    (hgap : ∀ w : ι → ℝ, ∑ i : ι, w i = 0 → u₀ ⬝ᵥ w = 0 →
      (lam0 + Δ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A₀ *ᵥ w)) :
    Tendsto (fun c : ℝ ↦ algConn (c • A₀ + A₁) - c * lam0) atTop
      (𝓝 (u₀ ⬝ᵥ (A₁ *ᵥ u₀))) := by
  have hgt := tendsto_algConn_add_smul_sub_div_nhdsGT A₀ A₁ hu₀_unit hu₀_sum hu₀_val hu₀_orth
    hΔ hgap
  have hinv : Tendsto (fun c : ℝ ↦ c⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
      (eventually_gt_atTop (0 : ℝ) |>.mono fun c hc ↦ inv_pos.mpr hc)
  have hcomp := hgt.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hscale : c • A₀ + A₁ = c • (A₀ + c⁻¹ • A₁) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  simp only [Function.comp_apply, div_inv_eq_mul, hscale, algConn_smul_of_nonneg _ hc.le]
  ring

end MasterPerturbation

end Papers.arxiv_2502_08552
