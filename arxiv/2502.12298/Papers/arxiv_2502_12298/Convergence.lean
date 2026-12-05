module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ranganath, Mukesh Singhal, Roummel
   Marcia, "Symmetric Rank-One Quasi-Newton Methods for Deep Learning Using Cubic
   Regularization", arXiv:2502.12298, https://arxiv.org/abs/2502.12298v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12298.Subproblem

/-!
# Global Convergence of ARCs-LSR1 (`arXiv:2502.12298`, Section 2)

Formalizes the repaired global convergence theory in `Sections/LimitedSimRank1.tex` (with
Lemma 2.1 Frobenius and operator norm bounds proved in `WindowSpectral.lean`):

1. **Theorem 2.2**: Global first-order convergence
   `liminf_{k → ∞} ‖∇ f(θ_k)‖ = 0` under **A1**–**A2**, bounded L-SR1 Hessian approximations,
   shape-changing norm `shapeNorm`, and Algorithm 1 step updates — including an end-to-end
   practical-step specialization via partial spectral decomposition.
2. **Corollary 2.3**: Full-sequence convergence `lim_{k → ∞} ‖∇ f(θ_k)‖ = 0`
   under **A1**–**A3** (and Lipschitz-gradient sufficiency for **A3**).
3. **Theorem 2.4**: Finite-dataset batch growth to full dataset cardinality
   under **A2** and **A4** (`exists_full_batch_of_A4`), equality of full-batch `batchGradient` with
   `gradient (empiricalRisk loss)`, and global stochastic convergence `lim_{k → ∞} ‖∇ f(θ_k)‖ = 0`.

## Source correspondence

- `Sections/LimitedSimRank1.tex`:
  - `\label{thm:liminf}`: `thm_arcs_lsr1_liminf`, `thm_arcs_lsr1_liminf_practical`.
  - `\label{cor:ARCs}` & **A3** Lipschitz remark: `subseqGradEquicont_of_lipschitz`,
    `cor_arcs_lsr1_tendsto_zero`, `cor_arcs_lsr1_tendsto_zero_practical`.
  - `\label{thm:sARCs}` & **A4**: `exists_full_batch_of_A4`,
    `batchGradient_univ_eq_gradient_empiricalRisk`,
    `stochasticSecantDiff_eq_secantGradDiff_of_univ`, `thm_stochastic_arcs_lsr1_tendsto_zero`.

## Formalization notes

See `Papers/arxiv_2502_12298/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2502_12298/Errata.lean`.
-/

public section

namespace Papers.arxiv_2502_12298

open Filter Matrix Optimization PaperLib.Optimization ProbabilityTheory
open scoped InnerProductSpace Topology

section DeterministicConvergence

private lemma subseqGradEquicont_shift {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin n)} (hA3 : SubseqGradEquicont f θ) (K : ℕ) :
    SubseqGradEquicont f (fun k ↦ θ (K + k)) := by
  rw [subseqGradEquicont_iff] at hA3 ⊢
  intro t l ht hl hdiff
  have ht' : StrictMono (fun i ↦ K + t i) := fun _ _ h ↦ Nat.add_lt_add_left (ht h) K
  have hl' : StrictMono (fun i ↦ K + l i) := fun _ _ h ↦ Nat.add_lt_add_left (hl h) K
  exact hA3 (fun i ↦ K + t i) (fun i ↦ K + l i) ht' hl' hdiff

/-- If `gradient f` is globally Lipschitz continuous, then `SubseqGradEquicont f θ` holds for every
iterate sequence `θ`. -/
theorem subseqGradEquicont_of_lipschitz {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal}
    (hLip : LipschitzWith L (gradient f)) (θ : ℕ → EuclideanSpace ℝ (Fin n)) :
    SubseqGradEquicont f θ := by
  rw [subseqGradEquicont_iff]
  intro t l _ _ hdiff
  rw [tendsto_zero_iff_norm_tendsto_zero] at hdiff ⊢
  have hbound : ∀ i : ℕ, ‖gradient f (θ (t i)) - gradient f (θ (l i))‖ ≤
      (L : ℝ) * ‖θ (t i) - θ (l i)‖ := fun i ↦ by
    simpa [dist_eq_norm] using hLip.dist_le_mul (θ (t i)) (θ (l i))
  have hmul : Tendsto (fun i ↦ (L : ℝ) * ‖θ (t i) - θ (l i)‖) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hdiff
  exact squeeze_zero (fun i ↦ norm_nonneg _) hbound hmul

private lemma shapeNorm_bounds_of_pos {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) :
    0 < (n : ℝ) ^ (-(1 / 6 : ℝ)) ∧
      (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (1 : ℝ) ∧
      (∀ v : EuclideanSpace ℝ (Fin n),
        (n : ℝ) ^ (-(1 / 6 : ℝ)) * ‖v‖ ≤ shapeNorm U v.ofLp) ∧
      (∀ v : EuclideanSpace ℝ (Fin n), shapeNorm U v.ofLp ≤ 1 * ‖v‖) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1_pos : 0 < (n : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hrpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow hn_ge_one (by norm_num)
  have hc1_le : (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hn_pos.le]
    exact inv_le_one_of_one_le₀ hrpow_ge_one
  refine ⟨hc1_pos, hc1_le, fun v ↦ ?_, fun v ↦ ?_⟩
  · simpa using (shapeNorm_equiv_l2 hn hU v.ofLp).1
  · simpa [one_mul] using (shapeNorm_equiv_l2 hn hU v.ofLp).2

/-- Global first-order `liminf` convergence of ARCs-LSR1: under `IsObjC1 f`, `IsObjBddBelow f`,
window-accepted L-SR1 approximations (`sr1WindowAccepted`), shape-changing norms `shapeNorm (U k)`
with orthogonal `U k`, Cauchy-ray-minimal steps `s k`, and ARCs-LSR1 updates (`arcsLsr1Step`) with
`0 < η₁ ≤ η₂ < 1`, `0 < γ₁ ≤ γ₂`, `2 < γ₁ + γ₂`, and `0 < μ 0`, we have
`Filter.liminf (fun k ↦ ‖gradient f (θ k)‖) Filter.atTop = 0`. -/
theorem thm_arcs_lsr1_liminf {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA1 : IsObjC1 f) (hA2 : IsObjBddBelow f)
    {ε εtilde δ_max : ℝ} (hε : 0 < ε) (hεt : 0 < εtilde)
    {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ δ_max)
    (sPair yPair : ℕ → Fin n → ℝ) (m : ℕ)
    (hWindow : ∀ k, sr1WindowAccepted ε εtilde (δ k • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs sPair yPair m k))
    {U : ℕ → Matrix (Fin n) (Fin n) ℝ} (hU : ∀ k, (U k)ᵀ * U k = 1)
    {η₁ η₂ γ₁ γ₂ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ_sum : 2 < γ₁ + γ₂)
    {θ s : ℕ → EuclideanSpace ℝ (Fin n)} {μ : ℕ → ℝ} (hμ₀ : 0 < μ 0)
    (hs_ray : ∀ k (t : ℝ), 0 ≤ t →
      cubicModel 0 (gradient f (θ k)).ofLp
        (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) (μ k) (s k).ofLp ≤
      cubicModel 0 (gradient f (θ k)).ofLp
        (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) (μ k) (-t • (gradient f (θ k)).ofLp))
    (hStep : ∀ k, (θ (k + 1), μ (k + 1)) =
      arcsLsr1Step f (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) η₁ η₂ γ₁ γ₂ (θ k) (s k) (μ k)) :
    Filter.liminf (fun k ↦ ‖gradient f (θ k)‖) Filter.atTop = 0 := by
  by_cases hn : 0 < n
  · rw [isObjC1_iff] at hA1
    rw [isObjBddBelow_iff] at hA2
    have hδ_max_nonneg : 0 ≤ δ_max := (abs_nonneg (δ 0)).trans (hδ 0)
    set κB : ℝ := δ_max * Real.sqrt n + (m : ℝ) / (ε * εtilde)
    have hκB_nonneg : 0 ≤ κB := by positivity
    have hB_bdd : ∀ k, ‖lsr1LinOp (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k‖ ≤ κB :=
      fun k ↦ lemma_lsr1_opNorm_bound_at hε hεt (hδ k) sPair yPair m k (hWindow k)
    have hgrad : ∀ z, HasGradientAt f (gradient f z) z :=
      fun z ↦ (hA1.differentiable one_ne_zero z).hasGradientAt
    have hg_cont : Continuous (gradient f) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hA1.continuous_fderiv one_ne_zero)
    obtain ⟨hc1_pos, hc1_le, _, _⟩ := shapeNorm_bounds_of_pos hn (U 0) (hU 0)
    have hphi_lb_all : ∀ k (v : EuclideanSpace ℝ (Fin n)),
        (n : ℝ) ^ (-(1 / 6 : ℝ)) * ‖v‖ ≤ shapeNorm (U k) v.ofLp :=
      fun k v ↦ (shapeNorm_bounds_of_pos hn (U k) (hU k)).2.2.1 v
    have hphi_ub_all : ∀ k (v : EuclideanSpace ℝ (Fin n)),
        shapeNorm (U k) v.ofLp ≤ (1 : ℝ) * ‖v‖ :=
      fun k v ↦ (shapeNorm_bounds_of_pos hn (U k) (hU k)).2.2.2 v
    have hs_ray_h : ∀ k (t : ℝ), 0 ≤ t →
        hilbertCubicModel 0 (gradient f (θ k))
          (lsr1LinOp (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
          (fun v ↦ shapeNorm (U k) v.ofLp) (μ k) (s k) ≤
        hilbertCubicModel 0 (gradient f (θ k))
          (lsr1LinOp (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
          (fun v ↦ shapeNorm (U k) v.ofLp) (μ k) (-t • gradient f (θ k)) := by
      intro k t ht
      rw [lsr1LinOp_def, hilbertCubicModel_lsr1_eq_cubicModel,
        hilbertCubicModel_lsr1_eq_cubicModel]
      simpa using hs_ray k t ht
    have hθ_rec : ∀ k, θ (k + 1) = arcsNextTheta (θ k) (s k) η₁
        (arcsRatio f (θ k) (hilbertCubicModel 0 (gradient f (θ k))
          (lsr1LinOp (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
          (fun v ↦ shapeNorm (U k) v.ofLp) (μ k) (s k)) (s k)) := by
      intro k
      have hk := congrArg Prod.fst (hStep k)
      rw [arcsLsr1Step_def] at hk
      dsimp only at hk
      rw [lsr1LinOp_def, hilbertCubicModel_lsr1_eq_cubicModel]
      exact hk
    have hμ_rec : ∀ k, μ (k + 1) = arcsNextMu (μ k) γ₁ γ₂ η₁ η₂
        (arcsRatio f (θ k) (hilbertCubicModel 0 (gradient f (θ k))
          (lsr1LinOp (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
          (fun v ↦ shapeNorm (U k) v.ofLp) (μ k) (s k)) (s k)) := by
      intro k
      have hk := congrArg Prod.snd (hStep k)
      rw [arcsLsr1Step_def] at hk
      dsimp only at hk
      rw [lsr1LinOp_def, hilbertCubicModel_lsr1_eq_cubicModel]
      exact hk
    exact hilbert_arcs_liminf_eq_zero hgrad hg_cont hA2 hκB_nonneg hB_bdd hc1_pos hc1_le
      hphi_lb_all hphi_ub_all hη₁ hη₁₂ hη₂ hγ₁ hγ₁₂ hγ_sum hμ₀ rfl hs_ray_h hθ_rec hμ_rec
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hzero : (fun k ↦ ‖gradient f (θ k)‖) = fun _ ↦ (0 : ℝ) := by
      ext k
      have hg0 : gradient f (θ k) = 0 := Subsingleton.elim _ _
      rw [hg0, norm_zero]
    rw [hzero]
    exact Filter.liminf_const 0

/-- End-to-end `liminf` convergence specialization for `arcsLsr1TrialStep` / `cubicPracticalStep`
from partial spectral factorizations of `lsr1ApproxMatrix (δ k • 1) sPair yPair m k`. -/
theorem thm_arcs_lsr1_liminf_practical {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA1 : IsObjC1 f) (hA2 : IsObjBddBelow f)
    {ε εtilde δ_max : ℝ} (hε : 0 < ε) (hεt : 0 < εtilde)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_ub : ∀ k, δ k < δ_max)
    (sPair yPair : ℕ → Fin n → ℝ) (m : ℕ) (hmn : ∀ k, min m k ≤ n)
    (hWindow : ∀ k, sr1WindowAccepted ε εtilde (δ k • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs sPair yPair m k))
    (U_par : ∀ k, Matrix (Fin n) (Fin (min m k)) ℝ)
    (U_perp : ∀ k, Matrix (Fin n) (Fin (n - min m k)) ℝ)
    (U : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (lam_hat : ∀ k, Fin (min m k) → ℝ)
    (hU_par : ∀ k, U_par k = (U k).submatrix id (Fin.castLE (hmn k)))
    (hU_perp : ∀ k, U_perp k = (U k).submatrix id (fun j ↦ ⟨min m k + j.1, by omega⟩))
    (hU : ∀ k, (U k)ᵀ * U k = 1)
    {θ : ℕ → EuclideanSpace ℝ (Fin n)} {μ : ℕ → ℝ} (hμ₀ : 0 < μ 0)
    (hAlign : ∀ k (j : Fin (n - min m k)), 0 < (j : ℕ) →
      (fun r ↦ U_perp k r j) ⬝ᵥ (gradient f (θ k)).ofLp = 0)
    (hB_fact : ∀ k,
      lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k =
        U_par k * Matrix.diagonal (lam_hat k) * (U_par k)ᵀ + δ k • 1)
    {η₁ η₂ γ₁ γ₂ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ_sum : 2 < γ₁ + γ₂)
    (hStep : ∀ k, (θ (k + 1), μ (k + 1)) =
      arcsLsr1Step f (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) η₁ η₂ γ₁ γ₂ (θ k) (arcsLsr1TrialStep (U_par k) (gradient f (θ k)) (lam_hat k)
          (δ k) (μ k)) (μ k)) :
    Filter.liminf (fun k ↦ ‖gradient f (θ k)‖) Filter.atTop = 0 := by
  have hδ : ∀ k, |δ k| ≤ δ_max := fun k ↦ by
    rw [abs_of_pos (hδ_pos k)]
    exact (hδ_ub k).le
  have hμ_pos : ∀ k, 0 < μ k := by
    intro k
    induction k with
    | zero => exact hμ₀
    | succ k ih =>
      have hk : μ (k + 1) = (arcsLsr1Step f
          (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
          (U k) η₁ η₂ γ₁ γ₂ (θ k) (arcsLsr1TrialStep (U_par k) (gradient f (θ k)) (lam_hat k)
            (δ k) (μ k)) (μ k)).2 := congrArg Prod.snd (hStep k)
      rw [hk]
      exact arcsLsr1Step_mu_pos f _ _ hγ₁ hγ₁₂ _ _ ih
  refine thm_arcs_lsr1_liminf hA1 hA2 hε hεt hδ sPair yPair m hWindow hU hη₁ hη₁₂ hη₂ hγ₁
    hγ₁₂ hγ_sum hμ₀ (fun k t _ ↦ ?_) hStep
  rw [arcsLsr1TrialStep_ofLp]
  exact cubicPracticalStep_isMin (hmn k) (hU_par k) (hU_perp k) (hU k) (hAlign k) (hB_fact k)
    (hδ_pos k) (hμ_pos k) 0 (-t • (gradient f (θ k)).ofLp)

private lemma cor_arcs_lsr1_tendsto_zero_of_opNorm_bdd {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA1 : IsObjC1 f) (hA2 : IsObjBddBelow f)
    {B : ℕ → Matrix (Fin n) (Fin n) ℝ} {κB : ℝ} (hκB : 0 ≤ κB)
    (hB_bdd : ∀ k, ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap (B k)‖ ≤ κB)
    {U : ℕ → Matrix (Fin n) (Fin n) ℝ} (hU : ∀ k, (U k)ᵀ * U k = 1)
    {η₁ η₂ γ₁ γ₂ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ_sum : 2 < γ₁ + γ₂)
    {θ s : ℕ → EuclideanSpace ℝ (Fin n)} {μ : ℕ → ℝ} (hμ₀ : 0 < μ 0)
    (hs_ray : ∀ k (t : ℝ), 0 ≤ t →
      cubicModel 0 (gradient f (θ k)).ofLp (B k) (U k) (μ k) (s k).ofLp ≤
      cubicModel 0 (gradient f (θ k)).ofLp (B k) (U k) (μ k) (-t • (gradient f (θ k)).ofLp))
    (hStep : ∀ k, (θ (k + 1), μ (k + 1)) =
      arcsLsr1Step f (B k) (U k) η₁ η₂ γ₁ γ₂ (θ k) (s k) (μ k))
    (hA3 : SubseqGradEquicont f θ) :
    Tendsto (fun k ↦ ‖gradient f (θ k)‖) atTop (𝓝 0) := by
  by_cases hn : 0 < n
  · rw [isObjC1_iff] at hA1
    rw [isObjBddBelow_iff] at hA2
    rw [subseqGradEquicont_iff] at hA3
    let Bop : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun k ↦
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap (B k)
    have hgrad : ∀ z, HasGradientAt f (gradient f z) z :=
      fun z ↦ (hA1.differentiable one_ne_zero z).hasGradientAt
    have hg_cont : Continuous (gradient f) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hA1.continuous_fderiv one_ne_zero)
    obtain ⟨hc1_pos, hc1_le, _, _⟩ := shapeNorm_bounds_of_pos hn (U 0) (hU 0)
    have hphi_lb_all : ∀ k (v : EuclideanSpace ℝ (Fin n)),
        (n : ℝ) ^ (-(1 / 6 : ℝ)) * ‖v‖ ≤ shapeNorm (U k) v.ofLp :=
      fun k v ↦ (shapeNorm_bounds_of_pos hn (U k) (hU k)).2.2.1 v
    have hphi_ub_all : ∀ k (v : EuclideanSpace ℝ (Fin n)),
        shapeNorm (U k) v.ofLp ≤ (1 : ℝ) * ‖v‖ :=
      fun k v ↦ (shapeNorm_bounds_of_pos hn (U k) (hU k)).2.2.2 v
    have hs_ray_h : ∀ k (t : ℝ), 0 ≤ t →
        hilbertCubicModel 0 (gradient f (θ k)) (Bop k)
          (fun v ↦ shapeNorm (U k) v.ofLp) (μ k) (s k) ≤
        hilbertCubicModel 0 (gradient f (θ k)) (Bop k)
          (fun v ↦ shapeNorm (U k) v.ofLp) (μ k) (-t • gradient f (θ k)) := by
      intro k t ht
      rw [hilbertCubicModel_lsr1_eq_cubicModel, hilbertCubicModel_lsr1_eq_cubicModel]
      simpa using hs_ray k t ht
    have hθ_rec : ∀ k, θ (k + 1) = arcsNextTheta (θ k) (s k) η₁
        (arcsRatio f (θ k) (hilbertCubicModel 0 (gradient f (θ k)) (Bop k)
          (fun v ↦ shapeNorm (U k) v.ofLp) (μ k) (s k)) (s k)) := by
      intro k
      have hk := congrArg Prod.fst (hStep k)
      rw [arcsLsr1Step_def] at hk
      dsimp only at hk
      dsimp only [Bop]
      rw [hilbertCubicModel_lsr1_eq_cubicModel]
      exact hk
    have hμ_rec : ∀ k, μ (k + 1) = arcsNextMu (μ k) γ₁ γ₂ η₁ η₂
        (arcsRatio f (θ k) (hilbertCubicModel 0 (gradient f (θ k)) (Bop k)
          (fun v ↦ shapeNorm (U k) v.ofLp) (μ k) (s k)) (s k)) := by
      intro k
      have hk := congrArg Prod.snd (hStep k)
      rw [arcsLsr1Step_def] at hk
      dsimp only at hk
      dsimp only [Bop]
      rw [hilbertCubicModel_lsr1_eq_cubicModel]
      exact hk
    exact hilbert_arcs_tendsto_zero hgrad hg_cont hA2 hκB hB_bdd hc1_pos hc1_le
      hphi_lb_all hphi_ub_all hη₁ hη₁₂ hη₂ hγ₁ hγ₁₂ hγ_sum hμ₀ rfl hs_ray_h hθ_rec hμ_rec hA3
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hzero : (fun k ↦ ‖gradient f (θ k)‖) = fun _ ↦ (0 : ℝ) := by
      ext k
      have hg0 : gradient f (θ k) = 0 := Subsingleton.elim _ _
      rw [hg0, norm_zero]
    rw [hzero]
    exact tendsto_const_nhds

/-- Global full-sequence convergence of ARCs-LSR1: adding subsequence gradient
equicontinuity (`SubseqGradEquicont f θ`) to the `liminf` convergence hypotheses strengthens
`liminf ‖∇ f(θ_k)‖ = 0` to `Tendsto (fun k ↦ ‖gradient f (θ k)‖) atTop (𝓝 0)`. -/
theorem cor_arcs_lsr1_tendsto_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA1 : IsObjC1 f) (hA2 : IsObjBddBelow f)
    {ε εtilde δ_max : ℝ} (hε : 0 < ε) (hεt : 0 < εtilde)
    {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ δ_max)
    (sPair yPair : ℕ → Fin n → ℝ) (m : ℕ)
    (hWindow : ∀ k, sr1WindowAccepted ε εtilde (δ k • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs sPair yPair m k))
    {U : ℕ → Matrix (Fin n) (Fin n) ℝ} (hU : ∀ k, (U k)ᵀ * U k = 1)
    {η₁ η₂ γ₁ γ₂ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ_sum : 2 < γ₁ + γ₂)
    {θ s : ℕ → EuclideanSpace ℝ (Fin n)} {μ : ℕ → ℝ} (hμ₀ : 0 < μ 0)
    (hs_ray : ∀ k (t : ℝ), 0 ≤ t →
      cubicModel 0 (gradient f (θ k)).ofLp
        (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) (μ k) (s k).ofLp ≤
      cubicModel 0 (gradient f (θ k)).ofLp
        (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) (μ k) (-t • (gradient f (θ k)).ofLp))
    (hStep : ∀ k, (θ (k + 1), μ (k + 1)) =
      arcsLsr1Step f (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) η₁ η₂ γ₁ γ₂ (θ k) (s k) (μ k))
    (hA3 : SubseqGradEquicont f θ) :
    Tendsto (fun k ↦ ‖gradient f (θ k)‖) atTop (𝓝 0) := by
  have hδ_max_nonneg : 0 ≤ δ_max := (abs_nonneg (δ 0)).trans (hδ 0)
  have hκB : 0 ≤ δ_max * Real.sqrt n + (m : ℝ) / (ε * εtilde) := by positivity
  refine cor_arcs_lsr1_tendsto_zero_of_opNorm_bdd hA1 hA2 hκB (fun k ↦ ?_) hU hη₁ hη₁₂ hη₂ hγ₁
    hγ₁₂ hγ_sum hμ₀ hs_ray hStep hA3
  rw [← lsr1LinOp_def]
  exact lemma_lsr1_opNorm_bound_at hε hεt (hδ k) sPair yPair m k (hWindow k)

/-- End-to-end full-sequence convergence specialization for `arcsLsr1TrialStep` /
`cubicPracticalStep` under `SubseqGradEquicont f θ`. -/
theorem cor_arcs_lsr1_tendsto_zero_practical {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA1 : IsObjC1 f) (hA2 : IsObjBddBelow f)
    {ε εtilde δ_max : ℝ} (hε : 0 < ε) (hεt : 0 < εtilde)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_ub : ∀ k, δ k < δ_max)
    (sPair yPair : ℕ → Fin n → ℝ) (m : ℕ) (hmn : ∀ k, min m k ≤ n)
    (hWindow : ∀ k, sr1WindowAccepted ε εtilde (δ k • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs sPair yPair m k))
    (U_par : ∀ k, Matrix (Fin n) (Fin (min m k)) ℝ)
    (U_perp : ∀ k, Matrix (Fin n) (Fin (n - min m k)) ℝ)
    (U : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (lam_hat : ∀ k, Fin (min m k) → ℝ)
    (hU_par : ∀ k, U_par k = (U k).submatrix id (Fin.castLE (hmn k)))
    (hU_perp : ∀ k, U_perp k = (U k).submatrix id (fun j ↦ ⟨min m k + j.1, by omega⟩))
    (hU : ∀ k, (U k)ᵀ * U k = 1)
    {θ : ℕ → EuclideanSpace ℝ (Fin n)} {μ : ℕ → ℝ} (hμ₀ : 0 < μ 0)
    (hAlign : ∀ k (j : Fin (n - min m k)), 0 < (j : ℕ) →
      (fun r ↦ U_perp k r j) ⬝ᵥ (gradient f (θ k)).ofLp = 0)
    (hB_fact : ∀ k,
      lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k =
        U_par k * Matrix.diagonal (lam_hat k) * (U_par k)ᵀ + δ k • 1)
    {η₁ η₂ γ₁ γ₂ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ_sum : 2 < γ₁ + γ₂)
    (hStep : ∀ k, (θ (k + 1), μ (k + 1)) =
      arcsLsr1Step f (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) η₁ η₂ γ₁ γ₂ (θ k) (arcsLsr1TrialStep (U_par k) (gradient f (θ k)) (lam_hat k)
          (δ k) (μ k)) (μ k))
    (hA3 : SubseqGradEquicont f θ) :
    Tendsto (fun k ↦ ‖gradient f (θ k)‖) atTop (𝓝 0) := by
  have hδ : ∀ k, |δ k| ≤ δ_max := fun k ↦ by
    rw [abs_of_pos (hδ_pos k)]
    exact (hδ_ub k).le
  have hμ_pos : ∀ k, 0 < μ k := by
    intro k
    induction k with
    | zero => exact hμ₀
    | succ k ih =>
      have hk : μ (k + 1) = (arcsLsr1Step f
          (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
          (U k) η₁ η₂ γ₁ γ₂ (θ k) (arcsLsr1TrialStep (U_par k) (gradient f (θ k)) (lam_hat k)
            (δ k) (μ k)) (μ k)).2 := congrArg Prod.snd (hStep k)
      rw [hk]
      exact arcsLsr1Step_mu_pos f _ _ hγ₁ hγ₁₂ _ _ ih
  refine cor_arcs_lsr1_tendsto_zero hA1 hA2 hε hεt hδ sPair yPair m hWindow hU hη₁ hη₁₂ hη₂ hγ₁
    hγ₁₂ hγ_sum hμ₀ (fun k t _ ↦ ?_) hStep hA3
  rw [arcsLsr1TrialStep_ofLp]
  exact cubicPracticalStep_isMin (hmn k) (hU_par k) (hU_perp k) (hU k) (hAlign k) (hB_fact k)
    (hδ_pos k) (hμ_pos k) 0 (-t • (gradient f (θ k)).ofLp)

end DeterministicConvergence

section StochasticConvergence

/-- Under `IsObjBddBelow f` and `IsStochasticBatchSchedule f θ batch J₀ J τ`, the minibatch
reaches full dataset cardinality `Finset.univ` in finitely many iterations and remains full
thereafter. -/
theorem exists_full_batch_of_A4 {α : Type*} [Fintype α] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin n)}
    {batch : ℕ → Finset α} {J₀ J : ℕ} {τ : ℝ}
    (hf_bdd : IsObjBddBelow f)
    (hA4 : IsStochasticBatchSchedule f θ batch J₀ J τ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → batch k = Finset.univ := by
  rw [isObjBddBelow_iff] at hf_bdd
  rw [isStochasticBatchSchedule_iff] at hA4
  rcases hA4 with ⟨_, _, hτ, _, hmono, hinc⟩
  by_contra hno
  push Not at hno
  have hlt_card : ∀ k : ℕ, (batch k).card < Fintype.card α := by
    intro k
    obtain ⟨k', hk', hne⟩ := hno k
    have hcard_le : (batch k').card ≤ Fintype.card α := Finset.card_le_univ _
    have hcard_lt : (batch k').card < Fintype.card α :=
      lt_of_le_of_ne hcard_le (fun heq ↦ hne (Finset.eq_univ_of_card (batch k') heq))
    have hle_kk' : (batch k).card ≤ (batch k').card := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
      clear hno hne hcard_le hcard_lt
      induction d with
      | zero => exact le_rfl
      | succ d ih => exact (ih (by omega)).trans (hmono _)
    exact lt_of_le_of_lt hle_kk' hcard_lt
  have hd_mono : Monotone (fun ℓ ↦ (batch (J₀ + ℓ * J)).card) := by
    intro a b hab
    have hle : J₀ + a * J ≤ J₀ + b * J := Nat.add_le_add_left (Nat.mul_le_mul_right J hab) J₀
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    dsimp only
    rw [hd]
    clear hab hle hd
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact ih.trans (hmono _)
  let rem : ℕ → ℕ := fun ℓ ↦ Fintype.card α - (batch (J₀ + ℓ * J)).card
  have hrem_nonempty : (Set.range rem).Nonempty := ⟨rem 0, 0, rfl⟩
  obtain ⟨L₀, hL₀_eq⟩ := Nat.sInf_mem hrem_nonempty
  have hL₀_min : ∀ ℓ : ℕ, rem L₀ ≤ rem ℓ := fun ℓ ↦ by
    rw [hL₀_eq]
    exact Nat.sInf_le ⟨ℓ, rfl⟩
  have hstab : ∀ ℓ : ℕ, L₀ ≤ ℓ →
      (batch (J₀ + ℓ * J)).card = (batch (J₀ + L₀ * J)).card := fun ℓ hℓ ↦ by
    have h1 : (batch (J₀ + L₀ * J)).card ≤ (batch (J₀ + ℓ * J)).card := hd_mono hℓ
    have h2 : Fintype.card α - (batch (J₀ + L₀ * J)).card ≤
        Fintype.card α - (batch (J₀ + ℓ * J)).card := hL₀_min ℓ
    have h3 : (batch (J₀ + ℓ * J)).card ≤ Fintype.card α := Finset.card_le_univ _
    omega
  have hdec : ∀ ℓ : ℕ, L₀ ≤ ℓ →
      f (θ (J₀ + (ℓ + 1) * J)) ≤ f (θ (J₀ + ℓ * J)) - τ := fun ℓ hℓ ↦ by
    by_contra hgt
    push Not at hgt
    have hlt := hinc ℓ (hlt_card _) hgt
    have heq1 := hstab ℓ hℓ
    have heq2 := hstab (ℓ + 1) (by omega)
    omega
  have htelesc : ∀ t : ℕ,
      f (θ (J₀ + (L₀ + t) * J)) ≤ f (θ (J₀ + L₀ * J)) - (t : ℝ) * τ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := hdec (L₀ + t) (by omega)
      have hidx : L₀ + (t + 1) = (L₀ + t) + 1 := by omega
      rw [hidx]
      have hcast : ((t + 1 : ℕ) : ℝ) * τ = (t : ℝ) * τ + τ := by push_cast; ring
      linarith
  obtain ⟨M, hM⟩ := hf_bdd
  obtain ⟨t, ht⟩ := exists_nat_gt ((f (θ (J₀ + L₀ * J)) - M) / τ)
  have hM_le : M ≤ f (θ (J₀ + (L₀ + t) * J)) := hM ⟨_, rfl⟩
  have ht_mul : f (θ (J₀ + L₀ * J)) - M < (t : ℝ) * τ := (div_lt_iff₀ hτ).mp ht
  linarith [htelesc t]

/-- Differentiability of each component loss `loss i` ensures that the full-batch gradient
`batchGradient loss Finset.univ θ` equals `gradient (empiricalRisk loss) θ`. -/
theorem batchGradient_univ_eq_gradient_empiricalRisk {α : Type*} [Fintype α]
    {n : ℕ} {loss : α → EuclideanSpace ℝ (Fin n) → ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ i : α, DifferentiableAt ℝ (loss i) θ) :
    batchGradient loss Finset.univ θ = gradient (empiricalRisk loss) θ := by
  have hgrad_sum :
      HasGradientAt (fun z ↦ ∑ i : α, loss i z) (∑ i : α, gradient (loss i) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    exact HasFDerivAt.fun_sum fun i _ ↦ (hdiff i).hasGradientAt.hasFDerivAt
  have hgrad_emp :
      HasGradientAt (empiricalRisk loss)
        ((Fintype.card α : ℝ)⁻¹ • ∑ i : α, gradient (loss i) θ) θ := by
    have hfun : empiricalRisk loss = fun z ↦ (Fintype.card α : ℝ)⁻¹ • ∑ i : α, loss i z := by
      ext z
      rw [empiricalRisk_apply, smul_eq_mul]
    rw [hfun, hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.mp hgrad_sum).const_smul (Fintype.card α : ℝ)⁻¹
  rw [hgrad_emp.gradient, batchGradient_apply, Finset.card_univ]

/-- Once consecutive batches reach `Finset.univ`, `stochasticSecantDiff loss batch θ k` equals the
exact full-batch secant gradient difference `secantGradDiff (empiricalRisk loss) θ k`. -/
theorem stochasticSecantDiff_eq_secantGradDiff_of_univ {α : Type*} [Fintype α]
    {n : ℕ} {loss : α → EuclideanSpace ℝ (Fin n) → ℝ}
    (hloss_diff : ∀ i θ', DifferentiableAt ℝ (loss i) θ')
    {batch : ℕ → Finset α} {θ : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hk : batch k = Finset.univ) (hk1 : batch (k + 1) = Finset.univ) :
    stochasticSecantDiff loss batch θ k = secantGradDiff (empiricalRisk loss) θ k := by
  rw [stochasticSecantDiff_apply, secantGradDiff_apply, hk, hk1,
    batchGradient_univ_eq_gradient_empiricalRisk (fun i ↦ hloss_diff i (θ (k + 1))),
    batchGradient_univ_eq_gradient_empiricalRisk (fun i ↦ hloss_diff i (θ k))]

/-- Global stochastic ARCs-LSR1 convergence: under `IsObjC1 (empiricalRisk loss)`,
`IsObjBddBelow (empiricalRisk loss)`, `IsStochasticBatchSchedule`, `SubseqGradEquicont`,
component differentiability, L-SR1 window bounds (`sr1WindowAccepted`), positive weights `μ k`,
and full-batch Cauchy-ray and `arcsLsr1Step` updates once full batches are reached, the
iterates satisfy `Tendsto (fun k ↦ ‖gradient (empiricalRisk loss) (θ k)‖) atTop (𝓝 0)`. -/
theorem thm_stochastic_arcs_lsr1_tendsto_zero {α : Type*} [Fintype α] {n : ℕ}
    {loss : α → EuclideanSpace ℝ (Fin n) → ℝ}
    (hloss_diff : ∀ i θ', DifferentiableAt ℝ (loss i) θ')
    (hA1 : IsObjC1 (empiricalRisk loss))
    (hA2 : IsObjBddBelow (empiricalRisk loss))
    {θ s : ℕ → EuclideanSpace ℝ (Fin n)} {batch : ℕ → Finset α} {J₀ J : ℕ} {τ : ℝ}
    (hA4 : IsStochasticBatchSchedule (empiricalRisk loss) θ batch J₀ J τ)
    (hA3 : SubseqGradEquicont (empiricalRisk loss) θ)
    {ε εtilde δ_max : ℝ} (hε : 0 < ε) (hεt : 0 < εtilde)
    {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ δ_max)
    (sPair yPair : ℕ → Fin n → ℝ) (m : ℕ)
    (hWindow : ∀ k, sr1WindowAccepted ε εtilde (δ k • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs sPair yPair m k))
    {U : ℕ → Matrix (Fin n) (Fin n) ℝ} (hU : ∀ k, (U k)ᵀ * U k = 1)
    {η₁ η₂ γ₁ γ₂ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ_sum : 2 < γ₁ + γ₂)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k)
    (hs_ray : ∀ k, batch k = Finset.univ → ∀ t : ℝ, 0 ≤ t →
      cubicModel 0 (batchGradient loss (batch k) (θ k)).ofLp
        (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) (μ k) (s k).ofLp ≤
      cubicModel 0 (batchGradient loss (batch k) (θ k)).ofLp
        (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) (μ k) (-t • (batchGradient loss (batch k) (θ k)).ofLp))
    (hStep : ∀ k, batch k = Finset.univ → (θ (k + 1), μ (k + 1)) =
      arcsLsr1Step (empiricalRisk loss)
        (lsr1ApproxMatrix (δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m k)
        (U k) η₁ η₂ γ₁ γ₂ (θ k) (s k) (μ k)) :
    Tendsto (fun k ↦ ‖gradient (empiricalRisk loss) (θ k)‖) atTop (𝓝 0) := by
  obtain ⟨K₀, hK₀⟩ := exists_full_batch_of_A4 hA2 hA4
  let B' : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun k ↦ lsr1ApproxMatrix (δ (K₀ + k) • (1 : Matrix (Fin n) (Fin n) ℝ)) sPair yPair m (K₀ + k)
  let U' : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ U (K₀ + k)
  let θ' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ θ (K₀ + k)
  let s' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ s (K₀ + k)
  let μ' : ℕ → ℝ := fun k ↦ μ (K₀ + k)
  have hδ_max_nonneg : 0 ≤ δ_max := (abs_nonneg (δ 0)).trans (hδ 0)
  have hκB : 0 ≤ δ_max * Real.sqrt n + (m : ℝ) / (ε * εtilde) := by positivity
  have hB'_bdd : ∀ k, ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap (B' k)‖ ≤ δ_max * Real.sqrt n + (m : ℝ) / (ε * εtilde) := by
    intro k
    rw [← lsr1LinOp_def]
    exact lemma_lsr1_opNorm_bound_at hε hεt (hδ (K₀ + k)) sPair yPair m (K₀ + k)
      (hWindow (K₀ + k))
  have hs'_ray : ∀ k (t : ℝ), 0 ≤ t →
      cubicModel 0 (gradient (empiricalRisk loss) (θ' k)).ofLp (B' k) (U' k) (μ' k) (s' k).ofLp ≤
      cubicModel 0 (gradient (empiricalRisk loss) (θ' k)).ofLp (B' k) (U' k) (μ' k)
        (-t • (gradient (empiricalRisk loss) (θ' k)).ofLp) := by
    intro k t ht
    have hbk := hK₀ (K₀ + k) (Nat.le_add_right K₀ k)
    have hbg : batchGradient loss (batch (K₀ + k)) (θ (K₀ + k)) =
        gradient (empiricalRisk loss) (θ (K₀ + k)) := by
      rw [hbk]
      exact batchGradient_univ_eq_gradient_empiricalRisk fun i ↦ hloss_diff i (θ (K₀ + k))
    have hray := hs_ray (K₀ + k) hbk t ht
    rwa [hbg] at hray
  have hStep' : ∀ k, (θ' (k + 1), μ' (k + 1)) =
      arcsLsr1Step (empiricalRisk loss) (B' k) (U' k) η₁ η₂ γ₁ γ₂ (θ' k) (s' k) (μ' k) := by
    intro k
    have hbk := hK₀ (K₀ + k) (Nat.le_add_right K₀ k)
    have hidx : K₀ + (k + 1) = (K₀ + k) + 1 := by omega
    change (θ (K₀ + (k + 1)), μ (K₀ + (k + 1))) = _
    rw [hidx]
    exact hStep (K₀ + k) hbk
  have htend_shift : Tendsto (fun k ↦ ‖gradient (empiricalRisk loss) (θ' k)‖) atTop (𝓝 0) :=
    cor_arcs_lsr1_tendsto_zero_of_opNorm_bdd hA1 hA2 hκB hB'_bdd (fun k ↦ hU (K₀ + k))
      hη₁ hη₁₂ hη₂ hγ₁ hγ₁₂ hγ_sum (hμ_pos K₀) hs'_ray hStep' (subseqGradEquicont_shift hA3 K₀)
  have hθ'_eq : (fun k ↦ ‖gradient (empiricalRisk loss) (θ (k + K₀))‖) =
      fun k ↦ ‖gradient (empiricalRisk loss) (θ' k)‖ := by
    ext k
    dsimp only [θ']
    rw [Nat.add_comm]
  exact (tendsto_add_atTop_iff_nat K₀
    (f := fun k ↦ ‖gradient (empiricalRisk loss) (θ k)‖)).mp (hθ'_eq ▸ htend_shift)

end StochasticConvergence

end Papers.arxiv_2502_12298
