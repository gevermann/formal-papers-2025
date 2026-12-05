module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2510_05386.Defs

/-!
# Geometric, Lipschitz, and Variance Bounds for Random-Feature KL Estimation

This module establishes Lemma 10 (`lem:constants`) and parameter-box projection properties from
Foss and Lamperski (`arXiv:2510.05386v1`).

## Main declarations

- `norm_le_of_mem_paramBox`, `dist_le_diamTheta_of_mem_paramBox`, `diam_paramBox_eq`:
  Euclidean norm and diameter bounds on the parameter box $\Theta$.
- `norm_randomFeature_le`, `abs_rfNet_le`, `exp_rfNet_mem_zInterval`, `zInterval_diam_le`,
  `algIter_mem_invariantSet`: feature norm, network output, invariant interval $\mathcal{Z}$,
  and trajectory invariance bounds.
- `zStar`, `lipschitzOnWith_zStar`: expected partition function $z^\star(\theta)$ and its
  Lipschitz constant $L_z$ on $\Theta$.
- `norm_algGradEst_le`, `lipschitzOnWith_algGradEst_z`, `variance_exp_rfNet_le`: gradient
  estimator norm bound $G$, Lipschitz constant $L_F$ in $z$, and second-moment bound $\nu^2$.

## Source correspondence

- `mainProof.tex` (`\label{lem:constants}`, `\label{it:DTheta}`, `\label{it:DZ}`,
  `\label{eq:featureSize}`, `\label{eq:nnSize}`, `\label{it:zStarLipschitz}`,
  `\label{it:FLipschitz}`, `\label{it:variance}`).
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal

public section

/-! ### Geometric, Lipschitz, and Variance Quantities -/

/-- Every parameter vector $\theta \in \Theta$ satisfies $\|\theta\|_2 \le C_\Theta / \sqrt{m}$. -/
theorem norm_le_of_mem_paramBox {m : ℕ} {CΘ : ℝ}
    (hm : 1 ≤ m) (hC : 0 ≤ CΘ) {θ : EuclideanSpace ℝ (Fin m)}
    (hθ : θ ∈ paramBox m CΘ) :
    ‖θ‖ ≤ CΘ / Real.sqrt m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hrhs_nonneg : 0 ≤ CΘ / Real.sqrt m := div_nonneg hC hsqrt_pos.le
  have hsq : ‖θ‖ ^ 2 ≤ (CΘ / Real.sqrt m) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ‖θ.ofLp i‖ ^ 2 ≤ (CΘ / (m : ℝ)) ^ 2 := by
      intro i _
      rw [Real.norm_eq_abs]
      have hi : |θ.ofLp i| ≤ CΘ / (m : ℝ) := mem_paramBox_iff.mp hθ i
      exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (div_nonneg hC hm_pos.le)])
    calc
      ∑ i : Fin m, ‖θ.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin m, (CΘ / (m : ℝ)) ^ 2 := Finset.sum_le_sum hcoord
      _ = (m : ℝ) * (CΘ / (m : ℝ)) ^ 2 := by simp
      _ = (CΘ / Real.sqrt m) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt hm_pos.le]
        field_simp [hm_pos.ne']
  nlinarith [norm_nonneg θ]

/-- Any two parameter vectors $\theta_1, \theta_2 \in \Theta$ satisfy
$\|\theta_1 - \theta_2\|_2 \le D_\Theta$. -/
theorem dist_le_diamTheta_of_mem_paramBox {m : ℕ} {CΘ : ℝ}
    (hm : 1 ≤ m) (hC : 0 ≤ CΘ) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ paramBox m CΘ) (hθ₂ : θ₂ ∈ paramBox m CΘ) :
    dist θ₁ θ₂ ≤ diamTheta m CΘ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf : ((1 / (2 : ℝ)) • (θ₁ - θ₂)) ∈ paramBox m CΘ := by
    rw [mem_paramBox_iff]
    intro i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := mem_paramBox_iff.mp hθ₁ i
    have h2 := mem_paramBox_iff.mp hθ₂ i
    have htri : |θ₁.ofLp i - θ₂.ofLp i| ≤ |θ₁.ofLp i| + |θ₂.ofLp i| := abs_sub _ _
    linarith
  have hnorm := norm_le_of_mem_paramBox hm hC hhalf
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hnorm
  rw [dist_eq_norm, diamTheta_def]
  calc
    ‖θ₁ - θ₂‖ = 2 * (1 / 2 * ‖θ₁ - θ₂‖) := by ring
    _ ≤ 2 * (CΘ / Real.sqrt m) := by linarith
    _ = 2 * CΘ / Real.sqrt m := by ring

/-- The extremal corner vectors $\pm(C_\Theta/m, \dots, C_\Theta/m)$ lie in $\Theta$ and attain
distance $D_\Theta = 2 C_\Theta / \sqrt{m}$. -/
theorem dist_extremal_paramBox_eq {m : ℕ} {CΘ : ℝ} (hm : 1 ≤ m) (hC : 0 ≤ CΘ) :
    let θPos : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ CΘ / (m : ℝ))
    let θNeg : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ -(CΘ / (m : ℝ)))
    θPos ∈ paramBox m CΘ ∧ θNeg ∈ paramBox m CΘ ∧ dist θPos θNeg = diamTheta m CΘ := by
  intro θPos θNeg
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : 0 ≤ CΘ / (m : ℝ) := div_nonneg hC hm_pos.le
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_paramBox_iff]
    intro i
    simp [θPos, abs_of_nonneg hB]
  · rw [mem_paramBox_iff]
    intro i
    simp [θNeg, abs_of_nonneg hB]
  · have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hsq : dist θPos θNeg ^ 2 = (diamTheta m CΘ) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, diamTheta_def]
      have hterm : ∀ i : Fin m, ‖(θPos - θNeg).ofLp i‖ ^ 2 = (2 * (CΘ / (m : ℝ))) ^ 2 := by
        intro i
        simp only [θPos, θNeg, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        ring
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_pow, Real.sq_sqrt hm_pos.le]
      field_simp [hm_pos.ne']
    have hd1 : 0 ≤ dist θPos θNeg := dist_nonneg
    have hd2 : 0 ≤ diamTheta m CΘ := by
      rw [diamTheta_def]
      exact div_nonneg (mul_nonneg zero_le_two hC) hsqrt_pos.le
    nlinarith

/-- The metric diameter of the parameter box $\Theta$ equals $D_\Theta = 2 C_\Theta / \sqrt{m}$. -/
theorem diam_paramBox_eq {m : ℕ} {CΘ : ℝ} (hm : 1 ≤ m) (hC : 0 ≤ CΘ) :
    Metric.diam (paramBox m CΘ) = diamTheta m CΘ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_nonneg : 0 ≤ diamTheta m CΘ := by
    rw [diamTheta_def]
    exact div_nonneg (mul_nonneg zero_le_two hC) (Real.sqrt_nonneg m)
  obtain ⟨hpos, hneg, hdist⟩ := dist_extremal_paramBox_eq hm hC
  refine le_antisymm ?_ ?_
  · exact Metric.diam_le_of_forall_dist_le hd_nonneg fun θ₁ h₁ θ₂ h₂ ↦
      dist_le_diamTheta_of_mem_paramBox hm hC h₁ h₂
  · rw [← hdist]
    exact Metric.dist_le_diam_of_mem
      (Metric.isBounded_iff.mpr ⟨diamTheta m CΘ, fun θ₁ h₁ θ₂ h₂ ↦
        dist_le_diamTheta_of_mem_paramBox hm hC h₁ h₂⟩)
      hpos hneg

/-- For $w_i \in \mathbb{S}^{n-1}$, $b_i \in [-R, R]$, and $x \in B_R$, the random feature vector
satisfies $\|\phi(x)\|_2 \le 2 R \sqrt{m}$. -/
theorem norm_randomFeature_le {n m : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    ‖randomFeature w b x‖ ≤ 2 * R * Real.sqrt m := by
  have hx_norm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hx
  have hrhs_nonneg : 0 ≤ 2 * R * Real.sqrt m := by positivity
  have hsq : ‖randomFeature w b x‖ ^ 2 ≤ (2 * R * Real.sqrt m) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ‖(randomFeature w b x).ofLp i‖ ^ 2 ≤ (2 * R) ^ 2 := by
      intro i _
      rw [randomFeature_apply, Real.norm_eq_abs, abs_of_nonneg (Real.relu_nonneg _)]
      have hw_norm : ‖w i‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hw i
      have hinner : |inner ℝ (w i) x| ≤ R := by
        calc
          |inner ℝ (w i) x| ≤ ‖w i‖ * ‖x‖ := abs_real_inner_le_norm (w i) x
          _ = 1 * ‖x‖ := by rw [hw_norm]
          _ ≤ R := by linarith
      have harg : |inner ℝ (w i) x + b i| ≤ 2 * R := by
        calc
          |inner ℝ (w i) x + b i| ≤ |inner ℝ (w i) x| + |b i| := abs_add_le _ _
          _ ≤ R + R := add_le_add hinner (hb i)
          _ = 2 * R := by ring
      have hrelu : Real.relu (inner ℝ (w i) x + b i) ≤ 2 * R :=
        (Real.relu_le_abs _).trans harg
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (Real.relu_nonneg _), abs_of_nonneg (by positivity : 0 ≤ 2 * R)]
        exact hrelu)
    calc
      ∑ i : Fin m, ‖(randomFeature w b x).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin m, (2 * R) ^ 2 := Finset.sum_le_sum hcoord
      _ = (m : ℝ) * (2 * R) ^ 2 := by simp
      _ = (2 * R * Real.sqrt m) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        ring
  nlinarith [norm_nonneg (randomFeature w b x)]

/-- For $\theta \in \Theta$, $w_i \in \mathbb{S}^{n-1}$, $b_i \in [-R, R]$, and $x \in B_R$,
the neural network output satisfies $|\psi(x, \theta)| \le 2 R C_\Theta$. -/
theorem abs_rfNet_le {n m : ℕ} {R CΘ : ℝ} (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ paramBox m CΘ) :
    |rfNet w b θ x| ≤ 2 * R * CΘ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  rw [rfNet_def]
  calc
    |inner ℝ (randomFeature w b x) θ|
      ≤ ‖randomFeature w b x‖ * ‖θ‖ := abs_real_inner_le_norm _ _
    _ ≤ (2 * R * Real.sqrt m) * (CΘ / Real.sqrt m) :=
      mul_le_mul (norm_randomFeature_le hR hw hb hx) (norm_le_of_mem_paramBox hm hC hθ)
        (norm_nonneg θ) (by positivity)
    _ = 2 * R * CΘ := by field_simp [hsqrt_pos.ne']

/-- Under the standing parameter and support bounds, $e^{\psi(x, \theta)} \in \mathcal{Z}$. -/
theorem exp_rfNet_mem_zInterval {n m : ℕ} {R CΘ : ℝ} (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ paramBox m CΘ) :
    Real.exp (rfNet w b θ x) ∈ zInterval R CΘ := by
  rw [zInterval_def, mem_Icc]
  have habs := abs_le.mp (abs_rfNet_le hm hR hC hw hb hx hθ)
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr habs.2⟩
  linarith

/-- Any two points $z_1, z_2 \in \mathcal{Z}$ satisfy $|z_1 - z_2| \le D_{\mathcal{Z}}$. -/
theorem zInterval_diam_le {R CΘ z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ zInterval R CΘ) (hz₂ : z₂ ∈ zInterval R CΘ) :
    |z₁ - z₂| ≤ diamZ R CΘ := by
  rw [zInterval_def, mem_Icc] at hz₁ hz₂
  rw [diamZ_def, abs_sub_le_iff]
  have hexp_pos : 0 < Real.exp (-2 * R * CΘ) := Real.exp_pos _
  constructor <;> linarith

/-- Along any sample sequence $\zeta_k \in B_R \times B_R$, the algorithm iterates $(\theta_k, z_k)$
remain in $\Theta \times \mathcal{Z}$ for all $k \ge 0$. -/
theorem algIter_mem_invariantSet {n m : ℕ} {R CΘ α r : ℝ}
    (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m CΘ) (hz₀ : z₀ ∈ zInterval R CΘ)
    {ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hζ : ∀ k, (ζ k).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∧
      (ζ k).2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) (k : ℕ) :
    (algIter CΘ α r w b θ₀ z₀ ζ k).1 ∈ paramBox m CΘ ∧
      (algIter CΘ α r w b θ₀ z₀ ζ k).2 ∈ zInterval R CΘ := by
  induction k with
  | zero =>
    simpa [algIter_zero] using And.intro hθ₀ hz₀
  | succ k ih =>
    rw [algIter_succ]
    refine ⟨?_, ?_⟩
    · rw [algStepTheta_def]
      exact boxProj_mem_paramBox hC _
    · rw [algStepZ_def, zInterval_def, mem_Icc]
      have hzk := ih.2
      rw [zInterval_def, mem_Icc] at hzk
      have hexp := exp_rfNet_mem_zInterval hm hR hC hw hb (hζ k).2 ih.1
      rw [zInterval_def, mem_Icc] at hexp
      have hcomb : (algIter CΘ α r w b θ₀ z₀ ζ k).2 +
          α * (Real.exp (rfNet w b (algIter CΘ α r w b θ₀ z₀ ζ k).1 (ζ k).2) -
            (algIter CΘ α r w b θ₀ z₀ ζ k).2) =
          (1 - α) * (algIter CΘ α r w b θ₀ z₀ ζ k).2 +
            α * Real.exp (rfNet w b (algIter CΘ α r w b θ₀ z₀ ζ k).1 (ζ k).2) := by ring
      rw [hcomb]
      have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      constructor <;> nlinarith

/-- Expected partition function
$z^\star(\theta) = \mathbb{E}_{\mathbb{Q}}[e^{\phi(y)^\top \theta}]$. -/
noncomputable def zStar {n m : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, Real.exp (rfNet w b θ y) ∂Q

lemma zStar_def {n m : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    zStar Q w b θ = ∫ y, Real.exp (rfNet w b θ y) ∂Q := by
  unfold zStar; rfl

lemma continuous_randomFeature {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    Continuous (randomFeature w b) := by
  have heq : randomFeature w b =
      fun x ↦ WithLp.toLp 2 (fun i ↦ Real.relu (inner ℝ (w i) x + b i)) := by
    ext x i
    simp
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact Real.lipschitzWith_relu.continuous.comp
    ((continuous_const.inner continuous_id).add continuous_const)

lemma continuous_rfNet_right {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun x ↦ rfNet w b θ x) := by
  have heq : (fun x ↦ rfNet w b θ x) = fun x ↦ inner ℝ (randomFeature w b x) θ := by
    ext x; rw [rfNet_def]
  rw [heq]
  exact (continuous_randomFeature w b).inner continuous_const

lemma continuous_rfNet_left {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun θ ↦ rfNet w b θ x) := by
  have heq : (fun θ ↦ rfNet w b θ x) = fun θ ↦ inner ℝ (randomFeature w b x) θ := by
    ext θ; rw [rfNet_def]
  rw [heq]
  exact continuous_const.inner continuous_id

lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, ⟨_, hcb⟩, hc⟩ :=
      exists_hasDerivAt_eq_slope Real.exp Real.exp hlt Real.continuous_exp.continuousOn
        (fun x _ ↦ Real.hasDerivAt_exp x)
    have hcexp : Real.exp c ≤ Real.exp M := Real.exp_le_exp.mpr (hcb.le.trans hb)
    have hdiff : Real.exp b - Real.exp a = Real.exp c * (b - a) := by
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc
      linarith
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hcexp (sub_nonneg.mpr hab)

lemma ae_mem_closedBall_left {n : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) :
    ∀ᵐ x ∂P, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  have hΩ : ∀ᵐ x ∂P, x ∈ Ω := ae_iff.mpr hsupp.support_left
  filter_upwards [hΩ] with x hx
  exact hsupp.subset_closedBall hx

lemma ae_mem_closedBall_right {n : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) :
    ∀ᵐ y ∂Q, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  have hΩ : ∀ᵐ y ∂Q, y ∈ Ω := ae_iff.mpr hsupp.support_right
  filter_upwards [hΩ] with y hy
  exact hsupp.subset_closedBall hy

lemma integrable_exp_rfNet {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) (θ : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ Real.exp (rfNet w b θ y)) Q := by
  have := hsupp.isProbability_right
  refine Integrable.of_bound
    (Real.continuous_exp.comp (continuous_rfNet_right w b θ)).aestronglyMeasurable
    (Real.exp (2 * R * Real.sqrt m * ‖θ‖)) ?_
  filter_upwards [ae_mem_closedBall_right hsupp] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc
    rfNet w b θ y ≤ |rfNet w b θ y| := le_abs_self _
    _ = |inner ℝ (randomFeature w b y) θ| := by rw [rfNet_def]
    _ ≤ ‖randomFeature w b y‖ * ‖θ‖ := abs_real_inner_le_norm _ _
    _ ≤ 2 * R * Real.sqrt m * ‖θ‖ :=
      mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hy) (norm_nonneg θ)

/-- The expected partition function $z^\star(\theta)$ is $L_z$-Lipschitz on $\Theta$, where
$L_z = 2 R \sqrt{m} e^{2 R C_\Theta}$. -/
theorem lipschitzOnWith_zStar {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R CΘ : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) :
    LipschitzOnWith (Real.toNNReal (lipZ m R CΘ)) (zStar Q w b) (paramBox m CΘ) := by
  have := hsupp.isProbability_right
  have hL_nonneg : 0 ≤ lipZ m R CΘ := by
    rw [lipZ_def]; positivity
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro θ₁ hθ₁ θ₂ hθ₂
  rw [Real.coe_toNNReal _ hL_nonneg, Real.dist_eq, zStar_def, zStar_def]
  have hint₁ := integrable_exp_rfNet hsupp hR hw hb θ₁
  have hint₂ := integrable_exp_rfNet hsupp hR hw hb θ₂
  have hpt : ∀ᵐ y ∂Q,
      |Real.exp (rfNet w b θ₁ y) - Real.exp (rfNet w b θ₂ y)| ≤
        lipZ m R CΘ * dist θ₁ θ₂ := by
    filter_upwards [ae_mem_closedBall_right hsupp] with y hy
    have h1 : rfNet w b θ₁ y ≤ 2 * R * CΘ :=
      (le_abs_self _).trans (abs_rfNet_le hm hR hC hw hb hy hθ₁)
    have h2 : rfNet w b θ₂ y ≤ 2 * R * CΘ :=
      (le_abs_self _).trans (abs_rfNet_le hm hR hC hw hb hy hθ₂)
    have hdiff : |rfNet w b θ₁ y - rfNet w b θ₂ y| ≤ 2 * R * Real.sqrt m * dist θ₁ θ₂ := by
      rw [rfNet_def, rfNet_def, ← inner_sub_right, dist_eq_norm]
      calc
        |inner ℝ (randomFeature w b y) (θ₁ - θ₂)|
          ≤ ‖randomFeature w b y‖ * ‖θ₁ - θ₂‖ := abs_real_inner_le_norm _ _
        _ ≤ 2 * R * Real.sqrt m * ‖θ₁ - θ₂‖ :=
          mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hy) (norm_nonneg _)
    calc
      |Real.exp (rfNet w b θ₁ y) - Real.exp (rfNet w b θ₂ y)|
        ≤ Real.exp (2 * R * CΘ) * |rfNet w b θ₁ y - rfNet w b θ₂ y| :=
          abs_exp_sub_exp_le h1 h2
      _ ≤ Real.exp (2 * R * CΘ) * (2 * R * Real.sqrt m * dist θ₁ θ₂) :=
          mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
      _ = lipZ m R CΘ * dist θ₁ θ₂ := by rw [lipZ_def]; ring
  calc
    |∫ y, Real.exp (rfNet w b θ₁ y) ∂Q - ∫ y, Real.exp (rfNet w b θ₂ y) ∂Q|
      = |∫ y, (Real.exp (rfNet w b θ₁ y) - Real.exp (rfNet w b θ₂ y)) ∂Q| := by
        rw [integral_sub hint₁ hint₂]
    _ ≤ ∫ y, |Real.exp (rfNet w b θ₁ y) - Real.exp (rfNet w b θ₂ y)| ∂Q :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _y, lipZ m R CΘ * dist θ₁ θ₂ ∂Q :=
        integral_mono_ae (hint₁.sub hint₂).abs (integrable_const _) hpt
    _ = lipZ m R CΘ * dist θ₁ θ₂ := by simp

/-- For $(\theta, z, \zeta) \in \Theta \times \mathcal{Z} \times (B_R \times B_R)$, the
stochastic gradient direction satisfies
$\|F(\theta, z, \zeta)\|_2 \le G = 2 R \sqrt{m}(1 + e^{4 R C_\Theta})$. -/
theorem norm_algGradEst_le {n m : ℕ} {R CΘ : ℝ} (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ paramBox m CΘ)
    {z : ℝ} (hz : z ∈ zInterval R CΘ)
    {ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hζ : ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    ‖algGradEst w b θ z ζ‖ ≤ gradBoundG m R CΘ := by
  rw [algGradEst_def, gradBoundG_def]
  rw [zInterval_def, mem_Icc] at hz
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz.1
  have hz_inv : z⁻¹ ≤ Real.exp (2 * R * CΘ) := by
    calc
      z⁻¹ ≤ (Real.exp (-2 * R * CΘ))⁻¹ := inv_anti₀ (Real.exp_pos _) hz.1
      _ = Real.exp (2 * R * CΘ) := by rw [← Real.exp_neg]; ring_nf
  have hexp_le : Real.exp (rfNet w b θ ζ.2) ≤ Real.exp (2 * R * CΘ) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_rfNet_le hm hR hC hw hb hζ.2 hθ))
  have hcoeff : |z⁻¹ * Real.exp (rfNet w b θ ζ.2)| ≤ Real.exp (4 * R * CΘ) := by
    rw [abs_of_pos (mul_pos (inv_pos.mpr hz_pos) (Real.exp_pos _))]
    calc
      z⁻¹ * Real.exp (rfNet w b θ ζ.2)
        ≤ Real.exp (2 * R * CΘ) * Real.exp (2 * R * CΘ) :=
          mul_le_mul hz_inv hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (4 * R * CΘ) := by rw [← Real.exp_add]; ring_nf
  calc
    ‖randomFeature w b ζ.1 - (z⁻¹ * Real.exp (rfNet w b θ ζ.2)) • randomFeature w b ζ.2‖
      ≤ ‖randomFeature w b ζ.1‖ +
          ‖(z⁻¹ * Real.exp (rfNet w b θ ζ.2)) • randomFeature w b ζ.2‖ := norm_sub_le _ _
    _ = ‖randomFeature w b ζ.1‖ +
          |z⁻¹ * Real.exp (rfNet w b θ ζ.2)| * ‖randomFeature w b ζ.2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * R * Real.sqrt m + Real.exp (4 * R * CΘ) * (2 * R * Real.sqrt m) :=
        add_le_add (norm_randomFeature_le hR hw hb hζ.1)
          (mul_le_mul hcoeff (norm_randomFeature_le hR hw hb hζ.2) (norm_nonneg _)
            (Real.exp_pos _).le)
    _ = 2 * R * Real.sqrt m * (1 + Real.exp (4 * R * CΘ)) := by ring

/-- For fixed $\theta \in \Theta$ and $\zeta \in B_R \times B_R$, the map
$z \mapsto F(\theta, z, \zeta)$ is $L_F$-Lipschitz on $\mathcal{Z}$, where
$L_F = 2 R \sqrt{m} e^{6 R C_\Theta}$. -/
theorem lipschitzOnWith_algGradEst_z {n m : ℕ} {R CΘ : ℝ}
    (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ paramBox m CΘ)
    {ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hζ : ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    LipschitzOnWith (Real.toNNReal (lipF m R CΘ))
      (fun z ↦ algGradEst w b θ z ζ) (zInterval R CΘ) := by
  have hL_nonneg : 0 ≤ lipF m R CΘ := by rw [lipF_def]; positivity
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z₁ hz₁ z₂ hz₂
  rw [Real.coe_toNNReal _ hL_nonneg, dist_eq_norm, Real.dist_eq]
  rw [zInterval_def, mem_Icc] at hz₁ hz₂
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le (Real.exp_pos _) hz₁.1
  have hz₂_pos : 0 < z₂ := lt_of_lt_of_le (Real.exp_pos _) hz₂.1
  have hdiff_vec : algGradEst w b θ z₁ ζ - algGradEst w b θ z₂ ζ =
      ((z₂⁻¹ - z₁⁻¹) * Real.exp (rfNet w b θ ζ.2)) • randomFeature w b ζ.2 := by
    rw [algGradEst_def, algGradEst_def, sub_sub_sub_cancel_left, ← sub_smul]
    congr 1
    ring
  have hinv_diff : |z₂⁻¹ - z₁⁻¹| ≤ Real.exp (4 * R * CΘ) * |z₁ - z₂| := by
    have hident : z₂⁻¹ - z₁⁻¹ = (z₁ - z₂) / (z₁ * z₂) := by
      field_simp [hz₁_pos.ne', hz₂_pos.ne']
    rw [hident, abs_div, abs_of_pos (mul_pos hz₁_pos hz₂_pos), div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc
      (z₁ * z₂)⁻¹ ≤ (Real.exp (-2 * R * CΘ) * Real.exp (-2 * R * CΘ))⁻¹ :=
        inv_anti₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _))
          (mul_le_mul hz₁.1 hz₂.1 (Real.exp_pos _).le hz₁_pos.le)
      _ = Real.exp (4 * R * CΘ) := by
        rw [← Real.exp_add, ← Real.exp_neg]
        ring_nf
  have hexp_le : Real.exp (rfNet w b θ ζ.2) ≤ Real.exp (2 * R * CΘ) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_rfNet_le hm hR hC hw hb hζ.2 hθ))
  have hexp6 : Real.exp (4 * R * CΘ) * Real.exp (2 * R * CΘ) = Real.exp (6 * R * CΘ) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hdiff_vec, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos (rfNet w b θ ζ.2))]
  calc
    |z₂⁻¹ - z₁⁻¹| * Real.exp (rfNet w b θ ζ.2) * ‖randomFeature w b ζ.2‖
      ≤ (Real.exp (4 * R * CΘ) * |z₁ - z₂|) * Real.exp (2 * R * CΘ) *
          (2 * R * Real.sqrt m) :=
        mul_le_mul
          (mul_le_mul hinv_diff hexp_le (Real.exp_pos _).le
            (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))
          (norm_randomFeature_le hR hw hb hζ.2) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (Real.exp_pos _).le)
    _ = 2 * R * Real.sqrt m * (Real.exp (4 * R * CΘ) * Real.exp (2 * R * CΘ)) *
          |z₁ - z₂| := by
        ring
    _ = lipF m R CΘ * |z₁ - z₂| := by
        rw [hexp6, lipF_def]

/-- For $\theta \in \Theta$, the variance of $e^{\psi(y, \theta)}$ under $\mathbb{Q}$ satisfies
$\mathbb{E}_{\mathbb{Q}}[(e^{\psi(y, \theta)} - z^\star(\theta))^2] \le \nu^2 =
e^{4 R C_\Theta}$. -/
theorem variance_exp_rfNet_le {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R CΘ : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ paramBox m CΘ) :
    ∫ y, (Real.exp (rfNet w b θ y) - zStar Q w b θ) ^ 2 ∂Q ≤ varBoundNu R CΘ ^ 2 := by
  have := hsupp.isProbability_right
  have hint1 : Integrable (fun y ↦ Real.exp (rfNet w b θ y)) Q :=
    integrable_exp_rfNet hsupp hR hw hb θ
  have hint2 : Integrable (fun y ↦ Real.exp (rfNet w b θ y) ^ 2) Q := by
    refine Integrable.of_bound
      ((Real.continuous_exp.comp (continuous_rfNet_right w b θ)).pow 2).aestronglyMeasurable
      (Real.exp (4 * R * CΘ)) ?_
    filter_upwards [ae_mem_closedBall_right hsupp] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : Real.exp (rfNet w b θ y) ≤ Real.exp (2 * R * CΘ) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_rfNet_le hm hR hC hw hb hy hθ))
    calc
      Real.exp (rfNet w b θ y) ^ 2 ≤ Real.exp (2 * R * CΘ) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          exact h1)
      _ = Real.exp (4 * R * CΘ) := by rw [sq, ← Real.exp_add]; ring_nf
  have hexpand : (fun y ↦ (Real.exp (rfNet w b θ y) - zStar Q w b θ) ^ 2) =
      fun y ↦ Real.exp (rfNet w b θ y) ^ 2 -
        2 * zStar Q w b θ * Real.exp (rfNet w b θ y) + zStar Q w b θ ^ 2 := by
    ext y; ring
  rw [hexpand]
  have hint_sub : Integrable
      (fun y ↦ Real.exp (rfNet w b θ y) ^ 2 -
        2 * zStar Q w b θ * Real.exp (rfNet w b θ y)) Q :=
    hint2.sub (hint1.const_mul _)
  rw [integral_add hint_sub (integrable_const _),
    integral_sub hint2 (hint1.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← zStar_def]
  have hsq_id : (∫ y, Real.exp (rfNet w b θ y) ^ 2 ∂Q) -
      2 * zStar Q w b θ * zStar Q w b θ + zStar Q w b θ ^ 2 =
      (∫ y, Real.exp (rfNet w b θ y) ^ 2 ∂Q) - zStar Q w b θ ^ 2 := by ring
  rw [hsq_id]
  have hbound2 : ∫ y, Real.exp (rfNet w b θ y) ^ 2 ∂Q ≤ Real.exp (4 * R * CΘ) := by
    calc
      ∫ y, Real.exp (rfNet w b θ y) ^ 2 ∂Q ≤ ∫ _y, Real.exp (4 * R * CΘ) ∂Q := by
        refine integral_mono_ae hint2 (integrable_const _) ?_
        filter_upwards [ae_mem_closedBall_right hsupp] with y hy
        have h1 : Real.exp (rfNet w b θ y) ≤ Real.exp (2 * R * CΘ) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_rfNet_le hm hR hC hw hb hy hθ))
        calc
          Real.exp (rfNet w b θ y) ^ 2 ≤ Real.exp (2 * R * CΘ) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
              exact h1)
          _ = Real.exp (4 * R * CΘ) := by rw [sq, ← Real.exp_add]; ring_nf
      _ = Real.exp (4 * R * CΘ) := by simp
  rw [varBoundNu_def, sq (Real.exp _), ← Real.exp_add]
  have hexp4 : 2 * R * CΘ + 2 * R * CΘ = 4 * R * CΘ := by ring
  rw [hexp4]
  nlinarith [sq_nonneg (zStar Q w b θ)]

/-- The parameter box $\Theta$ is a convex subset of $\mathbb{R}^m$. -/
theorem convex_paramBox (m : ℕ) (CΘ : ℝ) : Convex ℝ (paramBox m CΘ) := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  rw [mem_paramBox_iff] at h₁ h₂ ⊢
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    |a * θ₁.ofLp i + b * θ₂.ofLp i|
      ≤ |a * θ₁.ofLp i| + |b * θ₂.ofLp i| := abs_add_le _ _
    _ = a * |θ₁.ofLp i| + b * |θ₂.ofLp i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (CΘ / (m : ℝ)) + b * (CΘ / (m : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ i) ha)
          (mul_le_mul_of_nonneg_left (h₂ i) hb)
    _ = CΘ / (m : ℝ) := by linear_combination (CΘ / (m : ℝ)) * hab

/-- The parameter box $\Theta$ is compact in $\mathbb{R}^m$. -/
theorem isCompact_paramBox (m : ℕ) (CΘ : ℝ) : IsCompact (paramBox m CΘ) := by
  have hclosed : IsClosed (paramBox m CΘ) := by
    have heq : paramBox m CΘ = ⋂ i : Fin m, {θ | |θ.ofLp i| ≤ CΘ / (m : ℝ)} := by
      ext θ; simp [mem_paramBox_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    exact isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const
  have hnorm_le : ∀ θ ∈ paramBox m CΘ, ‖θ‖ ≤ Real.sqrt m * |CΘ / (m : ℝ)| := by
    intro θ hθ
    have hsq : ‖θ‖ ^ 2 ≤ (Real.sqrt m * |CΘ / (m : ℝ)|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin m, ‖θ.ofLp i‖ ^ 2
          ≤ ∑ _i : Fin m, |CΘ / (m : ℝ)| ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr (by
              rw [abs_abs, abs_abs]
              exact (mem_paramBox_iff.mp hθ i).trans (le_abs_self _))
        _ = (m : ℝ) * |CΘ / (m : ℝ)| ^ 2 := by simp
        _ = (Real.sqrt m * |CΘ / (m : ℝ)|) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    nlinarith [norm_nonneg θ, show 0 ≤ Real.sqrt m * |CΘ / (m : ℝ)| by positivity]
  have hbdd : Bornology.IsBounded (paramBox m CΘ) := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * (Real.sqrt m * |CΘ / (m : ℝ)|), fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
    calc
      dist θ₁ θ₂ ≤ ‖θ₁‖ + ‖θ₂‖ := dist_le_norm_add_norm θ₁ θ₂
      _ ≤ Real.sqrt m * |CΘ / (m : ℝ)| + Real.sqrt m * |CΘ / (m : ℝ)| :=
          add_le_add (hnorm_le θ₁ h₁) (hnorm_le θ₂ h₂)
      _ = 2 * (Real.sqrt m * |CΘ / (m : ℝ)|) := by ring
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The parameter box $\Theta$ is nonempty whenever $C_\Theta \ge 0$. -/
theorem nonempty_paramBox {m : ℕ} {CΘ : ℝ} (hC : 0 ≤ CΘ) : (paramBox m CΘ).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_paramBox_iff]
  intro i
  simp [div_nonneg hC (Nat.cast_nonneg m)]

/-- Euclidean box projection $\Pi_{[-B, B]^m}$ is non-expansive. -/
theorem norm_boxProj_sub_le {m : ℕ} (B : ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
    ‖boxProj B u - boxProj B v‖ ≤ ‖u - v‖ := by
  have hsq : ‖boxProj B u - boxProj B v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, boxProj_apply, Real.norm_eq_abs]
    have h1 : LipschitzWith (1 * 1) (fun t : ℝ ↦ max (-B) (min B t)) :=
      (LipschitzWith.id.const_max (-B)).comp (LipschitzWith.id.const_min B)
    have hd := h1.dist_le_mul (u.ofLp i) (v.ofLp i)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hd
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_abs])
  nlinarith [norm_nonneg (boxProj B u - boxProj B v), norm_nonneg (u - v)]

/-- Euclidean box projection fixes every point $\theta \in \Theta$. -/
theorem boxProj_eq_self_of_mem_paramBox {m : ℕ} {CΘ : ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ paramBox m CΘ) :
    boxProj (CΘ / (m : ℝ)) θ = θ := by
  ext i
  have hi := abs_le.mp (mem_paramBox_iff.mp hθ i)
  simp [boxProj_apply, min_eq_right hi.2, max_eq_right hi.1]


end

end Papers.arxiv_2510_05386
