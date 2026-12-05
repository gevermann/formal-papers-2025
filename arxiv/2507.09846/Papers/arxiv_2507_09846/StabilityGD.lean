module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minhak Song, Beomhan Baek, Kwangjun Ahn,
   Chulhee Yun, "Through the River: Understanding the Benefit of Schedule-Free Methods for
   Language Model Training", arXiv:2507.09846 (v4), https://arxiv.org/abs/2507.09846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2507_09846.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Edge-of-Stability Threshold of Schedule-Free Gradient Descent

Quadratic recurrence structure and exact Edge-of-Stability divergence threshold of Schedule-Free
Gradient Descent (`SF-GD`) from `arXiv:2507.09846v4`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.09846».sharpness_eq_eigenvalues₀_zero`,
  `Papers.«arxiv-2507.09846».isGreatest_spectrum_sharpness`,
  `Papers.«arxiv-2507.09846».exists_unit_top_eigenvector`,
  `Papers.«arxiv-2507.09846».sharpness_add_smul_one`: spectral characterization of Hessian
  sharpness $\lambda_1(\mathbf{H})$ and scalar-shift equivariance
  $\lambda_1(\mathbf{H} + \lambda \mathbf{I}) = \lambda_1(\mathbf{H}) + \lambda$.
- `Papers.«arxiv-2507.09846».sfGD_quadratic_secondOrder_recurrence`,
  `Papers.«arxiv-2507.09846».sfGDShiftedMode`,
  `Papers.«arxiv-2507.09846».sfGD_shiftedMode_secondOrder_recurrence`: exact second-order vector
  and shifted-eigenmode difference equations on symmetric quadratic objectives, together with
  limiting coefficient convergence and characteristic root factorization.
- `Papers.«arxiv-2507.09846».stability_sfgd_of_eigenpair`,
  `Papers.«arxiv-2507.09846».stability_sfgd`: exact non-asymptotic divergence of all three iterate
  streams $(\mathbf{x}_t, \mathbf{y}_t, \mathbf{z}_t)$ whenever
  $\lambda_1(\mathbf{H}) > \frac{2}{(1 - \beta)\gamma}$ and $\nabla f(\mathbf{x}_1)$ has a nonzero
  projection onto the top eigenspace.
- `Papers.«arxiv-2507.09846».counterexample_stability_sfgd_without_eigenmode_init`,
  `Papers.«arxiv-2507.09846».exists_intended_stability_sfgd_witness`: concrete $2 \times 2$ SPD
  counterexample without unstable-eigenspace initialization and non-diagonal SPD witness.

## Source correspondence

- `main.tex` lines 351–368 (`\label{sec:eos}`,
  `\label{prop:stability_sfgd}`): sharpness definition and `SF-GD` stability threshold.
- `appendix.tex` lines 228–291 (`\label{appendix:eos}`,
  `\label{eq:recur_sfgd_quad}`, `\label{eq:diff_tilde_x}`): quadratic second-order recurrence,
  shifted eigenmode $\tilde{x}_t$, limiting recurrence, and divergence proof.
-/

public section

namespace Papers.arxiv_2507_09846

open Matrix Filter Topology
open scoped InnerProductSpace Gradient

/-! ### Spectral Characterization of Sharpness -/

private theorem inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, H.toEuclideanLin v⟫_ℝ = ⟪H.toEuclideanLin u, v⟫_ℝ := by
  have hT_adj : (toEuclideanCLM (𝕜 := ℝ) H).adjoint = toEuclideanCLM (𝕜 := ℝ) H := by
    rw [Matrix.adjoint_toEuclideanCLM, (Matrix.isHermitian_iff_isSymm.mpr hH).eq]
  rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_left, hT_adj,
    Matrix.toEuclideanCLM_apply]

private theorem isGreatest_spectrum_eigenvalues₀_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    IsGreatest (spectrum ℝ H)
      ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  let i₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [hH'.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e i₀, hH'.eigenvalues_apply_equivOfCardEq i₀⟩, ?_⟩
  rintro μ ⟨j, rfl⟩
  have heq : hH'.eigenvalues j = hH'.eigenvalues₀ (e.symm j) := by
    simpa [e] using hH'.eigenvalues_apply_equivOfCardEq (e.symm j)
  rw [heq]
  exact hH'.eigenvalues₀_antitone (Fin.zero_le (e.symm j))

/-- For any symmetric matrix on a nonempty finite index type, `sharpness H` equals the top sorted
eigenvalue `eigenvalues₀ 0`. -/
theorem sharpness_eq_eigenvalues₀_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    sharpness H = (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [sharpness_def, (isGreatest_spectrum_eigenvalues₀_zero hH).csSup_eq]

/-- For any symmetric matrix on a nonempty finite index type, `sharpness H` is the greatest
element of the real spectrum of `H`. -/
theorem isGreatest_spectrum_sharpness {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    IsGreatest (spectrum ℝ H) (sharpness H) := by
  rw [sharpness_eq_eigenvalues₀_zero hH]
  exact isGreatest_spectrum_eigenvalues₀_zero hH

/-- Every symmetric matrix on a nonempty finite index type admits a unit eigenvector achieving
eigenvalue `sharpness H`. -/
theorem exists_unit_top_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    ∃ q : EuclideanSpace ℝ ι, ‖q‖ = 1 ∧ H.toEuclideanLin q = sharpness H • q := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  let i₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let j₀ : ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i₀
  refine ⟨hH'.eigenvectorBasis j₀, hH'.eigenvectorBasis.orthonormal.1 j₀, ?_⟩
  rw [hH'.toEuclideanLin_eigenvectorBasis j₀, sharpness_eq_eigenvalues₀_zero hH]
  change (hH'.eigenvalues j₀) • hH'.eigenvectorBasis j₀ =
    (hH'.eigenvalues₀ i₀) • hH'.eigenvectorBasis j₀
  rw [hH'.eigenvalues_apply_equivOfCardEq i₀]

/-- Any real eigenvalue of `H.toEuclideanLin` associated with a nonzero eigenvector belongs to
`spectrum ℝ H`. -/
theorem mem_spectrum_of_toEuclideanLin_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) {q : EuclideanSpace ℝ ι} {a : ℝ} (hq0 : q ≠ 0)
    (hq : H.toEuclideanLin q = a • q) :
    a ∈ spectrum ℝ H := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  have hex : ∃ j : ι, ⟪hH'.eigenvectorBasis j, q⟫_ℝ ≠ 0 := by
    by_contra! hall
    refine hq0 (hH'.eigenvectorBasis.repr.injective (PiLp.ext fun j ↦ ?_))
    rw [OrthonormalBasis.repr_apply_apply, hall j, map_zero, PiLp.zero_apply]
  obtain ⟨j, hj⟩ := hex
  have h1 : ⟪hH'.eigenvectorBasis j, H.toEuclideanLin q⟫_ℝ =
      a * ⟪hH'.eigenvectorBasis j, q⟫_ℝ := by
    rw [hq, real_inner_smul_right]
  have h2 : ⟪hH'.eigenvectorBasis j, H.toEuclideanLin q⟫_ℝ =
      hH'.eigenvalues j * ⟪hH'.eigenvectorBasis j, q⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hH, hH'.toEuclideanLin_eigenvectorBasis j,
      RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left]
  rw [mul_right_cancel₀ hj (h1.symm.trans h2), hH'.spectrum_real_eq_range_eigenvalues]
  exact ⟨j, rfl⟩

/-- Shifting a symmetric matrix by $\lambda \mathbf{I}$ shifts its sharpness by $+\lambda$. -/
theorem sharpness_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (lam : ℝ) :
    sharpness (H + lam • (1 : Matrix ι ι ℝ)) = sharpness H + lam := by
  have hH_shift : (H + lam • (1 : Matrix ι ι ℝ)).IsSymm := hH.add (Matrix.isSymm_one.smul lam)
  have hmem : ∀ μ : ℝ,
      μ ∈ spectrum ℝ (H + lam • (1 : Matrix ι ι ℝ)) ↔ μ - lam ∈ spectrum ℝ H := by
    intro μ
    rw [spectrum.mem_iff, spectrum.mem_iff]
    have halg : algebraMap ℝ (Matrix ι ι ℝ) μ - (H + lam • (1 : Matrix ι ι ℝ)) =
        algebraMap ℝ (Matrix ι ι ℝ) (μ - lam) - H := by
      rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      abel
    rw [halg]
  have hgreat := isGreatest_spectrum_sharpness hH
  refine (isGreatest_spectrum_sharpness hH_shift).unique ⟨?_, fun μ hμ ↦ ?_⟩
  · exact (hmem (sharpness H + lam)).mpr (by simpa using hgreat.1)
  · linarith [hgreat.2 ((hmem μ).mp hμ)]

/-! ### Quadratic Second-Order Recurrence and Shifted Eigenmode -/

/-- One-step base-iterate expansion
$\mathbf{z}_{t+1} = \mathbf{z}_t - \gamma(1 - \beta)\mathbf{H}\mathbf{z}_t
- \beta\gamma\mathbf{H}\mathbf{x}_t - \gamma\mathbf{g}$ of `SF-GD` on a symmetric quadratic
objective. -/
theorem sfGDZ_quadraticObjective_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (g : EuclideanSpace ℝ ι) (c₀ β γ : ℝ)
    (x₁ : EuclideanSpace ℝ ι) {t : ℕ} (ht : 1 ≤ t) :
    sfGDZ (quadraticObjective H g c₀) β γ x₁ (t + 1) =
      sfGDZ (quadraticObjective H g c₀) β γ x₁ t -
        (γ * (1 - β)) • H.toEuclideanLin (sfGDZ (quadraticObjective H g c₀) β γ x₁ t) -
        (β * γ) • H.toEuclideanLin (sfGDX (quadraticObjective H g c₀) β γ x₁ t) -
        γ • g := by
  rw [sfGDZ_succ _ β γ x₁ ht, gradient_quadraticObjective hH, sfGDY_apply, map_add, map_smul,
    map_smul]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Second-order linear recurrence governing the averaged iterates $\mathbf{x}_t$ of `SF-GD` on a
symmetric quadratic objective for all $t \ge 1$. -/
theorem sfGD_quadratic_secondOrder_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (g : EuclideanSpace ℝ ι) (c₀ β γ : ℝ)
    (x₁ : EuclideanSpace ℝ ι) {t : ℕ} (ht : 1 ≤ t) :
    sfGDX (quadraticObjective H g c₀) β γ x₁ (t + 1) =
      (1 + vanillaWeight (t + 1) / vanillaWeight t - vanillaWeight (t + 1)) •
          sfGDX (quadraticObjective H g c₀) β γ x₁ t -
        (γ * vanillaWeight (t + 1) * ((1 - β) / vanillaWeight t + β)) •
          H.toEuclideanLin (sfGDX (quadraticObjective H g c₀) β γ x₁ t) +
        (vanillaWeight (t + 1) - vanillaWeight (t + 1) / vanillaWeight t) •
          sfGDX (quadraticObjective H g c₀) β γ x₁ (t - 1) -
        (γ * (vanillaWeight (t + 1) - vanillaWeight (t + 1) / vanillaWeight t) * (1 - β)) •
          H.toEuclideanLin (sfGDX (quadraticObjective H g c₀) β γ x₁ (t - 1)) -
        (γ * vanillaWeight (t + 1)) • g := by
  have hct : vanillaWeight t ≠ 0 := (vanillaWeight_pos ht).ne'
  have hz_eq : sfGDZ (quadraticObjective H g c₀) β γ x₁ t =
      (1 / vanillaWeight t) • sfGDX (quadraticObjective H g c₀) β γ x₁ t -
        ((1 - vanillaWeight t) / vanillaWeight t) •
          sfGDX (quadraticObjective H g c₀) β γ x₁ (t - 1) := by
    have hrec := sfGDX_eq_recurrence (quadraticObjective H g c₀) β γ x₁ ht
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i) hrec
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hct]
    linarith
  rw [sfGDX_succ _ β γ x₁ ht, sfGDZ_quadraticObjective_succ hH g c₀ β γ x₁ ht, hz_eq,
    map_sub, map_smul, map_smul]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hct]
  ring

/-- Shifted eigenmode coordinate
$\tilde{x}(\mathbf{w}) = \langle \mathbf{q}, \mathbf{w} \rangle
+ a^{-1} \langle \mathbf{q}, \mathbf{g} \rangle$ along an eigenvector $\mathbf{q}$ with nonzero
eigenvalue $a$. -/
noncomputable def sfGDShiftedMode {ι : Type*} [Fintype ι] (q g : EuclideanSpace ℝ ι) (a : ℝ)
    (w : EuclideanSpace ℝ ι) : ℝ :=
  ⟪q, w⟫_ℝ + a⁻¹ * ⟪q, g⟫_ℝ

theorem sfGDShiftedMode_def {ι : Type*} [Fintype ι] (q g : EuclideanSpace ℝ ι) (a : ℝ) :
    sfGDShiftedMode q g a = fun w ↦ ⟪q, w⟫_ℝ + a⁻¹ * ⟪q, g⟫_ℝ := by
  rfl

@[simp]
theorem sfGDShiftedMode_apply {ι : Type*} [Fintype ι] (q g : EuclideanSpace ℝ ι) (a : ℝ)
    (w : EuclideanSpace ℝ ι) :
    sfGDShiftedMode q g a w = ⟪q, w⟫_ℝ + a⁻¹ * ⟪q, g⟫_ℝ := by
  rfl

/-- Divergence in absolute value of the shifted mode $\tilde{x}_t$ is equivalent to divergence of
$|\langle \mathbf{q}, \mathbf{w}_t \rangle|$. -/
theorem tendsto_abs_sfGDShiftedMode_atTop_iff {ι : Type*} [Fintype ι]
    (q g : EuclideanSpace ℝ ι) (a : ℝ) (w : ℕ → EuclideanSpace ℝ ι) :
    Tendsto (fun t ↦ |sfGDShiftedMode q g a (w t)|) atTop atTop ↔
      Tendsto (fun t ↦ |⟪q, w t⟫_ℝ|) atTop atTop := by
  let c : ℝ := a⁻¹ * ⟪q, g⟫_ℝ
  constructor <;> intro h <;>
    refine tendsto_atTop_mono (fun t ↦ ?_) (h.atTop_add (tendsto_const_nhds (x := -|c|)))
  · linarith [show |sfGDShiftedMode q g a (w t)| ≤ |⟪q, w t⟫_ℝ| + |c| from abs_add_le _ _]
  · have htri := abs_add_le (sfGDShiftedMode q g a (w t)) (-c)
    have heq : sfGDShiftedMode q g a (w t) + (-c) = ⟪q, w t⟫_ℝ := by
      rw [sfGDShiftedMode_apply]; ring
    rw [heq, abs_neg] at htri
    linarith

/-- Homogeneous linear time-varying second-order difference equation satisfied by the shifted
eigenmode $\tilde{x}_t$ of `SF-GD` along any eigenpair $(\mathbf{q}, a)$ with $a \neq 0$. -/
theorem sfGD_shiftedMode_secondOrder_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (g : EuclideanSpace ℝ ι) (c₀ β γ : ℝ)
    (x₁ q : EuclideanSpace ℝ ι) {a : ℝ} (hq : H.toEuclideanLin q = a • q) (ha : a ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) :
    sfGDShiftedMode q g a (sfGDX (quadraticObjective H g c₀) β γ x₁ (t + 1)) =
      (1 + vanillaWeight (t + 1) / vanillaWeight t - vanillaWeight (t + 1) -
          γ * vanillaWeight (t + 1) * ((1 - β) / vanillaWeight t + β) * a) *
        sfGDShiftedMode q g a (sfGDX (quadraticObjective H g c₀) β γ x₁ t) +
      (vanillaWeight (t + 1) - vanillaWeight (t + 1) / vanillaWeight t) *
        (1 - γ * (1 - β) * a) *
        sfGDShiftedMode q g a (sfGDX (quadraticObjective H g c₀) β γ x₁ (t - 1)) := by
  have hct : vanillaWeight t ≠ 0 := (vanillaWeight_pos ht).ne'
  have hqH : ∀ w : EuclideanSpace ℝ ι, ⟪q, H.toEuclideanLin w⟫_ℝ = a * ⟪q, w⟫_ℝ := fun w ↦ by
    rw [inner_toEuclideanLin_symm hH, hq, real_inner_smul_left]
  rw [sfGDShiftedMode_apply, sfGD_quadratic_secondOrder_recurrence hH g c₀ β γ x₁ ht]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hqH, sfGDShiftedMode_apply]
  field_simp [ha, hct]
  ring

/-- As $t \to \infty$, the first coefficient of the shifted-eigenmode recurrence converges to
$2 - a(1 - \beta)\gamma$. -/
theorem tendsto_sfGD_shiftedMode_coeff_first (a β γ : ℝ) :
    Tendsto
      (fun t : ℕ ↦ 1 + vanillaWeight (t + 1) / vanillaWeight t - vanillaWeight (t + 1) -
        γ * vanillaWeight (t + 1) * ((1 - β) / vanillaWeight t + β) * a)
      atTop (𝓝 (2 - a * (1 - β) * γ)) := by
  have hlim : Tendsto
      (fun t : ℕ ↦ (2 - a * (1 - β) * γ) -
        (2 + (2 * β - 1) * a * γ) * (1 / ((t : ℝ) + 1)))
      atTop (𝓝 ((2 - a * (1 - β) * γ) - (2 + (2 * β - 1) * a * γ) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  rw [vanillaWeight_def, vanillaWeight_def]
  push_cast
  field_simp [ht0, ht1]
  ring

/-- As $t \to \infty$, the second coefficient of the shifted-eigenmode recurrence converges to
$a(1 - \beta)\gamma - 1$. -/
theorem tendsto_sfGD_shiftedMode_coeff_second (a β γ : ℝ) :
    Tendsto
      (fun t : ℕ ↦ (vanillaWeight (t + 1) - vanillaWeight (t + 1) / vanillaWeight t) *
        (1 - γ * (1 - β) * a))
      atTop (𝓝 (a * (1 - β) * γ - 1)) := by
  have hlim : Tendsto
      (fun t : ℕ ↦ (a * (1 - β) * γ - 1) +
        2 * (1 - γ * (1 - β) * a) * (1 / ((t : ℝ) + 1)))
      atTop (𝓝 ((a * (1 - β) * γ - 1) + 2 * (1 - γ * (1 - β) * a) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  rw [vanillaWeight_def, vanillaWeight_def]
  push_cast
  field_simp [ht0, ht1]
  ring

/-- Exact factorization of the limiting characteristic polynomial
$\mu^2 - (2 - r)\mu - (r - 1) = (\mu - 1)(\mu - (1 - r))$ for $r = a(1 - \beta)\gamma$. -/
theorem sfGD_limiting_charpoly_factor (r μ : ℝ) :
    μ ^ 2 - (2 - r) * μ - (r - 1) = (μ - 1) * (μ - (1 - r)) := by
  ring

/-- Whenever $2 < r$, the unstable root $1 - r$ of the limiting recurrence satisfies
$|1 - r| = r - 1$ and $1 < |1 - r|$. -/
theorem sfGD_limiting_unstable_root_gt_one {r : ℝ} (hr : 2 < r) :
    |1 - r| = r - 1 ∧ 1 < |1 - r| := by
  rw [abs_of_neg (by linarith : 1 - r < 0)]
  exact ⟨by ring, by linarith⟩

/-! ### Non-Asymptotic Exponential Divergence of SF-GD -/

private theorem bernoulli_one_add_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_sq : 0 ≤ (m : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg δ)
    push_cast
    calc 1 + ((m : ℝ) + 1) * δ
        ≤ 1 + ((m : ℝ) + 1) * δ + (m : ℝ) * δ ^ 2 := by linarith
      _ = (1 + (m : ℝ) * δ) * (1 + δ) := by ring
      _ ≤ (1 + δ) ^ m * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + δ) ^ (m + 1) := (pow_succ _ _).symm

private theorem quadratic_binomial_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hbern := bernoulli_one_add_le_pow hδ m
    push_cast
    calc ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2 * δ ^ 2
        = (m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2 + δ * ((m : ℝ) * δ) := by ring
      _ ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2 + δ * (1 + (m : ℝ) * δ) := by linarith
      _ ≤ (1 + δ) ^ m + δ * (1 + δ) ^ m := by gcongr
      _ = (1 + δ) ^ (m + 1) := by rw [pow_succ]; ring

private theorem tendsto_pow_sub_two_div_natCast_atTop {r : ℝ} (hr : 2 < r) :
    Tendsto (fun t : ℕ ↦ (r - 1) ^ (t - 2) / (t : ℝ)) atTop atTop := by
  let δ : ℝ := r - 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlin : Tendsto (fun t : ℕ ↦ (δ ^ 2 / 8) * (t : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 6] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht6 : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hq := quadratic_binomial_le_pow hδ.le (t - 2)
  rw [show 1 + δ = r - 1 by dsimp [δ]; ring, Nat.cast_sub (by omega : 2 ≤ t)] at hq
  have ht_quad : (t : ℝ) * (t : ℝ) / 8 ≤ ((t : ℝ) - 2) * ((t : ℝ) - 2 - 1) / 2 := by nlinarith
  rw [le_div_iff₀ ht_pos]
  calc (δ ^ 2 / 8) * (t : ℝ) * (t : ℝ)
      = ((t : ℝ) * (t : ℝ) / 8) * δ ^ 2 := by ring
    _ ≤ (((t : ℝ) - 2) * ((t : ℝ) - 2 - 1) / 2) * δ ^ 2 :=
        mul_le_mul_of_nonneg_right ht_quad (sq_nonneg δ)
    _ ≤ (r - 1) ^ (t - 2) := hq

private theorem tendsto_norm_atTop_of_abs_sfGDShiftedMode {ι : Type*} [Fintype ι]
    {q : EuclideanSpace ℝ ι} (hq0 : q ≠ 0) (g : EuclideanSpace ℝ ι) (a : ℝ)
    (w : ℕ → EuclideanSpace ℝ ι)
    (hdiv : Tendsto (fun t ↦ |sfGDShiftedMode q g a (w t)|) atTop atTop) :
    Tendsto (fun t ↦ ‖w t‖) atTop atTop := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hinner := (tendsto_abs_sfGDShiftedMode_atTop_iff q g a w).mp hdiv
  refine tendsto_atTop_mono (fun t ↦ ?_)
    (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hq_pos) hinner)
  exact (inv_mul_le_iff₀ hq_pos).mpr (abs_real_inner_le_norm q (w t))

/-- If $\mathbf{H}\mathbf{q} = a\mathbf{q}$ with $a > \frac{2}{(1 - \beta)\gamma}$ and
$\langle \mathbf{q}, \nabla f(\mathbf{x}_1) \rangle \neq 0$, then all three `SF-GD` iterate
sequences $(\mathbf{x}_t, \mathbf{y}_t, \mathbf{z}_t)$ diverge in Euclidean norm. -/
theorem stability_sfgd_of_eigenpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (g : EuclideanSpace ℝ ι) (c₀ : ℝ)
    {β γ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hγ : 0 < γ)
    {x₁ q : EuclideanSpace ℝ ι} {a : ℝ}
    (hq : H.toEuclideanLin q = a • q)
    (ha : 2 / ((1 - β) * γ) < a)
    (hinit : ⟪q, ∇ (quadraticObjective H g c₀) x₁⟫_ℝ ≠ 0) :
    Tendsto (fun t ↦ ‖sfGDX (quadraticObjective H g c₀) β γ x₁ t‖) atTop atTop ∧
      Tendsto (fun t ↦ ‖sfGDY (quadraticObjective H g c₀) β γ x₁ t‖) atTop atTop ∧
      Tendsto (fun t ↦ ‖sfGDZ (quadraticObjective H g c₀) β γ x₁ t‖) atTop atTop := by
  let f := quadraticObjective H g c₀
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1βγ : 0 < (1 - β) * γ := mul_pos h1β hγ
  let r : ℝ := a * (1 - β) * γ
  have hr : 2 < r := by dsimp [r]; linarith [(div_lt_iff₀ h1βγ).mp ha]
  have ha_pos : 0 < a := lt_trans (div_pos two_pos h1βγ) ha
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hq0 : q ≠ 0 := fun h0 ↦ hinit (by simp [h0])
  have hqH : ∀ w : EuclideanSpace ℝ ι, ⟪q, H.toEuclideanLin w⟫_ℝ = a * ⟪q, w⟫_ℝ := fun w ↦ by
    rw [inner_toEuclideanLin_symm hH, hq, real_inner_smul_left]
  let xTil : ℕ → ℝ := fun t ↦ sfGDShiftedMode q g a (sfGDX f β γ x₁ t)
  let yTil : ℕ → ℝ := fun t ↦ sfGDShiftedMode q g a (sfGDY f β γ x₁ t)
  let zTil : ℕ → ℝ := fun t ↦ sfGDShiftedMode q g a (sfGDZ f β γ x₁ t)
  have hx1_ne : xTil 1 ≠ 0 := by
    intro hx0
    apply hinit
    have hprod : a * xTil 1 = ⟪q, ∇ f x₁⟫_ℝ := by
      dsimp [xTil, f]
      rw [sfGDX_one, sfGDShiftedMode_apply, gradient_quadraticObjective hH, inner_add_right, hqH]
      field_simp [ha_ne]
    rw [hx0, mul_zero] at hprod
    exact hprod.symm
  have hx1_abs : 0 < |xTil 1| := abs_pos.mpr hx1_ne
  have hy_eq : ∀ t, yTil t = (1 - β) * zTil t + β * xTil t := fun t ↦ by
    dsimp [yTil, zTil, xTil]
    rw [sfGDY_apply, sfGDShiftedMode_apply, sfGDShiftedMode_apply, sfGDShiftedMode_apply,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hz_step : ∀ {t : ℕ}, 1 ≤ t → zTil (t + 1) = (1 - r) * zTil t - γ * a * β * xTil t := by
    intro t ht
    dsimp [zTil, xTil, r, f]
    rw [sfGDZ_quadraticObjective_succ hH g c₀ β γ x₁ ht, sfGDShiftedMode_apply,
      sfGDShiftedMode_apply, sfGDShiftedMode_apply]
    simp only [inner_sub_right, real_inner_smul_right, hqH]
    field_simp [ha_ne]
    ring
  have hx_step : ∀ {t : ℕ}, 1 ≤ t →
      ((t + 1 : ℕ) : ℝ) * xTil (t + 1) = (t : ℝ) * xTil t + zTil (t + 1) := by
    intro t ht
    have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp [xTil, zTil]
    rw [sfGDX_succ f β γ x₁ ht, vanillaWeight_def, sfGDShiftedMode_apply, sfGDShiftedMode_apply,
      sfGDShiftedMode_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    push_cast
    field_simp [ht1]
    ring
  let s : ℝ := if 0 < xTil 1 then 1 else -1
  have hs_sq : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_x1 : s * xTil 1 = |xTil 1| := by
    dsimp [s]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hx1_ne)]
  let A : ℕ → ℝ := fun t ↦ s * (-1 : ℝ) ^ (t - 1) * zTil t
  let B : ℕ → ℝ := fun t ↦ s * (-1 : ℝ) ^ (t - 1) * (t : ℝ) * xTil t
  have hpow : ∀ {t : ℕ}, 1 ≤ t → (-1 : ℝ) ^ t = -((-1 : ℝ) ^ (t - 1)) := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp [pow_succ]
  have hA_step : ∀ {t : ℕ}, 1 ≤ t →
      A (t + 1) = (r - 1) * A t + (γ * a * β / (t : ℝ)) * B t := by
    intro t ht
    have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    dsimp [A, B]
    rw [hpow ht, hz_step ht]
    field_simp [ht0]
    ring
  have hB_step : ∀ {t : ℕ}, 1 ≤ t → B (t + 1) = A (t + 1) - B t := by
    intro t ht
    calc B (t + 1)
        = s * (-1 : ℝ) ^ t * (((t + 1 : ℕ) : ℝ) * xTil (t + 1)) := by dsimp [B]; ring
      _ = s * (-((-1 : ℝ) ^ (t - 1))) * ((t : ℝ) * xTil t + zTil (t + 1)) := by
          rw [hpow ht, hx_step ht]
      _ = A (t + 1) - B t := by dsimp [A, B]; rw [hpow ht]; ring
  have hcone : ∀ {t : ℕ}, 1 ≤ t →
      0 < B t ∧ B t ≤ A t ∧ (r - 1) ^ (t - 1) * |xTil 1| ≤ A t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have hz1 : zTil 1 = xTil 1 := by dsimp [zTil, xTil]; rw [sfGDZ_one, sfGDX_one]
      have hA1 : A 1 = |xTil 1| := by dsimp [A]; rw [pow_zero, mul_one, hz1, hs_x1]
      have hB1 : B 1 = |xTil 1| := by
        dsimp [B]; rw [pow_zero, Nat.cast_one, mul_one, mul_one, hs_x1]
      rw [hA1, hB1, pow_zero, one_mul]
      exact ⟨hx1_abs, le_rfl, le_rfl⟩
    | succ k hk ih =>
      obtain ⟨hBk_pos, hBk_le, hAk_lb⟩ := ih
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hnonneg : 0 ≤ (γ * a * β / (k : ℝ)) * B k := by positivity
      have hA_ge : (r - 1) * A k ≤ A (k + 1) := by rw [hA_step hk]; linarith
      have hA_pow : (r - 1) ^ k * |xTil 1| ≤ A (k + 1) := by
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        conv_lhs => rw [hk_eq, pow_succ]
        calc (r - 1) ^ (k - 1) * (r - 1) * |xTil 1|
            = (r - 1) * ((r - 1) ^ (k - 1) * |xTil 1|) := by ring
          _ ≤ (r - 1) * A k := mul_le_mul_of_nonneg_left hAk_lb (by linarith)
          _ ≤ A (k + 1) := hA_ge
      have hAk_pos : 0 < A k := lt_of_lt_of_le hBk_pos hBk_le
      exact ⟨by rw [hB_step hk]; nlinarith, by rw [hB_step hk]; linarith, hA_pow⟩
  have hsign_abs : ∀ n : ℕ, |s * (-1 : ℝ) ^ n| = 1 := fun n ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hs_abs : |s| * |s| = 1 := by rw [← abs_mul, hs_sq, abs_one]
    nlinarith [abs_nonneg s]
  have hAt_abs : ∀ {t : ℕ}, 1 ≤ t → A t = |zTil t| := by
    intro t ht
    obtain ⟨hBt_pos, hBt_le, _⟩ := hcone ht
    rw [← abs_of_nonneg (lt_of_lt_of_le hBt_pos hBt_le).le, abs_mul, hsign_abs, one_mul]
  have hz_div : Tendsto (fun t ↦ |zTil t|) atTop atTop := by
    have hp : Tendsto (fun t : ℕ ↦ (r - 1) ^ (t - 1) * |xTil 1|) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hx1_abs
        ((tendsto_pow_atTop_atTop_of_one_lt (by linarith)).comp (tendsto_sub_atTop_nat 1))
    refine tendsto_atTop_mono' atTop ?_ hp
    filter_upwards [eventually_ge_atTop 1] with t ht
    linarith [(hcone ht).2.2, hAt_abs ht]
  have hy_div : Tendsto (fun t ↦ |yTil t|) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Filter.Tendsto.const_mul_atTop h1β hz_div)
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨hBt_pos, _, _⟩ := hcone ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hsy : s * (-1 : ℝ) ^ (t - 1) * yTil t =
        (1 - β) * A t + (β / (t : ℝ)) * B t := by
      rw [hy_eq t]; dsimp [A, B]; field_simp [ht_pos.ne']
    rw [hAt_abs ht] at hsy
    have hnonneg : 0 ≤ (β / (t : ℝ)) * B t := by positivity
    have hub : s * (-1 : ℝ) ^ (t - 1) * yTil t ≤ |yTil t| := by
      calc s * (-1 : ℝ) ^ (t - 1) * yTil t
          ≤ |s * (-1 : ℝ) ^ (t - 1) * yTil t| := le_abs_self _
        _ = |yTil t| := by rw [abs_mul, hsign_abs, one_mul]
    linarith
  have hx_div : Tendsto (fun t ↦ |xTil t|) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Filter.Tendsto.const_mul_atTop (mul_pos (by linarith : (0 : ℝ) < r - 2) hx1_abs)
        (tendsto_pow_sub_two_div_natCast_atTop hr))
    filter_upwards [eventually_ge_atTop 2] with t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    obtain ⟨hBk_pos, hBk_le, hAk_lb⟩ := hcone hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hnonneg : 0 ≤ (γ * a * β / (k : ℝ)) * B k := by positivity
    have hA_ge : (r - 1) * A k ≤ A (k + 1) := by rw [hA_step hk]; linarith
    have hB_ge : (r - 2) * ((r - 1) ^ (k - 1) * |xTil 1|) ≤ B (k + 1) := by
      rw [hB_step hk]
      calc (r - 2) * ((r - 1) ^ (k - 1) * |xTil 1|)
          ≤ (r - 2) * A k := mul_le_mul_of_nonneg_left hAk_lb (by linarith)
        _ = (r - 1) * A k - A k := by ring
        _ ≤ A (k + 1) - B k := by linarith
    have hBk1_abs : B (k + 1) = ((k + 1 : ℕ) : ℝ) * |xTil (k + 1)| := by
      rw [← abs_of_nonneg (hcone (by omega : 1 ≤ k + 1)).1.le]
      dsimp [B]
      rw [mul_assoc, abs_mul, hsign_abs, one_mul, abs_mul, abs_of_pos hk1_pos]
    rw [show k + 1 - 2 = k - 1 by omega, mul_div_assoc', div_le_iff₀ hk1_pos,
      mul_comm |xTil (k + 1)|]
    linarith
  exact ⟨tendsto_norm_atTop_of_abs_sfGDShiftedMode hq0 g a _ hx_div,
    tendsto_norm_atTop_of_abs_sfGDShiftedMode hq0 g a _ hy_div,
    tendsto_norm_atTop_of_abs_sfGDShiftedMode hq0 g a _ hz_div⟩

/-- Stability threshold of `SF-GD` on symmetric quadratic objectives: whenever
$\lambda_1(\mathbf{H}) > \frac{2}{(1 - \beta)\gamma}$ and $\nabla f(\mathbf{x}_1)$ has a nonzero
projection onto the top eigenspace of $\mathbf{H}$, all three iterate sequences
$(\mathbf{x}_t, \mathbf{y}_t, \mathbf{z}_t)$ diverge to $+\infty$ in Euclidean norm. -/
theorem stability_sfgd {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (g : EuclideanSpace ℝ ι) (c₀ : ℝ)
    {β γ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hγ : 0 < γ)
    {x₁ : EuclideanSpace ℝ ι}
    (hsharp : 2 / ((1 - β) * γ) < sharpness H)
    (hinit : ∃ q : EuclideanSpace ℝ ι,
      H.toEuclideanLin q = sharpness H • q ∧
        ⟪q, ∇ (quadraticObjective H g c₀) x₁⟫_ℝ ≠ 0) :
    Tendsto (fun t ↦ ‖sfGDX (quadraticObjective H g c₀) β γ x₁ t‖) atTop atTop ∧
      Tendsto (fun t ↦ ‖sfGDY (quadraticObjective H g c₀) β γ x₁ t‖) atTop atTop ∧
      Tendsto (fun t ↦ ‖sfGDZ (quadraticObjective H g c₀) β γ x₁ t‖) atTop atTop := by
  rw [sharpness_eq_eigenvalues₀_zero hH] at hsharp hinit
  obtain ⟨q, hq, hq_init⟩ := hinit
  exact stability_sfgd_of_eigenpair hH g c₀ hβ₀ hβ₁ hγ hq hsharp hq_init

/-! ### Missing-Hypothesis Counterexample and Intended-Domain Witness -/

/-- Concrete $2 \times 2$ SPD quadratic instance showing that without nonzero projection of
$\nabla f(\mathbf{x}_1)$ onto an unstable eigenspace, `SF-GD` can satisfy
$\lambda_1(\mathbf{H}) > \frac{2}{(1 - \beta)\gamma}$ and $\nabla f(\mathbf{x}_1) \neq 0$ while
all three iterate sequences remain uniformly bounded in the closed unit ball. -/
theorem counterexample_stability_sfgd_without_eigenmode_init :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, 1]
    let g : EuclideanSpace ℝ (Fin 2) := 0
    let c₀ : ℝ := 0
    let β : ℝ := 1 / 2
    let γ : ℝ := 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    H.PosDef ∧ H.IsSymm ∧ 0 ≤ β ∧ β < 1 ∧ 0 < γ ∧
      2 / ((1 - β) * γ) < sharpness H ∧
      ∇ (quadraticObjective H g c₀) x₁ ≠ 0 ∧
      (∀ t, 1 ≤ t →
        ‖sfGDX (quadraticObjective H g c₀) β γ x₁ t‖ ≤ 1 ∧
          ‖sfGDY (quadraticObjective H g c₀) β γ x₁ t‖ ≤ 1 ∧
          ‖sfGDZ (quadraticObjective H g c₀) β γ x₁ t‖ ≤ 1) ∧
      ¬ Tendsto (fun t ↦ ‖sfGDX (quadraticObjective H g c₀) β γ x₁ t‖) atTop atTop := by
  dsimp only
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, 1]
  let g : EuclideanSpace ℝ (Fin 2) := 0
  let c₀ : ℝ := 0
  let β : ℝ := 1 / 2
  let γ : ℝ := 1
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hSymm : H.IsSymm := Matrix.isSymm_diagonal _
  have hPos : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
    intro v hv
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! hall
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hall])
    have hexp : star v ⬝ᵥ (H *ᵥ v) = 5 * v 0 ^ 2 + v 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, H, diagonal_apply]
      norm_num; ring
    rw [hexp]
    rcases hv_ne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  have hHw0 : ∀ w : EuclideanSpace ℝ (Fin 2), (H.toEuclideanLin w) 0 = 5 * w 0 := fun w ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    simp [H]
  have hHw1 : ∀ w : EuclideanSpace ℝ (Fin 2), (H.toEuclideanLin w) 1 = w 1 := fun w ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    simp [H]
  have hsharp : 2 / ((1 - β) * γ) < sharpness H := by
    have h5mem : (5 : ℝ) ∈ spectrum ℝ H := by rw [spectrum_diagonal]; exact ⟨0, rfl⟩
    have h5le : (5 : ℝ) ≤ sharpness H := (isGreatest_spectrum_sharpness hSymm).2 h5mem
    norm_num [β, γ]; linarith
  have hgrad_ne : ∇ (quadraticObjective H g c₀) x₁ ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    rw [gradient_quadraticObjective hSymm, PiLp.add_apply, hHw1] at h1
    norm_num [x₁, g] at h1
  let f := quadraticObjective H g c₀
  have hcoord : ∀ {t : ℕ}, 1 ≤ t →
      sfGDX f β γ x₁ t 0 = 0 ∧ sfGDZ f β γ x₁ t 0 = 0 ∧
        |sfGDX f β γ x₁ t 1| ≤ 1 ∧ |sfGDZ f β γ x₁ t 1| ≤ 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => simp [x₁]
    | succ k hk ih =>
      obtain ⟨hx0, hz0, hx1_le, hz1_le⟩ := ih
      have hy0 : sfGDY f β γ x₁ k 0 = 0 := by rw [sfGDY_apply]; simp [hx0, hz0]
      have hz_next0 : sfGDZ f β γ x₁ (k + 1) 0 = 0 := by
        rw [sfGDZ_succ f β γ x₁ hk, gradient_quadraticObjective hSymm]
        simp [PiLp.sub_apply, hHw0, hy0, hz0, g]
      have hz_next1 : |sfGDZ f β γ x₁ (k + 1) 1| ≤ 1 := by
        have heq : sfGDZ f β γ x₁ (k + 1) 1 =
            (1 / 2 : ℝ) * sfGDZ f β γ x₁ k 1 - (1 / 2 : ℝ) * sfGDX f β γ x₁ k 1 := by
          rw [sfGDZ_succ f β γ x₁ hk, gradient_quadraticObjective hSymm, sfGDY_apply]
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hHw1, β, γ, g,
            PiLp.zero_apply]
          ring
        rw [heq]
        calc |(1 / 2 : ℝ) * sfGDZ f β γ x₁ k 1 - (1 / 2 : ℝ) * sfGDX f β γ x₁ k 1|
            ≤ |(1 / 2 : ℝ) * sfGDZ f β γ x₁ k 1| + |(1 / 2 : ℝ) * sfGDX f β γ x₁ k 1| :=
              abs_sub _ _
          _ = (1 / 2 : ℝ) * |sfGDZ f β γ x₁ k 1| + (1 / 2 : ℝ) * |sfGDX f β γ x₁ k 1| := by
              rw [abs_mul, abs_mul]; norm_num
          _ ≤ 1 := by linarith
      have hx_next0 : sfGDX f β γ x₁ (k + 1) 0 = 0 := by
        rw [sfGDX_succ f β γ x₁ hk]; simp [hx0, hz_next0]
      have hc_nn : 0 ≤ vanillaWeight (k + 1) := vanillaWeight_nonneg (k + 1)
      have hc_sub_nn : 0 ≤ 1 - vanillaWeight (k + 1) := one_sub_vanillaWeight_nonneg (k + 1)
      have hx_next1 : |sfGDX f β γ x₁ (k + 1) 1| ≤ 1 := by
        rw [sfGDX_succ f β γ x₁ hk]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |(1 - vanillaWeight (k + 1)) * sfGDX f β γ x₁ k 1 +
                vanillaWeight (k + 1) * sfGDZ f β γ x₁ (k + 1) 1|
            ≤ |(1 - vanillaWeight (k + 1)) * sfGDX f β γ x₁ k 1| +
                |vanillaWeight (k + 1) * sfGDZ f β γ x₁ (k + 1) 1| := abs_add_le _ _
          _ = (1 - vanillaWeight (k + 1)) * |sfGDX f β γ x₁ k 1| +
                vanillaWeight (k + 1) * |sfGDZ f β γ x₁ (k + 1) 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hc_sub_nn, abs_of_nonneg hc_nn]
          _ ≤ (1 - vanillaWeight (k + 1)) * 1 + vanillaWeight (k + 1) * 1 := by gcongr
          _ = 1 := by ring
      exact ⟨hx_next0, hz_next0, hx_next1, hz_next1⟩
  have hnorm_le : ∀ w : EuclideanSpace ℝ (Fin 2), w 0 = 0 → |w 1| ≤ 1 → ‖w‖ ≤ 1 := by
    intro w hw0 hw1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hw0]
    simp only [Real.norm_eq_abs, abs_zero, sq_abs]
    exact (Real.sqrt_le_sqrt (by nlinarith [abs_le.mp hw1])).trans_eq Real.sqrt_one
  have hbdd : ∀ t, 1 ≤ t →
      ‖sfGDX f β γ x₁ t‖ ≤ 1 ∧ ‖sfGDY f β γ x₁ t‖ ≤ 1 ∧ ‖sfGDZ f β γ x₁ t‖ ≤ 1 := by
    intro t ht
    obtain ⟨hx0, hz0, hx1_le, hz1_le⟩ := hcoord ht
    have hnx : ‖sfGDX f β γ x₁ t‖ ≤ 1 := hnorm_le _ hx0 hx1_le
    have hnz : ‖sfGDZ f β γ x₁ t‖ ≤ 1 := hnorm_le _ hz0 hz1_le
    refine ⟨hnx, ?_, hnz⟩
    rw [sfGDY_apply]
    calc ‖(1 - β) • sfGDZ f β γ x₁ t + β • sfGDX f β γ x₁ t‖
        ≤ ‖(1 - β) • sfGDZ f β γ x₁ t‖ + ‖β • sfGDX f β γ x₁ t‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖sfGDZ f β γ x₁ t‖ + (1 / 2 : ℝ) * ‖sfGDX f β γ x₁ t‖ := by
          rw [norm_smul, norm_smul]; norm_num [β]
      _ ≤ 1 := by linarith
  have hnot_div : ¬ Tendsto (fun t ↦ ‖sfGDX f β γ x₁ t‖) atTop atTop := fun hdiv ↦ by
    obtain ⟨t, ht2, ht1⟩ :=
      ((hdiv.eventually_ge_atTop 2).and (eventually_ge_atTop 1)).exists
    linarith [(hbdd t ht1).1]
  exact ⟨hPos, hSymm, by norm_num [β], by norm_num [β], by norm_num [γ], hsharp, hgrad_ne, hbdd,
    hnot_div⟩

/-- Concrete $2 \times 2$ non-diagonal SPD quadratic witness satisfying all hypotheses of
`stability_sfgd` simultaneously. -/
theorem exists_intended_stability_sfgd_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)) (c₀ β γ : ℝ)
      (x₁ : EuclideanSpace ℝ (Fin 2)),
      H.PosDef ∧ ¬ H.IsDiag ∧ H.IsSymm ∧ g ≠ 0 ∧ 0 ≤ β ∧ β < 1 ∧ 0 < γ ∧
        2 / ((1 - β) * γ) < sharpness H ∧
        (∃ q : EuclideanSpace ℝ (Fin 2),
          H.toEuclideanLin q = sharpness H • q ∧
            ⟪q, ∇ (quadraticObjective H g c₀) x₁⟫_ℝ ≠ 0) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 5 else if i = 1 ∧ j = 1 then 3 else 1
  let g : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let c₀ : ℝ := 1
  let β : ℝ := 1 / 2
  let γ : ℝ := 1
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1 + Real.sqrt 2, 1]
  have hSymm : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [H]
  have hPos : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
    intro v hv
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! hall
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hall])
    have hexpand : star v ⬝ᵥ (H *ᵥ v) = 4 * v 0 ^ 2 + (v 0 + v 1) ^ 2 + 2 * v 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, H, Matrix.of_apply]
      norm_num; ring
    rw [hexpand]
    rcases hv_ne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hNotDiag : ¬ H.IsDiag := fun hdiag ↦ by
    have h01 : H 0 1 = 0 := hdiag (by decide)
    norm_num [H] at h01
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hq0 : q ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    norm_num [q] at h1
  have hHq : H.toEuclideanLin q = (4 + Real.sqrt 2) • q := by
    ext i
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, H, q, Matrix.of_apply] <;> norm_num
    · linear_combination -hsqrt2_sq
    · ring
  have hsharp_eq : sharpness H = 4 + Real.sqrt 2 := by
    have hle : 4 + Real.sqrt 2 ≤ sharpness H :=
      (isGreatest_spectrum_sharpness hSymm).2
        (mem_spectrum_of_toEuclideanLin_eq_smul hSymm hq0 hHq)
    obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_top_eigenvector hSymm
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hu_rayleigh : ⟪u, H.toEuclideanLin u⟫_ℝ = sharpness H := by
      rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; norm_num
    have hu_expand : ⟪u, H.toEuclideanLin u⟫_ℝ =
        5 * u 0 ^ 2 + 2 * u 0 * u 1 + 3 * u 1 ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_two, star_trivial, ← Matrix.toEuclideanCLM_apply,
        Matrix.toEuclideanCLM_apply_apply, H, Matrix.of_apply]
      norm_num; ring
    have hdiff : (4 + Real.sqrt 2) * (u 0 ^ 2 + u 1 ^ 2) -
        (5 * u 0 ^ 2 + 2 * u 0 * u 1 + 3 * u 1 ^ 2) =
        (Real.sqrt 2 - 1) * (u 0 - (1 + Real.sqrt 2) * u 1) ^ 2 := by
      linear_combination (2 * u 0 * u 1 - (Real.sqrt 2 + 1) * u 1 ^ 2) * hsqrt2_sq
    rw [hu_sq, mul_one, ← hu_expand, hu_rayleigh] at hdiff
    have hsqrt2_gt_one : 1 < Real.sqrt 2 := by nlinarith [hsqrt2_sq, hsqrt2_pos]
    have hge_zero : 0 ≤ (Real.sqrt 2 - 1) * (u 0 - (1 + Real.sqrt 2) * u 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    norm_num [g] at h1
  have hinit_q : ⟪q, ∇ (quadraticObjective H g c₀) x₁⟫_ℝ ≠ 0 := by
    have hval : ⟪q, ∇ (quadraticObjective H g c₀) x₁⟫_ℝ = 11 + 7 * Real.sqrt 2 := by
      rw [gradient_quadraticObjective hSymm, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_two, star_trivial, PiLp.add_apply,
        ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, H, q, x₁, g,
        Matrix.of_apply]
      norm_num
      ring
    rw [hval]
    linarith [hsqrt2_pos]
  refine ⟨H, g, c₀, β, γ, x₁, hPos, hNotDiag, hSymm, hg_ne, by norm_num [β], by norm_num [β],
    by norm_num [γ], ?_, ⟨q, hsharp_eq ▸ hHq, hinit_q⟩⟩
  rw [hsharp_eq]
  have hlt : 2 / ((1 - β) * γ) < 4 + Real.sqrt 2 := by
    dsimp [β, γ]
    linarith [hsqrt2_pos]
  exact hlt

end Papers.arxiv_2507_09846
