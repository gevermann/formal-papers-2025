module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Walsken, Matthias Ehrhardt, Pavel
   Petrov, "A Spectral Split-Step Padé Method for Guided Wave Propagation", arXiv:2511.03343
   (v1), https://arxiv.org/abs/2511.03343. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03343.ClaerboutPade
public import Papers.arxiv_2511_03343.SSSPAlgorithm
public import Papers.arxiv_2511_03343.SoundSpeedProfiles
public import Papers.arxiv_2511_03343.SpectralDiscrete
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Continuous and Discrete Realizations, Noncommutativity, and Witnesses for SSSP

Continuous $L^2(0, H)$ and discrete DST-I grid realizations of the spectral split-step Padé (SSSP)
marching algorithm, uniform resolvent stability bounds, convergence as the Neumann cutoff
$M \to \infty$, noncommutativity of the isovelocity resolvent and potential multiplication
operators, and concrete Claerbout `[1/1]` and deep-water Munk-channel non-vacuity witnesses
(`paper.tex`, Section `\label{S3}` line 304, Subsection 3.1, and
Subsections 4.1–4.3). All proofs use only standard Lean axioms.

## Main declarations

* **Continuous $L^2(0, H)$ realization and convergence**:
  - `Papers.«arxiv-2511.03343».mulPotentialLp`, `Papers.«arxiv-2511.03343».mulPotentialLp_def`,
    `Papers.«arxiv-2511.03343».norm_mulPotentialLp_le`,
    `Papers.«arxiv-2511.03343».norm_mulPotentialLp`,
    `Papers.«arxiv-2511.03343».norm_dirichletHelmholtzInv_le_of_re_nonpos`,
    `Papers.«arxiv-2511.03343».norm_dirichletHelmholtzInv_le_of_im_ne_zero`,
    `Papers.«arxiv-2511.03343».tendsto_ssspMarch_dirichletLp`.
* **Continuous $L^2(0, 1)$ witness and continuous/discrete noncommutativity**:
  - `Papers.«arxiv-2511.03343».memLp_cosPi_top`, `Papers.«arxiv-2511.03343».cosPotentialLp`,
    `Papers.«arxiv-2511.03343».cosPotentialLp_def`,
    `Papers.«arxiv-2511.03343».norm_cosPotentialLp_le_one`,
    `Papers.«arxiv-2511.03343».mulPotentialLp_cosPotentialLp_basis_zero`,
    `Papers.«arxiv-2511.03343».cosPotentialLp_ne_zero`,
    `Papers.«arxiv-2511.03343».claerbout11_dirichletLp_witness`,
    `Papers.«arxiv-2511.03343».exists_noncommute_dirichletHelmholtzInv`,
    `Papers.«arxiv-2511.03343».dstIsovelInv_noncommute_diag`,
    `Papers.«arxiv-2511.03343».dftIsovelInv_noncommute_diag`.
* **Discrete DST-I Algorithm 1 convergence and Munk-channel non-vacuity witness**:
  - `Papers.«arxiv-2511.03343».dstPotentialOp`, `Papers.«arxiv-2511.03343».dstPotentialOp_def`,
    `Papers.«arxiv-2511.03343».dstPotentialOp_apply`,
    `Papers.«arxiv-2511.03343».norm_dstPotentialOp_le`,
    `Papers.«arxiv-2511.03343».tendsto_ssspMarch_dst`,
    `Papers.«arxiv-2511.03343».tendsto_ssspMarchDependent_dst`,
    `Papers.«arxiv-2511.03343».claerbout11_dst_witness`.

## Source correspondence (`paper.tex`, `arXiv:2511.03343v1`)

* Section `\label{S3}`, line 304 (noncommutativity of $L_j^{-1}$ and $V$):
  `exists_noncommute_dirichletHelmholtzInv`, `dstIsovelInv_noncommute_diag`,
  `dftIsovelInv_noncommute_diag`.
* Subsection 3.1 (`Boundary Conditions`, DST-I) & Subsections 4.1–4.3 (range-independent Munk
  channel, range-dependent eddy marching, and coarse-grid DST-I propagation):
  `tendsto_ssspMarch_dirichletLp`, `claerbout11_dirichletLp_witness`, `dstPotentialOp`,
  `tendsto_ssspMarch_dst`, `tendsto_ssspMarchDependent_dst`, `claerbout11_dst_witness`.
-/

public section

namespace Papers.arxiv_2511_03343

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal lp ZMod

/-! ### 1. Continuous L²(0, H) Realization, Witness, and Noncommutativity -/

section ContinuousAndDiscrete

/-- Pointwise multiplication operator on `Lp ℂ 2 (volume.restrict (Ioo 0 H))` induced by an
essentially bounded perturbation potential `V : Lp ℂ ∞ (volume.restrict (Ioo 0 H))`. -/
noncomputable def mulPotentialLp (H : ℝ) (V : Lp ℂ ∞ (volume.restrict (Set.Ioo 0 H))) :
    Lp ℂ 2 (volume.restrict (Set.Ioo 0 H)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Ioo 0 H)) :=
  MeasureTheory.Lp.multiplicationOperator V

theorem mulPotentialLp_def (H : ℝ) (V : Lp ℂ ∞ (volume.restrict (Set.Ioo 0 H))) :
    mulPotentialLp H V = MeasureTheory.Lp.multiplicationOperator V := by rfl

/-- Operator norm bound `‖mulPotentialLp H V‖ ≤ ‖V‖`. -/
theorem norm_mulPotentialLp_le (H : ℝ) (V : Lp ℂ ∞ (volume.restrict (Set.Ioo 0 H))) :
    ‖mulPotentialLp H V‖ ≤ ‖V‖ :=
  MeasureTheory.Lp.norm_multiplicationOperator_le V

@[simp] theorem norm_mulPotentialLp (H : ℝ) (V : Lp ℂ ∞ (volume.restrict (Set.Ioo 0 H))) :
    ‖mulPotentialLp H V‖ = ‖V‖ :=
  MeasureTheory.Lp.norm_multiplicationOperator V

private lemma norm_dirichletHelmholtzInv_le_of_symbol_bound (H : ℝ) (hH : 0 < H) (bTilde : ℂ)
    (hb : ∀ m : ℕ, dirichletSymbol H bTilde m ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ m : ℕ, ‖(dirichletSymbol H bTilde m)⁻¹‖ ≤ C) :
    ‖dirichletHelmholtzInv H hH bTilde hb‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  let b := dirichletSineBasis H hH
  have hmono : ‖b.repr (dirichletHelmholtzInv H hH bTilde hb f)‖ ≤
      ‖C • lp.toNorm (b.repr f)‖ := by
    refine lp.norm_mono (by norm_num) fun m ↦ ?_
    have hle : ‖b.repr (dirichletHelmholtzInv H hH bTilde hb f) m‖ ≤ C * ‖b.repr f m‖ := by
      rw [dirichletHelmholtzInv_repr, norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound m) (norm_nonneg _)
    exact hle.trans (Real.le_norm_self (C * ‖b.repr f m‖))
  calc
    ‖dirichletHelmholtzInv H hH bTilde hb f‖
        = ‖b.repr (dirichletHelmholtzInv H hH bTilde hb f)‖ := (b.repr.norm_map _).symm
    _ ≤ ‖C • lp.toNorm (b.repr f)‖ := hmono
    _ ≤ ‖C‖ * ‖lp.toNorm (b.repr f)‖ := norm_smul_le C _
    _ = C * ‖f‖ := by rw [Real.norm_of_nonneg hC, lp.norm_toNorm, b.repr.norm_map]

/-- Uniform operator norm bound `‖dirichletHelmholtzInv H hH bTilde hb‖ ≤ 1` whenever
`bTilde.re ≤ 0`. -/
theorem norm_dirichletHelmholtzInv_le_of_re_nonpos (H : ℝ) (hH : 0 < H) {bTilde : ℂ}
    (hre : bTilde.re ≤ 0) (hb : ∀ m : ℕ, dirichletSymbol H bTilde m ≠ 0) :
    ‖dirichletHelmholtzInv H hH bTilde hb‖ ≤ 1 := by
  refine norm_dirichletHelmholtzInv_le_of_symbol_bound H hH bTilde hb zero_le_one fun m ↦ ?_
  let ξ : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / H
  have hcast : ((ξ : ℂ) ^ 2) = (((ξ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  have hsym_re : 1 ≤ (dirichletSymbol H bTilde m).re := by
    rw [dirichletSymbol_def, show (((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) =
      (((ξ ^ 2 : ℝ) : ℂ)) from hcast]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    linarith [mul_nonpos_of_nonpos_of_nonneg hre (sq_nonneg ξ)]
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (hsym_re.trans (Complex.re_le_norm _))

/-- Uniform operator norm bound `‖dirichletHelmholtzInv H hH bTilde hb‖ ≤ ‖bTilde‖ / |bTilde.im|`
whenever `bTilde.im ≠ 0`. -/
theorem norm_dirichletHelmholtzInv_le_of_im_ne_zero (H : ℝ) (hH : 0 < H) {bTilde : ℂ}
    (him : bTilde.im ≠ 0) (hb : ∀ m : ℕ, dirichletSymbol H bTilde m ≠ 0) :
    ‖dirichletHelmholtzInv H hH bTilde hb‖ ≤ ‖bTilde‖ / |bTilde.im| := by
  have hb_pos : 0 < ‖bTilde‖ := norm_pos_iff.mpr fun hz ↦ him (by rw [hz]; simp)
  have him_pos : 0 < |bTilde.im| := abs_pos.mpr him
  refine norm_dirichletHelmholtzInv_le_of_symbol_bound H hH bTilde hb (by positivity) fun m ↦ ?_
  let ξ : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / H
  let t : ℝ := ξ ^ 2
  have hcast : (((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) = ((t : ℝ) : ℂ) := by
    dsimp [t, ξ]; push_cast; rfl
  have hsym_sq : ‖dirichletSymbol H bTilde m‖ ^ 2 =
      (1 - bTilde.re * t) ^ 2 + (bTilde.im * t) ^ 2 := by
    rw [dirichletSymbol_def, hcast, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub]
    ring
  have hbnorm_sq : ‖bTilde‖ ^ 2 = bTilde.re ^ 2 + bTilde.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdiff : ((1 - bTilde.re * t) ^ 2 + (bTilde.im * t) ^ 2) *
        (bTilde.re ^ 2 + bTilde.im ^ 2) - bTilde.im ^ 2 =
      (bTilde.re - t * (bTilde.re ^ 2 + bTilde.im ^ 2)) ^ 2 := by ring
  have hmul_ge : bTilde.im ^ 2 ≤ ‖dirichletSymbol H bTilde m‖ ^ 2 * ‖bTilde‖ ^ 2 := by
    rw [hsym_sq, hbnorm_sq]
    linarith [sq_nonneg (bTilde.re - t * (bTilde.re ^ 2 + bTilde.im ^ 2))]
  have hprod_ge : |bTilde.im| ≤ ‖dirichletSymbol H bTilde m‖ * ‖bTilde‖ := by
    rw [← sq_abs bTilde.im, ← mul_pow] at hmul_ge
    exact (abs_le_of_sq_le_sq' hmul_ge (by positivity)).2
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.mpr (hb m)) him_pos, one_mul,
    mul_comm]
  exact hprod_ge

/-- Continuous $L^2(0, H)$ contraction and convergence theorem for `ssspMarch` using
`dirichletHelmholtzInv` and `mulPotentialLp` whenever each branch satisfies the contraction bound
`‖b j‖ / k₀ ^ 2 * C j * ‖V‖ < 1`. -/
theorem tendsto_ssspMarch_dirichletLp {p : ℕ} (H : ℝ) (hH : 0 < H) {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (h : ℝ) (d b : Fin (p + 1) → ℂ)
    (hb : ∀ j : Fin (p + 1), ∀ m : ℕ, dirichletSymbol H (b j / (k₀ : ℂ) ^ 2) m ≠ 0)
    (C : Fin (p + 1) → ℝ)
    (hinv : ∀ j : Fin (p + 1),
      ‖dirichletHelmholtzInv H hH (b j / (k₀ : ℂ) ^ 2) (hb j)‖ ≤ C j)
    (V : Lp ℂ ∞ (volume.restrict (Set.Ioo 0 H)))
    (hcontract : ∀ j : Fin (p + 1), ‖b j‖ / k₀ ^ 2 * C j * ‖V‖ < 1)
    (n : ℕ) (u₀ : Lp ℂ 2 (volume.restrict (Set.Ioo 0 H))) :
    Tendsto
      (fun M ↦ ssspMarch k₀ h d b
        (fun j ↦ dirichletHelmholtzInv H hH (b j / (k₀ : ℂ) ^ 2) (hb j))
        (mulPotentialLp H V) M n u₀)
      atTop
      (𝓝 (exactPrecondPadeMarch k₀ h d b
        (fun j ↦ dirichletHelmholtzInv H hH (b j / (k₀ : ℂ) ^ 2) (hb j))
        (mulPotentialLp H V) n u₀)) := by
  refine tendsto_ssspMarch_precond hk₀ h d b _ (mulPotentialLp H V) (fun j ↦ ?_) n u₀
  have hk2 : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀
  rw [← div_lt_one hk2, norm_smul, mul_div_right_comm]
  have hC_nonneg : 0 ≤ C j := (norm_nonneg _).trans (hinv j)
  calc
    ‖b j‖ / k₀ ^ 2 * ‖(dirichletHelmholtzInv H hH (b j / (k₀ : ℂ) ^ 2) (hb j)).comp
        (mulPotentialLp H V)‖
        ≤ (‖b j‖ / k₀ ^ 2) *
            (‖dirichletHelmholtzInv H hH (b j / (k₀ : ℂ) ^ 2) (hb j)‖ *
              ‖mulPotentialLp H V‖) := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖b j‖ / k₀ ^ 2) * (C j * ‖V‖) := by
      rw [norm_mulPotentialLp]
      gcongr
      exact hinv j
    _ = ‖b j‖ / k₀ ^ 2 * C j * ‖V‖ := by ring
    _ < 1 := hcontract j

/-- Membership of `z ↦ (Real.cos (Real.pi * z) : ℂ)` in $L^\infty(0, 1)$. -/
theorem memLp_cosPi_top :
    MemLp (fun z : ℝ ↦ (Real.cos (Real.pi * z) : ℂ)) ∞
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine memLp_top_of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Non-constant bounded perturbation potential $V(z) = \cos(\pi z)$ in
$L^\infty(0, 1)$. -/
noncomputable def cosPotentialLp : Lp ℂ ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_cosPi_top.toLp (fun z : ℝ ↦ (Real.cos (Real.pi * z) : ℂ))

theorem cosPotentialLp_def :
    cosPotentialLp = memLp_cosPi_top.toLp (fun z : ℝ ↦ (Real.cos (Real.pi * z) : ℂ)) := by rfl

/-- Norm bound `‖cosPotentialLp‖ ≤ 1`. -/
theorem norm_cosPotentialLp_le_one : ‖cosPotentialLp‖ ≤ 1 := by
  rw [MeasureTheory.Lp.norm_def]
  have hle : eLpNorm (cosPotentialLp : ℝ → ℂ) ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤ 1 := by
    have hbound : eLpNorm (cosPotentialLp : ℝ → ℂ) ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ ^ (∞ : ℝ≥0∞).toReal⁻¹ *
          ENNReal.ofReal 1 := by
      refine eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable cosPotentialLp) ?_
      filter_upwards [memLp_cosPi_top.coeFn_toLp] with z hz
      rw [cosPotentialLp_def, hz, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, ENNReal.ofReal_one, one_mul]
      using hbound
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- Multiplication by `cosPotentialLp` maps the zeroth Dirichlet sine basis mode to
`(1 / 2 : ℂ)` times the first Dirichlet sine basis mode. -/
theorem mulPotentialLp_cosPotentialLp_basis_zero :
    mulPotentialLp 1 cosPotentialLp (dirichletSineBasis 1 one_pos 0) =
      (1 / 2 : ℂ) • dirichletSineBasis 1 one_pos 1 := by
  apply MeasureTheory.Lp.ext
  have hmul_ae := MeasureTheory.Lp.multiplicationOperator_ae cosPotentialLp
    (dirichletSineBasis 1 one_pos 0)
  have hV_ae : (cosPotentialLp : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun z ↦ (Real.cos (Real.pi * z) : ℂ) := by
    rw [cosPotentialLp_def]; exact memLp_cosPi_top.coeFn_toLp
  filter_upwards [hmul_ae, hV_ae, coe_dirichletSineBasis_ae 1 one_pos 0,
    coe_dirichletSineBasis_ae 1 one_pos 1,
    MeasureTheory.Lp.coeFn_smul (1 / 2 : ℂ) (dirichletSineBasis 1 one_pos 1)]
    with z hmz hVz h0z h1z hsz
  rw [mulPotentialLp_def, hmz, hsz, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hVz, h0z, h1z]
  simp only [dirichletSineModeFun_apply, zero_add, Nat.cast_one, one_mul, div_one]
  have hhalf_eq : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hhalf_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
  rw [show ((1 + 1 : ℕ) : ℝ) * Real.pi * z = 2 * (Real.pi * z) by push_cast; ring,
    Real.sin_two_mul]
  ring

/-- `cosPotentialLp` is a nonzero element of $L^\infty(0, 1)$. -/
theorem cosPotentialLp_ne_zero : cosPotentialLp ≠ 0 := by
  intro hz
  have hact := congrArg (fun V ↦ mulPotentialLp 1 V (dirichletSineBasis 1 one_pos 0)) hz
  simp_rw [mulPotentialLp_def] at hact
  rw [MeasureTheory.Lp.multiplicationOperator_zero, zero_apply,
    ← mulPotentialLp_def, mulPotentialLp_cosPotentialLp_basis_zero] at hact
  have h1_ne : dirichletSineBasis 1 one_pos 1 ≠ 0 :=
    (dirichletSineBasis 1 one_pos).orthonormal.ne_zero 1
  exact h1_ne ((smul_eq_zero.mp hact).resolve_left (by norm_num))

/-- Non-vacuity witness on $L^2(0, 1)$: for `H = 1`, `k₀ = 1`, Claerbout `[1/1]` parameters
with `σ = 1`, and the non-constant potential `cosPotentialLp ≠ 0`, all non-resonance and
contraction hypotheses hold jointly and `ssspMarch` converges as `M → ∞`. -/
theorem claerbout11_dirichletLp_witness (h : ℝ) (n : ℕ)
    (u₀ : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    let d : Fin 2 → ℂ := ![pade11D0 1, pade11D1 1]
    let b : Fin 2 → ℂ := ![0, pade11B 1]
    let hb : ∀ j : Fin 2, ∀ m : ℕ, dirichletSymbol 1 (b j / ((1 : ℝ) : ℂ) ^ 2) m ≠ 0 :=
      fun j m ↦ by
        fin_cases j
        · refine dirichletSymbol_ne_zero_of_re_nonpos 1 ?_ m
          dsimp only [b]; simp
        · refine dirichletSymbol_ne_zero_of_im_ne_zero 1 ?_ m
          dsimp only [b]; simp [pade11B_def]
    let C : Fin 2 → ℝ := ![1, Real.sqrt 2]
    cosPotentialLp ≠ 0 ∧
    (∀ j : Fin 2, ‖dirichletHelmholtzInv 1 one_pos (b j / ((1 : ℝ) : ℂ) ^ 2) (hb j)‖ ≤ C j) ∧
    (∀ j : Fin 2, ‖b j‖ / (1 : ℝ) ^ 2 * C j * ‖cosPotentialLp‖ < 1) ∧
    Tendsto
      (fun M ↦ ssspMarch 1 h d b
        (fun j ↦ dirichletHelmholtzInv 1 one_pos (b j / ((1 : ℝ) : ℂ) ^ 2) (hb j))
        (mulPotentialLp 1 cosPotentialLp) M n u₀)
      atTop
      (𝓝 (exactPrecondPadeMarch 1 h d b
        (fun j ↦ dirichletHelmholtzInv 1 one_pos (b j / ((1 : ℝ) : ℂ) ^ 2) (hb j))
        (mulPotentialLp 1 cosPotentialLp) n u₀)) := by
  intro d b hb C
  have hb1_norm : ‖pade11B 1‖ = Real.sqrt 2 / 4 := by
    rw [pade11B_def, norm_div, Complex.norm_ofNat, Complex.ofReal_one, mul_one]
    have hsq : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have hsqrt : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 :=
      ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hsq.symm).symm
    rw [hsqrt]
  have him1 : |(pade11B 1).im| = 1 / 4 := by simp [pade11B_def]; norm_num
  have hinv : ∀ j : Fin 2,
      ‖dirichletHelmholtzInv 1 one_pos (b j / ((1 : ℝ) : ℂ) ^ 2) (hb j)‖ ≤ C j := by
    intro j
    fin_cases j
    · refine norm_dirichletHelmholtzInv_le_of_re_nonpos 1 one_pos ?_ (hb 0)
      dsimp only [b]; simp
    · have him : (b 1 / ((1 : ℝ) : ℂ) ^ 2).im ≠ 0 := by
        dsimp only [b]; simp [pade11B_def]
      have hbd := norm_dirichletHelmholtzInv_le_of_im_ne_zero 1 one_pos him (hb 1)
      have hdiv : ‖b 1 / ((1 : ℝ) : ℂ) ^ 2‖ / |(b 1 / ((1 : ℝ) : ℂ) ^ 2).im| = Real.sqrt 2 := by
        dsimp only [b]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_one, one_pow,
          div_one, hb1_norm, him1]
        ring
      change ‖dirichletHelmholtzInv 1 one_pos (b 1 / ((1 : ℝ) : ℂ) ^ 2) (hb 1)‖ ≤ C 1
      dsimp only [C]
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, hdiv] using hbd
  have hcontract : ∀ j : Fin 2, ‖b j‖ / (1 : ℝ) ^ 2 * C j * ‖cosPotentialLp‖ < 1 := by
    intro j
    fin_cases j
    · dsimp only [b]; simp
    · have hmul : ‖b 1‖ / (1 : ℝ) ^ 2 * C 1 = 1 / 2 := by
        dsimp only [b, C]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_pow, div_one, hb1_norm]
        calc
          Real.sqrt 2 / 4 * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
          _ = 2 / 4 := by rw [Real.mul_self_sqrt (by norm_num)]
          _ = 1 / 2 := by norm_num
      change ‖b 1‖ / (1 : ℝ) ^ 2 * C 1 * ‖cosPotentialLp‖ < 1
      rw [hmul]
      linarith [norm_cosPotentialLp_le_one]
  refine ⟨cosPotentialLp_ne_zero, hinv, hcontract,
    tendsto_ssspMarch_dirichletLp 1 one_pos one_ne_zero h d b hb C hinv cosPotentialLp
      hcontract n u₀⟩

private lemma dirichletSymbol_one_ne_zero {H : ℝ} (hH : H ≠ 0) {bTilde : ℂ} (hb0 : bTilde ≠ 0) :
    dirichletSymbol H bTilde 1 ≠ dirichletSymbol H bTilde 0 := by
  intro heq
  rw [dirichletSymbol_def, dirichletSymbol_def] at heq
  have hsub := sub_eq_zero.mpr heq
  have hprod : ((3 : ℂ) * ((Real.pi / H : ℝ) : ℂ) ^ 2) * bTilde = 0 := by
    calc
      ((3 : ℂ) * ((Real.pi / H : ℝ) : ℂ) ^ 2) * bTilde
          = (1 - bTilde * (((((0 + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2)) -
              (1 - bTilde * (((((1 + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2)) := by
            push_cast; ring
      _ = 0 := by linear_combination -hsub
  have hcoeff : (3 : ℂ) * ((Real.pi / H : ℝ) : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero hH)))
  exact hb0 ((mul_eq_zero.mp hprod).resolve_left hcoeff)

/-- Continuous noncommutativity on $L^2(0, 1)$: for every nonzero non-resonant `bTilde`, there
exists an $L^\infty(0, 1)$ potential `V` (witnessed by `cosPotentialLp`) whose multiplication
operator does not commute with `dirichletHelmholtzInv 1 one_pos bTilde hb`. -/
theorem exists_noncommute_dirichletHelmholtzInv {bTilde : ℂ} (hb0 : bTilde ≠ 0)
    (hb : ∀ m : ℕ, dirichletSymbol 1 bTilde m ≠ 0) :
    ∃ V : Lp ℂ ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (dirichletHelmholtzInv 1 one_pos bTilde hb).comp (mulPotentialLp 1 V) ≠
        (mulPotentialLp 1 V).comp (dirichletHelmholtzInv 1 one_pos bTilde hb) := by
  refine ⟨cosPotentialLp, fun hcomm ↦ ?_⟩
  have happ := congrArg (fun T ↦ T (dirichletSineBasis 1 one_pos 0)) hcomm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    mulPotentialLp_cosPotentialLp_basis_zero, map_smul, dirichletHelmholtzInv_basis,
    dirichletHelmholtzInv_basis, map_smul, mulPotentialLp_cosPotentialLp_basis_zero,
    smul_smul, smul_smul] at happ
  have hscal := smul_left_injective ℂ ((dirichletSineBasis 1 one_pos).orthonormal.ne_zero 1) happ
  have hinv_eq : (dirichletSymbol 1 bTilde 1)⁻¹ = (dirichletSymbol 1 bTilde 0)⁻¹ :=
    mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) (by simpa only [mul_comm] using hscal)
  exact dirichletSymbol_one_ne_zero one_ne_zero hb0 (inv_injective hinv_eq)

/-- Discrete Dirichlet noncommutativity on `EuclideanSpace ℂ (Fin 2)`: for any `H > 0` and
`bTilde ≠ 0`, `dstIsovelInv 2 H bTilde` does not commute with the diagonal potential
`euclideanDiagOp ![1, -1]`. -/
theorem dstIsovelInv_noncommute_diag {H : ℝ} (hH : 0 < H) {bTilde : ℂ} (hb0 : bTilde ≠ 0) :
    (dstIsovelInv 2 H bTilde).comp (euclideanDiagOp ![1, -1]) ≠
      (euclideanDiagOp ![1, -1]).comp (dstIsovelInv 2 H bTilde) := by
  let s₀ : EuclideanSpace ℂ (Fin 2) := dirichletSample 2 H (dirichletSineModeFun H 0)
  let s₁ : EuclideanSpace ℂ (Fin 2) := dirichletSample 2 H (dirichletSineModeFun H 1)
  have hs0_eq : ∀ j : Fin 2, s₀ j = ((Real.sqrt (2 / H) * (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
    intro j
    fin_cases j <;>
      simp only [s₀, dirichletSample_apply, dirichletSineModeFun_apply, dirichletGridPoint_def]
    · rw [show ((0 + 1 : ℕ) : ℝ) * Real.pi * (((0 + 1 : ℕ) : ℝ) * H / ((2 : ℕ) + 1)) / H =
          Real.pi / 3 by push_cast; field_simp [hH.ne']; ring, Real.sin_pi_div_three]
    · rw [show ((0 + 1 : ℕ) : ℝ) * Real.pi * (((1 + 1 : ℕ) : ℝ) * H / ((2 : ℕ) + 1)) / H =
          Real.pi - Real.pi / 3 by push_cast; field_simp [hH.ne']; ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
  have hs1_0 : s₁ 0 = ((Real.sqrt (2 / H) * (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
    simp only [s₁, dirichletSample_apply, dirichletSineModeFun_apply, dirichletGridPoint_def,
      Fin.val_zero]
    rw [show ((1 + 1 : ℕ) : ℝ) * Real.pi * (((0 + 1 : ℕ) : ℝ) * H / ((2 : ℕ) + 1)) / H =
        Real.pi - Real.pi / 3 by push_cast; field_simp [hH.ne']; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hs1_1 : s₁ 1 = -((Real.sqrt (2 / H) * (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
    simp only [s₁, dirichletSample_apply, dirichletSineModeFun_apply, dirichletGridPoint_def,
      Fin.val_one]
    rw [show ((1 + 1 : ℕ) : ℝ) * Real.pi * (((1 + 1 : ℕ) : ℝ) * H / ((2 : ℕ) + 1)) / H =
        Real.pi / 3 + Real.pi by push_cast; field_simp [hH.ne']; ring,
      Real.sin_add_pi, Real.sin_pi_div_three, mul_neg, Complex.ofReal_neg]
  have hdiag_s0 : euclideanDiagOp ![1, -1] s₀ = s₁ := by
    ext j; fin_cases j <;> simp [hs0_eq, hs1_0, hs1_1]
  have hs1_ne : s₁ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    rw [hs1_0, PiLp.zero_apply, Complex.ofReal_eq_zero] at hcoord
    exact (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)).ne' hcoord
  have hmode0 : dstIsovelInv 2 H bTilde s₀ = (dirichletSymbol H bTilde 0)⁻¹ • s₀ := by
    change dstIsovelInv 2 H bTilde
      (dirichletSample 2 H (dirichletSineModeFun H (0 : Fin 2).1)) = _
    rw [dstIsovelInv_dirichletSample_mode 2 hH bTilde 0]
    ext j; simp [s₀]
  have hmode1 : dstIsovelInv 2 H bTilde s₁ = (dirichletSymbol H bTilde 1)⁻¹ • s₁ := by
    change dstIsovelInv 2 H bTilde
      (dirichletSample 2 H (dirichletSineModeFun H (1 : Fin 2).1)) = _
    rw [dstIsovelInv_dirichletSample_mode 2 hH bTilde 1]
    ext j; simp [s₁]
  intro hcomm
  have happ := congrArg (fun T ↦ T s₀) hcomm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hdiag_s0, hmode1, hmode0,
    map_smul, hdiag_s0] at happ
  have hinv_eq : (dirichletSymbol H bTilde 1)⁻¹ = (dirichletSymbol H bTilde 0)⁻¹ :=
    smul_left_injective ℂ hs1_ne happ
  by_cases h0 : dirichletSymbol H bTilde 0 = 0
  · have h1 : dirichletSymbol H bTilde 1 = -3 := by
      rw [dirichletSymbol_def] at h0 ⊢
      have hb_val : bTilde * (((((0 + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) = 1 := by
        linear_combination -h0
      have h4 : bTilde * (((((1 + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) = 4 := by
        calc
          bTilde * (((((1 + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2)
              = 4 * (bTilde * (((((0 + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2)) := by
                push_cast; ring
          _ = 4 := by rw [hb_val, mul_one]
      rw [h4]; norm_num
    rw [h0, h1, inv_zero] at hinv_eq
    norm_num at hinv_eq
  · by_cases h1 : dirichletSymbol H bTilde 1 = 0
    · rw [h1, inv_zero] at hinv_eq
      exact h0 (inv_eq_zero.mp hinv_eq.symm)
    · exact dirichletSymbol_one_ne_zero hH.ne' hb0 (inv_injective hinv_eq)

/-- Discrete periodic noncommutativity on `EuclideanSpace ℂ (ZMod 3)`: for any `H ≠ 0` and
`bTilde ≠ 0`, `dftIsovelInv 3 H bTilde` does not commute with the point-impulse diagonal potential
`euclideanDiagOp (fun j ↦ if j = 0 then 1 else 0)`. -/
theorem dftIsovelInv_noncommute_diag {H : ℝ} (hH : H ≠ 0) {bTilde : ℂ} (hb0 : bTilde ≠ 0) :
    let φ : ZMod 3 → ℂ := fun j ↦ if j = 0 then 1 else 0
    (dftIsovelInv 3 H bTilde).comp (euclideanDiagOp φ) ≠
      (euclideanDiagOp φ).comp (dftIsovelInv 3 H bTilde) := by
  intro φ hcomm
  let e₀ : EuclideanSpace ℂ (ZMod 3) := WithLp.toLp 2 (fun _ : ZMod 3 ↦ (1 : ℂ))
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hdft_e₀_inv : (fun l : ZMod 3 ↦
      (periodicSymbol H bTilde (centeredFreq 3 l))⁻¹ * 𝓕 (WithLp.ofLp e₀) l) =
      𝓕 (WithLp.ofLp e₀) := by
    ext l
    by_cases hl : l = 0
    · subst hl; simp [periodicSymbol_def]
    · have hzero : 𝓕 (WithLp.ofLp e₀) l = 0 := by
        rw [ZMod.dft_apply]
        have hsum : (∑ j : ZMod 3, ZMod.stdAddChar (-(j * l)) • WithLp.ofLp e₀ j) =
            ∑ j : ZMod 3, ZMod.stdAddChar ((-l) * j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [WithLp.ofLp_toLp, smul_eq_mul, mul_one]; congr 1; ring
        rw [hsum]
        simpa only [AddChar.mulShift_apply] using
          AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar 3) (neg_ne_zero.mpr hl))
      rw [hzero, mul_zero]
  have hinv_e₀ : dftIsovelInv 3 H bTilde e₀ = e₀ := by
    apply WithLp.ofLp_injective 2
    rw [dftIsovelInv_eq_dft, dftIsovelInvVec_def, hdft_e₀_inv, ZMod.dft.symm_apply_apply]
  have hdft_φ : ∀ l : ZMod 3, 𝓕 φ l = 1 := by
    intro l; rw [ZMod.dft_apply]
    have hterm : ∀ j : ZMod 3, ZMod.stdAddChar (-(j * l)) • φ j = if j = 0 then 1 else 0 := by
      intro j; by_cases hj : j = 0 <;> simp [φ, hj]
    simp_rw [hterm]; simp
  have hcf0 : centeredFreq 3 0 = 0 := by rw [centeredFreq_def]; decide
  have hcf1 : centeredFreq 3 1 = 1 := by rw [centeredFreq_def]; decide
  have hcf2 : centeredFreq 3 2 = -1 := by rw [centeredFreq_def]; decide
  have hsym_neg1 : periodicSymbol H bTilde (-1) = periodicSymbol H bTilde 1 := by
    rw [periodicSymbol_eq, periodicSymbol_eq]; ring
  have hlhs0 : ((dftIsovelInv 3 H bTilde).comp (euclideanDiagOp φ) e₀) 0 =
      (3 : ℂ)⁻¹ * (1 + 2 * (periodicSymbol H bTilde 1)⁻¹) := by
    rw [ContinuousLinearMap.comp_apply]
    have hdiag_e₀ : WithLp.ofLp (euclideanDiagOp φ e₀) = φ := by ext j; simp [e₀]
    change WithLp.ofLp (dftIsovelInv 3 H bTilde (euclideanDiagOp φ e₀)) 0 = _
    rw [dftIsovelInv_eq_dft, dftIsovelInvVec_apply, hdiag_e₀, ZMod.invDFT_apply]
    simp only [hdft_φ, mul_one, mul_zero, AddChar.map_zero_eq_one, smul_eq_mul, one_mul]
    rw [huniv]
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, hcf0, hcf1, hcf2, hsym_neg1]
    have hsym0 : periodicSymbol H bTilde 0 = 1 := by simp [periodicSymbol_def]
    rw [hsym0, inv_one]; ring
  have hrhs0 : ((euclideanDiagOp φ).comp (dftIsovelInv 3 H bTilde) e₀) 0 = 1 := by
    rw [ContinuousLinearMap.comp_apply, hinv_e₀, euclideanDiagOp_apply]; simp [φ, e₀]
  have h0eq := congrArg (fun T : EuclideanSpace ℂ (ZMod 3) →L[ℂ] EuclideanSpace ℂ (ZMod 3) ↦
    (T e₀) 0) hcomm
  rw [hlhs0, hrhs0] at h0eq
  have hinv_one : (periodicSymbol H bTilde 1)⁻¹ = 1 := by
    have hmul3 := congrArg (fun z : ℂ ↦ (3 : ℂ) * z) h0eq
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_mul, mul_one] at hmul3
    have h2 : (2 : ℂ) * (periodicSymbol H bTilde 1)⁻¹ = (2 : ℂ) * 1 := by
      linear_combination hmul3
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  have hsym_one : periodicSymbol H bTilde 1 = 1 := inv_eq_one.mp hinv_one
  rw [periodicSymbol_eq] at hsym_one
  have hzero : bTilde * (2 * Real.pi * (1 : ℂ) / H) ^ 2 = 0 := by linear_combination -hsym_one
  have hfreq_ne : (2 * Real.pi * (1 : ℂ) / H) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr hH))
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      one_ne_zero
  exact hb0 ((mul_eq_zero.mp hzero).resolve_right hfreq_ne)

/-! ### 2. Discrete DST-I Algorithm 1 Convergence and Non-Vacuity Witness -/

section DiscreteDSTConvergence

/-- Discrete diagonal potential multiplication operator on `EuclideanSpace ℂ (Fin m)`
obtained by evaluating `V : ℝ → ℂ` at the interior Dirichlet grid points
`dirichletGridPoint m H j`. -/
noncomputable def dstPotentialOp (m : ℕ) (H : ℝ) (V : ℝ → ℂ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  euclideanDiagOp (fun j : Fin m ↦ V (dirichletGridPoint m H j))

theorem dstPotentialOp_def (m : ℕ) (H : ℝ) (V : ℝ → ℂ) :
    dstPotentialOp m H V =
      euclideanDiagOp (fun j : Fin m ↦ V (dirichletGridPoint m H j)) := by rfl

@[simp, grind =] theorem dstPotentialOp_apply (m : ℕ) (H : ℝ) (V : ℝ → ℂ)
    (u : EuclideanSpace ℂ (Fin m)) (j : Fin m) :
    dstPotentialOp m H V u j = V (dirichletGridPoint m H j) * u j := by
  rw [dstPotentialOp_def, euclideanDiagOp_apply]

/-- Operator-norm bound `‖dstPotentialOp m H V‖ ≤ B` whenever `0 ≤ B` and every grid-point
potential value satisfies `‖V (dirichletGridPoint m H j)‖ ≤ B`. -/
theorem norm_dstPotentialOp_le (m : ℕ) (H : ℝ) (V : ℝ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hV : ∀ j : Fin m, ‖V (dirichletGridPoint m H j)‖ ≤ B) :
    ‖dstPotentialOp m H V‖ ≤ B :=
  norm_euclideanDiagOp_le _ hB hV

/-- Discrete DST-I range-independent convergence theorem for `ssspMarch`: as the Neumann cutoff
`M → ∞`, `ssspMarch` with `dstIsovelInv` and `dstPotentialOp` converges to `exactPadeMarch` with
`dstIsovelOp` and `dstPotentialOp` for every fixed range step `n`. -/
theorem tendsto_ssspMarch_dst {p : ℕ} (m : ℕ) (H : ℝ) {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (h : ℝ) (d b : Fin (p + 1) → ℂ)
    (hb : ∀ j : Fin (p + 1), ∀ k : Fin m,
      dirichletSymbol H (b j / (k₀ : ℂ) ^ 2) k.1 ≠ 0)
    (C : Fin (p + 1) → ℝ)
    (hinv : ∀ j : Fin (p + 1), ‖dstIsovelInv m H (b j / (k₀ : ℂ) ^ 2)‖ ≤ C j)
    (V : ℝ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hV : ∀ k : Fin m, ‖V (dirichletGridPoint m H k)‖ ≤ B)
    (hcontract : ∀ j : Fin (p + 1), ‖b j‖ / k₀ ^ 2 * C j * B < 1)
    (n : ℕ) (u₀ : EuclideanSpace ℂ (Fin m)) :
    Tendsto
      (fun M ↦ ssspMarch k₀ h d b
        (fun j ↦ dstIsovelInv m H (b j / (k₀ : ℂ) ^ 2))
        (dstPotentialOp m H V) M n u₀)
      atTop
      (𝓝 (exactPadeMarch k₀ h d b
        (fun j ↦ dstIsovelOp m H (b j / (k₀ : ℂ) ^ 2))
        (dstPotentialOp m H V) n u₀)) := by
  refine tendsto_ssspMarch hk₀ h d b
    (fun j ↦ dstIsovelOp m H (b j / (k₀ : ℂ) ^ 2))
    (fun j ↦ dstIsovelInv m H (b j / (k₀ : ℂ) ^ 2))
    (dstPotentialOp m H V)
    (fun j ↦ dstIsovelOp_comp_inv m H (b j / (k₀ : ℂ) ^ 2) (hb j))
    (fun j ↦ dstIsovelInv_comp_op m H (b j / (k₀ : ℂ) ^ 2) (hb j))
    (fun j ↦ ?_) n u₀
  have hk2 : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀
  rw [← div_lt_one hk2, norm_smul, mul_div_right_comm]
  have hC_nonneg : 0 ≤ C j := (norm_nonneg _).trans (hinv j)
  calc
    ‖b j‖ / k₀ ^ 2 * ‖(dstIsovelInv m H (b j / (k₀ : ℂ) ^ 2)).comp (dstPotentialOp m H V)‖
        ≤ (‖b j‖ / k₀ ^ 2) *
            (‖dstIsovelInv m H (b j / (k₀ : ℂ) ^ 2)‖ * ‖dstPotentialOp m H V‖) := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖b j‖ / k₀ ^ 2) * (C j * B) := by
      gcongr
      · exact hinv j
      · exact norm_dstPotentialOp_le m H V hB hV
    _ = ‖b j‖ / k₀ ^ 2 * C j * B := by ring
    _ < 1 := hcontract j

/-- Discrete DST-I range-dependent convergence theorem for `ssspMarchDependent`: as the Neumann
cutoff `M → ∞`, `ssspMarchDependent` with `dstIsovelInv` and `fun r ↦ dstPotentialOp m H (V r)`
converges to `exactPadeMarchDependent` for every fixed range step `n`. -/
theorem tendsto_ssspMarchDependent_dst {p : ℕ} (m : ℕ) (H : ℝ) {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (h : ℝ) (d b : Fin (p + 1) → ℂ)
    (hb : ∀ j : Fin (p + 1), ∀ k : Fin m,
      dirichletSymbol H (b j / (k₀ : ℂ) ^ 2) k.1 ≠ 0)
    (C : Fin (p + 1) → ℝ)
    (hinv : ∀ j : Fin (p + 1), ‖dstIsovelInv m H (b j / (k₀ : ℂ) ^ 2)‖ ≤ C j)
    (V : ℕ → ℝ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (n : ℕ)
    (hV : ∀ r < n, ∀ k : Fin m, ‖V r (dirichletGridPoint m H k)‖ ≤ B)
    (hcontract : ∀ j : Fin (p + 1), ‖b j‖ / k₀ ^ 2 * C j * B < 1)
    (u₀ : EuclideanSpace ℂ (Fin m)) :
    Tendsto
      (fun M ↦ ssspMarchDependent k₀ h d b
        (fun j ↦ dstIsovelInv m H (b j / (k₀ : ℂ) ^ 2))
        (fun r ↦ dstPotentialOp m H (V r)) M n u₀)
      atTop
      (𝓝 (exactPadeMarchDependent k₀ h d b
        (fun j ↦ dstIsovelOp m H (b j / (k₀ : ℂ) ^ 2))
        (fun r ↦ dstPotentialOp m H (V r)) n u₀)) := by
  refine tendsto_ssspMarchDependent hk₀ h d b
    (fun j ↦ dstIsovelOp m H (b j / (k₀ : ℂ) ^ 2))
    (fun j ↦ dstIsovelInv m H (b j / (k₀ : ℂ) ^ 2))
    (fun r ↦ dstPotentialOp m H (V r))
    (fun j ↦ dstIsovelOp_comp_inv m H (b j / (k₀ : ℂ) ^ 2) (hb j))
    (fun j ↦ dstIsovelInv_comp_op m H (b j / (k₀ : ℂ) ^ 2) (hb j))
    n (fun r hr j ↦ ?_) u₀
  have hk2 : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀
  rw [← div_lt_one hk2, norm_smul, mul_div_right_comm]
  have hC_nonneg : 0 ≤ C j := (norm_nonneg _).trans (hinv j)
  calc
    ‖b j‖ / k₀ ^ 2 * ‖(dstIsovelInv m H (b j / (k₀ : ℂ) ^ 2)).comp (dstPotentialOp m H (V r))‖
        ≤ (‖b j‖ / k₀ ^ 2) *
            (‖dstIsovelInv m H (b j / (k₀ : ℂ) ^ 2)‖ * ‖dstPotentialOp m H (V r)‖) := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖b j‖ / k₀ ^ 2) * (C j * B) := by
      gcongr
      · exact hinv j
      · exact norm_dstPotentialOp_le m H (V r) hB (hV r hr)
    _ = ‖b j‖ / k₀ ^ 2 * C j * B := by ring
    _ < 1 := hcontract j

/-- Concrete discrete DST-I non-vacuity witness on `EuclideanSpace ℂ (Fin m)` (`1 ≤ m`) for the
`H = 4000` m deep-water Munk channel (`ω = 300`, `k₀ = 1 / 5`), Claerbout `[1/1]` parameters
with `σ = 1`, and the non-constant Munk wavenumber perturbation
`V(z) = (deltaKSq (1 / 5) 300 (munkProfile z) : ℂ)`: the discrete potential operator is nonzero,
all non-resonance, resolvent, and contraction bounds hold jointly, and `ssspMarch` converges to
`exactPadeMarch` as `M → ∞`. -/
theorem claerbout11_dst_witness (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (n : ℕ)
    (u₀ : EuclideanSpace ℂ (Fin m)) :
    let d : Fin 2 → ℂ := ![pade11D0 1, pade11D1 1]
    let b : Fin 2 → ℂ := ![0, pade11B 1]
    let V : ℝ → ℂ := fun z ↦ (deltaKSq (1 / 5) 300 (munkProfile z) : ℂ)
    let C : Fin 2 → ℝ := ![1, Real.sqrt 2]
    let B : ℝ := 1 / 300
    dstPotentialOp m 4000 V ≠ 0 ∧
    (∀ j : Fin 2, ∀ k : Fin m,
      dirichletSymbol 4000 (b j / ((1 / 5 : ℝ) : ℂ) ^ 2) k.1 ≠ 0) ∧
    (∀ j : Fin 2, ‖dstIsovelInv m 4000 (b j / ((1 / 5 : ℝ) : ℂ) ^ 2)‖ ≤ C j) ∧
    (∀ k : Fin m, ‖V (dirichletGridPoint m 4000 k)‖ ≤ B) ∧
    (∀ j : Fin 2, ‖b j‖ / (1 / 5 : ℝ) ^ 2 * C j * B < 1) ∧
    Tendsto
      (fun M ↦ ssspMarch (1 / 5) h d b
        (fun j ↦ dstIsovelInv m 4000 (b j / ((1 / 5 : ℝ) : ℂ) ^ 2))
        (dstPotentialOp m 4000 V) M n u₀)
      atTop
      (𝓝 (exactPadeMarch (1 / 5) h d b
        (fun j ↦ dstIsovelOp m 4000 (b j / ((1 / 5 : ℝ) : ℂ) ^ 2))
        (dstPotentialOp m 4000 V) n u₀)) := by
  intro d b V C B
  have hV_ne : dstPotentialOp m 4000 V ≠ 0 := by
    intro h0
    let k₀idx : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
    let z₀ : ℝ := dirichletGridPoint m 4000 k₀idx
    have happ := congrArg (fun T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) ↦
      (T (EuclideanSpace.single k₀idx 1)) k₀idx) h0
    simp only [dstPotentialOp_apply, PiLp.single_apply, ↓reduceIte, mul_one,
      zero_apply, PiLp.zero_apply, V, Complex.ofReal_eq_zero,
      deltaKSq_apply] at happ
    have hw_eq : (300 / munkProfile z₀) ^ 2 = (1 / 5 : ℝ) ^ 2 := sub_eq_zero.mp happ
    have hw_pos : 0 < 300 / munkProfile z₀ := by
      simpa only [wavenumber_apply] using wavenumber_munkProfile_pos (by norm_num) z₀
    have hw_lin : 300 / munkProfile z₀ = 1 / 5 := by
      have hdiff : (300 / munkProfile z₀ - 1 / 5) * (300 / munkProfile z₀ + 1 / 5) = 0 := by
        linear_combination hw_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by linarith))
    have hmunk_eq : munkProfile z₀ = 1500 := by
      have hm_ne : munkProfile z₀ ≠ 0 := by
        intro hz; rw [hz, div_zero] at hw_lin; norm_num at hw_lin
      rw [div_eq_iff hm_ne] at hw_lin
      linarith
    have hz_eq : z₀ = 1300 := (munkProfile_eq_1500_iff z₀).mp hmunk_eq
    have hz_def : z₀ = 4000 / ((m : ℝ) + 1) := by
      simp only [z₀, k₀idx, dirichletGridPoint_def, zero_add, Nat.cast_one, one_mul]
    rw [hz_def] at hz_eq
    have hmul : (4000 : ℝ) = 1300 * ((m : ℝ) + 1) := by
      rw [div_eq_iff (by positivity)] at hz_eq
      exact hz_eq
    have hnat : 4000 = 1300 * (m + 1) := by exact_mod_cast hmul
    omega
  have hb : ∀ j : Fin 2, ∀ k : Fin m,
      dirichletSymbol 4000 (b j / ((1 / 5 : ℝ) : ℂ) ^ 2) k.1 ≠ 0 := by
    intro j k
    fin_cases j
    · refine dirichletSymbol_ne_zero_of_re_nonpos 4000 ?_ k.1
      dsimp only [b]; simp
    · refine dirichletSymbol_ne_zero_of_im_ne_zero 4000 ?_ k.1
      dsimp only [b]; simp [pade11B_def]; norm_num
  have hb1_norm : ‖pade11B 1‖ = Real.sqrt 2 / 4 := by
    rw [pade11B_def, norm_div, Complex.norm_ofNat, Complex.ofReal_one, mul_one]
    have hsq : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have hsqrt : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 :=
      ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hsq.symm).symm
    rw [hsqrt]
  have him1 : |(pade11B 1).im| = 1 / 4 := by simp [pade11B_def]; norm_num
  have hinv : ∀ j : Fin 2, ‖dstIsovelInv m 4000 (b j / ((1 / 5 : ℝ) : ℂ) ^ 2)‖ ≤ C j := by
    intro j
    fin_cases j
    · refine norm_dstIsovelInv_le_of_re_nonpos m 4000 ?_
      dsimp only [b]; simp
    · have him : (b 1 / ((1 / 5 : ℝ) : ℂ) ^ 2).im ≠ 0 := by
        dsimp only [b]; simp [pade11B_def]; norm_num
      have hbd := norm_dstIsovelInv_le_of_im_ne_zero m 4000 him
      have hscale : b 1 / ((1 / 5 : ℝ) : ℂ) ^ 2 = ((25 : ℝ) : ℂ) * pade11B 1 := by
        dsimp only [b]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        push_cast; ring
      have hnorm_sc : ‖b 1 / ((1 / 5 : ℝ) : ℂ) ^ 2‖ = 25 * (Real.sqrt 2 / 4) := by
        rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hb1_norm]
      have him_sc : |(b 1 / ((1 / 5 : ℝ) : ℂ) ^ 2).im| = 25 * (1 / 4) := by
        rw [hscale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 25), him1]
      have hdiv : ‖b 1 / ((1 / 5 : ℝ) : ℂ) ^ 2‖ / |(b 1 / ((1 / 5 : ℝ) : ℂ) ^ 2).im| =
          Real.sqrt 2 := by
        rw [hnorm_sc, him_sc]; ring
      change ‖dstIsovelInv m 4000 (b 1 / ((1 / 5 : ℝ) : ℂ) ^ 2)‖ ≤ C 1
      dsimp only [C]
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, hdiv] using hbd
  have hV : ∀ k : Fin m, ‖V (dirichletGridPoint m 4000 k)‖ ≤ B := by
    intro k
    have hk_mem : dirichletGridPoint m 4000 k ∈ Set.Icc 0 4000 :=
      Set.Ioo_subset_Icc_self (dirichletGridPoint_mem_Ioo m (by norm_num) k)
    dsimp only [V, B]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_deltaKSq_munkProfile_le (1 / 5) 300 hk_mem).trans (by norm_num)
  have hcontract : ∀ j : Fin 2, ‖b j‖ / (1 / 5 : ℝ) ^ 2 * C j * B < 1 := by
    intro j
    fin_cases j
    · dsimp only [b]; simp
    · change ‖b 1‖ / (1 / 5 : ℝ) ^ 2 * C 1 * B < 1
      dsimp only [b, C, B]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hb1_norm]
      calc
        Real.sqrt 2 / 4 / (1 / 5 : ℝ) ^ 2 * Real.sqrt 2 * (1 / 300)
            = (Real.sqrt 2 * Real.sqrt 2) * (25 / 1200) := by ring
        _ = 2 * (25 / 1200) := by rw [Real.mul_self_sqrt (by norm_num)]
        _ < 1 := by norm_num
  refine ⟨hV_ne, hb, hinv, hV, hcontract,
    tendsto_ssspMarch_dst m 4000 (by norm_num) h d b hb C hinv V (by norm_num) hV hcontract
      n u₀⟩

end DiscreteDSTConvergence

end ContinuousAndDiscrete

end Papers.arxiv_2511_03343
