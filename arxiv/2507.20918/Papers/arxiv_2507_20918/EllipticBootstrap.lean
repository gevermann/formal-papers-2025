module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20918.BifurcationOperators

/-!
# Elliptic Regularity Bootstrap to Classical $C^3$ Traveling Flame Fronts

Establishes the elliptic regularity bootstrap lifting any weak/Sobolev zero
$(\theta, \beta) \in H^3_{\mathrm{odd}} \times \mathbb{R}$ (with $0 < \mathrm{meanCos}\,\theta$,
and $\alpha < -3$ for the nonlinear models) of the coordinate-free traveling-wave operators
`linModelMap`, `nonlinModelMap`, and `nonlinRecastModelMap` to periodic Sobolev regularity $H^5$
and hence to a classical $C^3(\mathbb{R}, \mathbb{R})$, $2\pi$-periodic odd tangent-angle profile
`evalReal θ` whose reconstructed traveling interface
$(x(\sigma), y(\sigma, t)) = (\mathrm{reconstructX}(\theta, \sigma),
\mathrm{reconstructY}(\theta, \beta, \sigma, t))$ satisfies horizontal quasi-periodicity, vertical
periodicity, the period-length relation, kinematic normal/tangential velocity decomposition, and
the coordinate-free PDEs pointwise for all $(\sigma, t) \in \mathbb{R} \times \mathbb{R}$,
supporting Sultan Aitzhan, Benjamin F. Akers, and David M. Ambrose, *Coherent Structures in Flame
Fronts* (`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`).

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- `linModel_classical_traveling_curve`: classical $C^3$ curve reconstruction and pointwise PDE
  realization for zeros of `linModelMap`.
- `nonlinModel_classical_traveling_curve`: classical $C^3$ curve reconstruction and pointwise PDE
  realization for zeros of `nonlinModelMap` (with quadratic curvature coefficient $1 + \alpha / 2$).
- `nonlinRecastModel_classical_traveling_curve`: classical $C^3$ curve reconstruction and pointwise
  PDE realization for zeros of `nonlinRecastModelMap` (with quadratic curvature coefficient
  $1 + \alpha^2 / 2$).

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 1: `\eqref{LinModel}` (`linModel_classical_traveling_curve`) and `\eqref{NonLinModel}`
    (`nonlinModel_classical_traveling_curve`).
  - Section 2 (`\label{formulationSection}`): `\eqref{periodicity}`, `\eqref{lengthFormula}`,
    `\eqref{UTravelingEquation}`, and `\eqref{VTravelingEquation}`.
  - Section 3 (`\label{existenceSection}`, `\label{firstExistenceTheorem}`,
    `\label{secondExistenceTheorem}`) and Section 4 (`\label{computationSection}`):
    `\eqref{NonLinModelRecast}` (`nonlinRecastModel_classical_traveling_curve`),
    `\eqref{StandingLinModel}` (`linModel_classical_traveling_curve`), and
    `\eqref{StandingNonLinModel}` (`nonlinModel_classical_traveling_curve`).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped ContDiff Real

namespace Papers.arxiv_2507_20918

section RegularityBootstrap

local instance instFactHalfLtTwoReg : Fact ((1 / 2 : ℝ) < 2) := ⟨by norm_num⟩
local instance instFactHalfLtThreeBoot : Fact ((1 / 2 : ℝ) < 3) := ⟨by norm_num⟩

private lemma circleSobolev_five_of_deriv3_mem_two (θ : H3Odd) (rhs : CircleSobolev 2 ℂ)
    (hrhs : (deriv3H3Odd θ).1 = CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) rhs) :
    ∃ θ₅ : CircleSobolev 5 ℂ,
      CircleSobolev.inclusion (show (3 : ℝ) ≤ 5 by norm_num) θ₅ = θ.1 := by
  have hcoeff_rhs (n : ℤ) : rhs.coeff n = -Complex.I * (n : ℂ) ^ 3 * θ.1.coeff n := by
    have h1 := congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff n) hrhs
    simpa [CircleSobolev.coeff_inclusion, coeff_deriv3H3Odd] using h1.symm
  have hnorm_rhs (n : ℤ) : ‖rhs.coeff n‖ = |(n : ℝ)| ^ 3 * ‖θ.1.coeff n‖ := by
    rw [hcoeff_rhs n, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow,
      Complex.norm_intCast]
  have hbound (n : ℤ) :
      (CircleSobolev.weight 5 n * ‖θ.1.coeff n‖) ^ 2 ≤
        64 * (CircleSobolev.weight 3 n * ‖θ.1.coeff n‖) ^ 2 +
          64 * (CircleSobolev.weight 2 n * ‖rhs.coeff n‖) ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hw5 : CircleSobolev.weight 5 0 = 1 := by simp [CircleSobolev.weight_def]
      have hw3 : CircleSobolev.weight 3 0 = 1 := by simp [CircleSobolev.weight_def]
      rw [hw5, hw3]
      nlinarith [sq_nonneg ‖θ.1.coeff 0‖,
        sq_nonneg (CircleSobolev.weight 2 0 * ‖rhs.coeff 0‖)]
    · have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h5 : CircleSobolev.weight 5 n =
          CircleSobolev.weight 2 n * (1 + |(n : ℝ)|) ^ 3 := by
        rw [CircleSobolev.weight_def, CircleSobolev.weight_def,
          show (5 : ℝ) = (2 : ℝ) + ((3 : ℕ) : ℝ) by norm_num, Real.rpow_add (by positivity),
          Real.rpow_natCast]
      have hcub : (1 + |(n : ℝ)|) ^ 3 ≤ 8 * |(n : ℝ)| ^ 3 := by
        have hle : 1 + |(n : ℝ)| ≤ 2 * |(n : ℝ)| := by linarith
        calc (1 + |(n : ℝ)|) ^ 3 ≤ (2 * |(n : ℝ)|) ^ 3 := by gcongr
          _ = 8 * |(n : ℝ)| ^ 3 := by ring
      have hpt : CircleSobolev.weight 5 n * ‖θ.1.coeff n‖ ≤
          8 * (CircleSobolev.weight 2 n * ‖rhs.coeff n‖) := by
        rw [h5, hnorm_rhs n]
        calc CircleSobolev.weight 2 n * (1 + |(n : ℝ)|) ^ 3 * ‖θ.1.coeff n‖
            ≤ CircleSobolev.weight 2 n * (8 * |(n : ℝ)| ^ 3) * ‖θ.1.coeff n‖ := by
              gcongr
              exact CircleSobolev.weight_nonneg 2 n
          _ = 8 * (CircleSobolev.weight 2 n * (|(n : ℝ)| ^ 3 * ‖θ.1.coeff n‖)) := by ring
      calc (CircleSobolev.weight 5 n * ‖θ.1.coeff n‖) ^ 2
          ≤ (8 * (CircleSobolev.weight 2 n * ‖rhs.coeff n‖)) ^ 2 := pow_le_pow_left₀
            (mul_nonneg (CircleSobolev.weight_nonneg 5 n) (norm_nonneg _)) hpt 2
        _ = 64 * (CircleSobolev.weight 2 n * ‖rhs.coeff n‖) ^ 2 := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hsum : Summable fun n : ℤ ↦ (CircleSobolev.weight 5 n * ‖θ.1.coeff n‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound
      (((CircleSobolev.hasSum_sq_weight_mul_norm_coeff θ.1).summable.mul_left 64).add
        ((CircleSobolev.hasSum_sq_weight_mul_norm_coeff rhs).summable.mul_left 64))
  refine ⟨⟨θ.1.coeff, (CircleSobolev.memℓp_weight_smul_iff _).2 hsum⟩, ?_⟩
  apply CircleSobolev.ext
  ext n
  simp [CircleSobolev.coeff_inclusion]

private lemma real_toContinuousMap_eq (s : ℝ) (hs : 1 / 2 < s) (a : CircleSobolev s ℂ)
    (ha : a.IsReal) (σ : ℝ) :
    CircleSobolev.toContinuousMap (2 * Real.pi) hs a (σ : AddCircle (2 * Real.pi)) =
      ((CircleSobolev.toContinuousMap (2 * Real.pi) hs a (σ : AddCircle (2 * Real.pi))).re : ℂ) :=
  Complex.ext rfl
    ((CircleSobolev.isReal_iff_forall_toContinuousMap_im_eq_zero (2 * Real.pi) hs a).1 ha
      (σ : AddCircle (2 * Real.pi)))

private lemma continuous_evalRealDeriv3_and_hasDerivAt (θ : H3Odd) (rhs : CircleSobolev 2 ℂ)
    (hrhs : (deriv3H3Odd θ).1 = CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) rhs) :
    let θ''' : ℝ → ℝ := fun σ ↦
      (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out rhs
        (σ : AddCircle (2 * Real.pi))).re
    Continuous θ''' ∧ (∀ σ : ℝ, HasDerivAt (evalRealDeriv2 θ) (θ''' σ) σ) ∧
      ContDiff ℝ 3 (evalReal θ) := by
  intro θ'''
  obtain ⟨θ₅, hθ₅⟩ := circleSobolev_five_of_deriv3_mem_two θ rhs hrhs
  let d₁ : CircleSobolev 4 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (4 : ℝ) + 1 ≤ 5 by norm_num) θ₅
  let d₂ : CircleSobolev 3 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (3 : ℝ) + 1 ≤ 4 by norm_num) d₁
  let d₃ : CircleSobolev 2 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (2 : ℝ) + 1 ≤ 3 by norm_num) d₂
  have hd₂_eq : CircleSobolev.inclusion (show (1 : ℝ) ≤ 3 by norm_num) d₂ =
      CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
        (derivH3Odd θ).1 := by
    apply CircleSobolev.ext
    ext n
    have hθ_c : θ₅.coeff n = θ.1.coeff n := by
      simpa [CircleSobolev.coeff_inclusion] using
        congrArg (fun a : CircleSobolev 3 ℂ ↦ a.coeff n) hθ₅
    simp only [d₂, d₁, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative,
      coe_derivH3Odd, smul_eq_mul, hθ_c]
  have hd₃_eq : d₃ = rhs := by
    apply CircleSobolev.ext
    ext n
    have hθ_c : θ₅.coeff n = θ.1.coeff n := by
      simpa [CircleSobolev.coeff_inclusion] using
        congrArg (fun a : CircleSobolev 3 ℂ ↦ a.coeff n) hθ₅
    have hrhs_c : rhs.coeff n = (deriv3H3Odd θ).1.coeff n := by
      simpa [CircleSobolev.coeff_inclusion] using
        congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff n) hrhs.symm
    simp only [d₃, d₂, d₁, CircleSobolev.coeff_derivative, smul_eq_mul, hθ_c, hrhs_c,
      coe_deriv3H3Odd]
  have hcont : Continuous θ''' :=
    Complex.continuous_re.comp
      ((CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out rhs).continuous.comp
        (AddCircle.continuous_mk' (2 * Real.pi)))
  have hderiv3 : ∀ σ : ℝ, HasDerivAt (evalRealDeriv2 θ) (θ''' σ) σ := fun σ ↦ by
    have hd := CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi)
      (show (1 / 2 : ℝ) < 2 by norm_num) (show (2 : ℝ) + 1 ≤ 3 by norm_num) d₂ σ
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hd
    convert hre using 1
    · ext y
      have hinc := CircleSobolev.toContinuousMap_inclusion (2 * Real.pi)
        (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) ≤ 3 by norm_num) d₂
      have hinc_pt := DFunLike.congr_fun hinc (y : AddCircle (2 * Real.pi))
      rw [evalRealDeriv2_apply, ← hd₂_eq]
      exact congrArg Complex.re hinc_pt
    · change (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out rhs
          (σ : AddCircle (2 * Real.pi))).re =
        (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out d₃
          (σ : AddCircle (2 * Real.pi))).re
      rw [hd₃_eq]
  have hcd3 : ContDiff ℝ 3 (evalReal θ) := by
    have hd1 : Differentiable ℝ (evalReal θ) := fun σ ↦ (hasDerivAt_evalReal θ σ).differentiableAt
    have hd2 : Differentiable ℝ (evalRealDeriv θ) :=
      fun σ ↦ (hasDerivAt_evalRealDeriv θ σ).differentiableAt
    have hd3 : Differentiable ℝ (evalRealDeriv2 θ) := fun σ ↦ (hderiv3 σ).differentiableAt
    have he1 : deriv (evalReal θ) = evalRealDeriv θ :=
      funext fun σ ↦ (hasDerivAt_evalReal θ σ).deriv
    have he2 : deriv (evalRealDeriv θ) = evalRealDeriv2 θ :=
      funext fun σ ↦ (hasDerivAt_evalRealDeriv θ σ).deriv
    have he3 : deriv (evalRealDeriv2 θ) = θ''' :=
      funext fun σ ↦ (hderiv3 σ).deriv
    rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hd1, by simp, ?_⟩
    rw [he1, show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hd2, by simp, ?_⟩
    rw [he2, contDiff_one_iff_deriv]
    exact ⟨hd3, by rw [he3]; exact hcont⟩
  exact ⟨hcont, hderiv3, hcd3⟩

private lemma toContinuousMap_single_real (r : ℝ) (σ : ℝ) :
    (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out
      (CircleSobolev.single (s := 2) 0 (r : ℂ)) (σ : AddCircle (2 * Real.pi))).re = r := by
  simp

private lemma toContinuousMap_derivH3Odd_real (θ : H3Odd) (σ : ℝ) :
    (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out
      (derivH3Odd θ).1 (σ : AddCircle (2 * Real.pi))).re = evalRealDeriv θ σ := by
  simp [evalRealDeriv_apply]

private lemma toContinuousMap_mulH2Even_sq_real (θ : H3Odd) (σ : ℝ) :
    (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out
      (mulH2Even (derivH3Odd θ) (derivH3Odd θ)).1 (σ : AddCircle (2 * Real.pi))).re =
      evalRealDeriv θ σ ^ 2 := by
  have hreal := real_toContinuousMap_eq 2 instFactHalfLtTwoReg.out (derivH3Odd θ).1
    (derivH3Odd θ).2.1 σ
  rw [toContinuousMap_mulH2Even, hreal]
  simp [evalRealDeriv_apply, pow_two]

private lemma toContinuousMap_mulH2Even_cube_real (θ : H3Odd) (σ : ℝ) :
    (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out
      (mulH2Even (derivH3Odd θ) (mulH2Even (derivH3Odd θ) (derivH3Odd θ))).1
        (σ : AddCircle (2 * Real.pi))).re =
      evalRealDeriv θ σ ^ 3 := by
  have hreal1 := real_toContinuousMap_eq 2 instFactHalfLtTwoReg.out (derivH3Odd θ).1
    (derivH3Odd θ).2.1 σ
  have hreal2 := real_toContinuousMap_eq 2 instFactHalfLtTwoReg.out
    (mulH2Even (derivH3Odd θ) (derivH3Odd θ)).1
    (mulH2Even (derivH3Odd θ) (derivH3Odd θ)).2.1 σ
  rw [toContinuousMap_mulH2Even, hreal1, hreal2, toContinuousMap_mulH2Even_sq_real θ σ]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← evalRealDeriv_apply]
  ring

private lemma toContinuousMap_cos_real (θ : H3Odd) (σ : ℝ) :
    (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out
      (CircleSobolev.inclusion (show (2 : ℝ) ≤ 3 by norm_num)
        (CircleSobolev.nemytskii Complex.cos θ.1)) (σ : AddCircle (2 * Real.pi))).re =
      Real.cos (evalReal θ σ) := by
  have hinc := CircleSobolev.toContinuousMap_inclusion (2 * Real.pi)
    (show (1 / 2 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≤ 3 by norm_num)
    (CircleSobolev.nemytskii Complex.cos θ.1)
  rw [DFunLike.congr_fun hinc (σ : AddCircle (2 * Real.pi))]
  have hreal := real_toContinuousMap_eq 3 instFactHalfLtThreeBoot.out θ.1 θ.2.1 σ
  rw [CircleSobolev.toContinuousMap_nemytskii (2 * Real.pi) isOpen_univ
    Complex.differentiable_cos.differentiableOn (fun _ ↦ Set.mem_univ _), hreal,
    ← Complex.ofReal_cos, Complex.ofReal_re, evalReal_apply]

private lemma classical_traveling_curve_of_rhs {β : ℝ} {θ : H3Odd} (hmean : 0 < meanCos θ)
    (rhs : CircleSobolev 2 ℂ)
    (hrhs : (deriv3H3Odd θ).1 = CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) rhs)
    {P : ℝ → Prop}
    (hP : ∀ σ,
      deriv (evalReal θ) = evalRealDeriv θ →
      deriv (deriv (deriv (evalReal θ))) σ =
        (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out rhs
          (σ : AddCircle (2 * Real.pi))).re →
      deriv (fun u ↦ deriv (fun w ↦ deriv (evalReal θ) w / curveArclengthElem (evalReal θ)) u /
          curveArclengthElem (evalReal θ)) σ / curveArclengthElem (evalReal θ) =
        (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out rhs
          (σ : AddCircle (2 * Real.pi))).re / curveArclengthElem (evalReal θ) ^ 3 →
      P σ) :
    ContDiff ℝ 3 (evalReal θ) ∧
      0 < curveArclengthElem (evalReal θ) ∧
      0 < curveLength (evalReal θ) ∧
      curveLength (evalReal θ) =
        4 * Real.pi ^ 2 / ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ u) ∧
      (∀ σ t,
        reconstructX (evalReal θ) (σ + 2 * Real.pi) = reconstructX (evalReal θ) σ + 2 * Real.pi ∧
          reconstructY (evalReal θ) β (σ + 2 * Real.pi) t = reconstructY (evalReal θ) β σ t) ∧
      (∀ σ t,
        HasDerivAt (fun τ ↦ (reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ τ))
          ((-β * Real.cos (evalReal θ σ)) • unitNormal (evalReal θ σ) +
            (-β * Real.sin (evalReal θ σ)) • unitTangent (evalReal θ σ)) t) ∧
      (∀ σ, P σ) := by
  let θfn := evalReal θ
  let sσ := curveArclengthElem θfn
  have hinv : sσ⁻¹ = meanCos θ := inv_curveArclengthElem_eq_meanCos θ
  have hsσ_pos : 0 < sσ := by
    rw [← inv_inv sσ, hinv]
    exact inv_pos.mpr hmean
  have hL_pos : 0 < curveLength θfn := mul_pos Real.two_pi_pos hsσ_pos
  have hcos_ne : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (θfn u) ≠ 0 := by
    have hm := meanCos_eq_integral θ
    intro h0
    rw [h0, mul_zero] at hm
    exact hmean.ne' hm
  obtain ⟨_, hderiv3, hcd3⟩ := continuous_evalRealDeriv3_and_hasDerivAt θ rhs hrhs
  have hθ'_eq : deriv θfn = evalRealDeriv θ :=
    funext fun u ↦ (hasDerivAt_evalReal θ u).deriv
  have hθ''_eq : deriv (deriv θfn) = evalRealDeriv2 θ := by
    rw [hθ'_eq]
    exact funext fun u ↦ (hasDerivAt_evalRealDeriv θ u).deriv
  refine ⟨hcd3, hsσ_pos, hL_pos, curveLength_eq_four_pi_sq_div θfn, ?_, ?_, ?_⟩
  · intro σ t
    exact ⟨reconstructX_add_two_pi (evalReal θ).continuous (periodic_evalReal θ) hcos_ne σ,
      reconstructY_add_two_pi_of_odd (evalReal θ).continuous (periodic_evalReal θ)
        (evalReal_neg θ) β σ t⟩
  · intro σ t
    exact hasDerivAt_reconstruct_time θfn β σ t
  · intro σ
    have hθ'''_eq : deriv (deriv (deriv θfn)) σ =
        (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out rhs
          (σ : AddCircle (2 * Real.pi))).re := by
      rw [hθ''_eq]
      exact (hderiv3 σ).deriv
    have hcurv := hasDerivAt_arclengthCurvature_second (hasDerivAt_evalReal θ)
      (hasDerivAt_evalRealDeriv θ) (hderiv3 σ) (sσ := sσ)
    exact hP σ hθ'_eq hθ'''_eq hcurv.2

/-- Classical $C^3$ traveling-wave reconstruction for the linear normal-velocity model: every
$H^3_{\mathrm{odd}} \times \mathbb{R}$ solution $(\theta, \beta)$ of
`linModelMap α (θ, β) = 0` with `0 < meanCos θ` defines a $C^3$, $2\pi$-periodic odd
tangent-angle profile `evalReal θ` whose reconstructed interface
`(reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ t)` has positive period length
$L = 4\pi^2 / \int_0^{2\pi} \cos(\theta(\sigma))\,d\sigma$, satisfies horizontal
quasi-periodicity, vertical periodicity, normal/tangential velocity decomposition, and both the
curvature and normalized-arclength forms of the linear coordinate-free PDE pointwise for all
$(\sigma, t) \in \mathbb{R} \times \mathbb{R}$. -/
theorem linModel_classical_traveling_curve {α β : ℝ} {θ : H3Odd}
    (hmean : 0 < meanCos θ) (hsol : linModelMap α (θ, β) = 0) :
    ContDiff ℝ 3 (evalReal θ) ∧
      0 < curveArclengthElem (evalReal θ) ∧
      0 < curveLength (evalReal θ) ∧
      curveLength (evalReal θ) =
        4 * Real.pi ^ 2 / ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ u) ∧
      (∀ σ t,
        reconstructX (evalReal θ) (σ + 2 * Real.pi) = reconstructX (evalReal θ) σ + 2 * Real.pi ∧
          reconstructY (evalReal θ) β (σ + 2 * Real.pi) t = reconstructY (evalReal θ) β σ t) ∧
      (∀ σ t,
        HasDerivAt (fun τ ↦ (reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ τ))
          ((-β * Real.cos (evalReal θ σ)) • unitNormal (evalReal θ σ) +
            (-β * Real.sin (evalReal θ σ)) • unitTangent (evalReal θ σ)) t) ∧
      (∀ σ,
        (let sσ := curveArclengthElem (evalReal θ);
         let L := curveLength (evalReal θ);
         let κ : ℝ → ℝ := fun u ↦ deriv (evalReal θ) u / sσ;
         let κs : ℝ → ℝ := fun u ↦ deriv κ u / sσ;
         let κss : ℝ → ℝ := fun u ↦ deriv κs u / sσ;
         -(-β * Real.cos (evalReal θ σ)) = linNormalVelRHS α (κ σ) (κss σ) ∧
           β * Real.cos (evalReal θ σ) =
             1 + (α - 1) * (2 * Real.pi / L) * deriv (evalReal θ) σ +
               4 * ((2 * Real.pi) ^ 3 / L ^ 3) * deriv (deriv (deriv (evalReal θ))) σ)) := by
  let θfn := evalReal θ
  let sσ := curveArclengthElem θfn
  let L := curveLength θfn
  have hinv : sσ⁻¹ = meanCos θ := inv_curveArclengthElem_eq_meanCos θ
  let c₀ : ℝ := (4 * meanCos θ ^ 3)⁻¹
  have hc₀_ne : 4 * meanCos θ ^ 3 ≠ 0 := by positivity
  let rhs : CircleSobolev 2 ℂ :=
    (c₀ : ℂ) • ((β : ℂ) • CircleSobolev.inclusion (show (2 : ℝ) ≤ 3 by norm_num)
        (CircleSobolev.nemytskii Complex.cos θ.1) -
      CircleSobolev.single 0 ((1 : ℝ) : ℂ) -
      (((α - 1) * meanCos θ : ℝ) : ℂ) • (derivH3Odd θ).1)
  have hrhs : (deriv3H3Odd θ).1 = CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) rhs := by
    have hL0 : ((linModelMap α (θ, β) : L2Even) : CircleSobolev 0 ℂ) = 0 := by rw [hsol]; rfl
    rw [linModelMap_def] at hL0
    have hs1 : (α - 1) / sσ = (α - 1) * meanCos θ := by rw [div_eq_mul_inv, hinv]
    have hsd : 4 / sσ ^ 3 = 4 * meanCos θ ^ 3 := by rw [div_eq_mul_inv, ← inv_pow, hinv]
    change ((constL2Even 1 + ((α - 1) / sσ) • derivH3OddToL2 θ + (4 / sσ ^ 3) • deriv3H3Odd θ -
      β • cosH3Odd θ : L2Even) : CircleSobolev 0 ℂ) = 0 at hL0
    rw [hs1, hsd] at hL0
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, coe_constL2Even,
      coe_derivH3OddToL2, coe_cosH3Odd] at hL0
    apply CircleSobolev.ext
    ext n
    have hn := congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff n) hL0
    simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_add, CircleSobolev.coeff_real_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, CircleSobolev.coeff_zero, Pi.zero_apply,
      CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative,
      CircleSobolev.coeff_single, Pi.single_apply, Complex.real_smul, smul_eq_mul] at hn
    simp only [rhs, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_smul,
      CircleSobolev.coeff_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      coe_derivH3Odd, CircleSobolev.coeff_derivative,
      CircleSobolev.coeff_single, Pi.single_apply]
    have hc4C : (4 * (meanCos θ : ℂ) ^ 3) ≠ 0 := by exact_mod_cast hc₀_ne
    have heq_c : ((c₀ : ℝ) : ℂ) = (4 * (meanCos θ : ℂ) ^ 3)⁻¹ := by
      simp only [c₀]
      push_cast
      rfl
    rw [heq_c]
    push_cast at hn ⊢
    have hmul : (4 * (meanCos θ : ℂ) ^ 3) * (deriv3H3Odd θ).1.coeff n =
        (β : ℂ) * (CircleSobolev.nemytskii Complex.cos θ.1).coeff n -
          (if n = 0 then 1 else 0) -
          ((α : ℂ) - 1) * (meanCos θ : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (2 * (Real.pi : ℂ)) * θ.1.coeff n) := by
      linear_combination hn
    calc (deriv3H3Odd θ).1.coeff n
        = (4 * (meanCos θ : ℂ) ^ 3)⁻¹ *
            ((4 * (meanCos θ : ℂ) ^ 3) * (deriv3H3Odd θ).1.coeff n) :=
          (inv_mul_cancel_left₀ hc4C _).symm
      _ = _ := by rw [hmul]
  refine classical_traveling_curve_of_rhs hmean rhs hrhs fun σ hθ'_eq hθ'''_eq hκss_eq ↦ ?_
  have hrhs_pt :
      (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out rhs
        (σ : AddCircle (2 * Real.pi))).re =
        c₀ * (β * Real.cos (θfn σ) - 1 - (α - 1) * meanCos θ * evalRealDeriv θ σ) := by
    simp only [rhs]
    rw [map_smul, ContinuousMap.smul_apply, map_sub, ContinuousMap.sub_apply, map_sub,
      ContinuousMap.sub_apply, map_smul, ContinuousMap.smul_apply,
      map_smul, ContinuousMap.smul_apply]
    simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [toContinuousMap_cos_real θ σ, toContinuousMap_single_real 1 σ,
      toContinuousMap_derivH3Odd_real θ σ]
  have h2piL : 2 * Real.pi / L = meanCos θ := by
    rw [show L = 2 * Real.pi * sσ from curveLength_def θfn, ← hinv]
    have h2pi_ne : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [h2pi_ne]
  have hstanding : β * Real.cos (θfn σ) =
      1 + (α - 1) * (2 * Real.pi / L) * deriv θfn σ +
        4 * ((2 * Real.pi) ^ 3 / L ^ 3) * deriv (deriv (deriv θfn)) σ := by
    rw [hθ'''_eq, hθ'_eq, hrhs_pt, h2piL, show (2 * Real.pi) ^ 3 / L ^ 3 = meanCos θ ^ 3 by
      rw [← div_pow, h2piL]]
    set R := β * Real.cos (θfn σ) - 1 - (α - 1) * meanCos θ * evalRealDeriv θ σ
    have hc_prod : 4 * meanCos θ ^ 3 * (c₀ * R) = R := by
      simp only [c₀]
      exact mul_inv_cancel_left₀ hc₀_ne R
    rw [hc_prod]
    ring
  have hsσ_L : sσ = L / (2 * Real.pi) := (curveLength_div_two_pi θfn).symm
  have heq_stand : -(-β * Real.cos (θfn σ)) =
      linNormalVelRHS α (deriv θfn σ / (L / (2 * Real.pi)))
        (deriv (deriv (deriv θfn)) σ / (L / (2 * Real.pi)) ^ 3) :=
    (linNormalVelRHS_eq_standingLinModel (α := α) (β := β) (L := L)
      (θ := θfn σ) (θσ := deriv θfn σ) (θσσσ := deriv (deriv (deriv θfn)) σ)).mpr hstanding
  rw [← hsσ_L] at heq_stand
  refine ⟨?_, hstanding⟩
  dsimp only
  rw [hκss_eq, ← hθ'''_eq]
  exact heq_stand

private lemma nonlinGen_deriv3_rhs {α β : ℝ} {θ : H3Odd} (hmean : 0 < meanCos θ) (hα : α < -3)
    {qval : ℝ}
    (hsol : constL2Even 1 + ((α - 1) / curveArclengthElem (evalReal θ)) • derivH3OddToL2 θ +
        (qval / curveArclengthElem (evalReal θ) ^ 2) •
          inclH2EvenToL2 (mulH2Even (derivH3Odd θ) (derivH3Odd θ)) +
        ((2 * α + 5 * α ^ 2 - α ^ 3 / 3) / curveArclengthElem (evalReal θ) ^ 3) •
          inclH2EvenToL2 (mulH2Even (derivH3Odd θ) (mulH2Even (derivH3Odd θ) (derivH3Odd θ))) +
        ((α ^ 2 * (α + 3)) / curveArclengthElem (evalReal θ) ^ 3) • deriv3H3Odd θ -
        β • cosH3Odd θ = 0) :
    ∃ rhs : CircleSobolev 2 ℂ,
      (deriv3H3Odd θ).1 = CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) rhs ∧
      ∀ σ : ℝ,
        (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtTwoReg.out rhs
          (σ : AddCircle (2 * Real.pi))).re =
        (α ^ 2 * (α + 3) * meanCos θ ^ 3)⁻¹ *
          (β * Real.cos (evalReal θ σ) - 1 - (α - 1) * meanCos θ * evalRealDeriv θ σ -
            qval * meanCos θ ^ 2 * evalRealDeriv θ σ ^ 2 -
            (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * meanCos θ ^ 3 * evalRealDeriv θ σ ^ 3) := by
  have hinv : (curveArclengthElem (evalReal θ))⁻¹ = meanCos θ := inv_curveArclengthElem_eq_meanCos θ
  have hc₃_ne : α ^ 2 * (α + 3) * meanCos θ ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith)) (pow_ne_zero 3 hmean.ne')
  let c₀ : ℝ := (α ^ 2 * (α + 3) * meanCos θ ^ 3)⁻¹
  let θσ2_2 : CircleSobolev 2 ℂ := (mulH2Even (derivH3Odd θ) (derivH3Odd θ)).1
  let θσ3_2 : CircleSobolev 2 ℂ :=
    (mulH2Even (derivH3Odd θ) (mulH2Even (derivH3Odd θ) (derivH3Odd θ))).1
  let rhs : CircleSobolev 2 ℂ :=
    (c₀ : ℂ) • ((β : ℂ) • CircleSobolev.inclusion (show (2 : ℝ) ≤ 3 by norm_num)
        (CircleSobolev.nemytskii Complex.cos θ.1) -
      CircleSobolev.single 0 ((1 : ℝ) : ℂ) -
      (((α - 1) * meanCos θ : ℝ) : ℂ) • (derivH3Odd θ).1 -
      ((qval * meanCos θ ^ 2 : ℝ) : ℂ) • θσ2_2 -
      (((2 * α + 5 * α ^ 2 - α ^ 3 / 3) * meanCos θ ^ 3 : ℝ) : ℂ) • θσ3_2)
  refine ⟨rhs, ?_, fun σ ↦ ?_⟩
  · have hL0 : ((constL2Even 1 + ((α - 1) / curveArclengthElem (evalReal θ)) • derivH3OddToL2 θ +
        (qval / curveArclengthElem (evalReal θ) ^ 2) •
          inclH2EvenToL2 (mulH2Even (derivH3Odd θ) (derivH3Odd θ)) +
        ((2 * α + 5 * α ^ 2 - α ^ 3 / 3) / curveArclengthElem (evalReal θ) ^ 3) •
          inclH2EvenToL2 (mulH2Even (derivH3Odd θ) (mulH2Even (derivH3Odd θ) (derivH3Odd θ))) +
        ((α ^ 2 * (α + 3)) / curveArclengthElem (evalReal θ) ^ 3) • deriv3H3Odd θ -
        β • cosH3Odd θ : L2Even) : CircleSobolev 0 ℂ) = 0 := by rw [hsol]; rfl
    have hs1 : (α - 1) / curveArclengthElem (evalReal θ) = (α - 1) * meanCos θ := by
      rw [div_eq_mul_inv, hinv]
    have hs2 : qval / curveArclengthElem (evalReal θ) ^ 2 = qval * meanCos θ ^ 2 := by
      rw [div_eq_mul_inv, ← inv_pow, hinv]
    have hs3 : (2 * α + 5 * α ^ 2 - α ^ 3 / 3) / curveArclengthElem (evalReal θ) ^ 3 =
        (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * meanCos θ ^ 3 := by rw [div_eq_mul_inv, ← inv_pow, hinv]
    have hsd : (α ^ 2 * (α + 3)) / curveArclengthElem (evalReal θ) ^ 3 =
        α ^ 2 * (α + 3) * meanCos θ ^ 3 := by rw [div_eq_mul_inv, ← inv_pow, hinv]
    rw [hs1, hs2, hs3, hsd] at hL0
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, coe_constL2Even,
      coe_derivH3OddToL2, coe_inclH2EvenToL2, coe_cosH3Odd] at hL0
    apply CircleSobolev.ext; ext n
    have hn := congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff n) hL0
    simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_add, CircleSobolev.coeff_real_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, CircleSobolev.coeff_zero, Pi.zero_apply,
      CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative,
      CircleSobolev.coeff_single, Pi.single_apply, Complex.real_smul, smul_eq_mul] at hn
    simp only [rhs, θσ2_2, θσ3_2, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_smul,
      CircleSobolev.coeff_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, coe_derivH3Odd,
      CircleSobolev.coeff_derivative, CircleSobolev.coeff_single, Pi.single_apply]
    have hc4C : (α : ℂ) ^ 2 * ((α : ℂ) + 3) * (meanCos θ : ℂ) ^ 3 ≠ 0 := by exact_mod_cast hc₃_ne
    have heq_c : ((c₀ : ℝ) : ℂ) = ((α : ℂ) ^ 2 * ((α : ℂ) + 3) * (meanCos θ : ℂ) ^ 3)⁻¹ := by
      simp only [c₀]; push_cast; rfl
    rw [heq_c]; push_cast at hn ⊢
    have hmul : ((α : ℂ) ^ 2 * ((α : ℂ) + 3) * (meanCos θ : ℂ) ^ 3) * (deriv3H3Odd θ).1.coeff n =
        (β : ℂ) * (CircleSobolev.nemytskii Complex.cos θ.1).coeff n -
          (if n = 0 then 1 else 0) -
          ((α : ℂ) - 1) * (meanCos θ : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (2 * (Real.pi : ℂ)) * θ.1.coeff n) -
          (qval : ℂ) * (meanCos θ : ℂ) ^ 2 * θσ2_2.coeff n -
          (2 * (α : ℂ) + 5 * (α : ℂ) ^ 2 - (α : ℂ) ^ 3 / 3) * (meanCos θ : ℂ) ^ 3 *
            θσ3_2.coeff n := by simp only [θσ2_2, θσ3_2]; linear_combination hn
    calc (deriv3H3Odd θ).1.coeff n
        = ((α : ℂ) ^ 2 * ((α : ℂ) + 3) * (meanCos θ : ℂ) ^ 3)⁻¹ *
            (((α : ℂ) ^ 2 * ((α : ℂ) + 3) * (meanCos θ : ℂ) ^ 3) *
              (deriv3H3Odd θ).1.coeff n) := (inv_mul_cancel_left₀ hc4C _).symm
      _ = _ := by rw [hmul]
  · simp only [rhs, c₀, θσ2_2, θσ3_2]
    rw [map_smul, ContinuousMap.smul_apply, map_sub, ContinuousMap.sub_apply, map_sub,
      ContinuousMap.sub_apply, map_sub, ContinuousMap.sub_apply, map_sub, ContinuousMap.sub_apply,
      map_smul, ContinuousMap.smul_apply, map_smul, ContinuousMap.smul_apply,
      map_smul, ContinuousMap.smul_apply, map_smul, ContinuousMap.smul_apply]
    simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [toContinuousMap_cos_real θ σ, toContinuousMap_single_real 1 σ,
      toContinuousMap_derivH3Odd_real θ σ, toContinuousMap_mulH2Even_sq_real θ σ,
      toContinuousMap_mulH2Even_cube_real θ σ]

/-- Classical $C^3$ traveling-wave reconstruction for the nonlinear normal-velocity model (with
quadratic curvature coefficient $1 + \alpha / 2$): every $H^3_{\mathrm{odd}} \times \mathbb{R}$
solution $(\theta, \beta)$ of `nonlinModelMap α (θ, β) = 0` with `0 < meanCos θ` and `α < -3`
defines a $C^3$, $2\pi$-periodic odd tangent-angle profile `evalReal θ` whose reconstructed
interface `(reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ t)` satisfies horizontal
quasi-periodicity, vertical periodicity, the period-length relation, normal/tangential velocity
decomposition, and both the curvature and normalized-arclength forms of the nonlinear
coordinate-free PDE pointwise for all $(\sigma, t) \in \mathbb{R} \times \mathbb{R}$. -/
theorem nonlinModel_classical_traveling_curve {α β : ℝ} {θ : H3Odd}
    (hmean : 0 < meanCos θ) (hα : α < -3) (hsol : nonlinModelMap α (θ, β) = 0) :
    ContDiff ℝ 3 (evalReal θ) ∧
      0 < curveArclengthElem (evalReal θ) ∧
      0 < curveLength (evalReal θ) ∧
      curveLength (evalReal θ) =
        4 * Real.pi ^ 2 / ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ u) ∧
      (∀ σ t,
        reconstructX (evalReal θ) (σ + 2 * Real.pi) = reconstructX (evalReal θ) σ + 2 * Real.pi ∧
          reconstructY (evalReal θ) β (σ + 2 * Real.pi) t = reconstructY (evalReal θ) β σ t) ∧
      (∀ σ t,
        HasDerivAt (fun τ ↦ (reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ τ))
          ((-β * Real.cos (evalReal θ σ)) • unitNormal (evalReal θ σ) +
            (-β * Real.sin (evalReal θ σ)) • unitTangent (evalReal θ σ)) t) ∧
      (∀ σ,
        (let sσ := curveArclengthElem (evalReal θ);
         let L := curveLength (evalReal θ);
         let κ : ℝ → ℝ := fun u ↦ deriv (evalReal θ) u / sσ;
         let κs : ℝ → ℝ := fun u ↦ deriv κ u / sσ;
         let κss : ℝ → ℝ := fun u ↦ deriv κs u / sσ;
         -(-β * Real.cos (evalReal θ σ)) = nonlinNormalVelRHS α (κ σ) (κss σ) ∧
           β * Real.cos (evalReal θ σ) =
             1 + (α - 1) * (2 * Real.pi / L) * deriv (evalReal θ) σ +
               α ^ 2 * (α + 3) * ((2 * Real.pi) ^ 3 / L ^ 3) *
                 deriv (deriv (deriv (evalReal θ))) σ +
               (1 + α / 2) * κ σ ^ 2 +
               (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * κ σ ^ 3)) := by
  let θfn := evalReal θ
  let sσ := curveArclengthElem θfn
  let L := curveLength θfn
  have hinv : sσ⁻¹ = meanCos θ := inv_curveArclengthElem_eq_meanCos θ
  have hc₃_ne : α ^ 2 * (α + 3) * meanCos θ ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith)) (pow_ne_zero 3 hmean.ne')
  have hsol' := hsol; rw [nonlinModelMap_def] at hsol'
  obtain ⟨rhs, hrhs, hrhs_pt⟩ :=
    nonlinGen_deriv3_rhs (β := β) (qval := 1 + α / 2) hmean hα hsol'
  refine classical_traveling_curve_of_rhs hmean rhs hrhs fun σ hθ'_eq hθ'''_eq hκss_eq ↦ ?_
  have h2piL : 2 * Real.pi / L = meanCos θ := by
    rw [show L = 2 * Real.pi * sσ from curveLength_def θfn, ← hinv]
    field_simp [Real.two_pi_pos.ne']
  have hstanding : β * Real.cos (θfn σ) =
      1 + (α - 1) * (2 * Real.pi / L) * deriv θfn σ +
        α ^ 2 * (α + 3) * ((2 * Real.pi) ^ 3 / L ^ 3) * deriv (deriv (deriv θfn)) σ +
        (1 + α / 2) * (deriv θfn σ / sσ) ^ 2 +
        (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * (deriv θfn σ / sσ) ^ 3 := by
    rw [hθ'''_eq, hθ'_eq, hrhs_pt σ, h2piL,
      show (2 * Real.pi) ^ 3 / L ^ 3 = meanCos θ ^ 3 by rw [← div_pow, h2piL],
      show evalRealDeriv θ σ / sσ = evalRealDeriv θ σ * meanCos θ by rw [div_eq_mul_inv, hinv],
      mul_inv_cancel_left₀ hc₃_ne]
    ring
  have hsσ_L : sσ = L / (2 * Real.pi) := (curveLength_div_two_pi θfn).symm
  have heq_stand : -(-β * Real.cos (θfn σ)) =
      nonlinNormalVelRHS α (deriv θfn σ / (L / (2 * Real.pi)))
        (deriv (deriv (deriv θfn)) σ / (L / (2 * Real.pi)) ^ 3) :=
    (nonlinNormalVelRHS_eq_standingNonLinModel (α := α) (β := β) (L := L)
      (θ := θfn σ) (θσ := deriv θfn σ) (θσσσ := deriv (deriv (deriv θfn)) σ)).mpr
      (by simpa only [hsσ_L] using hstanding)
  rw [← hsσ_L] at heq_stand
  refine ⟨?_, hstanding⟩
  dsimp only; rw [hκss_eq, ← hθ'''_eq]; exact heq_stand

/-- Classical $C^3$ traveling-wave reconstruction for the recast nonlinear normal-velocity model
(with quadratic curvature coefficient $1 + \alpha^2 / 2$): every
$H^3_{\mathrm{odd}} \times \mathbb{R}$ solution $(\theta, \beta)$ of
`nonlinRecastModelMap α (θ, β) = 0` with `0 < meanCos θ` and `α < -3` defines a $C^3$,
$2\pi$-periodic odd tangent-angle profile `evalReal θ` whose reconstructed interface
`(reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ t)` satisfies horizontal
quasi-periodicity, vertical periodicity, the period-length relation, normal/tangential velocity
decomposition, and both the curvature and tangent-angle forms of the recast nonlinear PDE pointwise
for all $(\sigma, t) \in \mathbb{R} \times \mathbb{R}$. -/
theorem nonlinRecastModel_classical_traveling_curve {α β : ℝ} {θ : H3Odd}
    (hmean : 0 < meanCos θ) (hα : α < -3) (hsol : nonlinRecastModelMap α (θ, β) = 0) :
    ContDiff ℝ 3 (evalReal θ) ∧
      0 < curveArclengthElem (evalReal θ) ∧
      0 < curveLength (evalReal θ) ∧
      curveLength (evalReal θ) =
        4 * Real.pi ^ 2 / ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ u) ∧
      (∀ σ t,
        reconstructX (evalReal θ) (σ + 2 * Real.pi) = reconstructX (evalReal θ) σ + 2 * Real.pi ∧
          reconstructY (evalReal θ) β (σ + 2 * Real.pi) t = reconstructY (evalReal θ) β σ t) ∧
      (∀ σ t,
        HasDerivAt (fun τ ↦ (reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ τ))
          ((-β * Real.cos (evalReal θ σ)) • unitNormal (evalReal θ σ) +
            (-β * Real.sin (evalReal θ σ)) • unitTangent (evalReal θ σ)) t) ∧
      (∀ σ,
        (let sσ := curveArclengthElem (evalReal θ);
         let κ : ℝ → ℝ := fun u ↦ deriv (evalReal θ) u / sσ;
         let κs : ℝ → ℝ := fun u ↦ deriv κ u / sσ;
         let κss : ℝ → ℝ := fun u ↦ deriv κs u / sσ;
         -(-β * Real.cos (evalReal θ σ)) = nonlinRecastRHS α (κ σ) (κss σ) ∧
           β * Real.cos (evalReal θ σ) =
             1 + (α - 1) * (deriv (evalReal θ) σ / sσ) +
               (1 + α ^ 2 / 2) * (deriv (evalReal θ) σ ^ 2 / sσ ^ 2) +
               (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * (deriv (evalReal θ) σ ^ 3 / sσ ^ 3) +
               α ^ 2 * (α + 3) * (deriv (deriv (deriv (evalReal θ))) σ / sσ ^ 3))) := by
  let θfn := evalReal θ
  let sσ := curveArclengthElem θfn
  have hinv : sσ⁻¹ = meanCos θ := inv_curveArclengthElem_eq_meanCos θ
  have hc₃_ne : α ^ 2 * (α + 3) * meanCos θ ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith)) (pow_ne_zero 3 hmean.ne')
  have hsol' := hsol; rw [nonlinRecastModelMap_def] at hsol'
  obtain ⟨rhs, hrhs, hrhs_pt⟩ :=
    nonlinGen_deriv3_rhs (β := β) (qval := 1 + α ^ 2 / 2) hmean hα hsol'
  refine classical_traveling_curve_of_rhs hmean rhs hrhs fun σ hθ'_eq hθ'''_eq hκss_eq ↦ ?_
  have hs1 : evalRealDeriv θ σ / sσ = evalRealDeriv θ σ * meanCos θ := by rw [div_eq_mul_inv, hinv]
  have hs2 : evalRealDeriv θ σ ^ 2 / sσ ^ 2 = evalRealDeriv θ σ ^ 2 * meanCos θ ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow, hinv]
  have hs3 : evalRealDeriv θ σ ^ 3 / sσ ^ 3 = evalRealDeriv θ σ ^ 3 * meanCos θ ^ 3 := by
    rw [div_eq_mul_inv, ← inv_pow, hinv]
  have hs_inv3 : (sσ ^ 3)⁻¹ = meanCos θ ^ 3 := by rw [← inv_pow, hinv]
  have hrecast : β * Real.cos (θfn σ) =
      1 + (α - 1) * (deriv θfn σ / sσ) +
        (1 + α ^ 2 / 2) * (deriv θfn σ ^ 2 / sσ ^ 2) +
        (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * (deriv θfn σ ^ 3 / sσ ^ 3) +
        α ^ 2 * (α + 3) * (deriv (deriv (deriv θfn)) σ / sσ ^ 3) := by
    rw [hθ'''_eq, hθ'_eq, hrhs_pt σ, hs1, hs2, hs3, div_eq_mul_inv _ (sσ ^ 3), hs_inv3]
    set R := β * Real.cos (evalReal θ σ) - 1 - (α - 1) * meanCos θ * evalRealDeriv θ σ -
      (1 + α ^ 2 / 2) * meanCos θ ^ 2 * evalRealDeriv θ σ ^ 2 -
      (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * meanCos θ ^ 3 * evalRealDeriv θ σ ^ 3
    have hc_prod : α ^ 2 * (α + 3) * ((α ^ 2 * (α + 3) * meanCos θ ^ 3)⁻¹ * R * meanCos θ ^ 3) =
        R := by
      calc α ^ 2 * (α + 3) * ((α ^ 2 * (α + 3) * meanCos θ ^ 3)⁻¹ * R * meanCos θ ^ 3)
          = (α ^ 2 * (α + 3) * meanCos θ ^ 3) *
              ((α ^ 2 * (α + 3) * meanCos θ ^ 3)⁻¹ * R) := by ring
        _ = R := mul_inv_cancel_left₀ hc₃_ne R
    rw [hc_prod]; ring
  have heq_recast : -(-β * Real.cos (θfn σ)) =
      nonlinRecastRHS α (deriv θfn σ / sσ) (deriv (deriv (deriv θfn)) σ / sσ ^ 3) :=
    (nonlinRecastRHS_eq_nonlinModelRecast (α := α) (U := -β * Real.cos (θfn σ)) (sσ := sσ)
      (θσ := deriv θfn σ) (θσσσ := deriv (deriv (deriv θfn)) σ)).mpr (by linarith)
  refine ⟨?_, hrecast⟩
  dsimp only; rw [hκss_eq, ← hθ'''_eq]; exact heq_recast

end RegularityBootstrap

end Papers.arxiv_2507_20918
end
