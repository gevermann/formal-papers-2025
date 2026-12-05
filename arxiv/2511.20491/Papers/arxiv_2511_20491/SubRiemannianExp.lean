module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2511_20491.OptimalControl

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory

import all TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

/-!
# Sub-Riemannian Problem `P_0`, Distance Bounds, and Exponential Map `Exp_0`

Formalization of the sub-Riemannian optimal control problem `P_0`, Riemannian-to-sub-Riemannian
distance comparisons, the sub-Riemannian exponential map `Exp_0`, and exact non-asymptotic
comparisons with `Exp_ε` from Section 10 (`\label{xt4}`–`\label{change}` and Subsection 10.1
coordinate identities) of Yu. Sachkov, *"Family of Riemannian problems on the Heisenberg group"*
(`arXiv:2511.20491v1`):

- Sub-Riemannian time-optimal control problem `P_0` (`subRiemannianControlSet`,
  `IsSubRiemannianAdmissible`, `IsSubRiemannianTimeOptimal`), inclusion of `P_0`-admissible
  trajectories into `P_ε`, Riemannian metric monotonicity `dist_heisenbergSpace_anti`, and
  Carnot–Carathéodory bounds `dist_heisenbergSpace_le_ccDist` and
  `ccDist_le_of_isSubRiemannianAdmissible`.
- Real-analytic sub-Riemannian exponential map `expZero` and `AddCircle`-quotiented `expZeroCircle`
  (`\label{xt4}`–`\label{xyzt4}`), horizontal admissibility `isSubRiemannianAdmissible_expZero`,
  Carnot–Carathéodory upper bound `ccDist_zero_expZero_le`, frequency-angle change of variables
  `subRiemannianFreq` and `riemannianAngle` (`\label{change}`), rotational equivariance under
  `Heisenberg.symmRot`, exact coordinate identities comparing `expEps` with `expZero`, and explicit
  uniform `O(ε²)` error bound `norm_expEpsCircle_sub_expZeroCircle_le`.

## Main declarations

- `Papers.«arxiv-2511.20491».subRiemannianControlSet`,
  `Papers.«arxiv-2511.20491».IsSubRiemannianAdmissible`,
  `Papers.«arxiv-2511.20491».IsSubRiemannianTimeOptimal`,
  `Papers.«arxiv-2511.20491».dist_heisenbergSpace_anti`,
  `Papers.«arxiv-2511.20491».dist_heisenbergSpace_le_ccDist`,
  `Papers.«arxiv-2511.20491».ccDist_le_of_isSubRiemannianAdmissible`.
- `Papers.«arxiv-2511.20491».expZero`, `Papers.«arxiv-2511.20491».expZeroCircle`,
  `Papers.«arxiv-2511.20491».isSubRiemannianAdmissible_expZero`,
  `Papers.«arxiv-2511.20491».ccDist_zero_expZero_le`,
  `Papers.«arxiv-2511.20491».subRiemannianFreq`, `Papers.«arxiv-2511.20491».riemannianAngle`,
  `Papers.«arxiv-2511.20491».expEps_fst_eq_cos_mul_expZero`,
  `Papers.«arxiv-2511.20491».expEps_snd_fst_eq_cos_mul_expZero`,
  `Papers.«arxiv-2511.20491».expEps_snd_snd_sub_expZero`,
  `Papers.«arxiv-2511.20491».norm_expEpsCircle_sub_expZeroCircle_le`.

## Source correspondence

- `riem_heis.tex`, Section 10 (eqs. (13)–(17) and exact coordinate identities of Subsection 10.1).
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### Sub-Riemannian Problem `P_0`, Metric Monotonicity, and Exponential Map `Exp_0` -/

section SubRiemannianProblemAndExp

/-- Horizontal control disk `U_0 = {(u₁, u₂) ∈ ℝ² | u₁² + u₂² ≤ 1}` in problem `P_0`. -/
def subRiemannianControlSet : Set (ℝ × ℝ) := {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1}

lemma subRiemannianControlSet_def : subRiemannianControlSet = {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1} := by rfl

@[simp, grind =] theorem mem_subRiemannianControlSet_iff {u : ℝ × ℝ} :
    u ∈ subRiemannianControlSet ↔ u.1 ^ 2 + u.2 ^ 2 ≤ 1 := by rfl

/-- Admissible horizontal trajectory `(q, u)` on `[0, t₁]` for the sub-Riemannian problem `P_0`
starting at `q(0) = 0` and steering to `q(t₁) = q₁`. -/
def IsSubRiemannianAdmissible (q : ℝ → ℝ × ℝ × ℝ) (u : ℝ → ℝ × ℝ) (q₁ : ℝ × ℝ × ℝ)
    (t₁ : ℝ) : Prop :=
  0 ≤ t₁ ∧ ContDiffOn ℝ 1 q (Icc 0 t₁) ∧ q 0 = 0 ∧ q t₁ = q₁ ∧
    (∀ t ∈ Icc 0 t₁, u t ∈ subRiemannianControlSet) ∧
    ∀ t ∈ Icc 0 t₁, derivWithin q (Icc 0 t₁) t =
      (u t).1 • frameX₁ (q t) + (u t).2 • frameX₂ (q t)

lemma isSubRiemannianAdmissible_def (q : ℝ → ℝ × ℝ × ℝ) (u : ℝ → ℝ × ℝ) (q₁ : ℝ × ℝ × ℝ)
    (t₁ : ℝ) :
    IsSubRiemannianAdmissible q u q₁ t₁ ↔
      0 ≤ t₁ ∧ ContDiffOn ℝ 1 q (Icc 0 t₁) ∧ q 0 = 0 ∧ q t₁ = q₁ ∧
        (∀ t ∈ Icc 0 t₁, u t ∈ subRiemannianControlSet) ∧
        ∀ t ∈ Icc 0 t₁, derivWithin q (Icc 0 t₁) t =
          (u t).1 • frameX₁ (q t) + (u t).2 • frameX₂ (q t) := by rfl

/-- Time-optimality of an admissible trajectory `(q, u)` on `[0, t₁]` in problem `P_0`. -/
def IsSubRiemannianTimeOptimal (q : ℝ → ℝ × ℝ × ℝ) (u : ℝ → ℝ × ℝ) (q₁ : ℝ × ℝ × ℝ)
    (t₁ : ℝ) : Prop :=
  IsSubRiemannianAdmissible q u q₁ t₁ ∧
    ∀ q' u' t₁', IsSubRiemannianAdmissible q' u' q₁ t₁' → t₁ ≤ t₁'

lemma isSubRiemannianTimeOptimal_def (q : ℝ → ℝ × ℝ × ℝ) (u : ℝ → ℝ × ℝ) (q₁ : ℝ × ℝ × ℝ)
    (t₁ : ℝ) :
    IsSubRiemannianTimeOptimal q u q₁ t₁ ↔
      IsSubRiemannianAdmissible q u q₁ t₁ ∧
        ∀ q' u' t₁', IsSubRiemannianAdmissible q' u' q₁ t₁' → t₁ ≤ t₁' := by rfl

/-- Every admissible trajectory `(q, u)` of `P_0` is admissible for `P_ε` (for every `ε : ℝ`)
with vertical control `u₃ = 0`. -/
theorem IsSubRiemannianAdmissible.toIsAdmissibleTrajectory {q : ℝ → ℝ × ℝ × ℝ}
    {u : ℝ → ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (h : IsSubRiemannianAdmissible q u q₁ t₁) (ε : ℝ) :
    IsAdmissibleTrajectory ε q (fun t ↦ ((u t).1, (u t).2, 0)) q₁ t₁ := by
  obtain ⟨ht₁, hq_smooth, hq0, hqt₁, hu_mem, hode⟩ := h
  refine ⟨ht₁, hq_smooth, hq0, hqt₁, fun t ht ↦ ?_, fun t ht ↦ by simpa using hode t ht⟩
  rw [mem_controlSet_iff]; simpa using mem_subRiemannianControlSet_iff.mp (hu_mem t ht)

/-- Monotonicity of the Riemannian distance `d_ε` on the Heisenberg group: for `0 < ε₁ ≤ ε₂`,
`d_{ε₂}(p, q) ≤ d_{ε₁}(p, q)`. -/
theorem dist_heisenbergSpace_anti {ε₁ ε₂ : ℝ} {hε₁ : 0 < ε₁} {hε₂ : 0 < ε₂}
    (h₁₂ : ε₁ ≤ ε₂) (p q : ℝ × ℝ × ℝ) :
    dist (toHeisenberg ε₂ hε₂ p) (toHeisenberg ε₂ hε₂ q) ≤
      dist (toHeisenberg ε₁ hε₁ p) (toHeisenberg ε₁ hε₁ q) := by
  let r := Heisenberg.symmMul (Heisenberg.symmInv p) q
  have hleft₁ : dist (toHeisenberg ε₁ hε₁ p) (toHeisenberg ε₁ hε₁ q) =
      dist (toHeisenberg ε₁ hε₁ 0) (toHeisenberg ε₁ hε₁ r) := by
    simpa [r] using
      (dist_heisenbergSpace_symmMul_left (ε := ε₁) (hε := hε₁) (Heisenberg.symmInv p) p q).symm
  have hleft₂ : dist (toHeisenberg ε₂ hε₂ p) (toHeisenberg ε₂ hε₂ q) =
      dist (toHeisenberg ε₂ hε₂ 0) (toHeisenberg ε₂ hε₂ r) := by
    simpa [r] using
      (dist_heisenbergSpace_symmMul_left (ε := ε₂) (hε := hε₂) (Heisenberg.symmInv p) p q).symm
  rw [hleft₁, hleft₂]
  obtain ⟨q₀, u₀, ht₁, hq_smooth, hq0, hqr, hu_mem, hode⟩ := exists_isAdmissibleTrajectory hε₁ r
  let u₂ : ℝ → ℝ × ℝ × ℝ := fun t ↦ ((u₀ t).1, (u₀ t).2.1, (ε₁ / ε₂) * (u₀ t).2.2)
  have hratio_sq : (ε₁ / ε₂) ^ 2 ≤ 1 := by
    nlinarith [div_nonneg hε₁.le hε₂.le, (div_le_one hε₂).mpr h₁₂]
  refine dist_le_of_isAdmissibleTrajectory (q := q₀) (u := u₂) hε₂
    ⟨ht₁, hq_smooth, hq0, hqr, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [mem_controlSet_iff]
    have hu := mem_controlSet_iff.mp (hu_mem t ht)
    have hsq : ((ε₁ / ε₂) * (u₀ t).2.2) ^ 2 ≤ (u₀ t).2.2 ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (u₀ t).2.2]
    dsimp [u₂]; linarith
  · dsimp [u₂]
    have hmul : ε₂ * (ε₁ / ε₂ * (u₀ t).2.2) = ε₁ * (u₀ t).2.2 := by field_simp [hε₂.ne']
    rw [hmul]; exact hode t ht

private lemma deriv_toProd_comp_nil {η : ℝ → TauCeti.Nil} {t : ℝ}
    (hη : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t) :
    deriv (TauCeti.Nil.toProd ∘ η) t =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (η t)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) η t) := by
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.toProd (η t) := by
    rw [← TauCeti.Nil.coe_toProdDiffeomorph]
    exact (TauCeti.Nil.toProdDiffeomorph.mdifferentiable (by simp)) (η t)
  have hmap := TauCeti.Manifold.curveVelocityWithin_map hp uniqueDiffWithinAt_univ
    hη.mdifferentiableWithinAt
  rw [TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ] at hmap
  have hmf : ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (η t),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.toProd (η t) v =
        (NormedSpace.fromTangentSpace (TauCeti.Nil.toProd (η t))).symm
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (η t) v) :=
    fun v ↦ congrArg (fun L ↦ L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq
  have hcast := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (TauCeti.Nil.toProd (η t))) hmap
  rw [hmf, ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_apply,
    TauCeti.Manifold.curveVelocity_eq_deriv] at hcast
  exact hcast

/-- Extended-distance bound `edist_ε(0, q) ≤ ccEDist 0 q` comparing every Riemannian metric `g_ε`
with the sub-Riemannian Carnot–Carathéodory distance. -/
theorem edist_heisenbergSpace_zero_le_ccEDist {ε : ℝ} (hε : 0 < ε) (q : ℝ × ℝ × ℝ) :
    edist (toHeisenberg ε hε 0) (toHeisenberg ε hε q) ≤ Heisenberg.ccEDist 0 q := by
  refine le_of_forall_gt fun b hb ↦ ?_
  rw [Heisenberg.ccEDist_def, Heisenberg.symmToNil_zero, TauCeti.Nil.subRiemannianEDist_def] at hb
  obtain ⟨η, h0, h1, hη, hhor, hlen, -⟩ :=
    Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hb
  let g : ℝ → ℝ × ℝ × ℝ := TauCeti.Nil.toProd ∘ η
  let c : ℝ → ℝ × ℝ × ℝ := fun t ↦ ((g t).1, (g t).2.1, (g t).2.2 - (g t).1 * (g t).2.1 / 2)
  let γ : ℝ → HeisenbergSpace ε hε := fun t ↦ toHeisenberg ε hε (c t)
  have hp_s : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 TauCeti.Nil.toProd := by
    rw [← TauCeti.Nil.coe_toProdDiffeomorph]
    exact TauCeti.Nil.toProdDiffeomorph.contMDiff.of_le (by simp)
  have hg_c1 : ContDiff ℝ 1 g := (hp_s.comp hη).contDiff
  have hgx_d : Differentiable ℝ (fun t ↦ (g t).1) :=
    (contDiff_fst.comp hg_c1).differentiable one_ne_zero
  have hgy_d : Differentiable ℝ (fun t ↦ (g t).2.1) :=
    (contDiff_fst.comp (contDiff_snd.comp hg_c1)).differentiable one_ne_zero
  have hgz_d : Differentiable ℝ (fun t ↦ (g t).2.2) :=
    (contDiff_snd.comp (contDiff_snd.comp hg_c1)).differentiable one_ne_zero
  have hc_c1 : ContDiff ℝ 1 c :=
    (contDiff_fst.comp hg_c1).prodMk ((contDiff_fst.comp (contDiff_snd.comp hg_c1)).prodMk
      ((contDiff_snd.comp (contDiff_snd.comp hg_c1)).sub
        (((contDiff_fst.comp hg_c1).mul
          (contDiff_fst.comp (contDiff_snd.comp hg_c1))).div_const 2)))
  have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ (Icc 0 1) :=
    ((toHeisenbergDiffeomorph ε hε).contMDiff.of_le (by simp)).comp_contMDiffOn
      hc_c1.contDiffOn.contMDiffOn
  have hηd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η := hη.mdifferentiable one_ne_zero
  have hnorm_eq : ∀ t : ℝ,
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ)‖ =
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t (1 : ℝ)‖ := fun t ↦ by
    have hdg : deriv g t = (deriv (fun s ↦ (g s).1) t, deriv (fun s ↦ (g s).2.1) t,
        deriv (fun s ↦ (g s).2.2) t) :=
      ((hgx_d t).hasDerivAt.prodMk ((hgy_d t).hasDerivAt.prodMk (hgz_d t).hasDerivAt)).deriv
    have hhor_t : deriv (fun s ↦ (g s).2.2) t = (g t).1 * deriv (fun s ↦ (g s).2.1) t := by
      have hm := TauCeti.Nil.mem_horizontalDistribution_iff.mp
        (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t)
      rw [← deriv_toProd_comp_nil (hηd t)] at hm
      change (deriv g t).2.2 = (η t).x * (deriv g t).2.1 at hm; rwa [hdg] at hm
    have hdc : HasDerivAt c
        (deriv (fun s ↦ (g s).1) t, deriv (fun s ↦ (g s).2.1) t,
          deriv (fun s ↦ (g s).2.2) t -
            (deriv (fun s ↦ (g s).1) t * (g t).2.1 +
              (g t).1 * deriv (fun s ↦ (g s).2.1) t) / 2) t :=
      (hgx_d t).hasDerivAt.prodMk ((hgy_d t).hasDerivAt.prodMk
        ((hgz_d t).hasDerivAt.sub (((hgx_d t).hasDerivAt.mul (hgy_d t).hasDerivAt).div_const 2)))
    have hmd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε) (c t)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)).symm.toContinuousLinearMap) :=
      (hasFDerivAt_id (c t)).hasMFDerivAt
    have hcv := hmd.mdifferentiableAt.curveVelocity_comp_mfderiv hdc
    rw [hmd.mfderiv, TauCeti.Manifold.curveVelocity_apply] at hcv
    have hcast_γ : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ)) =
        (deriv (fun s ↦ (g s).1) t, deriv (fun s ↦ (g s).2.1) t,
          deriv (fun s ↦ (g s).2.2) t -
            (deriv (fun s ↦ (g s).1) t * (g t).2.1 +
              (g t).1 * deriv (fun s ↦ (g s).2.1) t) / 2) := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ) =
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)).symm _ at hcv
      rw [hcv, ContinuousLinearEquiv.apply_symm_apply]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [heisenbergSpace_norm_sq_eq, hcast_γ, ← TauCeti.Manifold.curveVelocity_apply,
      TauCeti.Nil.norm_sq_of_mem_horizontalDistribution
        (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t),
      ← deriv_toProd_comp_nil (hηd t)]
    change _ = (deriv g t).1 ^ 2 + (deriv g t).2.1 ^ 2
    rw [hdg]; simp only [γ, c, ofHeisenberg_toHeisenberg, contactOneForm_apply, hhor_t]; ring
  have hpath_eq : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 1 =
      Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
      Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    refine lintegral_congr fun t ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]; exact congrArg ENNReal.ofReal (hnorm_eq t)
  have hγ0 : γ 0 = toHeisenberg ε hε 0 := by apply HeisenbergSpace.ext; ext <;> simp [γ, c, g, h0]
  have hγ1 : γ 1 = toHeisenberg ε hε q := by apply HeisenbergSpace.ext; ext <;> simp [γ, c, g, h1]
  rw [← hγ0, ← hγ1]
  exact ((TauCeti.IsRiemannianManifold.edist_le_pathELength hγ_c1 zero_le_one).trans_eq
    hpath_eq).trans_lt hlen

/-- Every Riemannian distance `d_ε` (`ε > 0`) from the origin is bounded above by the
sub-Riemannian Carnot–Carathéodory distance `Heisenberg.ccDist 0 q`. -/
theorem dist_heisenbergSpace_le_ccDist {ε : ℝ} (hε : 0 < ε) (q : ℝ × ℝ × ℝ) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q) ≤ Heisenberg.ccDist 0 q := by
  rw [dist_edist, Heisenberg.ccDist_def]
  exact ENNReal.toReal_mono (Heisenberg.ccEDist_ne_top 0 q)
    (edist_heisenbergSpace_zero_le_ccEDist hε q)

/-- Global comparison `d_ε(p, q) ≤ Heisenberg.ccDist p q` for all `p, q ∈ ℝ³` and `ε > 0`. -/
theorem dist_heisenbergSpace_le_ccDist_of_pair {ε : ℝ} (hε : 0 < ε) (p q : ℝ × ℝ × ℝ) :
    dist (toHeisenberg ε hε p) (toHeisenberg ε hε q) ≤ Heisenberg.ccDist p q := by
  let r := Heisenberg.symmMul (Heisenberg.symmInv p) q
  have h1 : dist (toHeisenberg ε hε p) (toHeisenberg ε hε q) =
      dist (toHeisenberg ε hε 0) (toHeisenberg ε hε r) := by
    simpa [r] using
      (dist_heisenbergSpace_symmMul_left (ε := ε) (hε := hε) (Heisenberg.symmInv p) p q).symm
  have h2 : Heisenberg.ccDist p q = Heisenberg.ccDist 0 r := by
    simpa [r] using (Heisenberg.ccDist_symmMul_left (Heisenberg.symmInv p) p q).symm
  rw [h1, h2]; exact dist_heisenbergSpace_le_ccDist hε r

/-- Every admissible horizontal trajectory `(q, u)` of `P_0` on `[0, t₁]` steering `0` to `q₁`
satisfies `Heisenberg.ccDist 0 q₁ ≤ t₁`. -/
theorem ccDist_le_of_isSubRiemannianAdmissible {q : ℝ → ℝ × ℝ × ℝ} {u : ℝ → ℝ × ℝ}
    {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} (hadm : IsSubRiemannianAdmissible q u q₁ t₁) :
    Heisenberg.ccDist 0 q₁ ≤ t₁ := by
  obtain ⟨ht₁, hq_smooth, hq0, hqt₁, hu_mem, hode⟩ := hadm
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · rw [← hqt₁, hq0, Heisenberg.ccDist_self]
  · let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)
    let γ : ℝ → TauCeti.Nil := fun t ↦ TauCeti.Nil.toProd.symm (Φ (q t))
    have hΦ_smooth : ContDiff ℝ ω Φ := by dsimp [Φ]; fun_prop
    have hsymm_s : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 TauCeti.Nil.toProd.symm := by
      rw [← TauCeti.Nil.coe_toProdDiffeomorph_symm]
      exact TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.of_le (by simp)
    have hΦq_c1 : ContDiffOn ℝ 1 (Φ ∘ q) (Icc 0 t₁) :=
      (hΦ_smooth.of_le (by simp)).comp_contDiffOn hq_smooth
    have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ (Icc 0 t₁) :=
      hsymm_s.comp_contMDiffOn hΦq_c1.contMDiffOn
    have hΦ_fderiv : ∀ p v : ℝ × ℝ × ℝ,
        fderiv ℝ Φ p v = (v.1, v.2.1, v.2.2 + (v.1 * p.2.1 + p.1 * v.2.1) / 2) := fun p v ↦ by
      have hd : DifferentiableAt ℝ Φ (p + (0 : ℝ) • v) := by
        simpa using (hΦ_smooth.differentiable (by simp)) p
      have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
        simpa [zero_smul, add_zero] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have hc := hd.hasFDerivAt.comp_hasDerivAt 0 hline
      have h1 : HasDerivAt (fun s : ℝ ↦ p.1 + s * v.1) v.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
      have h2 : HasDerivAt (fun s : ℝ ↦ p.2.1 + s * v.2.1) v.2.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add p.2.1
      have h3 : HasDerivAt (fun s : ℝ ↦ (p.2.2 + s * v.2.2) +
          (p.1 + s * v.1) * (p.2.1 + s * v.2.1) / 2)
          (v.2.2 + (v.1 * p.2.1 + p.1 * v.2.1) / 2) 0 := by
        have hz : HasDerivAt (fun s : ℝ ↦ p.2.2 + s * v.2.2) v.2.2 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add p.2.2
        convert hz.add ((h1.mul h2).div_const 2) using 1; ring
      simpa using hc.unique (h1.prodMk (h2.prodMk h3))
    have hvel_cast : ∀ t ∈ Icc 0 t₁,
        tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
          (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℝ × ℝ × ℝ) γ (Icc 0 t₁) t) =
          ((u t).1, (u t).2, (q t).1 * (u t).2) := fun t ht ↦ by
      have hu_diff : UniqueDiffWithinAt ℝ (Icc 0 t₁) t := uniqueDiffOn_Icc ht₁_pos t ht
      have hqd : DifferentiableWithinAt ℝ q (Icc 0 t₁) t :=
        hq_smooth.differentiableOn one_ne_zero t ht
      have hΦd : DifferentiableAt ℝ Φ (q t) := (hΦ_smooth.differentiable (by simp)) (q t)
      have hderiv_Φq : derivWithin (Φ ∘ q) (Icc 0 t₁) t =
          fderiv ℝ Φ (q t) (derivWithin q (Icc 0 t₁) t) :=
        (hΦd.hasFDerivAt.comp_hasDerivWithinAt t hqd.hasDerivWithinAt).derivWithin hu_diff
      have hsymm_d := (hsymm_s.mdifferentiable one_ne_zero) (Φ (q t))
      have hΦq_md := (hΦq_c1.contMDiffOn.mdifferentiableOn one_ne_zero) t ht
      have hmap := TauCeti.Manifold.curveVelocityWithin_map hsymm_d hu_diff hΦq_md
      have hmf : ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (Φ (q t)),
          tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.Nil.toProd.symm (Φ (q t)))
              (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
                TauCeti.Nil.toProd.symm (Φ (q t)) v) =
            NormedSpace.fromTangentSpace (Φ (q t)) v :=
        fun v ↦ congrArg (fun L ↦ L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq
      have hcast := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)) hmap
      dsimp only [Function.comp_apply, γ] at hcast
      rw [hmf, NormedSpace.fromTangentSpace_apply,
        TauCeti.Manifold.curveVelocityWithin_eq_derivWithin, hderiv_Φq, hode t ht,
        hΦ_fderiv] at hcast
      exact hcast.trans (by ext <;> dsimp [frameX₁_apply, frameX₂_apply] <;> ring)
    have hhor : Manifold.IsHorizontalCurveOn 𝓘(ℝ, ℝ × ℝ × ℝ)
        TauCeti.Nil.horizontalDistribution γ (Icc 0 t₁) :=
      Manifold.isHorizontalCurveOn_iff_curveVelocityWithin.mpr fun t ht ↦ by
        rw [TauCeti.Nil.mem_horizontalDistribution_iff, hvel_cast t ht]; simp [γ, Φ]
    have hlen : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 t₁ ≤ ENNReal.ofReal t₁ := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      calc ∫⁻ t in Ioo 0 t₁, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ)‖ₑ
          ≤ ∫⁻ _ in Ioo 0 t₁, (1 : ℝ≥0∞) := by
            refine MeasureTheory.setLIntegral_mono_ae aemeasurable_const
              (Eventually.of_forall fun t ht ↦ ?_)
            have ht_icc : t ∈ Icc 0 t₁ := Ioo_subset_Icc_self ht
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← TauCeti.Manifold.curveVelocity_apply,
              ← TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
              TauCeti.Nil.norm_of_mem_horizontalDistribution
                (Manifold.isHorizontalCurveOn_iff_curveVelocityWithin.mp hhor t ht_icc),
              hvel_cast t ht_icc]
            exact Real.sqrt_le_one.mpr (mem_subRiemannianControlSet_iff.mp (hu_mem t ht_icc))
        _ = ENNReal.ofReal t₁ := by simp
    have h0 : γ 0 = Heisenberg.symmToNil 0 := by ext <;> simp [γ, Φ, hq0]
    have h1 : γ t₁ = Heisenberg.symmToNil q₁ := by ext <;> simp [γ, Φ, hqt₁]
    have hed : Heisenberg.ccEDist 0 q₁ ≤ ENNReal.ofReal t₁ := by
      rw [Heisenberg.ccEDist_def, TauCeti.Nil.subRiemannianEDist_def]
      exact (Manifold.carnotCaratheodoryEDist_le_pathELength hγ_c1 hhor h0 h1 ht₁_pos.le).trans
        hlen
    rw [Heisenberg.ccDist_def]; exact ENNReal.toReal_le_of_le_ofReal ht₁_pos.le hed

/-- Sub-Riemannian exponential map `Exp_0(c, ψ, t)` for problem `P_0` (`\label{xt4}`–`\label{xyzt4}`
of `arXiv:2511.20491v1`), smoothly extended across `c = 0`. -/
def expZero (c ψ t : ℝ) : ℝ × ℝ × ℝ :=
  (t * (Real.cos ψ * Real.sinc (c * t) + Real.sin ψ * cosSubOneDiv (c * t)),
    t * (Real.sin ψ * Real.sinc (c * t) - Real.cos ψ * cosSubOneDiv (c * t)),
    t ^ 2 / 2 * subSinDivSq (c * t))

lemma expZero_def (c ψ t : ℝ) :
    expZero c ψ t =
      (t * (Real.cos ψ * Real.sinc (c * t) + Real.sin ψ * cosSubOneDiv (c * t)),
        t * (Real.sin ψ * Real.sinc (c * t) - Real.cos ψ * cosSubOneDiv (c * t)),
        t ^ 2 / 2 * subSinDivSq (c * t)) := by rfl

@[simp] lemma expZero_fst (c ψ t : ℝ) :
    (expZero c ψ t).1 =
      t * (Real.cos ψ * Real.sinc (c * t) + Real.sin ψ * cosSubOneDiv (c * t)) := by rfl

@[simp] lemma expZero_snd_fst (c ψ t : ℝ) :
    (expZero c ψ t).2.1 =
      t * (Real.sin ψ * Real.sinc (c * t) - Real.cos ψ * cosSubOneDiv (c * t)) := by rfl

@[simp] lemma expZero_snd_snd (c ψ t : ℝ) :
    (expZero c ψ t).2.2 = t ^ 2 / 2 * subSinDivSq (c * t) := by rfl

@[simp] theorem expZero_zero_time (c ψ : ℝ) : expZero c ψ 0 = 0 := by ext <;> simp [expZero_def]

/-- Explicit trigonometric formula `\label{xt4}`–`\label{zt4}` for `expZero c ψ t` when `c ≠ 0`. -/
theorem expZero_of_ne_zero {c : ℝ} (hc : c ≠ 0) (ψ t : ℝ) :
    expZero c ψ t =
      ((Real.sin (ψ + c * t) - Real.sin ψ) / c,
        (Real.cos ψ - Real.cos (ψ + c * t)) / c,
        (c * t - Real.sin (c * t)) / (2 * c ^ 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · ext <;> simp
  · have hct : c * t ≠ 0 := mul_ne_zero hc ht
    rw [expZero_def, Real.sinc_of_ne_zero hct, cosSubOneDiv_of_ne_zero hct,
      subSinDivSq_of_ne_zero hct]
    refine Prod.ext ?_ (Prod.ext ?_ (by field_simp [hc, ht]))
    · rw [Real.sin_add]; field_simp [hc, ht]; ring
    · rw [Real.cos_add]; field_simp [hc, ht]; ring

/-- Straight-line horizontal geodesic formula `\label{xyzt4}` for `expZero 0 ψ t` at `c = 0`. -/
theorem expZero_zero_freq (ψ t : ℝ) : expZero 0 ψ t = (t * Real.cos ψ, t * Real.sin ψ, 0) := by
  ext <;> simp [expZero_def]

/-- Joint real-analytic smoothness of `(c, ψ, t) ↦ expZero c ψ t`. -/
theorem contDiff_expZero : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ ↦ expZero p.1 p.2.1 p.2.2) := by
  have hfun : (fun p : ℝ × ℝ × ℝ ↦ expZero p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦
        (p.2.2 * (Real.cos p.2.1 * Real.sinc (p.1 * p.2.2) +
            Real.sin p.2.1 * cosSubOneDiv (p.1 * p.2.2)),
          p.2.2 * (Real.sin p.2.1 * Real.sinc (p.1 * p.2.2) -
            Real.cos p.2.1 * cosSubOneDiv (p.1 * p.2.2)),
          p.2.2 ^ 2 / 2 * subSinDivSq (p.1 * p.2.2)) :=
    funext fun p ↦ expZero_def p.1 p.2.1 p.2.2
  rw [hfun]
  have hc : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
  have hψ : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have hct : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.2) := hc.mul ht
  exact (ht.mul (((Real.contDiff_cos.comp hψ).mul (contDiff_sinc.comp hct)).add
    ((Real.contDiff_sin.comp hψ).mul (contDiff_cosSubOneDiv.comp hct)))).prodMk
    ((ht.mul (((Real.contDiff_sin.comp hψ).mul (contDiff_sinc.comp hct)).sub
      ((Real.contDiff_cos.comp hψ).mul (contDiff_cosSubOneDiv.comp hct)))).prodMk
      (((ht.pow 2).div_const 2).mul (contDiff_subSinDivSq.comp hct)))

/-- Real-analytic smoothness of `t ↦ expZero c ψ t`. -/
theorem contDiff_expZero_time (c ψ : ℝ) : ContDiff ℝ ω (expZero c ψ) :=
  contDiff_expZero.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- Angular `2π`-periodicity `expZero c (ψ + 2π) t = expZero c ψ t`. -/
theorem expZero_add_two_pi (c ψ t : ℝ) : expZero c (ψ + 2 * Real.pi) t = expZero c ψ t := by
  simp [expZero_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Periodicity of `ψ ↦ expZero c ψ t` with period `2π`. -/
theorem periodic_expZero (c t : ℝ) : Function.Periodic (fun ψ ↦ expZero c ψ t) (2 * Real.pi) :=
  fun ψ ↦ expZero_add_two_pi c ψ t

/-- Sub-Riemannian exponential map `Exp_0(c, ψ, t)` with `ψ ∈ ℝ/(2πℤ)`. -/
def expZeroCircle (c : ℝ) (ψ : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ × ℝ × ℝ :=
  (periodic_expZero c t).lift ψ

lemma expZeroCircle_def (c : ℝ) (ψ : AddCircle (2 * Real.pi)) (t : ℝ) :
    expZeroCircle c ψ t = (periodic_expZero c t).lift ψ := by rfl

@[simp] theorem expZeroCircle_coe (c ψ t : ℝ) :
    expZeroCircle c (ψ : AddCircle (2 * Real.pi)) t = expZero c ψ t :=
  (periodic_expZero c t).lift_coe ψ

@[simp] theorem expZeroCircle_zero_time (c : ℝ) (ψ : AddCircle (2 * Real.pi)) :
    expZeroCircle c ψ 0 = 0 := by
  induction ψ using QuotientAddGroup.induction_on with
  | H x => simp

private lemma hasDerivAt_expZero_time (c ψ t : ℝ) :
    HasDerivAt (expZero c ψ)
      (Real.cos (ψ + c * t) • frameX₁ (expZero c ψ t) +
        Real.sin (ψ + c * t) • frameX₂ (expZero c ψ t)) t := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hlin : expZero 0 ψ = fun s : ℝ ↦ (s * Real.cos ψ, s * Real.sin ψ, (0 : ℝ)) :=
      funext fun s ↦ expZero_zero_freq ψ s
    rw [hlin]
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.cos ψ) (Real.cos ψ) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.cos ψ)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.sin ψ) (Real.sin ψ) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.sin ψ)
    convert h1.prodMk (h2.prodMk (hasDerivAt_const t (0 : ℝ))) using 1
    ext <;> simp [frameX₁_apply, frameX₂_apply]; ring
  · have htrig : expZero c ψ = fun s : ℝ ↦
        ((Real.sin (ψ + c * s) - Real.sin ψ) / c,
          (Real.cos ψ - Real.cos (ψ + c * s)) / c,
          (c * s - Real.sin (c * s)) / (2 * c ^ 2)) :=
      funext fun s ↦ expZero_of_ne_zero hc ψ s
    have harg1 : HasDerivAt (fun s : ℝ ↦ ψ + c * s) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_add ψ
    have harg0 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h1 : HasDerivAt (fun s : ℝ ↦ (Real.sin (ψ + c * s) - Real.sin ψ) / c)
        (Real.cos (ψ + c * t)) t := by
      convert (harg1.sin.sub_const (Real.sin ψ)).div_const c using 1; field_simp [hc]
    have h2 : HasDerivAt (fun s : ℝ ↦ (Real.cos ψ - Real.cos (ψ + c * s)) / c)
        (Real.sin (ψ + c * t)) t := by
      convert ((hasDerivAt_const t (Real.cos ψ)).sub harg1.cos).div_const c using 1
      field_simp [hc]; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ (c * s - Real.sin (c * s)) / (2 * c ^ 2))
        ((1 - Real.cos (c * t)) / (2 * c)) t := by
      convert (harg0.sub harg0.sin).div_const (2 * c ^ 2) using 1; field_simp [hc]
    have hprod := h1.prodMk (h2.prodMk h3)
    rw [← htrig] at hprod
    convert hprod using 1
    rw [expZero_of_ne_zero hc ψ t]
    ext
    · simp [frameX₁_apply, frameX₂_apply]
    · simp [frameX₁_apply, frameX₂_apply]
    · simp only [frameX₁_apply, frameX₂_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hcos_sub : Real.cos (c * t) =
          Real.cos (ψ + c * t) * Real.cos ψ + Real.sin (ψ + c * t) * Real.sin ψ := by
        rw [← Real.cos_sub]; congr 1; ring
      rw [hcos_sub, ← Real.cos_sq_add_sin_sq (ψ + c * t)]
      field_simp [hc]; ring

/-- Every normal sub-Riemannian extremal trajectory `expZero c ψ` is an admissible horizontal
trajectory of `P_0` on `[0, t₁]` (`0 < t₁`) with unit-circle control
`t ↦ (cos(ψ + c t), sin(ψ + c t))`. -/
theorem isSubRiemannianAdmissible_expZero (c ψ : ℝ) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    IsSubRiemannianAdmissible (expZero c ψ)
      (fun t ↦ (Real.cos (ψ + c * t), Real.sin (ψ + c * t)))
      (expZero c ψ t₁) t₁ := by
  rw [isSubRiemannianAdmissible_def]
  refine ⟨ht₁.le, ((contDiff_expZero_time c ψ).of_le (by simp)).contDiffOn,
    expZero_zero_time c ψ, rfl, fun t _ ↦ ?_, fun t ht ↦
      (hasDerivAt_expZero_time c ψ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht₁ t ht)⟩
  rw [mem_subRiemannianControlSet_iff]; exact (Real.cos_sq_add_sin_sq (ψ + c * t)).le

/-- Upper bound `Heisenberg.ccDist 0 (expZero c ψ t₁) ≤ t₁` for `0 ≤ t₁`. -/
theorem ccDist_zero_expZero_le (c ψ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    Heisenberg.ccDist 0 (expZero c ψ t₁) ≤ t₁ := by
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · simp
  · exact ccDist_le_of_isSubRiemannianAdmissible (isSubRiemannianAdmissible_expZero c ψ ht₁_pos)

/-- Upper bound `Heisenberg.ccDist 0 (expZeroCircle c ψ t₁) ≤ t₁` for `0 ≤ t₁`. -/
theorem ccDist_zero_expZeroCircle_le (c : ℝ) (ψ : AddCircle (2 * Real.pi)) {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) : Heisenberg.ccDist 0 (expZeroCircle c ψ t₁) ≤ t₁ := by
  induction ψ using QuotientAddGroup.induction_on with
  | H x => simpa using ccDist_zero_expZero_le c x ht₁

/-- Frequency map `c(ε, θ) = sin θ / ε` from `\label{change}`. -/
def subRiemannianFreq (ε θ : ℝ) : ℝ := Real.sin θ / ε

lemma subRiemannianFreq_def (ε θ : ℝ) : subRiemannianFreq ε θ = Real.sin θ / ε := by rfl

/-- Inverse angle map `θ(ε, c) = arcsin(ε c)` inverting `\label{change}` on `[-π/2, π/2]` when
`|ε c| ≤ 1`. -/
def riemannianAngle (ε c : ℝ) : ℝ := Real.arcsin (ε * c)

lemma riemannianAngle_def (ε c : ℝ) : riemannianAngle ε c = Real.arcsin (ε * c) := by rfl

/-- Membership `riemannianAngle ε c ∈ [-π/2, π/2]`. -/
theorem riemannianAngle_mem_Icc (ε c : ℝ) :
    riemannianAngle ε c ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [riemannianAngle_def]; exact Real.arcsin_mem_Icc (ε * c)

/-- Right-inverse law `subRiemannianFreq ε (riemannianAngle ε c) = c` for `ε ≠ 0` and `|ε c| ≤ 1`.
-/
theorem subRiemannianFreq_riemannianAngle {ε c : ℝ} (hε : ε ≠ 0) (hc : |ε * c| ≤ 1) :
    subRiemannianFreq ε (riemannianAngle ε c) = c := by
  have hmem := abs_le.mp hc
  rw [subRiemannianFreq_def, riemannianAngle_def, Real.sin_arcsin hmem.1 hmem.2,
    mul_div_cancel_left₀ c hε]

/-- Equivariance of `expZero` under rotation `Heisenberg.symmRot α` around the `z`-axis. -/
theorem expZero_add_angle (c ψ α t : ℝ) :
    expZero c (ψ + α) t = Heisenberg.symmRot α (expZero c ψ t) := by
  rw [Heisenberg.symmRot_def, expZero_def, expZero_def, Real.cos_add, Real.sin_add]
  ext <;> dsimp only <;> ring

/-- Equivariance of `expZeroCircle` under rotation `Heisenberg.symmRot α` around the `z`-axis. -/
theorem expZeroCircle_add_angle (c : ℝ) (ψ : AddCircle (2 * Real.pi)) (α t : ℝ) :
    expZeroCircle c (ψ + (α : AddCircle (2 * Real.pi))) t =
      Heisenberg.symmRot α (expZeroCircle c ψ t) := by
  induction ψ using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_add, expZeroCircle_coe, expZeroCircle_coe]
    exact expZero_add_angle c x α t

/-- Exact `x`-coordinate scaling identity between `expEps` and `expZero` for `ε ≠ 0`. -/
theorem expEps_fst_eq_cos_mul_expZero {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    (expEps ε θ φ t).1 = Real.cos θ * (expZero (subRiemannianFreq ε θ) φ t).1 := by
  rcases eq_or_ne (Real.sin θ) 0 with hsin0 | hsin
  · have hv3 : (unitTangent ε θ φ).2.2 = 0 := by rw [unitTangent_snd_snd, hsin0, mul_zero]
    rw [expEps_def, cartExpEps_smul_of_v3_eq_zero hv3, subRiemannianFreq_def, hsin0, zero_div,
      expZero_zero_freq, unitTangent_fst]; ring
  · have hc : subRiemannianFreq ε θ ≠ 0 := by
      rw [subRiemannianFreq_def]; exact div_ne_zero hsin hε
    rw [expEps_of_sin_ne_zero hε hsin φ t, expZero_of_ne_zero hc φ t, subRiemannianFreq_def,
      Real.sin_add]
    dsimp only; field_simp [hε, hsin]; ring

/-- Exact `y`-coordinate scaling identity between `expEps` and `expZero` for `ε ≠ 0`. -/
theorem expEps_snd_fst_eq_cos_mul_expZero {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    (expEps ε θ φ t).2.1 = Real.cos θ * (expZero (subRiemannianFreq ε θ) φ t).2.1 := by
  rcases eq_or_ne (Real.sin θ) 0 with hsin0 | hsin
  · have hv3 : (unitTangent ε θ φ).2.2 = 0 := by rw [unitTangent_snd_snd, hsin0, mul_zero]
    rw [expEps_def, cartExpEps_smul_of_v3_eq_zero hv3, subRiemannianFreq_def, hsin0, zero_div,
      expZero_zero_freq, unitTangent_snd_fst]; ring
  · have hc : subRiemannianFreq ε θ ≠ 0 := by
      rw [subRiemannianFreq_def]; exact div_ne_zero hsin hε
    rw [expEps_of_sin_ne_zero hε hsin φ t, expZero_of_ne_zero hc φ t, subRiemannianFreq_def,
      Real.cos_add]
    dsimp only; field_simp [hε, hsin]; ring

/-- Exact `z`-coordinate difference identity (line 442 of `riem_heis.tex`) between `expEps` and
`expZero` for `ε ≠ 0`. -/
theorem expEps_snd_snd_sub_expZero {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    (expEps ε θ φ t).2.2 - (expZero (subRiemannianFreq ε θ) φ t).2.2 =
      (ε / 2) * (t * Real.sin θ + ε * Real.sin (t * Real.sin θ / ε)) := by
  rcases eq_or_ne (Real.sin θ) 0 with hsin0 | hsin
  · have hv3 : (unitTangent ε θ φ).2.2 = 0 := by rw [unitTangent_snd_snd, hsin0, mul_zero]
    rw [expEps_def, cartExpEps_smul_of_v3_eq_zero hv3, subRiemannianFreq_def, hsin0, zero_div,
      expZero_zero_freq]; simp
  · have hc : subRiemannianFreq ε θ ≠ 0 := by
      rw [subRiemannianFreq_def]; exact div_ne_zero hsin hε
    rw [expEps_of_sin_ne_zero hε hsin φ t, expZero_of_ne_zero hc φ t, subRiemannianFreq_def]
    dsimp only; rw [show Real.sin θ / ε * t = t * Real.sin θ / ε by ring]
    field_simp [hε, hsin]; ring

/-- Equivariance of `expEps` under rotation `Heisenberg.symmRot α` around the `z`-axis. -/
theorem expEps_add_angle (ε θ φ α t : ℝ) :
    expEps ε θ (φ + α) t = Heisenberg.symmRot α (expEps ε θ φ t) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · have hv1 : (unitTangent 0 θ (φ + α)).2.2 = 0 := by rw [unitTangent_snd_snd, zero_mul]
    have hv0 : (unitTangent 0 θ φ).2.2 = 0 := by rw [unitTangent_snd_snd, zero_mul]
    rw [Heisenberg.symmRot_def, expEps_def, expEps_def, cartExpEps_smul_of_v3_eq_zero hv1,
      cartExpEps_smul_of_v3_eq_zero hv0]
    simp only [unitTangent_fst, unitTangent_snd_fst, Real.cos_add, Real.sin_add]
    ext <;> dsimp only <;> ring
  · have hrot := expZero_add_angle (subRiemannianFreq ε θ) φ α t
    rw [Heisenberg.symmRot_def] at hrot ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [expEps_fst_eq_cos_mul_expZero hε, expEps_fst_eq_cos_mul_expZero hε,
        expEps_snd_fst_eq_cos_mul_expZero hε, congrArg Prod.fst hrot]; dsimp only; ring
    · rw [expEps_snd_fst_eq_cos_mul_expZero hε, expEps_fst_eq_cos_mul_expZero hε,
        expEps_snd_fst_eq_cos_mul_expZero hε, congrArg (fun p ↦ p.2.1) hrot]; dsimp only; ring
    · have hz1 := expEps_snd_snd_sub_expZero hε θ (φ + α) t
      have hz0 := expEps_snd_snd_sub_expZero hε θ φ t
      have hz_eq : (expZero (subRiemannianFreq ε θ) (φ + α) t).2.2 =
          (expZero (subRiemannianFreq ε θ) φ t).2.2 := by simp [expZero_snd_snd]
      dsimp only; linarith

/-- Equivariance of `expEpsCircle` under rotation `Heisenberg.symmRot α` around the `z`-axis. -/
theorem expEpsCircle_add_angle (ε θ : ℝ) (φ : AddCircle (2 * Real.pi)) (α t : ℝ) :
    expEpsCircle ε θ (φ + (α : AddCircle (2 * Real.pi))) t =
      Heisenberg.symmRot α (expEpsCircle ε θ φ t) := by
  induction φ using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_add, expEpsCircle_coe, expEpsCircle_coe]
    exact expEps_add_angle ε θ x α t

private lemma sq_fst_add_sq_snd_fst_expZero_le (c ψ t : ℝ) :
    (expZero c ψ t).1 ^ 2 + (expZero c ψ t).2.1 ^ 2 ≤ t ^ 2 := by
  rcases eq_or_ne (c * t) 0 with hct0 | hct
  · rw [expZero_fst, expZero_snd_fst, hct0, Real.sinc_zero, cosSubOneDiv_zero]
    linear_combination t ^ 2 * Real.cos_sq_add_sin_sq ψ
  · set s := c * t / 2
    have hs : s ≠ 0 := div_ne_zero hct two_ne_zero
    have hct_eq : c * t = 2 * s := by dsimp [s]; ring
    have hsc : Real.sinc (c * t) ^ 2 + cosSubOneDiv (c * t) ^ 2 = Real.sinc s ^ 2 := by
      rw [Real.sinc_of_ne_zero hct, cosSubOneDiv_of_ne_zero hct, Real.sinc_of_ne_zero hs, hct_eq]
      field_simp [hs]
      rw [eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (2 * s)), Real.cos_two_mul',
        eq_sub_of_add_eq (Real.cos_sq_add_sin_sq s)]
      ring
    have halg : (expZero c ψ t).1 ^ 2 + (expZero c ψ t).2.1 ^ 2 =
        t ^ 2 * (Real.sinc (c * t) ^ 2 + cosSubOneDiv (c * t) ^ 2) := by
      rw [expZero_fst, expZero_snd_fst]
      linear_combination
        t ^ 2 * (Real.sinc (c * t) ^ 2 + cosSubOneDiv (c * t) ^ 2) * Real.cos_sq_add_sin_sq ψ
    have hsinc_le : Real.sinc s ^ 2 ≤ 1 := by
      simpa only [sq_le_one_iff_abs_le_one] using Real.abs_sinc_le_one s
    rw [halg, hsc]; nlinarith [sq_nonneg t]

/-- Explicit uniform `O(ε²)` error bound between `expEpsCircle` and `expZeroCircle` across the
entire sphere parameter domain `r * |sin θ| ≤ 2π ε` for `θ ∈ [-π/2, π/2]`. -/
theorem norm_expEpsCircle_sub_expZeroCircle_le {r ε θ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (hdom : r * |Real.sin θ| ≤ 2 * Real.pi * ε)
    (φ : AddCircle (2 * Real.pi)) :
    ‖expEpsCircle ε θ φ r - expZeroCircle (subRiemannianFreq ε θ) φ r‖ ≤
      max ((2 * Real.pi) ^ 2 / r) ((2 * Real.pi + 1) / 2) * ε ^ 2 := by
  induction φ using QuotientAddGroup.induction_on with
  | H x =>
    simp only [expEpsCircle_coe, expZeroCircle_coe]
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have h1_sub_cos : |Real.cos θ - 1| ≤ Real.sin θ ^ 2 := by
      rw [abs_of_nonpos (by linarith [Real.cos_le_one θ]), neg_sub]
      have hid : (1 - Real.cos θ) * (1 + Real.cos θ) = Real.sin θ ^ 2 := by
        linear_combination -(Real.cos_sq_add_sin_sq θ)
      nlinarith
    have hsin_sq : Real.sin θ ^ 2 ≤ (2 * Real.pi / r) ^ 2 * ε ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀' hr).mpr hdom) 2
      rw [sq_abs] at hsq; exact hsq.trans_eq (by ring)
    have hxy_r := sq_fst_add_sq_snd_fst_expZero_le (subRiemannianFreq ε θ) x r
    have hx_le : |(expZero (subRiemannianFreq ε θ) x r).1| ≤ r :=
      abs_le.mpr (abs_le_of_sq_le_sq'
        (by nlinarith [sq_nonneg (expZero (subRiemannianFreq ε θ) x r).2.1]) hr.le)
    have hy_le : |(expZero (subRiemannianFreq ε θ) x r).2.1| ≤ r :=
      abs_le.mpr (abs_le_of_sq_le_sq'
        (by nlinarith [sq_nonneg (expZero (subRiemannianFreq ε θ) x r).1]) hr.le)
    have hdx : |(expEps ε θ x r - expZero (subRiemannianFreq ε θ) x r).1| ≤
        (2 * Real.pi) ^ 2 / r * ε ^ 2 := by
      rw [Prod.fst_sub, expEps_fst_eq_cos_mul_expZero hε.ne',
        show Real.cos θ * (expZero (subRiemannianFreq ε θ) x r).1 -
          (expZero (subRiemannianFreq ε θ) x r).1 =
          (Real.cos θ - 1) * (expZero (subRiemannianFreq ε θ) x r).1 by ring, abs_mul]
      calc |Real.cos θ - 1| * |(expZero (subRiemannianFreq ε θ) x r).1|
          ≤ ((2 * Real.pi / r) ^ 2 * ε ^ 2) * r :=
            mul_le_mul (h1_sub_cos.trans hsin_sq) hx_le (abs_nonneg _) (by positivity)
        _ = (2 * Real.pi) ^ 2 / r * ε ^ 2 := by field_simp [hr.ne']
    have hdy : |(expEps ε θ x r - expZero (subRiemannianFreq ε θ) x r).2.1| ≤
        (2 * Real.pi) ^ 2 / r * ε ^ 2 := by
      rw [Prod.snd_sub, Prod.fst_sub, expEps_snd_fst_eq_cos_mul_expZero hε.ne',
        show Real.cos θ * (expZero (subRiemannianFreq ε θ) x r).2.1 -
          (expZero (subRiemannianFreq ε θ) x r).2.1 =
          (Real.cos θ - 1) * (expZero (subRiemannianFreq ε θ) x r).2.1 by ring, abs_mul]
      calc |Real.cos θ - 1| * |(expZero (subRiemannianFreq ε θ) x r).2.1|
          ≤ ((2 * Real.pi / r) ^ 2 * ε ^ 2) * r :=
            mul_le_mul (h1_sub_cos.trans hsin_sq) hy_le (abs_nonneg _) (by positivity)
        _ = (2 * Real.pi) ^ 2 / r * ε ^ 2 := by field_simp [hr.ne']
    have hdz : |(expEps ε θ x r - expZero (subRiemannianFreq ε θ) x r).2.2| ≤
        (2 * Real.pi + 1) / 2 * ε ^ 2 := by
      rw [Prod.snd_sub, Prod.snd_sub, expEps_snd_snd_sub_expZero hε.ne', abs_mul, abs_div,
        abs_of_pos hε, abs_of_pos (zero_lt_two' ℝ)]
      have htri := abs_add_le (r * Real.sin θ) (ε * Real.sin (r * Real.sin θ / ε))
      rw [abs_mul, abs_of_pos hr, abs_mul, abs_of_pos hε] at htri
      have hsin1 : ε * |Real.sin (r * Real.sin θ / ε)| ≤ ε :=
        mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)
      have hsum : |r * Real.sin θ + ε * Real.sin (r * Real.sin θ / ε)| ≤ (2 * Real.pi + 1) * ε :=
        by linarith
      calc ε / 2 * |r * Real.sin θ + ε * Real.sin (r * Real.sin θ / ε)|
          ≤ ε / 2 * ((2 * Real.pi + 1) * ε) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (2 * Real.pi + 1) / 2 * ε ^ 2 := by ring
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, max_le_iff]
    exact ⟨hdx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε)),
      hdy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε)),
      hdz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ε))⟩

end SubRiemannianProblemAndExp

end Papers.arxiv_2511_20491
