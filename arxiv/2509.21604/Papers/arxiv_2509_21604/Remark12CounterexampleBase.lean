module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2509_21604.FourWaveTorus

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.Circle.AddCircle

/-!
# Base Construction for the Remark 1.2 Parameter-Varying Phase Counterexample

Provides the shared Riemannian distance estimates, the compact parameter space `c5ParamSet`,
the global smooth radial function `torusRadial`, the fixed `C^\infty` amplitude `c5AmpF`, and
the base `C^\infty` phase `c5BaseOmega` on `FourWaveTorusSpace 11`, together with its unique
critical zero and uniform-radius `q = 5` degeneracy lower bound.
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology
open scoped Papers.arxiv_2509_21604

noncomputable section

namespace Papers.arxiv_2509_21604

/-! ### Shared Riemannian distance and trigonometric helpers -/

/-- Elementary cosine upper bound `1 - \cos t \le t^2 / 2`. -/
lemma one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have h1 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have hc := Real.cos_two_mul (t / 2)
    have hs := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hc
    linarith
  have h2 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  nlinarith

/-- Straight-line upper bound on the Riemannian distance between two lifted points on
`FourWaveTorusSpace n`. -/
lemma edist_fourWaveCover_le_sqrt_sum_sq {n : ℕ} (x y x' y' : Fin n → ℝ) :
    (edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ≤
      Real.sqrt (∑ i : Fin n, ((x' i - x i) ^ 2 + (y' i - y i) ^ 2)) := by
  let Δx : Fin n → ℝ := x' - x
  let Δy : Fin n → ℝ := y' - y
  let γ : ℝ → FourWaveTorusSpace n := fun t ↦ fourWaveCover n (x + t • Δx, y + t • Δy)
  have hγ_line_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (x + s • Δx, y + s • Δy)) (Δx, Δy) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • Δx) Δx t := by
      simpa using (((hasDerivAt_id t).smul_const Δx).const_add x)
    have h2 : HasDerivAt (fun s : ℝ ↦ y + s • Δy) Δy t := by
      simpa using (((hasDerivAt_id t).smul_const Δy).const_add y)
    exact h1.prodMk h2
  have hγ_smooth : ContMDiffOn 𝓘(ℝ) (fourWaveModel n) 1 γ (Icc (0 : ℝ) 1) := by
    refine ((contMDiff_fourWaveCover n 1).comp ?_).contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hγ0 : γ 0 = fourWaveCover n (x, y) := by simp [γ]
  have hγ1 : γ 1 = fourWaveCover n (x', y') := by
    simp only [γ, one_smul, Δx, Δy, add_sub_cancel]
  let S : ℝ := ∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2)
  have hvel : ∀ t : ℝ, mfderiv 𝓘(ℝ) (fourWaveModel n) γ t (1 : ℝ) =
      ((Δx, Δy) : TangentSpace (fourWaveModel n) (γ t)) := fun t ↦ by
    have hline_mfd := hasMFDerivAt_iff_hasFDerivAt.mpr (hγ_line_deriv t).hasFDerivAt
    have hγ_mfd := (hasMFDerivAt_fourWaveCover n _).comp t hline_mfd
    have h1 : mfderiv 𝓘(ℝ) (fourWaveModel n) γ t (1 : ℝ) =
        ((ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ∘SL
          ContinuousLinearMap.toSpanSingleton ℝ (Δx, Δy)) (1 : ℝ) :
          TangentSpace (fourWaveModel n) (γ t)) :=
      DFunLike.congr_fun hγ_mfd.mfderiv (1 : ℝ)
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl
  have hlen : Manifold.pathELength (fourWaveModel n) γ 0 1 = ENNReal.ofReal (Real.sqrt S) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hcon : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ) (fourWaveModel n) γ t (1 : ℝ)‖ₑ =
        ENNReal.ofReal (Real.sqrt S) := fun t ↦ by
      rw [← ofReal_norm]
      congr 1
      rw [norm_eq_sqrt_real_inner, inner_fourWaveTorusSpace, hvel t]
      simp only [S, sq]
    have hfn : (fun t : ℝ ↦ ‖mfderiv 𝓘(ℝ) (fourWaveModel n) γ t 1‖ₑ) =
        fun _ ↦ ENNReal.ofReal (Real.sqrt S) := funext hcon
    rw [hfn, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  have he := TauCeti.IsRiemannianManifold.edist_le_pathELength (I := fourWaveModel n)
    hγ_smooth zero_le_one
  rw [hγ0, hγ1, hlen] at he
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg S)] at hto
  simpa only [S, Δx, Δy, Pi.sub_apply] using hto

/-- `1`-Lipschitz criterion on `FourWaveTorusSpace n` for functions whose covering lift is
`g ∘ L` with `|g'| ≤ 1` and `|L v| ≤ ‖v‖`. -/
private lemma lipschitz_fourWaveTorus_of_trig {n : ℕ}
    (h : FourWaveTorusSpace n → ℝ) (g g' : ℝ → ℝ)
    (L : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ)
    (hcomp : ∀ q, h (fourWaveCover n q) = g (L q))
    (hg_diff : ContDiff ℝ 1 g)
    (hg_deriv : ∀ t, HasDerivAt g (g' t) t)
    (hg'_bound : ∀ t, |g' t| ≤ 1)
    (hL_bound : ∀ (p : FourWaveTorusSpace n) (v : TangentSpace (fourWaveModel n) p),
      |L (v : (Fin n → ℝ) × (Fin n → ℝ))| ≤ ‖v‖) :
    ∀ p q : FourWaveTorusSpace n, |h p - h q| ≤ (edist p q).toReal := by
  have hh_smooth : ContMDiff (fourWaveModel n) 𝓘(ℝ) 1 h := by
    have hcov_loc := isLocalDiffeomorph_fourWaveCover n 1 le_rfl
    rw [← hcov_loc.contMDiff_comp_iff (surjective_fourWaveCover n) le_rfl]
    have hfun : h ∘ fourWaveCover n = g ∘ ⇑L := funext hcomp
    rw [hfun, contMDiff_iff_contDiff]
    exact hg_diff.comp (L.contDiff.of_le le_top)
  have hh_deriv_bound : ∀ (p : FourWaveTorusSpace n) (v : TangentSpace (fourWaveModel n) p),
      ‖mvfderiv (fourWaveModel n) h p v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := by
    intro p v
    obtain ⟨q, rfl⟩ := surjective_fourWaveCover n p
    have hh_md : MDifferentiableAt (fourWaveModel n) 𝓘(ℝ) h (fourWaveCover n q) :=
      (hh_smooth _).mdifferentiableAt one_ne_zero
    have hcov_md : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n)
        (fourWaveCover n) q :=
      (hasMFDerivAt_fourWaveCover n q).mdifferentiableAt
    have hfun : h ∘ fourWaveCover n = g ∘ ⇑L := funext hcomp
    have hfd : HasFDerivAt (g ∘ ⇑L) ((g' (L q)) • L) q :=
      (hg_deriv (L q)).comp_hasFDerivAt q L.hasFDerivAt
    have h1 := mvfderiv_comp_apply q hh_md hcov_md (v : (Fin n → ℝ) × (Fin n → ℝ))
    have h2 : mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n)
        (fourWaveCover n) q (v : (Fin n → ℝ) × (Fin n → ℝ)) = v := by
      rw [mfderiv_fourWaveCover]; rfl
    rw [h2, hfun, mvfderiv_eq_fderiv, hfd.fderiv] at h1
    have hval : mvfderiv (fourWaveModel n) h (fourWaveCover n q) v =
        g' (L q) * L (v : (Fin n → ℝ) × (Fin n → ℝ)) := by
      rw [← h1]; rfl
    rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [hval, Real.norm_eq_abs, abs_mul]
    calc |g' (L q)| * |L (v : (Fin n → ℝ) × (Fin n → ℝ))|
        ≤ 1 * |L (v : (Fin n → ℝ) × (Fin n → ℝ))| :=
          mul_le_mul_of_nonneg_right (hg'_bound _) (abs_nonneg _)
      _ = |L (v : (Fin n → ℝ) × (Fin n → ℝ))| := one_mul _
      _ ≤ ‖v‖ := hL_bound _ v
  intro p q
  have he := TauCeti.Manifold.edist_le_mul_riemannianEDist hh_smooth one_ne_zero
    hh_deriv_bound p q
  rw [ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out (I := fourWaveModel n) p q,
    edist_dist, Real.dist_eq] at he
  have hto := ENNReal.toReal_mono (edist_ne_top p q) he
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hto

private lemma abs_coord_le_norm_fst {n : ℕ} (i : Fin n) (p : FourWaveTorusSpace n)
    (v : TangentSpace (fourWaveModel n) p) :
    |(v : (Fin n → ℝ) × (Fin n → ℝ)).1 i| ≤ ‖v‖ := by
  have hsq : |v.1 i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_fourWaveTorusSpace, sq_abs]
    have hle1 : v.1 i ^ 2 ≤ v.1 i ^ 2 + v.2 i ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    exact hle1.trans (Finset.single_le_sum
      (fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
  rw [← Real.sqrt_sq (abs_nonneg (v.1 i)), ← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt hsq

private lemma abs_coord_le_norm_snd {n : ℕ} (i : Fin n) (p : FourWaveTorusSpace n)
    (v : TangentSpace (fourWaveModel n) p) :
    |(v : (Fin n → ℝ) × (Fin n → ℝ)).2 i| ≤ ‖v‖ := by
  have hsq : |v.2 i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_fourWaveTorusSpace, sq_abs]
    have hle1 : v.2 i ^ 2 ≤ v.1 i ^ 2 + v.2 i ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    exact hle1.trans (Finset.single_le_sum
      (fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
  rw [← Real.sqrt_sq (abs_nonneg (v.2 i)), ← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt hsq

/-! ### Base spaces, parameter set, bump, amplitude, and base phase -/

/-- Model Euclidean space `(Fin 11 → ℝ) × (Fin 11 → ℝ)` for `FourWaveTorusSpace 11`. -/
abbrev E11 : Type := (Fin 11 → ℝ) × (Fin 11 → ℝ)

/-- Continuous linear projection onto the `i`-th first coordinate of `E11`. -/
@[expose] def projFst11 (i : Fin 11) : E11 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin 11 → ℝ) (Fin 11 → ℝ))

/-- Continuous linear projection onto the `i`-th second coordinate of `E11`. -/
@[expose] def projSnd11 (i : Fin 11) : E11 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.snd ℝ (Fin 11 → ℝ) (Fin 11 → ℝ))

/-- Operator norm bound `‖projFst11 i‖ ≤ 1`. -/
lemma opNorm_projFst11_le (i : Fin 11) : ‖projFst11 i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul]
  exact (norm_le_pi_norm q.1 i).trans (le_max_left _ _)

/-- Operator norm bound `‖projSnd11 i‖ ≤ 1`. -/
lemma opNorm_projSnd11_le (i : Fin 11) : ‖projSnd11 i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul]
  exact (norm_le_pi_norm q.2 i).trans (le_max_right _ _)

/-- Compact parameter set `K = \{0\} \cup \{1/(m+2) \mid m \in \mathbb{N}\} \subset \mathbb{R}`. -/
@[expose] def c5ParamSet : Set ℝ :=
  insert (0 : ℝ) (Set.range fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2))

/-- The parameter set `c5ParamSet` is compact. -/
lemma isCompact_c5ParamSet : IsCompact c5ParamSet := by
  have htend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  simpa [c5ParamSet] using htend.isCompact_insert_range

/-- Every nonzero point `1/(m+2)` of `c5ParamSet` is isolated in the subspace topology. -/
lemma c5ParamSet_eq_eventually (m : ℕ) :
    ∀ᶠ k : c5ParamSet in 𝓝 ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩,
      k = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := by
  let k₀ : c5ParamSet := ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩
  have hδ_pos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by positivity
  filter_upwards [Metric.ball_mem_nhds k₀ hδ_pos] with k hk
  have hd : |(k : ℝ) - 1 / ((m : ℝ) + 2)| < 1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
    simpa [k₀, Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hk
  rcases k.2 with hk0 | ⟨m', hm'⟩
  · rw [hk0, zero_sub, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))] at hd
    have hbad : 1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3)) ≤ 1 / ((m : ℝ) + 2) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      nlinarith
    linarith
  · by_contra hne
    have hne_m : m' ≠ m := fun he ↦ hne (Subtype.ext (by simp only [← hm', he]))
    rw [← hm'] at hd
    have hgap : 1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3)) ≤
        |1 / ((m' : ℝ) + 2) - 1 / ((m : ℝ) + 2)| := by
      have ha : ((m' : ℝ) + 2) ≠ 0 := by positivity
      have hb : ((m : ℝ) + 2) ≠ 0 := by positivity
      have hsub : 1 / ((m' : ℝ) + 2) - 1 / ((m : ℝ) + 2) =
          ((m : ℝ) - (m' : ℝ)) / (((m' : ℝ) + 2) * ((m : ℝ) + 2)) := by
        field_simp [ha, hb]; ring
      rw [hsub, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((m' : ℝ) + 2) * ((m : ℝ) + 2))]
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · have hnat : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        have hle1 : (1 : ℝ) ≤ |(m : ℝ) - (m' : ℝ)| := by
          rw [abs_of_pos (by linarith)]; linarith
        have hden : ((m' : ℝ) + 2) * ((m : ℝ) + 2) ≤ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 3) := by
          nlinarith
        calc 1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3))
            ≤ 1 / (((m' : ℝ) + 2) * ((m : ℝ) + 2)) :=
              one_div_le_one_div_of_le (by positivity) hden
          _ ≤ |(m : ℝ) - (m' : ℝ)| / (((m' : ℝ) + 2) * ((m : ℝ) + 2)) :=
              div_le_div_of_nonneg_right hle1 (by positivity)
      · have hnat : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast hgt
        have hdiff : |(m : ℝ) - (m' : ℝ)| = (m' : ℝ) - (m : ℝ) := by
          rw [abs_of_neg (by linarith)]; ring
        rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
        have hstep : (m' : ℝ) + 2 ≤ ((m' : ℝ) - (m : ℝ)) * (2 * ((m : ℝ) + 3)) := by nlinarith
        nlinarith
    linarith

/-- Global smooth radial function on `FourWaveTorusSpace 11`. -/
def torusRadial (p : FourWaveTorusSpace 11) : ℝ :=
  ∑ i : Fin 11, ((1 - (AddCircle.toCircle (p.ofWithMetric.1 i) : ℂ).re) +
    (1 - (AddCircle.toCircle (p.ofWithMetric.2 i) : ℂ).re))

/-- Covering lift of `torusRadial` to `E11`. -/
@[expose] def torusRadialLift (q : E11) : ℝ :=
  ∑ i : Fin 11, ((1 - Real.cos (q.1 i)) + (1 - Real.cos (q.2 i)))

/-- Compatibility of `torusRadial` with the covering map `fourWaveCover 11`. -/
lemma torusRadial_comp_cover (q : E11) :
    torusRadial (fourWaveCover 11 q) = torusRadialLift q := by
  simp only [torusRadial, torusRadialLift, ofWithMetric_fourWaveCover, torus2PiCover_apply,
    AddCircle.re_toCircle_coe]
  have hpi : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
  simp only [hpi, one_mul]

/-- Nonnegativity of `torusRadialLift`. -/
lemma torusRadialLift_nonneg (q : E11) : 0 ≤ torusRadialLift q :=
  Finset.sum_nonneg fun _ _ ↦
    add_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sub_nonneg.mpr (Real.cos_le_one _))

/-- Nonnegativity of `torusRadial`. -/
lemma torusRadial_nonneg (p : FourWaveTorusSpace 11) : 0 ≤ torusRadial p := by
  obtain ⟨q, rfl⟩ := surjective_fourWaveCover 11 p
  rw [torusRadial_comp_cover]
  exact torusRadialLift_nonneg q

/-- `torusRadial` vanishes if and only if the point is the origin `fourWaveCover 11 (0, 0)`. -/
lemma torusRadial_eq_zero_iff (p : FourWaveTorusSpace 11) :
    torusRadial p = 0 ↔ p = fourWaveCover 11 (0, 0) := by
  constructor
  · intro h0
    obtain ⟨⟨x, y⟩, rfl⟩ := surjective_fourWaveCover 11 p
    rw [torusRadial_comp_cover, torusRadialLift] at h0
    have hterm : ∀ i : Fin 11, (1 - Real.cos (x i)) + (1 - Real.cos (y i)) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        add_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
          (sub_nonneg.mpr (Real.cos_le_one _))).mp h0 i (Finset.mem_univ i)
    have hcoe0 : ∀ t : ℝ, Real.cos t = 1 → (t : AddCircle (2 * Real.pi)) = (0 : ℝ) := by
      intro t ht
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff t).mp ht
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-k, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg, add_zero]
      linarith
    apply TauCeti.WithMetric.ofWithMetric_injective
    simp only [ofWithMetric_fourWaveCover, Prod.mk.injEq]
    constructor <;> ext i
    · have hci : Real.cos (x i) = 1 := by
        linarith [hterm i, Real.cos_le_one (x i), Real.cos_le_one (y i)]
      simpa [torus2PiCover_apply] using hcoe0 (x i) hci
    · have hci : Real.cos (y i) = 1 := by
        linarith [hterm i, Real.cos_le_one (x i), Real.cos_le_one (y i)]
      simpa [torus2PiCover_apply] using hcoe0 (y i) hci
  · rintro rfl
    simp [torusRadial_comp_cover, torusRadialLift]

/-- Smoothness of `torusRadialLift` on `E11`. -/
lemma contDiff_torusRadialLift : ContDiff ℝ ∞ torusRadialLift := by
  refine ContDiff.sum fun i _ ↦ ?_
  exact (contDiff_const.sub (Real.contDiff_cos.comp (projFst11 i).contDiff)).add
    (contDiff_const.sub (Real.contDiff_cos.comp (projSnd11 i).contDiff))

/-- Smoothness of `torusRadial` on `FourWaveTorusSpace 11`. -/
lemma contMDiff_torusRadial : ContMDiff (fourWaveModel 11) 𝓘(ℝ) ∞ torusRadial := by
  have hcov_loc := isLocalDiffeomorph_fourWaveCover 11 ∞ (by simp)
  rw [← hcov_loc.contMDiff_comp_iff (surjective_fourWaveCover 11) le_rfl]
  have heq : torusRadial ∘ fourWaveCover 11 = torusRadialLift := funext torusRadial_comp_cover
  rw [heq, contMDiff_iff_contDiff]
  exact contDiff_torusRadialLift

/-- Smooth bump function on `ℝ` equal to `1` on `[-1/2, 1/2]` and `0` outside `(-1, 1)`. -/
@[expose] def c5Bump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- `c5Bump` equals `1` on `|t| ≤ 1 / 2`. -/
lemma c5Bump_eq_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) : c5Bump t = 1 :=
  c5Bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, c5Bump] using ht)

/-- `c5Bump` vanishes for `1 ≤ |t|`. -/
lemma c5Bump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : c5Bump t = 0 :=
  c5Bump.zero_of_le_dist (by simpa [Real.dist_eq, c5Bump] using ht)

/-- Fixed `k`-independent `C^\infty` amplitude `F(p) = \beta(4 R(p))`. -/
def c5AmpF (p : FourWaveTorusSpace 11) : ℝ := c5Bump (4 * torusRadial p)

/-- `C^2` regularity of the fixed amplitude `c5AmpF`. -/
lemma contMDiff_c5AmpF : ContMDiff (fourWaveModel 11) 𝓘(ℝ) 2 c5AmpF := by
  have hinf : ContMDiff (fourWaveModel 11) 𝓘(ℝ) ∞ c5AmpF :=
    c5Bump.contDiff.contMDiff.comp (contMDiff_const.mul contMDiff_torusRadial)
  exact hinf.of_le (by norm_cast)

/-- Nonnegativity of `c5AmpF`. -/
lemma c5AmpF_nonneg (p : FourWaveTorusSpace 11) : 0 ≤ c5AmpF p := c5Bump.nonneg

/-- `c5AmpF` equals `1` where `torusRadial p ≤ 1 / 8`. -/
lemma c5AmpF_eq_one_of_le {p : FourWaveTorusSpace 11} (hp : torusRadial p ≤ 1 / 8) :
    c5AmpF p = 1 := by
  apply c5Bump_eq_one_of_abs_le
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (torusRadial_nonneg p))]
  linarith

/-- `c5AmpF` vanishes where `1 / 4 ≤ torusRadial p`. -/
lemma c5AmpF_eq_zero_of_ge {p : FourWaveTorusSpace 11} (hp : 1 / 4 ≤ torusRadial p) :
    c5AmpF p = 0 := by
  apply c5Bump_eq_zero_of_one_le
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (torusRadial_nonneg p))]
  linarith

/-- Base `C^\infty` phase `\Omega_0(p) = R(p)^3 \cos(x^0)`. -/
def c5BaseOmega (p : FourWaveTorusSpace 11) : ℝ :=
  torusRadial p ^ 3 * (AddCircle.toCircle (p.ofWithMetric.1 0) : ℂ).re

/-- Covering lift of `c5BaseOmega` to `E11`. -/
@[expose] def c5BaseOmegaLift (q : E11) : ℝ :=
  torusRadialLift q ^ 3 * Real.cos (q.1 0)

/-- Compatibility of `c5BaseOmega` with the covering map `fourWaveCover 11`. -/
lemma c5BaseOmega_comp_cover (q : E11) :
    c5BaseOmega (fourWaveCover 11 q) = c5BaseOmegaLift q := by
  simp only [c5BaseOmega, c5BaseOmegaLift, torusRadial_comp_cover, ofWithMetric_fourWaveCover,
    torus2PiCover_apply, AddCircle.re_toCircle_coe]
  have hpi : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
  rw [hpi, one_mul]

/-- Smoothness of `c5BaseOmegaLift` on `E11`. -/
lemma contDiff_c5BaseOmegaLift : ContDiff ℝ ∞ c5BaseOmegaLift :=
  (contDiff_torusRadialLift.pow 3).mul (Real.contDiff_cos.comp (projFst11 0).contDiff)

/-- Smoothness of `c5BaseOmega` on `FourWaveTorusSpace 11`. -/
lemma contMDiff_c5BaseOmega : ContMDiff (fourWaveModel 11) 𝓘(ℝ) ∞ c5BaseOmega := by
  have hcov_loc := isLocalDiffeomorph_fourWaveCover 11 ∞ (by simp)
  rw [← hcov_loc.contMDiff_comp_iff (surjective_fourWaveCover 11) le_rfl]
  have heq : c5BaseOmega ∘ fourWaveCover 11 = c5BaseOmegaLift := funext c5BaseOmega_comp_cover
  rw [heq, contMDiff_iff_contDiff]
  exact contDiff_c5BaseOmegaLift

private def c5BasePartialX (q : E11) (i : Fin 11) : ℝ :=
  if i = 0 then
    torusRadialLift q ^ 2 * Real.sin (q.1 0) * (3 * Real.cos (q.1 0) - torusRadialLift q)
  else
    3 * torusRadialLift q ^ 2 * Real.sin (q.1 i) * Real.cos (q.1 0)

private def c5BasePartialY (q : E11) (i : Fin 11) : ℝ :=
  3 * torusRadialLift q ^ 2 * Real.sin (q.2 i) * Real.cos (q.1 0)

private def c5BaseFDeriv (q : E11) : E11 →L[ℝ] ℝ :=
  ∑ i : Fin 11, (c5BasePartialX q i • projFst11 i + c5BasePartialY q i • projSnd11 i)

private lemma c5BaseFDeriv_apply (q v : E11) :
    c5BaseFDeriv q v = ∑ i : Fin 11, (c5BasePartialX q i * v.1 i + c5BasePartialY q i * v.2 i) := by
  simp [c5BaseFDeriv, projFst11, projSnd11]

private lemma hasFDerivAt_c5BaseOmegaLift (q : E11) :
    HasFDerivAt c5BaseOmegaLift (c5BaseFDeriv q) q := by
  have hR_fd : HasFDerivAt torusRadialLift
      (∑ i : Fin 11, (Real.sin (q.1 i) • projFst11 i + Real.sin (q.2 i) • projSnd11 i)) q := by
    have hfun : torusRadialLift = ∑ i : Fin 11, fun r : E11 ↦
        (1 - Real.cos (r.1 i)) + (1 - Real.cos (r.2 i)) := by
      ext r; simp [torusRadialLift]
    rw [hfun]
    refine HasFDerivAt.sum fun i _ ↦ ?_
    have h1 : HasFDerivAt (fun r : E11 ↦ 1 - Real.cos (r.1 i))
        (Real.sin (q.1 i) • projFst11 i) q := by
      have hc := (Real.hasDerivAt_cos (projFst11 i q)).comp_hasFDerivAt q (projFst11 i).hasFDerivAt
      have hsub : HasFDerivAt (fun r : E11 ↦ 1 - Real.cos (r.1 i))
          (0 - (-Real.sin (projFst11 i q)) • projFst11 i) q :=
        (hasFDerivAt_const (1 : ℝ) q).sub hc
      convert hsub using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [projFst11]
    have h2 : HasFDerivAt (fun r : E11 ↦ 1 - Real.cos (r.2 i))
        (Real.sin (q.2 i) • projSnd11 i) q := by
      have hc := (Real.hasDerivAt_cos (projSnd11 i q)).comp_hasFDerivAt q (projSnd11 i).hasFDerivAt
      have hsub : HasFDerivAt (fun r : E11 ↦ 1 - Real.cos (r.2 i))
          (0 - (-Real.sin (projSnd11 i q)) • projSnd11 i) q :=
        (hasFDerivAt_const (1 : ℝ) q).sub hc
      convert hsub using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [projSnd11]
    exact h1.add h2
  have hR3_fd : HasFDerivAt (fun r : E11 ↦ torusRadialLift r ^ 3)
      ((3 * torusRadialLift q ^ 2) •
        ∑ i : Fin 11, (Real.sin (q.1 i) • projFst11 i + Real.sin (q.2 i) • projSnd11 i)) q := by
    have hp := hR_fd.pow 3
    convert hp using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    ring
  have hcos_fd : HasFDerivAt (fun r : E11 ↦ Real.cos (r.1 0))
      ((-Real.sin (q.1 0)) • projFst11 0) q :=
    (Real.hasDerivAt_cos (projFst11 0 q)).comp_hasFDerivAt q (projFst11 0).hasFDerivAt
  have hmul : HasFDerivAt c5BaseOmegaLift
      (torusRadialLift q ^ 3 • ((-Real.sin (q.1 0)) • projFst11 0) +
        Real.cos (q.1 0) •
          ((3 * torusRadialLift q ^ 2) •
            ∑ i : Fin 11, (Real.sin (q.1 i) • projFst11 i + Real.sin (q.2 i) • projSnd11 i))) q :=
    hR3_fd.mul hcos_fd
  convert hmul using 1
  refine ContinuousLinearMap.ext fun ⟨vx, vy⟩ ↦ ?_
  rw [c5BaseFDeriv_apply]
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, projFst11, projSnd11,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 11)),
    ← Finset.add_sum_erase Finset.univ
      (fun i : Fin 11 ↦ Real.sin (q.1 i) * vx i + Real.sin (q.2 i) * vy i)
      (Finset.mem_univ (0 : Fin 11))]
  simp only [c5BasePartialX, c5BasePartialY, ↓reduceIte]
  have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin 11),
      ((if i = 0 then
          torusRadialLift q ^ 2 * Real.sin (q.1 0) * (3 * Real.cos (q.1 0) - torusRadialLift q)
        else 3 * torusRadialLift q ^ 2 * Real.sin (q.1 i) * Real.cos (q.1 0)) * vx i +
        3 * torusRadialLift q ^ 2 * Real.sin (q.2 i) * Real.cos (q.1 0) * vy i) =
      Real.cos (q.1 0) * (3 * torusRadialLift q ^ 2 *
        ∑ i ∈ Finset.univ.erase (0 : Fin 11), (Real.sin (q.1 i) * vx i +
          Real.sin (q.2 i) * vy i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    ring
  rw [hrest]
  ring

private lemma mvfderiv_c5BaseOmega (q : E11) :
    mvfderiv (fourWaveModel 11) c5BaseOmega (fourWaveCover 11 q) = c5BaseFDeriv q := by
  have hΩ_md : MDifferentiableAt (fourWaveModel 11) 𝓘(ℝ) c5BaseOmega (fourWaveCover 11 q) :=
    (contMDiff_c5BaseOmega _).mdifferentiableAt (by simp)
  have hcov_md : MDifferentiableAt 𝓘(ℝ, E11) (fourWaveModel 11) (fourWaveCover 11) q :=
    (hasMFDerivAt_fourWaveCover 11 q).mdifferentiableAt
  have hcomp_eq : c5BaseOmega ∘ fourWaveCover 11 = c5BaseOmegaLift :=
    funext c5BaseOmega_comp_cover
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := mvfderiv_comp_apply q hΩ_md hcov_md (v : E11)
  have h2 : mfderiv 𝓘(ℝ, E11) (fourWaveModel 11) (fourWaveCover 11) q (v : E11) = v := by
    rw [mfderiv_fourWaveCover]; rfl
  rw [h2] at h1
  rw [← h1, hcomp_eq, mvfderiv_eq_fderiv, (hasFDerivAt_c5BaseOmegaLift q).fderiv]
  rfl

private lemma covectorNormGrad_c5BaseOmega (q : E11) :
    covectorNormGrad (I := fourWaveModel 11) c5BaseOmega (fourWaveCover 11 q) =
      Real.sqrt (∑ i : Fin 11, (c5BasePartialX q i ^ 2 + c5BasePartialY q i ^ 2)) := by
  let p := fourWaveCover 11 q
  let g₀ : TangentSpace (fourWaveModel 11) p := (c5BasePartialX q, c5BasePartialY q)
  have hriesz : rieszDual (I := fourWaveModel 11) p
      (mvfderiv (fourWaveModel 11) c5BaseOmega p) = g₀ := by
    symm
    refine (Riemannian.Tensor.eq_rieszDual_iff_inner_eq (I := fourWaveModel 11)).2 fun w ↦ ?_
    rw [mvfderiv_c5BaseOmega, inner_fourWaveTorusSpace]
    exact (c5BaseFDeriv_apply q (w : E11)).symm
  have hcov : covectorNormGrad (I := fourWaveModel 11) c5BaseOmega p =
      ‖rieszDual (I := fourWaveModel 11) p (mvfderiv (fourWaveModel 11) c5BaseOmega p)‖ := rfl
  rw [hcov, hriesz, norm_eq_sqrt_real_inner, inner_fourWaveTorusSpace]
  simp only [g₀, sq]

/-- The critical zero set of `c5BaseOmega` is the singleton `{fourWaveCover 11 (0, 0)}`. -/
lemma criticalZeroSet_c5BaseOmega :
    criticalZeroSet (fourWaveModel 11) c5BaseOmega = {fourWaveCover 11 (0, 0)} := by
  ext p
  simp only [mem_criticalZeroSet, mem_singleton_iff]
  constructor
  · rintro ⟨hΩ0, hmv0⟩
    obtain ⟨q, rfl⟩ := surjective_fourWaveCover 11 p
    rw [c5BaseOmega_comp_cover, c5BaseOmegaLift, mul_eq_zero, pow_eq_zero_iff (by norm_num)] at hΩ0
    rcases hΩ0 with hR0 | hcos0
    · exact (torusRadial_eq_zero_iff (fourWaveCover 11 q)).mp
        (by rw [torusRadial_comp_cover]; exact hR0)
    · exfalso
      have hR_ge : 1 ≤ torusRadialLift q := by
        have h1 : (1 - Real.cos (q.1 0)) + (1 - Real.cos (q.2 0)) ≤ torusRadialLift q :=
          Finset.single_le_sum (fun i _ ↦ add_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
            (sub_nonneg.mpr (Real.cos_le_one _))) (Finset.mem_univ (0 : Fin 11))
        linarith [Real.cos_le_one (q.2 0)]
      have hsin_ne : Real.sin (q.1 0) ≠ 0 := by
        intro hs
        have hsq := Real.sin_sq_add_cos_sq (q.1 0)
        rw [hs, hcos0] at hsq
        norm_num at hsq
      have hfd0 : c5BaseFDeriv q (Pi.single 0 1, 0) = 0 := by
        have hv : c5BaseFDeriv q (Pi.single 0 1, 0) =
            (0 : TangentSpace (fourWaveModel 11) (fourWaveCover 11 q) →L[ℝ] ℝ)
              ((Pi.single 0 1, 0) : TangentSpace (fourWaveModel 11) (fourWaveCover 11 q)) :=
          DFunLike.congr_fun (mvfderiv_c5BaseOmega q ▸ hmv0) (Pi.single 0 1, 0)
        exact hv.trans rfl
      rw [c5BaseFDeriv_apply, Finset.sum_eq_single (0 : Fin 11)] at hfd0
      · simp only [Pi.single_eq_same, Pi.zero_apply, mul_one, mul_zero, add_zero,
          c5BasePartialX, ↓reduceIte, hcos0, mul_zero, zero_sub] at hfd0
        have hR_pos : 0 < torusRadialLift q := by linarith
        have hprod_ne : torusRadialLift q ^ 2 * Real.sin (q.1 0) * (-torusRadialLift q) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hR_pos.ne') hsin_ne) (neg_ne_zero.mpr hR_pos.ne')
        exact hprod_ne hfd0
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ 0) h
  · rintro rfl
    refine ⟨by simp [c5BaseOmega_comp_cover, c5BaseOmegaLift, torusRadialLift], ?_⟩
    rw [mvfderiv_c5BaseOmega]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change c5BaseFDeriv (0, 0) (v : E11) = 0
    rw [c5BaseFDeriv_apply]
    have hR0 : torusRadialLift (0, 0) = 0 := by simp [torusRadialLift]
    simp [c5BasePartialX, c5BasePartialY, hR0]

/-- Uniform-radius `q = 5` degeneracy lower bound for `c5BaseOmega` on `B_{1/20}(0)`. -/
lemma c5BaseOmega_degeneracy_radius :
    ∀ b : FourWaveTorusSpace 11,
      (edist (fourWaveCover 11 (0, 0)) b).toReal < 1 / 20 →
      (1 / 128 : ℝ) * (edist (fourWaveCover 11 (0, 0)) b).toReal ^ (5 : ℝ) ≤
        covectorNormGrad (I := fourWaveModel 11) c5BaseOmega b := by
  intro b hb
  obtain ⟨⟨x₀, y₀⟩, rfl⟩ := surjective_fourWaveCover 11 b
  let x : Fin 11 → ℝ := fun i ↦ x₀ i - (round (x₀ i / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
  let y : Fin 11 → ℝ := fun i ↦ y₀ i - (round (y₀ i / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
  have hcov_eq : fourWaveCover 11 (x₀, y₀) = fourWaveCover 11 (x, y) := by
    apply TauCeti.WithMetric.ofWithMetric_injective
    simp only [ofWithMetric_fourWaveCover, Prod.mk.injEq]
    have hshift : ∀ t : ℝ,
        (t : AddCircle (2 * Real.pi)) =
          ((t - (round (t / (2 * Real.pi)) : ℝ) * (2 * Real.pi) : ℝ) :
            AddCircle (2 * Real.pi)) := fun t ↦ by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-round (t / (2 * Real.pi)), ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg]
      ring
    exact ⟨funext fun i ↦ by rw [torus2PiCover_apply, torus2PiCover_apply]; exact hshift (x₀ i),
      funext fun i ↦ by rw [torus2PiCover_apply, torus2PiCover_apply]; exact hshift (y₀ i)⟩
  rw [hcov_eq] at hb ⊢
  have hpi_bound : ∀ t : ℝ, |t - (round (t / (2 * Real.pi)) : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
    intro t
    have hr := abs_sub_round (t / (2 * Real.pi))
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hmul := mul_le_mul_of_nonneg_right hr h2pi.le
    have hrew : |t / (2 * Real.pi) - (round (t / (2 * Real.pi)) : ℝ)| * (2 * Real.pi) =
        |t - (round (t / (2 * Real.pi)) : ℝ) * (2 * Real.pi)| := by
      calc |t / (2 * Real.pi) - (round (t / (2 * Real.pi)) : ℝ)| * (2 * Real.pi)
          = |t / (2 * Real.pi) - (round (t / (2 * Real.pi)) : ℝ)| * |2 * Real.pi| := by
              rw [abs_of_pos h2pi]
        _ = |(t / (2 * Real.pi) - (round (t / (2 * Real.pi)) : ℝ)) * (2 * Real.pi)| :=
              (abs_mul _ _).symm
        _ = |t - (round (t / (2 * Real.pi)) : ℝ) * (2 * Real.pi)| := by
              congr 1; field_simp [h2pi.ne']
    linarith
  have hcoord_small : ∀ (t : ℝ), |t| ≤ Real.pi →
      |Real.cos t - 1| < 1 / 20 → |Real.sin t| < 1 / 20 → |t| ≤ 1 / 10 := by
    intro t ht hcos hsin
    have hcos_pos : 0 < Real.cos t := by
      have := (abs_lt.mp hcos).1
      linarith
    have ht_lt_half : |t| < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hnp : Real.cos |t| ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)
      rw [Real.cos_abs] at hnp
      linarith
    have hjordan : 2 / Real.pi * |t| ≤ Real.sin |t| :=
      Real.mul_le_sin (abs_nonneg t) ht_lt_half.le
    have hsin_abs : Real.sin |t| = |Real.sin t| := by
      rcases le_or_gt 0 t with h | h
      · have ht_le : t ≤ Real.pi := by rwa [abs_of_nonneg h] at ht
        rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h ht_le)]
      · have hsin_neg : Real.sin t < 0 := by
          have h1 : 0 < -t := neg_pos.mpr h
          have h2 : -t < Real.pi := by linarith [abs_of_neg h, Real.pi_pos]
          have hpos : 0 < Real.sin (-t) := Real.sin_pos_of_pos_of_lt_pi h1 h2
          rw [Real.sin_neg] at hpos
          linarith
        rw [abs_of_neg h, Real.sin_neg, abs_of_neg hsin_neg]
    rw [hsin_abs] at hjordan
    have h1 : 2 * |t| < Real.pi * (1 / 20) := by
      have hlt := lt_of_le_of_lt hjordan hsin
      have hmul : 2 * |t| / Real.pi = 2 / Real.pi * |t| := (div_mul_eq_mul_div 2 Real.pi |t|).symm
      rw [← hmul, div_lt_iff₀ Real.pi_pos] at hlt
      linarith
    linarith [Real.pi_lt_four]
  have hxy_small : ∀ i : Fin 11, |x i| ≤ 1 / 10 ∧ |y i| ≤ 1 / 10 := by
    intro i
    have hlip_re_fst := lipschitz_fourWaveTorus_of_trig
      (fun p : FourWaveTorusSpace 11 ↦ (AddCircle.toCircle (p.ofWithMetric.1 i) : ℂ).re)
      Real.cos (fun t ↦ -Real.sin t) (projFst11 i)
      (fun q ↦ by
        simp only [ofWithMetric_fourWaveCover, torus2PiCover_apply, AddCircle.re_toCircle_coe,
          projFst11, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_fst']
        have hpi : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
        rw [hpi, one_mul])
      Real.contDiff_cos Real.hasDerivAt_cos
      (fun t ↦ by rw [abs_neg]; exact Real.abs_sin_le_one t)
      (abs_coord_le_norm_fst i)
    have hlip_im_fst := lipschitz_fourWaveTorus_of_trig
      (fun p : FourWaveTorusSpace 11 ↦ (AddCircle.toCircle (p.ofWithMetric.1 i) : ℂ).im)
      Real.sin Real.cos (projFst11 i)
      (fun q ↦ by
        simp only [ofWithMetric_fourWaveCover, torus2PiCover_apply, AddCircle.im_toCircle_coe,
          projFst11, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_fst']
        have hpi : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
        rw [hpi, one_mul])
      Real.contDiff_sin Real.hasDerivAt_sin
      Real.abs_cos_le_one (abs_coord_le_norm_fst i)
    have hlip_re_snd := lipschitz_fourWaveTorus_of_trig
      (fun p : FourWaveTorusSpace 11 ↦ (AddCircle.toCircle (p.ofWithMetric.2 i) : ℂ).re)
      Real.cos (fun t ↦ -Real.sin t) (projSnd11 i)
      (fun q ↦ by
        simp only [ofWithMetric_fourWaveCover, torus2PiCover_apply, AddCircle.re_toCircle_coe,
          projSnd11, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_snd']
        have hpi : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
        rw [hpi, one_mul])
      Real.contDiff_cos Real.hasDerivAt_cos
      (fun t ↦ by rw [abs_neg]; exact Real.abs_sin_le_one t)
      (abs_coord_le_norm_snd i)
    have hlip_im_snd := lipschitz_fourWaveTorus_of_trig
      (fun p : FourWaveTorusSpace 11 ↦ (AddCircle.toCircle (p.ofWithMetric.2 i) : ℂ).im)
      Real.sin Real.cos (projSnd11 i)
      (fun q ↦ by
        simp only [ofWithMetric_fourWaveCover, torus2PiCover_apply, AddCircle.im_toCircle_coe,
          projSnd11, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_snd']
        have hpi : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
        rw [hpi, one_mul])
      Real.contDiff_sin Real.hasDerivAt_sin
      Real.abs_cos_le_one (abs_coord_le_norm_snd i)
    have hpi1 : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
    have hx_cos : |Real.cos (x i) - 1| < 1 / 20 := by
      have h := (hlip_re_fst (fourWaveCover 11 (x, y)) (fourWaveCover 11 (0, 0))).trans_lt
        (by rwa [edist_comm])
      simpa [ofWithMetric_fourWaveCover, torus2PiCover_apply, AddCircle.re_toCircle_coe, hpi1]
        using h
    have hx_sin : |Real.sin (x i)| < 1 / 20 := by
      have h := (hlip_im_fst (fourWaveCover 11 (x, y)) (fourWaveCover 11 (0, 0))).trans_lt
        (by rwa [edist_comm])
      simpa [ofWithMetric_fourWaveCover, torus2PiCover_apply, AddCircle.im_toCircle_coe, hpi1]
        using h
    have hy_cos : |Real.cos (y i) - 1| < 1 / 20 := by
      have h := (hlip_re_snd (fourWaveCover 11 (x, y)) (fourWaveCover 11 (0, 0))).trans_lt
        (by rwa [edist_comm])
      simpa [ofWithMetric_fourWaveCover, torus2PiCover_apply, AddCircle.re_toCircle_coe, hpi1]
        using h
    have hy_sin : |Real.sin (y i)| < 1 / 20 := by
      have h := (hlip_im_snd (fourWaveCover 11 (x, y)) (fourWaveCover 11 (0, 0))).trans_lt
        (by rwa [edist_comm])
      simpa [ofWithMetric_fourWaveCover, torus2PiCover_apply, AddCircle.im_toCircle_coe, hpi1]
        using h
    exact ⟨hcoord_small (x i) (hpi_bound (x₀ i)) hx_cos hx_sin,
      hcoord_small (y i) (hpi_bound (y₀ i)) hy_cos hy_sin⟩
  have hsin_ge_half : ∀ t : ℝ, |t| ≤ 1 / 10 → |t| / 2 ≤ |Real.sin t| := by
    intro t ht
    have ht_pi : |t| ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hj := Real.mul_le_sin (abs_nonneg t) ht_pi
    have hsin_abs : Real.sin |t| = |Real.sin t| := by
      rcases le_or_gt 0 t with h | h
      · have ht_le : t ≤ Real.pi := by linarith [abs_of_nonneg h, Real.pi_gt_three]
        rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h ht_le)]
      · have hsin_neg : Real.sin t < 0 := by
          have h1 : 0 < -t := neg_pos.mpr h
          have h2 : -t < Real.pi := by linarith [abs_of_neg h, Real.pi_gt_three]
          have hpos : 0 < Real.sin (-t) := Real.sin_pos_of_pos_of_lt_pi h1 h2
          rw [Real.sin_neg] at hpos
          linarith
        rw [abs_of_neg h, Real.sin_neg, abs_of_neg hsin_neg]
    rw [hsin_abs] at hj
    have hcoeff : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith [Real.pi_lt_four]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg t)
    linarith
  have hone_sub_cos_ge : ∀ t : ℝ, |t| ≤ 1 / 10 → t ^ 2 / 8 ≤ 1 - Real.cos t := by
    intro t ht
    have hhalf : |t / 2| ≤ 1 / 10 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hs := hsin_ge_half (t / 2) hhalf
    have hsq : (|t / 2| / 2) ^ 2 ≤ |Real.sin (t / 2)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs 2
    rw [sq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsq
    have hcos_id : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (t / 2)
      have h2 := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h1
      linarith
    have hsq' : t ^ 2 / 16 ≤ Real.sin (t / 2) ^ 2 := by
      have : (|t| / 2 / 2) ^ 2 = t ^ 2 / 16 := by rw [div_pow, div_pow, sq_abs]; ring
      linarith
    linarith
  have hcos_x0_ge : 1 / 2 ≤ Real.cos (x 0) := by
    have h1 := one_sub_cos_le_half_sq (x 0)
    have hx0 : x 0 ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hxy_small 0).1 2
    linarith
  have hR_le : torusRadialLift (x, y) ≤ 1 / 2 := by
    have hsum_le : torusRadialLift (x, y) ≤ ∑ _i : Fin 11, ((1 / 100 : ℝ)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hx_sq : x i ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hxy_small i).1 2
      have hy_sq : y i ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hxy_small i).2 2
      linarith [one_sub_cos_le_half_sq (x i), one_sub_cos_le_half_sq (y i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    linarith
  let S₂ : ℝ := ∑ i : Fin 11, (x i ^ 2 + y i ^ 2)
  have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hR_ge : S₂ / 8 ≤ torusRadialLift (x, y) := by
    have hsum : ∑ i : Fin 11, (x i ^ 2 / 8 + y i ^ 2 / 8) ≤ torusRadialLift (x, y) :=
      Finset.sum_le_sum fun i _ ↦
        add_le_add (hone_sub_cos_ge (x i) (hxy_small i).1)
          (hone_sub_cos_ge (y i) (hxy_small i).2)
    have heq : ∑ i : Fin 11, (x i ^ 2 / 8 + y i ^ 2 / 8) = S₂ / 8 := by
      dsimp only [S₂]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hsin_sum_ge : S₂ / 4 ≤ ∑ i : Fin 11, (Real.sin (x i) ^ 2 + Real.sin (y i) ^ 2) := by
    have hsum : ∑ i : Fin 11, (x i ^ 2 / 4 + y i ^ 2 / 4) ≤
        ∑ i : Fin 11, (Real.sin (x i) ^ 2 + Real.sin (y i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_
      · have h1 := pow_le_pow_left₀ (by positivity) (hsin_ge_half (x i) (hxy_small i).1) 2
        rw [div_pow, sq_abs, sq_abs] at h1; linarith
      · have h1 := pow_le_pow_left₀ (by positivity) (hsin_ge_half (y i) (hxy_small i).2) 2
        rw [div_pow, sq_abs, sq_abs] at h1; linarith
    have heq : ∑ i : Fin 11, (x i ^ 2 / 4 + y i ^ 2 / 4) = S₂ / 4 := by
      dsimp only [S₂]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hgrad_sq_ge : torusRadialLift (x, y) ^ 4 * (S₂ / 4) ≤
      ∑ i : Fin 11, (c5BasePartialX (x, y) i ^ 2 + c5BasePartialY (x, y) i ^ 2) := by
    have hmul_le : torusRadialLift (x, y) ^ 4 * (S₂ / 4) ≤
        torusRadialLift (x, y) ^ 4 *
          ∑ i : Fin 11, (Real.sin (x i) ^ 2 + Real.sin (y i) ^ 2) :=
      mul_le_mul_of_nonneg_left hsin_sum_ge (pow_nonneg (torusRadialLift_nonneg _) 4)
    refine hmul_le.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hf1 : (1 : ℝ) ≤ 3 * Real.cos (x 0) := by linarith
    have hf0 : (1 : ℝ) ≤ 3 * Real.cos (x 0) - torusRadialLift (x, y) := by linarith
    have hx_term : torusRadialLift (x, y) ^ 4 * Real.sin (x i) ^ 2 ≤
        c5BasePartialX (x, y) i ^ 2 := by
      dsimp only [c5BasePartialX]
      split_ifs with hi
      · subst hi
        have hsq : (1 : ℝ) ≤ (3 * Real.cos (x 0) - torusRadialLift (x, y)) ^ 2 := by nlinarith
        have heq : (torusRadialLift (x, y) ^ 2 * Real.sin (x 0) *
            (3 * Real.cos (x 0) - torusRadialLift (x, y))) ^ 2 =
            (torusRadialLift (x, y) ^ 4 * Real.sin (x 0) ^ 2) *
              (3 * Real.cos (x 0) - torusRadialLift (x, y)) ^ 2 := by ring
        rw [heq]
        nlinarith [mul_nonneg (pow_nonneg (torusRadialLift_nonneg (x,
          y)) 4) (sq_nonneg (Real.sin (x 0)))]
      · have hsq : (1 : ℝ) ≤ (3 * Real.cos (x 0)) ^ 2 := by nlinarith
        have heq : (3 * torusRadialLift (x, y) ^ 2 * Real.sin (x i) * Real.cos (x 0)) ^ 2 =
            (torusRadialLift (x, y) ^ 4 * Real.sin (x i) ^ 2) * (3 * Real.cos (x 0)) ^ 2 := by ring
        rw [heq]
        nlinarith [mul_nonneg (pow_nonneg (torusRadialLift_nonneg (x,
          y)) 4) (sq_nonneg (Real.sin (x i)))]
    have hy_term : torusRadialLift (x, y) ^ 4 * Real.sin (y i) ^ 2 ≤
        c5BasePartialY (x, y) i ^ 2 := by
      dsimp only [c5BasePartialY]
      have hsq : (1 : ℝ) ≤ (3 * Real.cos (x 0)) ^ 2 := by nlinarith
      have heq : (3 * torusRadialLift (x, y) ^ 2 * Real.sin (y i) * Real.cos (x 0)) ^ 2 =
          (torusRadialLift (x, y) ^ 4 * Real.sin (y i) ^ 2) * (3 * Real.cos (x 0)) ^ 2 := by ring
      rw [heq]
      nlinarith [mul_nonneg (pow_nonneg (torusRadialLift_nonneg (x,
        y)) 4) (sq_nonneg (Real.sin (y i)))]
    linarith
  have hS5_le : ((1 / 128 : ℝ) * (Real.sqrt S₂) ^ 5) ^ 2 ≤
      ∑ i : Fin 11, (c5BasePartialX (x, y) i ^ 2 + c5BasePartialY (x, y) i ^ 2) := by
    have hR4 : (S₂ / 8) ^ 4 ≤ torusRadialLift (x, y) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hR_ge 4
    have h1 : (S₂ / 8) ^ 4 * (S₂ / 4) ≤ torusRadialLift (x, y) ^ 4 * (S₂ / 4) :=
      mul_le_mul_of_nonneg_right hR4 (by positivity)
    have h2 : ((1 / 128 : ℝ) * (Real.sqrt S₂) ^ 5) ^ 2 = (S₂ / 8) ^ 4 * (S₂ / 4) := by
      have hsq5 : ((Real.sqrt S₂) ^ 5) ^ 2 = S₂ ^ 5 := by
        rw [← pow_mul, show 5 * 2 = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt hS₂_nonneg]
      rw [mul_pow, hsq5]
      ring
    linarith
  have hcov_ge : (1 / 128 : ℝ) * (Real.sqrt S₂) ^ 5 ≤
      covectorNormGrad (I := fourWaveModel 11) c5BaseOmega (fourWaveCover 11 (x, y)) := by
    rw [covectorNormGrad_c5BaseOmega]
    have h := Real.sqrt_le_sqrt hS5_le
    rwa [Real.sqrt_sq (by positivity)] at h
  have hdist_le : (edist (fourWaveCover 11 (0, 0)) (fourWaveCover 11 (x, y))).toReal ≤
      Real.sqrt S₂ := by
    have h := edist_fourWaveCover_le_sqrt_sum_sq (0 : Fin 11 → ℝ) 0 x y
    simpa only [S₂, Pi.zero_apply, sub_zero] using h
  have hpow_le : (edist (fourWaveCover 11 (0, 0)) (fourWaveCover 11 (x, y))).toReal ^ (5 : ℝ) ≤
      (Real.sqrt S₂) ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hdist_le 5
  exact (mul_le_mul_of_nonneg_left hpow_le (by norm_num)).trans hcov_ge

end Papers.arxiv_2509_21604
