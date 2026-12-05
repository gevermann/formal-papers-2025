module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.Karamata
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Papers.arxiv_2502_07911.Defs

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear Drift Asymptotics, $\omega$-Limit Sets, and Cut-Off Time Scales

This module proves the deterministic linear flow mode asymptotics, $\omega$-limit set compactness
and non-degeneracy, slow-variation growth bounds for shift-invariant noise scales, and cut-off
time-scale prefactor limits for `arXiv:2502.07911v1` under standard Lean axioms.

## Main declarations

- **Linear drift spectral mode asymptotics**:
  `oscillatoryModeSum_eq_realModeTrajectory_of_conjPairs`,
  `exists_pos_bounds_realModeTrajectory`, `exists_hartmanGrobman_asymptotics`.
- **$\omega$-limit sets and dimension-one specialization**: `isClosed_omegaLimitSet`,
  `mem_omegaLimitSet_iff_exists_seq`, `isCompact_omegaLimitSet_of_isCompact`,
  `nonempty_omegaLimitSet_of_isCompact`, `isCompact_omegaLimitSet_of_bounded`,
  `nonempty_omegaLimitSet_of_bounded`, `exists_subseq_tendsto_omegaLimitSet_of_isCompact`,
  `exists_subseq_tendsto_omegaLimitSet_of_bounded`, `nonempty_omegaLimitSet_realModeTrajectory`,
  `isCompact_omegaLimitSet_realModeTrajectory`,
  `exists_pos_bounds_omegaLimitSet_realModeTrajectory`,
  `zero_notMem_omegaLimitSet_realModeTrajectory`, `hartmanGrobman_dim_one`.
- **Noise scale growth and cut-off prefactor limits**:
  `HasFixedShiftRatioOne.isSlowlyVarying_comp_log`,
  `HasFixedShiftRatioOne.hasKaramataRepresentation_comp_log`,
  `HasFixedShiftRatioOne.isLittleO_exp`, `IsAsymptoticCutoffScale.hasFixedShiftRatioOne`,
  `IsAsymptoticCutoffScale.tendsto_div_of_tendsto_div_one`,
  `IsAsymptoticCutoffScale.tendsto_log_div_atTop`, `isAsymptoticCutoffScale_const`,
  `isAsymptoticCutoffScale_of_isRegularlyVarying`, `isAsymptoticCutoffScale_rpow`,
  `isAsymptoticCutoffScale_sqrt`, `tendsto_baseCutoffTime_atTop`,
  `tendsto_cutoffTime_div_baseCutoffTime`, `tendsto_cutoffTime_atTop`,
  `tendsto_window_div_cutoffTime`, `tendsto_cutoffTime_add_window_atTop`,
  `tendsto_cutoff_prefactor_inv_pow`, `tendsto_cutoff_prefactor`.

## Source correspondence and errata

In `foup_arxiv.tex` (`arXiv:2502.07911v1`), lines 420–496, 538–546,
and 1034–1081. In Lemma 3.1 (line 432), `exists_hartmanGrobman_asymptotics` states the intended
disjoint conjugate-pair ordering $(\theta_{2p}, \theta_{2p+1} = -\theta_{2p})$ with $v_{2p+1} =
\overline{v_{2p}}$ plus at most one real zero mode $\theta_{2k} = 0$; in equation (A.11) (line
1035), `tendsto_cutoff_prefactor` uses `IsAsymptoticCutoffScale` along $t^{\mathsf{cut}}_\varepsilon
+ r w_\varepsilon \sim t^*_\varepsilon$.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal Matrix NNReal

/-! ### 1. Oscillatory Mode Sums and Hartman–Grobman Linear Asymptotics -/

section HartmanGrobman

private lemma tendsto_finset_sum_nhds_zero {ι α β : Type*} [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      simpa using (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- When nonzero angular velocities occur in consecutive opposite-sign pairs with conjugate mode
vectors and any trailing unpaired mode has zero frequency and real entries, `oscillatoryModeSum`
coincides entrywise with `realModeTrajectory`. -/
theorem oscillatoryModeSum_eq_realModeTrajectory_of_conjPairs {m mStar kPairs : ℕ}
    {θ : Fin mStar → ℝ} {v : Fin mStar → Fin m → ℂ}
    (hk : 2 * kPairs ≤ mStar ∧ mStar ≤ 2 * kPairs + 1)
    (hpair : ∀ p (hp : 2 * p + 1 < mStar),
      θ ⟨2 * p, by omega⟩ ≠ 0 ∧ θ ⟨2 * p + 1, hp⟩ = -θ ⟨2 * p, by omega⟩ ∧
        ∀ i, v ⟨2 * p + 1, hp⟩ i = star (v ⟨2 * p, by omega⟩ i))
    (hzero : ∀ (hodd : 2 * kPairs < mStar),
      θ ⟨2 * kPairs, hodd⟩ = 0 ∧ ∀ i, (v ⟨2 * kPairs, hodd⟩ i).im = 0)
    (t : ℝ) (i : Fin m) :
    oscillatoryModeSum θ v t i = (realModeTrajectory θ v t i : ℂ) := by
  let G : ℕ → ℝ := fun r ↦
    if hr : r < mStar then
      (Complex.exp (Complex.I * (θ ⟨r, hr⟩ : ℂ) * (t : ℂ)) * v ⟨r, hr⟩ i).im
    else 0
  have hsum_im : (oscillatoryModeSum θ v t i).im = ∑ r ∈ Finset.range mStar, G r := by
    rw [oscillatoryModeSum_apply, Complex.im_sum]
    exact Finset.sum_bij (fun (j : Fin mStar) _ ↦ (j : ℕ))
      (fun j _ ↦ Finset.mem_range.mpr j.isLt) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ by simp [G, j.isLt]
  have heven : ∀ n ≤ kPairs, ∑ r ∈ Finset.range (2 * n), G r = 0 := fun n ↦ by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro hn
        have hp : 2 * n + 1 < mStar := by omega
        have hp0 : 2 * n < mStar := by omega
        obtain ⟨_, hθp, hvp⟩ := hpair n hp
        have hconj : Complex.exp (Complex.I * (θ ⟨2 * n + 1, hp⟩ : ℂ) * (t : ℂ)) *
            v ⟨2 * n + 1, hp⟩ i =
            star (Complex.exp (Complex.I * (θ ⟨2 * n, hp0⟩ : ℂ) * (t : ℂ)) *
              v ⟨2 * n, hp0⟩ i) := by
          rw [hθp, hvp i, Complex.star_def, map_mul, ← Complex.exp_conj]
          simp [Complex.conj_ofReal]
        have hcancel : G (2 * n) + G (2 * n + 1) = 0 := by
          simp only [G, hp, hp0, ↓reduceDIte]
          rw [hconj, Complex.star_def, Complex.conj_im, add_neg_cancel]
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih (by omega), zero_add, hcancel]
  have him0 : (oscillatoryModeSum θ v t i).im = 0 := by
    rw [hsum_im]
    rcases (by omega : mStar = 2 * kPairs ∨ mStar = 2 * kPairs + 1) with hm_even | hm_odd
    · rw [hm_even]; exact heven kPairs le_rfl
    · have hodd : 2 * kPairs < mStar := by omega
      obtain ⟨hθ0, hv0⟩ := hzero hodd
      rw [hm_odd, Finset.sum_range_succ, heven kPairs le_rfl, zero_add]
      simp [G, hodd, hθ0, hv0 i]
  rw [realModeTrajectory_apply]
  exact Complex.ext rfl him0

/-- Uniform positive lower and upper Euclidean norm bounds and positive limit inferior for any
nonempty real-valued oscillatory mode trajectory with $\mathbb{C}$-linearly independent modes. -/
theorem exists_pos_bounds_realModeTrajectory {m mStar : ℕ}
    {θ : Fin mStar → ℝ} {v : Fin mStar → Fin m → ℂ}
    (hmStar : 1 ≤ mStar) (hv : LinearIndependent ℂ v)
    (hreal : ∀ t : ℝ, ∀ i : Fin m, oscillatoryModeSum θ v t i = (realModeTrajectory θ v t i : ℂ)) :
    (∃ c B : ℝ, 0 < c ∧ c ≤ B ∧
      ∀ t : ℝ, c ≤ ‖realModeTrajectory θ v t‖ ∧ ‖realModeTrajectory θ v t‖ ≤ B) ∧
    0 < Filter.liminf (fun t : ℝ ↦ ‖realModeTrajectory θ v t‖) atTop ∧
    Filter.liminf (fun t : ℝ ↦ ‖realModeTrajectory θ v t‖) atTop ≤
      Filter.limsup (fun t : ℝ ↦ ‖realModeTrajectory θ v t‖) atTop := by
  let F : (Fin mStar → Circle) → EuclideanSpace ℂ (Fin m) :=
    fun z ↦ WithLp.toLp 2 (∑ j : Fin mStar, (z j : ℂ) • v j)
  have hF_cont : Continuous F := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hsum : ∀ s : Finset (Fin mStar),
        Continuous (fun z : Fin mStar → Circle ↦ ∑ j ∈ s, (z j : ℂ) * v j i) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          exact ((continuous_subtype_val.comp (continuous_apply j)).mul continuous_const).add ih
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum Finset.univ
  let g : (Fin mStar → Circle) → ℝ := fun z ↦ ‖F z‖
  have hg_cont : Continuous g := continuous_norm.comp hF_cont
  have hg_pos : ∀ z : Fin mStar → Circle, 0 < g z := fun z ↦ by
    rw [norm_pos_iff]; intro hFz
    have hsum : ∑ j : Fin mStar, (z j : ℂ) • v j = 0 := by
      simpa [F] using congr_arg WithLp.ofLp hFz
    exact Circle.coe_ne_zero (z ⟨0, by omega⟩)
      (Fintype.linearIndependent_iff.mp hv (fun j ↦ (z j : ℂ)) hsum ⟨0, by omega⟩)
  obtain ⟨zMin, -, hzMin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg_cont.continuousOn
  obtain ⟨zMax, -, hzMax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg_cont.continuousOn
  have hnorm_eq : ∀ t : ℝ, ‖realModeTrajectory θ v t‖ = g (fun j ↦ Circle.exp (θ j * t)) :=
    fun t ↦ by
      let zt : Fin mStar → Circle := fun j ↦ Circle.exp (θ j * t)
      have hcoord : ∀ i : Fin m, ‖realModeTrajectory θ v t i‖ = ‖F zt i‖ := fun i ↦ by
        have hFzt : F zt i = oscillatoryModeSum θ v t i := by
          rw [oscillatoryModeSum_apply]
          simp only [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zt, Circle.coe_exp,
            Complex.ofReal_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
        rw [hFzt, hreal t i, Complex.norm_real]
      rw [EuclideanSpace.norm_eq, show g zt = ‖F zt‖ from rfl, EuclideanSpace.norm_eq]
      simp_rw [hcoord]
  have hbounds : ∀ t : ℝ, g zMin ≤ ‖realModeTrajectory θ v t‖ ∧
      ‖realModeTrajectory θ v t‖ ≤ g zMax := fun t ↦ by
    rw [hnorm_eq t]; exact ⟨hzMin (mem_univ _), hzMax (mem_univ _)⟩
  have hev : ∀ᶠ t : ℝ in atTop, ‖realModeTrajectory θ v t‖ ∈ Icc (g zMin) (g zMax) :=
    Eventually.of_forall hbounds
  exact ⟨⟨g zMin, g zMax, hg_pos zMin, hzMin (mem_univ zMax), hbounds⟩,
    (hg_pos zMin).trans_le (Filter.le_liminf_of_eventually_mem_Icc hev),
    Filter.liminf_le_limsup_of_eventually_mem_Icc hev⟩

private lemma star_sub_pow_mulVec_of_real_matrix {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (μ : ℂ) (k : ℕ) (z : Fin m → ℂ) :
    star (((Λ.map (algebraMap ℝ ℂ) - μ • 1) ^ k) *ᵥ z) =
      ((Λ.map (algebraMap ℝ ℂ) - star μ • 1) ^ k) *ᵥ star z := by
  let Λℂ : Matrix (Fin m) (Fin m) ℂ := Λ.map (algebraMap ℝ ℂ)
  have hΛ : ∀ i j : Fin m, star (Λℂ i j) = Λℂ i j := fun i j ↦ by
    change star (Λ i j : ℂ) = (Λ i j : ℂ); simp
  have hstep : ∀ w : Fin m → ℂ,
      star ((Λℂ - μ • 1) *ᵥ w) = (Λℂ - star μ • 1) *ᵥ star w := fun w ↦ by
    ext i
    simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, star_sum, star_mul', star_sub, hΛ i]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']

private lemma end_sub_pow_apply_eq_matrix_pow_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (μ : ℂ) (k : ℕ) (z : Fin m → ℂ) :
    (((A.mulVecLin : Module.End ℂ (Fin m → ℂ)) - μ • 1) ^ k) z =
      ((A - μ • (1 : Matrix (Fin m) (Fin m) ℂ)) ^ k) *ᵥ z := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ']
      change (A.mulVecLin - μ • 1) (((A.mulVecLin - μ • 1) ^ k) z) =
        ((A - μ • 1) ^ (k + 1)) *ᵥ z
      rw [ih, pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      rfl

private lemma exp_real_matrix_map_complex {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (NormedSpace.exp (-t • Λ)).map (algebraMap ℝ ℂ) =
      NormedSpace.exp ((-t : ℂ) • Λ.map (algebraMap ℝ ℂ)) := by
  open scoped Matrix.Norms.Operator in
  let φLin : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := (Matrix.map · (algebraMap ℝ ℂ))
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  open scoped Matrix.Norms.Operator in
  let φ : Matrix (Fin m) (Fin m) ℝ →+* Matrix (Fin m) (Fin m) ℂ :=
    RingHom.mapMatrix (algebraMap ℝ ℂ)
  open scoped Matrix.Norms.Operator in
  have hcont : Continuous φ := φLin.continuous_of_finiteDimensional
  open scoped Matrix.Norms.Operator in
  have hmap := NormedSpace.map_exp φ hcont (-t • Λ)
  have harg : φ (-t • Λ) = (-t : ℂ) • Λ.map (algebraMap ℝ ℂ) := by ext; simp [φ]
  rw [harg] at hmap
  exact hmap

private lemma exp_complex_mulVec_of_pow_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (μ : ℂ) {u : Fin m → ℂ} (hu : ((A - μ • (1 : Matrix (Fin m) (Fin m) ℂ)) ^ m) *ᵥ u = 0)
    (t : ℝ) :
    NormedSpace.exp ((-t : ℂ) • A) *ᵥ u =
      Complex.exp (-μ * (t : ℂ)) •
        ∑ k ∈ Finset.range m,
          ((-t : ℂ) ^ k / (k.factorial : ℂ)) •
            (((A - μ • (1 : Matrix (Fin m) (Fin m) ℂ)) ^ k) *ᵥ u) := by
  let N : Matrix (Fin m) (Fin m) ℂ := A - μ • 1
  have hpow_zero : ∀ k ≥ m, (N ^ k) *ᵥ u = 0 := fun k hk ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_add, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
  have hsplit : (-t : ℂ) • A = Matrix.diagonal (fun _ ↦ -μ * (t : ℂ)) + (-t : ℂ) • N := by
    ext i j
    simp only [N, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hcomm : Commute (Matrix.diagonal (fun _ : Fin m ↦ -μ * (t : ℂ))) ((-t : ℂ) • N) := by
    rw [show Matrix.diagonal (fun _ : Fin m ↦ -μ * (t : ℂ)) =
      algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (-μ * (t : ℂ)) by
      ext i j
      simp [Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]]
    exact Algebra.commute_algebraMap_left _ _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_diagonal, ← Matrix.mulVec_mulVec,
    show (Matrix.diagonal (NormedSpace.exp (fun _ : Fin m ↦ -μ * (t : ℂ)))) *ᵥ
      (NormedSpace.exp ((-t : ℂ) • N) *ᵥ u) =
      Complex.exp (-μ * (t : ℂ)) • (NormedSpace.exp ((-t : ℂ) • N) *ᵥ u) by
      ext i; simp [Matrix.mulVec_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]]
  congr 1
  open scoped Matrix.Norms.Operator in
  · let ev : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] (Fin m → ℂ) :=
      { toFun := fun M ↦ M *ᵥ u
        map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ u
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M u }
    have hsum_mat : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • ((-t : ℂ) • N) ^ k)
        (NormedSpace.exp ((-t : ℂ) • N)) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) ((-t : ℂ) • N)).hasSum
    have hsum_vec := hsum_mat.map ev.toAddMonoidHom ev.continuous_of_finiteDimensional
    change ev.toAddMonoidHom (NormedSpace.exp ((-t : ℂ) • N)) = _
    rw [← hsum_vec.tsum_eq, tsum_eq_sum fun k hk ↦ by
      have hkm : m ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
      dsimp only [Function.comp_def, LinearMap.toAddMonoidHom_coe, ev, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [smul_pow, smul_smul, Matrix.smul_mulVec, hpow_zero k hkm, smul_zero]]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Function.comp_def, LinearMap.toAddMonoidHom_coe, ev, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul, div_eq_inv_mul, mul_comm]

private lemma exists_conjPair_enumeration {A : Finset ℂ} {lam : ℝ} (hA_ne : A.Nonempty)
    (hre : ∀ μ ∈ A, μ.re = lam) (hstar : ∀ μ : ℂ, μ ∈ A ↔ star μ ∈ A) :
    ∃ (mStar kPairs : ℕ) (μIdx : Fin mStar → ℂ),
      1 ≤ mStar ∧ (2 * kPairs ≤ mStar ∧ mStar ≤ 2 * kPairs + 1) ∧
      Function.Injective μIdx ∧ Finset.univ.image μIdx = A ∧
      (∀ p (hp : 2 * p + 1 < mStar),
        (μIdx ⟨2 * p, by omega⟩).im ≠ 0 ∧ μIdx ⟨2 * p + 1, hp⟩ = star (μIdx ⟨2 * p, by omega⟩)) ∧
      (∀ (hodd : 2 * kPairs < mStar), μIdx ⟨2 * kPairs, hodd⟩ = (lam : ℂ)) := by
  classical
  let Pos : Finset ℂ := A.filter fun μ ↦ 0 < μ.im
  let kPairs : ℕ := Pos.card
  let ePos : Fin kPairs ≃ Pos := (Finset.equivFin Pos).symm
  let mStar : ℕ := if (lam : ℂ) ∈ A then 2 * kPairs + 1 else 2 * kPairs
  have hk_bounds : 2 * kPairs ≤ mStar ∧ mStar ≤ 2 * kPairs + 1 := by
    dsimp only [mStar]; split_ifs <;> omega
  let μIdx : Fin mStar → ℂ := fun j ↦
    if hj : (j : ℕ) < 2 * kPairs then
      if (j : ℕ) % 2 = 0 then (ePos ⟨(j : ℕ) / 2, by omega⟩ : ℂ)
      else star (ePos ⟨(j : ℕ) / 2, by omega⟩ : ℂ)
    else (lam : ℂ)
  have hmem : ∀ j : Fin mStar, μIdx j ∈ A := fun j ↦ by
    dsimp only [μIdx]; split_ifs with hj hm0
    · exact (Finset.mem_filter.mp (ePos ⟨(j : ℕ) / 2, by omega⟩).2).1
    · exact (hstar _).mp (Finset.mem_filter.mp (ePos ⟨(j : ℕ) / 2, by omega⟩).2).1
    · by_cases hlam : (lam : ℂ) ∈ A
      · exact hlam
      · exfalso; have := j.isLt; simp [mStar, hlam] at this; omega
  have hinj : Function.Injective μIdx := fun j₁ j₂ heq ↦ by
    have hpos_j : ∀ j : Fin mStar, (hj : (j : ℕ) < 2 * kPairs) →
        0 < (ePos ⟨(j : ℕ) / 2, by omega⟩ : ℂ).im :=
      fun j hj ↦ (Finset.mem_filter.mp (ePos ⟨(j : ℕ) / 2, by omega⟩).2).2
    have hlt₁ : (j₁ : ℕ) < mStar := j₁.isLt
    have hlt₂ : (j₂ : ℕ) < mStar := j₂.isLt
    have him_eq : (μIdx j₁).im = (μIdx j₂).im := congr_arg Complex.im heq
    by_cases hj₁ : (j₁ : ℕ) < 2 * kPairs <;> by_cases hj₂ : (j₂ : ℕ) < 2 * kPairs
    · by_cases hm₁ : (j₁ : ℕ) % 2 = 0 <;> by_cases hm₂ : (j₂ : ℕ) % 2 = 0
      · simp only [μIdx, hj₁, hj₂, hm₁, hm₂, ↓reduceDIte, ↓reduceIte] at heq
        have hdiv : (j₁ : ℕ) / 2 = (j₂ : ℕ) / 2 := by
          simpa using congr_arg Fin.val (ePos.injective (Subtype.ext heq))
        exact Fin.ext (by omega)
      · exfalso; simp only [μIdx, hj₁, hj₂, hm₁, hm₂, ↓reduceDIte, ↓reduceIte, Complex.star_def,
          Complex.conj_im] at him_eq; linarith [hpos_j j₁ hj₁, hpos_j j₂ hj₂]
      · exfalso; simp only [μIdx, hj₁, hj₂, hm₁, hm₂, ↓reduceDIte, ↓reduceIte, Complex.star_def,
          Complex.conj_im] at him_eq; linarith [hpos_j j₁ hj₁, hpos_j j₂ hj₂]
      · simp only [μIdx, hj₁, hj₂, hm₁, hm₂, ↓reduceDIte, ↓reduceIte] at heq
        have hdiv : (j₁ : ℕ) / 2 = (j₂ : ℕ) / 2 := by
          simpa using congr_arg Fin.val (ePos.injective (Subtype.ext (star_injective heq)))
        exact Fin.ext (by omega)
    · exfalso; by_cases hm₁ : (j₁ : ℕ) % 2 = 0 <;>
        simp only [μIdx, hj₁, hj₂, hm₁, ↓reduceDIte, ↓reduceIte, Complex.star_def, Complex.conj_im,
          Complex.ofReal_im] at him_eq <;> linarith [hpos_j j₁ hj₁]
    · exfalso; by_cases hm₂ : (j₂ : ℕ) % 2 = 0 <;>
        simp only [μIdx, hj₁, hj₂, hm₂, ↓reduceDIte, ↓reduceIte, Complex.star_def, Complex.conj_im,
          Complex.ofReal_im] at him_eq <;> linarith [hpos_j j₂ hj₂]
    · exact Fin.ext (by omega)
  have hsurj : ∀ μ ∈ A, ∃ j : Fin mStar, μIdx j = μ := fun μ hμ ↦ by
    rcases lt_trichotomy 0 μ.im with hpos | him0 | hneg
    · let p := ePos.symm ⟨μ, Finset.mem_filter.mpr ⟨hμ, hpos⟩⟩
      have hp : (p : ℕ) < kPairs := p.isLt
      refine ⟨⟨2 * (p : ℕ), by omega⟩, ?_⟩
      have hj : 2 * (p : ℕ) < 2 * kPairs := by omega
      have hm0 : (2 * (p : ℕ)) % 2 = 0 := by omega
      simp only [μIdx, hj, hm0, ↓reduceDIte, ↓reduceIte]
      rw [show (⟨2 * (p : ℕ) / 2, by omega⟩ : Fin kPairs) = p from Fin.ext (by dsimp only; omega),
        Equiv.apply_symm_apply]
    · have hμ_lam : μ = (lam : ℂ) := Complex.ext (hre μ hμ) him0.symm
      have hlam_A : (lam : ℂ) ∈ A := hμ_lam ▸ hμ
      exact ⟨⟨2 * kPairs, by simp [mStar, hlam_A]⟩, by simp [μIdx, hμ_lam]⟩
    · have hst_pos : 0 < (star μ).im := by simp [hneg]
      let p := ePos.symm ⟨star μ, Finset.mem_filter.mpr ⟨(hstar μ).mp hμ, hst_pos⟩⟩
      have hp : (p : ℕ) < kPairs := p.isLt
      refine ⟨⟨2 * (p : ℕ) + 1, by omega⟩, ?_⟩
      have hj : 2 * (p : ℕ) + 1 < 2 * kPairs := by omega
      have hm1 : ¬ (2 * (p : ℕ) + 1) % 2 = 0 := by omega
      simp only [μIdx, hj, hm1, ↓reduceDIte, ↓reduceIte]
      rw [show (⟨(2 * (p : ℕ) + 1) / 2, by omega⟩ : Fin kPairs) = p from
        Fin.ext (by dsimp only; omega), Equiv.apply_symm_apply]
      exact star_star μ
  obtain ⟨μ₁, hμ₁⟩ := hA_ne
  obtain ⟨j₁, -⟩ := hsurj μ₁ hμ₁
  refine ⟨mStar, kPairs, μIdx, Nat.succ_le_of_lt j₁.pos, hk_bounds, hinj, ?_, ?_,
    fun hodd ↦ by simp [μIdx]⟩
  · ext μ; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hmem j, hsurj μ⟩
  · intro p hp
    have hj0 : 2 * p < 2 * kPairs := by omega
    have hj1 : 2 * p + 1 < 2 * kPairs := by omega
    have hm0 : (2 * p) % 2 = 0 := by omega
    have hm1 : ¬ (2 * p + 1) % 2 = 0 := by omega
    have hμ0 : μIdx ⟨2 * p, by omega⟩ = (ePos ⟨p, by omega⟩ : ℂ) := by
      simp only [μIdx, hj0, hm0, ↓reduceDIte, ↓reduceIte]
      exact congr_arg Subtype.val (congr_arg ePos (Fin.ext (by dsimp only; omega)))
    have hμ1 : μIdx ⟨2 * p + 1, hp⟩ = star (ePos ⟨p, by omega⟩ : ℂ) := by
      simp only [μIdx, hj1, hm1, ↓reduceDIte, ↓reduceIte]
      exact congr_arg star (congr_arg Subtype.val (congr_arg ePos (Fin.ext (by dsimp only; omega))))
    rw [hμ0, hμ1]
    exact ⟨((Finset.mem_filter.mp (ePos ⟨p, by omega⟩).2).2).ne', rfl⟩

/-- Spectral mode asymptotics for Hurwitz-stable linear drift flows: for any $\Lambda \in
\mathbb{R}^{m \times m}$ with $-\Lambda$ Hurwitz stable and any $x \in \mathbb{R}^m \setminus
\{0\}$, there exist $\lambda > 0$, $\ell, m_* \in \{1, \dots, m\}$, $k$ conjugate nonzero-frequency
mode pairs plus at most one real zero-frequency mode, injective angular velocities $\theta$, and
$\mathbb{C}$-linearly independent vectors $v$ such that $\|(e^{\lambda t} / t^{\ell - 1})
e^{-\Lambda t} x - v(t; x)\| \to 0$ as $t \to +\infty$ and $\|v(t; x)\|$ is bounded positively. -/
theorem exists_hartmanGrobman_asymptotics {m : ℕ} {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ∃ (lam : ℝ) (ℓ mStar kPairs : ℕ) (θ : Fin mStar → ℝ) (v : Fin mStar → Fin m → ℂ),
      0 < lam ∧ (1 ≤ ℓ ∧ ℓ ≤ m) ∧ (1 ≤ mStar ∧ mStar ≤ m) ∧
      (2 * kPairs ≤ mStar ∧ mStar ≤ 2 * kPairs + 1) ∧
      (∀ p (hp : 2 * p + 1 < mStar),
        θ ⟨2 * p, by omega⟩ ≠ 0 ∧ θ ⟨2 * p + 1, hp⟩ = -θ ⟨2 * p, by omega⟩ ∧
          ∀ i, v ⟨2 * p + 1, hp⟩ i = star (v ⟨2 * p, by omega⟩ i)) ∧
      (∀ (hodd : 2 * kPairs < mStar),
        θ ⟨2 * kPairs, hodd⟩ = 0 ∧ ∀ i, (v ⟨2 * kPairs, hodd⟩ i).im = 0) ∧
      Function.Injective θ ∧ LinearIndependent ℂ v ∧
      (∀ t : ℝ, ∀ i : Fin m, oscillatoryModeSum θ v t i = (realModeTrajectory θ v t i : ℂ)) ∧
      Tendsto (fun t : ℝ ↦
        ‖(Real.exp (lam * t) / t ^ (ℓ - 1)) • linearDriftFlow Λ t x -
          realModeTrajectory θ v t‖) atTop (𝓝 0) ∧
      (∃ c B : ℝ, 0 < c ∧ c ≤ B ∧
        ∀ t : ℝ, c ≤ ‖realModeTrajectory θ v t‖ ∧ ‖realModeTrajectory θ v t‖ ≤ B) ∧
      0 < Filter.liminf (fun t : ℝ ↦ ‖realModeTrajectory θ v t‖) atTop ∧
      Filter.liminf (fun t : ℝ ↦ ‖realModeTrajectory θ v t‖) atTop ≤
        Filter.limsup (fun t : ℝ ↦ ‖realModeTrajectory θ v t‖) atTop := by
  classical
  have hm_pos : 0 < m := by
    by_contra hm0; obtain rfl := Nat.eq_zero_of_not_pos hm0; exact hx (Subsingleton.elim x 0)
  let Λℂ : Matrix (Fin m) (Fin m) ℂ := Λ.map (algebraMap ℝ ℂ)
  let xℂ : Fin m → ℂ := fun i ↦ (x i : ℂ)
  have hxℂ_ne : xℂ ≠ 0 := fun h0 ↦ hx (by ext i; exact Complex.ofReal_eq_zero.mp (congr_fun h0 i))
  let f : Module.End ℂ (Fin m → ℂ) := Λℂ.mulVecLin
  have htop : xℂ ∈ ⨆ μ : ℂ, f.maxGenEigenspace μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top f]; exact Submodule.mem_top
  obtain ⟨u₀, hu₀_mem, hu₀_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp htop
  let S : Finset ℂ := u₀.support ∪ u₀.support.image star
  let u : ℂ → (Fin m → ℂ) := fun μ ↦ u₀ μ
  have hS_star : ∀ μ : ℂ, μ ∈ S ↔ star μ ∈ S := fun μ ↦ by
    constructor <;> intro hμ <;> simp only [S, Finset.mem_union, Finset.mem_image] at hμ ⊢
    · rcases hμ with h | ⟨ν, hν, h_eq⟩
      · exact Or.inr ⟨μ, h, rfl⟩
      · rw [← h_eq, star_star]; exact Or.inl hν
    · rcases hμ with h | ⟨ν, hν, h_eq⟩
      · exact Or.inr ⟨star μ, h, star_star μ⟩
      · exact Or.inl (star_injective h_eq ▸ hν)
  have hu_sum_S : ∑ μ ∈ S, u μ = xℂ := by
    rw [← hu₀_sum, Finsupp.sum]
    exact (Finset.sum_subset Finset.subset_union_left
      fun μ _ hnot ↦ Finsupp.notMem_support_iff.mp hnot).symm
  let N : ℂ → Matrix (Fin m) (Fin m) ℂ := fun μ ↦ Λℂ - μ • 1
  have hu_gen : ∀ μ : ℂ, u μ ∈ f.genEigenspace μ m := fun μ ↦ by
    have hfin : f.maxGenEigenspace μ = f.genEigenspace μ m := by
      simpa [Module.finrank_fin_fun] using Module.End.maxGenEigenspace_eq_genEigenspace_finrank f μ
    exact hfin ▸ hu₀_mem μ
  have hu_pow_m : ∀ μ : ℂ, (N μ ^ m) *ᵥ u μ = 0 := fun μ ↦ by
    rw [← end_sub_pow_apply_eq_matrix_pow_mulVec Λℂ μ m (u μ)]
    exact Module.End.mem_genEigenspace_nat.mp (hu_gen μ)
  have hu_conj : ∀ μ : ℂ, u (star μ) = star (u μ) := by
    have hstar_mem : ∀ μ : ℂ, star (u (star μ)) ∈ f.maxGenEigenspace μ := fun μ ↦
      Module.End.mem_maxGenEigenspace _ _ _ |>.mpr ⟨m, by
        rw [end_sub_pow_apply_eq_matrix_pow_mulVec]
        have hst := (star_sub_pow_mulVec_of_real_matrix Λ (star μ) m (u (star μ))).symm
        rw [star_star, hu_pow_m (star μ), star_zero] at hst
        exact hst⟩
    have hsum_eq : ∑ μ ∈ S, u μ = ∑ μ ∈ S, star (u (star μ)) := by
      have hbij : ∑ μ ∈ S, star (u (star μ)) = ∑ ν ∈ S, star (u ν) :=
        Finset.sum_nbij' star star (fun μ hμ ↦ (hS_star μ).mp hμ) (fun ν hν ↦ (hS_star ν).mp hν)
          (fun _ _ ↦ star_star _) (fun _ _ ↦ star_star _) (fun _ _ ↦ rfl)
      rw [hbij, ← star_sum, hu_sum_S]; ext i; simp [xℂ]
    have hS_eq := (iSupIndep_iff_finsetSum_eq_imp_eq _).mp f.independent_maxGenEigenspace S u
      (fun μ ↦ star (u (star μ))) (fun μ _ ↦ ⟨hu₀_mem μ, hstar_mem μ⟩) hsum_eq
    intro μ; by_cases hμ : μ ∈ S
    · rw [hS_eq (star μ) ((hS_star μ).mp hμ), star_star]
    · have h1 : u μ = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hμ (Finset.mem_union_left _ h)
      have h2 : u (star μ) = 0 := Finsupp.notMem_support_iff.mp fun h ↦
        mt (hS_star μ).mpr hμ (Finset.mem_union_left _ h)
      rw [h2, h1, star_zero]
  have hre_pos : ∀ μ : ℂ, u μ ≠ 0 → 0 < μ.re := fun μ hne ↦ by
    have hgen : f.HasGenEigenvalue μ m := (Submodule.ne_bot_iff _).mpr ⟨u μ, hu_gen μ, hne⟩
    obtain ⟨w, hw_mem, hw_ne⟩ :=
      (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_of_hasGenEigenvalue hgen)
    have hw_eq : Λℂ *ᵥ w = μ • w := Module.End.mem_eigenspace_iff.mp hw_mem
    have hneg_eq : ((-Λ).map (algebraMap ℝ ℂ)) *ᵥ w = (-μ) • w := by
      rw [show (-Λ).map (algebraMap ℝ ℂ) = -Λℂ by ext; simp [Λℂ], Matrix.neg_mulVec, hw_eq,
        neg_smul]
    simpa using (Matrix.isHurwitzStable_iff_forall_eigenvector (-Λ)).mp hΛ (-μ) w hw_ne hneg_eq
  let S_nz : Finset ℂ := S.filter fun μ ↦ u μ ≠ 0
  have hSnz_ne : S_nz.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; apply hxℂ_ne
    rw [← hu_sum_S]; refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    by_contra hne; exact Finset.notMem_empty μ (hempty ▸ Finset.mem_filter.mpr ⟨hμ, hne⟩)
  let lam : ℝ := (S_nz.image Complex.re).min' (hSnz_ne.image Complex.re)
  obtain ⟨μ₀, hμ₀_nz, hμ₀_re⟩ := Finset.mem_image.mp (Finset.min'_mem (S_nz.image Complex.re) _)
  have hlam_pos : 0 < lam := by
    change 0 < (S_nz.image Complex.re).min' _; rw [← hμ₀_re]
    exact hre_pos μ₀ (Finset.mem_filter.mp hμ₀_nz).2
  have hlam_le : ∀ μ ∈ S_nz, lam ≤ μ.re := fun μ hμ ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem Complex.re hμ)
  let S_min : Finset ℂ := S_nz.filter fun μ ↦ μ.re = lam
  let K : Finset ℕ := (Finset.range m).filter fun k ↦ ∃ μ ∈ S_min, (N μ ^ k) *ᵥ u μ ≠ 0
  have hK_ne : K.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos,
    μ₀, Finset.mem_filter.mpr ⟨hμ₀_nz, hμ₀_re⟩, by simpa using (Finset.mem_filter.mp hμ₀_nz).2⟩⟩
  let d : ℕ := K.max' hK_ne
  let ℓ : ℕ := d + 1
  have hd_lt_m : d < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem K hK_ne)).1
  have hd_vanish : ∀ μ ∈ S_min, ∀ k > d, (N μ ^ k) *ᵥ u μ = 0 := fun μ hμ k hk ↦ by
    by_cases hkm : k < m
    · by_contra hne; exact Nat.lt_irrefl d (hk.trans_le (Finset.le_max' K k
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm, μ, hμ, hne⟩)))
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hkm)
      rw [add_comm, pow_add, ← Matrix.mulVec_mulVec, hu_pow_m μ, Matrix.mulVec_zero]
  let Active : Finset ℂ := S_min.filter fun μ ↦ (N μ ^ d) *ᵥ u μ ≠ 0
  have hActive_ne : Active.Nonempty :=
    let ⟨μ₁, hμ₁, hne₁⟩ := (Finset.mem_filter.mp (Finset.max'_mem K hK_ne)).2
    ⟨μ₁, Finset.mem_filter.mpr ⟨hμ₁, hne₁⟩⟩
  have hActive_re : ∀ μ ∈ Active, μ.re = lam := fun μ hμ ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).2
  have hActive_star : ∀ μ : ℂ, μ ∈ Active ↔ star μ ∈ Active := by
    have himp : ∀ μ ∈ Active, star μ ∈ Active := fun μ hμ ↦ by
      obtain ⟨hμ_min, hμ_nd⟩ := Finset.mem_filter.mp hμ
      obtain ⟨hμ_nz, hμ_re⟩ := Finset.mem_filter.mp hμ_min
      obtain ⟨hμ_S, hμ_u⟩ := Finset.mem_filter.mp hμ_nz
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(hS_star μ).mp hμ_S, by rw [hu_conj μ]; exact star_ne_zero.mpr hμ_u⟩,
        by simpa using hμ_re⟩, ?_⟩
      rw [hu_conj μ, ← star_sub_pow_mulVec_of_real_matrix Λ μ d (u μ)]
      exact star_ne_zero.mpr hμ_nd
    exact fun μ ↦ ⟨himp μ, fun h ↦ star_star μ ▸ himp (star μ) h⟩
  let w : ℂ → (Fin m → ℂ) := fun μ ↦ ((-1 : ℂ) ^ d / (d.factorial : ℂ)) • ((N μ ^ d) *ᵥ u μ)
  have hw_conj : ∀ μ : ℂ, w (star μ) = star (w μ) := fun μ ↦ by
    dsimp only [w]; rw [hu_conj μ, ← star_sub_pow_mulVec_of_real_matrix Λ μ d (u μ), star_smul]
    congr 1; simp
  have hw_eig : ∀ μ ∈ Active, f.HasEigenvector μ (w μ) := fun μ hμ ↦ by
    obtain ⟨hμ_min, hμ_nd⟩ := Finset.mem_filter.mp hμ
    have hc_ne : (-1 : ℂ) ^ d / (d.factorial : ℂ) ≠ 0 :=
      div_ne_zero (pow_ne_zero d (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, smul_ne_zero hc_ne hμ_nd⟩
    have hNw : N μ *ᵥ w μ = 0 := by
      dsimp only [w]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ',
        hd_vanish μ hμ_min (d + 1) (Nat.lt_succ_self d), smul_zero]
    exact sub_eq_zero.mp (by simpa [f, N, Matrix.sub_mulVec, Matrix.smul_mulVec] using hNw)
  obtain ⟨mStar, kPairs, μIdx, hmStar_pos, hk_bounds, hμIdx_inj, hActive_image, hμ_pair, hμ_zero⟩ :=
    exists_conjPair_enumeration hActive_ne hActive_re hActive_star
  have hμIdx_mem : ∀ j : Fin mStar, μIdx j ∈ Active := fun j ↦
    hActive_image ▸ Finset.mem_image_of_mem μIdx (Finset.mem_univ j)
  let θ : Fin mStar → ℝ := fun j ↦ -(μIdx j).im
  let v : Fin mStar → Fin m → ℂ := fun j ↦ w (μIdx j)
  have hθ_inj : Function.Injective θ := fun j₁ j₂ hθ ↦ hμIdx_inj <| Complex.ext
    (by rw [hActive_re _ (hμIdx_mem j₁), hActive_re _ (hμIdx_mem j₂)])
    (by dsimp only [θ] at hθ; linarith)
  have hv_lin : LinearIndependent ℂ v :=
    f.eigenvectors_linearIndependent' μIdx hμIdx_inj v fun j ↦ hw_eig (μIdx j) (hμIdx_mem j)
  have hmStar_bounds : 1 ≤ mStar ∧ mStar ≤ m := by
    have hcard := hv_lin.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard; exact ⟨hmStar_pos, hcard⟩
  have hpair : ∀ p (hp : 2 * p + 1 < mStar),
      θ ⟨2 * p, by omega⟩ ≠ 0 ∧ θ ⟨2 * p + 1, hp⟩ = -θ ⟨2 * p, by omega⟩ ∧
        ∀ i, v ⟨2 * p + 1, hp⟩ i = star (v ⟨2 * p, by omega⟩ i) := fun p hp ↦ by
    obtain ⟨him_ne, hconj⟩ := hμ_pair p hp
    refine ⟨neg_ne_zero.mpr him_ne, by dsimp only [θ]; rw [hconj]; simp, fun i ↦ ?_⟩
    dsimp only [v]; rw [hconj, hw_conj]; rfl
  have hzero : ∀ (hodd : 2 * kPairs < mStar),
      θ ⟨2 * kPairs, hodd⟩ = 0 ∧ ∀ i, (v ⟨2 * kPairs, hodd⟩ i).im = 0 := fun hodd ↦ by
    have hμ := hμ_zero hodd
    refine ⟨by dsimp only [θ]; rw [hμ]; simp, fun i ↦ ?_⟩
    dsimp only [v]; rw [hμ]
    exact Complex.conj_eq_iff_im.mp (congr_fun (by simpa using (hw_conj (lam : ℂ)).symm) i)
  have hreal := oscillatoryModeSum_eq_realModeTrajectory_of_conjPairs hk_bounds hpair hzero
  have hpos_bounds := exists_pos_bounds_realModeTrajectory hmStar_pos hv_lin hreal
  refine ⟨lam, ℓ, mStar, kPairs, θ, v, hlam_pos, ⟨by omega, by omega⟩, hmStar_bounds, hk_bounds,
    hpair, hzero, hθ_inj, hv_lin, hreal, ?_, hpos_bounds.1, hpos_bounds.2.1, hpos_bounds.2.2⟩
  have hcoord : ∀ i : Fin m, Tendsto (fun t : ℝ ↦
      (Real.exp (lam * t) / t ^ d) * linearDriftFlow Λ t x i -
        realModeTrajectory θ v t i) atTop (𝓝 0) := fun i ↦ by
    suffices h_complex : Tendsto (fun t : ℝ ↦
        (((Real.exp (lam * t) / t ^ d) * linearDriftFlow Λ t x i : ℝ) : ℂ) -
          oscillatoryModeSum θ v t i) atTop (𝓝 0) by
      simpa only [Function.comp_def, Complex.sub_re, Complex.ofReal_re, Complex.zero_re,
        realModeTrajectory_apply] using Complex.continuous_re.continuousAt.tendsto.comp h_complex
    let term : ℂ → ℕ → ℝ → ℂ := fun μ k t ↦
      (((t ^ k * Real.exp ((lam - μ.re) * t) / t ^ d : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-μ.im : ℂ) * (t : ℂ))) *
        (((-1 : ℂ) ^ k / (k.factorial : ℂ)) * ((N μ ^ k) *ᵥ u μ) i)
    let lead : ℂ → ℕ → ℝ → ℂ := fun μ k t ↦
      if k = d ∧ μ ∈ Active then Complex.exp (Complex.I * (-μ.im : ℂ) * (t : ℂ)) * w μ i else 0
    have hev : (fun t : ℝ ↦
        (((Real.exp (lam * t) / t ^ d) * linearDriftFlow Λ t x i : ℝ) : ℂ) -
          oscillatoryModeSum θ v t i) =ᶠ[atTop] fun t : ℝ ↦
        ∑ μ ∈ S_nz, ∑ k ∈ Finset.range m, (term μ k t - lead μ k t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      have hflow_i : (linearDriftFlow Λ t x i : ℂ) = ∑ μ ∈ S_nz,
          (Complex.exp (-μ * (t : ℂ)) • ∑ k ∈ Finset.range m,
            ((-t : ℂ) ^ k / (k.factorial : ℂ)) • ((N μ ^ k) *ᵥ u μ)) i := by
        have hofLp := congr_fun (ofLp_linearDriftFlow Λ t x) i
        have hmap : ((NormedSpace.exp (-t • Λ) *ᵥ WithLp.ofLp x) i : ℂ) =
            (NormedSpace.exp ((-t : ℂ) • Λℂ) *ᵥ xℂ) i := by
          rw [← exp_real_matrix_map_complex Λ t]; simp [Matrix.mulVec, dotProduct, xℂ]
        rw [show (linearDriftFlow Λ t x i : ℂ) = ((WithLp.ofLp (linearDriftFlow Λ t x) i : ℝ) : ℂ)
          from rfl, hofLp, hmap, ← hu_sum_S, Matrix.mulVec_sum, Finset.sum_apply,
          ← Finset.sum_subset (Finset.filter_subset _ S) fun μ hμS hnot ↦ by
            have hu0_eq : u μ = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hμS, hne⟩)
            simp [hu0_eq]]
        exact Finset.sum_congr rfl fun μ _ ↦ by
          rw [exp_complex_mulVec_of_pow_eq_zero Λℂ μ (hu_pow_m μ) t]
      have hmode_sum : oscillatoryModeSum θ v t i =
          ∑ μ ∈ S_nz, ∑ k ∈ Finset.range m, lead μ k t := by
        have hfilt : S_nz.filter (· ∈ Active) = Active := by
          ext μ; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hμ ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).1
        have hlead_sum : ∑ μ ∈ S_nz, ∑ k ∈ Finset.range m, lead μ k t =
            ∑ μ ∈ Active, Complex.exp (Complex.I * (-μ.im : ℂ) * (t : ℂ)) * w μ i := by
          rw [← hfilt, Finset.sum_filter (p := (· ∈ Active))]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.sum_eq_single d (fun k _ hkd ↦ by simp [lead, hkd])
            (fun hd ↦ False.elim (hd (Finset.mem_range.mpr hd_lt_m)))]
          simp [lead]
        rw [hlead_sum, ← hActive_image, Finset.sum_image fun _ _ _ _ h ↦ hμIdx_inj h,
          oscillatoryModeSum_apply]
        simp only [θ, v, Complex.ofReal_neg]
      rw [Complex.ofReal_mul, hflow_i, hmode_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; dsimp only [term]
      have hexp : (Real.exp (lam * t) : ℂ) * Complex.exp (-μ * (t : ℂ)) =
          (Real.exp ((lam - μ.re) * t) : ℂ) * Complex.exp (Complex.I * (-μ.im : ℂ) * (t : ℂ)) := by
        rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; nth_rw 1 [← Complex.re_add_im μ]; push_cast; ring
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, div_eq_mul_inv]
      rw [show (-t : ℂ) ^ k = (-1 : ℂ) ^ k * (t : ℂ) ^ k by rw [← mul_pow]; simp]
      trans ((Real.exp (lam * t) : ℂ) * Complex.exp (-μ * (t : ℂ))) *
        (((t : ℂ) ^ d)⁻¹ * ((-1 : ℂ) ^ k * (t : ℂ) ^ k * (k.factorial : ℂ)⁻¹ *
          ((N μ ^ k) *ᵥ u μ) i))
      · ring
      · rw [hexp]; ring
    rw [tendsto_congr' hev]
    refine tendsto_finset_sum_nhds_zero S_nz fun μ hμ_nz ↦
      tendsto_finset_sum_nhds_zero (Finset.range m) fun k _ ↦ ?_
    have hexp_norm : ∀ t : ℝ, ‖Complex.exp (Complex.I * (-μ.im : ℂ) * (t : ℂ))‖ = 1 := fun t ↦ by
      rw [show Complex.I * (-μ.im : ℂ) * (t : ℂ) = ((-μ.im * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    by_cases hμ_re : μ.re = lam
    · have hμ_min : μ ∈ S_min := Finset.mem_filter.mpr ⟨hμ_nz, hμ_re⟩
      rcases lt_trichotomy k d with hkd | rfl | hdk
      · simp only [lead, hkd.ne, false_and, ↓reduceIte, sub_zero]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim0 : Tendsto (fun t : ℝ ↦ (t ^ (d - k))⁻¹ *
            ‖((-1 : ℂ) ^ k / (k.factorial : ℂ)) * ((N μ ^ k) *ᵥ u μ) i‖) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop (Nat.sub_pos_of_lt hkd).ne')).mul_const
            ‖((-1 : ℂ) ^ k / (k.factorial : ℂ)) * ((N μ ^ k) *ᵥ u μ) i‖
        refine hlim0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hpow : t ^ k * Real.exp ((lam - μ.re) * t) / t ^ d = (t ^ (d - k))⁻¹ := by
          rw [hμ_re, sub_self, zero_mul, Real.exp_zero, mul_one,
            show d = k + (d - k) by omega, pow_add]
          field_simp [ht.ne']; congr 1; omega
        symm; dsimp only [term]
        rw [hpow, norm_mul, norm_mul (((t ^ (d - k))⁻¹ : ℝ) : ℂ), hexp_norm t, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _))]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        dsimp only [term, lead, w, Pi.smul_apply, smul_eq_mul]
        rw [hμ_re, sub_self, zero_mul, Real.exp_zero, mul_one, div_self (pow_ne_zero d ht.ne'),
          Complex.ofReal_one, one_mul]
        split_ifs with hact
        · ring
        · have hnd0 : (N μ ^ d) *ᵥ u μ = 0 := by
            by_contra hne; exact hact ⟨rfl, Finset.mem_filter.mpr ⟨hμ_min, hne⟩⟩
          simp [hnd0]
      · simp only [term, lead, hdk.ne', false_and, ↓reduceIte, hd_vanish μ hμ_min k hdk,
          Pi.zero_apply, mul_zero, sub_zero]
        exact tendsto_const_nhds
    · have hδ : 0 < μ.re - lam := sub_pos.mpr (lt_of_le_of_ne (hlam_le μ hμ_nz) (Ne.symm hμ_re))
      have hnot_act : μ ∉ Active := fun h ↦ hμ_re (hActive_re μ h)
      simp only [lead, hnot_act, and_false, ↓reduceIte, sub_zero]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (g := fun t : ℝ ↦ (t ^ k * Real.exp (-(μ.re - lam) * t)) *
          ‖((-1 : ℂ) ^ k / (k.factorial : ℂ)) * ((N μ ^ k) *ᵥ u μ) i‖) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
        have ht0 : 0 < t := zero_lt_one.trans_le ht1
        dsimp only [term]
        rw [norm_mul, norm_mul (((t ^ k * Real.exp ((lam - μ.re) * t) / t ^ d : ℝ) : ℂ)),
          hexp_norm t, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg ht0.le k) (Real.exp_nonneg _))
            (pow_nonneg ht0.le d)), show lam - μ.re = -(μ.re - lam) by ring]
        exact mul_le_mul_of_nonneg_right
          (div_le_self (mul_nonneg (pow_nonneg ht0.le k) (Real.exp_nonneg _)) (one_le_pow₀ ht1))
          (norm_nonneg _)
      · have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
          (tendsto_id.const_mul_atTop' hδ)).const_mul ((μ.re - lam) ^ k)⁻¹
        have hscale : Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-(μ.re - lam) * t)) atTop (𝓝 0) := by
          simpa using h1.congr fun t ↦ by
            dsimp only [Function.comp_apply, id_eq]
            rw [mul_pow]; field_simp [hδ.ne']; congr 2; ring
        simpa using hscale.mul_const _
  have hpi : Tendsto (fun t : ℝ ↦ fun i : Fin m ↦
      (Real.exp (lam * t) / t ^ (ℓ - 1)) * linearDriftFlow Λ t x i -
        realModeTrajectory θ v t i) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ by simpa [ℓ] using hcoord i
  have hvec := ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.tendsto 0).comp hpi
  simp only [map_zero] at hvec
  exact tendsto_zero_iff_norm_tendsto_zero.mp (hvec.congr fun _ ↦ by ext i; rfl)

end HartmanGrobman

/-! ### 2. Continuous-Time $\omega$-Limit Sets and Dimension-One Specialization -/

section OmegaLimitSet

private lemma omegaLimitSet_eq_iInter_closure {E : Type*} [TopologicalSpace E] (u : ℝ → E) :
    omegaLimitSet u = ⋂ T : ℝ, closure (u '' Ici T) := by
  ext w; rw [mem_omegaLimitSet_iff, mapClusterPt_iff_frequently, mem_iInter]
  refine ⟨fun hw T ↦ mem_closure_iff_nhds.mpr fun V hV ↦ ?_,
    fun hw V hV ↦ Filter.frequently_atTop.mpr fun T ↦ ?_⟩
  · obtain ⟨t, hut, htT⟩ := ((hw V hV).and_eventually (eventually_ge_atTop T)).exists
    exact ⟨u t, hut, t, htT, rfl⟩
  · rcases mem_closure_iff_nhds.mp (hw T) V hV with ⟨_, hV_mem, t, htT, rfl⟩
    exact ⟨t, htT, hV_mem⟩

/-- The $\omega$-limit set of any continuous-time trajectory $u : \mathbb{R} \to E$ is closed. -/
theorem isClosed_omegaLimitSet {E : Type*} [TopologicalSpace E] (u : ℝ → E) :
    IsClosed (omegaLimitSet u) := by
  rw [omegaLimitSet_eq_iInter_closure]; exact isClosed_iInter fun _ ↦ isClosed_closure

/-- Sequential characterization of the continuous-time $\omega$-limit set in a first-countable
space: $w \in \omega(u)$ iff $u(t_n) \to w$ along some sequence $t_n \to +\infty$. -/
theorem mem_omegaLimitSet_iff_exists_seq {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {u : ℝ → E} {w : E} :
    w ∈ omegaLimitSet u ↔ ∃ tn : ℕ → ℝ, Tendsto tn atTop atTop ∧ Tendsto (u ∘ tn) atTop (𝓝 w) := by
  rw [mem_omegaLimitSet_iff]
  refine ⟨fun hw ↦ ?_, fun ⟨tn, htn, hutn⟩ ↦ (mapClusterPt_comp.mp hutn.mapClusterPt).mono htn⟩
  obtain ⟨s, hs⟩ := (𝓝 w).exists_antitone_basis
  choose tn hutn htn_ge using fun n : ℕ ↦
    ((mapClusterPt_iff_frequently.mp hw (s n) (hs.mem n)).and_eventually
      (eventually_ge_atTop (n : ℝ))).exists
  exact ⟨tn, tendsto_atTop_mono htn_ge tendsto_natCast_atTop_atTop,
    hs.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
      eventually_atTop.mpr ⟨k, fun n hn ↦ hs.antitone hn (hutn n)⟩⟩

/-- If $u : \mathbb{R} \to E$ into a Hausdorff space eventually stays in a compact set $K$, its
$\omega$-limit set is compact. -/
theorem isCompact_omegaLimitSet_of_isCompact {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set E} (hK : IsCompact K) {u : ℝ → E} (hu : ∀ᶠ t in atTop, u t ∈ K) :
    IsCompact (omegaLimitSet u) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hu
  refine hK.of_isClosed_subset (isClosed_omegaLimitSet u) ?_
  rw [omegaLimitSet_eq_iInter_closure]
  exact (iInter_subset _ T₀).trans (by
    simpa only [hK.isClosed.closure_eq] using
      closure_mono (image_subset_iff.mpr fun t ht ↦ hT₀ t ht))

/-- If $u : \mathbb{R} \to E$ eventually stays in a compact set $K$, $\omega(u)$ is nonempty. -/
theorem nonempty_omegaLimitSet_of_isCompact {E : Type*} [TopologicalSpace E]
    {K : Set E} (hK : IsCompact K) {u : ℝ → E} (hu : ∀ᶠ t in atTop, u t ∈ K) :
    (omegaLimitSet u).Nonempty := by
  obtain ⟨w, -, hw⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr hu)
  exact ⟨w, mem_omegaLimitSet_iff.mpr hw⟩

/-- An eventually norm-bounded trajectory in a proper normed space has compact $\omega$-limit. -/
theorem isCompact_omegaLimitSet_of_bounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {u : ℝ → E} {B : ℝ} (hu : ∀ᶠ t in atTop, ‖u t‖ ≤ B) :
    IsCompact (omegaLimitSet u) :=
  isCompact_omegaLimitSet_of_isCompact (isCompact_closedBall (0 : E) B)
    (hu.mono fun _ ht ↦ by simpa using ht)

/-- An eventually norm-bounded trajectory in a proper normed space has nonempty $\omega$-limit. -/
theorem nonempty_omegaLimitSet_of_bounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {u : ℝ → E} {B : ℝ} (hu : ∀ᶠ t in atTop, ‖u t‖ ≤ B) :
    (omegaLimitSet u).Nonempty :=
  nonempty_omegaLimitSet_of_isCompact (isCompact_closedBall (0 : E) B)
    (hu.mono fun _ ht ↦ by simpa using ht)

/-- Subsequence extraction along small-noise time scales $t_\varepsilon \to +\infty$ for
trajectories eventually contained in a compact set $K$. -/
theorem exists_subseq_tendsto_omegaLimitSet_of_isCompact {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {K : Set E} (hK : IsCompact K) {u : ℝ → E}
    (hu : ∀ᶠ t in atTop, u t ∈ K) {tf : ℝ → ℝ} (htf : Tendsto tf (𝓝[>] (0 : ℝ)) atTop)
    {εn : ℕ → ℝ} (hε_pos : ∀ n, 0 < εn n) (hε_lim : Tendsto εn atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, ∃ w ∈ omegaLimitSet u,
      StrictMono φ ∧ Tendsto (fun k ↦ u (tf (εn (φ k)))) atTop (𝓝 w) := by
  have htn : Tendsto (fun n ↦ tf (εn n)) atTop atTop :=
    htf.comp (tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩)
  obtain ⟨w, -, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq' (htn.eventually hu).frequently
  have hcl : MapClusterPt w atTop (u ∘ fun k ↦ tf (εn (φ k))) := hφ_lim.mapClusterPt
  exact ⟨φ, w, mem_omegaLimitSet_iff.mpr
    ((mapClusterPt_comp.mp hcl).mono (htn.comp hφ_mono.tendsto_atTop)), hφ_mono, hφ_lim⟩

/-- Subsequence extraction along small-noise time scales for eventually norm-bounded trajectories in
a proper normed space. -/
theorem exists_subseq_tendsto_omegaLimitSet_of_bounded {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {u : ℝ → E} {B : ℝ} (hu : ∀ᶠ t in atTop, ‖u t‖ ≤ B)
    {tf : ℝ → ℝ} (htf : Tendsto tf (𝓝[>] (0 : ℝ)) atTop)
    {εn : ℕ → ℝ} (hε_pos : ∀ n, 0 < εn n) (hε_lim : Tendsto εn atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, ∃ w ∈ omegaLimitSet u,
      StrictMono φ ∧ Tendsto (fun k ↦ u (tf (εn (φ k)))) atTop (𝓝 w) :=
  exists_subseq_tendsto_omegaLimitSet_of_isCompact (isCompact_closedBall (0 : E) B)
    (hu.mono fun _ ht ↦ by simpa using ht) htf hε_pos hε_lim

/-- Nonemptiness of $\omega(v(\cdot; x))$ for a real-valued oscillatory mode trajectory with
$\mathbb{C}$-linearly independent mode vectors. -/
theorem nonempty_omegaLimitSet_realModeTrajectory {m mStar : ℕ}
    {θ : Fin mStar → ℝ} {v : Fin mStar → Fin m → ℂ}
    (hmStar : 1 ≤ mStar) (hv : LinearIndependent ℂ v)
    (hreal : ∀ t : ℝ, ∀ i : Fin m, oscillatoryModeSum θ v t i = (realModeTrajectory θ v t i : ℂ)) :
    (omegaLimitSet (realModeTrajectory θ v)).Nonempty := by
  obtain ⟨⟨_, B, _, _, hB⟩, _, _⟩ := exists_pos_bounds_realModeTrajectory hmStar hv hreal
  exact nonempty_omegaLimitSet_of_bounded (Eventually.of_forall fun t ↦ (hB t).2)

/-- Compactness of $\omega(v(\cdot; x))$ for a real-valued oscillatory mode trajectory with
$\mathbb{C}$-linearly independent mode vectors. -/
theorem isCompact_omegaLimitSet_realModeTrajectory {m mStar : ℕ}
    {θ : Fin mStar → ℝ} {v : Fin mStar → Fin m → ℂ}
    (hmStar : 1 ≤ mStar) (hv : LinearIndependent ℂ v)
    (hreal : ∀ t : ℝ, ∀ i : Fin m, oscillatoryModeSum θ v t i = (realModeTrajectory θ v t i : ℂ)) :
    IsCompact (omegaLimitSet (realModeTrajectory θ v)) := by
  obtain ⟨⟨_, B, _, _, hB⟩, _, _⟩ := exists_pos_bounds_realModeTrajectory hmStar hv hreal
  exact isCompact_omegaLimitSet_of_bounded (Eventually.of_forall fun t ↦ (hB t).2)

/-- Uniform positive lower and upper Euclidean norm bounds across $\omega(v(\cdot; x))$. -/
theorem exists_pos_bounds_omegaLimitSet_realModeTrajectory {m mStar : ℕ}
    {θ : Fin mStar → ℝ} {v : Fin mStar → Fin m → ℂ}
    (hmStar : 1 ≤ mStar) (hv : LinearIndependent ℂ v)
    (hreal : ∀ t : ℝ, ∀ i : Fin m, oscillatoryModeSum θ v t i = (realModeTrajectory θ v t i : ℂ)) :
    ∃ c B : ℝ, 0 < c ∧ c ≤ B ∧
      ∀ w ∈ omegaLimitSet (realModeTrajectory θ v), c ≤ ‖w‖ ∧ ‖w‖ ≤ B := by
  obtain ⟨⟨c, B, hc, hcB, hbounds⟩, _, _⟩ := exists_pos_bounds_realModeTrajectory hmStar hv hreal
  refine ⟨c, B, hc, hcB, fun w hw ↦ ?_⟩
  obtain ⟨tn, _, hutn⟩ := mem_omegaLimitSet_iff_exists_seq.mp hw
  have hnorm_lim : Tendsto (fun n ↦ ‖realModeTrajectory θ v (tn n)‖) atTop (𝓝 ‖w‖) :=
    continuous_norm.continuousAt.tendsto.comp hutn
  exact ⟨ge_of_tendsto' hnorm_lim fun n ↦ (hbounds (tn n)).1,
    le_of_tendsto' hnorm_lim fun n ↦ (hbounds (tn n)).2⟩

/-- Exclusion of $0$ from $\omega(v(\cdot; x))$ for $\mathbb{C}$-linearly independent modes. -/
theorem zero_notMem_omegaLimitSet_realModeTrajectory {m mStar : ℕ}
    {θ : Fin mStar → ℝ} {v : Fin mStar → Fin m → ℂ}
    (hmStar : 1 ≤ mStar) (hv : LinearIndependent ℂ v)
    (hreal : ∀ t : ℝ, ∀ i : Fin m, oscillatoryModeSum θ v t i = (realModeTrajectory θ v t i : ℂ)) :
    (0 : EuclideanSpace ℝ (Fin m)) ∉ omegaLimitSet (realModeTrajectory θ v) := by
  intro h0
  obtain ⟨c, _, hc, _, hbounds⟩ :=
    exists_pos_bounds_omegaLimitSet_realModeTrajectory hmStar hv hreal
  have hc0 := (hbounds 0 h0).1; simp only [norm_zero] at hc0; linarith

/-- One-dimensional specialization of the linear drift flow, constant mode trajectory, and
singleton nonzero $\omega$-limit set when $-\Lambda \in \mathbb{R}^{1 \times 1}$ is Hurwitz stable
and $x \neq 0$. -/
theorem hartmanGrobman_dim_one {Λ : Matrix (Fin 1) (Fin 1) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    0 < Λ 0 0 ∧
    (∀ t : ℝ, linearDriftFlow Λ t x = Real.exp (-(Λ 0 0) * t) • x) ∧
    (∀ t : ℝ, realModeTrajectory (fun _ : Fin 1 ↦ 0) (fun _ i ↦ (x i : ℂ)) t = x) ∧
    omegaLimitSet (realModeTrajectory (fun _ : Fin 1 ↦ 0) (fun _ i ↦ (x i : ℂ))) = {x} ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∉
      omegaLimitSet (realModeTrajectory (fun _ : Fin 1 ↦ 0) (fun _ i ↦ (x i : ℂ))) := by
  have hΛ_pos : 0 < Λ 0 0 := by
    let e : Fin 1 → ℂ := fun _ ↦ 1
    have heig : ((-Λ).map (algebraMap ℝ ℂ)) *ᵥ e = (-(Λ 0 0 : ℂ)) • e := by
      ext i; fin_cases i; simp [e, Matrix.mulVec, dotProduct]
    simpa using (Matrix.isHurwitzStable_iff_forall_eigenvector (-Λ)).mp hΛ _ e
      (fun h ↦ one_ne_zero (congr_fun h 0)) heig
  have hflow : ∀ t : ℝ, linearDriftFlow Λ t x = Real.exp (-(Λ 0 0) * t) • x := fun t ↦ by
    ext i
    have hdiag : -t • Λ = Matrix.diagonal (fun _ : Fin 1 ↦ -(Λ 0 0) * t) := by
      ext r s; fin_cases r; fin_cases s; simp [mul_comm]
    have hof := congr_fun (ofLp_linearDriftFlow Λ t x) i
    fin_cases i
    simpa [hdiag, Matrix.exp_diagonal, Real.exp_eq_exp_ℝ, Matrix.mulVec_diagonal] using hof
  have htraj : ∀ t : ℝ, realModeTrajectory (fun _ : Fin 1 ↦ 0) (fun _ i ↦ (x i : ℂ)) t = x :=
    fun t ↦ by ext i; rw [realModeTrajectory_apply, oscillatoryModeSum_apply]; simp
  have homega :
      omegaLimitSet (realModeTrajectory (fun _ : Fin 1 ↦ 0) (fun _ i ↦ (x i : ℂ))) = {x} := by
    ext w; rw [mem_omegaLimitSet_iff_exists_seq, mem_singleton_iff]
    simp_rw [Function.comp_def, htraj]
    exact ⟨fun ⟨_, _, hlim⟩ ↦ tendsto_nhds_unique hlim tendsto_const_nhds,
      fun h ↦ h ▸ ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop, tendsto_const_nhds⟩⟩
  exact ⟨hΛ_pos, hflow, htraj, homega, by rw [homega, mem_singleton_iff]; exact hx.symm⟩

end OmegaLimitSet

/-! ### 3. Slow Variation of Noise Scales and Cut-Off Time-Scale Asymptotics -/

section CutoffScales

/-- If $\sigma_t / \sigma_{t + r} \to 1$ as $t \to +\infty$ for every $r > 0$, then $u \mapsto
\sigma(\ln u)$ is slowly varying at $+\infty$. -/
theorem HasFixedShiftRatioOne.isSlowlyVarying_comp_log {σ : ℝ → ℝ}
    (hσ : HasFixedShiftRatioOne σ) :
    Asymptotics.IsSlowlyVarying (fun u ↦ σ (Real.log u)) := by
  obtain ⟨hpos, hshift⟩ := hasFixedShiftRatioOne_iff.mp hσ
  rw [Asymptotics.isSlowlyVarying_iff]
  refine ⟨(eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦ hpos _ (Real.log_pos hu), fun c hc ↦ ?_⟩
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · refine ((hshift (-Real.log c) (neg_pos.mpr (Real.log_neg hc hc1))).comp
      (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop' hc))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp only [Function.comp_apply, id_eq]
    rw [show Real.log (c * u) + -Real.log c = Real.log u by rw [Real.log_mul hc.ne' hu.ne']; ring]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    rw [one_mul, div_self (hpos (Real.log u) (Real.log_pos hu)).ne']
  · have hinv : Tendsto (fun t : ℝ ↦ σ (t + Real.log c) / σ t) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using (hshift (Real.log c) (Real.log_pos hc1)).inv₀ one_ne_zero
    refine (hinv.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp only [Function.comp_apply]; rw [Real.log_mul hc.ne' hu.ne', add_comm]

/-- Any Borel-measurable scale $\sigma$ satisfying `HasFixedShiftRatioOne σ` admits a Karamata
representation after logarithmic reparametrization $u \mapsto \sigma(\ln u)$. -/
theorem HasFixedShiftRatioOne.hasKaramataRepresentation_comp_log {σ : ℝ → ℝ}
    (hσ : HasFixedShiftRatioOne σ) (hmeas : Measurable σ) :
    Asymptotics.HasKaramataRepresentation (fun u ↦ σ (Real.log u)) :=
  hσ.isSlowlyVarying_comp_log.hasKaramataRepresentation (hmeas.comp Real.measurable_log)

/-- Subexponential growth $\sigma_t = o(e^{c t})$ as $t \to +\infty$ for any $c > 0$ and any
Borel-measurable scale $\sigma$ satisfying `HasFixedShiftRatioOne σ`. -/
theorem HasFixedShiftRatioOne.isLittleO_exp {σ : ℝ → ℝ}
    (hσ : HasFixedShiftRatioOne σ) (hmeas : Measurable σ) {c : ℝ} (hc : 0 < c) :
    σ =o[atTop] fun t ↦ Real.exp (c * t) := by
  rw [Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun t h0 ↦
    False.elim (Real.exp_ne_zero (c * t) h0))]
  refine ((hσ.isSlowlyVarying_comp_log.tendsto_rpow_neg_mul_nhds_zero
    (hmeas.comp Real.measurable_log) hc).comp Real.tendsto_exp_atTop).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Real.log_exp, ← Real.exp_mul, show t * -c = -(c * t) by ring, Real.exp_neg,
    div_eq_mul_inv, mul_comm]

/-- Asymptotic scale equivalence under $o(t)$ perturbations implies fixed-shift ratio $1$. -/
theorem IsAsymptoticCutoffScale.hasFixedShiftRatioOne {σ : ℝ → ℝ}
    (hσ : IsAsymptoticCutoffScale σ) :
    HasFixedShiftRatioOne σ := by
  obtain ⟨hpos, hscale⟩ := isAsymptoticCutoffScale_iff.mp hσ
  rw [hasFixedShiftRatioOne_iff]
  refine ⟨hpos, fun r hr ↦ Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, T, hT, hbound⟩ := hscale η hη
  filter_upwards [eventually_ge_atTop (max T (r / δ + 1))] with t ht
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := hT.trans_le htT
  have htr : r / δ < t := by linarith [(le_max_right T (r / δ + 1)).trans ht]
  have hdiv : |(t + r) / t - 1| < δ := by
    rw [add_div, div_self ht_pos.ne', add_sub_cancel_left, abs_of_pos (div_pos hr ht_pos),
      div_lt_iff₀ ht_pos]; linarith [(div_lt_iff₀ hδ).mp htr]
  simpa [Real.dist_eq] using hbound t htT (t + r) hdiv

/-- Ratio limit transfer for asymptotic cut-off scales along $f \to +\infty$ and $g / f \to 1$. -/
theorem IsAsymptoticCutoffScale.tendsto_div_of_tendsto_div_one {ι : Type*} {l : Filter ι}
    {σ : ℝ → ℝ} {f g : ι → ℝ} (hσ : IsAsymptoticCutoffScale σ)
    (hf : Tendsto f l atTop) (hfg : Tendsto (fun x ↦ g x / f x) l (𝓝 1)) :
    Tendsto (fun x ↦ σ (f x) / σ (g x)) l (𝓝 1) := by
  obtain ⟨_, hscale⟩ := isAsymptoticCutoffScale_iff.mp hσ
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  obtain ⟨δ, hδ, T, _, hbound⟩ := hscale η hη
  filter_upwards [hf.eventually_ge_atTop T, Metric.tendsto_nhds.mp hfg δ hδ] with x hfx hfgx
  exact by simpa [Real.dist_eq] using hbound (f x) hfx (g x) (by simpa [Real.dist_eq] using hfgx)

/-- Logarithmic sublinear growth $\ln(\sigma_t) / t \to 0$ as $t \to +\infty$ for any asymptotic
cut-off scale $\sigma$. -/
theorem IsAsymptoticCutoffScale.tendsto_log_div_atTop {σ : ℝ → ℝ}
    (hσ : IsAsymptoticCutoffScale σ) :
    Tendsto (fun t ↦ Real.log (σ t) / t) atTop (𝓝 0) := by
  obtain ⟨hpos, hscale⟩ := isAsymptoticCutoffScale_iff.mp hσ
  obtain ⟨δ, hδ, T, hT, hbound⟩ := hscale (1 / 2) (by norm_num)
  let q : ℝ := 1 + min (δ / 2) (1 / 2)
  have hq_gt : 1 < q := by
    dsimp only [q]; linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt
  have hstep : ∀ u ≥ T, ∀ v ∈ Icc u (q * u), |Real.log (σ v) - Real.log (σ u)| ≤ Real.log 2 :=
    fun u hu v ⟨huv, hvq⟩ ↦ by
      have hu_pos : 0 < u := hT.trans_le hu
      have hvu : |v / u - 1| < δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div hu_pos).mpr huv))]
        have h2 : v / u - 1 ≤ min (δ / 2) (1 / 2) := by
          have := (div_le_iff₀ hu_pos).mpr hvq; dsimp only [q] at this; linarith
        exact h2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
      have hrat := hbound u hu v hvu
      have hσu := hpos u hu_pos; have hσv := hpos v (hu_pos.trans_le huv)
      rw [show Real.log (σ v) - Real.log (σ u) = -Real.log (σ u / σ v) by
        rw [Real.log_div hσu.ne' hσv.ne']; ring, abs_neg, abs_le]
      exact ⟨by rw [← Real.log_inv]; exact (Real.log_lt_log (by norm_num)
        (by linarith [(abs_lt.mp hrat).1])).le,
        (Real.log_lt_log (div_pos hσu hσv) (by linarith [(abs_lt.mp hrat).2])).le⟩
  have hind : ∀ k : ℕ, ∀ t ∈ Icc (q ^ k * T) (q ^ (k + 1) * T),
      |Real.log (σ t) - Real.log (σ T)| ≤ ((k : ℝ) + 1) * Real.log 2 := fun k ↦ by
    induction k with
    | zero => intro t ht; simpa using hstep T le_rfl t (by simpa using ht)
    | succ k ih =>
        intro t ht
        have h1 := ih (q ^ (k + 1) * T)
          ⟨mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq_gt.le (Nat.le_succ k)) hT.le, le_rfl⟩
        have h2 := hstep (q ^ (k + 1) * T) (le_mul_of_one_le_left hT.le (one_le_pow₀ hq_gt.le)) t
          ⟨ht.1, by simpa [pow_succ', mul_assoc] using ht.2⟩
        linarith [abs_sub_le (Real.log (σ t)) (Real.log (σ (q ^ (k + 1) * T))) (Real.log (σ T)),
          show Real.log 2 + ((k : ℝ) + 1) * Real.log 2 = (((k + 1 : ℕ) : ℝ) + 1) * Real.log 2 by
            push_cast; ring]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C₀ : ℝ := |Real.log (σ T)| + (1 - Real.log T / Real.log q) * Real.log 2
  let C₁ : ℝ := Real.log 2 / Real.log q
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun t : ℝ ↦ |C₀| * t⁻¹ + C₁ * (Real.log t / t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max T 1)] with t ht
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := hT.trans_le htT
    let x : ℝ := Real.log (t / T) / Real.log q
    let k : ℕ := ⌊x⌋₊
    have hk_le : (k : ℝ) ≤ x :=
      Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hT).mpr htT)) hlogq_pos.le)
    have ht_mem : t ∈ Icc (q ^ k * T) (q ^ (k + 1) * T) := by
      have hlo : q ^ k ≤ t / T := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans hq_gt),
          ← Real.exp_log (div_pos ht_pos hT), Real.exp_le_exp]
        linarith [(le_div_iff₀ hlogq_pos).mp hk_le]
      have hhi : t / T ≤ q ^ (k + 1) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans hq_gt),
          ← Real.exp_log (div_pos ht_pos hT), Real.exp_le_exp]
        have := (div_lt_iff₀ hlogq_pos).mp (Nat.lt_floor_add_one x); push_cast; linarith
      exact ⟨(le_div_iff₀ hT).mp hlo, (div_le_iff₀ hT).mp hhi⟩
    have hlog_bound : |Real.log (σ t)| ≤ |C₀| + C₁ * Real.log t := by
      have hk_x : ((k : ℝ) + 1) * Real.log 2 ≤ (x + 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg one_le_two)
      have hx_eq : |Real.log (σ T)| + (x + 1) * Real.log 2 = C₀ + C₁ * Real.log t := by
        dsimp only [x, C₀, C₁]; rw [Real.log_div ht_pos.ne' hT.ne']; ring
      linarith [hind k t ht_mem, abs_sub_abs_le_abs_sub (Real.log (σ t)) (Real.log (σ T)),
        le_abs_self C₀]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos,
      show |C₀| * t⁻¹ + C₁ * (Real.log t / t) = (|C₀| + C₁ * Real.log t) / t by ring]
    exact div_le_div_of_nonneg_right hlog_bound ht_pos.le
  · have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using (tendsto_inv_atTop_zero.const_mul |C₀|).add (hlog_div.const_mul C₁)

/-- Any positive constant scale $\sigma_t = c > 0$ is an asymptotic cut-off scale. -/
theorem isAsymptoticCutoffScale_const {c : ℝ} (hc : 0 < c) :
    IsAsymptoticCutoffScale (fun _ ↦ c) := by
  rw [isAsymptoticCutoffScale_iff]
  exact ⟨fun _ _ ↦ hc, fun η hη ↦ ⟨1, zero_lt_one, 1, zero_lt_one,
    fun _ _ _ _ ↦ by simpa [div_self hc.ne'] using hη⟩⟩

/-- Any Borel-measurable regularly varying scale $\sigma$ of index $\rho \in \mathbb{R}$ that is
strictly positive on $(0, \infty)$ is an asymptotic cut-off scale. -/
theorem isAsymptoticCutoffScale_of_isRegularlyVarying {σ : ℝ → ℝ} {ρ : ℝ}
    (hpos : ∀ t > 0, 0 < σ t) (hmeas : Measurable σ) (hRV : Asymptotics.IsRegularlyVarying σ ρ) :
    IsAsymptoticCutoffScale σ := by
  rw [isAsymptoticCutoffScale_iff]
  refine ⟨hpos, fun η hη ↦ ?_⟩
  let η' : ℝ := min (1 / 4) (η / 4)
  have hη'_pos : 0 < η' := lt_min (by norm_num) (by linarith)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    (continuousAt_id.rpow_const (Or.inl one_ne_zero) :
      ContinuousAt (fun c : ℝ ↦ c ^ ρ) 1) η' hη'_pos
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hRV.tendstoUniformlyOn_div hmeas (a := 1 / 2) (b := 3 / 2) (by norm_num)) η' hη'_pos)
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀_pos (by norm_num), max T₀ 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht s hs ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
  let c : ℝ := s / t
  have hlt_half : |c - 1| < 1 / 2 := hs.trans_le (min_le_right _ _)
  have h_unif : |σ s / σ t - c ^ ρ| < η' := by
    have := hT₀ t ((le_max_left _ _).trans ht) c
      ⟨by linarith [(abs_lt.mp hlt_half).1], by linarith [(abs_lt.mp hlt_half).2]⟩
    rw [div_mul_cancel₀ s ht_pos.ne'] at this
    simpa [Real.dist_eq, abs_sub_comm] using this
  have h_pow : |c ^ ρ - 1| < η' := by
    simpa [Real.dist_eq] using hδ₀ (show dist c 1 < δ₀ from hs.trans_le (min_le_left _ _))
  have h_st : |σ s / σ t - 1| < 2 * η' := by linarith [abs_sub_le (σ s / σ t) (c ^ ρ) 1]
  have h_half : 1 / 2 < σ s / σ t := by
    linarith [(abs_lt.mp h_st).1, show η' ≤ 1 / 4 from min_le_left _ _]
  have h_pos_ratio : 0 < σ s / σ t := by linarith
  have h_inv : σ t / σ s - 1 = (1 - σ s / σ t) / (σ s / σ t) := by
    have hσs_ne : σ s ≠ 0 := fun h0 ↦ by simp [h0] at h_pos_ratio
    field_simp [(hpos t ht_pos).ne', hσs_ne]
  rw [h_inv, abs_div, abs_of_pos h_pos_ratio, abs_sub_comm, div_lt_iff₀ h_pos_ratio]
  nlinarith [show η' ≤ η / 4 from min_le_right _ _]

/-- Every real power scale $t \mapsto t^\rho$ ($\rho \in \mathbb{R}$) is an asymptotic cut-off
scale. -/
theorem isAsymptoticCutoffScale_rpow (ρ : ℝ) :
    IsAsymptoticCutoffScale (fun t : ℝ ↦ t ^ ρ) :=
  isAsymptoticCutoffScale_of_isRegularlyVarying (fun _ ht ↦ Real.rpow_pos_of_pos ht ρ)
    (measurable_id.pow_const ρ) (Asymptotics.isRegularlyVarying_rpow ρ)

/-- The square-root scale $t \mapsto \sqrt{t}$ is an asymptotic cut-off scale. -/
theorem isAsymptoticCutoffScale_sqrt : IsAsymptoticCutoffScale Real.sqrt :=
  isAsymptoticCutoffScale_of_isRegularlyVarying (fun _ ht ↦ Real.sqrt_pos.mpr ht)
    Real.continuous_sqrt.measurable <|
    (Asymptotics.isRegularlyVarying_rpow (1 / 2)).congr <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ (Real.sqrt_eq_rpow t).symm

/-- Divergence of $t^*_\varepsilon = \lambda^{-1} \ln(\varepsilon^{-1}) \to +\infty$ as
$\varepsilon \to 0^+$ for $\lambda > 0$. -/
theorem tendsto_baseCutoffTime_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (baseCutoffTime lam) (𝓝[>] (0 : ℝ)) atTop :=
  ((Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).const_mul_atTop
    (inv_pos.mpr hlam)).congr fun ε ↦ (baseCutoffTime_def lam ε).symm

/-- Asymptotic equivalence $t^{\mathsf{cut}}_\varepsilon / t^*_\varepsilon \to 1$ as
$\varepsilon \to 0^+$ for $\lambda > 0$ and any asymptotic cut-off scale $\sigma$. -/
theorem tendsto_cutoffTime_div_baseCutoffTime {lam : ℝ} {ℓ : ℕ} {σ : ℝ → ℝ}
    (hlam : 0 < lam) (hσ : IsAsymptoticCutoffScale σ) :
    Tendsto (fun ε ↦ cutoffTime lam ℓ σ ε / baseCutoffTime lam ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hbase := tendsto_baseCutoffTime_atTop hlam
  have hlog_u : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomb : Tendsto (fun ε ↦ 1 + ((ℓ : ℝ) - 1) *
      (Real.log (lam * baseCutoffTime lam ε) / (lam * baseCutoffTime lam ε)) -
      lam⁻¹ * (Real.log (σ (baseCutoffTime lam ε)) / baseCutoffTime lam ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds.add
      ((hlog_u.comp (hbase.const_mul_atTop hlam)).const_mul ((ℓ : ℝ) - 1))).sub
      ((hσ.tendsto_log_div_atTop.comp hbase).const_mul lam⁻¹)
  refine hcomb.congr' ?_
  filter_upwards [hbase.eventually_gt_atTop 0] with ε hpos
  rw [cutoffTime_def]; field_simp [hlam.ne', hpos.ne']

/-- Divergence $t^{\mathsf{cut}}_\varepsilon \to +\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_cutoffTime_atTop {lam : ℝ} {ℓ : ℕ} {σ : ℝ → ℝ}
    (hlam : 0 < lam) (hσ : IsAsymptoticCutoffScale σ) :
    Tendsto (cutoffTime lam ℓ σ) (𝓝[>] (0 : ℝ)) atTop := by
  have hbase := tendsto_baseCutoffTime_atTop hlam
  refine (Filter.Tendsto.pos_mul_atTop zero_lt_one
    (tendsto_cutoffTime_div_baseCutoffTime (ℓ := ℓ) hlam hσ) hbase).congr' ?_
  filter_upwards [hbase.eventually_gt_atTop 0] with ε hpos
  exact div_mul_cancel₀ _ hpos.ne'

/-- Window-to-cut-off ratio $w_\varepsilon / t^{\mathsf{cut}}_\varepsilon \to 0$ as
$\varepsilon \to 0^+$ whenever $w_\varepsilon$ converges to a finite limit $w_0$. -/
theorem tendsto_window_div_cutoffTime {lam : ℝ} {ℓ : ℕ} {σ w : ℝ → ℝ} {w₀ : ℝ}
    (hlam : 0 < lam) (hσ : IsAsymptoticCutoffScale σ)
    (hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w₀)) :
    Tendsto (fun ε ↦ w ε / cutoffTime lam ℓ σ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    hw.mul (tendsto_inv_atTop_zero.comp (tendsto_cutoffTime_atTop hlam hσ))

/-- Divergence $t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon \to +\infty$ as $\varepsilon \to
0^+$ for every window shift $r \in \mathbb{R}$. -/
theorem tendsto_cutoffTime_add_window_atTop {lam : ℝ} {ℓ : ℕ} {σ w : ℝ → ℝ} {w₀ : ℝ}
    (hlam : 0 < lam) (hσ : IsAsymptoticCutoffScale σ)
    (hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w₀)) (r : ℝ) :
    Tendsto (fun ε ↦ cutoffTime lam ℓ σ ε + r * w ε) (𝓝[>] (0 : ℝ)) atTop :=
  (tendsto_cutoffTime_atTop hlam hσ).atTop_add (hw.const_mul r)

/-- Cut-off prefactor limit along $t_\varepsilon = t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon$
with natural-power reciprocal constant $(\lambda^{\ell - 1})^{-1} e^{-\lambda r w_0}$. -/
theorem tendsto_cutoff_prefactor_inv_pow {lam : ℝ} {ℓ : ℕ} {σ w : ℝ → ℝ} {w₀ : ℝ}
    (hlam : 0 < lam) (hℓ : 1 ≤ ℓ) (hσ : IsAsymptoticCutoffScale σ)
    (hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w₀)) (r : ℝ) :
    Tendsto (fun ε ↦
      (cutoffTime lam ℓ σ ε + r * w ε) ^ (ℓ - 1) *
        Real.exp (-lam * (cutoffTime lam ℓ σ ε + r * w ε)) /
        (ε * σ (cutoffTime lam ℓ σ ε + r * w ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((lam ^ (ℓ - 1))⁻¹ * Real.exp (-lam * r * w₀))) := by
  obtain ⟨hσ_pos, _⟩ := isAsymptoticCutoffScale_iff.mp hσ
  let tStar := baseCutoffTime lam
  let tf := fun ε ↦ cutoffTime lam ℓ σ ε + r * w ε
  have htStar_top : Tendsto tStar (𝓝[>] (0 : ℝ)) atTop := tendsto_baseCutoffTime_atTop hlam
  have htf_div : Tendsto (fun ε ↦ tf ε / tStar ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hw_div : Tendsto (fun ε ↦ w ε / tStar ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [div_eq_mul_inv] using hw.mul (tendsto_inv_atTop_zero.comp htStar_top)
    simpa [tf, add_div, mul_div_assoc] using
      (tendsto_cutoffTime_div_baseCutoffTime (ℓ := ℓ) hlam hσ).add (hw_div.const_mul r)
  have hprod : Tendsto (fun ε ↦ (lam ^ (ℓ - 1))⁻¹ * (tf ε / tStar ε) ^ (ℓ - 1) *
      (σ (tStar ε) / σ (tf ε)) * Real.exp (-lam * r * w ε))
      (𝓝[>] (0 : ℝ)) (𝓝 ((lam ^ (ℓ - 1))⁻¹ * Real.exp (-lam * r * w₀))) := by
    simpa using ((tendsto_const_nhds.mul (htf_div.pow (ℓ - 1))).mul
      (hσ.tendsto_div_of_tendsto_div_one htStar_top htf_div)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (hw.const_mul (-lam * r)))
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, htStar_top.eventually_gt_atTop 0,
    (tendsto_cutoffTime_add_window_atTop (ℓ := ℓ) hlam hσ hw r).eventually_gt_atTop 0]
    with ε (hε : 0 < ε) htStar_pos htf_pos
  have hexp_tStar : Real.exp (-lam * tStar ε) = ε := by
    dsimp only [tStar]
    rw [baseCutoffTime_def, show -lam * (lam⁻¹ * Real.log ε⁻¹) = -Real.log ε⁻¹ by
      field_simp [hlam.ne'], Real.log_inv, neg_neg, Real.exp_log hε]
  have hℓ_cast : (ℓ : ℝ) - 1 = ((ℓ - 1 : ℕ) : ℝ) := by simp [Nat.cast_sub hℓ]
  have hexp_tf : Real.exp (-lam * tf ε) =
      ε * (lam ^ (ℓ - 1) * tStar ε ^ (ℓ - 1))⁻¹ * σ (tStar ε) * Real.exp (-lam * r * w ε) := by
    dsimp only [tf]
    rw [cutoffTime_def, show -lam * (baseCutoffTime lam ε +
        (((ℓ : ℝ) - 1) / lam) * Real.log (lam * baseCutoffTime lam ε) -
        lam⁻¹ * Real.log (σ (baseCutoffTime lam ε)) + r * w ε) =
        (-lam * tStar ε) + (-(((ℓ - 1 : ℕ) : ℝ) * Real.log (lam * tStar ε))) +
          Real.log (σ (tStar ε)) + (-lam * r * w ε) by
        rw [← hℓ_cast]; dsimp only [tStar]; field_simp [hlam.ne']; ring,
      Real.exp_add, Real.exp_add, Real.exp_add, hexp_tStar, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (mul_pos hlam htStar_pos), mul_pow, Real.exp_log (hσ_pos _ htStar_pos)]
  change (lam ^ (ℓ - 1))⁻¹ * (tf ε / tStar ε) ^ (ℓ - 1) *
      (σ (tStar ε) / σ (tf ε)) * Real.exp (-lam * r * w ε) =
      tf ε ^ (ℓ - 1) * Real.exp (-lam * tf ε) / (ε * σ (tf ε))
  rw [hexp_tf, div_pow]
  field_simp [hε.ne', hlam.ne', htStar_pos.ne', (hσ_pos _ htf_pos).ne']

/-- Cut-off prefactor limit along $t_\varepsilon = t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon$:
for $\lambda > 0$, $\ell \ge 1$, `IsAsymptoticCutoffScale σ`, and $w_\varepsilon \to w_0$,
$(t_\varepsilon^{\ell - 1} e^{-\lambda t_\varepsilon}) / (\varepsilon \sigma_{t_\varepsilon}) \to
\lambda^{1 - \ell} e^{-\lambda r w_0}$ as $\varepsilon \to 0^+$ for every $r \in \mathbb{R}$. -/
theorem tendsto_cutoff_prefactor {lam : ℝ} {ℓ : ℕ} {σ w : ℝ → ℝ} {w₀ : ℝ}
    (hlam : 0 < lam) (hℓ : 1 ≤ ℓ) (hσ : IsAsymptoticCutoffScale σ)
    (hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w₀)) (r : ℝ) :
    Tendsto (fun ε ↦
      (cutoffTime lam ℓ σ ε + r * w ε) ^ (ℓ - 1) *
        Real.exp (-lam * (cutoffTime lam ℓ σ ε + r * w ε)) /
        (ε * σ (cutoffTime lam ℓ σ ε + r * w ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (lam ^ (1 - (ℓ : ℤ)) * Real.exp (-lam * r * w₀))) := by
  have hzpow : (lam ^ (ℓ - 1))⁻¹ = lam ^ (1 - (ℓ : ℤ)) := by
    rw [show (1 - (ℓ : ℤ)) = -((ℓ - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  simpa only [hzpow] using tendsto_cutoff_prefactor_inv_pow hlam hℓ hσ hw r

end CutoffScales

end Papers.arxiv_2502_07911

end
