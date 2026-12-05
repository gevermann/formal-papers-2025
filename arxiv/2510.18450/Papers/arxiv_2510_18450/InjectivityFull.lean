module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.InjectivityFull.SpatialMRT
public import Papers.arxiv_2510_18450.TensorAlgebra
public import Papers.arxiv_2510_18450.TransformCalculus

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Full-Direction and Full-Sphere Injectivity and Kernel of the MLRT

This module builds on `InjectivityFull.SpatialMRT`, `TensorAlgebra`, and `TransformCalculus` to
prove the two main global uniqueness results of `arXiv:2510.18450`:

1. `mlrt_inj_full_dir` (`Theorem \ref{thm:whole_inj_MLRT2}`): full-direction injectivity of
   `mlrt c m m` on `Spacetime n × SpaceVec n` for `2 ≤ n` and `0 < c`.
2. `mlrtSphere_ker` (`Theorem \ref{thm_fullsph}`): exact kernel characterization of the spherical
   Momentum Light Ray Transform `mlrtSphere c m m` for `2 ≤ n` and `0 < c` (vanishing iff `f = 0`
   when `m < 2`, and iff `f = symProdSub hm (minkowskiTensor n (1 / c)) u` for a smooth compactly
   supported symmetric `(m - 2)`-tensor field `u` when `2 ≤ m`).

All results use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section FullDirectionInjectivity

private lemma mlrt_eq_zero_of_ne_zero {n m : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n m f)
    (hzero : ∀ (tx : Spacetime n) (ω : SpaceVec n), ω ≠ 0 → mlrt c m m f tx ω = 0)
    (tx : Spacetime n) (ω : SpaceVec n) : mlrt c m m f tx ω = 0 := by
  by_cases hω : ω = 0
  · subst hω
    let e₀ : SpaceVec n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₀ : e₀ ≠ 0 := by
      intro h
      have h0 := congrArg (fun v : SpaceVec n ↦ v ⟨0, by omega⟩) h
      simp [e₀] at h0
    have hseq : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • e₀)
        Filter.atTop (𝓝 (0 : SpaceVec n)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀
    have hconst : ∀ k : ℕ, mlrt c m m f tx ((1 / ((k : ℝ) + 1)) • e₀) = 0 := fun k ↦
      hzero tx _ (smul_ne_zero (by positivity) he₀)
    have hlim : Filter.Tendsto (fun k : ℕ ↦ mlrt c m m f tx ((1 / ((k : ℝ) + 1)) • e₀))
        Filter.atTop (𝓝 (mlrt c m m f tx 0)) :=
      (contDiff_mlrt_dir hc m hf tx).continuous.continuousAt.tendsto.comp hseq
    simp_rw [hconst] at hlim
    exact (tendsto_const_nhds_iff.mp hlim).symm
  · exact hzero tx ω hω

private theorem mlrt_inj_full_dir_all {n m : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n m f)
    (hzero : ∀ (tx : Spacetime n) (ω : SpaceVec n), mlrt c m m f tx ω = 0)
    (tx : Spacetime n) : f tx = 0 := by
  induction m generalizing tx with
  | zero =>
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Spacetime n) ℂ ![]
    let ω₀ : SpaceVec n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have hsc : scalarTensor0 (L ∘ f) = f := by
      ext y v; rw [scalarTensor0_apply]; exact congrArg (f y) (Subsingleton.elim _ _)
    have htx0 := scalar_mlrt_partial_sphere_inj hn hc zero_lt_one (by simp [ω₀] : ‖ω₀‖ = 1)
      (L.continuous.comp hf.contDiff.continuous) (hf.hasCompactSupport.comp_left L.map_zero)
      (fun y ω _ ↦ by rw [hsc]; exact hzero y ω) tx
    ext v; rw [Subsingleton.elim v ![]]; simpa [L] using htx0
  | succ m ih =>
    have hlower : ∀ k ≤ m + 1, ∀ (y : Spacetime n) (ω : SpaceVec n), mlrt c (m + 1) k f y ω = 0 :=
      fun k hk y ω ↦ mlrt_eq_zero_of_top_moment_eq_zero hc (m + 1) hf ω (fun z ↦ hzero z ω) k hk y
    have hslice_succ : ∀ (p : Fin n) (y : Spacetime n), tensorSlice (f y) (Fin.succ p) = 0 :=
      fun p ↦ ih (hf.tensorSlice (Fin.succ p)) fun y ω ↦ by
        have hred := mlrt_rank_reducer hc m hf p y ω
        rw [show (fun ω' : SpaceVec n ↦ mlrt c (m + 1) m f y ω') = 0 from funext fun ω' ↦
            hlower m (by omega) y ω', show (fun z : Spacetime n ↦
              mlrt c (m + 1) (m + 1) f z ω) = 0 from funext fun z ↦ hzero z ω] at hred
        simp only [fderiv_zero, Pi.zero_apply, zero_apply, sub_self] at hred
        exact (mul_eq_zero.mp hred).resolve_left (by norm_cast)
    have hslice_zero : ∀ y : Spacetime n, tensorSlice (f y) 0 = 0 :=
      ih (hf.tensorSlice 0) fun y ω ↦ by
        have hlin := mlrt_succ_eq_linear_slices hc m hf y ω
        have hsum0 : ∑ j : Fin n, (ω j : ℂ) *
            mlrt c m m (fun z ↦ tensorSlice (f z) (Fin.succ j)) y ω = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [mlrt_apply, hslice_succ j]
        rw [hlower m (by omega) y ω, hsum0, add_zero] at hlin
        exact (mul_eq_zero.mp hlin.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')
    refine tensorComp_ext (funext fun idx ↦ ?_)
    have hsnoc : Fin.snoc (Fin.init idx) (idx (Fin.last m)) = idx :=
      funext (Fin.lastCases (Fin.snoc_last _ _) (fun i ↦ Fin.snoc_castSucc _ _ i))
    have hlast : tensorSlice (f tx) (idx (Fin.last m)) = 0 :=
      Fin.cases (motive := fun i ↦ tensorSlice (f tx) i = 0)
        (hslice_zero tx) (fun p ↦ hslice_succ p tx) (idx (Fin.last m))
    rw [tensorComp_zero, Pi.zero_apply, tensorComp_apply,
      show (fun j : Fin (m + 1) ↦ EuclideanSpace.single (idx j) (1 : ℝ)) =
        Fin.snoc (fun j : Fin m ↦ EuclideanSpace.single (Fin.init idx j) (1 : ℝ))
          (EuclideanSpace.single (idx (Fin.last m)) (1 : ℝ)) from by rw [snoc_single_eq, hsnoc],
      ← tensorSlice_apply, hlast, zero_apply]

/-- Full-direction injectivity of the Momentum Light Ray Transform
(`Theorem \ref{thm:whole_inj_MLRT2}`): if `2 ≤ n`, `0 < c`, `f` is a smooth compactly supported
symmetric `m`-tensor field on `Spacetime n`, and `mlrt c m m f tx ω = 0` for all `tx` and
`ω ≠ 0`, then `f tx = 0` for all `tx`. -/
theorem mlrt_inj_full_dir {n m : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n m f)
    (hzero : ∀ (tx : Spacetime n) (ω : SpaceVec n), ω ≠ 0 → mlrt c m m f tx ω = 0)
    (tx : Spacetime n) : f tx = 0 :=
  mlrt_inj_full_dir_all hn hc hf (mlrt_eq_zero_of_ne_zero (by omega) hc hf hzero) tx

end FullDirectionInjectivity

section FullSphereKernel

private noncomputable def timeMomentTensor {n m : ℕ} (r : ℕ)
    (A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ) (x : SpaceVec n) :
    (Spacetime n) [×m]→L[ℝ] ℂ :=
  ∫ t : ℝ, (t : ℂ) ^ r • A (lightDir t x)

private lemma abs_gt_notMem_Icc {S s : ℝ} (hs : s ∉ Icc (-S) S) : S < |s| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with h | h <;> [exact lt_abs.mpr (Or.inr (by linarith)); exact lt_abs.mpr (Or.inl h)]

private lemma exists_time_and_space_cutoff {n m : ℕ}
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A) :
    ∃ R ≥ 0, (∀ (x : SpaceVec n) (t : ℝ), R < |t| → A (lightDir t x) = 0) ∧
      (∀ (x : SpaceVec n) (t : ℝ), R < ‖x‖ → A (lightDir t x) = 0) := by
  obtain ⟨R₀, hR₀⟩ := hA.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Spacetime n)
  refine ⟨max R₀ 0, le_max_right _ _, fun x t ht ↦ ?_, fun x t hx ↦ ?_⟩ <;>
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_ <;>
    have hb := hR₀ hm <;> rw [Metric.mem_closedBall, dist_zero_right] at hb
  · have hsq : |t| ^ 2 ≤ ‖lightDir t x‖ ^ 2 := by
      rw [norm_sq_lightDir, sq_abs]; linarith [sq_nonneg ‖x‖]
    nlinarith [abs_nonneg t, norm_nonneg (lightDir t x), le_max_left R₀ 0]
  · have hsq : ‖x‖ ^ 2 ≤ ‖lightDir t x‖ ^ 2 := by rw [norm_sq_lightDir]; linarith [sq_nonneg t]
    nlinarith [norm_nonneg x, norm_nonneg (lightDir t x), le_max_left R₀ 0]

private lemma lightDir_time_space_eq {n : ℕ} (t : ℝ) (x : SpaceVec n) :
    lightDir t x = t • EuclideanSpace.single 0 (1 : ℝ) + lightDirLinearCLM n x := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma continuous_lightDir_line {n : ℕ} (x : SpaceVec n) :
    Continuous (fun t : ℝ ↦ lightDir t x) := by
  simp_rw [lightDir_time_space_eq]
  exact (continuous_id.smul continuous_const).add continuous_const

private lemma contDiff_timeMomentTensor {n m : ℕ} (r : ℕ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A) : ContDiff ℝ (⊤ : ℕ∞) (timeMomentTensor r A) := by
  obtain ⟨R, _, hvan, _⟩ := exists_time_and_space_cutoff hA
  let F : SpaceVec n → ℝ → (Spacetime n) [×m]→L[ℝ] ℂ :=
    fun x t ↦ (t : ℂ) ^ r • A (lightDir t x)
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : SpaceVec n × ℝ ↦ lightDir p.2 p.1) := by
    simp_rw [lightDir_time_space_eq]
    exact (contDiff_snd.smul contDiff_const).add
      ((lightDirLinearCLM n).contDiff.comp contDiff_fst)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow r).smul (hA.contDiff.comp harg)
  have hparam := hF.contDiffOn.parametric_integral isOpen_univ (k := Icc (-R) R) (s₀ := Icc (-R) R)
    isCompact_Icc Subset.rfl (measure_Icc_lt_top (μ := volume)).ne
  rw [show timeMomentTensor r A = fun x : SpaceVec n ↦ ∫ t in Icc (-R) R, F x t from by
    ext x v; rw [timeMomentTensor, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht; simp [hvan x t (abs_gt_notMem_Icc ht)]]
  exact contDiffOn_univ.mp hparam

private lemma hasCompactSupport_timeMomentTensor {n m : ℕ} (r : ℕ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A) : HasCompactSupport (timeMomentTensor r A) := by
  obtain ⟨R, _, _, hvan⟩ := exists_time_and_space_cutoff hA
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpaceVec n) R)
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; rw [not_le] at hlt; exact hx (by simp [timeMomentTensor, hvan x _ hlt])

private lemma integrable_timeMoment_integrand {n m : ℕ} (r : ℕ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A) (x : SpaceVec n) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ r • A (lightDir t x)) volume := by
  obtain ⟨R, _, hvan, _⟩ := exists_time_and_space_cutoff hA
  refine ((Complex.continuous_ofReal.pow r).smul
    (hA.contDiff.continuous.comp (continuous_lightDir_line x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun t ht ↦ by_contra fun hnot ↦ ht (by simp [hvan x t (abs_gt_notMem_Icc hnot)]))

private lemma timeMomentTensor_mem_symmetricTensorSpace {n m : ℕ} (r : ℕ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A) (x : SpaceVec n) :
    timeMomentTensor r A x ∈ SymmetricTensorSpace (Spacetime n) m := by
  rw [mem_symmetricTensorSpace_iff]; intro σ v
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
  have hint := integrable_timeMoment_integrand r hA x
  change L (v ∘ σ) (timeMomentTensor r A x) = L v (timeMomentTensor r A x)
  rw [timeMomentTensor, ← (L (v ∘ σ)).integral_comp_comm hint, ← (L v).integral_comp_comm hint]
  congr 1 with t
  simp only [L, ContinuousMultilinearMap.apply_apply, smul_apply,
    (mem_symmetricTensorSpace_iff.mp (hA.sym (lightDir t x))) σ v]

private lemma JOpSub_timeMomentTensor {n m : ℕ} (c : ℝ) (hm : 2 ≤ m) (r : ℕ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hA : IsSmoothCompactSymTensor n m A)
    (hJA : ∀ tx : Spacetime n, JOpSub n c hm (A tx) = 0) (x : SpaceVec n) :
    JOpSub n c hm (timeMomentTensor r A x) = 0 := by
  let L := (JOpSubCLM n c hm).restrictScalars ℝ
  rw [← JOpSubCLM_apply]; change L (timeMomentTensor r A x) = 0
  rw [timeMomentTensor, ← L.integral_comp_comm (integrable_timeMoment_integrand r hA x),
    show (fun t : ℝ ↦ L ((t : ℂ) ^ r • A (lightDir t x))) = fun _ ↦ 0 from funext fun t ↦ by
      simp [L, (JOpSubCLM n c hm).map_smul, JOpSubCLM_apply, hJA _], integral_zero]

private noncomputable def symProdDeltaPowCLM (n : ℕ) :
    ∀ (q m : ℕ), ((SpaceVec n) [×m]→L[ℝ] ℂ) →L[ℂ] ((SpaceVec n) [×(m + 2 * q)]→L[ℝ] ℂ)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | q + 1, m => (symProdCLM (m + 2 * q) (euclideanDelta n)).comp (symProdDeltaPowCLM n q m)

private lemma symProdDeltaPowCLM_apply (n : ℕ) :
    ∀ (q m : ℕ) (u : (SpaceVec n) [×m]→L[ℝ] ℂ), symProdDeltaPowCLM n q m u = symProdDeltaPow n q u
  | 0, _, _ => by simp [symProdDeltaPowCLM]
  | q + 1, m, u => by
    rw [symProdDeltaPowCLM, ContinuousLinearMap.comp_apply, symProdCLM_apply,
      symProdDeltaPowCLM_apply n q m u, symProdDeltaPow_succ, symProdDelta_def]

private lemma lightDir_add_smul {n : ℕ} (t s c : ℝ) (x ω : SpaceVec n) :
    lightDir t x + s • lightDir c ω = lightDir (t + s * c) (x + s • ω) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [smul_eq_mul]

private lemma spatialMRT_neg_dir {n l k : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×l]→L[ℝ] ℂ} (x w : SpaceVec n) :
    spatialMRT l k g x (-w) = (-1 : ℂ) ^ (k + l) * spatialMRT l k g x w := by
  rw [spatialMRT_apply, spatialMRT_apply]
  have hneg : (fun s : ℝ ↦ (s : ℂ) ^ k * g (x + s • (-w)) (fun _ ↦ -w)) = fun s : ℝ ↦
      (-1 : ℂ) ^ (k + l) * (((-s : ℝ) : ℂ) ^ k * g (x + (-s) • w) (fun _ ↦ w)) := by
    ext s
    have hsmul : g (x + s • (-w)) (fun _ ↦ -w) = (-1 : ℂ) ^ l * g (x + (-s) • w) (fun _ ↦ w) := by
      rw [smul_neg, ← neg_smul, show (fun _ : Fin l ↦ -w) = fun _ ↦ (-1 : ℝ) • w from by
          ext; simp, (g _).map_smul_univ, Finset.prod_const, Finset.card_fin, Complex.real_smul]
      norm_cast
    rw [hsmul, show (s : ℂ) ^ k = (-1 : ℂ) ^ k * ((-s : ℝ) : ℂ) ^ k from by
      rw [← mul_pow]; simp, pow_add]; ring
  rw [hneg, integral_const_mul,
    integral_neg_eq_self (fun a : ℝ ↦ (a : ℂ) ^ k * g (x + a • w) (fun _ ↦ w))]

private lemma one_add_neg_one_pow (e : ℕ) :
    (1 : ℂ) + (-1 : ℂ) ^ e = if e % 2 = 0 then 2 else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h; rw [pow_mul, neg_one_sq, one_pow]; norm_num
  · rw [show e = 2 * (e / 2) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
      one_mul]; norm_num

private lemma timeMoment_orth_vanish {n m : ℕ} {c : ℝ}
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hA : IsSmoothCompactSymTensor n m A)
    (hmk : ∀ k ≤ m, ∀ (tx : Spacetime n) (ω : Metric.sphere (0 : SpaceVec n) 1),
      mlrt c m k A tx ω.1 = 0)
    (r : ℕ) (ih : ∀ q < r, ∀ y : SpaceVec n, timeMomentTensor q A y = 0)
    {k : ℕ} (hk : k ≤ m) (x : SpaceVec n) (ω : Metric.sphere (0 : SpaceVec n) 1) :
    ∫ s : ℝ, (s : ℂ) ^ k * timeMomentTensor r A (x + s • ω.1) (fun _ ↦ lightDir c ω.1) = 0 := by
  obtain ⟨R, _, hvanT, hvanX⟩ := exists_time_and_space_cutoff hA
  let B := timeMomentTensor r A
  let Φ : ℝ → ℝ → ℂ := fun t s ↦ (t : ℂ) ^ r *
    ((s : ℂ) ^ k * A (lightDir (t + s * c) (x + s • ω.1)) (fun _ ↦ lightDir c ω.1))
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    have harg : Continuous (fun p : ℝ × ℝ ↦ lightDir (p.1 + p.2 * c) (x + p.2 • ω.1)) := by
      simp_rw [lightDir_time_space_eq]
      exact ((continuous_fst.add (continuous_snd.mul continuous_const)).smul continuous_const).add
        ((lightDirLinearCLM n).continuous.comp
          (continuous_const.add (continuous_snd.smul continuous_const)))
    have hA_cont := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
      (fun _ ↦ lightDir c ω.1)).continuous.comp (hA.contDiff.continuous.comp harg)
    exact ((Complex.continuous_ofReal.comp continuous_fst).pow r).mul
      (((Complex.continuous_ofReal.comp continuous_snd).pow k).mul hA_cont)
  let S := R + ‖x‖ + 1; let T := R + |c| * S + 1
  have hΦ_int : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := -S) (b := S))) ?_)
    rintro ⟨t, s⟩ hts; rw [Function.mem_support] at hts; by_contra hnot
    rw [mem_prod, not_and_or] at hnot
    have hA0 : A (lightDir (t + s * c) (x + s • ω.1)) = 0 := by
      by_cases hs_gt : S < |s|
      · have h1 : |s| = ‖s • ω.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, show ‖ω.1‖ = 1 by simp, mul_one]
        have h2 : ‖s • ω.1‖ ≤ ‖x + s • ω.1‖ + ‖x‖ := by simpa using norm_sub_le (x + s • ω.1) x
        exact hvanX (x + s • ω.1) (t + s * c) (by linarith)
      · rw [not_lt] at hs_gt
        have ht_gt := abs_gt_notMem_Icc (hnot.elim id fun h ↦ absurd (abs_gt_notMem_Icc h)
          (not_lt.mpr hs_gt))
        have hsc : |s * c| ≤ |c| * S := by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hs_gt (abs_nonneg c)
        have htri : |t| ≤ |t + s * c| + |s * c| := by
          simpa [add_sub_cancel_right] using abs_sub (t + s * c) (s * c)
        exact hvanT (x + s • ω.1) (t + s * c) (by linarith)
    simp [Φ, hA0] at hts
  have hfub : (∫ t : ℝ, (t : ℂ) ^ r * mlrt c m k A (lightDir t x) ω.1) =
      ∫ s : ℝ, (s : ℂ) ^ k * ∫ t : ℝ,
        (t : ℂ) ^ r * A (lightDir (t + s * c) (x + s • ω.1)) (fun _ ↦ lightDir c ω.1) := by
    rw [show (fun t : ℝ ↦ (t : ℂ) ^ r * mlrt c m k A (lightDir t x) ω.1) = fun t ↦ ∫ s : ℝ, Φ t s
        from funext fun t ↦ by
          rw [mlrt_apply, ← integral_const_mul]; congr 1 with s
          dsimp only [Φ]; rw [lightDir_add_smul],
      integral_integral_swap hΦ_int]
    congr 1 with s; dsimp only [Φ]; rw [← integral_const_mul]; congr 1 with t; ring
  have hinner : ∀ s : ℝ, (∫ t : ℝ,
      (t : ℂ) ^ r * A (lightDir (t + s * c) (x + s • ω.1)) (fun _ ↦ lightDir c ω.1)) =
      B (x + s • ω.1) (fun _ ↦ lightDir c ω.1) := fun s ↦ by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
      (fun _ ↦ lightDir c ω.1)
    have hshift := integral_add_right_eq_self (μ := volume) (fun t : ℝ ↦ ((t - s * c : ℝ) : ℂ) ^ r
      * A (lightDir t (x + s • ω.1)) (fun _ ↦ lightDir c ω.1)) (s * c)
    simp only [add_sub_cancel_right] at hshift; rw [hshift]
    have hbin : (fun u : ℝ ↦ ((u - s * c : ℝ) : ℂ) ^ r *
        A (lightDir u (x + s • ω.1)) (fun _ ↦ lightDir c ω.1)) =
        fun u : ℝ ↦ ∑ j ∈ Finset.range (r + 1),
          (((-(s * c : ℂ)) ^ (r - j) * (Nat.choose r j : ℂ)) *
            ((u : ℂ) ^ j * A (lightDir u (x + s • ω.1)) (fun _ ↦ lightDir c ω.1))) := by
      ext u; rw [Complex.ofReal_sub, Complex.ofReal_mul, sub_eq_add_neg, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hbin, integral_finsetSum _ fun j _ ↦ by
      simpa [L, smul_apply] using (L.integrable_comp (integrable_timeMoment_integrand j hA
        (x + s • ω.1))).const_mul _]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        (∫ u : ℝ, ((-(s * c : ℂ)) ^ (r - j) * (Nat.choose r j : ℂ)) *
          ((u : ℂ) ^ j * A (lightDir u (x + s • ω.1)) (fun _ ↦ lightDir c ω.1))) =
        if j = r then B (x + s • ω.1) (fun _ ↦ lightDir c ω.1) else 0 := fun j hj ↦ by
      rw [integral_const_mul]
      have htm : (∫ u : ℝ, (u : ℂ) ^ j *
          A (lightDir u (x + s • ω.1)) (fun _ ↦ lightDir c ω.1)) =
          timeMomentTensor j A (x + s • ω.1) (fun _ ↦ lightDir c ω.1) := by
        change _ = L (timeMomentTensor j A (x + s • ω.1))
        rw [timeMomentTensor, ← L.integral_comp_comm (integrable_timeMoment_integrand j hA _)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [L, smul_apply])
      rw [htm, Finset.mem_range] at *
      split_ifs with hjr
      · subst hjr; simp [B]
      · rw [ih j (by omega) (x + s • ω.1), zero_apply, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h]
  simp_rw [hinner] at hfub
  exact hfub.symm.trans (by simp_rw [hmk k hk _ ω, mul_zero, integral_zero])

private lemma timeMoment_parity_sum_eq_zero {n m r : ℕ} (hn : 2 ≤ n) (c : ℝ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hA : IsSmoothCompactSymTensor n m A)
    (hmk : ∀ k ≤ m, ∀ (tx : Spacetime n) (ω : Metric.sphere (0 : SpaceVec n) 1),
      mlrt c m k A tx ω.1 = 0)
    (ih : ∀ q < r, ∀ y : SpaceVec n, timeMomentTensor q A y = 0)
    {d : ℕ} (hd1 : d ≤ 1) (hdm : d ≤ m) (y : SpaceVec n) :
    (∑ j : Fin ((m - d) / 2 + 1),
      (((Nat.choose m ((m - d) - 2 * j.1) : ℝ) * c ^ (2 * j.1 + d) : ℝ) : ℂ) •
        (symProdDeltaPow n j.1 (spacetimeToSpatialSlice ((m - d) - 2 * j.1) (by omega)
          (timeMomentTensor r A y))).domDomCongr
          (finCongr (by omega : (m - d) - 2 * j.1 + 2 * j.1 = m - d))) = 0 := by
  let B := timeMomentTensor r A
  have hB_cd := contDiff_timeMomentTensor r hA
  have hB_cpt := hasCompactSupport_timeMomentTensor r hA
  have hB_sym := timeMomentTensor_mem_symmetricTensorSpace r hA
  let g : (l : ℕ) → l ≤ m → SpaceVec n → (SpaceVec n) [×l]→L[ℝ] ℂ :=
    fun l hl z ↦ spacetimeToSpatialSlice l hl (B z)
  have hg_sp : ∀ (l : ℕ) (hl : l ≤ m), IsSmoothCompactSpatialTensor n l (g l hl) := fun l hl ↦ by
    rw [show g l hl = fun z ↦ spacetimeToSpatialSliceCLM n m l hl (B z) from by ext z v; simp [g]]
    exact ⟨((spacetimeToSpatialSliceCLM n m l hl).restrictScalars ℝ).contDiff.comp hB_cd,
      hB_cpt.comp_left (spacetimeToSpatialSliceCLM n m l hl).map_zero, fun z ↦ by
        rw [spacetimeToSpatialSliceCLM_apply]
        exact spacetimeToSpatialSlice_mem_symmetricTensorSpace hl (hB_sym z)⟩
  let a : Fin ((m - d) / 2 + 1) → ℝ :=
    fun j ↦ (Nat.choose m ((m - d) - 2 * j.1) : ℝ) * c ^ (2 * j.1 + d)
  let L : ((Spacetime n) [×m]→L[ℝ] ℂ) →L[ℂ] ((SpaceVec n) [×(m - d)]→L[ℝ] ℂ) :=
    ∑ j : Fin ((m - d) / 2 + 1), (a j : ℂ) •
      ((domDomCongrCLM (finCongr (by omega : (m - d) - 2 * j.1 + 2 * j.1 = m - d))).comp
        ((symProdDeltaPowCLM n j.1 ((m - d) - 2 * j.1)).comp
          (spacetimeToSpatialSliceCLM n m ((m - d) - 2 * j.1) (by omega))))
  let G : SpaceVec n → (SpaceVec n) [×(m - d)]→L[ℝ] ℂ := fun z ↦ L (B z)
  have hG_sp : IsSmoothCompactSpatialTensor n (m - d) G :=
    ⟨(L.restrictScalars ℝ).contDiff.comp hB_cd, hB_cpt.comp_left L.map_zero, fun z ↦ by
      dsimp only [G, L]; rw [sum_apply]
      refine Submodule.sum_mem _ fun j _ ↦ by
        rw [smul_apply]; refine Submodule.smul_mem _ _ ?_
        simp only [ContinuousLinearMap.comp_apply, spacetimeToSpatialSliceCLM_apply,
          symProdDeltaPowCLM_apply, domDomCongrCLM_apply]
        exact domDomCongr_mem_symmetricTensorSpace _ (symProdDeltaPow_mem_symmetricTensorSpace n
          j.1 (spacetimeToSpatialSlice_mem_symmetricTensorSpace (by omega) (hB_sym z)))⟩
  have hG_eval : ∀ (z w : SpaceVec n), ‖w‖ = 1 →
      G z (fun _ ↦ w) = ∑ j : Fin ((m - d) / 2 + 1), (a j : ℂ) *
        g ((m - d) - 2 * j.1) (by omega) z (fun _ ↦ w) := fun z w hw ↦ by
    simp only [G, L, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      spacetimeToSpatialSliceCLM_apply, symProdDeltaPowCLM_apply, domDomCongrCLM_apply,
      smul_eq_mul, ContinuousMultilinearMap.domDomCongr_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg ((a j : ℂ) * ·)
      (symProdDeltaPow_apply_of_norm_one j.1 (g ((m - d) - 2 * j.1) (by omega) z) hw)
  have hG0 : ∀ z : SpaceVec n, G z = 0 := by
    refine spatialMRT_inj_sphere hn hG_sp fun x w hw ↦ ?_
    have hw_norm : ‖w‖ = 1 := by simpa using hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
    have hneg_w : -w ∈ Metric.sphere (0 : SpaceVec n) 1 := by simp [hw_norm]
    let k := m - d
    let Φ : SpaceVec n → ℂ :=
      fun u ↦ ∫ s : ℝ, (s : ℂ) ^ k * B (x + s • u) (fun _ ↦ lightDir c u)
    let Ψ : SpaceVec n → Fin (m + 1) → ℂ := fun u l ↦ (Nat.choose m l.1 : ℂ) *
      (c : ℂ) ^ (m - l.1) * spatialMRT l.1 k (g l.1 (Nat.le_of_lt_succ l.isLt)) x u
    have hΦ_exp : ∀ u : SpaceVec n, u ≠ 0 → Φ u = ∑ l : Fin (m + 1), Ψ u l := fun u hu ↦ by
      have hpt : (fun s : ℝ ↦ (s : ℂ) ^ k * B (x + s • u) (fun _ ↦ lightDir c u)) =
          fun s : ℝ ↦ ∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℂ) * (c : ℂ) ^ (m - l.1)) *
            ((s : ℂ) ^ k * g l.1 (Nat.le_of_lt_succ l.isLt) (x + s • u) (fun _ ↦ u)) := by
        ext s; rw [apply_lightDir_eq_sum_spacetimeToSpatialSlice (hB_sym _) c u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp only [g]; ring
      dsimp only [Φ]
      rw [hpt, integral_finsetSum _ fun l _ ↦
        (integrable_spatialMRT_integrand k (hg_sp l.1 (Nat.le_of_lt_succ l.isLt)) x hu).const_mul _]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, ← spatialMRT_apply]
    have hcomb : Φ w + (-1 : ℂ) ^ (d + k + m) * Φ (-w) = 0 := by
      dsimp only [Φ]
      rw [timeMoment_orth_vanish hA hmk r ih (by omega : k ≤ m) x ⟨w, hw⟩,
        timeMoment_orth_vanish hA hmk r ih (by omega : k ≤ m) x ⟨-w, hneg_w⟩, mul_zero, add_zero]
    rw [hΦ_exp w hw_ne, hΦ_exp (-w) (neg_ne_zero.mpr hw_ne), Finset.mul_sum,
      ← Finset.sum_add_distrib] at hcomb
    have hl_term : ∀ l : Fin (m + 1), Ψ w l + (-1 : ℂ) ^ (d + k + m) * Ψ (-w) l =
        if (m - l.1 + d) % 2 = 0 then 2 * Ψ w l else 0 := fun l ↦ by
      dsimp only [Ψ]; rw [spatialMRT_neg_dir]
      have hpow : (-1 : ℂ) ^ (d + k + m) * (-1 : ℂ) ^ (k + l.1) = (-1 : ℂ) ^ (m - l.1 + d) := by
        rw [← pow_add, show d + k + m + (k + l.1) = 2 * (k + l.1) + (m - l.1 + d) by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [show (Nat.choose m l.1 : ℂ) * (c : ℂ) ^ (m - l.1) *
            ((-1 : ℂ) ^ (k + l.1) * spatialMRT l.1 k (g l.1 _) x w) =
          (-1 : ℂ) ^ (k + l.1) * Ψ w l from by dsimp only [Ψ]; ring,
        ← mul_assoc, hpow, show Ψ w l + (-1 : ℂ) ^ (m - l.1 + d) * Ψ w l =
          (1 + (-1 : ℂ) ^ (m - l.1 + d)) * Ψ w l from by ring, one_add_neg_one_pow]
      dsimp only [Ψ]; split_ifs <;> ring
    have hmrt_G : spatialMRT k k G x w = ∑ j : Fin ((m - d) / 2 + 1), (a j : ℂ) *
        spatialMRT ((m - d) - 2 * j.1) k (g ((m - d) - 2 * j.1) (by omega)) x w := by
      have hpt : (fun s : ℝ ↦ (s : ℂ) ^ k * G (x + s • w) (fun _ ↦ w)) =
          fun s : ℝ ↦ ∑ j : Fin ((m - d) / 2 + 1), (a j : ℂ) *
            ((s : ℂ) ^ k * g ((m - d) - 2 * j.1) (by omega) (x + s • w) (fun _ ↦ w)) := by
        ext s; rw [hG_eval _ w hw_norm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [spatialMRT_apply, hpt, integral_finsetSum _ fun j _ ↦
        (integrable_spatialMRT_integrand k (hg_sp _ _) x hw_ne).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, spatialMRT_apply]
    have hsum_eq : (∑ l : Fin (m + 1), if (m - l.1 + d) % 2 = 0 then 2 * Ψ w l else 0) =
        2 * spatialMRT k k G x w := by
      rw [← Finset.sum_filter, ← Finset.mul_sum, hmrt_G]
      refine congrArg (2 * ·) (Finset.sum_bij
        (fun j _ ↦ (⟨(m - d) - 2 * j.1, by omega⟩ : Fin (m + 1))) (fun j _ ↦ by simp; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun l hl ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          exact ⟨⟨((m - d) - l.1) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ ↦ by dsimp only [Ψ, a]; push_cast; rw [show m - ((m - d) - 2 * j.1) =
          2 * j.1 + d by omega])).symm
    simp_rw [hl_term, hsum_eq] at hcomb
    exact (mul_eq_zero.mp hcomb).resolve_left (by norm_num)
  simpa only [G, L, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    spacetimeToSpatialSliceCLM_apply, symProdDeltaPowCLM_apply, domDomCongrCLM_apply] using hG0 y

private lemma eq_zero_of_mlrtSphere_eq_zero_of_JOp_eq_zero {n m : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 < c) {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A)
    (hJA : ∀ hm : 2 ≤ m, ∀ tx : Spacetime n, JOpSub n c hm (A tx) = 0)
    (hzero : ∀ (tx : Spacetime n) (ω : Metric.sphere (0 : SpaceVec n) 1),
      mlrtSphere c m m A tx ω = 0)
    (tx : Spacetime n) : A tx = 0 := by
  have hmk : ∀ k ≤ m, ∀ (y : Spacetime n) (ω : Metric.sphere (0 : SpaceVec n) 1),
      mlrt c m k A y ω.1 = 0 := fun k hk y ω ↦ mlrt_eq_zero_of_top_moment_eq_zero hc m hA ω.1
    (fun z ↦ by simpa [mlrtSphere_apply] using hzero z ω) k hk y
  have htm0 : ∀ (r : ℕ) (y : SpaceVec n), timeMomentTensor r A y = 0 := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
      let B := timeMomentTensor r A
      have hB_sym := timeMomentTensor_mem_symmetricTensorSpace r hA
      intro y; refine eq_zero_of_forall_spacetimeToSpatialSlice_eq_zero (hB_sym y) fun l hl ↦ ?_
      have hsum_d := fun (d : ℕ) (hd1 : d ≤ 1) (hdm : d ≤ m) ↦
        timeMoment_parity_sum_eq_zero hn c hA hmk ih hd1 hdm y
      by_cases hm2 : 2 ≤ m
      · have hJB := JOpSub_timeMomentTensor c hm2 r hA (hJA hm2) y
        let aD : ℕ → ℕ → ℝ := fun d j ↦ (Nat.choose m ((m - d) - 2 * j) : ℝ) * c ^ (2 * j + d)
        have ha_pos : ∀ (d : ℕ) (hdm : d ≤ m) (j : Fin ((m - d) / 2 + 1)), 0 < aD d j.1 :=
          fun d hdm j ↦ mul_pos (by exact_mod_cast Nat.choose_pos (by omega)) (pow_pos hc _)
        have hkill := fun (d : ℕ) (hd1 : d ≤ 1) (hdm : d ≤ m) ↦
          spacetimeToSpatialSlice_eq_zero_of_sum_symProdDeltaPow_eq_zero hm2 (by omega : m - d ≤ m)
            hc.ne' (hB_sym y) hJB (fun j ↦ aD d j.1) (fun j ↦ (ha_pos d hdm j).le)
            (hsum_d d hd1 hdm)
        by_cases hmod : (m - l) % 2 = 0
        · let j : Fin ((m - 0) / 2 + 1) := ⟨(m - l) / 2, by omega⟩
          have hle : l = (m - 0) - 2 * j.1 := by dsimp only [j]; omega
          rw [← spacetimeToSpatialSlice_domDomCongr (by omega) hl hle (B y),
            hkill 0 (by omega) (by omega) j (ha_pos 0 (by omega) j), ← domDomCongrCLM_apply,
            map_zero]
        · let j : Fin ((m - 1) / 2 + 1) := ⟨((m - 1) - l) / 2, by omega⟩
          have hle : l = (m - 1) - 2 * j.1 := by dsimp only [j]; omega
          rw [← spacetimeToSpatialSlice_domDomCongr (by omega) hl hle (B y),
            hkill 1 le_rfl (by omega) j (ha_pos 1 (by omega) j), ← domDomCongrCLM_apply, map_zero]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : m ≤ 1) with rfl | rfl
        · obtain rfl : l = 0 := by omega
          ext v; simpa [ContinuousMultilinearMap.domDomCongr_apply] using
            congrArg (fun T : SpaceVec n [×0]→L[ℝ] ℂ ↦ T v) (hsum_d 0 (by omega) le_rfl)
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
          · ext v; have hv := congrArg (fun T : SpaceVec n [×0]→L[ℝ] ℂ ↦ T v)
              (hsum_d 1 le_rfl le_rfl)
            simp [ContinuousMultilinearMap.domDomCongr_apply] at hv
            simpa [B] using hv.resolve_left hc.ne'
          · ext v; simpa [ContinuousMultilinearMap.domDomCongr_apply] using
              congrArg (fun T : SpaceVec n [×1]→L[ℝ] ℂ ↦ T v) (hsum_d 0 (by omega) (by omega))
  let x := spatialPart tx; let h : ℝ → (Spacetime n) [×m]→L[ℝ] ℂ := fun t ↦ A (lightDir t x)
  obtain ⟨R, _, hvanT, _⟩ := exists_time_and_space_cutoff hA
  have hh_cont : Continuous h := hA.contDiff.continuous.comp (continuous_lightDir_line x)
  have hh_cpt : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht ↦
      by_contra fun hnot ↦ ht (by simp [h, hvanT x t (abs_gt_notMem_Icc hnot)])
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_cpt
  have hjet : ∀ k : ℕ, iteratedDeriv k (unnormFourier h) 0 = 0 := fun k ↦ by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_unnormFourier hh_int hh_cpt k 0 (fun _ ↦ 1),
      show (fun t : ℝ ↦ ((-Complex.I) ^ k * ∏ _ : Fin k, (⟪t, (1 : ℝ)⟫_ℝ : ℂ)) •
          Complex.exp (-Complex.I * (⟪t, (0 : ℝ)⟫_ℝ : ℂ)) • h t) =
        fun t : ℝ ↦ (-Complex.I) ^ k • ((t : ℂ) ^ k • A (lightDir t x)) from
        funext fun t ↦ by simp [h, Finset.prod_const, smul_smul],
      integral_smul, show (∫ t : ℝ, (t : ℂ) ^ k • A (lightDir t x)) =
        timeMomentTensor k A x from rfl, htm0 k x, smul_zero]
  rw [spacetime_eq_lightDir tx]
  exact eq_zero_of_continuous_of_unnormFourier_eq_zero hh_cont hh_int
    (unnormFourier_real_eq_zero_of_iteratedDeriv_zero_eq_zero hh_int
      (Filter.Eventually.of_forall fun t ht ↦ hvanT x t (abs_gt_notMem_Icc ht)) hjet) (tx 0)

/-- Exact kernel characterization of the spherical Momentum Light Ray Transform
(`Theorem \ref{thm_fullsph}`): for `2 ≤ n`, `0 < c`, and `IsSmoothCompactSymTensor n m f`,
`mlrtSphere c m m f` vanishes identically on `Spacetime n × Metric.sphere 0 1` iff `f = 0` when
`m < 2`, and iff `f = symProdSub hm (minkowskiTensor n (1 / c)) u` for some smooth compactly
supported symmetric `(m - 2)`-tensor field `u` when `2 ≤ m`. -/
theorem mlrtSphere_ker {n m : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n m f) :
    (∀ (tx : Spacetime n) (ω : Metric.sphere (0 : SpaceVec n) 1), mlrtSphere c m m f tx ω = 0) ↔
      (m < 2 → ∀ tx : Spacetime n, f tx = 0) ∧
        (∀ hm : 2 ≤ m, ∃ u : Spacetime n → (Spacetime n) [×(m - 2)]→L[ℝ] ℂ,
          IsSmoothCompactSymTensor n (m - 2) u ∧
            ∀ tx : Spacetime n, f tx = symProdSub hm (minkowskiTensor n (1 / c)) (u tx)) := by
  constructor
  · intro hzero
    by_cases hm : 2 ≤ m
    · obtain ⟨A, u, hA, hu, hf_dec, hJA, _⟩ := hf.decompose hm hc.ne'
      have hA0 : ∀ (tx : Spacetime n) (ω : Metric.sphere (0 : SpaceVec n) 1),
          mlrtSphere c m m A tx ω = 0 := fun tx ω ↦ by
        have hpt : ∀ y, f y (fun _ ↦ lightDir c ω.1) = A y (fun _ ↦ lightDir c ω.1) := fun y ↦ by
          rw [hf_dec y, add_apply, symProdSub_apply, symProd_apply]
          simp only [Function.comp_apply, minkowskiTensor_inv_lightDir_eq_zero hc.ne' ω.2,
            mul_zero, Finset.sum_const_zero, add_zero]
        simpa [mlrtSphere_apply, mlrt_apply, hpt] using hzero tx ω
      have hA_eq0 := eq_zero_of_mlrtSphere_eq_zero_of_JOp_eq_zero hn hc hA (fun _ ↦ hJA) hA0
      exact ⟨fun hm' ↦ by omega, fun _ ↦ ⟨u, hu, fun tx ↦ by simpa [hA_eq0 tx] using hf_dec tx⟩⟩
    · exact ⟨fun _ ↦ eq_zero_of_mlrtSphere_eq_zero_of_JOp_eq_zero hn hc hf (fun hm' ↦ absurd hm' hm)
        hzero, fun hm' ↦ absurd hm' hm⟩
  · rintro ⟨h_lt, h_ge⟩ tx ω
    by_cases hm : 2 ≤ m
    · obtain ⟨u, _, hu⟩ := h_ge hm
      rw [show f = fun y ↦ symProdSub hm (minkowskiTensor n (1 / c)) (u y) from funext hu]
      exact mlrtSphere_symProdSub_minkowski_eq_zero hc.ne' hm u m tx ω
    · simp [mlrtSphere_apply, mlrt_apply, h_lt (Nat.lt_of_not_le hm)]

end FullSphereKernel

end Papers.arxiv_2510_18450
