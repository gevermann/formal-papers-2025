module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2512_08138.ConvergenceSFO
public import Papers.arxiv_2512_08138.DecomposableKernels
public import Papers.arxiv_2512_08138.GamesAndEquilibria
public import Papers.arxiv_2512_08138.StrategicRobustness

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import TauCeti.Probability.StrongLaw

/-!
# Multi-Player Convergence Rates, `ex:logit`, and Stochastic FTRL Bridges (`arXiv:2512.08138v1`)

Formalization under standard Lean axioms of the multi-player polyhedral `ContinuousGame` lift,
deterministic and stochastic almost-sure FTRL rate bridges on strategically robust equilibria,
end-to-end SFO rate theorems (`ae_rate_sfoPlay_of_polyhedral`,
`ae_two_sided_rate_sfoPlay_of_polyhedral`, `ae_exp_rate_sfoPlay_of_simplex_logit`), the simplex
exponential-weights specialization (`ex:logit`), and an explicit Gaussian null-event witness
(re-exporting the single-domain rate engine from `Papers.«arxiv-2512.08138».DecomposableKernels`)
from Section 4.1 and Appendix C.2 of Lotidis, Mertikopoulos, Bambos, and Blanchet, *Robust
equilibria in continuous games: From strategic to dynamic robustness* (`arXiv:2512.08138v1`).

## Main declarations

* `ContinuousGame.exists_norm_sub_le_rateFun_of_dual_drift`,
  `ContinuousGame.exists_two_sided_rateFun_of_dual_drift`,
  `ContinuousGame.eventually_mirrorMap_eq_of_dual_drift_of_rightSlope_ne_bot`:
  multi-player game lifts of the unified polyhedral convergence rate (`thm:rate`).
* `ContinuousGame.exists_norm_sub_le_rateFun_of_tendsto_and_sublinear_err`,
  `ContinuousGame.exists_two_sided_rateFun_of_tendsto_and_sublinear_err`,
  `ContinuousGame.ae_rate_of_tendsto_and_sublinear_noise`,
  `ContinuousGame.ae_two_sided_rate_of_tendsto_and_sublinear_noise`:
  deterministic and stochastic almost-sure FTRL convergence rate bridges with uniform constants.
* `ae_rate_sfoPlay_of_polyhedral`, `ae_two_sided_rate_sfoPlay_of_polyhedral`,
  `ae_exp_rate_sfoPlay_of_simplex_logit`: end-to-end `SFO` (`IsCondSubGaussianNoise`) polyhedral
  and simplex-logit convergence rates on `sfoPlay` (`thm:rate`).
* `ContinuousGame.exists_exp_rate_of_simplex_logit`,
  `ContinuousGame.ae_exp_rate_of_tendsto_simplex_logit`,
  `exists_sample_path_tendsto_logit_not_exp_rate`: simplex exponential-weights `exp(-Θ(n))`
  rates (`ex:logit`) and Gaussian null-event remark witness.

## Source correspondence

* `thm:rate` (`Body/Dynamic.tex:75-95`, `Appendix/App-Dynamic.tex:380-508`):
  `ae_rate_sfoPlay_of_polyhedral`, `ae_two_sided_rate_sfoPlay_of_polyhedral`,
  `ContinuousGame.exists_norm_sub_le_rateFun_of_dual_drift`,
  `ContinuousGame.exists_two_sided_rateFun_of_dual_drift`,
  `ContinuousGame.exists_norm_sub_le_rateFun_of_tendsto_and_sublinear_err`,
  `ContinuousGame.ae_rate_of_tendsto_and_sublinear_noise`.
* `ex:logit` Remark (`Body/Dynamic.tex:96-99`):
  `ae_exp_rate_sfoPlay_of_simplex_logit`,
  `ContinuousGame.exists_exp_rate_of_simplex_logit`,
  `ContinuousGame.ae_exp_rate_of_tendsto_simplex_logit`,
  `exists_sample_path_tendsto_logit_not_exp_rate`.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators NNReal Topology InnerProductSpace

/-! ### Multi-Player Polyhedral Lifts, `ex:logit`, and Stochastic FTRL Rate Bridge -/

section MultiPlayerAndStochastic

private lemma ofLp_mem_polyhedralSet {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polyhedralSetLp A b) :
    x.ofLp ∈ polyhedralSet A b :=
  (mem_polyhedralSet_iff A b x.ofLp).mpr ((mem_polyhedralSetLp_iff A b x).mp hx)

private noncomputable def blockEquiv {N : ℕ} (d : Fin N → ℕ) :
    PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (∑ i : Fin N, d i)) where
  toFun x := WithLp.toLp 2 fun k ↦
    x (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  invFun y := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ y (finSigmaFinEquiv ⟨i, j⟩)
  left_inv x := PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
    change x (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).2 = x i j
    rw [finSigmaFinEquiv.symm_apply_apply]
  right_inv y := PiLp.ext fun k ↦ by
    change y (finSigmaFinEquiv (finSigmaFinEquiv.symm k)) = y k
    rw [finSigmaFinEquiv.apply_symm_apply]
  map_add' _ _ := PiLp.ext fun _ ↦ rfl
  map_smul' _ _ := PiLp.ext fun _ ↦ rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖WithLp.toLp 2 _‖ ^ 2 = ‖x‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, finSigmaFinEquiv.symm.sum_comp
      (fun p : (i : Fin N) × Fin (d i) ↦ ‖x p.1 p.2‖ ^ 2), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ (PiLp.norm_sq_eq_of_L2 _ (x i)).symm)

private lemma blockEquiv_apply {N : ℕ} (d : Fin N → ℕ)
    (x : PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i)))) (k : Fin (∑ i, d i)) :
    blockEquiv d x k = x (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 := rfl

private noncomputable def blockMatrix {N : ℕ} {m d : Fin N → ℕ}
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) :
    Matrix (Fin (∑ i, m i)) (Fin (∑ i, d i)) ℝ :=
  Matrix.of fun r c ↦
    let ir := finSigmaFinEquiv.symm r; let ic := finSigmaFinEquiv.symm c
    if h : ir.1 = ic.1 then A ir.1 ir.2 (h ▸ ic.2) else 0

private def blockVec {N : ℕ} {m : Fin N → ℕ} (b : ∀ i, Fin (m i) → ℝ) :
    Fin (∑ i, m i) → ℝ :=
  fun r ↦ b (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm r).2

private lemma blockMatrix_mulVec {N : ℕ} {m d : Fin N → ℕ}
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ)
    (x : PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i)))) (r : Fin (∑ i, m i)) :
    (blockMatrix A).mulVec (blockEquiv d x).ofLp r =
      (A (finSigmaFinEquiv.symm r).1).mulVec (x (finSigmaFinEquiv.symm r).1).ofLp
        (finSigmaFinEquiv.symm r).2 := by
  classical
  let e_d := finSigmaFinEquiv (n := d); let ir := finSigmaFinEquiv.symm r
  change ∑ c : Fin (∑ i, d i), blockMatrix A r c * blockEquiv d x c =
    ∑ j : Fin (d ir.1), A ir.1 ir.2 j * x ir.1 j
  have he_sum : (∑ c : Fin (∑ i, d i), blockMatrix A r c * blockEquiv d x c) =
      ∑ p : (i : Fin N) × Fin (d i),
        (if h : ir.1 = p.1 then A ir.1 ir.2 (h ▸ p.2) else 0) * x p.1 p.2 := by
    simpa [blockMatrix, blockEquiv_apply, ir, e_d] using e_d.symm.sum_comp
      (fun p : (i : Fin N) × Fin (d i) ↦
        (if h : ir.1 = p.1 then A ir.1 ir.2 (h ▸ p.2) else 0) * x p.1 p.2)
  rw [he_sum, Fintype.sum_sigma, Finset.sum_eq_single ir.1]
  · simp
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
  · simp

private lemma blockEquiv_mem_polyhedralSetLp_iff {N : ℕ} {m d : Fin N → ℕ}
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (x : PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i)))) :
    blockEquiv d x ∈ polyhedralSetLp (blockMatrix A) (blockVec b) ↔
      ∀ i, x i ∈ polyhedralSetLp (A i) (b i) := by
  simp only [mem_polyhedralSetLp_iff]
  refine ⟨fun ⟨hA, hnn⟩ i ↦ ⟨funext fun j ↦ ?_, fun k ↦ ?_⟩,
      fun hx ↦ ⟨funext fun r ↦ ?_, fun c ↦ ?_⟩⟩
  · have hr := congrFun hA (finSigmaFinEquiv ⟨i, j⟩)
    rw [blockMatrix_mulVec] at hr; dsimp only [blockVec] at hr
    rwa [finSigmaFinEquiv.symm_apply_apply] at hr
  · have hk := hnn (finSigmaFinEquiv ⟨i, k⟩)
    rwa [blockEquiv_apply, finSigmaFinEquiv.symm_apply_apply] at hk
  · rw [blockMatrix_mulVec]; exact congrFun (hx _).1 _
  · exact (hx _).2 _

private lemma decomposableReg_blockEquiv {N : ℕ} (d : Fin N → ℕ) (θ : DecomposableKernel)
    (x : PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i)))) :
    decomposableReg θ (∑ i, d i) (blockEquiv d x) =
      ∑ i : Fin N, decomposableReg θ (d i) (x i) := by
  rw [decomposableReg_def]
  have he_sum : (∑ k : Fin (∑ i, d i), θ (blockEquiv d x k)) =
      ∑ p : (i : Fin N) × Fin (d i), θ (x p.1 p.2) := by
    simpa [blockEquiv_apply] using
      finSigmaFinEquiv.symm.sum_comp (fun p : (i : Fin N) × Fin (d i) ↦ θ (x p.1 p.2))
  rw [he_sum, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ (decomposableReg_apply θ (d i) (x i)).symm

private lemma blockEquiv_image_feasibleSet {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i)) :
    polyhedralSetLp (blockMatrix A) (blockVec b) = (blockEquiv d) '' G.feasibleSet := by
  ext y
  refine ⟨fun hy ↦ ⟨(blockEquiv d).symm y, ?_, (blockEquiv d).apply_symm_apply y⟩, ?_⟩
  · rw [ContinuousGame.mem_feasibleSet_iff]; intro i; rw [hX i]
    exact (blockEquiv_mem_polyhedralSetLp_iff A b _).mp (by simpa using hy) i
  · rintro ⟨x, hx, rfl⟩
    rw [blockEquiv_mem_polyhedralSetLp_iff]
    intro i; rw [← hX i]; exact ContinuousGame.mem_feasibleSet_iff.mp hx i

private lemma blockEquiv_tangentCone_subset {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    {xStar : PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i)))}
    {D : Finset (PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i))))}
    (hD_cone : tangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 fun i ↦ EuclideanSpace ℝ (Fin (d i)))) : Set _))
    {D_blk : Finset (EuclideanSpace ℝ (Fin (∑ i, d i)))}
    (hD_blk : (D_blk : Set (EuclideanSpace ℝ (Fin (∑ i, d i)))) =
      (blockEquiv d) '' (D : Set _)) :
    tangentCone (polyhedralSetLp (blockMatrix A) (blockVec b)) (blockEquiv d xStar) ⊆
      (PointedCone.hull ℝ (D_blk : Set (EuclideanSpace ℝ (Fin (∑ i, d i)))) : Set _) := by
  let e := blockEquiv d
  have himg_tc :
      tangentCone (e '' G.feasibleSet) (e xStar) = e '' tangentCone G.feasibleSet xStar := by
    have hpre : {w : EuclideanSpace ℝ (Fin (∑ i, d i)) |
          ∃ t : ℝ, 0 < t ∧ e xStar + t • w ∈ e '' G.feasibleSet} =
        e '' {u : PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i))) |
          ∃ t : ℝ, 0 < t ∧ xStar + t • u ∈ G.feasibleSet} := by
      ext w; constructor
      · rintro ⟨t, ht, u, hu, hwu⟩
        refine ⟨e.symm w, ⟨t, ht, ?_⟩, e.apply_symm_apply w⟩
        have heq : xStar + t • e.symm w = u :=
          e.injective (by simpa [map_add, map_smul] using hwu.symm)
        rwa [heq]
      · rintro ⟨u, ⟨t, ht, hu⟩, rfl⟩
        exact ⟨t, ht, xStar + t • u, hu, by simp [map_add, map_smul]⟩
    rw [tangentCone_def, tangentCone_def, hpre]
    exact (e.toHomeomorph.image_closure _).symm
  rw [blockEquiv_image_feasibleSet G A b hX, himg_tc]
  rintro _ ⟨u, hu, rfl⟩
  have hu_hull := hD_cone hu; clear hu; rw [hD_blk]
  change u ∈ Submodule.span (Nonneg ℝ) (D : Set _) at hu_hull
  change e u ∈ Submodule.span (Nonneg ℝ) (e '' (D : Set _))
  induction hu_hull using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    change e ((c : ℝ) • x) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ c hx

private noncomputable def blockReg {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    (R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet) :
    Regularizer (EuclideanSpace ℝ (Fin (∑ i, d i)))
      (polyhedralSetLp (blockMatrix A) (blockVec b)) where
  toFun z := R ((blockEquiv d).symm z)
  modulus := R.modulus
  modulus_pos := R.modulus_pos
  nonempty := by
    obtain ⟨x, hx⟩ := R.nonempty
    exact ⟨blockEquiv d x, blockEquiv_image_feasibleSet G A b hX ▸ ⟨x, hx, rfl⟩⟩
  isCompact :=
    blockEquiv_image_feasibleSet G A b hX ▸ R.isCompact.image (blockEquiv d).continuous
  continuousOn := R.continuousOn.comp (blockEquiv d).symm.continuous.continuousOn fun z hz ↦ by
    obtain ⟨x, hx, hxz⟩ := (blockEquiv_image_feasibleSet G A b hX).subset hz
    simpa [← hxz] using hx
  strongConvexOn := by
    refine ⟨convex_polyhedralSetLp _ _, fun x hx y hy a b' ha hb hab ↦ ?_⟩
    have hxf : (blockEquiv d).symm x ∈ G.feasibleSet := by
      obtain ⟨x', hx', rfl⟩ := (blockEquiv_image_feasibleSet G A b hX).subset hx; simpa using hx'
    have hyf : (blockEquiv d).symm y ∈ G.feasibleSet := by
      obtain ⟨y', hy', rfl⟩ := (blockEquiv_image_feasibleSet G A b hX).subset hy; simpa using hy'
    have hsc := R.strongConvexOn.2 hxf hyf ha hb hab
    rw [← map_smul, ← map_smul, ← map_add, ← map_sub, (blockEquiv d).symm.norm_map] at hsc
    exact hsc

private lemma mirrorMap_blockReg {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    (R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet)
    (y : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) :
    (blockReg G A b hX R).mirrorMap (blockEquiv d y) = blockEquiv d (R.mirrorMap y) := by
  rw [(blockReg G A b hX R).eq_mirrorMap_iff_mem_regSubdiff, mem_regSubdiff_iff]
  have hsub := mem_regSubdiff_iff.mp (R.mirrorMap_mem_regSubdiff y)
  refine ⟨blockEquiv_image_feasibleSet G A b hX ▸ ⟨R.mirrorMap y, hsub.1, rfl⟩, fun z hz ↦ ?_⟩
  obtain ⟨x', hx', rfl⟩ := (blockEquiv_image_feasibleSet G A b hX).subset hz
  change R ((blockEquiv d).symm (blockEquiv d (R.mirrorMap y))) +
      ⟪blockEquiv d y, blockEquiv d x' - blockEquiv d (R.mirrorMap y)⟫_ℝ ≤
    R ((blockEquiv d).symm (blockEquiv d x'))
  rw [(blockEquiv d).symm_apply_apply, (blockEquiv d).symm_apply_apply, ← map_sub,
    (blockEquiv d).inner_map_map]
  exact hsub.2 x' hx'

private lemma blockReg_eq_decomposable {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i)) (θ : DecomposableKernel)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i)) :
    ∀ z ∈ polyhedralSetLp (blockMatrix A) (blockVec b),
      blockReg G A b hX R z = decomposableReg θ (∑ i, d i) z := by
  intro z hz; obtain ⟨x, hx, rfl⟩ := (blockEquiv_image_feasibleSet G A b hX).subset hz
  change R ((blockEquiv d).symm (blockEquiv d x)) = _
  rw [(blockEquiv d).symm_apply_apply, hR x hx, decomposableReg_blockEquiv]

private lemma blockReg_tendsto_mirrorMap {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    {y : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar)) :
    Filter.Tendsto (fun n ↦ (blockReg G A b hX R).mirrorMap (blockEquiv d (y n)))
      Filter.atTop (𝓝 (blockEquiv d xStar)) :=
  ((blockEquiv d).continuous.tendsto xStar |>.comp hx_lim).congr fun n ↦
    (mirrorMap_blockReg G A b hX R (y n)).symm

private lemma exists_active_sdiff_identZero_block {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))} (hxStar : xStar ∈ G.feasibleSet)
    (hact : ∃ i₀ : Fin N,
      (activeCoords (xStar i₀).ofLp \ identZeroCoords (polyhedralSet (A i₀) (b i₀))).Nonempty) :
    (activeCoords (blockEquiv d xStar).ofLp \
      identZeroCoords (polyhedralSet (blockMatrix A) (blockVec b))).Nonempty := by
  rcases hact with ⟨i₀, j₀, hj₀⟩
  obtain ⟨hj₀_act, hj₀_not_id⟩ := Finset.mem_sdiff.mp hj₀
  rw [mem_identZeroCoords_iff] at hj₀_not_id; push Not at hj₀_not_id
  rcases hj₀_not_id with ⟨p₀, hp₀_mem, hp₀_ne⟩
  have hp₀Lp : WithLp.toLp 2 p₀ ∈ G.X i₀ := by
    rw [hX i₀, mem_polyhedralSetLp_iff]; exact (mem_polyhedralSet_iff (A i₀) (b i₀) p₀).mp hp₀_mem
  let p_prof := updateProfile xStar i₀ (WithLp.toLp 2 p₀)
  have hp_blk : (blockEquiv d p_prof).ofLp ∈ polyhedralSet (blockMatrix A) (blockVec b) :=
    ofLp_mem_polyhedralSet ((blockEquiv_image_feasibleSet G A b hX) ▸
      ⟨p_prof, G.updateProfile_mem_feasibleSet hxStar hp₀Lp, rfl⟩)
  let k₀ : Fin (∑ i, d i) := finSigmaFinEquiv ⟨i₀, j₀⟩
  refine ⟨k₀, Finset.mem_sdiff.mpr ⟨(mem_activeCoords_iff _ k₀).mpr ?_, fun hk₀_id ↦ ?_⟩⟩
  · change blockEquiv d xStar k₀ = 0; rw [blockEquiv_apply, finSigmaFinEquiv.symm_apply_apply]
    exact (mem_activeCoords_iff _ j₀).mp hj₀_act
  · have h0 := (mem_identZeroCoords_iff _ k₀).mp hk₀_id (blockEquiv d p_prof).ofLp hp_blk
    change blockEquiv d p_prof k₀ = 0 at h0
    rw [blockEquiv_apply, finSigmaFinEquiv.symm_apply_apply, updateProfile_apply_self] at h0
    exact hp₀_ne h0

private lemma polyhedral_rate_upper_uniform_game {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    (θ : DecomposableKernel)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))} (hxStar : xStar ∈ G.feasibleSet)
    {D : Finset (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))))}
    (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 fun i ↦ EuclideanSpace ℝ (Fin (d i)))) : Set _))
    (hv : ∃ v : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))), ∀ z ∈ D, ⟪v, z⟫_ℝ < 0)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ K > 0, ∃ c > 0, ∀ y : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))),
      Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) →
      (∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -c₀ * (n : ℝ)) →
      ∀ᶠ n : ℕ in Filter.atTop,
        ‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  classical
  let e := blockEquiv d
  have hxStar_blk : e xStar ∈ polyhedralSetLp (blockMatrix A) (blockVec b) :=
    blockEquiv_image_feasibleSet G A b hX ▸ ⟨xStar, hxStar, rfl⟩
  have hD_img_unit : ∀ w ∈ D.image e, ‖w‖ = 1 := fun _ hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩; rw [e.norm_map]; exact hD_unit z hz
  have hv_blk : ∃ v' : EuclideanSpace ℝ (Fin (∑ i, d i)), ∀ w ∈ D.image e, ⟪v', w⟫_ℝ < 0 :=
    ⟨e hv.choose, fun _ hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rw [e.inner_map_map]; exact hv.choose_spec z hz⟩
  obtain ⟨K, hK, c, hc, hunif⟩ := exists_uniform_rateFun_of_polyhedral_drift_at θ
    (blockReg_eq_decomposable G A b hX θ hR) hxStar_blk hD_img_unit
    (blockEquiv_tangentCone_subset G A b hX hD_cone Finset.coe_image) hv_blk hc₀
  refine ⟨K, hK, c, hc, fun y hx_lim hev_drift ↦ ?_⟩
  have hev_blk : ∀ᶠ n : ℕ in Filter.atTop, ∀ w ∈ D.image e, ⟪e (y n), w⟫_ℝ ≤ -c₀ * (n : ℝ) := by
    filter_upwards [hev_drift] with n hn _ hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩; rw [e.inner_map_map]; exact hn z hz
  filter_upwards [hunif Nat.cast (fun n ↦ e (y n)) tendsto_natCast_atTop_atTop
    (blockReg_tendsto_mirrorMap G A b hX hx_lim) hev_blk] with n hn
  rwa [mirrorMap_blockReg, ← map_sub, e.norm_map] at hn

private lemma polyhedral_rate_lower_uniform_game {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    (θ : DecomposableKernel) (hbot : θ.rightSlope = ⊥)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))} (hxStar : xStar ∈ G.feasibleSet)
    (hact : ∃ i₀ : Fin N,
      (activeCoords (xStar i₀).ofLp \ identZeroCoords (polyhedralSet (A i₀) (b i₀))).Nonempty)
    {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ k_lo > 0, ∃ c_lo > 0, ∀ y : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))),
      Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) →
      (∀ᶠ n : ℕ in Filter.atTop, ‖y n‖ ≤ C₁ * (n : ℝ)) →
      ∀ᶠ n : ℕ in Filter.atTop,
        k_lo * θ.rateFun (-c_lo * (n : ℝ)) ≤ ‖R.mirrorMap (y n) - xStar‖ := by
  let e := blockEquiv d
  have hxStar_blk : e xStar ∈ polyhedralSetLp (blockMatrix A) (blockVec b) :=
    blockEquiv_image_feasibleSet G A b hX ▸ ⟨xStar, hxStar, rfl⟩
  obtain ⟨k_lo, hk_lo, c_lo, hc_lo, hunif⟩ := exists_uniform_rateFun_le_of_steep_growth θ hbot
    (blockReg_eq_decomposable G A b hX θ hR) hxStar_blk
    (exists_active_sdiff_identZero_block G A b hX hxStar hact) hC₁
  refine ⟨k_lo, hk_lo, c_lo, hc_lo, fun y hx_lim hev_growth ↦ ?_⟩
  have hev_blk_growth : ∀ᶠ n : ℕ in Filter.atTop, ‖e (y n)‖ ≤ C₁ * (n : ℝ) :=
    hev_growth.mono fun _ hn ↦ by rwa [e.norm_map]
  filter_upwards [hunif (fun n ↦ e (y n))
    (blockReg_tendsto_mirrorMap G A b hX hx_lim) hev_blk_growth] with n hn
  rwa [mirrorMap_blockReg, ← map_sub, e.norm_map] at hn

/-- Multi-player polyhedral active-coordinate convergence rate
(`thm:rate` for `ContinuousGame`). -/
theorem ContinuousGame.exists_norm_sub_le_rateFun_of_dual_drift
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    (θ : DecomposableKernel)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))} (hxStar : xStar ∈ G.feasibleSet)
    {D : Finset (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))))}
    (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 fun i ↦ EuclideanSpace ℝ (Fin (d i)))) : Set _))
    {y : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar))
    (hy_drift : ∃ c₀ > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -c₀ * (n : ℝ)) :
    ∃ K > 0, ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  rcases hy_drift with ⟨c₀, hc₀, hev_drift⟩
  obtain ⟨N_pt, hN_pt⟩ := Filter.eventually_atTop.mp hev_drift
  have hv : ∃ v : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))), ∀ z ∈ D, ⟪v, z⟫_ℝ < 0 :=
    ⟨y (max 1 N_pt), fun z hz ↦ by
      have hn_pos : (0 : ℝ) < (max 1 N_pt : ℕ) :=
        Nat.cast_pos.mpr (zero_lt_one.trans_le (le_max_left 1 N_pt))
      linarith [hN_pt (max 1 N_pt) (le_max_right 1 N_pt) z hz, mul_pos hc₀ hn_pos]⟩
  obtain ⟨K, hK, c, hc, hunif⟩ := polyhedral_rate_upper_uniform_game
    G A b hX θ hR hxStar hD_unit hD_cone hv hc₀
  exact ⟨K, hK, c, hc, hunif y hx_lim hev_drift⟩

/-- Two-sided steep `Θ(n)` rate lift for multi-player `ContinuousGame` on polyhedral domains. -/
theorem ContinuousGame.exists_two_sided_rateFun_of_dual_drift
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    (θ : DecomposableKernel) (hbot : θ.rightSlope = ⊥)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))} (hxStar : xStar ∈ G.feasibleSet)
    (hact : ∃ i₀ : Fin N,
      (activeCoords (xStar i₀).ofLp \ identZeroCoords (polyhedralSet (A i₀) (b i₀))).Nonempty)
    {D : Finset (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))))}
    (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 fun i ↦ EuclideanSpace ℝ (Fin (d i)))) : Set _))
    {y : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar))
    (hy_drift : ∃ c₀ > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -c₀ * (n : ℝ))
    (hy_growth : ∃ C₁ > 0, ∀ᶠ n : ℕ in Filter.atTop, ‖y n‖ ≤ C₁ * (n : ℝ)) :
    ∃ k_lo > 0, ∃ c_lo > 0, ∃ K > 0, ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      k_lo * θ.rateFun (-c_lo * (n : ℝ)) ≤ ‖R.mirrorMap (y n) - xStar‖ ∧
        ‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  obtain ⟨K, hK, c, hc, hup⟩ :=
    G.exists_norm_sub_le_rateFun_of_dual_drift A b hX θ hR hxStar hD_unit hD_cone hx_lim hy_drift
  rcases hy_growth with ⟨C₁, hC₁, hgr⟩
  obtain ⟨k_lo, hk_lo, c_lo, hc_lo, hlo⟩ :=
    polyhedral_rate_lower_uniform_game G A b hX θ hbot hR hxStar hact hC₁
  exact ⟨k_lo, hk_lo, c_lo, hc_lo, K, hK, c, hc, (hlo y hx_lim hgr).and hup⟩

/-- Non-steep finite-time identification lifted to multi-player `ContinuousGame`. -/
theorem ContinuousGame.eventually_mirrorMap_eq_of_dual_drift_of_rightSlope_ne_bot
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    (θ : DecomposableKernel) (hne_bot : θ.rightSlope ≠ ⊥)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))} (hxStar : xStar ∈ G.feasibleSet)
    {D : Finset (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))))}
    (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 fun i ↦ EuclideanSpace ℝ (Fin (d i)))) : Set _))
    {y : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar))
    (hy_drift : ∃ c₀ > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -c₀ * (n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, R.mirrorMap (y n) = xStar := by
  obtain ⟨K, _, c, hc, hrate⟩ :=
    G.exists_norm_sub_le_rateFun_of_dual_drift A b hX θ hR hxStar hD_unit hD_cone hx_lim hy_drift
  exact rateFun_bound_eventually_eq_of_rightSlope_ne_bot θ hne_bot hc hrate

private lemma ftrl_recursion_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    {y f err : ℕ → F} {γ : ℝ} (hrec : ∀ n, y (n + 1) = y n + γ • (f n + err n)) (n : ℕ) :
    y n = y 0 + γ • ∑ k ∈ Finset.range n, f k + γ • ∑ k ∈ Finset.range n, err k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hrec n, ih, Finset.sum_range_succ, Finset.sum_range_succ, smul_add, smul_add, smul_add]
    abel

private lemma ftrl_recursion_from {F : Type*} [AddCommGroup F] [Module ℝ F]
    {y f err : ℕ → F} {γ : ℝ} (hrec : ∀ n, y (n + 1) = y n + γ • (f n + err n))
    {K₀ n : ℕ} (hKn : K₀ ≤ n) :
    y n = y K₀ + γ • ∑ k ∈ Finset.Ico K₀ n, f k +
      γ • (∑ k ∈ Finset.range n, err k - ∑ k ∈ Finset.range K₀, err k) := by
  have h1 := ftrl_recursion_eq hrec n
  have h0 := ftrl_recursion_eq hrec K₀
  rw [← Finset.sum_range_add_sum_Ico f hKn, smul_add] at h1
  rw [h1, h0, smul_sub]; abel

private lemma norm_sum_range_le_of_dist_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {err : ℕ → F} {n : ℕ} {ε : ℝ} (hn1 : 1 ≤ n)
    (hdist : dist ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k) 0 ≤ ε) :
    ‖∑ k ∈ Finset.range n, err k‖ ≤ ε * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hdist
  have hmul := mul_le_mul_of_nonneg_left hdist hn_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_comm (n : ℝ)] at hmul

private lemma ftrl_drift_and_growth_of_tendsto_and_sublinear_err
    {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    (G : ContinuousGame N E) {R : Regularizer (PiLp 2 E) G.feasibleSet}
    {xStar : PiLp 2 E} {D : Finset (PiLp 2 E)}
    (hD_unit : ∀ z ∈ D, ‖z‖ = 1) (hD_neg : ∀ z ∈ D, ⟪G.payField xStar, z⟫_ℝ < 0)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ c₀ > 0, ∃ C₁ > 0, ∀ y err : ℕ → PiLp 2 E,
      (∀ n, y (n + 1) = y n + γ • (G.payField (R.mirrorMap (y n)) + err n)) →
      Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) →
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k)
        Filter.atTop (𝓝 0) →
      (∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -c₀ * (n : ℝ)) ∧
        (∀ᶠ n : ℕ in Filter.atTop, ‖y n‖ ≤ C₁ * (n : ℝ)) := by
  classical
  let c_pay : ℝ := if hD : D.Nonempty then D.inf' hD (fun z ↦ -⟪G.payField xStar, z⟫_ℝ) else 1
  have hc_pay : 0 < c_pay := by
    dsimp only [c_pay]; split_ifs with hD
    · rw [Finset.lt_inf'_iff]; exact fun z hz ↦ neg_pos.mpr (hD_neg z hz)
    · exact zero_lt_one
  have hD_le : ∀ z ∈ D, ⟪G.payField xStar, z⟫_ℝ ≤ -c_pay := fun z hz ↦ by
    have hc_eq : c_pay = D.inf' ⟨z, hz⟩ (fun w ↦ -⟪G.payField xStar, w⟫_ℝ) := by
      dsimp only [c_pay]; split_ifs with hD
      · rfl
      · exact absurd ⟨z, hz⟩ hD
    linarith [Finset.inf'_le (fun w ↦ -⟪G.payField xStar, w⟫_ℝ) hz]
  obtain ⟨x_max, _, hx_max⟩ := G.isCompact_feasibleSet.exists_isMaxOn G.nonempty_feasibleSet
    G.continuous_payField.norm.continuousOn
  let M_pf : ℝ := max 1 ‖G.payField x_max‖
  have hM_pf : ∀ x ∈ G.feasibleSet, ‖G.payField x‖ ≤ M_pf := fun x hx ↦
    (hx_max hx).trans (le_max_right 1 _)
  let c₀ : ℝ := γ * c_pay / 4; let C₁ : ℝ := 1 + γ * M_pf + γ
  refine ⟨c₀, by positivity, C₁, by positivity, fun y err hy_rec hx_lim herr ↦ ⟨?_, ?_⟩⟩
  · have hpf_lim := G.continuous_payField.continuousAt.tendsto.comp hx_lim
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (hpf_lim.eventually (Metric.closedBall_mem_nhds _ (by positivity : 0 < c_pay / 4)))
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
      (herr.eventually (Metric.closedBall_mem_nhds _ (by positivity : 0 < c_pay / 4)))
    let Esum : ℕ → PiLp 2 E := fun n ↦ ∑ k ∈ Finset.range n, err k
    let M_const : ℝ := ‖y K₀‖ + (3 * γ * c_pay / 4) * (K₀ : ℝ) + γ * ‖Esum K₀‖
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (M_const / (γ * c_pay / 4))
    refine Filter.eventually_atTop.mpr ⟨max 1 (max K₀ (max K₁ N₂)), fun n hn z hz ↦ ?_⟩
    have hn1 : 1 ≤ n := hn.trans' (le_max_left _ _)
    have hn' : max K₀ (max K₁ N₂) ≤ n := (le_max_right 1 _).trans hn
    have hK₀n : K₀ ≤ n := (le_max_left K₀ _).trans hn'
    have hK₁n : K₁ ≤ n := (le_max_left K₁ N₂).trans ((le_max_right K₀ _).trans hn')
    have hN₂n : N₂ ≤ n := (le_max_right K₁ N₂).trans ((le_max_right K₀ _).trans hn')
    have hEn_bd : ‖Esum n‖ ≤ (c_pay / 4) * (n : ℝ) :=
      norm_sum_range_le_of_dist_le hn1 (Metric.mem_closedBall.mp (hK₁ n hK₁n))
    have hz1 : ‖z‖ = 1 := hD_unit z hz
    have hterm_pf : ∀ k ∈ Finset.Ico K₀ n,
        ⟪G.payField (R.mirrorMap (y k)), z⟫_ℝ ≤ -(3 * c_pay / 4) := fun k hk ↦ by
      have hball := Metric.mem_closedBall.mp (hK₀ k (Finset.mem_Ico.mp hk).1)
      rw [dist_eq_norm] at hball
      have hcs := real_inner_le_norm (G.payField (R.mirrorMap (y k)) - G.payField xStar) z
      dsimp only [Function.comp_apply] at hball
      rw [hz1, mul_one, inner_sub_left] at hcs; linarith [hD_le z hz, hcs, hball]
    rw [ftrl_recursion_from hy_rec hK₀n, inner_add_left, inner_add_left, inner_smul_left,
      inner_smul_left, sum_inner]
    simp only [starRingEnd_apply, star_trivial]
    have h1 : ⟪y K₀, z⟫_ℝ ≤ ‖y K₀‖ := by simpa [hz1] using real_inner_le_norm (y K₀) z
    have h2 : γ * ∑ k ∈ Finset.Ico K₀ n, ⟪G.payField (R.mirrorMap (y k)), z⟫_ℝ ≤
        -(3 * γ * c_pay / 4) * (n : ℝ) + (3 * γ * c_pay / 4) * (K₀ : ℝ) := by
      have hsum_le : ∑ k ∈ Finset.Ico K₀ n, ⟪G.payField (R.mirrorMap (y k)), z⟫_ℝ ≤
          ((n - K₀ : ℕ) : ℝ) * (-(3 * c_pay / 4)) :=
        (Finset.sum_le_sum hterm_pf).trans_eq (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])
      rw [Nat.cast_sub hK₀n] at hsum_le; nlinarith [hγ]
    have h3 : γ * ⟪Esum n - Esum K₀, z⟫_ℝ ≤ (γ * c_pay / 4) * (n : ℝ) + γ * ‖Esum K₀‖ := by
      have hcs := real_inner_le_norm (Esum n - Esum K₀) z
      rw [hz1, mul_one] at hcs; nlinarith [hγ, hEn_bd, norm_sub_le (Esum n) (Esum K₀)]
    have hM_le : M_const ≤ (γ * c_pay / 4) * (n : ℝ) := by
      have hn_r : M_const / (γ * c_pay / 4) ≤ (n : ℝ) := hN₂.trans (Nat.cast_le.mpr hN₂n)
      rwa [div_le_iff₀ (by positivity), mul_comm] at hn_r
    dsimp only [M_const, Esum] at hM_le; dsimp only [Esum] at h3; dsimp only [c₀]; linarith
  · obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
      (herr.eventually (Metric.closedBall_mem_nhds _ (zero_lt_one : (0 : ℝ) < 1)))
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖y 0‖
    refine Filter.eventually_atTop.mpr ⟨max 1 (max K₁ N₀), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := hn.trans' (le_max_left _ _)
    have hK₁n : K₁ ≤ n := (le_max_left K₁ N₀).trans ((le_max_right 1 _).trans hn)
    have hN₀n : N₀ ≤ n := (le_max_right K₁ N₀).trans ((le_max_right 1 _).trans hn)
    have hEn_bd : ‖∑ k ∈ Finset.range n, err k‖ ≤ (n : ℝ) := by
      simpa using norm_sum_range_le_of_dist_le hn1 (Metric.mem_closedBall.mp (hK₁ n hK₁n))
    have hpf_sum : ‖∑ k ∈ Finset.range n, G.payField (R.mirrorMap (y k))‖ ≤ M_pf * (n : ℝ) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
        hM_pf _ (R.mirrorMap_mem (y k))).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))
    have hy0_le : ‖y 0‖ ≤ (n : ℝ) := hN₀.trans (Nat.cast_le.mpr hN₀n)
    have h1 := norm_add_le (y 0 + γ • ∑ k ∈ Finset.range n, G.payField (R.mirrorMap (y k)))
      (γ • ∑ k ∈ Finset.range n, err k)
    have h2 := norm_add_le (y 0) (γ • ∑ k ∈ Finset.range n, G.payField (R.mirrorMap (y k)))
    rw [norm_smul, Real.norm_of_nonneg hγ.le] at h1 h2
    rw [ftrl_recursion_eq hy_rec n]; dsimp only [C₁]; nlinarith [h1, h2, hEn_bd, hpf_sum, hy0_le]

private lemma uniform_rate_of_tendsto_and_sublinear_err
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i)) (θ : DecomposableKernel)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hrob : G.IsStrategicallyRobust xStar) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K > 0, ∃ c > 0,
      ∀ y err : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))),
        (∀ n, y (n + 1) = y n + γ • (G.payField (R.mirrorMap (y n)) + err n)) →
        Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) →
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k)
          Filter.atTop (𝓝 0) →
        ∀ᶠ n : ℕ in Filter.atTop,
          ‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  obtain ⟨D, hD_unit, hD_cone, hD_neg⟩ :=
    exists_finset_unit_tangentCone_subset_hull_and_neg_inner G hrob
  obtain ⟨c₀, hc₀, _, _, hdg⟩ :=
    ftrl_drift_and_growth_of_tendsto_and_sublinear_err G hD_unit hD_neg hγ
  obtain ⟨K, hK, c, hc, hunif⟩ := polyhedral_rate_upper_uniform_game G A b hX θ hR
    hrob.mem_feasibleSet hD_unit hD_cone ⟨G.payField xStar, hD_neg⟩ hc₀
  exact ⟨K, hK, c, hc, fun y err hy_rec hx_lim herr ↦
    hunif y hx_lim (hdg y err hy_rec hx_lim herr).1⟩

private lemma uniform_two_sided_rate_of_tendsto_and_sublinear_err
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    (θ : DecomposableKernel) (hbot : θ.rightSlope = ⊥)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hrob : G.IsStrategicallyRobust xStar)
    (hact : ∃ i₀ : Fin N,
      (activeCoords (xStar i₀).ofLp \ identZeroCoords (polyhedralSet (A i₀) (b i₀))).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ k_lo > 0, ∃ c_lo > 0, ∃ K > 0, ∃ c > 0,
      ∀ y err : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))),
        (∀ n, y (n + 1) = y n + γ • (G.payField (R.mirrorMap (y n)) + err n)) →
        Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) →
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k)
          Filter.atTop (𝓝 0) →
        ∀ᶠ n : ℕ in Filter.atTop,
          k_lo * θ.rateFun (-c_lo * (n : ℝ)) ≤ ‖R.mirrorMap (y n) - xStar‖ ∧
            ‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  obtain ⟨D, hD_unit, hD_cone, hD_neg⟩ :=
    exists_finset_unit_tangentCone_subset_hull_and_neg_inner G hrob
  obtain ⟨c₀, hc₀, C₁, hC₁, hdg⟩ :=
    ftrl_drift_and_growth_of_tendsto_and_sublinear_err G hD_unit hD_neg hγ
  obtain ⟨K, hK, c, hc, hunif_up⟩ := polyhedral_rate_upper_uniform_game G A b hX θ hR
    hrob.mem_feasibleSet hD_unit hD_cone ⟨G.payField xStar, hD_neg⟩ hc₀
  obtain ⟨k_lo, hk_lo, c_lo, hc_lo, hunif_lo⟩ := polyhedral_rate_lower_uniform_game
    G A b hX θ hbot hR hrob.mem_feasibleSet hact hC₁
  refine ⟨k_lo, hk_lo, c_lo, hc_lo, K, hK, c, hc, fun y err hy_rec hx_lim herr ↦ ?_⟩
  have hpair := hdg y err hy_rec hx_lim herr
  exact (hunif_lo y hx_lim hpair.2).and (hunif_up y hx_lim hpair.1)

/-- Deterministic FTRL upper rate bridge under sublinear cumulative error on a strategically
robust equilibrium of a polyhedral continuous game (`thm:rate`). -/
theorem ContinuousGame.exists_norm_sub_le_rateFun_of_tendsto_and_sublinear_err
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i)) (θ : DecomposableKernel)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hrob : G.IsStrategicallyRobust xStar) {γ : ℝ} (hγ : 0 < γ)
    {y err : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hy_rec : ∀ n, y (n + 1) = y n + γ • (G.payField (R.mirrorMap (y n)) + err n))
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar))
    (herr : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k)
      Filter.atTop (𝓝 0)) :
    ∃ K > 0, ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  obtain ⟨K, hK, c, hc, hunif⟩ :=
    uniform_rate_of_tendsto_and_sublinear_err G A b hX θ hR hrob hγ
  exact ⟨K, hK, c, hc, hunif y err hy_rec hx_lim herr⟩

/-- Steep two-sided deterministic FTRL rate bridge under sublinear cumulative error
(`thm:rate`). -/
theorem ContinuousGame.exists_two_sided_rateFun_of_tendsto_and_sublinear_err
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    (θ : DecomposableKernel) (hbot : θ.rightSlope = ⊥)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hrob : G.IsStrategicallyRobust xStar)
    (hact : ∃ i₀ : Fin N,
      (activeCoords (xStar i₀).ofLp \ identZeroCoords (polyhedralSet (A i₀) (b i₀))).Nonempty)
    {γ : ℝ} (hγ : 0 < γ)
    {y err : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hy_rec : ∀ n, y (n + 1) = y n + γ • (G.payField (R.mirrorMap (y n)) + err n))
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar))
    (herr : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k)
      Filter.atTop (𝓝 0)) :
    ∃ k_lo > 0, ∃ c_lo > 0, ∃ K > 0, ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      k_lo * θ.rateFun (-c_lo * (n : ℝ)) ≤ ‖R.mirrorMap (y n) - xStar‖ ∧
        ‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  obtain ⟨k_lo, hk_lo, c_lo, hc_lo, K, hK, c, hc, hunif⟩ :=
    uniform_two_sided_rate_of_tendsto_and_sublinear_err G A b hX θ hbot hR hrob hact hγ
  exact ⟨k_lo, hk_lo, c_lo, hc_lo, K, hK, c, hc, hunif y err hy_rec hx_lim herr⟩

/-- Stochastic almost-sure FTRL convergence rate bridge (`thm:rate`): under a.s. sublinear
cumulative noise, there exist deterministic constants `K > 0`, `c > 0` such that almost surely
whenever `R.mirrorMap (y n ω) → xStar`, `‖R.mirrorMap (y n ω) - xStar‖ ≤ K * θ.rateFun (-c * n)`
eventually. -/
theorem ContinuousGame.ae_rate_of_tendsto_and_sublinear_noise
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i)) (θ : DecomposableKernel)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hrob : G.IsStrategicallyRobust xStar) {γ : ℝ} (hγ : 0 < γ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {y err : ℕ → Ω → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hy_rec : ∀ᵐ ω ∂P,
      ∀ n, y (n + 1) ω = y n ω + γ • (G.payField (R.mirrorMap (y n ω)) + err n ω))
    (h_noise : ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k ω)
        Filter.atTop (𝓝 0)) :
    ∃ K > 0, ∃ c > 0, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ R.mirrorMap (y n ω)) Filter.atTop (𝓝 xStar) →
      ∀ᶠ n : ℕ in Filter.atTop, ‖R.mirrorMap (y n ω) - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  obtain ⟨K, hK, c, hc, hunif⟩ :=
    uniform_rate_of_tendsto_and_sublinear_err G A b hX θ hR hrob hγ
  exact ⟨K, hK, c, hc,
    hy_rec.mp (h_noise.mono fun ω hn hr hl ↦ hunif (y · ω) (err · ω) hr hl hn)⟩

/-- Steep two-sided stochastic almost-sure FTRL rate bridge with deterministic constants. -/
theorem ContinuousGame.ae_two_sided_rate_of_tendsto_and_sublinear_noise
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b i))
    (θ : DecomposableKernel) (hbot : θ.rightSlope = ⊥)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hrob : G.IsStrategicallyRobust xStar)
    (hact : ∃ i₀ : Fin N,
      (activeCoords (xStar i₀).ofLp \ identZeroCoords (polyhedralSet (A i₀) (b i₀))).Nonempty)
    {γ : ℝ} (hγ : 0 < γ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {y err : ℕ → Ω → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hy_rec : ∀ᵐ ω ∂P,
      ∀ n, y (n + 1) ω = y n ω + γ • (G.payField (R.mirrorMap (y n ω)) + err n ω))
    (h_noise : ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k ω)
        Filter.atTop (𝓝 0)) :
    ∃ k_lo > 0, ∃ c_lo > 0, ∃ K > 0, ∃ c > 0, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ R.mirrorMap (y n ω)) Filter.atTop (𝓝 xStar) →
      ∀ᶠ n : ℕ in Filter.atTop,
        k_lo * θ.rateFun (-c_lo * (n : ℝ)) ≤ ‖R.mirrorMap (y n ω) - xStar‖ ∧
          ‖R.mirrorMap (y n ω) - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  obtain ⟨k_lo, hk_lo, c_lo, hc_lo, K, hK, c, hc, hunif⟩ :=
    uniform_two_sided_rate_of_tendsto_and_sublinear_err G A b hX θ hbot hR hrob hact hγ
  exact ⟨k_lo, hk_lo, c_lo, hc_lo, K, hK, c, hc,
    hy_rec.mp (h_noise.mono fun ω hn hr hl ↦ hunif (y · ω) (err · ω) hr hl hn)⟩

private def simplexMatrix (d : ℕ) : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ _ ↦ 1

private def simplexRhs : Fin 1 → ℝ := fun _ ↦ 1

private lemma simplexSet_eq_polyhedralSetLp (d : ℕ) :
    simplexSet (Fin d) = polyhedralSetLp (simplexMatrix d) simplexRhs := by
  ext x; rw [mem_simplexSet_iff, mem_polyhedralSetLp_iff]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ ⟨funext fun _ ↦ ?_, hnn⟩, fun ⟨hA, hnn⟩ ↦ ⟨hnn, ?_⟩⟩
  · change ∑ j : Fin d, 1 * x j = 1; simpa [one_mul] using hsum
  · have h0 := congrFun hA 0; change ∑ j : Fin d, 1 * x j = 1 at h0; simpa [one_mul] using h0

private lemma identZeroCoords_simplex {d : ℕ} (j : Fin d) :
    j ∉ identZeroCoords (polyhedralSet (simplexMatrix d) simplexRhs) := by
  rw [mem_identZeroCoords_iff]; push Not
  let e : Fin d → ℝ := Pi.single j (1 : ℝ)
  refine ⟨e, ?_, by simp [e]⟩
  rw [mem_polyhedralSet_iff]; refine ⟨funext fun _ ↦ ?_, fun k ↦ ?_⟩
  · change ∑ l : Fin d, 1 * e l = 1; simp [e, Pi.single_apply]
  · simp only [e, Pi.single_apply]; split_ifs <;> norm_num

private noncomputable def finCardEquiv {α : Type*} [Fintype α] (σ : α ≃ Fin (Fintype.card α)) :
    EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card α)) where
  toFun x := WithLp.toLp 2 fun j ↦ x (σ.symm j)
  invFun y := WithLp.toLp 2 fun a ↦ y (σ a)
  left_inv x := PiLp.ext fun a ↦ by simp
  right_inv y := PiLp.ext fun j ↦ by simp
  map_add' _ _ := PiLp.ext fun _ ↦ rfl
  map_smul' _ _ := PiLp.ext fun _ ↦ rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖WithLp.toLp 2 _‖ ^ 2 = ‖x‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact σ.symm.sum_comp (fun a : α ↦ ‖x a‖ ^ 2))

private lemma finCardEquiv_apply {α : Type*} [Fintype α] (σ : α ≃ Fin (Fintype.card α))
    (x : EuclideanSpace ℝ α) (j : Fin (Fintype.card α)) :
    finCardEquiv σ x j = x (σ.symm j) := rfl

private noncomputable def prodFinCardEquiv {N : ℕ} {A : Fin N → Type*} [∀ i, Fintype (A i)]
    (σ : ∀ i, A i ≃ Fin (Fintype.card (A i))) :
    PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i)) ≃ₗᵢ[ℝ]
      PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (Fintype.card (A i)))) where
  toFun x := WithLp.toLp 2 fun i ↦ finCardEquiv (σ i) (x i)
  invFun y := WithLp.toLp 2 fun i ↦ (finCardEquiv (σ i)).symm (y i)
  left_inv x := PiLp.ext fun i ↦ (finCardEquiv (σ i)).symm_apply_apply (x i)
  right_inv y := PiLp.ext fun i ↦ (finCardEquiv (σ i)).apply_symm_apply (y i)
  map_add' _ _ := PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ rfl
  map_smul' _ _ := PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖WithLp.toLp 2 _‖ ^ 2 = ‖x‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(finCardEquiv (σ i)).norm_map])

private lemma logitMap_finCardEquiv {α : Type*} [Fintype α] (σ : α ≃ Fin (Fintype.card α))
    (z : EuclideanSpace ℝ α) :
    finCardEquiv σ (logitMap z) = logitMap (finCardEquiv σ z) := by
  ext j; change logitMap z (σ.symm j) = logitMap (finCardEquiv σ z) j
  rw [logitMap_apply, logitMap_apply]; congr 1
  exact (σ.symm.sum_comp (fun b : α ↦ Real.exp (z b))).symm

private lemma mem_simplexSet_finCardEquiv_iff {α : Type*} [Fintype α]
    (σ : α ≃ Fin (Fintype.card α)) (z : EuclideanSpace ℝ α) :
    finCardEquiv σ z ∈ simplexSet (Fin (Fintype.card α)) ↔ z ∈ simplexSet α := by
  simp only [mem_simplexSet_iff]
  have hsum : ∑ j : Fin (Fintype.card α), (finCardEquiv σ z) j = ∑ a : α, z a :=
    σ.symm.sum_comp (fun a : α ↦ z a)
  rw [hsum]
  exact ⟨fun ⟨hnn, hs⟩ ↦
      ⟨fun a ↦ by simpa only [finCardEquiv_apply, σ.symm_apply_apply] using hnn (σ a), hs⟩,
    fun ⟨hnn, hs⟩ ↦ ⟨fun j ↦ hnn (σ.symm j), hs⟩⟩

private lemma simplex_logit_uniform_core
    {N : ℕ} {A : Fin N → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (A i)))
    (hX : ∀ i, G.X i = simplexSet (A i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))}
    (hrob : G.IsStrategicallyRobust xStar)
    (hcard : ∃ i : Fin N, 2 ≤ Fintype.card (A i))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ k₁ > 0, ∃ c₁ > 0, ∃ K₂ > 0, ∃ c₂ > 0,
      ∀ y err : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i)),
        (∀ n,
          y (n + 1) = y n + γ • (G.payField (WithLp.toLp 2 fun i ↦ logitMap (y n i)) + err n)) →
        Filter.Tendsto (fun n ↦ WithLp.toLp 2 fun i ↦ logitMap (y n i))
          Filter.atTop (𝓝 xStar) →
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k)
          Filter.atTop (𝓝 0) →
        ∀ᶠ n : ℕ in Filter.atTop,
          k₁ * Real.exp (-c₁ * (n : ℝ)) ≤
            ‖(WithLp.toLp 2 fun i ↦ logitMap (y n i)) - xStar‖ ∧
          ‖(WithLp.toLp 2 fun i ↦ logitMap (y n i)) - xStar‖ ≤
            K₂ * Real.exp (-c₂ * (n : ℝ)) := by
  classical
  let d : Fin N → ℕ := fun i ↦ Fintype.card (A i)
  let σ : ∀ i, A i ≃ Fin (d i) := fun i ↦ Fintype.equivFin (A i)
  let Φ := prodFinCardEquiv σ
  let G_fin : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))) :=
    { X := fun i ↦ simplexSet (Fin (d i))
      nonempty_X := fun _ ↦ simplexSet_nonempty
      isCompact_X := fun _ ↦ isCompact_simplexSet
      convex_X := fun _ ↦ convex_simplexSet
      u := fun i x ↦ G.u i (Φ.symm x)
      contDiff_u := fun i ↦ (G.contDiff_u i).comp Φ.symm.toContinuousLinearEquiv.contDiff }
  have hX_fin : ∀ i, G_fin.X i = polyhedralSetLp (simplexMatrix (d i)) simplexRhs :=
    fun i ↦ simplexSet_eq_polyhedralSetLp (d i)
  have hfeas_fin : ∀ x, Φ x ∈ G_fin.feasibleSet ↔ x ∈ G.feasibleSet := fun x ↦ by
    simp only [ContinuousGame.mem_feasibleSet_iff, G_fin, hX]
    exact forall_congr' fun i ↦ mem_simplexSet_finCardEquiv_iff (σ i) (x i)
  have hpf_fin : ∀ x, G_fin.payField x = Φ (G.payField (Φ.symm x)) := fun x ↦ by
    refine PiLp.ext fun i ↦ ?_
    rw [G_fin.payField_apply]
    change G_fin.payFieldCoord i x = finCardEquiv (σ i) (G.payField (Φ.symm x) i)
    rw [G.payField_apply]
    have hupd : ∀ w, Φ.symm (updateProfile x i w) =
        updateProfile (Φ.symm x) i ((finCardEquiv (σ i)).symm w) := fun w ↦ by
      refine PiLp.ext fun j ↦ ?_
      change (finCardEquiv (σ j)).symm (updateProfile x i w j) =
        updateProfile (Φ.symm x) i ((finCardEquiv (σ i)).symm w) j
      by_cases hji : j = i
      · subst hji; rw [updateProfile_apply_self, updateProfile_apply_self]
      · rw [updateProfile_apply_ne _ hji, updateProfile_apply_ne _ hji]; rfl
    let e_i := finCardEquiv (σ i)
    have hcomp : HasFDerivAt (fun w ↦ G_fin.u i (updateProfile x i w))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (A i))
          (G.payFieldCoord i (Φ.symm x))).comp e_i.symm.toContinuousLinearMap) (x i) := by
      have h1 : (fun w ↦ G_fin.u i (updateProfile x i w)) =
          (fun z ↦ G.u i (updateProfile (Φ.symm x) i z)) ∘ e_i.symm := by
        ext w; simp [G_fin, hupd, e_i]
      rw [h1]
      exact (G.hasGradientAt_comp_updateProfile i (Φ.symm x)).hasFDerivAt.comp (x i)
        e_i.symm.toContinuousLinearMap.hasFDerivAt
    have hdual : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (A i))
          (G.payFieldCoord i (Φ.symm x))).comp e_i.symm.toContinuousLinearMap) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d i)))
          (e_i (G.payFieldCoord i (Φ.symm x))) := by
      ext w; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
      calc ⟪G.payFieldCoord i (Φ.symm x), e_i.symm w⟫_ℝ
          = ⟪e_i (G.payFieldCoord i (Φ.symm x)), e_i (e_i.symm w)⟫_ℝ :=
              (e_i.inner_map_map _ _).symm
        _ = ⟪e_i (G.payFieldCoord i (Φ.symm x)), w⟫_ℝ := by rw [e_i.apply_symm_apply]
    rw [hdual, ← hasGradientAt_iff_hasFDerivAt] at hcomp
    rw [G_fin.payFieldCoord_def]; exact hcomp.gradient
  have hxStar_fin : Φ xStar ∈ G_fin.feasibleSet := (hfeas_fin xStar).mpr hrob.mem_feasibleSet
  have hrob_fin : G_fin.IsStrategicallyRobust (Φ xStar) := by
    have htfae_orig : G.IsStrategicallyRobust xStar ↔
        ∃ c > 0, ∀ d ∈ tangentCone G.feasibleSet xStar, ⟪G.payField xStar, d⟫_ℝ ≤ -c * ‖d‖ :=
      (G.isStrategicallyRobust_tfae hrob.mem_feasibleSet).out 1 2
    obtain ⟨c, hc, hbound⟩ := htfae_orig.mp hrob
    have htfae_fin : G_fin.IsStrategicallyRobust (Φ xStar) ↔
        ∃ c > 0, ∀ d ∈ tangentCone G_fin.feasibleSet (Φ xStar),
          ⟪G_fin.payField (Φ xStar), d⟫_ℝ ≤ -c * ‖d‖ :=
      (G_fin.isStrategicallyRobust_tfae hxStar_fin).out 1 2
    rw [htfae_fin]
    refine ⟨c, hc, fun d' hd' ↦ ?_⟩
    have hd_orig : Φ.symm d' ∈ tangentCone G.feasibleSet xStar := by
      have himg : tangentCone G.feasibleSet xStar =
          Φ.symm '' tangentCone G_fin.feasibleSet (Φ xStar) := by
        have hpre : {w | ∃ t : ℝ, 0 < t ∧ xStar + t • w ∈ G.feasibleSet} =
            Φ.symm '' {u | ∃ t : ℝ, 0 < t ∧ Φ xStar + t • u ∈ G_fin.feasibleSet} := by
          ext w; constructor
          · rintro ⟨t, ht, hw⟩
            refine ⟨Φ w, ⟨t, ht, ?_⟩, Φ.symm_apply_apply w⟩
            rw [← map_smul, ← map_add, hfeas_fin]; exact hw
          · rintro ⟨u, ⟨t, ht, hu⟩, rfl⟩
            exact ⟨t, ht, by rwa [← hfeas_fin, map_add, map_smul, Φ.apply_symm_apply]⟩
        rw [tangentCone_def, tangentCone_def, hpre]
        exact (Φ.symm.toHomeomorph.image_closure _).symm
      rw [himg]; exact ⟨d', hd', rfl⟩
    have hb := hbound (Φ.symm d') hd_orig
    rw [hpf_fin (Φ xStar), Φ.symm_apply_apply]
    calc ⟪Φ (G.payField xStar), d'⟫_ℝ
        = ⟪Φ (G.payField xStar), Φ (Φ.symm d')⟫_ℝ := by rw [Φ.apply_symm_apply]
      _ = ⟪G.payField xStar, Φ.symm d'⟫_ℝ := Φ.inner_map_map _ _
      _ ≤ -c * ‖Φ.symm d'‖ := hb
      _ = -c * ‖d'‖ := by rw [Φ.symm.norm_map]
  have hzero_coord : ∃ i₀ : Fin N, ∃ a₀ : A i₀, xStar i₀ a₀ = 0 := by
    by_contra hno; push Not at hno
    rcases hcard with ⟨i₀, hi₀⟩
    obtain ⟨a₀, a₁, hne⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le one_lt_two hi₀)
    have hmem_i₀ : xStar i₀ ∈ simplexSet (A i₀) := by
      rw [← hX i₀]; exact ContinuousGame.mem_feasibleSet_iff.mp hrob.mem_feasibleSet i₀
    have hpos : ∀ a : A i₀, 0 < xStar i₀ a := fun a ↦
      lt_of_le_of_ne ((mem_simplexSet_iff.mp hmem_i₀).1 a) (Ne.symm (hno i₀ a))
    let δ : ℝ := min (xStar i₀ a₀) (xStar i₀ a₁); have hδ : 0 < δ := lt_min (hpos a₀) (hpos a₁)
    let v : EuclideanSpace ℝ (A i₀) := PiLp.single 2 a₀ (1 : ℝ) - PiLp.single 2 a₁ (1 : ℝ)
    let w : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i)) := PiLp.single 2 i₀ v
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hv0 : (0 : ℝ) = (w i₀) a₀ := by rw [h0]; simp
      simp [w, v, hne.symm] at hv0
    have hmem_pm : ∀ s ∈ ({1, -1} : Set ℝ), xStar + (δ / 2) • (s • w) ∈ G.feasibleSet := by
      intro s hs; rw [ContinuousGame.mem_feasibleSet_iff]; intro i; rw [hX i, mem_simplexSet_iff]
      by_cases hi : i = i₀
      · subst hi
        have hsum_v : ∑ a : A i, v a = 0 := by
          simp [v, Finset.sum_sub_distrib, PiLp.single_apply]
        have hx_mem := mem_simplexSet_iff.mp hmem_i₀
        refine ⟨fun a ↦ ?_, ?_⟩
        · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
            PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
          simp only [w, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul]
          have hva : |v a| ≤ 1 := by
            simp only [v, PiLp.sub_apply, PiLp.ofLp_single, Pi.single_apply]
            split_ifs with ha0 ha1 <;> norm_num
          have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
          have hmul : |(δ / 2) * (s * v a)| ≤ δ / 2 := by
            rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos (half_pos hδ)]
            exact mul_le_of_le_one_right (half_pos hδ).le hva
          by_cases ha0 : a = a₀
          · subst ha0; linarith [(abs_le.mp hmul).1, min_le_left (xStar i a) (xStar i a₁)]
          · by_cases ha1 : a = a₁
            · subst ha1; linarith [(abs_le.mp hmul).1, min_le_right (xStar i a₀) (xStar i a)]
            · have hv0 : v a = 0 := by simp [v, ha0, ha1]
              rw [hv0, mul_zero, mul_zero, add_zero]; exact hx_mem.1 a
        · calc ∑ a : A i, (xStar + (δ / 2) • (s • w)) i a
              = ∑ a : A i, xStar i a + (δ / 2) * s * ∑ a : A i, v a := by
                simp only [PiLp.add_apply, PiLp.smul_apply, w, PiLp.ofLp_single,
                  Pi.single_eq_same, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
            _ = 1 := by rw [hsum_v, mul_zero, add_zero, hx_mem.2]
      · simpa [hX i, w, hi] using ContinuousGame.mem_feasibleSet_iff.mp hrob.mem_feasibleSet i
    have htc1 : w ∈ tangentCone G.feasibleSet xStar := mem_tangentCone_iff.mpr
      (subset_closure ⟨δ / 2, half_pos hδ, by simpa using hmem_pm 1 (Or.inl rfl)⟩)
    have htc2 : -w ∈ tangentCone G.feasibleSet xStar := mem_tangentCone_iff.mpr
      (subset_closure ⟨δ / 2, half_pos hδ, by simpa using hmem_pm (-1) (Or.inr rfl)⟩)
    have h1 := G.inner_neg_of_isStrategicallyRobust hrob htc1 hw_ne
    have h2 := G.inner_neg_of_isStrategicallyRobust hrob htc2 (neg_ne_zero.mpr hw_ne)
    rw [inner_neg_right] at h2; linarith
  have hact_fin : ∃ i₀ : Fin N,
      (activeCoords ((Φ xStar) i₀).ofLp \
        identZeroCoords (polyhedralSet (simplexMatrix (d i₀)) simplexRhs)).Nonempty := by
    rcases hzero_coord with ⟨i₀, a₀, ha₀⟩
    refine ⟨i₀, σ i₀ a₀, Finset.mem_sdiff.mpr ⟨(mem_activeCoords_iff _ _).mpr ?_,
      identZeroCoords_simplex _⟩⟩
    change finCardEquiv (σ i₀) (xStar i₀) (σ i₀ a₀) = 0
    rw [finCardEquiv_apply, (σ i₀).symm_apply_apply]; exact ha₀
  let R_base := Regularizer.pi fun i ↦ entropicRegularizer (A := Fin (d i))
  have hset : G_fin.feasibleSet = {x | ∀ i, x i ∈ simplexSet (Fin (d i))} :=
    Set.ext fun _ ↦ ContinuousGame.mem_feasibleSet_iff
  have hfun : (fun x : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))) ↦
      ∑ i, decomposableReg entropicKernel (d i) (x i)) = (R_base : _ → ℝ) := funext fun x ↦ by
    dsimp only [R_base]; rw [Regularizer.pi_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [decomposableReg_apply, entropicRegularizer_apply]
      exact Finset.sum_congr rfl fun a _ ↦ entropicKernel_apply _
  let R_fin : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G_fin.feasibleSet :=
    { toFun := fun x ↦ ∑ i, decomposableReg entropicKernel (d i) (x i)
      modulus := R_base.modulus, modulus_pos := R_base.modulus_pos
      nonempty := G_fin.nonempty_feasibleSet, isCompact := G_fin.isCompact_feasibleSet
      continuousOn := (R_base.continuousOn.mono (le_of_eq hset)).congr fun x _ ↦ congrFun hfun x
      strongConvexOn := ⟨G_fin.convex_feasibleSet, fun x hx y hy a b' ha hb hab ↦ by
        have hsc := R_base.strongConvexOn.2 (hset ▸ hx) (hset ▸ hy) ha hb hab
        change R_base (a • x + b' • y) ≤
          a • R_base x + b' • R_base y - a * b' * (R_base.modulus / 2 * ‖x - y‖ ^ 2) at hsc
        simpa only [← hfun] using hsc⟩ }
  have hR_fin_eq : ∀ y', R_fin.mirrorMap y' = WithLp.toLp 2 fun i ↦ logitMap (y' i) := fun y' ↦ by
    rw [R_fin.eq_mirrorMap_iff_mem_regSubdiff, mem_regSubdiff_iff]
    have hsub := mem_regSubdiff_iff.mp (R_base.mirrorMap_mem_regSubdiff y')
    have hpi : R_base.mirrorMap y' = WithLp.toLp 2 fun i ↦ logitMap (y' i) := by
      rw [Regularizer.mirrorMap_pi]; exact PiLp.ext fun i ↦ mirrorMap_entropicRegularizer (y' i)
    rw [hpi] at hsub; refine ⟨hset ▸ hsub.1, fun x' hx' ↦ ?_⟩
    have h := hsub.2 x' (hset ▸ hx')
    change R_base _ + _ ≤ R_base x' at h; rwa [← congrFun hfun _, ← congrFun hfun x'] at h
  obtain ⟨k_lo, hk_lo, c_lo, hc_lo, K, hK, c, hc, hunif⟩ :=
    uniform_two_sided_rate_of_tendsto_and_sublinear_err G_fin (fun i ↦ simplexMatrix (d i))
      (fun _ ↦ simplexRhs) hX_fin entropicKernel rightSlope_entropicKernel
      (R := R_fin) (fun _ _ ↦ rfl) hrob_fin hact_fin hγ
  refine ⟨k_lo * Real.exp (-1), by positivity, c_lo, hc_lo, K * Real.exp (-1), by positivity,
    c, hc, fun y err hy_rec hx_lim herr ↦ ?_⟩
  have hmir_eq : ∀ n,
      R_fin.mirrorMap (Φ (y n)) = Φ (WithLp.toLp 2 fun i ↦ logitMap (y n i)) := fun n ↦ by
    rw [hR_fin_eq]; exact PiLp.ext fun i ↦ (logitMap_finCardEquiv (σ i) (y n i)).symm
  have hrec_fin : ∀ n, Φ (y (n + 1)) =
      Φ (y n) + γ • (G_fin.payField (R_fin.mirrorMap (Φ (y n))) + Φ (err n)) := fun n ↦ by
    rw [hmir_eq, hpf_fin, Φ.symm_apply_apply, hy_rec n, map_add, map_smul, map_add]
  have hlim_fin :
      Filter.Tendsto (fun n ↦ R_fin.mirrorMap (Φ (y n))) Filter.atTop (𝓝 (Φ xStar)) :=
    ((Φ.continuous.tendsto xStar).comp hx_lim).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [hmir_eq]
  have herr_fin : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Φ (err k))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_smul, map_sum, map_zero] using
      (Φ.continuous.tendsto 0).comp herr
  filter_upwards [hunif (fun n ↦ Φ (y n)) (fun n ↦ Φ (err n)) hrec_fin hlim_fin herr_fin]
    with n ⟨hlo, hup⟩
  rw [hmir_eq, ← map_sub, Φ.norm_map, rateFun_entropicKernel] at hlo hup
  have hsplit : ∀ r : ℝ, Real.exp (r - 1) = Real.exp (-1) * Real.exp r := fun r ↦ by
    rw [sub_eq_add_neg, add_comm, Real.exp_add]
  rw [hsplit (-c_lo * (n : ℝ))] at hlo; rw [hsplit (-c * (n : ℝ))] at hup
  exact ⟨by linarith, by linarith⟩

/-- Exponential-weights simplex rate specialization (`ex:logit` Remark): on a product of
simplices `∏ i, simplexSet (A i)` with at least one nontrivial action space
(`2 ≤ Fintype.card (A i)`), any convergent FTRL trajectory under sublinear cumulative error toward
a strategically robust equilibrium `xStar` satisfies
`k₁ * exp (-c₁ * n) ≤ ‖x_n - xStar‖ ≤ K₂ * exp (-c₂ * n)`. -/
theorem ContinuousGame.exists_exp_rate_of_simplex_logit
    {N : ℕ} {A : Fin N → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (A i)))
    (hX : ∀ i, G.X i = simplexSet (A i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))}
    (hrob : G.IsStrategicallyRobust xStar)
    (hcard : ∃ i : Fin N, 2 ≤ Fintype.card (A i))
    {γ : ℝ} (hγ : 0 < γ)
    {y err : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))}
    (hy_rec : ∀ n,
      y (n + 1) = y n + γ • (G.payField (WithLp.toLp 2 fun i ↦ logitMap (y n i)) + err n))
    (hx_lim : Filter.Tendsto (fun n ↦ WithLp.toLp 2 fun i ↦ logitMap (y n i))
      Filter.atTop (𝓝 xStar))
    (herr : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k)
      Filter.atTop (𝓝 0)) :
    ∃ k₁ > 0, ∃ c₁ > 0, ∃ K₂ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      k₁ * Real.exp (-c₁ * (n : ℝ)) ≤ ‖(WithLp.toLp 2 fun i ↦ logitMap (y n i)) - xStar‖ ∧
        ‖(WithLp.toLp 2 fun i ↦ logitMap (y n i)) - xStar‖ ≤ K₂ * Real.exp (-c₂ * (n : ℝ)) := by
  obtain ⟨k₁, hk₁, c₁, hc₁, K₂, hK₂, c₂, hc₂, hunif⟩ :=
    simplex_logit_uniform_core G hX hrob hcard hγ
  exact ⟨k₁, hk₁, c₁, hc₁, K₂, hK₂, c₂, hc₂, hunif y err hy_rec hx_lim herr⟩

/-- Stochastic almost-sure exponential-weights simplex rate (`ex:logit` Remark). -/
theorem ContinuousGame.ae_exp_rate_of_tendsto_simplex_logit
    {N : ℕ} {A : Fin N → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (A i)))
    (hX : ∀ i, G.X i = simplexSet (A i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))}
    (hrob : G.IsStrategicallyRobust xStar)
    (hcard : ∃ i : Fin N, 2 ≤ Fintype.card (A i))
    {γ : ℝ} (hγ : 0 < γ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {y err : ℕ → Ω → PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))}
    (hy_rec : ∀ᵐ ω ∂P, ∀ n, y (n + 1) ω =
      y n ω + γ • (G.payField (WithLp.toLp 2 fun i ↦ logitMap (y n ω i)) + err n ω))
    (h_noise : ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err k ω)
        Filter.atTop (𝓝 0)) :
    ∃ k₁ > 0, ∃ c₁ > 0, ∃ K₂ > 0, ∃ c₂ > 0, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ WithLp.toLp 2 fun i ↦ logitMap (y n ω i))
        Filter.atTop (𝓝 xStar) →
      ∀ᶠ n : ℕ in Filter.atTop,
        k₁ * Real.exp (-c₁ * (n : ℝ)) ≤
          ‖(WithLp.toLp 2 fun i ↦ logitMap (y n ω i)) - xStar‖ ∧
        ‖(WithLp.toLp 2 fun i ↦ logitMap (y n ω i)) - xStar‖ ≤ K₂ * Real.exp (-c₂ * (n : ℝ)) := by
  obtain ⟨k₁, hk₁, c₁, hc₁, K₂, hK₂, c₂, hc₂, hunif⟩ :=
    simplex_logit_uniform_core G hX hrob hcard hγ
  exact ⟨k₁, hk₁, c₁, hc₁, K₂, hK₂, c₂, hc₂,
    hy_rec.mp (h_noise.mono fun ω hn hr hl ↦ hunif (y · ω) (err · ω) hr hl hn)⟩

/-- End-to-end almost-sure polyhedral decomposable convergence rate for `FTRL` with `SFO` feedback
(`thm:rate`): under conditional sub-Gaussian martingale-difference noise `IsCondSubGaussianNoise`,
there exist deterministic constants `K > 0`, `c > 0` such that almost surely whenever
`sfoPlay → xStar`, `‖sfoPlay n ω - xStar‖ ≤ K * θ.rateFun (-c * n)` eventually. -/
theorem ae_rate_sfoPlay_of_polyhedral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b_rhs : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b_rhs i)) (θ : DecomposableKernel)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hrob : G.IsStrategicallyRobust xStar)
    {ℱ : Filtration ℕ mΩ} {σ : ℝ}
    {U : ℕ → Ω → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hU : IsCondSubGaussianNoise σ U ℱ P)
    {γ : ℝ} (hγ : 0 < γ) (y₀ : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) :
    ∃ K > 0, ∃ c > 0, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ sfoPlay G R γ U y₀ n ω) Filter.atTop (𝓝 xStar) →
      ∀ᶠ n : ℕ in Filter.atTop,
        ‖sfoPlay G R γ U y₀ n ω - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  simpa only [sfoPlay_def] using
    G.ae_rate_of_tendsto_and_sublinear_noise A b_rhs hX θ hR hrob hγ
      (y := sfoDual G R γ U y₀) (err := U)
      (.of_forall fun ω n ↦ sfoDual_succ G R γ U y₀ n ω)
      (ae_tendsto_inv_smul_sum_eq_zero hU)

/-- End-to-end steep two-sided almost-sure polyhedral convergence rate for `FTRL` with `SFO`
feedback (`thm:rate`). -/
theorem ae_two_sided_rate_sfoPlay_of_polyhedral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b_rhs : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b_rhs i))
    (θ : DecomposableKernel) (hbot : θ.rightSlope = ⊥)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hrob : G.IsStrategicallyRobust xStar)
    (hact : ∃ i₀ : Fin N,
      (activeCoords (xStar i₀).ofLp \ identZeroCoords (polyhedralSet (A i₀) (b_rhs i₀))).Nonempty)
    {ℱ : Filtration ℕ mΩ} {σ : ℝ}
    {U : ℕ → Ω → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hU : IsCondSubGaussianNoise σ U ℱ P)
    {γ : ℝ} (hγ : 0 < γ) (y₀ : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) :
    ∃ k_lo > 0, ∃ c_lo > 0, ∃ K > 0, ∃ c > 0, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ sfoPlay G R γ U y₀ n ω) Filter.atTop (𝓝 xStar) →
      ∀ᶠ n : ℕ in Filter.atTop,
        k_lo * θ.rateFun (-c_lo * (n : ℝ)) ≤ ‖sfoPlay G R γ U y₀ n ω - xStar‖ ∧
        ‖sfoPlay G R γ U y₀ n ω - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) := by
  simpa only [sfoPlay_def] using
    G.ae_two_sided_rate_of_tendsto_and_sublinear_noise A b_rhs hX θ hbot hR hrob hact hγ
      (y := sfoDual G R γ U y₀) (err := U)
      (.of_forall fun ω n ↦ sfoDual_succ G R γ U y₀ n ω)
      (ae_tendsto_inv_smul_sum_eq_zero hU)

/-- End-to-end almost-sure exponential-weights simplex convergence rate for `FTRL` with `SFO`
feedback (`thm:rate` + `ex:logit` Remark). -/
theorem ae_exp_rate_sfoPlay_of_simplex_logit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {A : Fin N → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (A i)))
    (hX : ∀ i, G.X i = simplexSet (A i))
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, entropicRegularizer (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))}
    (hrob : G.IsStrategicallyRobust xStar)
    (hcard : ∃ i : Fin N, 2 ≤ Fintype.card (A i))
    {ℱ : Filtration ℕ mΩ} {σ : ℝ}
    {U : ℕ → Ω → PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))}
    (hU : IsCondSubGaussianNoise σ U ℱ P)
    {γ : ℝ} (hγ : 0 < γ) (y₀ : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))) :
    ∃ k₁ > 0, ∃ c₁ > 0, ∃ K₂ > 0, ∃ c₂ > 0, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ sfoPlay G R γ U y₀ n ω) Filter.atTop (𝓝 xStar) →
      ∀ᶠ n : ℕ in Filter.atTop,
        k₁ * Real.exp (-c₁ * (n : ℝ)) ≤ ‖sfoPlay G R γ U y₀ n ω - xStar‖ ∧
        ‖sfoPlay G R γ U y₀ n ω - xStar‖ ≤ K₂ * Real.exp (-c₂ * (n : ℝ)) := by
  let R_base := Regularizer.pi fun i ↦ entropicRegularizer (A := A i)
  have hset : G.feasibleSet = {x | ∀ i, x i ∈ simplexSet (A i)} :=
    Set.ext fun x ↦ by simp only [ContinuousGame.mem_feasibleSet_iff, hX, Set.mem_ofPred_eq]
  have hR_mir : ∀ y : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i)),
      R.mirrorMap y = WithLp.toLp 2 fun i ↦ logitMap (y i) := fun y ↦ by
    rw [R.eq_mirrorMap_iff_mem_regSubdiff, mem_regSubdiff_iff]
    have hsub := mem_regSubdiff_iff.mp (R_base.mirrorMap_mem_regSubdiff y)
    have hpi : R_base.mirrorMap y = WithLp.toLp 2 fun i ↦ logitMap (y i) := by
      rw [Regularizer.mirrorMap_pi]
      exact PiLp.ext fun i ↦ mirrorMap_entropicRegularizer (y i)
    rw [hpi] at hsub
    have hmem : (WithLp.toLp 2 fun i ↦ logitMap (y i)) ∈ G.feasibleSet := hset ▸ hsub.1
    refine ⟨hmem, fun x' hx' ↦ ?_⟩
    have h := hsub.2 x' (hset ▸ hx')
    change R_base _ + _ ≤ R_base x' at h
    rw [hR _ hmem, hR _ hx']
    simpa only [R_base, Regularizer.pi_apply] using h
  have hplay : ∀ n ω,
      (WithLp.toLp 2 fun i ↦ logitMap (sfoDual G R γ U y₀ n ω i)) = sfoPlay G R γ U y₀ n ω :=
    fun n ω ↦ by rw [← hR_mir, sfoPlay_def]
  have hrec : ∀ᵐ ω ∂P, ∀ n, sfoDual G R γ U y₀ (n + 1) ω = sfoDual G R γ U y₀ n ω +
      γ • (G.payField (WithLp.toLp 2 fun i ↦ logitMap (sfoDual G R γ U y₀ n ω i)) + U n ω) :=
    .of_forall fun ω n ↦ by rw [sfoDual_succ, hR_mir]
  simpa only [hplay] using G.ae_exp_rate_of_tendsto_simplex_logit hX hrob hcard hγ hrec
    (ae_tendsto_inv_smul_sum_eq_zero hU)

/-- Sample-path remark witness on `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ gaussianReal 0 1))`:
under i.i.d. standard Gaussian FTRL noise on a strategically robust 2-action simplex game,
exponential-weights iterates converge almost surely to `xStar` at rate `exp(-Θ(n))`, yet there
exists a deterministic null-measure sample path `ω₀ : ℕ → ℝ` for which `x n (ω₀) → xStar` while
failing every exponential upper bound `K * exp (-c * n)`. -/
theorem exists_sample_path_tendsto_logit_not_exp_rate :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    ∃ (G : ContinuousGame 1 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))
      (xStar : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))
      (y : (ℕ → ℝ) → ℕ → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))
      (err : ℝ → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))),
      (∀ i, G.X i = simplexSet (Fin 2)) ∧
      G.IsStrategicallyRobust xStar ∧
      (∀ ω n, y ω (n + 1) =
        y ω n + (1 : ℝ) • (G.payField (WithLp.toLp 2 fun i ↦ logitMap (y ω n i)) + err (ω n))) ∧
      (∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ WithLp.toLp 2 fun i ↦ logitMap (y ω n i))
        Filter.atTop (𝓝 xStar)) ∧
      (∃ k₁ > 0, ∃ c₁ > 0, ∃ K₂ > 0, ∃ c₂ > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
        k₁ * Real.exp (-c₁ * (n : ℝ)) ≤
          ‖(WithLp.toLp 2 fun i ↦ logitMap (y ω n i)) - xStar‖ ∧
        ‖(WithLp.toLp 2 fun i ↦ logitMap (y ω n i)) - xStar‖ ≤
          K₂ * Real.exp (-c₂ * (n : ℝ))) ∧
      (∃ ω₀ : ℕ → ℝ,
        Filter.Tendsto (fun n ↦ WithLp.toLp 2 fun i ↦ logitMap (y ω₀ n i))
          Filter.atTop (𝓝 xStar) ∧
        ∀ K > 0, ∀ c > 0, ¬ ∀ᶠ n : ℕ in Filter.atTop,
          ‖(WithLp.toLp 2 fun i ↦ logitMap (y ω₀ n i)) - xStar‖ ≤
            K * Real.exp (-c * (n : ℝ))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let G : ContinuousGame 1 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) :=
    { X := fun _ ↦ simplexSet (Fin 2)
      nonempty_X := fun _ ↦ simplexSet_nonempty
      isCompact_X := fun _ ↦ isCompact_simplexSet
      convex_X := fun _ ↦ convex_simplexSet
      u := fun _ x ↦ x 0 0
      contDiff_u := fun _ ↦
        (contDiff_coord_proj (ι := Fin 2) 0).comp (contDiff_coord_proj (ι := Fin 1) 0) }
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let xStar : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 fun _ ↦ e0
  let L_err : ℝ →L[ℝ] PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![0, 1])
  let err : ℝ → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) := fun z ↦ L_err z
  let y : (ℕ → ℝ) → ℕ → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) := fun ω n ↦
    WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![((n : ℝ)), ∑ k ∈ Finset.range n, ω k]
  have hxStar_mem : xStar ∈ G.feasibleSet := by
    simp only [ContinuousGame.mem_feasibleSet_iff, G, mem_simplexSet_iff]
    exact fun _ ↦ ⟨fun j ↦ by fin_cases j <;> simp [xStar, e0],
      by simp [xStar, e0, Fin.sum_univ_two]⟩
  have hpf_const : ∀ x, G.payField x = xStar := fun x ↦ by
    refine PiLp.ext fun i ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [G.payField_apply, ContinuousGame.payFieldCoord_def]
    have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ G.u 0 (updateProfile x 0 z)) =
        fun z ↦ 1 * ⟪e0, z - 0⟫_ℝ := by
      ext z; simp [G, e0, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hfn, (hasGradientAt_linear_inner e0 0 (x 0) 1).gradient, one_smul]
  have hrob : G.IsStrategicallyRobust xStar := by
    have htfae : G.IsStrategicallyRobust xStar ↔
        ∃ c > 0, ∀ d ∈ tangentCone G.feasibleSet xStar, ⟪G.payField xStar, d⟫_ℝ ≤ -c * ‖d‖ :=
      (G.isStrategicallyRobust_tfae hxStar_mem).out 1 2
    rw [htfae]
    refine ⟨1 / Real.sqrt 2, by positivity, fun d hd ↦ ?_⟩
    have hclosed : IsClosed {w : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) |
        ⟪G.payField xStar, w⟫_ℝ ≤ -(1 / Real.sqrt 2) * ‖w‖} :=
      isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
    have hray : {w | ∃ t : ℝ, 0 < t ∧ xStar + t • w ∈ G.feasibleSet} ⊆
        {w | ⟪G.payField xStar, w⟫_ℝ ≤ -(1 / Real.sqrt 2) * ‖w‖} := by
      rintro w ⟨t, ht, hmem⟩
      have hs0 := ContinuousGame.mem_feasibleSet_iff.mp hmem 0
      dsimp only [G] at hs0; rw [mem_simplexSet_iff] at hs0
      have h0_nn : 0 ≤ (xStar + t • w) 0 1 := hs0.1 1
      have hsum1 : (xStar + t • w) 0 0 + (xStar + t • w) 0 1 = 1 := by
        simpa [Fin.sum_univ_two] using hs0.2
      have hsum_w : w 0 0 + w 0 1 = 0 := by
        have h1 : (1 : ℝ) + t * w 0 0 + t * w 0 1 = 1 := by simpa [xStar, e0] using hsum1
        exact (mul_eq_zero.mp (by linarith : t * (w 0 0 + w 0 1) = 0)).resolve_left ht.ne'
      have hw1_nn : 0 ≤ w 0 1 :=
        nonneg_of_mul_nonneg_right (by simpa [xStar, e0] using h0_nn) ht
      have hw0_eq : w 0 0 = -w 0 1 := eq_neg_of_add_eq_zero_left hsum_w
      have hnorm : ‖w‖ = Real.sqrt 2 * w 0 1 := by
        have hsq : ‖w‖ ^ 2 = (Real.sqrt 2 * w 0 1) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, hw0_eq, neg_sq]
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
        exact (sq_eq_sq₀ (norm_nonneg w) (by positivity)).mp hsq
      have hinner : ⟪G.payField xStar, w⟫_ℝ = -(w 0 1) := by
        rw [hpf_const, PiLp.inner_apply, Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_two]
        simp [xStar, e0, hw0_eq]
      change ⟪G.payField xStar, w⟫_ℝ ≤ -(1 / Real.sqrt 2) * ‖w‖
      rw [hinner, hnorm, neg_mul, ← mul_assoc, one_div,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_mul]
    rw [mem_tangentCone_iff] at hd
    exact hclosed.closure_subset_iff.mpr hray hd
  have hrec : ∀ ω n, y ω (n + 1) = y ω n +
      (1 : ℝ) • (G.payField (WithLp.toLp 2 fun i ↦ logitMap (y ω n i)) + err (ω n)) :=
    fun ω n ↦ PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
      fin_cases i; fin_cases j <;> simp [y, hpf_const, xStar, e0, err, L_err, Finset.sum_range_succ]
  have hslln : ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ω k)
      Filter.atTop (𝓝 0) := by
    simpa [integral_id_gaussianReal] using TauCeti.Probability.strong_law_ae_infinitePi
      (gaussianReal 0 1) ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hnoise_ae : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, err (ω k)) Filter.atTop (𝓝 0) :=
    hslln.mono fun ω hω ↦ by
      simpa only [Function.comp_def, map_zero, map_smul, map_sum] using
        (L_err.continuous.tendsto 0).comp hω
  have hconv_of_diff : ∀ ω : ℕ → ℝ,
      Filter.Tendsto (fun n : ℕ ↦ (y ω n 0 0) - (y ω n 0 1)) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n ↦ WithLp.toLp 2 fun i ↦ logitMap (y ω n i))
        Filter.atTop (𝓝 xStar) := by
    intro ω hdiff
    have hexp_lim :
        Filter.Tendsto (fun n ↦ Real.exp (-((y ω n 0 0) - (y ω n 0 1)))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiff)
    have hcoord1 : Filter.Tendsto (fun n ↦ logitMap (y ω n 0) 1) Filter.atTop (𝓝 0) := by
      have heq : (fun n ↦ logitMap (y ω n 0) 1) =
          fun n ↦ Real.exp (-((y ω n 0 0) - (y ω n 0 1))) /
            (1 + Real.exp (-((y ω n 0 0) - (y ω n 0 1)))) := by
        ext n; have ha_pos : 0 < Real.exp (y ω n 0 0) := Real.exp_pos _
        rw [logitMap_apply, Fin.sum_univ_two]
        have h1 : Real.exp (y ω n 0 1) =
            Real.exp (y ω n 0 0) * Real.exp (-((y ω n 0 0) - (y ω n 0 1))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1]; field_simp [ha_pos.ne']
      rw [heq]; convert hexp_lim.div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hexp_lim) (by norm_num) using 1; norm_num
    have hcoord0 : Filter.Tendsto (fun n ↦ logitMap (y ω n 0) 0) Filter.atTop (𝓝 1) := by
      have heq : (fun n ↦ logitMap (y ω n 0) 0) = fun n ↦ 1 - logitMap (y ω n 0) 1 := by
        ext n; have hmem := (mem_simplexSet_iff.mp (logitMap_mem_simplexSet (y ω n 0))).2
        linarith [show logitMap (y ω n 0) 0 + logitMap (y ω n 0) 1 = 1 by
          simpa [Fin.sum_univ_two] using hmem]
      rw [heq]; simpa using tendsto_const_nhds.sub hcoord1
    have h0_lim : Filter.Tendsto (fun n ↦ logitMap (y ω n 0)) Filter.atTop (𝓝 e0) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun j ↦ by
          fin_cases j
          · change Filter.Tendsto (fun n ↦ logitMap (y ω n 0) 0) Filter.atTop (𝓝 (e0 0))
            rw [show e0 0 = 1 by simp [e0]]; exact hcoord0
          · change Filter.Tendsto (fun n ↦ logitMap (y ω n 0) 1) Filter.atTop (𝓝 (e0 1))
            rw [show e0 1 = 0 by simp [e0]]; exact hcoord1)
    exact (PiLp.continuous_toLp 2
        (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact h0_lim)
  have hlim_ae : ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ WithLp.toLp 2 fun i ↦ logitMap (y ω n i))
        Filter.atTop (𝓝 xStar) := by
    filter_upwards [hslln] with ω hω
    refine hconv_of_diff ω ?_
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / 2 ≤ y ω n 0 0 - y ω n 0 1 := by
      filter_upwards [hω.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)),
        Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul] at hn
      have h1 := mul_lt_mul_of_pos_left (abs_lt.mp hn).2 hn_pos
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h1
      change (n : ℝ) / 2 ≤ (n : ℝ) - ∑ k ∈ Finset.range n, ω k; linarith
    exact Filter.tendsto_atTop_mono' _ hev
      ((tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)).congr
        fun n ↦ by ring)
  obtain ⟨k₁, hk₁, c₁, hc₁, K₂, hK₂, c₂, hc₂, hae_rate⟩ :=
    G.ae_exp_rate_of_tendsto_simplex_logit (fun _ ↦ rfl) hrob ⟨0, by norm_num⟩ zero_lt_one
      (y := fun n ω ↦ y ω n) (err := fun n ω ↦ err (ω n)) (Eventually.of_forall hrec) hnoise_ae
  have hae_both : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
      k₁ * Real.exp (-c₁ * (n : ℝ)) ≤ ‖(WithLp.toLp 2 fun i ↦ logitMap (y ω n i)) - xStar‖ ∧
      ‖(WithLp.toLp 2 fun i ↦ logitMap (y ω n i)) - xStar‖ ≤ K₂ * Real.exp (-c₂ * (n : ℝ)) :=
    hae_rate.mp (hlim_ae.mono fun _ hlim hrate ↦ hrate hlim)
  let ω₀ : ℕ → ℝ := fun n ↦ 1 - (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1))
  have hω₀_sum : ∀ n : ℕ, ∑ k ∈ Finset.range n, ω₀ k = (n : ℝ) - Real.log ((n : ℝ) + 1) := by
    intro n
    have htele : ∑ k ∈ Finset.range n, (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) =
        Real.log ((n : ℝ) + 1) - Real.log (1 : ℝ) := by
      simpa [add_assoc, Nat.cast_add, Nat.cast_one, one_add_one_eq_two, zero_add] using
        Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) n
    simp only [ω₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, htele, Real.log_one, sub_zero]
  have hω₀_lim :
      Filter.Tendsto (fun n ↦ WithLp.toLp 2 fun i ↦ logitMap (y ω₀ n i))
        Filter.atTop (𝓝 xStar) := by
    refine hconv_of_diff ω₀ ?_
    have heq : (fun n : ℕ ↦ y ω₀ n 0 0 - y ω₀ n 0 1) =
        fun n : ℕ ↦ Real.log ((n : ℝ) + 1) := by
      ext n; change (n : ℝ) - ∑ k ∈ Finset.range n, ω₀ k = _; rw [hω₀_sum]; ring
    rw [heq]
    exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hω₀_not_exp : ∀ K > 0, ∀ c > 0, ¬ ∀ᶠ n : ℕ in Filter.atTop,
      ‖(WithLp.toLp 2 fun i ↦ logitMap (y ω₀ n i)) - xStar‖ ≤ K * Real.exp (-c * (n : ℝ)) := by
    intro K hK c hc hbd
    have hlower : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤
        ‖(WithLp.toLp 2 fun i ↦ logitMap (y ω₀ n i)) - xStar‖ := fun n ↦ by
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have ha_pos : 0 < Real.exp (n : ℝ) := Real.exp_pos _
      have hcoord : logitMap (y ω₀ n 0) 1 = 1 / ((n : ℝ) + 2) := by
        rw [logitMap_apply, Fin.sum_univ_two]
        change Real.exp (∑ k ∈ Finset.range n, ω₀ k) /
            (Real.exp (n : ℝ) + Real.exp (∑ k ∈ Finset.range n, ω₀ k)) = 1 / ((n : ℝ) + 2)
        rw [hω₀_sum, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hn1_pos]
        field_simp [ha_pos.ne', hn1_pos.ne']; ring
      have hle := PiLp.norm_apply_le ((WithLp.toLp 2 fun i ↦ logitMap (y ω₀ n i)) - xStar) 0
      have hle2 : |logitMap (y ω₀ n 0) 1 - xStar 0 1| ≤
          ‖(WithLp.toLp 2 fun i ↦ logitMap (y ω₀ n i)) 0 - xStar 0‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le ((WithLp.toLp 2 fun i ↦ logitMap (y ω₀ n i)) 0 - xStar 0) 1
      have habs : 1 / ((n : ℝ) + 2) ≤ |logitMap (y ω₀ n 0) 1 - xStar 0 1| := by
        rw [show xStar 0 1 = 0 by simp [xStar, e0], sub_zero, hcoord, abs_of_pos (by positivity)]
      exact habs.trans (hle2.trans hle)
    have hprod_le : ∀ᶠ n : ℕ in Filter.atTop,
        1 ≤ K * (((n : ℝ) + 2) * Real.exp (-c * (n : ℝ))) := by
      filter_upwards [hbd] with n hn
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left ((hlower n).trans hn) hn2_pos.le
      rw [one_div, mul_inv_cancel₀ hn2_pos.ne'] at h2; linarith
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ K * (((n : ℝ) + 2) * Real.exp (-c * (n : ℝ))))
        Filter.atTop (𝓝 0) := by
      have hmain := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        ((tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (2 : ℝ)))).const_mul_atTop hc)
      have heq : (fun n : ℕ ↦ K * (((n : ℝ) + 2) * Real.exp (-c * (n : ℝ)))) =
          fun n : ℕ ↦ (K * c⁻¹ * Real.exp (2 * c)) *
            ((c * ((n : ℝ) + 2)) ^ 1 * Real.exp (-(c * ((n : ℝ) + 2)))) := by
        ext n; have hexp : Real.exp (2 * c) * Real.exp (-(c * ((n : ℝ) + 2))) =
            Real.exp (-c * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        rw [pow_one, ← hexp]; field_simp [hc.ne']
      rw [heq]; simpa using hmain.const_mul (K * c⁻¹ * Real.exp (2 * c))
    linarith [ge_of_tendsto htend0 hprod_le]
  exact ⟨G, xStar, y, err, fun _ ↦ rfl, hrob, hrec, hlim_ae,
    ⟨k₁, hk₁, c₁, hc₁, K₂, hK₂, c₂, hc₂, hae_both⟩, ⟨ω₀, hω₀_lim, hω₀_not_exp⟩⟩

end MultiPlayerAndStochastic

end Papers.arxiv_2512_08138
