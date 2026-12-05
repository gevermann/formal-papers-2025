module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Papers.arxiv_2504_05819.FunctionalCarrier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Fréchet Taylor Expansion and Smoothness Remainder Bounds

This module formalizes the univariate directional slice
$\tilde{g}(\lambda) = g(\lambda y + (1 - \lambda) x)$, the unit-sphere representation of
multilinear Fréchet derivative norms $\|g^{(k)}(y; \cdot)\|$, the $K$-th order Fréchet Taylor
expansion, and the smoothness remainder upper bound on $\mathcal{N}(x, \delta)$.

## Main declarations

* `Papers.arxiv_2504_05819.directionalSlice`: affine slice $\tilde{g}(t) = g(t y + (1 - t) x)$.
* `Papers.arxiv_2504_05819.norm_iteratedFDeriv_eq_sSup_unit`: unit-sphere supremum formula for
  `‖iteratedFDeriv ℝ k g y‖`.
* `Papers.arxiv_2504_05819.smoothRemainder`: smoothness Taylor remainder
  $\mathcal{R}_S^{(K)}(x, y)$.
* `Papers.arxiv_2504_05819.abs_smoothRemainder_le_of_bound`: bound on
  $|\mathcal{R}_S^{(K)}(x, y)|$ under a uniform bound `M` on `localBall x δ`.
* `Papers.arxiv_2504_05819.abs_smoothRemainder_le_sSup`: bound on $|\mathcal{R}_S^{(K)}(x, y)|$
  in terms of the supremum of `‖iteratedFDeriv ℝ K g z‖` over `localBall x δ`.

## Source correspondence

* Section 2 (`main.tex`, lines 112–120): `directionalSlice`, `norm_iteratedFDeriv_eq_sSup_unit`,
  `smoothRemainder`, `apply_eq_sum_iteratedFDeriv_add_smoothRemainder`,
  `abs_smoothRemainder_le_of_bound`, `abs_smoothRemainder_le_sSup`.
-/

public section

noncomputable section

open Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff BigOperators

namespace Papers.arxiv_2504_05819

section FrechetTaylor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One-dimensional affine slice $\tilde{g}(t) = g(t y + (1 - t) x)$ interpolating from `x` at
`t = 0` to `y` at `t = 1`. -/
def directionalSlice (g : H → ℝ) (x y : H) (t : ℝ) : ℝ :=
  g (t • y + (1 - t) • x)

/-- Definitional unfolding of `directionalSlice`. -/
theorem directionalSlice_def (g : H → ℝ) (x y : H) (t : ℝ) :
    directionalSlice g x y t = g (t • y + (1 - t) • x) := by
  rfl

/-- At `t = 0`, `directionalSlice g x y` evaluates to `g x`. -/
@[simp, grind =]
theorem directionalSlice_zero (g : H → ℝ) (x y : H) :
    directionalSlice g x y 0 = g x := by
  simp [directionalSlice]

/-- At `t = 1`, `directionalSlice g x y` evaluates to `g y`. -/
@[simp, grind =]
theorem directionalSlice_one (g : H → ℝ) (x y : H) :
    directionalSlice g x y 1 = g y := by
  simp [directionalSlice]

/-- Rewriting `directionalSlice` in increment form $g(x + t(y - x))$. -/
theorem directionalSlice_eq_add_smul (g : H → ℝ) (x y : H) (t : ℝ) :
    directionalSlice g x y t = g (x + t • (y - x)) := by
  rw [directionalSlice]
  congr 1
  rw [sub_smul, one_smul, smul_sub]
  abel

/-- Operator norm of the $k$-th Fréchet derivative as the supremum over unit vectors. -/
theorem norm_iteratedFDeriv_eq_sSup_unit [Nontrivial H] (g : H → ℝ) (k : ℕ) (y : H) :
    ‖iteratedFDeriv ℝ k g y‖ =
      sSup {|iteratedFDeriv ℝ k g y u| | (u : Fin k → H) (_ : ∀ i, ‖u i‖ = 1)} := by
  let L := iteratedFDeriv ℝ k g y
  change ‖L‖ = sSup {|L u| | (u : Fin k → H) (_ : ∀ i, ‖u i‖ = 1)}
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq (E := H) one_pos.le
  have hne : {|L u| | (u : Fin k → H) (_ : ∀ i, ‖u i‖ = 1)}.Nonempty :=
    ⟨|L (fun _ ↦ v₀)|, fun _ ↦ v₀, fun _ ↦ hv₀, rfl⟩
  have hbdd : BddAbove {|L u| | (u : Fin k → H) (_ : ∀ i, ‖u i‖ = 1)} := by
    refine ⟨‖L‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    calc
      |L u| = ‖L u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ∏ i : Fin k, ‖u i‖ := L.le_opNorm u
      _ = ‖L‖ := by simp [hu]
  refine le_antisymm ?_ (csSup_le hne ?_)
  · refine L.opNorm_le_bound (le_csSup_of_le hbdd ⟨fun _ ↦ v₀, fun _ ↦ hv₀, rfl⟩ (abs_nonneg _)) ?_
    intro m
    by_cases hm : ∃ i, m i = 0
    · obtain ⟨i, hi⟩ := hm
      have hzero : ∏ j : Fin k, ‖m j‖ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [L.map_coord_zero i hi, norm_zero, hzero, mul_zero]
    · push Not at hm
      let u : Fin k → H := fun i ↦ ‖m i‖⁻¹ • m i
      have hu : ∀ i, ‖u i‖ = 1 := fun i ↦ by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hm i))]
      have hm_eq : m = fun i ↦ ‖m i‖ • u i := by
        ext i
        simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hm i))]
      have hLu : ‖L m‖ = (∏ i : Fin k, ‖m i‖) * |L u| := by
        conv_lhs => rw [hm_eq]
        rw [L.map_smul_univ, Real.norm_eq_abs, smul_eq_mul, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ norm_nonneg (m i))]
      rw [hLu, mul_comm]
      gcongr
      exact le_csSup hbdd ⟨u, hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    calc
      |L u| = ‖L u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ∏ i : Fin k, ‖u i‖ := L.le_opNorm u
      _ = ‖L‖ := by simp [hu]

/-- Smoothness Taylor remainder $\mathcal{R}_S^{(K)}(x, y)$ of order `K` around `x` evaluated at
`y`. -/
def smoothRemainder (g : H → ℝ) (K : ℕ) (x y : H) : ℝ :=
  g y - ∑ k ∈ Finset.range K, ((k.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ k g x (fun _ ↦ y - x)

/-- Definitional unfolding of `smoothRemainder`. -/
theorem smoothRemainder_def (g : H → ℝ) (K : ℕ) (x y : H) :
    smoothRemainder g K x y =
      g y - ∑ k ∈ Finset.range K, ((k.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ k g x (fun _ ↦ y - x) :=
  by rfl

/-- At `K = 0`, `smoothRemainder g 0 x y` is simply `g y`. -/
@[simp, grind =]
theorem smoothRemainder_zero (g : H → ℝ) (x y : H) :
    smoothRemainder g 0 x y = g y := by
  simp [smoothRemainder]

/-- Exact Fréchet Taylor decomposition of `g y` around `x` into derivatives up to order `K - 1`
plus `smoothRemainder g K x y`. -/
theorem apply_eq_sum_iteratedFDeriv_add_smoothRemainder (g : H → ℝ) (K : ℕ) (x y : H) :
    g y =
      (∑ k ∈ Finset.range K, ((k.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ k g x (fun _ ↦ y - x)) +
        smoothRemainder g K x y := by
  simp [smoothRemainder]

/-- Local smooth extension agreeing with `g` on a neighborhood of `z`. -/
theorem exists_contDiff_eventuallyEq_of_contDiffAt {g : H → ℝ} {z : H} {m : ℕ}
    (hg : ContDiffAt ℝ m g z) :
    ∃ g' : H → ℝ, ContDiff ℝ m g' ∧ g' =ᶠ[𝓝 z] g := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hg.contDiffOn (m := m) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let φ : ContDiffBump z :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨fun w ↦ φ w * g w, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
    by_cases hw : w ∈ Metric.ball z r
    · exact φ.contDiffAt.mul ((hu_cd w (hball hw)).contDiffAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) hball))
    · have hw_compl : w ∈ (Metric.closedBall z (r / 2))ᶜ := by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
        rw [Metric.mem_ball, not_lt] at hw
        linarith
      have hzero : (fun v ↦ φ v * g v) =ᶠ[𝓝 w] 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hw_compl] with v hv
        have hdist : φ.rOut ≤ dist v z := by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hv
          exact le_of_lt hv
        simp [φ.zero_of_le_dist hdist]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
  · filter_upwards [φ.eventuallyEq_one] with w hw
    simp [hw]

private theorem mem_localBall_segment {x y : H} {δ t : ℝ} (hy : y ∈ localBall x δ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x + t • (y - x) ∈ localBall x δ := by
  rw [mem_localBall_iff] at hy ⊢
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
  rcases le_or_gt 0 δ with hδ | hδ
  · calc
      t * ‖y - x‖ ≤ 1 * δ := by gcongr
      _ = δ := one_mul δ
  · linarith [norm_nonneg (y - x)]

private theorem iteratedFDeriv_comp_add_left {g' : H → ℝ} {m k : ℕ}
    (hg' : ContDiff ℝ m g') (hk : k ≤ m) (x w : H) :
    iteratedFDeriv ℝ k (fun z ↦ g' (x + z)) w = iteratedFDeriv ℝ k g' (x + w) := by
  induction k generalizing w with
  | zero =>
    ext
    simp
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    have hfun : iteratedFDeriv ℝ k (fun z ↦ g' (x + z)) =
        (iteratedFDeriv ℝ k g') ∘ (fun z ↦ x + z) := by
      funext z
      exact ih (Nat.le_of_succ_le hk) z
    rw [hfun]
    simp only [Function.comp_apply]
    have hkm : ((1 : WithTop ℕ∞) + k ≤ m) := by
      have : 1 + k ≤ m := by omega
      exact_mod_cast this
    have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ k g') (x + w) :=
      (hg'.iteratedFDeriv_right hkm).differentiable one_ne_zero (x + w)
    have hdiff2 : DifferentiableAt ℝ (fun z : H ↦ x + z) w :=
      (differentiable_id.const_add x) w
    rw [fderiv_comp w hdiff1 hdiff2, fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.comp_id]

private theorem iteratedDeriv_directionalSlice_eq {g : H → ℝ} {x y : H} {m k : ℕ} {t : ℝ}
    (hg : ContDiffAt ℝ m g (x + t • (y - x))) (hk : k ≤ m) :
    iteratedDeriv k (directionalSlice g x y) t =
      iteratedFDeriv ℝ k g (x + t • (y - x)) (fun _ ↦ y - x) := by
  obtain ⟨g', hg'_cd, hg'_eq⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hg
  let L : ℝ →L[ℝ] H := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (y - x)
  have hL1 : L 1 = y - x := by simp [L]
  have hLt : L t = t • (y - x) := by simp [L]
  have haff_cont : Continuous (fun s : ℝ ↦ x + s • (y - x)) := by fun_prop
  have hslice_eq : directionalSlice g x y =ᶠ[𝓝 t] (fun z ↦ g' (x + z)) ∘ L := by
    filter_upwards [haff_cont.continuousAt.preimage_mem_nhds hg'_eq] with s hs
    simp only [Set.mem_preimage] at hs
    rw [directionalSlice_eq_add_smul]
    simpa [L] using hs.symm
  have hg'x_cd : ContDiff ℝ m (fun z ↦ g' (x + z)) :=
    hg'_cd.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv (𝕜 := ℝ),
    (hslice_eq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
    L.iteratedFDeriv_comp_right hg'x_cd t (by exact_mod_cast hk)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL1, hLt]
  rw [iteratedFDeriv_comp_add_left hg'_cd hk, (hg'_eq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]

/-- Identification of the $k$-th univariate derivative of `directionalSlice g x y` at `0` with the
$k$-th Fréchet derivative of `g` at `x` evaluated along `y - x`. -/
theorem iteratedDeriv_directionalSlice_zero {g : H → ℝ} {x y : H} {δ : ℝ} {K k : ℕ}
    (hy : y ∈ localBall x δ) (hg : ∀ z ∈ localBall x δ, ContDiffAt ℝ K g z) (hk : k ≤ K) :
    iteratedDeriv k (directionalSlice g x y) 0 = iteratedFDeriv ℝ k g x (fun _ ↦ y - x) := by
  have hx : x ∈ localBall x δ := by
    rw [mem_localBall_iff] at hy ⊢
    calc
      ‖x - x‖ = 0 := by simp
      _ ≤ ‖y - x‖ := norm_nonneg _
      _ ≤ δ := hy
  have h0 : ContDiffAt ℝ K g (x + (0 : ℝ) • (y - x)) := by simpa using hg x hx
  simpa using iteratedDeriv_directionalSlice_eq h0 hk

/-- Smoothness remainder upper bound under a uniform bound `M` on the $K$-th Fréchet derivative
over `localBall x δ`. -/
theorem abs_smoothRemainder_le_of_bound {g : H → ℝ} {x y : H} {δ M : ℝ} {K : ℕ}
    (hδ : 0 ≤ δ) (hy : y ∈ localBall x δ) (hg : ∀ z ∈ localBall x δ, ContDiffAt ℝ K g z)
    (hM0 : 0 ≤ M) (hM : ∀ z ∈ localBall x δ, ‖iteratedFDeriv ℝ K g z‖ ≤ M) :
    |smoothRemainder g K x y| ≤ ((K.factorial : ℝ)⁻¹) * M * δ ^ K := by
  have _ : 0 ≤ ((K.factorial : ℝ)⁻¹) * M * δ ^ K := by positivity
  rcases K with _ | n
  · simp only [smoothRemainder_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero,
      mul_one]
    have hgy : |g y| = ‖iteratedFDeriv ℝ 0 g y Fin.elim0‖ := by
      simp [Real.norm_eq_abs]
    rw [hgy]
    calc
      ‖iteratedFDeriv ℝ 0 g y Fin.elim0‖ ≤ ‖iteratedFDeriv ℝ 0 g y‖ * ∏ i : Fin 0, ‖Fin.elim0 i‖ :=
        (iteratedFDeriv ℝ 0 g y).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 0 g y‖ := by simp
      _ ≤ M := hM y hy
  · have hslice_cd : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) (directionalSlice g x y) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hz : x + t • (y - x) ∈ localBall x δ := mem_localBall_segment hy ht.1 ht.2
      have haff : ContDiff ℝ (n + 1) (fun s : ℝ ↦ x + s • (y - x)) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hcomp : ContDiffAt ℝ (n + 1) (fun s : ℝ ↦ g (x + s • (y - x))) t :=
        (hg _ hz).comp t haff.contDiffAt
      simpa [← directionalSlice_eq_add_smul] using hcomp
    have hslice_bound : ∀ t ∈ uIoo (0 : ℝ) 1,
        |iteratedDeriv (n + 1) (directionalSlice g x y) t| ≤ M * ‖y - x‖ ^ (n + 1) := by
      intro t ht
      rw [uIoo_of_lt zero_lt_one] at ht
      have hz : x + t • (y - x) ∈ localBall x δ :=
        mem_localBall_segment hy ht.1.le ht.2.le
      rw [iteratedDeriv_directionalSlice_eq (hg _ hz) le_rfl, ← Real.norm_eq_abs]
      calc
        ‖iteratedFDeriv ℝ (n + 1) g (x + t • (y - x)) (fun _ ↦ y - x)‖ ≤
            ‖iteratedFDeriv ℝ (n + 1) g (x + t • (y - x))‖ * ∏ _ : Fin (n + 1), ‖y - x‖ :=
          (iteratedFDeriv ℝ (n + 1) g _).le_opNorm _
        _ = ‖iteratedFDeriv ℝ (n + 1) g (x + t • (y - x))‖ * ‖y - x‖ ^ (n + 1) := by simp
        _ ≤ M * ‖y - x‖ ^ (n + 1) := by gcongr; exact hM _ hz
    have htaylor : smoothRemainder g (n + 1) x y =
        directionalSlice g x y 1 - taylorWithinEval (directionalSlice g x y) n univ 0 1 := by
      rw [smoothRemainder_def, directionalSlice_one, taylor_within_apply]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
      rw [iteratedDerivWithin_univ, iteratedDeriv_directionalSlice_zero hy hg hk_le]
      simp [smul_eq_mul]
    rw [htaylor]
    have hrem := TauCeti.abs_sub_taylorWithinEval_le hslice_cd hslice_bound
    have hyx : ‖y - x‖ ≤ δ := mem_localBall_iff.mp hy
    calc
      |directionalSlice g x y 1 - taylorWithinEval (directionalSlice g x y) n univ 0 1| ≤
          M * ‖y - x‖ ^ (n + 1) * |(1 : ℝ) - 0| ^ (n + 1) / ((n + 1).factorial : ℝ) := hrem
      _ = (((n + 1).factorial : ℝ)⁻¹) * M * ‖y - x‖ ^ (n + 1) := by
        simp [div_eq_mul_inv]
        ring
      _ ≤ (((n + 1).factorial : ℝ)⁻¹) * M * δ ^ (n + 1) := by
        gcongr

/-- Smoothness remainder upper bound in terms of the supremum of `‖iteratedFDeriv ℝ K g z‖` over
`localBall x δ`. -/
theorem abs_smoothRemainder_le_sSup {g : H → ℝ} {x y : H} {δ : ℝ} {K : ℕ}
    (hδ : 0 ≤ δ) (hy : y ∈ localBall x δ) (hg : ∀ z ∈ localBall x δ, ContDiffAt ℝ K g z)
    (hbdd : BddAbove ((fun z ↦ ‖iteratedFDeriv ℝ K g z‖) '' localBall x δ)) :
    |smoothRemainder g K x y| ≤
      ((K.factorial : ℝ)⁻¹) * sSup ((fun z ↦ ‖iteratedFDeriv ℝ K g z‖) '' localBall x δ) *
        δ ^ K := by
  refine abs_smoothRemainder_le_of_bound hδ hy hg ?_ ?_
  · exact le_csSup_of_le hbdd ⟨x, self_mem_localBall hδ, rfl⟩ (norm_nonneg _)
  · intro z hz
    exact le_csSup hbdd ⟨z, hz, rfl⟩

end FrechetTaylor

end Papers.arxiv_2504_05819
