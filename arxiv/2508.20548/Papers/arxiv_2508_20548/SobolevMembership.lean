module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Neumann problem: weak and strong solutions", arXiv:2508.20548 (v1),
   https://arxiv.org/abs/2508.20548v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20548.FractionalSobolev
public import Papers.arxiv_2508_20548.Operators

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Membership, Locally Constant Test Functions, and Exterior Weight Equivalence

Analytic membership and integrability infrastructure for the weighted fractional Sobolev spaces
$H^\alpha_{B_N(K^n), \rho}$ in Sections 3--6 of Alexandra V. Antoniouk and Anatoly N. Kochubei,
*Non-Archimedean Neumann problem: weak and strong solutions* (`arXiv:2508.20548v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_20548.exists_uniform_ball_of_isLocallyConstant_on_ball`: uniform coset
  local-constancy radius on the compact ball $B_N(K^n)$ for any locally constant function on $K^n$.
* `Papers.arxiv_2508_20548.memLp_vladimirovOp_ball_of_isLocallyConstant_bounded`,
  `Papers.arxiv_2508_20548.integrableOn_vladimirovOp_ball_of_isLocallyConstant_bounded`:
  $D^{\alpha, n} u \in L^2(B_N(K^n)) \cap L^1(B_N(K^n))$ for bounded locally constant $u$
  ($\alpha > 0$).
* `Papers.arxiv_2508_20548.integrableOn_offComplDomain_vladimirov_of_isLocallyConstant_bounded`:
  $L^1$ integrability of $(u(x) - u(y)) / \lVert x - y \rVert_{K^n}^{n + \alpha}$ on
  $(K^n \times K^n) \setminus (B_N^c \times B_N^c)$ for bounded locally constant $u$ ($\alpha > 0$).
* `Papers.arxiv_2508_20548.memFractionalSobolev_const`,
  `Papers.arxiv_2508_20548.memFractionalSobolev_of_isLocallyConstant_bounded`: constants and
  bounded locally constant functions belong to $H^\alpha_{B_N(K^n), \rho}$ when
  $\rho \in L^1(B_N(K^n)^c)$ and $\alpha > 0$.
* `Papers.arxiv_2508_20548.integrableOn_mul_of_memFractionalSobolev`: Cauchy--Schwarz
  integrability and norm bound for $\int_{B_N^c} g(y) v(y)\, dy$ when $g \in L^1(B_N^c)$ and
  $v \in H^\alpha_{B_N, g}$.
* `Papers.arxiv_2508_20548.integrableOn_sq_div_rpow_compl_of_memFractionalSobolev`,
  `Papers.arxiv_2508_20548.memFractionalSobolev_iff_zero_of_compl_bound`,
  `Papers.arxiv_2508_20548.integrableOn_and_memFractionalSobolev_iff_of_eqOn_neumannNormalOp`:
  exterior weighted $L^2$ control on $B_N(K^n)^c$ and equality of underlying spaces
  $H^\alpha_{B_N, g} = H^\alpha_{B_N, 0}$ when
  $\lvert g(y) \rvert \le C / \lVert y \rVert^{n + \alpha}$ on $B_N(K^n)^c$.

## Source correspondence

* `Neumann_AK-10.tex`:
  - `\eqref{3-1}`--`\eqref{3-2}`, `\label{sec4}` (bounded locally constant test functions),
    `\label{prop2}`--`\label{prop3}` (constant test functions and well-posedness of exterior
    boundary pairing), `\label{T1}` (exterior weight equivalence when
    $g = \mathcal{N}_\alpha \psi$).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel VladimirovTaibleson
open scoped ENNReal NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2508_20548

section LocallyConstantUniform

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every locally constant function $u : K^n \to \mathbb{R}$ admits a uniform coset-constancy
radius $M \le N$ on the compact ball $B_N(K^n)$: for all $x \in B_N(K^n)$ and $z \in B_M(K^n)$,
$u(x + z) = u(x)$. -/
theorem exists_uniform_ball_of_isLocallyConstant_on_ball {n : ℕ} (N : ℤ)
    {u : (Fin n → K) → ℝ} (hu : IsLocallyConstant u) :
    ∃ M : ℤ, M ≤ N ∧ ∀ x ∈ localClosedBall K n N, ∀ z ∈ localClosedBall K n M,
      u (x + z) = u x := by
  have hpoint : ∀ x : Fin n → K, ∃ m : ℤ,
      ∀ z ∈ localClosedBall K n m, u (x + z) = u x := by
    intro x
    have hcont : Continuous (fun z : Fin n → K ↦ x + z) := continuous_const.add continuous_id
    have hnhds : (fun z : Fin n → K ↦ x + z) ⁻¹' {y | u y = u x} ∈ 𝓝 (0 : Fin n → K) := by
      refine (hcont.continuousAt (x := (0 : Fin n → K))).preimage_mem_nhds ?_
      rw [add_zero]
      exact Filter.eventually_iff.mp (hu.eventually_eq x)
    obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hnhds
    refine ⟨-m, fun z hz ↦ ?_⟩
    have hz' : z ∈ localLatticeBox K n m := by
      rwa [← SetLike.mem_coe, ← neg_neg m, ← localClosedBall_eq_localLatticeBox]
    exact hm hz'
  choose m hm using hpoint
  let U : (Fin n → K) → Set (Fin n → K) := fun x ↦
    (fun y : Fin n → K ↦ y - x) ⁻¹' localClosedBall K n (m x)
  have hU_open : ∀ x, IsOpen (U x) := fun x ↦
    (isOpen_localClosedBall n (m x)).preimage (continuous_id.sub continuous_const)
  have hcover : localClosedBall K n N ⊆ ⋃ x, U x := fun x _ ↦
    mem_iUnion.mpr ⟨x, by
      change x - x ∈ localClosedBall K n (m x)
      rw [sub_self]; exact zero_mem_localClosedBall n (m x)⟩
  obtain ⟨t, ht_cov⟩ :=
    (isCompact_localClosedBall (K := K) n N).elim_finite_subcover U hU_open hcover
  classical
  let s : Finset (Fin n → K) := insert 0 t
  have hs_ne : s.Nonempty := Finset.insert_nonempty 0 t
  let M : ℤ := min N (s.inf' hs_ne m)
  refine ⟨M, min_le_left _ _, fun x hx z hz ↦ ?_⟩
  obtain ⟨xi, hxi_t, hxi_mem⟩ := mem_iUnion₂.mp (ht_cov hx)
  have hM_le : M ≤ m xi :=
    (min_le_right N _).trans (Finset.inf'_le m (Finset.mem_insert_of_mem hxi_t))
  have hdx : x - xi ∈ localClosedBall K n (m xi) := hxi_mem
  have hdz : z ∈ localClosedBall K n (m xi) := localClosedBall_monotone n hM_le hz
  have hsum : (x - xi) + z ∈ localClosedBall K n (m xi) := add_mem_localClosedBall hdx hdz
  have h1 : u (x + z) = u xi := by
    have hrew : xi + ((x - xi) + z) = x + z := by abel
    rw [← hrew]; exact hm xi _ hsum
  have h2 : u x = u xi := by
    have hrew : xi + (x - xi) = x := by abel
    rw [← hrew]; exact hm xi _ hdx
  exact h1.trans h2.symm

end LocallyConstantUniform

section BoundedLocallyConstantAnalysis

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma sq_rpow_half_eq' {x a : ℝ} (hx : 0 ≤ x) :
    (x ^ (a / 2)) ^ 2 = x ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

/-- Coset invariance of $D^{\alpha, n} u$ on $B_N(K^n)$ whenever $u$ is constant on $B_M$-cosets
inside $B_N(K^n)$ ($M \le N$). -/
theorem vladimirovOp_eq_of_uniform_ball_on_ball {n : ℕ} (α : ℝ) {N M : ℤ}
    {u : (Fin n → K) → ℝ}
    (huM : ∀ x ∈ localClosedBall K n N, ∀ z ∈ localClosedBall K n M, u (x + z) = u x)
    {x z : Fin n → K} (hx : x ∈ localClosedBall K n N) (hz : z ∈ localClosedBall K n M) :
    vladimirovOp K n α u (x + z) = vladimirovOp K n α u x := by
  rw [vladimirovOp_def, vladimirovOp_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hux : u (x + z) = u x := huM x hx z hz
  by_cases hxy : x - y ∈ localClosedBall K n M
  · have hyx : y - x ∈ localClosedBall K n M := by
      simpa [neg_sub] using neg_mem_localClosedBall hxy
    have huy : u y = u x := by simpa [add_sub_cancel] using huM x hx (y - x) hyx
    rw [hux, huy, sub_self, zero_div, zero_div]
  · have hlt : localSupNorm K n z < localSupNorm K n (x - y) :=
      (mem_localClosedBall_iff.mp hz).trans_lt (not_le.mp hxy)
    have hnorm : localSupNorm K n ((x + z) - y) = localSupNorm K n (x - y) := by
      rw [show (x + z) - y = (x - y) + z by abel]
      exact localSupNorm_eq_left_of_lt hlt
    rw [hux, hnorm]

/-- For $\alpha > 0$ and any bounded locally constant $u : K^n \to \mathbb{R}$, $D^{\alpha, n} u$
is uniformly bounded and measurable on $B_N(K^n)$, hence belongs to $L^2(B_N(K^n))$. -/
theorem memLp_vladimirovOp_ball_of_isLocallyConstant_bounded {n : ℕ} {α : ℝ} (hα : 0 < α)
    (N : ℤ) {u : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C) :
    MemLp (vladimirovOp K n α u) 2
      ((localVecAddHaar K n).restrict (localClosedBall K n N)) := by
  rcases hu_bdd with ⟨C, hC⟩
  have hC' : ∀ x : Fin n → K, ‖u x‖ ≤ max C 0 := fun x ↦
    (Real.norm_eq_abs _ ▸ hC x).trans (le_max_left _ _)
  obtain ⟨M, hMN, huM⟩ := exists_uniform_ball_of_isLocallyConstant_on_ball N hu
  set B := localClosedBall K n N
  -- Extend vladimirovOp u outside B by 0 and show local constancy on B via cosets of B_M
  let F : (Fin n → K) → ℝ := B.indicator (vladimirovOp K n α u)
  have hF_loc : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ B
    · have hopen : IsOpen ((fun y : Fin n → K ↦ y - x) ⁻¹' localClosedBall K n M) :=
        (isOpen_localClosedBall n M).preimage (continuous_id.sub continuous_const)
      filter_upwards [hopen.mem_nhds (by
        change x - x ∈ localClosedBall K n M
        rw [sub_self]; exact zero_mem_localClosedBall n M)] with y hy
      have hyM : y - x ∈ localClosedBall K n M := hy
      have hyB : y ∈ B := by
        have hrew : y = x + (y - x) := by abel
        rw [hrew]
        exact add_mem_localClosedBall hx (localClosedBall_monotone n hMN hyM)
      dsimp only [F]
      rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hx]
      have hrew : y = x + (y - x) := by abel
      conv_lhs => rw [hrew]
      exact vladimirovOp_eq_of_uniform_ball_on_ball α huM hx hyM
    · filter_upwards [(isClosed_localClosedBall n N).isOpen_compl.mem_nhds hx] with y hy
      dsimp only [F]
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  -- Pointwise bound on B
  let boundVal : ℝ := vladimirovConst K n α *
    ((2 * max C 0) * ∫ z in (localClosedBall K n M)ᶜ,
      ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ ∂(localVecAddHaar K n))
  have hbound : ∀ x ∈ B, ‖vladimirovOp K n α u x‖ ≤ boundVal := by
    intro x hx
    have hc_pos : 0 < vladimirovConst K n α := vladimirovConst_pos K n hα
    set Bx : Set (Fin n → K) := (fun y : Fin n → K ↦ x - y) ⁻¹' localClosedBall K n M
    have hBx_meas : MeasurableSet Bx :=
      (measurableSet_localClosedBall n M).preimage (continuous_const.sub continuous_id).measurable
    have hy_eq {y : Fin n → K} (hy : y ∈ Bx) : u y = u x := by
      have hneg : y - x ∈ localClosedBall K n M := by
        simpa [neg_sub] using neg_mem_localClosedBall (show x - y ∈ localClosedBall K n M from hy)
      simpa [add_sub_cancel] using huM x hx (y - x) hneg
    have hint_all := integrable_vladimirovIntegrand_of_isLocallyConstant_bounded hα hu
      ⟨max C 0, hC'⟩ x
    have hsplit : ∫ y, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
          ∂(localVecAddHaar K n) =
        ∫ y in Bxᶜ, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
          ∂(localVecAddHaar K n) := by
      have h0 : EqOn (fun y : Fin n → K ↦
          (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) 0 Bx :=
        fun y hy ↦ by dsimp only; simp [hy_eq hy]
      rw [← setIntegral_univ, ← Set.union_compl_self Bx,
        setIntegral_union disjoint_compl_right hBx_meas.compl hint_all.integrableOn
          hint_all.integrableOn, setIntegral_congr_fun hBx_meas h0]; simp
    let e : (Fin n → K) ≃ᵐ (Fin n → K) := (Homeomorph.subLeft x).toMeasurableEquiv
    have he_mp : MeasurePreserving e (localVecAddHaar K n) (localVecAddHaar K n) :=
      measurePreserving_sub_left_localVecAddHaar x
    let fDom : (Fin n → K) → ℝ := fun z ↦
      (2 * max C 0) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹
    have hdom_int : IntegrableOn (fDom ∘ e) Bxᶜ (localVecAddHaar K n) := by
      change IntegrableOn (fDom ∘ e) (e ⁻¹' (localClosedBall K n M)ᶜ) (localVecAddHaar K n)
      rw [he_mp.integrableOn_comp_preimage e.measurableEmbedding]
      exact (integrableOn_inv_rpow_localClosedBall_compl hα M).const_mul _
    have heval : ∫ y in Bxᶜ, (fDom ∘ e) y ∂(localVecAddHaar K n) =
        (2 * max C 0) * ∫ z in (localClosedBall K n M)ᶜ,
          ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ ∂(localVecAddHaar K n) := by
      change ∫ y in e ⁻¹' (localClosedBall K n M)ᶜ, fDom (e y) ∂(localVecAddHaar K n) = _
      rw [← setIntegral_map_equiv e fDom (localClosedBall K n M)ᶜ, he_mp.map_eq]
      exact integral_const_mul _ _
    have hmono : ∫ y in Bxᶜ, ‖(u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)‖
          ∂(localVecAddHaar K n) ≤
        (2 * max C 0) * ∫ z in (localClosedBall K n M)ᶜ,
          ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ ∂(localVecAddHaar K n) := by
      rw [← heval]
      refine setIntegral_mono_on hint_all.norm.integrableOn hdom_int hBx_meas.compl fun y _ ↦ ?_
      rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (localSupNorm_nonneg _) _),
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le (u x) (u y), hC' x, hC' y])
        (inv_nonneg.mpr (Real.rpow_nonneg (localSupNorm_nonneg _) _))
    rw [vladimirovOp_def, norm_mul, Real.norm_of_nonneg hc_pos.le, hsplit]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hmono) hc_pos.le
  have hF_meas : AEStronglyMeasurable (vladimirovOp K n α u)
      ((localVecAddHaar K n).restrict B) := by
    refine hF_loc.continuous.aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_localClosedBall n N)] with x hx
    exact Set.indicator_of_mem hx _
  have : IsFiniteMeasure ((localVecAddHaar K n).restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
  refine MemLp.of_bound hF_meas boundVal ?_
  filter_upwards [ae_restrict_mem (measurableSet_localClosedBall n N)] with x hx
  exact hbound x hx

/-- For $\alpha > 0$ and bounded locally constant $u : K^n \to \mathbb{R}$, $D^{\alpha, n} u$ is
integrable on $B_N(K^n)$. -/
theorem integrableOn_vladimirovOp_ball_of_isLocallyConstant_bounded {n : ℕ} {α : ℝ} (hα : 0 < α)
    (N : ℤ) {u : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C) :
    IntegrableOn (vladimirovOp K n α u) (localClosedBall K n N) (localVecAddHaar K n) := by
  have : IsFiniteMeasure ((localVecAddHaar K n).restrict (localClosedBall K n N)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
  exact (memLp_vladimirovOp_ball_of_isLocallyConstant_bounded hα N hu hu_bdd).integrable
    one_le_two

/-- **Product $L^1$ integrability on $(K^n \times K^n) \setminus (B_N^c \times B_N^c)$** of the
Vladimirov--Taibleson difference quotient $(u(x) - u(y)) / \lVert x - y \rVert_{K^n}^{n + \alpha}$
for any bounded locally constant $u : K^n \to \mathbb{R}$ and $\alpha > 0$. -/
theorem integrableOn_offComplDomain_vladimirov_of_isLocallyConstant_bounded {n : ℕ} {α : ℝ}
    (hα : 0 < α) (N : ℤ) {u : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C) :
    IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (offComplDomain n (localClosedBall K n N))
      ((localVecAddHaar K n).prod (localVecAddHaar K n)) := by
  rcases hu_bdd with ⟨C, hC⟩
  have hC' : ∀ x : Fin n → K, ‖u x‖ ≤ max C 0 := fun x ↦
    (Real.norm_eq_abs _ ▸ hC x).trans (le_max_left _ _)
  obtain ⟨M, _, huM⟩ := exists_uniform_ball_of_isLocallyConstant_on_ball N hu
  set B := localClosedBall K n N
  set μ := localVecAddHaar K n
  let Kker : (Fin n → K) × (Fin n → K) → ℝ := fun p ↦
    (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
  have hK_meas : Measurable Kker :=
    ((hu.continuous.measurable.comp measurable_fst).sub
      (hu.continuous.measurable.comp measurable_snd)).div
      (((continuous_localSupNorm n).comp
        (continuous_fst.sub continuous_snd)).measurable.pow_const _)
  -- First show IntegrableOn Kker (B ×ˢ univ) (μ.prod μ) via integrable_prod_iff
  have hint_left : IntegrableOn Kker (B ×ˢ univ) (μ.prod μ) := by
    have hprod_eq : (μ.prod μ).restrict (B ×ˢ (univ : Set (Fin n → K))) =
        (μ.restrict B).prod μ := by
      rw [← Measure.prod_restrict B univ, Measure.restrict_univ]
    rw [IntegrableOn, hprod_eq, integrable_prod_iff hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards with x
      exact integrable_vladimirovIntegrand_of_isLocallyConstant_bounded hα hu ⟨max C 0, hC'⟩ x
    · let boundVal : ℝ := (2 * max C 0) * ∫ z in (localClosedBall K n M)ᶜ,
        ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ ∂μ
      have : IsFiniteMeasure (μ.restrict B) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
      refine Integrable.mono' (integrable_const boundVal)
        (hK_meas.norm.aestronglyMeasurable.integral_prod_right' (ν := μ)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_localClosedBall n N)] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      set Bx : Set (Fin n → K) := (fun y : Fin n → K ↦ x - y) ⁻¹' localClosedBall K n M
      have hBx_meas : MeasurableSet Bx :=
        (measurableSet_localClosedBall n M).preimage
          (continuous_const.sub continuous_id).measurable
      have hy_eq {y : Fin n → K} (hy : y ∈ Bx) : u y = u x := by
        have hneg : y - x ∈ localClosedBall K n M := by
          simpa [neg_sub] using neg_mem_localClosedBall (show x - y ∈ localClosedBall K n M from hy)
        simpa [add_sub_cancel] using huM x hx (y - x) hneg
      have hint_x := (integrable_vladimirovIntegrand_of_isLocallyConstant_bounded hα hu
        ⟨max C 0, hC'⟩ x).norm
      have h0 : EqOn (fun y : Fin n → K ↦ ‖Kker (x, y)‖) (fun _ ↦ 0) Bx :=
        fun y hy ↦ by dsimp only [Kker]; simp [hy_eq hy]
      rw [← setIntegral_univ, ← Set.union_compl_self Bx,
        setIntegral_union disjoint_compl_right hBx_meas.compl hint_x.integrableOn
          hint_x.integrableOn, setIntegral_congr_fun hBx_meas h0, integral_zero, zero_add]
      let e : (Fin n → K) ≃ᵐ (Fin n → K) := (Homeomorph.subLeft x).toMeasurableEquiv
      have he_mp : MeasurePreserving e μ μ := measurePreserving_sub_left_localVecAddHaar x
      let fDom : (Fin n → K) → ℝ := fun z ↦
        (2 * max C 0) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹
      have hdom_int : IntegrableOn (fDom ∘ e) Bxᶜ μ := by
        change IntegrableOn (fDom ∘ e) (e ⁻¹' (localClosedBall K n M)ᶜ) μ
        rw [he_mp.integrableOn_comp_preimage e.measurableEmbedding]
        exact (integrableOn_inv_rpow_localClosedBall_compl hα M).const_mul _
      have heval : ∫ y in Bxᶜ, (fDom ∘ e) y ∂μ = boundVal := by
        change ∫ y in e ⁻¹' (localClosedBall K n M)ᶜ, fDom (e y) ∂μ = _
        rw [← setIntegral_map_equiv e fDom (localClosedBall K n M)ᶜ, he_mp.map_eq]
        exact integral_const_mul _ _
      rw [← heval]
      refine setIntegral_mono_on hint_x.integrableOn hdom_int hBx_meas.compl fun y _ ↦ ?_
      dsimp only [Kker, fDom, Function.comp_apply, e, Homeomorph.toMeasurableEquiv_coe,
        Homeomorph.subLeft_apply]
      rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (localSupNorm_nonneg _) _),
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le (u x) (u y), hC' x, hC' y])
        (inv_nonneg.mpr (Real.rpow_nonneg (localSupNorm_nonneg _) _))
  -- Deduce IntegrableOn Kker (univ ×ˢ B) by coordinate swap antisymmetry
  have hint_right : IntegrableOn Kker (univ ×ˢ B) (μ.prod μ) := by
    let sw := MeasurableEquiv.prodComm (α := Fin n → K) (β := Fin n → K)
    have hsw_mp : MeasurePreserving sw (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
    have hpre : sw ⁻¹' (B ×ˢ (univ : Set (Fin n → K))) = univ ×ˢ B := by
      ext ⟨x, y⟩
      change y ∈ B ∧ x ∈ univ ↔ x ∈ univ ∧ y ∈ B
      simp
    have hcomp : IntegrableOn (Kker ∘ sw) (univ ×ˢ B) (μ.prod μ) := by
      rw [← hpre, hsw_mp.integrableOn_comp_preimage sw.measurableEmbedding]
      exact hint_left
    refine hcomp.neg.congr_fun (fun p _ ↦ ?_)
      (MeasurableSet.univ.prod (measurableSet_localClosedBall n N))
    dsimp only [Pi.neg_apply, Function.comp_apply, Kker, sw, MeasurableEquiv.prodComm]
    change -((u p.2 - u p.1) / (localSupNorm K n (p.2 - p.1)) ^ ((n : ℝ) + α)) = _
    rw [localSupNorm_sub_comm p.2 p.1]; ring
  rw [offComplDomain_eq_union]
  exact hint_left.union hint_right

end BoundedLocallyConstantAnalysis

section MembershipAndExteriorEquiv

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- For $\rho \in L^1(B_N(K^n)^c)$, $\sqrt{\lvert \rho \rvert} \in L^2(B_N(K^n)^c)$. -/
theorem memLp_sqrt_abs_compl_of_integrableOn {n : ℕ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (hρ : IntegrableOn ρ (localClosedBall K n N)ᶜ (localVecAddHaar K n)) :
    MemLp (fun x ↦ Real.sqrt |ρ x|) 2
      ((localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt |ρ x|)
      ((localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ) :=
    (Real.continuous_sqrt.comp continuous_abs).comp_aestronglyMeasurable hρ.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine hρ.norm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, Real.sq_sqrt (abs_nonneg _)]

/-- **Boundary pairing integrability:** if $g \in L^1(B_N(K^n)^c)$ and
$v \in H^\alpha_{B_N(K^n), g}$, then $g \cdot v \in L^1(B_N(K^n)^c)$. -/
theorem integrableOn_mul_of_memFractionalSobolev {n : ℕ} {α : ℝ} {N : ℤ}
    {g v : (Fin n → K) → ℝ}
    (hg : IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    (hv : MemFractionalSobolev K n α N g v) :
    IntegrableOn (fun y ↦ g y * v y) (localClosedBall K n N)ᶜ (localVecAddHaar K n) := by
  have hsqrt := memLp_sqrt_abs_compl_of_integrableOn hg
  have hprod := hsqrt.integrable_mul hv.memLp_compl
  have hdom : IntegrableOn (fun y ↦ |g y| * |v y|)
      (localClosedBall K n N)ᶜ (localVecAddHaar K n) := by
    refine hprod.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
      Real.mul_self_sqrt (abs_nonneg _)]
  refine hdom.mono' (hg.aestronglyMeasurable.mul hv.aestronglyMeasurable.restrict) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]

/-- **Cauchy--Schwarz bound for the exterior Neumann boundary integral:** for
$g \in L^1(B_N(K^n)^c)$ and $v \in H^\alpha_{B_N(K^n), g}$,
$$\left\lvert \int_{B_N(K^n)^c} g(y) v(y)\, dy \right\rvert
  \le \left(\int_{B_N(K^n)^c} \lvert g(y) \rvert\, dy\right)^{1/2}
      \lVert v \rVert_{H^\alpha_{B_N, g}}.$$ -/
theorem abs_setIntegral_mul_le_of_memFractionalSobolev {n : ℕ} {α : ℝ} {N : ℤ}
    {g : (Fin n → K) → ℝ} (hg : IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    (u : FractionalSobolevSpace K n α N g) :
    |∫ y in (localClosedBall K n N)ᶜ, g y * FractionalSobolevSpace.rep u y
      ∂(localVecAddHaar K n)| ≤
      Real.sqrt (∫ y in (localClosedBall K n N)ᶜ, |g y| ∂(localVecAddHaar K n)) * ‖u‖ := by
  set μc := (localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ
  have hsqrt := memLp_sqrt_abs_compl_of_integrableOn hg
  let L₁ : Lp ℝ 2 μc := hsqrt.toLp (fun y ↦ Real.sqrt |g y|)
  let L₂_abs : Lp ℝ 2 μc := ((FractionalSobolevSpace.rep_mem u).memLp_compl.norm).toLp _
  have hcs := abs_real_inner_le_norm L₁ L₂_abs
  have hinner_abs : ⟪L₁, L₂_abs⟫_ℝ =
      ∫ y in (localClosedBall K n N)ᶜ, |g y * FractionalSobolevSpace.rep u y|
        ∂(localVecAddHaar K n) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hsqrt,
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem u).memLp_compl.norm] with y hy1 hy2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hy1, hy2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_mul, mul_comm, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
  have hnorm1_sq : ‖L₁‖ ^ 2 = ∫ y in (localClosedBall K n N)ᶜ, |g y| ∂(localVecAddHaar K n) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hsqrt] with y hy
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hy, Real.mul_self_sqrt (abs_nonneg _)]
  have hnorm1 :
      ‖L₁‖ = Real.sqrt (∫ y in (localClosedBall K n N)ᶜ, |g y| ∂(localVecAddHaar K n)) := by
    rw [← hnorm1_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm2_sq : ‖L₂_abs‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hL2 : ‖L₂_abs‖ ^ 2 = ∫ y in (localClosedBall K n N)ᶜ,
        |g y| * FractionalSobolevSpace.rep u y ^ 2 ∂(localVecAddHaar K n) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp
        (FractionalSobolevSpace.rep_mem u).memLp_compl.norm] with y hy
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hy, Real.norm_eq_abs]
      calc |Real.sqrt |g y| * FractionalSobolevSpace.rep u y| *
            |Real.sqrt |g y| * FractionalSobolevSpace.rep u y|
        _ = (Real.sqrt |g y| * FractionalSobolevSpace.rep u y) ^ 2 := by
              rw [← sq, sq_abs]
        _ = (Real.sqrt |g y| ^ 2) * FractionalSobolevSpace.rep u y ^ 2 := by ring
        _ = |g y| * FractionalSobolevSpace.rep u y ^ 2 := by rw [Real.sq_sqrt (abs_nonneg _)]
    rw [hL2, FractionalSobolevSpace.norm_sq_def, sobolevNormSq_def]
    have h1 : 0 ≤ ∫ x in localClosedBall K n N, FractionalSobolevSpace.rep u x ^ 2
        ∂(localVecAddHaar K n) :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    linarith [gagliardoEnergy_nonneg (K := K) n α (localClosedBall K n N)
      (FractionalSobolevSpace.rep u)]
  have hnorm2 : ‖L₂_abs‖ ≤ ‖u‖ := by nlinarith [norm_nonneg L₂_abs, norm_nonneg u]
  have hint_nonneg : 0 ≤ ∫ y in (localClosedBall K n N)ᶜ,
      |g y * FractionalSobolevSpace.rep u y| ∂(localVecAddHaar K n) :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  calc |∫ y in (localClosedBall K n N)ᶜ, g y * FractionalSobolevSpace.rep u y
        ∂(localVecAddHaar K n)|
    _ ≤ ∫ y in (localClosedBall K n N)ᶜ, |g y * FractionalSobolevSpace.rep u y|
          ∂(localVecAddHaar K n) := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f := fun y ↦ g y * FractionalSobolevSpace.rep u y)
            (μ := μc)
    _ = |⟪L₁, L₂_abs⟫_ℝ| := by rw [hinner_abs, abs_of_nonneg hint_nonneg]
    _ ≤ ‖L₁‖ * ‖L₂_abs‖ := hcs
    _ ≤ Real.sqrt (∫ y in (localClosedBall K n N)ᶜ, |g y| ∂(localVecAddHaar K n)) * ‖u‖ := by
        rw [← hnorm1]
        exact mul_le_mul_of_nonneg_left hnorm2 (norm_nonneg _)

/-- Every constant function belongs to $H^\alpha_{B_N(K^n), \rho}$ whenever
$\rho \in L^1(B_N(K^n)^c)$. -/
theorem memFractionalSobolev_const {n : ℕ} (α : ℝ) {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (hρ : IntegrableOn ρ (localClosedBall K n N)ᶜ (localVecAddHaar K n)) (c : ℝ) :
    MemFractionalSobolev K n α N ρ (fun _ ↦ c) := by
  have : IsFiniteMeasure ((localVecAddHaar K n).restrict (localClosedBall K n N)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
  refine ⟨aestronglyMeasurable_const, memLp_const c, ?_, ?_⟩
  · have hEq : (fun x ↦ Real.sqrt |ρ x| * c) = c • (fun x ↦ Real.sqrt |ρ x|) := by
      ext x; simp [mul_comm]
    rw [hEq]
    exact (memLp_sqrt_abs_compl_of_integrableOn hρ).const_smul c
  · simp

/-- Every constant function belongs to the unweighted space $H^\alpha_{B_N(K^n), 0}$. -/
theorem memFractionalSobolev_zero_const {n : ℕ} (α : ℝ) (N : ℤ) (c : ℝ) :
    MemFractionalSobolev K n α N 0 (fun _ ↦ c) :=
  memFractionalSobolev_const α integrableOn_zero c

/-- Every bounded locally constant function $u : K^n \to \mathbb{R}$ belongs to
$H^\alpha_{B_N(K^n), \rho}$ when $\alpha > 0$ and $\rho \in L^1(B_N(K^n)^c)$. -/
theorem memFractionalSobolev_of_isLocallyConstant_bounded {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (hρ : IntegrableOn ρ (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    {u : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C) :
    MemFractionalSobolev K n α N ρ u := by
  rcases hu_bdd with ⟨C, hC⟩
  let M₀ : ℝ := max C 0
  have hM₀ : ∀ x : Fin n → K, ‖u x‖ ≤ M₀ := fun x ↦
    (Real.norm_eq_abs _ ▸ hC x).trans (le_max_left _ _)
  set B := localClosedBall K n N
  set μ := localVecAddHaar K n
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
  refine ⟨hu.continuous.aestronglyMeasurable, ?_, ?_, ?_⟩
  · exact MemLp.of_bound hu.continuous.aestronglyMeasurable.restrict M₀
      (Filter.Eventually.of_forall hM₀)
  · have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt |ρ x| * u x) (μ.restrict Bᶜ) :=
      ((Real.continuous_sqrt.comp continuous_abs).comp_aestronglyMeasurable
        hρ.aestronglyMeasurable).mul hu.continuous.aestronglyMeasurable.restrict
    rw [memLp_two_iff_integrable_sq hmeas]
    refine (hρ.norm.const_mul (M₀ ^ 2)).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hmeas) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (abs_nonneg _),
      Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hx := hM₀ x
    rw [Real.norm_eq_abs] at hx
    nlinarith [abs_nonneg (u x), sq_abs (u x)]
  · let Q : (Fin n → K) × (Fin n → K) → ℝ := fun p ↦
      (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)
    have hQ_meas : Measurable Q :=
      ((hu.continuous.measurable.comp measurable_fst).sub
        (hu.continuous.measurable.comp measurable_snd)).div
        (((continuous_localSupNorm n).comp
          (continuous_fst.sub continuous_snd)).measurable.pow_const _)
    rw [memLp_two_iff_integrable_sq hQ_meas.aestronglyMeasurable.restrict]
    have hint_l1 := (integrableOn_offComplDomain_vladimirov_of_isLocallyConstant_bounded
      hα N hu ⟨C, hC⟩).norm.const_mul (2 * M₀)
    refine hint_l1.mono' (hQ_meas.pow_const 2).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Q]
    rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, sq_rpow_half_eq' (localSupNorm_nonneg _),
      norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (localSupNorm_nonneg _) _),
      div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_
      (inv_nonneg.mpr (Real.rpow_nonneg (localSupNorm_nonneg _) _))
    have hdiff : |u p.1 - u p.2| ≤ 2 * M₀ := by
      have h1 := hM₀ p.1; have h2 := hM₀ p.2
      rw [Real.norm_eq_abs] at h1 h2
      linarith [abs_sub (u p.1) (u p.2)]
    rw [Real.norm_eq_abs, ← sq_abs]
    nlinarith [abs_nonneg (u p.1 - u p.2)]

/-- Every bounded locally constant function $u : K^n \to \mathbb{R}$ belongs to the unweighted
fractional Sobolev space $H^\alpha_{B_N(K^n), 0}$ when $\alpha > 0$. -/
theorem memFractionalSobolev_zero_of_isLocallyConstant_bounded {n : ℕ} {α : ℝ} (hα : 0 < α)
    (N : ℤ) {u : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C) :
    MemFractionalSobolev K n α N 0 u :=
  memFractionalSobolev_of_isLocallyConstant_bounded hα integrableOn_zero hu hu_bdd

/-- **Exterior weighted $L^2$ integrability for fractional Sobolev functions:** for $\alpha > 0$
and any $u \in H^\alpha_{B_N(K^n), \rho}$, the weighted square
$y \mapsto u(y)^2 / \lVert y \rVert_{K^n}^{n + \alpha}$ is integrable on
$K^n \setminus B_N(K^n)$. -/
theorem integrableOn_sq_div_rpow_compl_of_memFractionalSobolev {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : ℤ} {ρ u : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ u) :
    IntegrableOn (fun y ↦ u y ^ 2 / (localSupNorm K n y) ^ ((n : ℝ) + α))
      (localClosedBall K n N)ᶜ (localVecAddHaar K n) := by
  set B := localClosedBall K n N
  set μ := localVecAddHaar K n
  have hB_meas : MeasurableSet B := measurableSet_localClosedBall n N
  have hker_off : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (offComplDomain n B) (μ.prod μ) := by
    refine hu.memLp_offCompl.integrable_sq.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [div_pow, sq_rpow_half_eq' (localSupNorm_nonneg _)]
  have hker_cross : Integrable
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      ((μ.restrict B).prod (μ.restrict Bᶜ)) := by
    rw [Measure.prod_restrict B Bᶜ]
    exact hker_off.mono_set (prod_subset_offComplDomain_left (S := Bᶜ))
  have hae_slice : ∀ᵐ x ∂(μ.restrict B),
      IntegrableOn (fun y ↦ (u x - u y) ^ 2 / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
        Bᶜ μ :=
    (integrable_prod_iff hker_cross.aestronglyMeasurable).mp hker_cross |>.1
  have hB_ne : μ.restrict B ≠ 0 := by
    intro h0
    have hreal : μ.real B = 0 := by
      have := congrArg (fun ν : Measure (Fin n → K) ↦ ν.real univ) h0
      simpa [measureReal_def, Measure.restrict_apply_univ] using this
    rw [measureReal_localVecAddHaar_localClosedBall] at hreal
    exact (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) ((n : ℤ) * N)).ne' hreal
  have : NeBot (ae (μ.restrict B)) := ae_neBot.mpr hB_ne
  obtain ⟨x₀, hx₀_B, hx₀_int⟩ := ((ae_restrict_mem hB_meas).and hae_slice).exists
  have hdom : IntegrableOn
      (fun y ↦ (2 * u x₀ ^ 2) * ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹ +
        2 * ((u x₀ - u y) ^ 2 / (localSupNorm K n (x₀ - y)) ^ ((n : ℝ) + α)))
      Bᶜ μ :=
    ((integrableOn_inv_rpow_localClosedBall_compl hα N).const_mul (2 * u x₀ ^ 2)).add
      (hx₀_int.const_mul 2)
  have htarget_meas : AEStronglyMeasurable
      (fun y ↦ u y ^ 2 / (localSupNorm K n y) ^ ((n : ℝ) + α)) (μ.restrict Bᶜ) := by
    have hEq : (fun y ↦ u y ^ 2 / (localSupNorm K n y) ^ ((n : ℝ) + α)) =
        fun y ↦ u y ^ 2 * ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹ := by
      ext y; exact div_eq_mul_inv _ _
    rw [hEq]
    exact ((continuous_pow 2).comp_aestronglyMeasurable hu.aestronglyMeasurable).restrict.mul
      (((continuous_localSupNorm n).measurable.pow_const _).inv.aestronglyMeasurable.restrict)
  refine hdom.mono' htarget_meas ?_
  filter_upwards [ae_restrict_mem hB_meas.compl] with y hy
  have hlt : localSupNorm K n x₀ < localSupNorm K n y :=
    (mem_localClosedBall_iff.mp hx₀_B).trans_lt (not_le.mp hy)
  have hnorm_eq : localSupNorm K n (x₀ - y) = localSupNorm K n y :=
    localSupNorm_sub_eq_right_of_lt hlt
  have hden_nonneg : 0 ≤ (localSupNorm K n y) ^ ((n : ℝ) + α) :=
    Real.rpow_nonneg (localSupNorm_nonneg y) _
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden_nonneg), hnorm_eq,
    div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hden_nonneg)
  nlinarith [sq_nonneg (u x₀ + (u x₀ - u y))]

/-- **Equivalence of $H^\alpha_{B_N, g}$ and $H^\alpha_{B_N, 0}$ under exterior power decay:**
if $\alpha > 0$, $g$ is a.e. strongly measurable on $B_N(K^n)^c$, and
$\lvert g(y) \rvert \le C / \lVert y \rVert_{K^n}^{n + \alpha}$ on $B_N(K^n)^c$, then
`MemFractionalSobolev K n α N g u ↔ MemFractionalSobolev K n α N 0 u`. -/
theorem memFractionalSobolev_iff_zero_of_compl_bound {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : ℤ} {g u : (Fin n → K) → ℝ}
    (hg_meas : AEStronglyMeasurable g ((localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ))
    (hg_bdd : ∃ C : ℝ, ∀ y ∈ (localClosedBall K n N)ᶜ,
      |g y| ≤ C / (localSupNorm K n y) ^ ((n : ℝ) + α)) :
    MemFractionalSobolev K n α N g u ↔ MemFractionalSobolev K n α N 0 u := by
  refine ⟨fun hu ↦ hu.toZero, fun hu ↦ ?_⟩
  rcases hg_bdd with ⟨C, hC⟩
  set B := localClosedBall K n N
  set μ := localVecAddHaar K n
  refine ⟨hu.aestronglyMeasurable, hu.memLp_ball, ?_, hu.memLp_offCompl⟩
  have hmeas_wt : AEStronglyMeasurable (fun y ↦ Real.sqrt |g y| * u y) (μ.restrict Bᶜ) :=
    ((Real.continuous_sqrt.comp continuous_abs).comp_aestronglyMeasurable hg_meas).mul
      hu.aestronglyMeasurable.restrict
  rw [memLp_two_iff_integrable_sq hmeas_wt]
  have hsq_int := (integrableOn_sq_div_rpow_compl_of_memFractionalSobolev hα hu).const_mul
    (max C 0)
  refine hsq_int.mono' ((continuous_pow 2).comp_aestronglyMeasurable hmeas_wt) ?_
  filter_upwards [ae_restrict_mem (measurableSet_localClosedBall n N).compl] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hgy : |g y| ≤ max C 0 / (localSupNorm K n y) ^ ((n : ℝ) + α) :=
    (hC y hy).trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (localSupNorm_nonneg _) _))
  calc |g y| * u y ^ 2
    _ ≤ (max C 0 / (localSupNorm K n y) ^ ((n : ℝ) + α)) * u y ^ 2 :=
        mul_le_mul_of_nonneg_right hgy (sq_nonneg _)
    _ = max C 0 * (u y ^ 2 / (localSupNorm K n y) ^ ((n : ℝ) + α)) := by ring

/-- For $\alpha > 0$ and bounded locally constant $\psi : K^n \to \mathbb{R}$, any function $g$
agreeing with $\mathcal{N}_\alpha \psi$ on $B_N(K^n)^c$ is integrable on $B_N(K^n)^c$ and induces
the same fractional Sobolev membership as weight $0$. -/
theorem integrableOn_and_memFractionalSobolev_iff_of_eqOn_neumannNormalOp
    {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ} {ψ g : (Fin n → K) → ℝ}
    (hψ : IsLocallyConstant ψ) (hψ_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |ψ x| ≤ C)
    (hg : EqOn g (neumannNormalOp K n α (localClosedBall K n N) ψ)
      (localClosedBall K n N)ᶜ) :
    IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n) ∧
      ∀ u : (Fin n → K) → ℝ,
        MemFractionalSobolev K n α N g u ↔ MemFractionalSobolev K n α N 0 u := by
  rcases hψ_bdd with ⟨C, hC⟩
  set B := localClosedBall K n N
  set μ := localVecAddHaar K n
  have hB_meas : MeasurableSet B := measurableSet_localClosedBall n N
  let M₀ : ℝ := max C 0
  have hM₀ : ∀ x : Fin n → K, |ψ x| ≤ M₀ := fun x ↦ (hC x).trans (le_max_left _ _)
  have hψ_intB : IntegrableOn ψ B μ := by
    have : IsFiniteMeasure (μ.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
    exact (MemLp.of_bound hψ.continuous.aestronglyMeasurable.restrict M₀
      (Filter.Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hM₀ x)).integrable one_le_two
  let explicitForm : (Fin n → K) → ℝ := fun y ↦
    vladimirovConst K n α / (localSupNorm K n y) ^ ((n : ℝ) + α) *
      ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) * ψ y - ∫ z in B, ψ z ∂μ)
  have hEq : EqOn g explicitForm Bᶜ := fun y hy ↦
    (hg hy).trans (neumannNormalOp_localClosedBall_eq α hy hψ_intB)
  have hexp_meas : Measurable explicitForm :=
    (measurable_const.div (((continuous_localSupNorm n).measurable).pow_const _)).mul
      ((measurable_const.mul hψ.continuous.measurable).sub measurable_const)
  have hg_meas : AEStronglyMeasurable g (μ.restrict Bᶜ) :=
    hexp_meas.aestronglyMeasurable.restrict.congr
      ((ae_restrict_mem hB_meas.compl).mono fun y hy ↦ (hEq hy).symm)
  let Kbound : ℝ := vladimirovConst K n α *
    ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) * M₀ + |∫ z in B, ψ z ∂μ|)
  have hg_bound : ∀ y ∈ Bᶜ, |g y| ≤ Kbound / (localSupNorm K n y) ^ ((n : ℝ) + α) := by
    intro y hy
    have hc_pos : 0 < vladimirovConst K n α := vladimirovConst_pos K n hα
    have hden_nonneg : 0 ≤ (localSupNorm K n y) ^ ((n : ℝ) + α) :=
      Real.rpow_nonneg (localSupNorm_nonneg y) _
    rw [hEq hy]
    dsimp only [explicitForm, Kbound]
    rw [abs_mul, abs_div, abs_of_pos hc_pos, abs_of_nonneg hden_nonneg, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc_pos.le) hden_nonneg
    have hvol_pos : 0 ≤ (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) :=
      (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _).le
    have h1 : |(Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) * ψ y| ≤
        (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) * M₀ := by
      rw [abs_mul, abs_of_nonneg hvol_pos]
      exact mul_le_mul_of_nonneg_left (hM₀ y) hvol_pos
    linarith [abs_sub ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) * ψ y) (∫ z in B, ψ z ∂μ)]
  have hg_int : IntegrableOn g Bᶜ μ := by
    refine ((integrableOn_inv_rpow_localClosedBall_compl hα N).const_mul Kbound).mono'
      hg_meas ?_
    filter_upwards [ae_restrict_mem hB_meas.compl] with y hy
    rw [Real.norm_eq_abs, ← div_eq_mul_inv]
    exact hg_bound y hy
  exact ⟨hg_int, fun u ↦
    memFractionalSobolev_iff_zero_of_compl_bound hα hg_meas ⟨Kbound, hg_bound⟩⟩

end MembershipAndExteriorEquiv

end Papers.arxiv_2508_20548
