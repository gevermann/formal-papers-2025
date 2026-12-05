module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding,
   "$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery", arXiv:2506.11372,
   https://arxiv.org/abs/2506.11372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_11372.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Convergence Rates for $\ell_1^2 - \eta \ell_2^2$ Regularization (Section 3)

Formalization of the source-condition variational inequality and both a priori and
a posteriori (discrepancy principle) convergence rates from Section 3 of Long Li and
Liang Ding, "$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery"
(`arXiv:2506.11372`).

## Main declarations

* `sourceCondition_variational_ineq_uniform`: $\alpha$-uniform variational inequality under
  `SatisfiesSourceCondition` on sublevel sets of `regEta`.
* `sourceCondition_variational_ineq`: source-condition variational inequality on sublevel
  sets of `regAlphaBeta` (Lemma 3.7, Eq. 3.4).
* `convergenceRate_q_eq_one`, `exists_constants_convergenceRate_q_eq_one`:
  convergence-rate bounds for $q = 1$ (Theorem 3.8, Case 1, Eq. 3.10).
* `convergenceRate_q_gt_one`, `exists_constants_convergenceRate_q_gt_one`:
  convergence-rate bounds for $q > 1$ (Theorem 3.8, Case 2, Eq. 3.11a and repaired Eq. 3.11b).
* `apriori_rate_linear_delta`: uniform $\mathcal{O}(\delta)$ a priori convergence rate in
  both $\ell_1$ and $\ell_2$ for $\alpha \sim \delta^{q - 1}$ with $q > 1$
  (Remark 3.9).
* `discrepancy_principle_rate_of_constants`, `discrepancy_principle_rate`:
  $\mathcal{O}(\delta)$ convergence rate under Morozov's discrepancy principle with explicit
  $c_3$ factor in the denominator (repaired Theorem 3.10).

## Source correspondence

Compiled source `l12-l22.tex` (`arXiv:2506.11372`):
* Lemma 3.7 (`\label{lem3.6}`, Eq. `\eqref{equ3.4}`): `sourceCondition_variational_ineq`,
  `sourceCondition_variational_ineq_uniform`.
* Theorem 3.8 (`\label{the3.7}`, Eq. `\eqref{equ3.10}`, `\eqref{equ3.11}`):
  `convergenceRate_q_eq_one`, `convergenceRate_q_gt_one`,
  `exists_constants_convergenceRate_q_eq_one`, `exists_constants_convergenceRate_q_gt_one`.
* Remark 3.9: `apriori_rate_linear_delta`.
* Theorem 3.10: `discrepancy_principle_rate_of_constants`,
  `discrepancy_principle_rate`.
-/

public section

noncomputable section

open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2506_11372

/-! ### Private summability and algebraic decomposition helpers -/

private lemma l1Norm_sub_ne_top {x z : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : l1Norm x ≠ ⊤) (hz : l1Norm z ≠ ⊤) :
    l1Norm (x - z) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx, hz⟩) (l1Norm_sub_le x z)

private lemma summable_ite_compl {f : ℕ → ℝ} (hf : Summable f) (I : Finset ℕ) :
    Summable fun i : ℕ ↦ if i ∈ I then (0 : ℝ) else f i := by
  classical
  have hfin : Summable fun i : ℕ ↦ if i ∈ I then f i else 0 :=
    summable_of_ne_finset_zero (s := I) fun i hi ↦ by simp [hi]
  have heq : (fun i : ℕ ↦ if i ∈ I then (0 : ℝ) else f i) =
      fun i ↦ f i - if i ∈ I then f i else 0 := by ext i; split_ifs <;> ring
  rw [heq]
  exact hf.sub hfin

private lemma tsum_eq_sum_add_tsum_ite {f : ℕ → ℝ} (hf : Summable f) (I : Finset ℕ) :
    (∑' i : ℕ, f i) = (∑ i ∈ I, f i) + ∑' i : ℕ, if i ∈ I then (0 : ℝ) else f i := by
  classical
  have hfin : Summable fun i : ℕ ↦ if i ∈ I then f i else 0 :=
    summable_of_ne_finset_zero (s := I) fun i hi ↦ by simp [hi]
  have hcompl := summable_ite_compl hf I
  have hsum_fin : (∑' i : ℕ, if i ∈ I then f i else 0) = ∑ i ∈ I, f i := by
    rw [tsum_eq_sum (s := I) fun i hi ↦ by simp [hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have hadd := hfin.tsum_add hcompl
  rw [← hsum_fin, ← hadd]
  exact tsum_congr fun i ↦ by split_ifs <;> ring

private lemma toReal_l1Norm_pos_of_ne_zero {xDag : lp (fun _ : ℕ ↦ ℝ) 2}
    (hsparse : IsSparse xDag) (hne : xDag ≠ 0) :
    0 < (l1Norm xDag).toReal :=
  ENNReal.toReal_pos (mt (l1Norm_eq_zero_iff xDag).mp hne) hsparse.l1Norm_ne_top

private lemma toReal_l1Norm_le_of_regEta_le {η M₀ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hM₀ : 0 ≤ M₀)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hreg : regEta η x ≤ ENNReal.ofReal M₀) :
    l1Norm x ≠ ⊤ ∧ (l1Norm x).toReal ≤ Real.sqrt (M₀ / (1 - η)) := by
  have hreg_ne_top : regEta η x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hreg
  have hx : l1Norm x ≠ ⊤ := (regEta_ne_top_iff η x).mp hreg_ne_top
  refine ⟨hx, ?_⟩
  have hcoerc : ENNReal.ofReal (1 - η) * (l1Norm x) ^ 2 ≤ regEta η x := by
    have h1 := sub_mul_l1Norm_sq_le_regAlphaBeta hη0 hη1.le x
    rwa [regAlphaBeta_eq_mul_regEta zero_lt_one η x, ENNReal.ofReal_one, one_mul,
      div_one] at h1
  have hle_enn : ENNReal.ofReal (1 - η) * (l1Norm x) ^ 2 ≤ ENNReal.ofReal M₀ :=
    hcoerc.trans hreg
  have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hη1.le),
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hM₀] at hle_real
  have hsq : (l1Norm x).toReal ^ 2 ≤ M₀ / (1 - η) := by
    rw [le_div_iff₀ (sub_pos.mpr hη1)]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma core_variational_bound {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    {x xDag : lp (fun _ : ℕ ↦ ℝ) 2} (hx : l1Norm x ≠ ⊤)
    (hfin : (supportSet xDag).Finite) :
    (α - β) * ((l1Norm x).toReal + (l1Norm xDag).toReal) * (l1Norm (x - xDag)).toReal ≤
      (regAlphaBeta α β x).toReal - (regAlphaBeta α β xDag).toReal +
        2 * α * ((l1Norm x).toReal + (l1Norm xDag).toReal) *
          ∑ i ∈ hfin.toFinset, |x i - xDag i| := by
  classical
  set I := hfin.toFinset
  have hxd_ne_top : l1Norm xDag ≠ ⊤ := (isSparse_iff.mpr hfin).l1Norm_ne_top
  have hdiff_ne_top : l1Norm (x - xDag) ≠ ⊤ := l1Norm_sub_ne_top hx hxd_ne_top
  have hx_abs : Summable fun i : ℕ ↦ |x i| := (l1Norm_ne_top_iff_summable x).mp hx
  have hx_sq : Summable fun i : ℕ ↦ (x i) ^ 2 := summable_sq x
  have hdiff_abs : Summable fun i : ℕ ↦ |x i - xDag i| := by
    simpa only [lp.coeFn_sub, Pi.sub_apply] using
      (l1Norm_ne_top_iff_summable (x - xDag)).mp hdiff_ne_top
  have hzero_out : ∀ i : ℕ, i ∉ I → xDag i = 0 := by
    intro i hi
    by_contra hne
    exact hi (hfin.mem_toFinset.mpr (mem_supportSet_iff.mpr hne))
  set A₁ := ∑ i ∈ I, |x i|
  set B₁ := ∑' i : ℕ, if i ∈ I then (0 : ℝ) else |x i|
  set A₂ := ∑ i ∈ I, (x i) ^ 2
  set B₂ := ∑' i : ℕ, if i ∈ I then (0 : ℝ) else (x i) ^ 2
  set D₁ := ∑ i ∈ I, |xDag i|
  set D₂ := ∑ i ∈ I, (xDag i) ^ 2
  set E := ∑ i ∈ I, |x i - xDag i|
  set γ := (l1Norm x).toReal + (l1Norm xDag).toReal
  have hl1_x : (l1Norm x).toReal = A₁ + B₁ := by
    rw [toReal_l1Norm_eq_tsum, tsum_eq_sum_add_tsum_ite hx_abs I]
  have hl2_x : ‖x‖ ^ 2 = A₂ + B₂ := by
    rw [← tsum_sq_eq_norm_sq x, tsum_eq_sum_add_tsum_ite hx_sq I]
  have hl1_xd : (l1Norm xDag).toReal = D₁ := by
    rw [toReal_l1Norm_eq_tsum]
    exact tsum_eq_sum (s := I) fun i hi ↦ by simp [hzero_out i hi]
  have hl2_xd : ‖xDag‖ ^ 2 = D₂ := by
    rw [← tsum_sq_eq_norm_sq xDag]
    exact tsum_eq_sum (s := I) fun i hi ↦ by simp [hzero_out i hi]
  have hl1_diff : (l1Norm (x - xDag)).toReal = E + B₁ := by
    rw [toReal_l1Norm_eq_tsum]
    have hcoe : (fun i : ℕ ↦ |(x - xDag) i|) = fun i ↦ |x i - xDag i| := by
      ext i; simp
    rw [hcoe, tsum_eq_sum_add_tsum_ite hdiff_abs I]
    congr 1
    refine tsum_congr fun i ↦ ?_
    split_ifs with hi
    · rfl
    · rw [hzero_out i hi, sub_zero]
  have hγ_eq : γ = (A₁ + B₁) + D₁ := by rw [← hl1_x, ← hl1_xd]
  have hγ_nonneg : 0 ≤ γ := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hreg_x : (regAlphaBeta α β x).toReal = α * (A₁ + B₁) ^ 2 - β * (A₂ + B₂) := by
    rw [toReal_regAlphaBeta hβ hβα hx, hl1_x, hl2_x]
  have hreg_xd : (regAlphaBeta α β xDag).toReal = α * D₁ ^ 2 - β * D₂ := by
    rw [toReal_regAlphaBeta hβ hβα hxd_ne_top, hl1_xd, hl2_xd]
  have hDA : D₁ - A₁ ≤ E := by
    rw [show D₁ - A₁ = ∑ i ∈ I, (|xDag i| - |x i|) by rw [Finset.sum_sub_distrib]]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc |xDag i| - |x i| ≤ |xDag i - x i| := abs_sub_abs_le_abs_sub (xDag i) (x i)
      _ = |x i - xDag i| := abs_sub_comm (xDag i) (x i)
  have hT₁ : A₂ - D₂ ≤ γ * E := by
    rw [show A₂ - D₂ = ∑ i ∈ I, ((x i) ^ 2 - (xDag i) ^ 2) by rw [Finset.sum_sub_distrib],
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hfac : (x i) ^ 2 - (xDag i) ^ 2 = (|x i| + |xDag i|) * (|x i| - |xDag i|) := by
      rw [← sq_abs (x i), ← sq_abs (xDag i)]; ring
    have hsum_le : |x i| + |xDag i| ≤ γ :=
      add_le_add (abs_apply_le_toReal_l1Norm hx i) (abs_apply_le_toReal_l1Norm hxd_ne_top i)
    have hsum_nonneg : 0 ≤ |x i| + |xDag i| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    calc (x i) ^ 2 - (xDag i) ^ 2
        = (|x i| + |xDag i|) * (|x i| - |xDag i|) := hfac
      _ ≤ |(|x i| + |xDag i|) * (|x i| - |xDag i|)| := le_abs_self _
      _ = (|x i| + |xDag i|) * |(|x i| - |xDag i|)| := by
            rw [abs_mul, abs_of_nonneg hsum_nonneg]
      _ ≤ γ * |x i - xDag i| :=
            mul_le_mul hsum_le (abs_abs_sub_abs_le_abs_sub (x i) (xDag i))
              (abs_nonneg _) hγ_nonneg
  have hT₂ : 0 ≤ γ * B₁ - B₂ := by
    have hB₁_sum : Summable fun i : ℕ ↦ if i ∈ I then (0 : ℝ) else |x i| :=
      summable_ite_compl hx_abs I
    have hB₂_sum : Summable fun i : ℕ ↦ if i ∈ I then (0 : ℝ) else (x i) ^ 2 :=
      summable_ite_compl hx_sq I
    have hsub_eq : γ * B₁ - B₂ =
        ∑' i : ℕ, (γ * (if i ∈ I then (0 : ℝ) else |x i|) -
          (if i ∈ I then (0 : ℝ) else (x i) ^ 2)) := by
      rw [show γ * B₁ = ∑' i : ℕ, γ * (if i ∈ I then (0 : ℝ) else |x i|) from
        tsum_mul_left.symm]
      exact ((hB₁_sum.mul_left γ).tsum_sub hB₂_sum).symm
    rw [hsub_eq]
    refine tsum_nonneg fun i ↦ ?_
    split_ifs with hi
    · simp
    · have hxi : |x i| ≤ γ :=
        (abs_apply_le_toReal_l1Norm hx i).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
      have hsq : (x i) ^ 2 = |x i| * |x i| := by rw [← sq_abs (x i), sq]
      rw [hsq]
      nlinarith [abs_nonneg (x i)]
  have hident :
      (α - β) * γ * (E + B₁) - ((α * (A₁ + B₁) ^ 2 - β * (A₂ + B₂)) - (α * D₁ ^ 2 - β * D₂)) =
        α * γ * (D₁ - A₁) + (α - β) * γ * E + β * (A₂ - D₂) - β * (γ * B₁ - B₂) := by
    rw [hγ_eq]
    ring
  have hα : 0 ≤ α := hβ.trans hβα
  have h1 : α * γ * (D₁ - A₁) ≤ α * γ * E :=
    mul_le_mul_of_nonneg_left hDA (mul_nonneg hα hγ_nonneg)
  have h2 : β * (A₂ - D₂) ≤ β * (γ * E) :=
    mul_le_mul_of_nonneg_left hT₁ hβ
  have h3 : 0 ≤ β * (γ * B₁ - B₂) :=
    mul_nonneg hβ hT₂
  rw [hl1_diff, hreg_x, hreg_xd]
  linarith

private lemma exists_support_source_bound
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {xDag : lp (fun _ : ℕ ↦ ℝ) 2}
    (hne : xDag ≠ 0) (hfin : (supportSet xDag).Finite)
    (hrange : ∀ i ∈ supportSet xDag, ∃ ω : Y, A.adjoint ω = stdBasis i) :
    ∃ K > 0, ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
      ∑ i ∈ hfin.toFinset, |x i - xDag i| ≤ K * ‖A x - A xDag‖ := by
  classical
  set I := hfin.toFinset
  let ω : ℕ → Y := fun i ↦ if hi : i ∈ supportSet xDag then (hrange i hi).choose else 0
  have hω_eq : ∀ i ∈ I, A.adjoint (ω i) = stdBasis i := by
    intro i hi
    have hisupp : i ∈ supportSet xDag := hfin.mem_toFinset.mp hi
    dsimp only [ω]
    split_ifs
    exact (hrange i hisupp).choose_spec
  obtain ⟨i₀, hi₀_supp⟩ := (supportSet_nonempty_iff xDag).mpr hne
  have hi₀ : i₀ ∈ I := hfin.mem_toFinset.mpr hi₀_supp
  have hω₀_ne : ω i₀ ≠ 0 := by
    intro h0
    have hstd := hω_eq i₀ hi₀
    rw [h0, map_zero] at hstd
    exact stdBasis_ne_zero i₀ hstd.symm
  have hK_pos : 0 < ∑ i ∈ I, ‖ω i‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hω₀_ne)
      (Finset.single_le_sum (fun i _ ↦ norm_nonneg (ω i)) hi₀)
  refine ⟨∑ i ∈ I, ‖ω i‖, hK_pos, fun x ↦ ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hcoord : x i - xDag i = ⟪ω i, A x - A xDag⟫ := by
    calc x i - xDag i
        = (x - xDag) i := by simp
      _ = ⟪stdBasis i, x - xDag⟫ := (inner_stdBasis_left i (x - xDag)).symm
      _ = ⟪A.adjoint (ω i), x - xDag⟫ := by rw [hω_eq i hi]
      _ = ⟪ω i, A (x - xDag)⟫ := ContinuousLinearMap.adjoint_inner_left A (x - xDag) (ω i)
      _ = ⟪ω i, A x - A xDag⟫ := by rw [map_sub]
  rw [hcoord]
  exact abs_real_inner_le_norm (ω i) (A x - A xDag)

/-! ### Lemma 3.7: Source-condition variational inequality -/

/-- Uniform-in-$\alpha$ source-condition variational inequality on sublevel sets of
$\mathcal{R}_\eta$ for $0 \le \eta < 1$, holding for all $\alpha > 0$ with
$\beta = \eta\alpha$. -/
theorem sourceCondition_variational_ineq_uniform
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {η M₀ : ℝ}
    {xDag : lp (fun _ : ℕ ↦ ℝ) 2}
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hM₀ : 0 ≤ M₀)
    (hsrc : SatisfiesSourceCondition A y η xDag) :
    ∃ c₁ c₂ c₃ : ℝ,
      c₂ < c₁ ∧ 0 < c₁ ∧ 0 < c₃ ∧
      (∀ α > 0, 0 ≤ c₁ * α - c₂ * (η * α)) ∧
      ∀ α > 0, ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
        regEta η x ≤ ENNReal.ofReal M₀ →
          l1Norm (x - xDag) ≠ ⊤ ∧
          c₃ * (α - η * α) * (l1Norm (x - xDag)).toReal ≤
            (regAlphaBeta α (η * α) x).toReal - (regAlphaBeta α (η * α) xDag).toReal +
              (c₁ * α - c₂ * (η * α)) * ‖A x - A xDag‖ := by
  obtain ⟨hne, hsparse, _, hrange⟩ := satisfiesSourceCondition_iff.mp hsrc
  have hfin : (supportSet xDag).Finite := isSparse_iff.mp hsparse
  obtain ⟨K, hK_pos, hK_bound⟩ := exists_support_source_bound hne hfin hrange
  set m₂ := (l1Norm xDag).toReal
  have hm₂_pos : 0 < m₂ := toReal_l1Norm_pos_of_ne_zero hsparse hne
  set Γ := Real.sqrt (M₀ / (1 - η)) + m₂
  have hΓ_pos : 0 < Γ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hm₂_pos
  refine ⟨2 * Γ * K, 0, m₂, by positivity, by positivity, hm₂_pos,
    fun α hα ↦ by rw [zero_mul, sub_zero]; positivity, fun α hα x hreg ↦ ?_⟩
  obtain ⟨hx, hx_le⟩ := toReal_l1Norm_le_of_regEta_le hη0 hη1 hM₀ hreg
  refine ⟨l1Norm_sub_ne_top hx hsparse.l1Norm_ne_top, ?_⟩
  set γ := (l1Norm x).toReal + m₂
  have hm₂_le_γ : m₂ ≤ γ := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hγ_le_Γ : γ ≤ Γ := by dsimp only [γ, Γ]; linarith
  have hβ0 : 0 ≤ η * α := mul_nonneg hη0 hα.le
  have hβα : η * α ≤ α := by nlinarith
  have hcore := core_variational_bound hβ0 hβα hx hfin
  have hsrc_le : ∑ i ∈ hfin.toFinset, |x i - xDag i| ≤ K * ‖A x - A xDag‖ :=
    hK_bound x
  have hsum_nonneg : 0 ≤ ∑ i ∈ hfin.toFinset, |x i - xDag i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlhs : m₂ * (α - η * α) * (l1Norm (x - xDag)).toReal ≤
      (α - η * α) * γ * (l1Norm (x - xDag)).toReal := by
    have hdiff_nonneg : 0 ≤ (α - η * α) * (l1Norm (x - xDag)).toReal :=
      mul_nonneg (sub_nonneg.mpr hβα) ENNReal.toReal_nonneg
    nlinarith
  have hrhs : 2 * α * γ * (∑ i ∈ hfin.toFinset, |x i - xDag i|) ≤
      (2 * Γ * K * α - 0 * (η * α)) * ‖A x - A xDag‖ := by
    have hstep1 : 2 * α * γ * (∑ i ∈ hfin.toFinset, |x i - xDag i|) ≤
        2 * α * Γ * (∑ i ∈ hfin.toFinset, |x i - xDag i|) := by
      have h1 : 2 * α * γ ≤ 2 * α * Γ := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 hsum_nonneg
    have hstep2 : 2 * α * Γ * (∑ i ∈ hfin.toFinset, |x i - xDag i|) ≤
        2 * α * Γ * (K * ‖A x - A xDag‖) :=
      mul_le_mul_of_nonneg_left hsrc_le (by positivity)
    linarith
  linarith

/-- Source-condition variational inequality on every sublevel set
$\{x \in \ell_2 \mid \mathcal{R}_{\alpha,\beta}(x) \le M\}$ for $\alpha > \beta > 0$
and $M > 0$ under `SatisfiesSourceCondition`. -/
theorem sourceCondition_variational_ineq
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {α β M : ℝ}
    {xDag : lp (fun _ : ℕ ↦ ℝ) 2}
    (hβ : 0 < β) (hβα : β < α) (hM : 0 < M)
    (hsrc : SatisfiesSourceCondition A y (β / α) xDag) :
    ∃ c₁ c₂ c₃ : ℝ,
      c₂ < c₁ ∧ 0 < c₁ ∧ 0 < c₃ ∧ 0 ≤ c₁ * α - c₂ * β ∧
      ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
        regAlphaBeta α β x ≤ ENNReal.ofReal M →
          l1Norm (x - xDag) ≠ ⊤ ∧
          c₃ * (α - β) * (l1Norm (x - xDag)).toReal ≤
            (regAlphaBeta α β x).toReal - (regAlphaBeta α β xDag).toReal +
              (c₁ * α - c₂ * β) * ‖A x - A xDag‖ := by
  have hα : 0 < α := hβ.trans hβα
  have hη0 : 0 ≤ β / α := div_nonneg hβ.le hα.le
  have hη1 : β / α < 1 := (div_lt_one hα).mpr hβα
  have hM₀ : 0 ≤ M / α := div_nonneg hM.le hα.le
  obtain ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, hc_nonneg, hvi⟩ :=
    sourceCondition_variational_ineq_uniform hη0 hη1 hM₀ hsrc
  have hβ_eq : β / α * α = β := div_mul_cancel₀ β hα.ne'
  refine ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, ?_, fun x hreg ↦ ?_⟩
  · simpa only [hβ_eq] using hc_nonneg α hα
  · have hreg_eta : regEta (β / α) x ≤ ENNReal.ofReal (M / α) := by
      have hx_ne : l1Norm x ≠ ⊤ :=
        (regAlphaBeta_ne_top_iff hα β x).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hreg)
      have heta_ne : regEta (β / α) x ≠ ⊤ := (regEta_ne_top_iff (β / α) x).mpr hx_ne
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hreg
      rw [regAlphaBeta_eq_mul_regEta hα β x, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le,
        ENNReal.toReal_ofReal hM.le] at hreal
      have hle : (regEta (β / α) x).toReal ≤ M / α := (le_div_iff₀ hα).mpr (by linarith)
      rw [← ENNReal.ofReal_toReal heta_ne]
      exact ENNReal.ofReal_le_ofReal hle
    simpa only [hβ_eq] using hvi α hα x hreg_eta

/-! ### Theorem 3.8: Convergence rates for $q = 1$ and $q > 1$ -/

private lemma tikhonov_minimizer_energy_le
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y yδ : Y} {q α β δ : ℝ}
    {xDag xMin : lp (fun _ : ℕ ↦ ℝ) 2}
    (hq : 0 < q) (hα : 0 < α) (hy : ‖y - yδ‖ ≤ δ)
    (hAx : A xDag = y) (hxd : l1Norm xDag ≠ ⊤)
    (hmin : IsTikhonovMinimizer A yδ q α β xMin) :
    1 / q * ‖A xMin - yδ‖ ^ q + (regAlphaBeta α β xMin).toReal ≤
      δ ^ q / q + (regAlphaBeta α β xDag).toReal := by
  have hle : tikhonovObj A yδ q α β xMin ≤ tikhonovObj A yδ q α β xDag :=
    (isTikhonovMinimizer_iff.mp hmin) xDag
  rw [tikhonovObj_def, tikhonovObj_def] at hle
  have hxmin_ne : l1Norm xMin ≠ ⊤ := hmin.l1Norm_ne_top hα
  have hreg_min_ne : regAlphaBeta α β xMin ≠ ⊤ := (regAlphaBeta_ne_top_iff hα β xMin).mpr hxmin_ne
  have hreg_dag_ne : regAlphaBeta α β xDag ≠ ⊤ := (regAlphaBeta_ne_top_iff hα β xDag).mpr hxd
  have hrhs_ne : ENNReal.ofReal (1 / q * ‖A xDag - yδ‖ ^ q) + regAlphaBeta α β xDag ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hreg_dag_ne⟩
  have hreal := ENNReal.toReal_mono hrhs_ne hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hreg_min_ne,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hreg_dag_ne,
    ENNReal.toReal_ofReal (mul_nonneg (one_div_nonneg.mpr hq.le)
      (Real.rpow_nonneg (norm_nonneg _) _)),
    ENNReal.toReal_ofReal (mul_nonneg (one_div_nonneg.mpr hq.le)
      (Real.rpow_nonneg (norm_nonneg _) _))] at hreal
  have hpow : ‖A xDag - yδ‖ ^ q ≤ δ ^ q := by
    rw [hAx]
    exact Real.rpow_le_rpow (norm_nonneg _) hy hq.le
  have hfid : 1 / q * ‖A xDag - yδ‖ ^ q ≤ δ ^ q / q := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hpow hq.le
  linarith

private lemma tikhonov_variational_master
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y yδ : Y} {q α β δ c₁ c₂ c₃ : ℝ}
    {xDag xMin : lp (fun _ : ℕ ↦ ℝ) 2}
    (hq : 0 < q) (hα : 0 < α) (hy : ‖y - yδ‖ ≤ δ)
    (hsrc : SatisfiesSourceCondition A y (β / α) xDag)
    (hmin : IsTikhonovMinimizer A yδ q α β xMin)
    (hc_nonneg : 0 ≤ c₁ * α - c₂ * β)
    (hvi : c₃ * (α - β) * (l1Norm (xMin - xDag)).toReal ≤
      (regAlphaBeta α β xMin).toReal - (regAlphaBeta α β xDag).toReal +
        (c₁ * α - c₂ * β) * ‖A xMin - A xDag‖) :
    c₃ * (α - β) * (l1Norm (xMin - xDag)).toReal + 1 / q * ‖A xMin - yδ‖ ^ q -
        (c₁ * α - c₂ * β) * ‖A xMin - yδ‖ ≤
      δ ^ q / q + (c₁ * α - c₂ * β) * δ := by
  obtain ⟨_, hsparse, hsol, _⟩ := satisfiesSourceCondition_iff.mp hsrc
  have hAx : A xDag = y := (isRegMinimumSolution_iff.mp hsol).1
  have henergy := tikhonov_minimizer_energy_le hq hα hy hAx hsparse.l1Norm_ne_top hmin
  have htri : ‖A xMin - A xDag‖ ≤ ‖A xMin - yδ‖ + δ := by
    calc ‖A xMin - A xDag‖
        = ‖(A xMin - yδ) - (y - yδ)‖ := by rw [hAx, sub_sub_sub_cancel_right]
      _ ≤ ‖A xMin - yδ‖ + ‖y - yδ‖ := norm_sub_le _ _
      _ ≤ ‖A xMin - yδ‖ + δ := by linarith
  have hmul := mul_le_mul_of_nonneg_left htri hc_nonneg
  linarith

private lemma young_mul_le_half_pow {q r L : ℝ}
    (hq : 1 < q) (hr : 0 ≤ r) (hL : 0 ≤ L) :
    L * r ≤ 1 / (2 * q) * r ^ q +
      (q - 1) * (2 : ℝ) ^ (1 / (q - 1)) * L ^ (q / (q - 1)) / q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hconj : q.HolderConjugate (q / (q - 1)) := by
    refine ⟨?_, hq0, div_pos hq0 hq1⟩
    rw [inv_one, inv_div]
    field_simp
    ring
  set a := (2 : ℝ) ^ (-(1 / q)) * r
  set b := (2 : ℝ) ^ (1 / q) * L
  have ha : 0 ≤ a := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hr
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hL
  have hyoung := Real.young_inequality_of_nonneg ha hb hconj
  have hab : a * b = L * r := by
    calc a * b
        = ((2 : ℝ) ^ (-(1 / q)) * (2 : ℝ) ^ (1 / q)) * (r * L) := by ring
      _ = (2 : ℝ) ^ (-(1 / q) + 1 / q) * (r * L) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = L * r := by rw [neg_add_cancel, Real.rpow_zero, one_mul, mul_comm]
  have haq : a ^ q / q = 1 / (2 * q) * r ^ q := by
    have hpow : a ^ q = (2 : ℝ)⁻¹ * r ^ q := by
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hr,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(1 / q) * q = -1 := by field_simp
      rw [hexp, Real.rpow_neg_one]
    rw [hpow]
    ring
  have hbq : b ^ (q / (q - 1)) / (q / (q - 1)) =
      (q - 1) * (2 : ℝ) ^ (1 / (q - 1)) * L ^ (q / (q - 1)) / q := by
    have hpow : b ^ (q / (q - 1)) = (2 : ℝ) ^ (1 / (q - 1)) * L ^ (q / (q - 1)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hL,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : 1 / q * (q / (q - 1)) = 1 / (q - 1) := by field_simp
      rw [hexp]
    rw [hpow, div_div_eq_mul_div]
    ring
  rw [hab, haq, hbq] at hyoung
  exact hyoung

private lemma regEta_le_of_tikhonov_minimizer
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y yδ : Y} {q α η δ : ℝ}
    {xDag xMin : lp (fun _ : ℕ ↦ ℝ) 2}
    (hq : 0 < q) (hα : 0 < α) (hy : ‖y - yδ‖ ≤ δ)
    (hAx : A xDag = y) (hxd : l1Norm xDag ≠ ⊤)
    (hmin : IsTikhonovMinimizer A yδ q α (η * α) xMin) :
    regEta η xMin ≤ ENNReal.ofReal (δ ^ q / (q * α) + (regEta η xDag).toReal) := by
  have henergy := tikhonov_minimizer_energy_le hq hα hy hAx hxd hmin
  have hfid_nonneg : 0 ≤ 1 / q * ‖A xMin - yδ‖ ^ q :=
    mul_nonneg (one_div_nonneg.mpr hq.le) (Real.rpow_nonneg (norm_nonneg _) _)
  have hreg_le : (regAlphaBeta α (η * α) xMin).toReal ≤
      δ ^ q / q + (regAlphaBeta α (η * α) xDag).toReal := by linarith
  have hscale : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
      (regAlphaBeta α (η * α) x).toReal = α * (regEta η x).toReal := fun x ↦ by
    rw [regAlphaBeta_eq_mul_regEta hα (η * α) x, mul_div_cancel_right₀ η hα.ne',
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le]
  rw [hscale xMin, hscale xDag] at hreg_le
  have heta_real : (regEta η xMin).toReal ≤ δ ^ q / (q * α) + (regEta η xDag).toReal := by
    have hdiv := div_le_div_of_nonneg_right hreg_le hα.le
    rw [mul_div_cancel_left₀ _ hα.ne', add_div, div_div, mul_div_cancel_left₀ _ hα.ne'] at hdiv
    exact hdiv
  have hmin_reg_ne : regEta η xMin ≠ ⊤ :=
    (regEta_ne_top_iff η xMin).mpr (hmin.l1Norm_ne_top hα)
  rw [← ENNReal.ofReal_toReal hmin_reg_ne]
  exact ENNReal.ofReal_le_ofReal heta_real

/-- Linear-in-$\delta$ error bounds on $\|x_{\alpha,\beta}^\delta - x^\dagger\|_{\ell_1}$
and $\|Ax_{\alpha,\beta}^\delta - y^\delta\|_Y$ when $q = 1$ and
$1 - (c_1 \alpha - c_2 \beta) > 0$, given variational-inequality constants. -/
theorem convergenceRate_q_eq_one
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y yδ : Y} {α β δ c₁ c₂ c₃ : ℝ}
    {xDag xMin : lp (fun _ : ℕ ↦ ℝ) 2}
    (hβ : 0 < β) (hβα : β < α) (hy : ‖y - yδ‖ ≤ δ)
    (hsrc : SatisfiesSourceCondition A y (β / α) xDag)
    (hmin : IsTikhonovMinimizer A yδ 1 α β xMin)
    (hc₃ : 0 < c₃) (hc_nonneg : 0 ≤ c₁ * α - c₂ * β)
    (hc_lt : 0 < 1 - (c₁ * α - c₂ * β))
    (hvi : c₃ * (α - β) * (l1Norm (xMin - xDag)).toReal ≤
      (regAlphaBeta α β xMin).toReal - (regAlphaBeta α β xDag).toReal +
        (c₁ * α - c₂ * β) * ‖A xMin - A xDag‖) :
    (l1Norm (xMin - xDag)).toReal ≤
        (1 + (c₁ * α - c₂ * β)) / (c₃ * (α - β)) * δ ∧
      ‖A xMin - yδ‖ ≤
        (1 + (c₁ * α - c₂ * β)) / (1 - (c₁ * α - c₂ * β)) * δ := by
  have hα : 0 < α := hβ.trans hβα
  have hmaster := tikhonov_variational_master zero_lt_one hα hy hsrc hmin hc_nonneg hvi
  rw [div_one, div_one, Real.rpow_one, Real.rpow_one, one_mul] at hmaster
  have hcomb : c₃ * (α - β) * (l1Norm (xMin - xDag)).toReal +
      (1 - (c₁ * α - c₂ * β)) * ‖A xMin - yδ‖ ≤ (1 + (c₁ * α - c₂ * β)) * δ := by
    linarith
  have hterm1 : 0 ≤ c₃ * (α - β) * (l1Norm (xMin - xDag)).toReal :=
    mul_nonneg (mul_nonneg hc₃.le (sub_nonneg.mpr hβα.le)) ENNReal.toReal_nonneg
  have hterm2 : 0 ≤ (1 - (c₁ * α - c₂ * β)) * ‖A xMin - yδ‖ :=
    mul_nonneg hc_lt.le (norm_nonneg _)
  have hden1 : 0 < c₃ * (α - β) := mul_pos hc₃ (sub_pos.mpr hβα)
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hden1]
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc_lt]
    nlinarith

/-- Explicit error bounds on $\|x_{\alpha,\beta}^\delta - x^\dagger\|_{\ell_1}$ and
$\|Ax_{\alpha,\beta}^\delta - y^\delta\|_Y^q$ for $q > 1$, obtained via Young's inequality
from variational-inequality constants. -/
theorem convergenceRate_q_gt_one
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y yδ : Y} {q α β δ c₁ c₂ c₃ : ℝ}
    {xDag xMin : lp (fun _ : ℕ ↦ ℝ) 2}
    (hq : 1 < q) (hβ : 0 < β) (hβα : β < α) (hy : ‖y - yδ‖ ≤ δ)
    (hsrc : SatisfiesSourceCondition A y (β / α) xDag)
    (hmin : IsTikhonovMinimizer A yδ q α β xMin)
    (hc₃ : 0 < c₃) (hc_nonneg : 0 ≤ c₁ * α - c₂ * β)
    (hvi : c₃ * (α - β) * (l1Norm (xMin - xDag)).toReal ≤
      (regAlphaBeta α β xMin).toReal - (regAlphaBeta α β xDag).toReal +
        (c₁ * α - c₂ * β) * ‖A xMin - A xDag‖) :
    let B := δ ^ q / q + (c₁ * α - c₂ * β) * δ +
      (q - 1) * (2 : ℝ) ^ (1 / (q - 1)) * (c₁ * α - c₂ * β) ^ (q / (q - 1)) / q
    (l1Norm (xMin - xDag)).toReal ≤ (1 / (c₃ * (α - β))) * B ∧
      ‖A xMin - yδ‖ ^ q ≤ (2 * q) * B := by
  intro B
  have hq0 : 0 < q := by linarith
  have hα : 0 < α := hβ.trans hβα
  have hmaster := tikhonov_variational_master hq0 hα hy hsrc hmin hc_nonneg hvi
  have hyoung := young_mul_le_half_pow hq (norm_nonneg (A xMin - yδ)) hc_nonneg
  have hhalf : 1 / q * ‖A xMin - yδ‖ ^ q - 1 / (2 * q) * ‖A xMin - yδ‖ ^ q =
      1 / (2 * q) * ‖A xMin - yδ‖ ^ q := by
    field_simp
    ring
  have hcomb : c₃ * (α - β) * (l1Norm (xMin - xDag)).toReal +
      1 / (2 * q) * ‖A xMin - yδ‖ ^ q ≤ B := by
    dsimp only [B]
    linarith
  have hterm1 : 0 ≤ c₃ * (α - β) * (l1Norm (xMin - xDag)).toReal :=
    mul_nonneg (mul_nonneg hc₃.le (sub_nonneg.mpr hβα.le)) ENNReal.toReal_nonneg
  have hterm2 : 0 ≤ 1 / (2 * q) * ‖A xMin - yδ‖ ^ q :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have hden1 : 0 < c₃ * (α - β) := mul_pos hc₃ (sub_pos.mpr hβα)
  constructor
  · rw [one_div_mul_eq_div, le_div_iff₀ hden1]
    linarith
  · have hq2 : 0 < 2 * q := by linarith
    have hle2 : 1 / (2 * q) * ‖A xMin - yδ‖ ^ q ≤ B := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle2 hq2.le
    rw [← mul_assoc, mul_one_div_cancel hq2.ne', one_mul] at hmul
    exact hmul

/-- Uniform existential convergence-rate bound for $q = 1$: derives variational constants
directly from `SatisfiesSourceCondition` for any ratio bound $\delta \le R\alpha$. -/
theorem exists_constants_convergenceRate_q_eq_one
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {η R : ℝ}
    {xDag : lp (fun _ : ℕ ↦ ℝ) 2}
    (hη0 : 0 < η) (hη1 : η < 1) (hR : 0 ≤ R)
    (hsrc : SatisfiesSourceCondition A y η xDag) :
    ∃ c₁ c₂ c₃ : ℝ,
      c₂ < c₁ ∧ 0 < c₁ ∧ 0 < c₃ ∧
      ∀ α > 0, ∀ δ ≥ 0, δ ≤ R * α →
        0 < 1 - (c₁ * α - c₂ * (η * α)) →
        ∀ yδ : Y, ‖y - yδ‖ ≤ δ →
        ∀ xMin : lp (fun _ : ℕ ↦ ℝ) 2,
          IsTikhonovMinimizer A yδ 1 α (η * α) xMin →
            (l1Norm (xMin - xDag)).toReal ≤
                (1 + (c₁ * α - c₂ * (η * α))) / (c₃ * (α - η * α)) * δ ∧
              ‖A xMin - yδ‖ ≤
                (1 + (c₁ * α - c₂ * (η * α))) / (1 - (c₁ * α - c₂ * (η * α))) * δ := by
  obtain ⟨_, hsparse, hsol, _⟩ := satisfiesSourceCondition_iff.mp hsrc
  have hAx : A xDag = y := (isRegMinimumSolution_iff.mp hsol).1
  set M₀ := R + (regEta η xDag).toReal
  have hM₀ : 0 ≤ M₀ := add_nonneg hR ENNReal.toReal_nonneg
  obtain ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, hc_nonneg, hvi⟩ :=
    sourceCondition_variational_ineq_uniform hη0.le hη1 hM₀ hsrc
  refine ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, fun α hα δ _ hδR hc_lt yδ hy xMin hmin ↦ ?_⟩
  have hreg_eta : regEta η xMin ≤ ENNReal.ofReal M₀ := by
    have h1 := regEta_le_of_tikhonov_minimizer zero_lt_one hα hy hAx hsparse.l1Norm_ne_top hmin
    rw [Real.rpow_one, one_mul] at h1
    have hdiv : δ / α ≤ R := (div_le_iff₀ hα).mpr hδR
    exact h1.trans (ENNReal.ofReal_le_ofReal (by dsimp only [M₀]; linarith))
  have hvi_x := (hvi α hα xMin hreg_eta).2
  have hsrc' : SatisfiesSourceCondition A y ((η * α) / α) xDag := by
    rwa [mul_div_cancel_right₀ η hα.ne']
  exact convergenceRate_q_eq_one (mul_pos hη0 hα) (by nlinarith) hy hsrc' hmin hc₃
    (hc_nonneg α hα) hc_lt hvi_x

/-- Existential convergence-rate bound for $q > 1$: derives variational constants directly
from `SatisfiesSourceCondition`, uniformly over all noisy data $y^\delta$ with
$\|y - y^\delta\|_Y \le \delta$ and all minimizers $x_{\alpha,\beta}^\delta$. -/
theorem exists_constants_convergenceRate_q_gt_one
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {q α β δ : ℝ}
    {xDag : lp (fun _ : ℕ ↦ ℝ) 2}
    (hq : 1 < q) (hβ : 0 < β) (hβα : β < α) (hδ : 0 ≤ δ)
    (hsrc : SatisfiesSourceCondition A y (β / α) xDag) :
    ∃ c₁ c₂ c₃ : ℝ,
      c₂ < c₁ ∧ 0 < c₁ ∧ 0 < c₃ ∧ 0 ≤ c₁ * α - c₂ * β ∧
      ∀ yδ : Y, ‖y - yδ‖ ≤ δ →
      ∀ xMin : lp (fun _ : ℕ ↦ ℝ) 2,
        IsTikhonovMinimizer A yδ q α β xMin →
          let B := δ ^ q / q + (c₁ * α - c₂ * β) * δ +
            (q - 1) * (2 : ℝ) ^ (1 / (q - 1)) * (c₁ * α - c₂ * β) ^ (q / (q - 1)) / q
          (l1Norm (xMin - xDag)).toReal ≤ (1 / (c₃ * (α - β))) * B ∧
            ‖A xMin - yδ‖ ^ q ≤ (2 * q) * B := by
  obtain ⟨_, hsparse, hsol, _⟩ := satisfiesSourceCondition_iff.mp hsrc
  have hAx : A xDag = y := (isRegMinimumSolution_iff.mp hsol).1
  have hq0 : 0 < q := by linarith
  have hα : 0 < α := hβ.trans hβα
  set M := δ ^ q / q + (regAlphaBeta α β xDag).toReal + 1
  have hM : 0 < M := by
    have h1 : 0 ≤ δ ^ q / q := div_nonneg (Real.rpow_nonneg hδ q) hq0.le
    linarith [ENNReal.toReal_nonneg (a := regAlphaBeta α β xDag)]
  obtain ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, hc_nonneg, hvi⟩ :=
    sourceCondition_variational_ineq hβ hβα hM hsrc
  refine ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, hc_nonneg, fun yδ hy xMin hmin ↦ ?_⟩
  have hreg_le : regAlphaBeta α β xMin ≤ ENNReal.ofReal M := by
    have henergy := tikhonov_minimizer_energy_le hq0 hα hy hAx hsparse.l1Norm_ne_top hmin
    have hfid_nonneg : 0 ≤ 1 / q * ‖A xMin - yδ‖ ^ q :=
      mul_nonneg (one_div_nonneg.mpr hq0.le) (Real.rpow_nonneg (norm_nonneg _) _)
    have hreal : (regAlphaBeta α β xMin).toReal ≤ M := by dsimp only [M]; linarith
    have hmin_ne : regAlphaBeta α β xMin ≠ ⊤ :=
      (regAlphaBeta_ne_top_iff hα β xMin).mpr (hmin.l1Norm_ne_top hα)
    rw [← ENNReal.ofReal_toReal hmin_ne]
    exact ENNReal.ofReal_le_ofReal hreal
  exact convergenceRate_q_gt_one hq hβ hβα hy hsrc hmin hc₃ hc_nonneg (hvi xMin hreg_le).2

/-! ### Remark 3.9: A priori $\mathcal{O}(\delta)$ convergence rate -/

/-- Uniform a priori $\mathcal{O}(\delta)$ convergence rate in both $\ell_1$ and $\ell_2$:
for $0 < \eta < 1$, $q > 1$, and $\beta = \eta\alpha$ with
$c_{\mathrm{low}}\delta^{q - 1} \le \alpha \le c_{\mathrm{high}}\delta^{q - 1}$ on
$\delta \in (0, \delta_0]$, there exists $C > 0$ such that
$\|x_{\alpha,\beta}^\delta - x^\dagger\|_{\ell_2} \le
\|x_{\alpha,\beta}^\delta - x^\dagger\|_{\ell_1} \le C \delta$. -/
theorem apriori_rate_linear_delta
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {η q c_low c_high δ₀ : ℝ}
    {xDag : lp (fun _ : ℕ ↦ ℝ) 2}
    (hη0 : 0 < η) (hη1 : η < 1) (hq : 1 < q)
    (hc_low : 0 < c_low) (hc_le : c_low ≤ c_high) (hδ₀ : 0 < δ₀)
    (hsrc : SatisfiesSourceCondition A y η xDag) :
    ∃ C > 0,
      ∀ δ ∈ Set.Ioc 0 δ₀,
      ∀ yδ : Y, ‖y - yδ‖ ≤ δ →
      ∀ α : ℝ, c_low * δ ^ (q - 1) ≤ α → α ≤ c_high * δ ^ (q - 1) →
      ∀ xMin : lp (fun _ : ℕ ↦ ℝ) 2,
        IsTikhonovMinimizer A yδ q α (η * α) xMin →
          (l1Norm (xMin - xDag)).toReal ≤ C * δ ∧ ‖xMin - xDag‖ ≤ C * δ := by
  obtain ⟨_, hsparse, hsol, _⟩ := satisfiesSourceCondition_iff.mp hsrc
  have hAx : A xDag = y := (isRegMinimumSolution_iff.mp hsol).1
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hc_high : 0 < c_high := lt_of_lt_of_le hc_low hc_le
  set M₀ := δ₀ / (q * c_low) + (regEta η xDag).toReal
  have hM₀ : 0 ≤ M₀ := add_nonneg (by positivity) ENNReal.toReal_nonneg
  obtain ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, hc_nonneg, hvi⟩ :=
    sourceCondition_variational_ineq_uniform hη0.le hη1 hM₀ hsrc
  set K₀ := c₁ - c₂ * η
  have hK₀ : 0 < K₀ := by
    have : K₀ = c₁ * (1 - η) + (c₁ - c₂) * η := by dsimp only [K₀]; ring
    nlinarith
  set D := (q - 1) * (2 : ℝ) ^ (1 / (q - 1)) / q
  have hD_nonneg : 0 ≤ D := by dsimp only [D]; positivity
  set C := (1 / (c₃ * (1 - η))) *
    (1 / (q * c_low) + K₀ + D * K₀ ^ (q / (q - 1)) * c_high ^ (1 / (q - 1)))
  have hC_pos : 0 < C := by
    have h1 : 0 < 1 / (c₃ * (1 - η)) := one_div_pos.mpr (mul_pos hc₃ (sub_pos.mpr hη1))
    have h2 : 0 < 1 / (q * c_low) := one_div_pos.mpr (mul_pos hq0 hc_low)
    have h3 : 0 ≤ D * K₀ ^ (q / (q - 1)) * c_high ^ (1 / (q - 1)) := by positivity
    dsimp only [C]
    exact mul_pos h1 (by linarith)
  refine ⟨C, hC_pos, fun δ hδ yδ hy α hα_low hα_high xMin hmin ↦ ?_⟩
  rcases hδ with ⟨hδ_pos, hδ_le⟩
  have hδpow_pos : 0 < δ ^ (q - 1) := Real.rpow_pos_of_pos hδ_pos _
  have hα : 0 < α := lt_of_lt_of_le (mul_pos hc_low hδpow_pos) hα_low
  have hδq_split : δ ^ q = δ * δ ^ (q - 1) := by
    calc δ ^ q = δ ^ (1 + (q - 1)) := by ring_nf
      _ = δ ^ (1 : ℝ) * δ ^ (q - 1) := Real.rpow_add hδ_pos 1 (q - 1)
      _ = δ * δ ^ (q - 1) := by rw [Real.rpow_one]
  have hterm1 : δ ^ q / (q * α) ≤ 1 / (q * c_low) * δ := by
    have hden : q * (c_low * δ ^ (q - 1)) ≤ q * α := mul_le_mul_of_nonneg_left hα_low hq0.le
    have hle := div_le_div_of_nonneg_left (Real.rpow_nonneg hδ_pos.le q)
      (mul_pos hq0 (mul_pos hc_low hδpow_pos)) hden
    have hsimp : δ ^ q / (q * (c_low * δ ^ (q - 1))) = 1 / (q * c_low) * δ := by
      rw [hδq_split]
      field_simp [hδpow_pos.ne']
    rwa [hsimp] at hle
  have hreg_eta : regEta η xMin ≤ ENNReal.ofReal M₀ := by
    have h1 := regEta_le_of_tikhonov_minimizer hq0 hα hy hAx hsparse.l1Norm_ne_top hmin
    have h2 : δ ^ q / (q * α) ≤ δ₀ / (q * c_low) := by
      calc δ ^ q / (q * α) ≤ 1 / (q * c_low) * δ := hterm1
        _ ≤ 1 / (q * c_low) * δ₀ := mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = δ₀ / (q * c_low) := by ring
    exact h1.trans (ENNReal.ofReal_le_ofReal (by dsimp only [M₀]; linarith))
  obtain ⟨hdiff_ne, hvi_x⟩ := hvi α hα xMin hreg_eta
  have hsrc' : SatisfiesSourceCondition A y ((η * α) / α) xDag := by
    rwa [mul_div_cancel_right₀ η hα.ne']
  have hrate := (convergenceRate_q_gt_one hq (mul_pos hη0 hα) (by nlinarith) hy hsrc' hmin hc₃
    (hc_nonneg α hα) hvi_x).1
  have hα_pow_div : (K₀ * α) ^ (q / (q - 1)) / α ≤
      K₀ ^ (q / (q - 1)) * c_high ^ (1 / (q - 1)) * δ := by
    have hsplit : (K₀ * α) ^ (q / (q - 1)) / α =
        K₀ ^ (q / (q - 1)) * α ^ (1 / (q - 1)) := by
      rw [Real.mul_rpow hK₀.le hα.le, mul_div_assoc]
      congr 1
      calc α ^ (q / (q - 1)) / α
          = α ^ (q / (q - 1)) / α ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = α ^ (q / (q - 1) - 1) := (Real.rpow_sub hα _ _).symm
        _ = α ^ (1 / (q - 1)) := by congr 1; field_simp; ring
    rw [hsplit, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK₀.le _)
    calc α ^ (1 / (q - 1))
        ≤ (c_high * δ ^ (q - 1)) ^ (1 / (q - 1)) :=
          Real.rpow_le_rpow hα.le hα_high (by positivity)
      _ = c_high ^ (1 / (q - 1)) * (δ ^ (q - 1)) ^ (1 / (q - 1)) :=
          Real.mul_rpow hc_high.le hδpow_pos.le
      _ = c_high ^ (1 / (q - 1)) * δ := by
          rw [← Real.rpow_mul hδ_pos.le, mul_one_div_cancel hq1.ne', Real.rpow_one]
  have hB_div : (δ ^ q / q + K₀ * α * δ + D * (K₀ * α) ^ (q / (q - 1))) / α ≤
      (1 / (q * c_low) + K₀ + D * K₀ ^ (q / (q - 1)) * c_high ^ (1 / (q - 1))) * δ := by
    have h1' : (δ ^ q / q) / α ≤ 1 / (q * c_low) * δ := by rwa [div_div]
    have h2' : (K₀ * α * δ) / α = K₀ * δ := by field_simp [hα.ne']
    have h3' : (D * (K₀ * α) ^ (q / (q - 1))) / α ≤
        D * K₀ ^ (q / (q - 1)) * c_high ^ (1 / (q - 1)) * δ := by
      rw [mul_div_assoc]
      calc D * ((K₀ * α) ^ (q / (q - 1)) / α)
          ≤ D * (K₀ ^ (q / (q - 1)) * c_high ^ (1 / (q - 1)) * δ) :=
            mul_le_mul_of_nonneg_left hα_pow_div hD_nonneg
        _ = D * K₀ ^ (q / (q - 1)) * c_high ^ (1 / (q - 1)) * δ := by ring
    rw [add_div, add_div, h2']
    linarith
  have hl1_le : (l1Norm (xMin - xDag)).toReal ≤ C * δ := by
    have hrew : (1 / (c₃ * (α - η * α))) *
        (δ ^ q / q + (c₁ * α - c₂ * (η * α)) * δ +
          (q - 1) * (2 : ℝ) ^ (1 / (q - 1)) * (c₁ * α - c₂ * (η * α)) ^ (q / (q - 1)) / q) =
        (1 / (c₃ * (1 - η))) *
          ((δ ^ q / q + K₀ * α * δ + D * (K₀ * α) ^ (q / (q - 1))) / α) := by
      have hKα : c₁ * α - c₂ * (η * α) = K₀ * α := by dsimp only [K₀]; ring
      rw [hKα]
      dsimp only [D]
      field_simp [hc₃.ne', (sub_pos.mpr hη1).ne', hα.ne', hq0.ne']
    rw [hrew] at hrate
    have hmul := mul_le_mul_of_nonneg_left hB_div
      (one_div_nonneg.mpr (mul_nonneg hc₃.le (sub_nonneg.mpr hη1.le)))
    calc (l1Norm (xMin - xDag)).toReal
        ≤ (1 / (c₃ * (1 - η))) *
            ((1 / (q * c_low) + K₀ + D * K₀ ^ (q / (q - 1)) * c_high ^ (1 / (q - 1))) * δ) :=
          hrate.trans hmul
      _ = C * δ := by dsimp only [C]; ring
  exact ⟨hl1_le, (norm_le_toReal_l1Norm hdiff_ne).trans hl1_le⟩

/-! ### Theorem 3.10: Discrepancy principle $\mathcal{O}(\delta)$ rate -/

/-- A posteriori $\mathcal{O}(\delta)$ convergence rate under Morozov's discrepancy principle
$\delta \le \|Ax_{\alpha,\beta}^\delta - y^\delta\|_Y \le \tau\delta$, given explicit
variational-inequality constants, with denominator $c_3 (1 - \eta)$. -/
theorem discrepancy_principle_rate_of_constants
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y yδ : Y} {q α β η δ τ c₁ c₂ c₃ : ℝ}
    {xDag xMin : lp (fun _ : ℕ ↦ ℝ) 2}
    (hq : 0 < q) (hβ : 0 < β) (hβα : β < α) (hη : η = β / α)
    (hy : ‖y - yδ‖ ≤ δ)
    (hsrc : SatisfiesSourceCondition A y η xDag)
    (hmin : IsTikhonovMinimizer A yδ q α β xMin)
    (hdisc : δ ≤ ‖A xMin - yδ‖ ∧ ‖A xMin - yδ‖ ≤ τ * δ)
    (hc₃ : 0 < c₃) (hc_nonneg : 0 ≤ c₁ * α - c₂ * β)
    (hvi : c₃ * (α - β) * (l1Norm (xMin - xDag)).toReal ≤
      (regAlphaBeta α β xMin).toReal - (regAlphaBeta α β xDag).toReal +
        (c₁ * α - c₂ * β) * ‖A xMin - A xDag‖) :
    ‖xMin - xDag‖ ≤ (l1Norm (xMin - xDag)).toReal ∧
      (l1Norm (xMin - xDag)).toReal ≤
        ((c₁ - c₂ * η) * (τ + 1) * δ) / (c₃ * (1 - η)) := by
  obtain ⟨_, hsparse, hsol, _⟩ := satisfiesSourceCondition_iff.mp hsrc
  have hAx : A xDag = y := (isRegMinimumSolution_iff.mp hsol).1
  have hα : 0 < α := hβ.trans hβα
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hy
  have henergy := tikhonov_minimizer_energy_le hq hα hy hAx hsparse.l1Norm_ne_top hmin
  have hdisc_pow : δ ^ q / q ≤ 1 / q * ‖A xMin - yδ‖ ^ q := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hδ hdisc.1 hq.le) hq.le
  have hreg_diff : (regAlphaBeta α β xMin).toReal - (regAlphaBeta α β xDag).toReal ≤ 0 := by
    linarith
  have htri : ‖A xMin - A xDag‖ ≤ (τ + 1) * δ := by
    calc ‖A xMin - A xDag‖
        = ‖(A xMin - yδ) - (y - yδ)‖ := by rw [hAx, sub_sub_sub_cancel_right]
      _ ≤ ‖A xMin - yδ‖ + ‖y - yδ‖ := norm_sub_le _ _
      _ ≤ τ * δ + δ := add_le_add hdisc.2 hy
      _ = (τ + 1) * δ := by ring
  have hprod : c₃ * (α - β) * (l1Norm (xMin - xDag)).toReal ≤
      (c₁ * α - c₂ * β) * ((τ + 1) * δ) := by
    have hmul := mul_le_mul_of_nonneg_left htri hc_nonneg
    linarith
  have hden : 0 < c₃ * (α - β) := mul_pos hc₃ (sub_pos.mpr hβα)
  have hl1_le : (l1Norm (xMin - xDag)).toReal ≤
      ((c₁ * α - c₂ * β) * ((τ + 1) * δ)) / (c₃ * (α - β)) :=
    (le_div_iff₀ hden).mpr (by linarith)
  have hβ_eq : β = η * α := by rw [hη, div_mul_cancel₀ β hα.ne']
  have hcancel : ((c₁ * α - c₂ * β) * ((τ + 1) * δ)) / (c₃ * (α - β)) =
      ((c₁ - c₂ * η) * (τ + 1) * δ) / (c₃ * (1 - η)) := by
    have hη1 : 1 - η ≠ 0 := by
      have : η < 1 := by rw [hη]; exact (div_lt_one hα).mpr hβα
      linarith
    rw [hβ_eq]
    field_simp [hα.ne', hc₃.ne', hη1]
  have hdiff_ne : l1Norm (xMin - xDag) ≠ ⊤ :=
    l1Norm_sub_ne_top (hmin.l1Norm_ne_top hα) hsparse.l1Norm_ne_top
  exact ⟨norm_le_toReal_l1Norm hdiff_ne, hcancel ▸ hl1_le⟩

/-- Uniform discrepancy-principle $\mathcal{O}(\delta)$ convergence rate: under
`SatisfiesSourceCondition`, there exist uniform constants $c_1 > c_2$, $c_1 > 0$, $c_3 > 0$
(independent of $\alpha, \delta, y^\delta, x_{\alpha,\beta}^\delta$) yielding the
$\mathcal{O}(\delta)$ $\ell_2$-error estimate whenever $\alpha > 0$ and $\beta = \eta\alpha$
satisfy Morozov's discrepancy principle. -/
theorem discrepancy_principle_rate
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {η q τ : ℝ}
    {xDag : lp (fun _ : ℕ ↦ ℝ) 2}
    (hη0 : 0 < η) (hη1 : η < 1) (hq : 0 < q)
    (hsrc : SatisfiesSourceCondition A y η xDag) :
    ∃ c₁ c₂ c₃ : ℝ,
      c₂ < c₁ ∧ 0 < c₁ ∧ 0 < c₃ ∧
      ∀ α > 0, ∀ δ ≥ 0, ∀ yδ : Y, ‖y - yδ‖ ≤ δ →
      ∀ xMin : lp (fun _ : ℕ ↦ ℝ) 2,
        IsTikhonovMinimizer A yδ q α (η * α) xMin →
        (δ ≤ ‖A xMin - yδ‖ ∧ ‖A xMin - yδ‖ ≤ τ * δ) →
          ‖xMin - xDag‖ ≤ ((c₁ - c₂ * η) * (τ + 1) * δ) / (c₃ * (1 - η)) := by
  obtain ⟨_, hsparse, hsol, _⟩ := satisfiesSourceCondition_iff.mp hsrc
  have hAx : A xDag = y := (isRegMinimumSolution_iff.mp hsol).1
  set M₀ := (regEta η xDag).toReal
  obtain ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, hc_nonneg, hvi⟩ :=
    sourceCondition_variational_ineq_uniform hη0.le hη1 ENNReal.toReal_nonneg hsrc
  refine ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, fun α hα δ hδ yδ hy xMin hmin hdisc ↦ ?_⟩
  have henergy := tikhonov_minimizer_energy_le hq hα hy hAx hsparse.l1Norm_ne_top hmin
  have hdisc_pow : δ ^ q / q ≤ 1 / q * ‖A xMin - yδ‖ ^ q := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hδ hdisc.1 hq.le) hq.le
  have hreg_ab : (regAlphaBeta α (η * α) xMin).toReal ≤
      (regAlphaBeta α (η * α) xDag).toReal := by linarith
  have hscale : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
      (regAlphaBeta α (η * α) x).toReal = α * (regEta η x).toReal := fun x ↦ by
    rw [regAlphaBeta_eq_mul_regEta hα (η * α) x, mul_div_cancel_right₀ η hα.ne',
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le]
  rw [hscale xMin, hscale xDag] at hreg_ab
  have heta_real : (regEta η xMin).toReal ≤ M₀ :=
    le_of_mul_le_mul_left hreg_ab hα
  have hreg_eta : regEta η xMin ≤ ENNReal.ofReal M₀ := by
    have hmin_ne : regEta η xMin ≠ ⊤ :=
      (regEta_ne_top_iff η xMin).mpr (hmin.l1Norm_ne_top hα)
    rw [← ENNReal.ofReal_toReal hmin_ne]
    exact ENNReal.ofReal_le_ofReal heta_real
  have hvi_x := (hvi α hα xMin hreg_eta).2
  have hres := discrepancy_principle_rate_of_constants hq (mul_pos hη0 hα) (by nlinarith)
    (mul_div_cancel_right₀ η hα.ne').symm hy hsrc hmin hdisc hc₃ (hc_nonneg α hα) hvi_x
  exact hres.1.trans hres.2

end Papers.arxiv_2506_11372
