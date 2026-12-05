module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2501_13695.CompleteMonotonicity
public import Papers.arxiv_2501_13695.LorentzSeries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Example 2: Analytic Continuation of the Representing Laplace Transform on the Lorentz Cone

Helper module for `LorentzExample.lean` establishing real-analytic continuation of the simplicial
Laplace representation of `x ↦ elemSymmTwo4 (x + 1) ^ (-β)` across the open forward Lorentz cone
`lorentzOpenX` in `ℝ⁴`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13695

open Filter Set Topology MeasureTheory
open scoped ContDiff NNReal ENNReal MeasureTheory

/-! ### Analytic Continuation Across the Forward Lorentz Cone -/

section LorentzExtension

private lemma closure_piPosCone_eq_e :
    closure (piPosCone 4 : Set (Fin 4 → ℝ)) = (piNonnegCone 4 : Set (Fin 4 → ℝ)) := by
  have hEq : (piPosCone 4 : Set (Fin 4 →
    ℝ)) = Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioi (0 : ℝ)) := by
    ext x; simp only [SetLike.mem_coe, mem_piPosCone, Set.mem_univ_pi, Set.mem_Ioi]
  rw [hEq, closure_pi_set]
  ext x; simp only [Set.mem_univ_pi, closure_Ioi, Set.mem_Ici, SetLike.mem_coe, mem_piNonnegCone]

private lemma eventuallyEq_iteratedFDeriv_e {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (n : ℕ) (h : f =ᶠ[𝓝 x] g) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have hrec : ∀ m : ℕ, iteratedFDeriv ℝ m f =ᶠ[𝓝 x] iteratedFDeriv ℝ m g := fun m ↦ by
    induction m with
    | zero =>
      filter_upwards [h] with y hy
      ext _; simp only [iteratedFDeriv_zero_apply, hy]
    | succ m ih =>
      have hfd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hfd] with y hy
      rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
        Function.comp_apply, Function.comp_apply, hy]
  exact (hrec n).self_of_nhds


theorem isClosed_piNonnegCone_local : IsClosed (piNonnegCone 4 : Set (Fin 4 → ℝ)) :=
  closure_piPosCone_eq_e ▸ isClosed_closure

theorem continuous_dot4 (v : Fin 4 → ℝ) :
    Continuous (fun ξ : Fin 4 → ℝ ↦ ∑ i : Fin 4, v i * ξ i) := by
  simp only [Fin.sum_univ_four]
  exact (((continuous_const.mul (continuous_apply (0 : Fin 4))).add
    (continuous_const.mul (continuous_apply (1 : Fin 4)))).add
    (continuous_const.mul (continuous_apply (2 : Fin 4)))).add
    (continuous_const.mul (continuous_apply (3 : Fin 4)))

theorem continuous_dot4_pow_exp (v u : Fin 4 → ℝ) (k : ℕ) :
    Continuous (fun ξ : Fin 4 → ℝ ↦
      (∑ i : Fin 4, v i * ξ i) ^ k * Real.exp (-(∑ i : Fin 4, u i * ξ i))) :=
  ((continuous_dot4 v).pow k).mul (Real.continuous_exp.comp (continuous_dot4 u).neg)

theorem shifted_cm_of_open_cm {f : (Fin 4 → ℝ) → ℝ}
    (hf : IsCompletelyMonotoneOnCone (piPosCone 4) f) :
    IsCompletelyMonotoneOnClosureCone (piPosCone 4) (fun x ↦ f (x + 1)) := by
  have hshift : ∀ x ∈ (piNonnegCone 4 : Set (Fin 4 → ℝ)),
      x + 1 ∈ (piPosCone 4 : Set (Fin 4 → ℝ)) := fun x hx i ↦ by
    have hxi := hx i; change 0 < x i + 1; linarith
  have hcont : ContinuousOn (fun x ↦ f (x + 1)) (closure (piPosCone 4 : Set (Fin 4 → ℝ))) := by
    rw [closure_piPosCone_eq_e]; intro x hx
    have hf_at : ContinuousAt f (x + 1) :=
      hf.2.1.continuousOn.continuousAt ((isOpen_piPosSet 4).mem_nhds (hshift x hx))
    have hadd_at : ContinuousAt (fun z : Fin 4 → ℝ ↦ z + 1) x :=
      (continuous_id.add continuous_const).continuousAt
    exact (ContinuousAt.comp (f := fun z : Fin 4 → ℝ ↦ z + 1) (g := f)
      hf_at hadd_at).continuousWithinAt
  refine ⟨hcont, fun x hx ↦ hf.1 _ (hshift x fun i ↦ (hx i).le),
    hf.2.1.comp (contDiff_id.add contDiff_const).contDiffOn fun x hx ↦ hshift x fun i ↦ (hx i).le,
    fun k hk x hx v hv ↦ ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  exact hf.2.2 k hk _ (hshift x fun i ↦ (hx i).le) v hv

theorem not_cm_of_neg {β : ℝ} (hβ : β < 0)
    (hcm : IsCompletelyMonotoneOnCone (piPosCone 4)
      (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β))) : False := by
  have h1 := hcm.2.2 1 le_rfl (1 : Fin 4 → ℝ) (fun _ ↦ zero_lt_one)
    (fun _ ↦ (1 : Fin 4 → ℝ)) (fun _ _ ↦ zero_lt_one)
  have hdiff : DifferentiableAt ℝ (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β)) 1 :=
    (hcm.2.1.differentiableOn (by simp)).differentiableAt
      ((isOpen_piPosSet 4).mem_nhds (fun _ ↦ zero_lt_one))
  have hline : HasDerivAt (fun s : ℝ ↦ elemSymmTwo4 (1 + s • (1 : Fin 4 → ℝ)) ^ (-β))
      (fderiv ℝ (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β)) 1 1) 0 := by
    have h0 : (1 : Fin 4 → ℝ) + (0 : ℝ) • (1 : Fin 4 → ℝ) = 1 := by simp
    have hf0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β))
        (fderiv ℝ (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β)) 1)
        ((1 : Fin 4 → ℝ) + (0 : ℝ) • (1 : Fin 4 → ℝ)) := by simpa only [h0] using hdiff.hasFDerivAt
    have hpath : HasDerivAt (fun s : ℝ ↦ (1 : Fin 4 → ℝ) + s • (1 : Fin 4 → ℝ))
        (1 : Fin 4 → ℝ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (1 : Fin 4 → ℝ)).const_add (1 : Fin 4 → ℝ)
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf0 hpath
  have heq : (fun s : ℝ ↦ elemSymmTwo4 (1 + s • (1 : Fin 4 → ℝ)) ^ (-β)) =
      fun s : ℝ ↦ (6 * (1 + s) ^ 2) ^ (-β) := by
    ext s; congr 1
    simp only [elemSymmTwo4_def, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hline2 : HasDerivAt (fun s : ℝ ↦ (6 * (1 + s) ^ 2) ^ (-β))
      ((-β) * 12 * (6 : ℝ) ^ (-β - 1)) 0 := by
    have hbase : HasDerivAt (fun s : ℝ ↦ 6 * (1 + s) ^ 2) (12 : ℝ) 0 := by
      convert (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2).const_mul 6 using 1; norm_num
    have hr := hbase.rpow_const (p := -β) (Or.inl (by norm_num : (6 : ℝ) * (1 + 0) ^ 2 ≠ 0))
    convert hr using 1; simp only [add_zero, one_pow, mul_one]; ring
  rw [heq] at hline
  rw [iteratedFDeriv_one_apply, hline.unique hline2, pow_one] at h1
  have hpos : 0 < (-β) * 12 * (6 : ℝ) ^ (-β - 1) :=
    mul_pos (mul_pos (neg_pos.mpr hβ) (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)
  linarith

private lemma abs_coord_le_sum_abs_add_one (w : Fin 4 → ℝ) (i : Fin 4) :
    |w i| ≤ |w 0| + |w 1| + |w 2| + |w 3| + 1 := by
  fin_cases i <;> dsimp <;>
    linarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2), abs_nonneg (w 3)]

private lemma min4_le_coord (b : Fin 4 → ℝ) (i : Fin 4) :
    min (min (b 0) (b 1)) (min (b 2) (b 3)) ≤ b i := by
  fin_cases i
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

theorem norm_dot_pow_mul_exp_le {δ : ℝ} (hδ : 0 < δ) (w : Fin 4 → ℝ) (m : ℕ)
    {ξ : Fin 4 → ℝ} (hξ : ξ ∈ (piNonnegCone 4 : Set (Fin 4 → ℝ))) :
    ‖(∑ i : Fin 4, w i * ξ i) ^ m * Real.exp (-(δ * ∑ i : Fin 4, ξ i))‖ ≤
      ((|w 0| + |w 1| + |w 2| + |w 3| + 1) / δ) ^ m * (m.factorial : ℝ) := by
  set M := |w 0| + |w 1| + |w 2| + |w 3| + 1
  have hM : 0 < M := by positivity
  set S := ∑ i : Fin 4, ξ i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hξ i
  have hdot : |∑ i : Fin 4, w i * ξ i| ≤ M * S := calc
    |∑ i : Fin 4, w i * ξ i| ≤ ∑ i : Fin 4, |w i * ξ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 4, |w i| * ξ i := Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (hξ i)]
    _ ≤ ∑ i : Fin 4, M * ξ i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (abs_coord_le_sum_abs_add_one w i) (hξ i)
    _ = M * S := (Finset.mul_sum _ _ _).symm
  have hpow_exp : (δ * S) ^ m * Real.exp (-(δ * S)) ≤ (m.factorial : ℝ) := by
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m) : (0 : ℝ) < m.factorial)).mp
      (Real.pow_div_factorial_le_exp (δ * S) (mul_nonneg hδ.le hS) m)
    calc (δ * S) ^ m * Real.exp (-(δ * S))
        ≤ (Real.exp (δ * S) * (m.factorial : ℝ)) * Real.exp (-(δ * S)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (m.factorial : ℝ) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc |∑ i : Fin 4, w i * ξ i| ^ m * Real.exp (-(δ * S))
      ≤ (M * S) ^ m * Real.exp (-(δ * S)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdot m) (Real.exp_pos _).le
    _ = (M / δ) ^ m * ((δ * S) ^ m * Real.exp (-(δ * S))) := by
          rw [div_pow, mul_pow, mul_pow]; field_simp [hδ.ne']
    _ ≤ (M / δ) ^ m * (m.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_exp (pow_nonneg (div_nonneg hM.le hδ.le) m)


theorem iteratedDeriv_laplace_line {μ : Measure (Fin 4 → ℝ)} [IsFiniteMeasure μ]
    {b : Fin 4 → ℝ} (hb : b ∈ (piPosCone 4 : Set (Fin 4 → ℝ))) (w : Fin 4 → ℝ) :
    ∃ ε > 0, ∀ (k : ℕ) (s : ℝ), s ∈ Metric.ball (0 : ℝ) ε →
      iteratedDeriv k (fun t : ℝ ↦
        ∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
          Real.exp (-(∑ i : Fin 4, (b i - t * w i) * ξ i)) ∂μ) s =
        ∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
          (∑ i : Fin 4, w i * ξ i) ^ k *
            Real.exp (-(∑ i : Fin 4, (b i - s * w i) * ξ i)) ∂μ := by
  let δ : ℝ := min (min (b 0) (b 1)) (min (b 2) (b 3)) / 2
  have hδ : 0 < δ := by
    dsimp [δ]; linarith [lt_min (lt_min (hb 0) (hb 1)) (lt_min (hb 2) (hb 3))]
  let M : ℝ := |w 0| + |w 1| + |w 2| + |w 3| + 1
  have hM : 0 < M := by positivity
  let ε : ℝ := δ / M
  have hε : 0 < ε := div_pos hδ hM
  refine ⟨ε, hε, ?_⟩
  let ν : Measure (Fin 4 → ℝ) := μ.restrict (piNonnegCone 4 : Set (Fin 4 → ℝ))
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (measure_ne_top _ _)
  have hexp_bound : ∀ {t : ℝ}, t ∈ Metric.ball (0 : ℝ) ε →
      ∀ ξ ∈ (piNonnegCone 4 : Set (Fin 4 → ℝ)),
        δ * (∑ i : Fin 4, ξ i) ≤ ∑ i : Fin 4, (b i - t * w i) * ξ i := by
    intro t ht ξ hξ; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hξ i)
    have hbi : 2 * δ ≤ b i := by dsimp [δ]; linarith [min4_le_coord b i]
    have htw : t * w i ≤ δ := calc
      t * w i ≤ |t| * |w i| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ε * M := mul_le_mul ht.le (abs_coord_le_sum_abs_add_one w i) (abs_nonneg _) hε.le
      _ = δ := div_mul_cancel₀ δ hM.ne'
    linarith
  have hbd : ∀ (m : ℕ) {t : ℝ}, t ∈ Metric.ball (0 : ℝ) ε →
      ∀ ξ ∈ (piNonnegCone 4 : Set (Fin 4 → ℝ)),
        ‖(∑ i : Fin 4, w i * ξ i) ^ m * Real.exp (-(∑ i : Fin 4, (b i - t * w i) * ξ i))‖ ≤
          (M / δ) ^ m * (m.factorial : ℝ) := by
    intro m t ht ξ hξ
    have h1 := norm_dot_pow_mul_exp_le hδ w m hξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at h1 ⊢
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (hexp_bound ht ξ hξ))) (abs_nonneg _)) h1
  intro k; induction k with
  | zero => intro s _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro s hs
    have heq_ball : EqOn (iteratedDeriv k fun t : ℝ ↦
        ∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
          Real.exp (-(∑ i : Fin 4, (b i - t * w i) * ξ i)) ∂μ)
        (fun t : ℝ ↦ ∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
          (∑ i : Fin 4, w i * ξ i) ^ k * Real.exp (-(∑ i : Fin 4, (b i - t * w i) * ξ i)) ∂μ)
        (Metric.ball 0 ε) := fun t ht ↦ ih t ht
    rw [iteratedDeriv_succ,
      (heq_ball.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hs)).deriv_eq]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
      (F := fun t ξ ↦ (∑ i : Fin 4, w i * ξ i) ^ k *
        Real.exp (-(∑ i : Fin 4, (b i - t * w i) * ξ i)))
      (F' := fun t ξ ↦ (∑ i : Fin 4, w i * ξ i) ^ (k + 1) *
        Real.exp (-(∑ i : Fin 4, (b i - t * w i) * ξ i)))
      (bound := fun _ ↦ (M / δ) ^ (k + 1) * ((k + 1).factorial : ℝ)) (x₀ := s)
      (s := Metric.ball 0 ε) (Metric.isOpen_ball.mem_nhds hs)
      (Eventually.of_forall fun t ↦
        (continuous_dot4_pow_exp w (fun i ↦ b i - t * w i) k).aestronglyMeasurable)
      (Integrable.of_bound
        (continuous_dot4_pow_exp w (fun i ↦ b i - s * w i) k).aestronglyMeasurable _
        (by filter_upwards [ae_restrict_mem isClosed_piNonnegCone_local.measurableSet] with ξ hξ
            exact hbd k hs ξ hξ))
      (continuous_dot4_pow_exp w (fun i ↦ b i - s * w i) (k + 1)).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem isClosed_piNonnegCone_local.measurableSet] with ξ hξ t ht
          exact hbd (k + 1) ht ξ hξ)
      (integrable_const _)
      (Eventually.of_forall fun ξ t _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ -(∑ i : Fin 4, (b i - u * w i) * ξ i))
            (∑ i : Fin 4, w i * ξ i) t := by
          rw [show (fun u : ℝ ↦ -(∑ i : Fin 4, (b i - u * w i) * ξ i)) =
              fun u : ℝ ↦ -(∑ i : Fin 4, b i * ξ i) + u * (∑ i : Fin 4, w i * ξ i) by
            ext u; simp only [Fin.sum_univ_four]; ring]
          simpa using ((hasDerivAt_id' t).mul_const (∑ i : Fin 4, w i * ξ i)).const_add
            (-(∑ i : Fin 4, b i * ξ i))
        convert (hlin.exp).const_mul ((∑ i : Fin 4, w i * ξ i) ^ k) using 1
        rw [pow_succ]; ring)).2.deriv

theorem laplace_extends_to_lorentzCone {β : ℝ} {μ : Measure (Fin 4 → ℝ)} [IsFiniteMeasure μ]
    (hrep : ∀ x ∈ (piNonnegCone 4 : Set (Fin 4 → ℝ)),
      elemSymmTwo4 (x + 1) ^ (-β) =
        ∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)), Real.exp (-(∑ i : Fin 4, x i * ξ i)) ∂μ)
    {y : Fin 4 → ℝ} (hy : y ∈ lorentzOpenX) :
    ∫⁻ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
        ENNReal.ofReal (Real.exp (-(∑ i : Fin 4, (y i - 1) * ξ i))) ∂μ =
      ENNReal.ofReal (elemSymmTwo4 y ^ (-β)) := by
  let w : Fin 4 → ℝ := fun i ↦ max 1 (2 - y i)
  let a : Fin 4 → ℝ := y + w
  let b : Fin 4 → ℝ := a - 1
  have hw_pos : w ∈ (piPosCone 4 : Set (Fin 4 → ℝ)) := fun i ↦
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hb_pos : b ∈ (piPosCone 4 : Set (Fin 4 → ℝ)) := fun i ↦ by
    have hle : 2 - y i ≤ w i := le_max_right 1 (2 - y i); change 0 < (y i + w i) - 1; linarith
  obtain ⟨ε, hε, hderiv⟩ := iteratedDeriv_laplace_line (μ := μ) hb_pos w
  have heq_nhds : (fun t : ℝ ↦ elemSymmTwo4 (a - t • w) ^ (-β)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ ∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
        Real.exp (-(∑ i : Fin 4, (b i - t * w i) * ξ i)) ∂μ := by
    have hopen : IsOpen {t : ℝ | b - t • w ∈ (piPosCone 4 : Set (Fin 4 → ℝ))} :=
      (isOpen_piPosSet 4).preimage (continuous_const.sub (continuous_id.smul continuous_const))
    filter_upwards [hopen.mem_nhds (by simpa using hb_pos)] with t ht
    rw [← show (b - t • w) + 1 = a - t • w by ext i; simp [b]; ring,
      hrep (b - t • w) (fun i ↦ (ht i).le)]; rfl
  have hiter_eq : ∀ n : ℕ, iteratedDeriv n (fun t : ℝ ↦ elemSymmTwo4 (a - t • w) ^ (-β)) 0 =
      ∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
        (∑ i : Fin 4, w i * ξ i) ^ n * Real.exp (-(∑ i : Fin 4, b i * ξ i)) ∂μ := fun n ↦ by
    have h1 := congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ))) (eventuallyEq_iteratedFDeriv_e n heq_nhds)
    simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one,
      one_smul] at h1
    rw [h1, hderiv n 0 (Metric.mem_ball_self hε)]; simp
  have hhs := hasSum_iteratedDeriv_elemSymmTwo4_line (β := β) hy
  let δ₀ : ℝ := min (min (b 0) (b 1)) (min (b 2) (b 3))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min (hb_pos 0) (hb_pos 1)) (lt_min (hb_pos 2) (hb_pos 3))
  have hterm_lint : ∀ n : ℕ, ENNReal.ofReal ((n.factorial : ℝ)⁻¹ *
        iteratedDeriv n (fun s : ℝ ↦ elemSymmTwo4 (a - s • w) ^ (-β)) 0) =
      ∫⁻ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
        ENNReal.ofReal (((∑ i : Fin 4, w i * ξ i) ^ n / (n.factorial : ℝ)) *
          Real.exp (-(∑ i : Fin 4, b i * ξ i))) ∂μ := by
    intro n; rw [hiter_eq n, ← integral_const_mul]
    have : IsFiniteMeasure (μ.restrict (piNonnegCone 4 : Set (Fin 4 → ℝ))) :=
      isFiniteMeasure_restrict.mpr (measure_ne_top _ _)
    have hint : IntegrableOn (fun ξ : Fin 4 → ℝ ↦ (n.factorial : ℝ)⁻¹ *
        ((∑ i : Fin 4, w i * ξ i) ^ n * Real.exp (-(∑ i : Fin 4, b i * ξ i))))
        (piNonnegCone 4 : Set (Fin 4 → ℝ)) μ :=
      Integrable.of_bound
        (continuous_const.mul (continuous_dot4_pow_exp w b n)).aestronglyMeasurable
        ((n.factorial : ℝ)⁻¹ *
          (((|w 0| + |w 1| + |w 2| + |w 3| + 1) / δ₀) ^ n * (n.factorial : ℝ)))
        (by
          filter_upwards [ae_restrict_mem isClosed_piNonnegCone_local.measurableSet] with ξ hξ
          have hbx : δ₀ * ∑ i : Fin 4, ξ i ≤ ∑ i : Fin 4, b i * ξ i := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (min4_le_coord b i) (hξ i)
          have hbd := norm_dot_pow_mul_exp_le hδ₀ w n hξ
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hbd) (by positivity)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hbx)) (abs_nonneg _))
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    · refine lintegral_congr fun ξ ↦ ?_; congr 1; ring
    · filter_upwards [ae_restrict_mem isClosed_piNonnegCone_local.measurableSet] with ξ hξ
      have : 0 ≤ ∑ i : Fin 4, w i * ξ i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (hξ i)
      positivity
  have hsum_enn : ∑' n : ℕ, ∫⁻ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
        ENNReal.ofReal (((∑ i : Fin 4, w i * ξ i) ^ n / (n.factorial : ℝ)) *
          Real.exp (-(∑ i : Fin 4, b i * ξ i))) ∂μ =
      ENNReal.ofReal (elemSymmTwo4 y ^ (-β)) := by
    simp_rw [← hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ ?_) hhs.summable, hhs.tsum_eq]
    rw [hiter_eq n]
    exact mul_nonneg (by positivity) (setIntegral_nonneg isClosed_piNonnegCone_local.measurableSet
      fun ξ hξ ↦ mul_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hw_pos i).le (hξ i)) n) (Real.exp_pos _).le)
  have hmeas_t : ∀ n : ℕ, AEMeasurable (fun ξ : Fin 4 → ℝ ↦
      ENNReal.ofReal (((∑ i : Fin 4, w i * ξ i) ^ n / (n.factorial : ℝ)) *
        Real.exp (-(∑ i : Fin 4, b i * ξ i))))
      (μ.restrict (piNonnegCone 4 : Set (Fin 4 → ℝ))) := fun n ↦
    (ENNReal.measurable_ofReal.comp
      ((((continuous_dot4 w).pow n).div_const _).mul
        (Real.continuous_exp.comp (continuous_dot4 b).neg)).measurable).aemeasurable
  rw [← hsum_enn, ← lintegral_tsum hmeas_t]
  refine setLIntegral_congr_fun isClosed_piNonnegCone_local.measurableSet fun ξ hξ ↦ ?_
  have hdot : 0 ≤ ∑ i : Fin 4, w i * ξ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (hξ i)
  have hexp_hs : HasSum (fun n : ℕ ↦ ((∑ i : Fin 4, w i * ξ i) ^ n / (n.factorial : ℝ)) *
      Real.exp (-(∑ i : Fin 4, b i * ξ i)))
      (Real.exp (∑ i : Fin 4, w i * ξ i) * Real.exp (-(∑ i : Fin 4, b i * ξ i))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (∑ i : Fin 4, w i * ξ i)).mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hexp_hs.summable,
    hexp_hs.tsum_eq, ← Real.exp_add]
  congr 2; simp only [b, a, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring


end LorentzExtension

end Papers.arxiv_2501_13695
