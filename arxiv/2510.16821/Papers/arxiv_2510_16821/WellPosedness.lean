module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Plato, Bernd Hofmann, "Sparse
   variational regularization with oversmoothing penalty term in the scale of sequence spaces
   *", arXiv:2510.16821, https://arxiv.org/abs/2510.16821, DOI:
   https://doi.org/10.1088/1361-6420/ae57d4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.LpScaleOperators
public import Papers.arxiv_2510_16821.Defs
public import Papers.arxiv_2510_16821.IllPosedness

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Well-Posedness and Data Stability of Oversmoothing Tikhonov Regularization

Existence, subsequential strong `ℓ_r(ℕ, ℝ)` convergence, and data stability of minimizers for
`T_α^δ(u) = ‖A u - v^δ‖^σ + α ℛ_p(u)` across `(i)` `1 < r` with `0 < p ≤ r`, `(ii)` `0 < p ≤ 1 = r`,
and `(iii)` `p = 0`, proved under standard Lean axioms in `namespace Papers.arxiv_2510_16821`.

## Main declarations

* **Sparsity weak LSC**: `memℓp_zero_of_tendsto_weak_lp_of_bddAbove`,
  `norm_zero_le_liminf_of_tendsto_weak_lp_of_bddAbove`, `memℓp_zero_of_tendsto_weak_lp`,
  `norm_zero_le_liminf_of_tendsto_weak_lp`, `wei_sparsity_weak_lsc`.
* **Variational LSC & support stabilization**: `norm_le_liminf_of_tendsto_toWeakSpace`,
  `norm_rpow_le_liminf_of_tendsto_toWeakSpace`, `variational_sum_liminf_tendsto`,
  `eventually_support_eq_of_tendsto_coord_of_tendsto_norm_zero`,
  `tendsto_norm_inclusion_sub_zero_of_tendsto_coord_of_tendsto_norm_zero`,
  `tendsto_inclusion_of_tendsto_coord_of_tendsto_norm_zero`.
* **Well-posedness & data stability**: `exists_subseq_tendsto_tikhonovMinimizer`,
  `exists_tikhonovMinimizer`, `exists_subseq_tendsto_tikhonovMinimizer_of_isTikhonovMinimizer`,
  `tendsto_tikhonovFunctional_of_tendsto_data`,
  `exists_subseq_tendsto_tikhonovMinimizer_of_tendsto_data`,
  `exists_subseq_tendsto_weak_lp_a_of_tendsto_data`.

## Source correspondence

* `arXiv:2510.16821` (`main.tex`):
  - `\label{lem:Wei}`: Section 1 sparsity weak LSC theorems.
  - `\label{pro:well}` (cases `(i)`, `(ii)`, `(iii)`): Sections 2–3 existence and compactness.
  - Remark 1 (lines 389–391): Section 4 data-perturbation stability theorems.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_16821

open Filter Set Topology SequenceSpace
open scoped ENNReal NNReal ZeroAtInfty lp

/-! ### 1. Sparsity Weak Lower Semicontinuity on `ℓ_0(ℕ, ℝ)` -/

section WeiSparsityLSC
variable (a : ℝ) [Fact (1 ≤ ENNReal.ofReal a)] {u_n : ℕ → ℓ⁰(ℕ, ℝ)}
  {u₀ : ℓ^(ENNReal.ofReal a)(ℕ, ℝ)}

/-- A sequence in `ℓ_0(ℕ, ℝ)` with `BddAbove` support-cardinality gauge converging weakly in
`ℓ_a(ℕ, ℝ)` (`1 ≤ a`) to `u₀` has finite-support limit `Memℓp u₀ 0`. -/
theorem memℓp_zero_of_tendsto_weak_lp_of_bddAbove
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ)
      (lp.inclusion (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal a) (u_n n)))
      atTop (𝓝 (toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ) u₀)))
    (hbdd : BddAbove (Set.range fun n ↦ ‖u_n n‖)) : Memℓp (u₀ : ℕ → ℝ) 0 :=
  lp.memℓp_zero_of_tendsto_toWeakSpace_inclusion hweak hbdd

/-- Weak lower semicontinuity of `‖·‖_0` along `ℓ_0(ℕ, ℝ) ↪ ℓ_a(ℕ, ℝ)` (`1 ≤ a`) under `BddAbove`.
-/
theorem norm_zero_le_liminf_of_tendsto_weak_lp_of_bddAbove
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ)
      (lp.inclusion (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal a) (u_n n)))
      atTop (𝓝 (toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ) u₀)))
    (hbdd : BddAbove (Set.range fun n ↦ ‖u_n n‖)) :
    ‖(⟨u₀, memℓp_zero_of_tendsto_weak_lp_of_bddAbove a hweak hbdd⟩ : ℓ⁰(ℕ, ℝ))‖ ≤
      Filter.liminf (fun n ↦ ‖u_n n‖) atTop :=
  lp.norm_zero_le_liminf_of_tendsto_toWeakSpace_inclusion hweak hbdd

/-- A sequence in `ℓ_0(ℕ, ℝ)` with uniformly bounded `‖·‖_0` gauge converging weakly in `ℓ_a(ℕ, ℝ)`
(`1 ≤ a`) to `u₀` satisfies `Memℓp u₀ 0`. -/
theorem memℓp_zero_of_tendsto_weak_lp
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ)
      (lp.inclusion (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal a) (u_n n)))
      atTop (𝓝 (toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ) u₀)))
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖u_n n‖ ≤ M) : Memℓp (u₀ : ℕ → ℝ) 0 := by
  obtain ⟨M, hM⟩ := hbdd
  exact memℓp_zero_of_tendsto_weak_lp_of_bddAbove a hweak ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩

/-- Weak lower semicontinuity of `‖·‖_0` along `ℓ_0(ℕ, ℝ) ↪ ℓ_a(ℕ, ℝ)` (`1 ≤ a`) under an explicit
uniform bound `∃ M, ∀ n, ‖u_n n‖ ≤ M`. -/
theorem norm_zero_le_liminf_of_tendsto_weak_lp
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ)
      (lp.inclusion (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal a) (u_n n)))
      atTop (𝓝 (toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ) u₀)))
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖u_n n‖ ≤ M) :
    ‖(⟨u₀, memℓp_zero_of_tendsto_weak_lp a hweak hbdd⟩ : ℓ⁰(ℕ, ℝ))‖ ≤
      Filter.liminf (fun n ↦ ‖u_n n‖) atTop := by
  obtain ⟨M, hM⟩ := hbdd
  exact norm_zero_le_liminf_of_tendsto_weak_lp_of_bddAbove a hweak
    ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩

/-- Combined sparsity membership and weak lower semicontinuity for `u_n` in `ℓ_0(ℕ, ℝ)` converging
weakly in `ℓ_a(ℕ, ℝ)` (`1 ≤ a`) with uniformly bounded `‖·‖_0` gauge. -/
theorem wei_sparsity_weak_lsc
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ)
      (lp.inclusion (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal a) (u_n n)))
      atTop (𝓝 (toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ) u₀)))
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖u_n n‖ ≤ M) :
    ∃ hu₀ : Memℓp (u₀ : ℕ → ℝ) 0,
      ‖(⟨u₀, hu₀⟩ : ℓ⁰(ℕ, ℝ))‖ ≤ Filter.liminf (fun n ↦ ‖u_n n‖) atTop :=
  ⟨memℓp_zero_of_tendsto_weak_lp a hweak hbdd, norm_zero_le_liminf_of_tendsto_weak_lp a hweak hbdd⟩

end WeiSparsityLSC

/-! ### 2. Weak Misfit Semicontinuity, Sum-Liminf Convergence, and Support Stabilization -/

section VariationalAndSupportHelpers

private lemma rpow_le_liminf_of_le_liminf {x : ℕ → ℝ} {x₀ σ : ℝ}
    (hx_nn : ∀ k, 0 ≤ x k) (hx_bdd : ∃ C : ℝ, ∀ k, x k ≤ C)
    (hx₀_nn : 0 ≤ x₀) (hx₀_le : x₀ ≤ Filter.liminf x atTop) (hσ : 0 < σ) :
    x₀ ^ σ ≤ Filter.liminf (fun k ↦ x k ^ σ) atTop := by
  obtain ⟨C, hC⟩ := hx_bdd
  have hbdd_x : IsBoundedUnder (· ≥ ·) atTop x :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall hx_nn)⟩
  have hcobdd_pow : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ x k ^ σ) :=
    (Filter.isBoundedUnder_of ⟨(max C 0) ^ σ, fun k ↦
      Real.rpow_le_rpow (hx_nn k) ((hC k).trans (le_max_left C 0)) hσ.le⟩).isCobounded_ge
  have h0_le : 0 ≤ Filter.liminf (fun k ↦ x k ^ σ) atTop :=
    Filter.le_liminf_of_le hcobdd_pow
      (Filter.Eventually.of_forall fun k ↦ Real.rpow_nonneg (hx_nn k) σ)
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  rcases le_or_gt c 0 with hc0 | hc_pos
  · exact hc0.trans h0_le
  · have hr_lt : c ^ (1 / σ) < x₀ := by
      have hlt := Real.rpow_lt_rpow hc_pos.le hc (one_div_pos.mpr hσ)
      rwa [← Real.rpow_mul hx₀_nn, mul_one_div_cancel hσ.ne', Real.rpow_one] at hlt
    refine Filter.le_liminf_of_le hcobdd_pow <|
      (eventually_lt_of_lt_liminf (hr_lt.trans_le hx₀_le) hbdd_x).mono fun k hk ↦ ?_
    have hcr : (c ^ (1 / σ)) ^ σ = c := by
      rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hσ.ne', Real.rpow_one]
    exact hcr ▸ Real.rpow_le_rpow (Real.rpow_pos_of_pos hc_pos _).le hk.le hσ.le

/-- Sequential weak lower semicontinuity of the norm on a real normed space `V`. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {w : ℕ → V} {w₀ : V}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ V (w k)) atTop (𝓝 (toWeakSpace ℝ V w₀))) :
    ‖w₀‖ ≤ Filter.liminf (fun k ↦ ‖w k‖) atTop := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖w k‖) :=
    (Filter.isBoundedUnder_of ⟨C, fun k ↦ hC (w k) (Set.mem_range_self k)⟩).isCobounded_ge
  obtain ⟨f, hf_norm, hfw₀⟩ := exists_dual_vector'' ℝ w₀
  have hf_tend : Tendsto (fun k ↦ f (w k)) atTop (𝓝 ‖w₀‖) := by
    have h1 : Tendsto (fun k ↦ f (w k)) atTop (𝓝 (f w₀)) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ V).flip f).tendsto _).comp hw
    rwa [hfw₀] at h1
  have hf_le : ∀ k, f (w k) ≤ ‖w k‖ := fun k ↦ (le_abs_self _).trans
    ((f.le_opNorm (w k)).trans (mul_le_of_le_one_left (norm_nonneg (w k)) hf_norm))
  exact hf_tend.liminf_eq.symm.trans_le
    (liminf_le_liminf (Filter.Eventually.of_forall hf_le) hf_tend.isBoundedUnder_ge hcobdd)

/-- Sequential weak lower semicontinuity of `‖·‖ ^ σ` (`0 < σ`) on a real normed space `V`. -/
theorem norm_rpow_le_liminf_of_tendsto_toWeakSpace {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {w : ℕ → V} {w₀ : V} {σ : ℝ} (hσ : 0 < σ)
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ V (w k)) atTop (𝓝 (toWeakSpace ℝ V w₀))) :
    ‖w₀‖ ^ σ ≤ Filter.liminf (fun k ↦ ‖w k‖ ^ σ) atTop := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  exact rpow_le_liminf_of_le_liminf (fun k ↦ norm_nonneg (w k))
    ⟨C, fun k ↦ hC (w k) (Set.mem_range_self k)⟩ (norm_nonneg w₀)
    (norm_le_liminf_of_tendsto_toWeakSpace hw) hσ

/-- Variational sum-liminf convergence criterion: if `0 ≤ a_k`, `0 ≤ b_k`, `a₀ ≤ liminf_k a_k`,
`b₀ ≤ liminf_k b_k`, `0 < α`, `a_k + α * b_k → m`, and `m ≤ a₀ + α * b₀`, then `a₀ + α * b₀ = m`,
`b_k → b₀`, and `a_k → a₀`. -/
theorem variational_sum_liminf_tendsto {a b : ℕ → ℝ} {a₀ b₀ α m : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (ha₀ : a₀ ≤ Filter.liminf a atTop) (hb₀ : b₀ ≤ Filter.liminf b atTop)
    (hα : 0 < α) (hsum : Tendsto (fun k ↦ a k + α * b k) atTop (𝓝 m))
    (hm_le : m ≤ a₀ + α * b₀) :
    a₀ + α * b₀ = m ∧ Tendsto b atTop (𝓝 b₀) ∧ Tendsto a atTop (𝓝 a₀) := by
  have ha_bdd : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall ha_nn)⟩
  have hb_bdd : IsBoundedUnder (· ≥ ·) atTop b :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall hb_nn)⟩
  have hm_ge : a₀ + α * b₀ ≤ m := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (2 + α)
    have hε : 0 < ε := div_pos hδ (by linarith)
    have hev_a := eventually_lt_of_lt_liminf ((sub_lt_self a₀ hε).trans_le ha₀) ha_bdd
    have hev_b := eventually_lt_of_lt_liminf ((sub_lt_self b₀ hε).trans_le hb₀) hb_bdd
    have hev_s := (tendsto_order.mp hsum).2 (m + ε) (lt_add_of_pos_right m hε)
    obtain ⟨k, ⟨hka, hkb⟩, hks⟩ := ((hev_a.and hev_b).and hev_s).exists
    linarith [mul_lt_mul_of_pos_left hkb hα, mul_div_cancel₀ δ (by linarith : (2 + α) ≠ 0)]
  have hm_eq : a₀ + α * b₀ = m := le_antisymm hm_ge hm_le
  have hb_tend : Tendsto b atTop (𝓝 b₀) := by
    refine tendsto_order.mpr ⟨fun c hc ↦ eventually_lt_of_lt_liminf (hc.trans_le hb₀) hb_bdd,
      fun d hd ↦ ?_⟩
    let η : ℝ := α * (d - b₀) / 2
    have hη : 0 < η := half_pos (mul_pos hα (sub_pos.mpr hd))
    have hev_a := eventually_lt_of_lt_liminf ((sub_lt_self a₀ hη).trans_le ha₀) ha_bdd
    have hev_s := (tendsto_order.mp hsum).2 (m + η) (lt_add_of_pos_right m hη)
    refine (hev_a.and hev_s).mono fun k ⟨hka, hks⟩ ↦ lt_of_mul_lt_mul_left ?_ hα.le
    exact (show α * b k < m + η - (a₀ - η) by linarith).trans_eq
      (by rw [← hm_eq]; dsimp [η]; ring)
  have ha_tend : Tendsto a atTop (𝓝 a₀) := by
    have hsub := hsum.sub (hb_tend.const_mul α)
    rw [← hm_eq, add_sub_cancel_right] at hsub
    exact hsub.congr fun k ↦ add_sub_cancel_right (a k) (α * b k)
  exact ⟨hm_eq, hb_tend, ha_tend⟩

/-- Finite-dimensional support stabilization in `ℓ_0(ℕ, ℝ)`: coordinatewise convergence and
`‖u_k k‖_0 → ‖u₀‖_0` imply that eventually `‖u_k k‖_0 = ‖u₀‖_0` and the supports coincide. -/
theorem eventually_support_eq_of_tendsto_coord_of_tendsto_norm_zero
    {u_k : ℕ → ℓ⁰(ℕ, ℝ)} {u₀ : ℓ⁰(ℕ, ℝ)}
    (hcoord : ∀ i : ℕ, Tendsto (fun k ↦ u_k k i) atTop (𝓝 (u₀ i)))
    (hnorm : Tendsto (fun k ↦ ‖u_k k‖) atTop (𝓝 ‖u₀‖)) :
    ∀ᶠ k in atTop, ‖u_k k‖ = ‖u₀‖ ∧ {i : ℕ | u_k k i ≠ 0} = {i : ℕ | u₀ i ≠ 0} := by
  let S₀ : Finset ℕ := (lp.memℓp u₀).finite_dsupport.toFinset
  let S : ℕ → Finset ℕ := fun k ↦ (lp.memℓp (u_k k)).finite_dsupport.toFinset
  have hcard_tend : Tendsto (fun k ↦ ((S k).card : ℝ)) atTop (𝓝 (S₀.card : ℝ)) := by
    simpa only [S, S₀, lp.norm_eq_card_dsupport] using hnorm
  have hev_card : ∀ᶠ k in atTop, (S k).card = S₀.card := by
    refine (Metric.tendsto_nhds.mp hcard_tend (1 / 2) (by positivity)).mono fun k hk ↦ ?_
    rw [Real.dist_eq] at hk; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [abs_lt.mp hk, (by exact_mod_cast hlt : ((S k).card : ℝ) + 1 ≤ (S₀.card : ℝ))]
    · linarith [abs_lt.mp hk, (by exact_mod_cast hgt : (S₀.card : ℝ) + 1 ≤ ((S k).card : ℝ))]
  have hev_sub : ∀ᶠ k in atTop, S₀ ⊆ S k :=
    ((Filter.eventually_all_finset S₀).mpr fun i hi ↦
      (hcoord i).eventually_ne ((Set.Finite.mem_toFinset _).mp hi)).mono fun _ hk _ hi ↦
        (Set.Finite.mem_toFinset _).mpr (hk _ hi)
  refine (hev_card.and hev_sub).mono fun k ⟨hcard, hsub⟩ ↦ ?_
  have hSeq : S₀ = S k := Finset.eq_of_subset_of_card_le hsub hcard.le
  refine ⟨by rw [lp.norm_eq_card_dsupport, lp.norm_eq_card_dsupport, hcard], ?_⟩
  ext i; refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have hm : i ∈ S k := (lp.memℓp (u_k k)).finite_dsupport.mem_toFinset.mpr hi
    rw [← hSeq] at hm; exact (lp.memℓp u₀).finite_dsupport.mem_toFinset.mp hm
  · have hm : i ∈ S₀ := (lp.memℓp u₀).finite_dsupport.mem_toFinset.mpr hi
    rw [hSeq] at hm; exact (lp.memℓp (u_k k)).finite_dsupport.mem_toFinset.mp hm

/-- Coordinatewise convergence together with `‖u_k k‖_0 → ‖u₀‖_0` in `ℓ_0(ℕ, ℝ)` implies strong
convergence `‖u_k k - u₀‖_s → 0` in `ℓ_s(ℕ, ℝ)` for every `0 < s < ∞`. -/
theorem tendsto_norm_inclusion_sub_zero_of_tendsto_coord_of_tendsto_norm_zero
    {u_k : ℕ → ℓ⁰(ℕ, ℝ)} {u₀ : ℓ⁰(ℕ, ℝ)} {s : ℝ} (hs : 0 < s)
    (hcoord : ∀ i : ℕ, Tendsto (fun k ↦ u_k k i) atTop (𝓝 (u₀ i)))
    (hnorm : Tendsto (fun k ↦ ‖u_k k‖) atTop (𝓝 ‖u₀‖)) :
    Tendsto (fun k ↦ ‖lp.inclusion (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal s) (u_k k) -
      lp.inclusion zero_le u₀‖) atTop (𝓝 0) := by
  let w : ℕ → ℓ^(ENNReal.ofReal s)(ℕ, ℝ) := fun k ↦
    lp.inclusion (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal s) (u_k k) - lp.inclusion zero_le u₀
  suffices hpow : Tendsto (fun k ↦ ‖w k‖ ^ s) atTop (𝓝 0) by
    have h1 := (Real.continuousAt_rpow_const 0 (1 / s) (Or.inr (one_div_pos.mpr hs).le)).tendsto
      |>.comp hpow
    rw [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hs).ne'] at h1
    exact h1.congr fun k ↦ by
      rw [← Real.rpow_mul (lp.norm_nonneg' (w k)), mul_one_div_cancel hs.ne', Real.rpow_one]
  let S₀ : Finset ℕ := (lp.memℓp u₀).finite_dsupport.toFinset
  have hsum_tend : Tendsto (fun k ↦ ∑ i ∈ S₀, ‖u_k k i - u₀ i‖ ^ s) atTop (𝓝 0) := by
    have hterm : ∀ i ∈ S₀, Tendsto (fun k ↦ ‖u_k k i - u₀ i‖ ^ s) atTop (𝓝 0) := fun i _ ↦ by
      simpa only [sub_self, norm_zero, Real.zero_rpow hs.ne'] using
        ((hcoord i).sub_const (u₀ i)).norm.rpow_const (Or.inr hs.le)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum S₀ hterm
  refine hsum_tend.congr'
    ((eventually_support_eq_of_tendsto_coord_of_tendsto_norm_zero hcoord hnorm).mono
      fun k ⟨_, hsupp⟩ ↦ ?_)
  dsimp only
  have hs_toReal : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal hs.le
  have htsum := lp.norm_rpow_eq_tsum (by rw [hs_toReal]; exact hs) (w k)
  rw [hs_toReal] at htsum; rw [htsum, tsum_eq_sum]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [w, lp.coeFn_sub, Pi.sub_apply, lp.inclusion_apply]
  · intro i hi
    have hu₀_zero : u₀ i = 0 := by
      simpa only [S₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hi
    have huk_zero : u_k k i = 0 := by
      by_contra hne; exact (hsupp ▸ hne : i ∈ {j : ℕ | u₀ j ≠ 0}) hu₀_zero
    change ‖(w k : ℕ → ℝ) i‖ ^ s = 0
    simp only [w, lp.coeFn_sub, Pi.sub_apply, lp.inclusion_apply, huk_zero, hu₀_zero, sub_zero,
      norm_zero, Real.zero_rpow hs.ne']

/-- Norm-topology convergence in `ℓ_s(ℕ, ℝ)` (`1 ≤ s < ∞`) for sparse sequences with converging
coordinates and converging `‖·‖_0` norms. -/
theorem tendsto_inclusion_of_tendsto_coord_of_tendsto_norm_zero
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] {u_k : ℕ → ℓ⁰(ℕ, ℝ)} {u₀ : ℓ⁰(ℕ, ℝ)}
    (hcoord : ∀ i : ℕ, Tendsto (fun k ↦ u_k k i) atTop (𝓝 (u₀ i)))
    (hnorm : Tendsto (fun k ↦ ‖u_k k‖) atTop (𝓝 ‖u₀‖)) :
    Tendsto (fun k ↦ lp.inclusion (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal s) (u_k k))
      atTop (𝓝 (lp.inclusion zero_le u₀)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <|
    tendsto_norm_inclusion_sub_zero_of_tendsto_coord_of_tendsto_norm_zero
      (zero_lt_one.trans_le (one_le_of_fact_one_le_ofReal s)) hcoord hnorm

end VariationalAndSupportHelpers

/-! ### 3. Well-Posedness of Oversmoothing Tikhonov Regularization -/

section WellPosedness
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma exists_forall_le_prefix (f : ℕ → ℝ) : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n < N, f n ≤ B
  | 0 => ⟨0, le_rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => by
      obtain ⟨B, hB0, hB⟩ := exists_forall_le_prefix f N
      refine ⟨max B (f N), hB0.trans (le_max_left _ _), fun n hn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact (hB n hlt).trans (le_max_left _ _)
      · exact le_max_right _ _

private lemma exists_nonneg_upper_bound_of_tendsto {f : ℕ → ℝ} {m : ℝ}
    (hf : Tendsto f atTop (𝓝 m)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, f n ≤ K := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hf).2 (m + 1) (lt_add_one m))
  obtain ⟨B, hB0, hB⟩ := exists_forall_le_prefix f N
  refine ⟨max B (m + 1), hB0.trans (le_max_left _ _), fun n ↦ ?_⟩
  rcases lt_or_ge n N with hlt | hge
  · exact (hB n hlt).trans (le_max_left _ _)
  · exact (hN n hge).le.trans (le_max_right _ _)

private lemma norm_eq_of_eq_zero {q : ℝ≥0∞} (hq : q = 0) (u : lp (fun _ : ℕ ↦ ℝ) q)
    (v : ℓ⁰(ℕ, ℝ)) (huv : ∀ i, u i = v i) : ‖u‖ = ‖v‖ := by
  subst hq; congr 1; exact lp.ext (funext huv)

private lemma minimizer_and_tendsto_powerGauge_of_subseq {p r : ℝ} (hpr : p ≤ r)
    [Fact (1 ≤ ENNReal.ofReal r)] {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} {vδ : V}
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) {u_n : ℕ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hmin : Tendsto (fun n ↦ tikhonovFunctional hpr A vδ σ α (u_n n)) atTop
      (𝓝 (⨅ u, tikhonovFunctional hpr A vδ σ α u)))
    {u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hb₀ : lp.powerGauge u₀ ≤ Filter.liminf (fun k ↦ lp.powerGauge (u_n (φ k))) atTop)
    (hA_weak : Tendsto
      (fun k ↦ toWeakSpace ℝ V (A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k)))))
      atTop (𝓝 (toWeakSpace ℝ V (A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀))))) :
    IsTikhonovMinimizer hpr A vδ σ α u₀ ∧
      Tendsto (fun k ↦ lp.powerGauge (u_n (φ k))) atTop (𝓝 (lp.powerGauge u₀)) := by
  have hmis_weak : Tendsto
      (fun k ↦ toWeakSpace ℝ V
        (A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k))) - vδ))
      atTop (𝓝 (toWeakSpace ℝ V (A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀) - vδ))) := by
    simpa only [map_sub] using hA_weak.sub_const (toWeakSpace ℝ V vδ)
  have ha₀ := norm_rpow_le_liminf_of_tendsto_toWeakSpace hσ hmis_weak
  have hm_le : (⨅ u, tikhonovFunctional hpr A vδ σ α u) ≤
      ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀) - vδ‖ ^ σ + α * lp.powerGauge u₀ := by
    rw [← tikhonovFunctional_def hpr]
    exact ciInf_le (bddBelow_range_tikhonovFunctional hpr A vδ σ hα.le) u₀
  have hsum_tend : Tendsto
      (fun k ↦ ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k))) - vδ‖ ^ σ +
        α * lp.powerGauge (u_n (φ k)))
      atTop (𝓝 (⨅ u, tikhonovFunctional hpr A vδ σ α u)) := by
    simpa only [Function.comp_def, tikhonovFunctional_def] using hmin.comp hφ.tendsto_atTop
  obtain ⟨hm_eq, hgauge_tend, -⟩ := variational_sum_liminf_tendsto
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) σ)
    (fun k ↦ lp.powerGauge_nonneg (u_n (φ k))) ha₀ hb₀ hα hsum_tend hm_le
  rw [← tikhonovFunctional_def hpr] at hm_eq
  exact ⟨(isTikhonovMinimizer_iff_eq_iInf hpr A vδ σ hα.le u₀).mpr hm_eq, hgauge_tend⟩

private lemma finish_pos_exponent_subseq {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r)
    [Fact (1 ≤ ENNReal.ofReal r)] {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} {vδ : V}
    {σ α K : ℝ} (hσ : 0 < σ) (hα : 0 < α) {u_n : ℕ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hmin : Tendsto (fun n ↦ tikhonovFunctional hpr A vδ σ α (u_n n)) atTop
      (𝓝 (⨅ u, tikhonovFunctional hpr A vδ σ α u)))
    (hgauge : ∀ n, lp.powerGauge (u_n n) ≤ K / α)
    {w₀ : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hcoord : ∀ i : ℕ, Tendsto (fun k ↦ u_n (φ k) i) atTop (𝓝 (w₀ i)))
    (hA_weak : Tendsto
      (fun k ↦ toWeakSpace ℝ V (A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k)))))
      atTop (𝓝 (toWeakSpace ℝ V (A w₀)))) :
    ∃ u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ), IsTikhonovMinimizer hpr A vδ σ α u₀ ∧
      Tendsto (fun k ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k)) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀‖) atTop (𝓝 0) := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [ENNReal.toReal_ofReal hp.le]; exact hp
  have hbdd_sub : ∃ M, ∀ k, lp.powerGauge (u_n (φ k)) ≤ M := ⟨K / α, fun k ↦ hgauge (φ k)⟩
  let u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ) := ⟨w₀, lp.memℓp_of_tendsto_coord hp_pos hcoord hbdd_sub⟩
  have hw₀_eq : lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀ = w₀ := by ext i; simp [u₀]
  obtain ⟨hMin, hgauge_tend⟩ := minimizer_and_tendsto_powerGauge_of_subseq hpr hσ hα hmin hφ
    (lp.powerGauge_le_liminf_of_tendsto_coord hp_pos hcoord hbdd_sub) (hw₀_eq.symm ▸ hA_weak)
  have hpow_eq : ∀ v : ℓ^(ENNReal.ofReal p)(ℕ, ℝ), lp.powerGauge v = ‖v‖ ^ p := fun v ↦ by
    rw [powerGauge_ofReal_eq hp.le v, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  have hnorm_tend : Tendsto (fun k ↦ ‖u_n (φ k)‖) atTop (𝓝 ‖u₀‖) := by
    have h1 := (Real.continuousAt_rpow_const (‖u₀‖ ^ p) (1 / p)
      (Or.inr (one_div_pos.mpr hp).le)).tendsto.comp (by simpa only [hpow_eq] using hgauge_tend)
    have hinv : ∀ v : ℓ^(ENNReal.ofReal p)(ℕ, ℝ), (‖v‖ ^ p) ^ (1 / p) = ‖v‖ := fun v ↦ by
      rw [← Real.rpow_mul (lp.norm_nonneg' v), mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [hinv u₀] at h1; exact h1.congr fun k ↦ hinv (u_n (φ k))
  refine ⟨u₀, hMin, squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (radon_riesz_lp hp hcoord hnorm_tend)⟩
  rw [← map_sub]; exact norm_inclusion_ofReal_le hp hpr (u_n (φ k) - u₀)

variable [CompleteSpace V]

/-- **Subsequential strong `ℓ_r` convergence of Tikhonov minimizing sequences**: across all
exponents `0 ≤ p ≤ r` and `1 ≤ r < a`, every minimizing sequence `u_n` in `ℓ_p(ℕ, ℝ)` for
`tikhonovFunctional` admits a subsequence `u_n ∘ φ` converging strongly in `ℓ_r(ℕ, ℝ)` to a global
minimizer `u₀ ∈ ℓ_p(ℕ, ℝ)`. -/
theorem exists_subseq_tendsto_tikhonovMinimizer {p r a d₁ d₂ σ α : ℝ}
    (hp0 : 0 ≤ p) (hpr : p ≤ r) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)]
    (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) (hα : 0 < α) (vδ : V)
    {u_n : ℕ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hmin : Tendsto (fun n ↦ tikhonovFunctional hpr A vδ σ α (u_n n)) atTop
      (𝓝 (⨅ u, tikhonovFunctional hpr A vδ σ α u))) :
    ∃ (u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsTikhonovMinimizer hpr A vδ σ α u₀ ∧
      tikhonovExtended p A vδ σ α (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀) =
        (⨅ u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ), tikhonovExtended p A vδ σ α u) ∧
      Tendsto (fun k ↦ lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k)))
        atTop (𝓝 (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀)) ∧
      Tendsto (fun k ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k)) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀‖) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := exists_nonneg_upper_bound_of_tendsto hmin
  have hgauge : ∀ n, lp.powerGauge (u_n n) ≤ K / α := fun n ↦ by
    have hle := hK n; rw [tikhonovFunctional_def] at hle
    exact (le_div_iff₀' hα).mpr
      ((le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) σ)).trans hle)
  suffices hcore : ∃ (u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsTikhonovMinimizer hpr A vδ σ α u₀ ∧
      Tendsto (fun k ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k)) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀‖) atTop (𝓝 0) by
    obtain ⟨u₀, φ, hφ, hMin, hnorm0⟩ := hcore
    exact ⟨u₀, φ, hφ, hMin,
      (isTikhonovMinimizer_iff_tikhonovExtended_eq_iInf hpr A vδ σ hα.le u₀).mp hMin,
      tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0, hnorm0⟩
  let w_n : ℕ → ℓ^(ENNReal.ofReal r)(ℕ, ℝ) :=
    fun n ↦ lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n n)
  rcases hp0.eq_or_lt with hp_zero | hp_pos
  · -- Case (iii): p = 0 (sparse counting penalty via conditional stability in ℓ_a and Wei's lemma)
    have : Fact (1 ≤ ENNReal.ofReal a) :=
      fact_one_le_ofReal ((one_le_of_fact_one_le_ofReal r).trans hra.le)
    have ha1 : 1 < a := (one_le_of_fact_one_le_ofReal r).trans_lt hra
    have ha1_enn : 1 < ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans ha1)).mpr ha1
    have hp0' : p = 0 := hp_zero.symm
    let v_n : ℕ → ℓ⁰(ℕ, ℝ) := fun n ↦ lp.inclusion (by simp [hp0']) (u_n n)
    have hv_norm : ∀ n, ‖v_n n‖ = lp.powerGauge (u_n n) := fun n ↦ by
      rw [powerGauge_ofReal_eq hp0 (u_n n), ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
      exact (norm_eq_of_eq_zero (by simp [hp0']) (u_n n) (v_n n)
        fun i ↦ (lp.inclusion_apply _ _ i).symm).symm
    let y_n : ℕ → ℓ^(ENNReal.ofReal a)(ℕ, ℝ) :=
      fun n ↦ lp.inclusion (ENNReal.ofReal_le_ofReal hra.le) (w_n n)
    have hy_bound : ∀ n, ‖y_n n‖ ≤ (K ^ (1 / σ) + ‖vδ‖) / d₁ := fun n ↦ by
      have hmis_rpow : ‖A (w_n n) - vδ‖ ^ σ ≤ K := by
        have hle := hK n; rw [tikhonovFunctional_def] at hle
        exact (le_add_of_nonneg_right (mul_nonneg hα.le (lp.powerGauge_nonneg _))).trans hle
      have hmis : ‖A (w_n n) - vδ‖ ≤ K ^ (1 / σ) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) σ) hmis_rpow
          (one_div_pos.mpr hσ).le
        rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hσ.ne', Real.rpow_one] at h1
      have hAw : ‖A (w_n n)‖ ≤ K ^ (1 / σ) + ‖vδ‖ := by
        have htri := norm_add_le (A (w_n n) - vδ) vδ; rw [sub_add_cancel] at htri
        exact htri.trans (add_le_add_left hmis ‖vδ‖)
      exact (le_div_iff₀' (hA.d1_pos hra.le)).mpr ((hA.lower_bound hra.le (w_n n)).trans hAw)
    obtain ⟨y₀, φ, _, hφ, hy_weak⟩ :=
      lp.exists_subseq_toWeakSpace_tendsto_of_norm_le ha1_enn ENNReal.ofReal_ne_top hy_bound
    have hy_eq_inc : ∀ k, lp.inclusion (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal a) (v_n (φ k)) =
        y_n (φ k) := fun _ ↦ by ext i; simp [y_n, w_n, v_n]
    obtain ⟨hy₀_mem0, hv₀_lsc⟩ := wei_sparsity_weak_lsc a (u₀ := y₀)
      (by simpa only [hy_eq_inc] using hy_weak)
      ⟨K / α, fun k ↦ (hv_norm (φ k)).trans_le (hgauge (φ k))⟩
    let v₀ : ℓ⁰(ℕ, ℝ) := ⟨y₀, hy₀_mem0⟩
    let u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ) := lp.inclusion zero_le v₀
    have hv₀_norm : ‖v₀‖ = lp.powerGauge u₀ := by
      rw [powerGauge_ofReal_eq hp0 u₀, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
      exact (norm_eq_of_eq_zero (by simp [hp0']) u₀ v₀ fun i ↦ lp.inclusion_apply _ _ i).symm
    have hb₀ : lp.powerGauge u₀ ≤ Filter.liminf (fun k ↦ lp.powerGauge (u_n (φ k))) atTop := by
      rw [← hv₀_norm]; simpa only [hv_norm] using hv₀_lsc
    have hy₀_eq : lp.inclusion (ENNReal.ofReal_le_ofReal hra.le)
        (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀) = y₀ := by ext i; simp [u₀, v₀]
    have hB_weak : Tendsto (fun k ↦ toWeakSpace ℝ V (A (w_n (φ k)))) atTop
        (𝓝 (toWeakSpace ℝ V (A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀)))) := by
      have h1 := tendsto_toWeakSpace_scaleOperator hra.le (le_refl a) hA hy_weak
      have heqk : ∀ k, scaleOperator hra.le (le_refl a) hA (y_n (φ k)) = A (w_n (φ k)) := fun k ↦ by
        rw [scaleOperator_top, stabilityExtension_inclusion]
      have heq0 : scaleOperator hra.le (le_refl a) hA y₀ =
          A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀) := by
        rw [scaleOperator_top, ← hy₀_eq, stabilityExtension_inclusion]
      simpa only [heqk, heq0] using h1
    obtain ⟨hMin, hgauge_tend⟩ :=
      minimizer_and_tendsto_powerGauge_of_subseq hpr hσ hα hmin hφ hb₀ hB_weak
    have hv_tend : Tendsto (fun k ↦ ‖v_n (φ k)‖) atTop (𝓝 ‖v₀‖) := by
      simpa only [hv_norm, hv₀_norm] using hgauge_tend
    have hcoord : ∀ i : ℕ, Tendsto (fun k ↦ v_n (φ k) i) atTop (𝓝 (v₀ i)) := fun i ↦ by
      simpa only [y_n, w_n, v_n, v₀, lp.inclusion_apply] using
        lp.tendsto_apply_of_tendsto_toWeakSpace hy_weak i
    have hstrong := tendsto_norm_inclusion_sub_zero_of_tendsto_coord_of_tendsto_norm_zero
      (zero_lt_one.trans_le (one_le_of_fact_one_le_ofReal r)) hcoord hv_tend
    refine ⟨u₀, φ, hφ, hMin, hstrong.congr fun k ↦ ?_⟩
    congr 1; ext i; simp [v_n, u₀]
  · -- Positive penalty exponent 0 < p: bound ‖w_n n‖_r via ‖u_n n‖_p ≤ (K / α)^(1 / p)
    have hw_bound : ∀ n, ‖w_n n‖ ≤ (K / α) ^ (1 / p) := fun n ↦ by
      have hp_pow : ‖u_n n‖ ^ p ≤ K / α := by
        have hg := hgauge n
        rwa [powerGauge_ofReal_eq hp0 (u_n n),
          ite_eq_left_iff.mpr fun h ↦ absurd hp_pos h] at hg
      have hun : ‖u_n n‖ ≤ (K / α) ^ (1 / p) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (lp.norm_nonneg' _) p) hp_pow
          (one_div_pos.mpr hp_pos).le
        rwa [← Real.rpow_mul (lp.norm_nonneg' _), mul_one_div_cancel hp_pos.ne',
          Real.rpow_one] at h1
      exact (norm_inclusion_ofReal_le hp_pos hpr (u_n n)).trans hun
    rcases (one_le_of_fact_one_le_ofReal r).eq_or_lt with hr_eq1 | hr_gt1
    · -- Case (ii): 0 < p ≤ 1 = r (Banach–Alaoglu weak* sequential compactness on ℓ_1)
      have hr1 : r = 1 := hr_eq1.symm
      have hr_le1 : ENNReal.ofReal r ≤ 1 := by simp [hr1]
      let z_n : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ lp.inclusion hr_le1 (w_n n)
      have hz_bound : ∀ n, ‖z_n n‖ ≤ (K / α) ^ (1 / p) := fun n ↦
        (lp.norm_inclusion_le (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal r)).ne'
          hr_le1 (w_n n)).trans (hw_bound n)
      obtain ⟨z₀, φ, _, hφ, hz_ws⟩ := lp.exists_subseq_weakStar_tendsto_of_norm_le hz_bound
      let w₀ : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) := lp.inclusion Fact.out z₀
      have hinc_w₀ : lp.inclusion hr_le1 w₀ = z₀ := by ext i; simp [w₀]
      have hA_weak := hA.tendsto_toWeakSpace_of_tendsto_weakStar hr1 hra
        (u := fun k ↦ w_n (φ k)) (u₀ := w₀) (by simpa only [hinc_w₀] using hz_ws)
      have hcoord : ∀ i : ℕ, Tendsto (fun k ↦ u_n (φ k) i) atTop (𝓝 (w₀ i)) := fun i ↦ by
        simpa only [z_n, w_n, w₀, lp.inclusion_apply] using
          lp.tendsto_coord_of_tendsto_weakStar_one hz_ws i
      obtain ⟨u₀, hMin, hstrong⟩ :=
        finish_pos_exponent_subseq hp_pos hpr hσ hα hmin hgauge hφ hcoord hA_weak
      exact ⟨u₀, φ, hφ, hMin, hstrong⟩
    · -- Case (i): 0 < p ≤ r with 1 < r (reflexive weak sequential compactness on ℓ_r)
      have hr1_enn : 1 < ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr_gt1)).mpr hr_gt1
      obtain ⟨w₀, φ, _, hφ, hw_weak⟩ :=
        lp.exists_subseq_toWeakSpace_tendsto_of_norm_le hr1_enn ENNReal.ofReal_ne_top hw_bound
      have hcoord : ∀ i : ℕ, Tendsto (fun k ↦ u_n (φ k) i) atTop (𝓝 (w₀ i)) := fun i ↦ by
        simpa only [w_n, lp.inclusion_apply] using lp.tendsto_apply_of_tendsto_toWeakSpace hw_weak i
      obtain ⟨u₀, hMin, hstrong⟩ := finish_pos_exponent_subseq hp_pos hpr hσ hα hmin hgauge hφ
        hcoord (hA.tendsto_toWeakSpace hra.le hw_weak)
      exact ⟨u₀, φ, hφ, hMin, hstrong⟩

/-- **Existence of global Tikhonov minimizers**: for all `0 ≤ p ≤ r`, `1 ≤ r < a`, `0 < σ`,
`0 < α`, and `vδ : V`, there exists `u₀ ∈ ℓ_p(ℕ, ℝ)` minimizing `tikhonovFunctional` over
`ℓ_p(ℕ, ℝ)` and `tikhonovExtended` over `ℓ_r(ℕ, ℝ)`. -/
theorem exists_tikhonovMinimizer {p r a d₁ d₂ σ α : ℝ}
    (hp0 : 0 ≤ p) (hpr : p ≤ r) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)]
    (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) (hα : 0 < α) (vδ : V) :
    ∃ u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ),
      IsTikhonovMinimizer hpr A vδ σ α u₀ ∧
      tikhonovFunctional hpr A vδ σ α u₀ =
        (⨅ u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ), tikhonovFunctional hpr A vδ σ α u) ∧
      tikhonovExtended p A vδ σ α (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀) =
        (⨅ u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ), tikhonovExtended p A vδ σ α u) := by
  let f := tikhonovFunctional hpr A vδ σ α
  have hbdd := bddBelow_range_tikhonovFunctional hpr A vδ σ hα.le
  have hex : ∀ n : ℕ, ∃ u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ), f u < (⨅ w, f w) + 1 / (n + 1 : ℝ) :=
    fun n ↦ exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ w, f w) Nat.one_div_pos_of_nat)
  let u_n : ℕ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ) := fun n ↦ Classical.choose (hex n)
  have hupper : Tendsto (fun n : ℕ ↦ (⨅ w, f w) + 1 / (n + 1 : ℝ)) atTop (𝓝 (⨅ w, f w)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmin : Tendsto (fun n ↦ f (u_n n)) atTop (𝓝 (⨅ w, f w)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ ciInf_le hbdd (u_n n)) fun n ↦ (Classical.choose_spec (hex n)).le
  obtain ⟨u₀, _, _, hMin, hext, -, -⟩ :=
    exists_subseq_tendsto_tikhonovMinimizer hp0 hpr hra hσ hA hα vδ hmin
  exact ⟨u₀, hMin, (isTikhonovMinimizer_iff_eq_iInf hpr A vδ σ hα.le u₀).mp hMin, hext⟩

/-- Minimizing-sequence compactness phrased relative to a given Tikhonov minimizer `uMin`: if
`T_α^δ(u_n) → T_α^δ(uMin)`, then `u_n` admits a subsequence converging strongly in `ℓ_r(ℕ, ℝ)` to
a global minimizer `u₀ ∈ ℓ_p(ℕ, ℝ)`. -/
theorem exists_subseq_tendsto_tikhonovMinimizer_of_isTikhonovMinimizer {p r a d₁ d₂ σ α : ℝ}
    (hp0 : 0 ≤ p) (hpr : p ≤ r) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)]
    (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) (hα : 0 < α) {vδ : V}
    {uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)} (hMin : IsTikhonovMinimizer hpr A vδ σ α uMin)
    {u_n : ℕ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hmin : Tendsto (fun n ↦ tikhonovFunctional hpr A vδ σ α (u_n n)) atTop
      (𝓝 (tikhonovFunctional hpr A vδ σ α uMin))) :
    ∃ (u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsTikhonovMinimizer hpr A vδ σ α u₀ ∧
      Tendsto (fun k ↦ lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k)))
        atTop (𝓝 (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀)) ∧
      Tendsto (fun k ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k)) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀‖) atTop (𝓝 0) := by
  rw [(isTikhonovMinimizer_iff_eq_iInf hpr A vδ σ hα.le uMin).mp hMin] at hmin
  obtain ⟨u₀, φ, hφ, hMin₀, -, htend, hnorm0⟩ :=
    exists_subseq_tendsto_tikhonovMinimizer hp0 hpr hra hσ hA hα vδ hmin
  exact ⟨u₀, φ, hφ, hMin₀, htend, hnorm0⟩

end WellPosedness

/-! ### 4. Stability of Tikhonov Minimizers with Respect to Data Perturbations -/

section DataStability

/-- If perturbed data `v_n` converge in norm to `vδ` in `V` and `u_n n` minimizes the Tikhonov
functional at data `v_n n`, then `u_n` is a minimizing sequence for the unperturbed functional at
`vδ`. -/
theorem tendsto_tikhonovFunctional_of_tendsto_data {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p r σ α : ℝ}
    (hpr : p ≤ r) [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ) (hα : 0 ≤ α)
    (A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V) {vδ : V} {v_n : ℕ → V}
    (hv : Tendsto v_n atTop (𝓝 vδ)) {u_n : ℕ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hu_min : ∀ n : ℕ, IsTikhonovMinimizer hpr A (v_n n) σ α (u_n n)) :
    Tendsto (fun n ↦ tikhonovFunctional hpr A vδ σ α (u_n n)) atTop
      (𝓝 (⨅ u, tikhonovFunctional hpr A vδ σ α u)) := by
  let w_n : ℕ → ℓ^(ENNReal.ofReal r)(ℕ, ℝ) :=
    fun n ↦ lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n n)
  have hmis_le_vn : ∀ n : ℕ, ‖A (w_n n) - v_n n‖ ≤ ‖v_n n‖ := fun n ↦ by
    have h0 := (hu_min n).le hpr 0
    rw [tikhonovFunctional_zero, tikhonovFunctional_def] at h0
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hσ).mp
      ((le_add_of_nonneg_right (mul_nonneg hα (lp.powerGauge_nonneg _))).trans h0)
  obtain ⟨C, _, hC⟩ := exists_nonneg_upper_bound_of_tendsto hv.norm
  let M : ℝ := 2 * C + ‖vδ‖
  have hx_mem : ∀ n : ℕ, ‖A (w_n n) - vδ‖ ∈ Set.Icc 0 M := fun n ↦ by
    refine ⟨norm_nonneg _, ?_⟩
    have htri := norm_add_le (A (w_n n) - v_n n) (v_n n - vδ); rw [sub_add_sub_cancel] at htri
    linarith [hmis_le_vn n, hC n, norm_sub_le (v_n n) vδ]
  have hy_mem : ∀ n : ℕ, ‖A (w_n n) - v_n n‖ ∈ Set.Icc 0 M := fun n ↦
    ⟨norm_nonneg _, by linarith [hmis_le_vn n, hC n, norm_nonneg vδ]⟩
  have hunif : UniformContinuousOn (fun t : ℝ ↦ t ^ σ) (Set.Icc 0 M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      fun t _ ↦ (Real.continuousAt_rpow_const t σ (Or.inr hσ.le)).continuousWithinAt
  have hdiff_zero : Tendsto (fun n ↦ tikhonovFunctional hpr A vδ σ α (u_n n) -
      tikhonovFunctional hpr A (v_n n) σ α (u_n n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
    refine (tendsto_iff_norm_sub_tendsto_zero.mp hv |>.eventually (gt_mem_nhds hδ)).mono
      fun n hn ↦ ?_
    have hdist_xy : dist ‖A (w_n n) - vδ‖ ‖A (w_n n) - v_n n‖ < δ := by
      rw [Real.dist_eq]
      have hrev := abs_norm_sub_norm_le (A (w_n n) - vδ) (A (w_n n) - v_n n)
      rw [show (A (w_n n) - vδ) - (A (w_n n) - v_n n) = v_n n - vδ by abel] at hrev
      exact hrev.trans_lt hn
    simpa only [tikhonovFunctional_def, add_sub_add_right_eq_sub, Real.dist_eq, sub_zero] using
      hδ_unif ‖A (w_n n) - vδ‖ (hx_mem n) ‖A (w_n n) - v_n n‖ (hy_mem n) hdist_xy
  let m := ⨅ u, tikhonovFunctional hpr A vδ σ α u
  have hbdd := bddBelow_range_tikhonovFunctional hpr A vδ σ hα
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right m (half_pos hε))
  have hw_tend : Tendsto (fun n ↦ tikhonovFunctional hpr A (v_n n) σ α w) atTop
      (𝓝 (tikhonovFunctional hpr A vδ σ α w)) := by
    simp only [tikhonovFunctional_def]
    exact ((tendsto_const_nhds.sub hv).norm.rpow_const (Or.inr hσ.le)).add tendsto_const_nhds
  refine (((tendsto_order.mp hdiff_zero).2 (ε / 2) (half_pos hε)).and
    ((tendsto_order.mp hw_tend).2 (m + ε / 2) hw)).mono fun n ⟨hn1, hn2⟩ ↦ ?_
  have hlow : m ≤ tikhonovFunctional hpr A vδ σ α (u_n n) := ciInf_le hbdd (u_n n)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith [(hu_min n).le hpr w]

/-- **Data stability of Tikhonov minimizers**: if `v_n → vδ` in norm in `V` and each `u_n n`
minimizes `tikhonovFunctional` for data `v_n n`, then `u_n` admits a subsequence converging to a
Tikhonov minimizer `u₀` at `vδ` strongly in `ℓ_r(ℕ, ℝ)` (and consequently weakly in `ℓ_r(ℕ, ℝ)` and
weak$^*$ in `ℓ_1(ℕ, ℝ)` when `r = 1`). -/
theorem exists_subseq_tendsto_tikhonovMinimizer_of_tendsto_data {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p r a d₁ d₂ σ α : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ r) (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra.le d₁ d₂ A)
    (hα : 0 < α) {vδ : V} {v_n : ℕ → V} (hv : Tendsto v_n atTop (𝓝 vδ))
    {u_n : ℕ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hu_min : ∀ n : ℕ, IsTikhonovMinimizer hpr A (v_n n) σ α (u_n n)) :
    ∃ (u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsTikhonovMinimizer hpr A vδ σ α u₀ ∧
      Tendsto (fun k ↦ lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k)))
        atTop (𝓝 (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀)) ∧
      Tendsto (fun k ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k)) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ ℓ^(ENNReal.ofReal r)(ℕ, ℝ)
          (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k))))
        atTop (𝓝 (toWeakSpace ℝ ℓ^(ENNReal.ofReal r)(ℕ, ℝ)
          (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀))) ∧
      (∀ hr1 : r = 1, Tendsto
        (fun k ↦ StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
          (lp.inclusion (ENNReal.ofReal_le_one.mpr (hpr.trans_eq hr1)) (u_n (φ k)))))
        atTop (𝓝 (StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
          (lp.inclusion (ENNReal.ofReal_le_one.mpr (hpr.trans_eq hr1)) u₀))))) := by
  obtain ⟨u₀, φ, hφ, hMin₀, -, hstrong, hnorm0⟩ := exists_subseq_tendsto_tikhonovMinimizer
    hp0 hpr hra hσ hA hα vδ (tendsto_tikhonovFunctional_of_tendsto_data hpr hσ hα.le A hv hu_min)
  have hweak_r : Tendsto (fun k ↦ toWeakSpace ℝ ℓ^(ENNReal.ofReal r)(ℕ, ℝ)
        (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (u_n (φ k))))
      atTop (𝓝 (toWeakSpace ℝ ℓ^(ENNReal.ofReal r)(ℕ, ℝ)
        (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀))) := by
    have hcont := (toWeakSpaceCLM ℝ ℓ^(ENNReal.ofReal r)(ℕ, ℝ)).continuous.tendsto
      (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀)
    simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using hcont.comp hstrong
  refine ⟨u₀, φ, hφ, hMin₀, hstrong, hnorm0, hweak_r, fun hr1 ↦ ?_⟩
  have hr_le1 : ENNReal.ofReal r ≤ 1 := by simp [hr1]
  have h1 := ((lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) hr_le1).continuous.tendsto _).comp hstrong
  have h2 : Tendsto
      (fun k ↦ ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
        (lp.inclusion (ENNReal.ofReal_le_one.mpr (hpr.trans_eq hr1)) (u_n (φ k))))
      atTop (𝓝 (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
        (lp.inclusion (ENNReal.ofReal_le_one.mpr (hpr.trans_eq hr1)) u₀))) := by
    have hcont := (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).continuous.tendsto
      (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) hr_le1
        (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u₀))
    simpa only [Function.comp_def, lp.scaleInclusionCLM_apply, lp.inclusion_inclusion] using
      hcont.comp h1
  have hcont_ws :
      Continuous (StrongDual.toWeakDual : StrongDual ℝ C₀(ℕ, ℝ) → WeakDual ℝ C₀(ℕ, ℝ)) :=
    WeakBilin.continuous_of_continuous_eval _ fun w ↦ continuous_eval_const w
  exact (hcont_ws.tendsto _).comp h2

/-- Weak `ℓ_a(ℕ, ℝ)` stability corollary of data perturbation stability as `v_n → vδ` in `V`. -/
theorem exists_subseq_tendsto_weak_lp_a_of_tendsto_data {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p r a d₁ d₂ σ α : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ r) (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)] (hσ : 0 < σ)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra.le d₁ d₂ A)
    (hα : 0 < α) {vδ : V} {v_n : ℕ → V} (hv : Tendsto v_n atTop (𝓝 vδ))
    {u_n : ℕ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hu_min : ∀ n : ℕ, IsTikhonovMinimizer hpr A (v_n n) σ α (u_n n)) :
    ∃ (u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsTikhonovMinimizer hpr A vδ σ α u₀ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ)
          (lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra.le)) (u_n (φ k))))
        atTop (𝓝 (toWeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ)
          (lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra.le)) u₀))) := by
  obtain ⟨u₀, φ, hφ, hMin₀, hstrong, -, -, -⟩ :=
    exists_subseq_tendsto_tikhonovMinimizer_of_tendsto_data hp0 hpr hra hσ hA hα hv hu_min
  let T : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] WeakSpace ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ) :=
    (toWeakSpaceCLM ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ)).comp
      (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra.le))
  refine ⟨u₀, φ, hφ, hMin₀, ?_⟩
  simpa only [Function.comp_def, T, ContinuousLinearMap.comp_apply, lp.scaleInclusionCLM_apply,
    lp.inclusion_inclusion, toWeakSpaceCLM_eq_toWeakSpace] using (T.continuous.tendsto _).comp
      hstrong

end DataStability

end Papers.arxiv_2510_16821
