module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "Exponential convergence of multiagent systems with lack of connection",
   arXiv:2510.11334, https://arxiv.org/abs/2510.11334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11334.Defs
public import Papers.arxiv_2510_11334.MainResult

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2510_11334.WellPosedness

/-!
# Persistent Excitation and Integral Scrambling Coefficient Consequences

Quantitative exponential convergence and consensus theorems under standard Lean axioms for
first-order cooperative multiagent systems on $\mathbb{R}^d$ under Persistent Excitation and
Integral Scrambling Coefficients (`arXiv:2510.11334v1`, Sections 4.1 and 4.2).

## Main declarations

* `peRate`, `peRate_eq_nonlinearRateSharp`, `peRate_pos`, `peRate_lt_one`: single-period diameter
  contraction factor
  $1 - \frac{1}{2} \frac{\underline{m}\mu T}{N + \underline{m}\mu T}
  \exp\bigl(-2\frac{N - 1}{N} T \overline{m}\bigr)$ under Persistent Excitation.
* `persistentExcitation_discrete_est`, `persistentExcitation_continuous_est`,
  `persistentExcitation_reachesConsensus`, `persistentExcitation_linear_discrete_est`,
  `persistentExcitation_linear_reachesConsensus`: discrete and continuous-time exponential diameter
  decay and consensus under Persistent Excitation.
* `scramblingTupleStep`, `exists_iterate_scramblingTupleStep_eq_singleton`,
  `isGloballyReachable_of_scrambling_selector`, `isGloballyReachable_of_scrambling_digraph`,
  `exists_globallyReachable_connGraph_of_isIntegralScrambling`: pairwise scrambling tuple-shrinking
  operator $\Gamma$, termination in at most $N - 1$ iterations on $N$-tuples, and global
  reachability of $(T, \mu)$-connectivity digraphs with length at most $N - 1$.
* `scrambling_period_contraction_of_bounds`, `isc_period_contraction`,
  `isc_one_period_discrete_est`, `isc_one_period_continuous_est`: sharp single-period diameter
  contraction over $[t_0, t_0 + T]$ under Integral Scrambling Coefficients via one-step barrier
  estimates and affine reflection symmetry.
* `iscRate`, `iscRate_pos`, `iscRate_lt_one`, `isc_discrete_est`, `isc_reachesConsensus`,
  `isc_linear_discrete_est`, `isc_linear_reachesConsensus`: exact verbatim multi-period exponential
  diameter bound at $n (N - 1) 2^{N(N - 1)} T$ and global consensus under Integral Scrambling
  Coefficients.
* `exists_isc_without_constant_moreau_graph`: genuine three-agent dyadically switching leader
  system satisfying `IsBoundedWeights` and `IsIntegralScrambling` while admitting no constant
  Moreau subdigraph with a globally reachable vertex at any period $T' > 0$ and threshold
  $\mu' > 0$.

## Source correspondence

* `PE1st2ndArxiv.tex` (`arXiv:2510.11334v1`):
  * Section 4.1 (`\label{s-consequences}`, lines 629–645): `peRate`,
    `persistentExcitation_discrete_est`, `persistentExcitation_continuous_est`,
    `persistentExcitation_reachesConsensus`.
  * Section 4.2 (`\label{s-ISC}`, `\eqref{est-ISC}`, lines 647–725): `scramblingTupleStep`,
    `isGloballyReachable_of_scrambling_digraph`,
    `exists_globallyReachable_connGraph_of_isIntegralScrambling`, `isc_period_contraction`,
    `isc_one_period_discrete_est`, `iscRate`, `isc_discrete_est`, `isc_reachesConsensus`,
    `exists_isc_without_constant_moreau_graph`.
-/

@[expose] public section

open Filter Function MeasureTheory Relation Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_11334

/-! ### Private diameter and Carathéodory projection helpers -/

section PrivateHelpers

private noncomputable def consRescaledWeight {N : ℕ} (Mtilde : Fin N → Fin N → ℝ → ℝ)
    (t₀ mOver : ℝ) (i j : Fin N) (u : ℝ) : ℝ :=
  (1 / mOver) * Mtilde i j (t₀ + u / mOver)

private noncomputable def consRescaledProj {N d : ℕ} (x : ℝ → Fin N → Euc d)
    (t₀ mOver : ℝ) (v : Euc d) (u : ℝ) (i : Fin N) : ℝ :=
  inner ℝ (x (t₀ + u / mOver) i) v

private theorem cons_rescaled_proj_isScalarUnitLinearSol {N d : ℕ}
    {Mtilde : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {t₀ mOver : ℝ} (ht₀ : 0 ≤ t₀) (hmOver : 0 < mOver)
    (hMtilde_meas : ∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0)))
    (hx : IsLinearSol Mtilde x)
    (hbnd : ∀ i j, ∀ s ≥ t₀, 0 ≤ Mtilde i j s ∧ Mtilde i j s ≤ mOver)
    (v : Euc d) :
    IsScalarUnitLinearSol (consRescaledWeight Mtilde t₀ mOver)
      (consRescaledProj x t₀ mOver v) := by
  obtain ⟨hx_ac, hx_deriv⟩ := (isLinearSol_def Mtilde x).mp hx
  have hx_cont_on : ∀ b, t₀ ≤ b → ∀ k : Fin N, ContinuousOn (fun s ↦ x s k) (Icc t₀ b) :=
    fun b hb k ↦ uIcc_of_le hb ▸ (hx_ac t₀ b ht₀ hb k).continuousOn
  have hMtilde_int : ∀ b, t₀ ≤ b → ∀ i j : Fin N, IntegrableOn (Mtilde i j) (Icc t₀ b) :=
    fun b _ i j ↦ IntegrableOn.of_bound measure_Icc_lt_top
      ((hMtilde_meas i j).mono_set fun _ hs ↦ ht₀.trans hs.1) mOver <| by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_of_nonneg (hbnd i j s hs.1).1]; exact (hbnd i j s hs.1).2
  have hrhs_int : ∀ b, t₀ ≤ b → ∀ i : Fin N,
      IntegrableOn (fun s ↦ linearRHS Mtilde s (x s) i) (Icc t₀ b) := fun b hb i ↦ by
    have hfn : (fun s ↦ linearRHS Mtilde s (x s) i) =
        fun s ↦ (1 / (N : ℝ)) • ∑ j : Fin N, Mtilde i j s • (x s j - x s i) :=
      funext fun s ↦ linearRHS_def Mtilde s (x s) i
    rw [hfn]
    exact Integrable.smul (1 / (N : ℝ)) (integrableOn_sum Finset.univ fun j _ ↦
      integrableOn_smul_continuousOn (hMtilde_int b hb i j)
        ((hx_cont_on b hb j).sub (hx_cont_on b hb i)))
  let Lv : Euc d →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Euc d)) v
  have hLv_eq : ∀ z : Euc d, Lv z = inner ℝ z v := fun z ↦
    (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Euc d)).trans (real_inner_comm z v)
  let g : Fin N → ℝ → ℝ := fun i ξ ↦
    (1 / (N : ℝ)) * ∑ j : Fin N, Mtilde i j ξ * (inner ℝ (x ξ j) v - inner ℝ (x ξ i) v)
  have hx_proj_int : ∀ s ≥ t₀, ∀ i : Fin N,
      inner ℝ (x s i) v = inner ℝ (x t₀ i) v + ∫ ξ in t₀..s, g i ξ := fun s hs i ↦ by
    have hd_i : ∀ᵐ ξ ∂volume.restrict (Icc t₀ s),
        HasDerivAt (fun r ↦ x r i) (linearRHS Mtilde ξ (x ξ) i) ξ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hξ ↦ ht₀.trans hξ.1)
        hx_deriv] with ξ hξ; exact hξ i
    have heq := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hs (hrhs_int s hs i)).mp ⟨hx_ac t₀ s ht₀ hs i, hd_i⟩) s ⟨hs, le_rfl⟩
    have hi_sub : IntervalIntegrable (fun ξ ↦ linearRHS Mtilde ξ (x ξ) i) volume t₀ s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr (hrhs_int s hs i)
    have h1 := congrArg Lv heq
    rw [map_add, ← Lv.intervalIntegral_comp_comm hi_sub, hLv_eq, hLv_eq] at h1
    rw [h1]; congr 1
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    change Lv (linearRHS Mtilde ξ (x ξ) i) = g i ξ
    rw [linearRHS_def, map_smul, map_sum, smul_eq_mul]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_sub, smul_eq_mul, hLv_eq, hLv_eq]
  have hmeas_hat : ∀ i j,
      AEStronglyMeasurable (consRescaledWeight Mtilde t₀ mOver i j) (volume.restrict (Ici 0)) := by
    intro i j
    have hind := (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr (hMtilde_meas i j)
    have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ t₀ + mOver⁻¹ • u) volume volume :=
      (measurePreserving_add_left volume t₀).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hmOver.ne'))
    refine (((hind.comp_quasiMeasurePreserving hqmp).restrict).const_mul (1 / mOver)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    have hu0 : 0 ≤ u := hu
    have harg : 0 ≤ t₀ + mOver⁻¹ • u := by rw [smul_eq_mul]; positivity
    change (1 / mOver) * ((Ici (0 : ℝ)).indicator (Mtilde i j) (t₀ + mOver⁻¹ • u)) = _
    have heq_arg : t₀ + mOver⁻¹ • u = t₀ + u / mOver := by rw [smul_eq_mul, div_eq_inv_mul]
    rw [indicator_of_mem harg, heq_arg]; rfl
  have hbnd_hat : ∀ i j, ∀ u ≥ 0, consRescaledWeight Mtilde t₀ mOver i j u ∈ Icc (0 : ℝ) 1 := by
    intro i j u hu
    have hb := hbnd i j (t₀ + u / mOver) (by linarith [div_nonneg hu hmOver.le])
    exact ⟨mul_nonneg (by positivity) hb.1,
      (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans_eq (one_div_mul_cancel hmOver.ne')⟩
  let y := consRescaledProj x t₀ mOver v
  let Mhat := consRescaledWeight Mtilde t₀ mOver
  have hy_cont : ∀ a b, 0 ≤ a → a ≤ b → ∀ i, ContinuousOn (fun u ↦ y u i) (Icc a b) := by
    intro a b ha hab i
    have hB : t₀ ≤ t₀ + b / mOver := by linarith [div_nonneg (ha.trans hab) hmOver.le]
    have hg_cont : ContinuousOn (fun u : ℝ ↦ t₀ + u / mOver) (Icc a b) :=
      continuousOn_const.add ((continuous_id.div_const mOver).continuousOn)
    have hg_maps : MapsTo (fun u : ℝ ↦ t₀ + u / mOver) (Icc a b) (Icc t₀ (t₀ + b / mOver)) :=
      fun u hu ↦ ⟨by linarith [div_nonneg (ha.trans hu.1) hmOver.le],
        add_le_add_right (div_le_div_of_nonneg_right hu.2 hmOver.le) t₀⟩
    exact (Lv.continuous.comp_continuousOn ((hx_cont_on _ hB i).comp hg_cont hg_maps)).congr
      fun u _ ↦ (hLv_eq _).symm
  let rhs1D : Fin N → ℝ → ℝ := fun i r ↦
    (1 / (N : ℝ)) * ∑ j : Fin N, Mhat i j r * (y r j - y r i)
  have hrhs1D_int : ∀ b, 0 ≤ b → ∀ i, IntegrableOn (rhs1D i) (Icc 0 b) := fun b hb i ↦ by
    refine Integrable.smul (1 / (N : ℝ)) (integrableOn_sum Finset.univ fun j _ ↦ ?_)
    have hMj : IntegrableOn (Mhat i j) (Icc 0 b) := IntegrableOn.of_bound measure_Icc_lt_top
      ((hmeas_hat i j).mono_set Icc_subset_Ici_self) 1 <| by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        rw [Real.norm_of_nonneg (hbnd_hat i j r hr.1).1]; exact (hbnd_hat i j r hr.1).2
    have hdiff_c : ContinuousOn (fun r ↦ y r j - y r i) (Icc 0 b) :=
      (hy_cont 0 b le_rfl hb j).sub (hy_cont 0 b le_rfl hb i)
    simpa only [smul_eq_mul] using integrableOn_smul_continuousOn hMj hdiff_c
  have hy_from_zero : ∀ u ≥ 0, ∀ i, y u i = y 0 i + ∫ r in (0 : ℝ)..u, rhs1D i r := by
    intro u hu i
    have hs : t₀ ≤ t₀ + u / mOver := by linarith [div_nonneg hu hmOver.le]
    have hcongr : ∫ r in (0 : ℝ)..u, rhs1D i r =
        ∫ r in (0 : ℝ)..u, (1 / mOver) * g i (t₀ + r / mOver) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [rhs1D, Mhat, consRescaledWeight, y, consRescaledProj, g]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcov : ∫ r in (0 : ℝ)..u, rhs1D i r = ∫ ξ in t₀..(t₀ + u / mOver), g i ξ := by
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (f := fun z ↦ g i (t₀ + z)) hmOver.ne',
        intervalIntegral.integral_comp_add_left, smul_eq_mul, zero_div, add_zero]
      field_simp [hmOver.ne']
    dsimp only [y, consRescaledProj]
    rw [zero_div, add_zero, hx_proj_int (t₀ + u / mOver) hs i, hcov]
  rw [isScalarUnitLinearSol_iff_eq_add_intervalIntegral hmeas_hat hbnd_hat]
  refine ⟨hy_cont, fun a b ha hab i t ht ↦ ?_⟩
  have hi_0a : IntervalIntegrable (rhs1D i) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      ((hrhs1D_int b (ha.trans hab) i).mono_set (Icc_subset_Icc_right hab))
  have hi_at : IntervalIntegrable (rhs1D i) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hrhs1D_int b (ha.trans hab) i).mono_set (Icc_subset_Icc ha ht.2))
  linarith [intervalIntegral.integral_add_adjacent_intervals hi_0a hi_at,
    hy_from_zero a ha i, hy_from_zero t (ha.trans ht.1) i]

end PrivateHelpers

/-! ### Persistent excitation rate and exponential convergence -/

section PersistentExcitation

/-- Single-period diameter contraction factor
$1 - \frac{1}{2} \frac{\underline{m}\mu T}{N + \underline{m}\mu T}
\exp\bigl(-2 \frac{N - 1}{N} T \overline{m}\bigr)$ under Persistent Excitation. -/
noncomputable def peRate (N : ℕ) (T μ mUnder mOver : ℝ) : ℝ :=
  1 - (1 / 2) * ((mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)) *
    Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * T * mOver)

/-- Definitional unfolding of `peRate`. -/
theorem peRate_def (N : ℕ) (T μ mUnder mOver : ℝ) :
    peRate N T μ mUnder mOver =
      1 - (1 / 2) * ((mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)) *
        Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * T * mOver) := rfl

/-- Exact agreement between `peRate` and `nonlinearRateSharp` at unit graph length $d^* = 1$. -/
theorem peRate_eq_nonlinearRateSharp (N : ℕ) (T μ mUnder mOver : ℝ) :
    peRate N T μ mUnder mOver = nonlinearRateSharp N 1 T μ mUnder mOver := by
  rw [peRate_def, nonlinearRateSharp_def, pow_one, Nat.cast_one, mul_one]

/-- Specialization of `peRate` at unit interaction bounds $\underline{m} = \overline{m} = 1$. -/
@[simp, grind =]
theorem peRate_one_one (N : ℕ) (T μ : ℝ) :
    peRate N T μ 1 1 = linearRateSharp N 1 T μ := by
  rw [peRate_eq_nonlinearRateSharp, nonlinearRateSharp_one_one]

/-- Strict positivity $0 < \mathrm{peRate}$ when $1 \le N$, $0 < T$, $0 < \mu$,
$0 < \underline{m}$, and $0 < \overline{m}$. -/
theorem peRate_pos {N : ℕ} (hN : 1 ≤ N) {T μ mUnder mOver : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hmUnder : 0 < mUnder) (hmOver : 0 < mOver) :
    0 < peRate N T μ mUnder mOver := by
  rw [peRate_eq_nonlinearRateSharp]
  exact nonlinearRateSharp_pos hN 1 hT hμ hmUnder hmOver

/-- Strict contractivity $\mathrm{peRate} < 1$ when $1 \le N$, $0 < T$, $0 < \mu$,
$0 < \underline{m}$, and $0 < \overline{m}$. -/
theorem peRate_lt_one {N : ℕ} (hN : 1 ≤ N) {T μ mUnder mOver : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hmUnder : 0 < mUnder) (hmOver : 0 < mOver) :
    peRate N T μ mUnder mOver < 1 := by
  rw [peRate_eq_nonlinearRateSharp]
  exact nonlinearRateSharp_lt_one hN 1 hT hμ hmUnder hmOver

/-- Ordering `peRate ≤ nonlinearRateStated N 1` when $1 \le N$, $0 < T$, $0 < \mu$,
$0 < \underline{m}$, and $0 < \overline{m}$. -/
theorem peRate_le_nonlinearRateStated {N : ℕ} (hN : 1 ≤ N) {T μ mUnder mOver : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hmUnder : 0 < mUnder) (hmOver : 0 < mOver) :
    peRate N T μ mUnder mOver ≤ nonlinearRateStated N 1 T μ mUnder mOver := by
  rw [peRate_eq_nonlinearRateSharp]
  exact nonlinearRateSharp_le_nonlinearRateStated hN 1 hT hμ hmUnder hmOver

/-- Whenever $1 \le N$, $M$ has $[0, 1]$-bounded weights, and Persistent Excitation holds with
parameters $(T, \mu)$, the threshold satisfies $\mu \le 1$. -/
theorem mu_le_one_of_isPersistentExcitation {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hPE : IsPersistentExcitation M T μ) : μ ≤ 1 := by
  obtain ⟨hT, _, hint⟩ := (isPersistentExcitation_iff M T μ).mp hPE
  let i₀ : Fin N := ⟨0, hN⟩
  have hedge := hint i₀ i₀ 0 le_rfl
  rw [zero_add] at hedge
  have hi := (intervalIntegrable_of_isBoundedWeights (a := 0) (b := T) hM i₀ i₀ le_rfl hT.le).1
  have hle := intervalIntegral.integral_mono_on hT.le hi intervalIntegrable_const
    fun s hs ↦ hM.le_one i₀ i₀ hs.1
  have hconst : (∫ _s in (0 : ℝ)..T, (1 : ℝ)) = T := by simp [intervalIntegral.integral_const]
  rw [hconst] at hle
  exact hedge.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
    (one_div_mul_cancel hT.ne'))

/-- Discrete-time exponential diameter decay at multiples $n T$ for nonlinear first-order
cooperative multiagent systems under Persistent Excitation. -/
theorem persistentExcitation_discrete_est {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hPE : IsPersistentExcitation M T μ) (n : ℕ) :
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    stateDiam (x ((n : ℝ) * T)) ≤ (peRate N T μ mUnder mOver) ^ n * stateDiam (x 0) := by
  by_cases hN2 : 2 ≤ N
  · obtain ⟨hT, hμ, _⟩ := (isPersistentExcitation_iff M T μ).mp hPE
    let I : Fin N := ⟨0, by omega⟩
    let GStar : Digraph (Fin N) := connGraph M T μ 0
    obtain ⟨hReach, hdStar⟩ := graphLength_eq_one_of_isPersistentExcitation hN2 hPE I le_rfl
    have htop0 : GStar = ⊤ := connGraph_eq_top_of_isPersistentExcitation hPE le_rfl
    have hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T) := fun k ↦ by
      have hk_nn : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT.le
      rw [htop0, connGraph_eq_top_of_isPersistentExcitation hPE hk_nn]
    have hmain := corollary2_discrete_sharp hT hμ hM hW hx hReach hG n
    dsimp only at hmain ⊢
    rw [hdStar, Nat.cast_one, one_mul, ← peRate_eq_nonlinearRateSharp] at hmain
    exact hmain
  · dsimp only
    rw [stateDiam_eq_zero_of_le_one (by omega) (x ((n : ℝ) * T)),
      stateDiam_eq_zero_of_le_one (by omega) (x 0), mul_zero]

/-- Continuous-time exponential diameter decay across $[n T, (n + 1) T]$ for nonlinear first-order
cooperative systems under Persistent Excitation ($2 \le N$). -/
theorem persistentExcitation_continuous_est {N d : ℕ} (hN : 2 ≤ N)
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hPE : IsPersistentExcitation M T μ)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    let C := peRate N T μ mUnder mOver
    stateDiam (x ((n : ℝ) * T + t)) ≤
      nonlinearEnvelope N mOver T C t * C ^ n * stateDiam (x 0) := by
  obtain ⟨hT, _, _⟩ := (isPersistentExcitation_iff M T μ).mp hPE
  exact nonlinear_continuous_of_discrete (by omega) hT.le hM hW hx
    (persistentExcitation_discrete_est hM hW hx hPE) n ht

/-- Global consensus convergence for nonlinear first-order cooperative multiagent systems under
Persistent Excitation. -/
theorem persistentExcitation_reachesConsensus {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hPE : IsPersistentExcitation M T μ) :
    ReachesConsensus x := by
  have hsub : ∀ t s, 0 ≤ t → t ≤ s → supportHull (x s) ⊆ supportHull (x t) :=
    fun _ _ ht hts ↦ hx.supportHull_subset hM hW ht hts
  by_cases hN1 : 1 ≤ N
  · obtain ⟨hT, hμ, _⟩ := (isPersistentExcitation_iff M T μ).mp hPE
    exact reachesConsensus_of_stateDiam_geom_decay hT
      (peRate_lt_one hN1 hT hμ (lowerInteractionBound_pos hN1 hW (x 0))
        (upperInteractionBound_pos hN1 hW (x 0)))
      hsub (persistentExcitation_discrete_est hM hW hx hPE)
  · refine reachesConsensus_of_supportHull_antitone hsub ?_
    have hzero : (fun t ↦ stateDiam (x t)) = fun _ ↦ 0 :=
      funext fun t ↦ stateDiam_eq_zero_of_le_one (by omega) (x t)
    rw [hzero]; exact tendsto_const_nhds

/-- Discrete-time exponential diameter decay at multiples $n T$ for $d$-dimensional linear
cooperative systems under Persistent Excitation. -/
theorem persistentExcitation_linear_discrete_est {N d : ℕ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hx : IsLinearSol M x)
    (hPE : IsPersistentExcitation M T μ) (n : ℕ) :
    stateDiam (x ((n : ℝ) * T)) ≤ (linearRateSharp N 1 T μ) ^ n * stateDiam (x 0) := by
  by_cases hN1 : 1 ≤ N
  · have h := persistentExcitation_discrete_est hM isNonlinearWeights_const_one
      ((isLinearSol_iff_isFirstOrderSol_const_one M x).mp hx) hPE n
    simpa only [lowerInteractionBound_const_one hN1, upperInteractionBound_const_one hN1,
      peRate_one_one] using h
  · rw [stateDiam_eq_zero_of_le_one (by omega) (x ((n : ℝ) * T)),
      stateDiam_eq_zero_of_le_one (by omega) (x 0), mul_zero]

/-- Global consensus convergence for $d$-dimensional linear cooperative systems under Persistent
Excitation. -/
theorem persistentExcitation_linear_reachesConsensus {N d : ℕ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hx : IsLinearSol M x)
    (hPE : IsPersistentExcitation M T μ) :
    ReachesConsensus x :=
  persistentExcitation_reachesConsensus hM isNonlinearWeights_const_one
    ((isLinearSol_iff_isFirstOrderSol_const_one M x).mp hx) hPE

end PersistentExcitation

/-! ### Pairwise scrambling tuple reduction and global reachability -/

section ScramblingTupleAndReachability

/-- Pairwise scrambling tuple-shrinking step $\Gamma$: pairs consecutive entries
$(i_1, i_2), (i_3, i_4), \dots$ via a binary scrambling selector $\gamma : V \to V \to V$ while
preserving any trailing odd singleton. -/
def scramblingTupleStep {V : Type*} (γ : V → V → V) : List V → List V
  | [] => []
  | [a] => [a]
  | a :: b :: rest => γ a b :: scramblingTupleStep γ rest

/-- Evaluation of `scramblingTupleStep` on the empty list. -/
@[simp, grind =]
theorem scramblingTupleStep_nil {V : Type*} (γ : V → V → V) :
    scramblingTupleStep γ [] = [] := rfl

/-- Evaluation of `scramblingTupleStep` on a singleton list `[a]`. -/
@[simp, grind =]
theorem scramblingTupleStep_singleton {V : Type*} (γ : V → V → V) (a : V) :
    scramblingTupleStep γ [a] = [a] := rfl

/-- Evaluation of `scramblingTupleStep` on `a :: b :: rest`. -/
@[simp, grind =]
theorem scramblingTupleStep_cons_cons {V : Type*} (γ : V → V → V) (a b : V) (rest : List V) :
    scramblingTupleStep γ (a :: b :: rest) = γ a b :: scramblingTupleStep γ rest := rfl

/-- Evaluation of `scramblingTupleStep` on a two-element list `[a, b]`. -/
@[simp, grind =]
theorem scramblingTupleStep_pair {V : Type*} (γ : V → V → V) (a b : V) :
    scramblingTupleStep γ [a, b] = [γ a b] := rfl

/-- Exact output length `(l.length + 1) / 2` of a single `scramblingTupleStep`. -/
@[simp]
theorem length_scramblingTupleStep {V : Type*} (γ : V → V → V) :
    ∀ l : List V, (scramblingTupleStep γ l).length = (l.length + 1) / 2
  | [] => by simp
  | [_] => by simp
  | _ :: _ :: rest => by
    simp only [scramblingTupleStep_cons_cons, List.length_cons]
    rw [length_scramblingTupleStep γ rest]; omega

/-- `scramblingTupleStep` preserves nonemptiness of lists. -/
theorem scramblingTupleStep_ne_nil {V : Type*} (γ : V → V → V) {l : List V} (hl : l ≠ []) :
    scramblingTupleStep γ l ≠ [] := by
  have hlen : 1 ≤ l.length := List.length_pos_iff.mpr hl
  exact List.length_pos_iff.mp (by rw [length_scramblingTupleStep]; omega)

/-- Strict length reduction `(scramblingTupleStep γ l).length < l.length` whenever
`2 ≤ l.length`. -/
theorem length_scramblingTupleStep_lt {V : Type*} (γ : V → V → V) {l : List V}
    (hl : 2 ≤ l.length) : (scramblingTupleStep γ l).length < l.length := by
  rw [length_scramblingTupleStep]; omega

/-- Iterating `scramblingTupleStep` preserves positive list length. -/
theorem length_iterate_scramblingTupleStep_pos {V : Type*} (γ : V → V → V) {l : List V}
    (hl : 1 ≤ l.length) : ∀ k : ℕ, 1 ≤ ((scramblingTupleStep γ)^[k] l).length
  | 0 => hl
  | k + 1 => by
    rw [Function.iterate_succ_apply', length_scramblingTupleStep]
    have ih := length_iterate_scramblingTupleStep_pos γ hl k; omega

/-- Upper bound `((scramblingTupleStep γ)^[k] l).length ≤ max 1 (l.length - k)` after $k$
iterations on a nonempty list. -/
theorem length_iterate_scramblingTupleStep_le {V : Type*} (γ : V → V → V) {l : List V}
    (hl : 1 ≤ l.length) : ∀ k : ℕ, ((scramblingTupleStep γ)^[k] l).length ≤ max 1 (l.length - k)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', length_scramblingTupleStep]
    have ih := length_iterate_scramblingTupleStep_le γ hl k; omega

/-- After `l.length - 1` iterations of `scramblingTupleStep`, any nonempty list shrinks to exact
length $1$. -/
theorem length_iterate_scramblingTupleStep_eq_one {V : Type*} (γ : V → V → V) {l : List V}
    (hl : 1 ≤ l.length) : ((scramblingTupleStep γ)^[l.length - 1] l).length = 1 := by
  have hpos := length_iterate_scramblingTupleStep_pos γ hl (l.length - 1)
  have hle := length_iterate_scramblingTupleStep_le γ hl (l.length - 1)
  omega

/-- Iterating `scramblingTupleStep` for `l.length - 1` steps on any nonempty list reaches a fixed
singleton `[I]`. -/
theorem exists_iterate_scramblingTupleStep_eq_singleton {V : Type*} (γ : V → V → V) {l : List V}
    (hl : 1 ≤ l.length) :
    ∃ I : V, (scramblingTupleStep γ)^[l.length - 1] l = [I] ∧ scramblingTupleStep γ [I] = [I] := by
  obtain ⟨I, hI⟩ := List.length_eq_one_iff.mp (length_iterate_scramblingTupleStep_eq_one γ hl)
  exact ⟨I, hI, rfl⟩

/-- If $\gamma(i, j)$ receives directed arcs from both $i$ and $j$ in $G$, then every vertex in $l$
reaches some vertex in `scramblingTupleStep γ l` via a directed walk in $G$. -/
theorem exists_mem_scramblingTupleStep_reflTransGen {V : Type*} {G : Digraph V} {γ : V → V → V}
    (hγ : ∀ i j : V, G.Adj i (γ i j) ∧ G.Adj j (γ i j)) :
    ∀ (l : List V) (x : V), x ∈ l → ∃ y ∈ scramblingTupleStep γ l, ReflTransGen G.Adj x y
  | [], _, hx => by cases hx
  | [c], x, hx => by
    rw [List.mem_singleton] at hx; rw [hx]
    exact ⟨c, List.mem_singleton_self c, ReflTransGen.refl⟩
  | c :: d :: rest, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with hxc | hxd | hrest
    · rw [hxc]; exact ⟨γ c d, List.mem_cons_self, ReflTransGen.single (hγ c d).1⟩
    · rw [hxd]; exact ⟨γ c d, List.mem_cons_self, ReflTransGen.single (hγ c d).2⟩
    · obtain ⟨y, hy_mem, hy_walk⟩ :=
        exists_mem_scramblingTupleStep_reflTransGen hγ rest x hrest
      exact ⟨y, List.mem_cons_of_mem (γ c d) hy_mem, hy_walk⟩

/-- Under a pairwise scrambling selector $\gamma$ for $G$, every vertex in $l$ has a directed walk
in $G$ to some vertex in `(scramblingTupleStep γ)^[k] l` for every $k \in \mathbb{N}$. -/
theorem exists_mem_iterate_scramblingTupleStep_reflTransGen {V : Type*} {G : Digraph V}
    {γ : V → V → V} (hγ : ∀ i j : V, G.Adj i (γ i j) ∧ G.Adj j (γ i j)) (l : List V) :
    ∀ (k : ℕ) (x : V), x ∈ l → ∃ y ∈ (scramblingTupleStep γ)^[k] l, ReflTransGen G.Adj x y
  | 0, x, hx => ⟨x, hx, ReflTransGen.refl⟩
  | k + 1, x, hx => by
    obtain ⟨z, hz_mem, hz_walk⟩ :=
      exists_mem_iterate_scramblingTupleStep_reflTransGen hγ l k x hx
    obtain ⟨y, hy_mem, hy_walk⟩ :=
      exists_mem_scramblingTupleStep_reflTransGen hγ ((scramblingTupleStep γ)^[k] l) z hz_mem
    rw [Function.iterate_succ_apply']
    exact ⟨y, hy_mem, hz_walk.trans hy_walk⟩

/-- Explicit $\Gamma^{N-1}$ reachability theorem: for $1 \le N$ and any selector
$\gamma : \mathrm{Fin}\,N \to \mathrm{Fin}\,N \to \mathrm{Fin}\,N$ with $i \to \gamma(i, j)$ and
$j \to \gamma(i, j)$ in $G$, the $(N - 1)$-fold iterate of `scramblingTupleStep γ` on
`List.finRange N` equals a singleton `[I]` whose vertex $I$ is globally reachable in $G$ with
`graphLength G I ≤ N - 1`. -/
theorem isGloballyReachable_of_scrambling_selector {N : ℕ} (hN : 1 ≤ N) {G : Digraph (Fin N)}
    {γ : Fin N → Fin N → Fin N} (hγ : ∀ i j : Fin N, G.Adj i (γ i j) ∧ G.Adj j (γ i j)) :
    ∃ I : Fin N,
      (scramblingTupleStep γ)^[N - 1] (List.finRange N) = [I] ∧
        IsGloballyReachable G I ∧ graphLength G I ≤ N - 1 := by
  have hl : 1 ≤ (List.finRange N).length := by rw [List.length_finRange]; exact hN
  obtain ⟨I, hI, _⟩ := exists_iterate_scramblingTupleStep_eq_singleton γ
    (l := List.finRange N) hl
  rw [List.length_finRange] at hI
  have hReach : IsGloballyReachable G I := by
    rw [isGloballyReachable_iff]
    intro i
    obtain ⟨y, hy_mem, hy_walk⟩ :=
      exists_mem_iterate_scramblingTupleStep_reflTransGen hγ (List.finRange N) (N - 1) i
        (List.mem_finRange i)
    rw [hI, List.mem_singleton] at hy_mem
    rwa [hy_mem] at hy_walk
  exact ⟨I, hI, hReach, graphLength_le_sub_one hReach⟩

/-- Every digraph on `Fin N` ($1 \le N$) satisfying the pairwise scrambling property admits a
globally reachable vertex $I$ with `graphLength G I ≤ N - 1`. -/
theorem isGloballyReachable_of_scrambling_digraph {N : ℕ} (hN : 1 ≤ N) {G : Digraph (Fin N)}
    (hScram : ∀ i j : Fin N, ∃ k : Fin N, G.Adj i k ∧ G.Adj j k) :
    ∃ I : Fin N, IsGloballyReachable G I ∧ graphLength G I ≤ N - 1 := by
  choose γ hγ using hScram
  obtain ⟨I, _, hReach, hlen⟩ := isGloballyReachable_of_scrambling_selector hN hγ
  exact ⟨I, hReach, hlen⟩

/-- Under `IsIntegralScrambling M T μ` ($1 \le N$), for every time $t \ge 0$ the connectivity
digraph `connGraph M T μ t` admits a globally reachable vertex $I$ with
`graphLength (connGraph M T μ t) I ≤ N - 1`. -/
theorem exists_globallyReachable_connGraph_of_isIntegralScrambling {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {T μ : ℝ} (hISC : IsIntegralScrambling M T μ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ I : Fin N,
      IsGloballyReachable (connGraph M T μ t) I ∧
        graphLength (connGraph M T μ t) I ≤ N - 1 := by
  obtain ⟨_, _, hpair⟩ := (isIntegralScrambling_iff M T μ).mp hISC
  refine isGloballyReachable_of_scrambling_digraph hN fun i j ↦ ?_
  obtain ⟨k, hik, hjk⟩ := hpair i j t ht
  exact ⟨k, (connGraph_adj M T μ t i k).mpr hik, (connGraph_adj M T μ t j k).mpr hjk⟩

/-- Whenever $1 \le N$, $M$ has $[0, 1]$-bounded weights, and `IsIntegralScrambling M T μ` holds,
the threshold satisfies $\mu \le 1$. -/
theorem mu_le_one_of_isIntegralScrambling {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hISC : IsIntegralScrambling M T μ) : μ ≤ 1 := by
  obtain ⟨hT, _, hpair⟩ := (isIntegralScrambling_iff M T μ).mp hISC
  let i₀ : Fin N := ⟨0, hN⟩
  obtain ⟨k, hik, _⟩ := hpair i₀ i₀ 0 le_rfl
  rw [zero_add] at hik
  have hi := (intervalIntegrable_of_isBoundedWeights (a := 0) (b := T) hM i₀ k le_rfl hT.le).1
  have hle := intervalIntegral.integral_mono_on hT.le hi intervalIntegrable_const
    fun s hs ↦ hM.le_one i₀ k hs.1
  have hconst : (∫ _s in (0 : ℝ)..T, (1 : ℝ)) = T := by simp [intervalIntegral.integral_const]
  rw [hconst] at hle
  exact hik.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
    (one_div_mul_cancel hT.ne'))

end ScramblingTupleAndReachability

/-! ### Direct one-period scrambling contraction -/

section ScramblingPeriodContraction

/-- Single-period diameter contraction on $[t_0, t_0 + T]$ for $d$-dimensional linear cooperative
systems whose reference connectivity digraph `connGraph M T μ t₀` satisfies pairwise scrambling and
whose effective weights satisfy $\underline{m} M_{ij}(s) \le \widetilde{M}_{ij}(s) \le \overline{m}$
for $s \ge t_0$. -/
theorem scrambling_period_contraction_of_bounds {N d : ℕ} (hN : 1 ≤ N)
    {T μ mUnder mOver t₀ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hmUnder : 0 < mUnder) (hmle : mUnder ≤ mOver) (ht₀ : 0 ≤ t₀)
    {M Mtilde : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M)
    (hMtilde_meas : ∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0)))
    (hx : IsLinearSol Mtilde x)
    (hScram : ∀ i j : Fin N, ∃ k : Fin N,
      (connGraph M T μ t₀).Adj i k ∧ (connGraph M T μ t₀).Adj j k)
    (hbnd : ∀ i j, ∀ s ≥ t₀, mUnder * M i j s ≤ Mtilde i j s ∧ Mtilde i j s ≤ mOver) :
    stateDiam (x (t₀ + T)) ≤ peRate N T μ mUnder mOver * stateDiam (x t₀) := by
  have hmOver : 0 < mOver := hmUnder.trans_le hmle
  obtain ⟨i₀, j₀, v, hv_le, hv_eq⟩ := exists_proj_eq_stateDiam hN (x (t₀ + T))
  have hbnd0 : ∀ i j, ∀ s ≥ t₀, 0 ≤ Mtilde i j s ∧ Mtilde i j s ≤ mOver :=
    fun i j s hs ↦ ⟨(mul_nonneg hmUnder.le (hM.nonneg i j (ht₀.trans hs))).trans
      (hbnd i j s hs).1, (hbnd i j s hs).2⟩
  have hsol := cons_rescaled_proj_isScalarUnitLinearSol ht₀ hmOver hMtilde_meas hx hbnd0 v
  let That : ℝ := T * mOver
  let μhat : ℝ := mUnder * μ / mOver
  have hThat : 0 < That := mul_pos hT hmOver
  have hμhat : 0 < μhat := div_pos (mul_pos hmUnder hμ) hmOver
  have hedge_transfer : ∀ p q : Fin N, (connGraph M T μ t₀).Adj p q →
      μhat ≤ (1 / That) * ∫ r in (0 : ℝ)..That,
        consRescaledWeight Mtilde t₀ mOver p q r := by
    intro p q hpq
    have hcov : ∫ r in (0 : ℝ)..That, consRescaledWeight Mtilde t₀ mOver p q r =
        ∫ ξ in t₀..(t₀ + T), Mtilde p q ξ := by
      dsimp only [consRescaledWeight]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (f := fun z ↦ Mtilde p q (t₀ + z)) hmOver.ne',
        intervalIntegral.integral_comp_add_left, smul_eq_mul, zero_div, add_zero]
      have hdiv : That / mOver = T := by dsimp only [That]; field_simp [hmOver.ne']
      rw [hdiv]; field_simp [hmOver.ne']
    have hi_M := (intervalIntegrable_of_isBoundedWeights
      (a := t₀) (b := t₀ + T) hM p q ht₀ (by linarith)).1
    have hi_Mt : IntervalIntegrable (Mtilde p q) volume t₀ (t₀ + T) := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr ?_
      refine IntegrableOn.of_bound measure_Icc_lt_top
        ((hMtilde_meas p q).mono_set fun _ hs ↦ ht₀.trans hs.1) mOver ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (hbnd0 p q s hs.1).1]; exact (hbnd0 p q s hs.1).2
    have hmono := intervalIntegral.integral_mono_on (a := t₀) (b := t₀ + T) (by linarith)
      (hi_M.const_mul mUnder) hi_Mt fun ξ hξ ↦ (hbnd p q ξ hξ.1).1
    rw [intervalIntegral.integral_const_mul] at hmono
    have hadj := (connGraph_adj M T μ t₀ p q).mp hpq
    rw [hcov]
    calc μhat = (mUnder / mOver) * μ := by dsimp only [μhat]; ring
      _ ≤ (mUnder / mOver) * ((1 / T) * ∫ ξ in t₀..(t₀ + T), M p q ξ) :=
          mul_le_mul_of_nonneg_left hadj (by positivity)
      _ = (1 / That) * (mUnder * ∫ ξ in t₀..(t₀ + T), M p q ξ) := by
          dsimp only [That]; field_simp [hT.ne', hmOver.ne']
      _ ≤ (1 / That) * ∫ ξ in t₀..(t₀ + T), Mtilde p q ξ :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
  let y := consRescaledProj x t₀ mOver v
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let α : ℝ := Finset.univ.inf' hne (y 0)
  let β : ℝ := Finset.univ.sup' hne (y 0)
  have hα : ∀ l : Fin N, α ≤ y 0 l := fun l ↦ Finset.inf'_le (y 0) (Finset.mem_univ l)
  have hβ : ∀ l : Fin N, y 0 l ≤ β := fun l ↦ Finset.le_sup' (y 0) (Finset.mem_univ l)
  obtain ⟨k, hjk, hik⟩ := hScram j₀ i₀
  have hjk_hat := hedge_transfer j₀ k hjk
  have hik_hat := hedge_transfer i₀ k hik
  let γ : ℝ := (1 / 2) * stepEta N That μhat *
    Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * That)
  have hfac_nn : 0 ≤ stepEta N That μhat *
      Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * That) :=
    mul_nonneg (stepEta_pos hThat hμhat).le (Real.exp_nonneg _)
  have hrate_eq : 1 - γ = peRate N T μ mUnder mOver := by
    rw [peRate_eq_nonlinearRateSharp,
      nonlinearRateSharp_eq_linearRateSharp N 1 T μ mUnder hmOver, linearRateSharp_def,
      pow_one, Nat.cast_one, mul_one]
  have hy_diff_le : y That i₀ - y That j₀ ≤ peRate N T μ mUnder mOver * (β - α) := by
    by_cases hmid : (α + β) / 2 ≤ y 0 k
    · have hbar := one_step_barrier_bound hN hThat hμhat hsol hα hjk_hat
      have hmul := mul_le_mul_of_nonneg_left (by linarith : (β - α) / 2 ≤ y 0 k - α) hfac_nn
      have hγ_rw : stepEta N That μhat *
          Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * That) * ((β - α) / 2) = γ * (β - α) := by
        dsimp only [γ]; ring
      have hj_low : α + γ * (β - α) ≤ y That j₀ := by
        change α + γ * (β - α) ≤ consRescaledProj x t₀ mOver v That j₀; linarith
      have hi_high : y That i₀ ≤ β := scalar_upper_bound_preserved hN hsol hβ hThat.le i₀
      rw [← hrate_eq]; linarith
    · push Not at hmid
      have hsol' := hsol.const_sub (α + β)
      have hα' : ∀ l : Fin N, α ≤ α + β - y 0 l := fun l ↦ by linarith [hβ l]
      have hbar := one_step_barrier_bound hN hThat hμhat hsol' hα' hik_hat
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : (β - α) / 2 ≤ (α + β - y 0 k) - α) hfac_nn
      have hγ_rw : stepEta N That μhat *
          Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * That) * ((β - α) / 2) = γ * (β - α) := by
        dsimp only [γ]; ring
      have hi_high : y That i₀ ≤ β - γ * (β - α) := by
        change consRescaledProj x t₀ mOver v That i₀ ≤ β - γ * (β - α); linarith
      have hj_low : α ≤ y That j₀ := scalar_lower_bound_preserved hN hsol hα hThat.le j₀
      rw [← hrate_eq]; linarith
  have hy_end : y That i₀ - y That j₀ = stateDiam (x (t₀ + T)) := by
    dsimp only [y, consRescaledProj, That]; rw [mul_div_cancel_right₀ T hmOver.ne', hv_eq]
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' hne (y 0)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf' hne (y 0)
  have hy0_diff : β - α ≤ stateDiam (x t₀) := by
    have h1 : β - α = inner ℝ (x t₀ p - x t₀ q) v := by
      dsimp only [β, α, y, consRescaledProj] at hp hq ⊢
      rw [hp, hq, zero_div, add_zero, inner_sub_left]
    rw [h1]
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)).trans
      (by rw [mul_one]; exact norm_sub_le_stateDiam (x t₀) p q))
  rw [← hy_end]
  exact hy_diff_le.trans (mul_le_mul_of_nonneg_left hy0_diff
    (peRate_pos hN hT hμ hmUnder hmOver).le)

/-- Sharp single-period diameter contraction on $[t_0, t_0 + T]$ ($1 \le N$, $t_0 \ge 0$) for
nonlinear first-order cooperative systems under `IsIntegralScrambling M T μ`. -/
theorem isc_period_contraction {N d : ℕ} (hN : 1 ≤ N)
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ t₀ : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hISC : IsIntegralScrambling M T μ) (ht₀ : 0 ≤ t₀) :
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    stateDiam (x (t₀ + T)) ≤ peRate N T μ mUnder mOver * stateDiam (x t₀) := by
  obtain ⟨hT, hμ, hpair⟩ := (isIntegralScrambling_iff M T μ).mp hISC
  obtain ⟨hMt_meas, hMt_sol, hMt_bnd⟩ := firstOrderSol_effective_linear hM hW hx
  refine scrambling_period_contraction_of_bounds hN hT hμ
    (lowerInteractionBound_pos hN hW (x 0))
    (lowerInteractionBound_le_upperInteractionBound hN hW (x 0))
    ht₀ hM hMt_meas hMt_sol (fun i j ↦ ?_) (fun i j s hs ↦ hMt_bnd i j s (ht₀.trans hs))
  obtain ⟨k, hik, hjk⟩ := hpair i j t₀ ht₀
  exact ⟨k, (connGraph_adj M T μ t₀ i k).mpr hik, (connGraph_adj M T μ t₀ j k).mpr hjk⟩

/-- Sharp discrete-time exponential diameter decay at every multiple $n T$ under
`IsIntegralScrambling M T μ`. -/
theorem isc_one_period_discrete_est {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hISC : IsIntegralScrambling M T μ) (n : ℕ) :
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    stateDiam (x ((n : ℝ) * T)) ≤ (peRate N T μ mUnder mOver) ^ n * stateDiam (x 0) := by
  by_cases hN1 : 1 ≤ N
  · obtain ⟨hT, hμ, _⟩ := (isIntegralScrambling_iff M T μ).mp hISC
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    let C := peRate N T μ mUnder mOver
    have hC_nn : 0 ≤ C := (peRate_pos hN1 hT hμ (lowerInteractionBound_pos hN1 hW (x 0))
      (upperInteractionBound_pos hN1 hW (x 0))).le
    change stateDiam (x ((n : ℝ) * T)) ≤ C ^ n * stateDiam (x 0)
    induction n with
    | zero => simp
    | succ n ih =>
      have ht₀ : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT.le
      have hstep := isc_period_contraction hN1 hM hW hx hISC ht₀
      have htime : (n : ℝ) * T + T = ((n + 1 : ℕ) : ℝ) * T := by push_cast; ring
      dsimp only at hstep; rw [htime] at hstep
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih hC_nn).trans_eq (by rw [pow_succ']; ring))
  · dsimp only
    rw [stateDiam_eq_zero_of_le_one (by omega) (x ((n : ℝ) * T)),
      stateDiam_eq_zero_of_le_one (by omega) (x 0), mul_zero]

/-- Continuous-time exponential diameter decay across $[n T, (n + 1) T]$ for nonlinear first-order
cooperative systems under `IsIntegralScrambling M T μ` ($2 \le N$). -/
theorem isc_one_period_continuous_est {N d : ℕ} (hN : 2 ≤ N)
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hISC : IsIntegralScrambling M T μ)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    let C := peRate N T μ mUnder mOver
    stateDiam (x ((n : ℝ) * T + t)) ≤
      nonlinearEnvelope N mOver T C t * C ^ n * stateDiam (x 0) := by
  obtain ⟨hT, _, _⟩ := (isIntegralScrambling_iff M T μ).mp hISC
  exact nonlinear_continuous_of_discrete (by omega) hT.le hM hW hx
    (isc_one_period_discrete_est hM hW hx hISC) n ht

end ScramblingPeriodContraction

/-! ### Verbatim Integral Scrambling Coefficients rate and multi-period corollary -/

section VerbatimISCCorollary

/-- Multi-period contraction factor
$1 - \bigl(\frac{\underline{m}\mu T}{N + \underline{m}\mu T}\bigr)^{N - 1}
\exp\bigl(-2 \frac{N - 1}{N} (N - 1)^{2^{N(N - 1)}} T \overline{m}\bigr)$ at period
$(N - 1) 2^{N(N - 1)} T$ under Integral Scrambling Coefficients. -/
noncomputable def iscRate (N : ℕ) (T μ mUnder mOver : ℝ) : ℝ :=
  1 - ((mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)) ^ (N - 1) *
    Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) *
      (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) * T * mOver)

/-- Definitional unfolding of `iscRate`. -/
theorem iscRate_def (N : ℕ) (T μ mUnder mOver : ℝ) :
    iscRate N T μ mUnder mOver =
      1 - ((mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)) ^ (N - 1) *
        Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) *
          (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) * T * mOver) := rfl

/-- Strict positivity $0 < \mathrm{iscRate}$ when $2 \le N$, $0 < T$, $0 < \mu$,
$0 < \underline{m}$, and $0 < \overline{m}$. -/
theorem iscRate_pos {N : ℕ} (hN : 2 ≤ N) {T μ mUnder mOver : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hmUnder : 0 < mUnder) (hmOver : 0 < mOver) :
    0 < iscRate N T μ mUnder mOver := by
  rw [iscRate_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let η : ℝ := (mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_lt : η < 1 := by dsimp only [η]; rw [div_lt_one (by positivity)]; linarith
  have hpow_lt : η ^ (N - 1) < 1 := by
    have hpow_le : η ^ (N - 1) ≤ η ^ 1 :=
      pow_le_pow_of_le_one hη_pos.le hη_lt.le (by omega : 1 ≤ N - 1)
    rw [pow_one] at hpow_le; exact hpow_le.trans_lt hη_lt
  have hexp_le : Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) *
      (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) * T * mOver) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hc_nn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hN1) hN_pos.le
    have hpow_nat : (0 : ℝ) ≤ (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod_nn : 0 ≤ 2 * (((N : ℝ) - 1) / (N : ℝ)) *
        (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) * T * mOver := by positivity
    linarith
  have hprod_lt : η ^ (N - 1) * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) *
      (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) * T * mOver) < 1 :=
    (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hη_pos.le _)).trans_lt
      (by simpa only [mul_one] using hpow_lt)
  linarith

/-- Strict contractivity $\mathrm{iscRate} < 1$ whenever $0 < T$, $0 < \mu$, and
$0 < \underline{m}$. -/
theorem iscRate_lt_one (N : ℕ) {T μ mUnder : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hmUnder : 0 < mUnder) (mOver : ℝ) :
    iscRate N T μ mUnder mOver < 1 := by
  rw [iscRate_def]
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hη_pos : 0 < (mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T) := by positivity
  have hprod_pos : 0 < ((mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)) ^ (N - 1) *
      Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) *
        (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) * T * mOver) :=
    mul_pos (pow_pos hη_pos _) (Real.exp_pos _)
  linarith

private lemma peRate_pow_iscPeriod_le_iscRate {N : ℕ} (hN : 2 ≤ N)
    {T μ mUnder mOver : ℝ} (hT : 0 < T) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hmUnder : 0 < mUnder) (hmle : mUnder ≤ mOver) :
    (peRate N T μ mUnder mOver) ^ ((N - 1) * 2 ^ (N * (N - 1))) ≤
      iscRate N T μ mUnder mOver := by
  have hmOver : 0 < mOver := hmUnder.trans_le hmle
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNm1_nn : 0 ≤ (N : ℝ) - 1 := by linarith
  let P : ℕ := (N - 1) * 2 ^ (N * (N - 1))
  have hNN : 2 ≤ N * (N - 1) := by
    calc 2 = 2 * 1 := by ring
      _ ≤ N * (N - 1) := Nat.mul_le_mul hN (by omega)
  have hP4 : 4 ≤ P := by
    have hpow4 : 4 ≤ 2 ^ (N * (N - 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) hNN
    calc 4 = 1 * 4 := by ring
      _ ≤ (N - 1) * 2 ^ (N * (N - 1)) := Nat.mul_le_mul (by omega) hpow4
  let η : ℝ := (mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)
  let E₁ : ℝ := Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * T * mOver)
  let A : ℝ := (1 / 2) * η * E₁
  have hpe_eq : peRate N T μ mUnder mOver = 1 - A := by rw [peRate_def]
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_lt : η < 1 := by dsimp only [η]; rw [div_lt_one (by positivity)]; linarith
  have hA_pos : 0 < A := by dsimp only [A, E₁]; positivity
  let y : ℝ := mOver * T
  have hy_pos : 0 < y := mul_pos hmOver hT
  have hu_le_y : mUnder * μ * T ≤ y := by
    have hmμ : mUnder * μ ≤ mOver :=
      (mul_le_mul_of_nonneg_left hμ1 hmUnder.le).trans (by rw [mul_one]; exact hmle)
    exact mul_le_mul_of_nonneg_right hmμ hT.le
  have hη_le : η ≤ y / (2 + y) := by
    dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hu_pos : 0 < mUnder * μ * T := by positivity
    nlinarith
  have hE₁_le : E₁ ≤ 1 / (1 + y) := by
    have h2N : 1 ≤ 2 * (((N : ℝ) - 1) / (N : ℝ)) := by
      have heq : 2 * (((N : ℝ) - 1) / (N : ℝ)) = (2 * (N : ℝ) - 2) / (N : ℝ) := by ring
      rw [heq]; exact (one_le_div hN_pos).mpr (by linarith)
    have hexp_arg : -2 * (((N : ℝ) - 1) / (N : ℝ)) * T * mOver ≤ -y := by
      have hy_le : y ≤ 2 * (((N : ℝ) - 1) / (N : ℝ)) * y := by nlinarith
      have harg : 2 * (((N : ℝ) - 1) / (N : ℝ)) * T * mOver =
          2 * (((N : ℝ) - 1) / (N : ℝ)) * y := by dsimp only [y]; ring
      linarith
    have hexp_neg_y : Real.exp (-y) ≤ 1 / (1 + y) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp y])
    exact (Real.exp_le_exp.mpr hexp_arg).trans hexp_neg_y
  have hA_le : A ≤ 1 / 6 := by
    have hprod : A ≤ (1 / 2) * (y / (2 + y)) * (1 / (1 + y)) := by
      dsimp only [A]
      have h1 : (1 / 2) * η ≤ (1 / 2) * (y / (2 + y)) :=
        mul_le_mul_of_nonneg_left hη_le (by positivity)
      exact mul_le_mul h1 hE₁_le (Real.exp_nonneg _) (by positivity)
    have hrat : (1 / 2) * (y / (2 + y)) * (1 / (1 + y)) ≤ 1 / 6 := by
      have hd1 : (2 : ℝ) + y ≠ 0 := by positivity
      have hd2 : (1 : ℝ) + y ≠ 0 := by positivity
      have hrew : (1 / 2) * (y / (2 + y)) * (1 / (1 + y)) =
          y / (2 * (2 + y) * (1 + y)) := by field_simp [hd1, hd2]
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg y]
    exact hprod.trans hrat
  have hpowP : (1 - A) ^ P ≤ (1 - A) ^ 4 :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hP4
  have hpow4_le : (1 - A) ^ 4 ≤ 1 - 2 * A := by
    have hid : (1 - 2 * A) - (1 - A) ^ 4 = A * (2 - 6 * A) + A ^ 3 * (4 - A) := by ring
    have hnn1 : 0 ≤ A * (2 - 6 * A) := mul_nonneg hA_pos.le (by linarith)
    have hnn2 : 0 ≤ A ^ 3 * (4 - A) := mul_nonneg (pow_nonneg hA_pos.le 3) (by linarith)
    linarith
  have h2A_ge : η ^ (N - 1) * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) *
      (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) * T * mOver) ≤ 2 * A := by
    have hη_pow : η ^ (N - 1) ≤ η := by
      simpa only [pow_one] using pow_le_pow_of_le_one hη_pos.le hη_lt.le (by omega : 1 ≤ N - 1)
    have hpow_one : (1 : ℝ) ≤ (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow (2 ^ (N * (N - 1))) (N - 1) (by omega)
    have hc_nn : 0 ≤ 2 * (((N : ℝ) - 1) / (N : ℝ)) := by positivity
    have hexp_le : Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) *
        (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) * T * mOver) ≤ E₁ := by
      dsimp only [E₁]; refine Real.exp_le_exp.mpr ?_
      have hmul1 : 2 * (((N : ℝ) - 1) / (N : ℝ)) * 1 ≤
          2 * (((N : ℝ) - 1) / (N : ℝ)) * (((N - 1) ^ (2 ^ (N * (N - 1))) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_one hc_nn
      linarith [mul_le_mul_of_nonneg_right hmul1 (mul_pos hT hmOver).le]
    have h2A_eq : 2 * A = η * E₁ := by dsimp only [A]; ring
    rw [h2A_eq]
    exact mul_le_mul hη_pow hexp_le (Real.exp_nonneg _) hη_pos.le
  rw [hpe_eq, iscRate_def]
  exact (hpowP.trans hpow4_le).trans (by linarith)

/-- Exact multi-period exponential diameter decay at $n (N - 1) 2^{N(N - 1)} T$ for nonlinear
first-order cooperative multiagent systems under `IsIntegralScrambling M T μ`. -/
theorem isc_discrete_est {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hISC : IsIntegralScrambling M T μ) (n : ℕ) :
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    stateDiam (x ((n : ℝ) * (((N - 1) * 2 ^ (N * (N - 1)) : ℕ) : ℝ) * T)) ≤
      (iscRate N T μ mUnder mOver) ^ n * stateDiam (x 0) := by
  by_cases hN2 : 2 ≤ N
  · obtain ⟨hT, hμ, _⟩ := (isIntegralScrambling_iff M T μ).mp hISC
    have hN1 : 1 ≤ N := by omega
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    let P : ℕ := (N - 1) * 2 ^ (N * (N - 1))
    have hmUnder : 0 < mUnder := lowerInteractionBound_pos hN1 hW (x 0)
    have hmle : mUnder ≤ mOver := lowerInteractionBound_le_upperInteractionBound hN1 hW (x 0)
    have hμ1 : μ ≤ 1 := mu_le_one_of_isIntegralScrambling hN1 hM hISC
    have hbase := isc_one_period_discrete_est hM hW hx hISC (n * P)
    dsimp only at hbase ⊢
    have htime : ((n * P : ℕ) : ℝ) * T = (n : ℝ) * (P : ℝ) * T := by push_cast; ring
    have hpow_eq : (peRate N T μ mUnder mOver) ^ (n * P) =
        ((peRate N T μ mUnder mOver) ^ P) ^ n := by rw [mul_comm, pow_mul]
    rw [htime, hpow_eq] at hbase
    have hC_pos : 0 ≤ (peRate N T μ mUnder mOver) ^ P :=
      pow_nonneg (peRate_pos hN1 hT hμ hmUnder (hmUnder.trans_le hmle)).le P
    have hpow_le := pow_le_pow_left₀ hC_pos
      (peRate_pow_iscPeriod_le_iscRate hN2 hT hμ hμ1 hmUnder hmle) n
    exact hbase.trans (mul_le_mul_of_nonneg_right hpow_le (stateDiam_nonneg (x 0)))
  · dsimp only
    rw [stateDiam_eq_zero_of_le_one (by omega) _,
      stateDiam_eq_zero_of_le_one (by omega) (x 0), mul_zero]

/-- Global consensus convergence for nonlinear first-order cooperative multiagent systems under
`IsIntegralScrambling M T μ`. -/
theorem isc_reachesConsensus {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hISC : IsIntegralScrambling M T μ) :
    ReachesConsensus x := by
  have hsub : ∀ t s, 0 ≤ t → t ≤ s → supportHull (x s) ⊆ supportHull (x t) :=
    fun _ _ ht hts ↦ hx.supportHull_subset hM hW ht hts
  by_cases hN1 : 1 ≤ N
  · obtain ⟨hT, hμ, _⟩ := (isIntegralScrambling_iff M T μ).mp hISC
    exact reachesConsensus_of_stateDiam_geom_decay hT
      (peRate_lt_one hN1 hT hμ (lowerInteractionBound_pos hN1 hW (x 0))
        (upperInteractionBound_pos hN1 hW (x 0)))
      hsub (isc_one_period_discrete_est hM hW hx hISC)
  · refine reachesConsensus_of_supportHull_antitone hsub ?_
    have hzero : (fun t ↦ stateDiam (x t)) = fun _ ↦ 0 :=
      funext fun t ↦ stateDiam_eq_zero_of_le_one (by omega) (x t)
    rw [hzero]; exact tendsto_const_nhds

/-- Multi-period discrete-time exponential diameter decay at $n (N - 1) 2^{N(N - 1)} T$ for
$d$-dimensional linear cooperative systems under `IsIntegralScrambling M T μ`. -/
theorem isc_linear_discrete_est {N d : ℕ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hx : IsLinearSol M x)
    (hISC : IsIntegralScrambling M T μ) (n : ℕ) :
    stateDiam (x ((n : ℝ) * (((N - 1) * 2 ^ (N * (N - 1)) : ℕ) : ℝ) * T)) ≤
      (iscRate N T μ 1 1) ^ n * stateDiam (x 0) := by
  by_cases hN1 : 1 ≤ N
  · have h := isc_discrete_est hM isNonlinearWeights_const_one
      ((isLinearSol_iff_isFirstOrderSol_const_one M x).mp hx) hISC n
    simpa only [lowerInteractionBound_const_one hN1, upperInteractionBound_const_one hN1] using h
  · rw [stateDiam_eq_zero_of_le_one (by omega) _,
      stateDiam_eq_zero_of_le_one (by omega) (x 0), mul_zero]

/-- Global consensus convergence for $d$-dimensional linear cooperative systems under
`IsIntegralScrambling M T μ`. -/
theorem isc_linear_reachesConsensus {N d : ℕ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d} {T μ : ℝ}
    (hM : IsBoundedWeights M) (hx : IsLinearSol M x)
    (hISC : IsIntegralScrambling M T μ) :
    ReachesConsensus x :=
  isc_reachesConsensus hM isNonlinearWeights_const_one
    ((isLinearSol_iff_isFirstOrderSol_const_one M x).mp hx) hISC

end VerbatimISCCorollary

/-! ### Switching-leader witness separating Integral Scrambling from Moreau's condition -/

section SwitchingLeaderWitness

private noncomputable def dyadicLeaderSwitch (s : ℝ) : ℝ :=
  if (Nat.log 2 ⌊s⌋₊) % 2 = 0 then 1 else 0

private lemma measurable_dyadicLeaderSwitch : Measurable dyadicLeaderSwitch := by
  let g : ℕ → ℝ := fun n ↦ if (Nat.log 2 n) % 2 = 0 then 1 else 0
  exact (Measurable.of_discrete (f := g)).comp Nat.measurable_floor

private lemma dyadicLeaderSwitch_mem_Icc (s : ℝ) : dyadicLeaderSwitch s ∈ Icc (0 : ℝ) 1 := by
  dsimp only [dyadicLeaderSwitch]; split_ifs <;> simp

private lemma dyadicLeaderSwitch_eq_of_mem_dyadic {m : ℕ} {s : ℝ}
    (hs1 : ((2 ^ m : ℕ) : ℝ) ≤ s) (hs2 : s < ((2 ^ (m + 1) : ℕ) : ℝ)) :
    dyadicLeaderSwitch s = if m % 2 = 0 then 1 else 0 := by
  have hs_nn : 0 ≤ s := (Nat.cast_nonneg _).trans hs1
  have hfl_ge : 2 ^ m ≤ ⌊s⌋₊ := Nat.le_floor hs1
  have hfl_lt : ⌊s⌋₊ < 2 ^ (m + 1) := (Nat.floor_lt hs_nn).mpr hs2
  have hpow_pos : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
  have hfl_ne : ⌊s⌋₊ ≠ 0 := by omega
  have hlog_ge : m ≤ Nat.log 2 ⌊s⌋₊ := (Nat.le_log_iff_pow_le (by decide) hfl_ne).mpr hfl_ge
  have hlog_lt : Nat.log 2 ⌊s⌋₊ < m + 1 := (Nat.log_lt_iff_lt_pow (by decide) hfl_ne).mpr hfl_lt
  have hlog_eq : Nat.log 2 ⌊s⌋₊ = m := by omega
  dsimp only [dyadicLeaderSwitch]; rw [hlog_eq]

private lemma exists_mult_subinterval_in_dyadic {T' : ℝ} (hT' : 0 < T') (parity : ℕ) :
    ∃ (m k : ℕ), m % 2 = parity % 2 ∧
      ∀ s ∈ Icc ((k : ℝ) * T') ((k : ℝ) * T' + T'),
        ((2 ^ m : ℕ) : ℝ) ≤ s ∧ s < ((2 ^ (m + 1) : ℕ) : ℝ) := by
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (2 * T')
  have hr_pow : r₀ < 2 ^ (2 * r₀) :=
    (Nat.lt_pow_self (by decide : 1 < 2)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r₀ ≤ 2 * r₀))
  let m : ℕ := 2 * r₀ + parity % 2
  have hpow_ge : 2 ^ (2 * r₀) ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)
  have h2T_lt : 2 * T' < ((2 ^ m : ℕ) : ℝ) :=
    hr₀.trans (by exact_mod_cast hr_pow.trans_le hpow_ge)
  let A : ℝ := ((2 ^ m : ℕ) : ℝ)
  have hA_nn : 0 ≤ A := Nat.cast_nonneg _
  let k : ℕ := ⌊A / T'⌋₊ + 1
  have hk_gt : A < (k : ℝ) * T' := by
    have hlt : A / T' < (k : ℝ) := by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hT').mp hlt
  have hk_end_lt : (k : ℝ) * T' + T' < ((2 ^ (m + 1) : ℕ) : ℝ) := by
    have hle : (k : ℝ) ≤ A / T' + 1 := by
      dsimp only [k]; push_cast; linarith [Nat.floor_le (div_nonneg hA_nn hT'.le)]
    have hmul : (k : ℝ) * T' ≤ A + T' := by
      have h1 := mul_le_mul_of_nonneg_right hle hT'.le
      have h2 : (A / T' + 1) * T' = A + T' := by field_simp [hT'.ne']
      linarith
    have hpow_succ : ((2 ^ (m + 1) : ℕ) : ℝ) = A + A := by
      dsimp only [A]; rw [Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
    linarith
  exact ⟨m, k, by omega, fun s hs ↦ ⟨hk_gt.le.trans hs.1, hs.2.trans_lt hk_end_lt⟩⟩

/-- Genuine three-agent time-varying switching-leader witness separating `IsIntegralScrambling`
from Moreau's constant-graph reachability condition: the dyadically switching weights $M$ satisfy
`IsBoundedWeights M` and `IsIntegralScrambling M 1 (1 / 2)` and drive non-degenerate linear and
nonlinear trajectories to consensus, yet for $(T, \mu) = (1, 1 / 2)$ — and indeed for any period
$T' > 0$ and threshold $\mu' > 0$ — no constant digraph $G^* \le G_{(T', \mu')}(k T')$ ($\forall k$)
admits a globally reachable vertex. -/
theorem exists_isc_without_constant_moreau_graph :
    ∃ (lam : (Fin 3 → Euc 1) → Fin 3 → ℝ)
      (phi : Fin 3 → Fin 3 → Euc 1 → Euc 1 → ℝ)
      (M : Fin 3 → Fin 3 → ℝ → ℝ) (T μ : ℝ)
      (x_lin x_nl : ℝ → Fin 3 → Euc 1),
      T = 1 ∧ μ = 1 / 2 ∧
        IsBoundedWeights M ∧ IsIntegralScrambling M T μ ∧
        IsNonlinearWeights lam phi ∧
        IsLinearSol M x_lin ∧ IsFirstOrderSol lam phi M x_nl ∧
        0 < stateDiam (x_lin 0) ∧ 0 < stateDiam (x_nl 0) ∧
        ReachesConsensus x_lin ∧ ReachesConsensus x_nl ∧
        (∀ (GStar : Digraph (Fin 3)),
          (∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) →
          ∀ I : Fin 3, ¬ IsGloballyReachable GStar I) ∧
        (∀ T' > 0, ∀ μ' > 0, ∀ (GStar : Digraph (Fin 3)),
          (∀ k : ℕ, GStar ≤ connGraph M T' μ' ((k : ℝ) * T')) →
          ∀ I : Fin 3, ¬ IsGloballyReachable GStar I) := by
  let lam : (Fin 3 → Euc 1) → Fin 3 → ℝ := fun z i ↦ 1 + ‖z i‖
  let phi : Fin 3 → Fin 3 → Euc 1 → Euc 1 → ℝ := fun _ _ u v ↦ 1 + ‖u - v‖
  let M : Fin 3 → Fin 3 → ℝ → ℝ := fun _ j s ↦
    if j = 0 then dyadicLeaderSwitch s
    else if j = 1 then 1 - dyadicLeaderSwitch s
    else 0
  let x₀ : Fin 3 → Euc 1 := fun i ↦
    if i = 0 then 0 else if i = 1 then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 2
  have hM : IsBoundedWeights M := by
    rw [isBoundedWeights_iff]; intro i j; refine ⟨?_, fun s _ ↦ ?_⟩
    · dsimp only [M]; split_ifs
      · exact measurable_dyadicLeaderSwitch.aestronglyMeasurable
      · exact (measurable_const.sub measurable_dyadicLeaderSwitch).aestronglyMeasurable
      · exact aestronglyMeasurable_const
    · have hb := dyadicLeaderSwitch_mem_Icc s; dsimp only [M]; split_ifs
      · exact hb
      · exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
      · exact ⟨le_rfl, zero_le_one⟩
  have hISC : IsIntegralScrambling M 1 (1 / 2) := by
    rw [isIntegralScrambling_iff]
    refine ⟨zero_lt_one, by norm_num, fun i j t ht ↦ ?_⟩
    have hi0 := (intervalIntegrable_of_isBoundedWeights
      (a := t) (b := t + 1) hM i 0 ht (by linarith)).1
    have hi1 := (intervalIntegrable_of_isBoundedWeights
      (a := t) (b := t + 1) hM i 1 ht (by linarith)).1
    have hsum : (∫ s in t..(t + 1), M i 0 s) + (∫ s in t..(t + 1), M i 1 s) = 1 := by
      rw [← intervalIntegral.integral_add hi0 hi1]
      have hcongr : ∀ s, M i 0 s + M i 1 s = (1 : ℝ) := fun s ↦ by dsimp only [M]; norm_num
      simp [hcongr, intervalIntegral.integral_const]
    have h_indep : ∀ p q (c : Fin 3), M p c = M q c := fun _ _ _ ↦ rfl
    rcases le_or_gt (1 / 2 : ℝ) (∫ s in t..(t + 1), M i 0 s) with hge | hlt
    · refine ⟨0, by simpa using hge, ?_⟩
      rw [h_indep j i 0]; simpa using hge
    · refine ⟨1, by rw [one_div_one, one_mul]; linarith, ?_⟩
      rw [h_indep j i 1, one_div_one, one_mul]; linarith
  have hW : IsNonlinearWeights lam phi := by
    rw [isNonlinearWeights_iff]
    refine ⟨fun i ↦ ⟨1, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩,
      fun i z ↦ by dsimp only [lam]; positivity,
      fun _ _ ↦ ⟨2, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩,
      fun _ _ u v ↦ by dsimp only [phi]; positivity⟩
    · rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; dsimp only [lam]
      have hsub : |1 + ‖z₁ i‖ - (1 + ‖z₂ i‖)| = |‖z₁ i‖ - ‖z₂ i‖| := by ring_nf
      rw [hsub]; exact (abs_norm_sub_norm_le (z₁ i) (z₂ i)).trans (norm_le_pi_norm (z₁ - z₂) i)
    · rw [Real.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
      dsimp only [phi]
      have hsub : |1 + ‖p₁.1 - p₁.2‖ - (1 + ‖p₂.1 - p₂.2‖)| =
          |‖p₁.1 - p₁.2‖ - ‖p₂.1 - p₂.2‖| := by ring_nf
      rw [hsub]
      have h2 : (p₁.1 - p₁.2) - (p₂.1 - p₂.2) = (p₁.1 - p₂.1) - (p₁.2 - p₂.2) := by abel
      exact (abs_norm_sub_norm_le _ _).trans ((h2 ▸ norm_sub_le (p₁.1 - p₂.1) (p₁.2 - p₂.2)).trans
        (by linarith [le_max_left ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖,
          le_max_right ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖]))
  obtain ⟨x_lin_fo, hx_lin_fo, hx_lin0, _⟩ :=
    existsUnique_firstOrderSol hM isNonlinearWeights_const_one x₀
  have hx_lin : IsLinearSol M x_lin_fo :=
    (isLinearSol_iff_isFirstOrderSol_const_one M x_lin_fo).mpr hx_lin_fo
  obtain ⟨x_nl, hx_nl, hx_nl0, _⟩ := existsUnique_firstOrderSol hM hW x₀
  have hdiam_pos : 0 < stateDiam x₀ := by
    have h10 : ‖x₀ 1 - x₀ 0‖ = 1 := by
      have hs : x₀ 1 - x₀ 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by dsimp only [x₀]; simp
      rw [hs]; simp
    exact zero_lt_one.trans_le (h10 ▸ norm_sub_le_stateDiam x₀ 1 0)
  have hno_moreau : ∀ T' > 0, ∀ μ' > 0, ∀ (GStar : Digraph (Fin 3)),
      (∀ k : ℕ, GStar ≤ connGraph M T' μ' ((k : ℝ) * T')) →
      ∀ I : Fin 3, ¬ IsGloballyReachable GStar I := by
    intro T' hT' μ' hμ' GStar hG I hReach
    obtain ⟨m₀, k₀, hm₀_mod, hsub₀⟩ := exists_mult_subinterval_in_dyadic hT' 0
    obtain ⟨m₁, k₁, hm₁_mod, hsub₁⟩ := exists_mult_subinterval_in_dyadic hT' 1
    have hno_in_0 : ∀ p : Fin 3, ¬ GStar.Adj p 0 := by
      intro p hp
      have hadj := (connGraph_adj M T' μ' ((k₁ : ℝ) * T') p 0).mp (hG k₁ hp)
      have hzero : ∫ s in ((k₁ : ℝ) * T')..((k₁ : ℝ) * T' + T'), M p 0 s = 0 := by
        have hcongr : ∀ s ∈ uIcc ((k₁ : ℝ) * T') ((k₁ : ℝ) * T' + T'), M p 0 s = 0 := by
          intro s hs; rw [uIcc_of_le (by linarith)] at hs
          have hdy := dyadicLeaderSwitch_eq_of_mem_dyadic (hsub₁ s hs).1 (hsub₁ s hs).2
          dsimp only [M]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hdy, hm₁_mod]; norm_num
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hzero, mul_zero] at hadj; linarith
    have hno_in_1 : ∀ p : Fin 3, ¬ GStar.Adj p 1 := by
      intro p hp
      have hadj := (connGraph_adj M T' μ' ((k₀ : ℝ) * T') p 1).mp (hG k₀ hp)
      have hzero : ∫ s in ((k₀ : ℝ) * T')..((k₀ : ℝ) * T' + T'), M p 1 s = 0 := by
        have hcongr : ∀ s ∈ uIcc ((k₀ : ℝ) * T') ((k₀ : ℝ) * T' + T'), M p 1 s = 0 := by
          intro s hs; rw [uIcc_of_le (by linarith)] at hs
          have hdy := dyadicLeaderSwitch_eq_of_mem_dyadic (hsub₀ s hs).1 (hsub₀ s hs).2
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          dsimp only [M]
          rw [ite_eq_right_iff.mpr fun h ↦ (h10 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hdy, hm₀_mod]; norm_num
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hzero, mul_zero] at hadj; linarith
    have hno_in_2 : ∀ p : Fin 3, ¬ GStar.Adj p 2 := by
      intro p hp
      have hadj := (connGraph_adj M T' μ' ((0 : ℕ) * T') p 2).mp (hG 0 hp)
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      have hM2 : M p 2 = fun _ ↦ 0 := funext fun _ ↦ by
        dsimp only [M]
        rw [ite_eq_right_iff.mpr fun h ↦ (h20 h).elim, ite_eq_right_iff.mpr fun h ↦ (h21 h).elim]
      rw [hM2, intervalIntegral.integral_zero, mul_zero] at hadj; linarith
    have hno_edge : ∀ p q : Fin 3, ¬ GStar.Adj p q := fun p q ↦ by
      fin_cases q
      · exact hno_in_0 p
      · exact hno_in_1 p
      · exact hno_in_2 p
    let j : Fin 3 := if I = 0 then 1 else 0
    have hj_ne : j ≠ I := by fin_cases I <;> decide
    have hwalk : ReflTransGen GStar.Adj j I := (isGloballyReachable_iff GStar I).mp hReach j
    rcases ReflTransGen.cases_head hwalk with hjeq | ⟨c, hjc, _⟩
    · exact hj_ne hjeq
    · exact hno_edge j c hjc
  exact ⟨lam, phi, M, 1, 1 / 2, x_lin_fo, x_nl, rfl, rfl, hM, hISC, hW, hx_lin, hx_nl,
    hx_lin0.symm ▸ hdiam_pos, hx_nl0.symm ▸ hdiam_pos,
    isc_linear_reachesConsensus hM hx_lin hISC,
    isc_reachesConsensus hM hW hx_nl hISC,
    hno_moreau 1 zero_lt_one (1 / 2) (by norm_num),
    hno_moreau⟩

end SwitchingLeaderWitness

end Papers.arxiv_2510_11334
