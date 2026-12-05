module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_18439.GammaAsymptotics

/-!
# Laplace Integration and Free Energy Limit (Theorem 1)

This module completes Step `(iv) Laplace's method of integration` of Section 4 and proves
Theorem 1 (`\label{thm:free}`, lines 182–188 & 235–313) of Banerjee and Jana (`arXiv:2511.18439`).

## Main declarations

- `Papers.arxiv_2511_18439.simplexOpenRegion`,
  `Papers.arxiv_2511_18439.diagPartitionFun_blockLevel_eq_integral`:
  exact `K`-dimensional Dirichlet chart representation of the discretized partition function
  (`\label{eq:expt}`, line 255).
- `Papers.arxiv_2511_18439.diagFreeEnergy_blockLevel_le`,
  `Papers.arxiv_2511_18439.eventually_diagFreeEnergy_blockLevel_ge`:
  Laplace upper and lower bounds for the discretized spherical partition function
  (`\label{eq:expt}`, lines 306–313).
- `Papers.arxiv_2511_18439.tendsto_freeEnergy_div_of_hasTwoSpikeSemicircleRigidity`,
  `Papers.arxiv_2511_18439.ae_tendsto_freeEnergy_div`:
  Theorem 1: convergence `F_n(β) / n → freeEnergyLimit β J` pathwise under
  `HasTwoSpikeSemicircleRigidity` and almost surely for random interaction matrices.

## Source correspondence

`maintex.tex` (`arXiv:2511.18439`):
- Section 3 (`Theorem 1`, lines 182–188):
  `tendsto_freeEnergy_div_of_hasTwoSpikeSemicircleRigidity`, `ae_tendsto_freeEnergy_div`.
- Section 4 (`(iv) Laplace's method of integration`, lines 306–313):
  `simplexOpenRegion`, `diagPartitionFun_blockLevel_eq_integral`, `diagFreeEnergy_blockLevel_le`,
  `eventually_diagFreeEnergy_blockLevel_ge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2511_18439

/-! ### 3. Laplace Integration Bounds on the `K`-Simplex -/

section LaplaceBounds

/-- Open `K`-dimensional simplex chart domain `{u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}`.
-/
def simplexOpenRegion (K : ℕ) : Set (Fin K → ℝ) :=
  {u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}

private theorem measurableSet_simplexOpenRegion (K : ℕ) : MeasurableSet (simplexOpenRegion K) := by
  have hpi : {u : Fin K → ℝ | ∀ i, 0 < u i} = Set.univ.pi (fun _ : Fin K ↦ Set.Ioi (0 : ℝ)) := by
    ext u; simp
  have hopen1 : IsOpen {u : Fin K → ℝ | ∀ i, 0 < u i} := by
    rw [hpi]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  have hcont_sum : Continuous (fun u : Fin K → ℝ ↦ ∑ i : Fin K, u i) := by fun_prop
  exact (hopen1.inter (isOpen_lt hcont_sum continuous_const)).measurableSet

private theorem volume_simplexOpenRegion_le_one (K : ℕ) :
    volume (simplexOpenRegion K) ≤ 1 := by
  have hsub : simplexOpenRegion K ⊆ Set.univ.pi (fun _ : Fin K ↦ Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo]
    refine fun i ↦ ⟨hu.1 i, ?_⟩
    have hle : u i ≤ ∑ j : Fin K, u j :=
      Finset.single_le_sum (fun j _ ↦ (hu.1 j).le) (Finset.mem_univ i)
    linarith [hu.2]
  calc volume (simplexOpenRegion K)
      ≤ volume (Set.univ.pi (fun _ : Fin K ↦ Set.Ioo (0 : ℝ) 1)) := measure_mono hsub
    _ = ∏ _ : Fin K, volume (Set.Ioo (0 : ℝ) 1) := Measure.pi_pi _ _
    _ = 1 := by simp [Real.volume_Ioo]

/-- Exact `K`-dimensional Dirichlet chart integral formula for
`diagPartitionFun (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β` (`\label{eq:expt}`, line 255).
-/
theorem diagPartitionFun_blockLevel_eq_integral {n K : ℕ} (hK : 0 < K) (hn : K + 2 ≤ n)
    (J : ℝ) (lamTilde : Fin (K + 1) → ℝ) (β : ℝ) :
    diagPartitionFun (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β =
      dirichletNormConst n K hK *
        ∫ u in simplexOpenRegion K,
          (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
            Real.exp (((n : ℝ) / 2) *
              (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
                β * ∑ i : Fin K, lamTilde i.castSucc * u i)) := by
  let f : Fin n → Fin (K + 1) := spikeBlockMap n K hK
  have hf_surj : Function.Surjective f := surjective_spikeBlockMap hK hn
  have hm0 : (Finset.univ.filter (fun j : Fin n ↦ f j = 0)).card = 2 :=
    card_fiber_zero_spikeBlockMap hK (by omega)
  let g : (Fin (K + 1) → ℝ) → ℝ := fun r ↦
    Real.exp (((n : ℝ) / 2) * (β * ∑ l : Fin (K + 1), blockLevel J lamTilde l * r l))
  have hg_sm : StronglyMeasurable g := by fun_prop
  have hcomp : (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (β * diagHamiltonian (blockLevel J lamTilde ∘ f) η.val)) =
      fun η ↦ g (fun l ↦ ∑ j with f j = l, (η.val.ofLp j) ^ 2) := by
    funext η
    simp only [g, diagHamiltonian_def, Function.comp_apply]
    congr 1
    have hsum : ∑ j : Fin n, blockLevel J lamTilde (f j) * (η.val.ofLp j) ^ 2 =
        ∑ l : Fin (K + 1), blockLevel J lamTilde l * ∑ j with f j = l, (η.val.ofLp j) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hsum]
    ring
  rw [diagPartitionFun_def, hcomp,
    integral_comp_fiberSum_sq_uniformSphereMeasure hf_surj hm0 hg_sm]
  change (∫ u in simplexOpenRegion K,
      (dirichletNormConst n K hK *
        ∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) •
        g (fun l ↦ dirichletChartZero K u l)) = _
  have hrew_smul : (fun u : Fin K → ℝ ↦
      (dirichletNormConst n K hK *
        ∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) •
        g (fun l ↦ dirichletChartZero K u l)) =
      fun u ↦ dirichletNormConst n K hK *
        ((∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
          g (fun l ↦ dirichletChartZero K u l)) := by
    funext u; rw [smul_eq_mul]; ring
  rw [hrew_smul, integral_const_mul]
  congr 1
  refine setIntegral_congr_fun (measurableSet_simplexOpenRegion K) fun u _ ↦ ?_
  congr 1
  simp only [g, Fin.sum_univ_succ, dirichletChartZero_zero, dirichletChartZero_succ,
    blockLevel_zero, blockLevel_succ]
  congr 1
  ring

private theorem blockLevel_integrand_le {n K : ℕ} (hK : 0 < K) (hn : 4 * K + 2 ≤ n)
    {J β : ℝ} (hβ : 0 < β) (hJ : 1 < J)
    {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde)
    {u : Fin K → ℝ} (hu : u ∈ simplexOpenRegion K) :
    (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
      Real.exp (((n : ℝ) / 2) *
        (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
          β * ∑ i : Fin K, lamTilde i.castSucc * u i)) ≤
      Real.exp (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) *
        (K : ℝ) ^ (-(((n - 4 * K : ℕ) : ℝ) / 2)) *
        Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
          simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have h_all : ∀ j : Fin (K + 1), lamTilde j ∈ Set.Icc (-2 : ℝ) 2 := fun j ↦
    ⟨hgrid.2.2.2.1 ▸ hgrid.2.1 (Fin.le_last j), (hgrid.2.1 (Fin.zero_le j)).trans hgrid.2.2.1⟩
  have hu_pos : ∀ i : Fin K, 0 < u i := hu.1
  have hu_lt1 : ∀ i : Fin K, u i < 1 := fun i ↦ by
    have hle : u i ≤ ∑ j : Fin K, u j :=
      Finset.single_le_sum (fun j _ ↦ (hu_pos j).le) (Finset.mem_univ i)
    linarith [hu.2]
  have hpow_le : (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) ≤
      ∏ i : Fin K, u i ^ (((n - 4 * K : ℕ) : ℝ) / (2 * (K : ℝ))) := by
    suffices h : ∀ s : Finset (Fin K),
        (∏ i ∈ s, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) ≤
          ∏ i ∈ s, u i ^ (((n - 4 * K : ℕ) : ℝ) / (2 * (K : ℝ))) from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        refine mul_le_mul ?_ ih
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu_pos i).le _)
          (Real.rpow_nonneg (hu_pos a).le _)
        refine Real.rpow_le_rpow_of_exponent_ge (hu_pos a) (hu_lt1 a).le ?_
        have hm_lo := (card_fiber_succ_spikeBlockMap_bounds (n := n) hK (by omega) a).1
        have hdiv : (n - 2) < K * ((n - 2) / K + 1) := Nat.lt_mul_div_succ (n - 2) hK
        have hnat : n - 4 * K ≤ K * ((n - 2) / K) - 2 * K := by
          have : n - 2 < K * ((n - 2) / K) + K := by
            have hcomm : K * ((n - 2) / K + 1) = K * ((n - 2) / K) + K := by ring
            omega
          omega
        have hcast : ((n - 4 * K : ℕ) : ℝ) ≤ (K : ℝ) * ((spikeBlockCard n K hK a : ℝ) - 2) := by
          have h1 : ((n - 4 * K : ℕ) : ℝ) ≤ ((K * ((n - 2) / K) : ℕ) : ℝ) - 2 * (K : ℝ) := by
            have hsub : ((K * ((n - 2) / K) - 2 * K : ℕ) : ℝ) =
                ((K * ((n - 2) / K) : ℕ) : ℝ) - 2 * (K : ℝ) := by
              rw [Nat.cast_sub (by omega)]
              push_cast
              ring
            have hle : ((n - 4 * K : ℕ) : ℝ) ≤ ((K * ((n - 2) / K) - 2 * K : ℕ) : ℝ) :=
              Nat.cast_le.mpr hnat
            linarith
          have h2 : ((K * ((n - 2) / K) : ℕ) : ℝ) ≤ (K : ℝ) * (spikeBlockCard n K hK a : ℝ) := by
            rw [Nat.cast_mul]
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm_lo) hK_pos.le
          nlinarith
        rw [div_le_iff₀ (by positivity)]
        linarith
  have hpow_exp :
      (∏ i : Fin K, u i ^ (((n - 4 * K : ℕ) : ℝ) / (2 * (K : ℝ)))) =
      Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
        ((1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i))) := by
    have hterm : ∀ i : Fin K,
        u i ^ (((n - 4 * K : ℕ) : ℝ) / (2 * (K : ℝ))) =
        Real.exp ((((n - 4 * K : ℕ) : ℝ) / (2 * (K : ℝ))) * Real.log (u i)) := fun i ↦ by
      rw [Real.rpow_def_of_pos (hu_pos i), mul_comm]
    simp_rw [hterm, ← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    field_simp [hK_ne]
  let L : ℝ := β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
    β * ∑ i : Fin K, lamTilde i.castSucc * u i
  have hL_le : |L| ≤ 2 * β * (J + J⁻¹ + 2) := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin K, u i := Finset.sum_nonneg fun i _ ↦ (hu_pos i).le
    have hsum_le1 : ∑ i : Fin K, u i ≤ 1 := hu.2.le
    have hterm1 : |β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i)| ≤ β * (J + J⁻¹) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < β * (J + J⁻¹)),
        abs_of_nonneg (by linarith)]
      have : (β * (J + J⁻¹)) * (1 - ∑ i : Fin K, u i) ≤ (β * (J + J⁻¹)) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hterm2 : |β * ∑ i : Fin K, lamTilde i.castSucc * u i| ≤ 2 * β := by
      rw [abs_mul, abs_of_pos hβ]
      calc β * |∑ i : Fin K, lamTilde i.castSucc * u i|
          ≤ β * ∑ i : Fin K, |lamTilde i.castSucc * u i| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ.le
        _ = β * ∑ i : Fin K, |lamTilde i.castSucc| * u i := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_pos (hu_pos i)]
        _ ≤ β * ∑ i : Fin K, 2 * u i := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hβ.le
            exact mul_le_mul_of_nonneg_right (abs_le.mpr (h_all i.castSucc)) (hu_pos i).le
        _ = 2 * β * ∑ i : Fin K, u i := by rw [← Finset.mul_sum]; ring
        _ ≤ 2 * β := by nlinarith
    have htri := abs_add_le (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i))
      (β * ∑ i : Fin K, lamTilde i.castSucc * u i)
    have h1 : |L| ≤ β * (J + J⁻¹) + 2 * β := by dsimp [L]; linarith
    have h2 : β * (J + J⁻¹) + 2 * β ≤ 2 * β * (J + J⁻¹ + 2) := by
      have : 0 ≤ β * (J + J⁻¹) + 2 * β := by positivity
      linarith [show 2 * β * (J + J⁻¹ + 2) = 2 * (β * (J + J⁻¹) + 2 * β) by ring]
    linarith
  have hn_split : (n : ℝ) / 2 = ((n - 4 * K : ℕ) : ℝ) / 2 + 2 * (K : ℝ) := by
    have hsub : ((n - 4 * K : ℕ) : ℝ) = (n : ℝ) - 4 * (K : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    linarith
  have hopt := simplexObj_le_simplexOptimizer hβ hJ hgrid
    (r := (dirichletChartZero K u).ofLp)
    (fun i ↦ by simpa using hu_pos i) (sum_dirichletChartZero K u)
  have hobj_eq : simplexObj β J K lamTilde (dirichletChartZero K u).ofLp =
      L + Real.log K + (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i) := by
    simp only [simplexObj_def, dirichletChartZero_zero, dirichletChartZero_succ, L]
  have hK_rpow : (K : ℝ) ^ (-(((n - 4 * K : ℕ) : ℝ) / 2)) =
      Real.exp (-(((n - 4 * K : ℕ) : ℝ) / 2) * Real.log K) := by
    rw [Real.rpow_def_of_pos hK_pos]
    ring_nf
  calc (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) * Real.exp (((n : ℝ) / 2) * L)
      ≤ Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
            ((1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i))) *
          Real.exp (((n : ℝ) / 2) * L) := by
        rw [← hpow_exp]
        exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
            ((1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i)) + ((n : ℝ) / 2) * L) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (4 * (K : ℝ) * β * (J + J⁻¹ + 2) -
          (((n - 4 * K : ℕ) : ℝ) / 2) * Real.log K +
          (((n - 4 * K : ℕ) : ℝ) / 2) *
            simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde)) := by
        refine Real.exp_le_exp.mpr ?_
        have hL_bound : 2 * (K : ℝ) * L ≤ 4 * (K : ℝ) * β * (J + J⁻¹ + 2) := by
          have := mul_le_mul_of_nonneg_left (abs_le.mp hL_le).2 (by positivity : 0 ≤ 2 * (K : ℝ))
          linarith
        have hopt_mul : (((n - 4 * K : ℕ) : ℝ) / 2) *
            simplexObj β J K lamTilde (dirichletChartZero K u).ofLp ≤
            (((n - 4 * K : ℕ) : ℝ) / 2) *
              simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) :=
          mul_le_mul_of_nonneg_left hopt (by positivity)
        have hsplit_L : ((n : ℝ) / 2) * L =
            (((n - 4 * K : ℕ) : ℝ) / 2) * L + 2 * (K : ℝ) * L := by
          rw [hn_split]; ring
        rw [hsplit_L]
        rw [hobj_eq] at hopt_mul
        linarith
    _ = Real.exp (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) *
          (K : ℝ) ^ (-(((n - 4 * K : ℕ) : ℝ) / 2)) *
          Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
            simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde)) := by
        rw [hK_rpow, ← Real.exp_add, ← Real.exp_add]
        ring_nf

/-- Upper Laplace bound on the block-level normalized free energy when `4 * K + 2 ≤ n`. -/
theorem diagFreeEnergy_blockLevel_le {n K : ℕ} (hK : 0 < K) (hn : 4 * K + 2 ≤ n)
    {J β : ℝ} (hβ : 0 < β) (hJ : 1 < J)
    {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde) :
    (1 / (n : ℝ)) * diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β ≤
      (1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) -
        (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * Real.log K +
        (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) / (n : ℝ) +
        (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) *
          simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let M : ℝ := Real.exp (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) *
    (K : ℝ) ^ (-(((n - 4 * K : ℕ) : ℝ) / 2)) *
    Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
      simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde))
  have hM_pos : 0 < M := by positivity
  have hint_le : (∫ u in simplexOpenRegion K,
      (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
        Real.exp (((n : ℝ) / 2) *
          (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
            β * ∑ i : Fin K, lamTilde i.castSucc * u i))) ≤ M := by
    have hle1 : (∫ u in simplexOpenRegion K,
        (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
          Real.exp (((n : ℝ) / 2) *
            (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
              β * ∑ i : Fin K, lamTilde i.castSucc * u i))) ≤
        ∫ _ in simplexOpenRegion K, M := by
      refine setIntegral_mono_on ?_ ?_ (measurableSet_simplexOpenRegion K)
        (fun u hu ↦ blockLevel_integrand_le hK hn hβ hJ hgrid hu)
      · refine IntegrableOn.of_bound
          (lt_of_le_of_lt (volume_simplexOpenRegion_le_one K) ENNReal.one_lt_top) ?_ M
          (ae_restrict_of_forall_mem (measurableSet_simplexOpenRegion K) fun u hu ↦ ?_)
        · exact ((Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
              (measurable_pi_apply i |>.pow_const _).aestronglyMeasurable).mul
            (by fun_prop))
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu.1 i).le _) (Real.exp_pos _).le)]
          exact blockLevel_integrand_le hK hn hβ hJ hgrid hu
      · exact integrableOn_const
          (hs := (lt_of_le_of_lt (volume_simplexOpenRegion_le_one K) ENNReal.one_lt_top).ne)
    rw [setIntegral_const, smul_eq_mul] at hle1
    have hvol_le : (volume.real (simplexOpenRegion K)) ≤ 1 := by
      rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (volume_simplexOpenRegion_le_one K)
    nlinarith
  have hZ_eq := diagPartitionFun_blockLevel_eq_integral hK (by omega : K + 2 ≤ n) J lamTilde β
  have hZ_pos : 0 < diagPartitionFun (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β :=
    diagPartitionFun_pos (by omega) _ β
  have hZ_le : diagPartitionFun (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β ≤
      dirichletNormConst n K hK * M := by
    rw [hZ_eq]
    exact mul_le_mul_of_nonneg_left hint_le (dirichletNormConst_pos hK (by omega)).le
  have hlog := Real.log_le_log hZ_pos hZ_le
  rw [Real.log_mul (dirichletNormConst_pos hK (by omega)).ne' hM_pos.ne'] at hlog
  dsimp [M] at hlog
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hK_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_rpow hK_pos] at hlog
  rw [diagFreeEnergy_def]
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
  have hrew : (1 / (n : ℝ)) *
      (Real.log (dirichletNormConst n K hK) +
        (4 * (K : ℝ) * β * (J + J⁻¹ + 2) +
          -(((n - 4 * K : ℕ) : ℝ) / 2) * Real.log K) +
        (((n - 4 * K : ℕ) : ℝ) / 2) *
          simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde)) =
      (1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) -
        (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * Real.log K +
        (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) / (n : ℝ) +
        (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) *
          simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) := by
    field_simp [hn_pos.ne']
    ring
  linarith

/-- Lower Laplace bound on the block-level normalized free energy for all sufficiently large `n`
(`(iv) Laplace's method of integration`, lines 309–313). -/
theorem eventually_diagFreeEnergy_blockLevel_ge {K : ℕ} (hK : 0 < K)
    {J β δ : ℝ} (hJ : 1 < J) (hβJ : 1 < β * J) (hδ : 0 < δ)
    {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde)
    (hrHat0 : 0 < simplexOptimizer β J K lamTilde 0) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 2) * simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) - δ ≤
        (1 / (n : ℝ)) * diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β := by
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβJ) hJ0.le
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  let rHat : Fin (K + 1) → ℝ := simplexOptimizer β J K lamTilde
  let uHat : Fin K → ℝ := fun i ↦ rHat i.succ
  have huHat_mem : uHat ∈ simplexOpenRegion K := by
    refine ⟨fun i ↦ (simplexOptimizer_succ_pos_and_le hβ hJ hgrid i).1, ?_⟩
    have hsum := sum_simplexOptimizer β J K lamTilde
    rw [Fin.sum_univ_succ] at hsum
    have hsum_u : ∑ i : Fin K, uHat i = ∑ i : Fin K, rHat i.succ := rfl
    linarith
  have hopen : IsOpen (simplexOpenRegion K) := by
    have hpi : {u : Fin K → ℝ | ∀ i, 0 < u i} = Set.univ.pi (fun _ : Fin K ↦ Set.Ioi (0 : ℝ)) := by
      ext u; simp
    have hopen1 : IsOpen {u : Fin K → ℝ | ∀ i, 0 < u i} := by
      rw [hpi]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
    have hcont_sum : Continuous (fun u : Fin K → ℝ ↦ ∑ i : Fin K, u i) := by fun_prop
    exact hopen1.inter (isOpen_lt hcont_sum continuous_const)
  have hcontAt_obj : ContinuousAt (fun u : Fin K → ℝ ↦
      β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
        β * (∑ i : Fin K, lamTilde i.castSucc * u i) +
        Real.log K +
        (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i)) uHat := by
    refine ContinuousAt.add ?_ (continuousAt_const.mul ?_)
    · refine Continuous.continuousAt ?_
      have hsum : Continuous (fun u : Fin K → ℝ ↦ ∑ i : Fin K, u i) := by fun_prop
      have hsum2 : Continuous (fun u : Fin K → ℝ ↦ ∑ i : Fin K, lamTilde i.castSucc * u i) := by
        fun_prop
      exact ((continuous_const.mul (continuous_const.sub hsum)).add
        (continuous_const.mul hsum2)).add continuous_const
    · have hlog_cont : ∀ s : Finset (Fin K),
          ContinuousAt (fun u : Fin K → ℝ ↦ ∑ i ∈ s, Real.log (u i)) uHat := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (ContinuousAt.log (f := fun u : Fin K → ℝ ↦ u a)
              (continuous_apply a).continuousAt (huHat_mem.1 a).ne').add ih
      exact hlog_cont Finset.univ
  have hobj_formula : ∀ u ∈ simplexOpenRegion K,
      simplexObj β J K lamTilde (dirichletChartZero K u).ofLp =
        β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
          β * (∑ i : Fin K, lamTilde i.castSucc * u i) +
          Real.log K +
          (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i) := by
    intro u _
    simp only [simplexObj_def, dirichletChartZero_zero, dirichletChartZero_succ]
  have hchart_uHat : (dirichletChartZero K uHat).ofLp = rHat := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [dirichletChartZero_zero]
      have hsum := sum_simplexOptimizer β J K lamTilde
      rw [Fin.sum_univ_succ] at hsum
      have hsum_u : ∑ i : Fin K, uHat i = ∑ i : Fin K, rHat i.succ := rfl
      linarith
    · simp [dirichletChartZero_succ, uHat]
  have hnhds : ∀ᶠ u in 𝓝 uHat,
      u ∈ simplexOpenRegion K ∧
        simplexObj β J K lamTilde rHat - δ ≤
          simplexObj β J K lamTilde (dirichletChartZero K u).ofLp := by
    have hlt : simplexObj β J K lamTilde rHat - δ <
        β * (J + J⁻¹) * (1 - ∑ i : Fin K, uHat i) +
          β * (∑ i : Fin K, lamTilde i.castSucc * uHat i) +
          Real.log K +
          (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (uHat i) := by
      rw [← hobj_formula uHat huHat_mem, hchart_uHat]
      linarith
    filter_upwards [hopen.mem_nhds huHat_mem, hcontAt_obj.eventually (Ioi_mem_nhds hlt)]
      with u hu hval
    refine ⟨hu, ?_⟩
    rw [hobj_formula u hu]
    exact hval.le
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  have hK_ne_empty : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)
  let uMin : ℝ := Finset.univ.inf' hK_ne_empty uHat
  have huMin_pos : 0 < uMin := (Finset.lt_inf'_iff hK_ne_empty).mpr fun i _ ↦ huHat_mem.1 i
  have huMin_le : ∀ i : Fin K, uMin ≤ uHat i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  let ρ' : ℝ := min ρ uMin
  have hρ'_pos : 0 < ρ' := lt_min hρ_pos huMin_pos
  have hball' : ∀ u ∈ Metric.ball uHat ρ',
      u ∈ simplexOpenRegion K ∧
        simplexObj β J K lamTilde rHat - δ ≤
          simplexObj β J K lamTilde (dirichletChartZero K u).ofLp := fun u hu ↦
    hball (Metric.ball_subset_ball (min_le_left _ _) hu)
  let B : ℝ := max (|Real.log (ρ' / 2)| + 1) 2
  have hB_pos : 0 < B := lt_of_lt_of_le two_pos (le_max_right _ _)
  have hvol_ball_formula : ∀ r : ℝ, 0 < r →
      volume (Metric.ball uHat r) = ENNReal.ofReal ((2 * r) ^ K) := by
    intro r hr
    have hpi : Metric.ball uHat r = Set.univ.pi (fun i : Fin K ↦ Metric.ball (uHat i) r) := by
      ext u
      simp [Metric.mem_ball, dist_pi_lt_iff hr]
    rw [hpi]
    change (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ))
      (Set.univ.pi fun i : Fin K ↦ Metric.ball (uHat i) r) = _
    rw [Measure.pi_pi]
    simp only [Real.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow (by positivity) K).symm
  have hvol_ball : volume (Metric.ball uHat ρ') = ENNReal.ofReal ((2 * ρ') ^ K) :=
    hvol_ball_formula ρ' hρ'_pos
  have hvol_pos : 0 < volume.real (Metric.ball uHat ρ') := by
    rw [Measure.real, hvol_ball, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hasymp_norm := tendsto_log_dirichletNormConst_div_n hK
  have hconst_lim : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) -
        (1 / 2) * Real.log K +
        (1 / (n : ℝ)) * (Real.log (volume.real (Metric.ball uHat ρ')) - 4 * (K : ℝ) * B))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) - (1 / 2) * Real.log K)
        atTop (𝓝 0) := by
      simpa using hasymp_norm.sub_const ((1 / 2) * Real.log K)
    have h2 : Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ)) * (Real.log (volume.real (Metric.ball uHat ρ')) - 4 * (K : ℝ) * B))
        atTop (𝓝 0) := by
      have hdiv_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hdiv_lim.mul_const
        (Real.log (volume.real (Metric.ball uHat ρ')) - 4 * (K : ℝ) * B)
    simpa using h1.add h2
  have hev_err := hconst_lim.eventually (Ioi_mem_nhds (neg_lt_zero.mpr (half_pos hδ)))
  filter_upwards [hev_err, eventually_ge_atTop (4 * K + 2)] with n herr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hball_half : ∀ u ∈ Metric.ball uHat (ρ' / 2),
      u ∈ simplexOpenRegion K ∧
        simplexObj β J K lamTilde rHat - δ ≤
          simplexObj β J K lamTilde (dirichletChartZero K u).ofLp ∧
        ∀ i : Fin K, ρ' / 2 ≤ u i ∧ u i ≤ 1 := by
    intro u hu
    have hu' := hball' u (Metric.ball_subset_ball (by linarith) hu)
    refine ⟨hu'.1, hu'.2, fun i ↦ ?_⟩
    have hdist : dist (u i) (uHat i) < ρ' / 2 :=
      lt_of_le_of_lt (dist_le_pi_dist u uHat i) (Metric.mem_ball.mp hu)
    rw [Real.dist_eq, abs_lt] at hdist
    have hρ'_le_u : ρ' ≤ uHat i := (min_le_right _ _).trans (huMin_le i)
    have hlo : ρ' / 2 ≤ u i := by linarith [hdist.1]
    have hhi : u i ≤ 1 := by
      have hle : u i ≤ ∑ j : Fin K, u j :=
        Finset.single_le_sum (fun j _ ↦ (hu'.1.1 j).le) (Finset.mem_univ i)
      linarith [hu'.1.2]
    exact ⟨hlo, hhi⟩
  let c₁ : ℝ := volume.real (Metric.ball uHat (ρ' / 2)) * Real.exp (-3 * (K : ℝ) * B) *
    (K : ℝ) ^ (-((n : ℝ) / 2)) *
    Real.exp (((n : ℝ) / 2) * (simplexObj β J K lamTilde rHat - δ))
  have hvol_half : volume (Metric.ball uHat (ρ' / 2)) = ENNReal.ofReal ((2 * (ρ' / 2)) ^ K) :=
    hvol_ball_formula (ρ' / 2) (half_pos hρ'_pos)
  have hvol_half_pos : 0 < volume.real (Metric.ball uHat (ρ' / 2)) := by
    rw [Measure.real, hvol_half, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hc₁_pos : 0 < c₁ := by positivity
  let m₀ : ℝ := Real.exp (-3 * (K : ℝ) * B) * (K : ℝ) ^ (-((n : ℝ) / 2)) *
    Real.exp (((n : ℝ) / 2) * (simplexObj β J K lamTilde rHat - δ))
  have hpt_ge : ∀ u ∈ Metric.ball uHat (ρ' / 2),
      m₀ ≤ (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
        Real.exp (((n : ℝ) / 2) *
          (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
            β * ∑ i : Fin K, lamTilde i.castSucc * u i)) := by
    intro u hu
    obtain ⟨hu_open, hobj_lo, hu_bounds⟩ := hball_half u hu
    have hlog_abs : ∀ i : Fin K, |Real.log (u i)| ≤ B := fun i ↦ by
      obtain ⟨hlo, hhi⟩ := hu_bounds i
      rw [abs_of_nonpos (Real.log_nonpos (by linarith) hhi), neg_le]
      have h1 : Real.log (ρ' / 2) ≤ Real.log (u i) := Real.log_le_log (by positivity) hlo
      have h2 : -B ≤ Real.log (ρ' / 2) := by
        have := neg_abs_le (Real.log (ρ' / 2))
        have : |Real.log (ρ' / 2)| ≤ B :=
          (by linarith : |Real.log (ρ' / 2)| ≤ |Real.log (ρ' / 2)| + 1).trans (le_max_left _ _)
        linarith
      linarith
    have hres_abs : ∀ i : Fin K,
        |(spikeBlockCard n K hK i : ℝ) / 2 - (n : ℝ) / (2 * (K : ℝ)) - 1| ≤ 3 := fun i ↦ by
      obtain ⟨hm_lo, hm_hi⟩ := card_fiber_succ_spikeBlockMap_bounds (n := n) hK (by omega) i
      have hdiv : (n - 2) < K * ((n - 2) / K + 1) := Nat.lt_mul_div_succ (n - 2) hK
      have hnat_lo : n - 2 ≤ K * spikeBlockCard n K hK i + K := by
        have h1 : K * ((n - 2) / K + 1) = K * ((n - 2) / K) + K := by ring
        have h2 : K * ((n - 2) / K) ≤ K * spikeBlockCard n K hK i := Nat.mul_le_mul_left K hm_lo
        omega
      have hnat_hi : K * spikeBlockCard n K hK i ≤ n - 2 + K := by
        have h1 : K * ((n - 2) / K) ≤ n - 2 := by
          simpa [Nat.mul_comm] using Nat.div_mul_le_self (n - 2) K
        have h2 : K * spikeBlockCard n K hK i ≤ K * ((n - 2) / K + 1) :=
          Nat.mul_le_mul_left K hm_hi
        have h3 : K * ((n - 2) / K + 1) = K * ((n - 2) / K) + K := by ring
        omega
      have hcast_lo : (n : ℝ) - 2 - (K : ℝ) ≤ (K : ℝ) * (spikeBlockCard n K hK i : ℝ) := by
        have hsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
        have hle : ((n - 2 : ℕ) : ℝ) ≤ ((K * spikeBlockCard n K hK i + K : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat_lo
        push_cast at hle; linarith
      have hcast_hi : (K : ℝ) * (spikeBlockCard n K hK i : ℝ) ≤ (n : ℝ) - 2 + (K : ℝ) := by
        have hsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
        have hle : ((K * spikeBlockCard n K hK i : ℕ) : ℝ) ≤ ((n - 2 + K : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat_hi
        push_cast at hle; linarith
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · rw [le_sub_iff_add_le]
        have h1 : (n : ℝ) / (2 * (K : ℝ)) - 2 ≤ (spikeBlockCard n K hK i : ℝ) / 2 := by
          rw [div_sub', div_le_div_iff₀ (by positivity) (by positivity)]
          · nlinarith
          · positivity
        linarith
      · rw [sub_le_iff_le_add]
        have h1 : (spikeBlockCard n K hK i : ℝ) / 2 ≤ (n : ℝ) / (2 * (K : ℝ)) + 4 := by
          rw [div_add', div_le_div_iff₀ (by positivity) (by positivity)]
          · nlinarith
          · positivity
        linarith
    have hprod_eq : (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) =
        Real.exp (((n : ℝ) / 2) * ((1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i)) +
          ∑ i : Fin K, ((spikeBlockCard n K hK i : ℝ) / 2 - (n : ℝ) / (2 * (K : ℝ)) - 1) *
            Real.log (u i)) := by
      have hterm : ∀ i : Fin K,
          u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1) =
          Real.exp (((n : ℝ) / (2 * (K : ℝ))) * Real.log (u i) +
            ((spikeBlockCard n K hK i : ℝ) / 2 - (n : ℝ) / (2 * (K : ℝ)) - 1) *
              Real.log (u i)) := fun i ↦ by
        rw [Real.rpow_def_of_pos (hu_open.1 i)]
        congr 1
        ring
      simp_rw [hterm, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      field_simp [hK_ne]
    let L : ℝ := β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
      β * ∑ i : Fin K, lamTilde i.castSucc * u i
    have hobj_eq : simplexObj β J K lamTilde (dirichletChartZero K u).ofLp =
        L + Real.log K + (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i) := by
      simp only [simplexObj_def, dirichletChartZero_zero, dirichletChartZero_succ, L]
    have hK_rpow : (K : ℝ) ^ (-((n : ℝ) / 2)) = Real.exp (-((n : ℝ) / 2) * Real.log K) := by
      rw [Real.rpow_def_of_pos hK_pos]
      ring_nf
    rw [hprod_eq, ← Real.exp_add]
    dsimp [m₀]
    rw [hK_rpow, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hres_sum : -3 * (K : ℝ) * B ≤
        ∑ i : Fin K, ((spikeBlockCard n K hK i : ℝ) / 2 - (n : ℝ) / (2 * (K : ℝ)) - 1) *
          Real.log (u i) := by
      have h1 : ∑ i : Fin K,
          |((spikeBlockCard n K hK i : ℝ) / 2 - (n : ℝ) / (2 * (K : ℝ)) - 1) *
            Real.log (u i)| ≤ 3 * (K : ℝ) * B := by
        calc ∑ i : Fin K,
              |((spikeBlockCard n K hK i : ℝ) / 2 - (n : ℝ) / (2 * (K : ℝ)) - 1) *
                Real.log (u i)|
            = ∑ i : Fin K,
                |(spikeBlockCard n K hK i : ℝ) / 2 - (n : ℝ) / (2 * (K : ℝ)) - 1| *
                  |Real.log (u i)| := by
              refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
          _ ≤ ∑ _ : Fin K, 3 * B := Finset.sum_le_sum fun i _ ↦
              mul_le_mul (hres_abs i) (hlog_abs i) (abs_nonneg _) zero_le_three
          _ = 3 * (K : ℝ) * B := by simp; ring
      have h2 := neg_abs_le (∑ i : Fin K,
        ((spikeBlockCard n K hK i : ℝ) / 2 - (n : ℝ) / (2 * (K : ℝ)) - 1) * Real.log (u i))
      have h3 := Finset.abs_sum_le_sum_abs (fun i : Fin K ↦
        ((spikeBlockCard n K hK i : ℝ) / 2 - (n : ℝ) / (2 * (K : ℝ)) - 1) * Real.log (u i))
        Finset.univ
      linarith
    have hobj_mul : ((n : ℝ) / 2) * (simplexObj β J K lamTilde rHat - δ) ≤
        ((n : ℝ) / 2) * simplexObj β J K lamTilde (dirichletChartZero K u).ofLp :=
      mul_le_mul_of_nonneg_left hobj_lo (by positivity)
    rw [hobj_eq] at hobj_mul
    linarith
  have hint_ge : c₁ ≤ ∫ u in simplexOpenRegion K,
      (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
        Real.exp (((n : ℝ) / 2) *
          (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
            β * ∑ i : Fin K, lamTilde i.castSucc * u i)) := by
    let M_hi : ℝ := Real.exp (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) *
      (K : ℝ) ^ (-(((n - 4 * K : ℕ) : ℝ) / 2)) *
      Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
        simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde))
    have hint_integrable : IntegrableOn
        (fun u : Fin K → ℝ ↦
          (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
            Real.exp (((n : ℝ) / 2) *
              (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
                β * ∑ i : Fin K, lamTilde i.castSucc * u i)))
        (simplexOpenRegion K) := by
      refine IntegrableOn.of_bound
        (lt_of_le_of_lt (volume_simplexOpenRegion_le_one K) ENNReal.one_lt_top) ?_ M_hi
        (ae_restrict_of_forall_mem (measurableSet_simplexOpenRegion K) fun u hu ↦ ?_)
      · exact ((Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
            (measurable_pi_apply i |>.pow_const _).aestronglyMeasurable).mul
          (by fun_prop))
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu.1 i).le _) (Real.exp_pos _).le)]
        exact blockLevel_integrand_le hK hn hβ hJ hgrid hu
    have hset_mono := setIntegral_mono_set hint_integrable
      (ae_restrict_of_forall_mem (measurableSet_simplexOpenRegion K) fun u hu ↦
        mul_nonneg (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu.1 i).le _)
          (Real.exp_pos _).le)
      (Eventually.of_forall fun u hu ↦ (hball_half u hu).1)
    have hball_int : c₁ ≤ ∫ u in Metric.ball uHat (ρ' / 2),
        (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
          Real.exp (((n : ℝ) / 2) *
            (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
              β * ∑ i : Fin K, lamTilde i.castSucc * u i)) := by
      have hconst_int : ∫ _ in Metric.ball uHat (ρ' / 2), m₀ = c₁ := by
        rw [setIntegral_const, smul_eq_mul]
        dsimp [c₁, m₀]
        ring
      rw [← hconst_int]
      refine setIntegral_mono_on
        (integrableOn_const (hs := by rw [hvol_half]; exact ENNReal.ofReal_ne_top))
        (hint_integrable.mono_set fun u hu ↦ (hball_half u hu).1)
        measurableSet_ball hpt_ge
    linarith
  have hZ_eq := diagPartitionFun_blockLevel_eq_integral hK (by omega : K + 2 ≤ n) J lamTilde β
  have hZ_pos : 0 < diagPartitionFun (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β :=
    diagPartitionFun_pos (by omega) _ β
  have hZ_ge : dirichletNormConst n K hK * c₁ ≤
      diagPartitionFun (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β := by
    rw [hZ_eq]
    exact mul_le_mul_of_nonneg_left hint_ge (dirichletNormConst_pos hK (by omega)).le
  have hlog := Real.log_le_log (mul_pos (dirichletNormConst_pos hK (by omega)) hc₁_pos) hZ_ge
  rw [Real.log_mul (dirichletNormConst_pos hK (by omega)).ne' hc₁_pos.ne'] at hlog
  dsimp [c₁] at hlog
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (mul_pos hvol_half_pos (Real.exp_pos _)).ne' (Real.rpow_pos_of_pos hK_pos _).ne',
    Real.log_mul hvol_half_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_rpow hK_pos] at hlog
  have hvol_rel : Real.log (volume.real (Metric.ball uHat ρ')) - (K : ℝ) * Real.log 2 ≤
      Real.log (volume.real (Metric.ball uHat (ρ' / 2))) := by
    rw [Measure.real, Measure.real, hvol_ball, hvol_half,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      Real.log_pow, Real.log_pow]
    have hlog2 : Real.log (2 * (ρ' / 2)) = Real.log (2 * ρ') - Real.log 2 := by
      have hid : 2 * (ρ' / 2) = (2 * ρ') / 2 := by ring
      rw [hid, Real.log_div (by positivity) two_ne_zero]
    rw [hlog2]
    ring_nf
    exact le_rfl
  rw [diagFreeEnergy_def]
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
  have hB1 : Real.log 2 ≤ B :=
    (Real.log_le_self zero_le_two).trans (le_max_right _ _)
  have hKB : (K : ℝ) * Real.log 2 ≤ (K : ℝ) * B :=
    mul_le_mul_of_nonneg_left hB1 hK_pos.le
  have hrew : (1 / (n : ℝ)) *
      (Real.log (dirichletNormConst n K hK) +
        (Real.log (volume.real (Metric.ball uHat ρ')) - 4 * (K : ℝ) * B +
          -((n : ℝ) / 2) * Real.log K +
          ((n : ℝ) / 2) * (simplexObj β J K lamTilde rHat - δ))) ≤
      (1 / (n : ℝ)) *
        (Real.log (dirichletNormConst n K hK) +
          (Real.log (volume.real (Metric.ball uHat (ρ' / 2))) + -3 * (K : ℝ) * B +
            -((n : ℝ) / 2) * Real.log K +
            ((n : ℝ) / 2) * (simplexObj β J K lamTilde rHat - δ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hrew2 : (1 / (n : ℝ)) *
      (Real.log (dirichletNormConst n K hK) +
        (Real.log (volume.real (Metric.ball uHat ρ')) - 4 * (K : ℝ) * B +
          -((n : ℝ) / 2) * Real.log K +
          ((n : ℝ) / 2) * (simplexObj β J K lamTilde rHat - δ))) =
      (1 / 2) * simplexObj β J K lamTilde rHat - δ / 2 +
        ((1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) -
          (1 / 2) * Real.log K +
          (1 / (n : ℝ)) * (Real.log (volume.real (Metric.ball uHat ρ')) - 4 * (K : ℝ) * B)) := by
    field_simp [hn_pos.ne']
    ring
  linarith

end LaplaceBounds

/-! ### 4. Convergence of the Normalized Free Energy (Theorem 1) -/

section FreeEnergyConvergence

/-- **Theorem 1 (`\label{thm:free}`, lines 182–188)**: if `X` satisfies the two-spike
semicircular rigidity condition `HasTwoSpikeSemicircleRigidity X J c` with `1 < J` and
`1 < β * J`, then the normalized free energy `freeEnergy (X n) β / n` converges to
`freeEnergyLimit β J` as `n → ∞`. -/
theorem tendsto_freeEnergy_div_of_hasTwoSpikeSemicircleRigidity
    {X : ∀ n, Matrix (Fin n) (Fin n) ℝ} {J c β : ℝ}
    (hJ : 1 < J) (hβJ : 1 < β * J) (hrigid : HasTwoSpikeSemicircleRigidity X J c) :
    Tendsto (fun n : ℕ ↦ freeEnergy (X n) β / (n : ℝ)) atTop (𝓝 (freeEnergyLimit β J)) := by
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβJ) hJ0.le
  rw [Metric.tendsto_atTop]
  intro η hη
  let ε : ℝ := η / (2 * β)
  have hε : 0 < ε := by positivity
  obtain ⟨K₀_pos, _, hK₀_pos⟩ := exists_K₀_simplexOptimizer_zero_pos hJ hβJ
  obtain ⟨C_lim, _, hK₀_lim⟩ :=
    exists_const_simplexObj_optimizer_sub_limit_le hJ hβJ
  obtain ⟨N_K, hN_K⟩ := exists_nat_gt ((C_lim / 2) / (η / 6))
  let K_min : ℕ := max K₀_pos (max N_K 1)
  obtain ⟨K, lamTilde, hgrid, hK_ge, hev_rigid⟩ := hrigid.2.2 ε hε K_min
  have hK : 0 < K := hgrid.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_pos_le : K₀_pos ≤ K :=
    le_trans (le_max_left _ _) hK_ge
  have hN_K_le : N_K ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK_ge
  let rHat : Fin (K + 1) → ℝ := simplexOptimizer β J K lamTilde
  have hrHat0 : 0 < rHat 0 := hK₀_pos K hK_pos_le lamTilde hgrid
  have hopt_close :
      |(1 / 2) * simplexObj β J K lamTilde rHat - freeEnergyLimit β J| ≤ η / 6 := by
    have h1 := hK₀_lim K lamTilde hgrid
    have h2 : |(1 / 2) * simplexObj β J K lamTilde rHat - freeEnergyLimit β J| =
        (1 / 2) * |simplexObj β J K lamTilde rHat - 2 * freeEnergyLimit β J| := by
      have hid : (1 / 2) * simplexObj β J K lamTilde rHat - freeEnergyLimit β J =
          (1 / 2) * (simplexObj β J K lamTilde rHat - 2 * freeEnergyLimit β J) := by ring
      rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h3 : (1 / 2) * (C_lim / (K : ℝ)) ≤ η / 6 := by
      have hdiv : C_lim / 2 < (N_K : ℝ) * (η / 6) := (div_lt_iff₀ (by positivity)).mp hN_K
      have hNK_cast : (N_K : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hN_K_le
      have hmul : (η / 6) * (N_K : ℝ) ≤ (η / 6) * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hNK_cast (by positivity)
      have hdiv2 : (C_lim / 2) / (K : ℝ) ≤ η / 6 := by
        rw [div_le_iff₀ hK_pos]
        linarith
      linarith [show (1 / 2) * (C_lim / (K : ℝ)) = (C_lim / 2) / (K : ℝ) by ring]
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hasymp_norm := tendsto_log_dirichletNormConst_div_n hK
  let U : ℕ → ℝ := fun n ↦
    ((1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) - (1 / 2) * Real.log K) +
      ((2 * (K : ℝ)) / (n : ℝ)) * Real.log K +
      (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) / (n : ℝ) +
      (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * simplexObj β J K lamTilde rHat
  have hU_lim : Tendsto U atTop (𝓝 ((1 / 2) * simplexObj β J K lamTilde rHat)) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) - (1 / 2) * Real.log K)
        atTop (𝓝 0) := by
      simpa using hasymp_norm.sub_const ((1 / 2) * Real.log K)
    have h2 : Tendsto (fun n : ℕ ↦ ((2 * (K : ℝ)) / (n : ℝ)) * Real.log K) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 2 * (K : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop).mul_const (Real.log K)
    have h3 : Tendsto (fun n : ℕ ↦ (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) / (n : ℝ))
        atTop (𝓝 0) :=
      (tendsto_const_nhds (x := 4 * (K : ℝ) * β * (J + J⁻¹ + 2))).div_atTop
        tendsto_natCast_atTop_atTop
    have h4 : Tendsto (fun n : ℕ ↦
        (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * simplexObj β J K lamTilde rHat)
        atTop (𝓝 ((1 / 2) * simplexObj β J K lamTilde rHat)) := by
      have hcoef : Tendsto (fun n : ℕ ↦ (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))))
          atTop (𝓝 (1 / 2)) := by
        have hsub_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (4 * (K : ℝ)) / (2 * (n : ℝ)))
            atTop (𝓝 (1 / 2 - 0)) :=
          tendsto_const_nhds.sub ((tendsto_const_nhds (x := 4 * (K : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
        rw [sub_zero] at hsub_lim
        refine hsub_lim.congr' ?_
        filter_upwards [eventually_ge_atTop (4 * K + 2)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub : ((n - 4 * K : ℕ) : ℝ) = (n : ℝ) - 4 * (K : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
        rw [hsub]
        field_simp [hn_pos.ne']
      exact hcoef.mul_const _
    simpa [U] using ((h1.add h2).add h3).add h4
  have hev_U : ∀ᶠ n : ℕ in atTop,
      U n ≤ (1 / 2) * simplexObj β J K lamTilde rHat + η / 6 :=
    (hU_lim.eventually (Iio_mem_nhds (by linarith [show 0 < η / 6 by positivity]))).mono
      fun _ h ↦ h.le
  have hev_L := eventually_diagFreeEnergy_blockLevel_ge hK hJ hβJ (by positivity : 0 < η / 6)
    hgrid hrHat0
  have hev_c : ∀ᶠ n : ℕ in atTop, (β * |c|) / (2 * (n : ℝ)) ≤ η / 12 := by
    have hlim : Tendsto (fun n : ℕ ↦ (β * |c|) / (2 * (n : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := β * |c|)).div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    exact (hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 12))).mono fun _ h ↦ h.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hev_rigid.and hev_U).and (hev_L.and hev_c))
  refine ⟨max N₀ (4 * K + 2), fun n hn_ge ↦ ?_⟩
  obtain ⟨⟨hrig_n, hU_n⟩, ⟨hL_n, hc_n⟩⟩ := hN₀ n (le_trans (le_max_left _ _) hn_ge)
  have hn_4K : 4 * K + 2 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX : (X n).IsHermitian := hrigid.1 n (by omega)
  have hspikes := hrigid.2.1 n (by omega) hX
  have hdisc := abs_diagFreeEnergy_sub_blockLevel_le hK (by omega : K + 2 ≤ n) hβ hε.le
    hspikes.1 hspikes.2 (fun r ↦ hrig_n (by omega) hX r)
  have hfree_eq : freeEnergy (X n) β / (n : ℝ) =
      (1 / (n : ℝ)) * diagFreeEnergy (sortedEigenvalues hX) β := by
    rw [freeEnergy_eq_diagFreeEnergy_sortedEigenvalues hX β]
    ring
  have hdisc_div : |freeEnergy (X n) β / (n : ℝ) -
      (1 / (n : ℝ)) * diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β| ≤ η / 3 := by
    rw [hfree_eq]
    have h1 : |(1 / (n : ℝ)) * diagFreeEnergy (sortedEigenvalues hX) β -
        (1 / (n : ℝ)) * diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β| =
        (1 / (n : ℝ)) * |diagFreeEnergy (sortedEigenvalues hX) β -
          diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have h2 : (1 / (n : ℝ)) * (((n : ℝ) * β / 2) * (|c| / (n : ℝ) + ε)) =
        (β * |c|) / (2 * (n : ℝ)) + η / 4 := by
      dsimp [ε]
      field_simp [hn_pos.ne', hβ.ne']
      ring
    have h3 := mul_le_mul_of_nonneg_left hdisc (by positivity : 0 ≤ 1 / (n : ℝ))
    linarith
  have hlap_hi := diagFreeEnergy_blockLevel_le hK hn_4K hβ hJ hgrid
  have hlap_hi_U :
      (1 / (n : ℝ)) * diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β ≤ U n := by
    have hsub : ((n - 4 * K : ℕ) : ℝ) = (n : ℝ) - 4 * (K : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have hcoef : -(((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) =
        -(1 / 2 : ℝ) + (2 * (K : ℝ)) / (n : ℝ) := by
      rw [hsub]
      field_simp [hn_pos.ne']
      ring
    dsimp [U]
    linarith [show -(((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * Real.log K =
      (-(1 / 2 : ℝ) + (2 * (K : ℝ)) / (n : ℝ)) * Real.log K by rw [hcoef]]
  have hlap_close :
      |(1 / (n : ℝ)) * diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β -
        (1 / 2) * simplexObj β J K lamTilde rHat| ≤ η / 6 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq]
  calc |freeEnergy (X n) β / (n : ℝ) - freeEnergyLimit β J|
      ≤ |freeEnergy (X n) β / (n : ℝ) -
          (1 / (n : ℝ)) * diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β| +
        |(1 / (n : ℝ)) * diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β -
          (1 / 2) * simplexObj β J K lamTilde rHat| +
        |(1 / 2) * simplexObj β J K lamTilde rHat - freeEnergyLimit β J| := by
          have h1 := abs_sub_le (freeEnergy (X n) β / (n : ℝ))
            ((1 / (n : ℝ)) * diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β)
            (freeEnergyLimit β J)
          have h2 := abs_sub_le
            ((1 / (n : ℝ)) * diagFreeEnergy (blockLevel J lamTilde ∘ spikeBlockMap n K hK) β)
            ((1 / 2) * simplexObj β J K lamTilde rHat)
            (freeEnergyLimit β J)
          linarith
    _ ≤ η / 3 + η / 6 + η / 6 := add_le_add (add_le_add hdisc_div hlap_close) hopt_close
    _ < η := by linarith

/-- **Theorem 1 (`\label{thm:free}`, almost sure random-matrix form, lines 182–188)**:
for any sequence of random interaction matrices `X : ∀ n, Ω → Matrix (Fin n) (Fin n) ℝ`
satisfying `HasTwoSpikeSemicircleRigidity` almost surely under `P` with `1 < J` and
`1 < β * J`, `freeEnergy (X n ω) β / n → freeEnergyLimit β J` almost surely. -/
theorem ae_tendsto_freeEnergy_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ∀ n, Ω → Matrix (Fin n) (Fin n) ℝ} {J c β : ℝ}
    (hJ : 1 < J) (hβJ : 1 < β * J)
    (hae : ∀ᵐ ω ∂P, HasTwoSpikeSemicircleRigidity (fun n ↦ X n ω) J c) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ freeEnergy (X n ω) β / (n : ℝ))
      atTop (𝓝 (freeEnergyLimit β J)) :=
  hae.mono fun _ h ↦ tendsto_freeEnergy_div_of_hasTwoSpikeSemicircleRigidity hJ hβJ h

end FreeEnergyConvergence

end Papers.arxiv_2511_18439
