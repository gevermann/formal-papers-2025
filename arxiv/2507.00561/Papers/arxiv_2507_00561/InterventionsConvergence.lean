module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.InterventionsCore

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Convergence of Approximate Network Interventions (Theorem 3.4)

This module formalizes Theorem 3.4 (`thm:intervention-convergence`) and its Section 6 proof from
Neuman and Tuschmann, *Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`), entirely
under standard Lean axioms without `sorry`:

1. `norm_stepProfile_sampledIntervention_sub_sq_le`: $L^2$ grid-sampling error bound
   (`eq:int-convergence-aux3`) for a bounded blockwise Lipschitz representative `f` of `θBar`.
2. `intervention_suboptimality_le_of_opNorm`: reusable single-network operator-norm suboptimality
   bound (`eq:T_opt`–`eq:T_2-bound`) with an explicit constant independent of `N`, `G`, `θN`, and
   `C_B`.
3. `thm_intervention_convergence`: Theorem 3.4 (`thm:intervention-convergence`), parts (i) and
   (ii), including the explicit convergence rate and convergence to `0`.
4. `witness_thm_intervention_convergence`: concrete non-vacuity witness on
   `ActionSpace boolConstFiltration boolUniformMeasure 1` with nontrivial coupling (`ℓ_U > 0`,
   `ℓ_θ > 0`) and asymmetric ball Lipschitzness `IsJointlyLipschitzUtilityOnBalls 1 2 U 5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open Filter MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace Topology unitInterval

section InterventionConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem abs_sub_gridPoint_le {N : ℕ} [NeZero N] (x : unitInterval) :
    |(gridPoint N (cellFin N x) : ℝ) - (x : ℝ)| ≤ (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set i : Fin N := cellFin N x
  have hidx : cellIdx N x = (i : ℕ) := (coe_cellFin (m := N) x).symm
  have hlow : ((i : ℕ) : ℝ) / (N : ℝ) ≤ (x : ℝ) := by
    simpa [hidx] using cellIdx_div_le N x
  have hhigh : (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / (N : ℝ) := by
    by_cases hlt : (i : ℕ) + 1 < N
    · exact le_of_lt (((cellIdx_eq_iff_of_succ_lt hlt x).mp hidx).2)
    · have heq : (i : ℕ) + 1 = N := by omega
      rw [show ((i : ℕ) + 1 : ℝ) = (N : ℝ) by exact_mod_cast heq, div_self hNpos.ne']
      exact x.2.2
  rw [gridPoint_coe, abs_of_nonneg (sub_nonneg.mpr hhigh)]
  have hdiff : ((i : ℕ) + 1 : ℝ) / (N : ℝ) - ((i : ℕ) : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
    field_simp [hNpos.ne']; ring
  linarith

private theorem cell_le_gridPoint {N : ℕ} [NeZero N] {i : Fin N} {x : unitInterval}
    (hx : cellFin N x = i) : x ≤ gridPoint N i := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hidx : cellIdx N x = (i : ℕ) := by rw [← coe_cellFin, hx]
  rw [← Subtype.coe_le_coe, gridPoint_coe]
  by_cases hlt : (i : ℕ) + 1 < N
  · exact le_of_lt (((cellIdx_eq_iff_of_succ_lt hlt x).mp hidx).2)
  · have heq : (i : ℕ) + 1 = N := by omega
    rw [show ((i : ℕ) + 1 : ℝ) = (N : ℝ) by exact_mod_cast heq, div_self hNpos.ne']
    exact x.2.2

private theorem gridPoint_le_cell_of_lt {N : ℕ} [NeZero N] {i j : Fin N} (hij : i < j)
    {x : unitInterval} (hx : cellFin N x = j) : gridPoint N i ≤ x := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hidx : cellIdx N x = (j : ℕ) := by rw [← coe_cellFin, hx]
  have hlow : ((j : ℕ) : ℝ) / (N : ℝ) ≤ (x : ℝ) := by
    simpa [hidx] using cellIdx_div_le N x
  have hij' : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hij
  rw [← Subtype.coe_le_coe, gridPoint_coe]
  exact (div_le_div_of_nonneg_right hij' hNpos.le).trans hlow

private theorem card_bad_cells_with_gridPoint_le {K N : ℕ} [NeZero N]
    {P : Fin (K + 1) → Set unitInterval} (hP : IsIntervalPartition K P)
    [DecidablePred fun i : Fin N ↦
      ¬ ∃ k, uniformPartitionCell N i ⊆ P k ∧ gridPoint N i ∈ P k] :
    (Finset.univ.filter fun i : Fin N ↦
      ¬ ∃ k, uniformPartitionCell N i ⊆ P k ∧ gridPoint N i ∈ P k).card ≤ K := by
  classical
  rcases (isIntervalPartition_iff K P).mp hP with ⟨hPord, hPdisj, hPuniv⟩
  set B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦
    ¬ ∃ k, uniformPartitionCell N i ⊆ P k ∧ gridPoint N i ∈ P k
  by_cases hB : B.Nonempty
  · have hmem_part : ∀ x : unitInterval, ∃ k : Fin (K + 1), x ∈ P k := fun x ↦ by
      have hx : x ∈ ⋃ k, P k := by rw [hPuniv]; trivial
      exact Set.mem_iUnion.mp hx
    let idx : unitInterval → Fin (K + 1) := fun x ↦ (hmem_part x).choose
    have hidx_mem : ∀ x : unitInterval, x ∈ P (idx x) := fun x ↦ (hmem_part x).choose_spec
    have hidx_eq : ∀ {x : unitInterval} {k : Fin (K + 1)}, x ∈ P k → idx x = k := by
      intro x k hxk
      by_contra hne
      exact Set.disjoint_left.mp (hPdisj hne) (hidx_mem x) hxk
    have hbad : ∀ i ∈ B, ∃ u : unitInterval,
        cellFin N u = i ∧ u ≤ gridPoint N i ∧ idx u ≠ idx (gridPoint N i) := by
      intro i hi
      have hnot : ¬ ∃ k, uniformPartitionCell N i ⊆ P k ∧ gridPoint N i ∈ P k :=
        (Finset.mem_filter.mp hi).2
      have hnot_sub : ¬ uniformPartitionCell N i ⊆ P (idx (gridPoint N i)) :=
        fun hsub ↦ hnot ⟨idx (gridPoint N i), hsub, hidx_mem (gridPoint N i)⟩
      rw [Set.not_subset] at hnot_sub
      obtain ⟨u, hu_mem, hu_not⟩ := hnot_sub
      have hcu : cellFin N u = i := hu_mem
      refine ⟨u, hcu, cell_le_gridPoint hcu, fun heq ↦ hu_not (heq ▸ hidx_mem u)⟩
    let u : Fin N → unitInterval := fun i ↦ if hi : i ∈ B then (hbad i hi).choose else 0
    have hu_cell : ∀ {i}, i ∈ B → cellFin N (u i) = i := fun {i} hi ↦ by
      simp only [u, hi, ↓reduceDIte]; exact (hbad i hi).choose_spec.1
    have hu_le : ∀ {i}, i ∈ B → u i ≤ gridPoint N i := fun {i} hi ↦ by
      simp only [u, hi, ↓reduceDIte]; exact (hbad i hi).choose_spec.2.1
    have hu_ne : ∀ {i}, i ∈ B → idx (u i) ≠ idx (gridPoint N i) := fun {i} hi ↦ by
      simp only [u, hi, ↓reduceDIte]; exact (hbad i hi).choose_spec.2.2
    let imax : Fin N := B.max' hB
    have himax_mem : imax ∈ B := Finset.max'_mem B hB
    let f : Fin N → Fin (K + 1) := fun i ↦ idx (u i)
    have hfinj : Set.InjOn f (B : Set (Fin N)) := by
      intro i hi j hj hfeq
      by_contra hne
      have hlt_contra : ∀ {p q : Fin N}, p ∈ B → q ∈ B → p < q → idx (u p) ≠ idx (u q) := by
        intro p q hp hq hpq heq
        have hle1 : u p ≤ gridPoint N p := hu_le hp
        have hle2 : gridPoint N p ≤ u q := gridPoint_le_cell_of_lt hpq (hu_cell hq)
        have hgp_mem : gridPoint N p ∈ P (idx (u p)) :=
          (hPord (idx (u p))).out (hidx_mem (u p)) (heq ▸ hidx_mem (u q)) ⟨hle1, hle2⟩
        exact hu_ne hp (hidx_eq hgp_mem).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_contra hi hj hlt hfeq
      · exact hlt_contra hj hi hgt hfeq.symm
    have hsub : B.image f ⊆ Finset.univ.erase (idx (gridPoint N imax)) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      by_cases him : i = imax
      · simpa [f, him] using hu_ne himax_mem
      · have hilt : i < imax := lt_of_le_of_ne (Finset.le_max' B i hi) him
        intro heq
        have hle1 : u i ≤ gridPoint N i := hu_le hi
        have hle2 : gridPoint N i ≤ gridPoint N imax :=
          (gridPoint_le_cell_of_lt hilt (hu_cell himax_mem)).trans (hu_le himax_mem)
        have hgp_mem : gridPoint N i ∈ P (idx (u i)) := by
          have himax_mem' : gridPoint N imax ∈ P (idx (u i)) := by
            have heq' : idx (u i) = idx (gridPoint N imax) := heq
            rw [heq']
            exact hidx_mem (gridPoint N imax)
          exact (hPord (idx (u i))).out (hidx_mem (u i)) himax_mem' ⟨hle1, hle2⟩
        exact hu_ne hi (hidx_eq hgp_mem).symm
    calc B.card = (B.image f).card := (Finset.card_image_of_injOn hfinj).symm
      _ ≤ (Finset.univ.erase (idx (gridPoint N imax))).card := Finset.card_le_card hsub
      _ = K := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]
    exact Nat.zero_le K

/-- Grid-sampling $L^2$ error bound (`eq:int-convergence-aux3`) for a bounded blockwise Lipschitz
profile `f` representing `θBar ∈ L^2([0, 1]; H)`. -/
theorem norm_stepProfile_sampledIntervention_sub_sq_le {N K_θ : ℕ} [NeZero N]
    {L_θ θMax : ℝ} {θBar : Lp H 2 (volume : Measure unitInterval)} {f : unitInterval → H}
    (hf_ae : (θBar : unitInterval → H) =ᵐ[volume] f)
    (hf_bdd : ∀ x, f x ∈ boundedActionBall θMax)
    (hf_lip : IsBlockwiseLipschitzProfile L_θ K_θ f) :
    ‖stepProfile (sampledIntervention N f) - θBar‖ ^ 2 ≤
      L_θ ^ 2 / (N : ℝ) ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2 / (N : ℝ) := by
  classical
  have hL : 0 ≤ L_θ := hf_lip.nonneg_L
  rcases (isBlockwiseLipschitzProfile_iff L_θ K_θ f).mp hf_lip with ⟨P, hP, hPlip⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦
    ¬ ∃ k, uniformPartitionCell N i ⊆ P k ∧ gridPoint N i ∈ P k
  have hBcard : (B.card : ℝ) ≤ K_θ := by
    exact_mod_cast card_bad_cells_with_gridPoint_le (N := N) hP
  let g : unitInterval → ℝ := fun x ↦
    (L_θ / (N : ℝ)) ^ 2 +
      ∑ i ∈ B, (uniformPartitionCell N i).indicator (fun _ ↦ 4 * θMax ^ 2) x
  have hsum_int_of : ∀ s : Finset (Fin N), Integrable (fun x : unitInterval ↦
      ∑ i ∈ s, (uniformPartitionCell N i).indicator (fun _ ↦ 4 * θMax ^ 2) x) volume := by
    intro s
    refine Finset.induction_on s (by simp) ?_
    intro i t hit iht
    simp_rw [Finset.sum_insert hit]
    exact ((integrable_const (4 * θMax ^ 2)).indicator
      (measurableSet_uniformPartitionCell N i)).add iht
  have hsum_int := hsum_int_of B
  have hg_int : Integrable g volume := (integrable_const _).add hsum_int
  set diff : Lp H 2 (volume : Measure unitInterval) := stepProfile (sampledIntervention N f) - θBar
  have hsq_eq : ‖diff‖ ^ 2 = ∫ x : unitInterval, ‖diff x‖ ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (diff x))
  have hsq_int : Integrable (fun x : unitInterval ↦ ‖diff x‖ ^ 2) volume :=
    ((Lp.memLp diff).norm.integrable_mul (Lp.memLp diff).norm).congr
      (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  change ‖diff‖ ^ 2 ≤ _
  rw [hsq_eq]
  calc ∫ x : unitInterval, ‖diff x‖ ^ 2 ∂volume
      ≤ ∫ x : unitInterval, g x ∂volume := by
        refine integral_mono_ae hsq_int hg_int ?_
        filter_upwards [Lp.coeFn_sub (stepProfile (sampledIntervention N f)) θBar,
          coeFn_stepProfile (sampledIntervention N f), hf_ae] with x hsub hstep hfx
        change ‖(stepProfile (sampledIntervention N f) - θBar) x‖ ^ 2 ≤ g x
        rw [hsub, Pi.sub_apply, hstep, hfx, sampledIntervention_apply]
        set i : Fin N := cellFin N x
        dsimp only [g]
        by_cases hi : i ∈ B
        · have hsum_ge : 4 * θMax ^ 2 ≤
              ∑ j ∈ B, (uniformPartitionCell N j).indicator (fun _ ↦ 4 * θMax ^ 2) x := by
            have hx_mem : x ∈ uniformPartitionCell N i := by
              rw [uniformPartitionCell_def]; exact Set.mem_singleton _
            calc 4 * θMax ^ 2 = (uniformPartitionCell N i).indicator (fun _ ↦ 4 * θMax ^ 2) x :=
                  (Set.indicator_of_mem hx_mem (fun _ ↦ 4 * θMax ^ 2)).symm
              _ ≤ ∑ j ∈ B, (uniformPartitionCell N j).indicator (fun _ ↦ 4 * θMax ^ 2) x :=
                  Finset.single_le_sum (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
                    hi
          have hnorm_le : ‖f (gridPoint N i) - f x‖ ≤ 2 * θMax := by
            have h1 := mem_boundedActionBall_iff.mp (hf_bdd (gridPoint N i))
            have h2 := mem_boundedActionBall_iff.mp (hf_bdd x)
            calc ‖f (gridPoint N i) - f x‖ ≤ ‖f (gridPoint N i)‖ + ‖f x‖ := norm_sub_le _ _
              _ ≤ 2 * θMax := by linarith
          have hsq : ‖f (gridPoint N i) - f x‖ ^ 2 ≤ 4 * θMax ^ 2 := by
            nlinarith [norm_nonneg (f (gridPoint N i) - f x)]
          linarith [sq_nonneg (L_θ / (N : ℝ))]
        · have hex : ∃ k, uniformPartitionCell N i ⊆ P k ∧ gridPoint N i ∈ P k := by
            by_contra hno
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hno⟩)
          obtain ⟨k, hsub_k, hgp_k⟩ := hex
          have hx_k : x ∈ P k :=
            hsub_k (by rw [uniformPartitionCell_def]; exact Set.mem_singleton _)
          have hlip_x : ‖f (gridPoint N i) - f x‖ ≤ L_θ / (N : ℝ) := by
            calc ‖f (gridPoint N i) - f x‖
                ≤ L_θ * |(gridPoint N i : ℝ) - (x : ℝ)| := hPlip k _ hgp_k _ hx_k
              _ ≤ L_θ * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (abs_sub_gridPoint_le x) hL
              _ = L_θ / (N : ℝ) := by rw [div_eq_mul_inv]
          have hsq : ‖f (gridPoint N i) - f x‖ ^ 2 ≤ (L_θ / (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlip_x 2
          have hsum_nn : 0 ≤
              ∑ j ∈ B, (uniformPartitionCell N j).indicator (fun _ ↦ 4 * θMax ^ 2) x :=
            Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
          linarith
    _ = (L_θ / (N : ℝ)) ^ 2 + (B.card : ℝ) * ((N : ℝ)⁻¹ * (4 * θMax ^ 2)) := by
        dsimp only [g]
        rw [integral_add (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul]
        congr 1
        have hterm : ∀ i : Fin N,
            ∫ x : unitInterval, (uniformPartitionCell N i).indicator (fun _ ↦ 4 * θMax ^ 2) x
              ∂volume = (N : ℝ)⁻¹ * (4 * θMax ^ 2) := fun i ↦ by
          rw [integral_indicator_const _ (measurableSet_uniformPartitionCell N i),
            Measure.real, volume_uniformPartitionCell, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, smul_eq_mul]
        have hind : ∀ s : Finset (Fin N),
            ∫ x : unitInterval,
              (∑ i ∈ s, (uniformPartitionCell N i).indicator (fun _ ↦ 4 * θMax ^ 2) x) ∂volume =
              (s.card : ℝ) * ((N : ℝ)⁻¹ * (4 * θMax ^ 2)) := by
          intro s
          refine Finset.induction_on s (by simp) ?_
          intro i s' his ih
          simp_rw [Finset.sum_insert his]
          rw [integral_add ((integrable_const _).indicator (measurableSet_uniformPartitionCell N i))
            (hsum_int_of s'), hterm i, ih, Finset.card_insert_of_notMem his,
            Nat.cast_add, Nat.cast_one]
          ring
        exact hind B
    _ ≤ L_θ ^ 2 / (N : ℝ) ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2 / (N : ℝ) := by
        rw [div_pow]
        have hmul : (B.card : ℝ) * ((N : ℝ)⁻¹ * (4 * θMax ^ 2)) ≤
            (K_θ : ℝ) * ((N : ℝ)⁻¹ * (4 * θMax ^ 2)) :=
          mul_le_mul_of_nonneg_right hBcard (by positivity)
        have hrew : (K_θ : ℝ) * ((N : ℝ)⁻¹ * (4 * θMax ^ 2)) =
            4 * (K_θ : ℝ) * θMax ^ 2 / (N : ℝ) := by
          field_simp [hNpos.ne']
        linarith

private theorem welfare_diff_le_of_opNorm [CompleteSpace H]
    {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M L_U : ℝ}
    (hSconv : Convex ℝ S₀) (hU : AssumptionU U α_U ℓ_U ℓ_θ)
    (hAx : AssumptionAx (fun _ ↦ S₀) M) (hM : 0 ≤ M)
    (hLip : IsJointlyLipschitzUtilityOn M U L_U)
    {W W' : GraphonSpace}
    (hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U)
    {θ θ' θHat₁ θHat₂ a₁ a₂ : Lp H 2 (volume : Measure unitInterval)}
    (ha₁ : IsGraphonNashEquilibrium (fun _ ↦ S₀) U (θ' + θHat₁) W'.toSymmKernel a₁)
    (ha₂ : IsGraphonNashEquilibrium (fun _ ↦ S₀) U (θ + θHat₂) W.toSymmKernel a₂) :
    let d := α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel
    let C₀ := max (ℓ_U * M / d) (ℓ_θ / d)
    let C₁ := M + graphonLargestEigenvalue W.toSymmKernel * C₀
    |graphonWelfare U W'.toSymmKernel (θ' + θHat₁) a₁ -
        graphonWelfare U W.toSymmKernel (θ + θHat₂) a₂| ≤
      L_U * (C₀ + C₁ + 1) *
        (‖kernelIntegralCLM (W.toSymmKernel - W'.toSymmKernel)‖ +
          ‖θ - θ'‖ + ‖θHat₁ - θHat₂‖) := by
  intro d C₀ C₁
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓU, hℓθ, _⟩
  have hLU : 0 ≤ L_U := ((isJointlyLipschitzUtilityOn_iff M U L_U).mp hLip).1
  have hAx' := (assumptionAx_iff (fun _ ↦ S₀) M).mp hAx
  have hd : 0 < d := sub_pos.mpr hcontr
  have hlam_nn : 0 ≤ graphonLargestEigenvalue W.toSymmKernel := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
    exact norm_nonneg _
  have hC₀_nn : 0 ≤ C₀ := le_trans (div_nonneg (mul_nonneg hℓU hM) hd.le) (le_max_left _ _)
  have ha₁_ball : ∀ᵐ x ∂(volume : Measure unitInterval), a₁ x ∈ boundedActionBall M := by
    filter_upwards [((isGraphonNashEquilibrium_iff _ _ _ _ _).mp ha₁).1] with x hx
    exact hAx' x hx
  have ha₂_ball : ∀ᵐ x ∂(volume : Measure unitInterval), a₂ x ∈ boundedActionBall M := by
    filter_upwards [((isGraphonNashEquilibrium_iff _ _ _ _ _).mp ha₂).1] with x hx
    exact hAx' x hx
  have hz₁_ball : ∀ᵐ x ∂(volume : Measure unitInterval),
      kernelVectorL2CLM H W'.toSymmKernel a₁ x ∈ boundedActionBall M := by
    simpa only [graphonActionOp_def] using ae_mem_boundedActionBall_graphonActionOp W' ha₁_ball
  have hz₂_ball : ∀ᵐ x ∂(volume : Measure unitInterval),
      kernelVectorL2CLM H W.toSymmKernel a₂ x ∈ boundedActionBall M := by
    simpa only [graphonActionOp_def] using ae_mem_boundedActionBall_graphonActionOp W ha₂_ball
  have ha₁_norm : ‖a₁‖ ≤ M := by
    have hle : eLpNorm (a₁ : unitInterval → H) 2 (volume : Measure unitInterval) ≤
        eLpNorm (fun _ : unitInterval ↦ M) 2 (volume : Measure unitInterval) := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable a₁) ?_
      filter_upwards [ha₁_ball] with x hx
      rw [Real.norm_of_nonneg hM]; exact mem_boundedActionBall_iff.mp hx
    have hconst : eLpNorm (fun _ : unitInterval ↦ M) 2 (volume : Measure unitInterval) =
        ENNReal.ofReal M := by
      rw [eLpNorm_const M two_ne_zero (IsProbabilityMeasure.ne_zero _)]
      simp [Real.eNorm_eq_ofReal hM]
    rw [Lp.norm_def]
    calc (eLpNorm a₁ 2 (volume : Measure unitInterval)).toReal
        ≤ (ENNReal.ofReal M).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hconst ▸ hle)
      _ = M := ENNReal.toReal_ofReal hM
  set ΔW : ℝ := ‖kernelIntegralCLM (W.toSymmKernel - W'.toSymmKernel)‖
  set Δθ : ℝ := ‖θ - θ'‖
  set Δh : ℝ := ‖θHat₁ - θHat₂‖
  have hθ_diff : ‖(θ + θHat₂) - (θ' + θHat₁)‖ ≤ Δθ + Δh := by
    have hrew : (θ + θHat₂) - (θ' + θHat₁) = (θ - θ') - (θHat₁ - θHat₂) := by abel
    rw [hrew]
    exact norm_sub_le (θ - θ') (θHat₁ - θHat₂)
  have ha_diff : ‖a₁ - a₂‖ ≤ C₀ * (ΔW + Δθ + Δh) := by
    have hpc := prop_continuity (fun _ ↦ hSconv) hU hAx hcontr ha₂ ha₁
    rw [norm_sub_rev a₁ a₂]
    have h1 : ℓ_U * M / d ≤ C₀ := le_max_left _ _
    have h2 : ℓ_θ / d ≤ C₀ := le_max_right _ _
    calc ‖a₂ - a₁‖
        ≤ d⁻¹ * (ℓ_U * M * ΔW + ℓ_θ * ‖(θ + θHat₂) - (θ' + θHat₁)‖) := hpc
      _ = (ℓ_U * M / d) * ΔW + (ℓ_θ / d) * ‖(θ + θHat₂) - (θ' + θHat₁)‖ := by
          field_simp [hd.ne']
      _ ≤ C₀ * ΔW + C₀ * (Δθ + Δh) := by gcongr
      _ = C₀ * (ΔW + Δθ + Δh) := by ring
  have hz_diff : ‖kernelVectorL2CLM H W'.toSymmKernel a₁ -
      kernelVectorL2CLM H W.toSymmKernel a₂‖ ≤ C₁ * (ΔW + Δθ + Δh) := by
    have hrew : kernelVectorL2CLM H W'.toSymmKernel a₁ - kernelVectorL2CLM H W.toSymmKernel a₂ =
        kernelVectorL2CLM H W.toSymmKernel (a₁ - a₂) -
          kernelVectorL2CLM H (W.toSymmKernel - W'.toSymmKernel) a₁ := by
      rw [map_sub, kernelVectorL2CLM_sub, FunLike.coe_sub, Pi.sub_apply]; abel
    rw [hrew]
    calc ‖kernelVectorL2CLM H W.toSymmKernel (a₁ - a₂) -
            kernelVectorL2CLM H (W.toSymmKernel - W'.toSymmKernel) a₁‖
        ≤ ‖kernelVectorL2CLM H W.toSymmKernel (a₁ - a₂)‖ +
            ‖kernelVectorL2CLM H (W.toSymmKernel - W'.toSymmKernel) a₁‖ := norm_sub_le _ _
      _ ≤ ‖kernelIntegralCLM W.toSymmKernel‖ * ‖a₁ - a₂‖ + ΔW * ‖a₁‖ :=
            add_le_add (norm_kernelVectorL2CLM_apply_le _ _)
              (norm_kernelVectorL2CLM_apply_le _ _)
      _ = graphonLargestEigenvalue W.toSymmKernel * ‖a₁ - a₂‖ + ΔW * ‖a₁‖ := by
          rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
      _ ≤ graphonLargestEigenvalue W.toSymmKernel * (C₀ * (ΔW + Δθ + Δh)) + ΔW * M := by gcongr
      _ ≤ graphonLargestEigenvalue W.toSymmKernel * (C₀ * (ΔW + Δθ + Δh)) +
            (ΔW + Δθ + Δh) * M := by
          gcongr; linarith [norm_nonneg (θ - θ'), norm_nonneg (θHat₁ - θHat₂)]
      _ = C₁ * (ΔW + Δθ + Δh) := by dsimp only [C₁]; ring
  have hlip_int := lemma_U_lipschitz_on hM hLip ha₁_ball ha₂_ball hz₁_ball hz₂_ball
    (θ' + θHat₁) (θ + θHat₂)
  rw [graphonWelfare_def, graphonWelfare_def]
  have hsqrt_le : Real.sqrt (‖a₁ - a₂‖ ^ 2 +
      ‖kernelVectorL2CLM H W'.toSymmKernel a₁ - kernelVectorL2CLM H W.toSymmKernel a₂‖ ^ 2 +
      ‖(θ' + θHat₁) - (θ + θHat₂)‖ ^ 2) ≤
      ‖a₁ - a₂‖ +
      ‖kernelVectorL2CLM H W'.toSymmKernel a₁ - kernelVectorL2CLM H W.toSymmKernel a₂‖ +
      ‖(θ' + θHat₁) - (θ + θHat₂)‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (a₁ - a₂),
      norm_nonneg (kernelVectorL2CLM H W'.toSymmKernel a₁ - kernelVectorL2CLM H W.toSymmKernel a₂),
      norm_nonneg ((θ' + θHat₁) - (θ + θHat₂))]
  have hθ_diff' : ‖(θ' + θHat₁) - (θ + θHat₂)‖ ≤ Δθ + Δh := by
    rw [norm_sub_rev]; exact hθ_diff
  calc |∫ x : unitInterval, U (a₁ x) (kernelVectorL2CLM H W'.toSymmKernel a₁ x)
          ((θ' + θHat₁) x) ∂volume -
        ∫ x : unitInterval, U (a₂ x) (kernelVectorL2CLM H W.toSymmKernel a₂ x)
          ((θ + θHat₂) x) ∂volume|
      ≤ L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 +
          ‖kernelVectorL2CLM H W'.toSymmKernel a₁ - kernelVectorL2CLM H W.toSymmKernel a₂‖ ^ 2 +
          ‖(θ' + θHat₁) - (θ + θHat₂)‖ ^ 2) := hlip_int
    _ ≤ L_U * (‖a₁ - a₂‖ +
          ‖kernelVectorL2CLM H W'.toSymmKernel a₁ - kernelVectorL2CLM H W.toSymmKernel a₂‖ +
          ‖(θ' + θHat₁) - (θ + θHat₂)‖) := mul_le_mul_of_nonneg_left hsqrt_le hLU
    _ ≤ L_U * (C₀ * (ΔW + Δθ + Δh) + C₁ * (ΔW + Δθ + Δh) + (ΔW + Δθ + Δh)) := by
        refine mul_le_mul_of_nonneg_left ?_ hLU
        linarith [norm_nonneg (kernelIntegralCLM (W.toSymmKernel - W'.toSymmKernel))]
    _ = L_U * (C₀ + C₁ + 1) * (ΔW + Δθ + Δh) := by ring

/-- Reusable single-network operator-norm suboptimality bound (`eq:T_opt`–`eq:T_2-bound`):
for any single `N ≥ 1`, any `[0, 1]`-valued symmetric matrix `G`, and any `θN : Fin N → H`,
the welfare suboptimality of `approxNetworkIntervention N θBar f` is bounded by an explicit
constant (independent of `N`, `G`, `θN`, and `C_B`) times the sum of the kernel operator-norm
error, the heterogeneity $L^2$ error, and the grid-sampling error of `θBar`. -/
theorem intervention_suboptimality_le_of_opNorm [CompleteSpace H]
    {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M L_U C_B : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M) (hLip : IsJointlyLipschitzUtilityOn M U L_U)
    (W : GraphonSpace) (θ : Lp H 2 (volume : Measure unitInterval))
    (hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U)
    (θBar : Lp H 2 (volume : Measure unitInterval))
    (hopt : IsOptimalGraphonIntervention (fun _ ↦ S₀) U θ W.toSymmKernel C_B θBar)
    (f : unitInterval → H)
    {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG_symm : G.IsSymm)
    (hG_01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) (θN : Fin N → H)
    (aBarN : Fin N → H)
    (haBarN : IsNetworkNashEquilibrium (fun _ ↦ S₀) U
      (θN + approxNetworkIntervention N θBar f) G aBarN) :
    let d := α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel
    let C₀ := max (ℓ_U * M / d) (ℓ_θ / d)
    let C₁ := M + graphonLargestEigenvalue W.toSymmKernel * C₀
    let C_int := 2 * L_U * (C₀ + C₁ + 1)
    0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U θN G C_B -
          networkWelfare U G (θN + approxNetworkIntervention N θBar f) aBarN ∧
      optimalNetworkWelfare (fun _ ↦ S₀) U θN G C_B -
          networkWelfare U G (θN + approxNetworkIntervention N θBar f) aBarN ≤
        C_int * (‖kernelIntegralCLM (W.toSymmKernel -
            (stepGraphon G hG_symm hG_01).toSymmKernel)‖ +
          ‖θ - stepProfile θN‖ + ‖stepProfile (sampledIntervention N f) - θBar‖) := by
  intro d C₀ C₁ C_int
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hAx' := (assumptionAx_iff (fun _ ↦ S₀) M).mp hAx
  have hM : 0 ≤ M := by
    obtain ⟨v, hv⟩ := hS0.1
    exact (norm_nonneg v).trans (mem_boundedActionBall_iff.mp (hAx' 0 hv))
  have hLU : 0 ≤ L_U := ((isJointlyLipschitzUtilityOn_iff M U L_U).mp hLip).1
  have hC₀_nn : 0 ≤ C₀ := le_trans (div_nonneg (mul_nonneg ((assumptionU_iff _ _ _ _).mp hU).2.1 hM)
    (sub_pos.mpr hcontr).le) (le_max_left _ _)
  have hlam_nn : 0 ≤ graphonLargestEigenvalue W.toSymmKernel := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
    exact norm_nonneg _
  have hC₁_nn : 0 ≤ C₁ := add_nonneg hM (mul_nonneg hlam_nn hC₀_nn)
  set WG : GraphonSpace := stepGraphon G hG_symm hG_01
  set θBarW : Fin N → H := approxNetworkIntervention N θBar f
  have hWG_kern : WG.toSymmKernel = stepKernel G hG_symm := by
    dsimp only [WG]
    rw [stepGraphon_def, toSymmKernel_graphonOfSymmMatrix, stepKernel_def]
  have hopt' := (isOptimalGraphonIntervention_iff _ _ _ _ _ _).mp hopt
  rcases hopt' with ⟨hθBar_bud, aBar, haBar, hθBar_max⟩
  have hθBarW_bud : (N : ℝ)⁻¹ * ∑ i, ‖θBarW i‖ ^ 2 ≤ C_B := by
    rw [← norm_stepProfile_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_stepProfile_approxNetworkIntervention_le N θBar f) 2).trans hθBar_bud
  set ΔW : ℝ := ‖kernelIntegralCLM (W.toSymmKernel - WG.toSymmKernel)‖
  set Δθ : ℝ := ‖θ - stepProfile θN‖
  set Δs : ℝ := ‖stepProfile (sampledIntervention N f) - θBar‖
  have hstep_sub : ‖stepProfile θBarW - θBar‖ ≤ 2 * Δs :=
    norm_stepProfile_approxNetworkIntervention_sub_le N θBar f
  have haBarN_g : IsGraphonNashEquilibrium (fun _ ↦ S₀) U (stepProfile θN + stepProfile θBarW)
      WG.toSymmKernel (stepProfile aBarN) := by
    rw [← stepProfile_add, hWG_kern]
    exact (prop_correspondence (fun _ ↦ S₀) U (θN + θBarW) G hG_symm aBarN).mp haBarN
  have hT1 : |networkWelfare U G (θN + θBarW) aBarN - graphonWelfare U W.toSymmKernel (θ +
    θBar) aBar| ≤
      L_U * (C₀ + C₁ + 1) * (ΔW + Δθ + 2 * Δs) := by
    have hweq : networkWelfare U G (θN + θBarW) aBarN =
        graphonWelfare U WG.toSymmKernel (stepProfile θN +
          stepProfile θBarW) (stepProfile aBarN) := by
      rw [← stepProfile_add, hWG_kern, stepKernel_def, graphonWelfare_stepProfile]
    rw [hweq]
    have hw := welfare_diff_le_of_opNorm hS0.2.1 hU hAx hM hLip hcontr haBarN_g haBar
    exact hw.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hfeas_bound : ∀ (θHatN aHatN : Fin N → H),
      (N : ℝ)⁻¹ * ∑ i, ‖θHatN i‖ ^ 2 ≤ C_B →
      IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN + θHatN) G aHatN →
      networkWelfare U G (θN + θHatN) aHatN ≤
        networkWelfare U G (θN + θBarW) aBarN + C_int * (ΔW + Δθ + Δs) := by
    intro θHatN aHatN hbud haHatN
    have hθHat_bud : ‖stepProfile θHatN‖ ^ 2 ≤ C_B := by
      rw [norm_stepProfile_sq]; exact hbud
    obtain ⟨aHatG, haHatG, _⟩ :=
      (thm_ne_homogeneous hS0.1 hS0.2.2 hS0.2.1 hU (θ + stepProfile θHatN)).1 W hcontr
    have haHatN_g : IsGraphonNashEquilibrium (fun _ ↦ S₀) U
        (stepProfile θN + stepProfile θHatN) WG.toSymmKernel (stepProfile aHatN) := by
      rw [← stepProfile_add, hWG_kern]
      exact (prop_correspondence (fun _ ↦ S₀) U (θN + θHatN) G hG_symm aHatN).mp haHatN
    have hT2 : |networkWelfare U G (θN + θHatN) aHatN -
        graphonWelfare U W.toSymmKernel (θ + stepProfile θHatN) aHatG| ≤
        L_U * (C₀ + C₁ + 1) * (ΔW + Δθ) := by
      have hweq : networkWelfare U G (θN + θHatN) aHatN =
          graphonWelfare U WG.toSymmKernel (stepProfile θN + stepProfile θHatN)
            (stepProfile aHatN) := by
        rw [← stepProfile_add, hWG_kern, stepKernel_def, graphonWelfare_stepProfile]
      rw [hweq]
      have hw := welfare_diff_le_of_opNorm hS0.2.1 hU hAx hM hLip hcontr haHatN_g haHatG
      rwa [sub_self, norm_zero, add_zero] at hw
    have hopt_le : graphonWelfare U W.toSymmKernel (θ + stepProfile θHatN) aHatG ≤
        graphonWelfare U W.toSymmKernel (θ + θBar) aBar :=
      hθBar_max (stepProfile θHatN) hθHat_bud aHatG haHatG
    have h1 := (abs_le.mp hT1).1
    have h2 := (abs_le.mp hT2).2
    dsimp only [C_int]
    linarith
  set Sset : Set ℝ := {v : ℝ | ∃ (θHat aHat : Fin N → H),
    (N : ℝ)⁻¹ * ∑ i, ‖θHat i‖ ^ 2 ≤ C_B ∧
    IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN + θHat) G aHat ∧
    v = networkWelfare U G (θN + θHat) aHat}
  have hS_mem : networkWelfare U G (θN + θBarW) aBarN ∈ Sset :=
    ⟨θBarW, aBarN, hθBarW_bud, haBarN, rfl⟩
  have hS_bdd : BddAbove Sset :=
    ⟨networkWelfare U G (θN + θBarW) aBarN + C_int * (ΔW + Δθ + Δs), by
      rintro v ⟨θHatN, aHatN, hbud, haHatN, rfl⟩
      exact hfeas_bound θHatN aHatN hbud haHatN⟩
  rw [optimalNetworkWelfare_def]
  have hge : networkWelfare U G (θN + θBarW) aBarN ≤ sSup Sset := le_csSup hS_bdd hS_mem
  have hle : sSup Sset ≤ networkWelfare U G (θN + θBarW) aBarN + C_int * (ΔW + Δθ + Δs) := by
    refine csSup_le ⟨_, hS_mem⟩ ?_
    rintro v ⟨θHatN, aHatN, hbud, haHatN, rfl⟩
    exact hfeas_bound θHatN aHatN hbud haHatN
  exact ⟨sub_nonneg.mpr hge, by linarith⟩

/-- **Theorem 3.4 (`thm:intervention-convergence`)**: convergence and explicit suboptimality rate
for approximate finite-network interventions constructed from an optimal bounded blockwise
Lipschitz graphon intervention `θBar`, under `IsJointlyLipschitzUtilityOn M U L_U` (which is
jointly satisfiable with `AssumptionU` on nontrivial Hilbert spaces). -/
theorem thm_intervention_convergence [CompleteSpace H]
    {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M L_U C_B L_θ θMax : ℝ} {K_θ : ℕ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M) (hLip : IsJointlyLipschitzUtilityOn M U L_U)
    (W : GraphonSpace) (θ : Lp H 2 (volume : Measure unitInterval))
    (hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U)
    (θBar : Lp H 2 (volume : Measure unitInterval))
    (hopt : IsOptimalGraphonIntervention (fun _ ↦ S₀) U θ W.toSymmKernel C_B θBar)
    (f : unitInterval → H) (hf_ae : (θBar : unitInterval → H) =ᵐ[volume] f)
    (hf_bdd : ∀ x, f x ∈ boundedActionBall θMax)
    (hf_lip : IsBlockwiseLipschitzProfile L_θ K_θ f)
    (G : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    (hG_symm : ∀ N, (G N).IsSymm) (hG_01 : ∀ N i j, G N i j ∈ Set.Icc (0 : ℝ) 1)
    (θN : (N : ℕ) → Fin N → H)
    (hG_conv : Tendsto (fun N : ℕ ↦ graphonCutNorm (W.toSymmKernel -
        (stepGraphon (G (N + 1)) (hG_symm (N + 1)) (hG_01 (N + 1))).toSymmKernel)) atTop (𝓝 0))
    (hθ_conv : Tendsto (fun N : ℕ ↦ ‖θ - stepProfile (θN (N + 1))‖) atTop (𝓝 0)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      (∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ θHatN : Fin N → H,
        ∃! aBarN : Fin N → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N + θHatN) (G N) aBarN) ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ aBarN : Fin N → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U
            (θN N + approxNetworkIntervention N θBar f) (G N) aBarN →
          0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U (θN N) (G N) C_B -
                networkWelfare U (G N) (θN N + approxNetworkIntervention N θBar f) aBarN ∧
          optimalNetworkWelfare (fun _ ↦ S₀) U (θN N) (G N) C_B -
              networkWelfare U (G N) (θN N + approxNetworkIntervention N θBar f) aBarN ≤
            C * max (max (Real.sqrt (graphonCutNorm (W.toSymmKernel -
                (stepGraphon (G N) (hG_symm N) (hG_01 N)).toSymmKernel)))
              ‖θ - stepProfile (θN N)‖) ((N : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
        (∀ aBarSeq : (N : ℕ) → Fin (N + 1) → H,
          (∀ᶠ N in atTop,
            IsNetworkNashEquilibrium (fun _ ↦ S₀) U
              (θN (N + 1) + approxNetworkIntervention (N + 1) θBar f) (G (N + 1)) (aBarSeq N)) →
          Tendsto (fun N : ℕ ↦
            optimalNetworkWelfare (fun _ ↦ S₀) U (θN (N + 1)) (G (N + 1)) C_B -
              networkWelfare U (G (N + 1))
                (θN (N + 1) + approxNetworkIntervention (N + 1) θBar f) (aBarSeq N))
            atTop (𝓝 0)) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓU, _, _⟩
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hAx' := (assumptionAx_iff (fun _ ↦ S₀) M).mp hAx
  have hM : 0 ≤ M := by
    obtain ⟨v, hv⟩ := hS0.1
    exact (norm_nonneg v).trans (mem_boundedActionBall_iff.mp (hAx' 0 hv))
  let Wn : ℕ → GraphonSpace := fun k ↦ stepGraphon (G (k + 1)) (hG_symm (k + 1)) (hG_01 (k + 1))
  have hlam_tend : Tendsto (fun k : ℕ ↦ graphonLargestEigenvalue (Wn k).toSymmKernel)
      atTop (𝓝 (graphonLargestEigenvalue W.toSymmKernel)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt8 : Tendsto (fun k : ℕ ↦ Real.sqrt (8 * graphonCutNorm
        (W.toSymmKernel - (Wn k).toSymmKernel))) atTop (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero] using (hG_conv.const_mul (8 : ℝ)).sqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsqrt8
    rw [Real.norm_eq_abs, abs_sub_comm, graphonLargestEigenvalue_def,
      graphonLargestEigenvalue_def, graphonCutNorm_def]
    exact abs_kernelLargestEigenvalue_graphon_sub_le_sqrt_eight_mul_cutNorm W (Wn k)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((hlam_tend.const_mul ℓ_U).eventually (gt_mem_nhds hcontr))
  have hNE_all : ∀ (N : ℕ) [NeZero N], M₀ + 1 ≤ N → ∀ θHatN : Fin N → H,
      ∃! aBarN : Fin N → H,
        IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N + θHatN) (G N) aBarN := by
    intro N _ hN θHatN
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 1 := ⟨N - 1, by omega⟩
    have hlt_k := hM₀ k (by omega)
    have hNpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hcond_k : ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr (hG_symm (k + 1))).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ < α_U * ((k + 1 : ℕ) : ℝ) := by
      dsimp only [Wn] at hlt_k
      rw [graphonLargestEigenvalue_def, stepGraphon_def,
        kernelLargestEigenvalue_graphonOfSymmMatrix] at hlt_k
      rw [← mul_assoc, mul_comm ℓ_U ((k + 1 : ℕ) : ℝ)⁻¹, mul_assoc, inv_mul_lt_iff₀ hNpos] at hlt_k
      linarith
    have hSnet : AssumptionNetwork (fun _ : Fin (k + 1) ↦ S₀) :=
      (assumptionNetwork_iff _).mpr fun _ ↦ hS0
    exact (cor_ne_network hU hSnet (θN (k + 1) + θHatN)).1 (G (k + 1)) (hG_symm (k + 1))
      (hG_01 (k + 1)) hcond_k
  set d := α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel
  set C₀ := max (ℓ_U * M / d) (ℓ_θ / d)
  set C₁ := M + graphonLargestEigenvalue W.toSymmKernel * C₀
  set C_int := 2 * L_U * (C₀ + C₁ + 1)
  set C_grid : ℝ := Real.sqrt (L_θ ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2)
  set C : ℝ := C_int * (Real.sqrt 8 + 1 + C_grid) + 1
  have hC_int_nn : 0 ≤ C_int := by
    have hlam_nn : 0 ≤ graphonLargestEigenvalue W.toSymmKernel := by
      rw [graphonLargestEigenvalue_def,
        kernelLargestEigenvalue_graphon_eq_norm]; exact norm_nonneg _
    have hC₀_nn : 0 ≤ C₀ := le_trans (div_nonneg (mul_nonneg hℓU hM) (sub_pos.mpr hcontr).le)
      (le_max_left _ _)
    have hC₁_nn : 0 ≤ C₁ := add_nonneg hM (mul_nonneg hlam_nn hC₀_nn)
    have hLU := ((isJointlyLipschitzUtilityOn_iff M U L_U).mp hLip).1
    positivity
  have hC_pos : 0 < C := by positivity
  have hrate : ∀ (N : ℕ) [NeZero N], M₀ + 1 ≤ N → ∀ aBarN : Fin N → H,
      IsNetworkNashEquilibrium (fun _ ↦ S₀) U
        (θN N + approxNetworkIntervention N θBar f) (G N) aBarN →
      0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U (θN N) (G N) C_B -
            networkWelfare U (G N) (θN N + approxNetworkIntervention N θBar f) aBarN ∧
      optimalNetworkWelfare (fun _ ↦ S₀) U (θN N) (G N) C_B -
          networkWelfare U (G N) (θN N + approxNetworkIntervention N θBar f) aBarN ≤
        C * max (max (Real.sqrt (graphonCutNorm (W.toSymmKernel -
            (stepGraphon (G N) (hG_symm N) (hG_01 N)).toSymmKernel)))
          ‖θ - stepProfile (θN N)‖) ((N : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro N _ hN aBarN haBarN
    have hsub := intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr
      θBar hopt f (G N) (hG_symm N) (hG_01 N) (θN N) aBarN haBarN
    refine ⟨hsub.1, ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
    have hcut : ‖kernelIntegralCLM (W.toSymmKernel -
        (stepGraphon (G N) (hG_symm N) (hG_01 N)).toSymmKernel)‖ ≤
        Real.sqrt 8 * Real.sqrt (graphonCutNorm (W.toSymmKernel -
          (stepGraphon (G N) (hG_symm N) (hG_01 N)).toSymmKernel)) := by
      have h1 := norm_kernelIntegralCLM_sub_graphon_le W (stepGraphon (G N) (hG_symm N) (hG_01 N))
      rw [← graphonCutNorm_def, Real.sqrt_mul (by norm_num)] at h1
      exact h1
    have hgrid : ‖stepProfile (sampledIntervention N f) - θBar‖ ≤
        C_grid * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hsq := norm_stepProfile_sampledIntervention_sub_sq_le (N := N) hf_ae hf_bdd hf_lip
      have hsq2 : L_θ ^ 2 / (N : ℝ) ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2 / (N : ℝ) ≤
          (L_θ ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2) / (N : ℝ) := by
        rw [add_div]
        have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        gcongr
      have hrpow : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (N : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        norm_num
        exact Real.rpow_neg_one (N : ℝ)
      have hsq3 : ‖stepProfile (sampledIntervention N f) - θBar‖ ^ 2 ≤
          (C_grid * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hrpow, ← div_eq_mul_inv]
        exact hsq.trans hsq2
      exact le_of_sq_le_sq hsq3 (by positivity)
    set Mval : ℝ := max (max (Real.sqrt (graphonCutNorm (W.toSymmKernel -
        (stepGraphon (G N) (hG_symm N) (hG_01 N)).toSymmKernel)))
      ‖θ - stepProfile (θN N)‖) ((N : ℝ) ^ (-(1 / 2 : ℝ)))
    have hMval_nn : 0 ≤ Mval := le_trans (Real.rpow_nonneg hNpos.le _) (le_max_right _ _)
    have h1 : Real.sqrt (graphonCutNorm (W.toSymmKernel -
        (stepGraphon (G N) (hG_symm N) (hG_01 N)).toSymmKernel)) ≤ Mval :=
      (le_max_left _ _).trans (le_max_left _ _)
    have h2 : ‖θ - stepProfile (θN N)‖ ≤ Mval :=
      (le_max_right _ _).trans (le_max_left _ _)
    have h3 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Mval := le_max_right _ _
    have hsum : ‖kernelIntegralCLM (W.toSymmKernel -
          (stepGraphon (G N) (hG_symm N) (hG_01 N)).toSymmKernel)‖ +
        ‖θ - stepProfile (θN N)‖ + ‖stepProfile (sampledIntervention N f) - θBar‖ ≤
        (Real.sqrt 8 + 1 + C_grid) * Mval := by
      calc _ ≤ Real.sqrt 8 * Real.sqrt (graphonCutNorm (W.toSymmKernel -
              (stepGraphon (G N) (hG_symm N) (hG_01 N)).toSymmKernel)) +
            ‖θ - stepProfile (θN N)‖ + C_grid * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
        _ ≤ Real.sqrt 8 * Mval + Mval + C_grid * Mval := by gcongr
        _ = (Real.sqrt 8 + 1 + C_grid) * Mval := by ring
    calc optimalNetworkWelfare (fun _ ↦ S₀) U (θN N) (G N) C_B -
            networkWelfare U (G N) (θN N + approxNetworkIntervention N θBar f) aBarN
        ≤ C_int * ((Real.sqrt 8 + 1 + C_grid) * Mval) :=
          hsub.2.trans (mul_le_mul_of_nonneg_left hsum hC_int_nn)
      _ ≤ C * Mval := by
          dsimp only [C]
          nlinarith
  refine ⟨M₀ + 1, by omega, hNE_all, C, hC_pos, hrate, fun aBarSeq hseq ↦ ?_⟩
  have hrpow_tend : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnat
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      C * max (max (Real.sqrt (graphonCutNorm (W.toSymmKernel -
          (stepGraphon (G (N + 1)) (hG_symm (N + 1)) (hG_01 (N + 1))).toSymmKernel)))
        ‖θ - stepProfile (θN (N + 1))‖) (((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 0) := by
    have hmax : Tendsto (fun N : ℕ ↦
        max (max (Real.sqrt (graphonCutNorm (W.toSymmKernel -
            (stepGraphon (G (N + 1)) (hG_symm (N + 1)) (hG_01 (N + 1))).toSymmKernel)))
          ‖θ - stepProfile (θN (N + 1))‖) (((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))))
        atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, max_self] using (hG_conv.sqrt.max hθ_conv).max hrpow_tend
    simpa only [mul_zero] using hmax.const_mul C
  refine squeeze_zero' ?_ ?_ hrhs_tend
  · filter_upwards [hseq, Filter.eventually_ge_atTop M₀] with N hN_eq hN_ge
    exact (hrate (N + 1) (by omega) (aBarSeq N) hN_eq).1
  · filter_upwards [hseq, Filter.eventually_ge_atTop M₀] with N hN_eq hN_ge
    exact (hrate (N + 1) (by omega) (aBarSeq N) hN_eq).2

end InterventionConvergence

/-! ### 4. Non-vacuity witness for Theorem 3.4 (`thm_intervention_convergence`) -/

private lemma abs_clampUnit_le_one (x : ℝ) : |max (-1 : ℝ) (min 1 x)| ≤ 1 := by
  rw [abs_le]
  constructor
  · exact le_max_left (-1) (min 1 x)
  · exact max_le (by norm_num) (min_le_left 1 x)

private lemma abs_clampUnit_sub_le (x y : ℝ) :
    |max (-1 : ℝ) (min 1 x) - max (-1 : ℝ) (min 1 y)| ≤ |x - y| := by
  rcases le_total 1 x with hx1 | hx1 <;> rcases le_total 1 y with hy1 | hy1 <;>
    rcases le_total (-1) x with hxm | hxm <;> rcases le_total (-1) y with hym | hym <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hx1, hy1, hxm, hym,
      show (-1 : ℝ) ≤ 1 by norm_num] <;>
    rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x - y), neg_le_abs (x - y), abs_nonneg (x - y)]

private def witnessClampU {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u₀ : H) (a z θ' : H) : ℝ :=
  -(1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 4 : ℝ) * ⟪a, z⟫_ℝ +
    (1 / 4 : ℝ) * ⟪a, u₀⟫_ℝ * max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ) + 2 * ⟪u₀, θ'⟫_ℝ

private lemma witnessClampU_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u₀ a z θ' : H) :
    witnessClampU u₀ a z θ' =
      -(1 / 2 : ℝ) * ‖a - ((1 / 4 : ℝ) • z +
        ((1 / 4 : ℝ) * max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ)) • u₀)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(1 / 4 : ℝ) • z + ((1 / 4 : ℝ) * max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ)) • u₀‖ ^ 2 +
        2 * ⟪u₀, θ'⟫_ℝ := by
  set c : ℝ := max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ)
  set v : H := (1 / 4 : ℝ) • z + ((1 / 4 : ℝ) * c) • u₀
  have hnorm : ‖a - v‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real a v
  have hinner : ⟪a, v⟫_ℝ = (1 / 4 : ℝ) * ⟪a, z⟫_ℝ + (1 / 4 : ℝ) * ⟪a, u₀⟫_ℝ * c := by
    dsimp only [v]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  dsimp only [witnessClampU]
  linarith

private lemma assumptionU_witnessClampU {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u₀ : H} (hu₀_norm : ‖u₀‖ = 1) :
    AssumptionU (witnessClampU u₀) 1 (1 / 4) (1 / 4) := by
  let c : H → ℝ := fun θ' ↦ max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ)
  have hc_lip : ∀ θ₁ θ₂ : H, |c θ₁ - c θ₂| ≤ ‖θ₁ - θ₂‖ := fun θ₁ θ₂ ↦ by
    calc |c θ₁ - c θ₂| ≤ |⟪u₀, θ₁⟫_ℝ - ⟪u₀, θ₂⟫_ℝ| := abs_clampUnit_sub_le _ _
      _ = |⟪u₀, θ₁ - θ₂⟫_ℝ| := by rw [inner_sub_right]
      _ ≤ ‖u₀‖ * ‖θ₁ - θ₂‖ := abs_real_inner_le_norm u₀ (θ₁ - θ₂)
      _ = ‖θ₁ - θ₂‖ := by rw [hu₀_norm, one_mul]
  rw [assumptionU_iff]
  refine ⟨zero_lt_one, by norm_num, by norm_num,
    fun a z θ' ↦ -a + (1 / 4 : ℝ) • z + ((1 / 4 : ℝ) * c θ') • u₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro z θ'
    rw [strongConcaveOn_iff_convex]
    have hfun : (fun a : H ↦ witnessClampU u₀ a z θ' + (1 / 2 : ℝ) * ‖a‖ ^ 2) =
        fun a ↦ (innerSL ℝ ((1 / 4 : ℝ) • z + ((1 / 4 : ℝ) * c θ') • u₀)) a + 2 * ⟪u₀, θ'⟫_ℝ := by
      ext a
      simp only [witnessClampU, c, innerSL_apply_apply, inner_add_left, real_inner_smul_left]
      rw [real_inner_comm z a, real_inner_comm u₀ a]
      ring
    rw [hfun]
    exact ((innerSL ℝ ((1 / 4 : ℝ) • z + ((1 / 4 : ℝ) * c θ') • u₀)).toLinearMap.concaveOn
      convex_univ).add (concaveOn_const _ convex_univ)
  · intro a z θ'
    have hsq : HasFDerivAt (fun b : H ↦ -(1 / 2 : ℝ) * ‖b‖ ^ 2) (innerSL ℝ (-a)) a := by
      have h1 := ((hasStrictFDerivAt_norm_sq a).hasFDerivAt).const_mul (-(1 / 2 : ℝ))
      have heq : (-(1 / 2 : ℝ)) • ((2 : ℕ) • innerSL ℝ a) = innerSL ℝ (-a) := by
        ext v; simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
          smul_eq_mul, inner_neg_left]; ring
      rwa [heq] at h1
    have hlin1 : HasFDerivAt (fun b : H ↦ (1 / 4 : ℝ) * ⟪b, z⟫_ℝ)
        (innerSL ℝ ((1 / 4 : ℝ) • z)) a := by
      have hEq : (fun b : H ↦ (1 / 4 : ℝ) * ⟪b, z⟫_ℝ) =
          fun b ↦ (innerSL ℝ ((1 / 4 : ℝ) • z)) b := by
        ext b; simp only [innerSL_apply_apply]; rw [real_inner_smul_left, real_inner_comm z b]
      rw [hEq]; exact (innerSL ℝ ((1 / 4 : ℝ) • z)).hasFDerivAt
    have hlin2 : HasFDerivAt (fun b : H ↦ (1 / 4 : ℝ) * ⟪b, u₀⟫_ℝ * c θ')
        (innerSL ℝ (((1 / 4 : ℝ) * c θ') • u₀)) a := by
      have hEq : (fun b : H ↦ (1 / 4 : ℝ) * ⟪b, u₀⟫_ℝ * c θ') =
          fun b ↦ (innerSL ℝ (((1 / 4 : ℝ) * c θ') • u₀)) b := by
        ext b; simp only [innerSL_apply_apply, real_inner_smul_left]
        rw [real_inner_comm u₀ b]; ring
      rw [hEq]; exact (innerSL ℝ (((1 / 4 : ℝ) * c θ') • u₀)).hasFDerivAt
    have htot : HasFDerivAt (fun b : H ↦ witnessClampU u₀ b z θ')
        (innerSL ℝ (-a) + innerSL ℝ ((1 / 4 : ℝ) • z) +
          innerSL ℝ (((1 / 4 : ℝ) * c θ') • u₀) + 0) a :=
      ((hsq.add hlin1).add hlin2).add (hasFDerivAt_const _ a)
    have heq : innerSL ℝ (-a) + innerSL ℝ ((1 / 4 : ℝ) • z) +
        innerSL ℝ (((1 / 4 : ℝ) * c θ') • u₀) + 0 =
        innerSL ℝ (-a + (1 / 4 : ℝ) • z + ((1 / 4 : ℝ) * c θ') • u₀) := by ext v; simp
    rw [heq] at htot; exact htot.hasGateauxDerivAt
  · intro _ _; exact (continuous_neg.add continuous_const).add continuous_const
  · intro a z₁ z₂ θ'
    have hsub : (-a + (1 / 4 : ℝ) • z₁ + ((1 / 4 : ℝ) * c θ') • u₀) -
        (-a + (1 / 4 : ℝ) • z₂ + ((1 / 4 : ℝ) * c θ') • u₀) = (1 / 4 : ℝ) • (z₁ - z₂) := by
      rw [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  · intro a z θ₁ θ₂
    have hsub : (-a + (1 / 4 : ℝ) • z + ((1 / 4 : ℝ) * c θ₁) • u₀) -
        (-a + (1 / 4 : ℝ) • z + ((1 / 4 : ℝ) * c θ₂) • u₀) =
        ((1 / 4 : ℝ) * (c θ₁ - c θ₂)) • u₀ := by
      rw [mul_sub, sub_smul]; abel
    rw [hsub, norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact mul_le_mul_of_nonneg_left (hc_lip θ₁ θ₂) (by norm_num)

private lemma isJointlyLipschitzUtilityOnBalls_witnessClampU {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u₀ : H} (hu₀_norm : ‖u₀‖ = 1) :
    IsJointlyLipschitzUtilityOnBalls 1 2 (witnessClampU u₀) 5 := by
  let c : H → ℝ := fun θ' ↦ max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ)
  have hc_bdd : ∀ θ' : H, |c θ'| ≤ 1 := fun θ' ↦ abs_clampUnit_le_one ⟪u₀, θ'⟫_ℝ
  have hc_lip : ∀ θ₁ θ₂ : H, |c θ₁ - c θ₂| ≤ ‖θ₁ - θ₂‖ := fun θ₁ θ₂ ↦ by
    calc |c θ₁ - c θ₂| ≤ |⟪u₀, θ₁⟫_ℝ - ⟪u₀, θ₂⟫_ℝ| := abs_clampUnit_sub_le _ _
      _ = |⟪u₀, θ₁ - θ₂⟫_ℝ| := by rw [inner_sub_right]
      _ ≤ ‖u₀‖ * ‖θ₁ - θ₂‖ := abs_real_inner_le_norm u₀ (θ₁ - θ₂)
      _ = ‖θ₁ - θ₂‖ := by rw [hu₀_norm, one_mul]
  rw [isJointlyLipschitzUtilityOnBalls_iff]
  refine ⟨by norm_num, fun a₁ ha₁ a₂ ha₂ z₁ hz₁ z₂ hz₂ θ₁ θ₂ ↦ ?_⟩
  rw [mem_boundedActionBall_iff] at ha₁ ha₂ hz₁ hz₂
  have hdiff : witnessClampU u₀ a₁ z₁ θ₁ - witnessClampU u₀ a₂ z₂ θ₂ =
      -(1 / 2 : ℝ) * ((‖a₁‖ - ‖a₂‖) * (‖a₁‖ + ‖a₂‖)) +
        (1 / 4 : ℝ) * ⟪a₁ - a₂, z₁⟫_ℝ + (1 / 4 : ℝ) * ⟪a₂, z₁ - z₂⟫_ℝ +
        (1 / 4 : ℝ) * ⟪a₁ - a₂, u₀⟫_ℝ * c θ₁ + (1 / 4 : ℝ) * ⟪a₂, u₀⟫_ℝ * (c θ₁ - c θ₂) +
        2 * ⟪u₀, θ₁ - θ₂⟫_ℝ := by
    dsimp only [witnessClampU, c]
    rw [inner_sub_left, inner_sub_right, inner_sub_left, inner_sub_right]
    ring
  rw [hdiff]
  have h1 : |-(1 / 2 : ℝ) * ((‖a₁‖ - ‖a₂‖) * (‖a₁‖ + ‖a₂‖))| ≤ ‖a₁ - a₂‖ := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg a₁) (norm_nonneg a₂))]
    have hmul := mul_le_mul (abs_norm_sub_norm_le a₁ a₂) (show ‖a₁‖ + ‖a₂‖ ≤ 2 by linarith)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    linarith
  have h2 : |(1 / 4 : ℝ) * ⟪a₁ - a₂, z₁⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖a₁ - a₂‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hcs := abs_real_inner_le_norm (a₁ - a₂) z₁
    nlinarith [norm_nonneg (a₁ - a₂)]
  have h3 : |(1 / 4 : ℝ) * ⟪a₂, z₁ - z₂⟫_ℝ| ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hcs := abs_real_inner_le_norm a₂ (z₁ - z₂)
    nlinarith [norm_nonneg (z₁ - z₂)]
  have h4 : |(1 / 4 : ℝ) * ⟪a₁ - a₂, u₀⟫_ℝ * c θ₁| ≤ (1 / 4 : ℝ) * ‖a₁ - a₂‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hcs : |⟪a₁ - a₂, u₀⟫_ℝ| ≤ ‖a₁ - a₂‖ := by
      simpa [hu₀_norm] using abs_real_inner_le_norm (a₁ - a₂) u₀
    have hmul := mul_le_mul hcs (hc_bdd θ₁) (abs_nonneg _) (norm_nonneg _)
    linarith
  have h5 : |(1 / 4 : ℝ) * ⟪a₂, u₀⟫_ℝ * (c θ₁ - c θ₂)| ≤ (1 / 4 : ℝ) * ‖θ₁ - θ₂‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hcs : |⟪a₂, u₀⟫_ℝ| ≤ 1 := by
      have h := abs_real_inner_le_norm a₂ u₀; rw [hu₀_norm, mul_one] at h; linarith
    have hmul := mul_le_mul hcs (hc_lip θ₁ θ₂) (abs_nonneg _) zero_le_one
    linarith
  have h6 : |2 * ⟪u₀, θ₁ - θ₂⟫_ℝ| ≤ 2 * ‖θ₁ - θ₂‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs : |⟪u₀, θ₁ - θ₂⟫_ℝ| ≤ ‖θ₁ - θ₂‖ := by
      simpa [hu₀_norm] using abs_real_inner_le_norm u₀ (θ₁ - θ₂)
    linarith
  set R : ℝ := Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2)
  have hRa : ‖a₁ - a₂‖ ≤ R := by
    rw [← Real.sqrt_sq (norm_nonneg (a₁ - a₂))]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z₁ - z₂‖, sq_nonneg ‖θ₁ - θ₂‖])
  have hRz : ‖z₁ - z₂‖ ≤ R := by
    rw [← Real.sqrt_sq (norm_nonneg (z₁ - z₂))]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖a₁ - a₂‖, sq_nonneg ‖θ₁ - θ₂‖])
  have hRθ : ‖θ₁ - θ₂‖ ≤ R := by
    rw [← Real.sqrt_sq (norm_nonneg (θ₁ - θ₂))]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖a₁ - a₂‖, sq_nonneg ‖z₁ - z₂‖])
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ,
      |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| :=
    fun x₁ x₂ x₃ x₄ x₅ x₆ ↦ by
      have t1 := abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆
      have t2 := abs_add_le (x₁ + x₂ + x₃ + x₄) x₅
      have t3 := abs_add_le (x₁ + x₂ + x₃) x₄
      have t4 := abs_add_le (x₁ + x₂) x₃
      have t5 := abs_add_le x₁ x₂
      linarith
  have hsum := htri (-(1 / 2 : ℝ) * ((‖a₁‖ - ‖a₂‖) * (‖a₁‖ + ‖a₂‖)))
    ((1 / 4 : ℝ) * ⟪a₁ - a₂, z₁⟫_ℝ) ((1 / 4 : ℝ) * ⟪a₂, z₁ - z₂⟫_ℝ)
    ((1 / 4 : ℝ) * ⟪a₁ - a₂, u₀⟫_ℝ * c θ₁) ((1 / 4 : ℝ) * ⟪a₂, u₀⟫_ℝ * (c θ₁ - c θ₂))
    (2 * ⟪u₀, θ₁ - θ₂⟫_ℝ)
  linarith [Real.sqrt_nonneg (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2)]

private lemma isOptimal_witnessClampU {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u₀ : H} (hu₀_norm : ‖u₀‖ = 1)
    (hLip : IsJointlyLipschitzUtilityOn 1 (witnessClampU u₀) 5) :
    IsOptimalGraphonIntervention (fun _ ↦ boundedActionBall 1) (witnessClampU u₀) 0
      (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel 1
      (Lp.const 2 (volume : Measure unitInterval) u₀) := by
  let S₀ : Set H := boundedActionBall 1
  let c : H → ℝ := fun θ' ↦ max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ)
  let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
  let θBar : Lp H 2 (volume : Measure unitInterval) := Lp.const 2 (volume : Measure unitInterval) u₀
  have hc_bdd : ∀ θ' : H, |c θ'| ≤ 1 := fun θ' ↦ abs_clampUnit_le_one ⟪u₀, θ'⟫_ℝ
  have hθBar_norm : ‖θBar‖ = 1 := by
    dsimp only [θBar]
    rw [Lp.norm_const' 2 (volume : Measure unitInterval) u₀ two_ne_zero ENNReal.ofNat_ne_top,
      hu₀_norm]
    simp [Measure.real]
  have hW_const : ∀ a : Lp H 2 (volume : Measure unitInterval),
      kernelVectorL2CLM H W.toSymmKernel a = Lp.const 2 volume (∫ y : unitInterval, a y ∂volume) :=
    fun a ↦ by
      apply Lp.ext
      filter_upwards [coeFn_kernelVectorL2CLM W.toSymmKernel a,
        Lp.coeFn_const 2 (volume : Measure unitInterval) (∫ y : unitInterval, a y ∂volume)]
        with x hx hc
      rw [hx, hc, Function.const_apply]
      exact integral_congr_ae (.of_forall fun y ↦ by simp [W, Graphon.const_apply])
  let aBar : Lp H 2 (volume : Measure unitInterval) :=
    Lp.const 2 (volume : Measure unitInterval) ((1 / 3 : ℝ) • u₀)
  have hc_u₀ : c u₀ = 1 := by
    dsimp only [c]; rw [real_inner_self_eq_norm_sq, hu₀_norm]; norm_num
  have haBar_int : (∫ y : unitInterval, aBar y ∂volume) = (1 / 3 : ℝ) • u₀ := by
    rw [integral_congr_ae (Lp.coeFn_const 2 _ ((1 / 3 : ℝ) • u₀))]
    change (∫ _ : unitInterval, (1 / 3 : ℝ) • u₀ ∂volume) = (1 / 3 : ℝ) • u₀
    rw [integral_const, probReal_univ, one_smul]
  have haBar_ne : IsGraphonNashEquilibrium (fun _ ↦ S₀) (witnessClampU u₀) (0 + θBar)
      W.toSymmKernel aBar := by
    rw [isGraphonNashEquilibrium_iff, zero_add, hW_const aBar, haBar_int]
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) ((1 / 3 : ℝ) • u₀)]
        with x hx
      rw [hx, Function.const_apply, mem_boundedActionBall_iff, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), hu₀_norm]
      norm_num
    · filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) ((1 / 3 : ℝ) • u₀),
        Lp.coeFn_const 2 (volume : Measure unitInterval) u₀] with x hax hθx
      rw [hax, hθx, Function.const_apply, Function.const_apply]
      intro b _
      change witnessClampU u₀ b ((1 / 3 : ℝ) • u₀) u₀ ≤
        witnessClampU u₀ ((1 / 3 : ℝ) • u₀) ((1 / 3 : ℝ) • u₀) u₀
      rw [witnessClampU_sq u₀ b, witnessClampU_sq u₀ ((1 / 3 : ℝ) • u₀)]
      have hcu : max (-1 : ℝ) (min 1 ⟪u₀, u₀⟫_ℝ) = 1 := hc_u₀
      rw [hcu]
      have hv : (1 / 4 : ℝ) • ((1 / 3 : ℝ) • u₀) + ((1 / 4 : ℝ) * 1) • u₀ = (1 / 3 : ℝ) • u₀ := by
        rw [smul_smul, ← add_smul]; norm_num
      rw [hv, sub_self, norm_zero, zero_pow two_ne_zero]
      nlinarith [sq_nonneg ‖b - (1 / 3 : ℝ) • u₀‖]
  have haBar_welf : graphonWelfare (witnessClampU u₀) W.toSymmKernel (0 + θBar) aBar = 37 / 18 := by
    rw [graphonWelfare_def, zero_add, hW_const aBar, haBar_int]
    have hcongr : (fun x : unitInterval ↦ witnessClampU u₀ (aBar x) (aBar x) (θBar x)) =ᵐ[volume]
        fun _ ↦ (37 / 18 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) ((1 / 3 : ℝ) • u₀),
        Lp.coeFn_const 2 (volume : Measure unitInterval) u₀] with x hax hθx
      rw [hax, hθx, Function.const_apply, Function.const_apply, witnessClampU_sq u₀]
      have hcu : max (-1 : ℝ) (min 1 ⟪u₀, u₀⟫_ℝ) = 1 := hc_u₀
      rw [hcu]
      have hv : (1 / 4 : ℝ) • ((1 / 3 : ℝ) • u₀) + ((1 / 4 : ℝ) * 1) • u₀ = (1 / 3 : ℝ) • u₀ := by
        rw [smul_smul, ← add_smul]; norm_num
      rw [hv, sub_self, norm_zero, zero_pow two_ne_zero, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), real_inner_self_eq_norm_sq, hu₀_norm]
      norm_num
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  rw [isOptimalGraphonIntervention_iff]
  refine ⟨by rw [hθBar_norm]; norm_num, aBar, haBar_ne, fun θHat hθHat aHat haHat ↦ ?_⟩
  rw [haBar_welf]
  set z₀ : H := ∫ y : unitInterval, aHat y ∂volume
  have haHat' := (isGraphonNashEquilibrium_iff _ _ _ _ _).mp haHat
  rw [zero_add, hW_const aHat] at haHat'
  have hz₀_le_one : ‖z₀‖ ≤ 1 := by
    calc ‖z₀‖ ≤ ∫ y : unitInterval, ‖aHat y‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : unitInterval, (1 : ℝ) ∂volume := by
          refine integral_mono_ae ((Lp.memLp aHat).norm.integrable one_le_two)
            (integrable_const _) ?_
          filter_upwards [haHat'.1] with y hy; exact mem_boundedActionBall_iff.mp hy
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hv_norm_le : ∀ w : H, ‖(1 / 4 : ℝ) • z₀ + ((1 / 4 : ℝ) * c w) • u₀‖ ≤
      (1 / 4 : ℝ) * ‖z₀‖ + 1 / 4 := fun w ↦ by
    calc ‖(1 / 4 : ℝ) • z₀ + ((1 / 4 : ℝ) * c w) • u₀‖
        ≤ ‖(1 / 4 : ℝ) • z₀‖ + ‖((1 / 4 : ℝ) * c w) • u₀‖ := norm_add_le _ _
      _ = (1 / 4 : ℝ) * ‖z₀‖ + (1 / 4 : ℝ) * |c w| := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
            Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
            hu₀_norm, mul_one]
      _ ≤ (1 / 4 : ℝ) * ‖z₀‖ + 1 / 4 := by nlinarith [hc_bdd w]
  have ha_eq : ∀ᵐ x ∂(volume : Measure unitInterval),
      aHat x = (1 / 4 : ℝ) • z₀ + ((1 / 4 : ℝ) * c (θHat x)) • u₀ := by
    filter_upwards [haHat'.2, Lp.coeFn_const 2 (volume : Measure unitInterval) z₀] with x hmax hzx
    set v : H := (1 / 4 : ℝ) • z₀ + ((1 / 4 : ℝ) * c (θHat x)) • u₀
    have hv_mem : v ∈ S₀ := by rw [mem_boundedActionBall_iff]; linarith [hv_norm_le (θHat x)]
    have hle : witnessClampU u₀ v z₀ (θHat x) ≤ witnessClampU u₀ (aHat x) z₀ (θHat x) := by
      have h := hmax hv_mem; rwa [hzx, Function.const_apply] at h
    rw [witnessClampU_sq u₀ v, witnessClampU_sq u₀ (aHat x)] at hle
    have hv_def : (1 / 4 : ℝ) • z₀ + ((1 / 4 : ℝ) * max (-1 : ℝ) (min 1 ⟪u₀, θHat x⟫_ℝ)) • u₀ = v :=
      rfl
    rw [hv_def, sub_self, norm_zero, zero_pow two_ne_zero] at hle
    have hzero : ‖aHat x - v‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))
  have hz₀_le_third : ‖z₀‖ ≤ 1 / 3 := by
    have hint : ∫ y : unitInterval, ‖aHat y‖ ∂volume ≤ (1 / 4 : ℝ) * ‖z₀‖ + 1 / 4 := by
      calc ∫ y : unitInterval, ‖aHat y‖ ∂volume
          ≤ ∫ _ : unitInterval, ((1 / 4 : ℝ) * ‖z₀‖ + 1 / 4) ∂volume := by
            refine integral_mono_ae ((Lp.memLp aHat).norm.integrable one_le_two)
              (integrable_const _) ?_
            filter_upwards [ha_eq] with y hy
            rw [hy]; exact hv_norm_le (θHat y)
        _ = (1 / 4 : ℝ) * ‖z₀‖ + 1 / 4 := by rw [integral_const, probReal_univ, one_smul]
    have hz₀_le : ‖z₀‖ ≤ ∫ y : unitInterval, ‖aHat y‖ ∂volume :=
      norm_integral_le_integral_norm (fun y : unitInterval ↦ aHat y)
    linarith
  have haHat_ball : ∀ᵐ x ∂(volume : Measure unitInterval), aHat x ∈ boundedActionBall 1 := haHat'.1
  have hzHat_ball : ∀ᵐ x ∂(volume : Measure unitInterval),
      kernelVectorL2CLM H W.toSymmKernel aHat x ∈ boundedActionBall 1 := by
    simpa only [graphonActionOp_def] using ae_mem_boundedActionBall_graphonActionOp W haHat_ball
  have hint_U : Integrable (fun x : unitInterval ↦
      witnessClampU u₀ (aHat x) (kernelVectorL2CLM H W.toSymmKernel aHat x) (θHat x)) volume :=
    integrable_utility_of_isJointlyLipschitzUtilityOn zero_le_one hLip haHat_ball hzHat_ball
  have hinner_int : Integrable (fun x : unitInterval ↦ ⟪u₀, θHat x⟫_ℝ) volume := by
    refine (L2.integrable_inner θBar θHat).congr ?_
    filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) u₀] with x hx
    rw [hx, Function.const_apply]
  have hint_rhs : Integrable (fun x : unitInterval ↦ (1 / 18 : ℝ) + 2 * ⟪u₀, θHat x⟫_ℝ) volume :=
    (integrable_const _).add (hinner_int.const_mul 2)
  rw [graphonWelfare_def, zero_add]
  calc ∫ x : unitInterval,
        witnessClampU u₀ (aHat x) (kernelVectorL2CLM H W.toSymmKernel aHat x) (θHat x) ∂volume
      ≤ ∫ x : unitInterval, ((1 / 18 : ℝ) + 2 * ⟪u₀, θHat x⟫_ℝ) ∂volume := by
        refine integral_mono_ae hint_U hint_rhs ?_
        filter_upwards [ha_eq,
          show (kernelVectorL2CLM H W.toSymmKernel aHat : unitInterval → H) =ᵐ[volume]
            fun _ ↦ z₀ from hW_const aHat ▸ Lp.coeFn_const 2 _ z₀] with x hax hzx
        rw [hzx, witnessClampU_sq u₀]
        set v : H := (1 / 4 : ℝ) • z₀ + ((1 / 4 : ℝ) * c (θHat x)) • u₀
        have hv_norm : ‖v‖ ≤ 1 / 3 := by linarith [hv_norm_le (θHat x)]
        have hsq : ‖v‖ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
        nlinarith [sq_nonneg ‖aHat x - v‖]
    _ = (1 / 18 : ℝ) + 2 * ⟪θBar, θHat⟫_ℝ := by
        rw [integral_add (integrable_const _) (hinner_int.const_mul 2), integral_const,
          probReal_univ, one_smul, integral_const_mul, L2.inner_def]
        congr 2
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) u₀] with x hx
        rw [hx, Function.const_apply]
    _ ≤ 37 / 18 := by
        have hcs : ⟪θBar, θHat⟫_ℝ ≤ 1 := by
          calc ⟪θBar, θHat⟫_ℝ ≤ ‖θBar‖ * ‖θHat‖ := real_inner_le_norm θBar θHat
            _ = ‖θHat‖ := by rw [hθBar_norm, one_mul]
            _ ≤ 1 := by nlinarith [norm_nonneg θHat]
        linarith

/-- Non-vacuity witness for `thm_intervention_convergence` on the nontrivial progressive action
space `ActionSpace boolConstFiltration boolUniformMeasure 1`, demonstrating joint satisfiability
of `AssumptionU` with nontrivial coupling (`ℓ_U = 1 / 4 > 0`, `ℓ_θ = 1 / 4 > 0`),
`AssumptionGraphon`, `AssumptionAx`, asymmetric ball Lipschitzness
`IsJointlyLipschitzUtilityOnBalls 1 2 U 5` (and hence `IsJointlyLipschitzUtilityOn 1 U 5`), strict
contraction, and existence of a bounded Lipschitz optimal graphon intervention `θBar ≠ 0` inducing
a nonzero Nash equilibrium. -/
theorem witness_thm_intervention_convergence :
    let H := ActionSpace boolConstFiltration boolUniformMeasure 1
    let u₀ : H := Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
    let S₀ : Set H := boundedActionBall 1
    let U : H → H → H → ℝ := fun a z θ' ↦
      -(1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 4 : ℝ) * ⟪a, z⟫_ℝ +
        (1 / 4 : ℝ) * ⟪a, u₀⟫_ℝ * max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ) + 2 * ⟪u₀, θ'⟫_ℝ
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let θBar : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 :=
      Lp.const 2 (volume : Measure unitInterval) u₀
    Nontrivial H ∧
      AssumptionU U 1 (1 / 4) (1 / 4) ∧
      AssumptionGraphon (fun _ ↦ S₀) U ∧
      AssumptionAx (fun _ ↦ S₀) 1 ∧
      IsJointlyLipschitzUtilityOnBalls 1 2 U 5 ∧
      IsJointlyLipschitzUtilityOn 1 U 5 ∧
      (1 / 4 : ℝ) * graphonLargestEigenvalue W.toSymmKernel < 1 ∧
      θBar ≠ 0 ∧
      IsOptimalGraphonIntervention (fun _ ↦ S₀) U 0 W.toSymmKernel 1 θBar ∧
      ((θBar : unitInterval → H) =ᵐ[volume] fun _ ↦ u₀) ∧
      (∀ _ : unitInterval, u₀ ∈ boundedActionBall 1) ∧
      IsBlockwiseLipschitzProfile 0 0 (fun _ : unitInterval ↦ u₀) := by
  dsimp only
  let H := ActionSpace boolConstFiltration boolUniformMeasure 1
  let μ := progDomainMeasure boolConstFiltration boolUniformMeasure 1
  let u₀ : H := Lp.const 2 μ (1 : ℝ)
  let S₀ : Set H := boundedActionBall 1
  let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
  let θBar : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 :=
    Lp.const 2 (volume : Measure unitInterval) u₀
  have hμ_real : μ.real Set.univ = 1 := by
    have hmap : μ Set.univ = progMeasure boolConstFiltration boolUniformMeasure 1 Set.univ := by
      dsimp only [μ]; rw [progDomainMeasure_def]
      exact @Measure.map_apply (Set.Iic (1 : ℝ≥0) × Bool)
        (ProgDomain Bool boolConstFiltration 1)
        (progMeasurableSpace boolConstFiltration 1)
        (instMeasurableSpaceProgDomain boolConstFiltration 1)
        (progMeasure boolConstFiltration boolUniformMeasure 1)
        ProgDomain.mk (measurable_progDomain_mk boolConstFiltration 1) Set.univ
        (@MeasurableSet.univ _ (instMeasurableSpaceProgDomain boolConstFiltration 1))
    rw [Measure.real, hmap]
    let : MeasurableSpace (Set.Iic (1 : ℝ≥0) × Bool) := progMeasurableSpace boolConstFiltration 1
    have : IsFiniteMeasure (progMeasure boolConstFiltration boolUniformMeasure 1) :=
      isFiniteMeasure_progMeasure boolConstFiltration boolUniformMeasure 1
    have hint : ∫ _p : Set.Iic (1 : ℝ≥0) × Bool, (1 : ℝ)
        ∂(progMeasure boolConstFiltration boolUniformMeasure 1) =
        ∫ _ω : Bool, (∫ _s in Set.Icc (0 : ℝ) (1 : ℝ≥0), (1 : ℝ)) ∂boolUniformMeasure :=
      integral_progMeasure_eq_iterated stronglyMeasurable_const (integrable_const (1 : ℝ))
    have hconst : ∫ _p : Set.Iic (1 : ℝ≥0) × Bool, (1 : ℝ)
        ∂(progMeasure boolConstFiltration boolUniformMeasure 1) =
        (progMeasure boolConstFiltration boolUniformMeasure 1).real Set.univ := by
      rw [integral_const, smul_eq_mul, mul_one]
    have hinner : (∫ _s in Set.Icc (0 : ℝ) (1 : ℝ≥0), (1 : ℝ)) = 1 := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, NNReal.coe_one,
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    rw [← Measure.real, ← hconst, hint, hinner, integral_const, smul_eq_mul, mul_one,
      probReal_univ]
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [Lp.norm_const' 2 μ (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top, hμ_real]
    simp
  have hθBar_norm : ‖θBar‖ = 1 := by
    dsimp only [θBar]
    rw [Lp.norm_const' 2 (volume : Measure unitInterval) u₀ two_ne_zero ENNReal.ofNat_ne_top,
      hu₀_norm]
    simp [Measure.real]
  have hU : AssumptionU (witnessClampU u₀) 1 (1 / 4) (1 / 4) :=
    assumptionU_witnessClampU hu₀_norm
  have hLipBalls : IsJointlyLipschitzUtilityOnBalls 1 2 (witnessClampU u₀) 5 :=
    isJointlyLipschitzUtilityOnBalls_witnessClampU hu₀_norm
  have hLip : IsJointlyLipschitzUtilityOn 1 (witnessClampU u₀) 5 :=
    (isJointlyLipschitzUtilityOn_iff 1 (witnessClampU u₀) 5).mpr <|
      (isJointlyLipschitzUtilityOnBalls_iff 1 1 (witnessClampU u₀) 5).mp
        (hLipBalls.mono le_rfl (by norm_num))
  have hcontr : (1 / 4 : ℝ) * graphonLargestEigenvalue W.toSymmKernel < 1 := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_const_one_unitInterval]; norm_num
  have hopt : IsOptimalGraphonIntervention (fun _ ↦ S₀) (witnessClampU u₀) 0 W.toSymmKernel 1
      θBar :=
    isOptimal_witnessClampU hu₀_norm hLip
  have hθBar_ne : θBar ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hθBar_norm
    norm_num at hθBar_norm
  refine ⟨nontrivial_actionSpace_bool, hU,
    assumptionGraphon_const (nonempty_boundedActionBall zero_le_one)
      (isClosed_boundedActionBall 1) (convex_boundedActionBall 1) hU,
    (assumptionAx_iff _ _).mpr fun _ ↦ Subset.rfl, hLipBalls, hLip, hcontr, hθBar_ne,
    hopt, Lp.coeFn_const 2 (volume : Measure unitInterval) u₀,
    fun _ ↦ by rw [mem_boundedActionBall_iff, hu₀_norm],
    IsBlockwiseLipschitzProfile.of_lipschitz fun _ _ ↦ by simp⟩

end Papers.arxiv_2507_00561

end
