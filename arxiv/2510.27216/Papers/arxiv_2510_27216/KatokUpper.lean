module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Zhao, Xiao Wen, "Topological and
   Metric Pressure for Singular Flows", arXiv:2510.27216, https://arxiv.org/abs/2510.27216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountablePartition
public import PaperLib.Dynamics.Flow.CompactManifoldFlow
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Papers.arxiv_2510_27216.RescaledDefs

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import PaperLib.Dynamics.Ergodic.FlowErgodicTime
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountableEquipartition
import Mathlib.MeasureTheory.Function.Egorov
import Papers.arxiv_2510_27216.FixedPointFreeBV
import Papers.arxiv_2510_27216.HammingAndDiscretization

/-!
# Katok Upper Pressure Bound (Section 4: Lemmas 4.1, 4.2, and Lemma 4.4 `N_1^μ` Bound)

This module formalizes the upper-bound half of Section 4 of Meijie Zhao and Xiao Wen,
*Topological and Metric Pressure for Singular Flows* (`arXiv:2510.27216`):

- Repaired Lemma 4.1 (Mañé's finite-entropy small-diameter countable partition lemma on a
  compact boundaryless smooth Riemannian manifold).
- Lemma 4.2 (countable Shannon–McMillan–Breiman equipartition theorem).
- Short-time rescaled flow control (`exists_rescaled_step_radius`).
- Lemma 4.4 upper bound for the Type-1 rescaled metric pressure partition sum `N_1^μ`:
  `⨆ ε > 0, limsup_{t → ∞} (1/t) log N_1^μ(δ, t, ε, X, f) ≤ h_μ(ϕ_1) + ∫ f dμ`.

## Main declarations

- `Papers.arxiv_2510_27216.lemma_4_1_mane_partition`: Repaired Lemma 4.1 (Mañé 1981).
- `Papers.arxiv_2510_27216.lemma_4_2_countable_smb`: Lemma 4.2 (countable
  Shannon–McMillan–Breiman theorem).
- `Papers.arxiv_2510_27216.exists_rescaled_step_radius`: uniform step radius `η > 0`
  controlling rescaled orbit separation over `[0, τ]`.
- `Papers.arxiv_2510_27216.lemma_4_4_ball1_upper_bound`: Lemma 4.4 upper bound for `N_1^μ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27216`), Section 4:
Lemma 4.1 (lines 802–809), Lemma 4.2 (lines 813–822), and the main proof of Lemma 4.4
(lines 902–1025).

## Formalization Notes

In `main.tex` (`arXiv:2510.27216`), Lemma 4.1 (line 802) prints
the hypothesis "If `ρ` is `μ`-integrable" instead of `log ∘ ρ ∈ L¹(μ)` (while line 948 of the
proof of Lemma 4.4 applies Lemma 4.1 using integrability of `log (η ‖X(x)‖)`). Here
`lemma_4_1_mane_partition` is stated with the sharp hypothesis
`Integrable (fun x ↦ Real.log (ρ x)) μ`. In Lemma 4.2 (line 816), the right-hand side prints
`h_μ(ϕ_τ, ξ)` for a general ergodic map `T`; `lemma_4_2_countable_smb` states the limit as
`countableDynamicalEntropy T μ ξ`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2510_27216

/-! ### Repaired Lemma 4.1 (Mañé Partition) and Lemma 4.2 (Countable SMB) -/

section ManeAndSMB

/-- **Repaired Lemma 4.1** (Mañé 1981): on a compact boundaryless smooth Riemannian manifold `M`
with Borel probability measure `μ`, every measurable function `ρ : M → ℝ` with `0 < ρ x < 1`
everywhere and `log ∘ ρ ∈ L¹(μ)` admits a measurable countable partition `ξ` of finite Shannon
entropy `H_μ(ξ) < ∞` satisfying `diam (ξ.cell x) ≤ ρ x` for all `x ∈ M`. -/
theorem lemma_4_1_mane_partition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    {ρ : M → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ x, 0 < ρ x) (hρ1 : ∀ x, ρ x < 1)
    (hlog : Integrable (fun x ↦ Real.log (ρ x)) μ) :
    ∃ ξ : CountablePartition M, ξ.IsMeasurable ∧ countablePartitionEntropy μ ξ < ⊤ ∧
      ∀ x : M, Metric.diam (ξ.cell x) ≤ ρ x := by
  obtain ⟨C, hCpos, hcov⟩ := Dynamics.exists_compact_manifold_covering_bound (I := I) (M := M)
  exact mane_exists_countablePartition μ ⟨C, hCpos, Module.finrank ℝ E, hcov⟩ hρm hρ0 hρ1 hlog

/-- **Lemma 4.2** (Countable Shannon–McMillan–Breiman Theorem): for an ergodic transformation
`T : M → M` on a probability space `(M, μ)` and a measurable countable partition `ξ` with finite
entropy `H_μ(ξ) < ∞`,
`-(1 / n) * log (μ.real (ξ.dynamicalCell T n x)) → h_μ(T, ξ)` for `μ`-almost every `x ∈ M`. -/
theorem lemma_4_2_countable_smb {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {T : M → M} (hErg : Ergodic T μ)
    (ξ : CountablePartition M) (hξm : ξ.IsMeasurable)
    (hξfin : countablePartitionEntropy μ ξ < ⊤) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (μ.real (ξ.dynamicalCell T n x)))
      atTop (𝓝 (countableDynamicalEntropy T μ ξ)) :=
  countable_shannon_mcmillan_breiman hErg ξ hξm hξfin

end ManeAndSMB

/-! ### Short-Time Rescaled Step Radius and Lemma 4.4 `N_1^μ` Upper Bound -/

section KatokUpperBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Uniform short-time rescaled step radius for a `C¹` vector field `X` on a compact boundaryless
smooth Riemannian manifold `M`: given `τ : ℝ` and `ε > 0`, there exists `η > 0` such that
whenever `x ∉ Sing(X)` and `dist y x < η * ‖X x‖`, we have
`dist (ϕ_s y) (ϕ_s x) < ε * ‖X (ϕ_s x)‖` for every `s ∈ [0, τ]`. -/
theorem exists_rescaled_step_radius
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ (singSet X)ᶜ, ∀ y : M, dist y x < η * ‖X x‖ →
      ∀ s ∈ Icc 0 τ,
        dist (vectorFieldFlow I X hX s y) (vectorFieldFlow I X hX s x) <
          ε * ‖X (vectorFieldFlow I X hX s x)‖ := by
  obtain ⟨L, hLpos, hlip, hspd⟩ := Dynamics.exists_flow_lipschitz_and_speed_bound (I := I) (M := M)
    X hX
  refine ⟨ε * Real.exp (-2 * L * τ), mul_pos hε (Real.exp_pos _), fun x _ y hy s hs ↦ ?_⟩
  have h1 := hlip s y x
  have h2 := (hspd s x).1
  rw [abs_of_nonneg hs.1] at h1 h2
  have hLs : Real.exp (L * s) ≤ Real.exp (L * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hLpos.le)
  have hneg : Real.exp (-L * τ) ≤ Real.exp (-L * s) :=
    Real.exp_le_exp.mpr (by nlinarith [hs.2])
  have hηx_nn : 0 ≤ ε * Real.exp (-2 * L * τ) * ‖X x‖ := by positivity
  rw [vectorFieldFlow_def]
  calc dist (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) s y)
        (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) s x)
      ≤ Real.exp (L * s) * dist y x := h1
    _ < Real.exp (L * s) * (ε * Real.exp (-2 * L * τ) * ‖X x‖) :=
        mul_lt_mul_of_pos_left hy (Real.exp_pos _)
    _ ≤ Real.exp (L * τ) * (ε * Real.exp (-2 * L * τ) * ‖X x‖) :=
        mul_le_mul_of_nonneg_right hLs hηx_nn
    _ = ε * (Real.exp (-L * τ) * ‖X x‖) := by
        have hexp : Real.exp (L * τ) * Real.exp (-2 * L * τ) = Real.exp (-L * τ) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc Real.exp (L * τ) * (ε * Real.exp (-2 * L * τ) * ‖X x‖)
            = ε * ((Real.exp (L * τ) * Real.exp (-2 * L * τ)) * ‖X x‖) := by ring
          _ = ε * (Real.exp (-L * τ) * ‖X x‖) := by rw [hexp]
    _ ≤ ε * (Real.exp (-L * s) * ‖X x‖) := by gcongr
    _ ≤ ε * ‖X (TauCeti.globalFlow X hX
          (TauCeti.isCompleteVectorField_of_compactSpace hX) s x)‖ :=
        mul_le_mul_of_nonneg_left h2 hε.le

private lemma flow_iterate_apply {Ω : Type*} [TopologicalSpace Ω] (ϕ : Flow ℝ Ω) (τ : ℝ)
    (k : ℕ) (z : Ω) : (ϕ τ)^[k] z = ϕ ((k : ℝ) * τ) z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((k : ℝ) * τ) τ, ϕ.map_add]

private lemma exists_nat_mul_add_eq_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {τ s : ℝ} (hτ : 0 < τ)
    (hs : s ∈ Icc 0 ((n : ℝ) * τ)) :
    ∃ k < n, ∃ u ∈ Icc 0 τ, (k : ℝ) * τ + u = s := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · refine ⟨n - 1, by omega, τ, ⟨hτ.le, le_rfl⟩, ?_⟩
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  · set k : ℕ := Nat.floor (s / τ)
    have hq_nn : 0 ≤ s / τ := div_nonneg hs.1 hτ.le
    have hfl_le : (k : ℝ) ≤ s / τ := Nat.floor_le hq_nn
    have hlt_fl : s / τ < (k : ℝ) + 1 := Nat.lt_floor_add_one (s / τ)
    have hk_lt_real : (k : ℝ) < (n : ℝ) := hfl_le.trans_lt ((div_lt_iff₀ hτ).mpr hlt)
    have hk_lt : k < n := by exact_mod_cast hk_lt_real
    have hkt_le : (k : ℝ) * τ ≤ s := (le_div_iff₀ hτ).mp hfl_le
    have hs_lt : s < ((k : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp hlt_fl
    refine ⟨k, hk_lt, s - (k : ℝ) * τ, ⟨by linarith, by linarith⟩, by ring⟩

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private lemma dynamicalCell_subset_rescaledBall1
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {τ ε η : ℝ} (hτ : 0 < τ)
    (hη : ∀ x ∈ (singSet X)ᶜ, ∀ y : M, dist y x < η * ‖X x‖ →
      ∀ s ∈ Icc 0 τ,
        dist (vectorFieldFlow I X hX s y) (vectorFieldFlow I X hX s x) <
          ε * ‖X (vectorFieldFlow I X hX s x)‖)
    {ξ : CountablePartition M}
    (hξdiam : ∀ z ∈ (singSet X)ᶜ, Metric.diam (ξ.cell z) < η * ‖X z‖)
    {n : ℕ} (hn : 1 ≤ n) {x : M} (hx : x ∈ (singSet X)ᶜ) :
    ξ.dynamicalCell (vectorFieldFlow I X hX τ) n x ⊆
      rescaledBall1 X (vectorFieldFlow I X hX) x ((n : ℝ) * τ) ε := by
  set ϕ : Flow ℝ M := vectorFieldFlow I X hX
  intro y hy
  rw [mem_rescaledBall1_iff]
  intro s hs
  obtain ⟨k, hk, u, hu, hku⟩ := exists_nat_mul_add_eq_of_mem_Icc hn hτ hs
  have hcell_mem : (ϕ τ)^[k] y ∈ ξ.cell ((ϕ τ)^[k] x) :=
    ξ.mapsTo_iterate_dynamicalCell (ϕ τ) hk x hy
  rw [flow_iterate_apply, flow_iterate_apply] at hcell_mem
  have hbd : Bornology.IsBounded (ξ.cell (ϕ ((k : ℝ) * τ) x)) :=
    isCompact_univ.isBounded.subset (Set.subset_univ _)
  have hdist_le : dist (ϕ ((k : ℝ) * τ) y) (ϕ ((k : ℝ) * τ) x) ≤
      Metric.diam (ξ.cell (ϕ ((k : ℝ) * τ) x)) :=
    Metric.dist_le_diam_of_mem hbd hcell_mem (ξ.mem_cell_self _)
  have hreg_k : ϕ ((k : ℝ) * τ) x ∈ (singSet X)ᶜ :=
    vectorFieldFlow_mem_compl_singSet hX hx ((k : ℝ) * τ)
  have hdist_lt : dist (ϕ ((k : ℝ) * τ) y) (ϕ ((k : ℝ) * τ) x) < η * ‖X (ϕ ((k : ℝ) * τ) x)‖ :=
    hdist_le.trans_lt (hξdiam _ hreg_k)
  have hstep := hη (ϕ ((k : ℝ) * τ) x) hreg_k (ϕ ((k : ℝ) * τ) y) hdist_lt u hu
  have hflow_y : ϕ u (ϕ ((k : ℝ) * τ) y) = ϕ s y := by
    rw [← ϕ.map_add, add_comm u ((k : ℝ) * τ), hku]
  have hflow_x : ϕ u (ϕ ((k : ℝ) * τ) x) = ϕ s x := by
    rw [← ϕ.map_add, add_comm u ((k : ℝ) * τ), hku]
  rw [hflow_y, hflow_x, dist_comm] at hstep
  exact hstep

private lemma exists_finset_cover_dynamicalCells {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Measurable T)
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) (n : ℕ)
    {G : Set Ω} (hGne : G.Nonempty) {r : ℝ}
    (hmeas : ∀ x ∈ G, Real.exp (-r) < μ.real (ξ.dynamicalCell T n x)) :
    ∃ F : Finset Ω, (F : Set Ω) ⊆ G ∧ (F.card : ℝ) < Real.exp r ∧
      G ⊆ ⋃ x ∈ F, ξ.dynamicalCell T n x := by
  classical
  let A : Set (Set Ω) := {C ∈ ξ.dynamicalCells T n | (C ∩ G).Nonempty}
  have hA_props : ∀ C ∈ A, MeasurableSet C ∧ Real.exp (-r) < μ.real C := by
    rintro C ⟨hCcells, ⟨x, hxy, hxG⟩⟩
    rw [CountablePartition.dynamicalCells_def] at hCcells
    obtain ⟨y, rfl⟩ := hCcells
    have hcell_eq : ξ.dynamicalCell T n y = ξ.dynamicalCell T n x :=
      (ξ.dynamicalCell_eq_iff T n y x).mpr hxy
    rw [hcell_eq]
    exact ⟨ξ.measurableSet_dynamicalCell hξ hT n x, hmeas x hxG⟩
  have hA_disj : A.PairwiseDisjoint id :=
    (ξ.dynamicalCells_pairwiseDisjoint T n).subset fun _ hC ↦ hC.1
  have hS_bound : ∀ S : Finset (Set Ω), (S : Set (Set Ω)) ⊆ A →
      (S.card : ℝ) * Real.exp (-r) ≤ 1 := by
    intro S hSA
    calc (S.card : ℝ) * Real.exp (-r)
        = ∑ _C ∈ S, Real.exp (-r) := by simp
      _ ≤ ∑ C ∈ S, μ.real C := Finset.sum_le_sum fun C hC ↦ (hA_props C (hSA hC)).2.le
      _ = μ.real (⋃ C ∈ S, C) :=
          (measureReal_biUnion_finset (hA_disj.subset hSA)
            fun C hC ↦ (hA_props C (hSA hC)).1).symm
      _ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hAfin : A.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨S, hSA, hScard⟩ := hinf.exists_subset_card_eq (Nat.floor (Real.exp r) + 1)
    have hle := hS_bound S hSA
    rw [hScard, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos r), one_mul] at hle
    have hgt : Real.exp r < ((Nat.floor (Real.exp r) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (Real.exp r)
    linarith
  let A_fin : Finset (Set Ω) := hAfin.toFinset
  have hA_ne : A_fin.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hGne
    refine ⟨ξ.dynamicalCell T n x₀, hAfin.mem_toFinset.mpr ?_⟩
    exact ⟨CountablePartition.dynamicalCells_def _ _ _ ▸ ⟨x₀, rfl⟩,
      ⟨x₀, ξ.mem_dynamicalCell_self T n x₀, hx₀⟩⟩
  have hA_sub : (A_fin : Set (Set Ω)) ⊆ A := fun C hC ↦ hAfin.mem_toFinset.mp hC
  have hA_card : (A_fin.card : ℝ) < Real.exp r := by
    have hstrict : (A_fin.card : ℝ) * Real.exp (-r) < 1 := by
      calc (A_fin.card : ℝ) * Real.exp (-r)
          = ∑ _C ∈ A_fin, Real.exp (-r) := by simp
        _ < ∑ C ∈ A_fin, μ.real C :=
            Finset.sum_lt_sum_of_nonempty hA_ne fun C hC ↦ (hA_props C (hA_sub hC)).2
        _ = μ.real (⋃ C ∈ A_fin, C) :=
            (measureReal_biUnion_finset (hA_disj.subset hA_sub)
              fun C hC ↦ (hA_props C (hA_sub hC)).1).symm
        _ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos r), one_mul] at hstrict
    exact hstrict
  let pick : A_fin → Ω := fun C ↦ (hAfin.mem_toFinset.mp C.2).2.choose
  let F : Finset Ω := A_fin.attach.image pick
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hAfin.mem_toFinset.mp C.2).2.choose_spec.2
  · have hcard_le : (F.card : ℝ) ≤ (A_fin.card : ℝ) := by
      have h1 : F.card ≤ A_fin.attach.card := Finset.card_image_le
      rw [Finset.card_attach] at h1
      exact_mod_cast h1
    exact hcard_le.trans_lt hA_card
  · intro y hy
    set C : Set Ω := ξ.dynamicalCell T n y
    have hC_mem : C ∈ A_fin :=
      hAfin.mem_toFinset.mpr
        ⟨CountablePartition.dynamicalCells_def _ _ _ ▸ ⟨y, rfl⟩,
          ⟨y, ξ.mem_dynamicalCell_self T n y, hy⟩⟩
    let x : Ω := pick ⟨C, hC_mem⟩
    have hxF : x ∈ F := Finset.mem_image.mpr ⟨⟨C, hC_mem⟩, Finset.mem_attach _ _, rfl⟩
    have hxC : x ∈ C := (hAfin.mem_toFinset.mp hC_mem).2.choose_spec.1
    have hcell_eq : ξ.dynamicalCell T n x = C :=
      ((ξ.dynamicalCell_eq_iff T n y x).mpr hxC).symm
    exact Set.mem_biUnion hxF (hcell_eq.symm ▸ ξ.mem_dynamicalCell_self T n y)

omit [IsRiemannianManifold I M] in
private lemma exists_good_birkhoff_set [MeasurableSpace M] [BorelSpace M]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ vectorFieldFlow I X hX t) μ)
    (hμsing : μ (singSet X) = 0) (f : C(M, ℝ)) {τ δ : ℝ} (hτ : 0 < τ) (hδ0 : 0 < δ) :
    ∃ B : Set M, MeasurableSet B ∧ B ⊆ (singSet X)ᶜ ∧ μ Bᶜ ≤ ENNReal.ofReal (δ / 3) ∧
      TendstoUniformlyOn
        (fun n : ℕ ↦ fun x : M ↦
          flowBirkhoffAverage (fun t : ℝ ↦ vectorFieldFlow I X hX t) f ((n : ℝ) * τ) x)
        (fun _ ↦ ∫ y, f y ∂μ) atTop B := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ : Flow ℝ M := vectorFieldFlow I X hX
  have hφ_meas : Measurable (Function.uncurry fun t : ℝ ↦ ϕ t) :=
    (ϕ.continuous continuous_fst continuous_snd).measurable
  have hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (ϕ t) μ μ := fun t _ ↦ hErg.1 t
  have hf_int : Integrable (fun x : M ↦ f x) μ :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x)
  have hBirk_cont : ∀ᵐ x ∂μ,
      Tendsto (fun T : ℝ ↦ flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f T x) atTop
        (𝓝 (∫ y, f y ∂μ)) :=
    (isErgodicSemiflow_of_isFamilyErgodic hErg).ae_tendsto_flowBirkhoffAverage_integral
      (fun x ↦ ϕ.map_zero_apply x)
      (fun s t _ _ x ↦ by rw [add_comm s t, ϕ.map_add])
      hφ_meas hφ_mp hf_int
  have hseq_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ) atTop atTop :=
    Tendsto.atTop_mul_const hτ tendsto_natCast_atTop_atTop
  have hBirk_disc : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ ↦ flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f ((n : ℝ) * τ) x) atTop
        (𝓝 (∫ y, f y ∂μ)) :=
    hBirk_cont.mono fun _ hx ↦ hx.comp hseq_atTop
  have hmeas_n : ∀ n : ℕ,
      AEStronglyMeasurable
        (fun x : M ↦ flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f ((n : ℝ) * τ) x) μ := fun n ↦
    ((integrable_flowOrbitalIntegral_of_nonneg hφ_meas hφ_mp hf_int
      (mul_nonneg (Nat.cast_nonneg n) hτ.le)).smul (((n : ℝ) * τ)⁻¹)).aestronglyMeasurable
  obtain ⟨t₁, ht₁_meas, ht₁_le, ht₁_unif⟩ :=
    tendstoUniformlyOn_of_ae_tendsto' (ε := ENNReal.ofReal (δ / 3)) hmeas_n hBirk_disc
      (ENNReal.ofReal_pos.mpr (by linarith))
  have hSing_meas : MeasurableSet (singSet X) := (isClosed_singSet hX).measurableSet
  refine ⟨t₁ᶜ ∩ (singSet X)ᶜ, ht₁_meas.compl.inter hSing_meas.compl, Set.inter_subset_right, ?_,
    ht₁_unif.mono Set.inter_subset_left⟩
  calc μ (t₁ᶜ ∩ (singSet X)ᶜ)ᶜ
      = μ (t₁ ∪ singSet X) := by rw [Set.compl_inter, compl_compl, compl_compl]
    _ ≤ μ t₁ + μ (singSet X) := measure_union_le _ _
    _ = μ t₁ := by rw [hμsing, add_zero]
    _ ≤ ENNReal.ofReal (δ / 3) := ht₁_le

omit [IsRiemannianManifold I M] in
private lemma exists_good_smb_set [MeasurableSpace M] [BorelSpace M]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {μ : Measure M} [IsProbabilityMeasure μ]
    {τ δ : ℝ} (hδ0 : 0 < δ)
    (hErgτ : Ergodic (vectorFieldFlow I X hX τ) μ)
    (hμsing : μ (singSet X) = 0)
    (ξ : CountablePartition M) (hξm : ξ.IsMeasurable)
    (hξfin : countablePartitionEntropy μ ξ < ⊤) :
    ∃ Btilde : Set M, MeasurableSet Btilde ∧ Btilde ⊆ (singSet X)ᶜ ∧
      μ Btildeᶜ ≤ ENNReal.ofReal (δ / 3) ∧
      (∀ x ∈ Btilde, ∀ n : ℕ, 0 < μ.real (ξ.dynamicalCell (vectorFieldFlow I X hX τ) n x)) ∧
      TendstoUniformlyOn
        (fun n : ℕ ↦ fun x : M ↦
          -(1 / (n : ℝ)) * Real.log (μ.real (ξ.dynamicalCell (vectorFieldFlow I X hX τ) n x)))
        (fun _ ↦ countableDynamicalEntropy (vectorFieldFlow I X hX τ) μ ξ) atTop Btilde := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ : Flow ℝ M := vectorFieldFlow I X hX
  have hT_meas : Measurable (ϕ τ) := (ϕ.continuous_toFun τ).measurable
  have hSMB := lemma_4_2_countable_smb hErgτ ξ hξm hξfin
  have hmeas_n : ∀ n : ℕ,
      AEStronglyMeasurable
        (fun x : M ↦ -(1 / (n : ℝ)) * Real.log (μ.real (ξ.dynamicalCell (ϕ τ) n x))) μ := by
    intro n
    have hfn_eq : (fun x : M ↦ -(1 / (n : ℝ)) * Real.log (μ.real (ξ.dynamicalCell (ϕ τ) n x))) =
        (fun k : ℕ ↦ -(1 / (n : ℝ)) * Real.log (μ.real ((ξ.dynamicalRefinement (ϕ τ) n).parts k))) ∘
          (ξ.dynamicalRefinement (ϕ τ) n).indexOf := by
      ext x
      rw [Function.comp_apply, ← ξ.cell_dynamicalRefinement (ϕ τ) n x, CountablePartition.cell_def]
    rw [hfn_eq]
    have hidx_meas : Measurable (ξ.dynamicalRefinement (ϕ τ) n).indexOf :=
      CountablePartition.measurable_indexOf (ξ.isMeasurable_dynamicalRefinement hξm hT_meas n)
    exact ((measurable_of_countable _).comp hidx_meas).aestronglyMeasurable
  obtain ⟨t₂, ht₂_meas, ht₂_le, ht₂_unif⟩ :=
    tendstoUniformlyOn_of_ae_tendsto' (ε := ENNReal.ofReal (δ / 3)) hmeas_n hSMB
      (ENNReal.ofReal_pos.mpr (by linarith))
  let Z : Set M := ⋃ (n : ℕ) (k : ℕ) (_ : μ ((ξ.dynamicalRefinement (ϕ τ) n).parts k) = 0),
    (ξ.dynamicalRefinement (ϕ τ) n).parts k
  have hZ_meas : MeasurableSet Z :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      (CountablePartition.isMeasurable_iff _).mp
        (ξ.isMeasurable_dynamicalRefinement hξm hT_meas n) k
  have hZ_null : μ Z = 0 :=
    measure_iUnion_null fun n ↦ measure_iUnion_null fun k ↦ measure_iUnion_null fun hk ↦ hk
  have hSing_meas : MeasurableSet (singSet X) := (isClosed_singSet hX).measurableSet
  refine ⟨t₂ᶜ ∩ (singSet X)ᶜ ∩ Zᶜ,
    (ht₂_meas.compl.inter hSing_meas.compl).inter hZ_meas.compl,
    Set.inter_subset_left.trans Set.inter_subset_right, ?_, ?_,
    ht₂_unif.mono (Set.inter_subset_left.trans Set.inter_subset_left)⟩
  · calc μ (t₂ᶜ ∩ (singSet X)ᶜ ∩ Zᶜ)ᶜ
        = μ ((t₂ ∪ singSet X) ∪ Z) := by
            rw [Set.compl_inter, Set.compl_inter, compl_compl, compl_compl, compl_compl]
      _ ≤ μ (t₂ ∪ singSet X) + μ Z := measure_union_le _ _
      _ ≤ (μ t₂ + μ (singSet X)) + μ Z := add_le_add (measure_union_le _ _) le_rfl
      _ = μ t₂ := by rw [hμsing, hZ_null, add_zero, add_zero]
      _ ≤ ENNReal.ofReal (δ / 3) := ht₂_le
  · intro x hx n
    have hnotZ : x ∉ Z := hx.2
    have hne : μ (ξ.dynamicalCell (ϕ τ) n x) ≠ 0 := by
      intro h0
      apply hnotZ
      rw [← ξ.cell_dynamicalRefinement (ϕ τ) n x, CountablePartition.cell_def] at h0
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨(ξ.dynamicalRefinement (ϕ τ) n).indexOf x,
        Set.mem_iUnion.mpr ⟨h0, (ξ.dynamicalRefinement (ϕ τ) n).mem_parts_indexOf x⟩⟩⟩
    rw [measureReal_def]
    exact ENNReal.toReal_pos hne (measure_ne_top μ _)

private lemma exists_mane_partition_for_step [MeasurableSpace M] [BorelSpace M]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hμsing : μ (singSet X) = 0)
    (hlog : Integrable (fun x ↦ Real.log ‖X x‖) μ) {η : ℝ} (hη : 0 < η) :
    ∃ ξ : CountablePartition M, ξ.IsMeasurable ∧ countablePartitionEntropy μ ξ < ⊤ ∧
      ∀ x ∈ (singSet X)ᶜ, Metric.diam (ξ.cell x) < η * ‖X x‖ := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hXcont : Continuous (fun x : M ↦ ‖X x‖) := continuous_norm_vectorField hX
  have hSing_meas : MeasurableSet (singSet X) := (isClosed_singSet hX).measurableSet
  let ρ : M → ℝ := fun x ↦ if x ∈ singSet X then 1 / 2 else min (1 / 2) ((η / 2) * ‖X x‖)
  have hρm : Measurable ρ :=
    Measurable.ite hSing_meas measurable_const
      (measurable_const.min (measurable_const.mul hXcont.measurable))
  have hρ0 : ∀ x : M, 0 < ρ x := by
    intro x
    dsimp only [ρ]
    split_ifs with hx
    · norm_num
    · exact lt_min (by norm_num)
        (mul_pos (half_pos hη) (norm_pos_iff.mpr (mem_compl_singSet_iff.mp hx)))
  have hρ1 : ∀ x : M, ρ x < 1 := by
    intro x
    dsimp only [ρ]
    split_ifs
    · norm_num
    · exact (min_le_left _ _).trans_lt (by norm_num)
  have hρ_log : Integrable (fun x : M ↦ Real.log (ρ x)) μ := by
    let g : M → ℝ := fun x ↦ min (Real.log (1 / 2)) (Real.log (η / 2) + Real.log ‖X x‖)
    have hg_int : Integrable g μ :=
      (integrable_const (Real.log (1 / 2))).inf ((integrable_const (Real.log (η / 2))).add hlog)
    have hReg_ae : ∀ᵐ x ∂μ, x ∈ (singSet X)ᶜ := by
      have hset : {a : M | ¬a ∈ (singSet X)ᶜ} = singSet X := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
      rw [ae_iff, hset]
      exact hμsing
    have hae : g =ᵐ[μ] fun x : M ↦ Real.log (ρ x) := by
      filter_upwards [hReg_ae] with x hx
      have hnot : x ∉ singSet X := hx
      have hxpos : 0 < ‖X x‖ := norm_pos_iff.mpr (mem_compl_singSet_iff.mp hx)
      have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
      have hprod_pos : 0 < (η / 2) * ‖X x‖ := mul_pos (half_pos hη) hxpos
      have hlog_min : Real.log (min (1 / 2) ((η / 2) * ‖X x‖)) =
          min (Real.log (1 / 2)) (Real.log ((η / 2) * ‖X x‖)) := by
        rcases le_total (1 / 2 : ℝ) ((η / 2) * ‖X x‖) with hle | hle
        · rw [min_eq_left hle, min_eq_left (Real.log_le_log hhalf_pos hle)]
        · rw [min_eq_right hle, min_eq_right (Real.log_le_log hprod_pos hle)]
      simp only [g, ρ, hnot, ↓reduceIte]
      rw [hlog_min, Real.log_mul (half_pos hη).ne' hxpos.ne']
    exact hg_int.congr hae
  obtain ⟨ξ, hξm, hξfin, hξdiam⟩ := lemma_4_1_mane_partition I μ hρm hρ0 hρ1 hρ_log
  refine ⟨ξ, hξm, hξfin, fun x hx ↦ ?_⟩
  have hnot : x ∉ singSet X := hx
  have hxpos : 0 < ‖X x‖ := norm_pos_iff.mpr (mem_compl_singSet_iff.mp hx)
  have hρ_le : ρ x ≤ (η / 2) * ‖X x‖ := by
    simp only [ρ, hnot, ↓reduceIte]
    exact min_le_right _ _
  exact (hξdiam x).trans_lt (hρ_le.trans_lt (by nlinarith))

/-- **Lemma 4.4 (`N_1^μ` Upper Bound)**: for a `C¹` vector field `X` on a compact boundaryless
smooth Riemannian manifold `M`, an ergodic flow-invariant Borel probability measure `μ` with
`μ (singSet X) = 0` and `log ‖X ·‖ ∈ L¹(μ)`, any `f : C(M, ℝ)`, and `δ ∈ (0, 1)`:
`⨆ ε > 0, limsup_{t → ∞} (1/t) log N_1^μ(δ, t, ε, X, f) ≤ h_μ(ϕ_1) + ∫ f dμ`. -/
theorem lemma_4_4_ball1_upper_bound [MeasurableSpace M] [BorelSpace M]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ vectorFieldFlow I X hX t) μ)
    (hμsing : μ (singSet X) = 0)
    (hlog : Integrable (fun x ↦ Real.log ‖X x‖) μ)
    (f : C(M, ℝ)) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    upperPressureLim (fun t ε ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ t ε f) ≤
      (kolmogorovSinaiEntropy (vectorFieldFlow I X hX 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal)
    := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ : Flow ℝ M := vectorFieldFlow I X hX
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := hδ.2
  obtain ⟨τ, hτ, hErgτ⟩ := exists_pos_ergodic_flow_time μ ϕ hErg
  obtain ⟨B, hB_meas, hB_reg, hBc_le, hB_unif⟩ :=
    exists_good_birkhoff_set hX hErg hμsing f hτ hδ0
  rw [upperPressureLim_def]
  refine iSup₂_le fun ε hε ↦ ?_
  have hε_pos : 0 < ε := hε
  rw [(lemma_4_3_time_discretization hX hμsing f hδ0 hτ hε_pos).1]
  obtain ⟨η, hη_pos, hη⟩ := exists_rescaled_step_radius hX τ hε_pos
  obtain ⟨ξ, hξm, hξfin, hξdiam⟩ := exists_mane_partition_for_step hX hμsing hlog hη_pos
  set h : ℝ := countableDynamicalEntropy (ϕ τ) μ ξ
  obtain ⟨Btilde, hBt_meas, _, hBtc_le, hBt_pos, hBt_unif⟩ :=
    exists_good_smb_set hX hδ0 hErgτ hμsing ξ hξm hξfin
  set G : Set M := B ∩ Btilde
  have hG_meas : MeasurableSet G := hB_meas.inter hBt_meas
  have hG_gt : ENNReal.ofReal (1 - δ) < μ G := by
    have hGc_le : μ Gᶜ ≤ ENNReal.ofReal (2 * δ / 3) := by
      calc μ Gᶜ = μ (Bᶜ ∪ Btildeᶜ) := by rw [Set.compl_inter]
        _ ≤ μ Bᶜ + μ Btildeᶜ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) := add_le_add hBc_le hBtc_le
        _ = ENNReal.ofReal (2 * δ / 3) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1
            ring
    by_contra hle
    push Not at hle
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - δ / 3) := by
      calc (1 : ℝ≥0∞) = μ G + μ Gᶜ := by rw [measure_add_measure_compl hG_meas, measure_univ]
        _ ≤ ENNReal.ofReal (1 - δ) + ENNReal.ofReal (2 * δ / 3) := add_le_add hle hGc_le
        _ = ENNReal.ofReal (1 - δ / 3) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1
            ring
    have hlt : ENNReal.ofReal (1 - δ / 3) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
    exact not_lt_of_ge h1 hlt
  have hGne : G.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hG_gt
    exact not_lt_of_ge zero_le hG_gt
  have hlim_le_h :
      limsup (fun n : ℕ ↦
        (((1 / ((n : ℝ) * τ)) * Real.log
          (rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) ε f) : ℝ) : EReal))
        atTop ≤ (((1 / τ) * h + ∫ x, f x ∂μ : ℝ) : EReal) := by
    refine ereal_le_of_forall_pos_add fun c hc ↦ ?_
    have hden_pos : 0 < 1 / τ + 1 := by positivity
    set σ : ℝ := c / (1 / τ + 1)
    have hσ_pos : 0 < σ := div_pos hc hden_pos
    have hσ_eq : (1 / τ + 1) * σ = c := mul_div_cancel₀ c hden_pos.ne'
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hB_unif σ hσ_pos)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hBt_unif σ hσ_pos)
    have hbound : ∀ᶠ n : ℕ in atTop,
        (((1 / ((n : ℝ) * τ)) * Real.log
          (rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) ε f) : ℝ) : EReal) ≤
        (((1 / τ) * h + ∫ x, f x ∂μ : ℝ) : EReal) + (c : EReal) := by
      filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn
      have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn)
      have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn)
      have hnge1 : 1 ≤ n := (le_max_right _ 1).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hnge1)
      have hnt_pos : 0 < (n : ℝ) * τ := mul_pos hn_pos hτ
      have hcell_gt : ∀ x ∈ G,
          Real.exp (-((n : ℝ) * (h + σ))) < μ.real (ξ.dynamicalCell (ϕ τ) n x) := by
        intro x hx
        have hdist := hN₂ n hn2 x hx.2
        rw [Real.dist_eq, abs_sub_comm] at hdist
        have hlt_smb :
            -(1 / (n : ℝ)) * Real.log (μ.real (ξ.dynamicalCell (ϕ τ) n x)) < h + σ := by
          linarith [(abs_lt.mp hdist).2]
        have hlog_gt :
            -((n : ℝ) * (h + σ)) < Real.log (μ.real (ξ.dynamicalCell (ϕ τ) n x)) := by
          have hmul := mul_lt_mul_of_pos_left hlt_smb hn_pos
          have hlhs :
              (n : ℝ) * (-(1 / (n : ℝ)) * Real.log (μ.real (ξ.dynamicalCell (ϕ τ) n x))) =
                -Real.log (μ.real (ξ.dynamicalCell (ϕ τ) n x)) := by
            field_simp [hn_pos.ne']
          linarith
        have hpos_cell : 0 < μ.real (ξ.dynamicalCell (ϕ τ) n x) := hBt_pos x hx.2 n
        calc Real.exp (-((n : ℝ) * (h + σ)))
            < Real.exp (Real.log (μ.real (ξ.dynamicalCell (ϕ τ) n x))) :=
              Real.exp_lt_exp.mpr hlog_gt
          _ = μ.real (ξ.dynamicalCell (ϕ τ) n x) := Real.exp_log hpos_cell
      obtain ⟨F, hFG, hFcard, hGcov⟩ := exists_finset_cover_dynamicalCells
        (ϕ.continuous_toFun τ).measurable hξm n hGne hcell_gt
      have hF_cov : F ∈ rescaledCoverFamily X (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) ε := by
        rw [mem_rescaledCoverFamily_iff]
        refine ⟨hFG.trans (Set.inter_subset_left.trans hB_reg), ?_⟩
        refine hG_gt.trans_le (measure_mono (hGcov.trans (Set.iUnion₂_mono fun x hxF ↦ ?_)))
        exact dynamicalCell_subset_rescaledBall1 hX hτ hη hξdiam hnge1 (hB_reg (hFG hxF).1)
      have hInf_pos :
          0 < rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) ε f :=
        (Real.exp_pos _).trans_le
          (exp_neg_norm_le_rescaledMetricSumInf hnt_pos.le ⟨F, hF_cov⟩ f)
      have hInf_le :
          rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) ε f ≤
            ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x)) := by
        rw [rescaledMetricSumInf_def]
        refine csInf_le ⟨0, ?_⟩ ⟨F, hF_cov, rfl⟩
        rintro _ ⟨H, _, rfl⟩
        exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      have hterm_le : ∀ x ∈ F,
          Real.exp (∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x)) ≤
            Real.exp (((n : ℝ) * τ) * ((∫ y, f y ∂μ) + σ)) := by
        intro x hxF
        apply Real.exp_le_exp.mpr
        have hdist := hN₁ n hn1 x (hFG hxF).1
        rw [Real.dist_eq, abs_sub_comm] at hdist
        have havg_lt : flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f ((n : ℝ) * τ) x <
            (∫ y, f y ∂μ) + σ := by
          linarith [(abs_lt.mp hdist).2]
        rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul] at havg_lt
        have hmul := mul_lt_mul_of_pos_left havg_lt hnt_pos
        rw [← mul_assoc, mul_inv_cancel₀ hnt_pos.ne', one_mul] at hmul
        exact hmul.le
      have hsum_le :
          rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) ε f ≤
            Real.exp ((n : ℝ) * (h + σ) + ((n : ℝ) * τ) * ((∫ y, f y ∂μ) + σ)) := by
        calc rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) ε f
            ≤ ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x)) := hInf_le
          _ ≤ ∑ _x ∈ F, Real.exp (((n : ℝ) * τ) * ((∫ y, f y ∂μ) + σ)) :=
              Finset.sum_le_sum hterm_le
          _ = (F.card : ℝ) * Real.exp (((n : ℝ) * τ) * ((∫ y, f y ∂μ) + σ)) := by simp
          _ ≤ Real.exp ((n : ℝ) * (h + σ)) *
                Real.exp (((n : ℝ) * τ) * ((∫ y, f y ∂μ) + σ)) :=
              mul_le_mul_of_nonneg_right hFcard.le (Real.exp_pos _).le
          _ = Real.exp ((n : ℝ) * (h + σ) + ((n : ℝ) * τ) * ((∫ y, f y ∂μ) + σ)) :=
              (Real.exp_add _ _).symm
      have hlog_le := Real.log_le_log hInf_pos hsum_le
      rw [Real.log_exp] at hlog_le
      have hreal_le :
          (1 / ((n : ℝ) * τ)) *
            Real.log (rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) ε f) ≤
          (1 / τ) * h + (∫ y, f y ∂μ) + c := by
        calc (1 / ((n : ℝ) * τ)) *
              Real.log (rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) ε f)
            ≤ (1 / ((n : ℝ) * τ)) *
                ((n : ℝ) * (h + σ) + ((n : ℝ) * τ) * ((∫ y, f y ∂μ) + σ)) :=
              mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hnt_pos.le)
          _ = (1 / τ) * h + (∫ y, f y ∂μ) + (1 / τ + 1) * σ := by
              field_simp [hn_pos.ne', hτ.ne']
              ring
          _ = (1 / τ) * h + (∫ y, f y ∂μ) + c := by rw [hσ_eq]
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr hreal_le
    exact (Filter.limsup_le_limsup hbound).trans_eq (Filter.limsup_const _)
  have hh_nn : 0 ≤ h := countableDynamicalEntropy_nonneg (hErg.1 τ) hξm hξfin
  have hks_enn : ENNReal.ofReal ((1 / τ) * h) ≤ kolmogorovSinaiEntropy (ϕ 1) μ := by
    calc ENNReal.ofReal ((1 / τ) * h)
        = ENNReal.ofReal (1 / τ) * ENNReal.ofReal h :=
          ENNReal.ofReal_mul (one_div_nonneg.mpr hτ.le)
      _ ≤ ENNReal.ofReal (1 / τ) * kolmogorovSinaiEntropy (ϕ τ) μ :=
          mul_le_mul_right
            (ofReal_countableDynamicalEntropy_le_kolmogorovSinaiEntropy (hErg.1 τ) hξm hξfin) _
      _ = ENNReal.ofReal (1 / τ) * (ENNReal.ofReal τ * kolmogorovSinaiEntropy (ϕ 1) μ) := by
          rw [kolmogorovSinaiEntropy_flow_apply ϕ μ hErg.1 τ, abs_of_pos hτ]
      _ = (ENNReal.ofReal (1 / τ) * ENNReal.ofReal τ) * kolmogorovSinaiEntropy (ϕ 1) μ :=
          (mul_assoc _ _ _).symm
      _ = kolmogorovSinaiEntropy (ϕ 1) μ := by
          rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hτ.le), one_div_mul_cancel hτ.ne',
            ENNReal.ofReal_one, one_mul]
  have hks_ereal : (((1 / τ) * h : ℝ) : EReal) ≤ (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal := by
    have h1 : ((ENNReal.ofReal ((1 / τ) * h) : ℝ≥0∞) : EReal) ≤
        (kolmogorovSinaiEntropy (ϕ 1) μ : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr hks_enn
    rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (one_div_nonneg.mpr hτ.le) hh_nn)] at h1
    exact h1
  calc limsup (fun n : ℕ ↦
        (((1 / ((n : ℝ) * τ)) * Real.log
          (rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) ε f) : ℝ) : EReal))
        atTop
      ≤ (((1 / τ) * h + ∫ x, f x ∂μ : ℝ) : EReal) := hlim_le_h
    _ = (((1 / τ) * h : ℝ) : EReal) + ((∫ x, f x ∂μ : ℝ) : EReal) := EReal.coe_add _ _
    _ ≤ (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal) :=
        add_le_add hks_ereal le_rfl

end KatokUpperBound

end Papers.arxiv_2510_27216
