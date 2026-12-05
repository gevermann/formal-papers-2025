module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Dufour, Tomas Prieto-Rumeau,
   "Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures
   of Deterministic Policies", arXiv:2512.17511, https://arxiv.org/abs/2512.17511. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17511.ExtremeOccupancy

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Module

/-!
# Existence of Extreme Constrained Occupancy Measures via Finite-Branch Restriction

This module proves Lemma 5.1 of Dufour–Prieto-Rumeau (`arXiv:2510.04808`), cited in the proof of
Theorem 4.4 of `arXiv:2512.17511`:
if `M` is uniformly `Δ`-absorbing, `α : Fin d → ℝ`, and `𝒪(r, α)` contains an occupancy measure
`μ₀` concentrated on the finite-branch union of graphs
`K̃ = {(x, a) ∈ X × A : ∃ i : Fin p, a = γ_i(x)}` (`p ≥ 1`) of deterministic stationary policies
`γ_0, ..., γ_{p-1} ∈ 𝔻`, then `𝒪(r, α)` admits at least one extreme point
`μ^α ∈ ext(𝒪(r, α))`.

The proof embeds `𝒪̃(r, α) = {μ ∈ 𝒪(r, α) | μ(K̃ᶜ) = 0}` linearly into the locally convex product
space `({E : Set (X × A) // MeasurableSet E} → ℝ)` of setwise evaluations, establishes uniform
tail domination with respect to the uniform chattering reference occupancy measure, deduces
compactness via Tychonoff's theorem and Lemma 2.9, applies the Krein–Milman theorem, and lifts
extremality from the face `𝒪̃(r, α)` to `𝒪(r, α)`.

## Main declarations

- `Papers.arxiv_2512_17511.exists_extremePoint_constrainedOccupancySet_of_supported`:
  existence of an extreme point in `ext(𝒪(r, α))` whenever `𝒪(r, α)` contains a measure supported
  on finitely many deterministic policy graphs.

## Source correspondence

- Section 4 (`\label{Main-theorem}`, line 761): Lemma 5.1 of `arXiv:2510.04808`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_17511

section SimpleUniformApproximation

/-- Uniform approximation of a bounded measurable real-valued function by a finite linear
combination of measurable indicator functions. -/
private lemma exists_simple_uniform_approx {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z : Ω, |f z| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (E : Fin m → Set Ω),
      (∀ i : Fin m, MeasurableSet (E i)) ∧
      ∀ z : Ω, |f z - ∑ i : Fin m, c i * (E i).indicator (fun _ ↦ (1 : ℝ)) z| ≤ δ := by
  classical
  let B' : ℝ := B + 1
  have hB'_pos : 0 < B' := by dsimp [B']; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B' / δ)
  let m : ℕ := N + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
  have hstep_le_δ : 2 * B' / (m : ℝ) ≤ δ := by
    have hlt_m : 2 * B' / δ < (m : ℝ) := by dsimp [m]; push_cast; linarith
    have hmul_le : 2 * B' ≤ δ * (m : ℝ) := by
      have h1 := (div_lt_iff₀ hδ).mp hlt_m
      linarith
    exact (div_le_iff₀ hm_pos).mpr hmul_le
  let pt : ℕ → ℝ := fun k ↦ -B' + 2 * B' * (k : ℝ) / (m : ℝ)
  have hpt_mono : StrictMono pt := by
    intro i j hij
    dsimp [pt]
    have hij_r : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hmul : 2 * B' * (i : ℝ) < 2 * B' * (j : ℝ) :=
      mul_lt_mul_of_pos_left hij_r (by positivity)
    exact add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right hmul hm_pos)
  have hcover : ∀ k ≤ m,
      (⋃ j ∈ Finset.range k, Ico (pt j) (pt (j + 1))) = Ico (pt 0) (pt k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ihr =>
      have hbi : (⋃ j ∈ Finset.range (r + 1), Ico (pt j) (pt (j + 1))) =
          (⋃ j ∈ Finset.range r, Ico (pt j) (pt (j + 1))) ∪ Ico (pt r) (pt (r + 1)) := by
        ext x
        simp only [mem_iUnion, Finset.mem_range, mem_union]
        exact ⟨fun ⟨k, hk_lt, hxk⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk_lt).elim
            (fun hlt ↦ Or.inl ⟨k, hlt, hxk⟩) (fun heq ↦ Or.inr (heq ▸ hxk)),
          fun h ↦ h.elim (fun ⟨k, hk_lt, hxk⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk_lt, hxk⟩)
            (fun hxr ↦ ⟨r, Nat.lt_succ_self r, hxr⟩)⟩
      rw [hbi, ihr (Nat.le_of_succ_le hk)]
      exact Ico_union_Ico_eq_Ico (hpt_mono.monotone (Nat.zero_le r))
        (hpt_mono (Nat.lt_succ_self r)).le
  let E : Fin m → Set Ω := fun i ↦ f ⁻¹' Ico (pt i.1) (pt (i.1 + 1))
  let c : Fin m → ℝ := fun i ↦ pt i.1
  have hE_meas : ∀ i : Fin m, MeasurableSet (E i) := fun i ↦ measurableSet_Ico.preimage hf
  refine ⟨m, c, E, hE_meas, fun z ↦ ?_⟩
  have hfz_mem : f z ∈ Ico (pt 0) (pt m) := by
    have habs := abs_le.mp (hB z)
    have h0 : pt 0 = -B' := by simp [pt]
    have hm_eq : pt m = B' := by
      dsimp [pt]
      field_simp [hm_pos.ne']
      ring
    rw [h0, hm_eq, mem_Ico]
    exact ⟨by dsimp [B']; linarith, by dsimp [B']; linarith⟩
  rw [← hcover m le_rfl, mem_iUnion₂] at hfz_mem
  obtain ⟨k, hk_range, hzk⟩ := hfz_mem
  let i₀ : Fin m := ⟨k, Finset.mem_range.mp hk_range⟩
  have hzi₀ : z ∈ E i₀ := hzk
  have hdisj : ∀ i : Fin m, i ≠ i₀ → z ∉ E i := by
    intro i hne hzi
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : pt (i.1 + 1) ≤ pt i₀.1 := hpt_mono.monotone (Nat.succ_le_of_lt hlt)
      exact not_lt_of_ge (hle.trans hzi₀.1) hzi.2
    · have hle : pt (i₀.1 + 1) ≤ pt i.1 := hpt_mono.monotone (Nat.succ_le_of_lt hgt)
      exact not_lt_of_ge (hle.trans hzi.1) hzi₀.2
  have hsum_eq : (∑ i : Fin m, c i * (E i).indicator (fun _ ↦ (1 : ℝ)) z) = c i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp [hzi₀]
    · intro i _ hne
      simp [hdisj i hne]
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  rw [hsum_eq, abs_le]
  have hlo : c i₀ ≤ f z := hzi₀.1
  have hhi : f z < pt (i₀.1 + 1) := hzi₀.2
  have hdiff : pt (i₀.1 + 1) - c i₀ = 2 * B' / (m : ℝ) := by
    dsimp [pt, c]
    push_cast
    field_simp [hm_pos.ne']
    ring
  exact ⟨by linarith, by linarith⟩

private lemma signedIntegral_toSignedMeasure_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Measure Ω) [IsFiniteMeasure ξ] (f : Ω → ℝ) :
    signedIntegral ξ.toSignedMeasure f = ∫ z, f z ∂ξ := by
  have hnn : (0 : SignedMeasure Ω) ≤ ξ.toSignedMeasure :=
    VectorMeasure.le_iff.mpr fun s hs ↦ by
      simp [Measure.toSignedMeasure_apply, hs, Measure.real_def, ENNReal.toReal_nonneg]
  rw [signedIntegral_def, toSignedMeasure_posPart_eq_measure,
    jordan_negPart_eq_zero_of_nonneg hnn, integral_zero_measure, sub_zero]

private lemma abs_signedIntegral_sub_simple_le {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Measure Ω) [IsFiniteMeasure ξ] {C : ℝ} (hC : (ξ Set.univ).toReal ≤ C)
    {f : Ω → ℝ} (hf_int : Integrable f ξ)
    {m : ℕ} {c : Fin m → ℝ} {E : Fin m → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (happrox : ∀ z : Ω, |f z - ∑ i : Fin m, c i * (E i).indicator (fun _ ↦ (1 : ℝ)) z| ≤ δ) :
    |signedIntegral ξ.toSignedMeasure f - ∑ i : Fin m, c i * ξ.toSignedMeasure (E i)| ≤
      δ * C := by
  let term : Fin m → Ω → ℝ := fun i z ↦ c i * (E i).indicator (fun _ ↦ (1 : ℝ)) z
  have hterm_int : ∀ i : Fin m, Integrable (term i) ξ := fun i ↦
    ((integrable_const (1 : ℝ)).indicator (hE i)).const_mul (c i)
  have hsum_int_val : ∀ I : Finset (Fin m),
      Integrable (fun z ↦ ∑ i ∈ I, term i z) ξ ∧
      (∫ z, (∑ i ∈ I, term i z) ∂ξ) = ∑ i ∈ I, ∫ z, term i z ∂ξ := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | insert a I ha ih =>
      have hfn : (fun z ↦ ∑ i ∈ insert a I, term i z) =
          fun z ↦ term a z + ∑ i ∈ I, term i z := by
        funext z
        exact Finset.sum_insert ha
      rw [hfn]
      refine ⟨(hterm_int a).add ih.1, ?_⟩
      rw [integral_add (hterm_int a) ih.1, ih.2, Finset.sum_insert ha]
  let g : Ω → ℝ := fun z ↦ ∑ i : Fin m, term i z
  have hg_int : Integrable g ξ := (hsum_int_val Finset.univ).1
  have hg_integral : ∫ z, g z ∂ξ = ∑ i : Fin m, c i * ξ.toSignedMeasure (E i) := by
    dsimp [g]
    rw [(hsum_int_val Finset.univ).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [term]
    rw [integral_const_mul, integral_indicator_const _ (hE i), smul_eq_mul, mul_one]
    simp [hE i]
  rw [signedIntegral_toSignedMeasure_eq_integral, ← hg_integral, ← integral_sub hf_int hg_int]
  calc
    |∫ z, (f z - g z) ∂ξ| = ‖∫ z, (f z - g z) ∂ξ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖f z - g z‖ ∂ξ := norm_integral_le_integral_norm _
    _ ≤ ∫ _z, δ ∂ξ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const δ)
          (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact happrox z
    _ = (ξ Set.univ).toReal * δ := by
        rw [integral_const, Measure.real_def, smul_eq_mul]
    _ ≤ δ * C := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hC hδ0

end SimpleUniformApproximation

section RestrictedExtreme

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

private noncomputable def uniformChatteringPolicy (M : AbsorbingMDP X A d) {p : ℕ} (hp : 0 < p)
    (γ : Fin p → DeterministicPolicy M) : ChatteringPolicy M p where
  selectors := γ
  weights := fun _ _ ↦ 1 / (p : ℝ)
  measurable_weights := measurable_const
  weights_mem_simplex _ := by
    have hp_r : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hp_r]

private lemma exists_stationary_le_uniformChattering [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsAbsorbing M) {p : ℕ} (hp : 0 < p)
    (γ : Fin p → DeterministicPolicy M)
    {μ : SignedMeasure (X × A)} (hμO : μ ∈ signedOccupancySet hM)
    (hμ_supp : μ {q : X × A | ∃ i : Fin p, q.2 = (γ i).selector q.1}ᶜ = 0) :
    ∃ φ : StationaryPolicy M,
      signedOccupancyOf hM φ.toPolicy = μ ∧
      ∀ (x : X) {s : Set A}, MeasurableSet s →
        φ.kernel x s ≤ (p : ℝ≥0∞) * (uniformChatteringPolicy M hp γ).kernel x s := by
  classical
  let K_tilde : Set (X × A) := {q : X × A | ∃ i : Fin p, q.2 = (γ i).selector q.1}
  have hK_meas : MeasurableSet K_tilde := by
    have heq : K_tilde = ⋃ i : Fin p, {q : X × A | (γ i).selector q.1 = q.2} := by
      ext q; simp only [K_tilde, mem_ofPred_eq, mem_iUnion]; exact exists_congr fun _ ↦ eq_comm
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦
      measurableSet_eq_fun ((γ i).measurable.comp measurable_fst) measurable_snd
  obtain ⟨π, hμ_pi⟩ := hμO
  obtain ⟨_, ⟨φ₀, rfl⟩, hφ₀_eq⟩ := (occupancySet_eq_stationary hM).symm.subset ⟨π, rfl⟩
  let _ : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM π
  let _ : IsFiniteMeasure (occupancyMeasure M φ₀.toPolicy) :=
    isFiniteMeasure_occupancyMeasure hM φ₀.toPolicy
  have hμ_pi' : (occupancyMeasure M π).toSignedMeasure = μ := hμ_pi
  have hφ₀_null : occupancyMeasure M φ₀.toPolicy K_tildeᶜ = 0 := by
    rw [hφ₀_eq]
    have hsupp_eq : μ K_tildeᶜ = 0 := hμ_supp
    rw [← hμ_pi', Measure.toSignedMeasure_apply, Measure.real_def] at hsupp_eq
    simp only [hK_meas.compl, ↓reduceIte] at hsupp_eq
    exact ((ENNReal.toReal_eq_zero_iff _).mp hsupp_eq).resolve_right (measure_ne_top _ _)
  let g_null : X → ℝ≥0∞ := fun x ↦ φ₀.kernel x (Prod.mk x ⁻¹' K_tildeᶜ)
  have hg_meas : Measurable g_null := φ₀.kernel.measurable_kernel_prodMk_left hK_meas.compl
  let N : Set X := {x : X | g_null x ≠ 0}
  have hN_meas : MeasurableSet N := (measurableSet_singleton 0).compl.preimage hg_meas
  have hN_null : (occupancyMeasure M φ₀.toPolicy).fst N = 0 := by
    have hlint : ∫⁻ x : X, g_null x ∂(occupancyMeasure M φ₀.toPolicy).fst = 0 := by
      rw [← Measure.compProd_apply hK_meas.compl, ← occupancyMeasure_stationary_eq_compProd hM φ₀]
      exact hφ₀_null
    exact ae_iff.mp ((lintegral_eq_zero_iff hg_meas).mp hlint)
  let Φ_u := uniformChatteringPolicy M hp γ
  let φ : StationaryPolicy M :=
    { kernel := Kernel.piecewise hN_meas Φ_u.kernel φ₀.kernel
      isMarkovKernel := by
        have : IsMarkovKernel Φ_u.kernel := Φ_u.toStationaryPolicy.isMarkovKernel
        infer_instance
      admissible := fun x ↦ by
        rw [Kernel.piecewise_apply]
        split_ifs
        · exact Φ_u.toStationaryPolicy.admissible x
        · exact φ₀.admissible x }
  have hae_eq : ∀ᵐ x ∂(occupancyMeasure M φ₀.toPolicy).fst, φ.kernel x = φ₀.kernel x := by
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hxN
    have hxN' : x ∉ N := hxN
    simp [φ, Kernel.piecewise_apply, hxN']
  have hocc_eq := occupancyMeasure_stationary_eq_of_ae_eq hM φ₀ φ hae_eq
  let _ : IsFiniteMeasure (occupancyMeasure M φ.toPolicy) :=
    isFiniteMeasure_occupancyMeasure hM φ.toPolicy
  refine ⟨φ, ?_, fun x s hs ↦ ?_⟩
  · ext B hB
    rw [← hμ_pi', signedOccupancyOf_def, Measure.toSignedMeasure_apply,
      Measure.toSignedMeasure_apply, hocc_eq, hφ₀_eq]
  · dsimp [φ]
    rw [Kernel.piecewise_apply]
    split_ifs with hxN
    · have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := Nat.one_le_cast.mpr hp
      exact le_mul_of_one_le_left' hp1
    · have hx0 : φ₀.kernel x (Prod.mk x ⁻¹' K_tildeᶜ) = 0 := by
        simpa [N, g_null] using hxN
      let F_x : Set A := ⋃ i : Fin p, {(γ i).selector x}
      have hFx_meas : MeasurableSet F_x :=
        MeasurableSet.iUnion fun i ↦ measurableSet_singleton _
      have hFx_compl : F_xᶜ = Prod.mk x ⁻¹' K_tildeᶜ := by
        ext a
        simp only [F_x, K_tilde, mem_compl_iff, mem_iUnion, mem_singleton_iff, mem_preimage,
          mem_ofPred_eq]
      have hFx0 : φ₀.kernel x F_xᶜ = 0 := by rwa [hFx_compl]
      have hdisj : Disjoint (s ∩ F_x) (s ∩ F_xᶜ) :=
        Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
      have hs_eq : φ₀.kernel x s = φ₀.kernel x (s ∩ F_x) := by
        conv_lhs => rw [← inter_union_compl s F_x]
        rw [measure_union hdisj (hs.inter hFx_meas.compl),
          measure_mono_null inter_subset_right hFx0, add_zero]
      have hbi : s ∩ F_x = ⋃ i : Fin p, (s ∩ {(γ i).selector x}) := by
        ext a
        simp only [F_x, mem_inter_iff, mem_iUnion, mem_singleton_iff]
        exact ⟨fun ⟨hsa, i, hia⟩ ↦ ⟨i, hsa, hia⟩, fun ⟨i, hsa, hia⟩ ↦ ⟨hsa, i, hia⟩⟩
      rw [hs_eq, hbi]
      have hle_sum : φ₀.kernel x (⋃ i : Fin p, (s ∩ {(γ i).selector x})) ≤
          ∑ i : Fin p, φ₀.kernel x (s ∩ {(γ i).selector x}) :=
        measure_iUnion_fintype_le (φ₀.kernel x) fun i ↦ s ∩ {(γ i).selector x}
      refine hle_sum.trans ?_
      rw [Φ_u.kernel_apply x hs, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hp_r_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      have hp_cancel : (p : ℝ≥0∞) * ENNReal.ofReal (1 / (p : ℝ)) = 1 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg p),
          mul_one_div_cancel hp_r_pos.ne', ENNReal.ofReal_one]
      dsimp [Φ_u, uniformChatteringPolicy]
      rw [← mul_assoc, hp_cancel, one_mul]
      by_cases hmem : (γ i).selector x ∈ s
      · rw [Set.indicator_of_mem hmem, Pi.one_apply]
        exact prob_le_one
      · have hempty : s ∩ {(γ i).selector x} = ∅ := by
          ext a
          simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
          rintro ⟨ha, rfl⟩
          exact hmem ha
        simp [hempty, hmem]

private lemma restricted_uniform_tail_domination [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M) {p : ℕ} (hp : 0 < p)
    (γ : Fin p → DeterministicPolicy M) {ε : ℝ} (hε : 0 < ε) :
    ∃ K_ε : ℝ, 0 ≤ K_ε ∧
      ∀ {μ : SignedMeasure (X × A)},
        μ ∈ signedOccupancySet hM.1 →
        μ {q : X × A | ∃ i : Fin p, q.2 = (γ i).selector q.1}ᶜ = 0 →
        ∀ {Γ : Set (X × A)}, MeasurableSet Γ →
          μ Γ ≤ K_ε * (occupancyMeasure M (uniformChatteringPolicy M hp γ).toPolicy Γ).toReal +
            ε / 2 := by
  let Φ_u := uniformChatteringPolicy M hp γ
  let _ : IsMarkovKernel Φ_u.kernel := Φ_u.toStationaryPolicy.isMarkovKernel
  let μ_ref := occupancyMeasure M Φ_u.toPolicy
  let _ : IsFiniteMeasure μ_ref := isFiniteMeasure_occupancyMeasure hM.1 Φ_u.toPolicy
  have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  have htend := hM.2.eventually (gt_mem_nhds hε2_pos)
  rw [Filter.eventually_atTop] at htend
  obtain ⟨N, hN⟩ := htend
  have htail_sup : (⨆ π : Policy M,
      ∑' t : ℕ, strategicMeasure M π {ω | ((N + t : ℕ) : ℕ∞) < absorbingTime M ω}) ≤
      ENNReal.ofReal (ε / 2) := (hN N le_rfl).le
  refine ⟨(p : ℝ) ^ N, by positivity, fun {μ} hμO hμ_supp {Γ} hΓ ↦ ?_⟩
  obtain ⟨φ, hφ_occ, hφ_dom⟩ := exists_stationary_le_uniformChattering hM.1 hp γ hμO hμ_supp
  let _ : IsFiniteMeasure (occupancyMeasure M φ.toPolicy) :=
    isFiniteMeasure_occupancyMeasure hM.1 φ.toPolicy
  obtain ⟨α_φ, hα_φ0, hα_φ_succ, hα_φ_traj⟩ := stationary_restrict_map_eq_compProd M φ
  obtain ⟨α_u, hα_u0, hα_u_succ, hα_u_traj⟩ :=
    stationary_restrict_map_eq_compProd M Φ_u.toStationaryPolicy
  have hα_φ_fin : ∀ t : ℕ, IsFiniteMeasure (α_φ t) := by
    intro t
    induction t with
    | zero => rw [hα_φ0]; infer_instance
    | succ n _ => rw [hα_φ_succ n]; infer_instance
  have hα_u_fin : ∀ t : ℕ, IsFiniteMeasure (α_u t) := by
    intro t
    induction t with
    | zero => rw [hα_u0]; infer_instance
    | succ n _ => rw [hα_u_succ n]; infer_instance
  have hstep_dom : ∀ t : ℕ,
      α_φ t ≤ ((p : ℝ≥0∞) ^ t) • α_u t ∧
        (α_φ t ⊗ₘ φ.kernel) ≤ ((p : ℝ≥0∞) ^ (t + 1)) • (α_u t ⊗ₘ Φ_u.kernel) := by
    intro t
    induction t with
    | zero =>
      let _ : IsFiniteMeasure (α_φ 0) := hα_φ_fin 0
      let _ : IsFiniteMeasure (α_u 0) := hα_u_fin 0
      have h0_le : α_φ 0 ≤ ((p : ℝ≥0∞) ^ 0) • α_u 0 := by simp [hα_φ0, hα_u0]
      refine ⟨h0_le, Measure.le_iff.mpr fun S hS ↦ ?_⟩
      simp only [zero_add, pow_one, Measure.compProd_apply hS, smul_apply, smul_eq_mul,
        hα_φ0, hα_u0]
      rw [← lintegral_const_mul _ (Φ_u.kernel.measurable_kernel_prodMk_left hS)]
      exact lintegral_mono fun x ↦ hφ_dom x (hS.preimage measurable_prodMk_left)
    | succ n ihn =>
      let _ : IsFiniteMeasure (α_φ n) := hα_φ_fin n
      let _ : IsFiniteMeasure (α_u n) := hα_u_fin n
      let _ : IsFiniteMeasure (α_φ (n + 1)) := hα_φ_fin (n + 1)
      let _ : IsFiniteMeasure (α_u (n + 1)) := hα_u_fin (n + 1)
      have h_state : α_φ (n + 1) ≤ ((p : ℝ≥0∞) ^ (n + 1)) • α_u (n + 1) := by
        refine Measure.le_iff.mpr fun B hB ↦ ?_
        have hB' := hB.inter M.measurableSet_absorbingSet.compl
        rw [hα_φ_succ n, hα_u_succ n, Measure.restrict_apply hB, smul_apply, smul_eq_mul,
          Measure.restrict_apply hB, Measure.bind_apply hB' M.transition.aemeasurable,
          Measure.bind_apply hB' M.transition.aemeasurable]
        change ∫⁻ q, M.transition q (B ∩ M.absorbingSetᶜ) ∂(α_φ n ⊗ₘ φ.kernel) ≤ _
        calc
          ∫⁻ q, M.transition q (B ∩ M.absorbingSetᶜ) ∂(α_φ n ⊗ₘ φ.kernel)
            ≤ ∫⁻ q, M.transition q (B ∩ M.absorbingSetᶜ)
                ∂(((p : ℝ≥0∞) ^ (n + 1)) • (α_u n ⊗ₘ Φ_u.toStationaryPolicy.kernel)) :=
              lintegral_mono' ihn.2 le_rfl
          _ = ((p : ℝ≥0∞) ^ (n + 1)) *
                ∫⁻ q, M.transition q (B ∩ M.absorbingSetᶜ)
                  ∂(α_u n ⊗ₘ Φ_u.toStationaryPolicy.kernel) := by
              rw [lintegral_smul_measure, smul_eq_mul]
      refine ⟨h_state, Measure.le_iff.mpr fun S hS ↦ ?_⟩
      rw [Measure.compProd_apply hS, smul_apply, smul_eq_mul, Measure.compProd_apply hS]
      calc
        ∫⁻ x, φ.kernel x (Prod.mk x ⁻¹' S) ∂α_φ (n + 1)
          ≤ ∫⁻ x, (p : ℝ≥0∞) * Φ_u.kernel x (Prod.mk x ⁻¹' S) ∂α_φ (n + 1) :=
            lintegral_mono fun x ↦ hφ_dom x (hS.preimage measurable_prodMk_left)
        _ ≤ ∫⁻ x, (p : ℝ≥0∞) * Φ_u.kernel x (Prod.mk x ⁻¹' S)
              ∂(((p : ℝ≥0∞) ^ (n + 1)) • α_u (n + 1)) :=
            lintegral_mono' h_state le_rfl
        _ = ((p : ℝ≥0∞) ^ (n + 2)) * ∫⁻ x, Φ_u.kernel x (Prod.mk x ⁻¹' S) ∂α_u (n + 1) := by
            rw [lintegral_smul_measure, smul_eq_mul,
              lintegral_const_mul _ (Φ_u.kernel.measurable_kernel_prodMk_left hS), pow_succ]
            ring
  let f_φ : ℕ → ℝ≥0∞ := fun t ↦
    strategicMeasure M φ.toPolicy ({ω | (t : ℕ∞) < absorbingTime M ω} ∩ (fun ω ↦ ω t) ⁻¹' Γ)
  have hsplit : occupancyMeasure M φ.toPolicy Γ =
      (∑ t ∈ Finset.range N, f_φ t) + ∑' t : ℕ, f_φ (N + t) := by
    rw [occupancyMeasure_apply M φ.toPolicy hΓ]
    simp_rw [Nat.add_comm N]
    exact (Summable.sum_add_tsum_nat_add' (k := N) (f := f_φ) CompleteLattice.summable).symm
  have hhead : ∑ t ∈ Finset.range N, f_φ t ≤ ((p : ℝ≥0∞) ^ N) * μ_ref Γ := by
    let f_u : ℕ → ℝ≥0∞ := fun t ↦
      strategicMeasure M Φ_u.toPolicy
        ({ω | (t : ℕ∞) < absorbingTime M ω} ∩ (fun ω ↦ ω t) ⁻¹' Γ)
    have hterm_le : ∀ t ∈ Finset.range N, f_φ t ≤ ((p : ℝ≥0∞) ^ N) * f_u t := by
      intro t ht
      have htN : t + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := Nat.one_le_cast.mpr hp
      have hpow_le : (p : ℝ≥0∞) ^ (t + 1) ≤ (p : ℝ≥0∞) ^ N := pow_le_pow_right' hp1 htN
      have ht_φ := congrArg (fun ξ : Measure (X × A) ↦ ξ Γ) (hα_φ_traj t)
      have ht_u := congrArg (fun ξ : Measure (X × A) ↦ ξ Γ) (hα_u_traj t)
      rw [Measure.map_apply (measurable_pi_apply t) hΓ,
        Measure.restrict_apply (hΓ.preimage (measurable_pi_apply t)), Set.inter_comm] at ht_φ ht_u
      change f_φ t = (α_φ t ⊗ₘ φ.kernel) Γ at ht_φ
      change f_u t = (α_u t ⊗ₘ Φ_u.kernel) Γ at ht_u
      rw [ht_φ, ht_u]
      calc
        (α_φ t ⊗ₘ φ.kernel) Γ ≤ (((p : ℝ≥0∞) ^ (t + 1)) • (α_u t ⊗ₘ Φ_u.kernel)) Γ :=
          Measure.le_iff.mp (hstep_dom t).2 Γ hΓ
        _ = ((p : ℝ≥0∞) ^ (t + 1)) * (α_u t ⊗ₘ Φ_u.kernel) Γ := by simp
        _ ≤ ((p : ℝ≥0∞) ^ N) * (α_u t ⊗ₘ Φ_u.kernel) Γ := mul_le_mul' hpow_le le_rfl
    calc
      ∑ t ∈ Finset.range N, f_φ t ≤ ∑ t ∈ Finset.range N, ((p : ℝ≥0∞) ^ N) * f_u t :=
        Finset.sum_le_sum hterm_le
      _ = ((p : ℝ≥0∞) ^ N) * ∑ t ∈ Finset.range N, f_u t := (Finset.mul_sum _ _ _).symm
      _ ≤ ((p : ℝ≥0∞) ^ N) * μ_ref Γ := by
        refine mul_le_mul' le_rfl ?_
        rw [occupancyMeasure_apply M Φ_u.toPolicy hΓ]
        exact Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
          CompleteLattice.summable
  have htail : ∑' t : ℕ, f_φ (N + t) ≤ ENNReal.ofReal (ε / 2) := by
    have hle_full : ∑' t : ℕ, f_φ (N + t) ≤
        ∑' t : ℕ, strategicMeasure M φ.toPolicy
          {ω | ((N + t : ℕ) : ℕ∞) < absorbingTime M ω} :=
      Summable.tsum_le_tsum (fun t ↦ measure_mono inter_subset_left)
        CompleteLattice.summable CompleteLattice.summable
    have hle_sup : (∑' t : ℕ, strategicMeasure M φ.toPolicy
        {ω | ((N + t : ℕ) : ℕ∞) < absorbingTime M ω}) ≤
        ⨆ π : Policy M, ∑' t : ℕ,
          strategicMeasure M π {ω | ((N + t : ℕ) : ℕ∞) < absorbingTime M ω} :=
      le_iSup (fun π : Policy M ↦
        ∑' t : ℕ, strategicMeasure M π {ω | ((N + t : ℕ) : ℕ∞) < absorbingTime M ω}) φ.toPolicy
    exact hle_full.trans (hle_sup.trans htail_sup)
  have htot : occupancyMeasure M φ.toPolicy Γ ≤
      ((p : ℝ≥0∞) ^ N) * μ_ref Γ + ENNReal.ofReal (ε / 2) := by
    rw [hsplit]
    exact add_le_add hhead htail
  have hfin_rhs : ((p : ℝ≥0∞) ^ N) * μ_ref Γ + ENNReal.ofReal (ε / 2) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)) (measure_ne_top _ _),
       ENNReal.ofReal_ne_top⟩
  have htoReal := ENNReal.toReal_mono hfin_rhs htot
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (half_pos hε).le] at htoReal
  rw [← hφ_occ, signedOccupancyOf_def]
  simpa [Measure.toSignedMeasure_apply, hΓ, Measure.real_def] using htoReal

/-- **Lemma 5.1 of Dufour–Prieto-Rumeau (`arXiv:2510.04808`)**: if `M` is uniformly `Δ`-absorbing,
`α : Fin d → ℝ`, and `𝒪(r, α)` contains an occupancy measure `μ₀` supported on the graphs of
`p ≥ 1` deterministic stationary policies `γ_0, ..., γ_{p-1} ∈ 𝔻`, then `𝒪(r, α)` admits at least
one extreme point `μ^α ∈ ext(𝒪(r, α))`. -/
theorem exists_extremePoint_constrainedOccupancySet_of_supported [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M)
    (α : Fin d → ℝ) {p : ℕ} (hp : 0 < p) (γ : Fin p → DeterministicPolicy M)
    (μ₀ : SignedMeasure (X × A))
    (hμ₀ : μ₀ ∈ constrainedOccupancySet hM.1 α)
    (hμ₀_supp : μ₀ {q : X × A | ∃ i : Fin p, q.2 = (γ i).selector q.1}ᶜ = 0) :
    (extremePoints ℝ (constrainedOccupancySet hM.1 α)).Nonempty := by
  classical
  let K_tilde : Set (X × A) := {q : X × A | ∃ i : Fin p, q.2 = (γ i).selector q.1}
  have hK_meas : MeasurableSet K_tilde := by
    have heq : K_tilde = ⋃ i : Fin p, {q : X × A | (γ i).selector q.1 = q.2} := by
      ext q; simp only [K_tilde, mem_ofPred_eq, mem_iUnion]; exact exists_congr fun _ ↦ eq_comm
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦
      measurableSet_eq_fun ((γ i).measurable.comp measurable_fst) measurable_snd
  let S_restr : Set (SignedMeasure (X × A)) :=
    {μ ∈ constrainedOccupancySet hM.1 α | μ K_tildeᶜ = 0}
  have hS_ext : IsExtreme ℝ (constrainedOccupancySet hM.1 α) S_restr := by
    refine ⟨fun _ h ↦ h.1, ?_⟩
    rintro μ₁ hμ₁ μ₂ hμ₂ μ ⟨_, hμ0⟩ ⟨a, b, ha, hb, hab, rfl⟩
    have h1_nn : 0 ≤ μ₁ K_tildeᶜ :=
      VectorMeasure.le_iff.mp (signedOccupancy_nonneg hμ₁.1) K_tildeᶜ hK_meas.compl
    have h2_nn : 0 ≤ μ₂ K_tildeᶜ :=
      VectorMeasure.le_iff.mp (signedOccupancy_nonneg hμ₂.1) K_tildeᶜ hK_meas.compl
    simp only [add_apply, smul_apply, smul_eq_mul] at hμ0
    exact ⟨hμ₁, by nlinarith⟩
  let MeasSet := {E : Set (X × A) // MeasurableSet E}
  let evalMap : SignedMeasure (X × A) →ₗ[ℝ] (MeasSet → ℝ) :=
    { toFun := fun ν E ↦ ν E.1
      map_add' := fun ν₁ ν₂ ↦ by ext E; simp
      map_smul' := fun c ν ↦ by ext E; simp }
  have heval_inj : Function.Injective evalMap := by
    intro ν₁ ν₂ heq
    ext s hs
    exact congrFun heq ⟨s, hs⟩
  obtain ⟨C_bd, hC0, hC_all⟩ := exists_uniform_occupancyMeasure_bound hM
  let C : ℝ := C_bd + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hμ_le_C : ∀ μ ∈ signedOccupancySet hM.1, ∀ E : MeasSet, 0 ≤ μ E.1 ∧ μ E.1 ≤ C := by
    rintro _ ⟨π, rfl⟩ E
    let _ : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM.1 π
    have hmono := ENNReal.toReal_mono (measure_ne_top (occupancyMeasure M π) Set.univ)
      (measure_mono (subset_univ E.1))
    have huniv := hC_all π
    simp only [Measure.toSignedMeasure_apply, E.2, MeasurableSet.univ, ↓reduceIte,
      Measure.real_def] at huniv ⊢
    exact ⟨ENNReal.toReal_nonneg, by dsimp [C]; linarith⟩
  let J : Set (MeasSet → ℝ) := evalMap '' S_restr
  have hJ_ne : J.Nonempty := ⟨evalMap μ₀, μ₀, ⟨hμ₀, hμ₀_supp⟩, rfl⟩
  have hJ_sub : J ⊆ Set.pi Set.univ (fun _ : MeasSet ↦ Icc (0 : ℝ) C) := by
    rintro _ ⟨μ, hμS, rfl⟩ E _
    exact hμ_le_C μ hμS.1.1 E
  let Φ_u := uniformChatteringPolicy M hp γ
  let _ : IsMarkovKernel Φ_u.kernel := Φ_u.toStationaryPolicy.isMarkovKernel
  let μ_ref := occupancyMeasure M Φ_u.toPolicy
  let _ : IsFiniteMeasure μ_ref := isFiniteMeasure_occupancyMeasure hM.1 Φ_u.toPolicy
  obtain ⟨B_rew_raw, hB_rew_raw⟩ := M.bounded_reward
  let B_rew : ℝ := max B_rew_raw 0
  have hB_rew0 : 0 ≤ B_rew := le_max_right _ _
  have hJ_closed : IsClosed J := by
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun F hF ↦ ?_) subset_closure
    have happrox_fin : ∀ (I : Finset MeasSet) {η : ℝ}, 0 < η →
        ∃ μ ∈ S_restr, ∀ E ∈ I, |μ E.1 - F E| < η := by
      intro I η hη
      let U : Set (MeasSet → ℝ) := ⋂ E ∈ I, {G : MeasSet → ℝ | |G E - F E| < η}
      have hU_open : IsOpen U := isOpen_biInter_finset fun E _ ↦
        isOpen_lt (continuous_abs.comp ((continuous_apply E).sub continuous_const))
          continuous_const
      have hF_U : F ∈ U := by simp [U, hη]
      obtain ⟨_, ⟨hU_mem, μ, hμS, rfl⟩⟩ := mem_closure_iff.mp hF U hU_open hF_U
      refine ⟨μ, hμS, fun E hE ↦ ?_⟩
      simpa [U, evalMap] using mem_iInter₂.mp hU_mem E hE
    have hF_bounds : ∀ E : MeasSet, 0 ≤ F E ∧ F E ≤ C := by
      intro E
      constructor
      · by_contra hneg
        push Not at hneg
        obtain ⟨μ, hμS, hcl⟩ := happrox_fin {E} (half_pos (neg_pos.mpr hneg))
        have h1 := (abs_lt.mp (hcl E (Finset.mem_singleton_self E))).2
        have h2 := (hμ_le_C μ hμS.1.1 E).1
        linarith
      · by_contra hgt
        push Not at hgt
        obtain ⟨μ, hμS, hcl⟩ := happrox_fin {E} (half_pos (sub_pos.mpr hgt))
        have h1 := (abs_lt.mp (hcl E (Finset.mem_singleton_self E))).1
        have h2 := (hμ_le_C μ hμS.1.1 E).2
        linarith
    have hF_zero_of_all_zero : ∀ E : MeasSet, (∀ μ ∈ S_restr, μ E.1 = 0) → F E = 0 := by
      intro E hz
      by_contra hne
      obtain ⟨μ, hμS, hcl⟩ := happrox_fin {E} (half_pos (abs_pos.mpr hne))
      have h1 := hcl E (Finset.mem_singleton_self E)
      rw [hz μ hμS, zero_sub, abs_neg] at h1
      linarith [abs_pos.mpr hne]
    have hF_empty : F ⟨∅, MeasurableSet.empty⟩ = 0 :=
      hF_zero_of_all_zero ⟨∅, MeasurableSet.empty⟩ fun μ _ ↦ by simp
    have hF_add : ∀ E₁ E₂ : MeasSet, Disjoint E₁.1 E₂.1 →
        F ⟨E₁.1 ∪ E₂.1, E₁.2.union E₂.2⟩ = F E₁ + F E₂ := by
      intro E₁ E₂ hdisj
      let E₁₂ : MeasSet := ⟨E₁.1 ∪ E₂.1, E₁.2.union E₂.2⟩
      by_contra hne
      let δ := |F E₁₂ - (F E₁ + F E₂)| / 4
      have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
      obtain ⟨μ, _, hcl⟩ := happrox_fin ({E₁, E₂, E₁₂} : Finset MeasSet) hδ
      have hμ_add : μ E₁₂.1 = μ E₁.1 + μ E₂.1 := μ.of_union hdisj E₁.2 E₂.2
      have h1 : |μ E₁.1 - F E₁| < δ := hcl E₁ (by simp)
      have h2 : |μ E₂.1 - F E₂| < δ := hcl E₂ (by simp)
      have h12 : |μ E₁₂.1 - F E₁₂| < δ := hcl E₁₂ (by simp)
      have htri : |F E₁₂ - (F E₁ + F E₂)| ≤
          |μ E₁₂.1 - F E₁₂| + |μ E₁.1 - F E₁| + |μ E₂.1 - F E₂| := by
        rw [hμ_add]
        have : F E₁₂ - (F E₁ + F E₂) =
            -((μ E₁.1 + μ E₂.1) - F E₁₂) + (μ E₁.1 - F E₁) + (μ E₂.1 - F E₂) := by ring
        calc
          |F E₁₂ - (F E₁ + F E₂)|
            ≤ |-((μ E₁.1 + μ E₂.1) - F E₁₂) + (μ E₁.1 - F E₁)| + |μ E₂.1 - F E₂| := by
              rw [this]; exact abs_add_le _ _
          _ ≤ |((μ E₁.1 + μ E₂.1) - F E₁₂)| + |μ E₁.1 - F E₁| + |μ E₂.1 - F E₂| := by
              have h := abs_add_le (-((μ E₁.1 + μ E₂.1) - F E₁₂)) (μ E₁.1 - F E₁)
              rw [abs_neg] at h
              linarith
      have hsum_lt : |μ E₁₂.1 - F E₁₂| + |μ E₁.1 - F E₁| + |μ E₂.1 - F E₂| < 3 * δ := by
        linarith [h1, h2, h12]
      have h4 : 4 * δ = |F E₁₂ - (F E₁ + F E₂)| := by dsimp [δ]; ring
      linarith
    have hF_dom : ∀ {ε : ℝ}, 0 < ε →
        ∃ K_ε : ℝ, 0 ≤ K_ε ∧ ∀ E : MeasSet, F E ≤ K_ε * (μ_ref E.1).toReal + 3 * ε / 4 := by
      intro ε hε
      obtain ⟨K_ε, hK0, hdom⟩ := restricted_uniform_tail_domination hM hp γ hε
      refine ⟨K_ε, hK0, fun E ↦ ?_⟩
      obtain ⟨μ, hμS, hcl⟩ := happrox_fin {E} (by positivity : 0 < ε / 4)
      have h1 := (abs_lt.mp (hcl E (Finset.mem_singleton_self E))).1
      have h2 := hdom hμS.1.1 hμS.2 E.2
      linarith
    have hF_fin_sum : ∀ (f_s : ℕ → Set (X × A)) (hf : ∀ n, MeasurableSet (f_s n)),
        Pairwise (Disjoint on f_s) →
        ∀ n : ℕ,
          F ⟨⋃ k ∈ Finset.range n, f_s k,
            Finset.measurableSet_biUnion _ fun k _ ↦ hf k⟩ =
          ∑ k ∈ Finset.range n, F ⟨f_s k, hf k⟩ := by
      intro f_s hf hpw n
      induction n with
      | zero => simpa using hF_empty
      | succ r ihr =>
        let U_r : MeasSet :=
          ⟨⋃ k ∈ Finset.range r, f_s k, Finset.measurableSet_biUnion _ fun k _ ↦ hf k⟩
        let S_r : MeasSet := ⟨f_s r, hf r⟩
        have hdisj_r : Disjoint U_r.1 S_r.1 := by
          simp only [U_r, S_r, disjoint_iUnion_left]
          intro k hk
          exact hpw (Nat.ne_of_lt (Finset.mem_range.mp hk))
        have hunion_eq : (⟨⋃ k ∈ Finset.range (r + 1), f_s k,
            Finset.measurableSet_biUnion _ fun k _ ↦ hf k⟩ : MeasSet) =
            ⟨U_r.1 ∪ S_r.1, U_r.2.union S_r.2⟩ := by
          apply Subtype.ext
          ext z
          simp only [U_r, S_r, mem_iUnion, Finset.mem_range, mem_union]
          exact ⟨fun ⟨k, hk, hzk⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
              (fun hlt ↦ Or.inl ⟨k, hlt, hzk⟩) (fun heq ↦ Or.inr (heq ▸ hzk)),
            fun h ↦ h.elim (fun ⟨k, hk, hzk⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, hzk⟩)
              (fun hzr ↦ ⟨r, Nat.lt_succ_self r, hzr⟩)⟩
        rw [hunion_eq, hF_add U_r S_r hdisj_r, Finset.sum_range_succ, ihr]
    have hF_count_add : ∀ (f_s : ℕ → Set (X × A)) (hf : ∀ n, MeasurableSet (f_s n)),
        Pairwise (Disjoint on f_s) →
        ENNReal.ofReal (F ⟨⋃ n, f_s n, MeasurableSet.iUnion hf⟩) =
          ∑' n : ℕ, ENNReal.ofReal (F ⟨f_s n, hf n⟩) := by
      intro f_s hf hpw
      let U_all : MeasSet := ⟨⋃ n, f_s n, MeasurableSet.iUnion hf⟩
      let headSet : ℕ → MeasSet := fun n ↦
        ⟨⋃ k ∈ Finset.range n, f_s k, Finset.measurableSet_biUnion _ fun k _ ↦ hf k⟩
      let tailSet : ℕ → MeasSet := fun n ↦
        ⟨⋃ k : ℕ, f_s (n + k), MeasurableSet.iUnion fun k ↦ hf (n + k)⟩
      have hsplit_n : ∀ n : ℕ, F U_all = (∑ k ∈ Finset.range n, F ⟨f_s k, hf k⟩) +
          F (tailSet n) := by
        intro n
        have hdisj_n : Disjoint (headSet n).1 (tailSet n).1 := by
          simp only [headSet, tailSet, disjoint_iUnion_left, disjoint_iUnion_right]
          intro i k hk
          exact hpw (by have := Finset.mem_range.mp hk; omega)
        have hunion_n : U_all = ⟨(headSet n).1 ∪ (tailSet n).1,
            (headSet n).2.union (tailSet n).2⟩ := by
          apply Subtype.ext
          ext z
          simp only [U_all, headSet, tailSet, mem_iUnion, mem_union, Finset.mem_range]
          constructor
          · rintro ⟨m, hm⟩
            by_cases hmn : m < n
            · exact Or.inl ⟨m, hmn, hm⟩
            · exact Or.inr ⟨m - n, by rwa [Nat.add_sub_of_le (not_lt.mp hmn)]⟩
          · rintro (⟨m, _, hm⟩ | ⟨k, hk⟩)
            · exact ⟨m, hm⟩
            · exact ⟨n + k, hk⟩
        rw [hunion_n, hF_add (headSet n) (tailSet n) hdisj_n, hF_fin_sum f_s hf hpw n]
      have htail_tendsto : Tendsto (fun n : ℕ ↦ F (tailSet n)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K_ε, hK0, hdom_ε⟩ := hF_dom hε
        have hinter_empty : (⋂ n : ℕ, (tailSet n).1) = ∅ := by
          ext z
          simp only [tailSet, mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false, not_forall]
          by_contra hall
          push Not at hall
          obtain ⟨k₀, hk₀⟩ := hall 0
          obtain ⟨k₁, hk₁⟩ := hall (k₀ + 1)
          simp only [zero_add] at hk₀
          exact Set.disjoint_left.mp (hpw (by omega : k₀ ≠ (k₀ + 1) + k₁)) hk₀ hk₁
        have href_tendsto : Tendsto (fun n : ℕ ↦ μ_ref (tailSet n).1) atTop (𝓝 0) := by
          rw [← measure_empty (μ := μ_ref), ← hinter_empty]
          refine tendsto_measure_iInter_atTop (fun n ↦ (tailSet n).2.nullMeasurableSet)
            (fun m n hmn z hz ↦ ?_) ⟨0, measure_ne_top _ _⟩
          simp only [tailSet, mem_iUnion] at hz ⊢
          obtain ⟨k, hk⟩ := hz
          exact ⟨(n - m) + k, by rwa [show m + ((n - m) + k) = n + k by omega]⟩
        have href_real : Tendsto (fun n : ℕ ↦ (μ_ref (tailSet n).1).toReal) atTop (𝓝 0) := by
          have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp href_tendsto
          rw [ENNReal.toReal_zero] at h
          exact h
        have hmul_tendsto : Tendsto (fun n : ℕ ↦ K_ε * (μ_ref (tailSet n).1).toReal)
            atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul href_real
        rw [Metric.tendsto_atTop] at hmul_tendsto
        obtain ⟨N₀, hN₀⟩ := hmul_tendsto (ε / 4) (by positivity)
        refine ⟨N₀, fun n hn ↦ ?_⟩
        have h1 := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK0 ENNReal.toReal_nonneg)] at h1
        have h2 := hdom_ε (tailSet n)
        have h3 := (hF_bounds (tailSet n)).1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]
        linarith
      have hsum_tendsto : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, F ⟨f_s k, hf k⟩)
          atTop (𝓝 (F U_all)) := by
        have heq_fn : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, F ⟨f_s k, hf k⟩) =
            fun n : ℕ ↦ F U_all - F (tailSet n) := by
          ext n; linarith [hsplit_n n]
        rw [heq_fn]
        simpa using tendsto_const_nhds.sub htail_tendsto
      have hofReal_sum : Tendsto
          (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ENNReal.ofReal (F ⟨f_s k, hf k⟩))
          atTop (𝓝 (ENNReal.ofReal (F U_all))) := by
        have hcont := (ENNReal.continuous_ofReal.tendsto (F U_all)).comp hsum_tendsto
        refine hcont.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        exact ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (hF_bounds ⟨f_s k, hf k⟩).1
      exact tendsto_nhds_unique hofReal_sum (ENNReal.tendsto_nat_tsum _)
    let m_lim : Measure (X × A) := Measure.ofMeasurable
      (fun s hs ↦ ENNReal.ofReal (F ⟨s, hs⟩))
      (by rw [hF_empty, ENNReal.ofReal_zero])
      (fun f_s hf hpw ↦ hF_count_add f_s hf hpw)
    have hm_lim_apply : ∀ (s : Set (X × A)) (hs : MeasurableSet s),
        m_lim s = ENNReal.ofReal (F ⟨s, hs⟩) :=
      fun s hs ↦ Measure.ofMeasurable_apply s hs
    have : IsFiniteMeasure m_lim :=
      ⟨by rw [hm_lim_apply Set.univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
    let ν_lim : SignedMeasure (X × A) := m_lim.toSignedMeasure
    have hν_lim_apply : ∀ E : MeasSet, ν_lim E.1 = F E := by
      intro E
      simp only [ν_lim, Measure.toSignedMeasure_apply, E.2, ↓reduceIte, Measure.real_def,
        hm_lim_apply E.1 E.2]
      exact ENNReal.toReal_ofReal (hF_bounds E).1
    have hν_lim_nn : 0 ≤ ν_lim :=
      VectorMeasure.le_iff.mpr fun s hs ↦ by
        rw [zero_apply, hν_lim_apply ⟨s, hs⟩]
        exact (hF_bounds ⟨s, hs⟩).1
    have hν_lim_K_compl : ν_lim K_tildeᶜ = 0 := by
      rw [hν_lim_apply ⟨K_tildeᶜ, hK_meas.compl⟩]
      exact hF_zero_of_all_zero ⟨K_tildeᶜ, hK_meas.compl⟩ fun μ hμS ↦ hμS.2
    have hν_lim_adm : ν_lim M.admissibleᶜ = 0 := by
      rw [hν_lim_apply ⟨M.admissibleᶜ, M.measurableSet_admissible.compl⟩]
      refine hF_zero_of_all_zero ⟨M.admissibleᶜ, M.measurableSet_admissible.compl⟩ fun μ hμS ↦ ?_
      obtain ⟨π, rfl⟩ := hμS.1.1
      exact (occupancyMeasure_mem_characteristicSet hM.1 π).2.1
    have hm_lim_ac : m_lim ≪ μ_ref := by
      refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
      rw [hm_lim_apply s hs, ENNReal.ofReal_eq_zero]
      by_contra hpos
      push Not at hpos
      obtain ⟨K_ε, _, hdom_ε⟩ := hF_dom hpos
      have hle := hdom_ε ⟨s, hs⟩
      rw [hs0, ENNReal.toReal_zero, mul_zero, zero_add] at hle
      linarith
    have hν_lim_int : ∀ {f : X × A → ℝ} (hf : Measurable f) {B_f : ℝ}
        (hBf0 : 0 ≤ B_f) (hBf : ∀ z, |f z| ≤ B_f) {v : ℝ}
        (hval : ∀ μ ∈ S_restr, signedIntegral μ f = v),
        signedIntegral ν_lim f = v := by
      intro f hf B_f hBf0 hBf v hval
      by_contra hne
      let ε_int := |signedIntegral ν_lim f - v|
      have hε_int : 0 < ε_int := abs_pos.mpr (sub_ne_zero.mpr hne)
      let δ_s : ℝ := ε_int / (4 * C)
      have hδ_s : 0 < δ_s := div_pos hε_int (by positivity)
      obtain ⟨m_s, c_s, E_s, hEs_meas, hEs_approx⟩ :=
        exists_simple_uniform_approx hf hBf0 hBf hδ_s
      have hf_int_all : ∀ (ξ : Measure (X × A)) [IsFiniteMeasure ξ], Integrable f ξ :=
        fun ξ _ ↦ Integrable.of_bound hf.aestronglyMeasurable B_f
          (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hBf z)
      have hlim_univ : (m_lim Set.univ).toReal ≤ C := by
        rw [hm_lim_apply Set.univ MeasurableSet.univ,
          ENNReal.toReal_ofReal (hF_bounds ⟨Set.univ, MeasurableSet.univ⟩).1]
        exact (hF_bounds ⟨Set.univ, MeasurableSet.univ⟩).2
      have herr_lim := abs_signedIntegral_sub_simple_le m_lim hlim_univ (hf_int_all m_lim)
        hEs_meas hδ_s.le hEs_approx
      have hδC : δ_s * C = ε_int / 4 := by dsimp [δ_s]; field_simp [hC_pos.ne']
      rw [hδC] at herr_lim
      let sum_c : ℝ := (∑ i : Fin m_s, |c_s i|) + 1
      have hsum_c : 0 < sum_c :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
      let I_s : Finset MeasSet := Finset.univ.image fun i : Fin m_s ↦ ⟨E_s i, hEs_meas i⟩
      obtain ⟨μ, hμS, hcl⟩ := happrox_fin I_s (div_pos (div_pos hε_int (by norm_num : (0 : ℝ) < 4))
        hsum_c)
      obtain ⟨π_μ, hπ_μ⟩ := hμS.1.1
      let _ : IsFiniteMeasure (occupancyMeasure M π_μ) :=
        isFiniteMeasure_occupancyMeasure hM.1 π_μ
      have hπ_μ' : (occupancyMeasure M π_μ).toSignedMeasure = μ := hπ_μ
      have hμ_univ : (occupancyMeasure M π_μ Set.univ).toReal ≤ C := by
        have h := (hμ_le_C μ hμS.1.1 ⟨Set.univ, MeasurableSet.univ⟩).2
        rw [← hπ_μ'] at h
        simpa [Measure.toSignedMeasure_apply, Measure.real_def] using h
      have herr_μ := abs_signedIntegral_sub_simple_le (occupancyMeasure M π_μ) hμ_univ
        (hf_int_all _) hEs_meas hδ_s.le hEs_approx
      rw [hπ_μ', hδC, hval μ hμS] at herr_μ
      have herr_mid : |(∑ i : Fin m_s, c_s i * μ (E_s i)) -
          ∑ i : Fin m_s, c_s i * ν_lim (E_s i)| ≤ ε_int / 4 := by
        rw [← Finset.sum_sub_distrib]
        calc
          |∑ i : Fin m_s, (c_s i * μ (E_s i) - c_s i * ν_lim (E_s i))|
            ≤ ∑ i : Fin m_s, |c_s i * (μ (E_s i) - ν_lim (E_s i))| := by
              simpa [mul_sub] using
                Finset.abs_sum_le_sum_abs
                  (fun i : Fin m_s ↦ c_s i * (μ (E_s i) - ν_lim (E_s i))) Finset.univ
          _ ≤ ∑ i : Fin m_s, |c_s i| * ((ε_int / 4) / sum_c) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hmemI : (⟨E_s i, hEs_meas i⟩ : MeasSet) ∈ I_s :=
                Finset.mem_image_of_mem _ (Finset.mem_univ i)
              have hlt := hcl ⟨E_s i, hEs_meas i⟩ hmemI
              rw [← hν_lim_apply ⟨E_s i, hEs_meas i⟩] at hlt
              exact hlt.le
          _ = (∑ i : Fin m_s, |c_s i|) * ((ε_int / 4) / sum_c) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ ε_int / 4 := by
              rw [← mul_div_assoc, div_le_iff₀ hsum_c]
              have hle_sc : ∑ i : Fin m_s, |c_s i| ≤ sum_c := by dsimp [sum_c]; linarith
              exact (mul_le_mul_of_nonneg_right hle_sc
                (div_pos hε_int (by norm_num : (0 : ℝ) < 4)).le).trans_eq (mul_comm _ _)
      have htot_tri : |signedIntegral ν_lim f - v| ≤
          |signedIntegral ν_lim f - ∑ i : Fin m_s, c_s i * ν_lim (E_s i)| +
          |(∑ i : Fin m_s, c_s i * ν_lim (E_s i)) - ∑ i : Fin m_s, c_s i * μ (E_s i)| +
          |(∑ i : Fin m_s, c_s i * μ (E_s i)) - v| := by
        have hid : signedIntegral ν_lim f - v =
            (signedIntegral ν_lim f - ∑ i : Fin m_s, c_s i * ν_lim (E_s i)) +
            ((∑ i : Fin m_s, c_s i * ν_lim (E_s i)) - ∑ i : Fin m_s, c_s i * μ (E_s i)) +
            ((∑ i : Fin m_s, c_s i * μ (E_s i)) - v) := by ring
        calc
          |signedIntegral ν_lim f - v|
            ≤ |(signedIntegral ν_lim f - ∑ i : Fin m_s, c_s i * ν_lim (E_s i)) +
                ((∑ i : Fin m_s, c_s i * ν_lim (E_s i)) -
                  ∑ i : Fin m_s, c_s i * μ (E_s i))| +
                |(∑ i : Fin m_s, c_s i * μ (E_s i)) - v| := by
              rw [hid]; exact abs_add_le _ _
          _ ≤ _ := by
              have hab_le := abs_add_le
                (signedIntegral ν_lim f - ∑ i : Fin m_s, c_s i * ν_lim (E_s i))
                ((∑ i : Fin m_s, c_s i * ν_lim (E_s i)) - ∑ i : Fin m_s, c_s i * μ (E_s i))
              linarith [hab_le]
      rw [abs_sub_comm (∑ i : Fin m_s, c_s i * ν_lim (E_s i))] at htot_tri
      rw [abs_sub_comm v] at herr_μ
      change |signedIntegral ν_lim f - ∑ i : Fin m_s, c_s i * ν_lim (E_s i)| ≤ ε_int / 4 at herr_lim
      change ε_int ≤ _ at htot_tri
      have hlt_all : ε_int ≤ 3 * (ε_int / 4) := by
        linarith [htot_tri, herr_lim, herr_mid, herr_μ]
      linarith
    have hν_lim_char : ν_lim ∈ characteristicSet M := by
      refine ⟨hν_lim_nn, hν_lim_adm, ?_⟩
      ext B hB
      let B' := B ∩ M.absorbingSetᶜ
      have hB' : MeasurableSet B' := hB.inter M.measurableSet_absorbingSet.compl
      let E_fstB : MeasSet := ⟨Prod.fst ⁻¹' B, hB.preimage measurable_fst⟩
      rw [VectorMeasure.map_apply _ measurable_fst hB,
        VectorMeasure.restrict_apply _ M.measurableSet_absorbingSet.compl hB,
        add_apply, signedKernelComp_apply_eq_signedIntegral M.transition ν_lim hB']
      have hQ_meas : Measurable (fun q : X × A ↦ (M.transition q B').toReal) :=
        ENNReal.measurable_toReal.comp (M.transition.measurable_coe hB')
      have hQ_bdd : ∀ q : X × A, |(M.transition q B').toReal| ≤ 1 := fun q ↦ by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      -- Use `happrox_fin` on `{E_fstB}` combined with simple approximation of `q ↦ Q(B' | q)`:
      by_contra hne
      let gap := |ν_lim E_fstB.1 -
        (M.initial.toSignedMeasure B' +
          signedIntegral ν_lim (fun q ↦ (M.transition q B').toReal))|
      have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
      let δ_q := gap / (6 * C)
      have hδ_q : 0 < δ_q := div_pos hgap (by positivity)
      obtain ⟨m_q, c_q, E_q, hEq_meas, hEq_approx⟩ :=
        exists_simple_uniform_approx hQ_meas zero_le_one hQ_bdd hδ_q
      have hQ_int_all : ∀ (ξ : Measure (X × A)) [IsFiniteMeasure ξ],
          Integrable (fun q ↦ (M.transition q B').toReal) ξ :=
        fun ξ _ ↦ Integrable.of_bound hQ_meas.aestronglyMeasurable 1
          (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hQ_bdd z)
      have hlim_univ : (m_lim Set.univ).toReal ≤ C := by
        rw [hm_lim_apply Set.univ MeasurableSet.univ,
          ENNReal.toReal_ofReal (hF_bounds ⟨Set.univ, MeasurableSet.univ⟩).1]
        exact (hF_bounds ⟨Set.univ, MeasurableSet.univ⟩).2
      have herr_lim := abs_signedIntegral_sub_simple_le m_lim hlim_univ (hQ_int_all m_lim)
        hEq_meas hδ_q.le hEq_approx
      have hδC : δ_q * C = gap / 6 := by dsimp [δ_q]; field_simp [hC_pos.ne']
      rw [hδC] at herr_lim
      let sum_cq : ℝ := (∑ i : Fin m_q, |c_q i|) + 1
      have hsum_cq : 0 < sum_cq :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
      let I_q : Finset MeasSet :=
        insert E_fstB (Finset.univ.image fun i : Fin m_q ↦ ⟨E_q i, hEq_meas i⟩)
      obtain ⟨μ, hμS, hcl⟩ := happrox_fin I_q
        (lt_min (div_pos hgap (by norm_num : (0 : ℝ) < 6))
          (div_pos (div_pos hgap (by norm_num : (0 : ℝ) < 6)) hsum_cq))
      obtain ⟨π_μ, hπ_μ⟩ := hμS.1.1
      let _ : IsFiniteMeasure (occupancyMeasure M π_μ) :=
        isFiniteMeasure_occupancyMeasure hM.1 π_μ
      have hπ_μ' : (occupancyMeasure M π_μ).toSignedMeasure = μ := hπ_μ
      have hμ_char_m : μ ∈ characteristicSet M := by
        rw [← hπ_μ']
        exact occupancyMeasure_mem_characteristicSet hM.1 π_μ
      have hμ_char := congrArg (fun ξ : SignedMeasure X ↦ ξ B) hμ_char_m.2.2
      rw [VectorMeasure.map_apply _ measurable_fst hB,
        VectorMeasure.restrict_apply _ M.measurableSet_absorbingSet.compl hB,
        add_apply, signedKernelComp_apply_eq_signedIntegral M.transition μ hB'] at hμ_char
      have hμ_univ : (occupancyMeasure M π_μ Set.univ).toReal ≤ C := by
        have h := (hμ_le_C μ hμS.1.1 ⟨Set.univ, MeasurableSet.univ⟩).2
        rw [← hπ_μ'] at h
        simpa [Measure.toSignedMeasure_apply, Measure.real_def] using h
      have herr_μ := abs_signedIntegral_sub_simple_le (occupancyMeasure M π_μ) hμ_univ
        (hQ_int_all _) hEq_meas hδ_q.le hEq_approx
      rw [hπ_μ', hδC] at herr_μ
      have herr_fst : |μ E_fstB.1 - ν_lim E_fstB.1| ≤ gap / 6 := by
        have h := hcl E_fstB (Finset.mem_insert_self _ _)
        rw [← hν_lim_apply E_fstB] at h
        exact (lt_of_lt_of_le h (min_le_left _ _)).le
      have herr_mid : |(∑ i : Fin m_q, c_q i * μ (E_q i)) -
          ∑ i : Fin m_q, c_q i * ν_lim (E_q i)| ≤ gap / 6 := by
        rw [← Finset.sum_sub_distrib]
        calc
          |∑ i : Fin m_q, (c_q i * μ (E_q i) - c_q i * ν_lim (E_q i))|
            ≤ ∑ i : Fin m_q, |c_q i * (μ (E_q i) - ν_lim (E_q i))| := by
              simpa [mul_sub] using
                Finset.abs_sum_le_sum_abs
                  (fun i : Fin m_q ↦ c_q i * (μ (E_q i) - ν_lim (E_q i))) Finset.univ
          _ ≤ ∑ i : Fin m_q, |c_q i| * ((gap / 6) / sum_cq) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hmemI : (⟨E_q i, hEq_meas i⟩ : MeasSet) ∈ I_q :=
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              have hlt := lt_of_lt_of_le (hcl ⟨E_q i, hEq_meas i⟩ hmemI) (min_le_right _ _)
              rw [← hν_lim_apply ⟨E_q i, hEq_meas i⟩] at hlt
              exact hlt.le
          _ = (∑ i : Fin m_q, |c_q i|) * ((gap / 6) / sum_cq) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ gap / 6 := by
              rw [← mul_div_assoc, div_le_iff₀ hsum_cq]
              have hle_sc : ∑ i : Fin m_q, |c_q i| ≤ sum_cq := by dsimp [sum_cq]; linarith
              exact (mul_le_mul_of_nonneg_right hle_sc
                (div_pos hgap (by norm_num : (0 : ℝ) < 6)).le).trans_eq (mul_comm _ _)
      have hid_q : ν_lim E_fstB.1 -
          (M.initial.toSignedMeasure B' +
            signedIntegral ν_lim (fun q ↦ (M.transition q B').toReal)) =
          (ν_lim E_fstB.1 - μ E_fstB.1) +
          (signedIntegral μ (fun q ↦ (M.transition q B').toReal) -
            ∑ i : Fin m_q, c_q i * μ (E_q i)) +
          ((∑ i : Fin m_q, c_q i * μ (E_q i)) - ∑ i : Fin m_q, c_q i * ν_lim (E_q i)) +
          ((∑ i : Fin m_q, c_q i * ν_lim (E_q i)) -
            signedIntegral ν_lim (fun q ↦ (M.transition q B').toReal)) := by
        linarith [hμ_char]
      have htri1 := abs_add_le
        ((ν_lim E_fstB.1 - μ E_fstB.1) +
          (signedIntegral μ (fun q ↦ (M.transition q B').toReal) -
            ∑ i : Fin m_q, c_q i * μ (E_q i)) +
          ((∑ i : Fin m_q, c_q i * μ (E_q i)) - ∑ i : Fin m_q, c_q i * ν_lim (E_q i)))
        ((∑ i : Fin m_q, c_q i * ν_lim (E_q i)) -
          signedIntegral ν_lim (fun q ↦ (M.transition q B').toReal))
      have htri2 := abs_add_le
        ((ν_lim E_fstB.1 - μ E_fstB.1) +
          (signedIntegral μ (fun q ↦ (M.transition q B').toReal) -
            ∑ i : Fin m_q, c_q i * μ (E_q i)))
        ((∑ i : Fin m_q, c_q i * μ (E_q i)) - ∑ i : Fin m_q, c_q i * ν_lim (E_q i))
      have htri3 := abs_add_le (ν_lim E_fstB.1 - μ E_fstB.1)
        (signedIntegral μ (fun q ↦ (M.transition q B').toReal) -
          ∑ i : Fin m_q, c_q i * μ (E_q i))
      rw [← hid_q] at htri1
      rw [abs_sub_comm (ν_lim E_fstB.1)] at htri3
      rw [abs_sub_comm (∑ i : Fin m_q, c_q i * ν_lim (E_q i))] at htri1
      change |(signedIntegral ν_lim fun q ↦ (M.transition q B').toReal) -
          ∑ i : Fin m_q, c_q i * ν_lim (E_q i)| ≤ gap / 6 at herr_lim
      change gap ≤ _ at htri1
      have hle_46 : gap ≤ 4 * (gap / 6) := by
        linarith [htri1, htri2, htri3, herr_fst, herr_μ, herr_mid, herr_lim]
      linarith
    have hν_lim_rew : rewardLinearMap M ν_lim = α := by
      ext k
      rw [rewardLinearMap_apply]
      refine hν_lim_int ((measurable_pi_apply k).comp M.measurable_reward) hB_rew0
        (fun z ↦ ?_) (fun μ hμS ↦ ?_)
      · rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (M.reward z) k).trans ((hB_rew_raw z).trans (le_max_left _ _))
      · exact congrFun hμS.1.2 k
    have hpos_ac : ν_lim.toJordanDecomposition.posPart ≪ occupancyMeasure M Φ_u.toPolicy := by
      rw [toSignedMeasure_posPart_eq_measure m_lim]
      exact hm_lim_ac
    obtain ⟨φ_lim, hφ_lim⟩ :=
      mem_occupancySet_of_mem_characteristicSet_of_absolutelyContinuous hM.1 hν_lim_char
        Φ_u.toPolicy hpos_ac
    have hν_lim_S : ν_lim ∈ S_restr :=
      ⟨⟨⟨φ_lim.toPolicy, hφ_lim⟩, hν_lim_rew⟩, hν_lim_K_compl⟩
    refine ⟨ν_lim, hν_lim_S, ?_⟩
    ext E
    exact hν_lim_apply E
  have hJ_comp : IsCompact J :=
    (isCompact_univ_pi fun _ : MeasSet ↦ isCompact_Icc).of_isClosed_subset hJ_closed hJ_sub
  obtain ⟨F_ext, hF_ext⟩ := hJ_comp.extremePoints_nonempty hJ_ne
  obtain ⟨μ_ext, hμ_ext_S, rfl⟩ := hF_ext.1
  have hμ_ext_restr : μ_ext ∈ extremePoints ℝ S_restr := by
    refine ⟨hμ_ext_S, fun μ₁ hμ₁ μ₂ hμ₂ hseg ↦ ?_⟩
    apply heval_inj
    refine hF_ext.2 ⟨μ₁, hμ₁, rfl⟩ ⟨μ₂, hμ₂, rfl⟩ ?_
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [← map_smul, ← map_smul, ← map_add, hcomb]
  exact ⟨μ_ext, hS_ext.extremePoints_subset_extremePoints hμ_ext_restr⟩

end RestrictedExtreme

end Papers.arxiv_2512_17511
