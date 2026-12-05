module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.DualMinorants

import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UrysohnsLemma

/-!
# Convexity and Weak Lower Semicontinuity of the Bi-Martingale Cost Functional

This module establishes the Fenchel--duality representation `m2otFunctional_eq_affineDualSup` and
deduces joint convexity (`convex_epigraph_m2otFunctional`) and weak lower semicontinuity
(`lowerSemicontinuous_m2otFunctional`, Proposition `\ref{prop:lsc}`) under `(H1)`--`(H3)` for Karol
Bołbotowski, *"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`).

## Main declarations

* `Papers.arxiv_2510_27451.m2otFunctional_eq_affineDualSup`: exact affine-minorant duality
  representation of `m2otFunctional` over `AdmissibleAffineBCF`.
* `Papers.arxiv_2510_27451.lowerSemicontinuous_m2otFunctional`,
  `Papers.arxiv_2510_27451.convex_epigraph_m2otFunctional`: Proposition `\ref{prop:lsc}`.

## Source correspondence

* Section `\label{ssec:existence}` (`prop:lsc`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

section LowerSemicontinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma nonempty_range_succ (N : ℕ) : (Finset.range (N + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩

private lemma continuous_finset_sum_fun {α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] {ι : Type*} (s : Finset ι)
    (f : ι → α → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun p ↦ ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have ha_cont : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hs_cont : Continuous (fun p ↦ ∑ i ∈ s, f i p) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ha_cont.add hs_cont

private lemma measurable_sup'_range {α : Type*} [MeasurableSpace α] (f : ℕ → α → ℝ)
    (hf : ∀ k, Measurable (f k)) (n : ℕ) :
    Measurable fun p ↦
      Finset.sup' (Finset.range (n + 1)) (nonempty_range_succ n) (fun k ↦ f k p) := by
  induction n with
  | zero => simpa [Finset.range_one] using hf 0
  | succ m ih =>
    have h_eq : (fun p ↦ Finset.sup' (Finset.range (m + 2)) (nonempty_range_succ (m + 1))
          (fun k ↦ f k p)) =
        fun p ↦ max (Finset.sup' (Finset.range (m + 1)) (nonempty_range_succ m) (fun k ↦ f k p))
          (f (m + 1) p) := by
      ext p
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun k hk ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
        · exact le_max_of_le_left (Finset.le_sup' (fun k ↦ f k p) (Finset.mem_range.mpr hlt))
        · exact le_max_right _ _
      · refine max_le ?_ (Finset.le_sup' (fun k ↦ f k p)
          (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1))))
        exact Finset.sup'_le _ _ fun k hk ↦ Finset.le_sup' (fun k ↦ f k p)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    rw [h_eq]
    exact ih.max (hf (m + 1))

private lemma integral_finset_sum_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ p, (∑ i ∈ s, f i p) ∂μ = ∑ i ∈ s, ∫ p, f i p ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun p ↦ ∑ i ∈ s, f i p) μ := integrable_finsetSum s hs_int
    simp only [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

/-- Inner compact approximation of a finite measurable family on `E × E` with respect to
`W ∂γ`. -/
private lemma exists_compact_subpartition_withDensity (N : ℕ) (γ : Measure (E × E))
    {W : E × E → ℝ} (hW_int : Integrable W γ) (hW_nn : ∀ p, 0 ≤ W p)
    (B : Fin (N + 1) → Set (E × E)) (hB_meas : ∀ k, MeasurableSet (B k))
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Fin (N + 1) → Set (E × E),
      (∀ k, K k ⊆ B k) ∧ (∀ k, IsCompact (K k)) ∧
      (∀ k, ∫ p in B k \ K k, W p ∂γ ≤ η) := by
  let μ_W : Measure (E × E) := γ.withDensity (fun p ↦ ENNReal.ofReal (W p))
  have hμ_W_fin : IsFiniteMeasure μ_W :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all γ hW_nn)]
        exact ENNReal.ofReal_lt_top⟩
  let ε : ℝ≥0∞ := ENNReal.ofReal η
  have hε_pos : ε ≠ 0 := (ENNReal.ofReal_pos.mpr hη).ne'
  have hK_ex : ∀ k : Fin (N + 1),
      ∃ K : Set (E × E), K ⊆ B k ∧ IsCompact K ∧ μ_W (B k \ K) < ε := fun k ↦ by
    obtain ⟨K, hKB, hKc, hKcl, hlt⟩ :=
      (hB_meas k).exists_isCompact_isClosed_lt_add (measure_ne_top μ_W (B k)) hε_pos
    refine ⟨K, hKB, hKc, ?_⟩
    by_contra hge
    have h1 : μ_W K + ε ≤ μ_W K + μ_W (B k \ K) := add_le_add le_rfl (not_lt.mp hge)
    rw [measure_sdiff hKB hKcl.measurableSet.nullMeasurableSet (measure_ne_top μ_W K),
      add_tsub_cancel_of_le (measure_mono hKB)] at h1
    exact absurd hlt (not_lt_of_ge h1)
  refine ⟨fun k ↦ (hK_ex k).choose, fun k ↦ (hK_ex k).choose_spec.1,
    fun k ↦ (hK_ex k).choose_spec.2.1, fun k ↦ ?_⟩
  let Kk := (hK_ex k).choose
  have hBkK_meas : MeasurableSet (B k \ Kk) :=
    (hB_meas k).diff (hK_ex k).choose_spec.2.1.isClosed.measurableSet
  have h_eq : ∫ p in B k \ Kk, W p ∂γ = (μ_W (B k \ Kk)).toReal := by
    have hset_l : μ_W (B k \ Kk) = ∫⁻ p in B k \ Kk, ENNReal.ofReal (W p) ∂γ :=
      withDensity_apply _ hBkK_meas
    rw [hset_l, ← ofReal_integral_eq_lintegral_ofReal hW_int.integrableOn
      (ae_of_all _ fun p ↦ hW_nn p),
      ENNReal.toReal_ofReal (setIntegral_nonneg hBkK_meas fun p _ ↦ hW_nn p)]
  have hlt : μ_W (B k \ Kk) < ε := (hK_ex k).choose_spec.2.2
  have hμ_lt : (μ_W (B k \ Kk)).toReal < η := by
    simpa [ε, ENNReal.ofReal_eq_coe_nnreal] using
      (ENNReal.toReal_strict_mono (by finiteness : ε ≠ ⊤) hlt).trans_eq
        (ENNReal.toReal_ofReal hη.le)
  exact h_eq ▸ hμ_lt.le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuous partition of unity on `E × E` equal to `δ_{jk}` on finitely many pairwise
disjoint compact sets `K k`. -/
private lemma exists_partition_of_unity_disjoint_compact (N : ℕ)
    (K : Fin (N + 1) → Set (E × E)) (hK_comp : ∀ k, IsCompact (K k))
    (hK_disj : ∀ j k : Fin (N + 1), j ≠ k → Disjoint (K j) (K k)) :
    ∃ θ : Fin (N + 1) → C(E × E, ℝ),
      (∀ k p, 0 ≤ θ k p ∧ θ k p ≤ 1) ∧
      (∀ p, ∑ k : Fin (N + 1), θ k p = 1) ∧
      (∀ k j : Fin (N + 1), ∀ p ∈ K k, θ j p = if j = k then 1 else 0) := by
  classical
  let F : Fin N → Set (E × E) := fun i ↦ ⋃ j : { j : Fin (N + 1) // j ≠ i.succ }, K j.1
  have hF_cl : ∀ i : Fin N, IsClosed (F i) := fun i ↦
    isClosed_iUnion_of_finite fun j ↦ (hK_comp j.1).isClosed
  have hFK_disj : ∀ i : Fin N, Disjoint (F i) (K i.succ) := fun i ↦
    Set.disjoint_iUnion_left.mpr fun j ↦ hK_disj j.1 i.succ j.2
  have hψ_ex : ∀ i : Fin N,
      { f : C(E × E, ℝ) // Set.EqOn f 0 (F i) ∧ Set.EqOn f 1 (K i.succ) ∧
        ∀ p, f p ∈ Set.Icc (0 : ℝ) 1 } := fun i ↦ by
    have hex := exists_continuous_zero_one_of_isClosed (hF_cl i) (hK_comp i.succ).isClosed
      (hFK_disj i)
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2⟩
  let ψ : Fin N → C(E × E, ℝ) := fun i ↦ (hψ_ex i).1
  have hψ0 : ∀ i : Fin N, ∀ j : Fin (N + 1), j ≠ i.succ → ∀ p ∈ K j, ψ i p = 0 :=
    fun i j hj p hp ↦ (hψ_ex i).2.1 (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hp⟩)
  have hψ1 : ∀ i : Fin N, ∀ p ∈ K i.succ, ψ i p = 1 := fun i p hp ↦ (hψ_ex i).2.2.1 hp
  have hψ_bd : ∀ i : Fin N, ∀ p, 0 ≤ ψ i p ∧ ψ i p ≤ 1 := fun i p ↦ (hψ_ex i).2.2.2 p
  let m : Fin N → C(E × E, ℝ) := fun i ↦
    ⟨fun p ↦ max 0 (ψ i p - ∑ j ∈ Finset.univ.erase i, ψ j p),
      continuous_const.max ((ψ i).continuous.sub (continuous_finset_sum_fun
        (Finset.univ.erase i) (fun j p ↦ ψ j p) fun j _ ↦ (ψ j).continuous))⟩
  have hm_nn : ∀ i p, 0 ≤ m i p := fun i p ↦ le_max_left _ _
  have hm_le_ψ : ∀ i p, m i p ≤ ψ i p := fun i p ↦
    max_le (hψ_bd i p).1
      (sub_le_self _ (Finset.sum_nonneg fun j _ ↦ (hψ_bd j p).1))
  have hm_excl : ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → ∀ p, 0 < m i₁ p → m i₂ p = 0 := by
    intro i₁ i₂ hne p hm1
    have hpos1 : 0 < ψ i₁ p - ∑ j ∈ Finset.univ.erase i₁, ψ j p := by
      by_contra hle
      have : m i₁ p = 0 := max_eq_left (not_lt.mp hle)
      linarith
    have hle1 : ψ i₂ p ≤ ∑ j ∈ Finset.univ.erase i₁, ψ j p :=
      Finset.single_le_sum (fun j _ ↦ (hψ_bd j p).1)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
    have hle2 : ψ i₁ p ≤ ∑ j ∈ Finset.univ.erase i₂, ψ j p :=
      Finset.single_le_sum (fun j _ ↦ (hψ_bd j p).1)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    exact max_eq_left (sub_nonpos.mpr (by linarith))
  have hm_sum_le : ∀ p, ∑ i : Fin N, m i p ≤ 1 := fun p ↦ by
    by_cases hex : ∃ i₀ : Fin N, 0 < m i₀ p
    · obtain ⟨i₀, hm0⟩ := hex
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hm_excl i₀ i hi.symm p hm0)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      exact (hm_le_ψ i₀ p).trans (hψ_bd i₀ p).2
    · push Not at hex
      exact (Finset.sum_nonpos fun i _ ↦ hex i).trans zero_le_one
  let θ0 : C(E × E, ℝ) :=
    ⟨fun p ↦ 1 - ∑ i : Fin N, m i p,
      continuous_const.sub (continuous_finset_sum_fun Finset.univ (fun i p ↦ m i p)
        fun i _ ↦ (m i).continuous)⟩
  let θ : Fin (N + 1) → C(E × E, ℝ) := Fin.cons θ0 m
  refine ⟨θ, ?_, ?_, ?_⟩
  · intro k p
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · have hsum_nn : 0 ≤ ∑ i : Fin N, m i p := Finset.sum_nonneg fun i _ ↦ hm_nn i p
      have hsum_le := hm_sum_le p
      simp only [θ, θ0, Fin.cons_zero, ContinuousMap.coe_mk]
      exact ⟨by linarith, by linarith⟩
    · simp only [θ, Fin.cons_succ]
      exact ⟨hm_nn i p, (hm_le_ψ i p).trans (hψ_bd i p).2⟩
  · intro p
    rw [Fin.sum_univ_succ]
    simp only [θ, θ0, Fin.cons_zero, Fin.cons_succ, ContinuousMap.coe_mk]
    ring
  · intro k j p hp
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · have hm0 : ∀ i : Fin N, m i p = 0 := fun i ↦ by
        have hψi0 : ψ i p = 0 := hψ0 i 0 (Fin.succ_ne_zero i).symm p hp
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ψ j p :=
          Finset.sum_nonneg fun j _ ↦ (hψ_bd j p).1
        simp only [m, ContinuousMap.coe_mk, hψi0, zero_sub]
        exact max_eq_left (by linarith)
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · have hsum0 : ∑ i : Fin N, m i p = 0 := Finset.sum_eq_zero fun i _ ↦ hm0 i
        simp [θ, θ0, hsum0]
      · simp [θ, hm0 i, Fin.succ_ne_zero i]
    · have hm1 : m k' p = 1 := by
        have hsum_other : ∑ i ∈ Finset.univ.erase k', ψ i p = 0 :=
          Finset.sum_eq_zero fun i hi ↦ hψ0 i k'.succ (by
            intro heq
            exact (Finset.ne_of_mem_erase hi) (Fin.succ_inj.mp heq).symm) p hp
        simp only [m, ContinuousMap.coe_mk, hψ1 k' p hp, hsum_other, sub_zero]
        exact max_eq_right zero_le_one
      have hm_other : ∀ i : Fin N, i ≠ k' → m i p = 0 := fun i hik ↦
        hm_excl k' i hik.symm p (hm1 ▸ zero_lt_one)
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · have hsum1 : ∑ i : Fin N, m i p = 1 := by
          rw [Finset.sum_eq_single k' (fun i _ hi ↦ hm_other i hi)
            (fun h ↦ absurd (Finset.mem_univ k') h)]
          exact hm1
        have hne0 : (0 : Fin (N + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
        simp [θ, θ0, hsum1, hne0]
      · by_cases hik : i = k'
        · subst hik; simp [θ, hm1]
        · have hsne : i.succ ≠ k'.succ := fun h ↦ hik (Fin.succ_inj.mp h)
          simp [θ, hm_other i hik, hsne]

/-- Helper: given finitely many `AdmissibleAffineBCF X Y c` elements, approximate the integral of
their pointwise maximum `g_N` on `γ` by a convex-combination single `AdmissibleAffineBCF X Y c`. -/
private lemma exists_bcf_integral_gt_of_lt_max {X Y : Set E} {c : E × E × E → EReal}
    {γ : Measure (E × E)} [IsFiniteMeasure γ] {ζ : E × E → E} (hζ_meas : Measurable ζ)
    (hζ_int : Integrable ζ γ) (b : ℕ → AdmissibleAffineBCF X Y c) (N : ℕ) {r : ℝ}
    (hr : r < ∫ p, Finset.sup' (Finset.range (N + 1)) (nonempty_range_succ N)
      (fun k ↦ (b k).1.1 p + ⟪(b k).1.2 p, ζ p⟫) ∂γ) :
    ∃ a : AdmissibleAffineBCF X Y c,
      r < weakEvalScalar γ.toSignedMeasure a.1.1 +
        weakEvalVec (γ.withDensityᵥ ζ) a.1.2 := by
  classical
  let val : ℕ → (E × E) → ℝ := fun k p ↦ (b k).1.1 p + ⟪(b k).1.2 p, ζ p⟫
  let g : (E × E) → ℝ := fun p ↦ Finset.sup' (Finset.range (N + 1)) (nonempty_range_succ N)
    (fun k ↦ val k p)
  let W : (E × E) → ℝ := fun p ↦ ∑ k ∈ Finset.range (N + 1), |val k p|
  have hval_meas : ∀ k, Measurable (val k) := fun k ↦
    (b k).1.1.continuous.measurable.add
      (continuous_inner.measurable.comp ((b k).1.2.continuous.measurable.prodMk hζ_meas))
  have hval_int : ∀ k, Integrable (val k) γ := fun k ↦
    ((b k).1.1.integrable γ).add (((hζ_int.norm.const_mul ‖(b k).1.2‖).mono'
      ((b k).1.2.continuous.aestronglyMeasurable.inner hζ_int.aestronglyMeasurable)
      (ae_of_all γ fun p ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((b k).1.2.norm_coe_le_norm p) (norm_nonneg _)))))
  have hW_int : Integrable W γ := integrable_finsetSum _ fun k _ ↦ (hval_int k).norm
  have hW_nn : ∀ p, 0 ≤ W p := fun p ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hval_le_W : ∀ k ∈ Finset.range (N + 1), ∀ p, |val k p| ≤ W p := fun k hk p ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (val j p)) hk
  have hg_le_W : ∀ p, |g p| ≤ W p := fun p ↦ by
    obtain ⟨k, hk, hgk⟩ :=
      Finset.exists_mem_eq_sup' (nonempty_range_succ N) (fun k ↦ val k p)
    simpa [g, hgk] using hval_le_W k hk p
  have hg_meas : Measurable g := measurable_sup'_range val hval_meas N
  let B : Fin (N + 1) → Set (E × E) := fun k ↦
    { p | val k.1 p = g p } ∩ ⋂ (j : Fin (N + 1)) (_ : j.1 < k.1), { p | val j.1 p < g p }
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    (measurableSet_eq_fun (hval_meas k.1) hg_meas).inter (MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (hval_meas j.1) hg_meas)
  have hB_disj : ∀ j k : Fin (N + 1), j ≠ k → Disjoint (B j) (B k) := fun j k hne ↦ by
    rw [Set.disjoint_left]
    intro p hpj hpk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact (mem_iInter₂.mp hpk.2 j hlt).ne hpj.1
    · exact (mem_iInter₂.mp hpj.2 k hlt).ne hpk.1
  have hB_cov : ∀ p, ∃ k : Fin (N + 1), p ∈ B k := fun p ↦ by
    have hex : ∃ n : ℕ, n < N + 1 ∧ val n p = g p := by
      obtain ⟨k, hk, hgk⟩ :=
        Finset.exists_mem_eq_sup' (nonempty_range_succ N) (fun k ↦ val k p)
      exact ⟨k, Finset.mem_range.mp hk, hgk.symm⟩
    let k0 := Nat.find hex
    have hk0_spec := Nat.find_spec hex
    refine ⟨⟨k0, hk0_spec.1⟩, hk0_spec.2, mem_iInter₂.mpr fun j hj ↦ ?_⟩
    exact lt_of_le_of_ne (Finset.le_sup' (fun m ↦ val m p) (Finset.mem_range.mpr j.isLt))
      fun heq ↦ Nat.find_min hex hj ⟨j.isLt, heq⟩
  let δ : ℝ := (∫ p, g p ∂γ - r) / 2
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) zero_lt_two
  obtain ⟨K, hKB, hK_comp, hK_bd⟩ := exists_compact_subpartition_withDensity N γ hW_int hW_nn B
    hB_meas (by positivity : 0 < δ / (4 * ((N : ℝ) + 1)))
  have hK_disj : ∀ j k : Fin (N + 1), j ≠ k → Disjoint (K j) (K k) := fun j k hne ↦
    (hB_disj j k hne).mono (hKB j) (hKB k)
  obtain ⟨θ, hθ_range, hθ_sum, hθ_on_K⟩ :=
    exists_partition_of_unity_disjoint_compact N K hK_comp hK_disj
  let Mφ : ℝ := ∑ k : Fin (N + 1), ‖(b k).1.1‖
  let MΦ : ℝ := ∑ k : Fin (N + 1), ‖(b k).1.2‖
  let φ : (E × E) →ᵇ ℝ :=
    { toFun := fun p ↦ ∑ k : Fin (N + 1), θ k p * (b k).1.1 p
      continuous_toFun := continuous_finset_sum_fun Finset.univ
        (fun k p ↦ θ k p * (b k).1.1 p) fun k _ ↦ (θ k).continuous.mul (b k).1.1.continuous
      map_bounded' := ⟨2 * Mφ, fun z₁ z₂ ↦ by
        rw [Real.dist_eq, abs_sub_le_iff]
        have hb (z : E × E) : |∑ k : Fin (N + 1), θ k z * (b k).1.1 z| ≤ Mφ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (hθ_range k z).1]
            exact (mul_le_mul (hθ_range k z).2 ((b k).1.1.norm_coe_le_norm z)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        have h1 := abs_le.mp (hb z₁); have h2 := abs_le.mp (hb z₂)
        constructor <;> linarith⟩ }
  let Φ : (E × E) →ᵇ E :=
    { toFun := fun p ↦ ∑ k : Fin (N + 1), θ k p • (b k).1.2 p
      continuous_toFun := continuous_finset_sum_fun Finset.univ
        (fun k p ↦ θ k p • (b k).1.2 p) fun k _ ↦ (θ k).continuous.smul (b k).1.2.continuous
      map_bounded' := ⟨2 * MΦ, fun z₁ z₂ ↦ by
        rw [dist_eq_norm]
        have hb (z : E × E) : ‖∑ k : Fin (N + 1), θ k z • (b k).1.2 z‖ ≤ MΦ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hθ_range k z).1]
            exact (mul_le_mul (hθ_range k z).2 ((b k).1.2.norm_coe_le_norm z)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        exact (norm_sub_le _ _).trans (by linarith [hb z₁, hb z₂])⟩ }
  let a : AdmissibleAffineBCF X Y c := ⟨(φ, Φ), fun x hx y hy z ↦ by
    by_cases hc_top : c (x, y, z) = ⊤
    · simp [hc_top]
    · have hcomb : φ (x, y) + ⟪Φ (x, y), z⟫ =
          ∑ k : Fin (N + 1), θ k (x, y) * ((b k).1.1 (x, y) + ⟪(b k).1.2 (x, y), z⟫) := by
        simp only [φ, Φ, BoundedContinuousFunction.coe_mk, sum_inner, inner_smul_left,
          RCLike.conj_to_real, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      have hbot_c : c (x, y, z) ≠ ⊥ :=
        ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) ((b 0).2 x hx y hy z))
      have hle_each : ∀ k : Fin (N + 1),
          (b k).1.1 (x, y) + ⟪(b k).1.2 (x, y), z⟫ ≤ (c (x, y, z)).toReal := fun k ↦ by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hc_top hbot_c]
        exact (b k).2 x hx y hy z
      have hreal : φ (x, y) + ⟪Φ (x, y), z⟫ ≤ (c (x, y, z)).toReal := by
        rw [hcomb]
        calc ∑ k : Fin (N + 1), θ k (x, y) * ((b k).1.1 (x, y) + ⟪(b k).1.2 (x, y), z⟫)
            ≤ ∑ k : Fin (N + 1), θ k (x, y) * (c (x, y, z)).toReal :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hle_each k) (hθ_range k (x, y)).1
          _ = (∑ k : Fin (N + 1), θ k (x, y)) * (c (x, y, z)).toReal :=
              (Finset.sum_mul _ _ _).symm
          _ = (c (x, y, z)).toReal := by rw [hθ_sum (x, y), one_mul]
      rw [← EReal.coe_toReal hc_top hbot_c, EReal.coe_le_coe_iff]
      exact hreal⟩
  refine ⟨a, ?_⟩
  have heval : weakEvalScalar γ.toSignedMeasure a.1.1 + weakEvalVec (γ.withDensityᵥ ζ) a.1.2 =
      ∫ p, (φ p + ⟪Φ p, ζ p⟫) ∂γ := by
    rw [weakEvalScalar_apply, VectorMeasure.integral_mul_toSignedMeasure, weakEvalVec_apply,
      integral_inner_withDensityᵥ hζ_int (vectorMeasure_integrable_of_bounded _
        a.1.2.continuous.aestronglyMeasurable (fun p ↦ a.1.2.norm_coe_le_norm p))]
    have hint1 : Integrable (fun p ↦ a.1.1 p) γ := a.1.1.integrable γ
    have hint2 : Integrable (fun p ↦ ⟪a.1.2 p, ζ p⟫) γ :=
      (hζ_int.norm.const_mul ‖a.1.2‖).mono'
        (a.1.2.continuous.aestronglyMeasurable.inner hζ_int.aestronglyMeasurable)
        (ae_of_all γ fun p ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (a.1.2.norm_coe_le_norm p) (norm_nonneg _)))
    exact (integral_add hint1 hint2).symm
  rw [heval]
  let f_diff : (E × E) → ℝ := fun p ↦ g p - (φ p + ⟪Φ p, ζ p⟫)
  have hf_int_a : Integrable (fun p ↦ φ p + ⟪Φ p, ζ p⟫) γ := by
    have h1 : Integrable (fun p ↦ φ p) γ := φ.integrable γ
    have h2 : Integrable (fun p ↦ ⟪Φ p, ζ p⟫) γ :=
      (hζ_int.norm.const_mul ‖Φ‖).mono'
        (Φ.continuous.aestronglyMeasurable.inner hζ_int.aestronglyMeasurable)
        (ae_of_all γ fun p ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (Φ.norm_coe_le_norm p) (norm_nonneg _)))
    exact h1.add h2
  have hg_int : Integrable g γ :=
    hW_int.mono' hg_meas.aestronglyMeasurable (ae_of_all γ fun p ↦ by
      rw [Real.norm_eq_abs]; exact hg_le_W p)
  have hf_diff_int : Integrable f_diff γ := hg_int.sub hf_int_a
  have hzero_on_K : ∀ k : Fin (N + 1), ∀ p ∈ K k, f_diff p = 0 := fun k p hp ↦ by
    have hval_a : φ p + ⟪Φ p, ζ p⟫ = val k.1 p := by
      have hcomb : φ p + ⟪Φ p, ζ p⟫ = ∑ j : Fin (N + 1), θ j p * val j.1 p := by
        simp only [φ, Φ, val, BoundedContinuousFunction.coe_mk, sum_inner, inner_smul_left,
          RCLike.conj_to_real, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hcomb, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hθ_on_K k j p hp, hjk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [hθ_on_K k k p hp]
    have hg_eq : val k.1 p = g p := (hKB k hp).1
    simp [f_diff, hval_a, hg_eq]
  have hbd_f : ∀ p, f_diff p ≤ 2 * W p := fun p ↦ by
    have hcomb : φ p + ⟪Φ p, ζ p⟫ = ∑ k : Fin (N + 1), θ k p * val k.1 p := by
      simp only [φ, Φ, val, BoundedContinuousFunction.coe_mk, sum_inner, inner_smul_left,
        RCLike.conj_to_real, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have ha_abs : |φ p + ⟪Φ p, ζ p⟫| ≤ W p := by
      rw [hcomb]
      calc |∑ k : Fin (N + 1), θ k p * val k.1 p|
          ≤ ∑ k : Fin (N + 1), |θ k p * val k.1 p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (N + 1), θ k p * W p := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (hθ_range k p).1]
            exact mul_le_mul_of_nonneg_left (hval_le_W k.1 (Finset.mem_range.mpr k.isLt) p)
              (hθ_range k p).1
        _ = (∑ k : Fin (N + 1), θ k p) * W p := (Finset.sum_mul _ _ _).symm
        _ = W p := by rw [hθ_sum p, one_mul]
    linarith [abs_le.mp (hg_le_W p), abs_le.mp ha_abs]
  let K_union : Set (E × E) := ⋃ k : Fin (N + 1), K k
  have hKU_meas : MeasurableSet K_union :=
    MeasurableSet.iUnion fun k ↦ (hK_comp k).isClosed.measurableSet
  have hBkK_meas : ∀ k : Fin (N + 1), MeasurableSet (B k \ K k) := fun k ↦
    (hB_meas k).diff (hK_comp k).isClosed.measurableSet
  have hcov_ind : ∀ p, K_unionᶜ.indicator f_diff p ≤
      ∑ k : Fin (N + 1), (B k \ K k).indicator (fun q ↦ 2 * W q) p := fun p ↦ by
    by_cases hp : p ∈ K_unionᶜ
    · obtain ⟨k₀, hk0⟩ := hB_cov p
      have hpk0 : p ∈ B k₀ \ K k₀ := ⟨hk0, fun hmem ↦ hp (mem_iUnion.mpr ⟨k₀, hmem⟩)⟩
      rw [Set.indicator_of_mem hp]
      calc f_diff p ≤ 2 * W p := hbd_f p
        _ = (B k₀ \ K k₀).indicator (fun q ↦ 2 * W q) p :=
            (Set.indicator_of_mem hpk0 (fun q ↦ 2 * W q)).symm
        _ ≤ ∑ k : Fin (N + 1), (B k \ K k).indicator (fun q ↦ 2 * W q) p :=
            Finset.single_le_sum
              (f := fun k ↦ (B k \ K k).indicator (fun q ↦ 2 * W q) p)
              (fun j _ ↦ Set.indicator_nonneg (fun q _ ↦ mul_nonneg zero_le_two (hW_nn q)) p)
              (Finset.mem_univ k₀)
    · rw [Set.indicator_of_notMem hp]
      exact Finset.sum_nonneg fun j _ ↦
        Set.indicator_nonneg (fun q _ ↦ mul_nonneg zero_le_two (hW_nn q)) p
  have hint_diff_le : ∫ p, f_diff p ∂γ ≤ ∑ k : Fin (N + 1), ∫ p in B k \ K k, 2 * W p ∂γ := by
    have hsplit : ∫ p, f_diff p ∂γ = ∫ p, K_unionᶜ.indicator f_diff p ∂γ := by
      rw [integral_indicator hKU_meas.compl, ← integral_add_compl hKU_meas hf_diff_int]
      have h0 : ∫ p in K_union, f_diff p ∂γ = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by
        obtain ⟨k, hpk⟩ := mem_iUnion.mp hp
        exact hzero_on_K k p hpk
      rw [h0, zero_add]
    have hind_int : ∀ k : Fin (N + 1),
        Integrable ((B k \ K k).indicator (fun q ↦ 2 * W q)) γ := fun k ↦
      (hW_int.const_mul 2).integrableOn.integrable_indicator (hBkK_meas k)
    calc ∫ p, f_diff p ∂γ = ∫ p, K_unionᶜ.indicator f_diff p ∂γ := hsplit
      _ ≤ ∫ p, ∑ k : Fin (N + 1), (B k \ K k).indicator (fun q ↦ 2 * W q) p ∂γ :=
          integral_mono (hf_diff_int.integrableOn.integrable_indicator hKU_meas.compl)
            (integrable_finsetSum Finset.univ fun k _ ↦ hind_int k) hcov_ind
      _ = ∑ k : Fin (N + 1), ∫ p, (B k \ K k).indicator (fun q ↦ 2 * W q) p ∂γ :=
          integral_finset_sum_fun Finset.univ _ fun k _ ↦ hind_int k
      _ = ∑ k : Fin (N + 1), ∫ p in B k \ K k, 2 * W p ∂γ :=
          Finset.sum_congr rfl fun k _ ↦ integral_indicator (hBkK_meas k)
  have hterm_lt : ∀ k : Fin (N + 1),
      ∫ p in B k \ K k, 2 * W p ∂γ ≤ δ / (2 * ((N : ℝ) + 1)) := fun k ↦ by
    rw [integral_const_mul]
    calc 2 * ∫ p in B k \ K k, W p ∂γ
        ≤ 2 * (δ / (4 * ((N : ℝ) + 1))) := mul_le_mul_of_nonneg_left (hK_bd k) zero_le_two
      _ = δ / (2 * ((N : ℝ) + 1)) := by field_simp; ring
  have hsum_bd : ∫ p, f_diff p ∂γ ≤ δ / 2 := by
    calc ∫ p, f_diff p ∂γ ≤ ∑ k : Fin (N + 1), ∫ p in B k \ K k, 2 * W p ∂γ := hint_diff_le
      _ ≤ ∑ _k : Fin (N + 1), δ / (2 * ((N : ℝ) + 1)) := Finset.sum_le_sum fun k _ ↦ hterm_lt k
      _ = ((N : ℝ) + 1) * (δ / (2 * ((N : ℝ) + 1))) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = δ / 2 := by field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]
  have hf_sub : ∫ p, f_diff p ∂γ = ∫ p, g p ∂γ - ∫ p, (φ p + ⟪Φ p, ζ p⟫) ∂γ :=
    integral_sub hg_int hf_int_a
  dsimp only [δ] at hsum_bd
  linarith

/-- **Fenchel-duality representation** of `m2otFunctional`: under `(H1)`--`(H3)` on closed sets
`X, Y`, `m2otFunctional X Y c p` equals the supremum `affineDualSup X Y c p` over bounded
continuous affine minorants. -/
theorem m2otFunctional_eq_affineDualSup {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c)
    (p : BimartingaleMeasurePair E) :
    m2otFunctional X Y c p = affineDualSup X Y c p := by
  classical
  have hc_orig := hc
  rw [isAdmissibleCostOn_def, hasCostH1_def, hasCostH2_def, hasCostH3_def] at hc
  refine le_antisymm ?_ ?_
  · by_cases hneg : p.gamma.toJordanDecomposition.negPart = 0
    swap
    · have h1 : m2otFunctional X Y c p = ⊤ := by simp [m2otFunctional_def, hneg]
      rw [h1, affineDualSup_eq_top_of_negPart_ne_zero hc.1.2.2.choose_spec hneg]
    by_cases hcompl : p.gamma.toJordanDecomposition.posPart (X ×ˢ Y)ᶜ = 0
    swap
    · have h1 : m2otFunctional X Y c p = ⊤ := by simp [m2otFunctional_def, hneg, hcompl]
      rw [h1, affineDualSup_eq_top_of_posPart_compl_ne_zero hX hY hc.1.2.2.choose_spec hneg hcompl]
    by_cases hac : p.q ≪ᵥ p.gamma.toJordanDecomposition.posPart.toENNRealVectorMeasure
    swap
    · have h1 : m2otFunctional X Y c p = ⊤ := by simp [m2otFunctional_def, hneg, hcompl, hac]
      rw [h1, affineDualSup_eq_top_of_not_ac hc_orig.2.2 hneg hac]
    let γ : Measure (E × E) := p.gamma.toJordanDecomposition.posPart
    have hγ_fin : IsFiniteMeasure γ := inferInstance
    have hp_eq : p.gamma = γ.toSignedMeasure := eq_posPart_toSignedMeasure_of_negPart_eq_zero hneg
    let ζ : E × E → E := vecRnDeriv p.q γ
    have hζ_meas : Measurable ζ := measurable_vecRnDeriv p.q γ
    have hζ_int : Integrable ζ γ := integrable_vecRnDeriv p.q γ
    have hq_eq : p.q = γ.withDensityᵥ ζ :=
      ((absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq p.q γ).mp hac).symm
    have hfunc_eq : m2otFunctional X Y c p = erealIntegral γ (fun z ↦ c (z.1, z.2, ζ z)) := by
      conv_lhs => rw [show p = ⟨γ.toSignedMeasure, p.q⟩ from BimartingaleMeasurePair.ext hp_eq rfl]
      exact m2otFunctional_eq_erealIntegral hcompl hac
    rw [hfunc_eq]
    by_contra hlt
    have hlt' : affineDualSup X Y c p < erealIntegral γ (fun z ↦ c (z.1, z.2, ζ z)) :=
      lt_of_not_ge hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt'
    obtain ⟨b, ⟨C₀, hC₀_b, hC₀⟩, hb_sup⟩ := exists_countable_bcf_minorants hc_orig
    let g : ℕ → (E × E) → ℝ := fun n z ↦
      Finset.sup' (Finset.range (n + 1)) (nonempty_range_succ n)
        (fun k ↦ (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫)
    have hg_mono : Monotone fun n z ↦ ENNReal.ofReal (g n z - C₀) :=
      monotone_nat_of_le_succ fun n z ↦ ENNReal.ofReal_le_ofReal (by
        dsimp only [g]
        linarith [Finset.sup'_mono (fun k ↦ (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫)
          (Finset.range_mono (Nat.le_succ (n + 1))) (nonempty_range_succ n)])
    have hgn_meas : ∀ n, Measurable (g n) :=
      measurable_sup'_range (fun k z ↦ (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫) fun k ↦
        (b k).1.1.continuous.measurable.add
          (continuous_inner.measurable.comp ((b k).1.2.continuous.measurable.prodMk hζ_meas))
    have hg_meas : ∀ n, Measurable (fun z ↦ ENNReal.ofReal (g n z - C₀)) := fun n ↦
      ((hgn_meas n).sub measurable_const).ennreal_ofReal
    have hc_aem : AEMeasurable (fun z ↦ c (z.1, z.2, ζ z)) γ :=
      aemeasurable_cost_comp_of_lscOn hX hY hc.1.1 hcompl hζ_meas
    have hsup_ae : ∀ᵐ z ∂γ,
        (⨆ n : ℕ, ENNReal.ofReal (g n z - C₀)) = (c (z.1, z.2, ζ z) - (C₀ : EReal)).toENNReal := by
      filter_upwards [ae_iff.mpr hcompl] with z hz
      have hcz : c (z.1, z.2, ζ z) =
          ⨆ k : ℕ, (((b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫ : ℝ) : EReal) :=
        (hb_sup z.1 hz.1 z.2 hz.2 (ζ z)).symm
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · have hle_n : ((g n z : ℝ) : EReal) ≤ c (z.1, z.2, ζ z) := by
          dsimp only [g]
          obtain ⟨k, _, hgk⟩ := Finset.exists_mem_eq_sup' (nonempty_range_succ n)
            (fun k ↦ (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫)
          rw [hgk]; exact (b k).2 z.1 hz.1 z.2 hz.2 (ζ z)
        calc ENNReal.ofReal (g n z - C₀)
            = (((g n z : ℝ) : EReal) - (C₀ : EReal)).toENNReal := by
              rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
          _ ≤ (c (z.1, z.2, ζ z) - (C₀ : EReal)).toENNReal :=
              EReal.toENNReal_le_toENNReal (EReal.sub_le_sub hle_n le_rfl)
      · by_contra hnot
        obtain ⟨s, hs_gt, hs_lt⟩ := exists_between (lt_of_not_ge hnot)
        have hs_fin : s < ⊤ := lt_of_lt_of_le hs_lt le_top
        have hst : ((s.toReal + C₀ : ℝ) : EReal) < c (z.1, z.2, ζ z) := by
          have hs_le : (s : EReal) < c (z.1, z.2, ζ z) - (C₀ : EReal) := by
            have h0 : 0 ≤ c (z.1, z.2, ζ z) - (C₀ : EReal) :=
              (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _))
                (Or.inr (EReal.coe_ne_bot _))).mpr (hC₀ z.1 hz.1 z.2 hz.2 (ζ z))
            calc (s : EReal) < (((c (z.1, z.2, ζ z) - (C₀ : EReal)).toENNReal : ℝ≥0∞) : EReal) :=
                  EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hs_lt
              _ = c (z.1, z.2, ζ z) - (C₀ : EReal) := EReal.coe_toENNReal h0
          rw [← EReal.coe_ennreal_toReal hs_fin.ne] at hs_le
          have hadd := EReal.add_lt_add_of_lt_of_le hs_le (le_refl (C₀ : EReal)) (by simp) (by simp)
          rw [← EReal.coe_add] at hadd
          simpa [EReal.sub_add_cancel] using hadd
        rw [hcz] at hst
        obtain ⟨k, hk⟩ := lt_iSup_iff.mp hst
        have hk_lt : s.toReal < (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫ - C₀ := by
          linarith [EReal.coe_lt_coe_iff.mp hk]
        have hle_g : (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫ ≤ g k z :=
          Finset.le_sup' (fun m ↦ (b m).1.1 z + ⟪(b m).1.2 z, ζ z⟫)
            (Finset.mem_range.mpr (Nat.lt_succ_self k))
        have hs_le' : s ≤ ⨆ n : ℕ, ENNReal.ofReal (g n z - C₀) :=
          calc s = ENNReal.ofReal s.toReal := (ENNReal.ofReal_toReal hs_fin.ne).symm
            _ ≤ ENNReal.ofReal (g k z - C₀) := ENNReal.ofReal_le_ofReal (by linarith)
            _ ≤ ⨆ n : ℕ, ENNReal.ofReal (g n z - C₀) :=
                le_iSup (fun n ↦ ENNReal.ofReal (g n z - C₀)) k
        exact absurd hs_le' (not_le_of_gt hs_gt)
    have hc_shift : erealIntegral γ (fun z ↦ c (z.1, z.2, ζ z)) =
        ((C₀ * γ.real Set.univ : ℝ) : EReal) +
          ((∫⁻ z, (c (z.1, z.2, ζ z) - (C₀ : EReal)).toENNReal ∂γ : ℝ≥0∞) : EReal) := by
      let c' : E × E → EReal := fun z ↦ if z ∈ X ×ˢ Y then c (z.1, z.2, ζ z) else (C₀ : EReal)
      have hc'_eq : (fun z ↦ c (z.1, z.2, ζ z)) =ᵐ[γ] c' := by
        filter_upwards [ae_iff.mpr hcompl] with z hz
        dsimp only [c']
        simp only [hz, ↓reduceIte]
      have hc'_aem : AEMeasurable c' γ := hc_aem.congr hc'_eq
      have hc'_ge : ∀ z, (C₀ : EReal) ≤ c' z := fun z ↦ by
        dsimp only [c']; split_ifs with hz
        · exact hC₀ z.1 hz.1 z.2 hz.2 (ζ z)
        · exact le_rfl
      have h1 := erealIntegral_congr_ae hc'_eq
      have h2 := erealIntegral_eq_add_lintegral_sub_const hc'_aem hc'_ge
      have h3 : ∫⁻ z, (c' z - (C₀ : EReal)).toENNReal ∂γ =
          ∫⁻ z, (c (z.1, z.2, ζ z) - (C₀ : EReal)).toENNReal ∂γ :=
        lintegral_congr_ae (hc'_eq.symm.mono fun z hz ↦ by dsimp only; rw [hz])
      rw [h1, h2, h3]
    have hlint_eq : ∫⁻ z, (c (z.1, z.2, ζ z) - (C₀ : EReal)).toENNReal ∂γ =
        ⨆ n : ℕ, ∫⁻ z, ENNReal.ofReal (g n z - C₀) ∂γ := by
      rw [← lintegral_iSup hg_meas hg_mono]
      exact lintegral_congr_ae (EventuallyEq.symm hsup_ae)
    rw [hc_shift, hlint_eq] at hr_lt
    have hr_sub : ((r - C₀ * γ.real Set.univ : ℝ) : EReal) <
        ((⨆ n : ℕ, ∫⁻ z, ENNReal.ofReal (g n z - C₀) ∂γ : ℝ≥0∞) : EReal) := by
      have h := EReal.add_lt_add_iff_coe_left (-(C₀ * γ.real Set.univ)) |>.mpr hr_lt
      rw [← EReal.coe_add, ← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
        zero_add, add_comm (-(C₀ * γ.real Set.univ)) r, ← sub_eq_add_neg] at h
      exact h
    have hexN : ∃ N : ℕ, r - C₀ * γ.real Set.univ < ∫ z, (g N z - C₀) ∂γ := by
      by_cases hneg_r : r - C₀ * γ.real Set.univ < 0
      · refine ⟨0, lt_of_lt_of_le hneg_r (integral_nonneg (f := fun z ↦ g 0 z - C₀) fun z ↦ ?_)⟩
        have hle0 : (b 0).1.1 z + ⟪(b 0).1.2 z, ζ z⟫ ≤ g 0 z :=
          Finset.le_sup' (f := fun k ↦ (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫)
            (Finset.mem_range.mpr (Nat.zero_lt_succ 0))
        have h0_eq : (b 0).1.1 z + ⟪(b 0).1.2 z, ζ z⟫ = C₀ := by
          rw [(hC₀_b z).1, (hC₀_b z).2, inner_zero_left, add_zero]
        exact sub_nonneg.mpr (by linarith)
      · have hr_enn : ENNReal.ofReal (r - C₀ * γ.real Set.univ) <
            ⨆ n : ℕ, ∫⁻ z, ENNReal.ofReal (g n z - C₀) ∂γ := by
          rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
            max_eq_left (not_lt.mp hneg_r)]
          exact hr_sub
        obtain ⟨N, hN⟩ := lt_iSup_iff.mp hr_enn
        refine ⟨N, ?_⟩
        have hgn_int : Integrable (fun z ↦ g N z - C₀) γ := by
          have hval_int : ∀ k, Integrable (fun z ↦ (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫) γ := fun k ↦
            ((b k).1.1.integrable γ).add (((hζ_int.norm.const_mul ‖(b k).1.2‖).mono'
              ((b k).1.2.continuous.aestronglyMeasurable.inner hζ_int.aestronglyMeasurable)
              (ae_of_all γ fun p ↦ by
                rw [Real.norm_eq_abs]
                exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
                  ((b k).1.2.norm_coe_le_norm p) (norm_nonneg _)))))
          let W₀ : (E × E) → ℝ := fun z ↦ ∑ k ∈ Finset.range (N + 1),
            |(b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫|
          have hW0_int : Integrable W₀ γ := integrable_finsetSum _ fun k _ ↦ (hval_int k).norm
          refine (hW0_int.add (integrable_const |C₀|)).mono'
            (((hgn_meas N).aemeasurable.aestronglyMeasurable).sub
              measurable_const.aestronglyMeasurable)
            (ae_of_all γ fun z ↦ ?_)
          rw [Real.norm_eq_abs]
          obtain ⟨k, hk, hgk⟩ := Finset.exists_mem_eq_sup' (nonempty_range_succ N)
            (fun k ↦ (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫)
          have hle_W : |g N z| ≤ W₀ z := by
            simpa [g, hgk, W₀] using Finset.single_le_sum
              (fun j _ ↦ abs_nonneg ((b j).1.1 z + ⟪(b j).1.2 z, ζ z⟫)) hk
          exact (abs_sub _ _).trans (add_le_add hle_W le_rfl)
        have hnn : ∀ z, 0 ≤ g N z - C₀ := fun z ↦ by
          have hle0 : (b 0).1.1 z + ⟪(b 0).1.2 z, ζ z⟫ ≤ g N z :=
            Finset.le_sup' (f := fun k ↦ (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫)
              (Finset.mem_range.mpr (Nat.zero_lt_succ N))
          have h0_eq : (b 0).1.1 z + ⟪(b 0).1.2 z, ζ z⟫ = C₀ := by
            rw [(hC₀_b z).1, (hC₀_b z).2, inner_zero_left, add_zero]
          linarith
        rw [← ofReal_integral_eq_lintegral_ofReal hgn_int (ae_of_all γ hnn)] at hN
        by_contra hle
        exact (ENNReal.ofReal_le_ofReal (not_lt.mp hle)).not_gt hN
    obtain ⟨N, hN⟩ := hexN
    have hr_gN : r < ∫ z, g N z ∂γ := by
      have hgn_int : Integrable (g N) γ := by
        have hval_int : ∀ k, Integrable (fun z ↦ (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫) γ := fun k ↦
          ((b k).1.1.integrable γ).add (((hζ_int.norm.const_mul ‖(b k).1.2‖).mono'
            ((b k).1.2.continuous.aestronglyMeasurable.inner hζ_int.aestronglyMeasurable)
            (ae_of_all γ fun p ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
                ((b k).1.2.norm_coe_le_norm p) (norm_nonneg _)))))
        let W₀ : (E × E) → ℝ := fun z ↦ ∑ k ∈ Finset.range (N + 1),
          |(b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫|
        refine (integrable_finsetSum (Finset.range (N + 1)) fun k _ ↦ (hval_int k).norm).mono'
          ((hgn_meas N).aemeasurable.aestronglyMeasurable) (ae_of_all γ fun z ↦ ?_)
        rw [Real.norm_eq_abs]
        obtain ⟨k, hk, hgk⟩ := Finset.exists_mem_eq_sup' (nonempty_range_succ N)
          (fun k ↦ (b k).1.1 z + ⟪(b k).1.2 z, ζ z⟫)
        simpa [g, hgk, W₀] using Finset.single_le_sum
          (fun j _ ↦ abs_nonneg ((b j).1.1 z + ⟪(b j).1.2 z, ζ z⟫)) hk
      rw [integral_sub hgn_int (integrable_const C₀), integral_const, smul_eq_mul,
        mul_comm (γ.real Set.univ) C₀] at hN
      linarith
    obtain ⟨a, ha⟩ := exists_bcf_integral_gt_of_lt_max hζ_meas hζ_int b N hr_gN
    rw [← hp_eq, ← hq_eq] at ha
    have ha' : (r : EReal) < affineDualSup X Y c p :=
      (EReal.coe_lt_coe_iff.mpr ha).trans_le (by
        rw [affineDualSup_def]
        exact le_iSup (fun d : AdmissibleAffineBCF X Y c ↦
          ((weakEvalScalar p.gamma d.1.1 + weakEvalVec p.q d.1.2 : ℝ) : EReal)) a)
    exact absurd ha' (not_lt_of_ge hr_gt.le)
  · rw [affineDualSup_def]
    refine iSup_le fun a ↦ ?_
    by_cases hcond : p.gamma.toJordanDecomposition.negPart = 0 ∧
        p.gamma.toJordanDecomposition.posPart (X ×ˢ Y)ᶜ = 0 ∧
        p.q ≪ᵥ p.gamma.toJordanDecomposition.posPart.toENNRealVectorMeasure
    · rcases hcond with ⟨hneg, hcompl, hac⟩
      let γ : Measure (E × E) := p.gamma.toJordanDecomposition.posPart
      have hγ_fin : IsFiniteMeasure γ := inferInstance
      have hp_eq : p.gamma = γ.toSignedMeasure := eq_posPart_toSignedMeasure_of_negPart_eq_zero hneg
      let ζ : E × E → E := vecRnDeriv p.q γ
      have hζ_int : Integrable ζ γ := integrable_vecRnDeriv p.q γ
      have hq_eq : p.q = γ.withDensityᵥ ζ :=
        ((absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq p.q γ).mp hac).symm
      have hfunc_eq : m2otFunctional X Y c p = erealIntegral γ (fun z ↦ c (z.1, z.2, ζ z)) := by
        conv_lhs =>
          rw [show p = ⟨γ.toSignedMeasure, p.q⟩ from BimartingaleMeasurePair.ext hp_eq rfl]
        exact m2otFunctional_eq_erealIntegral hcompl hac
      rw [hfunc_eq]
      have hint_a : Integrable (fun z ↦ a.1.1 z + ⟪a.1.2 z, ζ z⟫) γ :=
        (a.1.1.integrable γ).add ((hζ_int.norm.const_mul ‖a.1.2‖).mono'
          (a.1.2.continuous.aestronglyMeasurable.inner hζ_int.aestronglyMeasurable)
          (ae_of_all γ fun z ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
              (a.1.2.norm_coe_le_norm z) (norm_nonneg _))))
      have heval_a : weakEvalScalar p.gamma a.1.1 + weakEvalVec p.q a.1.2 =
          ∫ z, (a.1.1 z + ⟪a.1.2 z, ζ z⟫) ∂γ := by
        rw [hp_eq, hq_eq, weakEvalScalar_apply, VectorMeasure.integral_mul_toSignedMeasure,
          weakEvalVec_apply, integral_inner_withDensityᵥ hζ_int (vectorMeasure_integrable_of_bounded
            _ a.1.2.continuous.aestronglyMeasurable (fun z ↦ a.1.2.norm_coe_le_norm z))]
        exact (integral_add (a.1.1.integrable γ) ((hζ_int.norm.const_mul ‖a.1.2‖).mono'
          (a.1.2.continuous.aestronglyMeasurable.inner hζ_int.aestronglyMeasurable)
          (ae_of_all γ fun z ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
              (a.1.2.norm_coe_le_norm z) (norm_nonneg _))))).symm
      rw [heval_a, ← erealIntegral_coe_of_integrable hint_a]
      refine erealIntegral_mono_ae ?_ ?_
      · have hneg_lt : ∫⁻ z, (-((a.1.1 z + ⟪a.1.2 z, ζ z⟫ : ℝ) : EReal)).toENNReal ∂γ < ⊤ :=
          calc ∫⁻ z, (-((a.1.1 z + ⟪a.1.2 z, ζ z⟫ : ℝ) : EReal)).toENNReal ∂γ
              ≤ ∫⁻ z, ‖-(a.1.1 z + ⟪a.1.2 z, ζ z⟫)‖ₑ ∂γ := by
                  refine lintegral_mono fun z ↦ ?_
                  rw [← EReal.coe_neg, EReal.real_coe_toENNReal, Real.eNorm_eq_ofReal_abs]
                  exact ENNReal.ofReal_le_ofReal (le_abs_self _)
            _ < ⊤ := hint_a.neg.2
        exact hneg_lt.ne
      · filter_upwards [ae_iff.mpr hcompl] with z hz
        exact a.2 z.1 hz.1 z.2 hz.2 (ζ z)
    · have htop : m2otFunctional X Y c p = ⊤ := by simp [m2otFunctional_def, hcond]
      rw [htop]; exact le_top

/-- **Weak-* lower semicontinuity of the `(M²OT)` functional**: under `(H1)`--`(H3)` on closed
sets `X, Y`, `m2otFunctional X Y c` is weakly lower semicontinuous on
`BimartingaleMeasurePair E`. -/
theorem lowerSemicontinuous_m2otFunctional {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c) :
    LowerSemicontinuous (m2otFunctional X Y c : BimartingaleMeasurePair E → EReal) := by
  have heq : (m2otFunctional X Y c : BimartingaleMeasurePair E → EReal) = affineDualSup X Y c :=
    funext (m2otFunctional_eq_affineDualSup hX hY hc)
  rw [heq, funext (affineDualSup_def X Y c)]
  refine lowerSemicontinuous_iSup fun a ↦ ?_
  have hcont_r : Continuous fun p : BimartingaleMeasurePair E ↦
      weakEvalScalar p.gamma a.1.1 + weakEvalVec p.q a.1.2 := by
    rw [continuous_iff_continuousAt]
    intro p₀
    have ht1 : Tendsto (fun p : BimartingaleMeasurePair E ↦ weakEvalScalar p.gamma a.1.1)
        (𝓝 p₀) (𝓝 (weakEvalScalar p₀.gamma a.1.1)) := by
      simpa only [weakEvalScalar_apply, id_eq] using
        (tendsto_bimartingaleMeasurePair_iff.mp (tendsto_id (x := 𝓝 p₀))).1 a.1.1
    have ht2 : Tendsto (fun p : BimartingaleMeasurePair E ↦ weakEvalVec p.q a.1.2)
        (𝓝 p₀) (𝓝 (weakEvalVec p₀.q a.1.2)) := by
      simpa only [weakEvalVec_apply, id_eq] using
        (tendsto_bimartingaleMeasurePair_iff.mp (tendsto_id (x := 𝓝 p₀))).2 a.1.2
    exact ht1.add ht2
  exact (continuous_coe_real_ereal.comp hcont_r).lowerSemicontinuous

/-- **Convexity of the `(M²OT)` epigraph**: under `(H1)`--`(H3)` on closed sets `X, Y`,
the epigraph of `m2otFunctional X Y c` is convex in `BimartingaleMeasurePair E`. -/
theorem convex_epigraph_m2otFunctional {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c) :
    Convex ℝ { q : BimartingaleMeasurePair E × ℝ | m2otFunctional X Y c q.1 ≤ (q.2 : EReal) } := by
  rintro ⟨p₁, t₁⟩ ht₁ ⟨p₂, t₂⟩ ht₂ r₁ r₂ hr₁ hr₂ hr12
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    m2otFunctional_eq_affineDualSup hX hY hc, affineDualSup_def] at ht₁ ht₂ ⊢
  refine iSup_le fun a ↦ ?_
  have hle1 : weakEvalScalar p₁.gamma a.1.1 + weakEvalVec p₁.q a.1.2 ≤ t₁ :=
    EReal.coe_le_coe_iff.mp ((le_iSup (fun d : AdmissibleAffineBCF X Y c ↦
      ((weakEvalScalar p₁.gamma d.1.1 + weakEvalVec p₁.q d.1.2 : ℝ) : EReal)) a).trans ht₁)
  have hle2 : weakEvalScalar p₂.gamma a.1.1 + weakEvalVec p₂.q a.1.2 ≤ t₂ :=
    EReal.coe_le_coe_iff.mp ((le_iSup (fun d : AdmissibleAffineBCF X Y c ↦
      ((weakEvalScalar p₂.gamma d.1.1 + weakEvalVec p₂.q d.1.2 : ℝ) : EReal)) a).trans ht₂)
  have hlin_sc : weakEvalScalar (r₁ • p₁ + r₂ • p₂).gamma a.1.1 =
      r₁ * weakEvalScalar p₁.gamma a.1.1 + r₂ * weakEvalScalar p₂.gamma a.1.1 := by
    simp only [BimartingaleMeasurePair.add_gamma, BimartingaleMeasurePair.smul_gamma,
      weakEvalScalar_apply]
    have h1 : (r₁ • p₁.gamma).Integrable a.1.1 := vectorMeasure_integrable_of_bounded _
      a.1.1.continuous.aestronglyMeasurable (fun z ↦ a.1.1.norm_coe_le_norm z)
    have h2 : (r₂ • p₂.gamma).Integrable a.1.1 := vectorMeasure_integrable_of_bounded _
      a.1.1.continuous.aestronglyMeasurable (fun z ↦ a.1.1.norm_coe_le_norm z)
    rw [VectorMeasure.integral_add_vectorMeasure h1 h2,
      VectorMeasure.integral_smul_vectorMeasure _ r₁,
      VectorMeasure.integral_smul_vectorMeasure _ r₂, smul_eq_mul, smul_eq_mul]
  have hlin_vec : weakEvalVec (r₁ • p₁ + r₂ • p₂).q a.1.2 =
      r₁ * weakEvalVec p₁.q a.1.2 + r₂ * weakEvalVec p₂.q a.1.2 := by
    simp only [BimartingaleMeasurePair.add_q, BimartingaleMeasurePair.smul_q,
      weakEvalVec_apply]
    have h1 : (r₁ • p₁.q).Integrable a.1.2 := vectorMeasure_integrable_of_bounded _
      a.1.2.continuous.aestronglyMeasurable (fun z ↦ a.1.2.norm_coe_le_norm z)
    have h2 : (r₂ • p₂.q).Integrable a.1.2 := vectorMeasure_integrable_of_bounded _
      a.1.2.continuous.aestronglyMeasurable (fun z ↦ a.1.2.norm_coe_le_norm z)
    rw [VectorMeasure.integral_add_vectorMeasure h1 h2,
      VectorMeasure.integral_smul_vectorMeasure _ r₁,
      VectorMeasure.integral_smul_vectorMeasure _ r₂, smul_eq_mul, smul_eq_mul]
  rw [EReal.coe_le_coe_iff, hlin_sc, hlin_vec]
  nlinarith

end LowerSemicontinuity

end Papers.arxiv_2510_27451
