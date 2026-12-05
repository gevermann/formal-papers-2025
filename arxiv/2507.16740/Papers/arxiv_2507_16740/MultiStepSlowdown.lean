module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence of
   Birkhoff ergodic averages", arXiv:2507.16740 (v1), https://arxiv.org/abs/2507.16740v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16740.TowerSlowdown

/-!
# Multi-Step Rokhlin Tower Induction and Theorem 2 ($\mathbb{Z}^n$-Actions)

This module formalizes the multi-step inductive slowdown construction (lines 68–76 and 95–97 of
`e00slow.tex`) and proves **Theorem 2** (lines 89–94, Russian
Section 4 lines 162–167) on arbitrarily slow convergence of cubic Birkhoff ergodic averages for
ergodic $\mathbb{Z}^n$-actions.

## Main results

- `Papers.arxiv_2507_16740.tendsto_tsum_nat_add_zero`: tail sums `∑' j, f (j + k)` of a summable
  real series converge to `0` as `k → ∞`.
- `Papers.arxiv_2507_16740.tendsto_integral_indicator_iInter_lt`: dominated convergence of stage
  integrals `∫ x, (⋂ j < k, (E j)ᶜ).indicator f₀ x ∂μ` to `∫ x, (⋂ j, (E j)ᶜ).indicator f₀ x ∂μ`.
- `Papers.arxiv_2507_16740.exists_multi_step_slowdown_towers`: inductive construction of scales
  `N k > M k` and Rokhlin cube towers `E k` of measure `ε k` whose surviving set
  `C = ⋂ k, (E k)ᶜ` forces large deviation of `cubeErgodicAverage n (· +ᵥ ·) (N k) (C.indicator f₀)`
  at every stage `k`.
- `Papers.arxiv_2507_16740.exists_slow_convergence_cubeErgodicAverage_indicator` (**Theorem 2**,
  indicator form): for any essentially free ergodic `Fin n → ℤ` action (`1 ≤ n`) on a countably
  separated atomless probability space `(X, μ)`, non-negative integrable `f₀` with `∫ f₀ dμ > 0`,
  positive summable sequence `a k > 0`, scale sequence `M : ℕ → ℕ`, and `ρ > 0`, there exist
  strictly increasing scales `N k > M k` and measurable `C ⊆ X` with `μ.real C > 1 - ρ` such that
  `μ.real {x : |A(x, N k, C.indicator f₀) - ∫ C.indicator f₀ dμ| > a k} → 1`.
- `Papers.arxiv_2507_16740.exists_slow_convergence_cubeErgodicAverage` (**Theorem 2**, observable
  form with initial observable `f₀` and measure tolerance `ρ`): packaged with `f = C.indicator f₀`.
- `Papers.arxiv_2507_16740.exists_slow_convergence_cubeErgodicAverage_l1` (**Theorem 2**, literal
  $L^1$ form): given only an essentially free ergodic `Fin n → ℤ` action (`1 ≤ n`), positive
  summable `a : ℕ → ℝ`, and `M : ℕ → ℕ`, yields strictly increasing `N k > M k` and `f ∈ L¹(X, μ)`
  with `μ.real {x : |A(x, N k, f) - ∫ f dμ| > a k} → 1`.

## Source correspondence

- Lines 68–74 of `e00slow.tex` (multi-step inductive slowdown construction and tail boundary
  estimates): `tendsto_integral_indicator_iInter_lt`, `exists_multi_step_slowdown_towers`.
- Lines 89–98 and 162–171 of `e00slow.tex` (**Theorem 2** and its proof for $\mathbb{Z}^n$-actions):
  `exists_slow_convergence_cubeErgodicAverage_indicator`,
  `exists_slow_convergence_cubeErgodicAverage`,
  `exists_slow_convergence_cubeErgodicAverage_l1`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_2507_16740

/-! ### 1. Tail Sums, Countable Subadditivity, and Stage Integral Convergence -/

section TailHelpers

variable {X : Type*} [MeasurableSpace X]

/-- For a summable real sequence `f : ℕ → ℝ`, the tail sums `∑' j : ℕ, f (j + k)` converge to `0`
as `k → ∞`. -/
theorem tendsto_tsum_nat_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun k : ℕ ↦ ∑' j : ℕ, f (j + k)) atTop (nhds 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (∑' i, f i) - ∑ i ∈ Finset.range k, f i)
      atTop (nhds ((∑' i, f i) - ∑' i, f i)) :=
    tendsto_const_nhds.sub hf.hasSum.tendsto_sum_nat
  rw [sub_self] at h1
  refine h1.congr fun k ↦ ?_
  linarith [hf.sum_add_tsum_nat_add k]

/-- Countable subadditivity for real-valued finite measures: if `μ.real (s i) ≤ b i` for a
non-negative summable sequence `b`, then `μ.real (⋃ i : ℕ, s i) ≤ ∑' i : ℕ, b i`. -/
theorem measureReal_iUnion_le_tsum {μ : Measure X} [IsFiniteMeasure μ] (s : ℕ → Set X)
    {b : ℕ → ℝ} (hb_nonneg : ∀ i, 0 ≤ b i) (hb_sum : Summable b)
    (hs : ∀ i, μ.real (s i) ≤ b i) :
    μ.real (⋃ i : ℕ, s i) ≤ ∑' i : ℕ, b i := by
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hb_nonneg) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hb_nonneg hb_sum]
  refine (measure_iUnion_le s).trans (tsum_le_tsum fun i ↦ ?_)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (s i))]
  exact ENNReal.ofReal_le_ofReal (hs i)

/-- Measurability of the stage-`k` surviving set `⋂ j < k, (E j)ᶜ`. -/
private theorem measurableSet_iInter_lt_compl {E : ℕ → Set X}
    (hE : ∀ j, MeasurableSet (E j)) (k : ℕ) :
    MeasurableSet (⋂ j < k, (E j)ᶜ) :=
  MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hE j).compl

/-- Measurability of the final surviving set `⋂ j : ℕ, (E j)ᶜ`. -/
private theorem measurableSet_iInter_compl {E : ℕ → Set X} (hE : ∀ j, MeasurableSet (E j)) :
    MeasurableSet (⋂ j : ℕ, (E j)ᶜ) :=
  MeasurableSet.iInter fun j ↦ (hE j).compl

omit [MeasurableSpace X] in
/-- Step decomposition of the stage surviving sets:
`(⋂ j < k + 1, (E j)ᶜ) = (E k)ᶜ ∩ (⋂ j < k, (E j)ᶜ)`. -/
theorem iInter_lt_succ_compl_eq (E : ℕ → Set X) (k : ℕ) :
    (⋂ j < k + 1, (E j)ᶜ) = (E k)ᶜ ∩ (⋂ j < k, (E j)ᶜ) := by
  ext x
  simp only [mem_iInter, mem_inter_iff, mem_compl_iff]
  constructor
  · intro h
    exact ⟨h k (Nat.lt_succ_self k), fun j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩
  · rintro ⟨hk, hlt⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
    · exact hlt j h1
    · exact hk

/-- By dominated convergence, the integrals of the stage truncations
`f_k = (⋂ j < k, (E j)ᶜ).indicator f₀` converge to the integral of the final truncation
`f = (⋂ j : ℕ, (E j)ᶜ).indicator f₀`. -/
theorem tendsto_integral_indicator_iInter_lt {μ : Measure X} {f₀ : X → ℝ}
    (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) {E : ℕ → Set X}
    (hE : ∀ j, MeasurableSet (E j)) :
    Tendsto (fun k : ℕ ↦ ∫ x, (⋂ j < k, (E j)ᶜ).indicator f₀ x ∂μ) atTop
      (nhds (∫ x, (⋂ j : ℕ, (E j)ᶜ).indicator f₀ x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence f₀
    (fun k ↦ (hf₀.indicator (measurableSet_iInter_lt_compl hE k)).aestronglyMeasurable)
    hf₀ (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun y _ ↦ hf₀_nonneg y) x)]
    exact indicator_le_self' (fun y _ ↦ hf₀_nonneg y) x
  · by_cases hx : x ∈ ⋂ j : ℕ, (E j)ᶜ
    · have hall : ∀ k : ℕ, (⋂ j < k, (E j)ᶜ).indicator f₀ x = f₀ x := fun k ↦ by
        refine indicator_of_mem ?_ f₀
        simp only [mem_iInter] at hx ⊢
        intro j _
        exact hx j
      rw [indicator_of_mem hx f₀]
      simp_rw [hall]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem hx f₀]
      simp only [mem_iInter, not_forall] at hx
      obtain ⟨j₀, hj₀⟩ := hx
      refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun k hk ↦ ?_
      refine indicator_of_notMem ?_ f₀
      simp only [mem_iInter, not_forall]
      exact ⟨j₀, Nat.lt_of_succ_le hk, hj₀⟩

end TailHelpers

/-! ### 2. Multi-Step Inductive Slowdown Construction -/

section MultiStepInduction

/-- Internal step record for the inductive construction of Rokhlin slowdown towers. -/
private structure SlowdownStep (n : ℕ) (X : Type*) [MeasurableSpace X] [AddAction (Fin n → ℤ) X]
    (μ : Measure X) (g : X → ℝ) (M : ℕ) (ε η δ : ℝ) where
  N : ℕ
  E : Set X
  hMN : M < N
  hN1 : 1 ≤ N
  hEm : MeasurableSet E
  hμE : μ.real E = ε
  hconc : 1 - δ / 2 < μ.real {x : X | |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ| < η}
  hbd : μ.real (cubeOrbitBoundary n (· +ᵥ ·) N E) < δ / 2
  hdec : |∫ x, Eᶜ.indicator g x ∂μ - (1 - ε) * ∫ x, g x ∂μ| < δ

/-- Prefix-indexed data `(N_j, E_j)` for `j < k` used in the primitive recursion. -/
private structure TowerPair (X : Type*) [MeasurableSpace X] where
  N : ℕ
  E : Set X
  hEm : MeasurableSet E

variable {n : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin n → ℤ) X]

/-- Nonemptiness of `SlowdownStep` from `exists_single_step_slowdown_tower`. -/
private noncomputable def chooseSlowdownStep [MeasurableSpace.CountablySeparated X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] (hn : 1 ≤ n)
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {g : X → ℝ} (hg : Integrable g μ) {ε η δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hδ : 0 < δ) (M : ℕ) :
    SlowdownStep n X μ g M ε η δ :=
  let h := exists_single_step_slowdown_tower hn hfree hg hε0 hε1 hη hδ M
  let N := Classical.choose h
  let hE := Classical.choose_spec h
  let E := Classical.choose hE
  let hspec := Classical.choose_spec hE
  { N := N
    E := E
    hMN := hspec.1
    hN1 := hspec.2.1
    hEm := hspec.2.2.1
    hμE := hspec.2.2.2.2.1
    hconc := hspec.2.2.2.2.2.1
    hbd := hspec.2.2.2.2.2.2.1
    hdec := hspec.2.2.2.2.2.2.2 }

/-- Multi-step inductive Rokhlin cube tower slowdown construction (formalizing lines 68–76 and
95–97 of `e00slow.tex`): given summable positive tower measures `ε k` with `∑' k, ε k ≤ 1 / 4`
and tolerances `δ k > 0` with `∑' k, δ k ≤ (1 / 8) * ∫ f₀ dμ` and
`δ k ≤ (1 / 20) * ε k * ∫ f₀ dμ`, there exist strictly increasing scales `N k > M k` (`1 ≤ N k`)
and measurable tower sets `E k` of measure `μ.real (E k) = ε k` such that for
`C = ⋂ k : ℕ, (E k)ᶜ` and `f = C.indicator f₀`:
1. `1 - ∑' k, ε k ≤ μ.real C`,
2. `(1 / 2) * ∫ f₀ dμ ≤ ∫ f dμ`,
3. for every `k : ℕ`,
   `1 - ∑' j, δ (j + k) ≤ μ.real {x : (ε k / 4) * ∫ f₀ dμ < |A(x, N k, f) - ∫ f dμ|}`. -/
theorem exists_multi_step_slowdown_towers [MeasurableSpace.CountablySeparated X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] (hn : 1 ≤ n)
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hI₀ : 0 < ∫ x, f₀ x ∂μ)
    {ε δ : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_sum : Summable ε)
    (hε_total : ∑' k, ε k ≤ 1 / 4)
    (hδ_pos : ∀ k, 0 < δ k) (hδ_sum : Summable δ)
    (hδ_total : ∑' k, δ k ≤ (1 / 8 : ℝ) * ∫ x, f₀ x ∂μ)
    (hδ_le : ∀ k, δ k ≤ (1 / 20 : ℝ) * ε k * ∫ x, f₀ x ∂μ)
    (M : ℕ → ℕ) :
    ∃ (N : ℕ → ℕ) (E : ℕ → Set X),
      (∀ k, M k < N k) ∧ (∀ k, 1 ≤ N k) ∧ StrictMono N ∧
      (∀ k, MeasurableSet (E k)) ∧ (∀ k, μ.real (E k) = ε k) ∧
      let C : Set X := ⋂ k : ℕ, (E k)ᶜ
      let f : X → ℝ := C.indicator f₀
      MeasurableSet C ∧
      1 - ∑' k, ε k ≤ μ.real C ∧
      (1 / 2 : ℝ) * ∫ x, f₀ x ∂μ ≤ ∫ x, f x ∂μ ∧
      ∀ k : ℕ,
        1 - ∑' j : ℕ, δ (j + k) ≤
          μ.real {x : X | (ε k / 4) * ∫ y, f₀ y ∂μ <
            |cubeErgodicAverage n (· +ᵥ ·) (N k) f x - ∫ y, f y ∂μ|} := by
  let I₀ : ℝ := ∫ x, f₀ x ∂μ
  have hε_le_quarter : ∀ k, ε k ≤ 1 / 4 := fun k ↦
    (hε_sum.le_tsum k fun j _ ↦ (hε_pos j).le).trans hε_total
  have hε_lt_one : ∀ k, ε k < 1 := fun k ↦ by linarith [hε_le_quarter k]
  let η : ℕ → ℝ := fun k ↦ (1 / 20 : ℝ) * ε k * I₀
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by
    dsimp [η, I₀]
    positivity [hε_pos k, hI₀]
  let C_of : ∀ {k : ℕ}, (Fin k → TowerPair X) → Set X :=
    fun {k} prev ↦ ⋂ j : Fin k, (prev j).Eᶜ
  have hC_of_m : ∀ {k : ℕ} (prev : Fin k → TowerPair X), MeasurableSet (C_of prev) :=
    fun prev ↦ MeasurableSet.iInter fun j ↦ (prev j).hEm.compl
  let bound_of : ∀ {k : ℕ}, (Fin k → TowerPair X) → ℕ :=
    fun {k} prev ↦ match k with
      | 0 => M 0
      | m + 1 => max (M (m + 1)) (prev ⟨m, Nat.lt_succ_self m⟩).N
  let step_of : ∀ (k : ℕ) (prev : Fin k → TowerPair X),
      SlowdownStep n X μ ((C_of prev).indicator f₀) (bound_of prev) (ε k) (η k) (δ k) :=
    fun k prev ↦
      chooseSlowdownStep hn hfree (hf₀.indicator (hC_of_m prev))
        (hε_pos k) (hε_lt_one k) (hη_pos k) (hδ_pos k) (bound_of prev)
  let pair_of : ∀ (k : ℕ) (prev : Fin k → TowerPair X), TowerPair X :=
    fun k prev ↦
      { N := (step_of k prev).N
        E := (step_of k prev).E
        hEm := (step_of k prev).hEm }
  let prefixSeq : ∀ k : ℕ, Fin k → TowerPair X :=
    Nat.rec Fin.elim0 fun k prev i ↦
      if h : i.val < k then prev ⟨i.val, h⟩ else pair_of k prev
  have hprefix_coherent : ∀ (k : ℕ) (i : Fin k),
      prefixSeq k i = pair_of i.val (prefixSeq i.val) := by
    intro k
    induction k with
    | zero => intro i; exact i.elim0
    | succ k ih =>
      intro i
      dsimp [prefixSeq]
      split_ifs with h
      · exact ih ⟨i.val, h⟩
      · have hi : i.val = k := Nat.eq_of_lt_succ_of_not_lt i.isLt h
        rw [hi]
  let stepAt : ∀ k : ℕ,
      SlowdownStep n X μ ((C_of (prefixSeq k)).indicator f₀)
        (bound_of (prefixSeq k)) (ε k) (η k) (δ k) :=
    fun k ↦ step_of k (prefixSeq k)
  let N : ℕ → ℕ := fun k ↦ (stepAt k).N
  let E : ℕ → Set X := fun k ↦ (stepAt k).E
  have hEm : ∀ k, MeasurableSet (E k) := fun k ↦ (stepAt k).hEm
  have hμE : ∀ k, μ.real (E k) = ε k := fun k ↦ (stepAt k).hμE
  have hN1 : ∀ k, 1 ≤ N k := fun k ↦ (stepAt k).hN1
  have hC_eq : ∀ k : ℕ, C_of (prefixSeq k) = ⋂ j < k, (E j)ᶜ := by
    intro k
    ext x
    simp only [C_of, mem_iInter, mem_compl_iff]
    constructor
    · intro h j hj
      have h1 := h ⟨j, hj⟩
      rwa [hprefix_coherent k ⟨j, hj⟩] at h1
    · intro h ⟨j, hj⟩
      rw [hprefix_coherent k ⟨j, hj⟩]
      exact h j hj
  have hMN : ∀ k, M k < N k := by
    intro k
    cases k with
    | zero => exact (stepAt 0).hMN
    | succ m =>
      exact lt_of_le_of_lt (le_max_left (M (m + 1)) _) (stepAt (m + 1)).hMN
  have hN_step : ∀ m : ℕ, N m < N (m + 1) := by
    intro m
    have h1 : (prefixSeq (m + 1) ⟨m, Nat.lt_succ_self m⟩).N ≤ bound_of (prefixSeq (m + 1)) :=
      le_max_right (M (m + 1)) _
    rw [hprefix_coherent (m + 1) ⟨m, Nat.lt_succ_self m⟩] at h1
    exact lt_of_le_of_lt h1 (stepAt (m + 1)).hMN
  have hN_strictMono : StrictMono N := strictMono_nat_of_lt_succ hN_step
  let D : ℕ → Set X := fun k ↦ ⋂ j < k, (E j)ᶜ
  let fk : ℕ → X → ℝ := fun k ↦ (D k).indicator f₀
  have hfk_eq : ∀ k, (C_of (prefixSeq k)).indicator f₀ = fk k := fun k ↦ by
    dsimp [fk, D]
    rw [hC_eq k]
  have hfk_succ : ∀ k, (E k)ᶜ.indicator (fk k) = fk (k + 1) := fun k ↦ by
    dsimp [fk, D]
    rw [iInter_lt_succ_compl_eq, Set.indicator_indicator]
  have hfk_int : ∀ k, Integrable (fk k) μ := fun k ↦
    hf₀.indicator (measurableSet_iInter_lt_compl hEm k)
  have hfk_le_f₀ : ∀ k x, fk k x ≤ f₀ x := fun k x ↦
    indicator_le_self' (fun y _ ↦ hf₀_nonneg y) x
  have hIk_le_I₀ : ∀ k, ∫ x, fk k x ∂μ ≤ I₀ := fun k ↦
    integral_mono (hfk_int k) hf₀ (hfk_le_f₀ k)
  have hconc : ∀ k,
      1 - δ k / 2 <
        μ.real {x : X | |cubeErgodicAverage n (· +ᵥ ·) (N k) (fk k) x - ∫ y, fk k y ∂μ| < η k} := by
    intro k
    simpa only [N, hfk_eq k] using (stepAt k).hconc
  have hbd : ∀ k, μ.real (cubeOrbitBoundary n (· +ᵥ ·) (N k) (E k)) < δ k / 2 :=
    fun k ↦ (stepAt k).hbd
  have hdec : ∀ k, |∫ x, fk (k + 1) x ∂μ - (1 - ε k) * ∫ x, fk k x ∂μ| < δ k := by
    intro k
    have h :
        |∫ x, (E k)ᶜ.indicator ((C_of (prefixSeq k)).indicator f₀) x ∂μ -
          (1 - ε k) * ∫ x, (C_of (prefixSeq k)).indicator f₀ x ∂μ| < δ k :=
      (stepAt k).hdec
    rwa [hfk_eq k, hfk_succ k] at h
  have hIk_drop : ∀ k,
      I₀ - ∑ j ∈ Finset.range k, (ε j * I₀ + δ j) ≤ ∫ x, fk k x ∂μ := by
    intro k
    induction k with
    | zero =>
      have hD0 : D 0 = Set.univ := by
        ext x
        simp [D]
      have hf0 : fk 0 = f₀ := by
        dsimp [fk]
        rw [hD0, indicator_univ]
      simp [hf0, I₀]
    | succ k ih =>
      have hdec_k := (abs_lt.mp (hdec k)).1
      have h1 : (1 - ε k) * ∫ x, fk k x ∂μ - δ k < ∫ x, fk (k + 1) x ∂μ := by
        linarith
      have h2 : ∫ x, fk k x ∂μ - (ε k * I₀ + δ k) ≤ (1 - ε k) * ∫ x, fk k x ∂μ - δ k := by
        have hle := hIk_le_I₀ k
        have hεk := (hε_pos k).le
        nlinarith
      rw [Finset.sum_range_succ]
      linarith
  have hIk_half : ∀ k, (1 / 2 : ℝ) * I₀ ≤ ∫ x, fk k x ∂μ := by
    intro k
    have hsum_ε : ∑ j ∈ Finset.range k, ε j ≤ 1 / 4 :=
      (hε_sum.sum_le_tsum (Finset.range k) fun j _ ↦ (hε_pos j).le).trans hε_total
    have hsum_δ : ∑ j ∈ Finset.range k, δ j ≤ (1 / 8 : ℝ) * I₀ :=
      (hδ_sum.sum_le_tsum (Finset.range k) fun j _ ↦ (hδ_pos j).le).trans hδ_total
    have hsum_comb : ∑ j ∈ Finset.range k, (ε j * I₀ + δ j) ≤ (3 / 8 : ℝ) * I₀ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      nlinarith
    linarith [hIk_drop k]
  let C : Set X := ⋂ k : ℕ, (E k)ᶜ
  let f : X → ℝ := C.indicator f₀
  have hCm : MeasurableSet C := measurableSet_iInter_compl hEm
  have hf_int : Integrable f μ := hf₀.indicator hCm
  have hC_compl : Cᶜ = ⋃ k : ℕ, E k := by
    dsimp [C]
    rw [compl_iInter]
    simp only [compl_compl]
  have hμC : 1 - ∑' k, ε k ≤ μ.real C := by
    have h1 : μ.real C = 1 - μ.real Cᶜ := by
      rw [measureReal_compl hCm, probReal_univ]
      ring
    have h2 : μ.real Cᶜ ≤ ∑' k, ε k := by
      rw [hC_compl]
      exact measureReal_iUnion_le_tsum E (fun k ↦ (hε_pos k).le) hε_sum
        (fun k ↦ (hμE k).le)
    linarith
  have hIf_half : (1 / 2 : ℝ) * I₀ ≤ ∫ x, f x ∂μ :=
    ge_of_tendsto (tendsto_integral_indicator_iInter_lt hf₀ hf₀_nonneg hEm)
      (Filter.Eventually.of_forall hIk_half)
  have hf_le_fk : ∀ k x, f x ≤ fk k x := by
    intro k x
    dsimp [f, fk]
    refine indicator_le_indicator_of_subset ?_ (fun y ↦ hf₀_nonneg y) x
    intro y hy
    simp only [C, D, mem_iInter] at hy ⊢
    intro j _
    exact hy j
  have hIf_le_Ik : ∀ k, ∫ x, f x ∂μ ≤ ∫ x, fk k x ∂μ :=
    fun k ↦ integral_mono hf_int (hfk_int k) (hf_le_fk k)
  refine ⟨N, E, hMN, hN1, hN_strictMono, hEm, hμE, hCm, hμC, hIf_half, fun k ↦ ?_⟩
  let good : Set X :=
    {x : X | |cubeErgodicAverage n (· +ᵥ ·) (N k) (fk k) x - ∫ y, fk k y ∂μ| < η k}
  let bdTail : Set X := ⋃ j : ℕ, cubeOrbitBoundary n (· +ᵥ ·) (N (j + k)) (E (j + k))
  let dev : Set X :=
    {x : X | (ε k / 4) * I₀ <
      |cubeErgodicAverage n (· +ᵥ ·) (N k) f x - ∫ y, f y ∂μ|}
  have hsub : good \ bdTail ⊆ dev := by
    rintro x ⟨hxgood, hxnbd⟩
    change (ε k / 4) * I₀ < |cubeErgodicAverage n (· +ᵥ ·) (N k) f x - ∫ y, f y ∂μ|
    have hx_not_ge : x ∉ ⋃ i ≥ k, cubeOrbitBoundary n (· +ᵥ ·) (N i) (E i) := by
      intro hmem
      rcases mem_iUnion₂.mp hmem with ⟨i, hik, hxi⟩
      refine hxnbd (mem_iUnion.mpr ⟨i - k, ?_⟩)
      rwa [Nat.sub_add_cancel hik]
    rcases cubeErgodicAverage_indicator_iInter_compl_dichotomy n (· +ᵥ ·) E f₀ k
        (hN1 k) (fun i hik ↦ hN_strictMono.monotone hik) hx_not_ge with hzero | heq
    · change cubeErgodicAverage n (· +ᵥ ·) (N k) f x = 0 at hzero
      rw [hzero, zero_sub, abs_neg]
      have hlt : (ε k / 4) * I₀ < ∫ y, f y ∂μ := by
        have hεk := hε_le_quarter k
        nlinarith [hIf_half]
      exact hlt.trans_le (le_abs_self _)
    · change cubeErgodicAverage n (· +ᵥ ·) (N k) f x =
          cubeErgodicAverage n (· +ᵥ ·) (N k) (fk k) x at heq
      rw [heq]
      have hgood_lt :
          |cubeErgodicAverage n (· +ᵥ ·) (N k) (fk k) x - ∫ y, fk k y ∂μ| <
            (1 / 20 : ℝ) * ε k * I₀ := hxgood
      have hgood_low := (abs_lt.mp hgood_lt).1
      have hdec_up := (abs_lt.mp (hdec k)).2
      have hIf_le := hIf_le_Ik (k + 1)
      have hIk_ge := hIk_half k
      have hδk_le : δ k ≤ (1 / 20 : ℝ) * ε k * I₀ := hδ_le k
      have hεk_pos := hε_pos k
      have hdiff : (ε k / 4) * I₀ <
          cubeErgodicAverage n (· +ᵥ ·) (N k) (fk k) x - ∫ y, f y ∂μ := by
        nlinarith
      exact hdiff.trans_le (le_abs_self _)
  have hbdTail_le : μ.real bdTail ≤ ∑' j : ℕ, (δ (j + k) / 2) := by
    have hshift_sum : Summable (fun j : ℕ ↦ δ (j + k) / 2) :=
      (( summable_nat_add_iff k).mpr hδ_sum).div_const 2
    exact measureReal_iUnion_le_tsum
      (fun j ↦ cubeOrbitBoundary n (· +ᵥ ·) (N (j + k)) (E (j + k)))
      (fun j ↦ by positivity [hδ_pos (j + k)]) hshift_sum
      (fun j ↦ (hbd (j + k)).le)
  have hgood_diff : μ.real good - μ.real bdTail ≤ μ.real (good \ bdTail) := by
    have hcov : good ⊆ (good \ bdTail) ∪ bdTail := fun x hx ↦
      by_cases (fun h : x ∈ bdTail ↦ Or.inr h) (fun h ↦ Or.inl ⟨hx, h⟩)
    have h1 : μ.real good ≤ μ.real ((good \ bdTail) ∪ bdTail) := measureReal_mono hcov
    have h2 : μ.real ((good \ bdTail) ∪ bdTail) ≤ μ.real (good \ bdTail) + μ.real bdTail :=
      measureReal_union_le _ _
    linarith
  have hdev_ge : μ.real (good \ bdTail) ≤ μ.real dev := measureReal_mono hsub
  have hconc_k : 1 - δ k / 2 < μ.real good := hconc k
  have htsum_half : ∑' j : ℕ, (δ (j + k) / 2) = (∑' j : ℕ, δ (j + k)) / 2 :=
    tsum_div_const
  have hδk_le_tsum : δ k ≤ ∑' j : ℕ, δ (j + k) := by
    have hshift : Summable (fun j : ℕ ↦ δ (j + k)) := (summable_nat_add_iff k).mpr hδ_sum
    have h0 := hshift.le_tsum 0 fun j _ ↦ (hδ_pos (j + k)).le
    simpa using h0
  change 1 - ∑' j : ℕ, δ (j + k) ≤ μ.real dev
  linarith

end MultiStepInduction

/-! ### 3. Theorem 2: Slow Convergence of Cubic Birkhoff Averages for $\mathbb{Z}^n$-Actions -/

section Theorem2

variable {n : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin n → ℤ) X]

/-- **Theorem 2** (indicator form, lines 89–94 and 162–167 of `e00slow.tex`): for an essentially
free ergodic `Fin n → ℤ` action (`1 ≤ n`) on a countably separated atomless probability space
`(X, μ)`, any non-negative integrable function `f₀ : X → ℝ` with `0 < ∫ x, f₀ x ∂μ`, any positive
summable sequence `a : ℕ → ℝ`, any scale sequence `M : ℕ → ℕ`, and any measure defect tolerance
`ρ > 0`, there exist a strictly increasing sequence `N : ℕ → ℕ` with `∀ k, M k < N k` and a
measurable set `C ⊆ X` with `1 - ρ < μ.real C` such that for `f = C.indicator f₀`,
`μ.real {x : X | a k < |cubeErgodicAverage n (· +ᵥ ·) (N k) f x - ∫ y, f y ∂μ|} → 1` as
`k → ∞`. -/
theorem exists_slow_convergence_cubeErgodicAverage_indicator
    [MeasurableSpace.CountablySeparated X] [MeasurableVAdd₂ (Fin n → ℤ) X] (hn : 1 ≤ n)
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hI₀ : 0 < ∫ x, f₀ x ∂μ)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    (M : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N : ℕ → ℕ) (C : Set X),
      (∀ k, M k < N k) ∧ StrictMono N ∧ MeasurableSet C ∧
      1 - ρ < μ.real C ∧
      (1 / 2 : ℝ) * ∫ x, f₀ x ∂μ ≤ ∫ x, C.indicator f₀ x ∂μ ∧
      Tendsto
        (fun k : ℕ ↦
          μ.real {x : X | a k <
            |cubeErgodicAverage n (· +ᵥ ·) (N k) (C.indicator f₀) x -
              ∫ y, C.indicator f₀ y ∂μ|})
        atTop (nhds 1) := by
  let I₀ : ℝ := ∫ x, f₀ x ∂μ
  have hI₀_pos : 0 < I₀ := hI₀
  have hI₀_ne : I₀ ≠ 0 := hI₀_pos.ne'
  let ρ' : ℝ := min ρ (1 / 4)
  have hρ'_pos : 0 < ρ' := lt_min hρ (by norm_num)
  have hρ'_le_ρ : ρ' ≤ ρ := min_le_left ρ (1 / 4)
  have hρ'_le_quarter : ρ' ≤ 1 / 4 := min_le_right ρ (1 / 4)
  have htail_a := tendsto_tsum_nat_add_zero ha_sum
  have hthresh : 0 < ρ' * I₀ / 16 := by positivity
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (htail_a.eventually (gt_mem_nhds hthresh))
  have hk₀_bound : ∑' j : ℕ, a (j + k₀) < ρ' * I₀ / 16 := hk₀ k₀ le_rfl
  let ε : ℕ → ℝ := fun k ↦ if k < k₀ then (ρ' / 4) / 2 / 2 ^ k else 4 * a k / I₀
  have hε_pos : ∀ k, 0 < ε k := by
    intro k
    dsimp [ε]
    split_ifs <;> positivity [ha_pos k]
  have hε_le_bound : ∀ k, ε k ≤ (ρ' / 4) / 2 / 2 ^ k + 4 * a k / I₀ := by
    intro k
    dsimp [ε]
    split_ifs
    · have : 0 ≤ 4 * a k / I₀ := by positivity [ha_pos k]
      linarith
    · have : 0 ≤ (ρ' / 4) / 2 / 2 ^ k := by positivity
      linarith
  have hε_sum : Summable ε := by
    refine Summable.of_nonneg_of_le (fun k ↦ (hε_pos k).le) hε_le_bound ?_
    exact (summable_geometric_two' (ρ' / 4)).add ((ha_sum.mul_left 4).div_const I₀)
  have hε_total_lt : ∑' k, ε k < ρ' := by
    rw [← hε_sum.sum_add_tsum_nat_add k₀]
    have hprefix : ∑ k ∈ Finset.range k₀, ε k ≤ ρ' / 4 := by
      have h1 : ∑ k ∈ Finset.range k₀, ε k ≤
          ∑ k ∈ Finset.range k₀, (ρ' / 4) / 2 / 2 ^ k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hlt : k < k₀ := Finset.mem_range.mp hk
        simp only [ε, hlt, ↓reduceIte, le_rfl]
      have h2 : ∑ k ∈ Finset.range k₀, (ρ' / 4) / 2 / 2 ^ k ≤
          ∑' k : ℕ, (ρ' / 4) / 2 / 2 ^ k :=
        (summable_geometric_two' (ρ' / 4)).sum_le_tsum (Finset.range k₀)
          fun k _ ↦ by positivity
      rw [tsum_geometric_two' (ρ' / 4)] at h2
      exact h1.trans h2
    have htail_eq : (fun j : ℕ ↦ ε (j + k₀)) = fun j : ℕ ↦ (4 / I₀) * a (j + k₀) := by
      ext j
      have hnot : ¬ (j + k₀ < k₀) := by omega
      simp only [ε, hnot, ↓reduceIte]
      ring
    have htail_le : ∑' j : ℕ, ε (j + k₀) < ρ' / 4 := by
      rw [htail_eq, tsum_mul_left]
      have h1 : (4 / I₀) * ∑' j : ℕ, a (j + k₀) < (4 / I₀) * (ρ' * I₀ / 16) :=
        mul_lt_mul_of_pos_left hk₀_bound (by positivity)
      have h2 : (4 / I₀) * (ρ' * I₀ / 16) = ρ' / 4 := by
        field_simp [hI₀_ne]
        ring
      linarith
    linarith
  have hε_total : ∑' k, ε k ≤ 1 / 4 := hε_total_lt.le.trans hρ'_le_quarter
  let δ : ℕ → ℝ := fun k ↦ min ((I₀ / 8) / 2 / 2 ^ k) ((1 / 20 : ℝ) * ε k * I₀)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by
    dsimp [δ]
    exact lt_min (by positivity) (by positivity [hε_pos k])
  have hδ_le_geom : ∀ k, δ k ≤ (I₀ / 8) / 2 / 2 ^ k :=
    fun k ↦ min_le_left _ _
  have hδ_le : ∀ k, δ k ≤ (1 / 20 : ℝ) * ε k * I₀ :=
    fun k ↦ min_le_right _ _
  have hδ_sum : Summable δ :=
    Summable.of_nonneg_of_le (fun k ↦ (hδ_pos k).le) hδ_le_geom
      (summable_geometric_two' (I₀ / 8))
  have hδ_total : ∑' k, δ k ≤ (1 / 8 : ℝ) * I₀ := by
    have h1 : ∑' k, δ k ≤ ∑' k : ℕ, (I₀ / 8) / 2 / 2 ^ k :=
      hδ_sum.tsum_le_tsum hδ_le_geom (summable_geometric_two' (I₀ / 8))
    rw [tsum_geometric_two' (I₀ / 8)] at h1
    linarith
  obtain ⟨N, E, hMN, _, hN_strictMono, _, _, hCm, hμC_ge, hIf_half, hdev⟩ :=
    exists_multi_step_slowdown_towers hn hfree hf₀ hf₀_nonneg hI₀
      hε_pos hε_sum hε_total hδ_pos hδ_sum hδ_total hδ_le M
  let C : Set X := ⋂ k : ℕ, (E k)ᶜ
  have hμC_gt : 1 - ρ < μ.real C := by
    linarith [hμC_ge, hε_total_lt, hρ'_le_ρ]
  refine ⟨N, C, hMN, hN_strictMono, hCm, hμC_gt, hIf_half, ?_⟩
  have hlow_lim : Tendsto (fun k : ℕ ↦ 1 - ∑' j : ℕ, δ (j + k)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_tsum_nat_add_zero hδ_sum)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
    have hεk : (ε k / 4) * ∫ y, f₀ y ∂μ = a k := by
      have hnot : ¬ (k < k₀) := not_lt.mpr hk
      change (ε k / 4) * I₀ = a k
      simp only [ε, hnot, ↓reduceIte]
      field_simp [hI₀_ne]
    refine (hdev k).trans (measureReal_mono fun x hx ↦ ?_)
    change a k <
      |cubeErgodicAverage n (· +ᵥ ·) (N k) (C.indicator f₀) x - ∫ y, C.indicator f₀ y ∂μ|
    have hx' : (ε k / 4) * ∫ y, f₀ y ∂μ <
        |cubeErgodicAverage n (· +ᵥ ·) (N k) (C.indicator f₀) x - ∫ y, C.indicator f₀ y ∂μ| :=
      hx
    linarith [hεk, hx']
  · exact Filter.Eventually.of_forall fun _ ↦ measureReal_le_one

/-- **Theorem 2** (observable form, lines 89–94 and 162–167 of `e00slow.tex`): existential form
returning the measurable set `C`, the modified integrable observable `f = C.indicator f₀`, and the
strictly increasing scale sequence `N k > M k`. -/
theorem exists_slow_convergence_cubeErgodicAverage
    [MeasurableSpace.CountablySeparated X] [MeasurableVAdd₂ (Fin n → ℤ) X] (hn : 1 ≤ n)
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hI₀ : 0 < ∫ x, f₀ x ∂μ)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    (M : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N : ℕ → ℕ) (C : Set X) (f : X → ℝ),
      (∀ k, M k < N k) ∧ StrictMono N ∧ MeasurableSet C ∧
      1 - ρ < μ.real C ∧ f = C.indicator f₀ ∧ Integrable f μ ∧
      (1 / 2 : ℝ) * ∫ x, f₀ x ∂μ ≤ ∫ x, f x ∂μ ∧
      Tendsto
        (fun k : ℕ ↦
          μ.real {x : X | a k <
            |cubeErgodicAverage n (· +ᵥ ·) (N k) f x - ∫ y, f y ∂μ|})
        atTop (nhds 1) := by
  obtain ⟨N, C, hMN, hN_mono, hCm, hμC, hIf, hlim⟩ :=
    exists_slow_convergence_cubeErgodicAverage_indicator hn hfree hf₀ hf₀_nonneg hI₀
      ha_pos ha_sum M hρ
  exact ⟨N, C, C.indicator f₀, hMN, hN_mono, hCm, hμC, rfl, hf₀.indicator hCm, hIf, hlim⟩

/-- **Theorem 2** (literal $L^1$ form, lines 89–93 and 162–166 of `e00slow.tex`): for an essentially
free ergodic `Fin n → ℤ` action (`1 ≤ n`) on a countably separated atomless probability space
`(X, μ)`, any positive summable sequence `a : ℕ → ℝ`, and any scale sequence `M : ℕ → ℕ`, there
exist a strictly increasing sequence `N : ℕ → ℕ` with `∀ k, M k < N k` and an integrable function
`f : X → ℝ` such that
`μ.real {x : X | a k < |cubeErgodicAverage n (· +ᵥ ·) (N k) f x - ∫ y, f y ∂μ|} → 1` as
`k → ∞`. -/
theorem exists_slow_convergence_cubeErgodicAverage_l1
    [MeasurableSpace.CountablySeparated X] [MeasurableVAdd₂ (Fin n → ℤ) X] (hn : 1 ≤ n)
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a) (M : ℕ → ℕ) :
    ∃ (N : ℕ → ℕ) (f : X → ℝ),
      (∀ k, M k < N k) ∧ StrictMono N ∧ Integrable f μ ∧
      Tendsto
        (fun k : ℕ ↦
          μ.real {x : X | a k <
            |cubeErgodicAverage n (· +ᵥ ·) (N k) f x - ∫ y, f y ∂μ|})
        atTop (nhds 1) := by
  have hI₀ : 0 < ∫ _ : X, (1 : ℝ) ∂μ := by simp
  obtain ⟨N, _, f, hMN, hN_mono, _, _, _, hf_int, _, hlim⟩ :=
    exists_slow_convergence_cubeErgodicAverage hn hfree (integrable_const (1 : ℝ))
      (fun _ ↦ zero_le_one) hI₀ ha_pos ha_sum M (ρ := 1 / 2) (by norm_num)
  exact ⟨N, f, hMN, hN_mono, hf_int, hlim⟩

end Theorem2

end Papers.arxiv_2507_16740
