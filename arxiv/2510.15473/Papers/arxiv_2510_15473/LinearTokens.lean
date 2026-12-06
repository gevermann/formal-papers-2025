module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.CollisionEvents
public import Papers.arxiv_2510_15473.GoodEvents
public import Papers.arxiv_2510_15473.HeightProcess
public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.ProcessProperties
public import Papers.arxiv_2510_15473.ProcessShift

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Section 5.2 (Part 1): Linear Number of High Tokens

Formalizes the first part of Section 5.2 of `arXiv:2510.15473v1`:
1. The high-token count `heightAtLeastCount` (`Y^{(t)}`), its characterizations as
   `∑ u, (cfg.load u - L)` and `∑ u, max (cfg.load u - L) 0`, monotonicity along `hsRun`,
   zero characterization, and collision bound `heightAtLeastCount_hsRun_le_sum`.
2. Prefix epoch good events `goodEventPrefix` (`\bigcap_{i=0}^k \cE^{(e(i))}`) and the gated
   high-token random variable `yTilde` (`\tilde{Y}^{(e(k))}`), with filtration measurability,
   boundedness, and integrability.
3. Factorization of conditional expectations of future observables given `processFiltration`
   (`condExp_future_of_validConfig`), Claim 2 (`Camera-Ready-arXiv-long.tex:1846-1851`,
   `condProb_gammaLocal_compl_le`), and Claim 3 (`Camera-Ready-arXiv-long.tex:1853-1861`,
   `condExp_collision_ge_goodEventE_le`).
4. Lemma 13 (`Camera-Ready-arXiv-long.tex:1778-1788`): conditional and unconditional expected drop
   (`condExp_yTilde_succ_le`, `expected_yTilde_succ_le`, `expected_yTilde_le_pow`).

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section HighTokensCount

/-- Number of tokens of height at least `L + 1` in configuration `cfg` (`Y^{(t)}`). -/
def heightAtLeastCount {V T : Type*} [Fintype T] (cfg : TokenConfig V T) (L : ℕ) : ℕ :=
  (Finset.univ.filter fun j : T ↦ L + 1 ≤ cfg.height j).card

/-- Definitional unfolding of `heightAtLeastCount`. -/
theorem heightAtLeastCount_def {V T : Type*} [Fintype T] (cfg : TokenConfig V T) (L : ℕ) :
    heightAtLeastCount cfg L = (Finset.univ.filter fun j : T ↦ L + 1 ≤ cfg.height j).card
    := by rfl

/-- `heightAtLeastCount cfg L` never exceeds the total number of tokens `Fintype.card T`. -/
theorem heightAtLeastCount_le_card {V T : Type*} [Fintype T] (cfg : TokenConfig V T)
    (L : ℕ) : heightAtLeastCount cfg L ≤ Fintype.card T :=
  (Finset.card_filter_le Finset.univ
    fun j : T ↦ L + 1 ≤ cfg.height j).trans_eq Finset.card_univ

/-- Pointwise height dominance implies `heightAtLeastCount` inequality. -/
theorem heightAtLeastCount_le_of_height_le {V T : Type*} [Fintype T]
    {cfg₁ cfg₂ : TokenConfig V T} (L : ℕ) (h : ∀ j : T, cfg₁.height j ≤ cfg₂.height j) :
    heightAtLeastCount cfg₁ L ≤ heightAtLeastCount cfg₂ L :=
  Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans (h j)⟩

/-- `heightAtLeastCount (hsRun ... t) L` is antitone in the round `t`. -/
theorem heightAtLeastCount_antitone {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Bool)
    (cfg₀ : TokenConfig V T) (L : ℕ) :
    Antitone (fun t ↦ heightAtLeastCount (hsRun M hM coins cfg₀ t) L) :=
  fun _ _ ht ↦ heightAtLeastCount_le_of_height_le L fun j ↦
    hsRun_height_antitone M hM coins cfg₀ j ht

/-- For any valid configuration, `heightAtLeastCount cfg L = ∑ u : V, (cfg.load u - L)`. -/
theorem heightAtLeastCount_eq_sum_sub {V T : Type*} [Fintype V] [Fintype T]
    {cfg : TokenConfig V T} (hvalid : IsValidConfig cfg) (L : ℕ) :
    heightAtLeastCount cfg L = ∑ u : V, (cfg.load u - L) := by
  classical
  rw [heightAtLeastCount_def, Finset.card_filter,
    ← Finset.sum_fiberwise Finset.univ cfg.loc (fun j : T ↦ if L + 1 ≤ cfg.height j then 1 else 0)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let S := Finset.univ.filter fun j : T ↦ cfg.loc j = u
  have hinj : Set.InjOn cfg.height S := fun i hi j hj ↦ ((isValidConfig_def cfg).mp hvalid).2 i j
    ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have himg : S.image cfg.height = Finset.Icc 1 (cfg.load u) := by
    have hsub : S.image cfg.height ⊆ Finset.Icc 1 (cfg.load u) := fun h hh ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_Icc.mpr
        ((Finset.mem_filter.mp hj).2 ▸ ((isValidConfig_def cfg).mp hvalid).1 j)
    have hcard : (Finset.Icc 1 (cfg.load u)).card ≤ (S.image cfg.height).card := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc,
        show S.card = cfg.load u from (TokenConfig.load_def cfg u).symm]
      omega
    exact Finset.eq_of_subset_of_card_le hsub hcard
  have hfilt : (S.filter fun j ↦ L + 1 ≤ cfg.height j).image cfg.height =
      Finset.Icc (L + 1) (cfg.load u) := by
    ext h
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨hjS, hjh⟩, rfl⟩
      exact ⟨hjh, (Finset.mem_Icc.mp (himg ▸ Finset.mem_image_of_mem cfg.height hjS)).2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_Icc.mpr ⟨by omega, h2⟩)
      exact ⟨j, ⟨hjS, h1⟩, rfl⟩
  rw [← Finset.card_filter,
    ← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _)), hfilt, Nat.card_Icc]
  omega

/-- Real-valued characterization `Y^{(t)} = ∑ u : V, max (cfg.load u - L) 0`. -/
theorem heightAtLeastCount_cast_eq_sum_max {V T : Type*} [Fintype V] [Fintype T]
    {cfg : TokenConfig V T} (hvalid : IsValidConfig cfg) (L : ℕ) :
    (heightAtLeastCount cfg L : ℝ) = ∑ u : V, max ((cfg.load u : ℝ) - (L : ℝ)) 0 := by
  rw [heightAtLeastCount_eq_sum_sub hvalid L, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : L ≤ cfg.load u
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hlt : cfg.load u ≤ L := Nat.le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast hlt))]

/-- For a valid configuration, `heightAtLeastCount cfg L = 0` iff every node load is at most
`L`. -/
theorem heightAtLeastCount_eq_zero_iff {V T : Type*} [Finite V] [Fintype T]
    {cfg : TokenConfig V T} (hvalid : IsValidConfig cfg) (L : ℕ) :
    heightAtLeastCount cfg L = 0 ↔ ∀ u : V, cfg.load u ≤ L := by
  have := Fintype.ofFinite V
  rw [heightAtLeastCount_eq_sum_sub hvalid L, Finset.sum_eq_zero_iff]
  simp [Nat.sub_eq_zero_iff_le]

/-- Indicator sum expansion `(heightAtLeastCount cfg L : ℝ) = ∑ j : T, 1_{L + 1 ≤ height j}`. -/
theorem heightAtLeastCount_cast_eq_sum_ite {V T : Type*} [Fintype T] (cfg : TokenConfig V T)
    (L : ℕ) :
    (heightAtLeastCount cfg L : ℝ) =
      ∑ j : T, if L + 1 ≤ cfg.height j then (1 : ℝ) else 0 := by
  rw [heightAtLeastCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- Pointwise inequality Eq. (6.9) (`Camera-Ready-arXiv-long.tex:1811`): for `t₁ ≤ t₂`,
`Y^{(t₂)} ≤ ∑ j, 1_{H_j^{(t₁)} ≥ L + 1} * 1_{Z_j^{(t₂)} ≥ L}`. -/
theorem heightAtLeastCount_hsRun_le_sum {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Bool)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (L : ℕ) :
    (heightAtLeastCount (hsRun M hM coins cfg₀ t₂) L : ℝ) ≤
      ∑ j : T,
        (if L + 1 ≤ (hsRun M hM coins cfg₀ t₁).height j then (1 : ℝ) else 0) *
        (if L ≤ collisionCount (hsRun M hM coins cfg₀ t₂) j then (1 : ℝ) else 0) := by
  rw [heightAtLeastCount_cast_eq_sum_ite]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases h2 : L + 1 ≤ (hsRun M hM coins cfg₀ t₂).height j
  · have h1 : L + 1 ≤ (hsRun M hM coins cfg₀ t₁).height j :=
      h2.trans (hsRun_height_antitone M hM coins cfg₀ j ht)
    have hc : L ≤ collisionCount (hsRun M hM coins cfg₀ t₂) j :=
      le_collisionCount_of_le_height (hsRun_preserves_isValidConfig M hM coins hvalid t₂) h2
    simp [h2, h1, hc]
  · simp only [h2, ↓reduceIte]; positivity

end HighTokensCount

section GoodEventPrefixAndYTilde

/-- Prefix good event `\bigcap_{i=0}^{k} \cE^{(e(i))}`. -/
def goodEventPrefix {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) : Set Ω :=
  ⋂ i ∈ Finset.Iic k, goodEventE M hM coins cfg₀ P τg τl L ε i

/-- Definitional unfolding of `goodEventPrefix`. -/
theorem goodEventPrefix_def {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) :
    goodEventPrefix M hM coins cfg₀ P τg τl L ε k =
      ⋂ i ∈ Finset.Iic k, goodEventE M hM coins cfg₀ P τg τl L ε i := by rfl

/-- At `k = 0`, `goodEventPrefix ... 0 = goodEventE ... 0`. -/
@[simp]
theorem goodEventPrefix_zero {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) :
    goodEventPrefix M hM coins cfg₀ P τg τl L ε 0 =
      goodEventE M hM coins cfg₀ P τg τl L ε 0 := by
  ext ω; simp [goodEventPrefix_def]

/-- Inductive decomposition:
`goodEventPrefix ... (k + 1) = goodEventPrefix ... k ∩ goodEventE ... (k + 1)`. -/
theorem goodEventPrefix_succ {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) :
    goodEventPrefix M hM coins cfg₀ P τg τl L ε (k + 1) =
      goodEventPrefix M hM coins cfg₀ P τg τl L ε k ∩
        goodEventE M hM coins cfg₀ P τg τl L ε (k + 1) := by
  ext ω
  simp only [goodEventPrefix_def, Set.mem_iInter, Finset.mem_Iic, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ h i (hi.trans (Nat.le_succ k)), h (k + 1) le_rfl⟩, ?_⟩
  rintro ⟨h1, h2⟩ i hi
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · exact h1 i (Nat.lt_succ_iff.mp hlt)
  · exact h2

/-- `goodEventPrefix ... k` implies `goodEventE ... k`. -/
theorem goodEventPrefix_subset_goodEventE {V T Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) :
    goodEventPrefix M hM coins cfg₀ P τg τl L ε k ⊆
      goodEventE M hM coins cfg₀ P τg τl L ε k := fun ω hω ↦ by
  simp only [goodEventPrefix_def, Set.mem_iInter, Finset.mem_Iic] at hω
  exact hω k le_rfl

/-- `goodEventPrefix` is decreasing in `k`. -/
theorem goodEventPrefix_succ_subset {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) :
    goodEventPrefix M hM coins cfg₀ P τg τl L ε (k + 1) ⊆
      goodEventPrefix M hM coins cfg₀ P τg τl L ε k := by
  rw [goodEventPrefix_succ]; exact Set.inter_subset_left

/-- `goodEventPrefix ... k` is `processFiltration M coins (milestone τg τl k)`-measurable. -/
theorem measurableSet_processFiltration_goodEventPrefix {V T Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) (P : Measure Ω)
    (τg τl L : ℕ) (ε : ℝ) (k : ℕ) :
    MeasurableSet[processFiltration M coins (milestone τg τl k)]
      (goodEventPrefix M hM coins cfg₀ P τg τl L ε k) := by
  rw [goodEventPrefix_def]
  refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
  have hle : milestone τg τl i ≤ milestone τg τl k := by
    rw [milestone_def, milestone_def]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right τl (Finset.mem_Iic.mp hi)) τg
  exact processFiltration_mono M coins hle _
    (measurableSet_processFiltration_goodEventE M hM coins cfg₀ hvalid P τg τl L ε i)

/-- Gated high-token random variable `\tilde{Y}^{(e(k))}`, defined as
`Y^{(e(k))} * 1_{\bigcap_{i=0}^k \cE^{(e(i))}}`. -/
noncomputable def yTilde {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (goodEventPrefix M hM coins cfg₀ P τg τl L ε k).indicator
    (fun ω' ↦ (heightAtLeastCount (hsRun (fun s ↦ M s ω') (fun s ↦ hM s ω')
      (fun s e h ↦ coins s e h ω') cfg₀ (milestone τg τl k)) L : ℝ)) ω

/-- Function-level definitional unfolding of `yTilde`. -/
theorem yTilde_def {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) :
    yTilde M hM coins cfg₀ P τg τl L ε k =
      (goodEventPrefix M hM coins cfg₀ P τg τl L ε k).indicator
        (fun ω' ↦ (heightAtLeastCount (hsRun (fun s ↦ M s ω') (fun s ↦ hM s ω')
          (fun s e h ↦ coins s e h ω') cfg₀ (milestone τg τl k)) L : ℝ)) := by rfl

/-- Pointwise indicator evaluation of `yTilde`. -/
theorem yTilde_apply {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) (ω : Ω) :
    yTilde M hM coins cfg₀ P τg τl L ε k ω =
      (goodEventPrefix M hM coins cfg₀ P τg τl L ε k).indicator
        (fun ω' ↦ (heightAtLeastCount (hsRun (fun s ↦ M s ω') (fun s ↦ hM s ω')
          (fun s e h ↦ coins s e h ω') cfg₀ (milestone τg τl k)) L : ℝ)) ω := by rfl

/-- Value of `yTilde` on the prefix good event. -/
theorem yTilde_of_mem {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} {M : ℕ → Ω → Subgraph G}
    {hM : ∀ s ω, (M s ω).IsMatching} {coins : ℕ → Sym2 V → ℕ → Ω → Bool}
    {cfg₀ : TokenConfig V T} {P : Measure Ω} {τg τl L : ℕ} {ε : ℝ} {k : ℕ} {ω : Ω}
    (hω : ω ∈ goodEventPrefix M hM coins cfg₀ P τg τl L ε k) :
    yTilde M hM coins cfg₀ P τg τl L ε k ω =
      (heightAtLeastCount (hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ (milestone τg τl k)) L : ℝ) :=
  Set.indicator_of_mem hω _

/-- Value of `yTilde` off the prefix good event. -/
theorem yTilde_of_notMem {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} {M : ℕ → Ω → Subgraph G}
    {hM : ∀ s ω, (M s ω).IsMatching} {coins : ℕ → Sym2 V → ℕ → Ω → Bool}
    {cfg₀ : TokenConfig V T} {P : Measure Ω} {τg τl L : ℕ} {ε : ℝ} {k : ℕ} {ω : Ω}
    (hω : ω ∉ goodEventPrefix M hM coins cfg₀ P τg τl L ε k) :
    yTilde M hM coins cfg₀ P τg τl L ε k ω = 0 :=
  Set.indicator_of_notMem hω _

/-- `yTilde` is pointwise nonnegative. -/
theorem yTilde_nonneg {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) (ω : Ω) :
    0 ≤ yTilde M hM coins cfg₀ P τg τl L ε k ω :=
  Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) ω

/-- `yTilde` is pointwise bounded by `heightAtLeastCount` at the same milestone. -/
theorem yTilde_le_heightAtLeastCount {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) (ω : Ω) :
    yTilde M hM coins cfg₀ P τg τl L ε k ω ≤
      (heightAtLeastCount (hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ (milestone τg τl k)) L : ℝ) := by
  by_cases hω : ω ∈ goodEventPrefix M hM coins cfg₀ P τg τl L ε k
  · rw [yTilde_of_mem hω]
  · rw [yTilde_of_notMem hω]; exact Nat.cast_nonneg _

/-- `yTilde` is pointwise bounded by the total token count `Fintype.card T`. -/
theorem yTilde_le_card {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) (ω : Ω) :
    yTilde M hM coins cfg₀ P τg τl L ε k ω ≤ (Fintype.card T : ℝ) :=
  (yTilde_le_heightAtLeastCount M hM coins cfg₀ P τg τl L ε k ω).trans
    (by exact_mod_cast heightAtLeastCount_le_card _ L)

/-- `yTilde ... k ω` is bounded by the initial high-token count `heightAtLeastCount cfg₀ L`. -/
theorem yTilde_le_initial {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) (k : ℕ) (ω : Ω) :
    yTilde M hM coins cfg₀ P τg τl L ε k ω ≤ (heightAtLeastCount cfg₀ L : ℝ) := by
  refine (yTilde_le_heightAtLeastCount M hM coins cfg₀ P τg τl L ε k ω).trans ?_
  have h := heightAtLeastCount_antitone (fun s ↦ M s ω) (fun s ↦ hM s ω)
    (fun s e h ↦ coins s e h ω) cfg₀ L (Nat.zero_le (milestone τg τl k))
  dsimp only at h
  rw [hsRun_zero] at h
  exact_mod_cast h

private lemma finite_valid_config_lt {V T : Type*} [Finite V] [Fintype T] :
    Finite {c : TokenConfig V T // IsValidConfig c} := by
  have hle : ∀ c : {c : TokenConfig V T // IsValidConfig c}, ∀ i : T,
      c.1.height i ≤ Fintype.card T := fun c i ↦ by
    have := Fintype.ofFinite V
    calc c.1.height i ≤ c.1.load (c.1.loc i) := (((isValidConfig_def c.1).mp c.2).1 i).2
      _ ≤ ∑ u : V, c.1.load u := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      _ = Fintype.card T := TokenConfig.sum_load c.1
  refine Finite.of_injective (fun c : {c : TokenConfig V T // IsValidConfig c} ↦
      (c.1.loc, fun i ↦ (⟨c.1.height i, Nat.lt_succ_of_le (hle c i)⟩ :
        Fin (Fintype.card T + 1)))) fun c₁ c₂ h ↦ ?_
  exact Subtype.ext (TokenConfig.ext (Prod.ext_iff.mp h).1
    (funext fun i ↦ congrArg Fin.val (congrFun (Prod.ext_iff.mp h).2 i)))

private lemma stronglyMeasurable_processFiltration_hsRun_comp {V T Ω : Type*} [Finite V]
    [Fintype T] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) (t : ℕ)
    (f : TokenConfig V T → ℝ) :
    StronglyMeasurable[processFiltration M coins t]
      (fun ω ↦ f (hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ t)) := by
  classical
  have := finite_valid_config_lt (V := V) (T := T)
  let _ := Fintype.ofFinite {c : TokenConfig V T // IsValidConfig c}
  have heq : (fun ω ↦ f (hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω)
      (fun s e h ↦ coins s e h ω) cfg₀ t)) =
      fun ω ↦ ∑ c : {c : TokenConfig V T // IsValidConfig c},
        {ω' | hsRun (fun s ↦ M s ω') (fun s ↦ hM s ω') (fun s e h ↦ coins s e h ω') cfg₀ t =
          c.1}.indicator (fun _ ↦ f c.1) ω := by
    ext ω
    let c₀ : {c : TokenConfig V T // IsValidConfig c} :=
      ⟨hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω) cfg₀ t,
        hsRun_preserves_isValidConfig _ _ _ hvalid t⟩
    rw [Finset.sum_eq_single c₀
      (fun c _ hc ↦ Set.indicator_of_notMem
        (fun (hmem : hsRun _ _ _ cfg₀ t = c.1) ↦ hc (Subtype.ext hmem.symm)) _)
      (fun hc ↦ absurd (Finset.mem_univ c₀) hc),
      Set.indicator_of_mem (show ω ∈ {ω' | hsRun (fun s ↦ M s ω') (fun s ↦ hM s ω')
        (fun s e h ↦ coins s e h ω') cfg₀ t = c₀.1} from rfl)]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum _ fun c _ ↦
    stronglyMeasurable_const.indicator (measurableSet_processFiltration_hsRun M hM coins cfg₀ t c.1)

/-- `yTilde ... k` is `processFiltration M coins (milestone τg τl k)`-strongly measurable. -/
theorem stronglyMeasurable_processFiltration_yTilde {V T Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) (P : Measure Ω)
    (τg τl L : ℕ) (ε : ℝ) (k : ℕ) :
    StronglyMeasurable[processFiltration M coins (milestone τg τl k)]
      (yTilde M hM coins cfg₀ P τg τl L ε k) := by
  rw [yTilde_def]
  exact (stronglyMeasurable_processFiltration_hsRun_comp M hM coins cfg₀ hvalid
      (milestone τg τl k) fun c ↦ (heightAtLeastCount c L : ℝ)).indicator
    (measurableSet_processFiltration_goodEventPrefix M hM coins cfg₀ hvalid P τg τl L ε k)

/-- `yTilde ... k` is integrable under `P`. -/
theorem integrable_yTilde {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G}
    (hM : ∀ s ω, (M s ω).IsMatching) (hmM : ∀ s, Measurable (M s))
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hmc : ∀ s e h, Measurable (coins s e h))
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) {P : Measure Ω} [IsFiniteMeasure P]
    (τg τl L : ℕ) (ε : ℝ) (k : ℕ) :
    Integrable (yTilde M hM coins cfg₀ P τg τl L ε k) P := by
  refine Integrable.of_bound
    ((stronglyMeasurable_processFiltration_yTilde M hM coins cfg₀ hvalid P τg τl L ε k).mono
      (processFiltration_le hmM hmc (milestone τg τl k))).aestronglyMeasurable
    (Fintype.card T : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (yTilde_nonneg M hM coins cfg₀ P τg τl L ε k ω)]
  exact yTilde_le_card M hM coins cfg₀ P τg τl L ε k ω

end GoodEventPrefixAndYTilde

section FutureConditioning

private lemma indicator_one_nonneg {Ω : Type*} (s : Set Ω) (ω : Ω) :
    0 ≤ s.indicator (fun _ ↦ (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

private lemma mem_unit_indicator {Ω : Type*} (s : Set Ω) (ω : Ω) :
    0 ≤ s.indicator (fun _ ↦ (1 : ℝ)) ω ∧ s.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 :=
  ⟨indicator_one_nonneg s ω, by by_cases h : ω ∈ s <;> simp [h]⟩

private lemma ite_one_zero_nonneg (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
  split_ifs <;> norm_num

private lemma mem_unit_ite (p : Prop) [Decidable p] :
    (0 : ℝ) ≤ (if p then 1 else 0) ∧ (if p then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

private lemma mem_unit_mul {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

private lemma integrable_of_mem_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) (h : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h ω).1]; exact (h ω).2)

private lemma measurable_collisionCount_ge {V T Ω : Type*} [Finite V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G}
    (hM : ∀ s ω, (M s ω).IsMatching) (hmM : ∀ s, Measurable (M s))
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hmc : ∀ s e h, Measurable (coins s e h))
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) (t L : ℕ) (j : T) :
    Measurable (fun ω ↦ if L ≤ collisionCount (hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω)
      (fun s e h ↦ coins s e h ω) cfg₀ t) j then (1 : ℝ) else 0) := by
  classical
  exact Measurable.ite ((processFiltration_le hmM hmc t) _
    (measurableSet_processFiltration_hsRun_pred M hM coins cfg₀ hvalid t
      fun c ↦ L ≤ collisionCount c j)) measurable_const measurable_const

private noncomputable def futMatching {V : Type*} {G : SimpleGraph V}
    (m : ℕ → Subgraph G) (s : ℕ) : Subgraph G := by
  classical
  exact match s with | 0 => ⊥ | r + 1 => if (m r).IsMatching then m r else ⊥

private lemma futMatching_isMatching {V : Type*} {G : SimpleGraph V}
    (m : ℕ → Subgraph G) (s : ℕ) : (futMatching m s).IsMatching := by
  classical
  cases s with
  | zero => intro v hv; simp [futMatching] at hv
  | succ r =>
    dsimp only [futMatching]; split_ifs with h
    · exact h
    · intro v hv; simp at hv

private def futCoins {V : Type*} (c : ℕ → Sym2 V → ℕ → Bool) (s : ℕ) : Sym2 V → ℕ → Bool :=
  match s with | 0 => fun _ _ ↦ false | r + 1 => c r

@[instance_reducible] private def futMeasSpace {V Ω : Type*} {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (t₁ : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω ↦ (fun s : ℕ ↦ M (t₁ + s + 1) ω, fun (s : ℕ) e h ↦ coins (t₁ + s + 1) e h ω))
    inferInstance

private lemma measurable_futPair {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] {M : ℕ → Ω → Subgraph G} (hmM : ∀ s, Measurable (M s))
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hmc : ∀ s e h, Measurable (coins s e h)) (t₁ : ℕ) :
    Measurable (fun ω ↦
      (fun s : ℕ ↦ M (t₁ + s + 1) ω, fun (s : ℕ) e h ↦ coins (t₁ + s + 1) e h ω)) :=
  (measurable_pi_iff.2 fun s ↦ hmM (t₁ + s + 1)).prodMk
    (measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun e ↦ measurable_pi_iff.2 fun h ↦
      hmc (t₁ + s + 1) e h)

private lemma hsRun_futMatching_eq {V T Ω : Type*} [Fintype T] {G : SimpleGraph V}
    (M : ℕ → Ω → Subgraph G) (hM : ∀ s ω, (M s ω).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (t₁ τ : ℕ) (c₁ : TokenConfig V T) (ω : Ω) :
    hsRun (futMatching fun s ↦ M (t₁ + s + 1) ω)
        (futMatching_isMatching fun s ↦ M (t₁ + s + 1) ω)
        (futCoins fun s e h ↦ coins (t₁ + s + 1) e h ω) c₁ τ =
      hsRun (fun s ↦ M (t₁ + s) ω) (fun s ↦ hM (t₁ + s) ω)
        (fun s e h ↦ coins (t₁ + s) e h ω) c₁ τ := by
  refine hsRun_congr_pos c₁ (fun s hs1 _ ↦ ?_) (fun s hs1 _ ↦ ?_)
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs1
    rw [Nat.add_comm 1 r]; dsimp only [futMatching]
    rw [ite_eq_left (hM (t₁ + r + 1) ω), show t₁ + (r + 1) = t₁ + r + 1 by omega]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs1
    rw [Nat.add_comm 1 r]; ext e h; dsimp only [futCoins]
    rw [show t₁ + (r + 1) = t₁ + r + 1 by omega]

private lemma matrixProd_futMatching_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (hM : ∀ s ω, (M s ω).IsMatching)
    (t₁ τl : ℕ) (ω : Ω) :
    matrixProd (fun s ↦ balancingMatrix (futMatching (fun r ↦ M (t₁ + r + 1) ω) s)) 1 τl =
      matrixProd (fun s ↦ balancingMatrix (M s ω)) (t₁ + 1) (t₁ + τl) := by
  rw [← matrixProd_shift (fun s ↦ balancingMatrix (M s ω)) t₁ 1 τl]
  refine matrixProd_congr_Icc _ _ fun s hs1 _ ↦ ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs1
  rw [Nat.add_comm 1 r]; dsimp only [futMatching]
  rw [ite_eq_left (hM (t₁ + r + 1) ω), show t₁ + (r + 1) = t₁ + r + 1 by omega]

private lemma finite_subgraph {V : Type*} (G : SimpleGraph V) [Finite V] : Finite (Subgraph G) :=
  Finite.of_injective (fun H : Subgraph G ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private lemma measurable_hsRun_future_comp {V T : Type*} [Finite V] [Fintype T]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    (τ : ℕ) (c₁ : TokenConfig V T) (g : TokenConfig V T → ℝ) :
    Measurable (fun p : (ℕ → Subgraph G) × (ℕ → Sym2 V → ℕ → Bool) ↦
      g (hsRun (futMatching p.1) (futMatching_isMatching p.1) (futCoins p.2) c₁ τ)) := by
  classical
  have := Fintype.ofFinite V
  have hfinG := finite_subgraph G
  have hcntT : Countable (TokenConfig V T) := Function.Injective.countable
    (f := fun c : TokenConfig V T ↦ (c.loc, c.height)) fun _ _ h ↦ by
      ext i <;> [exact congrFun (Prod.ext_iff.mp h).1 i; exact congrFun (Prod.ext_iff.mp h).2 i]
  let I := Finset.Icc 1 τ
  let extM (f : I → Subgraph G) (s : ℕ) : Subgraph G := if hs : s ∈ I then f ⟨s, hs⟩ else ⊥
  let hextM (f : {f : I → Subgraph G // ∀ j, (f j).IsMatching}) (s : ℕ) :
      (extM f.1 s).IsMatching := by
    dsimp only [extM]; split_ifs with hs
    · exact f.2 ⟨s, hs⟩
    · intro v hv; simp at hv
  let _ : MeasurableSpace (TokenConfig V T) := ⊤
  refine measurable_from_top.comp (f := fun p : (ℕ → Subgraph G) × (ℕ → Sym2 V → ℕ → Bool) ↦
    hsRun (futMatching p.1) (futMatching_isMatching p.1) (futCoins p.2) c₁ τ) fun s _ ↦ ?_
  have hpre : (fun p : (ℕ → Subgraph G) × (ℕ → Sym2 V → ℕ → Bool) ↦
      hsRun (futMatching p.1) (futMatching_isMatching p.1) (futCoins p.2) c₁ τ) ⁻¹' s =
      ⋃ cfg ∈ s, ⋃ f : {f : I → Subgraph G // ∀ j, (f j).IsMatching},
        ({m : ℕ → Subgraph G | ∀ j : I, futMatching m j.1 = f.1 j} ×ˢ
          {c : ℕ → Sym2 V → ℕ → Bool | hsRun (extM f.1) (hextM f) (futCoins c) c₁ τ = cfg}) := by
    ext ⟨m, c⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Subtype.exists,
      exists_prop]
    constructor
    · intro hmem
      refine ⟨hsRun (futMatching m) (futMatching_isMatching m) (futCoins c) c₁ τ, hmem,
        fun j ↦ futMatching m j.1, fun j ↦ futMatching_isMatching m j.1, fun _ ↦ rfl, ?_⟩
      refine (hsRun_congr_pos c₁ (t := τ) (fun r hr1 hr2 ↦ ?_) (fun _ _ _ ↦ rfl)).symm
      have hr : r ∈ I := Finset.mem_Icc.mpr ⟨hr1, hr2⟩; simp only [extM, hr, ↓reduceDIte]
    · rintro ⟨cfg, hcfg, f, hf, hm_eq, hrun⟩
      have hcongr := hsRun_congr_pos (M₁ := futMatching m) (M₂ := extM f)
        (hM₁ := futMatching_isMatching m) (hM₂ := hextM ⟨f, hf⟩)
        (c₁ := futCoins c) (c₂ := futCoins c) c₁ (t := τ) (fun r hr1 hr2 ↦ ?_) (fun _ _ _ ↦ rfl)
      · exact (hcongr.trans hrun).symm ▸ hcfg
      · have hr : r ∈ I := Finset.mem_Icc.mpr ⟨hr1, hr2⟩
        simp only [extM, hr, ↓reduceDIte]; exact hm_eq ⟨r, hr⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun cfg ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun f ↦
    MeasurableSet.prod ?_ ?_
  · rw [show {m : ℕ → Subgraph G | ∀ j : I, futMatching m j.1 = f.1 j} =
        ⋂ j : I, (fun m : ℕ → Subgraph G ↦ m (j.1 - 1)) ⁻¹'
          {H : Subgraph G | (if H.IsMatching then H else ⊥) = f.1 j} by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      refine forall_congr' fun j ↦ ?_
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp j.2).1
      rw [Nat.add_comm 1 r] at hr; simp [hr, futMatching]]
    exact MeasurableSet.iInter fun (j : I) ↦
      ((Set.toFinite _).measurableSet).preimage (measurable_pi_apply (j.1 - 1))
  · have hm_fc : ∀ (r : ℕ) (e : Sym2 V) (h : ℕ),
        Measurable (fun c : ℕ → Sym2 V → ℕ → Bool ↦ futCoins c r e h) := fun r e h ↦ by
      cases r with
      | zero => exact measurable_const
      | succ r' => exact (measurable_pi_apply h).comp ((measurable_pi_apply e).comp
          (measurable_pi_apply r'))
    exact (coinFiltration_le hm_fc τ) _
      (measurableSet_coinFiltration_hsRun (extM f.1) (hextM f) (fun r e h c ↦ futCoins c r e h)
        c₁ τ cfg)

private lemma measurableSet_gammaLocal_future_set {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    (τl : ℕ) (u : V) :
    MeasurableSet {p : (ℕ → Subgraph G) × (ℕ → Sym2 V → ℕ → Bool) |
      rowNormSq (matrixProd (fun s ↦ balancingMatrix (futMatching p.1 s)) 1 τl) u ≤
        (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹} := by
  classical
  have hfinG := finite_subgraph G
  let I := Finset.Icc 1 τl
  let g : (ℕ → Subgraph G) × (ℕ → Sym2 V → ℕ → Bool) → (I → Subgraph G) := fun p j ↦ p.1 (j.1 - 1)
  have hgm : Measurable g :=
    (measurable_pi_iff.2 fun (j : I) ↦ measurable_pi_apply (j.1 - 1)).comp measurable_fst
  let extM (f : I → Subgraph G) (s : ℕ) : Subgraph G :=
    if hs : s ∈ I then futMatching (fun r ↦ if hr : r + 1 ∈ I then f ⟨r + 1, hr⟩ else ⊥) s else ⊥
  have hSeq : {p : (ℕ → Subgraph G) × (ℕ → Sym2 V → ℕ → Bool) |
      rowNormSq (matrixProd (fun s ↦ balancingMatrix (futMatching p.1 s)) 1 τl) u ≤
        (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹} =
      g ⁻¹' {f : I → Subgraph G | rowNormSq
        (matrixProd (fun s ↦ balancingMatrix (extM f s)) 1 τl) u ≤
        (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hmp : matrixProd (fun s ↦ balancingMatrix (futMatching p.1 s)) 1 τl =
        matrixProd (fun s ↦ balancingMatrix (extM (g p) s)) 1 τl := by
      refine matrixProd_congr_Icc _ _ fun s hs1 hs2 ↦ ?_
      have hs : s ∈ I := Finset.mem_Icc.mpr ⟨hs1, hs2⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs1
      rw [Nat.add_comm 1 r] at hs ⊢
      simp only [extM, hs, ↓reduceDIte, futMatching, g, Nat.add_sub_cancel]
    rw [hmp]
  rw [hSeq]; exact ((Set.toFinite _).measurableSet).preimage hgm

private lemma measurableSet_gammaLocal_future {V Ω : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (t₁ τl : ℕ) (u : V) :
    MeasurableSet[futMeasSpace M coins t₁] (gammaLocal M τl (t₁ + τl) u) := by
  refine ⟨_, measurableSet_gammaLocal_future_set τl u, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, gammaLocal_def, Nat.add_sub_cancel,
    matrixProd_futMatching_eq M hM t₁ τl ω]

private lemma gammaGlobal_measure_ne_zero {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} {M : ℕ → Ω → Subgraph G}
    (hM : ∀ s ω, (M s ω).IsMatching) {τg τl : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmarg : IsMarginallyGoodMatchingSeq M τg τl P) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    {t : ℕ} (ht : τg ≤ t) : P (gammaGlobal M t) ≠ 0 := by
  have h3 := three_le_card_of_le_log hn
  have hprob := prob_gammaGlobal_ge hM hmarg ht
  have hlt : ((Fintype.card V : ℝ) ^ 3)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (by omega : 1 < Fintype.card V))
      (by decide))
  intro h0; rw [Measure.real_def, h0] at hprob; simp at hprob; linarith

private lemma gammaLocal_measure_ne_zero {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} (hmarg : IsMarginallyGoodMatchingSeq M τg τl P)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) {t : ℕ} (ht : τl ≤ t) (u : V) :
    P (gammaLocal M τl t u) ≠ 0 := by
  have hprob := prob_gammaLocal_ge hmarg ht u
  have hlog := real_twenty_eight_lt_log hn
  have hlt : (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by decide))
  intro h0; rw [Measure.real_def, h0] at hprob; simp at hprob; linarith

/-- Factor conditional expectation of a bounded measurable function of `(cfg₁, future)` given
`processFiltration M coins t₁`. -/
theorem condExp_future_of_validConfig {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀) (t₁ : ℕ)
    (φ : TokenConfig V T → (ℕ → Subgraph G) × (ℕ → Sym2 V → ℕ → Bool) → ℝ)
    (hφ_meas : ∀ c, IsValidConfig c → Measurable (φ c))
    {C : ℝ} (hφ_bdd : ∀ c p, IsValidConfig c → ‖φ c p‖ ≤ C) :
    P[fun ω ↦ φ (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ t₁)
        (fun s ↦ M (t₁ + s + 1) ω, fun s e h ↦ coins (t₁ + s + 1) e h ω) |
      processFiltration M coins t₁] =ᵐ[P]
    fun ω ↦ ∫ ω', φ (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ t₁)
        (fun s ↦ M (t₁ + s + 1) ω', fun s e h ↦ coins (t₁ + s + 1) e h ω') ∂P := by
  classical
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  let fut : Ω → (ℕ → Subgraph G) × (ℕ → Sym2 V → ℕ → Bool) :=
    fun ω ↦ (fun s ↦ M (t₁ + s + 1) ω, fun s e h ↦ coins (t₁ + s + 1) e h ω)
  let cfg₁ : Ω → TokenConfig V T :=
    fun ω ↦ hsRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω) (fun s e h ↦ coins s e h ω) cfg₀ t₁
  have hle₁ : futMeasSpace M coins t₁ ≤ ‹MeasurableSpace Ω› :=
    (measurable_futPair hMr.2.2.2 hcr.1 t₁).comap_le
  have hle₂ : processFiltration M coins t₁ ≤ ‹MeasurableSpace Ω› :=
    processFiltration_le hMr.2.2.2 hcr.1 t₁
  have hind : Indep (futMeasSpace M coins t₁) (processFiltration M coins t₁) P :=
    (indep_processFiltration_future hM hc t₁).symm
  have := finite_valid_config_lt (V := V) (T := T)
  let _ := Fintype.ofFinite {c : TokenConfig V T // IsValidConfig c}
  let A (c : {c : TokenConfig V T // IsValidConfig c}) : Set Ω := {ω | cfg₁ ω = c.1}
  let indA (c : {c : TokenConfig V T // IsValidConfig c}) : Ω → ℝ :=
    (A c).indicator (fun _ ↦ (1 : ℝ))
  have hInd_sm (c) : StronglyMeasurable[processFiltration M coins t₁] (indA c) :=
    stronglyMeasurable_const.indicator
      (measurableSet_processFiltration_hsRun M hMr.2.2.1 coins cfg₀ t₁ c.1)
  have hΦ_sm (c : {c : TokenConfig V T // IsValidConfig c}) :
      StronglyMeasurable[futMeasSpace M coins t₁] (fun ω ↦ φ c.1 (fut ω)) :=
    (hφ_meas c.1 c.2).stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hΦ_int (c : {c : TokenConfig V T // IsValidConfig c}) :
      Integrable (fun ω ↦ φ c.1 (fut ω)) P :=
    Integrable.of_bound ((hΦ_sm c).mono hle₁).aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall fun ω ↦ (hφ_bdd c.1 (fut ω) c.2).trans (le_max_left C 0))
  have hProd_int (c : {c : TokenConfig V T // IsValidConfig c}) :
      Integrable (fun ω ↦ indA c ω * φ c.1 (fut ω)) P := by
    refine Integrable.of_bound
      ((((hInd_sm c).mono hle₂).mul ((hΦ_sm c).mono hle₁)).aestronglyMeasurable) (max C 0)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    by_cases hω : ω ∈ A c
    · simp only [indA, Set.indicator_of_mem hω, norm_one, one_mul]
      exact (hφ_bdd c.1 (fut ω) c.2).trans (le_max_left C 0)
    · simp only [indA, Set.indicator_of_notMem hω, norm_zero, zero_mul]
      exact le_max_right C 0
  have hterm (c : {c : TokenConfig V T // IsValidConfig c}) :
      P[fun ω ↦ indA c ω * φ c.1 (fut ω) | processFiltration M coins t₁] =ᵐ[P]
        fun ω ↦ indA c ω * ∫ ω', φ c.1 (fut ω') ∂P := by
    filter_upwards [condExp_mul_known (hInd_sm c) (hProd_int c) (hΦ_int c),
      condExp_indep_eq hle₁ hle₂ (hΦ_sm c) hind] with ω hω1 hω2
    rw [hω1, hω2]
  have hsum_single (ω : Ω) (f : {c : TokenConfig V T // IsValidConfig c} → ℝ) :
      (∑ c : {c : TokenConfig V T // IsValidConfig c}, indA c ω * f c) =
        f ⟨cfg₁ ω, hsRun_preserves_isValidConfig _ _ _ hvalid t₁⟩ := by
    let c₀ : {c : TokenConfig V T // IsValidConfig c} :=
      ⟨cfg₁ ω, hsRun_preserves_isValidConfig _ _ _ hvalid t₁⟩
    rw [Finset.sum_eq_single c₀
      (fun c _ hc ↦ by
        dsimp only [indA]
        rw [Set.indicator_of_notMem (show ω ∉ A c from fun hmem ↦ hc (Subtype.ext hmem.symm)),
          zero_mul])
      (fun hc ↦ absurd (Finset.mem_univ c₀) hc)]
    dsimp only [indA]; rw [Set.indicator_of_mem (show ω ∈ A c₀ from rfl), one_mul]
  have hdecomp : (fun ω ↦ φ (cfg₁ ω) (fut ω)) =
      ∑ c : {c : TokenConfig V T // IsValidConfig c}, fun ω ↦ indA c ω * φ c.1 (fut ω) := by
    ext ω; rw [Finset.sum_apply]; exact (hsum_single ω fun c ↦ φ c.1 (fut ω)).symm
  have hsum := condExp_finsetSum (s := Finset.univ)
    (fun c _ ↦ hProd_int c) (processFiltration M coins t₁)
  filter_upwards [hsum, ae_all_iff.mpr hterm] with ω hωsum hωterm
  change P[fun ω' ↦ φ (cfg₁ ω') (fut ω') | processFiltration M coins t₁] ω = _
  rw [hdecomp, hωsum, Finset.sum_apply, Finset.sum_congr rfl fun c _ ↦ hωterm c]
  exact hsum_single ω fun c ↦ ∫ ω', φ c.1 (fut ω') ∂P

private lemma condExp_cond_of_indep {Ω : Type*} {m mfut : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ ‹MeasurableSpace Ω›) (hmfut : mfut ≤ ‹MeasurableSpace Ω›)
    (hind : Indep m mfut P) {A B : Set Ω} (hA : MeasurableSet[m] A) (hB : MeasurableSet[mfut] B)
    (hAB : P (A ∩ B) ≠ 0) {X : Ω → ℝ} (hX : Integrable X P) :
    (P[|A ∩ B])[X | m] =ᵐ[P[|A ∩ B]]
      fun ω ↦ (P.real B)⁻¹ * P[fun ω' ↦ X ω' * B.indicator (fun _ ↦ (1 : ℝ)) ω' | m] ω := by
  have hBm : MeasurableSet B := hmfut _ hB
  have : IsProbabilityMeasure (P[|A ∩ B]) := cond_isProbabilityMeasure hAB
  have hPB0 : P.real B ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨fun h0 ↦ hAB (measure_mono_null Set.inter_subset_right h0), measure_ne_top P B⟩
  have hX_cond : Integrable X (P[|A ∩ B]) := by
    rw [ProbabilityTheory.cond]; exact hX.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hAB)
  have hprod_B : (fun ω' ↦ X ω' * B.indicator (fun _ ↦ (1 : ℝ)) ω') = B.indicator X :=
    funext fun ω' ↦ by by_cases h : ω' ∈ B <;> simp [h]
  have hXB : Integrable (fun ω' ↦ X ω' * B.indicator (fun _ ↦ (1 : ℝ)) ω') P := by
    rw [hprod_B]; exact hX.indicator hBm
  let g : Ω → ℝ := fun ω ↦ (P.real B)⁻¹ * P[fun ω' ↦ X ω' * B.indicator (fun _ ↦ (1 : ℝ)) ω' | m] ω
  have hgm : StronglyMeasurable[m] g := stronglyMeasurable_condExp.const_mul _
  have hg_cond : Integrable g (P[|A ∩ B]) := by
    rw [ProbabilityTheory.cond]
    exact (integrable_condExp.const_mul _).integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hAB)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hX_cond
    (fun S _ _ ↦ hg_cond.integrableOn) (fun S hS _ ↦ ?_) hgm.aestronglyMeasurable).symm
  have hrestrict (f : Ω → ℝ) :
      ∫ ω in S, f ω ∂(P[|A ∩ B]) = (P.real (A ∩ B))⁻¹ * ∫ ω in (S ∩ A) ∩ B, f ω ∂P := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      Measure.restrict_restrict (hm _ hS), Set.inter_assoc, ENNReal.toReal_inv, Measure.real_def,
      smul_eq_mul]
  rw [hrestrict g, hrestrict X]; congr 1
  have hSAm : MeasurableSet[m] (S ∩ A) := hS.inter hA
  have hleft_eq : ∫ ω in (S ∩ A) ∩ B, g ω ∂P =
      ∫ ω, ((S ∩ A).indicator g ω) * (B.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P := by
    rw [← integral_indicator ((hm _ hSAm).inter hBm)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h1 : ω ∈ S ∩ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  have hind_fg : IndepFun ((S ∩ A).indicator g) (B.indicator (fun _ ↦ (1 : ℝ))) P :=
    indep_of_indep_of_le hind (hgm.indicator hSAm).measurable.comap_le
      (stronglyMeasurable_const.indicator hB).measurable.comap_le
  have h1_int : Integrable ((S ∩ A).indicator g) P :=
    (integrable_condExp.const_mul _).indicator (hm _ hSAm)
  have h2_int : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) P := (integrable_const _).indicator hBm
  have hg_int_eq : ∫ ω in S ∩ A, g ω ∂P =
      (P.real B)⁻¹ * ∫ ω in S ∩ A, X ω * B.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    simp only [g, integral_const_mul, setIntegral_condExp hm hXB hSAm]
  rw [hleft_eq, hind_fg.integral_fun_mul_eq_mul_integral h1_int.aestronglyMeasurable
      h2_int.aestronglyMeasurable,
    integral_indicator (hm _ hSAm), integral_indicator_const (1 : ℝ) hBm, smul_eq_mul, mul_one,
    hg_int_eq, mul_assoc, mul_comm _ (P.real B), ← mul_assoc, inv_mul_cancel₀ hPB0, one_mul,
    ← integral_indicator (hm _ hSAm), hprod_B, Set.indicator_indicator,
    integral_indicator ((hm _ hSAm).inter hBm)]

/-- `P`-conditional expectation bound on `\overline{\Gamma_\ell^{(e(k))}(u)}` given
`\mathfrak{F}^{(e(k-1))}`. -/
theorem condExp_gammaLocal_compl_le {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    {M : ℕ → Ω → Subgraph G} {τg τl : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : IsGoodMatchingSeq M τg τl P) {coins : ℕ → Sym2 V → ℕ → Ω → Bool}
    (hc : IsFairCoinProcess M coins P) {k : ℕ} (hk : 1 ≤ k) (u : V)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    P[(gammaLocal M τl (milestone τg τl k) u)ᶜ.indicator (fun _ ↦ (1 : ℝ)) |
        processFiltration M coins (milestone τg τl (k - 1))] ≤ᵐ[P]
      fun _ ↦ (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹ := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  have _ := three_le_card_of_le_log hn
  let t₁ := milestone τg τl (k - 1)
  let t₂ := milestone τg τl k
  have ht₂ : t₁ + τl = t₂ := milestone_pred_add τg τl hk
  have hle₁ : futMeasSpace M coins t₁ ≤ ‹MeasurableSpace Ω› :=
    (measurable_futPair hMr.2.2.2 hcr.1 t₁).comap_le
  have hle₂ : processFiltration M coins t₁ ≤ ‹MeasurableSpace Ω› :=
    processFiltration_le hMr.2.2.2 hcr.1 t₁
  have hΓ_m₁ : MeasurableSet[futMeasSpace M coins t₁] (gammaLocal M τl t₂ u) := by
    rw [← ht₂]; exact measurableSet_gammaLocal_future M hMr.2.2.1 coins t₁ τl u
  have hce := condExp_indep_eq hle₁ hle₂
    ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hΓ_m₁.compl)
    (indep_processFiltration_future hM hc t₁).symm
  have hΓ_meas : MeasurableSet (gammaLocal M τl t₂ u) := hle₁ _ hΓ_m₁
  have hprob_compl : P.real (gammaLocal M τl t₂ u)ᶜ ≤ (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹ := by
    have hprob := prob_gammaLocal_ge hMr.1 (t := t₂)
      (by rw [← ht₂]; exact Nat.le_add_left τl t₁) u
    have hc_eq := measureReal_compl hΓ_meas (μ := P)
    rw [probReal_univ] at hc_eq; linarith
  filter_upwards [hce] with ω hω
  rw [hω, integral_indicator_const (1 : ℝ) hΓ_meas.compl, smul_eq_mul, mul_one]; exact hprob_compl

/-- Claim 2 (`Camera-Ready-arXiv-long.tex:1846-1851`): conditional probability bound on
`\overline{\Gamma_\ell^{(e(k))}(u)}` given `\mathfrak{F}^{(e(k-1))}` and `\Gamma_g^{(e(k-1))}`. -/
theorem condProb_gammaLocal_compl_le {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    {M : ℕ → Ω → Subgraph G} {τg τl : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : IsGoodMatchingSeq M τg τl P) {coins : ℕ → Sym2 V → ℕ → Ω → Bool}
    (hc : IsFairCoinProcess M coins P) {k : ℕ} (hk : 1 ≤ k) (u : V)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    (P[|gammaGlobal M (milestone τg τl (k - 1))])[
        (gammaLocal M τl (milestone τg τl k) u)ᶜ.indicator (fun _ ↦ (1 : ℝ)) |
        processFiltration M coins (milestone τg τl (k - 1))] ≤ᵐ[
        P[|gammaGlobal M (milestone τg τl (k - 1))]]
      fun _ ↦ (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹ := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  let t₁ := milestone τg τl (k - 1)
  let t₂ := milestone τg τl k
  have hle₂ : processFiltration M coins t₁ ≤ ‹MeasurableSpace Ω› :=
    processFiltration_le hMr.2.2.2 hcr.1 t₁
  have hPg0 : P (gammaGlobal M t₁) ≠ 0 :=
    gammaGlobal_measure_ne_zero hMr.2.2.1 hMr.1 hn
      (by dsimp [t₁]; rw [milestone_def]; exact Nat.le_add_right τg _)
  have hΓ_meas : MeasurableSet (gammaLocal M τl t₂ u) :=
    (processFiltration_le hMr.2.2.2 hcr.1 t₂) _
      (measurableSet_processFiltration_gammaLocal M coins τl t₂ u)
  have hcond := condExp_cond_of_indep hle₂ (bot_le (a := ‹MeasurableSpace Ω›))
    (indep_bot_right _) (measurableSet_processFiltration_gammaGlobal M coins t₁)
    MeasurableSet.univ (by simpa using hPg0) ((integrable_const (1 : ℝ)).indicator hΓ_meas.compl)
  rw [Set.inter_univ] at hcond
  filter_upwards [hcond, cond_absolutelyContinuous (μ := P) (s := gammaGlobal M t₁)
    (condExp_gammaLocal_compl_le hM hc hk u hn)] with ω hω1 hω2
  rw [hω1]; simpa [probReal_univ] using hω2

/-- Pointwise inclusion for `k ≥ 1`:
`\cE^{(e(k))} ∩ \Gamma_\ell^{(e(k))}(u) ⊆ \cL^{(e(k))}(u) ∩ \Gamma_\ell^{(e(k))}(u)`. -/
theorem goodEventE_inter_gammaLocal_subset {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (P : Measure Ω) (τg τl L : ℕ) (ε : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (u : V) :
    goodEventE M hM coins cfg₀ P τg τl L ε k ∩ gammaLocal M τl (milestone τg τl k) u ⊆
      goodEventL M hM coins cfg₀ P τg τl L ε k u ∩ gammaLocal M τl (milestone τg τl k) u := by
  rintro ω ⟨hE, hΓ⟩
  refine ⟨?_, hΓ⟩
  rw [goodEventE_def] at hE
  have hEat := Set.mem_iInter.mp hE u
  rw [goodEventEAt_def, ite_eq_right (by omega : k ≠ 0)] at hEat
  rcases hEat.2 with hc | hL
  · exact absurd hΓ hc
  · exact hL

private lemma integral_collision_ge_gammaLocal_le {V T Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G}
    (hM : ∀ s ω, (M s ω).IsMatching) (hmM : ∀ s, Measurable (M s))
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hmc : ∀ s e h, Measurable (coins s e h))
    {τg τl : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmarg : IsMarginallyGoodMatchingSeq M τg τl P)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (t₁ L : ℕ) (hL_pos : 1 ≤ L) {ε : ℝ} (u : V) (c : TokenConfig V T) (j : T)
    (hgood : condFutCollisionExp M hM coins P τl t₁ u c j ≤
      (L : ℝ) - ε + (Real.log (Fintype.card V : ℝ) ^ 4)⁻¹) :
    ∫ ω', (if L ≤ collisionCount (hsRun (futMatching fun s ↦ M (t₁ + s + 1) ω')
        (futMatching_isMatching _) (futCoins fun s e h ↦ coins (t₁ + s + 1) e h ω') c τl) j
        then (1 : ℝ) else 0) *
      (if rowNormSq (matrixProd (fun s ↦ balancingMatrix
        (futMatching (fun r ↦ M (t₁ + r + 1) ω') s)) 1 τl) u ≤
        (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ then (1 : ℝ) else 0) ∂P ≤
      P.real (gammaLocal M τl (t₁ + τl) u) *
        (1 - ε / (L : ℝ) + 1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4)) := by
  let Γl : Set Ω := gammaLocal M τl (t₁ + τl) u
  have hΓl_m : MeasurableSet Γl :=
    (processFiltration_le hmM hmc (t₁ + τl)) _
      (measurableSet_processFiltration_gammaLocal M coins τl (t₁ + τl) u)
  have hPΓ0 : P Γl ≠ 0 := gammaLocal_measure_ne_zero hmarg hn (Nat.le_add_left τl t₁) u
  have hprob_Γ_pos : 0 < P.real Γl := ENNReal.toReal_pos hPΓ0 (measure_ne_top P Γl)
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) := by linarith [real_twenty_eight_lt_log hn]
  have hm_fut := measurable_futPair hmM hmc t₁
  let Zf : Ω → ℕ := fun ω' ↦ collisionCount (hsRun (fun s ↦ M (t₁ + s) ω')
    (fun s ↦ hM (t₁ + s) ω') (fun s e h ↦ coins (t₁ + s) e h ω') c τl) j
  have hZf_meas : Measurable (fun ω' ↦ (Zf ω' : ℝ)) := by
    have : (fun ω' ↦ (Zf ω' : ℝ)) =
        (fun p ↦ (collisionCount (hsRun (futMatching p.1) (futMatching_isMatching p.1)
          (futCoins p.2) c τl) j : ℝ)) ∘
        (fun ω' ↦ (fun s ↦ M (t₁ + s + 1) ω', fun s e h ↦ coins (t₁ + s + 1) e h ω')) := by
      ext ω'; dsimp only [Function.comp_def, Zf]; rw [hsRun_futMatching_eq]
    rw [this]
    exact (measurable_hsRun_future_comp τl c fun cfg' ↦ (collisionCount cfg' j : ℝ)).comp hm_fut
  let S : Set Ω := {ω' | (L : ℝ) ≤ (Zf ω' : ℝ)}
  have hS_m : MeasurableSet S := hZf_meas measurableSet_Ici
  have hint_eq : ∫ ω', (if L ≤ collisionCount (hsRun (futMatching fun s ↦ M (t₁ + s + 1) ω')
        (futMatching_isMatching _) (futCoins fun s e h ↦ coins (t₁ + s + 1) e h ω') c τl) j
        then (1 : ℝ) else 0) *
      (if rowNormSq (matrixProd (fun s ↦ balancingMatrix
        (futMatching (fun r ↦ M (t₁ + r + 1) ω') s)) 1 τl) u ≤
        (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ then (1 : ℝ) else 0) ∂P =
      P.real Γl * (P[|Γl]).real S := by
    have hfn : (fun ω' ↦ (if L ≤ collisionCount (hsRun (futMatching fun s ↦ M (t₁ + s + 1) ω')
          (futMatching_isMatching _) (futCoins fun s e h ↦ coins (t₁ + s + 1) e h ω') c τl) j
          then (1 : ℝ) else 0) *
        (if rowNormSq (matrixProd (fun s ↦ balancingMatrix
          (futMatching (fun r ↦ M (t₁ + r + 1) ω') s)) 1 τl) u ≤
          (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ then (1 : ℝ) else 0)) =
        (Γl ∩ S).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'
      rw [hsRun_futMatching_eq M hM coins t₁ τl c ω', matrixProd_futMatching_eq M hM t₁ τl ω']
      by_cases hΓ' : ω' ∈ Γl
      · have hΓ_val : rowNormSq (matrixProd (fun s ↦ balancingMatrix (M s ω')) (t₁ + 1) (t₁ + τl))
            u ≤ (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ := by
          simpa [Γl, gammaLocal_def, Nat.add_sub_cancel] using hΓ'
        by_cases hS' : ω' ∈ S
        · have hLn : L ≤ Zf ω' := by dsimp only [S] at hS'; exact_mod_cast hS'
          rw [ite_eq_left hLn, ite_eq_left hΓ_val, mul_one,
            Set.indicator_of_mem (show ω' ∈ Γl ∩ S from ⟨hΓ', hS'⟩)]
        · have hLn : ¬ L ≤ Zf ω' := by dsimp only [S] at hS'; exact_mod_cast hS'
          rw [ite_eq_right hLn, zero_mul,
            Set.indicator_of_notMem (show ω' ∉ Γl ∩ S from fun h ↦ hS' h.2)]
      · have hΓ_val : ¬ rowNormSq (matrixProd (fun s ↦ balancingMatrix (M s ω')) (t₁ + 1) (t₁ + τl))
            u ≤ (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ := by
          simpa [Γl, gammaLocal_def, Nat.add_sub_cancel] using hΓ'
        rw [ite_eq_right hΓ_val, mul_zero,
          Set.indicator_of_notMem (show ω' ∉ Γl ∩ S from fun h ↦ hΓ' h.1)]
    rw [hfn, integral_indicator_const (1 : ℝ) (hΓl_m.inter hS_m), smul_eq_mul, mul_one]
    simp only [Measure.real_def] at hprob_Γ_pos ⊢
    rw [cond_apply hΓl_m, ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
      mul_inv_cancel₀ hprob_Γ_pos.ne', one_mul]
  rw [hint_eq]
  refine mul_le_mul_of_nonneg_left ?_ hprob_Γ_pos.le
  have : IsProbabilityMeasure (P[|Γl]) := cond_isProbabilityMeasure hPΓ0
  have hZf_int : Integrable (fun ω' ↦ (Zf ω' : ℝ)) (P[|Γl]) :=
    Integrable.of_bound hZf_meas.aestronglyMeasurable (Fintype.card T : ℝ)
      (Filter.Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast collisionCount_le_card _ j)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hZf_int (L : ℝ)
  have hprob_markov : (P[|Γl]).real S ≤
      (L : ℝ)⁻¹ * condFutCollisionExp M hM coins P τl t₁ u c j := by
    rw [condFutCollisionExp_def]
    exact (le_inv_mul_iff₀ hL_pos_r).mpr hmarkov
  refine (hprob_markov.trans (mul_le_mul_of_nonneg_left hgood
    (inv_nonneg.mpr hL_pos_r.le))).trans_eq ?_
  field_simp [hL_pos_r.ne', hlog_pos.ne']

/-- Unnormalized `P`-conditional expectation bound on
`\1_{Z_j^{(e(k))} ≥ L} \cdot \1_{\cE^{(e(k))} ∩ \Gamma_\ell^{(e(k))}(u)}` given
`\mathfrak{F}^{(e(k-1))}` (used directly in Lemma 13, `Camera-Ready-arXiv-long.tex:1778-1788`). -/
theorem condExp_collision_ge_goodEventE_inter_le {V T Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (hL_pos : 1 ≤ L) {ε : ℝ} (hε : ε ≤ (L : ℝ))
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) {k : ℕ} (hk : 1 ≤ k) (j : T) (u : V) :
    P[fun ω ↦
        ({ω' | (hsRun (fun s ↦ M s ω')
          (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω')
          (fun s e h ↦ coins s e h ω') cfg₀ (milestone τg τl (k - 1))).loc j = u}).indicator
          (fun _ ↦ (1 : ℝ)) ω *
          ((if L ≤ collisionCount (hsRun (fun s ↦ M s ω)
            (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
            (fun s e h ↦ coins s e h ω) cfg₀ (milestone τg τl k)) j then (1 : ℝ) else 0) *
            (goodEventE M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
              coins cfg₀ P τg τl L ε k ∩
              gammaLocal M τl (milestone τg τl k) u).indicator (fun _ ↦ (1 : ℝ)) ω) |
      processFiltration M coins (milestone τg τl (k - 1))] ≤ᵐ[P]
    fun ω ↦ ({ω' | (hsRun (fun s ↦ M s ω')
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω')
        (fun s e h ↦ coins s e h ω') cfg₀ (milestone τg τl (k - 1))).loc j = u}).indicator
      (fun _ ↦ P.real (gammaLocal M τl (milestone τg τl k) u) *
        (1 - ε / (L : ℝ) + 1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4))) ω := by
  classical
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  have _ := three_le_card_of_le_log hn
  let hM' := hMr.2.2.1
  let t₁ := milestone τg τl (k - 1)
  let t₂ := milestone τg τl k
  have ht₂ : t₁ + τl = t₂ := milestone_pred_add τg τl hk
  let cfg₁ : Ω → TokenConfig V T :=
    fun ω ↦ hsRun (fun s ↦ M s ω) (fun s ↦ hM' s ω) (fun s e h ↦ coins s e h ω) cfg₀ t₁
  let cfg₂ : Ω → TokenConfig V T :=
    fun ω ↦ hsRun (fun s ↦ M s ω) (fun s ↦ hM' s ω) (fun s e h ↦ coins s e h ω) cfg₀ t₂
  let locU : Set Ω := {ω | (cfg₁ ω).loc j = u}
  let goodL : Set Ω := goodEventL M hM' coins cfg₀ P τg τl L ε k u
  let goodE : Set Ω := goodEventE M hM' coins cfg₀ P τg τl L ε k
  let Γl : Set Ω := gammaLocal M τl t₂ u
  let Zge : Ω → ℝ := fun ω ↦ if L ≤ collisionCount (cfg₂ ω) j then (1 : ℝ) else 0
  have hlocU_m : MeasurableSet[processFiltration M coins t₁] locU :=
    measurableSet_processFiltration_hsRun_pred M hM' coins cfg₀ hvalid t₁ (fun c ↦ c.loc j = u)
  have hgoodL_m : MeasurableSet[processFiltration M coins t₁] goodL :=
    measurableSet_processFiltration_goodEventL M hM' coins cfg₀ hvalid P τg τl L ε k u
  have hgoodE_m : MeasurableSet goodE := (processFiltration_le hMr.2.2.2 hcr.1 t₂) _
    (measurableSet_processFiltration_goodEventE M hM' coins cfg₀ hvalid P τg τl L ε k)
  have hΓl_m : MeasurableSet Γl := (processFiltration_le hMr.2.2.2 hcr.1 t₂) _
    (measurableSet_processFiltration_gammaLocal M coins τl t₂ u)
  have hZge_m : Measurable Zge :=
    measurable_collisionCount_ge hM' hMr.2.2.2 hcr.1 cfg₀ hvalid t₂ L j
  have hsub := goodEventE_inter_gammaLocal_subset M hM' coins cfg₀ P τg τl L ε hk u
  have hpt : ∀ ω, locU.indicator (fun _ ↦ (1 : ℝ)) ω *
        (Zge ω * (goodE ∩ Γl).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
      (locU ∩ goodL).indicator (fun _ ↦ (1 : ℝ)) ω *
        (Zge ω * Γl.indicator (fun _ ↦ (1 : ℝ)) ω) := fun ω ↦ by
    by_cases h1 : ω ∈ locU
    · by_cases h2 : ω ∈ goodE ∩ Γl
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem (show ω ∈ locU ∩ goodL from ⟨h1, (hsub h2).1⟩),
          Set.indicator_of_mem h2.2]
      · rw [Set.indicator_of_notMem h2, mul_zero, mul_zero]
        exact (mem_unit_mul (mem_unit_indicator _ ω)
          (mem_unit_mul (mem_unit_ite _) (mem_unit_indicator _ ω))).1
    · rw [Set.indicator_of_notMem h1, zero_mul,
        Set.indicator_of_notMem (show ω ∉ locU ∩ goodL from fun h ↦ h1 h.1), zero_mul]
  have hf_int : Integrable (fun ω ↦ locU.indicator (fun _ ↦ (1 : ℝ)) ω *
      (Zge ω * (goodE ∩ Γl).indicator (fun _ ↦ (1 : ℝ)) ω)) P :=
    integrable_of_mem_unit ((measurable_const.indicator ((processFiltration_le hMr.2.2.2 hcr.1 t₁)
        _ hlocU_m)).mul (hZge_m.mul (measurable_const.indicator (hgoodE_m.inter hΓl_m))))
      fun ω ↦ mem_unit_mul (mem_unit_indicator _ ω)
        (mem_unit_mul (mem_unit_ite _) (mem_unit_indicator _ ω))
  have hg_int : Integrable (fun ω ↦ (locU ∩ goodL).indicator (fun _ ↦ (1 : ℝ)) ω *
      (Zge ω * Γl.indicator (fun _ ↦ (1 : ℝ)) ω)) P :=
    integrable_of_mem_unit ((measurable_const.indicator ((processFiltration_le hMr.2.2.2 hcr.1 t₁)
        _ (hlocU_m.inter hgoodL_m))).mul (hZge_m.mul (measurable_const.indicator hΓl_m)))
      fun ω ↦ mem_unit_mul (mem_unit_indicator _ ω)
        (mem_unit_mul (mem_unit_ite _) (mem_unit_indicator _ ω))
  have hZΓ_int : Integrable (fun ω ↦ Zge ω * Γl.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    integrable_of_mem_unit (hZge_m.mul (measurable_const.indicator hΓl_m))
      fun ω ↦ mem_unit_mul (mem_unit_ite _) (mem_unit_indicator _ ω)
  let φ : TokenConfig V T → (ℕ → Subgraph G) × (ℕ → Sym2 V → ℕ → Bool) → ℝ := fun c p ↦
    (if L ≤ collisionCount (hsRun (futMatching p.1) (futMatching_isMatching p.1)
        (futCoins p.2) c τl) j then (1 : ℝ) else 0) *
      if rowNormSq (matrixProd (fun s ↦ balancingMatrix (futMatching p.1 s)) 1 τl) u ≤
        (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ then (1 : ℝ) else 0
  have hφ_meas : ∀ c, IsValidConfig c → Measurable (φ c) := fun c _ ↦
    (measurable_hsRun_future_comp τl c
      fun cfg' ↦ if L ≤ collisionCount cfg' j then (1 : ℝ) else 0).mul
      (Measurable.ite (measurableSet_gammaLocal_future_set τl u) measurable_const measurable_const)
  have hφ_bdd : ∀ c p, IsValidConfig c → ‖φ c p‖ ≤ 1 := fun c p _ ↦ by
    dsimp only [φ]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (ite_one_zero_nonneg _) (ite_one_zero_nonneg _))]
    exact (mem_unit_mul (mem_unit_ite _) (mem_unit_ite _)).2
  have hZΓ_eq : (fun ω ↦ Zge ω * Γl.indicator (fun _ ↦ (1 : ℝ)) ω) =
      fun ω ↦ φ (cfg₁ ω) (fun s ↦ M (t₁ + s + 1) ω, fun s e h ↦ coins (t₁ + s + 1) e h ω) := by
    ext ω; dsimp only [φ, Zge, cfg₁]
    rw [hsRun_futMatching_eq M hM' coins t₁ τl,
      ← hsRun_add (fun s ↦ M s ω) (fun s ↦ hM' s ω) (fun s e h ↦ coins s e h ω) cfg₀ t₁ τl,
      ht₂, matrixProd_futMatching_eq M hM' t₁ τl ω]
    congr 1; by_cases hmem : ω ∈ Γl
    · rw [Set.indicator_of_mem hmem, ite_eq_left
        (by simpa [Γl, gammaLocal_def, ← ht₂, Nat.add_sub_cancel] using hmem)]
    · rw [Set.indicator_of_notMem hmem, ite_eq_right
        (by simpa [Γl, gammaLocal_def, ← ht₂, Nat.add_sub_cancel] using hmem)]
  have hmono := condExp_mono hf_int hg_int (Filter.Eventually.of_forall hpt)
    (m := processFiltration M coins t₁)
  have hpull := condExp_mul_known (stronglyMeasurable_const.indicator (hlocU_m.inter hgoodL_m))
    hg_int hZΓ_int
  have hfut := condExp_future_of_validConfig hM hc hvalid t₁ φ hφ_meas hφ_bdd
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hrhs_nn : 0 ≤ 1 - ε / (L : ℝ) + 1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) := by
    have hεL : ε / (L : ℝ) ≤ 1 := (div_le_one hL_pos_r).mpr hε
    have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) := by linarith [real_twenty_eight_lt_log hn]
    have hterm : 0 ≤ 1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) := by positivity
    linarith
  filter_upwards [hmono, hpull, hfut] with ω hω1 hω2 hω3
  have hZΓ' : P[fun ω' ↦ Zge ω' * Γl.indicator (fun _ ↦ (1 : ℝ)) ω' |
        processFiltration M coins t₁] ω =
      ∫ ω', φ (cfg₁ ω) (fun s ↦ M (t₁ + s + 1) ω',
        fun s e h ↦ coins (t₁ + s + 1) e h ω') ∂P := by
    rw [hZΓ_eq]; exact hω3
  have hstep : P[fun ω' ↦ locU.indicator (fun _ ↦ (1 : ℝ)) ω' *
        (Zge ω' * (goodE ∩ Γl).indicator (fun _ ↦ (1 : ℝ)) ω') |
      processFiltration M coins t₁] ω ≤
      (locU ∩ goodL).indicator (fun _ ↦ (1 : ℝ)) ω *
        ∫ ω', φ (cfg₁ ω) (fun s ↦ M (t₁ + s + 1) ω',
          fun s e h ↦ coins (t₁ + s + 1) e h ω') ∂P :=
    hω1.trans_eq (hω2.trans (congrArg _ hZΓ'))
  by_cases hmem : ω ∈ locU ∩ goodL
  · rw [Set.indicator_of_mem hmem, one_mul] at hstep; rw [Set.indicator_of_mem hmem.1]
    have hgood_bd : condFutCollisionExp M hM' coins P τl t₁ u (cfg₁ ω) j ≤
        (L : ℝ) - ε + (Real.log (Fintype.card V : ℝ) ^ 4)⁻¹ := by
      have hgL := hmem.2; dsimp only [goodL] at hgL; rw [goodEventL_def] at hgL
      exact hgL j hmem.1
    refine hstep.trans ?_
    have hlem := integral_collision_ge_gammaLocal_le hM' hMr.2.2.2 hcr.1 hMr.1 hn t₁ L hL_pos u
      (cfg₁ ω) j (ε := ε) hgood_bd
    dsimp only [φ] at hlem ⊢; rwa [← milestone_pred_add τg τl hk]
  · rw [Set.indicator_of_notMem hmem, zero_mul] at hstep
    exact hstep.trans (Set.indicator_nonneg (fun _ _ ↦ mul_nonneg measureReal_nonneg hrhs_nn) ω)

/-- Claim 3 (`Camera-Ready-arXiv-long.tex:1853-1861`): conditional expectation bound on
`\1_{Z_j^{(e(k))} ≥ L} \cdot \1_{\cE^{(e(k))}}` given `\mathfrak{F}^{(e(k-1))}`,
`\Gamma_g^{(e(k-1))}`, and `\Gamma_\ell^{(e(k))}(u)`. -/
theorem condExp_collision_ge_goodEventE_le {V T Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (hL_pos : 1 ≤ L) {ε : ℝ} (hε : ε ≤ (L : ℝ))
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) {k : ℕ} (hk : 1 ≤ k) (j : T) (u : V) :
    ∀ᵐ ω ∂(P[|gammaGlobal M (milestone τg τl (k - 1)) ∩
        gammaLocal M τl (milestone τg τl k) u]),
      (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ (milestone τg τl (k - 1))).loc j = u →
      (P[|gammaGlobal M (milestone τg τl (k - 1)) ∩
          gammaLocal M τl (milestone τg τl k) u])[
        fun ω' ↦ (if L ≤ collisionCount (hsRun (fun s ↦ M s ω')
            (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω')
            (fun s e h ↦ coins s e h ω') cfg₀ (milestone τg τl k)) j then (1 : ℝ) else 0) *
          (goodEventE M (fun s ω' ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω')
            coins cfg₀ P τg τl L ε k).indicator (fun _ ↦ (1 : ℝ)) ω' |
        processFiltration M coins (milestone τg τl (k - 1))] ω ≤
        1 - ε / (L : ℝ) + 1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  let hM' := hMr.2.2.1
  let t₁ := milestone τg τl (k - 1)
  let t₂ := milestone τg τl k
  have ht₂ : t₁ + τl = t₂ := milestone_pred_add τg τl hk
  have hle₁ : futMeasSpace M coins t₁ ≤ ‹MeasurableSpace Ω› :=
    (measurable_futPair hMr.2.2.2 hcr.1 t₁).comap_le
  have hle₂ : processFiltration M coins t₁ ≤ ‹MeasurableSpace Ω› :=
    processFiltration_le hMr.2.2.2 hcr.1 t₁
  have hind : Indep (processFiltration M coins t₁) (futMeasSpace M coins t₁) P :=
    indep_processFiltration_future hM hc t₁
  let Γg := gammaGlobal M t₁
  let Γl := gammaLocal M τl t₂ u
  have hΓg_m : MeasurableSet[processFiltration M coins t₁] Γg :=
    measurableSet_processFiltration_gammaGlobal M coins t₁
  have hΓl_m₁ : MeasurableSet[futMeasSpace M coins t₁] Γl := by
    rw [show Γl = gammaLocal M τl (t₁ + τl) u by rw [ht₂]]
    exact measurableSet_gammaLocal_future M hM' coins t₁ τl u
  have hPg0 : P Γg ≠ 0 := gammaGlobal_measure_ne_zero hM' hMr.1 hn
    (by dsimp [t₁]; rw [milestone_def]; exact Nat.le_add_right τg _)
  have hPl0 : P Γl ≠ 0 :=
    gammaLocal_measure_ne_zero hMr.1 hn (by rw [← ht₂]; exact Nat.le_add_left τl t₁) u
  have hPgl0 : P (Γg ∩ Γl) ≠ 0 := by
    rw [(hind.indepSet_of_measurableSet hΓg_m hΓl_m₁).measure_inter_eq_mul]
    exact mul_ne_zero hPg0 hPl0
  have hprob_Γl_pos : 0 < P.real Γl := ENNReal.toReal_pos hPl0 (measure_ne_top P Γl)
  let locU : Set Ω := {ω | (hsRun (fun s ↦ M s ω) (fun s ↦ hM' s ω)
    (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc j = u}
  have hlocU_m : MeasurableSet[processFiltration M coins t₁] locU :=
    measurableSet_processFiltration_hsRun_pred M hM' coins cfg₀ hvalid t₁ (fun c ↦ c.loc j = u)
  let Y : Ω → ℝ := fun ω ↦
    (if L ≤ collisionCount (hsRun (fun s ↦ M s ω) (fun s ↦ hM' s ω)
      (fun s e h ↦ coins s e h ω) cfg₀ t₂) j then (1 : ℝ) else 0) *
      (goodEventE M hM' coins cfg₀ P τg τl L ε k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hY_meas : Measurable Y :=
    (measurable_collisionCount_ge hM' hMr.2.2.2 hcr.1 cfg₀ hvalid t₂ L j).mul
      (measurable_const.indicator ((processFiltration_le hMr.2.2.2 hcr.1 t₂) _
        (measurableSet_processFiltration_goodEventE M hM' coins cfg₀ hvalid P τg τl L ε k)))
  have hY01 (ω : Ω) : 0 ≤ Y ω ∧ Y ω ≤ 1 :=
    mem_unit_mul (mem_unit_ite _) (mem_unit_indicator _ ω)
  have hX_int : Integrable (fun ω ↦ locU.indicator (fun _ ↦ (1 : ℝ)) ω * Y ω) P :=
    integrable_of_mem_unit ((measurable_const.indicator (hle₂ _ hlocU_m)).mul hY_meas)
      fun ω ↦ mem_unit_mul (mem_unit_indicator _ ω) (hY01 ω)
  have : IsProbabilityMeasure (P[|Γg ∩ Γl]) := cond_isProbabilityMeasure hPgl0
  have hY_int : Integrable Y (P[|Γg ∩ Γl]) := integrable_of_mem_unit hY_meas hY01
  have hlocY_int :
      Integrable (fun ω ↦ locU.indicator (fun _ ↦ (1 : ℝ)) ω * Y ω) (P[|Γg ∩ Γl]) := by
    rw [ProbabilityTheory.cond]
    exact hX_int.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hPgl0)
  have hpull := condExp_mul_known (P := P[|Γg ∩ Γl])
    (stronglyMeasurable_const.indicator hlocU_m) hlocY_int hY_int
  have hcond := condExp_cond_of_indep hle₂ hle₁ hind hΓg_m hΓl_m₁ hPgl0 hX_int
  have hbound := cond_absolutelyContinuous (μ := P) (s := Γg ∩ Γl)
    (condExp_collision_ge_goodEventE_inter_le hM hc hvalid L hL_pos hε hn hk j u)
  filter_upwards [hpull, hcond, hbound] with ω hω1 hω2 hω3 hloc
  have hmem : ω ∈ locU := hloc
  have h1 : (P[|Γg ∩ Γl])[Y | processFiltration M coins t₁] ω =
      (P[|Γg ∩ Γl])[fun ω' ↦ locU.indicator (fun _ ↦ (1 : ℝ)) ω' * Y ω' |
        processFiltration M coins t₁] ω := by simpa [Set.indicator_of_mem hmem] using hω1.symm
  have hprod_eq : (fun ω' ↦ (locU.indicator (fun _ ↦ (1 : ℝ)) ω' * Y ω') *
        Γl.indicator (fun _ ↦ (1 : ℝ)) ω') =
      fun ω' ↦ locU.indicator (fun _ ↦ (1 : ℝ)) ω' *
        ((if L ≤ collisionCount (hsRun (fun s ↦ M s ω') (fun s ↦ hM' s ω')
            (fun s e h ↦ coins s e h ω') cfg₀ t₂) j then (1 : ℝ) else 0) *
          (goodEventE M hM' coins cfg₀ P τg τl L ε k ∩ Γl).indicator (fun _ ↦ (1 : ℝ)) ω') := by
    ext ω'; by_cases hA : ω' ∈ goodEventE M hM' coins cfg₀ P τg τl L ε k <;>
      by_cases hB : ω' ∈ Γl <;> simp [Y, hA, hB]
  rw [h1, hω2, hprod_eq]
  dsimp only [t₁, t₂, locU, Γl, hM'] at hω3 ⊢
  rw [Set.indicator_of_mem hmem] at hω3
  refine (mul_le_mul_of_nonneg_left hω3 (inv_nonneg.mpr hprob_Γl_pos.le)).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ hprob_Γl_pos.ne', one_mul]

end FutureConditioning

section ExpectedDrop

/-- Lemma 13 (`Camera-Ready-arXiv-long.tex:1778-1788`, conditional form indexed by `k` and `k + 1`):
`P[\tilde{Y}^{(e(k+1))} | \mathfrak{F}^{(e(k))}] ≤`
`(1 - ε/L + 2/(L log^4 n)) * \tilde{Y}^{(e(k))}`. -/
theorem condExp_yTilde_succ_le {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (hL_pos : 1 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    {ε : ℝ} (hε : ε ≤ (L : ℝ)) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) (k : ℕ) :
    P[yTilde M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        coins cfg₀ P τg τl L ε (k + 1) |
      processFiltration M coins (milestone τg τl k)] ≤ᵐ[P]
    fun ω ↦ (1 - ε / (L : ℝ) + 2 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4)) *
      yTilde M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        coins cfg₀ P τg τl L ε k ω := by
  classical
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  let hM' := hMr.2.2.1
  let t₁ := milestone τg τl k
  let t₂ := milestone τg τl (k + 1)
  have ht₁₂ : t₁ ≤ t₂ := by dsimp [t₁, t₂]; rw [milestone_succ]; exact Nat.le_add_right _ _
  let pref := goodEventPrefix M hM' coins cfg₀ P τg τl L ε k
  let goodE := goodEventE M hM' coins cfg₀ P τg τl L ε (k + 1)
  let cfg₁ : Ω → TokenConfig V T :=
    fun ω ↦ hsRun (fun s ↦ M s ω) (fun s ↦ hM' s ω) (fun s e h ↦ coins s e h ω) cfg₀ t₁
  let cfg₂ : Ω → TokenConfig V T :=
    fun ω ↦ hsRun (fun s ↦ M s ω) (fun s ↦ hM' s ω) (fun s e h ↦ coins s e h ω) cfg₀ t₂
  let h_ind (j : T) : Ω → ℝ := fun ω ↦
    pref.indicator (fun _ ↦ (1 : ℝ)) ω * (if L + 1 ≤ (cfg₁ ω).height j then (1 : ℝ) else 0)
  let loc_ind (j : T) (u : V) : Ω → ℝ :=
    ({ω' | (cfg₁ ω').loc j = u}).indicator (fun _ ↦ (1 : ℝ))
  let A_term (j : T) (u : V) : Ω → ℝ := fun ω ↦
    loc_ind j u ω * (gammaLocal M τl t₂ u)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω
  let B_term (j : T) (u : V) : Ω → ℝ := fun ω ↦
    loc_ind j u ω * ((if L ≤ collisionCount (cfg₂ ω) j then (1 : ℝ) else 0) *
      (goodE ∩ gammaLocal M τl t₂ u).indicator (fun _ ↦ (1 : ℝ)) ω)
  let S_tok (j : T) : Ω → ℝ := fun ω ↦ ∑ u : V, (A_term j u ω + B_term j u ω)
  have hle₁ := processFiltration_le hMr.2.2.2 hcr.1 t₁
  have hle₂ := processFiltration_le hMr.2.2.2 hcr.1 t₂
  have hh_sm (j : T) : StronglyMeasurable[processFiltration M coins t₁] (h_ind j) :=
    (stronglyMeasurable_const.indicator
      (measurableSet_processFiltration_goodEventPrefix M hM' coins cfg₀ hvalid P τg τl L ε k)).mul
      (stronglyMeasurable_processFiltration_hsRun_comp M hM' coins cfg₀ hvalid t₁
        fun c ↦ if L + 1 ≤ c.height j then (1 : ℝ) else 0)
  have hloc_sm (j : T) (u : V) : StronglyMeasurable[processFiltration M coins t₁] (loc_ind j u) :=
    stronglyMeasurable_const.indicator
      (measurableSet_processFiltration_hsRun_pred M hM' coins cfg₀ hvalid t₁ fun c ↦ c.loc j = u)
  have hΓl_m (u : V) : MeasurableSet (gammaLocal M τl t₂ u) :=
    hle₂ _ (measurableSet_processFiltration_gammaLocal M coins τl t₂ u)
  have hE_m : MeasurableSet goodE :=
    hle₂ _ (measurableSet_processFiltration_goodEventE M hM' coins cfg₀ hvalid P τg τl L ε (k + 1))
  have hZ_m (j : T) : Measurable (fun ω ↦ if L ≤ collisionCount (cfg₂ ω) j then (1 : ℝ) else 0) :=
    measurable_collisionCount_ge hM' hMr.2.2.2 hcr.1 cfg₀ hvalid t₂ L j
  have hA_int (j : T) (u : V) : Integrable (A_term j u) P :=
    integrable_of_mem_unit
      (((hloc_sm j u).mono hle₁).measurable.mul (measurable_const.indicator (hΓl_m u).compl))
      fun ω ↦ mem_unit_mul (mem_unit_indicator _ ω) (mem_unit_indicator _ ω)
  have hB_int (j : T) (u : V) : Integrable (B_term j u) P :=
    integrable_of_mem_unit
      (((hloc_sm j u).mono hle₁).measurable.mul
        ((hZ_m j).mul (measurable_const.indicator (hE_m.inter (hΓl_m u)))))
      fun ω ↦ mem_unit_mul (mem_unit_indicator _ ω)
        (mem_unit_mul (mem_unit_ite _) (mem_unit_indicator _ ω))
  have hS_int (j : T) : Integrable (S_tok j) P :=
    integrable_finsetSum _ fun u _ ↦ (hA_int j u).add (hB_int j u)
  have hterm_int (j : T) : Integrable (fun ω ↦ h_ind j ω * S_tok j ω) P :=
    (hS_int j).bdd_mul ((hh_sm j).mono hle₁).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mem_unit_mul (mem_unit_indicator _ ω)
          (mem_unit_ite _)).1]
        exact (mem_unit_mul (mem_unit_indicator _ ω) (mem_unit_ite _)).2)
  have hloc_sum (j : T) (ω : Ω) : ∑ u : V, loc_ind j u ω = 1 := by
    rw [Finset.sum_eq_single ((cfg₁ ω).loc j)
      (fun v _ hv ↦ Set.indicator_of_notMem (fun (h : (cfg₁ ω).loc j = v) ↦ hv h.symm) _)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact Set.indicator_of_mem (rfl : (cfg₁ ω).loc j = (cfg₁ ω).loc j) _
  have hpt : ∀ ω, yTilde M hM' coins cfg₀ P τg τl L ε (k + 1) ω ≤
      ∑ j : T, h_ind j ω * S_tok j ω := fun ω ↦ by
    rw [yTilde_apply, goodEventPrefix_succ]
    by_cases hmem : ω ∈ pref ∩ goodE
    · rw [Set.indicator_of_mem hmem]
      refine (heightAtLeastCount_hsRun_le_sum (fun s ↦ M s ω) (fun s ↦ hM' s ω)
        (fun s e h ↦ coins s e h ω) hvalid ht₁₂ L).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hsplit : (if L + 1 ≤ (cfg₁ ω).height j then (1 : ℝ) else 0) *
          (if L ≤ collisionCount (cfg₂ ω) j then (1 : ℝ) else 0) =
          h_ind j ω * ∑ u : V, loc_ind j u ω *
            ((if L ≤ collisionCount (cfg₂ ω) j then (1 : ℝ) else 0) *
              goodE.indicator (fun _ ↦ (1 : ℝ)) ω) := by
        rw [← Finset.sum_mul, hloc_sum j ω, one_mul, Set.indicator_of_mem hmem.2, mul_one]
        simp only [h_ind, Set.indicator_of_mem hmem.1, one_mul]
      rw [hsplit]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_)
        (mem_unit_mul (mem_unit_indicator _ ω) (mem_unit_ite _)).1
      by_cases hΓ : ω ∈ gammaLocal M τl t₂ u
      · dsimp only [B_term]
        rw [Set.indicator_of_mem (show ω ∈ goodE ∩ gammaLocal M τl t₂ u from ⟨hmem.2, hΓ⟩),
          Set.indicator_of_mem hmem.2]
        exact le_add_of_nonneg_left
          (mem_unit_mul (mem_unit_indicator _ ω) (mem_unit_indicator _ ω)).1
      · dsimp only [A_term, B_term]
        rw [Set.indicator_of_mem (s := (gammaLocal M τl t₂ u)ᶜ) hΓ, mul_one,
          Set.indicator_of_notMem (s := goodE ∩ gammaLocal M τl t₂ u) (fun h ↦ hΓ h.2),
          mul_zero, mul_zero, add_zero]
        exact mul_le_of_le_one_right (indicator_one_nonneg _ ω)
          (mem_unit_mul (mem_unit_ite _) (mem_unit_indicator _ ω)).2
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (mem_unit_mul (mem_unit_indicator _ ω) (mem_unit_ite _)).1
        (Finset.sum_nonneg fun u _ ↦ add_nonneg
          (mem_unit_mul (mem_unit_indicator _ ω) (mem_unit_indicator _ ω)).1
          (mem_unit_mul (mem_unit_indicator _ ω)
            (mem_unit_mul (mem_unit_ite _) (mem_unit_indicator _ ω))).1)
  let α : ℝ := 1 - ε / (L : ℝ) + 2 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4)
  have hx_pos : 0 < Real.log (Fintype.card V : ℝ) := by linarith [real_twenty_eight_lt_log hn]
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hlog11_le : (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹ ≤
      1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) := by
    rw [one_div]; refine inv_anti₀ (by positivity) ?_
    have hmul := mul_le_mul_of_nonneg_right hL_le (pow_nonneg hx_pos.le 4)
    linarith [show Real.log (Fintype.card V : ℝ) ^ 7 * Real.log (Fintype.card V : ℝ) ^ 4 =
      Real.log (Fintype.card V : ℝ) ^ 11 by ring]
  have hrhs_nn : 0 ≤ 1 - ε / (L : ℝ) + 1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) := by
    have hεL : ε / (L : ℝ) ≤ 1 := (div_le_one hL_pos_r).mpr hε
    have hterm : 0 ≤ 1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) := by positivity
    linarith
  have hS_bound (j : T) : P[S_tok j | processFiltration M coins t₁] ≤ᵐ[P] fun _ ↦ α := by
    have hsum_u := condExp_finsetSum (s := Finset.univ)
      (fun u _ ↦ (hA_int j u).add (hB_int j u)) (processFiltration M coins t₁)
    have hu_ae (u : V) : P[A_term j u + B_term j u | processFiltration M coins t₁] ≤ᵐ[P]
        fun ω ↦ loc_ind j u ω * α := by
      have hadd := condExp_add (hA_int j u) (hB_int j u) (processFiltration M coins t₁)
      have hmul := condExp_mul_known (hloc_sm j u) (hA_int j u)
        ((integrable_const (1 : ℝ)).indicator (hΓl_m u).compl)
      have hAbd := condExp_gammaLocal_compl_le hM hc (by omega : 1 ≤ k + 1) u hn
      simp only [Nat.add_sub_cancel] at hAbd
      have hBbd : P[B_term j u | processFiltration M coins t₁] ≤ᵐ[P]
          fun ω ↦ loc_ind j u ω * (P.real (gammaLocal M τl t₂ u) *
            (1 - ε / (L : ℝ) + 1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4))) := by
        have hraw := condExp_collision_ge_goodEventE_inter_le hM hc hvalid L hL_pos hε hn
          (by omega : 1 ≤ k + 1) j u
        simp only [Nat.add_sub_cancel] at hraw
        refine hraw.mono fun ω hω ↦ hω.trans_eq ?_
        by_cases hloc : (cfg₁ ω).loc j = u <;> simp [loc_ind, cfg₁, t₁, t₂, hloc]
      filter_upwards [hadd, hmul, hAbd, hBbd] with ω hω1 hω2 hω3 hω4
      rw [hω1, Pi.add_apply, hω2]
      have hloc_nn : 0 ≤ loc_ind j u ω := indicator_one_nonneg _ ω
      refine (add_le_add (mul_le_mul_of_nonneg_left hω3 hloc_nn)
        (hω4.trans (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left hrhs_nn measureReal_le_one) hloc_nn))).trans ?_
      rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ hloc_nn
      linarith [hlog11_le, show (2 : ℝ) / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) =
        1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) +
        1 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) by ring]
    filter_upwards [hsum_u, ae_all_iff.mpr hu_ae] with ω hω_su hω_u
    have hS_eq : S_tok j = ∑ u : V, (A_term j u + B_term j u) := by ext ω'; simp [S_tok]
    rw [hS_eq, hω_su, Finset.sum_apply]
    refine (Finset.sum_le_sum fun u _ ↦ hω_u u).trans_eq ?_
    rw [← Finset.sum_mul, hloc_sum j ω, one_mul]
  have hy_int := integrable_yTilde hM' hMr.2.2.2 hcr.1 cfg₀ hvalid (P := P) τg τl L ε (k + 1)
  have hmono := condExp_mono hy_int (integrable_finsetSum _ fun j _ ↦ hterm_int j)
    (Filter.Eventually.of_forall hpt) (m := processFiltration M coins t₁)
  have hsum_j := condExp_finsetSum (s := Finset.univ)
    (fun j _ ↦ hterm_int j) (processFiltration M coins t₁)
  have hj_mul (j : T) := condExp_mul_known (hh_sm j) (hterm_int j) (hS_int j)
  filter_upwards [hmono, hsum_j, ae_all_iff.mpr hj_mul, ae_all_iff.mpr hS_bound] with
      ω hω_m hω_sj hω_mul hω_bd
  refine hω_m.trans ?_
  have hsum_eq : (fun ω' ↦ ∑ j : T, h_ind j ω' * S_tok j ω') =
      ∑ j : T, fun ω' ↦ h_ind j ω' * S_tok j ω' := by ext ω'; simp
  have h1 : P[∑ j : T, fun ω' ↦ h_ind j ω' * S_tok j ω' | processFiltration M coins t₁] ω =
      ∑ j : T, h_ind j ω * P[S_tok j | processFiltration M coins t₁] ω := by
    rw [hω_sj, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω_mul j
  rw [hsum_eq, h1]
  refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hω_bd j)
    (mem_unit_mul (mem_unit_indicator _ ω) (mem_unit_ite _)).1).trans_eq ?_
  rw [← Finset.sum_mul, mul_comm _ α]; congr 1
  by_cases hmem : ω ∈ pref
  · rw [yTilde_of_mem hmem, heightAtLeastCount_cast_eq_sum_ite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [h_ind, cfg₁, t₁, hM']; rw [Set.indicator_of_mem hmem, one_mul]
  · rw [yTilde_of_notMem hmem]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Set.indicator_of_notMem hmem]

/-- Lemma 13 (`Camera-Ready-arXiv-long.tex:1778-1788`, conditional form indexed by `1 ≤ k` with
`k - 1` and `k`). -/
theorem condExp_yTilde_le {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (hL_pos : 1 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    {ε : ℝ} (hε : ε ≤ (L : ℝ)) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    P[yTilde M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        coins cfg₀ P τg τl L ε k |
      processFiltration M coins (milestone τg τl (k - 1))] ≤ᵐ[P]
    fun ω ↦ (1 - ε / (L : ℝ) + 2 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4)) *
      yTilde M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        coins cfg₀ P τg τl L ε (k - 1) ω := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + k' = k' + 1 by omega, show k' + 1 - 1 = k' by omega]
  exact condExp_yTilde_succ_le hM hc hvalid L hL_pos hL_le hε hn k'

/-- Unconditional one-epoch expected drop of `\tilde{Y}^{(e(k))}`. -/
theorem expected_yTilde_succ_le {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (hL_pos : 1 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    {ε : ℝ} (hε : ε ≤ (L : ℝ)) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) (k : ℕ) :
    ∫ ω, yTilde M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        coins cfg₀ P τg τl L ε (k + 1) ω ∂P ≤
      (1 - ε / (L : ℝ) + 2 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4)) *
        ∫ ω, yTilde M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
          coins cfg₀ P τg τl L ε k ω ∂P := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  have hm := integral_mono_ae integrable_condExp
    ((integrable_yTilde hMr.2.2.1 hMr.2.2.2 hcr.1 cfg₀ hvalid (P := P) τg τl L ε k).const_mul _)
    (condExp_yTilde_succ_le hM hc hvalid L hL_pos hL_le hε hn k)
  rw [integral_condExp (processFiltration_le hMr.2.2.2 hcr.1 (milestone τg τl k)),
    integral_const_mul] at hm
  exact hm

/-- Iterated expected drop of `\tilde{Y}^{(e(k))}` over `k` epochs:
`E[\tilde{Y}^{(e(k))}] ≤ (1 - ε/L + 2/(L log^4 n))^k * E[\tilde{Y}^{(e(0))}]`. -/
theorem expected_yTilde_le_pow {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (hL_pos : 1 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    {ε : ℝ} (hε : ε ≤ (L : ℝ)) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) (k : ℕ) :
    ∫ ω, yTilde M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        coins cfg₀ P τg τl L ε k ω ∂P ≤
      (1 - ε / (L : ℝ) + 2 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4)) ^ k *
        ∫ ω, yTilde M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
          coins cfg₀ P τg τl L ε 0 ω ∂P := by
  have hα_nn : 0 ≤ 1 - ε / (L : ℝ) + 2 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) := by
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hεL : ε / (L : ℝ) ≤ 1 := (div_le_one hL_pos_r).mpr hε
    have hx_pos : 0 < Real.log (Fintype.card V : ℝ) := by linarith [real_twenty_eight_lt_log hn]
    have hterm : 0 ≤ 2 / ((L : ℝ) * Real.log (Fintype.card V : ℝ) ^ 4) := by positivity
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    refine (expected_yTilde_succ_le hM hc hvalid L hL_pos hL_le hε hn k).trans ?_
    refine (mul_le_mul_of_nonneg_left ih hα_nn).trans_eq ?_
    rw [pow_succ' _ k, ← mul_assoc]

end ExpectedDrop

end Papers.arxiv_2510_15473
