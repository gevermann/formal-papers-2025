module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Volkov, Magnus Wiktorsson, "First
   to reach $n$ game", arXiv:2506.08782 (v4), https://arxiv.org/abs/2506.08782v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08782.Defs
public import Mathlib.Probability.Distributions.Beta
public import PaperLib.Probability.Exchangeability.BinaryPolya

import Papers.arxiv_2506_08782.ConstantTailBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Pólya's Urn Model for the First-to-Reach-$n$ Game

This module formalizes prefix cylinder decompositions, the canonical Pólya urn path measure, and
Theorem `\ref{thPolya}` from Section 3 of Volkov and Wiktorsson, *First to reach $n$ game*
(`arXiv:2506.08782v4`).

## Main declarations

- `Papers.arxiv_2506_08782.prefixCylinder`: cylinder event fixing the first $k$ round outcomes.
- `Papers.arxiv_2506_08782.polyaUrnMeasure`: Pólya urn measure on `GamePath n` defined as the
  $(2n - 1)$-round prefix pushforward of `ProbabilityTheory.polyaUrnMeasure N₁ N₂`, together with
  its de Finetti Beta–Bernoulli representation `polyaUrnMeasure_eq_bind`, singleton formulas
  `polyaUrnMeasure_real_singleton` and `polyaUrnMeasure_real_singleton_eq_prod_div`, and sequential
  round-by-round transition probabilities `polyaUrnMeasure_cond_player1_round` and
  `polyaUrnMeasure_cond_player2_round`.
- `Papers.arxiv_2506_08782.integral_one_sub_rpow_div_two_sub_rpow_eq_integral_beta`: change of
  variables $\theta = (2 - x)^{-1}$ relating the Pólya integral to the incomplete Beta integral.
- `Papers.arxiv_2506_08782.tendsto_polyaUrnMeasure_real_player1Wins`,
  `Papers.arxiv_2506_08782.tendsto_polyaUrnMeasure_real_player1Wins_nat`: asymptotic win
  probability of Player 1 in the Pólya model as $n \to \infty$ (Theorem `\ref{thPolya}`).
- `Papers.arxiv_2506_08782.player1Wins_iff_netProfit_pos`,
  `Papers.arxiv_2506_08782.tendsto_polyaUrnMeasure_real_netProfit_pos`: equivalence between
  `player1Wins n ω` and `0 < netProfit n ω` for $n \ge 1$, and the resulting convergence of
  $\mathbb{P}(\tilde Z_n > 0)$ in Theorem `\ref{thPolya}`.
- `Papers.arxiv_2506_08782.exists_nondegenerate_polya_witness`: non-vacuity witness at
  $n = 2, N_1 = 2, N_2 = 1$.
- `Papers.arxiv_2506_08782.tendsto_polyaUrnMeasure_floor_real_singleton`,
  `Papers.arxiv_2506_08782.tendsto_polyaUrnMeasure_floor_real_apply`: asymptotic convergence of
  `polyaUrnMeasure ⌊pt⌋ ⌊(1 - p)t⌋ n` to `constRoundMeasure p n` as $t \to \infty$ (Section 2).

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2506_08782

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Interval

/-! ### Shared cylinder prefix and combinatorial helpers -/

section PrefixHelpers

/-- Cylinder event fixing the outcomes of the first `k` rounds to `c : Fin k → Bool`. -/
@[expose] def prefixCylinder (n k : ℕ) (hk : k ≤ 2 * n - 1) (c : Fin k → Bool) :
    Set (GamePath n) :=
  {ω | ∀ i : Fin k, ω ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = c i}

/-- Definitional expansion of `prefixCylinder`. -/
theorem prefixCylinder_def (n k : ℕ) (hk : k ≤ 2 * n - 1) (c : Fin k → Bool) :
    prefixCylinder n k hk c =
      {ω | ∀ i : Fin k, ω ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = c i} := rfl

/-- Intersecting a `k`-round prefix cylinder with round `k` equal to `b` yields the `(k + 1)`-round
cylinder for `Fin.snoc c b`. -/
theorem prefixCylinder_inter_round_eq {n k : ℕ} (hk : k < 2 * n - 1) (c : Fin k → Bool)
    (b : Bool) :
    prefixCylinder n k hk.le c ∩ {ω | ω ⟨k, hk⟩ = b} =
      prefixCylinder n (k + 1) hk (Fin.snoc (α := fun _ ↦ Bool) c b) := by
  ext ω
  simp only [Set.mem_inter_iff, prefixCylinder_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hlast⟩ i
    by_cases hi : i.val = k
    · rw [show i = Fin.last k from Fin.ext hi, Fin.snoc_last]; exact hlast
    · have hi_lt : i.val < k := by omega
      rw [show i = (⟨i.val, hi_lt⟩ : Fin k).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
      exact hc ⟨i.val, hi_lt⟩
  · intro hc'
    exact ⟨fun j ↦ by simpa [Fin.snoc_castSucc] using hc' j.castSucc,
      by simpa [Fin.snoc_last] using hc' (Fin.last k)⟩

private lemma card_filter_snoc_eq {k : ℕ} (c : Fin k → Bool) (b target : Bool) :
    (Finset.univ.filter
        (fun i : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ Bool) c b i = target)).card =
      (Finset.univ.filter (fun i : Fin k ↦ c i = target)).card + if b = target then 1 else 0 := by
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- Re-indexing a prefix filter from `Fin N` to `Fin k` for `k ≤ N`. -/
theorem card_filter_prefixEmb {k N : ℕ} (hk : k ≤ N) (P : Fin N → Bool) (b : Bool) :
    ((Finset.univ.filter (fun i : Fin N ↦ i.val < k)).filter (fun i ↦ P i = b)).card =
      (Finset.univ.filter (fun j : Fin k ↦ P ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = b)).card :=
  Finset.card_bij
    (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt, hj], Fin.ext rfl⟩)

/-- Number of elements of `Fin N` with value strictly less than `m` (`m ≤ N`). -/
theorem card_filter_lt_fin (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ i.val < m)).card = m :=
  Eq.trans (Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩, by simp [j.isLt], Fin.ext rfl⟩))
    (Finset.card_fin m)

/-- Partition of `Fin k` into `true` and `false` entries of `c : Fin k → Bool`. -/
theorem card_true_add_card_false {k : ℕ} (c : Fin k → Bool) :
    (Finset.univ.filter (fun i ↦ c i = true)).card +
      (Finset.univ.filter (fun i ↦ c i = false)).card = k := by
  have hpart :
      (Finset.univ.filter (fun i : Fin k ↦ c i = true)).card +
        (Finset.univ.filter (fun i : Fin k ↦ c i = false)).card =
      (Finset.univ : Finset (Fin k)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; cases c i <;> simp
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
  simpa using hpart

/-- Real factorial recurrence `m! = m * (m - 1)!` for `1 ≤ m`. -/
theorem factorial_eq_mul_sub_one_real {m : ℕ} (hm : 1 ≤ m) :
    (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
  have hnat : Nat.factorial m = m * Nat.factorial (m - 1) := by
    cases hm0 : m with | zero => omega | succ q => rw [Nat.factorial_succ]; simp
  exact_mod_cast hnat

/-- Real factorial identity `(2n)! = 2 n (2n - 1)!` for `1 ≤ n`. -/
theorem factorial_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial (2 * n) : ℝ) = 2 * (n : ℝ) * (Nat.factorial (2 * n - 1) : ℝ) := by
  have h := factorial_eq_mul_sub_one_real (m := 2 * n) (by omega)
  push_cast at h; exact h

private lemma prob_real_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s) (measure_ne_top μ _)).trans_eq
    (by simp [measureReal_def])

private lemma prob_real_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_def, measure_compl hs (measure_ne_top μ s), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, measureReal_def]

end PrefixHelpers

/-! ### Section 3: Pólya's Urn Model -/

section PolyaModel

/-- Pólya urn probability measure on `GamePath n` with initial ball counts $N_1, N_2$, obtained
as the $(2n - 1)$-round prefix pushforward of the canonical infinite-horizon Pólya urn path law
`ProbabilityTheory.polyaUrnMeasure N₁ N₂`. -/
@[expose] noncomputable def polyaUrnMeasure (N₁ N₂ : ℝ) (n : ℕ) : Measure (GamePath n) :=
  (PaperLib.ProbabilityTheory.polyaUrnMeasure N₁ N₂).map
    (fun (x : ℕ → Bool) (i : Fin (2 * n - 1)) ↦ x i.val)

/-- Definitional expansion of `polyaUrnMeasure`. -/
theorem polyaUrnMeasure_def (N₁ N₂ : ℝ) (n : ℕ) :
    polyaUrnMeasure N₁ N₂ n =
      (PaperLib.ProbabilityTheory.polyaUrnMeasure N₁ N₂).map
        (fun (x : ℕ → Bool) (i : Fin (2 * n - 1)) ↦ x i.val) := rfl

private lemma measurable_truncGamePath (n : ℕ) :
    Measurable (fun (x : ℕ → Bool) (i : Fin (2 * n - 1)) ↦ x i.val) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.val

/-- For $N_1, N_2 > 0$, `polyaUrnMeasure N₁ N₂ n` is a probability measure. -/
theorem isProbabilityMeasure_polyaUrnMeasure {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ) :
    IsProbabilityMeasure (polyaUrnMeasure N₁ N₂ n) := by
  have : IsProbabilityMeasure (PaperLib.ProbabilityTheory.polyaUrnMeasure N₁ N₂) :=
    PaperLib.ProbabilityTheory.isProbabilityMeasure_polyaUrnMeasure hN₁ hN₂
  rw [polyaUrnMeasure_def]
  exact ⟨by rw [Measure.map_apply (measurable_truncGamePath n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Under `polyaUrnMeasure N₁ N₂ n` with $N_1, N_2 > 0$, each sample path $\omega$ with $w_1$
Player 1 round wins and $w_2$ Player 2 round wins has probability
$\mathrm{B}(N_1 + w_1, N_2 + w_2) / \mathrm{B}(N_1, N_2)$. -/
theorem polyaUrnMeasure_real_singleton {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ)
    (ω : GamePath n) :
    (polyaUrnMeasure N₁ N₂ n).real {ω} =
      beta (N₁ + ((Finset.univ.filter (fun i ↦ ω i = true)).card : ℝ))
          (N₂ + ((Finset.univ.filter (fun i ↦ ω i = false)).card : ℝ)) /
        beta N₁ N₂ := by
  have hpre :
      (fun (x : ℕ → Bool) (i : Fin (2 * n - 1)) ↦ x i.val) ⁻¹' {ω} =
        {x : ℕ → Bool | ∀ i : Fin (2 * n - 1), x i.val = ω i} := by
    ext x; simp [funext_iff]
  rw [polyaUrnMeasure_def, map_measureReal_apply (measurable_truncGamePath n)
      (measurableSet_singleton ω), hpre,
    PaperLib.ProbabilityTheory.polyaUrnMeasure_real_cylinder_eq_beta_div hN₁ hN₂ ω,
    ← PaperLib.ProbabilityTheory.card_filter_false_eq_sub_trueCount ω,
    PaperLib.ProbabilityTheory.trueCount_def]

/-- Rising-factorial singleton probability formula for `polyaUrnMeasure N₁ N₂ n`
($N_1, N_2 > 0$). -/
theorem polyaUrnMeasure_real_singleton_eq_prod_div {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (n : ℕ) (ω : GamePath n) :
    (polyaUrnMeasure N₁ N₂ n).real {ω} =
      (∏ i ∈ Finset.range (Finset.univ.filter (fun i ↦ ω i = true)).card, (N₁ + (i : ℝ))) *
          (∏ j ∈ Finset.range (Finset.univ.filter (fun i ↦ ω i = false)).card, (N₂ + (j : ℝ))) /
        (∏ r ∈ Finset.range (2 * n - 1), (N₁ + N₂ + (r : ℝ))) := by
  have hpre :
      (fun (x : ℕ → Bool) (i : Fin (2 * n - 1)) ↦ x i.val) ⁻¹' {ω} =
        {x : ℕ → Bool | ∀ i : Fin (2 * n - 1), x i.val = ω i} := by
    ext x; simp [funext_iff]
  rw [polyaUrnMeasure_def, map_measureReal_apply (measurable_truncGamePath n)
      (measurableSet_singleton ω), hpre,
    PaperLib.ProbabilityTheory.polyaUrnMeasure_real_cylinder_eq_prod_div hN₁ hN₂ ω,
    ← PaperLib.ProbabilityTheory.card_filter_false_eq_sub_trueCount ω,
    PaperLib.ProbabilityTheory.trueCount_def]

private lemma measurable_constRoundMeasure_real_singleton (n : ℕ) (ω : GamePath n) :
    Measurable (fun p : ℝ ↦ (constRoundMeasure p n).real {ω}) := by
  have heq :
      (fun p : ℝ ↦ (constRoundMeasure p n).real {ω}) =
        fun p : ℝ ↦
          ∏ i : Fin (2 * n - 1),
            if ω i then (Set.projIcc 0 1 zero_le_one p : ℝ)
            else 1 - (Set.projIcc 0 1 zero_le_one p : ℝ) := by
    funext p
    rw [constRoundMeasure_def, roundMeasure_def, bernoulliProdMeasure_real_singleton]
  rw [heq]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hproj : Measurable (fun p : ℝ ↦ (Set.projIcc 0 1 zero_le_one p : ℝ)) :=
    (continuous_subtype_val.comp continuous_projIcc).measurable
  by_cases h : ω i = true
  · simpa [h] using hproj
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact measurable_const.sub hproj

/-- The map `p ↦ constRoundMeasure p n` is measurable from `ℝ` to `Measure (GamePath n)`. -/
theorem measurable_constRoundMeasure (n : ℕ) :
    Measurable (fun p : ℝ ↦ constRoundMeasure p n) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hsum :
      (fun p : ℝ ↦ constRoundMeasure p n s) =
        fun p : ℝ ↦ ∑ ω ∈ s.toFinset, ENNReal.ofReal ((constRoundMeasure p n).real {ω}) := by
    funext p
    have hs : s = ⋃ ω ∈ s.toFinset, ({ω} : Set (GamePath n)) := by ext ω; simp
    nth_rw 1 [hs]
    rw [measure_biUnion_finset
      (fun ω _ ω' _ hne ↦ Set.disjoint_singleton.mpr hne) (fun ω _ ↦ measurableSet_singleton ω)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hsum]
  exact Finset.measurable_sum s.toFinset fun ω _ ↦
    ENNReal.measurable_ofReal.comp (measurable_constRoundMeasure_real_singleton n ω)

/-- **de Finetti Beta–Bernoulli representation**: for $N_1, N_2 > 0$, `polyaUrnMeasure N₁ N₂ n`
equals the Beta-directed mixture `(betaMeasure N₁ N₂).bind (fun p ↦ constRoundMeasure p n)`. -/
theorem polyaUrnMeasure_eq_bind {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ) :
    polyaUrnMeasure N₁ N₂ n = (betaMeasure N₁ N₂).bind (fun p ↦ constRoundMeasure p n) := by
  have : IsProbabilityMeasure (betaMeasure N₁ N₂) := isProbabilityMeasureBeta hN₁ hN₂
  have : IsProbabilityMeasure (polyaUrnMeasure N₁ N₂ n) :=
    isProbabilityMeasure_polyaUrnMeasure hN₁ hN₂ n
  have hbind : IsProbabilityMeasure ((betaMeasure N₁ N₂).bind (fun p ↦ constRoundMeasure p n)) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (measurable_constRoundMeasure n).aemeasurable]
    simp
  refine Measure.ext_of_singleton fun ω ↦ ?_
  have hrhs :
      (((betaMeasure N₁ N₂).bind (fun p ↦ constRoundMeasure p n)).real {ω}) =
        beta (N₁ + ((Finset.univ.filter (fun i ↦ ω i = true)).card : ℝ))
            (N₂ + ((Finset.univ.filter (fun i ↦ ω i = false)).card : ℝ)) /
          beta N₁ N₂ := by
    rw [measureReal_def, Measure.bind_apply (measurableSet_singleton ω)
      (measurable_constRoundMeasure n).aemeasurable]
    have hlint :
        (∫⁻ p, constRoundMeasure p n {ω} ∂betaMeasure N₁ N₂).toReal =
          ∫ p, (constRoundMeasure p n).real {ω} ∂betaMeasure N₁ N₂ := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
        (measurable_constRoundMeasure_real_singleton n ω).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun p ↦ ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hlint]
    have hae :
        (fun p : ℝ ↦ (constRoundMeasure p n).real {ω}) =ᵐ[betaMeasure N₁ N₂]
          fun p : ℝ ↦
            p ^ ((Finset.univ.filter (fun i ↦ ω i = true)).card : ℝ) *
              (1 - p) ^ ((Finset.univ.filter (fun i ↦ ω i = false)).card : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure N₁ N₂] with p hp
      rw [constRoundMeasure_singleton hp.1.le hp.2.le n ω, Real.rpow_natCast, Real.rpow_natCast]
    rw [integral_congr_ae hae,
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hN₁ hN₂ (by positivity)
        (by positivity)]
  have heq : (polyaUrnMeasure N₁ N₂ n).real {ω} =
      ((betaMeasure N₁ N₂).bind (fun p ↦ constRoundMeasure p n)).real {ω} := by
    rw [polyaUrnMeasure_real_singleton hN₁ hN₂ n ω, hrhs]
  have h1 := ENNReal.ofReal_toReal (measure_ne_top (polyaUrnMeasure N₁ N₂ n) {ω})
  have h2 := ENNReal.ofReal_toReal
    (measure_ne_top ((betaMeasure N₁ N₂).bind (fun p ↦ constRoundMeasure p n)) {ω})
  rw [← h1, ← h2]; exact congrArg ENNReal.ofReal heq

/-- Any event $A \subseteq \Omega_n$ has Pólya probability equal to the $\mathrm{Beta}(N_1, N_2)$
expectation of its constant-$p$ Bernoulli probability. -/
theorem polyaUrnMeasure_real_apply {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ)
    (A : Set (GamePath n)) :
    (polyaUrnMeasure N₁ N₂ n).real A =
      ∫ p, (constRoundMeasure p n).real A ∂betaMeasure N₁ N₂ := by
  have : IsProbabilityMeasure (betaMeasure N₁ N₂) := isProbabilityMeasureBeta hN₁ hN₂
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hmeas_real : Measurable (fun p : ℝ ↦ (constRoundMeasure p n).real A) :=
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe hA).comp (measurable_constRoundMeasure n))
  rw [measureReal_def, polyaUrnMeasure_eq_bind hN₁ hN₂ n,
    Measure.bind_apply hA (measurable_constRoundMeasure n).aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
      hmeas_real.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun p ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma polyaUrnMeasure_real_prefixCylinder {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {n k : ℕ} (hk : k ≤ 2 * n - 1) (c : Fin k → Bool) :
    (polyaUrnMeasure N₁ N₂ n).real (prefixCylinder n k hk c) =
      beta (N₁ + ((Finset.univ.filter (fun i ↦ c i = true)).card : ℝ))
          (N₂ + ((Finset.univ.filter (fun i ↦ c i = false)).card : ℝ)) /
        beta N₁ N₂ := by
  have hpre :
      (fun (x : ℕ → Bool) (i : Fin (2 * n - 1)) ↦ x i.val) ⁻¹' prefixCylinder n k hk c =
        {x : ℕ → Bool | ∀ i : Fin k, x i.val = c i} := by
    ext x; simp [prefixCylinder_def]
  rw [polyaUrnMeasure_def, map_measureReal_apply (measurable_truncGamePath n)
      (Set.to_countable _).measurableSet, hpre,
    PaperLib.ProbabilityTheory.polyaUrnMeasure_real_cylinder_eq_beta_div hN₁ hN₂ c,
    ← PaperLib.ProbabilityTheory.card_filter_false_eq_sub_trueCount c,
    PaperLib.ProbabilityTheory.trueCount_def]

/-- **Sequential Pólya urn transition probability (Player 1)**: given any round-$k$ prefix `c` with
$w_1$ wins for Player 1 and $w_2$ wins for Player 2, the conditional probability that Player 1 wins
round $k + 1$ under `polyaUrnMeasure N₁ N₂ n` equals $(N_1 + w_1) / (N_1 + N_2 + w_1 + w_2)$. -/
theorem polyaUrnMeasure_cond_player1_round {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {n k : ℕ} (hk : k < 2 * n - 1) (c : Fin k → Bool) :
    (polyaUrnMeasure N₁ N₂ n).real
        (prefixCylinder n k hk.le c ∩ {ω | ω ⟨k, hk⟩ = true}) /
      (polyaUrnMeasure N₁ N₂ n).real (prefixCylinder n k hk.le c) =
      (N₁ + ((Finset.univ.filter (fun i ↦ c i = true)).card : ℝ)) /
        (N₁ + N₂ + ((Finset.univ.filter (fun i ↦ c i = true)).card : ℝ) +
          ((Finset.univ.filter (fun i ↦ c i = false)).card : ℝ)) := by
  have hpre1 :
      (fun (x : ℕ → Bool) (i : Fin (2 * n - 1)) ↦ x i.val) ⁻¹'
        (prefixCylinder n k hk.le c ∩ {ω | ω ⟨k, hk⟩ = true}) =
      {x : ℕ → Bool | (∀ i : Fin k, x i.val = c i) ∧ x k = true} := by
    ext x; simp [prefixCylinder_def]
  have hpre0 :
      (fun (x : ℕ → Bool) (i : Fin (2 * n - 1)) ↦ x i.val) ⁻¹' prefixCylinder n k hk.le c =
      {x : ℕ → Bool | ∀ i : Fin k, x i.val = c i} := by
    ext x; simp [prefixCylinder_def]
  rw [polyaUrnMeasure_def,
    map_measureReal_apply (measurable_truncGamePath n) (Set.to_countable _).measurableSet,
    map_measureReal_apply (measurable_truncGamePath n) (Set.to_countable _).measurableSet,
    hpre1, hpre0, PaperLib.ProbabilityTheory.polyaUrnMeasure_predictive_true hN₁ hN₂ c,
    PaperLib.ProbabilityTheory.trueCount_def]
  have hsum :
      ((Finset.univ.filter (fun i ↦ c i = true)).card : ℝ) +
        ((Finset.univ.filter (fun i ↦ c i = false)).card : ℝ) = (k : ℝ) := by
    exact_mod_cast card_true_add_card_false c
  congr 1; linarith

/-- **Sequential Pólya urn transition probability (Player 2)**: given any round-$k$ prefix `c` with
$w_1$ wins for Player 1 and $w_2$ wins for Player 2, the conditional probability that Player 2 wins
round $k + 1$ under `polyaUrnMeasure N₁ N₂ n` equals $(N_2 + w_2) / (N_1 + N_2 + w_1 + w_2)$. -/
theorem polyaUrnMeasure_cond_player2_round {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {n k : ℕ} (hk : k < 2 * n - 1) (c : Fin k → Bool) :
    (polyaUrnMeasure N₁ N₂ n).real
        (prefixCylinder n k hk.le c ∩ {ω | ω ⟨k, hk⟩ = false}) /
      (polyaUrnMeasure N₁ N₂ n).real (prefixCylinder n k hk.le c) =
      (N₂ + ((Finset.univ.filter (fun i ↦ c i = false)).card : ℝ)) /
        (N₁ + N₂ + ((Finset.univ.filter (fun i ↦ c i = true)).card : ℝ) +
          ((Finset.univ.filter (fun i ↦ c i = false)).card : ℝ)) := by
  rw [prefixCylinder_inter_round_eq hk c false,
    polyaUrnMeasure_real_prefixCylinder hN₁ hN₂ hk,
    polyaUrnMeasure_real_prefixCylinder hN₁ hN₂ hk.le c,
    card_filter_snoc_eq c false true, card_filter_snoc_eq c false false]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc]
  set a : ℝ := N₁ + ((Finset.univ.filter (fun i ↦ c i = true)).card : ℝ)
  set b : ℝ := N₂ + ((Finset.univ.filter (fun i ↦ c i = false)).card : ℝ)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  rw [ProbabilityTheory.beta_comm a (b + 1),
    ProbabilityTheory.beta_add_one_left hb.ne' (add_pos hb ha).ne',
    ProbabilityTheory.beta_comm b a, div_div_div_cancel_right₀ (beta_pos hN₁ hN₂).ne',
    mul_div_cancel_right₀ _ (beta_pos ha hb).ne']
  ring

/-- Change-of-variables identity $\theta = (2 - x)^{-1}$ relating the Pólya win integral over
$[0, 1]$ to the upper half $[1/2, 1]$ of the Beta integral. -/
theorem integral_one_sub_rpow_div_two_sub_rpow_eq_integral_beta {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁)
    (hN₂ : 1 ≤ N₂) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂) =
      ∫ θ in (1 / 2 : ℝ)..1, θ ^ (N₁ - 1) * (1 - θ) ^ (N₂ - 1) := by
  let f : ℝ → ℝ := fun θ ↦ θ ^ (N₁ - 1) * (1 - θ) ^ (N₂ - 1)
  let F : ℝ → ℝ := fun θ ↦ ∫ u in (1 / 2 : ℝ)..θ, f u
  let g : ℝ → ℝ := fun x ↦ 1 / (2 - x)
  have hf_cont : Continuous f :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))
  have hcomp_deriv :
      ∀ x ∈ ([[(0 : ℝ), 1]] : Set ℝ),
        HasDerivAt (F ∘ g) ((1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h2x_pos : 0 < 2 - x := by linarith [hx.2]
    have hg : HasDerivAt g (1 / (2 - x) ^ 2) x := by
      convert ((hasDerivAt_id x).const_sub (2 : ℝ)).inv h2x_pos.ne' using 1
      · ext t; simp [g]
      · dsimp; field_simp
    have hF : HasDerivAt F (f (g x)) (g x) :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable _ _)
        hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
    convert hF.comp x hg using 1
    dsimp only [f, g]
    have h1g : 1 - 1 / (2 - x) = (1 - x) / (2 - x) := by field_simp; ring
    rw [h1g, one_div, Real.inv_rpow h2x_pos.le, Real.div_rpow (by linarith [hx.2]) h2x_pos.le]
    have hpow : (2 - x) ^ (N₁ - 1) * (2 - x) ^ (N₂ - 1) * (2 - x) ^ 2 = (2 - x) ^ (N₁ + N₂) := by
      rw [show (2 - x) ^ (2 : ℕ) = (2 - x) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_add h2x_pos, ← Real.rpow_add h2x_pos]; congr 1; ring
    rw [← hpow]
    field_simp [(Real.rpow_pos_of_pos h2x_pos _).ne', h2x_pos.ne']
  have hint_lhs :
      IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂)) volume 0 1 :=
    (ContinuousOn.div
      ((ContinuousOn.sub continuousOn_const continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr (by linarith))
      ((ContinuousOn.sub continuousOn_const continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr (by linarith))
      fun x hx ↦ (Real.rpow_pos_of_pos (by dsimp; linarith [hx.2]) _).ne').intervalIntegrable_of_Icc
        zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint_lhs]
  simp only [Function.comp_apply, F, f, g]
  norm_num

private lemma constRoundMeasure_real_player1Wins_eq_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (constRoundMeasure p n).real {ω | player1Wins n ω} =
      ∑ k ∈ Finset.range n, (Nat.choose (n + k - 1) k : ℝ) * p ^ n * (1 - p) ^ k := by
  have hunion :
      {ω : GamePath n | player1Wins n ω} =
        ⋃ k ∈ Finset.range n, {ω : GamePath n | player1Wins n ω ∧ opponentWins n ω = k} := by
    ext ω; simp [opponentWins_lt hn ω]
  rw [hunion, measureReal_biUnion_finset
    (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2; exact hne (h1.2.symm.trans h2.2))
    (fun _ _ ↦ (Set.to_countable _).measurableSet)]
  exact Finset.sum_congr rfl fun k hk ↦
    constRoundMeasure_real_player1Wins_and_opponentWins hp0 hp1 hn (Finset.mem_range.mp hk)

private lemma constRoundMeasure_real_player2Wins_eq_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (constRoundMeasure p n).real {ω | player2Wins n ω} =
      ∑ k ∈ Finset.range n, (Nat.choose (n + k - 1) k : ℝ) * (1 - p) ^ n * p ^ k := by
  have hunion :
      {ω : GamePath n | player2Wins n ω} =
        ⋃ k ∈ Finset.range n, {ω : GamePath n | player2Wins n ω ∧ opponentWins n ω = k} := by
    ext ω; simp [opponentWins_lt hn ω]
  rw [hunion, measureReal_biUnion_finset
    (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2; exact hne (h1.2.symm.trans h2.2))
    (fun _ _ ↦ (Set.to_countable _).measurableSet)]
  exact Finset.sum_congr rfl fun k hk ↦
    constRoundMeasure_real_player2Wins_and_opponentWins hp0 hp1 hn (Finset.mem_range.mp hk)

private lemma tendsto_constRoundMeasure_real_player1Wins_of_gt_half {p : ℝ} (hp0 : 1 / 2 < p)
    (hp1 : p < 1) :
    Tendsto (fun n ↦ (constRoundMeasure p n).real {ω | player1Wins n ω}) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n : ℕ ↦ (4 * p * (1 - p)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith) (by nlinarith)
  have hsub :
      ∀ᶠ n : ℕ in atTop,
        1 - (4 * p * (1 - p)) ^ n ≤ (constRoundMeasure p n).real {ω | player1Wins n ω} ∧
          (constRoundMeasure p n).real {ω | player1Wins n ω} ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ⟨?_, prob_real_le_one _ _⟩
    have hcomp :
        {ω : GamePath n | player2Wins n ω} = {ω : GamePath n | player1Wins n ω}ᶜ := by
      ext ω; simp [player2Wins_iff_not_player1Wins hn ω]
    have hp2 :
        (constRoundMeasure p n).real {ω | player2Wins n ω} =
          1 - (constRoundMeasure p n).real {ω | player1Wins n ω} := by
      rw [hcomp, prob_real_compl _ (Set.to_countable _).measurableSet]
    linarith [player2Wins_real_le hp0.le hp1.le hn]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hzero)
    tendsto_const_nhds (hsub.mono fun _ h ↦ h.1) (hsub.mono fun _ h ↦ h.2)

private lemma tendsto_constRoundMeasure_real_player1Wins_of_lt_half {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1 / 2) :
    Tendsto (fun n ↦ (constRoundMeasure p n).real {ω | player1Wins n ω}) atTop (𝓝 0) := by
  have hzero : Tendsto (fun n : ℕ ↦ (4 * (1 - p) * (1 - (1 - p))) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith) (by nlinarith)
  have hsub :
      ∀ᶠ n : ℕ in atTop,
        0 ≤ (constRoundMeasure p n).real {ω | player1Wins n ω} ∧
          (constRoundMeasure p n).real {ω | player1Wins n ω} ≤
            (4 * (1 - p) * (1 - (1 - p))) ^ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ⟨measureReal_nonneg, ?_⟩
    have heq : (constRoundMeasure p n).real {ω | player1Wins n ω} =
        (constRoundMeasure (1 - p) n).real {ω | player2Wins n ω} := by
      rw [constRoundMeasure_real_player1Wins_eq_sum hp0.le (by linarith) hn,
        constRoundMeasure_real_player2Wins_eq_sum (by linarith) (by linarith) hn]
      simp [sub_sub_cancel]
    rw [heq]
    exact player2Wins_real_le (by linarith) (by linarith) hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (hsub.mono fun _ h ↦ h.1) (hsub.mono fun _ h ↦ h.2)

/-- In the Pólya urn model with initial ball counts $N_1, N_2 \ge 1$,
the probability that Player 1 wins the first-to-reach-$n$ game converges as $n \to \infty$ to
$\frac{\Gamma(N_1 + N_2)}{\Gamma(N_1)\Gamma(N_2)} \int_0^1 \frac{(1 - x)^{N_2 - 1}}
{(2 - x)^{N_1 + N_2}} \, dx$. -/
theorem tendsto_polyaUrnMeasure_real_player1Wins {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    Tendsto (fun n ↦ (polyaUrnMeasure N₁ N₂ n).real {ω | player1Wins n ω}) atTop
      (𝓝 ((Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂)) *
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂))) := by
  classical
  have hN₁_pos : 0 < N₁ := by linarith
  have hN₂_pos : 0 < N₂ := by linarith
  have : IsProbabilityMeasure (betaMeasure N₁ N₂) := isProbabilityMeasureBeta hN₁_pos hN₂_pos
  have heq_int :
      (fun n ↦ (polyaUrnMeasure N₁ N₂ n).real {ω | player1Wins n ω}) =
        fun n ↦ ∫ p, (constRoundMeasure p n).real {ω | player1Wins n ω} ∂betaMeasure N₁ N₂ := by
    funext n; exact polyaUrnMeasure_real_apply hN₁_pos hN₂_pos n {ω | player1Wins n ω}
  rw [heq_int]
  let limFun : ℝ → ℝ := (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hmeas_n :
      ∀ n : ℕ, AEStronglyMeasurable
        (fun p : ℝ ↦ (constRoundMeasure p n).real {ω | player1Wins n ω})
        (betaMeasure N₁ N₂) := fun n ↦
    (ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe (Set.to_countable _).measurableSet).comp
        (measurable_constRoundMeasure n))).aestronglyMeasurable
  have hbound :
      ∀ n : ℕ, ∀ᵐ p ∂betaMeasure N₁ N₂,
        ‖(constRoundMeasure p n).real {ω | player1Wins n ω}‖ ≤ (1 : ℝ) := fun n ↦
    ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact prob_real_le_one _ _
  have hae_ne_half : ∀ᵐ p ∂betaMeasure N₁ N₂, p ≠ (1 / 2 : ℝ) := by
    have hmeas_pdf : Measurable (betaPDF N₁ N₂) :=
      ENNReal.measurable_ofReal.comp (measurable_betaPDFReal N₁ N₂)
    rw [betaMeasure, ae_withDensity_iff hmeas_pdf]
    filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with p hp _; exact hp
  have hae_lim :
      ∀ᵐ p ∂betaMeasure N₁ N₂,
        Tendsto (fun n ↦ (constRoundMeasure p n).real {ω | player1Wins n ω}) atTop
          (𝓝 (limFun p)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure N₁ N₂, hae_ne_half] with p hp hne
    dsimp only [limFun]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [indicator_of_notMem (fun (hm : (1 / 2 : ℝ) < p ∧ p < 1) ↦ lt_asymm hlt hm.1)]
      exact tendsto_constRoundMeasure_real_player1Wins_of_lt_half hp.1 hlt
    · rw [indicator_of_mem (⟨hgt, hp.2⟩ : (1 / 2 : ℝ) < p ∧ p < 1)]
      exact tendsto_constRoundMeasure_real_player1Wins_of_gt_half hgt hp.2
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas_n
    (integrable_const 1) hbound hae_lim
  have hlim_val :
      ∫ p, limFun p ∂betaMeasure N₁ N₂ =
        (Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂)) *
          ∫ x in (0 : ℝ)..1, (1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂) := by
    rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hN₁_pos hN₂_pos]
    simp only [smul_eq_mul, limFun]
    rw [← integral_indicator measurableSet_Ioo]
    have hind_eq :
        (fun x : ℝ ↦
          (Ioo (0 : ℝ) 1).indicator
            (fun y ↦ y ^ (N₁ - 1) * (1 - y) ^ (N₂ - 1) *
              (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y) x) =
        (Ioo (1 / 2 : ℝ) 1).indicator (fun y ↦ y ^ (N₁ - 1) * (1 - y) ^ (N₂ - 1)) := by
      funext x
      by_cases hx1 : x ∈ Ioo (1 / 2 : ℝ) 1
      · have hx0 : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx1.1], hx1.2⟩
        rw [indicator_of_mem hx0, indicator_of_mem hx1, indicator_of_mem hx1, mul_one]
      · by_cases hx0 : x ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hx0, indicator_of_notMem hx1, indicator_of_notMem hx1, mul_zero]
        · rw [indicator_of_notMem hx0, indicator_of_notMem hx1]
    rw [hind_eq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      ← integral_one_sub_rpow_div_two_sub_rpow_eq_integral_beta hN₁ hN₂, beta, one_div_div]
  rwa [hlim_val] at hdct

/-- Natural-number parameter specialization of `tendsto_polyaUrnMeasure_real_player1Wins`. -/
theorem tendsto_polyaUrnMeasure_real_player1Wins_nat {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    Tendsto (fun n ↦ (polyaUrnMeasure N₁ N₂ n).real {ω | player1Wins n ω}) atTop
      (𝓝 ((Real.Gamma ((N₁ : ℝ) + N₂) / (Real.Gamma N₁ * Real.Gamma N₂)) *
        ∫ x in (0 : ℝ)..1, (1 - x) ^ ((N₂ : ℝ) - 1) / (2 - x) ^ ((N₁ : ℝ) + N₂))) :=
  tendsto_polyaUrnMeasure_real_player1Wins (by exact_mod_cast hN₁) (by exact_mod_cast hN₂)

/-- For $n \ge 1$, Player 1 wins the first-to-reach-$n$ game if and only if Player 1's net
profit $\tilde Z_n$ is strictly positive. -/
theorem player1Wins_iff_netProfit_pos {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    player1Wins n ω ↔ 0 < netProfit n ω := by
  have hlt := opponentWins_lt hn ω
  rw [netProfit_def]
  split_ifs with h
  · exact ⟨fun _ ↦ by omega, fun _ ↦ h⟩
  · exact ⟨fun h1 ↦ absurd h1 h, fun hpos ↦ absurd hpos (by omega)⟩

/-- Asymptotic positivity of net profit $\tilde Z_n$: in the Pólya urn model with initial ball
counts $N_1, N_2 \ge 1$, $\mathbb{P}(\tilde Z_n > 0)$ converges as $n \to \infty$ to
$\frac{\Gamma(N_1 + N_2)}{\Gamma(N_1)\Gamma(N_2)} \int_0^1 \frac{(1 - x)^{N_2 - 1}}
{(2 - x)^{N_1 + N_2}} \, dx$. -/
theorem tendsto_polyaUrnMeasure_real_netProfit_pos {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    Tendsto (fun n ↦ (polyaUrnMeasure N₁ N₂ n).real {ω | 0 < netProfit n ω}) atTop
      (𝓝 ((Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂)) *
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂))) := by
  refine (tendsto_polyaUrnMeasure_real_player1Wins hN₁ hN₂).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [show {ω : GamePath n | player1Wins n ω} = {ω : GamePath n | 0 < netProfit n ω} from
    Set.ext fun ω ↦ player1Wins_iff_netProfit_pos hn ω]

/-- Non-vacuity witness for the Pólya urn model at $n = 2, N_1 = 2, N_2 = 1$, where
`polyaUrnMeasure 2 1 2` is a genuine probability measure with exact Player 1 win probability
$7 / 10 \in (0, 1)$. -/
theorem exists_nondegenerate_polya_witness :
    ∃ (n : ℕ) (N₁ N₂ : ℝ),
      2 ≤ n ∧ 1 ≤ N₁ ∧ 1 ≤ N₂ ∧
        IsProbabilityMeasure (polyaUrnMeasure N₁ N₂ n) ∧
        (polyaUrnMeasure N₁ N₂ n).real {ω | player1Wins n ω} = 7 / 10 ∧
        0 < (polyaUrnMeasure N₁ N₂ n).real {ω | player1Wins n ω} ∧
        (polyaUrnMeasure N₁ N₂ n).real {ω | player1Wins n ω} < 1 := by
  have hprob : (polyaUrnMeasure 2 1 2).real {ω | player1Wins 2 ω} = 7 / 10 := by
    have : IsProbabilityMeasure (betaMeasure 2 1) :=
      isProbabilityMeasureBeta (by norm_num) (by norm_num)
    rw [polyaUrnMeasure_real_apply (by norm_num) (by norm_num) 2]
    have hae :
        (fun p : ℝ ↦ (constRoundMeasure p 2).real {ω | player1Wins 2 ω}) =ᵐ[betaMeasure 2 1]
          fun p : ℝ ↦ 3 * p ^ (2 : ℕ) - 2 * p ^ (3 : ℕ) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 2 1] with p hp
      rw [constRoundMeasure_real_player1Wins_eq_sum hp.1.le hp.2.le (by omega),
        Finset.sum_range_succ, Finset.sum_range_one]
      norm_num; ring
    have hint_pow : ∀ k : ℕ, Integrable (fun p : ℝ ↦ p ^ k) (betaMeasure 2 1) := fun k ↦ by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (continuous_pow k).aestronglyMeasurable ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 2 1] with p hp
      rw [Real.norm_of_nonneg (pow_nonneg hp.1.le k)]
      exact pow_le_one₀ hp.1.le hp.2.le
    rw [integral_congr_ae hae, integral_sub ((hint_pow 2).const_mul 3) ((hint_pow 3).const_mul 2),
      integral_const_mul, integral_const_mul,
      TauCeti.Probability.integral_pow_betaMeasure (by norm_num) (by norm_num) 2,
      TauCeti.Probability.integral_pow_betaMeasure (by norm_num) (by norm_num) 3]
    have hg5 : Real.Gamma 5 = 24 := by
      rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hg6 : Real.Gamma 6 = 120 := by
      rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    norm_num [hg5, hg6]
  exact ⟨2, 2, 1, le_rfl, by norm_num, le_rfl,
    isProbabilityMeasure_polyaUrnMeasure (by norm_num) (by norm_num) 2,
    hprob, by linarith, by linarith⟩

/-! ### Asymptotic urn limit as initial ball counts tend to infinity (Section 2) -/

private lemma tendsto_floor_mul_div_self (c : ℝ) :
    Tendsto (fun t : ℝ ↦ (⌊c * t⌋ : ℝ) / t) atTop (𝓝 c) := by
  have hlow : Tendsto (fun t : ℝ ↦ c - t⁻¹) atTop (𝓝 c) := by
    have h := (tendsto_const_nhds (x := c)).sub
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0))
    simpa only [sub_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    refine (le_div_iff₀ ht).mpr ?_
    have hlt : c * t < (⌊c * t⌋ : ℝ) + 1 := Int.lt_floor_add_one (c * t)
    rw [sub_mul, inv_mul_cancel₀ ht.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (div_le_iff₀ ht).mpr (Int.floor_le (c * t))

private lemma eventually_pos_floor_polya_params {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ t : ℝ in atTop, 0 < t ∧ 0 < (⌊p * t⌋ : ℝ) ∧ 0 < (⌊(1 - p) * t⌋ : ℝ) := by
  filter_upwards [eventually_ge_atTop (max (1 / p) (1 / (1 - p)))] with t ht
  have ht_pos : 0 < t :=
    lt_of_lt_of_le (lt_of_lt_of_le (one_div_pos.mpr hp0) (le_max_left _ _)) ht
  have hp_ge : 1 ≤ p * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hp0).mp (le_trans (le_max_left _ _) ht)
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hq_ge : 1 ≤ (1 - p) * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hq_pos).mp (le_trans (le_max_right _ _) ht)
  have hfl₁ : (1 : ℤ) ≤ ⌊p * t⌋ := Int.le_floor.mpr (by exact_mod_cast hp_ge)
  have hfl₂ : (1 : ℤ) ≤ ⌊(1 - p) * t⌋ := Int.le_floor.mpr (by exact_mod_cast hq_ge)
  exact ⟨ht_pos, by exact_mod_cast (by omega : (0 : ℤ) < ⌊p * t⌋),
    by exact_mod_cast (by omega : (0 : ℤ) < ⌊(1 - p) * t⌋)⟩

/-- Asymptotic urn limit on singletons: for $p \in (0, 1)$, $n \ge 1$, and any sample path
$\omega \in \Omega_n$, as $t \to \infty$, the Pólya urn path probability with initial ball counts
$N_1 = \lfloor p t \rfloor$ and $N_2 = \lfloor (1 - p) t \rfloor$ converges to the constant-$p$
Bernoulli path probability `(constRoundMeasure p n).real {ω}`. -/
theorem tendsto_polyaUrnMeasure_floor_real_singleton {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    Tendsto
      (fun t : ℝ ↦ (polyaUrnMeasure (⌊p * t⌋ : ℝ) (⌊(1 - p) * t⌋ : ℝ) n).real {ω})
      atTop (𝓝 ((constRoundMeasure p n).real {ω})) := by
  let w₁ : ℕ := (Finset.univ.filter (fun i : Fin (2 * n - 1) ↦ ω i = true)).card
  let w₂ : ℕ := (Finset.univ.filter (fun i : Fin (2 * n - 1) ↦ ω i = false)).card
  have hw_sum : w₁ + w₂ = 2 * n - 1 := card_true_add_card_false ω
  have h2n_pos : 0 < 2 * n - 1 := by omega
  let q : ℝ → ℝ := fun t ↦
    ((∏ i ∈ Finset.range w₁, ((⌊p * t⌋ : ℝ) + (i : ℝ)) / t) *
        (∏ j ∈ Finset.range w₂, ((⌊(1 - p) * t⌋ : ℝ) + (j : ℝ)) / t)) /
      (∏ r ∈ Finset.range (2 * n - 1),
        ((⌊p * t⌋ : ℝ) + (⌊(1 - p) * t⌋ : ℝ) + (r : ℝ)) / t)
  have h_ev :
      ∀ᶠ t : ℝ in atTop,
        (polyaUrnMeasure (⌊p * t⌋ : ℝ) (⌊(1 - p) * t⌋ : ℝ) n).real {ω} = q t := by
    filter_upwards [eventually_pos_floor_polya_params hp0 hp1] with t ⟨ht_pos, hN₁, hN₂⟩
    rw [polyaUrnMeasure_real_singleton_eq_prod_div hN₁ hN₂ n ω]
    have hp1_prod :
        (∏ i ∈ Finset.range w₁, ((⌊p * t⌋ : ℝ) + (i : ℝ)) / t) =
          (∏ i ∈ Finset.range w₁, ((⌊p * t⌋ : ℝ) + (i : ℝ))) / t ^ w₁ := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    have hp2_prod :
        (∏ j ∈ Finset.range w₂, ((⌊(1 - p) * t⌋ : ℝ) + (j : ℝ)) / t) =
          (∏ j ∈ Finset.range w₂, ((⌊(1 - p) * t⌋ : ℝ) + (j : ℝ))) / t ^ w₂ := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    have hden_prod :
        (∏ r ∈ Finset.range (2 * n - 1),
            ((⌊p * t⌋ : ℝ) + (⌊(1 - p) * t⌋ : ℝ) + (r : ℝ)) / t) =
          (∏ r ∈ Finset.range (2 * n - 1),
            ((⌊p * t⌋ : ℝ) + (⌊(1 - p) * t⌋ : ℝ) + (r : ℝ))) / t ^ (2 * n - 1) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    dsimp only [q]
    rw [hp1_prod, hp2_prod, hden_prod, div_mul_div_comm, ← pow_add, hw_sum,
      div_div_div_cancel_right₀ (pow_ne_zero (2 * n - 1) ht_pos.ne')]
  have hconst_div : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ (k : ℝ) / t) atTop (𝓝 0) := fun k ↦ by
    have h := (tendsto_const_nhds (x := (k : ℝ))).mul
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0))
    simpa only [mul_zero, ← div_eq_mul_inv] using h
  have hlim1 :
      Tendsto (fun t : ℝ ↦ ∏ i ∈ Finset.range w₁, ((⌊p * t⌋ : ℝ) + (i : ℝ)) / t)
        atTop (𝓝 (p ^ w₁)) := by
    have hprod :
        Tendsto (fun t : ℝ ↦ ∏ i ∈ Finset.range w₁, ((⌊p * t⌋ : ℝ) + (i : ℝ)) / t)
          atTop (𝓝 (∏ _i ∈ Finset.range w₁, p)) := by
      refine tendsto_finsetProd (Finset.range w₁) fun i _ ↦ ?_
      simp_rw [add_div]
      simpa only [add_zero] using (tendsto_floor_mul_div_self p).add (hconst_div i)
    simpa only [Finset.prod_const, Finset.card_range] using hprod
  have hlim2 :
      Tendsto (fun t : ℝ ↦ ∏ j ∈ Finset.range w₂, ((⌊(1 - p) * t⌋ : ℝ) + (j : ℝ)) / t)
        atTop (𝓝 ((1 - p) ^ w₂)) := by
    have hprod :
        Tendsto (fun t : ℝ ↦ ∏ j ∈ Finset.range w₂, ((⌊(1 - p) * t⌋ : ℝ) + (j : ℝ)) / t)
          atTop (𝓝 (∏ _j ∈ Finset.range w₂, (1 - p))) := by
      refine tendsto_finsetProd (Finset.range w₂) fun j _ ↦ ?_
      simp_rw [add_div]
      simpa only [add_zero] using (tendsto_floor_mul_div_self (1 - p)).add (hconst_div j)
    simpa only [Finset.prod_const, Finset.card_range] using hprod
  have hlim_den :
      Tendsto
        (fun t : ℝ ↦
          ∏ r ∈ Finset.range (2 * n - 1),
            ((⌊p * t⌋ : ℝ) + (⌊(1 - p) * t⌋ : ℝ) + (r : ℝ)) / t)
        atTop (𝓝 (1 : ℝ)) := by
    have hprod :
        Tendsto
          (fun t : ℝ ↦
            ∏ r ∈ Finset.range (2 * n - 1),
              ((⌊p * t⌋ : ℝ) + (⌊(1 - p) * t⌋ : ℝ) + (r : ℝ)) / t)
          atTop (𝓝 (∏ _r ∈ Finset.range (2 * n - 1), (1 : ℝ))) := by
      refine tendsto_finsetProd (Finset.range (2 * n - 1)) fun r _ ↦ ?_
      simp_rw [add_div]
      have hsum :
          Tendsto
            (fun t : ℝ ↦ (⌊p * t⌋ : ℝ) / t + (⌊(1 - p) * t⌋ : ℝ) / t + (r : ℝ) / t)
            atTop (𝓝 (p + (1 - p) + 0)) :=
        ((tendsto_floor_mul_div_self p).add (tendsto_floor_mul_div_self (1 - p))).add
          (hconst_div r)
      have h1 : p + (1 - p) + 0 = (1 : ℝ) := by ring
      rwa [h1] at hsum
    simpa only [Finset.prod_const, Finset.card_range, one_pow, h2n_pos.ne'] using hprod
  have hlim_q : Tendsto q atTop (𝓝 ((constRoundMeasure p n).real {ω})) := by
    rw [constRoundMeasure_singleton hp0.le hp1.le n ω, ← div_one (p ^ w₁ * (1 - p) ^ w₂)]
    exact (hlim1.mul hlim2).div hlim_den one_ne_zero
  exact hlim_q.congr' (h_ev.mono fun _ h ↦ h.symm)

/-- Asymptotic urn limit on events: for $p \in (0, 1)$, $n \ge 1$, and any event
$A \subseteq \Omega_n$, as $t \to \infty$,
`(polyaUrnMeasure (⌊p * t⌋ : ℝ) (⌊(1 - p) * t⌋ : ℝ) n).real A` converges to
`(constRoundMeasure p n).real A`. -/
theorem tendsto_polyaUrnMeasure_floor_real_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n) (A : Set (GamePath n)) :
    Tendsto
      (fun t : ℝ ↦ (polyaUrnMeasure (⌊p * t⌋ : ℝ) (⌊(1 - p) * t⌋ : ℝ) n).real A)
      atTop (𝓝 ((constRoundMeasure p n).real A)) := by
  classical
  have hA_eq : A = ⋃ ω ∈ A.toFinset, ({ω} : Set (GamePath n)) := by ext ω; simp
  have hdisj :
      Set.PairwiseDisjoint (↑A.toFinset : Set (GamePath n)) (fun ω : GamePath n ↦ ({ω} : Set _)) :=
    fun ω _ ω' _ hne ↦ Set.disjoint_singleton.mpr hne
  have hmeas : ∀ ω ∈ A.toFinset, MeasurableSet ({ω} : Set (GamePath n)) :=
    fun ω _ ↦ measurableSet_singleton ω
  have hmeas_sum : ∀ (μ : Measure (GamePath n)) [IsProbabilityMeasure μ],
      μ.real A = ∑ ω ∈ A.toFinset, μ.real {ω} := by
    intro μ _
    conv_lhs => rw [hA_eq]
    exact measureReal_biUnion_finset hdisj hmeas
  have hsum_lim :
      Tendsto
        (fun t : ℝ ↦
          ∑ ω ∈ A.toFinset, (polyaUrnMeasure (⌊p * t⌋ : ℝ) (⌊(1 - p) * t⌋ : ℝ) n).real {ω})
        atTop (𝓝 ((constRoundMeasure p n).real A)) := by
    rw [hmeas_sum (constRoundMeasure p n)]
    exact tendsto_finsetSum A.toFinset fun ω _ ↦
      tendsto_polyaUrnMeasure_floor_real_singleton hp0 hp1 hn ω
  have h_ev :
      ∀ᶠ t : ℝ in atTop,
        (∑ ω ∈ A.toFinset, (polyaUrnMeasure (⌊p * t⌋ : ℝ) (⌊(1 - p) * t⌋ : ℝ) n).real {ω}) =
          (polyaUrnMeasure (⌊p * t⌋ : ℝ) (⌊(1 - p) * t⌋ : ℝ) n).real A := by
    filter_upwards [eventually_pos_floor_polya_params hp0 hp1] with t ⟨_, hN₁, hN₂⟩
    have : IsProbabilityMeasure (polyaUrnMeasure (⌊p * t⌋ : ℝ) (⌊(1 - p) * t⌋ : ℝ) n) :=
      isProbabilityMeasure_polyaUrnMeasure hN₁ hN₂ n
    exact (hmeas_sum (polyaUrnMeasure (⌊p * t⌋ : ℝ) (⌊(1 - p) * t⌋ : ℝ) n)).symm
  exact hsum_lim.congr' h_ev

end PolyaModel

end Papers.arxiv_2506_08782
