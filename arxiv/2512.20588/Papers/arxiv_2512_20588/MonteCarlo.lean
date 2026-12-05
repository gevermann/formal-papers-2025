module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demerson N. Gonçalves, Tharso D. Fernandes,
   Andrias M. M. Cordeiro, Pedro H. G. Lugao, João T. Dias, "Certified Lower Bounds and
   Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods", arXiv:2512.20588,
   https://arxiv.org/abs/2512.20588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2512_20588.LowerBound
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Monte Carlo Axis Selection with Statistical Guarantees

Formalization of Section 4 (`thm:mc-lower-bound`, `thm:quantile-coverage`, Remark 1,
`cor:sample-size`, `main.tex:221-283`) and Section 5 (`main.tex:333-399`) of
*Certified Lower Bounds and Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods*
(`arXiv:2512.20588`).

Uniform without-replacement sampling of a `t`-element subset `T ⊆ Fin d` is modeled by the
canonical Mathlib uniform measure `uniformOn ((Finset.univ : Finset (Fin d)).powersetCard t)`.
The exact hypergeometric coverage probability connects directly to
`TauCeti.Probability.hypergeometricMeasure` via
`Finset.map_card_inter_uniformOn_powersetCard` and
`ProbabilityTheory.HasLaw.card_inter_hypergeometricMeasure`.

## Main definitions

* `Papers.arxiv_2512_20588.mcEstimator`: Monte Carlo estimator `R̂_min(T) = max_{i ∈ T} r_i`.
* `Papers.arxiv_2512_20588.uniformSubsetLaw`: uniform law on `t`-element subsets of `Fin d`.
* `Papers.arxiv_2512_20588.survivalFunction`: axis-accuracy tail fraction `S(η)`.
* `Papers.arxiv_2512_20588.conservativeSampleSize`: sample size `⌈(1 / p) log(1 / δ)⌉`.

## Main results

* `Papers.arxiv_2512_20588.mc_lower_bound_property`: Theorem 2 (`thm:mc-lower-bound`),
  deterministic lower bound `R̂_min(T) ≤ R_min ≤ R*`, monotonicity of `𝔼[R̂_min(T)]` in `t`,
  and exact convergence at `t = d`.
* `Papers.arxiv_2512_20588.quantile_coverage` and
  `Papers.arxiv_2512_20588.quantile_coverage_of_hasLaw`: Theorem 3 (`thm:quantile-coverage`),
  exact hypergeometric formula and Bernoulli lower bound `1 - (1 - p)^t`.
* `Papers.arxiv_2512_20588.bernoulli_exists_success_prob`: Remark 1 (`main.tex:269-271`).
* `Papers.arxiv_2512_20588.sample_size_quantile_coverage` and
  `Papers.arxiv_2512_20588.sample_size_quantile_coverage_of_hasLaw`: Corollary 1
  (`cor:sample-size`).
* `Papers.arxiv_2512_20588.conservative_sample_size_guarantee` and concrete parameter checks
  for `(p, δ) ∈ {(0.25, 0.05), (0.15, 0.05), (0.05, 0.05)}` (`main.tex:358, 472`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Papers.arxiv_2512_20588

section EstimatorAndLaw

/-- Monte Carlo estimator `R̂_min(T) = max_{i ∈ T} r_i` evaluated on a subset `T ⊆ Fin d`
(`main.tex:229-231`), defaulting to `0` on the empty set. -/
noncomputable def mcEstimator {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (T : Finset (Fin d)) : ℝ :=
  if hT : T.Nonempty then T.sup' hT (axisOptimalAccuracy Φ D) else 0

/-- On the empty subset, `mcEstimator` is `0`. -/
@[simp]
theorem mcEstimator_empty {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    mcEstimator Φ D ∅ = 0 := by
  simp [mcEstimator]

/-- On any nonempty subset `T`, `mcEstimator` is `T.sup' hT (axisOptimalAccuracy Φ D)`. -/
theorem mcEstimator_of_nonempty {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ)
    {T : Finset (Fin d)} (hT : T.Nonempty) :
    mcEstimator Φ D T = T.sup' hT (axisOptimalAccuracy Φ D) := by
  simp [mcEstimator, hT]

/-- On the full axis set `Finset.univ` with `d > 0`, `mcEstimator` recovers `R_min`. -/
theorem mcEstimator_univ {X : Type*} {N d : ℕ} (hd : 0 < d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    mcEstimator Φ D Finset.univ = minAccuracy Φ D := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  rw [mcEstimator_of_nonempty Φ D hne, minAccuracy_eq_sup' hd]

/-- Nonnegativity of `mcEstimator`. -/
theorem mcEstimator_nonneg {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (T : Finset (Fin d)) :
    0 ≤ mcEstimator Φ D T := by
  by_cases hT : T.Nonempty
  · rw [mcEstimator_of_nonempty Φ D hT]
    obtain ⟨i, hi⟩ := hT
    exact (axisOptimalAccuracy_nonneg Φ D i).trans
      (Finset.le_sup' (axisOptimalAccuracy Φ D) hi)
  · simp [mcEstimator, hT]

/-- For every subset `T`, `R̂_min(T) ≤ R_min`. -/
theorem mcEstimator_le_minAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (T : Finset (Fin d)) :
    mcEstimator Φ D T ≤ minAccuracy Φ D := by
  by_cases hT : T.Nonempty
  · rw [mcEstimator_of_nonempty Φ D hT]
    exact Finset.sup'_le hT _ fun i _ ↦ axisOptimalAccuracy_le_minAccuracy Φ D i
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, mcEstimator_empty]
    exact minAccuracy_nonneg Φ D

/-- Monotonicity of `mcEstimator` with respect to subset inclusion `T₁ ⊆ T₂`. -/
@[gcongr]
theorem mcEstimator_mono {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ)
    {T₁ T₂ : Finset (Fin d)} (hsub : T₁ ⊆ T₂) :
    mcEstimator Φ D T₁ ≤ mcEstimator Φ D T₂ := by
  by_cases hT₁ : T₁.Nonempty
  · have hT₂ : T₂.Nonempty := hT₁.mono hsub
    rw [mcEstimator_of_nonempty Φ D hT₁, mcEstimator_of_nonempty Φ D hT₂]
    exact Finset.sup'_le hT₁ _ fun i hi ↦
      Finset.le_sup' (axisOptimalAccuracy Φ D) (hsub hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT₁, mcEstimator_empty]
    exact mcEstimator_nonneg Φ D T₂

/-- On any nonempty subset `T`, `η ≤ R̂_min(T)` iff some axis `i ∈ T` satisfies `η ≤ r_i`. -/
theorem le_mcEstimator_iff_of_nonempty {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ)
    {T : Finset (Fin d)} (hT : T.Nonempty) (η : ℝ) :
    η ≤ mcEstimator Φ D T ↔ ∃ i ∈ T, η ≤ axisOptimalAccuracy Φ D i := by
  rw [mcEstimator_of_nonempty Φ D hT, Finset.le_sup'_iff]

/-- Uniform probability distribution on `t`-element subsets of `Fin d` (sampling `t` axes
uniformly without replacement). -/
noncomputable def uniformSubsetLaw (d t : ℕ) : Measure (Finset (Fin d)) :=
  uniformOn ((Finset.univ : Finset (Fin d)).powersetCard t : Set (Finset (Fin d)))

/-- Whenever `t ≤ d`, `uniformSubsetLaw d t` is a probability measure. -/
theorem isProbabilityMeasure_uniformSubsetLaw {d t : ℕ} (ht : t ≤ d) :
    IsProbabilityMeasure (uniformSubsetLaw d t) := by
  have hne : ((Finset.univ : Finset (Fin d)).powersetCard t : Set (Finset (Fin d))).Nonempty := by
    have hcard : 0 < ((Finset.univ : Finset (Fin d)).powersetCard t).card := by
      rw [Finset.card_powersetCard, Finset.card_fin]
      exact Nat.choose_pos ht
    exact Finset.coe_nonempty.mpr (Finset.card_pos.mp hcard)
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hne

/-- Expectation against `uniformSubsetLaw d t` is the normalized sum over `t`-element subsets. -/
theorem integral_uniformSubsetLaw {d t : ℕ} (f : Finset (Fin d) → ℝ) :
    ∫ T, f T ∂uniformSubsetLaw d t =
      (d.choose t : ℝ)⁻¹ *
        ∑ T ∈ (Finset.univ : Finset (Fin d)).powersetCard t, f T := by
  rw [uniformSubsetLaw, Finset.integral_uniformOn_finset, Finset.card_powersetCard,
    Finset.card_fin, smul_eq_mul]

/-- At `t = d`, `uniformSubsetLaw d d` is the Dirac mass at `Finset.univ`. -/
theorem uniformSubsetLaw_self (d : ℕ) :
    uniformSubsetLaw d d = Measure.dirac (Finset.univ : Finset (Fin d)) := by
  have hself : (Finset.univ : Finset (Fin d)).powersetCard d = {Finset.univ} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin d))
  rw [uniformSubsetLaw, hself, Finset.coe_singleton]
  ext s hs
  classical
  rw [uniformOn_singleton, Measure.dirac_apply' _ hs, Set.indicator_apply]
  split_ifs <;> simp

/-- Counting intersections with a fixed set `G ⊆ Fin d` under `uniformSubsetLaw d t` yields
`TauCeti.Probability.hypergeometricMeasure d G.card t`. -/
theorem map_card_inter_uniformSubsetLaw (d t : ℕ) (G : Finset (Fin d)) :
    (uniformSubsetLaw d t).map (fun T ↦ (T ∩ G).card) =
      TauCeti.Probability.hypergeometricMeasure d G.card t := by
  rw [uniformSubsetLaw, Finset.map_card_inter_uniformOn_powersetCard, Finset.card_fin,
    Finset.univ_inter]

/-- Survival function (tail distribution) of axis-wise accuracies
`S(η) = (1 / d) |{i : r_i ≥ η}|` (`main.tex:250-252`). -/
noncomputable def survivalFunction {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (η : ℝ) : ℝ :=
  by
    classical
    exact ((Finset.univ.filter fun i : Fin d ↦ η ≤ axisOptimalAccuracy Φ D i).card : ℝ) / d

/-- Nonnegativity of `survivalFunction`. -/
theorem survivalFunction_nonneg {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (η : ℝ) :
    0 ≤ survivalFunction Φ D η := by
  classical
  unfold survivalFunction
  positivity

/-- Upper bound `S(η) ≤ 1`. -/
theorem survivalFunction_le_one {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (η : ℝ) :
    survivalFunction Φ D η ≤ 1 := by
  classical
  unfold survivalFunction
  by_cases hd : d = 0
  · subst hd
    simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))]
    norm_cast
    exact (Finset.card_filter_le _ _).trans (by simp)

/-- If at least one axis achieves optimal accuracy `≥ η`, then `S(η) ≥ 1 / d`. -/
theorem one_div_le_survivalFunction_of_exists {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) {η : ℝ}
    (hex : ∃ i : Fin d, η ≤ axisOptimalAccuracy Φ D i) :
    (1 : ℝ) / d ≤ survivalFunction Φ D η := by
  classical
  obtain ⟨i, hi⟩ := hex
  have hd : 0 < d := Fin.pos i
  unfold survivalFunction
  rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hd)]
  have hmem : i ∈ Finset.univ.filter fun j : Fin d ↦ η ≤ axisOptimalAccuracy Φ D j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  exact_mod_cast Finset.card_pos.mpr ⟨i, hmem⟩

/-- For `d > 0`, `⌊S(η) * d⌋ = |{i : r_i ≥ η}|`. -/
theorem floor_survivalFunction_mul_dim {X : Type*} {N d : ℕ} (hd : 0 < d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (η : ℝ) :
    Nat.floor (survivalFunction Φ D η * d) =
      (Finset.univ.filter fun i : Fin d ↦ η ≤ axisOptimalAccuracy Φ D i).card := by
  classical
  unfold survivalFunction
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [div_mul_cancel₀ _ hd0, Nat.floor_natCast]

/-- Conservative Monte Carlo sample size `t = ⌈(1 / p) log(1 / δ)⌉` (`main.tex:350`). -/
noncomputable def conservativeSampleSize (p δ : ℝ) : ℕ :=
  Nat.ceil ((1 / p) * Real.log (1 / δ))

end EstimatorAndLaw

section Theorem2

/-- Deterministic part of Theorem 2 (`thm:mc-lower-bound`, `main.tex:236-239`):
for every subset `T ⊆ Fin d`, `R̂_min(T) ≤ R_min ≤ R*`. -/
theorem mcEstimator_le_minAccuracy_le_optimalLinearAccuracy {X : Type*} {N d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (T : Finset (Fin d)) :
    mcEstimator Φ D T ≤ minAccuracy Φ D ∧
      minAccuracy Φ D ≤ optimalLinearAccuracy Φ D :=
  ⟨mcEstimator_le_minAccuracy Φ D T, minAccuracy_le_optimalLinearAccuracy Φ D⟩

/-- Double-counting step for expanding subsets: increasing sample size from `t` to `t + 1`
(with `t < d`) never decreases the expected Monte Carlo estimate. -/
private theorem expect_mcEstimator_step_le {X : Type*} {N d t : ℕ} (ht : t < d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    ∫ T, mcEstimator Φ D T ∂uniformSubsetLaw d t ≤
      ∫ T, mcEstimator Φ D T ∂uniformSubsetLaw d (t + 1) := by
  rw [integral_uniformSubsetLaw, integral_uniformSubsetLaw]
  let Pt := (Finset.univ : Finset (Fin d)).powersetCard t
  let Pt1 := (Finset.univ : Finset (Fin d)).powersetCard (t + 1)
  have hdt_pos : (0 : ℝ) < (d - t : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht)
  have ht1_pos : (0 : ℝ) < (t + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  have hct_pos : (0 : ℝ) < d.choose t := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt ht))
  have hct1_pos : (0 : ℝ) < d.choose (t + 1) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hchoose_eq : ((d - t : ℕ) : ℝ) * (d.choose t : ℝ) =
      ((t + 1 : ℕ) : ℝ) * (d.choose (t + 1) : ℝ) := by
    exact_mod_cast (by
      have h := Nat.choose_succ_right_eq d t
      linarith : (d - t) * d.choose t = (t + 1) * d.choose (t + 1))
  -- Step 1: expand LHS sum by counting the `d - t` elements outside each `t`-subset
  have hlhs : ((d - t : ℕ) : ℝ) * ∑ T ∈ Pt, mcEstimator Φ D T =
      ∑ p ∈ Pt.sigma (fun T ↦ Finset.univ \ T), mcEstimator Φ D p.1 := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hcardT : T.card = t := (Finset.mem_powersetCard.mp hT).2
    have hcard_sdiff : (Finset.univ \ T).card = d - t := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcardT]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
  -- Step 2: expand RHS sum by counting the `t + 1` elements inside each `(t + 1)`-subset
  have hrhs : ((t + 1 : ℕ) : ℝ) * ∑ S ∈ Pt1, mcEstimator Φ D S =
      ∑ q ∈ Pt1.sigma (fun S ↦ S), mcEstimator Φ D q.1 := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcardS : S.card = t + 1 := (Finset.mem_powersetCard.mp hS).2
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, hcardS]
  -- Step 3: couple `(T, j)` with `(insert j T, j)` via bijection
  have hcouple :
      ∑ p ∈ Pt.sigma (fun T ↦ Finset.univ \ T), mcEstimator Φ D p.1 ≤
        ∑ q ∈ Pt1.sigma (fun S ↦ S), mcEstimator Φ D q.1 := by
    calc ∑ p ∈ Pt.sigma (fun T ↦ Finset.univ \ T), mcEstimator Φ D p.1
        ≤ ∑ p ∈ Pt.sigma (fun T ↦ Finset.univ \ T), mcEstimator Φ D (insert p.2 p.1) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          exact mcEstimator_mono Φ D (Finset.subset_insert p.2 p.1)
      _ = ∑ q ∈ Pt1.sigma (fun S ↦ S), mcEstimator Φ D q.1 := by
          refine Finset.sum_nbij (fun p ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_sigma] at hp ⊢
            have hTcard : p.1.card = t := (Finset.mem_powersetCard.mp hp.1).2
            have hnotmem : p.2 ∉ p.1 := (Finset.mem_sdiff.mp hp.2).2
            refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              Finset.mem_insert_self _ _⟩
            rw [Finset.card_insert_of_notMem hnotmem, hTcard]
          · intro p₁ hp₁ p₂ hp₂ heq
            rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
            have hnot1 : p₁.2 ∉ p₁.1 := (Finset.mem_sdiff.mp hp₁.2).2
            have hnot2 : p₂.2 ∉ p₂.1 := (Finset.mem_sdiff.mp hp₂.2).2
            have h2 : p₁.2 = p₂.2 := by
              have := congrArg Sigma.snd heq
              simpa using this
            have h1 : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := congrArg Sigma.fst heq
            have hT : p₁.1 = p₂.1 := by
              have hE := congrArg (fun s ↦ s.erase p₁.2) h1
              rw [Finset.erase_insert hnot1, h2, Finset.erase_insert hnot2] at hE
              exact hE
            cases p₁
            cases p₂
            simp only [Sigma.mk.inj_iff] at hT h2 ⊢
            exact ⟨hT, by simpa [hT] using h2⟩
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_sigma] at hq
            have hScard : q.1.card = t + 1 := (Finset.mem_powersetCard.mp hq.1).2
            have hjS : q.2 ∈ q.1 := hq.2
            refine ⟨⟨q.1.erase q.2, q.2⟩, ?_, ?_⟩
            · rw [Finset.mem_coe, Finset.mem_sigma]
              refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩⟩
              rw [Finset.card_erase_of_mem hjS, hScard]
              simp
            · cases q
              simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
              exact Finset.insert_erase hjS
          · intro p _
            rfl
  -- Step 4: divide by `(d - t) * C(d, t) = (t + 1) * C(d, t + 1) > 0`
  have hsum_le : ((d - t : ℕ) : ℝ) * ∑ T ∈ Pt, mcEstimator Φ D T ≤
      ((t + 1 : ℕ) : ℝ) * ∑ S ∈ Pt1, mcEstimator Φ D S := by
    rw [hlhs, hrhs]
    exact hcouple
  have hprod_pos : (0 : ℝ) < ((d - t : ℕ) : ℝ) * (d.choose t : ℝ) := mul_pos hdt_pos hct_pos
  have hmul :
      ((d - t : ℕ) : ℝ) * (d.choose t : ℝ) *
          ((d.choose t : ℝ)⁻¹ * ∑ T ∈ Pt, mcEstimator Φ D T) ≤
        ((t + 1 : ℕ) : ℝ) * (d.choose (t + 1) : ℝ) *
          ((d.choose (t + 1) : ℝ)⁻¹ * ∑ S ∈ Pt1, mcEstimator Φ D S) := by
    have hL :
        ((d - t : ℕ) : ℝ) * (d.choose t : ℝ) *
            ((d.choose t : ℝ)⁻¹ * ∑ T ∈ Pt, mcEstimator Φ D T) =
          ((d - t : ℕ) : ℝ) * ∑ T ∈ Pt, mcEstimator Φ D T := by
      field_simp [ne_of_gt hct_pos]
    have hR :
        ((t + 1 : ℕ) : ℝ) * (d.choose (t + 1) : ℝ) *
            ((d.choose (t + 1) : ℝ)⁻¹ * ∑ S ∈ Pt1, mcEstimator Φ D S) =
          ((t + 1 : ℕ) : ℝ) * ∑ S ∈ Pt1, mcEstimator Φ D S := by
      field_simp [ne_of_gt hct1_pos]
    rw [hL, hR]
    exact hsum_le
  rw [← hchoose_eq] at hmul
  exact le_of_mul_le_mul_left hmul hprod_pos

/-- Monotonicity of `𝔼[R̂_min(T)]` in sample size `t`: for `t₁ ≤ t₂ ≤ d`,
`𝔼_{|T|=t₁}[R̂_min(T)] ≤ 𝔼_{|T|=t₂}[R̂_min(T)]`. -/
theorem expect_mcEstimator_mono {X : Type*} {N d t₁ t₂ : ℕ}
    (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    ∫ T, mcEstimator Φ D T ∂uniformSubsetLaw d t₁ ≤
      ∫ T, mcEstimator Φ D T ∂uniformSubsetLaw d t₂ := by
  induction ht₁₂ with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (ih (Nat.le_of_succ_le ht₂)).trans
      (expect_mcEstimator_step_le (Nat.lt_of_succ_le ht₂) Φ D)

/-- Random-variable form of expectation monotonicity for arbitrary probability spaces via
`ProbabilityTheory.HasLaw`. -/
theorem expect_mcEstimator_mono_of_hasLaw {X Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N d t₁ t₂ : ℕ} (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ)
    {T₁ : Ω₁ → Finset (Fin d)} {T₂ : Ω₂ → Finset (Fin d)}
    (hT₁ : HasLaw T₁ (uniformSubsetLaw d t₁) P₁)
    (hT₂ : HasLaw T₂ (uniformSubsetLaw d t₂) P₂) :
    ∫ ω, mcEstimator Φ D (T₁ ω) ∂P₁ ≤ ∫ ω, mcEstimator Φ D (T₂ ω) ∂P₂ := by
  have h1 : ∫ ω, mcEstimator Φ D (T₁ ω) ∂P₁ =
      ∫ S, mcEstimator Φ D S ∂uniformSubsetLaw d t₁ := by
    rw [← hT₁.map_eq, integral_map hT₁.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  have h2 : ∫ ω, mcEstimator Φ D (T₂ ω) ∂P₂ =
      ∫ S, mcEstimator Φ D S ∂uniformSubsetLaw d t₂ := by
    rw [← hT₂.map_eq, integral_map hT₂.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  rw [h1, h2]
  exact expect_mcEstimator_mono ht₁₂ ht₂ Φ D

/-- Exact endpoint convergence at `t = d`: when `d > 0`, `𝔼_{|T|=d}[R̂_min(T)] = R_min`. -/
theorem expect_mcEstimator_at_dim {X : Type*} {N d : ℕ} (hd : 0 < d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    ∫ T, mcEstimator Φ D T ∂uniformSubsetLaw d d = minAccuracy Φ D := by
  rw [uniformSubsetLaw_self, integral_dirac, mcEstimator_univ hd]

/-- Random-variable form of the endpoint identity at `t = d`. -/
theorem expect_mcEstimator_at_dim_of_hasLaw {X Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N d : ℕ} (hd : 0 < d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ)
    {T : Ω → Finset (Fin d)} (hT : HasLaw T (uniformSubsetLaw d d) P) :
    ∫ ω, mcEstimator Φ D (T ω) ∂P = minAccuracy Φ D := by
  rw [← expect_mcEstimator_at_dim hd Φ D, ← hT.map_eq,
    integral_map hT.aemeasurable (measurable_of_finite _).aestronglyMeasurable]

/-- Discrete-limit form of `lim_{t → d} 𝔼[R̂_min(T)] = R_min`. -/
theorem tendsto_expect_mcEstimator_at_dim {X : Type*} {N d : ℕ} (hd : 0 < d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    Filter.Tendsto (fun t ↦ ∫ T, mcEstimator Φ D T ∂uniformSubsetLaw d t)
      (nhds d) (nhds (minAccuracy Φ D)) := by
  rw [nhds_discrete, Filter.tendsto_pure_left]
  exact fun s hs ↦ by
    rw [expect_mcEstimator_at_dim hd Φ D]
    exact mem_of_mem_nhds hs

/-- **Theorem 2 (Monte Carlo lower bound property)** (`thm:mc-lower-bound`, `main.tex:234-241`).

1. For every subset `T ⊆ Fin d`, `R̂_min(T) ≤ R_min ≤ R*`.
2. Under uniform `t`-subset sampling without replacement, `𝔼[R̂_min(T)]` is non-decreasing in
   `t ∈ {0, ..., d}`.
3. When `d > 0`, `lim_{t → d} 𝔼[R̂_min(T)] = 𝔼_{|T|=d}[R̂_min(T)] = R_min`. -/
theorem mc_lower_bound_property {X : Type*} {N d : ℕ} (hd : 0 < d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) :
    (∀ T : Finset (Fin d),
      mcEstimator Φ D T ≤ minAccuracy Φ D ∧
        minAccuracy Φ D ≤ optimalLinearAccuracy Φ D) ∧
    (∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → t₂ ≤ d →
      ∫ T, mcEstimator Φ D T ∂uniformSubsetLaw d t₁ ≤
        ∫ T, mcEstimator Φ D T ∂uniformSubsetLaw d t₂) ∧
    (∫ T, mcEstimator Φ D T ∂uniformSubsetLaw d d = minAccuracy Φ D) :=
  ⟨fun T ↦ mcEstimator_le_minAccuracy_le_optimalLinearAccuracy Φ D T,
    fun h12 h2 ↦ expect_mcEstimator_mono h12 h2 Φ D,
    expect_mcEstimator_at_dim hd Φ D⟩

end Theorem2

section Theorem3AndCorollary1

/-- Hypergeometric-to-Bernoulli binomial inequality (`main.tex:266`):
for `0 < d`, `k ≤ d`, and `t ≤ d`, `C(d - k, t) / C(d, t) ≤ (1 - k / d)^t`. -/
theorem choose_sub_div_choose_le_pow {d k t : ℕ} (hd : 0 < d) (hk : k ≤ d) (ht : t ≤ d) :
    ((d - k).choose t : ℝ) / (d.choose t : ℝ) ≤ (1 - (k : ℝ) / d) ^ t := by
  induction t with
  | zero =>
    simp
  | succ m ih =>
    have hm_le : m ≤ d := Nat.le_of_succ_le ht
    have hbase : 0 ≤ 1 - (k : ℝ) / d := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      rw [sub_nonneg, div_le_one hd_pos]
      exact_mod_cast hk
    by_cases hmk : d - k ≤ m
    · have hzero : (d - k).choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hmk)
      rw [hzero, Nat.cast_zero, zero_div]
      exact pow_nonneg hbase (m + 1)
    · have hm_lt_dk : m < d - k := Nat.lt_of_not_ge hmk
      have hm_lt_d : m < d := ht
      have hratio : ((d - k).choose (m + 1) : ℝ) / (d.choose (m + 1) : ℝ) =
          (((d - k).choose m : ℝ) / (d.choose m : ℝ)) *
            (((d - k - m : ℕ) : ℝ) / ((d - m : ℕ) : ℝ)) := by
        have h1 : ((d - k).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
            ((d - k).choose m : ℝ) * ((d - k - m : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq (d - k) m
        have h2 : (d.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
            (d.choose m : ℝ) * ((d - m : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq d m
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hdm_ne : ((d - m : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.sub_pos_of_lt hm_lt_d))
        have hcm_ne : (d.choose m : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hm_le))
        have hcm1_ne : (d.choose (m + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos ht))
        field_simp [hcm_ne, hcm1_ne, hdm_ne]
        have hmul := congrArg (· * (d.choose m : ℝ)) h1
        have hmul2 := congrArg (· * ((d - k).choose m : ℝ)) h2
        nlinarith
      have hfactor : ((d - k - m : ℕ) : ℝ) / ((d - m : ℕ) : ℝ) ≤ 1 - (k : ℝ) / d := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        have hdm_pos : (0 : ℝ) < (d - m : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm_lt_d)
        have hcast1 : ((d - k - m : ℕ) : ℝ) = (d : ℝ) - k - m := by
          rw [Nat.cast_sub (Nat.le_of_lt hm_lt_dk), Nat.cast_sub hk]
        have hcast2 : ((d - m : ℕ) : ℝ) = (d : ℝ) - m := Nat.cast_sub hm_le
        rw [hcast1, hcast2, div_le_iff₀ (by linarith : (0 : ℝ) < d - m)]
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hprod : (0 : ℝ) ≤ (k : ℝ) * m := mul_nonneg hk_nn hm_nn
        have hdiv : (1 - (k : ℝ) / d) * ((d : ℝ) - m) =
            ((d : ℝ) - k - m) + (k : ℝ) * m / d := by
          field_simp [ne_of_gt hd_pos]
          ring
        rw [hdiv]
        linarith [div_nonneg hprod (le_of_lt hd_pos)]
      rw [hratio, pow_succ]
      exact mul_le_mul (ih hm_le) hfactor (by positivity) (pow_nonneg hbase m)

/-- **Theorem 3 (Quantile coverage)** (`thm:quantile-coverage`, `eq:coverage-prob`,
`main.tex:255-264`).

Fix `η ∈ ℝ` and let `p = S(η)`. If `T` is sampled uniformly without replacement from `Fin d` with
`|T| = t` (`1 ≤ t ≤ d`), then
`ℙ(R̂_min(T) ≥ η) = 1 - C(d - ⌊p d⌋, t) / C(d, t) ≥ 1 - (1 - p)^t`. -/
theorem quantile_coverage {X : Type*} {N d t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (η : ℝ) :
    let p := survivalFunction Φ D η
    (uniformSubsetLaw d t).real {T | η ≤ mcEstimator Φ D T} =
        1 - ((d - Nat.floor (p * d)).choose t : ℝ) / (d.choose t : ℝ) ∧
      1 - (1 - p) ^ t ≤ (uniformSubsetLaw d t).real {T | η ≤ mcEstimator Φ D T} := by
  classical
  have hd : 0 < d := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) htd
  have hprob : IsProbabilityMeasure (uniformSubsetLaw d t) :=
    isProbabilityMeasure_uniformSubsetLaw htd
  let G : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ η ≤ axisOptimalAccuracy Φ D i
  have hG_le : G.card ≤ d := (Finset.card_filter_le _ _).trans (by simp)
  have hfloor : Nat.floor (survivalFunction Φ D η * d) = G.card :=
    floor_survivalFunction_mul_dim hd Φ D η
  -- Step 1: relate `{T | η ≤ R̂_min(T)}` to `{T | (T ∩ G).card ≠ 0}` on `powersetCard t`
  let S : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard t
  have hmeas_event :
      (uniformSubsetLaw d t).real {T | η ≤ mcEstimator Φ D T} =
        (uniformSubsetLaw d t).real {T | (T ∩ G).card ≠ 0} := by
    have hset : (S : Set (Finset (Fin d))) ∩ {T | η ≤ mcEstimator Φ D T} =
        (S : Set (Finset (Fin d))) ∩ {T | (T ∩ G).card ≠ 0} := by
      ext T
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨hTS, hcond⟩ <;> refine ⟨hTS, ?_⟩
      · have hcardT : T.card = t := (Finset.mem_powersetCard.mp hTS).2
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hiT, hiη⟩ := (le_mcEstimator_iff_of_nonempty Φ D hTne η).mp hcond
        have hiG : i ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiη⟩
        exact Finset.card_ne_zero.mpr ⟨i, Finset.mem_inter.mpr ⟨hiT, hiG⟩⟩
      · have hcardT : T.card = t := (Finset.mem_powersetCard.mp hTS).2
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hiTG⟩ := Finset.card_ne_zero.mp hcond
        rw [le_mcEstimator_iff_of_nonempty Φ D hTne η]
        exact ⟨i, (Finset.mem_inter.mp hiTG).1,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hiTG).2).2⟩
    rw [measureReal_def, measureReal_def]
    congr 1
    rw [uniformSubsetLaw, ← uniformOn_inter_self S.finite_toSet,
      ← uniformOn_inter_self S.finite_toSet (s := S) (t := {T | (T ∩ G).card ≠ 0}), hset]
  -- Step 2: evaluate the complement `{(T ∩ G).card = 0}` via TauCeti's hypergeometric law
  have hcompl : (uniformSubsetLaw d t).real {T | (T ∩ G).card ≠ 0} =
      1 - (uniformSubsetLaw d t).real {T | (T ∩ G).card = 0} := by
    have hpre : ({T : Finset (Fin d) | (T ∩ G).card ≠ 0} : Set (Finset (Fin d))) =
        ({T : Finset (Fin d) | (T ∩ G).card = 0})ᶜ := by
      ext T
      simp
    rw [hpre, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hzero_prob : (uniformSubsetLaw d t).real {T | (T ∩ G).card = 0} =
      ((d - G.card).choose t : ℝ) / (d.choose t : ℝ) := by
    have hmap : ((uniformSubsetLaw d t).map (fun T ↦ (T ∩ G).card)).real {0} =
        (uniformSubsetLaw d t).real {T | (T ∩ G).card = 0} := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_of_finite _) (measurableSet_singleton 0)]
      rfl
    rw [← hmap, map_card_inter_uniformSubsetLaw d t G,
      TauCeti.Probability.hypergeometricMeasure_real_singleton hG_le 0]
    simp
  have hexact : (uniformSubsetLaw d t).real {T | η ≤ mcEstimator Φ D T} =
      1 - ((d - Nat.floor (survivalFunction Φ D η * d)).choose t : ℝ) / (d.choose t : ℝ) := by
    rw [hmeas_event, hcompl, hzero_prob, hfloor]
  -- Step 3: apply hypergeometric-to-Bernoulli bound
  have hbound : 1 - (1 - survivalFunction Φ D η) ^ t ≤
      (uniformSubsetLaw d t).real {T | η ≤ mcEstimator Φ D T} := by
    rw [hexact, hfloor]
    have hsurv : survivalFunction Φ D η = (G.card : ℝ) / d := rfl
    rw [hsurv]
    linarith [choose_sub_div_choose_le_pow hd hG_le htd]
  exact ⟨hexact, hbound⟩

/-- Random-variable form of Theorem 3 (`thm:quantile-coverage`) for an arbitrary probability space
`(Ω, P)` and random subset `T : Ω → Finset (Fin d)` with `HasLaw T (uniformSubsetLaw d t) P`. -/
theorem quantile_coverage_of_hasLaw {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N d t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d)
    (Φ : X → EuclideanSpace ℝ (Fin d)) (D : Fin N → X × ℤˣ) (η : ℝ)
    {T : Ω → Finset (Fin d)} (hT : HasLaw T (uniformSubsetLaw d t) P) :
    let p := survivalFunction Φ D η
    P.real {ω | η ≤ mcEstimator Φ D (T ω)} =
        1 - ((d - Nat.floor (p * d)).choose t : ℝ) / (d.choose t : ℝ) ∧
      1 - (1 - p) ^ t ≤ P.real {ω | η ≤ mcEstimator Φ D (T ω)} := by
  have hpre : P.real {ω | η ≤ mcEstimator Φ D (T ω)} =
      (uniformSubsetLaw d t).real {S | η ≤ mcEstimator Φ D S} := by
    rw [measureReal_def, measureReal_def, ← hT.map_eq,
      Measure.map_apply_of_aemeasurable hT.aemeasurable (Set.toFinite _).measurableSet]
    rfl
  rw [hpre]
  exact quantile_coverage ht1 htd Φ D η

/-- **Remark 1** (`main.tex:269-271`): under `t` independent Bernoulli(`p`) trials, the
probability of observing at least one success equals `1 - (1 - p)^t`. -/
theorem bernoulli_exists_success_prob (p : I) (t : ℕ) :
    (Measure.pi fun _ : Fin t ↦ bernoulliMeasure true false p).real
      {ω : Fin t → Bool | ∃ j : Fin t, ω j = true} = 1 - (1 - (p : ℝ)) ^ t := by
  have hcompl : ({ω : Fin t → Bool | ∃ j : Fin t, ω j = true} : Set (Fin t → Bool)) =
      (Set.univ.pi fun _ : Fin t ↦ ({false} : Set Bool))ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj⟩ hall
      have := hall j
      rw [hj] at this
      exact Bool.noConfusion this
    · intro hnot
      by_contra hnone
      push Not at hnone
      apply hnot
      intro j
      exact Bool.eq_false_iff.mpr (hnone j)
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, measureReal_def,
    Measure.pi_pi]
  have hsingle : bernoulliMeasure true false p ({false} : Set Bool) =
      ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal]
    rfl
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]

/-- **Corollary 1 (Sample size for accuracy threshold)** (`cor:sample-size`, `main.tex:273-279`).

Fix `δ ∈ (0, 1)` and suppose `S(η) ≥ p > 0`. If `T` is sampled uniformly without replacement with
size `t ≥ (1 / p) log(1 / δ)` (and `t ≤ d`), then `ℙ(R̂_min(T) ≥ η) ≥ 1 - δ`. -/
theorem sample_size_quantile_coverage {X : Type*} {N d t : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin d)} {D : Fin N → X × ℤˣ} {η p δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp0 : 0 < p) (hp : p ≤ survivalFunction Φ D η)
    (ht_low : (1 / p) * Real.log (1 / δ) ≤ t) (htd : t ≤ d) :
    1 - δ ≤ (uniformSubsetLaw d t).real {T | η ≤ mcEstimator Φ D T} := by
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have ht_pos_real : (0 : ℝ) < t := lt_of_lt_of_le (mul_pos (one_div_pos.mpr hp0) hlog_pos) ht_low
  have ht1 : 1 ≤ t := Nat.succ_le_of_lt (Nat.cast_pos.mp ht_pos_real)
  have hq_le1 : survivalFunction Φ D η ≤ 1 := survivalFunction_le_one Φ D η
  have hp_le1 : p ≤ 1 := hp.trans hq_le1
  have hcov := (quantile_coverage ht1 htd Φ D η).2
  have hstep1 : (1 - survivalFunction Φ D η) ^ t ≤ (1 - p) ^ t :=
    pow_le_pow_left₀ (sub_nonneg.mpr hq_le1) (sub_le_sub_left hp 1) t
  have hstep2 : (1 - p) ^ t ≤ Real.exp (-(p * t)) := by
    have h1p : 1 - p ≤ Real.exp (-p) := by
      have := Real.add_one_le_exp (-p)
      linarith
    calc (1 - p) ^ t ≤ (Real.exp (-p)) ^ t := pow_le_pow_left₀ (sub_nonneg.mpr hp_le1) h1p t
      _ = Real.exp ((t : ℝ) * (-p)) := (Real.exp_nat_mul (-p) t).symm
      _ = Real.exp (-(p * t)) := by ring_nf
  have hpt : Real.log (1 / δ) ≤ p * t := by
    have hmul := mul_le_mul_of_nonneg_left ht_low (le_of_lt hp0)
    rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hp0), one_mul] at hmul
  have hstep3 : Real.exp (-(p * t)) ≤ δ := by
    have hneg : -(p * t) ≤ Real.log δ := by
      rw [one_div, Real.log_inv] at hpt
      linarith
    calc Real.exp (-(p * t)) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
      _ = δ := Real.exp_log hδ0
  linarith

/-- Random-variable form of Corollary 1 (`cor:sample-size`) via `ProbabilityTheory.HasLaw`. -/
theorem sample_size_quantile_coverage_of_hasLaw {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N d t : ℕ} {Φ : X → EuclideanSpace ℝ (Fin d)} {D : Fin N → X × ℤˣ} {η p δ : ℝ}
    {T : Ω → Finset (Fin d)} (hT : HasLaw T (uniformSubsetLaw d t) P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp0 : 0 < p) (hp : p ≤ survivalFunction Φ D η)
    (ht_low : (1 / p) * Real.log (1 / δ) ≤ t) (htd : t ≤ d) :
    1 - δ ≤ P.real {ω | η ≤ mcEstimator Φ D (T ω)} := by
  have hpre : P.real {ω | η ≤ mcEstimator Φ D (T ω)} =
      (uniformSubsetLaw d t).real {S | η ≤ mcEstimator Φ D S} := by
    rw [measureReal_def, measureReal_def, ← hT.map_eq,
      Measure.map_apply_of_aemeasurable hT.aemeasurable (Set.toFinite _).measurableSet]
    rfl
  rw [hpre]
  exact sample_size_quantile_coverage hδ0 hδ1 hp0 hp ht_low htd

end Theorem3AndCorollary1

section SamplingMethods

/-- Conservative fixed-sample Monte Carlo guarantee (`main.tex:346-356`): choosing
`t = ⌈(1 / p) log(1 / δ)⌉` yields both the deterministic lower bound `R̂_min(T) ≤ R_min ≤ R*`
and the quantile coverage guarantee `ℙ(R̂_min(T) ≥ η) ≥ 1 - δ`. -/
theorem conservative_sample_size_guarantee {X : Type*} {N d : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin d)} {D : Fin N → X × ℤˣ} {η p δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp0 : 0 < p) (hp : p ≤ survivalFunction Φ D η)
    (htd : conservativeSampleSize p δ ≤ d) :
    1 - δ ≤ (uniformSubsetLaw d (conservativeSampleSize p δ)).real
      {T | η ≤ mcEstimator Φ D T} :=
  sample_size_quantile_coverage hδ0 hδ1 hp0 hp (Nat.le_ceil _) htd

/-- Tight bounds `59 / 20 < log 20 < 3` supporting the paper's conservative sample-size table. -/
private theorem log_twenty_bounds : (59 / 20 : ℝ) < Real.log 20 ∧ Real.log 20 < 3 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 20)]
    have hexp1 : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp (59 / 20 : ℝ)) ^ 20 < (20 : ℝ) ^ 20 := by
      have heq : (Real.exp (59 / 20 : ℝ)) ^ 20 = (Real.exp 1) ^ 59 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      rw [heq]
      calc (Real.exp 1) ^ 59 < (2.7183 : ℝ) ^ 59 :=
            pow_lt_pow_left₀ hexp1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        _ < (20 : ℝ) ^ 20 := by norm_num
    by_contra hge
    have hle : (20 : ℝ) ≤ Real.exp (59 / 20 : ℝ) := not_lt.mp hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) hle 20
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 20)]
    have hexp1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have heq : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    calc (20 : ℝ) < (2.71828 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)

/-- Conservative sample size at `p = 0.25, δ = 0.05` is `t = 12` (`main.tex:358, 472`). -/
theorem conservativeSampleSize_quarter :
    conservativeSampleSize (0.25 : ℝ) (0.05 : ℝ) = 12 := by
  have ⟨hlo, hhi⟩ := log_twenty_bounds
  unfold conservativeSampleSize
  rw [Nat.ceil_eq_iff (by norm_num : (12 : ℕ) ≠ 0)]
  have h20 : (1 : ℝ) / (0.05 : ℝ) = 20 := by norm_num
  have h4 : (1 : ℝ) / (0.25 : ℝ) = 4 := by norm_num
  rw [h20, h4]
  constructor <;> norm_num <;> linarith

/-- Conservative sample size at `p = 0.15, δ = 0.05` is `t = 20` (`main.tex:472`). -/
theorem conservativeSampleSize_fifteen_hundredths :
    conservativeSampleSize (0.15 : ℝ) (0.05 : ℝ) = 20 := by
  have ⟨hlo, hhi⟩ := log_twenty_bounds
  unfold conservativeSampleSize
  rw [Nat.ceil_eq_iff (by norm_num : (20 : ℕ) ≠ 0)]
  have h20 : (1 : ℝ) / (0.05 : ℝ) = 20 := by norm_num
  have h15 : (1 : ℝ) / (0.15 : ℝ) = 20 / 3 := by norm_num
  rw [h20, h15]
  constructor <;> norm_num <;> linarith

/-- Conservative sample size at `p = 0.05, δ = 0.05` is `t = 60` (`main.tex:472`). -/
theorem conservativeSampleSize_five_hundredths :
    conservativeSampleSize (0.05 : ℝ) (0.05 : ℝ) = 60 := by
  have ⟨hlo, hhi⟩ := log_twenty_bounds
  unfold conservativeSampleSize
  rw [Nat.ceil_eq_iff (by norm_num : (60 : ℕ) ≠ 0)]
  have h20 : (1 : ℝ) / (0.05 : ℝ) = 20 := by norm_num
  rw [h20]
  constructor <;> norm_num <;> linarith

end SamplingMethods

end Papers.arxiv_2512_20588
