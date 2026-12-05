module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter M. Koolen, Muriel Felipe
   Pérez-Ortiz, Tyron Lardy, "A Generalisation of Ville's Inequality to Monotonic Lower Bounds
   and Thresholds", arXiv:2502.16019, https://arxiv.org/abs/2502.16019. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.Ville
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Ville's Inequality for Monotonic Lower Bounds and Thresholds

This module formalizes Sections 1 and 2 of Koolen, Pérez-Ortiz, and Lardy, *A Generalisation of
Ville's Inequality to Monotonic Lower Bounds and Thresholds* (`arXiv:2502.16019v1`), in Lean with
standard axioms:

- **Classic Ville's inequality**: for any non-negative discrete-time supermartingale `(M_n)_{n ≥ 0}`
  on a filtered probability space `(Ω, ℱ, P)` and any threshold `C > 0`, the infinite-horizon
  crossing probability satisfies `P(∃ n ≥ 0, M_n ≥ C) ≤ 𝔼[M_0] / C` (both in almost-everywhere
  and pointwise non-negativity forms).
- **Floor-hugger jump probabilities and infinite-product survival factors**: for non-decreasing
  sequences `f, g : ℕ → ℝ` with `-f(0) < g(0)`, the one-step jump probability
  `p_n = (f(n + 1) - f(n)) / (g(n + 1) + f(n + 1)) ∈ [0, 1)` satisfies the martingale balance
  equation `-f(n) = p_n g(n + 1) - (1 - p_n) f(n + 1)`, and the infinite-product survival factor
  `s(n) = ∏' t, (1 - p_{n + t})` unconditionally converges in `ℝ` to the infimum of its finite
  partial products in `[0, 1]` and obeys `s(n) = (1 - p_n) s(n + 1)`.
- **Auxiliary non-negative supermartingale and monotonic Ville upper bound**: for any
  supermartingale `M` bounded below by `-f`, the transformed process
  `K_n = 1 - ((g(n) - M_n) / (g(n) + f(n))) s(n)` is a non-negative supermartingale exceeding `1`
  whenever `M_n ≥ g(n)`, yielding the sharp infinite-horizon crossing bound via classic Ville's
  inequality and recovering classic Ville's inequality when `f = 0` and `g = C`.
- **Floor-hugger martingale and tightness**: on the infinite product space `ℕ → Bool` equipped with
  independent Bernoulli coordinates `Measure.infinitePi` and the coordinate filtration
  `Filtration.piLE`, the concrete `floorHuggerMartingale` is a genuine martingale bounded below by
  `-f` with initial expectation `m ∈ [-f(0), g(0)]` whose infinite-horizon threshold-crossing
  probability attains exact equality in the monotonic Ville upper bound.
- **Concrete closed-form benchmarks**: exact evaluation of the infinite product on the non-constant
  quadratic pair `f(n) = n`, `g(n) = (n + 1)^2 - n` (where `s(0) = 1 / 2`) and on the diverging
  linear-floor pair `f(n) = n`, `g(n) = 1` (where `s(0) = 0`).

## Main declarations

- `Papers.arxiv_2502_16019.ville_inequality`,
  `Papers.arxiv_2502_16019.ville_inequality_ae`: classic infinite-horizon Ville maximal
  inequality on a probability space.
- `Papers.arxiv_2502_16019.floorHuggerJumpProb`,
  `Papers.arxiv_2502_16019.floorHuggerSurvival`: floor-hugger one-step jump probability and
  infinite-product survival factor, together with `Multipliable`, `Finset.range` partial-product
  convergence, `[0, 1]` bounds, and one-step recurrence.
- `Papers.arxiv_2502_16019.villeAuxProcess`,
  `Papers.arxiv_2502_16019.supermartingale_villeAuxProcess`,
  `Papers.arxiv_2502_16019.villeAuxProcess_nonneg`: the auxiliary non-negative supermartingale
  `K_n`.
- `Papers.arxiv_2502_16019.ville_monotonic_upper_bound`,
  `Papers.arxiv_2502_16019.ville_monotonic_upper_bound_ae`,
  `Papers.arxiv_2502_16019.ville_monotonic_upper_bound_mem_Icc`: upper bound on
  `P.real {ω | ∃ n, g n ≤ M n ω}` for monotonic lower bounds and thresholds.
- `Papers.arxiv_2502_16019.floorHuggerMeasure`,
  `Papers.arxiv_2502_16019.floorHuggerFiltration`,
  `Papers.arxiv_2502_16019.floorHuggerMartingale`,
  `Papers.arxiv_2502_16019.martingale_floorHuggerMartingale`,
  `Papers.arxiv_2502_16019.measureReal_exists_ge_floorHuggerMartingale`,
  `Papers.arxiv_2502_16019.ville_monotonic_tight`: genuine infinite-product Bernoulli martingale
  witnessing tightness of the monotonic Ville bound.
- `Papers.arxiv_2502_16019.ville_monotonic_main`,
  `Papers.arxiv_2502_16019.ville_monotonic_quadratic_example`: combined main characterization and
  concrete non-constant quadratic instantiation.

## Source correspondence

From `main.tex` (`arXiv:2502.16019v1`, lines 155–426):

- `\label{thm:ville}` (`main.tex` lines 168–178): `ville_inequality`, `ville_inequality_ae`.
- `\label{thm:main}` (`main.tex` lines 271–290): `ville_monotonic_main`.
- `\label{it:ubd}`, `\label{eq:result}` (`main.tex` lines 274–286, 389–412):
  `ville_monotonic_upper_bound`, `ville_monotonic_upper_bound_ae`,
  `ville_monotonic_upper_bound_mem_Icc`, `ville_inequality_of_ville_monotonic`.
- `\label{it:tight}`, `\label{sec:tight}` (`main.tex` lines 287–289, 300–329):
  `floorHuggerInitProb`, `floorHuggerMeasure`, `floorHuggerFiltration`, `floorHuggerMartingale`,
  `martingale_floorHuggerMartingale`, `measureReal_exists_ge_floorHuggerMartingale`,
  `ville_monotonic_tight`.
- `\label{p.jump}` (`main.tex` lines 308–316): `floorHuggerJumpProb`,
  `floorHuggerJumpProb_martingale_eq`, `one_sub_floorHuggerJumpProb`,
  `floorHuggerJumpProb_mem_Icc`.
- `\label{eq:h}` (`main.tex` lines 317–328): `floorHuggerSurvival`,
  `multipliable_one_sub_floorHuggerJumpProb`, `tendsto_prod_range_floorHuggerSurvival`,
  `floorHuggerSurvival_mem_Icc`, `floorHuggerSurvival_recurrence`,
  `floorHuggerSurvival_zero_eq_tprod`, `floorHuggerSurvival_eq_condProb`.
- `\label{sec:ubd}`, Section 2.2 Lemma & Corollary (`main.tex` lines 330–412):
  `villeAuxProcess`, `villeAuxProcess_nonneg`, `supermartingale_villeAuxProcess`,
  `supermartingale_villeAuxProcess_ae`.

## Formalization Notes

In `arXiv:2502.16019v1`, Theorem 2.1(b) (`\label{it:tight}`, `main.tex` line 288) writes
`m ∈ [-f(n), g(n)]` with an unbound index `n` in place of `m ∈ [-f(0), g(0)]` (matching part (a),
line 275, where `𝔼[M_0] ∈ [-f(0), g(0)]`). Indeed, any integrable process `M` on a probability
space satisfying `∀ k ω, -f k ≤ M k ω` necessarily satisfies `-f 0 ≤ ∫ ω, M 0 ω ∂P`, so for
`f(k) = k`, `g(k) = 1`, `n = 1`, and `m = -1 ∈ [-f(1), g(1)] = [-1, 1]`, no martingale can satisfy
both `M ≥ -f` and `𝔼[M_0] = m`; see `not_exists_martingale_initial_expectation_lt_neg_floor_zero`
and `not_exists_martingale_linear_floor_neg_one`. We formalize part (b) with
`m ∈ Set.Icc (-f 0) (g 0)` in `ville_monotonic_tight` and `ville_monotonic_main`. See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_16019

/-! ### Classic Ville's inequality -/

/-- Almost-everywhere non-negative form of Ville's maximal inequality on a probability space:
for any supermartingale `M` with `∀ n, 0 ≤ᵐ[P] M n` and any positive threshold `0 < C`,
`P.real {ω | ∃ n : ℕ, C ≤ M n ω} ≤ (∫ ω, M 0 ω ∂P) / C`. -/
theorem ville_inequality_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ P) (hM_nonneg : ∀ n, 0 ≤ᵐ[P] M n) {C : ℝ} (hC : 0 < C) :
    P.real {ω | ∃ n : ℕ, C ≤ M n ω} ≤ (∫ ω, M 0 ω ∂P) / C :=
  hM.measureReal_exists_ge_le_div hM_nonneg hC

/-- Pointwise non-negative form of Ville's maximal inequality on a probability space:
for any supermartingale `M` satisfying `∀ n ω, 0 ≤ M n ω` and any positive threshold `0 < C`,
`P.real {ω | ∃ n : ℕ, C ≤ M n ω} ≤ (∫ ω, M 0 ω ∂P) / C`. -/
theorem ville_inequality {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ P) (hM_nonneg : ∀ n ω, 0 ≤ M n ω) {C : ℝ} (hC : 0 < C) :
    P.real {ω | ∃ n : ℕ, C ≤ M n ω} ≤ (∫ ω, M 0 ω ∂P) / C :=
  ville_inequality_ae hM (fun n ↦ Eventually.of_forall (hM_nonneg n)) hC

/-! ### Monotonic lower/upper curves, jump probabilities, and infinite-product survival -/

private lemma gap_pos_of_monotone {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (m n : ℕ) : 0 < g n + f m := by
  linarith [hf (Nat.zero_le m), hg (Nat.zero_le n)]

private lemma neg_floor_lt_threshold {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (m n : ℕ) : -f m < g n := by
  linarith [gap_pos_of_monotone hf hg hfg0 m n]

/-- One-step jump probability of the floor-hugger martingale from `-f n` up to `g (n + 1)` rather
than dropping to `-f (n + 1)`. -/
noncomputable def floorHuggerJumpProb (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (f (n + 1) - f n) / (g (n + 1) + f (n + 1))

theorem floorHuggerJumpProb_def (f g : ℕ → ℝ) :
    floorHuggerJumpProb f g = fun n ↦ (f (n + 1) - f n) / (g (n + 1) + f (n + 1)) := rfl

@[simp, grind =]
theorem floorHuggerJumpProb_apply (f g : ℕ → ℝ) (n : ℕ) :
    floorHuggerJumpProb f g n = (f (n + 1) - f n) / (g (n + 1) + f (n + 1)) := rfl

/-- Complement of the floor-hugger jump probability:
`1 - p_n = (g (n + 1) + f n) / (g (n + 1) + f (n + 1))`. -/
theorem one_sub_floorHuggerJumpProb {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) :
    1 - floorHuggerJumpProb f g n = (g (n + 1) + f n) / (g (n + 1) + f (n + 1)) := by
  have hden : g (n + 1) + f (n + 1) ≠ 0 := (gap_pos_of_monotone hf hg hfg0 (n + 1) (n + 1)).ne'
  rw [floorHuggerJumpProb_apply]
  field_simp
  ring

/-- Non-negativity of `floorHuggerJumpProb` under `Monotone f`, `Monotone g`, and `-f 0 < g 0`. -/
theorem floorHuggerJumpProb_nonneg {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) : 0 ≤ floorHuggerJumpProb f g n :=
  div_nonneg (sub_nonneg.mpr (hf (Nat.le_succ n)))
    (gap_pos_of_monotone hf hg hfg0 (n + 1) (n + 1)).le

/-- Strict upper bound `floorHuggerJumpProb f g n < 1` under `Monotone f`, `Monotone g`, and
`-f 0 < g 0`. -/
theorem floorHuggerJumpProb_lt_one {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) : floorHuggerJumpProb f g n < 1 := by
  have hpos : 0 < 1 - floorHuggerJumpProb f g n := by
    rw [one_sub_floorHuggerJumpProb hf hg hfg0 n]
    exact div_pos (gap_pos_of_monotone hf hg hfg0 n (n + 1))
      (gap_pos_of_monotone hf hg hfg0 (n + 1) (n + 1))
  linarith

/-- Under `Monotone f`, `Monotone g`, and `-f 0 < g 0`, the jump probability lies in `[0, 1]` and
is strictly less than `1`. -/
theorem floorHuggerJumpProb_mem_Icc {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) :
    floorHuggerJumpProb f g n ∈ Set.Icc 0 1 ∧ floorHuggerJumpProb f g n < 1 :=
  ⟨⟨floorHuggerJumpProb_nonneg hf hg hfg0 n, (floorHuggerJumpProb_lt_one hf hg hfg0 n).le⟩,
    floorHuggerJumpProb_lt_one hf hg hfg0 n⟩

/-- Strict positivity of `1 - floorHuggerJumpProb f g n`. -/
theorem one_sub_floorHuggerJumpProb_pos {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) : 0 < 1 - floorHuggerJumpProb f g n := by
  linarith [floorHuggerJumpProb_lt_one hf hg hfg0 n]

/-- Membership of `1 - floorHuggerJumpProb f g n` in `[0, 1]`. -/
theorem one_sub_floorHuggerJumpProb_mem_Icc {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) : 1 - floorHuggerJumpProb f g n ∈ Set.Icc 0 1 :=
  ⟨(one_sub_floorHuggerJumpProb_pos hf hg hfg0 n).le,
    sub_le_self 1 (floorHuggerJumpProb_nonneg hf hg hfg0 n)⟩

/-- Martingale balance equation characterizing `floorHuggerJumpProb`: starting from `-f n`, jumping
to `g (n + 1)` with probability `p_n` and to `-f (n + 1)` with probability `1 - p_n` preserves
mean `-f n`. -/
theorem floorHuggerJumpProb_martingale_eq {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) :
    -f n =
      floorHuggerJumpProb f g n * g (n + 1) -
        (1 - floorHuggerJumpProb f g n) * f (n + 1) := by
  have hden : g (n + 1) + f (n + 1) ≠ 0 := (gap_pos_of_monotone hf hg hfg0 (n + 1) (n + 1)).ne'
  rw [floorHuggerJumpProb_apply]
  field_simp
  ring

/-- Zero-mean increment form of the floor-hugger martingale balance equation. -/
theorem floorHuggerJumpProb_increment_eq_zero {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) :
    floorHuggerJumpProb f g n * (g (n + 1) + f n) +
        (1 - floorHuggerJumpProb f g n) * (-f (n + 1) + f n) = 0 := by
  linarith [floorHuggerJumpProb_martingale_eq hf hg hfg0 n]

private lemma finset_prod_le_one {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc 0 1) (s : Finset ℕ) :
    ∏ k ∈ s, a k ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ ih =>
    rw [Finset.prod_cons]
    exact (mul_le_mul (ha k).2 ih (Finset.prod_nonneg fun i _ ↦ (ha i).1) zero_le_one).trans_eq
      (one_mul 1)

private theorem prod_subset_le_of_mem_Icc {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc 0 1)
    {s t : Finset ℕ} (hst : s ⊆ t) : ∏ k ∈ t, a k ≤ ∏ k ∈ s, a k := by
  rw [← Finset.prod_sdiff hst]
  exact (mul_le_mul_of_nonneg_right (finset_prod_le_one ha (t \ s))
    (Finset.prod_nonneg fun k _ ↦ (ha k).1)).trans_eq (one_mul _)

/-- Any sequence `a : ℕ → ℝ` taking values in `[0, 1]` has an unconditional infinite product in `ℝ`
equal to `⨅ s : Finset ℕ, ∏ k ∈ s, a k` (including when the partial products decay to `0`). -/
private theorem hasProd_iInf_finset_of_mem_Icc {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc 0 1) :
    HasProd a (⨅ s : Finset ℕ, ∏ k ∈ s, a k) :=
  tendsto_atTop_ciInf (fun _ _ hst ↦ prod_subset_le_of_mem_Icc ha hst)
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ Finset.prod_nonneg fun k _ ↦ (ha k).1⟩

private theorem multipliable_of_mem_Icc {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc 0 1) :
    Multipliable a :=
  (hasProd_iInf_finset_of_mem_Icc ha).multipliable

private theorem tprod_eq_iInf_prod_range_of_mem_Icc {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc 0 1) :
    (∏' k : ℕ, a k) = ⨅ N : ℕ, ∏ k ∈ Finset.range N, a k :=
  tendsto_nhds_unique (multipliable_of_mem_Icc ha).tendsto_prod_tprod_nat <|
    tendsto_atTop_ciInf (fun _ _ hij ↦ prod_subset_le_of_mem_Icc ha (Finset.range_mono hij))
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ Finset.prod_nonneg fun k _ ↦ (ha k).1⟩

private theorem tprod_mem_Icc_of_mem_Icc {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc 0 1) :
    (∏' k : ℕ, a k) ∈ Set.Icc 0 1 :=
  ⟨tprod_nonneg fun k ↦ (ha k).1,
    (multipliable_of_mem_Icc ha).tprod_le_of_prod_range_le fun N ↦
      finset_prod_le_one ha (Finset.range N)⟩

/-- Infinite-product survival factor `s(n) = ∏_{t = n}^∞ (1 - p_t)` representing the probability
that the floor-hugger martingale never reaches the threshold `g` when starting on the floor `-f(n)`
at time `n`. -/
noncomputable def floorHuggerSurvival (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏' t : ℕ, (1 - floorHuggerJumpProb f g (n + t))

theorem floorHuggerSurvival_def (f g : ℕ → ℝ) (n : ℕ) :
    floorHuggerSurvival f g n = ∏' t : ℕ, (1 - floorHuggerJumpProb f g (n + t)) := rfl

/-- Unconditional multipliability in `ℝ` of the survival factors `t ↦ 1 - p_{n + t}` under
`Monotone f`, `Monotone g`, and `-f 0 < g 0`. -/
theorem multipliable_one_sub_floorHuggerJumpProb {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) :
    Multipliable (fun t : ℕ ↦ 1 - floorHuggerJumpProb f g (n + t)) :=
  multipliable_of_mem_Icc fun t ↦ one_sub_floorHuggerJumpProb_mem_Icc hf hg hfg0 (n + t)

/-- The finite partial products `∏ k ∈ Finset.range N, (1 - p_{n + k})` converge to
`floorHuggerSurvival f g n` as `N → ∞`. -/
theorem tendsto_prod_range_floorHuggerSurvival {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - floorHuggerJumpProb f g (n + k)))
      atTop (𝓝 (floorHuggerSurvival f g n)) :=
  (multipliable_one_sub_floorHuggerJumpProb hf hg hfg0 n).tendsto_prod_tprod_nat

/-- Infimum characterization of `floorHuggerSurvival`: `s(n)` equals the infimum over `N : ℕ` of
its finite partial products. -/
theorem floorHuggerSurvival_eq_iInf_prod_range {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) :
    floorHuggerSurvival f g n =
      ⨅ N : ℕ, ∏ k ∈ Finset.range N, (1 - floorHuggerJumpProb f g (n + k)) :=
  tprod_eq_iInf_prod_range_of_mem_Icc fun t ↦
    one_sub_floorHuggerJumpProb_mem_Icc hf hg hfg0 (n + t)

/-- The survival factor `floorHuggerSurvival f g n` lies in `[0, 1]`. -/
theorem floorHuggerSurvival_mem_Icc {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) : floorHuggerSurvival f g n ∈ Set.Icc 0 1 :=
  tprod_mem_Icc_of_mem_Icc fun t ↦ one_sub_floorHuggerJumpProb_mem_Icc hf hg hfg0 (n + t)

/-- One-step product recurrence for `floorHuggerSurvival`:
`s(n) = (1 - floorHuggerJumpProb f g n) * s(n + 1)`. -/
theorem floorHuggerSurvival_recurrence {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) :
    floorHuggerSurvival f g n =
      (1 - floorHuggerJumpProb f g n) * floorHuggerSurvival f g (n + 1) := by
  have hshift : (fun t : ℕ ↦ 1 - floorHuggerJumpProb f g (n + (t + 1))) =
      (fun t : ℕ ↦ 1 - floorHuggerJumpProb f g (n + 1 + t)) := by
    ext t; rw [Nat.add_assoc, Nat.add_comm 1 t, ← Nat.add_assoc]
  have hmult : Multipliable (fun t : ℕ ↦ 1 - floorHuggerJumpProb f g (n + (t + 1))) :=
    hshift ▸ multipliable_one_sub_floorHuggerJumpProb hf hg hfg0 (n + 1)
  rw [floorHuggerSurvival_def, tprod_eq_zero_mul' hmult, Nat.add_zero, hshift,
    ← floorHuggerSurvival_def]

/-- Multi-step factorization of `floorHuggerSurvival` at `0`:
`s(0) = (∏ k ∈ Finset.range n, (1 - p_k)) * s(n)`. -/
theorem floorHuggerSurvival_zero_eq_prod_range_mul {f g : ℕ → ℝ} (hf : Monotone f)
    (hg : Monotone g) (hfg0 : -f 0 < g 0) (n : ℕ) :
    floorHuggerSurvival f g 0 =
      (∏ k ∈ Finset.range n, (1 - floorHuggerJumpProb f g k)) * floorHuggerSurvival f g n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ih, floorHuggerSurvival_recurrence hf hg hfg0 k, Finset.prod_range_succ, mul_assoc]

/-- `floorHuggerSurvival f g` is non-decreasing in the starting index `n`. -/
theorem monotone_floorHuggerSurvival {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) : Monotone (floorHuggerSurvival f g) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [floorHuggerSurvival_recurrence hf hg hfg0 n]
  exact (mul_le_mul_of_nonneg_right (one_sub_floorHuggerJumpProb_mem_Icc hf hg hfg0 n).2
    (floorHuggerSurvival_mem_Icc hf hg hfg0 (n + 1)).1).trans_eq (one_mul _)

/-- Explicit infinite-product representation of `s(0)` in terms of `f` and `g`:
`floorHuggerSurvival f g 0 = ∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1))`. -/
theorem floorHuggerSurvival_zero_eq_tprod {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) :
    floorHuggerSurvival f g 0 = ∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1)) := by
  rw [floorHuggerSurvival_def]
  refine tprod_congr fun n ↦ ?_
  rw [Nat.zero_add, one_sub_floorHuggerJumpProb hf hg hfg0 n]

/-! ### Auxiliary non-negative supermartingale `K_n` and monotonic Ville upper bound -/

/-- Auxiliary transformed process `K_n(ω) = 1 - ((g n - M n ω) / (g n + f n)) * s(n)` turning a
supermartingale `M` bounded below by `-f` into a non-negative supermartingale that reaches `1`
whenever `M_n ≥ g(n)`. -/
noncomputable def villeAuxProcess {Ω : Type*} (f g : ℕ → ℝ) (M : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  1 - (g n - M n ω) / (g n + f n) * floorHuggerSurvival f g n

theorem villeAuxProcess_def {Ω : Type*} (f g : ℕ → ℝ) (M : ℕ → Ω → ℝ) :
    villeAuxProcess f g M =
      fun n ω ↦ 1 - (g n - M n ω) / (g n + f n) * floorHuggerSurvival f g n := rfl

@[simp, grind =]
theorem villeAuxProcess_apply {Ω : Type*} (f g : ℕ → ℝ) (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    villeAuxProcess f g M n ω =
      1 - (g n - M n ω) / (g n + f n) * floorHuggerSurvival f g n := rfl

/-- Pointwise non-negativity of the auxiliary expression whenever `-f n ≤ x`. -/
theorem villeAuxProcess_val_nonneg {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) {x : ℝ} (hx : -f n ≤ x) :
    0 ≤ 1 - (g n - x) / (g n + f n) * floorHuggerSurvival f g n := by
  have hden : 0 < g n + f n := gap_pos_of_monotone hf hg hfg0 n n
  have hs := floorHuggerSurvival_mem_Icc hf hg hfg0 n
  have hrew : 1 - (g n - x) / (g n + f n) * floorHuggerSurvival f g n =
      (1 - floorHuggerSurvival f g n) + (x + f n) / (g n + f n) * floorHuggerSurvival f g n := by
    have hne : g n + f n ≠ 0 := hden.ne'
    field_simp
    ring
  rw [hrew]
  exact add_nonneg (sub_nonneg.mpr hs.2) (mul_nonneg (div_nonneg (by linarith) hden.le) hs.1)

/-- Pointwise non-negativity of `villeAuxProcess f g M` when `∀ n ω, -f n ≤ M n ω`. -/
theorem villeAuxProcess_nonneg {Ω : Type*} {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) {M : ℕ → Ω → ℝ} (hM_low : ∀ n ω, -f n ≤ M n ω) (n : ℕ) (ω : Ω) :
    0 ≤ villeAuxProcess f g M n ω :=
  villeAuxProcess_val_nonneg hf hg hfg0 n (hM_low n ω)

/-- Almost-everywhere non-negativity of `villeAuxProcess f g M` when
`∀ n, (fun _ ↦ -f n) ≤ᵐ[P] M n`. -/
theorem villeAuxProcess_ae_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g) (hfg0 : -f 0 < g 0)
    {M : ℕ → Ω → ℝ} (hM_low : ∀ n, (fun _ ↦ -f n) ≤ᵐ[P] M n) (n : ℕ) :
    0 ≤ᵐ[P] villeAuxProcess f g M n := by
  filter_upwards [hM_low n] with ω hω using villeAuxProcess_val_nonneg hf hg hfg0 n hω

/-- Whenever `g n ≤ M n ω`, the auxiliary process satisfies `1 ≤ villeAuxProcess f g M n ω`. -/
theorem one_le_villeAuxProcess_of_ge_threshold {Ω : Type*} {f g : ℕ → ℝ} (hf : Monotone f)
    (hg : Monotone g) (hfg0 : -f 0 < g 0) {M : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} (hge : g n ≤ M n ω) :
    1 ≤ villeAuxProcess f g M n ω := by
  have hden : 0 < g n + f n := gap_pos_of_monotone hf hg hfg0 n n
  have hs : 0 ≤ floorHuggerSurvival f g n := (floorHuggerSurvival_mem_Icc hf hg hfg0 n).1
  have hrew : villeAuxProcess f g M n ω =
      1 + (M n ω - g n) / (g n + f n) * floorHuggerSurvival f g n := by
    rw [villeAuxProcess_apply]; ring
  rw [hrew]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hge) hden.le) hs)

private theorem villeAuxProcess_step_le {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) {x : ℝ} (hx : -f n ≤ x) :
    1 - (g (n + 1) - x) / (g (n + 1) + f (n + 1)) * floorHuggerSurvival f g (n + 1) ≤
      1 - (g n - x) / (g n + f n) * floorHuggerSurvival f g n := by
  have hden_n : 0 < g n + f n := gap_pos_of_monotone hf hg hfg0 n n
  have hden_n1 : 0 < g (n + 1) + f n := gap_pos_of_monotone hf hg hfg0 n (n + 1)
  have hden_succ : 0 < g (n + 1) + f (n + 1) := gap_pos_of_monotone hf hg hfg0 (n + 1) (n + 1)
  have hrec : floorHuggerSurvival f g n =
      (g (n + 1) + f n) / (g (n + 1) + f (n + 1)) * floorHuggerSurvival f g (n + 1) := by
    rw [floorHuggerSurvival_recurrence hf hg hfg0 n, one_sub_floorHuggerJumpProb hf hg hfg0 n]
  have hstep1 :
      (g (n + 1) - x) / (g (n + 1) + f (n + 1)) * floorHuggerSurvival f g (n + 1) =
        (g (n + 1) - x) / (g (n + 1) + f n) * floorHuggerSurvival f g n := by
    rw [hrec]
    have hne1 : g (n + 1) + f n ≠ 0 := hden_n1.ne'
    have hne2 : g (n + 1) + f (n + 1) ≠ 0 := hden_succ.ne'
    field_simp
  rw [hstep1]
  have hdiv_le : (x + f n) / (g (n + 1) + f n) ≤ (x + f n) / (g n + f n) :=
    div_le_div_of_nonneg_left (by linarith) hden_n (add_le_add_left (hg (Nat.le_succ n)) (f n))
  have hfrac_ge : (g n - x) / (g n + f n) ≤ (g (n + 1) - x) / (g (n + 1) + f n) := by
    have eq1 : (g n - x) / (g n + f n) = 1 - (x + f n) / (g n + f n) := by
      have hne : g n + f n ≠ 0 := hden_n.ne'; field_simp; ring
    have eq2 : (g (n + 1) - x) / (g (n + 1) + f n) = 1 - (x + f n) / (g (n + 1) + f n) := by
      have hne : g (n + 1) + f n ≠ 0 := hden_n1.ne'; field_simp; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hfrac_ge (floorHuggerSurvival_mem_Icc hf hg hfg0 n).1
  linarith

/-- Almost-everywhere lower-bound version: if `M` is a supermartingale on a finite measure space
satisfying `∀ n, (fun _ ↦ -f n) ≤ᵐ[P] M n`, then `villeAuxProcess f g M` is a supermartingale. -/
theorem supermartingale_villeAuxProcess_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n, (fun _ ↦ -f n) ≤ᵐ[P] M n) :
    Supermartingale (villeAuxProcess f g M) ℱ P := by
  let a : ℕ → ℝ := fun n ↦ 1 - g n / (g n + f n) * floorHuggerSurvival f g n
  let b : ℕ → ℝ := fun n ↦ floorHuggerSurvival f g n / (g n + f n)
  have hlin (n : ℕ) : villeAuxProcess f g M n = fun ω ↦ a n + b n * M n ω := by
    ext ω; simp only [villeAuxProcess_apply, a, b]; ring
  have hadp : StronglyAdapted ℱ (villeAuxProcess f g M) := fun n ↦ by
    rw [hlin n]; exact stronglyMeasurable_const.add ((hM.stronglyAdapted n).const_mul (b n))
  have hint (n : ℕ) : Integrable (villeAuxProcess f g M n) P := by
    rw [hlin n]; exact (integrable_const (a n)).add ((hM.integrable n).const_mul (b n))
  refine supermartingale_of_setIntegral_succ_le hadp hint fun n s hs ↦ ?_
  have hb_nonneg : 0 ≤ b (n + 1) :=
    div_nonneg (floorHuggerSurvival_mem_Icc hf hg hfg0 (n + 1)).1
      (gap_pos_of_monotone hf hg hfg0 (n + 1) (n + 1)).le
  have hint_const : IntegrableOn (fun _ : Ω ↦ a (n + 1)) s P :=
    (integrable_const (a (n + 1))).integrableOn
  have hint_M_succ : IntegrableOn (M (n + 1)) s P := (hM.integrable (n + 1)).integrableOn
  have hint_M_n : IntegrableOn (M n) s P := (hM.integrable n).integrableOn
  have hrew_mid : (fun ω ↦ 1 - (g (n + 1) - M n ω) / (g (n + 1) + f (n + 1)) *
      floorHuggerSurvival f g (n + 1)) = fun ω ↦ a (n + 1) + b (n + 1) * M n ω := by
    ext ω; simp only [a, b]; ring
  calc ∫ ω in s, villeAuxProcess f g M (n + 1) ω ∂P
      = (∫ _ in s, a (n + 1) ∂P) + b (n + 1) * ∫ ω in s, M (n + 1) ω ∂P := by
        rw [hlin (n + 1), integral_add hint_const (hint_M_succ.const_mul (b (n + 1))),
          integral_const_mul]
    _ ≤ (∫ _ in s, a (n + 1) ∂P) + b (n + 1) * ∫ ω in s, M n ω ∂P :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left (hM.setIntegral_le (Nat.le_succ n) hs) hb_nonneg) _
    _ = ∫ ω in s, (1 - (g (n + 1) - M n ω) / (g (n + 1) + f (n + 1)) *
          floorHuggerSurvival f g (n + 1)) ∂P := by
        rw [hrew_mid, integral_add hint_const (hint_M_n.const_mul (b (n + 1))), integral_const_mul]
    _ ≤ ∫ ω in s, villeAuxProcess f g M n ω ∂P := by
        refine setIntegral_mono_ae ?_ (hint n).integrableOn ?_
        · rw [hrew_mid]; exact hint_const.add (hint_M_n.const_mul (b (n + 1)))
        · filter_upwards [hM_low n] with ω hω using villeAuxProcess_step_le hf hg hfg0 n hω

/-- If `M` is a supermartingale on a finite measure space bounded below pointwise by
`∀ n ω, -f n ≤ M n ω`, then `villeAuxProcess f g M` is a supermartingale. -/
theorem supermartingale_villeAuxProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n ω, -f n ≤ M n ω) :
    Supermartingale (villeAuxProcess f g M) ℱ P :=
  supermartingale_villeAuxProcess_ae hf hg hfg0 hM (fun n ↦ Eventually.of_forall (hM_low n))

/-- Initial expectation of `villeAuxProcess` on a probability space. -/
theorem integral_villeAuxProcess_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ → Ω → ℝ} (hM0 : Integrable (M 0) P) (f g : ℕ → ℝ) :
    ∫ ω, villeAuxProcess f g M 0 ω ∂P =
      1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) * floorHuggerSurvival f g 0 := by
  let a0 : ℝ := 1 - g 0 / (g 0 + f 0) * floorHuggerSurvival f g 0
  let b0 : ℝ := floorHuggerSurvival f g 0 / (g 0 + f 0)
  have hfun : villeAuxProcess f g M 0 = fun ω ↦ a0 + b0 * M 0 ω := by
    ext ω; simp only [villeAuxProcess_apply, a0, b0]; ring
  rw [hfun, integral_add (integrable_const a0) (hM0.const_mul b0), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  simp only [a0, b0]; ring

/-- Almost-everywhere lower-bound version of the generalized Ville inequality for monotonic lower
bounds and thresholds (requiring neither pointwise lower bounds nor an upper cap on `𝔼[M_0]`). -/
theorem ville_monotonic_upper_bound_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℕ → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfg0 : -f 0 < g 0)
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hM_low : ∀ n, (fun _ ↦ -f n) ≤ᵐ[P] M n) :
    P.real {ω | ∃ n : ℕ, g n ≤ M n ω} ≤
      1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
        ∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1)) := by
  have hK : Supermartingale (villeAuxProcess f g M) ℱ P :=
    supermartingale_villeAuxProcess_ae hf hg hfg0 hM hM_low
  have hK_nn : ∀ n, 0 ≤ᵐ[P] villeAuxProcess f g M n :=
    villeAuxProcess_ae_nonneg hf hg hfg0 hM_low
  have hsub : {ω | ∃ n : ℕ, g n ≤ M n ω} ⊆ {ω | ∃ n : ℕ, 1 ≤ villeAuxProcess f g M n ω} :=
    fun ω ⟨n, hn⟩ ↦ ⟨n, one_le_villeAuxProcess_of_ge_threshold hf hg hfg0 hn⟩
  calc P.real {ω | ∃ n : ℕ, g n ≤ M n ω}
      ≤ P.real {ω | ∃ n : ℕ, 1 ≤ villeAuxProcess f g M n ω} := measureReal_mono hsub
    _ ≤ (∫ ω, villeAuxProcess f g M 0 ω ∂P) / 1 := ville_inequality_ae hK hK_nn zero_lt_one
    _ = 1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
          ∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1)) := by
        rw [div_one, integral_villeAuxProcess_zero (hM.integrable 0) f g,
          floorHuggerSurvival_zero_eq_tprod hf hg hfg0]

/-- **Generalized Ville inequality (monotonic lower bound and threshold, hypothesis-minimal)**:
for non-decreasing `f, g : ℕ → ℝ` with `-f 0 < g 0` and any supermartingale `M` satisfying
`∀ n ω, -f n ≤ M n ω`, the infinite-horizon crossing probability `P.real {ω | ∃ n, g n ≤ M n ω}`
is bounded by `1 - (g 0 - ∫ M 0) / (g 0 + f 0) * ∏' n, (g (n + 1) + f n) / (g (n + 1) + f (n + 1))`.
Note that `-f 0 ≤ ∫ ω, M 0 ω ∂P` holds automatically, and when `∫ ω, M 0 ω ∂P > g 0` the right-hand
side exceeds `1`, so no restriction `∫ ω, M 0 ω ∂P ∈ Set.Icc (-f 0) (g 0)` is required. -/
theorem ville_monotonic_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℕ → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfg0 : -f 0 < g 0)
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hM_low : ∀ n ω, -f n ≤ M n ω) :
    P.real {ω | ∃ n : ℕ, g n ≤ M n ω} ≤
      1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
        ∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1)) :=
  ville_monotonic_upper_bound_ae hf hg hfg0 hM (fun n ↦ Eventually.of_forall (hM_low n))

/-- On a probability space, any integrable process `M` with `∀ ω, -f 0 ≤ M 0 ω` automatically
satisfies `-f 0 ≤ ∫ ω, M 0 ω ∂P`. -/
theorem integral_zero_ge_neg_floor {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → ℝ} {M : ℕ → Ω → ℝ}
    (hM0_int : Integrable (M 0) P) (hM0_low : ∀ ω, -f 0 ≤ M 0 ω) :
    -f 0 ≤ ∫ ω, M 0 ω ∂P := by
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono (integrable_const (-f 0)) hM0_int hM0_low

/-- Whenever `m ∈ Set.Icc (-f 0) (g 0)`, the monotonic Ville right-hand side lies in `[0, 1]`. -/
theorem ville_monotonic_rhs_mem_Icc {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) {m : ℝ} (hm : m ∈ Set.Icc (-f 0) (g 0)) :
    1 - (g 0 - m) / (g 0 + f 0) *
        (∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1))) ∈ Set.Icc 0 1 := by
  rw [← floorHuggerSurvival_zero_eq_tprod hf hg hfg0]
  have hden : 0 < g 0 + f 0 := gap_pos_of_monotone hf hg hfg0 0 0
  have hs := floorHuggerSurvival_mem_Icc hf hg hfg0 0
  have hdiv_nonneg : 0 ≤ (g 0 - m) / (g 0 + f 0) := div_nonneg (sub_nonneg.mpr hm.2) hden.le
  have hdiv_le_one : (g 0 - m) / (g 0 + f 0) ≤ 1 := (div_le_one hden).mpr (by linarith [hm.1])
  have hprod_le_one : (g 0 - m) / (g 0 + f 0) * floorHuggerSurvival f g 0 ≤ 1 :=
    (mul_le_mul hdiv_le_one hs.2 hs.1 zero_le_one).trans_eq (one_mul 1)
  exact ⟨sub_nonneg.mpr hprod_le_one, sub_le_self 1 (mul_nonneg hdiv_nonneg hs.1)⟩

/-- **Generalized Ville inequality with `[0, 1]`-range certificate**: under the initial-expectation
hypothesis `(∫ ω, M 0 ω ∂P) ∈ Set.Icc (-f 0) (g 0)`, the crossing probability is bounded by the
monotonic Ville formula and that formula lies in `[0, 1]`. -/
theorem ville_monotonic_upper_bound_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℕ → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfg0 : -f 0 < g 0)
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hM_low : ∀ n ω, -f n ≤ M n ω)
    (hM0 : (∫ ω, M 0 ω ∂P) ∈ Set.Icc (-f 0) (g 0)) :
    P.real {ω | ∃ n : ℕ, g n ≤ M n ω} ≤
        1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
          (∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1))) ∧
      1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
          (∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1))) ∈ Set.Icc 0 1 :=
  ⟨ville_monotonic_upper_bound hf hg hfg0 hM hM_low, ville_monotonic_rhs_mem_Icc hf hg hfg0 hM0⟩

/-! ### Recovery of classic Ville's inequality for `f = 0` and `g = C` -/

/-- For constant floor `f = 0` and constant threshold `g = C`, the survival factor `s(n)` is `1`. -/
theorem floorHuggerSurvival_const_zero (C : ℝ) (n : ℕ) :
    floorHuggerSurvival (fun _ ↦ 0) (fun _ ↦ C) n = 1 := by
  rw [floorHuggerSurvival_def]
  have h1 : (fun t : ℕ ↦ 1 - floorHuggerJumpProb (fun _ ↦ 0) (fun _ ↦ C) (n + t)) =
      fun _ ↦ (1 : ℝ) := by ext _; simp
  rw [h1, tprod_one]

/-- Specializing the monotonic Ville right-hand side to `f = 0` and `g = C` (`0 < C`) simplifies
algebraically to `m / C`. -/
theorem ville_monotonic_rhs_const_zero_eq_div {C : ℝ} (hC : 0 < C) (m : ℝ) :
    1 - (C - m) / (C + 0) * (∏' _ : ℕ, (C + 0) / (C + 0)) = m / C := by
  have hne : C ≠ 0 := hC.ne'
  have hprod : (∏' _ : ℕ, (C + 0) / (C + 0)) = 1 := by
    have h1 : (fun _ : ℕ ↦ (C + 0) / (C + 0)) = fun _ ↦ (1 : ℝ) := by
      ext _; rw [add_zero, div_self hne]
    rw [h1, tprod_one]
  rw [hprod, mul_one, add_zero]
  field_simp
  ring

/-- Recovery of classic Ville's inequality by specializing `ville_monotonic_upper_bound` to
constant `f(n) = 0` and `g(n) = C` (`0 < C`). -/
theorem ville_inequality_of_ville_monotonic {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ P) (hM_nonneg : ∀ n ω, 0 ≤ M n ω) {C : ℝ} (hC : 0 < C) :
    P.real {ω | ∃ n : ℕ, C ≤ M n ω} ≤ (∫ ω, M 0 ω ∂P) / C := by
  have hbound := ville_monotonic_upper_bound (f := fun _ ↦ 0) (g := fun _ ↦ C)
    monotone_const monotone_const (by simpa using hC) hM (by simpa using hM_nonneg)
  rwa [ville_monotonic_rhs_const_zero_eq_div hC (∫ ω, M 0 ω ∂P)] at hbound

/-! ### Floor-hugger martingale on `ℕ → Bool` and tightness -/

/-- Probability of starting at `g 0` (rather than `-f 0`) at time `0` so that the floor-hugger
martingale has initial expectation `m`. -/
noncomputable def floorHuggerInitProb (f g : ℕ → ℝ) (m : ℝ) : ℝ :=
  (m + f 0) / (g 0 + f 0)

theorem floorHuggerInitProb_def (f g : ℕ → ℝ) (m : ℝ) :
    floorHuggerInitProb f g m = (m + f 0) / (g 0 + f 0) := rfl

@[simp, grind =]
theorem floorHuggerInitProb_apply (f g : ℕ → ℝ) (m : ℝ) :
    floorHuggerInitProb f g m = (m + f 0) / (g 0 + f 0) := rfl

/-- Complement of `floorHuggerInitProb`: `1 - p_0 = (g 0 - m) / (g 0 + f 0)`. -/
theorem one_sub_floorHuggerInitProb {f g : ℕ → ℝ} (hfg0 : -f 0 < g 0) (m : ℝ) :
    1 - floorHuggerInitProb f g m = (g 0 - m) / (g 0 + f 0) := by
  have hden : g 0 + f 0 ≠ 0 := by linarith
  rw [floorHuggerInitProb_apply]; field_simp; ring

/-- When `-f 0 < g 0` and `m ∈ Set.Icc (-f 0) (g 0)`, `floorHuggerInitProb f g m ∈ Set.Icc 0 1`. -/
theorem floorHuggerInitProb_mem_Icc {f g : ℕ → ℝ} (hfg0 : -f 0 < g 0) {m : ℝ}
    (hm : m ∈ Set.Icc (-f 0) (g 0)) : floorHuggerInitProb f g m ∈ Set.Icc 0 1 := by
  have hden : 0 < g 0 + f 0 := by linarith
  exact ⟨div_nonneg (by linarith [hm.1]) hden.le, (div_le_one hden).mpr (by linarith [hm.2])⟩

/-- Initial expectation identity: `p_0 * g 0 + (1 - p_0) * (-f 0) = m`. -/
theorem floorHuggerInitProb_expectation_eq {f g : ℕ → ℝ} (hfg0 : -f 0 < g 0) (m : ℝ) :
    floorHuggerInitProb f g m * g 0 + (1 - floorHuggerInitProb f g m) * (-f 0) = m := by
  have hden : g 0 + f 0 ≠ 0 := by linarith
  rw [floorHuggerInitProb_apply]; field_simp; ring

private lemma max_zero_min_one_of_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    max 0 (min 1 p) = p := by
  rw [min_eq_right hp.2, max_eq_right hp.1]

/-- Coordinate Bernoulli distributions on `Bool` for the floor-hugger probability space:
coordinate `0` has `true`-probability `floorHuggerInitProb f g m` and coordinate `k + 1` has
`true`-probability `floorHuggerJumpProb f g k`. -/
noncomputable def floorHuggerCoordMeasure (f g : ℕ → ℝ) (m : ℝ) : ℕ → Measure Bool
  | 0 => bernoulliMeasure true false
      ⟨max 0 (min 1 (floorHuggerInitProb f g m)), le_max_left 0 _,
        max_le zero_le_one (min_le_left 1 _)⟩
  | k + 1 => bernoulliMeasure true false
      ⟨max 0 (min 1 (floorHuggerJumpProb f g k)), le_max_left 0 _,
        max_le zero_le_one (min_le_left 1 _)⟩

instance instIsProbabilityMeasureFloorHuggerCoordMeasure (f g : ℕ → ℝ) (m : ℝ) (i : ℕ) :
    IsProbabilityMeasure (floorHuggerCoordMeasure f g m i) := by
  cases i <;> unfold floorHuggerCoordMeasure <;> infer_instance

/-- Infinite-product probability measure on `ℕ → Bool` driving the floor-hugger martingale. -/
noncomputable def floorHuggerMeasure (f g : ℕ → ℝ) (m : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (floorHuggerCoordMeasure f g m)

theorem floorHuggerMeasure_def (f g : ℕ → ℝ) (m : ℝ) :
    floorHuggerMeasure f g m = Measure.infinitePi (floorHuggerCoordMeasure f g m) := rfl

instance instIsProbabilityMeasureFloorHuggerMeasure (f g : ℕ → ℝ) (m : ℝ) :
    IsProbabilityMeasure (floorHuggerMeasure f g m) := by
  rw [floorHuggerMeasure_def]; infer_instance

/-- Natural coordinate filtration `(ℱ_n)_{n ≥ 0}` on `ℕ → Bool`, where `ℱ_n` is generated by the
coordinates `0, …, n`. -/
def floorHuggerFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  Filtration.piLE

theorem floorHuggerFiltration_def :
    floorHuggerFiltration = Filtration.piLE (X := fun _ : ℕ ↦ Bool) := rfl

/-- Boolean indicator of whether the trajectory `ω : ℕ → Bool` is still hugging the floor `-f(n)`
at time `n` (i.e. `ω i = false` for all `i ≤ n`). -/
def floorHuggerAlive : ℕ → (ℕ → Bool) → Bool
  | 0, ω => !ω 0
  | n + 1, ω => if floorHuggerAlive n ω then !ω (n + 1) else false

@[simp, grind =]
theorem floorHuggerAlive_zero (ω : ℕ → Bool) : floorHuggerAlive 0 ω = !ω 0 := rfl

@[simp, grind =]
theorem floorHuggerAlive_succ (n : ℕ) (ω : ℕ → Bool) :
    floorHuggerAlive (n + 1) ω = if floorHuggerAlive n ω then !ω (n + 1) else false := rfl

/-- `floorHuggerAlive n ω = true` if and only if `ω i = false` for every `i ≤ n`. -/
theorem floorHuggerAlive_eq_true_iff (n : ℕ) (ω : ℕ → Bool) :
    floorHuggerAlive n ω = true ↔ ∀ i ≤ n, ω i = false := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [floorHuggerAlive_succ]
    by_cases hk : floorHuggerAlive k ω = true
    · simp only [hk, ↓reduceIte, Bool.not_eq_true']
      refine ⟨fun h1 i hi ↦ ?_, fun hall ↦ hall (k + 1) le_rfl⟩
      rcases Nat.of_le_succ hi with hik | rfl
      · exact (ih.mp hk) i hik
      · exact h1
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, false_iff]
      exact fun hall ↦ hk (ih.mpr fun i hi ↦ hall i (Nat.le_succ_of_le hi))

/-- **Floor-hugger martingale** on `ℕ → Bool`: starts at `g 0` if `ω 0 = true` and `-f 0` if
`ω 0 = false`; while still hugging the floor at step `n`, jumps to `g (n + 1)` if
`ω (n + 1) = true` (and freezes there forever) or drops to `-f (n + 1)` if `ω (n + 1) = false`. -/
def floorHuggerMartingale (f g : ℕ → ℝ) : ℕ → (ℕ → Bool) → ℝ
  | 0, ω => if ω 0 then g 0 else -f 0
  | n + 1, ω =>
      if floorHuggerAlive n ω then
        if ω (n + 1) then g (n + 1) else -f (n + 1)
      else
        floorHuggerMartingale f g n ω

@[simp, grind =]
theorem floorHuggerMartingale_zero (f g : ℕ → ℝ) (ω : ℕ → Bool) :
    floorHuggerMartingale f g 0 ω = if ω 0 then g 0 else -f 0 := rfl

@[simp, grind =]
theorem floorHuggerMartingale_succ (f g : ℕ → ℝ) (n : ℕ) (ω : ℕ → Bool) :
    floorHuggerMartingale f g (n + 1) ω =
      if floorHuggerAlive n ω then
        if ω (n + 1) then g (n + 1) else -f (n + 1)
      else
        floorHuggerMartingale f g n ω := rfl

/-- State dichotomy for `floorHuggerMartingale`: at time `n`, either `floorHuggerAlive n ω = true`
and `M_n(ω) = -f n`, or `floorHuggerAlive n ω = false` and `M_n(ω) = g k` for some `k ≤ n`. -/
theorem floorHuggerMartingale_dichotomy (f g : ℕ → ℝ) (n : ℕ) (ω : ℕ → Bool) :
    (floorHuggerAlive n ω = true ∧ floorHuggerMartingale f g n ω = -f n) ∨
      (floorHuggerAlive n ω = false ∧ ∃ k ≤ n, floorHuggerMartingale f g n ω = g k) := by
  induction n with
  | zero =>
    cases h0 : ω 0
    · exact Or.inl ⟨by simp [h0], by simp [h0]⟩
    · exact Or.inr ⟨by simp [h0], 0, le_rfl, by simp [h0]⟩
  | succ n ih =>
    rcases ih with ⟨halive, _⟩ | ⟨hdead, k, hkn, hval⟩
    · cases h1 : ω (n + 1)
      · exact Or.inl ⟨by simp [halive, h1], by simp [halive, h1]⟩
      · exact Or.inr ⟨by simp [halive, h1], n + 1, le_rfl, by simp [halive, h1]⟩
    · exact Or.inr ⟨by simp [hdead], k, Nat.le_succ_of_le hkn, by simp [hdead, hval]⟩

theorem floorHuggerMartingale_eq_neg_floor_of_alive (f g : ℕ → ℝ) {n : ℕ} {ω : ℕ → Bool}
    (h : floorHuggerAlive n ω = true) : floorHuggerMartingale f g n ω = -f n := by
  rcases floorHuggerMartingale_dichotomy f g n ω with ⟨_, hval⟩ | ⟨hdead, _⟩
  · exact hval
  · rw [h] at hdead; cases hdead

/-- Exact characterization of the floor-hugging state: `floorHuggerMartingale f g n ω = -f n` if
and only if `floorHuggerAlive n ω = true`. -/
theorem floorHuggerMartingale_eq_neg_floor_iff {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) (ω : ℕ → Bool) :
    floorHuggerMartingale f g n ω = -f n ↔ floorHuggerAlive n ω = true := by
  refine ⟨fun heq ↦ ?_, floorHuggerMartingale_eq_neg_floor_of_alive f g⟩
  rcases floorHuggerMartingale_dichotomy f g n ω with ⟨halive, _⟩ | ⟨_, k, _, hgk⟩
  · exact halive
  · exfalso; linarith [neg_floor_lt_threshold hf hg hfg0 n k, heq.symm.trans hgk]

/-- Pointwise lower bound: `floorHuggerMartingale f g` stays above `-f` at all times `n : ℕ` and
all sample paths `ω : ℕ → Bool`. -/
theorem floorHuggerMartingale_ge_neg_floor {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (n : ℕ) (ω : ℕ → Bool) :
    -f n ≤ floorHuggerMartingale f g n ω := by
  rcases floorHuggerMartingale_dichotomy f g n ω with ⟨_, hval⟩ | ⟨_, k, _, hgk⟩
  · exact hval.ge
  · exact (neg_floor_lt_threshold hf hg hfg0 n k).le.trans_eq hgk.symm

/-- Increment identity for `floorHuggerMartingale`: `M_{n+1} - M_n` vanishes off the `ℱ_n`-event
`{ω | floorHuggerAlive n ω = true}` and equals `(if ω (n + 1) then g (n + 1) else -f (n + 1)) + f n`
on that event. -/
theorem floorHuggerMartingale_sub_succ (f g : ℕ → ℝ) (n : ℕ) (ω : ℕ → Bool) :
    floorHuggerMartingale f g (n + 1) ω - floorHuggerMartingale f g n ω =
      {ω' | floorHuggerAlive n ω' = true}.indicator
        (fun ω' ↦ (if ω' (n + 1) then g (n + 1) else -f (n + 1)) + f n) ω := by
  by_cases halive : floorHuggerAlive n ω = true
  · have hmem : ω ∈ {ω' : ℕ → Bool | floorHuggerAlive n ω' = true} := halive
    rw [Set.indicator_of_mem hmem, floorHuggerMartingale_succ, ite_eq_left halive,
      floorHuggerMartingale_eq_neg_floor_of_alive f g halive]
    ring
  · have hnot : ω ∉ {ω' : ℕ → Bool | floorHuggerAlive n ω' = true} := halive
    rw [Set.indicator_of_notMem hnot, floorHuggerMartingale_succ, ite_eq_right halive, sub_self]

private theorem measurable_coord_floorHuggerFiltration {i n : ℕ} (hi : i ≤ n) :
    Measurable[floorHuggerFiltration n] (fun ω : ℕ → Bool ↦ ω i) :=
  (measurable_pi_apply (⟨i, hi⟩ : Set.Iic n)).comp
    (@Measurable.of_comap_le (ℕ → Bool) ((j : Set.Iic n) → Bool)
      (floorHuggerFiltration n) MeasurableSpace.pi (Preorder.restrictLe n) le_rfl)

private theorem measurableSet_floorHuggerAlive (n : ℕ) :
    MeasurableSet[floorHuggerFiltration n] {ω : ℕ → Bool | floorHuggerAlive n ω = true} := by
  have heq : {ω : ℕ → Bool | floorHuggerAlive n ω = true} =
      ⋂ i ∈ Finset.Iic n, {ω : ℕ → Bool | ω i = false} := by
    ext ω; simp [floorHuggerAlive_eq_true_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun i hi ↦
    measurableSet_eq_fun (measurable_coord_floorHuggerFiltration (Finset.mem_Iic.mp hi))
      measurable_const

/-- `floorHuggerMartingale f g` is strongly adapted to `floorHuggerFiltration`. -/
theorem stronglyAdapted_floorHuggerMartingale (f g : ℕ → ℝ) :
    StronglyAdapted floorHuggerFiltration (floorHuggerMartingale f g) := by
  intro n
  induction n with
  | zero =>
    have hm0 : MeasurableSet[floorHuggerFiltration 0] {ω : ℕ → Bool | ω 0 = true} :=
      measurableSet_eq_fun (measurable_coord_floorHuggerFiltration le_rfl) measurable_const
    exact stronglyMeasurable_const.ite hm0 stronglyMeasurable_const
  | succ k ih =>
    have halive : MeasurableSet[floorHuggerFiltration (k + 1)]
        {ω : ℕ → Bool | floorHuggerAlive k ω = true} :=
      floorHuggerFiltration.mono (Nat.le_succ k) _ (measurableSet_floorHuggerAlive k)
    have hm_succ : MeasurableSet[floorHuggerFiltration (k + 1)]
        {ω : ℕ → Bool | ω (k + 1) = true} :=
      measurableSet_eq_fun (measurable_coord_floorHuggerFiltration le_rfl) measurable_const
    exact (stronglyMeasurable_const.ite hm_succ stronglyMeasurable_const).ite halive
      (ih.mono (floorHuggerFiltration.mono (Nat.le_succ k)))

/-- Integrability of `floorHuggerMartingale f g n` under every finite measure on `ℕ → Bool`. -/
theorem integrable_floorHuggerMartingale {P : Measure (ℕ → Bool)} [IsFiniteMeasure P]
    (f g : ℕ → ℝ) (n : ℕ) : Integrable (floorHuggerMartingale f g n) P := by
  induction n with
  | zero =>
    have hm0 : MeasurableSet {ω : ℕ → Bool | ω 0 = true} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have hfun : floorHuggerMartingale f g 0 =
        Set.piecewise {ω : ℕ → Bool | ω 0 = true} (fun _ ↦ g 0) (fun _ ↦ -f 0) := by
      ext ω; simp [Set.piecewise]
    rw [hfun]
    exact Integrable.piecewise hm0.nullMeasurableSet (integrable_const (g 0))
      (integrable_const (-f 0))
  | succ k ih =>
    have halive : MeasurableSet {ω : ℕ → Bool | floorHuggerAlive k ω = true} :=
      floorHuggerFiltration.le k _ (measurableSet_floorHuggerAlive k)
    have hm_succ : MeasurableSet {ω : ℕ → Bool | ω (k + 1) = true} :=
      measurableSet_eq_fun (measurable_pi_apply (k + 1)) measurable_const
    have hjump_int : Integrable
        (fun ω : ℕ → Bool ↦ if ω (k + 1) then g (k + 1) else -f (k + 1)) P := by
      have hj : (fun ω : ℕ → Bool ↦ if ω (k + 1) then g (k + 1) else -f (k + 1)) =
          Set.piecewise {ω : ℕ → Bool | ω (k + 1) = true}
            (fun _ ↦ g (k + 1)) (fun _ ↦ -f (k + 1)) := by ext ω; simp [Set.piecewise]
      rw [hj]
      exact Integrable.piecewise hm_succ.nullMeasurableSet (integrable_const _)
        (integrable_const _)
    have hfun : floorHuggerMartingale f g (k + 1) =
        Set.piecewise {ω : ℕ → Bool | floorHuggerAlive k ω = true}
          (fun ω ↦ if ω (k + 1) then g (k + 1) else -f (k + 1))
          (floorHuggerMartingale f g k) := by ext ω; simp [Set.piecewise]
    rw [hfun]
    exact Integrable.piecewise halive.nullMeasurableSet hjump_int.integrableOn ih.integrableOn

private theorem indep_floorHuggerFiltration_coord_succ (f g : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    Indep (floorHuggerFiltration n)
      (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (n + 1)) inferInstance)
      (floorHuggerMeasure f g m) := by
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) ↦ ω i) (floorHuggerMeasure f g m) :=
    iIndepFun_infinitePi (P := floorHuggerCoordMeasure f g m) (X := fun _ b ↦ b)
      (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Set.Iic n) ({n + 1} : Set ℕ) := by
    rw [Set.disjoint_singleton_right, Set.mem_Iic]; omega
  have hset := hind.indepFun_set (Set.Iic n) ({n + 1} : Set ℕ) hdisj (fun _ ↦ measurable_pi_apply _)
  have hcomp := hset.comp measurable_id
    (measurable_pi_apply (⟨n + 1, Set.mem_singleton (n + 1)⟩ : ({n + 1} : Set ℕ)))
  exact (IndepFun_iff_Indep (Preorder.restrictLe n) (fun ω : ℕ → Bool ↦ ω (n + 1))
    (floorHuggerMeasure f g m)).mp hcomp

/-- Initial expectation of `floorHuggerMartingale`: when `m ∈ Set.Icc (-f 0) (g 0)`,
`∫ ω, floorHuggerMartingale f g 0 ω ∂(floorHuggerMeasure f g m) = m`. -/
theorem integral_floorHuggerMartingale_zero {f g : ℕ → ℝ} (hfg0 : -f 0 < g 0) {m : ℝ}
    (hm : m ∈ Set.Icc (-f 0) (g 0)) :
    ∫ ω, floorHuggerMartingale f g 0 ω ∂(floorHuggerMeasure f g m) = m := by
  let φ : Bool → ℝ := fun b ↦ if b then g 0 else -f 0
  have hmap : (floorHuggerMeasure f g m).map (fun ω : ℕ → Bool ↦ ω 0) =
      floorHuggerCoordMeasure f g m 0 :=
    Measure.infinitePi_map_eval (floorHuggerCoordMeasure f g m) 0
  have hφ_meas : AEStronglyMeasurable φ
      ((floorHuggerMeasure f g m).map (fun ω : ℕ → Bool ↦ ω 0)) :=
    (Measurable.of_discrete (f := φ)).aestronglyMeasurable
  calc ∫ ω, floorHuggerMartingale f g 0 ω ∂(floorHuggerMeasure f g m)
      = ∫ ω, φ (ω 0) ∂(floorHuggerMeasure f g m) := rfl
    _ = ∫ b, φ b ∂((floorHuggerMeasure f g m).map (fun ω : ℕ → Bool ↦ ω 0)) :=
        (integral_map (measurable_pi_apply 0).aemeasurable hφ_meas).symm
    _ = ∫ b, φ b ∂(floorHuggerCoordMeasure f g m 0) := by rw [hmap]
    _ = m := by
        unfold floorHuggerCoordMeasure
        rw [integral_bernoulliMeasure]
        simp only [max_zero_min_one_of_mem (floorHuggerInitProb_mem_Icc hfg0 hm),
          φ, ↓reduceIte, smul_eq_mul]
        exact floorHuggerInitProb_expectation_eq hfg0 m

/-- **Martingale property of the floor-hugger process**: under `Monotone f`, `Monotone g`, and
`-f 0 < g 0`, `floorHuggerMartingale f g` is a martingale with respect to `floorHuggerFiltration`
and `floorHuggerMeasure f g m` for every `m : ℝ`. -/
theorem martingale_floorHuggerMartingale {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (m : ℝ) :
    Martingale (floorHuggerMartingale f g) floorHuggerFiltration (floorHuggerMeasure f g m) := by
  let P := floorHuggerMeasure f g m
  refine martingale_of_setIntegral_eq_succ (stronglyAdapted_floorHuggerMartingale f g)
    (integrable_floorHuggerMartingale f g) fun n s hs ↦ ?_
  let A : Set (ℕ → Bool) := {ω | floorHuggerAlive n ω = true}
  have hA_filt : MeasurableSet[floorHuggerFiltration n] A := measurableSet_floorHuggerAlive n
  have hA_meas : MeasurableSet A := floorHuggerFiltration.le n A hA_filt
  let ψ : Bool → ℝ := fun b ↦ (if b then g (n + 1) else -f (n + 1)) + f n
  have hψ_int_zero : ∫ ω, ψ (ω (n + 1)) ∂P = 0 := by
    have hmap : P.map (fun ω : ℕ → Bool ↦ ω (n + 1)) = floorHuggerCoordMeasure f g m (n + 1) :=
      Measure.infinitePi_map_eval (floorHuggerCoordMeasure f g m) (n + 1)
    have hψ_meas : AEStronglyMeasurable ψ (P.map (fun ω : ℕ → Bool ↦ ω (n + 1))) :=
      (Measurable.of_discrete (f := ψ)).aestronglyMeasurable
    rw [← integral_map (measurable_pi_apply (n + 1)).aemeasurable hψ_meas, hmap]
    unfold floorHuggerCoordMeasure
    rw [integral_bernoulliMeasure]
    simp only [max_zero_min_one_of_mem (floorHuggerJumpProb_mem_Icc hf hg hfg0 n).1, ψ, ↓reduceIte,
      smul_eq_mul]
    exact floorHuggerJumpProb_increment_eq_zero hf hg hfg0 n
  have hind := indep_floorHuggerFiltration_coord_succ f g m n
  have hset_zero : ∫ ω in s ∩ A, ψ (ω (n + 1)) ∂P = 0 := by
    rw [hind.setIntegral_eq_mul (floorHuggerFiltration.le n)
      (measurable_pi_apply (n + 1)).aemeasurable (hs.inter hA_filt)
      (Measurable.of_discrete (f := ψ)).aestronglyMeasurable, hψ_int_zero, mul_zero]
  have hsub_zero : ∫ ω in s,
      (floorHuggerMartingale f g (n + 1) ω - floorHuggerMartingale f g n ω) ∂P = 0 := by
    simp_rw [floorHuggerMartingale_sub_succ]
    change ∫ ω in s, A.indicator (fun ω' ↦ ψ (ω' (n + 1))) ω ∂P = 0
    rw [setIntegral_indicator hA_meas, ← hset_zero]
  rw [integral_sub (integrable_floorHuggerMartingale f g (n + 1)).integrableOn
    (integrable_floorHuggerMartingale f g n).integrableOn] at hsub_zero
  linarith

/-- Supermartingale corollary for `floorHuggerMartingale`. -/
theorem supermartingale_floorHuggerMartingale {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (m : ℝ) :
    Supermartingale (floorHuggerMartingale f g) floorHuggerFiltration
      (floorHuggerMeasure f g m) :=
  (martingale_floorHuggerMartingale hf hg hfg0 m).supermartingale

/-- Exact trajectory characterization of threshold crossing for `floorHuggerMartingale`: a path
`ω : ℕ → Bool` reaches `g n ≤ M_n(ω)` at some time `n` if and only if it is not the all-`false`
path (equivalently, `∃ i : ℕ, ω i = true`). -/
theorem exists_ge_floorHuggerMartingale_iff {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) (ω : ℕ → Bool) :
    (∃ n : ℕ, g n ≤ floorHuggerMartingale f g n ω) ↔ ¬ (∀ i : ℕ, ω i = false) := by
  classical
  refine ⟨fun ⟨n, hn⟩ hall ↦ ?_, fun hnot ↦ ?_⟩
  · have halive : floorHuggerAlive n ω = true :=
      (floorHuggerAlive_eq_true_iff n ω).mpr fun i _ ↦ hall i
    rw [floorHuggerMartingale_eq_neg_floor_of_alive f g halive] at hn
    exact (neg_floor_lt_threshold hf hg hfg0 n n).not_ge hn
  · push Not at hnot
    obtain ⟨i0, hi0⟩ := hnot
    have hex : ∃ i : ℕ, ω i = true := ⟨i0, Bool.eq_true_of_not_eq_false hi0⟩
    have hk_true : ω (Nat.find hex) = true := Nat.find_spec hex
    cases hk_eq : Nat.find hex with
    | zero =>
      rw [hk_eq] at hk_true; exact ⟨0, by simp [hk_true]⟩
    | succ j =>
      have halive_j : floorHuggerAlive j ω = true :=
        (floorHuggerAlive_eq_true_iff j ω).mpr fun i hij ↦ by
          have hlt : i < Nat.find hex := by omega
          exact Bool.eq_false_iff.mpr (Nat.find_min hex hlt)
      rw [hk_eq] at hk_true
      exact ⟨j + 1, by simp [halive_j, hk_true]⟩

/-- Real measure of the finite survival cylinder `{ω | floorHuggerAlive n ω = true}` under
`floorHuggerMeasure f g m`. -/
theorem measureReal_floorHuggerAlive {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) {m : ℝ} (hm : m ∈ Set.Icc (-f 0) (g 0)) (n : ℕ) :
    (floorHuggerMeasure f g m).real {ω | floorHuggerAlive n ω = true} =
      (g 0 - m) / (g 0 + f 0) * ∏ k ∈ Finset.range n, (1 - floorHuggerJumpProb f g k) := by
  let μ := floorHuggerCoordMeasure f g m
  have hset : {ω : ℕ → Bool | floorHuggerAlive n ω = true} =
      (Finset.range (n + 1) : Set ℕ).pi (fun _ ↦ ({false} : Set Bool)) := by
    ext ω; simp [floorHuggerAlive_eq_true_iff]
  have hmeas_pi : (floorHuggerMeasure f g m)
      ((Finset.range (n + 1) : Set ℕ).pi (fun _ ↦ ({false} : Set Bool))) =
        ∏ i ∈ Finset.range (n + 1), μ i {false} :=
    Measure.infinitePi_pi μ (fun _ _ ↦ measurableSet_singleton false)
  have h0_false : (μ 0).real {false} = (g 0 - m) / (g 0 + f 0) := by
    dsimp only [μ, floorHuggerCoordMeasure]
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) (Set.mem_singleton false)]
    simp only [max_zero_min_one_of_mem (floorHuggerInitProb_mem_Icc hfg0 hm)]
    exact one_sub_floorHuggerInitProb hfg0 m
  have hsucc_false (k : ℕ) : (μ (k + 1)).real {false} = 1 - floorHuggerJumpProb f g k := by
    dsimp only [μ, floorHuggerCoordMeasure]
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) (Set.mem_singleton false)]
    simp only [max_zero_min_one_of_mem (floorHuggerJumpProb_mem_Icc hf hg hfg0 k).1]
  rw [hset, measureReal_def, hmeas_pi, ENNReal.toReal_prod, Finset.prod_range_succ']
  simp_rw [← measureReal_def, h0_false, hsucc_false, mul_comm]

/-- Real measure of the infinite survival event `{ω | ∀ i : ℕ, ω i = false}` under
`floorHuggerMeasure f g m`. -/
theorem measureReal_forall_coord_false {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) {m : ℝ} (hm : m ∈ Set.Icc (-f 0) (g 0)) :
    (floorHuggerMeasure f g m).real {ω : ℕ → Bool | ∀ i : ℕ, ω i = false} =
      (g 0 - m) / (g 0 + f 0) * floorHuggerSurvival f g 0 := by
  let E : ℕ → Set (ℕ → Bool) := fun n ↦ {ω | floorHuggerAlive n ω = true}
  have hE_meas (n : ℕ) : NullMeasurableSet (E n) (floorHuggerMeasure f g m) :=
    (floorHuggerFiltration.le n _ (measurableSet_floorHuggerAlive n)).nullMeasurableSet
  have hE_anti : Antitone E := fun _ j hij ω hω ↦ by
    rw [Set.mem_ofPred_eq, floorHuggerAlive_eq_true_iff] at hω ⊢
    exact fun k hk ↦ hω k (hk.trans hij)
  have hInter : (⋂ n : ℕ, E n) = {ω : ℕ → Bool | ∀ i : ℕ, ω i = false} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, floorHuggerAlive_eq_true_iff, E]
    exact ⟨fun h i ↦ h i i le_rfl, fun h _ i _ ↦ h i⟩
  have htend_meas :=
    tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top (floorHuggerMeasure f g m) _⟩
  have htend_lhs : Tendsto (fun n : ℕ ↦ (floorHuggerMeasure f g m).real (E n)) atTop
      (𝓝 ((floorHuggerMeasure f g m).real {ω : ℕ → Bool | ∀ i : ℕ, ω i = false})) := by
    rw [← hInter]; simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend_meas
  have htend_rhs : Tendsto (fun n : ℕ ↦ (floorHuggerMeasure f g m).real (E n)) atTop
      (𝓝 ((g 0 - m) / (g 0 + f 0) * floorHuggerSurvival f g 0)) := by
    simp_rw [E, measureReal_floorHuggerAlive hf hg hfg0 hm]
    have h0 := tendsto_prod_range_floorHuggerSurvival hf hg hfg0 0
    simp_rw [Nat.zero_add] at h0
    exact h0.const_mul ((g 0 - m) / (g 0 + f 0))
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Conditional survival probability interpretation of `floorHuggerSurvival`: whenever `m < g 0`
(so `{ω | M_n(ω) = -f n}` has strictly positive probability, including `m = -f 0`), the conditional
probability of staying on the floor for all `t ≥ n` given `M_n = -f n` equals `s(n)`. -/
theorem floorHuggerSurvival_eq_condProb {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) {m : ℝ} (hm_low : -f 0 ≤ m) (hm_lt : m < g 0) (n : ℕ) :
    (floorHuggerMeasure f g m).real
        {ω | ∀ t ≥ n, floorHuggerMartingale f g t ω = -f t} /
      (floorHuggerMeasure f g m).real
        {ω | floorHuggerMartingale f g n ω = -f n} =
      floorHuggerSurvival f g n := by
  have hm : m ∈ Set.Icc (-f 0) (g 0) := ⟨hm_low, hm_lt.le⟩
  have h_denom_set : {ω | floorHuggerMartingale f g n ω = -f n} =
      {ω | floorHuggerAlive n ω = true} := by
    ext ω; exact floorHuggerMartingale_eq_neg_floor_iff hf hg hfg0 n ω
  have h_num_set : {ω | ∀ t ≥ n, floorHuggerMartingale f g t ω = -f t} =
      {ω : ℕ → Bool | ∀ i : ℕ, ω i = false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, floorHuggerMartingale_eq_neg_floor_iff hf hg hfg0,
      floorHuggerAlive_eq_true_iff]
    refine ⟨fun h i ↦ ?_, fun h _ _ k _ ↦ h k⟩
    by_cases hin : i ≤ n
    · exact h n le_rfl i hin
    · exact h i (Nat.le_of_not_le hin) i le_rfl
  rw [h_num_set, h_denom_set, measureReal_forall_coord_false hf hg hfg0 hm,
    measureReal_floorHuggerAlive hf hg hfg0 hm n,
    floorHuggerSurvival_zero_eq_prod_range_mul hf hg hfg0 n]
  have h_init_pos : 0 < (g 0 - m) / (g 0 + f 0) :=
    div_pos (sub_pos.mpr hm_lt) (gap_pos_of_monotone hf hg hfg0 0 0)
  have h_prod_pos : 0 < ∏ k ∈ Finset.range n, (1 - floorHuggerJumpProb f g k) :=
    Finset.prod_pos fun k _ ↦ one_sub_floorHuggerJumpProb_pos hf hg hfg0 k
  have h_ne : (g 0 - m) / (g 0 + f 0) *
      ∏ k ∈ Finset.range n, (1 - floorHuggerJumpProb f g k) ≠ 0 :=
    (mul_pos h_init_pos h_prod_pos).ne'
  rw [← mul_assoc, mul_div_cancel_left₀ _ h_ne]

/-- **Exact threshold-crossing probability of `floorHuggerMartingale`**: for any `m ∈ [-f 0, g 0]`,
`floorHuggerMartingale f g` achieves exact equality in the monotonic Ville upper bound. -/
theorem measureReal_exists_ge_floorHuggerMartingale {f g : ℕ → ℝ} (hf : Monotone f)
    (hg : Monotone g) (hfg0 : -f 0 < g 0) {m : ℝ} (hm : m ∈ Set.Icc (-f 0) (g 0)) :
    (floorHuggerMeasure f g m).real {ω | ∃ n : ℕ, g n ≤ floorHuggerMartingale f g n ω} =
      1 - (g 0 - m) / (g 0 + f 0) *
        ∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1)) := by
  let S : Set (ℕ → Bool) := {ω | ∀ i : ℕ, ω i = false}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ⋂ i : ℕ, {ω : ℕ → Bool | ω i = false} := by ext ω; simp [S]
    rw [hS_eq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hcompl : {ω | ∃ n : ℕ, g n ≤ floorHuggerMartingale f g n ω} = Sᶜ := by
    ext ω; exact exists_ge_floorHuggerMartingale_iff hf hg hfg0 ω
  rw [hcompl, probReal_compl_eq_one_sub hS_meas, measureReal_forall_coord_false hf hg hfg0 hm,
    floorHuggerSurvival_zero_eq_tprod hf hg hfg0]

/-- **Tightness of the monotonic Ville bound**: for any non-decreasing `f, g : ℕ → ℝ` with
`-f 0 < g 0` and any `m ∈ Set.Icc (-f 0) (g 0)`, there exists a filtered probability space and a
martingale `M` bounded below by `-f` with `∫ ω, M 0 ω ∂P = m` attaining exact equality in the
monotonic Ville upper bound. -/
theorem ville_monotonic_tight {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) {m : ℝ} (hm : m ∈ Set.Icc (-f 0) (g 0)) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ),
      Martingale M ℱ P ∧
      (∀ n ω, -f n ≤ M n ω) ∧
      ∫ ω, M 0 ω ∂P = m ∧
      P.real {ω | ∃ n : ℕ, g n ≤ M n ω} =
        1 - (g 0 - m) / (g 0 + f 0) *
          ∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1)) :=
  ⟨ℕ → Bool, inferInstance, floorHuggerMeasure f g m, inferInstance, floorHuggerFiltration,
    floorHuggerMartingale f g, martingale_floorHuggerMartingale hf hg hfg0 m,
    floorHuggerMartingale_ge_neg_floor hf hg hfg0, integral_floorHuggerMartingale_zero hfg0 hm,
    measureReal_exists_ge_floorHuggerMartingale hf hg hfg0 hm⟩

/-! ### Sharpness of `m ∈ [-f(0), g(0)]` and counterexample to unbound `n` -/

/-- No martingale `M` on any probability space can simultaneously satisfy `∀ k ω, -f k ≤ M k ω` and
have initial expectation `∫ ω, M 0 ω ∂P = m` strictly below `-f 0`. -/
theorem not_exists_martingale_initial_expectation_lt_neg_floor_zero {f : ℕ → ℝ} {m : ℝ}
    (hm : m < -f 0) :
    ¬ ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ),
        Martingale M ℱ P ∧ (∀ k ω, -f k ≤ M k ω) ∧ ∫ ω, M 0 ω ∂P = m := by
  rintro ⟨Ω, mΩ, P, _, ℱ, M, hM, hlow, hint⟩
  linarith [integral_zero_ge_neg_floor (hM.integrable 0) (hlow 0)]

/-- Concrete witness confirming that in `m ∈ [-f(n), g(n)]` the index `n` must be `0`: for
`f(k) = k` and `g(k) = 1` (both monotone with `-f(0) = 0 < 1 = g(0)`), taking `n = 1` and
`m = -1 ∈ [-f(1), g(1)] = [-1, 1]` admits no martingale `M` on any probability space satisfying
`∀ k ω, -f k ≤ M k ω` and `∫ ω, M 0 ω ∂P = -1`. -/
theorem not_exists_martingale_linear_floor_neg_one :
    Monotone (fun k : ℕ ↦ (k : ℝ)) ∧ Monotone (fun _ : ℕ ↦ (1 : ℝ)) ∧
      -((0 : ℕ) : ℝ) < (1 : ℝ) ∧ (-1 : ℝ) ∈ Set.Icc (-((1 : ℕ) : ℝ)) (1 : ℝ) ∧
      ¬ ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ),
          Martingale M ℱ P ∧ (∀ k : ℕ, ∀ ω, -(k : ℝ) ≤ M k ω) ∧ ∫ ω, M 0 ω ∂P = -1 :=
  ⟨Nat.mono_cast, monotone_const, by norm_num, by norm_num,
    not_exists_martingale_initial_expectation_lt_neg_floor_zero (f := fun k : ℕ ↦ (k : ℝ))
      (m := -1) (by norm_num)⟩

/-! ### Combined main theorem and non-constant closed-form benchmarks -/

/-- **Main characterization of Ville's inequality for monotonic lower bounds and thresholds**:
for non-decreasing sequences `f, g : ℕ → ℝ` with `-f 0 < g 0`:
1. Every supermartingale `M` on a filtered probability space satisfying `∀ n ω, -f n ≤ M n ω`
   obeys `P.real {ω | ∃ n, g n ≤ M n ω} ≤ 1 - (g 0 - ∫ M 0) / (g 0 + f 0) * s(0)`.
2. For every `m ∈ Set.Icc (-f 0) (g 0)`, there exists a genuine martingale on a probability space
   bounded below by `-f` with initial expectation `m` achieving equality. -/
theorem ville_monotonic_main {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfg0 : -f 0 < g 0) :
    (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ),
        Supermartingale M ℱ P → (∀ n ω, -f n ≤ M n ω) →
        P.real {ω | ∃ n : ℕ, g n ≤ M n ω} ≤
          1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
            ∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1))) ∧
      (∀ m ∈ Set.Icc (-f 0) (g 0),
        ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ),
          Martingale M ℱ P ∧
          (∀ n ω, -f n ≤ M n ω) ∧
          ∫ ω, M 0 ω ∂P = m ∧
          P.real {ω | ∃ n : ℕ, g n ≤ M n ω} =
            1 - (g 0 - m) / (g 0 + f 0) *
              ∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1))) :=
  ⟨fun _ _ _ _ hM hM_low ↦ ville_monotonic_upper_bound hf hg hfg0 hM hM_low,
    fun _ hm ↦ ville_monotonic_tight hf hg hfg0 hm⟩

/-- Quadratic benchmark threshold `g(n) = (n + 1)^2 - n` (`= n^2 + n + 1`) paired with the linear
floor `f(n) = n`. -/
def quadraticBenchmarkThreshold (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 - (n : ℝ)

@[simp, grind =]
theorem quadraticBenchmarkThreshold_apply (n : ℕ) :
    quadraticBenchmarkThreshold n = ((n : ℝ) + 1) ^ 2 - (n : ℝ) := rfl

theorem strictMono_quadraticBenchmarkThreshold : StrictMono quadraticBenchmarkThreshold := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  simp only [quadraticBenchmarkThreshold_apply, Nat.cast_add, Nat.cast_one]
  nlinarith

/-- Exact telescoping evaluation of `floorHuggerSurvival` at `0` for the non-constant quadratic
pair `f(n) = n`, `g(n) = (n + 1)^2 - n`: the infinite product evaluates to `1 / 2`. -/
theorem quadratic_example_survival_eq_half :
    (∏' n : ℕ, (quadraticBenchmarkThreshold (n + 1) + (n : ℝ)) /
        (quadraticBenchmarkThreshold (n + 1) + ((n + 1 : ℕ) : ℝ))) = 1 / 2 := by
  let f : ℕ → ℝ := Nat.cast
  let g : ℕ → ℝ := quadraticBenchmarkThreshold
  have hf : Monotone f := Nat.mono_cast
  have hg : Monotone g := strictMono_quadraticBenchmarkThreshold.monotone
  have hfg0 : -f 0 < g 0 := by norm_num [f, g]
  change (∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1))) = 1 / 2
  rw [← floorHuggerSurvival_zero_eq_tprod hf hg hfg0]
  have hpart (N : ℕ) :
      (∏ k ∈ Finset.range N, (1 - floorHuggerJumpProb f g (0 + k))) =
        ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1)) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, Nat.zero_add, one_sub_floorHuggerJumpProb hf hg hfg0 N]
      simp only [f, g, quadraticBenchmarkThreshold_apply, Nat.cast_add, Nat.cast_one]
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
      have h3 : ((N : ℝ) + 1 + 1) ^ 2 ≠ 0 := by positivity
      field_simp; ring
  have htend1 := tendsto_prod_range_floorHuggerSurvival hf hg hfg0 0
  simp_rw [hpart] at htend1
  have hrew : (fun N : ℕ ↦ ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1))) =
      fun N : ℕ ↦ (1 : ℝ) / 2 + (2 * ((N : ℝ) + 1))⁻¹ := by
    ext N
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have htend_inv : Tendsto (fun N : ℕ ↦ (2 * ((N : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos)
  have htend2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
    rw [hrew]; simpa only [add_zero] using tendsto_const_nhds.add htend_inv
  exact tendsto_nhds_unique htend1 htend2

/-- Concrete non-vacuity and sharpness instantiation on the non-constant diverging sequences
`f(n) = n` and `g(n) = (n + 1)^2 - n`: every zero-mean supermartingale bounded below by `-n`
crosses `(n + 1)^2 - n` with probability at most `1 / 2`, and `floorHuggerMartingale` achieves
exact crossing probability `1 / 2`. -/
theorem ville_monotonic_quadratic_example :
    StrictMono (Nat.cast : ℕ → ℝ) ∧ StrictMono quadraticBenchmarkThreshold ∧
      -((0 : ℕ) : ℝ) < quadraticBenchmarkThreshold 0 ∧
      (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
          (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ),
          Supermartingale M ℱ P → (∀ n : ℕ, ∀ ω, -(n : ℝ) ≤ M n ω) → ∫ ω, M 0 ω ∂P = 0 →
          P.real {ω | ∃ n : ℕ, quadraticBenchmarkThreshold n ≤ M n ω} ≤ 1 / 2) ∧
      Martingale (floorHuggerMartingale Nat.cast quadraticBenchmarkThreshold)
        floorHuggerFiltration (floorHuggerMeasure Nat.cast quadraticBenchmarkThreshold 0) ∧
      (∀ n : ℕ, ∀ ω,
        -(n : ℝ) ≤ floorHuggerMartingale Nat.cast quadraticBenchmarkThreshold n ω) ∧
      ∫ ω, floorHuggerMartingale Nat.cast quadraticBenchmarkThreshold 0 ω
          ∂(floorHuggerMeasure Nat.cast quadraticBenchmarkThreshold 0) = 0 ∧
      (floorHuggerMeasure Nat.cast quadraticBenchmarkThreshold 0).real
          {ω | ∃ n : ℕ, quadraticBenchmarkThreshold n ≤
            floorHuggerMartingale Nat.cast quadraticBenchmarkThreshold n ω} = 1 / 2 := by
  have hf : Monotone (Nat.cast : ℕ → ℝ) := Nat.mono_cast
  have hg : Monotone quadraticBenchmarkThreshold := strictMono_quadraticBenchmarkThreshold.monotone
  have hfg0 : -((0 : ℕ) : ℝ) < quadraticBenchmarkThreshold 0 := by norm_num
  have hm0 : (0 : ℝ) ∈ Set.Icc (-((0 : ℕ) : ℝ)) (quadraticBenchmarkThreshold 0) := by norm_num
  refine ⟨Nat.strictMono_cast, strictMono_quadraticBenchmarkThreshold, hfg0, ?_,
    martingale_floorHuggerMartingale hf hg hfg0 0,
    floorHuggerMartingale_ge_neg_floor hf hg hfg0,
    integral_floorHuggerMartingale_zero hfg0 hm0, ?_⟩
  · intro Ω mΩ P _ ℱ M hM hlow hint0
    have hb := ville_monotonic_upper_bound hf hg hfg0 hM hlow
    rw [hint0, quadratic_example_survival_eq_half] at hb
    exact hb.trans_eq (by norm_num)
  · rw [measureReal_exists_ge_floorHuggerMartingale hf hg hfg0 hm0,
      quadratic_example_survival_eq_half]
    norm_num

/-- Diverging-floor benchmark `f(n) = n`, `g(n) = 1`: when the threshold grows more slowly than the
floor, the infinite product in `ℝ` converges to `0` (not `1`) and `floorHuggerMartingale` starting
at `0` crosses `1` with probability `1`. -/
theorem linear_floor_const_threshold_survival_eq_zero :
    (∏' n : ℕ, ((1 : ℝ) + (n : ℝ)) / ((1 : ℝ) + ((n + 1 : ℕ) : ℝ))) = 0 ∧
      (floorHuggerMeasure Nat.cast (fun _ ↦ 1) 0).real
        {ω | ∃ n : ℕ, (1 : ℝ) ≤ floorHuggerMartingale Nat.cast (fun _ ↦ 1) n ω} = 1 := by
  let f : ℕ → ℝ := Nat.cast
  let g : ℕ → ℝ := fun _ ↦ 1
  have hf : Monotone f := Nat.mono_cast
  have hg : Monotone g := monotone_const
  have hfg0 : -f 0 < g 0 := by norm_num [f, g]
  have hm0 : (0 : ℝ) ∈ Set.Icc (-f 0) (g 0) := by norm_num [f, g]
  have hpart (N : ℕ) :
      (∏ k ∈ Finset.range N, (1 - floorHuggerJumpProb f g (0 + k))) = ((N : ℝ) + 1)⁻¹ := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, Nat.zero_add, one_sub_floorHuggerJumpProb hf hg hfg0 N]
      simp only [f, g, Nat.cast_add, Nat.cast_one]
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp; ring
  have htend1 := tendsto_prod_range_floorHuggerSurvival hf hg hfg0 0
  simp_rw [hpart] at htend1
  have htend2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hs0 : floorHuggerSurvival f g 0 = 0 := tendsto_nhds_unique htend1 htend2
  have hprod : (∏' n : ℕ, (g (n + 1) + f n) / (g (n + 1) + f (n + 1))) = 0 := by
    rwa [← floorHuggerSurvival_zero_eq_tprod hf hg hfg0]
  refine ⟨hprod, ?_⟩
  rw [measureReal_exists_ge_floorHuggerMartingale hf hg hfg0 hm0, hprod]
  norm_num

end Papers.arxiv_2502_16019
