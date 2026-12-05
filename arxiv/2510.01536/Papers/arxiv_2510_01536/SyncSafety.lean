module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Heydari, Alysson Bessani, Kartik
   Nayak, "QScale: Probabilistic Chained Consensus for Moderate-Scale Systems",
   arXiv:2510.01536, https://arxiv.org/abs/2510.01536. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01536.Chernoff
public import Papers.arxiv_2510_01536.PartialSyncSafety
public import Papers.arxiv_2510_01536.Propagation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safety Analysis of QScale under Synchrony

This module formalizes Appendix F of `arXiv:2510.01536` (`main.tex:1338-1436`):

* **Lemma 3 (`lem_4TvB0G`, `main.tex:1341-1368`)**: `lem_4TvB0G` proves that when only the
  `f = ε * n` Byzantine processes become candidates to vote for a block `B`, the next leader
  receives at least `q` votes with probability at most `exp (-(δ^2 * μ / (2 + δ)))`, where
  `μ = f * pVote` and `δ = q / μ - 1` (assuming `q ≥ μ > 0`).
* **Synchrony Safety Theorem (`main.tex:1370-1436`)**:
  - `sync_safety_single_block` proves the exact single-block bound of `main.tex:1419`:
    `max (exp (-(δ^2 * μ / (2 + δ)))) ((n - 1) / (3 * (ℓ - 1) * pProp))`.
  - `thm_sync_safety_stages` proves the repaired multi-stage bound across `κ - 1` independent
    stages (`ℓ = 2, ..., κ`): `∏ ℓ, max (syncByzBound f pVote q) ((n - 1) / (3 * (ℓ - 1) * pProp))`.
  - `prod_sync_prop_bounds_eq`, `thm_sync_safety_pure_byz`, `thm_sync_safety_pure_prop`, and
    `thm_sync_safety_uniform_dominance` derive the closed-form factorial bound
    `(1 / (κ - 1)!) * ((n - 1) / (3 * pProp)) ^ (κ - 1)` in pure and uniformly dominated regimes.
  - `sync_safety_product_exponent_counterexample` and `sync_safety_max_prod_counterexample` witness
    the two algebraic discrepancies in `main.tex:1375, 1423-1434` (exponent `κ - 2` vs `κ - 1`
    and interchanging `∏ max` with `max ∏`).

## Main definitions

* `Papers.arxiv_2510_01536.syncByzBound`: Byzantine-only certification Chernoff bound.
* `Papers.arxiv_2510_01536.SyncStageMode`: choice of Case 1 (Byzantine-only candidates) vs.
  Case 2 (at least one correct candidate propagating for `3 * (ℓ - 1)` rounds).
* `Papers.arxiv_2510_01536.syncStageFailProb`: failure probability of one stage.

## Main results

* `Papers.arxiv_2510_01536.lem_4TvB0G`: Lemma 3 (`main.tex:1341-1350`).
* `Papers.arxiv_2510_01536.sync_safety_single_block`: per-block bound (`main.tex:1419`).
* `Papers.arxiv_2510_01536.thm_sync_safety_stages`,
  `Papers.arxiv_2510_01536.thm_sync_safety_pure_byz`,
  `Papers.arxiv_2510_01536.thm_sync_safety_pure_prop`,
  `Papers.arxiv_2510_01536.thm_sync_safety_uniform_dominance`.
* `Papers.arxiv_2510_01536.sync_safety_product_exponent_counterexample`,
  `Papers.arxiv_2510_01536.sync_safety_max_prod_counterexample`.
-/

public section

namespace Papers.arxiv_2510_01536

open scoped unitInterval ENNReal

/-! ### Lemma 3 (`lem_4TvB0G`, `main.tex:1341-1368`) -/

/-- Byzantine-only certification Chernoff bound `exp (-(δ^2 * μ / (2 + δ)))` where
`μ = f * pVote` and `δ = q / μ - 1` (`main.tex:1345-1349`). -/
noncomputable def syncByzBound (f : ℕ) (pVote q : ℝ) : ℝ :=
  let μ : ℝ := (f : ℝ) * pVote
  let δ : ℝ := q / μ - 1
  Real.exp (-(δ ^ 2 * μ / (2 + δ)))

/-- `syncByzBound` is strictly positive. -/
theorem syncByzBound_pos (f : ℕ) (pVote q : ℝ) : 0 < syncByzBound f pVote q := by
  unfold syncByzBound
  exact Real.exp_pos _

/-- **Lemma 3 (`lem_4TvB0G`, `main.tex:1341-1368`)**:
if only the Byzantine processes `F` (`|F| ≤ f`) become candidates to vote for a block `B`, and
`q ≥ μ > 0` where `μ = f * pVote` (`f = ε * n`), then the next leader receives at least `q` votes
with probability at most `exp (-(δ^2 * μ / (2 + δ)))` where `δ = q / μ - 1`. -/
theorem lem_4TvB0G {P : Type*} (F : Finset P) {f : ℕ}
    (hF : F.card ≤ f) (pVote : I) {q : ℝ}
    (hμPos : 0 < (f : ℝ) * (pVote : ℝ))
    (hq : (f : ℝ) * (pVote : ℝ) ≤ q) :
    ((bernoulliProduct F pVote).toOuterMeasure
        {ω | q ≤ (bernoulliCount ω : ℝ)}).toReal ≤
      syncByzBound f (pVote : ℝ) q := by
  let μ : ℝ := (f : ℝ) * (pVote : ℝ)
  let δ : ℝ := q / μ - 1
  have hmean : (Fintype.card F : ℝ) * (pVote : ℝ) ≤ μ := by
    rw [Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) pVote.2.1
  have hδ0 : 0 ≤ δ := by
    simp only [δ, sub_nonneg]
    exact (one_le_div hμPos).mpr hq
  have hμne : μ ≠ 0 := hμPos.ne'
  have hqeq : (1 + δ) * μ = q := by
    simp only [δ]
    field_simp [hμne]
    ring
  have hch := chernoff_upper_tail (ι := F) pVote hmean hδ0
  rw [hqeq] at hch
  exact hch

/-! ### Synchrony Safety Theorem (`main.tex:1370-1436`) -/

/-- The two cases for a single block stage in the synchronous safety proof (`main.tex:1406-1417`):
* `byzantineOnly`: only Byzantine processes `F` (`|F| ≤ f`) become candidates; safety fails if
  they cast at least `q` votes.
* `correctPropagates`: at least one correct process becomes a candidate (starting holder set `H₀`
  with `1 ≤ |H₀|`), and propagation over `3 * (ℓ - 1)` rounds fails to deliver `B` to all
  processes. -/
inductive SyncStageMode (P : Type*) where
  /-- Only Byzantine processes `F` are candidates. -/
  | byzantineOnly (F : Finset P)
  /-- At least one correct process holds `B` (initial holder set `H₀`). -/
  | correctPropagates (H₀ : Finset P)

/-- Validity predicate for a `SyncStageMode` under fault bound `f`: Byzantine sets have size `≤ f`
and correct-holder sets have size `≥ 1`. -/
def SyncStageMode.Valid {P : Type*} (f : ℕ) : SyncStageMode P → Prop
  | .byzantineOnly F => F.card ≤ f
  | .correctPropagates H₀ => 1 ≤ H₀.card

/-- Semantic characterization of `SyncStageMode.Valid` on `byzantineOnly`. -/
@[simp]
theorem SyncStageMode.valid_byzantineOnly {P : Type*} (f : ℕ) (F : Finset P) :
    (SyncStageMode.byzantineOnly F).Valid f ↔ F.card ≤ f :=
  Iff.rfl

/-- Semantic characterization of `SyncStageMode.Valid` on `correctPropagates`. -/
@[simp]
theorem SyncStageMode.valid_correctPropagates {P : Type*} (f : ℕ) (H₀ : Finset P) :
    (SyncStageMode.correctPropagates H₀).Valid f ↔ 1 ≤ H₀.card :=
  Iff.rfl

/-- Outcome `PMF Bool` recording whether a single stage `ℓ` (with `3 * (ℓ - 1)` propagation
rounds) suffers a safety failure under mode `m`. -/
noncomputable def syncStageOutcome {P : Type*} [Fintype P] [DecidableEq P]
    (pVote pProp : I) (q : ℝ) (ℓ : ℕ) : SyncStageMode P → PMF Bool
  | .byzantineOnly F =>
    (bernoulliProduct F pVote).map fun ω => decide (q ≤ (bernoulliCount ω : ℝ))
  | .correctPropagates H₀ =>
    ((propMarkovChain pProp ^ (3 * (ℓ - 1))) H₀).map fun H => decide (H ≠ Finset.univ)

/-- Failure probability of one stage `ℓ` in mode `m`. -/
noncomputable def syncStageFailProb {P : Type*} [Fintype P] [DecidableEq P]
    (pVote pProp : I) (q : ℝ) (ℓ : ℕ) (m : SyncStageMode P) : ℝ :=
  ((syncStageOutcome pVote pProp q ℓ m).toOuterMeasure {true}).toReal

/-- **Single-block synchrony safety bound (`main.tex:1419`)**:
for any valid stage mode `m` at stage `ℓ ≥ 2` (`3 * (ℓ - 1)` propagation rounds), the failure
probability is at most
`max (syncByzBound f pVote q) ((n - 1) / (3 * (ℓ - 1) * pProp))`. -/
theorem sync_safety_single_block {P : Type*} [Fintype P] [DecidableEq P]
    {f ℓ : ℕ} (hℓ : 2 ≤ ℓ) {m : SyncStageMode P} (hm : m.Valid f)
    {pVote pProp : I} (hpPropPos : 0 < (pProp : ℝ))
    {q : ℝ} (hμPos : 0 < (f : ℝ) * (pVote : ℝ)) (hq : (f : ℝ) * (pVote : ℝ) ≤ q) :
    syncStageFailProb pVote pProp q ℓ m ≤
      max (syncByzBound f (pVote : ℝ) q)
        (((Fintype.card P - 1 : ℕ) : ℝ) / (3 * ((ℓ - 1 : ℕ) : ℝ) * (pProp : ℝ))) := by
  classical
  cases m with
  | byzantineOnly F =>
    have hF : F.card ≤ f := hm
    refine le_trans ?_ (le_max_left _ _)
    unfold syncStageFailProb syncStageOutcome
    rw [PMF.toOuterMeasure_map_apply]
    have hev :
        (fun ω : F → Bool => decide (q ≤ (bernoulliCount ω : ℝ))) ⁻¹' {true} =
          {ω | q ≤ (bernoulliCount ω : ℝ)} := by
      ext ω
      simp
    rw [hev]
    exact lem_4TvB0G F hF pVote hμPos hq
  | correctPropagates H₀ =>
    have hH₀ : 1 ≤ H₀.card := hm
    refine le_trans ?_ (le_max_right _ _)
    unfold syncStageFailProb syncStageOutcome
    rw [PMF.toOuterMeasure_map_apply]
    have hev :
        (fun H : Finset P => decide (H ≠ Finset.univ)) ⁻¹' {true} =
          ({H : Finset P | H = Finset.univ}ᶜ) := by
      ext H
      simp
    rw [hev]
    have hk : 1 ≤ 3 * (ℓ - 1) := by omega
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      ((propMarkovChain pProp ^ (3 * (ℓ - 1))) H₀) {H : Finset P | H = Finset.univ}
    have hall := thm_all_receive hpPropPos hk hH₀
    have hfail1 :
        (((propMarkovChain pProp ^ (3 * (ℓ - 1))) H₀).toOuterMeasure
            ({H : Finset P | H = Finset.univ}ᶜ)).toReal ≤
          ((Fintype.card P - H₀.card : ℕ) : ℝ) /
            (((3 * (ℓ - 1) : ℕ) : ℝ) * (H₀.card : ℝ) * (pProp : ℝ)) := by
      linarith [hall.1, hall.2]
    have hnum : ((Fintype.card P - H₀.card : ℕ) : ℝ) ≤ ((Fintype.card P - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left hH₀ (Fintype.card P)
    have hdenPos : 0 < 3 * ((ℓ - 1 : ℕ) : ℝ) * (pProp : ℝ) := by
      have hℓPos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < ℓ - 1 by omega)
      positivity
    have hdenLe :
        3 * ((ℓ - 1 : ℕ) : ℝ) * (pProp : ℝ) ≤
          ((3 * (ℓ - 1) : ℕ) : ℝ) * (H₀.card : ℝ) * (pProp : ℝ) := by
      have hH₀R : (1 : ℝ) ≤ (H₀.card : ℝ) := by exact_mod_cast hH₀
      push_cast
      nlinarith [hpPropPos, show (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) by
        exact_mod_cast (show 0 < ℓ - 1 by omega)]
    exact hfail1.trans (div_le_div₀ (Nat.cast_nonneg _) hnum hdenPos hdenLe)

/-- **Repaired Synchrony Safety Theorem (`main.tex:1370-1436`)**:
for `κ ≥ 2` and `κ - 1` independent stages `m : Fin (κ - 1)` (representing
`ℓ = m.1 + 2 ∈ {2, ..., κ}`) with valid stage modes `modes m`, the probability that all `κ - 1`
stages fail simultaneously is at most
`∏ m : Fin (κ - 1), max (syncByzBound f pVote q) ((n - 1) / (3 * (m.1 + 1) * pProp))`. -/
theorem thm_sync_safety_stages {P : Type*} [Fintype P] [DecidableEq P]
    {f κ : ℕ} (modes : Fin (κ - 1) → SyncStageMode P)
    (hvalid : ∀ m, (modes m).Valid f)
    {pVote pProp : I} (hpPropPos : 0 < (pProp : ℝ))
    {q : ℝ} (hμPos : 0 < (f : ℝ) * (pVote : ℝ)) (hq : (f : ℝ) * (pVote : ℝ) ≤ q) :
    ((Cslib.Probability.PMF.pi fun m : Fin (κ - 1) =>
        syncStageOutcome pVote pProp q (m.1 + 2) (modes m)).toOuterMeasure
        {ω | ∀ m : Fin (κ - 1), ω m = true}).toReal ≤
      ∏ m : Fin (κ - 1),
        max (syncByzBound f (pVote : ℝ) q)
          (((Fintype.card P - 1 : ℕ) : ℝ) / (3 * ((m.1 + 1 : ℕ) : ℝ) * (pProp : ℝ))) := by
  have hev :
      {ω : Fin (κ - 1) → Bool | ∀ m : Fin (κ - 1), ω m = true} =
        {ω | ∀ m : Fin (κ - 1), ω m ∈ ({true} : Set Bool)} := by
    ext ω; simp
  rw [hev, toOuterMeasure_pi_piSet_toReal]
  refine Finset.prod_le_prod₀ (fun m _ => ENNReal.toReal_nonneg) fun m _ => ?_
  have hsingle := sync_safety_single_block (ℓ := m.1 + 2) (hℓ := by omega)
    (hvalid m) hpPropPos hμPos hq
  simpa [syncStageFailProb] using hsingle

/-- Exact algebraic product identity for the `κ - 1` propagation bounds (`main.tex:1425-1434`):
`∏_{m=0}^{κ-2} (n - 1) / (3 * (m + 1) * pProp) = (1 / (κ - 1)!) * ((n - 1) / (3 * pProp))^(κ - 1)`.
(Note the exponent is `κ - 1`, correcting the off-by-one `κ - 2` at `main.tex:1375, 1433`.) -/
theorem prod_sync_prop_bounds_eq (n κ : ℕ) {pProp : ℝ} (hp : pProp ≠ 0) :
    (∏ m : Fin (κ - 1),
        (((n - 1 : ℕ) : ℝ) / (3 * ((m.1 + 1 : ℕ) : ℝ) * pProp))) =
      (1 / ((κ - 1).factorial : ℝ)) * (((n - 1 : ℕ) : ℝ) / (3 * pProp)) ^ (κ - 1) := by
  have hsplit :
      ∀ m : Fin (κ - 1),
        (((n - 1 : ℕ) : ℝ) / (3 * ((m.1 + 1 : ℕ) : ℝ) * pProp)) =
          (1 / ((m.1 + 1 : ℕ) : ℝ)) * (((n - 1 : ℕ) : ℝ) / (3 * pProp)) := by
    intro m
    have hm : ((m.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hp, hm]
  simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  congr 1
  have hfact : ∀ r : ℕ, (∏ m : Fin r, ((m.1 + 1 : ℕ) : ℝ)) = (r.factorial : ℝ) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, Nat.factorial_succ]
      push_cast
      ring
  exact hfact (κ - 1)

/-- Pure Byzantine-only regime of Synchrony Safety (`main.tex:1374, 1424-1428`):
when every stage `m : Fin (κ - 1)` is in `byzantineOnly` mode, the joint failure probability is at
most `exp (-(δ^2 * μ * (κ - 1) / (2 + δ)))`. -/
theorem thm_sync_safety_pure_byz {P : Type*} [Fintype P] [DecidableEq P]
    {f κ : ℕ} (F : Fin (κ - 1) → Finset P) (hF : ∀ m, (F m).card ≤ f)
    (pVote pProp : I) {q : ℝ}
    (hμPos : 0 < (f : ℝ) * (pVote : ℝ)) (hq : (f : ℝ) * (pVote : ℝ) ≤ q) :
    let μ : ℝ := (f : ℝ) * (pVote : ℝ)
    let δ : ℝ := q / μ - 1
    ((Cslib.Probability.PMF.pi fun m : Fin (κ - 1) =>
        syncStageOutcome pVote pProp q (m.1 + 2) (.byzantineOnly (F m))).toOuterMeasure
        {ω | ∀ m : Fin (κ - 1), ω m = true}).toReal ≤
      Real.exp (-(δ ^ 2 * μ * ((κ - 1 : ℕ) : ℝ) / (2 + δ))) := by
  dsimp only
  have hev :
      {ω : Fin (κ - 1) → Bool | ∀ m : Fin (κ - 1), ω m = true} =
        {ω | ∀ m : Fin (κ - 1), ω m ∈ ({true} : Set Bool)} := by
    ext ω; simp
  rw [hev, toOuterMeasure_pi_piSet_toReal]
  calc ∏ m : Fin (κ - 1),
          ((syncStageOutcome pVote pProp q (m.1 + 2) (.byzantineOnly (F m))).toOuterMeasure
            {true}).toReal
      ≤ ∏ _m : Fin (κ - 1), syncByzBound f (pVote : ℝ) q := by
        refine Finset.prod_le_prod₀ (fun m _ => ENNReal.toReal_nonneg) fun m _ => ?_
        unfold syncStageOutcome
        rw [PMF.toOuterMeasure_map_apply]
        have hpre :
            (fun ω : F m → Bool => decide (q ≤ (bernoulliCount ω : ℝ))) ⁻¹' {true} =
              {ω | q ≤ (bernoulliCount ω : ℝ)} := by ext ω; simp
        rw [hpre]
        exact lem_4TvB0G (F m) (hF m) pVote hμPos hq
    _ = (syncByzBound f (pVote : ℝ) q) ^ (κ - 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Real.exp (-(((q / ((f : ℝ) * (pVote : ℝ)) - 1) ^ 2 *
          ((f : ℝ) * (pVote : ℝ)) * ((κ - 1 : ℕ) : ℝ)) /
          (2 + (q / ((f : ℝ) * (pVote : ℝ)) - 1)))) := by
        unfold syncByzBound
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-- Pure propagation-failure regime of Synchrony Safety (`main.tex:1375, 1425-1434`, corrected
exponent `κ - 1`): when every stage `m : Fin (κ - 1)` is in `correctPropagates` mode, the joint
failure probability is at most `(1 / (κ - 1)!) * ((n - 1) / (3 * pProp)) ^ (κ - 1)`. -/
theorem thm_sync_safety_pure_prop {P : Type*} [Fintype P] [DecidableEq P]
    {κ : ℕ} (H₀ : Fin (κ - 1) → Finset P) (hH₀ : ∀ m, 1 ≤ (H₀ m).card)
    (pVote : I) {pProp : I} (hpPropPos : 0 < (pProp : ℝ)) (q : ℝ) :
    ((Cslib.Probability.PMF.pi fun m : Fin (κ - 1) =>
        syncStageOutcome pVote pProp q (m.1 + 2) (.correctPropagates (H₀ m))).toOuterMeasure
        {ω | ∀ m : Fin (κ - 1), ω m = true}).toReal ≤
      (1 / ((κ - 1).factorial : ℝ)) *
        (((Fintype.card P - 1 : ℕ) : ℝ) / (3 * (pProp : ℝ))) ^ (κ - 1) := by
  have hev :
      {ω : Fin (κ - 1) → Bool | ∀ m : Fin (κ - 1), ω m = true} =
        {ω | ∀ m : Fin (κ - 1), ω m ∈ ({true} : Set Bool)} := by
    ext ω; simp
  rw [hev, toOuterMeasure_pi_piSet_toReal, ← prod_sync_prop_bounds_eq _ κ hpPropPos.ne']
  refine Finset.prod_le_prod₀ (fun m _ => ENNReal.toReal_nonneg) fun m _ => ?_
  unfold syncStageOutcome
  rw [PMF.toOuterMeasure_map_apply]
  have hpre :
      (fun H : Finset P => decide (H ≠ Finset.univ)) ⁻¹' {true} =
        ({H : Finset P | H = Finset.univ}ᶜ) := by ext H; simp
  rw [hpre]
  have hk : 1 ≤ 3 * (m.1 + 2 - 1) := by omega
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    ((propMarkovChain pProp ^ (3 * (m.1 + 2 - 1))) (H₀ m)) {H : Finset P | H = Finset.univ}
  have hall := thm_all_receive hpPropPos hk (hH₀ m)
  have hfail1 :
      (((propMarkovChain pProp ^ (3 * (m.1 + 2 - 1))) (H₀ m)).toOuterMeasure
          ({H : Finset P | H = Finset.univ}ᶜ)).toReal ≤
        ((Fintype.card P - (H₀ m).card : ℕ) : ℝ) /
          (((3 * (m.1 + 2 - 1) : ℕ) : ℝ) * ((H₀ m).card : ℝ) * (pProp : ℝ)) := by
    linarith [hall.1, hall.2]
  have hnum : ((Fintype.card P - (H₀ m).card : ℕ) : ℝ) ≤ ((Fintype.card P - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left (hH₀ m) (Fintype.card P)
  have hmPos : (0 : ℝ) < ((m.1 + 1 : ℕ) : ℝ) := by positivity
  have hdenPos : 0 < 3 * ((m.1 + 1 : ℕ) : ℝ) * (pProp : ℝ) := by positivity
  have hdenLe :
      3 * ((m.1 + 1 : ℕ) : ℝ) * (pProp : ℝ) ≤
        ((3 * (m.1 + 2 - 1) : ℕ) : ℝ) * ((H₀ m).card : ℝ) * (pProp : ℝ) := by
    have hH₀R : (1 : ℝ) ≤ ((H₀ m).card : ℝ) := by exact_mod_cast hH₀ m
    have hsub : m.1 + 2 - 1 = m.1 + 1 := by omega
    rw [hsub]
    have hpos3 : 0 < 3 * ((m.1 : ℝ) + 1) * (pProp : ℝ) := by positivity
    push_cast
    nlinarith [hH₀R, hpos3]
  exact hfail1.trans (div_le_div₀ (Nat.cast_nonneg _) hnum hdenPos hdenLe)

/-- Uniform-dominance characterization: when either the Byzantine bound dominates every propagation
bound (`((n - 1) / (3 * pProp)) ≤ syncByzBound`) or the propagation bound dominates at every stage
(`syncByzBound ≤ (n - 1) / (3 * (κ - 1) * pProp)`), the product of per-stage maxima collapses to
the `max` of the two pure-regime closed forms (with corrected exponent `κ - 1`). -/
theorem thm_sync_safety_uniform_dominance {n f κ : ℕ}
    {pVote pProp q : ℝ} (hpPropPos : 0 < pProp)
    (hdom :
      (((n - 1 : ℕ) : ℝ) / (3 * pProp) ≤ syncByzBound f pVote q) ∨
      (syncByzBound f pVote q ≤
        ((n - 1 : ℕ) : ℝ) / (3 * ((κ - 1 : ℕ) : ℝ) * pProp))) :
    (∏ m : Fin (κ - 1),
        max (syncByzBound f pVote q)
          (((n - 1 : ℕ) : ℝ) / (3 * ((m.1 + 1 : ℕ) : ℝ) * pProp))) =
      max ((syncByzBound f pVote q) ^ (κ - 1))
        ((1 / ((κ - 1).factorial : ℝ)) * (((n - 1 : ℕ) : ℝ) / (3 * pProp)) ^ (κ - 1)) := by
  have hprop_eq := prod_sync_prop_bounds_eq n κ hpPropPos.ne'
  rcases hdom with hbyz | hprop
  · have hmax :
        ∀ m : Fin (κ - 1),
          max (syncByzBound f pVote q)
            (((n - 1 : ℕ) : ℝ) / (3 * ((m.1 + 1 : ℕ) : ℝ) * pProp)) =
          syncByzBound f pVote q := by
      intro m
      refine max_eq_left (le_trans ?_ hbyz)
      have hm1 : (1 : ℝ) ≤ ((m.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m.1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith)
    simp_rw [hmax, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    symm
    refine max_eq_left ?_
    rw [← hprop_eq]
    calc ∏ m : Fin (κ - 1), (((n - 1 : ℕ) : ℝ) / (3 * ((m.1 + 1 : ℕ) : ℝ) * pProp))
        ≤ ∏ _m : Fin (κ - 1), syncByzBound f pVote q := by
          refine Finset.prod_le_prod₀ (fun m _ => by positivity) fun m _ => ?_
          have hm1 : (1 : ℝ) ≤ ((m.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m.1
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (by nlinarith)).trans hbyz
      _ = (syncByzBound f pVote q) ^ (κ - 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hmax :
        ∀ m : Fin (κ - 1),
          max (syncByzBound f pVote q)
            (((n - 1 : ℕ) : ℝ) / (3 * ((m.1 + 1 : ℕ) : ℝ) * pProp)) =
          (((n - 1 : ℕ) : ℝ) / (3 * ((m.1 + 1 : ℕ) : ℝ) * pProp)) := by
      intro m
      refine max_eq_right (hprop.trans ?_)
      have hmle : ((m.1 + 1 : ℕ) : ℝ) ≤ ((κ - 1 : ℕ) : ℝ) := by
        exact_mod_cast m.2
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith)
    simp_rw [hmax, hprop_eq]
    symm
    refine max_eq_right ?_
    rw [← hprop_eq]
    calc (syncByzBound f pVote q) ^ (κ - 1)
        = ∏ _m : Fin (κ - 1), syncByzBound f pVote q := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ m : Fin (κ - 1), (((n - 1 : ℕ) : ℝ) / (3 * ((m.1 + 1 : ℕ) : ℝ) * pProp)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => (syncByzBound_pos _ _ _).le) fun m _ => ?_
          have hmle : ((m.1 + 1 : ℕ) : ℝ) ≤ ((κ - 1 : ℕ) : ℝ) := by exact_mod_cast m.2
          exact hprop.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (by nlinarith))

/-! ### Counterexamples to Proof-Step Discrepancies in Appendix F (`main.tex:1375, 1423-1434`) -/

/-- **Counterexample to the off-by-one exponent at `main.tex:1375, 1433`**:
at `κ = 2`, `n = 4`, `pProp = 1 / 2`, the product `∏_{ℓ=2}^κ (n - 1) / (3 * (ℓ - 1) * pProp)`
equals `2`, whereas `(1 / (κ - 1)!) * ((n - 1) / (3 * pProp)) ^ (κ - 2)` equals `1`. -/
theorem sync_safety_product_exponent_counterexample :
    (∏ m : Fin (2 - 1), (((4 - 1 : ℕ) : ℝ) / (3 * ((m.1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)))) ≠
      (1 / ((2 - 1).factorial : ℝ)) * (((4 - 1 : ℕ) : ℝ) / (3 * (1 / 2 : ℝ))) ^ (2 - 2) := by
  norm_num [Fin.prod_univ_one]

/-- **Counterexample to interchanging `∏ max` and `max ∏` at `main.tex:1423-1426`**:
for `κ = 3`, `a = 1 / 2`, `b 0 = 1`, `b 1 = 1 / 4`, we have
`max (a^2) (b 0 * b 1) = 1 / 4 < 1 / 2 = max a (b 0) * max a (b 1)`. -/
theorem sync_safety_max_prod_counterexample :
    let a : ℝ := 1 / 2
    let b : Fin 2 → ℝ := ![1, 1 / 4]
    max (a ^ 2) (∏ m : Fin 2, b m) < ∏ m : Fin 2, max a (b m) := by
  norm_num [Fin.prod_univ_two]

end Papers.arxiv_2510_01536
