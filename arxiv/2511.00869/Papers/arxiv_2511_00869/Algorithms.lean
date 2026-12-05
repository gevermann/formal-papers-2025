module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hue T. Nguyen, Tan D. Tran, Nguyen Long
   Giang, Canh V. Pham, "Fast Stochastic Greedy Algorithm for $k$-Submodular Cover Problem",
   arXiv:2511.00869v1, https://arxiv.org/abs/2511.00869v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2511_00869.KSubmodular
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Algorithms `SGOpt`, `FastSG`, and Deterministic Greedy

This module formalizes Algorithm 1 (`SGOpt`, `main.tex:313–333`), its trajectory notation
(`main.tex:335–346`), Algorithm 2 (`FastSG`, `main.tex:440–456`), and full-ground-set
deterministic greedy for the monotone $k$-Submodular Cover ($\mathsf{kSC}$) problem from
`arXiv:2511.00869v1`.

Uniform without-replacement subset sampling is modeled directly on
`Cslib.Probability.PMF.uniformOfFinset` and `Finset.powersetCard`.

## Main definitions

- `Papers.arxiv_2511_00869.truncatedObj`: truncated objective $\min\{f(\cdot), T/2\}$
  (`main.tex:307, 319`).
- `Papers.arxiv_2511_00869.uniformSubsetPMF`: uniform distribution over subsets of `U` of
  size `min r U.card` (`main.tex:323`).
- `Papers.arxiv_2511_00869.sgOptRawSampleSize`, `sgOptSampleSize`, `sgOptIters`: sample-size
  formula (`main.tex:349`) and iteration count (`main.tex:321`).
- `Papers.arxiv_2511_00869.IsGreedyPick`, `IsValidGreedyRule`, `canonicalGreedyRule`:
  tie-breaking-independent specification and concrete realization of Line 4 (`main.tex:325`).
- `Papers.arxiv_2511_00869.sgOptStepPMF`, `sgOptLoopPMF`, `sgOptPMF`: Algorithm 1 (`SGOpt`).
- `Papers.arxiv_2511_00869.xSeq`, `xHalf`, `remainingOpt`: trajectory notation
  (`main.tex:335–346`).
- `Papers.arxiv_2511_00869.detGreedy`: deterministic greedy algorithm on the full remaining set.
- `Papers.arxiv_2511_00869.IsFastSGArgmaxChoice`: literal Line 4 (`main.tex:451`) selection
  rule of Algorithm 2 (`FastSG`).
-/

public section

namespace Papers.arxiv_2511_00869

/-! ## Truncated Objective and Uniform Subset Sampling -/

section Sampling

variable {V : Type*}

/-- Truncated objective $f_{T/2}(\mathbf{x}) = \min\{f(\mathbf{x}), T/2\}$
(`main.tex:307, 319`). -/
noncomputable def truncatedObj {k : ℕ} (f : KSet V k → ℝ) (T : ℝ) (x : KSet V k) : ℝ :=
  min (f x) (T / 2)

theorem truncatedObj_eq {k : ℕ} (f : KSet V k → ℝ) (T : ℝ) (x : KSet V k) :
    truncatedObj f T x = min (f x) (T / 2) := by
  rfl

theorem truncatedObj_nonneg {k : ℕ} {f : KSet V k → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : ∀ x, 0 ≤ f x) (x : KSet V k) : 0 ≤ truncatedObj f T x :=
  le_min (hf x) (by linarith)

theorem truncatedObj_empty {k : ℕ} {f : KSet V k → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf0 : f KSet.empty = 0) : truncatedObj f T KSet.empty = 0 := by
  rw [truncatedObj_eq, hf0]
  exact min_eq_left (by linarith)

/-- Uniform without-replacement distribution over subsets of `U` of size `min r U.card`, built
on `Cslib.Probability.PMF.uniformOfFinset` and `Finset.powersetCard` (`main.tex:323`). -/
noncomputable def uniformSubsetPMF (U : Finset V) (r : ℕ) : PMF (Finset V) :=
  Cslib.Probability.PMF.uniformOfFinset (U.powersetCard (min r U.card))
    (Finset.powersetCard_nonempty.mpr (min_le_right r U.card))

theorem mem_support_uniformSubsetPMF_iff (U : Finset V) (r : ℕ) (R : Finset V) :
    R ∈ (uniformSubsetPMF U r).support ↔ R ⊆ U ∧ R.card = min r U.card := by
  rw [uniformSubsetPMF, Cslib.Probability.PMF.mem_support_uniformOfFinset_iff,
    Finset.mem_powersetCard]

/-- Exact probability that a uniform `min r U.card`-subset of `U` is disjoint from `X`. -/
theorem uniformSubsetPMF_prob_disjoint [DecidableEq V] (U X : Finset V) (r : ℕ) :
    ((uniformSubsetPMF U r).toOuterMeasure {R : Finset V | Disjoint R X}).toReal =
      ((U \ X).card.choose (min r U.card) : ℝ) / (U.card.choose (min r U.card) : ℝ) := by
  rw [uniformSubsetPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal,
    Finset.card_powersetCard]
  have hfilt : (U.powersetCard (min r U.card)).filter (fun R ↦ R ∈ {R : Finset V | Disjoint R X}) =
      (U \ X).powersetCard (min r U.card) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq, Finset.subset_sdiff]
    tauto
  rw [hfilt, Finset.card_powersetCard]

/-- Number of `m`-subsets of `U` containing a fixed element `x ∈ U`. -/
private theorem card_powersetCard_filter_mem [DecidableEq V] {U : Finset V} {x : V} (hx : x ∈ U)
    (m : ℕ) :
    U.card * ((U.powersetCard m).filter (fun R ↦ x ∈ R)).card =
      m * U.card.choose m := by
  cases m with
  | zero =>
    have hemp : (U.powersetCard 0).filter (fun R ↦ x ∈ R) = ∅ := by
      ext R
      simp only [Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      intro h
      subst h
      exact Finset.notMem_empty x
    rw [hemp]
    simp
  | succ m' =>
    have hbij : ((U.powersetCard (m' + 1)).filter (fun R ↦ x ∈ R)).card =
        ((U.erase x).powersetCard m').card := by
      refine Finset.card_bij (fun R _ ↦ R.erase x) ?_ ?_ ?_
      · intro R hR
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase x hR.1.1, ?_⟩
        rw [Finset.card_erase_of_mem hR.2, hR.1.2]
        omega
      · intro R₁ hR₁ R₂ hR₂ heq
        rw [Finset.mem_filter] at hR₁ hR₂
        rw [← Finset.insert_erase hR₁.2, ← Finset.insert_erase hR₂.2, heq]
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        have hxS : x ∉ S := fun h ↦ (Finset.mem_erase.mp (hS.1 h)).1 rfl
        refine ⟨insert x S, ?_, Finset.erase_insert hxS⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset hx (hS.1.trans (Finset.erase_subset x U)), ?_⟩,
          Finset.mem_insert_self x S⟩
        rw [Finset.card_insert_of_notMem hxS, hS.2]
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hx⟩
    cases hU : U.card with
    | zero => omega
    | succ n' =>
      simp only [Nat.add_sub_cancel]
      have hch := Nat.add_one_mul_choose_eq n' m'
      linarith

/-- Union bound for uniform without-replacement subsets: the probability that a uniform
`min r U.card`-subset of `U` intersects `X` is at most `|U ∩ X| * min r U.card / |U|`. -/
theorem uniformSubsetPMF_prob_inter_nonempty_le [DecidableEq V] (U X : Finset V) (r : ℕ)
    (hU : U.Nonempty) :
    ((uniformSubsetPMF U r).toOuterMeasure {R : Finset V | (R ∩ X).Nonempty}).toReal ≤
      ((U ∩ X).card * min r U.card : ℝ) / (U.card : ℝ) := by
  rw [uniformSubsetPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal,
    Finset.card_powersetCard]
  set m := min r U.card
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hU)
  have hch_pos : (0 : ℝ) < (U.card.choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (min_le_right r U.card))
  have hsub : (U.powersetCard m).filter (fun R ↦ R ∈ {R : Finset V | (R ∩ X).Nonempty}) ⊆
      (U ∩ X).biUnion (fun x ↦ (U.powersetCard m).filter (fun R ↦ x ∈ R)) := by
    intro R hR
    rw [Finset.mem_filter, Set.mem_ofPred_eq] at hR
    rcases hR.2 with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_biUnion]
    have hxU : x ∈ U := (Finset.mem_powersetCard.mp hR.1).1 hx.1
    exact ⟨x, Finset.mem_inter.mpr ⟨hxU, hx.2⟩, Finset.mem_filter.mpr ⟨hR.1, hx.1⟩⟩
  have hcard_le : ((U.powersetCard m).filter
      (fun R ↦ R ∈ {R : Finset V | (R ∩ X).Nonempty})).card ≤
      ∑ x ∈ U ∩ X, ((U.powersetCard m).filter (fun R ↦ x ∈ R)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hmul_nat : U.card * ((U.powersetCard m).filter
      (fun R ↦ R ∈ {R : Finset V | (R ∩ X).Nonempty})).card ≤
      (U ∩ X).card * (m * U.card.choose m) := by
    calc U.card * ((U.powersetCard m).filter
            (fun R ↦ R ∈ {R : Finset V | (R ∩ X).Nonempty})).card
        ≤ U.card * ∑ x ∈ U ∩ X, ((U.powersetCard m).filter (fun R ↦ x ∈ R)).card :=
          Nat.mul_le_mul_left _ hcard_le
      _ = ∑ x ∈ U ∩ X, U.card * ((U.powersetCard m).filter (fun R ↦ x ∈ R)).card :=
          Finset.mul_sum _ _ _
      _ = ∑ _x ∈ U ∩ X, m * U.card.choose m := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          exact card_powersetCard_filter_mem (Finset.mem_inter.mp hx).1 m
      _ = (U ∩ X).card * (m * U.card.choose m) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hmul_real : (U.card : ℝ) * (((U.powersetCard m).filter
      (fun R ↦ R ∈ {R : Finset V | (R ∩ X).Nonempty})).card : ℝ) ≤
      ((U ∩ X).card : ℝ) * ((m : ℝ) * (U.card.choose m : ℝ)) := by
    exact_mod_cast hmul_nat
  rw [div_le_div_iff₀ hch_pos hUpos]
  linarith

end Sampling

/-! ## Greedy Selection Rules (`main.tex:325`) and Sample-Size Schedules (`main.tex:321, 349`) -/

section GreedyRules

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- Real-valued sample-size formula $\frac{n - j + 1}{v - j + 1} \ln(n / \delta)$ from Lemma 1
(`main.tex:349`). -/
noncomputable def sgOptRawSampleSize (n v : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  (((n : ℝ) - (j : ℝ) + 1) / ((v : ℝ) - (j : ℝ) + 1)) * Real.log ((n : ℝ) / δ)

theorem sgOptRawSampleSize_eq (n v : ℕ) (δ : ℝ) (j : ℕ) :
    sgOptRawSampleSize n v δ j =
      (((n : ℝ) - (j : ℝ) + 1) / ((v : ℝ) - (j : ℝ) + 1)) * Real.log ((n : ℝ) / δ) := by
  rfl

/-- Integer sample size $\Upsilon_j = \min\left\{n - j + 1, \left\lceil \frac{n - j + 1}{v - j + 1}
\ln(n / \delta) \right\rceil\right\}$ at 1-indexed iteration `j` (`main.tex:349`). -/
noncomputable def sgOptSampleSize (n v : ℕ) (δ : ℝ) (j : ℕ) : ℕ :=
  min (n - j + 1) ⌈sgOptRawSampleSize n v δ j⌉₊

theorem sgOptSampleSize_eq (n v : ℕ) (δ : ℝ) (j : ℕ) :
    sgOptSampleSize n v δ j = min (n - j + 1) ⌈sgOptRawSampleSize n v δ j⌉₊ := by
  rfl

/-- Number of iterations $\lceil \frac{v}{2} \ln(1 / \delta) \rceil$ in Algorithm 1
(`main.tex:321`). -/
noncomputable def sgOptIters (v : ℕ) (δ : ℝ) : ℕ :=
  ⌈((v : ℝ) / 2) * Real.log (1 / δ)⌉₊

theorem sgOptIters_eq (v : ℕ) (δ : ℝ) :
    sgOptIters v δ = ⌈((v : ℝ) / 2) * Real.log (1 / δ)⌉₊ := by
  rfl

/-- Pair `(e, i)` maximizes the marginal gain $\Delta_{(e, i)} f(\mathbf{s})$ over
`R × Fin k` (`main.tex:325`). -/
def IsGreedyPick (f : KSet V k → ℝ) (s : KSet V k) (R : Finset V) (e : V) (i : Fin k) : Prop :=
  e ∈ R ∧ ∀ e' ∈ R, ∀ i' : Fin k, marginalGain f s e' i' ≤ marginalGain f s e i

theorem isGreedyPick_iff (f : KSet V k → ℝ) (s : KSet V k) (R : Finset V) (e : V) (i : Fin k) :
    IsGreedyPick f s R e i ↔
      e ∈ R ∧ ∀ e' ∈ R, ∀ i' : Fin k, marginalGain f s e' i' ≤ marginalGain f s e i := by
  rfl

/-- A deterministic greedy update rule `pick s R` for objective `f`: whenever `R` is nonempty,
`pick s R = s ⊔ (e, i)` for some `(e, i)` maximizing marginal gain over `R × Fin k`; if
`R = ∅`, `s` is unchanged. -/
def IsValidGreedyRule (f : KSet V k → ℝ) (pick : KSet V k → Finset V → KSet V k) : Prop :=
  ∀ s : KSet V k, ∀ R : Finset V,
    (R.Nonempty → ∃ e : V, ∃ i : Fin k, IsGreedyPick f s R e i ∧ pick s R = s.addElem e i) ∧
    (R = ∅ → pick s R = s)

theorem isValidGreedyRule_iff (f : KSet V k → ℝ) (pick : KSet V k → Finset V → KSet V k) :
    IsValidGreedyRule f pick ↔
      ∀ s : KSet V k, ∀ R : Finset V,
        (R.Nonempty → ∃ e : V, ∃ i : Fin k, IsGreedyPick f s R e i ∧ pick s R = s.addElem e i) ∧
        (R = ∅ → pick s R = s) := by
  rfl

/-- A canonical concrete realization of the greedy selection rule (Line 4 of Algorithm 1,
`main.tex:325`) whenever `0 < k`. -/
noncomputable def canonicalGreedyRule (f : KSet V k → ℝ) (hk : 0 < k)
    (s : KSet V k) (R : Finset V) : KSet V k :=
  if hR : R.Nonempty then
    let pairs : Finset (V × Fin k) := R ×ˢ (Finset.univ : Finset (Fin k))
    have hp : pairs.Nonempty := by
      rcases hR with ⟨e, he⟩
      exact ⟨(e, ⟨0, hk⟩), Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩⟩
    let best := (Finset.exists_max_image pairs (fun p ↦ marginalGain f s p.1 p.2) hp).choose
    s.addElem best.1 best.2
  else
    s

theorem isValidGreedyRule_canonicalGreedyRule (f : KSet V k → ℝ) (hk : 0 < k) :
    IsValidGreedyRule f (canonicalGreedyRule f hk) := by
  rw [isValidGreedyRule_iff]
  intro s R
  constructor
  · intro hR
    set pairs : Finset (V × Fin k) := R ×ˢ (Finset.univ : Finset (Fin k))
    have hp : pairs.Nonempty := by
      rcases hR with ⟨e, he⟩
      exact ⟨(e, ⟨0, hk⟩), Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩⟩
    have hspec := (Finset.exists_max_image pairs (fun p ↦ marginalGain f s p.1 p.2) hp).choose_spec
    set best := (Finset.exists_max_image pairs (fun p ↦ marginalGain f s p.1 p.2) hp).choose
    refine ⟨best.1, best.2, ?_, ?_⟩
    · rw [isGreedyPick_iff]
      refine ⟨(Finset.mem_product.mp hspec.1).1, fun e' he' i' ↦ ?_⟩
      exact hspec.2 (e', i') (Finset.mem_product.mpr ⟨he', Finset.mem_univ i'⟩)
    · simp only [canonicalGreedyRule, hR, ↓reduceDIte]
      rfl
  · intro hemp
    have hnot : ¬ R.Nonempty := by simp [hemp]
    simp only [canonicalGreedyRule, hnot, ↓reduceDIte]

end GreedyRules

/-! ## Algorithm 1 (`SGOpt`, `main.tex:313–333`) and Trajectory Notation (`main.tex:335–346`) -/

section SGOptLoop

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- One stochastic greedy iteration of Algorithm 1 (`main.tex:323–327`): sample a subset `R` of
size `min ups |V \ supp(s)|` uniformly without replacement from `V \ supp(s)`, then apply
`pick s R`. -/
noncomputable def sgOptStepPMF (pick : KSet V k → Finset V → KSet V k) (ups : ℕ)
    (s : KSet V k) : PMF (KSet V k) :=
  (uniformSubsetPMF (Finset.univ \ s.supp) ups).map (pick s)

theorem sgOptStepPMF_eq (pick : KSet V k → Finset V → KSet V k) (ups : ℕ) (s : KSet V k) :
    sgOptStepPMF pick ups s = (uniformSubsetPMF (Finset.univ \ s.supp) ups).map (pick s) := by
  rfl

/-- `t`-step stochastic greedy loop (`main.tex:321–329`) with sample-size schedule `upsSchedule`
(1-indexed: iteration `j` uses `upsSchedule j`). -/
noncomputable def sgOptLoopPMF (pick : KSet V k → Finset V → KSet V k)
    (upsSchedule : ℕ → ℕ) : ℕ → PMF (KSet V k)
  | 0 => PMF.pure KSet.empty
  | t + 1 => (sgOptLoopPMF pick upsSchedule t).bind (sgOptStepPMF pick (upsSchedule (t + 1)))

@[simp]
theorem sgOptLoopPMF_zero (pick : KSet V k → Finset V → KSet V k) (upsSchedule : ℕ → ℕ) :
    sgOptLoopPMF pick upsSchedule 0 = PMF.pure KSet.empty := by
  rfl

theorem sgOptLoopPMF_succ (pick : KSet V k → Finset V → KSet V k) (upsSchedule : ℕ → ℕ) (t : ℕ) :
    sgOptLoopPMF pick upsSchedule (t + 1) =
      (sgOptLoopPMF pick upsSchedule t).bind (sgOptStepPMF pick (upsSchedule (t + 1))) := by
  rfl

/-- Algorithm 1 (`SGOpt`, `main.tex:313–333`) instantiated with the paper's sample-size schedule
`sgOptSampleSize (Fintype.card V) v δ` for `t` iterations. -/
noncomputable def sgOptPMF (pick : KSet V k → Finset V → KSet V k)
    (v : ℕ) (δ : ℝ) (t : ℕ) : PMF (KSet V k) :=
  sgOptLoopPMF pick (sgOptSampleSize (Fintype.card V) v δ) t

theorem sgOptPMF_eq (pick : KSet V k → Finset V → KSet V k) (v : ℕ) (δ : ℝ) (t : ℕ) :
    sgOptPMF pick v δ t = sgOptLoopPMF pick (sgOptSampleSize (Fintype.card V) v δ) t := by
  rfl

/-- Support invariant: after `t` iterations of `sgOptLoopPMF`, every outcome in the support has
support size at most `t`. -/
theorem size_le_of_mem_support_sgOptLoopPMF {f : KSet V k → ℝ}
    {pick : KSet V k → Finset V → KSet V k} (hpick : IsValidGreedyRule f pick)
    (upsSchedule : ℕ → ℕ) :
    ∀ t : ℕ, ∀ s ∈ (sgOptLoopPMF pick upsSchedule t).support, s.size ≤ t
  | 0, s, hs => by
    simp only [sgOptLoopPMF, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs
    simp
  | t + 1, s', hs' => by
    simp only [sgOptLoopPMF, PMF.mem_support_bind_iff] at hs'
    rcases hs' with ⟨s, hs, hstep⟩
    have ih := size_le_of_mem_support_sgOptLoopPMF hpick upsSchedule t s hs
    simp only [sgOptStepPMF, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨R, hR, rfl⟩
    by_cases hne : R.Nonempty
    · rcases ((isValidGreedyRule_iff f pick).mp hpick s R).1 hne with ⟨e, i, hg, heq⟩
      rw [heq]
      have hRsub : R ⊆ Finset.univ \ s.supp :=
        ((mem_support_uniformSubsetPMF_iff _ _ _).mp hR).1
      have heR : e ∈ R := ((isGreedyPick_iff f s R e i).mp hg).1
      have henot : e ∉ s.supp := (Finset.mem_sdiff.mp (hRsub heR)).2
      rw [KSet.size_addElem_of_notMem henot i]
      omega
    · have hemp : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [((isValidGreedyRule_iff f pick).mp hpick s R).2 hemp]
      omega

end SGOptLoop

/-! ### Trajectory notation from `main.tex:335–346` -/

section Trajectory

variable {V : Type*} {k : ℕ}

/-- $\mathbf{x}^j = (\mathbf{x} \sqcup \mathbf{s}^j) \sqcup \mathbf{s}^j$ (`main.tex:342`). -/
def xSeq (x s : KSet V k) : KSet V k := KSet.overwrite x s

theorem xSeq_eq (x s : KSet V k) : xSeq x s = KSet.overwrite x s := by rfl

/-- $\mathbf{x}^{j-1/2} = (\mathbf{x} \sqcup \mathbf{s}^j) \sqcup \mathbf{s}^{j-1}$
(`main.tex:342, 375`). -/
def xHalf (x sPrev sCurr : KSet V k) : KSet V k :=
  KSet.kSup (KSet.kSup x sCurr) sPrev

theorem xHalf_eq (x sPrev sCurr : KSet V k) :
    xHalf x sPrev sCurr = KSet.kSup (KSet.kSup x sCurr) sPrev := by
  rfl

end Trajectory

section TrajectoryFinite

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- $X^j = \mathrm{supp}(\mathbf{x}^{j-1}) \setminus \mathrm{supp}(\mathbf{s}^{j-1})$
(`main.tex:343`). -/
def remainingOpt (x sPrev : KSet V k) : Finset V :=
  (xSeq x sPrev).supp \ sPrev.supp

theorem remainingOpt_eq_sdiff (x sPrev : KSet V k) :
    remainingOpt x sPrev = x.supp \ sPrev.supp := by
  rw [remainingOpt, xSeq, KSet.supp_overwrite]
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem card_remainingOpt_ge (x sPrev : KSet V k) :
    x.size - sPrev.size ≤ (remainingOpt x sPrev).card := by
  rw [remainingOpt_eq_sdiff, KSet.size_eq_card_supp, KSet.size_eq_card_supp]
  exact Finset.le_card_sdiff sPrev.supp x.supp

/-! ### Deterministic Greedy (Full Ground Set) -/

/-- Full-ground-set deterministic greedy sequence: at each step `t + 1`, selects the best pair
over all remaining elements `V \ supp(s^t)`. -/
def detGreedy (pick : KSet V k → Finset V → KSet V k) : ℕ → KSet V k
  | 0 => KSet.empty
  | t + 1 =>
    let s := detGreedy pick t
    pick s (Finset.univ \ s.supp)

@[simp]
theorem detGreedy_zero (pick : KSet V k → Finset V → KSet V k) :
    detGreedy pick 0 = KSet.empty := by
  rfl

theorem detGreedy_succ (pick : KSet V k → Finset V → KSet V k) (t : ℕ) :
    detGreedy pick (t + 1) =
      pick (detGreedy pick t) (Finset.univ \ (detGreedy pick t).supp) := by
  rfl

end TrajectoryFinite

/-! ## Algorithm 2 (`FastSG`, `main.tex:440–456`) -/

section FastSG

variable {V : Type*} [Fintype V] {k : ℕ}

/-- Literal selection rule of Algorithm 2 Line 4 (`main.tex:451`): among candidate guesses
`v ∈ O` whose solution `s_v` satisfies `|supp(s_v)| ≤ v * log(1 / ε)`, pick one maximizing
`f(s_v)`. -/
def IsFastSGArgmaxChoice (f : KSet V k → ℝ) (ε : ℝ) (O : Finset ℕ) (cand : ℕ → KSet V k)
    (vStar : ℕ) : Prop :=
  vStar ∈ O ∧ ((cand vStar).size : ℝ) ≤ (vStar : ℝ) * Real.log (1 / ε) ∧
    ∀ v ∈ O, ((cand v).size : ℝ) ≤ (v : ℝ) * Real.log (1 / ε) → f (cand v) ≤ f (cand vStar)

theorem isFastSGArgmaxChoice_iff (f : KSet V k → ℝ) (ε : ℝ) (O : Finset ℕ) (cand : ℕ → KSet V k)
    (vStar : ℕ) :
    IsFastSGArgmaxChoice f ε O cand vStar ↔
      vStar ∈ O ∧ ((cand vStar).size : ℝ) ≤ (vStar : ℝ) * Real.log (1 / ε) ∧
        ∀ v ∈ O, ((cand v).size : ℝ) ≤ (v : ℝ) * Real.log (1 / ε) →
          f (cand v) ≤ f (cand vStar) := by
  rfl

end FastSG

end Papers.arxiv_2511_00869
