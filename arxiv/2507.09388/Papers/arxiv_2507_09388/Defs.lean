module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388v1,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.RelPrivacy
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Core Ranking and Privacy Models for Differentially Private Pairwise Comparisons

Defines ordered item pairs, pairwise winning-probability matrices, descending order statistics,
top-$k$ index sets and Hamming distance, and the edge-DP and individual-DP dataset models,
adjacency relations, data-generating distributions, and noisy-count mechanisms for
*Optimal Differentially Private Ranking from Pairwise Comparisons* (`arXiv:2507.09388v1`).

## Main declarations

- `Papers.arxiv_2507_09388.Pair`, `two_mul_card_pair`, `card_pair_real`.
- `Papers.arxiv_2507_09388.IsPairwiseProbMatrix`, `avgWinProb`, `orderStat`, `IsTopKSet`,
  `topKSet`, `measurable_topKSet`, `setHammingDist`, `setHammingDist_le_two_mul_of_strict_sep`,
  `gapAt`, `NonparamClass`.
- `Papers.arxiv_2507_09388.EdgeObs`, `EdgeDataset`, `EdgePairAdj`, `EdgeSwapAdj`,
  `EdgeAdjacent`, `edgePairLaw`, `edgeDataMeasure`, `edgeWinCount`, `edgeNoisyCountLaw`,
  `edgeNoisyTopKLaw`.
- `Papers.arxiv_2507_09388.IndivDataset`, `IndivAdjacent`, `indivSingleLaw`, `indivDataMeasure`,
  `indivWinCount`, `indivNoisyCountLaw`, `indivNoisyTopKLaw`.

## Source correspondence

From `arXiv:2507.09388v1`:
- `2_Edge_Privacy.tex`, Sections `\label{sec: edge dp problem formulation}` and
  `\label{sec: edge dp nonparametric ranking}` (Algorithm `\label{alg:DP-nonparametric-ranking}`).
- `3_Individual_Privacy.tex`, Sections `\label{sec: individual dp problem formulation}` and
  `\label{sec: individual-nonparametric}` (Algorithm `\label{alg:DP-nonparametric-ranking-indiv}`).

-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2507_09388

/-! ### Ordered item pairs -/

/-- The finite type of ordered item pairs `(i, j)` with `i < j` in `Fin n`. -/
abbrev Pair (n : ℕ) : Type := { p : Fin n × Fin n // p.1 < p.2 }

/-- First (smaller) endpoint of an ordered pair. -/
def Pair.fst {n : ℕ} (e : Pair n) : Fin n := e.1.1

/-- Second (larger) endpoint of an ordered pair. -/
def Pair.snd {n : ℕ} (e : Pair n) : Fin n := e.1.2

@[simp] lemma Pair.fst_def {n : ℕ} (e : Pair n) : e.fst = e.1.1 := by rfl
@[simp] lemma Pair.snd_def {n : ℕ} (e : Pair n) : e.snd = e.1.2 := by rfl

/-- Strict order between the endpoints of an ordered pair. -/
lemma Pair.lt {n : ℕ} (e : Pair n) : e.fst < e.snd := e.2

/-- Endpoints of an ordered pair are distinct. -/
lemma Pair.ne {n : ℕ} (e : Pair n) : e.fst ≠ e.snd := ne_of_lt e.2

/-- Construct an ordered pair from two distinct indices by ordering them. -/
def mkPair {n : ℕ} {i j : Fin n} (h : i ≠ j) : Pair n :=
  if hlt : i < j then ⟨(i, j), hlt⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

lemma mkPair_def {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    mkPair h = if hlt : i < j then ⟨(i, j), hlt⟩
      else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩ := by rfl

/-- Twice the number of ordered pairs equals `n * (n - 1)`. -/
theorem two_mul_card_pair (n : ℕ) : 2 * Fintype.card (Pair n) = n * (n - 1) := by
  have hcard : Fintype.card (Pair n) = n.choose 2 := by
    rw [show n.choose 2 = (Finset.univ : Finset (Fin n)).card.choose 2 by simp,
      ← Finset.card_powersetCard 2 (Finset.univ : Finset (Fin n)), ← Fintype.card_coe]
    refine Fintype.card_congr
      ({ toFun := fun e ↦ ⟨{e.1.1, e.1.2}, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt e.2)⟩⟩
         invFun := fun s ↦ by
           have h2 : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
           have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
           refine ⟨(s.1.min' hne, s.1.max' hne), ?_⟩
           by_contra hge
           have heq : s.1.min' hne = s.1.max' hne :=
             le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ _)) (not_lt.mp hge)
           have hsub : s.1 ⊆ {s.1.min' hne} := fun x hx ↦ Finset.mem_singleton.mpr <|
             le_antisymm (heq ▸ Finset.le_max' _ x hx) (Finset.min'_le _ x hx)
           have hle := Finset.card_le_card hsub
           simp only [Finset.card_singleton] at hle
           omega
         left_inv := fun e ↦ by
           ext : 1
           have hlt := e.2
           have hne : ({e.1.1, e.1.2} : Finset (Fin n)).Nonempty :=
             ⟨e.1.1, Finset.mem_insert_self _ _⟩
           have hmin : ({e.1.1, e.1.2} : Finset (Fin n)).min' hne = e.1.1 :=
             le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
               (Finset.le_min' _ hne _ fun x hx ↦ by
                 simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                 rcases hx with rfl | rfl
                 · exact le_rfl
                 · exact le_of_lt hlt)
           have hmax : ({e.1.1, e.1.2} : Finset (Fin n)).max' hne = e.1.2 :=
             le_antisymm
               (Finset.max'_le _ hne _ fun x hx ↦ by
                 simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                 rcases hx with rfl | rfl
                 · exact le_of_lt hlt
                 · exact le_rfl)
               (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
           exact Prod.ext hmin hmax
         right_inv := fun s ↦ by
           ext1
           have h2 : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
           have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
           have hlt : s.1.min' hne < s.1.max' hne := by
             by_contra hge
             have heq : s.1.min' hne = s.1.max' hne :=
               le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ _)) (not_lt.mp hge)
             have hsub : s.1 ⊆ {s.1.min' hne} := fun x hx ↦ Finset.mem_singleton.mpr <|
               le_antisymm (heq ▸ Finset.le_max' _ x hx) (Finset.min'_le _ x hx)
             have hle := Finset.card_le_card hsub
             simp only [Finset.card_singleton] at hle
             omega
           apply Finset.eq_of_subset_of_card_le
           · intro x hx
             simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             rcases hx with rfl | rfl
             · exact Finset.min'_mem _ _
             · exact Finset.max'_mem _ _
           · rw [Finset.card_pair (ne_of_lt hlt), h2] } :
        Pair n ≃ { s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 })
  rw [hcard, Nat.choose_two_right]
  rcases Nat.even_mul_pred_self n with ⟨k, hk⟩
  omega

/-- Real-valued cardinality formula for `Pair n`. -/
lemma card_pair_real (n : ℕ) : (Fintype.card (Pair n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h := two_mul_card_pair n
  cases n with
  | zero => simp at h ⊢
  | succ m =>
    have h' : (2 : ℝ) * (Fintype.card (Pair (m + 1)) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    linarith

/-- Nonemptiness of `Pair n` when `2 ≤ n`. -/
lemma nonempty_pair_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nonempty (Pair n) :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩

/-! ### Pairwise probability matrices, order statistics, and top-$k$ sets -/

/-- A pairwise winning-probability matrix $\rho \in [0, 1]^{n \times n}$ satisfying
$\rho_{ij} + \rho_{ji} = 1$ and $\rho_{ii} = 1 / 2$. -/
structure IsPairwiseProbMatrix {n : ℕ} (ρ : Fin n → Fin n → ℝ) : Prop where
  /-- Entries are nonnegative. -/
  nonneg : ∀ i j, 0 ≤ ρ i j
  /-- Entries are at most `1`. -/
  le_one : ∀ i j, ρ i j ≤ 1
  /-- Skew-symmetry around `1 / 2`: $\rho_{ij} + \rho_{ji} = 1$. -/
  symm : ∀ i j, ρ i j + ρ j i = 1
  /-- Diagonal entries equal `1 / 2`. -/
  diag : ∀ i, ρ i i = 1 / 2

/-- Average winning probability $\tau_i = \frac{1}{n} \sum_{j \in [n]} \rho_{ij}$. -/
noncomputable def avgWinProb {n : ℕ} (ρ : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, ρ i j

lemma avgWinProb_def {n : ℕ} (ρ : Fin n → Fin n → ℝ) (i : Fin n) :
    avgWinProb ρ i = (n : ℝ)⁻¹ * ∑ j : Fin n, ρ i j := by rfl

/-- Average winning probabilities lie in `[0, 1]`. -/
lemma avgWinProb_mem_Icc {n : ℕ} {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ)
    (i : Fin n) : avgWinProb ρ i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [avgWinProb_def]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ ↦ hρ.nonneg i j)
  · by_cases hn : n = 0
    · subst hn; simp
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [inv_mul_le_iff₀ hn', mul_one]
      calc ∑ j : Fin n, ρ i j ≤ ∑ _j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hρ.le_one i j
        _ = (n : ℝ) := by simp

/-- The `r`-th largest entry $\tau_{(r+1)}$ of `v : Fin n → ℝ` (0-indexed descending order). -/
noncomputable def orderStat {n : ℕ} (v : Fin n → ℝ) (r : Fin n) : ℝ :=
  v (Tuple.sortDesc v r)

lemma orderStat_def {n : ℕ} (v : Fin n → ℝ) (r : Fin n) :
    orderStat v r = v (Tuple.sortDesc v r) := by rfl

/-- Descending order statistics are antitone. -/
lemma antitone_orderStat {n : ℕ} (v : Fin n → ℝ) : Antitone (orderStat v) :=
  Tuple.antitone_sortDesc v

/-- A subset `S ⊆ Fin n` of size `k` is a top-$k$ set for `v` if every element of `S` has score
at least every element outside `S`. -/
def IsTopKSet {n : ℕ} (v : Fin n → ℝ) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, v j ≤ v i

@[simp] lemma isTopKSet_iff {n : ℕ} (v : Fin n → ℝ) (k : ℕ) (S : Finset (Fin n)) :
    IsTopKSet v k S ↔ S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, v j ≤ v i := Iff.rfl

/-- Canonical deterministic top-$k$ index set using `Tuple.sortDesc v` to break ties. -/
noncomputable def topKSet {n : ℕ} (v : Fin n → ℝ) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun r : Fin n ↦ r.1 < k).image (Tuple.sortDesc v)

lemma topKSet_def {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    topKSet v k = (Finset.univ.filter fun r : Fin n ↦ r.1 < k).image (Tuple.sortDesc v) := by rfl

/-- Membership characterization for `topKSet`. -/
lemma mem_topKSet_iff {n : ℕ} (v : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    i ∈ topKSet v k ↔ ((Tuple.sortDesc v).symm i).1 < k := by
  rw [topKSet_def, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa only [Equiv.symm_apply_apply, Finset.mem_filter, Finset.mem_univ, true_and] using hr
  · intro hi
    exact ⟨(Tuple.sortDesc v).symm i, by simp [hi], by simp⟩

/-- Monotonicity of `topKSet v k` in `k`. -/
lemma topKSet_subset_topKSet {n : ℕ} (v : Fin n → ℝ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    topKSet v k₁ ⊆ topKSet v k₂ := by
  intro i hi
  rw [mem_topKSet_iff] at hi ⊢
  omega

/-- Cardinality of `topKSet v k` when `k ≤ n`. -/
lemma card_topKSet {n : ℕ} (v : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    (topKSet v k).card = k := by
  rw [topKSet_def, Finset.card_image_of_injective _ (Tuple.sortDesc v).injective]
  have hbij : (Finset.univ.filter fun r : Fin n ↦ r.1 < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr hr
    · rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
  rw [hbij, Finset.card_range]

/-- `topKSet v k` is always a valid top-$k$ set when `k ≤ n`. -/
theorem isTopKSet_topKSet {n : ℕ} (v : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    IsTopKSet v k (topKSet v k) := by
  refine ⟨card_topKSet v hk, fun i hi j hj ↦ ?_⟩
  have hi' : ((Tuple.sortDesc v).symm i).1 < k := (mem_topKSet_iff v k i).mp hi
  have hj' : ¬ ((Tuple.sortDesc v).symm j).1 < k := mt (mem_topKSet_iff v k j).mpr hj
  have hle : (Tuple.sortDesc v).symm i ≤ (Tuple.sortDesc v).symm j :=
    show ((Tuple.sortDesc v).symm i).1 ≤ ((Tuple.sortDesc v).symm j).1 by omega
  have hanti : (v ∘ Tuple.sortDesc v) ((Tuple.sortDesc v).symm j) ≤
      (v ∘ Tuple.sortDesc v) ((Tuple.sortDesc v).symm i) :=
    Tuple.antitone_sortDesc v hle
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hanti

/-- Every element in `topKSet v k` has value at least the `k`-th order statistic. -/
lemma orderStat_le_of_mem_topKSet {n : ℕ} (v : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {i : Fin n} (hi : i ∈ topKSet v k) :
    orderStat v ⟨k - 1, by omega⟩ ≤ v i := by
  have hi' : ((Tuple.sortDesc v).symm i).1 < k := (mem_topKSet_iff v k i).mp hi
  have hle : (Tuple.sortDesc v).symm i ≤ ⟨k - 1, by omega⟩ :=
    show ((Tuple.sortDesc v).symm i).1 ≤ k - 1 by omega
  have hanti : (v ∘ Tuple.sortDesc v) ⟨k - 1, by omega⟩ ≤
      (v ∘ Tuple.sortDesc v) ((Tuple.sortDesc v).symm i) :=
    Tuple.antitone_sortDesc v hle
  rw [orderStat_def]
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hanti

/-- Every element outside `topKSet v k` has value at most the `(k+1)`-st order statistic. -/
lemma le_orderStat_of_not_mem_topKSet {n : ℕ} (v : Fin n → ℝ) {k : ℕ} (hkn : k < n)
    {j : Fin n} (hj : j ∉ topKSet v k) :
    v j ≤ orderStat v ⟨k, hkn⟩ := by
  have hj' : ¬ ((Tuple.sortDesc v).symm j).1 < k := mt (mem_topKSet_iff v k j).mpr hj
  have hle : ⟨k, hkn⟩ ≤ (Tuple.sortDesc v).symm j :=
    show k ≤ ((Tuple.sortDesc v).symm j).1 by omega
  have hanti : (v ∘ Tuple.sortDesc v) ((Tuple.sortDesc v).symm j) ≤
      (v ∘ Tuple.sortDesc v) ⟨k, hkn⟩ :=
    Tuple.antitone_sortDesc v hle
  rw [orderStat_def]
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hanti

/-- Uniqueness of top-$k$ set when strictly separated (`v j < v i` across the cut). -/
lemma eq_of_isTopKSet_of_strict {n : ℕ} {v : Fin n → ℝ} {k : ℕ} {S T : Finset (Fin n)}
    (hS : IsTopKSet v k S) (hT : IsTopKSet v k T)
    (hstrict : ∀ i ∈ S, ∀ j ∉ S, v j < v i) : T = S := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [hS.1, hT.1])
  intro j hj
  by_contra hjS
  have hex : ∃ i ∈ S, i ∉ T := by
    by_contra hall
    push Not at hall
    have hssub : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hall, fun h ↦ hjS (h ▸ hj)⟩
    have hlt := Finset.card_lt_card hssub
    rw [hS.1, hT.1] at hlt
    omega
  rcases hex with ⟨i, hiS, hiT⟩
  exact not_lt_of_ge (hT.2 j hj i hiT) (hstrict i hiS j hjS)

private lemma measurableSet_sortDesc_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {v : Fin n → ℝ | Tuple.sortDesc v = σ} := by
  have hsort : {v : Fin n → ℝ | Tuple.sortDesc v = σ} =
      ⋂ r : Fin n, ⋂ s : Fin n,
        if r < s then
          if σ r < σ s then {v : Fin n → ℝ | v (σ s) ≤ v (σ r)}
          else {v : Fin n → ℝ | v (σ s) < v (σ r)}
        else Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, eq_comm (a := Tuple.sortDesc v),
      Tuple.eq_sortDesc_iff, Tuple.isStable_iff_imp]
    constructor
    · rintro ⟨hanti, hstab⟩ r s
      split_ifs with hrs hσ
      · exact hanti (le_of_lt hrs)
      · have hle : v (σ s) ≤ v (σ r) := hanti (le_of_lt hrs)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · have hle_σ : σ r ≤ σ s := hstab heq.symm (by simpa using le_of_lt hrs)
          exact absurd (lt_of_le_of_ne hle_σ (fun hEq ↦ ne_of_lt hrs (σ.injective hEq))) hσ
      · trivial
    · intro h
      refine ⟨fun r s hrs ↦ ?_, fun i j heq hinv ↦ ?_⟩
      · rcases eq_or_lt_of_le hrs with rfl | hlt
        · exact le_rfl
        · have h' := h r s
          simp only [hlt, ↓reduceIte] at h'
          split_ifs at h'
          · exact h'
          · exact le_of_lt h'
      · rcases eq_or_lt_of_le hinv with hEq | hlt
        · exact le_of_eq (σ.symm.injective hEq)
        · have h' := h (σ⁻¹ i) (σ⁻¹ j)
          simp only [hlt, ↓reduceIte] at h'
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h'
          by_contra hnot
          have hlt_ij : ¬ i < j := fun hlt' ↦ hnot (le_of_lt hlt')
          simp only [hlt_ij, ↓reduceIte, Set.mem_ofPred_eq] at h'
          linarith
  rw [hsort]
  refine MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun s ↦ ?_
  split_ifs
  · exact measurableSet_le (measurable_pi_apply (σ s)) (measurable_pi_apply (σ r))
  · exact measurableSet_lt (measurable_pi_apply (σ s)) (measurable_pi_apply (σ r))
  · exact MeasurableSet.univ

/-- `topKSet · k : (Fin n → ℝ) → Finset (Fin n)` is Borel measurable. -/
theorem measurable_topKSet (n k : ℕ) : Measurable (fun v : Fin n → ℝ ↦ topKSet v k) := by
  intro U _
  rw [show U = ⋃ S ∈ U, ({S} : Set (Finset (Fin n))) by ext x; simp]
  rw [Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.toFinite U).countable fun S _ ↦ ?_
  have hpre : (fun v : Fin n → ℝ ↦ topKSet v k) ⁻¹' {S} =
      ⋃ σ : Equiv.Perm (Fin n),
        if (Finset.univ.filter fun r : Fin n ↦ r.1 < k).image σ = S
        then {v : Fin n → ℝ | Tuple.sortDesc v = σ} else ∅ := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, topKSet_def]
    constructor
    · intro hS
      refine ⟨Tuple.sortDesc v, ?_⟩
      simp [hS]
    · rintro ⟨σ, hσ⟩
      by_cases hEq : (Finset.univ.filter fun r : Fin n ↦ r.1 < k).image σ = S
      · simp only [hEq, ↓reduceIte, Set.mem_ofPred_eq] at hσ
        rw [hσ, hEq]
      · simp only [hEq, ↓reduceIte, Set.mem_empty_iff_false] at hσ
  rw [hpre]
  refine MeasurableSet.iUnion fun σ ↦ ?_
  split_ifs
  · exact measurableSet_sortDesc_eq n σ
  · exact MeasurableSet.empty

/-- Hamming distance $d_H(S, T) = |S \triangle T|$ between finite subsets of `Fin n`. -/
def setHammingDist {n : ℕ} (S T : Finset (Fin n)) : ℕ := (symmDiff S T).card

@[simp] lemma setHammingDist_def {n : ℕ} (S T : Finset (Fin n)) :
    setHammingDist S T = (symmDiff S T).card := by rfl

lemma setHammingDist_self {n : ℕ} (S : Finset (Fin n)) : setHammingDist S S = 0 := by
  simp [setHammingDist_def]

lemma setHammingDist_comm {n : ℕ} (S T : Finset (Fin n)) :
    setHammingDist S T = setHammingDist T S := by
  simp [setHammingDist_def, symmDiff_comm]

lemma setHammingDist_eq_zero_iff {n : ℕ} (S T : Finset (Fin n)) :
    setHammingDist S T = 0 ↔ S = T := by
  simp [setHammingDist_def]

lemma setHammingDist_triangle {n : ℕ} (S T U : Finset (Fin n)) :
    setHammingDist S U ≤ setHammingDist S T + setHammingDist T U := by
  rw [setHammingDist_def, setHammingDist_def, setHammingDist_def]
  calc (symmDiff S U).card
      ≤ (symmDiff S T ∪ symmDiff T U).card := Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
        tauto
    _ ≤ (symmDiff S T).card + (symmDiff T U).card := Finset.card_union_le _ _

/-- Core combinatorial tolerance lemma: if every item in `topKSet τ (k - m)` strictly beats every
item outside `topKSet τ (k + m)` under estimated scores `v`, then any top-$k$ set for `v` is within
Hamming distance `2 * m` of `topKSet τ k`. -/
theorem setHammingDist_le_two_mul_of_strict_sep {n k m : ℕ} {τ v : Fin n → ℝ}
    (hm : m ≤ k) (hkn : k + m ≤ n) {Shat : Finset (Fin n)} (hShat : IsTopKSet v k Shat)
    (hsep : ∀ a ∈ topKSet τ (k - m), ∀ b ∉ topKSet τ (k + m), v b < v a) :
    setHammingDist Shat (topKSet τ k) ≤ 2 * m := by
  have hk_le : k ≤ n := by omega
  have hcard_S : (topKSet τ k).card = k := card_topKSet τ hk_le
  have hsub_or : topKSet τ (k - m) ⊆ Shat ∨ Shat ⊆ topKSet τ (k + m) := by
    by_contra hnot
    push Not at hnot
    rcases Finset.not_subset.mp hnot.1 with ⟨a, ha_in, ha_out⟩
    rcases Finset.not_subset.mp hnot.2 with ⟨b, hb_in, hb_out⟩
    exact not_lt_of_ge (hShat.2 b hb_in a ha_out) (hsep a ha_in b hb_out)
  have hcard_inter : k - m ≤ (Shat ∩ topKSet τ k).card := by
    rcases hsub_or with hsub | hsub
    · have hsub' : topKSet τ (k - m) ⊆ Shat ∩ topKSet τ k :=
        Finset.subset_inter hsub (topKSet_subset_topKSet τ (Nat.sub_le k m))
      have hcard_le := Finset.card_le_card hsub'
      rw [card_topKSet τ (by omega)] at hcard_le
      exact hcard_le
    · have hsdiff : (Shat \ topKSet τ k) ⊆ topKSet τ (k + m) \ topKSet τ k :=
        Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl
      have hcard_diff : (Shat \ topKSet τ k).card ≤ m := by
        have hsubk := topKSet_subset_topKSet τ (Nat.le_add_right k m)
        calc (Shat \ topKSet τ k).card
            ≤ (topKSet τ (k + m) \ topKSet τ k).card := Finset.card_le_card hsdiff
          _ = (topKSet τ (k + m)).card - (topKSet τ k ∩ topKSet τ (k + m)).card :=
              Finset.card_sdiff
          _ = (topKSet τ (k + m)).card - (topKSet τ k).card := by
              rw [Finset.inter_eq_left.mpr hsubk]
          _ = m := by rw [card_topKSet τ hkn, hcard_S]; omega
      have hsum := Finset.card_sdiff_add_card_inter Shat (topKSet τ k)
      rw [hShat.1] at hsum
      omega
  have h1 := Finset.card_sdiff_add_card_inter Shat (topKSet τ k)
  have h2 := Finset.card_sdiff_add_card_inter (topKSet τ k) Shat
  rw [Finset.inter_comm] at h2
  rw [hShat.1] at h1
  rw [hcard_S] at h2
  have hdisj : Disjoint (Shat \ topKSet τ k) (topKSet τ k \ Shat) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsymm : (symmDiff Shat (topKSet τ k)).card =
      (Shat \ topKSet τ k).card + (topKSet τ k \ Shat).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  rw [setHammingDist_def, hsymm]
  omega

/-- Separation gap $\tau_{(k - m)} - \tau_{(k + m + 1)}$ (1-based) in 0-based `Fin n` indices. -/
noncomputable def gapAt {n : ℕ} (v : Fin n → ℝ) (k m : ℕ) (hk : m < k) (hkn : k + m < n) : ℝ :=
  orderStat v ⟨k - 1 - m, by omega⟩ - orderStat v ⟨k + m, hkn⟩

lemma gapAt_def {n : ℕ} (v : Fin n → ℝ) (k m : ℕ) (hk : m < k) (hkn : k + m < n) :
    gapAt v k m hk hkn = orderStat v ⟨k - 1 - m, by omega⟩ - orderStat v ⟨k + m, hkn⟩ := by rfl

/-- Nonparametric separated matrix class $\Theta(k, m, \Delta)$ requiring
$\tau_{(k - m)} - \tau_{(k + m + 1)} \ge \Delta$. -/
def NonparamClass (n k m : ℕ) (hk : m < k) (hkn : k + m < n) (gap : ℝ) :
    Set (Fin n → Fin n → ℝ) :=
  { ρ | IsPairwiseProbMatrix ρ ∧ gap ≤ gapAt (avgWinProb ρ) k m hk hkn }

@[simp] lemma mem_nonparamClass_iff {n k m : ℕ} {hk : m < k} {hkn : k + m < n} {gap : ℝ}
    {ρ : Fin n → Fin n → ℝ} :
    ρ ∈ NonparamClass n k m hk hkn gap ↔
      IsPairwiseProbMatrix ρ ∧ gap ≤ gapAt (avgWinProb ρ) k m hk hkn := Iff.rfl

/-- Any nonempty `NonparamClass` automatically satisfies `gap ≤ 1`. -/
lemma gap_le_one_of_mem_nonparamClass {n k m : ℕ} {hk : m < k} {hkn : k + m < n} {gap : ℝ}
    {ρ : Fin n → Fin n → ℝ} (hρ : ρ ∈ NonparamClass n k m hk hkn gap) : gap ≤ 1 := by
  rcases hρ with ⟨hmat, hgap⟩
  have h1 := (avgWinProb_mem_Icc hmat (Tuple.sortDesc (avgWinProb ρ) ⟨k - 1 - m, by omega⟩)).2
  have h2 := (avgWinProb_mem_Icc hmat (Tuple.sortDesc (avgWinProb ρ) ⟨k + m, hkn⟩)).1
  rw [gapAt_def, orderStat_def, orderStat_def] at hgap
  linarith

/-! ### Edge differential privacy: datasets, adjacency, and data-generating law -/

/-- Outcome of an unordered pair `(i, j)` (`i < j`) in the edge-DP model: unobserved,
`i` wins (`Y_{ij} = 1`), or `j` wins (`Y_{ij} = 0`). -/
inductive EdgeObs : Type
  | unobserved
  | firstWins
  | secondWins
  deriving DecidableEq

/-- Equivalence between `EdgeObs` and `Fin 3`. -/
def edgeObsEquivFin3 : EdgeObs ≃ Fin 3 where
  toFun
    | .unobserved => 0
    | .firstWins => 1
    | .secondWins => 2
  invFun
    | ⟨0, _⟩ => .unobserved
    | ⟨1, _⟩ => .firstWins
    | ⟨2, _⟩ => .secondWins
  left_inv := fun x ↦ by cases x <;> rfl
  right_inv := fun x ↦ by fin_cases x <;> rfl

/-- Finite enumeration of the three edge-observation states `EdgeObs`. -/
scoped instance instFintypeEdgeObs : Fintype EdgeObs :=
  Fintype.ofEquiv (Fin 3) edgeObsEquivFin3.symm

/-- Discrete measurable-space structure on `EdgeObs`. -/
scoped instance instMeasurableSpaceEdgeObs : MeasurableSpace EdgeObs := ⊤

/-- Proof that every subset of `EdgeObs` is measurable under `instMeasurableSpaceEdgeObs`. -/
scoped instance instDiscreteMeasurableSpaceEdgeObs : DiscreteMeasurableSpace EdgeObs :=
  ⟨fun _ ↦ trivial⟩

/-- An edge-DP pairwise comparison dataset assigning an observation to each pair `i < j`. -/
abbrev EdgeDataset (n : ℕ) : Type := Pair n → EdgeObs

/-- Single-pair adjacency: datasets differ on at most one unordered pair (add, remove, or flip). -/
def EdgePairAdj {n : ℕ} (Y Y' : EdgeDataset n) : Prop :=
  ∃ e₀ : Pair n, ∀ e ≠ e₀, Y e = Y' e

/-- Edge-swap adjacency from Section 2.1 of the paper: either the graphs coincide and one edge's
outcome flips, or one edge is removed and another edge is added with all shared edges equal. -/
def EdgeSwapAdj {n : ℕ} (Y Y' : EdgeDataset n) : Prop :=
  (∃ e₀ : Pair n, Y e₀ ≠ .unobserved ∧ Y' e₀ ≠ .unobserved ∧ ∀ e ≠ e₀, Y e = Y' e) ∨
  (∃ e₁ e₂ : Pair n, e₁ ≠ e₂ ∧ Y e₁ ≠ .unobserved ∧ Y' e₁ = .unobserved ∧
    Y e₂ = .unobserved ∧ Y' e₂ ≠ .unobserved ∧ ∀ e, e ≠ e₁ → e ≠ e₂ → Y e = Y' e)

/-- Full edge adjacency combining single-pair substitution and edge-swap adjacency. -/
def EdgeAdjacent {n : ℕ} (Y Y' : EdgeDataset n) : Prop :=
  EdgePairAdj Y Y' ∨ EdgeSwapAdj Y Y'

@[simp] lemma edgePairAdj_iff {n : ℕ} {Y Y' : EdgeDataset n} :
    EdgePairAdj Y Y' ↔ ∃ e₀ : Pair n, ∀ e ≠ e₀, Y e = Y' e := Iff.rfl

@[simp] lemma edgeSwapAdj_iff {n : ℕ} {Y Y' : EdgeDataset n} :
    EdgeSwapAdj Y Y' ↔
      (∃ e₀ : Pair n, Y e₀ ≠ .unobserved ∧ Y' e₀ ≠ .unobserved ∧ ∀ e ≠ e₀, Y e = Y' e) ∨
      (∃ e₁ e₂ : Pair n, e₁ ≠ e₂ ∧ Y e₁ ≠ .unobserved ∧ Y' e₁ = .unobserved ∧
        Y e₂ = .unobserved ∧ Y' e₂ ≠ .unobserved ∧ ∀ e, e ≠ e₁ → e ≠ e₂ → Y e = Y' e) := Iff.rfl

@[simp] lemma edgeAdjacent_iff {n : ℕ} {Y Y' : EdgeDataset n} :
    EdgeAdjacent Y Y' ↔ EdgePairAdj Y Y' ∨ EdgeSwapAdj Y Y' := Iff.rfl

lemma edgePairAdj_symm {n : ℕ} {Y Y' : EdgeDataset n} (h : EdgePairAdj Y Y') :
    EdgePairAdj Y' Y := by
  rcases h with ⟨e₀, he⟩
  exact ⟨e₀, fun e hne ↦ (he e hne).symm⟩

lemma edgeAdjacent_symm {n : ℕ} {Y Y' : EdgeDataset n} (h : EdgeAdjacent Y Y') :
    EdgeAdjacent Y' Y := by
  rcases h with h1 | (⟨e₀, h1, h2, h3⟩ | ⟨e₁, e₂, hne, h1, h2, h3, h4, h5⟩)
  · exact Or.inl (edgePairAdj_symm h1)
  · exact Or.inr (Or.inl ⟨e₀, h2, h1, fun e he ↦ (h3 e he).symm⟩)
  · exact Or.inr (Or.inr ⟨e₂, e₁, hne.symm, h4, h3, h2, h1, fun e ha hb ↦ (h5 e hb ha).symm⟩)

/-- Single-pair observation law under observation probability `p` and win probability `ρij`. -/
noncomputable def edgePairLaw (p ρij : ℝ) : Measure EdgeObs :=
  ENNReal.ofReal (1 - p) • Measure.dirac EdgeObs.unobserved +
  ENNReal.ofReal (p * ρij) • Measure.dirac EdgeObs.firstWins +
  ENNReal.ofReal (p * (1 - ρij)) • Measure.dirac EdgeObs.secondWins

lemma edgePairLaw_def (p ρij : ℝ) :
    edgePairLaw p ρij =
      ENNReal.ofReal (1 - p) • Measure.dirac EdgeObs.unobserved +
      ENNReal.ofReal (p * ρij) • Measure.dirac EdgeObs.firstWins +
      ENNReal.ofReal (p * (1 - ρij)) • Measure.dirac EdgeObs.secondWins := by rfl

/-- `edgePairLaw p ρij` is a probability measure whenever `p, ρij ∈ [0, 1]`. -/
theorem isProbabilityMeasure_edgePairLaw {p ρij : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ0 : 0 ≤ ρij) (hρ1 : ρij ≤ 1) :
    IsProbabilityMeasure (edgePairLaw p ρij) := by
  refine ⟨?_⟩
  rw [edgePairLaw_def]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by positivity),
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  convert ENNReal.ofReal_one
  ring

/-- Product data-generating distribution on `EdgeDataset n` with Erdős–Rényi parameter `p` and
pairwise probability matrix `ρ`. -/
noncomputable def edgeDataMeasure {n : ℕ} (p : ℝ) (ρ : Fin n → Fin n → ℝ) :
    Measure (EdgeDataset n) :=
  Measure.pi fun e : Pair n ↦ edgePairLaw p (ρ e.fst e.snd)

lemma edgeDataMeasure_def {n : ℕ} (p : ℝ) (ρ : Fin n → Fin n → ℝ) :
    edgeDataMeasure p ρ = Measure.pi fun e : Pair n ↦ edgePairLaw p (ρ e.fst e.snd) := by rfl

/-- `edgeDataMeasure p ρ` is a probability measure whenever `p ∈ [0, 1]` and `ρ` is a valid
pairwise probability matrix. -/
theorem isProbabilityMeasure_edgeDataMeasure {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) :
    IsProbabilityMeasure (edgeDataMeasure p ρ) := by
  have : ∀ e : Pair n, IsProbabilityMeasure (edgePairLaw p (ρ e.fst e.snd)) :=
    fun e ↦ isProbabilityMeasure_edgePairLaw hp0 hp1 (hρ.nonneg _ _) (hρ.le_one _ _)
  rw [edgeDataMeasure_def]
  infer_instance

/-- Indicator that item `i` wins the pair `e` in dataset `Y`. -/
def edgeWinIndicator {n : ℕ} (Y : EdgeDataset n) (i : Fin n) (e : Pair n) : ℝ :=
  if e.fst = i ∧ Y e = .firstWins then 1
  else if e.snd = i ∧ Y e = .secondWins then 1
  else 0

lemma edgeWinIndicator_def {n : ℕ} (Y : EdgeDataset n) (i : Fin n) (e : Pair n) :
    edgeWinIndicator Y i e =
      if e.fst = i ∧ Y e = .firstWins then 1
      else if e.snd = i ∧ Y e = .secondWins then 1
      else 0 := by rfl

/-- Total number of wins $N_i$ of item `i` in an edge-DP dataset. -/
def edgeWinCount {n : ℕ} (Y : EdgeDataset n) (i : Fin n) : ℝ :=
  ∑ e : Pair n, edgeWinIndicator Y i e

lemma edgeWinCount_def {n : ℕ} (Y : EdgeDataset n) (i : Fin n) :
    edgeWinCount Y i = ∑ e : Pair n, edgeWinIndicator Y i e := by rfl

/-- Algorithm 2 noisy win-count distribution: $N + W$ with $W_i \stackrel{\text{i.i.d.}}{\sim}
\mathrm{Laplace}(2 / \varepsilon)$. -/
noncomputable def edgeNoisyCountLaw {n : ℕ} (ε : ℝ) (Y : EdgeDataset n) : Measure (Fin n → ℝ) :=
  laplacePiMeasure (edgeWinCount Y) (2 / ε)

lemma edgeNoisyCountLaw_def {n : ℕ} (ε : ℝ) (Y : EdgeDataset n) :
    edgeNoisyCountLaw ε Y = laplacePiMeasure (edgeWinCount Y) (2 / ε) := by rfl

/-- Algorithm 2 top-$k$ output law: post-processing `edgeNoisyCountLaw ε Y` by `topKSet · k`. -/
noncomputable def edgeNoisyTopKLaw {n : ℕ} (ε : ℝ) (k : ℕ) (Y : EdgeDataset n) :
    Measure (Finset (Fin n)) :=
  (edgeNoisyCountLaw ε Y).map (fun v ↦ topKSet v k)

lemma edgeNoisyTopKLaw_def {n : ℕ} (ε : ℝ) (k : ℕ) (Y : EdgeDataset n) :
    edgeNoisyTopKLaw ε k Y = (edgeNoisyCountLaw ε Y).map (fun v ↦ topKSet v k) := by rfl

/-! ### Individual differential privacy: datasets, adjacency, and data-generating law -/

/-- An individual-DP dataset: each of `m` users performs `L` comparisons `(e, b)` where `e` is
an unordered pair `(i, j)` (`i < j`) and `b = true` iff `i` is preferred over `j`. -/
abbrev IndivDataset (n m L : ℕ) : Type := Fin m → Fin L → Pair n × Bool

/-- Individual adjacency: two datasets differ in at most one user's bundle of `L` comparisons. -/
def IndivAdjacent {n m L : ℕ} (D D' : IndivDataset n m L) : Prop :=
  ∃ k₀ : Fin m, ∀ k ≠ k₀, D k = D' k

@[simp] lemma indivAdjacent_iff {n m L : ℕ} {D D' : IndivDataset n m L} :
    IndivAdjacent D D' ↔ ∃ k₀ : Fin m, ∀ k ≠ k₀, D k = D' k := Iff.rfl

lemma indivAdjacent_symm {n m L : ℕ} {D D' : IndivDataset n m L} (h : IndivAdjacent D D') :
    IndivAdjacent D' D := by
  rcases h with ⟨k₀, hk⟩
  exact ⟨k₀, fun k hne ↦ (hk k hne).symm⟩

/-- Single with-replacement draw law: uniform pair from `Pair n`, outcome `true` with prob
`ρ e.fst e.snd` and `false` with prob `1 - ρ e.fst e.snd`. -/
noncomputable def indivSingleLaw {n : ℕ} (ρ : Fin n → Fin n → ℝ) : Measure (Pair n × Bool) :=
  ∑ e : Pair n,
    (ENNReal.ofReal ((Fintype.card (Pair n) : ℝ)⁻¹ * ρ e.fst e.snd) •
        Measure.dirac (e, true) +
     ENNReal.ofReal ((Fintype.card (Pair n) : ℝ)⁻¹ * (1 - ρ e.fst e.snd)) •
       Measure.dirac (e, false))

lemma indivSingleLaw_def {n : ℕ} (ρ : Fin n → Fin n → ℝ) :
    indivSingleLaw ρ = ∑ e : Pair n,
      (ENNReal.ofReal ((Fintype.card (Pair n) : ℝ)⁻¹ * ρ e.fst e.snd) •
          Measure.dirac (e, true) +
       ENNReal.ofReal ((Fintype.card (Pair n) : ℝ)⁻¹ * (1 - ρ e.fst e.snd)) •
         Measure.dirac (e, false)) := by rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, f i) E = ∑ i ∈ s, f i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- `indivSingleLaw ρ` is a probability measure whenever `2 ≤ n` and `ρ` is a valid pairwise
probability matrix. -/
theorem isProbabilityMeasure_indivSingleLaw {n : ℕ} (hn : 2 ≤ n) {ρ : Fin n → Fin n → ℝ}
    (hρ : IsPairwiseProbMatrix ρ) : IsProbabilityMeasure (indivSingleLaw ρ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Pair n) : ℝ) := by
    rw [card_pair_real]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  refine ⟨?_⟩
  rw [indivSingleLaw_def, finset_sum_measure_apply]
  have hterm : ∀ e : Pair n,
      (ENNReal.ofReal ((Fintype.card (Pair n) : ℝ)⁻¹ * ρ e.fst e.snd) •
          Measure.dirac (e, true) +
       ENNReal.ofReal ((Fintype.card (Pair n) : ℝ)⁻¹ * (1 - ρ e.fst e.snd)) •
         Measure.dirac (e, false)) Set.univ =
      ENNReal.ofReal (Fintype.card (Pair n) : ℝ)⁻¹ := fun e ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos)) (hρ.nonneg _ _))
      (mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos)) (sub_nonneg.mpr (hρ.le_one _ _)))]
    congr 1; ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_inv_cancel₀ (ne_of_gt hcard_pos), ENNReal.ofReal_one]

/-- Single user's i.i.d. bundle of `L` comparisons. -/
noncomputable def indivUserLaw {n : ℕ} (L : ℕ) (ρ : Fin n → Fin n → ℝ) :
    Measure (Fin L → Pair n × Bool) :=
  Measure.pi fun _ : Fin L ↦ indivSingleLaw ρ

lemma indivUserLaw_def {n : ℕ} (L : ℕ) (ρ : Fin n → Fin n → ℝ) :
    indivUserLaw L ρ = Measure.pi fun _ : Fin L ↦ indivSingleLaw ρ := by rfl

/-- Full individual-DP data-generating distribution across `m` users and `L` draws per user. -/
noncomputable def indivDataMeasure {n : ℕ} (m L : ℕ) (ρ : Fin n → Fin n → ℝ) :
    Measure (IndivDataset n m L) :=
  Measure.pi fun _ : Fin m ↦ indivUserLaw L ρ

lemma indivDataMeasure_def {n : ℕ} (m L : ℕ) (ρ : Fin n → Fin n → ℝ) :
    indivDataMeasure m L ρ = Measure.pi fun _ : Fin m ↦ indivUserLaw L ρ := by rfl

/-- `indivDataMeasure m L ρ` is a probability measure whenever `2 ≤ n` and `ρ` is valid. -/
theorem isProbabilityMeasure_indivDataMeasure {n m L : ℕ} (hn : 2 ≤ n)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) :
    IsProbabilityMeasure (indivDataMeasure m L ρ) := by
  have : IsProbabilityMeasure (indivSingleLaw ρ) := isProbabilityMeasure_indivSingleLaw hn hρ
  have : IsProbabilityMeasure (indivUserLaw L ρ) := by rw [indivUserLaw_def]; infer_instance
  rw [indivDataMeasure_def]
  infer_instance

/-- Indicator that item `i` wins a single comparison draw `(e, b)`. -/
def drawWinIndicator {n : ℕ} (i : Fin n) (c : Pair n × Bool) : ℝ :=
  if (c.1.fst = i ∧ c.2 = true) ∨ (c.1.snd = i ∧ c.2 = false) then 1 else 0

lemma drawWinIndicator_def {n : ℕ} (i : Fin n) (c : Pair n × Bool) :
    drawWinIndicator i c =
      if (c.1.fst = i ∧ c.2 = true) ∨ (c.1.snd = i ∧ c.2 = false) then 1 else 0 := by rfl

/-- Total number of wins $N_i$ of item `i` in an individual-DP dataset. -/
def indivWinCount {n m L : ℕ} (D : IndivDataset n m L) (i : Fin n) : ℝ :=
  ∑ k : Fin m, ∑ l : Fin L, drawWinIndicator i (D k l)

lemma indivWinCount_def {n m L : ℕ} (D : IndivDataset n m L) (i : Fin n) :
    indivWinCount D i = ∑ k : Fin m, ∑ l : Fin L, drawWinIndicator i (D k l) := by rfl

/-- Algorithm 3 noisy win-count distribution parameterized by Laplace scale `b`. -/
noncomputable def indivNoisyCountLaw {n m L : ℕ} (b : ℝ) (D : IndivDataset n m L) :
    Measure (Fin n → ℝ) :=
  laplacePiMeasure (indivWinCount D) b

lemma indivNoisyCountLaw_def {n m L : ℕ} (b : ℝ) (D : IndivDataset n m L) :
    indivNoisyCountLaw b D = laplacePiMeasure (indivWinCount D) b := by rfl

/-- Algorithm 3 top-$k$ output law parameterized by Laplace scale `b`. -/
noncomputable def indivNoisyTopKLaw {n m L : ℕ} (b : ℝ) (k : ℕ) (D : IndivDataset n m L) :
    Measure (Finset (Fin n)) :=
  (indivNoisyCountLaw b D).map (fun v ↦ topKSet v k)

lemma indivNoisyTopKLaw_def {n m L : ℕ} (b : ℝ) (k : ℕ) (D : IndivDataset n m L) :
    indivNoisyTopKLaw b k D = (indivNoisyCountLaw b D).map (fun v ↦ topKSet v k) := by rfl

end Papers.arxiv_2507_09388
