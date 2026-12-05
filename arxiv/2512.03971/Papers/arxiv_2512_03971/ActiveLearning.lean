module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zunchen Huang, Chenglu Jin, "Approximate
   Optimal Active Learning of Decision Trees", arXiv:2512.03971,
   https://arxiv.org/abs/2512.03971. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.VersionSpace
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_03971.CNFEncoding
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Version Space, Approximate Halving, Geometric Decay, and SAMCAL

This module formalizes the active-learning theory and algorithm from Sections 2 and 3 of
Zunchen Huang and Chenglu Jin, *Approximate Optimal Active Learning of Decision Trees*
(`arXiv:2512.03971`), bridging directly to the upstream `Cslib` version-space definitions
(`Cslib.MachineLearning.PACLearning.VersionSpace` and
`Cslib.MachineLearning.OnlineLearning.MistakeBound.versionSpace`) and to the CNF encoding in
`Papers.arxiv_2512_03971.CNFEncoding`.

## Main definitions

* `Papers.arxiv_2512_03971.treeVersionSpace`: list-indexed version space `V_t ⊆ ℋ_{d,n}`.
* `Papers.arxiv_2512_03971.treeConceptClass`: Boolean concept class computed by `ℋ_{d,n}`.
* `Papers.arxiv_2512_03971.splitZero`, `splitOne`, `exactScore`: version-space splits `V_t^0`,
  `V_t^1` and exact halving score `min(|V_t^0|, |V_t^1|)` (Section 2.4).
* `Papers.arxiv_2512_03971.IsEpsApprox`: multiplicative `(1 + ε)`-approximation predicate for
  `ApproxMC` model counts (Section 2.5).
* `Papers.arxiv_2512_03971.selectBestQuery`, `SamcalResult`, `samcal`: formal model of
  Algorithms 1 and 2 (`\label{algo:high}`, Section 3).

## Main results

* `Papers.arxiv_2512_03971.image_eval_treeVersionSpace_eq_mistakeBound_versionSpace` and
  `image_eval_versionSpaceFinset_eq_pac_versionSpace`: exact bridges to upstream `Cslib` version
  spaces.
* `Papers.arxiv_2512_03971.maximizes_exactScore_iff_minimizes_worstCase`: maximizing
  `min(|V_t^0|, |V_t^1|)` is equivalent to minimizing the worst-case remaining size
  `max(|V_t^0|, |V_t^1|)`.
* `Papers.arxiv_2512_03971.approx_optimal_query_ratio` and `card_le_one_of_epsApprox_le_one`:
  `(1 + ε)⁻²`-optimality guarantee of approximate-counting query selection and soundness of the
  `c̃_new ≤ 1` unique-hypothesis stopping condition for `ε < 1`.
* `Papers.arxiv_2512_03971.exact_halving_iter_nat`, `geometric_decay_iter`, and
  `query_bound_of_geometric_decay`: geometric version-space decay and logarithmic query bounds
  (Section 2.6).
* `Papers.arxiv_2512_03971.samcal_queries_le_maxRounds`, `samcal_queries_nodup`,
  `samcal_uniqueTree_sound`, `samcal_funcEquivTree_sound`, and
  `samcal_exhausted_all_inputs_funcEquiv`: termination, non-redundancy, and soundness of SAMCAL.
-/

public section

namespace Papers.arxiv_2512_03971

open Cslib.MachineLearning

/-! ### Version space and bridges to `Cslib` (Sections 2.2–2.3) -/

/-- List-indexed version space `V_t = {h ∈ ℋ_{d,n} | ∀ (x, y) ∈ qs, h(x) = y}` (Section 2.2). -/
def treeVersionSpace (d n : ℕ) (qs : List ((Fin n → Bool) × Bool)) :
    Finset (FullDecisionTree d (Fin n) Bool) :=
  Finset.univ.filter fun t => ∀ p ∈ qs, t.eval p.1 = p.2

theorem mem_treeVersionSpace_iff {d n : ℕ} {qs : List ((Fin n → Bool) × Bool)}
    {t : FullDecisionTree d (Fin n) Bool} :
    t ∈ treeVersionSpace d n qs ↔ ∀ p ∈ qs, t.eval p.1 = p.2 := by
  simp [treeVersionSpace]

@[simp] theorem treeVersionSpace_nil (d n : ℕ) :
    treeVersionSpace d n [] = Finset.univ := by
  ext t
  simp [treeVersionSpace]

theorem card_treeVersionSpace_nil (d n : ℕ) :
    (treeVersionSpace d n []).card = n ^ (2 ^ d - 1) * 2 ^ (2 ^ d) := by
  rw [treeVersionSpace_nil, Finset.card_univ, card_fullDecisionTree]

theorem treeVersionSpace_append_singleton (d n : ℕ) (qs : List ((Fin n → Bool) × Bool))
    (x : Fin n → Bool) (y : Bool) :
    treeVersionSpace d n (qs ++ [(x, y)]) =
      (treeVersionSpace d n qs).filter (fun t => t.eval x = y) := by
  ext t
  simp only [mem_treeVersionSpace_iff, Finset.mem_filter, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), h (x, y) (Or.inr rfl)⟩
  · rintro ⟨hqs, hxy⟩ p (hp | rfl)
    · exact hqs p hp
    · exact hxy

theorem treeVersionSpace_subset_of_append (d n : ℕ) (qs₁ qs₂ : List ((Fin n → Bool) × Bool)) :
    treeVersionSpace d n (qs₁ ++ qs₂) ⊆ treeVersionSpace d n qs₁ := by
  intro t ht
  rw [mem_treeVersionSpace_iff] at ht ⊢
  exact fun p hp => ht p (List.mem_append_left qs₂ hp)

/-- Convert a list of queries into the `Fin qs.length`-indexed sample used by `CNFEncoding`. -/
def listToSample {n : ℕ} (qs : List ((Fin n → Bool) × Bool)) :
    Fin qs.length → (Fin n → Bool) × Bool :=
  fun r => qs[r]

/-- Exact equality between list-indexed `treeVersionSpace` and `Fin`-indexed
`versionSpaceFinset`, linking active learning directly to `CNFEncoding`. -/
theorem treeVersionSpace_eq_versionSpaceFinset (d n : ℕ) (qs : List ((Fin n → Bool) × Bool)) :
    treeVersionSpace d n qs = versionSpaceFinset d n Bool (listToSample qs) := by
  ext t
  rw [mem_treeVersionSpace_iff, mem_versionSpaceFinset_iff]
  constructor
  · intro h r
    exact h (qs[r]) (List.getElem_mem r.isLt)
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact h ⟨i, hi⟩

/-- Concept class of Boolean functions computable by full depth-`d` decision trees over `n`
features, expressed in `Cslib.MachineLearning.PACLearning.ConceptClass`. -/
def treeConceptClass (d n : ℕ) : PACLearning.ConceptClass (Fin n → Bool) Bool :=
  Set.range (FullDecisionTree.eval (d := d) (ι := Fin n) (β := Bool))

/-- Bridge to `Cslib.MachineLearning.OnlineLearning.MistakeBound.versionSpace`: the functions
computed by trees in `treeVersionSpace d n qs` are precisely the mistake-bound version space of
`treeConceptClass d n` on `qs`. -/
theorem image_eval_treeVersionSpace_eq_mistakeBound_versionSpace
    (d n : ℕ) (qs : List ((Fin n → Bool) × Bool)) :
    ((treeVersionSpace d n qs).image FullDecisionTree.eval : Set ((Fin n → Bool) → Bool)) =
      OnlineLearning.MistakeBound.versionSpace (treeConceptClass d n) qs := by
  ext f
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_treeVersionSpace_iff,
    OnlineLearning.MistakeBound.mem_versionSpace, treeConceptClass, Set.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, ht⟩
  · rintro ⟨⟨t, rfl⟩, hqs⟩
    exact ⟨t, hqs, rfl⟩

/-- Bridge to `Cslib.MachineLearning.PACLearning.VersionSpace`: the functions computed by trees
in `versionSpaceFinset d n Bool qs` are precisely the PAC-learning version space of
`treeConceptClass d n` on the labeled sample `qs`. -/
theorem image_eval_versionSpaceFinset_eq_pac_versionSpace {d n m : ℕ}
    (qs : PACLearning.LabeledSample (Fin n → Bool) Bool m) :
    ((versionSpaceFinset d n Bool qs).image FullDecisionTree.eval : Set ((Fin n → Bool) → Bool)) =
      PACLearning.VersionSpace (treeConceptClass d n) qs := by
  ext f
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_versionSpaceFinset_iff,
    PACLearning.mem_versionSpace_iff, treeConceptClass, Set.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, ht⟩
  · rintro ⟨⟨t, rfl⟩, hqs⟩
    exact ⟨t, hqs, rfl⟩

/-! ### Exact and approximate halving analysis (Sections 2.4–2.5) -/

/-- Subset `V^0(x) = {h ∈ V | h(x) = 0}` of hypotheses outputting `false` on `x` (Section 2.4). -/
def splitZero {d n : ℕ} (V : Finset (FullDecisionTree d (Fin n) Bool)) (x : Fin n → Bool) :
    Finset (FullDecisionTree d (Fin n) Bool) :=
  V.filter fun t => t.eval x = false

/-- Subset `V^1(x) = {h ∈ V | h(x) = 1}` of hypotheses outputting `true` on `x` (Section 2.4). -/
def splitOne {d n : ℕ} (V : Finset (FullDecisionTree d (Fin n) Bool)) (x : Fin n → Bool) :
    Finset (FullDecisionTree d (Fin n) Bool) :=
  V.filter fun t => t.eval x = true

/-- Exact halving score `min(|V^0(x)|, |V^1(x)|)` of candidate query `x` (Section 2.4). -/
def exactScore {d n : ℕ} (V : Finset (FullDecisionTree d (Fin n) Bool)) (x : Fin n → Bool) : ℕ :=
  min (splitZero V x).card (splitOne V x).card

theorem card_splitZero_add_card_splitOne {d n : ℕ}
    (V : Finset (FullDecisionTree d (Fin n) Bool)) (x : Fin n → Bool) :
    (splitZero V x).card + (splitOne V x).card = V.card := by
  have hdisj : Disjoint (splitZero V x) (splitOne V x) := by
    rw [splitZero, splitOne, Finset.disjoint_filter]
    intro t _ h0 h1
    exact Bool.false_ne_true (h0.symm.trans h1)
  have hunion : splitZero V x ∪ splitOne V x = V := by
    ext t
    simp only [Finset.mem_union, splitZero, splitOne, Finset.mem_filter]
    constructor
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    · intro ht
      cases t.eval x
      · exact Or.inl ⟨ht, rfl⟩
      · exact Or.inr ⟨ht, rfl⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

theorem max_split_eq_sub_exactScore {d n : ℕ}
    (V : Finset (FullDecisionTree d (Fin n) Bool)) (x : Fin n → Bool) :
    max (splitZero V x).card (splitOne V x).card = V.card - exactScore V x := by
  have hsum := card_splitZero_add_card_splitOne V x
  unfold exactScore
  omega

theorem exactScore_le_half {d n : ℕ}
    (V : Finset (FullDecisionTree d (Fin n) Bool)) (x : Fin n → Bool) :
    2 * exactScore V x ≤ V.card := by
  have hsum := card_splitZero_add_card_splitOne V x
  unfold exactScore
  omega

/-- Semantic characterization of `exactScore` on `treeVersionSpace` in terms of the two
one-query extensions `qs ++ [(x, false)]` and `qs ++ [(x, true)]`. -/
theorem exactScore_treeVersionSpace_eq (d n : ℕ) (qs : List ((Fin n → Bool) × Bool))
    (x : Fin n → Bool) :
    exactScore (treeVersionSpace d n qs) x =
      min (treeVersionSpace d n (qs ++ [(x, false)])).card
        (treeVersionSpace d n (qs ++ [(x, true)])).card := by
  unfold exactScore splitZero splitOne
  rw [treeVersionSpace_append_singleton, treeVersionSpace_append_singleton]

theorem card_filter_eval_le_sub_exactScore {d n : ℕ}
    (V : Finset (FullDecisionTree d (Fin n) Bool)) (x : Fin n → Bool) (y : Bool) :
    (V.filter fun t => t.eval x = y).card ≤ V.card - exactScore V x := by
  rw [← max_split_eq_sub_exactScore V x]
  cases y
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Maximizing `min(|V^0(x)|, |V^1(x)|)` over a candidate set `S` is equivalent to minimizing the
worst-case remaining version space `max(|V^0(x)|, |V^1(x)|)` (Section 2.4). -/
theorem maximizes_exactScore_iff_minimizes_worstCase {d n : ℕ}
    (V : Finset (FullDecisionTree d (Fin n) Bool)) (S : Set (Fin n → Bool))
    (xStar : Fin n → Bool) :
    (∀ x ∈ S, exactScore V x ≤ exactScore V xStar) ↔
      (∀ x ∈ S, max (splitZero V xStar).card (splitOne V xStar).card ≤
        max (splitZero V x).card (splitOne V x).card) := by
  constructor
  · intro h x hx
    rw [max_split_eq_sub_exactScore, max_split_eq_sub_exactScore]
    exact Nat.sub_le_sub_left (h x hx) V.card
  · intro h x hx
    have hle := h x hx
    rw [max_split_eq_sub_exactScore, max_split_eq_sub_exactScore] at hle
    have h1 := exactScore_le_half V x
    have h2 := exactScore_le_half V xStar
    omega

/-- Multiplicative `(1 + ε)`-approximation relation for `ApproxMC` (Sections 2.5 and 7):
`(1 / (1 + ε)) * exact ≤ approx ≤ (1 + ε) * exact`. -/
def IsEpsApprox (ε exact approx : ℝ) : Prop :=
  (1 / (1 + ε)) * exact ≤ approx ∧ approx ≤ (1 + ε) * exact

theorem isEpsApprox_self {ε exact : ℝ} (hε : 0 ≤ ε) (hex : 0 ≤ exact) :
    IsEpsApprox ε exact exact := by
  have hpos : 0 < 1 + ε := by linarith
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hpos]
    nlinarith
  · nlinarith

/-- Taking the minimum of two `ε`-approximate split counts yields an `ε`-approximation of the exact
halving score `min(|V^0|, |V^1|)` (Section 2.5). -/
theorem min_isEpsApprox {ε a b c₀ c₁ : ℝ} (hε : 0 ≤ ε)
    (h0 : IsEpsApprox ε a c₀) (h1 : IsEpsApprox ε b c₁) :
    IsEpsApprox ε (min a b) (min c₀ c₁) := by
  have h1pos : 0 ≤ 1 + ε := by linarith
  have hinv : 0 ≤ 1 / (1 + ε) := by positivity
  constructor
  · exact le_min
      (le_trans (mul_le_mul_of_nonneg_left (min_le_left a b) hinv) h0.1)
      (le_trans (mul_le_mul_of_nonneg_left (min_le_right a b) hinv) h1.1)
  · exact le_trans (min_le_min h0.2 h1.2)
      (by rw [← mul_min_of_nonneg _ _ h1pos])

/-- **Approximate Optimal Query Selection Guarantee (Section 2.5)**:
if `c₀(x)` and `c₁(x)` are multiplicative `(1 + ε)`-approximations of `|V^0(x)|` and `|V^1(x)|`
for every candidate query `x ∈ S`, and `xStar ∈ S` maximizes `min (c₀ x) (c₁ x)` over `S`, then
the exact halving score of `xStar` is within a `(1 + ε)⁻²` factor of optimal. -/
theorem approx_optimal_query_ratio {d n : ℕ}
    {V : Finset (FullDecisionTree d (Fin n) Bool)} {S : Set (Fin n → Bool)}
    {ε : ℝ} (hε : 0 ≤ ε) {c₀ c₁ : (Fin n → Bool) → ℝ}
    (hc0 : ∀ x ∈ S, IsEpsApprox ε ((splitZero V x).card : ℝ) (c₀ x))
    (hc1 : ∀ x ∈ S, IsEpsApprox ε ((splitOne V x).card : ℝ) (c₁ x))
    {xStar : Fin n → Bool} (hxStar : xStar ∈ S)
    (hmax : ∀ x ∈ S, min (c₀ x) (c₁ x) ≤ min (c₀ xStar) (c₁ xStar)) :
    ∀ x ∈ S, (1 / (1 + ε) ^ 2) * (exactScore V x : ℝ) ≤ (exactScore V xStar : ℝ) := by
  intro x hx
  have hpos : 0 < 1 + ε := by linarith
  have hsx := min_isEpsApprox hε (hc0 x hx) (hc1 x hx)
  have hsStar := min_isEpsApprox hε (hc0 xStar hxStar) (hc1 xStar hxStar)
  have hmin_cast : ∀ z, (exactScore V z : ℝ) =
      min ((splitZero V z).card : ℝ) ((splitOne V z).card : ℝ) := by
    intro z
    simp [exactScore]
  rw [hmin_cast x, hmin_cast xStar]
  have hchain : (1 / (1 + ε)) * min ((splitZero V x).card : ℝ) ((splitOne V x).card : ℝ) ≤
      (1 + ε) * min ((splitZero V xStar).card : ℝ) ((splitOne V xStar).card : ℝ) :=
    le_trans hsx.1 (le_trans (hmax x hx) hsStar.2)
  have hdiv :
      (1 / (1 + ε) ^ 2) * min ((splitZero V x).card : ℝ) ((splitOne V x).card : ℝ) =
      ((1 / (1 + ε)) * min ((splitZero V x).card : ℝ) ((splitOne V x).card : ℝ)) / (1 + ε) := by
    field_simp
  rw [hdiv, div_le_iff₀ hpos]
  linarith

/-- Worst-case remaining version-space bound under `(1 + ε)`-approximate model counting. -/
theorem approx_optimal_worstCase_decay {d n : ℕ}
    {V : Finset (FullDecisionTree d (Fin n) Bool)} {S : Set (Fin n → Bool)}
    {ε : ℝ} (hε : 0 ≤ ε) {c₀ c₁ : (Fin n → Bool) → ℝ}
    (hc0 : ∀ x ∈ S, IsEpsApprox ε ((splitZero V x).card : ℝ) (c₀ x))
    (hc1 : ∀ x ∈ S, IsEpsApprox ε ((splitOne V x).card : ℝ) (c₁ x))
    {xStar : Fin n → Bool} (hxStar : xStar ∈ S)
    (hmax : ∀ x ∈ S, min (c₀ x) (c₁ x) ≤ min (c₀ xStar) (c₁ xStar))
    (y : Bool) :
    ∀ x ∈ S,
      ((V.filter fun t => t.eval xStar = y).card : ℝ) ≤
        (V.card : ℝ) - (1 / (1 + ε) ^ 2) * (exactScore V x : ℝ) := by
  intro x hx
  have hcard : (V.filter fun t => t.eval xStar = y).card ≤ V.card - exactScore V xStar :=
    card_filter_eval_le_sub_exactScore V xStar y
  have hle : exactScore V xStar ≤ V.card := by
    have := exactScore_le_half V xStar
    omega
  have hcast : ((V.filter fun t => t.eval xStar = y).card : ℝ) ≤
      (V.card : ℝ) - (exactScore V xStar : ℝ) := by
    have hnat : (V.filter fun t => t.eval xStar = y).card + exactScore V xStar ≤ V.card := by
      omega
    have hreal : ((V.filter fun t => t.eval xStar = y).card : ℝ) + (exactScore V xStar : ℝ) ≤
        (V.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hratio := approx_optimal_query_ratio hε hc0 hc1 hxStar hmax x hx
  linarith

/-- **Unique-Hypothesis Stopping Soundness (Algorithm 2, line 225)**:
when the approximate model counter has relative error `0 ≤ ε < 1` and reports `c ≤ 1`, the exact
version space has cardinality at most `1`. -/
theorem card_le_one_of_epsApprox_le_one {α : Type*} {V : Finset α} {ε c : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (happrox : IsEpsApprox ε (V.card : ℝ) c) (hc : c ≤ 1) :
    V.card ≤ 1 := by
  have hpos : 0 < 1 + ε := by linarith
  have h1 : (V.card : ℝ) / (1 + ε) ≤ 1 := by
    have := le_trans happrox.1 hc
    rwa [one_div_mul_eq_div] at this
  have h2 : (V.card : ℝ) ≤ 1 * (1 + ε) := (div_le_iff₀ hpos).mp h1
  have hlt : (V.card : ℝ) < 2 := by linarith
  have hnat : V.card < 2 := by exact_mod_cast hlt
  omega

/-! ### Geometric decay and logarithmic query complexity (Section 2.6) -/

/-- One-step geometric decay: if query `x` achieves halving fraction `α` (i.e.
`exactScore V x ≥ α * |V|`), then either oracle outcome leaves at most `(1 - α) * |V|` trees. -/
theorem geometric_decay_step {d n : ℕ}
    {V : Finset (FullDecisionTree d (Fin n) Bool)} {x : Fin n → Bool} {α : ℝ}
    (hscore : α * (V.card : ℝ) ≤ (exactScore V x : ℝ)) (y : Bool) :
    ((V.filter fun t => t.eval x = y).card : ℝ) ≤ (1 - α) * (V.card : ℝ) := by
  have hcard := card_filter_eval_le_sub_exactScore V x y
  have hle : exactScore V x ≤ V.card := by
    have := exactScore_le_half V x
    omega
  have hnat : (V.filter fun t => t.eval x = y).card + exactScore V x ≤ V.card := by omega
  have hreal : ((V.filter fun t => t.eval x = y).card : ℝ) + (exactScore V x : ℝ) ≤
      (V.card : ℝ) := by exact_mod_cast hnat
  linarith

/-- Iterated geometric decay of version-space cardinalities (Section 2.6):
if `|V_{k+1}| ≤ (1 - α) * |V_k|` for each step `k < t`, then `|V_t| ≤ (1 - α)^t * |V_0|`. -/
theorem geometric_decay_iter {v : ℕ → ℕ} {α : ℝ} (hα : α ≤ 1) :
    ∀ t : ℕ, (∀ k < t, (v (k + 1) : ℝ) ≤ (1 - α) * (v k : ℝ)) →
      (v t : ℝ) ≤ (1 - α) ^ t * (v 0 : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp
  | succ t ih =>
    intro hstep
    have hprev := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hlast := hstep t (Nat.lt_succ_self t)
    have hnonneg : 0 ≤ 1 - α := by linarith
    calc
      (v (t + 1) : ℝ) ≤ (1 - α) * (v t : ℝ) := hlast
      _ ≤ (1 - α) * ((1 - α) ^ t * (v 0 : ℝ)) := mul_le_mul_of_nonneg_left hprev hnonneg
      _ = (1 - α) ^ (t + 1) * (v 0 : ℝ) := by rw [pow_succ']; ring

/-- Exact halving decay in `ℕ`: if each step halves the version space (`2 * |V_{k+1}| ≤ |V_k|`),
then `2 ^ t * |V_t| ≤ |V_0|`, yielding `t ≤ ⌊log₂ |V_0|⌋` while `|V_t| ≥ 1` (Section 2.6). -/
theorem exact_halving_iter_nat {v : ℕ → ℕ} :
    ∀ t : ℕ, (∀ k < t, 2 * v (k + 1) ≤ v k) → 2 ^ t * v t ≤ v 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    simp
  | succ t ih =>
    intro hstep
    have hprev := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hlast := hstep t (Nat.lt_succ_self t)
    calc
      2 ^ (t + 1) * v (t + 1) = 2 ^ t * (2 * v (t + 1)) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 2 ^ t * v t := Nat.mul_le_mul_left _ hlast
      _ ≤ v 0 := hprev

/-- Exact halving logarithmic query bound on `ℋ_{d,n}` (Section 2.6 + Lemma 1):
if `v 0 = |ℋ_{d,n}|`, every step halves `v`, and `1 ≤ v t`, then
`t ≤ Nat.log 2 (n ^ (2 ^ d - 1) * 2 ^ (2 ^ d))`. -/
theorem exact_halving_query_bound_fullDecisionTree {d n t : ℕ} {v : ℕ → ℕ}
    (hv0 : v 0 = Fintype.card (FullDecisionTree d (Fin n) Bool))
    (hstep : ∀ k < t, 2 * v (k + 1) ≤ v k) (hvt : 1 ≤ v t) :
    t ≤ Nat.log 2 (n ^ (2 ^ d - 1) * 2 ^ (2 ^ d)) := by
  have hpow : 2 ^ t ≤ n ^ (2 ^ d - 1) * 2 ^ (2 ^ d) := by
    have h := exact_halving_iter_nat t hstep
    rw [hv0, card_fullDecisionTree] at h
    have h1 : 2 ^ t ≤ 2 ^ t * v t := Nat.le_mul_of_pos_right _ hvt
    exact le_trans h1 h
  exact Nat.le_log_of_pow_le (by decide) hpow

/-- Real logarithmic query bound under `(1 - α)` geometric decay (Section 2.6):
if `0 < α < 1`, `1 ≤ v t`, and `|V_{k+1}| ≤ (1 - α) * |V_k|` for `k < t`, then
`t ≤ log |V_0| / log (1 / (1 - α))`. -/
theorem query_bound_of_geometric_decay {v : ℕ → ℕ} {α : ℝ} {t : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hstep : ∀ k < t, (v (k + 1) : ℝ) ≤ (1 - α) * (v k : ℝ))
    (hvt : 1 ≤ v t) :
    (t : ℝ) ≤ Real.log (v 0 : ℝ) / Real.log (1 / (1 - α)) := by
  have h1m_pos : 0 < 1 - α := by linarith
  have h1m_lt : 1 - α < 1 := by linarith
  have hinv_gt : 1 < 1 / (1 - α) := by
    rw [one_lt_div h1m_pos]
    exact h1m_lt
  have hlog_pos : 0 < Real.log (1 / (1 - α)) := Real.log_pos hinv_gt
  have hiter := geometric_decay_iter (le_of_lt hα1) t hstep
  have hvt_real : (1 : ℝ) ≤ (v t : ℝ) := by exact_mod_cast hvt
  have hpow_le : (1 / (1 - α)) ^ t ≤ (v 0 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (1 - α) ^ t * (v 0 : ℝ) := le_trans hvt_real hiter
    have hpow_pos : 0 < (1 - α) ^ t := pow_pos h1m_pos t
    rw [one_div, inv_pow, inv_eq_one_div, div_le_iff₀ hpow_pos]
    linarith
  have hpow_pos : 0 < (1 / (1 - α)) ^ t := pow_pos (by positivity) t
  have hlog_le : Real.log ((1 / (1 - α)) ^ t) ≤ Real.log (v 0 : ℝ) :=
    Real.log_le_log hpow_pos hpow_le
  rw [Real.log_pow] at hlog_le
  exact (le_div_iff₀ hlog_pos).mpr hlog_le

/-! ### SAMCAL Algorithm (Section 3, Algorithms 1 & 2) -/

/-- Deterministically select an input maximizing `score` over a non-empty list of unqueried
candidate inputs (Algorithm 2, lines 213–218). -/
noncomputable def selectBestQuery {α : Type*} (candidates : List α) (score : α → ℝ) : Option α :=
  match candidates with
  | [] => none
  | x :: xs =>
    some (xs.foldl (fun best y => if score best < score y then y else best) x)

private theorem foldl_select_mem_and_max {α : Type*} (score : α → ℝ) (xs : List α) (acc : α) :
    let res := xs.foldl (fun best y => if score best < score y then y else best) acc
    (res = acc ∨ res ∈ xs) ∧ score acc ≤ score res ∧ ∀ y ∈ xs, score y ≤ score res := by
  induction xs generalizing acc with
  | nil =>
    exact ⟨Or.inl rfl, le_refl _, fun _ hy => nomatch hy⟩
  | cons z zs ih =>
    dsimp only [List.foldl_cons]
    by_cases hlt : score acc < score z
    · rw [ite_eq_left hlt]
      obtain ⟨hmem, hle, hall⟩ := ih z
      refine ⟨?_, le_trans (le_of_lt hlt) hle, ?_⟩
      · rcases hmem with heq | hzs
        · rw [heq]
          exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem z hzs)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hzs
        · exact hle
        · exact hall y hzs
    · rw [ite_eq_right hlt]
      obtain ⟨hmem, hle, hall⟩ := ih acc
      refine ⟨?_, hle, ?_⟩
      · rcases hmem with hacc | hzs
        · exact Or.inl hacc
        · exact Or.inr (List.mem_cons_of_mem z hzs)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hzs
        · exact le_trans (not_lt.mp hlt) hle
        · exact hall y hzs

theorem selectBestQuery_mem {α : Type*} {candidates : List α} {score : α → ℝ} {x : α}
    (h : selectBestQuery candidates score = some x) : x ∈ candidates := by
  cases candidates with
  | nil => simp [selectBestQuery] at h
  | cons z zs =>
    simp only [selectBestQuery, Option.some.injEq] at h
    subst h
    rcases (foldl_select_mem_and_max score zs z).1 with heq | hmem
    · rw [heq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem z hmem

theorem selectBestQuery_max {α : Type*} {candidates : List α} {score : α → ℝ} {x : α}
    (h : selectBestQuery candidates score = some x) :
    ∀ y ∈ candidates, score y ≤ score x := by
  cases candidates with
  | nil => simp [selectBestQuery] at h
  | cons z zs =>
    simp only [selectBestQuery, Option.some.injEq] at h
    subst h
    obtain ⟨_, hz, hzs⟩ := foldl_select_mem_and_max score zs z
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hz
    · exact hzs y hmem

theorem selectBestQuery_eq_none_iff {α : Type*} {candidates : List α} {score : α → ℝ} :
    selectBestQuery candidates score = none ↔ candidates = [] := by
  cases candidates <;> simp [selectBestQuery]

/-- Output of the SAMCAL active learner (Algorithm 2, lines 225–241). -/
inductive SamcalResult (d n : ℕ) where
  /-- Unique hypothesis returned when `c̃_new ≤ 1` (line 226). -/
  | uniqueTree (t : FullDecisionTree d (Fin n) Bool) (queries : List ((Fin n → Bool) × Bool))
  /-- Functionally equivalent hypothesis returned after stagnation and UNSAT equivalence check
  (line 234). -/
  | funcEquivTree (t : FullDecisionTree d (Fin n) Bool) (queries : List ((Fin n → Bool) × Bool))
  /-- Termination after reaching `MAX_ROUND` or exhausting all unqueried inputs (line 240). -/
  | noUniqueTree (queries : List ((Fin n → Bool) × Bool))

/-- Query transcript returned by any `SamcalResult`. -/
def SamcalResult.queries {d n : ℕ} : SamcalResult d n → List ((Fin n → Bool) × Bool)
  | .uniqueTree _ qs => qs
  | .funcEquivTree _ qs => qs
  | .noUniqueTree qs => qs

/-- Canonical SAT-based functional equivalence oracle `Solve(G) = UNSAT` (Algorithm 2, line 233),
decided directly by `phiEquivCheck` from `CNFEncoding`. -/
noncomputable def exactEquivCheckUnsat (d n : ℕ) (qs : List ((Fin n → Bool) × Bool)) : Bool := by
  classical
  exact decide (∀ x : Fin n → Bool, ¬ (phiEquivCheck d n Bool (listToSample qs) x).Satisfiable)

/-- Soundness predicate for a functional-equivalence checker passed to SAMCAL. -/
def IsSoundEquivChecker (d n : ℕ) (checker : List ((Fin n → Bool) × Bool) → Bool) : Prop :=
  ∀ qs, checker qs = true →
    ∀ x : Fin n → Bool, ¬ (phiEquivCheck d n Bool (listToSample qs) x).Satisfiable

theorem exactEquivCheckUnsat_isSound (d n : ℕ) :
    IsSoundEquivChecker d n (exactEquivCheckUnsat d n) := by
  intro qs h
  classical
  unfold exactEquivCheckUnsat at h
  exact of_decide_eq_true h

/-- Canonical list of all `2 ^ n` Boolean input vectors `x : Fin n → Bool`. -/
noncomputable def allBoolInputs (n : ℕ) : List (Fin n → Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).toList

private theorem mem_allBoolInputs {n : ℕ} (x : Fin n → Bool) : x ∈ allBoolInputs n := by
  simp [allBoolInputs]

/-- Pick an arbitrary model from the non-empty version space `treeVersionSpace d n qs`, or
`none` if the version space is empty. -/
noncomputable def pickModel (d n : ℕ) (qs : List ((Fin n → Bool) × Bool)) :
    Option (FullDecisionTree d (Fin n) Bool) := by
  classical
  exact if h : (treeVersionSpace d n qs).Nonempty then some h.choose else none

private theorem pickModel_mem {d n : ℕ} {qs : List ((Fin n → Bool) × Bool)}
    {t : FullDecisionTree d (Fin n) Bool} (h : pickModel d n qs = some t) :
    t ∈ treeVersionSpace d n qs := by
  classical
  unfold pickModel at h
  by_cases hne : (treeVersionSpace d n qs).Nonempty
  · rw [dite_eq_left hne] at h
    injection h with ht
    subst ht
    exact hne.choose_spec
  · rw [dite_eq_right hne] at h
    exact nomatch h

/-- Main iterative loop of **Algorithm 2 (SAMCAL, Section 3.2)**, bounded by
`rem` remaining rounds (modeling `round < MAX_ROUND`). -/
noncomputable def samcalLoop (d n : ℕ) (oracle : (Fin n → Bool) → Bool)
    (approxCount : List ((Fin n → Bool) × Bool) → ℝ)
    (equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool) :
    ℕ → List ((Fin n → Bool) × Bool) → ℝ → SamcalResult d n
  | 0, qs, _ => .noUniqueTree qs
  | rem + 1, qs, cPrev =>
    let unqueried := (allBoolInputs n).filter fun x => decide (x ∉ qs.map Prod.fst)
    let score : (Fin n → Bool) → ℝ := fun x =>
      min (approxCount (qs ++ [(x, false)])) (approxCount (qs ++ [(x, true)]))
    match selectBestQuery unqueried score with
    | none => .noUniqueTree qs
    | some xStar =>
      let yStar := oracle xStar
      let qs' := qs ++ [(xStar, yStar)]
      let cNew := approxCount qs'
      if cNew ≤ 1 then
        match pickModel d n qs' with
        | some t => .uniqueTree t qs'
        | none => .noUniqueTree qs'
      else if |cNew - cPrev| < 1 && equivCheckUnsat qs' then
        match pickModel d n qs' with
        | some t => .funcEquivTree t qs'
        | none => .noUniqueTree qs'
      else
        samcalLoop d n oracle approxCount equivCheckUnsat rem qs' cNew

/-- **Algorithm 1 & Algorithm 2 (`\label{algo:high}`, Section 3)**:
Approximate Optimal Active Learning of Decision Trees (`SAMCAL`). -/
noncomputable def samcal (d n maxRounds : ℕ) (oracle : (Fin n → Bool) → Bool)
    (approxCount : List ((Fin n → Bool) × Bool) → ℝ)
    (equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool) : SamcalResult d n :=
  samcalLoop d n oracle approxCount equivCheckUnsat maxRounds [] (approxCount [])

/-! ### Correctness, termination, and soundness theorems for SAMCAL -/

/-- `samcalLoop` adds at most `rem` queries to the existing transcript `qs`. -/
private theorem samcalLoop_queries_length_le (d n : ℕ) (oracle : (Fin n → Bool) → Bool)
    (approxCount : List ((Fin n → Bool) × Bool) → ℝ)
    (equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool) :
    ∀ (rem : ℕ) (qs : List ((Fin n → Bool) × Bool)) (cPrev : ℝ),
      (samcalLoop d n oracle approxCount equivCheckUnsat rem qs cPrev).queries.length ≤
        qs.length + rem := by
  intro rem
  induction rem with
  | zero =>
    intro qs cPrev
    simp [samcalLoop, SamcalResult.queries]
  | succ rem ih =>
    intro qs cPrev
    unfold samcalLoop
    dsimp only
    cases hsel : selectBestQuery _ _ with
    | none =>
      simp only [SamcalResult.queries]
      omega
    | some xStar =>
      dsimp only
      split_ifs
      · cases hpick : pickModel d n (qs ++ [(xStar, oracle xStar)]) <;>
          simp only [SamcalResult.queries, List.length_append, List.length_singleton] <;> omega
      · cases hpick : pickModel d n (qs ++ [(xStar, oracle xStar)]) <;>
          simp only [SamcalResult.queries, List.length_append, List.length_singleton] <;> omega
      · have hrec := ih (qs ++ [(xStar, oracle xStar)])
            (approxCount (qs ++ [(xStar, oracle xStar)]))
        simp only [List.length_append, List.length_singleton] at hrec
        omega

/-- **Termination / Query Budget (Algorithm 2, lines 239–241)**:
SAMCAL terminates after making at most `maxRounds` membership oracle queries. -/
theorem samcal_queries_le_maxRounds (d n maxRounds : ℕ) (oracle : (Fin n → Bool) → Bool)
    (approxCount : List ((Fin n → Bool) × Bool) → ℝ)
    (equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool) :
    (samcal d n maxRounds oracle approxCount equivCheckUnsat).queries.length ≤ maxRounds := by
  simpa [samcal] using
    samcalLoop_queries_length_le d n oracle approxCount equivCheckUnsat maxRounds []
      (approxCount [])

private theorem samcalLoop_invariants (d n : ℕ) (oracle : (Fin n → Bool) → Bool)
    (approxCount : List ((Fin n → Bool) × Bool) → ℝ)
    (equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool) :
    ∀ (rem : ℕ) (qs : List ((Fin n → Bool) × Bool)) (cPrev : ℝ),
      (qs.map Prod.fst).Nodup →
      (∀ p ∈ qs, p.2 = oracle p.1) →
      let res := samcalLoop d n oracle approxCount equivCheckUnsat rem qs cPrev
      (res.queries.map Prod.fst).Nodup ∧
      (∀ p ∈ res.queries, p.2 = oracle p.1) ∧
      (∀ t qs', res = .uniqueTree t qs' →
        t ∈ treeVersionSpace d n qs' ∧ approxCount qs' ≤ 1) ∧
      (∀ t qs', res = .funcEquivTree t qs' →
        t ∈ treeVersionSpace d n qs' ∧ equivCheckUnsat qs' = true) := by
  intro rem
  induction rem with
  | zero =>
    intro qs cPrev hnodup hcons
    refine ⟨hnodup, hcons, ?_, ?_⟩
    · intro _ _ h; exact nomatch h
    · intro _ _ h; exact nomatch h
  | succ rem ih =>
    intro qs cPrev hnodup hcons
    unfold samcalLoop
    dsimp only
    cases hsel : selectBestQuery _ _ with
    | none =>
      refine ⟨hnodup, hcons, ?_, ?_⟩
      · intro _ _ h; exact nomatch h
      · intro _ _ h; exact nomatch h
    | some xStar =>
      have hxmem := selectBestQuery_mem hsel
      simp only [List.mem_filter, decide_eq_true_eq] at hxmem
      have hnotmem : xStar ∉ qs.map Prod.fst := hxmem.2
      have hnodup' : ((qs ++ [(xStar, oracle xStar)]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton xStar, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro heq
        subst heq
        exact hnotmem ha
      have hcons' : ∀ p ∈ qs ++ [(xStar, oracle xStar)], p.2 = oracle p.1 := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hcons p hp
        · simp only [List.mem_singleton] at hp
          subst hp
          rfl
      dsimp only
      split_ifs with hle hstag
      · cases hpick : pickModel d n (qs ++ [(xStar, oracle xStar)]) with
        | none =>
          refine ⟨hnodup', hcons', ?_, ?_⟩
          · intro _ _ h; exact nomatch h
          · intro _ _ h; exact nomatch h
        | some t =>
          refine ⟨hnodup', hcons', ?_, ?_⟩
          · intro t' qs' h
            injection h with ht hqs'
            subst ht; subst hqs'
            exact ⟨pickModel_mem hpick, hle⟩
          · intro _ _ h; exact nomatch h
      · cases hpick : pickModel d n (qs ++ [(xStar, oracle xStar)]) with
        | none =>
          refine ⟨hnodup', hcons', ?_, ?_⟩
          · intro _ _ h; exact nomatch h
          · intro _ _ h; exact nomatch h
        | some t =>
          refine ⟨hnodup', hcons', ?_, ?_⟩
          · intro _ _ h; exact nomatch h
          · intro t' qs' h
            injection h with ht hqs'
            subst ht; subst hqs'
            exact ⟨pickModel_mem hpick, (Bool.and_eq_true _ _).mp hstag |>.2⟩
      · exact ih (qs ++ [(xStar, oracle xStar)])
          (approxCount (qs ++ [(xStar, oracle xStar)])) hnodup' hcons'

/-- **Non-Redundancy of Queries (Algorithm 2, line 213)**:
SAMCAL never queries the same input `x ∈ {0, 1}^n` more than once. -/
theorem samcal_queries_nodup (d n maxRounds : ℕ) (oracle : (Fin n → Bool) → Bool)
    (approxCount : List ((Fin n → Bool) × Bool) → ℝ)
    (equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool) :
    ((samcal d n maxRounds oracle approxCount equivCheckUnsat).queries.map Prod.fst).Nodup :=
  (samcalLoop_invariants d n oracle approxCount equivCheckUnsat maxRounds [] (approxCount [])
    List.nodup_nil (fun _ hp => nomatch hp)).1

/-- **Oracle Consistency of Recorded Transcript**:
every pair `(x, y)` in SAMCAL's query transcript satisfies `y = oracle x`. -/
theorem samcal_queries_consistent (d n maxRounds : ℕ) (oracle : (Fin n → Bool) → Bool)
    (approxCount : List ((Fin n → Bool) × Bool) → ℝ)
    (equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool) :
    ∀ p ∈ (samcal d n maxRounds oracle approxCount equivCheckUnsat).queries,
      p.2 = oracle p.1 :=
  (samcalLoop_invariants d n oracle approxCount equivCheckUnsat maxRounds [] (approxCount [])
    List.nodup_nil (fun _ hp => nomatch hp)).2.1

/-- **Version-Space Realizability Invariant**:
if the membership oracle is implemented by a hidden tree `hStar : FullDecisionTree d (Fin n) Bool`,
then `hStar` belongs to the version space at termination of SAMCAL. -/
theorem samcal_target_mem_versionSpace {d n maxRounds : ℕ} {oracle : (Fin n → Bool) → Bool}
    {hStar : FullDecisionTree d (Fin n) Bool} (hhStar : hStar.Computes oracle)
    (approxCount : List ((Fin n → Bool) × Bool) → ℝ)
    (equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool) :
    hStar ∈ treeVersionSpace d n
      (samcal d n maxRounds oracle approxCount equivCheckUnsat).queries := by
  rw [mem_treeVersionSpace_iff]
  intro p hp
  rw [(FullDecisionTree.computes_iff.mp hhStar) p.1]
  exact (samcal_queries_consistent d n maxRounds oracle approxCount equivCheckUnsat p hp).symm

/-- **Exact Identification Soundness on `c̃_new ≤ 1` (Algorithm 2, lines 225–227)**:
if `hStar` computes `oracle`, `approxCount` is a multiplicative `(1 + ε)`-approximate model counter
with `0 ≤ ε < 1`, and SAMCAL returns `uniqueTree t qs`, then `t = hStar` (exact syntactic and
functional identification). -/
theorem samcal_uniqueTree_sound {d n maxRounds : ℕ} {oracle : (Fin n → Bool) → Bool}
    {hStar t : FullDecisionTree d (Fin n) Bool} {qs : List ((Fin n → Bool) × Bool)}
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {approxCount : List ((Fin n → Bool) × Bool) → ℝ}
    (happrox : ∀ l, IsEpsApprox ε ((treeVersionSpace d n l).card : ℝ) (approxCount l))
    (equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool)
    (hhStar : hStar.Computes oracle)
    (hres : samcal d n maxRounds oracle approxCount equivCheckUnsat = .uniqueTree t qs) :
    t = hStar ∧ t.Computes oracle := by
  have hinv := samcalLoop_invariants d n oracle approxCount equivCheckUnsat maxRounds []
    (approxCount []) List.nodup_nil (fun _ hp => nomatch hp)
  obtain ⟨ht_mem, hc_le⟩ := hinv.2.2.1 t qs hres
  have hh_mem : hStar ∈ treeVersionSpace d n qs := by
    have h := samcal_target_mem_versionSpace (maxRounds := maxRounds) hhStar approxCount
      equivCheckUnsat
    rw [hres, SamcalResult.queries] at h
    exact h
  have hcard_le : (treeVersionSpace d n qs).card ≤ 1 :=
    card_le_one_of_epsApprox_le_one hε0 hε1 (happrox qs) hc_le
  have heq : t = hStar := Finset.card_le_one.mp hcard_le t ht_mem hStar hh_mem
  exact ⟨heq, heq ▸ hhStar⟩

/-- **Functional Identification Soundness on Stagnation + UNSAT Check
(Algorithm 2, lines 230–236)**: if `hStar` computes `oracle`, `equivCheckUnsat` is sound with
respect to `phiEquivCheck` unsatisfiability (for example `exactEquivCheckUnsat d n`), and SAMCAL
returns `funcEquivTree t qs`, then `t` computes `oracle` exactly on every input `x : Fin n → Bool`.
-/
theorem samcal_funcEquivTree_sound {d n maxRounds : ℕ} {oracle : (Fin n → Bool) → Bool}
    {hStar t : FullDecisionTree d (Fin n) Bool} {qs : List ((Fin n → Bool) × Bool)}
    (approxCount : List ((Fin n → Bool) × Bool) → ℝ)
    {equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool}
    (hsound : IsSoundEquivChecker d n equivCheckUnsat)
    (hhStar : hStar.Computes oracle)
    (hres : samcal d n maxRounds oracle approxCount equivCheckUnsat = .funcEquivTree t qs) :
    t.Computes oracle := by
  have hinv := samcalLoop_invariants d n oracle approxCount equivCheckUnsat maxRounds []
    (approxCount []) List.nodup_nil (fun _ hp => nomatch hp)
  obtain ⟨ht_mem, hchk⟩ := hinv.2.2.2 t qs hres
  have hh_mem : hStar ∈ treeVersionSpace d n qs := by
    have h := samcal_target_mem_versionSpace (maxRounds := maxRounds) hhStar approxCount
      equivCheckUnsat
    rw [hres, SamcalResult.queries] at h
    exact h
  rw [treeVersionSpace_eq_versionSpaceFinset] at ht_mem hh_mem
  have hcomp : t.Computes hStar.eval :=
    computes_oracle_of_phiEquivCheck_unsat hh_mem ht_mem (hsound qs hchk)
  rw [FullDecisionTree.computes_iff]
  intro x
  rw [FullDecisionTree.computes_iff.mp hcomp x, FullDecisionTree.computes_iff.mp hhStar x]

private theorem samcalLoop_noUniqueTree_exhausts {d n : ℕ} {oracle : (Fin n → Bool) → Bool}
    {approxCount : List ((Fin n → Bool) × Bool) → ℝ}
    {equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool} :
    ∀ (rem : ℕ) (qs : List ((Fin n → Bool) × Bool)) (cPrev : ℝ),
      (qs.map Prod.fst).Nodup →
      2 ^ n ≤ qs.length + rem →
      ∀ qs',
        samcalLoop d n oracle approxCount equivCheckUnsat rem qs cPrev = .noUniqueTree qs' →
        (treeVersionSpace d n qs').Nonempty →
        ∀ x : Fin n → Bool, x ∈ qs'.map Prod.fst := by
  intro rem
  induction rem with
  | zero =>
    intro qs cPrev hnodup hlen qs' hres _
    simp only [samcalLoop, SamcalResult.noUniqueTree.injEq] at hres
    subst hres
    have hsub : (qs.map Prod.fst).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
      have hcard_univ : Fintype.card (Fin n → Bool) = 2 ^ n := by
        simp [Fintype.card_bool, Fintype.card_fin]
      have hle : qs.length ≤ 2 ^ n := by
        have h1 : (qs.map Prod.fst).toFinset.card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
          Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hnodup, List.length_map, Finset.card_univ, hcard_univ] at h1
        exact h1
      omega
    intro x
    have hx : x ∈ (qs.map Prod.fst).toFinset := by
      rw [hsub]
      exact Finset.mem_univ x
    exact List.mem_toFinset.mp hx
  | succ rem ih =>
    intro qs cPrev hnodup hlen qs' hres hne
    unfold samcalLoop at hres
    dsimp only at hres
    cases hsel : selectBestQuery _ _ with
    | none =>
      rw [hsel] at hres
      injection hres with hqs'
      subst hqs'
      rw [selectBestQuery_eq_none_iff, List.filter_eq_nil_iff] at hsel
      intro x
      have hx := hsel x (mem_allBoolInputs x)
      simp only [decide_eq_true_eq, not_not] at hx
      exact hx
    | some xStar =>
      rw [hsel] at hres
      dsimp only at hres
      have hxmem := selectBestQuery_mem hsel
      simp only [List.mem_filter, decide_eq_true_eq] at hxmem
      have hnotmem : xStar ∉ qs.map Prod.fst := hxmem.2
      have hnodup' : ((qs ++ [(xStar, oracle xStar)]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton xStar, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro heq
        subst heq
        exact hnotmem ha
      split_ifs at hres with hle hstag
      · cases hpick : pickModel d n (qs ++ [(xStar, oracle xStar)]) with
        | some t =>
          rw [hpick] at hres
          exact nomatch hres
        | none =>
          rw [hpick] at hres
          injection hres with hqs'
          subst hqs'
          classical
          unfold pickModel at hpick
          rw [dite_eq_left hne] at hpick
          exact nomatch hpick
      · cases hpick : pickModel d n (qs ++ [(xStar, oracle xStar)]) with
        | some t =>
          rw [hpick] at hres
          exact nomatch hres
        | none =>
          rw [hpick] at hres
          injection hres with hqs'
          subst hqs'
          classical
          unfold pickModel at hpick
          rw [dite_eq_left hne] at hpick
          exact nomatch hpick
      · exact ih (qs ++ [(xStar, oracle xStar)])
          (approxCount (qs ++ [(xStar, oracle xStar)])) hnodup'
          (by simp only [List.length_append, List.length_singleton]; omega) qs' hres hne

/-- **Completeness When `maxRounds ≥ 2 ^ n`**:
if `hStar` computes `oracle` and SAMCAL runs with budget `maxRounds ≥ 2 ^ n` without stopping
early, then all `2 ^ n` inputs have been queried, so every tree remaining in `treeVersionSpace`
computes `oracle` exactly. -/
theorem samcal_exhausted_all_inputs_funcEquiv {d n maxRounds : ℕ}
    {oracle : (Fin n → Bool) → Bool} {hStar : FullDecisionTree d (Fin n) Bool}
    (hhStar : hStar.Computes oracle) (hbudget : 2 ^ n ≤ maxRounds)
    (approxCount : List ((Fin n → Bool) × Bool) → ℝ)
    (equivCheckUnsat : List ((Fin n → Bool) × Bool) → Bool)
    {qs : List ((Fin n → Bool) × Bool)}
    (hres : samcal d n maxRounds oracle approxCount equivCheckUnsat = .noUniqueTree qs) :
    ∀ t ∈ treeVersionSpace d n qs, t.Computes oracle := by
  have hh_mem : hStar ∈ treeVersionSpace d n qs := by
    have h := samcal_target_mem_versionSpace (maxRounds := maxRounds) hhStar approxCount
      equivCheckUnsat
    rw [hres, SamcalResult.queries] at h
    exact h
  have hall := samcalLoop_noUniqueTree_exhausts maxRounds [] (approxCount [])
    List.nodup_nil (by simpa using hbudget) qs hres ⟨hStar, hh_mem⟩
  have hcons := samcal_queries_consistent d n maxRounds oracle approxCount equivCheckUnsat
  rw [hres, SamcalResult.queries] at hcons
  intro t ht
  rw [FullDecisionTree.computes_iff]
  intro x
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hall x)
  rw [mem_treeVersionSpace_iff] at ht
  rw [ht p hp, hcons p hp]

end Papers.arxiv_2512_03971

