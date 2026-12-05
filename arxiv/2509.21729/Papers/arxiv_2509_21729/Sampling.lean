module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2509_21729.Defs
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent Edge Sampling and Degree Concentration (Lemma 4.1)

Formalization of Lemma 4.1 (`lemma:sample`, Section 4.2) of
*New Parallel and Streaming Algorithms for Directed Densest Subgraph* (`arXiv:2509.21729`),
together with per-side failure bounds and the high-probability sampled max-degree bound used in
the sublinear MPC algorithm (Section 4).

We reuse `Cslib.Probability.PMF.pi` (`CslibFrontier.Probability.Product`) together with the
multiplicative Chernoff bounds `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`,
`Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`, and
`Cslib.Probability.PMF.pi_sum_le_one_sub_mul` (`CslibFrontier.Probability.Chernoff`).

## Main definitions

* `Papers.arxiv_2509_21729.bernoulliReal`: Bernoulli `PMF Bool` for `p : ℝ` clamped to `[0, 1]`.
* `Papers.arxiv_2509_21729.edgeSamplePMF`: independent edge-indicator product `PMF` over a finite
  edge set `E`.
* `Papers.arxiv_2509_21729.sampledDigraph`: subgraph retained by an edge-indicator assignment.
* `Papers.arxiv_2509_21729.sampleSubgraphPMF`: distribution over sampled subgraphs of `E`.
* `Papers.arxiv_2509_21729.sampleProb`: sampling probability `min 1 (18 log n / (ε² k))`.
* `Papers.arxiv_2509_21729.LeftSampleGood`, `RightSampleGood`: degree-threshold preservation
  predicates on `S` and `T`.

## Main results

* `sample_left_bad_prob_le`, `sample_right_bad_prob_le`: per-side failure probabilities
  `≤ |F| / n³`.
* `lemma_sample`: **Lemma 4.1 (`lemma:sample`)** — degree thresholds `k/(1+ε)` and `(1+ε)k` are
  preserved simultaneously for all vertices of `G = (S, T, E)` with probability at least `1 - 1/n²`.
* `sample_left_maxDeg_bad_prob_le`, `sample_right_maxDeg_bad_prob_le`: every vertex of degree at
  most `k · α` (`α ≥ 1`) has sampled degree below `(36 log n / ε²) · α` except with probability
  `≤ |F| / n⁶`.
* `toOuterMeasure_union_toReal_le`, `toOuterMeasure_toReal_mono_set`: real-valued finite union
  bound and monotonicity utilities for `PMF.toOuterMeasure`.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset Cslib.Probability.PMF
open scoped ENNReal

section Definitions

variable {V : Type*}

/-- Bernoulli `PMF Bool` with parameter `p : ℝ` clamped to `[0, 1]`. -/
noncomputable def bernoulliReal (p : ℝ) : PMF Bool :=
  let q := min 1 (max 0 p)
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    have hq0 : 0 ≤ q := le_min zero_le_one (le_max_left 0 p)
    have hq1 : q ≤ 1 := min_le_left 1 _
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false,
      ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one])

/-- Independent Bernoulli(`p`) sampling of each edge in a finite edge set `E`. -/
@[expose] noncomputable def edgeSamplePMF (E : Finset (V × V)) (p : ℝ) : PMF (E → Bool) :=
  Cslib.Probability.PMF.pi fun _ : E ↦ bernoulliReal p

/-- The digraph formed by retaining those edges `e ∈ E` with `ω e = true`. -/
@[expose] def sampledDigraph (E : Finset (V × V)) (ω : E → Bool) : Digraph V where
  Adj u v := ∃ h : (u, v) ∈ E, ω ⟨(u, v), h⟩ = true

/-- Distribution of the subgraph obtained by sampling each edge of `E` independently with
probability `p`. -/
@[expose] noncomputable def sampleSubgraphPMF (E : Finset (V × V)) (p : ℝ) : PMF (Digraph V) :=
  (edgeSamplePMF E p).map (sampledDigraph E)

/-- Point mass of `edgeSamplePMF E p` as a product of independent Bernoulli probabilities. -/
theorem edgeSamplePMF_apply (E : Finset (V × V)) (p : ℝ) (ω : E → Bool) :
    edgeSamplePMF E p ω = ∏ e : E, bernoulliReal p (ω e) := by
  rw [edgeSamplePMF, Cslib.Probability.PMF.pi_apply]

/-- Adjacency characterization for `sampledDigraph E ω`. -/
theorem sampledDigraph_adj_iff (E : Finset (V × V)) (ω : E → Bool) (u v : V) :
    (sampledDigraph E ω).Adj u v ↔ ∃ h : (u, v) ∈ E, ω ⟨(u, v), h⟩ = true :=
  Iff.rfl

/-- `sampleSubgraphPMF E p` is the pushforward of `edgeSamplePMF E p` along `sampledDigraph E`. -/
theorem sampleSubgraphPMF_eq_map (E : Finset (V × V)) (p : ℝ) :
    sampleSubgraphPMF E p = (edgeSamplePMF E p).map (sampledDigraph E) :=
  rfl

/-- The edge sampling probability `p = min(1, 18 log n / (ε² k))` from Lemma 4.1 and Algorithm 2. -/
noncomputable def sampleProb (n : ℕ) (ε k : ℝ) : ℝ :=
  min 1 (18 * Real.log (n : ℝ) / (ε ^ 2 * k))

/-- Number of edges in `E` with left endpoint `u`. -/
noncomputable def edgeDegLeft (E : Finset (V × V)) (u : V) : ℕ :=
  let _ : DecidablePred (fun e : V × V ↦ e.1 = u) := Classical.decPred _
  (E.filter fun e ↦ e.1 = u).card

/-- Number of edges in `E` with right endpoint `v`. -/
noncomputable def edgeDegRight (E : Finset (V × V)) (v : V) : ℕ :=
  let _ : DecidablePred (fun e : V × V ↦ e.2 = v) := Classical.decPred _
  (E.filter fun e ↦ e.2 = v).card

/-- Formula for `edgeDegLeft E u` as the cardinality of `{e ∈ E | e.1 = u}`. -/
theorem edgeDegLeft_eq_card_filter (E : Finset (V × V)) (u : V)
    [DecidablePred (fun e : V × V ↦ e.1 = u)] :
    edgeDegLeft E u = (E.filter fun e ↦ e.1 = u).card := by
  unfold edgeDegLeft
  exact congrArg Finset.card (by ext e; simp)

/-- Formula for `edgeDegRight E v` as the cardinality of `{e ∈ E | e.2 = v}`. -/
theorem edgeDegRight_eq_card_filter (E : Finset (V × V)) (v : V)
    [DecidablePred (fun e : V × V ↦ e.2 = v)] :
    edgeDegRight E v = (E.filter fun e ↦ e.2 = v).card := by
  unfold edgeDegRight
  exact congrArg Finset.card (by ext e; simp)

/-- Degree-preservation predicate of Lemma 4.1 on a set `F` of left vertices. -/
structure LeftSampleGood (G H : Digraph V) (F T : Finset V) (ε k p : ℝ) : Prop where
  /-- Low-degree left vertices remain strictly below `p * k` in `H`. -/
  lt_of_le : ∀ u ∈ F, (degLeft G T u : ℝ) ≤ k / (1 + ε) → (degLeft H T u : ℝ) < p * k
  /-- High-degree left vertices remain strictly above `p * k` in `H`. -/
  gt_of_ge : ∀ u ∈ F, (1 + ε) * k ≤ (degLeft G T u : ℝ) → p * k < (degLeft H T u : ℝ)

/-- Degree-preservation predicate of Lemma 4.1 on a set `F` of right vertices. -/
structure RightSampleGood (G H : Digraph V) (S F : Finset V) (ε k p : ℝ) : Prop where
  /-- Low-degree right vertices remain strictly below `p * k` in `H`. -/
  lt_of_le : ∀ v ∈ F, (degRight G S v : ℝ) ≤ k / (1 + ε) → (degRight H S v : ℝ) < p * k
  /-- High-degree right vertices remain strictly above `p * k` in `H`. -/
  gt_of_ge : ∀ v ∈ F, (1 + ε) * k ≤ (degRight G S v : ℝ) → p * k < (degRight H S v : ℝ)

end Definitions

section Helpers

variable {V : Type*}

/-- Finite union bound in real-valued `toOuterMeasure` for any `PMF`. -/
theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (q : PMF α) (s : Finset ι)
    (f : ι → Set α) :
    (q.toOuterMeasure (⋃ i ∈ s, f i)).toReal ≤
      ∑ i ∈ s, (q.toOuterMeasure (f i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hset : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨i, rfl | hi, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨i, hi, hx⟩
      · rintro (hx | ⟨i, hi, hx⟩)
        · exact ⟨a, Or.inl rfl, hx⟩
        · exact ⟨i, Or.inr hi, hx⟩
    rw [hset]
    have hle : q.toOuterMeasure (f a ∪ ⋃ i ∈ s, f i) ≤
        q.toOuterMeasure (f a) + q.toOuterMeasure (⋃ i ∈ s, f i) :=
      MeasureTheory.measure_union_le _ _
    have hreal : (q.toOuterMeasure (f a ∪ ⋃ i ∈ s, f i)).toReal ≤
        (q.toOuterMeasure (f a)).toReal + (q.toOuterMeasure (⋃ i ∈ s, f i)).toReal :=
      ENNReal.toReal_le_add hle (toOuterMeasure_ne_top q _) (toOuterMeasure_ne_top q _)
    linarith

/-- Finite union bound over two events in real-valued `toOuterMeasure`. -/
theorem toOuterMeasure_union_toReal_le {α : Type*} (q : PMF α) (A B : Set α) :
    (q.toOuterMeasure (A ∪ B)).toReal ≤
      (q.toOuterMeasure A).toReal + (q.toOuterMeasure B).toReal :=
  ENNReal.toReal_le_add (MeasureTheory.measure_union_le A B)
    (toOuterMeasure_ne_top q A) (toOuterMeasure_ne_top q B)

/-- Monotonicity of real-valued `toOuterMeasure` for a `PMF`. -/
theorem toOuterMeasure_toReal_mono_set {α : Type*} (q : PMF α) {A B : Set α} (h : A ⊆ B) :
    (q.toOuterMeasure A).toReal ≤ (q.toOuterMeasure B).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top q B) (MeasureTheory.measure_mono h)

/-- For `0 ≤ p ≤ 1`, `(bernoulliReal p true).toReal = p`. -/
theorem bernoulliReal_true_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliReal p true).toReal = p := by
  unfold bernoulliReal
  rw [PMF.ofFintype_apply, ite_eq_left rfl, max_eq_right hp0, min_eq_right hp1,
    ENNReal.toReal_ofReal hp0]

/-- When `p ≥ 1`, `bernoulliReal p` is supported solely on `true`. -/
theorem bernoulliReal_eq_true_of_one_le {p : ℝ} (hp1 : 1 ≤ p) {b : Bool}
    (hb : b ∈ (bernoulliReal p).support) : b = true := by
  unfold bernoulliReal at hb
  rw [PMF.mem_support_ofFintype_iff] at hb
  cases b with
  | true => rfl
  | false =>
    have hq : min 1 (max 0 p) = 1 := min_eq_left (hp1.trans (le_max_right 0 p))
    simp [hq] at hb

/-- Every `sampledDigraph E ω` is a subgraph of `G` whenever `E ⊆ edgesBetween G S T`. -/
theorem sampledDigraph_le_of_subset {G : Digraph V} {S T : Finset V} {E : Finset (V × V)}
    (hE : E ⊆ edgesBetween G S T) (ω : E → Bool) :
    sampledDigraph E ω ≤ G := by
  intro u v ⟨hmem, _⟩
  exact (mem_edgesBetween.mp (hE hmem)).2.2

/-- When `E ⊆ S ×ˢ T`, `degLeft` in `sampledDigraph E ω` equals the sum of edge indicators. -/
theorem degLeft_sampledDigraph [DecidableEq V] {S T : Finset V} {E : Finset (V × V)}
    (hE : E ⊆ S ×ˢ T) (ω : E → Bool) (u : V) :
    (degLeft (sampledDigraph E ω) T u : ℝ) =
      ∑ e : E, if e.1.1 = u ∧ ω e = true then (1 : ℝ) else 0 := by
  classical
  have hcard : degLeft (sampledDigraph E ω) T u =
      ((univ : Finset E).filter fun e ↦ e.1.1 = u ∧ ω e = true).card := by
    rw [degLeft_eq_card_filter]
    refine Finset.card_bij (fun v hv ↦ ⟨(u, v), (mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
    · intro v hv
      obtain ⟨_, hmem, htrue⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_univ _, rfl, htrue⟩
    · intro v₁ _ v₂ _ h
      exact (Prod.mk.inj (congrArg Subtype.val h)).2
    · intro ⟨⟨a, b⟩, hmem⟩ he
      obtain ⟨_, rfl, htrue⟩ := mem_filter.mp he
      have hbT : b ∈ T := (mem_product.mp (hE hmem)).2
      exact ⟨b, mem_filter.mpr ⟨hbT, hmem, htrue⟩, rfl⟩
  rw [hcard, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- When `E ⊆ S ×ˢ T`, `degRight` in `sampledDigraph E ω` equals the sum of edge indicators. -/
theorem degRight_sampledDigraph [DecidableEq V] {S T : Finset V} {E : Finset (V × V)}
    (hE : E ⊆ S ×ˢ T) (ω : E → Bool) (v : V) :
    (degRight (sampledDigraph E ω) S v : ℝ) =
      ∑ e : E, if e.1.2 = v ∧ ω e = true then (1 : ℝ) else 0 := by
  classical
  have hcard : degRight (sampledDigraph E ω) S v =
      ((univ : Finset E).filter fun e ↦ e.1.2 = v ∧ ω e = true).card := by
    rw [degRight_eq_card_filter]
    refine Finset.card_bij (fun u hu ↦ ⟨(u, v), (mem_filter.mp hu).2.1⟩) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_, hmem, htrue⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_univ _, rfl, htrue⟩
    · intro u₁ _ u₂ _ h
      exact (Prod.mk.inj (congrArg Subtype.val h)).1
    · intro ⟨⟨a, b⟩, hmem⟩ he
      obtain ⟨_, rfl, htrue⟩ := mem_filter.mp he
      have haS : a ∈ S := (mem_product.mp (hE hmem)).1
      exact ⟨a, mem_filter.mpr ⟨haS, hmem, htrue⟩, rfl⟩
  rw [hcard, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- For `E = edgesBetween G S T` and `u ∈ S`, `edgeDegLeft E u = degLeft G T u`. -/
theorem edgeDegLeft_edgesBetween (G : Digraph V) {S T : Finset V} {u : V} (hu : u ∈ S) :
    edgeDegLeft (edgesBetween G S T) u = degLeft G T u := by
  classical
  unfold edgeDegLeft
  rw [degLeft_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
  · intro ⟨a, b⟩ he
    obtain ⟨hmem, rfl⟩ := mem_filter.mp he
    obtain ⟨_, hb, hadj⟩ := mem_edgesBetween.mp hmem
    exact mem_filter.mpr ⟨hb, hadj⟩
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hb
    have ha₁ : a₁ = u := (mem_filter.mp h₁).2
    have ha₂ : a₂ = u := (mem_filter.mp h₂).2
    exact Prod.ext (ha₁.trans ha₂.symm) hb
  · intro v hv
    obtain ⟨hvT, hadj⟩ := mem_filter.mp hv
    exact ⟨(u, v), mem_filter.mpr ⟨mem_edgesBetween.mpr ⟨hu, hvT, hadj⟩, rfl⟩, rfl⟩

/-- For `E = edgesBetween G S T` and `v ∈ T`, `edgeDegRight E v = degRight G S v`. -/
theorem edgeDegRight_edgesBetween (G : Digraph V) {S T : Finset V} {v : V} (hv : v ∈ T) :
    edgeDegRight (edgesBetween G S T) v = degRight G S v := by
  classical
  unfold edgeDegRight
  rw [degRight_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro ⟨a, b⟩ he
    obtain ⟨hmem, rfl⟩ := mem_filter.mp he
    obtain ⟨ha, _, hadj⟩ := mem_edgesBetween.mp hmem
    exact mem_filter.mpr ⟨ha, hadj⟩
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
    have hb₁ : b₁ = v := (mem_filter.mp h₁).2
    have hb₂ : b₂ = v := (mem_filter.mp h₂).2
    exact Prod.ext ha (hb₁.trans hb₂.symm)
  · intro u hu
    obtain ⟨huS, hadj⟩ := mem_filter.mp hu
    exact ⟨(u, v), mem_filter.mpr ⟨mem_edgesBetween.mpr ⟨huS, hv, hadj⟩, rfl⟩, rfl⟩

/-- `Real.exp (-(c * Real.log n)) = 1 / n ^ c` for `n ≥ 1` and natural `c`. -/
private theorem exp_neg_mul_log_eq_inv_pow {n : ℕ} (hn : 1 ≤ n) (c : ℕ) :
    Real.exp (-((c : ℝ) * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ c := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hnpos c), one_div]

/-- Score function `fun _ b ↦ if P ∧ b then 1 else 0` takes values in `[0, 1]`. -/
private theorem indicator_score_mem_Icc (P : Prop) [Decidable P] (b : Bool) :
    (if P ∧ b = true then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  split_ifs <;> norm_num

/-- Per-vertex Chernoff bound for a single sum of independent Bernoulli(`p`) indicators with
`p = sampleProb n ε k` and mean `p * d`. -/
private theorem bernoulli_sum_bad_prob_le {ι : Type*} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    {ε k : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 0 < k)
    (P : ι → Prop) [DecidablePred P] (d : ℕ)
    (hd : ((univ : Finset ι).filter P).card = d) :
    let p := sampleProb n ε k
    ((Cslib.Probability.PMF.pi fun _ : ι ↦ bernoulliReal p).toOuterMeasure
      {ω | ((d : ℝ) ≤ k / (1 + ε) ∧
              p * k ≤ (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0)) ∨
           ((1 + ε) * k ≤ (d : ℝ) ∧
              (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0) ≤ p * k)}
    ).toReal ≤ 1 / (n : ℝ) ^ 3 := by
  intro p
  have hn1 : 1 ≤ n := by omega
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hfracpos : 0 < 18 * Real.log (n : ℝ) / (ε ^ 2 * k) := by positivity
  have hp0 : 0 ≤ p := le_min zero_le_one hfracpos.le
  have hp1 : p ≤ 1 := min_le_left 1 _
  have hmean : (∑ i : ι, ∑ b : Bool, (bernoulliReal p b).toReal *
      (if P i ∧ b = true then (1 : ℝ) else 0)) = p * (d : ℝ) := by
    have hinner (i : ι) : (∑ b : Bool, (bernoulliReal p b).toReal *
        (if P i ∧ b = true then (1 : ℝ) else 0)) = if P i then p else 0 := by
      rw [Fintype.sum_bool]
      by_cases h : P i
      · simp [h, bernoulliReal_true_toReal hp0 hp1]
      · simp [h]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm,
      hd]
  by_cases hpeq1 : 1 ≤ 18 * Real.log (n : ℝ) / (ε ^ 2 * k)
  · have hp_one : p = 1 := min_eq_left hpeq1
    let badSet : Set (ι → Bool) :=
      {ω | ((d : ℝ) ≤ k / (1 + ε) ∧
              p * k ≤ (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0)) ∨
           ((1 + ε) * k ≤ (d : ℝ) ∧
              (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0) ≤ p * k)}
    have hzero : ((Cslib.Probability.PMF.pi fun _ : ι ↦ bernoulliReal p).toOuterMeasure
        badSet).toReal = 0 := by
      have hnotpos : ¬(0 < ((Cslib.Probability.PMF.pi fun _ : ι ↦ bernoulliReal p).toOuterMeasure
          badSet).toReal) := by
        rw [toOuterMeasure_toReal_pos_iff]
        rintro ⟨ω, hbad, hsupp⟩
        have hall : ∀ i, ω i = true := fun i ↦
          bernoulliReal_eq_true_of_one_le (hp_one ▸ le_rfl)
            ((mem_support_pi_iff _ _).mp hsupp i)
        have hsum : (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0) = (d : ℝ) := by
          simp_rw [hall, and_true]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
            mul_one, hd]
        simp only [badSet, Set.mem_ofPred_eq, hsum, hp_one, one_mul] at hbad
        rcases hbad with ⟨hdle, hkle⟩ | ⟨hkle, hdle⟩
        · have : k / (1 + ε) < k := div_lt_self hk (by linarith)
          linarith
        · nlinarith
      exact le_antisymm (not_lt.mp hnotpos) ENNReal.toReal_nonneg
    change ((Cslib.Probability.PMF.pi fun _ : ι ↦ bernoulliReal p).toOuterMeasure badSet).toReal ≤ _
    rw [hzero]
    positivity
  · have hp_eq : p = 18 * Real.log (n : ℝ) / (ε ^ 2 * k) := min_eq_right (le_of_not_ge hpeq1)
    have hpk : p * k = 18 * Real.log (n : ℝ) / ε ^ 2 := by
      rw [hp_eq]
      field_simp [hk.ne']
    have h1ε : 0 < 1 + ε := by linarith
    by_cases hlow : (d : ℝ) ≤ k / (1 + ε)
    · have hnot_high : ¬((1 + ε) * k ≤ (d : ℝ)) := by
        have hlt : k / (1 + ε) < (1 + ε) * k := by
          rw [div_lt_iff₀ h1ε]
          nlinarith
        linarith
      have hsub :
          {ω : ι → Bool |
            ((d : ℝ) ≤ k / (1 + ε) ∧
              p * k ≤ (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0)) ∨
            ((1 + ε) * k ≤ (d : ℝ) ∧
              (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0) ≤ p * k)} ⊆
          {ω : ι → Bool |
            (1 + ε) * (p * k / (1 + ε)) ≤
              ∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rcases hω with ⟨_, hge⟩ | ⟨hh, _⟩
        · rwa [mul_div_cancel₀ _ h1ε.ne']
        · exact False.elim (hnot_high hh)
      refine (toOuterMeasure_toReal_mono_set _ hsub).trans ?_
      have hμ : (∑ i : ι, ∑ b : Bool, (bernoulliReal p b).toReal *
          (if P i ∧ b = true then (1 : ℝ) else 0)) ≤ p * k / (1 + ε) := by
        rw [hmean, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hlow hp0
      have hch := pi_sum_ge_one_add_mul (fun _ : ι ↦ bernoulliReal p)
        (fun i b ↦ if P i ∧ b = true then (1 : ℝ) else 0)
        (fun i b _ ↦ indicator_score_mem_Icc (P i) b) hμ hε0.le
      refine hch.trans ?_
      rw [← exp_neg_mul_log_eq_inv_pow hn1 3, Nat.cast_ofNat]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_le_neg_iff]
      have hden : (1 + ε) * (2 + ε) ≤ 6 := by nlinarith
      have hdenpos : 0 < (1 + ε) * (2 + ε) := by positivity
      have hrew : ε ^ 2 * (p * k / (1 + ε)) / (2 + ε) =
          18 * Real.log (n : ℝ) / ((1 + ε) * (2 + ε)) := by
        rw [hpk]
        field_simp [hε0.ne', h1ε.ne']
      rw [hrew, le_div_iff₀ hdenpos]
      nlinarith
    · by_cases hhigh : (1 + ε) * k ≤ (d : ℝ)
      · have hsub :
            {ω : ι → Bool |
              ((d : ℝ) ≤ k / (1 + ε) ∧
                p * k ≤ (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0)) ∨
              ((1 + ε) * k ≤ (d : ℝ) ∧
                (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0) ≤ p * k)} ⊆
            {ω : ι → Bool |
              (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0) ≤
                (1 - ε / (1 + ε)) * ((1 + ε) * (p * k))} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rcases hω with ⟨hl, _⟩ | ⟨_, hle⟩
          · exact False.elim (hlow hl)
          · have hid : (1 - ε / (1 + ε)) * ((1 + ε) * (p * k)) = p * k := by
              field_simp [h1ε.ne']
              ring
            rwa [hid]
        refine (toOuterMeasure_toReal_mono_set _ hsub).trans ?_
        have hμ : (1 + ε) * (p * k) ≤ ∑ i : ι, ∑ b : Bool, (bernoulliReal p b).toReal *
            (if P i ∧ b = true then (1 : ℝ) else 0) := by
          rw [hmean]
          calc (1 + ε) * (p * k) = p * ((1 + ε) * k) := by ring
            _ ≤ p * (d : ℝ) := mul_le_mul_of_nonneg_left hhigh hp0
        have hch := pi_sum_le_one_sub_mul (fun _ : ι ↦ bernoulliReal p)
          (fun i b ↦ if P i ∧ b = true then (1 : ℝ) else 0)
          (fun i b _ ↦ indicator_score_mem_Icc (P i) b)
          (μ := (1 + ε) * (p * k)) (δ := ε / (1 + ε)) hμ (by positivity)
        refine hch.trans ?_
        rw [← exp_neg_mul_log_eq_inv_pow hn1 3, Nat.cast_ofNat]
        refine Real.exp_le_exp.mpr ?_
        rw [neg_le_neg_iff]
        have hrew : (ε / (1 + ε)) ^ 2 * ((1 + ε) * (p * k)) / 2 =
            9 * Real.log (n : ℝ) / (1 + ε) := by
          rw [hpk]
          field_simp [hε0.ne', h1ε.ne']
          ring
        rw [hrew, le_div_iff₀ h1ε]
        nlinarith
      · have hempty :
            {ω : ι → Bool |
              ((d : ℝ) ≤ k / (1 + ε) ∧
                p * k ≤ (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0)) ∨
              ((1 + ε) * k ≤ (d : ℝ) ∧
                (∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0) ≤ p * k)} = ∅ := by
          ext ω
          simp [hlow, hhigh]
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        positivity

/-- Per-vertex Chernoff upper-tail bound for sampled max-degree of a non-frozen vertex
(`d ≤ k * α`, `α ≥ 1`, `n ≥ 2`). -/
private theorem bernoulli_sum_maxDeg_bad_prob_le {ι : Type*} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    {ε k α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 0 < k) (hα : 1 ≤ α)
    (P : ι → Prop) [DecidablePred P] (d : ℕ)
    (hd : ((univ : Finset ι).filter P).card = d) (hdle : (d : ℝ) ≤ k * α) :
    let p := sampleProb n ε k
    ((Cslib.Probability.PMF.pi fun _ : ι ↦ bernoulliReal p).toOuterMeasure
      {ω | 36 * Real.log (n : ℝ) / ε ^ 2 * α ≤
        ∑ i : ι, if P i ∧ ω i = true then (1 : ℝ) else 0}).toReal ≤ 1 / (n : ℝ) ^ 6 := by
  intro p
  have hn1 : 1 ≤ n := by omega
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hp0 : 0 ≤ p := le_min zero_le_one (by positivity)
  have hp1 : p ≤ 1 := min_le_left 1 _
  have hple : p ≤ 18 * Real.log (n : ℝ) / (ε ^ 2 * k) := min_le_right 1 _
  have hmean : (∑ i : ι, ∑ b : Bool, (bernoulliReal p b).toReal *
      (if P i ∧ b = true then (1 : ℝ) else 0)) ≤ 18 * Real.log (n : ℝ) / ε ^ 2 * α := by
    have hinner (i : ι) : (∑ b : Bool, (bernoulliReal p b).toReal *
        (if P i ∧ b = true then (1 : ℝ) else 0)) = if P i then p else 0 := by
      rw [Fintype.sum_bool]
      by_cases h : P i
      · simp [h, bernoulliReal_true_toReal hp0 hp1]
      · simp [h]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm,
      hd]
    calc p * (d : ℝ)
        ≤ p * (k * α) := mul_le_mul_of_nonneg_left hdle hp0
      _ ≤ (18 * Real.log (n : ℝ) / (ε ^ 2 * k)) * (k * α) :=
          mul_le_mul_of_nonneg_right hple (by positivity)
      _ = 18 * Real.log (n : ℝ) / ε ^ 2 * α := by field_simp [hk.ne']
  have hch := pi_sum_ge_one_add_mul_of_le_one (fun _ : ι ↦ bernoulliReal p)
    (fun i b ↦ if P i ∧ b = true then (1 : ℝ) else 0)
    (fun i b _ ↦ indicator_score_mem_Icc (P i) b) hmean zero_le_one le_rfl
  have htwo : (1 + 1 : ℝ) * (18 * Real.log (n : ℝ) / ε ^ 2 * α) =
      36 * Real.log (n : ℝ) / ε ^ 2 * α := by ring
  rw [htwo] at hch
  refine hch.trans ?_
  rw [← exp_neg_mul_log_eq_inv_pow hn1 6, Nat.cast_ofNat]
  refine Real.exp_le_exp.mpr ?_
  rw [neg_le_neg_iff]
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  have h1 : 6 * Real.log (n : ℝ) ≤ 6 * Real.log (n : ℝ) / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    nlinarith
  have h2 : 6 * Real.log (n : ℝ) / ε ^ 2 ≤ 6 * Real.log (n : ℝ) / ε ^ 2 * α := by
    nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hlogpos.le) (sq_nonneg ε)]
  have h3 : 1 ^ 2 * (18 * Real.log (n : ℝ) / ε ^ 2 * α) / 3 =
      6 * Real.log (n : ℝ) / ε ^ 2 * α := by ring
  linarith

end Helpers

section MainTheorems

variable {V : Type*}

/-- Per-side failure probability bound on left vertices `F ⊆ S`: when every `u ∈ F` retains all
its incident edges of `E_G(S, T)` inside `E`, `LeftSampleGood` fails with probability at most
`|F| / n³`. -/
theorem sample_left_bad_prob_le (G : Digraph V) {S T F : Finset V} {E : Finset (V × V)}
    (hE : E ⊆ S ×ˢ T) (hdeg : ∀ u ∈ F, edgeDegLeft E u = degLeft G T u)
    {n : ℕ} (hn : 2 ≤ n) {ε k : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 0 < k) :
    let p := sampleProb n ε k
    ((sampleSubgraphPMF E p).toOuterMeasure {H | ¬LeftSampleGood G H F T ε k p}).toReal ≤
      (F.card : ℝ) / (n : ℝ) ^ 3 := by
  classical
  intro p
  unfold sampleSubgraphPMF
  rw [PMF.toOuterMeasure_map_apply]
  let bad (u : V) : Set (E → Bool) :=
    {ω | ((degLeft G T u : ℝ) ≤ k / (1 + ε) ∧
            p * k ≤ (∑ e : E, if e.1.1 = u ∧ ω e = true then (1 : ℝ) else 0)) ∨
         ((1 + ε) * k ≤ (degLeft G T u : ℝ) ∧
            (∑ e : E, if e.1.1 = u ∧ ω e = true then (1 : ℝ) else 0) ≤ p * k)}
  have hsub : sampledDigraph E ⁻¹' {H | ¬LeftSampleGood G H F T ε k p} ⊆ ⋃ u ∈ F, bad u := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    have hex : ∃ u ∈ F,
        ((degLeft G T u : ℝ) ≤ k / (1 + ε) ∧ p * k ≤ (degLeft (sampledDigraph E ω) T u : ℝ)) ∨
        ((1 + ε) * k ≤ (degLeft G T u : ℝ) ∧ (degLeft (sampledDigraph E ω) T u : ℝ) ≤ p * k) := by
      by_contra hall
      push Not at hall
      exact hω ⟨fun u hu hle ↦ (hall u hu).1 hle, fun u hu hge ↦ (hall u hu).2 hge⟩
    obtain ⟨u, hu, hfail⟩ := hex
    rw [Set.mem_iUnion₂]
    refine ⟨u, hu, ?_⟩
    simpa only [bad, Set.mem_ofPred_eq, ← degLeft_sampledDigraph hE ω u] using hfail
  refine (toOuterMeasure_toReal_mono_set _ hsub).trans ?_
  refine (toOuterMeasure_biUnion_toReal_le _ F bad).trans ?_
  calc ∑ u ∈ F, ((edgeSamplePMF E p).toOuterMeasure (bad u)).toReal
      ≤ ∑ _u ∈ F, (1 / (n : ℝ) ^ 3) := by
        refine sum_le_sum fun u hu ↦ ?_
        have hd : ((univ : Finset E).filter fun e ↦ e.1.1 = u).card = degLeft G T u := by
          rw [← hdeg u hu]
          unfold edgeDegLeft
          refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
          · intro e he; exact mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro e he
            obtain ⟨hmem, hu'⟩ := mem_filter.mp he
            exact ⟨⟨e, hmem⟩, mem_filter.mpr ⟨mem_univ _, hu'⟩, rfl⟩
        exact bernoulli_sum_bad_prob_le hn hε0 hε1 hk (fun e : E ↦ e.1.1 = u) (degLeft G T u) hd
    _ = (F.card : ℝ) / (n : ℝ) ^ 3 := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]

/-- Per-side failure probability bound on right vertices `F ⊆ T`: when every `v ∈ F` retains all
its incident edges of `E_G(S, T)` inside `E`, `RightSampleGood` fails with probability at most
`|F| / n³`. -/
theorem sample_right_bad_prob_le (G : Digraph V) {S T F : Finset V} {E : Finset (V × V)}
    (hE : E ⊆ S ×ˢ T) (hdeg : ∀ v ∈ F, edgeDegRight E v = degRight G S v)
    {n : ℕ} (hn : 2 ≤ n) {ε k : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 0 < k) :
    let p := sampleProb n ε k
    ((sampleSubgraphPMF E p).toOuterMeasure {H | ¬RightSampleGood G H S F ε k p}).toReal ≤
      (F.card : ℝ) / (n : ℝ) ^ 3 := by
  classical
  intro p
  unfold sampleSubgraphPMF
  rw [PMF.toOuterMeasure_map_apply]
  let bad (v : V) : Set (E → Bool) :=
    {ω | ((degRight G S v : ℝ) ≤ k / (1 + ε) ∧
            p * k ≤ (∑ e : E, if e.1.2 = v ∧ ω e = true then (1 : ℝ) else 0)) ∨
         ((1 + ε) * k ≤ (degRight G S v : ℝ) ∧
            (∑ e : E, if e.1.2 = v ∧ ω e = true then (1 : ℝ) else 0) ≤ p * k)}
  have hsub : sampledDigraph E ⁻¹' {H | ¬RightSampleGood G H S F ε k p} ⊆ ⋃ v ∈ F, bad v := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    have hex : ∃ v ∈ F,
        ((degRight G S v : ℝ) ≤ k / (1 + ε) ∧ p * k ≤ (degRight (sampledDigraph E ω) S v : ℝ)) ∨
        ((1 + ε) * k ≤ (degRight G S v : ℝ) ∧ (degRight (sampledDigraph E ω) S v : ℝ) ≤ p * k) := by
      by_contra hall
      push Not at hall
      exact hω ⟨fun v hv hle ↦ (hall v hv).1 hle, fun v hv hge ↦ (hall v hv).2 hge⟩
    obtain ⟨v, hv, hfail⟩ := hex
    rw [Set.mem_iUnion₂]
    refine ⟨v, hv, ?_⟩
    simpa only [bad, Set.mem_ofPred_eq, ← degRight_sampledDigraph hE ω v] using hfail
  refine (toOuterMeasure_toReal_mono_set _ hsub).trans ?_
  refine (toOuterMeasure_biUnion_toReal_le _ F bad).trans ?_
  calc ∑ v ∈ F, ((edgeSamplePMF E p).toOuterMeasure (bad v)).toReal
      ≤ ∑ _v ∈ F, (1 / (n : ℝ) ^ 3) := by
        refine sum_le_sum fun v hv ↦ ?_
        have hd : ((univ : Finset E).filter fun e ↦ e.1.2 = v).card = degRight G S v := by
          rw [← hdeg v hv]
          unfold edgeDegRight
          refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
          · intro e he; exact mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro e he
            obtain ⟨hmem, hv'⟩ := mem_filter.mp he
            exact ⟨⟨e, hmem⟩, mem_filter.mpr ⟨mem_univ _, hv'⟩, rfl⟩
        exact bernoulli_sum_bad_prob_le hn hε0 hε1 hk (fun e : E ↦ e.1.2 = v) (degRight G S v) hd
    _ = (F.card : ℝ) / (n : ℝ) ^ 3 := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]

/-- **Lemma 4.1 (`lemma:sample`)**: sampling each edge of a bipartite graph `G = (S, T, E)` with
`n = |S| + |T|` vertices independently with probability `p = min(1, 18 log n / (ε² k))` preserves
both degree-threshold implications simultaneously for all `u ∈ S` and all `v ∈ T` with probability
at least `1 - 1 / n²`. -/
theorem lemma_sample (G : Digraph V) (S T : Finset V) {ε k : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 0 < k) :
    let n := S.card + T.card
    let p := sampleProb n ε k
    1 - 1 / (n : ℝ) ^ 2 ≤
      ((sampleSubgraphPMF (edgesBetween G S T) p).toOuterMeasure
        {H | LeftSampleGood G H S T ε k p ∧ RightSampleGood G H S T ε k p}).toReal := by
  intro n p
  by_cases hn2 : 2 ≤ n
  · have hEsub : edgesBetween G S T ⊆ S ×ˢ T := by
      intro e he
      obtain ⟨hu, hv, _⟩ := mem_edgesBetween.mp he
      exact mem_product.mpr ⟨hu, hv⟩
    have hL := sample_left_bad_prob_le G hEsub (fun u hu ↦ edgeDegLeft_edgesBetween G hu)
      hn2 hε0 hε1 hk
    have hR := sample_right_bad_prob_le G hEsub (fun v hv ↦ edgeDegRight_edgesBetween G hv)
      hn2 hε0 hε1 hk
    let good : Set (Digraph V) :=
      {H | LeftSampleGood G H S T ε k p ∧ RightSampleGood G H S T ε k p}
    have hcompl_sub : goodᶜ ⊆
        {H | ¬LeftSampleGood G H S T ε k p} ∪ {H | ¬RightSampleGood G H S T ε k p} := by
      intro H hH
      simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hH
      exact hH
    have hbad : ((sampleSubgraphPMF (edgesBetween G S T) p).toOuterMeasure goodᶜ).toReal ≤
        1 / (n : ℝ) ^ 2 := by
      calc ((sampleSubgraphPMF (edgesBetween G S T) p).toOuterMeasure goodᶜ).toReal
          ≤ ((sampleSubgraphPMF (edgesBetween G S T) p).toOuterMeasure
              {H | ¬LeftSampleGood G H S T ε k p}).toReal +
            ((sampleSubgraphPMF (edgesBetween G S T) p).toOuterMeasure
              {H | ¬RightSampleGood G H S T ε k p}).toReal :=
            (toOuterMeasure_toReal_mono_set _ hcompl_sub).trans
              (toOuterMeasure_union_toReal_le _ _ _)
        _ ≤ (S.card : ℝ) / (n : ℝ) ^ 3 + (T.card : ℝ) / (n : ℝ) ^ 3 := add_le_add hL hR
        _ = (n : ℝ) / (n : ℝ) ^ 3 := by
            simp only [n, Nat.cast_add]
            ring
        _ = 1 / (n : ℝ) ^ 2 := by
            have hn0 : (n : ℝ) ≠ 0 := by
              have : 0 < n := by omega
              exact_mod_cast this.ne'
            field_simp [hn0]
    have hadd := toOuterMeasure_toReal_add_compl (sampleSubgraphPMF (edgesBetween G S T) p) good
    linarith
  · have hn_cases : n = 0 ∨ n = 1 := by omega
    rcases hn_cases with hn0 | hn1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
      have huniv : {H : Digraph V | LeftSampleGood G H S T ε k p ∧
          RightSampleGood G H S T ε k p} = Set.univ := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hS0, hT0]
        exact ⟨⟨fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ absurd h (notMem_empty _)⟩,
          ⟨fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ absurd h (notMem_empty _)⟩⟩
      rw [huniv, show (1 - 1 / (n : ℝ) ^ 2) = 1 by simp [hn0]]
      have h1 :
          ((sampleSubgraphPMF (edgesBetween G S T) p).toOuterMeasure Set.univ).toReal = 1 := by
        have hadd := toOuterMeasure_toReal_add_compl
          (sampleSubgraphPMF (edgesBetween G S T) p) Set.univ
        rw [Set.compl_univ, MeasureTheory.measure_empty, ENNReal.toReal_zero, add_zero] at hadd
        exact hadd
      linarith
    · rw [show (1 - 1 / (n : ℝ) ^ 2) = 0 by simp [hn1]]
      exact ENNReal.toReal_nonneg

/-- High-probability max-degree bound on non-frozen left vertices `F`: if every `u ∈ F` has
`edgeDegLeft E u ≤ k * α` (`α ≥ 1`), then all `u ∈ F` satisfy
`degLeft H T u < (36 log n / ε²) * α` except with probability at most `|F| / n⁶`. -/
theorem sample_left_maxDeg_bad_prob_le {S T F : Finset V} {E : Finset (V × V)}
    (hE : E ⊆ S ×ˢ T) {n : ℕ} (hn : 2 ≤ n) {ε k α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 0 < k) (hα : 1 ≤ α)
    (hdeg : ∀ u ∈ F, (edgeDegLeft E u : ℝ) ≤ k * α) :
    let p := sampleProb n ε k
    ((sampleSubgraphPMF E p).toOuterMeasure
      {H | ∃ u ∈ F, 36 * Real.log (n : ℝ) / ε ^ 2 * α ≤ (degLeft H T u : ℝ)}).toReal ≤
      (F.card : ℝ) / (n : ℝ) ^ 6 := by
  classical
  intro p
  unfold sampleSubgraphPMF
  rw [PMF.toOuterMeasure_map_apply]
  let bad (u : V) : Set (E → Bool) :=
    {ω | 36 * Real.log (n : ℝ) / ε ^ 2 * α ≤
      ∑ e : E, if e.1.1 = u ∧ ω e = true then (1 : ℝ) else 0}
  have hsub : sampledDigraph E ⁻¹'
      {H | ∃ u ∈ F, 36 * Real.log (n : ℝ) / ε ^ 2 * α ≤ (degLeft H T u : ℝ)} ⊆
      ⋃ u ∈ F, bad u := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    obtain ⟨u, hu, hge⟩ := hω
    rw [Set.mem_iUnion₂]
    refine ⟨u, hu, ?_⟩
    change 36 * Real.log (n : ℝ) / ε ^ 2 * α ≤
      ∑ e : E, if e.1.1 = u ∧ ω e = true then (1 : ℝ) else 0
    rwa [← degLeft_sampledDigraph hE ω u]
  refine (toOuterMeasure_toReal_mono_set _ hsub).trans ?_
  refine (toOuterMeasure_biUnion_toReal_le _ F bad).trans ?_
  calc ∑ u ∈ F, ((edgeSamplePMF E p).toOuterMeasure (bad u)).toReal
      ≤ ∑ _u ∈ F, (1 / (n : ℝ) ^ 6) := by
        refine sum_le_sum fun u hu ↦ ?_
        have hd : ((univ : Finset E).filter fun e ↦ e.1.1 = u).card = edgeDegLeft E u := by
          unfold edgeDegLeft
          refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
          · intro e he; exact mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro e he
            obtain ⟨hmem, hu'⟩ := mem_filter.mp he
            exact ⟨⟨e, hmem⟩, mem_filter.mpr ⟨mem_univ _, hu'⟩, rfl⟩
        exact bernoulli_sum_maxDeg_bad_prob_le hn hε0 hε1 hk hα
          (fun e : E ↦ e.1.1 = u) (edgeDegLeft E u) hd (hdeg u hu)
    _ = (F.card : ℝ) / (n : ℝ) ^ 6 := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]

/-- High-probability max-degree bound on non-frozen right vertices `F`: if every `v ∈ F` has
`edgeDegRight E v ≤ k * α` (`α ≥ 1`), then all `v ∈ F` satisfy
`degRight H S v < (36 log n / ε²) * α` except with probability at most `|F| / n⁶`. -/
theorem sample_right_maxDeg_bad_prob_le {S T F : Finset V} {E : Finset (V × V)}
    (hE : E ⊆ S ×ˢ T) {n : ℕ} (hn : 2 ≤ n) {ε k α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 0 < k) (hα : 1 ≤ α)
    (hdeg : ∀ v ∈ F, (edgeDegRight E v : ℝ) ≤ k * α) :
    let p := sampleProb n ε k
    ((sampleSubgraphPMF E p).toOuterMeasure
      {H | ∃ v ∈ F, 36 * Real.log (n : ℝ) / ε ^ 2 * α ≤ (degRight H S v : ℝ)}).toReal ≤
      (F.card : ℝ) / (n : ℝ) ^ 6 := by
  classical
  intro p
  unfold sampleSubgraphPMF
  rw [PMF.toOuterMeasure_map_apply]
  let bad (v : V) : Set (E → Bool) :=
    {ω | 36 * Real.log (n : ℝ) / ε ^ 2 * α ≤
      ∑ e : E, if e.1.2 = v ∧ ω e = true then (1 : ℝ) else 0}
  have hsub : sampledDigraph E ⁻¹'
      {H | ∃ v ∈ F, 36 * Real.log (n : ℝ) / ε ^ 2 * α ≤ (degRight H S v : ℝ)} ⊆
      ⋃ v ∈ F, bad v := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    obtain ⟨v, hv, hge⟩ := hω
    rw [Set.mem_iUnion₂]
    refine ⟨v, hv, ?_⟩
    change 36 * Real.log (n : ℝ) / ε ^ 2 * α ≤
      ∑ e : E, if e.1.2 = v ∧ ω e = true then (1 : ℝ) else 0
    rwa [← degRight_sampledDigraph hE ω v]
  refine (toOuterMeasure_toReal_mono_set _ hsub).trans ?_
  refine (toOuterMeasure_biUnion_toReal_le _ F bad).trans ?_
  calc ∑ v ∈ F, ((edgeSamplePMF E p).toOuterMeasure (bad v)).toReal
      ≤ ∑ _v ∈ F, (1 / (n : ℝ) ^ 6) := by
        refine sum_le_sum fun v hv ↦ ?_
        have hd : ((univ : Finset E).filter fun e ↦ e.1.2 = v).card = edgeDegRight E v := by
          unfold edgeDegRight
          refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
          · intro e he; exact mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro e he
            obtain ⟨hmem, hv'⟩ := mem_filter.mp he
            exact ⟨⟨e, hmem⟩, mem_filter.mpr ⟨mem_univ _, hv'⟩, rfl⟩
        exact bernoulli_sum_maxDeg_bad_prob_le hn hε0 hε1 hk hα
          (fun e : E ↦ e.1.2 = v) (edgeDegRight E v) hd (hdeg v hv)
    _ = (F.card : ℝ) / (n : ℝ) ^ 6 := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]

end MainTheorems

end Papers.arxiv_2509_21729
