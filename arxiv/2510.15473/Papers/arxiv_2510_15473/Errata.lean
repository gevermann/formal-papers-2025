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

public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.ProcessProperties
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Errata: Counterexample to the Unguarded Concentration Inequality

Formalizes the counterexample showing that the concentration inequality `\label{ChernoffBound}`
(`Camera-Ready-arXiv-long.tex:1098-1108` in `arXiv:2510.15473v1`) fails as stated for
`0 < δ < κ` because the hypothesis `κ ≤ δ` is omitted.

On the connected complete graph `(⊤ : SimpleGraph (Fin 3))` with `K = 20`, `κ = 10`, `t = 2`,
initial load `x₀ = ![20, 20, 0]`, stochastic weight vector `a = ![1, 0, 0]`, `δ = 1`, matchings
`{0, 2}` in round `1` and `{1, 2}` in round `2`, and a genuine infinite-product fair coin measure
`Measure.infinitePi`, every realization deterministically yields `X^(2) = ![10, 15, 15]` (all
paired loads have even sums), so `|∑ w, a w * X_w^(2) - avgLoad x₀| = 10 / 3 ≥ 1` with
probability `1 > 2 * exp(-81 / 4)`.

All proofs use standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2510_15473.cexMatchings_isSmoothingSeq`: `(20, 10)`-smoothing on `Fin 3`.
* `Papers.arxiv_2510_15473.cexCoins_isFairStandardCoinProcess`: genuine `Measure.infinitePi`
  fair standard coin process.
* `Papers.arxiv_2510_15473.chernoffBound_unguarded_counterexample`: concrete counterexample.
* `Papers.arxiv_2510_15473.chernoffBound_unguarded_false`: negation of the literal unguarded
  claim under all standing and local hypotheses without `κ ≤ δ`.
* `Papers.arxiv_2510_15473.chernoffBound_hypotheses_inhabited`: joint satisfiability witness on
  a connected graph with genuine fair coins.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section CounterexampleGraphAndMatchings

/-- Single-edge matching subgraph on `{u, v}` inside the complete graph on `Fin 3`. -/
def cexEdgeSubgraph (u v : Fin 3) (huv : u ≠ v) : Subgraph (⊤ : SimpleGraph (Fin 3)) where
  verts := {u, v}
  Adj a b := (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  adj_sub hab := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]
  edge_vert hab := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  symm := ⟨fun {a b} hab ↦ by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩

/-- Vertex set of `cexEdgeSubgraph u v huv`. -/
@[simp]
theorem cexEdgeSubgraph_verts (u v : Fin 3) (huv : u ≠ v) :
    (cexEdgeSubgraph u v huv).verts = {u, v} := by rfl

/-- Adjacency characterization for `cexEdgeSubgraph u v huv`. -/
@[simp]
theorem cexEdgeSubgraph_adj_iff (u v : Fin 3) (huv : u ≠ v) (a b : Fin 3) :
    (cexEdgeSubgraph u v huv).Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by rfl

/-- Support characterization for `cexEdgeSubgraph u v huv`. -/
@[simp]
theorem cexEdgeSubgraph_mem_support_iff (u v : Fin 3) (huv : u ≠ v) (a : Fin 3) :
    a ∈ (cexEdgeSubgraph u v huv).support ↔ a = u ∨ a = v := by
  simp only [Subgraph.mem_support, cexEdgeSubgraph_adj_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ Or.inl h1) (fun ⟨h1, _⟩ ↦ Or.inr h1),
    fun h ↦ h.elim (fun ha ↦ ⟨v, Or.inl ⟨ha, rfl⟩⟩) (fun ha ↦ ⟨u, Or.inr ⟨ha, rfl⟩⟩)⟩

/-- Any single-edge subgraph `cexEdgeSubgraph u v huv` is a matching. -/
theorem cexEdgeSubgraph_isMatching (u v : Fin 3) (huv : u ≠ v) :
    (cexEdgeSubgraph u v huv).IsMatching := by
  intro a ha
  simp only [cexEdgeSubgraph_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · exact ⟨v, by simp, fun b hb ↦ ((cexEdgeSubgraph_adj_iff a v huv a b).mp hb).elim
      (fun h ↦ h.2) (fun h ↦ absurd h.1 huv)⟩
  · exact ⟨u, by simp, fun b hb ↦ ((cexEdgeSubgraph_adj_iff u a huv a b).mp hb).elim
      (fun h ↦ absurd h.1 huv.symm) (fun h ↦ h.2)⟩

/-- Round-1 matching pairing `{0, 2}` in the complete graph on `Fin 3`. -/
def cexMatching1 : Subgraph (⊤ : SimpleGraph (Fin 3)) := cexEdgeSubgraph 0 2 (by decide)

/-- Definitional unfolding of `cexMatching1`. -/
theorem cexMatching1_def : cexMatching1 = cexEdgeSubgraph 0 2 (by decide) := by rfl

/-- Round-2 matching pairing `{1, 2}` in the complete graph on `Fin 3`. -/
def cexMatching2 : Subgraph (⊤ : SimpleGraph (Fin 3)) := cexEdgeSubgraph 1 2 (by decide)

/-- Definitional unfolding of `cexMatching2`. -/
theorem cexMatching2_def : cexMatching2 = cexEdgeSubgraph 1 2 (by decide) := by rfl

/-- Matching sequence using `{0, 2}` in round `1` and `{1, 2}` in all other rounds. -/
def cexMatchings : ℕ → Subgraph (⊤ : SimpleGraph (Fin 3))
  | 1 => cexMatching1
  | _ => cexMatching2

/-- Round-1 value of `cexMatchings`. -/
@[simp] theorem cexMatchings_one : cexMatchings 1 = cexMatching1 := by rfl

/-- Round-2 value of `cexMatchings`. -/
@[simp] theorem cexMatchings_two : cexMatchings 2 = cexMatching2 := by rfl

/-- Every matching in `cexMatchings` is valid. -/
theorem cexMatchings_isMatching (s : ℕ) : (cexMatchings s).IsMatching :=
  match s with
  | 1 => cexEdgeSubgraph_isMatching 0 2 (by decide)
  | 0 | _ + 2 => cexEdgeSubgraph_isMatching 1 2 (by decide)

end CounterexampleGraphAndMatchings

section SmoothingAndDeterministicRun

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma fin3_eq {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  funext (fin3_forall h0 h1 h2)

private lemma vecMul_balancingMatrix_cexMatching1 (y : Fin 3 → ℝ) :
    y ᵥ* balancingMatrix cexMatching1 = ![(y 0 + y 2) / 2, y 1, (y 0 + y 2) / 2] := by
  refine fin3_eq ?_ ?_ ?_ <;>
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · rw [balancingMatrix_self_of_mem (by simp [cexMatching1_def]),
      balancingMatrix_of_ne_of_not_adj (by decide) (by simp [cexMatching1_def]),
      balancingMatrix_of_adj (by simp [cexMatching1_def])]; ring
  · rw [balancingMatrix_of_ne_of_not_adj (by decide) (by simp [cexMatching1_def]),
      balancingMatrix_self_of_not_mem (by simp [cexMatching1_def]),
      balancingMatrix_of_ne_of_not_adj (by decide) (by simp [cexMatching1_def])]; ring
  · rw [balancingMatrix_of_adj (by simp [cexMatching1_def]),
      balancingMatrix_of_ne_of_not_adj (by decide) (by simp [cexMatching1_def]),
      balancingMatrix_self_of_mem (by simp [cexMatching1_def])]; ring

private lemma vecMul_balancingMatrix_cexMatching2 (z : Fin 3 → ℝ) :
    z ᵥ* balancingMatrix cexMatching2 = ![z 0, (z 1 + z 2) / 2, (z 1 + z 2) / 2] := by
  refine fin3_eq ?_ ?_ ?_ <;>
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · rw [balancingMatrix_self_of_not_mem (by simp [cexMatching2_def]),
      balancingMatrix_of_ne_of_not_adj (by decide) (by simp [cexMatching2_def]),
      balancingMatrix_of_ne_of_not_adj (by decide) (by simp [cexMatching2_def])]; ring
  · rw [balancingMatrix_of_ne_of_not_adj (by decide) (by simp [cexMatching2_def]),
      balancingMatrix_self_of_mem (by simp [cexMatching2_def]),
      balancingMatrix_of_adj (by simp [cexMatching2_def])]; ring
  · rw [balancingMatrix_of_ne_of_not_adj (by decide) (by simp [cexMatching2_def]),
      balancingMatrix_of_adj (by simp [cexMatching2_def]),
      balancingMatrix_self_of_mem (by simp [cexMatching2_def])]; ring

/-- The two-round sequence `cexMatchings` is `(20, 10)`-smoothing on `Fin 3`. -/
theorem cexMatchings_isSmoothingSeq : IsSmoothingSeq cexMatchings 2 20 10 := by
  rw [isSmoothingSeq_iff]
  refine ⟨by decide, fun y hy ↦ ?_⟩
  have hprod : matrixProd (fun s ↦ balancingMatrix (cexMatchings s)) 1 2 =
      balancingMatrix cexMatching1 * balancingMatrix cexMatching2 := by
    rw [matrixProd_succ_right _ (by decide), matrixProd_self, cexMatchings_one, cexMatchings_two]
  let w : Fin 3 → ℝ :=
    ![(y 0 + y 2) / 2, (y 1 + (y 0 + y 2) / 2) / 2, (y 1 + (y 0 + y 2) / 2) / 2]
  have hvec : y ᵥ* matrixProd (fun s ↦ balancingMatrix (cexMatchings s)) 1 2 = w := by
    rw [hprod, ← Matrix.vecMul_vecMul, vecMul_balancingMatrix_cexMatching1,
      vecMul_balancingMatrix_cexMatching2]; rfl
  rw [hvec, discr_eq_sup'_sub_inf']
  obtain ⟨u, _, hu⟩ := exists_mem_eq_sup' univ_nonempty w
  obtain ⟨v, _, hv⟩ := exists_mem_eq_inf' univ_nonempty w
  rw [hu, hv]
  have h01' := abs_le.mp ((abs_sub_le_discr y 0 1).trans hy)
  have h21' := abs_le.mp ((abs_sub_le_discr y 2 1).trans hy)
  suffices hall : ∀ a b : Fin 3, w a - w b ≤ 10 from hall u v
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) <;>
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith

/-- Discrepancy of the initial load vector `![20, 20, 0]` is `20`. -/
theorem cexInitLoad_discr : natDiscr (![20, 20, 0] : Fin 3 → ℕ) = 20 := by
  rw [natDiscr_def, discr_eq_sup'_sub_inf']
  have hsup : univ.sup' univ_nonempty (fun v : Fin 3 ↦ ((![20, 20, 0] : Fin 3 → ℕ) v : ℝ)) =
      20 := le_antisymm (sup'_le _ _ fun v _ ↦ by fin_cases v <;> norm_num)
    ((le_sup' (fun v : Fin 3 ↦ ((![20, 20, 0] : Fin 3 → ℕ) v : ℝ)) (mem_univ 0)).trans'
      (by norm_num))
  have hinf : univ.inf' univ_nonempty (fun v : Fin 3 ↦ ((![20, 20, 0] : Fin 3 → ℕ) v : ℝ)) =
      0 := le_antisymm
    ((inf'_le (fun v : Fin 3 ↦ ((![20, 20, 0] : Fin 3 → ℕ) v : ℝ)) (mem_univ 2)).trans
      (by norm_num)) (le_inf' _ _ fun v _ ↦ by fin_cases v <;> norm_num)
  rw [hsup, hinf]; norm_num

/-- Average load of `![20, 20, 0]` is `40 / 3`. -/
theorem cexInitLoad_avgLoad : avgLoad (![20, 20, 0] : Fin 3 → ℕ) = 40 / 3 := by
  rw [avgLoad_def, Fin.sum_univ_three, Fintype.card_fin]; norm_num

/-- Regardless of the coin outcomes, two rounds of `cexMatchings` from `![20, 20, 0]`
deterministically reach `![10, 15, 15]`. -/
theorem standardRun_cexMatchings_two (coins : ℕ → Sym2 (Fin 3) → Bool) :
    standardRun cexMatchings cexMatchings_isMatching coins ![20, 20, 0] 2 = ![10, 15, 15] := by
  have h1 : standardRun cexMatchings cexMatchings_isMatching coins ![20, 20, 0] 1 =
      ![10, 20, 10] := by
    rw [standardRun_succ, standardRun_zero]
    refine fin3_eq ?_ ?_ ?_
    · rw [standardStep_of_adj (cexMatchings_isMatching 1) _ _ (v := 2)
        (by simp [cexMatching1_def])]; cases coins 1 s(0, 2) <;> norm_num
    · rw [standardStep_of_not_mem (cexMatchings_isMatching 1) _ _ (by simp [cexMatching1_def])]
      norm_num
    · rw [standardStep_of_adj (cexMatchings_isMatching 1) _ _ (v := 0)
        (by simp [cexMatching1_def])]; cases coins 1 s(2, 0) <;> norm_num
  rw [standardRun_succ, h1]
  refine fin3_eq ?_ ?_ ?_
  · rw [standardStep_of_not_mem (cexMatchings_isMatching 2) _ _ (by simp [cexMatching2_def])]
    norm_num
  · rw [standardStep_of_adj (cexMatchings_isMatching 2) _ _ (v := 2)
      (by simp [cexMatching2_def])]; cases coins 2 s(1, 2) <;> norm_num
  · rw [standardStep_of_adj (cexMatchings_isMatching 2) _ _ (v := 1)
      (by simp [cexMatching2_def])]; cases coins 2 s(2, 1) <;> norm_num

/-- The weight vector `![1, 0, 0]` is stochastic and has unit `ℓ₂`-norm squared. -/
theorem cexWeights_stochastic :
    (∀ w : Fin 3, 0 ≤ (![1, 0, 0] : Fin 3 → ℝ) w) ∧
      ∑ w : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) w = 1 ∧
      ∑ w : Fin 3, ((![1, 0, 0] : Fin 3 → ℝ) w) ^ 2 = 1 :=
  ⟨fun w ↦ by fin_cases w <;> norm_num, by rw [Fin.sum_univ_three]; norm_num,
    by rw [Fin.sum_univ_three]; norm_num⟩

/-- Every coin realization yields deviation `10 / 3 ≥ 1` at round `2` for `a = ![1, 0, 0]`. -/
theorem cexDeviation_ge_one (coins : ℕ → Sym2 (Fin 3) → Bool) :
    (1 : ℝ) ≤ |∑ w : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) w *
      (standardRun cexMatchings cexMatchings_isMatching coins ![20, 20, 0] 2 w : ℝ) -
        avgLoad (![20, 20, 0] : Fin 3 → ℕ)| := by
  rw [standardRun_cexMatchings_two, cexInitLoad_avgLoad, Fin.sum_univ_three]; norm_num

end SmoothingAndDeterministicRun

section FairCoinSpaceAndCounterexample

/-- Fair coin probability measure on `Bool`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `fairBoolMeasure`. -/
theorem fairBoolMeasure_def :
    fairBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- `fairBoolMeasure` is a probability measure. -/
theorem isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by rw [fairBoolMeasure_def]; simp [ENNReal.inv_two_add_inv_two]⟩

/-- Infinite-product fair coin measure on `(ℕ × Sym2 (Fin 3)) → Bool`. -/
noncomputable def cexCoinMeasure : Measure (ℕ × Sym2 (Fin 3) → Bool) :=
  Measure.infinitePi (fun _ ↦ fairBoolMeasure)

/-- Definitional unfolding of `cexCoinMeasure`. -/
theorem cexCoinMeasure_def :
    cexCoinMeasure = Measure.infinitePi (fun _ ↦ fairBoolMeasure) := by rfl

/-- `cexCoinMeasure` is a probability measure. -/
theorem isProbabilityMeasure_cexCoinMeasure : IsProbabilityMeasure cexCoinMeasure := by
  refine ⟨?_⟩
  have hfair : ∀ _ : ℕ × Sym2 (Fin 3), IsProbabilityMeasure fairBoolMeasure :=
    fun _ ↦ isProbabilityMeasure_fairBoolMeasure
  have hmap := @Measure.infinitePi_map_eval _ _ _ (fun _ ↦ fairBoolMeasure) hfair (0, s(0, 0))
  rw [show cexCoinMeasure Set.univ =
      (cexCoinMeasure.map (fun ω : ℕ × Sym2 (Fin 3) → Bool ↦ ω (0, s(0, 0)))) Set.univ from by
    rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, Set.preimage_univ],
    cexCoinMeasure_def, hmap]
  exact isProbabilityMeasure_fairBoolMeasure.measure_univ

/-- Coordinate projection extracting the coin flip for round `t` and pair `e`. -/
def cexCoins (t : ℕ) (e : Sym2 (Fin 3)) (ω : ℕ × Sym2 (Fin 3) → Bool) : Bool :=
  ω (t, e)

/-- Definitional unfolding of `cexCoins`. -/
theorem cexCoins_def (t : ℕ) (e : Sym2 (Fin 3)) :
    cexCoins t e = fun ω : ℕ × Sym2 (Fin 3) → Bool ↦ ω (t, e) := by rfl

/-- Evaluation of `cexCoins`. -/
@[simp]
theorem cexCoins_apply (t : ℕ) (e : Sym2 (Fin 3)) (ω : ℕ × Sym2 (Fin 3) → Bool) :
    cexCoins t e ω = ω (t, e) := by rfl

/-- `cexCoins` under `cexCoinMeasure` forms a genuine fair standard coin process independent of
the deterministic matching sequence `cexMatchings`. -/
theorem cexCoins_isFairStandardCoinProcess
    (mSub : MeasurableSpace (Subgraph (⊤ : SimpleGraph (Fin 3)))) :
    @IsFairStandardCoinProcess (Fin 3) (ℕ × Sym2 (Fin 3) → Bool) inferInstance
      (⊤ : SimpleGraph (Fin 3)) mSub (fun s _ ↦ cexMatchings s) cexCoins cexCoinMeasure := by
  rw [isFairStandardCoinProcess_iff]
  have hprob : IsProbabilityMeasure cexCoinMeasure := isProbabilityMeasure_cexCoinMeasure
  have hfair : ∀ _ : ℕ × Sym2 (Fin 3), IsProbabilityMeasure fairBoolMeasure :=
    fun _ ↦ isProbabilityMeasure_fairBoolMeasure
  refine ⟨fun t e ↦ by rw [cexCoins_def]; exact measurable_pi_apply (t, e), fun t e ↦ ?_, ?_, ?_⟩
  · have hmap := @Measure.infinitePi_map_eval _ _ _ (fun _ ↦ fairBoolMeasure) hfair (t, e)
    rw [Measure.real_def,
      show {ω : ℕ × Sym2 (Fin 3) → Bool | cexCoins t e ω = true} =
        (fun ω : ℕ × Sym2 (Fin 3) → Bool ↦ ω (t, e)) ⁻¹' ({true} : Set Bool) from
          by ext ω; simp [cexCoins_apply],
      ← Measure.map_apply (measurable_pi_apply (t, e)) (MeasurableSet.singleton true),
      cexCoinMeasure_def, hmap, fairBoolMeasure_def]
    simp
  · rw [show (fun p : ℕ × Sym2 (Fin 3) ↦ cexCoins p.1 p.2) =
        (fun p (ω : ℕ × Sym2 (Fin 3) → Bool) ↦ id (ω p)) from by ext p ω; simp [cexCoins_apply],
      cexCoinMeasure_def]
    exact @ProbabilityTheory.iIndepFun_infinitePi _ _ _ _ _ (fun _ ↦ fairBoolMeasure) hfair
      (fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  · rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s _ _ _
    by_cases hs : cexMatchings ∈ s
    · rw [show (fun (_ : ℕ × Sym2 (Fin 3) → Bool) ↦ cexMatchings) ⁻¹' s = Set.univ from
        by ext; simp [hs], Set.univ_inter, hprob.measure_univ, one_mul]
    · rw [show (fun (_ : ℕ × Sym2 (Fin 3) → Bool) ↦ cexMatchings) ⁻¹' s = ∅ from
        by ext; simp [hs], Set.empty_inter, measure_empty, zero_mul]

/-- Numerical bound showing the right-hand side `2 * exp(-81 / 4)` is strictly below `1`. -/
theorem two_mul_exp_neg_81_div_4_lt_one :
    2 * Real.exp (-(((1 : ℝ) - 10) ^ 2 / (4 * 1))) < 1 := by
  have hexp : (2 : ℝ) < Real.exp (81 / 4) := by
    linarith [Real.add_one_lt_exp (by norm_num : (81 / 4 : ℝ) ≠ 0)]
  rw [show -(((1 : ℝ) - 10) ^ 2 / (4 * 1)) = -(81 / 4) by norm_num, Real.exp_neg]
  calc 2 * (Real.exp (81 / 4))⁻¹
      < Real.exp (81 / 4) * (Real.exp (81 / 4))⁻¹ :=
        mul_lt_mul_of_pos_right hexp (inv_pos.mpr (Real.exp_pos _))
    _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'

/-- Concrete counterexample to the unguarded concentration bound without `κ ≤ δ`:
all standing and local hypotheses hold with `G = ⊤ : SimpleGraph (Fin 3)`, `t = 2`, `K = 20`,
`κ = 10`, `x₀ = ![20, 20, 0]`, `a = ![1, 0, 0]`, `δ = 1`, and genuine fair coin measure
`cexCoinMeasure`, while the tail probability equals `1` and the exponential bound is `< 1`. -/
theorem chernoffBound_unguarded_counterexample
    (mSub : MeasurableSpace (Subgraph (⊤ : SimpleGraph (Fin 3)))) :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
    IsProbabilityMeasure cexCoinMeasure ∧
    @IsFairStandardCoinProcess (Fin 3) (ℕ × Sym2 (Fin 3) → Bool) inferInstance
      (⊤ : SimpleGraph (Fin 3)) mSub (fun s _ ↦ cexMatchings s) cexCoins cexCoinMeasure ∧
    (1 ≤ 2 ∧ (0 : ℝ) < 10 ∧ (10 : ℝ) < 20 ∧
      natDiscr (![20, 20, 0] : Fin 3 → ℕ) ≤ 20 ∧
      IsSmoothingSeq cexMatchings 2 20 10 ∧
      (∀ w : Fin 3, 0 ≤ (![1, 0, 0] : Fin 3 → ℝ) w) ∧
      ∑ w : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) w = 1 ∧
      (0 : ℝ) < 1) ∧
    2 * Real.exp (-(((1 : ℝ) - 10) ^ 2 / (4 * ∑ w : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) w ^ 2))) <
      cexCoinMeasure.real {ω | (1 : ℝ) ≤ |∑ w : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) w *
        (standardRun cexMatchings cexMatchings_isMatching (fun s e ↦ cexCoins s e ω)
          ![20, 20, 0] 2 w : ℝ) - avgLoad (![20, 20, 0] : Fin 3 → ℕ)|} := by
  have hprob : IsProbabilityMeasure cexCoinMeasure := isProbabilityMeasure_cexCoinMeasure
  have huniv : {ω : ℕ × Sym2 (Fin 3) → Bool | (1 : ℝ) ≤ |∑ w : Fin 3,
      (![1, 0, 0] : Fin 3 → ℝ) w * (standardRun cexMatchings cexMatchings_isMatching
        (fun s e ↦ cexCoins s e ω) ![20, 20, 0] 2 w : ℝ) -
        avgLoad (![20, 20, 0] : Fin 3 → ℕ)|} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ cexDeviation_ge_one (fun s e ↦ cexCoins s e ω)
  refine ⟨SimpleGraph.connected_top, hprob, cexCoins_isFairStandardCoinProcess mSub,
    ⟨by decide, by norm_num, by norm_num, cexInitLoad_discr.le, cexMatchings_isSmoothingSeq,
      cexWeights_stochastic.1, cexWeights_stochastic.2.1, by norm_num⟩, ?_⟩
  rw [huniv, probReal_univ, cexWeights_stochastic.2.2]
  exact two_mul_exp_neg_81_div_4_lt_one

/-- Negation of the literal unguarded statement of `ChernoffBound` (`∀ δ > 0` without `κ ≤ δ`)
with all standing and local hypotheses intact. -/
theorem chernoffBound_unguarded_false :
    ¬ (∀ {V Ω : Type} [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace Ω]
        (G : SimpleGraph V) (_hG : G.Connected) [MeasurableSpace (Subgraph G)]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
        (sCoins : ℕ → Sym2 V → Ω → Bool)
        (_hfair : IsFairStandardCoinProcess (fun s _ ↦ M s) sCoins P)
        (x₀ : V → ℕ) (t : ℕ) (K κ : ℝ)
        (_ht : 1 ≤ t) (_hκ_pos : 0 < κ) (_hκK : κ < K) (_hx₀ : natDiscr x₀ ≤ K)
        (_hsmooth : IsSmoothingSeq M t K κ)
        (a : V → ℝ) (_ha_nonneg : ∀ w, 0 ≤ a w) (_ha_sum : ∑ w, a w = 1)
        (δ : ℝ) (_hδ : 0 < δ),
        P.real {ω | δ ≤ |∑ w, a w * (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w : ℝ) -
          avgLoad x₀|} ≤
          2 * Real.exp (-((δ - κ) ^ 2 / (4 * ∑ w, a w ^ 2)))) := by
  intro hbound
  obtain ⟨hG, hprob, hfair, ⟨ht, hκ, hκK, hx₀, hsmooth, ha0, hasum, hδ⟩, hlt⟩ :=
    chernoffBound_unguarded_counterexample ⊤
  have hle := @hbound (Fin 3) (ℕ × Sym2 (Fin 3) → Bool) inferInstance inferInstance inferInstance
    inferInstance (⊤ : SimpleGraph (Fin 3)) hG ⊤ cexCoinMeasure hprob cexMatchings
    cexMatchings_isMatching cexCoins hfair ![20, 20, 0] 2 20 10 ht hκ hκK hx₀ hsmooth
    ![1, 0, 0] ha0 hasum 1 hδ
  linarith

/-- Joint satisfiability witness for all standing and repaired hypotheses of `ChernoffBound`
(including `G.Connected`, genuine fair `Measure.infinitePi` coins, `(K, κ)`-smoothing, and
`κ ≤ δ`) on `Fin 3`. -/
theorem chernoffBound_hypotheses_inhabited :
    ∃ (V Ω : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (_ : MeasurableSpace Ω)
      (G : SimpleGraph V) (_ : MeasurableSpace (Subgraph G)) (P : Measure Ω)
      (M : ℕ → Subgraph G) (sCoins : ℕ → Sym2 V → Ω → Bool)
      (x₀ : V → ℕ) (t : ℕ) (K κ : ℝ) (a : V → ℝ) (δ : ℝ),
      G.Connected ∧ IsProbabilityMeasure P ∧ (∀ s, (M s).IsMatching) ∧
      IsFairStandardCoinProcess (fun s _ ↦ M s) sCoins P ∧
      1 ≤ t ∧ 0 < κ ∧ κ < K ∧ natDiscr x₀ ≤ K ∧ IsSmoothingSeq M t K κ ∧
      (∀ w, 0 ≤ a w) ∧ ∑ w, a w = 1 ∧ 0 < δ ∧ κ ≤ δ := by
  refine ⟨Fin 3, ℕ × Sym2 (Fin 3) → Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, ⊤, ⊤, cexCoinMeasure, cexMatchings, cexCoins, ![20, 20, 0], 2, 20, 10,
    ![1, 0, 0], 11, SimpleGraph.connected_top, isProbabilityMeasure_cexCoinMeasure,
    cexMatchings_isMatching, cexCoins_isFairStandardCoinProcess ⊤, by decide, by norm_num,
    by norm_num, cexInitLoad_discr.le, cexMatchings_isSmoothingSeq, cexWeights_stochastic.1,
    cexWeights_stochastic.2.1, by norm_num, by norm_num⟩

end FairCoinSpaceAndCounterexample

end Papers.arxiv_2510_15473
