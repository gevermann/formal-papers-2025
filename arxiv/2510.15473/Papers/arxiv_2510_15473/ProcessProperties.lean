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
public import TauCeti.Probability.Moments.Azuma
public import PaperLib.Probability.Martingale.VanRyzin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Appendix A Tools: Tail Bounds, Discrete Coupling, and Matrix $L^2$ Bounds

Formalizes Appendix A of `arXiv:2510.15473v1`:
1. **Tail bounds and conditional expectations**: `azuma_hoeffding_diff_abs_ge_le`,
   `azuma_hoeffding_abs_ge_le`, and
   `condExp_mul_known`.
2. **Discrete process monotonicity and coupling**: `standardStep_min_le`, `standardStep_le_max`,
   `discr_standardStep_le`, `discr_standardRun_antitone`, `avgLoad_add_const`,
   `standardStep_add_const`, `standardRun_add_const`, `standardStep_mono`, `standardRun_mono`,
   `standardRun_sub_posPart_le`,
   `standardStep_const_sub`, `standardRun_const_sub`,
   `lowerTail_le_upperTail_of_fixedMatchings`, and
   `lower_tail_bound_via_flip`.
3. **Matrix and $\ell_2$ bounds**: `rowDistSqUniform_eq_rowNormSq_sub_inv`,
`sum_vecMul_sq_eq_sub_inv`, `sum_vecMul_sq_le_of_mem_doublyStochastic`,
   `sum_sq_sub_sum_vecMul_balancingMatrix_sq`, `rowDistSqUniform_mul_doublyStochastic_le`,
   `rowDistSqUniform_matrixProd_antitone`,
   `discr_vecMul_le_of_mem_doublyStochastic`, `discr_vecMul_matrixProd_antitone`,
   `isSmoothingSeq_of_rowDistSqUniform_le`,
   `IsSmoothingSeq.smul`, and `IsSmoothingSeq.comp`.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_15473

section TailAndConditionalExpectation

/-- Two-sided Azuma–Hoeffding inequality for adapted martingale differences `D`. -/
theorem azuma_hoeffding_diff_abs_ge_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
    {D : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (h_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t))
    (hc : ∀ t, 0 ≤ c t) (h_bound : ∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ c t)
    (h_mart : ∀ t, P[D t | ℱ t] =ᵐ[P] 0) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ t ∈ Finset.range n, D t ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ t ∈ Finset.range n, c t ^ 2)) :=
  _root_.ProbabilityTheory.azuma_hoeffding_abs_ge_le h_adapted hc h_bound h_mart n hε

/-- Azuma–Hoeffding inequality for a martingale `X`. -/
theorem azuma_hoeffding_abs_ge_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ P) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (h_bound : ∀ k, 1 ≤ k → ∀ᵐ ω ∂P, |X k ω - X (k - 1) ω| ≤ c k)
    (t : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.real {ω | lam ≤ |X t ω - X 0 ω|} ≤
      2 * Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.Icc 1 t, c k ^ 2)) := by
  let D : ℕ → Ω → ℝ := fun k ω ↦ X (k + 1) ω - X k ω
  have h_adapted : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k) := fun k ↦
    (hX.stronglyMeasurable (k + 1)).sub ((hX.stronglyMeasurable k).mono (ℱ.mono k.le_succ))
  have h_bdd : ∀ k, ∀ᵐ ω ∂P, |D k ω| ≤ c (k + 1) := fun k ↦ by
    simpa [D] using h_bound (k + 1) (Nat.succ_pos k)
  have h_mart : ∀ k, P[D k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    have hsub := condExp_sub (hX.integrable (k + 1)) (hX.integrable k) (ℱ k)
    have hxk := condExp_of_stronglyMeasurable (ℱ.le k) (hX.stronglyMeasurable k) (hX.integrable k)
    filter_upwards [hsub, hX.condExp_ae_eq k.le_succ] with ω hω1 hω2
    change P[X (k + 1) - X k | ℱ k] ω = 0
    rw [hω1]; simp [Pi.sub_apply, hω2, hxk]
  have h_az := _root_.ProbabilityTheory.azuma_hoeffding_abs_ge_le h_adapted
    (fun k ↦ hc (k + 1)) h_bdd h_mart t hlam
  have hsum_c : ∀ m : ℕ, ∑ k ∈ Finset.range m, c (k + 1) ^ 2 =
      ∑ k ∈ Finset.Icc 1 m, c k ^ 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp), add_comm]
  have hset : {ω | lam ≤ |X t ω - X 0 ω|} = {ω | lam ≤ |∑ k ∈ Finset.range t, D k ω|} := by
    ext ω; have hD : ∑ k ∈ Finset.range t, D k ω = X t ω - X 0 ω :=
      Finset.sum_range_sub (fun k ↦ X k ω) t
    simp only [Set.mem_ofPred_eq, hD]
  rw [hset, ← hsum_c t]; exact h_az

/-- Pull-out property of conditional expectation. -/
theorem condExp_mul_known {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : StronglyMeasurable[m] X)
    (hXY : Integrable (fun ω ↦ X ω * Y ω) P) (hY : Integrable Y P) :
    P[fun ω ↦ X ω * Y ω | m] =ᵐ[P] fun ω ↦ X ω * (P[Y | m]) ω :=
  MeasureTheory.condExp_mul_of_stronglyMeasurable_left hX hXY hY

end TailAndConditionalExpectation

section DiscreteProcessCoupling

/-- Every node load after `standardStep` is at least the minimum initial load. -/
theorem standardStep_min_le {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) (u : V) :
    univ.inf' univ_nonempty x ≤ standardStep M hM coin x u := by
  classical
  by_cases hu : u ∈ M.support
  · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM hu
    have h1 := inf'_le x (mem_univ u); have h2 := inf'_le x (mem_univ v)
    rw [standardStep_of_adj hM coin x huv]; split_ifs <;> omega
  · rw [standardStep_of_not_mem hM coin x hu]; exact inf'_le x (mem_univ u)

/-- Every node load after `standardStep` is at most the maximum initial load. -/
theorem standardStep_le_max {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) (u : V) :
    standardStep M hM coin x u ≤ univ.sup' univ_nonempty x := by
  classical
  by_cases hu : u ∈ M.support
  · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM hu
    have h1 := le_sup' x (mem_univ u); have h2 := le_sup' x (mem_univ v)
    rw [standardStep_of_adj hM coin x huv]; split_ifs <;> omega
  · rw [standardStep_of_not_mem hM coin x hu]; exact le_sup' x (mem_univ u)

/-- One round of `standardStep` does not increase discrepancy. -/
theorem discr_standardStep_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) :
    natDiscr (standardStep M hM coin x) ≤ natDiscr x := by
  by_cases hne : Nonempty V
  · rw [natDiscr_def, natDiscr_def, discr_eq_sup'_sub_inf', discr_eq_sup'_sub_inf']
    have hsup : univ.sup' univ_nonempty (fun v ↦ (standardStep M hM coin x v : ℝ)) ≤
        univ.sup' univ_nonempty (fun v ↦ (x v : ℝ)) := by
      obtain ⟨v, _, hv⟩ := exists_mem_eq_sup' univ_nonempty x
      refine sup'_le _ _ fun u _ ↦ ?_
      exact (Nat.cast_le.mpr ((standardStep_le_max M hM coin x u).trans_eq hv)).trans
        (le_sup' (fun w ↦ (x w : ℝ)) (mem_univ v))
    have hinf : univ.inf' univ_nonempty (fun v ↦ (x v : ℝ)) ≤
        univ.inf' univ_nonempty (fun v ↦ (standardStep M hM coin x v : ℝ)) := by
      obtain ⟨v, _, hv⟩ := exists_mem_eq_inf' univ_nonempty x
      refine le_inf' _ _ fun u _ ↦ ?_
      exact (inf'_le (fun w ↦ (x w : ℝ)) (mem_univ v)).trans
        (Nat.cast_le.mpr (hv.symm.trans_le (standardStep_min_le M hM coin x u)))
    linarith
  · simp [natDiscr_def, discr_def, hne]

/-- The discrepancy of `standardRun` is antitone in round `t`. -/
theorem discr_standardRun_antitone {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool)
    (x₀ : V → ℕ) : Antitone (fun t ↦ natDiscr (standardRun M hM coins x₀ t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [standardRun_succ]; exact discr_standardStep_le _ (hM (t + 1)) _ _

/-- Any uniform upper bound `x v ≤ K₀` is preserved by `standardStep`. -/
theorem standardStep_le_const {V : Type*} {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (coin : Sym2 V → Bool) {x : V → ℕ} {K₀ : ℕ}
    (hx : ∀ v, x v ≤ K₀) (u : V) : standardStep M hM coin x u ≤ K₀ := by
  classical
  by_cases hu : u ∈ M.support
  · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM hu
    have h1 := hx u; have h2 := hx v
    rw [standardStep_of_adj hM coin x huv]; split_ifs <;> omega
  · rw [standardStep_of_not_mem hM coin x hu]; exact hx u

/-- Any uniform upper bound `x₀ v ≤ K₀` is preserved across `standardRun`. -/
theorem standardRun_le_const {V : Type*} {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool)
    {x₀ : V → ℕ} {K₀ : ℕ} (hx₀ : ∀ v, x₀ v ≤ K₀) (t : ℕ) (u : V) :
    standardRun M hM coins x₀ t u ≤ K₀ := by
  induction t generalizing u with
  | zero => simp [standardRun_zero, hx₀ u]
  | succ t ih => rw [standardRun_succ]; exact standardStep_le_const _ (hM (t + 1)) _ ih u

/-- Shifting every vertex load by `+ α` shifts `avgLoad` by `+ (α : ℝ)`. -/
theorem avgLoad_add_const {V : Type*} [Fintype V] [Nonempty V] (x : V → ℕ) (α : ℕ) :
    avgLoad (fun v ↦ x v + α) = avgLoad x + (α : ℝ) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avgLoad_def, Nat.cast_add, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp [hn]

/-- Uniform load shift commutes with `standardStep`. -/
theorem standardStep_add_const {V : Type*} {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) (α : ℕ) (u : V) :
    standardStep M hM coin (fun v ↦ x v + α) u = standardStep M hM coin x u + α := by
  classical
  by_cases hu : u ∈ M.support
  · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM hu
    rw [standardStep_of_adj hM coin (fun w ↦ x w + α) huv, standardStep_of_adj hM coin x huv]
    by_cases hle : x v ≤ x u
    · simp only [hle, show x v + α ≤ x u + α by omega, ↓reduceIte]
      cases coin s(u, v) <;> simp <;> omega
    · simp only [hle, show ¬ x v + α ≤ x u + α by omega, ↓reduceIte]
      cases coin s(u, v) <;> simp <;> omega
  · rw [standardStep_of_not_mem hM coin (fun w ↦ x w + α) hu,
      standardStep_of_not_mem hM coin x hu]

/-- Uniform load shift commutes with `standardRun` (Observation,
`Camera-Ready-arXiv-long.tex:2455-2462`, item 1). -/
theorem standardRun_add_const {V : Type*} {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool)
    (x₀ : V → ℕ) (α t : ℕ) (u : V) :
    standardRun M hM coins (fun v ↦ x₀ v + α) t u = standardRun M hM coins x₀ t u + α := by
  induction t generalizing u with
  | zero => simp [standardRun_zero]
  | succ t ih =>
    rw [standardRun_succ, standardRun_succ]
    rw [show standardRun M hM coins (fun v ↦ x₀ v + α) t =
        fun v ↦ standardRun M hM coins x₀ t v + α from funext ih, standardStep_add_const]

/-- `standardStep` is monotone in the load vector (Observation,
`Camera-Ready-arXiv-long.tex:2455-2462`, item 2). -/
theorem standardStep_mono {V : Type*} {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (coin : Sym2 V → Bool) {x y : V → ℕ}
    (hxy : ∀ v, x v ≤ y v) (u : V) :
    standardStep M hM coin x u ≤ standardStep M hM coin y u := by
  classical
  by_cases hu : u ∈ M.support
  · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM hu
    have h1 := hxy u; have h2 := hxy v
    rw [standardStep_of_adj hM coin x huv, standardStep_of_adj hM coin y huv]; split_ifs <;> omega
  · rw [standardStep_of_not_mem hM coin x hu, standardStep_of_not_mem hM coin y hu]; exact hxy u

/-- `standardRun` is monotone in the initial load vector (Observation,
`Camera-Ready-arXiv-long.tex:2455-2462`, item 2). -/
theorem standardRun_mono {V : Type*} {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool)
    {x₀ y₀ : V → ℕ} (hxy : ∀ v, x₀ v ≤ y₀ v) (t : ℕ) (u : V) :
    standardRun M hM coins x₀ t u ≤ standardRun M hM coins y₀ t u := by
  induction t generalizing u with
  | zero => simp [standardRun_zero, hxy u]
  | succ t ih => rw [standardRun_succ, standardRun_succ]; exact standardStep_mono _ _ _ ih u

/-- Truncated subtraction coupling: `X^(t) ≤ X̃^(t) + α`. -/
theorem standardRun_sub_posPart_le {V : Type*} {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool)
    (x₀ : V → ℕ) (α t : ℕ) (u : V) :
    standardRun M hM coins x₀ t u ≤ standardRun M hM coins (fun v ↦ x₀ v - α) t u + α :=
  (standardRun_mono M hM coins (fun v ↦ by omega) t u).trans_eq
    (standardRun_add_const M hM coins (fun v ↦ x₀ v - α) α t u)

/-- Complement flip symmetry for one round of `standardStep`. -/
theorem standardStep_const_sub {V : Type*} {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (coin : Sym2 V → Bool) {x : V → ℕ} {K₀ : ℕ}
    (hx : ∀ v, x v ≤ K₀) (u : V) :
    standardStep M hM coin (fun v ↦ K₀ - x v) u = K₀ - standardStep M hM coin x u := by
  classical
  by_cases hu : u ∈ M.support
  · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM hu
    have hxu := hx u; have hxv := hx v
    rw [standardStep_of_adj hM coin (fun w ↦ K₀ - x w) huv, standardStep_of_adj hM coin x huv]
    rcases lt_trichotomy (x v) (x u) with hlt | heq | hgt
    · simp only [hlt.le, show ¬ (K₀ - x v ≤ K₀ - x u) by omega, ↓reduceIte]
      cases coin s(u, v) <;> simp <;> omega
    · simp only [heq.le, show K₀ - x v ≤ K₀ - x u by omega, ↓reduceIte]
      cases coin s(u, v) <;> simp <;> omega
    · simp only [not_le.mpr hgt, show K₀ - x v ≤ K₀ - x u by omega, ↓reduceIte]
      cases coin s(u, v) <;> simp <;> omega
  · rw [standardStep_of_not_mem hM coin (fun w ↦ K₀ - x w) hu,
      standardStep_of_not_mem hM coin x hu]

/-- Complement flip symmetry across all rounds of `standardRun`. -/
theorem standardRun_const_sub {V : Type*} {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool)
    {x₀ : V → ℕ} {K₀ : ℕ} (hx₀ : ∀ v, x₀ v ≤ K₀) (t : ℕ) (u : V) :
    standardRun M hM coins (fun v ↦ K₀ - x₀ v) t u = K₀ - standardRun M hM coins x₀ t u := by
  induction t generalizing u with
  | zero => simp [standardRun_zero]
  | succ t ih =>
    rw [standardRun_succ, standardRun_succ]
    rw [show standardRun M hM coins (fun v ↦ K₀ - x₀ v) t =
        fun v ↦ K₀ - standardRun M hM coins x₀ t v from funext ih,
      standardStep_const_sub _ (hM (t + 1)) _ (fun v ↦ standardRun_le_const M hM coins hx₀ t v)]

/-- Discrepancy is invariant under complementation `v ↦ K₀ - x₀ v` when `∀ v, x₀ v ≤ K₀`. -/
theorem natDiscr_const_sub_eq {V : Type*} [Fintype V] {x₀ : V → ℕ} {K₀ : ℕ}
    (hx₀ : ∀ v, x₀ v ≤ K₀) : natDiscr (fun v ↦ K₀ - x₀ v) = natDiscr x₀ := by
  by_cases hne : Nonempty V
  · rw [natDiscr_def, natDiscr_def, discr_eq_sup'_sub_inf', discr_eq_sup'_sub_inf']
    rw [show (fun v ↦ ((K₀ - x₀ v : ℕ) : ℝ)) = fun v ↦ (K₀ : ℝ) - (x₀ v : ℝ) from
      funext fun v ↦ Nat.cast_sub (hx₀ v)]
    have hsup : univ.sup' univ_nonempty (fun v ↦ (K₀ : ℝ) - (x₀ v : ℝ)) =
        (K₀ : ℝ) - univ.inf' univ_nonempty (fun v ↦ (x₀ v : ℝ)) := by
      refine le_antisymm (sup'_le _ _ fun v _ ↦ by
        linarith [inf'_le (fun w ↦ (x₀ w : ℝ)) (mem_univ v)]) ?_
      obtain ⟨v, _, hv⟩ := exists_mem_eq_inf' univ_nonempty (fun w ↦ (x₀ w : ℝ))
      rw [hv]; exact le_sup' (fun w ↦ (K₀ : ℝ) - (x₀ w : ℝ)) (mem_univ v)
    have hinf : univ.inf' univ_nonempty (fun v ↦ (K₀ : ℝ) - (x₀ v : ℝ)) =
        (K₀ : ℝ) - univ.sup' univ_nonempty (fun v ↦ (x₀ v : ℝ)) := by
      refine le_antisymm ?_ (le_inf' _ _ fun v _ ↦ by
        linarith [le_sup' (fun w ↦ (x₀ w : ℝ)) (mem_univ v)])
      obtain ⟨v, _, hv⟩ := exists_mem_eq_sup' univ_nonempty (fun w ↦ (x₀ w : ℝ))
      rw [hv]; exact inf'_le (fun w ↦ (K₀ : ℝ) - (x₀ w : ℝ)) (mem_univ v)
    rw [hsup, hinf]; ring
  · simp [natDiscr_def, discr_def, hne]

/-- Average load of the complemented vector `v ↦ K₀ - x₀ v` equals `K₀ - avgLoad x₀`. -/
theorem avgLoad_const_sub_eq {V : Type*} [Fintype V] [Nonempty V] {x₀ : V → ℕ} {K₀ : ℕ}
    (hx₀ : ∀ v, x₀ v ≤ K₀) : avgLoad (fun v ↦ K₀ - x₀ v) = (K₀ : ℝ) - avgLoad x₀ := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avgLoad_def, avgLoad_def]
  simp_rw [show (fun v ↦ ((K₀ - x₀ v : ℕ) : ℝ)) = fun v ↦ (K₀ : ℝ) - (x₀ v : ℝ) from
    funext fun v ↦ Nat.cast_sub (hx₀ v)]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp [hn]

/-- Excess tokens above average load are invariant under complementation `v ↦ K₀ - x₀ v`. -/
theorem excessTokens_const_sub_eq {V : Type*} [Fintype V] [Nonempty V] {x₀ : V → ℕ} {K₀ : ℕ}
    (hx₀ : ∀ v, x₀ v ≤ K₀) :
    ∑ w : V, max (((fun v ↦ K₀ - x₀ v) w : ℝ) - avgLoad (fun v ↦ K₀ - x₀ v)) 0 =
      ∑ w : V, max ((x₀ w : ℝ) - avgLoad x₀) 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiff_zero : ∑ w : V, ((x₀ w : ℝ) - avgLoad x₀) = 0 := by
    simp only [avgLoad_def, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp [hn]; ring
  have hpt : ∀ w : V, max (((K₀ - x₀ w : ℕ) : ℝ) - avgLoad (fun v ↦ K₀ - x₀ v)) 0 -
      max ((x₀ w : ℝ) - avgLoad x₀) 0 = -((x₀ w : ℝ) - avgLoad x₀) := fun w ↦ by
    rw [avgLoad_const_sub_eq hx₀, Nat.cast_sub (hx₀ w),
      show (K₀ : ℝ) - (x₀ w : ℝ) - ((K₀ : ℝ) - avgLoad x₀) = -((x₀ w : ℝ) - avgLoad x₀) by ring]
    by_cases h : (x₀ w : ℝ) - avgLoad x₀ ≤ 0
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left (not_le.mp h).le, max_eq_right (by linarith)]; ring
  have hsum :
      (∑ w : V, max (((fun v ↦ K₀ - x₀ v) w : ℝ) - avgLoad (fun v ↦ K₀ - x₀ v)) 0) -
        ∑ w : V, max ((x₀ w : ℝ) - avgLoad x₀) 0 = ∑ w : V, -((x₀ w : ℝ) - avgLoad x₀) := by
    rw [← sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ ↦ hpt w
  rw [sum_neg_distrib, hdiff_zero, neg_zero] at hsum; linarith

private lemma ceil_const_sub_eq_sub_floor (K₀ : ℕ) (r : ℝ) :
    (⌈(K₀ : ℝ) - r⌉ : ℝ) = (K₀ : ℝ) - (⌊r⌋ : ℝ) := by
  rw [show (K₀ : ℝ) - r = ((K₀ : ℤ) : ℝ) + (-r) by simp [sub_eq_add_neg],
    Int.ceil_intCast_add, Int.ceil_neg]; push_cast; ring

private lemma floor_const_sub_eq_sub_ceil (K₀ : ℕ) (r : ℝ) :
    (⌊(K₀ : ℝ) - r⌋ : ℝ) = (K₀ : ℝ) - (⌈r⌉ : ℝ) := by
  rw [show (K₀ : ℝ) - r = ((K₀ : ℤ) : ℝ) + (-r) by simp [sub_eq_add_neg],
    Int.floor_intCast_add, Int.floor_neg]; push_cast; ring

private lemma run_const_sub_cast {V : Type*} {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool)
    {x₀ : V → ℕ} {K₀ : ℕ} (hx₀ : ∀ v, x₀ v ≤ K₀) (t : ℕ) (u : V) :
    (standardRun M hM coins (fun v ↦ K₀ - x₀ v) t u : ℝ) =
      (K₀ : ℝ) - (standardRun M hM coins x₀ t u : ℝ) := by
  rw [standardRun_const_sub M hM coins hx₀ t u,
    Nat.cast_sub (standardRun_le_const M hM coins hx₀ t u)]

private lemma standardRun_const_sub_le_iff {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → Bool) (x₀ : V → ℕ) (t : ℕ) (c : ℝ) (u : V) :
    (standardRun M hM coins (fun v ↦ univ.sup' univ_nonempty x₀ - x₀ v) t u : ℝ) ≤
        (⌈avgLoad (fun v ↦ univ.sup' univ_nonempty x₀ - x₀ v)⌉ : ℝ) + c ↔
      (⌊avgLoad x₀⌋ : ℝ) - c ≤ (standardRun M hM coins x₀ t u : ℝ) := by
  have hx : ∀ v, x₀ v ≤ univ.sup' univ_nonempty x₀ := fun v ↦ le_sup' x₀ (mem_univ v)
  have havg := avgLoad_const_sub_eq hx
  rw [run_const_sub_cast M hM coins hx t u, havg, ceil_const_sub_eq_sub_floor]
  constructor <;> intro h <;> linarith

/-- Upper/lower tail symmetry. -/
theorem lowerTail_le_upperTail_of_fixedMatchings {V Ω : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (sCoins : ℕ → Sym2 V → Ω → Bool)
    (P : Measure Ω) [IsFiniteMeasure P] {K : ℝ} {y : V → ℕ} (hy : natDiscr y ≤ K)
    (α : ℤ) (t : ℕ) :
    P.real {ω | ∃ u : V, (standardRun M hM (fun s e ↦ sCoins s e ω) y t u : ℝ) ≤
      (⌊avgLoad y⌋ : ℝ) - (α : ℝ)} ≤
    sSup ((fun z : V → ℕ ↦
      P.real {ω | ∃ u : V, (⌊avgLoad z⌋ : ℝ) + (α : ℝ) ≤
        (standardRun M hM (fun s e ↦ sCoins s e ω) z t u : ℝ)}) ''
      {z : V → ℕ | natDiscr z ≤ K}) := by
  let K₀ : ℕ := univ.sup' univ_nonempty y
  let z : V → ℕ := fun u ↦ K₀ - y u
  have hy_le : ∀ u, y u ≤ K₀ := fun u ↦ le_sup' y (mem_univ u)
  have hz_discr : natDiscr z ≤ K := by rwa [natDiscr_const_sub_eq hy_le]
  have hsub : {ω | ∃ u : V, (standardRun M hM (fun s e ↦ sCoins s e ω) y t u : ℝ) ≤
      (⌊avgLoad y⌋ : ℝ) - (α : ℝ)} ⊆
      {ω | ∃ u : V, (⌊avgLoad z⌋ : ℝ) + (α : ℝ) ≤
      (standardRun M hM (fun s e ↦ sCoins s e ω) z t u : ℝ)} := by
    rintro ω ⟨u, hu⟩
    have hfl : (⌊avgLoad y⌋ : ℝ) ≤ (⌈avgLoad y⌉ : ℝ) := Int.cast_le.mpr (Int.floor_le_ceil _)
    have hflz : (⌊avgLoad z⌋ : ℝ) = (K₀ : ℝ) - (⌈avgLoad y⌉ : ℝ) := by
      rw [avgLoad_const_sub_eq hy_le, floor_const_sub_eq_sub_ceil]
    have hz_eq := run_const_sub_cast M hM (fun s e ↦ sCoins s e ω) hy_le t u
    exact ⟨u, by change (standardRun _ _ _ z t u : ℝ) = _ at hz_eq; linarith⟩
  have hbdd : BddAbove ((fun z : V → ℕ ↦
      P.real {ω | ∃ u : V, (⌊avgLoad z⌋ : ℝ) + (α : ℝ) ≤
        (standardRun M hM (fun s e ↦ sCoins s e ω) z t u : ℝ)}) ''
      {z : V → ℕ | natDiscr z ≤ K}) :=
    ⟨P.real Set.univ, fun _ ⟨_, _, h⟩ ↦ h ▸ measureReal_mono (Set.subset_univ _)⟩
  exact (measureReal_mono hsub).trans (le_csSup hbdd ⟨z, hz_discr, rfl⟩)

/-- Direct flip-coupling lower-tail bound (strict version) on `z₀ = K₀ - x₀`. -/
theorem lower_tail_bound_via_flip {V Ω : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (sCoins : ℕ → Sym2 V → Ω → Bool)
    (P : Measure Ω) (x₀ : V → ℕ) (t : ℕ) (c : ℝ) :
    let z₀ : V → ℕ := fun u ↦ univ.sup' univ_nonempty x₀ - x₀ u
    P.real {ω | ∃ u : V,
      (standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e ↦ sCoins s e ω) x₀ t u : ℝ) <
        (⌊avgLoad x₀⌋ : ℝ) - c} ≤
    P.real {ω | ∃ u : V,
      (⌈avgLoad z₀⌉ : ℝ) + c <
        (standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e ↦ sCoins s e ω) z₀ t u : ℝ)} := by
  intro z₀
  rw [show {ω | ∃ u : V,
      (standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e ↦ sCoins s e ω) x₀ t u : ℝ) <
        (⌊avgLoad x₀⌋ : ℝ) - c} =
      {ω | ∃ u : V, (⌈avgLoad z₀⌉ : ℝ) + c <
        (standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω)
          (fun s e ↦ sCoins s e ω) z₀ t u : ℝ)} from by
    ext ω; simp only [Set.mem_ofPred_eq, ← not_le]
    exact exists_congr fun u ↦ (not_congr (standardRun_const_sub_le_iff _ _ _ x₀ t c u)).symm]

/-- Universal lower-bound version of `lower_tail_bound_via_flip` on `z₀ = K₀ - x₀`. -/
theorem lower_tail_forall_ge_via_flip {V Ω : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (sCoins : ℕ → Sym2 V → Ω → Bool)
    (P : Measure Ω) (x₀ : V → ℕ) (t : ℕ) (c : ℝ) :
    let z₀ : V → ℕ := fun u ↦ univ.sup' univ_nonempty x₀ - x₀ u
    P.real {ω | ∀ u : V,
      (standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e ↦ sCoins s e ω) z₀ t u : ℝ) ≤
        (⌈avgLoad z₀⌉ : ℝ) + c} ≤
    P.real {ω | ∀ u : V,
      (⌊avgLoad x₀⌋ : ℝ) - c ≤
        (standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e ↦ sCoins s e ω) x₀ t u : ℝ)} := by
  intro z₀
  rw [show {ω | ∀ u : V,
      (standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e ↦ sCoins s e ω) z₀ t u : ℝ) ≤
        (⌈avgLoad z₀⌉ : ℝ) + c} =
      {ω | ∀ u : V, (⌊avgLoad x₀⌋ : ℝ) - c ≤
        (standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω)
          (fun s e ↦ sCoins s e ω) x₀ t u : ℝ)} from by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact forall_congr' fun u ↦ standardRun_const_sub_le_iff _ _ _ x₀ t c u]

end DiscreteProcessCoupling

section MatrixAndL2Tools

private lemma sum_sub_inv_sq_eq_sum_sq_sub_inv {V : Type*} [Fintype V] [Nonempty V]
    {f : V → ℝ} (hf : ∑ v : V, f v = 1) :
    ∑ v : V, (f v - (Fintype.card V : ℝ)⁻¹) ^ 2 =
      ∑ v : V, f v ^ 2 - (Fintype.card V : ℝ)⁻¹ := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [show ∀ v, (f v - (Fintype.card V : ℝ)⁻¹) ^ 2 =
      f v ^ 2 - 2 * (Fintype.card V : ℝ)⁻¹ * f v + (Fintype.card V : ℝ)⁻¹ ^ 2 from fun _ ↦ by
    ring, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, sum_const, card_univ, nsmul_eq_mul]
  field_simp [hn]; ring

/-- Row $\ell_2$-distance expansion for any row with sum `1`. -/
theorem rowDistSqUniform_eq_rowNormSq_sub_inv_of_sum_row {V : Type*} [Fintype V] [Nonempty V]
    {A : Matrix V V ℝ} {u : V} (hrow : ∑ v : V, A u v = 1) :
    rowDistSqUniform A u = rowNormSq A u - (Fintype.card V : ℝ)⁻¹ := by
  rw [rowDistSqUniform_apply, rowNormSq_apply]
  exact sum_sub_inv_sq_eq_sum_sq_sub_inv hrow

/-- Row $\ell_2$-distance expansion for doubly stochastic
matrices. -/
theorem rowDistSqUniform_eq_rowNormSq_sub_inv {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A ∈ doublyStochastic ℝ V) (u : V) :
    rowDistSqUniform A u = rowNormSq A u - (Fintype.card V : ℝ)⁻¹ :=
  rowDistSqUniform_eq_rowNormSq_sub_inv_of_sum_row (sum_row_of_mem_doublyStochastic hA u)

/-- Second-norm identity for doubly stochastic matrices
applied to a vector `a` with `∑ k, a k = 1`. -/
theorem sum_vecMul_sq_eq_sub_inv {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A ∈ doublyStochastic ℝ V) {a : V → ℝ} (ha : ∑ k : V, a k = 1) :
    ∑ w : V, (∑ k : V, a k * A w k) ^ 2 =
      ∑ w : V, (∑ k : V, a k * A w k - (Fintype.card V : ℝ)⁻¹) ^ 2 +
        (Fintype.card V : ℝ)⁻¹ := by
  have hsum : ∑ w : V, ∑ k : V, a k * A w k = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, fun k ↦ sum_col_of_mem_doublyStochastic hA k, mul_one, ha]
  rw [sum_sub_inv_sq_eq_sum_sq_sub_inv hsum]; ring

/-- Doubly stochastic matrices are $\ell_2$-nonexpansive on vectors via `x ᵥ* B`. -/
theorem sum_vecMul_sq_le_of_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B ∈ doublyStochastic ℝ V) (x : V → ℝ) :
    ∑ w : V, (x ᵥ* B) w ^ 2 ≤ ∑ v : V, x v ^ 2 := by
  have hpt : ∀ w : V, (x ᵥ* B) w ^ 2 ≤ ∑ v : V, x v ^ 2 * B v w := fun w ↦ by
    have hnonneg : 0 ≤ ∑ u : V, ∑ v : V, B u w * B v w * (x u - x v) ^ 2 :=
      sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ mul_nonneg (mul_nonneg
        (nonneg_of_mem_doublyStochastic hB) (nonneg_of_mem_doublyStochastic hB)) (sq_nonneg _)
    have hexp : ∑ u : V, ∑ v : V, B u w * B v w * (x u - x v) ^ 2 =
        2 * (∑ v : V, x v ^ 2 * B v w) - 2 * (x ᵥ* B) w ^ 2 := by
      simp_rw [show ∀ u v, B u w * B v w * (x u - x v) ^ 2 =
          (x u ^ 2 * B u w) * B v w - 2 * ((x u * B u w) * (x v * B v w)) +
            B u w * (x v ^ 2 * B v w) from fun _ _ ↦ by ring,
        sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
        sum_col_of_mem_doublyStochastic hB w]
      simp only [Matrix.vecMul, dotProduct]; ring
    linarith
  calc
    ∑ w : V, (x ᵥ* B) w ^ 2 ≤ ∑ w : V, ∑ v : V, x v ^ 2 * B v w := sum_le_sum fun w _ ↦ hpt w
    _ = ∑ v : V, ∑ w : V, x v ^ 2 * B v w := Finset.sum_comm
    _ = ∑ v : V, x v ^ 2 := Finset.sum_congr rfl fun v _ ↦ by
      rw [← mul_sum, sum_row_of_mem_doublyStochastic hB v, mul_one]

/-- Exact $\ell_2$-drop identity for one step of `balancingMatrix M`. -/
theorem sum_sq_sub_sum_vecMul_balancingMatrix_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : Subgraph G} [DecidableRel M.Adj] (hM : M.IsMatching)
    (x : V → ℝ) :
    ∑ v : V, x v ^ 2 - ∑ w : V, (x ᵥ* balancingMatrix M) w ^ 2 =
      (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, if M.Adj u v then (x u - x v) ^ 2 else 0 := by
  classical
  let partner : V → V := fun u ↦
    if hu : u ∈ M.support then (matching_partner_exists_unique hM hu).choose else u
  have hpartner_adj : ∀ {u}, u ∈ M.support → M.Adj u (partner u) := fun hu ↦ by
    simp only [partner, hu, ↓reduceDIte]
    exact (matching_partner_exists_unique hM hu).choose_spec.1
  have hpartner_eq_of : ∀ {u y : V}, (hu : u ∈ M.support) → M.Adj u y → y = partner u :=
    fun {u y} hu huy ↦
      ((matching_partner_exists_unique hM hu).choose_spec.2 y huy).trans
        (show partner u = _ by simp [partner, hu]).symm
  have hpartner_invol : ∀ u, partner (partner u) = u := fun u ↦ by
    by_cases hu : u ∈ M.support
    · exact (hpartner_eq_of ((Subgraph.mem_support M).mpr ⟨u, (hpartner_adj hu).symm⟩)
        (hpartner_adj hu).symm).symm
    · simp [partner, hu]
  have hpartner_bij : ∑ u : V, x (partner u) ^ 2 = ∑ u : V, x u ^ 2 :=
    Fintype.sum_bijective partner
      ⟨fun _ _ h ↦ by simpa [hpartner_invol] using congrArg partner h,
       fun b ↦ ⟨partner b, hpartner_invol b⟩⟩ _ _ (fun _ ↦ rfl)
  have hvecMul : ∀ w : V, (x ᵥ* balancingMatrix M) w = (x w + x (partner w)) / 2 := fun w ↦ by
    by_cases hw : w ∈ M.support
    · have hwv := hpartner_adj hw
      have hsum : ∑ u : V, x u * balancingMatrix M u w =
          x w * balancingMatrix M w w + x (partner w) * balancingMatrix M (partner w) w := by
        rw [← Finset.add_sum_erase _ _ (mem_univ w),
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨(M.adj_sub hwv).ne.symm, mem_univ _⟩),
          Finset.sum_eq_zero fun y hy ↦ by
            have hnot : ¬ M.Adj y w := fun h ↦ (mem_erase.mp hy).1 (hpartner_eq_of hw h.symm)
            rw [balancingMatrix_of_ne_of_not_adj (mem_erase.mp (mem_erase.mp hy).2).1 hnot,
              mul_zero],
          add_zero]
      simp only [Matrix.vecMul, dotProduct]
      rw [hsum, balancingMatrix_self_of_mem hw, balancingMatrix_of_adj hwv.symm]; ring
    · have hsum : ∑ u : V, x u * balancingMatrix M u w = x w * balancingMatrix M w w :=
        Finset.sum_eq_single w (fun y _ hyw ↦ by
          have hnot : ¬ M.Adj y w := fun h ↦ hw ((Subgraph.mem_support M).mpr ⟨y, h.symm⟩)
          rw [balancingMatrix_of_ne_of_not_adj hyw hnot, mul_zero]) (by simp)
      simp only [Matrix.vecMul, dotProduct, show partner w = w by simp [partner, hw]]
      rw [hsum, balancingMatrix_self_of_not_mem hw]; ring
  have hinner : ∀ u : V, (∑ v : V, if M.Adj u v then (x u - x v) ^ 2 else 0) =
      (x u - x (partner u)) ^ 2 := fun u ↦ by
    by_cases hu : u ∈ M.support
    · rw [Finset.sum_eq_single (partner u) (fun y _ hyp ↦ by
        simp [show ¬ M.Adj u y from fun h ↦ hyp (hpartner_eq_of hu h)]) (by simp)]
      simp [hpartner_adj hu]
    · simp only [show partner u = u by simp [partner, hu], sub_self, sq, zero_mul]
      exact Finset.sum_eq_zero fun y _ ↦ by
        simp [show ¬ M.Adj u y from fun h ↦ hu ((Subgraph.mem_support M).mpr ⟨y, h⟩)]
  have hcomb : ∑ v : V, x v ^ 2 - ∑ w : V, (x ᵥ* balancingMatrix M) w ^ 2 =
      (1 / 4 : ℝ) * ∑ u : V, (x u - x (partner u)) ^ 2 := by
    rw [show ∑ v : V, x v ^ 2 =
        (1 / 2 : ℝ) * (∑ u : V, x u ^ 2 + ∑ u : V, x (partner u) ^ 2) by rw [hpartner_bij]; ring]
    simp_rw [hvecMul, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomb]
  exact congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun u _ ↦ (hinner u).symm)

/-- Right-multiplying a matrix by a doubly stochastic matrix never increases
`rowDistSqUniform`. -/
theorem rowDistSqUniform_mul_doublyStochastic_le {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hB : B ∈ doublyStochastic ℝ V) (w : V) :
    rowDistSqUniform (A * B) w ≤ rowDistSqUniform A w := by
  let x : V → ℝ := fun v ↦ A w v - (Fintype.card V : ℝ)⁻¹
  have hvec : ∀ u : V, (x ᵥ* B) u = (A * B) w u - (Fintype.card V : ℝ)⁻¹ := fun u ↦ by
    simp only [Matrix.vecMul, dotProduct, x, sub_mul, sum_sub_distrib, ← mul_sum,
      sum_col_of_mem_doublyStochastic hB u, mul_one, Matrix.mul_apply]
  rw [rowDistSqUniform_apply, rowDistSqUniform_apply,
    Finset.sum_congr rfl fun u _ ↦ by rw [← hvec u]]
  exact sum_vecMul_sq_le_of_mem_doublyStochastic hB x

/-- Monotonicity of `rowDistSqUniform` along matching matrix products. -/
theorem rowDistSqUniform_matrixProd_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching) (w : V) :
    Antitone (fun t ↦ rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s)) 1 t) w) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [matrixProd_succ_right _ (by omega : 1 ≤ t + 1)]
    exact rowDistSqUniform_mul_doublyStochastic_le
      (balancingMatrix_mem_doublyStochastic (hM (t + 1))) w

/-- Right-multiplying a vector by a doubly stochastic matrix does not increase discrepancy. -/
theorem discr_vecMul_le_of_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B ∈ doublyStochastic ℝ V) (x : V → ℝ) :
    discr (x ᵥ* B) ≤ discr x := by
  by_cases hne : Nonempty V
  · rw [discr_eq_sup'_sub_inf', discr_eq_sup'_sub_inf']
    have hinf : univ.inf' univ_nonempty x ≤ univ.inf' univ_nonempty (x ᵥ* B) :=
      le_inf' _ _ fun w _ ↦ calc
        univ.inf' univ_nonempty x = ∑ v : V, univ.inf' univ_nonempty x * B v w := by
          rw [← mul_sum, sum_col_of_mem_doublyStochastic hB w, mul_one]
        _ ≤ (x ᵥ* B) w := sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right
          (inf'_le x (mem_univ v)) (nonneg_of_mem_doublyStochastic hB)
    have hsup : univ.sup' univ_nonempty (x ᵥ* B) ≤ univ.sup' univ_nonempty x :=
      sup'_le _ _ fun w _ ↦ calc
        (x ᵥ* B) w ≤ ∑ v : V, univ.sup' univ_nonempty x * B v w := sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_right (le_sup' x (mem_univ v)) (nonneg_of_mem_doublyStochastic hB)
        _ = univ.sup' univ_nonempty x := by
          rw [← mul_sum, sum_col_of_mem_doublyStochastic hB w, mul_one]
    linarith
  · simp [discr_def, hne]

/-- Continuous-process discrepancy along matching matrix products is antitone in `t`. -/
theorem discr_vecMul_matrixProd_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching) (x : V → ℝ) :
    Antitone (fun t ↦ discr (x ᵥ* matrixProd (fun s ↦ balancingMatrix (M s)) 1 t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [matrixProd_succ_right _ (by omega : 1 ≤ t + 1), ← Matrix.vecMul_vecMul]
    exact discr_vecMul_le_of_mem_doublyStochastic
      (balancingMatrix_mem_doublyStochastic (hM (t + 1))) _

/-- Criterion for `(K, ε)`-smoothing from row $\ell_2$-distance
to the uniform distribution. -/
theorem isSmoothingSeq_of_rowDistSqUniform_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    {t : ℕ} (ht : 1 ≤ t) {K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε)
    (hdist : ∀ u : V, rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s)) 1 t) u ≤
      (ε / (2 * K * (Fintype.card V : ℝ))) ^ 2) :
    IsSmoothingSeq M t K ε := by
  rw [isSmoothingSeq_iff]; refine ⟨ht, fun x₀ hx₀ ↦ ?_⟩
  by_cases hne : Nonempty V
  · let A := matrixProd (fun s ↦ balancingMatrix (M s)) 1 t
    have hA : A ∈ doublyStochastic ℝ V :=
      matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM s)) 1 t
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    let δ : ℝ := ε / (2 * K * (Fintype.card V : ℝ))
    have hδ : 0 ≤ δ := div_nonneg hε (by positivity)
    have hentry : ∀ u v : V, |A u v - (Fintype.card V : ℝ)⁻¹| ≤ δ := fun u v ↦ by
      have hd := hdist u; rw [rowDistSqUniform_apply] at hd
      have hsq : (A u v - (Fintype.card V : ℝ)⁻¹) ^ 2 ≤ δ ^ 2 :=
        (Finset.single_le_sum (fun w _ ↦ sq_nonneg (A u w - (Fintype.card V : ℝ)⁻¹))
          (mem_univ v)).trans hd
      simpa only [abs_of_nonneg hδ] using sq_le_sq.mp hsq
    let μ : ℝ := (∑ u : V, x₀ u) / (Fintype.card V : ℝ)
    have hx₀_diff : ∀ u : V, |x₀ u - μ| ≤ K := fun u ↦ by
      have havg_eq : x₀ u - μ = (∑ v : V, (x₀ u - x₀ v)) / (Fintype.card V : ℝ) := by
        simp only [μ, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp [hn_ne]
      rw [havg_eq, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ ↦
        (abs_sub_le_discr x₀ u v).trans hx₀).trans_eq (by simp [nsmul_eq_mul, mul_comm]))
    have hdev : ∀ v : V, |(x₀ ᵥ* A) v - μ| ≤ ε / 2 := fun v ↦ by
      have hrew : (x₀ ᵥ* A) v - μ = ∑ u : V, (x₀ u - μ) * (A u v - (Fintype.card V : ℝ)⁻¹) := by
        have h1 : ∑ u : V, (x₀ u - μ) * (A u v - (Fintype.card V : ℝ)⁻¹) =
            (∑ u : V, x₀ u * A u v) - μ * (∑ u : V, A u v) -
              ((∑ u : V, x₀ u) - (Fintype.card V : ℝ) * μ) * (Fintype.card V : ℝ)⁻¹ := by
          simp_rw [sub_mul, mul_sub]
          simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
          rw [← sum_mul]; ring
        have hsz : (∑ u : V, x₀ u) - (Fintype.card V : ℝ) * μ = 0 := by
          simp only [μ]; field_simp [hn_ne]; ring
        rw [h1, sum_col_of_mem_doublyStochastic hA v, hsz, zero_mul, sub_zero, mul_one]; rfl
      rw [hrew]
      calc
        |∑ u : V, (x₀ u - μ) * (A u v - (Fintype.card V : ℝ)⁻¹)|
            ≤ ∑ u : V, |x₀ u - μ| * |A u v - (Fintype.card V : ℝ)⁻¹| :=
          (abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun u _ ↦ abs_mul _ _)
        _ ≤ ∑ _ : V, K * δ :=
          sum_le_sum fun u _ ↦ mul_le_mul (hx₀_diff u) (hentry u v) (abs_nonneg _) hK.le
        _ = ε / 2 := by simp [nsmul_eq_mul, δ]; field_simp [hn_ne, hK.ne']
    rw [discr_eq_sup'_sub_inf']
    obtain ⟨v₁, _, hv₁⟩ := exists_mem_eq_sup' univ_nonempty (x₀ ᵥ* A)
    obtain ⟨v₂, _, hv₂⟩ := exists_mem_eq_inf' univ_nonempty (x₀ ᵥ* A)
    rw [hv₁, hv₂]; linarith [(abs_le.mp (hdev v₁)).2, (abs_le.mp (hdev v₂)).1]
  · simp [discr_def, hne, hε]

/-- Monotonicity of `IsSmoothingSeq` in `K` (antitone) and `ε` (monotone). -/
theorem IsSmoothingSeq.mono {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : ℕ → Subgraph G} {t : ℕ} {K K' ε ε' : ℝ}
    (h : IsSmoothingSeq M t K ε) (hK : K' ≤ K) (hε : ε ≤ ε') : IsSmoothingSeq M t K' ε' := by
  rw [isSmoothingSeq_iff] at h ⊢
  exact ⟨h.1, fun x₀ hx₀ ↦ (h.2 x₀ (hx₀.trans hK)).trans hε⟩

private lemma discr_smul {V : Type*} [Fintype V] {c : ℝ} (hc : 0 ≤ c) (x : V → ℝ) :
    discr (fun v ↦ c * x v) = c * discr x := by
  by_cases hne : Nonempty V
  · rw [discr_eq_sup'_sub_inf', discr_eq_sup'_sub_inf']
    have hsup : univ.sup' univ_nonempty (fun v ↦ c * x v) = c * univ.sup' univ_nonempty x := by
      refine le_antisymm (sup'_le _ _ fun v _ ↦
        mul_le_mul_of_nonneg_left (le_sup' x (mem_univ v)) hc) ?_
      obtain ⟨v, _, hv⟩ := exists_mem_eq_sup' univ_nonempty x
      rw [hv]; exact le_sup' (fun w ↦ c * x w) (mem_univ v)
    have hinf : univ.inf' univ_nonempty (fun v ↦ c * x v) = c * univ.inf' univ_nonempty x := by
      refine le_antisymm ?_ (le_inf' _ _ fun v _ ↦
        mul_le_mul_of_nonneg_left (inf'_le x (mem_univ v)) hc)
      obtain ⟨v, _, hv⟩ := exists_mem_eq_inf' univ_nonempty x
      rw [hv]; exact inf'_le (fun w ↦ c * x w) (mem_univ v)
    rw [hsup, hinf]; ring
  · simp [discr_def, hne]

/-- Positive homogeneity of `IsSmoothingSeq` (`K` and `ε` scale together by `c > 0`). -/
theorem IsSmoothingSeq.smul {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : ℕ → Subgraph G} {t : ℕ} {K ε c : ℝ}
    (h : IsSmoothingSeq M t K ε) (hc : 0 < c) : IsSmoothingSeq M t (c * K) (c * ε) := by
  rw [isSmoothingSeq_iff] at h ⊢
  refine ⟨h.1, fun x₀ hx₀ ↦ ?_⟩
  have hinv : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hsm := h.2 (fun v ↦ c⁻¹ * x₀ v)
    (by rw [discr_smul hinv]; exact (inv_mul_le_iff₀ hc).mpr hx₀)
  have hvec : (fun v ↦ c⁻¹ * x₀ v) ᵥ* matrixProd (fun s ↦ balancingMatrix (M s)) 1 t =
      fun w ↦ c⁻¹ * (x₀ ᵥ* matrixProd (fun s ↦ balancingMatrix (M s)) 1 t) w := by
    ext w; simp [Matrix.vecMul, dotProduct, mul_assoc, ← mul_sum]
  rw [hvec, discr_smul hinv] at hsm; exact (inv_mul_le_iff₀ hc).mp hsm

/-- Shifting the round index in `matrixProd`. -/
theorem matrixProd_shift {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ → Matrix V V ℝ) (d a b : ℕ) :
    matrixProd (fun s ↦ A (d + s)) a b = matrixProd A (d + a) (d + b) := by
  by_cases hab : a ≤ b
  · have hlen : d + b - (d + a) + 1 = b - a + 1 := by omega
    simp only [matrixProd_def, hab, show d + a ≤ d + b by omega, ↓reduceIte, hlen]
    induction (b - a + 1) with
    | zero => simp
    | succ k ih => simp only [matrixProdFrom_succ]; rw [ih]; congr 2; omega
  · simp [matrixProd_def, hab, show ¬ d + a ≤ d + b by omega]

/-- Composition of two smoothing blocks `(K, ε₁)` and `(ε₁, ε₂)` into `(K, ε₂)`-smoothing. -/
theorem IsSmoothingSeq.comp {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : ℕ → Subgraph G} {t₁ t₂ : ℕ} {K ε₁ ε₂ : ℝ}
    (h₁ : IsSmoothingSeq M t₁ K ε₁)
    (h₂ : IsSmoothingSeq (fun s ↦ M (t₁ + s)) t₂ ε₁ ε₂) : IsSmoothingSeq M (t₁ + t₂) K ε₂ := by
  rw [isSmoothingSeq_iff] at h₁ h₂ ⊢
  refine ⟨Nat.le_trans h₁.1 (Nat.le_add_right t₁ t₂), fun x₀ hx₀ ↦ ?_⟩
  have hfin := h₂.2 _ (h₁.2 x₀ hx₀)
  rw [matrixProd_shift (fun s ↦ balancingMatrix (M s)) t₁ 1 t₂, Matrix.vecMul_vecMul,
    matrixProd_mul_matrixProd _ (by omega : 1 ≤ t₁ + 1) (Nat.le_add_right t₁ t₂)] at hfin
  exact hfin

end MatrixAndL2Tools

end Papers.arxiv_2510_15473
