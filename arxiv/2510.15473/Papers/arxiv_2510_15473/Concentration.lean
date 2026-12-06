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

public import Papers.arxiv_2510_15473.ErrorMartingale
public import Papers.arxiv_2510_15473.HeightProcess
public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.ProcessCoupling
public import Papers.arxiv_2510_15473.ProcessProperties
public import Papers.arxiv_2510_15473.ProcessShift

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concentration Inequalities for Convex Combinations of Loads

Formalizes Sections 4.2–4.3 (second part) of `arXiv:2510.15473v1`:
1. Generalized $L^2$ potential monotonicity (`theorem32_new_one`, `theorem32_new_two`).
2. Repaired Hoeffding concentration bound for convex combinations of loads
   (`chernoffBound_standard`, `chernoffBound_hs`, Lemma 6 with repaired `κ ≤ δ`).
3. Discrepancy bound after a `(K, 1)`-smoothing sequence (`disc32_standard`, `disc32_hs`).

All proofs use standard Lean axioms only.

## Formalization Notes

* Lemma 6 (`Camera-Ready-arXiv-long.tex:1098-1108`) omits `κ ≤ δ`; we require
  `κ ≤ δ` in `chernoffBound_standard` and `chernoffBound_hs` (see `Errata.lean` for the `Fin 3`
  counterexample without `κ ≤ δ`).
* Corollary 1 (`Camera-Ready-arXiv-long.tex:1111-1118`) is proved using
  `δ = Real.sqrt (12 * Real.log n) + 1 / 2` (matching the `+ 1` term in `\sqrt{48 \log n} + 1`),
  which holds for all `n ≥ 1`.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section PotentialBounds

private lemma sum_adj_pair_sq_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M' : Subgraph G) [DecidableRel M'.Adj] (f : V → ℝ) :
    (∑ u : V, ∑ v : V, if M'.Adj u v then (f u - f v) ^ 2 else 0) =
      2 * ∑ e ∈ subgraphEdgeFinset M', (f e.out.1 - f e.out.2) ^ 2 := by
  classical
  let pair : Sym2 V → Finset (V × V) := fun e ↦ {(e.out.1, e.out.2), (e.out.2, e.out.1)}
  have hpair_disj : ((subgraphEdgeFinset M' : Finset (Sym2 V)) : Set (Sym2 V)).PairwiseDisjoint
      pair := fun e₁ he₁ e₂ he₂ hne ↦ by
    change Disjoint (pair e₁) (pair e₂)
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hab1 hab2
    have hs1 : s(a, b) = e₁ := by
      simp only [pair, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab1
      rcases hab1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Quot.out_eq e₁
      · rw [Sym2.eq_swap]; exact Quot.out_eq e₁
    have hs2 : s(a, b) = e₂ := by
      simp only [pair, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab2
      rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Quot.out_eq e₂
      · rw [Sym2.eq_swap]; exact Quot.out_eq e₂
    exact hne (hs1.symm.trans hs2)
  have hbiUnion : (subgraphEdgeFinset M').biUnion pair =
      Finset.univ.filter fun p : V × V ↦ M'.Adj p.1 p.2 := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, mem_subgraphEdgeFinset_iff_adj, Finset.mem_filter,
      Finset.mem_univ, true_and, pair, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact he
      · exact he.symm
    · intro huv
      refine ⟨s(u, v), (mem_subgraphEdgeFinset_iff_adj M' s(u, v)).mp
        ((mem_subgraphEdgeFinset M' s(u, v)).mpr (Subgraph.mem_edgeSet.mpr huv)), ?_⟩
      rcases Sym2.eq_iff.mp (Quot.out_eq s(u, v)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
  have hsum_lhs : (∑ u : V, ∑ v : V, if M'.Adj u v then (f u - f v) ^ 2 else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ M'.Adj p.1 p.2), (f p.1 - f p.2) ^ 2 := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  rw [hsum_lhs, ← hbiUnion, Finset.sum_biUnion hpair_disj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hadj : M'.Adj e.out.1 e.out.2 := (mem_subgraphEdgeFinset_iff_adj M' e).mp he
  have hne : (e.out.1, e.out.2) ≠ (e.out.2, e.out.1) := by
    intro h
    exact (M'.adj_sub hadj).ne (Prod.ext_iff.mp h).1
  dsimp only [pair]
  rw [Finset.sum_pair hne]
  ring

private lemma potential_step_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching) (a : V → ℝ)
    {t s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) :
    let P := matrixProd (fun r ↦ balancingMatrix (M r))
    let y : ℕ → V → ℝ := fun r w ↦ ∑ k : V, a k * P (r + 1) t w k
    let Ψ : ℕ → ℝ := fun r ↦ ∑ w : V, (y r w - (Fintype.card V : ℝ)⁻¹) ^ 2
    Ψ s - Ψ (s - 1) = (1 / 2 : ℝ) * ∑ e ∈ subgraphEdgeFinset (M s),
      (y s e.out.1 - y s e.out.2) ^ 2 := by
  classical
  intro P y Ψ
  let x : V → ℝ := fun w ↦ y s w - (Fintype.card V : ℝ)⁻¹
  have hx_vec : ∀ u : V, (x ᵥ* balancingMatrix (M s)) u = y (s - 1) u - (Fintype.card V : ℝ)⁻¹ :=
    fun u ↦ by
      have hB := balancingMatrix_mem_doublyStochastic (hM s)
      have hy_prev : (y s ᵥ* balancingMatrix (M s)) u = y (s - 1) u := by
        simp only [Matrix.vecMul, dotProduct, y, P]
        rw [show s - 1 + 1 = s by omega, matrixProd_succ_left _ hst]
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        have hsym := congrFun (congrFun (balancingMatrix_isSymm (M s)) u) v
        change balancingMatrix (M s) v u = balancingMatrix (M s) u v at hsym
        rw [hsym]; ring
      dsimp only [x]
      simp only [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_col_of_mem_doublyStochastic hB u, mul_one]
      change (y s ᵥ* balancingMatrix (M s)) u - (Fintype.card V : ℝ)⁻¹ = _
      rw [hy_prev]
  have hdrop := sum_sq_sub_sum_vecMul_balancingMatrix_sq (hM s) x
  have hΨ_diff : Ψ s - Ψ (s - 1) =
      ∑ v : V, x v ^ 2 - ∑ w : V, (x ᵥ* balancingMatrix (M s)) w ^ 2 := by
    simp only [Ψ, x, hx_vec]
  have hsq_diff : (∑ u : V, ∑ v : V, if (M s).Adj u v then (x u - x v) ^ 2 else 0) =
      2 * ∑ e ∈ subgraphEdgeFinset (M s), (y s e.out.1 - y s e.out.2) ^ 2 := by
    simp_rw [show ∀ u v, (x u - x v) ^ 2 = (y s u - y s v) ^ 2 from fun u v ↦ by
      simp only [x]; ring]
    exact sum_adj_pair_sq_eq (M s) (y s)
  rw [hΨ_diff, hdrop, hsq_diff]; ring

private lemma potential_mono_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching) (a : V → ℝ)
    {t : ℕ} :
    let P := matrixProd (fun r ↦ balancingMatrix (M r))
    let Ψ : ℕ → ℝ := fun r ↦
      ∑ w : V, ((∑ k : V, a k * P (r + 1) t w k) - (Fintype.card V : ℝ)⁻¹) ^ 2
    ∀ ⦃s₁ s₂ : ℕ⦄, s₁ ≤ s₂ → s₂ ≤ t → Ψ s₁ ≤ Ψ s₂ := by
  intro P Ψ s₁ s₂ h12 h2t
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := potential_step_eq M hM a (t := t) (s := s₁ + d + 1) (by omega) h2t
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ e ∈ subgraphEdgeFinset (M (s₁ + d + 1)),
        ((∑ k : V, a k * P (s₁ + d + 1 + 1) t e.out.1 k) -
          (∑ k : V, a k * P (s₁ + d + 1 + 1) t e.out.2 k)) ^ 2 := by
      positivity
    have ih' := ih (by omega)
    dsimp only [Ψ, P] at ih' hstep hnn ⊢
    rw [show s₁ + d + 1 - 1 = s₁ + d by omega] at hstep
    rw [← add_assoc]
    linarith
/-- First $L^2$ potential bound (Lemma 8, `Camera-Ready-arXiv-long.tex:1151-1166`, part 1). -/
theorem theorem32_new_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching) (a : V → ℝ)
    (ha_sum : ∑ k : V, a k = 1) {t₁ t : ℕ} (ht : t₁ ≤ t) :
    ∑ s ∈ Finset.Icc 1 t₁, ∑ e ∈ subgraphEdgeFinset (M s),
      (∑ k : V, a k * (matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) t e.out.1 k -
        matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) t e.out.2 k)) ^ 2 ≤
      2 * ∑ k : V, a k ^ 2 := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at ha_sum
  let P := matrixProd (fun r ↦ balancingMatrix (M r))
  let y : ℕ → V → ℝ := fun r w ↦ ∑ k : V, a k * P (r + 1) t w k
  let Ψ : ℕ → ℝ := fun r ↦ ∑ w : V, (y r w - (Fintype.card V : ℝ)⁻¹) ^ 2
  have htel : (1 / 2 : ℝ) * ∑ s ∈ Finset.Icc 1 t₁, ∑ e ∈ subgraphEdgeFinset (M s),
      (∑ k : V, a k * (P (s + 1) t e.out.1 k - P (s + 1) t e.out.2 k)) ^ 2 = Ψ t₁ - Ψ 0 := by
    rw [Finset.mul_sum]
    have hpt : ∀ s ∈ Finset.Icc 1 t₁,
        (1 / 2 : ℝ) * ∑ e ∈ subgraphEdgeFinset (M s),
          (∑ k : V, a k * (P (s + 1) t e.out.1 k - P (s + 1) t e.out.2 k)) ^ 2 =
          Ψ s - Ψ (s - 1) := fun s hs ↦ by
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hst : s ≤ t := (Finset.mem_Icc.mp hs).2.trans ht
      have heq := potential_step_eq M hM a hs1 hst
      dsimp only [Ψ, y, P] at heq ⊢
      rw [heq]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hpt]
    clear hpt
    induction t₁ with
    | zero => simp
    | succ t₁ ih =>
      have hIcc : Finset.Icc 1 (t₁ + 1) = insert (t₁ + 1) (Finset.Icc 1 t₁) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
      simp
  have hΨ0 : 0 ≤ Ψ 0 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hΨ_le : Ψ t₁ ≤ Ψ t := potential_mono_of_le M hM a ht le_rfl
  have hΨt : Ψ t ≤ ∑ k : V, a k ^ 2 := by
    have hP1 : P (t + 1) t = 1 := matrixProd_of_lt _ (Nat.lt_succ_self t)
    have hyt : ∀ w : V, y t w = a w := fun w ↦ by
      simp only [y, hP1, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hsum : Ψ t = ∑ w : V, (a w - (Fintype.card V : ℝ)⁻¹) ^ 2 :=
      Finset.sum_congr rfl fun w _ ↦ by rw [hyt w]
    have hinv : Ψ t = ∑ w : V, a w ^ 2 - (Fintype.card V : ℝ)⁻¹ := by
      have hid := sum_vecMul_sq_eq_sub_inv (doublyStochastic ℝ V).one_mem ha_sum
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hid
      linarith [hsum, hid]
    linarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ by positivity]
  linarith

/-- Second $L^2$ potential bound (Lemma 8, `Camera-Ready-arXiv-long.tex:1151-1166`, part 2). -/
theorem theorem32_new_two {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching) (a : V → ℝ)
    (ha_sum : ∑ k : V, a k = 1) {t₁ t : ℕ} (ht : t₁ ≤ t) :
    ∑ w : V, (∑ k : V, a k * matrixProd (fun r ↦ balancingMatrix (M r)) (t₁ + 1) t w k) ^ 2 ≤
      ∑ k : V, a k ^ 2 := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at ha_sum
  let P := matrixProd (fun r ↦ balancingMatrix (M r))
  let Ψ : ℕ → ℝ := fun r ↦
    ∑ w : V, ((∑ k : V, a k * P (r + 1) t w k) - (Fintype.card V : ℝ)⁻¹) ^ 2
  have hds1 : P (t₁ + 1) t ∈ doublyStochastic ℝ V :=
    matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM s)) _ _
  have hds2 : P (t + 1) t ∈ doublyStochastic ℝ V :=
    matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM s)) _ _
  have h1 := sum_vecMul_sq_eq_sub_inv hds1 ha_sum
  have h2 := sum_vecMul_sq_eq_sub_inv hds2 ha_sum
  have hP1 : P (t + 1) t = 1 := matrixProd_of_lt _ (Nat.lt_succ_self t)
  have hlhs_t : ∑ w : V, (∑ k : V, a k * P (t + 1) t w k) ^ 2 = ∑ k : V, a k ^ 2 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [hP1, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hmono : Ψ t₁ ≤ Ψ t := potential_mono_of_le M hM a ht le_rfl
  change ∑ w : V, (∑ k : V, a k * P (t₁ + 1) t w k) ^ 2 = Ψ t₁ + (Fintype.card V : ℝ)⁻¹ at h1
  change ∑ w : V, (∑ k : V, a k * P (t + 1) t w k) ^ 2 = Ψ t + (Fintype.card V : ℝ)⁻¹ at h2
  linarith

end PotentialBounds

section ChernoffAndDiscrepancy

private lemma avgLoad_vecMul_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A ∈ doublyStochastic ℝ V) (x₀ : V → ℕ) :
    (∑ w : V, ((fun u ↦ (x₀ u : ℝ)) ᵥ* A) w) / (Fintype.card V : ℝ) = avgLoad x₀ := by
  have hsum : ∑ w : V, ((fun u ↦ (x₀ u : ℝ)) ᵥ* A) w = ∑ u : V, (x₀ u : ℝ) := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic hA u, mul_one]
  rw [hsum, avgLoad_def]

private lemma abs_sub_avgLoad_le_discr {V : Type*} [Fintype V] [Nonempty V] (f : V → ℝ)
    (v : V) : |f v - (∑ w : V, f w) / (Fintype.card V : ℝ)| ≤ discr f := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  have hdiff : f v - (∑ w : V, f w) / (Fintype.card V : ℝ) =
      (∑ w : V, (f v - f w)) / (Fintype.card V : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn_ne]
  rw [hdiff, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  calc |∑ w : V, (f v - f w)|
      ≤ ∑ w : V, |f v - f w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : V, discr f := Finset.sum_le_sum fun w _ ↦ abs_sub_le_discr f v w
    _ = discr f * (Fintype.card V : ℝ) := by simp [nsmul_eq_mul, mul_comm]

private lemma sum_sq_pos_of_sum_eq_one {V : Type*} [Fintype V] [Nonempty V] {a : V → ℝ}
    (ha_sum : ∑ w : V, a w = 1) : 0 < ∑ w : V, a w ^ 2 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnn : 0 ≤ ∑ u : V, ∑ v : V, (a u - a v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ u : V, ∑ v : V, (a u - a v) ^ 2 =
      2 * (Fintype.card V : ℝ) * ∑ u : V, a u ^ 2 - 2 * (∑ u : V, a u) ^ 2 := by
    simp_rw [show ∀ u v, (a u - a v) ^ 2 = a u ^ 2 - 2 * (a u * a v) + a v ^ 2 from fun _ _ ↦ by
      ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hexp, ha_sum] at hnn
  nlinarith [inv_pos.mpr hn_pos]

/-- Coupling probability reduction from the height-sensitive process load vector to a fair
standard coin process (`coupledStandardCoins`). -/
theorem hsRun_load_prob_eq {V T Ω : Type*} [Finite V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hc_meas : ∀ s e h, Measurable (coins s e h))
    (hc_fair : ∀ s e h, P.real {ω | coins s e h ω = true} = 1 / 2)
    (hc_ind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀) (t : ℕ) (Q : (V → ℕ) → Prop) :
    let _ : MeasurableSpace (Subgraph G) := ⊤
    let sCoins := coupledStandardCoins (fun r _ ↦ M r) (fun r _ ↦ hM r) coins cfg₀
    (∀ s e, Measurable (sCoins s e)) ∧
    (∀ s e, P.real {ω | sCoins s e ω = true} = 1 / 2) ∧
    iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P ∧
    P.real {ω | Q (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t).load} =
      P.real {ω | Q (standardRun M hM (fun s e ↦ sCoins s e ω) cfg₀.load t)} := by
  let _ : MeasurableSpace (Subgraph G) := ⊤
  have hc : IsFairCoinProcess (fun s _ ↦ M s) coins P :=
    (isFairCoinProcess_iff _ _ _).mpr ⟨hc_meas, hc_fair, hc_ind, indepFun_const_left _ _⟩
  have hs := isFairStandardCoinProcess_coupled (fun s _ ↦ M s) (fun s _ ↦ hM s)
    (fun _ ↦ measurable_const) coins cfg₀ hc
  obtain ⟨hs_meas, hs_fair, hs_ind, _⟩ := (isFairStandardCoinProcess_iff _ _ _).mp hs
  have hload : ∀ ω, (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t).load =
      standardRun M hM (fun s e ↦ coupledStandardCoins (fun r _ ↦ M r) (fun r _ ↦ hM r)
        coins cfg₀ s e ω) cfg₀.load t := fun ω ↦
    hsRun_load_eq_standardRun_coupled (fun r _ ↦ M r) (fun r _ ↦ hM r) coins hvalid ω t
  refine ⟨hs_meas, hs_fair, hs_ind, ?_⟩
  simp_rw [hload]

/-- Repaired Hoeffding bound for convex combinations of loads on the
standard discrete process, requiring `κ ≤ δ`. -/
theorem chernoffBound_standard {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hs_meas : ∀ s e, Measurable (sCoins s e))
    (hs_fair : ∀ s e, P.real {ω | sCoins s e ω = true} = 1 / 2)
    (hs_ind : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P)
    (x₀ : V → ℕ) (t : ℕ) (K κ : ℝ) (_ht : 1 ≤ t) (_hκ : 0 ≤ κ)
    (hx₀ : natDiscr x₀ ≤ K) (hsmooth : IsSmoothingSeq M t K κ)
    (a : V → ℝ) (ha_nonneg : ∀ w, 0 ≤ a w) (ha_sum : ∑ w : V, a w = 1)
    {δ : ℝ} (hκδ : κ ≤ δ) :
    P.real {ω | δ ≤ |∑ w : V, a w * (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w : ℝ) -
      avgLoad x₀|} ≤
      2 * Real.exp (-((δ - κ) ^ 2 / (4 * ∑ w : V, a w ^ 2))) := by
  let A := matrixProd (fun s ↦ balancingMatrix (M s)) 1 t
  let ξ : V → ℝ := (fun u ↦ (x₀ u : ℝ)) ᵥ* A
  have hA_ds : A ∈ doublyStochastic ℝ V :=
    matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM s)) 1 t
  have hdiscr_ξ : discr ξ ≤ κ :=
    ((isSmoothingSeq_iff M t K κ).mp hsmooth).2 _ (natDiscr_def x₀ ▸ hx₀)
  let B : ℝ := ∑ w : V, a w * ξ w - avgLoad x₀
  have hB : |B| ≤ κ := by
    have hBeq : B = ∑ w : V, a w * (ξ w - avgLoad x₀) := by
      dsimp only [B]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha_sum, one_mul]
    rw [hBeq]
    calc |∑ w : V, a w * (ξ w - avgLoad x₀)|
        ≤ ∑ w : V, |a w * (ξ w - avgLoad x₀)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w : V, a w * |ξ w - avgLoad x₀| := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (ha_nonneg w)]
      _ ≤ ∑ w : V, a w * κ := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (ha_nonneg w)
          rw [← avgLoad_vecMul_eq hA_ds x₀]
          exact (abs_sub_avgLoad_le_discr ξ w).trans hdiscr_ξ
      _ = κ := by rw [← Finset.sum_mul, ha_sum, one_mul]
  let g : ℕ → Sym2 V → ℝ := fun s e ↦
    ∑ w : V, a w * (matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) t e.out.1 w -
      matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) t e.out.2 w)
  let Z : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s),
    stdEdgeErr (M s) (hM s) (fun e' ↦ sCoins s e' ω)
      (standardRun M hM (fun r e' ↦ sCoins r e' ω) x₀ (s - 1)) e * g s e
  have hdecomp : ∀ ω, ∑ w : V, a w * (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w : ℝ) -
      avgLoad x₀ = B + Z ω := fun ω ↦ by
    have hsub : ∑ w : V, a w * ((standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w : ℝ) - ξ w) =
        Z ω := by
      dsimp only [ξ, A]
      simp_rw [standardRun_sub_vecMul_matrixProd, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp_rw [g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    dsimp only [B]
    rw [← hsub]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have hsub_set : {ω | δ ≤ |∑ w : V, a w * (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w : ℝ) -
      avgLoad x₀|} ⊆ {ω | δ - κ ≤ |Z ω|} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, hdecomp ω] at hω
    have htri : |B + Z ω| ≤ |B| + |Z ω| := abs_add_le _ _
    change δ - κ ≤ |Z ω|
    linarith
  refine (measureReal_mono hsub_set).trans ?_
  have hδκ : 0 ≤ δ - κ := sub_nonneg.mpr hκδ
  set S := ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s), g s e ^ 2
  have ha2_pos : 0 < ∑ w : V, a w ^ 2 := sum_sq_pos_of_sum_eq_one ha_sum
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun e _ ↦
      sq_nonneg (g s e) : 0 ≤ S) with hS0 | hSp
  · have hg0 : ∀ s ∈ Finset.Icc 1 t, ∀ e ∈ subgraphEdgeFinset (M s), g s e = 0 := by
      intro s hs e he
      have h1 : g s e ^ 2 ≤ ∑ e' ∈ subgraphEdgeFinset (M s), g s e' ^ 2 :=
        Finset.single_le_sum (fun e' _ ↦ sq_nonneg (g s e')) he
      have h2 : ∑ e' ∈ subgraphEdgeFinset (M s), g s e' ^ 2 ≤ S :=
        Finset.single_le_sum (f := fun s' ↦ ∑ e' ∈ subgraphEdgeFinset (M s'), g s' e' ^ 2)
          (fun s' _ ↦ Finset.sum_nonneg fun e' _ ↦ sq_nonneg (g s' e')) hs
      have hsq0 : g s e ^ 2 = 0 := le_antisymm ((h1.trans h2).trans_eq hS0.symm) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦
      Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun e he ↦ by rw [hg0 s hs e he, mul_zero]
    rcases eq_or_lt_of_le hδκ with h0 | hpos
    · rw [show δ - κ = 0 from h0.symm, zero_pow (by decide), zero_div, neg_zero, Real.exp_zero,
        mul_one]
      exact measureReal_le_one.trans (by norm_num)
    · have hempty : {ω | δ - κ ≤ |Z ω|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ by
          rw [Set.mem_ofPred_eq, hZ0 ω, abs_zero] at hω; linarith
      rw [hempty, measureReal_empty]
      positivity
  · have hss := ss12Chernoff M hM sCoins hs_meas hs_fair hs_ind x₀ t g hδκ
    refine hss.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have ht32 : S ≤ 2 * ∑ w : V, a w ^ 2 := theorem32_new_one M hM a ha_sum le_rfl
    have hdiv : (δ - κ) ^ 2 / (4 * ∑ w : V, a w ^ 2) ≤ (δ - κ) ^ 2 / (2 * S) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    change -((δ - κ) ^ 2) / (2 * S) ≤ -((δ - κ) ^ 2 / (4 * ∑ w : V, a w ^ 2))
    rw [neg_div]
    linarith

/-- Repaired Hoeffding bound for convex combinations of loads on the
height-sensitive process, requiring `κ ≤ δ`. -/
theorem chernoffBound_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hc_meas : ∀ s e h, Measurable (coins s e h))
    (hc_fair : ∀ s e h, P.real {ω | coins s e h ω = true} = 1 / 2)
    (hc_ind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀) (t : ℕ) (K κ : ℝ)
    (ht : 1 ≤ t) (hκ : 0 ≤ κ) (hx₀ : natDiscr cfg₀.load ≤ K) (hsmooth : IsSmoothingSeq M t K κ)
    (a : V → ℝ) (ha_nonneg : ∀ w, 0 ≤ a w) (ha_sum : ∑ w : V, a w = 1)
    {δ : ℝ} (hκδ : κ ≤ δ) :
    P.real {ω | δ ≤ |∑ w : V, a w * ((hsRun M hM (fun s e h ↦ coins s e h ω)
        cfg₀ t).load w : ℝ) - avgLoad cfg₀.load|} ≤
      2 * Real.exp (-((δ - κ) ^ 2 / (4 * ∑ w : V, a w ^ 2))) := by
  obtain ⟨hs_meas, hs_fair, hs_ind, heq⟩ := hsRun_load_prob_eq M hM coins hc_meas hc_fair
    hc_ind hvalid t (fun x ↦ δ ≤ |∑ w : V, a w * (x w : ℝ) - avgLoad cfg₀.load|)
  exact heq ▸ chernoffBound_standard M hM _ hs_meas hs_fair hs_ind cfg₀.load t K κ ht hκ hx₀
    hsmooth a ha_nonneg ha_sum hκδ

/-- Lower bound `2 / 3 < Real.log 2` used across concentration estimates. -/
theorem two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hexp2 : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_pos 1]
  have hexp_lt : Real.exp (2 / 3 : ℝ) < 2 := by
    by_contra h
    push Not at h
    have hpow : (8 : ℝ) ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := by
      have : (2 : ℝ) ^ 3 = 8 := by norm_num
      rw [← this]
      exact pow_le_pow_left₀ (by norm_num) h 3
    rw [← Real.exp_nat_mul, show (3 : ℕ) * (2 / 3 : ℝ) = 2 by norm_num] at hpow
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt

private lemma disc32_arith {n : ℝ} (hn : 2 ≤ n) :
    let δ := Real.sqrt (12 * Real.log n) + 1 / 2
    1 ≤ δ ∧ 2 * Real.log n ≤ (δ - 1) ^ 2 / 4 := by
  intro δ
  have hlog : (2 / 3 : ℝ) < Real.log n :=
    two_thirds_lt_log_two.trans_le (Real.log_le_log (by norm_num) hn)
  have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (12 * Real.log n) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpoly : (12 * Real.log n) ≤ (4 * Real.log n + 1 / 4) ^ 2 := by
    have h1 : 0 ≤ (16 * Real.log n + 2 / 3) * (Real.log n - 2 / 3) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hsqrt_le : Real.sqrt (12 * Real.log n) ≤ 4 * Real.log n + 1 / 4 := by
    calc Real.sqrt (12 * Real.log n)
        ≤ Real.sqrt ((4 * Real.log n + 1 / 4) ^ 2) := Real.sqrt_le_sqrt hpoly
      _ = 4 * Real.log n + 1 / 4 := Real.sqrt_sq (by linarith)
  have h48 : 8 * Real.log n ≤ (Real.sqrt (12 * Real.log n) - 1 / 2) ^ 2 := by
    have hsq12 : Real.sqrt (12 * Real.log n) ^ 2 = 12 * Real.log n :=
      Real.sq_sqrt (by linarith)
    nlinarith
  refine ⟨by dsimp only [δ]; linarith, ?_⟩
  dsimp only [δ]
  linarith

/-- Discrepancy bound after a `(K, 1)`-smoothing sequence for the standard
discrete process. -/
theorem disc32_standard {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hs_meas : ∀ s e, Measurable (sCoins s e))
    (hs_fair : ∀ s e, P.real {ω | sCoins s e ω = true} = 1 / 2)
    (hs_ind : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P)
    (x₀ : V → ℕ) (t : ℕ) (K : ℝ) (ht : 1 ≤ t)
    (hx₀ : natDiscr x₀ ≤ K) (hsmooth : IsSmoothingSeq M t K 1) :
    P.real {ω | natDiscr (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t) ≤
      Real.sqrt (48 * Real.log (Fintype.card V : ℝ)) + 1} ≥
      1 - 2 / (Fintype.card V : ℝ) := by
  by_cases hn1 : Fintype.card V ≤ 1
  · have hcard : Fintype.card V = 1 := le_antisymm hn1 Fintype.card_pos
    rw [hcard]
    norm_num
    exact (by norm_num : (-1 : ℝ) ≤ 0).trans measureReal_nonneg
  · have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 2 ≤ Fintype.card V)
    obtain ⟨hδ1, hlog_le⟩ := disc32_arith hn2
    let δ : ℝ := Real.sqrt (12 * Real.log (Fintype.card V : ℝ)) + 1 / 2
    let bad : V → Set Ω := fun v ↦
      {ω | δ ≤ |(standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t v : ℝ) - avgLoad x₀|}
    have hbad_meas : ∀ v : V, MeasurableSet (bad v) := fun v ↦
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          (((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
            (measurable_standardRun_coord M hM sCoins hs_meas x₀ t v)).sub measurable_const))
    have hbad_prob : ∀ v : V, P.real (bad v) ≤ 2 / (Fintype.card V : ℝ) ^ 2 := fun v ↦ by
      let a : V → ℝ := fun w ↦ if w = v then 1 else 0
      have ha_nn : ∀ w, 0 ≤ a w := fun w ↦ by
        dsimp only [a]; by_cases hw : w = v <;> simp [hw]
      have ha_sum : ∑ w : V, a w = 1 := by simp [a]
      have ha_sq : ∑ w : V, a w ^ 2 = 1 := by simp [a]
      have hax : ∀ ω, ∑ w : V, a w *
          (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w : ℝ) =
          (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t v : ℝ) := fun ω ↦ by
        simp [a]
      have hcb := chernoffBound_standard M hM sCoins hs_meas hs_fair hs_ind x₀ t K 1 ht
        (by norm_num) hx₀ hsmooth a ha_nn ha_sum hδ1
      simp_rw [hax, ha_sq] at hcb
      refine hcb.trans ?_
      have hexp : Real.exp (-((δ - 1) ^ 2 / (4 * 1))) ≤
          Real.exp (-2 * Real.log (Fintype.card V : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        dsimp only [δ]
        linarith
      rw [show -2 * Real.log (Fintype.card V : ℝ) =
          Real.log (((Fintype.card V : ℝ) ^ 2)⁻¹) by
          rw [Real.log_inv, Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)] at hexp
      nlinarith [show (2 : ℝ) * ((Fintype.card V : ℝ) ^ 2)⁻¹ = 2 / (Fintype.card V : ℝ) ^ 2 by
        ring]
    have hgood_sub : (⋂ v : V, (bad v)ᶜ) ⊆
        {ω | natDiscr (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t) ≤
          Real.sqrt (48 * Real.log (Fintype.card V : ℝ)) + 1} := by
      intro ω hω
      simp only [Set.mem_iInter, Set.mem_compl_iff, bad, Set.mem_ofPred_eq, not_le] at hω
      rw [Set.mem_ofPred_eq, natDiscr_def, discr_eq_sup'_sub_inf']
      obtain ⟨u, _, hu⟩ := exists_mem_eq_sup' univ_nonempty
        (fun w : V ↦ (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w : ℝ))
      obtain ⟨v, _, hv⟩ := exists_mem_eq_inf' univ_nonempty
        (fun w : V ↦ (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w : ℝ))
      rw [hu, hv]
      have h1 := (abs_lt.mp (hω u)).2
      have h2 := (abs_lt.mp (hω v)).1
      have h48 : 2 * Real.sqrt (12 * Real.log (Fintype.card V : ℝ)) =
          Real.sqrt (48 * Real.log (Fintype.card V : ℝ)) := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm,
          ← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      dsimp only [δ] at h1 h2
      linarith
    have hunion : P.real (⋃ v : V, bad v) ≤ 2 / (Fintype.card V : ℝ) := by
      calc P.real (⋃ v : V, bad v)
          ≤ ∑ v : V, P.real (bad v) := measureReal_iUnion_fintype_le bad
        _ ≤ ∑ _ : V, (2 / (Fintype.card V : ℝ) ^ 2) := Finset.sum_le_sum fun v _ ↦ hbad_prob v
        _ = 2 / (Fintype.card V : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by linarith
            field_simp [hn_ne]
    have hcomp : (⋂ v : V, (bad v)ᶜ) = (⋃ v : V, bad v)ᶜ := by ext ω; simp
    have hgood_meas : MeasurableSet (⋃ v : V, bad v) := MeasurableSet.iUnion hbad_meas
    have hgood_prob : 1 - 2 / (Fintype.card V : ℝ) ≤ P.real (⋂ v : V, (bad v)ᶜ) := by
      rw [hcomp, measureReal_compl hgood_meas, probReal_univ]
      linarith
    exact hgood_prob.trans (measureReal_mono hgood_sub)

/-- Discrepancy bound after a `(K, 1)`-smoothing sequence for the
height-sensitive process. -/
theorem disc32_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hc_meas : ∀ s e h, Measurable (coins s e h))
    (hc_fair : ∀ s e h, P.real {ω | coins s e h ω = true} = 1 / 2)
    (hc_ind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀) (t : ℕ) (K : ℝ)
    (ht : 1 ≤ t) (hx₀ : natDiscr cfg₀.load ≤ K) (hsmooth : IsSmoothingSeq M t K 1) :
    P.real {ω | natDiscr (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t).load ≤
      Real.sqrt (48 * Real.log (Fintype.card V : ℝ)) + 1} ≥
      1 - 2 / (Fintype.card V : ℝ) := by
  obtain ⟨hs_meas, hs_fair, hs_ind, heq⟩ := hsRun_load_prob_eq M hM coins hc_meas hc_fair
    hc_ind hvalid t (fun x ↦ natDiscr x ≤ Real.sqrt (48 * Real.log (Fintype.card V : ℝ)) + 1)
  exact heq ▸ disc32_standard M hM _ hs_meas hs_fair hs_ind cfg₀.load t K ht hx₀ hsmooth

end ChernoffAndDiscrepancy

end Papers.arxiv_2510_15473
