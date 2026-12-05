module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Lewis Ramsden,
   Apostolos D. Papaioannou, "Finite-Time Ruin for the Compound Markov Binomial Risk Model",
   arXiv:2507.16448, https://arxiv.org/abs/2507.16448. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16448.Preliminaries

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Upper Hitting Transform `G_v(a)` and Lundberg's Right Fundamental Equation

Formalization under standard Lean axioms of the upper hitting transform `G_v(a)` and
Lundberg's right matrix equation from Section 2 of `arXiv:2507.16448v1`
(`BallotV5-Submitted.tex`), together with an explicit two-state non-vacuity witness:

* `upperHitProb κ n a` (`ℙ_i(τ^+_a = n, J_n = j)` from zero initial surplus), skip-free
  vanishing for `n < a`, skip-free strong Markov convolution `upperHitProb_add`, and first-step
  conditioning `upperHitProb_succ_one`.
* `upperHitTransform κ v a` (`G_v(a)`) and `lundbergG κ v` (`G_v = G_v(1)`), row-substochasticity
  on `v ∈ [0, 1]`, the multiplicative semigroup and exponential laws `G_v(a) = G_v^a`, and
  Lundberg's right matrix equation `G_v = v • Λ̂^←(G_v)`.
* Explicit two-state claim-and-transition witness `twoStateClaimLaw` on `Fin 2` verifying joint
  satisfiability of all Section 2 standing assumptions.

## Main declarations

* `Papers.arxiv_2507_16448.upperHitProb`, `Papers.arxiv_2507_16448.upperHitProb_add`,
  `Papers.arxiv_2507_16448.upperHitProb_succ_one`.
* `Papers.arxiv_2507_16448.upperHitTransform`, `Papers.arxiv_2507_16448.lundbergG`,
  `Papers.arxiv_2507_16448.isRowSubstochastic_lundbergG`,
  `Papers.arxiv_2507_16448.upperHitTransform_eq_lundbergG_pow`,
  `Papers.arxiv_2507_16448.lundbergG_eq_smul_rightGenMat`,
  `Papers.arxiv_2507_16448.hasSum_lundbergG`.
* `Papers.arxiv_2507_16448.twoStateWeights`, `Papers.arxiv_2507_16448.twoStateClaimLaw`,
  `Papers.arxiv_2507_16448.twoStateClaimLaw_properties`.

## Source correspondence

Corresponds to the upper hitting transform and Lundberg's right equation in Section 2
(`BallotV5-Submitted.tex`, lines 155–176):
* Eq. `\eqref{eq:series}`: `upperHitProb`, `upperHitTransform`, `lundbergG`.
* Eq. `\eqref{eq:Ga}`: `upperHitTransform_add`, `upperHitTransform_eq_lundbergG_pow`.
* Eqs. `\eqref{eq:upper}` and `\eqref{eq:Lundberg}`: `upperHitProb_succ_one`,
  `lundbergG_eq_smul_rightGenMat`, `hasSum_lundbergG`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2507_16448

section UpperHitAndLundberg

private lemma depends_on_prefix_upperHit_and_envState {E : Type*} (a k : ℕ) (l : E) :
    ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ k, ω₁ r = ω₂ r) →
      (ω₁ ∈ {ω | upperHitTime 0 (a : ℤ) ω = (k : ℕ∞) ∧ envState ω k = l} ↔
        ω₂ ∈ {ω | upperHitTime 0 (a : ℤ) ω = (k : ℕ∞) ∧ envState ω k = l}) := by
  intro ω₁ ω₂ h
  have hsurp : ∀ r ≤ k, surplus 0 ω₁ r = surplus 0 ω₂ r := fun r hr ↦ by
    simp only [surplus_def, aggClaim_def, claimSize_def]; congr 2
    exact Finset.sum_congr rfl fun m hm ↦
      congrArg Prod.fst (h m ((Finset.mem_Icc.mp hm).2.trans hr))
  simp only [Set.mem_ofPred_eq, upperHitTime_eq_coe_iff, envState_apply, h k le_rfl,
    hsurp k le_rfl]
  exact and_congr_left fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun r hr ↦ by rw [hsurp r hr.le]

private lemma measurableSet_upperHit_and_envState {E : Type*} [Countable E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (a n : ℕ) (j : E) :
    MeasurableSet {ω : ℕ → ℕ × E | upperHitTime 0 (a : ℤ) ω = (n : ℕ∞) ∧ envState ω n = j} :=
  (measurableSet_upperHitTime_eq_coe 0 (a : ℤ) n).inter
    (measurable_envState n (measurableSet_singleton j))

private lemma biUnion_toReal {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) (S : ι → Set Ω)
    (hmeas : ∀ x ∈ s, MeasurableSet (S x)) (hdisj : (s : Set ι).PairwiseDisjoint S) :
    (μ (⋃ x ∈ s, S x)).toReal = ∑ x ∈ s, (μ (S x)).toReal := by
  rw [measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ (S x)]

variable {E : Type*} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- Upper hitting probability matrix `ℙ_i(τ^+_a = n, J_n = j)` starting from zero initial surplus
for level `a : ℕ` at step `n : ℕ`. -/
noncomputable def upperHitProb (κ : E → PMF (ℕ × E)) (n : ℕ) (a : ℕ) : Matrix E E ℝ :=
  fun i j ↦
    (statePathMeasure κ i {ω | upperHitTime 0 (a : ℤ) ω = (n : ℕ∞) ∧ envState ω n = j}).toReal

/-- Unfolding identity for `upperHitProb`. -/
theorem upperHitProb_def (κ : E → PMF (ℕ × E)) (n : ℕ) (a : ℕ) :
    upperHitProb κ n a = fun i j ↦
      (statePathMeasure κ i
        {ω | upperHitTime 0 (a : ℤ) ω = (n : ℕ∞) ∧ envState ω n = j}).toReal := rfl

/-- Entry evaluation for `upperHitProb`. -/
@[simp, grind =]
theorem upperHitProb_apply (κ : E → PMF (ℕ × E)) (n : ℕ) (a : ℕ) (i j : E) :
    upperHitProb κ n a i j =
      (statePathMeasure κ i
        {ω | upperHitTime 0 (a : ℤ) ω = (n : ℕ∞) ∧ envState ω n = j}).toReal := rfl

/-- Every entry of `upperHitProb κ n a` is nonnegative. -/
theorem upperHitProb_nonneg (κ : E → PMF (ℕ × E)) (n : ℕ) (a : ℕ) (i j : E) :
    0 ≤ upperHitProb κ n a i j := ENNReal.toReal_nonneg

/-- At level `a = 0`, `upperHitProb κ n 0` equals `1` at `n = 0` and `0` for `n > 0`. -/
@[simp]
theorem upperHitProb_zero_right [DecidableEq E] (κ : E → PMF (ℕ × E)) (n : ℕ) :
    upperHitProb κ n 0 = if n = 0 then 1 else 0 := by
  have hhit0 : ∀ ω : ℕ → ℕ × E, upperHitTime 0 0 ω = ((0 : ℕ) : ℕ∞) := fun ω ↦ by
    rw [upperHitTime_eq_coe_iff]; simp
  split_ifs with hn
  · subst hn; ext i j
    rw [upperHitProb_apply]
    have hset : {ω : ℕ → ℕ × E | upperHitTime 0 ((0 : ℕ) : ℤ) ω = ((0 : ℕ) : ℕ∞) ∧
        envState ω 0 = j} = {ω | envState ω 0 = j} := by ext ω; simp [hhit0 ω]
    rw [hset, statePathMeasure_envState_zero_toReal]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · ext i j
    rw [upperHitProb_apply, Matrix.zero_apply]
    have hset : {ω : ℕ → ℕ × E | upperHitTime 0 ((0 : ℕ) : ℤ) ω = (n : ℕ∞) ∧
        envState ω n = j} = ∅ := by
      ext ω
      simp only [Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h0 _; rw [hhit0 ω] at h0; exact hn (Nat.cast_injective h0.symm)
    rw [hset, measure_empty, ENNReal.toReal_zero]

/-- Upward skip-freeness forces `upperHitProb κ n a = 0` whenever `n < a`. -/
theorem upperHitProb_eq_zero_of_lt (κ : E → PMF (ℕ × E)) {n a : ℕ} (h : n < a) :
    upperHitProb κ n a = 0 := by
  ext i j
  rw [upperHitProb_apply, Matrix.zero_apply]
  have hset : {ω : ℕ → ℕ × E | upperHitTime 0 (a : ℤ) ω = (n : ℕ∞) ∧ envState ω n = j} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hhit _ ↦ upperHitTime_ne_coe_of_lt (by omega) hhit
  rw [hset, measure_empty, ENNReal.toReal_zero]

/-- Hitting level `1` at step `1` occurs precisely on a zero claim in period `1`:
`upperHitProb κ 1 1 = claimMat κ 0`. -/
@[simp]
theorem upperHitProb_one_one (κ : E → PMF (ℕ × E)) :
    upperHitProb κ 1 1 = claimMat κ 0 := by
  ext i j; rw [upperHitProb_apply]
  have hset : {ω : ℕ → ℕ × E | upperHitTime 0 ((1 : ℕ) : ℤ) ω = ((1 : ℕ) : ℕ∞) ∧
      envState ω 1 = j} = {ω | claimSize ω 1 = 0 ∧ envState ω 1 = j} := by
    ext ω
    change (upperHitTime 0 1 ω = ((1 : ℕ) : ℕ∞) ∧ envState ω 1 = j) ↔
      claimSize ω 1 = 0 ∧ envState ω 1 = j
    rw [upperHitTime_eq_coe_iff]
    have hs1 : surplus 0 ω 1 = 1 - (claimSize ω 1 : ℤ) := by simpa using surplus_succ 0 ω 0
    rw [hs1]
    refine ⟨fun ⟨⟨hge, _⟩, hj⟩ ↦ ⟨by omega, hj⟩, fun ⟨hc, hj⟩ ↦ ⟨⟨by omega, ?_⟩, hj⟩⟩
    intro k hk; rw [Nat.lt_one_iff.mp hk, surplus_zero]; exact zero_lt_one
  rw [hset, statePathMeasure_step_one_toReal]

/-- **Skip-free strong Markov convolution for upper hitting times**:
`upperHitProb κ n (a + b) = ∑_{k=0}^n upperHitProb κ k a * upperHitProb κ (n - k) b`. -/
theorem upperHitProb_add (κ : E → PMF (ℕ × E)) (n a b : ℕ) :
    upperHitProb κ n (a + b) =
      ∑ k ∈ Finset.range (n + 1), upperHitProb κ k a * upperHitProb κ (n - k) b := by
  classical
  ext i j
  let idx : Finset (ℕ × E) := Finset.range (n + 1) ×ˢ Finset.univ
  let piece : ℕ × E → Set (ℕ → ℕ × E) := fun p ↦
    {ω | upperHitTime 0 (a : ℤ) ω = (p.1 : ℕ∞) ∧ envState ω p.1 = p.2} ∩
      shiftFrom p.1 ⁻¹'
        {ω' | upperHitTime 0 (b : ℤ) ω' = ((n - p.1 : ℕ) : ℕ∞) ∧ envState ω' (n - p.1) = j}
  have hunion : {ω : ℕ → ℕ × E | upperHitTime 0 ((a + b : ℕ) : ℤ) ω = (n : ℕ∞) ∧
      envState ω n = j} = ⋃ p ∈ idx, piece p := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, and_true, idx, piece, Set.mem_inter_iff, Set.mem_preimage,
      envState_shiftFrom]
    constructor
    · rintro ⟨hhit_ab, hst⟩
      obtain ⟨hge_ab, hlt_ab⟩ := upperHitTime_eq_coe_iff.mp hhit_ab
      have hge_a : (a : ℤ) ≤ surplus 0 ω n := by push_cast at hge_ab; omega
      have hle_n : upperHitTime 0 (a : ℤ) ω ≤ (n : ℕ∞) := sInf_le ⟨n, hge_a, rfl⟩
      obtain ⟨k, hk_eq, hk_le⟩ : ∃ k : ℕ, upperHitTime 0 (a : ℤ) ω = (k : ℕ∞) ∧ k ≤ n := by
        cases htau : upperHitTime 0 (a : ℤ) ω with
        | top => rw [htau] at hle_n; exact absurd hle_n (not_le_of_gt (ENat.natCast_lt_top n))
        | coe k => rw [htau] at hle_n; exact ⟨k, rfl, Nat.cast_le.mp hle_n⟩
      have hsurp_k : surplus 0 ω k = (a : ℤ) :=
        surplus_eq_of_upperHitTime_eq_coe (Nat.cast_nonneg a) hk_eq
      refine ⟨(k, envState ω k), Nat.lt_succ_of_le hk_le, ⟨hk_eq, rfl⟩, ?_, ?_⟩
      · dsimp only; refine upperHitTime_eq_coe_iff.mpr ⟨?_, fun m hm ↦ ?_⟩
        · have hnk := surplus_add_eq_add_surplus_shiftFrom 0 k (n - k) ω
          rw [Nat.add_sub_cancel' hk_le, hsurp_k] at hnk; push_cast at hge_ab; omega
        · have hlt_km := hlt_ab (k + m) (by omega)
          rw [surplus_add_eq_add_surplus_shiftFrom 0 k m ω, hsurp_k] at hlt_km
          push_cast at hlt_km; omega
      · dsimp only; rw [Nat.add_sub_cancel' hk_le, hst]
    · rintro ⟨⟨k, _⟩, hk_lt, ⟨hk_eq, _⟩, hhit_b, hst⟩
      dsimp only at hk_lt hk_eq hhit_b hst
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp hk_lt
      have hsurp_k : surplus 0 ω k = (a : ℤ) :=
        surplus_eq_of_upperHitTime_eq_coe (Nat.cast_nonneg a) hk_eq
      obtain ⟨_, hlt_a⟩ := upperHitTime_eq_coe_iff.mp hk_eq
      obtain ⟨hge_b, hlt_b⟩ := upperHitTime_eq_coe_iff.mp hhit_b
      refine ⟨upperHitTime_eq_coe_iff.mpr ⟨?_, fun r hr ↦ ?_⟩, ?_⟩
      · have hnk := surplus_add_eq_add_surplus_shiftFrom 0 k (n - k) ω
        rw [Nat.add_sub_cancel' hk_le, hsurp_k] at hnk; push_cast; omega
      · by_cases hrk : r < k
        · have hra := hlt_a r hrk; push_cast; omega
        · have hrb := hlt_b (r - k) (by omega)
          have hkr := surplus_add_eq_add_surplus_shiftFrom 0 k (r - k) ω
          rw [Nat.add_sub_cancel' (not_lt.mp hrk), hsurp_k] at hkr; push_cast; omega
      · rwa [Nat.add_sub_cancel' hk_le] at hst
  have hdisj : (idx : Set (ℕ × E)).PairwiseDisjoint piece := fun p₁ _ p₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne <| by
      have hk : p₁.1 = p₂.1 := Nat.cast_injective (h1.1.1.symm.trans h2.1.1)
      exact Prod.ext hk (by rw [← h1.1.2, ← h2.1.2, hk])
  have hmeas : ∀ p ∈ idx, MeasurableSet (piece p) := fun p _ ↦
    (measurableSet_upperHit_and_envState a p.1 p.2).inter
      ((measurable_shiftFrom p.1) (measurableSet_upperHit_and_envState b (n - p.1) j))
  rw [upperHitProb_apply, hunion, biUnion_toReal _ idx piece hmeas hdisj,
    Finset.sum_product, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [piece]
  rw [statePathMeasure_inter_shiftFrom_preimage_toReal κ i k l
      (depends_on_prefix_upperHit_and_envState a k l) (fun _ h ↦ h.2)
      (measurableSet_upperHit_and_envState b (n - k) j),
    upperHitProb_apply, upperHitProb_apply]

/-- **First-step conditioning recursion**:
`upperHitProb κ (n + 1) 1 = ∑_{m=0}^n claimMat κ m * upperHitProb κ n m`. -/
theorem upperHitProb_succ_one (κ : E → PMF (ℕ × E)) (n : ℕ) :
    upperHitProb κ (n + 1) 1 =
      ∑ m ∈ Finset.range (n + 1), claimMat κ m * upperHitProb κ n m := by
  classical
  ext i j
  let idx : Finset (ℕ × E) := Finset.range (n + 1) ×ˢ Finset.univ
  let piece : ℕ × E → Set (ℕ → ℕ × E) := fun p ↦
    {ω | claimSize ω 1 = p.1 ∧ envState ω 1 = p.2} ∩
      shiftFrom 1 ⁻¹' {ω' | upperHitTime 0 (p.1 : ℤ) ω' = (n : ℕ∞) ∧ envState ω' n = j}
  have hunion : {ω : ℕ → ℕ × E | upperHitTime 0 ((1 : ℕ) : ℤ) ω = ((n + 1 : ℕ) : ℕ∞) ∧
      envState ω (n + 1) = j} = ⋃ p ∈ idx, piece p := by
    ext ω
    simp only [Nat.cast_one, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, idx, piece, Set.mem_inter_iff,
      Set.mem_preimage, envState_shiftFrom, Nat.add_comm 1 n]
    constructor
    · rintro ⟨hhit1, hst⟩
      obtain ⟨hge1, hlt1⟩ := upperHitTime_eq_coe_iff.mp hhit1
      let m := claimSize ω 1
      have h1 : surplus 0 ω 1 = 1 - (m : ℤ) := by simp [surplus_succ, m]
      have hhit_m : upperHitTime 0 (m : ℤ) (shiftFrom 1 ω) = (n : ℕ∞) := by
        refine upperHitTime_eq_coe_iff.mpr ⟨?_, fun r hr ↦ ?_⟩
        · have hn := surplus_add_eq_add_surplus_shiftFrom 0 1 n ω
          rw [Nat.add_comm 1 n, h1] at hn; omega
        · have hltr := hlt1 (r + 1) (Nat.succ_lt_succ hr)
          have hsr := surplus_add_eq_add_surplus_shiftFrom 0 1 r ω
          rw [Nat.add_comm 1 r, h1] at hsr; omega
      have hm_le : m ≤ n := by
        have hge_m := (upperHitTime_eq_coe_iff.mp hhit_m).1
        have hle_m := surplus_le_add 0 (shiftFrom 1 ω) n
        omega
      exact ⟨(m, envState ω 1), Nat.lt_succ_of_le hm_le, ⟨rfl, rfl⟩, hhit_m, hst⟩
    · rintro ⟨⟨m, _⟩, _, ⟨hc, _⟩, hhit_m, hst⟩
      dsimp only at hc hhit_m
      have h1 : surplus 0 ω 1 = 1 - (m : ℤ) := by
        have hs := surplus_succ 0 ω 0
        rw [surplus_zero, zero_add, hc] at hs
        simpa using hs
      obtain ⟨hge_m, hlt_m⟩ := upperHitTime_eq_coe_iff.mp hhit_m
      refine ⟨upperHitTime_eq_coe_iff.mpr ⟨?_, fun k hk ↦ ?_⟩, hst⟩
      · have hn := surplus_add_eq_add_surplus_shiftFrom 0 1 n ω
        rw [Nat.add_comm 1 n, h1] at hn; omega
      · cases k with
        | zero => simp
        | succ r =>
          have hltr := hlt_m r (Nat.lt_of_succ_lt_succ hk)
          have hsr := surplus_add_eq_add_surplus_shiftFrom 0 1 r ω
          rw [Nat.add_comm 1 r, h1] at hsr; omega
  have hdisj : (idx : Set (ℕ × E)).PairwiseDisjoint piece := fun p₁ _ p₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Prod.ext (h1.1.1.symm.trans h2.1.1)
      (h1.1.2.symm.trans h2.1.2))
  have hmeas : ∀ p ∈ idx, MeasurableSet (piece p) := fun p _ ↦
    ((measurable_claimSize 1 (measurableSet_singleton p.1)).inter
      (measurable_envState 1 (measurableSet_singleton p.2))).inter
      ((measurable_shiftFrom 1) (measurableSet_upperHit_and_envState p.1 n j))
  rw [upperHitProb_apply, hunion, biUnion_toReal _ idx piece hmeas hdisj,
    Finset.sum_product, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hdep : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ 1, ω₁ r = ω₂ r) →
      (ω₁ ∈ {ω | claimSize ω 1 = m ∧ envState ω 1 = l} ↔
        ω₂ ∈ {ω | claimSize ω 1 = m ∧ envState ω 1 = l}) := fun ω₁ ω₂ h ↦ by
    simp only [Set.mem_ofPred_eq, claimSize_apply, envState_apply, h 1 le_rfl]
  dsimp only [piece]
  rw [statePathMeasure_inter_shiftFrom_preimage_toReal κ i 1 l hdep (fun _ h ↦ h.2)
      (measurableSet_upperHit_and_envState m n j),
    statePathMeasure_step_one_toReal, upperHitProb_apply]

private lemma sum_range_upperHitProb_le_one (κ : E → PMF (ℕ × E)) (a N : ℕ) (i : E) :
    (∑ n ∈ Finset.range N, ∑ j : E, upperHitProb κ n a i j) ≤ 1 := by
  classical
  let idx : Finset (ℕ × E) := Finset.range N ×ˢ Finset.univ
  let ev : ℕ × E → Set (ℕ → ℕ × E) := fun p ↦
    {ω | upperHitTime 0 (a : ℤ) ω = (p.1 : ℕ∞) ∧ envState ω p.1 = p.2}
  have hdisj : (idx : Set (ℕ × E)).PairwiseDisjoint ev := fun p₁ _ p₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne <| by
      have hk : p₁.1 = p₂.1 := Nat.cast_injective (h1.1.symm.trans h2.1)
      exact Prod.ext hk (by rw [← h1.2, ← h2.2, hk])
  have hmeas : ∀ p ∈ idx, MeasurableSet (ev p) := fun p _ ↦
    measurableSet_upperHit_and_envState a p.1 p.2
  have hsum_eq : (∑ n ∈ Finset.range N, ∑ j : E, upperHitProb κ n a i j) =
      (statePathMeasure κ i (⋃ p ∈ idx, ev p)).toReal := by
    rw [biUnion_toReal _ idx ev hmeas hdisj, Finset.sum_product]; rfl
  rw [hsum_eq]
  have hle : statePathMeasure κ i (⋃ p ∈ idx, ev p) ≤ statePathMeasure κ i Set.univ :=
    measure_mono (Set.subset_univ _)
  rw [measure_univ] at hle
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Row-sum summability `Summable (fun n ↦ ∑ j, upperHitProb κ n a i j)`. -/
theorem summable_sum_upperHitProb (κ : E → PMF (ℕ × E)) (a : ℕ) (i : E) :
    Summable fun n : ℕ ↦ ∑ j : E, upperHitProb κ n a i j :=
  summable_of_sum_range_le (fun n ↦ Finset.sum_nonneg fun j _ ↦ upperHitProb_nonneg κ n a i j)
    (sum_range_upperHitProb_le_one κ a · i)

/-- Total hitting probability bound `∑' n, ∑ j, upperHitProb κ n a i j ≤ 1`. -/
theorem tsum_sum_upperHitProb_le_one (κ : E → PMF (ℕ × E)) (a : ℕ) (i : E) :
    (∑' n : ℕ, ∑ j : E, upperHitProb κ n a i j) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun n ↦ Finset.sum_nonneg fun j _ ↦ upperHitProb_nonneg κ n a i j)
    (sum_range_upperHitProb_le_one κ a · i)

/-- Upper hitting-time generating matrix `G_v(a) = ∑_{n=0}^∞ v^n ℙ(τ^+_a = n, J_n)` for `a : ℕ`. -/
noncomputable def upperHitTransform (κ : E → PMF (ℕ × E)) (v : ℝ) (a : ℕ) : Matrix E E ℝ :=
  fun i j ↦ ∑' n : ℕ, v ^ n * upperHitProb κ n a i j

/-- Unfolding identity for `upperHitTransform`. -/
theorem upperHitTransform_def (κ : E → PMF (ℕ × E)) (v : ℝ) (a : ℕ) :
    upperHitTransform κ v a = fun i j ↦ ∑' n : ℕ, v ^ n * upperHitProb κ n a i j := rfl

/-- Entry evaluation for `upperHitTransform`. -/
@[simp, grind =]
theorem upperHitTransform_apply (κ : E → PMF (ℕ × E)) (v : ℝ) (a : ℕ) (i j : E) :
    upperHitTransform κ v a i j = ∑' n : ℕ, v ^ n * upperHitProb κ n a i j := rfl

/-- Fundamental right Lundberg matrix `G_v := G_v(1)`. -/
noncomputable def lundbergG (κ : E → PMF (ℕ × E)) (v : ℝ) : Matrix E E ℝ :=
  upperHitTransform κ v 1

/-- Unfolding identity for `lundbergG`. -/
theorem lundbergG_def (κ : E → PMF (ℕ × E)) (v : ℝ) :
    lundbergG κ v = upperHitTransform κ v 1 := rfl

/-- Entry evaluation for `lundbergG`. -/
@[simp, grind =]
theorem lundbergG_apply (κ : E → PMF (ℕ × E)) (v : ℝ) (i j : E) :
    lundbergG κ v i j = ∑' n : ℕ, v ^ n * upperHitProb κ n 1 i j := rfl

/-- At `a = 0`, `G_v(0) = I` for every `v : ℝ`. -/
@[simp]
theorem upperHitTransform_zero_right [DecidableEq E] (κ : E → PMF (ℕ × E)) (v : ℝ) :
    upperHitTransform κ v 0 = 1 := by
  ext i j; simp_rw [upperHitTransform_apply, upperHitProb_zero_right]
  rw [tsum_eq_single 0]; · simp
  intro n hn; simp [hn]

/-- At `v = 0`, `G_0 = 0`. -/
@[simp]
theorem lundbergG_zero (κ : E → PMF (ℕ × E)) :
    lundbergG κ 0 = 0 := by
  ext i j; rw [lundbergG_apply]
  have h0 : ∀ n : ℕ, (0 : ℝ) ^ n * upperHitProb κ n 1 i j = 0 := fun n ↦ by
    cases n with
    | zero => rw [congrFun₂ (upperHitProb_eq_zero_of_lt κ Nat.zero_lt_one) i j]; simp
    | succ n => simp
  simp_rw [h0]; simp

/-- Entrywise summability of `n ↦ v ^ n * upperHitProb κ n a i j` for `v ∈ [0, 1]`. -/
theorem summable_upperHitProb_mul_pow (κ : E → PMF (ℕ × E)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) (i j : E) :
    Summable fun n : ℕ ↦ v ^ n * upperHitProb κ n a i j := by
  refine Summable.of_norm_bounded (summable_sum_upperHitProb κ a i) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hv.1 n),
    abs_of_nonneg (upperHitProb_nonneg κ n a i j)]
  exact (mul_le_of_le_one_left (upperHitProb_nonneg κ n a i j) (pow_le_one₀ hv.1 hv.2)).trans
    (Finset.single_le_sum (fun l _ ↦ upperHitProb_nonneg κ n a i l) (Finset.mem_univ j))

/-- Entrywise nonnegativity of `upperHitTransform κ v a` for `v ∈ [0, 1]`. -/
theorem upperHitTransform_nonneg (κ : E → PMF (ℕ × E)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) (i j : E) :
    0 ≤ upperHitTransform κ v a i j :=
  tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hv.1 n) (upperHitProb_nonneg κ n a i j)

/-- Row-sum sub-stochasticity `∑ j, G_v(a)_{i, j} ≤ 1` for `v ∈ [0, 1]`. -/
theorem sum_upperHitTransform_le_one (κ : E → PMF (ℕ × E)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) (i : E) :
    ∑ j : E, upperHitTransform κ v a i j ≤ 1 := by
  simp_rw [upperHitTransform_apply]
  rw [← Summable.tsum_finsetSum fun j _ ↦ summable_upperHitProb_mul_pow κ hv a i j]
  refine (Summable.tsum_le_tsum (fun n ↦ ?_)
    (summable_sum fun j _ ↦ summable_upperHitProb_mul_pow κ hv a i j)
    (summable_sum_upperHitProb κ a i)).trans (tsum_sum_upperHitProb_le_one κ a i)
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_of_le_one_left (upperHitProb_nonneg κ n a i j) (pow_le_one₀ hv.1 hv.2)

/-- For every `v ∈ [0, 1]` and `a : ℕ`, `upperHitTransform κ v a` is row-substochastic. -/
theorem isRowSubstochastic_upperHitTransform (κ : E → PMF (ℕ × E)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) :
    (upperHitTransform κ v a).IsRowSubstochastic :=
  ⟨upperHitTransform_nonneg κ hv a, sum_upperHitTransform_le_one κ hv a⟩

/-- For every `v ∈ [0, 1]`, `lundbergG κ v` is row-substochastic. -/
theorem isRowSubstochastic_lundbergG (κ : E → PMF (ℕ × E)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (lundbergG κ v).IsRowSubstochastic :=
  isRowSubstochastic_upperHitTransform κ hv 1

/-- Multiplicative semigroup law `G_v(a + b) = G_v(a) G_v(b)` for `v ∈ [0, 1]`. -/
theorem upperHitTransform_add (κ : E → PMF (ℕ × E)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (a b : ℕ) :
    upperHitTransform κ v (a + b) = upperHitTransform κ v a * upperHitTransform κ v b := by
  ext i j
  have hterm : ∀ l : E, HasSum
      (fun n : ℕ ↦ v ^ n * ∑ k ∈ Finset.range (n + 1),
        upperHitProb κ k a i l * upperHitProb κ (n - k) b l j)
      (upperHitTransform κ v a i l * upperHitTransform κ v b l j) := fun l ↦ by
    have hf := (summable_upperHitProb_mul_pow κ hv a i l).norm
    have hg := (summable_upperHitProb_mul_pow κ hv b l j).norm
    refine (hasSum_sum_range_mul_of_summable_norm hf hg).congr_fun fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    symm
    calc (v ^ k * upperHitProb κ k a i l) * (v ^ (n - k) * upperHitProb κ (n - k) b l j)
        = (v ^ k * v ^ (n - k)) * (upperHitProb κ k a i l * upperHitProb κ (n - k) b l j) := by
          ring
      _ = v ^ n * (upperHitProb κ k a i l * upperHitProb κ (n - k) b l j) := by
          rw [← pow_add, Nat.add_sub_cancel' hkle]
  rw [Matrix.mul_apply, ← (hasSum_sum (s := Finset.univ) fun l _ ↦ hterm l).tsum_eq,
    upperHitTransform_apply]
  refine tsum_congr fun n ↦ ?_
  rw [← Finset.mul_sum, upperHitProb_add, Matrix.sum_apply]; congr 1
  simp_rw [Matrix.mul_apply]; exact Finset.sum_comm

/-- **Exponential structure of the upper hitting transform**: `G_v(a) = G_v^a` for all `v ∈ [0, 1]`
and `a : ℕ`. -/
theorem upperHitTransform_eq_lundbergG_pow [DecidableEq E] (κ : E → PMF (ℕ × E)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) :
    upperHitTransform κ v a = lundbergG κ v ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [upperHitTransform_add κ hv a 1, ih, lundbergG, pow_succ]

/-- **Lundberg's right fundamental equation (`G_v = v • Λ̂^←(G_v)`)**: for all `v ∈ [0, 1]`, the
upper hitting transform `lundbergG κ v` satisfies the right matrix power-series fixed-point
equation. -/
theorem lundbergG_eq_smul_rightGenMat [DecidableEq E] (κ : E → PMF (ℕ × E)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    lundbergG κ v = v • rightGenMat κ (lundbergG κ v) := by
  ext i j
  let F : ℕ → ℕ → ℝ := fun n m ↦ v * (v ^ n * (claimMat κ m * upperHitProb κ n m) i j)
  have hF_nn : ∀ n m, 0 ≤ F n m := fun n m ↦ by
    refine mul_nonneg hv.1 (mul_nonneg (pow_nonneg hv.1 n) ?_)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦
      mul_nonneg (claimMat_nonneg κ m i l) (upperHitProb_nonneg κ n m l j)
  have hF_row : ∀ n : ℕ, HasSum (F n) (v ^ (n + 1) * upperHitProb κ (n + 1) 1 i j) := fun n ↦ by
    have hvanish : ∀ m ∉ Finset.range (n + 1), F n m = 0 := fun m hm ↦ by
      have hlt : n < m := by simp only [Finset.mem_range, not_lt] at hm; omega
      simp [F, upperHitProb_eq_zero_of_lt κ hlt]
    rw [pow_succ', mul_assoc, upperHitProb_succ_one, Matrix.sum_apply, Finset.mul_sum,
      Finset.mul_sum]
    exact hasSum_sum_of_ne_finset_zero hvanish
  have hF_col : ∀ m : ℕ, HasSum (fun n ↦ F n m)
      (v * (claimMat κ m * lundbergG κ v ^ m) i j) := fun m ↦ by
    rw [← upperHitTransform_eq_lundbergG_pow κ hv m, Matrix.mul_apply, Finset.mul_sum]
    have hterm : ∀ l : E, HasSum
        (fun n ↦ v * (v ^ n * (claimMat κ m i l * upperHitProb κ n m l j)))
        (v * (claimMat κ m i l * upperHitTransform κ v m l j)) := fun l ↦
      (((summable_upperHitProb_mul_pow κ hv m l j).hasSum.mul_left
        (claimMat κ m i l)).mul_left v).congr_fun fun n ↦ by ring
    exact (hasSum_sum (s := Finset.univ) fun l _ ↦ hterm l).congr_fun fun n ↦ by
      simp only [F, Matrix.mul_apply, Finset.mul_sum]
  have hsum_rows : Summable fun n : ℕ ↦ v ^ (n + 1) * upperHitProb κ (n + 1) 1 i j :=
    (summable_nat_add_iff 1).mpr (summable_upperHitProb_mul_pow κ hv 1 i j)
  have hsum_cols : Summable fun m : ℕ ↦ v * (claimMat κ m * lundbergG κ v ^ m) i j :=
    (summable_rightGenMat_of_isRowSubstochastic κ
      (isRowSubstochastic_lundbergG κ hv) i j).mul_left v
  have hcomm_enn :
      ENNReal.ofReal (∑' n : ℕ, v ^ (n + 1) * upperHitProb κ (n + 1) 1 i j) =
        ENNReal.ofReal (∑' m : ℕ, v * (claimMat κ m * lundbergG κ v ^ m) i j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (pow_nonneg hv.1 (n + 1)) (upperHitProb_nonneg κ (n + 1) 1 i j))
        hsum_rows,
      ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ by rw [← (hF_col m).tsum_eq]; exact tsum_nonneg fun n ↦ hF_nn n m) hsum_cols]
    have h1 : ∀ n, ENNReal.ofReal (v ^ (n + 1) * upperHitProb κ (n + 1) 1 i j) =
        ∑' m, ENNReal.ofReal (F n m) := fun n ↦ by
      rw [← (hF_row n).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hF_nn n) (hF_row n).summable]
    have h2 : ∀ m, ENNReal.ofReal (v * (claimMat κ m * lundbergG κ v ^ m) i j) =
        ∑' n, ENNReal.ofReal (F n m) := fun m ↦ by
      rw [← (hF_col m).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hF_nn n m) (hF_col m).summable]
    simp_rw [h1, h2]; exact tsum_comm
  have hcomm_real :
      (∑' n : ℕ, v ^ (n + 1) * upperHitProb κ (n + 1) 1 i j) =
        ∑' m : ℕ, v * (claimMat κ m * lundbergG κ v ^ m) i j := by
    have hl_nn : 0 ≤ ∑' n : ℕ, v ^ (n + 1) * upperHitProb κ (n + 1) 1 i j :=
      tsum_nonneg fun n ↦
        mul_nonneg (pow_nonneg hv.1 (n + 1)) (upperHitProb_nonneg κ (n + 1) 1 i j)
    have hr_nn : 0 ≤ ∑' m : ℕ, v * (claimMat κ m * lundbergG κ v ^ m) i j :=
      tsum_nonneg fun m ↦ by rw [← (hF_col m).tsum_eq]; exact tsum_nonneg fun n ↦ hF_nn n m
    rw [← ENNReal.toReal_ofReal hl_nn, hcomm_enn, ENNReal.toReal_ofReal hr_nn]
  rw [lundbergG_apply, (summable_upperHitProb_mul_pow κ hv 1 i j).tsum_eq_zero_add,
    upperHitProb_eq_zero_of_lt κ Nat.zero_lt_one, Matrix.zero_apply, mul_zero, zero_add,
    hcomm_real, tsum_mul_left, Matrix.smul_apply, smul_eq_mul, rightGenMat_apply]

/-- Entrywise `HasSum` expansion `∑_{m=0}^∞ v (Λ(m) G_v^m)_{i, j} = (G_v)_{i, j}` for
`v ∈ [0, 1]`. -/
theorem hasSum_lundbergG_apply [DecidableEq E] (κ : E → PMF (ℕ × E)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (i j : E) :
    HasSum (fun m : ℕ ↦ v * (claimMat κ m * lundbergG κ v ^ m) i j) (lundbergG κ v i j) := by
  have hs := ((summable_rightGenMat_of_isRowSubstochastic κ
    (isRowSubstochastic_lundbergG κ hv) i j).hasSum).mul_left v
  rw [← rightGenMat_apply] at hs
  have heq : v * rightGenMat κ (lundbergG κ v) i j = lundbergG κ v i j := by
    simpa [Matrix.smul_apply, smul_eq_mul] using
      (congrFun₂ (lundbergG_eq_smul_rightGenMat κ hv) i j).symm
  rwa [heq] at hs

/-- Matrix-level `HasSum` expansion `∑_{m=0}^∞ v • (Λ(m) G_v^m) = G_v` for `v ∈ [0, 1]`. -/
theorem hasSum_lundbergG [DecidableEq E] (κ : E → PMF (ℕ × E)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ v • (claimMat κ m * lundbergG κ v ^ m)) (lundbergG κ v) :=
  Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul] using hasSum_lundbergG_apply κ hv i j

end UpperHitAndLundberg

section TwoStateWitness

/-- Explicit weight function on `ℕ × Fin 2` giving `Λ(0) = [[1/2, 1/4], [1/4, 1/2]]` and
`Λ(1) = [[1/8, 1/8], [1/8, 1/8]]`. -/
noncomputable def twoStateWeights (i : Fin 2) : ℕ × Fin 2 → ℝ≥0∞
  | (0, j) => ENNReal.ofReal (if i = j then 1 / 2 else 1 / 4)
  | (1, _) => ENNReal.ofReal (1 / 8)
  | (_ + 2, _) => 0

/-- `twoStateWeights i` sums to `1` over `ℕ × Fin 2`. -/
theorem hasSum_twoStateWeights (i : Fin 2) : HasSum (twoStateWeights i) 1 := by
  let S : Finset (ℕ × Fin 2) := Finset.range 2 ×ˢ Finset.univ
  have hvanish : ∀ p ∉ S, twoStateWeights i p = 0 := by
    rintro ⟨m, j⟩ hp
    rcases m with _ | _ | _
    · exact absurd (Finset.mem_product.mpr ⟨Finset.mem_range.mpr Nat.zero_lt_two,
        Finset.mem_univ j⟩) hp
    · exact absurd (Finset.mem_product.mpr ⟨Finset.mem_range.mpr one_lt_two,
        Finset.mem_univ j⟩) hp
    · rfl
  have hsum : ∑ p ∈ S, twoStateWeights i p = 1 := by
    rw [Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_one]
    fin_cases i <;>
      simp only [Fin.sum_univ_two, Fin.isValue, twoStateWeights] <;>
      norm_num <;>
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;>
      norm_num
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hvanish

/-- Concrete two-state modulated claim kernel `κ : Fin 2 → PMF (ℕ × Fin 2)` with positive
invertible `Λ(0)` and nontrivial positive claims. -/
noncomputable def twoStateClaimLaw (i : Fin 2) : PMF (ℕ × Fin 2) :=
  ⟨twoStateWeights i, by exact hasSum_twoStateWeights i⟩

@[simp]
private lemma twoStateClaimLaw_apply (i : Fin 2) (p : ℕ × Fin 2) :
    twoStateClaimLaw i p = twoStateWeights i p := rfl

/-- Joint non-vacuity witness on `Fin 2`: `twoStateClaimLaw` satisfies
`∀ i j, 0 < claimMat _ 0 i j`, `IsUnit (claimMat _ 0)`, nontrivial positive claims
`0 < claimMat _ 1 0 0`, ergodicity, unique stationary distribution, and Lundberg's equation. -/
theorem twoStateClaimLaw_properties :
    (∀ i j : Fin 2, 0 < claimMat twoStateClaimLaw 0 i j) ∧
      IsUnit (claimMat twoStateClaimLaw 0) ∧
      0 < claimMat twoStateClaimLaw 1 0 0 ∧
      PaperLib.Matrix.IsErgodicChain (fun _ ↦ transMat twoStateClaimLaw) ∧
      (∃! π : PMF (Fin 2), IsStationary twoStateClaimLaw π) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1,
        lundbergG twoStateClaimLaw v =
          v • rightGenMat twoStateClaimLaw (lundbergG twoStateClaimLaw v) := by
  have hmat0 : claimMat twoStateClaimLaw 0 =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![1 / 4, 1 / 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [claimMat_apply, twoStateClaimLaw_apply,
      twoStateWeights, Matrix.of_apply, Matrix.cons_val'] <;> norm_num
  have hpos : ∀ i j : Fin 2, 0 < claimMat twoStateClaimLaw 0 i j := by
    rw [hmat0]; intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hunit : IsUnit (claimMat twoStateClaimLaw 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hmat0, Matrix.det_fin_two_of]; norm_num
  have hc1 : 0 < claimMat twoStateClaimLaw 1 0 0 := by
    simp only [claimMat_apply, twoStateClaimLaw_apply, twoStateWeights]; norm_num
  exact ⟨hpos, hunit, hc1, isErgodicChain_const_transMat hpos,
    existsUnique_stationary_pmf hpos, fun _ hv ↦ lundbergG_eq_smul_rightGenMat twoStateClaimLaw hv⟩

end TwoStateWitness

end Papers.arxiv_2507_16448
