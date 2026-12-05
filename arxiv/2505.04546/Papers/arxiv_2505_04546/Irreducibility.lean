module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Chen, Xianping Guo, Xin Guo, Junyu
   Zhang, "Algorithms for zero-sum stochastic games with the risk-sensitive average criterion",
   arXiv:2505.04546, https://arxiv.org/abs/2505.04546. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2505_04546.Model

/-!
# Irreducibility Condition, Irreducibility Coefficient, and Avoidance Probabilities

This module formalizes Assumption 3.1 (the irreducibility condition across deterministic
stationary policy pairs), Definition 3.2 (the first return time $\tau_j$ and irreducibility
coefficient $\gamma$), the $k$-step avoidance probabilities $V_k^j(i)$, Proposition 3.2 (the
exact identity $\gamma = 1 - \max_{(i,j) \in E^2} V_{|E|}^j(i)$ via backward-inductive Markov
attainment and the equivalence between Assumption 3.1 and $\gamma > 0$), and Remark 3.1.

## Main declarations

* `Papers.arxiv_2505_04546.IsIrreducibleGame`,
  `Papers.arxiv_2505_04546.isIrreducibleGame_iff_exists_pow_pos`,
  `Papers.arxiv_2505_04546.isIrreducibleGame_iff_exists_prob_pos`,
  `Papers.arxiv_2505_04546.IsIrreducibleGame.stationaryTransMatrix_isIrreducible`: Assumption 3.1
  and its matrix-power, trajectory-probability, and randomized-stationary characterizations.
* `Papers.arxiv_2505_04546.firstReturnTime`,
  `Papers.arxiv_2505_04546.irreducibilityCoeff`: first return time $\tau_j$ and irreducibility
  coefficient $\gamma$ (Definition 3.2).
* `Papers.arxiv_2505_04546.avoidanceProb`: $k$-step avoidance probability $V_k^j(i)$.
* `Papers.arxiv_2505_04546.one_sub_avoidanceProb_le_prob_firstReturnTime_le`,
  `Papers.arxiv_2505_04546.exists_markovPolicy_prob_gt_firstReturnTime_eq_avoidanceProb`,
  `Papers.arxiv_2505_04546.irreducibilityCoeff_eq_one_sub_max_avoidanceProb`,
  `Papers.arxiv_2505_04546.isIrreducibleGame_iff_irreducibilityCoeff_pos`,
  `Papers.arxiv_2505_04546.isIrreducibleGame_iff_max_avoidanceProb_lt_one`: Proposition 3.2 and
  Remark 3.1.

## Source correspondence

* Assumption `\label{ir-ass}` (Section 3): `IsIrreducibleGame`.
* Definition `\label{defn-ir-coeff}` and Equation `\label{gamma}` (Section 3):
  `firstReturnTime`, `irreducibilityCoeff`.
* Equation `\label{Vxy}` and Proposition `\label{prop-N}` (Section 3): `avoidanceProb`,
  `irreducibilityCoeff_eq_one_sub_max_avoidanceProb`,
  `isIrreducibleGame_iff_irreducibilityCoeff_pos`.
* Remark `\label{rem-ass}` (Section 3): `isIrreducibleGame_iff_max_avoidanceProb_lt_one`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2505_04546

/-! ### Assumption 3.1: Irreducibility condition -/

section IrreducibilityCondition

variable {E A B : Type*} [Fintype E]

/-- Assumption 3.1 (Irreducibility condition): for every pair of deterministic stationary
policies `(f, g) ∈ Π₁^{sd} × Π₂^{sd}`, the induced Markov chain transition matrix `P^{f,g}` is
irreducible. -/
def IsIrreducibleGame (G : RiskSensitiveGame E A B) : Prop :=
  ∀ (f : DetStationaryPolicy1 G) (g : DetStationaryPolicy2 G),
    (stationaryTransMatrix G f.toStationaryPolicy1 g.toStationaryPolicy2).IsIrreducible

lemma isIrreducibleGame_def (G : RiskSensitiveGame E A B) :
    IsIrreducibleGame G =
      ∀ (f : DetStationaryPolicy1 G) (g : DetStationaryPolicy2 G),
        (stationaryTransMatrix G f.toStationaryPolicy1 g.toStationaryPolicy2).IsIrreducible := by
  unfold IsIrreducibleGame
  rfl

/-- Matrix-power characterization of Assumption 3.1: under every deterministic stationary policy
pair `(f, g)` and for all states `i, j ∈ E`, there exists `k > 0` with `(P^{f,g})^k(i, j) > 0`. -/
theorem isIrreducibleGame_iff_exists_pow_pos [DecidableEq E] (G : RiskSensitiveGame E A B) :
    IsIrreducibleGame G ↔
      ∀ (f : DetStationaryPolicy1 G) (g : DetStationaryPolicy2 G) (i j : E),
        ∃ k > 0,
          0 < ((stationaryTransMatrix G f.toStationaryPolicy1 g.toStationaryPolicy2) ^ k) i j := by
  simp only [IsIrreducibleGame]
  refine forall₂_congr fun f g ↦ ?_
  exact Matrix.isIrreducible_iff_exists_pow_pos (stationaryTransMatrix_nonneg G _ _)

/-- Trajectory-law characterization of Assumption 3.1: under every deterministic stationary policy
pair `(f, g)` and for all states `i, j ∈ E`, there exists `k > 0` with `ℙ_i^{f,g}(X_k = j) > 0`. -/
theorem isIrreducibleGame_iff_exists_prob_pos [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (G : RiskSensitiveGame E A B) :
    IsIrreducibleGame G ↔
      ∀ (f : DetStationaryPolicy1 G) (g : DetStationaryPolicy2 G) (i j : E),
        ∃ k > 0, 0 < (pathLaw G i f.toPolicy1 g.toPolicy2).real {ω | stateAt k ω = j} := by
  classical
  rw [isIrreducibleGame_iff_exists_pow_pos]
  refine forall₂_congr fun f g ↦ forall₂_congr fun i j ↦
    exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  change 0 < ((stationaryTransMatrix G f.toStationaryPolicy1 g.toStationaryPolicy2) ^ k) i j ↔
    0 < (pathLaw G i f.toStationaryPolicy1.toPolicy1 g.toStationaryPolicy2.toPolicy2).real
      {ω | stateAt k ω = j}
  rw [stateAt_prob_eq_stationaryTransMatrix_pow]

private lemma exists_mem_pos_of_isProbDistOn {α : Type*} {s : Finset α} {μ : α → ℝ}
    (hμ : IsProbDistOn s μ) : ∃ a ∈ s, 0 < μ a := by
  by_contra hno
  push Not at hno
  have hle : ∑ a ∈ s, μ a ≤ 0 := Finset.sum_nonpos hno
  linarith [hμ.sum_mem_eq_one]

private lemma matrix_pow_nonneg [DecidableEq E] {P : Matrix E E ℝ}
    (hP : ∀ i j, 0 ≤ P i j) : ∀ (k : ℕ) (i j : E), 0 ≤ (P ^ k) i j
  | 0, i, j => by
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | k + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (matrix_pow_nonneg hP k i r) (hP r j)

private lemma entrywise_le_pow [DecidableEq E] {P Q : Matrix E E ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ i j, c * P i j ≤ Q i j) :
    ∀ (k : ℕ) (i j : E), c ^ k * (P ^ k) i j ≤ (Q ^ k) i j
  | 0, i, j => by
      simp only [pow_zero, one_mul, Matrix.one_apply]
      split_ifs <;> linarith
  | k + 1, i, j => by
      rw [pow_succ P k, pow_succ Q k, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have h1 : 0 ≤ c ^ k * (P ^ k) i r :=
        mul_nonneg (pow_nonneg hc k) (matrix_pow_nonneg hP k i r)
      have h2 : 0 ≤ c * P r j := mul_nonneg hc (hP r j)
      calc
        c ^ (k + 1) * ((P ^ k) i r * P r j)
          = (c ^ k * (P ^ k) i r) * (c * P r j) := by rw [pow_succ]; ring
        _ ≤ (Q ^ k) i r * Q r j :=
            mul_le_mul (entrywise_le_pow hP hc hle k i r) (hle r j) h2 (h1.trans
              (entrywise_le_pow hP hc hle k i r))

/-- Under Assumption 3.1, the transition matrix `P^{φ,ψ}` induced by any randomized stationary
policy pair `(φ, ψ) ∈ Π₁^s × Π₂^s` is irreducible. -/
theorem IsIrreducibleGame.stationaryTransMatrix_isIrreducible {G : RiskSensitiveGame E A B}
    (hirr : IsIrreducibleGame G) (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G) :
    (stationaryTransMatrix G φ ψ).IsIrreducible := by
  classical
  rw [Matrix.isIrreducible_iff_exists_pow_pos (stationaryTransMatrix_nonneg G φ ψ)]
  intro i j
  have : Nonempty E := ⟨i⟩
  choose actA hactA_mem hactA_pos using
    fun s : E ↦ exists_mem_pos_of_isProbDistOn (φ.isProbDistOn s)
  choose actB hactB_mem hactB_pos using
    fun s : E ↦ exists_mem_pos_of_isProbDistOn (ψ.isProbDistOn s)
  let f : DetStationaryPolicy1 G := ⟨actA, hactA_mem⟩
  let g : DetStationaryPolicy2 G := ⟨actB, hactB_mem⟩
  let c1 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun s : E ↦ φ.kernel s (f.act s)
  let c2 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun s : E ↦ ψ.kernel s (g.act s)
  have hc1 : 0 < c1 := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hactA_pos s
  have hc2 : 0 < c2 := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hactB_pos s
  let c : ℝ := c1 * c2
  have hc : 0 < c := mul_pos hc1 hc2
  have hle : ∀ u v : E,
      c * stationaryTransMatrix G f.toStationaryPolicy1 g.toStationaryPolicy2 u v ≤
        stationaryTransMatrix G φ ψ u v := fun u v ↦ by
    rw [stationaryTransMatrix_det_apply, stationaryTransMatrix_apply]
    have hc_le : c ≤ φ.kernel u (f.act u) * ψ.kernel u (g.act u) :=
      mul_le_mul (Finset.inf'_le _ (Finset.mem_univ u)) (Finset.inf'_le _ (Finset.mem_univ u))
        hc2.le ((φ.isProbDistOn u).nonneg _)
    calc
      c * G.transProb u (f.act u) (g.act u) v
        ≤ φ.kernel u (f.act u) * ψ.kernel u (g.act u) * G.transProb u (f.act u) (g.act u) v :=
          mul_le_mul_of_nonneg_right hc_le
            (G.transProb_nonneg u (f.act u) (f.act_mem u) (g.act u) (g.act_mem u) v)
      _ ≤ ∑ b ∈ G.admB u, φ.kernel u (f.act u) * ψ.kernel u b * G.transProb u (f.act u) b v :=
          Finset.single_le_sum (fun b hb ↦ mul_nonneg
            (mul_nonneg ((φ.isProbDistOn u).nonneg _) ((ψ.isProbDistOn u).nonneg b))
            (G.transProb_nonneg u (f.act u) (f.act_mem u) b hb v)) (g.act_mem u)
      _ ≤ ∑ a ∈ G.admA u, ∑ b ∈ G.admB u, φ.kernel u a * ψ.kernel u b * G.transProb u a b v :=
          Finset.single_le_sum (fun a ha ↦ Finset.sum_nonneg fun b hb ↦ mul_nonneg
            (mul_nonneg ((φ.isProbDistOn u).nonneg a) ((ψ.isProbDistOn u).nonneg b))
            (G.transProb_nonneg u a ha b hb v)) (f.act_mem u)
  obtain ⟨k, hk_pos, hpow_pos⟩ := (isIrreducibleGame_iff_exists_pow_pos G).mp hirr f g i j
  refine ⟨k, hk_pos, ?_⟩
  exact (mul_pos (pow_pos hc k) hpow_pos).trans_le
    (entrywise_le_pow (stationaryTransMatrix_nonneg G _ _) hc.le hle k i j)

end IrreducibilityCondition

/-! ### First return time and irreducibility coefficient (Definition 3.2) -/

section FirstReturnAndCoeff

variable {E A B : Type*}

/-- First return time $\tau_j(\omega) = \inf \{m > 0 \mid X_m(\omega) = j\} \in \mathbb{N} \cup
\{\infty\}$ to state $j \in E$ along trajectory $\omega$. -/
noncomputable def firstReturnTime (j : E) (ω : Trajectory E A B) : ℕ∞ :=
  sInf {(n : ℕ∞) | ∃ m : ℕ, 0 < m ∧ n = m ∧ stateAt m ω = j}

lemma firstReturnTime_def (j : E) (ω : Trajectory E A B) :
    firstReturnTime j ω = sInf {(n : ℕ∞) | ∃ m : ℕ, 0 < m ∧ n = m ∧ stateAt m ω = j} := by
  unfold firstReturnTime
  rfl

@[simp, grind =]
lemma firstReturnTime_le_natCast_iff {j : E} {ω : Trajectory E A B} {k : ℕ} :
    firstReturnTime j ω ≤ (k : ℕ∞) ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ stateAt m ω = j := by
  rw [firstReturnTime_def]
  refine ⟨fun hle ↦ ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤
        sInf {(n : ℕ∞) | ∃ m : ℕ, 0 < m ∧ n = m ∧ stateAt m ω = j} := by
      refine le_sInf ?_
      rintro n ⟨m, hm0, rfl, hsm⟩
      have hgt : k < m := lt_of_not_ge fun hmk ↦ hno m hm0 hmk hsm
      exact Nat.cast_le.mpr hgt
    have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self k)
    exact not_lt_of_ge (hge.trans hle) hlt
  · rintro ⟨m, hm1, hmk, hsm⟩
    have hmem : (m : ℕ∞) ∈ {(n : ℕ∞) | ∃ r : ℕ, 0 < r ∧ n = r ∧ stateAt r ω = j} :=
      ⟨m, hm1, rfl, hsm⟩
    exact (sInf_le hmem).trans (Nat.cast_le.mpr hmk)

@[simp, grind =]
lemma natCast_lt_firstReturnTime_iff {j : E} {ω : Trajectory E A B} {k : ℕ} :
    (k : ℕ∞) < firstReturnTime j ω ↔ ∀ m : ℕ, 1 ≤ m → m ≤ k → stateAt m ω ≠ j := by
  rw [← not_le, firstReturnTime_le_natCast_iff]
  push Not
  rfl

@[simp]
lemma zero_lt_firstReturnTime (j : E) (ω : Trajectory E A B) :
    (0 : ℕ∞) < firstReturnTime j ω := by
  rw [← Nat.cast_zero, natCast_lt_firstReturnTime_iff]
  intro m hm1 hm0
  omega

lemma measurableSet_firstReturnTime_le [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSpace B] (j : E) (k : ℕ) :
    MeasurableSet {ω : Trajectory E A B | firstReturnTime j ω ≤ (k : ℕ∞)} := by
  have heq : {ω : Trajectory E A B | firstReturnTime j ω ≤ (k : ℕ∞)} =
      ⋃ m ∈ Finset.Icc 1 k, {ω | stateAt m ω = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstReturnTime_le_natCast_iff, Set.mem_iUnion,
      Finset.mem_Icc, exists_prop, and_assoc]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun m _ ↦ measurableSet_stateAt_eq m j

lemma measurableSet_natCast_lt_firstReturnTime [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSpace B] (j : E) (k : ℕ) :
    MeasurableSet {ω : Trajectory E A B | (k : ℕ∞) < firstReturnTime j ω} := by
  have heq : {ω : Trajectory E A B | (k : ℕ∞) < firstReturnTime j ω} =
      {ω : Trajectory E A B | firstReturnTime j ω ≤ (k : ℕ∞)}ᶜ := by
    ext ω; simp
  rw [heq]
  exact (measurableSet_firstReturnTime_le j k).compl

lemma prob_firstReturnTime_le_add_prob_lt_eq_one [Fintype E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (G : RiskSensitiveGame E A B) (i j : E) (π : Policy1 G) (σ : Policy2 G) (k : ℕ) :
    (pathLaw G i π σ).real {ω | firstReturnTime j ω ≤ (k : ℕ∞)} +
      (pathLaw G i π σ).real {ω | (k : ℕ∞) < firstReturnTime j ω} = 1 := by
  have hcompl : {ω : Trajectory E A B | (k : ℕ∞) < firstReturnTime j ω} =
      {ω : Trajectory E A B | firstReturnTime j ω ≤ (k : ℕ∞)}ᶜ := by
    ext ω; simp
  rw [hcompl, measureReal_def, measureReal_def,
    measure_compl (measurableSet_firstReturnTime_le j k) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]
  ring

/-- Definition 3.2: the irreducibility coefficient
$\gamma := \min_{(i,j) \in E^2} \inf_{\pi \in \Pi_1} \inf_{\sigma \in \Pi_2}
\mathbb{P}_i^{\pi,\sigma}(\tau_j \le |E|)$. -/
noncomputable def irreducibilityCoeff [Fintype E] [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (G : RiskSensitiveGame E A B) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun ij : E × E ↦
    sInf {p : ℝ | ∃ (π : Policy1 G) (σ : Policy2 G),
      p = (pathLaw G ij.1 π σ).real {ω | firstReturnTime ij.2 ω ≤ (Fintype.card E : ℕ∞)}}

lemma irreducibilityCoeff_def [Fintype E] [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (G : RiskSensitiveGame E A B) :
    irreducibilityCoeff G =
      Finset.univ.inf' Finset.univ_nonempty fun ij : E × E ↦
        sInf {p : ℝ | ∃ (π : Policy1 G) (σ : Policy2 G),
          p = (pathLaw G ij.1 π σ).real {ω | firstReturnTime ij.2 ω ≤ (Fintype.card E : ℕ∞)}} := by
  unfold irreducibilityCoeff
  rfl

private lemma bddBelow_returnProbSet [Fintype E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (G : RiskSensitiveGame E A B) (i j : E) :
    BddBelow {p : ℝ | ∃ (π : Policy1 G) (σ : Policy2 G),
      p = (pathLaw G i π σ).real {ω | firstReturnTime j ω ≤ (Fintype.card E : ℕ∞)}} :=
  ⟨0, by rintro _ ⟨π, σ, rfl⟩; exact measureReal_nonneg⟩

lemma irreducibilityCoeff_le_prob [Fintype E] [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (G : RiskSensitiveGame E A B) (i j : E) (π : Policy1 G) (σ : Policy2 G) :
    irreducibilityCoeff G ≤
      (pathLaw G i π σ).real {ω | firstReturnTime j ω ≤ (Fintype.card E : ℕ∞)} := by
  rw [irreducibilityCoeff_def]
  exact (Finset.inf'_le _ (Finset.mem_univ (i, j))).trans
    (csInf_le (bddBelow_returnProbSet G i j) ⟨π, σ, rfl⟩)

lemma irreducibilityCoeff_nonneg [Fintype E] [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (G : RiskSensitiveGame E A B) :
    0 ≤ irreducibilityCoeff G := by
  rw [irreducibilityCoeff_def, Finset.le_inf'_iff]
  rintro ⟨i, j⟩ _
  refine le_csInf ⟨_, ⟨Classical.arbitrary (Policy1 G), Classical.arbitrary (Policy2 G), rfl⟩⟩ ?_
  rintro _ ⟨π, σ, rfl⟩
  exact measureReal_nonneg

lemma irreducibilityCoeff_le_one [Fintype E] [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (G : RiskSensitiveGame E A B) :
    irreducibilityCoeff G ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty E›
  refine (irreducibilityCoeff_le_prob G i i
    (Classical.arbitrary (Policy1 G)) (Classical.arbitrary (Policy2 G))).trans ?_
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

end FirstReturnAndCoeff

/-! ### Avoidance probabilities $V_k^j(i)$ and Proposition 3.2 -/

section AvoidanceHelper

variable {E A B : Type*}

private def AvoidsState (j : E) : ∀ (k : ℕ), History E A B k → Prop
  | 0, _ => True
  | k + 1, h =>
      AvoidsState j k (fun r : Fin k ↦ h.1 r.castSucc, (h.1 (Fin.last k)).1) ∧ h.2 ≠ j

private lemma avoidsState_snocHistory_iff (j : E) {k : ℕ} (h : History E A B k)
    (a : A) (b : B) (i₁ : E) :
    AvoidsState j (k + 1) (snocHistory h a b i₁) ↔ AvoidsState j k h ∧ i₁ ≠ j := by
  simp only [AvoidsState, snocHistory_fst_last, snocHistory_snd]
  have hprev : (fun r : Fin k ↦ (snocHistory h a b i₁).1 r.castSucc, h.2) = h :=
    Prod.ext (funext fun r ↦ by simp) rfl
  rw [hprev]

private lemma natCast_lt_firstReturnTime_iff_avoidsState (j : E) :
    ∀ (k : ℕ) (ω : Trajectory E A B),
      ((k : ℕ∞) < firstReturnTime j ω) ↔ AvoidsState j k (historyAt k ω)
  | 0, ω => by simp [AvoidsState]
  | k + 1, ω => by
      rw [historyAt_succ, avoidsState_snocHistory_iff,
        ← natCast_lt_firstReturnTime_iff_avoidsState j k ω]
      simp only [natCast_lt_firstReturnTime_iff]
      refine ⟨fun h ↦ ⟨fun m hm1 hmk ↦ h m hm1 (Nat.le_succ_of_le hmk),
        h (k + 1) (Nat.le_add_left 1 k) le_rfl⟩, ?_⟩
      rintro ⟨hk, hlast⟩ m hm1 hmk1
      rcases Nat.of_le_succ hmk1 with hmk | rfl
      · exact hk m hm1 hmk
      · exact hlast

private noncomputable def indAvoid (j : E) (k : ℕ) (h : History E A B k) : ℝ := by
  classical exact if AvoidsState j k h then 1 else 0

private lemma indAvoid_nonneg (j : E) (k : ℕ) (h : History E A B k) : 0 ≤ indAvoid j k h := by
  classical unfold indAvoid; split_ifs <;> norm_num

private lemma indAvoid_snocHistory (j : E) {k : ℕ} (h : History E A B k)
    (a : A) (b : B) (i₁ : E) :
    indAvoid j (k + 1) (snocHistory h a b i₁) =
      indAvoid j k h * (by classical exact if i₁ ≠ j then (1 : ℝ) else 0) := by
  classical
  simp only [indAvoid, avoidsState_snocHistory_iff]
  split_ifs <;> simp_all

end AvoidanceHelper

section AvoidanceAndCharacterization

variable {E A B : Type*} [Fintype E]

/-- Avoidance probability $V_k^j(i)$: maximal probability of avoiding state $j$ for $k$
consecutive steps starting from state $i$. -/
noncomputable def avoidanceProb (G : RiskSensitiveGame E A B) (j : E) : ℕ → E → ℝ
  | 0, _ => 1
  | k + 1, i => by
      classical
      exact (G.admA i ×ˢ G.admB i).sup' ((G.admA_nonempty i).product (G.admB_nonempty i)) fun ab ↦
        ∑ i₁ ∈ Finset.univ.filter (· ≠ j), G.transProb i ab.1 ab.2 i₁ * avoidanceProb G j k i₁

@[simp]
lemma avoidanceProb_zero (G : RiskSensitiveGame E A B) (j i : E) :
    avoidanceProb G j 0 i = 1 := by
  unfold avoidanceProb
  rfl

@[simp]
lemma avoidanceProb_succ [DecidableEq E] (G : RiskSensitiveGame E A B) (j : E) (k : ℕ) (i : E) :
    avoidanceProb G j (k + 1) i =
      (G.admA i ×ˢ G.admB i).sup' ((G.admA_nonempty i).product (G.admB_nonempty i)) fun ab ↦
        ∑ i₁ ∈ Finset.univ.filter (· ≠ j), G.transProb i ab.1 ab.2 i₁ * avoidanceProb G j k i₁ := by
  classical
  rw [avoidanceProb.eq_2]
  convert rfl

lemma avoidanceProb_nonneg (G : RiskSensitiveGame E A B) (j : E) :
    ∀ (k : ℕ) (i : E), 0 ≤ avoidanceProb G j k i
  | 0, _ => by rw [avoidanceProb_zero]; exact zero_le_one
  | k + 1, i => by
      classical
      rw [avoidanceProb_succ]
      obtain ⟨a, ha⟩ := G.admA_nonempty i
      obtain ⟨b, hb⟩ := G.admB_nonempty i
      have hab : (a, b) ∈ G.admA i ×ˢ G.admB i := Finset.mem_product.mpr (And.intro ha hb)
      refine le_trans ?_ (Finset.le_sup' (fun ab : A × B ↦
        ∑ i₁ ∈ Finset.univ.filter (· ≠ j), G.transProb i ab.1 ab.2 i₁ * avoidanceProb G j k i₁) hab)
      exact Finset.sum_nonneg fun i₁ _ ↦
        mul_nonneg (G.transProb_nonneg i a ha b hb i₁) (avoidanceProb_nonneg G j k i₁)

lemma avoidanceProb_le_one (G : RiskSensitiveGame E A B) (j : E) :
    ∀ (k : ℕ) (i : E), avoidanceProb G j k i ≤ 1
  | 0, _ => by rw [avoidanceProb_zero]
  | k + 1, i => by
      classical
      rw [avoidanceProb_succ]
      refine Finset.sup'_le _ _ fun ab hab ↦ ?_
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      calc
        ∑ i₁ ∈ Finset.univ.filter (· ≠ j), G.transProb i ab.1 ab.2 i₁ * avoidanceProb G j k i₁
          ≤ ∑ i₁ ∈ Finset.univ.filter (· ≠ j), G.transProb i ab.1 ab.2 i₁ * 1 :=
            Finset.sum_le_sum fun i₁ _ ↦
              mul_le_mul_of_nonneg_left (avoidanceProb_le_one G j k i₁)
                (G.transProb_nonneg i ab.1 ha ab.2 hb i₁)
        _ ≤ ∑ i₁ : E, G.transProb i ab.1 ab.2 i₁ := by
            simp_rw [mul_one]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i₁ _ _ ↦ G.transProb_nonneg i ab.1 ha ab.2 hb i₁
        _ = 1 := G.transProb_sum_eq_one i ab.1 ha ab.2 hb

lemma avoidanceProb_antitone (G : RiskSensitiveGame E A B) (j : E) :
    ∀ (k : ℕ) (i : E), avoidanceProb G j (k + 1) i ≤ avoidanceProb G j k i
  | 0, i => (avoidanceProb_le_one G j 1 i).trans_eq (avoidanceProb_zero G j i).symm
  | k + 1, i => by
      classical
      rw [avoidanceProb_succ, avoidanceProb_succ]
      refine Finset.sup'_le _ _ fun ab hab ↦ ?_
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      calc
        ∑ i₁ ∈ Finset.univ.filter (· ≠ j),
            G.transProb i ab.1 ab.2 i₁ * avoidanceProb G j (k + 1) i₁
          ≤ ∑ i₁ ∈ Finset.univ.filter (· ≠ j),
              G.transProb i ab.1 ab.2 i₁ * avoidanceProb G j k i₁ :=
            Finset.sum_le_sum fun i₁ _ ↦
              mul_le_mul_of_nonneg_left (avoidanceProb_antitone G j k i₁)
                (G.transProb_nonneg i ab.1 ha ab.2 hb i₁)
        _ ≤ (G.admA i ×ˢ G.admB i).sup' ((G.admA_nonempty i).product (G.admB_nonempty i))
              (fun ab' : A × B ↦ ∑ i₁ ∈ Finset.univ.filter (· ≠ j),
                G.transProb i ab'.1 ab'.2 i₁ * avoidanceProb G j k i₁) :=
            Finset.le_sup' (fun ab' : A × B ↦ ∑ i₁ ∈ Finset.univ.filter (· ≠ j),
              G.transProb i ab'.1 ab'.2 i₁ * avoidanceProb G j k i₁) hab

private lemma exists_action_pair_avoidanceProb_eq [DecidableEq E]
    (G : RiskSensitiveGame E A B) (j : E) (k : ℕ) (i : E) :
    ∃ a ∈ G.admA i, ∃ b ∈ G.admB i,
      avoidanceProb G j (k + 1) i =
        ∑ i₁ ∈ Finset.univ.filter (· ≠ j), G.transProb i a b i₁ * avoidanceProb G j k i₁ := by
  rw [avoidanceProb_succ]
  obtain ⟨⟨a, b⟩, hab, heq⟩ :=
    Finset.exists_mem_eq_sup' ((G.admA_nonempty i).product (G.admB_nonempty i))
      (fun ab : A × B ↦
        ∑ i₁ ∈ Finset.univ.filter (· ≠ j), G.transProb i ab.1 ab.2 i₁ * avoidanceProb G j k i₁)
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  exact ⟨a, ha, b, hb, heq⟩

section AvoidanceFintype

variable [Fintype A] [Fintype B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

private lemma prob_natCast_lt_firstReturnTime_eq_sum
    (G : RiskSensitiveGame E A B) (i j : E) (π : Policy1 G) (σ : Policy2 G) (k : ℕ) :
    (pathLaw G i π σ).real {ω | (k : ℕ∞) < firstReturnTime j ω} =
      ∑ h : History E A B k, (pathLaw G i π σ).real {ω | historyAt k ω = h} * indAvoid j k h := by
  classical
  have h1 :
      ∫ ω, indAvoid j k (historyAt k ω) ∂(pathLaw G i π σ) =
        (pathLaw G i π σ).real {ω | (k : ℕ∞) < firstReturnTime j ω} := by
    have hind : (fun ω : Trajectory E A B ↦ indAvoid j k (historyAt k ω)) =
        {ω : Trajectory E A B | (k : ℕ∞) < firstReturnTime j ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω
      simp only [indAvoid, Set.indicator_apply, Set.mem_ofPred_eq,
        natCast_lt_firstReturnTime_iff_avoidsState]
    rw [hind, integral_indicator_const _ (measurableSet_natCast_lt_firstReturnTime j k),
      smul_eq_mul, mul_one]
  rw [← h1, integral_historyAt_eq_sum]

private lemma avoidance_step_le (G : RiskSensitiveGame E A B) (i j : E)
    (π : Policy1 G) (σ : Policy2 G) (m r : ℕ) :
    ∑ h' : History E A B (m + 1),
        (pathLaw G i π σ).real {ω | historyAt (m + 1) ω = h'} *
          indAvoid j (m + 1) h' * avoidanceProb G j r h'.2 ≤
      ∑ h : History E A B m,
        (pathLaw G i π σ).real {ω | historyAt m ω = h} *
          indAvoid j m h * avoidanceProb G j (r + 1) h.2 := by
  classical
  let e : (History E A B m × A × B × E) ≃ History E A B (m + 1) :=
    { toFun := fun ⟨h, a, b, i₁⟩ ↦ snocHistory h a b i₁
      invFun := fun h' ↦
        let p := h'.1 (Fin.last m)
        ((fun k ↦ h'.1 k.castSucc, p.1), p.2.1, p.2.2, h'.2)
      left_inv := fun ⟨h, a, b, i₁⟩ ↦ by
        simp only [snocHistory_fst_last, snocHistory_snd, Prod.mk.injEq, and_true]
        exact Prod.ext (funext fun k ↦ by simp) rfl
      right_inv := fun h' ↦ snocHistory_eta h' }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hrew : ∀ (a : A) (b : B),
      ∑ i₁ : E,
          (pathLaw G i π σ).real {ω | historyAt (m + 1) ω = e (h, a, b, i₁)} *
            indAvoid j (m + 1) (e (h, a, b, i₁)) * avoidanceProb G j r (e (h, a, b, i₁)).2 =
        ((pathLaw G i π σ).real {ω | historyAt m ω = h} * indAvoid j m h) *
          (π.kernel m h a * σ.kernel m h b *
            ∑ i₁ ∈ Finset.univ.filter (· ≠ j),
              G.transProb h.2 a b i₁ * avoidanceProb G j r i₁) := fun a b ↦ by
    have hterm : ∀ i₁ : E,
        (pathLaw G i π σ).real {ω | historyAt (m + 1) ω = snocHistory h a b i₁} *
          indAvoid j (m + 1) (snocHistory h a b i₁) * avoidanceProb G j r i₁ =
        ((pathLaw G i π σ).real {ω | historyAt m ω = h} * indAvoid j m h) *
          (π.kernel m h a * σ.kernel m h b) *
          (if i₁ ≠ j then G.transProb h.2 a b i₁ * avoidanceProb G j r i₁ else 0) := fun i₁ ↦ by
      rw [historyProb_snoc, indAvoid_snocHistory]
      split_ifs <;> ring
    simp_rw [e, Equiv.coe_fn_mk, snocHistory_snd, hterm, ← Finset.mul_sum,
      ← Finset.sum_filter, mul_assoc]
  simp_rw [hrew, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg measureReal_nonneg (indAvoid_nonneg j m h))
  rw [← Finset.sum_subset (Finset.subset_univ (G.admA h.2))]
  · calc
      ∑ a ∈ G.admA h.2, ∑ b : B,
          π.kernel m h a * σ.kernel m h b *
            ∑ i₁ ∈ Finset.univ.filter (· ≠ j), G.transProb h.2 a b i₁ * avoidanceProb G j r i₁
        = ∑ a ∈ G.admA h.2, ∑ b ∈ G.admB h.2,
            π.kernel m h a * σ.kernel m h b *
              ∑ i₁ ∈ Finset.univ.filter (· ≠ j),
                G.transProb h.2 a b i₁ * avoidanceProb G j r i₁ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_subset (Finset.subset_univ (G.admB h.2))]
          intro b _ hb; simp [(σ.isProbDistOn m h).eq_zero_of_notMem hb]
      _ ≤ ∑ a ∈ G.admA h.2, ∑ b ∈ G.admB h.2,
            π.kernel m h a * σ.kernel m h b * avoidanceProb G j (r + 1) h.2 := by
          refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg ((π.isProbDistOn m h).nonneg a) ((σ.isProbDistOn m h).nonneg b))
          rw [avoidanceProb_succ]
          have hab : (a, b) ∈ G.admA h.2 ×ˢ G.admB h.2 := Finset.mem_product.mpr (And.intro ha hb)
          exact Finset.le_sup' (fun ab : A × B ↦ ∑ i₁ ∈ Finset.univ.filter (· ≠ j),
            G.transProb h.2 ab.1 ab.2 i₁ * avoidanceProb G j r i₁) hab
      _ = avoidanceProb G j (r + 1) h.2 := by
          simp_rw [← Finset.sum_mul]
          have hb1 : ∑ b ∈ G.admB h.2, σ.kernel m h b = 1 :=
            (σ.isProbDistOn m h).sum_mem_eq_one
          have ha1 : ∑ a ∈ G.admA h.2, π.kernel m h a = 1 :=
            (π.isProbDistOn m h).sum_mem_eq_one
          calc
            (∑ a ∈ G.admA h.2, ∑ b ∈ G.admB h.2, π.kernel m h a * σ.kernel m h b) *
                avoidanceProb G j (r + 1) h.2
              = (∑ a ∈ G.admA h.2, π.kernel m h a * ∑ b ∈ G.admB h.2, σ.kernel m h b) *
                  avoidanceProb G j (r + 1) h.2 := by simp_rw [← Finset.mul_sum]
            _ = avoidanceProb G j (r + 1) h.2 := by simp [hb1, ha1]
  · intro a _ ha; simp [(π.isProbDistOn m h).eq_zero_of_notMem ha]

private lemma avoidance_prefix_le
    (G : RiskSensitiveGame E A B) (i j : E) (π : Policy1 G) (σ : Policy2 G) (k : ℕ) :
    ∀ r ≤ k,
      ∑ h : History E A B r,
          (pathLaw G i π σ).real {ω | historyAt r ω = h} *
            indAvoid j r h * avoidanceProb G j (k - r) h.2 ≤
        ∑ h₀ : History E A B 0,
          (pathLaw G i π σ).real {ω | historyAt 0 ω = h₀} *
            indAvoid j 0 h₀ * avoidanceProb G j k h₀.2
  | 0, _ => le_rfl
  | r + 1, hr => by
      have hsub : k - r = (k - (r + 1)) + 1 := by omega
      calc
        ∑ h' : History E A B (r + 1),
            (pathLaw G i π σ).real {ω | historyAt (r + 1) ω = h'} *
              indAvoid j (r + 1) h' * avoidanceProb G j (k - (r + 1)) h'.2
          ≤ ∑ h : History E A B r,
              (pathLaw G i π σ).real {ω | historyAt r ω = h} *
                indAvoid j r h * avoidanceProb G j ((k - (r + 1)) + 1) h.2 :=
            avoidance_step_le G i j π σ r (k - (r + 1))
        _ = ∑ h : History E A B r,
              (pathLaw G i π σ).real {ω | historyAt r ω = h} *
                indAvoid j r h * avoidanceProb G j (k - r) h.2 := by rw [← hsub]
        _ ≤ ∑ h₀ : History E A B 0,
              (pathLaw G i π σ).real {ω | historyAt 0 ω = h₀} *
                indAvoid j 0 h₀ * avoidanceProb G j k h₀.2 :=
            avoidance_prefix_le G i j π σ k r (Nat.le_of_succ_le hr)

end AvoidanceFintype

section PolicyBounds

variable [Finite A] [Finite B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

/-- Upper bound in Proposition 3.2(a): under any policies `(π, σ) ∈ Π₁ × Π₂`, the probability of
avoiding state `j` for `k` steps is at most `V_k^j(i)`. -/
theorem prob_natCast_lt_firstReturnTime_le_avoidanceProb (G : RiskSensitiveGame E A B)
    (i j : E) (π : Policy1 G) (σ : Policy2 G) (k : ℕ) :
    (pathLaw G i π σ).real {ω | (k : ℕ∞) < firstReturnTime j ω} ≤ avoidanceProb G j k i := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  classical
  rw [prob_natCast_lt_firstReturnTime_eq_sum]
  have h0 := avoidance_prefix_le G i j π σ k k le_rfl
  simp only [Nat.sub_self, avoidanceProb_zero, mul_one] at h0
  refine h0.trans_eq ?_
  rw [Finset.sum_eq_single (historyZeroEquiv.symm i)]
  · rw [historyProb_zero]
    simp [indAvoid, AvoidsState]
  · intro h₀ _ hh₀
    rw [historyProb_zero]
    have hne : h₀.2 ≠ i := fun heq ↦
      hh₀ ((historyZeroEquiv_symm_snd_eq h₀).symm.trans (by rw [heq]))
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Lower bound in Proposition 3.2(a): for any policies
`(π, σ) ∈ Π₁ × Π₂`, `1 - V_k^j(i) ≤ ℙ_i^{π,σ}(τ_j ≤ k)`. -/
theorem one_sub_avoidanceProb_le_prob_firstReturnTime_le (G : RiskSensitiveGame E A B)
    (i j : E) (π : Policy1 G) (σ : Policy2 G) (k : ℕ) :
    1 - avoidanceProb G j k i ≤
      (pathLaw G i π σ).real {ω | firstReturnTime j ω ≤ (k : ℕ∞)} := by
  linarith [prob_firstReturnTime_le_add_prob_lt_eq_one G i j π σ k,
    prob_natCast_lt_firstReturnTime_le_avoidanceProb G i j π σ k]

/-- Backward-inductive Markov attainment in Proposition 3.2(a):
for every `k : ℕ` and `j : E`, there exists a Markov policy pair `(π^{j,k}, σ^{j,k}) ∈ Π₁^m × Π₂^m`
such that `ℙ_i^{π^{j,k}, σ^{j,k}}(τ_j > k) = V_k^j(i)` for all `i ∈ E`. -/
theorem exists_markovPolicy_prob_gt_firstReturnTime_eq_avoidanceProb
    (G : RiskSensitiveGame E A B) (j : E) :
    ∀ k : ℕ, ∃ (π_jk : MarkovPolicy1 G) (σ_jk : MarkovPolicy2 G),
      ∀ i : E,
        (pathLaw G i π_jk.toPolicy1 σ_jk.toPolicy2).real {ω | (k : ℕ∞) < firstReturnTime j ω} =
          avoidanceProb G j k i
  | 0 => by
      refine ⟨Classical.arbitrary _, Classical.arbitrary _, fun i ↦ ?_⟩
      have huniv : {ω : Trajectory E A B | ((0 : ℕ) : ℕ∞) < firstReturnTime j ω} = Set.univ := by
        ext ω; simp
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one, avoidanceProb_zero]
  | k + 1 => by
      classical
      obtain ⟨π_k, σ_k, ih⟩ := exists_markovPolicy_prob_gt_firstReturnTime_eq_avoidanceProb G j k
      choose actA hactA_mem actB hactB_mem heq_sup using
        fun i : E ↦ exists_action_pair_avoidanceProb_eq G j k i
      let π_next : MarkovPolicy1 G :=
        MarkovPolicy1.cons (fun i ↦ diracDist (actA i))
          (fun i ↦ isProbDistOn_diracDist (hactA_mem i)) π_k
      let σ_next : MarkovPolicy2 G :=
        MarkovPolicy2.cons (fun i ↦ diracDist (actB i))
          (fun i ↦ isProbDistOn_diracDist (hactB_mem i)) σ_k
      refine ⟨π_next, σ_next, fun i ↦ ?_⟩
      have hdecomp :
          {ω : Trajectory E A B | ((k + 1 : ℕ) : ℕ∞) < firstReturnTime j ω} =
            ⋃ i₁ ∈ Finset.univ.filter (· ≠ j),
              ({ω | stateAt 1 ω = i₁} ∩
                shiftTrajectory ⁻¹' {ω' | (k : ℕ∞) < firstReturnTime j ω'}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, natCast_lt_firstReturnTime_iff, Set.mem_iUnion,
          Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_preimage,
          stateAt_shiftTrajectory]
        refine ⟨fun h ↦ ⟨stateAt 1 ω, h 1 le_rfl (Nat.le_add_left 1 k), rfl,
          fun m hm1 hmk ↦ h (m + 1) (Nat.le_add_left 1 m) (Nat.add_le_add_right hmk 1)⟩, ?_⟩
        rintro ⟨i₁, hi₁, rfl, hrest⟩ m hm1 hmk1
        rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt1
        · exact hi₁
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hgt1
          have hr1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
          have hrk : r + 1 ≤ k := by omega
          simpa [Nat.add_comm] using hrest (r + 1) hr1 hrk
      rw [hdecomp, measureReal_biUnion_finset]
      · have htail1 : π_next.tail = π_k := MarkovPolicy1.tail_cons _ _ _
        have htail2 : σ_next.tail = σ_k := MarkovPolicy2.tail_cons _ _ _
        simp_rw [pathLaw_real_inter_shiftTrajectory_preimage_eq G i _ π_next σ_next
          (measurableSet_natCast_lt_firstReturnTime j k), htail1, htail2, ih]
        rw [heq_sup i]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        congr 1
        simp only [π_next, σ_next, MarkovPolicy1.cons_kernel_zero, MarkovPolicy2.cons_kernel_zero]
        rw [Finset.sum_eq_single (actA i)]
        · rw [Finset.sum_eq_single (actB i)]
          · simp [diracDist_apply]
          · intro b _ hb; simp [diracDist_apply, hb]
          · intro hm; exact (hm (hactB_mem i)).elim
        · intro a _ ha; simp [diracDist_apply, ha]
        · intro hm; exact (hm (hactA_mem i)).elim
      · intro i₁ _ i₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro ω ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
      · intro i₁ _
        exact (measurableSet_stateAt_eq 1 i₁).inter
          (measurable_shiftTrajectory (measurableSet_natCast_lt_firstReturnTime j k))

private lemma inf'_one_sub_eq_one_sub_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (g : α → ℝ) :
    s.inf' hs (fun x ↦ 1 - g x) = 1 - s.sup' hs g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀, heq⟩ := Finset.exists_mem_eq_sup' hs g
    rw [heq]
    exact Finset.inf'_le (fun x ↦ 1 - g x) hx₀
  · rw [Finset.le_inf'_iff]
    intro x hx
    exact sub_le_sub_left (Finset.le_sup' g hx) 1

/-- Proposition 3.2(a): the irreducibility coefficient satisfies
$\gamma = 1 - \max_{(i,j) \in E^2} V_{|E|}^j(i)$. -/
theorem irreducibilityCoeff_eq_one_sub_max_avoidanceProb [Nonempty E]
    (G : RiskSensitiveGame E A B) :
    irreducibilityCoeff G =
      1 - Finset.univ.sup' Finset.univ_nonempty
        (fun ij : E × E ↦ avoidanceProb G ij.2 (Fintype.card E) ij.1) := by
  rw [irreducibilityCoeff_def]
  have hpoint : ∀ ij : E × E,
      sInf {p : ℝ | ∃ (π : Policy1 G) (σ : Policy2 G),
        p = (pathLaw G ij.1 π σ).real {ω | firstReturnTime ij.2 ω ≤ (Fintype.card E : ℕ∞)}} =
      1 - avoidanceProb G ij.2 (Fintype.card E) ij.1 := fun ij ↦ by
    refine le_antisymm ?_ ?_
    · obtain ⟨π_jk, σ_jk, hatt⟩ :=
        exists_markovPolicy_prob_gt_firstReturnTime_eq_avoidanceProb G ij.2 (Fintype.card E)
      have hcompl := prob_firstReturnTime_le_add_prob_lt_eq_one G ij.1 ij.2
        π_jk.toPolicy1 σ_jk.toPolicy2 (Fintype.card E)
      rw [hatt ij.1] at hcompl
      exact (csInf_le (bddBelow_returnProbSet G ij.1 ij.2)
        ⟨π_jk.toPolicy1, σ_jk.toPolicy2, rfl⟩).trans_eq (by linarith)
    · refine le_csInf
        ⟨_, ⟨Classical.arbitrary (Policy1 G), Classical.arbitrary (Policy2 G), rfl⟩⟩ ?_
      rintro _ ⟨π, σ, rfl⟩
      exact one_sub_avoidanceProb_le_prob_firstReturnTime_le G ij.1 ij.2 π σ (Fintype.card E)
  simp_rw [hpoint]
  exact inf'_one_sub_eq_one_sub_sup' Finset.univ Finset.univ_nonempty _

/-- Upper bound on the irreducibility coefficient in terms of each avoidance probability:
$\gamma \le 1 - V_{|E|}^j(i)$ for all $i, j \in E$. -/
theorem one_sub_avoidanceProb_le_irreducibilityCoeff [Nonempty E]
    (G : RiskSensitiveGame E A B) (i j : E) :
    irreducibilityCoeff G ≤ 1 - avoidanceProb G j (Fintype.card E) i := by
  rw [irreducibilityCoeff_eq_one_sub_max_avoidanceProb]
  exact sub_le_sub_left
    (Finset.le_sup' (fun ij : E × E ↦ avoidanceProb G ij.2 (Fintype.card E) ij.1)
      (Finset.mem_univ (i, j))) 1

end PolicyBounds

/-! #### Proposition 3.2(b): Equivalence of Assumption 3.1 and $\gamma > 0$ -/

private noncomputable def reachSet [DecidableEq E] (G : RiskSensitiveGame E A B) (j : E) :
    ℕ → Finset E
  | 0 => ∅
  | k + 1 =>
      Finset.univ.filter fun i : E ↦
        ∀ a ∈ G.admA i, ∀ b ∈ G.admB i,
          0 < ∑ x ∈ reachSet G j k ∪ {j}, G.transProb i a b x

private lemma mem_reachSet_succ_iff [DecidableEq E] (G : RiskSensitiveGame E A B)
    (j : E) (k : ℕ) (i : E) :
    i ∈ reachSet G j (k + 1) ↔
      ∀ a ∈ G.admA i, ∀ b ∈ G.admB i,
        0 < ∑ x ∈ reachSet G j k ∪ {j}, G.transProb i a b x := by
  rw [reachSet.eq_2]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma reachSet_mono_succ [DecidableEq E] (G : RiskSensitiveGame E A B) (j : E) :
    ∀ k : ℕ, reachSet G j k ⊆ reachSet G j (k + 1)
  | 0 => Finset.empty_subset _
  | k + 1 => by
      intro i hi
      rw [mem_reachSet_succ_iff] at hi ⊢
      intro a ha b hb
      have hsub : reachSet G j k ∪ {j} ⊆ reachSet G j (k + 1) ∪ {j} :=
        Finset.union_subset_union_left (reachSet_mono_succ G j k)
      exact (hi a ha b hb).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ G.transProb_nonneg i a ha b hb x)

private lemma reachSet_mono [DecidableEq E] (G : RiskSensitiveGame E A B) (j : E) :
    Monotone (reachSet G j) :=
  monotone_nat_of_le_succ (reachSet_mono_succ G j)

private lemma exists_reachSet_eq_succ_le_card [DecidableEq E] (G : RiskSensitiveGame E A B)
    (j : E) :
    ∃ k ≤ Fintype.card E, reachSet G j k = reachSet G j (k + 1) := by
  by_contra hno
  push Not at hno
  have hcard : ∀ k ≤ Fintype.card E + 1, k ≤ (reachSet G j k).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk1
        have hk : k ≤ Fintype.card E := Nat.le_of_succ_le_succ hk1
        have hlt : reachSet G j k ⊂ reachSet G j (k + 1) :=
          lt_of_le_of_ne (reachSet_mono_succ G j k) (hno k hk)
        exact Nat.succ_le_of_lt ((ih (hk.trans (Nat.le_succ _))).trans_lt
          (Finset.card_lt_card hlt))
  have hcontra := hcard (Fintype.card E + 1) le_rfl
  exact not_lt_of_ge (Finset.card_le_univ (reachSet G j (Fintype.card E + 1))) hcontra

private lemma reachSet_eq_univ_of_eq_succ [DecidableEq E] (G : RiskSensitiveGame E A B)
    (hirr : IsIrreducibleGame G) (j : E) {k : ℕ}
    (heq : reachSet G j k = reachSet G j (k + 1)) :
    reachSet G j k = Finset.univ := by
  by_contra hne
  have hex : ∀ i : E,
      ∃ a ∈ G.admA i, ∃ b ∈ G.admB i,
        i ∉ reachSet G j k → ∑ x ∈ reachSet G j k ∪ {j}, G.transProb i a b x = 0 := fun i ↦ by
    by_cases hi : i ∈ reachSet G j k
    · exact ⟨(G.admA_nonempty i).choose, (G.admA_nonempty i).choose_spec,
        (G.admB_nonempty i).choose, (G.admB_nonempty i).choose_spec, fun hnot ↦ (hnot hi).elim⟩
    · have hi1 : i ∉ reachSet G j (k + 1) := by rwa [← heq]
      rw [mem_reachSet_succ_iff] at hi1
      push Not at hi1
      obtain ⟨a, ha, b, hb, hle⟩ := hi1
      refine ⟨a, ha, b, hb, fun _ ↦ le_antisymm hle ?_⟩
      exact Finset.sum_nonneg fun x _ ↦ G.transProb_nonneg i a ha b hb x
  choose actA hactA actB hactB hzero_sum using hex
  let f : DetStationaryPolicy1 G := ⟨actA, hactA⟩
  let g : DetStationaryPolicy2 G := ⟨actB, hactB⟩
  let P := stationaryTransMatrix G f.toStationaryPolicy1 g.toStationaryPolicy2
  have hP0 : ∀ i ∉ reachSet G j k, ∀ x ∈ reachSet G j k ∪ {j}, P i x = 0 := by
    intro i hi x hx
    have hsum := hzero_sum i hi
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦
      G.transProb_nonneg i (actA i) (hactA i) (actB i) (hactB i) y)] at hsum
    dsimp only [P]
    rw [stationaryTransMatrix_det_apply]
    exact hsum x hx
  have hpow0 : ∀ (n : ℕ) (i : E) (x : E),
      i ∉ reachSet G j k → x ∈ reachSet G j k ∪ {j} → (P ^ (n + 1)) i x = 0 := by
    intro n
    induction n with
    | zero =>
        intro i x hi hx
        simpa [pow_one] using hP0 i hi x hx
    | succ n ih =>
        intro i x hi hx
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy : y ∈ reachSet G j k ∪ {j}
        · rw [ih i y hi hy, zero_mul]
        · have hyk : y ∉ reachSet G j k := fun hyk ↦ hy (Finset.mem_union_left _ hyk)
          rw [hP0 y hyk x hx, mul_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : E, i₀ ∉ reachSet G j k := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_of_forall hall)
  obtain ⟨m, hm_pos, hpow_pos⟩ := (isIrreducibleGame_iff_exists_pow_pos G).mp hirr f g i₀ j
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm_pos
  have hj_mem : j ∈ reachSet G j k ∪ {j} := Finset.mem_union_right _ (Finset.mem_singleton_self j)
  have hm_eq : 0 + n + 1 = n + 1 := by omega
  rw [hm_eq] at hpow_pos
  exact hpow_pos.ne' (hpow0 n i₀ j hi₀ hj_mem)

private lemma reachSet_card_eq_univ [DecidableEq E] (G : RiskSensitiveGame E A B)
    (hirr : IsIrreducibleGame G) (j : E) :
    reachSet G j (Fintype.card E) = Finset.univ := by
  obtain ⟨k, hk_le, heq⟩ := exists_reachSet_eq_succ_le_card G j
  have huniv := reachSet_eq_univ_of_eq_succ G hirr j heq
  exact Finset.eq_univ_iff_forall.mpr fun x ↦
    reachSet_mono G j hk_le (by rw [huniv]; exact Finset.mem_univ x)

section IrreducibilityEquiv

variable [Finite A] [Finite B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

private lemma prob_firstReturnTime_le_pos_of_mem_reachSet [DecidableEq E]
    (G : RiskSensitiveGame E A B) (j : E) :
    ∀ (k : ℕ) (i : E) (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G),
      i ∈ reachSet G j (k + 1) →
      0 < (pathLaw G i φ.toPolicy1 ψ.toPolicy2).real {ω | firstReturnTime j ω ≤ ((k + 1 : ℕ) : ℕ∞)}
  | 0, i, φ, ψ, hi => by
      rw [mem_reachSet_succ_iff] at hi
      simp only [reachSet, Finset.empty_union, Finset.sum_singleton] at hi
      obtain ⟨a₀, ha₀_mem, ha₀_pos⟩ := exists_mem_pos_of_isProbDistOn (φ.isProbDistOn 0 i)
      obtain ⟨b₀, hb₀_mem, hb₀_pos⟩ := exists_mem_pos_of_isProbDistOn (ψ.isProbDistOn 0 i)
      have hstep_pos : 0 < markovStepZeroProb G φ ψ i j := by
        rw [markovStepZeroProb_apply]
        have hterm : 0 < φ.kernel 0 i a₀ * ψ.kernel 0 i b₀ * G.transProb i a₀ b₀ j :=
          mul_pos (mul_pos ha₀_pos hb₀_pos) (hi a₀ ha₀_mem b₀ hb₀_mem)
        exact hterm.trans_le ((Finset.single_le_sum (fun b hb ↦ mul_nonneg
          (mul_nonneg ha₀_pos.le ((ψ.isProbDistOn 0 i).nonneg b))
          (G.transProb_nonneg i a₀ ha₀_mem b hb j)) hb₀_mem).trans
          (Finset.single_le_sum (fun a ha ↦ Finset.sum_nonneg fun b hb ↦ mul_nonneg
            (mul_nonneg ((φ.isProbDistOn 0 i).nonneg a) ((ψ.isProbDistOn 0 i).nonneg b))
            (G.transProb_nonneg i a ha b hb j)) ha₀_mem))
      have hsub : {ω : Trajectory E A B | stateAt 1 ω = j} ⊆
          {ω : Trajectory E A B | firstReturnTime j ω ≤ ((1 : ℕ) : ℕ∞)} := by
        intro ω hω
        rw [Set.mem_ofPred_eq, firstReturnTime_le_natCast_iff]
        exact ⟨1, le_rfl, le_rfl, hω⟩
      rw [← stateAt_one_prob_markov G i j φ ψ] at hstep_pos
      exact hstep_pos.trans_le (measureReal_mono hsub)
  | k + 1, i, φ, ψ, hi => by
      rw [mem_reachSet_succ_iff] at hi
      obtain ⟨a₀, ha₀_mem, ha₀_pos⟩ := exists_mem_pos_of_isProbDistOn (φ.isProbDistOn 0 i)
      obtain ⟨b₀, hb₀_mem, hb₀_pos⟩ := exists_mem_pos_of_isProbDistOn (ψ.isProbDistOn 0 i)
      have hsum_pos := hi a₀ ha₀_mem b₀ hb₀_mem
      obtain ⟨i₁, hi₁_mem, hi₁_pos⟩ :
          ∃ i₁ ∈ reachSet G j (k + 1) ∪ {j}, 0 < G.transProb i a₀ b₀ i₁ := by
        by_contra hno
        push Not at hno
        have hle : ∑ x ∈ reachSet G j (k + 1) ∪ {j}, G.transProb i a₀ b₀ x ≤ 0 :=
          Finset.sum_nonpos hno
        linarith
      have hstep_pos : 0 < markovStepZeroProb G φ ψ i i₁ := by
        rw [markovStepZeroProb_apply]
        have hterm : 0 < φ.kernel 0 i a₀ * ψ.kernel 0 i b₀ * G.transProb i a₀ b₀ i₁ :=
          mul_pos (mul_pos ha₀_pos hb₀_pos) hi₁_pos
        exact hterm.trans_le ((Finset.single_le_sum (fun b hb ↦ mul_nonneg
          (mul_nonneg ha₀_pos.le ((ψ.isProbDistOn 0 i).nonneg b))
          (G.transProb_nonneg i a₀ ha₀_mem b hb i₁)) hb₀_mem).trans
          (Finset.single_le_sum (fun a ha ↦ Finset.sum_nonneg fun b hb ↦ mul_nonneg
            (mul_nonneg ((φ.isProbDistOn 0 i).nonneg a) ((ψ.isProbDistOn 0 i).nonneg b))
            (G.transProb_nonneg i a ha b hb i₁)) ha₀_mem))
      rcases Finset.mem_union.mp hi₁_mem with hi₁_reach | hi₁_j
      · have hsub :
            ({ω : Trajectory E A B | stateAt 1 ω = i₁} ∩
              shiftTrajectory ⁻¹' {ω' | firstReturnTime j ω' ≤ ((k + 1 : ℕ) : ℕ∞)}) ⊆
            {ω | firstReturnTime j ω ≤ ((k + 2 : ℕ) : ℕ∞)} := by
          rintro ω ⟨_, hret⟩
          rw [Set.mem_preimage, Set.mem_ofPred_eq, firstReturnTime_le_natCast_iff] at hret
          rw [Set.mem_ofPred_eq, firstReturnTime_le_natCast_iff]
          obtain ⟨m, hm1, hmk1, hsm⟩ := hret
          exact ⟨m + 1, Nat.le_add_left 1 m, Nat.add_le_add_right hmk1 1, hsm⟩
        have hrec := pathLaw_real_inter_shiftTrajectory_preimage_eq G i i₁ φ ψ
          (measurableSet_firstReturnTime_le j (k + 1))
        have hih := prob_firstReturnTime_le_pos_of_mem_reachSet G j k i₁ φ.tail ψ.tail hi₁_reach
        have hprod : 0 <
            (pathLaw G i φ.toPolicy1 ψ.toPolicy2).real
              ({ω | stateAt 1 ω = i₁} ∩
                shiftTrajectory ⁻¹' {ω' | firstReturnTime j ω' ≤ ((k + 1 : ℕ) : ℕ∞)}) := by
          rw [hrec]
          exact mul_pos hstep_pos hih
        exact hprod.trans_le (measureReal_mono hsub)
      · rw [Finset.mem_singleton] at hi₁_j
        subst hi₁_j
        have hsub : {ω : Trajectory E A B | stateAt 1 ω = i₁} ⊆
            {ω | firstReturnTime i₁ ω ≤ ((k + 2 : ℕ) : ℕ∞)} := by
          intro ω hω
          rw [Set.mem_ofPred_eq, firstReturnTime_le_natCast_iff]
          exact ⟨1, le_rfl, Nat.le_add_left 1 (k + 1), hω⟩
        rw [← stateAt_one_prob_markov G i i₁ φ ψ] at hstep_pos
        exact hstep_pos.trans_le (measureReal_mono hsub)

/-- Proposition 3.2(b): Assumption 3.1 holds if and only if the irreducibility coefficient
$\gamma$ is strictly positive. -/
theorem isIrreducibleGame_iff_irreducibilityCoeff_pos [Nonempty E]
    (G : RiskSensitiveGame E A B) :
    IsIrreducibleGame G ↔ 0 < irreducibilityCoeff G := by
  classical
  refine ⟨fun hirr ↦ ?_, fun hγ ↦ ?_⟩
  · rw [irreducibilityCoeff_def, Finset.lt_inf'_iff]
    rintro ⟨i, j⟩ _
    obtain ⟨m, hm0⟩ := Nat.exists_eq_add_of_lt (Fintype.card_pos (α := E))
    have hm : Fintype.card E = m + 1 := by omega
    obtain ⟨π_jk, σ_jk, hatt⟩ :=
      exists_markovPolicy_prob_gt_firstReturnTime_eq_avoidanceProb G j (Fintype.card E)
    have hcompl := prob_firstReturnTime_le_add_prob_lt_eq_one G i j
      π_jk.toPolicy1 σ_jk.toPolicy2 (Fintype.card E)
    rw [hatt i] at hcompl
    have hreach : i ∈ reachSet G j (m + 1) := by
      rw [← hm, reachSet_card_eq_univ G hirr j]
      exact Finset.mem_univ i
    have hpos := prob_firstReturnTime_le_pos_of_mem_reachSet G j m i π_jk σ_jk hreach
    rw [← hm] at hpos
    have hne_set :
        {p : ℝ | ∃ (π : Policy1 G) (σ : Policy2 G),
          p = (pathLaw G i π σ).real
            {ω | firstReturnTime j ω ≤ (Fintype.card E : ℕ∞)}}.Nonempty :=
      ⟨(pathLaw G i (Classical.arbitrary (Policy1 G)) (Classical.arbitrary (Policy2 G))).real
        {ω | firstReturnTime j ω ≤ (Fintype.card E : ℕ∞)},
        ⟨Classical.arbitrary (Policy1 G), Classical.arbitrary (Policy2 G), rfl⟩⟩
    refine lt_of_lt_of_le hpos (le_csInf hne_set ?_)
    rintro _ ⟨π, σ, rfl⟩
    have hlb := one_sub_avoidanceProb_le_prob_firstReturnTime_le G i j π σ (Fintype.card E)
    linarith
  · rw [isIrreducibleGame_iff_exists_prob_pos]
    intro f g i j
    have hprob_pos :
        0 < (pathLaw G i f.toPolicy1 g.toPolicy2).real
          {ω | firstReturnTime j ω ≤ (Fintype.card E : ℕ∞)} :=
      hγ.trans_le (irreducibilityCoeff_le_prob G i j f.toPolicy1 g.toPolicy2)
    have hunion :
        {ω : Trajectory E A B | firstReturnTime j ω ≤ (Fintype.card E : ℕ∞)} =
          ⋃ m ∈ Finset.Icc 1 (Fintype.card E), {ω | stateAt m ω = j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, firstReturnTime_le_natCast_iff, Set.mem_iUnion,
        Finset.mem_Icc, exists_prop, and_assoc]
    rw [hunion] at hprob_pos
    have hsum_le :
        (pathLaw G i f.toPolicy1 g.toPolicy2).real
            (⋃ m ∈ Finset.Icc 1 (Fintype.card E), {ω | stateAt m ω = j}) ≤
          ∑ m ∈ Finset.Icc 1 (Fintype.card E),
            (pathLaw G i f.toPolicy1 g.toPolicy2).real {ω | stateAt m ω = j} :=
      measureReal_biUnion_finset_le _ _
    have hsum_pos :
        0 < ∑ m ∈ Finset.Icc 1 (Fintype.card E),
          (pathLaw G i f.toPolicy1 g.toPolicy2).real {ω | stateAt m ω = j} :=
      hprob_pos.trans_le hsum_le
    obtain ⟨m, hm_mem, hm_pos⟩ :
        ∃ m ∈ Finset.Icc 1 (Fintype.card E),
          0 < (pathLaw G i f.toPolicy1 g.toPolicy2).real {ω | stateAt m ω = j} := by
      by_contra hno
      push Not at hno
      have hle :
          ∑ m ∈ Finset.Icc 1 (Fintype.card E),
            (pathLaw G i f.toPolicy1 g.toPolicy2).real {ω | stateAt m ω = j} ≤ 0 :=
        Finset.sum_nonpos hno
      linarith
    exact ⟨m, (Finset.mem_Icc.mp hm_mem).1, hm_pos⟩

/-- Remark 3.1: Assumption 3.1 holds if and only if
$\max_{(i,j) \in E^2} V_{|E|}^j(i) < 1$. -/
theorem isIrreducibleGame_iff_max_avoidanceProb_lt_one [Nonempty E]
    (G : RiskSensitiveGame E A B) :
    IsIrreducibleGame G ↔
      Finset.univ.sup' Finset.univ_nonempty
        (fun ij : E × E ↦ avoidanceProb G ij.2 (Fintype.card E) ij.1) < 1 := by
  rw [isIrreducibleGame_iff_irreducibilityCoeff_pos,
    irreducibilityCoeff_eq_one_sub_max_avoidanceProb, sub_pos]

end IrreducibilityEquiv

end AvoidanceAndCharacterization

end Papers.arxiv_2505_04546
