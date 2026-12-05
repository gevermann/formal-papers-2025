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

public import Papers.arxiv_2505_04546.CostShift

/-!
# Smart Grid Energy Management Stochastic Game Model

This module formalizes the parametric smart grid energy management stochastic game of Section 5
(Example 5.1, Equation `(\ref{exm-P})`, Assumption 5.1 `(\ref{exm-ass})`, and Proposition 5.1),
together with formal verification of two compiled-source discrepancies:

1. Equation (5.1) (`main.tex` line 936) writes $b^c \in \{0, 1, \ldots, (i + b^p) \wedge N_s\}$
   whereas Example 5.1 (`main.tex` line 923) and Table 2 specify $0 \le b^c \le (i + b^p) \wedge
   N_c$.
2. Assumption 5.1 (`\label{exm-ass}`, `main.tex` line 950) requires $Q(k) > 0$ only on
   $\{-N_c, \ldots, N_s\}$, which is sufficient when $N_s \ge 2$ and $N_s + N_p - 1 \le N_c$
   (including the numerical instance $N_s = N_p = 2, N_c = 3$), but does not imply irreducibility
   for general $N_p$ when $N_c < N_s + N_p - 1$.

## Main declarations

* `Papers.arxiv_2505_04546.smartGridAdmA`, `Papers.arxiv_2505_04546.smartGridAdmB`,
  `Papers.arxiv_2505_04546.smartGridAdmBTypo`, `Papers.arxiv_2505_04546.smartGridNetSupply`,
  `Papers.arxiv_2505_04546.smartGridHitCond`, `Papers.arxiv_2505_04546.smartGridTransProb`,
  `Papers.arxiv_2505_04546.smartGridCost`, `Papers.arxiv_2505_04546.smartGridGame`: the
  smart grid energy management stochastic game (Example 5.1, Equation `(\ref{exm-P})`).
* `Papers.arxiv_2505_04546.smartGridAdmB_eq_of_le`,
  `Papers.arxiv_2505_04546.smartGridAdmB_ne_smartGridAdmBTypo_witness`: equivalence of the
  consumption cap expressions for $N_c \le N_s$ and witness of divergence for $N_c > N_s$.
* `Papers.arxiv_2505_04546.SmartGridSupportAssump`,
  `Papers.arxiv_2505_04546.SmartGridStrongSupportAssump`,
  `Papers.arxiv_2505_04546.smartGridGame_isIrreducible_of_strongSupport`,
  `Papers.arxiv_2505_04546.smartGridGame_hasGameValue_and_saddle_of_strongSupport`,
  `Papers.arxiv_2505_04546.smartGridGame_hasGameValue_and_saddle_of_supportAssump`,
  `smartGridGame_counterexample_not_irreducible`: Assumption 5.1, Proposition 5.1, sharp repair,
  and boundary counterexample.

## Source correspondence

* Example 5.1 and Equation `\label{exm-P}` (Section 5, `main.tex` lines 918–945): `smartGridAdmA`,
  `smartGridAdmB`, `smartGridAdmBTypo`, `smartGridTransProb`, `smartGridCost`, `smartGridGame`.
* Assumption `\label{exm-ass}` and Proposition 5.1 (Section 5, `main.tex` lines 949–957):
  `SmartGridSupportAssump`, `SmartGridStrongSupportAssump`,
  `smartGridGame_hasGameValue_and_saddle_of_strongSupport`,
  `smartGridGame_hasGameValue_and_saddle_of_supportAssump`.
-/

public section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_04546

/-! ### Smart Grid Stochastic Game Model (Example 5.1) -/

section SmartGridModel

/-- Admissible actions $A(i) = \{0, 1, \ldots, M\}$ of Player 1 (other prosumers' demand). -/
def smartGridAdmA (N_s M : ℕ) (_i : Fin (N_s + 1)) : Finset (Fin (M + 1)) :=
  Finset.univ

lemma smartGridAdmA_def (N_s M : ℕ) (i : Fin (N_s + 1)) :
    smartGridAdmA N_s M i = Finset.univ := by
  unfold smartGridAdmA; rfl

@[simp, grind =]
lemma mem_smartGridAdmA_iff {N_s M : ℕ} {i : Fin (N_s + 1)} {a : Fin (M + 1)} :
    a ∈ smartGridAdmA N_s M i ↔ True := by
  simp [smartGridAdmA]

lemma smartGridAdmA_nonempty (N_s M : ℕ) (i : Fin (N_s + 1)) :
    (smartGridAdmA N_s M i).Nonempty :=
  Finset.univ_nonempty

/-- Admissible actions $B(i) = \{(b^p, b^c) : 0 \le b^c \le (i + b^p) \wedge N_c\}$ of Player 2
(prosumer A's energy purchase and consumption, Example 5.1 line 923 and Table 2). -/
def smartGridAdmB (N_s N_p N_c : ℕ) (i : Fin (N_s + 1)) :
    Finset (Fin (N_p + 1) × Fin (N_c + 1)) :=
  Finset.univ.filter fun b ↦ b.2.val ≤ min (i.val + b.1.val) N_c

lemma smartGridAdmB_def (N_s N_p N_c : ℕ) (i : Fin (N_s + 1)) :
    smartGridAdmB N_s N_p N_c i =
      Finset.univ.filter fun b ↦ b.2.val ≤ min (i.val + b.1.val) N_c := by
  unfold smartGridAdmB; rfl

@[simp, grind =]
lemma mem_smartGridAdmB_iff {N_s N_p N_c : ℕ} {i : Fin (N_s + 1)}
    {b : Fin (N_p + 1) × Fin (N_c + 1)} :
    b ∈ smartGridAdmB N_s N_p N_c i ↔ b.2.val ≤ min (i.val + b.1.val) N_c := by
  simp [smartGridAdmB]

lemma smartGridAdmB_nonempty (N_s N_p N_c : ℕ) (i : Fin (N_s + 1)) :
    (smartGridAdmB N_s N_p N_c i).Nonempty :=
  ⟨((0 : Fin (N_p + 1)), (0 : Fin (N_c + 1))), by simp⟩

/-- Literal Equation (5.1) admissible set expression using $N_s$ instead of $N_c$ as the
consumption cap (`main.tex` line 936). -/
def smartGridAdmBTypo (N_s N_p N_c : ℕ) (i : Fin (N_s + 1)) :
    Finset (Fin (N_p + 1) × Fin (N_c + 1)) :=
  Finset.univ.filter fun b ↦ b.2.val ≤ min (i.val + b.1.val) N_s

lemma smartGridAdmBTypo_def (N_s N_p N_c : ℕ) (i : Fin (N_s + 1)) :
    smartGridAdmBTypo N_s N_p N_c i =
      Finset.univ.filter fun b ↦ b.2.val ≤ min (i.val + b.1.val) N_s := by
  unfold smartGridAdmBTypo; rfl

@[simp, grind =]
lemma mem_smartGridAdmBTypo_iff {N_s N_p N_c : ℕ} {i : Fin (N_s + 1)}
    {b : Fin (N_p + 1) × Fin (N_c + 1)} :
    b ∈ smartGridAdmBTypo N_s N_p N_c i ↔ b.2.val ≤ min (i.val + b.1.val) N_s := by
  simp [smartGridAdmBTypo]

/-- Whenever $N_c \le N_s$, `smartGridAdmB` and `smartGridAdmBTypo` coincide because every
$b^c \in \{0, \ldots, N_c\}$ already satisfies $b^c \le N_c \le N_s$. -/
theorem smartGridAdmB_eq_of_le {N_s N_p N_c : ℕ} (hle : N_c ≤ N_s) :
    smartGridAdmB N_s N_p N_c = smartGridAdmBTypo N_s N_p N_c := by
  ext i b
  simp only [mem_smartGridAdmB_iff, mem_smartGridAdmBTypo_iff]
  have hb2 : b.2.val ≤ N_c := Nat.lt_succ_iff.mp b.2.isLt
  omega

/-- Discrepancy witness for $N_s = 2, N_p = 2, N_c = 3$: at state $i = 1$, action $b = (2, 3)$ is
admissible under `smartGridAdmB` ($3 \le (1 + 2) \wedge 3$) and appears in Table 2, whereas it
fails `smartGridAdmBTypo` ($3 \not\le (1 + 2) \wedge 2$). -/
theorem smartGridAdmB_ne_smartGridAdmBTypo_witness :
    let i : Fin 3 := ⟨1, by omega⟩
    let b : Fin 3 × Fin 4 := (⟨2, by omega⟩, ⟨3, by omega⟩)
    b ∈ smartGridAdmB 2 2 3 i ∧ b ∉ smartGridAdmBTypo 2 2 3 i := by
  decide

/-- Net pre-generation battery balance $d = i + b^p - b^c \in \mathbb{Z}$. -/
def smartGridNetSupply (N_s N_p N_c : ℕ) (i : Fin (N_s + 1))
    (b : Fin (N_p + 1) × Fin (N_c + 1)) : ℤ :=
  (i.val : ℤ) + (b.1.val : ℤ) - (b.2.val : ℤ)

lemma smartGridNetSupply_def (N_s N_p N_c : ℕ) (i : Fin (N_s + 1))
    (b : Fin (N_p + 1) × Fin (N_c + 1)) :
    smartGridNetSupply N_s N_p N_c i b = (i.val : ℤ) + (b.1.val : ℤ) - (b.2.val : ℤ) := by
  unfold smartGridNetSupply; rfl

/-- Next-period storage cell condition $\min\{N_s, \max\{0, d + k\}\} = j$. -/
def smartGridHitCond (N_s : ℕ) (d : ℤ) (j : Fin (N_s + 1)) (k : ℤ) : Prop :=
  if j.val = 0 then k ≤ -d
  else if j.val < N_s then k = (j.val : ℤ) - d
  else (N_s : ℤ) - d ≤ k

lemma smartGridHitCond_def (N_s : ℕ) (d : ℤ) (j : Fin (N_s + 1)) (k : ℤ) :
    smartGridHitCond N_s d j k =
      if j.val = 0 then k ≤ -d
      else if j.val < N_s then k = (j.val : ℤ) - d
      else (N_s : ℤ) - d ≤ k := by
  unfold smartGridHitCond; rfl

instance instDecidableSmartGridHitCond (N_s : ℕ) (d : ℤ) (j : Fin (N_s + 1)) (k : ℤ) :
    Decidable (smartGridHitCond N_s d j k) :=
  inferInstanceAs
    (Decidable (if j.val = 0 then k ≤ -d else if j.val < N_s then k = (j.val : ℤ) - d
      else (N_s : ℤ) - d ≤ k))

private lemma smartGridHitCond_existsUnique {N_s : ℕ} (hNs : 0 < N_s) (d k : ℤ) :
    ∃! j : Fin (N_s + 1), smartGridHitCond N_s d j k := by
  by_cases hlow : k ≤ -d
  · refine ⟨⟨0, Nat.succ_pos N_s⟩, ?_, fun j hj ↦ ?_⟩
    · simp [smartGridHitCond, hlow]
    · ext
      by_cases hj0 : j.val = 0
      · exact hj0
      · exfalso
        simp only [smartGridHitCond, hj0, ↓reduceIte] at hj
        split_ifs at hj with hjlt <;> omega
  · by_cases hhigh : (N_s : ℤ) - d ≤ k
    · refine ⟨⟨N_s, Nat.lt_succ_self N_s⟩, ?_, fun j hj ↦ ?_⟩
      · simp [smartGridHitCond, hNs.ne', hhigh]
      · have hjle : j.val ≤ N_s := Nat.lt_succ_iff.mp j.isLt
        by_cases hj0 : j.val = 0
        · exfalso; simp [smartGridHitCond, hj0, hlow] at hj
        · by_cases hjlt : j.val < N_s
          · exfalso; simp [smartGridHitCond, hj0, hjlt] at hj; omega
          · have hj_eq : j.val = N_s := by omega
            ext; simp [hj_eq]
    · have hk_pos : 0 < k + d := by omega
      have hk_lt : k + d < N_s := by omega
      refine ⟨⟨Int.toNat (k + d), by omega⟩, ?_, fun j hj ↦ ?_⟩
      · have hne0 : Int.toNat (k + d) ≠ 0 := by omega
        have hlt : Int.toNat (k + d) < N_s := by omega
        simp [smartGridHitCond, hne0, hlt]; omega
      · by_cases hj0 : j.val = 0
        · exfalso; simp [smartGridHitCond, hj0, hlow] at hj
        · by_cases hjlt : j.val < N_s
          · simp only [smartGridHitCond, hj0, hjlt, ↓reduceIte] at hj
            have hk_cast : ((Int.toNat (k + d) : ℕ) : ℤ) = k + d := Int.toNat_of_nonneg (by omega)
            ext
            linarith
          · exfalso; simp [smartGridHitCond, hj0, hjlt, hhigh] at hj

lemma summable_of_tsum_eq_one {Q : ℤ → ℝ} (hQ_sum : ∑' k : ℤ, Q k = 1) :
    Summable Q := by
  by_contra hns
  rw [tsum_eq_zero_of_not_summable hns] at hQ_sum
  exact zero_ne_one hQ_sum

/-- Transition kernel $P(j \mid i, a, b)$ of the smart grid model. -/
noncomputable def smartGridTransProb (N_s N_p N_c M : ℕ) (Q : ℤ → ℝ)
    (i : Fin (N_s + 1)) (_a : Fin (M + 1))
    (b : Fin (N_p + 1) × Fin (N_c + 1)) (j : Fin (N_s + 1)) : ℝ :=
  if N_s = 0 then 1
  else
    let d : ℤ := smartGridNetSupply N_s N_p N_c i b
    if j.val = 0 then ∑' k : ℤ, if k ≤ -d then Q k else 0
    else if j.val < N_s then Q ((j.val : ℤ) - d)
    else ∑' k : ℤ, if (N_s : ℤ) - d ≤ k then Q k else 0

lemma smartGridTransProb_eq_tsum_hitCond {N_s N_p N_c M : ℕ} (hNs : 0 < N_s) (Q : ℤ → ℝ)
    (i : Fin (N_s + 1)) (a : Fin (M + 1)) (b : Fin (N_p + 1) × Fin (N_c + 1))
    (j : Fin (N_s + 1)) :
    smartGridTransProb N_s N_p N_c M Q i a b j =
      ∑' k : ℤ,
        if smartGridHitCond N_s (smartGridNetSupply N_s N_p N_c i b) j k then Q k else 0 := by
  unfold smartGridTransProb smartGridHitCond
  rw [ite_eq_right_iff.mpr (fun h ↦ (hNs.ne' h).elim)]
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · by_cases hjlt : j.val < N_s
    · simp [hj0, hjlt]
    · simp [hj0, hjlt]

lemma smartGridTransProb_nonneg (N_s N_p N_c M : ℕ) {Q : ℤ → ℝ}
    (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (i : Fin (N_s + 1)) (a : Fin (M + 1))
    (b : Fin (N_p + 1) × Fin (N_c + 1)) (j : Fin (N_s + 1)) :
    0 ≤ smartGridTransProb N_s N_p N_c M Q i a b j := by
  by_cases hNs : N_s = 0
  · simp [smartGridTransProb, hNs]
  · rw [smartGridTransProb_eq_tsum_hitCond (Nat.pos_of_ne_zero hNs)]
    exact tsum_nonneg fun k ↦ by split_ifs <;> [exact hQ_nonneg k; exact le_rfl]

lemma smartGridTransProb_sum_eq_one (N_s N_p N_c M : ℕ) {Q : ℤ → ℝ}
    (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (i : Fin (N_s + 1)) (a : Fin (M + 1)) (b : Fin (N_p + 1) × Fin (N_c + 1)) :
    ∑ j : Fin (N_s + 1), smartGridTransProb N_s N_p N_c M Q i a b j = 1 := by
  by_cases hNs : N_s = 0
  · subst hNs; simp [smartGridTransProb]
  · have hNs_pos : 0 < N_s := Nat.pos_of_ne_zero hNs
    have hsumm : Summable Q := summable_of_tsum_eq_one hQ_sum
    let d := smartGridNetSupply N_s N_p N_c i b
    have hsumm_j : ∀ j ∈ (Finset.univ : Finset (Fin (N_s + 1))),
        Summable fun k : ℤ ↦ if smartGridHitCond N_s d j k then Q k else 0 := fun j _ ↦
      Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hQ_nonneg k; exact le_rfl])
        (fun k ↦ by split_ifs <;> [exact le_rfl; exact hQ_nonneg k]) hsumm
    simp_rw [smartGridTransProb_eq_tsum_hitCond hNs_pos]
    rw [← Summable.tsum_finsetSum hsumm_j]
    have hpart : ∀ k : ℤ,
        (∑ j : Fin (N_s + 1), if smartGridHitCond N_s d j k then Q k else 0) = Q k := fun k ↦ by
      obtain ⟨j₀, hj₀, huniq⟩ := smartGridHitCond_existsUnique hNs_pos d k
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hjne
        have hnot : ¬ smartGridHitCond N_s d j k := fun h ↦ hjne (huniq j h)
        simp [hnot]
      · intro hm; exact (hm (Finset.mem_univ j₀)).elim
    simp_rw [hpart]
    exact hQ_sum

lemma le_smartGridTransProb_of_hitCond {N_s N_p N_c M : ℕ} (hNs : 0 < N_s) {Q : ℤ → ℝ}
    (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (i : Fin (N_s + 1)) (a : Fin (M + 1)) (b : Fin (N_p + 1) × Fin (N_c + 1))
    (j : Fin (N_s + 1)) {k₀ : ℤ}
    (hhit : smartGridHitCond N_s (smartGridNetSupply N_s N_p N_c i b) j k₀) :
    Q k₀ ≤ smartGridTransProb N_s N_p N_c M Q i a b j := by
  have hsumm : Summable Q := summable_of_tsum_eq_one hQ_sum
  let d := smartGridNetSupply N_s N_p N_c i b
  have hsumm_j : Summable fun k : ℤ ↦ if smartGridHitCond N_s d j k then Q k else 0 :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hQ_nonneg k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hQ_nonneg k]) hsumm
  rw [smartGridTransProb_eq_tsum_hitCond hNs]
  have hle := hsumm_j.le_tsum k₀ (fun k _ ↦ by split_ifs <;> [exact hQ_nonneg k; exact le_rfl])
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hhit).elim)] at hle
  exact hle

/-- Stage payoff $c(i, a, (b^p, b^c)) = R(b^c) - C(a, b^p)$ of prosumer A. -/
def smartGridCost (N_s N_p N_c M : ℕ) (R : Fin (N_c + 1) → ℝ)
    (C : Fin (M + 1) → Fin (N_p + 1) → ℝ) (_i : Fin (N_s + 1)) (a : Fin (M + 1))
    (b : Fin (N_p + 1) × Fin (N_c + 1)) : ℝ :=
  R b.2 - C a b.1

lemma smartGridCost_def (N_s N_p N_c M : ℕ) (R : Fin (N_c + 1) → ℝ)
    (C : Fin (M + 1) → Fin (N_p + 1) → ℝ) (i : Fin (N_s + 1)) (a : Fin (M + 1))
    (b : Fin (N_p + 1) × Fin (N_c + 1)) :
    smartGridCost N_s N_p N_c M R C i a b = R b.2 - C a b.1 := by
  unfold smartGridCost; rfl

@[simp, grind =]
lemma smartGridCost_apply (N_s N_p N_c M : ℕ) (R : Fin (N_c + 1) → ℝ)
    (C : Fin (M + 1) → Fin (N_p + 1) → ℝ) (i : Fin (N_s + 1)) (a : Fin (M + 1))
    (b : Fin (N_p + 1) × Fin (N_c + 1)) :
    smartGridCost N_s N_p N_c M R C i a b = R b.2 - C a b.1 := by
  unfold smartGridCost; rfl

/-- Risk-sensitive zero-sum stochastic game model for smart grid energy management
(Example 5.1, Equation `(\ref{exm-P})`). -/
noncomputable def smartGridGame (N_s N_p N_c M : ℕ) (theta : ℝ) (htheta : 0 < theta)
    (Q : ℤ → ℝ) (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (R : Fin (N_c + 1) → ℝ) (C : Fin (M + 1) → Fin (N_p + 1) → ℝ) :
    RiskSensitiveGame (Fin (N_s + 1)) (Fin (M + 1)) (Fin (N_p + 1) × Fin (N_c + 1)) where
  theta := theta
  theta_pos := htheta
  admA := smartGridAdmA N_s M
  admA_nonempty := smartGridAdmA_nonempty N_s M
  admB := smartGridAdmB N_s N_p N_c
  admB_nonempty := smartGridAdmB_nonempty N_s N_p N_c
  transProb := smartGridTransProb N_s N_p N_c M Q
  transProb_nonneg i _ _ b _ j := smartGridTransProb_nonneg N_s N_p N_c M hQ_nonneg i _ b j
  transProb_sum_eq_one i _ _ b _ :=
    smartGridTransProb_sum_eq_one N_s N_p N_c M hQ_nonneg hQ_sum i _ b
  cost := smartGridCost N_s N_p N_c M R C

@[simp, grind =]
lemma smartGridGame_theta (N_s N_p N_c M : ℕ) (theta : ℝ) (htheta : 0 < theta)
    (Q : ℤ → ℝ) (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (R : Fin (N_c + 1) → ℝ) (C : Fin (M + 1) → Fin (N_p + 1) → ℝ) :
    (smartGridGame N_s N_p N_c M theta htheta Q hQ_nonneg hQ_sum R C).theta = theta := by
  unfold smartGridGame; rfl

@[simp, grind =]
lemma smartGridGame_admA (N_s N_p N_c M : ℕ) (theta : ℝ) (htheta : 0 < theta)
    (Q : ℤ → ℝ) (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (R : Fin (N_c + 1) → ℝ) (C : Fin (M + 1) → Fin (N_p + 1) → ℝ) :
    (smartGridGame N_s N_p N_c M theta htheta Q hQ_nonneg hQ_sum R C).admA =
      smartGridAdmA N_s M := by
  unfold smartGridGame; rfl

@[simp, grind =]
lemma smartGridGame_admB (N_s N_p N_c M : ℕ) (theta : ℝ) (htheta : 0 < theta)
    (Q : ℤ → ℝ) (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (R : Fin (N_c + 1) → ℝ) (C : Fin (M + 1) → Fin (N_p + 1) → ℝ) :
    (smartGridGame N_s N_p N_c M theta htheta Q hQ_nonneg hQ_sum R C).admB =
      smartGridAdmB N_s N_p N_c := by
  unfold smartGridGame; rfl

@[simp, grind =]
lemma smartGridGame_transProb (N_s N_p N_c M : ℕ) (theta : ℝ) (htheta : 0 < theta)
    (Q : ℤ → ℝ) (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (R : Fin (N_c + 1) → ℝ) (C : Fin (M + 1) → Fin (N_p + 1) → ℝ) :
    (smartGridGame N_s N_p N_c M theta htheta Q hQ_nonneg hQ_sum R C).transProb =
      smartGridTransProb N_s N_p N_c M Q := by
  unfold smartGridGame; rfl

@[simp, grind =]
lemma smartGridGame_cost (N_s N_p N_c M : ℕ) (theta : ℝ) (htheta : 0 < theta)
    (Q : ℤ → ℝ) (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (R : Fin (N_c + 1) → ℝ) (C : Fin (M + 1) → Fin (N_p + 1) → ℝ) :
    (smartGridGame N_s N_p N_c M theta htheta Q hQ_nonneg hQ_sum R C).cost =
      smartGridCost N_s N_p N_c M R C := by
  unfold smartGridGame; rfl

end SmartGridModel

/-! ### Assumption 5.1, Proposition 5.1, Sharp Repair, and Counterexample -/

section SmartGridIrreducibility

/-- **Assumption 5.1** (`\label{exm-ass}`, `main.tex` line 950): $Q(k) > 0$ for all
$k \in \{-N_c, \ldots, 0, \ldots, N_s\}$. -/
def SmartGridSupportAssump (N_s N_c : ℕ) (Q : ℤ → ℝ) : Prop :=
  ∀ k : ℤ, -(N_c : ℤ) ≤ k → k ≤ (N_s : ℤ) → 0 < Q k

lemma smartGridSupportAssump_def (N_s N_c : ℕ) (Q : ℤ → ℝ) :
    SmartGridSupportAssump N_s N_c Q =
      ∀ k : ℤ, -(N_c : ℤ) ≤ k → k ≤ (N_s : ℤ) → 0 < Q k := by
  unfold SmartGridSupportAssump; rfl

@[simp, grind =]
lemma smartGridSupportAssump_iff {N_s N_c : ℕ} {Q : ℤ → ℝ} :
    SmartGridSupportAssump N_s N_c Q ↔ ∀ k : ℤ, -(N_c : ℤ) ≤ k → k ≤ (N_s : ℤ) → 0 < Q k :=
  Iff.rfl

/-- Sharp support condition ensuring irreducibility of `smartGridGame` for all storage and
purchase capacities $(N_s, N_p)$: when $N_s = 1$, $Q(k) > 0$ on $[-(N_s + N_p), N_s]$ gives
1-step positivity; when $N_s \ge 2$, $Q(k) > 0$ on $[-(N_s + N_p - 1), N_s]$ gives 2-step
positivity through state $1$. -/
def SmartGridStrongSupportAssump (N_s N_p : ℕ) (Q : ℤ → ℝ) : Prop :=
  0 < N_s →
    ∀ k : ℤ, -((N_s : ℤ) + (N_p : ℤ) - (if 2 ≤ N_s then 1 else 0)) ≤ k → k ≤ (N_s : ℤ) → 0 < Q k

lemma smartGridStrongSupportAssump_def (N_s N_p : ℕ) (Q : ℤ → ℝ) :
    SmartGridStrongSupportAssump N_s N_p Q =
      (0 < N_s →
        ∀ k : ℤ, -((N_s : ℤ) + (N_p : ℤ) - (if 2 ≤ N_s then 1 else 0)) ≤ k →
          k ≤ (N_s : ℤ) → 0 < Q k) := by
  unfold SmartGridStrongSupportAssump; rfl

/-- When $2 \le N_s$ and $N_s + N_p - 1 \le N_c$ (as in the numerical instance $N_s = N_p = 2,
N_c = 3$), Assumption 5.1 (`SmartGridSupportAssump`) implies `SmartGridStrongSupportAssump`. -/
lemma smartGridStrongSupportAssump_of_supportAssump {N_s N_p N_c : ℕ} {Q : ℤ → ℝ}
    (hNs2 : 2 ≤ N_s) (hcap : N_s + N_p - 1 ≤ N_c) (hass : SmartGridSupportAssump N_s N_c Q) :
    SmartGridStrongSupportAssump N_s N_p Q := by
  intro _ k hk1 hk2
  simp only [hNs2, ↓reduceIte] at hk1
  refine hass k ?_ hk2
  omega

private lemma smartGridNetSupply_bounds {N_s N_p N_c : ℕ} {i : Fin (N_s + 1)}
    {b : Fin (N_p + 1) × Fin (N_c + 1)} (hb : b ∈ smartGridAdmB N_s N_p N_c i) :
    0 ≤ smartGridNetSupply N_s N_p N_c i b ∧
      smartGridNetSupply N_s N_p N_c i b ≤ (i.val : ℤ) + (N_p : ℤ) := by
  have hb1 : b.1.val ≤ N_p := Nat.lt_succ_iff.mp b.1.isLt
  have hb2 : b.2.val ≤ min (i.val + b.1.val) N_c := mem_smartGridAdmB_iff.mp hb
  dsimp [smartGridNetSupply]
  omega

private lemma smartGridTransProb_pos_of_support {N_s N_p N_c M : ℕ} (hNs : 0 < N_s)
    {Q : ℤ → ℝ} (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (i j : Fin (N_s + 1)) (a : Fin (M + 1)) (b : Fin (N_p + 1) × Fin (N_c + 1))
    (hQ_pos : 0 < Q ((j.val : ℤ) - smartGridNetSupply N_s N_p N_c i b)) :
    0 < smartGridTransProb N_s N_p N_c M Q i a b j := by
  have hj_le : j.val ≤ N_s := Nat.lt_succ_iff.mp j.isLt
  have hhit :
      smartGridHitCond N_s (smartGridNetSupply N_s N_p N_c i b) j
        ((j.val : ℤ) - smartGridNetSupply N_s N_p N_c i b) := by
    simp only [smartGridHitCond]
    split_ifs with hj0 hjlt
    · simp [hj0]
    · omega
  exact hQ_pos.trans_le
    (le_smartGridTransProb_of_hitCond hNs hQ_nonneg hQ_sum i a b j hhit)

/-- Under `SmartGridStrongSupportAssump`, the smart grid stochastic game satisfies
Assumption 3.1 (`IsIrreducibleGame`). -/
theorem smartGridGame_isIrreducible_of_strongSupport (N_s N_p N_c M : ℕ) (theta : ℝ)
    (htheta : 0 < theta) {Q : ℤ → ℝ} (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k)
    (hQ_sum : ∑' k : ℤ, Q k = 1) (R : Fin (N_c + 1) → ℝ)
    (C : Fin (M + 1) → Fin (N_p + 1) → ℝ)
    (hsupp : SmartGridStrongSupportAssump N_s N_p Q) :
    IsIrreducibleGame (smartGridGame N_s N_p N_c M theta htheta Q hQ_nonneg hQ_sum R C) := by
  rw [isIrreducibleGame_iff_exists_pow_pos]
  intro f g i j
  let stepEntry (u v : Fin (N_s + 1)) : ℝ :=
    smartGridTransProb N_s N_p N_c M Q u (f.act u) (g.act u) v
  have hP_entry : ∀ u v : Fin (N_s + 1),
      (stationaryTransMatrix
        (smartGridGame N_s N_p N_c M theta htheta Q hQ_nonneg hQ_sum R C)
        f.toStationaryPolicy1 g.toStationaryPolicy2) u v = stepEntry u v := fun _ _ ↦ by
    rw [stationaryTransMatrix_det_apply]; rfl
  by_cases hNs0 : N_s = 0
  · subst hNs0
    refine ⟨1, Nat.zero_lt_one, ?_⟩
    rw [pow_one, hP_entry]
    simp [stepEntry, smartGridTransProb]
  · have hNs_pos : 0 < N_s := Nat.pos_of_ne_zero hNs0
    have hP_nonneg : ∀ u v : Fin (N_s + 1), 0 ≤ stepEntry u v := fun u v ↦
      smartGridTransProb_nonneg N_s N_p N_c M hQ_nonneg u _ _ v
    have hi_le : i.val ≤ N_s := Nat.lt_succ_iff.mp i.isLt
    have hj_le : j.val ≤ N_s := Nat.lt_succ_iff.mp j.isLt
    by_cases hNs2 : 2 ≤ N_s
    · have hsupp2 : ∀ k : ℤ, -((N_s : ℤ) + (N_p : ℤ) - 1) ≤ k → k ≤ (N_s : ℤ) → 0 < Q k := by
        simpa [SmartGridStrongSupportAssump, hNs_pos, hNs2] using hsupp
      let s1 : Fin (N_s + 1) := ⟨1, by omega⟩
      have hstep1 : 0 < stepEntry i s1 := by
        obtain ⟨hd0, hd1⟩ := smartGridNetSupply_bounds (g.act_mem i)
        refine smartGridTransProb_pos_of_support hNs_pos hQ_nonneg hQ_sum i s1 (f.act i)
          (g.act i) (hsupp2 _ ?_ ?_)
        · simp only [s1, Nat.cast_one]; omega
        · simp only [s1, Nat.cast_one]; omega
      have hstep2 : 0 < stepEntry s1 j := by
        obtain ⟨hd0, hd1⟩ := smartGridNetSupply_bounds (g.act_mem s1)
        have hs1_val : (s1.val : ℤ) = 1 := rfl
        refine smartGridTransProb_pos_of_support hNs_pos hQ_nonneg hQ_sum s1 j (f.act s1)
          (g.act s1) (hsupp2 _ (by omega) (by omega))
      refine ⟨2, by omega, ?_⟩
      rw [pow_two, Matrix.mul_apply]
      simp_rw [hP_entry]
      exact (mul_pos hstep1 hstep2).trans_le
        (Finset.single_le_sum (fun r _ ↦ mul_nonneg (hP_nonneg i r) (hP_nonneg r j))
          (Finset.mem_univ s1))
    · have hsupp1 : ∀ k : ℤ, -((N_s : ℤ) + (N_p : ℤ)) ≤ k → k ≤ (N_s : ℤ) → 0 < Q k := by
        simpa [SmartGridStrongSupportAssump, hNs_pos, hNs2] using hsupp
      obtain ⟨hd0, hd1⟩ := smartGridNetSupply_bounds (g.act_mem i)
      refine ⟨1, Nat.zero_lt_one, ?_⟩
      rw [pow_one, hP_entry]
      exact smartGridTransProb_pos_of_support hNs_pos hQ_nonneg hQ_sum i j (f.act i)
        (g.act i) (hsupp1 _ (by omega) (by omega))

/-- **Proposition 5.1** (general repaired form): under `SmartGridStrongSupportAssump`, the smart
grid stochastic game admits a game value and a stationary saddle point, even when stage payoffs
$R(b^c) - C(a, b^p)$ take negative values. -/
theorem smartGridGame_hasGameValue_and_saddle_of_strongSupport
    (N_s N_p N_c M : ℕ) (theta : ℝ) (htheta : 0 < theta)
    {Q : ℤ → ℝ} (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (R : Fin (N_c + 1) → ℝ) (C : Fin (M + 1) → Fin (N_p + 1) → ℝ)
    (hsupp : SmartGridStrongSupportAssump N_s N_p Q) :
    let G := smartGridGame N_s N_p N_c M theta htheta Q hQ_nonneg hQ_sum R C
    HasGameValue G ∧
      ∃ (φ_star : StationaryPolicy1 G) (ψ_star : StationaryPolicy2 G),
        IsSaddlePoint G φ_star.toPolicy1 ψ_star.toPolicy2 :=
  shiftedGame_hasGameValue_and_saddle
    (smartGridGame N_s N_p N_c M theta htheta Q hQ_nonneg hQ_sum R C)
    (smartGridGame_isIrreducible_of_strongSupport N_s N_p N_c M theta htheta hQ_nonneg hQ_sum R C
      hsupp)

/-- **Proposition 5.1** (`main.tex` line 952) under Assumption 5.1 in the
intended consumption-capacity regime $2 \le N_s$ and $N_s + N_p - 1 \le N_c$ (which includes the
numerical example $N_s = 2, N_p = 2, N_c = 3$). -/
theorem smartGridGame_hasGameValue_and_saddle_of_supportAssump
    (N_s N_p N_c M : ℕ) (theta : ℝ) (htheta : 0 < theta)
    (hNs2 : 2 ≤ N_s) (hcap : N_s + N_p - 1 ≤ N_c)
    {Q : ℤ → ℝ} (hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k) (hQ_sum : ∑' k : ℤ, Q k = 1)
    (R : Fin (N_c + 1) → ℝ) (C : Fin (M + 1) → Fin (N_p + 1) → ℝ)
    (hass : SmartGridSupportAssump N_s N_c Q) :
    let G := smartGridGame N_s N_p N_c M theta htheta Q hQ_nonneg hQ_sum R C
    HasGameValue G ∧
      ∃ (φ_star : StationaryPolicy1 G) (ψ_star : StationaryPolicy2 G),
        IsSaddlePoint G φ_star.toPolicy1 ψ_star.toPolicy2 :=
  smartGridGame_hasGameValue_and_saddle_of_strongSupport N_s N_p N_c M theta htheta
    hQ_nonneg hQ_sum R C (smartGridStrongSupportAssump_of_supportAssump hNs2 hcap hass)

/-- Counterexample showing Assumption 5.1 alone is insufficient when
$N_c < N_s + N_p - 1$: for $N_s = 2, N_p = 2, N_c = 1, M = 0$ and uniform $Q$ on
$\{-1, 0, 1, 2\}$, `SmartGridSupportAssump 2 1 Q` holds, yet state $2$ is absorbing under
$g(2) = (2, 0)$, so `IsIrreducibleGame` fails. -/
theorem smartGridGame_counterexample_not_irreducible :
    let Q : ℤ → ℝ := fun k ↦ if k ∈ ({-1, 0, 1, 2} : Finset ℤ) then (1 : ℝ) / 4 else 0
    have hQ_nonneg : ∀ k : ℤ, 0 ≤ Q k := fun k ↦ by
      dsimp [Q]; split_ifs <;> norm_num
    have hQ_sum : ∑' k : ℤ, Q k = 1 := by
      rw [tsum_eq_sum (s := ({-1, 0, 1, 2} : Finset ℤ))]
      · simp [Q]; norm_num
      · intro k hk; dsimp [Q]; simp [hk]
    SmartGridSupportAssump 2 1 Q ∧
      ¬ IsIrreducibleGame
        (smartGridGame 2 2 1 0 1 zero_lt_one Q hQ_nonneg hQ_sum (fun _ ↦ 0) (fun _ _ ↦ 0)) := by
  intro Q hQ_nonneg hQ_sum
  refine ⟨?_, ?_⟩
  · intro k hk1 hk2
    dsimp [Q]
    have hmem : k ∈ ({-1, 0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    simp [hmem]
  · rw [isIrreducibleGame_iff_exists_pow_pos]
    push Not
    let G := smartGridGame 2 2 1 0 1 zero_lt_one Q hQ_nonneg hQ_sum (fun _ ↦ 0) (fun _ _ ↦ 0)
    let f : DetStationaryPolicy1 G := ⟨fun _ ↦ 0, fun _ ↦ by simp [G]⟩
    let g : DetStationaryPolicy2 G :=
      ⟨fun _ ↦ ((2 : Fin 3), (0 : Fin 2)), fun _ ↦ by simp [G]⟩
    let P := stationaryTransMatrix G f.toStationaryPolicy1 g.toStationaryPolicy2
    have hP_row2 : ∀ r : Fin 3, P ⟨2, by omega⟩ r = if r = ⟨2, by omega⟩ then 1 else 0 := by
      intro r
      simp only [P, G, stationaryTransMatrix_det_apply, smartGridGame_transProb, f, g]
      fin_cases r
      · simp only [Fin.zero_eta]
        unfold smartGridTransProb smartGridNetSupply
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Fin.val_zero, Fin.val_two]
        have hzero :
            (fun k : ℤ ↦
              if k ≤ -(((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) then Q k else 0) =
                fun _ ↦ 0 := by
          funext k
          by_cases hk : k ∈ ({-1, 0, 1, 2} : Finset ℤ)
          · have hk2 : ¬ (k ≤ -(((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
            exact ite_eq_right_iff.mpr (fun h ↦ (hk2 h).elim)
          · have hQk : Q k = 0 := ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)
            rw [hQk, ite_self]
        rw [hzero, tsum_zero]; simp
      · simp only [Fin.mk_one]
        unfold smartGridTransProb smartGridNetSupply
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Fin.val_one, Nat.one_lt_ofNat, Fin.val_two,
          Fin.val_zero]
        exact ite_eq_right_iff.mpr (fun h ↦ by omega)
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        unfold smartGridTransProb smartGridNetSupply
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Fin.val_two, lt_self_iff_false,
          Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero]
        have heq :
            (fun k : ℤ ↦ if (2 : ℤ) - ((2 : ℤ) + (2 : ℤ) - (0 : ℤ)) ≤ k then Q k else 0) =
              Q := by
          funext k
          by_cases hk : k ∈ ({-1, 0, 1, 2} : Finset ℤ)
          · have hk2 : (2 : ℤ) - ((2 : ℤ) + (2 : ℤ) - (0 : ℤ)) ≤ k := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
            exact ite_eq_left_iff.mpr (fun h ↦ (h hk2).elim)
          · have hQk : Q k = 0 := ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)
            rw [hQk, ite_self]
        rw [heq]; exact hQ_sum
    have hpow_zero : ∀ k : ℕ, (P ^ k) ⟨2, by omega⟩ ⟨0, by omega⟩ = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single ⟨2, by omega⟩]
          · rw [hP_row2 ⟨2, by omega⟩]; simp only [↓reduceIte, one_mul]; exact ih
          · intro r _ hr; rw [hP_row2 r, ite_eq_right_iff.mpr (fun h ↦ (hr h).elim), zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
    exact ⟨f, g, ⟨2, by omega⟩, ⟨0, by omega⟩, fun k _ ↦ (hpow_zero k).le⟩

end SmartGridIrreducibility

end Papers.arxiv_2505_04546
