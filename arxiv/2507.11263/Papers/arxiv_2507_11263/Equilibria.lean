module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Taylor, Jiesen Wang, "Strategic
   Customer Behavior in an M/M/1 Feedback Queue with General Payoffs", arXiv:2507.11263,
   https://arxiv.org/abs/2507.11263. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2507_11263.StrictMonotonicity

/-!
# Symmetric Nash Equilibrium Thresholds and Reneging Threshold Comparison

Symmetric Nash equilibrium definitions, 4-regime characterizations, existence theorems, and
equilibrium threshold comparison between the $N$-case and $R$-case for Taylor and Wang,
*Strategic Customer Behavior in an M/M/1 Feedback Queue with General Payoffs*
(`arXiv:2507.11263`), Sections 3–4:

1. **Symmetric Nash equilibrium definitions and Theorem 1**
   (`IsFeedbackNashEqN`, `isFeedbackNashEqN_iff`, `exists_isFeedbackNashEqN`): defines symmetric
   threshold Nash equilibria in the non-reneging model directly from individual best-response
   optimality of `feedbackJoinProb x` against `feedbackPayoffN`, proves the exact four-branch
   characterization of Theorem 1, and proves equilibrium existence for all $\alpha > 0, v > 0$.
2. **$R$-case Nash equilibrium and Theorem 2**
   (`IsFeedbackNashEqR`, `isFeedbackNashEqR_iff`, `exists_isFeedbackNashEqR`): defines symmetric
   threshold Nash equilibria in the reneging model, proves the exact four-branch characterization
   of Theorem 2, and establishes equilibrium existence for all $\alpha > 0, v > 0$.
3. **Reneging vs non-reneging threshold comparison (`feedbackNashEq_le_reneging`,
   `exists_isFeedbackNashEqR_ge_of_isFeedbackNashEqN`, `exists_feedbackNashEq_reneging_eq_int`)**:
   proves the Section 4 Corollary $\widehat{x}_e \ge x_e$, together with a rational witness
   showing that equality $x_e = \widehat{x}_e = m$ occurs at the boundary
   $z_{m+1,m+1}^{(m)}(\alpha) < 0 = \widehat{z}_{m+1,m+1}^{(m+1, m)}(\alpha)$.

## Main declarations

- `Papers.arxiv_2507_11263.IsFeedbackNashEqN`, `Papers.arxiv_2507_11263.IsFeedbackNashEqR`.
- - `Papers.arxiv_2507_11263.isFeedbackNashEqN_iff`,
  `Papers.arxiv_2507_11263.isFeedbackNashEqR_iff`.
- - `Papers.arxiv_2507_11263.exists_isFeedbackNashEqN`,
  `Papers.arxiv_2507_11263.exists_isFeedbackNashEqR`.
- `Papers.arxiv_2507_11263.feedbackNashEq_le_reneging`,
  `Papers.arxiv_2507_11263.exists_isFeedbackNashEqR_ge_of_isFeedbackNashEqN`,
  `Papers.arxiv_2507_11263.exists_feedbackNashEq_reneging_eq_int`.

## Source correspondence

- Section 3: Theorem 1 (`\label{theorem: NaEx}`, lines 354–374).
- Section 4: Theorem 2 (`\label{theorem: ExNaCom}`, lines 462–477) and
  Corollary (lines 495–530).

## Formalization Notes

- In the proof of the Section 4 Corollary (lines 510–518), the second bullet assumes
  $z_{m+1,m+1}^{(m)}(\alpha) < 0 \le \widehat{z}_{m+1,m+1}^{(m+1, m)}(\alpha)$ and writes the
  strict inequality $x_e = m < \widehat{x}_e < m + 1$; at the boundary
  $\widehat{z}_{m+1,m+1}^{(m+1, m)}(\alpha) = 0$ one has $\widehat{x}_e = m = x_e$
  (`exists_feedbackNashEq_reneging_eq_int`), while $\widehat{x}_e \ge x_e$ holds universally
  (`feedbackNashEq_le_reneging`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2507_11263

/-! ### 1. Non-Reneging Symmetric Nash Equilibria (Theorem 1) -/

section NonRenegingEquilibrium

/-- Symmetric Nash equilibrium threshold $x \ge 0$ in the $N$-case (Section 2, lines 164–166;
Section 3): at every joining position $i \ge 1$, the common threshold
strategy $u^{(x)}(i)$ is a best response to the expected payoff $z_{i,i}^{(x)}(\alpha)$, joining
whenever $z_{i,i}^{(x)}(\alpha) > 0$ and balking whenever $z_{i,i}^{(x)}(\alpha) < 0$. -/
def IsFeedbackNashEqN (lam mu q alpha v x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ i : ℕ, 1 ≤ i →
    (0 < feedbackPayoffN lam mu q alpha v x i i → feedbackJoinProb x (i : ℤ) = 1) ∧
    (feedbackPayoffN lam mu q alpha v x i i < 0 → feedbackJoinProb x (i : ℤ) = 0)

lemma isFeedbackNashEqN_def (lam mu q alpha v x : ℝ) :
    IsFeedbackNashEqN lam mu q alpha v x ↔
      0 ≤ x ∧ ∀ i : ℕ, 1 ≤ i →
        (0 < feedbackPayoffN lam mu q alpha v x i i → feedbackJoinProb x (i : ℤ) = 1) ∧
        (feedbackPayoffN lam mu q alpha v x i i < 0 → feedbackJoinProb x (i : ℤ) = 0) :=
  Iff.rfl

private lemma feedbackPayoffN_diag_antitone (v : ℝ) {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hle : i₁ ≤ i₂) :
    feedbackPayoffN lam mu q alpha v x i₂ i₂ ≤ feedbackPayoffN lam mu q alpha v x i₁ i₁ := by
  rw [feedbackPayoffN_def, feedbackPayoffN_def]
  exact sub_le_sub_right (feedbackGammaEntryN_diag_antitone hlam hmu hq0 hq1 hα hx hi1 hle) v

private lemma feedbackPayoffN_anti_threshold (v : ℝ) {lam mu q alpha x₁ x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx1 : 0 ≤ x₁) (hx : x₁ ≤ x₂) (i j : ℕ) :
    feedbackPayoffN lam mu q alpha v x₂ i j ≤ feedbackPayoffN lam mu q alpha v x₁ i j := by
  rw [feedbackPayoffN_def, feedbackPayoffN_def]
  exact sub_le_sub_right (feedbackGammaEntryN_anti_threshold hlam hmu hq0 hq1 hα hx1 hx i j) v

private lemma feedbackPayoffN_one_one_eq_of_le_one (v : ℝ) {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    feedbackPayoffN lam mu q alpha v x 1 1 = feedbackPayoffN lam mu q alpha v 0 1 1 := by
  rw [feedbackPayoffN_def, feedbackPayoffN_def,
    feedbackGammaEntryN_one_one_of_le_one hlam hmu hq0 hq1 hα hx0 hx1,
    feedbackGammaEntryN_one_one_of_le_one hlam hmu hq0 hq1 hα le_rfl zero_le_one]

/-- **Theorem 1**: Exact four-regime characterization of symmetric Nash
equilibrium thresholds $x_e$ in the non-reneging feedback queue. -/
theorem isFeedbackNashEqN_iff {lam mu q alpha v x : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha) :
    IsFeedbackNashEqN lam mu q alpha v x ↔
      (feedbackPayoffN lam mu q alpha v 0 1 1 < 0 ∧ x = 0) ∨
      (feedbackPayoffN lam mu q alpha v 0 1 1 = 0 ∧ x ∈ Set.Icc (0 : ℝ) 1) ∨
      (∃ m : ℕ, 1 ≤ m ∧ x = (m : ℝ) ∧
        feedbackPayoffN lam mu q alpha v (m : ℝ) (m + 1) (m + 1) ≤ 0 ∧
        0 ≤ feedbackPayoffN lam mu q alpha v (m : ℝ) m m) ∨
      (∃ m : ℕ, 1 ≤ m ∧
        feedbackPayoffN lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 1) (m + 1) < 0 ∧
        0 < feedbackPayoffN lam mu q alpha v (m : ℝ) (m + 1) (m + 1) ∧
        x ∈ Set.Ioo (m : ℝ) (m + 1 : ℝ) ∧
        feedbackPayoffN lam mu q alpha v x (m + 1) (m + 1) = 0) := by
  constructor
  · rintro ⟨hx0, hbr⟩
    by_cases hx1 : x ≤ 1
    · have hz1_eq := feedbackPayoffN_one_one_eq_of_le_one v hlam.le hmu hq0 hq1.le hα.le hx0 hx1
      rcases lt_trichotomy (feedbackPayoffN lam mu q alpha v 0 1 1) 0 with hlt | heq | hgt
      · left
        refine ⟨hlt, ?_⟩
        have hu0 : feedbackJoinProb x 1 = 0 := (hbr 1 le_rfl).2 (hz1_eq.trans_lt hlt)
        by_contra hne
        have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
        rcases hx1.lt_or_eq with hlt1 | rfl
        · have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hlt1⟩
          have : feedbackJoinProb x (0 + 1) = x - ((0 : ℤ) : ℝ) :=
            hfl ▸ feedbackJoinProb_floor_add_one x
          simp only [zero_add, Int.cast_zero, sub_zero] at this
          linarith
        · have h11 : feedbackJoinProb ((1 : ℕ) : ℝ) 1 = 1 := by
            rw [feedbackJoinProb_natCast_eq]; simp
          simp only [Nat.cast_one] at h11
          linarith
      · right; left; exact ⟨heq, hx0, hx1⟩
      · right; right; left
        have hu1 : feedbackJoinProb x 1 = 1 := (hbr 1 le_rfl).1 (hz1_eq.symm ▸ hgt)
        have hx_eq_1 : x = 1 := by
          by_contra hne
          have hlt1 : x < 1 := lt_of_le_of_ne hx1 hne
          have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hlt1⟩
          have : feedbackJoinProb x (0 + 1) = x - ((0 : ℤ) : ℝ) :=
            hfl ▸ feedbackJoinProb_floor_add_one x
          simp only [zero_add, Int.cast_zero, sub_zero] at this
          linarith
        subst hx_eq_1
        refine ⟨1, le_rfl, by simp, ?_, ?_⟩
        · by_contra hpos
          have hpos' : 0 < feedbackPayoffN lam mu q alpha v 1 2 2 := by
            simpa using not_le.mp hpos
          have hu2 : feedbackJoinProb 1 2 = 1 := by simpa using (hbr 2 (by omega)).1 hpos'
          have hu2_0 : feedbackJoinProb ((1 : ℕ) : ℝ) 2 = 0 := by
            rw [feedbackJoinProb_natCast_eq]; simp
          simp only [Nat.cast_one] at hu2_0
          linarith
        · simpa [hz1_eq] using hgt.le
    · have hx1' : 1 < x := not_le.mp hx1
      let m : ℕ := ⌊x⌋₊
      have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx1'.le)
      have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0
      have hxm1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      rcases hmx.eq_or_lt with hx_int | hx_frac
      · right; right; left
        refine ⟨m, hm1, hx_int.symm, ?_, ?_⟩
        · by_contra hpos
          have hpos' : 0 < feedbackPayoffN lam mu q alpha v x (m + 1) (m + 1) := by
            rw [← hx_int]; exact not_le.mp hpos
          have hu_m1 := (hbr (m + 1) (by omega)).1 hpos'
          rw [← hx_int, feedbackJoinProb_natCast_eq] at hu_m1
          simp at hu_m1
        · by_contra hneg
          have hneg' : feedbackPayoffN lam mu q alpha v x m m < 0 := by
            rw [← hx_int]; exact not_le.mp hneg
          have hu_m := (hbr m hm1).2 hneg'
          rw [← hx_int, feedbackJoinProb_natCast_eq] at hu_m
          simp at hu_m
      · right; right; right
        have hfl : ⌊x⌋ = (m : ℤ) :=
          Int.floor_eq_iff.mpr ⟨hmx, by exact_mod_cast hxm1⟩
        have hu_mid : feedbackJoinProb x ((m + 1 : ℕ) : ℤ) = x - (m : ℝ) := by
          have : ((m + 1 : ℕ) : ℤ) = ⌊x⌋ + 1 := by push_cast; omega
          rw [this, feedbackJoinProb_floor_add_one, hfl]; push_cast; ring
        have hz_zero : feedbackPayoffN lam mu q alpha v x (m + 1) (m + 1) = 0 := by
          rcases lt_trichotomy (feedbackPayoffN lam mu q alpha v x (m + 1) (m + 1)) 0 with
            hlt | heq | hgt
          · have h0 := (hbr (m + 1) (by omega)).2 hlt
            linarith
          · exact heq
          · have h1 := (hbr (m + 1) (by omega)).1 hgt
            linarith
        have hstrict : StrictAntiOn
            (fun y : ℝ ↦ feedbackPayoffN lam mu q alpha v y (m + 1) (m + 1))
            (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
          dsimp only
          rw [feedbackPayoffN_def, feedbackPayoffN_def]
          exact sub_lt_sub_right
            (strictAntiOn_feedbackGammaEntryN_Icc hm1 hlam hmu hq0 hq1 hα hy₁ hy₂ hlt) v
        have hx_Icc : x ∈ Set.Icc (m : ℝ) (m + 1 : ℝ) := ⟨hmx, hxm1.le⟩
        have hlo : 0 < feedbackPayoffN lam mu q alpha v (m : ℝ) (m + 1) (m + 1) := by
          have := hstrict (Set.left_mem_Icc.mpr (by linarith)) hx_Icc hx_frac
          dsimp only at this; linarith
        have hhi : feedbackPayoffN lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 1) (m + 1) < 0 := by
          have hst := hstrict hx_Icc (Set.right_mem_Icc.mpr (by linarith)) hxm1
          dsimp only at hst
          rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
          linarith
        exact ⟨m, hm1, hhi, hlo, ⟨hx_frac, hxm1⟩, hz_zero⟩
  · rintro (⟨hz0, rfl⟩ | ⟨hz0, hx0, hx1⟩ | ⟨m, hm1, rfl, hhi, hlo⟩ |
      ⟨m, hm1, _, _, ⟨hmx, hxm1⟩, hz_zero⟩)
    · refine ⟨le_rfl, fun i hi ↦ ⟨fun hpos ↦ ?_, fun _ ↦ ?_⟩⟩
      · linarith [feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le le_rfl le_rfl hi]
      · rw [feedbackJoinProb_def, Int.floor_zero]
        split_ifs with h1 h2
        · omega
        · simp
        · rfl
    · refine ⟨hx0, fun i hi ↦ ?_⟩
      have hz1 : feedbackPayoffN lam mu q alpha v x 1 1 = 0 :=
        (feedbackPayoffN_one_one_eq_of_le_one v hlam.le hmu hq0 hq1.le hα.le hx0 hx1).trans hz0
      rcases hi.eq_or_lt with rfl | hi2
      · exact ⟨fun hpos ↦ absurd hz1 hpos.ne', fun hneg ↦ absurd hz1 hneg.ne⟩
      · refine ⟨fun hpos ↦ ?_, fun _ ↦ ?_⟩
        · linarith [feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le hx0 le_rfl hi2.le]
        · rcases hx1.lt_or_eq with hlt1 | rfl
          · have hfl0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hlt1⟩
            exact feedbackJoinProb_of_add_two_le x (by omega)
          · rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]
            exact ite_eq_right_iff.mpr fun h ↦ by omega
    · refine ⟨Nat.cast_nonneg m, fun i hi ↦ ?_⟩
      by_cases him : i ≤ m
      · refine ⟨fun _ ↦ ?_, fun hneg ↦ ?_⟩
        · rw [feedbackJoinProb_natCast_eq]; simp [him]
        · linarith [feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le
            (Nat.cast_nonneg m) hi him]
      · refine ⟨fun hpos ↦ ?_, fun _ ↦ ?_⟩
        · have hm1_le : m + 1 ≤ i := by omega
          linarith [feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le
            (Nat.cast_nonneg m) (by omega) hm1_le]
        · rw [feedbackJoinProb_natCast_eq]; simp [him]
    · have hx0 : 0 ≤ x := (Nat.cast_nonneg m).trans hmx.le
      have hfl : ⌊x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨hmx.le, by exact_mod_cast hxm1⟩
      refine ⟨hx0, fun i hi ↦ ?_⟩
      rcases lt_trichotomy i (m + 1) with hlt | rfl | hgt
      · have him : i ≤ m := by omega
        refine ⟨fun _ ↦ feedbackJoinProb_of_le x (by rw [hfl]; exact_mod_cast him), fun hneg ↦ ?_⟩
        linarith [feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le hx0 hi hlt.le]
      · exact ⟨fun hpos ↦ absurd hz_zero hpos.ne', fun hneg ↦ absurd hz_zero hneg.ne⟩
      · refine ⟨fun hpos ↦ ?_, fun _ ↦ feedbackJoinProb_of_add_two_le x (by rw [hfl]; omega)⟩
        linarith [feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le hx0 (by omega)
          hgt.le]

/-- Existence of a symmetric Nash equilibrium threshold $x_e \ge 0$ in the $N$-case for all
$\lambda > 0, \mu > 0, 0 < q < 1, \alpha > 0, v > 0$. -/
theorem exists_isFeedbackNashEqN {lam mu q alpha v : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha) (hv : 0 < v) :
    ∃ x : ℝ, IsFeedbackNashEqN lam mu q alpha v x := by
  let P : ℕ → Prop := fun m ↦ feedbackPayoffN lam mu q alpha v (m : ℝ) (m + 1) (m + 1) ≤ 0
  have hexP : ∃ M : ℕ, P M := by
    have hr_nn : 0 ≤ mu / (mu + alpha) := div_nonneg hmu.le (by linarith)
    have hr_lt : mu / (mu + alpha) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
    obtain ⟨M, hM⟩ := ((tendsto_order.mp htend).2 v hv).exists
    refine ⟨M, ?_⟩
    have hle := feedbackGammaEntryN_le_pow hlam.le hmu hq0 hq1.le hα.le (Nat.cast_nonneg M)
      (by omega : 1 ≤ M + 1) le_rfl
    have hpow : (mu / (mu + alpha)) ^ (M + 1) ≤ (mu / (mu + alpha)) ^ M :=
      pow_le_pow_of_le_one hr_nn hr_lt.le (Nat.le_succ M)
    dsimp [P]
    rw [feedbackPayoffN_def]
    linarith
  classical
  have hexMin : ∃ m₀ : ℕ, P m₀ ∧ ∀ k < m₀, ¬ P k :=
    ⟨Nat.find hexP, Nat.find_spec hexP, fun _ hk ↦ Nat.find_min hexP hk⟩
  rcases hexMin with ⟨m₀, hm₀, hmin⟩
  cases m₀ with
  | zero =>
    have hm₀' : feedbackPayoffN lam mu q alpha v 0 1 1 ≤ 0 := by simpa [P] using hm₀
    rcases hm₀'.lt_or_eq with hlt | heq
    · exact ⟨0, (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mpr (Or.inl ⟨hlt, rfl⟩)⟩
    · exact ⟨0, (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mpr
        (Or.inr (Or.inl ⟨heq, Set.left_mem_Icc.mpr zero_le_one⟩))⟩
  | succ k =>
    have hk_not : ¬ P k := hmin k (Nat.lt_succ_self k)
    have hk_pos : 0 < feedbackPayoffN lam mu q alpha v (k : ℝ) (k + 1) (k + 1) :=
      not_le.mp hk_not
    cases k with
    | zero =>
      have hz11_1 : 0 ≤ feedbackPayoffN lam mu q alpha v 1 1 1 := by
        rw [feedbackPayoffN_one_one_eq_of_le_one v hlam.le hmu hq0 hq1.le hα.le zero_le_one le_rfl]
        exact (by simpa using hk_pos : 0 < feedbackPayoffN lam mu q alpha v 0 1 1).le
      have hm₀' : feedbackPayoffN lam mu q alpha v ((1 : ℕ) : ℝ) 2 2 ≤ 0 := hm₀
      exact ⟨1, (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mpr
        (Or.inr (Or.inr (Or.inl ⟨1, le_rfl, by simp, hm₀', by simpa using hz11_1⟩)))⟩
    | succ j =>
      let m := j + 1
      have hm1 : 1 ≤ m := Nat.succ_pos j
      have hlo : 0 < feedbackPayoffN lam mu q alpha v (m : ℝ) (m + 1) (m + 1) := hk_pos
      have hm_next : feedbackPayoffN lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 2) (m + 2) ≤ 0 := hm₀
      by_cases hmid : 0 ≤ feedbackPayoffN lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 1) (m + 1)
      · exact ⟨((m + 1 : ℕ) : ℝ), (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mpr
          (Or.inr (Or.inr (Or.inl ⟨m + 1, by omega, rfl, hm_next, hmid⟩)))⟩
      · have hhi : feedbackPayoffN lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 1) (m + 1) < 0 :=
          not_le.mp hmid
        obtain ⟨x₀, ⟨hx₀_mem, hx₀_zero⟩, _⟩ :=
          existsUnique_feedbackPayoffN_eq_zero hm1 hlam hmu hq0 hq1 hα hhi hlo
        exact ⟨x₀, (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mpr
          (Or.inr (Or.inr (Or.inr ⟨m, hm1, hhi, hlo, hx₀_mem, hx₀_zero⟩)))⟩

end NonRenegingEquilibrium

/-! ### 2. Reneging Symmetric Nash Equilibria (Theorem 2) -/

section RenegingEquilibrium

/-- Symmetric Nash equilibrium threshold $\widehat{x} \ge 0$ in the $R$-case (Section 4, lines
378–383 and `\label{theorem: ExNaCom}`): at every reachable joining position
$1 \le i \le \lfloor \widehat{x} \rfloor + 1$, the common threshold strategy
$u^{(\widehat{x})}(i)$ is a best response to
$\widehat{z}_{i,i}^{(\lfloor \widehat{x} \rfloor + 1, \widehat{x})}(\alpha)$. -/
def IsFeedbackNashEqR (lam mu q alpha v x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ i : ℕ, 1 ≤ i → i ≤ feedbackCutoff x →
    (0 < feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) i i →
      feedbackJoinProb x (i : ℤ) = 1) ∧
    (feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) i i < 0 →
      feedbackJoinProb x (i : ℤ) = 0)

lemma isFeedbackNashEqR_def (lam mu q alpha v x : ℝ) :
    IsFeedbackNashEqR lam mu q alpha v x ↔
      0 ≤ x ∧ ∀ i : ℕ, 1 ≤ i → i ≤ feedbackCutoff x →
        (0 < feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) i i →
          feedbackJoinProb x (i : ℤ) = 1) ∧
        (feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) i i < 0 →
          feedbackJoinProb x (i : ℤ) = 0) :=
  Iff.rfl

private lemma feedbackPayoffR_diag_antitone (v : ℝ) {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    {i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hle : i₁ ≤ i₂) (hi2 : i₂ ≤ M) :
    feedbackPayoffR lam mu q alpha v x M i₂ i₂ ≤
      feedbackPayoffR lam mu q alpha v x M i₁ i₁ := by
  rw [feedbackPayoffR_def, feedbackPayoffR_def]
  exact sub_le_sub_right
    (feedbackGammaEntryR_diag_antitone hlam hmu hq0 hq1 hα hjoin hi1 hle hi2) v

private lemma feedbackGammaEntryR_one_one_of_le_one {M : ℕ} (hM : 1 ≤ M)
    {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    feedbackGammaEntryR lam mu q alpha x M 1 1 = mu * q / (alpha + mu * q) := by
  have hfl : ⌊x⌋ = (⌊x⌋₊ : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le hx0, by exact_mod_cast Nat.lt_floor_add_one x⟩
  have hp2 : feedbackJoinProb x (2 : ℤ) = 0 := by
    rw [feedbackJoinProb_def, hfl]
    rcases hx1.lt_or_eq with hlt | rfl
    · simp [Nat.floor_eq_zero.mpr hlt]
    · simp
  have hjoinM : feedbackJoinProb x (M + 1 : ℤ) = 0 :=
    le_antisymm ((feedbackJoinProb_antitone x (by omega : (2 : ℤ) ≤ M + 1)).trans_eq hp2)
      (feedbackJoinProb_nonneg x _)
  have hfs := feedbackGammaRWith_firstStep hlam hmu hq0 hq1 hα hjoinM ⟨1, 1, le_rfl, le_rfl, hM⟩
  rw [dite_eq_left_of_eq_true (eq_true rfl)] at hfs
  have hp2' : feedbackJoinProb x (((1 : ℕ) : ℤ) + 1) = 0 := by simpa using hp2
  rw [hp2'] at hfs
  have h11 : feedbackGammaEntryR lam mu q alpha x M 1 1 =
      feedbackGammaRWith M lam mu q alpha x ⟨1, 1, le_rfl, le_rfl, hM⟩ := by
    rw [feedbackGammaEntryR_def, dite_eq_left_of_eq_true (eq_true ⟨le_rfl, le_rfl, hM⟩)]
  rw [← h11] at hfs
  have hden : alpha + mu * q ≠ 0 := by linarith [mul_pos hmu hq0]
  exact (eq_div_iff hden).mpr (by linarith)

private lemma feedbackPayoffR_one_one_eq_of_le_one (v : ℝ) {M : ℕ} (hM : 1 ≤ M)
    {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    feedbackPayoffR lam mu q alpha v x M 1 1 = feedbackPayoffR lam mu q alpha v 0 1 1 1 := by
  rw [feedbackPayoffR_def, feedbackPayoffR_def,
    feedbackGammaEntryR_one_one_of_le_one hM hlam hmu hq0 hq1 hα hx0 hx1,
    feedbackGammaEntryR_one_one_of_le_one le_rfl hlam hmu hq0 hq1 hα le_rfl zero_le_one]

/-- **Theorem 2**: Exact four-regime characterization of symmetric Nash
equilibrium thresholds $\widehat{x}_e$ in the reneging feedback queue. -/
theorem isFeedbackNashEqR_iff {lam mu q alpha v x : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha) :
    IsFeedbackNashEqR lam mu q alpha v x ↔
      (feedbackPayoffR lam mu q alpha v 0 1 1 1 < 0 ∧ x = 0) ∨
      (feedbackPayoffR lam mu q alpha v 0 1 1 1 = 0 ∧ x ∈ Set.Icc (0 : ℝ) 1) ∨
      (∃ m : ℕ, 1 ≤ m ∧ x = (m : ℝ) ∧
        feedbackPayoffR lam mu q alpha v (m : ℝ) (m + 1) (m + 1) (m + 1) ≤ 0 ∧
        0 ≤ feedbackPayoffR lam mu q alpha v (m : ℝ) m m m) ∨
      (∃ m : ℕ, 1 ≤ m ∧
        feedbackPayoffR lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 1) (m + 1) (m + 1) < 0 ∧
        0 < feedbackPayoffR lam mu q alpha v (m : ℝ) (m + 1) (m + 1) (m + 1) ∧
        x ∈ Set.Ioo (m : ℝ) (m + 1 : ℝ) ∧
        feedbackPayoffR lam mu q alpha v x (m + 1) (m + 1) (m + 1) = 0) := by
  constructor
  · rintro ⟨hx0, hbr⟩
    by_cases hx1 : x ≤ 1
    · have hM1 : 1 ≤ feedbackCutoff x := feedbackCutoff_pos x
      have hz1_eq :=
        feedbackPayoffR_one_one_eq_of_le_one v hM1 hlam.le hmu hq0 hq1.le hα.le hx0 hx1
      rcases lt_trichotomy (feedbackPayoffR lam mu q alpha v 0 1 1 1) 0 with hlt | heq | hgt
      · left
        refine ⟨hlt, ?_⟩
        have hu0 : feedbackJoinProb x 1 = 0 := (hbr 1 le_rfl hM1).2 (hz1_eq.trans_lt hlt)
        by_contra hne
        rcases hx1.lt_or_eq with hlt1 | rfl
        · have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hlt1⟩
          have : feedbackJoinProb x (0 + 1) = x - ((0 : ℤ) : ℝ) :=
            hfl ▸ feedbackJoinProb_floor_add_one x
          simp only [zero_add, Int.cast_zero, sub_zero] at this
          have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
          linarith
        · have h11 : feedbackJoinProb ((1 : ℕ) : ℝ) 1 = 1 := by
            rw [feedbackJoinProb_natCast_eq]; simp
          simp only [Nat.cast_one] at h11
          linarith
      · right; left; exact ⟨heq, hx0, hx1⟩
      · right; right; left
        have hu1 : feedbackJoinProb x 1 = 1 := (hbr 1 le_rfl hM1).1 (hz1_eq.symm ▸ hgt)
        have hx_eq_1 : x = 1 := by
          by_contra hne
          have hlt1 : x < 1 := lt_of_le_of_ne hx1 hne
          have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hlt1⟩
          have : feedbackJoinProb x (0 + 1) = x - ((0 : ℤ) : ℝ) :=
            hfl ▸ feedbackJoinProb_floor_add_one x
          simp only [zero_add, Int.cast_zero, sub_zero] at this
          linarith
        subst hx_eq_1
        have hcut1 : feedbackCutoff (1 : ℝ) = 2 := by
          simpa using feedbackCutoff_natCast 1
        refine ⟨1, le_rfl, by simp, ?_, ?_⟩
        · by_contra hpos
          have hpos' : 0 < feedbackPayoffR lam mu q alpha v 1 (feedbackCutoff 1) 2 2 :=
            by simpa [hcut1] using not_le.mp hpos
          have hu2 : feedbackJoinProb 1 2 = 1 :=
            by simpa using (hbr 2 (by omega) (by omega)).1 hpos'
          have hu2_0 : feedbackJoinProb ((1 : ℕ) : ℝ) 2 = 0 := by
            rw [feedbackJoinProb_natCast_eq]; simp
          simp only [Nat.cast_one] at hu2_0
          linarith
        · have heq11 := feedbackPayoffR_one_one_eq_of_le_one v (M := 1) le_rfl
            hlam.le hmu hq0 hq1.le hα.le zero_le_one le_rfl
          simpa [heq11] using hgt.le
    · have hx1' : 1 < x := not_le.mp hx1
      let m : ℕ := ⌊x⌋₊
      have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx1'.le)
      have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0
      have hxm1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      have hcut : feedbackCutoff x = m + 1 := rfl
      rcases hmx.eq_or_lt with hx_int | hx_frac
      · right; right; left
        refine ⟨m, hm1, hx_int.symm, ?_, ?_⟩
        · by_contra hpos
          have hpos' : 0 < feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) (m + 1) (m + 1) :=
            by rw [hcut, ← hx_int]; exact not_le.mp hpos
          have hu_m1 := (hbr (m + 1) (by omega) (by omega)).1 hpos'
          rw [← hx_int, feedbackJoinProb_natCast_eq] at hu_m1
          simp at hu_m1
        · have heq_m := feedbackPayoffR_eq_feedbackPayoffN_of_natCast (m := m) (v := v)
            hlam.le hmu hq0 hq1.le hα.le hm1 le_rfl
          have heq_mm1 : feedbackPayoffR lam mu q alpha v (m : ℝ) m m m =
              feedbackPayoffR lam mu q alpha v (m : ℝ) (m + 1) m m :=
            heq_m.1.trans heq_m.2.symm
          rw [heq_mm1]
          by_contra hneg
          have hneg' : feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) m m < 0 := by
            rw [hcut, ← hx_int]; exact not_le.mp hneg
          have hu_m := (hbr m hm1 (by omega)).2 hneg'
          rw [← hx_int, feedbackJoinProb_natCast_eq] at hu_m
          simp at hu_m
      · right; right; right
        have hfl : ⌊x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨hmx, by exact_mod_cast hxm1⟩
        have hu_mid : feedbackJoinProb x ((m + 1 : ℕ) : ℤ) = x - (m : ℝ) := by
          have : ((m + 1 : ℕ) : ℤ) = ⌊x⌋ + 1 := by push_cast; omega
          rw [this, feedbackJoinProb_floor_add_one, hfl]; push_cast; ring
        have hz_zero : feedbackPayoffR lam mu q alpha v x (m + 1) (m + 1) (m + 1) = 0 := by
          rcases lt_trichotomy
            (feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) (m + 1) (m + 1)) 0 with
            hlt | heq | hgt
          · have h0 := (hbr (m + 1) (by omega) (by omega)).2 hlt
            linarith
          · simpa [hcut] using heq
          · have h1 := (hbr (m + 1) (by omega) (by omega)).1 hgt
            linarith
        have hstrict : StrictAntiOn
            (fun y : ℝ ↦ feedbackPayoffR lam mu q alpha v y (m + 1) (m + 1) (m + 1))
            (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
          dsimp only
          rw [feedbackPayoffR_def, feedbackPayoffR_def]
          exact sub_lt_sub_right
            (strictAntiOn_feedbackGammaEntryR_Icc hm1 hlam hmu hq0 hq1 hα hy₁ hy₂ hlt) v
        have hx_Icc : x ∈ Set.Icc (m : ℝ) (m + 1 : ℝ) := ⟨hmx, hxm1.le⟩
        have hlo : 0 < feedbackPayoffR lam mu q alpha v (m : ℝ) (m + 1) (m + 1) (m + 1) := by
          have := hstrict (Set.left_mem_Icc.mpr (by linarith)) hx_Icc hx_frac
          dsimp only at this; linarith
        have hhi :
            feedbackPayoffR lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 1) (m + 1) (m + 1) < 0 := by
          have hst := hstrict hx_Icc (Set.right_mem_Icc.mpr (by linarith)) hxm1
          dsimp only at hst
          rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
          linarith
        exact ⟨m, hm1, hhi, hlo, ⟨hx_frac, hxm1⟩, hz_zero⟩
  · rintro (⟨hz0, rfl⟩ | ⟨hz0, hx0, hx1⟩ | ⟨m, hm1, rfl, hhi, hlo⟩ |
      ⟨m, hm1, _, _, ⟨hmx, hxm1⟩, hz_zero⟩)
    · have hcut0 : feedbackCutoff (0 : ℝ) = 1 := by simpa using feedbackCutoff_natCast 0
      refine ⟨le_rfl, fun i hi hiM ↦ ?_⟩
      have hi_eq : i = 1 := by omega
      subst hi_eq
      rw [hcut0]
      exact ⟨fun hpos ↦ absurd hpos (not_lt_of_ge hz0.le), fun _ ↦ by
        rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp⟩
    · refine ⟨hx0, fun i hi hiM ↦ ?_⟩
      have hM1 : 1 ≤ feedbackCutoff x := feedbackCutoff_pos x
      have hjoinM := feedbackJoinProb_add_one_eq_zero_of_le hx0 le_rfl
      have hz1 : feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) 1 1 = 0 :=
        (feedbackPayoffR_one_one_eq_of_le_one v hM1 hlam.le hmu hq0 hq1.le hα.le hx0 hx1).trans hz0
      rcases hi.eq_or_lt with rfl | hi2
      · exact ⟨fun hpos ↦ absurd hz1 hpos.ne', fun hneg ↦ absurd hz1 hneg.ne⟩
      · refine ⟨fun hpos ↦ ?_, fun _ ↦ ?_⟩
        · linarith [feedbackPayoffR_diag_antitone v hlam.le hmu hq0 hq1.le hα.le hjoinM
            le_rfl hi2.le hiM]
        · rcases hx1.lt_or_eq with hlt1 | rfl
          · have hfl0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hlt1⟩
            exact feedbackJoinProb_of_add_two_le x (by omega)
          · rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]
            exact ite_eq_right_iff.mpr fun h ↦ by omega
    · have hcut_m : feedbackCutoff (m : ℝ) = m + 1 := feedbackCutoff_natCast m
      have hjoin_m1 : feedbackJoinProb (m : ℝ) (((m + 1 : ℕ) : ℤ) + 1) = 0 := by
        rw [feedbackJoinProb_natCast_eq]; simp
      have heq_m := feedbackPayoffR_eq_feedbackPayoffN_of_natCast (m := m) (v := v)
        hlam.le hmu hq0 hq1.le hα.le hm1 le_rfl
      have hlo' : 0 ≤ feedbackPayoffR lam mu q alpha v (m : ℝ) (m + 1) m m := by
        rwa [heq_m.2, ← heq_m.1]
      refine ⟨Nat.cast_nonneg m, fun i hi hiM ↦ ?_⟩
      rw [hcut_m] at hiM ⊢
      by_cases him : i ≤ m
      · refine ⟨fun _ ↦ ?_, fun hneg ↦ ?_⟩
        · rw [feedbackJoinProb_natCast_eq]; simp [him]
        · linarith [feedbackPayoffR_diag_antitone v hlam.le hmu hq0 hq1.le hα.le hjoin_m1
            hi him (Nat.le_succ m)]
      · have hi_eq : i = m + 1 := by omega
        subst hi_eq
        exact ⟨fun hpos ↦ absurd hpos (not_lt_of_ge hhi),
          fun _ ↦ by rw [feedbackJoinProb_natCast_eq]; simp⟩
    · have hx0 : 0 ≤ x := (Nat.cast_nonneg m).trans hmx.le
      have hfl_nat : ⌊x⌋₊ = m := (Nat.floor_eq_iff hx0).mpr ⟨hmx.le, by exact_mod_cast hxm1⟩
      have hcut : feedbackCutoff x = m + 1 := congrArg (· + 1) hfl_nat
      have hfl : ⌊x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨hmx.le, by exact_mod_cast hxm1⟩
      have hjoinM : feedbackJoinProb x (((m + 1 : ℕ) : ℤ) + 1) = 0 :=
        feedbackJoinProb_add_two_zero_of_mem_Icc ⟨hmx.le, hxm1.le⟩
      refine ⟨hx0, fun i hi hiM ↦ ?_⟩
      rw [hcut] at hiM ⊢
      rcases lt_trichotomy i (m + 1) with hlt | rfl | hgt
      · have him : i ≤ m := by omega
        refine ⟨fun _ ↦ feedbackJoinProb_of_le x (by rw [hfl]; exact_mod_cast him), fun hneg ↦ ?_⟩
        linarith [feedbackPayoffR_diag_antitone v hlam.le hmu hq0 hq1.le hα.le hjoinM
          hi hlt.le le_rfl]
      · exact ⟨fun hpos ↦ absurd hz_zero hpos.ne', fun hneg ↦ absurd hz_zero hneg.ne⟩
      · omega

/-- Existence of a symmetric Nash equilibrium threshold $\widehat{x}_e \ge 0$ in the $R$-case for
all $\lambda > 0, \mu > 0, 0 < q < 1, \alpha > 0, v > 0$. -/
theorem exists_isFeedbackNashEqR {lam mu q alpha v : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha) (hv : 0 < v) :
    ∃ x : ℝ, IsFeedbackNashEqR lam mu q alpha v x := by
  let P : ℕ → Prop :=
    fun m ↦ feedbackPayoffR lam mu q alpha v (m : ℝ) (m + 1) (m + 1) (m + 1) ≤ 0
  have hexP : ∃ M : ℕ, P M := by
    have hr_nn : 0 ≤ mu / (mu + alpha) := div_nonneg hmu.le (by linarith)
    have hr_lt : mu / (mu + alpha) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
    obtain ⟨M, hM⟩ := ((tendsto_order.mp htend).2 v hv).exists
    refine ⟨M, ?_⟩
    have hjoin : feedbackJoinProb (M : ℝ) (((M + 1 : ℕ) : ℤ) + 1) = 0 := by
      rw [feedbackJoinProb_natCast_eq]; simp
    have hle := feedbackGammaEntryR_le_pow hlam.le hmu hq0 hq1.le hα.le hjoin
      (by omega : 1 ≤ M + 1) le_rfl le_rfl
    have hpow : (mu / (mu + alpha)) ^ (M + 1) ≤ (mu / (mu + alpha)) ^ M :=
      pow_le_pow_of_le_one hr_nn hr_lt.le (Nat.le_succ M)
    dsimp [P]
    rw [feedbackPayoffR_def]
    linarith
  classical
  have hexMin : ∃ m₀ : ℕ, P m₀ ∧ ∀ k < m₀, ¬ P k :=
    ⟨Nat.find hexP, Nat.find_spec hexP, fun _ hk ↦ Nat.find_min hexP hk⟩
  rcases hexMin with ⟨m₀, hm₀, hmin⟩
  cases m₀ with
  | zero =>
    have hm₀' : feedbackPayoffR lam mu q alpha v 0 1 1 1 ≤ 0 := by simpa [P] using hm₀
    rcases hm₀'.lt_or_eq with hlt | heq
    · exact ⟨0, (isFeedbackNashEqR_iff hlam hmu hq0 hq1 hα).mpr (Or.inl ⟨hlt, rfl⟩)⟩
    · exact ⟨0, (isFeedbackNashEqR_iff hlam hmu hq0 hq1 hα).mpr
        (Or.inr (Or.inl ⟨heq, Set.left_mem_Icc.mpr zero_le_one⟩))⟩
  | succ k =>
    have hk_not : ¬ P k := hmin k (Nat.lt_succ_self k)
    have hk_pos : 0 < feedbackPayoffR lam mu q alpha v (k : ℝ) (k + 1) (k + 1) (k + 1) :=
      not_le.mp hk_not
    cases k with
    | zero =>
      have hz11_1 : 0 ≤ feedbackPayoffR lam mu q alpha v 1 1 1 1 := by
        rw [feedbackPayoffR_one_one_eq_of_le_one v le_rfl hlam.le hmu hq0 hq1.le hα.le
          zero_le_one le_rfl]
        exact (by simpa using hk_pos : 0 < feedbackPayoffR lam mu q alpha v 0 1 1 1).le
      have hm₀' : feedbackPayoffR lam mu q alpha v ((1 : ℕ) : ℝ) 2 2 2 ≤ 0 := hm₀
      exact ⟨1, (isFeedbackNashEqR_iff hlam hmu hq0 hq1 hα).mpr
        (Or.inr (Or.inr (Or.inl ⟨1, le_rfl, by simp, hm₀', by simpa using hz11_1⟩)))⟩
    | succ j =>
      let m := j + 1
      have hm1 : 1 ≤ m := Nat.succ_pos j
      have hlo : 0 < feedbackPayoffR lam mu q alpha v (m : ℝ) (m + 1) (m + 1) (m + 1) := hk_pos
      have hm_next :
          feedbackPayoffR lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 2) (m + 2) (m + 2) ≤ 0 := hm₀
      by_cases hmid :
          0 ≤ feedbackPayoffR lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 1) (m + 1) (m + 1)
      · exact ⟨((m + 1 : ℕ) : ℝ), (isFeedbackNashEqR_iff hlam hmu hq0 hq1 hα).mpr
          (Or.inr (Or.inr (Or.inl ⟨m + 1, by omega, rfl, hm_next, hmid⟩)))⟩
      · have hhi :
            feedbackPayoffR lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 1) (m + 1) (m + 1) < 0 :=
          not_le.mp hmid
        obtain ⟨x₀, ⟨hx₀_mem, hx₀_zero⟩, _⟩ :=
          existsUnique_feedbackPayoffR_eq_zero hm1 hlam hmu hq0 hq1 hα hhi hlo
        exact ⟨x₀, (isFeedbackNashEqR_iff hlam hmu hq0 hq1 hα).mpr
          (Or.inr (Or.inr (Or.inr ⟨m, hm1, hhi, hlo, hx₀_mem, hx₀_zero⟩)))⟩

end RenegingEquilibrium

/-! ### 3. Equilibrium Threshold Comparison (`\label{corollary}`, Section 4) -/

section ThresholdComparison

private lemma eq_zero_payoff_two_two_neg {lam mu q alpha v : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha)
    (hz0 : feedbackPayoffN lam mu q alpha v 0 1 1 = 0) :
    feedbackPayoffN lam mu q alpha v 1 2 2 < 0 := by
  have hv_eq : v = mu * q / (alpha + mu * q) := by
    rw [feedbackPayoffN_def,
      feedbackGammaEntryN_one_one_of_le_one hlam.le hmu hq0 hq1.le hα.le le_rfl zero_le_one] at hz0
    linarith
  rw [feedbackPayoffN_def,
    feedbackGammaEntryN_two_two_of_le_one hlam.le hmu hq0 hq1.le hα.le zero_le_one le_rfl, hv_eq]
  have hd1 : 0 < alpha + mu * q := by positivity
  have hd2 : 0 < alpha ^ 2 + 2 * mu * alpha + 2 * mu ^ 2 * q - mu ^ 2 * q ^ 2 := by
    have hq2 : q ^ 2 < q := by nlinarith
    nlinarith [mul_pos hmu hα, sq_nonneg alpha, sq_pos_of_pos hmu]
  rw [sub_lt_zero, div_lt_div_iff₀ (mul_pos hd1 hd2) hd1]
  have hdiff : mu * q * ((alpha + mu * q) *
      (alpha ^ 2 + 2 * mu * alpha + 2 * mu ^ 2 * q - mu ^ 2 * q ^ 2)) -
      mu ^ 2 * q * (alpha + 2 * mu * q - mu * q ^ 2) * (alpha + mu * q) =
      mu * q * alpha * (alpha + mu * q) * (alpha + mu) := by ring
  have hpos : 0 < mu * q * alpha * (alpha + mu * q) * (alpha + mu) :=
    mul_pos (mul_pos (mul_pos (mul_pos hmu hq0) hα) hd1) (by linarith)
  linarith

/-- **Corollary** (Section 4, lines 495–530): Under identical parameter settings with
$\lambda > 0, \mu > 0, 0 < q < 1, \alpha > 0$, whenever $z_{1,1}^{(0)}(\alpha) \ne 0$ (excluding
the indifferent $[0, 1]$ continuum at $z_{1,1}^{(0)}(\alpha) = 0$), every $N$-case Nash equilibrium
$x_e$ and $R$-case Nash equilibrium $\widehat{x}_e$ satisfy $x_e \le \widehat{x}_e$. -/
theorem feedbackNashEq_le_reneging {lam mu q alpha v xN xR : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha)
    (hz0_ne : feedbackPayoffN lam mu q alpha v 0 1 1 ≠ 0)
    (hN : IsFeedbackNashEqN lam mu q alpha v xN)
    (hR : IsFeedbackNashEqR lam mu q alpha v xR) :
    xN ≤ xR := by
  have hz1_eq_0 : feedbackPayoffR lam mu q alpha v 0 1 1 1 =
      feedbackPayoffN lam mu q alpha v 0 1 1 := by
    rw [feedbackPayoffR_def, feedbackPayoffN_def,
      feedbackGammaEntryR_one_one_of_le_one le_rfl hlam.le hmu hq0 hq1.le hα.le le_rfl zero_le_one,
      feedbackGammaEntryN_one_one_of_le_one hlam.le hmu hq0 hq1.le hα.le le_rfl zero_le_one]
  by_contra hlt_NR_not
  have hlt_NR : xR < xN := not_le.mp hlt_NR_not
  rcases (isFeedbackNashEqR_iff hlam hmu hq0 hq1 hα).mp hR with
    ⟨hzR0, rfl⟩ | ⟨hzR0, _⟩ | ⟨mR, hmR1, rfl, hhiR, _⟩ |
    ⟨mR, hmR1, _, _, ⟨hmR_lt, hxR_lt⟩, hzR_zero⟩
  · have hzN0 : feedbackPayoffN lam mu q alpha v 0 1 1 < 0 := hz1_eq_0 ▸ hzR0
    rcases (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mp hN with
      ⟨_, rfl⟩ | ⟨heq, _⟩ | ⟨mN, hmN1, rfl, _, hloN⟩ | ⟨mN, hmN1, _, hloN, _, _⟩
    · exact hlt_NR.false
    · exact hzN0.ne heq
    · have h1 := feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le
        (Nat.cast_nonneg mN) le_rfl hmN1
      have h2 := feedbackPayoffN_anti_threshold v hlam.le hmu hq0 hq1.le hα.le
        le_rfl (Nat.cast_nonneg mN) 1 1
      linarith
    · have h1 := feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le
        (Nat.cast_nonneg mN) le_rfl (by omega : 1 ≤ mN + 1)
      have h2 := feedbackPayoffN_anti_threshold v hlam.le hmu hq0 hq1.le hα.le
        le_rfl (Nat.cast_nonneg mN) 1 1
      linarith
  · exact hz0_ne (hz1_eq_0 ▸ hzR0)
  · have hzN_mR : feedbackPayoffN lam mu q alpha v (mR : ℝ) (mR + 1) (mR + 1) ≤ 0 := by
      have hle := feedbackPayoffN_le_feedbackPayoffR (v := v)
        hlam.le hmu hq0 hq1.le hα.le (Nat.cast_nonneg mR) (by omega : 1 ≤ mR + 1)
        (by rw [feedbackCutoff_natCast])
      rw [feedbackCutoff_natCast] at hle
      exact hle.trans hhiR
    rcases (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mp hN with
      ⟨_, rfl⟩ | ⟨heq, _⟩ | ⟨mN, hmN1, rfl, _, hloN⟩ | ⟨mN, hmN1, _, hloN, ⟨_, hxN_lt⟩, _⟩
    · linarith [show (0 : ℝ) ≤ (mR : ℝ) from Nat.cast_nonneg mR]
    · exact hz0_ne heq
    · have hm_gt : mR + 1 ≤ mN := by
        have : mR < mN := by exact_mod_cast hlt_NR
        omega
      have hstrict : feedbackPayoffN lam mu q alpha v ((mR + 1 : ℕ) : ℝ) (mR + 1) (mR + 1) <
          feedbackPayoffN lam mu q alpha v (mR : ℝ) (mR + 1) (mR + 1) := by
        rw [feedbackPayoffN_def, feedbackPayoffN_def]
        refine sub_lt_sub_right (strictAntiOn_feedbackGammaEntryN_Icc hmR1 hlam hmu hq0 hq1 hα
          (Set.left_mem_Icc.mpr (by linarith)) ?_ ?_) v
        · rw [show ((mR + 1 : ℕ) : ℝ) = (mR : ℝ) + 1 by push_cast; ring]
          exact Set.right_mem_Icc.mpr (by linarith)
        · exact_mod_cast Nat.lt_succ_self mR
      have hle1 := feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le
        (Nat.cast_nonneg mN) (by omega : 1 ≤ mR + 1) hm_gt
      have hle2 := feedbackPayoffN_anti_threshold v (x₁ := ((mR + 1 : ℕ) : ℝ)) (x₂ := (mN : ℝ))
        hlam.le hmu hq0 hq1.le hα.le (Nat.cast_nonneg (mR + 1)) (by exact_mod_cast hm_gt)
        (mR + 1) (mR + 1)
      linarith
    · have hm_le : mR ≤ mN := by
        have : (mR : ℝ) < ((mN + 1 : ℕ) : ℝ) :=
          hlt_NR.trans (by simpa [Nat.cast_add, Nat.cast_one] using hxN_lt)
        have : mR < mN + 1 := by exact_mod_cast this
        omega
      have hle1 := feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le
        (Nat.cast_nonneg mN) (by omega : 1 ≤ mR + 1) (Nat.succ_le_succ hm_le)
      have hle2 := feedbackPayoffN_anti_threshold v (x₁ := (mR : ℝ)) (x₂ := (mN : ℝ))
        hlam.le hmu hq0 hq1.le hα.le (Nat.cast_nonneg mR) (by exact_mod_cast hm_le)
        (mR + 1) (mR + 1)
      linarith
  · have hxR0 : 0 ≤ xR := (Nat.cast_nonneg mR).trans hmR_lt.le
    have hcut_xR : feedbackCutoff xR = mR + 1 := by
      rw [feedbackCutoff_def]
      exact congrArg (· + 1) ((Nat.floor_eq_iff hxR0).mpr ⟨hmR_lt.le, by exact_mod_cast hxR_lt⟩)
    have hzN_xR : feedbackPayoffN lam mu q alpha v xR (mR + 1) (mR + 1) ≤ 0 := by
      have hle := feedbackPayoffN_le_feedbackPayoffR (v := v)
        hlam.le hmu hq0 hq1.le hα.le hxR0 (by omega : 1 ≤ mR + 1) (by rw [hcut_xR])
      rw [hcut_xR, hzR_zero] at hle
      exact hle
    rcases (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mp hN with
      ⟨_, rfl⟩ | ⟨heq, _⟩ | ⟨mN, hmN1, rfl, _, hloN⟩ |
      ⟨mN, hmN1, _, hloN, ⟨hmN_lt, hxN_lt⟩, hzN_zero⟩
    · linarith
    · exact hz0_ne heq
    · have hm_gt : mR + 1 ≤ mN := by
        have : (mR : ℝ) < (mN : ℝ) := hmR_lt.trans hlt_NR
        have : mR < mN := by exact_mod_cast this
        omega
      have hxR_lt_mR1 : xR < ((mR + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hxR_lt
      have hstrict : feedbackPayoffN lam mu q alpha v ((mR + 1 : ℕ) : ℝ) (mR + 1) (mR + 1) <
          feedbackPayoffN lam mu q alpha v xR (mR + 1) (mR + 1) := by
        rw [feedbackPayoffN_def, feedbackPayoffN_def]
        refine sub_lt_sub_right (strictAntiOn_feedbackGammaEntryN_Icc hmR1 hlam hmu hq0 hq1 hα
          ⟨hmR_lt.le, hxR_lt.le⟩ ?_ hxR_lt_mR1) v
        rw [show ((mR + 1 : ℕ) : ℝ) = (mR : ℝ) + 1 by push_cast; ring]
        exact Set.right_mem_Icc.mpr (by linarith)
      have hle1 := feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le
        (Nat.cast_nonneg mN) (by omega : 1 ≤ mR + 1) hm_gt
      have hle2 := feedbackPayoffN_anti_threshold v (x₁ := ((mR + 1 : ℕ) : ℝ)) (x₂ := (mN : ℝ))
        hlam.le hmu hq0 hq1.le hα.le (Nat.cast_nonneg (mR + 1)) (by exact_mod_cast hm_gt)
        (mR + 1) (mR + 1)
      linarith
    · rcases lt_or_ge mR mN with hm_lt | hm_ge
      · have hxR_lt_mN : xR < (mN : ℝ) := hxR_lt.trans_le (by exact_mod_cast hm_lt)
        have hle1 := feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le
          (Nat.cast_nonneg mN) (by omega : 1 ≤ mR + 1) (by omega : mR + 1 ≤ mN + 1)
        have hle2 := feedbackPayoffN_anti_threshold v hlam.le hmu hq0 hq1.le hα.le
          hxR0 hxR_lt_mN.le (mR + 1) (mR + 1)
        linarith
      · have hm_eq : mN = mR := by
          have : (mR : ℝ) < ((mN + 1 : ℕ) : ℝ) :=
            hmR_lt.trans (hlt_NR.trans (by simpa [Nat.cast_add, Nat.cast_one] using hxN_lt))
          have : mR < mN + 1 := by exact_mod_cast this
          omega
        subst hm_eq
        have hstrict : feedbackPayoffN lam mu q alpha v xN (mN + 1) (mN + 1) <
            feedbackPayoffN lam mu q alpha v xR (mN + 1) (mN + 1) := by
          rw [feedbackPayoffN_def, feedbackPayoffN_def]
          exact sub_lt_sub_right (strictAntiOn_feedbackGammaEntryN_Icc hmN1 hlam hmu hq0 hq1 hα
            ⟨hmR_lt.le, hxR_lt.le⟩ ⟨hmN_lt.le, hxN_lt.le⟩ hlt_NR) v
        linarith

/-- Existential form of the Section 4 Corollary holding across all parameters without excluding
the indifferent tie $z_{1,1}^{(0)}(\alpha) = 0$: for every $N$-case equilibrium $x_e$, there exists
an $R$-case equilibrium $\widehat{x}_e \ge x_e$. -/
theorem exists_isFeedbackNashEqR_ge_of_isFeedbackNashEqN {lam mu q alpha v xN : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha) (hv : 0 < v)
    (hN : IsFeedbackNashEqN lam mu q alpha v xN) :
    ∃ xR : ℝ, IsFeedbackNashEqR lam mu q alpha v xR ∧ xN ≤ xR := by
  by_cases hz0 : feedbackPayoffN lam mu q alpha v 0 1 1 = 0
  · have hzR0 : feedbackPayoffR lam mu q alpha v 0 1 1 1 = 0 := by
      rwa [feedbackPayoffR_def,
        feedbackGammaEntryR_one_one_of_le_one le_rfl hlam.le hmu hq0 hq1.le hα.le le_rfl
          zero_le_one,
        ← feedbackGammaEntryN_one_one_of_le_one hlam.le hmu hq0 hq1.le hα.le le_rfl zero_le_one,
        ← feedbackPayoffN_def]
    have hz2_neg := eq_zero_payoff_two_two_neg hlam hmu hq0 hq1 hα hz0
    rcases (isFeedbackNashEqN_iff hlam hmu hq0 hq1 hα).mp hN with
      ⟨hlt, _⟩ | ⟨_, hx_mem⟩ | ⟨m, hm1, rfl, _, hlo⟩ | ⟨m, hm1, _, hlo, _, _⟩
    · exact absurd hz0 hlt.ne
    · exact ⟨xN, (isFeedbackNashEqR_iff hlam hmu hq0 hq1 hα).mpr
        (Or.inr (Or.inl ⟨hzR0, hx_mem⟩)), le_rfl⟩
    · rcases eq_or_lt_of_le hm1 with rfl | hm2
      · exact ⟨1, (isFeedbackNashEqR_iff hlam hmu hq0 hq1 hα).mpr
          (Or.inr (Or.inl ⟨hzR0, zero_le_one, le_rfl⟩)), by norm_num⟩
      · have h1 := feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le
          (Nat.cast_nonneg m) (by omega : 1 ≤ 2) hm2
        have h2 := feedbackPayoffN_anti_threshold v hlam.le hmu hq0 hq1.le hα.le
          zero_le_one (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) 2 2
        linarith
    · have h1 := feedbackPayoffN_diag_antitone v hlam.le hmu hq0 hq1.le hα.le
        (Nat.cast_nonneg m) (by omega : 1 ≤ 2) (by omega : 2 ≤ m + 1)
      have h2 := feedbackPayoffN_anti_threshold v hlam.le hmu hq0 hq1.le hα.le
        zero_le_one (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) 2 2
      linarith
  · obtain ⟨xR, hR⟩ := exists_isFeedbackNashEqR hlam hmu hq0 hq1 hα hv
    exact ⟨xR, hR, feedbackNashEq_le_reneging hlam hmu hq0 hq1 hα hz0 hN hR⟩

/-- **Boundary Counterexample** (`README.md#formalization-notes`, Section 4 Corollary proof line
518):
With $\lambda = 1, \mu = 1, q = 1/2, \alpha = 1/2, v = 1/3$, and $m = 1$, all standing hypotheses
hold and $z_{2,2}^{(1)}(\alpha) = -1/48 < 0 = \widehat{z}_{2,2}^{(2, 1)}(\alpha)$ satisfies the
second bullet hypothesis
$z_{m+1,m+1}^{(m)}(\alpha) < 0 \le \widehat{z}_{m+1,m+1}^{(m+1, m)}(\alpha)$ of lines 510–518, yet
the unique Nash equilibria in both models coincide at $x_e = \widehat{x}_e = 1$ rather than
satisfying $1 < \widehat{x}_e$. -/
theorem exists_feedbackNashEq_reneging_eq_int :
    ∃ (lam mu q alpha v : ℝ),
      0 < lam ∧ 0 < mu ∧ 0 < q ∧ q < 1 ∧ 0 < alpha ∧ 0 < v ∧
      feedbackPayoffN lam mu q alpha v 1 2 2 < 0 ∧
      0 ≤ feedbackPayoffR lam mu q alpha v 1 2 2 2 ∧
      (∀ x, IsFeedbackNashEqN lam mu q alpha v x ↔ x = 1) ∧
      (∀ x, IsFeedbackNashEqR lam mu q alpha v x ↔ x = 1) := by
  have hjoin : feedbackJoinProb (1 : ℝ) (((2 : ℕ) : ℤ) + 1) = 0 := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
  let cand : FeedbackTransient 2 → ℝ := fun s ↦
    if s.pos = 1 ∧ s.total = 1 then 1 / 2
    else if s.pos = 1 ∧ s.total = 2 then 4 / 9
    else 1 / 3
  have hpoiss :
      ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith 2 1 1 (1 / 2) (1 / 2) 1) *ᵥ cand =
        feedbackExitRewardVec 1 1 (1 / 2) (1 / 2) 2 := by
    ext t
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
      sum_feedbackTransProbRWith_mul 1 1 (1 / 2) (1 / 2) 1 hjoin cand t,
      feedbackExitRewardVec_apply]
    have ht_cases : (t.pos = 1 ∧ t.total = 1) ∨ (t.pos = 1 ∧ t.total = 2) ∨
        (t.pos = 2 ∧ t.total = 2) := by
      have := t.pos_ge; have := t.pos_le; have := t.total_le; omega
    have hj1 : feedbackJoinProb (1 : ℝ) (1 : ℤ) = 1 := by
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
    have hj2 : feedbackJoinProb (1 : ℝ) (2 : ℤ) = 0 := by
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
    have hj3 : feedbackJoinProb (1 : ℝ) (3 : ℤ) = 0 := by
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]; simp
    rcases ht_cases with ⟨hp, htot⟩ | ⟨hp, htot⟩ | ⟨hp, htot⟩
    · have hlt2 : t.total < 2 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hlt2),
        ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have htot' : (t.total : ℤ) + 1 = 2 := by omega
      rw [htot', hj2]
      dsimp [cand]; simp only [hp, htot, and_self, ↓reduceIte]; norm_num
    · have hlt2 : ¬ t.total < 2 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_right_of_eq_false (eq_false hlt2),
        ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have htot' : (t.total : ℤ) + 1 = 3 := by omega
      rw [htot', hj3]
      dsimp [cand]; simp only [hp, htot, and_self, ↓reduceIte]; norm_num
    · have hne1 : t.pos ≠ 1 := by omega
      have hlt2 : ¬ t.total < 2 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hne1), dite_eq_right_of_eq_false (eq_false hlt2),
        ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
      have htot' : (t.total : ℤ) + 1 = 3 := by omega
      have htot0 : (t.total : ℤ) = 2 := by omega
      rw [htot', htot0, hj2, hj3]
      dsimp [cand]; simp only [hp, htot, and_self, ↓reduceIte]; norm_num
  have hcand_eq := eq_feedbackGammaRWith_of_poisson (M := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hjoin hpoiss
  have hz22_1 : feedbackPayoffN 1 1 (1 / 2) (1 / 2) (1 / 3) 1 2 2 = -1 / 48 := by
    rw [feedbackPayoffN_def,
      feedbackGammaEntryN_two_two_of_le_one (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) zero_le_one le_rfl]
    norm_num
  have hzR22_1 : feedbackPayoffR 1 1 (1 / 2) (1 / 2) (1 / 3) 1 2 2 2 = 0 := by
    rw [feedbackPayoffR_def, feedbackGammaEntryR_def,
      dite_eq_left_of_eq_true (eq_true ⟨by omega, le_rfl, le_rfl⟩), ← hcand_eq]
    dsimp [cand]; norm_num
  have hz11_0 : feedbackPayoffN 1 1 (1 / 2) (1 / 2) (1 / 3) 0 1 1 = 1 / 6 := by
    rw [feedbackPayoffN_def,
      feedbackGammaEntryN_one_one_of_le_one (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) le_rfl zero_le_one]
    norm_num
  have hz11_1 : feedbackPayoffN 1 1 (1 / 2) (1 / 2) (1 / 3) 1 1 1 = 1 / 6 := by
    rw [feedbackPayoffN_one_one_eq_of_le_one (1 / 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl, hz11_0]
  have hzR11_0 : feedbackPayoffR 1 1 (1 / 2) (1 / 2) (1 / 3) 0 1 1 1 = 1 / 6 := by
    rw [feedbackPayoffR_def,
      feedbackGammaEntryR_one_one_of_le_one le_rfl (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) le_rfl zero_le_one]
    norm_num
  have hzR11_1 : feedbackPayoffR 1 1 (1 / 2) (1 / 2) (1 / 3) 1 1 1 1 = 1 / 6 := by
    rw [feedbackPayoffR_one_one_eq_of_le_one (1 / 3) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl, hzR11_0]
  refine ⟨1, 1, 1 / 2, 1 / 2, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by linarith, by linarith, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      rcases (isFeedbackNashEqN_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).mp hx with
        ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨m, hm1, rfl, _, hlo⟩ | ⟨m, hm1, _, hlo, _, _⟩
      · linarith
      · linarith
      · rcases eq_or_lt_of_le hm1 with rfl | hm2
        · simp
        · have h1 := feedbackPayoffN_diag_antitone (1 / 3) (lam := 1) (mu := 1) (q := 1 / 2)
            (alpha := 1 / 2) (x := (m : ℝ))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (Nat.cast_nonneg m) (by omega : 1 ≤ 2) hm2
          have h2 := feedbackPayoffN_anti_threshold (1 / 3) (lam := 1) (mu := 1) (q := 1 / 2)
            (alpha := 1 / 2) (x₁ := 1) (x₂ := (m : ℝ))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            zero_le_one (by exact_mod_cast hm1) 2 2
          linarith
      · have h1 := feedbackPayoffN_diag_antitone (1 / 3) (lam := 1) (mu := 1) (q := 1 / 2)
          (alpha := 1 / 2) (x := (m : ℝ))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Nat.cast_nonneg m) (by omega : 1 ≤ 2) (by omega : 2 ≤ m + 1)
        have h2 := feedbackPayoffN_anti_threshold (1 / 3) (lam := 1) (mu := 1) (q := 1 / 2)
          (alpha := 1 / 2) (x₁ := 1) (x₂ := (m : ℝ))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          zero_le_one (by exact_mod_cast hm1) 2 2
        linarith
    · rintro rfl
      refine (isFeedbackNashEqN_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).mpr
        (Or.inr (Or.inr (Or.inl ⟨1, le_rfl, by simp, ?_, ?_⟩)))
      · rw [Nat.cast_one]; linarith
      · rw [Nat.cast_one]; linarith
  · intro x
    constructor
    · intro hx
      rcases (isFeedbackNashEqR_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).mp hx with
        ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨m, hm1, rfl, _, hlo⟩ | ⟨m, hm1, _, hlo, _, _⟩
      · linarith
      · linarith
      · rcases eq_or_lt_of_le hm1 with rfl | hm2
        · simp
        · have heq_m := (feedbackPayoffR_eq_feedbackPayoffN_of_natCast (m := m) (lam := 1)
            (mu := 1) (q := 1 / 2) (alpha := 1 / 2) (v := 1 / 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by omega : 1 ≤ m) le_rfl).1
          have h1 := feedbackPayoffN_diag_antitone (1 / 3) (lam := 1) (mu := 1) (q := 1 / 2)
            (alpha := 1 / 2) (x := (m : ℝ))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (Nat.cast_nonneg m) (by omega : 1 ≤ 2) hm2
          have h2 := feedbackPayoffN_anti_threshold (1 / 3) (lam := 1) (mu := 1) (q := 1 / 2)
            (alpha := 1 / 2) (x₁ := 1) (x₂ := (m : ℝ))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            zero_le_one (by exact_mod_cast hm1) 2 2
          linarith
      · rcases eq_or_lt_of_le hm1 with rfl | hm2
        · simp only [Nat.cast_one] at hlo
          linarith
        · have hjoin_m1 : feedbackJoinProb (m : ℝ) (((m + 1 : ℕ) : ℤ) + 1) = 0 := by
            rw [feedbackJoinProb_natCast_eq]; simp
          have hdiagR := feedbackPayoffR_diag_antitone (1 / 3) (M := m + 1) (lam := 1) (mu := 1)
            (q := 1 / 2) (alpha := 1 / 2) (x := (m : ℝ))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hjoin_m1
            (by omega : 1 ≤ m) (Nat.le_succ m) le_rfl
          have heq_m := (feedbackPayoffR_eq_feedbackPayoffN_of_natCast (m := m) (lam := 1)
            (mu := 1) (q := 1 / 2) (alpha := 1 / 2) (v := 1 / 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by omega : 1 ≤ m) le_rfl).2
          have h1 := feedbackPayoffN_diag_antitone (1 / 3) (lam := 1) (mu := 1) (q := 1 / 2)
            (alpha := 1 / 2) (x := (m : ℝ))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (Nat.cast_nonneg m) (by omega : 1 ≤ 2) hm2
          have h2 := feedbackPayoffN_anti_threshold (1 / 3) (lam := 1) (mu := 1) (q := 1 / 2)
            (alpha := 1 / 2) (x₁ := 1) (x₂ := (m : ℝ))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            zero_le_one (by exact_mod_cast hm1) 2 2
          linarith
    · rintro rfl
      refine (isFeedbackNashEqR_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).mpr
        (Or.inr (Or.inr (Or.inl ⟨1, le_rfl, by simp, ?_, ?_⟩)))
      · rw [Nat.cast_one]; linarith
      · rw [Nat.cast_one]; linarith

end ThresholdComparison

end Papers.arxiv_2507_11263
