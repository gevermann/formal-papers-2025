module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia Tkachenko, Haitao Wang,
   "Computing Maximum Cliques in Unit Disk Graphs", arXiv:2506.21926,
   https://arxiv.org/abs/2506.21926. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21926.ConvexSetup

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1--4.2: Sweep Cliques, Relaxed Lower Clique, and Bounded Updates

Formalization of Observation 2, Lemmas 3--8, and Definition 1 (`main.tex:514-516`)
of Anastasiia Tkachenko and Haitao Wang, *"Computing Maximum Cliques in Unit Disk Graphs"*
(`arXiv:2506.21926`).

## Main definitions

* `ConvexSweepSetup.upperClique`, `ConvexSweepSetup.lowerClique`, `ConvexSweepSetup.sweepSet`:
  the sets $S_u(i)$, $S_l(i)$, and $S(i) = S_u(i) \cup S_l(i)$.
* `transitionInsertCount`, `transitionDeleteCount`: counts of insertions and deletions of a point
  along a sweep index range.
* `ConvexSweepSetup.qStar`, `ConvexSweepSetup.regionR1`, `ConvexSweepSetup.regionR2`: the
  partition of the right half of $D_{p^*}$ by $\partial D_{q^*}$ ($q^* = (x(p^*), y(p^*) - 1)$).
* `ConvexSweepSetup.relaxedLowerClique`: the relaxed lower clique $S_l'(i)$ (`main.tex:481`).
* `ConvexSweepSetup.relaxedSweepSet`: Definition 1 (`main.tex:514-516`),
  $S'(i) = S_u(i) \cup S_l'(i)$.

## Main results

* `ConvexSweepSetup.observation_up_clique`: Observation 2, both
  $S_u(i)$ and $S_l(i)$ are cliques.
* `ConvexSweepSetup.lemma_upClique`: Lemma 3, every point is inserted
  into or deleted from $S_u(i)$ at most once.
* `ConvexSweepSetup.lemma_lowerfirsthalf`: Lemma 4, every point
  is deleted from $S_l(i)$ at most once on $[0, h]$.
* `ConvexSweepSetup.lemma_IIpoints`: Lemma 5, every $p \in P_l \cap R_2$
  satisfies $|p p_i| \le 1$ for all $p_i \in P_u$ with $x(p) < x(p_i)$.
* `ConvexSweepSetup.lemma_lowerclique`: Lemma 6,
  $S_l(i) \subseteq S_l'(i)$ and $S_l'(i)$ is a clique.
* `ConvexSweepSetup.lemma_relaxed_loClique`: Lemma 7, every
  point undergoes at most $2$ insertions and $2$ deletions in $S_l'(i)$.
* `ConvexSweepSetup.lemma_combine`: Lemma 8, every point undergoes at
  most $2$ insertions and $2$ deletions in $S'(i)$, and `sum_relaxedSweepSet_updates_le` bounds
  the total sweep updates by $4 |P|$.
-/

public section

namespace Papers.arxiv_2506_21926

/-! ### Transition counting helpers for Lemmas 3, 4, 7, and 8 -/

/-- Number of insertions (transitions from `¬ P (i - 1)` to `P i`) for `i ∈ (a, b]`. -/
noncomputable def transitionInsertCount (P : ℕ → Prop) (a b : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc a b).filter fun i ↦ ¬ P (i - 1) ∧ P i).card

/-- Number of deletions (transitions from `P (i - 1)` to `¬ P i`) for `i ∈ (a, b]`. -/
noncomputable def transitionDeleteCount (P : ℕ → Prop) (a b : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc a b).filter fun i ↦ P (i - 1) ∧ ¬ P i).card

private lemma transitionInsertCount_congr {P Q : ℕ → Prop} {a b : ℕ}
    (h : ∀ n, a ≤ n → n ≤ b → (P n ↔ Q n)) :
    transitionInsertCount P a b = transitionInsertCount Q a b := by
  classical
  simp only [transitionInsertCount]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor <;> rintro ⟨⟨h1, h2⟩, hp1, hp2⟩
  · exact ⟨⟨h1, h2⟩, (h (i - 1) (by omega) (by omega)).not.mp hp1,
      (h i (by omega) h2).mp hp2⟩
  · exact ⟨⟨h1, h2⟩, (h (i - 1) (by omega) (by omega)).not.mpr hp1,
      (h i (by omega) h2).mpr hp2⟩

private lemma transitionDeleteCount_congr {P Q : ℕ → Prop} {a b : ℕ}
    (h : ∀ n, a ≤ n → n ≤ b → (P n ↔ Q n)) :
    transitionDeleteCount P a b = transitionDeleteCount Q a b := by
  classical
  simp only [transitionDeleteCount]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor <;> rintro ⟨⟨h1, h2⟩, hp1, hp2⟩
  · exact ⟨⟨h1, h2⟩, (h (i - 1) (by omega) (by omega)).mp hp1,
      (h i (by omega) h2).not.mp hp2⟩
  · exact ⟨⟨h1, h2⟩, (h (i - 1) (by omega) (by omega)).mpr hp1,
      (h i (by omega) h2).not.mpr hp2⟩

private lemma transition_counts_le_one_of_permanent_off (P : ℕ → Prop) {a b : ℕ}
    (hperm : ∀ i ∈ Finset.Ioc a b, P (i - 1) → ¬ P i → ∀ j ∈ Finset.Ioc i b, ¬ P j) :
    transitionDeleteCount P a b ≤ 1 ∧ transitionInsertCount P a b ≤ 1 := by
  classical
  constructor
  · simp only [transitionDeleteCount]
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    simp only [Finset.mem_filter] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · by_cases hjeq : i = j - 1
      · exact hi.2.2 (hjeq ▸ hj.2.1)
      · exact hperm i hi.1 hi.2.1 hi.2.2 (j - 1)
          (Finset.mem_Ioc.mpr ⟨by simp only [Finset.mem_Ioc] at hi hj; omega,
            by simp only [Finset.mem_Ioc] at hi hj; omega⟩) hj.2.1
    · by_cases hieq : j = i - 1
      · exact hj.2.2 (hieq ▸ hi.2.1)
      · exact hperm j hj.1 hj.2.1 hj.2.2 (i - 1)
          (Finset.mem_Ioc.mpr ⟨by simp only [Finset.mem_Ioc] at hi hj; omega,
            by simp only [Finset.mem_Ioc] at hi hj; omega⟩) hi.2.1
  · simp only [transitionInsertCount]
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    simp only [Finset.mem_filter] at hi hj
    by_contra hne
    wlog hij : i < j generalizing i j
    · exact this j i hj hi (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hne))
    have hex_del : ∃ k ∈ Finset.Ioc i (j - 1), P (k - 1) ∧ ¬ P k := by
      have hle : i ≤ j - 1 := by simp only [Finset.mem_Ioc] at hi hj; omega
      have hfalse : ¬ P (j - 1) := hj.2.1
      have htrue : P i := hi.2.2
      suffices ∀ d : ℕ, ¬ P (i + d) → ∃ k ∈ Finset.Ioc i (i + d), P (k - 1) ∧ ¬ P k by
        have h := this (j - 1 - i) (by rwa [Nat.add_sub_cancel' hle])
        rwa [Nat.add_sub_cancel' hle] at h
      intro d
      induction d with
      | zero => intro hf; exact absurd htrue (by simpa using hf)
      | succ d ih =>
        intro hf
        by_cases hprev : P (i + d)
        · exact ⟨i + d + 1, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, hprev, hf⟩
        · obtain ⟨k, hk, hkp⟩ := ih hprev
          exact ⟨k, Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hk).1,
            by have := (Finset.mem_Ioc.mp hk).2; omega⟩, hkp⟩
    obtain ⟨k, hk, hkprev, hknot⟩ := hex_del
    have hk_ab : k ∈ Finset.Ioc a b := by
      simp only [Finset.mem_Ioc] at hi hj hk ⊢; omega
    have hj_kb : j ∈ Finset.Ioc k b := by
      simp only [Finset.mem_Ioc] at hi hj hk ⊢; omega
    exact hperm k hk_ab hkprev hknot j hj_kb hj.2.2

private lemma transition_counts_split (P : ℕ → Prop) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    transitionInsertCount P a b = transitionInsertCount P a m + transitionInsertCount P m b ∧
    transitionDeleteCount P a b = transitionDeleteCount P a m + transitionDeleteCount P m b := by
  classical
  have hunion : Finset.Ioc a b = Finset.Ioc a m ∪ Finset.Ioc m b := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc a m) (Finset.Ioc m b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Ioc] at hx1 hx2; omega
  constructor
  · simp only [transitionInsertCount, hunion, Finset.filter_union]
    exact Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · simp only [transitionDeleteCount, hunion, Finset.filter_union]
    exact Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))

namespace ConvexSweepSetup

variable (cfg : ConvexSweepSetup)

/-! ### Definitions of $S_u(i)$, $S_l(i)$, $S(i)$, and Observation 2 (`obs:up_clique`) -/

/-- Upper clique $S_u(i) = \{p \in P_u : x(p) \le x(p_i) \wedge |p p_i| \le 1\}$. -/
noncomputable def upperClique (i : Fin cfg.upperCard) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact cfg.upperHull.filter fun p ↦
    xCoord p ≤ xCoord (cfg.upperPt i) ∧ dist p (cfg.upperPt i) ≤ 1

/-- Lower clique $S_l(i) = \{p \in P_l : x(p) \le x(p_i) \wedge |p p_i| \le 1\}$. -/
noncomputable def lowerClique (i : Fin cfg.upperCard) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact cfg.lowerHull.filter fun p ↦
    xCoord p ≤ xCoord (cfg.upperPt i) ∧ dist p (cfg.upperPt i) ≤ 1

/-- Exact sweep set $S(i) = S_u(i) \cup S_l(i)$. -/
noncomputable def sweepSet (i : Fin cfg.upperCard) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact cfg.upperClique i ∪ cfg.lowerClique i

/-- Membership in `cfg.upperClique i`. -/
theorem mem_upperClique_iff {i : Fin cfg.upperCard} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cfg.upperClique i ↔
      p ∈ cfg.upperHull ∧ xCoord p ≤ xCoord (cfg.upperPt i) ∧ dist p (cfg.upperPt i) ≤ 1 := by
  classical
  simp [upperClique]

/-- Membership in `cfg.lowerClique i`. -/
theorem mem_lowerClique_iff {i : Fin cfg.upperCard} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cfg.lowerClique i ↔
      p ∈ cfg.lowerHull ∧ xCoord p ≤ xCoord (cfg.upperPt i) ∧ dist p (cfg.upperPt i) ≤ 1 := by
  classical
  simp [lowerClique]

/-- Membership in `cfg.sweepSet i`. -/
theorem mem_sweepSet_iff {i : Fin cfg.upperCard} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cfg.sweepSet i ↔ p ∈ cfg.upperClique i ∨ p ∈ cfg.lowerClique i := by
  classical
  simp [sweepSet]

/-- $S_u(0) = \{p^*\}$. -/
theorem upperClique_zero : cfg.upperClique ⟨0, cfg.one_le_upperCard⟩ = {cfg.pStar} := by
  classical
  ext p
  simp only [upperClique, Finset.mem_filter, Finset.mem_singleton, cfg.upperPt_zero]
  constructor
  · rintro ⟨hp, hx, _⟩
    by_contra hne
    linarith [cfg.leftmost p (cfg.upperHull_subset hp) hne]
  · rintro rfl
    exact ⟨cfg.pStar_mem_upperHull, le_rfl, by simp⟩

/-- $S_l(0) = \emptyset$. -/
theorem lowerClique_zero : cfg.lowerClique ⟨0, cfg.one_le_upperCard⟩ = ∅ := by
  classical
  ext p
  simp only [lowerClique, Finset.mem_filter, cfg.upperPt_zero, Finset.notMem_empty, iff_false]
  rintro ⟨hp, hx, _⟩
  linarith [(cfg.xCoord_between_of_mem_lowerHull hp).1]

private lemma dist_le_one_of_monotone_slopes {p₁ p p' pᵢ : EuclideanSpace ℝ (Fin 2)}
    (h1 : xCoord p₁ < xCoord p) (h2 : xCoord p < xCoord p') (h3 : xCoord p' < xCoord pᵢ)
    (hd1 : dist p₁ p' ≤ 1) (hd2 : dist p pᵢ ≤ 1)
    (hmono : (chordSlope p₁ p > chordSlope p p' ∧ chordSlope p p' > chordSlope p' pᵢ) ∨
      (chordSlope p₁ p < chordSlope p p' ∧ chordSlope p p' < chordSlope p' pᵢ)) :
    dist p p' ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h1sq : (xCoord p₁ - xCoord p') ^ 2 + (yCoord p₁ - yCoord p') ^ 2 ≤ 1 :=
    (dist_le_one_iff_coords p₁ p').mp hd1
  have h2sq : (xCoord p - xCoord pᵢ) ^ 2 + (yCoord p - yCoord pᵢ) ^ 2 ≤ 1 :=
    (dist_le_one_iff_coords p pᵢ).mp hd2
  have hpp : 1 < (xCoord p - xCoord p') ^ 2 + (yCoord p - yCoord p') ^ 2 :=
    (one_lt_dist_iff_coords p p').mp hgt
  set a₁ := xCoord p - xCoord p₁
  set b₁ := yCoord p - yCoord p₁
  set a₂ := xCoord p' - xCoord p
  set b₂ := yCoord p' - yCoord p
  set a₃ := xCoord pᵢ - xCoord p'
  set b₃ := yCoord pᵢ - yCoord p'
  have ha₁ : 0 < a₁ := sub_pos.mpr h1
  have ha₂ : 0 < a₂ := sub_pos.mpr h2
  have ha₃ : 0 < a₃ := sub_pos.mpr h3
  have hid1 : (xCoord p₁ - xCoord p') ^ 2 + (yCoord p₁ - yCoord p') ^ 2 =
      (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + 2 * (a₁ * a₂ + b₁ * b₂) := by
    dsimp only [a₁, b₁, a₂, b₂]; ring
  have hid2 : (xCoord p - xCoord pᵢ) ^ 2 + (yCoord p - yCoord pᵢ) ^ 2 =
      (a₂ ^ 2 + b₂ ^ 2) + (a₃ ^ 2 + b₃ ^ 2) + 2 * (a₂ * a₃ + b₂ * b₃) := by
    dsimp only [a₂, b₂, a₃, b₃]; ring
  have hpp' : 1 < a₂ ^ 2 + b₂ ^ 2 := by
    have : (xCoord p - xCoord p') ^ 2 + (yCoord p - yCoord p') ^ 2 = a₂ ^ 2 + b₂ ^ 2 := by
      dsimp only [a₂, b₂]; ring
    linarith
  have hneg1 : b₁ * b₂ < 0 := by
    have hprod : 0 < a₁ * a₂ := mul_pos ha₁ ha₂
    nlinarith only [h1sq, hid1, hpp', hprod, sq_nonneg a₁, sq_nonneg b₁]
  have hneg2 : b₂ * b₃ < 0 := by
    have hprod : 0 < a₂ * a₃ := mul_pos ha₂ ha₃
    nlinarith only [h2sq, hid2, hpp', hprod, sq_nonneg a₃, sq_nonneg b₃]
  have hs1 : chordSlope p₁ p = b₁ / a₁ := rfl
  have hs2 : chordSlope p p' = b₂ / a₂ := rfl
  have hs3 : chordSlope p' pᵢ = b₃ / a₃ := rfl
  rw [hs1, hs2, hs3] at hmono
  have hb₂_ne : b₂ ≠ 0 := fun h ↦ by simp [h] at hneg1
  rcases hmono with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
  · have h1' : b₂ * a₁ < b₁ * a₂ := (div_lt_div_iff₀ ha₂ ha₁).mp hm1
    have h2' : b₃ * a₂ < b₂ * a₃ := (div_lt_div_iff₀ ha₃ ha₂).mp hm2
    rcases lt_or_gt_of_ne hb₂_ne with hb₂ | hb₂
    · have hb₃ : 0 < b₃ := by nlinarith only [hneg2, hb₂]
      have hpos : 0 < b₃ * a₂ := mul_pos hb₃ ha₂
      have hneg : b₂ * a₃ < 0 := mul_neg_of_neg_of_pos hb₂ ha₃
      linarith
    · have hb₁ : b₁ < 0 := by nlinarith only [hneg1, hb₂]
      have hneg : b₁ * a₂ < 0 := mul_neg_of_neg_of_pos hb₁ ha₂
      have hpos : 0 < b₂ * a₁ := mul_pos hb₂ ha₁
      linarith
  · have h1' : b₁ * a₂ < b₂ * a₁ := (div_lt_div_iff₀ ha₁ ha₂).mp hm1
    have h2' : b₂ * a₃ < b₃ * a₂ := (div_lt_div_iff₀ ha₂ ha₃).mp hm2
    rcases lt_or_gt_of_ne hb₂_ne with hb₂ | hb₂
    · have hb₁ : 0 < b₁ := by nlinarith only [hneg1, hb₂]
      have hpos : 0 < b₁ * a₂ := mul_pos hb₁ ha₂
      have hneg : b₂ * a₁ < 0 := mul_neg_of_neg_of_pos hb₂ ha₁
      linarith
    · have hb₃ : b₃ < 0 := by nlinarith only [hneg2, hb₂]
      have hneg : b₃ * a₂ < 0 := mul_neg_of_neg_of_pos hb₃ ha₂
      have hpos : 0 < b₂ * a₃ := mul_pos hb₂ ha₃
      linarith

/-- Observation 2 (`\label{obs:up_clique}`, `main.tex:275-296`): Both $S_u(i)$ and $S_l(i)$ are
cliques in $G(P)$. -/
theorem observation_up_clique (i : Fin cfg.upperCard) :
    IsUDGClique (cfg.upperClique i) ∧ IsUDGClique (cfg.lowerClique i) := by
  classical
  constructor
  · refine isUDGClique_of_forall_dist_le fun p hp p' hp' ↦ ?_
    simp only [upperClique, Finset.mem_filter] at hp hp'
    by_cases heq : p = p'
    · subst heq; simp
    · wlog hlt : xCoord p < xCoord p' generalizing p p'
      · have hgt : xCoord p' < xCoord p :=
          lt_of_le_of_ne (le_of_not_gt hlt)
            (cfg.distinctX p' (cfg.upperHull_subset hp'.1) p (cfg.upperHull_subset hp.1)
              (Ne.symm heq))
        rw [dist_comm]
        exact this p' p hp' hp (Ne.symm heq) hgt
      by_cases hp1 : p = cfg.pStar
      · subst hp1; rw [dist_comm]; exact cfg.inDisk p' (cfg.upperHull_subset hp'.1)
      by_cases hpi : p' = cfg.upperPt i
      · subst hpi; exact hp.2.2
      have h1 : xCoord cfg.pStar < xCoord p := cfg.leftmost p (cfg.upperHull_subset hp.1) hp1
      have h3 : xCoord p' < xCoord (cfg.upperPt i) :=
        lt_of_le_of_ne hp'.2.1
          (cfg.distinctX p' (cfg.upperHull_subset hp'.1) (cfg.upperPt i)
            (cfg.upperHull_subset (cfg.upperPt_mem i)) hpi)
      have hs1 := cfg.upperHull_slope_gt cfg.pStar_mem_upperHull hp.1 hp'.1 h1 hlt
      have hs2 := cfg.upperHull_slope_gt hp.1 hp'.1 (cfg.upperPt_mem i) hlt h3
      exact dist_le_one_of_monotone_slopes h1 hlt h3
        (by rw [dist_comm]; exact cfg.inDisk p' (cfg.upperHull_subset hp'.1)) hp.2.2
        (Or.inl ⟨hs1, hs2⟩)
  · refine isUDGClique_of_forall_dist_le fun p hp p' hp' ↦ ?_
    simp only [lowerClique, Finset.mem_filter] at hp hp'
    by_cases heq : p = p'
    · subst heq; simp
    · wlog hlt : xCoord p < xCoord p' generalizing p p'
      · have hgt : xCoord p' < xCoord p :=
          lt_of_le_of_ne (le_of_not_gt hlt)
            (cfg.distinctX p' (cfg.lowerHull_subset hp'.1) p (cfg.lowerHull_subset hp.1)
              (Ne.symm heq))
        rw [dist_comm]
        exact this p' p hp' hp (Ne.symm heq) hgt
      have h1 : xCoord cfg.pStar < xCoord p := (cfg.xCoord_between_of_mem_lowerHull hp.1).1
      have hpi : p' ≠ cfg.upperPt i := fun h ↦
        (Finset.disjoint_left.mp cfg.disjoint_upperHull_lowerHull) (h ▸ cfg.upperPt_mem i) hp'.1
      have h3 : xCoord p' < xCoord (cfg.upperPt i) :=
        lt_of_le_of_ne hp'.2.1
          (cfg.distinctX p' (cfg.lowerHull_subset hp'.1) (cfg.upperPt i)
            (cfg.upperHull_subset (cfg.upperPt_mem i)) hpi)
      have hs1 := cfg.lowerHull_slope_lt cfg.pStar_mem hp.1 (cfg.lowerHull_subset hp'.1) h1 hlt
      have hs2 := cfg.lowerHull_slope_lt (cfg.lowerHull_subset hp.1) hp'.1
        (cfg.upperHull_subset (cfg.upperPt_mem i)) hlt h3
      exact dist_le_one_of_monotone_slopes h1 hlt h3
        (by rw [dist_comm]; exact cfg.inDisk p' (cfg.lowerHull_subset hp'.1)) hp.2.2
        (Or.inr ⟨hs1, hs2⟩)

/-! ### Membership predicates and Lemma 3 (`lem:upClique`) -/

/-- Membership predicate for `p ∈ S_u(n)` indexed by `n : ℕ`. -/
def inUpperClique (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ) : Prop :=
  ∃ h : n < cfg.upperCard, p ∈ cfg.upperClique ⟨n, h⟩

/-- Membership predicate for `p ∈ S_l(n)` indexed by `n : ℕ`. -/
def inLowerClique (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ) : Prop :=
  ∃ h : n < cfg.upperCard, p ∈ cfg.lowerClique ⟨n, h⟩

/-- Lemma 3 (`\label{lem:upClique}`, `main.tex:320-364`):
(1) If $p \in S_u(i)$ for $i \le h$, then $p \in S_u(j)$ for all $i < j \le h$.
(2) If $p$ is deleted from $S_u(i)$ for $h \le i$, then $p \notin S_u(j)$ for all $i < j < t$.
(3) Every point $p \in P$ is inserted into $S_u$ at most once and deleted from $S_u$ at most
once across the entire sweep. -/
theorem lemma_upClique :
    (∀ (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin cfg.upperCard),
      i ≤ cfg.highestIdx → i < j → j ≤ cfg.highestIdx →
      p ∈ cfg.upperClique i → p ∈ cfg.upperClique j) ∧
    (∀ (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin cfg.upperCard),
      cfg.highestIdx ≤ i → 0 < i.1 →
      p ∈ cfg.upperClique ⟨i.1 - 1, by omega⟩ → p ∉ cfg.upperClique i →
      i < j → p ∉ cfg.upperClique j) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      transitionInsertCount (cfg.inUpperClique p) 0 (cfg.upperCard - 1) ≤ 1 ∧
      transitionDeleteCount (cfg.inUpperClique p) 0 (cfg.upperCard - 1) ≤ 1) := by
  classical
  have hpart1 : ∀ (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin cfg.upperCard),
      i ≤ cfg.highestIdx → i < j → j ≤ cfg.highestIdx →
      p ∈ cfg.upperClique i → p ∈ cfg.upperClique j := by
    intro p i j _ hij hjh hpi
    simp only [upperClique, Finset.mem_filter] at hpi ⊢
    have hxj : xCoord p < xCoord (cfg.upperPt j) :=
      lt_of_le_of_lt hpi.2.1 (cfg.xCoord_upperPt_strictMono hij)
    refine ⟨hpi.1, hxj.le, ?_⟩
    by_cases hp1 : p = cfg.pStar
    · subst hp1; rw [dist_comm]; exact cfg.inDisk _ (cfg.upperHull_subset (cfg.upperPt_mem j))
    · obtain ⟨a, rfl⟩ := cfg.exists_upperPt_eq hpi.1
      have ha0 : (⟨0, cfg.one_le_upperCard⟩ : Fin cfg.upperCard) < a := by
        have hne : a ≠ ⟨0, cfg.one_le_upperCard⟩ := fun h ↦ hp1 (by rw [h, cfg.upperPt_zero])
        exact Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
      have haj : a < j := cfg.xCoord_upperPt_strictMono.lt_iff_lt.mp hxj
      have hx1 : xCoord cfg.pStar < xCoord (cfg.upperPt a) := by
        rw [← cfg.upperPt_zero]; exact cfg.xCoord_upperPt_strictMono ha0
      have hy1 : yCoord cfg.pStar < yCoord (cfg.upperPt a) := by
        rw [← cfg.upperPt_zero]
        exact cfg.yCoord_upperPt_lt_of_le_highest ha0 (haj.le.trans hjh)
      have hy2 : yCoord (cfg.upperPt a) < yCoord (cfg.upperPt j) :=
        cfg.yCoord_upperPt_lt_of_le_highest haj hjh
      have h1j : (xCoord cfg.pStar - xCoord (cfg.upperPt j)) ^ 2 +
          (yCoord cfg.pStar - yCoord (cfg.upperPt j)) ^ 2 ≤ 1 :=
        (dist_le_one_iff_coords _ _).mp
          (by rw [dist_comm]; exact cfg.inDisk _ (cfg.upperHull_subset (cfg.upperPt_mem j)))
      rw [dist_le_one_iff_coords]
      nlinarith
  have hpart2 : ∀ (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin cfg.upperCard),
      cfg.highestIdx ≤ i → 0 < i.1 →
      p ∈ cfg.upperClique ⟨i.1 - 1, by omega⟩ → p ∉ cfg.upperClique i →
      i < j → p ∉ cfg.upperClique j := by
    intro p i j hhi hi0 hprev hnot hij hpj
    simp only [upperClique, Finset.mem_filter] at hprev hnot hpj
    have hprev_lt : (⟨i.1 - 1, by omega⟩ : Fin cfg.upperCard) < i :=
      Fin.mk_lt_mk.mpr (by omega)
    have hxpi : xCoord p < xCoord (cfg.upperPt i) :=
      lt_of_le_of_lt hprev.2.1 (cfg.xCoord_upperPt_strictMono hprev_lt)
    have hgt1 : 1 < dist p (cfg.upperPt i) := by
      by_contra hle; push Not at hle
      exact hnot ⟨hprev.1, hxpi.le, hle⟩
    have hypi : yCoord (cfg.upperPt i) < yCoord p := by
      by_contra hyle; push Not at hyle
      have hp1 : p ≠ cfg.pStar := by
        intro h; subst h
        have := cfg.inDisk (cfg.upperPt i) (cfg.upperHull_subset (cfg.upperPt_mem i))
        rw [dist_comm] at this
        linarith
      obtain ⟨a, rfl⟩ := cfg.exists_upperPt_eq hprev.1
      have ha0 : (⟨0, cfg.one_le_upperCard⟩ : Fin cfg.upperCard) < a := by
        have hne : a ≠ ⟨0, cfg.one_le_upperCard⟩ := fun h ↦ hp1 (by rw [h, cfg.upperPt_zero])
        exact Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
      have hai : a < i := cfg.xCoord_upperPt_strictMono.lt_iff_lt.mp hxpi
      have hah : a ≤ cfg.highestIdx := by
        by_contra hgt; push Not at hgt
        have := cfg.yCoord_upperPt_gt_of_highest_le hgt.le hai
        linarith
      have hx1 : xCoord cfg.pStar < xCoord (cfg.upperPt a) := by
        rw [← cfg.upperPt_zero]; exact cfg.xCoord_upperPt_strictMono ha0
      have hy1 : yCoord cfg.pStar < yCoord (cfg.upperPt a) := by
        rw [← cfg.upperPt_zero]; exact cfg.yCoord_upperPt_lt_of_le_highest ha0 hah
      have h1i : (xCoord cfg.pStar - xCoord (cfg.upperPt i)) ^ 2 +
          (yCoord cfg.pStar - yCoord (cfg.upperPt i)) ^ 2 ≤ 1 :=
        (dist_le_one_iff_coords _ _).mp
          (by rw [dist_comm]; exact cfg.inDisk _ (cfg.upperHull_subset (cfg.upperPt_mem i)))
      have hgt1sq : 1 < (xCoord (cfg.upperPt a) - xCoord (cfg.upperPt i)) ^ 2 +
          (yCoord (cfg.upperPt a) - yCoord (cfg.upperPt i)) ^ 2 :=
        (one_lt_dist_iff_coords _ _).mp hgt1
      nlinarith
    have hxij : xCoord (cfg.upperPt i) < xCoord (cfg.upperPt j) :=
      cfg.xCoord_upperPt_strictMono hij
    have hyij : yCoord (cfg.upperPt j) < yCoord (cfg.upperPt i) :=
      cfg.yCoord_upperPt_gt_of_highest_le hhi hij
    have hgt1sq : 1 < (xCoord p - xCoord (cfg.upperPt i)) ^ 2 +
        (yCoord p - yCoord (cfg.upperPt i)) ^ 2 := (one_lt_dist_iff_coords _ _).mp hgt1
    have hpjsq : (xCoord p - xCoord (cfg.upperPt j)) ^ 2 +
        (yCoord p - yCoord (cfg.upperPt j)) ^ 2 ≤ 1 := (dist_le_one_iff_coords _ _).mp hpj.2.2
    nlinarith
  refine ⟨hpart1, hpart2, fun p ↦ ?_⟩
  have hperm : ∀ i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
      cfg.inUpperClique p (i - 1) → ¬ cfg.inUpperClique p i →
      ∀ j ∈ Finset.Ioc i (cfg.upperCard - 1), ¬ cfg.inUpperClique p j := by
    intro i hi hprev hnot j hj hmemj
    simp only [Finset.mem_Ioc] at hi hj
    have hi_lt : i < cfg.upperCard := by omega
    have hj_lt : j < cfg.upperCard := by omega
    rcases hprev with ⟨hprev_lt, hp_prev⟩
    rcases hmemj with ⟨_, hp_j⟩
    have hnot' : p ∉ cfg.upperClique ⟨i, hi_lt⟩ := fun hp ↦ hnot ⟨hi_lt, hp⟩
    have hhi : cfg.highestIdx ≤ ⟨i, hi_lt⟩ := by
      by_contra hlt; push Not at hlt
      have hlt_val : i < cfg.highestIdx.1 := hlt
      exact hnot' (hpart1 p ⟨i - 1, hprev_lt⟩ ⟨i, hi_lt⟩
        (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hlt.le hp_prev)
    exact hpart2 p ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hhi hi.1 hp_prev hnot' (Fin.mk_lt_mk.mpr hj.1) hp_j
  have hcnt := transition_counts_le_one_of_permanent_off (cfg.inUpperClique p) hperm
  exact ⟨hcnt.2, hcnt.1⟩

/-! ### Lemma 4 (`lem:lowerfirsthalf`): Lower clique on $[0, h]$ -/

/-- Lemma 4 (`\label{lem:lowerfirsthalf}`, `main.tex:373-380`): If $p$ is deleted from $S_l(i)$
for some $i \le h$, then $p \notin S_l(j)$ for all $i < j \le h$; hence every point $p \in P$ is
deleted from (and inserted into) $S_l(i)$ at most once on $[0, h]$. -/
theorem lemma_lowerfirsthalf :
    (∀ (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin cfg.upperCard),
      0 < i.1 → i ≤ cfg.highestIdx → i < j → j ≤ cfg.highestIdx →
      p ∈ cfg.lowerClique ⟨i.1 - 1, by omega⟩ → p ∉ cfg.lowerClique i →
      p ∉ cfg.lowerClique j) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      transitionDeleteCount (cfg.inLowerClique p) 0 cfg.highestIdx.1 ≤ 1 ∧
      transitionInsertCount (cfg.inLowerClique p) 0 cfg.highestIdx.1 ≤ 1) := by
  classical
  have hperm : ∀ (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin cfg.upperCard),
      0 < i.1 → i ≤ cfg.highestIdx → i < j → j ≤ cfg.highestIdx →
      p ∈ cfg.lowerClique ⟨i.1 - 1, by omega⟩ → p ∉ cfg.lowerClique i →
      p ∉ cfg.lowerClique j := by
    intro p i j hi0 hih hij hjh hprev hnot hpj
    simp only [lowerClique, Finset.mem_filter] at hprev hnot hpj
    have hprev_lt : (⟨i.1 - 1, by omega⟩ : Fin cfg.upperCard) < i :=
      Fin.mk_lt_mk.mpr (by omega)
    have hxpi : xCoord p < xCoord (cfg.upperPt i) :=
      lt_of_le_of_lt hprev.2.1 (cfg.xCoord_upperPt_strictMono hprev_lt)
    have hgt1 : 1 < dist p (cfg.upperPt i) := by
      by_contra hle; push Not at hle
      exact hnot ⟨hprev.1, hxpi.le, hle⟩
    have hypi : yCoord p < yCoord (cfg.upperPt i) :=
      cfg.yCoord_lt_upperPt_of_mem_lowerHull hprev.1 hi0 hih hxpi
    have hxij : xCoord (cfg.upperPt i) < xCoord (cfg.upperPt j) :=
      cfg.xCoord_upperPt_strictMono hij
    have hyij : yCoord (cfg.upperPt i) < yCoord (cfg.upperPt j) :=
      cfg.yCoord_upperPt_lt_of_le_highest hij hjh
    have hgt1sq : 1 < (xCoord p - xCoord (cfg.upperPt i)) ^ 2 +
        (yCoord p - yCoord (cfg.upperPt i)) ^ 2 := (one_lt_dist_iff_coords _ _).mp hgt1
    have hpjsq : (xCoord p - xCoord (cfg.upperPt j)) ^ 2 +
        (yCoord p - yCoord (cfg.upperPt j)) ^ 2 ≤ 1 := (dist_le_one_iff_coords _ _).mp hpj.2.2
    nlinarith
  refine ⟨hperm, fun p ↦ ?_⟩
  refine transition_counts_le_one_of_permanent_off (cfg.inLowerClique p) ?_
  intro i hi hprev hnot j hj hmemj
  simp only [Finset.mem_Ioc] at hi hj
  have hi_lt : i < cfg.upperCard := lt_of_le_of_lt hi.2 cfg.highestIdx.2
  have hj_lt : j < cfg.upperCard := lt_of_le_of_lt hj.2 cfg.highestIdx.2
  rcases hprev with ⟨_, hp_prev⟩
  rcases hmemj with ⟨_, hp_j⟩
  exact hperm p ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hi.1 (Fin.mk_le_mk.mpr hi.2) (Fin.mk_lt_mk.mpr hj.1)
    (Fin.mk_le_mk.mpr hj.2) hp_prev (fun hp ↦ hnot ⟨hi_lt, hp⟩) hp_j

/-! ### Regions $R_1$, $R_2$ and Lemma 5 (`obs:IIpoints`) -/

/-- The auxiliary point $q^* = (x(p^*), y(p^*) - 1)$ (`main.tex:428`). -/
def qStar : EuclideanSpace ℝ (Fin 2) :=
  mkPoint (xCoord cfg.pStar) (yCoord cfg.pStar - 1)

/-- $x$-coordinate of `cfg.qStar`. -/
@[simp]
theorem xCoord_qStar : xCoord cfg.qStar = xCoord cfg.pStar := by
  simp [qStar]

/-- $y$-coordinate of `cfg.qStar`. -/
@[simp]
theorem yCoord_qStar : yCoord cfg.qStar = yCoord cfg.pStar - 1 := by
  simp [qStar]

/-- Region $R_1 = \{p \in D_{p^*} : p \in D_{q^*} \wedge x(p) \ge x(p^*)\}$ (`main.tex:428`). -/
def regionR1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p ∈ unitDisk cfg.pStar ∧ p ∈ unitDisk cfg.qStar ∧ xCoord cfg.pStar ≤ xCoord p}

/-- Region $R_2 = \{p \in D_{p^*} : p \notin D_{q^*} \wedge x(p) \ge x(p^*)\}$ (`main.tex:428`). -/
def regionR2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p ∈ unitDisk cfg.pStar ∧ p ∉ unitDisk cfg.qStar ∧ xCoord cfg.pStar ≤ xCoord p}

/-- Membership in `cfg.regionR1`. -/
theorem mem_regionR1_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cfg.regionR1 ↔
      p ∈ unitDisk cfg.pStar ∧ p ∈ unitDisk cfg.qStar ∧ xCoord cfg.pStar ≤ xCoord p := Iff.rfl

/-- Membership in `cfg.regionR2`. -/
theorem mem_regionR2_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cfg.regionR2 ↔
      p ∈ unitDisk cfg.pStar ∧ p ∉ unitDisk cfg.qStar ∧ xCoord cfg.pStar ≤ xCoord p := Iff.rfl

/-- Every point of $P$ belongs to either $R_1$ or $R_2$. -/
theorem mem_regionR1_or_regionR2 {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cfg.pts) :
    p ∈ cfg.regionR1 ∨ p ∈ cfg.regionR2 := by
  by_cases hq : p ∈ unitDisk cfg.qStar
  · exact Or.inl ⟨mem_unitDisk_iff.mpr (cfg.inDisk p hp), hq, cfg.xCoord_pStar_le hp⟩
  · exact Or.inr ⟨mem_unitDisk_iff.mpr (cfg.inDisk p hp), hq, cfg.xCoord_pStar_le hp⟩

/-- $R_1$ has diameter at most $1$: any two points in $R_1$ lie within Euclidean distance $1$. -/
theorem dist_le_one_of_mem_regionR1 {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ cfg.regionR1) (hb : b ∈ cfg.regionR1) : dist a b ≤ 1 := by
  wlog hx : xCoord b ≤ xCoord a generalizing a b
  · rw [dist_comm]
    exact this hb ha (le_of_not_ge hx)
  have hqx : xCoord cfg.qStar = xCoord cfg.pStar := by simp [qStar]
  have hqy : yCoord cfg.qStar = yCoord cfg.pStar - 1 := by simp [qStar]
  have ha1 : (xCoord a - xCoord cfg.pStar) ^ 2 + (yCoord a - yCoord cfg.pStar) ^ 2 ≤ 1 :=
    (dist_le_one_iff_coords a cfg.pStar).mp (mem_unitDisk_iff.mp ha.1)
  have ha2 : (xCoord a - xCoord cfg.pStar) ^ 2 + (yCoord a - yCoord cfg.pStar + 1) ^ 2 ≤ 1 := by
    have h := (dist_le_one_iff_coords a cfg.qStar).mp (mem_unitDisk_iff.mp ha.2.1)
    rw [hqx, hqy] at h
    linarith
  have hb1 : (xCoord b - xCoord cfg.pStar) ^ 2 + (yCoord b - yCoord cfg.pStar) ^ 2 ≤ 1 :=
    (dist_le_one_iff_coords b cfg.pStar).mp (mem_unitDisk_iff.mp hb.1)
  have hb2 : (xCoord b - xCoord cfg.pStar) ^ 2 + (yCoord b - yCoord cfg.pStar + 1) ^ 2 ≤ 1 := by
    have h := (dist_le_one_iff_coords b cfg.qStar).mp (mem_unitDisk_iff.mp hb.2.1)
    rw [hqx, hqy] at h
    linarith
  set x₁ := xCoord a - xCoord cfg.pStar
  set y₁ := yCoord a - yCoord cfg.pStar
  set x₂ := xCoord b - xCoord cfg.pStar
  set y₂ := yCoord b - yCoord cfg.pStar
  have hx₂ : 0 ≤ x₂ := sub_nonneg.mpr hb.2.2
  have hx_le : x₂ ≤ x₁ := by dsimp only [x₁, x₂]; linarith
  have hy₁_le : y₁ ≤ 0 := by nlinarith only [ha1, ha2]
  have hy₂_le : y₂ ≤ 0 := by nlinarith only [hb1, hb2]
  have hy₁_ge : -1 ≤ y₁ := by nlinarith only [ha1, sq_nonneg x₁]
  have hy₂_ge : -1 ≤ y₂ := by nlinarith only [hb1, sq_nonneg x₂]
  have hx_sq : (x₁ - x₂) ^ 2 ≤ x₁ ^ 2 := by nlinarith only [hx₂, hx_le]
  rw [dist_le_one_iff_coords]
  have hdiff : (xCoord a - xCoord b) ^ 2 + (yCoord a - yCoord b) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
    dsimp only [x₁, y₁, x₂, y₂]; ring
  rw [hdiff]
  rcases le_total y₁ y₂ with hy | hy
  · have hy_sq : (y₁ - y₂) ^ 2 ≤ y₁ ^ 2 := by nlinarith only [hy, hy₂_le]
    linarith
  · have hy_sq : (y₁ - y₂) ^ 2 ≤ (y₁ + 1) ^ 2 := by nlinarith only [hy, hy₁_ge, hy₂_ge]
    linarith

/-- Lemma 5 (`\label{obs:IIpoints}`, `main.tex:432-478`): For any point $p \in P_l \cap R_2$ and
any $p_i \in P_u$ with $x(p) < x(p_i)$, we have $|p p_i| \le 1$. Consequently, once $p \in S_l(i)$,
it remains in $S_l(j)$ for all $j > i$. -/
theorem lemma_IIpoints :
    (∀ (p : EuclideanSpace ℝ (Fin 2)) (i : Fin cfg.upperCard),
      p ∈ cfg.lowerHull → p ∈ cfg.regionR2 → xCoord p < xCoord (cfg.upperPt i) →
      dist p (cfg.upperPt i) ≤ 1) ∧
    (∀ (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin cfg.upperCard),
      p ∈ cfg.regionR2 → i < j → p ∈ cfg.lowerClique i → p ∈ cfg.lowerClique j) := by
  classical
  have hmain : ∀ (p : EuclideanSpace ℝ (Fin 2)) (i : Fin cfg.upperCard),
      p ∈ cfg.lowerHull → p ∈ cfg.regionR2 → xCoord p < xCoord (cfg.upperPt i) →
      dist p (cfg.upperPt i) ≤ 1 := by
    intro p i hp hR2 hxpi
    set x := xCoord p - xCoord cfg.pStar
    set y := yCoord p - yCoord cfg.pStar
    set u := xCoord (cfg.upperPt i) - xCoord cfg.pStar
    set v := yCoord (cfg.upperPt i) - yCoord cfg.pStar
    have hx_pos : 0 < x := sub_pos.mpr (cfg.xCoord_between_of_mem_lowerHull hp).1
    have hxu : x < u := by dsimp only [x, u]; linarith
    have hp_disk : x ^ 2 + y ^ 2 ≤ 1 :=
      (dist_le_one_iff_coords p cfg.pStar).mp (mem_unitDisk_iff.mp hR2.1)
    have hpi_disk : u ^ 2 + v ^ 2 ≤ 1 :=
      (dist_le_one_iff_coords (cfg.upperPt i) cfg.pStar).mp
        (cfg.inDisk _ (cfg.upperHull_subset (cfg.upperPt_mem i)))
    have hp_out : 1 < x ^ 2 + (y + 1) ^ 2 := by
      have hgt : 1 < dist p cfg.qStar := lt_of_not_ge (fun h ↦ hR2.2.1 (mem_unitDisk_iff.mpr h))
      have h := (one_lt_dist_iff_coords p cfg.qStar).mp hgt
      have hqx : xCoord cfg.qStar = xCoord cfg.pStar := by simp [qStar]
      have hqy : yCoord cfg.qStar = yCoord cfg.pStar - 1 := by simp [qStar]
      rw [hqx, hqy] at h
      dsimp only [x, y]
      linarith
    rw [dist_le_one_iff_coords]
    have hdiff : (xCoord p - xCoord (cfg.upperPt i)) ^ 2 +
        (yCoord p - yCoord (cfg.upperPt i)) ^ 2 = (u - x) ^ 2 + (v - y) ^ 2 := by
      dsimp only [x, y, u, v]; ring
    rw [hdiff]
    by_cases hy0 : 0 ≤ y
    · have hp_below := cfg.orient2D_neg_of_mem_lowerHull hp
      have hi_above := cfg.orient2D_nonneg_of_mem_upperHull (cfg.upperPt_mem i)
      have hpr_pos : 0 < xCoord cfg.rightmost - xCoord cfg.pStar :=
        sub_pos.mpr ((cfg.xCoord_between_of_mem_lowerHull hp).1.trans
          (cfg.xCoord_between_of_mem_lowerHull hp).2)
      rw [orient2D_eq] at hp_below hi_above
      have hv_ge : y * u < v * x := by
        set rx := xCoord cfg.rightmost - xCoord cfg.pStar
        set ry := yCoord cfg.rightmost - yCoord cfg.pStar
        have h1 : rx * y < ry * x := by dsimp only [rx, ry, x, y]; linarith
        have h2 : ry * u ≤ rx * v := by dsimp only [rx, ry, u, v]; linarith
        nlinarith
      nlinarith
    · push Not at hy0
      have hy_gt : -1 < y := by nlinarith only [hp_disk, hx_pos]
      have hv_sq : v ^ 2 < (y + 1) ^ 2 := by nlinarith only [hp_out, hpi_disk, hx_pos, hxu]
      have hv_lt : v < y + 1 := by nlinarith only [hv_sq, hy_gt]
      nlinarith only [hp_disk, hpi_disk, hp_out, hx_pos, hxu, hy0, hv_lt]
  refine ⟨hmain, fun p i j hR2 hij hpi ↦ ?_⟩
  simp only [lowerClique, Finset.mem_filter] at hpi ⊢
  have hxpj : xCoord p < xCoord (cfg.upperPt j) :=
    lt_of_le_of_lt hpi.2.1 (cfg.xCoord_upperPt_strictMono hij)
  exact ⟨hpi.1, hxpj.le, hmain p j hpi.1 hR2 hxpj⟩

/-! ### Relaxed lower clique $S_l'(i)$, Lemmas 6 & 7, Definition 1, and Lemma 8 -/

/-- Points of `prev ∩ R_1` deleted when transitioning to `curr` in the relaxed lower clique
(`main.tex:481`). -/
noncomputable def relaxedLowerDel (prev curr : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact prev.filter fun p' ↦
    p' ∈ cfg.regionR1 ∧ ∃ p ∈ curr \ prev, p ∈ cfg.regionR2 ∧ 1 < dist p p'

private noncomputable def relaxedLowerCliqueAux (cfg : ConvexSweepSetup) :
    ℕ → Finset (EuclideanSpace ℝ (Fin 2))
  | 0 => cfg.lowerClique ⟨0, cfg.one_le_upperCard⟩
  | n + 1 => by
    classical
    exact if hn : n + 1 < cfg.upperCard then
      if n + 1 ≤ cfg.highestIdx.1 then
        cfg.lowerClique ⟨n + 1, hn⟩
      else
        let prev := relaxedLowerCliqueAux cfg n
        let curr := cfg.lowerClique ⟨n + 1, hn⟩
        (prev \ cfg.relaxedLowerDel prev curr) ∪ (curr \ prev)
    else ∅

/-- The relaxed lower clique $S_l'(i)$ (`main.tex:481`) for $i \in \mathrm{Fin}\, t$. -/
noncomputable def relaxedLowerClique (i : Fin cfg.upperCard) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  relaxedLowerCliqueAux cfg i.1

/-- For $i \le h$, $S_l'(i) = S_l(i)$. -/
theorem relaxedLowerClique_eq_of_le_highest {i : Fin cfg.upperCard} (hih : i ≤ cfg.highestIdx) :
    cfg.relaxedLowerClique i = cfg.lowerClique i := by
  rcases i with ⟨n, hn⟩
  cases n with
  | zero => rfl
  | succ n =>
    have hle : n + 1 ≤ cfg.highestIdx.1 := hih
    simp [relaxedLowerClique, relaxedLowerCliqueAux, hn, hle]

/-- Recurrence for $S_l'(i+1)$ when $h \le i$ and $i + 1 < t$. -/
theorem relaxedLowerClique_succ_of_highest_le {n : ℕ} (hn : n + 1 < cfg.upperCard)
    (hh : cfg.highestIdx.1 ≤ n) :
    cfg.relaxedLowerClique ⟨n + 1, hn⟩ =
      by
        classical
        exact (cfg.relaxedLowerClique ⟨n, by omega⟩ \
            cfg.relaxedLowerDel (cfg.relaxedLowerClique ⟨n, by omega⟩)
              (cfg.lowerClique ⟨n + 1, hn⟩)) ∪
          (cfg.lowerClique ⟨n + 1, hn⟩ \ cfg.relaxedLowerClique ⟨n, by omega⟩) := by
  classical
  have hnotle : ¬ n + 1 ≤ cfg.highestIdx.1 := by omega
  simp [relaxedLowerClique, relaxedLowerCliqueAux, hn, hnotle]

/-- Every point of $S_l'(i)$ belongs to $P_l$ and satisfies $x(p) \le x(p_i)$. -/
theorem relaxedLowerClique_subset_and_xCoord_le (i : Fin cfg.upperCard) :
    cfg.relaxedLowerClique i ⊆ cfg.lowerHull ∧
    ∀ p ∈ cfg.relaxedLowerClique i, xCoord p ≤ xCoord (cfg.upperPt i) := by
  classical
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    have heq := cfg.relaxedLowerClique_eq_of_le_highest
      (i := ⟨0, hn⟩) (Fin.mk_le_mk.mpr (Nat.zero_le _))
    rw [heq]
    refine ⟨Finset.filter_subset _ _, fun p hp ↦ (Finset.mem_filter.mp hp).2.1⟩
  | succ n ih =>
    by_cases hle : n + 1 ≤ cfg.highestIdx.1
    · rw [cfg.relaxedLowerClique_eq_of_le_highest (i := ⟨n + 1, hn⟩) hle]
      exact ⟨Finset.filter_subset _ _, fun p hp ↦ (Finset.mem_filter.mp hp).2.1⟩
    · have ih' := ih (by omega)
      rw [cfg.relaxedLowerClique_succ_of_highest_le hn (by omega)]
      constructor
      · refine Finset.union_subset (Finset.sdiff_subset.trans ih'.1)
          (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
      · intro p hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · have hx1 := ih'.2 p (Finset.mem_sdiff.mp hp1).1
          exact hx1.trans
            (cfg.xCoord_upperPt_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))).le
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp2).1).2.1

/-- Lemma 6 (`\label{lem:lowerclique}`, `main.tex:485-497`): For every $i \in \mathrm{Fin}\, t$,
$S_l(i) \subseteq S_l'(i)$ and $S_l'(i)$ is a clique. -/
theorem lemma_lowerclique (i : Fin cfg.upperCard) :
    cfg.lowerClique i ⊆ cfg.relaxedLowerClique i ∧ IsUDGClique (cfg.relaxedLowerClique i) := by
  classical
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    rw [cfg.relaxedLowerClique_eq_of_le_highest (i := ⟨0, hn⟩)
      (Fin.mk_le_mk.mpr (Nat.zero_le _))]
    exact ⟨Finset.Subset.refl _, (cfg.observation_up_clique ⟨0, hn⟩).2⟩
  | succ n ih =>
    by_cases hle : n + 1 ≤ cfg.highestIdx.1
    · rw [cfg.relaxedLowerClique_eq_of_le_highest (i := ⟨n + 1, hn⟩) hle]
      exact ⟨Finset.Subset.refl _, (cfg.observation_up_clique ⟨n + 1, hn⟩).2⟩
    · have ih' := ih (by omega)
      rw [cfg.relaxedLowerClique_succ_of_highest_le hn (by omega)]
      set prev := cfg.relaxedLowerClique ⟨n, by omega⟩
      set curr := cfg.lowerClique ⟨n + 1, hn⟩
      set ins := curr \ prev
      set del := cfg.relaxedLowerDel prev curr
      have hcurr_clique : IsUDGClique curr := (cfg.observation_up_clique ⟨n + 1, hn⟩).2
      have hprev_inv := cfg.relaxedLowerClique_subset_and_xCoord_le ⟨n, by omega⟩
      have hprev_R2_curr : ∀ q ∈ prev, q ∈ cfg.regionR2 → q ∈ curr := by
        intro q hq hqR2
        have hqL : q ∈ cfg.lowerHull := hprev_inv.1 hq
        have hxq : xCoord q < xCoord (cfg.upperPt ⟨n + 1, hn⟩) :=
          lt_of_le_of_lt (hprev_inv.2 q hq)
            (cfg.xCoord_upperPt_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n)))
        exact Finset.mem_filter.mpr ⟨hqL, hxq.le,
          cfg.lemma_IIpoints.1 q ⟨n + 1, hn⟩ hqL hqR2 hxq⟩
      have hsub : curr ⊆ (prev \ del) ∪ ins := by
        intro p' hp'
        by_cases hprev_mem : p' ∈ prev
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hprev_mem, ?_⟩)
          intro hdel
          simp only [del, relaxedLowerDel, Finset.mem_filter] at hdel
          rcases hdel.2.2 with ⟨p, hpins, _, hgt⟩
          have hpcurr : p ∈ curr := (Finset.mem_sdiff.mp hpins).1
          linarith [hcurr_clique.dist_le hpcurr hp']
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp', hprev_mem⟩)
      have hcl : IsUDGClique ((prev \ del) ∪ ins) := by
        refine isUDGClique_of_forall_dist_le fun u hu v hv ↦ ?_
        rcases Finset.mem_union.mp hu with hu1 | hu2 <;>
          rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact ih'.2.dist_le (Finset.mem_sdiff.mp hu1).1 (Finset.mem_sdiff.mp hv1).1
        · have huprev : u ∈ prev := (Finset.mem_sdiff.mp hu1).1
          have hunotdel : u ∉ del := (Finset.mem_sdiff.mp hu1).2
          have hvcurr : v ∈ curr := (Finset.mem_sdiff.mp hv2).1
          rcases cfg.mem_regionR1_or_regionR2 (cfg.lowerHull_subset (hprev_inv.1 huprev)) with
            huR1 | huR2
          · rcases cfg.mem_regionR1_or_regionR2
                (cfg.lowerHull_subset (Finset.mem_filter.mp hvcurr).1) with hvR1 | hvR2
            · exact cfg.dist_le_one_of_mem_regionR1 huR1 hvR1
            · by_contra hgt; push Not at hgt
              rw [dist_comm] at hgt
              exact hunotdel (by
                simp only [del, relaxedLowerDel, Finset.mem_filter]
                exact ⟨huprev, huR1, v, hv2, hvR2, hgt⟩)
          · exact hcurr_clique.dist_le (hprev_R2_curr u huprev huR2) hvcurr
        · have hvprev : v ∈ prev := (Finset.mem_sdiff.mp hv1).1
          have hvnotdel : v ∉ del := (Finset.mem_sdiff.mp hv1).2
          have hucurr : u ∈ curr := (Finset.mem_sdiff.mp hu2).1
          rcases cfg.mem_regionR1_or_regionR2 (cfg.lowerHull_subset (hprev_inv.1 hvprev)) with
            hvR1 | hvR2
          · rcases cfg.mem_regionR1_or_regionR2
                (cfg.lowerHull_subset (Finset.mem_filter.mp hucurr).1) with huR1 | huR2
            · exact cfg.dist_le_one_of_mem_regionR1 huR1 hvR1
            · by_contra hgt; push Not at hgt
              exact hvnotdel (by
                simp only [del, relaxedLowerDel, Finset.mem_filter]
                exact ⟨hvprev, hvR1, u, hu2, huR2, hgt⟩)
          · exact hcurr_clique.dist_le hucurr (hprev_R2_curr v hvprev hvR2)
        · exact hcurr_clique.dist_le (Finset.mem_sdiff.mp hu2).1 (Finset.mem_sdiff.mp hv2).1
      exact ⟨hsub, hcl⟩

/-- Membership predicate for `p ∈ S_l'(n)` indexed by `n : ℕ`. -/
def inRelaxedLowerClique (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ) : Prop :=
  ∃ h : n < cfg.upperCard, p ∈ cfg.relaxedLowerClique ⟨n, h⟩

/-- Lemma 7 (`\label{lem:relaxed_loClique}`, `main.tex:501-512`): Any point $p \in P$ is inserted
into $S_l'(i)$ at most $2$ times and deleted from $S_l'(i)$ at most $2$ times (hence $O(1)$ times)
over all $0 \le i < t$. -/
theorem lemma_relaxed_loClique (p : EuclideanSpace ℝ (Fin 2)) :
    transitionInsertCount (cfg.inRelaxedLowerClique p) 0 (cfg.upperCard - 1) ≤ 2 ∧
    transitionDeleteCount (cfg.inRelaxedLowerClique p) 0 (cfg.upperCard - 1) ≤ 2 := by
  classical
  have hsplit := transition_counts_split (cfg.inRelaxedLowerClique p)
    (Nat.zero_le cfg.highestIdx.1) (Nat.le_sub_one_of_lt cfg.highestIdx.2)
  have hfirst_eq : ∀ n, 0 ≤ n → n ≤ cfg.highestIdx.1 →
      (cfg.inRelaxedLowerClique p n ↔ cfg.inLowerClique p n) := by
    intro n _ hn
    have hlt : n < cfg.upperCard := lt_of_le_of_lt hn cfg.highestIdx.2
    simp only [inRelaxedLowerClique, inLowerClique, hlt, exists_true_left]
    rw [cfg.relaxedLowerClique_eq_of_le_highest (i := ⟨n, hlt⟩) hn]
  have hfirst_ins :
      transitionInsertCount (cfg.inRelaxedLowerClique p) 0 cfg.highestIdx.1 ≤ 1 := by
    rw [transitionInsertCount_congr hfirst_eq]
    exact (cfg.lemma_lowerfirsthalf.2 p).2
  have hfirst_del :
      transitionDeleteCount (cfg.inRelaxedLowerClique p) 0 cfg.highestIdx.1 ≤ 1 := by
    rw [transitionDeleteCount_congr hfirst_eq]
    exact (cfg.lemma_lowerfirsthalf.2 p).1
  have hsecond :
      transitionDeleteCount (cfg.inRelaxedLowerClique p) cfg.highestIdx.1
        (cfg.upperCard - 1) ≤ 1 ∧
      transitionInsertCount (cfg.inRelaxedLowerClique p) cfg.highestIdx.1
        (cfg.upperCard - 1) ≤ 1 := by
    refine transition_counts_le_one_of_permanent_off (cfg.inRelaxedLowerClique p) ?_
    intro i hi hprev hnot j hj hmemj
    simp only [Finset.mem_Ioc] at hi hj
    have hi_lt : i < cfg.upperCard := by omega
    have hj_lt : j < cfg.upperCard := by omega
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hm_ge : cfg.highestIdx.1 ≤ m := by omega
    rcases hprev with ⟨_, hp_prev⟩
    have hnot' : p ∉ cfg.relaxedLowerClique ⟨m + 1, hi_lt⟩ := fun hp ↦ hnot ⟨hi_lt, hp⟩
    rw [cfg.relaxedLowerClique_succ_of_highest_le hi_lt hm_ge] at hnot'
    have hdel : p ∈ cfg.relaxedLowerDel (cfg.relaxedLowerClique ⟨m, by omega⟩)
        (cfg.lowerClique ⟨m + 1, hi_lt⟩) := by
      by_contra hnotdel
      exact hnot' (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp_prev, hnotdel⟩))
    simp only [relaxedLowerDel, Finset.mem_filter] at hdel
    rcases hdel.2.2 with ⟨q, hqins, hqR2, hqdist⟩
    have hqcurr : q ∈ cfg.lowerClique ⟨m + 1, hi_lt⟩ := (Finset.mem_sdiff.mp hqins).1
    have hqj_lower : q ∈ cfg.lowerClique ⟨j, hj_lt⟩ :=
      cfg.lemma_IIpoints.2 q ⟨m + 1, hi_lt⟩ ⟨j, hj_lt⟩ hqR2 (Fin.mk_lt_mk.mpr hj.1) hqcurr
    have hqj_rel : q ∈ cfg.relaxedLowerClique ⟨j, hj_lt⟩ :=
      (cfg.lemma_lowerclique ⟨j, hj_lt⟩).1 hqj_lower
    rcases hmemj with ⟨_, hpj⟩
    have hcl := (cfg.lemma_lowerclique ⟨j, hj_lt⟩).2
    linarith [hcl.dist_le hqj_rel hpj]
  omega

/-- Definition 1 (`main.tex:514-516`): The relaxed sweep set
$S'(i) = S_u(i) \cup S_l'(i)$ for $0 \le i < t$. -/
noncomputable def relaxedSweepSet (i : Fin cfg.upperCard) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact cfg.upperClique i ∪ cfg.relaxedLowerClique i

/-- Membership predicate for `p ∈ S'(n)` indexed by `n : ℕ`. -/
def inRelaxedSweepSet (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ) : Prop :=
  ∃ h : n < cfg.upperCard, p ∈ cfg.relaxedSweepSet ⟨n, h⟩

/-- $S'(0) = \{p^*\}$. -/
theorem relaxedSweepSet_zero :
    cfg.relaxedSweepSet ⟨0, cfg.one_le_upperCard⟩ = {cfg.pStar} := by
  classical
  simp only [relaxedSweepSet, cfg.upperClique_zero,
    cfg.relaxedLowerClique_eq_of_le_highest (i := ⟨0, cfg.one_le_upperCard⟩)
      (Fin.mk_le_mk.mpr (Nat.zero_le _)), cfg.lowerClique_zero, Finset.union_empty]

/-- $S(i) \subseteq S'(i)$ for every $i \in \mathrm{Fin}\, t$. -/
theorem sweepSet_subset_relaxedSweepSet (i : Fin cfg.upperCard) :
    cfg.sweepSet i ⊆ cfg.relaxedSweepSet i := by
  classical
  exact Finset.union_subset_union_right (cfg.lemma_lowerclique i).1

/-- $S'(i) \subseteq P$ for every $i \in \mathrm{Fin}\, t$. -/
theorem relaxedSweepSet_subset (i : Fin cfg.upperCard) :
    cfg.relaxedSweepSet i ⊆ cfg.pts := by
  classical
  exact Finset.union_subset ((Finset.filter_subset _ _).trans cfg.upperHull_subset)
    ((cfg.relaxedLowerClique_subset_and_xCoord_le i).1.trans cfg.lowerHull_subset)

/-- $G(S'(i))$ is cobipartite for every $i \in \mathrm{Fin}\, t$. -/
theorem isCobipartite_relaxedSweepSet (i : Fin cfg.upperCard) :
    IsCobipartite (cfg.relaxedSweepSet i) := by
  classical
  exact isCobipartite_of_union_cliques (cfg.observation_up_clique i).1
    (cfg.lemma_lowerclique i).2

/-- Lemma 8 (`\label{lem:combine}`, `main.tex:520-522`): Any point $p \in P$ is inserted into
$S'(i)$ at most $2$ times and deleted from $S'(i)$ at most $2$ times (hence $O(1)$ times) for
all $0 \le i < t$. -/
theorem lemma_combine (p : EuclideanSpace ℝ (Fin 2)) :
    transitionInsertCount (cfg.inRelaxedSweepSet p) 0 (cfg.upperCard - 1) ≤ 2 ∧
    transitionDeleteCount (cfg.inRelaxedSweepSet p) 0 (cfg.upperCard - 1) ≤ 2 := by
  classical
  by_cases hpU : p ∈ cfg.upperHull
  · have hnotL : ∀ i : Fin cfg.upperCard, p ∉ cfg.relaxedLowerClique i := fun i hp ↦
      Finset.disjoint_left.mp cfg.disjoint_upperHull_lowerHull hpU
        ((cfg.relaxedLowerClique_subset_and_xCoord_le i).1 hp)
    have hiff : ∀ n, 0 ≤ n → n ≤ cfg.upperCard - 1 →
        (cfg.inRelaxedSweepSet p n ↔ cfg.inUpperClique p n) := fun n _ _ ↦ by
      simp only [inRelaxedSweepSet, inUpperClique, relaxedSweepSet, Finset.mem_union]
      exact ⟨fun ⟨h, hp⟩ ↦ ⟨h, hp.resolve_right (hnotL ⟨n, h⟩)⟩, fun ⟨h, hp⟩ ↦ ⟨h, Or.inl hp⟩⟩
    rw [transitionInsertCount_congr hiff, transitionDeleteCount_congr hiff]
    have hU := cfg.lemma_upClique.2.2 p
    exact ⟨hU.1.trans (by omega), hU.2.trans (by omega)⟩
  · have hnotU : ∀ i : Fin cfg.upperCard, p ∉ cfg.upperClique i := fun i hp ↦
      hpU (Finset.mem_filter.mp hp).1
    have hiff : ∀ n, 0 ≤ n → n ≤ cfg.upperCard - 1 →
        (cfg.inRelaxedSweepSet p n ↔ cfg.inRelaxedLowerClique p n) := fun n _ _ ↦ by
      simp only [inRelaxedSweepSet, inRelaxedLowerClique, relaxedSweepSet, Finset.mem_union]
      exact ⟨fun ⟨h, hp⟩ ↦ ⟨h, hp.resolve_left (hnotU ⟨n, h⟩)⟩, fun ⟨h, hp⟩ ↦ ⟨h, Or.inr hp⟩⟩
    rw [transitionInsertCount_congr hiff, transitionDeleteCount_congr hiff]
    exact cfg.lemma_relaxed_loClique p

/-- Total number of insertions and deletions across the entire sweep is at most $4 |P|$
(`main.tex:547`). -/
theorem sum_relaxedSweepSet_updates_le :
    (∑ i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
      if h : i < cfg.upperCard then
        (cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card +
        (cfg.relaxedSweepSet ⟨i - 1, by omega⟩ \ cfg.relaxedSweepSet ⟨i, h⟩).card
      else 0) ≤ 4 * cfg.pts.card := by
  classical
  let indIns (p : EuclideanSpace ℝ (Fin 2)) (i : ℕ) : ℕ :=
    if h : i < cfg.upperCard then
      if p ∉ cfg.relaxedSweepSet ⟨i - 1, by omega⟩ ∧ p ∈ cfg.relaxedSweepSet ⟨i, h⟩ then 1 else 0
    else 0
  let indDel (p : EuclideanSpace ℝ (Fin 2)) (i : ℕ) : ℕ :=
    if h : i < cfg.upperCard then
      if p ∈ cfg.relaxedSweepSet ⟨i - 1, by omega⟩ ∧ p ∉ cfg.relaxedSweepSet ⟨i, h⟩ then 1 else 0
    else 0
  have hstep : ∀ i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
      (if h : i < cfg.upperCard then
        (cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card +
        (cfg.relaxedSweepSet ⟨i - 1, by omega⟩ \ cfg.relaxedSweepSet ⟨i, h⟩).card
      else 0) =
      ∑ p ∈ cfg.pts, (indIns p i + indDel p i) := by
    intro i hi
    have hi_lt : i < cfg.upperCard := by
      simp only [Finset.mem_Ioc] at hi
      have := cfg.one_le_upperCard
      omega
    simp only [hi_lt, ↓reduceDIte, indIns, indDel, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨cfg.relaxedSweepSet_subset ⟨i, hi_lt⟩ h1, h2, h1⟩,
        fun ⟨_, h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    · rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨cfg.relaxedSweepSet_subset ⟨i - 1, by omega⟩ h1, h1, h2⟩,
        fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  calc ∑ p ∈ cfg.pts, ∑ i ∈ Finset.Ioc 0 (cfg.upperCard - 1), (indIns p i + indDel p i)
      ≤ ∑ _p ∈ cfg.pts, 4 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [Finset.sum_add_distrib]
        have hI : ∑ i ∈ Finset.Ioc 0 (cfg.upperCard - 1), indIns p i =
            transitionInsertCount (cfg.inRelaxedSweepSet p) 0 (cfg.upperCard - 1) := by
          simp only [transitionInsertCount, Finset.card_filter]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt : i < cfg.upperCard := by
            simp only [Finset.mem_Ioc] at hi; have := cfg.one_le_upperCard; omega
          have hprev_lt : i - 1 < cfg.upperCard := by omega
          simp only [indIns, hi_lt, ↓reduceDIte, inRelaxedSweepSet, hprev_lt,
            exists_true_left]
        have hD : ∑ i ∈ Finset.Ioc 0 (cfg.upperCard - 1), indDel p i =
            transitionDeleteCount (cfg.inRelaxedSweepSet p) 0 (cfg.upperCard - 1) := by
          simp only [transitionDeleteCount, Finset.card_filter]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt : i < cfg.upperCard := by
            simp only [Finset.mem_Ioc] at hi; have := cfg.one_le_upperCard; omega
          have hprev_lt : i - 1 < cfg.upperCard := by omega
          simp only [indDel, hi_lt, ↓reduceDIte, inRelaxedSweepSet, hprev_lt,
            exists_true_left]
        rw [hI, hD]
        have hcomb := cfg.lemma_combine p
        omega
    _ = 4 * cfg.pts.card := by simp [mul_comm]

end ConvexSweepSetup

end Papers.arxiv_2506_21926
