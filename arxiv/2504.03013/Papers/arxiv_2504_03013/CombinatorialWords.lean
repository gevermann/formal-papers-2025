module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2504_03013.AvoidanceCases
public import Papers.arxiv_2504_03013.CombinatorialRecurrenceZero
public import Papers.arxiv_2504_03013.WordDefs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Proof of Corollary 3.5 and Fibonacci–Lucas Convolutions (Section 6)

This module formalizes the combinatorial proof of Corollary 3.5 from
Section 6 of `main.tex` (`arXiv:2504.03013`):
- the marked-level bijection `markedJLevEquiv` between marked levels in $\mathcal{J}_n$ and
  $\mathrm{Fin}(n - 1) \times \mathcal{J}_{n-1}$, proving `totalJLev_eq_comb`;
- the marked-ascent decomposition bijection `markedJAscEquiv` splitting $\lambda = \lambda'
  \underline{x} \lambda''$ at a marked ascent $x \in \{\text{1-2}, \text{2-3}\}$, proving
  `totalJAsc_eq_two_mul_sum_fib_comb`;
- both Fibonacci–Lucas convolution identities from Section 6:
  - Benjamin–Quinn Identity 58 (`five_mul_sum_fib_mul_int` / `five_mul_sum_fib_mul`),
    $5 \sum_{i=1}^{n-1} F_i F_{n-i} = n L_n - F_n$;
  - the even-index identity (`five_mul_sum_fib_even_mul_int` / `five_mul_sum_fib_even_mul`),
    $5 \sum_{i=1}^{n-1} F_{2i} F_{2n - 2i} = (n - 1) L_{2n} - 2 F_{2n - 2}$;
- the combinatorial deduction of `five_mul_totalJAsc_eq_int_comb` and
  `five_mul_totalJAsc_eq_comb`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

private theorem avoids13_iff_forall' {n : ℕ} (w : Word 3 n) :
    Avoids13 w ↔ ∀ i : Fin (n - 1),
      ¬ (w ⟨i.1, by omega⟩ = 0 ∧ w ⟨i.1 + 1, by omega⟩ = 2) := by
  rw [avoids13_def, ascDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i ⟨h0, h2⟩
    apply h (Finset.mem_univ i)
    simp [h0, h2]
  · intro h i _ heq
    apply h i
    have hlt1 : (w ⟨i.1, by omega⟩ : ℕ) < 3 := (w _).isLt
    have hlt2 : (w ⟨i.1 + 1, by omega⟩ : ℕ) < 3 := (w _).isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-! ## Marked levels in $\mathcal{J}_n$ -/

/-- Marked levels in $\mathcal{J}_n$: pairs $(w, i)$ with $w \in \mathcal{J}_n$ and
$w_i = w_{i+1}$. -/
abbrev MarkedJLev (n : ℕ) : Type :=
  { p : Word 3 n × Fin (n - 1) //
    Avoids13 p.1 ∧ p.1 ⟨p.2.1, by omega⟩ = p.1 ⟨p.2.1 + 1, by omega⟩ }

/-- Marked-level bijection (Section 6, Proof of Corollary 3.5): deleting the second letter of a
marked level yields a bijection with $\mathrm{Fin}(n - 1) \times \mathcal{J}_{n-1}$. -/
def markedJLevEquiv (n : ℕ) (hn : 1 ≤ n) :
    MarkedJLev n ≃ Fin (n - 1) × { w : Word 3 (n - 1) // Avoids13 w } where
  toFun p :=
    (p.1.2, ⟨fun j ↦ if j.1 ≤ p.1.2.1 then p.1.1 ⟨j.1, by omega⟩
                      else p.1.1 ⟨j.1 + 1, by omega⟩, by
      rw [avoids13_iff_forall']
      intro j ⟨h0, h2⟩
      have hw := (avoids13_iff_forall' p.1.1).mp p.2.1
      have hjlt : j.1 < n - 1 - 1 := j.isLt
      by_cases hj1 : j.1 + 1 ≤ p.1.2.1
      · have hj0 : j.1 ≤ p.1.2.1 := by omega
        simp only [hj0, hj1, ↓reduceIte] at h0 h2
        exact hw ⟨j.1, by omega⟩ ⟨h0, h2⟩
      · by_cases hj0 : j.1 ≤ p.1.2.1
        · simp only [hj0, hj1, ↓reduceIte] at h0 h2
          have hjeq : j.1 = p.1.2.1 := by omega
          have hidx0 : (⟨j.1, by omega⟩ : Fin n) = ⟨p.1.2.1, by omega⟩ := Fin.ext hjeq
          rw [hidx0, p.2.2] at h0
          have hidx1 : (⟨j.1 + 1 + 1, by omega⟩ : Fin n) = ⟨p.1.2.1 + 1 + 1, by omega⟩ :=
            Fin.ext (by simp only; omega)
          rw [hidx1] at h2
          exact hw ⟨p.1.2.1 + 1, by omega⟩ ⟨h0, h2⟩
        · simp only [hj0, hj1, ↓reduceIte] at h0 h2
          exact hw ⟨j.1 + 1, by omega⟩ ⟨h0, h2⟩⟩)
  invFun q :=
    ⟨(fun j ↦ if h : j.1 ≤ q.1.1 then q.2.1 ⟨j.1, by have := q.1.isLt; omega⟩
              else q.2.1 ⟨j.1 - 1, by have := j.isLt; omega⟩, q.1), by
      refine ⟨?_, ?_⟩
      · rw [avoids13_iff_forall']
        intro j ⟨h0, h2⟩
        have hq := (avoids13_iff_forall' q.2.1).mp q.2.2
        have hjlt : j.1 < n - 1 := j.isLt
        by_cases hj1 : j.1 + 1 ≤ q.1.1
        · have hj0 : j.1 ≤ q.1.1 := by omega
          simp only [hj0, hj1, ↓reduceDIte] at h0 h2
          exact hq ⟨j.1, by omega⟩ ⟨h0, h2⟩
        · by_cases hj0 : j.1 ≤ q.1.1
          · simp only [hj0, hj1, ↓reduceDIte] at h0 h2
            have hjeq : j.1 = q.1.1 := by omega
            have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨j.1, by omega⟩ :=
              Fin.ext (by simp only; omega)
            rw [hidx, h0] at h2
            cases h2
          · simp only [hj0, hj1, ↓reduceDIte] at h0 h2
            have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨j.1 - 1 + 1, by omega⟩ :=
              Fin.ext (by simp only; omega)
            rw [hidx] at h2
            exact hq ⟨j.1 - 1, by omega⟩ ⟨h0, h2⟩
      · have hnot : ¬ (q.1.1 + 1 ≤ q.1.1) := by omega
        simp only [le_refl, ↓reduceDIte, hnot]
        congr 1⟩
  left_inv p := by
    apply Subtype.ext
    ext j
    · dsimp only
      by_cases hj : j.1 ≤ p.1.2.1
      · simp [hj]
      · by_cases hj1 : j.1 = p.1.2.1 + 1
        · have hle : j.1 - 1 ≤ p.1.2.1 := by omega
          simp only [hj, ↓reduceDIte, hle, ↓reduceIte]
          have hidx0 : (⟨j.1 - 1, by omega⟩ : Fin n) = ⟨p.1.2.1, by omega⟩ :=
            Fin.ext (by simp only; omega)
          have hidx1 : (⟨p.1.2.1 + 1, by omega⟩ : Fin n) = j := Fin.ext hj1.symm
          rw [hidx0, p.2.2, hidx1]
        · have hnot : ¬ (j.1 - 1 ≤ p.1.2.1) := by omega
          simp only [hj, ↓reduceDIte, hnot, ↓reduceIte]
          have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          rw [hidx]
    · rfl
  right_inv q := by
    rcases q with ⟨i, ⟨v, hv⟩⟩
    ext j
    · rfl
    · dsimp only
      by_cases hj : j.1 ≤ i.1
      · simp [hj]
      · have hnot : ¬ (j.1 + 1 ≤ i.1) := by omega
        simp only [hj, hnot, ↓reduceIte, ↓reduceDIte]
        congr 1

/-- Combinatorial proof of Corollary 3.5, first part: for $n \ge 1$, the total number of levels
in $\mathcal{J}_n$ is $(n - 1) F_{2n}$. -/
theorem totalJLev_eq_comb {n : ℕ} (hn : 1 ≤ n) :
    totalJLev n = (n - 1) * Nat.fib (2 * n) := by
  have hsum_card : totalJLev n = Fintype.card (MarkedJLev n) := by
    rw [totalJLev_def, Fintype.card_subtype]
    have hsub : (∑ w : { w : Word 3 n // Avoids13 w }, levCount w.1) =
        ∑ w ∈ Finset.univ.filter (@Avoids13 n), levCount w :=
      (Finset.sum_subtype (Finset.univ.filter (@Avoids13 n)) (fun _ ↦ by simp) levCount).symm
    rw [hsub]
    have hfib := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter fun p : Word 3 n × Fin (n - 1) ↦
        Avoids13 p.1 ∧ p.1 ⟨p.2.1, by omega⟩ = p.1 ⟨p.2.1 + 1, by omega⟩)
      (Finset.univ.filter (@Avoids13 n))
      (fun p ↦ p.1)
    have hfilt : (Finset.univ.filter fun p : Word 3 n × Fin (n - 1) ↦
          Avoids13 p.1 ∧ p.1 ⟨p.2.1, by omega⟩ = p.1 ⟨p.2.1 + 1, by omega⟩).filter
          (fun p ↦ p.1 ∈ Finset.univ.filter (@Avoids13 n)) =
        Finset.univ.filter fun p : Word 3 n × Fin (n - 1) ↦
          Avoids13 p.1 ∧ p.1 ⟨p.2.1, by omega⟩ = p.1 ⟨p.2.1 + 1, by omega⟩ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      exact fun h ↦ h.1
    rw [hfilt] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw13 : Avoids13 w := (Finset.mem_filter.mp hw).2
    rw [levCount_def]
    refine Finset.card_bij (fun i _ ↦ (w, i))
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨⟨hw13, Fin.ext hi⟩, trivial⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hp.2.symm rfl⟩
        rw [← hp.2]
        exact congrArg Fin.val hp.1.2)
  rw [hsum_card, Fintype.card_congr (markedJLevEquiv n hn), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun w : Word 3 (n - 1) ↦ Avoids13 w) =
      Finset.univ.filter fun w : Word 3 (n - 1) ↦ ascDiffCount 2 w = 0 := by
    ext w; simp [avoids13_def]
  rw [hfilt, card_avoids13_eq_fib_comb (n - 1)]
  congr 2
  omega

/-! ## Marked ascents in $\mathcal{J}_n$ -/

/-- Marked ascents in $\mathcal{J}_n$: pairs $(w, i)$ with $w \in \mathcal{J}_n$ and
$w_i < w_{i+1}$. -/
abbrev MarkedJAsc (n : ℕ) : Type :=
  { p : Word 3 n × Fin (n - 1) //
    Avoids13 p.1 ∧ (p.1 ⟨p.2.1, by omega⟩ : ℕ) < (p.1 ⟨p.2.1 + 1, by omega⟩ : ℕ) }

private def markedJAscInvWord {n : ℕ} (i : Fin (n - 1)) (b : Bool)
    (u : Word 3 i.1) (v : Word 3 (n - i.1 - 2)) : Word 3 n :=
  fun j ↦
    if h1 : j.1 < i.1 then u ⟨j.1, h1⟩
    else if h2 : j.1 = i.1 then (if b then 1 else 0)
    else if h3 : j.1 = i.1 + 1 then (if b then 2 else 1)
    else v ⟨j.1 - (i.1 + 2), by omega⟩

/-- Marked-ascent decomposition bijection (Section 6, Proof of Corollary 3.5): splitting
$\lambda = \lambda' \underline{x} \lambda''$ at the marked ascent $x \in \{\text{1-2}, \text{2-3}\}$
(0-indexed `0-1` or `1-2`). -/
def markedJAscEquiv (n : ℕ) (hn : 2 ≤ n) :
    MarkedJAsc n ≃
      Σ i : Fin (n - 1),
        Bool × { u : Word 3 i.1 // Avoids13 u } × { v : Word 3 (n - i.1 - 2) // Avoids13 v } where
  toFun p :=
    ⟨p.1.2,
      (p.1.1 ⟨p.1.2.1, by omega⟩ == 1,
       ⟨fun j ↦ p.1.1 ⟨j.1, by omega⟩, by
          rw [avoids13_iff_forall']
          intro j
          exact (avoids13_iff_forall' p.1.1).mp p.2.1 ⟨j.1, by omega⟩⟩,
       ⟨fun j ↦ p.1.1 ⟨p.1.2.1 + 2 + j.1, by omega⟩, by
          rw [avoids13_iff_forall']
          intro j ⟨h0, h2⟩
          have hjlt : j.1 < n - p.1.2.1 - 2 - 1 := j.isLt
          have hw := (avoids13_iff_forall' p.1.1).mp p.2.1 ⟨p.1.2.1 + 2 + j.1, by omega⟩
          have hidx : (⟨p.1.2.1 + 2 + j.1 + 1, by omega⟩ : Fin n) =
              ⟨p.1.2.1 + 2 + (j.1 + 1), by omega⟩ := Fin.ext (by simp only; omega)
          rw [hidx] at hw
          exact hw ⟨h0, h2⟩⟩)⟩
  invFun s :=
    let i := s.1
    let b := s.2.1
    let u := s.2.2.1
    let v := s.2.2.2
    ⟨(markedJAscInvWord i b u.1 v.1, i), by
      refine ⟨?_, ?_⟩
      · rw [avoids13_iff_forall']
        intro j ⟨h0, h2⟩
        dsimp only [markedJAscInvWord] at h0 h2
        have hjlt : j.1 < n - 1 := j.isLt
        by_cases hj1 : j.1 + 1 < i.1
        · have hj0 : j.1 < i.1 := by omega
          simp only [hj0, hj1, ↓reduceDIte] at h0 h2
          exact (avoids13_iff_forall' u.1).mp u.2 ⟨j.1, by omega⟩ ⟨h0, h2⟩
        · by_cases hj0 : j.1 < i.1
          · have hjeq : j.1 + 1 = i.1 := by omega
            simp only [hjeq, lt_irrefl, ↓reduceDIte] at h2
            cases hb : b <;> simp [hb] at h2
          · by_cases hji : j.1 = i.1
            · simp only [hji, lt_irrefl, ↓reduceDIte] at h0
              have hnot1 : ¬ (i.1 + 1 < i.1) := by omega
              have hnot2 : ¬ (i.1 + 1 = i.1) := by omega
              simp only [hji, hnot1, hnot2, ↓reduceDIte] at h2
              cases hb : b <;> simp [hb] at h0 h2
            · by_cases hji1 : j.1 = i.1 + 1
              · have hnot1 : ¬ (i.1 + 1 < i.1) := by omega
                have hnot2 : ¬ (i.1 + 1 = i.1) := by omega
                simp only [hji1, hnot1, hnot2, ↓reduceDIte] at h0
                cases hb : b <;> simp [hb] at h0
              · have hnot1 : ¬ (j.1 + 1 < i.1) := by omega
                have hnot2 : ¬ (j.1 + 1 = i.1) := by omega
                have hnot3 : ¬ (j.1 + 1 = i.1 + 1) := by omega
                simp only [hj0, hji, hji1, ↓reduceDIte] at h0
                simp only [hnot1, hnot2, hnot3, ↓reduceDIte] at h2
                have hv := (avoids13_iff_forall' v.1).mp v.2 ⟨j.1 - (i.1 + 2), by omega⟩
                have hidx : (⟨j.1 - (i.1 + 2) + 1, by omega⟩ : Fin (n - i.1 - 2)) =
                    ⟨j.1 + 1 - (i.1 + 2), by omega⟩ := Fin.ext (by simp only; omega)
                rw [hidx] at hv
                exact hv ⟨h0, h2⟩
      · dsimp only [markedJAscInvWord]
        have hnot1 : ¬ (i.1 < i.1) := lt_irrefl _
        have hnot2 : ¬ (i.1 + 1 < i.1) := by omega
        have hnot3 : ¬ (i.1 + 1 = i.1) := by omega
        simp only [hnot1, hnot2, hnot3, ↓reduceDIte]
        cases b <;> decide⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext (funext fun j ↦ ?_) rfl
    dsimp only [markedJAscInvWord]
    have hasc := p.2.2
    have h13 := (avoids13_iff_forall' p.1.1).mp p.2.1 p.1.2
    have hcases : (p.1.1 ⟨p.1.2.1, by omega⟩ = 0 ∧ p.1.1 ⟨p.1.2.1 + 1, by omega⟩ = 1) ∨
        (p.1.1 ⟨p.1.2.1, by omega⟩ = 1 ∧ p.1.1 ⟨p.1.2.1 + 1, by omega⟩ = 2) := by
      have ha : (p.1.1 ⟨p.1.2.1, by omega⟩ : ℕ) < 3 := (p.1.1 _).isLt
      have hb : (p.1.1 ⟨p.1.2.1 + 1, by omega⟩ : ℕ) < 3 := (p.1.1 _).isLt
      by_cases h0 : (p.1.1 ⟨p.1.2.1, by omega⟩ : ℕ) = 0
      · left
        have h0' : p.1.1 ⟨p.1.2.1, by omega⟩ = 0 := Fin.ext h0
        have hne2 : p.1.1 ⟨p.1.2.1 + 1, by omega⟩ ≠ 2 := fun h2 ↦ h13 ⟨h0', h2⟩
        have hne2' : (p.1.1 ⟨p.1.2.1 + 1, by omega⟩ : ℕ) ≠ 2 := fun h ↦ hne2 (Fin.ext h)
        exact ⟨h0', Fin.ext (by omega)⟩
      · right
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    by_cases hj1 : j.1 < p.1.2.1
    · simp [hj1]
    · simp only [hj1, ↓reduceDIte]
      by_cases hj2 : j.1 = p.1.2.1
      · simp only [hj2, ↓reduceDIte]
        have hidx : (⟨p.1.2.1, by omega⟩ : Fin n) = j := Fin.ext hj2.symm
        rw [← hidx]
        rcases hcases with ⟨hx, _⟩ | ⟨hx, _⟩ <;> simp [hx]
      · simp only [hj2, ↓reduceDIte]
        by_cases hj3 : j.1 = p.1.2.1 + 1
        · simp only [hj3, ↓reduceDIte]
          have hidx : (⟨p.1.2.1 + 1, by omega⟩ : Fin n) = j := Fin.ext hj3.symm
          rw [← hidx]
          rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]
        · simp only [hj3, ↓reduceDIte]
          exact congrArg p.1.1 (Fin.ext (by dsimp only; omega))
  right_inv s := by
    rcases s with ⟨i, ⟨b, ⟨u, hu⟩, ⟨v, hv⟩⟩⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    dsimp only [markedJAscInvWord]
    refine Prod.ext ?_ (Prod.ext (Subtype.ext (funext fun j ↦ ?_))
      (Subtype.ext (funext fun j ↦ ?_)))
    · have hnot : ¬ (i.1 < i.1) := lt_irrefl _
      simp only [hnot, ↓reduceDIte]
      cases b <;> rfl
    · have hj : j.1 < i.1 := j.isLt
      simp [hj]
    · have hnot1 : ¬ (i.1 + 2 + j.1 < i.1) := by omega
      have hnot2 : ¬ (i.1 + 2 + j.1 = i.1) := by omega
      have hnot3 : ¬ (i.1 + 2 + j.1 = i.1 + 1) := by omega
      simp only [hnot1, hnot2, hnot3, ↓reduceDIte]
      congr 1; ext; simp only; omega

/-- Marked-ascent convolution formula (Section 6, Proof of Corollary 3.5): for $n \ge 1$,
$\mathrm{totalJAsc}(n) = 2 \sum_{i=1}^{n-1} F_{2i} F_{2n - 2i}$. -/
theorem totalJAsc_eq_two_mul_sum_fib_comb {n : ℕ} (hn : 1 ≤ n) :
    totalJAsc n = 2 * ∑ i ∈ Finset.Icc 1 (n - 1), Nat.fib (2 * i) * Nat.fib (2 * n - 2 * i) := by
  match n with
  | 0 => omega
  | 1 =>
    simp [totalJAsc_def, ascCount_one]
  | m + 2 =>
    have hsum_card : totalJAsc (m + 2) = Fintype.card (MarkedJAsc (m + 2)) := by
      rw [totalJAsc_def, Fintype.card_subtype]
      have hsub : (∑ w : { w : Word 3 (m + 2) // Avoids13 w }, ascCount w.1) =
          ∑ w ∈ Finset.univ.filter (@Avoids13 (m + 2)), ascCount w :=
        (Finset.sum_subtype (Finset.univ.filter (@Avoids13 (m + 2))) (fun _ ↦ by simp)
          ascCount).symm
      rw [hsub]
      let P : Word 3 (m + 2) × Fin (m + 1) → Prop := fun p ↦
        Avoids13 p.1 ∧ (p.1 ⟨p.2.1, by omega⟩ : ℕ) < (p.1 ⟨p.2.1 + 1, by omega⟩ : ℕ)
      change _ = (Finset.univ.filter P).card
      have hfib := Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ.filter P) (Finset.univ.filter (@Avoids13 (m + 2))) (fun p ↦ p.1)
      have hfilt : (Finset.univ.filter P).filter
            (fun p ↦ p.1 ∈ Finset.univ.filter (@Avoids13 (m + 2))) =
          Finset.univ.filter P := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp, P]
        exact fun h ↦ h.1
      rw [hfilt] at hfib
      rw [← hfib]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw13 : Avoids13 w := (Finset.mem_filter.mp hw).2
      rw [ascCount_def]
      refine Finset.card_bij (fun i _ ↦ (w, i))
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hi ⊢
          exact ⟨⟨hw13, hi⟩, trivial⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
          refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hp.2.symm rfl⟩
          rw [← hp.2]
          exact hp.1.2)
    have hcardJ : ∀ r : ℕ, Fintype.card { w : Word 3 r // Avoids13 w } = Nat.fib (2 * r + 2) := by
      intro r
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun w : Word 3 r ↦ Avoids13 w) =
          Finset.univ.filter fun w : Word 3 r ↦ ascDiffCount 2 w = 0 := by
        ext w; simp [avoids13_def]
      rw [hfilt, card_avoids13_eq_fib_comb]
    rw [hsum_card, Fintype.card_congr (markedJAscEquiv (m + 2) (by omega)), Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_bool, hcardJ, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun (i : Fin (m + 1)) _ ↦ i.1 + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by simp only; omega⟩)
      (fun i _ ↦ by
        have h1 : 2 * i.1 + 2 = 2 * (i.1 + 1) := by omega
        have h2 : 2 * (m + 2 - i.1 - 2) + 2 = 2 * (m + 2) - 2 * (i.1 + 1) := by omega
        rw [h1, h2])

/-! ## Fibonacci–Lucas convolution identities (Section 6, lines 671 & 673) -/

private theorem lucas_add_two_add_lucas_eq_five_fib (n : ℕ) :
    Nat.lucas (n + 2) + Nat.lucas n = 5 * Nat.fib (n + 1) := by
  cases n with
  | zero =>
    simp
  | succ m =>
    have h0 : Nat.lucas (m + 1) = Nat.fib m + Nat.fib (m + 2) :=
      Nat.lucas_succ_eq_fib_add_fib_add_two m
    have h1 : Nat.lucas (m + 3) = Nat.fib (m + 2) + Nat.fib (m + 4) := by
      have := Nat.lucas_succ_eq_fib_add_fib_add_two (m + 2)
      simpa only [show m + 2 + 1 = m + 3 by omega, show m + 2 + 2 = m + 4 by omega] using this
    have hf1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have hf2 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have hf3 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    omega

private theorem lucas_even_diff_eq_five_fib (n : ℕ) :
    (Nat.lucas (2 * n + 4) : ℤ) - (Nat.lucas (2 * n) : ℤ) = 5 * (Nat.fib (2 * n + 2) : ℤ) := by
  have h1 : Nat.lucas (2 * n + 3) + Nat.lucas (2 * n + 1) = 5 * Nat.fib (2 * n + 2) := by
    have := lucas_add_two_add_lucas_eq_five_fib (2 * n + 1)
    simpa only [show 2 * n + 1 + 2 = 2 * n + 3 by omega,
      show 2 * n + 1 + 1 = 2 * n + 2 by omega] using this
  have h2 : Nat.lucas (2 * n + 2) = Nat.lucas (2 * n) + Nat.lucas (2 * n + 1) :=
    Nat.lucas_add_two (2 * n)
  have h3 : Nat.lucas (2 * n + 3) = Nat.lucas (2 * n + 1) + Nat.lucas (2 * n + 2) := by
    simpa only [show 2 * n + 1 + 2 = 2 * n + 3 by omega,
      show 2 * n + 1 + 1 = 2 * n + 2 by omega] using Nat.lucas_add_two (2 * n + 1)
  have h4 : Nat.lucas (2 * n + 4) = Nat.lucas (2 * n + 2) + Nat.lucas (2 * n + 3) := by
    simpa only [show 2 * n + 2 + 2 = 2 * n + 4 by omega,
      show 2 * n + 2 + 1 = 2 * n + 3 by omega] using Nat.lucas_add_two (2 * n + 2)
  have hN : Nat.lucas (2 * n + 4) = Nat.lucas (2 * n) + 5 * Nat.fib (2 * n + 2) := by omega
  have hZ : (Nat.lucas (2 * n + 4) : ℤ) =
      (Nat.lucas (2 * n) : ℤ) + 5 * (Nat.fib (2 * n + 2) : ℤ) := by exact_mod_cast hN
  linarith

/-- Benjamin–Quinn Identity 58 (Section 6, line 673, integer form): for $n \ge 1$,
$5 \sum_{i=1}^{n-1} F_i F_{n-i} = n L_n - F_n$. -/
theorem five_mul_sum_fib_mul_int {n : ℕ} (hn : 1 ≤ n) :
    5 * (∑ i ∈ Finset.Icc 1 (n - 1), (Nat.fib i : ℤ) * (Nat.fib (n - i) : ℤ)) =
      (n : ℤ) * (Nat.lucas n : ℤ) - (Nat.fib n : ℤ) := by
  let S (m : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 (m - 1), (Nat.fib i : ℤ) * (Nat.fib (m - i) : ℤ)
  have hrec : ∀ m : ℕ, 1 ≤ m → S (m + 2) = S (m + 1) + S m + (Nat.fib (m + 1) : ℤ) := by
    intro m hm
    have hsplit : S (m + 2) =
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib i : ℤ) * (Nat.fib (m + 2 - i) : ℤ)) +
          (Nat.fib (m + 1) : ℤ) * (Nat.fib 1 : ℤ) := by
      dsimp only [S]
      rw [show m + 2 - 1 = m + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
      simp
    have hsub :
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib i : ℤ) * (Nat.fib (m + 2 - i) : ℤ)) =
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib i : ℤ) * (Nat.fib (m + 1 - i) : ℤ)) +
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib i : ℤ) * (Nat.fib (m - i) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hf : Nat.fib (m + 2 - i) = Nat.fib (m - i) + Nat.fib (m + 1 - i) := by
        rw [show m + 2 - i = (m - i) + 2 by omega, show m + 1 - i = (m - i) + 1 by omega]
        exact Nat.fib_add_two
      have hfZ : (Nat.fib (m + 2 - i) : ℤ) =
          (Nat.fib (m - i) : ℤ) + (Nat.fib (m + 1 - i) : ℤ) := by exact_mod_cast hf
      rw [hfZ]; ring
    have htail :
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib i : ℤ) * (Nat.fib (m - i) : ℤ)) = S m := by
      dsimp only [S]
      have hlast : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hlast, Finset.sum_Icc_succ_top (by omega)]
      simp only [Nat.sub_self, Nat.fib_zero, Nat.cast_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hlast]
    have hmid :
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib i : ℤ) * (Nat.fib (m + 1 - i) : ℤ)) = S (m + 1) := by
      simp [S]
    rw [hsplit, hsub, hmid, htail]
    simp
  suffices h : ∀ k : ℕ, 5 * S (k + 1) =
      ((k + 1 : ℕ) : ℤ) * (Nat.lucas (k + 1) : ℤ) - (Nat.fib (k + 1) : ℤ) by
    have := h (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [S]
  | one =>
    simp [S]
  | more m ih0 ih1 =>
    have hr : S (m + 3) = S (m + 2) + S (m + 1) + (Nat.fib (m + 2) : ℤ) := by
      have := hrec (m + 1) (by omega)
      simpa only [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] using this
    have hL : (Nat.lucas (m + 3) : ℤ) = (Nat.lucas (m + 1) : ℤ) + (Nat.lucas (m + 2) : ℤ) := by
      exact_mod_cast Nat.lucas_add_two (m + 1)
    have hF : (Nat.fib (m + 3) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 1)
    have h5F : (Nat.lucas (m + 3) : ℤ) + (Nat.lucas (m + 1) : ℤ) =
        5 * (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast lucas_add_two_add_lucas_eq_five_fib (m + 1)
    have ih1' : 5 * S (m + 2) = ((m + 2 : ℕ) : ℤ) * (Nat.lucas (m + 2) : ℤ) -
        (Nat.fib (m + 2) : ℤ) := by
      simpa only [show m + 1 + 1 = m + 2 by omega] using ih1
    rw [show m + 2 + 1 = m + 3 by omega]
    push_cast at ih0 ih1' ⊢
    linear_combination 5 * hr + ih1' + ih0 - ((m : ℤ) + 2) * hL + hF - h5F

/-- Benjamin–Quinn Identity 58 (Section 6, line 673, natural number form): for $n \ge 1$,
$5 \sum_{i=1}^{n-1} F_i F_{n-i} = n L_n - F_n$. -/
theorem five_mul_sum_fib_mul {n : ℕ} (hn : 1 ≤ n) :
    5 * (∑ i ∈ Finset.Icc 1 (n - 1), Nat.fib i * Nat.fib (n - i)) =
      n * Nat.lucas n - Nat.fib n := by
  have hZ := five_mul_sum_fib_mul_int hn
  have hN : 5 * (∑ i ∈ Finset.Icc 1 (n - 1), Nat.fib i * Nat.fib (n - i)) + Nat.fib n =
      n * Nat.lucas n := by
    have hZ' : ((5 * (∑ i ∈ Finset.Icc 1 (n - 1), Nat.fib i * Nat.fib (n - i)) +
        Nat.fib n : ℕ) : ℤ) = ((n * Nat.lucas n : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat.inj hZ'
  omega

/-- Even-index Fibonacci–Lucas convolution identity (Section 6, line 671, integer form):
for $n \ge 1$,
$5 \sum_{i=1}^{n-1} F_{2i} F_{2n - 2i} = (n - 1) L_{2n} - 2 F_{2n - 2}$. -/
theorem five_mul_sum_fib_even_mul_int {n : ℕ} (hn : 1 ≤ n) :
    5 * (∑ i ∈ Finset.Icc 1 (n - 1), (Nat.fib (2 * i) : ℤ) * (Nat.fib (2 * n - 2 * i) : ℤ)) =
      ((n : ℤ) - 1) * (Nat.lucas (2 * n) : ℤ) - 2 * (Nat.fib (2 * n - 2) : ℤ) := by
  let E (m : ℕ) : ℤ :=
    ∑ i ∈ Finset.Icc 1 (m - 1), (Nat.fib (2 * i) : ℤ) * (Nat.fib (2 * m - 2 * i) : ℤ)
  have hfib_even : ∀ r : ℕ,
      (Nat.fib (2 * (r + 2)) : ℤ) =
        3 * (Nat.fib (2 * (r + 1)) : ℤ) - (Nat.fib (2 * r) : ℤ) := by
    intro r
    have h1 : Nat.fib (2 * r + 2) = Nat.fib (2 * r) + Nat.fib (2 * r + 1) := Nat.fib_add_two
    have h2 : Nat.fib (2 * r + 3) = Nat.fib (2 * r + 1) + Nat.fib (2 * r + 2) := Nat.fib_add_two
    have h3 : Nat.fib (2 * r + 4) = Nat.fib (2 * r + 2) + Nat.fib (2 * r + 3) := Nat.fib_add_two
    have hN : Nat.fib (2 * (r + 2)) + Nat.fib (2 * r) = 3 * Nat.fib (2 * (r + 1)) := by
      rw [show 2 * (r + 2) = 2 * r + 4 by omega, show 2 * (r + 1) = 2 * r + 2 by omega]
      omega
    have hZ : (Nat.fib (2 * (r + 2)) : ℤ) + (Nat.fib (2 * r) : ℤ) =
        3 * (Nat.fib (2 * (r + 1)) : ℤ) := by exact_mod_cast hN
    linarith
  have hluc_even : ∀ r : ℕ,
      (Nat.lucas (2 * (r + 2)) : ℤ) =
        3 * (Nat.lucas (2 * (r + 1)) : ℤ) - (Nat.lucas (2 * r) : ℤ) := by
    intro r
    have h1 : Nat.lucas (2 * r + 2) = Nat.lucas (2 * r) + Nat.lucas (2 * r + 1) :=
      Nat.lucas_add_two _
    have h2 : Nat.lucas (2 * r + 3) = Nat.lucas (2 * r + 1) + Nat.lucas (2 * r + 2) :=
      Nat.lucas_add_two _
    have h3 : Nat.lucas (2 * r + 4) = Nat.lucas (2 * r + 2) + Nat.lucas (2 * r + 3) :=
      Nat.lucas_add_two _
    have hN : Nat.lucas (2 * (r + 2)) + Nat.lucas (2 * r) = 3 * Nat.lucas (2 * (r + 1)) := by
      rw [show 2 * (r + 2) = 2 * r + 4 by omega, show 2 * (r + 1) = 2 * r + 2 by omega]
      omega
    have hZ : (Nat.lucas (2 * (r + 2)) : ℤ) + (Nat.lucas (2 * r) : ℤ) =
        3 * (Nat.lucas (2 * (r + 1)) : ℤ) := by exact_mod_cast hN
    linarith
  have hrec : ∀ m : ℕ, 1 ≤ m → E (m + 2) = 3 * E (m + 1) - E m + (Nat.fib (2 * m + 2) : ℤ) := by
    intro m hm
    have hsplit : E (m + 2) =
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib (2 * i) : ℤ) * (Nat.fib (2 * (m + 2) - 2 * i) : ℤ)) +
          (Nat.fib (2 * (m + 1)) : ℤ) * (Nat.fib 2 : ℤ) := by
      dsimp only [E]
      rw [show m + 2 - 1 = m + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
      simp [show 2 * (m + 2) - 2 * (m + 1) = 2 by omega]
    have hsub :
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib (2 * i) : ℤ) * (Nat.fib (2 * (m + 2) - 2 * i) : ℤ)) =
        3 * (∑ i ∈ Finset.Icc 1 m, (Nat.fib (2 * i) : ℤ) * (Nat.fib (2 * (m + 1) - 2 * i) : ℤ)) -
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib (2 * i) : ℤ) * (Nat.fib (2 * m - 2 * i) : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hf := hfib_even (m - i)
      rw [show 2 * (m - i + 2) = 2 * (m + 2) - 2 * i by omega,
        show 2 * (m - i + 1) = 2 * (m + 1) - 2 * i by omega,
        show 2 * (m - i) = 2 * m - 2 * i by omega] at hf
      rw [hf]; ring
    have htail :
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib (2 * i) : ℤ) * (Nat.fib (2 * m - 2 * i) : ℤ)) = E m := by
      dsimp only [E]
      have hlast : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hlast, Finset.sum_Icc_succ_top (by omega)]
      simp only [Nat.sub_self, Nat.fib_zero, Nat.cast_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hlast]
    have hmid :
        (∑ i ∈ Finset.Icc 1 m, (Nat.fib (2 * i) : ℤ) * (Nat.fib (2 * (m + 1) - 2 * i) : ℤ)) =
          E (m + 1) := by
      simp [E]
    rw [hsplit, hsub, hmid, htail]
    have hf2 : Nat.fib 2 = 1 := by decide
    rw [hf2, show 2 * (m + 1) = 2 * m + 2 by omega]
    ring
  suffices h : ∀ k : ℕ, 5 * E (k + 1) =
      (k : ℤ) * (Nat.lucas (2 * (k + 1)) : ℤ) - 2 * (Nat.fib (2 * k) : ℤ) by
    have := h (n - 1)
    have h1 : n - 1 + 1 = n := by omega
    have h2 : 2 * (n - 1) = 2 * n - 2 := by omega
    have h3 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [h1, h2, h3] at this
    exact this
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [E]
  | one =>
    have hF2 : Nat.fib 2 = 1 := by decide
    simp [E, hF2]
  | more m ih0 ih1 =>
    have hr : E (m + 3) = 3 * E (m + 2) - E (m + 1) + (Nat.fib (2 * (m + 2)) : ℤ) := by
      have := hrec (m + 1) (by omega)
      simpa only [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega,
        show 2 * (m + 1) + 2 = 2 * (m + 2) by omega] using this
    have hL : (Nat.lucas (2 * (m + 3)) : ℤ) =
        3 * (Nat.lucas (2 * (m + 2)) : ℤ) - (Nat.lucas (2 * (m + 1)) : ℤ) := by
      simpa only [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] using
        hluc_even (m + 1)
    have hF := hfib_even m
    have hdiff : (Nat.lucas (2 * (m + 3)) : ℤ) - (Nat.lucas (2 * (m + 1)) : ℤ) =
        5 * (Nat.fib (2 * (m + 2)) : ℤ) := by
      simpa only [show 2 * (m + 1) + 4 = 2 * (m + 3) by omega,
        show 2 * (m + 1) + 2 = 2 * (m + 2) by omega] using lucas_even_diff_eq_five_fib (m + 1)
    have ih1' : 5 * E (m + 2) = ((m + 1 : ℕ) : ℤ) * (Nat.lucas (2 * (m + 2)) : ℤ) -
        2 * (Nat.fib (2 * (m + 1)) : ℤ) := by
      simpa only [show m + 1 + 1 = m + 2 by omega] using ih1
    rw [show m + 2 + 1 = m + 3 by omega]
    push_cast at ih0 ih1' ⊢
    linear_combination 5 * hr + 3 * ih1' - ih0 - ((m : ℤ) + 1) * hL + 2 * hF - hdiff

/-- Even-index Fibonacci–Lucas convolution identity (Section 6, line 671, natural number form):
for $n \ge 1$,
$5 \sum_{i=1}^{n-1} F_{2i} F_{2n - 2i} = (n - 1) L_{2n} - 2 F_{2n - 2}$. -/
theorem five_mul_sum_fib_even_mul {n : ℕ} (hn : 1 ≤ n) :
    5 * (∑ i ∈ Finset.Icc 1 (n - 1), Nat.fib (2 * i) * Nat.fib (2 * n - 2 * i)) =
      (n - 1) * Nat.lucas (2 * n) - 2 * Nat.fib (2 * n - 2) := by
  have hZ := five_mul_sum_fib_even_mul_int hn
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hN : 5 * (∑ i ∈ Finset.Icc 1 (n - 1), Nat.fib (2 * i) * Nat.fib (2 * n - 2 * i)) +
      2 * Nat.fib (2 * n - 2) = (n - 1) * Nat.lucas (2 * n) := by
    have hZ' : ((5 * (∑ i ∈ Finset.Icc 1 (n - 1), Nat.fib (2 * i) * Nat.fib (2 * n - 2 * i)) +
        2 * Nat.fib (2 * n - 2) : ℕ) : ℤ) = (((n - 1) * Nat.lucas (2 * n) : ℕ) : ℤ) := by
      push_cast
      rw [hsub]
      linarith
    exact Int.ofNat.inj hZ'
  omega

/-- Combinatorial proof of Corollary 3.5, second part (integer form): for $n \ge 1$,
$5 \cdot \mathrm{totalJAsc}(n) = 2(n - 1) L_{2n} - 4 F_{2n - 2}$. -/
theorem five_mul_totalJAsc_eq_int_comb {n : ℕ} (hn : 1 ≤ n) :
    5 * (totalJAsc n : ℤ) =
      2 * ((n : ℤ) - 1) * (Nat.lucas (2 * n) : ℤ) - 4 * (Nat.fib (2 * n - 2) : ℤ) := by
  have htot := totalJAsc_eq_two_mul_sum_fib_comb hn
  have hconv := five_mul_sum_fib_even_mul_int hn
  have htotZ : (totalJAsc n : ℤ) =
      2 * ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.fib (2 * i) : ℤ) * (Nat.fib (2 * n - 2 * i) : ℤ) := by
    exact_mod_cast htot
  linear_combination 5 * htotZ + 2 * hconv

/-- Combinatorial proof of Corollary 3.5, second part (natural number form): for $n \ge 1$,
$5 \cdot \mathrm{totalJAsc}(n) = 2(n - 1) L_{2n} - 4 F_{2n - 2}$. -/
theorem five_mul_totalJAsc_eq_comb {n : ℕ} (hn : 1 ≤ n) :
    5 * totalJAsc n = 2 * (n - 1) * Nat.lucas (2 * n) - 4 * Nat.fib (2 * n - 2) := by
  have hZ := five_mul_totalJAsc_eq_int_comb hn
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hN : 5 * totalJAsc n + 4 * Nat.fib (2 * n - 2) = 2 * (n - 1) * Nat.lucas (2 * n) := by
    have hZ' : ((5 * totalJAsc n + 4 * Nat.fib (2 * n - 2) : ℕ) : ℤ) =
        ((2 * (n - 1) * Nat.lucas (2 * n) : ℕ) : ℤ) := by
      push_cast
      rw [hsub]
      linarith
    exact Int.ofNat.inj hZ'
  omega

end Papers.arxiv_2504_03013
