module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jonathan Chapman and Akshat Mudgal, "Counting 2 x 2 integer matrices with a given determinant",
   arXiv:2509.20259, https://arxiv.org/abs/2509.20259. Original paper copyright (c) 2026
   Jonathan Chapman and Akshat Mudgal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2509_20259.Basic

import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Counting $2 \times 2$ Integer Matrices with a Given Determinant: Quadruple-to-Line Reduction

This module formalizes the initial reduction in Section 3 of Chapman and Mudgal
(`arXiv:2509.20259`, `\eqref{eqn3.1}`), expressing the determinant-$h$ box count $T(h, N)$ in terms
of coprime line-solution counts $r_{u,v}(h / d)$ for $1 \le v < u \le N / d$ up to an error of
$O_\varepsilon(N^{1 + \varepsilon})$.

## Main declarations

* `restrictedLineCount`, `restrictedLineCount_def`, `restrictedLineCount_swap`:
  the line count $r_{u,v}(n) = \sum_{x, y \in [-N, N]} \mathbf{1}_{u x - v y = n}$ and its
  symmetry $r_{v,u}(n) = r_{u,v}(n)$.
* `exists_abs_matrixDetCount_sub_reduced_le`:
  the reduction `\eqref{eqn3.1}` bounding
  $|T(h, N) - 8 \sum_{d \mid h,\, d \le N} \sum_{1 \le v < u \le N/d,\, (u,v)=1} r_{u,v}(h/d)| \le
  C N^{1 + \varepsilon}$ for $1 \le h \le 2 N^2$.

## Source correspondence

* `Paper_1.tex` (`arXiv:2509.20259`), Section 3:
  - Definition of $r_{u,v}(n)$ (`Paper_1.tex`, line 331).
  - Reduction to coprime pairs $1 \le v < u \le N / d$ (`Paper_1.tex`, lines 324--329,
    `\eqref{eqn3.1}`).
-/

@[expose] public section

namespace Papers.arxiv_2509_20259

/-! ### Restricted Line Counts and Symmetry -/

/-- The restricted line count $r_{u,v}(n) = \sum_{x, y \in [-N, N]} \mathbf{1}_{ux - vy = n}$. -/
def restrictedLineCount (N u v : ℕ) (n : ℤ) : ℕ :=
  ((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N).filter
    (fun p ↦ (u : ℤ) * p.1 - (v : ℤ) * p.2 = n)).card

/-- Definitional unfolding of `restrictedLineCount`. -/
lemma restrictedLineCount_def (N u v : ℕ) (n : ℤ) :
    restrictedLineCount N u v n =
      ((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N).filter
        (fun p ↦ (u : ℤ) * p.1 - (v : ℤ) * p.2 = n)).card :=
  rfl

/-- Symmetry $r_{v,u}(n) = r_{u,v}(n)$ induced by $(x, y) \mapsto (-y, -x)$. -/
lemma restrictedLineCount_swap {N u v : ℕ} (n : ℤ) :
    restrictedLineCount N v u n = restrictedLineCount N u v n := by
  rw [restrictedLineCount_def, restrictedLineCount_def]
  refine Finset.card_bij (fun p _ ↦ (-p.2, -p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith [hp.2]⟩
  · intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    refine ⟨(-p.2, -p.1), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith [hp.2]⟩

/-! ### Quadruple-to-Line Reduction `\eqref{eqn3.1}` -/

/-- Partition identity `(s.filter p).card + (s.filter (¬ p ·)).card = s.card`. -/
private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p x <;> simp [hx]

/-- Divisor bound $\tau(h) \ll_\varepsilon N^\varepsilon$ for $1 \le h \le 2N^2$. -/
private lemma exists_pos_divisors_card_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 → (h.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε := by
  rcases TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε) with ⟨C₀, hC₀, hbound⟩
  refine ⟨C₀ * (2 : ℝ) ^ (ε / 2), by positivity, fun h N hh hhN ↦ ?_⟩
  have hN : 1 ≤ N := by
    by_contra hN0; push Not at hN0; have : N = 0 := by omega
    subst this; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hrpow : (h : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε := by
    calc (h : ℝ) ^ (ε / 2)
        ≤ (2 * (N : ℝ) ^ 2) ^ (ε / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg h) (by exact_mod_cast hhN) (le_of_lt (half_pos hε))
      _ = (2 : ℝ) ^ (ε / 2) * ((N : ℝ) ^ 2) ^ (ε / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (ε / 2) * ((N : ℝ) ^ (2 : ℝ)) ^ (ε / 2) := by norm_cast
      _ = (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ((2 : ℝ) * (ε / 2)) := by
          rw [← Real.rpow_mul (le_of_lt hN_pos)]
      _ = (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε := by ring_nf
  calc (h.divisors.card : ℝ) ≤ C₀ * (h : ℝ) ^ (ε / 2) := hbound h
    _ ≤ C₀ * ((2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hrpow (le_of_lt hC₀)
    _ = C₀ * (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε := by ring

/-- Bound $d'(h) \le 2 \tau(h)$ for $h \ge 1$. -/
private lemma restrictedDivisorCount_le_two_mul_divisors {N h : ℕ} (hh : 1 ≤ h) :
    restrictedDivisorCount N (h : ℤ) ≤ 2 * h.divisors.card := by
  rw [restrictedDivisorCount_def]
  have hle :
      ((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N).filter (fun p ↦ p.1 * p.2 = (h : ℤ))).card ≤
        ((Finset.univ : Finset Bool) ×ˢ h.divisors).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (decide (0 < p.1), p.1.natAbs)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Nat.mem_divisors, true_and]
      refine ⟨⟨p.2.natAbs, ?_⟩, by omega⟩
      have habs : (p.1 * p.2).natAbs = h := by rw [hp.2]; exact Int.natAbs_natCast h
      rw [Int.natAbs_mul] at habs; exact habs.symm
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      rcases Prod.mk.inj heq with ⟨hsgn, habs⟩
      have hp1_ne : p₁.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hp₁; omega
      have h1_eq : p₁.1 = p₂.1 := by
        by_cases hpos : 0 < p₁.1
        · have hpos2 : 0 < p₂.1 :=
            of_decide_eq_true (by rw [← hsgn, decide_eq_true_eq]; exact hpos)
          omega
        · have hneg2 : ¬ 0 < p₂.1 :=
            of_decide_eq_false (by rw [← hsgn, decide_eq_false_iff_not]; exact hpos)
          omega
      rw [h1_eq] at hp₁
      exact Prod.ext h1_eq (mul_left_cancel₀ (by omega) (hp₁.2.trans hp₂.2.symm))
  simpa using hle

/-- Quadruple count with at least one zero entry. -/
private def detQuadrupleZeroCount (N h : ℕ) : ℕ :=
  (((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N) ×ˢ
    (Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N)).filter
      (fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = (h : ℤ) ∧
        (q.1.1 = 0 ∨ q.1.2 = 0 ∨ q.2.1 = 0 ∨ q.2.2 = 0))).card

/-- Quadruple count with all entries non-zero. -/
private def detQuadrupleNonzeroCount (N : ℕ) (h : ℤ) : ℕ :=
  (((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N) ×ˢ
    (Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N)).filter
      (fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = h ∧
        ¬ (q.1.1 = 0 ∨ q.1.2 = 0 ∨ q.2.1 = 0 ∨ q.2.2 = 0))).card

/-- Quadruple count with $a \ge 1, b \ge 1, c \ne 0, d \ne 0$. -/
private def detQuadruplePosCount (N : ℕ) (h : ℤ) : ℕ :=
  (((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N) ×ˢ
    (Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N)).filter
      (fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = h ∧
        1 ≤ q.1.1 ∧ 1 ≤ q.1.2 ∧ q.2.1 ≠ 0 ∧ q.2.2 ≠ 0)).card

/-- GCD-reduced line-count sum over all coprime pairs $1 \le u, v \le N / d$. -/
private def gcdCoprimeLineSum (h N : ℕ) : ℕ :=
  ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
    ∑ u ∈ Finset.Icc 1 (N / d),
      ∑ v ∈ (Finset.Icc 1 (N / d)).filter (fun v ↦ u.Coprime v),
        restrictedLineCount N u v ((h / d : ℕ) : ℤ)

/-- Off-diagonal ($1 \le v < u \le N / d$) coprime line-count sum. -/
private def offDiagLineSum (h N : ℕ) : ℕ :=
  ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
    ∑ u ∈ Finset.Icc 1 (N / d),
      ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
        restrictedLineCount N u v ((h / d : ℕ) : ℤ)

/-- Diagonal ($u = v = 1$) line-count sum. -/
private def diagLineSum (h N : ℕ) : ℕ :=
  ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
    ∑ u ∈ Finset.Icc 1 (N / d),
      (if u = 1 then restrictedLineCount N 1 1 ((h / d : ℕ) : ℤ) else 0)

/-- Bound on quadruples $((a, b), (c, d)) \in [-N, N]^4$ with $ad - bc = h$ and $abcd = 0$. -/
private lemma detQuadrupleZeroCount_le {N h : ℕ} (hh : 1 ≤ h) :
    detQuadrupleZeroCount N h ≤ 8 * (2 * N + 1) * h.divisors.card := by
  let I := Finset.Icc (-N : ℤ) N
  let S := (I ×ˢ I) ×ˢ (I ×ˢ I)
  let P := fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = (h : ℤ)
  have hI_card : I.card = 2 * N + 1 := by simp only [I, Int.card_Icc]; omega
  have hsub :
      S.filter (fun q ↦ P q ∧ (q.1.1 = 0 ∨ q.1.2 = 0 ∨ q.2.1 = 0 ∨ q.2.2 = 0)) ⊆
        (S.filter (fun q ↦ P q ∧ q.1.1 = 0)) ∪ (S.filter (fun q ↦ P q ∧ q.2.2 = 0)) ∪
        (S.filter (fun q ↦ P q ∧ q.1.2 = 0)) ∪ (S.filter (fun q ↦ P q ∧ q.2.1 = 0)) := by
    intro q hq; simp only [Finset.mem_filter, Finset.mem_union] at hq ⊢
    rcases hq with ⟨hqS, hqP, h0 | h0 | h0 | h0⟩ <;> tauto
  have hb1 : (S.filter (fun q ↦ P q ∧ q.1.1 = 0)).card ≤
      (2 * N + 1) * restrictedDivisorCount N (h : ℤ) := by
    rw [← restrictedDivisorCount_neg, restrictedDivisorCount_def, ← hI_card, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun q ↦ (q.2.2, (q.1.2, q.2.1))) ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, S, P, Finset.mem_product] at hq ⊢
      refine ⟨hq.1.2.2, ⟨hq.1.1.2, hq.1.2.1⟩, ?_⟩; rw [hq.2.2] at hq; linarith [hq.2.1]
    · intro q₁ hq₁ q₂ hq₂ heq; simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
      rcases Prod.mk.inj heq with ⟨hd, hbc⟩; rcases Prod.mk.inj hbc with ⟨hb, hc⟩
      exact Prod.ext (Prod.ext (by linarith [hq₁.2.2, hq₂.2.2]) hb) (Prod.ext hc hd)
  have hb2 : (S.filter (fun q ↦ P q ∧ q.2.2 = 0)).card ≤
      (2 * N + 1) * restrictedDivisorCount N (h : ℤ) := by
    rw [← restrictedDivisorCount_neg, restrictedDivisorCount_def, ← hI_card, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun q ↦ (q.1.1, (q.1.2, q.2.1))) ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, S, P, Finset.mem_product] at hq ⊢
      refine ⟨hq.1.1.1, ⟨hq.1.1.2, hq.1.2.1⟩, ?_⟩; rw [hq.2.2] at hq; linarith [hq.2.1]
    · intro q₁ hq₁ q₂ hq₂ heq; simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
      rcases Prod.mk.inj heq with ⟨ha, hbc⟩; rcases Prod.mk.inj hbc with ⟨hb, hc⟩
      exact Prod.ext (Prod.ext ha hb) (Prod.ext hc (by linarith [hq₁.2.2, hq₂.2.2]))
  have hb3 : (S.filter (fun q ↦ P q ∧ q.1.2 = 0)).card ≤
      (2 * N + 1) * restrictedDivisorCount N (h : ℤ) := by
    rw [restrictedDivisorCount_def, ← hI_card, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun q ↦ (q.2.1, (q.1.1, q.2.2))) ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, S, P, Finset.mem_product] at hq ⊢
      refine ⟨hq.1.2.1, ⟨hq.1.1.1, hq.1.2.2⟩, ?_⟩; rw [hq.2.2] at hq; linarith [hq.2.1]
    · intro q₁ hq₁ q₂ hq₂ heq; simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
      rcases Prod.mk.inj heq with ⟨hc, had⟩; rcases Prod.mk.inj had with ⟨ha, hd⟩
      exact Prod.ext (Prod.ext ha (by linarith [hq₁.2.2, hq₂.2.2])) (Prod.ext hc hd)
  have hb4 : (S.filter (fun q ↦ P q ∧ q.2.1 = 0)).card ≤
      (2 * N + 1) * restrictedDivisorCount N (h : ℤ) := by
    rw [restrictedDivisorCount_def, ← hI_card, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun q ↦ (q.1.2, (q.1.1, q.2.2))) ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, S, P, Finset.mem_product] at hq ⊢
      refine ⟨hq.1.1.2, ⟨hq.1.1.1, hq.1.2.2⟩, ?_⟩; rw [hq.2.2] at hq; linarith [hq.2.1]
    · intro q₁ hq₁ q₂ hq₂ heq; simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
      rcases Prod.mk.inj heq with ⟨hb, had⟩; rcases Prod.mk.inj had with ⟨ha, hd⟩
      exact Prod.ext (Prod.ext ha hb) (Prod.ext (by linarith [hq₁.2.2, hq₂.2.2]) hd)
  have hunion := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le
    ((S.filter (fun q ↦ P q ∧ q.1.1 = 0)) ∪ (S.filter (fun q ↦ P q ∧ q.2.2 = 0)) ∪
      (S.filter (fun q ↦ P q ∧ q.1.2 = 0))) (S.filter (fun q ↦ P q ∧ q.2.1 = 0))
  have hu2 := Finset.card_union_le
    ((S.filter (fun q ↦ P q ∧ q.1.1 = 0)) ∪ (S.filter (fun q ↦ P q ∧ q.2.2 = 0)))
    (S.filter (fun q ↦ P q ∧ q.1.2 = 0))
  have hu3 := Finset.card_union_le
    (S.filter (fun q ↦ P q ∧ q.1.1 = 0)) (S.filter (fun q ↦ P q ∧ q.2.2 = 0))
  have hdiv := restrictedDivisorCount_le_two_mul_divisors (N := N) hh
  dsimp only [detQuadrupleZeroCount]
  nlinarith

/-- Sign-symmetry bijection identifying non-zero quadruples with $4$ times quadruples having
$a \ge 1$ and $b \ge 1$. -/
private lemma detQuadrupleNonzeroCount_eq_four_mul (N : ℕ) (h : ℤ) :
    detQuadrupleNonzeroCount N h = 4 * detQuadruplePosCount N h := by
  dsimp only [detQuadrupleNonzeroCount, detQuadruplePosCount]
  have hfour : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
  rw [← hfour, ← Finset.card_product]
  refine Finset.card_bij
    (fun q _ ↦
      let s₁ : ℤ := if 0 < q.1.1 then 1 else -1
      let s₂ : ℤ := if 0 < q.1.2 then 1 else -1
      ((decide (0 < q.1.1), decide (0 < q.1.2)),
        ((s₁ * q.1.1, s₂ * q.1.2), (s₂ * q.2.1, s₁ * q.2.2)))) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      true_and, not_or] at hq ⊢
    rcases hq with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hdet, ha0, hb0, hc0, hd0⟩
    by_cases hap : 0 < q.1.1 <;> by_cases hbp : 0 < q.1.2 <;>
      simp only [hap, hbp, ↓reduceIte] <;>
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
          ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩,
        ?_, by omega, by omega, by omega, by omega⟩ <;>
      linarith
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_filter, not_or] at hq₁ hq₂
    rcases Prod.mk.inj heq with ⟨hsgn, hquad⟩
    rcases Prod.mk.inj hsgn with ⟨hs1, hs2⟩
    rcases Prod.mk.inj hquad with ⟨hab, hcd⟩
    rcases Prod.mk.inj hab with ⟨ha, hb⟩
    rcases Prod.mk.inj hcd with ⟨hc, hd⟩
    by_cases hap : 0 < q₁.1.1
    · have hap2 : 0 < q₂.1.1 := of_decide_eq_true (hs1.symm.trans (decide_eq_true hap))
      by_cases hbp : 0 < q₁.1.2
      · have hbp2 : 0 < q₂.1.2 := of_decide_eq_true (hs2.symm.trans (decide_eq_true hbp))
        simp only [hap, hap2, hbp, hbp2, ↓reduceIte, one_mul] at ha hb hc hd
        exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)
      · have hbp2 : ¬ 0 < q₂.1.2 := of_decide_eq_false (hs2.symm.trans (decide_eq_false hbp))
        simp only [hap, hap2, hbp, hbp2, ↓reduceIte, one_mul] at ha hb hc hd
        exact Prod.ext (Prod.ext ha (by omega)) (Prod.ext (by omega) hd)
    · have hap2 : ¬ 0 < q₂.1.1 := of_decide_eq_false (hs1.symm.trans (decide_eq_false hap))
      by_cases hbp : 0 < q₁.1.2
      · have hbp2 : 0 < q₂.1.2 := of_decide_eq_true (hs2.symm.trans (decide_eq_true hbp))
        simp only [hap, hap2, hbp, hbp2, ↓reduceIte, one_mul] at ha hb hc hd
        exact Prod.ext (Prod.ext (by omega) hb) (Prod.ext hc (by omega))
      · have hbp2 : ¬ 0 < q₂.1.2 := of_decide_eq_false (hs2.symm.trans (decide_eq_false hbp))
        simp only [hap, hap2, hbp, hbp2, ↓reduceIte] at ha hb hc hd
        exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))
  · rintro ⟨⟨p₁, p₂⟩, ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩ hz
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_Icc] at hz
    rcases hz with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hdet, ha1, hb1, hc0, hd0⟩
    let s₁ : ℤ := if p₁ then 1 else -1
    let s₂ : ℤ := if p₂ then 1 else -1
    refine ⟨((s₁ * a, s₂ * b), (s₂ * c, s₁ * d)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_or]
      dsimp only [s₁, s₂]
      cases p₁ <;> cases p₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
            ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩,
          ?_, by omega, by omega, by omega, by omega⟩ <;>
        linarith
    · dsimp only [s₁, s₂]
      cases p₁ <;> cases p₂
      · have h1 : ¬ 0 < -a := by omega
        have h2 : ¬ 0 < -b := by omega
        simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_neg]
      · have h1 : ¬ 0 < -a := by omega
        have h2 : 0 < b := by omega
        simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          one_mul, neg_one_mul, neg_neg]
      · have h1 : 0 < a := by omega
        have h2 : ¬ 0 < -b := by omega
        simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          one_mul, neg_one_mul, neg_neg]
      · have h1 : 0 < a := by omega
        have h2 : 0 < b := by omega
        simp only [h1, h2, decide_true, ↓reduceIte, one_mul]

/-- Decomposition of `gcdCoprimeLineSum` into off-diagonal ($v < u$ and $u < v$) and diagonal
($u = v = 1$) contributions. -/
private lemma gcdCoprimeLineSum_split (h N : ℕ) :
    gcdCoprimeLineSum h N = 2 * offDiagLineSum h N + diagLineSum h N := by
  dsimp only [gcdCoprimeLineSum, offDiagLineSum, diagLineSum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  set M := N / d
  set n : ℤ := ((h / d : ℕ) : ℤ)
  have hinner :
      ∀ u ∈ Finset.Icc 1 M,
        (∑ v ∈ (Finset.Icc 1 M).filter (fun v ↦ u.Coprime v), restrictedLineCount N u v n) =
          (∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v), restrictedLineCount N u v n) +
          (∑ v ∈ (Finset.Ioc u M).filter (fun v ↦ u.Coprime v), restrictedLineCount N u v n) +
          (if u = 1 then restrictedLineCount N 1 1 n else 0) := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have hunion :
        (Finset.Icc 1 M).filter (fun v ↦ u.Coprime v) =
          ((Finset.Ico 1 u).filter (fun v ↦ u.Coprime v)) ∪
          ((Finset.Ioc u M).filter (fun v ↦ u.Coprime v)) ∪
          (if u = 1 then {1} else ∅) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
        Finset.mem_Ioc]
      split_ifs with hu1
      · subst hu1; simp only [Finset.mem_singleton, Nat.coprime_one_left_eq_true, and_true]; omega
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨⟨hv1, hvM⟩, hcop⟩
          by_cases hvu : v < u
          · exact Or.inl ⟨⟨hv1, hvu⟩, hcop⟩
          · by_cases huv : v = u
            · subst huv; rw [Nat.coprime_self] at hcop; exact absurd hcop hu1
            · exact Or.inr ⟨⟨by omega, hvM⟩, hcop⟩
        · rintro (⟨⟨hv1, hvu⟩, hcop⟩ | ⟨⟨huv, hvM⟩, hcop⟩)
          · exact ⟨⟨hv1, by omega⟩, hcop⟩
          · exact ⟨⟨by omega, hvM⟩, hcop⟩
    have hdisj1 :
        Disjoint ((Finset.Ico 1 u).filter (fun v ↦ u.Coprime v))
          ((Finset.Ioc u M).filter (fun v ↦ u.Coprime v)) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hv1 hv2; omega
    have hdisj2 :
        Disjoint
          (((Finset.Ico 1 u).filter (fun v ↦ u.Coprime v)) ∪
            ((Finset.Ioc u M).filter (fun v ↦ u.Coprime v)))
          (if u = 1 then {1} else ∅) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      split_ifs at hv2 with hu1
      · subst hu1; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc,
          Finset.mem_singleton] at hv1 hv2; omega
      · exact Finset.notMem_empty v hv2
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    congr 1; split_ifs with hu1 <;> simp [hu1]
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_add_distrib]
  have hswap :
      (∑ u ∈ Finset.Icc 1 M,
        ∑ v ∈ (Finset.Ioc u M).filter (fun v ↦ u.Coprime v), restrictedLineCount N u v n) =
      (∑ u ∈ Finset.Icc 1 M,
        ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v), restrictedLineCount N u v n) := by
    let A := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p ↦ p.1 < p.2 ∧ p.1.Coprime p.2)
    let B := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p ↦ p.2 < p.1 ∧ p.1.Coprime p.2)
    have hA :
        (∑ u ∈ Finset.Icc 1 M,
          ∑ v ∈ (Finset.Ioc u M).filter (fun v ↦ u.Coprime v), restrictedLineCount N u v n) =
        ∑ p ∈ A, restrictedLineCount N p.1 p.2 n := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [Finset.mem_Icc] at hu
      rw [Finset.sum_filter]
      have hsub : Finset.Ioc u M ⊆ Finset.Icc 1 M := fun v hv ↦ by
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hv ⊢; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have h1 : u < v := (Finset.mem_Ioc.mp hv).1
        simp only [h1, true_and]
      · intro v hv hvIoc
        have hnot : ¬ u < v := fun hlt ↦ hvIoc (Finset.mem_Ioc.mpr ⟨hlt, (Finset.mem_Icc.mp hv).2⟩)
        simp only [hnot, false_and, ↓reduceIte]
    have hB :
        (∑ u ∈ Finset.Icc 1 M,
          ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v), restrictedLineCount N u v n) =
        ∑ p ∈ B, restrictedLineCount N p.1 p.2 n := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [Finset.mem_Icc] at hu
      rw [Finset.sum_filter]
      have hsub : Finset.Ico 1 u ⊆ Finset.Icc 1 M := fun v hv ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hv ⊢; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have h1 : v < u := (Finset.mem_Ico.mp hv).2
        simp only [h1, true_and]
      · intro v hv hvIco
        have hnot : ¬ v < u := fun hlt ↦ hvIco (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hv).1, hlt⟩)
        simp only [hnot, false_and, ↓reduceIte]
    rw [hA, hB]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
    · intro p₁ _ p₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext h2 h1
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩, rfl⟩
    · intro p _
      exact restrictedLineCount_swap n
  linarith

/-- Comparison between positive-first-row quadruples and the GCD-reduced line-count sum. -/
private lemma detQuadruplePosCount_vs_gcdCoprimeLineSum {h N : ℕ} (hh : 1 ≤ h) :
    detQuadruplePosCount N (h : ℤ) ≤ gcdCoprimeLineSum h N ∧
      gcdCoprimeLineSum h N ≤ detQuadruplePosCount N (h : ℤ) + 2 * h.divisors.card ^ 2 * N := by
  let I := Finset.Icc (-N : ℤ) N
  let Q := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
    (fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = (h : ℤ) ∧
      1 ≤ q.1.1 ∧ 1 ≤ q.1.2 ∧ q.2.1 ≠ 0 ∧ q.2.2 ≠ 0)
  let T := (h.divisors.filter (fun d ↦ d ≤ N)).sigma fun d ↦
    (Finset.Icc 1 (N / d)).sigma fun u ↦
      ((Finset.Icc 1 (N / d)).filter (fun v ↦ u.Coprime v)).sigma fun v ↦
        (I ×ˢ I).filter (fun p ↦ (u : ℤ) * p.1 - (v : ℤ) * p.2 = ((h / d : ℕ) : ℤ))
  have hQ_card : Q.card = detQuadruplePosCount N (h : ℤ) := rfl
  have hT_card : T.card = gcdCoprimeLineSum h N := by
    simp only [T, gcdCoprimeLineSum, restrictedLineCount_def, Finset.card_sigma]
    rfl
  rw [← hQ_card, ← hT_card]
  have hP_le_T : Q.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun q ↦
        let g := Nat.gcd q.1.1.natAbs q.1.2.natAbs
        ⟨g, ⟨q.1.1.natAbs / g, ⟨q.1.2.natAbs / g, (q.2.2, q.2.1)⟩⟩⟩) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Q, Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hq
      rcases hq with ⟨⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, ⟨hc, hd⟩⟩, hdet, ha_pos, hb_pos, _, _⟩
      set a0 := q.1.1.natAbs; set b0 := q.1.2.natAbs; set g := Nat.gcd a0 b0
      have ha0 : (a0 : ℤ) = q.1.1 := Int.natAbs_of_nonneg (by omega)
      have hb0 : (b0 : ℤ) = q.1.2 := Int.natAbs_of_nonneg (by omega)
      have ha0_pos : 1 ≤ a0 := by omega
      have hb0_pos : 1 ≤ b0 := by omega
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left b0 ha0_pos
      have hg_dvd_a : g ∣ a0 := Nat.gcd_dvd_left a0 b0
      have hg_dvd_b : g ∣ b0 := Nat.gcd_dvd_right a0 b0
      have hg_le_N : g ≤ N := le_trans (Nat.le_of_dvd ha0_pos hg_dvd_a) (by omega)
      have hg_dvd_h : g ∣ h := by
        have h1 : (g : ℤ) ∣ (a0 : ℤ) * q.2.2 - (b0 : ℤ) * q.2.1 :=
          dvd_sub (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hg_dvd_a) _)
            (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hg_dvd_b) _)
        rw [ha0, hb0, hdet] at h1; exact Int.ofNat_dvd.mp h1
      have hline : ((a0 / g : ℕ) : ℤ) * q.2.2 - ((b0 / g : ℕ) : ℤ) * q.2.1 = ((h / g : ℕ) : ℤ) := by
        refine mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) ?_
        have hga : (g : ℤ) * ((a0 / g : ℕ) : ℤ) = q.1.1 := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hg_dvd_a, ha0]
        have hgb : (g : ℤ) * ((b0 / g : ℕ) : ℤ) = q.1.2 := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hg_dvd_b, hb0]
        have hgh : (g : ℤ) * ((h / g : ℕ) : ℤ) = (h : ℤ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hg_dvd_h]
        calc (g : ℤ) * (((a0 / g : ℕ) : ℤ) * q.2.2 - ((b0 / g : ℕ) : ℤ) * q.2.1)
            = ((g : ℤ) * ((a0 / g : ℕ) : ℤ)) * q.2.2 -
                ((g : ℤ) * ((b0 / g : ℕ) : ℤ)) * q.2.1 := by ring
          _ = (g : ℤ) * ((h / g : ℕ) : ℤ) := by rw [hga, hgb, hdet, hgh]
      simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_Icc, Finset.mem_product, I]
      exact ⟨⟨⟨hg_dvd_h, by omega⟩, hg_le_N⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd ha0_pos hg_dvd_a) hg_pos, Nat.div_le_div_right (by omega)⟩,
        ⟨⟨Nat.div_pos (Nat.le_of_dvd hb0_pos hg_dvd_b) hg_pos, Nat.div_le_div_right (by omega)⟩,
          Nat.coprime_div_gcd_div_gcd hg_pos⟩, ⟨hd, hc⟩, hline⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe, Q, Finset.mem_filter] at hq₁ hq₂
      have hg : Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs = Nat.gcd q₂.1.1.natAbs q₂.1.2.natAbs :=
        congrArg Sigma.fst heq
      have hrest :
          (⟨q₁.1.1.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs,
            ⟨q₁.1.2.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs, (q₁.2.2, q₁.2.1)⟩⟩ :
            Σ u : ℕ, Σ _ : ℕ, ℤ × ℤ) =
          ⟨q₂.1.1.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs,
            ⟨q₂.1.2.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs, (q₂.2.2, q₂.2.1)⟩⟩ := by
        simpa [hg] using heq
      have hu : q₁.1.1.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs =
          q₂.1.1.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs := congrArg Sigma.fst hrest
      have hrest2 :
          (⟨q₁.1.2.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs, (q₁.2.2, q₁.2.1)⟩ :
            Σ _ : ℕ, ℤ × ℤ) =
          ⟨q₂.1.2.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs, (q₂.2.2, q₂.2.1)⟩ := by
        simpa [hu] using hrest
      have hv : q₁.1.2.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs =
          q₂.1.2.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs := congrArg Sigma.fst hrest2
      have hp : (q₁.2.2, q₁.2.1) = (q₂.2.2, q₂.2.1) := by simpa [hv] using hrest2
      have ha_abs : q₁.1.1.natAbs = q₂.1.1.natAbs := by
        calc q₁.1.1.natAbs = Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs *
              (q₁.1.1.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
          _ = Nat.gcd q₂.1.1.natAbs q₂.1.2.natAbs *
              (q₂.1.1.natAbs / Nat.gcd q₂.1.1.natAbs q₂.1.2.natAbs) := by rw [← hg, ← hu]
          _ = q₂.1.1.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hb_abs : q₁.1.2.natAbs = q₂.1.2.natAbs := by
        calc q₁.1.2.natAbs = Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs *
              (q₁.1.2.natAbs / Nat.gcd q₁.1.1.natAbs q₁.1.2.natAbs) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
          _ = Nat.gcd q₂.1.1.natAbs q₂.1.2.natAbs *
              (q₂.1.2.natAbs / Nat.gcd q₂.1.1.natAbs q₂.1.2.natAbs) := by rw [← hg, ← hv]
          _ = q₂.1.2.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      rcases Prod.mk.inj hp with ⟨hd, hc⟩
      exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext hc hd)
  refine ⟨hP_le_T, ?_⟩
  have hpart := card_filter_add_card_filter_not T (fun t ↦ t.2.2.2.1 ≠ 0 ∧ t.2.2.2.2 ≠ 0)
  have hT_nz :
      (T.filter (fun t ↦ t.2.2.2.1 ≠ 0 ∧ t.2.2.2.2 ≠ 0)).card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn
      (fun t ↦ (((t.1 : ℤ) * (t.2.1 : ℤ), (t.1 : ℤ) * (t.2.2.1 : ℤ)),
        (t.2.2.2.2, t.2.2.2.1))) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_sigma, Nat.mem_divisors,
        Finset.mem_Icc, Finset.mem_product, I] at ht
      rcases ht with ⟨⟨⟨⟨hd_dvd, hd_ne⟩, _⟩, ⟨hu1, huN⟩, ⟨⟨hv1, hvN⟩, _⟩, ⟨hx, hy⟩, hline⟩,
        hx0, hy0⟩
      have hd_pos : 1 ≤ t.1 := Nat.pos_of_dvd_of_pos hd_dvd hh
      have ha_le : (t.1 : ℤ) * (t.2.1 : ℤ) ≤ (N : ℤ) := by
        exact_mod_cast le_trans (Nat.mul_le_mul_left t.1 huN) (Nat.mul_div_le N t.1)
      have hb_le : (t.1 : ℤ) * (t.2.2.1 : ℤ) ≤ (N : ℤ) := by
        exact_mod_cast le_trans (Nat.mul_le_mul_left t.1 hvN) (Nat.mul_div_le N t.1)
      have ha1 : (1 : ℤ) ≤ (t.1 : ℤ) * (t.2.1 : ℤ) := by exact_mod_cast Nat.mul_pos hd_pos hu1
      have hb1 : (1 : ℤ) ≤ (t.1 : ℤ) * (t.2.2.1 : ℤ) := by exact_mod_cast Nat.mul_pos hd_pos hv1
      have hdet :
          ((t.1 : ℤ) * (t.2.1 : ℤ)) * t.2.2.2.1 - ((t.1 : ℤ) * (t.2.2.1 : ℤ)) * t.2.2.2.2 =
            (h : ℤ) := by
        have hdh : (t.1 : ℤ) * ((h / t.1 : ℕ) : ℤ) = (h : ℤ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd]
        calc ((t.1 : ℤ) * (t.2.1 : ℤ)) * t.2.2.2.1 - ((t.1 : ℤ) * (t.2.2.1 : ℤ)) * t.2.2.2.2
            = (t.1 : ℤ) * ((t.2.1 : ℤ) * t.2.2.2.1 - (t.2.2.1 : ℤ) * t.2.2.2.2) := by ring
          _ = (h : ℤ) := by rw [hline, hdh]
      simp only [Finset.mem_coe, Q, Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc]
      exact ⟨⟨⟨⟨by omega, ha_le⟩, ⟨by omega, hb_le⟩⟩, ⟨hy, hx⟩⟩, hdet, ha1, hb1, hy0, hx0⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_sigma, Finset.mem_Icc] at ht₁ ht₂
      rcases Prod.mk.inj heq with ⟨hab, hyx⟩
      rcases Prod.mk.inj hab with ⟨ha, hb⟩; rcases Prod.mk.inj hyx with ⟨hx, hy⟩
      have ha_nat : t₁.1 * t₁.2.1 = t₂.1 * t₂.2.1 := by exact_mod_cast ha
      have hb_nat : t₁.1 * t₁.2.2.1 = t₂.1 * t₂.2.2.1 := by exact_mod_cast hb
      have hg : t₁.1 = t₂.1 := by
        calc t₁.1 = t₁.1 * Nat.gcd t₁.2.1 t₁.2.2.1 := by rw [ht₁.1.2.2.1.2, mul_one]
          _ = Nat.gcd (t₁.1 * t₁.2.1) (t₁.1 * t₁.2.2.1) := (Nat.gcd_mul_left _ _ _).symm
          _ = Nat.gcd (t₂.1 * t₂.2.1) (t₂.1 * t₂.2.2.1) := by rw [ha_nat, hb_nat]
          _ = t₂.1 * Nat.gcd t₂.2.1 t₂.2.2.1 := Nat.gcd_mul_left _ _ _
          _ = t₂.1 := by rw [ht₂.1.2.2.1.2, mul_one]
      have hd_pos : 0 < t₁.1 := Nat.pos_of_mem_divisors ht₁.1.1.1
      have hu : t₁.2.1 = t₂.2.1 := Nat.eq_of_mul_eq_mul_left hd_pos (by rw [ha_nat, hg])
      have hv : t₁.2.2.1 = t₂.2.2.1 := Nat.eq_of_mul_eq_mul_left hd_pos (by rw [hb_nat, hg])
      rcases t₁ with ⟨d₁, u₁, v₁, x₁, y₁⟩; rcases t₂ with ⟨d₂, u₂, v₂, x₂, y₂⟩
      dsimp only at hg hu hv hx hy; subst hg hu hv hx hy; rfl
  have hT_z :
      (T.filter (fun t ↦ ¬ (t.2.2.2.1 ≠ 0 ∧ t.2.2.2.2 ≠ 0))).card ≤
        2 * h.divisors.card ^ 2 * N := by
    have hsub :
        T.filter (fun t ↦ ¬ (t.2.2.2.1 ≠ 0 ∧ t.2.2.2.2 ≠ 0)) ⊆
          (T.filter (fun t ↦ t.2.2.2.1 = 0)) ∪ (T.filter (fun t ↦ t.2.2.2.2 = 0)) := by
      intro t ht; simp only [Finset.mem_filter, Finset.mem_union] at ht ⊢
      by_cases hx : t.2.2.2.1 = 0; · exact Or.inl ⟨ht.1, hx⟩
      · exact Or.inr ⟨ht.1, by tauto⟩
    have hx0_le :
        (T.filter (fun t ↦ t.2.2.2.1 = 0)).card ≤
          ((h.divisors ×ˢ h.divisors) ×ˢ Finset.Icc 1 N).card := by
      refine Finset.card_le_card_of_injOn (fun t ↦ ((t.1, t.2.2.1), t.2.1)) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_sigma, Nat.mem_divisors,
          Finset.mem_Icc] at ht
        rcases ht with ⟨⟨⟨⟨hd_dvd, hd_ne⟩, _⟩, ⟨hu1, huN⟩, ⟨⟨hv1, _⟩, _⟩, _, hline⟩, hx0⟩
        rw [hx0, mul_zero, zero_sub] at hline
        have hv_dvd : t.2.2.1 ∣ h :=
          dvd_trans (Int.ofNat_dvd.mp ⟨-t.2.2.2.2, by linarith⟩) (Nat.div_dvd_of_dvd hd_dvd)
        simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Finset.mem_Icc]
        exact ⟨⟨⟨hd_dvd, hd_ne⟩, ⟨hv_dvd, by omega⟩⟩, ⟨hu1, le_trans huN (Nat.div_le_self N t.1)⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_sigma,
          Finset.mem_Icc] at ht₁ ht₂
        rcases Prod.mk.inj heq with ⟨hdv, hu⟩; rcases Prod.mk.inj hdv with ⟨hd, hv⟩
        have hx1 := ht₁.2; have hx2 := ht₂.2
        have hl1 := ht₁.1.2.2.2.2; have hl2 := ht₂.1.2.2.2.2
        rw [hx1, mul_zero, zero_sub] at hl1; rw [hx2, mul_zero, zero_sub] at hl2
        have hv1_pos : 1 ≤ t₁.2.2.1 := ht₁.1.2.2.1.1.1
        have hv_ne : (t₁.2.2.1 : ℤ) ≠ 0 := by omega
        have hl1' : (t₁.2.2.1 : ℤ) * t₁.2.2.2.2 = -((h / t₁.1 : ℕ) : ℤ) := by linarith
        have hl2' : (t₁.2.2.1 : ℤ) * t₂.2.2.2.2 = -((h / t₁.1 : ℕ) : ℤ) := by
          rw [← hd, ← hv] at hl2; linarith
        have hy : t₁.2.2.2.2 = t₂.2.2.2.2 := mul_left_cancel₀ hv_ne (hl1'.trans hl2'.symm)
        rcases t₁ with ⟨d₁, u₁, v₁, x₁, y₁⟩; rcases t₂ with ⟨d₂, u₂, v₂, x₂, y₂⟩
        dsimp only at hd hu hv hx1 hx2 hy; subst hd hu hv hy
        have hx : x₁ = x₂ := hx1.trans hx2.symm; subst hx; rfl
    have hy0_le :
        (T.filter (fun t ↦ t.2.2.2.2 = 0)).card ≤
          ((h.divisors ×ˢ h.divisors) ×ˢ Finset.Icc 1 N).card := by
      refine Finset.card_le_card_of_injOn (fun t ↦ ((t.1, t.2.1), t.2.2.1)) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_sigma, Nat.mem_divisors,
          Finset.mem_Icc] at ht
        rcases ht with ⟨⟨⟨⟨hd_dvd, hd_ne⟩, _⟩, ⟨hu1, _⟩, ⟨⟨hv1, hvN⟩, _⟩, _, hline⟩, hy0⟩
        rw [hy0, mul_zero, sub_zero] at hline
        have hu_dvd : t.2.1 ∣ h :=
          dvd_trans (Int.ofNat_dvd.mp ⟨t.2.2.2.1, by linarith⟩) (Nat.div_dvd_of_dvd hd_dvd)
        simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Finset.mem_Icc]
        exact ⟨⟨⟨hd_dvd, hd_ne⟩, ⟨hu_dvd, by omega⟩⟩, ⟨hv1, le_trans hvN (Nat.div_le_self N t.1)⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_sigma,
          Finset.mem_Icc] at ht₁ ht₂
        rcases Prod.mk.inj heq with ⟨hdu, hv⟩; rcases Prod.mk.inj hdu with ⟨hd, hu⟩
        have hy1 := ht₁.2; have hy2 := ht₂.2
        have hl1 := ht₁.1.2.2.2.2; have hl2 := ht₂.1.2.2.2.2
        rw [hy1, mul_zero, sub_zero] at hl1; rw [hy2, mul_zero, sub_zero] at hl2
        have hu1_pos : 1 ≤ t₁.2.1 := ht₁.1.2.1.1
        have hu_ne : (t₁.2.1 : ℤ) ≠ 0 := by omega
        have hmul : (t₁.2.1 : ℤ) * t₁.2.2.2.1 = (t₁.2.1 : ℤ) * t₂.2.2.2.1 := by
          calc (t₁.2.1 : ℤ) * t₁.2.2.2.1 = ((h / t₁.1 : ℕ) : ℤ) := hl1
            _ = ((h / t₂.1 : ℕ) : ℤ) := by rw [hd]
            _ = (t₂.2.1 : ℤ) * t₂.2.2.2.1 := hl2.symm
            _ = (t₁.2.1 : ℤ) * t₂.2.2.2.1 := by rw [hu]
        have hx : t₁.2.2.2.1 = t₂.2.2.2.1 := mul_left_cancel₀ hu_ne hmul
        rcases t₁ with ⟨d₁, u₁, v₁, x₁, y₁⟩; rcases t₂ with ⟨d₂, u₂, v₂, x₂, y₂⟩
        dsimp only at hd hu hv hy1 hy2 hx; subst hd hu hv hx
        have hy : y₁ = y₂ := hy1.trans hy2.symm; subst hy; rfl
    have hprod_card :
        ((h.divisors ×ˢ h.divisors) ×ˢ Finset.Icc 1 N).card = h.divisors.card ^ 2 * N := by
      simp [sq]
    have hunion := Finset.card_le_card hsub
    have hunion2 := Finset.card_union_le
      (T.filter (fun t ↦ t.2.2.2.1 = 0)) (T.filter (fun t ↦ t.2.2.2.2 = 0))
    linarith
  linarith

/-- Bound on the diagonal contribution `diagLineSum h N`. -/
private lemma diagLineSum_le (h N : ℕ) :
    diagLineSum h N ≤ h.divisors.card * (2 * N + 1) := by
  dsimp only [diagLineSum]
  calc (∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          (if u = 1 then restrictedLineCount N 1 1 ((h / d : ℕ) : ℤ) else 0))
      ≤ ∑ _d ∈ h.divisors.filter (fun d ↦ d ≤ N), (2 * N + 1) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        have h1_le : restrictedLineCount N 1 1 ((h / d : ℕ) : ℤ) ≤ 2 * N + 1 := by
          rw [restrictedLineCount_def]
          have hinj :
              ((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N).filter
                (fun p ↦ (1 : ℤ) * p.1 - (1 : ℤ) * p.2 = ((h / d : ℕ) : ℤ))).card ≤
                (Finset.Icc (-N : ℤ) N).card := by
            refine Finset.card_le_card_of_injOn Prod.fst
              (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) ?_
            intro p₁ hp₁ p₂ hp₂ hf
            simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext hf (by linarith [hp₁.2, hp₂.2])
          have hI : (Finset.Icc (-N : ℤ) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
          exact hinj.trans hI.le
        rw [Finset.sum_ite_eq' _ 1]
        split_ifs
        · exact h1_le
        · exact Nat.zero_le _
    _ ≤ h.divisors.card * (2 * N + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

/-- Reduction \eqref{eqn3.1} of $T(h, N)$ to coprime pairs $1 \le v < u \le N/d$ up to
$O_\varepsilon(N^{1 + \varepsilon})$. -/
theorem exists_abs_matrixDetCount_sub_reduced_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 →
      |(matrixDetCount (h : ℤ) N : ℝ) -
        8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
          ∑ u ∈ Finset.Icc 1 (N / d),
            ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
              (restrictedLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)| ≤
        C * (N : ℝ) ^ (1 + ε) := by
  rcases exists_pos_divisors_card_le hε with ⟨C₁, hC₁, hdiv1⟩
  rcases exists_pos_divisors_card_le (half_pos hε) with ⟨C₂, hC₂, hdiv2⟩
  refine ⟨36 * C₁ + 8 * C₂ ^ 2, by positivity, fun h N hh hhN ↦ ?_⟩
  have hN : 1 ≤ N := by
    by_contra hN0; push Not at hN0; have : N = 0 := by omega
    subst this; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmat :
      matrixDetCount (h : ℤ) N =
        detQuadrupleZeroCount N h + detQuadrupleNonzeroCount N (h : ℤ) := by
    rw [matrixDetCount_eq_card_quadruple]
    have hpart := card_filter_add_card_filter_not
      (((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N) ×ˢ
        (Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N)).filter
          (fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = (h : ℤ)))
      (fun q ↦ q.1.1 = 0 ∨ q.1.2 = 0 ∨ q.2.1 = 0 ∨ q.2.2 = 0)
    simp only [Finset.filter_filter] at hpart
    exact hpart.symm
  have hzero_le := detQuadrupleZeroCount_le (N := N) hh
  have hnonzero_eq := detQuadrupleNonzeroCount_eq_four_mul N (h : ℤ)
  rcases detQuadruplePosCount_vs_gcdCoprimeLineSum (N := N) hh with ⟨hP_le_G, hG_le_P⟩
  have hsplit := gcdCoprimeLineSum_split h N
  have hdiag_le := diagLineSum_le h N
  have hcast_R :
      (8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
            (restrictedLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)) =
        ((8 * offDiagLineSum h N : ℕ) : ℝ) := by
    simp only [offDiagLineSum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  rw [hcast_R]
  have hdiff_nat :
      matrixDetCount (h : ℤ) N ≤
          8 * offDiagLineSum h N + 12 * (2 * N + 1) * h.divisors.card ∧
        8 * offDiagLineSum h N ≤
          matrixDetCount (h : ℤ) N + 8 * h.divisors.card ^ 2 * N := by
    constructor <;> linarith
  have hdiff_real :
      |(matrixDetCount (h : ℤ) N : ℝ) - ((8 * offDiagLineSum h N : ℕ) : ℝ)| ≤
        12 * (2 * (N : ℝ) + 1) * (h.divisors.card : ℝ) +
          8 * (h.divisors.card : ℝ) ^ 2 * (N : ℝ) := by
    have h1 : (matrixDetCount (h : ℤ) N : ℝ) ≤
        ((8 * offDiagLineSum h N : ℕ) : ℝ) +
          12 * (2 * (N : ℝ) + 1) * (h.divisors.card : ℝ) := by exact_mod_cast hdiff_nat.1
    have h2 : ((8 * offDiagLineSum h N : ℕ) : ℝ) ≤
        (matrixDetCount (h : ℤ) N : ℝ) + 8 * (h.divisors.card : ℝ) ^ 2 * (N : ℝ) := by
      exact_mod_cast hdiff_nat.2
    rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) h.divisors.card]
  have hNrpow : (N : ℝ) ^ (1 + ε) = (N : ℝ) * (N : ℝ) ^ ε := by
    rw [Real.rpow_add hN_pos, Real.rpow_one]
  have hNrpow2 : ((N : ℝ) ^ (ε / 2)) ^ 2 * (N : ℝ) = (N : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul (le_of_lt hN_pos)]
    norm_num; rw [mul_comm, hNrpow]
  have ht1 :
      12 * (2 * (N : ℝ) + 1) * (h.divisors.card : ℝ) ≤ 36 * C₁ * (N : ℝ) ^ (1 + ε) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2N1 : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
    have hd := hdiv1 h N hh hhN
    calc 12 * (2 * (N : ℝ) + 1) * (h.divisors.card : ℝ)
        ≤ 12 * (3 * (N : ℝ)) * (C₁ * (N : ℝ) ^ ε) := by nlinarith
      _ = 36 * C₁ * ((N : ℝ) * (N : ℝ) ^ ε) := by ring
      _ = 36 * C₁ * (N : ℝ) ^ (1 + ε) := by rw [hNrpow]
  have ht2 :
      8 * (h.divisors.card : ℝ) ^ 2 * (N : ℝ) ≤ 8 * C₂ ^ 2 * (N : ℝ) ^ (1 + ε) := by
    have hd := hdiv2 h N hh hhN
    have hd_sq : (h.divisors.card : ℝ) ^ 2 ≤ (C₂ * (N : ℝ) ^ (ε / 2)) ^ 2 := by nlinarith
    calc 8 * (h.divisors.card : ℝ) ^ 2 * (N : ℝ)
        ≤ 8 * (C₂ * (N : ℝ) ^ (ε / 2)) ^ 2 * (N : ℝ) := by nlinarith
      _ = 8 * C₂ ^ 2 * (((N : ℝ) ^ (ε / 2)) ^ 2 * (N : ℝ)) := by ring
      _ = 8 * C₂ ^ 2 * (N : ℝ) ^ (1 + ε) := by rw [hNrpow2]
  linarith

end Papers.arxiv_2509_20259
