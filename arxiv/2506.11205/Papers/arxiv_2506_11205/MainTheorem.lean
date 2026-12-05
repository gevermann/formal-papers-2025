module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Interpolative Metrics Are
   Not New: A Study of Generalized Contractions in b-Suprametric Spaces", arXiv:2506.11205,
   https://arxiv.org/abs/2506.11205v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11205.Preliminaries

import Mathlib.Tactic

/-!
# Ćirić–Matkowski Fixed-Point Theorem in $b$-Suprametric Spaces (Theorem 3)

This module formalizes Theorem 3 and every intermediate step of its
proof from Hassan Khandani, *Interpolative Metrics Are Not New: A Study of Generalized Contractions
in $b$-Suprametric Spaces* (`arXiv:2506.11205v1`), Section 2 (`manuscript.tex` lines 308--471):

1. **Adjacent Picard step decay (`\eqref{asym}`)**: $\Delta(T^{n+1} x, T^n x) \le
   \theta^n(\Delta(Tx, x))$ and $\lim_{n \to \infty} \Delta(T^{n+1} x, T^n x) = 0$
   (`step_decay_le_iterate`, `tendsto_step_zero`).
2. **Fixed-lag Picard distance decay (`\eqref{indoc}`--`\eqref{induc}`)**: the recursive
   $b$-suprametric step bound (`bsupra_step_recursion`) and $\lim_{n \to \infty}
   \Delta(T^{n+m} x, T^n x) = 0$ for all $m \in \mathbb{N}$ (`tendsto_shift_zero`).
3. **Cauchy property of bounded Picard orbits (`\eqref{b0}`--`\eqref{b5}`)**: the five-term
   $b$-suprametric decomposition (`bsupra_five_term_decomposition`) and Cauchyness of
   $\{T^n x\}_{n=0}^\infty$ whenever $\mathcal{O}(x)$ is bounded
   (`picard_isCauchySeq_of_boundedOrbit`).
4. **Fixed-point identification and uniqueness**: identification of a Picard limit $z$ as a
   fixed point under either separate continuity of $\Delta$
   (`isFixedPt_of_convergesTo_separateContinuous`) or continuity of $T$
   (`isFixedPt_of_convergesTo_continuous`), and uniqueness of fixed points
   (`unique_fixedPt_of_ciric_matkowski`).
5. **Theorem 3**: unique fixed point and global Picard orbit
   convergence on a complete $b$-suprametric space (`theorem3_bsupra_gen_matko` and
   `theorem3_bsupra_gen_matko_seq`).

## Main declarations

- `Papers.arxiv_2506_11205.step_decay_le_iterate`,
  `Papers.arxiv_2506_11205.tendsto_step_zero`.
- `Papers.arxiv_2506_11205.bsupra_step_recursion`,
  `Papers.arxiv_2506_11205.tendsto_shift_zero`.
- `Papers.arxiv_2506_11205.bsupra_five_term_decomposition`,
  `Papers.arxiv_2506_11205.picard_isCauchySeq_of_boundedOrbit`.
- `Papers.arxiv_2506_11205.isFixedPt_of_convergesTo_separateContinuous`,
  `Papers.arxiv_2506_11205.isFixedPt_of_convergesTo_continuous`,
  `Papers.arxiv_2506_11205.unique_fixedPt_of_ciric_matkowski`.
- `Papers.arxiv_2506_11205.theorem3_bsupra_gen_matko`,
  `Papers.arxiv_2506_11205.theorem3_bsupra_gen_matko_seq`.

## Source correspondence

- `manuscript.tex` (`arXiv:2506.11205v1`), Section 2:
  - Theorem 3 (`\label{bsupra-gen-matko}`, lines 308--331): `theorem3_bsupra_gen_matko`,
    `theorem3_bsupra_gen_matko_seq`.
  - Proof step 1 (`\eqref{asym}`, lines 334--354): `step_decay_le_iterate`, `tendsto_step_zero`.
  - Proof step 2 (`\eqref{indoc}`--`\eqref{induc}`, lines 355--363): `bsupra_step_recursion`,
    `tendsto_shift_zero`.
  - Proof step 3 (`\eqref{b0}`--`\eqref{b5}`, lines 364--448): `bsupra_five_term_decomposition`,
    `picard_isCauchySeq_of_boundedOrbit`.
  - Proof step 4 (lines 448--464): `isFixedPt_of_convergesTo_separateContinuous`,
    `isFixedPt_of_convergesTo_continuous`.
  - Proof step 5 (lines 465--470): `unique_fixedPt_of_ciric_matkowski`.
-/

public section

namespace Papers.arxiv_2506_11205

open Filter BMetric PaperLib.BMetric
open scoped Topology

section ProofSteps

variable {X : Type*} {s c : ℝ} {Δ : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}

/-- **Theorem 3, Step 1**: Along a Ćirić–Matkowski contraction on a semimetric space,
$\Delta(T^{n+1} x, T^n x) \le \theta^n(\Delta(Tx, x))$ for every $n \in \mathbb{N}$. -/
theorem step_decay_le_iterate (hΔ : IsSemiMetric Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (x : X) (n : ℕ) :
    Δ ((T^[n + 1]) x) ((T^[n]) x) ≤ (θ^[n]) (Δ (T x) x) :=
  IsCiricMatkowskiContraction.step_le ⟨hθ, hcontr⟩ hΔ x n

/-- **Theorem 3, Equation `\eqref{asym}`**: Adjacent Picard distances converge to zero:
$\lim_{n \to \infty} \Delta(T^{n+1} x, T^n x) = 0$. -/
theorem tendsto_step_zero (hΔ : IsSemiMetric Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (x : X) :
    Tendsto (fun n : ℕ ↦ Δ ((T^[n + 1]) x) ((T^[n]) x)) atTop (nhds 0) :=
  IsCiricMatkowskiContraction.tendsto_succ_iterate ⟨hθ, hcontr⟩ hΔ x

/-- **Theorem 3, Equation `\eqref{indoc}`**: One-step $b$-suprametric recursion for
$\Delta(T^{n+p+1} x, T^n x)$. -/
theorem bsupra_step_recursion (hΔ : IsBSuprametric s c Δ) (T : X → X) (x : X) (n p : ℕ) :
    Δ ((T^[n + p + 1]) x) ((T^[n]) x) ≤
      s * (Δ ((T^[n + p + 1]) x) ((T^[n + p]) x) + Δ ((T^[n + p]) x) ((T^[n]) x)) +
        c * Δ ((T^[n + p + 1]) x) ((T^[n + p]) x) * Δ ((T^[n + p]) x) ((T^[n]) x) :=
  hΔ.triangle ((T^[n + p + 1]) x) ((T^[n]) x) ((T^[n + p]) x)

/-- **Theorem 3, Equation `\eqref{induc}`**: For every non-negative integer $m$,
$\lim_{n \to \infty} \Delta(T^{n+m} x, T^n x) = 0$. -/
theorem tendsto_shift_zero (hΔ : IsBSuprametric s c Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (x : X) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ Δ ((T^[n + m]) x) ((T^[n]) x)) atTop (nhds 0) :=
  IsCiricMatkowskiContraction.tendsto_shift_iterate ⟨hθ, hcontr⟩ hΔ x m

/-- **Theorem 3, Equation `\eqref{b1}`**: Five-term $b$-suprametric upper bound chaining
$T^{n} x$ to $T^{m} x$ through $T^{n+p} x$ and $T^{m+p} x$. -/
theorem bsupra_five_term_decomposition (hΔ : IsBSuprametric s c Δ) (T : X → X) (x : X)
    (n m p : ℕ) :
    Δ ((T^[n]) x) ((T^[m]) x) ≤
      s * Δ ((T^[n]) x) ((T^[n + p]) x) +
        s ^ 2 * Δ ((T^[m + p]) x) ((T^[m]) x) +
        s ^ 2 * Δ ((T^[n + p]) x) ((T^[m + p]) x) +
        s * c * Δ ((T^[n + p]) x) ((T^[m + p]) x) * Δ ((T^[m + p]) x) ((T^[m]) x) +
        c * Δ ((T^[n]) x) ((T^[n + p]) x) * Δ ((T^[n + p]) x) ((T^[m]) x) := by
  have hs : 0 ≤ s := hΔ.s_nonneg
  have h1 := hΔ.triangle ((T^[n]) x) ((T^[m]) x) ((T^[n + p]) x)
  have h2 := hΔ.triangle ((T^[n + p]) x) ((T^[m]) x) ((T^[m + p]) x)
  nlinarith

/-- **Theorem 3, Step 3 (`\eqref{b0}`--`\eqref{b5}`)**: If $x \in X$ has a bounded Picard
orbit, then $\{T^n x\}_{n=0}^\infty$ is a Cauchy sequence in $(X, \Delta)$. -/
theorem picard_isCauchySeq_of_boundedOrbit (hΔ : IsBSuprametric s c Δ)
    (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    {x : X} (horb : HasBoundedOrbit Δ T x) :
    IsCauchySeq Δ (fun n : ℕ ↦ (T^[n]) x) :=
  IsCiricMatkowskiContraction.isCauchySeq_iterate ⟨hθ, hcontr⟩ hΔ horb

/-- **Theorem 3, Step 4 (separate-continuity branch)**: If $T^n x \to z$ and $\Delta$ is
separately continuous, then $Tz = z$. -/
theorem isFixedPt_of_convergesTo_separateContinuous (hΔ : IsBSuprametric s c Δ)
    (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (hΔcont : IsSeqSeparatelyContinuous Δ)
    {x z : X} (hz : ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) z) :
    Function.IsFixedPt T z :=
  IsCiricMatkowskiContraction.isFixedPt_of_convergesTo_of_isSeqSeparatelyContinuous
    ⟨hθ, hcontr⟩ hΔ hΔcont hz

/-- **Theorem 3, Step 4 (mapping-continuity branch)**: If $T^n x \to z$ and $T$ is continuous
with respect to the topology $\tau_\Delta$ induced by $\Delta$, then $Tz = z$. -/
theorem isFixedPt_of_convergesTo_continuous (hΔ : IsBSuprametric s c Δ)
    (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (hTcont : @Continuous X X (inducedTopology Δ) (inducedTopology Δ) T)
    {x z : X} (hz : ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) z) :
    Function.IsFixedPt T z :=
  IsCiricMatkowskiContraction.isFixedPt_of_convergesTo_of_seqContinuous
    ⟨hθ, hcontr⟩ hΔ
    (fun y seq hseq ↦ (hΔ.continuous_inducedTopology_iff_seq.mp hTcont) seq y hseq) hz

/-- **Theorem 3, Step 5 (Uniqueness)**: A Ćirić–Matkowski contraction on a semimetric space
has at most one fixed point. -/
theorem unique_fixedPt_of_ciric_matkowski (hΔ : IsSemiMetric Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    {p q : X} (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) :
    p = q :=
  IsCiricMatkowskiContraction.eq_of_isFixedPt ⟨hθ, hcontr⟩ hΔ hp hq

end ProofSteps

/-! ### Main Theorem (Theorem 3) -/

section MainTheorem

variable {X : Type*} {s c : ℝ} {Δ : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}

/-- **Theorem 3**: Let $(X, \Delta)$ be a nonempty complete
$b$-suprametric space with parameters $s \ge 1$, $c \ge 0$, and let $\theta \in \Theta_1$.
Suppose $T : X \to X$ satisfies:
1. (Contraction Condition) $\Delta(Tx, Ty) \le \theta(\max\{\Delta(x, y), \Delta(x, Tx),
   \Delta(y, Ty)\})$ for all $x, y \in X$;
2. (Continuity) either $T$ is continuous with respect to $\tau_\Delta$ or $\Delta$ is
   separately continuous;
3. ($T$ has bounded orbits) every $x \in X$ has a bounded Picard orbit $\mathcal{O}(x)$.

Then $T$ has a unique fixed point $\xi \in X$, and for every $x \in X$ the Picard sequence
$\{T^n x\}_{n=0}^\infty$ converges to $\xi$. -/
theorem theorem3_bsupra_gen_matko [Nonempty X] (hΔ : IsBSuprametric s c Δ) (hc : IsComplete Δ)
    (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (hcont : @Continuous X X (inducedTopology Δ) (inducedTopology Δ) T ∨
      IsSeqSeparatelyContinuous Δ)
    (horb : HasBoundedOrbits Δ T) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ := by
  have hT : IsCiricMatkowskiContraction Δ θ T := ⟨hθ, hcontr⟩
  refine ⟨hT.existsUnique_fixedPt hΔ hc hcont horb, fun ξ hξ x ↦ ?_⟩
  rw [hT.eq_fixedPoint_of_isFixedPt hΔ hc hcont horb hξ]
  exact hT.tendsto_iterate hΔ hc hcont horb x

/-- Sequential-continuity variant of Theorem 3, replacing
$\tau_\Delta$-continuity of $T$ by sequential continuity with respect to $\Delta$. -/
theorem theorem3_bsupra_gen_matko_seq [Nonempty X] (hΔ : IsBSuprametric s c Δ)
    (hc : IsComplete Δ) (hθ : IsComparisonFunction θ)
    (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (max (Δ x y) (max (Δ x (T x)) (Δ y (T y)))))
    (hcont : (∀ (y : X) (seq : ℕ → X),
        ConvergesTo Δ seq y → ConvergesTo Δ (fun n : ℕ ↦ T (seq n)) (T y)) ∨
      IsSeqSeparatelyContinuous Δ)
    (horb : HasBoundedOrbits Δ T) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ := by
  refine theorem3_bsupra_gen_matko hΔ hc hθ hcontr ?_ horb
  rcases hcont with hTseq | hΔsep
  · exact Or.inl (hΔ.continuous_inducedTopology_iff_seq.mpr fun seq y hseq ↦ hTseq y seq hseq)
  · exact Or.inr hΔsep

end MainTheorem

end Papers.arxiv_2506_11205
