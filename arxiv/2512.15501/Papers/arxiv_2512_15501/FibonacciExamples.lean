module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, "Arithmetic sensitivity of cumulant growth
in lacunary sums: transcendental versus algebraic ratio limits", arXiv:2512.15501 (v1),
https://arxiv.org/abs/2512.15501v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_15501/README.md. -/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2512_15501.IndependentModel

import PaperLib.Probability.Moments.CumulantPartition
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fibonacci Lacunary Sums: Kepler's Ratio Limit and Exact Low-Order Cumulants

This module formalizes all claims of Section 1.4 of Aistleitner, Kabluchko, and Prochno
(`arXiv:2512.15501v1`) for the Fibonacci sequence `Nat.fib` ($F_1 = F_2 = 1$,
$F_{k+2} = F_{k+1} + F_k$):

1. **Kepler's ratio limit and algebraic limit**: $F_{k+1} / F_k \to \varphi = (1 + \sqrt{5})/2 > 1$
   as $k \to \infty$, where $\varphi$ satisfies $\varphi^2 - \varphi - 1 = 0$ and is therefore not
   transcendental over $\mathbb{Z}$.
2. **Exact Fibonacci signed zero-sum counts**: for `lacunarySum Nat.fib n`, we express the $m$-th
   raw moment on `uniformMeasure 0 1` via the signed zero-sum tuple count `fibSumCount m n 0`,
   establish a master top-index recurrence decomposing `fibSumCount m (n + 1) s` into counts up to
   `n`, verify small base counts via a proved sorted-list distribution evaluator, and deduce exact
   closed forms for `fibSumCount m n 0` ($m = 1, 2, 3, 4, 5$).
3. **Example 1.3 exact cumulants**: for $S_n(\omega) = \sum_{k=1}^n \cos(2 \pi F_k \omega)$ under
   `uniformMeasure 0 1`:
   - $\kappa_1(S_n) = 0$ for all $n \ge 0$,
   - $\kappa_2(S_n) = n/2 + 1$ for all $n \ge 2$,
   - $\kappa_3(S_n) = 3n/2$ for all $n \ge 4$
     (so $\kappa_3(S_n)/n \to 3/2 \ne 0 = \widetilde{\kappa}_3$),
   - $\kappa_4(S_n) = (45n - 106)/8$ for all $n \ge 6$,
   - $\kappa_5(S_n) = 20n - 2145/16$ for all $n \ge 8$.

## Main declarations

- `Papers.arxiv_2512_15501.tendsto_fib_succ_div_fib`
- `Papers.arxiv_2512_15501.not_transcendental_goldenRatio`
- `Papers.arxiv_2512_15501.kepler_fib_ratio_limit`
- `Papers.arxiv_2512_15501.signedFibSum`
- `Papers.arxiv_2512_15501.fibSumCount`
- `Papers.arxiv_2512_15501.fibSumCount_one_zero`,
  `Papers.arxiv_2512_15501.fibSumCount_two_zero`,
  `Papers.arxiv_2512_15501.fibSumCount_three_zero`,
  `Papers.arxiv_2512_15501.fibSumCount_four_zero`,
  `Papers.arxiv_2512_15501.fibSumCount_five_zero`
- `Papers.arxiv_2512_15501.cumulant_lacunarySum_fib_one`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_fib_two`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_fib_three`,
  `Papers.arxiv_2512_15501.tendsto_cumulant_lacunarySum_fib_three_div`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_fib_three_slope_ne_indep`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_fib_four`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_fib_five`

## Source correspondence

- `Cumulants.tex` (`arXiv:2512.15501v1`), Section 1.4:
  - Kepler ratio limit and algebraicity of $\varphi = (1 + \sqrt{5}) / 2$ (lines 336–345):
    `tendsto_fib_succ_div_fib`, `not_transcendental_goldenRatio`, `kepler_fib_ratio_limit`.
  - Example 1.3 exact low-order cumulants and comparison with $\widetilde{\kappa}_3 = 0$
    (lines 382–396): `cumulant_lacunarySum_fib_one`, `cumulant_lacunarySum_fib_two`,
    `cumulant_lacunarySum_fib_three`, `tendsto_cumulant_lacunarySum_fib_three_div`,
    `cumulant_lacunarySum_fib_three_slope_ne_indep`, `cumulant_lacunarySum_fib_four`,
    `cumulant_lacunarySum_fib_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators Nat Topology

/-! ### Kepler's ratio limit and algebraicity of the golden ratio -/

/-- **Kepler's ratio limit**: consecutive Fibonacci ratios $F_{k+1} / F_k$ converge to the golden
ratio $\varphi = (1 + \sqrt{5}) / 2$ as $k \to \infty$. -/
theorem tendsto_fib_succ_div_fib :
    Tendsto (fun k : ℕ ↦ (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ))
      atTop (𝓝 Real.goldenRatio) := by
  let phi : ℝ := Real.goldenRatio
  let psi : ℝ := Real.goldenConj
  let r : ℝ := psi / phi
  have hphi_pos : 0 < phi := Real.goldenRatio_pos
  have hpsi_abs : |psi| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, lt_trans Real.goldenConj_neg zero_lt_one⟩
  have hr_abs : |r| < 1 := by
    dsimp [r]
    rw [abs_div, abs_of_pos hphi_pos]
    exact (div_lt_one hphi_pos).mpr (lt_trans hpsi_abs Real.one_lt_goldenRatio)
  have htend_r : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_abs
  have hnum : Tendsto (fun k : ℕ ↦ phi - psi * r ^ k) atTop (𝓝 phi) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul htend_r)
  have hden : Tendsto (fun k : ℕ ↦ 1 - r ^ k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htend_r
  have hq : Tendsto (fun k : ℕ ↦ (phi - psi * r ^ k) / (1 - r ^ k)) atTop (𝓝 phi) := by
    change Tendsto ((fun k : ℕ ↦ phi - psi * r ^ k) / (fun k : ℕ ↦ 1 - r ^ k)) atTop (𝓝 phi)
    simpa only [div_one] using hnum.div hden one_ne_zero
  have hev : ∀ᶠ k in atTop,
      (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ) = (phi - psi * r ^ k) / (1 - r ^ k) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩
    have hsqrt5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hphi_pow : phi ^ k ≠ 0 := pow_ne_zero k hphi_pos.ne'
    have h1 : phi - psi * r ^ k = (phi ^ (k + 1) - psi ^ (k + 1)) / phi ^ k := by
      dsimp [r]
      rw [div_pow, pow_succ', pow_succ']
      field_simp [hphi_pow]
    have h2 : 1 - r ^ k = (phi ^ k - psi ^ k) / phi ^ k := by
      dsimp [r]
      rw [div_pow]
      field_simp [hphi_pow]
    rw [Real.coe_fib_eq, Real.coe_fib_eq, div_div_div_cancel_right₀ hsqrt5, h1, h2,
      div_div_div_cancel_right₀ hphi_pow]
  exact hq.congr' (hev.mono fun _ hk ↦ hk.symm)

/-- The golden ratio $\varphi = (1 + \sqrt{5})/2$ is algebraic (not transcendental) over
$\mathbb{Z}$, as a root of $X^2 - X - 1$. -/
theorem not_transcendental_goldenRatio : ¬ Transcendental ℤ Real.goldenRatio := by
  intro htr
  let p : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.X - 1
  have hp_eval : Polynomial.aeval Real.goldenRatio p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, map_one]
    linarith [Real.goldenRatio_sq]
  have hp_zero : p = 0 := (transcendental_iff.mp htr) p hp_eval
  have hev0 := congrArg (Polynomial.eval 0) hp_zero
  simp [p] at hev0

/-- Summary of Kepler's Fibonacci ratio limit properties:
$F_{k+1} / F_k \to (1 + \sqrt{5})/2 = \varphi > 1$, $\varphi^2 - \varphi - 1 = 0$, and
$\varphi$ is not transcendental over $\mathbb{Z}$. -/
theorem kepler_fib_ratio_limit :
    Tendsto (fun k : ℕ ↦ (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ))
      atTop (𝓝 ((1 + Real.sqrt 5) / 2)) ∧
      1 < Real.goldenRatio ∧
      Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0 ∧
      ¬ Transcendental ℤ Real.goldenRatio :=
  ⟨tendsto_fib_succ_div_fib, Real.one_lt_goldenRatio,
    by linarith [Real.goldenRatio_sq], not_transcendental_goldenRatio⟩

/-! ### Signed Fibonacci zero-sum counts and master recurrences -/

/-- Signed sum $\sum_{r=1}^m \varepsilon_r F_{k_r} \in \mathbb{Z}$ associated with a tuple
`T = (k, ε)`. -/
def signedFibSum {m : ℕ} (T : (Fin m → ℕ) × (Fin m → Bool)) : ℤ :=
  ∑ r : Fin m, (if T.2 r then (1 : ℤ) else -1) * (Nat.fib (T.1 r) : ℤ)

/-- Definitional unfolding of `signedFibSum`. -/
lemma signedFibSum_def {m : ℕ} (T : (Fin m → ℕ) × (Fin m → Bool)) :
    signedFibSum T =
      ∑ r : Fin m, (if T.2 r then (1 : ℤ) else -1) * (Nat.fib (T.1 r) : ℤ) := rfl

/-- Number of signed $m$-tuples `(k, ε)` in $\{1, \dots, n\}^m \times \{\pm 1\}^m$ whose signed
Fibonacci sum equals `s`. -/
def fibSumCount (m n : ℕ) (s : ℤ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
      (Finset.univ : Finset (Fin m → Bool))).filter
    (fun T ↦ signedFibSum T = s)).card

/-- Definitional unfolding of `fibSumCount`. -/
lemma fibSumCount_def (m n : ℕ) (s : ℤ) :
    fibSumCount m n s =
      ((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
          (Finset.univ : Finset (Fin m → Bool))).filter
        (fun T ↦ signedFibSum T = s)).card := rfl

/-- Combinatorial moment formula specialized to `lacunarySum Nat.fib n`:
$\mathbb{E}[S_n^m] = 2^{-m}\,\mathrm{fibSumCount}(m, n, 0)$. -/
theorem moment_lacunarySum_fib (n m : ℕ) :
    moment (lacunarySum Nat.fib n) m (uniformMeasure 0 1) =
      (fibSumCount m n 0 : ℝ) / (2 : ℝ) ^ m := by
  rw [moment_lacunarySum Nat.fib n m, one_div_mul_eq_div]
  rfl

private abbrev fibTupleUniverse (m n : ℕ) : Finset ((Fin m → ℕ) × (Fin m → Bool)) :=
  Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ (Finset.univ : Finset (Fin m → Bool))

private lemma signedFibSum_neg {m : ℕ} (T : (Fin m → ℕ) × (Fin m → Bool)) :
    signedFibSum (T.1, fun r ↦ !T.2 r) = -signedFibSum T := by
  rw [signedFibSum_def, signedFibSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases hb : T.2 r <;> simp [hb]

private lemma fibSumCount_zero_left (n : ℕ) (s : ℤ) :
    fibSumCount 0 n s = if s = 0 then 1 else 0 := by
  rw [fibSumCount_def]
  have huniv : fibTupleUniverse 0 n = {(Fin.elim0, Fin.elim0)} := by
    ext T
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
      and_true, Finset.mem_singleton, Prod.ext_iff]
    exact ⟨fun _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ r ↦ Fin.elim0 r⟩
  change ((fibTupleUniverse 0 n).filter (fun T ↦ signedFibSum T = s)).card = _
  rw [huniv]
  split_ifs with hs
  · subst hs
    simp [signedFibSum_def]
  · have hne : signedFibSum (Fin.elim0, Fin.elim0) ≠ s := by
      simpa [signedFibSum_def] using Ne.symm hs
    simp [hne]

private lemma fibSumCount_zero_ne {n : ℕ} {s : ℤ} (hs : s ≠ 0) :
    fibSumCount 0 n s = 0 := by
  rw [fibSumCount_zero_left, ite_eq_right]
  exact fun h ↦ absurd h hs

private lemma fibSumCount_neg (m n : ℕ) (s : ℤ) :
    fibSumCount m n (-s) = fibSumCount m n s := by
  rw [fibSumCount_def, fibSumCount_def]
  refine Finset.card_bij'
    (fun T _ ↦ (T.1, fun r ↦ !T.2 r)) (fun T _ ↦ (T.1, fun r ↦ !T.2 r)) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
      and_true] at hT ⊢
    exact ⟨hT.1, by rw [signedFibSum_neg, hT.2, neg_neg]⟩
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
      and_true] at hT ⊢
    exact ⟨hT.1, by rw [signedFibSum_neg, hT.2]⟩
  · intro T _; ext r <;> simp
  · intro T _; ext r <;> simp

private lemma abs_signedFibSum_le {m n : ℕ} {T : (Fin m → ℕ) × (Fin m → Bool)}
    (hT : T ∈ fibTupleUniverse m n) :
    |signedFibSum T| ≤ (m : ℤ) * (Nat.fib n : ℤ) := by
  have hk : ∀ r : Fin m, T.1 r ∈ Finset.Icc 1 n := by
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true] at hT
    exact hT
  rw [signedFibSum_def]
  calc |∑ r : Fin m, (if T.2 r then (1 : ℤ) else -1) * (Nat.fib (T.1 r) : ℤ)|
      ≤ ∑ r : Fin m, |(if T.2 r then (1 : ℤ) else -1) * (Nat.fib (T.1 r) : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin m, (Nat.fib (T.1 r) : ℤ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul]
        cases T.2 r <;> simp
    _ ≤ ∑ _r : Fin m, (Nat.fib n : ℤ) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        exact_mod_cast Nat.fib_mono (Finset.mem_Icc.mp (hk r)).2
    _ = (m : ℤ) * (Nat.fib n : ℤ) := by simp

private lemma fibSumCount_eq_zero_of_lt {m n : ℕ} {s : ℤ}
    (hs : (m : ℤ) * (Nat.fib n : ℤ) < s) : fibSumCount m n s = 0 := by
  rw [fibSumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T hT hsum
  have hle := abs_signedFibSum_le (m := m) (n := n) hT
  rw [hsum] at hle
  linarith [le_abs_self s]

private lemma fibSumCount_eq_zero_of_lt_neg {m n : ℕ} {s : ℤ}
    (hs : s < -((m : ℤ) * (Nat.fib n : ℤ))) : fibSumCount m n s = 0 := by
  rw [← fibSumCount_neg]
  exact fibSumCount_eq_zero_of_lt (by omega)

private lemma fibSumCount_succ_left (m n : ℕ) (s : ℤ) :
    fibSumCount (m + 1) n s =
      ∑ k ∈ Finset.Icc 1 n,
        (fibSumCount m n (s - (Nat.fib k : ℤ)) + fibSumCount m n (s + (Nat.fib k : ℤ))) := by
  rw [fibSumCount_def]
  let S : Finset ((Fin (m + 1) → ℕ) × (Fin (m + 1) → Bool)) :=
    (fibTupleUniverse (m + 1) n).filter (fun T ↦ signedFibSum T = s)
  have hcard : S.card =
      ∑ kb ∈ Finset.Icc 1 n ×ˢ (Finset.univ : Finset Bool),
        (S.filter (fun T ↦ (T.1 0, T.2 0) = kb)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun T hT ↦ ?_
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_univ, and_true] at hT ⊢
    exact hT.1 0
  have hfib (k : ℕ) (b : Bool) (hk : k ∈ Finset.Icc 1 n) :
      (S.filter (fun T ↦ (T.1 0, T.2 0) = (k, b))).card =
        fibSumCount m n (s - (if b then (1 : ℤ) else -1) * (Nat.fib k : ℤ)) := by
    rw [fibSumCount_def]
    refine Finset.card_bij'
      (fun T _ ↦ (fun r : Fin m ↦ T.1 r.succ, fun r : Fin m ↦ T.2 r.succ))
      (fun T' _ ↦ (Fin.cons k T'.1, Fin.cons b T'.2)) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [S, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
        and_true, Prod.ext_iff] at hT ⊢
      rcases hT with ⟨⟨hmem, hsum⟩, h0, hb0⟩
      refine ⟨fun r ↦ hmem r.succ, ?_⟩
      rw [signedFibSum_def, Fin.sum_univ_succ] at hsum
      rw [h0, hb0] at hsum
      exact eq_sub_of_add_eq' hsum
    · intro T' hT'
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
        and_true] at hT'
      simp only [S, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
        and_true, Prod.ext_iff, Fin.cons_zero, and_self]
      refine ⟨fun r ↦ ?_, ?_⟩
      · cases r using Fin.cases with
        | zero => simpa using hk
        | succ j => simpa using hT'.1 j
      · rw [signedFibSum_def, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hsub := hT'.2
        rw [signedFibSum_def] at hsub
        linarith
    · intro T hT
      simp only [Finset.mem_filter, Prod.ext_iff] at hT
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_) <;>
        cases r using Fin.cases with
        | zero => simp [hT.2.1, hT.2.2]
        | succ j => simp
    · intro T' _
      ext r <;> simp
  change S.card = _
  rw [hcard, Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Fintype.sum_bool, hfib k true hk, hfib k false hk]
  simp [sub_neg_eq_add]

private def posTop {m : ℕ} (n : ℕ) (T : (Fin m → ℕ) × (Fin m → Bool)) : Finset (Fin m) :=
  Finset.univ.filter (fun r ↦ T.1 r = n + 1 ∧ T.2 r = true)

private def negTop {m : ℕ} (n : ℕ) (T : (Fin m → ℕ) × (Fin m → Bool)) : Finset (Fin m) :=
  Finset.univ.filter (fun r ↦ T.1 r = n + 1 ∧ T.2 r = false)

private lemma disjoint_posTop_negTop {m : ℕ} (n : ℕ) (T : (Fin m → ℕ) × (Fin m → Bool)) :
    Disjoint (posTop n T) (negTop n T) := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  simp only [posTop, negTop, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
  rw [hr1.2] at hr2
  exact Bool.noConfusion hr2.2

private lemma fiber_card_posTop_negTop (m n : ℕ) (s : ℤ)
    {P Q : Finset (Fin m)} (hPQ : Disjoint P Q) :
    ((fibTupleUniverse m (n + 1)).filter
        (fun T ↦ signedFibSum T = s ∧ posTop n T = P ∧ negTop n T = Q)).card =
      fibSumCount (m - (P.card + Q.card)) n
        (s - ((P.card : ℤ) - (Q.card : ℤ)) * (Nat.fib (n + 1) : ℤ)) := by
  classical
  let R : Finset (Fin m) := Finset.univ \ (P ∪ Q)
  have hPUQ : (P ∪ Q).card = P.card + Q.card := Finset.card_union_of_disjoint hPQ
  have hRcard : R.card = m - (P.card + Q.card) := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hPUQ]
  let e : Fin (m - (P.card + Q.card)) ≃o ↥R := R.orderIsoOfFin hRcard
  have hdisjPQR : Disjoint (P ∪ Q) R := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_left.mpr fun r h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left Q h1),
     Finset.disjoint_left.mpr fun r h1 h2 ↦
       (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right P h1)⟩
  have huniv_eq : P ∪ Q ∪ R = Finset.univ := by
    ext r; simp only [R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hsplit_sum (T : (Fin m → ℕ) × (Fin m → Bool)) (hP : posTop n T = P)
      (hQ : negTop n T = Q) :
      signedFibSum T = ((P.card : ℤ) - (Q.card : ℤ)) * (Nat.fib (n + 1) : ℤ) +
          signedFibSum (fun j ↦ T.1 (e j).1, fun j ↦ T.2 (e j).1) := by
    rw [signedFibSum_def, ← huniv_eq, Finset.sum_union hdisjPQR, Finset.sum_union hPQ]
    have hsP : ∑ r ∈ P, (if T.2 r then (1 : ℤ) else -1) * (Nat.fib (T.1 r) : ℤ) =
        (P.card : ℤ) * (Nat.fib (n + 1) : ℤ) := by
      have hterm : ∀ r ∈ P, (if T.2 r then (1 : ℤ) else -1) * (Nat.fib (T.1 r) : ℤ) =
          (Nat.fib (n + 1) : ℤ) := fun r hr ↦ by
        have hm : r ∈ posTop n T := hP ▸ hr
        simp only [posTop, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        simp [hm.1, hm.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hsQ : ∑ r ∈ Q, (if T.2 r then (1 : ℤ) else -1) * (Nat.fib (T.1 r) : ℤ) =
        -((Q.card : ℤ) * (Nat.fib (n + 1) : ℤ)) := by
      have hterm : ∀ r ∈ Q, (if T.2 r then (1 : ℤ) else -1) * (Nat.fib (T.1 r) : ℤ) =
          -(Nat.fib (n + 1) : ℤ) := fun r hr ↦ by
        have hm : r ∈ negTop n T := hQ ▸ hr
        simp only [negTop, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        simp [hm.1, hm.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsR : ∑ r ∈ R, (if T.2 r then (1 : ℤ) else -1) * (Nat.fib (T.1 r) : ℤ) =
        signedFibSum (fun j ↦ T.1 (e j).1, fun j ↦ T.2 (e j).1) := by
      rw [← Finset.sum_coe_sort R, ← Equiv.sum_comp e.toEquiv]; rfl
    rw [hsP, hsQ, hsR]; ring
  let liftT : (Fin (m - (P.card + Q.card)) → ℕ) × (Fin (m - (P.card + Q.card)) → Bool) →
      (Fin m → ℕ) × (Fin m → Bool) := fun T' ↦
    (fun r ↦ if hr : r ∈ R then T'.1 (e.symm ⟨r, hr⟩) else n + 1,
     fun r ↦ if hr : r ∈ R then T'.2 (e.symm ⟨r, hr⟩) else if r ∈ P then true else false)
  have hmemR_iff (r : Fin m) : r ∉ R ↔ r ∈ P ∪ Q := by
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union]
  have hliftP (T' : (Fin (m - (P.card + Q.card)) → ℕ) × (Fin (m - (P.card + Q.card)) → Bool))
      (hT' : ∀ j, T'.1 j ∈ Finset.Icc 1 n) : posTop n (liftT T') = P := by
    ext r
    simp only [posTop, liftT, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hrR : r ∈ R
    · have hle := (Finset.mem_Icc.mp (hT' (e.symm ⟨r, hrR⟩))).2
      have hnotP : r ∉ P := fun h ↦ (Finset.mem_sdiff.mp hrR).2 (Finset.mem_union_left Q h)
      rw [dite_eq_left hrR, dite_eq_left hrR]
      exact ⟨fun h ↦ by omega, fun h ↦ absurd h hnotP⟩
    · rw [dite_eq_right hrR, dite_eq_right hrR]
      simp
  have hliftQ (T' : (Fin (m - (P.card + Q.card)) → ℕ) × (Fin (m - (P.card + Q.card)) → Bool))
      (hT' : ∀ j, T'.1 j ∈ Finset.Icc 1 n) : negTop n (liftT T') = Q := by
    ext r
    simp only [negTop, liftT, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hrR : r ∈ R
    · have hle := (Finset.mem_Icc.mp (hT' (e.symm ⟨r, hrR⟩))).2
      have hnotQ : r ∉ Q := fun h ↦ (Finset.mem_sdiff.mp hrR).2 (Finset.mem_union_right P h)
      rw [dite_eq_left hrR, dite_eq_left hrR]
      exact ⟨fun h ↦ by omega, fun h ↦ absurd h hnotQ⟩
    · rw [dite_eq_right hrR, dite_eq_right hrR]
      have hdisj : r ∈ P → r ∉ Q := fun h1 h2 ↦ Finset.disjoint_left.mp hPQ h1 h2
      rcases Finset.mem_union.mp ((hmemR_iff r).mp hrR) with h1 | h2
      · simp [h1, hdisj h1]
      · simp [show r ∉ P from fun h1 ↦ hdisj h1 h2, h2]
  rw [fibSumCount_def]
  refine Finset.card_bij'
    (fun T _ ↦ (fun j ↦ T.1 (e j).1, fun j ↦ T.2 (e j).1))
    (fun T' _ ↦ liftT T') ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
      and_true] at hT ⊢
    rcases hT with ⟨hIcc, hsum, hP, hQ⟩
    refine ⟨fun j ↦ ?_, by have hsp := hsplit_sum T hP hQ; linarith⟩
    have hmem := Finset.mem_Icc.mp (hIcc (e j).1)
    have hne : T.1 (e j).1 ≠ n + 1 := fun heq ↦ by
      cases hbool : T.2 (e j).1
      · have hm : (e j).1 ∈ negTop n T := by simp [negTop, heq, hbool]
        rw [hQ] at hm; exact (Finset.mem_sdiff.mp (e j).2).2 (Finset.mem_union_right P hm)
      · have hm : (e j).1 ∈ posTop n T := by simp [posTop, heq, hbool]
        rw [hP] at hm; exact (Finset.mem_sdiff.mp (e j).2).2 (Finset.mem_union_left Q hm)
    exact Finset.mem_Icc.mpr ⟨hmem.1, Nat.lt_succ_iff.mp (lt_of_le_of_ne hmem.2 hne)⟩
  · intro T' hT'
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
      and_true] at hT' ⊢
    have hP := hliftP T' hT'.1
    have hQ := hliftQ T' hT'.1
    have hproj : (fun j ↦ (liftT T').1 (e j).1, fun j ↦ (liftT T').2 (e j).1) = T' := by
      ext j <;> simp [liftT, (e j).2]
    refine ⟨fun r ↦ ?_, ?_, hP, hQ⟩
    · by_cases hrR : r ∈ R
      · have hm := Finset.mem_Icc.mp (hT'.1 (e.symm ⟨r, hrR⟩))
        dsimp only [liftT]
        rw [dite_eq_left hrR]
        exact Finset.mem_Icc.mpr ⟨hm.1, Nat.le_succ_of_le hm.2⟩
      · simp [liftT, dite_eq_right hrR]
    · have hsp := hsplit_sum (liftT T') hP hQ
      rw [hproj, hT'.2] at hsp
      linarith
  · intro T hT
    simp only [Finset.mem_filter] at hT
    rcases hT.2.2 with ⟨hP, hQ⟩
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
    · by_cases hrR : r ∈ R
      · simp [liftT, hrR]
      · dsimp only [liftT]
        rw [dite_eq_right hrR]
        rcases Finset.mem_union.mp ((hmemR_iff r).mp hrR) with hrP | hrQ
        · have hm : r ∈ posTop n T := hP ▸ hrP
          simp only [posTop, Finset.mem_filter] at hm; exact hm.2.1.symm
        · have hm : r ∈ negTop n T := hQ ▸ hrQ
          simp only [negTop, Finset.mem_filter] at hm; exact hm.2.1.symm
    · by_cases hrR : r ∈ R
      · simp [liftT, hrR]
      · dsimp only [liftT]
        rw [dite_eq_right hrR]
        have hdisj : r ∈ P → r ∉ Q := fun h1 h2 ↦ Finset.disjoint_left.mp hPQ h1 h2
        rcases Finset.mem_union.mp ((hmemR_iff r).mp hrR) with hrP | hrQ
        · have hm : r ∈ posTop n T := hP ▸ hrP
          simp only [posTop, Finset.mem_filter] at hm; simp [hrP, hm.2.2]
        · have hm : r ∈ negTop n T := hQ ▸ hrQ
          simp only [negTop, Finset.mem_filter] at hm
          simp [show r ∉ P from fun h1 ↦ hdisj h1 hrQ, hm.2.2]
  · intro T' _
    ext j <;> simp [liftT, (e j).2]

private lemma fibSumCount_succ_right (m n : ℕ) (s : ℤ) :
    fibSumCount m (n + 1) s =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        m.choose p * (m - p).choose q *
          fibSumCount (m - (p + q)) n (s - ((p : ℤ) - (q : ℤ)) * (Nat.fib (n + 1) : ℤ)) := by
  classical
  let S := (fibTupleUniverse m (n + 1)).filter (fun T ↦ signedFibSum T = s)
  let PairPQ : Finset (Finset (Fin m) × Finset (Fin m)) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun PQ ↦ Disjoint PQ.1 PQ.2)
  have hcard : fibSumCount m (n + 1) s =
      ∑ PQ ∈ PairPQ, (S.filter (fun T ↦ (posTop n T, negTop n T) = PQ)).card := by
    rw [fibSumCount_def]
    refine Finset.card_eq_sum_card_fiberwise fun T _ ↦ ?_
    simp only [PairPQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and]
    exact disjoint_posTop_negTop n T
  have hfib (P Q : Finset (Fin m)) (hPQ : Disjoint P Q) :
      (S.filter (fun T ↦ (posTop n T, negTop n T) = (P, Q))).card =
        fibSumCount (m - (P.card + Q.card)) n
          (s - ((P.card : ℤ) - (Q.card : ℤ)) * (Nat.fib (n + 1) : ℤ)) := by
    rw [← fiber_card_posTop_negTop m n s hPQ]
    congr 1; ext T; simp only [S, Finset.mem_filter, Prod.ext_iff]; tauto
  rw [hcard]
  have hsum1 :
      ∑ PQ ∈ PairPQ, (S.filter (fun T ↦ (posTop n T, negTop n T) = PQ)).card =
        ∑ P : Finset (Fin m), ∑ Q ∈ (Finset.univ \ P).powerset,
          fibSumCount (m - (P.card + Q.card)) n
            (s - ((P.card : ℤ) - (Q.card : ℤ)) * (Nat.fib (n + 1) : ℤ)) := by
    simp only [PairPQ, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hpow : Finset.univ.filter (fun Q : Finset (Fin m) ↦ Disjoint P Q) =
        (Finset.univ \ P).powerset := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_sdiff, Finset.subset_univ, disjoint_comm]
    rw [← hpow, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    split_ifs with hPQ
    · exact hfib P Q hPQ
    · rfl
  rw [hsum1]
  have hinner (P : Finset (Fin m)) :
      ∑ Q ∈ (Finset.univ \ P).powerset,
          fibSumCount (m - (P.card + Q.card)) n
            (s - ((P.card : ℤ) - (Q.card : ℤ)) * (Nat.fib (n + 1) : ℤ)) =
        ∑ q ∈ Finset.range (m - P.card + 1),
          (m - P.card).choose q *
            fibSumCount (m - (P.card + q)) n
              (s - ((P.card : ℤ) - (q : ℤ)) * (Nat.fib (n + 1) : ℤ)) := by
    have hRcard : (Finset.univ \ P).card = m - P.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (m - P.card + 1))
      (fun Q hQ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (by rw [← hRcard]; exact Finset.card_le_card (Finset.mem_powerset.mp hQ))))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.powersetCard_eq_filter]
    have hterm : ∑ Q ∈ (Finset.univ \ P).powersetCard q,
          fibSumCount (m - (P.card + Q.card)) n
            (s - ((P.card : ℤ) - (Q.card : ℤ)) * (Nat.fib (n + 1) : ℤ)) =
        ∑ _Q ∈ (Finset.univ \ P).powersetCard q,
          fibSumCount (m - (P.card + q)) n
            (s - ((P.card : ℤ) - (q : ℤ)) * (Nat.fib (n + 1) : ℤ)) :=
      Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_powersetCard.mp hQ).2]
    rw [hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hRcard]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := Finset.card)
    (t := Finset.range (m + 1))
    (fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by simpa using Finset.card_le_univ P)))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hpow : (Finset.univ : Finset (Finset (Fin m))).filter (fun P ↦ P.card = p) =
      (Finset.univ : Finset (Fin m)).powersetCard p := by
    rw [Finset.powersetCard_eq_filter]; ext P; simp
  rw [hpow]
  have hterm : ∑ P ∈ (Finset.univ : Finset (Fin m)).powersetCard p,
        ∑ q ∈ Finset.range (m - P.card + 1),
          (m - P.card).choose q *
            fibSumCount (m - (P.card + q)) n
              (s - ((P.card : ℤ) - (q : ℤ)) * (Nat.fib (n + 1) : ℤ)) =
      ∑ _P ∈ (Finset.univ : Finset (Fin m)).powersetCard p,
        ∑ q ∈ Finset.range (m - p + 1),
          (m - p).choose q *
            fibSumCount (m - (p + q)) n
              (s - ((p : ℤ) - (q : ℤ)) * (Nat.fib (n + 1) : ℤ)) :=
    Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_powersetCard.mp hP).2]
  rw [hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma fibSumCount_two_succ (n : ℕ) (s : ℤ) :
    fibSumCount 2 (n + 1) s =
      fibSumCount 2 n s +
        2 * (fibSumCount 1 n (s - (Nat.fib (n + 1) : ℤ)) +
             fibSumCount 1 n (s + (Nat.fib (n + 1) : ℤ))) +
        fibSumCount 0 n (s - 2 * (Nat.fib (n + 1) : ℤ)) +
        2 * fibSumCount 0 n s +
        fibSumCount 0 n (s + 2 * (Nat.fib (n + 1) : ℤ)) := by
  rw [fibSumCount_succ_right]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring_nf

private lemma fibSumCount_three_succ (n : ℕ) (s : ℤ) :
    fibSumCount 3 (n + 1) s =
      fibSumCount 3 n s +
        3 * (fibSumCount 2 n (s - (Nat.fib (n + 1) : ℤ)) +
             fibSumCount 2 n (s + (Nat.fib (n + 1) : ℤ))) +
        3 * (fibSumCount 1 n (s - 2 * (Nat.fib (n + 1) : ℤ)) +
             2 * fibSumCount 1 n s +
             fibSumCount 1 n (s + 2 * (Nat.fib (n + 1) : ℤ))) +
        (fibSumCount 0 n (s - 3 * (Nat.fib (n + 1) : ℤ)) +
         3 * fibSumCount 0 n (s - (Nat.fib (n + 1) : ℤ)) +
         3 * fibSumCount 0 n (s + (Nat.fib (n + 1) : ℤ)) +
         fibSumCount 0 n (s + 3 * (Nat.fib (n + 1) : ℤ))) := by
  rw [fibSumCount_succ_right]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  have hc32 : Nat.choose 3 2 = 3 := by decide
  simp only [hc32, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring_nf

private lemma fibSumCount_four_succ (n : ℕ) (s : ℤ) :
    fibSumCount 4 (n + 1) s =
      fibSumCount 4 n s +
        4 * (fibSumCount 3 n (s - (Nat.fib (n + 1) : ℤ)) +
             fibSumCount 3 n (s + (Nat.fib (n + 1) : ℤ))) +
        6 * (fibSumCount 2 n (s - 2 * (Nat.fib (n + 1) : ℤ)) +
             2 * fibSumCount 2 n s +
             fibSumCount 2 n (s + 2 * (Nat.fib (n + 1) : ℤ))) +
        4 * (fibSumCount 1 n (s - 3 * (Nat.fib (n + 1) : ℤ)) +
             3 * fibSumCount 1 n (s - (Nat.fib (n + 1) : ℤ)) +
             3 * fibSumCount 1 n (s + (Nat.fib (n + 1) : ℤ)) +
             fibSumCount 1 n (s + 3 * (Nat.fib (n + 1) : ℤ))) +
        (fibSumCount 0 n (s - 4 * (Nat.fib (n + 1) : ℤ)) +
         4 * fibSumCount 0 n (s - 2 * (Nat.fib (n + 1) : ℤ)) +
         6 * fibSumCount 0 n s +
         4 * fibSumCount 0 n (s + 2 * (Nat.fib (n + 1) : ℤ)) +
         fibSumCount 0 n (s + 4 * (Nat.fib (n + 1) : ℤ))) := by
  rw [fibSumCount_succ_right]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc43 : Nat.choose 4 3 = 4 := by decide
  have hc32 : Nat.choose 3 2 = 3 := by decide
  simp only [hc42, hc43, hc32, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring_nf

private lemma fibSumCount_five_zero_succ_eq (n : ℕ) :
    fibSumCount 5 (n + 1) 0 =
      fibSumCount 5 n 0 +
        10 * fibSumCount 4 n (Nat.fib (n + 1) : ℤ) +
        20 * (fibSumCount 3 n (2 * (Nat.fib (n + 1) : ℤ)) + fibSumCount 3 n 0) +
        20 * (fibSumCount 2 n (3 * (Nat.fib (n + 1) : ℤ)) +
              3 * fibSumCount 2 n (Nat.fib (n + 1) : ℤ)) +
        10 * (fibSumCount 1 n (4 * (Nat.fib (n + 1) : ℤ)) +
              4 * fibSumCount 1 n (2 * (Nat.fib (n + 1) : ℤ)) +
              3 * fibSumCount 1 n 0) := by
  rw [fibSumCount_succ_right]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hc54 : Nat.choose 5 4 = 5 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc43 : Nat.choose 4 3 = 4 := by decide
  have hc32 : Nat.choose 3 2 = 3 := by decide
  set F : ℤ := (Nat.fib (n + 1) : ℤ)
  have hF_pos : 0 < F := Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos n))
  have h01 : fibSumCount 0 n F = 0 := fibSumCount_zero_ne (by omega)
  have h03 : fibSumCount 0 n (F * 3) = 0 := fibSumCount_zero_ne (by omega)
  have h05 : fibSumCount 0 n (F * 5) = 0 := fibSumCount_zero_ne (by omega)
  simp only [hc52, hc53, hc54, hc42, hc43, hc32, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring_nf
  simp only [fibSumCount_neg, h01, h03, h05]
  ring_nf

/-! ### Computable distribution evaluator for small base cases -/

private def mergeStep (k₁ : ℤ) (v₁ : ℕ) (recTail : List (ℤ × ℕ) → List (ℤ × ℕ)) :
    List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => (k₁, v₁) :: recTail []
  | (k₂, v₂) :: t₂ =>
    if k₁ < k₂ then (k₁, v₁) :: recTail ((k₂, v₂) :: t₂)
    else if k₂ < k₁ then (k₂, v₂) :: mergeStep k₁ v₁ recTail t₂
    else (k₁, v₁ + v₂) :: recTail t₂

private def mergePairs : List (ℤ × ℕ) → List (ℤ × ℕ) → List (ℤ × ℕ)
  | [], l₂ => l₂
  | (k₁, v₁) :: t₁, l₂ => mergeStep k₁ v₁ (mergePairs t₁) l₂

private def shiftAdd (a : ℤ) (l : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  l.map (fun p ↦ (p.1 + a, p.2))

private def fibPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => let p := fibPair n; (p.2, p.1 + p.2)

private lemma fibPair_fst (n : ℕ) : (fibPair n).1 = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [Nat.fib_add_two]
      change (fibPair (k + 1)).2 = _
      change ((fibPair k).2, (fibPair k).1 + (fibPair k).2).2 = _
      rw [← ih k (by omega)]
      have h1 : (fibPair k).2 = (fibPair (k + 1)).1 := rfl
      rw [h1, ih (k + 1) (by omega), add_comm]

private def fibAddOne : ℕ → List (ℤ × ℕ) → List (ℤ × ℕ)
  | 0, _ => []
  | k + 1, d =>
    let a : ℤ := ((fibPair (k + 1)).1 : ℤ)
    mergePairs (fibAddOne k d) (mergePairs (shiftAdd (-a) d) (shiftAdd a d))

private def fibDist : ℕ → ℕ → List (ℤ × ℕ)
  | 0, _ => [(0, 1)]
  | m + 1, n => fibAddOne n (fibDist m n)

private def sumCount (l : List (ℤ × ℕ)) (s : ℤ) : ℕ :=
  (l.map (fun p ↦ if p.1 = s then p.2 else 0)).sum

private lemma sumCount_cons (k : ℤ) (v : ℕ) (t : List (ℤ × ℕ)) (s : ℤ) :
    sumCount ((k, v) :: t) s = (if k = s then v else 0) + sumCount t s := by
  simp [sumCount]

private lemma sumCount_mergeStep (k₁ : ℤ) (v₁ : ℕ) (t₁ : List (ℤ × ℕ))
    (recTail : List (ℤ × ℕ) → List (ℤ × ℕ))
    (hrec : ∀ l₂ s, sumCount (recTail l₂) s = sumCount t₁ s + sumCount l₂ s)
    (l₂ : List (ℤ × ℕ)) (s : ℤ) :
    sumCount (mergeStep k₁ v₁ recTail l₂) s =
      sumCount ((k₁, v₁) :: t₁) s + sumCount l₂ s := by
  induction l₂ with
  | nil =>
    rw [mergeStep, sumCount_cons, hrec [] s, sumCount_cons]
    simp [sumCount]
  | cons p₂ t₂ ih =>
    rcases p₂ with ⟨k₂, v₂⟩
    rw [mergeStep]
    split_ifs with h1 h2
    · rw [sumCount_cons, hrec, sumCount_cons, sumCount_cons]; omega
    · rw [sumCount_cons, ih, sumCount_cons, sumCount_cons]; omega
    · have heq : k₁ = k₂ := by omega
      subst heq
      rw [sumCount_cons, hrec, sumCount_cons, sumCount_cons]
      split_ifs <;> omega

private lemma sumCount_mergePairs (l₁ l₂ : List (ℤ × ℕ)) (s : ℤ) :
    sumCount (mergePairs l₁ l₂) s = sumCount l₁ s + sumCount l₂ s := by
  induction l₁ generalizing l₂ s with
  | nil => simp [mergePairs, sumCount]
  | cons p₁ t₁ ih =>
    rcases p₁ with ⟨k₁, v₁⟩
    exact sumCount_mergeStep k₁ v₁ t₁ (mergePairs t₁) ih l₂ s

private lemma sumCount_shiftAdd (a : ℤ) (l : List (ℤ × ℕ)) (s : ℤ) :
    sumCount (shiftAdd a l) s = sumCount l (s - a) := by
  induction l with
  | nil => simp [shiftAdd, sumCount]
  | cons p t ih =>
    rcases p with ⟨k, v⟩
    simp only [shiftAdd, List.map_cons, sumCount_cons]
    change (if k + a = s then v else 0) + sumCount (shiftAdd a t) s = _
    rw [ih]
    have hiff : k + a = s ↔ k = s - a := by omega
    simp [hiff]

private lemma Icc_one_succ (k : ℕ) :
    Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sumCount_fibAddOne (n : ℕ) (d : List (ℤ × ℕ)) (s : ℤ) :
    sumCount (fibAddOne n d) s =
      ∑ k ∈ Finset.Icc 1 n,
        (sumCount d (s - (Nat.fib k : ℤ)) + sumCount d (s + (Nat.fib k : ℤ))) := by
  induction n with
  | zero => simp [fibAddOne, sumCount]
  | succ k ih =>
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [fibAddOne, sumCount_mergePairs, sumCount_mergePairs, sumCount_shiftAdd, sumCount_shiftAdd,
      ih, Icc_one_succ, Finset.sum_insert hnot, fibPair_fst]
    simp only [sub_neg_eq_add]
    omega

private lemma sumCount_fibDist (m n : ℕ) (s : ℤ) :
    sumCount (fibDist m n) s = fibSumCount m n s := by
  induction m generalizing s with
  | zero =>
    rw [fibDist, fibSumCount_zero_left, sumCount_cons]
    simp only [sumCount, List.map_nil, List.sum_nil, add_zero]
    split_ifs <;> simp_all [eq_comm]
  | succ m ih =>
    rw [fibDist, sumCount_fibAddOne, fibSumCount_succ_left]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih, ih]

private lemma fibSumCount_two_two_zero : fibSumCount 2 2 0 = 8 := by
  rw [← sumCount_fibDist]; decide

private lemma fibSumCount_three_four_zero : fibSumCount 3 4 0 = 48 := by
  rw [← sumCount_fibDist]; decide

private lemma fibSumCount_three_six_eight : fibSumCount 3 6 8 = 63 := by
  rw [← sumCount_fibDist]; decide

private lemma fibSumCount_four_six_values :
    fibSumCount 4 6 0 = 1096 ∧ fibSumCount 4 6 1 = 904 ∧ fibSumCount 4 6 2 = 982 ∧
      fibSumCount 4 6 3 = 916 ∧ fibSumCount 4 6 5 = 768 ∧ fibSumCount 4 6 8 = 581 ∧
      fibSumCount 4 6 13 = 340 := by
  simp_rw [← sumCount_fibDist]; decide

/-! ### Exact zero-sum counts for orders 1 through 5 -/

private lemma two_mul_fib_lt_fib_add_two {n : ℕ} (hn : 2 ≤ n) :
    2 * Nat.fib n < Nat.fib (n + 2) := by
  rw [Nat.fib_add_two]
  have hlt := Nat.fib_lt_fib_succ hn
  omega

private lemma three_mul_fib_lt_fib_add_three {n : ℕ} (hn : 2 ≤ n) :
    3 * Nat.fib n < Nat.fib (n + 3) := by
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hlt := Nat.fib_lt_fib_succ hn
  omega

private lemma four_mul_fib_lt_fib_add_three {n : ℕ} (hn : 4 ≤ n) :
    4 * Nat.fib n < Nat.fib (n + 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have h1 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have h2 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have h3 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h5 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
  omega

private lemma three_mul_fib_lt_two_mul_fib_succ {n : ℕ} (hn : 4 ≤ n) :
    3 * Nat.fib n < 2 * Nat.fib (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have h1 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h2 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
  omega

/-- For every $n \in \mathbb{N}$, there are no signed zero-sum $1$-tuples among
$F_1, \dots, F_n$. -/
theorem fibSumCount_one_zero (n : ℕ) : fibSumCount 1 n 0 = 0 := by
  rw [fibSumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T hT hsum
  simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true] at hT
  rw [signedFibSum_def, Fin.sum_univ_one] at hsum
  have hpos : 1 ≤ T.1 0 := (Finset.mem_Icc.mp (hT 0)).1
  cases hbool : T.2 0 <;> simp [hbool] at hsum <;> omega

private lemma fibSumCount_one_fib {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    fibSumCount 1 n (Nat.fib k : ℤ) = 1 := by
  rw [fibSumCount_def, Finset.card_eq_one]
  refine ⟨((fun _ : Fin 1 ↦ k), (fun _ : Fin 1 ↦ true)), ?_⟩
  ext T
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_univ, and_true, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨hIcc, hsum⟩
    rw [signedFibSum_def, Fin.sum_univ_one] at hsum
    have hk_ge2 : 2 ≤ Nat.fib k := le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono hk3)
    have ht_pos : 0 < Nat.fib (T.1 0) := Nat.fib_pos.mpr (Finset.mem_Icc.mp (hIcc 0)).1
    have hbool : T.2 0 = true := by
      cases hb : T.2 0 <;> simp [hb] at hsum ⊢; omega
    rw [hbool] at hsum
    simp only [↓reduceIte, one_mul] at hsum
    have h2le : 2 ≤ T.1 0 := by
      by_contra hlt
      have h1 : T.1 0 = 1 := by
        have := (Finset.mem_Icc.mp (hIcc 0)).1; omega
      rw [h1, Nat.fib_one] at hsum; omega
    have hk_mem : k ∈ Set.Ici 2 := by simp only [Set.mem_Ici]; omega
    have heq : T.1 0 = k := Nat.fib_strictMonoOn.injOn h2le hk_mem (by exact_mod_cast hsum)
    exact ⟨funext fun r ↦ by fin_cases r; exact heq, funext fun r ↦ by fin_cases r; exact hbool⟩
  · rintro ⟨h1, h2⟩
    simp only [signedFibSum_def, Fin.sum_univ_one]
    rw [h1, h2]
    simp only [Finset.mem_Icc, ↓reduceIte, one_mul]
    exact ⟨fun _ ↦ ⟨by omega, hkn⟩, trivial⟩

private lemma fibSumCount_two_zero_succ {n : ℕ} (hn : 2 ≤ n) :
    fibSumCount 2 (n + 1) 0 = fibSumCount 2 n 0 + 2 := by
  rw [fibSumCount_two_succ]
  have hlt : Nat.fib n < Nat.fib (n + 1) := Nat.fib_lt_fib_succ hn
  have hpos : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
  rw [fibSumCount_eq_zero_of_lt_neg (m := 1) (n := n) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := n) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_left, ite_eq_left (by simp),
    fibSumCount_zero_ne (by omega)]

/-- Exact zero-sum $2$-tuple count: `fibSumCount 2 n 0 = 2 * n + 4` for all $n \ge 2$. -/
theorem fibSumCount_two_zero {n : ℕ} (hn : 2 ≤ n) :
    fibSumCount 2 n 0 = 2 * n + 4 := by
  induction n, hn using Nat.le_induction with
  | base => exact fibSumCount_two_two_zero
  | succ k hk ih => rw [fibSumCount_two_zero_succ hk, ih]; omega

private lemma fibSumCount_two_fib_succ {n : ℕ} (hn : 4 ≤ n) :
    fibSumCount 2 n (Nat.fib (n + 1) : ℤ) = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 4 = (k + 3) + 1 by omega, fibSumCount_two_succ]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have h2m := two_mul_fib_lt_fib_add_two (by omega : 2 ≤ k + 3)
  have hlt34 : Nat.fib (k + 3) < Nat.fib (k + 4) := Nat.fib_lt_fib_succ (by omega)
  have hA : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have hpos4 : 0 < Nat.fib (k + 4) := Nat.fib_pos.mpr (by omega)
  have hsub1 : (Nat.fib (k + 5) : ℤ) - (Nat.fib (k + 4) : ℤ) = (Nat.fib (k + 3) : ℤ) := by omega
  rw [fibSumCount_eq_zero_of_lt (m := 2) (n := k + 3) (by omega),
    hsub1, fibSumCount_one_fib (by omega) le_rfl,
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 3) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega)]

private lemma fibSumCount_two_fib_self {n : ℕ} (hn : 5 ≤ n) :
    fibSumCount 2 n (Nat.fib n : ℤ) = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 5 = (k + 4) + 1 by omega, fibSumCount_two_succ]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have hlt45 : Nat.fib (k + 4) < Nat.fib (k + 5) := Nat.fib_lt_fib_succ (by omega)
  have hpos5 : 0 < Nat.fib (k + 5) := Nat.fib_pos.mpr (by omega)
  rw [fibSumCount_two_fib_succ (by omega), sub_self, fibSumCount_one_zero,
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 4) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega)]

private lemma fibSumCount_two_fib_pred {n : ℕ} (hn : 6 ≤ n) :
    fibSumCount 2 n (Nat.fib (n - 1) : ℤ) = 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 6 - 1 = k + 5 by omega, show k + 6 = (k + 5) + 1 by omega, fibSumCount_two_succ]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have hlt56 : Nat.fib (k + 5) < Nat.fib (k + 6) := Nat.fib_lt_fib_succ (by omega)
  have hpos5 : 0 < Nat.fib (k + 5) := Nat.fib_pos.mpr (by omega)
  have hA : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have hsub1 : (Nat.fib (k + 5) : ℤ) - (Nat.fib (k + 6) : ℤ) = -(Nat.fib (k + 4) : ℤ) := by omega
  rw [fibSumCount_two_fib_self (by omega), hsub1, fibSumCount_neg,
    fibSumCount_one_fib (by omega) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 5) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega)]

private lemma fibSumCount_three_zero_succ {n : ℕ} (hn : 4 ≤ n) :
    fibSumCount 3 (n + 1) 0 = fibSumCount 3 n 0 + 12 := by
  rw [fibSumCount_three_succ]
  have hlt : Nat.fib n < Nat.fib (n + 1) := Nat.fib_lt_fib_succ (by omega)
  have hpos : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
  rw [zero_sub, zero_add, fibSumCount_neg, fibSumCount_two_fib_succ hn,
    fibSumCount_eq_zero_of_lt_neg (m := 1) (n := n) (by omega), fibSumCount_one_zero,
    fibSumCount_eq_zero_of_lt (m := 1) (n := n) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega)]

/-- Exact zero-sum $3$-tuple count: `fibSumCount 3 n 0 = 12 * n` for all $n \ge 4$. -/
theorem fibSumCount_three_zero {n : ℕ} (hn : 4 ≤ n) :
    fibSumCount 3 n 0 = 12 * n := by
  induction n, hn using Nat.le_induction with
  | base => exact fibSumCount_three_four_zero
  | succ k hk ih => rw [fibSumCount_three_zero_succ hk, ih]; omega

private lemma fibSumCount_three_fib_add_two {n : ℕ} (hn : 4 ≤ n) :
    fibSumCount 3 n (Nat.fib (n + 2) : ℤ) = 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 4 = (k + 3) + 1 by omega, fibSumCount_three_succ]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have h3m := three_mul_fib_lt_fib_add_three (by omega : 2 ≤ k + 3)
  have h2m := two_mul_fib_lt_fib_add_two (by omega : 2 ≤ k + 3)
  have hlt34 : Nat.fib (k + 3) < Nat.fib (k + 4) := Nat.fib_lt_fib_succ (by omega)
  have hA : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have hB : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have hpos3 : 0 < Nat.fib (k + 3) := Nat.fib_pos.mpr (by omega)
  have hpos4 : 0 < Nat.fib (k + 4) := Nat.fib_pos.mpr (by omega)
  have hsub1 : (Nat.fib (k + 6) : ℤ) - (Nat.fib (k + 4) : ℤ) = (Nat.fib (k + 5) : ℤ) := by omega
  have hsub2 : (Nat.fib (k + 6) : ℤ) - 2 * (Nat.fib (k + 4) : ℤ) = (Nat.fib (k + 3) : ℤ) := by
    omega
  rw [fibSumCount_eq_zero_of_lt (m := 3) (n := k + 3) (by omega),
    hsub1, fibSumCount_eq_zero_of_lt (m := 2) (n := k + 3) (by omega),
    fibSumCount_eq_zero_of_lt (m := 2) (n := k + 3) (by omega),
    hsub2, fibSumCount_one_fib (by omega) le_rfl,
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 3) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 3) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega)]

private lemma fibSumCount_three_fib_succ {n : ℕ} (hn : 6 ≤ n) :
    fibSumCount 3 n (Nat.fib (n + 1) : ℤ) = 12 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 6 = (k + 5) + 1 by omega, fibSumCount_three_succ]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have hlt45 : Nat.fib (k + 4) < Nat.fib (k + 5) := Nat.fib_lt_fib_succ (by omega)
  have hlt56 : Nat.fib (k + 5) < Nat.fib (k + 6) := Nat.fib_lt_fib_succ (by omega)
  have hA : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have hB : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have hpos4 : 0 < Nat.fib (k + 4) := Nat.fib_pos.mpr (by omega)
  have hpos5 : 0 < Nat.fib (k + 5) := Nat.fib_pos.mpr (by omega)
  have hsub1 : (Nat.fib (k + 7) : ℤ) - (Nat.fib (k + 6) : ℤ) = (Nat.fib (k + 5) : ℤ) := by omega
  have hsub2 : (Nat.fib (k + 7) : ℤ) - 2 * (Nat.fib (k + 6) : ℤ) = -(Nat.fib (k + 4) : ℤ) := by
    omega
  rw [fibSumCount_three_fib_add_two (by omega),
    hsub1, fibSumCount_two_fib_self (by omega),
    fibSumCount_eq_zero_of_lt (m := 2) (n := k + 5) (by omega),
    hsub2, fibSumCount_neg, fibSumCount_one_fib (by omega) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 5) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 5) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega)]

private lemma fibSumCount_three_fib_self {n : ℕ} (hn : 7 ≤ n) :
    fibSumCount 3 n (Nat.fib n : ℤ) = 6 * n + 21 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 7 = (k + 6) + 1 by omega, fibSumCount_three_succ]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have hlt67 : Nat.fib (k + 6) < Nat.fib (k + 7) := Nat.fib_lt_fib_succ (by omega)
  have hpos7 : 0 < Nat.fib (k + 7) := Nat.fib_pos.mpr (by omega)
  rw [fibSumCount_three_fib_succ (by omega), sub_self, fibSumCount_two_zero (by omega),
    fibSumCount_eq_zero_of_lt (m := 2) (n := k + 6) (by omega),
    fibSumCount_eq_zero_of_lt_neg (m := 1) (n := k + 6) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 6) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 6) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_left, ite_eq_left (by simp),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega)]
  omega

private lemma fibSumCount_four_zero_succ {n : ℕ} (hn : 6 ≤ n) :
    fibSumCount 4 (n + 1) 0 = fibSumCount 4 n 0 + (24 * n + 150) := by
  rw [fibSumCount_four_succ]
  have hlt : Nat.fib n < Nat.fib (n + 1) := Nat.fib_lt_fib_succ (by omega)
  have hpos : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
  simp only [zero_sub, zero_add]
  rw [fibSumCount_neg, fibSumCount_three_fib_succ hn,
    fibSumCount_neg, fibSumCount_eq_zero_of_lt (m := 2) (n := n) (by omega),
    fibSumCount_two_zero (by omega),
    fibSumCount_eq_zero_of_lt_neg (m := 1) (n := n) (by omega),
    fibSumCount_eq_zero_of_lt_neg (m := 1) (n := n) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := n) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := n) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega),
    fibSumCount_zero_left, ite_eq_left (by simp),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega)]
  omega

/-- Exact zero-sum $4$-tuple count: `fibSumCount 4 n 0 = 12 * n^2 + 138 * n - 164` for all
$n \ge 6$. -/
theorem fibSumCount_four_zero {n : ℕ} (hn : 6 ≤ n) :
    (fibSumCount 4 n 0 : ℤ) = 12 * (n : ℤ) ^ 2 + 138 * (n : ℤ) - 164 := by
  induction n, hn using Nat.le_induction with
  | base => have h := fibSumCount_four_six_values.1; omega
  | succ k hk ih => rw [fibSumCount_four_zero_succ hk]; push_cast; rw [ih]; ring

private lemma fibSumCount_four_fib_add_two {n : ℕ} (hn : 6 ≤ n) :
    fibSumCount 4 n (Nat.fib (n + 2) : ℤ) = 28 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 6 = (k + 5) + 1 by omega, fibSumCount_four_succ]
  have h4m : 4 * Nat.fib (k + 5) < Nat.fib (k + 8) :=
    four_mul_fib_lt_fib_add_three (by omega : 4 ≤ k + 5)
  have h3m : 3 * Nat.fib (k + 5) < Nat.fib (k + 8) :=
    three_mul_fib_lt_fib_add_three (by omega : 2 ≤ k + 5)
  have h2m : 2 * Nat.fib (k + 5) < Nat.fib (k + 7) :=
    two_mul_fib_lt_fib_add_two (by omega : 2 ≤ k + 5)
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have hlt45 : Nat.fib (k + 4) < Nat.fib (k + 5) := Nat.fib_lt_fib_succ (by omega)
  have hlt56 : Nat.fib (k + 5) < Nat.fib (k + 6) := Nat.fib_lt_fib_succ (by omega)
  have hA : Nat.fib (k + 8) = Nat.fib (k + 6) + Nat.fib (k + 7) := Nat.fib_add_two
  have hB : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have hC : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have hpos4 : 0 < Nat.fib (k + 4) := Nat.fib_pos.mpr (by omega)
  have hpos5 : 0 < Nat.fib (k + 5) := Nat.fib_pos.mpr (by omega)
  have hsub1 : (Nat.fib (k + 8) : ℤ) - (Nat.fib (k + 6) : ℤ) = (Nat.fib (k + 7) : ℤ) := by omega
  have hsub2 : (Nat.fib (k + 8) : ℤ) - 2 * (Nat.fib (k + 6) : ℤ) = (Nat.fib (k + 5) : ℤ) := by
    omega
  have hsub3 : (Nat.fib (k + 8) : ℤ) - 3 * (Nat.fib (k + 6) : ℤ) = -(Nat.fib (k + 4) : ℤ) := by
    omega
  rw [fibSumCount_eq_zero_of_lt (m := 4) (n := k + 5) (by omega),
    hsub1, fibSumCount_three_fib_add_two (by omega),
    fibSumCount_eq_zero_of_lt (m := 3) (n := k + 5) (by omega),
    hsub2, fibSumCount_two_fib_self (by omega),
    fibSumCount_eq_zero_of_lt (m := 2) (n := k + 5) (by omega),
    fibSumCount_eq_zero_of_lt (m := 2) (n := k + 5) (by omega),
    hsub3, fibSumCount_neg, fibSumCount_one_fib (by omega) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 5) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 5) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := k + 5) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega),
    fibSumCount_zero_ne (by omega)]

private lemma fibSumCount_four_fib_succ_step {k c : ℕ} (hk6 : 6 ≤ k)
    (h3self : fibSumCount 3 k (Nat.fib k : ℤ) = c) :
    fibSumCount 4 (k + 1) (Nat.fib (k + 2) : ℤ) = 4 * c + 64 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk6
  rw [fibSumCount_four_succ]
  have h3m : 3 * Nat.fib (j + 6) < Nat.fib (j + 9) :=
    three_mul_fib_lt_fib_add_three (by omega : 2 ≤ j + 6)
  have h2m : 2 * Nat.fib (j + 6) < Nat.fib (j + 8) :=
    two_mul_fib_lt_fib_add_two (by omega : 2 ≤ j + 6)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h3self ⊢
  have hlt67 : Nat.fib (j + 6) < Nat.fib (j + 7) := Nat.fib_lt_fib_succ (by omega)
  have hlt78 : Nat.fib (j + 7) < Nat.fib (j + 8) := Nat.fib_lt_fib_succ (by omega)
  have hA : Nat.fib (j + 8) = Nat.fib (j + 6) + Nat.fib (j + 7) := Nat.fib_add_two
  have hB : Nat.fib (j + 9) = Nat.fib (j + 7) + Nat.fib (j + 8) := Nat.fib_add_two
  have hC : Nat.fib (j + 7) = Nat.fib (j + 5) + Nat.fib (j + 6) := Nat.fib_add_two
  have hpos5 : 0 < Nat.fib (j + 5) := Nat.fib_pos.mpr (by omega)
  have hpos6 : 0 < Nat.fib (j + 6) := Nat.fib_pos.mpr (by omega)
  have hsub1 : (Nat.fib (j + 8) : ℤ) - (Nat.fib (j + 7) : ℤ) = (Nat.fib (j + 6) : ℤ) := by omega
  have hsub2 : (Nat.fib (j + 8) : ℤ) - 2 * (Nat.fib (j + 7) : ℤ) = -(Nat.fib (j + 5) : ℤ) := by
    omega
  have hpred : fibSumCount 2 (j + 6) (Nat.fib (j + 5) : ℤ) = 4 := by
    simpa [show j + 6 - 1 = j + 5 by omega] using fibSumCount_two_fib_pred hk6
  rw [fibSumCount_four_fib_add_two hk6, hsub1, h3self,
    fibSumCount_eq_zero_of_lt (m := 3) (n := j + 6) (by omega),
    hsub2, fibSumCount_neg, hpred,
    fibSumCount_eq_zero_of_lt (m := 2) (n := j + 6) (by omega),
    fibSumCount_eq_zero_of_lt (m := 2) (n := j + 6) (by omega),
    fibSumCount_eq_zero_of_lt_neg (m := 1) (n := j + 6) (by omega),
    fibSumCount_one_fib (by omega) le_rfl,
    fibSumCount_eq_zero_of_lt (m := 1) (n := j + 6) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := j + 6) (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega),
    fibSumCount_zero_ne (by omega), fibSumCount_zero_ne (by omega),
    fibSumCount_zero_ne (by omega)]
  omega

private lemma fibSumCount_four_fib_succ {n : ℕ} (hn : 8 ≤ n) :
    fibSumCount 4 n (Nat.fib (n + 1) : ℤ) = 24 * n + 124 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 8 = (k + 7) + 1 by omega]
  have h := fibSumCount_four_fib_succ_step (k := k + 7) (by omega)
    (fibSumCount_three_fib_self (by omega))
  simp only [Nat.add_assoc, Nat.reduceAdd] at h ⊢
  omega

private lemma fibSumCount_five_six_zero : fibSumCount 5 6 0 = 10110 := by
  rw [fibSumCount_succ_left]
  have h6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [h6]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have hfib : Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧
      Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 := by decide
  rcases hfib with ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩
  rw [hf1, hf2, hf3, hf4, hf5, hf6]
  simp only [zero_sub, zero_add, fibSumCount_neg]
  rcases fibSumCount_four_six_values with ⟨_, h1, h2, h3, h5, h8, _⟩
  norm_num [h1, h2, h3, h5, h8]

private lemma fibSumCount_five_step_zero {n c4 c3 : ℕ} (hn : 6 ≤ n)
    (h4 : fibSumCount 4 n (Nat.fib (n + 1) : ℤ) = c4) (h3 : fibSumCount 3 n 0 = c3) :
    fibSumCount 5 (n + 1) 0 = fibSumCount 5 n 0 + 10 * c4 + 20 * c3 + 120 := by
  rw [fibSumCount_five_zero_succ_eq]
  have h3m := three_mul_fib_lt_two_mul_fib_succ (by omega : 4 ≤ n)
  have hlt := Nat.fib_lt_fib_succ (by omega : 2 ≤ n)
  have hpos : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
  rw [h4, fibSumCount_eq_zero_of_lt (m := 3) (n := n) (by omega), h3,
    fibSumCount_eq_zero_of_lt (m := 2) (n := n) (by omega),
    fibSumCount_two_fib_succ (n := n) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := n) (by omega),
    fibSumCount_eq_zero_of_lt (m := 1) (n := n) (by omega),
    fibSumCount_one_zero]
  omega

private lemma fibSumCount_five_seven_zero : fibSumCount 5 7 0 = 15070 := by
  have h4 : fibSumCount 4 6 (Nat.fib 7 : ℤ) = 340 := by
    have hf7 : (Nat.fib 7 : ℤ) = 13 := by decide
    rw [hf7]; exact fibSumCount_four_six_values.2.2.2.2.2.2
  have h := fibSumCount_five_step_zero (by omega : 6 ≤ 6) h4 (fibSumCount_three_zero (by omega))
  rw [fibSumCount_five_six_zero] at h
  omega

private lemma fibSumCount_five_eight_zero : fibSumCount 5 8 0 = 20030 := by
  have h47 : fibSumCount 4 7 (Nat.fib 8 : ℤ) = 316 := by
    have h3_6 : fibSumCount 3 6 (Nat.fib 6 : ℤ) = 63 := by
      have hf6 : (Nat.fib 6 : ℤ) = 8 := by decide
      rw [hf6]; exact fibSumCount_three_six_eight
    have hs := fibSumCount_four_fib_succ_step (k := 6) le_rfl h3_6
    omega
  have h := fibSumCount_five_step_zero (by omega : 6 ≤ 7) h47 (fibSumCount_three_zero (by omega))
  rw [fibSumCount_five_seven_zero] at h
  omega

private lemma fibSumCount_five_zero_succ {n : ℕ} (hn : 8 ≤ n) :
    fibSumCount 5 (n + 1) 0 = fibSumCount 5 n 0 + (480 * n + 1360) := by
  have h := fibSumCount_five_step_zero (by omega : 6 ≤ n)
    (fibSumCount_four_fib_succ hn) (fibSumCount_three_zero (by omega))
  omega

/-- Exact zero-sum $5$-tuple count: `fibSumCount 5 n 0 = 240 * n^2 + 1120 * n - 4290` for all
$n \ge 8$. -/
theorem fibSumCount_five_zero {n : ℕ} (hn : 8 ≤ n) :
    (fibSumCount 5 n 0 : ℤ) = 240 * (n : ℤ) ^ 2 + 1120 * (n : ℤ) - 4290 := by
  induction n, hn using Nat.le_induction with
  | base => rw [fibSumCount_five_eight_zero]; norm_num
  | succ k hk ih => rw [fibSumCount_five_zero_succ hk]; push_cast; rw [ih]; ring

/-! ### Example 1.3: Exact cumulants of Fibonacci lacunary sums -/

private lemma moment_lacunarySum_fib_one (n : ℕ) :
    moment (lacunarySum Nat.fib n) 1 (uniformMeasure 0 1) = 0 := by
  rw [moment_lacunarySum_fib, fibSumCount_one_zero]; simp

private lemma moment_lacunarySum_fib_two {n : ℕ} (hn : 2 ≤ n) :
    moment (lacunarySum Nat.fib n) 2 (uniformMeasure 0 1) = (n : ℝ) / 2 + 1 := by
  rw [moment_lacunarySum_fib, fibSumCount_two_zero hn]; push_cast; ring

private lemma moment_lacunarySum_fib_three {n : ℕ} (hn : 4 ≤ n) :
    moment (lacunarySum Nat.fib n) 3 (uniformMeasure 0 1) = 3 * (n : ℝ) / 2 := by
  rw [moment_lacunarySum_fib, fibSumCount_three_zero hn]; push_cast; ring

/-- First cumulant of the Fibonacci lacunary sum: $\kappa_1(S_n) = 0$ for every
$n \in \mathbb{N}$. -/
theorem cumulant_lacunarySum_fib_one (n : ℕ) :
    cumulant (lacunarySum Nat.fib n) 1 (uniformMeasure 0 1) = 0 := by
  rw [cumulant_one_eq_moment (zero_mem_interior_integrableExpSet_lacunarySum Nat.fib n),
    moment_lacunarySum_fib_one]

/-- Second cumulant of the Fibonacci lacunary sum: $\kappa_2(S_n) = n/2 + 1$ for all $n \ge 2$. -/
theorem cumulant_lacunarySum_fib_two {n : ℕ} (hn : 2 ≤ n) :
    cumulant (lacunarySum Nat.fib n) 2 (uniformMeasure 0 1) = (n : ℝ) / 2 + 1 := by
  rw [cumulant_two_eq_moment (zero_mem_interior_integrableExpSet_lacunarySum Nat.fib n),
    moment_lacunarySum_fib_one, moment_lacunarySum_fib_two hn]
  ring

/-- Third cumulant of the Fibonacci lacunary sum: $\kappa_3(S_n) = 3n/2$ for all $n \ge 4$. -/
theorem cumulant_lacunarySum_fib_three {n : ℕ} (hn : 4 ≤ n) :
    cumulant (lacunarySum Nat.fib n) 3 (uniformMeasure 0 1) = 3 * (n : ℝ) / 2 := by
  rw [cumulant_three_eq_moment (zero_mem_interior_integrableExpSet_lacunarySum Nat.fib n),
    moment_lacunarySum_fib_one, moment_lacunarySum_fib_three hn]
  ring

/-- Asymptotic linear slope of the third Fibonacci cumulant:
$\kappa_3(S_n) / n \to 3/2$ as $n \to \infty$. -/
theorem tendsto_cumulant_lacunarySum_fib_three_div :
    Tendsto
      (fun n : ℕ ↦ cumulant (lacunarySum Nat.fib n) 3 (uniformMeasure 0 1) / (n : ℝ))
      atTop (𝓝 (3 / 2 : ℝ)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      cumulant (lacunarySum Nat.fib n) 3 (uniformMeasure 0 1) / (n : ℝ) = (3 / 2 : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [cumulant_lacunarySum_fib_three hn]
    field_simp [hn0]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Contrast with the independent model: the limiting third-cumulant slope $3/2$ for the
Fibonacci lacunary sum differs from the independent-model third cumulant
$\widetilde{\kappa}_3 = 0$. -/
theorem cumulant_lacunarySum_fib_three_slope_ne_indep :
    Tendsto
      (fun n : ℕ ↦ cumulant (lacunarySum Nat.fib n) 3 (uniformMeasure 0 1) / (n : ℝ))
      atTop (𝓝 (3 / 2 : ℝ)) ∧ (3 / 2 : ℝ) ≠ indepModelCumulant 3 := by
  refine ⟨tendsto_cumulant_lacunarySum_fib_three_div, ?_⟩
  rw [indepModelCumulant_odd (by decide : Odd 3)]
  norm_num

/-- Fourth cumulant of the Fibonacci lacunary sum: $\kappa_4(S_n) = (45n - 106)/8$ for all
$n \ge 6$. -/
theorem cumulant_lacunarySum_fib_four {n : ℕ} (hn : 6 ≤ n) :
    cumulant (lacunarySum Nat.fib n) 4 (uniformMeasure 0 1) = (45 * (n : ℝ) - 106) / 8 := by
  have hX := zero_mem_interior_integrableExpSet_lacunarySum Nat.fib n
  have hm4 : moment (lacunarySum Nat.fib n) 4 (uniformMeasure 0 1) =
      (12 * (n : ℝ) ^ 2 + 138 * (n : ℝ) - 164) / 16 := by
    rw [moment_lacunarySum_fib]
    have h4 : (fibSumCount 4 n 0 : ℝ) = 12 * (n : ℝ) ^ 2 + 138 * (n : ℝ) - 164 := by
      exact_mod_cast fibSumCount_four_zero hn
    rw [h4]
    norm_num
  rw [PaperLib.ProbabilityTheory.cumulant_four_eq_moment_of_mean_zero hX
      (moment_lacunarySum_fib_one n),
    moment_lacunarySum_fib_two (by omega), hm4]
  ring

/-- Fifth cumulant of the Fibonacci lacunary sum: $\kappa_5(S_n) = 20n - 2145/16$ for all
$n \ge 8$. -/
theorem cumulant_lacunarySum_fib_five {n : ℕ} (hn : 8 ≤ n) :
    cumulant (lacunarySum Nat.fib n) 5 (uniformMeasure 0 1) = 20 * (n : ℝ) - 2145 / 16 := by
  have hX := zero_mem_interior_integrableExpSet_lacunarySum Nat.fib n
  have hm5 : moment (lacunarySum Nat.fib n) 5 (uniformMeasure 0 1) =
      (240 * (n : ℝ) ^ 2 + 1120 * (n : ℝ) - 4290) / 32 := by
    rw [moment_lacunarySum_fib]
    have h5 : (fibSumCount 5 n 0 : ℝ) = 240 * (n : ℝ) ^ 2 + 1120 * (n : ℝ) - 4290 := by
      exact_mod_cast fibSumCount_five_zero hn
    rw [h5]
    norm_num
  rw [PaperLib.ProbabilityTheory.cumulant_five_eq_moment_of_mean_zero hX
      (moment_lacunarySum_fib_one n),
    moment_lacunarySum_fib_two (by omega), moment_lacunarySum_fib_three (by omega), hm5]
  ring

/-! ### Nonzero third-cumulant slope for $a_k = 2^k$ -/

private lemma pow2_add_pow2_eq_pow2_iff {a b c : ℕ} :
    2 ^ a + 2 ^ b = 2 ^ c ↔ a = b ∧ c = a + 1 := by
  constructor
  · intro h
    have hpow_lt : ∀ {x y z : ℕ}, x < y → 2 ^ x + 2 ^ y ≠ 2 ^ z := by
      intro x y z hxy heq
      have h1 : 2 ^ y < 2 ^ x + 2 ^ y := by
        have hpos : 0 < 2 ^ x := by positivity
        omega
      have h2 : 2 ^ x + 2 ^ y < 2 ^ (y + 1) := by
        have hx : 2 ^ x < 2 ^ y := Nat.pow_lt_pow_right (by omega) hxy
        rw [pow_succ]; omega
      have hz1 : y < z := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (heq ▸ h1)
      have hz2 : z < y + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (heq ▸ h2)
      omega
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact (hpow_lt hab h).elim
    · have h2 : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ]; ring
      rw [h2] at h
      exact ⟨rfl, (Nat.pow_right_injective (by omega : 2 ≤ 2) h).symm⟩
    · exact (hpow_lt hab (by rw [add_comm]; exact h)).elim
  · rintro ⟨rfl, rfl⟩
    rw [pow_succ]
    ring

private lemma card_two_pow_triple_eq (n : ℕ) (hn : 1 ≤ n) :
    ((Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc 1 n) ×ˢ
        (Finset.univ : Finset (Fin 3 → Bool))).filter
      (fun T ↦ ∑ r : Fin 3, (if T.2 r then (1 : ℤ) else -1) * ((2 ^ T.1 r : ℕ) : ℤ) = 0)).card =
      6 * (n - 1) := by
  let S := Finset.Icc 1 n
  let U := Fintype.piFinset (fun _ : Fin 3 ↦ S) ×ˢ (Finset.univ : Finset (Fin 3 → Bool))
  let P : (Fin 3 → ℕ) × (Fin 3 → Bool) → Prop := fun T ↦
    ∑ r : Fin 3, (if T.2 r then (1 : ℤ) else -1) * ((2 ^ T.1 r : ℕ) : ℤ) = 0
  have hsplit : (U.filter P).card =
      ∑ ε : Fin 3 → Bool, ((Fintype.piFinset (fun _ : Fin 3 ↦ S)).filter
        (fun k ↦ ∑ r : Fin 3, (if ε r then (1 : ℤ) else -1) * ((2 ^ k r : ℕ) : ℤ) = 0)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [Finset.card_filter]
  have hpair (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      {ε : Fin 3 → Bool} (hεi : ε i = true) (hεj : ε j = true) (hεk : ε k = false) :
      ((Fintype.piFinset (fun _ : Fin 3 ↦ S)).filter
        (fun idx ↦ ∑ r : Fin 3,
          (if ε r then (1 : ℤ) else -1) * ((2 ^ idx r : ℕ) : ℤ) = 0)).card = n - 1 := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
      ext r; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp_all
    have hcard_Icc : (Finset.Icc 1 (n - 1)).card = n - 1 := by
      rw [Nat.card_Icc]; omega
    rw [← hcard_Icc]
    refine Finset.card_bij (fun (idx : Fin 3 → ℕ) _ ↦ idx i) (fun idx hidx ↦ ?_)
      (fun idx₁ h₁ idx₂ h₂ heq ↦ ?_) (fun t ht ↦ ?_)
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, S] at hidx ⊢
      have hsum := hidx.2
      rw [huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
        Finset.sum_singleton, hεi, hεj, hεk] at hsum
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hsum
      have hnat : 2 ^ idx i + 2 ^ idx j = 2 ^ idx k := by omega
      obtain ⟨_, hk_eq⟩ := pow2_add_pow2_eq_pow2_iff.mp hnat
      have hle := (hidx.1 k).2
      have h1 := (hidx.1 i).1
      exact ⟨h1, by omega⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset] at h₁ h₂
      have hsum₁ := h₁.2
      have hsum₂ := h₂.2
      rw [huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
        Finset.sum_singleton, hεi, hεj, hεk] at hsum₁ hsum₂
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hsum₁ hsum₂
      obtain ⟨h1j, h1k⟩ := pow2_add_pow2_eq_pow2_iff.mp
        (by omega : 2 ^ idx₁ i + 2 ^ idx₁ j = 2 ^ idx₁ k)
      obtain ⟨h2j, h2k⟩ := pow2_add_pow2_eq_pow2_iff.mp
        (by omega : 2 ^ idx₂ i + 2 ^ idx₂ j = 2 ^ idx₂ k)
      funext r
      have hr : r ∈ ({i, j, k} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ r
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact heq
      · rcases Finset.mem_insert.mp hr with rfl | hr
        · rw [← h1j, ← h2j, heq]
        · rw [Finset.mem_singleton.mp hr, h1k, h2k, heq]
    · simp only [Finset.mem_Icc] at ht
      refine ⟨fun r ↦ if r = k then t + 1 else t, ?_, ?_⟩
      · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, S]
        refine ⟨fun r ↦ by split_ifs <;> omega, ?_⟩
        rw [huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
          Finset.sum_singleton, hεi, hεj, hεk]
        simp only [hik, hjk, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
        have hp : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
        omega
      · simp [hik]
  have hneg (ε₁ ε₂ : Fin 3 → Bool) (hfl : ∀ r, ε₂ r = !ε₁ r) :
      ((Fintype.piFinset (fun _ : Fin 3 ↦ S)).filter
        (fun idx ↦ ∑ r : Fin 3,
          (if ε₂ r then (1 : ℤ) else -1) * ((2 ^ idx r : ℕ) : ℤ) = 0)).card =
      ((Fintype.piFinset (fun _ : Fin 3 ↦ S)).filter
        (fun idx ↦ ∑ r : Fin 3,
          (if ε₁ r then (1 : ℤ) else -1) * ((2 ^ idx r : ℕ) : ℤ) = 0)).card := by
    congr 1; ext idx; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    have hsum_neg :
        (∑ r : Fin 3, (if ε₂ r then (1 : ℤ) else -1) * ((2 ^ idx r : ℕ) : ℤ)) =
          -∑ r : Fin 3, (if ε₁ r then (1 : ℤ) else -1) * ((2 ^ idx r : ℕ) : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hfl r]; cases ε₁ r <;> simp
    rw [hsum_neg, neg_eq_zero]
  have hconst_zero : ∀ b : Bool,
      ((Fintype.piFinset (fun _ : Fin 3 ↦ S)).filter
        (fun idx ↦ ∑ r : Fin 3,
          (if b then (1 : ℤ) else -1) * ((2 ^ idx r : ℕ) : ℤ) = 0)).card = 0 := fun b ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro idx _ hsum
    have hpos : ∀ r : Fin 3, (0 : ℤ) < ((2 ^ idx r : ℕ) : ℤ) := fun r ↦ by positivity
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
      Fin.sum_univ_three] at hsum
    · linarith [hpos 0, hpos 1, hpos 2]
    · linarith [hpos 0, hpos 1, hpos 2]
  have h012 := hpair 0 1 2 (by decide) (by decide) (by decide)
    (ε := ![true, true, false]) rfl rfl rfl
  have h021 := hpair 0 2 1 (by decide) (by decide) (by decide)
    (ε := ![true, false, true]) rfl rfl rfl
  have h120 := hpair 1 2 0 (by decide) (by decide) (by decide)
    (ε := ![false, true, true]) rfl rfl rfl
  have h001 := (hneg ![true, true, false] ![false, false, true]
    (fun r ↦ by fin_cases r <;> rfl)).trans h012
  have h010 := (hneg ![true, false, true] ![false, true, false]
    (fun r ↦ by fin_cases r <;> rfl)).trans h021
  have h100 := (hneg ![false, true, true] ![true, false, false]
    (fun r ↦ by fin_cases r <;> rfl)).trans h120
  have hz0 := hconst_zero false
  have hz1 : ((Fintype.piFinset (fun _ : Fin 3 ↦ S)).filter
      (fun idx ↦ ∑ r : Fin 3,
        (if True then (1 : ℤ) else -1) * ((2 ^ idx r : ℕ) : ℤ) = 0)).card = 0 := by
    simpa using hconst_zero true
  have ht : (![true, true, true] : Fin 3 → Bool) = fun _ ↦ true := by ext r; fin_cases r <;> rfl
  have hf : (![false, false, false] : Fin 3 → Bool) = fun _ ↦ false := by ext r; fin_cases r <;> rfl
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun b ↦ ![b.1, b.2.1, b.2.2]
      invFun := fun ε ↦ (ε 0, ε 1, ε 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ε ↦ funext fun r ↦ by fin_cases r <;> rfl }
  rw [hsplit, ← Fintype.sum_equiv e _
    (fun ε ↦ ((Fintype.piFinset (fun _ : Fin 3 ↦ S)).filter
      (fun idx ↦ ∑ r : Fin 3,
        (if ε r then (1 : ℤ) else -1) * ((2 ^ idx r : ℕ) : ℤ) = 0)).card)
    (fun _ ↦ rfl)]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool, ht, hf]
  rw [hz1, h012, h021, h100, h010, h001, h120, hz0]
  omega

/-- Third cumulant for the geometric lacunary sum $a_k = 2^k$:
$\kappa_3(S_n) = \frac{3}{4} (n - 1)$ for all $n \ge 1$. -/
theorem cumulant_lacunarySum_two_pow_three {n : ℕ} (hn : 1 ≤ n) :
    cumulant (lacunarySum (fun k ↦ 2 ^ k) n) 3 (uniformMeasure 0 1) =
      3 * ((n : ℝ) - 1) / 4 := by
  have hm1 : moment (lacunarySum (fun k ↦ 2 ^ k) n) 1 (uniformMeasure 0 1) = 0 := by
    rw [moment_lacunarySum]
    have h0 : ((Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Icc 1 n) ×ˢ
        (Finset.univ : Finset (Fin 1 → Bool))).filter
        (fun T ↦ ∑ r : Fin 1, (if T.2 r then (1 : ℤ) else -1) *
          ((2 ^ T.1 r : ℕ) : ℤ) = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T _ hsum
      rw [Fin.sum_univ_one] at hsum
      have hpos : (0 : ℤ) < (2 ^ T.1 0 : ℤ) := by positivity
      cases T.2 0 <;> simp at hsum <;> omega
    rw [h0]; simp
  have hm3 : moment (lacunarySum (fun k ↦ 2 ^ k) n) 3 (uniformMeasure 0 1) =
      3 * ((n : ℝ) - 1) / 4 := by
    rw [moment_lacunarySum, card_two_pow_triple_eq n hn, Nat.cast_mul, Nat.cast_sub hn]
    norm_num
    ring
  rw [cumulant_three_eq_moment (zero_mem_interior_integrableExpSet_lacunarySum _ n), hm1, hm3]
  ring

/-- Contrast with the independent model for $a_k = 2^k$: the third-cumulant slope
$\kappa_3(S_n) / n \to 3 / 4 \ne 0 = \widetilde{\kappa}_3$. -/
theorem cumulant_lacunarySum_two_pow_three_slope_ne_indep :
    Tendsto
      (fun n : ℕ ↦ cumulant (lacunarySum (fun k ↦ 2 ^ k) n) 3 (uniformMeasure 0 1) / (n : ℝ))
      atTop (𝓝 (3 / 4 : ℝ)) ∧ (3 / 4 : ℝ) ≠ indepModelCumulant 3 := by
  refine ⟨?_, ?_⟩
  · have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ (3 : ℝ) / 4 - (3 / 4) * (n : ℝ)⁻¹) atTop (𝓝 (3 / 4 : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [cumulant_lacunarySum_two_pow_three hn]
    field_simp [hn0]
  · rw [indepModelCumulant_odd (by decide : Odd 3)]
    norm_num

end Papers.arxiv_2512_15501
