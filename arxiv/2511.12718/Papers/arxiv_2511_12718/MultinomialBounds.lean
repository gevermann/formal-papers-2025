module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Fogel, Meir Feder, "Leave-One-Out
   Learning with Log-Loss", arXiv:2511.12718 (v1), https://arxiv.org/abs/2511.12718v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12718.Defs
import Papers.arxiv_2511_12718.MultinomialEqualizer
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multinomial Leave-One-Out Minimax Lower Bound and Shrinkage Regret Expansion

Asymptotic lower and upper bounds for featureless multinomial leave-one-out learning under
logarithmic loss (`arXiv:2511.12718v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_12718.multinomialEpsRec`,
  `Papers.arxiv_2511_12718.exists_one_le_multinomialEpsRec`,
  `Papers.arxiv_2511_12718.multinomial_minimax_regret_lower_bound`: inductive slack recurrence
  and asymptotic converse $R^*_{\mathrm{loo}} \ge \frac{m-1}{N} + o(1/N)$ via empirical-count
  shells $E_k, V_k$, Kullback–Leibler variational bounds, and Jensen's inequality.
- `Papers.arxiv_2511_12718.modifiedAddOneRegretReal`,
  `Papers.arxiv_2511_12718.empiricalSupportCard`,
  `Papers.arxiv_2511_12718.modifiedAddOne_regret_support_isBigO`,
  `Papers.arxiv_2511_12718.modifiedAddOne_regret_full_support`,
  `Papers.arxiv_2511_12718.multinomial_minimax_regret_first_order`: support-aware $O(1/N^3)$
  Taylor expansion for the linear shrinkage add-$1$ estimator, $o(1/N^2)$ equalizer asymptotic on
  full-support count vectors, and exact first-order minimax characterization
  $R^*_{\mathrm{loo}} = \frac{m-1}{N} + o(1/N)$.
- `Papers.arxiv_2511_12718.not_modifiedAddOne_second_order_all_zero`: boundary zero-count
  counterexample at $m = 2$ showing why full support is needed at order $1/N^2$.

## Source correspondence

Corresponds to `arXiv:2511.12718v1`:
- `sections/Multinomial.tex` (`\label{theorem_multinomial_regret}`, lines 26–41) and
  `appendix_sections/multinomial.tex` (`\label{epsilon}`, lines 42–220):
  `multinomialEpsRec`, `exists_one_le_multinomialEpsRec`,
  `multinomial_minimax_regret_lower_bound`, `multinomial_minimax_regret_first_order`.
- `sections/Multinomial.tex` (`\label{theorem_add_1_regret}`, lines 45–57) and
  `appendix_sections/multinomial.tex` (lines 233–265):
  `modifiedAddOneRegretReal`, `modifiedAddOne_regret_support_isBigO`,
  `modifiedAddOne_regret_full_support`.

## Formalization Notes

Documented in `Papers/arxiv_2511_12718/README.md` (`## Formalization Notes`): the second-order
expansion of `\label{theorem_add_1_regret}` cancels $\theta_j / \theta_j$ across all $m$ alphabet
symbols, which requires $\vec{v}(j) \ge 1$ for every $j$; when $m - s(\vec{v})$ symbols have count
zero, an additional positive shift $\frac{m(m - s(\vec{v}))}{(N-1)^2}$ appears (verified by
`not_modifiedAddOne_second_order_all_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Asymptotics Convexity Filter Real Set
open scoped BigOperators Topology

/-! ### 1. Finiteness and Basic Bounds for Multinomial Minimax Regret -/

/-- All-zeros empirical count vector $(N, 0, \dots, 0)$ placing total count $N$ on symbol $0$. -/
def allZeroCountVec {m : ℕ} (hm : 1 ≤ m) (N : ℕ) : EmpiricalCountVec m N :=
  ⟨fun j ↦ if j = ⟨0, hm⟩ then N else 0, by simp⟩

@[simp]
theorem allZeroCountVec_apply {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (j : Fin m) :
    (allZeroCountVec hm N).1 j = if j = ⟨0, hm⟩ then N else 0 := by rfl

private theorem ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private theorem multinomialLooRegret_eq_coe_sum {m N : ℕ} (hN : N ≠ 0)
    (v : EmpiricalCountVec m N) (q : MultinomialCountLearner m N)
    (hq : ∀ (j : Fin m) (hj : 1 ≤ v.1 j), 0 < (q (subUnitCount v j hj)).weights j) :
    multinomialLooRegret v q = (((∑ j : Fin m,
      if hj : 1 ≤ v.1 j then
        ((v.1 j : ℝ) / (N : ℝ)) *
          Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j)
      else (0 : ℝ)) : ℝ) : EReal) := by
  rw [multinomialLooRegret_eq_coe hN v q hq, ereal_coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [EReal.coe_mul, EReal.coe_div]
  · rfl

/-! ### 2. Slack Recurrence and Divergence -/

/-- Recursive slack sequence $\varepsilon_k$ governing the lower bound on average symbol-$0$
probability across empirical count shells $E_k$: $\varepsilon_0$ at $k = 0$ and
$\varepsilon_{k+1} = \varepsilon_0 + (k + 1) \frac{\varepsilon_k - \varepsilon_0 +
\varepsilon_k^2 / 2}{m + k}$. -/
def multinomialEpsRec (m : ℕ) (ε₀ : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | k + 1 => ε₀ + ((k : ℝ) + 1) *
      (multinomialEpsRec m ε₀ k - ε₀ + (multinomialEpsRec m ε₀ k) ^ 2 / 2) / ((m : ℝ) + (k : ℝ))

@[simp]
theorem multinomialEpsRec_zero (m : ℕ) (ε₀ : ℝ) :
    multinomialEpsRec m ε₀ 0 = ε₀ := by rfl

@[simp]
theorem multinomialEpsRec_succ (m : ℕ) (ε₀ : ℝ) (k : ℕ) :
    multinomialEpsRec m ε₀ (k + 1) =
      ε₀ + ((k : ℝ) + 1) *
        (multinomialEpsRec m ε₀ k - ε₀ + (multinomialEpsRec m ε₀ k) ^ 2 / 2) /
          ((m : ℝ) + (k : ℝ)) := by rfl

/-- Every term of `multinomialEpsRec m ε₀` is at least $\varepsilon_0$ when $1 \le m$. -/
theorem multinomialEpsRec_ge_init {m : ℕ} (hm : 1 ≤ m) (ε₀ : ℝ) (k : ℕ) :
    ε₀ ≤ multinomialEpsRec m ε₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multinomialEpsRec_succ]
    have hsub : 0 ≤ multinomialEpsRec m ε₀ k - ε₀ := sub_nonneg.mpr ih
    have hden : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; positivity
    have hfrac : 0 ≤ ((k : ℝ) + 1) *
        (multinomialEpsRec m ε₀ k - ε₀ + (multinomialEpsRec m ε₀ k) ^ 2 / 2) /
          ((m : ℝ) + (k : ℝ)) := by positivity
    linarith

/-- Exact algebraic identity relating step $k + 1$ of `multinomialEpsRec` to the linear-quadratic
Kullback–Leibler decrement. -/
private theorem multinomialEpsRec_step_identity {m : ℕ} (hm : 1 ≤ m) (ε₀ : ℝ) (k : ℕ) :
    ((m : ℝ) - 1 + ((k : ℝ) + 1)) * (1 - multinomialEpsRec m ε₀ (k + 1)) =
      ((m : ℝ) - 1) * (1 - ε₀) + ((k : ℝ) + 1) -
        ((k : ℝ) + 1) * (multinomialEpsRec m ε₀ k + (multinomialEpsRec m ε₀ k) ^ 2 / 2) := by
  have hden : ((m : ℝ) + (k : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; positivity
  rw [multinomialEpsRec_succ]; field_simp [hden]; ring

/-- For every alphabet size $m \ge 2$ and positive initial slack $\varepsilon_0 > 0$, the
sequence `multinomialEpsRec m ε₀` eventually reaches at least $1$. -/
theorem exists_one_le_multinomialEpsRec {m : ℕ} (hm : 2 ≤ m) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ K : ℕ, 1 ≤ multinomialEpsRec m ε₀ K := by
  by_contra hlt; push Not at hlt
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let K₀ : ℕ := Nat.ceil (4 * ((m : ℝ) - 1) / ε₀ ^ 2)
  let δ : ℝ := ε₀ ^ 2 / (4 * (m : ℝ))
  have hδ : 0 < δ := by positivity
  have hstep : ∀ k : ℕ, K₀ ≤ k →
      multinomialEpsRec m ε₀ k + δ ≤ multinomialEpsRec m ε₀ (k + 1) := fun k hk ↦ by
    have hge : ε₀ ≤ multinomialEpsRec m ε₀ k := multinomialEpsRec_ge_init hm1 ε₀ k
    have hle1 : multinomialEpsRec m ε₀ k < 1 := hlt k
    have hden : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by positivity
    have hdiff : ((m : ℝ) + (k : ℝ)) *
        (multinomialEpsRec m ε₀ (k + 1) - multinomialEpsRec m ε₀ k) =
        ((m : ℝ) - 1) * (ε₀ - multinomialEpsRec m ε₀ k) +
          ((k : ℝ) + 1) * ((multinomialEpsRec m ε₀ k) ^ 2 / 2) := by
      rw [multinomialEpsRec_succ]; field_simp [hden.ne']; ring
    have hsq : ε₀ ^ 2 ≤ (multinomialEpsRec m ε₀ k) ^ 2 := by nlinarith
    have hk_bound : 4 * ((m : ℝ) - 1) ≤ (k : ℝ) * ε₀ ^ 2 :=
      (div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk))
    have hm_sub : 0 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hnum : (((k : ℝ) + 1) * ε₀ ^ 2) / 4 ≤
        ((m : ℝ) - 1) * (ε₀ - multinomialEpsRec m ε₀ k) +
          ((k : ℝ) + 1) * ((multinomialEpsRec m ε₀ k) ^ 2 / 2) := by nlinarith
    have hratio : δ * ((m : ℝ) + (k : ℝ)) ≤ (((k : ℝ) + 1) * ε₀ ^ 2) / 4 := by
      dsimp only [δ]
      have : (m : ℝ) + (k : ℝ) ≤ (m : ℝ) * ((k : ℝ) + 1) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hm2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith
      calc ε₀ ^ 2 / (4 * (m : ℝ)) * ((m : ℝ) + (k : ℝ))
          ≤ ε₀ ^ 2 / (4 * (m : ℝ)) * ((m : ℝ) * ((k : ℝ) + 1)) := by gcongr
        _ = (((k : ℝ) + 1) * ε₀ ^ 2) / 4 := by field_simp [hm_pos.ne']
    nlinarith
  have hind : ∀ n : ℕ, ε₀ + (n : ℝ) * δ ≤ multinomialEpsRec m ε₀ (K₀ + n) := by
    intro n; induction n with
    | zero => simp [multinomialEpsRec_ge_init hm1 ε₀ K₀]
    | succ n ih =>
      have hs := hstep (K₀ + n) (Nat.le_add_right K₀ n)
      rw [← Nat.add_assoc, Nat.cast_succ]; linarith
  let n₁ : ℕ := Nat.ceil (1 / δ) + 1
  have hn₁ : 1 ≤ ε₀ + (n₁ : ℝ) * δ := by
    have h2 : 1 ≤ (n₁ : ℝ) * δ :=
      (div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))
    linarith
  linarith [hind n₁, hlt (K₀ + n₁)]

/-! ### 3. Asymptotic Minimax Lower Bound -/

private theorem hasDerivAt_log_quad {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 - y) + y + y ^ 2 / 2) (-(t ^ 2) / (1 - t)) t := by
  have h1t : (1 - t : ℝ) ≠ 0 := by linarith
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
  exact (((hsub.log h1t).add (hasDerivAt_id' t)).add hsq).congr_deriv (by field_simp [h1t]; ring)

private theorem antitoneOn_log_quad :
    AntitoneOn (fun y : ℝ ↦ Real.log (1 - y) + y + y ^ 2 / 2) (Set.Ioo (-1 : ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo (-1) 1)
    (fun t ht ↦ (hasDerivAt_log_quad ht.2).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hasDerivAt_log_quad (interior_subset ht).2).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have htD : t ∈ Set.Ioo (-1 : ℝ) 1 := interior_subset ht
  rw [(hasDerivAt_log_quad htD.2).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by linarith [htD.2])

private theorem log_one_sub_le_neg_sub_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  have hle := antitoneOn_log_quad (by simp : (0 : ℝ) ∈ Set.Ioo (-1) 1) ⟨by linarith, hx1⟩ hx0
  dsimp only at hle
  linarith [hle, (by simp : Real.log (1 - 0) + 0 + 0 ^ 2 / 2 = (0 : ℝ))]

private def allCountVecFinset (m n : ℕ) : Finset (EmpiricalCountVec m n) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (n + 1)).subtype fun f ↦ ∑ j : Fin m, f j = n

private theorem mem_allCountVecFinset {m n : ℕ} (v : EmpiricalCountVec m n) :
    v ∈ allCountVecFinset m n := by
  rw [allCountVecFinset, Finset.mem_subtype, Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_range]
  have hj := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (v.1 i)) (Finset.mem_univ j)
  omega

private def shellE {m : ℕ} (hm : 1 ≤ m) (N k : ℕ) : Finset (EmpiricalCountVec m (N - 1)) :=
  (allCountVecFinset m (N - 1)).filter fun e ↦ e.1 ⟨0, hm⟩ = N - 1 - k

private def shellV {m : ℕ} (hm : 1 ≤ m) (N k : ℕ) : Finset (EmpiricalCountVec m N) :=
  (allCountVecFinset m N).filter fun v ↦ v.1 ⟨0, hm⟩ = N - k

@[simp]
private theorem mem_shellE_iff {m N k : ℕ} (hm : 1 ≤ m) {e : EmpiricalCountVec m (N - 1)} :
    e ∈ shellE hm N k ↔ e.1 ⟨0, hm⟩ = N - 1 - k := by simp [shellE, mem_allCountVecFinset]

@[simp]
private theorem mem_shellV_iff {m N k : ℕ} (hm : 1 ≤ m) {v : EmpiricalCountVec m N} :
    v ∈ shellV hm N k ↔ v.1 ⟨0, hm⟩ = N - k := by simp [shellV, mem_allCountVecFinset]

private def liftCountVec {m N : ℕ} (hN : 1 ≤ N) (e : EmpiricalCountVec m (N - 1))
    (j : Fin m) : EmpiricalCountVec m N :=
  ⟨(addUnitCount e j).1, by rw [(addUnitCount e j).2]; omega⟩

@[simp]
private theorem liftCountVec_apply {m N : ℕ} (hN : 1 ≤ N) (e : EmpiricalCountVec m (N - 1))
    (j i : Fin m) :
    (liftCountVec hN e j).1 i = if i = j then e.1 i + 1 else e.1 i := by simp [liftCountVec]

private theorem subUnitCount_liftCountVec {m N : ℕ} (hN : 1 ≤ N)
    (e : EmpiricalCountVec m (N - 1)) (j : Fin m)
    (hj : 1 ≤ (liftCountVec hN e j).1 j := by simp) :
    subUnitCount (liftCountVec hN e j) j hj = e := by
  ext i; by_cases hij : i = j <;> simp [hij]

private theorem liftCountVec_subUnitCount {m N : ℕ} (hN : 1 ≤ N)
    (v : EmpiricalCountVec m N) (j : Fin m) (hj : 1 ≤ v.1 j) :
    liftCountVec hN (subUnitCount v j hj) j = v := by
  ext i; by_cases hij : i = j
  · subst hij; simp; omega
  · simp [hij]

private theorem shellE_nonempty {m N k : ℕ} (hm : 2 ≤ m) (hk : k ≤ N - 1) :
    (shellE (by omega : 1 ≤ m) N k).Nonempty := by
  let j₀ : Fin m := ⟨0, by omega⟩
  let j₁ : Fin m := ⟨1, hm⟩
  have hne : j₁ ≠ j₀ := fun h ↦ absurd (congrArg Fin.val h) (by simp [j₀, j₁])
  let f : Fin m → ℕ := fun i ↦ if i = j₀ then N - 1 - k else if i = j₁ then k else 0
  have hf_sum : ∑ i : Fin m, f i = N - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hj₁_mem : j₁ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
    rw [← Finset.add_sum_erase _ _ hj₁_mem, Finset.sum_eq_zero fun x hx ↦ by
      have hx1 : x ≠ j₁ := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [f, hx0, hx1]]
    simp only [f, ↓reduceIte, hne, add_zero]; omega
  exact ⟨⟨f, hf_sum⟩, by simp [f, j₀]⟩

private theorem sum_shellV_zero_eq {m N k : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hk : k ≤ N - 1)
    (g : EmpiricalCountVec m (N - 1) → ℝ) :
    (∑ v ∈ shellV hm N k,
      if hj : 1 ≤ v.1 ⟨0, hm⟩ then g (subUnitCount v ⟨0, hm⟩ hj) else 0) =
      ∑ e ∈ shellE hm N k, g e := by
  let j₀ : Fin m := ⟨0, hm⟩
  symm
  refine Finset.sum_bij (fun e _ ↦ liftCountVec hN e j₀) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_shellE_iff] at he; rw [mem_shellV_iff]
    change (liftCountVec hN e j₀).1 j₀ = N - k
    simp only [liftCountVec_apply, ↓reduceIte, j₀]; omega
  · intro e₁ _ e₂ _ h
    have hj1 : 1 ≤ (liftCountVec hN e₁ j₀).1 j₀ := by simp
    have hj2 : 1 ≤ (liftCountVec hN e₂ j₀).1 j₀ := by simp
    calc e₁ = subUnitCount (liftCountVec hN e₁ j₀) j₀ hj1 :=
            (subUnitCount_liftCountVec hN e₁ j₀ hj1).symm
      _ = subUnitCount (liftCountVec hN e₂ j₀) j₀ hj2 := by congr 1
      _ = e₂ := subUnitCount_liftCountVec hN e₂ j₀ hj2
  · intro v hv
    rw [mem_shellV_iff] at hv
    have hj : 1 ≤ v.1 j₀ := by change 1 ≤ v.1 ⟨0, hm⟩; omega
    refine ⟨subUnitCount v j₀ hj, ?_, liftCountVec_subUnitCount hN v j₀ hj⟩
    rw [mem_shellE_iff]; change (subUnitCount v j₀ hj).1 j₀ = N - 1 - k
    simp only [subUnitCount_apply, ↓reduceIte, j₀]; omega
  · intro e _
    have hj : 1 ≤ (liftCountVec hN e j₀).1 j₀ := by simp
    simp only [j₀, hj, ↓reduceDIte, subUnitCount_liftCountVec]

private theorem card_shellV_eq_card_shellE {m N k : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hk : k ≤ N - 1) :
    (shellV hm N k).card = (shellE hm N k).card := by
  have h := sum_shellV_zero_eq hm hN hk (fun _ ↦ (1 : ℝ))
  have hlhs : (∑ v ∈ shellV hm N k,
      if hj : 1 ≤ v.1 ⟨0, hm⟩ then (1 : ℝ) else 0) = ((shellV hm N k).card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro v hv; rw [mem_shellV_iff] at hv; have hj : 1 ≤ v.1 ⟨0, hm⟩ := by omega
      simp [hj]
  rw [hlhs, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private theorem sum_shellV_erase_zero_eq {m N k : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hk : k + 1 ≤ N) (F : EmpiricalCountVec m (N - 1) → Fin m → ℝ) :
    (∑ v ∈ shellV hm N (k + 1), ∑ j ∈ Finset.univ.erase ⟨0, hm⟩,
      if hj : 1 ≤ v.1 j then F (subUnitCount v j hj) j else 0) =
      ∑ e ∈ shellE hm N k, ∑ j ∈ Finset.univ.erase ⟨0, hm⟩, F e j := by
  let j₀ : Fin m := ⟨0, hm⟩
  rw [Finset.sum_comm, Finset.sum_comm (s := shellE hm N k)]
  refine Finset.sum_congr rfl fun j hj_mem ↦ ?_
  have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj_mem).1
  have hfilter : (∑ v ∈ shellV hm N (k + 1),
      if hj : 1 ≤ v.1 j then F (subUnitCount v j hj) j else 0) =
      ∑ v ∈ (shellV hm N (k + 1)).filter (fun v ↦ 1 ≤ v.1 j),
        if hj : 1 ≤ v.1 j then F (subUnitCount v j hj) j else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases hj : 1 ≤ v.1 j <;> simp [hj]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun e _ ↦ liftCountVec hN e j) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter, mem_shellV_iff]; rw [mem_shellE_iff] at he
    refine ⟨?_, by simp⟩
    change (liftCountVec hN e j).1 j₀ = N - (k + 1)
    rw [liftCountVec_apply, ite_eq_right_iff.mpr fun h0 ↦ (hjne h0.symm).elim]
    change e.1 ⟨0, hm⟩ = N - (k + 1); omega
  · intro e₁ _ e₂ _ h
    have hj1 : 1 ≤ (liftCountVec hN e₁ j).1 j := by simp
    have hj2 : 1 ≤ (liftCountVec hN e₂ j).1 j := by simp
    calc e₁ = subUnitCount (liftCountVec hN e₁ j) j hj1 :=
            (subUnitCount_liftCountVec hN e₁ j hj1).symm
      _ = subUnitCount (liftCountVec hN e₂ j) j hj2 := by congr 1
      _ = e₂ := subUnitCount_liftCountVec hN e₂ j hj2
  · intro v hv
    rw [Finset.mem_filter, mem_shellV_iff] at hv
    refine ⟨subUnitCount v j hv.2, ?_, liftCountVec_subUnitCount hN v j hv.2⟩
    rw [mem_shellE_iff]; change (subUnitCount v j hv.2).1 j₀ = N - 1 - k
    rw [subUnitCount_apply, ite_eq_right_iff.mpr fun h0 ↦ (hjne h0.symm).elim]
    change v.1 ⟨0, hm⟩ = N - 1 - k; omega
  · intro e _
    have hj1 : 1 ≤ (liftCountVec hN e j).1 j := by simp
    simp only [hj1, ↓reduceDIte, subUnitCount_liftCountVec]

private theorem sum_erase_zero_add_one_eq {m N k : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hk : k + 1 ≤ N)
    {e : EmpiricalCountVec m (N - 1)} (he : e ∈ shellE hm N k) :
    (∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ((e.1 j : ℝ) + 1)) = (m : ℝ) - 1 + (k : ℝ) := by
  let j₀ : Fin m := ⟨0, hm⟩
  rw [mem_shellE_iff] at he
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.univ.erase j₀).card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    linarith
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
  have he2 : (∑ x : Fin m, (e.1 x : ℝ)) = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast e.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at he2
  have ha1 : ((N - 1 - k : ℕ) : ℝ) + (k : ℝ) = ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : k ≤ N - 1)
  have he0 : (e.1 j₀ : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
    change (e.1 ⟨0, hm⟩ : ℝ) = (N : ℝ) - 1 - (k : ℝ); rw [he]; linarith
  dsimp only [j₀] at hcard he2 he0; linarith

private theorem mul_card_shellV_succ_eq {m N k : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hk : k + 1 ≤ N) :
    ((k : ℝ) + 1) * ((shellV hm N (k + 1)).card : ℝ) =
      ((m : ℝ) - 1 + (k : ℝ)) * ((shellE hm N k).card : ℝ) := by
  let j₀ : Fin m := ⟨0, hm⟩
  have hbij := sum_shellV_erase_zero_eq hm hN hk (fun e j ↦ (e.1 j : ℝ) + 1)
  have hlhs : (∑ v ∈ shellV hm N (k + 1), ∑ j ∈ Finset.univ.erase j₀,
      if hj : 1 ≤ v.1 j then ((subUnitCount v j hj).1 j : ℝ) + 1 else 0) =
      ((k : ℝ) + 1) * ((shellV hm N (k + 1)).card : ℝ) := by
    have hinner : ∀ v ∈ shellV hm N (k + 1),
        (∑ j ∈ Finset.univ.erase j₀,
          if hj : 1 ≤ v.1 j then ((subUnitCount v j hj).1 j : ℝ) + 1 else 0) = (k : ℝ) + 1 := by
      intro v hv; rw [mem_shellV_iff] at hv
      have hterm : ∀ j ∈ Finset.univ.erase j₀,
          (if hj : 1 ≤ v.1 j then ((subUnitCount v j hj).1 j : ℝ) + 1 else 0) = (v.1 j : ℝ) := by
        intro j _; split_ifs with hj
        · simp only [subUnitCount_apply, ↓reduceIte]; exact_mod_cast Nat.sub_add_cancel hj
        · have h0 : v.1 j = 0 := by omega
          simp [h0]
      rw [Finset.sum_congr rfl hterm]
      have hv2 : (∑ x : Fin m, (v.1 x : ℝ)) = (N : ℝ) := by exact_mod_cast v.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hv2
      have hk_sub : ((N - (k + 1) : ℕ) : ℝ) + ((k : ℝ) + 1) = (N : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hk
      have hv0 : (v.1 j₀ : ℝ) = (N : ℝ) - ((k : ℝ) + 1) := by
        change (v.1 ⟨0, hm⟩ : ℝ) = (N : ℝ) - ((k : ℝ) + 1); rw [hv]; linarith
      linarith
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; ring
  have hrhs : (∑ e ∈ shellE hm N k, ∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ((e.1 j : ℝ) + 1)) =
      ((m : ℝ) - 1 + (k : ℝ)) * ((shellE hm N k).card : ℝ) := by
    rw [Finset.sum_congr rfl fun e he ↦ sum_erase_zero_add_one_eq hm hN hk he,
      Finset.sum_const, nsmul_eq_mul]; ring
  dsimp only [j₀] at hlhs; linarith [hbij, hlhs, hrhs]

private theorem weights_pos_of_worstRegret_le_coe {m N : ℕ} (hN : 1 ≤ N)
    {q : MultinomialCountLearner m N} {B : ℝ}
    (hB : multinomialWorstRegret m N q ≤ (B : EReal))
    (e : EmpiricalCountVec m (N - 1)) (j : Fin m) :
    0 < (q e).weights j := by
  refine lt_of_le_of_ne ((q e).weights_nonneg j) fun hzero ↦ ?_
  let v := liftCountVec hN e j
  have hj : 1 ≤ v.1 j := by simp [v]
  have hsub : subUnitCount v j hj = e := subUnitCount_liftCountVec hN e j hj
  have htop : multinomialLooRegret v q = ⊤ :=
    multinomialLooRegret_eq_top (by omega) v q ⟨j, hj, by rw [hsub]; exact hzero.symm⟩
  rw [multinomialWorstRegret_def] at hB
  have hle := (le_iSup (fun w ↦ multinomialLooRegret w q) v).trans hB
  rw [htop] at hle
  exact EReal.coe_ne_top B (top_le_iff.mp hle)

private theorem regret_sum_le_of_worstRegret_le_coe {m N : ℕ} (hN : 1 ≤ N)
    {q : MultinomialCountLearner m N} {B : ℝ}
    (hB : multinomialWorstRegret m N q ≤ (B : EReal)) (v : EmpiricalCountVec m N) :
    (∑ j : Fin m, if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) *
      Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j) else 0) ≤ B := by
  have hq_pos : ∀ (j : Fin m) (hj : 1 ≤ v.1 j), 0 < (q (subUnitCount v j hj)).weights j :=
    fun j hj ↦ weights_pos_of_worstRegret_le_coe hN hB (subUnitCount v j hj) j
  rw [multinomialWorstRegret_def] at hB
  have hle := (le_iSup (fun w ↦ multinomialLooRegret w q) v).trans hB
  rwa [multinomialLooRegret_eq_coe_sum (by omega) v q hq_pos, EReal.coe_le_coe_iff] at hle

private theorem shellE_zero_avg_ge {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {q : MultinomialCountLearner m N}
    (hq : multinomialWorstRegret m N q ≤ ((((m : ℝ) - 1) * (1 - 2 * ε₀) / (N : ℝ) : ℝ) : EReal)) :
    1 - ((m : ℝ) - 1 + ((0 : ℕ) : ℝ)) * (1 - multinomialEpsRec m ε₀ 0) / (N : ℝ) ≤
      (∑ e ∈ shellE (by omega : 1 ≤ m) N 0, (q e).weights ⟨0, by omega⟩) /
        ((shellE (by omega : 1 ≤ m) N 0).card : ℝ) := by
  let hm1 : 1 ≤ m := by omega
  let j₀ : Fin m := ⟨0, hm1⟩
  have hcard_pos : (0 : ℝ) < ((shellE hm1 N 0).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (shellE_nonempty hm (Nat.zero_le _)))
  have hpt : ∀ e ∈ shellE hm1 N 0,
      1 - ((m : ℝ) - 1) * (1 - ε₀) / (N : ℝ) ≤ (q e).weights j₀ := by
    intro e he; rw [mem_shellE_iff] at he
    let v := liftCountVec hN e j₀
    have hv0 : v.1 j₀ = N := by
      change (liftCountVec hN e j₀).1 j₀ = N
      simp only [liftCountVec_apply, ↓reduceIte, j₀]; omega
    have hreg := regret_sum_le_of_worstRegret_le_coe hN hq v
    have hj₀ : 1 ≤ v.1 j₀ := by omega
    have hrest : ∑ j ∈ Finset.univ.erase j₀, (if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) *
        Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj_mem ↦ ?_
      have hv_tot := v.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hv0] at hv_tot
      have hj_le := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (v.1 x)) hj_mem
      have hj0_val : v.1 j = 0 := by omega
      simp [hj0_val]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hrest, add_zero] at hreg
    simp only [hj₀, ↓reduceDIte] at hreg
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [subUnitCount_liftCountVec hN e j₀ hj₀, hv0, div_self hN_pos.ne', one_mul] at hreg
    have hw_pos : 0 < (q e).weights j₀ := weights_pos_of_worstRegret_le_coe hN hq e j₀
    rw [Real.log_div one_ne_zero hw_pos.ne', Real.log_one, zero_sub] at hreg
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hslack :
        ((m : ℝ) - 1) * (1 - 2 * ε₀) / (N : ℝ) ≤ ((m : ℝ) - 1) * (1 - ε₀) / (N : ℝ) := by
      gcongr; nlinarith
    have hexp := Real.add_one_le_exp (Real.log ((q e).weights j₀))
    rw [Real.exp_log hw_pos] at hexp; linarith
  have hsum_ge : ((shellE hm1 N 0).card : ℝ) * (1 - ((m : ℝ) - 1) * (1 - ε₀) / (N : ℝ)) ≤
      ∑ e ∈ shellE hm1 N 0, (q e).weights j₀ := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum (shellE hm1 N 0) _ _ hpt
  rw [Nat.cast_zero, multinomialEpsRec_zero, add_zero, le_div_iff₀ hcard_pos]; linarith

private theorem shellE_succ_neg_log_avg_le {m N k : ℕ} (hm : 2 ≤ m) (hkN : k + 2 ≤ N)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hεk : multinomialEpsRec m ε₀ k < 1)
    {q : MultinomialCountLearner m N}
    (hq : multinomialWorstRegret m N q ≤ ((((m : ℝ) - 1) * (1 - 2 * ε₀) / (N : ℝ) : ℝ) : EReal))
    (hih : 1 - ((m : ℝ) - 1 + (k : ℝ)) * (1 - multinomialEpsRec m ε₀ k) / (N : ℝ) ≤
      (∑ e ∈ shellE (by omega : 1 ≤ m) N k, (q e).weights ⟨0, by omega⟩) /
        ((shellE (by omega : 1 ≤ m) N k).card : ℝ)) :
    (-(∑ e ∈ shellE (by omega : 1 ≤ m) N (k + 1), Real.log ((q e).weights ⟨0, by omega⟩))) /
      ((shellE (by omega : 1 ≤ m) N (k + 1)).card : ℝ) ≤
      (((m : ℝ) - 1 + ((k : ℝ) + 1)) * (1 - multinomialEpsRec m ε₀ (k + 1)) -
        ((m : ℝ) - 1) * ε₀) / ((N : ℝ) - ((k : ℝ) + 1)) := by
  let hm1 : 1 ≤ m := by omega
  let j₀ : Fin m := ⟨0, hm1⟩
  let εk := multinomialEpsRec m ε₀ k
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h1εk : 0 < 1 - εk := sub_pos.mpr hεk
  have hεk_nn : 0 ≤ εk := hε₀.le.trans (multinomialEpsRec_ge_init hm1 ε₀ k)
  let cEk : ℝ := ((shellE hm1 N k).card : ℝ)
  let cEk1 : ℝ := ((shellE hm1 N (k + 1)).card : ℝ)
  let cVk1 : ℝ := ((shellV hm1 N (k + 1)).card : ℝ)
  have hcEk_pos : 0 < cEk :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (shellE_nonempty hm (by omega)))
  have hcEk1_pos : 0 < cEk1 :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (shellE_nonempty hm (by omega)))
  have hcVE : cVk1 = cEk1 := by
    dsimp only [cVk1, cEk1]
    exact_mod_cast card_shellV_eq_card_shellE hm1 hN1 (k := k + 1) (by omega)
  have hratio : ((k : ℝ) + 1) * cVk1 = ((m : ℝ) - 1 + (k : ℝ)) * cEk :=
    mul_card_shellV_succ_eq hm1 hN1 (by omega)
  have hcomp : ∑ e ∈ shellE hm1 N k, ∑ j ∈ Finset.univ.erase j₀, (q e).weights j ≤
      ((k : ℝ) + 1) * cVk1 * (1 - εk) / (N : ℝ) := by
    have htot_e : ∀ e : EmpiricalCountVec m (N - 1),
        ∑ j ∈ Finset.univ.erase j₀, (q e).weights j = 1 - (q e).weights j₀ := fun e ↦ by
      have ht : ∑ j : Fin m, (q e).weights j = 1 := by
        rw [← (q e).total, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at ht; linarith
    simp_rw [htot_e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hih' := (le_div_iff₀ hcEk_pos).mp hih
    have hrew : cEk - (1 - ((m : ℝ) - 1 + (k : ℝ)) * (1 - εk) / (N : ℝ)) * cEk =
        ((k : ℝ) + 1) * cVk1 * (1 - εk) / (N : ℝ) := by
      rw [show cEk - (1 - ((m : ℝ) - 1 + (k : ℝ)) * (1 - εk) / (N : ℝ)) * cEk =
        (((m : ℝ) - 1 + (k : ℝ)) * cEk) * (1 - εk) / (N : ℝ) by ring, ← hratio]
    linarith
  have hoff_kl : -(((k : ℝ) + 1) * cVk1 / (N : ℝ)) * Real.log (1 - εk) ≤
      ∑ v ∈ shellV hm1 N (k + 1), ∑ j ∈ Finset.univ.erase j₀,
        if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) *
          Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j) else 0 := by
    have hcongr_v : (∑ v ∈ shellV hm1 N (k + 1), ∑ j ∈ Finset.univ.erase j₀,
        if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) *
          Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j) else 0) =
      ∑ v ∈ shellV hm1 N (k + 1), ∑ j ∈ Finset.univ.erase ⟨0, hm1⟩,
        if hj : 1 ≤ v.1 j then ((((subUnitCount v j hj).1 j : ℝ) + 1) / (N : ℝ)) *
          Real.log (((((subUnitCount v j hj).1 j : ℝ) + 1) / (N : ℝ)) /
            (q (subUnitCount v j hj)).weights j) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · have hcast : ((subUnitCount v j hj).1 j : ℝ) + 1 = (v.1 j : ℝ) := by
          simp only [subUnitCount_apply, ↓reduceIte]; exact_mod_cast Nat.sub_add_cancel hj
        rw [hcast]
      · rfl
    rw [hcongr_v, sum_shellV_erase_zero_eq hm1 hN1 (by omega)
      (fun e j ↦ (((e.1 j : ℝ) + 1) / (N : ℝ)) *
        Real.log ((((e.1 j : ℝ) + 1) / (N : ℝ)) / (q e).weights j))]
    have hpt_kl : ∀ (e : EmpiricalCountVec m (N - 1)) (j : Fin m),
        -(((e.1 j : ℝ) + 1) / (N : ℝ)) * Real.log (1 - εk) + (((e.1 j : ℝ) + 1) / (N : ℝ)) -
          (q e).weights j / (1 - εk) ≤ (((e.1 j : ℝ) + 1) / (N : ℝ)) *
            Real.log ((((e.1 j : ℝ) + 1) / (N : ℝ)) / (q e).weights j) := fun e j ↦ by
      let a : ℝ := ((e.1 j : ℝ) + 1) / (N : ℝ)
      have ha : 0 < a := by positivity
      let w : ℝ := (q e).weights j
      have hw : 0 < w := weights_pos_of_worstRegret_le_coe hN1 hq e j
      let p : ℝ := a * (1 - εk)
      have hp : 0 < p := mul_pos ha h1εk
      have hlog_ub := Real.log_le_sub_one_of_pos (div_pos hw hp)
      have hlog_id : Real.log (a / w) = -Real.log (1 - εk) - Real.log (w / p) := by
        rw [Real.log_div ha.ne' hw.ne', Real.log_div hw.ne' hp.ne', Real.log_mul ha.ne' h1εk.ne']
        ring
      have hmul_id : a * (1 - w / p) = a - w / (1 - εk) := by
        dsimp only [p]; field_simp [ha.ne', h1εk.ne']
      have hmul_le :=
        mul_le_mul_of_nonneg_left (by linarith : 1 - w / p ≤ -Real.log (w / p)) ha.le
      rw [hlog_id]; linarith
    have hsum_lb := Finset.sum_le_sum fun e (_ : e ∈ shellE hm1 N k) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase j₀) ↦ hpt_kl e j
    have hsum_a : ∑ e ∈ shellE hm1 N k, ∑ j ∈ Finset.univ.erase j₀,
        (((e.1 j : ℝ) + 1) / (N : ℝ)) = ((k : ℝ) + 1) * cVk1 / (N : ℝ) := by
      simp_rw [← Finset.sum_div]
      have h1 : (∑ e ∈ shellE hm1 N k, ∑ j ∈ Finset.univ.erase ⟨0, hm1⟩, ((e.1 j : ℝ) + 1)) =
          ((k : ℝ) + 1) * cVk1 := by
        rw [Finset.sum_congr rfl fun e he ↦ sum_erase_zero_add_one_eq hm1 hN1 (by omega) he,
          Finset.sum_const, nsmul_eq_mul]
        dsimp only [cEk] at hratio; linarith [hratio]
      dsimp only [j₀]; rw [h1]
    have hsum_w : (∑ e ∈ shellE hm1 N k, ∑ j ∈ Finset.univ.erase j₀,
        (q e).weights j / (1 - εk)) ≤ ((k : ℝ) + 1) * cVk1 / (N : ℝ) := by
      simp_rw [← Finset.sum_div]; rw [div_le_iff₀ h1εk]
      linarith [hcomp, show ((k : ℝ) + 1) * cVk1 * (1 - εk) / (N : ℝ) =
        ((k : ℝ) + 1) * cVk1 / (N : ℝ) * (1 - εk) by ring]
    have hsplit : ∑ e ∈ shellE hm1 N k, ∑ j ∈ Finset.univ.erase j₀,
        (-(((e.1 j : ℝ) + 1) / (N : ℝ)) * Real.log (1 - εk) +
          (((e.1 j : ℝ) + 1) / (N : ℝ)) - (q e).weights j / (1 - εk)) =
        -(((k : ℝ) + 1) * cVk1 / (N : ℝ)) * Real.log (1 - εk) + ((k : ℝ) + 1) * cVk1 / (N : ℝ) -
          (∑ e ∈ shellE hm1 N k, ∑ j ∈ Finset.univ.erase j₀, (q e).weights j / (1 - εk)) := by
      have hlin : ∀ a w : ℝ, -a * Real.log (1 - εk) + a - w = a * (1 - Real.log (1 - εk)) - w :=
        fun _ _ ↦ by ring
      simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.sum_mul]; rw [hsum_a]
    dsimp only [j₀] at hsum_lb hsplit hsum_w; linarith [hsum_lb, hsplit, hsum_w]
  let r0 : ℝ := ((N : ℝ) - ((k : ℝ) + 1)) / (N : ℝ)
  have hNk_pos : 0 < (N : ℝ) - ((k : ℝ) + 1) := by
    have : (k : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hkN
    linarith
  have hr0_pos : 0 < r0 := div_pos hNk_pos hN_pos
  have hzero_part : (∑ v ∈ shellV hm1 N (k + 1),
      if hj : 1 ≤ v.1 j₀ then ((v.1 j₀ : ℝ) / (N : ℝ)) *
        Real.log (((v.1 j₀ : ℝ) / (N : ℝ)) / (q (subUnitCount v j₀ hj)).weights j₀) else 0) =
      r0 * (cEk1 * Real.log r0 - ∑ e ∈ shellE hm1 N (k + 1), Real.log ((q e).weights j₀)) := by
    have hcongr0 : (∑ v ∈ shellV hm1 N (k + 1),
        if hj : 1 ≤ v.1 j₀ then ((v.1 j₀ : ℝ) / (N : ℝ)) *
          Real.log (((v.1 j₀ : ℝ) / (N : ℝ)) / (q (subUnitCount v j₀ hj)).weights j₀) else 0) =
      ∑ v ∈ shellV hm1 N (k + 1), if hj : 1 ≤ v.1 ⟨0, hm1⟩ then
        r0 * Real.log (r0 / (q (subUnitCount v ⟨0, hm1⟩ hj)).weights j₀) else 0 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [mem_shellV_iff] at hv
      have hv0 : (v.1 j₀ : ℝ) = (N : ℝ) - ((k : ℝ) + 1) := by
        change (v.1 ⟨0, hm1⟩ : ℝ) = (N : ℝ) - ((k : ℝ) + 1); rw [hv]
        have : ((N - (k + 1) : ℕ) : ℝ) + ((k : ℝ) + 1) = (N : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : k + 1 ≤ N)
        linarith
      dsimp only [j₀] at hv0 ⊢
      split_ifs with hj
      · simp only [r0, hv0]
      · rfl
    rw [hcongr0, sum_shellV_zero_eq hm1 hN1 (k := k + 1) (by omega)
      (fun e ↦ r0 * Real.log (r0 / (q e).weights j₀))]
    have hlog_rw : ∀ e ∈ shellE hm1 N (k + 1), r0 * Real.log (r0 / (q e).weights j₀) =
        r0 * Real.log r0 - r0 * Real.log ((q e).weights j₀) := fun e _ ↦ by
      rw [Real.log_div hr0_pos.ne' (weights_pos_of_worstRegret_le_coe hN1 hq e j₀).ne']; ring
    rw [Finset.sum_congr rfl hlog_rw, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]; dsimp only [cEk1]; ring
  have htot_ub : (∑ v ∈ shellV hm1 N (k + 1), ∑ j : Fin m,
      if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) *
        Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j) else 0) ≤
      cVk1 * (((m : ℝ) - 1) * (1 - 2 * ε₀) / (N : ℝ)) := by
    simpa [cVk1, nsmul_eq_mul] using Finset.sum_le_card_nsmul (shellV hm1 N (k + 1)) _ _
      fun v _ ↦ regret_sum_le_of_worstRegret_le_coe hN1 hq v
  have hsplit_V : (∑ v ∈ shellV hm1 N (k + 1), ∑ j : Fin m,
      if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) *
        Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j) else 0) =
    (∑ v ∈ shellV hm1 N (k + 1), if hj : 1 ≤ v.1 j₀ then ((v.1 j₀ : ℝ) / (N : ℝ)) *
        Real.log (((v.1 j₀ : ℝ) / (N : ℝ)) / (q (subUnitCount v j₀ hj)).weights j₀) else 0) +
    (∑ v ∈ shellV hm1 N (k + 1), ∑ j ∈ Finset.univ.erase j₀,
      if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) *
        Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
  have hcomb : r0 * (cEk1 * Real.log r0 - ∑ e ∈ shellE hm1 N (k + 1), Real.log ((q e).weights j₀))
      ≤ cEk1 *
        ((((m : ℝ) - 1) * (1 - 2 * ε₀) + ((k : ℝ) + 1) * Real.log (1 - εk)) / (N : ℝ)) := by
    have hrew_rhs : cVk1 * (((m : ℝ) - 1) * (1 - 2 * ε₀) / (N : ℝ)) -
        (-(((k : ℝ) + 1) * cVk1 / (N : ℝ)) * Real.log (1 - εk)) =
        cEk1 *
          ((((m : ℝ) - 1) * (1 - 2 * ε₀) + ((k : ℝ) + 1) * Real.log (1 - εk)) / (N : ℝ)) := by
      rw [hcVE]; ring
    linarith [htot_ub, hsplit_V, hzero_part, hoff_kl, hrew_rhs]
  have hdiv_r0 : (-(∑ e ∈ shellE hm1 N (k + 1), Real.log ((q e).weights j₀))) / cEk1 ≤
      -Real.log r0 + (((m : ℝ) - 1) * (1 - 2 * ε₀) + ((k : ℝ) + 1) * Real.log (1 - εk)) /
        ((N : ℝ) - ((k : ℝ) + 1)) := by
    rw [div_le_iff₀ hcEk1_pos]
    have hmul_r0 : r0 * ((-(∑ e ∈ shellE hm1 N (k + 1), Real.log ((q e).weights j₀))) -
        (-Real.log r0 + (((m : ℝ) - 1) * (1 - 2 * ε₀) + ((k : ℝ) + 1) * Real.log (1 - εk)) /
          ((N : ℝ) - ((k : ℝ) + 1))) * cEk1) ≤ 0 := by
      have hid : r0 * ((-(∑ e ∈ shellE hm1 N (k + 1), Real.log ((q e).weights j₀))) -
          (-Real.log r0 + (((m : ℝ) - 1) * (1 - 2 * ε₀) + ((k : ℝ) + 1) * Real.log (1 - εk)) /
            ((N : ℝ) - ((k : ℝ) + 1))) * cEk1) =
          r0 * (cEk1 * Real.log r0 - ∑ e ∈ shellE hm1 N (k + 1), Real.log ((q e).weights j₀)) -
          cEk1 *
            ((((m : ℝ) - 1) * (1 - 2 * ε₀) + ((k : ℝ) + 1) * Real.log (1 - εk)) / (N : ℝ)) := by
        dsimp only [r0]; field_simp [hN_pos.ne', hNk_pos.ne']; ring
      linarith [hcomb, hid]
    have hnonpos : (-(∑ e ∈ shellE hm1 N (k + 1), Real.log ((q e).weights j₀))) -
        (-Real.log r0 + (((m : ℝ) - 1) * (1 - 2 * ε₀) + ((k : ℝ) + 1) * Real.log (1 - εk)) /
          ((N : ℝ) - ((k : ℝ) + 1))) * cEk1 ≤ 0 := by nlinarith
    linarith
  have hlog_r0 : -Real.log r0 ≤ ((k : ℝ) + 1) / ((N : ℝ) - ((k : ℝ) + 1)) := by
    have hinv : -Real.log r0 = Real.log ((N : ℝ) / ((N : ℝ) - ((k : ℝ) + 1))) := by
      dsimp only [r0]
      rw [Real.log_div hN_pos.ne' hNk_pos.ne', Real.log_div hNk_pos.ne' hN_pos.ne']; ring
    rw [hinv]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hN_pos hNk_pos)
    have h2 : (N : ℝ) / ((N : ℝ) - ((k : ℝ) + 1)) - 1 =
        ((k : ℝ) + 1) / ((N : ℝ) - ((k : ℝ) + 1)) := by field_simp [hNk_pos.ne']; ring
    linarith
  have hlog_εk : Real.log (1 - εk) ≤ -εk - εk ^ 2 / 2 :=
    log_one_sub_le_neg_sub_sq_div_two hεk_nn hεk
  have hnum_le : ((k : ℝ) + 1) + ((m : ℝ) - 1) * (1 - 2 * ε₀) +
      ((k : ℝ) + 1) * Real.log (1 - εk) ≤
      ((m : ℝ) - 1 + ((k : ℝ) + 1)) * (1 - multinomialEpsRec m ε₀ (k + 1)) -
        ((m : ℝ) - 1) * ε₀ := by
    have hid := multinomialEpsRec_step_identity hm1 ε₀ k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    nlinarith
  calc (-(∑ e ∈ shellE hm1 N (k + 1), Real.log ((q e).weights j₀))) / cEk1
      ≤ (((k : ℝ) + 1) + ((m : ℝ) - 1) * (1 - 2 * ε₀) +
          ((k : ℝ) + 1) * Real.log (1 - εk)) / ((N : ℝ) - ((k : ℝ) + 1)) := by
        linarith [show ((k : ℝ) + 1) / ((N : ℝ) - ((k : ℝ) + 1)) +
            (((m : ℝ) - 1) * (1 - 2 * ε₀) + ((k : ℝ) + 1) * Real.log (1 - εk)) /
              ((N : ℝ) - ((k : ℝ) + 1)) =
          (((k : ℝ) + 1) + ((m : ℝ) - 1) * (1 - 2 * ε₀) +
            ((k : ℝ) + 1) * Real.log (1 - εk)) / ((N : ℝ) - ((k : ℝ) + 1)) by ring]
    _ ≤ (((m : ℝ) - 1 + ((k : ℝ) + 1)) * (1 - multinomialEpsRec m ε₀ (k + 1)) -
          ((m : ℝ) - 1) * ε₀) / ((N : ℝ) - ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hnum_le hNk_pos.le

private theorem no_learner_below_multinomial_bound {m : ℕ} (hm : 2 ≤ m) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : MultinomialCountLearner m N,
      ((((m : ℝ) - 1) * (1 - 2 * ε₀) / (N : ℝ) : ℝ) : EReal) < multinomialWorstRegret m N q := by
  classical
  have hm1 : 1 ≤ m := by omega
  let j₀ : Fin m := ⟨0, hm1⟩
  have hex := exists_one_le_multinomialEpsRec hm hε₀
  let K : ℕ := Nat.find hex
  have hK_ge : 1 ≤ multinomialEpsRec m ε₀ K := Nat.find_spec hex
  have hK_pos : 1 ≤ K := by
    by_contra h0; have hK0 : K = 0 := by omega
    rw [hK0, multinomialEpsRec_zero] at hK_ge; linarith
  let k₀ : ℕ := K - 1
  have hk₀_succ : k₀ + 1 = K := by omega
  have hk_lt : ∀ k : ℕ, k ≤ k₀ → multinomialEpsRec m ε₀ k < 1 := fun k hk ↦
    not_le.mp (Nat.find_min hex (by omega))
  let N₀ : ℕ := max (K + 2)
    (Nat.ceil (((K : ℝ) * ((m : ℝ) + (K : ℝ))) / (((m : ℝ) - 1) * ε₀)) + 1)
  refine ⟨N₀, fun N hN q ↦ ?_⟩
  by_contra hle; push Not at hle
  have hN_ge_K2 : K + 2 ≤ N := (le_max_left _ _).trans hN
  have hN_large : ((K : ℝ) * ((m : ℝ) + (K : ℝ))) ≤ (N : ℝ) * (((m : ℝ) - 1) * ε₀) := by
    have hm_sub : 0 < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hreal : ((K : ℝ) * ((m : ℝ) + (K : ℝ))) / (((m : ℝ) - 1) * ε₀) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_right _ _).trans hN)))
    exact (div_le_iff₀ (mul_pos hm_sub hε₀)).mp hreal
  have hind : ∀ k : ℕ, k ≤ k₀ →
      1 - ((m : ℝ) - 1 + (k : ℝ)) * (1 - multinomialEpsRec m ε₀ k) / (N : ℝ) ≤
        (∑ e ∈ shellE hm1 N k, (q e).weights j₀) / ((shellE hm1 N k).card : ℝ) := by
    intro k hk
    induction k with
    | zero => exact shellE_zero_avg_ge hm (by omega) hε₀ hle
    | succ k ih =>
      have hk_prev : k ≤ k₀ := by omega
      have hstep :=
        shellE_succ_neg_log_avg_le hm (by omega) hε₀ (hk_lt k hk_prev) hle (ih hk_prev)
      have hε_succ_lt : multinomialEpsRec m ε₀ (k + 1) < 1 := hk_lt (k + 1) hk
      have hε_succ_nn : 0 ≤ multinomialEpsRec m ε₀ (k + 1) :=
        hε₀.le.trans (multinomialEpsRec_ge_init hm1 ε₀ (k + 1))
      have hNk_pos : 0 < (N : ℝ) - ((k : ℝ) + 1) := by
        have : (k : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (show k + 2 ≤ N by omega)
        linarith
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ N)
      have hfrac_le : (((m : ℝ) - 1 + ((k : ℝ) + 1)) * (1 - multinomialEpsRec m ε₀ (k + 1)) -
          ((m : ℝ) - 1) * ε₀) / ((N : ℝ) - ((k : ℝ) + 1)) ≤
          ((m : ℝ) - 1 + ((k : ℝ) + 1)) * (1 - multinomialEpsRec m ε₀ (k + 1)) / (N : ℝ) := by
        rw [div_le_div_iff₀ hNk_pos hN_pos]
        have hk1_le_K : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (show k + 1 ≤ K by omega)
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hk0_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hm0_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hp1 : ((k : ℝ) + 1) * ((m : ℝ) - 1 + ((k : ℝ) + 1)) ≤
            (K : ℝ) * ((m : ℝ) + (K : ℝ)) := by nlinarith
        have hp2 : (((k : ℝ) + 1) * ((m : ℝ) - 1 + ((k : ℝ) + 1))) *
            (1 - multinomialEpsRec m ε₀ (k + 1)) ≤
            ((k : ℝ) + 1) * ((m : ℝ) - 1 + ((k : ℝ) + 1)) :=
          mul_le_of_le_one_right (by nlinarith) (by linarith)
        nlinarith
      have hneg_log_le := hstep.trans hfrac_le
      have hcEk1_pos : (0 : ℝ) < ((shellE hm1 N (k + 1)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (shellE_nonempty hm (by omega)))
      have hpt_exp : ∀ e ∈ shellE hm1 N (k + 1),
          1 + Real.log ((q e).weights j₀) ≤ (q e).weights j₀ := fun e _ ↦ by
        have hw : 0 < (q e).weights j₀ := weights_pos_of_worstRegret_le_coe (by omega) hle e j₀
        have hexp := Real.add_one_le_exp (Real.log ((q e).weights j₀))
        rw [Real.exp_log hw] at hexp; linarith
      have hsum_exp : ((shellE hm1 N (k + 1)).card : ℝ) +
          ∑ e ∈ shellE hm1 N (k + 1), Real.log ((q e).weights j₀) ≤
          ∑ e ∈ shellE hm1 N (k + 1), (q e).weights j₀ := by
        simpa [Finset.sum_add_distrib] using Finset.sum_le_sum hpt_exp
      rw [Nat.cast_succ, le_div_iff₀ hcEk1_pos]
      linarith [(div_le_iff₀ hcEk1_pos).mp hneg_log_le]
  have hfinal := shellE_succ_neg_log_avg_le hm (by omega) hε₀ (hk_lt k₀ le_rfl) hle
    (hind k₀ le_rfl)
  rw [hk₀_succ] at hfinal
  have hNk_pos : 0 < (N : ℝ) - ((k₀ : ℝ) + 1) := by
    have : (k₀ : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (show k₀ + 2 ≤ N by omega)
    linarith
  have hrhs_neg : (((m : ℝ) - 1 + ((k₀ : ℝ) + 1)) * (1 - multinomialEpsRec m ε₀ K) -
      ((m : ℝ) - 1) * ε₀) / ((N : ℝ) - ((k₀ : ℝ) + 1)) < 0 := by
    refine div_neg_of_neg_of_pos ?_ hNk_pos
    have hm_gt : (1 : ℝ) < (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hmk_pos : 0 < (m : ℝ) - 1 + ((k₀ : ℝ) + 1) := by positivity
    nlinarith
  have hlhs_nonneg : 0 ≤ (-(∑ e ∈ shellE hm1 N K, Real.log ((q e).weights j₀))) /
      ((shellE hm1 N K).card : ℝ) := by
    have hc_pos : (0 : ℝ) < ((shellE hm1 N K).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (shellE_nonempty hm (by omega)))
    refine div_nonneg (neg_nonneg.mpr (Finset.sum_nonpos fun e _ ↦ ?_)) hc_pos.le
    exact Real.log_nonpos (weights_pos_of_worstRegret_le_coe (by omega) hle e j₀).le
      (stdSimplex_weights_le_one (q e) j₀)
  linarith

/-- Asymptotic minimax converse for featureless multinomial leave-one-out log-loss regret:
the positive shortfall of `multinomialMinimaxRegretReal m N` below $\frac{m - 1}{N}$ is
$o(1 / N)$ as $N \to \infty$. -/
theorem multinomial_minimax_regret_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    (fun N : ℕ ↦ max 0 (((m : ℝ) - 1) / (N : ℝ) - multinomialMinimaxRegretReal m N))
      =o[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hnn := multinomialMinimaxRegretReal_nonneg le_rfl hN
    rw [max_eq_left (by norm_num; exact hnn), norm_zero]; positivity
  · have hm_ge : 2 ≤ m := hm2
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hm_sub : 0 < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith
    let ε₀ : ℝ := min (1 / 4) (c / (4 * ((m : ℝ) - 1)))
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
    have hε₀_lt : ε₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨N₀, hN₀⟩ := no_learner_below_multinomial_bound hm_ge hε₀_pos hε₀_lt
    filter_upwards [Filter.eventually_ge_atTop (max 1 N₀)] with N hN
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hNN₀ : N₀ ≤ N := (le_max_right _ _).trans hN
    have hminimax_ge : (((m : ℝ) - 1) * (1 - 2 * ε₀) / (N : ℝ)) ≤
        multinomialMinimaxRegretReal m N := by
      rw [← EReal.coe_le_coe_iff, coe_multinomialMinimaxRegretReal hm hN1,
        multinomialMinimaxRegret_def]
      exact le_iInf fun q ↦ (hN₀ N hNN₀ q).le
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hdiff_le : ((m : ℝ) - 1) / (N : ℝ) - multinomialMinimaxRegretReal m N ≤
        c / (N : ℝ) := by
      have h2ε : 2 * ((m : ℝ) - 1) * ε₀ ≤ c := by
        have hle : ε₀ ≤ c / (4 * ((m : ℝ) - 1)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * ((m : ℝ) - 1) by positivity)
        have hcan : 4 * ((m : ℝ) - 1) * (c / (4 * ((m : ℝ) - 1))) = c := by
          field_simp [hm_sub.ne']
        linarith
      have hrew : ((m : ℝ) - 1) / (N : ℝ) - ((m : ℝ) - 1) * (1 - 2 * ε₀) / (N : ℝ) =
          (2 * ((m : ℝ) - 1) * ε₀) / (N : ℝ) := by ring
      linarith [div_le_div_of_nonneg_right h2ε hN_pos.le]
    rw [Real.norm_of_nonneg (le_max_left _ _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ)), max_le_iff]
    exact ⟨by positivity, by linarith [show c / (N : ℝ) = c * (1 / (N : ℝ)) by ring]⟩

/-- Equivalent remainder-witness formulation of the multinomial minimax lower bound: there exists
$r(N) = o(1 / N)$ such that $\frac{m - 1}{N} + r(N) \le R^*_{\mathrm{loo}}$ for all $N \ge 1$. -/
theorem exists_isLittleO_le_multinomialMinimaxRegretReal {m : ℕ} (hm : 1 ≤ m) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) ∧
      ∀ N : ℕ, 1 ≤ N → ((m : ℝ) - 1) / (N : ℝ) + r N ≤ multinomialMinimaxRegretReal m N := by
  refine ⟨fun N ↦ -max 0 (((m : ℝ) - 1) / (N : ℝ) - multinomialMinimaxRegretReal m N),
    (multinomial_minimax_regret_lower_bound hm).neg_left, fun N _ ↦ ?_⟩
  have hle : ((m : ℝ) - 1) / (N : ℝ) - multinomialMinimaxRegretReal m N ≤
      max 0 (((m : ℝ) - 1) / (N : ℝ) - multinomialMinimaxRegretReal m N) := le_max_right _ _
  linarith

/-! ### 4. Shrinkage Add-$1$ Expansion, First-Order Minimax Rate, and Zero-Count Counterexample -/

/-- Real-valued leave-one-out regret of the linear shrinkage estimator `modifiedAddOneLearner` on
an empirical count vector $\vec{v}$. -/
def modifiedAddOneRegretReal {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N)
    (v : EmpiricalCountVec m N) : ℝ :=
  (multinomialLooRegret v (modifiedAddOneLearner hm hN)).toReal

theorem modifiedAddOneRegretReal_def {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N)
    (v : EmpiricalCountVec m N) :
    modifiedAddOneRegretReal hm hN v =
      (multinomialLooRegret v (modifiedAddOneLearner hm hN)).toReal := by rfl

/-- Number of distinct alphabet symbols appearing at least once in an empirical count vector
$\vec{v}$. -/
def empiricalSupportCard {m N : ℕ} (v : EmpiricalCountVec m N) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ 1 ≤ v.1 j).card

@[simp]
theorem empiricalSupportCard_def {m N : ℕ} (v : EmpiricalCountVec m N) :
    empiricalSupportCard v = (Finset.univ.filter fun j : Fin m ↦ 1 ≤ v.1 j).card := by rfl

/-- Every coordinate of `modifiedAddOneLearner` is bounded below by $\frac{1}{N - 1} > 0$. -/
theorem modifiedAddOneLearner_weights_pos {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N)
    (e : EmpiricalCountVec m (N - 1)) (j : Fin m) :
    0 < (modifiedAddOneLearner hm hN e).weights j := by
  rw [modifiedAddOneLearner_weights_apply]
  have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ N - 1)
  have hle : (m : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ N - 1)
  have hfactor : 0 ≤ 1 - (m : ℝ) / ((N - 1 : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one hN1]; exact hle
  have he_nn : (0 : ℝ) ≤ (e.1 j : ℝ) := Nat.cast_nonneg _
  have hrew : (e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ) +
      (1 - (m : ℝ) * ((e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ))) / ((N - 1 : ℕ) : ℝ) =
      ((e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ)) * (1 - (m : ℝ) / ((N - 1 : ℕ) : ℝ)) +
        1 / ((N - 1 : ℕ) : ℝ) := by ring
  rw [hrew]
  positivity

/-- Coercing `modifiedAddOneRegretReal` to `EReal` recovers `multinomialLooRegret` of
`modifiedAddOneLearner`. -/
theorem coe_modifiedAddOneRegretReal {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N)
    (v : EmpiricalCountVec m N) :
    (modifiedAddOneRegretReal hm hN v : EReal) =
      multinomialLooRegret v (modifiedAddOneLearner hm hN) := by
  rw [modifiedAddOneRegretReal_def]
  have hN0 : N ≠ 0 := by omega
  have hq_pos : ∀ (j : Fin m) (hj : 1 ≤ v.1 j),
      0 < (modifiedAddOneLearner hm hN (subUnitCount v j hj)).weights j :=
    fun j hj ↦ modifiedAddOneLearner_weights_pos hm hN (subUnitCount v j hj) j
  rw [multinomialLooRegret_eq_coe_sum hN0 v _ hq_pos, EReal.toReal_coe]

private theorem modifiedAddOneRegretReal_eq_sum {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N)
    (v : EmpiricalCountVec m N) :
    modifiedAddOneRegretReal hm hN v = ∑ j : Fin m,
      if hj : 1 ≤ v.1 j then
        ((v.1 j : ℝ) / (N : ℝ)) * Real.log (((v.1 j : ℝ) / (N : ℝ)) /
          (modifiedAddOneLearner hm hN (subUnitCount v j hj)).weights j)
      else 0 := by
  have hN0 : N ≠ 0 := by omega
  have hq_pos : ∀ (j : Fin m) (hj : 1 ≤ v.1 j),
      0 < (modifiedAddOneLearner hm hN (subUnitCount v j hj)).weights j :=
    fun j hj ↦ modifiedAddOneLearner_weights_pos hm hN (subUnitCount v j hj) j
  rw [modifiedAddOneRegretReal_def, multinomialLooRegret_eq_coe_sum hN0 v _ hq_pos,
    EReal.toReal_coe]

private theorem abs_neg_log_one_sub_sub_quad_le_cube {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |-Real.log (1 - u) - (u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
  have hu_bounds : -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp hu
  let D : Set ℝ := Set.Ioo (-1 : ℝ) (2 / 3)
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / 2 - t ^ 3
  have hdg : ∀ t ∈ D, HasDerivAt g (t ^ 2 * (3 * t - 2) / (1 - t)) t := fun t ht ↦ by
    have h1t : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have hcube : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    have hnegf : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y) - y - y ^ 2 / 2)
        (t ^ 2 / (1 - t)) t := by
      convert (hasDerivAt_log_quad (by linarith [ht.2] : t < 1)).neg using 1
      · ext y; simp only [Pi.neg_apply]; ring
      · ring
    exact (hnegf.sub hcube).congr_deriv (by field_simp [h1t]; ring)
  have hanti_g : AntitoneOn g D := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo (-1) (2 / 3))
      (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have htD : t ∈ D := interior_subset ht
    rw [(hdg t htD).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith [htD.2])) (by linarith [htD.2])
  have h0I : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by simp
  have huI : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0D : (0 : ℝ) ∈ D := by simp [D]
  have huD : u ∈ D := ⟨by linarith, by linarith⟩
  have hf0 : Real.log (1 - 0) + 0 + 0 ^ 2 / 2 = (0 : ℝ) := by simp
  have hg0 : g 0 = 0 := by simp [g]
  rcases le_total 0 u with hu0 | hu0
  · have hfu := antitoneOn_log_quad h0I huI hu0
    have hgu := hanti_g h0D huD hu0
    dsimp only [g] at hfu hgu hg0
    rw [abs_of_nonneg hu0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hfu := antitoneOn_log_quad huI h0I hu0
    have hgu := hanti_g huD h0D hu0
    dsimp only [g] at hfu hgu hg0
    rw [show |u| ^ 3 = -(u ^ 3) by rw [abs_of_nonpos hu0]; ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform finite-sample support-aware second-order expansion of `modifiedAddOneRegretReal`:
for $N \ge 2m + 2$ and every empirical count vector $\vec{v}$, the remainder after subtracting
$\frac{m-1}{N} - \frac{(m-1)^2}{2(N-1)^2} + \frac{m(m - s(\vec{v}))}{(N-1)^2}$ is at most
$8(m^4 + m^3 + m) / N^3$. -/
theorem abs_modifiedAddOneRegretReal_sub_le {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m + 2 ≤ N)
    (v : EmpiricalCountVec m N) :
    |modifiedAddOneRegretReal hm (by omega) v -
      (((m : ℝ) - 1) / (N : ℝ) - ((m : ℝ) - 1) ^ 2 / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) +
        (m : ℝ) * ((m : ℝ) - (empiricalSupportCard v : ℝ)) / ((N - 1 : ℕ) : ℝ) ^ 2)| ≤
      8 * ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ)) / ((N : ℝ) ^ 3) := by
  have hmN : m + 1 ≤ N := by omega
  rw [modifiedAddOneRegretReal_eq_sum hm hmN v]
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ 1 ≤ v.1 j
  let N1 : ℝ := ((N - 1 : ℕ) : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ N)
  have hN1_eq : N1 = (N : ℝ) - 1 := by
    have : N1 + 1 = (N : ℝ) := by
      dsimp only [N1]; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    linarith
  have hN1_ge : 2 * (m : ℝ) + 1 ≤ N1 := by
    have : (2 * m + 2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN1_pos : 0 < N1 := by linarith
  let a : ℝ := ((m : ℝ) - 1) / N1
  let θ : Fin m → ℝ := fun j ↦ (v.1 j : ℝ) / (N : ℝ)
  let u : Fin m → ℝ := fun j ↦ a - (m : ℝ) * (1 - θ j) / (θ j * N1 ^ 2)
  let T : Fin m → ℝ := fun j ↦ θ j * a - (m : ℝ) * (1 - θ j) / N1 ^ 2 + θ j * (a ^ 2 / 2)
  have hsum_S : (∑ j : Fin m, if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) *
      Real.log (((v.1 j : ℝ) / (N : ℝ)) /
        (modifiedAddOneLearner hm hmN (subUnitCount v j hj)).weights j) else 0) =
      ∑ j ∈ S, θ j * (-Real.log (1 - u j)) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by
      have hj : ¬1 ≤ v.1 j := fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      simp [hj]]
    refine Finset.sum_congr rfl fun j hjS ↦ ?_
    have hj : 1 ≤ v.1 j := (Finset.mem_filter.mp hjS).2
    simp only [hj, ↓reduceDIte]
    have hθ_pos : 0 < θ j := by
      dsimp only [θ]; have : (0 : ℝ) < (v.1 j : ℝ) := Nat.cast_pos.mpr hj; positivity
    have hqw : (modifiedAddOneLearner hm hmN (subUnitCount v j hj)).weights j =
        θ j * (1 - u j) := by
      rw [modifiedAddOneLearner_weights_apply]; simp only [subUnitCount_apply, ↓reduceIte]
      have hv1 : ((v.1 j - 1 : ℕ) : ℝ) = (v.1 j : ℝ) - 1 := by
        have : ((v.1 j - 1 : ℕ) : ℝ) + 1 = (v.1 j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj
        linarith
      rw [hv1, show ((N - 1 : ℕ) : ℝ) = N1 from rfl]; dsimp only [u, a, θ]
      have hNj_ne : (v.1 j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
      field_simp [hN_pos.ne', hN1_pos.ne', hNj_ne]; rw [hN1_eq]; ring
    have hu_lt1 : 0 < 1 - u j := (mul_pos_iff_of_pos_left hθ_pos).mp
      (hqw ▸ modifiedAddOneLearner_weights_pos hm hmN (subUnitCount v j hj) j)
    rw [hqw, show θ j / (θ j * (1 - u j)) = (1 - u j)⁻¹ by field_simp [hθ_pos.ne', hu_lt1.ne'],
      Real.log_inv]
  rw [hsum_S]
  have hpt_err : ∀ j ∈ S,
      |θ j * (-Real.log (1 - u j)) - T j| ≤ ((m : ℝ) ^ 3 + (m : ℝ) ^ 2) / N1 ^ 3 := by
    intro j hjS
    have hj : 1 ≤ v.1 j := (Finset.mem_filter.mp hjS).2
    have hj_le_N : v.1 j ≤ N :=
      (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (v.1 i)) (Finset.mem_univ j)).trans v.2.le
    have hθ_pos : 0 < θ j := by
      dsimp only [θ]; have : (0 : ℝ) < (v.1 j : ℝ) := Nat.cast_pos.mpr hj; positivity
    have hθ_le1 : θ j ≤ 1 := by dsimp only [θ]; rw [div_le_one hN_pos]; exact_mod_cast hj_le_N
    have hratio_le : (1 - θ j) / θ j ≤ N1 := by
      dsimp only [θ]
      have hvj_pos : (0 : ℝ) < (v.1 j : ℝ) := Nat.cast_pos.mpr hj
      have hvj_ge1 : (1 : ℝ) ≤ (v.1 j : ℝ) := by exact_mod_cast hj
      rw [show (1 - (v.1 j : ℝ) / (N : ℝ)) / ((v.1 j : ℝ) / (N : ℝ)) =
        ((N : ℝ) - (v.1 j : ℝ)) / (v.1 j : ℝ) by field_simp [hN_pos.ne', hvj_pos.ne'],
        div_le_iff₀ hvj_pos, hN1_eq]; nlinarith
    have hb_nn : 0 ≤ (m : ℝ) * (1 - θ j) / (θ j * N1 ^ 2) := by
      have : 0 ≤ 1 - θ j := by linarith
      positivity
    have hb_le : (m : ℝ) * (1 - θ j) / (θ j * N1 ^ 2) ≤ (m : ℝ) / N1 := by
      calc (m : ℝ) * (1 - θ j) / (θ j * N1 ^ 2)
          = ((m : ℝ) / N1 ^ 2) * ((1 - θ j) / θ j) := by ring
        _ ≤ ((m : ℝ) / N1 ^ 2) * N1 := by gcongr
        _ = (m : ℝ) / N1 := by field_simp [hN1_pos.ne']
    have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
    have ha_le : a ≤ (m : ℝ) / N1 := div_le_div_of_nonneg_right (by linarith) hN1_pos.le
    have hu_abs : |u j| ≤ (m : ℝ) / N1 := by
      dsimp only [u]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hu_half : |u j| ≤ 1 / 2 :=
      hu_abs.trans ((div_le_div_iff₀ hN1_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith))
    have hcub := (abs_neg_log_one_sub_sub_quad_le_cube hu_half).trans
      ((pow_le_pow_left₀ (abs_nonneg _) hu_abs 3).trans_eq (div_pow _ _ 3))
    have hdecomp : θ j * (-Real.log (1 - u j)) - T j =
        θ j * (-Real.log (1 - u j) - (u j + u j ^ 2 / 2)) -
          ((m : ℝ) * (1 - θ j) / (2 * N1 ^ 2)) * (u j + a) := by
      dsimp only [T, u]; field_simp [hθ_pos.ne', hN1_pos.ne']; ring
    have ha_abs : |a| ≤ (m : ℝ) / N1 := by rwa [abs_of_nonneg ha_nn]
    have hua_abs : |u j + a| ≤ 2 * (m : ℝ) / N1 :=
      (abs_add_le _ _).trans ((add_le_add hu_abs ha_abs).trans_eq (by ring))
    have hquad_err :
        |((m : ℝ) * (1 - θ j) / (2 * N1 ^ 2)) * (u j + a)| ≤ (m : ℝ) ^ 2 / N1 ^ 3 := by
      have h1θ_nn : 0 ≤ 1 - θ j := by linarith
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hc1 : (m : ℝ) * (1 - θ j) / (2 * N1 ^ 2) ≤ (m : ℝ) / (2 * N1 ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (by linarith))
          (by positivity)
      exact (mul_le_mul hc1 hua_abs (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hN1_pos.ne'])
    have hcub_err :
        |θ j * (-Real.log (1 - u j) - (u j + u j ^ 2 / 2))| ≤ (m : ℝ) ^ 3 / N1 ^ 3 := by
      rw [abs_mul, abs_of_pos hθ_pos]
      exact (mul_le_mul hθ_le1 hcub (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [hdecomp]
    exact (abs_sub _ _).trans ((add_le_add hcub_err hquad_err).trans_eq (by ring))
  have hsum_θ : ∑ j ∈ S, θ j = 1 := by
    have hfull : ∑ j : Fin m, θ j = 1 := by
      dsimp only [θ]
      rw [← Finset.sum_div, show (∑ j : Fin m, (v.1 j : ℝ)) = (N : ℝ) by exact_mod_cast v.2,
        div_self hN_pos.ne']
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_).trans hfull
    have h0 : v.1 j = 0 := by
      by_contra hne; exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
    simp [θ, h0]
  have hsum_T : ∑ j ∈ S, T j =
      (((m : ℝ) - 1) / (N : ℝ) - ((m : ℝ) - 1) ^ 2 / (2 * N1 ^ 2) +
        (m : ℝ) * ((m : ℝ) - (empiricalSupportCard v : ℝ)) / N1 ^ 2) -
        ((m : ℝ) - 1) / ((N : ℝ) * N1 ^ 2) := by
    have h1 : ∑ j ∈ S, T j =
        (∑ j ∈ S, θ j) * a - ((m : ℝ) / N1 ^ 2) * ((S.card : ℝ) - ∑ j ∈ S, θ j) +
          (∑ j ∈ S, θ j) * (a ^ 2 / 2) := by
      dsimp only [T]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hrew : ∀ j : Fin m, (m : ℝ) * (1 - θ j) / N1 ^ 2 = ((m : ℝ) / N1 ^ 2) * (1 - θ j) :=
        fun _ ↦ by ring
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [h1, hsum_θ, show (S.card : ℝ) = (empiricalSupportCard v : ℝ) from rfl]
    dsimp only [a]; field_simp [hN_pos.ne', hN1_pos.ne']; rw [hN1_eq]; ring
  have hS_le_m : (S.card : ℝ) ≤ (m : ℝ) :=
    by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
  have hsum_err : |(∑ j ∈ S, θ j * (-Real.log (1 - u j))) - ∑ j ∈ S, T j| ≤
      ((m : ℝ) ^ 4 + (m : ℝ) ^ 3) / N1 ^ 3 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ S, (θ j * (-Real.log (1 - u j)) - T j)|
        ≤ ∑ j ∈ S, |θ j * (-Real.log (1 - u j)) - T j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, ((m : ℝ) ^ 3 + (m : ℝ) ^ 2) / N1 ^ 3 := Finset.sum_le_sum hpt_err
      _ = (S.card : ℝ) * (((m : ℝ) ^ 3 + (m : ℝ) ^ 2) / N1 ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (((m : ℝ) ^ 3 + (m : ℝ) ^ 2) / N1 ^ 3) := by gcongr
      _ = ((m : ℝ) ^ 4 + (m : ℝ) ^ 3) / N1 ^ 3 := by ring
  have hshift_err : |((m : ℝ) - 1) / ((N : ℝ) * N1 ^ 2)| ≤ (m : ℝ) / N1 ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have hN1_le_N : N1 ≤ (N : ℝ) := by linarith
    have hm1_le_m : (m : ℝ) - 1 ≤ (m : ℝ) := by linarith
    calc ((m : ℝ) - 1) / ((N : ℝ) * N1 ^ 2) ≤ (m : ℝ) / (N1 * N1 ^ 2) := by gcongr
      _ = (m : ℝ) / N1 ^ 3 := by ring
  have hN1_cube : 1 / N1 ^ 3 ≤ 8 / (N : ℝ) ^ 3 :=
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith : (N : ℝ) / 2 ≤ N1) 3)).trans_eq (by ring)
  let target : ℝ := ((m : ℝ) - 1) / (N : ℝ) - ((m : ℝ) - 1) ^ 2 / (2 * N1 ^ 2) +
    (m : ℝ) * ((m : ℝ) - (empiricalSupportCard v : ℝ)) / N1 ^ 2
  have htri : |(∑ j ∈ S, θ j * (-Real.log (1 - u j))) - target| ≤
      ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ)) / N1 ^ 3 := by
    rw [show (∑ j ∈ S, θ j * (-Real.log (1 - u j))) - target =
      ((∑ j ∈ S, θ j * (-Real.log (1 - u j))) - ∑ j ∈ S, T j) -
        ((m : ℝ) - 1) / ((N : ℝ) * N1 ^ 2) by dsimp only [target]; linarith [hsum_T]]
    exact (abs_sub _ _).trans ((add_le_add hsum_err hshift_err).trans_eq (by ring))
  calc |(∑ j ∈ S, θ j * (-Real.log (1 - u j))) - target|
      ≤ ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ)) * (1 / N1 ^ 3) := by
        simpa [div_eq_mul_inv] using htri
    _ ≤ ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ)) * (8 / (N : ℝ) ^ 3) := by gcongr
    _ = 8 * ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ)) / ((N : ℝ) ^ 3) := by ring

/-- Support-aware $O(1 / N^3)$ asymptotic expansion of the linear shrinkage add-$1$ estimator
across arbitrary empirical count sequences `v N`. -/
theorem modifiedAddOne_regret_support_isBigO {m : ℕ} (hm : 1 ≤ m)
    (v : ∀ N : ℕ, EmpiricalCountVec m N) :
    (fun N : ℕ ↦
      (if hN : m + 1 ≤ N then (multinomialLooRegret (v N) (modifiedAddOneLearner hm hN)).toReal
      else 0) - (((m : ℝ) - 1) / (N : ℝ) - ((m : ℝ) - 1) ^ 2 / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) +
        (m : ℝ) * ((m : ℝ) - (empiricalSupportCard (v N) : ℝ)) / ((N - 1 : ℕ) : ℝ) ^ 2))
      =O[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) ^ 3)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 * ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ)), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 * m + 2)] with N hN
  have hmN : m + 1 ≤ N := by omega
  simp only [hmN, ↓reduceDIte, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / ((N : ℝ) ^ 3))]
  simpa [modifiedAddOneRegretReal_def, div_eq_mul_inv] using
    abs_modifiedAddOneRegretReal_sub_le hm hN (v N)

/-- Second-order $o(1 / N^2)$ equalizer asymptotic for the linear shrinkage add-$1$ estimator
whenever every alphabet symbol appears at least once in `v N` for sufficiently large $N$. -/
theorem modifiedAddOne_regret_full_support {m : ℕ} (hm : 1 ≤ m)
    (v : ∀ N : ℕ, EmpiricalCountVec m N)
    (hsupp : ∀ᶠ N in Filter.atTop, ∀ j : Fin m, 1 ≤ (v N).1 j) :
    (fun N : ℕ ↦
      (if hN : m + 1 ≤ N then (multinomialLooRegret (v N) (modifiedAddOneLearner hm hN)).toReal
      else 0) - (((m : ℝ) - 1) / (N : ℝ) - ((m : ℝ) - 1) ^ 2 / (2 * ((N - 1 : ℕ) : ℝ) ^ 2)))
      =o[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) ^ 2)) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  let C : ℝ := 8 * ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ))
  let N₀ : ℕ := max (2 * m + 2) (Nat.ceil (C / c) + 1)
  filter_upwards [Filter.eventually_ge_atTop N₀, hsupp] with N hN hfull
  have hN2m : 2 * m + 2 ≤ N := (le_max_left _ _).trans hN
  have hmN : m + 1 ≤ N := by omega
  have hcard_eq : empiricalSupportCard (v N) = m := by
    rw [empiricalSupportCard_def, Finset.filter_eq_self.mpr fun j _ ↦ hfull j, Finset.card_univ,
      Fintype.card_fin]
  have hub := abs_modifiedAddOneRegretReal_sub_le hm hN2m (v N)
  rw [hcard_eq, sub_self, mul_zero, zero_div, add_zero] at hub
  simp only [hmN, ↓reduceDIte, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / ((N : ℝ) ^ 2)), ← modifiedAddOneRegretReal_def]
  have hNC : C ≤ c * (N : ℝ) := by
    have h1 : C / c ≤ (N : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_right _ _).trans hN)))
    linarith [(div_le_iff₀ hc).mp h1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ N)
  exact hub.trans ((div_le_div_of_nonneg_right hNC (by positivity)).trans_eq
    (by field_simp [hN_pos.ne']))

/-- Exact first-order minimax characterization for featureless multinomial leave-one-out learning
with log-loss: $R^*_{\mathrm{loo}} = \frac{m - 1}{N} + o(1 / N)$ for every $m \ge 1$. -/
theorem multinomial_minimax_regret_first_order {m : ℕ} (hm : 1 ≤ m) :
    (fun N : ℕ ↦ multinomialMinimaxRegretReal m N - ((m : ℝ) - 1) / (N : ℝ))
      =o[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  have hlb := multinomial_minimax_regret_lower_bound hm
  rw [Asymptotics.isLittleO_iff] at hlb ⊢; intro c hc
  let C₂ : ℝ := 4 * (m : ℝ) ^ 2 + 8 * ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ))
  let N₀ : ℕ := max (2 * m + 2) (Nat.ceil (C₂ / c) + 1)
  filter_upwards [Filter.eventually_ge_atTop N₀, hlb hc] with N hN hlbN
  have hN2m : 2 * m + 2 ≤ N := (le_max_left _ _).trans hN
  have hmN : m + 1 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hub_minimax : multinomialMinimaxRegretReal m N ≤
      ((m : ℝ) - 1) / (N : ℝ) + C₂ / ((N : ℝ) ^ 2) := by
    rw [← EReal.coe_le_coe_iff, coe_multinomialMinimaxRegretReal hm hN1,
      multinomialMinimaxRegret_def]
    refine iInf_le_of_le (modifiedAddOneLearner hm hmN) ?_
    rw [multinomialWorstRegret_def, iSup_le_iff]; intro v
    rw [← coe_modifiedAddOneRegretReal hm hmN v, EReal.coe_le_coe_iff]
    have hrem := (abs_le.mp (abs_modifiedAddOneRegretReal_sub_le hm hN2m v)).2
    have hN1_half : (N : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
      have h1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN1
      have h2 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      linarith
    have hinv_sq : 1 / ((N - 1 : ℕ) : ℝ) ^ 2 ≤ 4 / ((N : ℝ) ^ 2) :=
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) hN1_half 2)).trans_eq (by ring)
    have hsupp_term : (m : ℝ) * ((m : ℝ) - (empiricalSupportCard v : ℝ)) /
        ((N - 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 / ((N : ℝ) ^ 2) := by
      have hnum_le : (m : ℝ) * ((m : ℝ) - (empiricalSupportCard v : ℝ)) ≤ (m : ℝ) ^ 2 := by
        have hs0 : (0 : ℝ) ≤ (empiricalSupportCard v : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc (m : ℝ) * ((m : ℝ) - (empiricalSupportCard v : ℝ)) / ((N - 1 : ℕ) : ℝ) ^ 2
          ≤ (m : ℝ) ^ 2 * (1 / ((N - 1 : ℕ) : ℝ) ^ 2) := by rw [div_eq_mul_one_div]; gcongr
        _ ≤ (m : ℝ) ^ 2 * (4 / ((N : ℝ) ^ 2)) := by gcongr
        _ = 4 * (m : ℝ) ^ 2 / ((N : ℝ) ^ 2) := by ring
    have hcub_le_sq : 8 * ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ)) / ((N : ℝ) ^ 3) ≤
        8 * ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ)) / ((N : ℝ) ^ 2) := by
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hsq_nonneg : 0 ≤ ((m : ℝ) - 1) ^ 2 / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hadd_div : C₂ / ((N : ℝ) ^ 2) = 4 * (m : ℝ) ^ 2 / ((N : ℝ) ^ 2) +
        8 * ((m : ℝ) ^ 4 + (m : ℝ) ^ 3 + (m : ℝ)) / ((N : ℝ) ^ 2) := add_div _ _ _
    have hreg_eq : modifiedAddOneRegretReal hm (by omega) v = modifiedAddOneRegretReal hm hmN v :=
      rfl
    linarith
  have hNC₂ : C₂ ≤ c * (N : ℝ) := by
    have h1 : C₂ / c ≤ (N : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_right _ _).trans hN)))
    linarith [(div_le_iff₀ hc).mp h1]
  have hub_diff : multinomialMinimaxRegretReal m N - ((m : ℝ) - 1) / (N : ℝ) ≤
      c * (1 / (N : ℝ)) :=
    (by linarith : multinomialMinimaxRegretReal m N - ((m : ℝ) - 1) / (N : ℝ) ≤
      C₂ / ((N : ℝ) ^ 2)).trans
      ((div_le_div_of_nonneg_right hNC₂ (by positivity)).trans_eq (by field_simp [hN_pos.ne']))
  rw [Real.norm_of_nonneg (le_max_left _ _),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))] at hlbN
  have hlb_diff : -(c * (1 / (N : ℝ))) ≤
      multinomialMinimaxRegretReal m N - ((m : ℝ) - 1) / (N : ℝ) := by
    linarith [(le_max_right 0 (((m : ℝ) - 1) / (N : ℝ) - multinomialMinimaxRegretReal m N)).trans
      hlbN]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
  exact abs_le.mpr ⟨hlb_diff, hub_diff⟩

/-- Genuine-carrier counterexample to the unmodified second-order display on boundary count
vectors: for $m = 2$ and the all-zeros sequence $\vec{v}_N = (N, 0)$, the difference between
`modifiedAddOneLearner`'s leave-one-out regret and $\frac{1}{N} - \frac{1}{2(N-1)^2}$ is
asymptotic to $\frac{2}{(N-1)^2}$ and hence is not $o(1 / N^2)$. -/
theorem not_modifiedAddOne_second_order_all_zero :
    ¬((fun N : ℕ ↦
        (if hN : 2 + 1 ≤ N then
          (multinomialLooRegret (allZeroCountVec (by decide : 1 ≤ 2) N)
            (modifiedAddOneLearner (by decide : 1 ≤ 2) hN)).toReal
        else 0) - (1 / (N : ℝ) - 1 / (2 * ((N - 1 : ℕ) : ℝ) ^ 2)))
      =o[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) ^ 2))) := by
  intro ho; rw [Asymptotics.isLittleO_iff] at ho
  have hhalf := ho (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Filter.Eventually, Filter.mem_atTop_sets] at hhalf
  obtain ⟨N₀, hN₀⟩ := hhalf
  let N : ℕ := max N₀ 300
  have hN300 : 300 ≤ N := le_max_right _ _
  have hm : 1 ≤ 2 := by decide
  have hN2m : 2 * 2 + 2 ≤ N := (by decide : 6 ≤ 300).trans hN300
  have hmN : 2 + 1 ≤ N := (by decide : 3 ≤ 300).trans hN300
  have hsmall := hN₀ N (le_max_left _ _)
  simp only [Set.mem_ofPred_eq, hmN, ↓reduceDIte, Real.norm_eq_abs] at hsmall
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / ((N : ℝ) ^ 2))] at hsmall
  have hupper : modifiedAddOneRegretReal hm hmN (allZeroCountVec hm N) -
      (1 / (N : ℝ) - 1 / (2 * ((N - 1 : ℕ) : ℝ) ^ 2)) ≤ (1 / 2) * (1 / ((N : ℝ) ^ 2)) :=
    (abs_le.mp hsmall).2
  have hsupp1 : empiricalSupportCard (allZeroCountVec hm N) = 1 := by
    rw [empiricalSupportCard_def]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ 1 ≤ (allZeroCountVec hm N).1 j) =
        {⟨0, hm⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        allZeroCountVec_apply]
      by_cases hj0 : j = ⟨0, hm⟩
      · simp only [hj0, ↓reduceIte, iff_true]; exact (by decide : 1 ≤ 300).trans hN300
      · simp only [hj0, ↓reduceIte, iff_false]; decide
    rw [hfilt, Finset.card_singleton]
  have hub : (((2 : ℝ) - 1) / (N : ℝ) - ((2 : ℝ) - 1) ^ 2 / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) +
      (2 : ℝ) * ((2 : ℝ) - (empiricalSupportCard (allZeroCountVec hm N) : ℝ)) /
        ((N - 1 : ℕ) : ℝ) ^ 2) -
      8 * ((2 : ℝ) ^ 4 + (2 : ℝ) ^ 3 + (2 : ℝ)) / ((N : ℝ) ^ 3) ≤
      modifiedAddOneRegretReal hm hmN (allZeroCountVec hm N) := by
    linarith [(abs_le.mp (abs_modifiedAddOneRegretReal_sub_le hm hN2m (allZeroCountVec hm N))).1,
      (rfl : modifiedAddOneRegretReal hm (by omega) (allZeroCountVec hm N) =
        modifiedAddOneRegretReal hm hmN (allZeroCountVec hm N))]
  rw [hsupp1] at hub
  have hub' : (1 / (N : ℝ) - 1 / (2 * ((N - 1 : ℕ) : ℝ) ^ 2)) +
      2 / (((N - 1 : ℕ) : ℝ) ^ 2) - 208 / ((N : ℝ) ^ 3) ≤
      modifiedAddOneRegretReal hm hmN (allZeroCountVec hm N) := by
    refine le_trans (le_of_eq ?_) hub; rw [Nat.cast_one]; ring
  have hN_real : (300 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN300
  have hN1_le_N : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le N 1)
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by have := hN300; omega)
  have h2_lb : 2 * (1 / ((N : ℝ) ^ 2)) ≤ 2 / (((N - 1 : ℕ) : ℝ) ^ 2) := by
    rw [mul_one_div]; gcongr
  have herr_ub : (208 : ℝ) / ((N : ℝ) ^ 3) ≤ 1 / ((N : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hinv_pos : 0 < 1 / ((N : ℝ) ^ 2) := by positivity
  linarith

end Papers.arxiv_2511_12718
