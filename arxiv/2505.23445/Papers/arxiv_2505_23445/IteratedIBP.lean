module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Iterated Divide-and-Differentiate Operator and Heavy-Tail Phase Derivatives

Formalization of Lemmas 6.6 and 6.7 ( and ,
`appendix.tex:402-534`) of Majka and El-Mhamdi (`arXiv:2505.23445v2`).

## Main declarations

* `Papers.arxiv_2505_23445.iterDivDeriv`: $f_Q^0(P) = P$ and $f_Q^{n+1}(P) = (f_Q^n(P)/Q)'$.
* `Papers.arxiv_2505_23445.iterDivDerivCoeff`, `lemma_EHT_1`, `paperIterDivDerivCoeff`,
  `not_lemma_EHT_1_paper`: sharp expansion and counterexample for .
* `Papers.arxiv_2505_23445.heavyPhase`, `hasDerivAt_heavyPhase`, `deriv_heavyPhase`,
  `deriv_heavyPhase_zero`, `lemma_EHT_2`, `not_lemma_EHT_2_paper`: phase function
  $Q(g) = -g((m - g)/\eta)^{b-1}$, its $n$-th derivative for all $b \in \mathbb{R}$, and
  counterexample to the truncated formula in .

## Source correspondence and formalization notes

* `appendix.tex:402-484` (, Lemma 6.6): printed limits omit $n_1 = 0$ and the
  binomial weights distributing numerator derivatives across $Q^{(i_j+1)}$
  (`not_lemma_EHT_1_paper`).
* `appendix.tex:487-534` (, Lemma 6.7): positive-part truncation $(b - n - 1)_+$
  fails for non-integer $b > 2$ such as $b = 5/2, n = 2$ (`not_lemma_EHT_2_paper`).
-/

public section

noncomputable section

open Filter Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2505_23445

/-! ### Section 1: Iterated Divide-and-Differentiate Operator -/

/-- Iterated divide-and-differentiate operator $f_Q^n(P)$ defined recursively by
$f_Q^0(P) = P$ and $f_Q^{n+1}(P)(x) = \frac{\mathrm{d}}{\mathrm{d}x}(f_Q^n(P)(x) / Q(x))$. -/
def iterDivDeriv (Q : ℝ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, P => P
  | n + 1, P => deriv (fun x ↦ iterDivDeriv Q n P x / Q x)

@[simp] theorem iterDivDeriv_zero (Q P : ℝ → ℝ) : iterDivDeriv Q 0 P = P := by rfl
theorem iterDivDeriv_succ (Q : ℝ → ℝ) (n : ℕ) (P : ℝ → ℝ) :
    iterDivDeriv Q (n + 1) P = deriv (fun x ↦ iterDivDeriv Q n P x / Q x) := by rfl
@[simp] theorem iterDivDeriv_succ_apply (Q : ℝ → ℝ) (n : ℕ) (P : ℝ → ℝ) (x : ℝ) :
    iterDivDeriv Q (n + 1) P x = deriv (fun y ↦ iterDivDeriv Q n P y / Q y) x := by rfl
theorem iterDivDeriv_one (Q P : ℝ → ℝ) :
    iterDivDeriv Q 1 P = deriv (fun x ↦ P x / Q x) := by rfl

/-- Exact combinatorial coefficient of $P^{(i_0)} \prod_{j=1}^k Q^{(i_j+1)} / Q^{n+k}$ in
$f_Q^n(P)$, summing over strictly increasing step tuples
$0 \le r_0 < \dots < r_{k-1} < n$ and binomial numerator-derivative distributions. -/
def iterDivDerivCoeff (n k : ℕ) (i : Fin (k + 1) → ℕ) : ℕ :=
  ∑ r : {r : Fin k → Fin n // StrictMono r}, ∏ j : Fin k,
    Nat.choose ((n - 1 - (r.1 j : ℕ)) - (k - 1 - (j : ℕ)) -
      ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ j < m), i m.succ) (i j.succ) *
      ((r.1 j : ℕ) + (j : ℕ) + 1)

theorem iterDivDerivCoeff_def (n k : ℕ) (i : Fin (k + 1) → ℕ) :
    iterDivDerivCoeff n k i = ∑ r : {r : Fin k → Fin n // StrictMono r}, ∏ j : Fin k,
      Nat.choose ((n - 1 - (r.1 j : ℕ)) - (k - 1 - (j : ℕ)) -
        ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ j < m), i m.succ) (i j.succ) *
        ((r.1 j : ℕ) + (j : ℕ) + 1) := by rfl

@[simp] theorem iterDivDerivCoeff_zero_right (n : ℕ) (i : Fin 1 → ℕ) :
    iterDivDerivCoeff n 0 i = 1 := by
  rw [iterDivDerivCoeff_def]
  have : Unique {r : Fin 0 → Fin n // StrictMono r} :=
    ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun _ ↦ Subtype.ext (funext fun a ↦ Fin.elim0 a)⟩
  rw [Fintype.sum_unique]; simp

private lemma iterDivDerivCoeff_congr_succ {n k : ℕ} {i₁ i₂ : Fin (k + 1) → ℕ}
    (h : ∀ m : Fin k, i₁ m.succ = i₂ m.succ) :
    iterDivDerivCoeff n k i₁ = iterDivDerivCoeff n k i₂ := by simp only [iterDivDerivCoeff_def, h]
private def tailSum {K : ℕ} (c : Fin K → ℕ) (j : Fin K) : ℕ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ j < m), c m
private lemma tailSum_zero {K : ℕ} (c : Fin (K + 1) → ℕ) :
    tailSum c 0 = ∑ m : Fin K, c m.succ := by
  simp only [tailSum, Finset.sum_filter, Fin.sum_univ_succ, lt_self_iff_false, ↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [Fin.succ_pos m]
private lemma tailSum_succ {K : ℕ} (c : Fin (K + 1) → ℕ) (j : Fin K) :
    tailSum c j.succ = tailSum (fun m ↦ c m.succ) j := by
  simp only [tailSum, Finset.sum_filter, Fin.sum_univ_succ, Fin.not_lt_zero, ↓reduceIte,
    Fin.succ_lt_succ_iff, zero_add]
private def decrAt {K : ℕ} (c : Fin K → ℕ) (q j : Fin K) : ℕ := if j = q then c j - 1 else c j
private lemma sum_decrAt {K : ℕ} (c : Fin K → ℕ) (q : Fin K) (hq : 1 ≤ c q) :
    (∑ m : Fin K, decrAt c q m) + 1 = ∑ m : Fin K, c m := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase _ (fun m ↦ c m) (Finset.mem_univ q)]
  have he : ∑ m ∈ Finset.univ.erase q, decrAt c q m = ∑ m ∈ Finset.univ.erase q, c m :=
    Finset.sum_congr rfl fun m hm ↦ by simp [decrAt, (Finset.mem_erase.mp hm).1]
  rw [he, show decrAt c q q = c q - 1 from by simp [decrAt]]; omega

private lemma prod_all_choose_eq_zero :
    ∀ {K : ℕ} (A c : Fin K → ℕ), Antitone A → (hK : 0 < K) → A ⟨0, hK⟩ < (∑ m : Fin K, c m) →
      (∏ j : Fin K, Nat.choose (A j - tailSum c j) (c j)) = 0
  | 0, _, _, _, hK, _ => absurd hK (lt_irrefl 0)
  | K + 1, A, c, hA, _, hsum => by
    rw [Fin.prod_univ_succ, tailSum_zero]; simp_rw [tailSum_succ]; rw [Fin.sum_univ_succ] at hsum
    by_cases hle : A 0 - (∑ m : Fin K, c m.succ) < c 0
    · rw [Nat.choose_eq_zero_of_lt hle, zero_mul]
    · push Not at hle
      have hsub : A 0 < ∑ m : Fin K, c m.succ := by
        have h0eq : (⟨0, Nat.succ_pos K⟩ : Fin (K + 1)) = 0 := rfl; rw [h0eq] at hsum; omega
      cases K with
      | zero => simp at hsub
      | succ K' =>
        have hA' : Antitone (fun m : Fin (K' + 1) ↦ A m.succ) :=
          fun a b hab ↦ hA (Fin.succ_le_succ_iff.mpr hab)
        rw [prod_all_choose_eq_zero (fun m ↦ A m.succ) (fun m ↦ c m.succ) hA'
          (Nat.succ_pos K') (by simpa using lt_of_le_of_lt (hA (Fin.zero_le _)) hsub), mul_zero]
private lemma pascal_telescope_prod :
    ∀ {K : ℕ} (A c : Fin K → ℕ), Antitone A →
      (∏ j : Fin K, Nat.choose (A j - tailSum c j) (c j)) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ 1 ≤ c q),
          ∏ j : Fin K, Nat.choose (A j - tailSum (decrAt c q) j) (decrAt c q j)) =
        ∏ j : Fin K, Nat.choose (A j + 1 - tailSum c j) (c j)
  | 0, _, _, _ => by simp
  | K + 1, A, c, hA => by
    let A' : Fin K → ℕ := fun m ↦ A m.succ; let c' : Fin K → ℕ := fun m ↦ c m.succ
    let S' : ℕ := ∑ m : Fin K, c' m
    let P₀ : ℕ := ∏ j : Fin K, Nat.choose (A' j - tailSum c' j) (c' j)
    let P₁ : ℕ := ∏ j : Fin K, Nat.choose (A' j + 1 - tailSum c' j) (c' j)
    have hA' : Antitone A' := fun a b hab ↦ hA (Fin.succ_le_succ_iff.mpr hab)
    have ih : P₀ + ∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ 1 ≤ c' q),
        ∏ j : Fin K, Nat.choose (A' j - tailSum (decrAt c' q) j) (decrAt c' q j) = P₁ :=
      pascal_telescope_prod A' c' hA'
    have hsplit (f : Fin (K + 1) → ℕ) : (∏ j : Fin (K + 1), Nat.choose (A j - tailSum f j) (f j)) =
        Nat.choose (A 0 - ∑ m : Fin K, f m.succ) (f 0) *
          ∏ j : Fin K, Nat.choose (A' j - tailSum (fun m ↦ f m.succ) j) (f j.succ) := by
      rw [Fin.prod_univ_succ, tailSum_zero]; simp_rw [tailSum_succ]; rfl
    have hp1 : (∏ j : Fin (K + 1), Nat.choose (A j + 1 - tailSum c j) (c j)) =
        Nat.choose (A 0 + 1 - S') (c 0) * P₁ := by
      rw [Fin.prod_univ_succ, tailSum_zero]; simp_rw [tailSum_succ]; rfl
    rw [hsplit c, hp1, Finset.sum_filter, Fin.sum_univ_succ]
    have hq0 : (if 1 ≤ c 0 then
          ∏ j : Fin (K + 1), Nat.choose (A j - tailSum (decrAt c 0) j) (decrAt c 0 j)
        else 0) = (if 1 ≤ c 0 then Nat.choose (A 0 - S') (c 0 - 1) else 0) * P₀ := by
      split_ifs with hc0 <;> [skip; simp]; rw [hsplit (decrAt c 0)]
      have hds : (fun m : Fin K ↦ decrAt c 0 m.succ) = c' :=
        funext fun m ↦ by simp [decrAt, Fin.succ_ne_zero, c']
      have hd0 : decrAt c 0 0 = c 0 - 1 := by simp [decrAt]
      simp only [congrFun hds, hd0]; rfl
    have hqs : (∑ q : Fin K, if 1 ≤ c q.succ then
          ∏ j : Fin (K + 1), Nat.choose (A j - tailSum (decrAt c q.succ) j) (decrAt c q.succ j)
        else 0) = Nat.choose (A 0 + 1 - S') (c 0) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ 1 ≤ c' q),
            ∏ j : Fin K, Nat.choose (A' j - tailSum (decrAt c' q) j) (decrAt c' q j) := by
      rw [Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hcq : 1 ≤ c' q
      · have hcq' : 1 ≤ c q.succ := hcq; simp only [hcq, hcq', ↓reduceIte]
        rw [hsplit (decrAt c q.succ)]
        have hds : (fun m : Fin K ↦ decrAt c q.succ m.succ) = decrAt c' q :=
          funext fun m ↦ by simp [decrAt, c', Fin.succ_inj]
        have hsum_d := sum_decrAt c' q hcq
        have htop : A 0 - ∑ m : Fin K, decrAt c' q m = A 0 + 1 - S' := by omega
        have hd0 : decrAt c q.succ 0 = c 0 := by simp [decrAt, (Fin.succ_ne_zero q).symm]
        simp_rw [congrFun hds]; rw [hd0, htop]
      · have hcq' : ¬ 1 ≤ c q.succ := hcq; simp [hcq, hcq']
    rw [hq0, hqs, ← ih]
    by_cases hc0 : 1 ≤ c 0
    · simp only [hc0, ↓reduceIte]
      by_cases hSA : S' ≤ A 0
      · obtain ⟨d, hd⟩ : ∃ d, c 0 = d + 1 := ⟨c 0 - 1, by omega⟩
        have hch : Nat.choose (A 0 - S') (c 0) + Nat.choose (A 0 - S') (c 0 - 1) =
            Nat.choose (A 0 + 1 - S') (c 0) := by
          rw [hd, show A 0 + 1 - S' = (A 0 - S') + 1 by omega, Nat.add_sub_cancel,
            Nat.choose_succ_succ, add_comm]
        change Nat.choose (A 0 - S') (c 0) * P₀ + _ = _; linear_combination P₀ * hch
      · push Not at hSA
        cases K with
        | zero => simp [S'] at hSA
        | succ K' =>
          have hP0 : P₀ = 0 := prod_all_choose_eq_zero A' c' hA' (Nat.succ_pos K')
            (lt_of_le_of_lt (hA (Fin.zero_le _)) hSA)
          change Nat.choose (A 0 - S') (c 0) * P₀ + _ = _; simp [hP0]
    · have hc0_eq : c 0 = 0 := by omega
      change Nat.choose (A 0 - S') (c 0) * P₀ + _ = _; simp [hc0_eq]
private lemma strictMono_add_sub_le {k n : ℕ} (r : {r : Fin k → Fin n // StrictMono r})
    {j₁ j₂ : Fin k} (hj : j₁ ≤ j₂) : (r.1 j₁ : ℕ) + ((j₂ : ℕ) - (j₁ : ℕ)) ≤ (r.1 j₂ : ℕ) := by
  obtain ⟨a, ha⟩ := j₁; obtain ⟨b, hb⟩ := j₂; change a ≤ b at hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simp
  | succ d ih =>
    have had : a + d < k := by omega
    have hstep : (r.1 ⟨a + d, had⟩ : ℕ) < (r.1 ⟨a + (d + 1), hb⟩ : ℕ) :=
      r.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (a + d)))
    have ih' := ih had (Nat.le_add_right a d); dsimp only at ih' ⊢; omega

private lemma antitone_stepGap {n k₀ : ℕ} (r₀ : {r₀ : Fin (k₀ + 1) → Fin n // StrictMono r₀}) :
    Antitone (fun j : Fin (k₀ + 1) ↦ (n - 1 - (r₀.1 j : ℕ)) - (k₀ - (j : ℕ))) := by
  intro j₁ j₂ hj; have h1 := strictMono_add_sub_le r₀ hj
  have h2 := strictMono_add_sub_le r₀ (Fin.le_last j₂); have h3 := (r₀.1 (Fin.last k₀)).isLt
  dsimp; omega

private lemma iterDivDerivCoeff_succ_init {n k₀ : ℕ} (i' : Fin (k₀ + 2) → ℕ)
    (hsum : ∑ m : Fin (k₀ + 2), i' m = n - k₀) :
    (∑ r ∈ Finset.univ.filter
        (fun r : {r : Fin (k₀ + 1) → Fin (n + 1) // StrictMono r} ↦ (r.1 (Fin.last k₀) : ℕ) < n),
      ∏ j : Fin (k₀ + 1),
        Nat.choose ((n - (r.1 j : ℕ)) - (k₀ - (j : ℕ)) - tailSum (fun m ↦ i' m.succ) j)
          (i' j.succ) * ((r.1 j : ℕ) + (j : ℕ) + 1)) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (k₀ + 2) ↦ 1 ≤ i' q),
        iterDivDerivCoeff n (k₀ + 1) (decrAt i' q) := by
  have hbij :
      (∑ r ∈ Finset.univ.filter
          (fun r : {r : Fin (k₀ + 1) → Fin (n + 1) // StrictMono r} ↦
            (r.1 (Fin.last k₀) : ℕ) < n),
        ∏ j : Fin (k₀ + 1), Nat.choose ((n - (r.1 j : ℕ)) - (k₀ - (j : ℕ)) -
            tailSum (fun m ↦ i' m.succ) j) (i' j.succ) * ((r.1 j : ℕ) + (j : ℕ) + 1)) =
      ∑ r₀ : {r₀ : Fin (k₀ + 1) → Fin n // StrictMono r₀},
        (∏ j : Fin (k₀ + 1), Nat.choose ((n - (r₀.1 j : ℕ)) - (k₀ - (j : ℕ)) -
            tailSum (fun m ↦ i' m.succ) j) (i' j.succ)) *
          (∏ j : Fin (k₀ + 1), ((r₀.1 j : ℕ) + (j : ℕ) + 1)) := by
    symm
    refine Finset.sum_bij (fun r₀ _ ↦ ⟨fun j ↦ Fin.castSucc (r₀.1 j),
        fun a b hab ↦ Fin.castSucc_lt_castSucc_iff.mpr (r₀.2 hab)⟩)
      (fun r₀ _ ↦ by simp [(r₀.1 (Fin.last k₀)).isLt])
      (fun a _ b _ hab ↦ Subtype.ext (funext fun j ↦
        Fin.castSucc_inj.mp (congrFun (Subtype.mk.inj hab) j)))
      (fun r hr ↦ ?_) (fun _ _ ↦ by simp [Finset.prod_mul_distrib])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hjlt : ∀ j : Fin (k₀ + 1), (r.1 j : ℕ) < n := fun j ↦
      (eq_or_lt_of_le (Fin.le_last j)).elim (fun h ↦ h ▸ hr) (fun h ↦ lt_trans (r.2 h) hr)
    exact ⟨⟨fun j ↦ ⟨(r.1 j : ℕ), hjlt j⟩, fun a b hab ↦ r.2 hab⟩, Finset.mem_univ _,
      Subtype.ext (funext fun _ ↦ Fin.ext rfl)⟩
  rw [hbij]; let c : Fin (k₀ + 1) → ℕ := fun m ↦ i' m.succ
  have hsplit_q :
      (∑ q ∈ Finset.univ.filter (fun q : Fin (k₀ + 2) ↦ 1 ≤ i' q),
        iterDivDerivCoeff n (k₀ + 1) (decrAt i' q)) =
      (if 1 ≤ i' 0 then iterDivDerivCoeff n (k₀ + 1) i' else 0) +
      ∑ q ∈ Finset.univ.filter (fun q : Fin (k₀ + 1) ↦ 1 ≤ c q),
        iterDivDerivCoeff n (k₀ + 1) (Fin.cons (i' 0) (decrAt c q)) := by
    rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun q _ ↦ ?_)
    · split_ifs with hi0
      · exact iterDivDerivCoeff_congr_succ fun m ↦ by simp [decrAt, Fin.succ_ne_zero]
      · rfl
    · by_cases hcq : 1 ≤ c q
      · have hcq' : 1 ≤ i' q.succ := hcq; simp only [hcq, hcq', ↓reduceIte]
        exact iterDivDerivCoeff_congr_succ fun m ↦ by simp [decrAt, c, Fin.succ_inj]
      · have hcq' : ¬ 1 ≤ i' q.succ := hcq; simp [hcq, hcq']
  rw [hsplit_q]
  by_cases hkn : k₀ + 1 ≤ n
  · have hi0_term :
        (if 1 ≤ i' 0 then iterDivDerivCoeff n (k₀ + 1) i' else 0) =
          iterDivDerivCoeff n (k₀ + 1) i' := by
      split_ifs with hi0 <;> [rfl; (symm; rw [iterDivDerivCoeff_def])]
      refine Finset.sum_eq_zero fun r₀ _ ↦ ?_; rw [Finset.prod_mul_distrib]
      have hc_sum : ∑ m : Fin (k₀ + 1), c m = n - k₀ := by
        rw [Fin.sum_univ_succ, show i' 0 = 0 by omega, zero_add] at hsum; exact hsum
      let A : Fin (k₀ + 1) → ℕ := fun j ↦ (n - 1 - (r₀.1 j : ℕ)) - (k₀ - (j : ℕ))
      have hz := prod_all_choose_eq_zero A c (antitone_stepGap r₀) (Nat.succ_pos k₀)
        (by rw [hc_sum]; dsimp [A]; omega)
      change (∏ j : Fin (k₀ + 1), Nat.choose (A j - tailSum c j) (c j)) * _ = 0; rw [hz, zero_mul]
    rw [hi0_term]; simp_rw [iterDivDerivCoeff_def, Finset.prod_mul_distrib]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    let A : Fin (k₀ + 1) → ℕ := fun j ↦ (n - 1 - (r₀.1 j : ℕ)) - (k₀ - (j : ℕ))
    rw [← Finset.sum_mul, ← add_mul]; congr 1
    have htel := pascal_telescope_prod A c (antitone_stepGap r₀)
    have hrhs : (∏ j : Fin (k₀ + 1), Nat.choose (A j + 1 - tailSum c j) (c j)) =
        ∏ j : Fin (k₀ + 1), Nat.choose
          ((n - (r₀.1 j : ℕ)) - (k₀ - (j : ℕ)) - tailSum (fun m ↦ i' m.succ) j) (i' j.succ) :=
      Finset.prod_congr rfl fun j _ ↦ by
        have h2 := strictMono_add_sub_le r₀ (Fin.le_last j)
        have h3 := (r₀.1 (Fin.last k₀)).isLt; have hj := j.isLt
        have hfl : (Fin.last k₀ : ℕ) = k₀ := rfl
        have hA1 : A j + 1 = (n - (r₀.1 j : ℕ)) - (k₀ - (j : ℕ)) := by dsimp [A]; omega
        rw [hA1]
    have heq := htel.trans hrhs; symm
    simpa only [A, tailSum, c, Nat.add_sub_cancel, Fin.cons_succ] using heq
  · have : IsEmpty {r₀ : Fin (k₀ + 1) → Fin n // StrictMono r₀} := ⟨fun r₀ ↦ by
      have h1 := strictMono_add_sub_le r₀ (Fin.zero_le (Fin.last k₀))
      have h2 := (r₀.1 (Fin.last k₀)).isLt; simp at h1; omega⟩
    simp [iterDivDerivCoeff_def]
private lemma iterDivDerivCoeff_succ_last (n k₀ : ℕ) (i' : Fin (k₀ + 2) → ℕ) :
    (∑ r ∈ Finset.univ.filter
        (fun r : {r : Fin (k₀ + 1) → Fin (n + 1) // StrictMono r} ↦ ¬ (r.1 (Fin.last k₀) : ℕ) < n),
      ∏ j : Fin (k₀ + 1),
        Nat.choose ((n - (r.1 j : ℕ)) - (k₀ - (j : ℕ)) - tailSum (fun m ↦ i' m.succ) j)
          (i' j.succ) * ((r.1 j : ℕ) + (j : ℕ) + 1)) =
      if i' (Fin.last (k₀ + 1)) = 0 then (n + k₀ + 1) * iterDivDerivCoeff n k₀ (Fin.init i')
      else 0 := by
  let term := fun r : {r : Fin (k₀ + 1) → Fin (n + 1) // StrictMono r} ↦
    ∏ j : Fin (k₀ + 1), Nat.choose ((n - (r.1 j : ℕ)) - (k₀ - (j : ℕ)) -
      tailSum (fun m ↦ i' m.succ) j) (i' j.succ) * ((r.1 j : ℕ) + (j : ℕ) + 1)
  have hbij :
      (∑ r ∈ Finset.univ.filter
          (fun r : {r : Fin (k₀ + 1) → Fin (n + 1) // StrictMono r} ↦
            ¬ (r.1 (Fin.last k₀) : ℕ) < n), term r) =
      ∑ r₀ : {r₀ : Fin k₀ → Fin n // StrictMono r₀},
        term ⟨Fin.snoc (fun j₀ ↦ Fin.castSucc (r₀.1 j₀)) (Fin.last n), fun a b hab ↦ by
          induction a using Fin.lastCases with
          | last => exact absurd hab (not_lt_of_ge (Fin.le_last b))
          | cast a₀ =>
            induction b using Fin.lastCases with
            | last => simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last]
            | cast b₀ => simpa [Fin.snoc_castSucc] using
                Fin.castSucc_lt_castSucc_iff.mpr (r₀.2 (Fin.castSucc_lt_castSucc_iff.mp hab))⟩ := by
    symm
    refine Finset.sum_bij (fun r₀ _ ↦ ⟨Fin.snoc (fun j₀ ↦ Fin.castSucc (r₀.1 j₀)) (Fin.last n), _⟩)
      (fun _ _ ↦ by simp) (fun a _ b _ hab ↦ Subtype.ext (funext fun j₀ ↦ by
        simpa [Fin.snoc_castSucc] using congrFun (Subtype.mk.inj hab) j₀.castSucc))
      (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
    have hlast_eq : (r.1 (Fin.last k₀) : ℕ) = n :=
      le_antisymm (Nat.lt_succ_iff.mp (r.1 (Fin.last k₀)).isLt) hr
    have hjlt : ∀ j₀ : Fin k₀, (r.1 j₀.castSucc : ℕ) < n := fun j₀ ↦ by
      have hlt := r.2 (Fin.castSucc_lt_last j₀); rw [Fin.lt_def, hlast_eq] at hlt; exact hlt
    refine ⟨⟨fun j₀ ↦ ⟨(r.1 j₀.castSucc : ℕ), hjlt j₀⟩,
      fun a b hab ↦ r.2 (Fin.castSucc_lt_castSucc_iff.mpr hab)⟩, Finset.mem_univ _,
      Subtype.ext (funext fun j ↦ ?_)⟩
    induction j using Fin.lastCases with
    | last => exact Fin.ext (by simp [hlast_eq]) | cast _ => exact Fin.ext (by simp)
  change (∑ r ∈ _, term r) = _; rw [hbij]
  have hsucc_last : (Fin.last k₀).succ = Fin.last (k₀ + 1) := rfl
  split_ifs with hlast0
  · rw [iterDivDerivCoeff_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    dsimp [term]; rw [Fin.prod_univ_castSucc]
    have htail_last : tailSum (fun m ↦ i' m.succ) (Fin.last k₀) = 0 := by
      simp [tailSum, not_lt_of_ge (Fin.le_last _)]
    rw [hsucc_last, hlast0, htail_last]
    simp only [Fin.snoc_last, Fin.val_last, Nat.sub_self, Nat.choose_zero_right, one_mul]
    rw [mul_comm]; congr 1; refine Finset.prod_congr rfl fun j₀ _ ↦ ?_
    have hsub : (n - (r₀.1 j₀ : ℕ)) - (k₀ - (j₀ : ℕ)) =
        (n - 1 - (r₀.1 j₀ : ℕ)) - (k₀ - 1 - (j₀ : ℕ)) := by
      have hr := (r₀.1 j₀).isLt; have hj := j₀.isLt; omega
    have htail : tailSum (fun m ↦ i' m.succ) j₀.castSucc =
        ∑ m ∈ Finset.univ.filter (fun m : Fin k₀ ↦ j₀ < m), (Fin.init i') m.succ := by
      simp only [tailSum, Finset.sum_filter, Fin.sum_univ_castSucc, Fin.castSucc_lt_last,
        ↓reduceIte, hsucc_last, hlast0, add_zero]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [Fin.init, Fin.castSucc_lt_castSucc_iff]
    simp [Fin.init, hsub, htail]
  · refine Finset.sum_eq_zero fun r₀ _ ↦ ?_; dsimp [term]; rw [Fin.prod_univ_castSucc, hsucc_last]
    simp only [Fin.snoc_last, Fin.val_last, Nat.sub_self, Nat.zero_sub,
      Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hlast0), zero_mul, mul_zero]

private lemma iterDivDerivCoeff_succ {n k₀ : ℕ} (i' : Fin (k₀ + 2) → ℕ)
    (hsum : ∑ m : Fin (k₀ + 2), i' m = n - k₀) :
    iterDivDerivCoeff (n + 1) (k₀ + 1) i' =
      (∑ q ∈ Finset.univ.filter (fun q : Fin (k₀ + 2) ↦ 1 ≤ i' q),
        iterDivDerivCoeff n (k₀ + 1) (decrAt i' q)) +
      if i' (Fin.last (k₀ + 1)) = 0 then (n + k₀ + 1) * iterDivDerivCoeff n k₀ (Fin.init i')
      else 0 := by
  rw [iterDivDerivCoeff_def]
  change (∑ r : {r : Fin (k₀ + 1) → Fin (n + 1) // StrictMono r}, ∏ j : Fin (k₀ + 1),
    Nat.choose ((n - (r.1 j : ℕ)) - (k₀ - (j : ℕ)) - tailSum (fun m ↦ i' m.succ) j)
      (i' j.succ) * ((r.1 j : ℕ) + (j : ℕ) + 1)) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : {r : Fin (k₀ + 1) → Fin (n + 1) // StrictMono r} ↦ (r.1 (Fin.last k₀) : ℕ) < n),
    iterDivDerivCoeff_succ_init i' hsum, iterDivDerivCoeff_succ_last]
private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} :
    ∀ {n k : ℕ}, ContDiffAt ℝ n f x → k ≤ n → ContDiffAt ℝ (n - k : ℕ) (iteratedDeriv k f) x
  | _, 0, hf, _ => by simpa using hf
  | n + 1, k + 1, hf, hk => by
    rw [iteratedDeriv_succ']
    have hdf : ContDiffAt ℝ (n : ℕ) (deriv f) x :=
      hf.derivWithin (m := (n : ℕ)) (by exact_mod_cast le_rfl)
    simpa [Nat.succ_sub_succ_eq_sub] using
      contDiffAt_iteratedDeriv hdf (Nat.le_of_succ_le_succ hk)
private lemma hasDerivAt_iteratedDeriv_of_lt {f : ℝ → ℝ} {x : ℝ} {n k : ℕ}
    (hf : ContDiffAt ℝ n f x) (hk : k < n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  have hne : ((n - k : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n - k ≠ 0 by omega)
  exact ((contDiffAt_iteratedDeriv hf hk.le).differentiableAt hne).hasDerivAt
private def iterDivDerivNum (P Q : ℝ → ℝ) (k : ℕ) (i : Fin (k + 1) → ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv (i 0) P x * ∏ j : Fin k, iteratedDeriv (i j.succ + 1) Q x
private def incrAt {M : ℕ} (i : Fin M → ℕ) (q m : Fin M) : ℕ := if m = q then i m + 1 else i m
private lemma hasDerivAt_iterDivDerivNum {P Q : ℝ → ℝ} {x : ℝ} {n k : ℕ}
    {i : Fin (k + 1) → ℕ} (hk : k ≤ n) (hi : ∑ m : Fin (k + 1), i m = n - k)
    (hP : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) P x)
    (hQ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Q x) :
    HasDerivAt (iterDivDerivNum P Q k i)
      (∑ q : Fin (k + 1), iterDivDerivNum P Q k (incrAt i q) x) x := by
  let fac : Fin (k + 1) → ℝ → ℝ :=
    Fin.cases (iteratedDeriv (i 0) P) (fun j ↦ iteratedDeriv (i j.succ + 1) Q)
  let dfac : Fin (k + 1) → ℝ :=
    Fin.cases (iteratedDeriv (i 0 + 1) P x) (fun j ↦ iteratedDeriv (i j.succ + 2) Q x)
  have hprod_eq : iterDivDerivNum P Q k i = (∏ m : Fin (k + 1), fac m) := by
    ext y; simp [iterDivDerivNum, fac, Fin.prod_univ_succ]
  have hdfac : ∀ m : Fin (k + 1), HasDerivAt (fac m) (dfac m) x := fun m ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) m
    · have hi0 : i 0 ≤ n - k :=
        hi ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      exact hasDerivAt_iteratedDeriv_of_lt hP (by omega)
    · have hij : i j.succ ≤ n - k :=
        hi ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j.succ)
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ j))
      change HasDerivAt (iteratedDeriv (i j.succ + 1) Q) (iteratedDeriv (i j.succ + 2) Q x) x
      exact hasDerivAt_iteratedDeriv_of_lt hQ (by omega)
  rw [hprod_eq]
  refine (HasDerivAt.finsetProd (u := Finset.univ) (fun m _ ↦ hdfac m)).congr_deriv ?_
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let fac' : Fin (k + 1) → ℝ :=
    Fin.cases (iteratedDeriv (incrAt i q 0) P x) (fun j ↦ iteratedDeriv (incrAt i q j.succ + 1) Q x)
  have hnum' : iterDivDerivNum P Q k (incrAt i q) x = ∏ m : Fin (k + 1), fac' m := by
    simp [iterDivDerivNum, fac', Fin.prod_univ_succ]
  rw [hnum', ← Finset.mul_prod_erase Finset.univ fac' (Finset.mem_univ q), mul_comm, smul_eq_mul]
  congr 1
  · refine Finset.prod_congr rfl fun m hm ↦ ?_; have hmq : m ≠ q := (Finset.mem_erase.mp hm).1
    cases m using Fin.cases <;> simp [fac, fac', incrAt, hmq]
  · cases q using Fin.cases <;> simp [dfac, fac', incrAt]
private lemma iterDivDerivNum_snoc_zero (P Q : ℝ → ℝ) (k : ℕ) (i : Fin (k + 1) → ℕ) (x : ℝ) :
    iterDivDerivNum P Q k i x * deriv Q x = iterDivDerivNum P Q (k + 1) (Fin.snoc i 0) x := by
  have h0 : (Fin.snoc i 0 : Fin (k + 2) → ℕ) 0 = i 0 := by simp [Fin.snoc]
  simp only [iterDivDerivNum, h0, Fin.prod_univ_castSucc, mul_assoc]; congr 2
  · exact Finset.prod_congr rfl fun j _ ↦ by
      have hsc : j.succ.castSucc = j.castSucc.succ := rfl
      rw [← hsc, Fin.snoc_castSucc (α := fun _ ↦ ℕ) (i := j.succ)]
  · change deriv Q x = iteratedDeriv ((Fin.snoc i 0 : Fin (k + 2) → ℕ) (Fin.last (k + 1)) + 1) Q x
    rw [Fin.snoc_last, zero_add, iteratedDeriv_one]
private lemma sum_antidiagonalTuple_incrAt {n k : ℕ} (hk : k ≤ n) (C T : (Fin (k + 1) → ℕ) → ℝ) :
    (∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - k),
        C i * ∑ q : Fin (k + 1), T (incrAt i q)) =
      ∑ i' ∈ Finset.Nat.antidiagonalTuple (k + 1) (n + 1 - k),
        (∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ 1 ≤ i' q), C (decrAt i' q)) * T i' := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_product' (s := Finset.Nat.antidiagonalTuple (k + 1) (n - k))
      (t := (Finset.univ : Finset (Fin (k + 1))))]
  have hrhs_eq :
      (∑ i' ∈ Finset.Nat.antidiagonalTuple (k + 1) (n + 1 - k),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ 1 ≤ i' q), C (decrAt i' q) * T i') =
      ∑ p' ∈ (Finset.Nat.antidiagonalTuple (k + 1) (n + 1 - k) ×ˢ
          (Finset.univ : Finset (Fin (k + 1)))).filter (fun p' ↦ 1 ≤ p'.1 p'.2),
        C (decrAt p'.1 p'.2) * T p'.1 := by
    rw [Finset.sum_filter]; symm; rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i' _ ↦ by rw [Finset.sum_filter]
  rw [hrhs_eq]
  refine Finset.sum_bij' (fun p _ ↦ (incrAt p.1 p.2, p.2)) (fun p' _ ↦ (decrAt p'.1 p'.2, p'.2))
    (fun p hp ↦ ?_) (fun p' hp' ↦ ?_)
    (fun p _ ↦ Prod.ext (funext fun m ↦ by by_cases hm : m = p.2 <;> simp [decrAt, incrAt, hm]) rfl)
    (fun p' hp' ↦ Prod.ext (funext fun m ↦ ?_) rfl) (fun p _ ↦ ?_)
  · simp only [Finset.mem_product, Finset.Nat.mem_antidiagonalTuple, Finset.mem_univ, and_true,
      Finset.mem_filter] at hp ⊢
    have hdec : decrAt (incrAt p.1 p.2) p.2 = p.1 :=
      funext fun m ↦ by by_cases hm : m = p.2 <;> simp [decrAt, incrAt, hm]
    have hs := sum_decrAt (incrAt p.1 p.2) p.2 (by simp [incrAt]); rw [hdec, hp] at hs
    exact ⟨by omega, by simp [incrAt]⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_univ, and_true] at hp' ⊢; have := sum_decrAt p'.1 p'.2 hp'.2; omega
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_univ, and_true] at hp'
    by_cases hmq : m = p'.2 <;> [subst hmq; skip]
    · simp [incrAt, decrAt]; have := hp'.2; omega
    · simp [incrAt, decrAt, hmq]
  · simp [show decrAt (incrAt p.1 p.2) p.2 = p.1 from
      funext fun m ↦ by by_cases hm : m = p.2 <;> simp [decrAt, incrAt, hm]]
private lemma sum_antidiagonalTuple_snoc_zero (M k₀ : ℕ) (C : (Fin (k₀ + 1) → ℕ) → ℕ)
    (T : (Fin (k₀ + 2) → ℕ) → ℝ) :
    (∑ i ∈ Finset.Nat.antidiagonalTuple (k₀ + 1) M, (C i : ℝ) * T (Fin.snoc i 0)) =
      ∑ i' ∈ Finset.Nat.antidiagonalTuple (k₀ + 2) M,
        ((if i' (Fin.last (k₀ + 1)) = 0 then C (Fin.init i') else 0 : ℕ) : ℝ) * T i' := by
  have hfilt : (∑ i' ∈ Finset.Nat.antidiagonalTuple (k₀ + 2) M,
        ((if i' (Fin.last (k₀ + 1)) = 0 then C (Fin.init i') else 0 : ℕ) : ℝ) * T i') =
      ∑ i' ∈ (Finset.Nat.antidiagonalTuple (k₀ + 2) M).filter
          (fun i' ↦ i' (Fin.last (k₀ + 1)) = 0), (C (Fin.init i') : ℝ) * T i' := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hfilt]
  refine Finset.sum_bij (fun i _ ↦ Fin.snoc i 0) (fun i hi ↦ ?_)
    (fun a _ b _ hab ↦ funext fun m ↦ by simpa [Fin.snoc_castSucc] using congrFun hab m.castSucc)
    (fun i' hi' ↦ ?_) (fun i _ ↦ by rw [Fin.init_snoc])
  · simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hi ⊢; refine ⟨?_, by simp⟩
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]; simpa [Fin.snoc_castSucc] using hi
  · simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hi'
    refine ⟨Fin.init i', ?_, by simpa [hi'.2] using Fin.snoc_init_self i'⟩
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hs := hi'.1; rw [Fin.sum_univ_castSucc, hi'.2, add_zero] at hs; exact hs

/-- Sharp repair of Lemma 6.6 (, `appendix.tex:402-484`): for $P, Q : \mathbb{R}
\to \mathbb{R}$ that are $C^n$ at $x$ with $Q(x) \neq 0$, $f_Q^n(P)(x)$ expands as a signed sum
over $0 \le k \le n$ and tuples $(i_0, \dots, i_k)$ summing to $n - k$ with weights
`iterDivDerivCoeff n k i`. -/
theorem lemma_EHT_1 {P Q : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hP : ContDiffAt ℝ n P x) (hQ : ContDiffAt ℝ n Q x) (hQx : Q x ≠ 0) :
    iterDivDeriv Q n P x =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k *
        ∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - k),
          (iterDivDerivCoeff n k i : ℝ) *
            (iteratedDeriv (i 0) P x * ∏ j : Fin k, iteratedDeriv (i j.succ + 1) Q x) /
            Q x ^ (n + k) := by
  induction n generalizing x with
  | zero => simp [Finset.Nat.antidiagonalTuple_one]
  | succ n ih =>
    let term (k : ℕ) (i : Fin (k + 1) → ℕ) (y : ℝ) : ℝ :=
      (iterDivDerivCoeff n k i : ℝ) * iterDivDerivNum P Q k i y / Q y ^ (n + k + 1)
    let derivTerm (k : ℕ) (i : Fin (k + 1) → ℕ) : ℝ :=
      (iterDivDerivCoeff n k i : ℝ) *
        (∑ q : Fin (k + 1), iterDivDerivNum P Q k (incrAt i q) x / Q x ^ (n + 1 + k)) -
      (((n + k + 1) * iterDivDerivCoeff n k i : ℕ) : ℝ) *
        (iterDivDerivNum P Q (k + 1) (Fin.snoc i 0) x / Q x ^ (n + 1 + (k + 1)))
    have hP_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n : ℕ) P y :=
      (hP.of_le (by exact_mod_cast Nat.le_succ n)).eventually (by simp)
    have hQ_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n : ℕ) Q y :=
      (hQ.of_le (by exact_mod_cast Nat.le_succ n)).eventually (by simp)
    have hEq : (fun y ↦ iterDivDeriv Q n P y / Q y) =ᶠ[𝓝 x]
        fun y ↦ ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k *
          ∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - k), term k i y := by
      filter_upwards [hP_ev, hQ_ev, hQ.continuousAt.eventually_ne hQx] with y hyP hyQ hyQx
      rw [ih hyP hyQ hyQx, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_div_assoc, Finset.sum_div]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [div_div, ← pow_succ]; rfl
    have hdQ : HasDerivAt Q (deriv Q x) x :=
      (hQ.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)).hasDerivAt
    have hd_all : HasDerivAt
        (fun y ↦ ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k *
          ∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - k), term k i y)
        (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k *
          ∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - k), derivTerm k i) x := by
      have h_out := HasDerivAt.sum (u := Finset.range (n + 1))
          (A := fun k y ↦ (-1 : ℝ) ^ k *
            ∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - k), term k i y)
          (A' := fun k ↦ (-1 : ℝ) ^ k *
            ∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - k), derivTerm k i) (x := x)
          fun k hk ↦ ?_
      · convert h_out using 1; ext y; simp
      · have h_in := HasDerivAt.sum (u := Finset.Nat.antidiagonalTuple (k + 1) (n - k))
            (A := fun i y ↦ term k i y) (A' := fun i ↦ derivTerm k i) (x := x) fun i hi ↦ ?_
        · convert h_in.const_mul ((-1 : ℝ) ^ k) using 1; ext y; simp
        · have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hisum : ∑ m : Fin (k + 1), i m = n - k := Finset.Nat.mem_antidiagonalTuple.mp hi
          have hd_num := hasDerivAt_iterDivDerivNum hkle hisum hP hQ
          have hd_pow : HasDerivAt (fun y ↦ Q y ^ (n + k + 1))
              (((n + k + 1 : ℕ) : ℝ) * Q x ^ (n + k) * deriv Q x) x := by
            convert hdQ.pow (n + k + 1) using 1; rw [Nat.add_sub_cancel]
          refine ((hd_num.const_mul (iterDivDerivCoeff n k i : ℝ)).div hd_pow
            (pow_ne_zero _ hQx)).congr_deriv ?_
          dsimp only [derivTerm]; rw [← iterDivDerivNum_snoc_zero]
          have hpow1 : Q x ^ (n + k + 1) = Q x ^ (n + k) * Q x := pow_succ _ _
          have hpow2 : Q x ^ (n + 1 + (k + 1)) = Q x ^ (n + k + 1) * Q x := by
            rw [show n + 1 + (k + 1) = (n + k + 1) + 1 by omega, pow_succ]
          have hpow3 : Q x ^ (n + 1 + k) = Q x ^ (n + k + 1) := by
            rw [show n + 1 + k = n + k + 1 by omega]
          push_cast; rw [hpow3, hpow2, ← Finset.sum_div]; field_simp [hQx]; rw [hpow1]; ring
    rw [iterDivDeriv_succ_apply, hEq.deriv_eq, hd_all.deriv]; dsimp only [derivTerm]
    simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    have hsum1 :
        (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k *
          ∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - k), (iterDivDerivCoeff n k i : ℝ) *
            ∑ q : Fin (k + 1), iterDivDerivNum P Q k (incrAt i q) x / Q x ^ (n + 1 + k)) =
        ∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k *
          ∑ i' ∈ Finset.Nat.antidiagonalTuple (k + 1) (n + 1 - k),
            (∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ 1 ≤ i' q),
              (iterDivDerivCoeff n k (decrAt i' q) : ℝ)) *
              (iterDivDerivNum P Q k i' x / Q x ^ (n + 1 + k)) := by
      rw [Finset.sum_range_succ (n := n + 1)]
      have hlast0 : ∑ i' ∈ Finset.Nat.antidiagonalTuple (n + 1 + 1) (n + 1 - (n + 1)),
          (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1 + 1) ↦ 1 ≤ i' q),
            (iterDivDerivCoeff n (n + 1) (decrAt i' q) : ℝ)) *
            (iterDivDerivNum P Q (n + 1) i' x / Q x ^ (n + 1 + (n + 1))) = 0 := by
        simp [Finset.Nat.antidiagonalTuple_zero_right]
      rw [hlast0, mul_zero, add_zero]; refine Finset.sum_congr rfl fun k hk ↦ congrArg _ ?_
      simpa only [Finset.sum_div] using sum_antidiagonalTuple_incrAt
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (fun i ↦ (iterDivDerivCoeff n k i : ℝ))
        (fun i ↦ iterDivDerivNum P Q k i x / Q x ^ (n + 1 + k))
    have hsum2 :
        (∑ k₀ ∈ Finset.range (n + 1), -((-1 : ℝ) ^ k₀ *
          ∑ i ∈ Finset.Nat.antidiagonalTuple (k₀ + 1) (n - k₀),
            (((n + k₀ + 1) * iterDivDerivCoeff n k₀ i : ℕ) : ℝ) *
              (iterDivDerivNum P Q (k₀ + 1) (Fin.snoc i 0) x / Q x ^ (n + 1 + (k₀ + 1))))) =
        ∑ k₀ ∈ Finset.range (n + 1), (-1 : ℝ) ^ (k₀ + 1) *
          ∑ i' ∈ Finset.Nat.antidiagonalTuple (k₀ + 1 + 1) (n - k₀),
            ((if i' (Fin.last (k₀ + 1)) = 0 then
                (n + k₀ + 1) * iterDivDerivCoeff n k₀ (Fin.init i') else 0 : ℕ) : ℝ) *
              (iterDivDerivNum P Q (k₀ + 1) i' x / Q x ^ (n + 1 + (k₀ + 1))) := by
      refine Finset.sum_congr rfl fun k₀ _ ↦ ?_; rw [pow_succ, mul_neg_one, neg_mul, neg_inj]
      congr 1; simpa [Nat.cast_mul, Nat.cast_add] using sum_antidiagonalTuple_snoc_zero (n - k₀) k₀
        (fun i ↦ (n + k₀ + 1) * iterDivDerivCoeff n k₀ i)
        (fun i' ↦ iterDivDerivNum P Q (k₀ + 1) i' x / Q x ^ (n + 1 + (k₀ + 1)))
    rw [hsum1, hsum2, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1),
      add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, ← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun i' hi' ↦ ?_
      have hcoeff := iterDivDerivCoeff_succ i' (Finset.Nat.mem_antidiagonalTuple.mp hi')
      have hcast : (iterDivDerivCoeff (n + 1) (k₀ + 1) i' : ℝ) =
          (∑ q ∈ Finset.univ.filter (fun q : Fin (k₀ + 2) ↦ 1 ≤ i' q),
            (iterDivDerivCoeff n (k₀ + 1) (decrAt i' q) : ℝ)) +
          ((if i' (Fin.last (k₀ + 1)) = 0 then
              (n + k₀ + 1) * iterDivDerivCoeff n k₀ (Fin.init i') else 0 : ℕ) : ℝ) := by
        rw [hcoeff]; push_cast; rfl
      rw [← add_mul, ← hcast, mul_div_assoc]; rfl
    · simp only [Nat.sub_zero, pow_zero, one_mul, iterDivDerivCoeff_zero_right, Nat.cast_one]
      refine Finset.sum_congr rfl fun i' hi' ↦ ?_
      have hfilt : Finset.univ.filter (fun q : Fin (0 + 1) ↦ 1 ≤ i' q) = Finset.univ := by
        ext q; fin_cases q
        have h := Finset.Nat.mem_antidiagonalTuple.mp hi'; simp at h; simp [h]
      rw [hfilt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp [iterDivDerivNum]

/-- Inner-sum coefficient literally printed in Lemma 6.6 (,
`appendix.tex:405-407`), summing $\prod_{j=1}^k (n_j + j)$ over $0 < n_1 < \dots < n_k < n$
with $n_j \le j + \sum_{m=0}^{j-1} i_m$. -/
def paperIterDivDerivCoeff (n k : ℕ) (i : Fin (k + 1) → ℕ) : ℕ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin k → Fin n ↦
      StrictMono m ∧ ∀ j : Fin k, 0 < (m j : ℕ) ∧ (m j : ℕ) ≤ (j : ℕ) + 1 +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ (r : ℕ) ≤ (j : ℕ)), i r),
    ∏ j : Fin k, ((m j : ℕ) + (j : ℕ) + 1)

/-- Polynomial counterexample to the literal coefficient formula in Lemma 6.6 (,
`appendix.tex:405-407`): for $P(x) = 1$, $Q(x) = x$, $n = 1$, and $x = 3/2 \in (1, 2)$,
$f_Q^1(P)(3/2) = -4/9$ while the printed sum vanishes since $0 < n_1 < 1$ is empty. -/
theorem not_lemma_EHT_1_paper :
    let Ppoly : Polynomial ℝ := 1; let Qpoly : Polynomial ℝ := Polynomial.X
    let P : ℝ → ℝ := fun y ↦ Ppoly.eval y; let Q : ℝ → ℝ := fun y ↦ Qpoly.eval y
    let I : Set ℝ := Set.Ioo 1 2; let x : ℝ := 3 / 2
    (∀ y ∈ I, Q y ≠ 0) ∧ (∀ y ∈ I, |P y| ≤ 1) ∧ x ∈ I ∧ iterDivDeriv Q 1 P x = -4 / 9 ∧
      (∑ k ∈ Finset.range (1 + 1), (-1 : ℝ) ^ k *
        ∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (1 - k), (paperIterDivDerivCoeff 1 k i : ℝ) *
          (iteratedDeriv (i 0) P x * ∏ j : Fin k, iteratedDeriv (i j.succ + 1) Q x) /
          Q x ^ (1 + k)) = 0 ∧
      iterDivDeriv Q 1 P x ≠ ∑ k ∈ Finset.range (1 + 1), (-1 : ℝ) ^ k *
        ∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (1 - k), (paperIterDivDerivCoeff 1 k i : ℝ) *
          (iteratedDeriv (i 0) P x * ∏ j : Fin k, iteratedDeriv (i j.succ + 1) Q x) /
          Q x ^ (1 + k) := by
  dsimp only; simp only [Polynomial.eval_one, Polynomial.eval_X]
  have hiter : iterDivDeriv (fun y : ℝ ↦ y) 1 (fun _ : ℝ ↦ (1 : ℝ)) (3 / 2) = -4 / 9 := by
    rw [iterDivDeriv_one]
    have hi := (hasDerivAt_id (3 / 2 : ℝ)).fun_inv (by norm_num : (3 / 2 : ℝ) ≠ 0)
    rw [(by simpa [one_div] using hi.congr_deriv (by norm_num) :
      HasDerivAt (fun y : ℝ ↦ (1 : ℝ) / y) (-4 / 9) (3 / 2)).deriv]
  have hrhs : (∑ k ∈ Finset.range (1 + 1), (-1 : ℝ) ^ k *
        ∑ i ∈ Finset.Nat.antidiagonalTuple (k + 1) (1 - k), (paperIterDivDerivCoeff 1 k i : ℝ) *
          (iteratedDeriv (i 0) (fun _ : ℝ ↦ (1 : ℝ)) (3 / 2) *
            ∏ j : Fin k, iteratedDeriv (i j.succ + 1) (fun y : ℝ ↦ y) (3 / 2)) /
          (3 / 2 : ℝ) ^ (1 + k)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hk0 : iteratedDeriv 1 (fun _ : ℝ ↦ (1 : ℝ)) (3 / 2) = 0 := by
      rw [iteratedDeriv_one, deriv_const]
    have hk1 : paperIterDivDerivCoeff 1 1 0 = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have h0 := (hm.2 0).1; have hlt := (m 0).isLt; omega
    simp [Finset.Nat.antidiagonalTuple_one, Finset.Nat.antidiagonalTuple_zero_right, hk0, hk1]
  refine ⟨fun y hy ↦ by linarith [hy.1], fun _ _ ↦ by norm_num, by norm_num, hiter, hrhs, ?_⟩
  rw [hiter, hrhs]; norm_num

/-! ### Section 2: Higher Derivatives of the Heavy-Tail Phase -/

/-- Phase function $Q(g) = -g \left(\frac{m - g}{\eta}\right)^{b - 1}$ appearing in the heavy-tail
Laplace-type integrals (, `appendix.tex:488`). -/
def heavyPhase (η b m g : ℝ) : ℝ := -g * ((m - g) / η) ^ (b - 1)
theorem heavyPhase_def (η b m g : ℝ) : heavyPhase η b m g = -g * ((m - g) / η) ^ (b - 1) := by rfl
@[simp] theorem heavyPhase_zero (η b m : ℝ) : heavyPhase η b m 0 = 0 := by simp [heavyPhase]

/-- Exact first derivative of `heavyPhase η b m` on $(-\infty, m)$ for $\eta > 0$. -/
theorem hasDerivAt_heavyPhase {η b m g : ℝ} (hη : 0 < η) (hgm : g < m) :
    HasDerivAt (heavyPhase η b m) ((m - g) ^ (b - 2) / η ^ (b - 1) * (b * g - m)) g := by
  have hsub_pos : 0 < m - g := sub_pos.mpr hgm
  have hEq : (fun x ↦ -x * (m - x) ^ (b - 1) / η ^ (b - 1)) =ᶠ[𝓝 g] heavyPhase η b m := by
    filter_upwards [Iio_mem_nhds hgm] with x hx
    rw [heavyPhase_def, Real.div_rpow (sub_pos.mpr hx).le hη.le, mul_div_assoc]
  have hd_sub : HasDerivAt (fun x : ℝ ↦ m - x) (-1) g := by
    simpa using (hasDerivAt_const g m).fun_sub (hasDerivAt_id g)
  have hd_pow : HasDerivAt (fun x : ℝ ↦ (m - x) ^ (b - 1))
      ((b - 1) * (m - g) ^ (b - 2) * (-1)) g := by
    have h1 := hd_sub.rpow_const (p := b - 1) (Or.inl hsub_pos.ne')
    rw [show b - 1 - 1 = b - 2 by ring] at h1; exact h1.congr_deriv (by ring)
  have hd_div := (((hasDerivAt_id g).fun_neg).mul hd_pow).div_const (η ^ (b - 1))
  have hpow_split : (m - g) ^ (b - 1) = (m - g) ^ (b - 2) * (m - g) := by
    rw [← Real.rpow_add_one hsub_pos.ne' (b - 2)]; congr 1; ring
  refine (hd_div.congr_deriv ?_).congr_of_eventuallyEq hEq.symm
  dsimp only [id_eq]; rw [hpow_split]; ring

/-- Evaluation of `deriv (heavyPhase η b m) g` for $\eta > 0$ and $g < m$. -/
theorem deriv_heavyPhase {η b m g : ℝ} (hη : 0 < η) (hgm : g < m) :
    deriv (heavyPhase η b m) g = (m - g) ^ (b - 2) / η ^ (b - 1) * (b * g - m) :=
  (hasDerivAt_heavyPhase hη hgm).deriv

/-- Evaluation of `deriv (heavyPhase η b m) 0` for $\eta > 0$ and $m > 0$. -/
theorem deriv_heavyPhase_zero {η b m : ℝ} (hη : 0 < η) (hm : 0 < m) :
    deriv (heavyPhase η b m) 0 = -(m ^ (b - 1) / η ^ (b - 1)) := by
  rw [deriv_heavyPhase hη hm, sub_zero, mul_zero, zero_sub]
  have hpow : m ^ (b - 2) * m = m ^ (b - 1) := by
    rw [← Real.rpow_add_one hm.ne' (b - 2)]; congr 1; ring
  rw [mul_neg, div_mul_eq_mul_div, hpow, ← neg_div]

/-- Sharp repair of Lemma 6.7 (, `appendix.tex:487-534`): for every $\eta > 0$,
$b \in \mathbb{R}$, $n \ge 1$, and $g < m$, the $n$-th derivative of `heavyPhase η b m` at $g$ is
$(-1)^n \prod_{i=1}^{n-1} (b - i) \frac{(m - g)^{b - n - 1}}{\eta^{b - 1}} (n m - b g)$ without
truncating exponents to their positive part. -/
theorem lemma_EHT_2 {η b m g : ℝ} {n : ℕ} (hη : 0 < η) (hn : 1 ≤ n) (hgm : g < m) :
    iteratedDeriv n (heavyPhase η b m) g =
      (-1 : ℝ) ^ n * (∏ i ∈ Finset.Ico 1 n, (b - (i : ℝ))) *
        ((m - g) ^ (b - (n : ℝ) - 1) / η ^ (b - 1)) * ((n : ℝ) * m - b * g) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction k generalizing g with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty, mul_one, Nat.cast_one,
      iteratedDeriv_one, pow_one]
    rw [deriv_heavyPhase hη hgm, show b - 1 - 1 = b - 2 by ring]; ring
  | succ k ih =>
    have hEq : (fun x ↦ ((-1 : ℝ) ^ (1 + k) *
          (∏ i ∈ Finset.Ico 1 (1 + k), (b - (i : ℝ))) / η ^ (b - 1)) *
        ((m - x) ^ (b - ((1 + k : ℕ) : ℝ) - 1) * (((1 + k : ℕ) : ℝ) * m - b * x))) =ᶠ[𝓝 g]
        iteratedDeriv (1 + k) (heavyPhase η b m) := by
      filter_upwards [Iio_mem_nhds hgm] with x hx; rw [ih hx]; ring
    have hsub_pos : 0 < m - g := sub_pos.mpr hgm
    let c : ℝ := (-1 : ℝ) ^ (1 + k) * (∏ i ∈ Finset.Ico 1 (1 + k), (b - (i : ℝ))) / η ^ (b - 1)
    let p : ℝ := b - ((1 + k : ℕ) : ℝ) - 1
    have hd_sub : HasDerivAt (fun x : ℝ ↦ m - x) (-1) g := by
      simpa using (hasDerivAt_const g m).fun_sub (hasDerivAt_id g)
    have hd_pow : HasDerivAt (fun x : ℝ ↦ (m - x) ^ p) (p * (m - g) ^ (p - 1) * (-1)) g := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        hd_sub.rpow_const (p := p) (Or.inl hsub_pos.ne')
    have hd_lin : HasDerivAt (fun x : ℝ ↦ ((1 + k : ℕ) : ℝ) * m - b * x) (-b) g := by
      simpa using (hasDerivAt_const g (((1 + k : ℕ) : ℝ) * m)).fun_sub
        ((hasDerivAt_id g).const_mul b)
    have hd_prod := ((hd_pow.mul hd_lin).const_mul c).congr_of_eventuallyEq hEq.symm
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, iteratedDeriv_succ, hd_prod.deriv]
    have hpow_split : (m - g) ^ p = (m - g) ^ (p - 1) * (m - g) := by
      rw [← Real.rpow_add_one hsub_pos.ne' (p - 1), sub_add_cancel]
    have hp_sub : p - 1 = b - (((1 + k) + 1 : ℕ) : ℝ) - 1 := by dsimp [p]; push_cast; ring
    rw [Finset.prod_Ico_succ_top (Nat.le_add_right 1 k), pow_succ, hpow_split, hp_sub]
    dsimp [c, p]; push_cast; ring

/-- Counterexample to the positive-part truncated exponent formula in Lemma 6.7
(, `appendix.tex:490`): at $b = 5/2 > 2$, $\eta = 1 > 0$, $m = 2$, $g = 0 < m$,
and $n = 2$ ($b \neq n$), replacing $b - n - 1 = -1/2$ by $(b - n - 1)_+ = 0$ yields $6$ whereas
$Q^{(2)}(0) = 6 \cdot 2^{-1/2} \neq 6$. -/
theorem not_lemma_EHT_2_paper :
    let η : ℝ := 1; let b : ℝ := 5 / 2; let m : ℝ := 2; let g : ℝ := 0
    0 < η ∧ 2 < b ∧ g < m ∧ b ≠ (2 : ℝ) ∧ iteratedDeriv 2 (heavyPhase η b m) g ≠
      (∏ i ∈ Finset.Ico (1 : ℕ) 2, max (b - (i : ℝ)) 0) * (-1 : ℝ) ^ 2 *
        ((m - g) ^ max (b - 2 - 1) 0 / η ^ (b - 1)) * (2 * m - b * g) := by
  dsimp only; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [lemma_EHT_2 (by norm_num) (by norm_num) (by norm_num)]
  have hIco : Finset.Ico (1 : ℕ) 2 = {1} := rfl
  rw [hIco, Finset.prod_singleton, Finset.prod_singleton,
    show max ((5 : ℝ) / 2 - ((1 : ℕ) : ℝ)) 0 = 3 / 2 by norm_num,
    show max ((5 : ℝ) / 2 - 2 - 1) 0 = 0 by norm_num,
    show (5 : ℝ) / 2 - (2 : ℕ) - 1 = -1 / 2 by norm_num, Real.rpow_zero, Real.one_rpow]
  have hlt : (2 : ℝ) ^ (-1 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  intro heq; linarith
end Papers.arxiv_2505_23445
