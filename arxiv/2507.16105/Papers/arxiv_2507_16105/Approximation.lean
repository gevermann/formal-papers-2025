module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Cavalar, Mika Göös, Artur Riazanov,
   Anastasia Sofronova, Dmitry Sokolov, "Monotone Circuit Complexity of Matching",
   arXiv:2507.16105, https://arxiv.org/abs/2507.16105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Complexity
public import Papers.arxiv_2507_16105.MatchingSunflower

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Razborov Approximation Method and Theorem 1

Formalizes Section 3 (`sec:approximation`, `sec:proof-correlation`, `sec:proof-approx`) and
Theorem 1 (`thm:main`) of Cavalar, Göös, Riazanov, Sofronova, and Sokolov, *Monotone Circuit
Complexity of Matching* (`arXiv:2507.16105`) under standard Lean axioms.

## Main declarations

- `matchingProb_termEval_eq`, `claim_match`: Claim 2 (`claim:match`) bounding the probability that
  a uniform perfect matching contains a fixed $\ell$-matching $M$ by $(e/n)^\ell$.
- `lem_dnfs_are_dumb_bound`, `lem_dnfs_are_dumb`: Lemma 4 (`lem:dnfs-are-dumb-intro`) bounding the
  agreement of any $r$-small matching DNF with $\mathrm{Match}_n$ under $\mathcal{D}$.
- `pluck`, `pluck_isKRDNF`, `dnfEval_le_pluck`, `oddCutProb_pluck_gt_le`, `claim_pluck_of_card_le`,
  `claim_pluck`: Algorithm 1 (`alg:pluck`), Claim 3 (`claim:pluck`), and `(eq:pluck)`.
- `orGate_approx_oddCutProb`, `orGate_approx_matchingProb`, `andGate_approx_oddCutProb`,
  `andGate_approx_matchingProb`: gate-level error bounds `(eq:0)` and `(eq:1)`.
- `circuitApproxDNF`, `lem_dnfs_approximate_bound`, `lem_dnfs_approximate`: Lemma 3
  (`lem:dnfs-approximate-intro`) approximating small monotone circuits by $(w, r)$-DNFs.
- `thm_main_on_suppD`, `thm_main`, `thm_main_ecomplexity`, `thm_main_witness`: Theorem 1
  (`thm:main`) proving monotone circuit size $2^{n^{1/3 - o(1)}}$ for bipartite perfect matching.
-/

namespace Papers.arxiv_2507_16105

public section

open scoped BigOperators Finset
open PaperLib Cslib Cslib.Circuits

/-! ### 1. Claim 2 (`claim:match`) and Lemma 4 (`lem:dnfs-are-dumb-intro`) -/

private lemma card_perm_containing_matching {n ℓ : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPartialMatching M) (hcard : M.card = ℓ) :
    #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ ∀ e ∈ M, π e.1 = e.2) =
      (n - ℓ).factorial := by
  classical
  let UL : Finset (Fin n) := M.image Prod.fst
  let UR : Finset (Fin n) := M.image Prod.snd
  have hUL : UL.card = ℓ := by
    rw [Finset.card_image_of_injOn (fun _ h1 _ h2 h ↦ hM.injOn_fst h1 h2 h), hcard]
  have hUR : UR.card = ℓ := by
    rw [Finset.card_image_of_injOn (fun _ h1 _ h2 h ↦ hM.injOn_snd h1 h2 h), hcard]
  have hmemUL : ∀ i : Fin n, i ∈ UL ↔ ∃ j : Fin n, (i, j) ∈ M := fun i ↦ by
    simp [UL, Prod.exists]
  have hmemUR : ∀ j : Fin n, j ∈ UR ↔ ∃ i : Fin n, (i, j) ∈ M := fun j ↦ by
    simp [UR, Prod.exists]
  have hiff_of_contains : ∀ (π : Equiv.Perm (Fin n)), (∀ e ∈ M, π e.1 = e.2) →
      ∀ i : Fin n, π i ∈ UR ↔ i ∈ UL := fun π hπ i ↦ by
    have hsub : UL.image π ⊆ UR := Finset.image_subset_iff.mpr fun i' hi' ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi'
      exact Finset.mem_image.mpr ⟨e, he, (hπ e he).symm⟩
    have himg : UL.image π = UR := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ π.injective, hUL, hUR])
    rw [← himg, Finset.mem_image]
    exact ⟨fun ⟨i', hi', hEq⟩ ↦ π.injective hEq ▸ hi', fun hi ↦ ⟨i, hi, rfl⟩⟩
  let fwd : ∀ π : Equiv.Perm (Fin n),
      π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ ∀ e ∈ M, π e.1 = e.2) →
      (↥ULᶜ ≃ ↥URᶜ) := fun π hπ ↦
    let hiff := hiff_of_contains π (Finset.mem_filter.mp hπ).2
    { toFun := fun x ↦ ⟨π x.1, Finset.mem_compl.mpr fun h ↦
        Finset.mem_compl.mp x.2 ((hiff x.1).mp h)⟩
      invFun := fun y ↦ ⟨π.symm y.1, Finset.mem_compl.mpr fun h ↦
        Finset.mem_compl.mp y.2 (by simpa using (hiff (π.symm y.1)).mpr h)⟩
      left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1) }
  let toF (σ : ↥ULᶜ ≃ ↥URᶜ) (i : Fin n) : Fin n :=
    if h : ∃ j : Fin n, (i, j) ∈ M then h.choose
    else (σ ⟨i, Finset.mem_compl.mpr ((hmemUL i).not.mpr h)⟩).1
  let invF (σ : ↥ULᶜ ≃ ↥URᶜ) (j : Fin n) : Fin n :=
    if h : ∃ i : Fin n, (i, j) ∈ M then h.choose
    else (σ.symm ⟨j, Finset.mem_compl.mpr ((hmemUR j).not.mpr h)⟩).1
  have hleft (σ : ↥ULᶜ ≃ ↥URᶜ) (i : Fin n) : invF σ (toF σ i) = i := by
    by_cases h : ∃ j : Fin n, (i, j) ∈ M
    · have hj₀ : (i, h.choose) ∈ M := h.choose_spec
      have h' : ∃ i' : Fin n, (i', h.choose) ∈ M := ⟨i, hj₀⟩
      simp only [toF, h, ↓reduceDIte, invF, h']
      exact (Prod.ext_iff.mp (hM.injOn_snd h'.choose_spec hj₀ rfl)).1
    · let x : ↥ULᶜ := ⟨i, Finset.mem_compl.mpr ((hmemUL i).not.mpr h)⟩
      have h' : ¬ ∃ i' : Fin n, (i', (σ x).1) ∈ M :=
        (hmemUR (σ x).1).not.mp (Finset.mem_compl.mp (σ x).2)
      simp only [toF, h, ↓reduceDIte]
      change invF σ (σ x).1 = x.1
      simp only [invF, h', ↓reduceDIte]
      exact congrArg Subtype.val (σ.symm_apply_apply x)
  have hright (σ : ↥ULᶜ ≃ ↥URᶜ) (j : Fin n) : toF σ (invF σ j) = j := by
    by_cases h : ∃ i : Fin n, (i, j) ∈ M
    · have hi₀ : (h.choose, j) ∈ M := h.choose_spec
      have h' : ∃ j' : Fin n, (h.choose, j') ∈ M := ⟨j, hi₀⟩
      simp only [invF, h, ↓reduceDIte, toF, h']
      exact (Prod.ext_iff.mp (hM.injOn_fst h'.choose_spec hi₀ rfl)).2
    · let y : ↥URᶜ := ⟨j, Finset.mem_compl.mpr ((hmemUR j).not.mpr h)⟩
      have h' : ¬ ∃ j' : Fin n, ((σ.symm y).1, j') ∈ M :=
        (hmemUL (σ.symm y).1).not.mp (Finset.mem_compl.mp (σ.symm y).2)
      simp only [invF, h, ↓reduceDIte]
      change toF σ (σ.symm y).1 = y.1
      simp only [toF, h', ↓reduceDIte]
      exact congrArg Subtype.val (σ.apply_symm_apply y)
  let bwd (σ : ↥ULᶜ ≃ ↥URᶜ) : Equiv.Perm (Fin n) := ⟨toF σ, invF σ, hleft σ, hright σ⟩
  have hbij : #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      fun π ↦ ∀ e ∈ M, π e.1 = e.2) = #(Finset.univ : Finset (↥ULᶜ ≃ ↥URᶜ)) := by
    refine Finset.card_bij' fwd (fun σ _ ↦ bwd σ)
      (fun _ _ ↦ Finset.mem_univ _) (fun σ _ ↦ ?_) (fun π hπ ↦ ?_) (fun σ _ ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨i, j⟩ he ↦ ?_⟩
      have hex : ∃ j' : Fin n, (i, j') ∈ M := ⟨j, he⟩
      change toF σ i = j
      simp only [toF, hex, ↓reduceDIte]
      exact (Prod.ext_iff.mp (hM.injOn_fst hex.choose_spec he rfl)).2
    · refine Equiv.ext fun i ↦ ?_
      change toF (fwd π hπ) i = π i
      by_cases h : ∃ j : Fin n, (i, j) ∈ M
      · simp only [toF, h, ↓reduceDIte]
        exact ((Finset.mem_filter.mp hπ).2 (i, h.choose) h.choose_spec).symm
      · simp [toF, h, fwd]
    · refine Equiv.ext fun x ↦ Subtype.ext ?_
      have h : ¬ ∃ j : Fin n, (x.1, j) ∈ M := (hmemUL x.1).not.mp (Finset.mem_compl.mp x.2)
      change toF σ x.1 = (σ x).1
      simp [toF, h]
  have hCardL : Fintype.card ↥ULᶜ = n - ℓ := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hUL]
  have hCardR : Fintype.card ↥URᶜ = n - ℓ := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hUR]
  have eLR : ↥ULᶜ ≃ Fin (n - ℓ) := Fintype.equivOfCardEq (by rw [hCardL, Fintype.card_fin])
  have eRR : ↥URᶜ ≃ Fin (n - ℓ) := Fintype.equivOfCardEq (by rw [hCardR, Fintype.card_fin])
  rw [hbij, Finset.card_univ, Fintype.card_congr (Equiv.equivCongr eLR eRR)]
  change Fintype.card (Equiv.Perm (Fin (n - ℓ))) = (n - ℓ).factorial
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Exact formula for $\Pr_{\bm x \sim \mathcal{D}_1}[t_M(\bm x) = 1]$ on an $\ell$-matching $M$:
equals $(n - \ell)! / n!$ (`main.tex:324`). -/
theorem matchingProb_termEval_eq {n ℓ : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : M ∈ partialMatchingsOfSize n ℓ) :
    matchingProb n (fun x ↦ termEval M x = true) =
      ((n - ℓ).factorial : ℝ) / (n.factorial : ℝ) := by
  classical
  obtain ⟨hPM, hcard⟩ := mem_partialMatchingsOfSize.mp hM
  rw [matchingProb_eq_card_div, ← card_perm_containing_matching hPM hcard]
  congr 3
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, termEval_eq_true_iff]
  exact forall_congr' fun e ↦ imp_congr_right fun _ ↦
    by rw [← Prod.eta e, permGraph_eq_true_iff]

private lemma factorial_mul_prod_range (m k : ℕ) :
    m.factorial * (∏ i ∈ Finset.range k, (m + 1 + i)) = (m + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show m + 1 + k = m + k + 1 by omega,
      mul_comm, ← Nat.factorial_succ, Nat.add_assoc]

/-- **Claim 2 (`claim:match`, `main.tex:319-322`)**: for every $1 \le n$ and every $\ell$-matching
$M \in \mathcal{P}_\ell$, $\Pr_{\bm x \sim \mathcal{D}_1}[t_M(\bm x) = 1] \le (e / n)^\ell$. -/
theorem claim_match {n ℓ : ℕ} (hn : 1 ≤ n) {M : Finset (Fin n × Fin n)}
    (hM : M ∈ partialMatchingsOfSize n ℓ) :
    matchingProb n (fun x ↦ termEval M x = true) ≤ (Real.exp 1 / (n : ℝ)) ^ ℓ := by
  rw [matchingProb_termEval_eq hM]
  obtain ⟨hPM, hcard⟩ := mem_partialMatchingsOfSize.mp hM
  have hℓn : ℓ ≤ n := hcard ▸ hPM.card_le
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · simp only [Nat.sub_zero, pow_zero]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')]
  · have hProdN : ((n - ℓ).factorial : ℝ) *
        (∏ i ∈ Finset.range ℓ, ((n - ℓ + 1 + i : ℕ) : ℝ)) = (n.factorial : ℝ) := by
      have h := factorial_mul_prod_range (n - ℓ) ℓ
      rw [Nat.sub_add_cancel hℓn] at h
      exact_mod_cast h
    have hProdNat : ℓ.factorial * n ^ ℓ ≤ (∏ i ∈ Finset.range ℓ, (n - ℓ + 1 + i)) * ℓ ^ ℓ := by
      have hInd : ∀ k, k ≤ ℓ → (∏ i ∈ Finset.range k, (1 + i)) * n ^ k ≤
          (∏ i ∈ Finset.range k, (n - ℓ + 1 + i)) * ℓ ^ k := by
        intro k hk; induction k with
        | zero => simp
        | succ k ih =>
          have hkSub : (1 + k) * n ≤ (n - ℓ + 1 + k) * ℓ := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hℓn
            rw [hd, Nat.add_sub_cancel_left]
            nlinarith
          rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, pow_succ]
          calc ((∏ i ∈ Finset.range k, (1 + i)) * (1 + k)) * (n ^ k * n)
              = ((∏ i ∈ Finset.range k, (1 + i)) * n ^ k) * ((1 + k) * n) := by ring
            _ ≤ ((∏ i ∈ Finset.range k, (n - ℓ + 1 + i)) * ℓ ^ k) * ((n - ℓ + 1 + k) * ℓ) :=
                Nat.mul_le_mul (ih (by omega)) hkSub
            _ = ((∏ i ∈ Finset.range k, (n - ℓ + 1 + i)) * (n - ℓ + 1 + k)) * (ℓ ^ k * ℓ) := by
                ring
      have h0 := hInd ℓ le_rfl
      have hL := factorial_mul_prod_range 0 ℓ
      simp only [Nat.factorial_zero, one_mul, zero_add] at hL
      rwa [hL] at h0
    have hProdIneq : (ℓ.factorial : ℝ) * (n : ℝ) ^ ℓ ≤
        (∏ i ∈ Finset.range ℓ, ((n - ℓ + 1 + i : ℕ) : ℝ)) * (ℓ : ℝ) ^ ℓ := by
      exact_mod_cast hProdNat
    have hExpPow : (ℓ : ℝ) ^ ℓ ≤ (Real.exp 1) ^ ℓ * (ℓ.factorial : ℝ) := by
      have hterm : (ℓ : ℝ) ^ ℓ / (ℓ.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (ℓ + 1), (ℓ : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i ↦ (ℓ : ℝ) ^ i / (i.factorial : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self ℓ))
      have hexp : ∑ i ∈ Finset.range (ℓ + 1), (ℓ : ℝ) ^ i / (i.factorial : ℝ) ≤
          (Real.exp 1) ^ ℓ :=
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg ℓ) (ℓ + 1)).trans_eq
          (by rw [← Real.exp_nat_mul, mul_one])
      exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))).mp (hterm.trans hexp)
    have hMulIneq : ((n - ℓ).factorial : ℝ) * (n : ℝ) ^ ℓ * (ℓ.factorial : ℝ) ≤
        (Real.exp 1) ^ ℓ * (n.factorial : ℝ) * (ℓ.factorial : ℝ) :=
      calc ((n - ℓ).factorial : ℝ) * (n : ℝ) ^ ℓ * (ℓ.factorial : ℝ)
          = ((n - ℓ).factorial : ℝ) * ((ℓ.factorial : ℝ) * (n : ℝ) ^ ℓ) := by ring
        _ ≤ ((n - ℓ).factorial : ℝ) *
              ((∏ i ∈ Finset.range ℓ, ((n - ℓ + 1 + i : ℕ) : ℝ)) * (ℓ : ℝ) ^ ℓ) :=
            mul_le_mul_of_nonneg_left hProdIneq (by positivity)
        _ = (n.factorial : ℝ) * (ℓ : ℝ) ^ ℓ := by rw [← mul_assoc, hProdN]
        _ ≤ (n.factorial : ℝ) * ((Real.exp 1) ^ ℓ * (ℓ.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hExpPow (by positivity)
        _ = (Real.exp 1) ^ ℓ * (n.factorial : ℝ) * (ℓ.factorial : ℝ) := by ring
    have hMain := le_of_mul_le_mul_right hMulIneq (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))
    have hnPos : (0 : ℝ) < (n : ℝ) ^ ℓ := pow_pos (Nat.cast_pos.mpr hn) ℓ
    have hfacPos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_pow, div_le_div_iff₀ hfacPos hnPos]
    linarith

private lemma oddCutProb_false (n : ℕ) : oddCutProb n (fun _ ↦ False) = 0 :=
  le_antisymm ((oddCutProb_congr (E₂ := fun x ↦ ∃ _ : Unit, _ ∈ (∅ : Finset Unit) ∧ False)
      fun _ _ ↦ by simp).trans_le
    ((oddCutProb_exists_finset_le n (∅ : Finset Unit) (fun _ _ ↦ False)).trans_eq Finset.sum_empty))
    (oddCutProb_nonneg n _)

private lemma matchingProb_false (n : ℕ) : matchingProb n (fun _ ↦ False) = 0 :=
  le_antisymm ((matchingProb_congr (E₂ := fun x ↦ ∃ _ : Unit, _ ∈ (∅ : Finset Unit) ∧ False)
      fun _ ↦ by simp).trans_le
    ((matchingProb_exists_finset_le n (∅ : Finset Unit)
      (fun _ _ ↦ False)).trans_eq Finset.sum_empty))
    (matchingProb_nonneg n _)

/-- Quantitative form of **Lemma 4 (`lem:dnfs-are-dumb-intro`, `main.tex:289-317`)**: for any
$r$-small matching family $\mathcal{M}$ (`0 ≤ r`, `1 ≤ n`),
$\Pr_{\bm x \sim \mathcal{D}}[F_{\mathcal{M}}(\bm x) = \mathrm{Match}_n(\bm x)] \le \frac{1}{2} +
\frac{1}{2} \sum_{\ell=1}^n (r e / n)^\ell$. -/
theorem lem_dnfs_are_dumb_bound {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    {ℳ : Finset (Finset (Fin n × Fin n))} (hFam : IsMatchingFamily ℳ) (hr : IsRSmall r ℳ) :
    mixProb n (fun x ↦ dnfEval ℳ x = matchBool n x) ≤
      1 / 2 + (1 / 2) * ∑ ℓ ∈ Finset.Icc 1 n, (r * Real.exp 1 / (n : ℝ)) ^ ℓ := by
  have hSumNonneg : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 n, (r * Real.exp 1 / (n : ℝ)) ^ ℓ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  by_cases hEmpty : ∅ ∈ ℳ
  · have hAllTrue : ∀ x : Fin n × Fin n → Bool, dnfEval ℳ x = true := fun x ↦
      dnfEval_eq_true_iff.mpr ⟨∅, hEmpty, termEval_empty x⟩
    have hOdd0 : oddCutProb n (fun x ↦ dnfEval ℳ x = matchBool n x) = 0 :=
      (oddCutProb_congr fun c hc ↦ by
        rw [hAllTrue, matchBool_cutGraph_eq_false hc]; simp).trans (oddCutProb_false n)
    have hMatchLe : matchingProb n (fun x ↦ dnfEval ℳ x = matchBool n x) ≤ 1 :=
      matchingProb_le_one n _
    linarith [two_mul_mixProb n (fun x ↦ dnfEval ℳ x = matchBool n x)]
  · have hOddLe : oddCutProb n (fun x ↦ dnfEval ℳ x = matchBool n x) ≤ 1 :=
      oddCutProb_le_one n _
    have hMatchCongr : matchingProb n (fun x ↦ dnfEval ℳ x = matchBool n x) =
        matchingProb n (fun x ↦ ∃ M ∈ ℳ, termEval M x = true) :=
      matchingProb_congr fun π ↦ by
        rw [matchBool_permGraph_eq_true π, dnfEval_eq_true_iff]
    have hCardIcc : ∀ M ∈ ℳ, M.card ∈ Finset.Icc 1 n := fun M hM ↦ by
      refine Finset.mem_Icc.mpr ⟨?_, (hFam M hM).card_le⟩
      by_contra h0
      have hEq0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
      exact hEmpty (hEq0 ▸ hM)
    have hMatchBound : matchingProb n (fun x ↦ ∃ M ∈ ℳ, termEval M x = true) ≤
        ∑ ℓ ∈ Finset.Icc 1 n, (r * Real.exp 1 / (n : ℝ)) ^ ℓ := by
      have h1 := matchingProb_exists_finset_le n ℳ (fun M x ↦ termEval M x = true)
      have hfib := Finset.sum_fiberwise_of_maps_to hCardIcc
        (fun M ↦ matchingProb n (fun x ↦ termEval M x = true))
      rw [← hfib] at h1
      refine h1.trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
      have hEach : ∀ M ∈ ℳ.filter (fun M ↦ M.card = ℓ),
          matchingProb n (fun x ↦ termEval M x = true) ≤ (Real.exp 1 / (n : ℝ)) ^ ℓ :=
        fun M hM ↦ claim_match hn (mem_partialMatchingsOfSize.mpr
          ⟨hFam M (Finset.mem_filter.mp hM).1, (Finset.mem_filter.mp hM).2⟩)
      calc ∑ M ∈ ℳ.filter (fun M ↦ M.card = ℓ), matchingProb n (fun x ↦ termEval M x = true)
          ≤ ∑ _M ∈ ℳ.filter (fun M ↦ M.card = ℓ), (Real.exp 1 / (n : ℝ)) ^ ℓ :=
            Finset.sum_le_sum hEach
        _ = ((ℳ.filter (fun M ↦ M.card = ℓ)).card : ℝ) * (Real.exp 1 / (n : ℝ)) ^ ℓ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ r ^ ℓ * (Real.exp 1 / (n : ℝ)) ^ ℓ :=
            mul_le_mul_of_nonneg_right (hr ℓ) (by positivity)
        _ = (r * Real.exp 1 / (n : ℝ)) ^ ℓ := by rw [← mul_pow, mul_div_assoc]
    rw [← hMatchCongr] at hMatchBound
    linarith [two_mul_mixProb n (fun x ↦ dnfEval ℳ x = matchBool n x)]

private lemma geom_sum_range_le_two {q : ℝ} (hq0 : 0 ≤ q) (hqHalf : q ≤ 1 / 2) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ i ≤ 2 := by
  have hmul : (1 - q) * ∑ i ∈ Finset.range m, q ^ i ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hEq : (1 - q) * ∑ i ∈ Finset.range m, q ^ i + (1 - q) * q ^ m = 1 - q ^ (m + 1) := by
        clear ih
        induction m with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, mul_add, ihk]
          ring
      rw [hEq]
      have hpow : 0 ≤ q ^ (m + 1) := pow_nonneg hq0 _
      linarith
  nlinarith

private lemma sum_Icc_pow_le_two_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hqHalf : q ≤ 1 / 2)
    (a b : ℕ) : ∑ ℓ ∈ Finset.Icc a b, q ^ ℓ ≤ 2 * q ^ a := by
  by_cases hab : a ≤ b
  · have hbij : ∑ ℓ ∈ Finset.Icc a b, q ^ ℓ =
        q ^ a * ∑ i ∈ Finset.range (b - a + 1), q ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ℓ _ ↦ ℓ - a)
        (fun ℓ hℓ ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hℓ; omega))
        (fun ℓ₁ h₁ ℓ₂ h₂ hEq ↦ by
          have := (Finset.mem_Icc.mp h₁).1; have := (Finset.mem_Icc.mp h₂).1; omega)
        (fun i hi ↦ ⟨a + i, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
        (fun ℓ hℓ ↦ by
          rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hℓ).1])
    rw [hbij, mul_comm]
    exact mul_le_mul_of_nonneg_right (geom_sum_range_le_two hq0 hqHalf _) (pow_nonneg hq0 a)
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    positivity

/-- **Lemma 4 (`lem:dnfs-are-dumb-intro`, `main.tex:289-293`)**: if $r(n) = o(n)$ (`r n / n → 0`),
then for every $\delta > 0$, eventually every $r(n)$-small matching DNF satisfies
$\Pr_{\bm x \sim \mathcal{D}}[F_{\mathcal{M}}(\bm x) =
  \mathrm{Match}_n(\bm x)] \le 1/2 + \delta$. -/
theorem lem_dnfs_are_dumb {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n)
    (ho : Filter.Tendsto (fun n : ℕ ↦ r n / (n : ℝ)) Filter.atTop (nhds 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ℳ : Finset (Finset (Fin n × Fin n)),
      IsMatchingFamily ℳ → IsRSmall (r n) ℳ →
        mixProb n (fun x ↦ dnfEval ℳ x = matchBool n x) ≤ 1 / 2 + δ := by
  have hEps : 0 < min (1 / (2 * Real.exp 1)) (δ / Real.exp 1) := by positivity
  have hEv := (Metric.tendsto_nhds.mp ho) _ hEps
  filter_upwards [hEv, Filter.eventually_ge_atTop 1] with n hnDist hn1 ℳ hFam hSmall
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hr0 n) (Nat.cast_nonneg n))] at hnDist
  have hrn : 0 ≤ r n := hr0 n
  have hq0 : 0 ≤ r n * Real.exp 1 / (n : ℝ) := by positivity
  have hqEq : r n * Real.exp 1 / (n : ℝ) = (r n / (n : ℝ)) * Real.exp 1 := by ring
  have hqHalf : r n * Real.exp 1 / (n : ℝ) ≤ 1 / 2 := by
    rw [hqEq]
    have hlt := lt_of_lt_of_le hnDist (min_le_left _ _)
    rw [← div_div] at hlt
    exact ((lt_div_iff₀ (Real.exp_pos 1)).mp hlt).le
  have hqDelta : r n * Real.exp 1 / (n : ℝ) ≤ δ := by
    rw [hqEq]
    have hlt := lt_of_lt_of_le hnDist (min_le_right _ _)
    exact ((lt_div_iff₀ (Real.exp_pos 1)).mp hlt).le
  have hSum := sum_Icc_pow_le_two_mul_pow hq0 hqHalf 1 n
  rw [pow_one] at hSum
  linarith [lem_dnfs_are_dumb_bound hn1 (hr0 n) hFam hSmall]

/-! ### 2. Algorithm 1 (`alg:pluck`) and Claim 3 (`claim:pluck`) -/

/-- Universal constant $c > 0$ from `matching_sunflower_lemma_general`. -/
noncomputable def msfConst : ℝ :=
  Classical.choose matching_sunflower_lemma_general

/-- Positivity of `msfConst`. -/
theorem msfConst_pos : 0 < msfConst :=
  (Classical.choose_spec matching_sunflower_lemma_general).1

private def ViolatesRSmallAt (r ε : ℝ) {n : ℕ}
    (ℳ : Finset (Finset (Fin n × Fin n))) (ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ r ^ ℓ < ((ℳ.filter fun M ↦ M.card = ℓ).card : ℝ) ∧
    ∃ ℳ' ⊆ ℳ.filter (fun M ↦ M.card = ℓ), IsMatchingSunflower ε ℳ'

/-- **Algorithm 1 (`alg:pluck`, `main.tex:402-414`)**: repeatedly replaces an $\varepsilon$-matching
sunflower $\mathcal{M}' \subseteq \mathcal{M} \cap \mathcal{P}_\ell$ with its core
$K = \bigcap \mathcal{M}'$ whenever $|\mathcal{M} \cap \mathcal{P}_\ell| > r^\ell$. -/
noncomputable def pluck (r ε : ℝ) {n : ℕ}
    (ℳ : Finset (Finset (Fin n × Fin n))) : Finset (Finset (Fin n × Fin n)) :=
  @dite _ (∃ ℓ : ℕ, ViolatesRSmallAt r ε ℳ ℓ) (Classical.propDecidable _)
    (fun h ↦
      let ℳ' := Classical.choose (Classical.choose_spec h).2.2
      pluck r ε (insert (PaperLib.SetFamily.familyCore ℳ') (ℳ \ ℳ')))
    (fun _ ↦ ℳ)
termination_by ℳ.card
decreasing_by
  set S := Classical.choose (Classical.choose_spec h).2.2
  have hSpec := Classical.choose_spec (Classical.choose_spec h).2.2
  have hSub : S ⊆ ℳ := hSpec.1.trans (Finset.filter_subset _ _)
  have hTwo : 2 ≤ S.card := hSpec.2.card_ge_two
  have hAdd : (ℳ \ S).card + S.card = ℳ.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hSub]
  have hIns := Finset.card_insert_le (PaperLib.SetFamily.familyCore S) (ℳ \ S)
  omega

private lemma pluck_preserves {n : ℕ} (r ε : ℝ)
    (P : Finset (Finset (Fin n × Fin n)) → Prop)
    (hStep : ∀ ℳ ℳ' : Finset (Finset (Fin n × Fin n)),
      ℳ' ⊆ ℳ → IsMatchingSunflower ε ℳ' → P ℳ →
        P (insert (PaperLib.SetFamily.familyCore ℳ') (ℳ \ ℳ')))
    (ℳ : Finset (Finset (Fin n × Fin n))) (h0 : P ℳ) : P (pluck r ε ℳ) := by
  classical
  suffices ∀ k : ℕ, ∀ 𝒩 : Finset (Finset (Fin n × Fin n)),
      𝒩.card ≤ k → P 𝒩 → P (pluck r ε 𝒩) from this ℳ.card ℳ le_rfl h0
  intro k
  induction k with
  | zero =>
    intro 𝒩 hcard hP
    rw [pluck.eq_def]
    split_ifs with h
    · exfalso
      have hSpec := Classical.choose_spec (Classical.choose_spec h).2.2
      have hSub : _ ⊆ 𝒩 := hSpec.1.trans (Finset.filter_subset _ _)
      have hTwo := hSpec.2.card_ge_two
      have hLe := Finset.card_le_card hSub
      omega
    · exact hP
  | succ k ih =>
    intro 𝒩 hcard hP
    rw [pluck.eq_def]
    split_ifs with h
    · set ℳ' := Classical.choose (Classical.choose_spec h).2.2
      have hSpec := Classical.choose_spec (Classical.choose_spec h).2.2
      have hSub : ℳ' ⊆ 𝒩 := hSpec.1.trans (Finset.filter_subset _ _)
      have hTwo : 2 ≤ ℳ'.card := hSpec.2.card_ge_two
      have hAdd : (𝒩 \ ℳ').card + ℳ'.card = 𝒩.card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hSub]
      have hIns := Finset.card_insert_le (PaperLib.SetFamily.familyCore ℳ') (𝒩 \ ℳ')
      exact ih _ (by omega) (hStep 𝒩 ℳ' hSub hSpec.2 hP)
    · exact hP

/-- `pluck` preserves `IsMatchingFamily`. -/
theorem pluck_isMatchingFamily {n : ℕ} (r ε : ℝ)
    {ℳ : Finset (Finset (Fin n × Fin n))} (hFam : IsMatchingFamily ℳ) :
    IsMatchingFamily (pluck r ε ℳ) := by
  refine pluck_preserves r ε IsMatchingFamily (fun 𝒩 ℳ' hSub hMS hN M hM ↦ ?_) ℳ hFam
  rcases Finset.mem_insert.mp hM with rfl | hSdiff
  · obtain ⟨M₀, hM₀⟩ := Finset.card_pos.mp (zero_lt_two.trans_le hMS.card_ge_two)
    exact (hN M₀ (hSub hM₀)).subset (PaperLib.SetFamily.familyCore_subset_of_mem hM₀)
  · exact hN M (Finset.mem_sdiff.mp hSdiff).1

/-- `pluck` preserves width bounds `IsWidthDNF k` for every `k : ℕ`. -/
theorem pluck_isWidthDNF {n : ℕ} (k : ℕ) (r ε : ℝ)
    {ℳ : Finset (Finset (Fin n × Fin n))} (hW : IsWidthDNF k ℳ) :
    IsWidthDNF k (pluck r ε ℳ) := by
  refine pluck_preserves r ε (IsWidthDNF k) (fun 𝒩 ℳ' hSub hMS hN M hM ↦ ?_) ℳ hW
  rcases Finset.mem_insert.mp hM with rfl | hSdiff
  · obtain ⟨M₀, hM₀⟩ := Finset.card_pos.mp (zero_lt_two.trans_le hMS.card_ge_two)
    exact (Finset.card_le_card (PaperLib.SetFamily.familyCore_subset_of_mem hM₀)).trans
      (hN M₀ (hSub hM₀))
  · exact hN M (Finset.mem_sdiff.mp hSdiff).1

/-- `pluck` never decreases DNF evaluation on any input (`F_ℳ ≤ F_{pluck(ℳ)}`). -/
theorem dnfEval_le_pluck {n : ℕ} (r ε : ℝ) (ℳ : Finset (Finset (Fin n × Fin n)))
    (x : Fin n × Fin n → Bool) : dnfEval ℳ x ≤ dnfEval (pluck r ε ℳ) x := by
  refine pluck_preserves r ε (fun 𝒩 ↦ dnfEval ℳ x ≤ dnfEval 𝒩 x)
    (fun 𝒩 ℳ' hSub _ hLe ↦ hLe.trans (Bool.le_iff_imp.mpr fun hTrue ↦ ?_)) ℳ le_rfl
  obtain ⟨M, hM, ht⟩ := dnfEval_eq_true_iff.mp hTrue
  by_cases hM' : M ∈ ℳ'
  · exact dnfEval_eq_true_iff.mpr ⟨PaperLib.SetFamily.familyCore ℳ', Finset.mem_insert_self _ _,
      Bool.eq_true_of_true_le (ht ▸ termEval_mono_subset
        (PaperLib.SetFamily.familyCore_subset_of_mem hM') x)⟩
  · exact dnfEval_eq_true_iff.mpr ⟨M, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hM, hM'⟩),
      ht⟩

/-- One-sided $\mathcal{D}_0$ error bound for `pluck`: at most $|\mathcal{M}| \cdot \varepsilon$. -/
theorem oddCutProb_pluck_gt_le {n : ℕ} (hn : 1 ≤ n) {r ε : ℝ} (hε0 : 0 ≤ ε)
    (ℳ : Finset (Finset (Fin n × Fin n))) :
    oddCutProb n (fun x ↦ dnfEval ℳ x < dnfEval (pluck r ε ℳ) x) ≤ (ℳ.card : ℝ) * ε := by
  classical
  suffices ∀ k : ℕ, ∀ 𝒩 : Finset (Finset (Fin n × Fin n)), 𝒩.card ≤ k →
      oddCutProb n (fun x ↦ dnfEval 𝒩 x < dnfEval (pluck r ε 𝒩) x) ≤ (𝒩.card : ℝ) * ε from
    this ℳ.card ℳ le_rfl
  intro k
  induction k with
  | zero =>
    intro 𝒩 hcard
    have hEmpty : 𝒩 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hEmpty
    rw [pluck.eq_def]
    split_ifs with h
    · exfalso
      obtain ⟨_, _, _, hSub, hMS⟩ := Classical.choose_spec h
      have := hMS.card_ge_two
      have hle0 := Finset.card_le_card (hSub.trans (Finset.filter_subset _ _))
      rw [Finset.card_empty] at hle0; omega
    · rw [(oddCutProb_congr fun _ _ ↦ by simp).trans (oddCutProb_false n)]; simp
  | succ k ih =>
    intro 𝒩 hcard
    rw [pluck.eq_def]
    split_ifs with h
    · set ℳ' := Classical.choose (Classical.choose_spec h).2.2
      have hSpec := Classical.choose_spec (Classical.choose_spec h).2.2
      have hSub : ℳ' ⊆ 𝒩 := hSpec.1.trans (Finset.filter_subset _ _)
      have hMS : IsMatchingSunflower ε ℳ' := hSpec.2
      have hTwo : 2 ≤ ℳ'.card := hMS.card_ge_two
      set K := PaperLib.SetFamily.familyCore ℳ'
      set 𝒩₁ := insert K (𝒩 \ ℳ')
      have hAdd : (𝒩 \ ℳ').card + ℳ'.card = 𝒩.card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hSub]
      have hIns : 𝒩₁.card ≤ (𝒩 \ ℳ').card + 1 := Finset.card_insert_le K (𝒩 \ ℳ')
      have hCardStep : 𝒩₁.card + 1 ≤ 𝒩.card := by omega
      have hImp : ∀ c ∈ oddColorings n,
          dnfEval 𝒩 (cutGraph n c) < dnfEval (pluck r ε 𝒩₁) (cutGraph n c) →
            (¬ ∃ M ∈ ℳ', termEval (M \ K) (cutGraph n c) = true) ∨
              dnfEval 𝒩₁ (cutGraph n c) < dnfEval (pluck r ε 𝒩₁) (cutGraph n c) := by
        intro c _ hlt
        obtain ⟨hNFalse, hOutTrue⟩ := Bool.lt_iff.mp hlt
        cases hN1 : dnfEval 𝒩₁ (cutGraph n c)
        · exact Or.inr (Bool.lt_iff.mpr ⟨rfl, hOutTrue⟩)
        · refine Or.inl fun ⟨M, hM', hPetal⟩ ↦ ?_
          obtain ⟨M₁, hM₁, ht₁⟩ := dnfEval_eq_true_iff.mp hN1
          rcases Finset.mem_insert.mp hM₁ with rfl | hSdiff
          · have hUnion : K ∪ (M \ K) = M :=
              Finset.union_sdiff_of_subset (PaperLib.SetFamily.familyCore_subset_of_mem hM')
            have hMTrue : termEval M (cutGraph n c) = true := by
              rw [← hUnion, termEval_union_eq, ht₁, hPetal, Bool.and_self]
            have hDNFTrue : dnfEval 𝒩 (cutGraph n c) = true :=
              dnfEval_eq_true_iff.mpr ⟨M, hSub hM', hMTrue⟩
            rw [hDNFTrue] at hNFalse; cases hNFalse
          · have hDNFTrue : dnfEval 𝒩 (cutGraph n c) = true :=
              dnfEval_eq_true_iff.mpr ⟨M₁, (Finset.mem_sdiff.mp hSdiff).1, ht₁⟩
            rw [hDNFTrue] at hNFalse; cases hNFalse
      have hStepProb : oddCutProb n (fun x ↦ ¬ ∃ M ∈ ℳ', termEval (M \ K) x = true) ≤ ε := by
        rw [oddCutProb_not hn]
        linarith [hMS.2]
      have hCardCast : (𝒩₁.card : ℝ) + 1 ≤ (𝒩.card : ℝ) := by exact_mod_cast hCardStep
      calc oddCutProb n (fun x ↦ dnfEval 𝒩 x < dnfEval (pluck r ε 𝒩₁) x)
          ≤ oddCutProb n (fun x ↦ (¬ ∃ M ∈ ℳ', termEval (M \ K) x = true) ∨
              dnfEval 𝒩₁ x < dnfEval (pluck r ε 𝒩₁) x) := oddCutProb_mono hImp
        _ ≤ oddCutProb n (fun x ↦ ¬ ∃ M ∈ ℳ', termEval (M \ K) x = true) +
              oddCutProb n (fun x ↦ dnfEval 𝒩₁ x < dnfEval (pluck r ε 𝒩₁) x) :=
            oddCutProb_or_le n _ _
        _ ≤ ε + (𝒩₁.card : ℝ) * ε := add_le_add hStepProb (ih 𝒩₁ (by omega))
        _ = ((𝒩₁.card : ℝ) + 1) * ε := by ring
        _ ≤ (𝒩.card : ℝ) * ε := mul_le_mul_of_nonneg_right hCardCast hε0
    · rw [(oddCutProb_congr fun _ _ ↦ by simp).trans (oddCutProb_false n)]; positivity

private lemma pluck_not_violates {n : ℕ} (r ε : ℝ) (ℳ : Finset (Finset (Fin n × Fin n))) :
    ¬ ∃ ℓ : ℕ, ViolatesRSmallAt r ε (pluck r ε ℳ) ℓ := by
  classical
  suffices ∀ k : ℕ, ∀ 𝒩 : Finset (Finset (Fin n × Fin n)), 𝒩.card ≤ k →
      ¬ ∃ ℓ : ℕ, ViolatesRSmallAt r ε (pluck r ε 𝒩) ℓ from this ℳ.card ℳ le_rfl
  intro k
  induction k with
  | zero =>
    intro 𝒩 hcard
    rw [pluck.eq_def]
    split_ifs with h
    · obtain ⟨_, _, _, hSub, hMS⟩ := Classical.choose_spec h
      have := hMS.card_ge_two
      have := Finset.card_le_card (hSub.trans (Finset.filter_subset _ _))
      omega
    · exact h
  | succ k ih =>
    intro 𝒩 hcard
    rw [pluck.eq_def]
    split_ifs with h
    · set ℳ' := Classical.choose (Classical.choose_spec h).2.2
      have hSpec := Classical.choose_spec (Classical.choose_spec h).2.2
      have hSub : ℳ' ⊆ 𝒩 := hSpec.1.trans (Finset.filter_subset _ _)
      have hTwo : 2 ≤ ℳ'.card := hSpec.2.card_ge_two
      have hAdd : (𝒩 \ ℳ').card + ℳ'.card = 𝒩.card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hSub]
      have hIns := Finset.card_insert_le (PaperLib.SetFamily.familyCore ℳ') (𝒩 \ ℳ')
      exact ih _ (by omega)
    · exact h

/-- When $r$ satisfies the Lemma 2 bound for width $k$, `pluck r ε ℳ` outputs a $(k, r)$-DNF. -/
theorem pluck_isKRDNF {n : ℕ} (k : ℕ) {r ε : ℝ} (hε0 : 0 < ε) (hr1 : 1 ≤ r)
    (hrBound : msfConst * (k : ℝ) * (Real.log (max ((k : ℝ) / ε) 2)) ^ 2 ≤ r)
    {ℳ : Finset (Finset (Fin n × Fin n))} (hFam : IsMatchingFamily ℳ) (hW : IsWidthDNF k ℳ) :
    IsKRDNF k r (pluck r ε ℳ) := by
  have hFamOut := pluck_isMatchingFamily r ε hFam
  have hWOut := pluck_isWidthDNF k r ε hW
  refine ⟨hFamOut, hWOut, fun ℓ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓPos
  · have hSubEmpty : (pluck r ε ℳ).filter (fun M ↦ M.card = 0) ⊆ {∅} := fun M hM ↦
      Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Finset.mem_filter.mp hM).2)
    have hCardLe1 : ((pluck r ε ℳ).filter (fun M ↦ M.card = 0)).card ≤ 1 :=
      (Finset.card_le_card hSubEmpty).trans (by simp)
    rw [pow_zero]
    exact_mod_cast hCardLe1
  · by_cases hℓk : ℓ ≤ k
    · by_contra hGt
      push Not at hGt
      have hSubPM : (pluck r ε ℳ).filter (fun M ↦ M.card = ℓ) ⊆ partialMatchingsOfSize n ℓ :=
        fun M hM ↦ mem_partialMatchingsOfSize.mpr
          ⟨hFamOut M (Finset.mem_filter.mp hM).1, (Finset.mem_filter.mp hM).2⟩
      have hℓkR : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓk
      have hMaxLe : max ((ℓ : ℝ) / ε) 2 ≤ max ((k : ℝ) / ε) 2 :=
        max_le_max_right 2 (div_le_div_of_nonneg_right hℓkR hε0.le)
      have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hLogLe : Real.log (max ((ℓ : ℝ) / ε) 2) ≤ Real.log (max ((k : ℝ) / ε) 2) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_two (le_max_right _ _)) hMaxLe
      have hLogNonneg : 0 ≤ Real.log (max ((ℓ : ℝ) / ε) 2) :=
        hLog2Pos.le.trans (Real.log_le_log zero_lt_two (le_max_right _ _))
      have hBaseLe : msfConst * (ℓ : ℝ) * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2 ≤ r :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hℓkR msfConst_pos.le)
          (pow_le_pow_left₀ hLogNonneg hLogLe 2) (by positivity)
          (mul_nonneg msfConst_pos.le (Nat.cast_nonneg k))).trans hrBound
      have hmsf : 0 < msfConst := msfConst_pos
      have hPowLe : (msfConst * (ℓ : ℝ) * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2) ^ ℓ ≤
          (((pluck r ε ℳ).filter (fun M ↦ M.card = ℓ)).card : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hBaseLe ℓ).trans hGt.le
      obtain ⟨ℳ', hℳ'Sub, hℳ'MS⟩ :=
        (Classical.choose_spec matching_sunflower_lemma_general).2 hℓPos hε0 hSubPM hPowLe
      exact pluck_not_violates r ε ℳ ⟨ℓ, hℓPos, hGt, ℳ', hℳ'Sub, hℳ'MS⟩
    · have hEmpty : (pluck r ε ℳ).filter (fun M ↦ M.card = ℓ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro M hM hEq
        have := hWOut M hM
        omega
      rw [hEmpty, Finset.card_empty, Nat.cast_zero]
      positivity

private lemma choose_le_pow : ∀ m ℓ : ℕ, m.choose ℓ ≤ m ^ ℓ
  | 0, 0 => by simp
  | 0, ℓ + 1 => by simp
  | m + 1, 0 => by simp
  | 1, 1 => by simp
  | 1, ℓ + 2 => by rw [Nat.choose_eq_zero_of_lt (by omega), one_pow]; omega
  | m + 2, ℓ + 1 => by
    rw [Nat.choose_succ_succ]
    calc (m + 1).choose ℓ + (m + 1).choose (ℓ + 1)
        ≤ (m + 1) ^ ℓ + (m + 1) ^ (ℓ + 1) :=
          Nat.add_le_add (choose_le_pow (m + 1) ℓ) (choose_le_pow (m + 1) (ℓ + 1))
      _ = (m + 2) * (m + 1) ^ ℓ := by ring
      _ ≤ (m + 2) * (m + 2) ^ ℓ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) ℓ)
      _ = (m + 2) ^ (ℓ + 1) := by rw [pow_succ']

private lemma card_width_two_mul_le_pow_six {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w)
    {ℳ : Finset (Finset (Fin n × Fin n))} (hW : IsWidthDNF (2 * w) ℳ) :
    ℳ.card ≤ n ^ (6 * w) := by
  have hSub : ℳ ⊆ (Finset.range (2 * w + 1)).biUnion
      fun ℓ ↦ (Finset.univ : Finset (Fin n × Fin n)).powersetCard ℓ := by
    intro M hM
    exact Finset.mem_biUnion.mpr ⟨M.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (hW M hM)),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ M, rfl⟩⟩
  have hSumLe : ℳ.card ≤ ∑ ℓ ∈ Finset.range (2 * w + 1), (n * n) ^ ℓ := by
    refine (Finset.card_le_card hSub).trans ((Finset.card_biUnion_le).trans ?_)
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact choose_le_pow (n * n) ℓ
  have hTermLe : ∑ ℓ ∈ Finset.range (2 * w + 1), (n * n) ^ ℓ ≤
      (2 * w + 1) * n ^ (4 * w) := by
    have h1 : ∀ ℓ ∈ Finset.range (2 * w + 1), (n * n) ^ ℓ ≤ (n * n) ^ (2 * w) := fun ℓ hℓ ↦
      Nat.pow_le_pow_right (by positivity) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
    calc ∑ ℓ ∈ Finset.range (2 * w + 1), (n * n) ^ ℓ
        ≤ ∑ _ℓ ∈ Finset.range (2 * w + 1), (n * n) ^ (2 * w) := Finset.sum_le_sum h1
      _ = (2 * w + 1) * (n * n) ^ (2 * w) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = (2 * w + 1) * n ^ (4 * w) := by rw [← sq, ← pow_mul]; ring_nf
  have hLinLePow : 2 * w + 1 ≤ 2 ^ (2 * w) := by
    clear hW hSub hSumLe
    suffices ∀ m : ℕ, 1 ≤ m → 2 * m + 1 ≤ 2 ^ (2 * m) from this w hw
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have ih' := ih hk
        have h4 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
        calc 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
          _ ≤ 2 ^ (2 * k) + 2 := Nat.add_le_add_right ih' 2
          _ ≤ 4 * 2 ^ (2 * k) := by omega
          _ = 2 ^ (2 * (k + 1)) := by ring
  calc ℳ.card ≤ (2 * w + 1) * n ^ (4 * w) := hSumLe.trans hTermLe
    _ ≤ n ^ (2 * w) * n ^ (4 * w) := Nat.mul_le_mul_right _
        (hLinLePow.trans (Nat.pow_le_pow_left hn (2 * w)))
    _ = n ^ (6 * w) := by rw [← pow_add]; ring_nf

/-- **Claim 3 (`claim:pluck`, `main.tex:415-440`) with explicit $|\mathcal{M}| \le n^{2w}$**:
with $\varepsilon = n^{-3w}$, plucking a width-$2w$ matching family of size at most $n^{2w}$ yields
a $(2w, r)$-DNF upper-bounding $F_{\mathcal{M}}$ with $\mathcal{D}_0$-error at most $n^{-w}$. -/
theorem claim_pluck_of_card_le {n w : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr1 : 1 ≤ r)
    (hrBound : msfConst * (2 * w : ℝ) *
      (Real.log (max ((2 * w : ℝ) / ((n : ℝ) ^ (-(3 * w : ℝ)))) 2)) ^ 2 ≤ r)
    {ℳ : Finset (Finset (Fin n × Fin n))} (hFam : IsMatchingFamily ℳ) (hW : IsWidthDNF (2 * w) ℳ)
    (hCard : (ℳ.card : ℝ) ≤ (n : ℝ) ^ (2 * w)) :
    let ε := (n : ℝ) ^ (-(3 * w : ℝ))
    IsKRDNF (2 * w) r (pluck r ε ℳ) ∧
      (∀ x, dnfEval ℳ x ≤ dnfEval (pluck r ε ℳ) x) ∧
      oddCutProb n (fun x ↦ dnfEval ℳ x < dnfEval (pluck r ε ℳ) x) ≤ (n : ℝ) ^ (-(w : ℝ)) := by
  intro ε
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hεPos : 0 < ε := Real.rpow_pos_of_pos hnPos _
  refine ⟨pluck_isKRDNF (2 * w) hεPos hr1 (by simpa [Nat.cast_mul] using hrBound) hFam hW,
    dnfEval_le_pluck r ε ℳ, ?_⟩
  calc oddCutProb n (fun x ↦ dnfEval ℳ x < dnfEval (pluck r ε ℳ) x)
      ≤ (ℳ.card : ℝ) * ε := oddCutProb_pluck_gt_le hn hεPos.le ℳ
    _ ≤ (n : ℝ) ^ (2 * w) * (n : ℝ) ^ (-(3 * w : ℝ)) :=
        mul_le_mul_of_nonneg_right hCard hεPos.le
    _ = (n : ℝ) ^ ((2 * w : ℕ) : ℝ) * (n : ℝ) ^ (-(3 * w : ℝ)) := by rw [Real.rpow_natCast]
    _ = (n : ℝ) ^ (-(w : ℝ)) := by
        rw [← Real.rpow_add hnPos]
        congr 1; push_cast; ring

/-- **Claim 3 (`claim:pluck`, `main.tex:415-427`, unconditional width-$2w$ form)**: for every
$n \ge 2$, $w \ge 1$, and ANY width-$2w$ matching family $\mathcal{M}$, choosing
$\varepsilon = n^{-7w}$ (so $r = O(w^3 \log^2 n)$) produces a $(2w, r)$-DNF with
$F_{\mathrm{Pluck}(\mathcal{M})} \ge F_{\mathcal{M}}$ and
$\Pr_{\bm x \sim \mathcal{D}_0}[F_{\mathrm{Pluck}(\mathcal{M})}(\bm x) > F_{\mathcal{M}}(\bm x)]
\le n^{-w}$. -/
theorem claim_pluck {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) {r : ℝ} (hr1 : 1 ≤ r)
    (hrBound : msfConst * (2 * w : ℝ) *
      (Real.log (max ((2 * w : ℝ) * (n : ℝ) ^ (7 * w)) 2)) ^ 2 ≤ r)
    {ℳ : Finset (Finset (Fin n × Fin n))} (hFam : IsMatchingFamily ℳ)
    (hW : IsWidthDNF (2 * w) ℳ) :
    let ε := 1 / ((n : ℝ) ^ (7 * w))
    IsKRDNF (2 * w) r (pluck r ε ℳ) ∧
      (∀ x, dnfEval ℳ x ≤ dnfEval (pluck r ε ℳ) x) ∧
      oddCutProb n (fun x ↦ dnfEval ℳ x < dnfEval (pluck r ε ℳ) x) ≤ (n : ℝ) ^ (-(w : ℝ)) := by
  intro ε
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hεPos : 0 < ε := by positivity
  have hDivEq : (2 * w : ℝ) / ε = (2 * w : ℝ) * (n : ℝ) ^ (7 * w) := by
    dsimp [ε]; rw [one_div, div_inv_eq_mul]
  have hrBound' : msfConst * ((2 * w : ℕ) : ℝ) *
      (Real.log (max (((2 * w : ℕ) : ℝ) / ε) 2)) ^ 2 ≤ r := by
    push_cast; rwa [hDivEq]
  have hCard6 : (ℳ.card : ℝ) ≤ (n : ℝ) ^ (6 * w) := by
    exact_mod_cast card_width_two_mul_le_pow_six hn hw hW
  refine ⟨pluck_isKRDNF (2 * w) hεPos hr1 hrBound' hFam hW, dnfEval_le_pluck r ε ℳ, ?_⟩
  calc oddCutProb n (fun x ↦ dnfEval ℳ x < dnfEval (pluck r ε ℳ) x)
      ≤ (ℳ.card : ℝ) * ε := oddCutProb_pluck_gt_le hn1 hεPos.le ℳ
    _ ≤ (n : ℝ) ^ (6 * w) * (1 / (n : ℝ) ^ (7 * w)) :=
        mul_le_mul_of_nonneg_right hCard6 hεPos.le
    _ = 1 / (n : ℝ) ^ w := by
        have : (7 * w : ℕ) = 6 * w + w := by omega
        rw [this, pow_add]
        field_simp
    _ = (n : ℝ) ^ (-(w : ℝ)) := by
        rw [one_div, ← Real.rpow_natCast, Real.rpow_neg hnPos.le]

/-! ### 3. Gate Approximations (`eq:0`, `eq:1`) and Lemma 3 (`lem:dnfs-approximate-intro`) -/

private lemma isPartialMatching_of_termEval_permGraph {n : ℕ} {S : Finset (Fin n × Fin n)}
    {π : Equiv.Perm (Fin n)} (hS : termEval S (permGraph π) = true) : IsPartialMatching S := by
  rw [isPartialMatching_iff]
  intro ⟨i₁, j₁⟩ he₁ ⟨i₂, j₂⟩ he₂ hne
  have h1 : π i₁ = j₁ := permGraph_eq_true_iff.mp (termEval_eq_true_iff.mp hS _ he₁)
  have h2 : π i₂ = j₂ := permGraph_eq_true_iff.mp (termEval_eq_true_iff.mp hS _ he₂)
  refine ⟨fun hi ↦ hne ?_, fun hj ↦ hne ?_⟩
  · subst hi; exact Prod.ext rfl (h1.symm.trans h2)
  · subst hj; exact Prod.ext (π.injective (h1.trans h2.symm)) rfl

/-- Pairwise union of compatible matchings for $\land$-gate approximation (`main.tex:453-459`). -/
def prodMatchingFamily {n : ℕ} (ℳ₁ ℳ₂ : Finset (Finset (Fin n × Fin n))) :
    Finset (Finset (Fin n × Fin n)) :=
  ((ℳ₁ ×ˢ ℳ₂).image fun p ↦ p.1 ∪ p.2).filter IsPartialMatching

private lemma prodMatchingFamily_isMatchingFamily {n : ℕ}
    (ℳ₁ ℳ₂ : Finset (Finset (Fin n × Fin n))) :
    IsMatchingFamily (prodMatchingFamily ℳ₁ ℳ₂) :=
  fun _ hM ↦ (Finset.mem_filter.mp hM).2

private lemma prodMatchingFamily_isWidthDNF {n w : ℕ}
    {ℳ₁ ℳ₂ : Finset (Finset (Fin n × Fin n))}
    (hW₁ : IsWidthDNF w ℳ₁) (hW₂ : IsWidthDNF w ℳ₂) :
    IsWidthDNF (2 * w) (prodMatchingFamily ℳ₁ ℳ₂) := by
  intro M hM
  obtain ⟨hImg, _⟩ := Finset.mem_filter.mp hM
  obtain ⟨⟨M₁, M₂⟩, hProd, rfl⟩ := Finset.mem_image.mp hImg
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hProd
  calc (M₁ ∪ M₂).card ≤ M₁.card + M₂.card := Finset.card_union_le M₁ M₂
    _ ≤ w + w := Nat.add_le_add (hW₁ M₁ h₁) (hW₂ M₂ h₂)
    _ = 2 * w := (two_mul w).symm

/-- $\lor$-gate approximation (`main.tex:451`). -/
noncomputable def approxOrGate (r ε : ℝ) {n : ℕ}
    (ℳ₁ ℳ₂ : Finset (Finset (Fin n × Fin n))) : Finset (Finset (Fin n × Fin n)) :=
  pluck r ε (ℳ₁ ∪ ℳ₂)

/-- $\land$-gate approximation (`main.tex:453-461`): plucks pairwise compatible unions and deletes
terms of width $> w$. -/
noncomputable def approxAndGate (w : ℕ) (r ε : ℝ) {n : ℕ}
    (ℳ₁ ℳ₂ : Finset (Finset (Fin n × Fin n))) : Finset (Finset (Fin n × Fin n)) :=
  (pluck r ε (prodMatchingFamily ℳ₁ ℳ₂)).filter fun M ↦ M.card ≤ w

/-- Equation `(eq:0)` for $\lor$-gates (`main.tex:447, 451`): $\mathcal{D}_0$-error at most
$n^{-w}$. -/
theorem orGate_approx_oddCutProb {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) {r : ℝ} (hr1 : 1 ≤ r)
    (hrBound : msfConst * (2 * w : ℝ) *
      (Real.log (max ((2 * w : ℝ) * (n : ℝ) ^ (7 * w)) 2)) ^ 2 ≤ r)
    {ℳ₁ ℳ₂ : Finset (Finset (Fin n × Fin n))}
    (h₁ : IsKRDNF w r ℳ₁) (h₂ : IsKRDNF w r ℳ₂) :
    let ε := 1 / ((n : ℝ) ^ (7 * w))
    let 𝒢 := approxOrGate r ε ℳ₁ ℳ₂
    IsKRDNF w r 𝒢 ∧
      oddCutProb n (fun x ↦ (dnfEval ℳ₁ x || dnfEval ℳ₂ x) < dnfEval 𝒢 x) ≤
        (n : ℝ) ^ (-(w : ℝ)) := by
  intro ε 𝒢
  have hFamU : IsMatchingFamily (ℳ₁ ∪ ℳ₂) := fun M hM ↦
    (Finset.mem_union.mp hM).elim (h₁.1 M) (h₂.1 M)
  have hWU : IsWidthDNF w (ℳ₁ ∪ ℳ₂) := fun M hM ↦
    (Finset.mem_union.mp hM).elim (h₁.2.1 M) (h₂.2.1 M)
  have hW2U : IsWidthDNF (2 * w) (ℳ₁ ∪ ℳ₂) := fun M hM ↦ (hWU M hM).trans (by omega)
  obtain ⟨hKR2, _, hOdd⟩ := claim_pluck hn hw hr1 hrBound hFamU hW2U
  refine ⟨⟨hKR2.1, pluck_isWidthDNF w r ε hWU, hKR2.2.2⟩, ?_⟩
  simpa [𝒢, ε, approxOrGate, dnfEval_union_eq] using hOdd

/-- Equation `(eq:1)` for $\lor$-gates (`main.tex:448, 452`): zero error on $\mathcal{D}_1$. -/
theorem orGate_approx_matchingProb {n : ℕ} (r ε : ℝ)
    (ℳ₁ ℳ₂ : Finset (Finset (Fin n × Fin n))) :
    matchingProb n (fun x ↦ dnfEval (approxOrGate r ε ℳ₁ ℳ₂) x < (dnfEval ℳ₁ x || dnfEval ℳ₂ x)) =
      0 := by
  refine (matchingProb_congr fun π ↦ ?_).trans (matchingProb_false n)
  have hle := dnfEval_le_pluck r ε (ℳ₁ ∪ ℳ₂) (permGraph π)
  rw [dnfEval_union_eq] at hle
  exact ⟨fun hlt ↦ absurd hlt (not_lt_of_ge hle), False.elim⟩

/-- Equation `(eq:0)` for $\land$-gates (`main.tex:447, 462-465`): $\mathcal{D}_0$-error at most
$n^{-w}$. -/
theorem andGate_approx_oddCutProb {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) {r : ℝ} (hr1 : 1 ≤ r)
    (hrBound : msfConst * (2 * w : ℝ) *
      (Real.log (max ((2 * w : ℝ) * (n : ℝ) ^ (7 * w)) 2)) ^ 2 ≤ r)
    {ℳ₁ ℳ₂ : Finset (Finset (Fin n × Fin n))}
    (h₁ : IsKRDNF w r ℳ₁) (h₂ : IsKRDNF w r ℳ₂) :
    let ε := 1 / ((n : ℝ) ^ (7 * w))
    let 𝒢 := approxAndGate w r ε ℳ₁ ℳ₂
    IsKRDNF w r 𝒢 ∧
      oddCutProb n (fun x ↦ (dnfEval ℳ₁ x && dnfEval ℳ₂ x) < dnfEval 𝒢 x) ≤
        (n : ℝ) ^ (-(w : ℝ)) := by
  intro ε 𝒢
  have hFamP := prodMatchingFamily_isMatchingFamily ℳ₁ ℳ₂
  have hWP := prodMatchingFamily_isWidthDNF h₁.2.1 h₂.2.1
  obtain ⟨hKR2, _, hOdd⟩ := claim_pluck hn hw hr1 hrBound hFamP hWP
  have hKRG : IsKRDNF w r 𝒢 :=
    ⟨fun M hM ↦ hKR2.1 M (Finset.mem_filter.mp hM).1,
     fun M hM ↦ (Finset.mem_filter.mp hM).2,
     fun ℓ ↦ (Nat.cast_le.mpr (Finset.card_le_card
       (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))).trans (hKR2.2.2 ℓ)⟩
  refine ⟨hKRG, (oddCutProb_mono fun c _ hlt ↦ ?_).trans hOdd⟩
  obtain ⟨hAndFalse, hGTrue⟩ := Bool.lt_iff.mp hlt
  have hG'True : dnfEval (pluck r ε (prodMatchingFamily ℳ₁ ℳ₂)) (cutGraph n c) = true :=
    Bool.eq_true_of_true_le (hGTrue ▸ dnfEval_mono_subset (Finset.filter_subset _ _) _)
  have hProdFalse : dnfEval (prodMatchingFamily ℳ₁ ℳ₂) (cutGraph n c) = false := by
    by_contra hProdT
    obtain ⟨M, hM, ht⟩ := dnfEval_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hProdT)
    obtain ⟨⟨M₁, M₂⟩, hProd, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hM).1
    obtain ⟨hM₁, hM₂⟩ := Finset.mem_product.mp hProd
    rw [termEval_union_eq] at ht
    obtain ⟨ht₁, ht₂⟩ := Bool.and_eq_true_iff.mp ht
    have h1T : dnfEval ℳ₁ (cutGraph n c) = true := dnfEval_eq_true_iff.mpr ⟨M₁, hM₁, ht₁⟩
    have h2T : dnfEval ℳ₂ (cutGraph n c) = true := dnfEval_eq_true_iff.mpr ⟨M₂, hM₂, ht₂⟩
    rw [h1T, h2T] at hAndFalse; cases hAndFalse
  exact Bool.lt_iff.mpr ⟨hProdFalse, hG'True⟩

/-- Equation `(eq:1)` for $\land$-gates (`main.tex:448, 466-480`): $\mathcal{D}_1$-error at most
$\sum_{\ell = w + 1}^{2w} (r e / n)^\ell$. -/
theorem andGate_approx_matchingProb {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) {r : ℝ} (hr1 : 1 ≤ r)
    (hrBound : msfConst * (2 * w : ℝ) *
      (Real.log (max ((2 * w : ℝ) * (n : ℝ) ^ (7 * w)) 2)) ^ 2 ≤ r)
    {ℳ₁ ℳ₂ : Finset (Finset (Fin n × Fin n))}
    (h₁ : IsKRDNF w r ℳ₁) (h₂ : IsKRDNF w r ℳ₂) :
    let ε := 1 / ((n : ℝ) ^ (7 * w))
    let 𝒢 := approxAndGate w r ε ℳ₁ ℳ₂
    matchingProb n (fun x ↦ dnfEval 𝒢 x < (dnfEval ℳ₁ x && dnfEval ℳ₂ x)) ≤
      ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w), (r * Real.exp 1 / (n : ℝ)) ^ ℓ := by
  intro ε 𝒢
  have hn1 : 1 ≤ n := by omega
  have hFamP := prodMatchingFamily_isMatchingFamily ℳ₁ ℳ₂
  have hWP := prodMatchingFamily_isWidthDNF h₁.2.1 h₂.2.1
  obtain ⟨hKR2, hLePluck, _⟩ := claim_pluck hn hw hr1 hrBound hFamP hWP
  set 𝒢' := pluck r ε (prodMatchingFamily ℳ₁ ℳ₂)
  let wide := 𝒢'.filter fun M ↦ w < M.card
  have hImp : ∀ π : Equiv.Perm (Fin n),
      dnfEval 𝒢 (permGraph π) < (dnfEval ℳ₁ (permGraph π) && dnfEval ℳ₂ (permGraph π)) →
        ∃ M ∈ wide, termEval M (permGraph π) = true := by
    intro π hlt
    obtain ⟨hGFalse, hAndTrue⟩ := Bool.lt_iff.mp hlt
    obtain ⟨h1T, h2T⟩ := Bool.and_eq_true_iff.mp hAndTrue
    obtain ⟨M₁, hM₁, ht₁⟩ := dnfEval_eq_true_iff.mp h1T
    obtain ⟨M₂, hM₂, ht₂⟩ := dnfEval_eq_true_iff.mp h2T
    have htU : termEval (M₁ ∪ M₂) (permGraph π) = true := by
      rw [termEval_union_eq, ht₁, ht₂]; rfl
    have hPMU : IsPartialMatching (M₁ ∪ M₂) := isPartialMatching_of_termEval_permGraph htU
    have hMemP : M₁ ∪ M₂ ∈ prodMatchingFamily ℳ₁ ℳ₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(M₁, M₂),
        Finset.mem_product.mpr ⟨hM₁, hM₂⟩, rfl⟩, hPMU⟩
    have hProdT : dnfEval (prodMatchingFamily ℳ₁ ℳ₂) (permGraph π) = true :=
      dnfEval_eq_true_iff.mpr ⟨M₁ ∪ M₂, hMemP, htU⟩
    have hG'T : dnfEval 𝒢' (permGraph π) = true :=
      Bool.eq_true_of_true_le (hProdT ▸ hLePluck (permGraph π))
    obtain ⟨M, hMG', htM⟩ := dnfEval_eq_true_iff.mp hG'T
    have hGtW : w < M.card := by
      by_contra hLeW
      have hMemG : M ∈ 𝒢 := Finset.mem_filter.mpr ⟨hMG', Nat.not_lt.mp hLeW⟩
      have hGT : dnfEval 𝒢 (permGraph π) = true := dnfEval_eq_true_iff.mpr ⟨M, hMemG, htM⟩
      rw [hGT] at hGFalse; cases hGFalse
    exact ⟨M, Finset.mem_filter.mpr ⟨hMG', hGtW⟩, htM⟩
  have hMaps : ∀ M ∈ wide, M.card ∈ Finset.Icc (w + 1) (2 * w) := fun M hM ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hM).2, hKR2.2.1 M (Finset.mem_filter.mp hM).1⟩
  calc matchingProb n (fun x ↦ dnfEval 𝒢 x < (dnfEval ℳ₁ x && dnfEval ℳ₂ x))
      ≤ matchingProb n (fun x ↦ ∃ M ∈ wide, termEval M x = true) := matchingProb_mono hImp
    _ ≤ ∑ M ∈ wide, matchingProb n (fun x ↦ termEval M x = true) :=
        matchingProb_exists_finset_le n wide _
    _ = ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w),
          ∑ M ∈ wide.filter (fun M ↦ M.card = ℓ),
            matchingProb n (fun x ↦ termEval M x = true) :=
        (Finset.sum_fiberwise_of_maps_to hMaps _).symm
    _ ≤ ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w), (r * Real.exp 1 / (n : ℝ)) ^ ℓ := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        have hSubL : wide.filter (fun M ↦ M.card = ℓ) ⊆ 𝒢'.filter (fun M ↦ M.card = ℓ) :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        calc ∑ M ∈ wide.filter (fun M ↦ M.card = ℓ),
              matchingProb n (fun x ↦ termEval M x = true)
            ≤ ∑ _M ∈ wide.filter (fun M ↦ M.card = ℓ), (Real.exp 1 / (n : ℝ)) ^ ℓ :=
              Finset.sum_le_sum fun M hM ↦ claim_match hn1 (mem_partialMatchingsOfSize.mpr
                ⟨hKR2.1 M (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).1,
                 (Finset.mem_filter.mp hM).2⟩)
          _ = ((wide.filter (fun M ↦ M.card = ℓ)).card : ℝ) * (Real.exp 1 / (n : ℝ)) ^ ℓ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ r ^ ℓ * (Real.exp 1 / (n : ℝ)) ^ ℓ :=
              mul_le_mul_of_nonneg_right
                ((Nat.cast_le.mpr (Finset.card_le_card hSubL)).trans (hKR2.2.2 ℓ)) (by positivity)
          _ = (r * Real.exp 1 / (n : ℝ)) ^ ℓ := by rw [← mul_pow, mul_div_assoc]

private noncomputable def approxLine {n g : ℕ} (w : ℕ) (r ε : ℝ)
    (prev : Wire (n * n) g → Finset (Finset (Fin n × Fin n)))
    (line : Line Monotone.signature (n * n) g) : Finset (Finset (Fin n × Fin n)) :=
  match line with
  | ⟨.const false, _⟩ => ∅
  | ⟨.const true, _⟩ => {∅}
  | ⟨.or, wires⟩ => approxOrGate r ε (prev (wires 0)) (prev (wires 1))
  | ⟨.and, wires⟩ => approxAndGate w r ε (prev (wires 0)) (prev (wires 1))

private noncomputable def approxProgram {n : ℕ} (w : ℕ) (r ε : ℝ) :
    ∀ {g : ℕ}, Program Monotone.signature (n * n) g →
      Wire (n * n) g → Finset (Finset (Fin n × Fin n))
  | 0, .empty => fun
    | .input idx => {{finProdFinEquiv.symm idx}}
    | .gate j => j.elim0
  | _ + 1, .gate q line =>
    let prev := approxProgram w r ε q
    let gateDNF := approxLine w r ε prev line
    fun
    | .input idx => {{finProdFinEquiv.symm idx}}
    | .gate j => Fin.lastCases gateDNF (fun i ↦ prev (.gate i)) j

private lemma approxProgram_castSucc {n g : ℕ} (w : ℕ) (r ε : ℝ)
    (q : Program Monotone.signature (n * n) g) (line : Line Monotone.signature (n * n) g)
    (u : Wire (n * n) g) :
    approxProgram w r ε (q.gate line) u.castSucc = approxProgram w r ε q u := by
  cases q <;> cases u <;> simp [approxProgram]

private def ProgBad0 {n : ℕ} (w : ℕ) (r ε : ℝ) :
    ∀ {g : ℕ}, Program Monotone.signature (n * n) g → (Fin n × Fin n → Bool) → Prop
  | 0, .empty => fun _ ↦ False
  | _ + 1, .gate q line =>
    let prev := approxProgram w r ε q
    let gateDNF := approxLine w r ε prev line
    fun x ↦ ProgBad0 w r ε q x ∨
      Monotone.interpretation line.op (fun a ↦ dnfEval (prev (line.wires a)) x) <
        dnfEval gateDNF x

private def ProgBad1 {n : ℕ} (w : ℕ) (r ε : ℝ) :
    ∀ {g : ℕ}, Program Monotone.signature (n * n) g → (Fin n × Fin n → Bool) → Prop
  | 0, .empty => fun _ ↦ False
  | _ + 1, .gate q line =>
    let prev := approxProgram w r ε q
    let gateDNF := approxLine w r ε prev line
    fun x ↦ ProgBad1 w r ε q x ∨
      dnfEval gateDNF x <
        Monotone.interpretation line.op (fun a ↦ dnfEval (prev (line.wires a)) x)

private lemma isKRDNF_singleton_edge {n w : ℕ} (hw : 1 ≤ w) {r : ℝ} (hr1 : 1 ≤ r)
    (e : Fin n × Fin n) : IsKRDNF w r ({{e}} : Finset (Finset (Fin n × Fin n))) := by
  refine ⟨fun M hM ↦ (Finset.mem_singleton.mp hM) ▸ isPartialMatching_singleton e,
    fun M hM ↦ by rw [Finset.mem_singleton.mp hM, Finset.card_singleton]; exact hw,
    fun ℓ ↦ ?_⟩
  have hLe1 : (({{e}} : Finset (Finset (Fin n × Fin n))).filter
      (fun M ↦ M.card = ℓ)).card ≤ 1 :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact (Nat.cast_le.mpr hLe1).trans (by simpa using pow_le_pow_left₀ zero_le_one hr1 ℓ)

private lemma approxProgram_spec {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) {r : ℝ} (hr1 : 1 ≤ r)
    (hrBound : msfConst * (2 * w : ℝ) *
      (Real.log (max ((2 * w : ℝ) * (n : ℝ) ^ (7 * w)) 2)) ^ 2 ≤ r)
    {g : ℕ} (p : Program Monotone.signature (n * n) g) :
    let ε := 1 / ((n : ℝ) ^ (7 * w))
    (∀ u : Wire (n * n) g, IsKRDNF w r (approxProgram w r ε p u)) ∧
    (∀ (x : Fin n × Fin n → Bool), ¬ ProgBad0 w r ε p x →
      ∀ u : Wire (n * n) g,
        dnfEval (approxProgram w r ε p u) x ≤
          p.trace Monotone.interpretation (matrixToBitString x) u) ∧
    (∀ (x : Fin n × Fin n → Bool), ¬ ProgBad1 w r ε p x →
      ∀ u : Wire (n * n) g,
        p.trace Monotone.interpretation (matrixToBitString x) u ≤
          dnfEval (approxProgram w r ε p u) x) ∧
    oddCutProb n (ProgBad0 w r ε p) ≤ (g : ℝ) * (n : ℝ) ^ (-(w : ℝ)) ∧
    matchingProb n (ProgBad1 w r ε p) ≤
      (g : ℝ) * ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w), (r * Real.exp 1 / (n : ℝ)) ^ ℓ := by
  intro ε
  induction p with
  | empty =>
    refine ⟨fun u ↦ ?_, fun x _ u ↦ ?_, fun x _ u ↦ ?_, ?_, ?_⟩
    · cases u with
      | input idx => exact isKRDNF_singleton_edge hw hr1 _
      | gate j => exact j.elim0
    · cases u with
      | input idx => obtain ⟨e, rfl⟩ := finProdFinEquiv.surjective idx; simp [approxProgram]
      | gate j => exact j.elim0
    · cases u with
      | input idx => obtain ⟨e, rfl⟩ := finProdFinEquiv.surjective idx; simp [approxProgram]
      | gate j => exact j.elim0
    · rw [ProgBad0, oddCutProb_false]; simp
    · rw [ProgBad1, matchingProb_false]; simp
  | @gate g q line ih =>
    obtain ⟨hKRPrev, hGood0Prev, hGood1Prev, hProb0Prev, hProb1Prev⟩ := ih
    set prev := approxProgram w r ε q
    have hLineSpec : IsKRDNF w r (approxLine w r ε prev line) ∧
        oddCutProb n (fun x ↦
          Monotone.interpretation line.op (fun a ↦ dnfEval (prev (line.wires a)) x) <
            dnfEval (approxLine w r ε prev line) x) ≤ (n : ℝ) ^ (-(w : ℝ)) ∧
        matchingProb n (fun x ↦
          dnfEval (approxLine w r ε prev line) x <
            Monotone.interpretation line.op (fun a ↦ dnfEval (prev (line.wires a)) x)) ≤
          ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w), (r * Real.exp 1 / (n : ℝ)) ^ ℓ := by
      rcases line with ⟨op, wires⟩
      rcases op with (_ | _) | _ | _
      · refine ⟨⟨by simp [approxLine], by simp [approxLine],
          fun ℓ ↦ by
            simp only [approxLine, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
            positivity⟩, ?_, ?_⟩
        · simp only [approxLine, Monotone.interpretation_const, dnfEval_empty]
          rw [(oddCutProb_congr fun _ _ ↦ by simp).trans (oddCutProb_false n)]; positivity
        · simp only [approxLine, Monotone.interpretation_const, dnfEval_empty]
          rw [(matchingProb_congr fun _ ↦ by simp).trans (matchingProb_false n)]
          exact Finset.sum_nonneg fun _ _ ↦ by positivity
      · refine ⟨⟨fun M hM ↦ (Finset.mem_singleton.mp hM) ▸ isPartialMatching_empty n,
          fun M hM ↦ by simp [Finset.mem_singleton.mp hM],
          fun ℓ ↦ ?_⟩, ?_, ?_⟩
        · have hLe1 : (({∅} : Finset (Finset (Fin n × Fin n))).filter
              (fun M ↦ M.card = ℓ)).card ≤ 1 :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact (Nat.cast_le.mpr hLe1).trans (by simpa using pow_le_pow_left₀ zero_le_one hr1 ℓ)
        · simp only [approxLine, Monotone.interpretation_const, dnfEval_singleton, termEval_empty]
          rw [(oddCutProb_congr fun _ _ ↦ by simp).trans (oddCutProb_false n)]; positivity
        · simp only [approxLine, Monotone.interpretation_const, dnfEval_singleton, termEval_empty]
          rw [(matchingProb_congr fun _ ↦ by simp).trans (matchingProb_false n)]
          exact Finset.sum_nonneg fun _ _ ↦ by positivity
      · obtain ⟨hKRA, hOddA⟩ := andGate_approx_oddCutProb hn hw hr1 hrBound
          (hKRPrev (wires 0)) (hKRPrev (wires 1))
        have hMatchA := andGate_approx_matchingProb hn hw hr1 hrBound
          (hKRPrev (wires 0)) (hKRPrev (wires 1))
        exact ⟨hKRA, by simpa [approxLine, ε] using hOddA, by simpa [approxLine, ε] using hMatchA⟩
      · obtain ⟨hKRO, hOddO⟩ := orGate_approx_oddCutProb hn hw hr1 hrBound
          (hKRPrev (wires 0)) (hKRPrev (wires 1))
        have hMatchO := orGate_approx_matchingProb r ε (prev (wires 0)) (prev (wires 1))
        refine ⟨hKRO, by simpa [approxLine, ε] using hOddO, ?_⟩
        simp only [approxLine, Monotone.interpretation_or]
        rw [hMatchO]
        exact Finset.sum_nonneg fun _ _ ↦ by positivity
    obtain ⟨hKRLine, hOddLine, hMatchLine⟩ := hLineSpec
    refine ⟨fun u ↦ ?_, fun x hNotBad u ↦ ?_, fun x hNotBad u ↦ ?_, ?_, ?_⟩
    · cases u using Wire.lastCases with
      | last => simpa [approxProgram] using hKRLine
      | castSucc v => rw [approxProgram_castSucc]; exact hKRPrev v
    · obtain ⟨hNBPrev, hNBStep⟩ := not_or.mp hNotBad
      cases u using Wire.lastCases with
      | last =>
        have hStepLe : dnfEval (approxLine w r ε prev line) x ≤
            Monotone.interpretation line.op (fun a ↦ dnfEval (prev (line.wires a)) x) :=
          not_lt.mp hNBStep
        have hMono := Monotone.interpretation_mono line.op
          (fun a ↦ hGood0Prev x hNBPrev (line.wires a))
        simp only [approxProgram, Fin.lastCases_last, Program.trace, Wire.elim,
          Program.eval_gate_last, Line.eval]
        exact Bool.le_iff_imp.mpr (Bool.le_iff_imp.mp (hStepLe.trans hMono))
      | castSucc v =>
        rw [approxProgram_castSucc, Program.trace_gate_castSucc]
        exact hGood0Prev x hNBPrev v
    · obtain ⟨hNBPrev, hNBStep⟩ := not_or.mp hNotBad
      cases u using Wire.lastCases with
      | last =>
        have hStepGe : Monotone.interpretation line.op (fun a ↦ dnfEval (prev (line.wires a)) x) ≤
            dnfEval (approxLine w r ε prev line) x :=
          not_lt.mp hNBStep
        have hMono := Monotone.interpretation_mono line.op
          (fun a ↦ hGood1Prev x hNBPrev (line.wires a))
        simp only [approxProgram, Fin.lastCases_last, Program.trace, Wire.elim,
          Program.eval_gate_last, Line.eval]
        exact Bool.le_iff_imp.mpr (Bool.le_iff_imp.mp (hMono.trans hStepGe))
      | castSucc v =>
        rw [approxProgram_castSucc, Program.trace_gate_castSucc]
        exact hGood1Prev x hNBPrev v
    · calc oddCutProb n (ProgBad0 w r ε (q.gate line))
          ≤ oddCutProb n (ProgBad0 w r ε q) + oddCutProb n _ := oddCutProb_or_le n _ _
        _ ≤ (g : ℝ) * (n : ℝ) ^ (-(w : ℝ)) + (n : ℝ) ^ (-(w : ℝ)) :=
            add_le_add hProb0Prev hOddLine
        _ = ((g + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(w : ℝ)) := by push_cast; ring
    · calc matchingProb n (ProgBad1 w r ε (q.gate line))
          ≤ matchingProb n (ProgBad1 w r ε q) + matchingProb n _ := matchingProb_or_le n _ _
        _ ≤ (g : ℝ) * ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w), (r * Real.exp 1 / (n : ℝ)) ^ ℓ +
              ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w), (r * Real.exp 1 / (n : ℝ)) ^ ℓ :=
            add_le_add hProb1Prev hMatchLine
        _ = ((g + 1 : ℕ) : ℝ) *
              ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w), (r * Real.exp 1 / (n : ℝ)) ^ ℓ := by
            push_cast; ring

/-- The $(w, r)$-DNF constructed gate-by-gate for a monotone circuit `C` on $n \times n$ inputs. -/
noncomputable def circuitApproxDNF {n : ℕ} (w : ℕ) (r : ℝ)
    (C : Circuit Monotone.signature (n * n) 1) : Finset (Finset (Fin n × Fin n)) :=
  approxProgram w r (1 / ((n : ℝ) ^ (7 * w))) C.program (C.outputs 0)

/-- Quantitative **Lemma 3 (`lem:dnfs-approximate-intro`, `main.tex:282-287, 482-494`)** on
`suppD n`: for any monotone circuit `C` computing `bipartitePerfectMatching n` on `suppD n`,
`circuitApproxDNF w r C` is a $(w, r)$-DNF whose disagreement with `matchBool n` under $\mathcal{D}$
is bounded by $\frac{1}{2} \mathrm{size}(C) \cdot (n^{-w} + \sum_{\ell=w+1}^{2w} (re/n)^\ell)$. -/
theorem lem_dnfs_approximate_bound {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) {r : ℝ} (hr1 : 1 ≤ r)
    (hrBound : msfConst * (2 * w : ℝ) *
      (Real.log (max ((2 * w : ℝ) * (n : ℝ) ^ (7 * w)) 2)) ^ 2 ≤ r)
    {C : Circuit Monotone.signature (n * n) 1}
    (hC : C.ComputesOn Monotone.interpretation (suppD n) (single (bipartitePerfectMatching n))) :
    IsKRDNF w r (circuitApproxDNF w r C) ∧
      1 - (C.size : ℝ) / 2 * ((n : ℝ) ^ (-(w : ℝ)) +
          ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w), (r * Real.exp 1 / (n : ℝ)) ^ ℓ) ≤
        mixProb n (fun x ↦ dnfEval (circuitApproxDNF w r C) x = matchBool n x) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hKR, hGood0, hGood1, hProb0, hProb1⟩ :=
    approxProgram_spec hn hw hr1 hrBound C.program
  refine ⟨hKR (C.outputs 0), ?_⟩
  have hEvalOnSupp : ∀ {x : Fin n × Fin n → Bool}, matrixToBitString x ∈ suppD n →
      C.program.trace Monotone.interpretation (matrixToBitString x) (C.outputs 0) =
        matchBool n x := fun {x} hx ↦ by
    have hEq := congrFun (hC hx) 0
    simpa [Circuit.eval, single_apply, ← matchBool_graph_eq_bipartitePerfectMatching,
      graph_matrixToBitString] using hEq
  have hDis0 : oddCutProb n (fun x ↦ dnfEval (circuitApproxDNF w r C) x ≠ matchBool n x) ≤
      (C.size : ℝ) * (n : ℝ) ^ (-(w : ℝ)) := by
    refine (oddCutProb_mono fun c hc hne ↦ ?_).trans hProb0
    by_contra hNB
    have hLe := hGood0 (cutGraph n c) hNB (C.outputs 0)
    rw [hEvalOnSupp (matrixToBitString_cutGraph_mem_suppD hc),
      matchBool_cutGraph_eq_false hc] at hLe
    rw [matchBool_cutGraph_eq_false hc] at hne
    exact hne (Bool.eq_false_iff.mpr fun hT ↦ by
      unfold circuitApproxDNF at hT; rw [hT] at hLe; exact absurd hLe (by decide))
  have hDis1 : matchingProb n (fun x ↦ dnfEval (circuitApproxDNF w r C) x ≠ matchBool n x) ≤
      (C.size : ℝ) * ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w), (r * Real.exp 1 / (n : ℝ)) ^ ℓ := by
    refine (matchingProb_mono fun π hne ↦ ?_).trans hProb1
    by_contra hNB
    have hGe := hGood1 (permGraph π) hNB (C.outputs 0)
    rw [hEvalOnSupp (matrixToBitString_permGraph_mem_suppD π),
      matchBool_permGraph_eq_true π] at hGe
    rw [matchBool_permGraph_eq_true π] at hne
    exact hne (Bool.eq_true_of_true_le hGe)
  have hMixDis : mixProb n (fun x ↦ ¬ (dnfEval (circuitApproxDNF w r C) x = matchBool n x)) ≤
      (C.size : ℝ) / 2 * ((n : ℝ) ^ (-(w : ℝ)) +
        ∑ ℓ ∈ Finset.Icc (w + 1) (2 * w), (r * Real.exp 1 / (n : ℝ)) ^ ℓ) := by
    linarith [two_mul_mixProb n (fun x ↦ ¬ (dnfEval (circuitApproxDNF w r C) x = matchBool n x))]
  rw [mixProb_not hn1] at hMixDis
  linarith

/-- **Lemma 3 (`lem:dnfs-approximate-intro`, `main.tex:282-287`)**: there is a universal constant
$C_0 > 0$ such that for any width parameter sequence $w(n) \ge 1$ with
$w(n)^3 \log^2 n = o(n)$ and any $\delta > 0$, eventually every monotone circuit $C$ of size at
most $2^{w(n)}$ computing $\mathrm{Match}_n$ (even only on $\mathrm{supp}(\mathcal{D})$) is
approximated within $1 - \delta$ under $\mathcal{D}$ by a $(w(n), C_0 w(n)^3 \log^2 n)$-DNF. -/
theorem lem_dnfs_approximate :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {w : ℕ → ℕ}, (∀ n, 1 ≤ w n) →
      Filter.Tendsto (fun n : ℕ ↦ ((w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) / (n : ℝ))
        Filter.atTop (nhds 0) →
      ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
        ∀ C : Circuit Monotone.signature (n * n) 1,
          C.ComputesOn Monotone.interpretation (suppD n) (single (bipartitePerfectMatching n)) →
          (C.size : ℝ) ≤ (2 : ℝ) ^ (w n) →
          ∃ ℳ : Finset (Finset (Fin n × Fin n)),
            IsKRDNF (w n) (C₀ * (w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ℳ ∧
              1 - δ ≤ mixProb n (fun x ↦ dnfEval ℳ x = matchBool n x) := by
  let C₀ : ℝ := max (1 / (Real.log 2) ^ 2) (128 * msfConst)
  refine ⟨C₀, by positivity, fun {w} hw ho {δ} hδ ↦ ?_⟩
  have hEps : 0 < min (min 1 δ / (4 * C₀ * Real.exp 1)) (1 / 8) := by positivity
  have hEv := (Metric.tendsto_nhds.mp ho) _ hEps
  let N₁ : ℕ := max (Nat.ceil (2 / δ) + 1) 4
  filter_upwards [hEv, Filter.eventually_ge_atTop N₁] with n hnDist hnGe C hC hSize
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hnGe
  have hn2 : 2 ≤ n := by omega
  have hw1 : 1 ≤ w n := hw n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hnDist
  set r : ℝ := C₀ * (w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2
  have hLogGe : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hr1 : 1 ≤ r := by
    have hC0Ge : 1 / (Real.log 2) ^ 2 ≤ C₀ := le_max_left _ _
    have hwGe1 : (1 : ℝ) ≤ (w n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hw1)
    have hLogSq : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_pos one_lt_two).le hLogGe 2
    calc (1 : ℝ) = (1 / (Real.log 2) ^ 2) * 1 * (Real.log 2) ^ 2 := by
          have := (Real.log_pos one_lt_two).ne'; field_simp
      _ ≤ C₀ * (w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul (mul_le_mul hC0Ge hwGe1 zero_le_one (by positivity)) hLogSq
            (by positivity) (by positivity)
  have h2wLeN : (2 * w n : ℝ) ≤ (n : ℝ) := by
    have hlt := lt_of_lt_of_le hnDist (min_le_right _ _)
    have hLogSqGe : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      have hLog2Half : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
        have h := Real.log_le_log (Real.exp_pos 1) h4
        rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h
        linarith
      nlinarith
    have hw3Le : (w n : ℝ) ^ 3 ≤ (n : ℝ) / 2 := by
      have := (div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega))).mp hlt
      nlinarith
    have hwLew3 : (w n : ℝ) ≤ (w n : ℝ) ^ 3 := by
      have hwR : (1 : ℝ) ≤ (w n : ℝ) := by exact_mod_cast hw1
      nlinarith [sq_nonneg ((w n : ℝ) - 1)]
    linarith
  have hrBound : msfConst * (2 * (w n) : ℝ) *
      (Real.log (max ((2 * (w n) : ℝ) * (n : ℝ) ^ (7 * w n)) 2)) ^ 2 ≤ r := by
    have hArgLe : max ((2 * (w n) : ℝ) * (n : ℝ) ^ (7 * w n)) 2 ≤ (n : ℝ) ^ (8 * w n) := by
      refine max_le ?_ ?_
      · calc (2 * (w n) : ℝ) * (n : ℝ) ^ (7 * w n)
            ≤ (n : ℝ) * (n : ℝ) ^ (7 * w n) :=
              mul_le_mul_of_nonneg_right h2wLeN (by positivity)
          _ = (n : ℝ) ^ (7 * w n + 1) := by rw [pow_succ']
          _ ≤ (n : ℝ) ^ (8 * w n) :=
              pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by omega)
      · calc (2 : ℝ) ≤ (n : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast hn2
          _ ≤ (n : ℝ) ^ (8 * w n) :=
              pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by omega)
    have hLogMax : Real.log (max ((2 * (w n) : ℝ) * (n : ℝ) ^ (7 * w n)) 2) ≤
        8 * (w n : ℝ) * Real.log (n : ℝ) := by
      have h := Real.log_le_log (lt_of_lt_of_le zero_lt_two (le_max_right _ _)) hArgLe
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have hLogMax0 : 0 ≤ Real.log (max ((2 * (w n) : ℝ) * (n : ℝ) ^ (7 * w n)) 2) :=
      (Real.log_pos one_lt_two).le.trans (Real.log_le_log zero_lt_two (le_max_right _ _))
    have hC0Ge : 128 * msfConst ≤ C₀ := le_max_right _ _
    calc msfConst * (2 * (w n) : ℝ) *
          (Real.log (max ((2 * (w n) : ℝ) * (n : ℝ) ^ (7 * w n)) 2)) ^ 2
        ≤ msfConst * (2 * (w n) : ℝ) * (8 * (w n : ℝ) * Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLogMax0 hLogMax 2)
            (mul_nonneg msfConst_pos.le (by positivity))
      _ = (128 * msfConst) * (w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 := by ring
      _ ≤ C₀ * (w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0Ge (by positivity))
            (by positivity)
  obtain ⟨hKR, hApprox⟩ := lem_dnfs_approximate_bound hn2 hw1 hr1 hrBound hC
  refine ⟨circuitApproxDNF (w n) r C, hKR, ?_⟩
  set q : ℝ := r * Real.exp 1 / (n : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have h4qLe : 4 * q ≤ min 1 δ := by
    have hlt := lt_of_lt_of_le hnDist (min_le_left _ _)
    have hEq : 4 * q =
        (((w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) / (n : ℝ)) * (4 * C₀ * Real.exp 1) := by
      dsimp [q, r]; ring
    rw [hEq]
    exact ((lt_div_iff₀ (by positivity : 0 < 4 * C₀ * Real.exp 1)).mp hlt).le
  have h2qLe1 : 2 * q ≤ 1 := by linarith [min_le_left 1 δ]
  have h2qLeDelta : 2 * q ≤ δ := by linarith [min_le_right 1 δ]
  have hSumTail : ∑ ℓ ∈ Finset.Icc (w n + 1) (2 * w n), q ^ ℓ ≤ 2 * q ^ (w n + 1) :=
    sum_Icc_pow_le_two_mul_pow hq0 (by linarith) (w n + 1) (2 * w n)
  have hTerm1 : (C.size : ℝ) * (n : ℝ) ^ (-(w n : ℝ)) ≤ δ := by
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnR4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have h1 : (C.size : ℝ) * (n : ℝ) ^ (-(w n : ℝ)) ≤ (2 / (n : ℝ)) ^ (w n) := by
      rw [Real.rpow_neg hnPos.le, Real.rpow_natCast, ← div_eq_mul_inv, div_pow]
      exact div_le_div_of_nonneg_right hSize (by positivity)
    have h2 : (2 / (n : ℝ)) ^ (w n) ≤ (2 : ℝ) / (n : ℝ) := by
      simpa using pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hnPos]; linarith) hw1
    have hCeil : 2 / δ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (Nat.le_succ _).trans ((le_max_left _ _).trans hnGe))
    have h3 : (2 : ℝ) / (n : ℝ) ≤ δ :=
      (div_le_iff₀ hnPos).mpr (by have := (div_le_iff₀ hδ).mp hCeil; linarith)
    exact h1.trans (h2.trans h3)
  have hTerm2 : (C.size : ℝ) * ∑ ℓ ∈ Finset.Icc (w n + 1) (2 * w n), q ^ ℓ ≤ δ :=
    calc (C.size : ℝ) * ∑ ℓ ∈ Finset.Icc (w n + 1) (2 * w n), q ^ ℓ
        ≤ (2 : ℝ) ^ (w n) * (2 * q ^ (w n + 1)) :=
          mul_le_mul hSize hSumTail (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _) (by positivity)
      _ = (2 * q) * (2 * q) ^ (w n) := by rw [pow_succ, mul_pow]; ring
      _ ≤ (2 * q) * 1 ^ (w n) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2qLe1 _) (by positivity)
      _ = 2 * q := by simp
      _ ≤ δ := h2qLeDelta
  have hCombine : (C.size : ℝ) / 2 *
      ((n : ℝ) ^ (-(w n : ℝ)) + ∑ ℓ ∈ Finset.Icc (w n + 1) (2 * w n), q ^ ℓ) ≤ δ := by
    linarith
  linarith

/-! ### 4. Theorem 1 (`thm:main`): Monotone Circuit Lower Bound for Matching -/

private lemma log_le_inv_mul_rpow {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ (1 / δ) * x ^ δ := by
  have hy : 0 < x ^ δ := Real.rpow_pos_of_pos hx δ
  have h1 := Real.add_one_le_exp (Real.log (x ^ δ))
  rw [Real.exp_log hy, Real.log_rpow hx δ] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
  linarith

/-- **Theorem 1 on $\mathrm{supp}(\mathcal{D})$ (`thm:main`, `main.tex:67-70, 503-506`)**: for every
$\varepsilon > 0$, eventually every monotone circuit computing `bipartitePerfectMatching n` on
`suppD n` has size at least $2^{n^{1/3 - \varepsilon}}$. -/
theorem thm_main_on_suppD {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C : Circuit Monotone.signature (n * n) 1,
        C.ComputesOn Monotone.interpretation (suppD n) (single (bipartitePerfectMatching n)) →
        (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) ≤ (C.size : ℝ) := by
  let ε' : ℝ := min ε (1 / 6)
  have hε'Pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'Le : ε' ≤ 1 / 6 := min_le_right _ _
  let α : ℝ := (1 : ℝ) / 3 - ε'
  have hαPos : 0 < α := by dsimp [α]; linarith
  let w : ℕ → ℕ := fun n ↦ max (Nat.ceil ((n : ℝ) ^ α)) 1
  have hw1 : ∀ n, 1 ≤ w n := fun _ ↦ le_max_right _ _
  have hwTendsto : Filter.Tendsto
      (fun n : ℕ ↦ ((w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let K : ℝ := 8 / ε' ^ 2
    have hKPos : 0 < K := by positivity
    let B : ℝ := (2 * K / η) ^ (1 / ε')
    refine ⟨max (Nat.ceil B + 1) 2, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hrpowGe1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1R hαPos.le
    have hwLe : (w n : ℝ) ≤ 2 * (n : ℝ) ^ α := by
      have hCeilLt : (Nat.ceil ((n : ℝ) ^ α) : ℝ) ≤ (n : ℝ) ^ α + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hMax : (w n : ℝ) = max (Nat.ceil ((n : ℝ) ^ α) : ℝ) 1 := by simp [w]
      rw [hMax]
      exact max_le (by linarith) (by linarith)
    have hw3Le : (w n : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ (1 - 3 * ε') := by
      calc (w n : ℝ) ^ 3 ≤ (2 * (n : ℝ) ^ α) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hwLe 3
        _ = 8 * ((n : ℝ) ^ α) ^ (3 : ℕ) := by ring
        _ = 8 * (n : ℝ) ^ (1 - 3 * ε') := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ α) 3, ← Real.rpow_mul hnPos.le]
            congr 2; dsimp [α]; ring
    have hLogSq : (Real.log (n : ℝ)) ^ 2 ≤ (1 / ε' ^ 2) * (n : ℝ) ^ (2 * ε') := by
      have hL := log_le_inv_mul_rpow hnPos hε'Pos
      have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1R
      calc (Real.log (n : ℝ)) ^ 2 ≤ ((1 / ε') * (n : ℝ) ^ ε') ^ 2 :=
            pow_le_pow_left₀ hL0 hL 2
        _ = (1 / ε' ^ 2) * ((n : ℝ) ^ ε') ^ (2 : ℕ) := by ring
        _ = (1 / ε' ^ 2) * (n : ℝ) ^ (2 * ε') := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ ε') 2, ← Real.rpow_mul hnPos.le]
            congr 2; push_cast; ring
    have hNumLe : (w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 ≤ K * (n : ℝ) ^ (1 - ε') := by
      calc (w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2
          ≤ (8 * (n : ℝ) ^ (1 - 3 * ε')) * ((1 / ε' ^ 2) * (n : ℝ) ^ (2 * ε')) :=
            mul_le_mul hw3Le hLogSq (by positivity) (by positivity)
        _ = K * ((n : ℝ) ^ (1 - 3 * ε') * (n : ℝ) ^ (2 * ε')) := by dsimp [K]; ring
        _ = K * (n : ℝ) ^ (1 - ε') := by
            rw [← Real.rpow_add hnPos]; congr 2; ring
    have hDivLe : ((w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) / (n : ℝ) ≤ K / (n : ℝ) ^ ε' := by
      rw [div_le_div_iff₀ hnPos (Real.rpow_pos_of_pos hnPos ε')]
      calc (w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ε'
          ≤ K * (n : ℝ) ^ (1 - ε') * (n : ℝ) ^ ε' :=
            mul_le_mul_of_nonneg_right hNumLe (by positivity)
        _ = K * ((n : ℝ) ^ (1 - ε') * (n : ℝ) ^ ε') := by ring
        _ = K * (n : ℝ) := by
            rw [← Real.rpow_add hnPos, sub_add_cancel, Real.rpow_one]
    have hBLeN : B ≤ (n : ℝ) :=
      (Nat.le_ceil B).trans
        (by exact_mod_cast (Nat.le_succ _).trans ((le_max_left _ _).trans hn))
    have hPowGe : 2 * K / η ≤ (n : ℝ) ^ ε' := by
      have hBPos : 0 ≤ B := by positivity
      calc 2 * K / η = B ^ ε' := by
            dsimp [B]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε'Pos.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ ε' := Real.rpow_le_rpow hBPos hBLeN hε'Pos.le
    have hLtEta : K / (n : ℝ) ^ ε' < η := by
      have h1 : K / (n : ℝ) ^ ε' ≤ η / 2 := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hnPos ε')]
        have := (div_le_iff₀ hη).mp hPowGe
        linarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt hDivLe hLtEta
  obtain ⟨C₀, hC₀, hApproxEv⟩ := lem_dnfs_approximate
  let rSeq : ℕ → ℝ := fun n ↦ C₀ * (w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2
  have hrSeq0 : ∀ n, 0 ≤ rSeq n := fun n ↦ by dsimp [rSeq]; positivity
  have hrTendsto : Filter.Tendsto (fun n : ℕ ↦ rSeq n / (n : ℝ)) Filter.atTop (nhds 0) := by
    have hEq : (fun n : ℕ ↦ rSeq n / (n : ℝ)) =
        fun n : ℕ ↦ C₀ * (((w n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) / (n : ℝ)) := by
      ext n; dsimp [rSeq]; ring
    rw [hEq, show (0 : ℝ) = C₀ * 0 by ring]
    exact hwTendsto.const_mul C₀
  have hEv1 := hApproxEv hw1 hwTendsto (show (0 : ℝ) < 1 / 8 by norm_num)
  have hEv2 := lem_dnfs_are_dumb hrSeq0 hrTendsto (show (0 : ℝ) < 1 / 8 by norm_num)
  filter_upwards [hEv1, hEv2, Filter.eventually_ge_atTop 2] with n hAppr hDumb hn2 C hC
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hExpMono : (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) ≤ (2 : ℝ) ^ ((n : ℝ) ^ α) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (Real.rpow_le_rpow_of_exponent_le hn1R (by dsimp [α]; linarith [min_le_left ε (1 / 6)]))
  refine hExpMono.trans ?_
  by_contra hSmallC
  push Not at hSmallC
  have hCeilLe : ((n : ℝ) ^ α) ≤ (w n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hSizeLe2w : (C.size : ℝ) ≤ (2 : ℝ) ^ (w n) := by
    rw [← Real.rpow_natCast]
    exact hSmallC.le.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hCeilLe)
  obtain ⟨ℳ, hKR, hGe⟩ := hAppr C hC hSizeLe2w
  have hLe := hDumb ℳ hKR.1 hKR.2.2
  linarith

/-- **Theorem 1 (`thm:main`, `main.tex:67-70`)**: bipartite perfect matching on $K_{n,n}$ requires
monotone circuits of size at least $2^{n^{1/3 - \varepsilon}}$ for every $\varepsilon > 0$ and all
sufficiently large $n$. -/
theorem thm_main {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C : Circuit Monotone.signature (n * n) 1,
        C.Computes Monotone.interpretation (single (bipartitePerfectMatching n)) →
        (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) ≤ (C.size : ℝ) := by
  filter_upwards [thm_main_on_suppD hε] with n hn C hC
  exact hn C (hC.computesOn (suppD n))

/-- Extended-complexity (`Cslib.Circuits.ecomplexity`) formulation of **Theorem 1 (`thm:main`)**. -/
theorem thm_main_ecomplexity {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε))) : ℕ∞) ≤
        ecomplexity Monotone.interpretation (single (bipartitePerfectMatching n)) := by
  filter_upwards [thm_main hε] with n hn
  rw [le_ecomplexity_iff]; intro C hC; exact_mod_cast Nat.ceil_le.mpr (hn C hC)

/-- Non-vacuity witness on $K_{2,2}$ (`n = 2`): an explicit 3-gate monotone circuit computing
`bipartitePerfectMatching 2`. -/
theorem thm_main_witness :
    ∃ C : Circuit Monotone.signature (2 * 2) 1,
      C.Computes Monotone.interpretation (single (bipartitePerfectMatching 2)) ∧ C.size = 3 := by
  let p0 : Program Monotone.signature (2 * 2) 0 := .empty
  let p1 : Program Monotone.signature (2 * 2) 1 :=
    p0.gate ⟨.and, ![.input (finProdFinEquiv (0, 0)), .input (finProdFinEquiv (1, 1))]⟩
  let p2 : Program Monotone.signature (2 * 2) 2 :=
    p1.gate ⟨.and, ![.input (finProdFinEquiv (0, 1)), .input (finProdFinEquiv (1, 0))]⟩
  let p3 : Program Monotone.signature (2 * 2) 3 := p2.gate ⟨.or, ![.gate 0, .gate 1]⟩
  refine ⟨⟨p3, fun _ ↦ .gate 2⟩, fun x ↦ funext fun i ↦ ?_, rfl⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  change ((x (finProdFinEquiv (0, 0)) && x (finProdFinEquiv (1, 1))) ||
    (x (finProdFinEquiv (0, 1)) && x (finProdFinEquiv (1, 0)))) = bipartitePerfectMatching 2 x
  apply Bool.eq_iff_iff.mpr; rw [bipartitePerfectMatching_eq_true_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, BipartiteMatching.HasPerfectMatching,
    BipartiteMatching.graph]
  constructor
  · rintro (⟨h00, h11⟩ | ⟨h01, h10⟩)
    · exact ⟨1, fun v ↦ by fin_cases v <;> assumption⟩
    · exact ⟨Equiv.swap 0 1, fun v ↦ by fin_cases v <;> simp [h01, h10]⟩
  · rintro ⟨σ, hσ⟩
    have h0 := hσ 0; have h1 := hσ 1
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rcases hσ0 : σ 0 with ⟨v0, hv0⟩; rcases hσ1 : σ 1 with ⟨v1, hv1⟩
    rw [hσ0] at h0 hne; rw [hσ1] at h1 hne
    interval_cases v0 <;> interval_cases v1
    exacts [absurd rfl hne, Or.inl ⟨h0, h1⟩, Or.inr ⟨h0, h1⟩, absurd rfl hne]

end

end Papers.arxiv_2507_16105
