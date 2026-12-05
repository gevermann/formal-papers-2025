module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications", arXiv:2502.01875
   (v1), https://arxiv.org/abs/2502.01875. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01875.CubeRootSplitting

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Recursive Coefficients, Summand, and Telescoping $k = 2$ Tail Identity

Formalization of the recursive coefficients $A_{k,i}(b_1, \ldots, b_k)$, their Lagrange product
closed form, the multivariable summand, and the core telescoping $k = 2$ tail identity from
George E. Andrews and Mohamed El Bachraoui, *On a formula of the $q$-series
${}_{2k+4}\phi_{2k+3}$ and its applications* (`main.tex`,
arXiv:2502.01875v1).

## Main declarations

* Recursive coefficients and summand: `Papers.arxiv_2502_01875.coeffA`
  (`Papers.arxiv_2502_01875.coeffA_def`, `Papers.arxiv_2502_01875.coeffA_zero`,
  `Papers.arxiv_2502_01875.coeffA_last`, `Papers.arxiv_2502_01875.coeffA_penult`,
  `Papers.arxiv_2502_01875.coeffA_lt`), Lagrange closed form
  `Papers.arxiv_2502_01875.coeffA_eq_prod`, and `Papers.arxiv_2502_01875.generalSumTerm`
  (`Papers.arxiv_2502_01875.generalSumTerm_def`,
  `Papers.arxiv_2502_01875.generalSumTerm_zero`).
* Telescoping tail identity: `Papers.arxiv_2502_01875.summable_norm_tail_k_two`,
  `Papers.arxiv_2502_01875.hasSum_tail_k_two`, and `Papers.arxiv_2502_01875.tsum_tail_k_two`.

## Source correspondence

* `main.tex`:
  - Section 1, `\label{thm general}` (lines 116--137): `Papers.arxiv_2502_01875.coeffA`,
    `Papers.arxiv_2502_01875.coeffA_eq_prod`, `Papers.arxiv_2502_01875.generalSumTerm`.
  - Section 1, `\label{cor k-2,3}`(a) (lines 146--148):
    `Papers.arxiv_2502_01875.summable_norm_tail_k_two`,
    `Papers.arxiv_2502_01875.hasSum_tail_k_two`, `Papers.arxiv_2502_01875.tsum_tail_k_two`
    (with shifted index $r \in \mathbb{N}$ used in the induction for `\label{thm general}`).

## Formalization Notes

None in the formalized statements (standard nondegeneracy hypotheses are stated explicitly).
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Recursive coefficients `coeffA`, Lagrange closed form, and summand `generalSumTerm` -/

section CoefficientsAndSummand

/-- Recursive coefficients $A_{k,i}(b_1, \ldots, b_k)$ from the general theorem (with $k = n + 1$
and $0$-indexed arguments `b : Fin (n + 1) → ℂ`, `i : Fin (n + 1)`). -/
@[expose] noncomputable def coeffA : ∀ {n : ℕ}, (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ
  | 0, _, _ => 1
  | n + 1, b, i =>
    let bk := b (Fin.last (n + 1))
    let bp := b (Fin.last n).castSucc
    let c := qC bk bp
    let b' : Fin (n + 1) → ℂ := fun j ↦ if j = Fin.last n then bk else b j.castSucc
    let b₀ : Fin (n + 1) → ℂ := fun j ↦ b j.castSucc
    if h1 : i = Fin.last (n + 1) then
      c * coeffA b' (Fin.last n)
    else if h2 : i = (Fin.last n).castSucc then
      -c * coeffA b₀ (Fin.last n)
    else
      let j : Fin (n + 1) := ⟨i.1, by
        have : i.1 ≠ n + 1 := fun h ↦ h1 (Fin.ext h)
        have : i.1 ≠ n := fun h ↦ h2 (Fin.ext h); have := i.2; omega⟩
      c * (coeffA b' j - coeffA b₀ j)

/-- Explicit recursive characterization of `Papers.arxiv_2502_01875.coeffA` at `n + 1`. -/
theorem coeffA_def {n : ℕ} (b : Fin (n + 2) → ℂ) (i : Fin (n + 2)) :
    coeffA b i =
      if h1 : i = Fin.last (n + 1) then
        qC (b (Fin.last (n + 1))) (b (Fin.last n).castSucc) *
          coeffA
            (fun j : Fin (n + 1) ↦ if j = Fin.last n then b (Fin.last (n + 1)) else b j.castSucc)
            (Fin.last n)
      else if h2 : i = (Fin.last n).castSucc then
        -qC (b (Fin.last (n + 1))) (b (Fin.last n).castSucc) *
          coeffA (fun j : Fin (n + 1) ↦ b j.castSucc) (Fin.last n)
      else
        qC (b (Fin.last (n + 1))) (b (Fin.last n).castSucc) *
          (coeffA
              (fun j : Fin (n + 1) ↦
                if j = Fin.last n then b (Fin.last (n + 1)) else b j.castSucc)
              ⟨i.1, by
                have : i.1 ≠ n + 1 := fun h ↦ h1 (Fin.ext h)
                have : i.1 ≠ n := fun h ↦ h2 (Fin.ext h); have := i.2; omega⟩ -
            coeffA (fun j : Fin (n + 1) ↦ b j.castSucc)
              ⟨i.1, by
                have : i.1 ≠ n + 1 := fun h ↦ h1 (Fin.ext h)
                have : i.1 ≠ n := fun h ↦ h2 (Fin.ext h); have := i.2; omega⟩) :=
  rfl

/-- Base case $A_{1,1}(b_1) = 1$. -/
@[simp, grind =]
theorem coeffA_zero (b : Fin 1 → ℂ) (i : Fin 1) : coeffA b i = 1 := rfl

/-- Last-index branch $A_{k, k}(b_1, \ldots, b_k) = C(b_k, b_{k-1}) A_{k-1, k-1}(b_1, \ldots,
b_{k-2}, b_k)$. -/
theorem coeffA_last {n : ℕ} (b : Fin (n + 2) → ℂ) :
    coeffA b (Fin.last (n + 1)) =
      qC (b (Fin.last (n + 1))) (b (Fin.last n).castSucc) *
        coeffA
          (fun j : Fin (n + 1) ↦ if j = Fin.last n then b (Fin.last (n + 1)) else b j.castSucc)
          (Fin.last n) := by
  rw [coeffA_def]
  split_ifs with h1 <;> first | rfl | exact (h1 rfl).elim

/-- Penultimate-index branch $A_{k, k-1}(b_1, \ldots, b_k) = -C(b_k, b_{k-1})
A_{k-1, k-1}(b_1, \ldots, b_{k-1})$. -/
theorem coeffA_penult {n : ℕ} (b : Fin (n + 2) → ℂ) :
    coeffA b (Fin.last n).castSucc =
      -qC (b (Fin.last (n + 1))) (b (Fin.last n).castSucc) *
        coeffA (fun j : Fin (n + 1) ↦ b j.castSucc) (Fin.last n) := by
  rw [coeffA_def]
  split_ifs with h1 h2
  · exact (Fin.castSucc_ne_last _ h1).elim
  · rfl
  · exact (h2 rfl).elim

/-- Lower-index branch ($1 \le i \le k - 2$) for `Papers.arxiv_2502_01875.coeffA`. -/
theorem coeffA_lt {n : ℕ} (b : Fin (n + 2) → ℂ) {i : Fin (n + 2)} (hi : i.1 < n) :
    coeffA b i =
      qC (b (Fin.last (n + 1))) (b (Fin.last n).castSucc) *
        (coeffA
            (fun j : Fin (n + 1) ↦ if j = Fin.last n then b (Fin.last (n + 1)) else b j.castSucc)
            ⟨i.1, Nat.lt_succ_of_lt hi⟩ -
          coeffA (fun j : Fin (n + 1) ↦ b j.castSucc) ⟨i.1, Nat.lt_succ_of_lt hi⟩) := by
  rw [coeffA_def]
  split_ifs with h1 h2
  · exfalso; have hv := congrArg Fin.val h1; simp only [Fin.val_last] at hv; omega
  · exfalso; have hv := congrArg Fin.val h2
    simp only [Fin.val_castSucc, Fin.val_last] at hv; omega
  · rfl

private lemma dropPenult_injective (n : ℕ) :
    Function.Injective
      (fun j : Fin (n + 1) ↦ if j = Fin.last n then Fin.last (n + 1) else j.castSucc) := by
  intro j₁ j₂ h
  by_cases h₁ : j₁ = Fin.last n <;> by_cases h₂ : j₂ = Fin.last n
  · rw [h₁, h₂]
  · simp only [h₁, ite_true, h₂, ite_false] at h
    have hv := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_castSucc] at hv; omega
  · simp only [h₁, ite_false, h₂, ite_true] at h
    have hv := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_castSucc] at hv; omega
  · simp only [h₁, h₂, ite_false] at h; exact Fin.castSucc_injective _ h

private lemma prod_erase_last_fin {n : ℕ} (f : Fin (n + 1) → ℂ) :
    (∏ j ∈ Finset.univ.erase (Fin.last n), f j) = ∏ j : Fin n, f j.castSucc := by
  refine (Finset.prod_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro j _; exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
  · intro k hk
    have hkn : k.1 ≠ n := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
    exact ⟨⟨k.1, by have := k.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma prod_erase_castSucc_fin {n : ℕ} (f : Fin (n + 1) → ℂ) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i.castSucc, f j) =
      f (Fin.last n) * ∏ j ∈ Finset.univ.erase i, f j.castSucc := by
  have hmem : Fin.last n ∈ (Finset.univ.erase i.castSucc : Finset (Fin (n + 1))) :=
    Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ f hmem]; congr 1
  refine (Finset.prod_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro j hj
    exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j,
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.castSucc_injective _ h),
        Finset.mem_univ _⟩⟩
  · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
  · intro k hk
    rcases Finset.mem_erase.mp hk with ⟨hk1, hk2⟩
    have hkn : k.1 ≠ n := fun h ↦ hk1 (Fin.ext h)
    exact ⟨⟨k.1, by have := k.2; omega⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hk2).1 (congrArg Fin.castSucc h), Finset.mem_univ _⟩,
      Fin.ext rfl⟩

/-- Lagrange closed form for `Papers.arxiv_2502_01875.coeffA`: when the nodes $b_i + b_i^{-1}$
are pairwise distinct, $A_{k,i}(b_1, \ldots, b_k) = \prod_{j \ne i} C(b_i, b_j)$. -/
theorem coeffA_eq_prod :
    ∀ {n : ℕ} {b : Fin (n + 1) → ℂ},
      (∀ i j : Fin (n + 1), i ≠ j → b i + (b i)⁻¹ ≠ b j + (b j)⁻¹) →
      ∀ i : Fin (n + 1), coeffA b i = ∏ j ∈ Finset.univ.erase i, qC (b i) (b j)
  | 0, _, _, i => by rw [Fin.eq_zero i]; simp
  | n + 1, b, hb, i => by
    let b' : Fin (n + 1) → ℂ :=
      fun j ↦ if j = Fin.last n then b (Fin.last (n + 1)) else b j.castSucc
    let b₀ : Fin (n + 1) → ℂ := fun j ↦ b j.castSucc
    have hb' : ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → b' j₁ + (b' j₁)⁻¹ ≠ b' j₂ + (b' j₂)⁻¹ := by
      intro j₁ j₂ hj
      have hj₁ : b' j₁ = b (if j₁ = Fin.last n then Fin.last (n + 1) else j₁.castSucc) := by
        dsimp only [b']; split_ifs <;> rfl
      have hj₂ : b' j₂ = b (if j₂ = Fin.last n then Fin.last (n + 1) else j₂.castSucc) := by
        dsimp only [b']; split_ifs <;> rfl
      rw [hj₁, hj₂]
      exact hb _ _ fun h ↦ hj (dropPenult_injective n h)
    have hb₀ : ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → b₀ j₁ + (b₀ j₁)⁻¹ ≠ b₀ j₂ + (b₀ j₂)⁻¹ :=
      fun j₁ j₂ hj ↦ hb _ _ fun h ↦ hj (Fin.castSucc_injective _ h)
    have hne12 : Fin.last (n + 1) ≠ (Fin.last n).castSucc := (Fin.castSucc_ne_last _).symm
    by_cases h1 : i = Fin.last (n + 1)
    · subst h1
      rw [coeffA_last, coeffA_eq_prod hb' (Fin.last n), prod_erase_last_fin,
        prod_erase_last_fin, Fin.prod_univ_castSucc, mul_comm _ (qC _ _)]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [b', ite_true, Fin.castSucc_ne_last j, ite_false]
    · by_cases h2 : i = (Fin.last n).castSucc
      · subst h2
        rw [coeffA_penult, coeffA_eq_prod hb₀ (Fin.last n), qC_swap (b (Fin.last (n + 1))),
          prod_erase_last_fin, prod_erase_castSucc_fin, prod_erase_last_fin]
        simp only [neg_neg, b₀]
      · have hi_lt : i.1 < n := by
          have hi1 : i.1 ≠ n + 1 := fun h ↦ h1 (Fin.ext h)
          have hi2 : i.1 ≠ n := fun h ↦ h2 (Fin.ext h)
          have hi3 := i.2
          omega
        obtain ⟨i_n, rfl⟩ : ∃ i_n : Fin n, i = i_n.castSucc.castSucc :=
          ⟨⟨i.1, hi_lt⟩, Fin.ext rfl⟩
        have hb'_i : coeffA (fun j : Fin (n + 1) ↦
            if j = Fin.last n then b (Fin.last (n + 1)) else b j.castSucc)
            ⟨i_n.castSucc.castSucc.1, Nat.lt_succ_of_lt hi_lt⟩ = coeffA b' i_n.castSucc := rfl
        have hb₀_i : coeffA (fun j : Fin (n + 1) ↦ b j.castSucc)
            ⟨i_n.castSucc.castSucc.1, Nat.lt_succ_of_lt hi_lt⟩ = coeffA b₀ i_n.castSucc := rfl
        rw [coeffA_lt b hi_lt, hb'_i, hb₀_i, coeffA_eq_prod hb' i_n.castSucc,
          coeffA_eq_prod hb₀ i_n.castSucc, prod_erase_castSucc_fin, prod_erase_castSucc_fin]
        have hbi' : b' i_n.castSucc = b i_n.castSucc.castSucc := by
          simp only [b', Fin.castSucc_ne_last i_n, ite_false]
        have hbi₀ : b₀ i_n.castSucc = b i_n.castSucc.castSucc := rfl
        have hp' : (∏ j ∈ Finset.univ.erase i_n, qC (b' i_n.castSucc) (b' j.castSucc)) =
            ∏ j ∈ Finset.univ.erase i_n, qC (b i_n.castSucc.castSucc) (b j.castSucc.castSucc) :=
          Finset.prod_congr rfl fun j _ ↦ by
            rw [hbi']; simp only [b', Fin.castSucc_ne_last j, ite_false]
        have hp₀ : (∏ j ∈ Finset.univ.erase i_n, qC (b₀ i_n.castSucc) (b₀ j.castSucc)) =
            ∏ j ∈ Finset.univ.erase i_n, qC (b i_n.castSucc.castSucc) (b j.castSucc.castSucc) :=
          rfl
        rw [hp', hp₀, hbi', hbi₀, show b' (Fin.last n) = b (Fin.last (n + 1)) by simp [b'],
          show b₀ (Fin.last n) = b (Fin.last n).castSucc by rfl, ← sub_mul, ← mul_assoc,
          qC_mul_sub_qC (hb _ _ h2) (hb _ _ h1) (hb _ _ hne12),
          prod_erase_castSucc_fin, prod_erase_castSucc_fin, mul_assoc]

/-- Summand of the $(k - 1)$-fold series in `\label{thm general}` for $k = n + 1$ parameters:
`((∏ i : Fin n, (b i.succ, (b i.succ)⁻¹; q)_{s i}) * q ^ ∑ i : Fin n, (n - i.1) * m i) /
  ∏ i : Fin n, (q * b i.castSucc, q * (b i.castSucc)⁻¹; q)_{s i}`
where $s_i = \sum_{j \le i} m_j$. -/
@[expose] noncomputable def generalSumTerm {n : ℕ} (b : Fin (n + 1) → ℂ) (q : ℂ) (m : Fin n → ℕ) :
    ℂ :=
  (∏ i : Fin n,
      qPochhammer (b i.succ) q (∑ j ∈ Finset.Iic i, m j) *
        qPochhammer (b i.succ)⁻¹ q (∑ j ∈ Finset.Iic i, m j)) *
    q ^ (∑ i : Fin n, (n - i.1) * m i) /
    ∏ i : Fin n,
      qPochhammer (q * b i.castSucc) q (∑ j ∈ Finset.Iic i, m j) *
        qPochhammer (q * (b i.castSucc)⁻¹) q (∑ j ∈ Finset.Iic i, m j)

/-- Explicit defining formula for `Papers.arxiv_2502_01875.generalSumTerm`. -/
theorem generalSumTerm_def {n : ℕ} (b : Fin (n + 1) → ℂ) (q : ℂ) (m : Fin n → ℕ) :
    generalSumTerm b q m =
      (∏ i : Fin n,
          qPochhammer (b i.succ) q (∑ j ∈ Finset.Iic i, m j) *
            qPochhammer (b i.succ)⁻¹ q (∑ j ∈ Finset.Iic i, m j)) *
        q ^ (∑ i : Fin n, (n - i.1) * m i) /
        ∏ i : Fin n,
          qPochhammer (q * b i.castSucc) q (∑ j ∈ Finset.Iic i, m j) *
            qPochhammer (q * (b i.castSucc)⁻¹) q (∑ j ∈ Finset.Iic i, m j) :=
  rfl

/-- At `n = 0` ($k = 1$), the unique summand of `Papers.arxiv_2502_01875.generalSumTerm`
is `1`. -/
@[simp, grind =]
theorem generalSumTerm_zero (b : Fin 1 → ℂ) (q : ℂ) (m : Fin 0 → ℕ) :
    generalSumTerm b q m = 1 := by simp [generalSumTerm_def]

end CoefficientsAndSummand

/-! ### Core telescoping tail identity (`k = 2` tail) -/

section TelescopingTail

private lemma one_sub_pair_diff {y z : ℂ} (hy : y ≠ 0) (hz : z ≠ 0) (t : ℂ) :
    (1 - y * t) * (1 - y⁻¹ * t) - (1 - z * t) * (1 - z⁻¹ * t) =
      (z + z⁻¹ - y - y⁻¹) * t := by
  field_simp [hy, hz]; ring

private noncomputable def invQPochBound (a q : ℂ) : ℝ :=
  (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) / ‖qPochhammerInf a q‖

private lemma invQPochBound_nonneg (a q : ℂ) : 0 ≤ invQPochBound a q := by
  unfold invQPochBound; positivity

private lemma norm_inv_qPochhammer_le' {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0) (n : ℕ) :
    ‖(qPochhammer a q n)⁻¹‖ ≤ invQPochBound a q :=
  QCalculus.norm_inv_qPochhammer_le hq ha n

private lemma norm_tail_k_two_le {y z q : ℂ} (hq : ‖q‖ < 1)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) (k : ℕ) :
    ‖q ^ k * (qPochhammer z q k * qPochhammer z⁻¹ q k) /
        (qPochhammer (q * y) q k * qPochhammer (q / y) q k)‖ ≤
      (Real.exp (‖z‖ / (1 - ‖q‖)) * Real.exp (‖z⁻¹‖ / (1 - ‖q‖)) *
        invQPochBound (q * y) q * invQPochBound (q / y) q) * ‖q‖ ^ k := by
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 := QCalculus.norm_qPochhammer_le_exp z hq k
  have h2 := QCalculus.norm_qPochhammer_le_exp z⁻¹ hq k
  have h3 := norm_inv_qPochhammer_le' hq hy1 k
  have h4 := norm_inv_qPochhammer_le' hq hy2 k
  have h1nn := (Real.exp_pos (‖z‖ / (1 - ‖q‖))).le
  have h2nn := (Real.exp_pos (‖z⁻¹‖ / (1 - ‖q‖))).le
  have h3nn := invQPochBound_nonneg (q * y) q
  have h4nn := invQPochBound_nonneg (q / y) q
  calc ‖q‖ ^ k * (‖qPochhammer z q k‖ * ‖qPochhammer z⁻¹ q k‖) *
        (‖(qPochhammer (q * y) q k)⁻¹‖ * ‖(qPochhammer (q / y) q k)⁻¹‖)
      ≤ ‖q‖ ^ k * (Real.exp (‖z‖ / (1 - ‖q‖)) * Real.exp (‖z⁻¹‖ / (1 - ‖q‖))) *
          (invQPochBound (q * y) q * invQPochBound (q / y) q) := by gcongr
    _ = _ := by ring

/-- Absolute summability of the shifted $k = 2$ tail series for $\lVert q \rVert < 1$,
$(qy; q)_\infty \ne 0$, and $(q/y; q)_\infty \ne 0$ (without excluding $y = \pm 1$ or
$z = \pm 1$). -/
theorem summable_norm_tail_k_two {y z q : ℂ} (hq : ‖q‖ < 1)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) (r : ℕ) :
    Summable fun m : ℕ ↦
      ‖q ^ (r + m) * (qPochhammer z q (r + m) * qPochhammer z⁻¹ q (r + m)) /
        (qPochhammer (q * y) q (r + m) * qPochhammer (q / y) q (r + m))‖ := by
  let C : ℝ := Real.exp (‖z‖ / (1 - ‖q‖)) * Real.exp (‖z⁻¹‖ / (1 - ‖q‖)) *
    invQPochBound (q * y) q * invQPochBound (q / y) q
  have hC : 0 ≤ C := by
    have := invQPochBound_nonneg (q * y) q; have := invQPochBound_nonneg (q / y) q; positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
  refine (norm_tail_k_two_le hq hy1 hy2 (r + m)).trans ?_
  rw [pow_add]
  have hqr : ‖q‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  calc C * (‖q‖ ^ r * ‖q‖ ^ m) ≤ C * (1 * ‖q‖ ^ m) := by gcongr
    _ = C * ‖q‖ ^ m := by ring

private lemma pair_tel_core {A B C D P Q R S u : ℂ} (hC : C ≠ 0) (hD : D ≠ 0) (hP : P ≠ 0)
    (hQ : Q ≠ 0) (h : P * Q - R * S = u) :
    A * B / (C * D) - (A * R) * (B * S) / ((C * P) * (D * Q)) =
      u * (A * B) / ((C * P) * (D * Q)) := by
  field_simp; rw [h]

private lemma pair_telescope_alg {A B C D y z t : ℂ} (hy : y ≠ 0) (hz : z ≠ 0)
    (hC : C ≠ 0) (hD : D ≠ 0) (h1 : 1 - y * t ≠ 0) (h2 : 1 - y⁻¹ * t ≠ 0) :
    A * B / (C * D) - (A * (1 - z * t)) * (B * (1 - z⁻¹ * t)) /
        ((C * (1 - y * t)) * (D * (1 - y⁻¹ * t))) =
      (z + z⁻¹ - y - y⁻¹) * (t * (A * B) / ((C * (1 - y * t)) * (D * (1 - y⁻¹ * t)))) := by
  rw [pair_tel_core hC hD h1 h2 (one_sub_pair_diff hy hz t)]; ring

private lemma tail_k_two_telescope {y z q : ℂ} (hy : y ≠ 0) (hz : z ≠ 0) (k : ℕ)
    (h1 : qPochhammer (q * y) q (k + 1) ≠ 0) (h2 : qPochhammer (q / y) q (k + 1) ≠ 0) :
    (qPochhammer z q (k + 1) * qPochhammer z⁻¹ q (k + 1)) /
        (qPochhammer (q * y) q k * qPochhammer (q / y) q k) -
      (qPochhammer z q (k + 2) * qPochhammer z⁻¹ q (k + 2)) /
        (qPochhammer (q * y) q (k + 1) * qPochhammer (q / y) q (k + 1)) =
      (z + z⁻¹ - y - y⁻¹) *
        (q ^ (k + 1) * (qPochhammer z q (k + 1) * qPochhammer z⁻¹ q (k + 1)) /
          (qPochhammer (q * y) q (k + 1) * qPochhammer (q / y) q (k + 1))) := by
  have hs1 := TauCeti.qPochhammer_succ (q * y) q k
  have hs2 := TauCeti.qPochhammer_succ (q / y) q k
  have hqy0 : qPochhammer (q * y) q k ≠ 0 := left_ne_zero_of_mul (hs1 ▸ h1)
  have hqyi0 : qPochhammer (q / y) q k ≠ 0 := left_ne_zero_of_mul (hs2 ▸ h2)
  have hf1 : 1 - y * q ^ (k + 1) ≠ 0 := by
    have h := right_ne_zero_of_mul (hs1 ▸ h1)
    rwa [show q * y * q ^ k = y * q ^ (k + 1) by rw [pow_succ']; ring] at h
  have hf2 : 1 - y⁻¹ * q ^ (k + 1) ≠ 0 := by
    have h := right_ne_zero_of_mul (hs2 ▸ h2)
    rwa [show q / y * q ^ k = y⁻¹ * q ^ (k + 1) by rw [pow_succ', div_eq_mul_inv]; ring] at h
  rw [TauCeti.qPochhammer_succ z q (k + 1), TauCeti.qPochhammer_succ z⁻¹ q (k + 1), hs1, hs2,
    show q * y * q ^ k = y * q ^ (k + 1) by rw [pow_succ']; ring,
    show q / y * q ^ k = y⁻¹ * q ^ (k + 1) by rw [pow_succ', div_eq_mul_inv]; ring]
  exact pair_telescope_alg hy hz hqy0 hqyi0 hf1 hf2

/-- Core telescoping tail identity (`HasSum` form) for $\lVert q \rVert < 1$, $y \ne 0$,
$z \ne 0$, $y + y^{-1} \ne z + z^{-1}$, $(qy; q)_\infty \ne 0$, and $(q/y; q)_\infty \ne 0$,
allowing $y = \pm 1$ and $z = \pm 1$. -/
theorem hasSum_tail_k_two {y z q : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0) (hz : z ≠ 0)
    (hyz : y + y⁻¹ ≠ z + z⁻¹) (hy1 : qPochhammerInf (q * y) q ≠ 0)
    (hy2 : qPochhammerInf (q / y) q ≠ 0) (r : ℕ) :
    HasSum
      (fun m : ℕ ↦
        q ^ (r + m) * (qPochhammer z q (r + m) * qPochhammer z⁻¹ q (r + m)) /
          (qPochhammer (q * y) q (r + m) * qPochhammer (q / y) q (r + m)))
      (qC z y *
        ((if r = 0 then (1 - y) * (1 - y⁻¹)
          else qPochhammer z q r * qPochhammer z⁻¹ q r /
            (qPochhammer (q * y) q (r - 1) * qPochhammer (q / y) q (r - 1))) -
          qPochhammerInf z q * qPochhammerInf z⁻¹ q /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q))) := by
  let f : ℕ → ℂ := fun N ↦
    q ^ N * (qPochhammer z q N * qPochhammer z⁻¹ q N) /
      (qPochhammer (q * y) q N * qPochhammer (q / y) q N)
  let v : ℕ → ℂ := fun k ↦
    (qPochhammer z q (k + 1) * qPochhammer z⁻¹ q (k + 1)) /
      (qPochhammer (q * y) q k * qPochhammer (q / y) q k)
  let L : ℂ :=
    qPochhammerInf z q * qPochhammerInf z⁻¹ q /
      (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds L) :=
    (((TauCeti.tendsto_qPochhammer hq z).comp (Filter.tendsto_add_atTop_nat 1)).mul
      ((TauCeti.tendsto_qPochhammer hq z⁻¹).comp (Filter.tendsto_add_atTop_nat 1))).div
      ((TauCeti.tendsto_qPochhammer hq (q * y)).mul (TauCeti.tendsto_qPochhammer hq (q / y)))
      (mul_ne_zero hy1 hy2)
  have hsucc : ∀ s : ℕ, HasSum (fun m : ℕ ↦ f (s + 1 + m)) (qC z y * (v s - L)) := by
    intro s
    rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_tail_k_two hq hy1 hy2 (s + 1))]
    refine (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (hv_lim.comp (Filter.tendsto_add_atTop_nat s)))).congr fun M ↦ ?_
    have hc := qC_mul_sub (Ne.symm hyz)
    have htel : ∀ m : ℕ, f (s + 1 + m) = qC z y * (v (s + m) - v (s + m + 1)) := fun m ↦ by
      have ht : v (s + m) - v (s + m + 1) = (z + z⁻¹ - y - y⁻¹) * f (s + m + 1) :=
        tail_k_two_telescope hy hz (s + m)
          (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hy1 (s + m + 1))
          (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hy2 (s + m + 1))
      rw [show s + 1 + m = s + m + 1 by omega, ht, ← mul_assoc, hc, one_mul]
    have hsub : (∑ m ∈ Finset.range M, (v (s + m) - v (s + m + 1))) = v s - v (s + M) := by
      simpa only [add_zero, add_assoc] using Finset.sum_range_sub' (fun m ↦ v (s + m)) M
    calc qC z y * (v s - (v ∘ fun a ↦ a + s) M)
        = qC z y * (v s - v (s + M)) := by simp only [Function.comp_apply, add_comm]
      _ = qC z y * ∑ m ∈ Finset.range M, (v (s + m) - v (s + m + 1)) := by rw [hsub]
      _ = ∑ m ∈ Finset.range M, qC z y * (v (s + m) - v (s + m + 1)) := Finset.mul_sum _ _ _
      _ = ∑ m ∈ Finset.range M, f (s + 1 + m) := Finset.sum_congr rfl fun m _ ↦ (htel m).symm
  cases r with
  | zero =>
    simp only [ite_true]
    have hdiff := one_sub_pair_diff hy hz 1; simp only [mul_one] at hdiff
    have hsub : qC z y * ((1 - y) * (1 - y⁻¹) - (1 - z) * (1 - z⁻¹)) = 1 := by
      rw [hdiff, qC_mul_sub (Ne.symm hyz)]
    have heq : qC z y * ((1 - y) * (1 - y⁻¹) - L) - f 0 = qC z y * (v 0 - L) := by
      rw [show f 0 = 1 by simp [f], show v 0 = (1 - z) * (1 - z⁻¹) by simp [v]]
      calc qC z y * ((1 - y) * (1 - y⁻¹) - L) - 1
          = qC z y * ((1 - z) * (1 - z⁻¹) - L) +
              (qC z y * ((1 - y) * (1 - y⁻¹) - (1 - z) * (1 - z⁻¹)) - 1) := by ring
        _ = qC z y * ((1 - z) * (1 - z⁻¹) - L) := by rw [hsub, sub_self, add_zero]
    have hsum1 : HasSum (fun m : ℕ ↦ f (m + 1))
        (qC z y * ((1 - y) * (1 - y⁻¹) - L) - ∑ i ∈ Finset.range 1, f i) := by
      rw [Finset.sum_range_one, heq]
      exact (hsucc 0).congr_fun fun m ↦ by rw [zero_add, add_comm 1 m]
    exact ((hasSum_nat_add_iff' 1 (f := f)).mp hsum1).congr_fun fun m ↦ by simp only [f, zero_add]
  | succ s => simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]; exact hsucc s

/-- Core telescoping tail identity (`tsum` form). -/
theorem tsum_tail_k_two {y z q : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0) (hz : z ≠ 0)
    (hyz : y + y⁻¹ ≠ z + z⁻¹) (hy1 : qPochhammerInf (q * y) q ≠ 0)
    (hy2 : qPochhammerInf (q / y) q ≠ 0) (r : ℕ) :
    (∑' m : ℕ,
        q ^ (r + m) * (qPochhammer z q (r + m) * qPochhammer z⁻¹ q (r + m)) /
          (qPochhammer (q * y) q (r + m) * qPochhammer (q / y) q (r + m))) =
      qC z y *
        ((if r = 0 then (1 - y) * (1 - y⁻¹)
          else qPochhammer z q r * qPochhammer z⁻¹ q r /
            (qPochhammer (q * y) q (r - 1) * qPochhammer (q / y) q (r - 1))) -
          qPochhammerInf z q * qPochhammerInf z⁻¹ q /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) :=
  (hasSum_tail_k_two hq hy hz hyz hy1 hy2 r).tsum_eq

end TelescopingTail

end Papers.arxiv_2502_01875
