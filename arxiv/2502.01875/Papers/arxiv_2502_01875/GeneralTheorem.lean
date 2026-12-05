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

public import Papers.arxiv_2502_01875.TelescopingTail

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial

/-!
# General Multivariable $q$-Series Identity

Formalization of the general multivariable $q$-series identity for
$k = n + 1 \ge 1$ parameters from George E. Andrews and Mohamed El Bachraoui, *On a formula of
the $q$-series ${}_{2k+4}\phi_{2k+3}$ and its applications*
(`main.tex`, arXiv:2502.01875v1).

## Main declarations

* Absolute summability: `Papers.arxiv_2502_01875.summable_norm_generalSumTerm`.
* Cleared-pole general identity: `Papers.arxiv_2502_01875.hasSum_general_identity_cleared` and
  `Papers.arxiv_2502_01875.tsum_general_identity_cleared`, proved by induction on $n$ via
  Fubini's theorem and `Papers.arxiv_2502_01875.hasSum_tail_k_two`.
* General multivariable $q$-series identity:
  `Papers.arxiv_2502_01875.hasSum_general_identity` and
  `Papers.arxiv_2502_01875.tsum_general_identity`.

## Source correspondence

* `main.tex`:
  - Section 1, `\label{thm general}` (lines 116--137):
    `Papers.arxiv_2502_01875.summable_norm_generalSumTerm`,
    `Papers.arxiv_2502_01875.hasSum_general_identity_cleared`,
    `Papers.arxiv_2502_01875.tsum_general_identity_cleared`,
    `Papers.arxiv_2502_01875.hasSum_general_identity`,
    `Papers.arxiv_2502_01875.tsum_general_identity`.

## Formalization Notes

None in the formalized statements (unused parameter $N \in \mathbb{N}_0$ in line 117 is omitted,
and standard nondegeneracy hypotheses are stated explicitly).
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Cleared-pole general theorem and Theorem 1 -/

section GeneralTheorem

private noncomputable def invQPochBound (a q : ℂ) : ℝ :=
  (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) / ‖qPochhammerInf a q‖

private lemma invQPochBound_nonneg (a q : ℂ) : 0 ≤ invQPochBound a q := by
  unfold invQPochBound; positivity

private lemma norm_inv_qPochhammer_le' {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0) (n : ℕ) :
    ‖(qPochhammer a q n)⁻¹‖ ≤ invQPochBound a q :=
  QCalculus.norm_inv_qPochhammer_le hq ha n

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

private def finSnocEquiv (n : ℕ) : (Fin n → ℕ) × ℕ ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.snoc p.1 p.2
  invFun v := (Fin.init v, v (Fin.last n))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv v := Fin.snoc_init_self v

private lemma summable_pi_pow {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : Fin n → ℕ ↦ ∏ i : Fin n, r ^ (m i) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    refine (finSnocEquiv n).summable_iff.mp ?_
    refine (ih.mul_of_nonneg (summable_geometric_of_lt_one hr0 hr1)
      (fun m ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg hr0 (m i))
      (fun k ↦ pow_nonneg hr0 k)).congr fun p ↦ ?_
    dsimp only [Function.comp_apply, finSnocEquiv, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_castSucc]; simp

/-- Absolute summability of the $(k - 1)$-fold series in `\label{thm general}` for
$\lVert q \rVert < 1$ and nonvanishing denominator products $(q b_i, q / b_i; q)_\infty \ne 0$
($1 \le i \le k - 1$). -/
theorem summable_norm_generalSumTerm {n : ℕ} (b : Fin (n + 1) → ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hbq : ∀ i : Fin n, qPochhammerInf (q * b i.castSucc) q ≠ 0 ∧
      qPochhammerInf (q / b i.castSucc) q ≠ 0) :
    Summable fun m : Fin n → ℕ ↦ ‖generalSumTerm b q m‖ := by
  let F : Fin n → ℝ := fun i ↦
    Real.exp (‖b i.succ‖ / (1 - ‖q‖)) * Real.exp (‖(b i.succ)⁻¹‖ / (1 - ‖q‖)) *
      invQPochBound (q * b i.castSucc) q * invQPochBound (q / b i.castSucc) q
  let K : ℝ := ∏ i : Fin n, F i
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_pi_pow (norm_nonneg q) hq).mul_left K)
  rw [generalSumTerm_def, div_eq_mul_inv, norm_mul, norm_mul, norm_inv, norm_prod, norm_prod,
    norm_pow]
  let s : Fin n → ℕ := fun i ↦ ∑ j ∈ Finset.Iic i, m j
  let G : Fin n → ℝ := fun i ↦
    ‖qPochhammer (b i.succ) q (s i) * qPochhammer (b i.succ)⁻¹ q (s i)‖ *
      ‖qPochhammer (q * b i.castSucc) q (s i) * qPochhammer (q * (b i.castSucc)⁻¹) q (s i)‖⁻¹
  have hprod : (∏ i : Fin n, G i) ≤ K := by
    dsimp only [K]
    gcongr with i
    dsimp only [G, F]
    rw [norm_mul, norm_mul, mul_inv_rev, ← norm_inv, ← norm_inv, ← div_eq_mul_inv]
    have h1 := QCalculus.norm_qPochhammer_le_exp (b i.succ) hq (s i)
    have h2 := QCalculus.norm_qPochhammer_le_exp (b i.succ)⁻¹ hq (s i)
    have h3 := norm_inv_qPochhammer_le' hq (hbq i).1 (s i)
    have h4 := norm_inv_qPochhammer_le' hq (hbq i).2 (s i)
    have h1nn := (Real.exp_pos (‖b i.succ‖ / (1 - ‖q‖))).le
    have h2nn := (Real.exp_pos (‖(b i.succ)⁻¹‖ / (1 - ‖q‖))).le
    have h3nn := invQPochBound_nonneg (q * b i.castSucc) q
    have h4nn := invQPochBound_nonneg (q / b i.castSucc) q
    calc ‖qPochhammer (b i.succ) q (s i)‖ * ‖qPochhammer (b i.succ)⁻¹ q (s i)‖ *
          (‖(qPochhammer (q / b i.castSucc) q (s i))⁻¹‖ *
            ‖(qPochhammer (q * b i.castSucc) q (s i))⁻¹‖)
        ≤ Real.exp (‖b i.succ‖ / (1 - ‖q‖)) * Real.exp (‖(b i.succ)⁻¹‖ / (1 - ‖q‖)) *
            (invQPochBound (q / b i.castSucc) q * invQPochBound (q * b i.castSucc) q) := by
          gcongr
      _ = _ := by ring
  dsimp only [G] at hprod
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib] at hprod
  have hexp : ∑ i : Fin n, m i ≤ ∑ i : Fin n, (n - i.1) * m i :=
    Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left (m i) (by have := i.2; omega)
  have hpow : ‖q‖ ^ (∑ i : Fin n, (n - i.1) * m i) ≤ ∏ i : Fin n, ‖q‖ ^ (m i) := by
    rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  have hK : 0 ≤ K := Finset.prod_nonneg fun i _ ↦ by
    have := invQPochBound_nonneg (q * b i.castSucc) q
    have := invQPochBound_nonneg (q / b i.castSucc) q; dsimp only [F]; positivity
  calc (∏ i : Fin n, ‖qPochhammer (b i.succ) q (s i) * qPochhammer (b i.succ)⁻¹ q (s i)‖) *
        ‖q‖ ^ (∑ i : Fin n, (n - i.1) * m i) *
        (∏ i : Fin n, ‖qPochhammer (q * b i.castSucc) q (s i) *
          qPochhammer (q * (b i.castSucc)⁻¹) q (s i)‖)⁻¹
      = ((∏ i : Fin n, ‖qPochhammer (b i.succ) q (s i) * qPochhammer (b i.succ)⁻¹ q (s i)‖) *
          (∏ i : Fin n, ‖qPochhammer (q * b i.castSucc) q (s i) *
            qPochhammer (q * (b i.castSucc)⁻¹) q (s i)‖)⁻¹) *
          ‖q‖ ^ (∑ i : Fin n, (n - i.1) * m i) := by ring
    _ ≤ K * ∏ i : Fin n, ‖q‖ ^ (m i) := by gcongr

private lemma sum_Iic_snoc_castSucc {n : ℕ} (m₀ : Fin n → ℕ) (mₙ : ℕ) (k : Fin n) :
    (∑ j ∈ Finset.Iic k.castSucc, Fin.snoc m₀ mₙ j) = ∑ j ∈ Finset.Iic k, m₀ j := by
  refine (Finset.sum_bij (fun l _ ↦ l.castSucc) ?_ ?_ ?_ fun l _ ↦ ?_).symm
  · intro l hl; exact Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hl))
  · intro l₁ _ l₂ _ h; exact Fin.castSucc_injective _ h
  · intro j hj
    have hj_le : j.1 ≤ k.1 := Fin.le_def.mp (Finset.mem_Iic.mp hj)
    exact ⟨⟨j.1, hj_le.trans_lt k.2⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hj_le), Fin.ext rfl⟩
  · simp only [Fin.snoc_castSucc]

private lemma sum_Iic_snoc_last {n : ℕ} (m₀ : Fin n → ℕ) (mₙ : ℕ) :
    (∑ j ∈ Finset.Iic (Fin.last n), Fin.snoc m₀ mₙ j) = (∑ j : Fin n, m₀ j) + mₙ := by
  have hIic : (Finset.Iic (Fin.last n) : Finset (Fin (n + 1))) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun j ↦ Finset.mem_Iic.mpr (Fin.le_last j)
  rw [hIic, Fin.sum_univ_castSucc, Fin.snoc_last]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.snoc_castSucc]

private lemma sum_coeff_snoc {n : ℕ} (m₀ : Fin n → ℕ) (mₙ : ℕ) :
    (∑ i : Fin (n + 1), (n + 1 - i.1) * (Fin.snoc m₀ mₙ : Fin (n + 1) → ℕ) i) =
      (∑ i : Fin n, (n - i.1) * m₀ i) + ((∑ i : Fin n, m₀ i) + mₙ) := by
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last, Nat.add_sub_cancel_left, one_mul]
  have hcast : (∑ i : Fin n,
      (n + 1 - i.castSucc.1) * (Fin.snoc m₀ mₙ : Fin (n + 1) → ℕ) i.castSucc) =
      (∑ i : Fin n, (n - i.1) * m₀ i) + ∑ i : Fin n, m₀ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.snoc_castSucc, Fin.val_castSucc,
      show n + 1 - i.1 = (n - i.1) + 1 by have := i.2; omega, add_mul, one_mul]
  rw [hcast, add_assoc]

private lemma generalSumTerm_snoc {n : ℕ} (b : Fin (n + 2) → ℂ) (q : ℂ) (m₀ : Fin n → ℕ)
    (mₙ : ℕ) :
    generalSumTerm b q (Fin.snoc m₀ mₙ) =
      generalSumTerm (fun j : Fin (n + 1) ↦ b j.castSucc) q m₀ *
        (q ^ ((∑ j : Fin n, m₀ j) + mₙ) *
          (qPochhammer (b (Fin.last (n + 1))) q ((∑ j : Fin n, m₀ j) + mₙ) *
            qPochhammer (b (Fin.last (n + 1)))⁻¹ q ((∑ j : Fin n, m₀ j) + mₙ)) /
          (qPochhammer (q * b (Fin.last n).castSucc) q ((∑ j : Fin n, m₀ j) + mₙ) *
            qPochhammer (q / b (Fin.last n).castSucc) q ((∑ j : Fin n, m₀ j) + mₙ))) := by
  let b₀ : Fin (n + 1) → ℂ := fun j ↦ b j.castSucc
  rw [generalSumTerm_def, generalSumTerm_def, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
    sum_Iic_snoc_last, sum_coeff_snoc, pow_add]
  have hnum : (∏ i : Fin n,
      qPochhammer (b i.castSucc.succ) q
        (∑ j ∈ Finset.Iic i.castSucc, (Fin.snoc m₀ mₙ : Fin (n + 1) → ℕ) j) *
        qPochhammer (b i.castSucc.succ)⁻¹ q
          (∑ j ∈ Finset.Iic i.castSucc, (Fin.snoc m₀ mₙ : Fin (n + 1) → ℕ) j)) =
      ∏ i : Fin n, qPochhammer (b₀ i.succ) q (∑ j ∈ Finset.Iic i, m₀ j) *
        qPochhammer (b₀ i.succ)⁻¹ q (∑ j ∈ Finset.Iic i, m₀ j) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [sum_Iic_snoc_castSucc]; congr 2
  have hden : (∏ i : Fin n,
      qPochhammer (q * b i.castSucc.castSucc) q
        (∑ j ∈ Finset.Iic i.castSucc, (Fin.snoc m₀ mₙ : Fin (n + 1) → ℕ) j) *
        qPochhammer (q * (b i.castSucc.castSucc)⁻¹) q
          (∑ j ∈ Finset.Iic i.castSucc, (Fin.snoc m₀ mₙ : Fin (n + 1) → ℕ) j)) =
      ∏ i : Fin n, qPochhammer (q * b₀ i.castSucc) q (∑ j ∈ Finset.Iic i, m₀ j) *
        qPochhammer (q * (b₀ i.castSucc)⁻¹) q (∑ j ∈ Finset.Iic i, m₀ j) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [sum_Iic_snoc_castSucc]
  rw [hnum, hden, Fin.succ_last, div_eq_mul_inv q (b (Fin.last n).castSucc)]; ring

private lemma generalSumTerm_mul_tail {n : ℕ} (b : Fin (n + 2) → ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hy1 : qPochhammerInf (q * b (Fin.last n).castSucc) q ≠ 0)
    (hy2 : qPochhammerInf (q / b (Fin.last n).castSucc) q ≠ 0) (m₀ : Fin n → ℕ) :
    let y := b (Fin.last n).castSucc
    let z := b (Fin.last (n + 1))
    let r := ∑ j : Fin n, m₀ j
    let b₀ : Fin (n + 1) → ℂ := fun j ↦ b j.castSucc
    let b' : Fin (n + 1) → ℂ := fun j ↦ if j = Fin.last n then z else b j.castSucc
    generalSumTerm b₀ q m₀ *
      (if r = 0 then (1 - y) * (1 - y⁻¹)
       else qPochhammer z q r * qPochhammer z⁻¹ q r /
         (qPochhammer (q * y) q (r - 1) * qPochhammer (q / y) q (r - 1))) =
      ((1 - y) * (1 - y⁻¹)) * generalSumTerm b' q m₀ := by
  intro y z r b₀ b'
  cases n with
  | zero => simp [r]
  | succ d =>
    have hb_den : (∏ i : Fin (d + 1),
        qPochhammer (q * b₀ i.castSucc) q (∑ j ∈ Finset.Iic i, m₀ j) *
          qPochhammer (q * (b₀ i.castSucc)⁻¹) q (∑ j ∈ Finset.Iic i, m₀ j)) =
        ∏ i : Fin (d + 1),
          qPochhammer (q * b' i.castSucc) q (∑ j ∈ Finset.Iic i, m₀ j) *
            qPochhammer (q * (b' i.castSucc)⁻¹) q (∑ j ∈ Finset.Iic i, m₀ j) :=
      Finset.prod_congr rfl fun i _ ↦ by simp only [b₀, b', Fin.castSucc_ne_last i, ite_false]
    rw [generalSumTerm_def b₀, generalSumTerm_def b', hb_den]
    conv_lhs => rw [Fin.prod_univ_castSucc (n := d)]
    conv_rhs => rw [Fin.prod_univ_castSucc (n := d)]
    have hnum_cast : (∏ i : Fin d,
        qPochhammer (b₀ i.castSucc.succ) q (∑ j ∈ Finset.Iic i.castSucc, m₀ j) *
          qPochhammer (b₀ i.castSucc.succ)⁻¹ q (∑ j ∈ Finset.Iic i.castSucc, m₀ j)) =
        ∏ i : Fin d,
          qPochhammer (b' i.castSucc.succ) q (∑ j ∈ Finset.Iic i.castSucc, m₀ j) *
            qPochhammer (b' i.castSucc.succ)⁻¹ q (∑ j ∈ Finset.Iic i.castSucc, m₀ j) :=
      Finset.prod_congr rfl fun i _ ↦ by
        have hne : i.castSucc.succ ≠ Fin.last (d + 1) := by
          intro h; have hv := congrArg Fin.val h
          simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv; omega
        simp only [b₀, b', hne, ite_false]
    have hIic_last : (∑ j ∈ Finset.Iic (Fin.last d), m₀ j) = r := by
      rw [Finset.eq_univ_iff_forall.mpr fun j ↦ Finset.mem_Iic.mpr (Fin.le_last j)]
    rw [hnum_cast, hIic_last, show b₀ (Fin.last d).succ = y from rfl,
      show b' (Fin.last d).succ = z by simp only [b', Fin.succ_last, ite_true]]
    have hkey : qPochhammer y q r * qPochhammer y⁻¹ q r *
        (if r = 0 then (1 - y) * (1 - y⁻¹)
         else qPochhammer z q r * qPochhammer z⁻¹ q r /
           (qPochhammer (q * y) q (r - 1) * qPochhammer (q / y) q (r - 1))) =
        (1 - y) * (1 - y⁻¹) * (qPochhammer z q r * qPochhammer z⁻¹ q r) := by
      cases r with
      | zero => simp
      | succ s =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
        rw [TauCeti.qPochhammer_succ_left y q s, TauCeti.qPochhammer_succ_left y⁻¹ q s,
          mul_comm y q, mul_comm y⁻¹ q, ← div_eq_mul_inv q y]
        let P1 := qPochhammer (q * y) q s; let P2 := qPochhammer (q / y) q s
        let Z := qPochhammer z q (s + 1) * qPochhammer z⁻¹ q (s + 1)
        have hne1 : P1 ≠ 0 := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hy1 s
        have hne2 : P2 ≠ 0 := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hy2 s
        change (1 - y) * P1 * ((1 - y⁻¹) * P2) * (Z / (P1 * P2)) = (1 - y) * (1 - y⁻¹) * Z
        field_simp [hne1, hne2]
    let N := ∏ i : Fin d, qPochhammer (b' i.castSucc.succ) q (∑ j ∈ Finset.Iic i.castSucc, m₀ j) *
      qPochhammer (b' i.castSucc.succ)⁻¹ q (∑ j ∈ Finset.Iic i.castSucc, m₀ j)
    let Q := q ^ ∑ i : Fin (d + 1), (d + 1 - i.1) * m₀ i
    let D := ∏ i : Fin (d + 1), qPochhammer (q * b' i.castSucc) q (∑ j ∈ Finset.Iic i, m₀ j) *
      qPochhammer (q * (b' i.castSucc)⁻¹) q (∑ j ∈ Finset.Iic i, m₀ j)
    let T := if r = 0 then (1 - y) * (1 - y⁻¹) else qPochhammer z q r * qPochhammer z⁻¹ q r /
      (qPochhammer (q * y) q (r - 1) * qPochhammer (q / y) q (r - 1))
    change (N * (qPochhammer y q r * qPochhammer y⁻¹ q r) * Q / D) * T =
      (1 - y) * (1 - y⁻¹) * (N * (qPochhammer z q r * qPochhammer z⁻¹ q r) * Q / D)
    have hrew : (N * (qPochhammer y q r * qPochhammer y⁻¹ q r) * Q / D) * T =
        N * ((qPochhammer y q r * qPochhammer y⁻¹ q r) * T) * Q / D := by ring
    rw [hrew, hkey]; ring

private noncomputable def clearedRhs {n : ℕ} (b : Fin (n + 1) → ℂ) (q : ℂ) : ℂ :=
  ∑ i : Fin (n + 1),
    coeffA b i * (∏ j ∈ Finset.univ.erase i, (1 - b j) * (1 - (b j)⁻¹)) *
      (if i = Fin.last n then 1
       else (qPochhammerInf (q * b (Fin.last n)) q * qPochhammerInf (q / b (Fin.last n)) q) /
         (qPochhammerInf (q * b i) q * qPochhammerInf (q / b i) q))

private lemma clearedRhs_split {n : ℕ} (c : Fin (n + 1) → ℂ) (q : ℂ) :
    clearedRhs c q =
      coeffA c (Fin.last n) * (∏ j : Fin n, (1 - c j.castSucc) * (1 - (c j.castSucc)⁻¹)) +
        ∑ i : Fin n,
          coeffA c i.castSucc * ((1 - c (Fin.last n)) * (1 - (c (Fin.last n))⁻¹)) *
            (∏ j ∈ Finset.univ.erase i, (1 - c j.castSucc) * (1 - (c j.castSucc)⁻¹)) *
            ((qPochhammerInf (q * c (Fin.last n)) q * qPochhammerInf (q / c (Fin.last n)) q) /
              (qPochhammerInf (q * c i.castSucc) q * qPochhammerInf (q / c i.castSucc) q)) := by
  rw [clearedRhs, Fin.sum_univ_castSucc]
  simp only [ite_true, mul_one]
  rw [add_comm]
  congr 1
  · rw [prod_erase_last_fin]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.castSucc_ne_last i, ite_false]
    rw [prod_erase_castSucc_fin]; ring

private lemma clearedRhs_step_alg {n : ℕ} (b : Fin (n + 2) → ℂ) (d π : Fin (n + 2) → ℂ)
    (hπ_ne : ∀ i : Fin (n + 1), π i.castSucc ≠ 0) :
    let y := b (Fin.last n).castSucc
    let z := b (Fin.last (n + 1))
    let b₀ : Fin (n + 1) → ℂ := fun j ↦ b j.castSucc
    let b' : Fin (n + 1) → ℂ := fun j ↦ if j = Fin.last n then z else b j.castSucc
    let P₀ := ∏ j : Fin n, d j.castSucc.castSucc
    let R' := ∑ i : Fin n, coeffA b' i.castSucc * d (Fin.last (n + 1)) *
      (∏ j ∈ Finset.univ.erase i, d j.castSucc.castSucc) *
      (π (Fin.last (n + 1)) / π i.castSucc.castSucc)
    let R₀ := ∑ i : Fin n, coeffA b₀ i.castSucc * d (Fin.last n).castSucc *
      (∏ j ∈ Finset.univ.erase i, d j.castSucc.castSucc) *
      (π (Fin.last n).castSucc / π i.castSucc.castSucc)
    qC z y * (d (Fin.last n).castSucc * (coeffA b' (Fin.last n) * P₀ + R') -
      d (Fin.last (n + 1)) * π (Fin.last (n + 1)) / π (Fin.last n).castSucc *
        (coeffA b₀ (Fin.last n) * P₀ + R₀)) =
      coeffA b (Fin.last (n + 1)) * (d (Fin.last n).castSucc * P₀) +
        (coeffA b (Fin.last n).castSucc * (d (Fin.last (n + 1)) * P₀) *
            (π (Fin.last (n + 1)) / π (Fin.last n).castSucc) +
          ∑ i : Fin n, coeffA b i.castSucc.castSucc *
            (d (Fin.last (n + 1)) * d (Fin.last n).castSucc *
              ∏ j ∈ Finset.univ.erase i, d j.castSucc.castSucc) *
            (π (Fin.last (n + 1)) / π i.castSucc.castSucc)) := by
  intro y z b₀ b' P₀ R' R₀
  have hπy : π (Fin.last n).castSucc ≠ 0 := hπ_ne (Fin.last n)
  have hL : qC z y * (d (Fin.last n).castSucc * (coeffA b' (Fin.last n) * P₀)) =
      coeffA b (Fin.last (n + 1)) * (d (Fin.last n).castSucc * P₀) := by
    rw [coeffA_last b]; dsimp only [y, z, b']; ring
  have hP : -(qC z y * (d (Fin.last (n + 1)) * π (Fin.last (n + 1)) /
      π (Fin.last n).castSucc * (coeffA b₀ (Fin.last n) * P₀))) =
      coeffA b (Fin.last n).castSucc * (d (Fin.last (n + 1)) * P₀) *
        (π (Fin.last (n + 1)) / π (Fin.last n).castSucc) := by
    rw [coeffA_penult b]; dsimp only [y, z, b₀]; ring
  have hR : qC z y * (d (Fin.last n).castSucc * R' -
      d (Fin.last (n + 1)) * π (Fin.last (n + 1)) / π (Fin.last n).castSucc * R₀) =
      ∑ i : Fin n, coeffA b i.castSucc.castSucc *
        (d (Fin.last (n + 1)) * d (Fin.last n).castSucc *
          ∏ j ∈ Finset.univ.erase i, d j.castSucc.castSucc) *
        (π (Fin.last (n + 1)) / π i.castSucc.castSucc) := by
    dsimp only [R', R₀]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeffA_lt b i.2]
    have hb'_eq : coeffA (fun j ↦ if j = Fin.last n then b (Fin.last (n + 1)) else b j.castSucc)
        ⟨i.castSucc.castSucc.1, Nat.lt_succ_of_lt i.2⟩ = coeffA b' i.castSucc := rfl
    have hb₀_eq : coeffA (fun j ↦ b j.castSucc)
        ⟨i.castSucc.castSucc.1, Nat.lt_succ_of_lt i.2⟩ = coeffA b₀ i.castSucc := rfl
    rw [hb'_eq, hb₀_eq]
    field_simp [hπy, hπ_ne i.castSucc]
    dsimp only [y, z]; ring
  calc qC z y * (d (Fin.last n).castSucc * (coeffA b' (Fin.last n) * P₀ + R') -
        d (Fin.last (n + 1)) * π (Fin.last (n + 1)) / π (Fin.last n).castSucc *
          (coeffA b₀ (Fin.last n) * P₀ + R₀))
      = qC z y * (d (Fin.last n).castSucc * (coeffA b' (Fin.last n) * P₀)) +
          (-(qC z y * (d (Fin.last (n + 1)) * π (Fin.last (n + 1)) /
            π (Fin.last n).castSucc * (coeffA b₀ (Fin.last n) * P₀))) +
          qC z y * (d (Fin.last n).castSucc * R' -
            d (Fin.last (n + 1)) * π (Fin.last (n + 1)) / π (Fin.last n).castSucc * R₀)) := by
          ring
    _ = _ := by rw [hL, hP, hR]

private lemma clearedRhs_step {n : ℕ} (b : Fin (n + 2) → ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hbq : ∀ i : Fin (n + 1), qPochhammerInf (q * b i.castSucc) q ≠ 0 ∧
      qPochhammerInf (q / b i.castSucc) q ≠ 0) :
    let y := b (Fin.last n).castSucc
    let z := b (Fin.last (n + 1))
    let b₀ : Fin (n + 1) → ℂ := fun j ↦ b j.castSucc
    let b' : Fin (n + 1) → ℂ := fun j ↦ if j = Fin.last n then z else b j.castSucc
    qC z y * ((1 - y) * (1 - y⁻¹) * clearedRhs b' q -
      (qPochhammerInf z q * qPochhammerInf z⁻¹ q /
        (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) * clearedRhs b₀ q) =
      clearedRhs b q := by
  intro y z b₀ b'
  let d : Fin (n + 2) → ℂ := fun j ↦ (1 - b j) * (1 - (b j)⁻¹)
  let π : Fin (n + 2) → ℂ := fun j ↦ qPochhammerInf (q * b j) q * qPochhammerInf (q / b j) q
  have hπ_ne : ∀ i : Fin (n + 1), π i.castSucc ≠ 0 := fun i ↦ mul_ne_zero (hbq i).1 (hbq i).2
  have hz_inf : qPochhammerInf z q * qPochhammerInf z⁻¹ q =
      d (Fin.last (n + 1)) * π (Fin.last (n + 1)) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq z, TauCeti.qPochhammerInf_eq_mul_shift hq z⁻¹]
    dsimp only [d, π, z]; rw [mul_comm z q, mul_comm z⁻¹ q, ← div_eq_mul_inv q z]; ring
  have hsplit_b' : clearedRhs b' q =
      coeffA b' (Fin.last n) * (∏ j : Fin n, d j.castSucc.castSucc) +
        ∑ i : Fin n, coeffA b' i.castSucc * d (Fin.last (n + 1)) *
          (∏ j ∈ Finset.univ.erase i, d j.castSucc.castSucc) *
          (π (Fin.last (n + 1)) / π i.castSucc.castSucc) := by
    rw [clearedRhs_split]; congr 1
    · congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
        simp only [b', Fin.castSucc_ne_last j, ite_false]; rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [b', ite_true, Fin.castSucc_ne_last i, ite_false]
      have hp : (∏ j ∈ Finset.univ.erase i,
          (1 - (if j.castSucc = Fin.last n then z else b j.castSucc.castSucc)) *
            (1 - (if j.castSucc = Fin.last n then z else b j.castSucc.castSucc)⁻¹)) =
          ∏ j ∈ Finset.univ.erase i, d j.castSucc.castSucc :=
        Finset.prod_congr rfl fun j _ ↦ by simp only [Fin.castSucc_ne_last j, ite_false, d]
      rw [hp]
  have hsplit_b₀ : clearedRhs b₀ q =
      coeffA b₀ (Fin.last n) * (∏ j : Fin n, d j.castSucc.castSucc) +
        ∑ i : Fin n, coeffA b₀ i.castSucc * d (Fin.last n).castSucc *
          (∏ j ∈ Finset.univ.erase i, d j.castSucc.castSucc) *
          (π (Fin.last n).castSucc / π i.castSucc.castSucc) := by rw [clearedRhs_split]
  have hsplit_b : clearedRhs b q =
      coeffA b (Fin.last (n + 1)) *
          (d (Fin.last n).castSucc * ∏ j : Fin n, d j.castSucc.castSucc) +
        (coeffA b (Fin.last n).castSucc *
            (d (Fin.last (n + 1)) * ∏ j : Fin n, d j.castSucc.castSucc) *
            (π (Fin.last (n + 1)) / π (Fin.last n).castSucc) +
          ∑ i : Fin n, coeffA b i.castSucc.castSucc * (d (Fin.last (n + 1)) *
            d (Fin.last n).castSucc * ∏ j ∈ Finset.univ.erase i, d j.castSucc.castSucc) *
            (π (Fin.last (n + 1)) / π i.castSucc.castSucc)) := by
    rw [clearedRhs_split, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast : coeffA b (Fin.last n).castSucc * d (Fin.last (n + 1)) *
        (∏ j ∈ Finset.univ.erase (Fin.last n), d j.castSucc) *
        (π (Fin.last (n + 1)) / π (Fin.last n).castSucc) =
        coeffA b (Fin.last n).castSucc *
          (d (Fin.last (n + 1)) * ∏ j : Fin n, d j.castSucc.castSucc) *
          (π (Fin.last (n + 1)) / π (Fin.last n).castSucc) := by rw [prod_erase_last_fin]; ring
    have hrem : (∑ i : Fin n, coeffA b i.castSucc.castSucc * d (Fin.last (n + 1)) *
        (∏ j ∈ Finset.univ.erase i.castSucc, d j.castSucc) *
        (π (Fin.last (n + 1)) / π i.castSucc.castSucc)) =
        ∑ i : Fin n, coeffA b i.castSucc.castSucc *
          (d (Fin.last (n + 1)) * d (Fin.last n).castSucc *
            ∏ j ∈ Finset.univ.erase i, d j.castSucc.castSucc) *
          (π (Fin.last (n + 1)) / π i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [prod_erase_castSucc_fin]; ring
    change _ * (_ * _) + (_ + _) = _; rw [hlast, hrem]; ring
  rw [hsplit_b', hsplit_b₀, hsplit_b, hz_inf]
  exact clearedRhs_step_alg b d π hπ_ne

/-- Cleared-pole multivariable $q$-series identity (`HasSum` form), proved by induction on `n`
using Fubini and `Papers.arxiv_2502_01875.hasSum_tail_k_two`. Allows `b i = ±1` and requires
nonvanishing of $(q b_i, q / b_i; q)_\infty$ only for `i < n` ($1 \le i \le k - 1$). -/
theorem hasSum_general_identity_cleared :
    ∀ {n : ℕ} {b : Fin (n + 1) → ℂ} {q : ℂ},
      ‖q‖ < 1 →
      (∀ i : Fin (n + 1), b i ≠ 0) →
      (∀ i : Fin n, qPochhammerInf (q * b i.castSucc) q ≠ 0 ∧
        qPochhammerInf (q / b i.castSucc) q ≠ 0) →
      (∀ i j : Fin (n + 1), i ≠ j → b i + (b i)⁻¹ ≠ b j + (b j)⁻¹) →
      HasSum (generalSumTerm b q)
        (∑ i : Fin (n + 1),
          coeffA b i * (∏ j ∈ Finset.univ.erase i, (1 - b j) * (1 - (b j)⁻¹)) *
            (if i = Fin.last n then 1
             else (qPochhammerInf (q * b (Fin.last n)) q *
                qPochhammerInf (q / b (Fin.last n)) q) /
              (qPochhammerInf (q * b i) q * qPochhammerInf (q / b i) q)))
  | 0, b, q, _, _, _, _ => by
    have hsum : HasSum (generalSumTerm b q) (∑ m : Fin 0 → ℕ, generalSumTerm b q m) :=
      hasSum_fintype _
    rw [Fintype.sum_unique] at hsum
    simpa [Fin.sum_univ_one] using hsum
  | n + 1, b, q, hq, hb0, hbq, hbd => by
    let y := b (Fin.last n).castSucc
    let z := b (Fin.last (n + 1))
    let b₀ : Fin (n + 1) → ℂ := fun j ↦ b j.castSucc
    let b' : Fin (n + 1) → ℂ := fun j ↦ if j = Fin.last n then z else b j.castSucc
    have hy1 : qPochhammerInf (q * y) q ≠ 0 := (hbq (Fin.last n)).1
    have hy2 : qPochhammerInf (q / y) q ≠ 0 := (hbq (Fin.last n)).2
    have hbq₀ : ∀ i : Fin n, qPochhammerInf (q * b₀ i.castSucc) q ≠ 0 ∧
        qPochhammerInf (q / b₀ i.castSucc) q ≠ 0 := fun i ↦ hbq i.castSucc
    have hbq' : ∀ i : Fin n, qPochhammerInf (q * b' i.castSucc) q ≠ 0 ∧
        qPochhammerInf (q / b' i.castSucc) q ≠ 0 := fun i ↦ by
      simp only [b', Fin.castSucc_ne_last i, ite_false]; exact hbq i.castSucc
    have hbd₀ : ∀ i j : Fin (n + 1), i ≠ j → b₀ i + (b₀ i)⁻¹ ≠ b₀ j + (b₀ j)⁻¹ :=
      fun i j hij ↦ hbd _ _ (fun h ↦ hij (Fin.castSucc_injective _ h))
    have hbd' : ∀ i j : Fin (n + 1), i ≠ j → b' i + (b' i)⁻¹ ≠ b' j + (b' j)⁻¹ := by
      intro i j hij
      have hi : b' i = b (if i = Fin.last n then Fin.last (n + 1) else i.castSucc) := by
        dsimp only [b']; split_ifs <;> rfl
      have hj : b' j = b (if j = Fin.last n then Fin.last (n + 1) else j.castSucc) := by
        dsimp only [b']; split_ifs <;> rfl
      rw [hi, hj]; exact hbd _ _ (fun h ↦ hij (dropPenult_injective n h))
    have ih₀ : HasSum (generalSumTerm b₀ q) (clearedRhs b₀ q) :=
      hasSum_general_identity_cleared hq (fun i ↦ hb0 _) hbq₀ hbd₀
    have ih' : HasSum (generalSumTerm b' q) (clearedRhs b' q) :=
      hasSum_general_identity_cleared hq
        (fun i ↦ by dsimp only [b']; split_ifs <;> exact hb0 _) hbq' hbd'
    have hs_prod : Summable (fun p : (Fin n → ℕ) × ℕ ↦ generalSumTerm b q (finSnocEquiv n p)) :=
      (finSnocEquiv n).summable_iff.mpr (summable_norm_generalSumTerm b hq hbq).of_norm
    let L : ℂ := qPochhammerInf z q * qPochhammerInf z⁻¹ q /
      (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)
    let H : (Fin n → ℕ) → ℂ := fun m₀ ↦
      qC z y * ((1 - y) * (1 - y⁻¹) * generalSumTerm b' q m₀ - L * generalSumTerm b₀ q m₀)
    have h_inner : ∀ m₀ : Fin n → ℕ,
        HasSum (fun mₙ : ℕ ↦ generalSumTerm b q (finSnocEquiv n (m₀, mₙ))) (H m₀) := by
      intro m₀
      have hmul := (hasSum_tail_k_two hq (hb0 _) (hb0 _) (hbd _ _ (Fin.castSucc_ne_last _))
        hy1 hy2 (∑ j : Fin n, m₀ j)).mul_left (generalSumTerm b₀ q m₀)
      have hH_eq : generalSumTerm b₀ q m₀ *
          (qC z y * ((if (∑ j : Fin n, m₀ j) = 0 then (1 - y) * (1 - y⁻¹)
            else qPochhammer z q (∑ j : Fin n, m₀ j) * qPochhammer z⁻¹ q (∑ j : Fin n, m₀ j) /
              (qPochhammer (q * y) q ((∑ j : Fin n, m₀ j) - 1) *
                qPochhammer (q / y) q ((∑ j : Fin n, m₀ j) - 1))) - L)) = H m₀ := by
        have hgt := generalSumTerm_mul_tail b hq hy1 hy2 m₀; dsimp only [H, L]
        linear_combination qC z y * hgt
      rw [hH_eq] at hmul; refine hmul.congr_fun fun mₙ ↦ ?_
      dsimp only [finSnocEquiv, Equiv.coe_fn_mk]; exact generalSumTerm_snoc b q m₀ mₙ
    have h_fib := hs_prod.hasSum.prod_fiberwise h_inner
    have h_H : HasSum H (clearedRhs b q) := by
      have hcomb := ((ih'.mul_left ((1 - y) * (1 - y⁻¹))).sub (ih₀.mul_left L)).mul_left (qC z y)
      rwa [clearedRhs_step b hq hbq] at hcomb
    have h_prod : HasSum (fun p : (Fin n → ℕ) × ℕ ↦ generalSumTerm b q (finSnocEquiv n p))
        (clearedRhs b q) := (h_fib.unique h_H) ▸ hs_prod.hasSum
    exact (finSnocEquiv n).hasSum_iff.mp h_prod

/-- Cleared-pole multivariable $q$-series identity (`tsum` form). -/
theorem tsum_general_identity_cleared {n : ℕ} {b : Fin (n + 1) → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (hb0 : ∀ i : Fin (n + 1), b i ≠ 0)
    (hbq : ∀ i : Fin n, qPochhammerInf (q * b i.castSucc) q ≠ 0 ∧
      qPochhammerInf (q / b i.castSucc) q ≠ 0)
    (hbd : ∀ i j : Fin (n + 1), i ≠ j → b i + (b i)⁻¹ ≠ b j + (b j)⁻¹) :
    (∑' m : Fin n → ℕ, generalSumTerm b q m) =
      ∑ i : Fin (n + 1),
        coeffA b i * (∏ j ∈ Finset.univ.erase i, (1 - b j) * (1 - (b j)⁻¹)) *
          (if i = Fin.last n then 1
           else (qPochhammerInf (q * b (Fin.last n)) q *
              qPochhammerInf (q / b (Fin.last n)) q) /
            (qPochhammerInf (q * b i) q * qPochhammerInf (q / b i) q)) :=
  (hasSum_general_identity_cleared hq hb0 hbq hbd).tsum_eq

/-- General multivariable $q$-series identity (`HasSum` form) for $k = n + 1 \ge 1$ parameters
from Andrews--El Bachraoui. The unused parameter $N \in \mathbb{N}_0$
present in the source statement is omitted. -/
theorem hasSum_general_identity {n : ℕ} {b : Fin (n + 1) → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (hb0 : ∀ i : Fin (n + 1), b i ≠ 0)
    (hb : ∀ i : Fin (n + 1), qPochhammerInf (b i) q ≠ 0 ∧ qPochhammerInf (b i)⁻¹ q ≠ 0)
    (hbd : ∀ i j : Fin (n + 1), i ≠ j → b i + (b i)⁻¹ ≠ b j + (b j)⁻¹) :
    HasSum (generalSumTerm b q)
      ((qPochhammerInf (q * b (Fin.last n)) q * qPochhammerInf (q / b (Fin.last n)) q) *
        (∏ i : Fin (n + 1), (1 - b i) * (1 - (b i)⁻¹)) *
        ∑ i : Fin (n + 1),
          coeffA b i / (qPochhammerInf (b i) q * qPochhammerInf (b i)⁻¹ q)) := by
  have hshift : ∀ i : Fin (n + 1),
      qPochhammerInf (b i) q * qPochhammerInf (b i)⁻¹ q =
        ((1 - b i) * (1 - (b i)⁻¹)) *
          (qPochhammerInf (q * b i) q * qPochhammerInf (q / b i) q) := fun i ↦ by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq (b i),
      TauCeti.qPochhammerInf_eq_mul_shift hq (b i)⁻¹, mul_comm (b i) q, mul_comm (b i)⁻¹ q,
      ← div_eq_mul_inv q (b i)]
    ring
  have hbq_all : ∀ i : Fin (n + 1),
      qPochhammerInf (q * b i) q ≠ 0 ∧ qPochhammerInf (q / b i) q ≠ 0 := fun i ↦ by
    have hne := mul_ne_zero (hb i).1 (hb i).2
    rw [hshift i] at hne
    have hr := right_ne_zero_of_mul hne
    exact ⟨left_ne_zero_of_mul hr, right_ne_zero_of_mul hr⟩
  have hd_ne : ∀ i : Fin (n + 1), (1 - b i) * (1 - (b i)⁻¹) ≠ 0 := fun i ↦ by
    have hne := mul_ne_zero (hb i).1 (hb i).2; rw [hshift i] at hne; exact left_ne_zero_of_mul hne
  have hcl := hasSum_general_identity_cleared hq hb0 (fun i ↦ hbq_all i.castSucc) hbd
  convert hcl using 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (1 - b j) * (1 - (b j)⁻¹)) (Finset.mem_univ i),
    hshift i]
  let d_i := (1 - b i) * (1 - (b i)⁻¹)
  let p_i := qPochhammerInf (q * b i) q * qPochhammerInf (q / b i) q
  let p_last := qPochhammerInf (q * b (Fin.last n)) q * qPochhammerInf (q / b (Fin.last n)) q
  let P_i := ∏ j ∈ Finset.univ.erase i, (1 - b j) * (1 - (b j)⁻¹)
  have hd1 : d_i ≠ 0 := hd_ne i
  have hp_i : p_i ≠ 0 := mul_ne_zero (hbq_all i).1 (hbq_all i).2
  by_cases hi : i = Fin.last n
  · subst hi; simp only [ite_true, mul_one]
    change p_i * (d_i * P_i) * (coeffA b (Fin.last n) / (d_i * p_i)) =
      coeffA b (Fin.last n) * P_i
    field_simp [hd1, hp_i]
  · simp only [hi, ite_false]
    change p_last * (d_i * P_i) * (coeffA b i / (d_i * p_i)) = coeffA b i * P_i * (p_last / p_i)
    field_simp [hd1, hp_i]

/-- General multivariable $q$-series identity (`tsum` form) from Andrews--El Bachraoui. -/
theorem tsum_general_identity {n : ℕ} {b : Fin (n + 1) → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (hb0 : ∀ i : Fin (n + 1), b i ≠ 0)
    (hb : ∀ i : Fin (n + 1), qPochhammerInf (b i) q ≠ 0 ∧ qPochhammerInf (b i)⁻¹ q ≠ 0)
    (hbd : ∀ i j : Fin (n + 1), i ≠ j → b i + (b i)⁻¹ ≠ b j + (b j)⁻¹) :
    (∑' m : Fin n → ℕ, generalSumTerm b q m) =
      (qPochhammerInf (q * b (Fin.last n)) q * qPochhammerInf (q / b (Fin.last n)) q) *
        (∏ i : Fin (n + 1), (1 - b i) * (1 - (b i)⁻¹)) *
        ∑ i : Fin (n + 1),
          coeffA b i / (qPochhammerInf (b i) q * qPochhammerInf (b i)⁻¹ q) :=
  (hasSum_general_identity hq hb0 hb hbd).tsum_eq

end GeneralTheorem

end Papers.arxiv_2502_01875
