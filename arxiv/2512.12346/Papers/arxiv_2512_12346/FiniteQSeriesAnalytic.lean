module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import Papers.arxiv_2512_12346.FiniteQSeries

/-!
# Infinite Complex q-Series Limit for Glaisher's Product

This module formalizes the $N \to \infty$ analytic limit on the complex open unit disk
$\lVert q \rVert < 1$ (Corollary 1.9, `Andrews-Kumar-Yee_generalization_v1.tex:164-168`, and the
analytic $m = 2$ Remark 2, `Andrews-Kumar-Yee_generalization_v1.tex:169-171`, specialization) from
George E. Andrews and Aritram Dhar, *On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`).

## Main declarations

* `summable_nat_glaisherMod`, `summable_glaisherMod`, `hasSum_nat_glaisherMod`,
  `hasSum_glaisherMod`: absolute convergence and `HasSum` evaluation of the Glaisher $q$-series on
  $\lVert q \rVert < 1$.
* `one_add_tsum_glaisherMod_eq_div`, `one_add_tsum_nat_glaisherMod_eq_div`: Corollary 1.9 on
  $\mathbb{C}$ for $m \ge 2$ and $\lVert q \rVert < 1$.
* `one_add_tsum_two_glaisherMod_eq_div`, `one_add_tsum_nat_two_glaisherMod_eq_div`:
  Andrews--Bachraoui $m = 2$ specialization (Remark 2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_12346

private def succSubtypeEquiv : ℕ ≃ {n : ℕ // 1 ≤ n} where
  toFun k := ⟨k + 1, by omega⟩
  invFun n := (n : ℕ) - 1
  left_inv k := by simp
  right_inv n := Subtype.ext (by
    have hn := n.2
    dsimp
    omega)

private theorem sum_Icc_one_eq_sum_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private theorem tendsto_finset_prod_aux {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
    simp only [Finset.prod_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- On the open unit disk $\lVert q \rVert < 1$ in $\mathbb{C}$ for $m \ge 2$, the $(k + 1)$-indexed
outer summands of the Glaisher $q$-series are absolutely summable over $k \in \mathbb{N}$. -/
theorem summable_nat_glaisherMod {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
      q ^ (m * (k + 1) - j) /
        ((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (k + 1)) *
          (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
            TauCeti.qPochhammer (q ^ r) (q ^ m) k)) := by
  have hqm : ‖q ^ m‖ < 1 := TauCeti.norm_pow_lt_one hq (by omega)
  refine summable_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  let L₁ : ℂ := ∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammerInf (q ^ r) (q ^ m)
  let L₂ : ℂ := ∏ r ∈ Finset.Icc (m - j + 1) (m - 1), TauCeti.qPochhammerInf (q ^ r) (q ^ m)
  have hL₁_ne : L₁ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqm (TauCeti.norm_pow_lt_one hq (by omega))
  have hL₂_ne : L₂ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqm (TauCeti.norm_pow_lt_one hq (by omega))
  have ht₁ : Filter.Tendsto
      (fun k : ℕ ↦ ∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (k + 1))
      Filter.atTop (nhds L₁) :=
    tendsto_finset_prod_aux _ fun r _ ↦
      (TauCeti.tendsto_qPochhammer hqm (q ^ r)).comp (Filter.tendsto_add_atTop_nat 1)
  have ht₂ : Filter.Tendsto
      (fun k : ℕ ↦ ∏ r ∈ Finset.Icc (m - j + 1) (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) k)
      Filter.atTop (nhds L₂) :=
    tendsto_finset_prod_aux _ fun r _ ↦ TauCeti.tendsto_qPochhammer hqm (q ^ r)
  have hinv_norm : Filter.Tendsto
      (fun k : ℕ ↦ ‖((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (k + 1)) *
        (∏ r ∈ Finset.Icc (m - j + 1) (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) k))⁻¹‖)
      Filter.atTop (nhds ‖(L₁ * L₂)⁻¹‖) :=
    ((ht₁.mul ht₂).inv₀ (mul_ne_zero hL₁_ne hL₂_ne)).norm
  have hbdd : ∀ᶠ k : ℕ in Filter.atTop,
      ‖((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (k + 1)) *
        (∏ r ∈ Finset.Icc (m - j + 1) (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) k))⁻¹‖ ≤
        ‖(L₁ * L₂)⁻¹‖ + 1 :=
    hinv_norm.eventually (ge_mem_nhds (lt_add_one _))
  have hgeom : Summable fun k : ℕ ↦ (‖(L₁ * L₂)⁻¹‖ + 1) * ‖q ^ (m - j)‖ * ‖q ^ m‖ ^ k := by
    simpa [mul_assoc] using
      (summable_geometric_of_lt_one (norm_nonneg (q ^ m)) hqm).mul_left
        ((‖(L₁ * L₂)⁻¹‖ + 1) * ‖q ^ (m - j)‖)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [hbdd] with k hk
  have hexp : m * (k + 1) - j = (m - j) + m * k := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [div_eq_mul_inv, norm_mul, hexp, pow_add, pow_mul, norm_mul, norm_pow (q ^ m) k]
  calc ‖q ^ (m - j)‖ * ‖q ^ m‖ ^ k *
        ‖((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (k + 1)) *
          (∏ r ∈ Finset.Icc (m - j + 1) (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) k))⁻¹‖
    _ ≤ ‖q ^ (m - j)‖ * ‖q ^ m‖ ^ k * (‖(L₁ * L₂)⁻¹‖ + 1) :=
      mul_le_mul_of_nonneg_left hk (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    _ = (‖(L₁ * L₂)⁻¹‖ + 1) * ‖q ^ (m - j)‖ * ‖q ^ m‖ ^ k := by ring

/-- On the open unit disk $\lVert q \rVert < 1$ in $\mathbb{C}$ for $m \ge 2$, the positive-integer
indexed outer summands of the Glaisher $q$-series are summable over `{n : ℕ // 1 ≤ n}`. -/
theorem summable_glaisherMod {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : {n : ℕ // 1 ≤ n} ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
      q ^ (m * (n : ℕ) - j) /
        ((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (n : ℕ)) *
          (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
            TauCeti.qPochhammer (q ^ r) (q ^ m) ((n : ℕ) - 1))) := by
  rw [← succSubtypeEquiv.summable_iff]
  exact summable_nat_glaisherMod hm hq

/-- Unconditional `HasSum` evaluation of the $(k + 1)$-indexed Glaisher $q$-series on $\mathbb{C}$
for $m \ge 2$ and $\lVert q \rVert < 1$. -/
theorem hasSum_nat_glaisherMod {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
        q ^ (m * (k + 1) - j) /
          ((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (k + 1)) *
            (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
              TauCeti.qPochhammer (q ^ r) (q ^ m) k)))
      (TauCeti.qPochhammerInf (q ^ m) (q ^ m) / TauCeti.qPochhammerInf q q - 1) := by
  let term : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
    q ^ (m * (k + 1) - j) /
      ((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (k + 1)) *
        (∏ r ∈ Finset.Icc (m - j + 1) (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) k))
  have hsum : Summable term := summable_nat_glaisherMod hm hq
  have htend_lhs : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, term k)
      Filter.atTop (nhds (∑' k : ℕ, term k)) :=
    hsum.hasSum.tendsto_sum_nat
  have hqm : ‖q ^ m‖ < 1 := TauCeti.norm_pow_lt_one hq (by omega)
  have htend_num : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (q ^ m) (q ^ m) N)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (q ^ m) (q ^ m))) :=
    TauCeti.tendsto_qPochhammer hqm (q ^ m)
  have htend_mul : Filter.Tendsto (fun N : ℕ ↦ m * N) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun N hN ↦ le_trans hN (Nat.le_mul_of_pos_left N (by omega))⟩
  have htend_den : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer q q (m * N))
      Filter.atTop (nhds (TauCeti.qPochhammerInf q q)) :=
    (TauCeti.tendsto_qPochhammer hq q).comp htend_mul
  have hden_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have htend_rhs : Filter.Tendsto
      (fun N : ℕ ↦ TauCeti.qPochhammer (q ^ m) (q ^ m) N / TauCeti.qPochhammer q q (m * N) - 1)
      Filter.atTop
      (nhds (TauCeti.qPochhammerInf (q ^ m) (q ^ m) / TauCeti.qPochhammerInf q q - 1)) :=
    (htend_num.div htend_den hden_ne).sub_const 1
  have hev : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, term k) =ᶠ[Filter.atTop]
      fun N : ℕ ↦ TauCeti.qPochhammer (q ^ m) (q ^ m) N / TauCeti.qPochhammer q q (m * N) - 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hfin := one_add_sum_glaisherMod_eq_div hm hN hq
    have hrange : ∑ k ∈ Finset.range N, term k =
        ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (m - 1),
          q ^ (m * n - j) /
            ((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) n) *
              (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
                TauCeti.qPochhammer (q ^ r) (q ^ m) (n - 1))) := by
      rw [sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [term]
    rw [hrange]
    linear_combination hfin
  have heq : ∑' k : ℕ, term k =
      TauCeti.qPochhammerInf (q ^ m) (q ^ m) / TauCeti.qPochhammerInf q q - 1 :=
    tendsto_nhds_unique (htend_lhs.congr' hev) htend_rhs
  exact heq ▸ hsum.hasSum

/-- Unconditional `HasSum` evaluation of the positive-integer indexed Glaisher $q$-series on
$\mathbb{C}$ for $m \ge 2$ and $\lVert q \rVert < 1$. -/
theorem hasSum_glaisherMod {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : {n : ℕ // 1 ≤ n} ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
        q ^ (m * (n : ℕ) - j) /
          ((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (n : ℕ)) *
            (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
              TauCeti.qPochhammer (q ^ r) (q ^ m) ((n : ℕ) - 1))))
      (TauCeti.qPochhammerInf (q ^ m) (q ^ m) / TauCeti.qPochhammerInf q q - 1) := by
  rw [← succSubtypeEquiv.hasSum_iff]
  exact hasSum_nat_glaisherMod hm hq

/-- On the open unit disk $\lVert q \rVert < 1$ in $\mathbb{C}$, for $m \ge 2$, one plus the
infinite Glaisher $q$-series over positive integers $n \ge 1$ equals
$(q^m; q^m)_\infty / (q; q)_\infty$. -/
theorem one_add_tsum_glaisherMod_eq_div {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    1 + (∑' n : {n : ℕ // 1 ≤ n}, ∑ j ∈ Finset.Icc 1 (m - 1),
        q ^ (m * (n : ℕ) - j) /
          ((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (n : ℕ)) *
            (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
              TauCeti.qPochhammer (q ^ r) (q ^ m) ((n : ℕ) - 1)))) =
      TauCeti.qPochhammerInf (q ^ m) (q ^ m) / TauCeti.qPochhammerInf q q := by
  rw [(hasSum_glaisherMod hm hq).tsum_eq]
  ring

/-- `ℕ`-indexed ($n = k + 1$) form of the infinite Glaisher $q$-series identity on the complex open
unit disk $\lVert q \rVert < 1$ for $m \ge 2$. -/
theorem one_add_tsum_nat_glaisherMod_eq_div {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    1 + (∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (m - 1),
        q ^ (m * (k + 1) - j) /
          ((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) (k + 1)) *
            (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
              TauCeti.qPochhammer (q ^ r) (q ^ m) k))) =
      TauCeti.qPochhammerInf (q ^ m) (q ^ m) / TauCeti.qPochhammerInf q q := by
  rw [(hasSum_nat_glaisherMod hm hq).tsum_eq]
  ring

/-- Andrews--Bachraoui $m = 2$ infinite $q$-series specialization on the open unit disk
$\lVert q \rVert < 1$ in $\mathbb{C}$:
$1 + \sum_{n \ge 1} q^{2n - 1} / (q; q^2)_n = (q^2; q^2)_\infty / (q; q)_\infty$. -/
theorem one_add_tsum_two_glaisherMod_eq_div {q : ℂ} (hq : ‖q‖ < 1) :
    1 + (∑' n : {n : ℕ // 1 ≤ n},
        q ^ (2 * (n : ℕ) - 1) / TauCeti.qPochhammer q (q ^ 2) (n : ℕ)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q := by
  simpa using one_add_tsum_glaisherMod_eq_div (m := 2) le_rfl hq

/-- `ℕ`-indexed ($n = k + 1$) Andrews--Bachraoui $m = 2$ infinite $q$-series specialization on the
open unit disk $\lVert q \rVert < 1$ in $\mathbb{C}$:
$1 + \sum_{k=0}^\infty q^{2k + 1} / (q; q^2)_{k + 1} = (q^2; q^2)_\infty / (q; q)_\infty$. -/
theorem one_add_tsum_nat_two_glaisherMod_eq_div {q : ℂ} (hq : ‖q‖ < 1) :
    1 + (∑' k : ℕ, q ^ (2 * k + 1) / TauCeti.qPochhammer q (q ^ 2) (k + 1)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q := by
  have h := one_add_tsum_nat_glaisherMod_eq_div (m := 2) le_rfl hq
  have hexp : ∀ k : ℕ, 2 * (k + 1) - 1 = 2 * k + 1 := fun k ↦ by omega
  simpa [hexp] using h

end Papers.arxiv_2512_12346
