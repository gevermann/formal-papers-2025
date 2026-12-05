module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06263.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Order.IntermediateValue


/-!
# Real Root Interlacing and Strict Monotonicity of Weighted Derivative Polynomials

Formalization under standard Lean axioms of real-root splitting, root interlacing, partial-fraction
zero characterization, Vieta root-sum identity, and strict componentwise monotonicity on the
ordered simplex $\Delta_n$ for the weighted derivative polynomial
$\sum_{j=1}^n w_j \prod_{\ell \ne j} (X - z_\ell)$ with positive weights $w_1, \dots, w_n > 0$.

## Main declarations

- `Papers.arxiv_2506_06263.splits_weightedRootDerivPoly` and
  `Papers.arxiv_2506_06263.card_roots_weightedRootDerivPoly`: complete splitting over $\mathbb{R}$
  and root count $n - 1$ for $n \ge 2$ and positive weights.
- `Papers.arxiv_2506_06263.weightedDerivSortedRoots`: the induced map $\Delta_n \to \Delta_{n-1}$
  sending $z$ to the nondecreasing tuple of roots of `weightedRootDerivPoly w z.1`.
- `Papers.arxiv_2506_06263.weightedDerivSortedRoots_mem_Icc` and
  `Papers.arxiv_2506_06263.weightedDerivSortedRoots_mem_Ioo_and_sum_eq_zero`: closed interlacing
  $\mu_s \in [z_s, z_{s+1}]$ and strict interlacing $\mu_s \in (z_s, z_{s+1})$ with
  $\sum_{j=1}^n \frac{w_j}{\mu_s - z_j} = 0$ whenever $z_s < z_{s+1}$.
- `Papers.arxiv_2506_06263.monotone_weightedDerivSortedRoots` and
  `Papers.arxiv_2506_06263.strictMono_weightedDerivSortedRoots`: monotonicity and strict
  monotonicity of `weightedDerivSortedRoots hn w hw` with respect to componentwise order on
  $\Delta_n$ and $\Delta_{n-1}$.
- `Papers.arxiv_2506_06263.weightedDerivSortedRoots_smul`,
  `Papers.arxiv_2506_06263.weightedDerivSortedRoots_sub_const`,
  `Papers.arxiv_2506_06263.derivative_splits_of_splits`, and
  `Papers.arxiv_2506_06263.card_roots_derivative_of_splits`: scaling, translation, and standard
  polynomial derivative specialization corollaries.
-/

public section

noncomputable section

open Polynomial Set

namespace Papers.arxiv_2506_06263

/-! ### Partial-fraction representation and strict antitonicity on root-free intervals -/

section PartialFraction

/-- Away from every `z j`, `weightedRootDerivPoly w z` evaluates to
`(∏ l, (x - z l)) * ∑ j, w j / (x - z j)`. -/
theorem weightedRootDerivPoly_eval_eq_prod_mul_sum {n : ℕ} (w z : Fin n → ℝ) {x : ℝ}
    (hx : ∀ j : Fin n, x ≠ z j) :
    (weightedRootDerivPoly w z).eval x =
      (∏ l : Fin n, (x - z l)) * ∑ j : Fin n, w j / (x - z j) := by
  rw [weightedRootDerivPoly_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : ∏ l : Fin n, (x - z l) = (x - z j) * ∏ l ∈ Finset.univ.erase j, (x - z l) :=
    (Finset.mul_prod_erase Finset.univ (fun l ↦ x - z l) (Finset.mem_univ j)).symm
  rw [hprod]
  have hne : x - z j ≠ 0 := sub_ne_zero.mpr (hx j)
  field_simp [hne]

/-- On any open interval `(a, b)` containing none of `z j`, the partial-fraction function
`x ↦ ∑ j, w j / (x - z j)` is strictly antitone whenever `0 < n` and `∀ j, 0 < w j`. -/
theorem strictAntiOn_weightedRootDerivSum {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ j : Fin n, 0 < w j) (z : Fin n → ℝ) {a b : ℝ}
    (hz : ∀ j : Fin n, z j ∉ Set.Ioo a b) :
    StrictAntiOn (fun x : ℝ ↦ ∑ j : Fin n, w j / (x - z j)) (Set.Ioo a b) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, hn⟩⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ ?_
  have hnot : ¬ (a < z j ∧ z j < b) := by simpa [Set.mem_Ioo] using hz j
  rcases le_or_gt (z j) a with hza | hza
  · have hpos₁ : 0 < x₁ - z j := sub_pos.mpr (lt_of_le_of_lt hza hx₁.1)
    have hsub : x₁ - z j < x₂ - z j := sub_lt_sub_right hlt (z j)
    exact div_lt_div_of_pos_left (hw j) hpos₁ hsub
  · have hzb : b ≤ z j := not_lt.mp fun hltb ↦ hnot ⟨hza, hltb⟩
    have hneg₁ : x₁ - z j < 0 := sub_neg.mpr (lt_of_lt_of_le hx₁.2 hzb)
    have hneg₂ : x₂ - z j < 0 := sub_neg.mpr (lt_of_lt_of_le hx₂.2 hzb)
    have hsub : x₁ - z j < x₂ - z j := sub_lt_sub_right hlt (z j)
    have hinv : (x₂ - z j)⁻¹ < (x₁ - z j)⁻¹ := (inv_lt_inv_of_neg hneg₂ hneg₁).mpr hsub
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left hinv (hw j)

end PartialFraction

/-! ### Strictly increasing root configuration via IVT -/

section StrictMonoRoots

/-- Evaluation of `weightedRootDerivPoly W y` at `y r` selects the `r`-th term. -/
private lemma weightedRootDerivPoly_eval_at_point {k : ℕ} (W y : Fin k → ℝ) (r : Fin k) :
    (weightedRootDerivPoly W y).eval (y r) =
      W r * ∏ q ∈ Finset.univ.erase r, (y r - y q) := by
  rw [weightedRootDerivPoly_eval]
  refine Finset.sum_eq_single r ?_ ?_
  · intro q _ hqr
    have hmem : r ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_univ r⟩
    rw [Finset.prod_eq_zero hmem (sub_self (y r)), mul_zero]
  · intro hr
    exact False.elim (hr (Finset.mem_univ r))

/-- For strictly increasing `y : Fin k → ℝ` and positive `W`, `weightedRootDerivPoly W y`
takes strictly opposite signs at `y ⟨r, _⟩` and `y ⟨r + 1, _⟩`. -/
private lemma strictMono_weightedRootDerivPoly_opp_sign {k : ℕ} {W : Fin k → ℝ}
    (hW : ∀ r : Fin k, 0 < W r) {y : Fin k → ℝ} (hy : StrictMono y)
    (r : Fin (k - 1)) :
    (weightedRootDerivPoly W y).eval (y ⟨r.val, by omega⟩) *
      (weightedRootDerivPoly W y).eval (y ⟨r.val + 1, by omega⟩) < 0 := by
  let r₀ : Fin k := ⟨r.val, by omega⟩
  let r₁ : Fin k := ⟨r.val + 1, by omega⟩
  rw [weightedRootDerivPoly_eval_at_point W y r₀, weightedRootDerivPoly_eval_at_point W y r₁]
  have hsign : ∀ t : Fin k, ∃ c : ℝ,
      0 < c ∧ ∏ q ∈ Finset.univ.erase t, (y t - y q) = (-1 : ℝ) ^ (k - 1 - t.val) * c := by
    intro t
    let Slt := (Finset.univ.erase t).filter (fun q : Fin k ↦ q < t)
    let Sgt := (Finset.univ.erase t).filter (fun q : Fin k ↦ ¬ q < t)
    have hsplit : ∏ q ∈ Finset.univ.erase t, (y t - y q) =
        (∏ q ∈ Slt, (y t - y q)) * (∏ q ∈ Sgt, (y t - y q)) :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase t) (fun q ↦ q < t) _).symm
    have hpos_lt : 0 < ∏ q ∈ Slt, (y t - y q) :=
      Finset.prod_pos fun q hq ↦ sub_pos.mpr (hy (Finset.mem_filter.mp hq).2)
    have hneg_gt : ∏ q ∈ Sgt, (y t - y q) =
        (-1 : ℝ) ^ Sgt.card * ∏ q ∈ Sgt, (y q - y t) := by
      calc ∏ q ∈ Sgt, (y t - y q)
          = ∏ q ∈ Sgt, ((-1 : ℝ) * (y q - y t)) :=
            Finset.prod_congr rfl fun q _ ↦ by ring
        _ = (-1 : ℝ) ^ Sgt.card * ∏ q ∈ Sgt, (y q - y t) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hpos_gt : 0 < ∏ q ∈ Sgt, (y q - y t) := by
      refine Finset.prod_pos fun q hq ↦ sub_pos.mpr (hy ?_)
      obtain ⟨hq_erase, hnot_lt⟩ := Finset.mem_filter.mp hq
      have hne : q ≠ t := (Finset.mem_erase.mp hq_erase).1
      exact lt_of_le_of_ne (not_lt.mp hnot_lt) hne.symm
    have hcard : Sgt.card = k - 1 - t.val := by
      have heq : Sgt = Finset.Ioi t := by
        ext q
        simp only [Sgt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_Ioi]
        exact ⟨fun ⟨hne, hnot⟩ ↦ lt_of_le_of_ne (not_lt.mp hnot) hne.symm,
          fun hlt ↦ ⟨hlt.ne', not_lt.mpr hlt.le⟩⟩
      rw [heq, Fin.card_Ioi]
    refine ⟨(∏ q ∈ Slt, (y t - y q)) * (∏ q ∈ Sgt, (y q - y t)), mul_pos hpos_lt hpos_gt, ?_⟩
    rw [hsplit, hneg_gt, hcard]
    ring
  obtain ⟨c₀, hc₀, hprod₀⟩ := hsign r₀
  obtain ⟨c₁, hc₁, hprod₁⟩ := hsign r₁
  rw [hprod₀, hprod₁]
  have hexp : k - 1 - r₀.val = (k - 1 - r₁.val) + 1 := by
    dsimp [r₀, r₁]
    omega
  rw [hexp, pow_succ]
  have hpos_rest : 0 < W r₀ * c₀ * (W r₁ * c₁) * ((-1 : ℝ) ^ (k - 1 - r₁.val)) ^ 2 := by
    have hsq : 0 < ((-1 : ℝ) ^ (k - 1 - r₁.val)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      exact zero_lt_one
    exact mul_pos (mul_pos (mul_pos (hW r₀) hc₀) (mul_pos (hW r₁) hc₁)) hsq
  have hid :
      W r₀ * ((-1 : ℝ) ^ (k - 1 - r₁.val) * -1 * c₀) *
        (W r₁ * ((-1 : ℝ) ^ (k - 1 - r₁.val) * c₁)) =
      -(W r₀ * c₀ * (W r₁ * c₁) * ((-1 : ℝ) ^ (k - 1 - r₁.val)) ^ 2) := by ring
  rw [hid]
  exact neg_lt_zero.mpr hpos_rest

/-- Existence of intermediate roots in each open interval `(y r, y (r + 1))` for strictly
increasing `y` and positive weights `W`. -/
private lemma exists_strictMono_weightedRootDerivPoly_roots {k : ℕ} {W : Fin k → ℝ}
    (hW : ∀ r : Fin k, 0 < W r) {y : Fin k → ℝ} (hy : StrictMono y) :
    ∃ ξ : Fin (k - 1) → ℝ, ∀ r : Fin (k - 1),
      ξ r ∈ Set.Ioo (y ⟨r.val, by omega⟩) (y ⟨r.val + 1, by omega⟩) ∧
        (weightedRootDerivPoly W y).eval (ξ r) = 0 := by
  have hex : ∀ r : Fin (k - 1),
      ∃ x ∈ Set.Ioo (y ⟨r.val, by omega⟩) (y ⟨r.val + 1, by omega⟩),
        (weightedRootDerivPoly W y).eval x = 0 := by
    intro r
    let a := y ⟨r.val, by omega⟩
    let b := y ⟨r.val + 1, by omega⟩
    have hab : a < b := hy (Fin.mk_lt_mk.mpr (by omega))
    have hopp : (weightedRootDerivPoly W y).eval a * (weightedRootDerivPoly W y).eval b < 0 :=
      strictMono_weightedRootDerivPoly_opp_sign hW hy r
    have hcont : ContinuousOn (fun x : ℝ ↦ (weightedRootDerivPoly W y).eval x) (Set.Icc a b) :=
      (weightedRootDerivPoly W y).continuous.continuousOn
    rcases lt_trichotomy ((weightedRootDerivPoly W y).eval a) 0 with ha | ha | ha
    · have hb : 0 < (weightedRootDerivPoly W y).eval b := by
        by_contra! hble
        linarith [mul_nonneg_of_nonpos_of_nonpos ha.le hble]
      exact intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩
    · exfalso
      rw [ha, zero_mul] at hopp
      exact lt_irrefl 0 hopp
    · have hb : (weightedRootDerivPoly W y).eval b < 0 := by
        by_contra! hbge
        linarith [mul_nonneg ha.le hbge]
      exact intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩
  exact ⟨fun r ↦ Classical.choose (hex r), fun r ↦ Classical.choose_spec (hex r)⟩

/-- Factored representation of `weightedRootDerivPoly W y` for strictly increasing `y : Fin k → ℝ`
and positive `W`. -/
private lemma weightedRootDerivPoly_strictMono_eq_prod {k : ℕ} {W : Fin k → ℝ}
    (hW : ∀ r : Fin k, 0 < W r) {y : Fin k → ℝ} (hy : StrictMono y)
    (ξ : Fin (k - 1) → ℝ)
    (hξ : ∀ r : Fin (k - 1),
      ξ r ∈ Set.Ioo (y ⟨r.val, by omega⟩) (y ⟨r.val + 1, by omega⟩) ∧
        (weightedRootDerivPoly W y).eval (ξ r) = 0) :
    weightedRootDerivPoly W y =
      C (∑ r : Fin k, W r) * ∏ r : Fin (k - 1), (X - C (ξ r)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [weightedRootDerivPoly_def]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hsum_pos : 0 < ∑ r : Fin k, W r :=
      Finset.sum_pos (fun r _ ↦ hW r) ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
    have hdeg_lc := natDegree_and_leadingCoeff_weightedRootDerivPoly hsum_pos.ne' y
    set R := weightedRootDerivPoly W y
    have hR_ne : R ≠ 0 := leadingCoeff_ne_zero.mp (hdeg_lc.2 ▸ hsum_pos.ne')
    have hinj : Function.Injective ξ := by
      intro r₁ r₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ξ r₁ < y ⟨r₁.val + 1, by omega⟩ := (hξ r₁).1.2
        have h2 : y ⟨r₁.val + 1, by omega⟩ ≤ y ⟨r₂.val, by omega⟩ :=
          hy.monotone (Fin.mk_le_mk.mpr (by omega))
        have h3 : y ⟨r₂.val, by omega⟩ < ξ r₂ := (hξ r₂).1.1
        linarith
      · have h1 : ξ r₂ < y ⟨r₂.val + 1, by omega⟩ := (hξ r₂).1.2
        have h2 : y ⟨r₂.val + 1, by omega⟩ ≤ y ⟨r₁.val, by omega⟩ :=
          hy.monotone (Fin.mk_le_mk.mpr (by omega))
        have h3 : y ⟨r₁.val, by omega⟩ < ξ r₁ := (hξ r₁).1.1
        linarith
    have hle : (Finset.univ.image ξ).val ≤ R.roots := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x ∈ Finset.univ.image ξ
      · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        have hcnt1 : (Finset.univ.image ξ).val.count (ξ r) = 1 :=
          (Multiset.nodup_iff_count_le_one.mp (Finset.nodup _) (ξ r)).antisymm
            (Multiset.count_pos.mpr hx)
        rw [hcnt1, Nat.succ_le_iff, count_roots, rootMultiplicity_pos hR_ne]
        exact (hξ r).2
      · rw [Multiset.count_eq_zero.mpr hx]
        exact Nat.zero_le _
    have hcard_le : R.roots.card ≤ k - 1 := hdeg_lc.1 ▸ card_roots' R
    have hcard_image : (Finset.univ.image ξ).val.card = k - 1 := by
      change (Finset.univ.image ξ).card = k - 1
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hroots_eq : R.roots = (Finset.univ.image ξ).val :=
      (Multiset.eq_of_le_of_card_le hle (hcard_image.symm ▸ hcard_le)).symm
    have hcard_roots : R.roots.card = k - 1 := by rw [hroots_eq, hcard_image]
    let M : ℝ[X] := C (R.leadingCoeff⁻¹) * R
    have hM_monic : M.Monic := by
      rw [show M = R * C (R.leadingCoeff⁻¹) by dsimp [M]; ring]
      exact monic_mul_leadingCoeff_inv hR_ne
    have hM_roots : M.roots = R.roots :=
      roots_C_mul R (inv_ne_zero (leadingCoeff_ne_zero.mpr hR_ne))
    have hM_deg : M.natDegree = M.roots.card := by
      rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hR_ne)), hdeg_lc.1, hM_roots,
        hcard_roots]
    have hM_prod : (M.roots.map fun x ↦ X - C x).prod = M :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hM_monic hM_deg.symm
    have hmap : (M.roots.map fun x ↦ X - C x).prod = ∏ r : Fin (k - 1), (X - C (ξ r)) := by
      rw [hM_roots, hroots_eq, Finset.prod_eq_multiset_prod, Finset.image_val_of_injOn hinj.injOn,
        Multiset.map_map]
      rfl
    calc R = C R.leadingCoeff * M := by
          simp [M, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hR_ne)]
      _ = C (∑ r : Fin k, W r) * ∏ r : Fin (k - 1), (X - C (ξ r)) := by
          rw [hdeg_lc.2, ← hM_prod, hmap]

end StrictMonoRoots

/-! ### Run-length block decomposition for general `z : OrderedTuple n` -/

section BlockDecomposition

/-- Number of distinct values in `z.1`. -/
private def numDistinct {n : ℕ} (z : OrderedTuple n) : ℕ :=
  (Finset.univ.image z.1).card

/-- Strictly increasing enumeration of the distinct values of `z.1`. -/
private def distinctVal {n : ℕ} (z : OrderedTuple n) : Fin (numDistinct z) ↪o ℝ :=
  (Finset.univ.image z.1).orderEmbOfFin rfl

/-- Fiber block `{j : Fin n | z.1 j = distinctVal z r}`. -/
private def valBlock {n : ℕ} (z : OrderedTuple n) (r : Fin (numDistinct z)) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ z.1 j = distinctVal z r)

/-- Cumulative index start of block `r`. -/
private def blockStart {n : ℕ} (z : OrderedTuple n) (r : Fin (numDistinct z)) : ℕ :=
  ∑ i : Fin r.val, (valBlock z ⟨i.val, Nat.lt_trans i.isLt r.isLt⟩).card

/-- Number of derivative roots placed in block `r`. -/
private def derivBlockLen {n : ℕ} (z : OrderedTuple n) (r : Fin (numDistinct z)) : ℕ :=
  if r.val + 1 < numDistinct z then (valBlock z r).card else (valBlock z r).card - 1

private lemma numDistinct_pos {n : ℕ} (hn : 2 ≤ n) (z : OrderedTuple n) :
    1 ≤ numDistinct z :=
  Finset.card_pos.mpr ⟨z.1 ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private lemma mem_valBlock_iff {n : ℕ} (z : OrderedTuple n) (r : Fin (numDistinct z))
    (j : Fin n) :
    j ∈ valBlock z r ↔ z.1 j = distinctVal z r := by
  simp [valBlock]

private lemma existsUnique_valBlock {n : ℕ} (z : OrderedTuple n) (j : Fin n) :
    ∃! r : Fin (numDistinct z), j ∈ valBlock z r := by
  have hmem : z.1 j ∈ ((Finset.univ.image z.1 : Finset ℝ) : Set ℝ) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [← Finset.range_orderEmbOfFin (Finset.univ.image z.1) rfl] at hmem
  rcases hmem with ⟨r, hr⟩
  have hr' : distinctVal z r = z.1 j := hr
  refine ⟨r, (mem_valBlock_iff z r j).mpr hr'.symm, fun q hq ↦ (distinctVal z).injective ?_⟩
  rw [← (mem_valBlock_iff z q j).mp hq, hr']

private lemma valBlock_nonempty {n : ℕ} (z : OrderedTuple n) (r : Fin (numDistinct z)) :
    (valBlock z r).Nonempty := by
  have hmem : distinctVal z r ∈ Finset.univ.image z.1 :=
    Finset.orderEmbOfFin_mem (Finset.univ.image z.1) rfl r
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  exact ⟨j, (mem_valBlock_iff z r j).mpr hj⟩

private lemma one_le_card_valBlock {n : ℕ} (z : OrderedTuple n) (r : Fin (numDistinct z)) :
    1 ≤ (valBlock z r).card :=
  Finset.card_pos.mpr (valBlock_nonempty z r)

private lemma valBlock_disjoint {n : ℕ} (z : OrderedTuple n) {r₁ r₂ : Fin (numDistinct z)}
    (hne : r₁ ≠ r₂) :
    Disjoint (valBlock z r₁) (valBlock z r₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  exact hne ((distinctVal z).injective
    (((mem_valBlock_iff z r₁ j).mp hj₁).symm.trans ((mem_valBlock_iff z r₂ j).mp hj₂)))

private lemma biUnion_valBlock {n : ℕ} (z : OrderedTuple n) :
    (Finset.univ : Finset (Fin (numDistinct z))).biUnion (valBlock z) = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  obtain ⟨r, hr, _⟩ := existsUnique_valBlock z j
  exact ⟨r, hr⟩

private lemma sum_card_valBlock {n : ℕ} (z : OrderedTuple n) :
    ∑ r : Fin (numDistinct z), (valBlock z r).card = n := by
  have hcard := congrArg Finset.card (biUnion_valBlock z)
  rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ valBlock_disjoint z hne), Finset.card_univ,
    Fintype.card_fin] at hcard
  exact hcard

private lemma blockStart_succ {n : ℕ} (z : OrderedTuple n) (r : Fin (numDistinct z))
    (hr : r.val + 1 < numDistinct z) :
    blockStart z ⟨r.val + 1, hr⟩ = blockStart z r + (valBlock z r).card := by
  dsimp [blockStart]
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma blockStart_last {n : ℕ} (hn : 2 ≤ n) (z : OrderedTuple n) :
    blockStart z ⟨numDistinct z - 1, by have := numDistinct_pos hn z; omega⟩ +
      (valBlock z ⟨numDistinct z - 1, by have := numDistinct_pos hn z; omega⟩).card = n := by
  have hk1 := numDistinct_pos hn z
  calc blockStart z ⟨numDistinct z - 1, by omega⟩ +
        (valBlock z ⟨numDistinct z - 1, by omega⟩).card
      = ∑ i : Fin ((numDistinct z - 1) + 1),
          (valBlock z ⟨i.val, by omega⟩).card := by
        rw [Fin.sum_univ_castSucc]
        rfl
    _ = ∑ r : Fin (numDistinct z), (valBlock z r).card := by
        refine Finset.sum_bij (fun (i : Fin ((numDistinct z - 1) + 1)) _ ↦
            (⟨i.val, by omega⟩ : Fin (numDistinct z)))
          (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
          (fun r _ ↦ ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
    _ = n := sum_card_valBlock z

private lemma monotone_blockStart {n : ℕ} (z : OrderedTuple n) :
    Monotone (blockStart z) := by
  intro r₁ r₂ hle
  have haux : ∀ d : ℕ, (hd : r₁.val + d < numDistinct z) →
      blockStart z r₁ ≤ blockStart z ⟨r₁.val + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have hd' : r₁.val + d < numDistinct z := by omega
      calc blockStart z r₁ ≤ blockStart z ⟨r₁.val + d, hd'⟩ := ih hd'
        _ ≤ blockStart z ⟨r₁.val + d, hd'⟩ + (valBlock z ⟨r₁.val + d, hd'⟩).card :=
          Nat.le_add_right _ _
        _ = blockStart z ⟨r₁.val + d + 1, hd⟩ :=
          (blockStart_succ z ⟨r₁.val + d, hd'⟩ hd).symm
  have hr₂_lt := r₂.isLt
  have hle_val : r₁.val ≤ r₂.val := hle
  have hstep := haux (r₂.val - r₁.val) (by omega)
  have heq : (⟨r₁.val + (r₂.val - r₁.val), by omega⟩ : Fin (numDistinct z)) = r₂ := by
    ext
    dsimp
    omega
  rwa [heq] at hstep

private lemma mem_valBlock_bounds {n : ℕ} (z : OrderedTuple n) (r : Fin (numDistinct z))
    (j : Fin n) (hj : j ∈ valBlock z r) :
    blockStart z r ≤ j.val ∧ j.val < blockStart z r + (valBlock z r).card := by
  have hj_lt := j.isLt
  have hr_lt := r.isLt
  have hlt_order : ∀ (q₁ q₂ : Fin (numDistinct z)) (j₁ j₂ : Fin n),
      q₁ < q₂ → j₁ ∈ valBlock z q₁ → j₂ ∈ valBlock z q₂ → j₁ < j₂ := by
    intro q₁ q₂ j₁ j₂ hq hj₁ hj₂
    by_contra! hle
    have h1 : z.1 j₂ ≤ z.1 j₁ := z.2 hle
    rw [(mem_valBlock_iff z q₁ j₁).mp hj₁, (mem_valBlock_iff z q₂ j₂).mp hj₂] at h1
    exact not_lt_of_ge h1 ((distinctVal z).strictMono hq)
  have hsub_lt : ((Finset.univ : Finset (Fin (numDistinct z))).filter (· < r)).biUnion
      (valBlock z) ⊆ Finset.Iio j := by
    intro j' hj'
    rcases Finset.mem_biUnion.mp hj' with ⟨q, hq, hjq⟩
    exact Finset.mem_Iio.mpr (hlt_order q r j' j (Finset.mem_filter.mp hq).2 hjq hj)
  have hcard_lt : (((Finset.univ : Finset (Fin (numDistinct z))).filter (· < r)).biUnion
      (valBlock z)).card = blockStart z r := by
    rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ valBlock_disjoint z hne)]
    dsimp [blockStart]
    refine Finset.sum_bij (fun (q : Fin (numDistinct z)) hq ↦
        (⟨q.val, (Finset.mem_filter.mp hq).2⟩ : Fin r.val))
      (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun b _ ↦ ⟨⟨b.val, Nat.lt_trans b.isLt r.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hlo : blockStart z r ≤ j.val := by
    have := Finset.card_le_card hsub_lt
    rw [hcard_lt, Fin.card_Iio] at this
    exact this
  have hsub_gt : ((Finset.univ : Finset (Fin (numDistinct z))).filter (r < ·)).biUnion
      (valBlock z) ⊆ Finset.Ioi j := by
    intro j' hj'
    rcases Finset.mem_biUnion.mp hj' with ⟨q, hq, hjq⟩
    exact Finset.mem_Ioi.mpr (hlt_order r q j j' (Finset.mem_filter.mp hq).2 hj hjq)
  have hcard_gt : (((Finset.univ : Finset (Fin (numDistinct z))).filter (r < ·)).biUnion
      (valBlock z)).card = n - (blockStart z r + (valBlock z r).card) := by
    rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ valBlock_disjoint z hne)]
    have hpart := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin (numDistinct z))) (fun q ↦ q ≤ r)
      (fun q ↦ (valBlock z q).card)
    have hle_eq : ∑ q ∈ Finset.univ.filter (· ≤ r), (valBlock z q).card =
        blockStart z r + (valBlock z r).card := by
      have hsplit : Finset.univ.filter (· ≤ r) =
          insert r (Finset.univ.filter (· < r)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      rw [hsplit, Finset.sum_insert (by simp), add_comm]
      congr 1
      dsimp [blockStart]
      refine Finset.sum_bij (fun (q : Fin (numDistinct z)) hq ↦
          (⟨q.val, (Finset.mem_filter.mp hq).2⟩ : Fin r.val))
        (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun b _ ↦ ⟨⟨b.val, Nat.lt_trans b.isLt r.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hnot_le : Finset.univ.filter (fun q : Fin (numDistinct z) ↦ ¬ q ≤ r) =
        Finset.univ.filter (r < ·) := by
      ext q
      simp [not_le]
    rw [hle_eq, hnot_le, sum_card_valBlock z] at hpart
    omega
  have hhi : j.val < blockStart z r + (valBlock z r).card := by
    have hcard_le := Finset.card_le_card hsub_gt
    rw [hcard_gt, Fin.card_Ioi] at hcard_le
    omega
  exact ⟨hlo, hhi⟩

private lemma mem_valBlock_iff_bounds {n : ℕ} (z : OrderedTuple n) (r : Fin (numDistinct z))
    (j : Fin n) :
    j ∈ valBlock z r ↔ blockStart z r ≤ j.val ∧ j.val < blockStart z r + (valBlock z r).card := by
  constructor
  · exact mem_valBlock_bounds z r j
  · rintro ⟨hlo, hhi⟩
    have hr_lt := r.isLt
    obtain ⟨r₀, hr₀, _⟩ := existsUnique_valBlock z j
    have hr₀_lt := r₀.isLt
    suffices r₀ = r by rwa [← this]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgt_val : r₀.val < r.val := hlt
      have hpos_r := one_le_card_valBlock z r
      have hpos_r₀ := one_le_card_valBlock z r₀
      have hr₀_bounds := mem_valBlock_bounds z r₀ j hr₀
      have hle1 : blockStart z r₀ + (valBlock z r₀).card ≤ blockStart z r := by
        rw [← blockStart_succ z r₀ (by omega)]
        exact monotone_blockStart z (Fin.mk_le_mk.mpr (by omega))
      omega
    · have hgt_val : r.val < r₀.val := hgt
      have hpos_r := one_le_card_valBlock z r
      have hpos_r₀ := one_le_card_valBlock z r₀
      have hr₀_bounds := mem_valBlock_bounds z r₀ j hr₀
      have hle1 : blockStart z r + (valBlock z r).card ≤ blockStart z r₀ := by
        rw [← blockStart_succ z r (by omega)]
        exact monotone_blockStart z (Fin.mk_le_mk.mpr (by omega))
      omega

private lemma existsUnique_derivBlock {n : ℕ} (hn : 2 ≤ n) (z : OrderedTuple n)
    (s : Fin (n - 1)) :
    ∃! r : Fin (numDistinct z),
      blockStart z r ≤ s.val ∧ s.val < blockStart z r + derivBlockLen z r := by
  have hk1 := numDistinct_pos hn z
  have hs_lt : s.val < n - 1 := s.isLt
  have hex : ∃ r : Fin (numDistinct z),
      blockStart z r ≤ s.val ∧ s.val < blockStart z r + derivBlockLen z r := by
    let F := Finset.univ.filter (fun q : Fin (numDistinct z) ↦ blockStart z q ≤ s.val)
    have hF : F.Nonempty :=
      ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [blockStart]⟩⟩
    obtain ⟨r, hr_def⟩ : ∃ r : Fin (numDistinct z), r = F.max' hF := ⟨_, rfl⟩
    have hr_lt : r.val < numDistinct z := r.isLt
    have hr_mem : r ∈ F := hr_def ▸ F.max'_mem hF
    have hr_le : blockStart z r ≤ s.val := (Finset.mem_filter.mp hr_mem).2
    refine ⟨r, hr_le, ?_⟩
    by_cases hlast : r.val + 1 < numDistinct z
    · have hlen : derivBlockLen z r = (valBlock z r).card :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hlast)
      rw [hlen]
      by_contra! hge
      have hle' : blockStart z ⟨r.val + 1, hlast⟩ ≤ s.val := by
        rw [blockStart_succ z r hlast]
        exact hge
      have hmem' : (⟨r.val + 1, hlast⟩ : Fin (numDistinct z)) ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩
      have hmax := F.le_max' _ hmem'
      rw [← hr_def] at hmax
      exact Nat.not_succ_le_self r.val (Fin.mk_le_mk.mp hmax)
    · have hlen : derivBlockLen z r = (valBlock z r).card - 1 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hlast h)
      have hr_val_eq : r.val = numDistinct z - 1 := by omega
      have hr_eq : r = ⟨numDistinct z - 1, by omega⟩ := Fin.ext hr_val_eq
      have hlast_eq := blockStart_last hn z
      have hpos_last := one_le_card_valBlock z ⟨numDistinct z - 1, by omega⟩
      have hbs_eq : blockStart z r = blockStart z ⟨numDistinct z - 1, by omega⟩ :=
        congrArg (blockStart z) hr_eq
      have hvb_eq : (valBlock z r).card = (valBlock z ⟨numDistinct z - 1, by omega⟩).card :=
        congrArg (fun q ↦ (valBlock z q).card) hr_eq
      rw [hlen]
      rw [hbs_eq] at hr_le ⊢
      rw [hvb_eq]
      omega
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  have hr_lt := r.isLt
  have hr'_lt := r'.isLt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_val : r'.val < r.val := hlt
    have h1 : r'.val + 1 < numDistinct z := by omega
    have hlen : derivBlockLen z r' = (valBlock z r').card :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)
    have hle' : blockStart z r' + derivBlockLen z r' ≤ blockStart z r := by
      rw [hlen, ← blockStart_succ z r' h1]
      exact monotone_blockStart z (Fin.mk_le_mk.mpr (by omega))
    omega
  · have hgt_val : r.val < r'.val := hgt
    have h1 : r.val + 1 < numDistinct z := by omega
    have hlen : derivBlockLen z r = (valBlock z r).card :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)
    have hle' : blockStart z r + derivBlockLen z r ≤ blockStart z r' := by
      rw [hlen, ← blockStart_succ z r h1]
      exact monotone_blockStart z (Fin.mk_le_mk.mpr (by omega))
    omega

/-- Unique block index containing the `s`-th derivative root. -/
private def derivBlock {n : ℕ} (hn : 2 ≤ n) (z : OrderedTuple n) (s : Fin (n - 1)) :
    Fin (numDistinct z) :=
  Classical.choose (existsUnique_derivBlock hn z s)

private lemma derivBlock_spec {n : ℕ} (hn : 2 ≤ n) (z : OrderedTuple n) (s : Fin (n - 1)) :
    blockStart z (derivBlock hn z s) ≤ s.val ∧
      s.val < blockStart z (derivBlock hn z s) + derivBlockLen z (derivBlock hn z s) :=
  (Classical.choose_spec (existsUnique_derivBlock hn z s)).1

private lemma eq_derivBlock {n : ℕ} (hn : 2 ≤ n) (z : OrderedTuple n) (s : Fin (n - 1))
    (r : Fin (numDistinct z)) (hlo : blockStart z r ≤ s.val)
    (hhi : s.val < blockStart z r + derivBlockLen z r) :
    derivBlock hn z s = r :=
  ((Classical.choose_spec (existsUnique_derivBlock hn z s)).2 r ⟨hlo, hhi⟩).symm

private lemma derivBlock_succ_lt {n : ℕ} (hn : 2 ≤ n) (z : OrderedTuple n) (s : Fin (n - 1))
    (hnlt : ¬ (s.val - blockStart z (derivBlock hn z s) <
      (valBlock z (derivBlock hn z s)).card - 1)) :
    (derivBlock hn z s).val + 1 < numDistinct z := by
  have hs_lt : s.val < n - 1 := s.isLt
  have hr_lt : (derivBlock hn z s).val < numDistinct z := (derivBlock hn z s).isLt
  have hb₁ := (derivBlock_spec hn z s).1
  have hb₂ := (derivBlock_spec hn z s).2
  by_contra hnot
  have hlen : derivBlockLen z (derivBlock hn z s) = (valBlock z (derivBlock hn z s)).card - 1 :=
    ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
  omega

/-- Complete explicit root characterization for `weightedRootDerivPoly w z.1`. -/
private lemma exists_weightedRootDerivPoly_rootTuple {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) :
    ∃ μ : OrderedTuple (n - 1),
      weightedRootDerivPoly w z.1 =
        C (∑ j : Fin n, w j) * ∏ s : Fin (n - 1), (X - C (μ.1 s)) ∧
      (∀ s : Fin (n - 1),
        μ.1 s ∈ Set.Icc (z.1 ⟨s.val, by omega⟩) (z.1 ⟨s.val + 1, by omega⟩)) ∧
      (∀ s : Fin (n - 1),
        z.1 ⟨s.val, by omega⟩ < z.1 ⟨s.val + 1, by omega⟩ →
          μ.1 s ∈ Set.Ioo (z.1 ⟨s.val, by omega⟩) (z.1 ⟨s.val + 1, by omega⟩) ∧
            ∑ j : Fin n, w j / (μ.1 s - z.1 j) = 0) := by
  classical
  let k := numDistinct z
  let y := distinctVal z
  let W : Fin k → ℝ := fun r ↦ ∑ j ∈ valBlock z r, w j
  have hW_pos : ∀ r : Fin k, 0 < W r :=
    fun r ↦ Finset.sum_pos (fun j _ ↦ hw j) (valBlock_nonempty z r)
  have hsum_W : ∑ r : Fin k, W r = ∑ j : Fin n, w j := by
    conv_rhs => rw [← biUnion_valBlock z,
      Finset.sum_biUnion (fun _ _ _ _ hne ↦ valBlock_disjoint z hne)]
  let D : ℝ[X] := ∏ q : Fin k, (X - C (y q)) ^ ((valBlock z q).card - 1)
  have hP_factor : weightedRootDerivPoly w z.1 = D * weightedRootDerivPoly W y := by
    rw [weightedRootDerivPoly_def, weightedRootDerivPoly_def, Finset.mul_sum]
    have hsum_part :
        ∑ j : Fin n, C (w j) * ∏ l ∈ Finset.univ.erase j, (X - C (z.1 l)) =
          ∑ r : Fin k, ∑ j ∈ valBlock z r,
            C (w j) * ∏ l ∈ Finset.univ.erase j, (X - C (z.1 l)) := by
      rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ valBlock_disjoint z hne)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      exact (biUnion_valBlock z).symm
    rw [hsum_part]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hterm : ∀ j ∈ valBlock z r,
        C (w j) * ∏ l ∈ Finset.univ.erase j, (X - C (z.1 l)) =
          C (w j) * (D * ∏ q ∈ Finset.univ.erase r, (X - C (y q))) := by
      intro j hj
      congr 1
      have herase_part : Finset.univ.erase j =
          ((valBlock z r).erase j) ∪ ((Finset.univ.erase r).biUnion (valBlock z)) := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_biUnion]
        constructor
        · intro hlj
          obtain ⟨q, hq, _⟩ := existsUnique_valBlock z l
          rcases eq_or_ne q r with rfl | hqr
          · exact Or.inl ⟨hlj, hq⟩
          · exact Or.inr ⟨q, hqr, hq⟩
        · rintro (⟨hlj, _⟩ | ⟨q, hqr, hql⟩)
          · exact hlj
          · rintro rfl
            exact hqr ((distinctVal z).injective
              (((mem_valBlock_iff z q l).mp hql).symm.trans ((mem_valBlock_iff z r l).mp hj)))
      have hdisj_erase : Disjoint ((valBlock z r).erase j)
          ((Finset.univ.erase r).biUnion (valBlock z)) := by
        rw [Finset.disjoint_left]
        intro l hl₁ hl₂
        rcases Finset.mem_biUnion.mp hl₂ with ⟨q, hqr, hql⟩
        exact (Finset.mem_erase.mp hqr).1 ((distinctVal z).injective
          (((mem_valBlock_iff z q l).mp hql).symm.trans
            ((mem_valBlock_iff z r l).mp (Finset.mem_erase.mp hl₁).2)))
      rw [herase_part, Finset.prod_union hdisj_erase,
        Finset.prod_biUnion (fun _ _ _ _ hne ↦ valBlock_disjoint z hne)]
      have hp₁ : ∏ l ∈ (valBlock z r).erase j, (X - C (z.1 l)) =
          (X - C (y r)) ^ ((valBlock z r).card - 1) := by
        calc ∏ l ∈ (valBlock z r).erase j, (X - C (z.1 l))
            = ∏ _l ∈ (valBlock z r).erase j, (X - C (y r)) :=
              Finset.prod_congr rfl fun l hl ↦ by
                rw [(mem_valBlock_iff z r l).mp (Finset.mem_erase.mp hl).2]
          _ = (X - C (y r)) ^ ((valBlock z r).erase j).card := Finset.prod_const _
          _ = (X - C (y r)) ^ ((valBlock z r).card - 1) := by rw [Finset.card_erase_of_mem hj]
      have hp₂ : ∀ q ∈ Finset.univ.erase r,
          ∏ l ∈ valBlock z q, (X - C (z.1 l)) = (X - C (y q)) ^ (valBlock z q).card := by
        intro q _
        calc ∏ l ∈ valBlock z q, (X - C (z.1 l))
            = ∏ _l ∈ valBlock z q, (X - C (y q)) :=
              Finset.prod_congr rfl fun l hl ↦ by rw [(mem_valBlock_iff z q l).mp hl]
          _ = (X - C (y q)) ^ (valBlock z q).card := Finset.prod_const _
      rw [hp₁, Finset.prod_congr rfl hp₂]
      have hD_split : D = (X - C (y r)) ^ ((valBlock z r).card - 1) *
          ∏ q ∈ Finset.univ.erase r, (X - C (y q)) ^ ((valBlock z q).card - 1) :=
        (Finset.mul_prod_erase Finset.univ
          (fun q ↦ (X - C (y q)) ^ ((valBlock z q).card - 1)) (Finset.mem_univ r)).symm
      calc (X - C (y r)) ^ ((valBlock z r).card - 1) *
              ∏ q ∈ Finset.univ.erase r, (X - C (y q)) ^ (valBlock z q).card
          = (X - C (y r)) ^ ((valBlock z r).card - 1) *
              ∏ q ∈ Finset.univ.erase r,
                ((X - C (y q)) ^ ((valBlock z q).card - 1) * (X - C (y q))) := by
            congr 1
            refine Finset.prod_congr rfl fun q _ ↦ ?_
            have hmq : (valBlock z q).card = ((valBlock z q).card - 1) + 1 :=
              (Nat.sub_add_cancel (one_le_card_valBlock z q)).symm
            conv_lhs => rw [hmq, pow_succ]
        _ = D * ∏ q ∈ Finset.univ.erase r, (X - C (y q)) := by
            rw [Finset.prod_mul_distrib, ← mul_assoc, ← hD_split]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum]
    dsimp [W]
    ring
  obtain ⟨ξ, hξ⟩ := exists_strictMono_weightedRootDerivPoly_roots hW_pos y.strictMono
  have hR_factor := weightedRootDerivPoly_strictMono_eq_prod hW_pos y.strictMono ξ hξ
  let μfun : Fin (n - 1) → ℝ := fun s ↦
    if h : s.val - blockStart z (derivBlock hn z s) < (valBlock z (derivBlock hn z s)).card - 1
    then y (derivBlock hn z s)
    else ξ ⟨(derivBlock hn z s).val,
      show (derivBlock hn z s).val < k - 1 by
        have := derivBlock_succ_lt hn z s h
        dsimp [k]
        omega⟩
  have hμ_eq_y : ∀ s : Fin (n - 1),
      s.val - blockStart z (derivBlock hn z s) < (valBlock z (derivBlock hn z s)).card - 1 →
        μfun s = y (derivBlock hn z s) := by
    intro s hlt
    dsimp [μfun]
    exact dite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)
  have hμ_eq_ξ : ∀ (s : Fin (n - 1))
      (hnlt : ¬ (s.val - blockStart z (derivBlock hn z s) <
        (valBlock z (derivBlock hn z s)).card - 1))
      (hlt : (derivBlock hn z s).val + 1 < k),
      μfun s = ξ ⟨(derivBlock hn z s).val, by omega⟩ := by
    intro s _ _
    dsimp [μfun]
    split_ifs
    rfl
  have hμ_mono : Monotone μfun := by
    intro s₁ s₂ hs
    have hs₁_lt : s₁.val < n - 1 := s₁.isLt
    have hs₂_lt : s₂.val < n - 1 := s₂.isLt
    obtain ⟨b₁, hb₁_def⟩ : ∃ b₁, b₁ = derivBlock hn z s₁ := ⟨_, rfl⟩
    obtain ⟨b₂, hb₂_def⟩ : ∃ b₂, b₂ = derivBlock hn z s₂ := ⟨_, rfl⟩
    have hb₁_lt : b₁.val < numDistinct z := b₁.isLt
    have hb₂_lt : b₂.val < numDistinct z := b₂.isLt
    have hb₁_spec : blockStart z b₁ ≤ s₁.val ∧ s₁.val < blockStart z b₁ + derivBlockLen z b₁ :=
      hb₁_def ▸ derivBlock_spec hn z s₁
    have hb₂_spec : blockStart z b₂ ≤ s₂.val ∧ s₂.val < blockStart z b₂ + derivBlockLen z b₂ :=
      hb₂_def ▸ derivBlock_spec hn z s₂
    have hblk_le : b₁ ≤ b₂ := by
      by_contra! hgt
      have hgt_val : b₂.val < b₁.val := hgt
      have h1 : b₂.val + 1 < numDistinct z := by omega
      have hlen : derivBlockLen z b₂ = (valBlock z b₂).card :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)
      have hle' : blockStart z b₂ + derivBlockLen z b₂ ≤ blockStart z b₁ := by
        rw [hlen, ← blockStart_succ z b₂ h1]
        exact monotone_blockStart z (Fin.mk_le_mk.mpr (by omega))
      have hsval : s₁.val ≤ s₂.val := hs
      omega
    rcases eq_or_lt_of_le hblk_le with heq | hlt
    · by_cases h₁ : s₁.val - blockStart z b₁ < (valBlock z b₁).card - 1
      · have h₁' : s₁.val - blockStart z (derivBlock hn z s₁) <
            (valBlock z (derivBlock hn z s₁)).card - 1 := hb₁_def ▸ h₁
        rw [hμ_eq_y s₁ h₁', ← hb₁_def]
        by_cases h₂ : s₂.val - blockStart z b₂ < (valBlock z b₂).card - 1
        · have h₂' : s₂.val - blockStart z (derivBlock hn z s₂) <
              (valBlock z (derivBlock hn z s₂)).card - 1 := hb₂_def ▸ h₂
          rw [hμ_eq_y s₂ h₂', ← hb₂_def, heq]
        · have h₂' : ¬ (s₂.val - blockStart z (derivBlock hn z s₂) <
              (valBlock z (derivBlock hn z s₂)).card - 1) := hb₂_def ▸ h₂
          have hlast₂ : (derivBlock hn z s₂).val + 1 < k := derivBlock_succ_lt hn z s₂ h₂'
          have hval₂ : (derivBlock hn z s₂).val = b₂.val := congrArg Fin.val hb₂_def.symm
          have hfin₂ : (⟨(derivBlock hn z s₂).val, by omega⟩ : Fin (k - 1)) =
              ⟨b₂.val, by dsimp [k] at hlast₂; omega⟩ := Fin.ext hval₂
          rw [hμ_eq_ξ s₂ h₂' hlast₂, hfin₂, congrArg y heq]
          exact (hξ ⟨b₂.val, by dsimp [k] at hlast₂; omega⟩).1.1.le
      · have h₁' : ¬ (s₁.val - blockStart z (derivBlock hn z s₁) <
            (valBlock z (derivBlock hn z s₁)).card - 1) := hb₁_def ▸ h₁
        have hlast₁ : (derivBlock hn z s₁).val + 1 < k := derivBlock_succ_lt hn z s₁ h₁'
        have h₂ : ¬ (s₂.val - blockStart z b₂ < (valBlock z b₂).card - 1) := by
          have hsval : s₁.val ≤ s₂.val := hs
          have hcard_eq : (valBlock z b₁).card = (valBlock z b₂).card :=
            congrArg (fun q ↦ (valBlock z q).card) heq
          have hsub_le : s₁.val - blockStart z b₁ ≤ s₂.val - blockStart z b₂ := by
            rw [← heq]
            exact Nat.sub_le_sub_right hsval _
          omega
        have h₂' : ¬ (s₂.val - blockStart z (derivBlock hn z s₂) <
            (valBlock z (derivBlock hn z s₂)).card - 1) := hb₂_def ▸ h₂
        have hlast₂ : (derivBlock hn z s₂).val + 1 < k := derivBlock_succ_lt hn z s₂ h₂'
        rw [hμ_eq_ξ s₁ h₁' hlast₁, hμ_eq_ξ s₂ h₂' hlast₂]
        have hval_eq : (derivBlock hn z s₁).val = (derivBlock hn z s₂).val := by
          rw [← hb₁_def, ← hb₂_def, heq]
        exact le_of_eq (congrArg ξ (Fin.ext hval_eq))
    · have hlt_val : b₁.val < b₂.val := hlt
      have hlast₁ : b₁.val + 1 < k := by
        change b₁.val + 1 < numDistinct z
        omega
      have hub : μfun s₁ ≤ y ⟨b₁.val + 1, hlast₁⟩ := by
        by_cases h₁ : s₁.val - blockStart z b₁ < (valBlock z b₁).card - 1
        · have h₁' : s₁.val - blockStart z (derivBlock hn z s₁) <
              (valBlock z (derivBlock hn z s₁)).card - 1 := hb₁_def ▸ h₁
          rw [hμ_eq_y s₁ h₁', ← hb₁_def]
          exact y.monotone (Fin.mk_le_mk.mpr (by omega))
        · have h₁' : ¬ (s₁.val - blockStart z (derivBlock hn z s₁) <
              (valBlock z (derivBlock hn z s₁)).card - 1) := hb₁_def ▸ h₁
          have hlast₁' : (derivBlock hn z s₁).val + 1 < k := derivBlock_succ_lt hn z s₁ h₁'
          have hval₁ : (derivBlock hn z s₁).val = b₁.val := congrArg Fin.val hb₁_def.symm
          have hfin₁ : (⟨(derivBlock hn z s₁).val, by omega⟩ : Fin (k - 1)) =
              ⟨b₁.val, by omega⟩ := Fin.ext hval₁
          rw [hμ_eq_ξ s₁ h₁' hlast₁', hfin₁]
          exact (hξ ⟨b₁.val, by omega⟩).1.2.le
      have hlb : y b₂ ≤ μfun s₂ := by
        by_cases h₂ : s₂.val - blockStart z b₂ < (valBlock z b₂).card - 1
        · have h₂' : s₂.val - blockStart z (derivBlock hn z s₂) <
              (valBlock z (derivBlock hn z s₂)).card - 1 := hb₂_def ▸ h₂
          rw [hμ_eq_y s₂ h₂', ← hb₂_def]
        · have h₂' : ¬ (s₂.val - blockStart z (derivBlock hn z s₂) <
              (valBlock z (derivBlock hn z s₂)).card - 1) := hb₂_def ▸ h₂
          have hlast₂' : (derivBlock hn z s₂).val + 1 < k := derivBlock_succ_lt hn z s₂ h₂'
          have hval₂ : (derivBlock hn z s₂).val = b₂.val := congrArg Fin.val hb₂_def.symm
          have hfin₂ : (⟨(derivBlock hn z s₂).val, by omega⟩ : Fin (k - 1)) =
              ⟨b₂.val, by dsimp [k] at hlast₂'; omega⟩ := Fin.ext hval₂
          rw [hμ_eq_ξ s₂ h₂' hlast₂', hfin₂]
          exact (hξ ⟨b₂.val, by dsimp [k] at hlast₂'; omega⟩).1.1.le
      have hstep_le : b₁.val + 1 ≤ b₂.val := by omega
      exact hub.trans ((y.monotone (Fin.mk_le_mk.mpr hstep_le)).trans hlb)
  have hprod_μ : ∏ s : Fin (n - 1), (X - C (μfun s)) =
      D * ∏ r : Fin (k - 1), (X - C (ξ r)) := by
    let G : Fin k → Finset (Fin (n - 1)) := fun r ↦
      Finset.univ.filter fun s ↦
        blockStart z r ≤ s.val ∧ s.val < blockStart z r + derivBlockLen z r
    have hG_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (G r₁) (G r₂) := by
      intro r₁ r₂ hne
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      have h1 := (Finset.mem_filter.mp hs₁).2
      have h2 := (Finset.mem_filter.mp hs₂).2
      exact hne ((eq_derivBlock hn z s r₁ h1.1 h1.2).symm.trans (eq_derivBlock hn z s r₂ h2.1 h2.2))
    have hG_univ : (Finset.univ : Finset (Fin k)).biUnion G = Finset.univ := by
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, G, Finset.mem_filter]
      exact ⟨derivBlock hn z s, derivBlock_spec hn z s⟩
    have hG_block : ∀ r : Fin k,
        ∏ s ∈ G r, (X - C (μfun s)) =
          (X - C (y r)) ^ ((valBlock z r).card - 1) *
            if h : r.val + 1 < k then (X - C (ξ ⟨r.val, by omega⟩)) else 1 := by
      intro r
      have hr_lt := r.isLt
      have hk1 := numDistinct_pos hn z
      have hmr := one_le_card_valBlock z r
      let G₁ := (G r).filter fun s : Fin (n - 1) ↦
        s.val - blockStart z r < (valBlock z r).card - 1
      let G₂ := (G r).filter fun s : Fin (n - 1) ↦
        ¬ s.val - blockStart z r < (valBlock z r).card - 1
      have hsplit : ∏ s ∈ G r, (X - C (μfun s)) =
          (∏ s ∈ G₁, (X - C (μfun s))) * (∏ s ∈ G₂, (X - C (μfun s))) :=
        (Finset.prod_filter_mul_prod_filter_not (G r)
          (fun s ↦ s.val - blockStart z r < (valBlock z r).card - 1) _).symm
      have hG₁_card : G₁.card = (valBlock z r).card - 1 := by
        have hbij : G₁.card = (Finset.range ((valBlock z r).card - 1)).card := by
          refine Finset.card_bij (fun (s : Fin (n - 1)) _ ↦ s.val - blockStart z r)
            (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
            (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
            (fun t ht ↦ ?_)
          · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₁).1).2.1
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1).2.1
            exact Fin.ext (by omega)
          · have ht_lt := Finset.mem_range.mp ht
            have hlen_ge : (valBlock z r).card - 1 ≤ derivBlockLen z r := by
              dsimp [derivBlockLen]
              split_ifs <;> omega
            have hlt_n1 : blockStart z r + t < n - 1 := by
              have hle_last : blockStart z r + derivBlockLen z r ≤ n - 1 := by
                by_cases hlast : r.val + 1 < k
                · have hlen : derivBlockLen z r = (valBlock z r).card :=
                    ite_eq_left_iff.mpr fun h ↦ False.elim (h hlast)
                  let rlast : Fin (numDistinct z) := ⟨numDistinct z - 1, by omega⟩
                  have hle' := monotone_blockStart z
                    (show (⟨r.val + 1, hlast⟩ : Fin (numDistinct z)) ≤ rlast from
                      Fin.mk_le_mk.mpr (by dsimp [rlast, k] at *; omega))
                  have hlast_eq : blockStart z rlast + (valBlock z rlast).card = n :=
                    blockStart_last hn z
                  have hmk : 1 ≤ (valBlock z rlast).card := one_le_card_valBlock z rlast
                  rw [hlen, ← blockStart_succ z r hlast]
                  omega
                · have hlen : derivBlockLen z r = (valBlock z r).card - 1 :=
                    ite_eq_right_iff.mpr fun h ↦ False.elim (hlast h)
                  let rlast : Fin (numDistinct z) := ⟨numDistinct z - 1, by omega⟩
                  have hr_eq : r = rlast := Fin.ext (by dsimp [rlast, k] at *; omega)
                  have hlast_eq : blockStart z rlast + (valBlock z rlast).card = n :=
                    blockStart_last hn z
                  have hmk : 1 ≤ (valBlock z rlast).card := one_le_card_valBlock z rlast
                  rw [hlen, hr_eq]
                  omega
              omega
            refine ⟨⟨blockStart z r + t, hlt_n1⟩, ?_, by simp⟩
            simp only [G₁, G, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        rw [hbij, Finset.card_range]
      have hp₁ : ∏ s ∈ G₁, (X - C (μfun s)) = (X - C (y r)) ^ ((valBlock z r).card - 1) := by
        calc ∏ s ∈ G₁, (X - C (μfun s))
            = ∏ _s ∈ G₁, (X - C (y r)) := by
              refine Finset.prod_congr rfl fun s hs ↦ ?_
              obtain ⟨hsG, hlt⟩ := Finset.mem_filter.mp hs
              have hbounds := (Finset.mem_filter.mp hsG).2
              have hbr : derivBlock hn z s = r := eq_derivBlock hn z s r hbounds.1 hbounds.2
              rw [hμ_eq_y s (hbr ▸ hlt), hbr]
          _ = (X - C (y r)) ^ G₁.card := Finset.prod_const _
          _ = (X - C (y r)) ^ ((valBlock z r).card - 1) := by rw [hG₁_card]
      have hp₂ : ∏ s ∈ G₂, (X - C (μfun s)) =
          if h : r.val + 1 < k then (X - C (ξ ⟨r.val, by omega⟩)) else 1 := by
        split_ifs with hlast
        · have hlen : derivBlockLen z r = (valBlock z r).card :=
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hlast)
          have hlt_n1 : blockStart z r + ((valBlock z r).card - 1) < n - 1 := by
            let rlast : Fin (numDistinct z) := ⟨numDistinct z - 1, by omega⟩
            have hle' := monotone_blockStart z
              (show (⟨r.val + 1, hlast⟩ : Fin (numDistinct z)) ≤ rlast from
                Fin.mk_le_mk.mpr (by dsimp [rlast, k] at *; omega))
            rw [blockStart_succ z r hlast] at hle'
            have hlast_eq : blockStart z rlast + (valBlock z rlast).card = n :=
              blockStart_last hn z
            have hmk : 1 ≤ (valBlock z rlast).card := one_le_card_valBlock z rlast
            omega
          let s₀ : Fin (n - 1) := ⟨blockStart z r + ((valBlock z r).card - 1), hlt_n1⟩
          have hG₂_eq : G₂ = {s₀} := by
            ext s
            simp only [G₂, G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              s₀, Fin.ext_iff]
            rw [hlen]
            constructor <;> intro h <;> omega
          rw [hG₂_eq, Finset.prod_singleton]
          have hs₀_val : s₀.val = blockStart z r + ((valBlock z r).card - 1) := rfl
          have hbr : derivBlock hn z s₀ = r :=
            eq_derivBlock hn z s₀ r (by rw [hs₀_val]; omega) (by rw [hs₀_val, hlen]; omega)
          have hnot_lt : ¬ (s₀.val - blockStart z (derivBlock hn z s₀) <
              (valBlock z (derivBlock hn z s₀)).card - 1) := by
            rw [hbr]
            simp [s₀]
          rw [hμ_eq_ξ s₀ hnot_lt (hbr ▸ hlast)]
          have hval_eq : (derivBlock hn z s₀).val = r.val := congrArg Fin.val hbr
          congr 3
          exact Fin.ext hval_eq
        · have hlen : derivBlockLen z r = (valBlock z r).card - 1 :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (hlast h)
          have hG₂_empty : G₂ = ∅ := by
            ext s
            simp only [G₂, G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h1 _
            rw [hlen] at h1
            omega
          rw [hG₂_empty, Finset.prod_empty]
      rw [hsplit, hp₁, hp₂]
    conv_lhs => rw [← hG_univ, Finset.prod_biUnion (fun _ _ _ _ hne ↦ hG_disj _ _ hne)]
    rw [Finset.prod_congr rfl fun r _ ↦ hG_block r, Finset.prod_mul_distrib]
    congr 1
    have hk1 := numDistinct_pos hn z
    have hprod := Fin.prod_univ_castSucc
      (fun i : Fin ((k - 1) + 1) ↦
        if h : i.val + 1 < k then (X - C (ξ ⟨i.val, by omega⟩)) else 1)
    have hcast : ∏ r : Fin k, (if h : r.val + 1 < k then (X - C (ξ ⟨r.val, by omega⟩)) else 1) =
        ∏ i : Fin ((k - 1) + 1),
          if h : i.val + 1 < k then (X - C (ξ ⟨i.val, by omega⟩)) else 1 := by
      refine Finset.prod_bij (fun (r : Fin k) _ ↦ (⟨r.val, by omega⟩ : Fin ((k - 1) + 1)))
        (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hcast, hprod]
    have hlast_term :
        (if h : (Fin.last (k - 1)).val + 1 < k then
          (X - C (ξ ⟨(Fin.last (k - 1)).val, by omega⟩)) else 1) = 1 := by
      split_ifs with h
      · simp at h
        omega
      · rfl
    rw [hlast_term, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · exfalso
      simp at hi
      omega
  refine ⟨⟨μfun, hμ_mono⟩, ?_, ?_, ?_⟩
  · rw [hP_factor, hR_factor, hsum_W, hprod_μ]
    ring
  · intro s
    dsimp only
    have hs_lt := s.isLt
    obtain ⟨r, hr_eq⟩ : ∃ r, r = derivBlock hn z s := ⟨_, rfl⟩
    have hr_lt := r.isLt
    have hmr := one_le_card_valBlock z r
    have hb : blockStart z r ≤ s.val ∧ s.val < blockStart z r + derivBlockLen z r :=
      hr_eq ▸ derivBlock_spec hn z s
    by_cases hlt : s.val - blockStart z r < (valBlock z r).card - 1
    · rw [hμ_eq_y s (hr_eq ▸ hlt), ← hr_eq]
      have hs₀ : (⟨s.val, by omega⟩ : Fin n) ∈ valBlock z r :=
        (mem_valBlock_iff_bounds z r _).mpr ⟨hb.1, by simp; omega⟩
      have hs₁ : (⟨s.val + 1, by omega⟩ : Fin n) ∈ valBlock z r :=
        (mem_valBlock_iff_bounds z r _).mpr ⟨by simp; omega, by simp; omega⟩
      rw [(mem_valBlock_iff z r _).mp hs₀, (mem_valBlock_iff z r _).mp hs₁]
      exact Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    · have hlast : r.val + 1 < k := by
        by_contra hnot
        have hlen : derivBlockLen z r = (valBlock z r).card - 1 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
        omega
      have hlt' : ¬ (s.val - blockStart z (derivBlock hn z s) <
          (valBlock z (derivBlock hn z s)).card - 1) := by
        rw [← hr_eq]
        exact hlt
      have hlast' : (derivBlock hn z s).val + 1 < k := by
        rw [← hr_eq]
        exact hlast
      have hval_eq : (derivBlock hn z s).val = r.val := congrArg Fin.val hr_eq.symm
      have hfin_eq : (⟨(derivBlock hn z s).val, by omega⟩ : Fin (k - 1)) =
          ⟨r.val, by omega⟩ := Fin.ext hval_eq
      rw [hμ_eq_ξ s hlt' hlast', hfin_eq]
      have hlen : derivBlockLen z r = (valBlock z r).card :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hlast)
      let r' : Fin k := ⟨r.val + 1, hlast⟩
      have hs₀ : (⟨s.val, by omega⟩ : Fin n) ∈ valBlock z r :=
        (mem_valBlock_iff_bounds z r _).mpr ⟨hb.1, by simp; omega⟩
      have hs₁ : (⟨s.val + 1, by omega⟩ : Fin n) ∈ valBlock z r' := by
        rw [mem_valBlock_iff_bounds z r', blockStart_succ z r hlast]
        have hmr' := one_le_card_valBlock z ⟨r.val + 1, hlast⟩
        dsimp only [r']
        omega
      rw [(mem_valBlock_iff z r _).mp hs₀, (mem_valBlock_iff z r' _).mp hs₁]
      exact Set.Ioo_subset_Icc_self (hξ ⟨r.val, by omega⟩).1
  · intro s hlt_z
    dsimp only
    have hs_lt := s.isLt
    obtain ⟨r, hr_eq⟩ : ∃ r, r = derivBlock hn z s := ⟨_, rfl⟩
    have hr_lt := r.isLt
    have hmr := one_le_card_valBlock z r
    have hb : blockStart z r ≤ s.val ∧ s.val < blockStart z r + derivBlockLen z r :=
      hr_eq ▸ derivBlock_spec hn z s
    by_cases hlt : s.val - blockStart z r < (valBlock z r).card - 1
    · exfalso
      have hs₀ : (⟨s.val, by omega⟩ : Fin n) ∈ valBlock z r :=
        (mem_valBlock_iff_bounds z r _).mpr ⟨hb.1, by simp; omega⟩
      have hs₁ : (⟨s.val + 1, by omega⟩ : Fin n) ∈ valBlock z r :=
        (mem_valBlock_iff_bounds z r _).mpr ⟨by simp; omega, by simp; omega⟩
      rw [(mem_valBlock_iff z r _).mp hs₀, (mem_valBlock_iff z r _).mp hs₁] at hlt_z
      exact lt_irrefl _ hlt_z
    · have hlast : r.val + 1 < k := by
        by_contra hnot
        have hlen : derivBlockLen z r = (valBlock z r).card - 1 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
        omega
      have hlen : derivBlockLen z r = (valBlock z r).card :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hlast)
      let r' : Fin k := ⟨r.val + 1, hlast⟩
      have hs₀ : (⟨s.val, by omega⟩ : Fin n) ∈ valBlock z r :=
        (mem_valBlock_iff_bounds z r _).mpr ⟨hb.1, by simp; omega⟩
      have hs₁ : (⟨s.val + 1, by omega⟩ : Fin n) ∈ valBlock z r' := by
        rw [mem_valBlock_iff_bounds z r', blockStart_succ z r hlast]
        have hmr' := one_le_card_valBlock z r'
        simp only
        omega
      have hlt' : ¬ (s.val - blockStart z (derivBlock hn z s) <
          (valBlock z (derivBlock hn z s)).card - 1) := by
        rw [← hr_eq]
        exact hlt
      have hlast' : (derivBlock hn z s).val + 1 < k := by
        rw [← hr_eq]
        exact hlast
      have hval_eq : (derivBlock hn z s).val = r.val := congrArg Fin.val hr_eq.symm
      have hfin_eq : (⟨(derivBlock hn z s).val, by omega⟩ : Fin (k - 1)) =
          ⟨r.val, by omega⟩ := Fin.ext hval_eq
      have hμ_eq : μfun s = ξ ⟨r.val, by omega⟩ := by
        rw [hμ_eq_ξ s hlt' hlast', hfin_eq]
      rw [hμ_eq, (mem_valBlock_iff z r _).mp hs₀, (mem_valBlock_iff z r' _).mp hs₁]
      have hξ_mem := (hξ ⟨r.val, by omega⟩).1
      refine ⟨hξ_mem, ?_⟩
      have hne_z : ∀ j : Fin n, ξ ⟨r.val, by omega⟩ ≠ z.1 j := by
        intro j heq
        obtain ⟨q, hq, _⟩ := existsUnique_valBlock z j
        rw [(mem_valBlock_iff z q j).mp hq] at heq
        rcases le_or_gt q r with hqr | hqr
        · have hy_le : y q ≤ y r := y.monotone hqr
          linarith [hξ_mem.1]
        · have hy_ge : y r' ≤ y q := y.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [hξ_mem.2]
      have heval_zero : (weightedRootDerivPoly w z.1).eval (ξ ⟨r.val, by omega⟩) = 0 := by
        rw [hP_factor, eval_mul, (hξ ⟨r.val, by omega⟩).2, mul_zero]
      rw [weightedRootDerivPoly_eval_eq_prod_mul_sum w z.1 hne_z] at heval_zero
      have hprod_ne : (∏ l : Fin n, (ξ ⟨r.val, by omega⟩ - z.1 l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ sub_ne_zero.mpr (hne_z l)
      exact (mul_eq_zero.mp heval_zero).resolve_left hprod_ne

end BlockDecomposition

/-! ### Splitting, sorted root tuple, and interlacing theorems -/

section RootInterlacing

/-- For `n ≥ 2`, positive weights `w`, and `z : OrderedTuple n`,
`weightedRootDerivPoly w z.1` splits completely over `ℝ`. -/
theorem splits_weightedRootDerivPoly {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) :
    (weightedRootDerivPoly w z.1).Splits := by
  obtain ⟨μ, hfac, _, _⟩ := exists_weightedRootDerivPoly_rootTuple hn w hw z
  rw [hfac]
  exact (Splits.C _).mul (Splits.prod fun s _ ↦ Splits.X_sub_C _)

/-- For `n ≥ 2`, positive weights `w`, and `z : OrderedTuple n`,
`weightedRootDerivPoly w z.1` has `n - 1` real roots counted with multiplicity. -/
theorem card_roots_weightedRootDerivPoly {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) :
    (weightedRootDerivPoly w z.1).roots.card = n - 1 := by
  obtain ⟨μ, hfac, _, _⟩ := exists_weightedRootDerivPoly_rootTuple hn w hw z
  have hsum_pos : 0 < ∑ j : Fin n, w j :=
    Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [hfac, roots_C_mul _ hsum_pos.ne',
    roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun s _ ↦ X_sub_C_ne_zero (μ.1 s))]
  simp [roots_X_sub_C]

/-- The nondecreasing tuple of `n - 1` roots of `weightedRootDerivPoly w z.1` in
`OrderedTuple (n - 1)`. -/
def weightedDerivSortedRoots {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) : OrderedTuple (n - 1) :=
  sortedRootsAsc (weightedRootDerivPoly w z.1) (n - 1) (card_roots_weightedRootDerivPoly hn w hw z)

/-- Definitional unfolding of `weightedDerivSortedRoots`. -/
theorem weightedDerivSortedRoots_def {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) :
    weightedDerivSortedRoots hn w hw z =
      sortedRootsAsc (weightedRootDerivPoly w z.1) (n - 1)
        (card_roots_weightedRootDerivPoly hn w hw z) := (rfl)

/-- Componentwise evaluation of `weightedDerivSortedRoots`. -/
@[simp, grind =]
theorem weightedDerivSortedRoots_apply {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) (s : Fin (n - 1)) :
    (weightedDerivSortedRoots hn w hw z).1 s =
      (sortedRootsAsc (weightedRootDerivPoly w z.1) (n - 1)
        (card_roots_weightedRootDerivPoly hn w hw z)).1 s := (rfl)

private lemma weightedDerivSortedRoots_eq_explicit {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) :
    ∃ μ : OrderedTuple (n - 1),
      weightedDerivSortedRoots hn w hw z = μ ∧
      (∀ s : Fin (n - 1),
        μ.1 s ∈ Set.Icc (z.1 ⟨s.val, by omega⟩) (z.1 ⟨s.val + 1, by omega⟩)) ∧
      (∀ s : Fin (n - 1),
        z.1 ⟨s.val, by omega⟩ < z.1 ⟨s.val + 1, by omega⟩ →
          μ.1 s ∈ Set.Ioo (z.1 ⟨s.val, by omega⟩) (z.1 ⟨s.val + 1, by omega⟩) ∧
            ∑ j : Fin n, w j / (μ.1 s - z.1 j) = 0) := by
  obtain ⟨μ, hfac, hIcc, hIoo⟩ := exists_weightedRootDerivPoly_rootTuple hn w hw z
  have hsum_pos : 0 < ∑ j : Fin n, w j :=
    Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨μ, ?_, hIcc, hIoo⟩
  rw [weightedDerivSortedRoots_def]
  exact sortedRootsAsc_unique (card_roots_weightedRootDerivPoly hn w hw z) hsum_pos.ne' μ hfac

/-- Closed root interlacing: the `s`-th root of `weightedRootDerivPoly w z.1` lies in
`[z_s, z_{s+1}]`. -/
theorem weightedDerivSortedRoots_mem_Icc {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) (s : Fin (n - 1)) :
    (weightedDerivSortedRoots hn w hw z).1 s ∈
      Set.Icc (z.1 ⟨s.val, by omega⟩) (z.1 ⟨s.val + 1, by omega⟩) := by
  obtain ⟨μ, rfl, hIcc, _⟩ := weightedDerivSortedRoots_eq_explicit hn w hw z
  exact hIcc s

/-- Strict interlacing and partial-fraction zero equation: whenever `z_s < z_{s+1}`, the `s`-th
root `μ_s` lies in `(z_s, z_{s+1})` and satisfies `∑ j, w j / (μ_s - z_j) = 0`. -/
theorem weightedDerivSortedRoots_mem_Ioo_and_sum_eq_zero {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) (s : Fin (n - 1))
    (hlt : z.1 ⟨s.val, by omega⟩ < z.1 ⟨s.val + 1, by omega⟩) :
    (weightedDerivSortedRoots hn w hw z).1 s ∈
        Set.Ioo (z.1 ⟨s.val, by omega⟩) (z.1 ⟨s.val + 1, by omega⟩) ∧
      ∑ j : Fin n, w j / ((weightedDerivSortedRoots hn w hw z).1 s - z.1 j) = 0 := by
  obtain ⟨μ, rfl, _, hIoo⟩ := weightedDerivSortedRoots_eq_explicit hn w hw z
  exact hIoo s hlt

/-- Uniqueness of the root in `(z_s, z_{s+1})`: any `x ∈ (z_s, z_{s+1})` solving
`∑ j, w j / (x - z_j) = 0` equals `(weightedDerivSortedRoots hn w hw z).1 s`. -/
theorem weightedDerivSortedRoots_eq_of_mem_Ioo_of_sum_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) (s : Fin (n - 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (z.1 ⟨s.val, by omega⟩) (z.1 ⟨s.val + 1, by omega⟩))
    (hsum : ∑ j : Fin n, w j / (x - z.1 j) = 0) :
    (weightedDerivSortedRoots hn w hw z).1 s = x := by
  have hlt : z.1 ⟨s.val, by omega⟩ < z.1 ⟨s.val + 1, by omega⟩ := hx.1.trans hx.2
  obtain ⟨hμ_mem, hμ_sum⟩ := weightedDerivSortedRoots_mem_Ioo_and_sum_eq_zero hn w hw z s hlt
  have hno_root : ∀ j : Fin n, z.1 j ∉
      Set.Ioo (z.1 ⟨s.val, by omega⟩) (z.1 ⟨s.val + 1, by omega⟩) := by
    intro j hj
    by_cases hjs : j.val ≤ s.val
    · have hle : z.1 j ≤ z.1 ⟨s.val, by omega⟩ := z.2 (Fin.mk_le_mk.mpr hjs)
      linarith [hj.1]
    · have hge : z.1 ⟨s.val + 1, by omega⟩ ≤ z.1 j := z.2 (Fin.mk_le_mk.mpr (by omega))
      linarith [hj.2]
  have hanti := strictAntiOn_weightedRootDerivSum (by omega) hw z.1 hno_root
  rcases lt_trichotomy ((weightedDerivSortedRoots hn w hw z).1 s) x with hlt' | heq | hgt'
  · exfalso
    have hlt_val := hanti hμ_mem hx hlt'
    linarith
  · exact heq
  · exfalso
    have hlt_val := hanti hx hμ_mem hgt'
    linarith

end RootInterlacing

/-! ### Vieta root-sum formula and strict monotonicity on $\Delta_n$ -/

section Monotonicity

/-- Vieta's root-sum formula for `weightedDerivSortedRoots`:
`∑ s, μ_s = (∑ l, (W - w_l) * z_l) / W` where `W = ∑ j, w_j`. -/
theorem weightedDerivSortedRoots_sum_eq_vieta {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) :
    ∑ s : Fin (n - 1), (weightedDerivSortedRoots hn w hw z).1 s =
      (∑ l : Fin n, ((∑ j : Fin n, w j) - w l) * z.1 l) / (∑ j : Fin n, w j) := by
  let P := weightedRootDerivPoly w z.1
  let W := ∑ j : Fin n, w j
  have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hdeg_lc := natDegree_and_leadingCoeff_weightedRootDerivPoly hW_pos.ne' z.1
  have hsplits := splits_weightedRootDerivPoly hn w hw z
  have hcard := card_roots_weightedRootDerivPoly hn w hw z
  have hfac := eq_prod_sortedRootsAsc_of_splits hsplits (n - 1) hcard
  have hcoeff_rhs : P.coeff (n - 2) =
      -W * ∑ s : Fin (n - 1), (weightedDerivSortedRoots hn w hw z).1 s := by
    have hm_pos : 0 < (Finset.univ : Finset (Fin (n - 1))).card := by simp; omega
    have hnext := prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (n - 1)))
      (fun s ↦ (weightedDerivSortedRoots hn w hw z).1 s) hm_pos
    have hcard_eq : (Finset.univ : Finset (Fin (n - 1))).card - 1 = n - 2 := by simp; omega
    rw [hcard_eq] at hnext
    dsimp [P]
    rw [hfac, coeff_C_mul, hdeg_lc.2, ← weightedDerivSortedRoots_def hn w hw z, hnext]
    ring
  have hcoeff_lhs : P.coeff (n - 2) = -∑ l : Fin n, (W - w l) * z.1 l := by
    dsimp [P]
    rw [weightedRootDerivPoly_def, finsetSum_coeff]
    have hterm : ∀ j : Fin n,
        (C (w j) * ∏ l ∈ Finset.univ.erase j, (X - C (z.1 l))).coeff (n - 2) =
          -w j * ∑ l ∈ Finset.univ.erase j, z.1 l := by
      intro j
      have hcard_j : (Finset.univ.erase j).card = n - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      have hpos_j : 0 < (Finset.univ.erase j).card := by omega
      have hnext := prod_X_sub_C_coeff_card_pred (Finset.univ.erase j) z.1 hpos_j
      rw [hcard_j, show (n - 1) - 1 = n - 2 by omega] at hnext
      rw [coeff_C_mul, hnext]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    have hswap : ∑ j : Fin n, (-w j * ∑ l ∈ Finset.univ.erase j, z.1 l) =
        -∑ l : Fin n, (∑ j ∈ Finset.univ.erase l, w j) * z.1 l := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun (p : Σ _ : Fin n, Fin n) _ ↦ (⟨p.2, p.1⟩ : Σ _ : Fin n, Fin n))
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ by ring)
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp ⊢
        exact ⟨Ne.symm hp.1, trivial⟩
      · cases p₁; cases p₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        cases heq.1; cases heq.2; rfl
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and]
        exact ⟨Ne.symm hq.1, trivial⟩
    rw [hswap]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have herase : w l + ∑ j ∈ Finset.univ.erase l, w j = W :=
      Finset.add_sum_erase Finset.univ w (Finset.mem_univ l)
    have hdiff : ∑ j ∈ Finset.univ.erase l, w j = W - w l := by linarith
    rw [hdiff]
  have heq_coeff := hcoeff_rhs.symm.trans hcoeff_lhs
  rw [eq_div_iff hW_pos.ne']
  linarith

/-- Theorem 2.1 Part 1 (Monotonicity): for `n ≥ 2` and `w_1, ..., w_n > 0`,
`weightedDerivSortedRoots hn w hw` is monotone with respect to componentwise order on
`OrderedTuple n` and `OrderedTuple (n - 1)`. -/
theorem monotone_weightedDerivSortedRoots {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) :
    Monotone (weightedDerivSortedRoots hn w hw) := by
  intro z z' hzz' s
  let μ := (weightedDerivSortedRoots hn w hw z).1 s
  let μ' := (weightedDerivSortedRoots hn w hw z').1 s
  change μ ≤ μ'
  let i₀ : Fin n := ⟨s.val, by omega⟩
  let i₁ : Fin n := ⟨s.val + 1, by omega⟩
  have hμ_Icc := weightedDerivSortedRoots_mem_Icc hn w hw z s
  have hμ'_Icc := weightedDerivSortedRoots_mem_Icc hn w hw z' s
  rcases le_or_gt μ (z'.1 i₀) with hle | hgt
  · exact hle.trans hμ'_Icc.1
  · have hlt_z : z.1 i₀ < z.1 i₁ := lt_of_le_of_lt (hzz' i₀) (lt_of_lt_of_le hgt hμ_Icc.2)
    have hlt_z' : z'.1 i₀ < z'.1 i₁ := lt_of_lt_of_le hgt (hμ_Icc.2.trans (hzz' i₁))
    obtain ⟨hμ_Ioo, hμ_sum⟩ := weightedDerivSortedRoots_mem_Ioo_and_sum_eq_zero hn w hw z s hlt_z
    obtain ⟨hμ'_Ioo, hμ'_sum⟩ :=
      weightedDerivSortedRoots_mem_Ioo_and_sum_eq_zero hn w hw z' s hlt_z'
    have hμ_in' : μ ∈ Set.Ioo (z'.1 i₀) (z'.1 i₁) :=
      ⟨hgt, lt_of_lt_of_le hμ_Ioo.2 (hzz' i₁)⟩
    have hsum_le : ∑ j : Fin n, w j / (μ - z.1 j) ≤ ∑ j : Fin n, w j / (μ - z'.1 j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hjs : j.val ≤ s.val
      · have hzj' : z'.1 j ≤ z'.1 i₀ := z'.2 (Fin.mk_le_mk.mpr hjs)
        have hpos' : 0 < μ - z'.1 j := sub_pos.mpr (lt_of_le_of_lt hzj' hgt)
        have hsub : μ - z'.1 j ≤ μ - z.1 j := sub_le_sub_left (hzz' j) μ
        exact div_le_div_of_nonneg_left (hw j).le hpos' hsub
      · have hzj : z.1 i₁ ≤ z.1 j := z.2 (Fin.mk_le_mk.mpr (by omega))
        have hneg : μ - z.1 j < 0 := sub_neg.mpr (lt_of_lt_of_le hμ_Ioo.2 hzj)
        have hneg' : μ - z'.1 j < 0 :=
          lt_of_le_of_lt (sub_le_sub_left (hzz' j) μ) hneg
        have hsub : μ - z'.1 j ≤ μ - z.1 j := sub_le_sub_left (hzz' j) μ
        have hinv : (μ - z.1 j)⁻¹ ≤ (μ - z'.1 j)⁻¹ := (inv_le_inv_of_neg hneg hneg').mpr hsub
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (hw j).le
    have hno_root' : ∀ j : Fin n, z'.1 j ∉ Set.Ioo (z'.1 i₀) (z'.1 i₁) := by
      intro j hj
      by_cases hjs : j.val ≤ s.val
      · have hle : z'.1 j ≤ z'.1 i₀ := z'.2 (Fin.mk_le_mk.mpr hjs)
        linarith [hj.1]
      · have hge : z'.1 i₁ ≤ z'.1 j := z'.2 (Fin.mk_le_mk.mpr (by omega))
        linarith [hj.2]
    have hanti' := strictAntiOn_weightedRootDerivSum (by omega) hw z'.1 hno_root'
    by_contra! hlt_μμ'
    have hlt_val := hanti' hμ'_Ioo hμ_in' hlt_μμ'
    linarith

/-- Theorem 2.1 Part 1 (Strict Monotonicity): for `n ≥ 2` and `w_1, ..., w_n > 0`,
`weightedDerivSortedRoots hn w hw` is strictly monotone on `OrderedTuple n`. -/
theorem strictMono_weightedDerivSortedRoots {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) :
    StrictMono (weightedDerivSortedRoots hn w hw) := by
  intro z z' hlt
  have hle : weightedDerivSortedRoots hn w hw z ≤ weightedDerivSortedRoots hn w hw z' :=
    monotone_weightedDerivSortedRoots hn w hw hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsum_eq : ∑ s : Fin (n - 1), (weightedDerivSortedRoots hn w hw z).1 s =
      ∑ s : Fin (n - 1), (weightedDerivSortedRoots hn w hw z').1 s := by
    rw [heq]
  rw [weightedDerivSortedRoots_sum_eq_vieta hn w hw z,
    weightedDerivSortedRoots_sum_eq_vieta hn w hw z'] at hsum_eq
  let W := ∑ j : Fin n, w j
  have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hcoeff_pos : ∀ l : Fin n, 0 < W - w l := by
    intro l
    have herase : w l + ∑ j ∈ Finset.univ.erase l, w j = W :=
      Finset.add_sum_erase Finset.univ w (Finset.mem_univ l)
    have hne_erase : (Finset.univ.erase l).Nonempty := by
      have hcard : 0 < (Finset.univ.erase l).card := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ l)]
        omega
      exact Finset.card_pos.mp hcard
    have hpos_erase : 0 < ∑ j ∈ Finset.univ.erase l, w j :=
      Finset.sum_pos (fun j _ ↦ hw j) hne_erase
    linarith
  have hexists_lt : ∃ l₀ : Fin n, z.1 l₀ < z'.1 l₀ := by
    by_contra! hall
    exact hlt.ne (Subtype.ext (funext fun l ↦ le_antisymm (hlt.le l) (hall l)))
  have hnum_lt : ∑ l : Fin n, (W - w l) * z.1 l < ∑ l : Fin n, (W - w l) * z'.1 l := by
    refine Finset.sum_lt_sum (fun l _ ↦ mul_le_mul_of_nonneg_left (hlt.le l) (hcoeff_pos l).le) ?_
    rcases hexists_lt with ⟨l₀, hl₀⟩
    exact ⟨l₀, Finset.mem_univ l₀, mul_lt_mul_of_pos_left hl₀ (hcoeff_pos l₀)⟩
  have hdiv_lt : (∑ l : Fin n, (W - w l) * z.1 l) / W <
      (∑ l : Fin n, (W - w l) * z'.1 l) / W :=
    div_lt_div_of_pos_right hnum_lt hW_pos
  linarith

end Monotonicity

/-! ### Scaling, translation, and ordinary polynomial derivative corollaries -/

section Corollaries

/-- Scaling positive weights by `c > 0` leaves `weightedDerivSortedRoots` invariant. -/
theorem weightedDerivSortedRoots_smul {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) {c : ℝ} (hc : 0 < c) (z : OrderedTuple n) :
    weightedDerivSortedRoots hn (fun j ↦ c * w j) (fun j ↦ mul_pos hc (hw j)) z =
      weightedDerivSortedRoots hn w hw z := by
  rw [weightedDerivSortedRoots_def, weightedDerivSortedRoots_def]
  have hpoly : weightedRootDerivPoly (fun j ↦ c * w j) z.1 = C c * weightedRootDerivPoly w z.1 :=
    weightedRootDerivPoly_smul c w z.1
  apply Subtype.ext
  funext s
  simp [sortedRootsAsc_apply, hpoly, roots_C_mul _ hc.ne']

/-- Shifting every entry of `z` by `- a` shifts `weightedDerivSortedRoots` by `- a`. -/
theorem weightedDerivSortedRoots_sub_const {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 < w j) (z : OrderedTuple n) (a : ℝ) :
    (weightedDerivSortedRoots hn w hw
      ⟨fun j ↦ z.1 j - a, fun _ _ hij ↦ sub_le_sub_right (z.2 hij) a⟩).1 =
      fun s ↦ (weightedDerivSortedRoots hn w hw z).1 s - a := by
  let zSub : OrderedTuple n := ⟨fun j ↦ z.1 j - a, fun _ _ hij ↦ sub_le_sub_right (z.2 hij) a⟩
  change (weightedDerivSortedRoots hn w hw zSub).1 = _
  rw [weightedDerivSortedRoots_def, weightedDerivSortedRoots_def]
  have hpoly : weightedRootDerivPoly w zSub.1 = (weightedRootDerivPoly w z.1).comp (X + C a) :=
    (weightedRootDerivPoly_comp_X_add_C w z.1 a).symm
  funext s
  have hcomp := congrFun (sortedRootsAsc_comp_X_add_C (splits_weightedRootDerivPoly hn w hw z) a
    (n - 1) (card_roots_weightedRootDerivPoly hn w hw z)
    (by rw [← hpoly]; exact card_roots_weightedRootDerivPoly hn w hw zSub)) s
  simpa [sortedRootsAsc_apply, hpoly] using hcomp

/-- If a real polynomial `p` splits with `p.roots.card = n` and `2 ≤ n`, then `p.derivative`
also splits over `ℝ`. -/
theorem derivative_splits_of_splits {p : ℝ[X]} (hp : p.Splits) {n : ℕ} (hn : 2 ≤ n)
    (hcard : p.roots.card = n) :
    p.derivative.Splits := by
  have hfac := eq_prod_sortedRootsAsc_of_splits hp n hcard
  have hderiv : p.derivative =
      C p.leadingCoeff * weightedRootDerivPoly (fun _ ↦ 1) (sortedRootsAsc p n hcard).1 := by
    conv_lhs => rw [hfac]
    rw [derivative_C_mul, weightedRootDerivPoly_one_eq_derivative_prod]
  rw [hderiv]
  exact (Splits.C _).mul
    (splits_weightedRootDerivPoly hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (sortedRootsAsc p n hcard))

/-- If a real polynomial `p` splits with `p.roots.card = n` and `2 ≤ n`, then `p.derivative` has
`n - 1` roots counted with multiplicity and its sorted root tuple equals
`weightedDerivSortedRoots` with unit weights. -/
theorem card_roots_derivative_of_splits {p : ℝ[X]} (hp : p.Splits) {n : ℕ} (hn : 2 ≤ n)
    (hcard : p.roots.card = n) :
    ∃ hcard' : p.derivative.roots.card = n - 1,
      sortedRootsAsc p.derivative (n - 1) hcard' =
        weightedDerivSortedRoots hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
          (sortedRootsAsc p n hcard) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hcard
    omega
  have hfac := eq_prod_sortedRootsAsc_of_splits hp n hcard
  have hderiv : p.derivative =
      C p.leadingCoeff * weightedRootDerivPoly (fun _ ↦ 1) (sortedRootsAsc p n hcard).1 := by
    conv_lhs => rw [hfac]
    rw [derivative_C_mul, weightedRootDerivPoly_one_eq_derivative_prod]
  have hcard' : p.derivative.roots.card = n - 1 := by
    rw [hderiv, roots_C_mul _ (leadingCoeff_ne_zero.mpr hp0)]
    exact card_roots_weightedRootDerivPoly hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (sortedRootsAsc p n hcard)
  refine ⟨hcard', ?_⟩
  rw [weightedDerivSortedRoots_def]
  apply Subtype.ext
  funext s
  simp [sortedRootsAsc_apply, hderiv, roots_C_mul _ (leadingCoeff_ne_zero.mpr hp0)]

end Corollaries

end Papers.arxiv_2506_06263
