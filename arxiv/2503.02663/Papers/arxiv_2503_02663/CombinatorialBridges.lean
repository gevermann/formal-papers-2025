module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Serena and William J Buchanan,
   "Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions",
   arXiv:2503.02663 (2025-03-04), https://arxiv.org/abs/2503.02663.
   Original paper copyright (c) 2025 David Serena and William J Buchanan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_02663.SiblingParam
public import Papers.arxiv_2503_02663.ThreeParamTrees
public import Papers.arxiv_2503_02663.TwoColorTrees

/-!
# Combinatorial Parameter Bridges and Even/Odd Series Expansion Identities

This module formalizes cross-section combinatorial bridges and Section `\label{NIBT}` series
expansion properties of David Serena and William J Buchanan, *Equivalence Classes Induced by
Binary Tree Isomorphism -- Generating Functions* (`arXiv:2503.02663v1`,
https://arxiv.org/abs/2503.02663), under standard Lean axioms:

1. Positivity of the Wedderburn-Etherington numbers (`1 ≤ B_n` for all `n`) and the lower bound
   `2 ≤ B_n` (equivalently `2 ≤ #(nonIsoBinaryTreeClasses n)`) for every `n > 2` (`main.tex`
   lines 223–224: "any tree with more than two nodes has at least two non-isomorphic
   manifestations").
2. Formal-power-series expansion identities for the even- and odd-indexed generating functions
   `H(s)` (`evenNonIsoBinaryTreeSeries`) and `I(s)` (`oddNonIsoBinaryTreeSeries`) in
   Section `\label{SIMPLEGEN}` (`main.tex` lines 294–296 and 314), together with genuine-series
   counterexamples refuting the lower summation index `k = 1` on line 295 at `[s^1] I(s)`.
3. Quotient-set bijections and counting identities connecting the three-parameter classes and
   counts `threeParamClasses n ℓ c` / `threeParamCount n ℓ c` (`K_{n,ℓ,c}`) to the uncolored
   sibling-parameter classes `nonIsoBinaryTreeClassesWithSiblings n ℓ` / `siblingParamCount n ℓ`
   (`K_{n,ℓ}` at `c = 0`) and to the two-colored classes `twoColorNonIsoClasses n c` /
   `twoColorNonIsoCount n c` (`B_{n,c}` by summing over `0 ≤ ℓ ≤ n`).

## Main declarations

* Non-isomorphic manifestation lower bounds (Section 3):
  `Papers.arxiv_2503_02663.wedderburnEtherington_two`,
  `Papers.arxiv_2503_02663.wedderburnEtherington_three`,
  `Papers.arxiv_2503_02663.wedderburnEtherington_pos`,
  `Papers.arxiv_2503_02663.two_le_wedderburnEtherington_of_gt_two`,
  `Papers.arxiv_2503_02663.two_le_card_nonIsoBinaryTreeClasses_of_gt_two`.
* Series expansions of `H(s)` and `I(s)` and lower-index note witness (Section 3.2):
  `Papers.arxiv_2503_02663.coeff_evenNonIsoBinaryTreeSeries_of_pos`,
  `Papers.arxiv_2503_02663.evenNonIsoBinaryTreeSeries_eq_one_add_mk`,
  `Papers.arxiv_2503_02663.coeff_oddNonIsoBinaryTreeSeries_of_pos`,
  `Papers.arxiv_2503_02663.oddNonIsoBinaryTreeSeries_eq_one_add_mk`,
  `Papers.arxiv_2503_02663.coeff_one_oddNonIsoBinaryTreeSeries_ne_Icc_one`,
  `Papers.arxiv_2503_02663.oddNonIsoBinaryTreeSeries_ne_Icc_one_series`.
* Cross-section combinatorial bridges (`K_{n,ℓ,0} = K_{n,ℓ}` and `∑_{ℓ=0}^n K_{n,ℓ,c} = B_{n,c}`):
  `Papers.arxiv_2503_02663.threeParamClassesZeroColorEquiv`,
  `Papers.arxiv_2503_02663.threeParamCount_zero_color`,
  `Papers.arxiv_2503_02663.twoColorNonIsoClasses_eq_biUnion_threeParamClasses`,
  `Papers.arxiv_2503_02663.sum_threeParamCount_siblings`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`):
* Section 3 (lines 223–224 and 291–315; see `README.md#formalization-notes` for line 295).
* Sections 4, 5, and 6 (parameter specializations connecting `K_{n,ℓ,c}`, `K_{n,ℓ}`, and `B_{n,k}`).
-/

public section

open Finset

namespace Papers.arxiv_2503_02663

/-! ### Non-Isomorphic Manifestation Lower Bounds (`B_n ≥ 2` for `n > 2`) -/

section ManifestationBounds

/-- Evaluation `B_2 = 1` of the Wedderburn-Etherington sequence at `n = 2`. -/
@[simp, grind =]
theorem wedderburnEtherington_two : wedderburnEtherington 2 = 1 := by
  have h := two_mul_wedderburnEtherington_two_mul (n := 1) (by omega)
  norm_num [Finset.sum_range_succ, wedderburnEtherington_zero, wedderburnEtherington_one] at h
  omega

/-- Evaluation `B_3 = 2` of the Wedderburn-Etherington sequence at `n = 3`. -/
@[simp, grind =]
theorem wedderburnEtherington_three : wedderburnEtherington 3 = 2 := by
  have h := two_mul_wedderburnEtherington_two_mul_add_one (n := 1) (by omega)
  norm_num [Finset.sum_range_succ, wedderburnEtherington_zero, wedderburnEtherington_one,
    wedderburnEtherington_two] at h
  omega

private lemma wedderburnEtherington_pos_and_two_le (n : ℕ) :
    1 ≤ wedderburnEtherington n ∧ (2 < n → 2 ≤ wedderburnEtherington n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | m + 4 =>
      suffices h2 : 2 ≤ wedderburnEtherington (m + 4) from ⟨by omega, fun _ ↦ h2⟩
      rcases Nat.even_or_odd (m + 4) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk2 : 2 ≤ k := by omega
        have hn : m + 4 = 2 * k := by omega
        have hrec := two_mul_wedderburnEtherington_two_mul (n := k) (by omega)
        have h2k : 2 * k = (2 * k - 2) + 1 + 1 := by omega
        rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ', ← h2k] at hrec
        have hprev : 2 ≤ wedderburnEtherington (2 * k - 1) :=
          (ih (2 * k - 1) (by omega)).2 (by omega)
        have h0 :
            wedderburnEtherington (2 * k - 1 - 0) * wedderburnEtherington 0 =
              wedderburnEtherington (2 * k - 1) := by
          rw [Nat.sub_zero, wedderburnEtherington_zero, mul_one]
        have hlast :
            wedderburnEtherington (2 * k - 1 - ((2 * k - 2) + 1)) *
                wedderburnEtherington ((2 * k - 2) + 1) =
              wedderburnEtherington (2 * k - 1) := by
          rw [show 2 * k - 1 - ((2 * k - 2) + 1) = 0 by omega,
            show (2 * k - 2) + 1 = 2 * k - 1 by omega,
            wedderburnEtherington_zero, one_mul]
        rw [h0, hlast] at hrec
        rw [hn]
        omega
      · have hk2 : 2 ≤ k := by omega
        have hn : m + 4 = 2 * k + 1 := by omega
        have hrec := two_mul_wedderburnEtherington_two_mul_add_one (n := k) (by omega)
        have h2k1 : 2 * k + 1 = (2 * k - 1) + 1 + 1 := by omega
        rw [h2k1, Finset.sum_range_succ, Finset.sum_range_succ', ← h2k1] at hrec
        have hprev : 2 ≤ wedderburnEtherington (2 * k) :=
          (ih (2 * k) (by omega)).2 (by omega)
        have h0 :
            wedderburnEtherington (2 * k - 0) * wedderburnEtherington 0 =
              wedderburnEtherington (2 * k) := by
          rw [Nat.sub_zero, wedderburnEtherington_zero, mul_one]
        have hlast :
            wedderburnEtherington (2 * k - ((2 * k - 1) + 1)) *
                wedderburnEtherington ((2 * k - 1) + 1) =
              wedderburnEtherington (2 * k) := by
          rw [show (2 * k - 1) + 1 = 2 * k by omega, Nat.sub_self,
            wedderburnEtherington_zero, one_mul]
        rw [h0, hlast] at hrec
        rw [hn]
        omega

/-- Every Wedderburn-Etherington number `B_n` is at least `1`. -/
theorem wedderburnEtherington_pos (n : ℕ) : 1 ≤ wedderburnEtherington n :=
  (wedderburnEtherington_pos_and_two_le n).1

/-- Every node count `n > 2` admits at least two non-isomorphic rooted binary tree classes
(`2 ≤ B_n`). -/
theorem two_le_wedderburnEtherington_of_gt_two {n : ℕ} (hn : 2 < n) :
    2 ≤ wedderburnEtherington n :=
  (wedderburnEtherington_pos_and_two_le n).2 hn

/-- Combinatorial form: for every `n > 2`, there are at least two flip-isomorphism equivalence
classes of rooted binary trees on `n` internal nodes. -/
theorem two_le_card_nonIsoBinaryTreeClasses_of_gt_two {n : ℕ} (hn : 2 < n) :
    2 ≤ #(nonIsoBinaryTreeClasses n) := by
  rw [card_nonIsoBinaryTreeClasses]
  exact two_le_wedderburnEtherington_of_gt_two hn

end ManifestationBounds

/-! ### Expansion Identities for `H(s)` and `I(s)`, and Lower-Index Counterexample -/

section EvenOddSeriesExpansions

/-- For every `n ≥ 1`, the `s^n` coefficient of `H(s)` (`evenNonIsoBinaryTreeSeries`) equals
`(1 / 2) * ∑_{k=0}^{2n-1} B_{2n-1-k} B_k`. -/
theorem coeff_evenNonIsoBinaryTreeSeries_of_pos {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n evenNonIsoBinaryTreeSeries =
      (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n),
        (wedderburnEtherington (2 * n - 1 - k) : ℚ) * (wedderburnEtherington k : ℚ) := by
  rw [coeff_evenNonIsoBinaryTreeSeries, rat_wedderburnEtherington_two_mul hn]

/-- Formal-power-series expansion `H(s) = 1 + (1 / 2) * ∑_{n ≥ 1} (∑_{k=0}^{2n-1} B_{2n-1-k} B_k)
s^n` in `PowerSeries ℚ`. -/
theorem evenNonIsoBinaryTreeSeries_eq_one_add_mk :
    evenNonIsoBinaryTreeSeries =
      1 + PowerSeries.mk fun n ↦
        if n = 0 then 0
        else (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n),
          (wedderburnEtherington (2 * n - 1 - k) : ℚ) * (wedderburnEtherington k : ℚ) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
      zero_add, PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
      coeff_evenNonIsoBinaryTreeSeries_of_pos (by omega)]

/-- For every `n ≥ 1`, the `s^n` coefficient of `I(s)` (`oddNonIsoBinaryTreeSeries`) equals
`(1 / 2) * ∑_{k=0}^{2n} B_{2n-k} B_k + (1 / 2) * B_n`. -/
theorem coeff_oddNonIsoBinaryTreeSeries_of_pos {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n oddNonIsoBinaryTreeSeries =
      (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n + 1),
        (wedderburnEtherington (2 * n - k) : ℚ) * (wedderburnEtherington k : ℚ) +
      (1 / 2 : ℚ) * (wedderburnEtherington n : ℚ) := by
  rw [coeff_oddNonIsoBinaryTreeSeries, rat_wedderburnEtherington_two_mul_add_one hn]
  ring

/-- Formal-power-series expansion
`I(s) = 1 + ∑_{n ≥ 1} ((1 / 2) * ∑_{k=0}^{2n} B_{2n-k} B_k + (1 / 2) * B_n) s^n` in
`PowerSeries ℚ`. -/
theorem oddNonIsoBinaryTreeSeries_eq_one_add_mk :
    oddNonIsoBinaryTreeSeries =
      1 + PowerSeries.mk fun n ↦
        if n = 0 then 0
        else (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n + 1),
          (wedderburnEtherington (2 * n - k) : ℚ) * (wedderburnEtherington k : ℚ) +
        (1 / 2 : ℚ) * (wedderburnEtherington n : ℚ) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
      zero_add, PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
      coeff_oddNonIsoBinaryTreeSeries_of_pos (by omega)]

/-- Counterexample at `n = 1` (`[s^1] I(s)`) to starting the inner convolution sum for `I(s)` at
`k = 1` instead of `k = 0`: `[s^1] I(s) = B_3 = 2`, whereas summing over `k ∈ [1, 2]` gives
`3 / 2`. -/
theorem coeff_one_oddNonIsoBinaryTreeSeries_ne_Icc_one :
    PowerSeries.coeff 1 oddNonIsoBinaryTreeSeries ≠
      (1 / 2 : ℚ) * ∑ k ∈ Finset.Icc 1 2,
        (wedderburnEtherington (2 - k) : ℚ) * (wedderburnEtherington k : ℚ) +
      (1 / 2 : ℚ) * (wedderburnEtherington 1 : ℚ) := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [coeff_oddNonIsoBinaryTreeSeries, hIcc, Finset.sum_pair (by decide)]
  norm_num [wedderburnEtherington_zero, wedderburnEtherington_one, wedderburnEtherington_two,
    wedderburnEtherington_three]

/-- Series-level refutation of the `k = 1` lower summation index for `I(s)` in `PowerSeries ℚ`. -/
theorem oddNonIsoBinaryTreeSeries_ne_Icc_one_series :
    oddNonIsoBinaryTreeSeries ≠
      1 + PowerSeries.mk fun n ↦
        if n = 0 then 0
        else (1 / 2 : ℚ) * ∑ k ∈ Finset.Icc 1 (2 * n),
          (wedderburnEtherington (2 * n - k) : ℚ) * (wedderburnEtherington k : ℚ) +
        (1 / 2 : ℚ) * (wedderburnEtherington n : ℚ) := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 one_ne_zero,
    zero_add, PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 one_ne_zero,
    Nat.mul_one] at hc
  exact coeff_one_oddNonIsoBinaryTreeSeries_ne_Icc_one hc

end EvenOddSeriesExpansions

/-! ### Cross-Section Combinatorial Bridges Between `K_{n,ℓ,c}`, `K_{n,ℓ}`, and `B_{n,c}` -/

section ParameterBridges

private lemma flipIso_map_unit {s t : BinaryTree Bool} (h : FlipIso s t) :
    FlipIso (s.map (fun _ ↦ ())) (t.map (fun _ ↦ ())) := by
  induction h with
  | nil => exact .nil
  | node_direct _ _ ihl ihr => exact .node_direct ihl ihr
  | node_swap _ _ ihl ihr => exact .node_swap ihl ihr

private def qForgetColors : Quotient (flipSetoid Bool) → Quotient (flipSetoid Unit) :=
  Quotient.map (fun t ↦ t.map (fun _ ↦ ())) fun _ _ h ↦ flipIso_map_unit h

private def qOfUnitBridge : Quotient (flipSetoid Unit) → Quotient (flipSetoid Bool) :=
  Quotient.map ofUnit fun _ _ h ↦ flipIso_ofUnit_iff.mpr h

private lemma qForgetColors_qOfUnitBridge (q : Quotient (flipSetoid Unit)) :
    qForgetColors (qOfUnitBridge q) = q := by
  induction q using Quotient.ind with
  | _ u =>
    change (⟦(ofUnit u).map (fun _ ↦ ())⟧ : Quotient (flipSetoid Unit)) = ⟦u⟧
    rw [ofUnit_map_unit]

private lemma qOfUnitBridge_qForgetColors_of_zero {q : Quotient (flipSetoid Bool)}
    (hq : qCountLabel true q = 0) :
    qOfUnitBridge (qForgetColors q) = q := by
  induction q using Quotient.ind with
  | _ t =>
    change (⟦ofUnit (t.map (fun _ ↦ ()))⟧ : Quotient (flipSetoid Bool)) = ⟦t⟧
    rw [ofUnit_map_of_countLabel_zero hq]

private lemma qNumNodes_qOfUnitBridge (q : Quotient (flipSetoid Unit)) :
    qNumNodes (qOfUnitBridge q) = qNumNodes q := by
  induction q using Quotient.ind with
  | _ u => exact numNodes_ofUnit u

private lemma qNumNonIsoSiblings_qOfUnitBridge (q : Quotient (flipSetoid Unit)) :
    qNumNonIsoSiblings (qOfUnitBridge q) = qNumNonIsoSiblings q := by
  induction q using Quotient.ind with
  | _ u => exact numNonIsoSiblings_ofUnit u

private lemma qCountLabel_true_qOfUnitBridge (q : Quotient (flipSetoid Unit)) :
    qCountLabel true (qOfUnitBridge q) = 0 := by
  induction q using Quotient.ind with
  | _ u => exact countLabel_true_ofUnit u

/-- Canonical bijection between flip-isomorphism classes of two-colored binary trees on `n` nodes
with `ℓ` non-isomorphic sibling pairs and `0` black (`true`) nodes (`threeParamClasses n ℓ 0`) and
flip-isomorphism classes of uncolored binary trees on `n` nodes with `ℓ` non-isomorphic sibling
pairs (`nonIsoBinaryTreeClassesWithSiblings n ℓ`). -/
noncomputable def threeParamClassesZeroColorEquiv (n ℓ : ℕ) :
    threeParamClasses n ℓ 0 ≃ nonIsoBinaryTreeClassesWithSiblings n ℓ where
  toFun x :=
    ⟨qForgetColors x.1, by
      rcases mem_threeParamClasses_iff.mp x.2 with ⟨hn, hℓ, hc⟩
      have hrt := qOfUnitBridge_qForgetColors_of_zero hc
      rw [mem_nonIsoBinaryTreeClassesWithSiblings_iff]
      refine ⟨?_, ?_⟩
      · rw [← qNumNodes_qOfUnitBridge, hrt, hn]
      · rw [← qNumNonIsoSiblings_qOfUnitBridge, hrt, hℓ]⟩
  invFun y :=
    ⟨qOfUnitBridge y.1, by
      rcases mem_nonIsoBinaryTreeClassesWithSiblings_iff.mp y.2 with ⟨hn, hℓ⟩
      rw [mem_threeParamClasses_iff]
      exact ⟨by rw [qNumNodes_qOfUnitBridge, hn],
        by rw [qNumNonIsoSiblings_qOfUnitBridge, hℓ],
        qCountLabel_true_qOfUnitBridge y.1⟩⟩
  left_inv x :=
    Subtype.ext (qOfUnitBridge_qForgetColors_of_zero (mem_threeParamClasses_iff.mp x.2).2.2)
  right_inv y := Subtype.ext (qForgetColors_qOfUnitBridge y.1)

/-- Action of `threeParamClassesZeroColorEquiv` on the class of a `Bool`-labeled tree `t`. -/
@[simp]
theorem threeParamClassesZeroColorEquiv_apply_mk {n ℓ : ℕ} {t : BinaryTree Bool}
    (ht : (⟦t⟧ : Quotient (flipSetoid Bool)) ∈ threeParamClasses n ℓ 0) :
    (threeParamClassesZeroColorEquiv n ℓ ⟨⟦t⟧, ht⟩).1 = ⟦t.map (fun _ ↦ ())⟧ := by
  rfl

/-- Action of `(threeParamClassesZeroColorEquiv n ℓ).symm` on the class of an uncolored tree
`u`. -/
@[simp]
theorem threeParamClassesZeroColorEquiv_symm_apply_mk {n ℓ : ℕ} {u : BinaryTree Unit}
    (hu : (⟦u⟧ : Quotient (flipSetoid Unit)) ∈ nonIsoBinaryTreeClassesWithSiblings n ℓ) :
    ((threeParamClassesZeroColorEquiv n ℓ).symm ⟨⟦u⟧, hu⟩).1 = ⟦ofUnit u⟧ := by
  rfl

/-- At `c = 0` black nodes, the three-parameter count `K_{n, ℓ, 0}` (`threeParamCount n ℓ 0`)
equals the uncolored sibling-parameter count `K_{n, ℓ}` (`siblingParamCount n ℓ`). -/
@[simp, grind =]
theorem threeParamCount_zero_color (n ℓ : ℕ) :
    threeParamCount n ℓ 0 = siblingParamCount n ℓ := by
  rw [← card_threeParamClasses, ← card_nonIsoBinaryTreeClassesWithSiblings,
    ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (threeParamClassesZeroColorEquiv n ℓ)

/-- Disjoint decomposition of `twoColorNonIsoClasses n c` into fibers `threeParamClasses n ℓ c`
over `0 ≤ ℓ ≤ n` according to `qNumNonIsoSiblings`. -/
theorem twoColorNonIsoClasses_eq_biUnion_threeParamClasses (n c : ℕ) :
    twoColorNonIsoClasses n c =
      (Finset.range (n + 1)).biUnion fun ℓ ↦ threeParamClasses n ℓ c := by
  ext q
  simp only [mem_twoColorNonIsoClasses_iff, Finset.mem_biUnion, Finset.mem_range,
    mem_threeParamClasses_iff]
  constructor
  · rintro ⟨hn, hc⟩
    have hle : qNumNonIsoSiblings q ≤ n := hn ▸ qNumNonIsoSiblings_le_qNumNodes q
    exact ⟨qNumNonIsoSiblings q, by omega, hn, rfl, hc⟩
  · rintro ⟨_, _, hn, _, hc⟩
    exact ⟨hn, hc⟩

/-- Summing the three-parameter count `K_{n, ℓ, c}` (`threeParamCount n ℓ c`) over all possible
non-isomorphic sibling counts `0 ≤ ℓ ≤ n` recovers the two-color class count `B_{n, c}`
(`twoColorNonIsoCount n c`). -/
theorem sum_threeParamCount_siblings (n c : ℕ) :
    ∑ ℓ ∈ Finset.range (n + 1), threeParamCount n ℓ c = twoColorNonIsoCount n c := by
  rw [← card_twoColorNonIsoClasses, twoColorNonIsoClasses_eq_biUnion_threeParamClasses,
    Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ (card_threeParamClasses n ℓ c).symm
  · intro ℓ₁ _ ℓ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rw [mem_threeParamClasses_iff] at hq₁ hq₂
    exact hne (hq₁.2.1.symm.trans hq₂.2.1)

end ParameterBridges

end Papers.arxiv_2503_02663
