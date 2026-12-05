module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.StripComplex

import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Counterexample to the Unqualified Operator-Sum Remark (`rem:4-7-forms`)

Formalizes the locally finite counterexample to the unqualified operator-sum inclusion in
`rem:4-7-forms` (`arXiv:2510.15546`): `stripComplex_domain_inter_counterexample` exhibits `stripU`
in `D((\mathbf{L}_1^-)^{\mathrm{F}}) ∩ D((\mathbf{L}_1^+)^{\mathrm{F}}) \ D[\mathfrak{q}_1]`.

## Formalization Notes

* `rem:4-7-forms` (`arXiv:2510.15546`, `0712_v26.tex`): the remark states that
  `\Delta_k^{\mathrm{F}} u = (\mathbf{L}_k^-)^{\mathrm{F}} u + (\mathbf{L}_k^+)^{\mathrm{F}} u`
  holds unconditionally for every
  `u ∈ D((\mathbf{L}_k^-)^{\mathrm{F}}) ∩ D((\mathbf{L}_k^+)^{\mathrm{F}})`. The locally finite
  `2`-dimensional weighted flag complex `stripComplex` provides a genuine counterexample at `k = 1`
  (`stripComplex_domain_inter_counterexample`), where `stripU` lies in
  `D((\mathbf{L}_1^-)^{\mathrm{F}}) ∩ D((\mathbf{L}_1^+)^{\mathrm{F}})` while lying outside
  `D[\mathfrak{q}_1]`, and hence outside `D(\Delta_1^{\mathrm{F}})`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2510_15546

/-! ### Counterexample to unqualified operator-sum inclusion (`rem:4-7-forms`) -/

section Counterexample

private lemma strip_one_lt_two : (1 : ℕ) < 2 := by decide

private def stripVTruncFun (N : ℕ) (x : OrderedClique stripComplex.graph.toSimpleGraph 1) : ℂ :=
  if x.1 0 ≤ N + 3 ∧ x.1 1 ≤ N + 3 then stripU0Fun x else 0

private lemma isSkewCochain_stripVTruncFun (N : ℕ) :
    IsSkewCochain stripComplex.graph.toSimpleGraph 1 (stripVTruncFun N) := fun x π ↦ by
  simp only [stripVTruncFun]
  have hiff : (x.permute π).1 0 ≤ N + 3 ∧ (x.permute π).1 1 ≤ N + 3 ↔
      x.1 0 ≤ N + 3 ∧ x.1 1 ≤ N + 3 := by
    rcases strip_perm_fin2_cases π with rfl | rfl <;> simp [and_comm]
  have hskew : stripU0Fun (x.permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * stripU0Fun x :=
    isSkewCochain_coboundary (isSkewCochain_strip0 stripPhi) x π
  rw [hskew]
  by_cases h1 : x.1 0 ≤ N + 3 ∧ x.1 1 ≤ N + 3
  · have h2 : (x.permute π).1 0 ≤ N + 3 ∧ (x.permute π).1 1 ≤ N + 3 := hiff.mpr h1
    rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim, ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
  · have h2 : ¬ ((x.permute π).1 0 ≤ N + 3 ∧ (x.permute π).1 1 ≤ N + 3) := fun h ↦ h1 (hiff.mp h)
    simp only [h1, h2, ↓reduceIte, mul_zero]

private lemma finite_support_stripVTruncFun (N : ℕ) :
    (Function.support (stripVTruncFun N)).Finite := by
  classical
  let S₀ : Finset ((ℕ × Bool) × Equiv.Perm (Fin 2)) :=
    (Finset.range (N + 4) ×ˢ Finset.univ) ×ˢ Finset.univ
  refine (S₀.image stripClique1Equiv).finite_toSet.subset fun x hx ↦ ?_
  have hbd : x.1 0 ≤ N + 3 ∧ x.1 1 ≤ N + 3 := by
    by_contra hc; exact hx (by simp [stripVTruncFun, hc])
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨stripClique1Equiv.symm x, ?_,
    stripClique1Equiv.right_inv x⟩)
  simp only [S₀, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    stripClique1Equiv_symm_fst_fst, and_true]; omega

private def stripVFun (N : ℕ) (x : OrderedClique stripComplex.graph.toSimpleGraph 1) : ℂ :=
  stripVTruncFun N x + 9 * ((-8 : ℂ)⁻¹) ^ (N + 3) * skewIndicator _ 1 (stripE1 (N + 2)) x

private def stripVSeq (N : ℕ) : WeightedL2Cochain stripComplex 1 stripComplex.hn :=
  weightedL2OfCompact stripComplex stripComplex.hn (stripVTruncFun N)
    (isSkewCochain_stripVTruncFun N) (finite_support_stripVTruncFun N) +
  (9 * ((-8 : ℂ)⁻¹) ^ (N + 3)) •
    weightedL2OfCompact stripComplex stripComplex.hn
      (skewIndicator stripComplex.graph.toSimpleGraph 1 (stripE1 (N + 2)))
      (isSkewCochain_skewIndicator _) (finite_support_skewIndicator _)

private lemma stripVSeq_mem_core (N : ℕ) :
    stripVSeq N ∈ compactSkewCore stripComplex 1 stripComplex.hn :=
  (compactSkewCore stripComplex 1 stripComplex.hn).add_mem
    (weightedL2OfCompact_mem_compactSkewCore _ _ _ _ _)
    ((compactSkewCore stripComplex 1 stripComplex.hn).smul_mem _
      (weightedL2OfCompact_mem_compactSkewCore _ _ _ _ _))

@[simp] private lemma toCochain_stripVSeq (N : ℕ) : (stripVSeq N).toCochain = stripVFun N := by
  ext x; simp [stripVSeq, stripVFun, mul_assoc]

private lemma skewIndicator_stripE1_eq_zero {N : ℕ}
    {y : OrderedClique stripComplex.graph.toSimpleGraph 1}
    (hy : y.1 0 ≤ N + 1 ∨ y.1 1 ≤ N + 1 ∨ N + 4 ≤ y.1 0 ∨ N + 4 ≤ y.1 1) :
    skewIndicator stripComplex.graph.toSimpleGraph 1 (stripE1 (N + 2)) y = 0 := by
  rw [skewIndicator_def]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  have hne : y ≠ (stripE1 (N + 2)).permute π := fun h ↦ by
    have h0 := congrArg (fun q : OrderedClique _ 1 ↦ q.1 0) h
    have h1 := congrArg (fun q : OrderedClique _ 1 ↦ q.1 1) h
    rcases strip_perm_fin2_cases π with rfl | rfl
    · simp only [OrderedClique.permute_one, stripE1_apply0] at h0
      simp only [OrderedClique.permute_one, stripE1_apply1] at h1; omega
    · simp only [OrderedClique.permute_apply, Equiv.swap_apply_left, stripE1_apply1] at h0
      simp only [OrderedClique.permute_apply, Equiv.swap_apply_right, stripE1_apply0] at h1; omega
  simp only [hne, ↓reduceIte]

private lemma codifferential_stripVFun (N : ℕ) :
    codifferential stripComplex 0 (stripVFun N) = stripCodiffUFun := by
  rw [← codifferential_stripU0Fun]
  ext v; have hv : v = stripV (v.1 0) := by ext i; fin_cases i; rfl
  rw [hv]; set j := v.1 0
  rcases le_or_gt j (N + 1) with hj | hj
  · rw [codifferential_def, codifferential_def]
    refine congrArg _ (tsum_congr fun z ↦ ?_)
    have hz_adj := (stripGraph_adj_iff j z.1).mp (z.2 0)
    have hzb : z.1 ≤ N + 3 := by omega
    have hjb : j ≤ N + 3 := by omega
    have htr : stripVTruncFun N ((stripV j).insertAt 0 z.1 z.2) =
        stripU0Fun ((stripV j).insertAt 0 z.1 z.2) := by
      change (if z.1 ≤ N + 3 ∧ j ≤ N + 3 then _ else _) = _
      simp only [hzb, hjb, and_self, ↓reduceIte]
    have hind : skewIndicator stripComplex.graph.toSimpleGraph 1 (stripE1 (N + 2))
        ((stripV j).insertAt 0 z.1 z.2) = 0 :=
      skewIndicator_stripE1_eq_zero (Or.inr (Or.inl (by simp; omega)))
    simp only [stripVFun, htr, hind, mul_zero, add_zero]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hEq | hj2
    · have hj_eq : j = N + 2 := hEq.symm
      rw [hj_eq, codiff0_stripV_add2 N, codiff0_stripV_add2 N]
      have hm0 := (strip_commonNeighbors_V_add2 N N).mpr (Or.inl rfl)
      have hm1 := (strip_commonNeighbors_V_add2 N (N + 1)).mpr (Or.inr (Or.inl rfl))
      have hm3 := (strip_commonNeighbors_V_add2 N (N + 3)).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hm4 := (strip_commonNeighbors_V_add2 N (N + 4)).mpr (Or.inr (Or.inr (Or.inr rfl)))
      have hi_N : skewIndicator _ 1 (stripE1 (N + 2)) ((stripV (N + 2)).insertAt 0 N hm0) = 0 :=
        skewIndicator_stripE1_eq_zero (Or.inl (by rw [stripV_insertAt_zero]; omega))
      have hi_N1 : skewIndicator _ 1 (stripE1 (N + 2))
          ((stripV (N + 2)).insertAt 0 (N + 1) hm1) = 0 :=
        skewIndicator_stripE1_eq_zero (Or.inl (by rw [stripV_insertAt_zero]))
      have hi_N4 : skewIndicator _ 1 (stripE1 (N + 2))
          ((stripV (N + 2)).insertAt 0 (N + 4) hm4) = 0 :=
        skewIndicator_stripE1_eq_zero (Or.inr (Or.inr (Or.inl (by rw [stripV_insertAt_zero]))))
      have hi_N3 : skewIndicator _ 1 (stripE1 (N + 2))
          ((stripV (N + 2)).insertAt 0 (N + 3) hm3) = -1 := by
        rw [show (stripV (N + 2)).insertAt 0 (N + 3) hm3 =
          (stripE1 (N + 2)).permute (Equiv.swap 0 1) from by ext i; fin_cases i <;> rfl,
          isSkewCochain_skewIndicator, skewIndicator_self]
        simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      simp only [stripVFun, stripVTruncFun, stripV_insertAt_zero, stripV_insertAt_one,
        show N ≤ N + 3 by omega, show N + 1 ≤ N + 3 by omega, show N + 2 ≤ N + 3 by omega,
        show N + 3 ≤ N + 3 by omega, show ¬ N + 4 ≤ N + 3 by omega, and_self, false_and, ↓reduceIte,
        hi_N, hi_N1, hi_N3, hi_N4, mul_zero, add_zero, mul_neg, mul_one, stripU0Fun_apply]
      have hsub1 : (4 : ℂ) ^ (N + 2) * (9 * ((-8 : ℂ)⁻¹) ^ (N + 3) * -1) -
          (8 / 7 * (4 : ℂ) ^ (N + 2)) * (((-8 : ℂ)⁻¹) ^ (N + 2) - ((-8 : ℂ)⁻¹) ^ (N + 4)) =
          ((4 : ℂ) ^ N * ((-8 : ℂ)⁻¹) ^ N) *
            (16 * (9 * (-8)⁻¹ ^ 3 * -1) - 8 / 7 * 16 * ((-8)⁻¹ ^ 2 - (-8)⁻¹ ^ 4)) := by
        rw [show (4 : ℂ) ^ (N + 2) = 16 * (4 : ℂ) ^ N by ring,
          show ((-8 : ℂ)⁻¹) ^ (N + 3) = (-8 : ℂ)⁻¹ ^ 3 * ((-8 : ℂ)⁻¹) ^ N by ring,
          show ((-8 : ℂ)⁻¹) ^ (N + 2) = (-8 : ℂ)⁻¹ ^ 2 * ((-8 : ℂ)⁻¹) ^ N by ring,
          show ((-8 : ℂ)⁻¹) ^ (N + 4) = (-8 : ℂ)⁻¹ ^ 4 * ((-8 : ℂ)⁻¹) ^ N by ring]
        ring
      have hnum : (16 : ℂ) * (9 * (-8)⁻¹ ^ 3 * -1) -
          8 / 7 * 16 * ((-8)⁻¹ ^ 2 - (-8)⁻¹ ^ 4) = 0 := by norm_num
      have hc : (4 : ℂ) ^ (N + 2) * (9 * ((-8 : ℂ)⁻¹) ^ (N + 3) * -1) -
          ((8 : ℂ) / 7 * (4 : ℂ) ^ (N + 2)) *
            (((-8 : ℂ)⁻¹) ^ (N + 2) - ((-8 : ℂ)⁻¹) ^ (N + 4)) = 0 := by
        rw [hsub1, hnum, mul_zero]
      linear_combination (8 : ℂ) ^ (N + 2) * hc
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj2) with hEq2 | hj3
      · have hj_eq : j = N + 3 := hEq2.symm
        rw [hj_eq, codiff0_stripV_add2 (N + 1), codiff0_stripV_add2 (N + 1)]
        have hm1 := (strip_commonNeighbors_V_add2 (N + 1) (N + 1)).mpr (Or.inl rfl)
        have hm2 := (strip_commonNeighbors_V_add2 (N + 1) (N + 2)).mpr (Or.inr (Or.inl rfl))
        have hm4 := (strip_commonNeighbors_V_add2 (N + 1) (N + 4)).mpr
          (Or.inr (Or.inr (Or.inl rfl)))
        have hm5 := (strip_commonNeighbors_V_add2 (N + 1) (N + 5)).mpr
          (Or.inr (Or.inr (Or.inr rfl)))
        have hi1 : skewIndicator _ 1 (stripE1 (N + 2))
            ((stripV (N + 3)).insertAt 0 (N + 1) hm1) = 0 :=
          skewIndicator_stripE1_eq_zero (Or.inl (by rw [stripV_insertAt_zero]))
        have hi4 : skewIndicator _ 1 (stripE1 (N + 2))
            ((stripV (N + 3)).insertAt 0 (N + 4) hm4) = 0 :=
          skewIndicator_stripE1_eq_zero (Or.inr (Or.inr (Or.inl (by rw [stripV_insertAt_zero]))))
        have hi5 : skewIndicator _ 1 (stripE1 (N + 2))
            ((stripV (N + 3)).insertAt 0 (N + 5) hm5) = 0 :=
          skewIndicator_stripE1_eq_zero
            (Or.inr (Or.inr (Or.inl (by rw [stripV_insertAt_zero]; omega))))
        have hi2 : skewIndicator _ 1 (stripE1 (N + 2))
            ((stripV (N + 3)).insertAt 0 (N + 2) hm2) = 1 := by
          rw [show (stripV (N + 3)).insertAt 0 (N + 2) hm2 = stripE1 (N + 2) from
            by ext i; fin_cases i <;> rfl, skewIndicator_self]
        simp only [stripVFun, stripVTruncFun, stripV_insertAt_zero, stripV_insertAt_one,
          show N + 1 ≤ N + 3 by omega, show N + 2 ≤ N + 3 by omega, show N + 3 ≤ N + 3 by omega,
          show ¬ N + 4 ≤ N + 3 by omega, show ¬ N + 5 ≤ N + 3 by omega, and_self, false_and,
          ↓reduceIte, hi1, hi2, hi4, hi5, mul_zero, add_zero, mul_one, stripU0Fun_apply]
        have hsub2 : (4 : ℂ) ^ (N + 1 + 1) * (9 * ((-8 : ℂ)⁻¹) ^ (N + 3)) -
            ((4 : ℂ) ^ (N + 1 + 2) * (((-8 : ℂ)⁻¹) ^ (N + 3) - ((-8 : ℂ)⁻¹) ^ (N + 4)) +
              (8 / 7 * (4 : ℂ) ^ (N + 1 + 2)) *
                (((-8 : ℂ)⁻¹) ^ (N + 3) - ((-8 : ℂ)⁻¹) ^ (N + 5))) =
            ((4 : ℂ) ^ N * ((-8 : ℂ)⁻¹) ^ N) *
              (16 * (9 * (-8)⁻¹ ^ 3) - (64 * ((-8)⁻¹ ^ 3 - (-8)⁻¹ ^ 4) +
                (8 / 7 * 64) * ((-8)⁻¹ ^ 3 - (-8)⁻¹ ^ 5))) := by
          rw [show (4 : ℂ) ^ (N + 1 + 1) = 16 * (4 : ℂ) ^ N by ring,
            show (4 : ℂ) ^ (N + 1 + 2) = 64 * (4 : ℂ) ^ N by ring,
            show ((-8 : ℂ)⁻¹) ^ (N + 3) = (-8 : ℂ)⁻¹ ^ 3 * ((-8 : ℂ)⁻¹) ^ N by ring,
            show ((-8 : ℂ)⁻¹) ^ (N + 4) = (-8 : ℂ)⁻¹ ^ 4 * ((-8 : ℂ)⁻¹) ^ N by ring,
            show ((-8 : ℂ)⁻¹) ^ (N + 5) = (-8 : ℂ)⁻¹ ^ 5 * ((-8 : ℂ)⁻¹) ^ N by ring]
          ring
        have hnum : (16 : ℂ) * (9 * (-8)⁻¹ ^ 3) - (64 * ((-8)⁻¹ ^ 3 - (-8)⁻¹ ^ 4) +
            (8 / 7 * 64) * ((-8)⁻¹ ^ 3 - (-8)⁻¹ ^ 5)) = 0 := by norm_num
        have hc : (4 : ℂ) ^ (N + 1 + 1) * (9 * ((-8 : ℂ)⁻¹) ^ (N + 3)) -
            ((4 : ℂ) ^ (N + 1 + 2) * (((-8 : ℂ)⁻¹) ^ (N + 3) - ((-8 : ℂ)⁻¹) ^ (N + 4)) +
              (8 / 7 * (4 : ℂ) ^ (N + 1 + 2)) *
                (((-8 : ℂ)⁻¹) ^ (N + 3) - ((-8 : ℂ)⁻¹) ^ (N + 5))) = 0 := by
          rw [hsub2, hnum, mul_zero]
        linear_combination (8 : ℂ) ^ (N + 3) * hc
      · rw [codifferential_stripU0Fun, codifferential_def]
        have hrhs : stripCodiffUFun (stripV j) = 0 :=
          stripCodiffUFun_of_ne (by simp; omega) (by simp; omega)
        rw [hrhs, mul_eq_zero]; right
        have hzero : ∀ z : {z // z ∈ commonNeighbors stripComplex.graph.toSimpleGraph (stripV j)},
            (stripComplex.weightOnClique ((stripV j).insertAt 0 z.1 z.2) : ℂ) *
              stripVFun N ((stripV j).insertAt 0 z.1 z.2) = 0 := fun ⟨z, hz⟩ ↦ by
          have htr : stripVTruncFun N ((stripV j).insertAt 0 z hz) = 0 := by
            simp [stripVTruncFun, show ¬ j ≤ N + 3 by omega]
          have hind : skewIndicator _ 1 (stripE1 (N + 2)) ((stripV j).insertAt 0 z hz) = 0 :=
            skewIndicator_stripE1_eq_zero (Or.inr (Or.inr (Or.inr (by simp; omega))))
          simp [stripVFun, htr, hind]
        simp_rw [hzero, tsum_zero]

private lemma tendsto_stripVSeq : Tendsto stripVSeq atTop (nhds stripU) := by
  let tseq : ℕ → WeightedL2Cochain stripComplex 1 stripComplex.hn := fun N ↦
    weightedL2OfCompact stripComplex stripComplex.hn (stripVTruncFun N)
      (isSkewCochain_stripVTruncFun N) (finite_support_stripVTruncFun N)
  have ht : Tendsto tseq atTop (nhds stripU) := by
    refine tendsto_stripL2_of_bound tseq (fun x ↦ ⟨max (x.1 0) (x.1 1), fun N hN ↦ ?_⟩)
      fun N x ↦ ?_
    · simp [tseq, stripVTruncFun, show x.1 0 ≤ N + 3 by omega, show x.1 1 ≤ N + 3 by omega]
    · simp only [tseq, toCochain_weightedL2OfCompact, toCochain_stripU,
        stripVTruncFun, stripU0Fun_apply]
      split_ifs
      · simp only [sub_self, norm_zero]; positivity
      · simpa only [zero_sub, norm_neg] using
          norm_sub_le (((-8 : ℂ)⁻¹) ^ (x.1 1)) (((-8 : ℂ)⁻¹) ^ (x.1 0))
  let cseq : ℕ → WeightedL2Cochain stripComplex 1 stripComplex.hn := fun N ↦
    (9 * ((-8 : ℂ)⁻¹) ^ (N + 3)) •
      weightedL2OfCompact stripComplex stripComplex.hn
        (skewIndicator stripComplex.graph.toSimpleGraph 1 (stripE1 (N + 2)))
        (isSkewCochain_skewIndicator _) (finite_support_skewIndicator _)
  have hc : Tendsto cseq atTop (nhds 0) := by
    classical
    rw [tendsto_iff_norm_sub_tendsto_zero]
    suffices hsq : Tendsto (fun N ↦ ‖cseq N‖ ^ 2) atTop (nhds 0) by
      have hnorm : (fun N ↦ ‖cseq N - 0‖) = fun N ↦ √(‖cseq N‖ ^ 2) :=
        funext fun N ↦ by rw [sub_zero, Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm]; simpa [Real.sqrt_zero] using hsq.sqrt
    have hbd : ∀ N, ‖cseq N‖ ^ 2 = (81 / 64 : ℝ) * (16 : ℝ)⁻¹ ^ (N + 2) := fun N ↦ by
      rw [weightedL2_norm_sq_eq_tsum (cseq N), show (Nat.factorial (1 + 1) : ℝ)⁻¹ = (2 : ℝ)⁻¹ by
        norm_num]
      let e₁ := stripE1 (N + 2)
      let e₂ := (stripE1 (N + 2)).permute (Equiv.swap 0 1)
      have hne : e₁ ≠ e₂ := fun h ↦ by
        have h0_eq := congrArg (fun q : OrderedClique stripComplex.graph.toSimpleGraph 1 ↦ q.1 0) h
        have h0 : e₁.1 0 = N + 2 := rfl
        have h0' : e₂.1 0 = N + 3 := rfl
        rw [h0, h0'] at h0_eq; omega
      rw [tsum_eq_sum (s := ({e₁, e₂} : Finset _)) fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hsi : skewIndicator _ 1 (stripE1 (N + 2)) x = 0 := by
          rw [skewIndicator_def]; refine Finset.sum_eq_zero fun π _ ↦ ?_
          have hne' : x ≠ (stripE1 (N + 2)).permute π := fun h ↦ by
            rcases strip_perm_fin2_cases π with rfl | rfl
            · exact absurd (by simpa [e₁] using h) hx.1
            · exact absurd h hx.2
          simp only [hne', ↓reduceIte]
        simp [cseq, hsi], Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
      have hpow : ((8 : ℝ)⁻¹ ^ (N + 3)) ^ 2 = (64 : ℝ)⁻¹ ^ (N + 3) := by
        rw [← pow_mul, mul_comm (N + 3) 2, pow_mul]; norm_num
      have hval1 : ‖(cseq N).toCochain e₁‖ ^ 2 = (81 : ℝ) * (64 : ℝ)⁻¹ ^ (N + 3) := by
        simp only [cseq, WeightedL2Cochain.toCochain_smul, toCochain_weightedL2OfCompact, e₁,
          skewIndicator_self, mul_one, norm_mul, norm_pow, norm_inv, norm_neg, Complex.norm_ofNat,
          mul_pow]
        linarith [hpow]
      have hval2 : ‖(cseq N).toCochain e₂‖ ^ 2 = (81 : ℝ) * (64 : ℝ)⁻¹ ^ (N + 3) := by
        have hsi : skewIndicator _ 1 (stripE1 (N + 2)) e₂ = -1 := by
          rw [show e₂ = (stripE1 (N + 2)).permute (Equiv.swap 0 1) from rfl,
            isSkewCochain_skewIndicator, skewIndicator_self]
          simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
        simp only [cseq, WeightedL2Cochain.toCochain_smul, toCochain_weightedL2OfCompact, hsi,
          mul_neg, mul_one, norm_neg, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, mul_pow]
        linarith [hpow]
      have hw1 : stripComplex.weightOnClique e₁ = (4 : ℝ) ^ (N + 2) := stripWeight_E1_succ (N + 1)
      have hw2 : stripComplex.weightOnClique e₂ = (4 : ℝ) ^ (N + 2) := by
        rw [stripComplex.weightOnClique_permute, stripWeight_E1_succ (N + 1)]
      rw [hval1, hval2, hw1, hw2, pow_succ (64 : ℝ)⁻¹ (N + 2)]
      have hmul : (4 : ℝ) ^ (N + 2) * (64 : ℝ)⁻¹ ^ (N + 2) = (16 : ℝ)⁻¹ ^ (N + 2) := by
        rw [← mul_pow]; norm_num
      linear_combination 81 / 64 * hmul
    simp_rw [hbd]
    have h16 : Tendsto (fun N : ℕ ↦ (16 : ℝ)⁻¹ ^ (N + 2)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (16 : ℝ)⁻¹ < 1)).comp
        (tendsto_add_atTop_nat 2)
    simpa using h16.const_mul (81 / 64 : ℝ)
  have hdef : stripVSeq = fun N ↦ tseq N + cseq N := rfl
  rw [hdef]; simpa only [add_zero] using ht.add hc

private lemma coboundary_stripG0_add_codiff_stripG2
    (e : OrderedClique stripComplex.graph.toSimpleGraph 1) :
    coboundary stripComplex.graph.toSimpleGraph 0 stripG0Fun e +
      codifferential stripComplex 1 stripG2Fun e = 0 := by
  have hskew : IsSkewCochain stripComplex.graph.toSimpleGraph 1
      (fun x ↦ coboundary stripComplex.graph.toSimpleGraph 0 stripG0Fun x +
        codifferential stripComplex 1 stripG2Fun x) := fun x π ↦ by
    have h1 := isSkewCochain_coboundary (isSkewCochain_strip0 stripG0Fun) x π
    have h2 := isSkewCochain_codifferential (S := stripComplex) (k := 1) isSkewCochain_stripG2Fun
      x π
    dsimp only at h1 h2 ⊢; rw [h1, h2]; ring
  suffices hpos : (∀ j, coboundary _ 0 stripG0Fun (stripE1 j) +
      codifferential stripComplex 1 stripG2Fun (stripE1 j) = 0) ∧
      (∀ j, coboundary _ 0 stripG0Fun (stripE2 j) +
        codifferential stripComplex 1 stripG2Fun (stripE2 j) = 0) by
    rcases strip_clique1_min_cases e with ⟨_, h | h⟩ | ⟨_, h | h⟩
    · rw [h]; exact hpos.1 _
    · rw [h]; exact hpos.2 _
    · rw [h]; exact (hskew (stripE1 (e.1 1)) (Equiv.swap 0 1)).trans (by simp [hpos.1])
    · rw [h]; exact (hskew (stripE2 (e.1 1)) (Equiv.swap 0 1)).trans (by simp [hpos.2])
  let πcyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hsign_cyc : ((Equiv.Perm.sign πcyc : ℤ) : ℂ) = 1 := by
    simp [πcyc, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
  have hsign_swap : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℂ) = -1 := by
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  have hstep : ∀ j : ℕ, ((4 : ℂ) ^ j)⁻¹ * (128 : ℂ) ^ j * ((-16 : ℂ)⁻¹) ^ j = (-2 : ℂ) ^ j :=
    fun j ↦ by
      rw [← inv_pow, ← mul_pow, ← mul_pow, show (4 : ℂ)⁻¹ * 128 * (-16 : ℂ)⁻¹ = -2 by norm_num]
  constructor
  · intro j; cases j with
    | zero =>
      have h2 := (strip_commonNeighbors_E1_zero 2).mpr rfl
      rw [codifferential_def,
        strip_tsum_sub_1 _ h2 fun z ↦ (strip_commonNeighbors_E1_zero z.1).mp z.2]
      have hins : (stripE1 0).insertAt 0 2 h2 = (stripT 0).permute πcyc := by
        ext i; fin_cases i <;> rfl
      have hcb : coboundary _ 0 stripG0Fun (stripE1 0) = -3 := by
        rw [coboundary_def, Fin.sum_univ_two]; simp [stripG0Fun_apply]; norm_num
      rw [hcb, hins, stripComplex.weightOnClique_permute, stripWeight_T, stripWeight_E1_zero,
        isSkewCochain_stripG2Fun, hsign_cyc, stripG2Fun_stripT]; norm_num
    | succ j =>
      have hj0 := (strip_commonNeighbors_E1_succ j j).mpr (Or.inl rfl)
      have hj3 := (strip_commonNeighbors_E1_succ j (j + 3)).mpr (Or.inr rfl)
      rw [codifferential_def, strip_tsum_sub_2 _ (by omega) hj0 hj3
        fun z ↦ (strip_commonNeighbors_E1_succ j z.1).mp z.2]
      have hins0 : (stripE1 (j + 1)).insertAt 0 j hj0 = stripT j := by
        ext i; fin_cases i <;> rfl
      have hins3 : (stripE1 (j + 1)).insertAt 0 (j + 3) hj3 = (stripT (j + 1)).permute πcyc := by
        ext i; fin_cases i <;> rfl
      have hcb : coboundary _ 0 stripG0Fun (stripE1 (j + 1)) = 6 * (-2 : ℂ) ^ j := by
        rw [coboundary_def, Fin.sum_univ_two]; simp [stripG0Fun_apply, pow_succ]; ring
      rw [hcb, hins0, hins3, stripComplex.weightOnClique_permute, stripWeight_T, stripWeight_T,
        stripWeight_E1_succ, isSkewCochain_stripG2Fun, hsign_cyc, stripG2Fun_stripT,
        stripG2Fun_stripT]
      push_cast
      rw [pow_succ (4 : ℂ) j, pow_succ (128 : ℂ) j, pow_succ ((-16 : ℂ)⁻¹) j, mul_inv]
      linear_combination (-6 : ℂ) * hstep j
  · intro j
    have hj1 := (strip_commonNeighbors_E2 j (j + 1)).mpr rfl
    rw [codifferential_def, strip_tsum_sub_1 _ hj1 fun z ↦ (strip_commonNeighbors_E2 j z.1).mp z.2]
    have hins : (stripE2 j).insertAt 0 (j + 1) hj1 = (stripT j).permute (Equiv.swap 0 1) := by
      ext i; fin_cases i <;> rfl
    have hcb : coboundary _ 0 stripG0Fun (stripE2 j) = 3 * (-2 : ℂ) ^ j := by
      rw [coboundary_def, Fin.sum_univ_two]; simp [stripG0Fun_apply, pow_succ]; ring
    rw [hcb, hins, stripComplex.weightOnClique_permute, stripWeight_T, stripWeight_E2,
      isSkewCochain_stripG2Fun, hsign_swap, stripG2Fun_stripT]; push_cast
    rw [mul_inv]; linear_combination (-3 : ℂ) * hstep j

private lemma strip_greens_identity (x : compactSkewCore stripComplex 1 stripComplex.hn) :
    ⟪stripG0, codifferentialWeighted stripComplex 0 (Nat.zero_le 2) x.1 x.2⟫_ℂ +
      ⟪stripG2, coboundaryWeighted stripComplex 1 strip_one_lt_two
        isLocallyFinite_stripComplex.hasFiniteUpDegrees x.1 x.2⟫_ℂ = 0 := by
  classical
  have hxfin : (Function.support x.1.toCochain).Finite := mem_compactSkewCore_iff.mp x.2
  let S₀ : Finset (OrderedClique stripComplex.graph.toSimpleGraph 1) := hxfin.toFinset
  let M : ℕ := S₀.sup fun e ↦ max (e.1 0) (e.1 1)
  have hx0 : ∀ e ∉ S₀, x.1.toCochain e = 0 := fun e he ↦ by
    by_contra hc; exact he (hxfin.mem_toFinset.mpr hc)
  have hM : ∀ e : OrderedClique stripComplex.graph.toSimpleGraph 1,
      x.1.toCochain e ≠ 0 → e.1 0 ≤ M ∧ e.1 1 ≤ M := fun e he ↦ by
    have hle := Finset.le_sup (f := fun e : OrderedClique _ 1 ↦ max (e.1 0) (e.1 1))
      (hxfin.mem_toFinset.mpr he)
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  let g₂ : OrderedClique stripComplex.graph.toSimpleGraph 2 → ℂ :=
    fun t ↦ if ∀ i : Fin 3, t.1 i ≤ M + 2 then stripG2Fun t else 0
  have hg₂_skew : IsSkewCochain stripComplex.graph.toSimpleGraph 2 g₂ := fun t π ↦ by
    simp only [g₂]
    have hiff : (∀ i : Fin 3, (t.permute π).1 i ≤ M + 2) ↔ ∀ i : Fin 3, t.1 i ≤ M + 2 :=
      ⟨fun h i ↦ by simpa using h (π.symm i), fun h i ↦ h (π i)⟩
    rw [isSkewCochain_stripG2Fun]
    by_cases h1 : ∀ i : Fin 3, t.1 i ≤ M + 2
    · have h2 : ∀ i : Fin 3, (t.permute π).1 i ≤ M + 2 := hiff.mpr h1
      rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim, ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
    · have h2 : ¬ ∀ i : Fin 3, (t.permute π).1 i ≤ M + 2 := fun h ↦ h1 (hiff.mp h)
      simp only [h1, h2, ↓reduceIte, mul_zero]
  have hg₂_fin : (Function.support g₂).Finite := by
    let T₀ : Finset (ℕ × Equiv.Perm (Fin 3)) := Finset.range (M + 3) ×ˢ Finset.univ
    refine (T₀.image stripClique2Equiv).finite_toSet.subset fun t ht ↦ ?_
    have hbd : ∀ i : Fin 3, t.1 i ≤ M + 2 := by by_contra hc; exact ht (by simp [g₂, hc])
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨stripClique2Equiv.symm t, ?_,
      stripClique2Equiv.right_inv t⟩)
    simp only [T₀, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      stripClique2Equiv_symm_fst, and_true]
    exact lt_of_le_of_lt (stripMin3_le_zero t.1) (Nat.lt_succ_of_le (hbd 0))
  have h1 : ⟪stripG0, codifferentialWeighted stripComplex 0 (Nat.zero_le 2) x.1 x.2⟫_ℂ =
      (((1 + 1).factorial : ℝ)⁻¹ : ℂ) * ∑' e : OrderedClique stripComplex.graph.toSimpleGraph 1,
        (stripComplex.weightOnClique e : ℂ) *
          star (coboundary stripComplex.graph.toSimpleGraph 0 stripG0Fun e) * x.1.toCochain e := by
    rw [weightedL2_inner_eq_tsum, toCochain_codifferentialWeighted, toCochain_stripG0]
    exact (tsum_inner_coboundary_eq_codifferential (Nat.zero_le 2) stripG0Fun
      (isSkewCochain_toCochain x.1) hxfin).symm
  have h2_eq : ⟪stripG2, coboundaryWeighted stripComplex 1 strip_one_lt_two
        isLocallyFinite_stripComplex.hasFiniteUpDegrees x.1 x.2⟫_ℂ =
      (((1 + 1).factorial : ℝ)⁻¹ : ℂ) * ∑' e : OrderedClique stripComplex.graph.toSimpleGraph 1,
        (stripComplex.weightOnClique e : ℂ) *
          star (codifferential stripComplex 1 stripG2Fun e) * x.1.toCochain e := by
    have hsupp_dx : (Function.support (coboundary stripComplex.graph.toSimpleGraph 1
        x.1.toCochain)).Finite := by
      have hm := mem_compactSkewCore_iff.mp (coboundaryWeighted_mem_compactSkewCore
        isLocallyFinite_stripComplex strip_one_lt_two x.2)
      rwa [toCochain_coboundaryWeighted] at hm
    have hdx0 : ∀ t ∉ hsupp_dx.toFinset, coboundary stripComplex.graph.toSimpleGraph 1
        x.1.toCochain t = 0 := fun t ht ↦ by
      by_contra hc; exact ht (hsupp_dx.mem_toFinset.mpr hc)
    have hmatch_t : ∀ t : OrderedClique stripComplex.graph.toSimpleGraph 2,
        coboundary stripComplex.graph.toSimpleGraph 1 x.1.toCochain t ≠ 0 →
        ∀ i : Fin 3, t.1 i ≤ M + 2 := fun t ht i ↦ by
      rw [coboundary_def] at ht
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      have hm := hM (t.face j) (right_ne_zero_of_mul hj)
      have hadj : ∀ a b : Fin 3, t.1 b ≤ M → t.1 a ≤ M + 2 := fun a b hb ↦ by
        by_cases hab : a = b
        · subst hab; omega
        · have h := (stripGraph_adj_iff (t.1 a) (t.1 b)).mp (t.adj hab); omega
      fin_cases j <;> [exact hadj i 1 hm.1; exact hadj i 0 hm.1; exact hadj i 0 hm.1]
    have hstar_lhs : star (⟪stripG2, coboundaryWeighted stripComplex 1 strip_one_lt_two
        isLocallyFinite_stripComplex.hasFiniteUpDegrees x.1 x.2⟫_ℂ) =
        (((1 + 2).factorial : ℝ)⁻¹ : ℂ) * ∑' t : OrderedClique stripComplex.graph.toSimpleGraph 2,
          (stripComplex.weightOnClique t : ℂ) *
            star (coboundary stripComplex.graph.toSimpleGraph 1 x.1.toCochain t) * g₂ t := by
      rw [weightedL2_inner_eq_tsum, toCochain_coboundaryWeighted, toCochain_stripG2,
        tsum_eq_sum (s := hsupp_dx.toFinset) fun t ht ↦ by simp [hdx0 t ht],
        tsum_eq_sum (s := hsupp_dx.toFinset) fun t ht ↦ by simp [hdx0 t ht]]
      simp only [map_mul, map_sum, Complex.star_def, starRingEnd_self_apply, ← Complex.ofReal_inv,
        Complex.conj_ofReal]
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hg2 : g₂ t = stripG2Fun t := by
        dsimp only [g₂]; split_ifs with hc
        · rfl
        · exact absurd (hmatch_t t (hsupp_dx.mem_toFinset.mp ht)) hc
      rw [hg2]; ring
    have hstar_rhs : star ((((1 + 1).factorial : ℝ)⁻¹ : ℂ) *
        ∑' e : OrderedClique stripComplex.graph.toSimpleGraph 1,
          (stripComplex.weightOnClique e : ℂ) *
            star (codifferential stripComplex 1 stripG2Fun e) * x.1.toCochain e) =
        (((1 + 1).factorial : ℝ)⁻¹ : ℂ) *
          ∑' e : OrderedClique stripComplex.graph.toSimpleGraph 1,
            (stripComplex.weightOnClique e : ℂ) * star (x.1.toCochain e) *
              codifferential stripComplex 1 g₂ e := by
      rw [tsum_eq_sum (s := S₀) fun e he ↦ by simp [hx0 e he],
        tsum_eq_sum (s := S₀) fun e he ↦ by simp [hx0 e he]]
      simp only [map_mul, map_sum, Complex.star_def, starRingEnd_self_apply, ← Complex.ofReal_inv,
        Complex.conj_ofReal]
      congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_
      have hce :
          codifferential stripComplex 1 g₂ e = codifferential stripComplex 1 stripG2Fun e := by
        rw [codifferential_def, codifferential_def]
        refine congrArg _ (tsum_congr fun ⟨z, hz⟩ ↦ ?_)
        have hbd_e := hM e (hxfin.mem_toFinset.mp he)
        have hz0 := (stripGraph_adj_iff (e.1 0) z).mp (hz 0)
        have hall : ∀ i : Fin 3, (e.insertAt 0 z hz).1 i ≤ M + 2 := fun i ↦ by
          fin_cases i
          · exact show z ≤ M + 2 by omega
          · exact show e.1 0 ≤ M + 2 by omega
          · exact show e.1 1 ≤ M + 2 by omega
        have hg2 : g₂ (e.insertAt 0 z hz) = stripG2Fun (e.insertAt 0 z hz) := by
          dsimp only [g₂]; split_ifs with hc
          · rfl
          · exact (hc hall).elim
        rw [hg2]
      rw [hce]; ring
    have hadj := tsum_inner_coboundary_eq_codifferential (S := stripComplex) (k := 1)
      stripComplex.hn x.1.toCochain hg₂_skew hg₂_fin
    exact star_injective (hstar_lhs.trans (hadj.trans hstar_rhs.symm))
  have hs1 : Summable fun e : OrderedClique stripComplex.graph.toSimpleGraph 1 ↦
      (stripComplex.weightOnClique e : ℂ) *
        star (coboundary stripComplex.graph.toSimpleGraph 0 stripG0Fun e) * x.1.toCochain e :=
    summable_of_ne_finset_zero (s := S₀) fun e he ↦ by simp [hx0 e he]
  have hs2 : Summable fun e : OrderedClique stripComplex.graph.toSimpleGraph 1 ↦
      (stripComplex.weightOnClique e : ℂ) *
        star (codifferential stripComplex 1 stripG2Fun e) * x.1.toCochain e :=
    summable_of_ne_finset_zero (s := S₀) fun e he ↦ by simp [hx0 e he]
  rw [h1, h2_eq, ← mul_add, ← hs1.tsum_add hs2]
  have hzero : ∀ e : OrderedClique stripComplex.graph.toSimpleGraph 1,
      (stripComplex.weightOnClique e : ℂ) *
          star (coboundary stripComplex.graph.toSimpleGraph 0 stripG0Fun e) * x.1.toCochain e +
        (stripComplex.weightOnClique e : ℂ) *
          star (codifferential stripComplex 1 stripG2Fun e) * x.1.toCochain e = 0 := fun e ↦ by
    have hsum_e := coboundary_stripG0_add_codiff_stripG2 e
    calc _ = (stripComplex.weightOnClique e : ℂ) *
            star (coboundary stripComplex.graph.toSimpleGraph 0 stripG0Fun e +
              codifferential stripComplex 1 stripG2Fun e) * x.1.toCochain e := by
          rw [star_add]; ring
      _ = 0 := by rw [hsum_e, star_zero, mul_zero, zero_mul]
  simp_rw [hzero, tsum_zero, mul_zero]

private lemma inner_stripG0_stripCodiffU : ⟪stripG0, stripCodiffU⟫_ℂ = (405 : ℂ) / 56 := by
  classical
  rw [weightedL2_inner_eq_tsum, toCochain_stripG0, toCochain_stripCodiffU]
  simp only [zero_add, Nat.factorial_one, Nat.cast_one]
  have hne : stripV 0 ≠ stripV 1 := fun h ↦ by
    have := congrArg (fun q : OrderedClique _ 0 ↦ q.1 0) h
    simp only [stripV_apply] at this; exact absurd this (by decide)
  rw [tsum_eq_sum (s := ({stripV 0, stripV 1} : Finset _)) fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have hne0 : v.1 0 ≠ 0 := fun h ↦ hv.1 (by ext i; fin_cases i; exact h)
    have hne1 : v.1 0 ≠ 1 := fun h ↦ hv.2 (by ext i; fin_cases i; exact h)
    simp only [stripCodiffUFun_of_ne hne0 hne1, mul_zero],
    Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  have hw0 : stripComplex.weightOnClique (stripV 0) = 1 := by simp
  have hw1 : stripComplex.weightOnClique (stripV 1) = (8 : ℝ)⁻¹ := by simp
  rw [hw0, hw1]
  simp only [stripG0Fun_apply, stripCodiffUFun_zero, stripCodiffUFun_one, stripV_apply]
  norm_num

private lemma mem_closure_graph_of_tendsto {E F : Type*} [NormedAddCommGroup E] [Module ℂ E]
    [ContinuousSMul ℂ E] [NormedAddCommGroup F] [Module ℂ F] [ContinuousSMul ℂ F]
    (T : E →ₗ.[ℂ] F) (hT : T.IsClosable) {u : ℕ → E} {x : E} {y : F}
    (hu : ∀ j, u j ∈ T.domain) (hx : Tendsto u atTop (nhds x))
    (hy : Tendsto (fun j ↦ T ⟨u j, hu j⟩) atTop (nhds y)) : (x, y) ∈ T.closure.graph := by
  rw [← SetLike.mem_coe, ← hT.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
  exact isClosed_closure.mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall fun j ↦ subset_closure ((LinearPMap.mem_graph_iff _).mpr
      ⟨⟨u j, hu j⟩, rfl, rfl⟩))

private lemma closure_apply_eq_of_mem_graph {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (T : E →ₗ.[ℂ] F) {x : E} {y₁ y₂ : F}
    (h₁ : (x, y₁) ∈ T.graph) (h₂ : (x, y₂) ∈ T.graph) : y₁ = y₂ := by
  obtain ⟨z₁, hz₁, heq₁⟩ := (LinearPMap.mem_graph_iff _).mp h₁
  obtain ⟨z₂, hz₂, heq₂⟩ := (LinearPMap.mem_graph_iff _).mp h₂
  dsimp only at hz₁ heq₁ hz₂ heq₂
  rw [← heq₁, ← heq₂]; exact congrArg T (Subtype.ext (hz₁.trans hz₂.symm))

private lemma mem_friedrichsExtension_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H)
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hnn : T.IsNonnegative)
    {u : ℕ → H} {x y : H} (hu : ∀ N, u N ∈ T.domain) (hx : Tendsto u atTop (nhds x))
    (hy : Tendsto (fun N ↦ T ⟨u N, hu N⟩) atTop (nhds y)) :
    x ∈ (T.friedrichsExtension hsym hnn).domain := by
  have hle := LinearPMap.le_friedrichsExtension T hd hsym hnn
  have hclosed := (LinearPMap.isSelfAdjoint_friedrichsExtension T hd hsym hnn).isClosed
  have hmem : ∀ N, u N ∈ (T.friedrichsExtension hsym hnn).domain := fun N ↦ hle.1 (hu N)
  have hlim : Tendsto (fun N ↦ T.friedrichsExtension hsym hnn ⟨u N, hmem N⟩) atTop (nhds y) :=
    hy.congr fun N ↦ hle.2 (x := ⟨u N, hu N⟩) (y := ⟨u N, hmem N⟩) rfl
  exact (hclosed.mem_domain_of_tendsto hmem hx hlim).1

/-- **Erratum witness (`rem:4-7-forms`)**: on the locally finite `2`-dimensional weighted flag
complex `stripComplex`, the element `stripU` lies in
`D((\mathbf{L}_1^-)^{\mathrm{F}}) ∩ D((\mathbf{L}_1^+)^{\mathrm{F}})` while lying outside
`D[\mathfrak{q}_1]`, and hence outside `D(\Delta_1^{\mathrm{F}})`. -/
theorem stripComplex_domain_inter_counterexample :
    ∃ u : WeightedL2Cochain stripComplex 1 stripComplex.hn,
      u ∈ (downBlockFriedrichs stripComplex 1 stripComplex.hn
        isLocallyFinite_stripComplex.hasFiniteUpDegrees).domain ∧
      u ∈ (upBlockFriedrichs stripComplex 1 stripComplex.hn
        isLocallyFinite_stripComplex.hasFiniteUpDegrees).domain ∧
      u ∉ Set.range (hodgeBlockFormEmbed stripComplex 1 stripComplex.hn
        isLocallyFinite_stripComplex.hasFiniteUpDegrees) ∧
      u ∉ (hodgeBlockFriedrichs stripComplex 1 stripComplex.hn
        isLocallyFinite_stripComplex.hasFiniteUpDegrees).domain := by
  have hdeg := isLocallyFinite_stripComplex.hasFiniteUpDegrees
  have hdn_mem : stripU ∈ (downBlockFriedrichs stripComplex 1 stripComplex.hn hdeg).domain := by
    let y_dn := coboundaryWeighted stripComplex 0 stripComplex.hn hdeg stripCodiffU
      stripCodiffU_mem_core
    have hval : ∀ N, downBlockOp stripComplex 1 stripComplex.hn isLocallyFinite_stripComplex
        ⟨stripVSeq N, stripVSeq_mem_core N⟩ = y_dn := fun N ↦ by
      rw [downBlockOp_apply, downBlockCoreLM_succ_apply]
      have hcd : codifferentialWeighted stripComplex 0 (Nat.zero_le 2) (stripVSeq N)
          (stripVSeq_mem_core N) = stripCodiffU := by
        apply WeightedL2Cochain.toCochain_injective
        rw [toCochain_codifferentialWeighted, toCochain_stripVSeq, codifferential_stripVFun,
          toCochain_stripCodiffU]
      apply WeightedL2Cochain.toCochain_injective
      rw [toCochain_coboundaryWeighted, toCochain_coboundaryWeighted, hcd]
    rw [← friedrichsExtension_downBlockOp_eq stripComplex 1 stripComplex.hn
      isLocallyFinite_stripComplex]
    refine mem_friedrichsExtension_of_tendsto
      (downBlockOp stripComplex 1 stripComplex.hn isLocallyFinite_stripComplex)
      (by rw [downBlockOp_domain]; exact dense_compactSkewCore stripComplex 1 stripComplex.hn)
      (downBlockOp_isFormalAdjoint _ _ _ _) (downBlockOp_isNonnegative _ _ _ _)
      stripVSeq_mem_core tendsto_stripVSeq
      (tendsto_const_nhds.congr fun N ↦ (hval N).symm)
  have hup_mem : stripU ∈ (upBlockFriedrichs stripComplex 1 stripComplex.hn hdeg).domain := by
    rw [← friedrichsExtension_upBlockOp_eq stripComplex 1 stripComplex.hn
      isLocallyFinite_stripComplex]
    refine mem_friedrichsExtension_of_tendsto
      (upBlockOp stripComplex 1 stripComplex.hn isLocallyFinite_stripComplex)
      (by rw [upBlockOp_domain]; exact dense_compactSkewCore stripComplex 1 stripComplex.hn)
      (upBlockOp_isFormalAdjoint _ _ _ _) (upBlockOp_isNonnegative _ _ _ _)
      stripW_mem_core tendsto_stripW
      (tendsto_const_nhds.congr fun N ↦ (upBlockOp_stripW N).symm)
  have hnot_form :
      stripU ∉ Set.range (hodgeBlockFormEmbed stripComplex 1 stripComplex.hn hdeg) := by
    rintro ⟨x, hx⟩
    have hcl_dn := isClosable_codiffPMap stripComplex 0 (Nat.zero_le 2) (hk1 := stripComplex.hn)
      hdeg
    have hcl_up := isClosable_coboundaryPMap stripComplex 1 strip_one_lt_two hdeg
    have hcdn_g : (stripU, stripCodiffU) ∈
        (codiffPMap stripComplex 0 (Nat.zero_le 2) (hk1 := stripComplex.hn)).closure.graph :=
      mem_closure_graph_of_tendsto _ hcl_dn stripVSeq_mem_core tendsto_stripVSeq <| by
        have hconst : ∀ N, codiffPMap stripComplex 0 (Nat.zero_le 2) (hk1 := stripComplex.hn)
            ⟨stripVSeq N, stripVSeq_mem_core N⟩ = stripCodiffU := fun N ↦ by
          apply WeightedL2Cochain.toCochain_injective
          change (codifferentialWeighted stripComplex 0 (Nat.zero_le 2) (stripVSeq N)
            (stripVSeq_mem_core N)).toCochain = stripCodiffU.toCochain
          rw [toCochain_codifferentialWeighted, toCochain_stripVSeq, codifferential_stripVFun,
            toCochain_stripCodiffU]
        simpa only [hconst] using tendsto_const_nhds
    have hcup_g : (stripU, (0 : WeightedL2Cochain stripComplex 2 le_rfl)) ∈
        (coboundaryPMap stripComplex 1 strip_one_lt_two hdeg).closure.graph :=
      mem_closure_graph_of_tendsto _ hcl_up stripW_mem_core tendsto_stripW <| by
        simpa only [coboundaryPMap_stripW] using tendsto_const_nhds
    obtain ⟨s, hs_mem, hs_lim⟩ :=
      mem_closure_iff_seq_limit.mp (UniformSpace.Completion.denseRange_coe x)
    choose u hu_eq using hs_mem
    have hu_lim :
        Tendsto (fun j ↦ (u j : hodgeBlockFormSpace stripComplex 1 stripComplex.hn hdeg))
          atTop (nhds x) := hs_lim.congr fun j ↦ (hu_eq j).symm
    have hH_lim : Tendsto (fun j ↦ ((u j).val : WeightedL2Cochain stripComplex 1 stripComplex.hn))
        atTop (nhds stripU) := by
      rw [← hx, hodgeBlockFormEmbed_def]
      exact ((formEmbed _ _ _).continuous.continuousAt.tendsto.comp hu_lim).congr
        fun j ↦ formEmbed_coe (u j)
    have hdiff_u : Tendsto (fun p : ℕ × ℕ ↦
        ‖(u p.1 : hodgeBlockFormSpace stripComplex 1 stripComplex.hn hdeg) -
          (u p.2 : hodgeBlockFormSpace stripComplex 1 stripComplex.hn hdeg)‖ ^ 2)
        (atTop ×ˢ atTop) (nhds 0) := by
      simpa only [Function.comp_apply, sub_self, norm_zero, zero_pow two_ne_zero] using
        (((hu_lim.comp tendsto_fst).sub (hu_lim.comp tendsto_snd)).norm).pow 2
    have hdn_le : ∀ w : compactSkewCore stripComplex 1 stripComplex.hn,
        ‖codiffCoreLM stripComplex 0 (Nat.zero_le 2) (hk1 := stripComplex.hn) w‖ ^ 2 ≤
          (hodgeBlockForm stripComplex 1 stripComplex.hn hdeg w w).re := fun w ↦ by
      rw [hodgeBlockForm_apply, Complex.add_re, downBlockForm_succ_apply, codiffCoreLM_apply,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
      exact le_add_of_nonneg_left (upBlockForm_nonneg stripComplex 1 stripComplex.hn hdeg w).1
    have hup_le : ∀ w : compactSkewCore stripComplex 1 stripComplex.hn,
        ‖coboundaryCoreLM stripComplex 1 strip_one_lt_two hdeg w‖ ^ 2 ≤
          (hodgeBlockForm stripComplex 1 stripComplex.hn hdeg w w).re := fun w ↦ by
      rw [hodgeBlockForm_apply, Complex.add_re, upBlockForm_apply]
      simp only [strip_one_lt_two, ↓reduceDIte, coboundaryCoreLM_apply,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
      exact le_add_of_nonneg_right (downBlockForm_nonneg stripComplex 1 stripComplex.hn w).1
    have hcauchy_of_le : ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
        [CompleteSpace K] (T : compactSkewCore stripComplex 1 stripComplex.hn →ₗ[ℂ] K),
        (∀ w, ‖T w‖ ^ 2 ≤ (hodgeBlockForm stripComplex 1 stripComplex.hn hdeg w w).re) →
        ∃ y : K, Tendsto (fun j ↦ T (u j).val) atTop (nhds y) := fun T hT ↦ by
      have hnd : Tendsto (fun p : ℕ × ℕ ↦ ‖T (u p.1).val - T (u p.2).val‖ ^ 2)
          (atTop ×ˢ atTop) (nhds 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun p ↦ by
          rw [← map_sub, ← FormCore.val_sub, ← UniformSpace.Completion.coe_sub,
            UniformSpace.Completion.norm_coe, FormCore.norm_sq_eq]
          exact (hT _).trans (le_add_of_nonneg_right (sq_nonneg _))) hdiff_u
      refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.mpr ?_)
      rw [← Filter.prod_atTop_atTop_eq]
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hnd
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun p ↦ by
        rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
    obtain ⟨w_dn, hw_dn⟩ := hcauchy_of_le
      (codiffCoreLM stripComplex 0 (Nat.zero_le 2) (hk1 := stripComplex.hn)) hdn_le
    obtain ⟨w_up, hw_up⟩ := hcauchy_of_le
      (coboundaryCoreLM stripComplex 1 strip_one_lt_two hdeg) hup_le
    have hwdn_eq : w_dn = stripCodiffU := closure_apply_eq_of_mem_graph _
      (mem_closure_graph_of_tendsto _ hcl_dn (fun j ↦ (u j).val.2) hH_lim hw_dn) hcdn_g
    have hwup_eq : w_up = 0 := closure_apply_eq_of_mem_graph _
      (mem_closure_graph_of_tendsto _ hcl_up (fun j ↦ (u j).val.2) hH_lim hw_up) hcup_g
    rw [hwdn_eq] at hw_dn; rw [hwup_eq] at hw_up
    have hlim_in : Tendsto (fun j ↦
        ⟪stripG0, codiffCoreLM stripComplex 0 (Nat.zero_le 2) (hk1 := stripComplex.hn)
            (u j).val⟫_ℂ +
          ⟪stripG2, coboundaryCoreLM stripComplex 1 strip_one_lt_two hdeg (u j).val⟫_ℂ)
        atTop (nhds (⟪stripG0, stripCodiffU⟫_ℂ + ⟪stripG2, (0 : WeightedL2Cochain _ 2 _)⟫_ℂ)) :=
      ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hw_dn).add
        ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hw_up)
    have hzero_seq : ∀ j,
        ⟪stripG0, codiffCoreLM stripComplex 0 (Nat.zero_le 2) (hk1 := stripComplex.hn)
            (u j).val⟫_ℂ +
          ⟪stripG2, coboundaryCoreLM stripComplex 1 strip_one_lt_two hdeg (u j).val⟫_ℂ = 0 :=
      fun j ↦ strip_greens_identity (u j).val
    have heq0 : ⟪stripG0, stripCodiffU⟫_ℂ + ⟪stripG2, (0 : WeightedL2Cochain _ 2 _)⟫_ℂ = 0 :=
      tendsto_nhds_unique hlim_in (tendsto_const_nhds.congr fun j ↦ (hzero_seq j).symm)
    rw [inner_zero_right, add_zero, inner_stripG0_stripCodiffU] at heq0
    norm_num at heq0
  refine ⟨stripU, hdn_mem, hup_mem, hnot_form, fun hu ↦ hnot_form ?_⟩
  rw [← mem_rpow_half_hodgeBlockFriedrichs_domain_iff]
  exact LinearPMap.rpow_domain_le_of_le (isSelfAdjoint_hodgeBlockFriedrichs stripComplex 1 _ hdeg)
    (isNonnegative_hodgeBlockFriedrichs stripComplex 1 _ hdeg) (p := 1) (q := 1 / 2)
    (by norm_num) (by norm_num) (by rwa [LinearPMap.rpow_one])

end Counterexample

end Papers.arxiv_2510_15546
