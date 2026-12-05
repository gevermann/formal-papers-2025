module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15636.TableII384Witness

/-!
# Table II $P = 384$, $\mathbb{F}_4$ Overlapping-Cycle & Algorithm 5 Errata

Counterexamples on `(witness384Gamma, witness384Delta)` for `arXiv:2506.15636`:
1. **Overlapping $\underline{u}(2)$ logical error (`main.tex:2234–2236`,
   `erratum_overlapping_utcbcTwo_logical_error`)**: even when every cycle in $\underline{u}(2)$
   is individually full-rank (`HasFullRankUTCBCTwo`), two overlapping length-12 cycles in
   $\underline{u}(2)$ (`{(2, 0), (2, 25)}`) share Z-check row `(1, 122)`, are recovered exactly by
   Algorithm 4 (`u = 2`), yet support a nonzero codeword `err10Eta` in `cycleSubcode` producing a
   logical CSS residual (`IsLogicalCSSResidual`).
2. **Algorithm 5 swapped syndrome guards (`main.tex:2260, 2270`,
   `erratum_alg5_swapped_syndrome_check`)**: Algorithm 5 lines 9 and 18 swap $H_\Gamma$ and
   $H_\Delta$ in the syndrome mismatch guards.

## Source correspondence

- `main.tex` Section VI.G (`main.tex:2234–2236`,
  Algorithm `\label{003024_3Jun25}` lines 9 & 18 at `main.tex:2260, 2270`).

## Formalization Notes

- `erratum_overlapping_utcbcTwo_logical_error` (`main.tex:2234–2236`).
- `erratum_alg5_swapped_syndrome_check` (`main.tex:2260, 2270`).
-/

public section
namespace Papers.arxiv_2506_15636
open Matrix

private lemma gf4_charP : CharP (AdjoinRoot gf4PrimitivePoly) 2 :=
  (RingHom.charP_iff_charP (algebraMap (ZMod 2) (AdjoinRoot gf4PrimitivePoly)) 2).1
    (ZMod.charP 2)

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by omega
private lemma z3_ne : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide

/-! ### 1. Overlapping $\underline{u}(2)$ Cycles Produce a Logical CSS Error -/

/-- Nonzero codeword supported on `cycleSetCols ... {(2, 0), (2, 25)}` in `ker H_Δ`. -/
noncomputable def err10Eta : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly :=
  fun q ↦ if q = (Sum.inl 0, 206) then 1 else if q = (Sum.inl 1, 196) then 1 else
    if q = (Sum.inl 2, 226) then 1 else if q = (Sum.inr 0, 348) then gf4.gen ^ 2 else
    if q = (Sum.inr 1, 159) then 1 else if q = (Sum.inr 2, 39) then 1 else
    if q = (Sum.inl 0, 115) then gf4.gen ^ 2 else if q = (Sum.inl 1, 5) then gf4.gen ^ 2 else
    if q = (Sum.inl 2, 207) then gf4.gen ^ 2 else if q = (Sum.inr 0, 205) then gf4.gen ^ 2 else
    if q = (Sum.inr 1, 46) then gf4.gen ^ 2 else if q = (Sum.inr 2, 70) then 1 else 0

theorem err10Eta_def : err10Eta = fun q ↦ if q = (Sum.inl 0, 206) then 1 else
    if q = (Sum.inl 1, 196) then 1 else if q = (Sum.inl 2, 226) then 1 else
    if q = (Sum.inr 0, 348) then gf4.gen ^ 2 else if q = (Sum.inr 1, 159) then 1 else
    if q = (Sum.inr 2, 39) then 1 else if q = (Sum.inl 0, 115) then gf4.gen ^ 2 else
    if q = (Sum.inl 1, 5) then gf4.gen ^ 2 else if q = (Sum.inl 2, 207) then gf4.gen ^ 2 else
    if q = (Sum.inr 0, 205) then gf4.gen ^ 2 else if q = (Sum.inr 1, 46) then gf4.gen ^ 2 else
    if q = (Sum.inr 2, 70) then 1 else 0 := by rfl

@[simp, grind =] theorem err10Eta_apply (q : (ZMod 3 ⊕ ZMod 3) × ZMod 384) :
    err10Eta q = if q = (Sum.inl 0, 206) then 1 else if q = (Sum.inl 1, 196) then 1 else
      if q = (Sum.inl 2, 226) then 1 else if q = (Sum.inr 0, 348) then gf4.gen ^ 2 else
      if q = (Sum.inr 1, 159) then 1 else if q = (Sum.inr 2, 39) then 1 else
      if q = (Sum.inl 0, 115) then gf4.gen ^ 2 else if q = (Sum.inl 1, 5) then gf4.gen ^ 2 else
      if q = (Sum.inl 2, 207) then gf4.gen ^ 2 else if q = (Sum.inr 0, 205) then gf4.gen ^ 2 else
      if q = (Sum.inr 1, 46) then gf4.gen ^ 2 else if q = (Sum.inr 2, 70) then 1 else 0 := by rfl

/-- Witness codeword in `C_Γ = witness384Gamma.checkedBy` having non-zero dot product with
`err10Eta`. -/
noncomputable def err10DualVec : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly :=
  fun q ↦ if q.1 = Sum.inl 0 ∨ q.1 = Sum.inr 0 then 1 else 0

theorem err10DualVec_def : err10DualVec = fun q ↦
    if q.1 = Sum.inl 0 ∨ q.1 = Sum.inr 0 then (1 : AdjoinRoot gf4PrimitivePoly) else 0 := by rfl

@[simp, grind =] theorem err10DualVec_apply (q : (ZMod 3 ⊕ ZMod 3) × ZMod 384) :
    err10DualVec q = if q.1 = Sum.inl 0 ∨ q.1 = Sum.inr 0 then 1 else 0 := by rfl

/-- Four-column stagnation set `K_d` inside `cycleSetCols ... {(2, 0), (2, 25)}` uniquely
recovered by Algorithm 4 (`u = 2`). -/
def err10Kd : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod 384) :=
  {(Sum.inl 0, 115), (Sum.inl 0, 206), (Sum.inl 1, 5), (Sum.inl 1, 196)}

theorem err10Kd_def : err10Kd =
    {(Sum.inl 0, 115), (Sum.inl 0, 206), (Sum.inl 1, 5), (Sum.inl 1, 196)} := by rfl

/-- Stagnant BP estimate zeroing out `err10Kd` and matching `err10Eta` elsewhere. -/
noncomputable def err10XiHat : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly :=
  fun q ↦ if q ∈ err10Kd then 0 else err10Eta q

theorem err10XiHat_def : err10XiHat = fun q ↦ if q ∈ err10Kd then 0 else err10Eta q := by rfl

@[simp, grind =] theorem err10XiHat_apply (q : (ZMod 3 ⊕ ZMod 3) × ZMod 384) :
    err10XiHat q = if q ∈ err10Kd then 0 else err10Eta q := by rfl

private def err10S : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod 384) :=
  {(Sum.inl 0, 206), (Sum.inl 1, 196), (Sum.inl 2, 226), (Sum.inr 0, 348),
   (Sum.inr 1, 159), (Sum.inr 2, 39), (Sum.inl 0, 115), (Sum.inl 1, 5),
   (Sum.inl 2, 207), (Sum.inr 0, 205), (Sum.inr 1, 46), (Sum.inr 2, 70)}

private lemma err10Eta_pts :
    err10Eta (Sum.inl 0, 206) = 1 ∧ err10Eta (Sum.inl 1, 196) = 1 ∧
    err10Eta (Sum.inl 2, 226) = 1 ∧ err10Eta (Sum.inr 0, 348) = gf4.gen ^ 2 ∧
    err10Eta (Sum.inr 1, 159) = 1 ∧ err10Eta (Sum.inr 2, 39) = 1 ∧
    err10Eta (Sum.inl 0, 115) = gf4.gen ^ 2 ∧ err10Eta (Sum.inl 1, 5) = gf4.gen ^ 2 ∧
    err10Eta (Sum.inl 2, 207) = gf4.gen ^ 2 ∧ err10Eta (Sum.inr 0, 205) = gf4.gen ^ 2 ∧
    err10Eta (Sum.inr 1, 46) = gf4.gen ^ 2 ∧ err10Eta (Sum.inr 2, 70) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [err10Eta_def]; dsimp only
      repeat (first | rw [ite_eq_left rfl] | rw [ite_eq_right (by decide)])

private lemma err10_pz_vals :
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 0) 206 = 233 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 1) 196 = 379 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 2) 226 = 238 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inr 0) 348 = 238 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inr 1) 159 = 379 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inr 2) 39 = 233 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 0) 115 = 28 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 1) 5 = 290 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 2) 207 = 147 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inr 0) 205 = 147 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inr 1) 46 = 290 ∧
    protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inr 2) 70 = 28 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inl 0) 206 = 122 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inl 1) 196 = 67 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inl 2) 226 = 13 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inr 0) 348 = 122 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inr 1) 159 = 13 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inr 2) 39 = 67 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inl 0) 115 = 151 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inl 1) 5 = 122 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inl 2) 207 = 360 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inr 0) 205 = 151 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inr 1) 46 = 360 ∧
    protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inr 2) 70 = 122 := by
  simp only [protographPermArrayZ_inl, protographPermArrayZ_inr, tableII384F_inv_apply,
    tableII384G_inv_apply]
  decide

private lemma err10_supp_cols :
    (∀ q ∉ err10S, err10Eta q = 0) ∧
    err10S = cycleSetCols tableII384F tableII384G {(2, 0), (2, 25)} := by
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · simp only [err10S, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    simp only [err10Eta_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte]
  · ext q; simp only [err10S, mem_cycleSetCols_iff, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, mem_utcbcCycleCols_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨Sum.inl 0, by
          simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide⟩
      · exact Or.inl ⟨Sum.inl 1, by
          simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide⟩
      · exact Or.inl ⟨Sum.inl 2, by
          simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide⟩
      · exact Or.inl ⟨Sum.inr 0, by
          simp only [utcbcColEmbedX_inr, utcbcColR_apply, tableII384G_inv_apply]; decide⟩
      · exact Or.inl ⟨Sum.inr 1, by
          simp only [utcbcColEmbedX_inr, utcbcColR_apply, tableII384G_inv_apply]; decide⟩
      · exact Or.inl ⟨Sum.inr 2, by
          simp only [utcbcColEmbedX_inr, utcbcColR_apply, tableII384G_inv_apply]; decide⟩
      · exact Or.inr ⟨Sum.inl 0, by
          simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide⟩
      · exact Or.inr ⟨Sum.inl 1, by
          simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide⟩
      · exact Or.inr ⟨Sum.inl 2, by
          simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide⟩
      · exact Or.inr ⟨Sum.inr 0, by
          simp only [utcbcColEmbedX_inr, utcbcColR_apply, tableII384G_inv_apply]; decide⟩
      · exact Or.inr ⟨Sum.inr 1, by
          simp only [utcbcColEmbedX_inr, utcbcColR_apply, tableII384G_inv_apply]; decide⟩
      · exact Or.inr ⟨Sum.inr 2, by
          simp only [utcbcColEmbedX_inr, utcbcColR_apply, tableII384G_inv_apply]; decide⟩
    · rintro (⟨c | c, hc⟩ | ⟨c | c, hc⟩) <;> rcases zmod3_cases c with rfl | rfl | rfl <;>
        simp only [utcbcColEmbedX_inl, utcbcColEmbedX_inr, utcbcColL_apply, utcbcColR_apply,
          tableII384F_inv_apply, tableII384G_inv_apply] at hc <;>
        (subst hc; decide)

private lemma err10_sum_err10S (f : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly) :
    (∑ q ∈ err10S, f q) =
      f (Sum.inl 0, 206) + f (Sum.inl 1, 196) + f (Sum.inl 2, 226) + f (Sum.inr 0, 348) +
      f (Sum.inr 1, 159) + f (Sum.inr 2, 39) + f (Sum.inl 0, 115) + f (Sum.inl 1, 5) +
      f (Sum.inl 2, 207) + f (Sum.inr 0, 205) + f (Sum.inr 1, 46) + f (Sum.inr 2, 70) := by
  dsimp only [err10S]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

private lemma err10_mulVec_zero : witness384Delta.mulVec err10Eta = 0 := by
  have := gf4_charP
  have hsq : gf4.gen ^ 2 + gf4.gen ^ 2 = 0 := CharTwo.add_self_eq_zero _
  have h11 : (1 : AdjoinRoot gf4PrimitivePoly) + 1 = 0 := CharTwo.add_self_eq_zero _
  have hc3 : gf4.gen * gf4.gen ^ 2 = 1 := by rw [← pow_succ', gf4_gen_pow_three]
  have hpar : par384 206 = 0 ∧ par384 348 = 0 ∧ par384 115 = 1 ∧ par384 205 = 1 := by
    simp only [par384_def, map_ofNat]; decide
  have hp (a r : ZMod 384) (v : AdjoinRoot gf4PrimitivePoly) (hv2 : v + v = 0) :
      (if a = r then v else 0) + (if a = r then v else 0) = 0 := by
    split_ifs <;> simp [hv2]
  ext ⟨b, r⟩; rw [Pi.zero_apply, Matrix.mulVec, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ err10S)
      (fun q _ hq ↦ by rw [err10_supp_cols.1 q hq, mul_zero]),
    err10_sum_err10S, err10Eta_pts.1, err10Eta_pts.2.1, err10Eta_pts.2.2.1, err10Eta_pts.2.2.2.1,
    err10Eta_pts.2.2.2.2.1, err10Eta_pts.2.2.2.2.2.1, err10Eta_pts.2.2.2.2.2.2.1,
    err10Eta_pts.2.2.2.2.2.2.2.1, err10Eta_pts.2.2.2.2.2.2.2.2.1, err10Eta_pts.2.2.2.2.2.2.2.2.2.1,
    err10Eta_pts.2.2.2.2.2.2.2.2.2.2.1, err10Eta_pts.2.2.2.2.2.2.2.2.2.2.2]
  rcases fin2_cases b with rfl | rfl
  · simp only [witness384Delta_apply, witness384DeltaUnit_apply, err10_pz_vals, hpar.1, hpar.2.1,
      hpar.2.2.1, hpar.2.2.2, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, true_and, false_and,
      and_false, or_false, false_or, ite_true, ite_false, val_gf4GenUnit, Units.val_one, ite_mul,
      zero_mul, one_mul, mul_one, hc3, show (0 : ZMod 2) ≠ 1 by decide,
      show (1 : ZMod 2) ≠ 0 by decide, z3_ne.1, z3_ne.2.1]
    calc _ = ((if (233 : ZMod 384) = r then 1 else 0) + (if (233 : ZMod 384) = r then 1 else 0)) +
          ((if (379 : ZMod 384) = r then 1 else 0) + (if (379 : ZMod 384) = r then 1 else 0)) +
          ((if (238 : ZMod 384) = r then 1 else 0) + (if (238 : ZMod 384) = r then 1 else 0)) +
          ((if (28 : ZMod 384) = r then 1 else 0) + (if (28 : ZMod 384) = r then 1 else 0)) +
          ((if (290 : ZMod 384) = r then gf4.gen ^ 2 else 0) +
            (if (290 : ZMod 384) = r then gf4.gen ^ 2 else 0)) +
          ((if (147 : ZMod 384) = r then gf4.gen ^ 2 else 0) +
            (if (147 : ZMod 384) = r then gf4.gen ^ 2 else 0)) := by ring
      _ = 0 := by rw [hp 233 r 1 h11, hp 379 r 1 h11, hp 238 r 1 h11, hp 28 r 1 h11,
          hp 290 r (gf4.gen ^ 2) hsq, hp 147 r (gf4.gen ^ 2) hsq]; ring
  · simp only [witness384Delta_apply, witness384DeltaUnit_apply, err10_pz_vals,
      show (1 : Fin 2) ≠ 0 by decide, false_and, ite_false, Units.val_one, ite_mul, zero_mul,
      mul_one, one_mul]
    calc _ = ((if (122 : ZMod 384) = r then 1 else 0) + (if (122 : ZMod 384) = r then 1 else 0)) +
          ((if (122 : ZMod 384) = r then gf4.gen ^ 2 else 0) +
            (if (122 : ZMod 384) = r then gf4.gen ^ 2 else 0)) +
          ((if (67 : ZMod 384) = r then 1 else 0) + (if (67 : ZMod 384) = r then 1 else 0)) +
          ((if (13 : ZMod 384) = r then 1 else 0) + (if (13 : ZMod 384) = r then 1 else 0)) +
          ((if (151 : ZMod 384) = r then gf4.gen ^ 2 else 0) +
            (if (151 : ZMod 384) = r then gf4.gen ^ 2 else 0)) +
          ((if (360 : ZMod 384) = r then gf4.gen ^ 2 else 0) +
            (if (360 : ZMod 384) = r then gf4.gen ^ 2 else 0)) := by ring
      _ = 0 := by rw [hp 122 r 1 h11, hp 122 r (gf4.gen ^ 2) hsq, hp 67 r 1 h11, hp 13 r 1 h11,
          hp 151 r (gf4.gen ^ 2) hsq, hp 360 r (gf4.gen ^ 2) hsq]; ring

private lemma err10_estimate_eq :
    estimateCycleSet tableII384F tableII384G 2 err10Kd = some {(2, 0), (2, 25)} := by
  have h12 := egirth_tableII384_eq_twelve
  have hc0 : (Sum.inl 0, (206 : ZMod 384)) =
      utcbcColEmbedX tableII384F tableII384G 2 0 (Sum.inl 0) := by
    simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide
  have hc1 : (Sum.inl 1, (196 : ZMod 384)) =
      utcbcColEmbedX tableII384F tableII384G 2 0 (Sum.inl 1) := by
    simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide
  have hc2 : (Sum.inl 0, (115 : ZMod 384)) =
      utcbcColEmbedX tableII384F tableII384G 2 25 (Sum.inl 0) := by
    simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide
  have hc3 : (Sum.inl 1, (5 : ZMod 384)) =
      utcbcColEmbedX tableII384F tableII384G 2 25 (Sum.inl 1) := by
    simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide
  have hcov : err10Kd ⊆ cycleSetCols tableII384F tableII384G {(2, 0), (2, 25)} := by
    intro q hq; rw [mem_cycleSetCols_iff]
    simp only [err10Kd_def, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨(2, 25), by simp, mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 0, hc2.symm⟩⟩
    · exact ⟨(2, 0), by simp, mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 0, hc0.symm⟩⟩
    · exact ⟨(2, 25), by simp, mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 1, hc3.symm⟩⟩
    · exact ⟨(2, 0), by simp, mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 1, hc1.symm⟩⟩
  have hge : ∀ cr ∈ ({(2, 0), (2, 25)} : Finset (ZMod 3 × ZMod 384)),
      2 ≤ (utcbcCycleCols tableII384F tableII384G cr.1 cr.2 ∩ err10Kd).card := by
    intro cr hcr; simp only [Finset.mem_insert, Finset.mem_singleton] at hcr
    rcases hcr with rfl | rfl
    · refine Finset.one_lt_card.mpr ⟨(Sum.inl 0, 206),
        Finset.mem_inter.mpr ⟨mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 0, hc0.symm⟩,
          by simp [err10Kd_def]⟩,
        (Sum.inl 1, 196),
        Finset.mem_inter.mpr ⟨mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 1, hc1.symm⟩,
          by simp [err10Kd_def]⟩,
        by decide⟩
    · refine Finset.one_lt_card.mpr ⟨(Sum.inl 0, 115),
        Finset.mem_inter.mpr ⟨mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 0, hc2.symm⟩,
          by simp [err10Kd_def]⟩,
        (Sum.inl 1, 5),
        Finset.mem_inter.mpr ⟨mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 1, hc3.symm⟩,
          by simp [err10Kd_def]⟩,
        by decide⟩
  have hout : ∀ cr ∉ ({(2, 0), (2, 25)} : Finset (ZMod 3 × ZMod 384)),
      (utcbcCycleCols tableII384F tableII384G cr.1 cr.2 ∩ err10Kd).card ≤ 1 := by
    rintro ⟨k, r⟩ hcr
    by_contra hgt
    obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hgt)
    rw [Finset.mem_inter] at hq₁ hq₂
    have huniq : ∀ {x₁ x₂ : ZMod 384} {c : ZMod 3 ⊕ ZMod 3},
        (c, x₁) ∈ utcbcCycleCols tableII384F tableII384G k r →
        (c, x₂) ∈ utcbcCycleCols tableII384F tableII384G k r → x₁ = x₂ := by
      intro x₁ x₂ c ha hb
      obtain ⟨c₁, ha'⟩ := mem_utcbcCycleCols_iff.mp ha
      obtain ⟨c₂, hb'⟩ := mem_utcbcCycleCols_iff.mp hb
      have hc1 := congrArg Prod.fst ha'
      have hc2 := congrArg Prod.fst hb'
      rcases c₁ with i₁ | i₁ <;> rcases c₂ with i₂ | i₂ <;>
        simp only [utcbcColEmbedX_inl, utcbcColEmbedX_inr] at hc1 hc2
      · obtain rfl : i₁ = i₂ := Sum.inl.inj (hc1.trans hc2.symm)
        exact ((congrArg Prod.snd ha').symm.trans (congrArg Prod.snd hb'))
      · exact absurd (hc1.trans hc2.symm) (by simp)
      · exact absurd (hc1.trans hc2.symm) (by simp)
      · obtain rfl : i₁ = i₂ := Sum.inr.inj (hc1.trans hc2.symm)
        exact ((congrArg Prod.snd ha').symm.trans (congrArg Prod.snd hb'))
    have hmem_both : ∃ (x₀ x₁ : ZMod 384),
        (x₀ = 115 ∨ x₀ = 206) ∧ (x₁ = 5 ∨ x₁ = 196) ∧
        (Sum.inl 0, x₀) ∈ utcbcCycleCols tableII384F tableII384G k r ∧
        (Sum.inl 1, x₁) ∈ utcbcCycleCols tableII384F tableII384G k r := by
      simp only [err10Kd_def, Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂
      rcases hq₁.2 with rfl | rfl | rfl | rfl <;> rcases hq₂.2 with rfl | rfl | rfl | rfl
      all_goals try (exact absurd rfl hne)
      all_goals try (exact absurd (huniq hq₁.1 hq₂.1) (by decide))
      · exact ⟨115, 5, Or.inl rfl, Or.inl rfl, hq₁.1, hq₂.1⟩
      · exact ⟨115, 196, Or.inl rfl, Or.inr rfl, hq₁.1, hq₂.1⟩
      · exact ⟨206, 5, Or.inr rfl, Or.inl rfl, hq₁.1, hq₂.1⟩
      · exact ⟨206, 196, Or.inr rfl, Or.inr rfl, hq₁.1, hq₂.1⟩
      · exact ⟨115, 5, Or.inl rfl, Or.inl rfl, hq₂.1, hq₁.1⟩
      · exact ⟨206, 5, Or.inr rfl, Or.inl rfl, hq₂.1, hq₁.1⟩
      · exact ⟨115, 196, Or.inl rfl, Or.inr rfl, hq₂.1, hq₁.1⟩
      · exact ⟨206, 196, Or.inr rfl, Or.inr rfl, hq₂.1, hq₁.1⟩
    obtain ⟨x₀, x₁, hx₀, hx₁, hm₀, hm₁⟩ := hmem_both
    obtain ⟨c₀ | c₀, hc₀⟩ := mem_utcbcCycleCols_iff.mp hm₀
    · simp only [utcbcColEmbedX_inl, Prod.mk.injEq, Sum.inl.injEq, utcbcColL_apply] at hc₀
      obtain ⟨rfl, hr₀⟩ := hc₀
      have hr : r = tableII384F (-k) x₀ := by
        have h := congrArg (tableII384F (-k)) hr₀
        rw [zero_sub, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
        exact h
      obtain ⟨c₁ | c₁, hc₁⟩ := mem_utcbcCycleCols_iff.mp hm₁
      · simp only [utcbcColEmbedX_inl, Prod.mk.injEq, Sum.inl.injEq, utcbcColL_apply] at hc₁
        obtain ⟨rfl, hr₁⟩ := hc₁
        rcases zmod3_cases k with rfl | rfl | rfl <;> rcases hx₀ with rfl | rfl <;>
          rcases hx₁ with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, tableII384F_apply, tableII384F_inv_apply, not_or] at hcr hr hr₁
        all_goals try exact hcr.1 ⟨trivial, by subst hr; decide⟩
        all_goals try exact hcr.2 ⟨trivial, by subst hr; decide⟩
        all_goals (subst hr; revert hr₁; decide)
      · simp [utcbcColEmbedX_inr] at hc₁
    · simp [utcbcColEmbedX_inr] at hc₀
  exact estimateCycleSet_eq_some_of_unique_candidates_card_le_two
    satisfiesAPMCriteria_tableII384.orthogonal (le_trans (by norm_num) h12.2.2.1.symm.le)
    Finset.card_le_two Finset.card_le_two hcov hge hout

/-- **Erratum 10 (`main.tex:2234–2236`)**: even though `witness384` satisfies Property 3 (so every
individual cycle in $\underline{u}(2)$ has trivial cycle subcode), two overlapping cycles `{(2, 0),
(2, 25)}` in $\underline{u}(2)$ share Z-check row `(1, 122)`, are recovered exactly by Algorithm 4
(`u = 2`), yet support a nonzero vector `err10Eta` in `cycleSubcode (cycleSetCols ... C) H_Δ` lying
outside `H_Γ.checkedBy.euclideanDual`, so Algorithm 5 outputs `(0)` causing a logical CSS residual.
-/
theorem erratum_overlapping_utcbcTwo_logical_error :
    let C : Finset (ZMod 3 × ZMod 384) := {(2, 0), (2, 25)}
    let K := (cycleSetCols tableII384F tableII384G C : Set ((ZMod 3 ⊕ ZMod 3) × ZMod 384))
    HasFullRankUTCBCTwo tableII384F tableII384G witness384GammaUnit witness384DeltaUnit ∧
      (1, (122 : ZMod 384)) ∈ utcbcCycleRowsZ tableII384F tableII384G 2 0 ∧
      (1, (122 : ZMod 384)) ∈ utcbcCycleRowsZ tableII384F tableII384G 2 25 ∧
      ¬ (C : Set (ZMod 3 × ZMod 384)).PairwiseDisjoint
        (fun cr ↦ utcbcCycleRowsZ tableII384F tableII384G cr.1 cr.2) ∧
      err10Eta ≠ 0 ∧
      err10Eta ∈ cycleSubcode K witness384Delta ∧
      err10Eta ∉ witness384Gamma.checkedBy.euclideanDual ∧
      IsTrappedInCycleSet tableII384F tableII384G C err10Eta err10XiHat ∧
      witness384Delta.mulVec err10XiHat ≠ witness384Delta.mulVec err10Eta ∧
      estimateCycleSet tableII384F tableII384G 2 err10Kd = some C ∧
      witness384Delta.mulVec err10Eta = (colRestrictMatrix K witness384Delta).mulVec
        (colRestrictVec K 0) + (colRestrictMatrix Kᶜ witness384Delta).mulVec
        (colRestrictVec Kᶜ err10XiHat) ∧
      postProcessRecon K 0 err10XiHat = 0 ∧
      IsLogicalCSSResidual witness384HX witness384HZ
        (expandVecW gf4 _ err10Eta ∘ witness384QubitEquiv.symm) 0
        (expandVecW gf4 _
          (0 : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly) ∘
          witness384QubitEquiv.symm) 0 := by
  have := gf4_charP
  intro C K
  have h122_0 : (1, (122 : ZMod 384)) ∈ utcbcCycleRowsZ tableII384F tableII384G 2 0 := by
    rw [mem_utcbcCycleRowsZ_iff]; refine ⟨0, ?_⟩
    simp only [utcbcRowL_apply, tableII384F_inv_apply, tableII384G_inv_apply]; decide
  have h122_25 : (1, (122 : ZMod 384)) ∈ utcbcCycleRowsZ tableII384F tableII384G 2 25 := by
    rw [mem_utcbcCycleRowsZ_iff]; refine ⟨1, ?_⟩
    simp only [utcbcRowL_apply, tableII384F_inv_apply, tableII384G_inv_apply]; decide
  have hnot_disj : ¬ (C : Set (ZMod 3 × ZMod 384)).PairwiseDisjoint
      (fun cr ↦ utcbcCycleRowsZ tableII384F tableII384G cr.1 cr.2) := by
    intro hpair
    exact absurd (Finset.disjoint_left.mp (hpair (by simp [C]) (by simp [C])
      (by decide : ((2, 0) : ZMod 3 × ZMod 384) ≠ (2, 25))) h122_0) (not_not.mpr h122_25)
  have hne0 : err10Eta ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (Sum.inl 0, 206)
    rw [err10Eta_pts.1] at hval; exact one_ne_zero hval
  have hcyc : err10Eta ∈ cycleSubcode K witness384Delta := mem_cycleSubcode_iff.mpr
    ⟨fun q hq ↦ err10_supp_cols.1 q (by
        dsimp only [K] at hq; rw [Finset.mem_coe, ← err10_supp_cols.2] at hq; exact hq),
      err10_mulVec_zero⟩
  have hdual_mem : err10DualVec ∈ witness384Gamma.checkedBy := by
    rw [mem_checkedBy_iff]; ext ⟨b, r⟩; rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
      Fintype.sum_prod_type]
    have hc : ∀ c : ZMod 3 ⊕ ZMod 3,
        (∑ x : ZMod 384, witness384Gamma (b, r) (c, x) * err10DualVec (c, x)) =
          if c = Sum.inl 0 ∨ c = Sum.inr 0 then 1 else 0 := fun c ↦ by
      set x₀ := (protographPermArrayX 2 tableII384F tableII384G b c)⁻¹ r
      rw [Finset.sum_eq_single x₀]
      · rw [witness384Gamma_apply, ite_eq_left (by simp only [x₀, Equiv.Perm.inv_def,
          Equiv.apply_symm_apply]), witness384GammaUnit_apply, err10DualVec_apply]
        rcases c with i | i <;> rcases zmod3_cases i with rfl | rfl | rfl <;>
          simp [z3_ne.1, z3_ne.2.1, z3_ne.1.symm]
      · intro x _ hx
        rw [witness384Gamma_apply, ite_eq_right (fun he ↦ hx (by
          dsimp only at he; dsimp only [x₀]
          rw [← he, Equiv.Perm.inv_def, Equiv.symm_apply_apply])), zero_mul]
      · simp
    simp_rw [hc, Fintype.sum_sum_type]
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
    simp only [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or,
      ↓reduceIte, z3_ne.1, z3_ne.2.1, add_zero]
    exact CharTwo.add_self_eq_zero 1
  have hnot_dual : err10Eta ∉ witness384Gamma.checkedBy.euclideanDual := by
    intro hmem
    have hdot0 : err10DualVec ⬝ᵥ err10Eta = 0 := (Submodule.mem_euclideanDual.mp hmem) _ hdual_mem
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ err10S)
      (fun q _ hq ↦ by rw [err10_supp_cols.1 q hq, mul_zero]), err10_sum_err10S,
      err10Eta_pts.1, err10Eta_pts.2.1, err10Eta_pts.2.2.1, err10Eta_pts.2.2.2.1,
      err10Eta_pts.2.2.2.2.1, err10Eta_pts.2.2.2.2.2.1, err10Eta_pts.2.2.2.2.2.2.1,
      err10Eta_pts.2.2.2.2.2.2.2.1, err10Eta_pts.2.2.2.2.2.2.2.2.1,
      err10Eta_pts.2.2.2.2.2.2.2.2.2.1, err10Eta_pts.2.2.2.2.2.2.2.2.2.2.1,
      err10Eta_pts.2.2.2.2.2.2.2.2.2.2.2] at hdot0
    simp only [err10DualVec_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or,
      ↓reduceIte, z3_ne.1, z3_ne.2.1, zero_mul, one_mul, add_zero] at hdot0
    have hcalc : (1 : AdjoinRoot gf4PrimitivePoly) + gf4.gen ^ 2 + gf4.gen ^ 2 + gf4.gen ^ 2 =
        gf4.gen := by
      have hsq : gf4.gen ^ 2 + gf4.gen ^ 2 = 0 := CharTwo.add_self_eq_zero _
      have h11 : (1 : AdjoinRoot gf4PrimitivePoly) + 1 = 0 := CharTwo.add_self_eq_zero _
      calc (1 : AdjoinRoot gf4PrimitivePoly) + gf4.gen ^ 2 + gf4.gen ^ 2 + gf4.gen ^ 2
          = (1 + 1) + (gf4.gen ^ 2 + gf4.gen ^ 2) + gf4.gen := by rw [gf4_gen_sq]; ring
        _ = gf4.gen := by rw [h11, hsq]; ring
    exact gf4_gen_ne_zero (hcalc.symm.trans hdot0)
  have htrap : IsTrappedInCycleSet tableII384F tableII384G C err10Eta err10XiHat := by
    rw [isTrappedInCycleSet_iff_eq_outside]; intro q hq
    rw [err10XiHat_apply, ite_eq_right]; intro hkd; apply hq
    rw [mem_cycleSetCols_iff]; simp only [err10Kd_def, Finset.mem_insert,
      Finset.mem_singleton] at hkd
    rcases hkd with rfl | rfl | rfl | rfl
    · exact ⟨(2, 25), by simp [C], mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 0, by
        simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide⟩⟩
    · exact ⟨(2, 0), by simp [C], mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 0, by
        simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide⟩⟩
    · exact ⟨(2, 25), by simp [C], mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 1, by
        simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide⟩⟩
    · exact ⟨(2, 0), by simp [C], mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 1, by
        simp only [utcbcColEmbedX_inl, utcbcColL_apply, tableII384F_inv_apply]; decide⟩⟩
  have hxi_ne : witness384Delta.mulVec err10XiHat ≠ witness384Delta.mulVec err10Eta := by
    intro heq
    have hdiff : witness384Delta.mulVec (err10Eta - err10XiHat) (1, 151) = 0 := by
      rw [Matrix.mulVec_sub, heq, sub_self, Pi.zero_apply]
    have hsupp_diff : ∀ q, q ∉ err10Kd → (err10Eta - err10XiHat) q = 0 := fun q hq ↦ by
      rw [Pi.sub_apply, err10XiHat_apply, ite_eq_right hq, sub_self]
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ err10Kd)
      (fun q _ hq ↦ by rw [hsupp_diff q hq, mul_zero]), err10Kd_def,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hdiff
    have hne : (122 : ZMod 384) ≠ 151 ∧ (67 : ZMod 384) ≠ 151 := by decide
    simp only [Pi.sub_apply, err10XiHat_apply, err10Kd_def, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true, ↓reduceIte, sub_zero, err10Eta_pts.2.2.2.2.2.2.1,
      witness384Delta_apply, witness384DeltaUnit_apply, err10_pz_vals, hne.1, hne.2,
      show (1 : Fin 2) ≠ 0 by decide, false_and, Units.val_one, zero_mul, add_zero]
      at hdiff
    rw [one_mul] at hdiff
    exact pow_ne_zero 2 gf4_gen_ne_zero hdiff
  have hout_eq : ∀ q, q ∉ K → err10XiHat q = err10Eta q := fun q hq ↦
    (isTrappedInCycleSet_iff_eq_outside _ _ _ _ _).mp htrap q hq
  have hrecon_zero : postProcessRecon K 0 err10XiHat = 0 := by
    ext q; rw [postProcessRecon_apply, Pi.zero_apply]; split_ifs with hq
    · rfl
    · rw [hout_eq q hq]
      dsimp only [K] at hq; rw [Finset.mem_coe, ← err10_supp_cols.2] at hq
      exact err10_supp_cols.1 q hq
  have hsys : witness384Delta.mulVec err10Eta = (colRestrictMatrix K witness384Delta).mulVec
      (colRestrictVec K 0) + (colRestrictMatrix Kᶜ witness384Delta).mulVec
      (colRestrictVec Kᶜ err10XiHat) := by
    rw [mulVec_colRestrictMatrix_colRestrictVec, mulVec_colRestrictMatrix_colRestrictVec,
      ← mulVec_add, ← postProcessRecon_eq_colRestrictVec_add, hrecon_zero, err10_mulVec_zero,
      Matrix.mulVec_zero]
  have hres : IsLogicalCSSResidual witness384HX witness384HZ
      (expandVecW gf4 _ err10Eta ∘ witness384QubitEquiv.symm) 0
      (expandVecW gf4 _
        (0 : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly) ∘
        witness384QubitEquiv.symm) 0 := by
    rw [isLogicalCSSResidual_iff, map_zero,
      show (0 : ((ZMod 3 ⊕ ZMod 3) × ZMod 384) × Fin gf4.dim → ZMod 2) ∘
        ⇑witness384QubitEquiv.symm = 0 from rfl,
      add_zero, add_zero]
    rw [witness384HX_def, witness384HZ_def, comp_symm_mem_checkedBy_submatrix_iff,
      mem_checkedBy_expandCompanionZ_iff, comp_symm_mem_euclideanDual_checkedBy_submatrix_iff,
      mem_euclideanDual_checkedBy_expandCompanionX_iff]
    exact ⟨⟨mem_checkedBy_iff.mpr err10_mulVec_zero, Submodule.zero_mem _⟩,
      fun h ↦ hnot_dual h.1⟩
  exact ⟨witness384_hasFullRankUTCBCTwo, h122_0, h122_25, hnot_disj, hne0, hcyc, hnot_dual,
    htrap, hxi_ne, err10_estimate_eq, hsys, hrecon_zero, hres⟩

/-! ### 2. Algorithm 5 Swapped Syndrome Checks (`main.tex:2260, 2270`) -/

/-- **Erratum 11 (`main.tex:2260, 2270`)**: setting $\underline{\xi} = 0, \underline{\zeta} = 0$
on `(witness384Gamma, witness384Delta)`, `ξ_hat := row (0, 0) of witness384Delta` passes the
swapped line-9 guard `H_Γ *ᵥ ξ_hat = 0` while violating the true syndrome `H_Δ *ᵥ ξ_hat = 0` at
`(1, 243)` (`= α ≠ 0`), and `ζ_hat := row (0, 0) of witness384Gamma` passes line 18 `H_Δ *ᵥ ζ_hat
= 0` while violating `H_Γ *ᵥ ζ_hat = 0` at `(1, 366)` (`= 1 ≠ 0`). -/
theorem erratum_alg5_swapped_syndrome_check :
    let ξ_hat : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly :=
      fun q ↦ witness384Delta (0, 0) q
    let ζ_hat : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly :=
      fun q ↦ witness384Gamma (0, 0) q
    witness384Gamma.mulVec ξ_hat = 0 ∧
      (witness384Delta.mulVec ξ_hat) (1, 243) = gf4.gen ∧
      witness384Delta.mulVec ξ_hat ≠ 0 ∧
      witness384Delta.mulVec ζ_hat = 0 ∧
      (witness384Gamma.mulVec ζ_hat) (1, 366) = 1 ∧
      witness384Gamma.mulVec ζ_hat ≠ 0 := by
  intro ξ_hat ζ_hat
  have hGx : witness384Gamma.mulVec ξ_hat = 0 := by
    ext p
    simpa only [ξ_hat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Pi.zero_apply] using
      congr_fun (congr_fun witness384_orthogonality p) (0, 0)
  have hDz : witness384Delta.mulVec ζ_hat = 0 := by
    ext p
    have h0 := congr_fun (congr_fun witness384_orthogonality (0, 0)) p
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h0
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← h0]
    exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  have hDx_val : (witness384Delta.mulVec ξ_hat) (1, 243) = gf4.gen := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hcol : ∀ c : ZMod 3 ⊕ ZMod 3,
        (∑ x : ZMod 384, witness384Delta (1, 243) (c, x) * ξ_hat (c, x)) =
          let x₀ := (protographPermArrayZ 2 tableII384F tableII384G 0 c)⁻¹ 0
          if protographPermArrayZ 2 tableII384F tableII384G 1 c x₀ = 243 then
            (witness384DeltaUnit (1, (c, x₀)) : AdjoinRoot gf4PrimitivePoly) *
              (witness384DeltaUnit (0, (c, x₀)) : AdjoinRoot gf4PrimitivePoly)
          else 0 := fun c ↦ by
      set x₀ := (protographPermArrayZ 2 tableII384F tableII384G 0 c)⁻¹ 0
      rw [Finset.sum_eq_single x₀]
      · simp only [ξ_hat, witness384Delta_apply, show
          protographPermArrayZ 2 tableII384F tableII384G 0 c x₀ = 0 by
            simp only [x₀, Equiv.Perm.inv_def, Equiv.apply_symm_apply], ↓reduceIte]
        split_ifs <;> simp
      · intro x _ hx
        rw [show ξ_hat (c, x) = 0 from by
          simp only [ξ_hat, witness384Delta_apply]
          exact ite_eq_right (fun he ↦ hx (by
            dsimp only [x₀]; rw [← he, Equiv.Perm.inv_def, Equiv.symm_apply_apply])),
          mul_zero]
      · simp
    simp_rw [hcol, Fintype.sum_sum_type,
      show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton]
    have h0L : (protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 0))⁻¹ 0 = 303 ∧
        protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inl 0) 303 = 243 ∧
        par384 303 = 1 := by
      simp only [protographPermArrayZ_inl, inv_inv, tableII384G_apply, tableII384G_inv_apply,
        par384_def, map_ofNat]; decide
    have hno :
        protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inl 1)
          ((protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 1))⁻¹ 0) ≠ 243 ∧
        protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inl 2)
          ((protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 2))⁻¹ 0) ≠ 243 ∧
        protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inr 0)
          ((protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inr 0))⁻¹ 0) ≠ 243 ∧
        protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inr 1)
          ((protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inr 1))⁻¹ 0) ≠ 243 ∧
        protographPermArrayZ 2 tableII384F tableII384G 1 (Sum.inr 2)
          ((protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inr 2))⁻¹ 0) ≠ 243 := by
      simp only [protographPermArrayZ_inl, protographPermArrayZ_inr, inv_inv,
        tableII384F_apply, tableII384F_inv_apply, tableII384G_apply, tableII384G_inv_apply]
      decide
    rw [h0L.1, ite_eq_left h0L.2.1, ite_eq_right hno.1, ite_eq_right hno.2.1,
      ite_eq_right hno.2.2.1, ite_eq_right hno.2.2.2.1, ite_eq_right hno.2.2.2.2]
    simp [witness384DeltaUnit_apply, h0L.2.2]
  have hGz_val : (witness384Gamma.mulVec ζ_hat) (1, 366) = 1 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hcol : ∀ c : ZMod 3 ⊕ ZMod 3,
        (∑ x : ZMod 384, witness384Gamma (1, 366) (c, x) * ζ_hat (c, x)) =
          let x₀ := (protographPermArrayX 2 tableII384F tableII384G 0 c)⁻¹ 0
          if protographPermArrayX 2 tableII384F tableII384G 1 c x₀ = 366 then
            (witness384GammaUnit (1, (c, x₀)) : AdjoinRoot gf4PrimitivePoly) *
              (witness384GammaUnit (0, (c, x₀)) : AdjoinRoot gf4PrimitivePoly)
          else 0 := fun c ↦ by
      set x₀ := (protographPermArrayX 2 tableII384F tableII384G 0 c)⁻¹ 0
      rw [Finset.sum_eq_single x₀]
      · simp only [ζ_hat, witness384Gamma_apply, show
          protographPermArrayX 2 tableII384F tableII384G 0 c x₀ = 0 by
            simp only [x₀, Equiv.Perm.inv_def, Equiv.apply_symm_apply], ↓reduceIte]
        split_ifs <;> simp
      · intro x _ hx
        rw [show ζ_hat (c, x) = 0 from by
          simp only [ζ_hat, witness384Gamma_apply]
          exact ite_eq_right (fun he ↦ hx (by
            dsimp only [x₀]; rw [← he, Equiv.Perm.inv_def, Equiv.symm_apply_apply])),
          mul_zero]
      · simp
    simp_rw [hcol, Fintype.sum_sum_type,
      show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton]
    have h0L : (protographPermArrayX 2 tableII384F tableII384G 0 (Sum.inl 0))⁻¹ 0 = 226 ∧
        protographPermArrayX 2 tableII384F tableII384G 1 (Sum.inl 0) 226 = 366 := by
      simp only [protographPermArrayX_inl, tableII384F_apply, tableII384F_inv_apply]; decide
    have hno :
        protographPermArrayX 2 tableII384F tableII384G 1 (Sum.inl 1)
          ((protographPermArrayX 2 tableII384F tableII384G 0 (Sum.inl 1))⁻¹ 0) ≠ 366 ∧
        protographPermArrayX 2 tableII384F tableII384G 1 (Sum.inl 2)
          ((protographPermArrayX 2 tableII384F tableII384G 0 (Sum.inl 2))⁻¹ 0) ≠ 366 ∧
        protographPermArrayX 2 tableII384F tableII384G 1 (Sum.inr 0)
          ((protographPermArrayX 2 tableII384F tableII384G 0 (Sum.inr 0))⁻¹ 0) ≠ 366 ∧
        protographPermArrayX 2 tableII384F tableII384G 1 (Sum.inr 1)
          ((protographPermArrayX 2 tableII384F tableII384G 0 (Sum.inr 1))⁻¹ 0) ≠ 366 ∧
        protographPermArrayX 2 tableII384F tableII384G 1 (Sum.inr 2)
          ((protographPermArrayX 2 tableII384F tableII384G 0 (Sum.inr 2))⁻¹ 0) ≠ 366 := by
      simp only [protographPermArrayX_inl, protographPermArrayX_inr,
        tableII384F_apply, tableII384F_inv_apply, tableII384G_apply, tableII384G_inv_apply]
      decide
    rw [h0L.1, ite_eq_left h0L.2, ite_eq_right hno.1, ite_eq_right hno.2.1,
      ite_eq_right hno.2.2.1, ite_eq_right hno.2.2.2.1, ite_eq_right hno.2.2.2.2]
    simp [witness384GammaUnit_apply, z3_ne.1.symm]
  exact ⟨hGx, hDx_val,
    fun h0 ↦ gf4_gen_ne_zero (by
      have h1 := congrFun h0 (1, 243); rw [hDx_val, Pi.zero_apply] at h1; exact h1),
    hDz, hGz_val,
    fun h0 ↦ (one_ne_zero : (1 : AdjoinRoot gf4PrimitivePoly) ≠ 0) (by
      have h1 := congrFun h0 (1, 366); rw [hGz_val, Pi.zero_apply] at h1; exact h1)⟩

end Papers.arxiv_2506_15636
end
