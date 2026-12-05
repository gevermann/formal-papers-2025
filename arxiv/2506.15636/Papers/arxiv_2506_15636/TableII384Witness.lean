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

public import Papers.arxiv_2506_15636.PostProcessing

/-!
# Table II $P = 384$, $\mathbb{F}_4$ Joint Intended-Domain Witness

Concrete Table II $P = 384$ realization over $\mathbb{F}_4$ (`gf4`) for `arXiv:2506.15636`:
1. Edge-unit assignments `(witness384GammaUnit, witness384DeltaUnit)` giving orthogonal matrices
   `(witness384Gamma, witness384Delta)`, Property 3 (`HasFullRankUTCBCTwo`), and `[[4608, ≥ 1536]]`
   CSS parameters (`witness384HX`, `witness384HZ`).
2. Full joint intended-domain witness (`witness384_joint_intended_domain_witness`) jointly
   inhabiting APM criteria, Property 3, a nontrivial Hilbert-space CSS codeword `ψ₀ ≠ 0`, exact
   Algorithm 4 recovery on both sides (`u = 2`), Algorithm 5 reconstruction, and quantum state
   restoration.

## Source correspondence

- `main.tex` Table II (`\label{tab:015542_17Apr25}`,
  `main.tex:1524`), Guiding Principles 1–3 (`main.tex:1493–1497`), Section VI.F–G
  (`main.tex:2175–2286`).

## Formalization Notes

None in this module; see `TableII384Errata.lean` for Errata 10–11 on this witness.
-/

public section
namespace Papers.arxiv_2506_15636
open Matrix

private lemma gf4_charP : CharP (AdjoinRoot gf4PrimitivePoly) 2 :=
  (RingHom.charP_iff_charP (algebraMap (ZMod 2) (AdjoinRoot gf4PrimitivePoly)) 2).1
    (ZMod.charP 2)

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by omega
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma z3_ne : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide

/-! ### 1. Parity-Driven $\mathbb{F}_4$ Table II ($P = 384$) Construction and Property 3 -/

/-- Parity projection `ZMod 384 →+* ZMod 2`. -/
def par384 : ZMod 384 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 384) (ZMod 2)

theorem par384_def :
    (par384 : ZMod 384 →+* ZMod 2) = ZMod.castHom (by decide : 2 ∣ 384) (ZMod 2) := by rfl

private lemma par384_tableII384F (k : ZMod 3) (x : ZMod 384) :
    par384 (tableII384F k x) = par384 x := by
  rw [tableII384F_apply]
  have h1 : par384 221 = 1 ∧ par384 358 = 0 ∧ par384 101 = 1 ∧ par384 314 = 0 ∧
      par384 217 = 1 ∧ par384 92 = 0 := by
    simp only [par384_def, map_ofNat]; decide
  rcases zmod3_cases k with rfl | rfl | rfl <;> simp only [↓reduceIte, z3_ne.1, z3_ne.2.1,
    z3_ne.2.2, map_add, map_mul, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2,
    one_mul, add_zero]

private lemma par384_tableII384F_inv (k : ZMod 3) (x : ZMod 384) :
    par384 ((tableII384F k)⁻¹ x) = par384 x := by
  have h := par384_tableII384F k ((tableII384F k)⁻¹ x)
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h.symm

private lemma par384_tableII384G (k : ZMod 3) (x : ZMod 384) :
    par384 (tableII384G k x) = par384 x + (if k = 1 then 0 else 1) := by
  rw [tableII384G_apply]
  have h1 : par384 199 = 1 ∧ par384 303 = 1 ∧ par384 169 = 1 ∧ par384 324 = 0 ∧
      par384 343 = 1 ∧ par384 375 = 1 := by
    simp only [par384_def, map_ofNat]; decide
  rcases zmod3_cases k with rfl | rfl | rfl <;> simp only [↓reduceIte, z3_ne.1, z3_ne.2.1,
    z3_ne.2.2, z3_ne.1.symm, map_add, map_mul, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
    h1.2.2.2.2.1, h1.2.2.2.2.2, one_mul, add_zero]

private lemma par384_tableII384G_inv (k : ZMod 3) (x : ZMod 384) :
    par384 ((tableII384G k)⁻¹ x) = par384 x + (if k = 1 then 0 else 1) := by
  have h := par384_tableII384G k ((tableII384G k)⁻¹ x)
  rw [Equiv.Perm.inv_def] at h ⊢
  rw [Equiv.apply_symm_apply] at h
  symm
  rw [h, add_assoc, show (if k = 1 then (0 : ZMod 2) else 1) +
    (if k = 1 then 0 else 1) = 0 by split_ifs <;> decide, add_zero]

/-- Unit edge assignment `γ` over $\mathbb{F}_4^\times$ on `tableII384` (`(b = 1)`-supported). -/
noncomputable def witness384GammaUnit :
    Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 384) → (AdjoinRoot gf4PrimitivePoly)ˣ :=
  fun p ↦ if p.1 = 1 ∧ ((p.2.1 = Sum.inl 1 ∧ par384 p.2.2 = 1) ∨
      (p.2.1 = Sum.inr 1 ∧ par384 p.2.2 = 0)) then gf4GenUnit else 1

theorem witness384GammaUnit_def : witness384GammaUnit = fun p ↦ if p.1 = 1 ∧
    ((p.2.1 = Sum.inl 1 ∧ par384 p.2.2 = 1) ∨ (p.2.1 = Sum.inr 1 ∧ par384 p.2.2 = 0)) then
      gf4GenUnit else 1 := by rfl

@[simp, grind =] theorem witness384GammaUnit_apply
    (p : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 384)) :
    witness384GammaUnit p = if p.1 = 1 ∧ ((p.2.1 = Sum.inl 1 ∧ par384 p.2.2 = 1) ∨
      (p.2.1 = Sum.inr 1 ∧ par384 p.2.2 = 0)) then gf4GenUnit else 1 := by rfl

/-- Unit edge assignment `δ` over $\mathbb{F}_4^\times$ on `tableII384` (`(b = 0)`-supported). -/
noncomputable def witness384DeltaUnit :
    Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 384) → (AdjoinRoot gf4PrimitivePoly)ˣ :=
  fun p ↦ if p.1 = 0 ∧ ((p.2.1 = Sum.inl 0 ∧ par384 p.2.2 = 1) ∨
      (p.2.1 = Sum.inr 0 ∧ par384 p.2.2 = 0)) then gf4GenUnit else 1

theorem witness384DeltaUnit_def : witness384DeltaUnit = fun p ↦ if p.1 = 0 ∧
    ((p.2.1 = Sum.inl 0 ∧ par384 p.2.2 = 1) ∨ (p.2.1 = Sum.inr 0 ∧ par384 p.2.2 = 0)) then
      gf4GenUnit else 1 := by rfl

@[simp, grind =] theorem witness384DeltaUnit_apply
    (p : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 384)) :
    witness384DeltaUnit p = if p.1 = 0 ∧ ((p.2.1 = Sum.inl 0 ∧ par384 p.2.2 = 1) ∨
      (p.2.1 = Sum.inr 0 ∧ par384 p.2.2 = 0)) then gf4GenUnit else 1 := by rfl

/-- Non-binary `768 × 2304` parity-check matrix $H_\Gamma$ over $\mathbb{F}_4$. -/
noncomputable def witness384Gamma :
    Matrix (Fin 2 × ZMod 384) ((ZMod 3 ⊕ ZMod 3) × ZMod 384) (AdjoinRoot gf4PrimitivePoly) :=
  matrixOfUnitsEdgeVec (protographPermArrayX 2 tableII384F tableII384G) witness384GammaUnit

theorem witness384Gamma_def : witness384Gamma =
    matrixOfUnitsEdgeVec (protographPermArrayX 2 tableII384F tableII384G) witness384GammaUnit := by
  rfl

@[simp, grind =] theorem witness384Gamma_apply (p : Fin 2 × ZMod 384)
    (q : (ZMod 3 ⊕ ZMod 3) × ZMod 384) : witness384Gamma p q =
      if protographPermArrayX 2 tableII384F tableII384G p.1 q.1 q.2 = p.2 then
        (witness384GammaUnit (p.1, q) : AdjoinRoot gf4PrimitivePoly) else 0 :=
  matrixOfUnitsEdgeVec_apply _ _ p q

/-- Non-binary `768 × 2304` parity-check matrix $H_\Delta$ over $\mathbb{F}_4$. -/
noncomputable def witness384Delta :
    Matrix (Fin 2 × ZMod 384) ((ZMod 3 ⊕ ZMod 3) × ZMod 384) (AdjoinRoot gf4PrimitivePoly) :=
  matrixOfUnitsEdgeVec (protographPermArrayZ 2 tableII384F tableII384G) witness384DeltaUnit

theorem witness384Delta_def : witness384Delta =
    matrixOfUnitsEdgeVec (protographPermArrayZ 2 tableII384F tableII384G) witness384DeltaUnit := by
  rfl

@[simp, grind =] theorem witness384Delta_apply (p : Fin 2 × ZMod 384)
    (q : (ZMod 3 ⊕ ZMod 3) × ZMod 384) : witness384Delta p q =
      if protographPermArrayZ 2 tableII384F tableII384G p.1 q.1 q.2 = p.2 then
        (witness384DeltaUnit (p.1, q) : AdjoinRoot gf4PrimitivePoly) else 0 :=
  matrixOfUnitsEdgeVec_apply _ _ p q

private def gFlag384 (b : Fin 2) (c : ZMod 3 ⊕ ZMod 3) (p : ZMod 2) : Bool :=
  b == 1 && ((c == Sum.inl 1 && p == 1) || (c == Sum.inr 1 && p == 0))

private def dFlag384 (b : Fin 2) (c : ZMod 3 ⊕ ZMod 3) (p : ZMod 2) : Bool :=
  b == 0 && ((c == Sum.inl 0 && p == 1) || (c == Sum.inr 0 && p == 0))

private lemma witness384GammaUnit_eq_flag (b : Fin 2) (c : ZMod 3 ⊕ ZMod 3) (x : ZMod 384) :
    witness384GammaUnit (b, (c, x)) =
      gf4GenUnit ^ (if gFlag384 b c (par384 x) then 1 else 0) := by
  have hb : gFlag384 b c (par384 x) = true ↔
      b = 1 ∧ ((c = Sum.inl 1 ∧ par384 x = 1) ∨ (c = Sum.inr 1 ∧ par384 x = 0)) := by
    simp [gFlag384]
  simp only [witness384GammaUnit_apply, ← hb]; split_ifs <;> simp

private lemma witness384DeltaUnit_eq_flag (b : Fin 2) (c : ZMod 3 ⊕ ZMod 3) (x : ZMod 384) :
    witness384DeltaUnit (b, (c, x)) =
      gf4GenUnit ^ (if dFlag384 b c (par384 x) then 1 else 0) := by
  have hb : dFlag384 b c (par384 x) = true ↔
      b = 0 ∧ ((c = Sum.inl 0 ∧ par384 x = 1) ∨ (c = Sum.inr 0 ∧ par384 x = 0)) := by
    simp [dFlag384]
  simp only [witness384DeltaUnit_apply, ← hb]; split_ifs <;> simp

private lemma witness384_pair_prod_eq (b₁ b₂ : Fin 2) (r₁ : ZMod 384) (i : ZMod 3) :
    let j := (b₁.val : ZMod 3) + (b₂.val : ZMod 3) - i
    let xL := (protographPermArrayX 2 tableII384F tableII384G b₁ (Sum.inl i))⁻¹ r₁
    let xR := (protographPermArrayX 2 tableII384F tableII384G b₁ (Sum.inr j))⁻¹ r₁
    (protographPermArrayZ 2 tableII384F tableII384G b₂ (Sum.inl i) xL =
        protographPermArrayZ 2 tableII384F tableII384G b₂ (Sum.inr j) xR) ∧
      witness384GammaUnit (b₁, (Sum.inl i, xL)) * witness384DeltaUnit (b₂, (Sum.inl i, xL)) =
        witness384GammaUnit (b₁, (Sum.inr j, xR)) * witness384DeltaUnit (b₂, (Sum.inr j, xR)) := by
  intro j xL xR
  have hcomm : Commute (tableII384F (i - (b₁.val : ZMod 3)))
      (tableII384G ((b₂.val : ZMod 3) - i)) :=
    (isOrthogonalProtographPair_two_three_iff tableII384F tableII384G).mp
      satisfiesAPMCriteria_tableII384.orthogonal _ _
  have hxL : xL = (tableII384F (i - (b₁.val : ZMod 3)))⁻¹ r₁ := by
    simp only [xL, protographPermArrayX_inl]
  have hxR : xR = (tableII384G ((b₂.val : ZMod 3) - i))⁻¹ r₁ := by
    simp only [xR, protographPermArrayX_inr, j]
    rw [show (b₁.val : ZMod 3) + (b₂.val : ZMod 3) - i - (b₁.val : ZMod 3) =
      (b₂.val : ZMod 3) - i by ring]
  have hrow : protographPermArrayZ 2 tableII384F tableII384G b₂ (Sum.inl i) xL =
      protographPermArrayZ 2 tableII384F tableII384G b₂ (Sum.inr j) xR := by
    simp only [protographPermArrayZ_inl, protographPermArrayZ_inr, hxL, hxR, neg_sub,
      show -(j - (b₂.val : ZMod 3)) = i - (b₁.val : ZMod 3) by dsimp [j]; ring]
    simpa only [Equiv.Perm.mul_apply] using
      congr_fun (congr_arg DFunLike.coe (commute_inv_triple hcomm).1.eq.symm) r₁
  have hpL : par384 xL = par384 r₁ := hxL ▸ par384_tableII384F_inv _ r₁
  have hpR : par384 xR = par384 r₁ + (if (b₂.val : ZMod 3) - i = 1 then 0 else 1) :=
    hxR ▸ par384_tableII384G_inv _ r₁
  have hflag : ∀ (c₁ c₂ : Fin 2) (k : ZMod 3) (p : ZMod 2),
      (if gFlag384 c₁ (Sum.inl k) p then 1 else 0) +
        (if dFlag384 c₂ (Sum.inl k) p then 1 else 0) =
      (if gFlag384 c₁ (Sum.inr ((c₁.val : ZMod 3) + (c₂.val : ZMod 3) - k))
          (p + if (c₂.val : ZMod 3) - k = 1 then 0 else 1) then 1 else 0) +
        (if dFlag384 c₂ (Sum.inr ((c₁.val : ZMod 3) + (c₂.val : ZMod 3) - k))
          (p + if (c₂.val : ZMod 3) - k = 1 then 0 else 1) then 1 else 0) := by
    decide
  refine ⟨hrow, ?_⟩
  rw [witness384GammaUnit_eq_flag, witness384DeltaUnit_eq_flag,
    witness384GammaUnit_eq_flag, witness384DeltaUnit_eq_flag, hpL, hpR, ← pow_add, ← pow_add]
  exact congrArg (gf4GenUnit ^ ·) (hflag b₁ b₂ i (par384 r₁))

/-- **Orthogonality (`H_Γ * H_Δᵀ = 0`)** for the Table II $P = 384$, $\mathbb{F}_4$ witness. -/
theorem witness384_orthogonality : witness384Gamma * witness384Deltaᵀ = 0 := by
  have := gf4_charP
  ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type]
  have hcol : ∀ c : ZMod 3 ⊕ ZMod 3,
      (∑ x : ZMod 384, witness384Gamma (b₁, r₁) (c, x) * witness384Deltaᵀ (c, x) (b₂, r₂)) =
        let x₀ := (protographPermArrayX 2 tableII384F tableII384G b₁ c)⁻¹ r₁
        if protographPermArrayZ 2 tableII384F tableII384G b₂ c x₀ = r₂ then
          (witness384GammaUnit (b₁, (c, x₀)) : AdjoinRoot gf4PrimitivePoly) *
            (witness384DeltaUnit (b₂, (c, x₀)) : AdjoinRoot gf4PrimitivePoly)
        else 0 := fun c ↦ by
    set x₀ := (protographPermArrayX 2 tableII384F tableII384G b₁ c)⁻¹ r₁
    rw [Finset.sum_eq_single x₀]
    · rw [Matrix.transpose_apply, witness384Gamma_apply, witness384Delta_apply,
        ite_eq_left (by simp only [x₀, Equiv.Perm.inv_def, Equiv.apply_symm_apply])]
      dsimp only; split_ifs <;> simp
    · intro x _ hx
      rw [witness384Gamma_apply, ite_eq_right (fun he ↦ hx (by
        dsimp only at he; dsimp only [x₀]; rw [← he, Equiv.Perm.inv_def, Equiv.symm_apply_apply])),
        zero_mul]
    · simp
  simp_rw [hcol]
  rw [Fintype.sum_sum_type]
  conv_lhs =>
    rhs
    rw [← Equiv.sum_comp (Equiv.subLeft ((b₁.val : ZMod 3) + (b₂.val : ZMod 3)))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨hrow, hunit⟩ := witness384_pair_prod_eq b₁ b₂ r₁ i
  simp only [Equiv.subLeft_apply]
  have hU := congrArg (fun u : (AdjoinRoot gf4PrimitivePoly)ˣ ↦
    (u : AdjoinRoot gf4PrimitivePoly)) hunit
  simp only [Units.val_mul] at hU
  simp only [hrow, hU, CharTwo.add_self_eq_zero]

/-- **Property 3 (`HasFullRankUTCBCTwo`)** for `(witness384Gamma, witness384Delta)` via `A₂`/`B₂`.
-/
theorem witness384_hasFullRankUTCBCTwo :
    HasFullRankUTCBCTwo tableII384F tableII384G witness384GammaUnit witness384DeltaUnit := by
  have := gf4_charP
  have hcomm : ∀ i j : ZMod 3, Commute (tableII384F i) (tableII384G j) :=
    (isOrthogonalProtographPair_two_three_iff tableII384F tableII384G).mp
      satisfiesAPMCriteria_tableII384.orthogonal
  have hdist := egirth_tableII384_eq_twelve.2.2.2
  rw [hasFullRankUTCBCTwo_iff_congruenceMatrix_ne_zero tableII384F tableII384G
    isPrimitiveElement_gf4GenUnit (fun _ _ ↦ (hcomm _ _).symm) (fun _ _ ↦ hcomm _ _)
    (hdist 2).2 (hdist 2).1]
  have hz3_univ : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hlog_eq (p : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 384)) :
      ((logEdgeVec isPrimitiveElement_gf4GenUnit witness384GammaUnit p : ZMod 3) =
        if p.1 = 1 ∧ ((p.2.1 = Sum.inl 1 ∧ par384 p.2.2 = 1) ∨
            (p.2.1 = Sum.inr 1 ∧ par384 p.2.2 = 0)) then 1 else 0) ∧
      ((logEdgeVec isPrimitiveElement_gf4GenUnit witness384DeltaUnit p : ZMod 3) =
        if p.1 = 0 ∧ ((p.2.1 = Sum.inl 0 ∧ par384 p.2.2 = 1) ∨
            (p.2.1 = Sum.inr 0 ∧ par384 p.2.2 = 0)) then 1 else 0) := by
    simp only [logEdgeVec_apply, witness384GammaUnit_apply, witness384DeltaUnit_apply]
    constructor <;> split_ifs <;> simp [discreteLog_self, discreteLog_one]
  refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [congruenceMatrixA2_eq_B2_dualPermSeq, congruenceMatrixB2_def,
      signedQuarterMatrix_protographRowVecX_mulVec_apply]
    simp only [utcbcCycleEdge₀_apply, utcbcCycleEdge₁_apply, utcbcCycleEdge₂_apply,
      utcbcCycleEdge₃_apply, utcbcColL_apply, utcbcColR_apply, dualPermSeq_at, inv_inv,
      (hlog_eq _).1]
    rw [hz3_univ, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton]
    have hp1 : -(2 - (1 : ZMod 3) - 2) = 1 := by decide
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false, false_or,
      and_false, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, zero_add, neg_zero, sub_zero,
      sub_self, z3_ne.2.2, z3_ne.1.symm, hp1, par384_tableII384G, par384_tableII384F,
      add_zero, zero_sub]
    rcases zmod2_cases (par384 r) with hr | hr <;> (simp only [hr]; decide)
  · rw [congruenceMatrixB2_def, signedQuarterMatrix_protographRowVecX_mulVec_apply]
    simp only [utcbcCycleEdge₀_apply, utcbcCycleEdge₁_apply, utcbcCycleEdge₂_apply,
      utcbcCycleEdge₃_apply, utcbcColL_apply, utcbcColR_apply, (hlog_eq _).2]
    rw [hz3_univ, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton]
    have hs1 : (2 : ZMod 3) - 2 = 0 := by decide
    have hs3 : (0 : ZMod 3) - 2 = 1 := by decide
    have hs4 : (1 : ZMod 3) - 2 = 2 := by decide
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false, false_or,
      and_false, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, sub_zero, hs1, hs3, hs4,
      par384_tableII384F_inv, par384_tableII384G_inv, add_zero, sub_zero, neg_zero, z3_ne.1,
      z3_ne.2.1, z3_ne.1.symm]
    rcases zmod2_cases (par384 r) with hr | hr <;> (simp only [hr]; decide)

theorem witness384_qubit_card :
    Fintype.card ((ZMod 3 ⊕ ZMod 3) × ZMod 384) * gf4.dim = 4608 := by
  simp [ZMod.card, gf4_dim]

/-- Physical qubit reindexing equivalence into `Fin 4608` for the `P = 384`, $\mathbb{F}_4$ code.
-/
noncomputable def witness384QubitEquiv : ((ZMod 3 ⊕ ZMod 3) × ZMod 384) × Fin gf4.dim ≃ Fin 4608 :=
  (blockQubitEquiv ((ZMod 3 ⊕ ZMod 3) × ZMod 384) gf4.dim).trans (finCongr witness384_qubit_card)

theorem witness384QubitEquiv_def : witness384QubitEquiv =
    (blockQubitEquiv ((ZMod 3 ⊕ ZMod 3) × ZMod 384) gf4.dim).trans
      (finCongr witness384_qubit_card) := by
  delta witness384QubitEquiv; congr 1

/-- Binary $X$-check matrix `1536 × 4608` over `ZMod 2` for the `P = 384`, $\mathbb{F}_4$ code. -/
noncomputable def witness384HX :
    Matrix ((Fin 2 × ZMod 384) × Fin gf4.dim) (Fin 4608) (ZMod 2) :=
  (expandCompanionX gf4 witness384Gamma).submatrix id witness384QubitEquiv.symm

theorem witness384HX_def : witness384HX =
    (expandCompanionX gf4 witness384Gamma).submatrix id witness384QubitEquiv.symm := by rfl

@[simp, grind =] theorem witness384HX_apply (i : (Fin 2 × ZMod 384) × Fin gf4.dim)
    (j : Fin 4608) : witness384HX i j =
      expandCompanionX gf4 witness384Gamma i (witness384QubitEquiv.symm j) := by rfl

/-- Binary $Z$-check matrix `1536 × 4608` over `ZMod 2` for the `P = 384`, $\mathbb{F}_4$ code. -/
noncomputable def witness384HZ :
    Matrix ((Fin 2 × ZMod 384) × Fin gf4.dim) (Fin 4608) (ZMod 2) :=
  (expandCompanionZ gf4 witness384Delta).submatrix id witness384QubitEquiv.symm

theorem witness384HZ_def : witness384HZ =
    (expandCompanionZ gf4 witness384Delta).submatrix id witness384QubitEquiv.symm := by rfl

@[simp, grind =] theorem witness384HZ_apply (i : (Fin 2 × ZMod 384) × Fin gf4.dim)
    (j : Fin 4608) : witness384HZ i j =
      expandCompanionZ gf4 witness384Delta i (witness384QubitEquiv.symm j) := by rfl

/-- CSS parameters `[[4608, ≥ 1536]]` for `(witness384HX, witness384HZ)`. -/
theorem witness384_css_params :
    witness384HX * witness384HZᵀ = 0 ∧
      witness384HX.rank ≤ 1536 ∧ witness384HZ.rank ≤ 1536 ∧
      1536 ≤ 4608 - witness384HX.rank - witness384HZ.rank ∧
      2 ^ 1536 ≤ Module.finrank ℂ (cssCodeSpace witness384HX witness384HZ) := by
  have horth0 : expandCompanionX gf4 witness384Gamma *
      (expandCompanionZ gf4 witness384Delta)ᵀ = 0 :=
    (expandCompanionX_mul_transpose_expandCompanionZ_eq_zero_iff gf4 witness384Gamma
      witness384Delta).mpr witness384_orthogonality
  have horth : witness384HX * witness384HZᵀ = 0 := by
    rw [witness384HX_def, witness384HZ_def, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      horth0]
    ext; rfl
  have hrcard : Fintype.card ((Fin 2 × ZMod 384) × Fin gf4.dim) = 1536 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      Fintype.card_fin, gf4_dim]
  have hrX : witness384HX.rank ≤ 1536 := hrcard ▸ Matrix.rank_le_card_height witness384HX
  have hrZ : witness384HZ.rank ≤ 1536 := hrcard ▸ Matrix.rank_le_card_height witness384HZ
  have hk : 1536 ≤ 4608 - witness384HX.rank - witness384HZ.rank := by omega
  have hfin : 2 ^ 1536 ≤ Module.finrank ℂ (cssCodeSpace witness384HX witness384HZ) := by
    rw [finrank_cssCodeSpace horth]; gcongr
  exact ⟨horth, hrX, hrZ, hk, hfin⟩

/-! ### 2. Full Joint Intended-Domain Witness (`u = 2`, Hilbert-Space Restoration) -/

/-- **Joint Intended-Domain Witness**: `(tableII384F, tableII384G)` together with `(witness384Gamma,
witness384Delta)` over $\mathbb{F}_4$ jointly satisfy APM design criteria, girth 12, distinct
UTCBC rows, $H_\Gamma H_\Delta^\top = 0$, Property 3 (`HasFullRankUTCBCTwo`), a nonzero CSS
codeword `ψ₀ ≠ 0`, non-convergent trapped BP stagnation inside `u(0)` on both sides (`u = 2`),
exact Algorithm 4 cycle-set recovery, Algorithm 5 reconstruction, and Hilbert-space CSS quantum
state restoration. -/
theorem witness384_joint_intended_domain_witness :
    let H_Γ := witness384Gamma
    let H_Δ := witness384Delta
    let e := blockQubitEquiv ((ZMod 3 ⊕ ZMod 3) × ZMod 384) gf4.dim
    let H_X := (expandCompanionX gf4 H_Γ).submatrix id e.symm
    let H_Z := (expandCompanionZ gf4 H_Δ).submatrix id e.symm
    let ξ₀ : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly := 0
    let ζ₀ : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly := 0
    let K_dX : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod 384) :=
      {utcbcColEmbedX tableII384F tableII384G 0 0 (Sum.inl 0),
       utcbcColEmbedX tableII384F tableII384G 0 0 (Sum.inl 1)}
    let K_dZ : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod 384) :=
      {utcbcColEmbedX (dualPermSeq tableII384G) (dualPermSeq tableII384F) 0 0 (Sum.inl 0),
       utcbcColEmbedX (dualPermSeq tableII384G) (dualPermSeq tableII384F) 0 0 (Sum.inl 1)}
    let ξ_hat : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly :=
      fun q ↦ if q ∈ K_dX then 1 else 0
    let ζ_hat : (ZMod 3 ⊕ ZMod 3) × ZMod 384 → AdjoinRoot gf4PrimitivePoly :=
      fun q ↦ if q ∈ K_dZ then 1 else 0
    SatisfiesAPMCriteria (by decide) tableII384F tableII384G ∧
      H_Γ * H_Δᵀ = 0 ∧
      HasFullRankUTCBCTwo tableII384F tableII384G witness384GammaUnit witness384DeltaUnit ∧
      H_Δ.mulVec ξ_hat ≠ H_Δ.mulVec ξ₀ ∧
      H_Γ.mulVec ζ_hat ≠ H_Γ.mulVec ζ₀ ∧
      estimateCycleSet tableII384F tableII384G 2 K_dX = some {(0, 0)} ∧
      estimateCycleSetX tableII384F tableII384G 2 K_dZ = some {(0, 0)} ∧
      ∃ (ψ₀ : QuantumInformation.QubitSpace
          (Fintype.card ((ZMod 3 ⊕ ZMod 3) × ZMod 384) * gf4.dim)) (ξ_out ζ_out : _),
        ψ₀ ≠ 0 ∧ ψ₀ ∈ cssCodeSpace H_X H_Z ∧
        postProcessStep tableII384F tableII384G H_Γ H_Δ 2
          (H_Δ.mulVec ξ₀) (H_Γ.mulVec ζ₀) K_dX K_dZ ξ_hat ζ_hat = some (ξ_out, ζ_out) ∧
        H_Δ.mulVec ξ_out = H_Δ.mulVec ξ₀ ∧ H_Γ.mulVec ζ_out = H_Γ.mulVec ζ₀ ∧
        ξ₀ + ξ_out ∈ H_Γ.checkedBy.euclideanDual ∧ ζ₀ + ζ_out ∈ H_Δ.checkedBy.euclideanDual ∧
        ∀ k k_hat : ZMod 4, ∃ k_res : ZMod 4,
          (pauliStringOp k_hat (expandVecW gf4 _ ξ_out ∘ e.symm)
              (expandVecV gf4 _ ζ_out ∘ e.symm)).adjoint
            (pauliStringOp k (expandVecW gf4 _ ξ₀ ∘ e.symm)
              (expandVecV gf4 _ ζ₀ ∘ e.symm) ψ₀) =
            ((Complex.I : ℂ) ^ k_res.val) • ψ₀ ∧ ‖(Complex.I : ℂ) ^ k_res.val‖ = 1 := by
  have := gf4_charP
  intro H_Γ H_Δ e H_X H_Z ξ₀ ζ₀ K_dX K_dZ ξ_hat ζ_hat
  have h12 := egirth_tableII384_eq_twelve
  have hneX : utcbcColEmbedX tableII384F tableII384G 0 0 (Sum.inl 0) ≠
      utcbcColEmbedX tableII384F tableII384G 0 0 (Sum.inl 1) := by
    intro h; have h1 := congrArg Prod.fst h
    simp only [utcbcColEmbedX_inl, Sum.inl.injEq] at h1
    exact absurd h1.symm z3_ne.1
  have hneZ : utcbcColEmbedX (dualPermSeq tableII384G) (dualPermSeq tableII384F) 0 0 (Sum.inl 0) ≠
      utcbcColEmbedX (dualPermSeq tableII384G) (dualPermSeq tableII384F) 0 0 (Sum.inl 1) := by
    intro h; have h1 := congrArg Prod.fst h
    simp only [utcbcColEmbedX_inl, Sum.inl.injEq] at h1
    exact absurd h1.symm z3_ne.1
  have hsubX : K_dX ⊆ utcbcCycleCols tableII384F tableII384G 0 0 := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 0, rfl⟩
    · rw [Finset.mem_singleton.mp hq]; exact mem_utcbcCycleCols_iff.mpr ⟨Sum.inl 1, rfl⟩
  have hsubZ : K_dZ ⊆ utcbcCycleColsX tableII384F tableII384G 0 0 := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact mem_utcbcCycleColsX_iff.mpr ⟨Sum.inl 0, rfl⟩
    · rw [Finset.mem_singleton.mp hq]; exact mem_utcbcCycleColsX_iff.mpr ⟨Sum.inl 1, rfl⟩
  have hestX : estimateCycleSet tableII384F tableII384G 2 K_dX = some {(0, 0)} :=
    satisfiesAPMCriteria_tableII384.estimateCycleSet_single_eq_some (by decide) hsubX
      (by rw [Finset.inter_eq_right.mpr hsubX, Finset.card_pair hneX])
  have hestZ : estimateCycleSetX tableII384F tableII384G 2 K_dZ = some {(0, 0)} :=
    satisfiesAPMCriteria_tableII384.estimateCycleSetX_single_eq_some (by decide) hsubZ
      (by rw [Finset.inter_eq_right.mpr hsubZ, Finset.card_pair hneZ])
  have htrapX : IsTrappedInCycleSet tableII384F tableII384G {(0, 0)} ξ₀ ξ_hat :=
    (isTrappedInCycleSet_iff_eq_outside _ _ _ _ _).mpr fun q hq ↦ by
      rw [cycleSetCols_singleton] at hq
      simp only [ξ_hat, ξ₀, Pi.zero_apply, ite_eq_right_iff]
      intro hmem; exact absurd (hsubX hmem) hq
  have htrapZ : IsTrappedInCycleSet (dualPermSeq tableII384G) (dualPermSeq tableII384F)
      {(0, 0)} ζ₀ ζ_hat :=
    (isTrappedInCycleSet_iff_eq_outside _ _ _ _ _).mpr fun q hq ↦ by
      rw [cycleSetCols_singleton] at hq
      simp only [ζ_hat, ζ₀, Pi.zero_apply, ite_eq_right_iff]
      intro hmem; exact absurd (utcbcCycleColsX_def tableII384F tableII384G 0 0 ▸ hsubZ hmem) hq
  have hmX : H_Δ.mulVec ξ_hat ≠ H_Δ.mulVec ξ₀ := by
    intro heq
    let r₀ := utcbcRowL tableII384F tableII384G 0 0 0 0
    have hr := congrFun heq (0, r₀)
    have h00 : protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 0)
        (utcbcColL tableII384F 0 0 0) = r₀ := by
      simp [r₀, protographPermArrayZ_inl, utcbcRowL_apply, utcbcColL_apply]
    have h01 : protographPermArrayZ 2 tableII384F tableII384G 0 (Sum.inl 1)
        (utcbcColL tableII384F 0 0 1) ≠ r₀ := by
      intro hc
      have hinj := (h12.2.2.2 0).1.utcbcRowL_injective 0 0
      exact absurd (hinj (by simpa [r₀, protographPermArrayZ_inl, utcbcRowL_apply,
        utcbcColL_apply] using hc)) z3_ne.1
    have hk0 : ξ_hat (utcbcColEmbedX tableII384F tableII384G 0 0 (Sum.inl 0)) = 1 :=
      ite_eq_left (Finset.mem_insert_self _ _)
    have hk1 : ξ_hat (utcbcColEmbedX tableII384F tableII384G 0 0 (Sum.inl 1)) = 1 :=
      ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec_zero, Pi.zero_apply,
      ← Finset.sum_subset (Finset.subset_univ K_dX) (fun q _ hq ↦ by simp [ξ_hat, hq]),
      Finset.sum_pair hneX, hk0, hk1, mul_one, mul_one] at hr
    simp only [H_Δ, witness384Delta_apply, utcbcColEmbedX_inl, h00, ↓reduceIte,
      ite_eq_right h01, add_zero] at hr
    exact Units.ne_zero _ hr
  have hmZ : H_Γ.mulVec ζ_hat ≠ H_Γ.mulVec ζ₀ := by
    intro heq
    let r₀ := utcbcRowL (dualPermSeq tableII384G) (dualPermSeq tableII384F) 0 0 0 0
    have hr := congrFun heq (0, r₀)
    have hdX : protographPermArrayX 2 tableII384F tableII384G =
        protographPermArrayZ 2 (dualPermSeq tableII384G) (dualPermSeq tableII384F) := by
      rw [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq, dualPermSeq_dualPermSeq,
        dualPermSeq_dualPermSeq]
    have h00 : protographPermArrayX 2 tableII384F tableII384G 0 (Sum.inl 0)
        (utcbcColL (dualPermSeq tableII384G) 0 0 0) = r₀ := by
      rw [hdX]; simp [r₀, protographPermArrayZ_inl, utcbcRowL_apply, utcbcColL_apply]
    have h01 : protographPermArrayX 2 tableII384F tableII384G 0 (Sum.inl 1)
        (utcbcColL (dualPermSeq tableII384G) 0 0 1) ≠ r₀ := by
      intro hc; rw [hdX] at hc
      have hinj := ((hasDistinctUTCBCRowsZ_iff tableII384F tableII384G 0).mp
        (h12.2.2.2 0).2).utcbcRowL_injective 0 0
      exact absurd (hinj (by simpa [r₀, protographPermArrayZ_inl, utcbcRowL_apply,
        utcbcColL_apply] using hc)) z3_ne.1
    have hk0 : ζ_hat (utcbcColEmbedX (dualPermSeq tableII384G) (dualPermSeq tableII384F)
        0 0 (Sum.inl 0)) = 1 := ite_eq_left (Finset.mem_insert_self _ _)
    have hk1 : ζ_hat (utcbcColEmbedX (dualPermSeq tableII384G) (dualPermSeq tableII384F)
        0 0 (Sum.inl 1)) = 1 := ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec_zero, Pi.zero_apply,
      ← Finset.sum_subset (Finset.subset_univ K_dZ) (fun q _ hq ↦ by simp [ζ_hat, hq]),
      Finset.sum_pair hneZ, hk0, hk1, mul_one, mul_one] at hr
    simp only [H_Γ, witness384Gamma_apply, utcbcColEmbedX_inl, h00, ↓reduceIte,
      ite_eq_right h01, add_zero] at hr
    exact Units.ne_zero _ hr
  have horth_bin : expandCompanionX gf4 H_Γ * (expandCompanionZ gf4 H_Δ)ᵀ = 0 :=
    (expandCompanionX_mul_transpose_expandCompanionZ_eq_zero_iff gf4 H_Γ H_Δ).mpr
      witness384_orthogonality
  have hfin : 2 ≤ Module.finrank ℂ (cssCodeSpace H_X H_Z) := by
    have hcard : Fintype.card ((Fin 2 × ZMod 384) × Fin gf4.dim) = 1536 := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card,
        Fintype.card_fin, gf4_dim]
    have hrX : (expandCompanionX gf4 H_Γ).rank ≤ 1536 :=
      hcard ▸ Matrix.rank_le_card_height (expandCompanionX gf4 H_Γ)
    have hrZ : (expandCompanionZ gf4 H_Δ).rank ≤ 1536 :=
      hcard ▸ Matrix.rank_le_card_height (expandCompanionZ gf4 H_Δ)
    rw [finrank_cssCodeSpace_of_equiv e horth_bin, witness384_qubit_card]
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (4608 - (expandCompanionX gf4 H_Γ).rank - (expandCompanionZ gf4 H_Δ).rank) :=
          Nat.pow_le_pow_right (by decide) (by omega)
  have hne_bot : cssCodeSpace H_X H_Z ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot ℂ] at hfin; omega
  obtain ⟨ψ₀, hψ₀, hψ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨ξ_out, ζ_out, hstep⟩ := postProcessStep_eq_some_of_trapped (H_Γ := H_Γ) (H_Δ := H_Δ)
    rfl rfl (Or.inr ⟨{(0, 0)}, hestX, htrapX⟩) (Or.inr ⟨{(0, 0)}, hestZ, htrapZ⟩)
  obtain ⟨hs1, hs2, hdeg1, hdeg2⟩ := postProcessStep_single_sound
    satisfiesAPMCriteria_tableII384.orthogonal (le_trans (by norm_num) h12.2.1.symm.le)
    (le_trans (by norm_num) h12.2.2.1.symm.le) witness384_orthogonality
    witness384_hasFullRankUTCBCTwo hstep (by simp) (by simp) htrapX htrapZ (fun _ ↦ hestX)
    (fun _ ↦ hestZ)
  refine ⟨satisfiesAPMCriteria_tableII384, witness384_orthogonality, witness384_hasFullRankUTCBCTwo,
    hmX, hmZ, hestX, hestZ, ψ₀, ξ_out, ζ_out, hψ₀_ne, hψ₀, hstep, hs1, hs2, hdeg1, hdeg2,
    fun k k_hat ↦ postProcessStep_state_restoration gf4 satisfiesAPMCriteria_tableII384.orthogonal
      (le_trans (by norm_num) h12.2.1.symm.le) (le_trans (by norm_num) h12.2.2.1.symm.le)
      witness384_orthogonality witness384_hasFullRankUTCBCTwo hstep ⟨{(0, 0)}, htrapX,
        fun _ ha _ hb hab ↦ absurd (Finset.mem_singleton.mp ha ▸ Finset.mem_singleton.mp hb ▸ rfl)
          hab, fun _ ↦ hestX⟩
      ⟨{(0, 0)}, htrapZ, fun _ ha _ hb hab ↦
        absurd (Finset.mem_singleton.mp ha ▸ Finset.mem_singleton.mp hb ▸ rfl) hab, fun _ ↦ hestZ⟩
      hψ₀ k k_hat⟩

end Papers.arxiv_2506_15636
end
