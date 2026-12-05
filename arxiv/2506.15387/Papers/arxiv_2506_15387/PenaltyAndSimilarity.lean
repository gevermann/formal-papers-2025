module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhui Zhang, Patrick Jaillet,
   "Multi-Timescale Primal Dual Hybrid Gradient with Application to Distributed Optimization",
   arXiv:2506.15387, https://arxiv.org/abs/2506.15387. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15387.ConsensusAndSimilarity

/-!
# Penalty Requirements, Function Similarity, and Initialization Bounds

Duality-gap suboptimality bounds, generalized smallest nonzero singular
value `\sigma_{\min}^+(K_s)` (`main_v2.tex` line 973), orthogonal block projector decomposition and
penalty bounds, block and global function similarity, general non-orthogonal penalty bounds,
Euclidean dual-norm Bregman radius, and initialization distance bounds.

## Main declarations

* `Papers.arxiv_2506_15387.add_blockSumEReal_le_add_iSup_realDualityGap`,
  `Papers.arxiv_2506_15387.le_add_iSup_realDualityGap_of_nonneg`:
  Lemma 4.2.
* `Papers.arxiv_2506_15387.minNonzeroSingularVal`,
  `Papers.arxiv_2506_15387.minNonzeroSingularVal_pos`,
  `Papers.arxiv_2506_15387.minNonzeroSingularVal_mul_le`: `\sigma_{\min}^+(K_s)`.
* `Papers.arxiv_2506_15387.sub_consensusProj_eq_sum_blockProj`,
  `Papers.arxiv_2506_15387.isEpsDeltaSolution_of_orthogonal_penalty`:
  Lemma 4.3.
* `Papers.arxiv_2506_15387.IsBlockFunctionSimilar`,
  `Papers.arxiv_2506_15387.IsGlobalFunctionSimilar`,
  `Papers.arxiv_2506_15387.isEpsDeltaSolution_of_general_penalty`,
  `Papers.arxiv_2506_15387.sup_bregmanDivergence_halfNormSq_scaledDualNorm`:
  Definition 4.1, Corollary 4.1, and dual
  Bregman radius.
* `Papers.arxiv_2506_15387.good_init_norm_sub_le`,
  `Papers.arxiv_2506_15387.good_init_norm_sub_le_global`: Lemma 4.4.

## Source correspondence

Read against `arXiv:2506.15387v2` (`main_v2.tex`), Section 4.3–4.5.

## Formalization notes

* Lemma 4.2 (`\label{lm:eps-subopt}`, `main_v2.tex:943-949`): the paper states
  `F(X) ≤ F(Xhat) + sup_{Y' ∈ dom(R^*)} G(X, Y; Xhat, Y')` assuming only properness, convexity,
  lower semicontinuity, and `R(0) = 0`. Without `0 ≤ R(K X)`, the inequality fails; see
  `lm_eps_subopt_neg_penalty_counterexample` for a 1D counterexample with `R(u) = u` and
  `le_add_iSup_realDualityGap_ereal` for the sharp bound under `0 ≤ R(K X)`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2506_15387

private def blockProj {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (K : E →L[ℝ] F) : E →L[ℝ] E :=
  K.adjoint ∘L (K ∘L K.adjoint).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ∘L K

private lemma ereal_coe_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : EReal) = ∑ i ∈ t, (f i : EReal) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs, EReal.coe_add, ih]

private lemma ereal_sum_ne_bot {ι : Type*} (t : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ t, a i ≠ ⊥) : ∑ i ∈ t, a i ≠ ⊥ := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, ne_eq, EReal.add_eq_bot_iff, not_or]
    exact ⟨ha j (Finset.mem_insert_self j s), ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_eq_coe_of_le_coe {ι : Type*} (t : Finset ι) {a : ι → EReal}
    (hbot : ∀ i ∈ t, a i ≠ ⊥) {r : ℝ} (hle : ∑ i ∈ t, a i ≤ (r : EReal)) :
    ∀ i ∈ t, a i = ((a i).toReal : EReal) := by
  classical
  intro i hi; refine (EReal.coe_toReal ?_ (hbot i hi)).symm; intro htop
  have hsum_top : ∑ j ∈ t, a j = ⊤ := by
    rw [← Finset.add_sum_erase t a hi, htop]
    exact EReal.top_add_of_ne_bot
      (ereal_sum_ne_bot _ fun j hj ↦ hbot j (Finset.mem_of_mem_erase hj))
  rw [hsum_top] at hle; exact EReal.coe_ne_top r (top_le_iff.1 hle)

private lemma toReal_sum_of_ne_top_ne_bot {ι : Type*} (t : Finset ι) {a : ι → EReal}
    (htop : ∀ i ∈ t, a i ≠ ⊤) (hbot : ∀ i ∈ t, a i ≠ ⊥) :
    (∑ i ∈ t, a i).toReal = ∑ i ∈ t, (a i).toReal := by
  rw [Finset.sum_congr rfl fun i hi ↦ (EReal.coe_toReal (htop i hi) (hbot i hi)).symm,
    ← ereal_coe_sum, EReal.toReal_coe]

private lemma hasConsensusKernel_unit_blockDiagOp {S V Ebar : Type*} [Fintype S] [Fintype V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s} (hK : HasConsensusKernel (blockDiagOp K)) :
    HasConsensusKernel (blockDiagOp (fun _ : Unit ↦ blockDiagOp K)) := fun Z ↦
  ⟨fun h ↦ (hK Z).1 (by
    ext s; exact congrArg (fun W : PiLp 2 (fun _ : Unit ↦ PiLp 2 Y) ↦ W () s) h),
   fun h ↦ by ext u s; exact congrArg (fun W : PiLp 2 Y ↦ W s) ((hK Z).2 h)⟩

private lemma blockProj_unit_blockDiagOp {S V Ebar : Type*} [Fintype S] [Fintype V] [Nonempty V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    [∀ s, FiniteDimensional ℝ (Y s)]
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s} (hK : HasConsensusKernel (blockDiagOp K))
    (u : Unit) :
    blockProj ((fun _ : Unit ↦ blockDiagOp K) u) = 1 - consensusProj (V := V) (Ebar := Ebar) := by
  rw [Subsingleton.elim u ()]; exact hK.adjoint_comp_moorePenrose_comp_self

/-! ### 1. Objective suboptimality from duality gap -/

section SuboptimalityBound

variable {S : Type*} [Fintype S] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]

/-- **Lemma 4.2 (`\label{lm:eps-subopt}`, first inequality)**: for proper convex LSC penalties
`R s` with `R s 0 = 0`, any `X : E`, `y ∈ dom(R^*)`, and `Xhat ∈ ker K`,
`F(X) + R(K X) ≤ F(Xhat) + sup_{Y' ∈ dom(R^*)} G(X, y; Xhat, Y')`. -/
theorem add_blockSumEReal_le_add_iSup_realDualityGap [∀ s, CompleteSpace (Y s)]
    (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    {R : ∀ s, Y s → EReal} (hR : ∀ s, IsProperConvexLsc (R s)) (hR0 : ∀ s, R s 0 = 0)
    (X : E) (y : PiLp 2 Y)
    (hy : ∀ s, y s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)))
    {Xhat : E} (hXhat : ∀ s, K s Xhat = 0) :
    (F X : EReal) + blockSumEReal R (blockDiagOp K X) ≤
      (F Xhat : EReal) +
        ⨆ Y' : {Y' : PiLp 2 Y //
            ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))},
          (realDualityGap F K (fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))
            (X, y) (Xhat, Y'.1) : EReal) := by
  let Rstar : ∀ s, Y s → EReal := fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)
  have hRstar : ∀ s, IsProperConvexLsc (Rstar s) := fun s ↦ (hR s).fenchelConjugate
  have hRstar_nn : ∀ s, 0 ≤ (Rstar s (y s)).toReal := fun s ↦ by
    have h0 : (0 : EReal) ≤ Rstar s (y s) := by
      simpa [innerₗ_apply_apply, hR0 s] using
        TauCeti.sub_le_fenchelConjugate (innerₗ (Y s)) (R s) 0 (y s)
    rwa [← EReal.coe_nonneg, EReal.coe_toReal (hy s).ne ((hRstar s).1.2 (y s))]
  have hKxHat : blockDiagOp K Xhat = 0 := by ext s; simp [hXhat s]
  rw [blockSumEReal_apply]; simp_rw [blockDiagOp_apply]
  rw [← iSup_blockSaddleObj_eq_primal F K hR X]
  refine iSup_le fun Y' ↦ ?_
  by_cases hdom : ∀ s, Y' s ∈ erealEffDom (Rstar s)
  · have hblk : blockSaddleObj F K R X Y' =
        ((⟪blockDiagOp K X, Y'⟫_ℝ + F X - ∑ s, (Rstar s (Y' s)).toReal : ℝ) : EReal) := by
      rw [blockSaddleObj_eq_compactSaddleObj F K (fun s ↦ (hR s).1) X Y', compactSaddleObj_def,
        fenchelConjugate_blockSumEReal (fun s ↦ (hR s).1),
        Finset.sum_congr rfl fun s _ ↦ (EReal.coe_toReal (hdom s).ne ((hRstar s).1.2 (Y' s))).symm,
        ← ereal_coe_sum, ← EReal.coe_sub]; exact EReal.coe_eq_coe_iff.2 (by ring)
    have hgap_ge : ⟪blockDiagOp K X, Y'⟫_ℝ + F X - ∑ s, (Rstar s (Y' s)).toReal ≤
        F Xhat + realDualityGap F K Rstar (X, y) (Xhat, Y') := by
      rw [realDualityGap_def, hKxHat, inner_zero_left, zero_add]
      linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ hRstar_nn s]
    rw [hblk]; refine (EReal.coe_le_coe_iff.2 hgap_ge).trans ?_; rw [EReal.coe_add]
    exact add_le_add_right (le_iSup (fun u : {Y' : PiLp 2 Y // ∀ s, Y' s ∈ erealEffDom (Rstar s)} ↦
      (realDualityGap F K Rstar (X, y) (Xhat, u.1) : EReal)) ⟨Y', hdom⟩) _
  · push Not at hdom
    have hbot_gap := erealDualityGap_eq_bot_of_not_mem_effDom F K Rstar (z := (X, y))
      (z' := (Xhat, Y')) (fun s ↦ (hRstar s).1.2 _) hy (fun s ↦ (hRstar s).1.2 _) hdom
    have hblk_eq : blockSaddleObj F K R X Y' =
        ((⟪blockDiagOp K X, Y'⟫_ℝ + F X : ℝ) : EReal) - ∑ s, Rstar s (Y' s) := by
      rw [blockSaddleObj_eq_compactSaddleObj F K (fun s ↦ (hR s).1) X Y', compactSaddleObj_def,
        fenchelConjugate_blockSumEReal (fun s ↦ (hR s).1)]
      exact congrArg (· - ∑ s, Rstar s (Y' s)) (EReal.coe_eq_coe_iff.2 (add_comm _ _))
    rw [erealDualityGap_def, ← hblk_eq,
      Finset.sum_congr rfl fun s _ ↦ (EReal.coe_toReal (hy s).ne ((hRstar s).1.2 (y s))).symm,
      ← ereal_coe_sum, ← EReal.coe_sub] at hbot_gap
    cases h : blockSaddleObj F K R X Y' with
    | bot => exact bot_le
    | coe a => rw [h, ← EReal.coe_sub] at hbot_gap; exact absurd hbot_gap (EReal.coe_ne_bot _)
    | top => rw [h, EReal.top_sub_coe] at hbot_gap; exact absurd hbot_gap (by simp)

/-- **Lemma 4.2 (`\label{lm:eps-subopt}`, second claim)**: if `R s (K s X) ≥ 0` for all `s` and
the effective-domain duality gap supremum at `(Xhat, ·)` is `≤ B`, then `F X ≤ F Xhat + B`. -/
theorem le_add_iSup_realDualityGap_of_nonneg [∀ s, CompleteSpace (Y s)]
    (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    {R : ∀ s, Y s → EReal} (hR : ∀ s, IsProperConvexLsc (R s)) (hR0 : ∀ s, R s 0 = 0)
    {X : E} (hR_nonneg : ∀ s, (0 : EReal) ≤ R s (K s X)) (y : PiLp 2 Y)
    (hy : ∀ s, y s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)))
    {Xhat : E} (hXhat : ∀ s, K s Xhat = 0) {B : ℝ}
    (hgap : (⨆ Y' : {Y' : PiLp 2 Y //
        ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))},
      (realDualityGap F K (fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))
        (X, y) (Xhat, Y'.1) : EReal)) ≤ (B : EReal)) :
    F X ≤ F Xhat + B := by
  have hsum_nn : (0 : EReal) ≤ blockSumEReal R (blockDiagOp K X) := by
    simpa [blockSumEReal_apply] using Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hR_nonneg s
  exact EReal.coe_le_coe_iff.1 <|
    calc (F X : EReal) = (F X : EReal) + 0 := (add_zero _).symm
      _ ≤ (F X : EReal) + blockSumEReal R (blockDiagOp K X) := add_le_add_right hsum_nn _
      _ ≤ (F Xhat : EReal) +
            ⨆ Y' : {Y' : PiLp 2 Y //
                ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))},
              (realDualityGap F K (fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))
                (X, y) (Xhat, Y'.1) : EReal) :=
          add_blockSumEReal_le_add_iSup_realDualityGap F K hR hR0 X y hy hXhat
      _ ≤ (F Xhat : EReal) + (B : EReal) := add_le_add_right hgap _
      _ = ((F Xhat + B : ℝ) : EReal) := (EReal.coe_add _ _).symm

/-- **Lemma 4.2 (`\label{lm:eps-subopt}`, sharp `EReal` form)**: under the weakest nonnegativity
condition `(0 : EReal) ≤ blockSumEReal R (blockDiagOp K X)`,
`(F X : EReal) ≤ (F Xhat : EReal) + ⨆ Y' ∈ dom(R^*), G(X, y; Xhat, Y')`. -/
theorem le_add_iSup_realDualityGap_ereal [∀ s, CompleteSpace (Y s)]
    (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    {R : ∀ s, Y s → EReal} (hR : ∀ s, IsProperConvexLsc (R s)) (hR0 : ∀ s, R s 0 = 0)
    {X : E} (hR_nonneg : (0 : EReal) ≤ blockSumEReal R (blockDiagOp K X)) (y : PiLp 2 Y)
    (hy : ∀ s, y s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)))
    {Xhat : E} (hXhat : ∀ s, K s Xhat = 0) :
    (F X : EReal) ≤
      (F Xhat : EReal) +
        ⨆ Y' : {Y' : PiLp 2 Y //
            ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))},
          (realDualityGap F K (fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))
            (X, y) (Xhat, Y'.1) : EReal) :=
  calc (F X : EReal) = (F X : EReal) + 0 := (add_zero _).symm
    _ ≤ (F X : EReal) + blockSumEReal R (blockDiagOp K X) := add_le_add_right hR_nonneg _
    _ ≤ (F Xhat : EReal) +
          ⨆ Y' : {Y' : PiLp 2 Y //
              ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))},
            (realDualityGap F K (fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))
              (X, y) (Xhat, Y'.1) : EReal) :=
        add_blockSumEReal_le_add_iSup_realDualityGap F K hR hR0 X y hy hXhat

/-- **Counterexample to Lemma 4.2 without penalty nonnegativity**: for `S = Unit`, `E = Y _ = ℝ`,
`F = 0`, `K _ = id`, `R _ u = (u : EReal)` (which is proper, convex, and LSC with `R () 0 = 0`),
`X = -1`, `Xhat = 0`, and `y () = 1 ∈ dom(R^*)`, all hypotheses of Lemma 4.2 hold except
`0 ≤ R(K X)`, yet `(F Xhat : EReal) + ⨆ Y' ∈ dom(R^*), G(X, y; Xhat, Y') < (F X : EReal)`. -/
theorem lm_eps_subopt_neg_penalty_counterexample :
    let F : ℝ → ℝ := fun _ ↦ 0
    let K : ∀ _ : Unit, ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let R : ∀ _ : Unit, ℝ → EReal := fun _ u ↦ (u : EReal)
    let X : ℝ := -1
    let Xhat : ℝ := 0
    let y : PiLp 2 (fun _ : Unit ↦ ℝ) := (WithLp.equiv 2 (∀ _ : Unit, ℝ)).symm (fun _ ↦ (1 : ℝ))
    (∀ s, IsProperConvexLsc (R s)) ∧ (∀ s, R s 0 = 0) ∧
      (∀ s, K s Xhat = 0) ∧
      (∀ s, y s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ ℝ) (R s))) ∧
      (F Xhat : EReal) +
        ⨆ Y' : {Y' : PiLp 2 (fun _ : Unit ↦ ℝ) //
            ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ ℝ) (R s))},
          (realDualityGap F K (fun s ↦ TauCeti.fenchelConjugate (innerₗ ℝ) (R s))
            (X, y) (Xhat, Y'.1) : EReal) <
        (F X : EReal) := by
  intro F K R X Xhat y
  have hconj_one : TauCeti.fenchelConjugate (innerₗ ℝ) (R ()) 1 = 0 := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ ?_) ?_
    · rw [innerₗ_apply_apply, Real.inner_apply, mul_one]
      change (u : EReal) - (u : EReal) ≤ 0
      rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
    · simpa [R, innerₗ_apply_apply] using
        TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (R ()) 0 1
  have hconj_ne_one : ∀ z : ℝ, z ≠ 1 → TauCeti.fenchelConjugate (innerₗ ℝ) (R ()) z = ⊤ := by
    intro z hz
    have hdiff : z - 1 ≠ 0 := sub_ne_zero.2 hz
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_)
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (R ()) (r / (z - 1)) z
    rw [innerₗ_apply_apply, Real.inner_apply] at hsub
    change (((r / (z - 1)) * z : ℝ) : EReal) - ((r / (z - 1) : ℝ) : EReal) ≤ _ at hsub
    rw [← EReal.coe_sub] at hsub
    have heq : r / (z - 1) * z - r / (z - 1) = r := by field_simp [hdiff]
    rwa [heq] at hsub
  have hR : ∀ s : Unit, IsProperConvexLsc (R s) := fun _ ↦ by
    refine ⟨⟨⟨0, EReal.coe_lt_top 0⟩, fun u ↦ EReal.coe_ne_bot u⟩, ?_,
      continuous_coe_real_ereal.lowerSemicontinuous⟩
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [mem_ofPred_eq, R, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hp₁ hp₂ ⊢
    nlinarith
  have hR0 : ∀ s : Unit, R s 0 = 0 := fun _ ↦ EReal.coe_zero
  have hXhat : ∀ s : Unit, K s Xhat = 0 := fun _ ↦ rfl
  have hy : ∀ s : Unit, y s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ ℝ) (R s)) := fun s ↦ by
    rw [Subsingleton.elim s (), mem_erealEffDom_iff]
    change TauCeti.fenchelConjugate (innerₗ ℝ) (R ()) 1 < ⊤
    rw [hconj_one]; simp
  refine ⟨hR, hR0, hXhat, hy, ?_⟩
  have hiSup_le :
      (⨆ Y' : {Y' : PiLp 2 (fun _ : Unit ↦ ℝ) //
          ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ ℝ) (R s))},
        (realDualityGap F K (fun s ↦ TauCeti.fenchelConjugate (innerₗ ℝ) (R s))
          (X, y) (Xhat, Y'.1) : EReal)) ≤ ((-1 : ℝ) : EReal) := by
    refine iSup_le fun Y' ↦ ?_
    have hY'1 : Y'.1 () = 1 := by
      by_contra hne
      have hmem := Y'.2 ()
      rw [mem_erealEffDom_iff, hconj_ne_one _ hne] at hmem
      exact lt_irrefl ⊤ hmem
    have hgap_eq :
        realDualityGap F K (fun s ↦ TauCeti.fenchelConjugate (innerₗ ℝ) (R s))
          (X, y) (Xhat, Y'.1) = -1 := by
      have hy1 : y () = 1 := rfl
      rw [realDualityGap_def, inner_blockDiagOp, inner_blockDiagOp]
      simp only [Fintype.sum_unique, F, K, X, Xhat, ContinuousLinearMap.id_apply,
        Real.inner_apply, hY'1, hy1, hconj_one, EReal.toReal_zero]
      ring
    rw [hgap_eq]
  have hsum_le :
      (F Xhat : EReal) +
        (⨆ Y' : {Y' : PiLp 2 (fun _ : Unit ↦ ℝ) //
            ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ ℝ) (R s))},
          (realDualityGap F K (fun s ↦ TauCeti.fenchelConjugate (innerₗ ℝ) (R s))
            (X, y) (Xhat, Y'.1) : EReal)) ≤ ((-1 : ℝ) : EReal) :=
    calc (F Xhat : EReal) + _ ≤ (F Xhat : EReal) + ((-1 : ℝ) : EReal) :=
          add_le_add_right hiSup_le _
      _ = ((-1 : ℝ) : EReal) := by simp [F]
  exact lt_of_le_of_lt hsum_le (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < 0))

end SuboptimalityBound

/-! ### 2. Smallest nonzero singular value `\sigma_{\min}^+(K_s)` (`main_v2.tex` line 973) -/

section MinNonzeroSingularVal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Generalized smallest nonzero singular value
`\sigma_{\min}^+(K) = \min_{\Pi_K X \neq 0} \|K X\|_* / \|\Pi_K X\|` (`main_v2.tex` line 973). -/
def minNonzeroSingularVal (pE : Seminorm ℝ E) (pF : Seminorm ℝ F) (K : E →L[ℝ] F) : ℝ :=
  sInf {r : ℝ | ∃ X : E,
    (K.adjoint ∘L (K ∘L K.adjoint).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ∘L K)
      X ≠ 0 ∧
    r = innerDualNorm pF (K X) /
      pE ((K.adjoint ∘L (K ∘L K.adjoint).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) ∘L K) X)}

/-- Defining formula of `minNonzeroSingularVal`. -/
theorem minNonzeroSingularVal_def (pE : Seminorm ℝ E) (pF : Seminorm ℝ F) (K : E →L[ℝ] F) :
    minNonzeroSingularVal pE pF K =
      sInf {r : ℝ | ∃ X : E,
        (K.adjoint ∘L (K ∘L K.adjoint).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ∘L
          K)
          X ≠ 0 ∧
        r = innerDualNorm pF (K X) /
          pE ((K.adjoint ∘L (K ∘L K.adjoint).moorePenrose
            (Submodule.isClosed_of_finiteDimensional _) ∘L K) X)} := rfl

private lemma blockProj_eq_starProjection (K : E →L[ℝ] F) :
    blockProj K = K.kerᗮ.starProjection :=
  adjoint_comp_self_comp_adjoint_moorePenrose_comp_self K
    (Submodule.isClosed_of_finiteDimensional _) (Submodule.isClosed_of_finiteDimensional _)

private lemma apply_blockProj_apply_eq (K : E →L[ℝ] F) (X : E) : K (blockProj K X) = K X := by
  have hker : X - blockProj K X ∈ K.ker := by
    rw [blockProj_eq_starProjection]
    have h0 : ⟪K (X - K.kerᗮ.starProjection X), K (X - K.kerᗮ.starProjection X)⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      refine (Submodule.mem_orthogonal' _ _).1 (K.kerᗮ.sub_starProjection_mem_orthogonal X) _ ?_
      rw [Submodule.mem_orthogonal']; intro u hu
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
      rw [ContinuousLinearMap.adjoint_inner_left, hu, inner_zero_right]
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0; exact h0
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hker; exact hker.symm

private lemma inner_blockProj_left (K : E →L[ℝ] F) (g X : E) :
    ⟪g, blockProj K X⟫_ℝ = ⟪blockProj K g, blockProj K X⟫_ℝ := by
  rw [blockProj_eq_starProjection]
  conv_lhs => rw [← Submodule.starProjection_eq_self_iff.2 (K.kerᗮ.starProjection_apply_mem X)]
  exact (K.kerᗮ.starProjection_isSymmetric g (K.kerᗮ.starProjection X)).symm

/-- Strict positivity `0 < minNonzeroSingularVal pE pF K` whenever `Π_K` is nontrivial and `pE, pF`
are definite seminorms. -/
theorem minNonzeroSingularVal_pos {pE : Seminorm ℝ E} {pF : Seminorm ℝ F}
    (hpE : IsDefiniteSeminorm pE) (hpF : IsDefiniteSeminorm pF) {K : E →L[ℝ] F}
    (hne : ∃ X : E, (K.adjoint ∘L (K ∘L K.adjoint).moorePenrose
      (Submodule.isClosed_of_finiteDimensional _) ∘L K) X ≠ 0) :
    0 < minNonzeroSingularVal pE pF K := by
  change ∃ X : E, blockProj K X ≠ 0 at hne; obtain ⟨X₀, hX₀⟩ := hne
  have : Nontrivial K.kerᗮ :=
    ⟨⟨⟨blockProj K X₀, blockProj_eq_starProjection K ▸ K.kerᗮ.starProjection_apply_mem X₀⟩,
      0, Subtype.coe_ne_coe.1 hX₀⟩⟩
  obtain ⟨Z₀, hZ₀_sph, hmin⟩ := (isCompact_sphere (0 : K.kerᗮ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (K.continuous.comp continuous_subtype_val).norm.continuousOn
  have hKZ₀_ne : K (Z₀ : E) ≠ 0 := fun hK0 ↦ by
    have h0 := (Submodule.mem_orthogonal' _ _).1 Z₀.2 (Z₀ : E) hK0
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    have : Z₀ = 0 := Subtype.ext h0; simp [this] at hZ₀_sph
  set σ₀ : ℝ := ‖K (Z₀ : E)‖; have hσ₀ : 0 < σ₀ := norm_pos_iff.2 hKZ₀_ne
  obtain ⟨cF, hcF, hlowF⟩ :=
    exists_mul_norm_le_of_isDefiniteSeminorm (isDefiniteSeminorm_innerDualSeminorm hpF)
  obtain ⟨CE, hCE, hupE⟩ := exists_seminorm_le_mul_norm pE
  refine lt_of_lt_of_le (show 0 < cF * σ₀ / CE by positivity)
    (le_csInf ⟨innerDualNorm pF (K X₀) / pE (blockProj K X₀), X₀, hX₀, rfl⟩ ?_)
  rintro _ ⟨X, hX_ne, rfl⟩
  let Z : K.kerᗮ :=
    ⟨blockProj K X, blockProj_eq_starProjection K ▸ K.kerᗮ.starProjection_apply_mem X⟩
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 (Subtype.coe_ne_coe.1 hX_ne)
  have hσ_le : σ₀ ≤ ‖K (‖Z‖⁻¹ • Z : K.kerᗮ)‖ := hmin (by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 hZ_pos.le), inv_mul_cancel₀ hZ_pos.ne'])
  rw [Submodule.coe_smul, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 hZ_pos.le)] at hσ_le
  have hKZ_low : σ₀ * ‖blockProj K X‖ ≤ ‖K X‖ := by
    rw [← apply_blockProj_apply_eq K X]
    calc σ₀ * ‖blockProj K X‖ ≤ (‖Z‖⁻¹ * ‖K (Z : E)‖) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right hσ_le hZ_pos.le
      _ = ‖K (blockProj K X)‖ := by rw [mul_right_comm, inv_mul_cancel₀ hZ_pos.ne', one_mul]
  rw [le_div_iff₀ (pos_of_ne_zero hpE hX_ne)]
  calc (cF * σ₀ / CE) * pE (blockProj K X) ≤ (cF * σ₀ / CE) * (CE * ‖blockProj K X‖) :=
        mul_le_mul_of_nonneg_left (hupE (blockProj K X)) (by positivity)
    _ = cF * (σ₀ * ‖blockProj K X‖) := by field_simp [hCE.ne']
    _ ≤ cF * ‖K X‖ := mul_le_mul_of_nonneg_left hKZ_low hcF.le
    _ ≤ innerDualNorm pF (K X) := hlowF (K X)

/-- Lower bound `minNonzeroSingularVal pE pF K * pE (Π_K X) ≤ innerDualNorm pF (K X)`
for all `X`. -/
theorem minNonzeroSingularVal_mul_le {pE : Seminorm ℝ E} {pF : Seminorm ℝ F}
    (hpE : IsDefiniteSeminorm pE) (hpF : IsDefiniteSeminorm pF) (K : E →L[ℝ] F) (X : E) :
    minNonzeroSingularVal pE pF K *
      pE ((K.adjoint ∘L (K ∘L K.adjoint).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) ∘L K) X) ≤
      innerDualNorm pF (K X) := by
  change minNonzeroSingularVal pE pF K * pE (blockProj K X) ≤ innerDualNorm pF (K X)
  by_cases hX : blockProj K X = 0
  · simp [hX, innerDualNorm_nonneg hpF]
  · refine (le_div_iff₀ (pos_of_ne_zero hpE hX)).1 (csInf_le ⟨0, ?_⟩ ⟨X, hX, rfl⟩)
    rintro _ ⟨Z, _, rfl⟩; exact div_nonneg (innerDualNorm_nonneg hpF _) (apply_nonneg pE _)

end MinNonzeroSingularVal

/-! ### 3. Orthogonal block projector decomposition and Lemma 4.3 -/

section OrthogonalPenalty

variable {S V Ebar : Type*} [Fintype S] [Fintype V]
  [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
  [∀ s, FiniteDimensional ℝ (Y s)]

/-- **Orthogonal block projector decomposition (`main_v2.tex` line 1015)**: under Assumption 4.1
(`HasConsensusKernel (blockDiagOp K)`) and pairwise orthogonality `K s ∘L (K s').adjoint = 0`
(`s ≠ s'`), `I - Π = ∑ s, K_s^* (K_s K_s^*)† K_s`. -/
theorem sub_consensusProj_eq_sum_blockProj [Nonempty V]
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    (hK : HasConsensusKernel (blockDiagOp K))
    (horth : ∀ s s', s ≠ s' → K s ∘L (K s').adjoint = 0) :
    1 - consensusProj (V := V) (Ebar := Ebar) =
      ∑ s : S, (K s).adjoint ∘L
        (K s ∘L (K s).adjoint).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ∘L K s := by
  let K_all := blockDiagOp K; let A := K_all ∘L K_all.adjoint
  let A_s : ∀ s : S, Y s →L[ℝ] Y s := fun s ↦ K s ∘L (K s).adjoint
  let B_s : ∀ s : S, Y s →L[ℝ] Y s := fun s ↦
    (A_s s).moorePenrose (Submodule.isClosed_of_finiteDimensional _)
  let B : PiLp 2 Y →L[ℝ] PiLp 2 Y :=
    (PiLp.continuousLinearEquiv 2 ℝ Y).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun s ↦ (B_s s).comp (PiLp.proj (𝕜 := ℝ) 2 Y s))
  have hB_apply : ∀ (y : PiLp 2 Y) (s : S), B y s = B_s s (y s) := fun _ _ ↦ rfl
  have hA_apply : ∀ (y : PiLp 2 Y) (s : S), A y s = A_s s (y s) := fun y s ↦ by
    change K s (K_all.adjoint y) = (K s ∘L (K s).adjoint) (y s)
    rw [blockDiagOp_adjoint_apply, map_sum]
    refine Finset.sum_eq_single s (fun s' _ hne ↦ ?_) (fun hs ↦ absurd (Finset.mem_univ s) hs)
    change (K s ∘L (K s').adjoint) (y s') = 0; rw [horth s s' hne.symm, zero_apply]
  have hmp : LinearMap.IsMoorePenroseInverse
      (A : PiLp 2 Y →ₗ[ℝ] PiLp 2 Y) (B : PiLp 2 Y →ₗ[ℝ] PiLp 2 Y) :=
    { comp_comp_self := LinearMap.ext fun y ↦ by
        ext s; change A (B (A y)) s = A y s; rw [hA_apply, hB_apply, hA_apply]
        exact DFunLike.congr_fun ((A_s s).isMoorePenroseInverse_moorePenrose
          (Submodule.isClosed_of_finiteDimensional _)).comp_comp_self (y s)
      comp_comp_self' := LinearMap.ext fun y ↦ by
        ext s; change B (A (B y)) s = B y s; rw [hB_apply, hA_apply, hB_apply]
        exact DFunLike.congr_fun ((A_s s).isMoorePenroseInverse_moorePenrose
          (Submodule.isClosed_of_finiteDimensional _)).comp_comp_self' (y s)
      isSymmetric_comp := fun y z ↦ by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, PiLp.inner_apply,
          hA_apply, hB_apply]
        exact Finset.sum_congr rfl fun s _ ↦ ((A_s s).isMoorePenroseInverse_moorePenrose
          (Submodule.isClosed_of_finiteDimensional _)).isSymmetric_comp (y s) (z s)
      isSymmetric_comp' := fun y z ↦ by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, PiLp.inner_apply,
          hB_apply, hA_apply]
        exact Finset.sum_congr rfl fun s _ ↦ ((A_s s).isMoorePenroseInverse_moorePenrose
          (Submodule.isClosed_of_finiteDimensional _)).isSymmetric_comp' (y s) (z s) }
  have hB_eq : A.moorePenrose (Submodule.isClosed_of_finiteDimensional _) = B :=
    ((A.eq_moorePenrose_iff_isMoorePenroseInverse (Submodule.isClosed_of_finiteDimensional _) B).1
      hmp).symm
  rw [← hK.adjoint_comp_moorePenrose_comp_self]; refine ContinuousLinearMap.ext fun X ↦ ?_
  change K_all.adjoint (A.moorePenrose (Submodule.isClosed_of_finiteDimensional _) (K_all X)) =
    (∑ s : S, (K s).adjoint ∘L B_s s ∘L K s) X
  rw [hB_eq, blockDiagOp_adjoint_apply, sum_apply]; rfl

private lemma orthogonal_weighted_penalty_step [Nonempty V]
    {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar} (hf : ∀ v, IsSubgradOracleOn Xbar (f v) (f' v))
    {pE : Seminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))} (hpE : IsDefiniteSeminorm pE)
    {pF : ∀ s, Seminorm ℝ (Y s)} (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    (hK : HasConsensusKernel (blockDiagOp K))
    (horth : ∀ s s', s ≠ s' → K s ∘L (K s').adjoint = 0)
    (hK_ne : ∀ s, ∃ Z : PiLp 2 (fun _ : V ↦ Ebar), blockProj (K s) Z ≠ 0)
    {R : ∀ s, Y s → EReal} (hR : ∀ s, IsProperConvexLsc (R s)) (hR0 : ∀ s, R s 0 = 0)
    {a w : S → ℝ} (hw_nn : ∀ s, 0 ≤ w s)
    (ha_bound : ∀ s, ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s', K s' X' = 0) →
      innerDualNorm pE (blockProj (K s) (liftedSubgrad f' X')) ≤ a s)
    (hR_low : ∀ s (y_s : Y s),
      ((w s / minNonzeroSingularVal pE (pF s) (K s) *
        innerDualNorm (pF s) y_s : ℝ) : EReal) ≤ R s y_s)
    {Xstar X : PiLp 2 (fun _ : V ↦ Ebar)} (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hX : X ∈ liftedConvexSet (V := V) Xbar) {y : PiLp 2 Y}
    (hy : ∀ s, y s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))) {ε : ℝ}
    (hgap : (⨆ Y' : {Y' : PiLp 2 Y //
        ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))},
      (realDualityGap (liftedObj f) K (fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))
        (X, y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal)) :
    liftedObj f X ≤ liftedObj f Xstar + ε ∧
      liftedObj f (consensusProj (V := V) (Ebar := Ebar) X) ≤ liftedObj f X +
        ∑ s, a s * pE (blockProj (K s) X) ∧
      ∑ s, w s * pE (blockProj (K s) X) ≤ ε + ∑ s, a s * pE (blockProj (K s) X) := by
  have hσ_pos : ∀ s, 0 < minNonzeroSingularVal pE (pF s) (K s) := fun s ↦
    minNonzeroSingularVal_pos hpE (hpF s) (hK_ne s)
  have hle_ereal : (liftedObj f X : EReal) + ∑ s, R s (K s X) ≤
      ((liftedObj f Xstar + ε : ℝ) : EReal) :=
    (add_blockSumEReal_le_add_iSup_realDualityGap (liftedObj f) K hR hR0 X y hy hXstar_ker).trans
      ((add_le_add_right hgap _).trans_eq (EReal.coe_add _ _).symm)
  have hR_fin : ∀ s, R s (K s X) = ((R s (K s X)).toReal : EReal) := fun s ↦
    ereal_sum_eq_coe_of_le_coe Finset.univ (fun s' _ ↦ (hR s').1.2 _)
      ((EReal.sub_le_sub hle_ereal (le_rfl : (liftedObj f X : EReal) ≤ _)).trans_eq'
        (by rw [add_comm, EReal.add_sub_cancel_right]) |>.trans_eq (by rw [← EReal.coe_sub]))
      s (Finset.mem_univ s)
  have h1 : liftedObj f X + ∑ s, (R s (K s X)).toReal ≤ liftedObj f Xstar + ε := by
    rw [Finset.sum_congr rfl fun s _ ↦ hR_fin s, ← ereal_coe_sum, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle_ereal; exact hle_ereal
  have hw_le : ∀ s, w s * pE (blockProj (K s) X) ≤ (R s (K s X)).toReal := fun s ↦ by
    have hcoe := hR_low s (K s X); rw [hR_fin s, EReal.coe_le_coe_iff] at hcoe; have hσ := hσ_pos s
    calc w s * pE (blockProj (K s) X) = (w s / minNonzeroSingularVal pE (pF s) (K s)) *
          (minNonzeroSingularVal pE (pF s) (K s) * pE (blockProj (K s) X)) := by field_simp [hσ.ne']
      _ ≤ (w s / minNonzeroSingularVal pE (pF s) (K s)) * innerDualNorm (pF s) (K s X) :=
          mul_le_mul_of_nonneg_left (minNonzeroSingularVal_mul_le hpE (hpF s) (K s) X)
            (div_nonneg (hw_nn s) hσ.le)
      _ ≤ (R s (K s X)).toReal := hcoe
  have hsum_R_nn : 0 ≤ ∑ s, (R s (K s X)).toReal :=
    Finset.sum_nonneg fun s _ ↦ le_trans (mul_nonneg (hw_nn s) (apply_nonneg pE _)) (hw_le s)
  let Xtilde := consensusProj (V := V) (Ebar := Ebar) X
  have hXtilde_mem := Convex.consensusProj_mem_liftedConvexSet hXbar hX
  have hXtilde_ker : ∀ s, K s Xtilde = 0 := fun s ↦
    congrArg (fun Z : PiLp 2 Y ↦ Z s) ((hK Xtilde).2 fun v v' ↦ by
      change consensusProj (V := V) (Ebar := Ebar) X v =
        consensusProj (V := V) (Ebar := Ebar) X v'
      rw [consensusProj_apply, consensusProj_apply])
  have horacle := isSubgradOracleOn_liftedObj hf Xtilde hXtilde_mem X hX
  have hdecomp : X - Xtilde = ∑ s : S, blockProj (K s) X := by
    change (1 - consensusProj (V := V) (Ebar := Ebar)) X = _
    rw [sub_consensusProj_eq_sum_blockProj hK horth, sum_apply]; rfl
  have h2 : liftedObj f Xtilde ≤ liftedObj f X + ∑ s, a s * pE (blockProj (K s) X) := by
    have hdiff : liftedObj f Xtilde - liftedObj f X ≤ ∑ s, a s * pE (blockProj (K s) X) := by
      calc liftedObj f Xtilde - liftedObj f X
            ≤ -⟪liftedSubgrad f' Xtilde, X - Xtilde⟫_ℝ := by linarith
        _ = ∑ s : S, ⟪liftedSubgrad f' Xtilde, -blockProj (K s) X⟫_ℝ := by
            rw [← inner_neg_right, hdecomp, ← Finset.sum_neg_distrib, inner_sum]
        _ ≤ ∑ s : S, a s * pE (blockProj (K s) X) := Finset.sum_le_sum fun s _ ↦ by
            rw [inner_neg_right, inner_blockProj_left (K s), real_inner_comm]
            have hcs := inner_le_mul_innerDualNorm hpE
              (-blockProj (K s) X) (blockProj (K s) (liftedSubgrad f' Xtilde))
            rw [inner_neg_left, map_neg_eq_map] at hcs
            exact hcs.trans ((mul_le_mul_of_nonneg_left
              (ha_bound s Xtilde hXtilde_mem hXtilde_ker) (apply_nonneg pE _)).trans_eq
              (mul_comm _ _))
    linarith
  have hXtilde_ge := hXstar_min Xtilde hXtilde_mem hXtilde_ker
  have hsum_w := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hw_le s
  exact ⟨by linarith, h2, by linarith⟩

/-- **Lemma 4.3 (`\label{lm:delta-subopt}`, parts 1 and 2)**: under pairwise orthogonality
`K s ∘L (K s').adjoint = 0` (`s ≠ s'`), (1) if `R s y_s ≥ ((ξ + a s) / σ_s) * ‖y_s‖_*`, then `X`
is an `(ε, ε / ξ)`-solution; (2) if `a s > 0` and `R s y_s ≥ ((1 + ξ) * a s / σ_s) * ‖y_s‖_*`, then
`consensusProj X` is an `(ε * (1 + 1 / ξ), 0)`-solution. -/
theorem isEpsDeltaSolution_of_orthogonal_penalty [Nonempty V]
    {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    (hf : ∀ v, IsSubgradOracleOn Xbar (f v) (f' v))
    {pE : Seminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))} (hpE : IsDefiniteSeminorm pE)
    {pF : ∀ s, Seminorm ℝ (Y s)} (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    (hK : HasConsensusKernel (blockDiagOp K))
    (horth : ∀ s s', s ≠ s' → K s ∘L (K s').adjoint = 0)
    (hK_ne : ∀ s, ∃ Z : PiLp 2 (fun _ : V ↦ Ebar),
      ((K s).adjoint ∘L (K s ∘L (K s).adjoint).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) ∘L K s) Z ≠ 0)
    {R : ∀ s, Y s → EReal} (hR : ∀ s, IsProperConvexLsc (R s)) (hR0 : ∀ s, R s 0 = 0)
    {a : S → ℝ}
    (ha_bound : ∀ s, ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s', K s' X' = 0) →
      innerDualNorm pE (((K s).adjoint ∘L (K s ∘L (K s).adjoint).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) ∘L K s) (liftedSubgrad f' X')) ≤ a s)
    {Xstar X : PiLp 2 (fun _ : V ↦ Ebar)}
    (hXstar_mem : Xstar ∈ liftedConvexSet (V := V) Xbar)
    (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hX : X ∈ liftedConvexSet (V := V) Xbar) {y : PiLp 2 Y}
    (hy : ∀ s, y s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)))
    {ε ξ : ℝ} (hξ : 0 < ξ)
    (hgap : (⨆ Y' : {Y' : PiLp 2 Y //
        ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))},
      (realDualityGap (liftedObj f) K (fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))
        (X, y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal)) :
    ((∀ s (y_s : Y s),
        (((ξ + a s) / minNonzeroSingularVal pE (pF s) (K s) *
          innerDualNorm (pF s) y_s : ℝ) : EReal) ≤ R s y_s) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        ε (ε / ξ) X) ∧
    ((∀ s, 0 < a s) →
      (∀ s (y_s : Y s),
        (((1 + ξ) * a s / minNonzeroSingularVal pE (pF s) (K s) *
          innerDualNorm (pF s) y_s : ℝ) : EReal) ≤ R s y_s) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        (ε * (1 + 1 / ξ)) 0 (consensusProj (V := V) (Ebar := Ebar) X)) := by
  have ha_nn : ∀ s, 0 ≤ a s := fun s ↦
    le_trans (innerDualNorm_nonneg hpE _) (ha_bound s Xstar hXstar_mem hXstar_ker)
  refine ⟨fun hR1 ↦ ?_, fun _ hR2 ↦ ?_⟩
  · obtain ⟨hobj, _, hsum⟩ := orthogonal_weighted_penalty_step hXbar hf hpE hpF hK horth hK_ne
      hR hR0 (fun s ↦ by have := ha_nn s; positivity) ha_bound hR1 hXstar_ker hXstar_min hX hy hgap
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hproj_le : ∑ s, pE (blockProj (K s) X) ≤ ε / ξ := by
      rw [le_div_iff₀ hξ, mul_comm]; linarith
    refine ⟨hX, hobj, ?_⟩
    rw [sub_consensusProj_eq_sum_blockProj hK horth, sum_apply]
    exact (Finset.le_sum_of_subadditive pE (map_zero pE).le (map_add_le_add pE)
      Finset.univ _).trans hproj_le
  · obtain ⟨_, hobj2, hsum⟩ := orthogonal_weighted_penalty_step hXbar hf hpE hpF hK horth hK_ne
      hR hR0 (fun s ↦ by have := ha_nn s; positivity) ha_bound hR2 hXstar_ker hXstar_min hX hy hgap
    have hrew : ∀ s : S, ((1 + ξ) * a s) * pE (blockProj (K s) X) =
        a s * pE (blockProj (K s) X) + ξ * (a s * pE (blockProj (K s) X)) := fun s ↦ by ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsum_a : ∑ s, a s * pE (blockProj (K s) X) ≤ ε / ξ := by
      rw [le_div_iff₀ hξ, mul_comm]; linarith
    have h0 : (1 - consensusProj (V := V) (Ebar := Ebar))
        (consensusProj (V := V) (Ebar := Ebar) X) = 0 :=
      sub_eq_zero.2 (DFunLike.congr_fun consensusProj_idem X).symm
    have hmul : ε * (1 + 1 / ξ) = ε + ε / ξ := by field_simp [hξ.ne']
    exact ⟨Convex.consensusProj_mem_liftedConvexSet hXbar hX, by linarith, by simp [h0]⟩

end OrthogonalPenalty

/-! ### 4. Function similarity and Corollary 4.1 -/

section FunctionSimilarityAndGeneralPenalty

/-- **Definition 4.1 (`\label{def:func_simi}`, block version)**: `{f_v}_{v ∈ V}` is
`{(a_s, K_s)}_{s ∈ S}`-similar if `{K_s}` are pairwise orthogonal and some subgradient oracle `f'`
satisfies `‖Π_s ∇F(X')‖_* ≤ a_s` for all `X' ∈ 𝒳 ∩ ker K`. -/
def IsBlockFunctionSimilar {S V Ebar : Type*} [Fintype V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    [∀ s, FiniteDimensional ℝ (Y s)]
    (Xbar : Set Ebar) (pE : Seminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)))
    (f : V → Ebar → ℝ) (a : S → ℝ) (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) : Prop :=
  (∀ s s', s ≠ s' → K s ∘L (K s').adjoint = 0) ∧
    ∃ f' : V → Ebar → Ebar, (∀ v, IsSubgradOracleOn Xbar (f v) (f' v)) ∧
      ∀ s, ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s', K s' X' = 0) →
        innerDualNorm pE
          (((K s).adjoint ∘L (K s ∘L (K s).adjoint).moorePenrose
            (Submodule.isClosed_of_finiteDimensional _) ∘L K s)
            (liftedSubgrad f' X')) ≤ a s

/-- Defining formula of `IsBlockFunctionSimilar`. -/
theorem isBlockFunctionSimilar_def {S V Ebar : Type*} [Fintype V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    [∀ s, FiniteDimensional ℝ (Y s)]
    (Xbar : Set Ebar) (pE : Seminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)))
    (f : V → Ebar → ℝ) (a : S → ℝ) (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) :
    IsBlockFunctionSimilar Xbar pE f a K ↔
      (∀ s s', s ≠ s' → K s ∘L (K s').adjoint = 0) ∧
        ∃ f' : V → Ebar → Ebar, (∀ v, IsSubgradOracleOn Xbar (f v) (f' v)) ∧
          ∀ s, ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s', K s' X' = 0) →
            innerDualNorm pE
              (((K s).adjoint ∘L (K s ∘L (K s).adjoint).moorePenrose
                (Submodule.isClosed_of_finiteDimensional _) ∘L K s)
                (liftedSubgrad f' X')) ≤ a s := Iff.rfl

/-- **Definition 4.1 (`\label{def:func_simi}`, global `aHat1`-similarity)**: `{f_v}_{v ∈ V}` is
`aHat1`-similar if some subgradient oracle `f'` satisfies `‖(I - Π) ∇F(X')‖_* ≤ aHat1` for all
`X' ∈ 𝒳 ∩ ker K`. -/
def IsGlobalFunctionSimilar {S V Ebar : Type*} [Fintype V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    (Xbar : Set Ebar) (pE : Seminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)))
    (f : V → Ebar → ℝ) (aHat1 : ℝ) (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) : Prop :=
  ∃ f' : V → Ebar → Ebar, (∀ v, IsSubgradOracleOn Xbar (f v) (f' v)) ∧
    ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      innerDualNorm pE ((1 - consensusProj (V := V) (Ebar := Ebar)) (liftedSubgrad f' X')) ≤
        aHat1

/-- Defining formula of `IsGlobalFunctionSimilar`. -/
theorem isGlobalFunctionSimilar_def {S V Ebar : Type*} [Fintype V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    (Xbar : Set Ebar) (pE : Seminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)))
    (f : V → Ebar → ℝ) (aHat1 : ℝ) (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) :
    IsGlobalFunctionSimilar Xbar pE f aHat1 K ↔
      ∃ f' : V → Ebar → Ebar, (∀ v, IsSubgradOracleOn Xbar (f v) (f' v)) ∧
        ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
          innerDualNorm pE
            ((1 - consensusProj (V := V) (Ebar := Ebar)) (liftedSubgrad f' X')) ≤ aHat1 :=
  Iff.rfl

private lemma norm_liftedSubgrad_le_sqrt_card_mul {V Ebar : Type*} [Fintype V]
    [NormedAddCommGroup Ebar] {Xbar : Set Ebar}
    {f' : V → Ebar → Ebar} {M_f : ℝ} (hM : 0 ≤ M_f)
    (hbound : ∀ v, ∀ x ∈ Xbar, ‖f' v x‖ ≤ M_f) {X' : PiLp 2 (fun _ : V ↦ Ebar)}
    (hX' : X' ∈ liftedConvexSet (V := V) Xbar) :
    ‖liftedSubgrad f' X'‖ ≤ Real.sqrt (Fintype.card V) * M_f := by
  have hsq : ‖liftedSubgrad f' X'‖ ^ 2 ≤ (Real.sqrt (Fintype.card V) * M_f) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ v : V, ‖liftedSubgrad f' X' v‖ ^ 2 ≤ ∑ _v : V, M_f ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ by
            rw [liftedSubgrad_apply]
            nlinarith [norm_nonneg (f' v (X' v)), hbound v (X' v) (hX' v)]
      _ = (Fintype.card V : ℝ) * M_f ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnn : 0 ≤ Real.sqrt (Fintype.card V) * M_f := by positivity
  nlinarith [norm_nonneg (liftedSubgrad f' X')]

/-- **Global function similarity from uniform subgradient norm bounds**:
under Euclidean norms, if `‖f' v x‖ ≤ M_f` on `Xbar`, then `{f_v}` is `(√|V| * M_f)`-similar,
since `I - Π` is an orthogonal projection with `‖(I - Π) g‖ ≤ ‖g‖`. -/
theorem isGlobalFunctionSimilar_of_subgrad_norm_le {S V Ebar : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    {Xbar : Set Ebar} {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar} {M_f : ℝ} (hM : 0 ≤ M_f)
    (hf : ∀ v, IsSubgradOracleOn Xbar (f v) (f' v))
    (hbound : ∀ v, ∀ x ∈ Xbar, ‖f' v x‖ ≤ M_f)
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) :
    IsGlobalFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f
      (Real.sqrt (Fintype.card V) * M_f) K := by
  refine ⟨f', hf, fun X' hX' _ ↦ ?_⟩
  rw [innerDualNorm_normSeminorm]
  set g := liftedSubgrad f' X'
  set projC := consensusProj (V := V) (Ebar := Ebar)
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have horth : ⟪projC g, (1 - projC) g⟫_ℝ = 0 := by
    let m : Ebar := (Fintype.card V : ℝ)⁻¹ • ∑ v' : V, g v'
    have hsum_zero : ∑ v : V, (g v - m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [m, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]
    have hinner : ⟪projC g, (1 - projC) g⟫_ℝ = ⟪m, ∑ v : V, (g v - m)⟫_ℝ := by
      rw [PiLp.inner_apply, inner_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by
        simp [projC, consensusProj_apply, m]
    rw [hinner, hsum_zero, inner_zero_right]
  have hpyth := norm_add_sq_real (projC g) ((1 - projC) g)
  have hadd : projC g + (1 - projC) g = g := by simp
  rw [hadd, horth] at hpyth
  have hnorm_le : ‖(1 - projC) g‖ ≤ ‖g‖ := by
    nlinarith [sq_nonneg ‖projC g‖, norm_nonneg ((1 - projC) g), norm_nonneg g]
  exact hnorm_le.trans (norm_liftedSubgrad_le_sqrt_card_mul hM hbound hX')

/-- **Global function similarity (`main_v2.tex` line 1066)**: under Euclidean norms, uniform
subgradient norm bound `‖f' v x‖ ≤ M_f` implies `(2 * √|V| * M_f)`-similarity. -/
theorem isGlobalFunctionSimilar_two_mul_of_subgrad_norm_le {S V Ebar : Type*} [Fintype V]
    [Nonempty V] [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    {Xbar : Set Ebar} {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar} {M_f : ℝ} (hM : 0 ≤ M_f)
    (hf : ∀ v, IsSubgradOracleOn Xbar (f v) (f' v))
    (hbound : ∀ v, ∀ x ∈ Xbar, ‖f' v x‖ ≤ M_f)
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) :
    IsGlobalFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f
      (2 * Real.sqrt (Fintype.card V) * M_f) K := by
  obtain ⟨g', hg', hle⟩ := isGlobalFunctionSimilar_of_subgrad_norm_le hM hf hbound K
  refine ⟨g', hg', fun X' hX' hker ↦ (hle X' hX' hker).trans ?_⟩
  have hnn : 0 ≤ Real.sqrt (Fintype.card V) * M_f := by positivity
  rw [mul_assoc]; linarith

/-- **Block function similarity from uniform subgradient norm bounds**:
under Euclidean norms and pairwise orthogonality `K s ∘L (K s').adjoint = 0` (`s ≠ s'`), if
`‖f' v x‖ ≤ M_f` on `Xbar`, then `{f_v}` is `{(√|V| * M_f, K_s)}`-similar, since each `Π_s` is
the orthogonal projection onto `(K s).kerᗮ`. -/
theorem isBlockFunctionSimilar_of_subgrad_norm_le {S V Ebar : Type*} [Fintype V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    [∀ s, FiniteDimensional ℝ (Y s)]
    {Xbar : Set Ebar} {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar} {M_f : ℝ} (hM : 0 ≤ M_f)
    (hf : ∀ v, IsSubgradOracleOn Xbar (f v) (f' v))
    (hbound : ∀ v, ∀ x ∈ Xbar, ‖f' v x‖ ≤ M_f)
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    (horth : ∀ s s', s ≠ s' → K s ∘L (K s').adjoint = 0) :
    IsBlockFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f
      (fun _ ↦ Real.sqrt (Fintype.card V) * M_f) K := by
  refine ⟨horth, f', hf, fun s X' hX' _ ↦ ?_⟩
  change innerDualNorm (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)))
    (blockProj (K s) (liftedSubgrad f' X')) ≤ Real.sqrt (Fintype.card V) * M_f
  rw [innerDualNorm_normSeminorm, blockProj_eq_starProjection]
  set g := liftedSubgrad f' X'
  set P := (K s).kerᗮ.starProjection
  have hinner0 : ⟪g - P g, P g⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).1 ((K s).kerᗮ.sub_starProjection_mem_orthogonal g) (P g)
      ((K s).kerᗮ.starProjection_apply_mem g)
  have hpyth := norm_add_sq_real (g - P g) (P g)
  rw [sub_add_cancel, hinner0] at hpyth
  have hnorm_le : ‖P g‖ ≤ ‖g‖ := by
    nlinarith [sq_nonneg ‖g - P g‖, norm_nonneg (P g), norm_nonneg g]
  exact hnorm_le.trans (norm_liftedSubgrad_le_sqrt_card_mul hM hbound hX')

private lemma lowerSemicontinuous_ereal_add {α : Type*} [TopologicalSpace α]
    {f g : α → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x₀ c hc; cases c using EReal.rec with
  | bot => refine Filter.Eventually.of_forall fun x ↦ bot_lt_iff_ne_bot.2 ?_
           rw [ne_eq, EReal.add_eq_bot_iff, not_or]; exact ⟨hf_bot x, hg_bot x⟩
  | top => exact absurd hc not_top_lt
  | coe c =>
    obtain ⟨a, b, ha, hb, hcab⟩ :
        ∃ a b : ℝ, (a : EReal) < f x₀ ∧ (b : EReal) < g x₀ ∧ c < a + b := by
      induction h1 : f x₀ with
      | bot => exact absurd h1 (hf_bot x₀)
      | top => induction h2 : g x₀ with
        | bot => exact absurd h2 (hg_bot x₀)
        | top => exact ⟨|c| + 1, |c| + 1, EReal.coe_lt_top _, EReal.coe_lt_top _, by
            norm_cast; linarith [abs_nonneg c, le_abs_self c]⟩
        | coe v => exact ⟨c - v + 2, v - 1, EReal.coe_lt_top _,
            EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
      | coe u => induction h2 : g x₀ with
        | bot => exact absurd h2 (hg_bot x₀)
        | top => exact ⟨u - 1, c - u + 2, EReal.coe_lt_coe_iff.2 (by linarith),
            EReal.coe_lt_top _, by linarith⟩
        | coe v =>
          change (c : EReal) < f x₀ + g x₀ at hc
          rw [h1, h2, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hc
          exact ⟨u - (u + v - c) / 3, v - (u + v - c) / 3,
            EReal.coe_lt_coe_iff.2 (by linarith), EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    filter_upwards [hf x₀ a ha, hg x₀ b hb] with x hxa hxb
    exact (EReal.coe_lt_coe_iff.2 hcab).trans_le
      ((EReal.coe_add a b).symm ▸ add_le_add hxa.le hxb.le)

private lemma isProperConvexLsc_blockSumEReal {S : Type*} [Fintype S] {Y : S → Type*}
    [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    {R : ∀ s, Y s → EReal} (hR : ∀ s, IsProperConvexLsc (R s)) :
    IsProperConvexLsc (blockSumEReal R) := by
  classical
  refine ⟨⟨?_, fun y ↦ ereal_sum_ne_bot Finset.univ fun s _ ↦ (hR s).1.2 (y s)⟩, ?_, ?_⟩
  · choose y₀ hy₀ using fun s ↦ (hR s).1.1; refine ⟨(WithLp.equiv 2 (∀ s, Y s)).symm y₀, ?_⟩
    rw [blockSumEReal_apply]; simp only [WithLp.equiv_symm_apply]
    rw [Finset.sum_congr rfl fun s _ ↦ (EReal.coe_toReal (hy₀ s).ne ((hR s).1.2 (y₀ s))).symm,
      ← ereal_coe_sum]; exact EReal.coe_lt_top _
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, blockSumEReal_apply] at hp₁ hp₂ ⊢
    have h1 := ereal_sum_eq_coe_of_le_coe Finset.univ (fun s _ ↦ (hR s).1.2 _) hp₁
    have h2 := ereal_sum_eq_coe_of_le_coe Finset.univ (fun s _ ↦ (hR s).1.2 _) hp₂
    have hsum1 : ∑ s, (R s (p₁.1 s)).toReal ≤ p₁.2 := by
      have hp1' := hp₁; rw [Finset.sum_congr rfl fun s _ ↦ h1 s (Finset.mem_univ s),
        ← ereal_coe_sum, EReal.coe_le_coe_iff] at hp1'; exact hp1'
    have hsum2 : ∑ s, (R s (p₂.1 s)).toReal ≤ p₂.2 := by
      have hp2' := hp₂; rw [Finset.sum_congr rfl fun s _ ↦ h2 s (Finset.mem_univ s),
        ← ereal_coe_sum, EReal.coe_le_coe_iff] at hp2'; exact hp2'
    calc ∑ s, R s ((a • p₁.1 + b • p₂.1) s) ≤
          ∑ s, ((a * (R s (p₁.1 s)).toReal + b * (R s (p₂.1 s)).toReal : ℝ) : EReal) :=
        Finset.sum_le_sum fun s _ ↦ by
          simpa [mem_ofPred_eq] using (hR s).2.1
            (show (p₁.1 s, (R s (p₁.1 s)).toReal) ∈ {q : Y s × ℝ | R s q.1 ≤ q.2} from
              le_of_eq (h1 s (Finset.mem_univ s)))
            (show (p₂.1 s, (R s (p₂.1 s)).toReal) ∈ {q : Y s × ℝ | R s q.1 ≤ q.2} from
              le_of_eq (h2 s (Finset.mem_univ s))) ha hb hab
      _ = ((∑ s, (a * (R s (p₁.1 s)).toReal + b * (R s (p₂.1 s)).toReal) : ℝ) : EReal) :=
        (ereal_coe_sum _ _).symm
      _ ≤ (((a • p₁ + b • p₂).2 : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        change _ ≤ a * p₁.2 + b * p₂.2; nlinarith
  · suffices ∀ t : Finset S, LowerSemicontinuous (fun y : PiLp 2 Y ↦ ∑ s ∈ t, R s (y s)) from
      this Finset.univ
    intro t; induction t using Finset.induction with
    | empty => simp [lowerSemicontinuous_const]
    | insert j s hjs ih =>
      simp_rw [Finset.sum_insert hjs]
      exact lowerSemicontinuous_ereal_add ((hR j).2.2.comp (PiLp.proj (𝕜 := ℝ) 2 Y j).continuous)
        ih (fun y ↦ (hR j).1.2 (y j)) fun y ↦ ereal_sum_ne_bot s fun k _ ↦ (hR k).1.2 (y k)

/-- **Corollary 4.1**: without assuming orthogonality of `{K_s}`,
(1) if `R s y_s ≥ ((ξ + aHat1) / σ_min^+(K)) * ‖y_s‖_*`, then `X` is an `(ε, ε / ξ)`-solution;
(2) if `aHat1 > 0` and `R s y_s ≥ ((1 + ξ) * aHat1 / σ_min^+(K)) * ‖y_s‖_*`, then `consensusProj X`
is an `(ε * (1 + 1 / ξ), 0)`-solution. -/
theorem isEpsDeltaSolution_of_general_penalty {S V Ebar : Type*} [Fintype S] [Fintype V]
    [Nonempty V] [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    [∀ s, FiniteDimensional ℝ (Y s)]
    {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    (hf : ∀ v, IsSubgradOracleOn Xbar (f v) (f' v))
    {pE : Seminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))} (hpE : IsDefiniteSeminorm pE)
    {pF : ∀ s, Seminorm ℝ (Y s)}
    {pF_all : Seminorm ℝ (PiLp 2 Y)} (hpF_all : IsDefiniteSeminorm pF_all)
    (hpF_dual : ∀ y : PiLp 2 Y, innerDualNorm pF_all y ≤ ∑ s, innerDualNorm (pF s) (y s))
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    (hK : HasConsensusKernel (blockDiagOp K))
    (h1_ne : ∃ Z : PiLp 2 (fun _ : V ↦ Ebar),
      (1 - consensusProj (V := V) (Ebar := Ebar)) Z ≠ 0)
    {R : ∀ s, Y s → EReal} (hR : ∀ s, IsProperConvexLsc (R s)) (hR0 : ∀ s, R s 0 = 0)
    {aHat1 : ℝ}
    (ha_bound : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      innerDualNorm pE ((1 - consensusProj (V := V) (Ebar := Ebar)) (liftedSubgrad f' X')) ≤
        aHat1)
    {Xstar X : PiLp 2 (fun _ : V ↦ Ebar)}
    (hXstar_mem : Xstar ∈ liftedConvexSet (V := V) Xbar)
    (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hX : X ∈ liftedConvexSet (V := V) Xbar) {y : PiLp 2 Y}
    (hy : ∀ s, y s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)))
    {ε ξ : ℝ} (hξ : 0 < ξ)
    (hgap : (⨆ Y' : {Y' : PiLp 2 Y //
        ∀ s, Y' s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))},
      (realDualityGap (liftedObj f) K (fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))
        (X, y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal)) :
    ((∀ s (y_s : Y s),
        (((ξ + aHat1) / minNonzeroSingularVal pE pF_all (blockDiagOp K) *
          innerDualNorm (pF s) y_s : ℝ) : EReal) ≤ R s y_s) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        ε (ε / ξ) X) ∧
    (0 < aHat1 →
      (∀ s (y_s : Y s),
        (((1 + ξ) * aHat1 / minNonzeroSingularVal pE pF_all (blockDiagOp K) *
          innerDualNorm (pF s) y_s : ℝ) : EReal) ≤ R s y_s) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        (ε * (1 + 1 / ξ)) 0 (consensusProj (V := V) (Ebar := Ebar) X)) := by
  let K1 : Unit → PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] PiLp 2 Y := fun _ ↦ blockDiagOp K
  let R1 : Unit → PiLp 2 Y → EReal := fun _ ↦ blockSumEReal R
  have hgap1 : (⨆ Y' : {Y' : PiLp 2 (fun _ : Unit ↦ PiLp 2 Y) //
      ∀ u, Y' u ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (PiLp 2 Y)) (R1 u))},
    (realDualityGap (liftedObj f) K1 (fun u ↦ TauCeti.fenchelConjugate (innerₗ (PiLp 2 Y)) (R1 u))
      (X, (WithLp.equiv 2 (∀ _ : Unit, PiLp 2 Y)).symm (fun _ ↦ y)) (Xstar, Y'.1) : EReal)) ≤
      (ε : EReal) := by
    refine le_trans (iSup_le fun Y' ↦ ?_) hgap
    have hy'_dom : ∀ s, Y'.1 () s ∈
        erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)) := by
      have hmem := Y'.2 ()
      rwa [erealEffDom_fenchelConjugate_blockSumEReal (fun s ↦ (hR s).1)] at hmem
    let u' : {u : PiLp 2 Y //
        ∀ s, u s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))} :=
      ⟨Y'.1 (), hy'_dom⟩
    have heq : realDualityGap (liftedObj f) K1
        (fun u ↦ TauCeti.fenchelConjugate (innerₗ (PiLp 2 Y)) (R1 u))
        (X, (WithLp.equiv 2 (∀ _ : Unit, PiLp 2 Y)).symm (fun _ ↦ y)) (Xstar, Y'.1) =
        realDualityGap (liftedObj f) K
          (fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)) (X, y) (Xstar, u'.1) := by
      simp only [realDualityGap_def, Fintype.sum_unique, R1,
        fenchelConjugate_blockSumEReal (fun s ↦ (hR s).1), WithLp.equiv_symm_apply]
      rw [toReal_sum_of_ne_top_ne_bot Finset.univ (fun s _ ↦ (hy'_dom s).ne)
            (fun s _ ↦ (hR s).fenchelConjugate.1.2 _),
          toReal_sum_of_ne_top_ne_bot Finset.univ (fun s _ ↦ (hy s).ne)
            (fun s _ ↦ (hR s).fenchelConjugate.1.2 _)]
      simp [PiLp.inner_apply, K1, u']
    rw [heq]; exact le_iSup (fun u : {u : PiLp 2 Y //
        ∀ s, u s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))} ↦
      (realDualityGap (liftedObj f) K
        (fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)) (X, y) (Xstar, u.1) : EReal)) u'
  have horth_main := isEpsDeltaSolution_of_orthogonal_penalty hXbar hf hpE
    (pF := fun _ : Unit ↦ pF_all) (fun _ ↦ hpF_all) (hasConsensusKernel_unit_blockDiagOp hK)
    (fun s s' hne ↦ absurd (Subsingleton.elim s s') hne)
    (fun u ↦ let ⟨Z, hZ⟩ := h1_ne; ⟨Z, by
      change blockProj (K1 u) Z ≠ 0; rw [blockProj_unit_blockDiagOp hK u]; exact hZ⟩)
    (fun _ ↦ isProperConvexLsc_blockSumEReal hR) (fun _ ↦ by simp [blockSumEReal_apply, hR0])
    (a := fun _ : Unit ↦ aHat1)
    (fun u X' hX' hker' ↦ by
      change innerDualNorm pE (blockProj (K1 u) (liftedSubgrad f' X')) ≤ aHat1
      rw [blockProj_unit_blockDiagOp hK u]
      exact ha_bound X' hX' fun s ↦ congrArg (fun W : PiLp 2 Y ↦ W s) (hker' ()))
    hXstar_mem (fun _ ↦ by ext s; exact hXstar_ker s)
    (fun X' hX' hker' ↦ hXstar_min X' hX' fun s ↦ congrArg (fun W : PiLp 2 Y ↦ W s) (hker' ()))
    hX (y := (WithLp.equiv 2 (∀ _ : Unit, PiLp 2 Y)).symm (fun _ ↦ y))
    (fun _ ↦ by
      rw [WithLp.equiv_symm_apply, erealEffDom_fenchelConjugate_blockSumEReal (fun s ↦ (hR s).1)]
      exact hy)
    hξ hgap1
  have haHat_nn : 0 ≤ aHat1 :=
    le_trans (innerDualNorm_nonneg hpE _) (ha_bound Xstar hXstar_mem hXstar_ker)
  have hσ_pos : 0 < minNonzeroSingularVal pE pF_all (blockDiagOp K) :=
    minNonzeroSingularVal_pos hpE hpF_all (let ⟨Z, hZ⟩ := h1_ne; ⟨Z, by
      change blockProj (K1 ()) Z ≠ 0; rw [blockProj_unit_blockDiagOp hK ()]; exact hZ⟩)
  have hlift : ∀ {c : ℝ}, 0 ≤ c →
      (∀ s (y_s : Y s), ((c * innerDualNorm (pF s) y_s : ℝ) : EReal) ≤ R s y_s) →
      ∀ y_all : PiLp 2 Y,
        ((c * innerDualNorm pF_all y_all : ℝ) : EReal) ≤ blockSumEReal R y_all :=
    fun {c} hc hR_c y_all ↦
      calc ((c * innerDualNorm pF_all y_all : ℝ) : EReal) ≤
            ((c * ∑ s, innerDualNorm (pF s) (y_all s) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left (hpF_dual y_all) hc)
        _ = ∑ s, ((c * innerDualNorm (pF s) (y_all s) : ℝ) : EReal) := by
          rw [Finset.mul_sum, ereal_coe_sum]
        _ ≤ blockSumEReal R y_all := Finset.sum_le_sum fun s _ ↦ hR_c s (y_all s)
  exact ⟨fun hR1 ↦ horth_main.1 fun _ y_all ↦ hlift (by positivity) hR1 y_all,
    fun ha_pos hR2 ↦ horth_main.2 (fun _ ↦ ha_pos) fun _ y_all ↦ hlift (by positivity) hR2 y_all⟩

/-- Euclidean `ℓ₂` product dual-norm inequality `‖y‖ ≤ ∑ s, ‖y s‖` on `PiLp 2 Y`. -/
theorem innerDualNorm_normSeminorm_piLp_le_sum {S : Type*} [Fintype S] {Y : S → Type*}
    [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)] (y : PiLp 2 Y) :
    innerDualNorm (normSeminorm ℝ (PiLp 2 Y)) y ≤
      ∑ s, innerDualNorm (normSeminorm ℝ (Y s)) (y s) := by
  classical
  simp only [innerDualNorm_normSeminorm]
  have hsq : ‖y‖ ^ 2 ≤ (∑ s, ‖y s‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    suffices ∀ t : Finset S, ∑ s ∈ t, ‖y s‖ ^ 2 ≤ (∑ s ∈ t, ‖y s‖) ^ 2 from this Finset.univ
    intro t; induction t using Finset.induction with
    | empty => simp
    | insert j u hju ih =>
      rw [Finset.sum_insert hju, Finset.sum_insert hju, add_sq]
      have hnn : 0 ≤ 2 * ‖y j‖ * ∑ s ∈ u, ‖y s‖ :=
        mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
          (Finset.sum_nonneg fun s _ ↦ norm_nonneg _)
      linarith
  nlinarith [norm_nonneg y, Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ norm_nonneg (y s)]

/-- **Dual Bregman radius bound (`main_v2.tex` line 1179)**: for `R_s = scaledDualNormEReal
(normSeminorm ℝ F_s) lam` (`0 ≤ lam`), every `y_s ∈ dom(R_s^*)` satisfies
`bregmanDivergence halfNormSq y_s 0 ≤ (1 / 2) * lam ^ 2` (so `2 * D_s^y = lam ^ 2`). -/
theorem sup_bregmanDivergence_halfNormSq_scaledDualNorm {F_s : Type*}
    [NormedAddCommGroup F_s] [InnerProductSpace ℝ F_s] [FiniteDimensional ℝ F_s]
    {lam : ℝ} (hlam : 0 ≤ lam) {y_s : F_s}
    (hy_s : y_s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ F_s)
      (scaledDualNormEReal (normSeminorm ℝ F_s) lam))) :
    bregmanDivergence halfNormSq y_s 0 ≤ (1 / 2 : ℝ) * lam ^ 2 := by
  rw [erealEffDom_fenchelConjugate_scaledDualNormEReal isDefiniteSeminorm_normSeminorm hlam] at hy_s
  have hnorm : ‖y_s‖ ≤ lam := by simpa using hy_s
  rw [bregmanDivergence_halfNormSq, sub_zero]; nlinarith [norm_nonneg y_s]

end FunctionSimilarityAndGeneralPenalty

/-! ### 5. Good initialization distance bound -/

section GoodInitialization

variable {S V Ebar : Type*} [Fintype S] [Fintype V]
  [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
  [∀ s, FiniteDimensional ℝ (Y s)]

omit [FiniteDimensional ℝ Ebar] in
private lemma subgrad_strong_convex_le {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {f : Ebar → ℝ} {f' g' : Ebar → Ebar} {μ M : ℝ}
    (hf : IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ M f f')
    (hg' : IsSubgradOracleOn Xbar f g') {x x' : Ebar} (hx : x ∈ Xbar) (hx' : x' ∈ Xbar) :
    f x' + ⟪g' x', x - x'⟫_ℝ + (μ / 2) * ‖x - x'‖ ^ 2 ≤ f x := by
  have hsc := hf.strongConvexOn
  set φ : ℝ → ℝ := fun t ↦ ⟪g' x', x - x'⟫_ℝ + (1 - t) * ((μ / 2) * ‖x - x'‖ ^ 2)
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ f x - f x' := fun t ht ↦ by
    have hz : (1 - t) • x' + t • x ∈ Xbar :=
      hXbar hx' hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have h1 := hsc.2 hx' hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have h2 := hg' x' hx' ((1 - t) • x' + t • x) hz
    dsimp only at h1
    simp only [smul_eq_mul] at h1
    rw [norm_sub_rev] at h1
    rw [show (1 - t) • x' + t • x - x' = t • (x - x') by module, inner_smul_right] at h2
    have hring : t * (⟪g' x', x - x'⟫_ℝ + (1 - t) * ((μ / 2) * ‖x - x'‖ ^ 2)) ≤
        t * (f x - f x') := by
      linarith [show (1 - t) * f x' + t * f x - (1 - t) * t * ((μ / 2) * ‖x - x'‖ ^ 2) =
        f x' + t * (f x - f x') - t * ((1 - t) * ((μ / 2) * ‖x - x'‖ ^ 2)) by ring]
    exact le_of_mul_le_mul_left hring ht.1
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 (⟪g' x', x - x'⟫_ℝ + (μ / 2) * ‖x - x'‖ ^ 2)) := by
    have hc : Continuous φ := by dsimp [φ]; fun_prop
    exact hc.continuousWithinAt.trans_eq (congrArg 𝓝 (by dsimp [φ]; ring))
  linarith [le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)]

/-- **Lemma 4.4 (`\label{lm:good_init}`, block `{(a_s, K_s)}`-similar version)**: under Euclidean
norms, `μ > 0`, `{(a_s, K_s)}`-similarity, and `F(Xhat) ≤ F(Xstar) + ε₀`,
`‖Xhat - Xstar‖ ≤ aTilde / μ + √((aTilde / μ)^2 + 2 ε₀ / μ)` where `aTilde = √(∑ s, a s ^ 2)`. -/
theorem good_init_norm_sub_le [Nonempty V] {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar} {μ M_f : ℝ} (hμ : 0 < μ)
    (hf : ∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ M_f (f v) (f' v))
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    (hK : HasConsensusKernel (blockDiagOp K))
    {a : S → ℝ}
    (hsim : IsBlockFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f a K)
    {Xstar Xhat : PiLp 2 (fun _ : V ↦ Ebar)}
    (hXstar_mem : Xstar ∈ liftedConvexSet (V := V) Xbar)
    (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hXhat_mem : Xhat ∈ liftedConvexSet (V := V) Xbar)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hsubopt : liftedObj f Xhat ≤ liftedObj f Xstar + ε₀) :
    let aTilde := Real.sqrt (∑ s, a s ^ 2)
    ‖Xhat - Xstar‖ ≤ aTilde / μ + Real.sqrt ((aTilde / μ) ^ 2 + 2 * ε₀ / μ) := by
  classical
  intro aTilde
  obtain ⟨horth, g', hg', ha_bound⟩ := hsim
  have ha_nn : ∀ s, 0 ≤ a s := fun s ↦
    le_trans (innerDualNorm_nonneg isDefiniteSeminorm_normSeminorm _)
      (ha_bound s Xstar hXstar_mem hXstar_ker)
  let projC := consensusProj (V := V) (Ebar := Ebar)
  have hsum_proj : ∑ s, blockProj (K s) (Xhat - Xstar) = (1 - projC) (Xhat - Xstar) := by
    rw [sub_consensusProj_eq_sum_blockProj hK horth, sum_apply]; rfl
  have hsplit : Xhat - Xstar = projC (Xhat - Xstar) + ∑ s, blockProj (K s) (Xhat - Xstar) := by
    rw [hsum_proj]; simp
  have hsum_sq_le : ∑ s, ‖blockProj (K s) (Xhat - Xstar)‖ ^ 2 ≤ ‖Xhat - Xstar‖ ^ 2 := by
    have horth_sum : ∀ t : Finset S, ∑ s ∈ t, ‖blockProj (K s) (Xhat - Xstar)‖ ^ 2 =
        ‖∑ s ∈ t, blockProj (K s) (Xhat - Xstar)‖ ^ 2 := fun t ↦ by
      induction t using Finset.induction with
      | empty => simp
      | insert j u hju ih =>
        rw [Finset.sum_insert hju, Finset.sum_insert hju, ih, norm_add_sq_real, inner_sum]
        have hz : ∑ i ∈ u, ⟪blockProj (K j) (Xhat - Xstar), blockProj (K i) (Xhat - Xstar)⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [inner_blockProj_left (K i)]
            dsimp only [blockProj]; simp only [ContinuousLinearMap.comp_apply]
            have hkill : (K i) ((K j).adjoint (((K j ∘L (K j).adjoint).moorePenrose
                (Submodule.isClosed_of_finiteDimensional _)) ((K j) (Xhat - Xstar)))) = 0 := by
              rw [← ContinuousLinearMap.comp_apply (K i) (K j).adjoint,
                horth i j (fun h : i = j ↦ hju (h ▸ hi)), zero_apply]
            rw [hkill, map_zero, map_zero, inner_zero_left]
        rw [hz]; ring
    have hproj_orth : ⟪projC (Xhat - Xstar), ∑ s, blockProj (K s) (Xhat - Xstar)⟫_ℝ = 0 := by
      rw [hsum_proj, real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left,
        consensusProj_adjoint]
      have hidem : projC ((1 - projC) (Xhat - Xstar)) = 0 := by
        change projC ((Xhat - Xstar) - projC (Xhat - Xstar)) = 0
        rw [map_sub, ← ContinuousLinearMap.comp_apply, consensusProj_idem, sub_self]
      rw [hidem, inner_zero_left]
    have hpyth := norm_add_sq_real (projC (Xhat - Xstar)) (∑ s, blockProj (K s) (Xhat - Xstar))
    rw [← hsplit, hproj_orth] at hpyth; rw [horth_sum Finset.univ]
    nlinarith [sq_nonneg ‖projC (Xhat - Xstar)‖]
  have hcs_sum : ∑ s, a s * ‖blockProj (K s) (Xhat - Xstar)‖ ≤ aTilde * ‖Xhat - Xstar‖ := by
    have hsq :
        (∑ s, a s * ‖blockProj (K s) (Xhat - Xstar)‖) ^ 2 ≤ (aTilde * ‖Xhat - Xstar‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg (a s))]
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
        (fun s ↦ ‖blockProj (K s) (Xhat - Xstar)‖)).trans
        (mul_le_mul_of_nonneg_left hsum_sq_le (Finset.sum_nonneg fun s _ ↦ sq_nonneg (a s)))
    nlinarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦
      mul_nonneg (ha_nn s) (norm_nonneg (blockProj (K s) (Xhat - Xstar))),
      mul_nonneg (Real.sqrt_nonneg (∑ s, a s ^ 2)) (norm_nonneg (Xhat - Xstar))]
  have hXstar_proj : projC Xstar = Xstar :=
    (sub_eq_zero.1 ((sub_consensusProj_eq_zero_iff Xstar).2
      ((hK Xstar).1 (by ext s; simp [hXstar_ker s])))).symm
  let Xproj := projC Xhat
  have hXproj_mem : Xproj ∈ liftedConvexSet (V := V) Xbar :=
    Convex.consensusProj_mem_liftedConvexSet hXbar hXhat_mem
  have hXproj_sub : Xproj - Xstar = projC (Xhat - Xstar) := by
    dsimp [Xproj]; rw [map_sub, hXstar_proj]
  have hquad : (μ / 2) * ‖Xhat - Xstar‖ ^ 2 ≤ aTilde * ‖Xhat - Xstar‖ + ε₀ := by
    let φ : ℝ → ℝ := fun t ↦ (μ / 2) * ‖Xhat - ((1 - t) • Xstar + t • Xproj)‖ ^ 2
    have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ aTilde * ‖Xhat - Xstar‖ + ε₀ := fun t ht ↦ by
      let Xt := (1 - t) • Xstar + t • Xproj
      have hXt_mem : Xt ∈ liftedConvexSet (V := V) Xbar :=
        convex_liftedConvexSet hXbar hXstar_mem hXproj_mem
          (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hXt_ker : ∀ s, K s Xt = 0 := fun s ↦
        congrArg (fun W : PiLp 2 Y ↦ W s) ((hK Xt).2 fun v v' ↦ by
          have hc := (hK Xstar).1 (by ext s'; simp [hXstar_ker s']) v v'
          have hp : Xproj v = Xproj v' := by
            dsimp [Xproj, projC]; rw [consensusProj_apply, consensusProj_apply]
          simp [Xt, hc, hp])
      have hXt_min : liftedObj f Xstar ≤ liftedObj f Xt := hXstar_min Xt hXt_mem hXt_ker
      have hsc_t : (μ / 2) * ‖Xhat - Xt‖ ^ 2 ≤ -⟪liftedSubgrad g' Xt, Xhat - Xt⟫_ℝ + ε₀ := by
        have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
          subgrad_strong_convex_le hXbar (hf v) (hg' v) (hXhat_mem v) (hXt_mem v)
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        have hnorm_sq : ∑ v : V, ‖Xhat v - Xt v‖ ^ 2 = ‖Xhat - Xt‖ ^ 2 := by
          simpa using (PiLp.norm_sq_eq_of_L2 (fun _ : V ↦ Ebar) (Xhat - Xt)).symm
        have hin : ∑ v : V, ⟪g' v (Xt v), Xhat v - Xt v⟫_ℝ =
            ⟪liftedSubgrad g' Xt, Xhat - Xt⟫_ℝ := by simp [PiLp.inner_apply, liftedSubgrad_apply]
        rw [hnorm_sq, hin, ← liftedObj_apply, ← liftedObj_apply] at hsum; linarith
      have hopt_t : 0 ≤ ⟪liftedSubgrad g' Xt, projC (Xhat - Xstar)⟫_ℝ := by
        have hsub_star := isSubgradOracleOn_liftedObj hg' Xt hXt_mem Xstar hXstar_mem
        have hneg : ⟪liftedSubgrad g' Xt, Xstar - Xt⟫_ℝ ≤ 0 := by linarith
        rw [show Xstar - Xt = -(t • (Xproj - Xstar)) by dsimp [Xt]; module,
          hXproj_sub, inner_neg_right, real_inner_smul_right] at hneg
        exact le_of_mul_le_mul_left (show t * 0 ≤
          t * ⟪liftedSubgrad g' Xt, projC (Xhat - Xstar)⟫_ℝ by linarith) ht.1
      have hsub_Xt : Xhat - Xt =
          (1 - t) • projC (Xhat - Xstar) + ∑ s, blockProj (K s) (Xhat - Xstar) :=
        calc Xhat - Xt = (Xhat - Xstar) - t • (Xproj - Xstar) := by dsimp [Xt]; module
          _ = (projC (Xhat - Xstar) + ∑ s, blockProj (K s) (Xhat - Xstar)) -
                t • projC (Xhat - Xstar) := congrArg₂ (fun u v ↦ u - t • v) hsplit hXproj_sub
          _ = (1 - t) • projC (Xhat - Xstar) + ∑ s, blockProj (K s) (Xhat - Xstar) := by module
      have hlin_t : -⟪liftedSubgrad g' Xt, Xhat - Xt⟫_ℝ ≤ aTilde * ‖Xhat - Xstar‖ := by
        have hnn_c : 0 ≤ (1 - t) * ⟪liftedSubgrad g' Xt, projC (Xhat - Xstar)⟫_ℝ :=
          mul_nonneg (sub_nonneg.2 ht.2.le) hopt_t
        have h1 : -⟪liftedSubgrad g' Xt, Xhat - Xt⟫_ℝ ≤
            ∑ s, ⟪liftedSubgrad g' Xt, -blockProj (K s) (Xhat - Xstar)⟫_ℝ := by
          rw [hsub_Xt, inner_add_right, real_inner_smul_right, inner_sum]
          have hneg_sum : -∑ s, ⟪liftedSubgrad g' Xt, blockProj (K s) (Xhat - Xstar)⟫_ℝ =
              ∑ s, ⟪liftedSubgrad g' Xt, -blockProj (K s) (Xhat - Xstar)⟫_ℝ := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ (inner_neg_right _ _).symm
          linarith
        have h2 : ∑ s, ⟪liftedSubgrad g' Xt, -blockProj (K s) (Xhat - Xstar)⟫_ℝ ≤
            ∑ s, a s * ‖blockProj (K s) (Xhat - Xstar)‖ := Finset.sum_le_sum fun s _ ↦ by
          rw [inner_neg_right, inner_blockProj_left (K s), real_inner_comm]
          have hcs := inner_le_mul_innerDualNorm isDefiniteSeminorm_normSeminorm
            (-blockProj (K s) (Xhat - Xstar)) (blockProj (K s) (liftedSubgrad g' Xt))
          rw [inner_neg_left, map_neg_eq_map, coe_normSeminorm] at hcs
          exact hcs.trans ((mul_le_mul_of_nonneg_left (ha_bound s Xt hXt_mem hXt_ker)
            (norm_nonneg _)).trans_eq (mul_comm _ _))
        linarith
      dsimp [φ]; linarith
    have hlim : Tendsto φ (𝓝[>] 0) (𝓝 ((μ / 2) * ‖Xhat - Xstar‖ ^ 2)) := by
      have hc : Continuous φ := by dsimp [φ]; fun_prop
      exact hc.continuousWithinAt.trans_eq (congrArg 𝓝 (by simp [φ]))
    exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)
  have hmul : ‖Xhat - Xstar‖ ^ 2 ≤ 2 * (aTilde / μ) * ‖Xhat - Xstar‖ + 2 * ε₀ / μ := by
    have h2 := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 2 / μ by positivity)
    have h1' : (2 / μ) * ((μ / 2) * ‖Xhat - Xstar‖ ^ 2) = ‖Xhat - Xstar‖ ^ 2 := by
      field_simp [hμ.ne']
    have h3' : (2 / μ) * (aTilde * ‖Xhat - Xstar‖ + ε₀) =
        2 * (aTilde / μ) * ‖Xhat - Xstar‖ + 2 * ε₀ / μ := by field_simp [hμ.ne']
    linarith
  have hrad_nn : 0 ≤ (aTilde / μ) ^ 2 + 2 * ε₀ / μ :=
    add_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg zero_le_two hε₀) hμ.le)
  have hsq : (‖Xhat - Xstar‖ - aTilde / μ) ^ 2 ≤ (aTilde / μ) ^ 2 + 2 * ε₀ / μ := by linarith
  have habs : ‖Xhat - Xstar‖ - aTilde / μ ≤ Real.sqrt ((‖Xhat - Xstar‖ - aTilde / μ) ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
  linarith [Real.sqrt_le_sqrt hsq, hrad_nn]

/-- **Lemma 4.4 (`\label{lm:good_init}`, global `aHat1`-similar version)**: under Euclidean norms,
`μ > 0`, `aHat1`-similarity, and `F(Xhat) ≤ F(Xstar) + ε₀`,
`‖Xhat - Xstar‖ ≤ aHat1 / μ + √((aHat1 / μ)^2 + 2 ε₀ / μ)`. -/
theorem good_init_norm_sub_le_global [Nonempty V] {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar} {μ M_f : ℝ} (hμ : 0 < μ)
    (hf : ∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ M_f (f v) (f' v))
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    (hK : HasConsensusKernel (blockDiagOp K))
    {aHat1 : ℝ}
    (hsim : IsGlobalFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f aHat1 K)
    {Xstar Xhat : PiLp 2 (fun _ : V ↦ Ebar)}
    (hXstar_mem : Xstar ∈ liftedConvexSet (V := V) Xbar)
    (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hXhat_mem : Xhat ∈ liftedConvexSet (V := V) Xbar)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hsubopt : liftedObj f Xhat ≤ liftedObj f Xstar + ε₀) :
    ‖Xhat - Xstar‖ ≤ aHat1 / μ + Real.sqrt ((aHat1 / μ) ^ 2 + 2 * ε₀ / μ) := by
  let K1 : Unit → PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] PiLp 2 Y := fun _ ↦ blockDiagOp K
  obtain ⟨g', hg', ha_bound⟩ := hsim
  have haHat_nn : 0 ≤ aHat1 :=
    le_trans (innerDualNorm_nonneg isDefiniteSeminorm_normSeminorm _)
      (ha_bound Xstar hXstar_mem hXstar_ker)
  have hsim1 : IsBlockFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)))
      f (fun _ : Unit ↦ aHat1) K1 :=
    ⟨fun s s' hne ↦ absurd (Subsingleton.elim s s') hne, g', hg', fun u X' hX' hker' ↦ by
      change innerDualNorm (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)))
        (blockProj (K1 u) (liftedSubgrad g' X')) ≤ aHat1
      rw [blockProj_unit_blockDiagOp hK u]
      exact ha_bound X' hX' fun s ↦ congrArg (fun W : PiLp 2 Y ↦ W s) (hker' ())⟩
  have hres := good_init_norm_sub_le hXbar hμ hf (hasConsensusKernel_unit_blockDiagOp hK)
    hsim1 hXstar_mem (fun _ ↦ by ext s; exact hXstar_ker s)
    (fun X' hX' hker' ↦ hXstar_min X' hX' fun s ↦ congrArg (fun W : PiLp 2 Y ↦ W s) (hker' ()))
    hXhat_mem hε₀ hsubopt
  simp only [Fintype.sum_unique] at hres; rwa [Real.sqrt_sq haHat_nn] at hres

end GoodInitialization

end Papers.arxiv_2506_15387
