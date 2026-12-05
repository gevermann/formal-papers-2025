module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Leplaideur, "On the speed of
   convergence of the pressure function at zero temperature", arXiv:2501.10932,
   https://arxiv.org/abs/2501.10932. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2501_10932.ZeroPotentialEigenmeasure

import Mathlib.Analysis.Subadditive

/-!
# Conformal Eigenmeasure on Neighborhood Subshifts (`arXiv:2501.10932`)

Constructs the conformal Borel probability eigenmeasure $\nu_\varepsilon$ for the restricted zero
potential on the maximal invariant subshift $\Sigma_{C, \varepsilon}$ via higher-block recoding
and subadditive topological entropy (`eq1-entropipi`, Section 3.1).

## Source correspondence
- `main.tex`:
  - Section 3.1 (lines 821, 910–917, 947): conformal eigenmeasure
    `exists_conformal_eigenmeasure_maxInvNbhd` on `maxInvNbhd T C ε`.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2501_10932

section ConformalEigenmeasure

private abbrev NbhdBlock {ι : Type*} (T : ι → ι → Prop)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) (M : ℕ) :=
  {w : Fin (M + 1) → ι //
    (∀ j : ℕ, (hj : j + 1 < M + 1) → T (w ⟨j, by omega⟩) (w ⟨j + 1, hj⟩)) ∧
    IsSubshiftWord T C M (fun j : Fin M ↦ w ⟨j.1, by omega⟩) ∧
    IsSubshiftWord T C M (fun j : Fin M ↦ w ⟨j.1 + 1, by omega⟩)}

private def nbhdBlockRel {ι : Type*} (T : ι → ι → Prop)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) (M : ℕ)
    (u v : NbhdBlock T C M) : Prop :=
  (∀ j : Fin M, u.1 ⟨j.1 + 1, by omega⟩ = v.1 ⟨j.1, by omega⟩) ∧
  T (u.1 ⟨M, by omega⟩) (v.1 ⟨M, by omega⟩)

private def nbhdDecodeBlock {ι : Type*} {T : ι → ι → Prop}
    {C : Set (Dynamics.OneSidedMarkovSpace T)} {M : ℕ}
    (z : Dynamics.OneSidedMarkovSpace (nbhdBlockRel T C M)) :
    Dynamics.OneSidedMarkovSpace T :=
  ⟨fun k ↦ (z.1 k).1 ⟨0, Nat.succ_pos M⟩, fun k ↦ by
    cases M with
    | zero => exact (z.2 k).2
    | succ m =>
      have hstep := (z.1 k).2.1 0 (by omega); have hov := (z.2 k).1 ⟨0, by omega⟩
      dsimp only at hstep hov; rw [hov] at hstep; exact hstep⟩

private lemma nbhdDecodeBlock_add {ι : Type*} {T : ι → ι → Prop}
    {C : Set (Dynamics.OneSidedMarkovSpace T)} {M : ℕ}
    (z : Dynamics.OneSidedMarkovSpace (nbhdBlockRel T C M)) (k j : ℕ) (hj : j < M + 1) :
    (nbhdDecodeBlock z).1 (k + j) = (z.1 k).1 ⟨j, hj⟩ := by
  induction j generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [show k + (r + 1) = (k + 1) + r by omega, ih (k + 1) (by omega)]
    exact ((z.2 k).1 ⟨r, by omega⟩).symm

private lemma nbhdDecodeBlock_mem {ι : Type*} {T : ι → ι → Prop}
    {C : Set (Dynamics.OneSidedMarkovSpace T)} {ε : ℝ} {M : ℕ}
    (hdist : ∀ x y : Dynamics.OneSidedMarkovSpace T,
      sftDist x y < ε ↔ Dynamics.OneSidedAgreesUpTo M x y)
    (z : Dynamics.OneSidedMarkovSpace (nbhdBlockRel T C M)) :
    nbhdDecodeBlock z ∈ maxInvNbhd T C ε := by
  intro k; obtain ⟨y, hyC, hy_eq⟩ := (z.1 k).2.2.1
  refine ⟨y, hyC, (hdist _ y).mpr fun j hj ↦ ?_⟩
  rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, add_comm j k,
    nbhdDecodeBlock_add z k j (by omega), hy_eq ⟨j, hj⟩]

private def nbhdEncodeBlock {ι : Type*} {T : ι → ι → Prop}
    {C : Set (Dynamics.OneSidedMarkovSpace T)} {ε : ℝ} {M : ℕ}
    (hdist : ∀ x y : Dynamics.OneSidedMarkovSpace T,
      sftDist x y < ε ↔ Dynamics.OneSidedAgreesUpTo M x y)
    (x : Dynamics.OneSidedMarkovSpace T) (hx : x ∈ maxInvNbhd T C ε) :
    Dynamics.OneSidedMarkovSpace (nbhdBlockRel T C M) :=
  ⟨fun k ↦ ⟨fun j : Fin (M + 1) ↦ x.1 (k + j.1),
    fun j hj ↦ by dsimp only; rw [show k + (j + 1) = k + j + 1 by omega]; exact x.2 (k + j),
    by obtain ⟨y, hyC, hxy⟩ := hx k; refine ⟨y, hyC, fun j ↦ ?_⟩
       rw [← (hdist _ y).mp hxy j.1 j.2, Dynamics.oneSidedMarkovShift_iterate_val_apply, add_comm],
    by obtain ⟨y, hyC, hxy⟩ := hx (k + 1); refine ⟨y, hyC, fun j ↦ ?_⟩
       rw [← (hdist _ y).mp hxy j.1 j.2, Dynamics.oneSidedMarkovShift_iterate_val_apply,
         show j.1 + (k + 1) = k + (j.1 + 1) by omega]⟩,
   fun k ↦ ⟨fun j ↦ by exact congrArg x.1 (by dsimp; omega), by
      dsimp only; rw [show k + 1 + M = k + M + 1 by omega]; exact x.2 (k + M)⟩⟩

private lemma continuous_nbhdDecodeBlock {ι : Type*} [TopologicalSpace ι]
    (T : ι → ι → Prop) (C : Set (Dynamics.OneSidedMarkovSpace T)) (M : ℕ)
    [TopologicalSpace (NbhdBlock T C M)] [DiscreteTopology (NbhdBlock T C M)] :
    Continuous (nbhdDecodeBlock (T := T) (C := C) (M := M)) :=
  (continuous_pi fun k ↦
    (continuous_apply (⟨0, Nat.succ_pos M⟩ : Fin (M + 1))).comp
      ((continuous_of_discreteTopology
        (f := (Subtype.val : NbhdBlock T C M → Fin (M + 1) → ι))).comp
        ((continuous_apply k).comp continuous_subtype_val))).subtype_mk _

private lemma exists_sftDist_lt_iff_agreesUpTo {ι : Type*} (T : ι → ι → Prop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ x y : Dynamics.OneSidedMarkovSpace T,
      sftDist x y < ε ↔ Dynamics.OneSidedAgreesUpTo M x y := by
  classical
  have hexM : ∃ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) < ε := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, by simpa [one_div, inv_pow, zpow_neg, zpow_natCast] using hm⟩
  refine ⟨Nat.find hexM, fun x y ↦ ?_⟩
  have hM_lt : (2 : ℝ) ^ (-(Nat.find hexM : ℤ)) < ε := Nat.find_spec hexM
  cases hM : Nat.find hexM with
  | zero =>
    rw [hM] at hM_lt; simp only [CharP.cast_eq_zero, neg_zero, zpow_zero] at hM_lt
    exact ⟨fun _ k hk ↦ by omega, fun _ ↦ (sftDist_le_one x y).trans_lt hM_lt⟩
  | succ m =>
    rw [hM] at hM_lt
    have hM_ge : ε ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      have hmin := Nat.find_min hexM (show m < Nat.find hexM by omega); push Not at hmin; exact hmin
    exact ⟨fun hlt ↦ sftDist_lt_pow_iff.mp (hlt.trans_le hM_ge),
      fun hag ↦ (sftDist_le_pow_iff.mpr hag).trans_lt hM_lt⟩

private lemma nbhdTransferOp_intertwine_decodeBlock {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} {C : Set (Dynamics.OneSidedMarkovSpace T)} {ε : ℝ} {M : ℕ}
    [Fintype (NbhdBlock T C M)]
    (hdist : ∀ x y : Dynamics.OneSidedMarkovSpace T,
      sftDist x y < ε ↔ Dynamics.OneSidedAgreesUpTo M x y)
    (z : Dynamics.OneSidedMarkovSpace (nbhdBlockRel T C M))
    (φ : Dynamics.OneSidedMarkovSpace T → ℝ) :
    nbhdTransferOp T (maxInvNbhd T C ε) φ (nbhdDecodeBlock z) =
      Dynamics.sftTransferOp (nbhdBlockRel T C M) 0 (φ ∘ nbhdDecodeBlock) z := by
  classical
  let K_ε := maxInvNbhd T C ε; let T_ε := nbhdBlockRel T C M
  rw [nbhdTransferOp_apply, Dynamics.sftTransferOp_apply, Dynamics.sftBranchTransferOp_def]
  let P_ι := {a : ι // ∃ ha : T a ((nbhdDecodeBlock z).1 0),
    Dynamics.oneSidedMarkovCons a (nbhdDecodeBlock z) ha ∈ K_ε}
  let P_α := {u : NbhdBlock T C M // T_ε u (z.1 0)}
  have hsum_ι :
      (∑ a : ι, if ha : T a ((nbhdDecodeBlock z).1 0) then
          if Dynamics.oneSidedMarkovCons a (nbhdDecodeBlock z) ha ∈ K_ε then
            φ (Dynamics.oneSidedMarkovCons a (nbhdDecodeBlock z) ha) else 0 else 0) =
      ∑ p : P_ι, φ (Dynamics.oneSidedMarkovCons p.1 (nbhdDecodeBlock z) p.2.choose) := by
    have hsub :
        (∑ a : ι, if ha : T a ((nbhdDecodeBlock z).1 0) then
            if Dynamics.oneSidedMarkovCons a (nbhdDecodeBlock z) ha ∈ K_ε then
              φ (Dynamics.oneSidedMarkovCons a (nbhdDecodeBlock z) ha) else 0 else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : ι ↦ ∃ ha : T a ((nbhdDecodeBlock z).1 0),
            Dynamics.oneSidedMarkovCons a (nbhdDecodeBlock z) ha ∈ K_ε),
          if ha : T a ((nbhdDecodeBlock z).1 0) then
            if Dynamics.oneSidedMarkovCons a (nbhdDecodeBlock z) ha ∈ K_ε then
              φ (Dynamics.oneSidedMarkovCons a (nbhdDecodeBlock z) ha) else 0 else 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha_not ↦ ?_).symm
      rw [Finset.mem_filter, not_and] at ha_not
      by_cases ha : T a ((nbhdDecodeBlock z).1 0)
      · rw [dite_eq_left ha, ite_eq_right fun hK ↦ ha_not (Finset.mem_univ a) ⟨ha, hK⟩]
      · rw [dite_eq_right ha]
    rw [hsub, Finset.sum_subtype _
      (p := fun a : ι ↦ ∃ ha : T a ((nbhdDecodeBlock z).1 0),
        Dynamics.oneSidedMarkovCons a (nbhdDecodeBlock z) ha ∈ K_ε)
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [dite_eq_left p.2.choose, ite_eq_left p.2.choose_spec]
  have hsum_α :
      (∑ u : NbhdBlock T C M,
        Dynamics.branchWeight T_ε
          (fun y ↦ Real.exp ((0 : Dynamics.OneSidedMarkovSpace T_ε → ℝ) y)) u z *
          (φ ∘ nbhdDecodeBlock) (Dynamics.oneSidedInverseBranch T_ε u z)) =
      ∑ q : P_α, φ (nbhdDecodeBlock (Dynamics.oneSidedMarkovCons q.1 z q.2)) := by
    have hsub :
        (∑ u : NbhdBlock T C M,
          Dynamics.branchWeight T_ε
            (fun y ↦ Real.exp ((0 : Dynamics.OneSidedMarkovSpace T_ε → ℝ) y)) u z *
            (φ ∘ nbhdDecodeBlock) (Dynamics.oneSidedInverseBranch T_ε u z)) =
        ∑ u ∈ Finset.univ.filter (fun u : NbhdBlock T C M ↦ T_ε u (z.1 0)),
          Dynamics.branchWeight T_ε
            (fun y ↦ Real.exp ((0 : Dynamics.OneSidedMarkovSpace T_ε → ℝ) y)) u z *
            (φ ∘ nbhdDecodeBlock) (Dynamics.oneSidedInverseBranch T_ε u z) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu_not ↦ ?_).symm
      rw [Finset.mem_filter, not_and] at hu_not
      rw [Dynamics.branchWeight_of_notMem (hu_not (Finset.mem_univ u)), zero_mul]
    rw [hsub, Finset.sum_subtype _ (p := fun u : NbhdBlock T C M ↦ T_ε u (z.1 0))
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Dynamics.branchWeight_of_mem q.2, Dynamics.oneSidedInverseBranch_of_mem q.2]; simp
  rw [hsum_ι, hsum_α]
  have hcons_eq (q : P_α) :
      ∃ ha : T (q.1.1 ⟨0, Nat.succ_pos M⟩) ((nbhdDecodeBlock z).1 0),
        nbhdDecodeBlock (Dynamics.oneSidedMarkovCons q.1 z q.2) =
          Dynamics.oneSidedMarkovCons (q.1.1 ⟨0, Nat.succ_pos M⟩) (nbhdDecodeBlock z) ha := by
    have ha : T (q.1.1 ⟨0, Nat.succ_pos M⟩) ((nbhdDecodeBlock z).1 0) := by
      cases M with
      | zero => exact q.2.2
      | succ m =>
        have hstep := q.1.2.1 0 (by omega); have hov := q.2.1 ⟨0, by omega⟩
        dsimp only [nbhdDecodeBlock] at hstep hov ⊢; rw [hov] at hstep; exact hstep
    exact ⟨ha, Subtype.ext (funext fun k ↦ by cases k <;> rfl)⟩
  refine (Finset.sum_bij
    (fun (q : P_α) _ ↦
      (⟨q.1.1 ⟨0, Nat.succ_pos M⟩, (hcons_eq q).choose,
        (hcons_eq q).choose_spec ▸ nbhdDecodeBlock_mem hdist _⟩ : P_ι))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun q₁ _ q₂ _ h ↦ by
      have ha_eq : q₁.1.1 ⟨0, Nat.succ_pos M⟩ = q₂.1.1 ⟨0, Nat.succ_pos M⟩ :=
        congrArg Subtype.val h
      refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
      cases hjp : j.1 with
      | zero => rw [show j = ⟨0, Nat.succ_pos M⟩ from Fin.ext hjp, ha_eq]
      | succ r =>
        have hjr : j = ⟨r + 1, by have := j.2; omega⟩ := Fin.ext hjp
        rw [hjr, q₁.2.1 ⟨r, by have := j.2; omega⟩, q₂.2.1 ⟨r, by have := j.2; omega⟩])
    (fun p _ ↦ by
      let y := Dynamics.oneSidedMarkovCons p.1 (nbhdDecodeBlock z) p.2.choose
      let z' := nbhdEncodeBlock hdist y p.2.choose_spec
      have hrel : T_ε (z'.1 0) (z.1 0) := by
        refine ⟨fun j ↦ ?_, ?_⟩
        · dsimp only [z', nbhdEncodeBlock, y]
          rw [show 0 + (j.1 + 1) = (0 + j.1) + 1 by omega,
            Dynamics.oneSidedMarkovCons_val_succ]
          exact nbhdDecodeBlock_add z 0 j.1 (by omega)
        · dsimp only [z', nbhdEncodeBlock, y]
          cases M with
          | zero => simpa [y, nbhdDecodeBlock] using p.2.choose
          | succ m =>
            have h1 : y.1 (0 + (m + 1)) = (nbhdDecodeBlock z).1 m := by
              rw [zero_add]
              exact Dynamics.oneSidedMarkovCons_val_succ p.1 (nbhdDecodeBlock z) p.2.choose m
            have h2 : (z.1 0).1 ⟨m + 1, by omega⟩ = (nbhdDecodeBlock z).1 (m + 1) := by
              simpa using (nbhdDecodeBlock_add z 0 (m + 1) (by omega)).symm
            rw [h1, h2]; exact (nbhdDecodeBlock z).2 m
      refine ⟨⟨z'.1 0, hrel⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun q _ ↦ by
      obtain ⟨_, heq⟩ := hcons_eq q
      exact congrArg φ (heq.trans (Subtype.ext (funext fun k ↦ by cases k <;> rfl))))).symm

private lemma subshiftEntropy_maxInvNbhd_eq_pressure {ι : Type*} [Finite ι]
    {T : ι → ι → Prop} {C : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC_ne : C.Nonempty) (hC_inv : MapsTo (Dynamics.oneSidedMarkovShift T) C C)
    {ε : ℝ} (hε : 0 < ε) {M : ℕ} [Fintype (NbhdBlock T C M)]
    (hdist : ∀ x y : Dynamics.OneSidedMarkovSpace T,
      sftDist x y < ε ↔ Dynamics.OneSidedAgreesUpTo M x y) :
    subshiftEntropy T (maxInvNbhd T C ε) =
      Dynamics.sftTopologicalPressure (nbhdBlockRel T C M) 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let K_ε := maxInvNbhd T C ε; let T_ε := nbhdBlockRel T C M
  obtain ⟨x₀, hx₀C⟩ := hC_ne
  have : Nonempty (Dynamics.OneSidedMarkovSpace T_ε) :=
    ⟨nbhdEncodeBlock hdist x₀ (subset_maxInvNbhd hC_inv hε hx₀C)⟩
  have hcnt_eq (n : ℕ) (hn : 1 ≤ n) :
      subshiftWordCount T K_ε (n + M) = subshiftWordCount T_ε Set.univ n := by
    rw [subshiftWordCount_def, subshiftWordCount_def]
    refine Nat.card_congr
      { toFun := fun w ↦
          ⟨fun i : Fin n ↦ (nbhdEncodeBlock hdist w.2.choose w.2.choose_spec.1).1 i.1,
           ⟨nbhdEncodeBlock hdist w.2.choose w.2.choose_spec.1, trivial, fun _ ↦ rfl⟩⟩
        invFun := fun W ↦
          ⟨fun k : Fin (n + M) ↦ (nbhdDecodeBlock W.2.choose).1 k.1,
           ⟨nbhdDecodeBlock W.2.choose, nbhdDecodeBlock_mem hdist _, fun _ ↦ rfl⟩⟩
        left_inv := fun w ↦ Subtype.ext (funext fun k ↦ by
          let W := (⟨fun i : Fin n ↦ (nbhdEncodeBlock hdist w.2.choose w.2.choose_spec.1).1 i.1,
            ⟨nbhdEncodeBlock hdist w.2.choose w.2.choose_spec.1, trivial, fun _ ↦ rfl⟩⟩ :
            {W : Fin n → NbhdBlock T C M // IsSubshiftWord T_ε Set.univ n W})
          change (nbhdDecodeBlock W.2.choose).1 k.1 = w.1 k
          by_cases hk : k.1 < n
          · have h0 := nbhdDecodeBlock_add W.2.choose k.1 0 (Nat.succ_pos M)
            rw [add_zero] at h0; rw [h0, W.2.choose_spec.2 ⟨k.1, hk⟩]; exact w.2.choose_spec.2 k
          · have hk_eq : k.1 = (n - 1) + (k.1 - (n - 1)) := by omega
            rw [hk_eq, nbhdDecodeBlock_add W.2.choose (n - 1) (k.1 - (n - 1)) (by omega),
              W.2.choose_spec.2 ⟨n - 1, by omega⟩]
            change (w.2.choose).1 ((n - 1) + (k.1 - (n - 1))) = w.1 k
            rw [← hk_eq]; exact w.2.choose_spec.2 k)
        right_inv := fun W ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ by
          let w := (⟨fun k : Fin (n + M) ↦ (nbhdDecodeBlock W.2.choose).1 k.1,
            ⟨nbhdDecodeBlock W.2.choose, nbhdDecodeBlock_mem hdist _, fun _ ↦ rfl⟩⟩ :
            {w : Fin (n + M) → ι // IsSubshiftWord T K_ε (n + M) w})
          change (w.2.choose).1 (i.1 + j.1) = (W.1 i).1 j
          rw [w.2.choose_spec.2 ⟨i.1 + j.1, by omega⟩]
          exact (nbhdDecodeBlock_add W.2.choose i.1 j.1 j.2).trans
            (congrArg (fun b : NbhdBlock T C M ↦ b.1 j) (W.2.choose_spec.2 i)))) }
  have hKε_ne : K_ε.Nonempty := ⟨x₀, subset_maxInvNbhd hC_inv hε hx₀C⟩
  have h1_cnt (n : ℕ) : 1 ≤ subshiftWordCount T K_ε n := by
    obtain ⟨x, hx⟩ := hKε_ne; rw [subshiftWordCount_def]
    have : Nonempty {w : Fin n → ι // IsSubshiftWord T K_ε n w} :=
      ⟨⟨fun j ↦ x.1 j.1, x, hx, fun _ ↦ rfl⟩⟩
    exact Nat.card_pos
  let f (n : ℕ) : ℝ := Real.log (subshiftWordCount T K_ε n)
  have hf_sub : Subadditive f := by
    intro p q; dsimp only [f]
    have hmul_cnt : subshiftWordCount T K_ε (p + q) ≤
        subshiftWordCount T K_ε p * subshiftWordCount T K_ε q := by
      rw [subshiftWordCount_def, subshiftWordCount_def, subshiftWordCount_def, ← Nat.card_prod]
      refine Nat.card_le_card_of_injective
        (fun w : {w : Fin (p + q) → ι // IsSubshiftWord T K_ε (p + q) w} ↦
          (⟨⟨fun i : Fin p ↦ w.1 ⟨i.1, by omega⟩,
              ⟨w.2.choose, w.2.choose_spec.1, fun i ↦ w.2.choose_spec.2 ⟨i.1, by omega⟩⟩⟩,
            ⟨fun j : Fin q ↦ w.1 ⟨p + j.1, by omega⟩,
              ⟨(Dynamics.oneSidedMarkovShift T)^[p] w.2.choose,
               (maxInvNbhd_mapsTo C ε).iterate p w.2.choose_spec.1,
               fun j ↦ by
                 rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, add_comm j.1 p]
                 exact w.2.choose_spec.2 ⟨p + j.1, by omega⟩⟩⟩⟩ :
            {w : Fin p → ι // IsSubshiftWord T K_ε p w} ×
            {w : Fin q → ι // IsSubshiftWord T K_ε q w}))
        (fun w₁ w₂ h ↦ by
          have h1 := congrArg (fun z ↦ z.1.1) h; have h2 := congrArg (fun z ↦ z.2.1) h
          refine Subtype.ext (funext fun k ↦ ?_)
          by_cases hk : k.1 < p
          · exact congrFun h1 ⟨k.1, hk⟩
          · have heq := congrFun h2 ⟨k.1 - p, by omega⟩
            have hidx : (⟨p + (k.1 - p), by omega⟩ : Fin (p + q)) = k := Fin.ext (by simp; omega)
            dsimp only at heq; rwa [hidx] at heq)
    calc Real.log (subshiftWordCount T K_ε (p + q))
        ≤ Real.log ((subshiftWordCount T K_ε p : ℝ) * (subshiftWordCount T K_ε q : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.mpr (h1_cnt (p + q))) (by exact_mod_cast hmul_cnt)
      _ = f p + f q := Real.log_mul
          (Nat.cast_ne_zero.mpr (by have := h1_cnt p; omega))
          (Nat.cast_ne_zero.mpr (by have := h1_cnt q; omega))
  have hf_lim : Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 (subshiftEntropy T K_ε)) := by
    have ht := hf_sub.tendsto_lim ⟨0, by
      rintro _ ⟨n, _, rfl⟩
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast h1_cnt n)) (Nat.cast_nonneg _)⟩
    have heq_lim : hf_sub.lim = subshiftEntropy T K_ε := by
      rw [Subadditive.lim, subshiftEntropy_def]
    rwa [heq_lim] at ht
  have hf_shift : Tendsto (fun n : ℕ ↦ f (n + M) / (n : ℝ))
      atTop (𝓝 (subshiftEntropy T K_ε)) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n + M : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hr : Tendsto (fun n : ℕ ↦ 1 + (M : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (M : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine hr.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hn0]
    have hprod := (hf_lim.comp (tendsto_add_atTop_nat M)).mul hratio
    rw [mul_one] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn0 : ((n + M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]; field_simp [hn0]
  have hZ_lim : Tendsto (fun n : ℕ ↦
      Real.log (Dynamics.sftPartitionSum T_ε 0 n) / (n : ℝ))
      atTop (𝓝 (subshiftEntropy T K_ε)) := by
    have _ : Nonempty (NbhdBlock T C M) :=
      ⟨(Classical.arbitrary (Dynamics.OneSidedMarkovSpace T_ε)).1 0⟩
    have hcard_pos : (0 : ℝ) < Fintype.card (NbhdBlock T C M) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hlow : Tendsto (fun n : ℕ ↦
        f (n + M) / (n : ℝ) - Real.log (Fintype.card (NbhdBlock T C M) : ℝ) / (n : ℝ))
        atTop (𝓝 (subshiftEntropy T K_ε)) := by
      simpa using hf_shift.sub
        ((tendsto_const_nhds (x := Real.log (Fintype.card (NbhdBlock T C M) : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hf_shift
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    · obtain ⟨h1Z, _, hZ_hi⟩ := sftPartitionSum_zero_bounds T_ε n
      have hlog := Real.log_le_log
        (by rw [← hcnt_eq n hn]; exact Nat.cast_pos.mpr (h1_cnt (n + M))) hZ_hi
      rw [Real.log_mul hcard_pos.ne' (zero_lt_one.trans_le h1Z).ne'] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
      rw [add_div] at hdiv; dsimp only [f]; rw [hcnt_eq n hn]; linarith
    · obtain ⟨h1Z, hZ_lo, _⟩ := sftPartitionSum_zero_bounds T_ε n
      have hlog := Real.log_le_log (zero_lt_one.trans_le h1Z) hZ_lo
      dsimp only [f]; rw [hcnt_eq n hn]; exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
  exact (Dynamics.sftTopologicalPressure_eq_of_tendsto hZ_lim).symm

/-- Existence of a Borel conformal probability eigenmeasure $\nu_\varepsilon$ on
$\Sigma_{C, \varepsilon} = \mathrm{maxInvNbhd}\ T\ C\ \varepsilon$ with growth rate
$h_\varepsilon = \mathrm{subshiftEntropy}\ T\ (\mathrm{maxInvNbhd}\ T\ C\ \varepsilon)$
satisfying Equation `eq1-entropipi` (Section 3.1, lines 821, 910–917, 947). -/
theorem exists_conformal_eigenmeasure_maxInvNbhd {ι : Type*} [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (T : ι → ι → Prop) {C : Set (Dynamics.OneSidedMarkovSpace T)}
    (_hC_closed : IsClosed C) (hC_ne : C.Nonempty)
    (hC_inv : MapsTo (Dynamics.oneSidedMarkovShift T) C C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν_ε : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T),
      (ν_ε : Measure (Dynamics.OneSidedMarkovSpace T)) (maxInvNbhd T C ε) = 1 ∧
      subshiftEntropy T C ≤ subshiftEntropy T (maxInvNbhd T C ε) ∧
      ∀ φ : Dynamics.OneSidedMarkovSpace T → ℝ, Continuous φ →
        Real.exp (subshiftEntropy T (maxInvNbhd T C ε)) *
          ∫ x, φ x ∂(ν_ε : Measure (Dynamics.OneSidedMarkovSpace T)) =
        ∫ x, nbhdTransferOp T (maxInvNbhd T C ε) φ x
          ∂(ν_ε : Measure (Dynamics.OneSidedMarkovSpace T)) := by
  classical
  obtain ⟨M, hdist⟩ := exists_sftDist_lt_iff_agreesUpTo T hε
  let _ : TopologicalSpace (NbhdBlock T C M) := ⊥
  have _ : DiscreteTopology (NbhdBlock T C M) := ⟨rfl⟩
  let _ : MeasurableSpace (NbhdBlock T C M) := ⊤
  have _ : MeasurableSingletonClass (NbhdBlock T C M) := ⟨fun _ ↦ trivial⟩
  let K_ε := maxInvNbhd T C ε; let T_ε := nbhdBlockRel T C M
  have hdecode_cont : Continuous (nbhdDecodeBlock (T := T) (C := C) (M := M)) :=
    continuous_nbhdDecodeBlock T C M
  have : Nonempty (Dynamics.OneSidedMarkovSpace T_ε) :=
    ⟨nbhdEncodeBlock hdist hC_ne.some (subset_maxInvNbhd hC_inv hε hC_ne.some_mem)⟩
  have hrange_decode : Set.range (nbhdDecodeBlock (T := T) (C := C) (M := M)) = K_ε := by
    ext x
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ nbhdDecodeBlock_mem hdist z,
      fun hx ↦ ⟨nbhdEncodeBlock hdist x hx, by ext k; rfl⟩⟩
  obtain ⟨μ, hμ_eig⟩ := exists_zeroPotential_eigenmeasure T_ε
  let ν_ε : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T) :=
    ⟨(μ : Measure (Dynamics.OneSidedMarkovSpace T_ε)).map nbhdDecodeBlock, ⟨by
      rw [Measure.map_apply hdecode_cont.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩⟩
  refine ⟨ν_ε, ?_, ?_, ?_⟩
  · change (μ : Measure (Dynamics.OneSidedMarkovSpace T_ε)).map nbhdDecodeBlock K_ε = 1
    dsimp only [K_ε] at hrange_decode ⊢
    rw [Measure.map_apply hdecode_cont.measurable (isClosed_maxInvNbhd C hε).measurableSet,
      ← hrange_decode, Set.preimage_range, measure_univ]
  · exact subshiftEntropy_le_subshiftEntropy_of_subset (subset_maxInvNbhd hC_inv hε) hC_ne
  · intro φ hφ
    rw [subshiftEntropy_maxInvNbhd_eq_pressure hC_ne hC_inv hε hdist]
    have hL_meas : Measurable (nbhdTransferOp T K_ε φ) := by
      have heq : nbhdTransferOp T K_ε φ = fun x ↦
          ∑ a : ι,
            ({x : Dynamics.OneSidedMarkovSpace T |
              T a (x.1 0) ∧ branchWordCons T 1 (fun _ ↦ a) x ∈ K_ε}).indicator
              (φ ∘ branchWordCons T 1 (fun _ ↦ a)) x := by
        ext x; rw [nbhdTransferOp_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : T a (x.1 0)
        · have hbr : branchWordCons T 1 (fun _ ↦ a) x = Dynamics.oneSidedMarkovCons a x ha :=
            branchWordCons_one T a x ha
          by_cases hK : Dynamics.oneSidedMarkovCons a x ha ∈ K_ε
          · have hmem : x ∈ {x : Dynamics.OneSidedMarkovSpace T |
                T a (x.1 0) ∧ branchWordCons T 1 (fun _ ↦ a) x ∈ K_ε} := ⟨ha, hbr ▸ hK⟩
            rw [dite_eq_left ha, ite_eq_left hK, Set.indicator_of_mem hmem,
              Function.comp_apply, hbr]
          · have hnmem : x ∉ {x : Dynamics.OneSidedMarkovSpace T |
                T a (x.1 0) ∧ branchWordCons T 1 (fun _ ↦ a) x ∈ K_ε} := fun h ↦ hK (hbr ▸ h.2)
            rw [dite_eq_left ha, ite_eq_right hK, Set.indicator_of_notMem hnmem]
        · have hnmem : x ∉ {x : Dynamics.OneSidedMarkovSpace T |
              T a (x.1 0) ∧ branchWordCons T 1 (fun _ ↦ a) x ∈ K_ε} := fun h ↦ ha h.1
          rw [dite_eq_right ha, Set.indicator_of_notMem hnmem]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
      have hset_meas : MeasurableSet {x : Dynamics.OneSidedMarkovSpace T |
          T a (x.1 0) ∧ branchWordCons T 1 (fun _ ↦ a) x ∈ K_ε} :=
        (isClopen_sftCoordPred T (T a)).1.measurableSet.inter
          ((isClosed_maxInvNbhd C hε).preimage
            (continuous_branchWordCons T 1 (fun _ ↦ a))).measurableSet
      exact (hφ.comp (continuous_branchWordCons T 1 (fun _ ↦ a))).measurable.indicator hset_meas
    change Real.exp (Dynamics.sftTopologicalPressure T_ε 0) *
        ∫ x, φ x ∂((μ : Measure (Dynamics.OneSidedMarkovSpace T_ε)).map nbhdDecodeBlock) =
      ∫ x, nbhdTransferOp T K_ε φ x
        ∂((μ : Measure (Dynamics.OneSidedMarkovSpace T_ε)).map nbhdDecodeBlock)
    rw [integral_map hdecode_cont.measurable.aemeasurable hφ.aestronglyMeasurable,
      integral_map hdecode_cont.measurable.aemeasurable hL_meas.aestronglyMeasurable]
    have hcomp_eq : (fun z ↦ nbhdTransferOp T K_ε φ (nbhdDecodeBlock z)) =
        Dynamics.sftTransferOp T_ε 0 (φ ∘ nbhdDecodeBlock) :=
      funext fun z ↦ nbhdTransferOp_intertwine_decodeBlock hdist z φ
    rw [hcomp_eq]; exact hμ_eig (φ ∘ nbhdDecodeBlock) (hφ.comp hdecode_cont)

end ConformalEigenmeasure

end Papers.arxiv_2501_10932
