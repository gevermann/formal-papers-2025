module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Thinning to
   Improve Two‐Sample Discrepancy", arXiv:2506.20932v2, https://arxiv.org/abs/2506.20932v2, DOI:
   https://doi.org/10.1002/rsa.70049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20932.CubeThinning
public import Papers.arxiv_2506_20932.DyadicSlices

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.HasLaw

/-!
# Online Dyadic Stream Thinning and Sign Discrepancy (Proposition 2)

Formalizes Section 1 (Remark *Dyadic boxes* and Proposition 2 `\label{stream}`) and Section 3
(Steps 1–4 assembly) of Smirnov and Vershynin, *Thinning to improve two-sample discrepancy*
(`arXiv:2506.20932`), under standard Lean axioms: `dyadicBoxEquivFin`, `dyadicBoxIndicatorFin`,
`dyadicStreamKeep`, `isRetainedOnlineStreamRule_dyadicStreamKeep`,
`thinnedSignDiscrepancyAt_dyadicBox_le`, `thinnedSignDiscrepancyAt_latticeBox_le`,
`thinnedMaxSignDiscrepancy_dyadicStreamKeep_le`, `integral_discards_dyadicStreamKeep_le`,
`streamDiscrepancyConst`, `prob_thinnedMaxSignDiscrepancy_dyadicStreamKeep_gt_le`,
`integral_thinnedMaxSignDiscrepancy_dyadicStreamKeep_le`,
`exists_online_stream_sign_discrepancy_of_uniformMarginals`,
`exists_online_stream_sign_discrepancy`, and `exists_nontrivial_streamDiscrepancy_witness`.

## Source correspondence
* `main.tex` (`arXiv:2506.20932`), Section 1 (`\label{stream}`,
  Remark *Dyadic boxes*) and Section 3 (`\label{eq: discrepancy dyadic}`,
  `\label{eq: discrepancy lattice}`, `\label{eq: slices}`).
-/

public section

namespace Papers.arxiv_2506_20932

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Step 1: Transported dyadic indicator vector and online dyadic stream keep rule -/

/-- Exact cardinality `(2 ^ L - 1) ^ d` of `DyadicBoxIdx d L` for all `d L : ℕ`. -/
theorem card_dyadicBoxIdx_eq (d L : ℕ) : Fintype.card (DyadicBoxIdx d L) = (2 ^ L - 1) ^ d := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have : IsEmpty (DyadicIntervalIdx 0) := ⟨fun I ↦ Fin.elim0 I.1⟩
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_eq_zero]; simp
  · exact card_dyadicBoxIdx hL

/-- Canonical equivalence identifying `DyadicBoxIdx d L` with `Fin ((2 ^ L - 1) ^ d)`. -/
noncomputable def dyadicBoxEquivFin (d L : ℕ) : DyadicBoxIdx d L ≃ Fin ((2 ^ L - 1) ^ d) :=
  Fintype.equivFinOfCardEq (card_dyadicBoxIdx_eq d L)
theorem dyadicBoxEquivFin_def (d L : ℕ) :
    dyadicBoxEquivFin d L = Fintype.equivFinOfCardEq (card_dyadicBoxIdx_eq d L) := by rfl

/-- Boundary-guarded dyadic box indicator vector indexed by `Fin ((2 ^ L - 1) ^ d)`. -/
noncomputable def dyadicBoxIndicatorFin (d L : ℕ) (x : Fin d → ℝ) : Fin ((2 ^ L - 1) ^ d) → ℝ :=
  fun r ↦ dyadicBoxIndicatorVec d L x ((dyadicBoxEquivFin d L).symm r)
theorem dyadicBoxIndicatorFin_def (d L : ℕ) : dyadicBoxIndicatorFin d L =
    fun x r ↦ dyadicBoxIndicatorVec d L x ((dyadicBoxEquivFin d L).symm r) := by rfl
@[simp, grind =] theorem dyadicBoxIndicatorFin_apply (d L : ℕ) (x : Fin d → ℝ)
    (r : Fin ((2 ^ L - 1) ^ d)) : dyadicBoxIndicatorFin d L x r =
      dyadicBoxIndicatorVec d L x ((dyadicBoxEquivFin d L).symm r) := by rfl
theorem dyadicBoxIndicatorFin_dyadicBoxEquivFin (d L : ℕ) (x : Fin d → ℝ)
    (B : DyadicBoxIdx d L) :
    dyadicBoxIndicatorFin d L x (dyadicBoxEquivFin d L B) = dyadicBoxIndicatorVec d L x B := by
  rw [dyadicBoxIndicatorFin_apply, Equiv.symm_apply_apply]

/-- `dyadicBoxIndicatorFin d L` is Borel measurable. -/
@[fun_prop] theorem measurable_dyadicBoxIndicatorFin (d L : ℕ) :
    Measurable (dyadicBoxIndicatorFin d L) :=
  Measurable.of_eval fun r ↦ (measurable_pi_apply ((dyadicBoxEquivFin d L).symm r)).comp
    (measurable_dyadicBoxIndicatorVec d L)

/-- Outside `InUnitCubeOffDyadicGrid d L`, `dyadicBoxIndicatorFin d L x` is `0`. -/
@[simp, grind =] theorem dyadicBoxIndicatorFin_of_not_inUnitCubeOffDyadicGrid {d L : ℕ}
    {x : Fin d → ℝ} (hx : ¬ InUnitCubeOffDyadicGrid d L x) : dyadicBoxIndicatorFin d L x = 0 := by
  ext r; rw [Pi.zero_apply, dyadicBoxIndicatorFin_apply,
    dyadicBoxIndicatorVec_of_not_inUnitCubeOffDyadicGrid hx]

/-- Transporting along `dyadicBoxEquivFin` preserves the `ℓ¹` norm. -/
theorem norm_toLp_dyadicBoxIndicatorFin_eq (d L : ℕ) (x : Fin d → ℝ) :
    ‖WithLp.toLp 1 (dyadicBoxIndicatorFin d L x)‖ =
      ‖WithLp.toLp 1 (dyadicBoxIndicatorVec d L x)‖ := by
  simp only [PiLp.norm_eq_of_L1, dyadicBoxIndicatorFin_apply]
  exact Equiv.sum_comp (dyadicBoxEquivFin d L).symm (fun B ↦ ‖dyadicBoxIndicatorVec d L x B‖)

/-- Deterministic `ℓ¹` norm bound `‖dyadicBoxIndicatorFin d L x‖₁ ≤ L ^ d`. -/
theorem norm_toLp_dyadicBoxIndicatorFin_le (d L : ℕ) (x : Fin d → ℝ) :
    ‖WithLp.toLp 1 (dyadicBoxIndicatorFin d L x)‖ ≤ (L : ℝ) ^ d :=
  (norm_toLp_dyadicBoxIndicatorFin_eq d L x).trans_le (norm_toLp_dyadicBoxIndicatorVec_le d L x)

/-- Online dyadic stream keep rule on `(x_i, ε_i) : (Fin d → ℝ) × ℝ`: keeps step `i` iff
`InUnitCubeOffDyadicGrid d L x_i` holds and `cubeThinningKeep ((2 ^ L - 1) ^ d) (T * L ^ d)`
accepts `(dyadicBoxIndicatorFin d L x_i, ε_i)`. -/
noncomputable def dyadicStreamKeep (d L : ℕ) (T : ℝ) {m : ℕ} (i : Fin m)
    (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ) (pref : Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) : Bool :=
  (({y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y}.indicator (fun _ ↦ (1 : ℕ))
      (pref (Fin.last (i : ℕ))).1 == 1) &&
    cubeThinningKeep ((2 ^ L - 1) ^ d) (T * (L : ℝ) ^ d) i ξ
      (fun j ↦ (dyadicBoxIndicatorFin d L (pref j).1, (pref j).2)))
theorem dyadicStreamKeep_def (d L : ℕ) (T : ℝ) {m : ℕ} : dyadicStreamKeep (m := m) d L T =
    fun i ξ pref ↦ ({y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y}.indicator (fun _ ↦ (1 : ℕ))
        (pref (Fin.last (i : ℕ))).1 == 1) &&
      cubeThinningKeep ((2 ^ L - 1) ^ d) (T * (L : ℝ) ^ d) i ξ
        (fun j ↦ (dyadicBoxIndicatorFin d L (pref j).1, (pref j).2)) := by rfl
@[simp, grind =] theorem dyadicStreamKeep_apply (d L : ℕ) (T : ℝ) {m : ℕ} (i : Fin m)
    (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ) (pref : Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) :
    dyadicStreamKeep d L T i ξ pref =
      (({y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y}.indicator (fun _ ↦ (1 : ℕ))
          (pref (Fin.last (i : ℕ))).1 == 1) &&
        cubeThinningKeep ((2 ^ L - 1) ^ d) (T * (L : ℝ) ^ d) i ξ
          (fun j ↦ (dyadicBoxIndicatorFin d L (pref j).1, (pref j).2))) := by rfl

private lemma gridIndicator_beq_one_iff {d L : ℕ} (x : Fin d → ℝ) :
    ({y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y}.indicator (fun _ ↦ (1 : ℕ)) x == 1) = true ↔
      InUnitCubeOffDyadicGrid d L x := by by_cases hx : InUnitCubeOffDyadicGrid d L x <;> simp [hx]

/-- Characterization of `dyadicStreamKeep d L T i ξ pref = true`. -/
theorem dyadicStreamKeep_eq_true_iff (d L : ℕ) (T : ℝ) {m : ℕ} (i : Fin m)
    (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ) (pref : Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) :
    dyadicStreamKeep d L T i ξ pref = true ↔
      InUnitCubeOffDyadicGrid d L (pref (Fin.last (i : ℕ))).1 ∧
        cubeThinningKeep ((2 ^ L - 1) ^ d) (T * (L : ℝ) ^ d) i ξ
          (fun j ↦ (dyadicBoxIndicatorFin d L (pref j).1, (pref j).2)) = true := by
  rw [dyadicStreamKeep_apply, Bool.and_eq_true, gridIndicator_beq_one_iff]

private lemma streamPrefix_dyadic_castSucc {d L m : ℕ} (s : Fin m → (Fin d → ℝ) × ℝ) (i : Fin m) :
    (fun j : Fin (i : ℕ) ↦
      streamPrefix (fun r ↦ (dyadicBoxIndicatorFin d L (s r).1, (s r).2)) i j.castSucc) =
    fun j : Fin (i : ℕ) ↦ (dyadicBoxIndicatorFin d L (s ⟨j.1, j.2.trans i.isLt⟩).1,
      (s ⟨j.1, j.2.trans i.isLt⟩).2) := by ext j <;> simp [streamPrefix_apply]

private lemma streamPrefix_dyadic_last {d L m : ℕ} (s : Fin m → (Fin d → ℝ) × ℝ) (i : Fin m) :
    streamPrefix (fun r ↦ (dyadicBoxIndicatorFin d L (s r).1, (s r).2)) i (Fin.last (i : ℕ)) =
      (dyadicBoxIndicatorFin d L (s i).1, (s i).2) := by simp [streamPrefix_apply]

private lemma evalOnlineKeep_dyadicStreamKeep_eq_and {d L m : ℕ} (T : ℝ)
    (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ) (s : Fin m → (Fin d → ℝ) × ℝ) (i : Fin m) :
    evalOnlineKeep (dyadicStreamKeep d L T) ξ s i =
      (({y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y}.indicator (fun _ ↦ (1 : ℕ)) (s i).1 == 1) &&
        evalOnlineKeep (cubeThinningKeep ((2 ^ L - 1) ^ d) (T * (L : ℝ) ^ d)) ξ
          (fun j ↦ (dyadicBoxIndicatorFin d L (s j).1, (s j).2)) i) := by
  rw [evalOnlineKeep_apply, dyadicStreamKeep_apply, evalOnlineKeep_apply]
  have hlast : streamPrefix s i (Fin.last (i : ℕ)) = s i := by simp [streamPrefix_apply]
  have hpref : (fun j : Fin ((i : ℕ) + 1) ↦
        (dyadicBoxIndicatorFin d L (streamPrefix s i j).1, (streamPrefix s i j).2)) =
      streamPrefix (fun j ↦ (dyadicBoxIndicatorFin d L (s j).1, (s j).2)) i := by
    ext j <;> simp [streamPrefix_apply]
  rw [hlast, hpref]

/-- Every point retained by `dyadicStreamKeep d L T` lies in `InUnitCubeOffDyadicGrid d L`. -/
theorem inUnitCubeOffDyadicGrid_of_evalOnlineKeep_dyadicStreamKeep {d L m : ℕ} {T : ℝ}
    {ξ : Fin ((2 ^ L - 1) ^ d) → ℝ} {x : Fin m → Fin d → ℝ} {ε : Fin m → ℝ} {i : Fin m}
    (h : evalOnlineKeep (dyadicStreamKeep d L T) ξ (fun j ↦ (x j, ε j)) i = true) :
    InUnitCubeOffDyadicGrid d L (x i) := by
  rw [evalOnlineKeep_apply, dyadicStreamKeep_eq_true_iff] at h; simpa [streamPrefix_apply] using h.1

/-- On `InUnitCubeOffDyadicGrid d L`, `dyadicStreamKeep` agrees with `cubeThinningKeep`. -/
theorem evalOnlineKeep_dyadicStreamKeep_of_inUnitCubeOffDyadicGrid {d L m : ℕ} (T : ℝ)
    (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ) {x : Fin m → Fin d → ℝ} (ε : Fin m → ℝ) {i : Fin m}
    (hx : InUnitCubeOffDyadicGrid d L (x i)) :
    evalOnlineKeep (dyadicStreamKeep d L T) ξ (fun j ↦ (x j, ε j)) i =
      evalOnlineKeep (cubeThinningKeep ((2 ^ L - 1) ^ d) (T * (L : ℝ) ^ d)) ξ
        (fun j ↦ (dyadicBoxIndicatorFin d L (x j), ε j)) i := by
  rw [evalOnlineKeep_dyadicStreamKeep_eq_and, (gridIndicator_beq_one_iff (x i)).mpr hx,
    Bool.true_and]

/-- Outside `InUnitCubeOffDyadicGrid d L`, `dyadicStreamKeep` discards the point. -/
theorem evalOnlineKeep_dyadicStreamKeep_of_not_inUnitCubeOffDyadicGrid {d L m : ℕ} (T : ℝ)
    (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ) {x : Fin m → Fin d → ℝ} (ε : Fin m → ℝ) {i : Fin m}
    (hx : ¬ InUnitCubeOffDyadicGrid d L (x i)) :
    evalOnlineKeep (dyadicStreamKeep d L T) ξ (fun j ↦ (x j, ε j)) i = false := by
  have hf : ({y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y}.indicator (fun _ ↦ (1 : ℕ))
      (x i) == 1) = false :=
    Bool.eq_false_iff.mpr fun h ↦ hx ((gridIndicator_beq_one_iff (x i)).mp h)
  rw [evalOnlineKeep_dyadicStreamKeep_eq_and, hf, Bool.false_and]

private lemma cubeStep_dyadic_eq_self_of_false {d L m : ℕ} (T : ℝ)
    (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ) (s : Fin m → (Fin d → ℝ) × ℝ) (j₀ : Fin m)
    {w : Fin ((2 ^ L - 1) ^ d) → ℝ}
    (hw : cubeWalkPrefixState (T * (L : ℝ) ^ d) ξ (fun j : Fin (j₀ : ℕ) ↦
      (dyadicBoxIndicatorFin d L (s ⟨j.1, j.2.trans j₀.isLt⟩).1,
        (s ⟨j.1, j.2.trans j₀.isLt⟩).2)) = w)
    (hfalse : evalOnlineKeep (dyadicStreamKeep d L T) ξ s j₀ = false) :
    cubeStep (T * (L : ℝ) ^ d) w (dyadicBoxIndicatorFin d L (s j₀).1, (s j₀).2) = w := by
  by_cases hg : InUnitCubeOffDyadicGrid d L (s j₀).1
  · rw [evalOnlineKeep_dyadicStreamKeep_eq_and, (gridIndicator_beq_one_iff _).mpr hg, Bool.true_and,
      evalOnlineKeep_apply, cubeThinningKeep_apply, streamPrefix_dyadic_castSucc,
      streamPrefix_dyadic_last, hw, decide_eq_false_iff_not] at hfalse
    rw [cubeStep_apply, ite_eq_right_iff.mpr fun h ↦ (hfalse h).elim]
  · rw [dyadicBoxIndicatorFin_of_not_inUnitCubeOffDyadicGrid hg, cubeStep_apply, smul_zero,
      add_zero]; split_ifs <;> rfl

private lemma cubeWalkPrefixState_dyadic_congr_of_retained {d L m : ℕ} (T : ℝ)
    (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ) {s₁ s₂ : Fin m → (Fin d → ℝ) × ℝ} {k : ℕ} (hk : k ≤ m)
    (hprev : ∀ j : Fin m, (j : ℕ) < k →
      evalOnlineKeep (dyadicStreamKeep d L T) ξ s₁ j =
        evalOnlineKeep (dyadicStreamKeep d L T) ξ s₂ j ∧
      (evalOnlineKeep (dyadicStreamKeep d L T) ξ s₁ j = true → s₁ j = s₂ j)) :
    cubeWalkPrefixState (T * (L : ℝ) ^ d) ξ
        (fun j : Fin k ↦ (dyadicBoxIndicatorFin d L (s₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).1,
          (s₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).2)) =
      cubeWalkPrefixState (T * (L : ℝ) ^ d) ξ
        (fun j : Fin k ↦ (dyadicBoxIndicatorFin d L (s₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).1,
          (s₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j₀ : Fin m := ⟨k, hk⟩; obtain ⟨hdec, hret⟩ := hprev j₀ (Nat.lt_succ_self k)
    have heq_w := ih (Nat.le_of_succ_le hk) fun j hj ↦ hprev j (Nat.lt_succ_of_lt hj)
    simp only [cubeWalkPrefixState_succ, Fin.val_castSucc, Fin.val_last]
    change cubeStep (T * (L : ℝ) ^ d) (cubeWalkPrefixState _ ξ _)
        (dyadicBoxIndicatorFin d L (s₁ j₀).1, (s₁ j₀).2) =
      cubeStep (T * (L : ℝ) ^ d) (cubeWalkPrefixState _ ξ _)
        (dyadicBoxIndicatorFin d L (s₂ j₀).1, (s₂ j₀).2)
    rw [heq_w]
    cases hk₁ : evalOnlineKeep (dyadicStreamKeep d L T) ξ s₁ j₀
    · rw [cubeStep_dyadic_eq_self_of_false T ξ s₁ j₀ heq_w hk₁,
        cubeStep_dyadic_eq_self_of_false T ξ s₂ j₀ rfl (hk₁ ▸ hdec.symm)]
    · rw [hret hk₁]

/-- `dyadicStreamKeep d L T` is a causal retained-online stream thinning rule. -/
theorem isRetainedOnlineStreamRule_dyadicStreamKeep (d L : ℕ) (T : ℝ) {m : ℕ} :
    IsRetainedOnlineStreamRule (dyadicStreamKeep (m := m) d L T) := by
  let N := (2 ^ L - 1) ^ d; let T' := T * (L : ℝ) ^ d
  rw [isRetainedOnlineStreamRule_iff]; refine ⟨fun i ↦ ?_, fun ξ s₁ s₂ i hsi hprev ↦ ?_⟩
  · have hgrid : Measurable (fun p : (Fin N → ℝ) × (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) ↦
        ({y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y}.indicator (fun _ ↦ (1 : ℕ))
          (p.2 (Fin.last (i : ℕ))).1 == 1)) :=
      (Measurable.of_discrete (f := fun n : ℕ ↦ n == 1)).comp
        ((measurable_const.indicator (measurableSet_inUnitCubeOffDyadicGrid d L)).comp
          (measurable_fst.comp ((measurable_pi_apply (Fin.last (i : ℕ))).comp measurable_snd)))
    have hcube : Measurable (fun p : (Fin N → ℝ) × (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) ↦
        cubeThinningKeep N T' i p.1 (fun j ↦ (dyadicBoxIndicatorFin d L (p.2 j).1, (p.2 j).2))) :=
      ((isRetainedOnlineStreamRule_iff.mp
        (isRetainedOnlineStreamRule_cubeThinningKeep (m := m) N T')).1 i).comp
        (measurable_fst.prodMk (Measurable.of_eval fun j ↦
          ((measurable_dyadicBoxIndicatorFin d L).comp
            (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))).prodMk
            (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))))
    exact (Measurable.of_discrete (f := fun q : Bool × Bool ↦ q.1 && q.2)).comp
      (hgrid.prodMk hcube)
  · rw [evalOnlineKeep_dyadicStreamKeep_eq_and, evalOnlineKeep_dyadicStreamKeep_eq_and, hsi]
    congr 1; rw [evalOnlineKeep_apply, evalOnlineKeep_apply, cubeThinningKeep_apply,
      cubeThinningKeep_apply, streamPrefix_dyadic_castSucc, streamPrefix_dyadic_castSucc,
      streamPrefix_dyadic_last, streamPrefix_dyadic_last, hsi,
      cubeWalkPrefixState_dyadic_congr_of_retained T ξ i.isLt.le hprev]

/-! ### Deterministic dyadic-box, lattice-box, and half-infinite box discrepancy bounds -/

/-- **Deterministic dyadic-box sign discrepancy bound (Remark *Dyadic boxes* & Step 1).**
For `0 ≤ T`, every seed `ξ`, sample `x`, signs `ε`, prefix `k`, and dyadic box `B` satisfy
`thinnedSignDiscrepancyAt ... (dyadicBox B) ≤ T * L ^ d` deterministically. -/
theorem thinnedSignDiscrepancyAt_dyadicBox_le {d L m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ) (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ)
    (k : ℕ) (B : DyadicBoxIdx d L) :
    thinnedSignDiscrepancyAt (evalOnlineKeep (dyadicStreamKeep d L T) ξ (fun j ↦ (x j, ε j)))
      x ε k (dyadicBox B) ≤ T * (L : ℝ) ^ d := by
  let N := (2 ^ L - 1) ^ d; let T' := T * (L : ℝ) ^ d
  let V : Fin m → Fin N → ℝ := fun j ↦ dyadicBoxIndicatorFin d L (x j)
  let r : Fin N := dyadicBoxEquivFin d L B
  let runSum : Fin N → ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
    if evalOnlineKeep (cubeThinningKeep N T') ξ (fun j ↦ (V j, ε j)) i then ε i • V i else 0
  have hnorm : |runSum r| ≤ T' := by
    simpa [PiLp.toLp_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (WithLp.toLp ⊤ runSum) r
      ).trans (norm_toLp_runningSum_cubeThinningKeep_le (by positivity) ξ V ε k)
  have hterm (i : Fin m) :
      (if evalOnlineKeep (dyadicStreamKeep d L T) ξ (fun j ↦ (x j, ε j)) i then ε i else 0) *
        (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i) =
      (if evalOnlineKeep (cubeThinningKeep N T') ξ (fun j ↦ (V j, ε j)) i
        then ε i • V i else 0) r := by
    by_cases hx : InUnitCubeOffDyadicGrid d L (x i)
    · rw [evalOnlineKeep_dyadicStreamKeep_of_inUnitCubeOffDyadicGrid T ξ ε hx]
      have hVr : V i r = (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i) := by
        dsimp only [V, r]; rw [dyadicBoxIndicatorFin_dyadicBoxEquivFin,
          dyadicBoxIndicatorVec_of_inUnitCubeOffDyadicGrid hx]
      cases evalOnlineKeep (cubeThinningKeep N T') ξ (fun j ↦ (V j, ε j)) i <;> simp [hVr]
    · rw [evalOnlineKeep_dyadicStreamKeep_of_not_inUnitCubeOffDyadicGrid T ξ ε hx]
      have hVr : V i r = 0 := by
        dsimp only [V, r]; rw [dyadicBoxIndicatorFin_of_not_inUnitCubeOffDyadicGrid hx]; rfl
      cases evalOnlineKeep (cubeThinningKeep N T') ξ (fun j ↦ (V j, ε j)) i <;> simp [hVr]
  rw [thinnedSignDiscrepancyAt_def, signDiscrepancyAt_def]
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
      (if evalOnlineKeep (dyadicStreamKeep d L T) ξ (fun j ↦ (x j, ε j)) i then ε i else 0) *
        (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i)) = runSum r := by
    dsimp only [runSum]; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ hterm i
  exact hsum ▸ hnorm

private lemma thinnedSignDiscrepancyAt_eq_abs_sum_weights {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) (k : ℕ) (S : Set (Fin d → ℝ)) :
    thinnedSignDiscrepancyAt keep x ε k S =
      |∑ i : Fin m, (if (i : ℕ) < k ∧ keep i = true then ε i else 0) *
        S.indicator (fun _ ↦ (1 : ℝ)) (x i)| := by
  rw [thinnedSignDiscrepancyAt_def, signDiscrepancyAt_def, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : (i : ℕ) < k <;> cases keep i <;> simp [hik]

/-- **Deterministic lattice-box sign discrepancy bound (`\label{eq: discrepancy lattice}`).** -/
theorem thinnedSignDiscrepancyAt_latticeBox_le {d L m : ℕ} (hL : 1 ≤ L) {T : ℝ} (hT : 0 ≤ T)
    (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ) (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ)
    (k : ℕ) (B' : LatticeBoxIdx d L) :
    thinnedSignDiscrepancyAt (evalOnlineKeep (dyadicStreamKeep d L T) ξ (fun j ↦ (x j, ε j)))
      x ε k (latticeBox B') ≤ T * (L : ℝ) ^ (2 * d) := by
  let keep := evalOnlineKeep (dyadicStreamKeep d L T) ξ (fun j ↦ (x j, ε j))
  let w : Fin m → ℝ := fun i ↦ if (i : ℕ) < k ∧ keep i = true then ε i else 0
  have hcube (i : Fin m) (hwi : w i ≠ 0) : InUnitCubeOffDyadicGrid d L (x i) := by
    cases h : keep i
    · exact (hwi (by simp [w, h])).elim
    · exact inUnitCubeOffDyadicGrid_of_evalOnlineKeep_dyadicStreamKeep h
  have hdyad (B : DyadicBoxIdx d L) :
      |∑ i : Fin m, w i * (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i)| ≤ T * (L : ℝ) ^ d := by
    rw [← thinnedSignDiscrepancyAt_eq_abs_sum_weights keep x ε k (dyadicBox B)]
    exact thinnedSignDiscrepancyAt_dyadicBox_le hT ξ x ε k B
  rw [thinnedSignDiscrepancyAt_eq_abs_sum_weights keep x ε k (latticeBox B')]
  refine (abs_sum_mul_indicator_latticeBox_le hL (by positivity) hcube hdyad B').trans_eq ?_
  rw [two_mul, pow_add]; ring

/-- **Deterministic half-infinite box discrepancy bound (Step 4).** -/
theorem thinnedMaxSignDiscrepancy_dyadicStreamKeep_le {d L m : ℕ} (hL : 1 ≤ L)
    {T : ℝ} (hT : 0 ≤ T) (ξ : Fin ((2 ^ L - 1) ^ d) → ℝ)
    (x : Fin m → Fin d → ℝ) {ε : Fin m → ℝ} (hε : ∀ i, |ε i| ≤ 1) :
    thinnedMaxSignDiscrepancy
      (evalOnlineKeep (dyadicStreamKeep d L T) ξ (fun j ↦ (x j, ε j))) x ε ≤
      T * (L : ℝ) ^ (2 * d) + (d : ℝ) * maxSlicePointCount (L := L) x := by
  let keep := evalOnlineKeep (dyadicStreamKeep d L T) ξ (fun j ↦ (x j, ε j))
  have hM : 0 ≤ T * (L : ℝ) ^ (2 * d) + (d : ℝ) * maxSlicePointCount (L := L) x :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg d) (maxSlicePointCount_nonneg x))
  rw [thinnedMaxSignDiscrepancy_def, maxSignDiscrepancy_le_iff _ _ hM]; intro k _ b
  let w : Fin m → ℝ := fun i ↦ if (i : ℕ) < k ∧ keep i = true then ε i else 0
  have hcube (i : Fin m) (hwi : w i ≠ 0) : ∀ r, 0 ≤ x i r ∧ x i r ≤ 1 := by
    cases h : keep i
    · exact (hwi (by simp [w, h])).elim
    · exact ((inUnitCubeOffDyadicGrid_iff d L (x i)).mp
        (inUnitCubeOffDyadicGrid_of_evalOnlineKeep_dyadicStreamKeep h)).1
  rw [← thinnedSignDiscrepancyAt_def, thinnedSignDiscrepancyAt_eq_abs_sum_weights keep x ε k]
  change |∑ i : Fin m, w i * (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (x i)| ≤ _
  by_cases hneg : ∃ r : Fin d, b r < 0
  · obtain ⟨r₀, hr₀⟩ := hneg
    rw [Finset.sum_eq_zero fun i _ ↦ by
      by_cases hwi : w i = 0; · simp [hwi]
      rw [Set.indicator_of_notMem fun hb ↦ (hb r₀).not_gt (hr₀.trans_le (hcube i hwi r₀).1),
        mul_zero], abs_zero]
    exact hM
  · have hnn (r : Fin d) : 0 ≤ b r := not_lt.mp fun hr ↦ hneg ⟨r, hr⟩
    let b' : Fin d → ℝ := fun r ↦ min (b r) 1
    have hb' : ∀ r, b' r ∈ Set.Icc (0 : ℝ) 1 :=
      fun r ↦ ⟨le_min (hnn r) zero_le_one, min_le_right _ _⟩
    have hw_abs : ∀ i, |w i| ≤ 1 := fun i ↦ by dsimp only [w]; split_ifs; exacts [hε i, by simp]
    have hcongr : (∑ i : Fin m, w i * (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) (x i)) =
        ∑ i : Fin m, w i * (Set.Icc 0 b').indicator (fun _ ↦ (1 : ℝ)) (x i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hwi : w i = 0; · simp [hwi]
        have hxi := hcube i hwi
        have hiff : x i ∈ Set.Iic b ↔ x i ∈ Set.Icc 0 b' := by
          simp only [Set.mem_Iic, Set.mem_Icc, Pi.le_def, Pi.zero_apply, b', le_min_iff]
          exact ⟨fun h ↦ ⟨fun r ↦ (hxi r).1, fun r ↦ ⟨h r, (hxi r).2⟩⟩, fun h r ↦ (h.2 r).1⟩
        by_cases hm : x i ∈ Set.Iic b
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mp hm)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.mpr hm)]
    rw [hcongr]; obtain ⟨B', _, _, happrox⟩ := exists_latticeBox_approx_bound hL hw_abs x hb'
    have hlat : |∑ i : Fin m, w i * (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i)| ≤
        T * (L : ℝ) ^ (2 * d) :=
      (thinnedSignDiscrepancyAt_eq_abs_sum_weights keep x ε k (latticeBox B')) ▸
        thinnedSignDiscrepancyAt_latticeBox_le hL hT ξ x ε k B'
    exact happrox.trans (add_le_add hlat le_rfl)

/-! ### Step 1 expected discards & Steps 3–4 concentration under uniform marginals -/

/-- **Expected discard bound for `dyadicStreamKeep` under uniform marginals (Step 1).** -/
theorem integral_discards_dyadicStreamKeep_le {d L m : ℕ} (hL : 1 ≤ L) {T : ℝ} (hT : 0 < T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ν : Measure (Fin d → ℝ)}
    (hmarginals : ∀ r : Fin d,
      HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) ν)
    {x : Fin m → Ω → Fin d → ℝ} (hx_law : ∀ i, HasLaw (x i) ν P)
    {ε : Fin m → Ω → ℝ} (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P) (hxε_indep : IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P) :
    ∫ z, (∑ i : Fin m, if evalOnlineKeep (dyadicStreamKeep d L T) z.1 (fun j ↦ (x j z.2, ε j z.2)) i
        then (0 : ℝ) else 1)
      ∂((cubeUniformMeasure ((2 ^ L - 1) ^ d) (T * (L : ℝ) ^ d)).prod P) ≤ (m : ℝ) / T := by
  let N := (2 ^ L - 1) ^ d; have hLd_pos : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hL) d
  let T' := T * (L : ℝ) ^ d; have hT' : 0 < T' := mul_pos hT hLd_pos
  let Q := cubeUniformMeasure N T'; let _ := isProbabilityMeasure_cubeUniformMeasure (N := N) hT'
  let V : Fin m → Ω → Fin N → ℝ := fun i ω ↦ dyadicBoxIndicatorFin d L (x i ω)
  have hae_grid_P : ∀ᵐ ω ∂P, ∀ i : Fin m, InUnitCubeOffDyadicGrid d L (x i ω) :=
    eventually_all.mpr fun i ↦ ae_of_ae_map (hx_law i).aemeasurable
      ((hx_law i).map_eq.symm ▸ ae_inUnitCubeOffDyadicGrid_of_uniformMarginals (L := L) hmarginals)
  have hae_eq : (fun z : (Fin N → ℝ) × Ω ↦ ∑ i : Fin m,
        if evalOnlineKeep (dyadicStreamKeep d L T) z.1 (fun j ↦ (x j z.2, ε j z.2)) i
        then (0 : ℝ) else 1) =ᵐ[Q.prod P]
      fun z ↦ ∑ i : Fin m, if evalOnlineKeep (cubeThinningKeep N T') z.1
        (fun j ↦ (V j z.2, ε j z.2)) i then (0 : ℝ) else 1 := by
    filter_upwards [(measurePreserving_snd (μ := Q) (ν := P)).quasiMeasurePreserving.ae
      hae_grid_P] with z hz
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [evalOnlineKeep_dyadicStreamKeep_of_inUnitCubeOffDyadicGrid T z.1 _ (hz i)]
  have hV_meas : ∀ i, AEMeasurable (V i) P := fun i ↦
    (measurable_dyadicBoxIndicatorFin d L).comp_aemeasurable (hx_law i).aemeasurable
  have hVε_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ ε i ω) P :=
    hxε_indep.comp (Measurable.of_eval fun i ↦
      (measurable_dyadicBoxIndicatorFin d L).comp (measurable_pi_apply i)) measurable_id
  have hB : ∀ i : Fin m, ∀ᵐ ω ∂P, ‖WithLp.toLp 1 (V i ω)‖ ≤ (L : ℝ) ^ d :=
    fun i ↦ ae_of_all P fun ω ↦ norm_toLp_dyadicBoxIndicatorFin_le d L (x i ω)
  rw [integral_congr_ae hae_eq]
  refine (integral_discards_cubeThinningKeep_random_le hT' P hV_meas hε_law hε_indep
    hVε_indep hB).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, T']
  have hLd_ne : (L : ℝ) ^ d ≠ 0 := hLd_pos.ne'; field_simp

/-- Explicit absolute constant `C₁ = 66` in Proposition 2 (`\label{stream}`). -/
def streamDiscrepancyConst : ℝ := 66

theorem streamDiscrepancyConst_def : streamDiscrepancyConst = 66 := by rfl

/-- `streamDiscrepancyConst` is strictly positive. -/
theorem streamDiscrepancyConst_pos : 0 < streamDiscrepancyConst := by
  rw [streamDiscrepancyConst_def]; norm_num

private lemma ae_abs_rademacher_le_one_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} (hε : HasLaw ε TauCeti.Probability.rademacherMeasure P) :
    ∀ᵐ ω ∂P, |ε ω| ≤ 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    hε.map_eq] with ω hω
  rcases hω with h1 | h1 <;> simp [h1]

private lemma hasLaw_snd_seq {α Ω β : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [MeasurableSpace β] (Q : Measure α) [IsProbabilityMeasure Q]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ} {ν : Measure β}
    {x : Fin m → Ω → β} (hx_law : ∀ i, HasLaw (x i) ν P) (hx_indep : iIndepFun x P) :
    (∀ i, HasLaw (fun z : α × Ω ↦ x i z.2) ν (Q.prod P)) ∧
      iIndepFun (fun i (z : α × Ω) ↦ x i z.2) (Q.prod P) := by
  have hl : ∀ i, HasLaw (fun z : α × Ω ↦ x i z.2) ν (Q.prod P) :=
    fun i ↦ (hx_law i).fun_comp (measurePreserving_snd (μ := Q) (ν := P)).hasLaw
  exact ⟨hl, (iIndepFun_iff_hasLaw_pi_pi hl).mpr
    ((hx_indep.hasLaw_pi hx_law).fun_comp (measurePreserving_snd (μ := Q) (ν := P)).hasLaw)⟩

private lemma integral_thinnedMaxSignDiscrepancy_prod_le {d m : ℕ}
    {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool}
    (hkeep : IsRetainedOnlineStreamRule keep)
    {x : Fin m → Ω → Fin d → ℝ} (hx : ∀ i, AEMeasurable (x i) P)
    {ε : Fin m → Ω → ℝ} (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    {g : Ξ × Ω → ℝ} (hg : Integrable g (Q.prod P))
    (hle : ∀ z : Ξ × Ω, (∀ i, |ε i z.2| ≤ 1) →
      thinnedMaxSignDiscrepancy (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
        (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ≤ g z) :
    ∫ z, thinnedMaxSignDiscrepancy (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
      (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P) ≤ ∫ z, g z ∂(Q.prod P) := by
  have hx' : ∀ i, AEMeasurable (fun z : Ξ × Ω ↦ x i z.2) (Q.prod P) := fun i ↦
    (hx i).comp_quasiMeasurePreserving
      (measurePreserving_snd (μ := Q) (ν := P)).quasiMeasurePreserving
  have hε' : ∀ i, AEMeasurable (fun z : Ξ × Ω ↦ ε i z.2) (Q.prod P) := fun i ↦
    ((hε i).fun_comp (measurePreserving_snd (μ := Q) (ν := P)).hasLaw).aemeasurable
  have hε_bd : ∀ i, ∀ᵐ z : Ξ × Ω ∂(Q.prod P), |ε i z.2| ≤ 1 := fun i ↦
    (measurePreserving_snd (μ := Q) (ν := P)).quasiMeasurePreserving.ae
      (ae_abs_rademacher_le_one_local (hε i))
  have hk_ae : AEMeasurable (fun z : Ξ × Ω ↦
      evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2))) (Q.prod P) :=
    (measurable_evalOnlineKeep hkeep).comp_aemeasurable
      (measurable_fst.aemeasurable.prodMk (AEMeasurable.of_eval fun j ↦ (hx' j).prodMk (hε' j)))
  exact integral_mono_ae
    (integrable_thinnedMaxSignDiscrepancy_of_ae_abs_le_one hk_ae hx' hε' hε_bd) hg
    ((eventually_all.mpr hε_bd).mono hle)

private lemma nat_log_two_estimates {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    1 ≤ Nat.log 2 n ∧ (Nat.log 2 n : ℝ) ≤ logb 2 (n : ℝ) ∧
      16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (Nat.log 2 n - 1)) ≤ 64 ∧
      log ((d : ℝ) * 2 ^ (Nat.log 2 n - 1)) ≤ log ((d : ℝ) * (n : ℝ)) := by
  set L := Nat.log 2 n; have hL : 1 ≤ L := Nat.log_pos (by norm_num) hn
  have hpow_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hL_logb : (L : ℝ) ≤ logb 2 (n : ℝ) := by
    rw [logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hpow_le : (2 : ℝ) ^ L ≤ n)
    rwa [Real.log_pow] at hlog
  have hn_le_four : (n : ℝ) ≤ 4 * (2 : ℝ) ^ (L - 1) := by
    have : 2 ^ (L + 1) = 4 * 2 ^ (L - 1) := by
      rw [show L + 1 = (L - 1) + 2 by omega, pow_add]; ring
    exact_mod_cast (by omega : n ≤ 4 * 2 ^ (L - 1))
  have h16 : 16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) ≤ 64 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le_four (by norm_num))
      (by positivity)).trans_eq (by rw [show 16 * (4 * (2 : ℝ) ^ (L - 1)) * ((1 / 2) ^ (L - 1)) =
        64 * ((2 * (1 / 2)) ^ (L - 1)) by rw [mul_pow]; ring]; norm_num)
  have hpow_sub : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) :=
    by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le L 1)).trans hpow_le
  exact ⟨hL, hL_logb, h16, Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left hpow_sub (Nat.cast_nonneg d))⟩

/-- **High-probability sign-discrepancy bound at `L = Nat.log 2 n` (Steps 3–4).** -/
theorem prob_thinnedMaxSignDiscrepancy_dyadicStreamKeep_gt_le {d m n : ℕ}
    (hd : 1 ≤ d) (hn : 2 ≤ n) (hm : m ≤ 2 * n) {T : ℝ} (hT : 0 < T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ν : Measure (Fin d → ℝ)}
    (hmarginals : ∀ r : Fin d,
      HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) ν)
    {x : Fin m → Ω → Fin d → ℝ} (hx_law : ∀ i, HasLaw (x i) ν P) (hx_indep : iIndepFun x P)
    {ε : Fin m → Ω → ℝ} (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (u : ℝ) :
    ((cubeUniformMeasure ((2 ^ (Nat.log 2 n) - 1) ^ d)
        (T * (Nat.log 2 n : ℝ) ^ d)).prod P).real
      {z | T * (logb 2 (n : ℝ)) ^ (2 * d) + (d : ℝ) * log ((d : ℝ) * (n : ℝ)) +
          (d : ℝ) * (u + 64) < thinnedMaxSignDiscrepancy
          (evalOnlineKeep (dyadicStreamKeep d (Nat.log 2 n) T) z.1 (fun j ↦ (x j z.2, ε j z.2)))
          (fun j ↦ x j z.2) (fun j ↦ ε j z.2)} ≤ exp (-u) := by
  obtain ⟨hL, hL_logb, h16, hlog_le⟩ := nat_log_two_estimates hd hn
  set L := Nat.log 2 n; let N := (2 ^ L - 1) ^ d
  let Q := cubeUniformMeasure N (T * (L : ℝ) ^ d)
  let _ := isProbabilityMeasure_cubeUniformMeasure (N := N)
    (mul_pos hT (pow_pos (Nat.cast_pos.mpr hL) d))
  obtain ⟨hx'_law, hx'_indep⟩ := hasLaw_snd_seq Q P hx_law hx_indep
  have hε_ae : ∀ᵐ z : (Fin N → ℝ) × Ω ∂(Q.prod P), ∀ i : Fin m, |ε i z.2| ≤ 1 :=
    (measurePreserving_snd (μ := Q) (ν := P)).quasiMeasurePreserving.ae
      (eventually_all.mpr fun i ↦ ae_abs_rademacher_le_one_local (hε_law i))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpow_le : T * (L : ℝ) ^ (2 * d) ≤ T * (logb 2 (n : ℝ)) ^ (2 * d) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg L) hL_logb (2 * d)) hT.le
  have hae_imp : ({z : (Fin N → ℝ) × Ω |
      T * (logb 2 (n : ℝ)) ^ (2 * d) + (d : ℝ) * log ((d : ℝ) * (n : ℝ)) + (d : ℝ) * (u + 64) <
        thinnedMaxSignDiscrepancy
          (evalOnlineKeep (dyadicStreamKeep d L T) z.1 (fun j ↦ (x j z.2, ε j z.2)))
          (fun j ↦ x j z.2) (fun j ↦ ε j z.2)} : Set ((Fin N → ℝ) × Ω)) ≤ᵐ[Q.prod P]
      {z | 16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) + log ((d : ℝ) * 2 ^ (L - 1)) + u <
        maxSlicePointCount (L := L) (fun j ↦ x j z.2)} := by
    filter_upwards [hε_ae] with z hz hgt
    have hdet := thinnedMaxSignDiscrepancy_dyadicStreamKeep_le hL hT.le z.1 (fun j ↦ x j z.2) hz
    exact lt_of_mul_lt_mul_left (by nlinarith) hd_pos.le
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_imp)).trans
    (prob_maxSlicePointCount_gt_le hd hL hm (Q.prod P) hmarginals hx'_law hx'_indep u)

/-- **Expected sign-discrepancy bound at `L = Nat.log 2 n` (Steps 3–4).** -/
theorem integral_thinnedMaxSignDiscrepancy_dyadicStreamKeep_le {d m n : ℕ}
    (hd : 1 ≤ d) (hn : 2 ≤ n) (hm : m ≤ 2 * n) {T : ℝ} (hT : 0 < T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ν : Measure (Fin d → ℝ)}
    (hmarginals : ∀ r : Fin d,
      HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) ν)
    {x : Fin m → Ω → Fin d → ℝ} (hx_law : ∀ i, HasLaw (x i) ν P) (hx_indep : iIndepFun x P)
    {ε : Fin m → Ω → ℝ} (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    ∫ z, thinnedMaxSignDiscrepancy
        (evalOnlineKeep (dyadicStreamKeep d (Nat.log 2 n) T) z.1 (fun j ↦ (x j z.2, ε j z.2)))
        (fun j ↦ x j z.2) (fun j ↦ ε j z.2)
      ∂((cubeUniformMeasure ((2 ^ (Nat.log 2 n) - 1) ^ d)
          (T * (Nat.log 2 n : ℝ) ^ d)).prod P) ≤
      T * (logb 2 (n : ℝ)) ^ (2 * d) +
        (d : ℝ) * log ((d : ℝ) * (n : ℝ)) + streamDiscrepancyConst * (d : ℝ) := by
  obtain ⟨hL, hL_logb, h16, hlog_le⟩ := nat_log_two_estimates hd hn
  set L := Nat.log 2 n; let N := (2 ^ L - 1) ^ d
  let Q := cubeUniformMeasure N (T * (L : ℝ) ^ d)
  let _ := isProbabilityMeasure_cubeUniformMeasure (N := N)
    (mul_pos hT (pow_pos (Nat.cast_pos.mpr hL) d))
  obtain ⟨hx'_law, hx'_indep⟩ := hasLaw_snd_seq Q P hx_law hx_indep
  have hZ_int := integrable_maxSlicePointCount (L := L) (Q.prod P) hx'_law
  have hint_Z := integral_maxSlicePointCount_le hd hL hm (Q.prod P) hmarginals hx'_law hx'_indep
  have hpow_le : T * (L : ℝ) ^ (2 * d) ≤ T * (logb 2 (n : ℝ)) ^ (2 * d) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg L) hL_logb (2 * d)) hT.le
  calc
    ∫ z, thinnedMaxSignDiscrepancy
        (evalOnlineKeep (dyadicStreamKeep d L T) z.1 (fun j ↦ (x j z.2, ε j z.2)))
        (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P)
      ≤ ∫ z, (T * (L : ℝ) ^ (2 * d) +
          (d : ℝ) * maxSlicePointCount (L := L) (fun j ↦ x j z.2)) ∂(Q.prod P) :=
          integral_thinnedMaxSignDiscrepancy_prod_le Q P
            (isRetainedOnlineStreamRule_dyadicStreamKeep d L T)
            (fun i ↦ (hx_law i).aemeasurable) hε_law
            ((integrable_const _).add (hZ_int.const_mul (d : ℝ)))
            fun z hz ↦ thinnedMaxSignDiscrepancy_dyadicStreamKeep_le hL hT.le z.1 _ hz
    _ = T * (L : ℝ) ^ (2 * d) +
          (d : ℝ) * ∫ z, maxSlicePointCount (L := L) (fun j ↦ x j z.2) ∂(Q.prod P) := by
          rw [integral_add (integrable_const _) (hZ_int.const_mul (d : ℝ)), integral_const,
            probReal_univ, one_smul, integral_const_mul]
    _ ≤ T * (logb 2 (n : ℝ)) ^ (2 * d) + (d : ℝ) *
          (16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) + log ((d : ℝ) * 2 ^ (L - 1)) + 2) :=
          add_le_add hpow_le (mul_le_mul_of_nonneg_left hint_Z (Nat.cast_nonneg d))
    _ ≤ T * (logb 2 (n : ℝ)) ^ (2 * d) +
          (d : ℝ) * log ((d : ℝ) * (n : ℝ)) + streamDiscrepancyConst * (d : ℝ) := by
          rw [streamDiscrepancyConst_def]; nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-! ### Universe-lifted online stream assembly and Proposition 2 (`\label{stream}`) -/

private lemma lift_online_stream_rule.{u} {d m : ℕ} {D B : ℝ}
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {x : Fin m → Ω → Fin d → ℝ} {ε : Fin m → Ω → ℝ}
    {Ξ₀ : Type} [MeasurableSpace Ξ₀] (Q₀ : Measure Ξ₀) [IsProbabilityMeasure Q₀]
    {keep₀ : (i : Fin m) → Ξ₀ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool}
    (hkeep₀ : IsRetainedOnlineStreamRule keep₀)
    (hdisc : ∫ z, (∑ i : Fin m, if evalOnlineKeep keep₀ z.1 (fun j ↦ (x j z.2, ε j z.2)) i
      then (0 : ℝ) else 1) ∂(Q₀.prod P) ≤ D)
    (hdiscrep : ∫ z, thinnedMaxSignDiscrepancy
      (evalOnlineKeep keep₀ z.1 (fun j ↦ (x j z.2, ε j z.2)))
      (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q₀.prod P) ≤ B) :
    ∃ (Ξ : Type u) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
      ∃ keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool,
        IsRetainedOnlineStreamRule keep ∧
        (∫ z, (∑ i : Fin m, if evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) i
          then (0 : ℝ) else 1) ∂(Q.prod P) ≤ D) ∧
        (∫ z, thinnedMaxSignDiscrepancy (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
          (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P) ≤ B) := by
  let Ξ : Type u := Ξ₀ × PUnit.{u + 1}; let Q : Measure Ξ := Q₀.prod (Measure.dirac PUnit.unit)
  let keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool :=
    fun i ξ pref ↦ keep₀ i ξ.1 pref
  obtain ⟨hk_meas, hk_ret⟩ := isRetainedOnlineStreamRule_iff.mp hkeep₀
  have hkeep : IsRetainedOnlineStreamRule keep := isRetainedOnlineStreamRule_iff.mpr
    ⟨fun i ↦ (hk_meas i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd),
      fun ξ s₁ s₂ i hsi hprev ↦ by
        simpa only [evalOnlineKeep_apply, keep] using hk_ret ξ.1 s₁ s₂ i hsi fun j hj ↦ by
          simpa only [evalOnlineKeep_apply, keep] using hprev j hj⟩
  let e : Ξ × Ω ≃ᵐ Ξ₀ × Ω :=
    { toEquiv := ⟨fun z ↦ (z.1.1, z.2), fun z₀ ↦ ((z₀.1, PUnit.unit), z₀.2),
        fun ⟨⟨_, ⟨⟩⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      measurable_toFun := (measurable_fst.comp measurable_fst).prodMk measurable_snd
      measurable_invFun := (measurable_fst.prodMk measurable_const).prodMk measurable_snd }
  have hmp : MeasurePreserving e (Q.prod P) (Q₀.prod P) :=
    (measurePreserving_fst (μ := Q₀) (ν := Measure.dirac PUnit.unit)).prod (MeasurePreserving.id P)
  have heval (z : Ξ × Ω) : evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) =
      evalOnlineKeep keep₀ (e z).1 (fun j ↦ (x j (e z).2, ε j (e z).2)) := by
    ext i; simp [evalOnlineKeep_apply, keep, e]
  refine ⟨Ξ, inferInstance, Q, inferInstance, keep, hkeep, ?_, ?_⟩ <;> simp_rw [heval]
  · exact (hmp.integral_comp' (fun z₀ : Ξ₀ × Ω ↦ ∑ i : Fin m,
      if evalOnlineKeep keep₀ z₀.1 (fun j ↦ (x j z₀.2, ε j z₀.2)) i
      then (0 : ℝ) else 1)).trans_le hdisc
  · exact (hmp.integral_comp' (fun z₀ : Ξ₀ × Ω ↦ thinnedMaxSignDiscrepancy
      (evalOnlineKeep keep₀ z₀.1 (fun j ↦ (x j z₀.2, ε j z₀.2)))
      (fun j ↦ x j z₀.2) (fun j ↦ ε j z₀.2))).trans_le hdiscrep

private lemma keepAll_online_stream_bound.{u} {d m : ℕ} {D B : ℝ} (hD : 0 ≤ D) (hmB : (m : ℝ) ≤ B)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {x : Fin m → Ω → Fin d → ℝ} (hx_ae : ∀ i, AEMeasurable (x i) P)
    {ε : Fin m → Ω → ℝ} (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    ∃ (Ξ : Type u) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
      ∃ keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool,
        IsRetainedOnlineStreamRule keep ∧
        (∫ z, (∑ i : Fin m, if evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) i
          then (0 : ℝ) else 1) ∂(Q.prod P) ≤ D) ∧
        (∫ z, thinnedMaxSignDiscrepancy (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
          (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P) ≤ B) := by
  let Q : Measure PUnit.{u + 1} := Measure.dirac PUnit.unit
  let keep : (i : Fin m) → PUnit.{u + 1} → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool :=
    fun _ _ _ ↦ true
  have hkeep : IsRetainedOnlineStreamRule keep := isRetainedOnlineStreamRule_iff.mpr
    ⟨fun _ ↦ measurable_const, fun _ _ _ _ _ _ ↦ by simp [evalOnlineKeep_apply, keep]⟩
  have heval (z : PUnit.{u + 1} × Ω) :
      evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) = fun _ ↦ true := by
    ext i; simp [evalOnlineKeep_apply, keep]
  refine ⟨PUnit.{u + 1}, inferInstance, Q, inferInstance, keep, hkeep,
    by simp_rw [heval]; simpa using hD,
    (integral_thinnedMaxSignDiscrepancy_prod_le Q P hkeep hx_ae hε_law (integrable_const (m : ℝ))
      fun _ hz ↦ thinnedMaxSignDiscrepancy_le_nat_of_abs_le_one _ _ hz).trans (by simpa using hmB)⟩

/-- **Online stream sign-discrepancy minimization under uniform marginals (Section 3).** -/
theorem exists_online_stream_sign_discrepancy_of_uniformMarginals.{u}
    {d m n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hm : m ≤ 2 * n) {T : ℝ} (hT : 0 < T)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure (Fin d → ℝ))
    (hmarginals : ∀ r : Fin d,
      HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) ν)
    {x : Fin m → Ω → Fin d → ℝ} (hx_law : ∀ i, HasLaw (x i) ν P) (hx_indep : iIndepFun x P)
    {ε : Fin m → Ω → ℝ} (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P) (hxε_indep : IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P) :
    ∃ (Ξ : Type u) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
      ∃ keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool,
        IsRetainedOnlineStreamRule keep ∧
        (∫ z, (∑ i : Fin m, if evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) i
          then (0 : ℝ) else 1) ∂(Q.prod P) ≤ 2 * (n : ℝ) / T) ∧
        (∫ z, thinnedMaxSignDiscrepancy (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
          (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P) ≤
          T * (logb 2 (n : ℝ)) ^ (2 * d) +
            (d : ℝ) * log ((d : ℝ) * (n : ℝ)) + streamDiscrepancyConst * (d : ℝ)) := by
  by_cases hn2 : 2 ≤ n
  · have hL : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn2; let L := Nat.log 2 n
    let Q₀ := cubeUniformMeasure ((2 ^ L - 1) ^ d) (T * (L : ℝ) ^ d)
    let _ := isProbabilityMeasure_cubeUniformMeasure (N := (2 ^ L - 1) ^ d)
      (mul_pos hT (pow_pos (Nat.cast_pos.mpr hL) d))
    exact lift_online_stream_rule P Q₀ (isRetainedOnlineStreamRule_dyadicStreamKeep d L T)
      ((integral_discards_dyadicStreamKeep_le hL hT P hmarginals hx_law hε_law hε_indep
        hxε_indep).trans (div_le_div_of_nonneg_right (by exact_mod_cast hm) hT.le))
      (integral_thinnedMaxSignDiscrepancy_dyadicStreamKeep_le hd hn2 hm hT P hmarginals
        hx_law hx_indep hε_law)
  · obtain rfl : n = 1 := by omega
    have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast hm
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog_nn : 0 ≤ (d : ℝ) * log ((d : ℝ) * 1) :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
    have hpow_nn : 0 ≤ T * (logb 2 1) ^ (2 * d) := by
      rw [mul_comm 2 d, pow_mul]; exact mul_nonneg hT.le (sq_nonneg _)
    refine keepAll_online_stream_bound (by positivity) ?_ P
      (fun i ↦ (hx_law i).aemeasurable) hε_law
    rw [streamDiscrepancyConst_def]; push_cast; linarith

/-- **Proposition 2: Online stream sign-discrepancy minimization (`\label{stream}`).**
For any Borel probability distribution `μ` on `Fin d → ℝ`, any `d m n : ℕ` with `m ≤ 2 * n`,
i.i.d. samples `x` from `μ`, independent i.i.d. Rademacher signs `ε`, and `0 < T`, there exists a
randomized retained-online stream thinning rule discarding at most `2 * n / T` points in
expectation and achieving expected maximum sign discrepancy at most
`T * (logb 2 n) ^ (2 * d) + d * log (d * n) + streamDiscrepancyConst * d`. -/
theorem exists_online_stream_sign_discrepancy.{u} {d m n : ℕ} (hm : m ≤ 2 * n)
    {T : ℝ} (hT : 0 < T)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {x : Fin m → Ω → Fin d → ℝ} (hx_law : ∀ i, HasLaw (x i) μ P) (hx_indep : iIndepFun x P)
    {ε : Fin m → Ω → ℝ} (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P) (hxε_indep : IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P) :
    ∃ (Ξ : Type u) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
      ∃ keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool,
        IsRetainedOnlineStreamRule keep ∧
        (∫ z, (∑ i : Fin m, if evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) i
          then (0 : ℝ) else 1) ∂(Q.prod P) ≤ 2 * (n : ℝ) / T) ∧
        (∫ z, thinnedMaxSignDiscrepancy (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
          (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P) ≤
          T * (logb 2 (n : ℝ)) ^ (2 * d) +
            (d : ℝ) * log ((d : ℝ) * (n : ℝ)) + streamDiscrepancyConst * (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : m = 0 := by omega
    have hpow_nn : 0 ≤ T * (logb 2 (0 : ℝ)) ^ (2 * d) := by
      rw [mul_comm 2 d, pow_mul]; exact mul_nonneg hT.le (sq_nonneg _)
    refine keepAll_online_stream_bound (by positivity) ?_ P (x := x) (fun i ↦ Fin.elim0 i) hε_law
    simp only [Nat.cast_zero, mul_zero, Real.log_zero, add_zero]
    exact add_nonneg hpow_nn (mul_nonneg streamDiscrepancyConst_pos.le (Nat.cast_nonneg d))
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · let Q₀ := cubeUniformMeasure ((2 ^ 1 - 1) ^ 0) (T * (1 : ℝ) ^ 0)
      let _ : IsProbabilityMeasure Q₀ := isProbabilityMeasure_cubeUniformMeasure (by positivity)
      have hmR : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm
      have hdisc := (integral_discards_dyadicStreamKeep_le (d := 0) (L := 1) le_rfl hT P
        (fun r ↦ Fin.elim0 r) hx_law hε_law hε_indep hxε_indep).trans
        (div_le_div_of_nonneg_right hmR hT.le)
      refine lift_online_stream_rule P Q₀ (isRetainedOnlineStreamRule_dyadicStreamKeep 0 1 T)
        hdisc ((integral_thinnedMaxSignDiscrepancy_prod_le Q₀ P
          (isRetainedOnlineStreamRule_dyadicStreamKeep 0 1 T) (fun i ↦ (hx_law i).aemeasurable)
          hε_law (integrable_const T) fun z hz ↦
            (thinnedMaxSignDiscrepancy_dyadicStreamKeep_le le_rfl hT.le z.1 _ hz).trans_eq
              (by simp)).trans (by simp))
    · exact stream_discrepancy_all_of_uniformMarginals
        (by
          intro _ _ _ hd' hn' hm' _ hT' _ _ P' _ ν' _ hmarg'
          exact exists_online_stream_sign_discrepancy_of_uniformMarginals hd' hn' hm' hT' P' ν'
            hmarg')
        hd hn hm hT P μ hx_law hx_indep hε_law hε_indep hxε_indep

/-! ### Joint intended-domain non-vacuity witness (`d = 2, n = 4, m = 8, T = 2`) -/

/-- **Joint intended-domain non-vacuity witness (`d = 2, n = 4, m = 8, T = 2`).**
Instantiates Proposition 2 on the non-atomic-free Borel probability measure
`gaussianMixturePerturb (Measure.dirac 0) (1 / 2)` on `Fin 2 → ℝ` (with an atom `μ {0} ≠ 0`). -/
theorem exists_nontrivial_streamDiscrepancy_witness :
    ∃ (μ : Measure (Fin 2 → ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ μ {0} ≠ 0 ∧
      ∃ (x : Fin 8 → Ω → Fin 2 → ℝ) (ε : Fin 8 → Ω → ℝ),
        (∀ i : Fin 8, HasLaw (x i) μ P) ∧ iIndepFun x P ∧
        (∀ i : Fin 8, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) ∧
        iIndepFun ε P ∧ IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P ∧
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
          ∃ keep : (i : Fin 8) → Ξ → (Fin ((i : ℕ) + 1) → (Fin 2 → ℝ) × ℝ) → Bool,
            IsRetainedOnlineStreamRule keep ∧
            (∫ z, (∑ i : Fin 8, if evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) i
              then (0 : ℝ) else 1) ∂(Q.prod P) ≤ 4) ∧
            (∫ z, thinnedMaxSignDiscrepancy
                (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
                (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P) ≤
              2 * (logb 2 (4 : ℝ)) ^ 4 + 2 * log 8 + streamDiscrepancyConst * 2) := by
  let μ : Measure (Fin 2 → ℝ) := gaussianMixturePerturb (Measure.dirac 0) (1 / 2)
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gaussianMixturePerturb (Measure.dirac 0) (by norm_num) (by norm_num)
  have hatom : μ {0} ≠ 0 := fun hzero ↦ by
    rw [show μ = gaussianMixturePerturb (Measure.dirac 0) (1 / 2) from rfl,
      gaussianMixturePerturb_def, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton 0)] at hzero
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 0 := by simpa using (add_eq_zero.mp hzero).1
    norm_num at hhalf
  let P := (Measure.pi fun _ : Fin 8 ↦ μ).prod
    (Measure.pi fun _ : Fin 8 ↦ TauCeti.Probability.rademacherMeasure)
  let x : Fin 8 → ((Fin 8 → Fin 2 → ℝ) × (Fin 8 → ℝ)) → Fin 2 → ℝ := fun i ω ↦ ω.1 i
  let ε : Fin 8 → ((Fin 8 → Fin 2 → ℝ) × (Fin 8 → ℝ)) → ℝ := fun i ω ↦ ω.2 i
  have hx_law : ∀ i : Fin 8, HasLaw (x i) μ P := fun i ↦
    (measurePreserving_eval (fun _ : Fin 8 ↦ μ) i).fun_comp_hasLaw measurePreserving_fst.hasLaw
  have hε_law : ∀ i : Fin 8, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P := fun i ↦
    (measurePreserving_eval (fun _ : Fin 8 ↦ TauCeti.Probability.rademacherMeasure) i
      ).fun_comp_hasLaw measurePreserving_snd.hasLaw
  obtain ⟨Ξ, mΞ, Q, hQ, keep, hkeep, hdisc, hdiscrep⟩ :=
    exists_online_stream_sign_discrepancy (d := 2) (m := 8) (n := 4) (by decide) (T := 2)
      (by norm_num) P μ hx_law ((iIndepFun_iff_hasLaw_pi_pi hx_law).mpr
        measurePreserving_fst.hasLaw) hε_law ((iIndepFun_iff_hasLaw_pi_pi hε_law).mpr
        measurePreserving_snd.hasLaw) (indepFun_prod measurable_id measurable_id)
  exact ⟨μ, _, inferInstance, P, inferInstance, inferInstance, hatom, x, ε, hx_law,
    (iIndepFun_iff_hasLaw_pi_pi hx_law).mpr measurePreserving_fst.hasLaw, hε_law,
    (iIndepFun_iff_hasLaw_pi_pi hε_law).mpr measurePreserving_snd.hasLaw,
    indepFun_prod measurable_id measurable_id, Ξ, mΞ, Q, hQ, keep, hkeep,
    hdisc.trans_eq (by norm_num), hdiscrep.trans_eq (by norm_num)⟩

end Papers.arxiv_2506_20932
