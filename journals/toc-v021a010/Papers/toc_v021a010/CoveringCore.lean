module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.GrassmannCounting
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.PMF.Uniform

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.4 & Section 8 (Part 1): Covering Distributions and Hellinger Tensorization

This module provides the definitions and core analytic lemmas for the covering property of
Khot–Minzer–Safra (Theory of Computing 2025, `toc-v021a010`): Definition 4.5 (`coveringDist` and
`coveringDist'`), the exact `k = 1` Hellinger bound `hellingerSq_coveringBasic_le`, the tuple-level
TV bound `dist_coveringTupleDist_le`, and the Gaussian-binomial negative-correlation lemmas.

## Main definitions

* `Papers.«toc-v021a010».coveringMaskSingle`, `Papers.«toc-v021a010».coveringMaskDist`,
  `Papers.«toc-v021a010».maskSubspace`.
* `Papers.«toc-v021a010».coveringDist`, `Papers.«toc-v021a010».coveringDist'` (Definition 4.5).

## Main results

* `Papers.«toc-v021a010».hellingerSq_coveringBasic_le`.
* `Papers.«toc-v021a010».dist_coveringTupleDist_le`.
-/

public section

namespace Papers.toc_v021a010

open Finset
open Cslib.Probability.PMF (iid pi uniformOfFintype uniformOfFintype_apply hellingerSq
  hellingerDist bhattacharyya dist_iid_le_sqrt_two_mul_nat_mul_hellingerDist dist_filter
  dist_map_le dist_bind_left_le)
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Variable-selection masks and coordinate subspaces `𝔽₂^V ≤ 𝔽₂^{3k}` -/

private noncomputable def bernoulliPMF (β : ℝ) (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal β else 1 - ENNReal.ofReal β) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (ENNReal.ofReal_le_one.2 hβ1)

private theorem bernoulliPMF_apply (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (b : Bool) :
    bernoulliPMF β hβ0 hβ1 b = if b then ENNReal.ofReal β else 1 - ENNReal.ofReal β := rfl

private theorem pmf_filter_apply {α : Type*} (p : PMF α) (s : Set α)
    (h : ∃ a ∈ s, a ∈ p.support) (a : α) [Decidable (a ∈ s)] :
    (p.filter s h) a = if a ∈ s then p a / p.toOuterMeasure s else 0 := by
  rw [PMF.filter_apply, PMF.toOuterMeasure_apply, div_eq_mul_inv]
  by_cases ha : a ∈ s <;> simp [Set.indicator, ha]

/-- Single-equation variable selection distribution: `none` (all 3 variables) with probability
`1 - β`, and `some r` (`r : Fin 3`, single variable `r`) with probability `β / 3`. -/
noncomputable def coveringMaskSingle (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    PMF (Option (Fin 3)) :=
  (bernoulliPMF β hβ0 hβ1).bind fun isSingle =>
    if isSingle then (uniformOfFintype (Fin 3)).map Option.some else PMF.pure Option.none

/-- Pointwise evaluation of `coveringMaskSingle` at `none` in `ℝ≥0∞`. -/
theorem coveringMaskSingle_none_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    coveringMaskSingle β hβ0 hβ1 none = 1 - ENNReal.ofReal β := by
  simp only [coveringMaskSingle, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true, PMF.map_apply, PMF.pure_apply,
    reduceCtorEq, Finset.sum_const_zero, mul_zero, zero_add, mul_one]

/-- Pointwise evaluation of `coveringMaskSingle` at `some r` in `ℝ≥0∞`. -/
theorem coveringMaskSingle_some_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (r : Fin 3) :
    coveringMaskSingle β hβ0 hβ1 (some r) = ENNReal.ofReal β * (3 : ℝ≥0∞)⁻¹ := by
  simp only [coveringMaskSingle, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true, PMF.map_apply, PMF.pure_apply,
    reduceCtorEq, mul_zero, add_zero, Option.some.injEq]
  congr 1
  rw [Finset.sum_eq_single r]
  · simp [uniformOfFintype_apply]
  · intro a _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem coveringMaskSingle_none {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (coveringMaskSingle β hβ0 hβ1 none).toReal = 1 - β := by
  rw [coveringMaskSingle_none_eq,
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 hβ1) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hβ0]

theorem coveringMaskSingle_some {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (r : Fin 3) :
    (coveringMaskSingle β hβ0 hβ1 (some r)).toReal = β / 3 := by
  rw [coveringMaskSingle_some_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ0,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, div_eq_mul_inv]

/-- `k`-fold independent variable-selection mask distribution on `Fin k → Option (Fin 3)`. -/
@[expose] noncomputable def coveringMaskDist (k : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    PMF (Fin k → Option (Fin 3)) :=
  iid (coveringMaskSingle β hβ0 hβ1) k

/-- `iid` characterization of `coveringMaskDist`. -/
theorem coveringMaskDist_eq_iid (k : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    coveringMaskDist k β hβ0 hβ1 = iid (coveringMaskSingle β hβ0 hβ1) k := rfl

/-- Whether coordinate `idx : Fin (3 * k)` is kept by `mask : Fin k → Option (Fin 3)`. -/
@[expose] def maskKeeps {k : ℕ} (mask : Fin k → Option (Fin 3)) (idx : Fin (3 * k)) : Bool :=
  let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)
  match mask p.1 with
  | none => true
  | some r => decide (p.2 = r)

/-- Evaluation formula for `maskKeeps`. -/
theorem maskKeeps_eq {k : ℕ} (mask : Fin k → Option (Fin 3)) (idx : Fin (3 * k)) :
    maskKeeps mask idx =
      match mask (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)).1 with
      | none => true
      | some r => decide ((finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)).2 = r) := rfl

/-- The coordinate subspace `𝔽₂^V ≤ 𝔽₂^{3k}` of vectors supported on the coordinates kept by
`mask`. -/
@[expose] def maskSubspace {k : ℕ} (mask : Fin k → Option (Fin 3)) :
    Submodule (ZMod 2) (F2Vec (3 * k)) where
  carrier := {x | ∀ idx : Fin (3 * k), maskKeeps mask idx = false → x idx = 0}
  add_mem' hx hy idx h := by simp [hx idx h, hy idx h]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx idx h := by simp [hx idx h]

/-- Membership characterization for `maskSubspace`. -/
theorem mem_maskSubspace {k : ℕ} (mask : Fin k → Option (Fin 3)) (x : F2Vec (3 * k)) :
    x ∈ maskSubspace mask ↔ ∀ idx : Fin (3 * k), maskKeeps mask idx = false → x idx = 0 :=
  Iff.rfl

/-- Dimension of `maskSubspace mask` equals the number of kept coordinates. -/
theorem finrank_maskSubspace {k : ℕ} (mask : Fin k → Option (Fin 3)) :
    Module.finrank (ZMod 2) (maskSubspace mask) =
      (Finset.univ.filter fun idx : Fin (3 * k) => maskKeeps mask idx = true).card := by
  classical
  -- Linear equivalence between `maskSubspace mask` and `{idx // maskKeeps mask idx = true} → 𝔽₂`.
  let S : Finset (Fin (3 * k)) := Finset.univ.filter fun idx => maskKeeps mask idx = true
  let e : maskSubspace mask ≃ₗ[ZMod 2] ({idx : Fin (3 * k) // idx ∈ S} → ZMod 2) :=
    { toFun := fun x idx => x.1 idx.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y =>
        ⟨fun idx => if h : idx ∈ S then y ⟨idx, h⟩ else 0, fun idx hfalse => by
          have hnot : idx ∉ S := by simp [S, hfalse]
          simp [hnot]⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext <| funext fun idx => by
        by_cases h : idx ∈ S
        · simp [h]
        · have hf : maskKeeps mask idx = false := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at h
            exact h
          simp [h, hx idx hf]
      right_inv := fun y => funext fun ⟨idx, h⟩ => by simp [h] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Every mask keeps at least `k` coordinates (1 or 3 per equation), so `dim(𝔽₂^V) ≥ k` always! -/
theorem le_finrank_maskSubspace {k : ℕ} (mask : Fin k → Option (Fin 3)) :
    k ≤ Module.finrank (ZMod 2) (maskSubspace mask) := by
  rw [finrank_maskSubspace]
  let e : Fin k × Fin 3 ≃ Fin (3 * k) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm k 3))
  let kept (i : Fin k) : Fin (3 * k) := e (i, (mask i).getD 0)
  have hkept_inj : Function.Injective kept := fun i₁ i₂ h => congrArg Prod.fst (e.injective h)
  have hkept_mem (i : Fin k) :
      kept i ∈ Finset.univ.filter fun idx => maskKeeps mask idx = true := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hsymm : finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) (kept i)) =
        (i, (mask i).getD 0) := by
      simp [kept, e]
    simp only [maskKeeps, hsymm]
    cases hm : mask i <;> simp
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = ((Finset.univ : Finset (Fin k)).image kept).card :=
        (Finset.card_image_of_injective _ hkept_inj).symm
    _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.2 fun i _ => hkept_mem i)

/-- Every mask keeps at least one `ℓ`-subspace inside `maskSubspace mask` when `ℓ ≤ k`. -/
theorem nonempty_subspace_le_maskSubspace {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (mask : Fin k → Option (Fin 3)) :
    Nonempty {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L.1 ≤ maskSubspace mask} := by
  have hle : ℓ ≤ Module.finrank (ZMod 2) (maskSubspace mask) :=
    hℓ.trans (le_finrank_maskSubspace mask)
  -- Pick `ℓ` basis vectors of `maskSubspace mask` and push them forward via `Submodule.subtype`.
  let b := Module.finBasis (ZMod 2) (maskSubspace mask)
  let S : Submodule (ZMod 2) (maskSubspace mask) :=
    Submodule.span (ZMod 2) (Set.range fun i : Fin ℓ => b ⟨i.1, lt_of_lt_of_le i.2 hle⟩)
  have hlin : LinearIndependent (ZMod 2) (fun i : Fin ℓ => b ⟨i.1, lt_of_lt_of_le i.2 hle⟩) :=
    b.linearIndependent.comp (fun i : Fin ℓ => ⟨i.1, lt_of_lt_of_le i.2 hle⟩)
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
  have hdim : Module.finrank (ZMod 2) (S.map (maskSubspace mask).subtype) = ℓ := by
    rw [finrank_map_of_injective (Submodule.injective_subtype _),
      finrank_span_eq_card hlin, Fintype.card_fin]
  exact ⟨⟨⟨S.map (maskSubspace mask).subtype, hdim⟩, Submodule.map_subtype_le _ _⟩⟩

theorem nonempty_grassmannVertex_f2 {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    Nonempty (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) := by
  let b := Pi.basisFun (ZMod 2) (Fin n)
  let hlin : LinearIndependent (ZMod 2) (fun i : Fin ℓ => b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) :=
    b.linearIndependent.comp (fun i : Fin ℓ => ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩)
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
  exact ⟨⟨Submodule.span (ZMod 2) (Set.range fun i : Fin ℓ => b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩),
    by rw [finrank_span_eq_card hlin, Fintype.card_fin]⟩⟩

/-! ### Definition 4.5: Subspace distributions `ℒ` and `ℒ'` -/

/-- **Definition 4.5 (`ℒ`)**: uniform distribution over `ℓ`-dimensional subspaces of `𝔽₂^{3k}`. -/
@[expose] noncomputable def coveringDist (k ℓ : ℕ) (hℓ : ℓ ≤ 3 * k) :
    PMF (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
  let _ := Classical.propDecidable
  have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) := nonempty_grassmannVertex_f2 hℓ
  uniformOfFintype (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ)

/-- Uniform-PMF formula for `coveringDist`. -/
theorem coveringDist_eq_uniform (k ℓ : ℕ) (hℓ : ℓ ≤ 3 * k)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ)] :
    have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) := nonempty_grassmannVertex_f2 hℓ
    coveringDist k ℓ hℓ = uniformOfFintype (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) := by
  ext L
  simp only [coveringDist, uniformOfFintype_apply, Fintype.card_eq_nat_card]

/-- **Definition 4.5 (`ℒ'`)**: sample `mask ~ coveringMaskDist k β`, then sample a uniformly
random `ℓ`-dimensional subspace of `maskSubspace mask ≤ 𝔽₂^{3k}`. -/
@[expose] noncomputable def coveringDist' (k ℓ : ℕ) (hℓ : ℓ ≤ k)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    PMF (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
  let _ := Classical.propDecidable
  (coveringMaskDist k β hβ0 hβ1).bind fun mask =>
    have : Nonempty {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L.1 ≤ maskSubspace mask} :=
      nonempty_subspace_le_maskSubspace hℓ mask
    (uniformOfFintype
      {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L.1 ≤ maskSubspace mask}).map Subtype.val

/-- Bind formula for `coveringDist'`. -/
theorem coveringDist'_eq_bind (k ℓ : ℕ) (hℓ : ℓ ≤ k) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    [∀ mask, Fintype {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L.1 ≤ maskSubspace mask}] :
    coveringDist' k ℓ hℓ β hβ0 hβ1 =
      (coveringMaskDist k β hβ0 hβ1).bind fun mask =>
        have : Nonempty
            {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L.1 ≤ maskSubspace mask} :=
          nonempty_subspace_le_maskSubspace hℓ mask
        (uniformOfFintype
          {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
            L.1 ≤ maskSubspace mask}).map Subtype.val := by
  unfold coveringDist'
  dsimp only
  congr 1
  funext mask
  congr 1
  ext L
  simp only [uniformOfFintype_apply, Fintype.card_eq_nat_card]

/-! ### Basic `k = 1` distributions `𝒮, 𝒮'` and exact Hellinger bound (`≤ β^2 * (2^ℓ)^2`) -/

/-- Basic distribution `𝒮` on `(Fin 3 → Fin ℓ → ZMod 2)`: three uniform independent vectors in
`𝔽₂^ℓ`. -/
noncomputable def coveringBasicUnif (ℓ : ℕ) : PMF (Fin 3 → Fin ℓ → ZMod 2) :=
  uniformOfFintype (Fin 3 → Fin ℓ → ZMod 2)

/-- Basic distribution `𝒮'` on `(Fin 3 → Fin ℓ → ZMod 2)` (§8): with probability `1 - β` uniform
on all 3 coordinates, and with probability `β / 3` uniform on coordinate `r` and `0` elsewhere. -/
noncomputable def coveringBasicSmooth (ℓ : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    PMF (Fin 3 → Fin ℓ → ZMod 2) :=
  (coveringMaskSingle β hβ0 hβ1).bind fun m =>
    match m with
    | none => uniformOfFintype (Fin 3 → Fin ℓ → ZMod 2)
    | some r => (uniformOfFintype (Fin ℓ → ZMod 2)).map fun v pos => if pos = r then v else 0

/-- Elementary square-root lower bound: `1 + t / 2 - t ^ 2 / 2 ≤ √(1 + t)` for `-1 ≤ t ≤ 1`. -/
private theorem one_add_half_sub_half_sq_le_sqrt {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    1 + t / 2 - t ^ 2 / 2 ≤ Real.sqrt (1 + t) := by
  have hnn : 0 ≤ 1 + t / 2 - t ^ 2 / 2 := by nlinarith
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have hfact : (1 + t) - (1 + t / 2 - t ^ 2 / 2) ^ 2 = (t ^ 2 / 4) * ((3 - t) * (1 + t)) := by ring
  have hpos : 0 ≤ (t ^ 2 / 4) * ((3 - t) * (1 + t)) :=
    mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  linarith

/-- **Section 8 Hellinger bound**: `h²(𝒮, 𝒮') ≤ β ^ 2 * (2 ^ ℓ) ^ 2` for `β ∈ [0, 1]`. -/
theorem hellingerSq_coveringBasic_le (ℓ : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    hellingerSq (coveringBasicUnif ℓ) (coveringBasicSmooth ℓ β hβ0 hβ1) ≤
      β ^ 2 * ((2 : ℝ) ^ ℓ) ^ 2 := by
  classical
  set N : ℝ := (2 : ℝ) ^ ℓ
  have hN_pos : 0 < N := by positivity
  have hN_ge1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hcardS : (Fintype.card (Fin ℓ → ZMod 2) : ℝ) = N := by
    simp [N, Fintype.card_pi, ZMod.card]
  have hcard3 : (Fintype.card (Fin 3 → Fin ℓ → ZMod 2) : ℝ) = N ^ 3 := by
    simp [N, Fintype.card_pi, ZMod.card]
  have hS_val (x : Fin 3 → Fin ℓ → ZMod 2) :
      (coveringBasicUnif ℓ x).toReal = 1 / N ^ 3 := by
    rw [coveringBasicUnif, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hcard3, one_div]
  have hS'_val (x : Fin 3 → Fin ℓ → ZMod 2) :
      (coveringBasicSmooth ℓ β hβ0 hβ1 x).toReal =
        (1 - β) / N ^ 3 + (β / (3 * N)) *
          ((Finset.univ.filter fun r : Fin 3 => ∀ pos : Fin 3, pos ≠ r → x pos = 0).card : ℝ) := by
    rw [coveringBasicSmooth, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_option]
    rw [coveringMaskSingle_none hβ0 hβ1, uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hcard3, ← div_eq_mul_inv]
    congr 1
    have hterm (r : Fin 3) :
        (coveringMaskSingle β hβ0 hβ1 (some r)).toReal *
          (((uniformOfFintype (Fin ℓ →
            ZMod 2)).map fun v pos => if pos = r then v else 0) x).toReal =
          if (∀ pos : Fin 3, pos ≠ r → x pos = 0) then β / (3 * N) else 0 := by
      rw [coveringMaskSingle_some hβ0 hβ1 r, PMF.map_apply, tsum_fintype]
      by_cases hx : ∀ pos : Fin 3, pos ≠ r → x pos = 0
      · rw [ite_eq_left hx]
        have hsum : (∑ b : Fin ℓ → ZMod 2,
            if x = fun pos => if pos = r then b else 0 then uniformOfFintype _ b else 0) =
            (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_eq_single (x r)]
          · have heq : x = fun pos => if pos = r then x r else 0 := by
              funext pos; split_ifs with h
              · rw [h]
              · exact hx pos h
            rw [ite_eq_left heq, uniformOfFintype_apply]
          · intro v _ hne; rw [ite_eq_right]; intro h
            exact hne (by simpa using congrFun h.symm r)
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (β / 3) * ((Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞)⁻¹).toReal
        · congr 1; congr 1; convert hsum
        · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardS]; ring
      · rw [ite_eq_right hx]
        have hsum : (∑ b : Fin ℓ → ZMod 2,
            if x = fun pos => if pos = r then b else 0 then uniformOfFintype _ b else 0) = 0 := by
          apply Finset.sum_eq_zero; intro v _
          rw [ite_eq_right]; intro h; apply hx; intro pos hne
          simpa [hne] using congrFun h pos
        trans (β / 3) * (0 : ℝ≥0∞).toReal
        · congr 1; congr 1; convert hsum
        · rw [ENNReal.toReal_zero, mul_zero]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  -- Split into Case 1 (`1 ≤ β * N^2`) and Case 2 (`β * N^2 < 1`)!
  by_cases hbig : 1 ≤ β * N ^ 2
  · -- Case 1: `𝒮'(x) ≥ (1 - β) * 𝒮(x)` everywhere, so `BC ≥ √(1 - β) ≥ 1 - β` and `h² ≤ β ≤ β²N²`.
    rw [Cslib.Probability.PMF.hellingerSq_eq_one_sub_bhattacharyya,
      Cslib.Probability.PMF.bhattacharyya_eq_sum]
    have hbc_ge : 1 - β ≤ ∑ x : Fin 3 → Fin ℓ → ZMod 2,
        Real.sqrt ((coveringBasicUnif ℓ x).toReal * (coveringBasicSmooth ℓ β hβ0 hβ1 x).toReal)
          := by
      have hterm (x : Fin 3 → Fin ℓ → ZMod 2) :
          (1 - β) / N ^ 3 ≤ Real.sqrt ((coveringBasicUnif ℓ x).toReal *
            (coveringBasicSmooth ℓ β hβ0 hβ1 x).toReal) := by
        rw [hS_val, hS'_val]
        have hnonneg : 0 ≤ (β / (3 * N)) *
            ((Finset.univ.filter fun r : Fin 3 => ∀ pos : Fin 3, pos ≠ r → x pos = 0).card : ℝ) :=
          by positivity
        have hge : (1 - β) / N ^ 3 ≤ (1 - β) / N ^ 3 + (β / (3 * N)) *
            ((Finset.univ.filter fun r : Fin 3 => ∀ pos : Fin 3, pos ≠ r → x pos = 0).card : ℝ) :=
          by linarith
        have hsq : ((1 - β) / N ^ 3) ^ 2 ≤ (1 / N ^ 3) * ((1 - β) / N ^ 3) := by
          have h1 : (1 - β) ^ 2 ≤ 1 - β := by nlinarith
          have h2 : (1 / N ^ 3) ^ 2 = (1 / N ^ 3) * (1 / N ^ 3) := sq _
          have hN6 : 0 ≤ (1 / N ^ 3) ^ 2 := by positivity
          calc ((1 - β) / N ^ 3) ^ 2 = (1 - β) ^ 2 * (1 / N ^ 3) ^ 2 := by ring
            _ ≤ (1 - β) * (1 / N ^ 3) ^ 2 := mul_le_mul_of_nonneg_right h1 hN6
            _ = (1 / N ^ 3) * ((1 - β) / N ^ 3) := by ring
        calc (1 - β) / N ^ 3 = Real.sqrt (((1 - β) / N ^ 3) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((1 / N ^ 3) * ((1 - β) / N ^ 3)) := Real.sqrt_le_sqrt hsq
          _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hge (by positivity))
      calc 1 - β = ∑ _x : Fin 3 → Fin ℓ → ZMod 2, (1 - β) / N ^ 3 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard3]; field_simp
        _ ≤ _ := Finset.sum_le_sum fun x _ => hterm x
    have hβ_le : β ≤ β ^ 2 * N ^ 2 := by nlinarith
    linarith
  · -- Case 2: `β * N^2 < 1`, so `t(x) ∈ [-1, 1]` everywhere and `1 + t/2 - t^2/2 ≤ √(1 + t)`!
    push Not at hbig
    rw [Cslib.Probability.PMF.hellingerSq_eq_one_sub_bhattacharyya,
      Cslib.Probability.PMF.bhattacharyya_eq_sum]
    let c (x : Fin 3 → Fin ℓ → ZMod 2) : ℕ :=
      (Finset.univ.filter fun r : Fin 3 => ∀ pos : Fin 3, pos ≠ r → x pos = 0).card
    let t (x : Fin 3 → Fin ℓ → ZMod 2) : ℝ := β * (N ^ 2 / 3 * (c x : ℝ) - 1)
    have hS'_eq_t (x : Fin 3 → Fin ℓ → ZMod 2) :
        (coveringBasicSmooth ℓ β hβ0 hβ1 x).toReal = (1 / N ^ 3) * (1 + t x) := by
      rw [hS'_val]; dsimp only [t, c]; field_simp; ring
    have hc_le3 (x : Fin 3 → Fin ℓ → ZMod 2) : c x ≤ 3 :=
      (Finset.card_le_univ _).trans (by simp)
    have ht_bounds (x : Fin 3 → Fin ℓ → ZMod 2) : -1 ≤ t x ∧ t x ≤ 1 := by
      have hc0 : (0 : ℝ) ≤ c x := Nat.cast_nonneg _
      have hc3 : (c x : ℝ) ≤ 3 := by exact_mod_cast hc_le3 x
      dsimp only [t]
      have h1 : 0 ≤ β * (N ^ 2 / 3 * (c x : ℝ)) := by positivity
      have h2 : β * (N ^ 2 / 3 * (c x : ℝ)) ≤ β * N ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg N]) hβ0
      constructor <;> linarith
    have hbc_ge :
        ∑ x : Fin 3 → Fin ℓ → ZMod 2, (1 / N ^ 3) * (1 + t x / 2 - t x ^ 2 / 2) ≤
        ∑ x : Fin 3 → Fin ℓ → ZMod 2,
          Real.sqrt ((coveringBasicUnif ℓ x).toReal * (coveringBasicSmooth ℓ β hβ0 hβ1 x).toReal)
            := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hS_val, hS'_eq_t, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (one_add_half_sub_half_sq_le_sqrt (ht_bounds x).1 (ht_bounds x).2) (by positivity)
    -- `∑ (1 / N^3) * t x = ∑ (𝒮'(x) - 𝒮(x)) = 1 - 1 = 0`!
    have hsum_t : ∑ x : Fin 3 → Fin ℓ → ZMod 2, (1 / N ^ 3) * t x = 0 := by
      have h1 : ∀ x, (1 / N ^ 3) * t x =
          (coveringBasicSmooth ℓ β hβ0 hβ1 x).toReal - (coveringBasicUnif ℓ x).toReal := fun x => by
        rw [hS_val, hS'_eq_t]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal, sub_self]
    -- Compute `∑ c x` and `∑ (c x)^2` explicitly by indicator expansion (`c x = ∑ r, 1_{x_{-r} =
    -- 0}`)!
    let ind (r : Fin 3) (x : Fin 3 → Fin ℓ → ZMod 2) : ℝ :=
      if ∀ pos : Fin 3, pos ≠ r → x pos = 0 then 1 else 0
    have hc_eq (x : Fin 3 → Fin ℓ → ZMod 2) : (c x : ℝ) = ∑ r : Fin 3, ind r x := by
      simp only [c, ind, Finset.sum_boole]
    have hind_sum (r : Fin 3) : ∑ x : Fin 3 → Fin ℓ → ZMod 2, ind r x = N := by
      have hfilt : (Finset.univ.filter fun x : Fin 3 → Fin ℓ → ZMod 2 =>
          ∀ pos : Fin 3, pos ≠ r → x pos = 0).card = Fintype.card (Fin ℓ → ZMod 2) := by
        refine Finset.card_bij (fun x _ => x r) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro x hx y hy hxy
          funext pos; by_cases h : pos = r
          · rw [h, hxy]
          · rw [(Finset.mem_filter.1 hx).2 pos h, (Finset.mem_filter.1 hy).2 pos h]
        · intro v _
          refine ⟨fun pos => if pos = r then v else 0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            fun pos hne => by simp [hne]⟩, by simp⟩
      simp only [ind, Finset.sum_boole, hfilt, hcardS]
    have hind_mul_sum (r₁ r₂ : Fin 3) :
        ∑ x : Fin 3 → Fin ℓ → ZMod 2, ind r₁ x * ind r₂ x = if r₁ = r₂ then N else 1 := by
      by_cases hr : r₁ = r₂
      · subst hr
        have hsq : ∀ x, ind r₁ x * ind r₁ x = ind r₁ x := fun x => by
          dsimp only [ind]; split_ifs <;> ring
        simp_rw [hsq]
        simp only [↓reduceIte]
        exact hind_sum r₁
      · rw [ite_eq_right hr]
        rw [Finset.sum_eq_single (0 : Fin 3 → Fin ℓ → ZMod 2)]
        · simp [ind]
        · intro x _ hne
          have h0 : ¬ ((∀ pos, pos ≠ r₁ → x pos = 0) ∧ (∀ pos, pos ≠ r₂ → x pos = 0)) := by
            rintro ⟨h1, h2⟩; apply hne; funext pos
            by_cases hp : pos = r₁
            · exact h2 pos (hp ▸ hr)
            · exact h1 pos hp
          dsimp only [ind]; split_ifs with a b
          · exact absurd ⟨a, b⟩ h0
          · ring
          · ring
          · ring
        · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_c : ∑ x : Fin 3 → Fin ℓ → ZMod 2, (c x : ℝ) = 3 * N := by
      simp_rw [hc_eq]
      rw [Finset.sum_comm]
      simp_rw [hind_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsum_c2 : ∑ x : Fin 3 → Fin ℓ → ZMod 2, (c x : ℝ) ^ 2 = 3 * N + 6 := by
      simp_rw [hc_eq, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : ∀ r₁ : Fin 3,
          ∑ x : Fin 3 → Fin ℓ → ZMod 2, ∑ r₂ : Fin 3, ind r₁ x * ind r₂ x =
            ∑ r₂ : Fin 3, if r₁ = r₂ then N else 1 := fun r₁ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r₂ _ => hind_mul_sum r₁ r₂
      simp_rw [hswap]
      simp [Fin.sum_univ_three]; ring
    have hsum_t2 : ∑ x : Fin 3 → Fin ℓ → ZMod 2, (1 / N ^ 3) * t x ^ 2 =
        β ^ 2 * (N ^ 2 / 3 + 2 * N / 3 - 1) := by
      have hexp : ∀ x, (1 / N ^ 3) * t x ^ 2 =
          (β ^ 2 / N ^ 3) * ((N ^ 4 / 9) * (c x : ℝ) ^ 2 - (2 * N ^ 2 / 3) * (c x : ℝ) + 1) :=
        fun x => by dsimp only [t]; ring
      simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum_c2, hsum_c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard3]
      field_simp; ring
    have h1_sum : ∑ x : Fin 3 → Fin ℓ → ZMod 2, (1 / N ^ 3) * (1 + t x / 2 - t x ^ 2 / 2) =
        1 - (1 / 2) * (∑ x, (1 / N ^ 3) * t x ^ 2) := by
      have hsplit : ∀ x, (1 / N ^ 3) * (1 + t x / 2 - t x ^ 2 / 2) =
          (1 / N ^ 3) + (1 / 2) * ((1 / N ^ 3) * t x) - (1 / 2) * ((1 / N ^ 3) * t x ^ 2) :=
        fun x => by ring
      rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ _x : Fin 3 → Fin ℓ → ZMod 2, (1 / N ^ 3)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard3]; field_simp
      have h2 : (∑ x : Fin 3 → Fin ℓ → ZMod 2, (1 / 2) * ((1 / N ^ 3) * t x)) = 0 := by
        rw [← Finset.mul_sum, hsum_t, mul_zero]
      have h3 : (∑ x : Fin 3 → Fin ℓ → ZMod 2, (1 / 2) * ((1 / N ^ 3) * t x ^ 2)) =
          (1 / 2) * ∑ x, (1 / N ^ 3) * t x ^ 2 := (Finset.mul_sum ..).symm
      rw [h1, h2, h3, add_zero]
    have hquad : (1 / 2) * (N ^ 2 / 3 + 2 * N / 3 - 1) ≤ N ^ 2 := by nlinarith
    have hfinal : (1 / 2) * (β ^ 2 * (N ^ 2 / 3 + 2 * N / 3 - 1)) ≤ β ^ 2 * N ^ 2 := by
      have : 0 ≤ β ^ 2 := sq_nonneg β
      nlinarith
    linarith

/-! ### Tuple-level distributions `𝒟, 𝒟'` and bulk-regime Lemma 4.6 -/

/-- Equivalence between `k`-tuples of `(3 × ℓ)` blocks and `ℓ`-tuples of vectors in `𝔽₂^{3k}`. -/
def blockToTupleEquiv (k ℓ : ℕ) : (Fin k → Fin 3 → Fin ℓ → ZMod 2) ≃ (Fin ℓ → F2Vec (3 * k)) where
  toFun M j idx :=
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)
    M p.1 p.2 j
  invFun v i r j := v j (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r)))
  left_inv M := by
    funext i r j
    simp
  right_inv v := by
    funext j idx
    change v j (Fin.cast (Nat.mul_comm k 3)
      (finProdFinEquiv (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)))) = v j idx
    rw [Equiv.apply_symm_apply]
    simp

/-- `𝒟`: `ℓ` uniformly random independent vectors in `𝔽₂^{3k}`. -/
@[expose] noncomputable def coveringTupleDist (k ℓ : ℕ) : PMF (Fin ℓ → F2Vec (3 * k)) :=
  uniformOfFintype (Fin ℓ → F2Vec (3 * k))

/-- Uniform-PMF formula for `coveringTupleDist`. -/
theorem coveringTupleDist_eq_uniform (k ℓ : ℕ) :
    coveringTupleDist k ℓ = uniformOfFintype (Fin ℓ → F2Vec (3 * k)) := rfl

/-- `𝒟'`: sample `mask ~ coveringMaskDist k β`, then sample `ℓ` uniform independent vectors in
`maskSubspace mask`. -/
@[expose] noncomputable def coveringTupleDist' (k ℓ : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    PMF (Fin ℓ → F2Vec (3 * k)) :=
  (coveringMaskDist k β hβ0 hβ1).bind fun mask =>
    (@uniformOfFintype (Fin ℓ → maskSubspace mask)
      (@Pi.instFintype (Fin ℓ) (fun _ => maskSubspace mask) inferInstance inferInstance
        (fun _ => @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) inferInstance))
      inferInstance).map fun v j => (v j).1

private theorem coveringTupleDist_eq_map_iid (k ℓ : ℕ) :
    coveringTupleDist k ℓ = (iid (coveringBasicUnif ℓ) k).map (blockToTupleEquiv k ℓ) := by
  classical
  ext v
  rw [coveringTupleDist, uniformOfFintype_apply, PMF.map_apply, tsum_fintype,
    Finset.sum_eq_single ((blockToTupleEquiv k ℓ).symm v)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, Cslib.Probability.PMF.iid_apply,
      coveringBasicUnif, uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hcard : Fintype.card (Fin ℓ → F2Vec (3 * k)) =
        (Fintype.card (Fin 3 → Fin ℓ → ZMod 2)) ^ k := by
      have heq := Fintype.card_congr (blockToTupleEquiv k ℓ)
      rw [← heq, Fintype.card_fun, Fintype.card_fin]
    rw [hcard, Nat.cast_pow, ENNReal.inv_pow]
  · intro M _ hne; rw [ite_eq_right]; intro h
    exact hne ((blockToTupleEquiv k ℓ).symm_apply_eq.2 h).symm
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem coveringTupleDist'_eq_map_iid (k ℓ : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    coveringTupleDist' k ℓ β hβ0 hβ1 =
      (iid (coveringBasicSmooth ℓ β hβ0 hβ1) k).map (blockToTupleEquiv k ℓ) := by
  classical
  ext v
  rw [coveringTupleDist', PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  rw [Finset.sum_eq_single ((blockToTupleEquiv k ℓ).symm v)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, Cslib.Probability.PMF.iid_apply]
    -- Expand `∏ i, (coveringBasicSmooth ℓ β) (M i)` as a sum over `mask : Fin k → Option (Fin 3)`!
    set M := (blockToTupleEquiv k ℓ).symm v
    have hprod_expand :
        ∏ i : Fin k, coveringBasicSmooth ℓ β hβ0 hβ1 (M i) =
        ∑ mask : Fin k → Option (Fin 3),
          (coveringMaskDist k β hβ0 hβ1 mask) *
            ∏ i : Fin k, (match mask i with
              | none => uniformOfFintype (Fin 3 → Fin ℓ → ZMod 2)
              | some r => (uniformOfFintype (Fin ℓ → ZMod 2)).map
                  fun u pos => if pos = r then u else 0) (M i) := by
      simp only [coveringBasicSmooth, PMF.bind_apply, tsum_fintype, coveringMaskDist,
        Cslib.Probability.PMF.iid_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun mask _ => ?_
      rw [Finset.prod_mul_distrib]
    rw [hprod_expand]
    refine Finset.sum_congr rfl fun mask _ => ?_
    congr 1
    -- Both sides equal `(2 ^ (ℓ * dim(maskSubspace mask)))⁻¹` if `∀ j, v j ∈ maskSubspace mask`,
    -- else `0`!
    by_cases hv : ∀ j : Fin ℓ, v j ∈ maskSubspace mask
    · have hlhs : ((uniformOfFintype (Fin ℓ → maskSubspace mask)).map fun u j => (u j).1) v =
          (Fintype.card (Fin ℓ → maskSubspace mask) : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun j => ⟨v j, hv j⟩)]
        · simp [uniformOfFintype_apply]
        · intro u _ hne; rw [ite_eq_right]; intro h; apply hne
          funext j; exact Subtype.ext (congrFun h.symm j)
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrhs :
          ∏ i : Fin k, (match mask i with
            | none => uniformOfFintype (Fin 3 → Fin ℓ → ZMod 2)
            | some r => (uniformOfFintype (Fin ℓ → ZMod 2)).map
                fun u pos => if pos = r then u else 0) (M i) =
          (Fintype.card (Fin ℓ → maskSubspace mask) : ℝ≥0∞)⁻¹ := by
        have hfac (i : Fin k) :
            (match mask i with
              | none => uniformOfFintype (Fin 3 → Fin ℓ → ZMod 2)
              | some r => (uniformOfFintype (Fin ℓ → ZMod 2)).map
                  fun u pos => if pos = r then u else 0) (M i) =
            ((2 : ℝ≥0∞) ^ (ℓ * (if (mask i).isNone then 3 else 1)))⁻¹ := by
          cases hm : mask i with
          | none =>
            simp [uniformOfFintype_apply, Fintype.card_pi, ZMod.card, pow_mul]
          | some r =>
            simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, mul_one,
              PMF.map_apply, tsum_fintype]
            rw [Finset.sum_eq_single (M i r)]
            · have heq : M i = fun pos => if pos = r then M i r else 0 := by
                funext pos j
                by_cases hp : pos = r
                · simp [hp]
                · simp only [hp, ↓reduceIte, Pi.zero_apply]
                  have hfalse : maskKeeps mask (Fin.cast (Nat.mul_comm k 3)
                      (finProdFinEquiv (i, pos))) = false := by
                    simp [maskKeeps, hm, hp]
                  exact hv j _ hfalse
              rw [ite_eq_left heq, uniformOfFintype_apply]
              simp [Fintype.card_pi, ZMod.card]
            · intro u _ hne; rw [ite_eq_right]; intro h
              exact hne (by simpa using congrFun h.symm r)
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.prod_congr rfl (fun i _ => hfac i)]
        have hprod_pow : ∀ s : Finset (Fin k),
            ∏ i ∈ s, ((2 : ℝ≥0∞) ^ (ℓ * if (mask i).isNone then 3 else 1))⁻¹ =
              ((2 : ℝ≥0∞) ^ ∑ i ∈ s, (ℓ * if (mask i).isNone then 3 else 1))⁻¹ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add,
              ENNReal.mul_inv (Or.inl (by positivity))
                (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
        rw [hprod_pow]
        congr 1
        have hcard_eq : Fintype.card (Fin ℓ → maskSubspace mask) =
            2 ^ (ℓ * Module.finrank (ZMod 2) (maskSubspace mask)) := by
          rw [Fintype.card_fun, Fintype.card_fin,
            Module.card_eq_pow_finrank (K := ZMod 2) (V := maskSubspace mask), ZMod.card, ← pow_mul,
            mul_comm]
        have hdim_sum : Module.finrank (ZMod 2) (maskSubspace mask) =
            ∑ i : Fin k, if (mask i).isNone then 3 else 1 := by
          rw [finrank_maskSubspace]
          let e : Fin k × Fin 3 ≃ Fin (3 * k) :=
            finProdFinEquiv.trans (finCongr (Nat.mul_comm k 3))
          rw [← Finset.card_map e.symm.toEmbedding]
          have himg : (Finset.univ.filter fun idx : Fin (3 * k) => maskKeeps mask idx = true).map
              e.symm.toEmbedding = Finset.univ.filter fun p : Fin k × Fin 3 =>
                (match mask p.1 with | none => true | some r => decide (p.2 = r)) = true := by
            ext ⟨i, r⟩
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨a, ha, h⟩
              have hae : a = e (i, r) := by rw [← h, Equiv.apply_symm_apply]
              subst hae
              simpa [maskKeeps, e] using ha
            · intro h
              refine ⟨e (i, r), ?_, e.symm_apply_apply (i, r)⟩
              simpa [maskKeeps, e] using h
          rw [himg]
          have hcard_prod : (Finset.univ.filter fun p : Fin k × Fin 3 =>
              (match mask p.1 with | none => true | some r => decide (p.2 = r)) = true).card =
              ∑ i : Fin k, (Finset.univ.filter fun r : Fin 3 =>
                (match mask i with | none => true | some r₀ => decide (r = r₀)) = true).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
            · intro ⟨i, r⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                hp⟩⟩
            · intro ⟨i₁, r₁⟩ _ ⟨i₂, r₂⟩ _ h; cases h; rfl
            · intro ⟨i, r⟩ h; obtain ⟨_, hr⟩ := Finset.mem_sigma.1 h
              exact ⟨(i, r), Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2⟩,
                rfl⟩
          rw [hcard_prod]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases hm : mask i with
          | none => simp
          | some r₀ => simp [Finset.filter_eq']
        rw [hcard_eq, hdim_sum, Finset.mul_sum]; push_cast; rfl
      rw [hlhs, hrhs]
    · -- Some `v j ∉ maskSubspace mask`: both sides are `0`!
      push Not at hv
      obtain ⟨j₀, hj₀⟩ := hv
      have hlhs : ((uniformOfFintype (Fin ℓ →
        maskSubspace mask)).map fun u j => (u j).1) v = 0 := by
        rw [PMF.map_apply, tsum_fintype]; apply Finset.sum_eq_zero; intro u _
        rw [ite_eq_right]; intro h; apply hj₀
        have : v j₀ = (u j₀).1 := congrFun h j₀
        rw [this]; exact (u j₀).2
      have hbad : ∃ (i : Fin k) (r pos : Fin 3), mask i = some r ∧ pos ≠ r ∧ M i pos j₀ ≠ 0 := by
        simp only [maskSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, not_forall] at hj₀
        obtain ⟨idx, hfalse, hnz⟩ := hj₀
        set p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx) with hp
        have hmk : maskKeeps mask idx =
            match mask p.1 with | none => true | some r => decide (p.2 = r) := rfl
        rw [hmk] at hfalse
        cases hm : mask p.1 with
        | none => rw [hm] at hfalse; exact Bool.noConfusion hfalse
        | some r =>
          rw [hm] at hfalse
          have hne : p.2 ≠ r := by simpa [decide_eq_false_iff_not] using hfalse
          refine ⟨p.1, r, p.2, hm, hne, ?_⟩
          change v j₀ (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (p.1, p.2))) ≠ 0
          rw [Prod.mk.eta, hp, Equiv.apply_symm_apply]
          simpa using hnz
      obtain ⟨i₀, r₀, pos₀, hm₀, hne₀, hnz₀⟩ := hbad
      have hrhs :
          ∏ i : Fin k, (match mask i with
            | none => uniformOfFintype (Fin 3 → Fin ℓ → ZMod 2)
            | some r => (uniformOfFintype (Fin ℓ → ZMod 2)).map
                fun u pos => if pos = r then u else 0) (M i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [hm₀, PMF.map_apply, tsum_fintype]
        apply Finset.sum_eq_zero; intro u _
        rw [ite_eq_right]; intro h
        have := congrFun (congrFun h pos₀) j₀
        exact hnz₀ (by simpa [hne₀] using this)
      rw [hlhs, hrhs]
  · intro M _ hne; rw [ite_eq_right]; intro h
    exact hne ((blockToTupleEquiv k ℓ).symm_apply_eq.2 h).symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Section 8 tuple-level TV bound**: `dist 𝒟 𝒟' ≤ √2 * β * √k * 2 ^ ℓ`. -/
theorem dist_coveringTupleDist_le (k ℓ : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    dist (coveringTupleDist k ℓ) (coveringTupleDist' k ℓ β hβ0 hβ1) ≤
      Real.sqrt 2 * β * Real.sqrt k * (2 : ℝ) ^ ℓ := by
  rw [coveringTupleDist_eq_map_iid, coveringTupleDist'_eq_map_iid]
  calc _ ≤ dist (iid (coveringBasicUnif ℓ) k) (iid (coveringBasicSmooth ℓ β hβ0 hβ1) k) :=
        dist_map_le _ _ _
    _ ≤ Real.sqrt (2 * k) * hellingerDist (coveringBasicUnif ℓ) (coveringBasicSmooth ℓ β hβ0 hβ1) :=
        dist_iid_le_sqrt_two_mul_nat_mul_hellingerDist _ _ k
    _ ≤ Real.sqrt (2 * k) * (β * (2 : ℝ) ^ ℓ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        rw [Cslib.Probability.PMF.hellingerDist_eq_sqrt_hellingerSq]
        calc Real.sqrt (hellingerSq _ _) ≤ Real.sqrt (β ^ 2 * ((2 : ℝ) ^ ℓ) ^ 2) :=
              Real.sqrt_le_sqrt (hellingerSq_coveringBasic_le ℓ hβ0 hβ1)
          _ = Real.sqrt ((β * (2 : ℝ) ^ ℓ) ^ 2) := by ring_nf
          _ = β * (2 : ℝ) ^ ℓ := Real.sqrt_sq (by positivity)
    _ = Real.sqrt 2 * β * Real.sqrt k * (2 : ℝ) ^ ℓ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Conditioning uniform `ℓ`-tuples in a subspace `W` (`dim W ≥ ℓ`) on linear independence and
taking `span` produces the uniform distribution over `ℓ`-subspaces of `W`. -/
theorem uniform_subspace_eq_map_filter {n ℓ : ℕ}
    (W : Submodule (ZMod 2) (F2Vec n)) (hℓW : ℓ ≤ Module.finrank (ZMod 2) W)
    [Fintype {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L.1 ≤ W}]
    [Fintype W]
    [DecidablePred fun v : Fin ℓ → W => LinearIndependent (ZMod 2) (fun j => (v j).1)] :
    have : Nonempty {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L.1 ≤ W} := by
      let b := Module.finBasis (ZMod 2) W
      let S : Submodule (ZMod 2) W :=
        Submodule.span (ZMod 2) (Set.range fun i : Fin ℓ => b ⟨i.1, lt_of_lt_of_le i.2 hℓW⟩)
      have hlin : LinearIndependent (ZMod 2) (fun i : Fin ℓ => b ⟨i.1, lt_of_lt_of_le i.2 hℓW⟩) :=
        b.linearIndependent.comp (fun i : Fin ℓ => ⟨i.1, lt_of_lt_of_le i.2 hℓW⟩)
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      exact ⟨⟨⟨S.map W.subtype, by
        rw [finrank_map_of_injective (Submodule.injective_subtype _),
          finrank_span_eq_card hlin, Fintype.card_fin]⟩, Submodule.map_subtype_le _ _⟩⟩
    have hLI : ∃ v ∈ {v : Fin ℓ → W | LinearIndependent (ZMod 2) (fun j => (v j).1)},
        v ∈ (uniformOfFintype (Fin ℓ → W)).support := by
      let b := Module.finBasis (ZMod 2) W
      refine ⟨fun i : Fin ℓ => b ⟨i.1, lt_of_lt_of_le i.2 hℓW⟩, ?_, by simp⟩
      have hlin : LinearIndependent (ZMod 2) (fun i : Fin ℓ => b ⟨i.1, lt_of_lt_of_le i.2 hℓW⟩) :=
        b.linearIndependent.comp (fun i : Fin ℓ => ⟨i.1, lt_of_lt_of_le i.2 hℓW⟩)
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      exact hlin.map' W.subtype (Submodule.ker_subtype W)
    ((uniformOfFintype {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L.1 ≤ W}).map Subtype.val) =
      ((uniformOfFintype (Fin ℓ → W)).filter
        {v : Fin ℓ → W | LinearIndependent (ZMod 2) (fun j => (v j).1)} hLI).map
        (fun v => if h : LinearIndependent (ZMod 2) (fun j => (v j).1) then
          (⟨Submodule.span (ZMod 2) (Set.range fun j => (v j).1),
            by rw [finrank_span_eq_card h, Fintype.card_fin]⟩ :
            GrassmannVertex (ZMod 2) (F2Vec n) ℓ)
          else (Classical.arbitrary
            {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L.1 ≤ W}).1) := by
  classical
  intro hne hLI
  -- Every `ℓ`-subspace `L ≤ W` has the exact same number `card(GL_ℓ(𝔽₂))` of ordered bases in `W`!
  ext L
  simp only [PMF.map_apply, tsum_fintype]
  by_cases hLW : L.1 ≤ W
  · have hlhs : ∑ a : {L' : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L'.1 ≤ W},
        (if L = a.1 then uniformOfFintype _ a else 0) =
        (Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L'.1 ≤ W} : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_eq_single ⟨L, hLW⟩]
      · simp [uniformOfFintype_apply]
      · intro a _ hne'; rw [ite_eq_right]; intro h; exact hne' (Subtype.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Compute RHS: `(card_bases L) / (card_LI W)`!
    let fibL : Finset (Fin ℓ → W) := Finset.univ.filter fun v =>
      LinearIndependent (ZMod 2) (fun j => (v j).1) ∧
        Submodule.span (ZMod 2) (Set.range fun j => (v j).1) = L.1
    let allLI : Finset (Fin ℓ → W) := Finset.univ.filter fun v =>
      LinearIndependent (ZMod 2) (fun j => (v j).1)
    have hfib_card : fibL.card = ∏ i ∈ Finset.range ℓ, (2 ^ ℓ - 2 ^ i) := by
      -- Bijection between `fibL` and ordered bases of `L.1` (using `card_linearIndependent_tuple`)!
      have hcard_L := card_linearIndependent_tuple (F := ZMod 2) (V := L.1) ℓ
      rw [ZMod.card, L.2] at hcard_L
      rw [← hcard_L]
      refine Finset.card_bij (fun v hv j =>
          (⟨(v j).1, by
            rw [← (Finset.mem_filter.1 hv).2.2]
            exact Submodule.subset_span (Set.mem_range_self j)⟩ : L.1)) ?_ ?_ ?_
      · intro v hv
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        exact LinearIndependent.of_comp L.1.subtype (Finset.mem_filter.1 hv).2.1
      · intro v₁ _ v₂ _ heq
        funext j; exact Subtype.ext (Subtype.mk.inj (congrFun heq j))
      · intro u hu
        have hlin_u : LinearIndependent (ZMod 2) u := (Finset.mem_filter.1 hu).2
        have hlin_amb : LinearIndependent (ZMod 2) (fun j => (u j).1) :=
          hlin_u.map' L.1.subtype (Submodule.ker_subtype L.1)
        have hspan_le : Submodule.span (ZMod 2) (Set.range fun j => (u j).1) ≤ L.1 :=
          Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (u j).2)
        have hspan_eq : Submodule.span (ZMod 2) (Set.range fun j => (u j).1) = L.1 :=
          Submodule.eq_of_le_of_finrank_eq hspan_le (by
            rw [finrank_span_eq_card hlin_amb, Fintype.card_fin, L.2])
        refine ⟨fun j => ⟨(u j).1, hLW (u j).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hlin_amb, hspan_eq⟩, funext fun j => Subtype.ext rfl⟩
    have hall_card : allLI.card =
        Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L'.1 ≤ W} *
          ∏ i ∈ Finset.range ℓ, (2 ^ ℓ - 2 ^ i) := by
      -- Double counting: partition `allLI` by `span`, or match `card_linearIndependent_tuple` with
      -- `card_grassmannVertex`!
      have hcard_W := card_linearIndependent_tuple (F := ZMod 2) (V := W) ℓ
      have hall_eq : allLI.card =
          (Finset.univ.filter fun v : Fin ℓ → W => LinearIndependent (ZMod 2) v).card := by
        congr 1; ext v; simp only [allLI, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => LinearIndependent.of_comp W.subtype h,
          fun h => h.map' W.subtype (Submodule.ker_subtype W)⟩
      have hsub_eq : Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L'.1 ≤ W} =
          Fintype.card (GrassmannVertex (ZMod 2) W ℓ) := by
        refine Fintype.card_congr
          { toFun := fun L' => ⟨L'.1.1.comap W.subtype, by
              have hmap : (L'.1.1.comap W.subtype).map W.subtype = L'.1.1 :=
                map_comap_subtype_eq_self L'.2
              rw [← finrank_map_of_injective (Submodule.injective_subtype W), hmap, L'.1.2]⟩
            invFun := fun K => ⟨⟨K.1.map W.subtype, by
              rw [finrank_map_of_injective (Submodule.injective_subtype W), K.2]⟩,
              Submodule.map_subtype_le _ _⟩
            left_inv := fun L' => Subtype.ext (Subtype.ext (map_comap_subtype_eq_self L'.2))
            right_inv := fun K => Subtype.ext (Submodule.comap_map_eq_of_injective
              (Submodule.injective_subtype W) K.1) }
      rw [hall_eq, hcard_W, hsub_eq, ZMod.card]
      have hgr := card_grassmannVertex (F := ZMod 2) (V := W) (ℓ := ℓ) hℓW
      rw [ZMod.card] at hgr
      have hprod_pos : 0 < ∏ i ∈ Finset.range ℓ, (2 ^ ℓ - 2 ^ i) :=
        Finset.prod_pos fun i hi => Nat.sub_pos_of_lt
          (Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.1 hi))
      have hqB : qBinom 2 (Module.finrank (ZMod 2) W) ℓ *
          ((∏ i ∈ Finset.range ℓ, (2 ^ ℓ - 2 ^ i) : ℕ) : ℝ) =
          ((∏ i ∈ Finset.range ℓ, (2 ^ Module.finrank (ZMod 2) W - 2 ^ i) : ℕ) : ℝ) := by
        simp only [qBinom_eq_prod, Nat.cast_ofNat, Finset.prod_div_distrib]
        have hrew (m : ℕ) (hℓm : ℓ ≤ m) :
            (∏ i ∈ Finset.range ℓ, ((2 : ℝ) ^ m - (2 : ℝ) ^ i)) =
              ((∏ i ∈ Finset.range ℓ, (2 ^ m - 2 ^ i) : ℕ) : ℝ) := by
          push_cast; refine Finset.prod_congr rfl fun i hi => ?_
          rw [Nat.cast_sub
            (Nat.pow_le_pow_right (by norm_num) (le_trans (Finset.mem_range.1 hi).le hℓm))]
          push_cast; rfl
        have hden : (∏ i ∈ Finset.range ℓ, ((2 : ℝ) ^ ℓ - (2 : ℝ) ^ i)) ≠ 0 := by
          rw [hrew ℓ le_rfl]; exact_mod_cast hprod_pos.ne'
        rw [← hrew ℓ le_rfl, ← hrew _ hℓW, div_mul_cancel₀ _ hden]
      have hreal : ((∏ i ∈ Finset.range ℓ, (2 ^ Module.finrank (ZMod 2) W - 2 ^ i) : ℕ) : ℝ) =
          ((Fintype.card (GrassmannVertex (ZMod 2) W ℓ) *
            ∏ i ∈ Finset.range ℓ, (2 ^ ℓ - 2 ^ i) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, hgr]; exact hqB.symm
      exact_mod_cast hreal
    -- Now evaluate the RHS sum!
    have hrhs_eq :
        ∑ v : Fin ℓ → W,
          (if L = (if h : LinearIndependent (ZMod 2) (fun j => (v j).1) then
              ⟨Submodule.span (ZMod 2) (Set.range fun j => (v j).1),
                by rw [finrank_span_eq_card h, Fintype.card_fin]⟩
            else
              (Classical.arbitrary {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L.1 ≤ W}).1)
          then ((uniformOfFintype (Fin ℓ → W)).filter _ hLI) v else 0) =
        (fibL.card : ℝ≥0∞) / (allLI.card : ℝ≥0∞) := by
      have hmass : (uniformOfFintype (Fin ℓ → W)).toOuterMeasure
          {v : Fin ℓ → W | LinearIndependent (ZMod 2) (fun j => (v j).1)} =
          (allLI.card : ℝ≥0∞) / (Fintype.card (Fin ℓ → W) : ℝ≥0∞) := by
        have hset : {v : Fin ℓ →
          W | LinearIndependent (ZMod 2) (fun j => (v j).1)} = (allLI : Set _) := by
          ext v; simp [allLI]
        rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
        simp [div_eq_mul_inv]
      have hterm (v : Fin ℓ → W) :
          (if L = (if h : LinearIndependent (ZMod 2) (fun j => (v j).1) then
              ⟨Submodule.span (ZMod 2) (Set.range fun j => (v j).1),
                by rw [finrank_span_eq_card h, Fintype.card_fin]⟩
            else
              (Classical.arbitrary {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L.1 ≤ W}).1)
            then ((uniformOfFintype (Fin ℓ → W)).filter _ hLI) v else 0) =
          if v ∈ fibL then (allLI.card : ℝ≥0∞)⁻¹ else 0 := by
        rw [pmf_filter_apply, hmass, uniformOfFintype_apply]
        by_cases hlin : LinearIndependent (ZMod 2) (fun j => (v j).1)
        · simp only [Set.mem_ofPred_eq, hlin, ↓reduceDIte, ↓reduceIte, fibL, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases hsp : Submodule.span (ZMod 2) (Set.range fun j => (v j).1) = L.1
          · have hL : L = ⟨Submodule.span (ZMod 2) (Set.range fun j => (v j).1),
                by rw [finrank_span_eq_card hlin, Fintype.card_fin]⟩ :=
              Subtype.ext hsp.symm
            rw [ite_eq_left hL, ite_eq_left hsp]
            have hW_ne0 : (Fintype.card (Fin ℓ → W) : ℝ≥0∞) ≠ 0 := by positivity
            have hW_ntop : (Fintype.card (Fin ℓ → W) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hW_ntop))
                (Or.inl (ENNReal.inv_ne_top.2 hW_ne0)),
              inv_inv, mul_right_comm, ENNReal.mul_inv_cancel hW_ne0 hW_ntop, one_mul]
          · have hL : L ≠ ⟨Submodule.span (ZMod 2) (Set.range fun j => (v j).1),
                by rw [finrank_span_eq_card hlin, Fintype.card_fin]⟩ :=
              fun h => hsp (congrArg Subtype.val h).symm
            rw [ite_eq_right hL, ite_eq_right hsp]
        · have hnf : v ∉ fibL := fun h => hlin (Finset.mem_filter.1 h).2.1
          simp [hlin, hnf]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_comm]
      simp
    trans (Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L'.1 ≤ W} : ℝ≥0∞)⁻¹
    · convert hlhs
    · symm
      trans (fibL.card : ℝ≥0∞) / (allLI.card : ℝ≥0∞)
      · convert hrhs_eq
      · rw [hfib_card, hall_card]
        have hp_pos : 0 < ∏ i ∈ Finset.range ℓ, (2 ^ ℓ - 2 ^ i) :=
          Finset.prod_pos fun i hi => Nat.sub_pos_of_lt
            (Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.1 hi))
        rw [Nat.cast_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 hne).ne'))
            (Or.inl (ENNReal.natCast_ne_top _)),
          mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hp_pos.ne') (ENNReal.natCast_ne_top _),
          mul_one]
  · -- `¬ (L.1 ≤ W)`: both sides are `0`!
    have hlhs : ∑ a : {L' : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L'.1 ≤ W},
        (if L = a.1 then uniformOfFintype _ a else 0) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      rw [ite_eq_right]; intro h; exact hLW (h ▸ a.2)
    have hrhs : ∑ v : Fin ℓ → W,
        (if L = (if h : LinearIndependent (ZMod 2) (fun j => (v j).1) then
            ⟨Submodule.span (ZMod 2) (Set.range fun j => (v j).1),
              by rw [finrank_span_eq_card h, Fintype.card_fin]⟩
          else
            (Classical.arbitrary {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // L.1 ≤ W}).1)
          then ((uniformOfFintype (Fin ℓ → W)).filter _ hLI) v else 0) = 0 := by
      apply Finset.sum_eq_zero; intro v _
      by_cases hlin : LinearIndependent (ZMod 2) (fun j => (v j).1)
      · rw [dite_eq_left hlin, ite_eq_right]; intro h
        apply hLW; rw [h]
        exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (v j).2)
      · simp only [pmf_filter_apply, Set.mem_ofPred_eq, hlin, ↓reduceIte, ite_self]
    trans (0 : ℝ≥0∞)
    · convert hlhs
    · symm; convert hrhs

/-! ### Tiny-`β` second-moment bound via exact Gaussian-binomial negative correlation -/

/-- Exact Gaussian-binomial negative correlation for codim-2 subspaces of `𝔽₂^{3k}`:
`[3k - 4 choose ℓ]_2 * [3k choose ℓ]_2 ≤ [3k - 2 choose ℓ]_2 ^ 2` whenever `ℓ + 4 ≤ 3k`. -/
theorem qBinom_codim2_neg_corr {k ℓ : ℕ} (h : ℓ + 4 ≤ 3 * k) :
    qBinom 2 (3 * k - 4) ℓ * qBinom 2 (3 * k) ℓ ≤ qBinom 2 (3 * k - 2) ℓ ^ 2 := by
  simp only [qBinom_eq_prod, Nat.cast_ofNat, Finset.prod_div_distrib]
  rw [div_mul_div_comm, div_pow, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
  · have hi' : i < ℓ := Finset.mem_range.1 hi
    have h1 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (3 * k - 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_nonneg (by linarith) (by linarith)
  · have hi' : i < ℓ := Finset.mem_range.1 hi
    set a : ℝ := (2 : ℝ) ^ (3 * k - 4)
    set b : ℝ := (2 : ℝ) ^ i
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have h1 : (2 : ℝ) ^ (3 * k - 2) = 4 * a := by
      have heq : 3 * k - 2 = (3 * k - 4) + 2 := by omega
      rw [heq, pow_add]; ring
    have h2 : (2 : ℝ) ^ (3 * k) = 16 * a := by
      have heq : 3 * k = (3 * k - 4) + 4 := by omega
      rw [heq, pow_add]; ring
    rw [h1, h2]
    nlinarith

/-- Lower bound on the probability that a random `ℓ`-subspace of `𝔽₂^{3k}` lies inside a fixed
codim-2 subspace (`2 ≤ k`, `ℓ ≤ k`): `[3k - 2 choose ℓ]_2 / [3k choose ℓ]_2 ≥ 2 ^ (-2 * ℓ - 1)`. -/
theorem qBinom_codim2_ratio_ge {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : ℓ ≤ k) :
    (1 : ℝ) / (2 * (4 : ℝ) ^ ℓ) ≤ qBinom 2 (3 * k - 2) ℓ / qBinom 2 (3 * k) ℓ := by
  simp only [qBinom_eq_prod, Nat.cast_ofNat, Finset.prod_div_distrib]
  have hden_pos : 0 < ∏ i ∈ Finset.range ℓ, ((2 : ℝ) ^ ℓ - (2 : ℝ) ^ i) :=
    Finset.prod_pos fun i hi => by
      have : (2 : ℝ) ^ i < (2 : ℝ) ^ ℓ := pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.1 hi)
      linarith
  rw [div_div_div_cancel_right₀ hden_pos.ne', ← Finset.prod_div_distrib]
  have hshift :
      ∏ i ∈ Finset.range ℓ, ((2 : ℝ) ^ (3 * k - 2) - (2 : ℝ) ^ i) /
          ((2 : ℝ) ^ (3 * k) - (2 : ℝ) ^ i) =
      ∏ i ∈ Finset.range ℓ, ((2 : ℝ) ^ (3 * k - 2 - i) - 1) /
          ((2 : ℝ) ^ (3 * k - i) - 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < ℓ := Finset.mem_range.1 hi
    have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have h1 : (2 : ℝ) ^ (3 * k - 2) = (2 : ℝ) ^ (3 * k - 2 - i) * (2 : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h2 : (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (3 * k - i) * (2 : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h1, h2]
    have hden1 : (2 : ℝ) ^ (3 * k - i) - 1 ≠ 0 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (3 * k - i) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hden2 : (2 : ℝ) ^ (3 * k - i) * (2 : ℝ) ^ i - (2 : ℝ) ^ i ≠ 0 := by
      have : (2 : ℝ) ^ (3 * k - i) * (2 : ℝ) ^ i - (2 : ℝ) ^ i =
          ((2 : ℝ) ^ (3 * k - i) - 1) * (2 : ℝ) ^ i := by ring
      rw [this]; exact mul_ne_zero hden1 h2i_pos.ne'
    field_simp [hden1, hden2]
  rw [hshift]
  have hterm (i : ℕ) (hi : i ∈ Finset.range ℓ) :
      (1 / 4 : ℝ) * (1 - (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ))) ≤
        ((2 : ℝ) ^ (3 * k - 2 - i) - 1) / ((2 : ℝ) ^ (3 * k - i) - 1) := by
    have hi' : i < ℓ := Finset.mem_range.1 hi
    set m : ℕ := 3 * k - 2 - i
    have hm : 3 ≤ m := by omega
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2m_ge : (8 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hnum : (2 : ℝ) ^ (3 * k - i) = 4 * (2 : ℝ) ^ m := by
      have : 3 * k - i = m + 2 := by omega
      rw [this, pow_add]; ring
    rw [hnum, zpow_neg, zpow_natCast, le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (2 : ℝ) ^ m - 1)]
    have hinv : (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ h2m_pos.ne'
    nlinarith [inv_pos.2 h2m_pos]
  have hprod_ge :
      ((1 / 4 : ℝ) ^ ℓ) * (∏ i ∈ Finset.range ℓ, (1 - (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ)))) ≤
        ∏ i ∈ Finset.range ℓ, ((2 : ℝ) ^ (3 * k - 2 - i) - 1) / ((2 : ℝ) ^ (3 * k - i) - 1) := by
    have h1 :
        ((1 / 4 : ℝ) ^ ℓ) * (∏ i ∈ Finset.range ℓ, (1 - (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ)))) =
        ∏ i ∈ Finset.range ℓ, (1 / 4 : ℝ) * (1 - (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [h1]
    refine Finset.prod_le_prod₀ (fun i hi => ?_) hterm
    have hi' : i < ℓ := Finset.mem_range.1 hi
    have hle : (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have hbern_prod :
      (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range ℓ, (1 - (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ))) := by
    -- `∏ (1 - a_i) ≥ 1 - ∑ a_i` and `∑ a_i ≤ ℓ * 2^{-(2k - 1)} ≤ 1/2`!
    have hprod_sub : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
        (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) → 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
      intro s a ha
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.prod_insert hx]
        have hax := ha x (Finset.mem_insert_self _ _)
        have hih := ih fun y hy => ha y (Finset.mem_insert_of_mem hy)
        have hprod_nn : 0 ≤ ∏ y ∈ s, (1 - a y) :=
          Finset.prod_nonneg fun y hy => by linarith [(ha y (Finset.mem_insert_of_mem hy)).2]
        have hsum_nn : 0 ≤ ∑ y ∈ s, a y :=
          Finset.sum_nonneg fun y hy => (ha y (Finset.mem_insert_of_mem hy)).1
        nlinarith
    have h1 := hprod_sub (Finset.range ℓ) (fun i => (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ)))
      (fun i hi => by
        rw [zpow_neg, zpow_natCast]
        exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩)
    have hsum_le : ∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ)) ≤ 1 / 2 := by
      have hterm_le (i : ℕ) (hi : i ∈ Finset.range ℓ) :
          (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ)) ≤ 1 / (2 : ℝ) ^ (2 * k - 1) := by
        have hi' : i < ℓ := Finset.mem_range.1 hi
        rw [zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      calc ∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ))
          ≤ ∑ _i ∈ Finset.range ℓ, (1 / (2 : ℝ) ^ (2 * k - 1)) := Finset.sum_le_sum hterm_le
        _ = (ℓ : ℝ) / (2 : ℝ) ^ (2 * k - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hlt : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ 2 ^ (2 * m - 1) := by
              intro m hm
              induction m with
              | zero => omega
              | succ r ih =>
                rcases r with _ | r
                · norm_num
                · have h1 := ih (by omega)
                  have h2 : 2 * (r + 1 + 1) - 1 = (2 * (r + 1) - 1) + 2 := by omega
                  rw [h2, pow_add]; omega
            have h2k : 2 * ℓ ≤ 2 ^ (2 * k - 1) := by
              have := hlt k (by omega)
              omega
            have h2k_r : (2 : ℝ) * (ℓ : ℝ) ≤ (2 : ℝ) ^ (2 * k - 1) := by exact_mod_cast h2k
            linarith
    linarith
  have hmul : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ ℓ ≤
      ((1 / 4 : ℝ) ^ ℓ) * (∏ i ∈ Finset.range ℓ, (1 - (2 : ℝ) ^ (-((3 * k - 2 - i : ℕ) : ℤ)))) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hbern_prod (by positivity)
  calc (1 : ℝ) / (2 * (4 : ℝ) ^ ℓ) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ ℓ := by rw [one_div_pow]; ring
    _ ≤ _ := hmul.trans hprod_ge

/-- Right-hand kernel data-processing bound for statistical distance on `PMF.bind`. -/
theorem dist_bind_right_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f g : α → PMF β) :
    dist (p.bind f) (p.bind g) ≤ ∑ a, (p a).toReal * dist (f a) (g a) := by
  have hmap (h : α → PMF β) : (p.bind fun a => (h a).map (a, ·)).map Prod.snd = p.bind h := by
    rw [PMF.map_bind]
    congr 1; funext a
    rw [PMF.map_comp]
    exact PMF.map_id (h a)
  rw [← hmap f, ← hmap g]
  exact (dist_map_le _ _ Prod.snd).trans (Cslib.Probability.PMF.dist_bind_pair p f g).le

/-- Count of `k`-dimensional subspaces of `V` contained in a subspace `W ≤ V`. -/
theorem card_subspaces_le_eq_qBinom {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {k : ℕ} (W : Submodule (ZMod 2) V) (hk : k ≤ Module.finrank (ZMod 2) W)
    [Fintype (GrassmannVertex (ZMod 2) V k)]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) V k => L.1 ≤ W] :
    ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) V k => L.1 ≤ W).card : ℝ) =
      qBinom 2 (Module.finrank (ZMod 2) W) k := by
  classical
  let _ := Fintype.ofFinite V
  have heq : (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) V k => L.1 ≤ W).card =
      Fintype.card (GrassmannVertex (ZMod 2) W k) := by
    refine Finset.card_bij
      (fun L hL => ⟨L.1.comap W.subtype, by
        have hm := map_comap_subtype_eq_self (Finset.mem_filter.1 hL).2
        rw [← finrank_map_of_injective (Submodule.injective_subtype W), hm, L.2]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun L₁ hL₁ L₂ hL₂ h => Subtype.ext <| by
        have h1 := congrArg (fun K : GrassmannVertex (ZMod 2) W k => K.1.map W.subtype) h
        simpa [map_comap_subtype_eq_self (Finset.mem_filter.1 hL₁).2,
          map_comap_subtype_eq_self (Finset.mem_filter.1 hL₂).2] using h1)
      (fun K _ => ⟨⟨K.1.map W.subtype, by
          rw [finrank_map_of_injective (Submodule.injective_subtype W), K.2]⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Submodule.map_subtype_le _ _⟩,
        Subtype.ext (Submodule.comap_map_eq_of_injective (Submodule.injective_subtype W) K.1)⟩)
  rw [heq]
  have hgr := card_grassmannVertex (F := ZMod 2) (V := W) (ℓ := k) hk
  rw [ZMod.card] at hgr; exact hgr

/-- Subtype cardinality of `k`-dimensional subspaces of `V` contained in `W ≤ V`. -/
theorem card_subtype_subspaces_le_eq_qBinom {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] {k : ℕ} (W : Submodule (ZMod 2) V)
    (hk : k ≤ Module.finrank (ZMod 2) W)
    [Fintype {L : GrassmannVertex (ZMod 2) V k // L.1 ≤ W}] :
    (Fintype.card {L : GrassmannVertex (ZMod 2) V k // L.1 ≤ W} : ℝ) =
      qBinom 2 (Module.finrank (ZMod 2) W) k := by
  classical
  let _ := Fintype.ofFinite V
  rw [Fintype.card_subtype]
  exact card_subspaces_le_eq_qBinom W hk


end Papers.toc_v021a010
