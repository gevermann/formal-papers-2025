module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Meiqi
   Ma, "A Surrogate Value Function Formulation for Bilevel Optimization", arXiv:2510.16818 (v1),
   https://arxiv.org/abs/2510.16818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16818.Stationarity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Optimality and Stationarity Analysis for `(SVF)`

Smooth finite-dimensional MPEC Fritz-John and Mordukhovich necessary optimality conditions
(Ye 2005), global and local equivalence between `(BP)` and `(SVF)` under lower-level Lagrangian
pseudoconvexity, failure of `MPEC-NNAMCQ` for `(SVF)`, transfer of partial calmness from `(VP)` to
`(SVF)`, and M-stationarity of partially calm `(SVF)` local minimizers in "A Surrogate Value
Function Formulation for Bilevel Optimization" (Xu, Dai, Liu, and Ma, `arXiv:2510.16818v1`),
formalized under standard Lean axioms.

## Main declarations

- General smooth MPEC optimality conditions:
  `MPECProgram.isFritzJohnMStationary_of_isLocalMinOn`,
  `MPECProgram.isMStationary_of_isLocalMinOn_of_hasMPECNNAMCQ`.
- Smoothness and base constraint qualification bridges:
  `BilevelProgram.IsSmooth.toSVFMPEC_isSmooth`,
  `BilevelProgram.IsSmooth.toSVFBaseMPEC_isSmooth`,
  `BilevelProgram.HasSVFBaseNNAMCQ`, `BilevelProgram.hasSVFBaseNNAMCQ_def`,
  `BilevelProgram.toSVFBaseMPEC_hasMPECNNAMCQ_iff`.
- Optimality, `MPEC-NNAMCQ` failure, partial calmness, and M-stationarity:
  `BilevelProgram.isSVFGlobalSol_of_isBPGlobalSol`,
  `BilevelProgram.isSVFLocalSol_of_isBPLocalSol`,
  `BilevelProgram.isBPLocalSol_of_isSVFSolOn`,
  `BilevelProgram.not_toSVFMPEC_hasMPECNNAMCQ`,
  `BilevelProgram.isSVFPartiallyCalmAt_of_isVPPartiallyCalmAt`,
  `BilevelProgram.isMStationarySVF_of_isSVFLocalSol`.

## Source correspondence

Anchored to `SPALapproxVP-251019.tex`:
- Section 3.1: equivalence between `(BP)` and `(SVF)` global/local solutions.
- Section 3.1: universal violation of `MPEC-NNAMCQ` for `(SVF)` under
  Lagrangian pseudoconvexity.
- Section 3.1: partial calmness of `(VP)` implies partial calmness of `(SVF)`.
- Section 3.1: partial calmness and base `MPEC-NNAMCQ` imply M-stationarity of
  `(SVF)`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2510_16818

/-! ### Smooth MPEC Fritz-John and Mordukhovich Necessary Optimality Conditions -/

namespace MPECProgram

private lemma tendsto_sum_nhds {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {g : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_sum_finset {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuous_iff_continuousAt.2 fun _ ↦ tendsto_sum_nhds s fun i hi ↦ (hf i hi).continuousAt

private lemma sq_add_sq_eq_zero_iff {a b : ℝ} : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg a)),
    sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b))⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb]; ring⟩

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max 0 s ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ max 0 s ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_left hs.le, zero_pow two_ne_zero]
    rw [max_eq_left ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO ?_
      (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2))
    refine Asymptotics.isBigO_iff.2 ⟨1, Eventually.of_forall fun h ↦ ?_⟩
    rw [zero_add, max_self, zero_pow two_ne_zero, sub_zero, smul_zero, sub_zero, one_mul,
      Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt h 0 with hh | hh
    · rw [max_eq_left hh, zero_pow two_ne_zero, abs_zero]; positivity
    · rw [max_eq_right hh.le]
  · have hev : (fun s : ℝ ↦ max 0 s ^ 2) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_right hs.le]
    rw [max_eq_right ht.le]
    simpa [pow_one] using (hasDerivAt_pow 2 t).congr_of_eventuallyEq hev

private def compBox (R : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 R ×ˢ ({0} : Set ℝ)) ∪ (({0} : Set ℝ) ×ˢ Icc 0 R)

private lemma isCompact_compBox (R : ℝ) : IsCompact (compBox R) :=
  (isCompact_Icc.prod isCompact_singleton).union (isCompact_singleton.prod isCompact_Icc)

private lemma mem_compBox_complementarity {R : ℝ} {uv : ℝ × ℝ} (h : uv ∈ compBox R) :
    0 ≤ uv.1 ∧ 0 ≤ uv.2 ∧ uv.1 * uv.2 = 0 := by
  rcases h with ⟨⟨hu0, _⟩, hv⟩ | ⟨hu, ⟨hv0, _⟩⟩
  · rw [mem_singleton_iff] at hv; exact ⟨hu0, hv.ge, by rw [hv, mul_zero]⟩
  · rw [mem_singleton_iff] at hu; exact ⟨hu.ge, hv0, by rw [hu, zero_mul]⟩

private lemma isClosed_mMultiplierPair :
    IsClosed {ab : ℝ × ℝ | IsMMultiplierPair ab.1 ab.2} := by
  have heq : {ab : ℝ × ℝ | IsMMultiplierPair ab.1 ab.2} =
      {ab : ℝ × ℝ | 0 ≤ ab.1 ∧ 0 ≤ ab.2} ∪ {ab : ℝ × ℝ | ab.1 = 0} ∪
        {ab : ℝ × ℝ | ab.2 = 0} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, mem_union, isMMultiplierPair_def, mul_eq_zero]
    refine ⟨fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ Or.inl (Or.inl ⟨ha.le, hb.le⟩))
      (fun hab ↦ hab.elim (Or.inl ∘ Or.inr) Or.inr), fun h ↦ ?_⟩
    rcases h with (⟨ha, hb⟩ | rfl) | rfl
    · exact (eq_or_lt_of_le ha).elim (fun h0 ↦ Or.inr (Or.inl h0.symm)) fun ha' ↦
        (eq_or_lt_of_le hb).elim (fun h0 ↦ Or.inr (Or.inr h0.symm)) fun hb' ↦ Or.inl ⟨ha', hb'⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rw [heq]
  exact (((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)).union
    (isClosed_eq continuous_fst continuous_const)).union
    (isClosed_eq continuous_snd continuous_const)

private lemma eq_of_sq_sub_min_on_Icc {G R u : ℝ} (hR : 0 < R) (hu : 0 < u) (huR : u < R)
    (hmin : ∀ t ∈ Icc 0 R, (G - u) ^ 2 ≤ (G - t) ^ 2) : u = G := by
  have hineq := hmin (max 0 (min R G)) ⟨le_max_left 0 _, max_le hR.le (min_le_left R G)⟩
  rcases lt_trichotomy G 0 with hG | rfl | hG
  · rw [min_eq_right (hG.trans hR).le, max_eq_left hG.le] at hineq; nlinarith
  · rw [min_eq_right hR.le, max_self] at hineq; nlinarith
  · rcases le_or_gt G R with hGR | hRG
    · rw [min_eq_right hGR, max_eq_right hG.le] at hineq; nlinarith
    · rw [min_eq_left hRG.le, max_eq_right hR.le] at hineq; nlinarith

private lemma nonpos_of_sq_min_on_Icc {G R : ℝ} (hR : 0 < R)
    (hmin : ∀ t ∈ Icc 0 R, G ^ 2 ≤ (G - t) ^ 2) : G ≤ 0 := by
  by_contra! hG_pos
  have ht_pos : 0 < min R G := lt_min hR hG_pos
  have hineq := hmin (min R G) ⟨ht_pos.le, min_le_left R G⟩
  have htG : min R G ≤ G := min_le_right R G
  nlinarith

private lemma compBox_min_multiplier_props {G H R c u v : ℝ}
    (hR : 0 < R) (hc : 0 ≤ c) (huv : (u, v) ∈ compBox R) (huR : u < R) (hvR : v < R)
    (hmin : ∀ uv' ∈ compBox R, (G - u) ^ 2 + (H - v) ^ 2 ≤ (G - uv'.1) ^ 2 + (H - uv'.2) ^ 2) :
    (0 < u → c * (u - G) = 0) ∧ (0 < v → c * (v - H) = 0) ∧
      IsMMultiplierPair (c * (u - G)) (c * (v - H)) := by
  have h1 : 0 < u → u = G := fun hu ↦ by
    have hv0 : v = 0 := by
      rcases huv with ⟨_, hv⟩ | ⟨hu0, _⟩
      · exact mem_singleton_iff.1 hv
      · exfalso; exact hu.ne' (mem_singleton_iff.1 hu0)
    exact eq_of_sq_sub_min_on_Icc hR hu huR fun t ht ↦ by
      have h := hmin (t, 0) (Or.inl ⟨ht, rfl⟩); rw [hv0] at h; linarith
  have h2 : 0 < v → v = H := fun hv ↦ by
    have hu0 : u = 0 := by
      rcases huv with ⟨_, hv0⟩ | ⟨hu0, _⟩
      · exfalso; exact hv.ne' (mem_singleton_iff.1 hv0)
      · exact mem_singleton_iff.1 hu0
    exact eq_of_sq_sub_min_on_Icc hR hv hvR fun t ht ↦ by
      have h := hmin (0, t) (Or.inr ⟨rfl, ht⟩); rw [hu0] at h; linarith
  refine ⟨fun hu ↦ by rw [h1 hu, sub_self, mul_zero],
    fun hv ↦ by rw [h2 hv, sub_self, mul_zero], ?_⟩
  have hcomp := mem_compBox_complementarity huv
  rcases eq_or_lt_of_le hcomp.1 with rfl | hu_pos
  · rcases eq_or_lt_of_le hcomp.2.1 with rfl | hv_pos
    · have hG0 : G ≤ 0 := nonpos_of_sq_min_on_Icc hR fun t ht ↦ by
        have h := hmin (t, 0) (Or.inl ⟨ht, rfl⟩); linarith
      have hH0 : H ≤ 0 := nonpos_of_sq_min_on_Icc hR fun t ht ↦ by
        have h := hmin (0, t) (Or.inr ⟨rfl, ht⟩); linarith
      have ha : 0 ≤ c * (0 - G) := mul_nonneg hc (by linarith)
      have hb : 0 ≤ c * (0 - H) := mul_nonneg hc (by linarith)
      rw [isMMultiplierPair_def]
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · exact Or.inr (by rw [← ha0, zero_mul])
      · rcases eq_or_lt_of_le hb with hb0 | hb_pos
        · exact Or.inr (by rw [← hb0, mul_zero])
        · exact Or.inl ⟨ha_pos, hb_pos⟩
    · rw [isMMultiplierPair_def, h2 hv_pos, sub_self, mul_zero, mul_zero]; exact Or.inr rfl
  · rw [isMMultiplierPair_def, h1 hu_pos, sub_self, mul_zero, zero_mul]; exact Or.inr rfl

private def mpecPenalty {E : Type*} {p q m : ℕ} (M : MPECProgram E p q m) (z : E)
    (uv : Fin m → ℝ × ℝ) : ℝ :=
  ∑ i, max 0 (M.ineqCon i z) ^ 2 + ∑ j, M.eqCon j z ^ 2 +
    ∑ k, ((M.compG k z - (uv k).1) ^ 2 + (M.compH k z - (uv k).2) ^ 2)

private lemma mpecPenalty_nonneg {E : Type*} {p q m : ℕ} (M : MPECProgram E p q m) (z : E)
    (uv : Fin m → ℝ × ℝ) : 0 ≤ mpecPenalty M z uv :=
  add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma isFeasible_and_uv_eq_of_mpecPenalty_eq_zero {E : Type*} {p q m : ℕ}
    {M : MPECProgram E p q m} {R : ℝ} {z : E} {uv : Fin m → ℝ × ℝ}
    (huv : ∀ k, uv k ∈ compBox R) (h0 : mpecPenalty M z uv = 0) :
    M.IsFeasible z ∧ ∀ k, uv k = (M.compG k z, M.compH k z) := by
  have hs1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (max 0 (M.ineqCon i z))
  have hs2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (M.eqCon j z)
  have hs3 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
    add_nonneg (sq_nonneg (M.compG k z - (uv k).1)) (sq_nonneg (M.compH k z - (uv k).2))
  dsimp only [mpecPenalty] at h0
  have h1 : ∑ i, max 0 (M.ineqCon i z) ^ 2 = 0 := by linarith
  have h2 : ∑ j, M.eqCon j z ^ 2 = 0 := by linarith
  have h3 : ∑ k, ((M.compG k z - (uv k).1) ^ 2 + (M.compH k z - (uv k).2) ^ 2) = 0 := by linarith
  have hGH : ∀ k, M.compG k z = (uv k).1 ∧ M.compH k z = (uv k).2 := fun k ↦ by
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).1 h3 k (Finset.mem_univ k)
    obtain ⟨ha, hb⟩ := sq_add_sq_eq_zero_iff.1 hk
    exact ⟨sub_eq_zero.1 ha, sub_eq_zero.1 hb⟩
  refine ⟨(M.isFeasible_def z).2 ⟨fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩,
    fun k ↦ Prod.ext (hGH k).1.symm (hGH k).2.symm⟩
  · exact max_eq_left_iff.1 (sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h1 i (Finset.mem_univ i)))
  · exact sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h2 j (Finset.mem_univ j))
  · rw [(hGH k).1, (hGH k).2]; exact mem_compBox_complementarity (huv k)

private lemma mpecPenalty_coord_min {E : Type*} {p q m : ℕ} {M : MPECProgram E p q m} {R c : ℝ}
    {z : E} {uv : Fin m → ℝ × ℝ} (hR : 0 < R) (hc : 0 ≤ c) (huv : ∀ k, uv k ∈ compBox R)
    (huv_lt : ∀ k, (uv k).1 < R ∧ (uv k).2 < R)
    (hpen : ∀ uv', (∀ k, uv' k ∈ compBox R) → mpecPenalty M z uv ≤ mpecPenalty M z uv')
    (k : Fin m) :
    (0 < (uv k).1 → c * ((uv k).1 - M.compG k z) = 0) ∧
      (0 < (uv k).2 → c * ((uv k).2 - M.compH k z) = 0) ∧
      IsMMultiplierPair (c * ((uv k).1 - M.compG k z)) (c * ((uv k).2 - M.compH k z)) := by
  classical
  refine compBox_min_multiplier_props hR hc (huv k) (huv_lt k).1 (huv_lt k).2 fun uv' huv' ↦ ?_
  let uvUpd : Fin m → ℝ × ℝ := Function.update uv k uv'
  have hpen_le : mpecPenalty M z uv ≤ mpecPenalty M z uvUpd := hpen uvUpd fun k' ↦ by
    by_cases hk' : k' = k
    · subst hk'; simpa [uvUpd] using huv'
    · simpa [uvUpd, hk'] using huv k'
  have hsum_le : ∑ k', ((M.compG k' z - (uv k').1) ^ 2 + (M.compH k' z - (uv k').2) ^ 2) ≤
      ∑ k', ((M.compG k' z - (uvUpd k').1) ^ 2 + (M.compH k' z - (uvUpd k').2) ^ 2) := by
    dsimp only [mpecPenalty] at hpen_le; linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum_le
  have herase_eq : ∑ x ∈ Finset.univ.erase k,
      ((M.compG x z - (uvUpd x).1) ^ 2 + (M.compH x z - (uvUpd x).2) ^ 2) =
    ∑ x ∈ Finset.univ.erase k,
      ((M.compG x z - (uv x).1) ^ 2 + (M.compH x z - (uv x).2) ^ 2) :=
    Finset.sum_congr rfl fun x hx ↦ by simp [uvUpd, Finset.ne_of_mem_erase hx]
  rw [herase_eq] at hsum_le
  simpa [uvUpd] using add_le_add_iff_right _ |>.1 hsum_le

section NormedHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q m : ℕ}

private lemma hasFDerivAt_fun_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    {f' : ι → E →L[ℝ] ℝ} {z : E} (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) z) :
    HasFDerivAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, f' i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : ℝ) z
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasFDerivAt_sq {f : E → ℝ} {f' : E →L[ℝ] ℝ} {z : E}
    (hf : HasFDerivAt f f' z) : HasFDerivAt (fun w ↦ f w ^ 2) ((2 * f z) • f') z := by
  have hmul := hf.mul hf
  convert hmul using 1
  · ext w; exact sq (f w)
  · rw [two_mul, add_smul]

private lemma continuous_mpecPenalty {M : MPECProgram E p q m} (hsm : M.IsSmooth) :
    Continuous (fun w : E × (Fin m → ℝ × ℝ) ↦ mpecPenalty M w.1 w.2) := by
  obtain ⟨_, hg_sm, hh_sm, hG_sm, hH_sm⟩ := (M.isSmooth_def).1 hsm
  refine ((continuous_sum_finset _ fun i _ ↦ ?_).add
    (continuous_sum_finset _ fun j _ ↦ ?_)).add (continuous_sum_finset _ fun k _ ↦ ?_)
  · exact (continuous_const.max ((hg_sm i).continuous.comp continuous_fst)).pow 2
  · exact ((hh_sm j).continuous.comp continuous_fst).pow 2
  · exact (((hG_sm k).continuous.comp continuous_fst).sub
      (continuous_fst.comp ((continuous_apply k).comp continuous_snd))).pow 2 |>.add
      ((((hH_sm k).continuous.comp continuous_fst).sub
        (continuous_snd.comp ((continuous_apply k).comp continuous_snd))).pow 2)

private lemma hasFDerivAt_mpecPenalty {M : MPECProgram E p q m} (hsm : M.IsSmooth)
    (z : E) (uv : Fin m → ℝ × ℝ) :
    HasFDerivAt (fun w ↦ mpecPenalty M w uv)
      (∑ i, (2 * max 0 (M.ineqCon i z)) • fderiv ℝ (M.ineqCon i) z +
        ∑ j, (2 * M.eqCon j z) • fderiv ℝ (M.eqCon j) z +
        ∑ k, ((2 * (M.compG k z - (uv k).1)) • fderiv ℝ (M.compG k) z +
          (2 * (M.compH k z - (uv k).2)) • fderiv ℝ (M.compH k) z)) z := by
  obtain ⟨_, hg_sm, hh_sm, hG_sm, hH_sm⟩ := (M.isSmooth_def).1 hsm
  have hg_fd : HasFDerivAt (fun w ↦ ∑ i, max 0 (M.ineqCon i w) ^ 2)
      (∑ i, (2 * max 0 (M.ineqCon i z)) • fderiv ℝ (M.ineqCon i) z) z :=
    hasFDerivAt_fun_sum Finset.univ fun i _ ↦
      (hasDerivAt_max_zero_sq (M.ineqCon i z)).comp_hasFDerivAt z
        (((hg_sm i).differentiable one_ne_zero) z).hasFDerivAt
  have hh_fd : HasFDerivAt (fun w ↦ ∑ j, M.eqCon j w ^ 2)
      (∑ j, (2 * M.eqCon j z) • fderiv ℝ (M.eqCon j) z) z :=
    hasFDerivAt_fun_sum Finset.univ fun j _ ↦
      hasFDerivAt_sq (((hh_sm j).differentiable one_ne_zero) z).hasFDerivAt
  have hc_fd : HasFDerivAt
      (fun w ↦ ∑ k, ((M.compG k w - (uv k).1) ^ 2 + (M.compH k w - (uv k).2) ^ 2))
      (∑ k, ((2 * (M.compG k z - (uv k).1)) • fderiv ℝ (M.compG k) z +
        (2 * (M.compH k z - (uv k).2)) • fderiv ℝ (M.compH k) z)) z :=
    hasFDerivAt_fun_sum Finset.univ fun k _ ↦
      (hasFDerivAt_sq ((((hG_sm k).differentiable one_ne_zero) z).hasFDerivAt.sub_const _)).add
      (hasFDerivAt_sq ((((hH_sm k).differentiable one_ne_zero) z).hasFDerivAt.sub_const _))
  exact (hg_fd.add hh_fd).add hc_fd

end NormedHelpers

section PenaltyHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p q m : ℕ}

private noncomputable def coordForm (idx : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj idx).comp (Module.finBasis ℝ E).equivFun.toLinearMap)

private noncomputable def coordDistSq (zStar z : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ idx, (coordForm idx z - coordForm idx zStar) ^ 2

private lemma coordDistSq_self (zStar : E) : coordDistSq zStar zStar = 0 := by
  simp [coordDistSq]

private lemma eq_of_coordDistSq_nonpos {zStar z : E} (hz : coordDistSq zStar z ≤ 0) :
    z = zStar := by
  have hsum0 : ∑ idx, (coordForm idx z - coordForm idx zStar) ^ 2 = 0 :=
    le_antisymm (by dsimp only [coordDistSq] at hz; linarith)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcoord : ∀ idx, (Module.finBasis ℝ E).equivFun z idx =
      (Module.finBasis ℝ E).equivFun zStar idx := fun idx ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hsum0 idx
      (Finset.mem_univ idx)
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 h0)
  exact (Module.finBasis ℝ E).equivFun.injective (funext hcoord)

private lemma continuous_coordDistSq (zStar : E) : Continuous (coordDistSq zStar) :=
  continuous_const.mul (continuous_sum_finset _ fun idx _ ↦
    ((coordForm idx).continuous.sub continuous_const).pow 2)

private lemma hasFDerivAt_coordDistSq (zStar z : E) :
    HasFDerivAt (coordDistSq zStar)
      (∑ idx, (coordForm idx z - coordForm idx zStar) • coordForm idx) z := by
  have hsum : HasFDerivAt (fun w ↦ ∑ idx, (coordForm idx w - coordForm idx zStar) ^ 2)
      (∑ idx, (2 * (coordForm idx z - coordForm idx zStar)) • coordForm idx) z :=
    hasFDerivAt_fun_sum Finset.univ fun idx _ ↦
      hasFDerivAt_sq ((coordForm idx).hasFDerivAt.sub_const (coordForm idx zStar))
  unfold coordDistSq
  convert hsum.const_mul (1 / 2 : ℝ) using 1
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [smul_smul]; ring_nf

private lemma exists_penalty_multiplier_seq {M : MPECProgram E p q m} {zStar : E}
    (hsm : M.IsSmooth) (hfeas : M.IsFeasible zStar)
    (hmin : IsLocalMinOn M.obj M.feasibleSet zStar) :
    ∃ (zN : ℕ → E) (lgRaw : ℕ → Fin p → ℝ) (lhRaw : ℕ → Fin q → ℝ)
      (lGRaw : ℕ → Fin m → ℝ) (lHRaw : ℕ → Fin m → ℝ),
      Tendsto zN atTop (𝓝 zStar) ∧ ∀ n,
        (∀ i, i ∉ M.indexIg zStar → lgRaw n i = 0) ∧ (∀ i, 0 ≤ lgRaw n i) ∧
        (∀ k ∈ M.indexGamma zStar, lGRaw n k = 0) ∧
        (∀ k ∈ M.indexAlpha zStar, lHRaw n k = 0) ∧
        (∀ k, IsMMultiplierPair (lGRaw n k) (lHRaw n k)) ∧
        fderiv ℝ M.obj (zN n) +
          ∑ idx, (coordForm idx (zN n) - coordForm idx zStar) • coordForm idx +
          ∑ i ∈ M.indexIg zStar, lgRaw n i • fderiv ℝ (M.ineqCon i) (zN n) +
          ∑ j, lhRaw n j • fderiv ℝ (M.eqCon j) (zN n) -
          ∑ k, (lGRaw n k • fderiv ℝ (M.compG k) (zN n) +
            lHRaw n k • fderiv ℝ (M.compH k) (zN n)) = 0 := by
  classical
  obtain ⟨hf_sm, hg_sm, _, _, _⟩ := (M.isSmooth_def).1 hsm
  obtain ⟨hfeas_g, hfeas_h, hfeas_c⟩ := (M.isFeasible_def zStar).1 hfeas
  rcases Metric.mem_nhdsWithin_iff.1 hmin with ⟨ε, hε, hball⟩
  set r₀ : ℝ := ε / 2; have hr₀ : 0 < r₀ := half_pos hε
  set R_uv : ℝ := 1 + ∑ k, (|M.compG k zStar| + |M.compH k zStar|)
  have hR_pos : 0 < R_uv := by
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      add_nonneg (abs_nonneg (M.compG k zStar)) (abs_nonneg (M.compH k zStar))]
  let uvStar : Fin m → ℝ × ℝ := fun k ↦ (M.compG k zStar, M.compH k zStar)
  have huvStar_lt : ∀ k, (uvStar k).1 < R_uv ∧ (uvStar k).2 < R_uv := fun k ↦ by
    have hk_le := Finset.single_le_sum (f := fun k' ↦ |M.compG k' zStar| + |M.compH k' zStar|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ k)
    exact ⟨by linarith [le_abs_self (M.compG k zStar), abs_nonneg (M.compH k zStar)],
      by linarith [abs_nonneg (M.compG k zStar), le_abs_self (M.compH k zStar)]⟩
  let K : Set (E × (Fin m → ℝ × ℝ)) :=
    Metric.closedBall zStar r₀ ×ˢ Set.univ.pi (fun _ : Fin m ↦ compBox R_uv)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall zStar r₀).prod (isCompact_univ_pi fun _ ↦ isCompact_compBox R_uv)
  have hStar_mem : (zStar, uvStar) ∈ K := ⟨Metric.mem_closedBall_self hr₀.le, fun k _ ↦
    (mul_eq_zero.1 (hfeas_c k).2.2).elim
      (fun hG0 ↦ Or.inr ⟨hG0, ⟨(hfeas_c k).2.1, (huvStar_lt k).2.le⟩⟩)
      (fun hH0 ↦ Or.inl ⟨⟨(hfeas_c k).1, (huvStar_lt k).1.le⟩, hH0⟩)⟩
  let Ψ : ℕ → E × (Fin m → ℝ × ℝ) → ℝ := fun n w ↦
    M.obj w.1 + coordDistSq zStar w.1 + (((n : ℝ) + 1) / 2) * mpecPenalty M w.1 w.2
  have hΨ_min : ∀ n, ∃ w ∈ K, IsMinOn (Ψ n) K w := fun n ↦
    hK_comp.exists_isMinOn ⟨(zStar, uvStar), hStar_mem⟩
      (((hf_sm.continuous.comp continuous_fst).add
        ((continuous_coordDistSq zStar).comp continuous_fst)).add
        (continuous_const.mul (continuous_mpecPenalty hsm))).continuousOn
  choose wSeq hw_mem hw_min using hΨ_min
  obtain ⟨wLim, hwLim_mem, φ, hφ_mono, hw_tendsto⟩ := hK_comp.tendsto_subseq hw_mem
  have hz_t : Tendsto (fun n ↦ (wSeq (φ n)).1) atTop (𝓝 wLim.1) :=
    continuous_fst.tendsto wLim |>.comp hw_tendsto
  have huv_t : Tendsto (fun n ↦ (wSeq (φ n)).2) atTop (𝓝 wLim.2) :=
    continuous_snd.tendsto wLim |>.comp hw_tendsto
  have hpen_star : mpecPenalty M zStar uvStar = 0 := by
    simp [mpecPenalty, uvStar, fun i ↦ max_eq_left (hfeas_g i), hfeas_h]
  have hΨ_le : ∀ n, Ψ (φ n) (wSeq (φ n)) ≤ M.obj zStar := fun n ↦ by
    have hle : Ψ (φ n) (wSeq (φ n)) ≤ Ψ (φ n) (zStar, uvStar) := hw_min (φ n) hStar_mem
    dsimp only [Ψ] at hle
    rwa [coordDistSq_self, hpen_star, add_zero, mul_zero, add_zero] at hle
  have hpen_lim : mpecPenalty M wLim.1 wLim.2 = 0 := by
    have hinv_t : Tendsto (fun n ↦ ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity)
        (fun n ↦ by
          rw [one_div]
          exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le n)))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hrhs_t : Tendsto (fun n ↦
        2 * (M.obj zStar - M.obj (wSeq (φ n)).1 - coordDistSq zStar (wSeq (φ n)).1) *
          ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.sub
        ((hf_sm.continuous.tendsto _).comp hz_t)).sub
        (((continuous_coordDistSq zStar).tendsto _).comp hz_t))).mul hinv_t
    have hbnd : ∀ n, mpecPenalty M (wSeq (φ n)).1 (wSeq (φ n)).2 ≤
        2 * (M.obj zStar - M.obj (wSeq (φ n)).1 - coordDistSq zStar (wSeq (φ n)).1) *
          ((φ n : ℝ) + 1)⁻¹ := fun n ↦ by
      have hle := hΨ_le n; dsimp only [Ψ] at hle
      rw [le_mul_inv_iff₀ (by positivity)]; linarith
    exact le_antisymm
      (le_of_tendsto_of_tendsto ((continuous_mpecPenalty hsm).tendsto wLim |>.comp hw_tendsto)
        hrhs_t (Eventually.of_forall hbnd)) (mpecPenalty_nonneg M wLim.1 wLim.2)
  obtain ⟨hwLim_feas, hwLim_uv_eq⟩ := isFeasible_and_uv_eq_of_mpecPenalty_eq_zero
    (fun k ↦ hwLim_mem.2 k (mem_univ k)) hpen_lim
  have hwLim_z : wLim.1 = zStar := by
    have hobj_le : M.obj zStar ≤ M.obj wLim.1 := hball
      ⟨Metric.mem_ball.2 ((Metric.mem_closedBall.1 hwLim_mem.1).trans_lt (half_lt_self hε)),
        (M.mem_feasibleSet_iff wLim.1).2 hwLim_feas⟩
    have hseq_le : ∀ n, M.obj (wSeq (φ n)).1 + coordDistSq zStar (wSeq (φ n)).1 ≤
        M.obj zStar := fun n ↦ by
      have hle := hΨ_le n; dsimp only [Ψ] at hle
      linarith [mul_nonneg (show 0 ≤ ((φ n : ℝ) + 1) / 2 by positivity)
        (mpecPenalty_nonneg M (wSeq (φ n)).1 (wSeq (φ n)).2)]
    have hlim_le := le_of_tendsto ((hf_sm.continuous.tendsto _ |>.comp hz_t).add
      ((continuous_coordDistSq zStar).tendsto _ |>.comp hz_t)) (Eventually.of_forall hseq_le)
    exact eq_of_coordDistSq_nonpos (by linarith)
  have hwLim_uv : wLim.2 = uvStar := funext fun k ↦ by rw [hwLim_uv_eq k, hwLim_z]
  rw [hwLim_z] at hz_t; rw [hwLim_uv] at huv_t
  have hev_all : ∀ᶠ n in atTop,
      (wSeq (φ n)).1 ∈ Metric.ball zStar r₀ ∧
      (∀ k, ((wSeq (φ n)).2 k).1 < R_uv ∧ ((wSeq (φ n)).2 k).2 < R_uv) ∧
      (∀ i, i ∉ M.indexIg zStar → M.ineqCon i (wSeq (φ n)).1 < 0) ∧
      (∀ k ∈ M.indexGamma zStar, 0 < ((wSeq (φ n)).2 k).1) ∧
      (∀ k ∈ M.indexAlpha zStar, 0 < ((wSeq (φ n)).2 k).2) := by
    have hb0 : ∀ᶠ n in atTop, (wSeq (φ n)).1 ∈ Metric.ball zStar r₀ :=
      hz_t (Metric.ball_mem_nhds zStar hr₀)
    refine hb0.and ((eventually_all.2 fun k ↦ ?_).and ((eventually_all.2 fun i ↦ ?_).and
      ((eventually_all.2 fun k ↦ ?_).and (eventually_all.2 fun k ↦ ?_))))
    · have hk_t := (continuous_apply k).tendsto uvStar |>.comp huv_t
      exact ((continuous_fst.tendsto _ |>.comp hk_t).eventually (Iio_mem_nhds (huvStar_lt k).1)).and
        ((continuous_snd.tendsto _ |>.comp hk_t).eventually (Iio_mem_nhds (huvStar_lt k).2))
    · by_cases hi : i ∈ M.indexIg zStar
      · exact Eventually.of_forall fun _ hnot ↦ (hnot hi).elim
      · have hi_lt := lt_of_le_of_ne (hfeas_g i) (by rwa [M.mem_indexIg_iff] at hi)
        filter_upwards [((hg_sm i).continuous.tendsto zStar |>.comp hz_t) (Iio_mem_nhds hi_lt)]
          with _ hlt _ using hlt
    · by_cases hk : k ∈ M.indexGamma zStar
      · filter_upwards [(continuous_fst.tendsto _ |>.comp
          ((continuous_apply k).tendsto uvStar |>.comp huv_t))
          (Ioi_mem_nhds (((M.mem_indexGamma_iff zStar k).1 hk).1))] with _ hpos _ using hpos
      · exact Eventually.of_forall fun _ hmem ↦ (hk hmem).elim
    · by_cases hk : k ∈ M.indexAlpha zStar
      · filter_upwards [(continuous_snd.tendsto _ |>.comp
          ((continuous_apply k).tendsto uvStar |>.comp huv_t))
          (Ioi_mem_nhds (((M.mem_indexAlpha_iff zStar k).1 hk).2))] with _ hpos _ using hpos
      · exact Eventually.of_forall fun _ hmem ↦ (hk hmem).elim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev_all
  let zN : ℕ → E := fun n ↦ (wSeq (φ (n + N₀))).1
  let uvN : ℕ → Fin m → ℝ × ℝ := fun n ↦ (wSeq (φ (n + N₀))).2
  let cN : ℕ → ℝ := fun n ↦ (φ (n + N₀) : ℝ) + 1
  let lgRaw : ℕ → Fin p → ℝ := fun n i ↦ cN n * max 0 (M.ineqCon i (zN n))
  let lhRaw : ℕ → Fin q → ℝ := fun n j ↦ cN n * M.eqCon j (zN n)
  let lGRaw : ℕ → Fin m → ℝ := fun n k ↦ cN n * ((uvN n k).1 - M.compG k (zN n))
  let lHRaw : ℕ → Fin m → ℝ := fun n k ↦ cN n * ((uvN n k).2 - M.compH k (zN n))
  refine ⟨zN, lgRaw, lhRaw, lGRaw, lHRaw, hz_t.comp (tendsto_add_atTop_nat N₀), fun n ↦ ?_⟩
  obtain ⟨hz_ball, huv_lt, hineq_neg, hgam_pos, halp_pos⟩ := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hc_pos : 0 < cN n := by dsimp only [cN]; positivity
  have hlg_off : ∀ i, i ∉ M.indexIg zStar → lgRaw n i = 0 := fun i hi ↦ by
    dsimp only [lgRaw]; rw [max_eq_left (hineq_neg i hi).le, mul_zero]
  have hk_box := fun k ↦ mpecPenalty_coord_min (M := M) (z := zN n) hR_pos hc_pos.le
    (fun k' ↦ (hw_mem (φ (n + N₀))).2 k' (mem_univ k')) huv_lt (fun uv' huv' ↦ by
      have hle : Ψ (φ (n + N₀)) (zN n, uvN n) ≤ Ψ (φ (n + N₀)) (zN n, uv') :=
        hw_min (φ (n + N₀)) ⟨(hw_mem (φ (n + N₀))).1, fun k' _ ↦ huv' k'⟩
      dsimp only [Ψ] at hle
      exact le_of_mul_le_mul_left (by linarith) (div_pos hc_pos two_pos)) k
  have hloc_z : IsLocalMin (fun z ↦ Ψ (φ (n + N₀)) (z, uvN n)) (zN n) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with z hz
    exact hw_min (φ (n + N₀)) ⟨Metric.ball_subset_closedBall hz, (hw_mem (φ (n + N₀))).2⟩
  have hzero := hloc_z.hasFDerivAt_eq_zero
    ((((hf_sm.differentiable one_ne_zero) (zN n)).hasFDerivAt.add
      (hasFDerivAt_coordDistSq zStar (zN n))).add
      ((hasFDerivAt_mpecPenalty hsm (zN n) (uvN n)).const_mul (cN n / 2)))
  have hlg_sum : ∑ i ∈ M.indexIg zStar, lgRaw n i • fderiv ℝ (M.ineqCon i) (zN n) =
      ∑ i, (cN n / 2 * (2 * max 0 (M.ineqCon i (zN n)))) • fderiv ℝ (M.ineqCon i) (zN n) := by
    rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hlg_off i hi, zero_smul]]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [lgRaw]; congr 1; ring
  have hlh_sum : ∑ j, lhRaw n j • fderiv ℝ (M.eqCon j) (zN n) =
      ∑ j, (cN n / 2 * (2 * M.eqCon j (zN n))) • fderiv ℝ (M.eqCon j) (zN n) :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp only [lhRaw]; congr 1; ring
  have hlGH_sum : -∑ k, (lGRaw n k • fderiv ℝ (M.compG k) (zN n) +
        lHRaw n k • fderiv ℝ (M.compH k) (zN n)) =
      ∑ k, ((cN n / 2 * (2 * (M.compG k (zN n) - (uvN n k).1))) • fderiv ℝ (M.compG k) (zN n) +
        (cN n / 2 * (2 * (M.compH k (zN n) - (uvN n k).2))) • fderiv ℝ (M.compH k) (zN n)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [lGRaw, lHRaw]; rw [neg_add_rev, add_comm, ← neg_smul, ← neg_smul]; congr 2 <;> ring
  refine ⟨hlg_off, fun _ ↦ mul_nonneg hc_pos.le (le_max_left 0 _),
    fun k hk ↦ (hk_box k).1 (hgam_pos k hk), fun k hk ↦ (hk_box k).2.1 (halp_pos k hk),
    fun k ↦ (hk_box k).2.2, ?_⟩
  rw [sub_eq_add_neg, hlg_sum, hlh_sum, hlGH_sum]
  simpa only [smul_add, Finset.smul_sum, smul_smul, add_assoc] using hzero

end PenaltyHelpers

/-- Fritz-John type Mordukhovich necessary optimality condition for a smooth finite-dimensional
MPEC at a local minimizer. -/
theorem isFritzJohnMStationary_of_isLocalMinOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p q m : ℕ} {M : MPECProgram E p q m} {zStar : E}
    (hsm : M.IsSmooth) (hfeas : M.IsFeasible zStar)
    (hmin : IsLocalMinOn M.obj M.feasibleSet zStar) :
    M.IsFritzJohnMStationary zStar := by
  obtain ⟨hf_sm, hg_sm, hh_sm, hG_sm, hH_sm⟩ := (M.isSmooth_def).1 hsm
  obtain ⟨zN, lgRaw, lhRaw, lGRaw, lHRaw, hzN_tendsto, hRaw_props⟩ :=
    exists_penalty_multiplier_seq hsm hfeas hmin
  let Nseq : ℕ → ℝ := fun n ↦
    1 + ∑ i, |lgRaw n i| + ∑ j, |lhRaw n j| + ∑ k, (|lGRaw n k| + |lHRaw n k|)
  have hN_ge_one : ∀ n, 1 ≤ Nseq n := fun n ↦ by
    have : 0 ≤ ∑ i, |lgRaw n i| + ∑ j, |lhRaw n j| + ∑ k, (|lGRaw n k| + |lHRaw n k|) :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    dsimp only [Nseq]; linarith
  have hN_pos : ∀ n, 0 < Nseq n := fun n ↦ lt_of_lt_of_le zero_lt_one (hN_ge_one n)
  let μSeq : ℕ → ℝ × (Fin p → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) := fun n ↦
    ((Nseq n)⁻¹, fun i ↦ (Nseq n)⁻¹ * lgRaw n i, fun j ↦ (Nseq n)⁻¹ * lhRaw n j,
      fun k ↦ (Nseq n)⁻¹ * lGRaw n k, fun k ↦ (Nseq n)⁻¹ * lHRaw n k)
  let normSum : ℝ × (Fin p → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun μ ↦
    |μ.1| + ∑ i, |μ.2.1 i| + ∑ j, |μ.2.2.1 j| + ∑ k, (|μ.2.2.2.1 k| + |μ.2.2.2.2 k|)
  have hnorm_one : ∀ n, normSum (μSeq n) = 1 := fun n ↦ by
    have hpos := hN_pos n
    have hinv_nn : 0 ≤ (Nseq n)⁻¹ := inv_nonneg.2 hpos.le
    calc normSum (μSeq n) = (Nseq n)⁻¹ * Nseq n := by
          simp only [normSum, μSeq, Nseq, abs_of_nonneg hinv_nn, abs_mul,
            ← mul_add, ← Finset.mul_sum]
          ring
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  let cube : Set (ℝ × (Fin p → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) :=
    Icc (-1) 1 ×ˢ (univ.pi fun _ ↦ Icc (-1) 1) ×ˢ (univ.pi fun _ ↦ Icc (-1) 1) ×ˢ
      (univ.pi fun _ ↦ Icc (-1) 1) ×ˢ (univ.pi fun _ ↦ Icc (-1) 1)
  have hcube_comp : IsCompact cube :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          (isCompact_univ_pi fun _ ↦ isCompact_Icc))))
  have hμ_mem : ∀ n, μSeq n ∈ cube := fun n ↦ by
    have h1 := hnorm_one n
    have ha : 0 ≤ ∑ i, |(μSeq n).2.1 i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hb : 0 ≤ ∑ j, |(μSeq n).2.2.1 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hc : 0 ≤ ∑ k, (|(μSeq n).2.2.2.1 k| + |(μSeq n).2.2.2.2 k|) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp only [normSum] at h1
    refine ⟨abs_le.1 (by linarith), fun i _ ↦ abs_le.1 ?_, fun j _ ↦ abs_le.1 ?_,
      fun k _ ↦ abs_le.1 ?_, fun k _ ↦ abs_le.1 ?_⟩
    · have := Finset.single_le_sum (f := fun i ↦ |(μSeq n).2.1 i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith [abs_nonneg (μSeq n).1]
    · have := Finset.single_le_sum (f := fun j ↦ |(μSeq n).2.2.1 j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      linarith [abs_nonneg (μSeq n).1]
    · have := Finset.single_le_sum (f := fun k ↦ |(μSeq n).2.2.2.1 k| + |(μSeq n).2.2.2.2 k|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
      linarith [abs_nonneg (μSeq n).1, abs_nonneg ((μSeq n).2.2.2.2 k)]
    · have := Finset.single_le_sum (f := fun k ↦ |(μSeq n).2.2.2.1 k| + |(μSeq n).2.2.2.2 k|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
      linarith [abs_nonneg (μSeq n).1, abs_nonneg ((μSeq n).2.2.2.1 k)]
  obtain ⟨μLim, _, ψ, hψ_mono, hμ_tendsto⟩ := hcube_comp.tendsto_subseq hμ_mem
  let r := μLim.1; let lg := μLim.2.1; let lh := μLim.2.2.1
  let lG := μLim.2.2.2.1; let lH := μLim.2.2.2.2
  have hr_t : Tendsto (fun n ↦ (μSeq (ψ n)).1) atTop (𝓝 r) :=
    continuous_fst.tendsto μLim |>.comp hμ_tendsto
  have hlg_t : ∀ i, Tendsto (fun n ↦ (μSeq (ψ n)).2.1 i) atTop (𝓝 (lg i)) := fun i ↦
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).tendsto μLim |>.comp hμ_tendsto
  have hlh_t : ∀ j, Tendsto (fun n ↦ (μSeq (ψ n)).2.2.1 j) atTop (𝓝 (lh j)) := fun j ↦
    ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto
      μLim |>.comp hμ_tendsto
  have hlG_t : ∀ k, Tendsto (fun n ↦ (μSeq (ψ n)).2.2.2.1 k) atTop (𝓝 (lG k)) := fun k ↦
    ((continuous_apply k).comp (continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).tendsto μLim |>.comp hμ_tendsto
  have hlH_t : ∀ k, Tendsto (fun n ↦ (μSeq (ψ n)).2.2.2.2 k) atTop (𝓝 (lH k)) := fun k ↦
    ((continuous_apply k).comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).tendsto μLim |>.comp hμ_tendsto
  have hnorm_lim : normSum μLim = 1 := by
    have hcont : Tendsto (fun n ↦ normSum (μSeq (ψ n))) atTop (𝓝 (normSum μLim)) :=
      (((hr_t.abs.add (tendsto_sum_nhds _ fun i _ ↦ (hlg_t i).abs)).add
        (tendsto_sum_nhds _ fun j _ ↦ (hlh_t j).abs)).add
        (tendsto_sum_nhds _ fun k _ ↦ (hlG_t k).abs.add (hlH_t k).abs))
    exact tendsto_nhds_unique hcont (by simp [hnorm_one])
  rw [M.isFritzJohnMStationary_def]
  refine ⟨hfeas, r, lg, lh, lG, lH, ge_of_tendsto' hr_t fun n ↦ inv_nonneg.2 (hN_pos (ψ n)).le,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hr0, hlg0, hlh0, hlG0, hlH0⟩
    have : normSum μLim = 0 := by simp [normSum, r, lg, lh, lG, lH, hr0, hlg0, hlh0, hlG0, hlH0]
    linarith
  · exact fun i hi ↦ tendsto_nhds_unique (hlg_t i) (by simp [μSeq, (hRaw_props _).1 i hi])
  · exact fun i _ ↦ ge_of_tendsto' (hlg_t i) fun n ↦
      mul_nonneg (inv_nonneg.2 (hN_pos (ψ n)).le) ((hRaw_props (ψ n)).2.1 i)
  · exact fun k hk ↦ tendsto_nhds_unique (hlG_t k) (by simp [μSeq, (hRaw_props _).2.2.1 k hk])
  · exact fun k hk ↦ tendsto_nhds_unique (hlH_t k) (by simp [μSeq, (hRaw_props _).2.2.2.1 k hk])
  · intro k _
    refine isClosed_mMultiplierPair.mem_of_tendsto ((hlG_t k).prodMk_nhds (hlH_t k))
      (Eventually.of_forall fun n ↦ ?_)
    have hpair := (hRaw_props (ψ n)).2.2.2.2.1 k
    have hinv_pos : 0 < (Nseq (ψ n))⁻¹ := inv_pos.2 (hN_pos (ψ n))
    simp only [Set.mem_ofPred_eq, μSeq, isMMultiplierPair_def] at hpair ⊢
    rcases hpair with ⟨h1, h2⟩ | h0
    · exact Or.inl ⟨mul_pos hinv_pos h1, mul_pos hinv_pos h2⟩
    · exact Or.inr (by linear_combination ((Nseq (ψ n))⁻¹ * (Nseq (ψ n))⁻¹) * h0)
  · have hzψ : Tendsto (fun n ↦ zN (ψ n)) atTop (𝓝 zStar) := hzN_tendsto.comp hψ_mono.tendsto_atTop
    have herr_t : Tendsto (fun n ↦ (Nseq (ψ n))⁻¹ •
        ∑ idx, (coordForm idx (zN (ψ n)) - coordForm idx zStar) • coordForm idx) atTop (𝓝 0) := by
      simp_rw [Finset.smul_sum]
      rw [show (0 : E →L[ℝ] ℝ) = ∑ _idx : Fin (Module.finrank ℝ E), (0 : E →L[ℝ] ℝ) by simp]
      refine tendsto_sum_nhds _ fun idx _ ↦ ?_
      have hcoef : Tendsto (fun n ↦ (Nseq (ψ n))⁻¹ *
          (coordForm idx (zN (ψ n)) - coordForm idx zStar)) atTop (𝓝 0) := by
        have hd : Tendsto (fun n ↦ coordForm idx (zN (ψ n)) - coordForm idx zStar)
            atTop (𝓝 0) := by
          simpa [sub_self] using
            (((coordForm idx).continuous.tendsto zStar).comp hzψ).sub_const (coordForm idx zStar)
        simpa using hr_t.mul hd
      simpa [smul_smul] using hcoef.smul_const (coordForm idx)
    have hlhs_t : Tendsto (fun n ↦
        (μSeq (ψ n)).1 • fderiv ℝ M.obj (zN (ψ n)) +
          (Nseq (ψ n))⁻¹ •
            ∑ idx, (coordForm idx (zN (ψ n)) - coordForm idx zStar) • coordForm idx +
          ∑ i ∈ M.indexIg zStar, (μSeq (ψ n)).2.1 i • fderiv ℝ (M.ineqCon i) (zN (ψ n)) +
          ∑ j, (μSeq (ψ n)).2.2.1 j • fderiv ℝ (M.eqCon j) (zN (ψ n)) -
          ∑ k, ((μSeq (ψ n)).2.2.2.1 k • fderiv ℝ (M.compG k) (zN (ψ n)) +
            (μSeq (ψ n)).2.2.2.2 k • fderiv ℝ (M.compH k) (zN (ψ n)))) atTop
        (𝓝 (r • fderiv ℝ M.obj zStar +
          ∑ i ∈ M.indexIg zStar, lg i • fderiv ℝ (M.ineqCon i) zStar +
          ∑ j, lh j • fderiv ℝ (M.eqCon j) zStar -
          ∑ k, (lG k • fderiv ℝ (M.compG k) zStar + lH k • fderiv ℝ (M.compH k) zStar))) := by
      have hf_t := hr_t.smul (((hf_sm.continuous_fderiv one_ne_zero).tendsto zStar).comp hzψ)
      have hg_t := tendsto_sum_nhds (M.indexIg zStar) fun i _ ↦
        (hlg_t i).smul ((((hg_sm i).continuous_fderiv one_ne_zero).tendsto zStar).comp hzψ)
      have hh_t := tendsto_sum_nhds Finset.univ fun j _ ↦
        (hlh_t j).smul ((((hh_sm j).continuous_fderiv one_ne_zero).tendsto zStar).comp hzψ)
      have hGH_t := tendsto_sum_nhds Finset.univ fun k _ ↦
        ((hlG_t k).smul ((((hG_sm k).continuous_fderiv one_ne_zero).tendsto zStar).comp hzψ)).add
        ((hlH_t k).smul ((((hH_sm k).continuous_fderiv one_ne_zero).tendsto zStar).comp hzψ))
      simpa [add_zero] using (((hf_t.add herr_t).add hg_t).add hh_t).sub hGH_t
    have hlhs_zero : ∀ n,
        (μSeq (ψ n)).1 • fderiv ℝ M.obj (zN (ψ n)) +
          (Nseq (ψ n))⁻¹ •
            ∑ idx, (coordForm idx (zN (ψ n)) - coordForm idx zStar) • coordForm idx +
          ∑ i ∈ M.indexIg zStar, (μSeq (ψ n)).2.1 i • fderiv ℝ (M.ineqCon i) (zN (ψ n)) +
          ∑ j, (μSeq (ψ n)).2.2.1 j • fderiv ℝ (M.eqCon j) (zN (ψ n)) -
          ∑ k, ((μSeq (ψ n)).2.2.2.1 k • fderiv ℝ (M.compG k) (zN (ψ n)) +
            (μSeq (ψ n)).2.2.2.2 k • fderiv ℝ (M.compH k) (zN (ψ n))) = 0 := fun n ↦ by
      have hsc := congrArg ((Nseq (ψ n))⁻¹ • ·) (hRaw_props (ψ n)).2.2.2.2.2
      simpa only [μSeq, smul_sub, smul_add, Finset.smul_sum, smul_smul, smul_zero] using hsc
    exact tendsto_nhds_unique hlhs_t (by simp [hlhs_zero])

/-- Mordukhovich necessary optimality condition (M-stationarity) for a smooth finite-dimensional
MPEC at a local minimizer satisfying `HasMPECNNAMCQ`. -/
theorem isMStationary_of_isLocalMinOn_of_hasMPECNNAMCQ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p q m : ℕ} {M : MPECProgram E p q m} {zStar : E}
    (hsm : M.IsSmooth) (hmin : IsLocalMinOn M.obj M.feasibleSet zStar)
    (hcq : M.HasMPECNNAMCQ zStar) :
    M.IsMStationary zStar :=
  (isFritzJohnMStationary_of_isLocalMinOn hsm hcq.1 hmin).isMStationary_of_hasMPECNNAMCQ hcq

/-- `HasMPECNNAMCQ` depends only on the constraint mappings of an `MPECProgram`, not on `obj`. -/
theorem hasMPECNNAMCQ_iff_of_constraints_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q m : ℕ} {M₁ M₂ : MPECProgram E p q m} {z : E}
    (hg : M₁.ineqCon = M₂.ineqCon) (hh : M₁.eqCon = M₂.eqCon)
    (hG : M₁.compG = M₂.compG) (hH : M₁.compH = M₂.compH) :
    M₁.HasMPECNNAMCQ z ↔ M₂.HasMPECNNAMCQ z := by
  simp only [hasMPECNNAMCQ_def, isFeasible_def, isAbnormalMMultiplier_def,
    indexIg_def, indexAlpha_def, indexBeta_def, indexGamma_def, hg, hh, hG, hH]

end MPECProgram

/-! ### Smoothness, Constraint Qualification, and Optimality Analysis for `(SVF)` -/

namespace BilevelProgram
variable {d l m : ℕ}

private lemma toSVFMPEC_obj (P : BilevelProgram d l m) :
    P.toSVFMPEC.obj = fun q ↦ P.upperObj (q.1, q.2.1) := rfl
private lemma toSVFMPEC_ineqCon_zero (P : BilevelProgram d l m) :
    P.toSVFMPEC.ineqCon 0 = fun q ↦ P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1) := rfl
private lemma toSVFMPEC_ineqCon_succ (P : BilevelProgram d l m) (i : Fin m) :
    P.toSVFMPEC.ineqCon i.succ = fun q ↦ P.lowerCon i (q.1, q.2.1) := rfl
private lemma toSVFMPEC_eqCon (P : BilevelProgram d l m) :
    P.toSVFMPEC.eqCon = fun j q ↦ P.kktMapY q.1 q.2.2.1 q.2.2.2 j := rfl
private lemma toSVFMPEC_compG (P : BilevelProgram d l m) :
    P.toSVFMPEC.compG = fun k q ↦ -P.lowerCon k (q.1, q.2.2.1) := rfl
private lemma toSVFMPEC_compH (P : BilevelProgram d l m) :
    P.toSVFMPEC.compH = fun k q ↦ q.2.2.2 k := rfl

private lemma toSVFBaseMPEC_obj (P : BilevelProgram d l m) (lam : ℝ) :
    (P.toSVFBaseMPEC lam).obj = fun q ↦
      P.upperObj (q.1, q.2.1) + lam * (P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1)) := rfl
private lemma toSVFBaseMPEC_ineqCon (P : BilevelProgram d l m) (lam : ℝ) :
    (P.toSVFBaseMPEC lam).ineqCon = fun i q ↦ P.lowerCon i (q.1, q.2.1) := rfl
private lemma toSVFBaseMPEC_eqCon (P : BilevelProgram d l m) (lam : ℝ) :
    (P.toSVFBaseMPEC lam).eqCon = fun j q ↦ P.kktMapY q.1 q.2.2.1 q.2.2.2 j := rfl
private lemma toSVFBaseMPEC_compG (P : BilevelProgram d l m) (lam : ℝ) :
    (P.toSVFBaseMPEC lam).compG = fun k q ↦ -P.lowerCon k (q.1, q.2.2.1) := rfl
private lemma toSVFBaseMPEC_compH (P : BilevelProgram d l m) (lam : ℝ) :
    (P.toSVFBaseMPEC lam).compH = fun k q ↦ q.2.2.2 k := rfl

private lemma IsLowerSmooth.svfConstraints_contDiff {P : BilevelProgram d l m}
    (hP : P.IsLowerSmooth) :
    ContDiff ℝ 1 (fun q : SVFPoint d l m ↦ P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1)) ∧
      (∀ i, ContDiff ℝ 1 (fun q : SVFPoint d l m ↦ P.lowerCon i (q.1, q.2.1))) ∧
      (∀ j, ContDiff ℝ 1 (fun q : SVFPoint d l m ↦ P.kktMapY q.1 q.2.2.1 q.2.2.2 j)) ∧
      (∀ k, ContDiff ℝ 1 (fun q : SVFPoint d l m ↦ -P.lowerCon k (q.1, q.2.2.1))) ∧
      (∀ k, ContDiff ℝ 1 (fun q : SVFPoint d l m ↦ q.2.2.2 k)) := by
  obtain ⟨hf, hg, _, _⟩ := (P.isLowerSmooth_def).1 hP
  have hxy : ContDiff ℝ 1 (fun q : SVFPoint d l m ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hxu : ContDiff ℝ 1 (fun q : SVFPoint d l m ↦ (q.1, q.2.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hxus : ContDiff ℝ 1 (fun q : SVFPoint d l m ↦ (q.1, q.2.2.1, q.2.2.2)) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  exact ⟨(hf.comp hxy).sub (hf.comp hxu), fun i ↦ (hg i).comp hxy, fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).contDiff.comp (hP.contDiff_kktMapY.comp hxus),
    fun k ↦ ((hg k).comp hxu).neg, fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k).contDiff.comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))⟩

/-- Under `BilevelProgram.IsSmooth`, `P.toSVFMPEC` is a smooth MPEC. -/
theorem IsSmooth.toSVFMPEC_isSmooth {P : BilevelProgram d l m} (hP : P.IsSmooth) :
    P.toSVFMPEC.IsSmooth := by
  obtain ⟨hF, hlow⟩ := (P.isSmooth_def).1 hP
  obtain ⟨hgap, hg_xy, hkkt, hG, hH⟩ := hlow.svfConstraints_contDiff
  rw [MPECProgram.isSmooth_def, P.toSVFMPEC_obj, P.toSVFMPEC_eqCon, P.toSVFMPEC_compG,
    P.toSVFMPEC_compH]
  refine ⟨hF.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)), ?_, hkkt, hG, hH⟩
  intro idx; refine Fin.cases ?_ ?_ idx
  · rw [P.toSVFMPEC_ineqCon_zero]; exact hgap
  · intro i; rw [P.toSVFMPEC_ineqCon_succ]; exact hg_xy i

/-- Under `BilevelProgram.IsSmooth`, `P.toSVFBaseMPEC lam` is a smooth MPEC for any `lam : ℝ`. -/
theorem IsSmooth.toSVFBaseMPEC_isSmooth {P : BilevelProgram d l m} (hP : P.IsSmooth) (lam : ℝ) :
    (P.toSVFBaseMPEC lam).IsSmooth := by
  obtain ⟨hF, hlow⟩ := (P.isSmooth_def).1 hP
  obtain ⟨hgap, hg_xy, hkkt, hG, hH⟩ := hlow.svfConstraints_contDiff
  rw [MPECProgram.isSmooth_def, P.toSVFBaseMPEC_obj, P.toSVFBaseMPEC_ineqCon,
    P.toSVFBaseMPEC_eqCon, P.toSVFBaseMPEC_compG, P.toSVFBaseMPEC_compH]
  exact ⟨(hF.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
    (contDiff_const.mul hgap), hg_xy, hkkt, hG, hH⟩

/-- No nonzero abnormal Mordukhovich multiplier constraint qualification (`MPEC-NNAMCQ`) for the
base constraint system `\widetilde{\mathcal{F}}` at `(x̄, ȳ, ū, s̄)`. -/
def HasSVFBaseNNAMCQ (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (P.toSVFBaseMPEC 0).HasMPECNNAMCQ (xBar, yBar, uBar, sBar)

/-- Definitional unfolding of `HasSVFBaseNNAMCQ`. -/
theorem hasSVFBaseNNAMCQ_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.HasSVFBaseNNAMCQ xBar yBar uBar sBar ↔
      (P.toSVFBaseMPEC 0).HasMPECNNAMCQ (xBar, yBar, uBar, sBar) := Iff.rfl

/-- `HasMPECNNAMCQ` of `toSVFBaseMPEC lam` is independent of the penalty parameter `lam`. -/
@[simp, grind =] theorem toSVFBaseMPEC_hasMPECNNAMCQ_iff (P : BilevelProgram d l m) (lam : ℝ)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar uBar : EuclideanSpace ℝ (Fin l))
    (sBar : EuclideanSpace ℝ (Fin m)) :
    (P.toSVFBaseMPEC lam).HasMPECNNAMCQ (xBar, yBar, uBar, sBar) ↔
      P.HasSVFBaseNNAMCQ xBar yBar uBar sBar :=
  (MPECProgram.hasMPECNNAMCQ_iff_of_constraints_eq
    (by rw [P.toSVFBaseMPEC_ineqCon, P.toSVFBaseMPEC_ineqCon])
    (by rw [P.toSVFBaseMPEC_eqCon, P.toSVFBaseMPEC_eqCon])
    (by rw [P.toSVFBaseMPEC_compG, P.toSVFBaseMPEC_compG])
    (by rw [P.toSVFBaseMPEC_compH, P.toSVFBaseMPEC_compH])).trans (hasSVFBaseNNAMCQ_def ..).symm

private lemma isSVFFeasible_of_mem_lowerSolSet {P : BilevelProgram d l m}
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)} (hy : y ∈ P.lowerSolSet x) (hkkt : P.IsLowerKKTPair x u s) :
    P.IsSVFFeasible x y u s := by
  obtain ⟨hy_feas, hy_min⟩ := (P.mem_lowerSolSet_iff x y).1 hy
  have hu_feas : P.IsLowerFeasible x u := ((P.isLowerKKTPair_def x u s).1 hkkt).1
  exact (P.isSVFFeasible_iff_isLowerKKTPair x y u s).2 ⟨hy_min u hu_feas, hkkt, hy_feas⟩

/-- Under lower-level smoothness and Lagrangian pseudoconvexity, every global optimal solution
`(x̄, ȳ)` of `(BP)` paired with a lower-level KKT pair `(ū, s̄)` of `(P_{x̄})` yields a global
optimal solution `(x̄, ȳ, ū, s̄)` of `(SVF)`. -/
theorem isSVFGlobalSol_of_isBPGlobalSol {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hsm : P.IsLowerSmooth)
    (hpseudo : P.HasPseudoconvexLagrangian) (hbp : P.IsBPGlobalSol xBar yBar)
    (hkkt : P.IsLowerKKTPair xBar uBar sBar) :
    P.IsSVFGlobalSol xBar yBar uBar sBar := by
  obtain ⟨hbp_feas, hbp_min⟩ := (P.isBPGlobalSol_def xBar yBar).1 hbp
  rw [P.isSVFGlobalSol_def, P.mem_svfSolSet_iff]
  refine ⟨(P.mem_svfFeasibleSet_iff _).2
    (isSVFFeasible_of_mem_lowerSolSet ((P.mem_bpFeasibleSet_iff _).1 hbp_feas) hkkt),
    fun q hq ↦ ?_⟩
  have hq_sol := P.mem_lowerSolSet_of_isSVFFeasible hsm hpseudo ((P.mem_svfFeasibleSet_iff q).1 hq)
  exact hbp_min (q.1, q.2.1) ((P.mem_bpFeasibleSet_iff _).2 hq_sol.2.1)

/-- Under lower-level smoothness and Lagrangian pseudoconvexity, every local optimal solution
`(x̄, ȳ)` of `(BP)` paired with a lower-level KKT pair `(ū, s̄)` of `(P_{x̄})` yields a local
optimal solution `(x̄, ȳ, ū, s̄)` of `(SVF)`. -/
theorem isSVFLocalSol_of_isBPLocalSol {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hsm : P.IsLowerSmooth)
    (hpseudo : P.HasPseudoconvexLagrangian) (hbp : P.IsBPLocalSol xBar yBar)
    (hkkt : P.IsLowerKKTPair xBar uBar sBar) :
    P.IsSVFLocalSol xBar yBar uBar sBar := by
  obtain ⟨hbp_feas, hbp_loc⟩ := (P.isBPLocalSol_def xBar yBar).1 hbp
  rw [P.isSVFLocalSol_def]
  refine ⟨(P.mem_svfFeasibleSet_iff _).2
    (isSVFFeasible_of_mem_lowerSolSet ((P.mem_bpFeasibleSet_iff _).1 hbp_feas) hkkt), ?_⟩
  let proj : SVFPoint d l m → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) :=
    fun q ↦ (q.1, q.2.1)
  have hproj_cont : Continuous proj := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hbp_loc ⊢
  filter_upwards [hproj_cont.continuousAt.eventually hbp_loc] with q hq hq_svf
  have hq_sol := P.mem_lowerSolSet_of_isSVFFeasible hsm hpseudo
    ((P.mem_svfFeasibleSet_iff q).1 hq_svf)
  exact hq ((P.mem_bpFeasibleSet_iff _).2 hq_sol.2.1)

/-- Under lower-level smoothness, Lagrangian pseudoconvexity, and local KKT-pair existence for
`(P_x)` on `U ∩ \mathcal{F}`, any optimal solution `(x̄, ȳ, ū, s̄)` of `(SVF)` on
`U × ℝ^{l+m}` projects to a local optimal solution `(x̄, ȳ)` of `(BP)`. -/
theorem isBPLocalSol_of_isSVFSolOn {P : BilevelProgram d l m}
    {U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hsm : P.IsLowerSmooth)
    (hpseudo : P.HasPseudoconvexLagrangian) (hU : U ∈ 𝓝 (xBar, yBar))
    (hsvf : P.IsSVFSolOn U xBar yBar uBar sBar)
    (hkkt : ∀ x y, (x, y) ∈ U ∩ P.bpFeasibleSet → ∃ u s, P.IsLowerKKTPair x u s) :
    P.IsBPLocalSol xBar yBar := by
  obtain ⟨_, hfeas_bar, hmin_U⟩ := (P.isSVFSolOn_iff U xBar yBar uBar sBar).1 hsvf
  have hyBar := (P.mem_lowerSolSet_of_isSVFFeasible hsm hpseudo hfeas_bar).2.1
  rw [P.isBPLocalSol_def]
  refine ⟨(P.mem_bpFeasibleSet_iff _).2 hyBar, ?_⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [hU] with ⟨x, y⟩ hxU hbp_xy
  obtain ⟨u, s, hus⟩ := hkkt x y ⟨hxU, hbp_xy⟩
  exact hmin_U x y u s hxU
    (isSVFFeasible_of_mem_lowerSolSet ((P.mem_bpFeasibleSet_iff (x, y)).1 hbp_xy) hus)

private lemma lift_abnormalMMultiplier_toSVFMPEC {P : BilevelProgram d l m}
    {qBar : SVFPoint d l m} {M : MPECProgram (SVFPoint d l m) m l m}
    (hMg : M.ineqCon = (P.toSVFBaseMPEC 0).ineqCon)
    (hMh : M.eqCon = (P.toSVFBaseMPEC 0).eqCon)
    (hMG : M.compG = (P.toSVFBaseMPEC 0).compG)
    (hMH : M.compH = (P.toSVFBaseMPEC 0).compH)
    {c0 : ℝ} {lg : Fin m → ℝ} {lh : Fin l → ℝ} {lG lH : Fin m → ℝ}
    (hc0_off : (0 : Fin (m + 1)) ∉ P.toSVFMPEC.indexIg qBar → c0 = 0)
    (hc0_nn : 0 ≤ c0)
    (hig0 : ∀ i, i ∉ M.indexIg qBar → lg i = 0)
    (hignn : ∀ i ∈ M.indexIg qBar, 0 ≤ lg i)
    (hgam : ∀ k ∈ M.indexGamma qBar, lG k = 0)
    (halp : ∀ k ∈ M.indexAlpha qBar, lH k = 0)
    (hbet : ∀ k ∈ M.indexBeta qBar, IsMMultiplierPair (lG k) (lH k))
    (heq : c0 • fderiv ℝ (P.toSVFMPEC.ineqCon 0) qBar +
      ∑ i ∈ M.indexIg qBar, lg i • fderiv ℝ (M.ineqCon i) qBar +
      ∑ j, lh j • fderiv ℝ (M.eqCon j) qBar -
      ∑ k, (lG k • fderiv ℝ (M.compG k) qBar + lH k • fderiv ℝ (M.compH k) qBar) = 0) :
    P.toSVFMPEC.IsAbnormalMMultiplier qBar (Fin.cons (α := fun _ ↦ ℝ) c0 lg) lh lG lH := by
  have hg_eq : ∀ i : Fin m, P.toSVFMPEC.ineqCon i.succ = M.ineqCon i := fun i ↦ by
    rw [P.toSVFMPEC_ineqCon_succ, hMg, P.toSVFBaseMPEC_ineqCon]
  have hh_eq : P.toSVFMPEC.eqCon = M.eqCon := by
    rw [P.toSVFMPEC_eqCon, hMh, P.toSVFBaseMPEC_eqCon]
  have hsucc : ∀ i : Fin m, i.succ ∈ P.toSVFMPEC.indexIg qBar ↔ i ∈ M.indexIg qBar := fun i ↦ by
    rw [MPECProgram.mem_indexIg_iff, MPECProgram.mem_indexIg_iff, hg_eq i]
  have hG_eq : M.compG = P.toSVFMPEC.compG := by
    rw [hMG, P.toSVFBaseMPEC_compG, P.toSVFMPEC_compG]
  have hH_eq : M.compH = P.toSVFMPEC.compH := by
    rw [hMH, P.toSVFBaseMPEC_compH, P.toSVFMPEC_compH]
  have hoff : ∀ idx : Fin (m + 1), idx ∉ P.toSVFMPEC.indexIg qBar →
      Fin.cons (α := fun _ ↦ ℝ) c0 lg idx = 0 := by
    intro idx; refine Fin.cases ?_ ?_ idx
    · simpa using hc0_off
    · intro i hi; simpa using hig0 i fun hi' ↦ hi ((hsucc i).2 hi')
  rw [P.toSVFMPEC.isAbnormalMMultiplier_def]
  refine ⟨hoff, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx; refine Fin.cases ?_ ?_ idx
    · intro _; simpa using hc0_nn
    · intro i hi; simpa using hignn i ((hsucc i).1 hi)
  · simpa only [MPECProgram.indexGamma_def, hG_eq, hH_eq] using hgam
  · simpa only [MPECProgram.indexAlpha_def, hG_eq, hH_eq] using halp
  · simpa only [MPECProgram.indexBeta_def, hG_eq, hH_eq] using hbet
  · have hs1 : ∑ idx ∈ P.toSVFMPEC.indexIg qBar,
        (Fin.cons (α := fun _ ↦ ℝ) c0 lg idx) • fderiv ℝ (P.toSVFMPEC.ineqCon idx) qBar =
        ∑ idx, (Fin.cons (α := fun _ ↦ ℝ) c0 lg idx) • fderiv ℝ (P.toSVFMPEC.ineqCon idx) qBar :=
      Finset.sum_subset (Finset.subset_univ _) fun idx _ hidx ↦ by rw [hoff idx hidx, zero_smul]
    have hs2 : ∑ i ∈ M.indexIg qBar, lg i • fderiv ℝ (M.ineqCon i) qBar =
        ∑ i, lg i • fderiv ℝ (M.ineqCon i) qBar :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hig0 i hi, zero_smul]
    rw [hs1, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hg_eq, ← hs2, hh_eq, ← hG_eq, ← hH_eq]
    exact heq

/-- Under lower-level smoothness and Lagrangian pseudoconvexity, `MPEC-NNAMCQ` for `(SVF)` is
violated at every feasible point `(x̄, ȳ, ū, s̄)`. -/
theorem not_toSVFMPEC_hasMPECNNAMCQ {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hsm : P.IsLowerSmooth)
    (hpseudo : P.HasPseudoconvexLagrangian) (hfeas : P.IsSVFFeasible xBar yBar uBar sBar) :
    ¬ P.toSVFMPEC.HasMPECNNAMCQ (xBar, yBar, uBar, sBar) := by
  set qBar : SVFPoint d l m := (xBar, yBar, uBar, sBar)
  intro hcq
  have hbase_cq : (P.toSVFBaseMPEC 0).HasMPECNNAMCQ qBar := by
    rw [MPECProgram.hasMPECNNAMCQ_def]
    refine ⟨(P.toSVFBaseMPEC_isFeasible_iff 0 xBar yBar uBar sBar).2 hfeas.isSVFBaseFeasible,
      fun lg lh lG lH habn ↦ ?_⟩
    obtain ⟨hig0, hignn, hgam, halp, hbet, heq⟩ :=
      ((P.toSVFBaseMPEC 0).isAbnormalMMultiplier_def qBar lg lh lG lH).1 habn
    have habn_ext := lift_abnormalMMultiplier_toSVFMPEC rfl rfl rfl rfl (c0 := (0 : ℝ))
      (fun _ ↦ rfl) le_rfl hig0 hignn hgam halp hbet (by simpa using heq)
    have hzero :=
      ((P.toSVFMPEC.hasMPECNNAMCQ_def qBar).1 hcq).2 (Fin.cons (0 : ℝ) lg) lh lG lH habn_ext
    exact ⟨funext fun i ↦ by simpa using congrFun hzero.1 i.succ,
      hzero.2.1, hzero.2.2.1, hzero.2.2.2⟩
  let Mgap : MPECProgram (SVFPoint d l m) m l m :=
    { P.toSVFBaseMPEC 0 with
      obj := fun q ↦ P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1) }
  have hMgap_sm : Mgap.IsSmooth := by
    obtain ⟨hgap, hg_xy, hkkt, hG, hH⟩ := hsm.svfConstraints_contDiff
    rw [MPECProgram.isSmooth_def]
    exact ⟨hgap, by simpa [Mgap, P.toSVFBaseMPEC_ineqCon] using hg_xy,
      by simpa [Mgap, P.toSVFBaseMPEC_eqCon] using hkkt,
      by simpa [Mgap, P.toSVFBaseMPEC_compG] using hG,
      by simpa [Mgap, P.toSVFBaseMPEC_compH] using hH⟩
  have hMgap_cq : Mgap.HasMPECNNAMCQ qBar :=
    (MPECProgram.hasMPECNNAMCQ_iff_of_constraints_eq rfl rfl rfl rfl).2 hbase_cq
  have hgap_bar : P.lowerObj (xBar, yBar) - P.lowerObj (xBar, uBar) = 0 :=
    sub_eq_zero.2 (P.mem_lowerSolSet_of_isSVFFeasible hsm hpseudo hfeas).2.2
  have hMgap_min : IsLocalMinOn Mgap.obj Mgap.feasibleSet qBar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun q hq ↦ ?_
    have hq_base : P.IsSVFBaseFeasible q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      rw [← P.toSVFBaseMPEC_isFeasible_iff 0]
      simpa only [MPECProgram.mem_feasibleSet_iff, MPECProgram.isFeasible_def, Mgap] using hq
    have hle := (P.mem_lowerSolSet_of_isSVFBaseFeasible hsm hpseudo hq_base).2
    change P.lowerObj (xBar, yBar) - P.lowerObj (xBar, uBar) ≤
      P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1)
    linarith
  obtain ⟨_, lg, lh, lG, lH, hig0, hignn, hgam, halp, hbet, heq⟩ :=
    (Mgap.isMStationary_def qBar).1
      (MPECProgram.isMStationary_of_isLocalMinOn_of_hasMPECNNAMCQ hMgap_sm hMgap_min hMgap_cq)
  have h0_mem : (0 : Fin (m + 1)) ∈ P.toSVFMPEC.indexIg qBar := by
    rw [MPECProgram.mem_indexIg_iff, P.toSVFMPEC_ineqCon_zero]; exact hgap_bar
  have habn_one := lift_abnormalMMultiplier_toSVFMPEC (M := Mgap) rfl rfl rfl rfl (c0 := (1 : ℝ))
    (fun h0 ↦ (h0 h0_mem).elim) zero_le_one hig0 hignn hgam halp hbet
    (by simpa [one_smul, P.toSVFMPEC_ineqCon_zero, Mgap] using heq)
  have hzero :=
    ((P.toSVFMPEC.hasMPECNNAMCQ_def qBar).1 hcq).2 (Fin.cons (1 : ℝ) lg) lh lG lH habn_one
  exact one_ne_zero (α := ℝ) (by simpa using congrFun hzero.1 (0 : Fin (m + 1)))

/-- Under lower-level smoothness and Lagrangian pseudoconvexity, if `(VP)` is partially calm at a
local solution `(x̄, ȳ)` and `(x̄, ȳ, ū, s̄)` is a local solution of `(SVF)`, then `(SVF)` is
partially calm at `(x̄, ȳ, ū, s̄)`. -/
theorem isSVFPartiallyCalmAt_of_isVPPartiallyCalmAt {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hsm : P.IsLowerSmooth)
    (hpseudo : P.HasPseudoconvexLagrangian) (hvp : P.IsVPLocalSol xBar yBar)
    (hsvf : P.IsSVFLocalSol xBar yBar uBar sBar) (hcalm : P.IsVPPartiallyCalmAt xBar yBar) :
    P.IsSVFPartiallyCalmAt xBar yBar uBar sBar := by
  have hyBar : yBar ∈ P.lowerSolSet xBar :=
    (P.isVPFeasible_iff_mem_lowerSolSet xBar yBar).1
      ((P.mem_vpFeasibleSet_iff _).1 ((P.isVPLocalSol_def xBar yBar).1 hvp).1)
  have huBar : uBar ∈ P.lowerSolSet xBar :=
    (P.mem_lowerSolSet_of_isSVFFeasible hsm hpseudo
      ((P.mem_svfFeasibleSet_iff _).1 ((P.isSVFLocalSol_def xBar yBar uBar sBar).1 hsvf).1)).1
  have hVy : P.lowerValue xBar = P.lowerObj (xBar, yBar) :=
    (P.lowerValue_eq_of_mem_lowerSolSet hyBar).2.1
  have hVu : P.lowerValue xBar = P.lowerObj (xBar, uBar) :=
    (P.lowerValue_eq_of_mem_lowerSolSet huBar).2.1
  obtain ⟨μ, hμ_pos, hev⟩ := (P.isVPPartiallyCalmAt_def xBar yBar).1 hcalm
  rw [P.isSVFPartiallyCalmAt_def]
  refine ⟨μ, hμ_pos, ?_⟩
  let proj : SVFPoint d l m → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) :=
    fun q ↦ (q.1, q.2.1)
  have hproj_cont : Continuous proj := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [hproj_cont.continuousAt.eventually hev] with q hq hq_base
  have hbase := (P.mem_svfBaseFeasibleSet_iff q).1 hq_base
  obtain ⟨hu_sol, hfu_le⟩ := P.mem_lowerSolSet_of_isSVFBaseFeasible hsm hpseudo hbase
  have hVq : P.lowerValue q.1 = P.lowerObj (q.1, q.2.2.1) :=
    (P.lowerValue_eq_of_mem_lowerSolSet hu_sol).2.1
  have hineq := hq (-(P.lowerObj (q.1, q.2.1) - P.lowerValue q.1))
    ((P.isSVFBaseFeasible_def q.1 q.2.1 q.2.2.1 q.2.2.2).1 hbase).2.2 (by linarith)
  have habs : |-(P.lowerObj (q.1, q.2.1) - P.lowerValue q.1)| =
      P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1) := by
    rw [abs_neg, hVq, abs_of_nonneg (sub_nonneg.2 hfu_le)]
  rw [habs] at hineq
  change P.upperObj (xBar, yBar) + μ * (P.lowerObj (xBar, yBar) - P.lowerObj (xBar, uBar)) ≤
    P.upperObj (q.1, q.2.1) + μ * (P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1))
  have hbar_zero : P.lowerObj (xBar, yBar) - P.lowerObj (xBar, uBar) = 0 := by linarith
  rw [hbar_zero, mul_zero, add_zero]
  exact hineq

section SVFSlice
variable {φ : SVFPoint d l m → ℝ} {xBar : EuclideanSpace ℝ (Fin d)}
  {yBar uBar : EuclideanSpace ℝ (Fin l)} {sBar : EuclideanSpace ℝ (Fin m)}

private lemma fderiv_svf_fst (hφ : DifferentiableAt ℝ φ (xBar, yBar, uBar, sBar))
    (dx : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ φ (xBar, yBar, uBar, sBar) (dx, 0, 0, 0) =
      fderiv ℝ (fun x ↦ φ (x, yBar, uBar, sBar)) xBar dx := by
  have hcomp : HasFDerivAt (fun x ↦ φ (x, yBar, uBar, sBar)) _ xBar :=
    hφ.hasFDerivAt.comp xBar (((ContinuousLinearMap.id ℝ _).hasFDerivAt).prodMk
      (hasFDerivAt_const (yBar, uBar, sBar) xBar))
  rw [hcomp.fderiv]; rfl

private lemma fderiv_svf_snd (hφ : DifferentiableAt ℝ φ (xBar, yBar, uBar, sBar))
    (dy : EuclideanSpace ℝ (Fin l)) :
    fderiv ℝ φ (xBar, yBar, uBar, sBar) (0, dy, 0, 0) =
      fderiv ℝ (fun y ↦ φ (xBar, y, uBar, sBar)) yBar dy := by
  have hcomp : HasFDerivAt (fun y ↦ φ (xBar, y, uBar, sBar)) _ yBar :=
    hφ.hasFDerivAt.comp yBar ((hasFDerivAt_const xBar yBar).prodMk
      (((ContinuousLinearMap.id ℝ _).hasFDerivAt).prodMk (hasFDerivAt_const (uBar, sBar) yBar)))
  rw [hcomp.fderiv]; rfl

private lemma fderiv_svf_trd (hφ : DifferentiableAt ℝ φ (xBar, yBar, uBar, sBar))
    (du : EuclideanSpace ℝ (Fin l)) :
    fderiv ℝ φ (xBar, yBar, uBar, sBar) (0, 0, du, 0) =
      fderiv ℝ (fun u ↦ φ (xBar, yBar, u, sBar)) uBar du := by
  have hcomp : HasFDerivAt (fun u ↦ φ (xBar, yBar, u, sBar)) _ uBar :=
    hφ.hasFDerivAt.comp uBar ((hasFDerivAt_const xBar uBar).prodMk
      ((hasFDerivAt_const yBar uBar).prodMk
        (((ContinuousLinearMap.id ℝ _).hasFDerivAt).prodMk (hasFDerivAt_const sBar uBar))))
  rw [hcomp.fderiv]; rfl

private lemma fderiv_svf_fth (hφ : DifferentiableAt ℝ φ (xBar, yBar, uBar, sBar))
    (ds : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ φ (xBar, yBar, uBar, sBar) (0, 0, 0, ds) =
      fderiv ℝ (fun s ↦ φ (xBar, yBar, uBar, s)) sBar ds := by
  have hcomp : HasFDerivAt (fun s ↦ φ (xBar, yBar, uBar, s)) _ sBar :=
    hφ.hasFDerivAt.comp sBar ((hasFDerivAt_const xBar sBar).prodMk
      ((hasFDerivAt_const yBar sBar).prodMk
        ((hasFDerivAt_const uBar sBar).prodMk (ContinuousLinearMap.id ℝ _).hasFDerivAt)))
  rw [hcomp.fderiv]; rfl

end SVFSlice

private lemma fderiv_kktMapY_s_single (P : BilevelProgram d l m)
    (xBar : EuclideanSpace ℝ (Fin d)) (uBar : EuclideanSpace ℝ (Fin l))
    (sBar : EuclideanSpace ℝ (Fin m)) (k : Fin m) (j : Fin l) :
    fderiv ℝ (fun s ↦ P.kktMapY xBar uBar s j) sBar (EuclideanSpace.single k 1) =
      P.lowerConGradY k xBar uBar j := by
  have hkkt_lin : (fun s : EuclideanSpace ℝ (Fin m) ↦ P.kktMapY xBar uBar s j) =
      fun s ↦ P.lowerGradY xBar uBar j +
        ∑ k', (P.lowerConGradY k' xBar uBar j •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k') s := by
    ext s; simp [P.kktMapY_def, mul_comm]
  have hsum_fd := MPECProgram.hasFDerivAt_fun_sum Finset.univ fun k' _ ↦
    (P.lowerConGradY k' xBar uBar j •
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k').hasFDerivAt (x := sBar)
  have hfd : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin m) ↦ P.kktMapY xBar uBar s j)
      (∑ k', P.lowerConGradY k' xBar uBar j •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k') sBar := by
    rw [hkkt_lin]
    convert (hasFDerivAt_const (E := EuclideanSpace ℝ (Fin m))
      (P.lowerGradY xBar uBar j) sBar).add hsum_fd using 1
    exact (zero_add _).symm
  rw [hfd.fderiv]
  simp [PiLp.single_apply]

private lemma toSVFBaseMPEC_stationarity_s_and_y {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} {lam0 : ℝ}
    {lam : Fin m → ℝ} {lh : Fin l → ℝ} {μg μs : Fin m → ℝ} (hsm : P.IsSmooth)
    (heval : ∀ v : SVFPoint d l m,
      fderiv ℝ (P.toSVFBaseMPEC lam0).obj (xBar, yBar, uBar, sBar) v +
        ∑ i ∈ P.activeSet xBar yBar,
          lam i * fderiv ℝ ((P.toSVFBaseMPEC lam0).ineqCon i) (xBar, yBar, uBar, sBar) v +
        ∑ j, lh j * fderiv ℝ ((P.toSVFBaseMPEC lam0).eqCon j) (xBar, yBar, uBar, sBar) v -
        ∑ k, (μg k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compG k) (xBar, yBar, uBar, sBar) v +
          μs k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compH k) (xBar, yBar, uBar, sBar) v) = 0) :
    (∀ k, μs k = ⟪P.lowerConGradY k xBar uBar, WithLp.toLp 2 lh⟫_ℝ) ∧
      P.upperGradY xBar yBar + lam0 • P.lowerGradY xBar yBar +
        ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradY i xBar yBar = 0 := by
  set qBar : SVFPoint d l m := (xBar, yBar, uBar, sBar)
  obtain ⟨hF_sm, hlow_sm⟩ := (P.isSmooth_def).1 hsm
  obtain ⟨hf_sm, _, _, _⟩ := (P.isLowerSmooth_def).1 hlow_sm
  obtain ⟨hf_d, hg_d, hkkt_d, hG_d, hH_d⟩ :=
    (MPECProgram.isSmooth_def (P.toSVFBaseMPEC lam0)).1 (hsm.toSVFBaseMPEC_isSmooth lam0)
  refine ⟨fun k ↦ ?_, ext_inner_right ℝ fun dy ↦ ?_⟩
  · let ds : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single k 1
    have h0 := heval (0, 0, 0, ds)
    have hobj_s : fderiv ℝ (P.toSVFBaseMPEC lam0).obj qBar (0, 0, 0, ds) = 0 := by
      rw [fderiv_svf_fth (hf_d.differentiable one_ne_zero qBar) ds, P.toSVFBaseMPEC_obj]; simp
    have hineq_s : ∀ i ∈ P.activeSet xBar yBar,
        lam i * fderiv ℝ ((P.toSVFBaseMPEC lam0).ineqCon i) qBar (0, 0, 0, ds) = 0 := fun i _ ↦ by
      rw [fderiv_svf_fth ((hg_d i).differentiable one_ne_zero qBar) ds,
        P.toSVFBaseMPEC_ineqCon]; simp
    have hG_s : ∀ k', μg k' * fderiv ℝ ((P.toSVFBaseMPEC lam0).compG k') qBar (0, 0, 0, ds) =
        0 := fun k' ↦ by
      rw [fderiv_svf_fth ((hG_d k').differentiable one_ne_zero qBar) ds,
        P.toSVFBaseMPEC_compG]; simp
    have hH_s : ∀ k', μs k' * fderiv ℝ ((P.toSVFBaseMPEC lam0).compH k') qBar (0, 0, 0, ds) =
        μs k' * ds k' := fun k' ↦ by
      rw [fderiv_svf_fth ((hH_d k').differentiable one_ne_zero qBar) ds, P.toSVFBaseMPEC_compH]
      exact congrArg (μs k' * ·)
        (DFunLike.congr_fun (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k').hasFDerivAt.fderiv ds)
    have heq_s : ∀ j, fderiv ℝ ((P.toSVFBaseMPEC lam0).eqCon j) qBar (0, 0, 0, ds) =
        P.lowerConGradY k xBar uBar j := fun j ↦ by
      rw [fderiv_svf_fth ((hkkt_d j).differentiable one_ne_zero qBar) ds, P.toSVFBaseMPEC_eqCon]
      exact P.fderiv_kktMapY_s_single xBar uBar sBar k j
    rw [hobj_s, Finset.sum_eq_zero hineq_s] at h0
    simp only [heq_s, hG_s, hH_s, zero_add] at h0
    have hsum_ds : ∑ k', μs k' * ds k' = μs k := by simp [ds, PiLp.single_apply]
    have hinner : ∑ j, lh j * P.lowerConGradY k xBar uBar j =
        ⟪P.lowerConGradY k xBar uBar, WithLp.toLp 2 lh⟫_ℝ := by simp [PiLp.inner_apply]
    linarith
  · rw [inner_zero_left]
    have h0 := heval (0, dy, 0, 0)
    have hobj_y : fderiv ℝ (P.toSVFBaseMPEC lam0).obj qBar (0, dy, 0, 0) =
        ⟪P.upperGradY xBar yBar + lam0 • P.lowerGradY xBar yBar, dy⟫_ℝ := by
      rw [fderiv_svf_snd (hf_d.differentiable one_ne_zero qBar) dy, P.toSVFBaseMPEC_obj]
      have hF_y := (DifferentiableAt.snd_slice
        ((hF_sm.differentiable one_ne_zero) (xBar, yBar))).hasFDerivAt
      have hf_y := (DifferentiableAt.snd_slice
        ((hf_sm.differentiable one_ne_zero) (xBar, yBar))).hasFDerivAt
      have hfd : HasFDerivAt (fun y ↦ P.upperObj (xBar, y) +
          lam0 * (P.lowerObj (xBar, y) - P.lowerObj (xBar, uBar))) _ yBar :=
        hF_y.add ((hf_y.sub_const _).const_mul lam0)
      dsimp only; rw [hfd.fderiv]
      simp [P.upperGradY_def, P.lowerGradY_def, inner_add_left, real_inner_smul_left]
    have hineq_y : ∀ i, fderiv ℝ ((P.toSVFBaseMPEC lam0).ineqCon i) qBar (0, dy, 0, 0) =
        ⟪P.lowerConGradY i xBar yBar, dy⟫_ℝ := fun i ↦ by
      rw [fderiv_svf_snd ((hg_d i).differentiable one_ne_zero qBar) dy,
        P.toSVFBaseMPEC_ineqCon, P.lowerConGradY_def, inner_grad₂_eq_fderiv]
    have heq_y : ∀ j, fderiv ℝ ((P.toSVFBaseMPEC lam0).eqCon j) qBar (0, dy, 0, 0) = 0 := fun j ↦ by
      rw [fderiv_svf_snd ((hkkt_d j).differentiable one_ne_zero qBar) dy,
        P.toSVFBaseMPEC_eqCon]; simp
    have hG_y : ∀ k, fderiv ℝ ((P.toSVFBaseMPEC lam0).compG k) qBar (0, dy, 0, 0) = 0 := fun k ↦ by
      rw [fderiv_svf_snd ((hG_d k).differentiable one_ne_zero qBar) dy, P.toSVFBaseMPEC_compG]; simp
    have hH_y : ∀ k, fderiv ℝ ((P.toSVFBaseMPEC lam0).compH k) qBar (0, dy, 0, 0) = 0 := fun k ↦ by
      rw [fderiv_svf_snd ((hH_d k).differentiable one_ne_zero qBar) dy, P.toSVFBaseMPEC_compH]; simp
    rw [hobj_y] at h0
    simp only [hineq_y, heq_y, hG_y, hH_y, mul_zero, add_zero, sub_zero,
      Finset.sum_const_zero, inner_add_left, sum_inner, real_inner_smul_left] at h0 ⊢
    exact h0

private lemma isMStationarySVF_of_toSVFBaseMPEC_isMStationary {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} {lam0 : ℝ}
    (hsm : P.IsSmooth) (hfeas : P.IsSVFFeasible xBar yBar uBar sBar)
    (hlam0 : 0 ≤ lam0) (hcomp0 : lam0 * (P.lowerObj (xBar, yBar) - P.lowerObj (xBar, uBar)) = 0)
    (hm : (P.toSVFBaseMPEC lam0).IsMStationary (xBar, yBar, uBar, sBar)) :
    P.IsMStationarySVF xBar yBar uBar sBar := by
  set qBar : SVFPoint d l m := (xBar, yBar, uBar, sBar)
  obtain ⟨hF_sm, hlow_sm⟩ := (P.isSmooth_def).1 hsm
  obtain ⟨hf_sm, _, _, _⟩ := (P.isLowerSmooth_def).1 hlow_sm
  obtain ⟨hf_d_opt, hg_d_opt, hkkt_d_opt, hG_d_opt, hH_d_opt⟩ :=
    (MPECProgram.isSmooth_def (P.toSVFBaseMPEC lam0)).1 (hsm.toSVFBaseMPEC_isSmooth lam0)
  obtain ⟨_, lam, lh, μg, μs, hig0, hignn, hgam, halp, hbet, heq⟩ :=
    ((P.toSVFBaseMPEC lam0).isMStationary_def qBar).1 hm
  rw [P.toSVFBaseMPEC_indexIg] at hig0 hignn heq
  rw [P.toSVFBaseMPEC_indexGamma] at hgam
  rw [P.toSVFBaseMPEC_indexAlpha] at halp
  rw [P.toSVFBaseMPEC_indexBeta] at hbet
  have heval : ∀ v : SVFPoint d l m,
      fderiv ℝ (P.toSVFBaseMPEC lam0).obj qBar v +
        ∑ i ∈ P.activeSet xBar yBar, lam i * fderiv ℝ ((P.toSVFBaseMPEC lam0).ineqCon i) qBar v +
        ∑ j, lh j * fderiv ℝ ((P.toSVFBaseMPEC lam0).eqCon j) qBar v -
        ∑ k, (μg k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compG k) qBar v +
          μs k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compH k) qBar v) = 0 := fun v ↦ by
    have hv := DFunLike.congr_fun heq v
    simpa only [add_apply, sub_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply] using hv
  let μPhi : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 lh
  obtain ⟨hμs_eq, hy_eq⟩ := toSVFBaseMPEC_stationarity_s_and_y hsm heval
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦
    if hi : i ∈ P.activeSet xBar yBar then hignn i hi else by rw [hig0 i hi]
  have hμg_off : ∀ k, k ∉ P.activeSet xBar uBar → μg k = 0 := fun k hk ↦ by
    have hcomp_u := ((P.isSVFFeasible_def xBar yBar uBar sBar).1 hfeas).2.2.1
    have huniv := P.indexIg_union_indexI0_union_indexIs hcomp_u
    rw [P.indexIg_union_indexI0 fun i ↦ (hcomp_u i).1] at huniv
    exact hgam k ((Finset.mem_union.1 (huniv.symm ▸ Finset.mem_univ k)).resolve_left hk)
  have hx_eq : P.upperGradX xBar yBar + lam0 • (P.lowerGradX xBar yBar - P.lowerGradX xBar uBar) +
      ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradX i xBar yBar +
      P.kktJacXAdjoint xBar uBar sBar μPhi +
      ∑ i ∈ P.activeSet xBar uBar, μg i • P.lowerConGradX i xBar uBar = 0 := by
    refine ext_inner_right ℝ fun dx ↦ ?_
    rw [inner_zero_left]
    have h0 := heval (dx, 0, 0, 0)
    have hobj_x : fderiv ℝ (P.toSVFBaseMPEC lam0).obj qBar (dx, 0, 0, 0) =
        ⟪P.upperGradX xBar yBar + lam0 • (P.lowerGradX xBar yBar - P.lowerGradX xBar uBar),
          dx⟫_ℝ := by
      rw [fderiv_svf_fst (hf_d_opt.differentiable one_ne_zero qBar) dx, P.toSVFBaseMPEC_obj]
      have hF_x := (DifferentiableAt.fst_slice
        ((hF_sm.differentiable one_ne_zero) (xBar, yBar))).hasFDerivAt
      have hf_y_x := (DifferentiableAt.fst_slice
        ((hf_sm.differentiable one_ne_zero) (xBar, yBar))).hasFDerivAt
      have hf_u_x := (DifferentiableAt.fst_slice
        ((hf_sm.differentiable one_ne_zero) (xBar, uBar))).hasFDerivAt
      have hfd : HasFDerivAt (fun x ↦ P.upperObj (x, yBar) +
          lam0 * (P.lowerObj (x, yBar) - P.lowerObj (x, uBar))) _ xBar :=
        hF_x.add ((hf_y_x.sub hf_u_x).const_mul lam0)
      dsimp only; rw [hfd.fderiv]
      simp [P.upperGradX_def, P.lowerGradX_def, inner_add_left, inner_sub_left,
        real_inner_smul_left]
    have hineq_x : ∀ i, fderiv ℝ ((P.toSVFBaseMPEC lam0).ineqCon i) qBar (dx, 0, 0, 0) =
        ⟪P.lowerConGradX i xBar yBar, dx⟫_ℝ := fun i ↦ by
      rw [fderiv_svf_fst ((hg_d_opt i).differentiable one_ne_zero qBar) dx,
        P.toSVFBaseMPEC_ineqCon, P.lowerConGradX_def, inner_grad₁_eq_fderiv]
    have heq_x : ∑ j, lh j * fderiv ℝ ((P.toSVFBaseMPEC lam0).eqCon j) qBar (dx, 0, 0, 0) =
        ⟪P.kktJacXAdjoint xBar uBar sBar μPhi, dx⟫_ℝ := by
      have hkkt_x0 := ((hlow_sm.contDiff_kktMapY.differentiable one_ne_zero)
        (xBar, uBar, sBar)).hasFDerivAt.comp xBar
          (((ContinuousLinearMap.id ℝ _).hasFDerivAt).prodMk
            (hasFDerivAt_const (uBar, sBar) xBar))
      have hkkt_x : HasFDerivAt (fun x ↦ P.kktMapY x uBar sBar) _ xBar := hkkt_x0
      have hj : ∀ j, fderiv ℝ ((P.toSVFBaseMPEC lam0).eqCon j) qBar (dx, 0, 0, 0) =
          (fderiv ℝ (fun x ↦ P.kktMapY x uBar sBar) xBar dx) j := fun j ↦ by
        rw [fderiv_svf_fst ((hkkt_d_opt j).differentiable one_ne_zero qBar) dx,
          P.toSVFBaseMPEC_eqCon]
        have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).hasFDerivAt.comp xBar hkkt_x
        have hc : HasFDerivAt (fun x ↦ P.kktMapY x uBar sBar j) _ xBar := hc0
        dsimp only; rw [hc.fderiv, hkkt_x.fderiv]; rfl
      simp_rw [hj, P.inner_kktJacXAdjoint_left]
      simp [μPhi, PiLp.inner_apply, mul_comm]
    have hGH_x : -∑ k, (μg k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compG k) qBar (dx, 0, 0, 0) +
        μs k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compH k) qBar (dx, 0, 0, 0)) =
        ⟪∑ k ∈ P.activeSet xBar uBar, μg k • P.lowerConGradX k xBar uBar, dx⟫_ℝ := by
      have hterm : ∀ k, μg k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compG k) qBar (dx, 0, 0, 0) +
          μs k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compH k) qBar (dx, 0, 0, 0) =
          -(μg k * ⟪P.lowerConGradX k xBar uBar, dx⟫_ℝ) := fun k ↦ by
        rw [fderiv_svf_fst ((hG_d_opt k).differentiable one_ne_zero qBar) dx,
          fderiv_svf_fst ((hH_d_opt k).differentiable one_ne_zero qBar) dx,
          P.toSVFBaseMPEC_compG, P.toSVFBaseMPEC_compH]
        dsimp only; rw [fderiv_fun_neg]; simp [P.lowerConGradX_def]
      simp_rw [hterm, Finset.sum_neg_distrib, neg_neg]
      rw [← Finset.sum_subset (Finset.subset_univ (P.activeSet xBar uBar))
        fun k _ hk ↦ by rw [hμg_off k hk, zero_mul]]
      simp [sum_inner, real_inner_smul_left]
    rw [hobj_x, heq_x, sub_eq_add_neg, hGH_x] at h0
    simp only [hineq_x, inner_add_left, sum_inner, real_inner_smul_left] at h0 ⊢
    exact h0
  have hu_eq : -(lam0 • P.lowerGradY xBar uBar) +
      ∑ i ∈ P.activeSet xBar uBar, μg i • P.lowerConGradY i xBar uBar +
      P.kktJacUAdjoint xBar uBar sBar μPhi = 0 := by
    refine ext_inner_right ℝ fun du ↦ ?_
    rw [inner_zero_left]
    have h0 := heval (0, 0, du, 0)
    have hobj_u : fderiv ℝ (P.toSVFBaseMPEC lam0).obj qBar (0, 0, du, 0) =
        ⟪-(lam0 • P.lowerGradY xBar uBar), du⟫_ℝ := by
      rw [fderiv_svf_trd (hf_d_opt.differentiable one_ne_zero qBar) du, P.toSVFBaseMPEC_obj]
      have hf_u := (DifferentiableAt.snd_slice
        ((hf_sm.differentiable one_ne_zero) (xBar, uBar))).hasFDerivAt
      have hfd : HasFDerivAt (fun u ↦ P.upperObj (xBar, yBar) +
          lam0 * (P.lowerObj (xBar, yBar) - P.lowerObj (xBar, u))) _ uBar :=
        (hasFDerivAt_const (P.upperObj (xBar, yBar)) uBar).add
          (((hasFDerivAt_const (P.lowerObj (xBar, yBar)) uBar).sub hf_u).const_mul lam0)
      dsimp only; rw [hfd.fderiv]
      simp [P.lowerGradY_def, inner_neg_left, real_inner_smul_left]
    have hineq_u : ∀ i, fderiv ℝ ((P.toSVFBaseMPEC lam0).ineqCon i) qBar (0, 0, du, 0) = 0 :=
      fun i ↦ by
        rw [fderiv_svf_trd ((hg_d_opt i).differentiable one_ne_zero qBar) du,
          P.toSVFBaseMPEC_ineqCon]; simp
    have heq_u : ∑ j, lh j * fderiv ℝ ((P.toSVFBaseMPEC lam0).eqCon j) qBar (0, 0, du, 0) =
        ⟪P.kktJacUAdjoint xBar uBar sBar μPhi, du⟫_ℝ := by
      have hemb : HasFDerivAt (fun u ↦ (xBar, u, sBar)) _ uBar :=
        (hasFDerivAt_const xBar uBar).prodMk
          (((ContinuousLinearMap.id ℝ _).hasFDerivAt).prodMk (hasFDerivAt_const sBar uBar))
      have hkkt_u0 := ((hlow_sm.contDiff_kktMapY.differentiable one_ne_zero)
        (xBar, uBar, sBar)).hasFDerivAt.comp uBar hemb
      have hkkt_u : HasFDerivAt (fun u ↦ P.kktMapY xBar u sBar) _ uBar := hkkt_u0
      have hj : ∀ j, fderiv ℝ ((P.toSVFBaseMPEC lam0).eqCon j) qBar (0, 0, du, 0) =
          (fderiv ℝ (fun u ↦ P.kktMapY xBar u sBar) uBar du) j := fun j ↦ by
        rw [fderiv_svf_trd ((hkkt_d_opt j).differentiable one_ne_zero qBar) du,
          P.toSVFBaseMPEC_eqCon]
        have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).hasFDerivAt.comp uBar hkkt_u
        have hc : HasFDerivAt (fun u ↦ P.kktMapY xBar u sBar j) _ uBar := hc0
        dsimp only; rw [hc.fderiv, hkkt_u.fderiv]; rfl
      simp_rw [hj, P.inner_kktJacUAdjoint_left]
      simp [μPhi, PiLp.inner_apply, mul_comm]
    have hGH_u : -∑ k, (μg k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compG k) qBar (0, 0, du, 0) +
        μs k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compH k) qBar (0, 0, du, 0)) =
        ⟪∑ k ∈ P.activeSet xBar uBar, μg k • P.lowerConGradY k xBar uBar, du⟫_ℝ := by
      have hterm : ∀ k, μg k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compG k) qBar (0, 0, du, 0) +
          μs k * fderiv ℝ ((P.toSVFBaseMPEC lam0).compH k) qBar (0, 0, du, 0) =
          -(μg k * ⟪P.lowerConGradY k xBar uBar, du⟫_ℝ) := fun k ↦ by
        rw [fderiv_svf_trd ((hG_d_opt k).differentiable one_ne_zero qBar) du,
          fderiv_svf_trd ((hH_d_opt k).differentiable one_ne_zero qBar) du,
          P.toSVFBaseMPEC_compG, P.toSVFBaseMPEC_compH]
        dsimp only; rw [fderiv_fun_neg]; simp [P.lowerConGradY_def]
      simp_rw [hterm, Finset.sum_neg_distrib, neg_neg]
      rw [← Finset.sum_subset (Finset.subset_univ (P.activeSet xBar uBar))
        fun k _ hk ↦ by rw [hμg_off k hk, zero_mul]]
      simp [sum_inner, real_inner_smul_left]
    rw [hobj_u, heq_u, sub_eq_add_neg, hGH_u] at h0
    simp only [hineq_u, mul_zero, Finset.sum_const_zero, add_zero,
      inner_add_left, sum_inner, real_inner_smul_left] at h0 ⊢
    linarith
  rw [P.isMStationarySVF_def]
  refine ⟨lam0, lam, μPhi, μg, ?_, fun i hi ↦ ?_⟩
  · rw [P.isWStationarySVFWith_def]
    exact ⟨hfeas, hlam0, hlam_nn, hcomp0, hx_eq, hy_eq, hu_eq, hgam,
      fun i hi ↦ by rw [← hμs_eq i]; exact halp i hi⟩
  · have hb := (isMMultiplierPair_def _ _).1 (hbet i hi)
    rwa [hμs_eq i] at hb

/-- Under smoothness, partial calmness, and `MPEC-NNAMCQ` for the base constraint system
`\widetilde{\mathcal{F}}`, every local optimal solution `(x̄, ȳ, ū, s̄)` of `(SVF)` is an
M-stationary point of `(SVF)`. -/
theorem isMStationarySVF_of_isSVFLocalSol {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hsm : P.IsSmooth)
    (hloc : P.IsSVFLocalSol xBar yBar uBar sBar)
    (hcalm : P.IsSVFPartiallyCalmAt xBar yBar uBar sBar)
    (hcq : P.HasSVFBaseNNAMCQ xBar yBar uBar sBar) :
    P.IsMStationarySVF xBar yBar uBar sBar := by
  obtain ⟨hfeas_mem, hmin_svf⟩ := (P.isSVFLocalSol_def xBar yBar uBar sBar).1 hloc
  have hfeas := (P.mem_svfFeasibleSet_iff (xBar, yBar, uBar, sBar)).1 hfeas_mem
  have hgap_le := ((P.isSVFFeasible_def xBar yBar uBar sBar).1 hfeas).1
  rcases lt_or_eq_of_le hgap_le with hgap_lt | hgap_eq
  · have hgap_cont := (hsm.isLowerSmooth.svfConstraints_contDiff).1.continuous
    have hev_neg : ∀ᶠ q : SVFPoint d l m in 𝓝 (xBar, yBar, uBar, sBar),
        P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1) < 0 :=
      (hgap_cont.tendsto (xBar, yBar, uBar, sBar)) (Iio_mem_nhds hgap_lt)
    have hmin_base0 : IsLocalMinOn (P.toSVFBaseMPEC 0).obj (P.toSVFBaseMPEC 0).feasibleSet
        (xBar, yBar, uBar, sBar) := by
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin_svf ⊢
      filter_upwards [hmin_svf, hev_neg] with q hq hneg hq_base
      have hbase_f : P.IsSVFBaseFeasible q.1 q.2.1 q.2.2.1 q.2.2.2 :=
        (P.toSVFBaseMPEC_isFeasible_iff 0 q.1 q.2.1 q.2.2.1 q.2.2.2).1
          (((P.toSVFBaseMPEC 0).mem_feasibleSet_iff q).1 hq_base)
      have hsvf_f : q ∈ P.svfFeasibleSet := (P.mem_svfFeasibleSet_iff q).2
        ((P.isSVFFeasible_def q.1 q.2.1 q.2.2.1 q.2.2.2).2
          ⟨hneg.le, ((P.isSVFBaseFeasible_def q.1 q.2.1 q.2.2.1 q.2.2.2).1 hbase_f)⟩)
      simpa [P.toSVFBaseMPEC_obj] using hq hsvf_f
    have hm0 := MPECProgram.isMStationary_of_isLocalMinOn_of_hasMPECNNAMCQ
      (hsm.toSVFBaseMPEC_isSmooth 0) hmin_base0 ((P.hasSVFBaseNNAMCQ_def _ _ _ _).1 hcq)
    exact isMStationarySVF_of_toSVFBaseMPEC_isMStationary hsm hfeas le_rfl (zero_mul _) hm0
  · obtain ⟨lam, hlam_pos, hmin_lam⟩ := (P.isSVFPartiallyCalmAt_def xBar yBar uBar sBar).1 hcalm
    have hmin_mpec : IsLocalMinOn (P.toSVFBaseMPEC lam).obj (P.toSVFBaseMPEC lam).feasibleSet
        (xBar, yBar, uBar, sBar) := by
      have hfset : (P.toSVFBaseMPEC lam).feasibleSet = P.svfBaseFeasibleSet := by
        ext ⟨x, y, u, s⟩
        rw [MPECProgram.mem_feasibleSet_iff, P.mem_svfBaseFeasibleSet_iff,
          P.toSVFBaseMPEC_isFeasible_iff]
      rw [P.toSVFBaseMPEC_obj, hfset]
      exact hmin_lam
    have hcq_lam : (P.toSVFBaseMPEC lam).HasMPECNNAMCQ (xBar, yBar, uBar, sBar) :=
      (P.toSVFBaseMPEC_hasMPECNNAMCQ_iff lam xBar yBar uBar sBar).2 hcq
    have hm_lam := MPECProgram.isMStationary_of_isLocalMinOn_of_hasMPECNNAMCQ
      (hsm.toSVFBaseMPEC_isSmooth lam) hmin_mpec hcq_lam
    exact isMStationarySVF_of_toSVFBaseMPEC_isMStationary hsm hfeas hlam_pos.le
      (by rw [hgap_eq, mul_zero]) hm_lam

end BilevelProgram

end Papers.arxiv_2510_16818
