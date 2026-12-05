module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Schicho, Ayush Kumar Tewari, Audie
   Warren, "Positivity sets of hinge functions", arXiv:2503.13512 (v1),
   https://arxiv.org/abs/2503.13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13512.Defs
public import Papers.arxiv_2503_13512.SectorFan

import PaperLib.Topology.PL.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Homogeneous Hinge Functions in Dimension 2

This module proves the classification of positively homogeneous piecewise-affine functions in
$\mathbb{R}^2$ that are hinge functions, formalized under standard Lean axioms.

## Main declarations

* `IsHingeFunction.exists_centSymm_posHomog_add_inner`: every positively homogeneous hinge
  function on `EuclideanSpace ℝ (Fin d)` decomposes as $s(x) + \langle e, x \rangle$ with $s$
  piecewise affine, centrally symmetric, and positively homogeneous.
* `IsHingeFunction.of_centSymm_posHomog_piecewiseAffine`: every continuous, centrally symmetric,
  positively homogeneous, piecewise-affine function on `EuclideanSpace ℝ (Fin 2)` is a hinge
  function.
* `isHingeFunction_iff_exists_centSymm_posHomog_add_inner`: combined equivalence characterizing
  2D positively homogeneous hinge functions.

## Source correspondence

Read against `hinges.tex` (`arXiv:2503.13512v1`):

* §5 (Lemma 2, lines 302–310):
  `IsHingeFunction.exists_centSymm_posHomog_add_inner`,
  `IsHingeFunction.of_centSymm_posHomog_piecewiseAffine`, and
  `isHingeFunction_iff_exists_centSymm_posHomog_add_inner`.
-/


public section

open Set
open scoped Topology

namespace Papers.arxiv_2503_13512

section Classification

private theorem continuousAffineMap_decomp_apply' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →ᴬ[ℝ] ℝ) (x : E) : L x = L.contLinear x + L 0 := by
  simpa only [Pi.add_apply, Function.const_apply] using congrFun L.decomp x

private theorem tendsto_affine_smul_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →ᴬ[ℝ] ℝ) (x : E) :
    Filter.Tendsto (fun n : ℕ => L (((n : ℝ) + 1) • x) / ((n : ℝ) + 1))
      Filter.atTop (𝓝 (L.contLinear x)) := by
  have h0 : Filter.Tendsto (fun n : ℕ => L 0 * ((1 : ℝ) / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 (L 0 * 0)) := tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero] at h0
  have heq : (fun n : ℕ => L (((n : ℝ) + 1) • x) / ((n : ℝ) + 1)) =
      (fun n : ℕ => L.contLinear x + L 0 * ((1 : ℝ) / ((n : ℝ) + 1))) := by
    ext n; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [continuousAffineMap_decomp_apply', map_smul, smul_eq_mul]; field_simp [hn]
  rw [heq]; simpa using tendsto_const_nhds.add h0

private theorem tendsto_sum_fin {k : ℕ} {f : Fin k → ℕ → ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, Filter.Tendsto (f i) Filter.atTop (𝓝 (l i))) :
    Filter.Tendsto (fun n => ∑ i : Fin k, f i n) Filter.atTop (𝓝 (∑ i : Fin k, l i)) := by
  induction k with
  | zero => simp
  | succ k ih => simp_rw [Fin.sum_univ_succ]; exact (hf 0).add (ih fun i => hf i.succ)

private noncomputable def euclideanInnerVec {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d => L (EuclideanSpace.single j 1))

private theorem euclideanInnerVec_inner {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (euclideanInnerVec L) x = L x := by
  have hx : x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hL : L x = ∑ j : Fin d, x j * L (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hx]; simp [map_sum, map_smul, smul_eq_mul]
  rw [PiLp.inner_apply, hL]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [RCLike.inner_apply, conj_trivial, euclideanInnerVec, WithLp.ofLp_toLp]

/-- Forward direction of the homogeneous hinge classification lemma on `EuclideanSpace ℝ (Fin d)`:
any positively homogeneous hinge function decomposes as `s x + inner ℝ e x` where `s` is
piecewise affine, even (centrally symmetric), and positively homogeneous of degree `1`. -/
theorem IsHingeFunction.exists_centSymm_posHomog_add_inner {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsHingeFunction f)
    (hf_hom : MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) f) :
    ∃ (s : EuclideanSpace ℝ (Fin d) → ℝ) (e : EuclideanSpace ℝ (Fin d)),
      TauCeti.IsPiecewiseAffineOn s Set.univ ∧ Function.Even s ∧
        MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) s ∧
        ∀ x, f x = s x + inner ℝ e x := by
  rw [isHingeFunction_iff_fin] at hf
  obtain ⟨k₁, k₂, L₀, L₁, L₂, hf_eq⟩ := hf
  let s : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    (∑ i : Fin k₁, |(L₁ i).contLinear x|) - (∑ j : Fin k₂, |(L₂ j).contLinear x|)
  have hs_hinge : IsHingeFunction s := by
    rw [isHingeFunction_iff_fin]
    exact ⟨k₁, k₂, 0, fun i => (L₁ i).contLinear.toContinuousAffineMap,
      fun j => (L₂ j).contLinear.toContinuousAffineMap, fun x => by simp [s]⟩
  have hs_symm : Function.Even s := fun x => by simp only [s, map_neg, abs_neg]
  have hs_hom : MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) s := by
    intro r hr x
    rw [Real.rpow_one]
    simp only [s, map_smul, smul_eq_mul, abs_mul, abs_of_pos hr, ← Finset.mul_sum, mul_sub]
  refine ⟨s, euclideanInnerVec L₀.contLinear,
    hs_hinge.isPiecewiseAffineOn, hs_symm, hs_hom, fun x => ?_⟩
  have ht1 : Filter.Tendsto (fun n : ℕ => f (((n : ℝ) + 1) • x) / ((n : ℝ) + 1))
      Filter.atTop (𝓝 (f x)) := by
    have heq : (fun n : ℕ => f (((n : ℝ) + 1) • x) / ((n : ℝ) + 1)) = fun _ => f x := by
      ext n; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [hf_hom (by positivity) x, Real.rpow_one, mul_div_cancel_left₀ _ hn]
    rw [heq]; exact tendsto_const_nhds
  have ht_abs : ∀ {k : ℕ} (Ls : Fin k → EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ),
      Filter.Tendsto (fun n : ℕ => ∑ i : Fin k, |Ls i (((n : ℝ) + 1) • x)| / ((n : ℝ) + 1))
        Filter.atTop (𝓝 (∑ i : Fin k, |(Ls i).contLinear x|)) := fun Ls => by
    refine tendsto_sum_fin fun i => ?_
    refine ((continuous_abs.tendsto _).comp (tendsto_affine_smul_div (Ls i) x)).congr fun n => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [Function.comp_apply, abs_div, abs_of_pos hn]
  have ht2 : Filter.Tendsto (fun n : ℕ => f (((n : ℝ) + 1) • x) / ((n : ℝ) + 1))
      Filter.atTop (𝓝 (L₀.contLinear x + s x)) := by
    have hcomb := ((tendsto_affine_smul_div L₀ x).add (ht_abs L₁)).sub (ht_abs L₂)
    have hlim_eq : L₀.contLinear x + (∑ i : Fin k₁, |(L₁ i).contLinear x|) -
        (∑ j : Fin k₂, |(L₂ j).contLinear x|) = L₀.contLinear x + s x := by dsimp [s]; ring
    rw [hlim_eq] at hcomb
    exact hcomb.congr fun n => by simp only [hf_eq, add_div, sub_div, Finset.sum_div]
  rw [tendsto_nhds_unique ht1 ht2, euclideanInnerVec_inner]; ring

private structure IsSectorFan (e : EuclideanSpace ℝ (Fin 2)) {m : ℕ}
    (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) : Prop where
  left_eq : u 0 = perpLeft e
  right_eq : u (Fin.last m) = -perpLeft e
  inner_pos : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r)
  det2_nonneg_of_le : ∀ r s : Fin (m + 1), r ≤ s → 0 ≤ det2 (u r) (u s)
  det2_succ_pos : ∀ i : Fin m, 0 < i.1 → i.1 + 1 < m → 0 < det2 (u i.castSucc) (u i.succ)

private theorem isHingeFunction_of_sectorFan_linear
    {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0) :
    ∀ (m : ℕ) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)),
      IsSectorFan e u →
      ∀ (ℓ : Fin m → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (s : EuclideanSpace ℝ (Fin 2) → ℝ),
        Function.Even s →
        (∀ i : Fin m, ∀ x ∈ closedSector (u i.castSucc) (u i.succ), s x = ℓ i x) →
        IsHingeFunction s := by
  intro m; induction m with
  | zero =>
    intro u hfan
    exfalso
    have h0 : perpLeft e = -perpLeft e := by
      calc perpLeft e = u 0 := hfan.left_eq.symm
        _ = u (Fin.last 0) := rfl
        _ = -perpLeft e := hfan.right_eq
    have hperp : perpLeft e = 0 := by
      have : (2 : ℝ) • perpLeft e = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp h0
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    exact perpLeft_ne_zero he hperp
  | succ n ih =>
    cases n with
    | zero =>
      intro u hfan ℓ s hs_symm hagree
      have hcov : closedSector (u (0 : Fin 1).castSucc) (u (0 : Fin 1).succ) =
          {x | 0 ≤ inner ℝ e x} := by
        have h0 : u (0 : Fin 1).castSucc = perpLeft e := hfan.left_eq
        have h1 : u (0 : Fin 1).succ = -perpLeft e := hfan.right_eq
        rw [h0, h1, closedSector_perpLeft_neg_perpLeft]
      have hℓ0 : ℓ 0 (perpLeft e) = 0 := by
        have h1 := hagree 0 (perpLeft e) (by rw [hcov]; exact (inner_perpLeft_right e).ge)
        have h2 := hagree 0 (-perpLeft e)
          (by rw [hcov]; simp [inner_neg_right, inner_perpLeft_right])
        rw [hs_symm.eq, h1, map_neg] at h2; linarith
      obtain ⟨c, hc⟩ := continuousLinearMap_eq_smul_det2CLM_of_apply_eq_zero
        (perpLeft_ne_zero he) (ℓ 0) hℓ0
      let L_e : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := (det2CLM (perpLeft e)).toContinuousAffineMap
      have hLe : ∀ y, L_e y = inner ℝ e y := fun y => by
        change det2CLM (perpLeft e) y = inner ℝ e y; rw [det2CLM_apply, det2_perpLeft_apply]
      have hs_eq : s = c • (fun x => |L_e x|) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, hLe]
        by_cases hx : 0 ≤ inner ℝ e x
        · rw [hagree 0 x (by rw [hcov]; exact hx), hc x, det2_perpLeft_apply, abs_of_nonneg hx]
        · have hnx : 0 ≤ inner ℝ e (-x) := by rw [inner_neg_right]; linarith
          rw [← hs_symm.eq x, hagree 0 (-x) (by rw [hcov]; exact hnx), hc (-x),
            det2_perpLeft_apply, inner_neg_right, abs_of_neg (lt_of_not_ge hx)]
      rw [hs_eq]; exact (isHingeFunction_abs_continuousAffineMap L_e).smul c
    | succ k =>
      intro u hfan ℓ s hs_symm hagree
      let u0 : EuclideanSpace ℝ (Fin 2) := u 0
      let u1 : EuclideanSpace ℝ (Fin 2) := u ⟨1, by omega⟩
      let u2 : EuclideanSpace ℝ (Fin 2) := u ⟨2, by omega⟩
      have hu1_in : 0 < inner ℝ e u1 :=
        hfan.inner_pos ⟨1, by omega⟩ Nat.zero_lt_one (Nat.succ_lt_succ (Nat.zero_lt_succ k))
      have hu1_ne : u1 ≠ 0 := fun h => by
        rw [h, inner_zero_right] at hu1_in; exact lt_irrefl 0 hu1_in
      have h01 : 0 < det2 u0 u1 := by
        rw [show u0 = perpLeft e from hfan.left_eq, det2_perpLeft_apply]; exact hu1_in
      have h12 : 0 < det2 u1 u2 := by
        cases k with
        | zero =>
          change 0 < det2 (u ⟨1, by omega⟩) (u (Fin.last 2))
          rw [hfan.right_eq, det2_apply_neg_perpLeft]; exact hu1_in
        | succ k' =>
          exact hfan.det2_succ_pos ⟨1, by omega⟩ Nat.zero_lt_one
            (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ k')))
      have h02 : 0 ≤ det2 u0 u2 := hfan.det2_nonneg_of_le 0 ⟨2, by omega⟩ (Fin.zero_le _)
      let i0 : Fin (k + 2) := ⟨0, by omega⟩
      let i1 : Fin (k + 2) := ⟨1, by omega⟩
      have hdiff_u1 : (ℓ i1 - ℓ i0) u1 = 0 := by
        rw [sub_apply, ← hagree i1 u1 (left_mem_closedSector h12.le),
          ← hagree i0 u1 (right_mem_closedSector h01.le), sub_self]
      obtain ⟨d, hd⟩ := continuousLinearMap_eq_smul_det2CLM_of_apply_eq_zero
        hu1_ne (ℓ i1 - ℓ i0) hdiff_u1
      let c : ℝ := d / 2
      let α : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := det2CLM u1
      let s' : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => s x - c * |α x|
      have hs'_symm : Function.Even s' := fun x => by
        simp only [s', hs_symm.eq x, map_neg, abs_neg]
      let idx : Fin (k + 2) → Fin (k + 3) := Fin.cons 0 (fun j : Fin (k + 1) => j.succ.succ)
      have hidx_mono : Monotone idx := by
        intro a b hab; rw [Fin.le_iff_val_le_val] at hab ⊢
        induction a using Fin.cases with
        | zero => simp [idx]
        | succ a' =>
          induction b using Fin.cases with
          | zero => exact absurd hab (by simp)
          | succ b' => simp only [idx, Fin.cons_succ, Fin.val_succ] at hab ⊢; omega
      let u' : Fin (k + 2) → EuclideanSpace ℝ (Fin 2) := fun r => u (idx r)
      have hfan' : IsSectorFan e u' := by
        refine ⟨hfan.left_eq, ?_, ?_, fun r s hrs => hfan.det2_nonneg_of_le _ _ (hidx_mono hrs), ?_⟩
        · have hidx_last : idx (Fin.last (k + 1)) = Fin.last (k + 2) := Fin.ext (by simp [idx])
          change u (idx (Fin.last (k + 1))) = -perpLeft e; rw [hidx_last]; exact hfan.right_eq
        · intro r hr1 hr2; revert hr1 hr2
          refine Fin.cases (fun hr1 _ => by simp at hr1) (fun j _ hr2 => ?_) r
          exact hfan.inner_pos j.succ.succ (by simp) (by simp at hr2; simp; omega)
        · intro i hi1 hi2; revert hi1 hi2
          refine Fin.cases (fun hi1 _ => by simp at hi1) (fun j _ hi2 => ?_) i
          have hcast : idx j.castSucc.succ = j.succ.succ.castSucc := Fin.ext (by simp [idx])
          have hsucc : idx j.succ.succ = j.succ.succ.succ := Fin.ext (by simp [idx])
          dsimp [u']; rw [hcast, hsucc]
          exact hfan.det2_succ_pos j.succ.succ (by simp) (by simp at hi2; simp; omega)
      let ℓ' : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        Fin.cons ((1 / 2 : ℝ) • (ℓ i0 + ℓ i1)) (fun j : Fin k => ℓ j.succ.succ - c • α)
      have hagree' : ∀ i : Fin (k + 1), ∀ x ∈ closedSector (u' i.castSucc) (u' i.succ),
          s' x = ℓ' i x := by
        intro i x
        refine Fin.cases (fun hxi => ?_) (fun j hxi => ?_) i
        · have hc0 : u' (0 : Fin (k + 1)).castSucc = u0 := rfl
          have hs0 : u' (0 : Fin (k + 1)).succ = u2 := rfl
          rw [hc0, hs0, ← closedSector_union_closedSector h01 h12 h02] at hxi
          have hlin : ℓ' 0 x = (1 / 2 : ℝ) * (ℓ i0 x + ℓ i1 x) := by simp [ℓ']; ring
          have hdiff_x : ℓ i1 x - ℓ i0 x = (2 * c) * det2 u1 x := by
            have := hd x; rw [sub_apply] at this
            have hc2 : 2 * c = d := by dsimp [c]; ring
            rw [hc2]; exact this
          rcases hxi with hx0 | hx1
          · have hα_nonpos : α x ≤ 0 := by
              have hle : 0 ≤ det2 x u1 := hx0.2; dsimp [α]; rw [det2CLM_apply, det2_swap]; linarith
            dsimp [s']; rw [hagree i0 x hx0, abs_of_nonpos hα_nonpos, hlin]
            dsimp [α]; rw [det2CLM_apply]; linarith
          · have hα_nonneg : 0 ≤ α x := hx1.1
            dsimp [s']; rw [hagree i1 x hx1, abs_of_nonneg hα_nonneg, hlin]
            dsimp [α]; rw [det2CLM_apply]; linarith
        · have hc_j : u' j.succ.castSucc = u j.succ.succ.castSucc :=
            congrArg u (Fin.ext (by simp [idx]))
          have hs_j : u' j.succ.succ = u j.succ.succ.succ :=
            congrArg u (Fin.ext (by simp [idx]))
          rw [hc_j, hs_j] at hxi
          have hdet_j : 0 < det2 (u j.succ.succ.castSucc) (u j.succ.succ.succ) := by
            by_cases hjlast : j.1 + 1 = k
            · have hlast_eq : j.succ.succ.succ = Fin.last (k + 2) := Fin.ext (by simp [hjlast])
              rw [hlast_eq, hfan.right_eq, det2_apply_neg_perpLeft]
              exact hfan.inner_pos j.succ.succ.castSucc (by simp) (by simp)
            · exact hfan.det2_succ_pos j.succ.succ (by simp) (by simp; omega)
          obtain ⟨a, b, ha, hb, hx_eq⟩ := (mem_closedSector_iff_exists_nonneg_smul hdet_j x).mp hxi
          have hα_nonneg : 0 ≤ α x := by
            dsimp [α]; rw [det2CLM_apply, hx_eq, det2_add_right, det2_smul_right, det2_smul_right]
            exact add_nonneg
              (mul_nonneg ha (hfan.det2_nonneg_of_le _ _
                (Fin.le_iff_val_le_val.mpr (Nat.le_add_left 1 (j.1 + 1)))))
              (mul_nonneg hb (hfan.det2_nonneg_of_le _ _
                (Fin.le_iff_val_le_val.mpr (Nat.le_add_left 1 (j.1 + 1 + 1)))))
          dsimp [s', ℓ']
          rw [Fin.cons_succ, sub_apply, smul_apply, smul_eq_mul,
            hagree j.succ.succ x hxi, abs_of_nonneg hα_nonneg]
      have hs_eq : s = s' + c • (fun x => |α.toContinuousAffineMap x|) := by ext x; simp [s']
      rw [hs_eq]
      exact (ih u' hfan' ℓ' s' hs'_symm hagree').add
        ((isHingeFunction_abs_continuousAffineMap α.toContinuousAffineMap).smul c)

private theorem exists_conic_polyhedral_cover {m₀ : ℕ}
    {P : Fin m₀ → Set (EuclideanSpace ℝ (Fin 2))}
    {A : Fin m₀ → EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ}
    {n : Fin m₀ → ℕ} {g : ∀ j : Fin m₀, Fin (n j) → EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ}
    (hg : ∀ j, P j = {x | ∀ i, g j i x ≤ 0}) (hP_cov : (⋃ j, P j) = Set.univ)
    {s : EuclideanSpace ℝ (Fin 2) → ℝ} (hs_hom : MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) s)
    (hP_eq : ∀ j, ∀ x ∈ P j, s x = A j x) :
    let J := {j : Fin m₀ // (0 : EuclideanSpace ℝ (Fin 2)) ∈ P j}
    let C : J → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun j => {x | ∀ i : Fin (n j.1), g j.1 i 0 = 0 → (g j.1 i).contLinear x ≤ 0}
    (⋃ j : J, C j) = Set.univ ∧ ∀ j : J, ∀ x ∈ C j, s x = (A j.1).contLinear x := by
  classical
  intro J C
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    choose f hf using fun k : ℕ =>
      Set.mem_iUnion.mp (hP_cov ▸ Set.mem_univ ((1 / ((k : ℝ) + 1)) • x))
    obtain ⟨j₀, hjinf⟩ := Finite.exists_infinite_fiber f
    have hjset : (f ⁻¹' {j₀}).Infinite := Set.infinite_coe_iff.mp hjinf
    have hsmul_val : ∀ (i : Fin (n j₀)) (t : ℝ),
        g j₀ i (t • x) = t * (g j₀ i).contLinear x + g j₀ i 0 := fun i t => by
      rw [continuousAffineMap_decomp_apply' (g j₀ i) (t • x), map_smul, smul_eq_mul]
    have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P j₀ := by
      rw [hg j₀]; intro i; by_contra hc
      have hpos : 0 < g j₀ i 0 := lt_of_not_ge hc
      obtain ⟨N, hN⟩ := exists_nat_gt (|(g j₀ i).contLinear x| / g j₀ i 0)
      obtain ⟨k, hkf, hNk⟩ := hjset.exists_gt N
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hle := (hg j₀ ▸ (by simpa [show f k = j₀ from hkf] using hf k :
        (1 / ((k : ℝ) + 1)) • x ∈ P j₀)) i
      rw [hsmul_val] at hle
      have hNlt : |(g j₀ i).contLinear x| / g j₀ i 0 < (k : ℝ) + 1 :=
        hN.trans (by exact_mod_cast Nat.lt_succ_of_lt hNk)
      have hbound : |(g j₀ i).contLinear x| / ((k : ℝ) + 1) < g j₀ i 0 := by
        rw [div_lt_iff₀ hkpos]; rw [div_lt_iff₀ hpos] at hNlt; linarith
      have hneg : -(g j₀ i 0) < (1 / ((k : ℝ) + 1)) * (g j₀ i).contLinear x :=
        neg_lt_of_abs_lt (by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
          simpa [div_eq_mul_inv, mul_comm] using hbound)
      linarith
    refine ⟨⟨j₀, h0mem⟩, fun i hi0 => ?_⟩
    obtain ⟨k, hkf⟩ := hjset.nonempty
    have hle := (hg j₀ ▸ (by simpa [show f k = j₀ from hkf] using hf k :
      (1 / ((k : ℝ) + 1)) • x ∈ P j₀)) i
    rw [hsmul_val, hi0, add_zero] at hle
    have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    nlinarith
  · intro j x hxC
    have hA0 : A j.1 0 = 0 := by rw [← hP_eq j.1 0 j.2, hs_hom.map_zero zero_lt_one]
    have hg0 : ∀ i : Fin (n j.1), g j.1 i 0 ≤ 0 := fun i => (hg j.1 ▸ j.2) i
    let bound : Fin (n j.1) → ℝ := fun i =>
      if g j.1 i 0 < 0 then (-g j.1 i 0) / (|(g j.1 i).contLinear x| + 1) else 1
    have hbound_pos : ∀ i, 0 < bound i := fun i => by
      dsimp [bound]; split_ifs with hlt
      · exact div_pos (neg_pos.mpr hlt) (by positivity)
      · exact zero_lt_one
    let t : ℝ := (insert 1 (Finset.univ.image bound)).min' (Finset.insert_nonempty _ _)
    have ht_pos : 0 < t := by
      rw [Finset.lt_min'_iff]; intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact zero_lt_one
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy'; exact hbound_pos i
    have ht_mem : t • x ∈ P j.1 := by
      rw [hg j.1]; intro i
      rw [continuousAffineMap_decomp_apply' (g j.1 i) (t • x), map_smul, smul_eq_mul]
      rcases (hg0 i).lt_or_eq with hlt | heq
      · have htle : t ≤ bound i := Finset.min'_le _ _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have hbeq : bound i = (-g j.1 i 0) / (|(g j.1 i).contLinear x| + 1) := by
          dsimp [bound]; split_ifs with h'
          · rfl
          · exact absurd hlt h'
        rw [hbeq] at htle
        have hden : 0 < |(g j.1 i).contLinear x| + 1 := by positivity
        have h1 : t * (g j.1 i).contLinear x ≤ t * |(g j.1 i).contLinear x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
        have h2 : t * |(g j.1 i).contLinear x| ≤ t * (|(g j.1 i).contLinear x| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        have h3 : t * (|(g j.1 i).contLinear x| + 1) ≤ -g j.1 i 0 := (le_div_iff₀ hden).mp htle
        linarith
      · rw [heq, add_zero]; exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hxC i heq)
    have hst := hP_eq j.1 (t • x) ht_mem
    rw [hs_hom ht_pos x, Real.rpow_one, continuousAffineMap_decomp_apply' (A j.1) (t • x),
      map_smul, smul_eq_mul, hA0, add_zero] at hst
    exact mul_left_cancel₀ ht_pos.ne' hst

/-- Backward direction of the homogeneous hinge classification lemma on `EuclideanSpace ℝ (Fin 2)`:
every piecewise-affine, even (centrally symmetric), positively homogeneous function on
`EuclideanSpace ℝ (Fin 2)` is a hinge function. -/
theorem IsHingeFunction.of_centSymm_posHomog_piecewiseAffine
    {s : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hs_pw : TauCeti.IsPiecewiseAffineOn s Set.univ) (hs_symm : Function.Even s)
    (hs_hom : MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) s) :
    IsHingeFunction s := by
  classical
  rw [TauCeti.isPiecewiseAffineOn_iff] at hs_pw
  obtain ⟨m₀, P, A, hP_poly, hP_cov, hP_eq⟩ := hs_pw
  simp_rw [TauCeti.isConvexPolyhedron_iff] at hP_poly
  choose n g hg using hP_poly
  obtain ⟨hC_cov, hC_eq⟩ := exists_conic_polyhedral_cover hg (Set.eq_univ_of_univ_subset hP_cov)
    hs_hom (fun j x hx => hP_eq j ⟨Set.mem_univ x, hx⟩)
  let J := {j : Fin m₀ // (0 : EuclideanSpace ℝ (Fin 2)) ∈ P j}
  let C : J → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j => {x | ∀ i : Fin (n j.1), g j.1 i 0 = 0 → (g j.1 i).contLinear x ≤ 0}
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he : e ≠ 0 := fun h => by
    have h1 : e 1 = 1 := rfl; rw [h, PiLp.zero_apply] at h1; exact zero_ne_one h1
  have he_inner : ∀ x : EuclideanSpace ℝ (Fin 2), inner ℝ e x = x 1 := fun x => by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e, RCLike.inner_apply]
  let Idx := {p : Σ j : J, Fin (n j.1) // g p.1.1 p.2 0 = 0 ∧ (g p.1.1 p.2).contLinear ≠ 0}
  obtain ⟨K, ⟨eIdx⟩⟩ := Finite.exists_equiv_fin Idx
  let L_fam : Fin K → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun a => (g (eIdx.symm a).1.1.1 (eIdx.symm a).1.2).contLinear
  have hL_coord : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      L x = L (EuclideanSpace.single 0 1) * x 0 + L (EuclideanSpace.single 1 1) * x 1 := by
    intro L x
    have hx : x =
        x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  let w_fam : Fin K → EuclideanSpace ℝ (Fin 2) := fun a =>
    WithLp.toLp 2 ![-(L_fam a (EuclideanSpace.single 1 1)), L_fam a (EuclideanSpace.single 0 1)]
  have hw_ker : ∀ a : Fin K, L_fam a (w_fam a) = 0 := fun a => by
    rw [hL_coord]; simp [w_fam]; ring
  let vs : Fin K → EuclideanSpace ℝ (Fin 2) := fun a =>
    if 0 < L_fam a (EuclideanSpace.single 0 1) then w_fam a
    else if L_fam a (EuclideanSpace.single 0 1) < 0 then -w_fam a else e
  have hvs : ∀ a : Fin K, 0 < inner ℝ e (vs a) := fun a => by
    dsimp [vs]; split_ifs with h1 h2
    · rw [he_inner]; exact h1
    · rw [inner_neg_right, he_inner]; exact neg_pos.mpr h2
    · rw [he_inner]; exact zero_lt_one
  have hvs_van : ∀ a : Fin K, L_fam a (vs a) = 0 ∨ L_fam a (perpLeft e) = 0 := fun a => by
    dsimp [vs]; split_ifs with h1 h2
    · exact Or.inl (hw_ker a)
    · exact Or.inl (by rw [map_neg, hw_ker a, neg_zero])
    · right
      have hc0 : L_fam a (EuclideanSpace.single 0 1) = 0 :=
        le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      rw [hL_coord]; simp [e, perpLeft_apply_zero, perpLeft_apply_one, hc0]
  obtain ⟨m, _, u, hu0, hum, hinner, hdet, _, _, hconst_sign⟩ :=
    exists_halfPlane_sector_decomposition he vs hvs
  let j_sec : Fin m → J := fun i =>
    Classical.choose (Set.mem_iUnion.mp (hC_cov ▸ Set.mem_univ (u i.castSucc + u i.succ)))
  have hj_mem : ∀ i : Fin m, u i.castSucc + u i.succ ∈ C (j_sec i) := fun i =>
    Classical.choose_spec (Set.mem_iUnion.mp (hC_cov ▸ Set.mem_univ (u i.castSucc + u i.succ)))
  have hsec_sub : ∀ i : Fin m, closedSector (u i.castSucc) (u i.succ) ⊆ C (j_sec i) := by
    intro i x hx k hk0
    by_cases hLk : (g (j_sec i).1 k).contLinear = 0
    · rw [hLk]; simp
    · let a : Fin K := eIdx ⟨⟨j_sec i, k⟩, hk0, hLk⟩
      have hLa : L_fam a = (g (j_sec i).1 k).contLinear := by
        dsimp [L_fam, a]; rw [eIdx.symm_apply_apply]
      have hvan : (∃ b, (g (j_sec i).1 k).contLinear (vs b) = 0) ∨
          (g (j_sec i).1 k).contLinear (perpLeft e) = 0 :=
        (hvs_van a).elim (fun h1 => Or.inl ⟨a, by rwa [← hLa]⟩)
          (fun h2 => Or.inr (by rwa [← hLa]))
      rcases hconst_sign (g (j_sec i).1 k).contLinear hLk hvan i with hpos | hneg
      · exfalso
        have hw_pos := hpos (u i.castSucc + u i.succ) (add_mem_openSector (hdet i))
        have hw_le := hj_mem i k hk0; linarith
      · have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 2) | (g (j_sec i).1 k).contLinear y ≤ 0} :=
          isClosed_le (g (j_sec i).1 k).contLinear.continuous continuous_const
        have hcl_sub := hcl.closure_subset_iff.mpr
          (fun y (hy : y ∈ openSector (u i.castSucc) (u i.succ)) => (hneg y hy).le)
        rw [closure_openSector (hdet i)] at hcl_sub; exact hcl_sub hx
  exact isHingeFunction_of_sectorFan_linear he m u
    ⟨hu0, hum, hinner, fun r s hrs => sectorFan_det2_nonneg_of_le he u hu0 hum hinner hdet hrs,
      fun i _ _ => hdet i⟩
    (fun i => (A (j_sec i).1).contLinear) s hs_symm
    (fun i x hx => hC_eq (j_sec i) x (hsec_sub i hx))

/-- **Classification Lemma**: a positively homogeneous, piecewise affine function
$f : \mathbb{R}^2 \to \mathbb{R}$ is a hinge function if and only if
$f(x) = s(x) + \langle e, x \rangle$ for some vector $e \in \mathbb{R}^2$ and some
piecewise affine, centrally symmetric (even), positively homogeneous function
$s : \mathbb{R}^2 \to \mathbb{R}$. -/
theorem isHingeFunction_iff_exists_centSymm_posHomog_add_inner
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_hom : MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) f)
    (hf_pw : TauCeti.IsPiecewiseAffineOn f Set.univ) :
    IsHingeFunction f ↔
      ∃ (s : EuclideanSpace ℝ (Fin 2) → ℝ) (e : EuclideanSpace ℝ (Fin 2)),
        TauCeti.IsPiecewiseAffineOn s Set.univ ∧ Function.Even s ∧
          MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) s ∧
          ∀ x, f x = s x + inner ℝ e x := by
  refine ⟨fun hf => ?_, fun ⟨s, e, hs_pw, hs_symm, hs_hom, hf_eq⟩ => ?_⟩
  · obtain ⟨s, e, _, hs_symm, hs_hom, hf_eq⟩ := hf.exists_centSymm_posHomog_add_inner hf_hom
    let L_e : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := (innerSL ℝ e).toContinuousAffineMap
    have hs_fun : s = f + fun x => (-L_e) x := by ext x; simp [L_e, hf_eq x]
    have hs_pw : TauCeti.IsPiecewiseAffineOn s Set.univ := by
      rw [hs_fun]
      exact hf_pw.add (TauCeti.isPiecewiseAffineOn_continuousAffineMap (-L_e) Set.univ)
    exact ⟨s, e, hs_pw, hs_symm, hs_hom, hf_eq⟩
  · let L_e : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := (innerSL ℝ e).toContinuousAffineMap
    have hf_fun : f = s + fun x => L_e x := by ext x; simp [L_e, hf_eq x, innerSL_apply_apply]
    rw [hf_fun]
    exact (IsHingeFunction.of_centSymm_posHomog_piecewiseAffine hs_pw hs_symm hs_hom).add
      (isHingeFunction_continuousAffineMap L_e)

end Classification

end Papers.arxiv_2503_13512
