module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Joint numerical radius of
   Tuples: Extreme points, subdifferential set and Gateaux derivative", arXiv:2507.04700,
   https://arxiv.org/abs/2507.04700v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.KreinMilman
public import Papers.arxiv_2507_04700.Defs

import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Extreme Points of the Dual Unit Ball of `(L(X)^d, w_p(·))`

Formalization of Section 2 (Lemmas 2.1–2.2, Theorems 2.3–2.4, and Corollary 2.5) of Arpita Mal,
*Joint numerical radius of Tuples: Extreme points, subdifferential set and Gateaux derivative*
(`arXiv:2507.04700`, lines 98–188).

## Main declarations

* `Papers.arxiv_2507_04700.lpNorm_eq_sSup_inner` (Lemma 2.1): dual norm representation of
  `lpNorm p x` via `B_{ℓ_q^d}`.
* `Papers.arxiv_2507_04700.adSet`, `Papers.arxiv_2507_04700.jointNumericalRadius_eq_sSup_adSet`
  (Lemma 2.2): elementary rank-one tuple functionals `A_d` and supremum formula for `w_p(T)`.
* `Papers.arxiv_2507_04700.dualUnitBallExt_subset_weakStarClosure_adSet` (Theorem 2.3): weak-*
  closure inclusion `E_{Z*} ⊆ closure_{w*} A_d`.
* `Papers.arxiv_2507_04700.udSet`, `Papers.arxiv_2507_04700.dualUnitBallExt_subset_udSet`
  (Theorem 2.4): extreme-point representation `E_{Z*} ⊆ U_d` when `dim X < ∞`.
* `Papers.arxiv_2507_04700.closedBall_dual_eq_convexHull_udSet` (Corollary 2.5):
  `B_{Z*} = co(U_d)` in finite dimensions.

## Source correspondence

Read against `subdiff.tex` (Section 2, lines 98–188):
* Lines 100–106: `lpNorm_eq_sSup_inner`.
* Lines 108–126: `adSet`, `jointNumericalRadius_eq_sSup_adSet`.
* Lines 131–156: `dualUnitBallExt_subset_weakStarClosure_adSet`.
* Lines 159–179: `udSet`, `dualUnitBallExt_subset_udSet`.
* Lines 181–188: `closedBall_dual_eq_convexHull_udSet`.

## Formalization Notes

None in this module; see `Papers/arxiv_2507_04700/README.md` (`## Formalization Notes`) for
discrepancies in Section 3.
-/

namespace Papers.arxiv_2507_04700

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

/-! ### Dual Norm Formula for `ℓ^p_d` and Elementary Set `A_d` -/

section LpAndAdSet

/-- **Lemma 2.1**: For `1 < p` and `x : Fin d → 𝕜`,
`lpNorm p x = sup { ‖∑ i, α_i x_i‖ | lpNorm (Real.conjExponent p) α ≤ 1 }`. -/
theorem lpNorm_eq_sSup_inner {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {p : ℝ} (hp : 1 < p)
    (x : Fin d → 𝕜) :
    lpNorm p x =
      sSup {‖∑ i : Fin d, α i * x i‖ |
        (α : Fin d → 𝕜) (_ : lpNorm (Real.conjExponent p) α ≤ 1)} := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < Real.conjExponent p := one_lt_conjExponent hp
  have hq0 : 0 < Real.conjExponent p := by linarith
  have hconj := Real.HolderConjugate.conjExponent hp
  have hbdd : BddAbove
      {‖∑ i : Fin d, α i * x i‖ |
        (α : Fin d → 𝕜) (_ : lpNorm (Real.conjExponent p) α ≤ 1)} := by
    refine ⟨lpNorm p x, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    have h1 : ‖∑ i : Fin d, α i * x i‖ ≤ ∑ i : Fin d, ‖α i‖ * ‖x i‖ := by
      simpa [norm_mul] using
        norm_sum_le (Finset.univ : Finset (Fin d)) (fun i ↦ α i * x i)
    have hholder : ∑ i : Fin d, ‖α i‖ * ‖x i‖ ≤ lpNorm (Real.conjExponent p) α * lpNorm p x := by
      simpa [lpNorm_def, one_div] using
        Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d))
          (fun i ↦ ‖α i‖) (fun i ↦ ‖x i‖) hconj.symm
    exact (h1.trans hholder).trans <|
      (mul_le_mul_of_nonneg_right hα (lpNorm_nonneg p x)).trans_eq (one_mul _)
  refine le_antisymm ?_ (Real.sSup_le ?_ (lpNorm_nonneg p x))
  · rcases eq_or_ne x 0 with rfl | hx0
    · rw [lpNorm_zero hp0]
      refine le_csSup hbdd ⟨0, ?_, by simp⟩
      rw [lpNorm_zero hq0]
      exact zero_le_one
    · have hx_ne : lpNorm p x ≠ 0 := mt (lpNorm_eq_zero_iff hp0).mp hx0
      have hx_pos : 0 < lpNorm p x := lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm hx_ne)
      let c : ℝ := lpNorm p x ^ (1 - p)
      let α : Fin d → 𝕜 := fun i ↦ star (x i) * ((‖x i‖ ^ (p - 2) : ℝ) : 𝕜) * (c : 𝕜)
      have hα_lp : lpNorm (Real.conjExponent p) α = 1 := by
        have hsum : ∑ i : Fin d, ‖α i‖ ^ Real.conjExponent p = 1 := by
          have hterm : ∀ i : Fin d,
              ‖α i‖ ^ Real.conjExponent p = ‖x i‖ ^ p * lpNorm p x ^ (-p) := fun i ↦ by
            rcases eq_or_ne (x i) 0 with hi | hi
            · simp [α, hi, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
            · have hpos : 0 < ‖x i‖ := (norm_pos_iff (a := x i)).mpr hi
              have hc_nn : 0 ≤ c := Real.rpow_nonneg hx_pos.le _
              have hnorm_α : ‖α i‖ = ‖x i‖ ^ (p - 1) * c := by
                simp only [α, norm_mul, norm_star, RCLike.norm_ofReal,
                  abs_of_nonneg (Real.rpow_nonneg hpos.le _), abs_of_nonneg hc_nn]
                calc ‖x i‖ * ‖x i‖ ^ (p - 2) * c
                    = (‖x i‖ ^ (1 : ℝ) * ‖x i‖ ^ (p - 2)) * c := by rw [Real.rpow_one]
                  _ = ‖x i‖ ^ (1 + (p - 2)) * c := by rw [← Real.rpow_add hpos]
                  _ = ‖x i‖ ^ (p - 1) * c := by ring_nf
              rw [hnorm_α, Real.mul_rpow (Real.rpow_nonneg hpos.le _) hc_nn,
                ← Real.rpow_mul hpos.le, hconj.sub_one_mul_conj]
              dsimp [c]
              rw [← Real.rpow_mul hx_pos.le]
              have hexp : (1 - p) * Real.conjExponent p = -p := by
                have hmul := hconj.sub_one_mul_conj
                linarith
              rw [hexp]
          simp_rw [hterm, ← Finset.sum_mul, ← lpNorm_rpow hp0 x, ← Real.rpow_add hx_pos,
            add_neg_cancel, Real.rpow_zero]
        rw [lpNorm_def, hsum, Real.one_rpow]
      have heval : ∑ i : Fin d, α i * x i = (lpNorm p x : 𝕜) := by
        have hterm : ∀ i : Fin d, α i * x i = ((‖x i‖ ^ p : ℝ) : 𝕜) * (c : 𝕜) := fun i ↦ by
          rcases eq_or_ne (x i) 0 with hi | hi
          · simp [α, hi, Real.zero_rpow hp0.ne']
          · have hpos : 0 < ‖x i‖ := (norm_pos_iff (a := x i)).mpr hi
            calc (star (x i) * ((‖x i‖ ^ (p - 2) : ℝ) : 𝕜) * (c : 𝕜)) * x i
                = (x i * starRingEnd 𝕜 (x i)) * ((‖x i‖ ^ (p - 2) : ℝ) : 𝕜) * (c : 𝕜) := by
                    rw [RCLike.star_def]; ring
              _ = ((‖x i‖ ^ (2 : ℝ) : ℝ) : 𝕜) * ((‖x i‖ ^ (p - 2) : ℝ) : 𝕜) * (c : 𝕜) := by
                  rw [RCLike.mul_conj, ← RCLike.ofReal_pow, Real.rpow_two]
              _ = ((‖x i‖ ^ (2 + (p - 2)) : ℝ) : 𝕜) * (c : 𝕜) := by
                  rw [← RCLike.ofReal_mul, ← Real.rpow_add hpos]
              _ = ((‖x i‖ ^ p : ℝ) : 𝕜) * (c : 𝕜) := by ring_nf
        simp_rw [hterm, ← Finset.sum_mul, ← RCLike.ofReal_sum, ← lpNorm_rpow hp0 x]
        dsimp [c]
        rw [← RCLike.ofReal_mul, ← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]
      have hnorm_eval : ‖∑ i : Fin d, α i * x i‖ = lpNorm p x := by
        rw [heval, RCLike.norm_ofReal, abs_of_nonneg hx_pos.le]
      exact le_csSup hbdd ⟨α, hα_lp.le, hnorm_eval⟩
  · rintro _ ⟨α, hα, rfl⟩
    have h1 : ‖∑ i : Fin d, α i * x i‖ ≤ ∑ i : Fin d, ‖α i‖ * ‖x i‖ := by
      simpa [norm_mul] using
        norm_sum_le (Finset.univ : Finset (Fin d)) (fun i ↦ α i * x i)
    have hholder : ∑ i : Fin d, ‖α i‖ * ‖x i‖ ≤ lpNorm (Real.conjExponent p) α * lpNorm p x := by
      simpa [lpNorm_def, one_div] using
        Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d))
          (fun i ↦ ‖α i‖) (fun i ↦ ‖x i‖) hconj.symm
    exact (h1.trans hholder).trans <|
      (mul_le_mul_of_nonneg_right hα (lpNorm_nonneg p x)).trans_eq (one_mul _)

variable (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace.IsNumericalRadiusNorm 𝕜 X] (d : ℕ) (p : ℝ) [Fact (1 < p)]

/-- The elementary set `A_d = { (α_1 x* ⊗ x, ..., α_d x* ⊗ x) | α ∈ B_{ℓ_q^d}, (x, x*) ∈ Π }`
(`subdiff.tex`). -/
@[nolint defsWithUnderscore]
def adSet : Set (StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) :=
  {f | ∃ (α : Fin d → 𝕜) (x : X) (xStar : StrongDual 𝕜 X) (hxx : (x, xStar) ∈ piSet 𝕜 X),
    lpNorm (Real.conjExponent p) α ≤ 1 ∧ f = rankOneTupleFunctional 𝕜 α hxx}

/-- Definitional unfolding lemma for `adSet`. -/
theorem adSet_def :
    adSet 𝕜 X d p =
      {f | ∃ (α : Fin d → 𝕜) (x : X) (xStar : StrongDual 𝕜 X) (hxx : (x, xStar) ∈ piSet 𝕜 X),
        lpNorm (Real.conjExponent p) α ≤ 1 ∧ f = rankOneTupleFunctional 𝕜 α hxx} := by
  unfold adSet; rfl

variable {𝕜 X d p}

/-- Every element of `adSet 𝕜 X d p` lies in the dual closed unit ball. -/
theorem adSet_subset_closedBall :
    adSet 𝕜 X d p ⊆ Metric.closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1 := by
  rintro _ ⟨α, x, xStar, hxx, hα, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_rankOneTupleFunctional_le 𝕜 α hxx).trans hα

/-- **Lemma 2.2**: The joint numerical radius `w_p(T)` equals `sup { ‖f(T)‖ | f ∈ A_d }`. -/
theorem jointNumericalRadius_eq_sSup_adSet (T : JointNumRadTuple 𝕜 X d p) :
    ‖T‖ = sSup {‖f T‖ | f ∈ adSet 𝕜 X d p} := by
  have hp : 1 < p := Fact.out
  have hbdd : BddAbove {‖f T‖ | f ∈ adSet 𝕜 X d p} := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hfn : ‖f‖ ≤ 1 := by
      have := adSet_subset_closedBall hf
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    calc ‖f T‖ ≤ ‖f‖ * ‖T‖ := f.le_opNorm T
      _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right hfn (norm_nonneg T)
      _ = ‖T‖ := one_mul _
  refine le_antisymm ?_ (Real.sSup_le ?_ (norm_nonneg T))
  · rw [JointNumRadTuple.norm_def, jointNumericalRadius_def]
    refine Real.sSup_le ?_ (Real.sSup_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ norm_nonneg (f T))
    rintro _ ⟨⟨x, xStar⟩, hxx, rfl⟩
    rw [lpNorm_eq_sSup_inner hp]
    refine Real.sSup_le ?_ (Real.sSup_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ norm_nonneg (f T))
    rintro _ ⟨α, hα, rfl⟩
    refine le_csSup hbdd ⟨rankOneTupleFunctional 𝕜 α hxx, ⟨α, x, xStar, hxx, hα, rfl⟩, ?_⟩
    rw [rankOneTupleFunctional_apply]
  · rintro _ ⟨f, hf, rfl⟩
    have hfn : ‖f‖ ≤ 1 := by
      have := adSet_subset_closedBall hf
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    calc ‖f T‖ ≤ ‖f‖ * ‖T‖ := f.le_opNorm T
      _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right hfn (norm_nonneg T)
      _ = ‖T‖ := one_mul _

end LpAndAdSet

/-! ### Weak-* Closure Inclusion and Finite-Dimensional Structure of `E_{Z*}` -/

section WeakStarAndUdSet

private lemma closure_convexHull_weakStar_eq_closedBall {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A : Set (StrongDual 𝕜 E))
    (hA_ball : A ⊆ Metric.closedBall (0 : StrongDual 𝕜 E) 1)
    (hA_zero : (0 : StrongDual 𝕜 E) ∈ A)
    (hA_bal : ∀ c : 𝕜, ‖c‖ ≤ 1 → ∀ f ∈ A, c • f ∈ A)
    (hA_norm : ∀ x : E, ‖x‖ ≤ sSup {‖f x‖ | f ∈ A}) :
    closure (convexHull ℝ (StrongDual.toWeakDual '' A)) =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1 := by
  let Aw : Set (WeakDual 𝕜 E) := StrongDual.toWeakDual '' A
  let Bw : Set (WeakDual 𝕜 E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1
  have hBw_compact : IsCompact Bw := WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) 1
  have hBw_conv : Convex ℝ Bw := by
    intro ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab
    exact (convex_closedBall (0 : StrongDual 𝕜 E) 1) hψ₁ hψ₂ ha hb hab
  have : LocallyConvexSpace ℝ (WeakDual 𝕜 E) := WeakBilin.locallyConvexSpace
  have hAw_sub_Bw : Aw ⊆ Bw := by
    rintro _ ⟨f, hf, rfl⟩
    exact hA_ball hf
  have hzero_Aw : (0 : WeakDual 𝕜 E) ∈ Aw :=
    ⟨0, hA_zero, map_zero StrongDual.toWeakDual⟩
  have hAw_balanced : ∀ c : 𝕜, ‖c‖ ≤ 1 → ∀ ψ ∈ Aw, c • ψ ∈ Aw := by
    rintro c hc _ ⟨f, hf, rfl⟩
    exact ⟨c • f, hA_bal c hc f hf, map_smul StrongDual.toWeakDual c f⟩
  refine le_antisymm
    (closure_minimal (convexHull_min hAw_sub_Bw hBw_conv) hBw_compact.isClosed) ?_
  intro φ₀ hφ₀
  by_contra hnot
  let K : Set (WeakDual 𝕜 E) := closure (convexHull ℝ Aw)
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ Aw).closure
  obtain ⟨L, u, hLu, huφ⟩ :=
    geometric_hahn_banach_closed_point hK_conv isClosed_closure hnot
  have h0_mem : (0 : WeakDual 𝕜 E) ∈ K := subset_closure (subset_convexHull ℝ Aw hzero_Aw)
  have hu_pos : 0 < u := by
    have h0 := hLu 0 h0_mem
    simpa using h0
  let L' : StrongDual ℝ (WeakDual 𝕜 E) := u⁻¹ • L
  have hL'_lt : ∀ ψ ∈ K, L' ψ < 1 := fun ψ hψ ↦ by
    change u⁻¹ * L ψ < 1
    rw [inv_mul_lt_iff₀ hu_pos, mul_one]
    exact hLu ψ hψ
  have hL'_gt : 1 < L' φ₀ := by
    change 1 < u⁻¹ * L φ₀
    rw [lt_inv_mul_iff₀ hu_pos, mul_one]
    exact huφ
  let Λ : StrongDual 𝕜 (WeakDual 𝕜 E) := L'.extendRCLike
  have hΛ_re : ∀ ψ : WeakDual 𝕜 E, RCLike.re (Λ ψ) = L' ψ := fun ψ ↦ by
    simp [Λ]
  have hsep : (topDualPairing 𝕜 E).SeparatingRight := by
    intro x hx
    by_contra hne
    obtain ⟨f, _, hf⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hne)
    have hfx : f x = 0 := hx f
    rw [hf] at hfx
    exact (norm_ne_zero_iff.mpr hne) (RCLike.ofReal_eq_zero.mp hfx)
  let T : E := ((topDualPairing 𝕜 E).rightDualEquiv hsep).symm Λ
  have hT_eval : ∀ ψ : WeakDual 𝕜 E, ψ T = Λ ψ := fun ψ ↦
    DFunLike.congr_fun (((topDualPairing 𝕜 E).rightDualEquiv hsep).apply_symm_apply Λ) ψ
  have hT_norm : ‖T‖ ≤ 1 := by
    refine (hA_norm T).trans (Real.sSup_le ?_ zero_le_one)
    rintro _ ⟨f, hf, rfl⟩
    let ψ : WeakDual 𝕜 E := StrongDual.toWeakDual f
    have hψ_mem : ψ ∈ Aw := ⟨f, hf, rfl⟩
    rcases eq_or_ne (f T) 0 with h0 | hne
    · simp [h0]
    have hpos : 0 < ‖f T‖ := norm_pos_iff.mpr hne
    let c : 𝕜 := ((‖f T‖ : ℝ) : 𝕜) * (f T)⁻¹
    have hc_norm : ‖c‖ = 1 := by
      simp [c, norm_mul, norm_inv, mul_inv_cancel₀ hpos.ne']
    have hcψ_mem : c • ψ ∈ K :=
      subset_closure (subset_convexHull ℝ Aw (hAw_balanced c hc_norm.le ψ hψ_mem))
    have hcfT : c * f T = ((‖f T‖ : ℝ) : 𝕜) := by
      dsimp [c]
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    have hre : L' (c • ψ) = ‖f T‖ := by
      rw [← hΛ_re, ← hT_eval]
      change RCLike.re (c * f T) = ‖f T‖
      rw [hcfT, RCLike.ofReal_re]
    linarith [hL'_lt (c • ψ) hcψ_mem]
  have hφ₀_le : ‖φ₀ T‖ ≤ 1 := by
    have hφ₀_norm : ‖WeakDual.toStrongDual φ₀‖ ≤ 1 := by
      rw [← mem_closedBall_zero_iff]
      exact hφ₀
    calc ‖φ₀ T‖ = ‖WeakDual.toStrongDual φ₀ T‖ := rfl
      _ ≤ ‖WeakDual.toStrongDual φ₀‖ * ‖T‖ := (WeakDual.toStrongDual φ₀).le_opNorm T
      _ ≤ 1 * 1 := mul_le_mul hφ₀_norm hT_norm (norm_nonneg T) zero_le_one
      _ = 1 := one_mul 1
  have hlt1 : L' φ₀ ≤ 1 := by
    rw [← hΛ_re, ← hT_eval]
    exact (RCLike.re_le_norm (φ₀ T)).trans hφ₀_le
  linarith

private lemma extremePoints_closedBall_dual_subset_weakStarClosure {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A : Set (StrongDual 𝕜 E))
    (hA_ball : A ⊆ Metric.closedBall (0 : StrongDual 𝕜 E) 1)
    (hA_zero : (0 : StrongDual 𝕜 E) ∈ A)
    (hA_bal : ∀ c : 𝕜, ‖c‖ ≤ 1 → ∀ f ∈ A, c • f ∈ A)
    (hA_norm : ∀ x : E, ‖x‖ ≤ sSup {‖f x‖ | f ∈ A}) :
    StrongDual.toWeakDual '' dualUnitBallExt 𝕜 E ⊆
      closure (StrongDual.toWeakDual '' A) := by
  let Aw : Set (WeakDual 𝕜 E) := StrongDual.toWeakDual '' A
  let Bw : Set (WeakDual 𝕜 E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1
  have hBw_compact : IsCompact Bw := WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) 1
  have hBw_conv : Convex ℝ Bw := by
    intro ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab
    exact (convex_closedBall (0 : StrongDual 𝕜 E) 1) hψ₁ hψ₂ ha hb hab
  have : LocallyConvexSpace ℝ (WeakDual 𝕜 E) := WeakBilin.locallyConvexSpace
  have hAw_sub_Bw : Aw ⊆ Bw := by
    rintro _ ⟨f, hf, rfl⟩
    exact hA_ball hf
  have hclosure_eq : closure (convexHull ℝ Aw) = Bw :=
    closure_convexHull_weakStar_eq_closedBall A hA_ball hA_zero hA_bal hA_norm
  have hext : Bw.extremePoints ℝ ⊆ closure Aw :=
    Convex.extremePoints_subset_closure_of_closure_convexHull_eq
      hBw_compact hBw_conv hAw_sub_Bw hclosure_eq
  rintro _ ⟨f, hf, rfl⟩
  rw [dualUnitBallExt_def] at hf
  have hf_Bw : StrongDual.toWeakDual f ∈ Bw.extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hf.1, fun ψ₁ hψ₁ ψ₂ hψ₂ hopen ↦ ?_⟩
    rw [openSegment_eq_image] at hopen
    obtain ⟨t, ht, hcomb⟩ := hopen
    have hopen' : f ∈ openSegment ℝ (WeakDual.toStrongDual ψ₁) (WeakDual.toStrongDual ψ₂) := by
      rw [openSegment_eq_image]
      refine ⟨t, ht, ?_⟩
      ext x
      exact DFunLike.congr_fun hcomb x
    have h1 := (mem_extremePoints_iff_left.mp hf).2
      (WeakDual.toStrongDual ψ₁) hψ₁ (WeakDual.toStrongDual ψ₂) hψ₂ hopen'
    exact congrArg StrongDual.toWeakDual h1
  exact hext hf_Bw

variable (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace.IsNumericalRadiusNorm 𝕜 X] (d : ℕ) (p : ℝ) [Fact (1 < p)]

/-- **Theorem 2.3**: Every extreme point of the dual unit ball `B_{Z*}` lies in
the weak-* closure of `adSet 𝕜 X d p`. -/
theorem dualUnitBallExt_subset_weakStarClosure_adSet [Nontrivial X] :
    StrongDual.toWeakDual '' dualUnitBallExt 𝕜 (JointNumRadTuple 𝕜 X d p) ⊆
      closure (StrongDual.toWeakDual '' adSet 𝕜 X d p) := by
  refine extremePoints_closedBall_dual_subset_weakStarClosure (adSet 𝕜 X d p)
    adSet_subset_closedBall ?_ ?_ (fun T ↦ (jointNumericalRadius_eq_sSup_adSet T).le)
  · obtain ⟨⟨x, xStar⟩, hxx⟩ := piSet_nonempty 𝕜 X
    have hq0 : 0 < Real.conjExponent p := by
      linarith [one_lt_conjExponent (Fact.out (p := 1 < p))]
    have hzero : rankOneTupleFunctional (p := p) 𝕜 (0 : Fin d → 𝕜) hxx = 0 := by
      ext T
      rw [rankOneTupleFunctional_apply]
      simp
    rw [← hzero]
    exact ⟨0, x, xStar, hxx, by simp [lpNorm_zero hq0], rfl⟩
  · rintro c hc _ ⟨α, x, xStar, hxx, hα, rfl⟩
    have hq0 : 0 < Real.conjExponent p := by
      linarith [one_lt_conjExponent (Fact.out (p := 1 < p))]
    have hcα : lpNorm (Real.conjExponent p) (c • α) ≤ 1 := by
      rw [lpNorm_smul hq0]
      calc ‖c‖ * lpNorm (Real.conjExponent p) α ≤ 1 * 1 :=
            mul_le_mul hc hα (lpNorm_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
    have hsmul : c • rankOneTupleFunctional (p := p) 𝕜 α hxx =
        rankOneTupleFunctional (p := p) 𝕜 (c • α) hxx := by
      ext T
      rw [smul_apply, rankOneTupleFunctional_apply, rankOneTupleFunctional_apply]
      simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hsmul]
    exact ⟨c • α, x, xStar, hxx, hcα, rfl⟩

/-- The candidate extreme-point set
`U_d = { (α_1 x* ⊗ x, ..., α_d x* ⊗ x) | α ∈ S_{ℓ_q^d}, x* ∈ E_{X*}, x ∈ E_X, x*(x) = 1 }`
(`subdiff.tex`, Theorem 2.4). -/
@[nolint defsWithUnderscore]
def udSet : Set (StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) :=
  {f | ∃ (α : Fin d → 𝕜) (x : X) (xStar : StrongDual 𝕜 X) (hxx : (x, xStar) ∈ piSet 𝕜 X),
    lpNorm (Real.conjExponent p) α = 1 ∧ x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
      f = rankOneTupleFunctional 𝕜 α hxx}

/-- Definitional unfolding lemma for `udSet`. -/
theorem udSet_def :
    udSet 𝕜 X d p =
      {f | ∃ (α : Fin d → 𝕜) (x : X) (xStar : StrongDual 𝕜 X) (hxx : (x, xStar) ∈ piSet 𝕜 X),
        lpNorm (Real.conjExponent p) α = 1 ∧ x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
          f = rankOneTupleFunctional 𝕜 α hxx} := by
  unfold udSet; rfl

variable {𝕜 X d p}

/-- Every element of `udSet 𝕜 X d p` lies in `adSet 𝕜 X d p`. -/
theorem udSet_subset_adSet : udSet 𝕜 X d p ⊆ adSet 𝕜 X d p := by
  rintro _ ⟨α, x, xStar, hxx, hα, _, _, rfl⟩
  exact ⟨α, x, xStar, hxx, hα.le, rfl⟩

/-- Every element of `udSet 𝕜 X d p` has operator norm `1`. -/
theorem norm_eq_one_of_mem_udSet {f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)}
    (hf : f ∈ udSet 𝕜 X d p) : ‖f‖ = 1 := by
  obtain ⟨α, _, _, hxx, hα, _, _, rfl⟩ := hf
  exact norm_rankOneTupleFunctional_eq_one 𝕜 hα hxx

private lemma isClosed_weakStar_adSet_of_finiteDimensional [FiniteDimensional 𝕜 X] :
    IsClosed (StrongDual.toWeakDual '' adSet 𝕜 X d p) := by
  let K : Set ((Fin d → 𝕜) × (X × StrongDual 𝕜 X)) :=
    {α : Fin d → 𝕜 | lpNorm (Real.conjExponent p) α ≤ 1} ×ˢ piSet 𝕜 X
  have hq : 1 < Real.conjExponent p := one_lt_conjExponent (Fact.out (p := 1 < p))
  have hK : IsCompact K :=
    (isCompact_closedBall_lpNorm hq.le).prod (isCompact_piSet 𝕜 X)
  let φ : ((Fin d → 𝕜) × (X × StrongDual 𝕜 X)) →
      WeakDual 𝕜 (JointNumRadTuple 𝕜 X d p) := fun q ↦
    StrongDual.toWeakDual
      { toLinearMap := rankOneTupleLinearMap 𝕜 q.1 q.2.1 q.2.2
        cont := (rankOneTupleLinearMap 𝕜 q.1 q.2.1 q.2.2).continuous_of_finiteDimensional }
  have hφ_cont : Continuous φ := by
    refine WeakDual.continuous_of_continuous_eval fun T ↦ ?_
    have hfun : (fun q : (Fin d → 𝕜) × (X × StrongDual 𝕜 X) ↦ φ q T) =
        fun q ↦ ∑ i : Fin d, q.1 i * q.2.2 (T.toTuple i q.2.1) := by
      ext q
      exact rankOneTupleLinearMap_apply 𝕜 q.1 q.2.1 q.2.2 T
    rw [hfun]
    fun_prop
  have himg : φ '' K = StrongDual.toWeakDual '' adSet 𝕜 X d p := by
    ext ψ
    simp only [mem_image, K, mem_prod, mem_ofPred_eq, Prod.exists, adSet]
    constructor
    · rintro ⟨α, x, xStar, ⟨hα, hxx⟩, rfl⟩
      refine ⟨rankOneTupleFunctional 𝕜 α hxx, ⟨α, x, xStar, hxx, hα, rfl⟩, ?_⟩
      refine congrArg StrongDual.toWeakDual ?_
      ext T
      rw [rankOneTupleFunctional_apply]
      exact (rankOneTupleLinearMap_apply 𝕜 α x xStar T).symm
    · rintro ⟨_, ⟨α, x, xStar, hxx, hα, rfl⟩, rfl⟩
      refine ⟨α, x, xStar, ⟨hα, hxx⟩, ?_⟩
      refine congrArg StrongDual.toWeakDual ?_
      ext T
      rw [rankOneTupleFunctional_apply]
      exact rankOneTupleLinearMap_apply 𝕜 α x xStar T
  rw [← himg]
  exact (hK.image hφ_cont).isClosed

/-- **Theorem 2.4**: When `dim X < ∞` (`[FiniteDimensional 𝕜 X]`,
`[Nontrivial X]`, `[NeZero d]`), every extreme point of `B_{Z*}` lies in `udSet 𝕜 X d p`. -/
theorem dualUnitBallExt_subset_udSet [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d] :
    dualUnitBallExt 𝕜 (JointNumRadTuple 𝕜 X d p) ⊆ udSet 𝕜 X d p := by
  intro f hf
  have hf_ad : f ∈ adSet 𝕜 X d p := by
    have hmem := dualUnitBallExt_subset_weakStarClosure_adSet 𝕜 X d p ⟨f, hf, rfl⟩
    rw [(isClosed_weakStar_adSet_of_finiteDimensional).closure_eq] at hmem
    obtain ⟨g, hg, hgf⟩ := hmem
    rwa [← StrongDual.toWeakDual.injective hgf]
  obtain ⟨α, x, xStar, hxx, hα_le, rfl⟩ := hf_ad
  obtain ⟨hx_norm, hxStar_norm, hxx_one⟩ := (mem_piSet_iff 𝕜 X).mp hxx
  have : Nontrivial (StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) := by
    let j₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    refine ⟨⟨rankOneTupleFunctional (p := p) 𝕜 (Pi.single j₀ (1 : 𝕜)) hxx, 0, fun h0 ↦ ?_⟩⟩
    have happ := DFunLike.congr_fun h0 ⟨Pi.single j₀ (ContinuousLinearMap.id 𝕜 X)⟩
    rw [rankOneTupleFunctional_apply] at happ
    simp only [Pi.single_apply, zero_apply] at happ
    rw [Finset.sum_eq_single j₀] at happ
    · simp [hxx_one] at happ
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [dualUnitBallExt_def] at hf
  have hf_sph : rankOneTupleFunctional 𝕜 α hxx ∈
      Metric.sphere (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1 :=
    extremePoints_closedBall_subset_sphere hf
  rw [mem_sphere_zero_iff_norm] at hf_sph
  have hα_eq : lpNorm (Real.conjExponent p) α = 1 :=
    le_antisymm hα_le (hf_sph ▸ norm_rankOneTupleFunctional_le 𝕜 α hxx)
  have hq0 : 0 < Real.conjExponent p := by
    linarith [one_lt_conjExponent (Fact.out (p := 1 < p))]
  have hα_ne : α ≠ 0 := by
    rintro rfl
    rw [lpNorm_zero hq0] at hα_eq
    exact zero_ne_one hα_eq
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα_ne
  have hx_ext : x ∈ unitBallExt 𝕜 X := by
    let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
    have : IsScalarTower ℝ 𝕜 X := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    rw [unitBallExt_def, mem_extremePoints_iff_left]
    refine ⟨by simp [hx_norm], fun u hu v hv hopen ↦ ?_⟩
    rw [openSegment_eq_image] at hopen
    obtain ⟨t, ht, hcomb⟩ := hopen
    dsimp only at hcomb
    have hcomb' : ((1 - t : ℝ) : 𝕜) • u + (t : 𝕜) • v = x := by
      rw [← algebraMap_smul 𝕜 (1 - t) u, ← algebraMap_smul 𝕜 t v] at hcomb
      exact hcomb
    rw [mem_closedBall_zero_iff] at hu hv
    have hxStar_u : ‖xStar u‖ ≤ 1 := by
      calc ‖xStar u‖ ≤ ‖xStar‖ * ‖u‖ := xStar.le_opNorm u
        _ ≤ 1 * 1 := mul_le_mul hxStar_norm.le hu (norm_nonneg u) zero_le_one
        _ = 1 := one_mul 1
    have hxStar_v : ‖xStar v‖ ≤ 1 := by
      calc ‖xStar v‖ ≤ ‖xStar‖ * ‖v‖ := xStar.le_opNorm v
        _ ≤ 1 * 1 := mul_le_mul hxStar_norm.le hv (norm_nonneg v) zero_le_one
        _ = 1 := one_mul 1
    have hcombo_val : ((1 - t : ℝ) : 𝕜) * xStar u + (t : 𝕜) * xStar v = 1 := by
      have happ := congrArg xStar hcomb'
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxx_one] at happ
      exact happ
    obtain ⟨hu1, hv1⟩ := eq_one_of_rclike_convex_comb ht hxStar_u hxStar_v hcombo_val
    have hu_norm : ‖u‖ = 1 := by
      refine le_antisymm hu ?_
      have hop := xStar.le_opNorm u
      rw [hu1, norm_one, hxStar_norm, one_mul] at hop
      exact hop
    have hv_norm : ‖v‖ = 1 := by
      refine le_antisymm hv ?_
      have hop := xStar.le_opNorm v
      rw [hv1, norm_one, hxStar_norm, one_mul] at hop
      exact hop
    have hux : (u, xStar) ∈ piSet 𝕜 X := (mem_piSet_iff 𝕜 X).mpr ⟨hu_norm, hxStar_norm, hu1⟩
    have hvx : (v, xStar) ∈ piSet 𝕜 X := (mem_piSet_iff 𝕜 X).mpr ⟨hv_norm, hxStar_norm, hv1⟩
    let f₁ := rankOneTupleFunctional (p := p) 𝕜 α hux
    let f₂ := rankOneTupleFunctional (p := p) 𝕜 α hvx
    have hf₁_ball : f₁ ∈ Metric.closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1 := by
      rw [mem_closedBall_zero_iff]
      exact (norm_rankOneTupleFunctional_le 𝕜 α hux).trans_eq hα_eq
    have hf₂_ball : f₂ ∈ Metric.closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1 := by
      rw [mem_closedBall_zero_iff]
      exact (norm_rankOneTupleFunctional_le 𝕜 α hvx).trans_eq hα_eq
    have hf_open : rankOneTupleFunctional (p := p) 𝕜 α hxx ∈ openSegment ℝ f₁ f₂ := by
      rw [openSegment_eq_image]
      refine ⟨t, ht, ?_⟩
      ext T
      simp only [f₁, f₂, add_apply, smul_apply, rankOneTupleFunctional_apply,
        RCLike.real_smul_eq_coe_mul]
      have hcoord : ∀ i : Fin d, xStar (T.toTuple i x) =
          ((1 - t : ℝ) : 𝕜) * xStar (T.toTuple i u) + (t : 𝕜) * xStar (T.toTuple i v) := fun i ↦ by
        rw [← hcomb', map_add, map_smul, map_smul, map_add, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul]
      simp_rw [hcoord, mul_add, Finset.sum_add_distrib, mul_left_comm (α _), ← Finset.mul_sum]
    have hf₁_eq : f₁ = rankOneTupleFunctional (p := p) 𝕜 α hxx :=
      (mem_extremePoints_iff_left.mp hf).2 f₁ hf₁_ball f₂ hf₂_ball hf_open
    by_contra hne
    have hsub_ne : u - x ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨yStar, _, hyStar⟩ := exists_dual_vector 𝕜 (u - x) (norm_ne_zero_iff.mpr hsub_ne)
    let S₀ : X →L[𝕜] X := yStar.smulRight x
    let T₀ : JointNumRadTuple 𝕜 X d p := ⟨Pi.single i₀ S₀⟩
    have happ := DFunLike.congr_fun hf₁_eq T₀
    rw [rankOneTupleFunctional_apply, rankOneTupleFunctional_apply] at happ
    simp only [T₀, Pi.single_apply] at happ
    rw [Finset.sum_eq_single i₀] at happ
    · rw [Finset.sum_eq_single i₀] at happ
      · simp only [↓reduceIte, S₀, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul,
          hxx_one, mul_one] at happ
        have hy_eq : yStar u = yStar x := mul_left_cancel₀ hi₀ happ
        have hsub0 : yStar (u - x) = 0 := by rw [map_sub, hy_eq, sub_self]
        rw [hyStar] at hsub0
        exact (norm_ne_zero_iff.mpr hsub_ne) (RCLike.ofReal_eq_zero.mp hsub0)
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hxStar_ext : xStar ∈ dualUnitBallExt 𝕜 X := by
    rw [dualUnitBallExt_def, mem_extremePoints_iff_left]
    refine ⟨by simp [hxStar_norm], fun uStar huStar vStar hvStar hopen ↦ ?_⟩
    rw [openSegment_eq_image] at hopen
    obtain ⟨t, ht, hcomb⟩ := hopen
    rw [mem_closedBall_zero_iff] at huStar hvStar
    have huStar_x : ‖uStar x‖ ≤ 1 := by
      calc ‖uStar x‖ ≤ ‖uStar‖ * ‖x‖ := uStar.le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul huStar hx_norm.le (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    have hvStar_x : ‖vStar x‖ ≤ 1 := by
      calc ‖vStar x‖ ≤ ‖vStar‖ * ‖x‖ := vStar.le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul hvStar hx_norm.le (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    have hcombo_val : ((1 - t : ℝ) : 𝕜) * uStar x + (t : 𝕜) * vStar x = 1 := by
      have happ := DFunLike.congr_fun hcomb x
      simpa [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul, hxx_one] using happ
    obtain ⟨hu1, hv1⟩ := eq_one_of_rclike_convex_comb ht huStar_x hvStar_x hcombo_val
    have hu_norm : ‖uStar‖ = 1 := by
      refine le_antisymm huStar ?_
      have hop := uStar.le_opNorm x
      rw [hu1, norm_one, hx_norm, mul_one] at hop
      exact hop
    have hv_norm : ‖vStar‖ = 1 := by
      refine le_antisymm hvStar ?_
      have hop := vStar.le_opNorm x
      rw [hv1, norm_one, hx_norm, mul_one] at hop
      exact hop
    have hxu : (x, uStar) ∈ piSet 𝕜 X := (mem_piSet_iff 𝕜 X).mpr ⟨hx_norm, hu_norm, hu1⟩
    have hxv : (x, vStar) ∈ piSet 𝕜 X := (mem_piSet_iff 𝕜 X).mpr ⟨hx_norm, hv_norm, hv1⟩
    let g₁ := rankOneTupleFunctional (p := p) 𝕜 α hxu
    let g₂ := rankOneTupleFunctional (p := p) 𝕜 α hxv
    have hg₁_ball : g₁ ∈ Metric.closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1 := by
      rw [mem_closedBall_zero_iff]
      exact (norm_rankOneTupleFunctional_le 𝕜 α hxu).trans_eq hα_eq
    have hg₂_ball : g₂ ∈ Metric.closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1 := by
      rw [mem_closedBall_zero_iff]
      exact (norm_rankOneTupleFunctional_le 𝕜 α hxv).trans_eq hα_eq
    have hg_open : rankOneTupleFunctional (p := p) 𝕜 α hxx ∈ openSegment ℝ g₁ g₂ := by
      rw [openSegment_eq_image]
      refine ⟨t, ht, ?_⟩
      ext T
      simp only [g₁, g₂, add_apply, smul_apply, rankOneTupleFunctional_apply,
        RCLike.real_smul_eq_coe_mul]
      have hcoord : ∀ i : Fin d, xStar (T.toTuple i x) =
          ((1 - t : ℝ) : 𝕜) * uStar (T.toTuple i x) + (t : 𝕜) * vStar (T.toTuple i x) := fun i ↦ by
        have happ := DFunLike.congr_fun hcomb (T.toTuple i x)
        simpa [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul] using happ.symm
      simp_rw [hcoord, mul_add, Finset.sum_add_distrib, mul_left_comm (α _), ← Finset.mul_sum]
    have hg₁_eq : g₁ = rankOneTupleFunctional (p := p) 𝕜 α hxx :=
      (mem_extremePoints_iff_left.mp hf).2 g₁ hg₁_ball g₂ hg₂_ball hg_open
    ext w
    let S₀ : X →L[𝕜] X := xStar.smulRight w
    let T₀ : JointNumRadTuple 𝕜 X d p := ⟨Pi.single i₀ S₀⟩
    have happ := DFunLike.congr_fun hg₁_eq T₀
    rw [rankOneTupleFunctional_apply, rankOneTupleFunctional_apply] at happ
    simp only [T₀, Pi.single_apply] at happ
    rw [Finset.sum_eq_single i₀] at happ
    · rw [Finset.sum_eq_single i₀] at happ
      · simp only [↓reduceIte, S₀, ContinuousLinearMap.smulRight_apply, hxx_one, one_smul] at happ
        exact mul_left_cancel₀ hi₀ happ
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  exact ⟨α, x, xStar, hxx, hα_eq, hx_ext, hxStar_ext, rfl⟩

/-- **Corollary 2.5**: In finite dimensions (`[FiniteDimensional 𝕜 X]`,
`[Nontrivial X]`, `[NeZero d]`), `B_{Z*} = co(U_d)`. -/
theorem closedBall_dual_eq_convexHull_udSet [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d] :
    Metric.closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1 =
      convexHull ℝ (udSet 𝕜 X d p) := by
  refine le_antisymm ?_
    (convexHull_min (udSet_subset_adSet.trans adSet_subset_closedBall)
      (convex_closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1))
  have : FiniteDimensional ℝ (JointNumRadTuple 𝕜 X d p) :=
    Module.Finite.trans 𝕜 (JointNumRadTuple 𝕜 X d p)
  have : FiniteDimensional ℝ (StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) :=
    FiniteDimensional.of_injective
      (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := JointNumRadTuple 𝕜 X d p)).symm.toLinearMap
      (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := JointNumRadTuple 𝕜 X d p)).symm.injective
  have hkm : Metric.closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1 =
      convexHull ℝ (dualUnitBallExt 𝕜 (JointNumRadTuple 𝕜 X d p)) := by
    rw [dualUnitBallExt_def]
    have hmod : Module.compHom (StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) (algebraMap ℝ 𝕜) =
        (inferInstance : Module ℝ (StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p))) := by
      ext r f x
      change (algebraMap ℝ 𝕜 r • f) x = (r • f) x
      simp [RCLike.real_smul_eq_coe_mul]
    rw [hmod]
    exact (Convex.convexHull_extremePoints
      (isCompact_closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1)
      (convex_closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1)).symm
  rw [hkm]
  exact convexHull_mono dualUnitBallExt_subset_udSet

end WeakStarAndUdSet

end

end Papers.arxiv_2507_04700
