module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhentao He, Chao Ji, Yifan Tao,
"Existence of normalized solutions to nonlinear Schrödinger equations on lattice graphs",
arXiv:2507.01591 (v1), https://arxiv.org/abs/2507.01591v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2507_01591/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2507_01591.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# $C^1$ Calculus, Lagrange Multiplier Rule, and Positivity of Minimizers

This module establishes the $C^1$ Fréchet differentiability of the energy functional
`Papers.arxiv_2507_01591.energyFunctional`, the constrained Euler–Lagrange equation `(P_m)`
for minimizers on `Papers.arxiv_2507_01591.massSphere`, and strict positivity of nonnegative
constrained
minimizers via the discrete strong maximum principle
(`arXiv:2507.01591v1`, Section 1 and Lemma 3.4).

## Main declarations

* `Papers.arxiv_2507_01591.energyFunctionalDeriv`: continuous linear functional
  $I'(u)[v] = \sum_{x \in \mathbb{Z}^N} \Gamma(u, v)(x) - \sum_{x \in \mathbb{Z}^N} f(u(x))\,v(x)$.
* `Papers.arxiv_2507_01591.hasFDerivAt_energyFunctional`: Fréchet differentiability of
  `energyFunctional N f`.
* `Papers.arxiv_2507_01591.contDiff_energyFunctional`,
  `Papers.arxiv_2507_01591.continuous_energyFunctional`:
  $C^1$ regularity and continuity of `energyFunctional N f` on $H^1(\mathbb{Z}^N)$.
* `Papers.arxiv_2507_01591.exists_lagrangeMultiplier_of_isMinOn`: every constrained minimizer $u
  \in S_m$
  ($m > 0$) solves $(P_m)$ with Lagrange multiplier
  $\lambda = (\mathcal{E}(u) - \sum_x f(u(x))\,u(x)) / m$.
* `Papers.arxiv_2507_01591.pos_of_nonneg_of_isMinOn_massSphere`: every nonnegative constrained
  minimizer on $S_m$
  ($m > 0$) is strictly positive everywhere on $\mathbb{Z}^N$.

## Source correspondence

Corresponds to `arXiv:2507.01591v1`, Section 1 (paragraph following `\label{eqpm}`, line 175) and
the Euler–Lagrange / strong maximum principle step in Lemma 3.4 (`\label{lemachieved}`,
lines 642–663).

## Formalization Notes

None.-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace lp

namespace Papers.arxiv_2507_01591

open LatticeSobolev

section CalculusAndEulerLagrange

private def dirichletSeminormSq {N : ℕ} (u : LatticeH1 N) : ℝ :=
  ‖u‖ ^ 2 - ‖latticeH1EquivLp2 N u‖ ^ 2

private lemma dirichletSeminormSq_eq {N : ℕ} (u : LatticeH1 N) :
    dirichletSeminormSq u = dirichletEnergy u := by
  rw [dirichletSeminormSq, LatticeH1.norm_sq_eq, latticeH1EquivLp2_apply,
    LatticeH1.tsum_sq_eq_norm_toLp_sq]
  ring

private lemma half_dirichletEnergy_eq {N : ℕ} (u : LatticeH1 N) :
    (1 / 2 : ℝ) * dirichletEnergy u = (1 / 2 : ℝ) * (‖u‖ ^ 2 - ‖latticeH1EquivLp2 N u‖ ^ 2) := by
  rw [← dirichletSeminormSq_eq, dirichletSeminormSq]

private def dirichletEnergyDeriv {N : ℕ} (u : LatticeH1 N) : LatticeH1 N →L[ℝ] ℝ :=
  innerSL ℝ u - (innerSL ℝ (latticeH1EquivLp2 N u)).comp (latticeH1EquivLp2 N).toContinuousLinearMap

private lemma dirichletEnergyDeriv_apply {N : ℕ} (u v : LatticeH1 N) :
    dirichletEnergyDeriv u v = ∑' x : Fin N → ℤ, gradForm u v x := by
  change ⟪u, v⟫_ℝ - ⟪latticeH1EquivLp2 N u, latticeH1EquivLp2 N v⟫_ℝ =
      ∑' x : Fin N → ℤ, gradForm u v x
  rw [latticeH1EquivLp2_apply, latticeH1EquivLp2_apply, LatticeH1.inner_def, lp.inner_eq_tsum]
  have hinner : (∑' x : Fin N → ℤ, ⟪u.toLp x, v.toLp x⟫_ℝ) =
      ∑' x : Fin N → ℤ, u x * v x :=
    tsum_congr fun x ↦ by simp [mul_comm]
  rw [hinner]
  ring

private lemma hasFDerivAt_dirichletEnergyHalf {N : ℕ} (u : LatticeH1 N) :
    HasFDerivAt (fun w : LatticeH1 N ↦ (1 / 2 : ℝ) * dirichletEnergy w)
      (dirichletEnergyDeriv u) u := by
  have heq : (fun w : LatticeH1 N ↦ (1 / 2 : ℝ) * dirichletEnergy w) =
      fun w : LatticeH1 N ↦ (1 / 2 : ℝ) * (‖w‖ ^ 2 - ‖latticeH1EquivLp2 N w‖ ^ 2) :=
    funext half_dirichletEnergy_eq
  rw [heq]
  have hd1 : HasFDerivAt (fun w : LatticeH1 N ↦ ‖w‖ ^ 2) (2 • innerSL ℝ u) u :=
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have hd2 : HasFDerivAt (fun w : LatticeH1 N ↦ ‖latticeH1EquivLp2 N w‖ ^ 2)
      (2 • (innerSL ℝ (latticeH1EquivLp2 N u)).comp (latticeH1EquivLp2 N).toContinuousLinearMap)
      u :=
    ((latticeH1EquivLp2 N).toContinuousLinearMap.hasFDerivAt).norm_sq
  have hcomb := (hd1.sub hd2).const_mul (1 / 2 : ℝ)
  convert hcomb using 1
  ext v
  simp only [dirichletEnergyDeriv, FunLike.coe_smul, sub_apply,
    ContinuousLinearMap.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def potentialDeriv {N : ℕ} (f : ℝ → ℝ) (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (u : LatticeH1 N) : LatticeH1 N →L[ℝ] ℝ :=
  let fu : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 :=
    ⟨fun x ↦ f (u x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u)⟩
  (innerSL ℝ fu).comp (latticeH1EquivLp2 N).toContinuousLinearMap

private lemma potentialDeriv_apply {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (u v : LatticeH1 N) :
    potentialDeriv f hf_cont hf1 u v = ∑' x : Fin N → ℤ, f (u x) * v x := by
  let fu : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 :=
    ⟨fun x ↦ f (u x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u)⟩
  change ⟪fu, latticeH1EquivLp2 N v⟫_ℝ = ∑' x : Fin N → ℤ, f (u x) * v x
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  simp [fu, mul_comm]

private lemma lp_tsum_sq_eq_norm_sq {N : ℕ} (w : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) :
    (∑' x : Fin N → ℤ, (w x) ^ 2) = ‖w‖ ^ 2 := by
  have h := (lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) w).symm
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact (tsum_congr fun x ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]).symm.trans h

private lemma lp_norm_sq_compl_lt {N : ℕ} (w : lp (fun _ : Fin N → ℤ ↦ ℝ) 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (Fin N → ℤ),
      (∑' x : {x : Fin N → ℤ // x ∉ s}, (w x) ^ 2) < ε := by
  have htend := (tendsto_order.1 (tendsto_tsum_compl_atTop_zero fun x : Fin N → ℤ ↦ (w x) ^ 2)).2
    ε hε
  obtain ⟨s, hs⟩ := eventually_atTop.mp htend
  exact ⟨s, hs s le_rfl⟩

private lemma lp_norm_le_of_forall_tsum_sq {N : ℕ} {g : lp (fun _ : Fin N → ℤ ↦ ℝ) 2} {B : ℝ}
    (hB : 0 ≤ B) (hsum : (∑' x : Fin N → ℤ, (g x) ^ 2) ≤ B ^ 2) :
    ‖g‖ ≤ B := by
  refine (sq_le_sq₀ (norm_nonneg g) hB).mp ?_
  rwa [← lp_tsum_sq_eq_norm_sq g]

private lemma tsum_subtype_compl_le_of_subset {α : Type*} {S₁ S₂ : Finset α}
    (hsub : (↑S₂ : Set α)ᶜ ⊆ (↑S₁ : Set α)ᶜ) {g : α → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Summable g) :
    (∑' x : {x : α // x ∉ S₂}, g x.1) ≤ ∑' x : {x : α // x ∉ S₁}, g x.1 := by
  let incl : {x : α // x ∉ S₂} → {x : α // x ∉ S₁} := fun x ↦ ⟨x.1, hsub x.2⟩
  have hinj : Function.Injective incl := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    cases h
    rfl
  have h1 : Summable fun x : {x : α // x ∉ S₂} ↦ g x.1 := hg.subtype _
  have h2 : Summable fun x : {x : α // x ∉ S₁} ↦ g x.1 := hg.subtype _
  exact h1.tsum_le_tsum_of_inj incl hinj (fun _ _ ↦ hg_nonneg _) (fun _ ↦ le_rfl) h2

private lemma lp_norm_sub_fcomp_le_of_lp2 {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (u₀ : LatticeH1 N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : LatticeH1 N, ‖latticeH1EquivLp2 N (u - u₀)‖ < δ →
      ‖(⟨fun x ↦ f (u x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u)⟩ :
          lp (fun _ : Fin N → ℤ ↦ ℝ) 2) -
        (⟨fun x ↦ f (u₀ x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u₀)⟩ :
          lp (fun _ : Fin N → ℤ ↦ ℝ) 2)‖ ≤ ε := by
  let R : ℝ := ‖latticeH1EquivLp2 N u₀‖ + 1
  obtain ⟨C, hC_pos, hC⟩ := hf1.exists_abs_le_mul hf_cont R
  let ε₁ : ℝ := ε ^ 2 / (16 * (C ^ 2 + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨s, hs⟩ := lp_norm_sq_compl_lt (latticeH1EquivLp2 N u₀) hε₁_pos
  let fu₀ : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 :=
    ⟨fun x ↦ f (u₀ x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u₀)⟩
  have hfu₀_sq : Summable fun x : Fin N → ℤ ↦ (fu₀ x) ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      fu₀.2.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  have hε₂_pos : 0 < ε ^ 2 / 16 := by positivity
  obtain ⟨s', hs'⟩ := lp_norm_sq_compl_lt fu₀ hε₂_pos
  let S : Finset (Fin N → ℤ) := s ∪ s'
  have hS_sub : (↑S : Set (Fin N → ℤ))ᶜ ⊆ (↑s : Set (Fin N → ℤ))ᶜ := by
    intro x hx
    exact fun hxs ↦ hx (Finset.mem_coe.mpr (Finset.mem_union_left s' hxs))
  have hS_sub' : (↑S : Set (Fin N → ℤ))ᶜ ⊆ (↑s' : Set (Fin N → ℤ))ᶜ := by
    intro x hx
    exact fun hxs ↦ hx (Finset.mem_coe.mpr (Finset.mem_union_right s hxs))
  have hu₀_sq : Summable fun x : Fin N → ℤ ↦ (u₀ x) ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      u₀.memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  have hS_u₀_le : (∑' x : {x : Fin N → ℤ // x ∉ S}, (u₀ x.1) ^ 2) < ε₁ :=
    (tsum_subtype_compl_le_of_subset hS_sub (fun _ ↦ sq_nonneg _) hu₀_sq).trans_lt hs
  have hS_fu₀_le : (∑' x : {x : Fin N → ℤ // x ∉ S}, (fu₀ x.1) ^ 2) < ε ^ 2 / 16 :=
    (tsum_subtype_compl_le_of_subset hS_sub' (fun _ ↦ sq_nonneg _) hfu₀_sq).trans_lt hs'
  let M : ℕ := max S.card 1
  have hη_pos : 0 < ε / (2 * Real.sqrt M) := by positivity
  have hcont_S : ∀ x : Fin N → ℤ, ∃ δx > 0, ∀ t : ℝ, |t - u₀ x| < δx →
      |f t - f (u₀ x)| < ε / (2 * Real.sqrt M) := fun x ↦ by
    obtain ⟨δx, hδx, hball⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := u₀ x))
      (ε / (2 * Real.sqrt M)) hη_pos
    exact ⟨δx, hδx, fun t ht ↦ by
      simpa [Real.dist_eq] using hball (by simpa [Real.dist_eq] using ht)⟩
  let δ_fin : ℝ :=
    if hne : S.Nonempty then S.inf' hne fun x ↦ Classical.choose (hcont_S x) else 1
  have hδ_fin_pos : 0 < δ_fin := by
    dsimp [δ_fin]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro x _
      exact (Classical.choose_spec (hcont_S x)).1
    · exact zero_lt_one
  let δ : ℝ := min 1 (min δ_fin (ε / (4 * (C + 1))))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ_fin_pos (by positivity))
  refine ⟨δ, hδ_pos, fun u hu_sub_lt ↦ ?_⟩
  let fu : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 :=
    ⟨fun x ↦ f (u x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u)⟩
  have hu_diff_pt : ∀ x : Fin N → ℤ, |u x - u₀ x| < δ := fun x ↦ by
    have hpt : |u x - u₀ x| ≤ ‖latticeH1EquivLp2 N (u - u₀)‖ := by
      have h0 := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (latticeH1EquivLp2 N (u - u₀)) x
      change |(u - u₀) x| ≤ ‖latticeH1EquivLp2 N (u - u₀)‖ at h0
      simpa [LatticeH1.sub_apply] using h0
    exact hpt.trans_lt hu_sub_lt
  have hS_bound : ∑ x ∈ S, (fu x - fu₀ x) ^ 2 ≤ ε ^ 2 / 4 := by
    have hterm : ∀ x ∈ S, (fu x - fu₀ x) ^ 2 ≤ ε ^ 2 / (4 * (M : ℝ)) := by
      intro x hx
      have hx_lt : |u x - u₀ x| < δ_fin :=
        (hu_diff_pt x).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hδx_le : δ_fin ≤ Classical.choose (hcont_S x) := by
        have hne : S.Nonempty := ⟨x, hx⟩
        have hδeq : δ_fin = S.inf' hne fun z ↦ Classical.choose (hcont_S z) := by
          dsimp [δ_fin]
          rw [dite_eq_left_of_eq_true (eq_true hne)]
        rw [hδeq]
        exact Finset.inf'_le (fun z ↦ Classical.choose (hcont_S z)) hx
      have hfx : |f (u x) - f (u₀ x)| < ε / (2 * Real.sqrt M) :=
        (Classical.choose_spec (hcont_S x)).2 (u x) (hx_lt.trans_le hδx_le)
      calc
        (fu x - fu₀ x) ^ 2 = |f (u x) - f (u₀ x)| ^ 2 := (sq_abs _).symm
        _ ≤ (ε / (2 * Real.sqrt M)) ^ 2 := (sq_le_sq₀ (abs_nonneg _) hη_pos.le).mpr hfx.le
        _ = ε ^ 2 / (4 * (M : ℝ)) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
          ring
    calc
      ∑ x ∈ S, (fu x - fu₀ x) ^ 2 ≤ ∑ _x ∈ S, ε ^ 2 / (4 * (M : ℝ)) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (ε ^ 2 / (4 * (M : ℝ))) := by simp
      _ ≤ (M : ℝ) * (ε ^ 2 / (4 * (M : ℝ))) := by
        gcongr
        exact Nat.cast_le.mpr (le_max_left S.card 1)
      _ = ε ^ 2 / 4 := by
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hM_ne]
  have hu_lp2_le : ‖latticeH1EquivLp2 N u‖ ≤ R := by
    have h1 : ‖latticeH1EquivLp2 N u‖ ≤
        ‖latticeH1EquivLp2 N (u - u₀)‖ + ‖latticeH1EquivLp2 N u₀‖ := by
      simpa [map_sub] using norm_le_norm_sub_add (latticeH1EquivLp2 N u) (latticeH1EquivLp2 N u₀)
    have h2 : ‖latticeH1EquivLp2 N (u - u₀)‖ ≤ 1 := (hu_sub_lt.trans_le (min_le_left _ _)).le
    linarith
  have hu_le_R : ∀ x : Fin N → ℤ, |u x| ≤ R := fun x ↦
    (show |u x| ≤ ‖latticeH1EquivLp2 N u‖ by
      simpa [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (latticeH1EquivLp2 N u) x).trans
      hu_lp2_le
  have h_compl_fu :
      (∑' x : {x : Fin N → ℤ // x ∉ S}, (fu x.1) ^ 2) ≤ ε ^ 2 / 4 := by
    have hsub_u : Summable fun x : {x : Fin N → ℤ // x ∉ S} ↦ (u x.1) ^ 2 := by
      have h : Summable fun x : Fin N → ℤ ↦ (u x) ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          u.memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
      exact h.subtype _
    have hsub_u₀ : Summable fun x : {x : Fin N → ℤ // x ∉ S} ↦ (u₀ x.1) ^ 2 :=
      hu₀_sq.subtype _
    have hsub_diff : Summable fun x : {x : Fin N → ℤ // x ∉ S} ↦ ((u - u₀) x.1) ^ 2 := by
      have h : Summable fun x : Fin N → ℤ ↦ ((u - u₀) x) ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          (u - u₀).memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
      exact h.subtype _
    have hdiff_le : (∑' x : {x : Fin N → ℤ // x ∉ S}, ((u - u₀) x.1) ^ 2) ≤ δ ^ 2 := by
      have hsfull : Summable fun x : Fin N → ℤ ↦ ((u - u₀) x) ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          (u - u₀).memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
      have hfull : (∑' x : Fin N → ℤ, ((u - u₀) x) ^ 2) =
          (∑ x ∈ S, ((u - u₀) x) ^ 2) + ∑' x : {x : Fin N → ℤ // x ∉ S}, ((u - u₀) x.1) ^ 2 :=
        (hsfull.sum_add_tsum_subtype_compl S).symm
      have hpos_sum : 0 ≤ ∑ x ∈ S, ((u - u₀) x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hfull_eq : (∑' x : Fin N → ℤ, ((u - u₀) x) ^ 2) = ‖latticeH1EquivLp2 N (u - u₀)‖ ^ 2 :=
        lp_tsum_sq_eq_norm_sq (latticeH1EquivLp2 N (u - u₀))
      have hnorm_sq : ‖latticeH1EquivLp2 N (u - u₀)‖ ^ 2 ≤ δ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hδ_pos.le).mpr hu_sub_lt.le
      linarith
    have h_u_compl : (∑' x : {x : Fin N → ℤ // x ∉ S}, (u x.1) ^ 2) ≤
        2 * (∑' x : {x : Fin N → ℤ // x ∉ S}, ((u - u₀) x.1) ^ 2) +
          2 * (∑' x : {x : Fin N → ℤ // x ∉ S}, (u₀ x.1) ^ 2) := by
      have hpt : ∀ x : {x : Fin N → ℤ // x ∉ S},
          (u x.1) ^ 2 ≤ 2 * ((u - u₀) x.1) ^ 2 + 2 * (u₀ x.1) ^ 2 := fun x ↦ by
        simp only [LatticeH1.sub_apply]
        nlinarith [sq_nonneg (u x.1 - 2 * u₀ x.1)]
      have hsum_rhs : Summable fun x : {x : Fin N → ℤ // x ∉ S} ↦
          2 * ((u - u₀) x.1) ^ 2 + 2 * (u₀ x.1) ^ 2 :=
        (hsub_diff.mul_left 2).add (hsub_u₀.mul_left 2)
      calc
        ∑' x : {x : Fin N → ℤ // x ∉ S}, (u x.1) ^ 2
            ≤ ∑' x : {x : Fin N → ℤ // x ∉ S}, (2 * ((u - u₀) x.1) ^ 2 + 2 * (u₀ x.1) ^ 2) :=
          hsub_u.tsum_le_tsum hpt hsum_rhs
        _ = 2 * (∑' x : {x : Fin N → ℤ // x ∉ S}, ((u - u₀) x.1) ^ 2) +
              2 * (∑' x : {x : Fin N → ℤ // x ∉ S}, (u₀ x.1) ^ 2) := by
          rw [(hsub_diff.mul_left 2).tsum_add (hsub_u₀.mul_left 2), tsum_mul_left, tsum_mul_left]
    have hsum_fu_sub : Summable fun x : {x : Fin N → ℤ // x ∉ S} ↦ (fu x.1) ^ 2 := by
      have h : Summable fun x : Fin N → ℤ ↦ (fu x) ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          fu.2.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
      exact h.subtype _
    have hfu_le : (∑' x : {x : Fin N → ℤ // x ∉ S}, (fu x.1) ^ 2) ≤
        C ^ 2 * ∑' x : {x : Fin N → ℤ // x ∉ S}, (u x.1) ^ 2 := by
      rw [← tsum_mul_left]
      refine hsum_fu_sub.tsum_le_tsum (fun x ↦ ?_) (hsub_u.mul_left (C ^ 2))
      have hlin := (hC (u x.1) (hu_le_R x.1)).1
      calc
        (fu x.1) ^ 2 = |f (u x.1)| ^ 2 := (sq_abs _).symm
        _ ≤ (C * |u x.1|) ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlin
        _ = C ^ 2 * (u x.1) ^ 2 := by rw [mul_pow, sq_abs]
    have hδ_le : δ ≤ ε / (4 * (C + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hδ_sq_le : δ ^ 2 ≤ ε ^ 2 / (16 * (C + 1) ^ 2) := by
      have hpos : 0 < C + 1 := by positivity
      calc
        δ ^ 2 ≤ (ε / (4 * (C + 1))) ^ 2 := (sq_le_sq₀ hδ_pos.le (by positivity)).mpr hδ_le
        _ = ε ^ 2 / (16 * (C + 1) ^ 2) := by field_simp [hpos.ne']; ring
    have hterm1 : 2 * C ^ 2 * δ ^ 2 ≤ ε ^ 2 / 8 := by
      have hC_le : C ^ 2 ≤ (C + 1) ^ 2 := by nlinarith [hC_pos]
      have hpos : 0 < (C + 1) ^ 2 := by positivity
      calc
        2 * C ^ 2 * δ ^ 2 ≤ 2 * (C + 1) ^ 2 * (ε ^ 2 / (16 * (C + 1) ^ 2)) := by
          gcongr
        _ = ε ^ 2 / 8 := by field_simp [hpos.ne']; ring
    have hterm2 : 2 * C ^ 2 * ε₁ ≤ ε ^ 2 / 8 := by
      have hC_le : C ^ 2 ≤ C ^ 2 + 1 := by linarith
      have hpos : 0 < C ^ 2 + 1 := by positivity
      calc
        2 * C ^ 2 * ε₁ = 2 * C ^ 2 * (ε ^ 2 / (16 * (C ^ 2 + 1))) := rfl
        _ ≤ 2 * (C ^ 2 + 1) * (ε ^ 2 / (16 * (C ^ 2 + 1))) := by gcongr
        _ = ε ^ 2 / 8 := by field_simp [hpos.ne']; ring
    calc
      ∑' x : {x : Fin N → ℤ // x ∉ S}, (fu x.1) ^ 2
          ≤ C ^ 2 * ∑' x : {x : Fin N → ℤ // x ∉ S}, (u x.1) ^ 2 := hfu_le
      _ ≤ C ^ 2 * (2 * δ ^ 2 + 2 * ε₁) := by
        gcongr
        exact h_u_compl.trans (by linarith)
      _ = 2 * C ^ 2 * δ ^ 2 + 2 * C ^ 2 * ε₁ := by ring
      _ ≤ ε ^ 2 / 8 + ε ^ 2 / 8 := add_le_add hterm1 hterm2
      _ = ε ^ 2 / 4 := by ring
  have h_compl_diff :
      (∑' x : {x : Fin N → ℤ // x ∉ S}, (fu x.1 - fu₀ x.1) ^ 2) ≤ ε ^ 2 * 3 / 4 := by
    have hsum_fu_sub : Summable fun x : {x : Fin N → ℤ // x ∉ S} ↦ (fu x.1) ^ 2 := by
      have h : Summable fun x : Fin N → ℤ ↦ (fu x) ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          fu.2.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
      exact h.subtype _
    have hsum_fu₀_sub : Summable fun x : {x : Fin N → ℤ // x ∉ S} ↦ (fu₀ x.1) ^ 2 :=
      hfu₀_sq.subtype _
    have hsum_diff_sub : Summable fun x : {x : Fin N → ℤ // x ∉ S} ↦ (fu x.1 - fu₀ x.1) ^ 2 := by
      have h : Summable fun x : Fin N → ℤ ↦ (fu x - fu₀ x) ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, lp.coeFn_sub] using
          (fu - fu₀).2.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
      exact h.subtype _
    have hpt : ∀ x : {x : Fin N → ℤ // x ∉ S},
        (fu x.1 - fu₀ x.1) ^ 2 ≤ 2 * (fu x.1) ^ 2 + 2 * (fu₀ x.1) ^ 2 := fun x ↦ by
      nlinarith [sq_nonneg (fu x.1 + fu₀ x.1)]
    have hsum_rhs : Summable fun x : {x : Fin N → ℤ // x ∉ S} ↦
        2 * (fu x.1) ^ 2 + 2 * (fu₀ x.1) ^ 2 :=
      (hsum_fu_sub.mul_left 2).add (hsum_fu₀_sub.mul_left 2)
    have hsum_le : (∑' x : {x : Fin N → ℤ // x ∉ S}, (fu x.1 - fu₀ x.1) ^ 2) ≤
        2 * (∑' x : {x : Fin N → ℤ // x ∉ S}, (fu x.1) ^ 2) +
          2 * (∑' x : {x : Fin N → ℤ // x ∉ S}, (fu₀ x.1) ^ 2) := by
      calc
        ∑' x : {x : Fin N → ℤ // x ∉ S}, (fu x.1 - fu₀ x.1) ^ 2
            ≤ ∑' x : {x : Fin N → ℤ // x ∉ S}, (2 * (fu x.1) ^ 2 + 2 * (fu₀ x.1) ^ 2) :=
          hsum_diff_sub.tsum_le_tsum hpt hsum_rhs
        _ = 2 * (∑' x : {x : Fin N → ℤ // x ∉ S}, (fu x.1) ^ 2) +
              2 * (∑' x : {x : Fin N → ℤ // x ∉ S}, (fu₀ x.1) ^ 2) := by
          rw [(hsum_fu_sub.mul_left 2).tsum_add (hsum_fu₀_sub.mul_left 2), tsum_mul_left,
            tsum_mul_left]
    linarith [hS_fu₀_le.le]
  have hfull_diff : (∑' x : Fin N → ℤ, ((fu - fu₀) x) ^ 2) ≤ ε ^ 2 := by
    have hsfull : Summable fun x : Fin N → ℤ ↦ ((fu - fu₀) x) ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (fu - fu₀).2.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    have hsplit : (∑' x : Fin N → ℤ, ((fu - fu₀) x) ^ 2) =
        (∑ x ∈ S, (fu x - fu₀ x) ^ 2) +
          ∑' x : {x : Fin N → ℤ // x ∉ S}, (fu x.1 - fu₀ x.1) ^ 2 := by
      simpa [lp.coeFn_sub] using (hsfull.sum_add_tsum_subtype_compl S).symm
    linarith
  exact lp_norm_le_of_forall_tsum_sq hε.le hfull_diff

private lemma continuous_potentialDeriv {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) :
    Continuous (potentialDeriv f hf_cont hf1 (N := N)) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  obtain ⟨δ, hδ, hbound⟩ := lp_norm_sub_fcomp_le_of_lp2 hf_cont hf1 u₀ (half_pos hε)
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  let fu : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 :=
    ⟨fun x ↦ f (u x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u)⟩
  let fu₀ : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 :=
    ⟨fun x ↦ f (u₀ x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u₀)⟩
  have hdiff_eq : potentialDeriv f hf_cont hf1 u - potentialDeriv f hf_cont hf1 u₀ =
      (innerSL ℝ (fu - fu₀)).comp (latticeH1EquivLp2 N).toContinuousLinearMap := by
    ext v
    change potentialDeriv f hf_cont hf1 u v - potentialDeriv f hf_cont hf1 u₀ v =
        ⟪fu - fu₀, latticeH1EquivLp2 N v⟫_ℝ
    simp only [potentialDeriv, ContinuousLinearMap.comp_apply, coe_innerSL_apply,
      ContinuousLinearEquiv.coe_coe, inner_sub_left]
    rfl
  rw [hdiff_eq]
  have hop1 : ‖(innerSL ℝ (fu - fu₀)).comp (latticeH1EquivLp2 N).toContinuousLinearMap‖ ≤
      ‖innerSL ℝ (fu - fu₀)‖ * ‖(latticeH1EquivLp2 N).toContinuousLinearMap‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have hop2 : ‖(latticeH1EquivLp2 N).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [one_mul] using norm_lp2_le_norm_latticeH1 v
  have hop3 : ‖innerSL ℝ (fu - fu₀)‖ ≤ ‖fu - fu₀‖ := by
    rw [innerSL_apply_norm]
  have hu_lp2 : ‖latticeH1EquivLp2 N (u - u₀)‖ < δ :=
    (norm_lp2_le_norm_latticeH1 (u - u₀)).trans_lt hu
  have hle : ‖fu - fu₀‖ ≤ ε / 2 := hbound u hu_lp2
  calc
    ‖(innerSL ℝ (fu - fu₀)).comp (latticeH1EquivLp2 N).toContinuousLinearMap‖
        ≤ ‖innerSL ℝ (fu - fu₀)‖ * 1 :=
      hop1.trans (mul_le_mul_of_nonneg_left hop2 (norm_nonneg _))
    _ = ‖innerSL ℝ (fu - fu₀)‖ := mul_one _
    _ ≤ ‖fu - fu₀‖ := hop3
    _ ≤ ε / 2 := hle
    _ < ε := half_lt_self hε

private lemma hasFDerivAt_potentialSum {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (u₀ : LatticeH1 N) :
    HasFDerivAt (fun u : LatticeH1 N ↦ ∑' x : Fin N → ℤ, potential f (u x))
      (potentialDeriv f hf_cont hf1 u₀) u₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := lp_norm_sub_fcomp_le_of_lp2 hf_cont hf1 u₀ hε
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with h hh
  have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hsum_u0h : Summable fun x : Fin N → ℤ ↦ potential f ((u₀ + h) x) :=
    hf1.summable_potential_comp hf_cont (u₀ + h)
  have hsum_u0 : Summable fun x : Fin N → ℤ ↦ potential f (u₀ x) :=
    hf1.summable_potential_comp hf_cont u₀
  have hsum_der : Summable fun x : Fin N → ℤ ↦ f (u₀ x) * h x :=
    hf1.summable_mul_apply hf_cont u₀ h
  have hdiff_eq : (∑' x : Fin N → ℤ, potential f ((u₀ + h) x)) -
      (∑' x : Fin N → ℤ, potential f (u₀ x)) - potentialDeriv f hf_cont hf1 u₀ h =
      ∑' x : Fin N → ℤ, (potential f ((u₀ + h) x) - potential f (u₀ x) - f (u₀ x) * h x) := by
    rw [potentialDeriv_apply, ← hsum_u0h.tsum_sub hsum_u0,
      ← (hsum_u0h.sub hsum_u0).tsum_sub hsum_der]
  have hmvt : ∀ x : Fin N → ℤ, ∃ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 ∧
      potential f ((u₀ + h) x) - potential f (u₀ x) = f (u₀ x + θ * h x) * h x := by
    intro x
    let φ : ℝ → ℝ := fun t ↦ potential f (u₀ x + t * h x)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ (f (u₀ x + t * h x) * h x) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ u₀ x + s * h x) (h x) t := by
        simpa using ((hasDerivAt_id t).mul_const (h x)).const_add (u₀ x)
      exact (hasDerivAt_potential hf_cont (u₀ x + t * h x)).comp t hlin
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ f (u₀ x + t * h x) * h x)
      zero_lt_one (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
    refine ⟨θ, Set.Ioo_subset_Icc_self hθ_mem, ?_⟩
    simp only [φ, zero_mul, add_zero, one_mul, sub_zero, div_one] at hθ_eq
    simpa [LatticeH1.add_apply] using hθ_eq.symm
  let θ_fn : (Fin N → ℤ) → ℝ := fun x ↦ Classical.choose (hmvt x)
  have hθ_mem : ∀ x, θ_fn x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ (Classical.choose_spec (hmvt x)).1
  have hθ_eq : ∀ x, potential f ((u₀ + h) x) - potential f (u₀ x) =
      f (u₀ x + θ_fn x * h x) * h x := fun x ↦ (Classical.choose_spec (hmvt x)).2
  have hw_mem : Memℓp (fun x : Fin N → ℤ ↦ u₀ x + θ_fn x * h x) 2 := by
    have hu0_sq : Summable fun x : Fin N → ℤ ↦ (u₀ x) ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        u₀.memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    have hh_sq : Summable fun x : Fin N → ℤ ↦ (h x) ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        h.memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_) ((hu0_sq.add hh_sq).mul_left 2)
    have hθ_sq : (θ_fn x * h x) ^ 2 ≤ (h x) ^ 2 := by
      rw [mul_pow]
      have hle1 : (θ_fn x) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ θ_fn x := (hθ_mem x).1
        have h1 : θ_fn x ≤ 1 := (hθ_mem x).2
        nlinarith
      nlinarith [sq_nonneg (h x)]
    nlinarith [sq_nonneg (u₀ x - θ_fn x * h x)]
  let w : LatticeH1 N := ⟨⟨fun x ↦ u₀ x + θ_fn x * h x, hw_mem⟩⟩
  have hw_lp2 : ‖latticeH1EquivLp2 N (w - u₀)‖ < δ := by
    have hsum_w : (∑' x : Fin N → ℤ, ((w - u₀) x) ^ 2) ≤ ∑' x : Fin N → ℤ, (h x) ^ 2 := by
      have hs1 : Summable fun x : Fin N → ℤ ↦ ((w - u₀) x) ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          (w - u₀).memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
      have hs2 : Summable fun x : Fin N → ℤ ↦ (h x) ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          h.memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
      refine hs1.tsum_le_tsum (fun x ↦ ?_) hs2
      have hsub_eq : (w - u₀) x = θ_fn x * h x := by simp [w, LatticeH1.sub_apply]
      rw [hsub_eq, mul_pow]
      have hle1 : (θ_fn x) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ θ_fn x := (hθ_mem x).1
        have h1 : θ_fn x ≤ 1 := (hθ_mem x).2
        nlinarith
      nlinarith [sq_nonneg (h x)]
    have hle_norm : ‖latticeH1EquivLp2 N (w - u₀)‖ ≤ ‖latticeH1EquivLp2 N h‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← lp_tsum_sq_eq_norm_sq, ← lp_tsum_sq_eq_norm_sq]
      exact hsum_w
    exact hle_norm.trans_lt ((norm_lp2_le_norm_latticeH1 h).trans_lt hh_lt)
  let fw : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 :=
    ⟨fun x ↦ f (w x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N w)⟩
  let fu₀ : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 :=
    ⟨fun x ↦ f (u₀ x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u₀)⟩
  have hfw_le : ‖fw - fu₀‖ ≤ ε := hbound w hw_lp2
  have hcs := lp.tsum_mul_le_mul_norm (p := 2) (q := 2) Real.HolderConjugate.two_two
    (fw - fu₀) (latticeH1EquivLp2 N h)
  have hterm_eq : ∀ x : Fin N → ℤ,
      potential f ((u₀ + h) x) - potential f (u₀ x) - f (u₀ x) * h x =
        (f (w x) - f (u₀ x)) * h x := fun x ↦ by
    rw [hθ_eq x]
    have hwx : w x = u₀ x + θ_fn x * h x := rfl
    rw [hwx]
    ring
  rw [hdiff_eq]
  simp_rw [hterm_eq]
  have hsum_term : Summable fun x : Fin N → ℤ ↦ (f (w x) - f (u₀ x)) * h x := by
    have hsub := (hf1.summable_mul_apply hf_cont w h).sub (hf1.summable_mul_apply hf_cont u₀ h)
    refine hsub.congr fun x ↦ ?_
    ring
  rw [Real.norm_eq_abs]
  calc
    |∑' x : Fin N → ℤ, (f (w x) - f (u₀ x)) * h x|
        ≤ ∑' x : Fin N → ℤ, |(f (w x) - f (u₀ x)) * h x| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_term.norm
    _ = ∑' x : Fin N → ℤ, ‖(fw - fu₀) x‖ * ‖(latticeH1EquivLp2 N h) x‖ :=
      tsum_congr fun x ↦ by
        rw [abs_mul]
        rfl
    _ ≤ ‖fw - fu₀‖ * ‖latticeH1EquivLp2 N h‖ := hcs.2
    _ ≤ ε * ‖h‖ := mul_le_mul hfw_le (norm_lp2_le_norm_latticeH1 h) (norm_nonneg _) hε.le

/-- Directional Fréchet derivative $I'(u) \in (H^1(\mathbb{Z}^N))^*$ given by
$I'(u)[v] = \sum_{x \in \mathbb{Z}^N} \Gamma(u, v)(x) - \sum_{x \in \mathbb{Z}^N} f(u(x))\,v(x)$.
Requires `Continuous f` and `IsZeroTangent f` so that $x \mapsto f(u(x))$ lies in
$\ell^2(\mathbb{Z}^N)$. -/
def energyFunctionalDeriv {N : ℕ} (f : ℝ → ℝ) (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (u : LatticeH1 N) : LatticeH1 N →L[ℝ] ℝ :=
  (innerSL ℝ u -
    (innerSL ℝ (latticeH1EquivLp2 N u)).comp (latticeH1EquivLp2 N).toContinuousLinearMap) -
  (innerSL ℝ (⟨fun x ↦ f (u x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u)⟩ :
    lp (fun _ : Fin N → ℤ ↦ ℝ) 2)).comp (latticeH1EquivLp2 N).toContinuousLinearMap

private lemma energyFunctionalDeriv_eq_sub {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (u : LatticeH1 N) :
    energyFunctionalDeriv f hf_cont hf1 u =
      dirichletEnergyDeriv u - potentialDeriv f hf_cont hf1 u :=
  rfl

theorem energyFunctionalDeriv_def {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (u : LatticeH1 N) :
    energyFunctionalDeriv f hf_cont hf1 u =
      (innerSL ℝ u -
        (innerSL ℝ (latticeH1EquivLp2 N u)).comp (latticeH1EquivLp2 N).toContinuousLinearMap) -
      (innerSL ℝ (⟨fun x ↦ f (u x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u)⟩ :
        lp (fun _ : Fin N → ℤ ↦ ℝ) 2)).comp (latticeH1EquivLp2 N).toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem energyFunctionalDeriv_apply {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (u v : LatticeH1 N) :
    energyFunctionalDeriv f hf_cont hf1 u v =
      (∑' x : Fin N → ℤ, gradForm u v x) - ∑' x : Fin N → ℤ, f (u x) * v x := by
  rw [energyFunctionalDeriv_eq_sub, sub_apply, dirichletEnergyDeriv_apply,
    potentialDeriv_apply]

/-- Fréchet differentiability of `energyFunctional N f` at every $u \in H^1(\mathbb{Z}^N)$
whenever $f$ is continuous and satisfies `IsZeroTangent f`. -/
theorem hasFDerivAt_energyFunctional {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (u : LatticeH1 N) :
    HasFDerivAt (energyFunctional N f) (energyFunctionalDeriv f hf_cont hf1 u) u := by
  have heq : energyFunctional N f =
      fun w : LatticeH1 N ↦
        (1 / 2 : ℝ) * dirichletEnergy w - ∑' x : Fin N → ℤ, potential f (w x) :=
    funext fun w ↦ energyFunctional_def N f w
  rw [heq, energyFunctionalDeriv_eq_sub]
  exact (hasFDerivAt_dirichletEnergyHalf u).sub (hasFDerivAt_potentialSum hf_cont hf1 u)

/-- $C^1$ regularity of `energyFunctional N f : LatticeH1 N → ℝ` whenever $f$ is continuous and
satisfies `IsZeroTangent f`. -/
theorem contDiff_energyFunctional {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) :
    ContDiff ℝ 1 (energyFunctional N f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_energyFunctional hf_cont hf1 u).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (energyFunctional N f) =
      energyFunctionalDeriv f hf_cont hf1 :=
    funext fun u ↦ (hasFDerivAt_energyFunctional hf_cont hf1 u).fderiv
  rw [hfderiv_eq]
  have heq : (energyFunctionalDeriv f hf_cont hf1 (N := N)) =
      fun u ↦ dirichletEnergyDeriv u - potentialDeriv f hf_cont hf1 u :=
    funext fun _ ↦ rfl
  rw [heq]
  have hcont_dir : Continuous (dirichletEnergyDeriv (N := N)) := by
    have h1 : Continuous (fun u : LatticeH1 N ↦ innerSL ℝ u) :=
      (innerSL ℝ (E := LatticeH1 N)).continuous
    have h2 : Continuous (fun u : LatticeH1 N ↦
        (innerSL ℝ (latticeH1EquivLp2 N u)).comp (latticeH1EquivLp2 N).toContinuousLinearMap) := by
      let compR : (lp (fun _ : Fin N → ℤ ↦ ℝ) 2 →L[ℝ] ℝ) →L[ℝ] (LatticeH1 N →L[ℝ] ℝ) :=
        ContinuousLinearMap.compL ℝ (LatticeH1 N) (lp (fun _ : Fin N → ℤ ↦ ℝ) 2) ℝ
          |>.flip (latticeH1EquivLp2 N).toContinuousLinearMap
      exact compR.continuous.comp
        ((innerSL ℝ (E := lp (fun _ : Fin N → ℤ ↦ ℝ) 2)).continuous.comp
          (latticeH1EquivLp2 N).continuous)
    exact h1.sub h2
  exact hcont_dir.sub (continuous_potentialDeriv hf_cont hf1)

/-- Continuity of `energyFunctional N f` on $H^1(\mathbb{Z}^N)$ under `Continuous f` and
`IsZeroTangent f`. -/
theorem continuous_energyFunctional {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) :
    Continuous (energyFunctional N f) :=
  (contDiff_energyFunctional hf_cont hf1).continuous

/-- **Lagrange multiplier rule on $S_m$**: if $f$ is continuous and satisfies `IsZeroTangent f`,
$m > 0$, and $u \in S_m$ minimizes $I$ over $S_m$, then $u$ satisfies
`IsNormalizedSolution N f m u lam` with explicit Lagrange multiplier
$\lambda = (\mathcal{E}(u) - \sum_x f(u(x))\,u(x)) / m$. -/
theorem exists_lagrangeMultiplier_of_isMinOn {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 < m) {u : LatticeH1 N}
    (hu : u ∈ massSphere N m)
    (hmin : ∀ v ∈ massSphere N m, energyFunctional N f u ≤ energyFunctional N f v) :
    ∃ lam : ℝ, IsNormalizedSolution N f m u lam := by
  let lam : ℝ := (dirichletEnergy u - ∑' x : Fin N → ℤ, f (u x) * u x) / m
  refine ⟨lam, hu, fun y ↦ ?_⟩
  let e_y : LatticeH1 N := LatticeH1.single N y 1
  let q : ℝ → LatticeH1 N := fun t ↦ u + t • e_y
  let r : ℝ → ℝ := fun t ↦ ‖latticeH1EquivLp2 N (q t)‖ ^ 2
  let γ : ℝ → LatticeH1 N := fun t ↦ (Real.sqrt m / Real.sqrt (r t)) • q t
  have hq0 : q 0 = u := by simp [q]
  have hr0 : r 0 = m := by
    change ‖latticeH1EquivLp2 N (q 0)‖ ^ 2 = m
    rw [hq0]
    exact mem_massSphere_iff.mp hu
  have hq_deriv : HasDerivAt q e_y 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • e_y) ((1 : ℝ) • e_y) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const e_y
    simpa [q] using h1.const_add u
  have hL_deriv : HasDerivAt (fun t : ℝ ↦ latticeH1EquivLp2 N (q t))
      (latticeH1EquivLp2 N e_y) 0 :=
    (latticeH1EquivLp2 N).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hq_deriv
  have hr_deriv : HasDerivAt r (2 * ⟪latticeH1EquivLp2 N u, latticeH1EquivLp2 N e_y⟫_ℝ) 0 := by
    simpa [r, hq0] using hL_deriv.norm_sq
  have hr_cont : Continuous r := by
    have hqc : Continuous q := continuous_const.add (continuous_id.smul continuous_const)
    exact ((latticeH1EquivLp2 N).continuous.comp hqc).norm.pow 2
  have hr_pos_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < r t :=
    (hr_cont.continuousAt.tendsto.eventually (Ioi_mem_nhds (by simpa [hr0] using hm)))
  have hγ_sphere : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ massSphere N m := by
    filter_upwards [hr_pos_nhds] with t ht
    rw [mem_massSphere_iff, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
      Real.sq_sqrt hm.le, Real.sq_sqrt ht.le]
    change (m / r t) * r t = m
    exact div_mul_cancel₀ m ht.ne'
  have hmin_comp : IsLocalMin (fun t : ℝ ↦ energyFunctional N f (γ t)) 0 := by
    rw [IsLocalMin, IsMinFilter, eventually_iff]
    refine Filter.mem_of_superset hγ_sphere fun t ht ↦ ?_
    have hγ0 : γ 0 = u := by
      simp [γ, hr0, hq0, div_self (Real.sqrt_pos.mpr hm).ne']
    rw [hγ0]
    exact hmin (γ t) ht
  have hsqrt_r_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (r t))
      ((2 * ⟪latticeH1EquivLp2 N u, latticeH1EquivLp2 N e_y⟫_ℝ) / (2 * Real.sqrt m)) 0 := by
    have hs := hr_deriv.sqrt (by simpa [hr0] using hm.ne')
    simpa [hr0] using hs
  have hscale_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt m / Real.sqrt (r t))
      (-⟪latticeH1EquivLp2 N u, latticeH1EquivLp2 N e_y⟫_ℝ / m) 0 := by
    have hconst : HasDerivAt (fun _ : ℝ ↦ Real.sqrt m) 0 0 := hasDerivAt_const 0 (Real.sqrt m)
    have hdiv := hconst.div hsqrt_r_deriv (by simpa [hr0] using (Real.sqrt_pos.mpr hm).ne')
    have hval : (0 * Real.sqrt (r 0) -
        Real.sqrt m * ((2 * ⟪latticeH1EquivLp2 N u, latticeH1EquivLp2 N e_y⟫_ℝ) /
          (2 * Real.sqrt m))) / Real.sqrt (r 0) ^ 2 =
        -⟪latticeH1EquivLp2 N u, latticeH1EquivLp2 N e_y⟫_ℝ / m := by
      rw [hr0, Real.sq_sqrt hm.le]
      have hs_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
      field_simp [hs_ne, hm.ne']
      ring
    rwa [hval] at hdiv
  have hγ_deriv : HasDerivAt γ
      ((-⟪latticeH1EquivLp2 N u, latticeH1EquivLp2 N e_y⟫_ℝ / m) • u + e_y) 0 := by
    have hsm := hscale_deriv.smul hq_deriv
    have h0_eq : (Real.sqrt m / Real.sqrt (r 0)) • e_y = e_y := by
      simp [hr0, div_self (Real.sqrt_pos.mpr hm).ne']
    rw [hq0, h0_eq, add_comm] at hsm
    exact hsm
  have hcomp_deriv : HasDerivAt (fun t : ℝ ↦ energyFunctional N f (γ t))
      (energyFunctionalDeriv f hf_cont hf1 u
        ((-⟪latticeH1EquivLp2 N u, latticeH1EquivLp2 N e_y⟫_ℝ / m) • u + e_y)) 0 := by
    have hγ0 : γ 0 = u := by
      simp [γ, hr0, hq0, div_self (Real.sqrt_pos.mpr hm).ne']
    exact (hasFDerivAt_energyFunctional hf_cont hf1 u).comp_hasDerivAt_of_eq 0 hγ_deriv hγ0.symm
  have hfermat : energyFunctionalDeriv f hf_cont hf1 u
      ((-⟪latticeH1EquivLp2 N u, latticeH1EquivLp2 N e_y⟫_ℝ / m) • u + e_y) = 0 :=
    hmin_comp.hasDerivAt_eq_zero hcomp_deriv
  have h_inner_ey : ⟪latticeH1EquivLp2 N u, latticeH1EquivLp2 N e_y⟫_ℝ = u y := by
    rw [latticeH1EquivLp2_apply, latticeH1EquivLp2_apply, lp.inner_eq_tsum]
    have heq : (fun x : Fin N → ℤ ↦ ⟪u.toLp x, e_y.toLp x⟫_ℝ) =
        fun x : Fin N → ℤ ↦ if x = y then u y else 0 := by
      ext x
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
      change e_y x * u x = if x = y then u y else 0
      dsimp [e_y]
      rw [LatticeH1.single_apply]
      rcases eq_or_ne x y with rfl | hxy
      · simp
      · simp [hxy]
    rw [heq, tsum_ite_eq]
  have hI_u : energyFunctionalDeriv f hf_cont hf1 u u =
      dirichletEnergy u - ∑' x : Fin N → ℤ, f (u x) * u x := by
    rw [energyFunctionalDeriv_apply, dirichletEnergy_def]
    congr 1
  have hI_ey : energyFunctionalDeriv f hf_cont hf1 u e_y =
      negGridLaplacian u y - f (u y) := by
    rw [energyFunctionalDeriv_apply, tsum_gradForm_eq_tsum_negGridLaplacian_mul u.memℓp e_y.memℓp]
    have h1 : (∑' x : Fin N → ℤ, negGridLaplacian u x * e_y x) = negGridLaplacian u y := by
      have heq : (fun x : Fin N → ℤ ↦ negGridLaplacian u x * e_y x) =
          fun x : Fin N → ℤ ↦ if x = y then negGridLaplacian u y else 0 := by
        ext x
        dsimp [e_y]
        rw [LatticeH1.single_apply]
        rcases eq_or_ne x y with rfl | hxy
        · simp
        · simp [hxy]
      rw [heq, tsum_ite_eq]
    have h2 : (∑' x : Fin N → ℤ, f (u x) * e_y x) = f (u y) := by
      have heq : (fun x : Fin N → ℤ ↦ f (u x) * e_y x) =
          fun x : Fin N → ℤ ↦ if x = y then f (u y) else 0 := by
        ext x
        dsimp [e_y]
        rw [LatticeH1.single_apply]
        rcases eq_or_ne x y with rfl | hxy
        · simp
        · simp [hxy]
      rw [heq, tsum_ite_eq]
    rw [h1, h2]
  rw [map_add, map_smul, smul_eq_mul, h_inner_ey, hI_u, hI_ey] at hfermat
  have hmul : negGridLaplacian u y - f (u y) = lam * u y := by
    dsimp [lam]
    field_simp [hm.ne'] at hfermat ⊢
    linarith
  linarith

/-- **Strict positivity of nonnegative constrained minimizers**: if $f$ is continuous and
satisfies `IsZeroTangent f`, $m > 0$, $u \in S_m$ minimizes $I$ over $S_m$, and $u \ge 0$
pointwise on $\mathbb{Z}^N$, then $u(x) > 0$ for every $x \in \mathbb{Z}^N$. -/
theorem pos_of_nonneg_of_isMinOn_massSphere {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 < m) {u : LatticeH1 N}
    (hu : u ∈ massSphere N m) (hnonneg : ∀ x : Fin N → ℤ, 0 ≤ u x)
    (hmin : ∀ v ∈ massSphere N m, energyFunctional N f u ≤ energyFunctional N f v) :
    ∀ x : Fin N → ℤ, 0 < u x := by
  obtain ⟨lam, _, hsol⟩ := exists_lagrangeMultiplier_of_isMinOn hf_cont hf1 hm hu hmin
  refine pos_of_nonneg_of_negGridLaplacian_eq_zero hnonneg
    (exists_ne_zero_of_mem_massSphere hm hu) fun x hx ↦ ?_
  rw [hsol x, hx, hf1.apply_zero hf_cont, mul_zero, add_zero]

end CalculusAndEulerLagrange

end Papers.arxiv_2507_01591
