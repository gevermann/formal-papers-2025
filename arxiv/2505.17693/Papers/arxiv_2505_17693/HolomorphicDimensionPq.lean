module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Samuele Mongodi, John
   N. Treuer, "The Levi $q$-core and Property ($P_q$)", arXiv:2505.17693 (v1),
   https://arxiv.org/abs/2505.17693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.PropertyPq
public import Papers.arxiv_2505_17693.LeviQCore

import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2505_17693.CountableUnionPq
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.LeviForm

/-!
# Property ($P_q$) on Submanifolds of Holomorphic Dimension Strictly Less Than $q$

This module formalizes Proposition 2.10 of Gian Maria
Dall'Ara, Samuele Mongodi, and John N. Treuer, *The Levi $q$-core and Property ($P_q$)*
(`arXiv:2505.17693`), proving under standard Lean axioms that any compact subset `K` of a
$C^\infty$ embedded real submanifold `S ⊆ frontier Ω` on which
`dim_ℂ (𝒩_p ∩ H_p S) < q` satisfies Catlin--Sibony Property ($P_q$).

## Main declarations

- `Papers.arxiv_2505_17693.hasPropertyPq_of_isCompact_subset_submanifold_finrank_inter_lt`:
  Proposition 2.10 for a subset `S : Set ↥(frontier Ω)` whose ambient image is a $C^\infty$
  embedded submanifold satisfying
  `dim_ℂ (leviNullDist Ω p ⊓ complexSubmanifoldTangentSubspace _ S p) < q`.
- `Papers.arxiv_2505_17693.hasPropertyPq_of_isCompact_subset_embeddedSubmanifold_frontier`:
  ambient-subset version for `S ⊆ frontier Ω`.

## Source correspondence

- `q_core.tex`, Section 2, Proposition 2.10 (`L234–235`), proved via the Bessel--Young quadratic
  defining-function
  construction (cf. Sibony 1987, Proposition 1.12; Straube 2010, Proposition 4.15).

## Formalization Notes

None.
-/

public section

open Complex Filter Finset Function InnerProductSpace Metric Module Set TauCeti Topology
open scoped ContDiff Gradient Manifold Topology

noncomputable section

namespace Papers.arxiv_2505_17693

section HolomorphicDimensionPq

private lemma re_leviForm_sq_of_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) (hx : f x = 0) (v : V) :
    (TauCeti.leviForm (fun z ↦ (f z) ^ 2) x v v).re =
      (1 / 2 : ℝ) * ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) v‖ ^ 2 := by
  have hφ : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ 2) (f x) := (contDiff_id.pow 2).contDiffAt
  have hcomp := Complex.re_leviForm_scalar_comp_apply hφ hf v
  have hderiv : deriv (fun s : ℝ ↦ s ^ 2) (f x) = 0 := by
    rw [(hasDerivAt_pow 2 (f x)).deriv, hx]
    simp
  have hderiv2 : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) (f x) = 2 := by
    rw [iteratedDeriv_pow]; norm_num
  have hnorm : ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) v‖ ^ 2 =
      fderiv ℝ f x v ^ 2 + fderiv ℝ f x (Complex.I • v) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, StrongDual.extendRCLike_apply]
    simp only [Complex.coe_algebraMap, RCLike.I_to_complex, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_zero,
      Complex.sub_im, Complex.mul_im, zero_add, zero_sub]
    ring
  change (TauCeti.leviForm ((fun s : ℝ ↦ s ^ 2) ∘ f) x v v).re = _
  rw [hcomp, hderiv, hderiv2, hnorm]
  ring

private lemma abs_re_leviForm_le_half_opNorm_mul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (f : V → ℝ) (x u w : V) :
    |(TauCeti.leviForm f x u w).re| ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ / 2) * ‖u‖ * ‖w‖ := by
  rw [TauCeti.re_leviForm_apply]
  have h1 : |fderiv ℝ (fderiv ℝ f) x u w| ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖w‖ := by
    simpa only [Real.norm_eq_abs] using (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ u w
  have h2 : |fderiv ℝ (fderiv ℝ f) x (Complex.I • u) (Complex.I • w)| ≤
      ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖w‖ := by
    have hnorm : ‖Complex.I • u‖ = ‖u‖ ∧ ‖Complex.I • w‖ = ‖w‖ := by
      simp [norm_smul, Complex.norm_I]
    simpa only [Real.norm_eq_abs, hnorm.1, hnorm.2] using
      (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ (Complex.I • u) (Complex.I • w)
  have htri : |fderiv ℝ (fderiv ℝ f) x u w +
      fderiv ℝ (fderiv ℝ f) x (Complex.I • u) (Complex.I • w)| ≤
      2 * (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖w‖) :=
    (abs_add_le _ _).trans (by linarith)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

private lemma norm_extendRCLike_fderiv_eq_mul_norm_of_mem_orthogonal {n : ℕ}
    {Ω U : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hopen : IsOpen Ω) {p₀ : ↥(frontier Ω)}
    (hρ : EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ p₀.1)
    {vN : EuclideanSpace ℂ (Fin n)} (hvN : vN ∈ (complexTangentHypertangent Ω p₀)ᗮ) :
    ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p₀.1) vN‖ = ‖∇ ρ p₀.1‖ * ‖vN‖ := by
  let H := complexTangentHypertangent Ω p₀
  have hgrad_ne : ‖∇ ρ p₀.1‖ ≠ 0 := norm_ne_zero_iff.mpr hρ.2.2.2.1
  let n₀ : EuclideanSpace ℂ (Fin n) := ((‖∇ ρ p₀.1‖⁻¹ : ℝ) : ℂ) • ∇ ρ p₀.1
  have hn₀_norm : ‖n₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hgrad_ne]
  have hn₀_orth : ∀ w ∈ H, ⟪w, n₀⟫_ℂ = 0 := fun w hw ↦ by
    have hw_ext := (mem_complexTangentHypertangent_iff_extendRCLike
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) hopen hρ).mp hw
    rw [extendRCLike_fderiv_eq_inner_gradient] at hw_ext
    rw [inner_smul_right, ← inner_conj_symm, hw_ext, map_zero, mul_zero]
  let w : EuclideanSpace ℂ (Fin n) := vN - ⟪n₀, vN⟫_ℂ • n₀
  have hw_H : w ∈ H := by
    rw [mem_complexTangentHypertangent_iff_extendRCLike
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) hopen hρ, extendRCLike_fderiv_eq_inner_gradient]
    have hgrad_eq : ∇ ρ p₀.1 = ((‖∇ ρ p₀.1‖ : ℝ) : ℂ) • n₀ := by
      simp only [n₀, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hgrad_ne,
        Complex.ofReal_one, one_smul]
    rw [hgrad_eq, inner_smul_left, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hn₀_norm]
    simp
  have hw_orth : ⟪vN, w⟫_ℂ = 0 := by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal H vN).mp hvN w hw_H, map_zero]
  have hw_norm0 : ‖w‖ = 0 := by
    have hw_self : ⟪w, w⟫_ℂ = 0 := by
      have hw1 : ⟪⟪n₀, vN⟫_ℂ • n₀, w⟫_ℂ = 0 := by
        rw [inner_smul_left, ← inner_conj_symm n₀ w, hn₀_orth w hw_H, map_zero, mul_zero]
      rw [show w = vN - ⟪n₀, vN⟫_ℂ • n₀ from rfl, inner_sub_left, hw_orth, hw1, sub_zero]
    exact norm_eq_zero.mpr (inner_self_eq_zero.mp hw_self)
  have hvN_eq : vN = ⟪n₀, vN⟫_ℂ • n₀ := sub_eq_zero.mp (norm_eq_zero.mp hw_norm0)
  conv_lhs =>
    rw [extendRCLike_fderiv_eq_inner_gradient,
      show ∇ ρ p₀.1 = ((‖∇ ρ p₀.1‖ : ℝ) : ℂ) • n₀ from by
        simp only [n₀, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hgrad_ne,
          Complex.ofReal_one, one_smul],
      inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
  conv_rhs => rw [hvN_eq, norm_smul, hn₀_norm, mul_one]

private lemma norm_sq_starProjection_eq_sum_inner {n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (w : EuclideanSpace ℂ (Fin n)) :
    let b := stdOrthonormalBasis ℂ ↥K
    ‖K.starProjection w‖ ^ 2 =
      ∑ j : Fin (Module.finrank ℂ ↥K), ‖⟪(b j : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ 2 := by
  intro b
  let kw : ↥K := ⟨K.starProjection w, K.starProjection_apply_mem w⟩
  have hnorm_kw : ‖K.starProjection w‖ ^ 2 = ‖b.repr kw‖ ^ 2 := by
    change ‖(kw : EuclideanSpace ℂ (Fin n))‖ ^ 2 = _
    rw [b.repr.norm_map kw]; rfl
  rw [hnorm_kw, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [b.repr_apply_apply]
  have hproj : ⟪(b j : EuclideanSpace ℂ (Fin n)), K.starProjection w⟫_ℂ =
      ⟪(b j : EuclideanSpace ℂ (Fin n)), w⟫_ℂ := by
    have horth : ⟪(b j : EuclideanSpace ℂ (Fin n)), w - K.starProjection w⟫_ℂ = 0 :=
      ((Submodule.mem_orthogonal K _).mp (K.sub_starProjection_mem_orthogonal w)) _ (b j).2
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  change ‖⟪b j, kw⟫_ℂ‖ ^ 2 = _
  rw [show ⟪b j, kw⟫_ℂ = ⟪(b j : EuclideanSpace ℂ (Fin n)), K.starProjection w⟫_ℂ from rfl, hproj]

private lemma sum_norm_sq_proj_perp_ge_one {n q : ℕ}
    (H K₀ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hK₀H : K₀ ≤ H)
    (hdim : Module.finrank ℂ ↥K₀ < q)
    (v : Fin q → EuclideanSpace ℂ (Fin n)) (hv : Orthonormal ℂ v) :
    (1 : ℝ) ≤ ∑ r : Fin q,
      (‖K₀ᗮ.starProjection (H.starProjection (v r))‖ ^ 2 +
        ‖Hᗮ.starProjection (v r)‖ ^ 2) := by
  let b := stdOrthonormalBasis ℂ ↥K₀
  have hK₀_eq : ∀ w : EuclideanSpace ℂ (Fin n),
      K₀.starProjection (H.starProjection w) = K₀.starProjection w := fun w ↦ by
    have hHperp_le : Hᗮ ≤ K₀ᗮ := Submodule.orthogonal_le hK₀H
    have hzero : K₀.starProjection (Hᗮ.starProjection w) = 0 :=
      (K₀.starProjection_apply_eq_zero_iff).mpr (hHperp_le (Hᗮ.starProjection_apply_mem w))
    conv_rhs => rw [← H.starProjection_add_starProjection_orthogonal w]
    rw [map_add, hzero, add_zero]
  have hpt : ∀ r : Fin q,
      ‖K₀ᗮ.starProjection (H.starProjection (v r))‖ ^ 2 + ‖Hᗮ.starProjection (v r)‖ ^ 2 =
        ‖v r‖ ^ 2 - ‖K₀.starProjection (v r)‖ ^ 2 := fun r ↦ by
    have h1 := Submodule.norm_sq_eq_add_norm_sq_starProjection (v r) H
    have h2 := Submodule.norm_sq_eq_add_norm_sq_starProjection (H.starProjection (v r)) K₀
    rw [hK₀_eq (v r)] at h2
    linarith
  simp_rw [hpt, Finset.sum_sub_distrib]
  have hsum_norm : ∑ r : Fin q, ‖v r‖ ^ 2 = (q : ℝ) := by
    simp_rw [hv.1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have hsum_K₀ : ∑ r : Fin q, ‖K₀.starProjection (v r)‖ ^ 2 ≤ (Module.finrank ℂ ↥K₀ : ℝ) := by
    simp_rw [norm_sq_starProjection_eq_sum_inner K₀]
    rw [Finset.sum_comm]
    calc ∑ j : Fin (Module.finrank ℂ ↥K₀), ∑ r : Fin q,
          ‖⟪(b j : EuclideanSpace ℂ (Fin n)), v r⟫_ℂ‖ ^ 2
        = ∑ j : Fin (Module.finrank ℂ ↥K₀), ∑ r : Fin q,
          ‖⟪v r, (b j : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← inner_conj_symm, Complex.norm_conj]
      _ ≤ ∑ j : Fin (Module.finrank ℂ ↥K₀), ‖(b j : EuclideanSpace ℂ (Fin n))‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hv.sum_inner_products_le _
      _ = (Module.finrank ℂ ↥K₀ : ℝ) := by
            have hbn : ∀ j : Fin (Module.finrank ℂ ↥K₀),
                ‖(b j : EuclideanSpace ℂ (Fin n))‖ ^ 2 = 1 := fun j ↦ by
              change ‖b j‖ ^ 2 = 1; rw [b.orthonormal.1 j, one_pow]
            simp_rw [hbn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one]
  have hle_q : (Module.finrank ℂ ↥K₀ : ℝ) ≤ (q : ℝ) - 1 := by
    have hk : Module.finrank ℂ ↥K₀ + 1 ≤ q := hdim
    have hk' : (Module.finrank ℂ ↥K₀ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hk
    linarith
  linarith

private lemma exists_positive_quad_lower_bound_on_subspace {n r : ℕ}
    {Ω U_ρ : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hΩ : Complex.IsPseudoconvex Ω) {p₀ : ↥(frontier Ω)}
    (hρ : EuclideanGeometry.IsLocalDefiningFun ∞ Ω U_ρ ρ p₀.1)
    {S : Set ↥(frontier Ω)}
    (L : Fin r → (EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ))
    (hT_eq : complexSubmanifoldTangentSubspace (EuclideanSpace ℂ (Fin n)) S p₀ =
      ⨅ i : Fin r, LinearMap.ker (L i).toLinearMap) :
    let H := complexTangentHypertangent Ω p₀
    let K₀ := leviNullDist Ω p₀ ⊓
      complexSubmanifoldTangentSubspace (EuclideanSpace ℂ (Fin n)) S p₀
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u ∈ H ⊓ K₀ᗮ,
      δ * ‖u‖ ^ 2 ≤ (TauCeti.leviForm ρ p₀.1 u u).re + ∑ i : Fin r, ‖L i u‖ ^ 2 := by
  intro H K₀
  let V := EuclideanSpace ℂ (Fin n)
  let Q : V → ℝ := fun u ↦ (TauCeti.leviForm ρ p₀.1 u u).re + ∑ i : Fin r, ‖L i u‖ ^ 2
  have hQ_pos : ∀ u ∈ H ⊓ K₀ᗮ, u ≠ 0 → 0 < Q u := by
    intro u ⟨huH, huK₀p⟩ hune
    have h1 : 0 ≤ (TauCeti.leviForm ρ p₀.1 u u).re :=
      re_leviForm_nonneg_of_mem_complexTangentHypertangent hΩ hρ huH
    have h2 : 0 ≤ ∑ i : Fin r, ‖L i u‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    by_contra hle; push Not at hle
    have h0 : Q u = 0 := le_antisymm hle (add_nonneg h1 h2)
    have hre0 : (TauCeti.leviForm ρ p₀.1 u u).re = 0 := by linarith
    have hsum0 : ∑ i : Fin r, ‖L i u‖ ^ 2 = 0 := by linarith
    have huN : u ∈ leviNullDist Ω p₀ :=
      (mem_leviNullDist_iff_re_leviForm_eq_zero hΩ hρ).mpr ⟨huH, hre0⟩
    have huT : u ∈ complexSubmanifoldTangentSubspace V S p₀ := by
      rw [hT_eq, Submodule.mem_iInf]
      intro i
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sq_nonneg ‖L j u‖)).mp hsum0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
    have huK₀ : u ∈ K₀ := ⟨huN, huT⟩
    have hu_self : ⟪u, u⟫_ℂ = 0 := (Submodule.mem_orthogonal K₀ u).mp huK₀p u huK₀
    exact hune (inner_self_eq_zero.mp hu_self)
  have hQ_scale : ∀ (a : ℝ) (u : V), Q ((a : ℂ) • u) = a ^ 2 * Q u := by
    intro a u
    have hlevi : (TauCeti.leviForm ρ p₀.1 ((a : ℂ) • u) ((a : ℂ) • u)).re =
        a ^ 2 * (TauCeti.leviForm ρ p₀.1 u u).re := by
      rw [LinearMap.map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
    have hL : ∑ i : Fin r, ‖L i ((a : ℂ) • u)‖ ^ 2 = a ^ 2 * ∑ i : Fin r, ‖L i u‖ ^ 2 := by
      simp_rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Finset.mul_sum]
    dsimp only [Q]
    rw [hlevi, hL, mul_add]
  have hQ_cont : Continuous Q := by
    let D2 := fderiv ℝ (fderiv ℝ ρ) p₀.1
    have hD2_cont : Continuous fun u : V ↦ D2 u u :=
      D2.continuous₂.comp (continuous_id.prodMk continuous_id)
    have hD2_I_cont : Continuous fun u : V ↦ D2 (Complex.I • u) (Complex.I • u) :=
      D2.continuous₂.comp ((continuous_const_smul Complex.I).prodMk
        (continuous_const_smul Complex.I))
    have hre_cont : Continuous fun u : V ↦ (TauCeti.leviForm ρ p₀.1 u u).re :=
      ((hD2_cont.add hD2_I_cont).div_const 4).congr fun u ↦ by
        rw [TauCeti.re_leviForm_apply]; rfl
    have hsum_cont : Continuous fun u : V ↦ ∑ j : Fin r, ‖L j u‖ ^ 2 := by
      suffices h : ∀ s : Finset (Fin r), Continuous fun u : V ↦ ∑ j ∈ s, ‖L j u‖ ^ 2 from
        h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s hi ih =>
        have hsq : Continuous fun u : V ↦ ‖L i u‖ ^ 2 :=
          (continuous_pow 2).comp (L i).continuous.norm
        refine (hsq.add ih).congr fun u ↦ ?_
        rw [Pi.add_apply, Finset.sum_insert hi]
    exact hre_cont.add hsum_cont
  let S_comp : Set V := ((H ⊓ K₀ᗮ : Submodule ℂ V) : Set V) ∩ Metric.sphere (0 : V) 1
  have hS_comp : IsCompact S_comp :=
    (isCompact_sphere (0 : V) 1).of_isClosed_subset
      ((H ⊓ K₀ᗮ).isClosed_of_finiteDimensional.inter isClosed_sphere) inter_subset_right
  rcases S_comp.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, le_rfl, fun u hu ↦ ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; simp
    · exfalso
      have hw : ((‖u‖⁻¹ : ℝ) : ℂ) • u ∈ S_comp := by
        refine ⟨(H ⊓ K₀ᗮ).smul_mem _ hu, mem_sphere_zero_iff_norm.mpr ?_⟩
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
      rw [hemp] at hw
      exact hw
  · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn hne hQ_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem.2
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    have hQu₀_pos : 0 < Q u₀ := hQ_pos u₀ hu₀_mem.1 hu₀_ne
    let δ : ℝ := min (Q u₀) 1
    have hδ_pos : 0 < δ := lt_min hQu₀_pos zero_lt_one
    refine ⟨δ, hδ_pos, min_le_right _ _, fun u hu ↦ ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let a : ℝ := ‖u‖⁻¹
      let w : V := (a : ℂ) • u
      have hw_mem : w ∈ S_comp := by
        refine ⟨(H ⊓ K₀ᗮ).smul_mem _ hu, mem_sphere_zero_iff_norm.mpr ?_⟩
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hun.le),
          inv_mul_cancel₀ hun.ne']
      have hmin : δ ≤ Q w := (min_le_left (Q u₀) 1).trans (hu₀_min hw_mem)
      rw [show Q w = a ^ 2 * Q u from hQ_scale a u] at hmin
      have hmul : δ * ‖u‖ ^ 2 ≤ (a ^ 2 * Q u) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      have hcancel : (a ^ 2 * Q u) * ‖u‖ ^ 2 = Q u := by
        dsimp only [a]; field_simp [hun.ne']
      exact hmul.trans_eq hcancel

private lemma exists_ball_hasPropertyPq_inter_of_submanifold_at {n q d : ℕ} (hq1 : 1 ≤ q)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : Complex.IsPseudoconvex Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    {S : Set ↥(frontier Ω)}
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ d (Subtype.val '' S))
    {p₀ : ↥(frontier Ω)} (hp₀S : p₀ ∈ S)
    (hdim₀ : Module.finrank ℂ
      ↥(leviNullDist Ω p₀ ⊓ complexSubmanifoldTangentSubspace _ S p₀) < q) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ K' : Set (EuclideanSpace ℂ (Fin n)),
        K' ⊆ (Subtype.val '' S) ∩ Metric.ball p₀.1 r₀ → Complex.HasPropertyPq q K' := by
  let V := EuclideanSpace ℂ (Fin n)
  let S_V : Set V := Subtype.val '' S
  obtain ⟨U_ρ, ρ, hU_ρ_open, hp₀U_ρ, hρ_smooth, -, hfrU_ρ, -, hall_ρ⟩ :=
    exists_localDefiningFun_everywhere_of_hasSmoothBoundaryAt hΩ.isOpen (hsm.2 p₀.1 p₀.2)
  have hρ_p₀ : EuclideanGeometry.IsLocalDefiningFun ∞ Ω U_ρ ρ p₀.1 :=
    (hall_ρ p₀.1 ⟨p₀.2, hp₀U_ρ⟩).2
  have hρ_p₀_zero : ρ p₀.1 = 0 := by
    have hmem : p₀.1 ∈ {z ∈ U_ρ | ρ z = 0} := hfrU_ρ ▸ ⟨p₀.2, hp₀U_ρ⟩
    exact hmem.2
  let r : ℕ := Module.finrank ℝ V - d
  obtain ⟨W_g, g, hW_g_open, hp₀W_g, hg_smooth, hSW_g, -, hker_g⟩ :=
    hS.exists_local_submersion (by simp : (1 : ℕ∞ω) ≤ ∞) ⟨p₀, hp₀S, rfl⟩
  have hg_cd : ContDiffOn ℝ ∞ g W_g := contMDiffOn_iff_contDiffOn.mp hg_smooth
  have hg_p₀_zero : ∀ i : Fin r, g p₀.1 i = 0 := by
    have hmem : p₀.1 ∈ {z ∈ W_g | g z = 0} := hSW_g ▸ ⟨⟨p₀, hp₀S, rfl⟩, hp₀W_g⟩
    intro i; exact congrFun hmem.2 i
  have hg_diff : DifferentiableAt ℝ g p₀.1 :=
    ((hg_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt
      (hW_g_open.mem_nhds hp₀W_g)).differentiableAt one_ne_zero
  have hmf_g : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r → ℝ) g p₀.1 = fderiv ℝ g p₀.1 :=
    hg_diff.hasFDerivAt.hasMFDerivAt.mfderiv
  have hg_comp_cd : ∀ i : Fin r, ContDiffOn ℝ ∞ (fun z ↦ g z i) W_g := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).contDiff.comp_contDiffOn
      hg_cd
  have hfd_gi : ∀ (i : Fin r) (v : V),
      fderiv ℝ (fun z ↦ g z i) p₀.1 v = fderiv ℝ g p₀.1 v i := fun i v ↦ by
    have hfd : HasFDerivAt (fun z ↦ g z i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
          (fderiv ℝ g p₀.1)) p₀.1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).hasFDerivAt.comp p₀.1
        hg_diff.hasFDerivAt
    rw [hfd.fderiv]; rfl
  let L : Fin r → (V →L[ℂ] ℂ) :=
    fun i ↦ StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z ↦ g z i) p₀.1)
  have hT_eq : complexSubmanifoldTangentSubspace V S p₀ =
      ⨅ i : Fin r, LinearMap.ker (L i).toLinearMap := by
    have hker_mf : ∀ w : V,
        w ∈ LinearMap.ker (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r → ℝ) g p₀.1).toLinearMap ↔
          ∀ i : Fin r, fderiv ℝ g p₀.1 w i = 0 := fun w ↦ by
      have hcongr : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r → ℝ) g p₀.1) w = fderiv ℝ g p₀.1 w :=
        DFunLike.congr_fun hmf_g w
      change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r → ℝ) g p₀.1) w = 0 ↔ _
      rw [hcongr]
      exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
    ext v
    change (v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) S_V p₀.1 ∧
        Complex.I • v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) S_V p₀.1) ↔
      v ∈ ⨅ i : Fin r, LinearMap.ker (L i).toLinearMap
    rw [← hker_g, hker_mf v, hker_mf (Complex.I • v), Submodule.mem_iInf]
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L]
    constructor
    · rintro ⟨hv, hIv⟩ i
      apply Complex.ext
      · simp only [StrongDual.extendRCLike_apply, Complex.coe_algebraMap, RCLike.I_to_complex,
          Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, Complex.zero_re]
        rw [hfd_gi i v, hv i]
      · simp only [StrongDual.extendRCLike_apply, Complex.coe_algebraMap, RCLike.I_to_complex,
          Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_re, zero_sub, neg_eq_zero, Complex.zero_im]
        rw [hfd_gi i (Complex.I • v), hIv i]
        simp
    · intro hL
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hre := congrArg Complex.re (hL i)
        simp only [StrongDual.extendRCLike_apply, Complex.coe_algebraMap, RCLike.I_to_complex,
          Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, Complex.zero_re] at hre
        simpa [← hfd_gi i v] using hre
      · have him := congrArg Complex.im (hL i)
        simp only [StrongDual.extendRCLike_apply, Complex.coe_algebraMap, RCLike.I_to_complex,
          Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_re, zero_sub, neg_eq_zero, Complex.zero_im] at him
        simpa [← hfd_gi i (Complex.I • v)] using him
  let H := complexTangentHypertangent Ω p₀
  let K₀ := leviNullDist Ω p₀ ⊓ complexSubmanifoldTangentSubspace V S p₀
  obtain ⟨δ, hδ_pos, -, hδ_bound⟩ :=
    exists_positive_quad_lower_bound_on_subspace hΩ hρ_p₀ L hT_eq
  let M_ρ : ℝ := ‖fderiv ℝ (fderiv ℝ ρ) p₀.1‖ / 2
  have hM_ρ_nn : 0 ≤ M_ρ := div_nonneg (norm_nonneg _) zero_le_two
  let ε : ℝ := δ / (2 * (q : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hε_pos : 0 < ε := by positivity
  let C_N : ℝ := M_ρ ^ 2 / ε + M_ρ + 2 * ∑ i : Fin r, ‖L i‖ ^ 2
  have hgrad_ne : ‖∇ ρ p₀.1‖ ≠ 0 := norm_ne_zero_iff.mpr hρ_p₀.2.2.2.1
  let A : ℝ := 2 * (δ + C_N) / ‖∇ ρ p₀.1‖ ^ 2
  let f₀ : V → ℝ := fun z ↦ ρ z + A * (ρ z) ^ 2 + 4 * ∑ i : Fin r, (g z i) ^ 2
  let U₀ : Set V := U_ρ ∩ W_g
  have hU₀_open : IsOpen U₀ := hU_ρ_open.inter hW_g_open
  have hp₀U₀ : p₀.1 ∈ U₀ := ⟨hp₀U_ρ, hp₀W_g⟩
  have hf₀_cinf : ContDiffOn ℝ ∞ f₀ U₀ := by
    have hρ_on : ContDiffOn ℝ ∞ ρ U₀ := hρ_smooth.mono inter_subset_left
    have hgi_on : ∀ i : Fin r, ContDiffOn ℝ ∞ (fun z ↦ g z i) U₀ := fun i ↦
      (hg_comp_cd i).mono inter_subset_right
    exact (hρ_on.add (contDiffOn_const.mul (hρ_on.pow 2))).add
      (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ (hgi_on i).pow 2))
  have hf₀_c2 : ContDiffOn ℝ 2 f₀ U₀ := hf₀_cinf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hf₀_zero_S : ∀ z ∈ S_V ∩ U₀, f₀ z = 0 := fun z ⟨hzS, hzU⟩ ↦ by
    have hz_fr : z ∈ frontier Ω ∩ U_ρ := by
      rcases hzS with ⟨p, -, rfl⟩
      exact ⟨p.2, hzU.1⟩
    have hρz : ρ z = 0 := ((Set.ext_iff.mp hfrU_ρ z).mp hz_fr).2
    have hgz : g z = 0 := ((Set.ext_iff.mp hSW_g z).mp ⟨hzS, hzU.2⟩).2
    simp [f₀, hρz, congrFun hgz]
  have hρ_at : ContDiffAt ℝ 2 ρ p₀.1 :=
    (hρ_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt (hU_ρ_open.mem_nhds hp₀U_ρ)
  have hgi_at : ∀ i : Fin r, ContDiffAt ℝ 2 (fun z ↦ g z i) p₀.1 := fun i ↦
    ((hg_comp_cd i).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
      (hW_g_open.mem_nhds hp₀W_g)
  have hlevi_f₀ : ∀ v : V,
      (TauCeti.leviForm f₀ p₀.1 v v).re =
        (TauCeti.leviForm ρ p₀.1 v v).re +
          (A / 2) * ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p₀.1) v‖ ^ 2 +
          2 * ∑ i : Fin r, ‖L i v‖ ^ 2 := by
    intro v
    have hsum_sq_at : ∀ i ∈ Finset.univ, ContDiffAt ℝ 2 (fun z ↦ (g z i) ^ 2) p₀.1 :=
      fun i _ ↦ (hgi_at i).pow 2
    have hsum_at : ContDiffAt ℝ 2 (fun z ↦ ∑ i : Fin r, (g z i) ^ 2) p₀.1 :=
      ContDiffAt.sum hsum_sq_at
    have hA_sq_at : ContDiffAt ℝ 2 (A • fun z ↦ (ρ z) ^ 2) p₀.1 :=
      ((hρ_at.pow 2).const_smul A)
    have hf1_at : ContDiffAt ℝ 2 (ρ + A • fun z ↦ (ρ z) ^ 2) p₀.1 :=
      hρ_at.add hA_sq_at
    have hf2_at : ContDiffAt ℝ 2 ((4 : ℝ) • fun z ↦ ∑ i : Fin r, (g z i) ^ 2) p₀.1 :=
      (hsum_at.const_smul (4 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hf₀_eq : f₀ = (ρ + A • (fun z ↦ (ρ z) ^ 2)) +
        (4 : ℝ) • (fun z ↦ ∑ i : Fin r, (g z i) ^ 2) := by
      ext z; simp [f₀, smul_eq_mul]
    rw [hf₀_eq, TauCeti.leviForm_add hf1_at hf2_at,
      LinearMap.add_apply, LinearMap.add_apply, Complex.add_re,
      TauCeti.leviForm_add hρ_at hA_sq_at,
      LinearMap.add_apply, LinearMap.add_apply, Complex.add_re,
      TauCeti.leviForm_smul A (fun z ↦ (ρ z) ^ 2) p₀.1,
      TauCeti.leviForm_smul (4 : ℝ) (fun z ↦ ∑ i : Fin r, (g z i) ^ 2) p₀.1,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    have hsum_levi : (TauCeti.leviForm (fun z ↦ ∑ i : Fin r, (g z i) ^ 2) p₀.1 v v).re =
        (1 / 2 : ℝ) * ∑ i : Fin r, ‖L i v‖ ^ 2 := by
      have hfn : (fun z ↦ ∑ i : Fin r, (g z i) ^ 2) =
          ∑ i : Fin r, fun z ↦ (g z i) ^ 2 := by
        ext z; simp
      rw [hfn, TauCeti.leviForm_sum Finset.univ hsum_sq_at]
      simp only [LinearMap.sum_apply, Complex.re_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact re_leviForm_sq_of_eq_zero (hgi_at i) (hg_p₀_zero i) v
    rw [re_leviForm_sq_of_eq_zero hρ_at hρ_p₀_zero v, hsum_levi]
    ring
  have hlevi_pt_lower : ∀ v : V,
      δ * (‖K₀ᗮ.starProjection (H.starProjection v)‖ ^ 2 +
          ‖Hᗮ.starProjection v‖ ^ 2) - ε * ‖v‖ ^ 2 ≤
        (TauCeti.leviForm f₀ p₀.1 v v).re := by
    intro v
    let v_T : V := H.starProjection v
    let v_N : V := Hᗮ.starProjection v
    let v_K₀ : V := K₀.starProjection v_T
    let v₁₂ : V := K₀ᗮ.starProjection v_T
    have hv_eq : v = v_T + v_N := (H.starProjection_add_starProjection_orthogonal v).symm
    have hvT_eq : v_T = v_K₀ + v₁₂ := (K₀.starProjection_add_starProjection_orthogonal v_T).symm
    have hvT_H : v_T ∈ H := H.starProjection_apply_mem v
    have hvN_Hperp : v_N ∈ Hᗮ := Hᗮ.starProjection_apply_mem v
    have hvK₀_K₀ : v_K₀ ∈ K₀ := K₀.starProjection_apply_mem v_T
    have hv₁₂_H : v₁₂ ∈ H := by
      have hvK₀_H : v_K₀ ∈ H := (leviNullDist_le_complexTangentHypertangent Ω p₀) hvK₀_K₀.1
      rw [show v₁₂ = v_T - v_K₀ from eq_sub_of_add_eq' hvT_eq.symm]
      exact H.sub_mem hvT_H hvK₀_H
    have hv₁₂_mem : v₁₂ ∈ H ⊓ K₀ᗮ := ⟨hv₁₂_H, K₀ᗮ.starProjection_apply_mem v_T⟩
    have hsymm := (TauCeti.isSymm_leviForm hρ_at).eq
    have hlevi_T : (TauCeti.leviForm ρ p₀.1 v_T v_T).re =
        (TauCeti.leviForm ρ p₀.1 v₁₂ v₁₂).re := by
      have h00 : TauCeti.leviForm ρ p₀.1 v_K₀ v_K₀ = 0 :=
        (mem_leviNullDist_iff_forall_leviForm_eq_zero hΩ hρ_p₀).mp hvK₀_K₀.1 |>.2
          v_K₀ ((leviNullDist_le_complexTangentHypertangent Ω p₀) hvK₀_K₀.1)
      have h01 : TauCeti.leviForm ρ p₀.1 v_K₀ v₁₂ = 0 :=
        (mem_leviNullDist_iff_forall_leviForm_eq_zero hΩ hρ_p₀).mp hvK₀_K₀.1 |>.2 v₁₂ hv₁₂_H
      have h10 : TauCeti.leviForm ρ p₀.1 v₁₂ v_K₀ = 0 := by
        rw [← hsymm v_K₀ v₁₂, h01, map_zero]
      have hexp : TauCeti.leviForm ρ p₀.1 v_T v_T =
          TauCeti.leviForm ρ p₀.1 v_K₀ v_K₀ + TauCeti.leviForm ρ p₀.1 v_K₀ v₁₂ +
          TauCeti.leviForm ρ p₀.1 v₁₂ v_K₀ + TauCeti.leviForm ρ p₀.1 v₁₂ v₁₂ := by
        conv_lhs => rw [hvT_eq]
        simp only [map_add, LinearMap.add_apply]
        ring
      rw [hexp, h00, h01, h10, zero_add, zero_add, zero_add]
    have hlevi_TN : (TauCeti.leviForm ρ p₀.1 v v).re =
        (TauCeti.leviForm ρ p₀.1 v₁₂ v₁₂).re +
          2 * (TauCeti.leviForm ρ p₀.1 v_T v_N).re +
          (TauCeti.leviForm ρ p₀.1 v_N v_N).re := by
      have hNT : (TauCeti.leviForm ρ p₀.1 v_N v_T).re =
          (TauCeti.leviForm ρ p₀.1 v_T v_N).re := by
        rw [← hsymm v_T v_N, Complex.conj_re]
      have hexp : TauCeti.leviForm ρ p₀.1 v v =
          TauCeti.leviForm ρ p₀.1 v_T v_T + TauCeti.leviForm ρ p₀.1 v_T v_N +
          TauCeti.leviForm ρ p₀.1 v_N v_T + TauCeti.leviForm ρ p₀.1 v_N v_N := by
        conv_lhs => rw [hv_eq]
        simp only [map_add, LinearMap.add_apply]
        ring
      rw [hexp]
      simp only [Complex.add_re]
      rw [hlevi_T, hNT]
      ring
    have hcross_TN : -(ε * ‖v‖ ^ 2 + (M_ρ ^ 2 / ε) * ‖v_N‖ ^ 2) ≤
        2 * (TauCeti.leviForm ρ p₀.1 v_T v_N).re := by
      have hbd := abs_re_leviForm_le_half_opNorm_mul ρ p₀.1 v_T v_N
      have h1 : -2 * (M_ρ * ‖v_T‖ * ‖v_N‖) ≤ 2 * (TauCeti.leviForm ρ p₀.1 v_T v_N).re := by
        have := (abs_le.mp hbd).1
        dsimp only [M_ρ]
        linarith
      have hyoung : 2 * (M_ρ * ‖v_T‖ * ‖v_N‖) ≤ ε * ‖v_T‖ ^ 2 + (M_ρ ^ 2 / ε) * ‖v_N‖ ^ 2 := by
        have hsq : 0 ≤ (ε * ‖v_T‖ - M_ρ * ‖v_N‖) ^ 2 := sq_nonneg _
        have hmul : 2 * ε * (M_ρ * ‖v_T‖ * ‖v_N‖) ≤ ε ^ 2 * ‖v_T‖ ^ 2 + M_ρ ^ 2 * ‖v_N‖ ^ 2 := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hmul hε_pos.le
        calc 2 * (M_ρ * ‖v_T‖ * ‖v_N‖)
            = (2 * ε * (M_ρ * ‖v_T‖ * ‖v_N‖)) / ε := by field_simp [hε_pos.ne']
          _ ≤ (ε ^ 2 * ‖v_T‖ ^ 2 + M_ρ ^ 2 * ‖v_N‖ ^ 2) / ε := hdiv
          _ = ε * ‖v_T‖ ^ 2 + (M_ρ ^ 2 / ε) * ‖v_N‖ ^ 2 := by field_simp [hε_pos.ne']
      have hvT_le : ‖v_T‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have hnorm := Submodule.norm_sq_eq_add_norm_sq_starProjection v H
        have hnn : 0 ≤ ‖v_N‖ ^ 2 := sq_nonneg _
        change ‖v‖ ^ 2 = ‖v_T‖ ^ 2 + ‖v_N‖ ^ 2 at hnorm
        linarith
      nlinarith
    have hNN : -(M_ρ * ‖v_N‖ ^ 2) ≤ (TauCeti.leviForm ρ p₀.1 v_N v_N).re := by
      have := (abs_le.mp (abs_re_leviForm_le_half_opNorm_mul ρ p₀.1 v_N v_N)).1
      dsimp only [M_ρ]
      linarith [show ‖v_N‖ * ‖v_N‖ = ‖v_N‖ ^ 2 from (sq ‖v_N‖).symm]
    have hext_v : ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p₀.1) v‖ ^ 2 =
        ‖∇ ρ p₀.1‖ ^ 2 * ‖v_N‖ ^ 2 := by
      have hvT_ext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p₀.1) v_T = 0 :=
        (mem_complexTangentHypertangent_iff_extendRCLike
          (by simp : (1 : WithTop ℕ∞) ≤ ∞) hΩ.isOpen hρ_p₀).mp hvT_H
      conv_lhs => rw [hv_eq, map_add, hvT_ext, zero_add]
      rw [norm_extendRCLike_fderiv_eq_mul_norm_of_mem_orthogonal hΩ.isOpen hρ_p₀ hvN_Hperp,
        mul_pow]
    have hL_sum : ∑ i : Fin r, ‖L i v₁₂‖ ^ 2 - (2 * ∑ i : Fin r, ‖L i‖ ^ 2) * ‖v_N‖ ^ 2 ≤
        2 * ∑ i : Fin r, ‖L i v‖ ^ 2 := by
      have hLi_K₀ : ∀ i : Fin r, L i v_K₀ = 0 := fun i ↦ by
        have hvK₀_T : v_K₀ ∈ complexSubmanifoldTangentSubspace V S p₀ := hvK₀_K₀.2
        rw [hT_eq, Submodule.mem_iInf] at hvK₀_T
        exact hvK₀_T i
      have hpt : ∀ i : Fin r, ‖L i v₁₂‖ ^ 2 - 2 * (‖L i‖ ^ 2 * ‖v_N‖ ^ 2) ≤
          2 * ‖L i v‖ ^ 2 := fun i ↦ by
        have hLiv : L i v = L i v₁₂ + L i v_N := by
          conv_lhs => rw [hv_eq, hvT_eq, map_add, map_add, hLi_K₀ i, zero_add]
        have htri : ‖L i v₁₂‖ ≤ ‖L i v‖ + ‖L i v_N‖ := by
          have : L i v₁₂ = L i v - L i v_N := eq_sub_of_add_eq hLiv.symm
          simpa [this] using norm_sub_le (L i v) (L i v_N)
        have hsq1 : ‖L i v₁₂‖ ^ 2 ≤ 2 * ‖L i v‖ ^ 2 + 2 * ‖L i v_N‖ ^ 2 := by
          have h1 : ‖L i v₁₂‖ ^ 2 ≤ (‖L i v‖ + ‖L i v_N‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          have h2 : 0 ≤ (‖L i v‖ - ‖L i v_N‖) ^ 2 := sq_nonneg _
          linarith
        have hsq2 : ‖L i v_N‖ ^ 2 ≤ (‖L i‖ * ‖v_N‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((L i).le_opNorm v_N) 2
        linarith [show (‖L i‖ * ‖v_N‖) ^ 2 = ‖L i‖ ^ 2 * ‖v_N‖ ^ 2 from mul_pow _ _ _]
      calc ∑ i : Fin r, ‖L i v₁₂‖ ^ 2 - (2 * ∑ i : Fin r, ‖L i‖ ^ 2) * ‖v_N‖ ^ 2
          = ∑ i : Fin r, (‖L i v₁₂‖ ^ 2 - 2 * (‖L i‖ ^ 2 * ‖v_N‖ ^ 2)) := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
        _ ≤ ∑ i : Fin r, 2 * ‖L i v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hpt i
        _ = 2 * ∑ i : Fin r, ‖L i v‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    have hA_eq : (A / 2) * (‖∇ ρ p₀.1‖ ^ 2 * ‖v_N‖ ^ 2) = (δ + C_N) * ‖v_N‖ ^ 2 := by
      dsimp only [A]; field_simp [pow_ne_zero 2 hgrad_ne]
    have hδ_v₁₂ := hδ_bound v₁₂ hv₁₂_mem
    rw [hlevi_f₀ v, hlevi_TN, hext_v, hA_eq]
    dsimp only [C_N] at *
    linarith
  have hsum_p₀ : ∀ v : Fin q → V, Orthonormal ℂ v →
      δ / 2 ≤ ∑ k : Fin q, (TauCeti.leviForm f₀ p₀.1 (v k) (v k)).re := by
    intro v hv
    have h1 : ∑ k : Fin q, (δ * (‖K₀ᗮ.starProjection (H.starProjection (v k))‖ ^ 2 +
          ‖Hᗮ.starProjection (v k)‖ ^ 2) - ε * ‖v k‖ ^ 2) ≤
        ∑ k : Fin q, (TauCeti.leviForm f₀ p₀.1 (v k) (v k)).re :=
      Finset.sum_le_sum fun k _ ↦ hlevi_pt_lower (v k)
    have hK₀H : K₀ ≤ H := inf_le_left.trans (leviNullDist_le_complexTangentHypertangent Ω p₀)
    have hge1 := sum_norm_sq_proj_perp_ge_one H K₀ hK₀H hdim₀ v hv
    have hsum_norm : ∑ k : Fin q, ‖v k‖ ^ 2 = (q : ℝ) := by
      simp_rw [hv.1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    have hLHS : ∑ k : Fin q, (δ * (‖K₀ᗮ.starProjection (H.starProjection (v k))‖ ^ 2 +
          ‖Hᗮ.starProjection (v k)‖ ^ 2) - ε * ‖v k‖ ^ 2) =
        δ * (∑ k : Fin q, (‖K₀ᗮ.starProjection (H.starProjection (v k))‖ ^ 2 +
          ‖Hᗮ.starProjection (v k)‖ ^ 2)) - ε * ∑ k : Fin q, ‖v k‖ ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hε_eq : ε * ∑ k : Fin q, ‖v k‖ ^ 2 = δ / 2 := by
      rw [hsum_norm]; dsimp only [ε]; field_simp [hq_ne]
    nlinarith
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU₀_open p₀.1 hp₀U₀
  have hf₂_cont : ContinuousOn (fderiv ℝ (fderiv ℝ f₀)) U₀ :=
    (hf₀_c2.fderiv_of_isOpen hU₀_open (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      hU₀_open (by norm_num)
  have hf₂_at : ContinuousAt (fderiv ℝ (fderiv ℝ f₀)) p₀.1 :=
    hf₂_cont.continuousAt (hU₀_open.mem_nhds hp₀U₀)
  obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ :=
    Metric.continuousAt_iff.mp hf₂_at (δ / (2 * (q : ℝ))) (by positivity)
  let r₀ : ℝ := min r₁ r₂
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
  have hr₀_sub_U₀ : Metric.ball p₀.1 r₀ ⊆ U₀ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  refine ⟨r₀, hr₀_pos, fun K' hK' ↦ Complex.hasPropertyPq_iff.mpr fun M hM ↦ ?_⟩
  let c₀ : ℝ := δ / 4
  have hc₀_pos : 0 < c₀ := by positivity
  let φ_M : V → ℝ := fun z ↦ 1 / 2 + (M / c₀) * f₀ z
  let U_M : Set V := Metric.ball p₀.1 r₀ ∩ {z : V | |(M / c₀) * f₀ z| < 1 / 2}
  have hU_M_open : IsOpen U_M := by
    have hf₀_cont : ContinuousOn (fun z : V ↦ |(M / c₀) * f₀ z|) (Metric.ball p₀.1 r₀) :=
      ((hf₀_c2.continuousOn.mono hr₀_sub_U₀).const_mul (M / c₀)).abs
    exact hf₀_cont.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hK'_sub : K' ⊆ U_M := fun z hz ↦ by
    have hz_ball : z ∈ Metric.ball p₀.1 r₀ := (hK' hz).2
    have hz_S : z ∈ S_V ∩ U₀ := ⟨(hK' hz).1, hr₀_sub_U₀ hz_ball⟩
    refine ⟨hz_ball, ?_⟩
    rw [mem_ofPred_eq, hf₀_zero_S z hz_S, mul_zero, abs_zero]
    norm_num
  have hU_M_sub_U₀ : U_M ⊆ U₀ := inter_subset_left.trans hr₀_sub_U₀
  have hφ_M_c2 : ContDiffOn ℝ 2 φ_M U_M :=
    contDiffOn_const.add (contDiffOn_const.mul (hf₀_c2.mono hU_M_sub_U₀))
  have hφ_M_01 : ∀ z ∈ U_M, 0 ≤ φ_M z ∧ φ_M z ≤ 1 := fun z hz ↦ by
    have habs : |(M / c₀) * f₀ z| < 1 / 2 := hz.2
    have hlt := abs_lt.mp habs
    dsimp only [φ_M]
    constructor <;> linarith
  refine ⟨U_M, φ_M, hU_M_open, hK'_sub, hφ_M_c2, hφ_M_01, fun z hz v hv ↦ ?_⟩
  have hsum_z : c₀ ≤ ∑ k : Fin q, (TauCeti.leviForm f₀ z (v k) (v k)).re := by
    have hz_r₂ : dist z p₀.1 < r₂ := lt_of_lt_of_le (Metric.mem_ball.mp hz.1) (min_le_right _ _)
    have hdiff_op : ‖fderiv ℝ (fderiv ℝ f₀) z - fderiv ℝ (fderiv ℝ f₀) p₀.1‖ <
        δ / (2 * (q : ℝ)) := by
      simpa only [dist_eq_norm] using hr₂_bound hz_r₂
    have hpt_sub : ∀ k : Fin q,
        (TauCeti.leviForm f₀ p₀.1 (v k) (v k)).re - δ / (4 * (q : ℝ)) ≤
          (TauCeti.leviForm f₀ z (v k) (v k)).re := fun k ↦ by
      have habs := TauCeti.abs_re_leviForm_apply_self_sub_le f₀ f₀ p₀.1 z (v k)
      rw [hv.1 k, one_pow, mul_one] at habs
      have hbd : ‖fderiv ℝ (fderiv ℝ f₀) z - fderiv ℝ (fderiv ℝ f₀) p₀.1‖ / 2 ≤
          δ / (4 * (q : ℝ)) := by
        have hlt : ‖fderiv ℝ (fderiv ℝ f₀) z - fderiv ℝ (fderiv ℝ f₀) p₀.1‖ / 2 <
            (δ / (2 * (q : ℝ))) / 2 := div_lt_div_of_pos_right hdiff_op zero_lt_two
        rw [div_div, show 2 * (q : ℝ) * 2 = 4 * (q : ℝ) by ring] at hlt
        exact hlt.le
      linarith [(abs_le.mp (habs.trans hbd)).1]
    have hsum_sub := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt_sub k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_sub
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hq_mul : (q : ℝ) * (δ / (4 * (q : ℝ))) = δ / 4 := by field_simp [hq_ne]
    have hp₀ := hsum_p₀ v hv
    dsimp only [c₀]
    linarith
  have hfd_φ : fderiv ℝ φ_M = fderiv ℝ ((M / c₀) • f₀) := by
    have hfn : φ_M = fun w ↦ (1 / 2 : ℝ) + ((M / c₀) • f₀) w := rfl
    rw [hfn]
    ext w u
    rw [fderiv_const_add]
  have hlevi_φ : TauCeti.leviForm φ_M z = ((M / c₀ : ℝ) : ℂ) • TauCeti.leviForm f₀ z := by
    rw [TauCeti.leviForm_def, hfd_φ, ← TauCeti.leviForm_def, TauCeti.leviForm_smul]
  rw [hlevi_φ]
  simp only [LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, ← Finset.mul_sum]
  calc M = (M / c₀) * c₀ := by field_simp [hc₀_pos.ne']
    _ ≤ (M / c₀) * ∑ k : Fin q, (TauCeti.leviForm f₀ z (v k) (v k)).re :=
        mul_le_mul_of_nonneg_left hsum_z (div_nonneg hM.le hc₀_pos.le)

/-- **Proposition 2.9** (`q_core.tex`; cf. Sibony 1987,
Proposition 1.12; Straube 2010, Proposition 4.15): if `1 ≤ q` (in particular for `1 ≤ q ≤ n`),
`Ω ⊆ EuclideanSpace ℂ (Fin n)` is pseudoconvex with $C^\infty$-smooth boundary, and
`S ⊆ frontier Ω` is a $C^\infty$ embedded real submanifold such that
`dim_ℂ (𝒩_p ∩ H_p S) < q` for every `p ∈ S`, then every compact subset `K ⊆ S` satisfies
Catlin--Sibony Property ($P_q$). -/
theorem hasPropertyPq_of_isCompact_subset_submanifold_finrank_inter_lt
    {n q d : ℕ} (hq1 : 1 ≤ q)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : Complex.IsPseudoconvex Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    {S : Set ↥(frontier Ω)}
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ d (Subtype.val '' S))
    (hdim : ∀ p ∈ S,
      Module.finrank ℂ ↥(leviNullDist Ω p ⊓ complexSubmanifoldTangentSubspace _ S p) < q)
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) (hKS : K ⊆ Subtype.val '' S) :
    Complex.HasPropertyPq q K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact Complex.hasPropertyPq_empty q
  · have hloc : ∀ z : ↥K, ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ K' : Set (EuclideanSpace ℂ (Fin n)),
          K' ⊆ (Subtype.val '' S) ∩ Metric.ball z.1 r₀ → Complex.HasPropertyPq q K' := by
      intro z
      obtain ⟨p, hpS, hpz⟩ := hKS z.2
      obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
        exists_ball_hasPropertyPq_inter_of_submanifold_at hq1 hΩ hsm hS hpS (hdim p hpS)
      exact ⟨r₀, hr₀_pos, fun K' hK' ↦ hr₀ K' (hpz ▸ hK')⟩
    choose r hr_pos hr_Pq using hloc
    have hcov : K ⊆ ⋃ z : ↥K, Metric.ball z.1 (r z / 2) := fun z hz ↦
      mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨z, hz⟩))⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : ↥K ↦ Metric.ball z.1 (r z / 2))
      (fun _ ↦ isOpen_ball) hcov
    let e := t.equivFin
    let Xseq : ℕ → Set (EuclideanSpace ℂ (Fin n)) := fun k ↦
      if hk : k < t.card then
        K ∩ Metric.closedBall (e.symm ⟨k, hk⟩).1.1 (r (e.symm ⟨k, hk⟩).1 / 2)
      else ∅
    have hXseq_comp : ∀ k : ℕ, IsCompact (Xseq k) := fun k ↦ by
      dsimp only [Xseq]; split_ifs
      · exact hK.inter_right isClosed_closedBall
      · exact isCompact_empty
    have hXseq_Pq : ∀ k : ℕ, Complex.HasPropertyPq q (Xseq k) := fun k ↦ by
      by_cases hk : k < t.card
      · let z₀ := (e.symm ⟨k, hk⟩).1
        refine hr_Pq z₀ (Xseq k) fun w hw ↦ ?_
        have hw' : w ∈ K ∩ Metric.closedBall z₀.1 (r z₀ / 2) := by
          simpa only [Xseq, dite_eq_left hk] using hw
        exact ⟨hKS hw'.1, Metric.closedBall_subset_ball (half_lt_self (hr_pos z₀)) hw'.2⟩
      · have hemp : Xseq k = ∅ := by simp [Xseq, hk]
        rw [hemp]
        exact Complex.hasPropertyPq_empty q
    have hK_eq : K = ⋃ k : ℕ, Xseq k := by
      refine Subset.antisymm (fun w hw ↦ ?_) (iUnion_subset fun k ↦ ?_)
      · obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.mp (ht hw)
        let i := e ⟨z, hzt⟩
        refine mem_iUnion.mpr ⟨i.1, ?_⟩
        dsimp only [Xseq]
        rw [dite_eq_left i.2, e.symm_apply_apply]
        exact ⟨hw, Metric.ball_subset_closedBall hwz⟩
      · dsimp only [Xseq]; split_ifs
        · exact inter_subset_left
        · exact empty_subset _
    exact hasPropertyPq_of_countable_iUnion hq1 hK hXseq_comp hXseq_Pq hK_eq

/-- Ambient-subset version of Proposition 2.9 for a $C^\infty$ embedded submanifold
`S ⊆ frontier Ω`. -/
theorem hasPropertyPq_of_isCompact_subset_embeddedSubmanifold_frontier
    {n q d : ℕ} (hq1 : 1 ≤ q)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : Complex.IsPseudoconvex Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    {S : Set (EuclideanSpace ℂ (Fin n))} (hS_fr : S ⊆ frontier Ω)
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ d S)
    (hdim : ∀ p ∈ (Subtype.val ⁻¹' S : Set ↥(frontier Ω)),
      Module.finrank ℂ ↥(leviNullDist Ω p ⊓
        complexSubmanifoldTangentSubspace _ (Subtype.val ⁻¹' S) p) < q)
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) (hKS : K ⊆ S) :
    Complex.HasPropertyPq q K := by
  have himg : (Subtype.val '' (Subtype.val ⁻¹' S : Set ↥(frontier Ω)) :
      Set (EuclideanSpace ℂ (Fin n))) = S := by
    ext z
    simp only [mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hS_fr hz, hz⟩⟩
  rw [← himg] at hS hKS
  exact hasPropertyPq_of_isCompact_subset_submanifold_finrank_inter_lt hq1 hΩ hsm hS hdim hK hKS

end HolomorphicDimensionPq

end Papers.arxiv_2505_17693
