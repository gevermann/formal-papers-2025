module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Chavan, "Rigidity of Kobayashi
   isometries of a class of 2-dimensional Lempert manifolds", arXiv:2509.05480,
   https://arxiv.org/abs/2509.05480, DOI: https://doi.org/10.1007/s00013-026-02259-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Linear Isometry Rigidity for Balanced Domains and Three Complex Lines

This module formalizes the real-linear circle-preserving and three-line Minkowski gauge
rigidity theory from Anand Chavan, *Rigidity of Kobayashi isometries of a class of 2-dimensional
Lempert manifolds* (`arXiv:2509.05480`), proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_05480.apply_eq_mul_or_conj_of_mapsTo_sphere`,
  `Papers.arxiv_2509_05480.apply_eq_mul_or_conj_of_image_sphere_eq`: an `ℝ`-linear map
  `A : ℂ →ₗ[ℝ] ℂ` sending a circle of radius `r₁ > 0` into (or onto) a circle of radius `r₂ > 0`
  has the form `z ↦ (r₂ / r₁) * ω * z` or `z ↦ (r₂ / r₁) * ω * conj z` with `‖ω‖ = 1`.
- `Papers.arxiv_2509_05480.isConnected_of_balanced`,
  `Papers.arxiv_2509_05480.absorbent_real_of_isOpen_of_balanced`,
  `Papers.arxiv_2509_05480.gauge_eq_zero_iff_of_balanced`: connectedness, absorbency, and
  definiteness of the Minkowski gauge `gauge D` of an open bounded balanced nonempty subset `D` of
  a complex normed space.
- `Papers.arxiv_2509_05480.exists_le_of_subset_iUnion_submodule_real`,
  `Papers.arxiv_2509_05480.inf_eq_bot_of_finrank_one_of_ne`,
  `Papers.arxiv_2509_05480.exists_ne_zero_span_eq_of_finrank_one`: finite subspace
  union-avoidance over `ℝ` and elementary facts about distinct complex lines.
- `Papers.arxiv_2509_05480.bijective_of_gauge_eq`,
  `Papers.arxiv_2509_05480.exists_perm_image_complex_lines_eq`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_of_isConnected_of_gauge_eq_of_image_three_lines_eq`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_prod_of_gauge_eq_of_image_three_lines_eq`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_finTwo_of_gauge_eq_of_image_three_lines_eq`: an
  `ℝ`-linear Minkowski gauge isometry between two-dimensional balanced bounded open domains
  mapping a union of three distinct complex lines onto a union of three distinct complex lines is
  `ℂ`-linear or conjugate-linear.

## Source correspondence

- `\label{4}`: `Papers.arxiv_2509_05480.apply_eq_mul_or_conj_of_image_sphere_eq`
  (strengthened in `Papers.arxiv_2509_05480.apply_eq_mul_or_conj_of_mapsTo_sphere`).
- `\label{5}`: `Papers.arxiv_2509_05480.map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_of_isConnected_of_gauge_eq_of_image_three_lines_eq`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_prod_of_gauge_eq_of_image_three_lines_eq`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_finTwo_of_gauge_eq_of_image_three_lines_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05480

open scoped Pointwise
open Complex

/-! ### Circle-preserving real-linear endomorphisms of `ℂ` -/

private lemma realLinear_eq_add_conj (A : ℂ →ₗ[ℝ] ℂ) :
    ∃ a b : ℂ, ∀ z : ℂ, A z = a * z + b * starRingEnd ℂ z := by
  refine ⟨2⁻¹ * (A 1 - I * A I), 2⁻¹ * (A 1 + I * A I), fun z ↦ ?_⟩
  conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • I by apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul]; apply Complex.ext <;> simp <;> ring

private lemma norm_three_fifths_add_four_fifths_I :
    ‖((3 / 5 : ℂ) + (4 / 5 : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hre : ((3 / 5 : ℂ) + (4 / 5 : ℂ) * I).re = 3 / 5 := by simp
  have him : ((3 / 5 : ℂ) + (4 / 5 : ℂ) * I).im = 4 / 5 := by simp
  rw [hre, him]; norm_num

/-- If an `ℝ`-linear map `A : ℂ →ₗ[ℝ] ℂ` maps the circle of radius `r₁ > 0` into the circle of
radius `r₂ > 0`, then `A` is either `z ↦ (r₂ / r₁) * ω * z` or `z ↦ (r₂ / r₁) * ω * conj z` for
some unimodular constant `ω : ℂ` (`‖ω‖ = 1`). -/
theorem apply_eq_mul_or_conj_of_mapsTo_sphere {A : ℂ →ₗ[ℝ] ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hA : Set.MapsTo A (Metric.sphere (0 : ℂ) r₁) (Metric.sphere (0 : ℂ) r₂)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      ((∀ z : ℂ, A z = (r₂ / r₁ : ℂ) * ω * z) ∨
        (∀ z : ℂ, A z = (r₂ / r₁ : ℂ) * ω * starRingEnd ℂ z)) := by
  obtain ⟨a, b, hab⟩ := realLinear_eq_add_conj A
  have hmem : ∀ u : ℂ, ‖u‖ = 1 →
      Complex.normSq (a * u + b * starRingEnd ℂ u) = (r₂ / r₁) ^ 2 := by
    intro u hu
    have hr₁u : (r₁ : ℂ) * u ∈ Metric.sphere (0 : ℂ) r₁ := by
      simp [Complex.norm_real, Real.norm_of_nonneg hr₁.le, hu]
    have hAu : ‖A ((r₁ : ℂ) * u)‖ = r₂ := by simpa using hA hr₁u
    have hcalc : A ((r₁ : ℂ) * u) = (r₁ : ℂ) * (a * u + b * starRingEnd ℂ u) := by
      rw [hab, map_mul, conj_ofReal]; ring
    rw [hcalc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le] at hAu
    have hnorm : ‖a * u + b * starRingEnd ℂ u‖ = r₂ / r₁ :=
      (eq_div_iff hr₁.ne').mpr (by linarith)
    rw [Complex.normSq_eq_norm_sq, hnorm]
  have h1 := hmem 1 norm_one
  have hI := hmem I norm_I
  let u₀ : ℂ := (3 / 5 : ℝ) + (4 / 5 : ℝ) * I
  have hu := hmem u₀ (by simpa [u₀] using norm_three_fifths_add_four_fifths_I)
  have hre : a.re * b.re + a.im * b.im = 0 := by
    have hsub : Complex.normSq (a * 1 + b * starRingEnd ℂ 1) -
        Complex.normSq (a * I + b * starRingEnd ℂ I) = 0 := by rw [h1, hI, sub_self]
    simp only [mul_one, map_one, conj_I, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
      I_re, I_im, neg_re, neg_im] at hsub; linarith
  have him : a.im * b.re - a.re * b.im = 0 := by
    have hsub : Complex.normSq (a * u₀ + b * starRingEnd ℂ u₀) -
        Complex.normSq (a * 1 + b * starRingEnd ℂ 1) = 0 := by rw [hu, h1, sub_self]
    have hu₀_re : u₀.re = 3 / 5 := by simp [u₀]
    have hu₀_im : u₀.im = 4 / 5 := by simp [u₀]
    simp only [mul_one, map_one, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
      conj_re, conj_im, hu₀_re, hu₀_im] at hsub; linarith
  have hab_zero : a * starRingEnd ℂ b = 0 := by
    apply Complex.ext <;> simp only [mul_re, mul_im, conj_re, conj_im, zero_re, zero_im] <;>
      linarith
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hr₂_ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  rcases mul_eq_zero.mp hab_zero with rfl | hb0
  · simp only [zero_add, map_one, mul_one, Complex.normSq_eq_norm_sq] at h1
    have hbnorm : ‖b‖ = r₂ / r₁ := by nlinarith [norm_nonneg b, div_pos hr₂ hr₁]
    refine ⟨b * ((r₁ : ℂ) / (r₂ : ℂ)), ?_, Or.inr fun z ↦ ?_⟩
    · rw [norm_mul, norm_div, hbnorm, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le]; field_simp [hr₁.ne', hr₂.ne']
    · rw [hab, zero_mul, zero_add]; field_simp [hr₁_ne, hr₂_ne]
  · have hb : b = 0 := (RingHom.injective (starRingEnd ℂ)) (by simpa using hb0)
    subst hb
    simp only [zero_mul, add_zero, mul_one, Complex.normSq_eq_norm_sq] at h1
    have hanorm : ‖a‖ = r₂ / r₁ := by nlinarith [norm_nonneg a, div_pos hr₂ hr₁]
    refine ⟨a * ((r₁ : ℂ) / (r₂ : ℂ)), ?_, Or.inl fun z ↦ ?_⟩
    · rw [norm_mul, norm_div, hanorm, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le]; field_simp [hr₁.ne', hr₂.ne']
    · rw [hab, zero_mul, add_zero]; field_simp [hr₁_ne, hr₂_ne]

/-- If an `ℝ`-linear map `A : ℂ →ₗ[ℝ] ℂ` maps the circle of radius `r₁ > 0` onto the circle of
radius `r₂ > 0`, then `A(z) = (r₂ / r₁) * ω * z` for all `z : ℂ` or
`A(z) = (r₂ / r₁) * ω * conj z` for all `z : ℂ`, where `ω : ℂ` has `‖ω‖ = 1`. -/
theorem apply_eq_mul_or_conj_of_image_sphere_eq {A : ℂ →ₗ[ℝ] ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hA : A '' Metric.sphere (0 : ℂ) r₁ = Metric.sphere (0 : ℂ) r₂) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      ((∀ z : ℂ, A z = (r₂ / r₁ : ℂ) * ω * z) ∨
        (∀ z : ℂ, A z = (r₂ / r₁ : ℂ) * ω * starRingEnd ℂ z)) :=
  apply_eq_mul_or_conj_of_mapsTo_sphere hr₁ hr₂ (by rw [Set.mapsTo_iff_image_subset, hA])

/-! ### Balanced domains, Minkowski gauges, and three-line rigidity -/

private lemma balanced_real_of_balanced_complex {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] {D : Set E} (hbal : Balanced ℂ D) :
    Balanced ℝ D := by
  intro r hr
  have hsmul : (r : ℝ) • D = (r : ℂ) • D := by
    ext x; simp only [Set.mem_smul_set]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ by
      rw [← algebraMap_smul ℂ r y, Complex.coe_algebraMap]
  rw [hsmul]; exact hbal (r : ℂ) (by simpa [Complex.norm_real] using hr)

section BalancedDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every nonempty `ℂ`-balanced subset of a complex normed space is star-shaped at the origin and
therefore connected. -/
theorem isConnected_of_balanced {D : Set E} (hbal : Balanced ℂ D) (hne : D.Nonempty) :
    IsConnected D :=
  ((balanced_real_of_balanced_complex hbal).starConvex.isPathConnected
    (hbal.zero_mem hne)).isConnected

/-- Every open nonempty `ℂ`-balanced subset of a complex normed space contains `0` and is
absorbent over `ℝ`. -/
theorem absorbent_real_of_isOpen_of_balanced {D : Set E}
    (hopen : IsOpen D) (hne : D.Nonempty) (hbal : Balanced ℂ D) :
    Absorbent ℝ D :=
  absorbent_nhds_zero (hopen.mem_nhds (hbal.zero_mem hne))

/-- For an open, nonempty, bounded, `ℂ`-balanced set `D` in a complex normed space, the Minkowski
functional `gauge D` vanishes at `X` if and only if `X = 0`. -/
theorem gauge_eq_zero_iff_of_balanced {D : Set E}
    (hopen : IsOpen D) (hne : D.Nonempty) (hbdd : Bornology.IsBounded D)
    (hbal : Balanced ℂ D) (X : E) :
    gauge D X = 0 ↔ X = 0 :=
  gauge_eq_zero (absorbent_real_of_isOpen_of_balanced hopen hne hbal)
    (NormedSpace.isVonNBounded_of_isBounded ℝ hbdd)

end BalancedDomain

/-- Finite subspace union-avoidance over `ℝ`: if a real subspace `V` is contained in a finite
union of real subspaces `W j`, then `V ≤ W j` for some `j`. -/
theorem exists_le_of_subset_iUnion_submodule_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {V : Submodule ℝ E} {W : Fin n → Submodule ℝ E}
    (hVW : (V : Set E) ⊆ ⋃ j : Fin n, (W j : Set E)) :
    ∃ j : Fin n, V ≤ W j := by
  induction n with
  | zero => exfalso; simpa using hVW V.zero_mem
  | succ n ih =>
    by_cases hlast : V ≤ W (Fin.last n)
    · exact ⟨Fin.last n, hlast⟩
    by_cases hinit : (V : Set E) ⊆ ⋃ j : Fin n, (W j.castSucc : Set E)
    · obtain ⟨j, hj⟩ := ih hinit; exact ⟨j.castSucc, hj⟩
    exfalso
    obtain ⟨x, hxV, hxW⟩ : ∃ x ∈ V, x ∉ W (Fin.last n) := Set.not_subset.mp hlast
    obtain ⟨y, hyV, hyW⟩ : ∃ y ∈ V, y ∉ ⋃ j : Fin n, (W j.castSucc : Set E) :=
      Set.not_subset.mp hinit
    have hmem : ∀ m : Fin (n + 2), ∃ k : Fin (n + 1), x + (m.val : ℝ) • y ∈ W k := fun m ↦
      Set.mem_iUnion.mp (hVW (V.add_mem hxV (V.smul_mem (m.val : ℝ) hyV)))
    choose f hf using hmem
    have hfinj : Function.Injective f := fun m₁ m₂ hm ↦ by
      by_contra hne
      have h1 : x + (m₁.val : ℝ) • y ∈ W (f m₁) := hf m₁
      have h2 : x + (m₂.val : ℝ) • y ∈ W (f m₁) := hm ▸ hf m₂
      have hsub : ((m₁.val : ℝ) - (m₂.val : ℝ)) • y ∈ W (f m₁) := by
        simpa [add_sub_add_left_eq_sub, sub_smul] using (W (f m₁)).sub_mem h1 h2
      have hval_ne : (m₁.val : ℝ) - (m₂.val : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hne))
      have hy_in : y ∈ W (f m₁) := by
        simpa [inv_smul_smul₀ hval_ne] using
          (W (f m₁)).smul_mem ((m₁.val : ℝ) - (m₂.val : ℝ))⁻¹ hsub
      have hx_in : x ∈ W (f m₁) := by
        simpa using (W (f m₁)).sub_mem h1 ((W (f m₁)).smul_mem (m₁.val : ℝ) hy_in)
      exact Fin.lastCases (motive := fun k ↦ x ∈ W k → y ∈ W k → False)
        (fun hx' _ ↦ hxW hx') (fun j _ hy' ↦ hyW (Set.mem_iUnion.mpr ⟨j, hy'⟩))
        (f m₁) hx_in hy_in
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at hcard; omega

/-- Any `ℝ`-linear map between finite-dimensional complex normed spaces of equal complex dimension
that pulls back a Minkowski gauge onto the gauge of an open, nonempty, bounded, balanced set `D₁`
is bijective. -/
theorem bijective_of_gauge_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂]
    (hdim : Module.finrank ℂ E₁ = Module.finrank ℂ E₂)
    {D₁ : Set E₁} {D₂ : Set E₂}
    (hD₁_open : IsOpen D₁) (hD₁_ne : D₁.Nonempty)
    (hD₁_bdd : Bornology.IsBounded D₁) (hD₁_bal : Balanced ℂ D₁)
    {T : E₁ →ₗ[ℝ] E₂} (hμ : ∀ X : E₁, gauge D₁ X = gauge D₂ (T X)) :
    Function.Bijective T := by
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro X hX
    have hg : gauge D₁ X = 0 := by rw [hμ X, LinearMap.mem_ker.mp hX, gauge_zero]
    exact (gauge_eq_zero_iff_of_balanced hD₁_open hD₁_ne hD₁_bdd hD₁_bal X).mp hg
  have : FiniteDimensional ℝ E₁ := Module.Finite.trans ℂ E₁
  have : FiniteDimensional ℝ E₂ := Module.Finite.trans ℂ E₂
  have hdim_real : Module.finrank ℝ E₁ = Module.finrank ℝ E₂ := by
    rw [TauCeti.finrank_real_eq_two_mul_finrank_complex,
      TauCeti.finrank_real_eq_two_mul_finrank_complex, hdim]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_real).mp hinj⟩

/-- If an injective `ℝ`-linear map `T : E₁ →ₗ[ℝ] E₂` sends the union of `n` pairwise distinct
complex lines in `E₁` onto the union of `n` pairwise distinct complex lines in `E₂`, then `T`
permutes the two families of complex lines. -/
theorem exists_perm_image_complex_lines_eq {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℂ E₁] [Module ℝ E₁] [IsScalarTower ℝ ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [Module ℝ E₂] [IsScalarTower ℝ ℂ E₂]
    {n : ℕ} {T : E₁ →ₗ[ℝ] E₂} (hT_inj : Function.Injective T)
    {L₁ : Fin n → Submodule ℂ E₁} {L₂ : Fin n → Submodule ℂ E₂}
    (hL₁_dim : ∀ j : Fin n, Module.finrank ℂ (L₁ j) = 1) (hL₁_inj : Function.Injective L₁)
    (hL₂_dim : ∀ j : Fin n, Module.finrank ℂ (L₂ j) = 1)
    (hTL : T '' (⋃ j : Fin n, (L₁ j : Set E₁)) = ⋃ j : Fin n, (L₂ j : Set E₂)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, T '' (L₁ j : Set E₁) = (L₂ (σ j) : Set E₂) := by
  have hsub : ∀ i : Fin n, ∃ j : Fin n,
      ((L₁ i).restrictScalars ℝ).map T ≤ (L₂ j).restrictScalars ℝ := fun i ↦
    exists_le_of_subset_iUnion_submodule_real <|
      calc (((L₁ i).restrictScalars ℝ).map T : Set E₂)
          = T '' (L₁ i : Set E₁) := Submodule.map_coe _ _
        _ ⊆ T '' (⋃ j : Fin n, (L₁ j : Set E₁)) :=
          Set.image_mono (Set.subset_iUnion (fun j ↦ (L₁ j : Set E₁)) i)
        _ = ⋃ j : Fin n, (((L₂ j).restrictScalars ℝ : Submodule ℝ E₂) : Set E₂) := hTL
  choose f hf using hsub
  have heq : ∀ i : Fin n, T '' (L₁ i : Set E₁) = (L₂ (f i) : Set E₂) := fun i ↦ by
    have : FiniteDimensional ℂ (L₁ i) :=
      Module.finite_of_finrank_pos (by rw [hL₁_dim i]; exact zero_lt_one)
    have : FiniteDimensional ℂ (L₂ (f i)) :=
      Module.finite_of_finrank_pos (by rw [hL₂_dim (f i)]; exact zero_lt_one)
    have : FiniteDimensional ℝ ((L₁ i).restrictScalars ℝ) := by
      change FiniteDimensional ℝ (L₁ i); exact Module.Finite.trans ℂ (L₁ i)
    have : FiniteDimensional ℝ ((L₂ (f i)).restrictScalars ℝ) := by
      change FiniteDimensional ℝ (L₂ (f i)); exact Module.Finite.trans ℂ (L₂ (f i))
    let e_map := Submodule.equivMapOfInjective T hT_inj ((L₁ i).restrictScalars ℝ)
    have hrk₁ : Module.finrank ℝ (((L₁ i).restrictScalars ℝ).map T) = 2 := by
      rw [← e_map.finrank_eq]; change Module.finrank ℝ (L₁ i) = 2
      rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, hL₁_dim i]
    have hrk₂ : Module.finrank ℝ ((L₂ (f i)).restrictScalars ℝ) = 2 := by
      change Module.finrank ℝ (L₂ (f i)) = 2
      rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, hL₂_dim (f i)]
    simpa [Submodule.map_coe] using congrArg (fun W : Submodule ℝ E₂ ↦ (W : Set E₂))
      (Submodule.eq_of_le_of_finrank_eq (hf i) (hrk₁.trans hrk₂.symm))
  have hfinj : Function.Injective f := fun i₁ i₂ hfi ↦
    hL₁_inj <| SetLike.coe_injective <| hT_inj.image_injective <| by rw [heq i₁, hfi, ← heq i₂]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), heq⟩

/-- Two distinct complex lines (`finrank ℂ = 1`) intersect trivially. -/
theorem inf_eq_bot_of_finrank_one_of_ne {E : Type*} [AddCommGroup E] [Module ℂ E]
    {U W : Submodule ℂ E} (hU : Module.finrank ℂ U = 1) (hW : Module.finrank ℂ W = 1)
    (hne : U ≠ W) : U ⊓ W = ⊥ := by
  have : FiniteDimensional ℂ U := Module.finite_of_finrank_pos (by rw [hU]; exact zero_lt_one)
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (by rw [hW]; exact zero_lt_one)
  have hle : Module.finrank ℂ ↥(U ⊓ W) ≤ 1 :=
    hU ▸ LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective inf_le_left)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · exact Submodule.finrank_eq_zero.mp h0
  · exact False.elim <| hne <|
      (Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hU.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hW.symm))

/-- Every complex line (`finrank ℂ L = 1`) is spanned by a nonzero vector. -/
theorem exists_ne_zero_span_eq_of_finrank_one {E : Type*} [AddCommGroup E] [Module ℂ E]
    {L : Submodule ℂ E} (hL : Module.finrank ℂ L = 1) :
    ∃ v : E, v ≠ 0 ∧ Submodule.span ℂ {v} = L := by
  obtain ⟨⟨v, hvL⟩, hv0, hvspan⟩ := finrank_eq_one_iff'.mp hL
  refine ⟨v, fun h ↦ hv0 (Subtype.ext h), le_antisymm ?_ fun x hx ↦ ?_⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hvL
  · obtain ⟨c, hc⟩ := hvspan ⟨x, hx⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

private lemma basis_of_two_distinct_lines {E : Type*} [AddCommGroup E] [Module ℂ E]
    (hdim : Module.finrank ℂ E = 2) {U W : Submodule ℂ E}
    (hU : Module.finrank ℂ U = 1) (hW : Module.finrank ℂ W = 1) (hne : U ≠ W) :
    ∃ B : Module.Basis (Fin 2) ℂ E,
      Submodule.span ℂ {B 0} = U ∧ Submodule.span ℂ {B 1} = W := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e₁, he₁, hspan₁⟩ := exists_ne_zero_span_eq_of_finrank_one hU
  obtain ⟨e₂, he₂, hspan₂⟩ := exists_ne_zero_span_eq_of_finrank_one hW
  have hinf : U ⊓ W = ⊥ := inf_eq_bot_of_finrank_one_of_ne hU hW hne
  have hlin : LinearIndependent ℂ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hmem : g 0 • e₁ ∈ U ⊓ W :=
      ⟨hspan₁ ▸ Submodule.smul_mem _ (g 0) (Submodule.mem_span_singleton_self e₁), by
        have heq : g 0 • e₁ = -(g 1) • e₂ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hg
        rw [heq, ← hspan₂]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₂)⟩
    rw [hinf, Submodule.mem_bot] at hmem
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hmem).resolve_right he₁
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hg; exact (smul_eq_zero.mp hg).resolve_right he₂
    intro i; fin_cases i <;> assumption
  let B := basisOfLinearIndependentOfCardEqFinrank hlin (by simp [hdim])
  exact ⟨B, by simpa [B] using hspan₁, by simpa [B] using hspan₂⟩

section ThreeLineRigidity

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

private lemma axis_scalar_form_of_gauge_eq {D₁ : Set E₁} {D₂ : Set E₂}
    (hD₁_open : IsOpen D₁) (hD₁_ne : D₁.Nonempty)
    (hD₁_bdd : Bornology.IsBounded D₁) (hD₁_bal : Balanced ℂ D₁)
    (hD₂_open : IsOpen D₂) (hD₂_ne : D₂.Nonempty)
    (hD₂_bdd : Bornology.IsBounded D₂) (hD₂_bal : Balanced ℂ D₂)
    {T : E₁ →ₗ[ℝ] E₂} (hμ : ∀ X : E₁, gauge D₁ X = gauge D₂ (T X))
    (B₂ : Module.Basis (Fin 2) ℂ E₂) (idx : Fin 2)
    {e : E₁} (he : e ≠ 0) {L₁ : Submodule ℂ E₁} {L₂ : Submodule ℂ E₂}
    (hspan₁ : Submodule.span ℂ {e} = L₁) (hspan₂ : Submodule.span ℂ {B₂ idx} = L₂)
    (himg : T '' (L₁ : Set E₁) = (L₂ : Set E₂)) :
    ∃ c : ℂ, c ≠ 0 ∧
      ((∀ z : ℂ, T (z • e) = (c * z) • B₂ idx) ∨
        (∀ z : ℂ, T (z • e) = (c * starRingEnd ℂ z) • B₂ idx)) := by
  let A : ℂ →ₗ[ℝ] ℂ :=
    ((B₂.coord idx).restrictScalars ℝ) ∘ₗ T ∘ₗ
      ((LinearMap.toSpanSingleton ℂ E₁ e).restrictScalars ℝ)
  have hTe : ∀ z : ℂ, T (z • e) = (A z) • B₂ idx := fun z ↦ by
    have hTz : T (z • e) ∈ L₂ := by
      rw [← SetLike.mem_coe, ← himg]
      exact Set.mem_image_of_mem T (hspan₁ ▸ Submodule.mem_span_singleton.mpr ⟨z, rfl⟩)
    obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp (hspan₂ ▸ hTz)
    have hAz : A z = w := by simp [A, ← hw]
    rw [hAz, hw]
  have hge : 0 < gauge D₁ e := (gauge_nonneg _).lt_of_ne'
    (mt (gauge_eq_zero_iff_of_balanced hD₁_open hD₁_ne hD₁_bdd hD₁_bal _).mp he)
  have hgf : 0 < gauge D₂ (B₂ idx) := (gauge_nonneg _).lt_of_ne'
    (mt (gauge_eq_zero_iff_of_balanced hD₂_open hD₂_ne hD₂_bdd hD₂_bal _).mp (B₂.ne_zero idx))
  have hmaps : Set.MapsTo A (Metric.sphere (0 : ℂ) (gauge D₁ e)⁻¹)
      (Metric.sphere (0 : ℂ) (gauge D₂ (B₂ idx))⁻¹) := fun z hz ↦ by
    simp only [Metric.mem_sphere, dist_zero_right] at hz ⊢
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← gauge_smul hD₂_bal, ← hTe z, ← hμ, gauge_smul hD₁_bal, hz, inv_mul_cancel₀ hge.ne']
  obtain ⟨ω, hω, hform⟩ :=
    apply_eq_mul_or_conj_of_mapsTo_sphere (inv_pos.mpr hge) (inv_pos.mpr hgf) hmaps
  refine ⟨(((gauge D₂ (B₂ idx))⁻¹ : ℝ) / ((gauge D₁ e)⁻¹ : ℝ) : ℂ) * ω,
    mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hgf.ne'))
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero hge.ne')))
      (norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)), ?_⟩
  rcases hform with hlin | hanti
  · exact Or.inl fun z ↦ by rw [hTe z, hlin z]
  · exact Or.inr fun z ↦ by rw [hTe z, hanti z]

/-- Coordinate-free complex-linearity or conjugate-linearity rigidity: if `D₁ ⊆ E₁` and
`D₂ ⊆ E₂` are open, nonempty, bounded, `ℂ`-balanced domains in `2`-dimensional complex normed
spaces, and `T : E₁ →ₗ[ℝ] E₂` preserves their Minkowski functionals
(`gauge D₁ X = gauge D₂ (T X)`) and maps the union of three distinct complex lines in `E₁` onto
the union of three distinct complex lines in `E₂`, then `T` is `ℂ`-linear or conjugate-linear. -/
theorem map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq
    (hdim₁ : Module.finrank ℂ E₁ = 2) (hdim₂ : Module.finrank ℂ E₂ = 2)
    {D₁ : Set E₁} {D₂ : Set E₂}
    (hD₁_open : IsOpen D₁) (hD₁_ne : D₁.Nonempty)
    (hD₁_bdd : Bornology.IsBounded D₁) (hD₁_bal : Balanced ℂ D₁)
    (hD₂_open : IsOpen D₂) (hD₂_ne : D₂.Nonempty)
    (hD₂_bdd : Bornology.IsBounded D₂) (hD₂_bal : Balanced ℂ D₂)
    {T : E₁ →ₗ[ℝ] E₂} (hμ : ∀ X : E₁, gauge D₁ X = gauge D₂ (T X))
    {L₁ : Fin 3 → Submodule ℂ E₁} {L₂ : Fin 3 → Submodule ℂ E₂}
    (hL₁_dim : ∀ j : Fin 3, Module.finrank ℂ (L₁ j) = 1) (hL₁_inj : Function.Injective L₁)
    (hL₂_dim : ∀ j : Fin 3, Module.finrank ℂ (L₂ j) = 1) (hL₂_inj : Function.Injective L₂)
    (hTL : T '' (⋃ j : Fin 3, (L₁ j : Set E₁)) = ⋃ j : Fin 3, (L₂ j : Set E₂)) :
    (∀ (c : ℂ) (X : E₁), T (c • X) = c • T X) ∨
      (∀ (c : ℂ) (X : E₁), T (c • X) = starRingEnd ℂ c • T X) := by
  have : FiniteDimensional ℂ E₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ E₂ := Module.finite_of_finrank_pos (by omega)
  have hT_bij := bijective_of_gauge_eq (hdim₁.trans hdim₂.symm)
    hD₁_open hD₁_ne hD₁_bdd hD₁_bal hμ
  obtain ⟨σ, hσ⟩ := exists_perm_image_complex_lines_eq hT_bij.injective
    hL₁_dim hL₁_inj hL₂_dim hTL
  let L₂' : Fin 3 → Submodule ℂ E₂ := fun j ↦ L₂ (σ j)
  have hL₂'_dim : ∀ j : Fin 3, Module.finrank ℂ (L₂' j) = 1 := fun j ↦ hL₂_dim (σ j)
  have hL₂'_inj : Function.Injective L₂' := hL₂_inj.comp σ.injective
  obtain ⟨B₁, hB₁0, hB₁1⟩ := basis_of_two_distinct_lines hdim₁
    (hL₁_dim 0) (hL₁_dim 1) (hL₁_inj.ne (by decide))
  obtain ⟨B₂, hB₂0, hB₂1⟩ := basis_of_two_distinct_lines hdim₂
    (hL₂'_dim 0) (hL₂'_dim 1) (hL₂'_inj.ne (by decide))
  obtain ⟨c₁, hc₁_ne, hA₁_form⟩ := axis_scalar_form_of_gauge_eq
    hD₁_open hD₁_ne hD₁_bdd hD₁_bal hD₂_open hD₂_ne hD₂_bdd hD₂_bal
    hμ B₂ 0 (B₁.ne_zero 0) hB₁0 hB₂0 (hσ 0)
  obtain ⟨c₂, hc₂_ne, hA₂_form⟩ := axis_scalar_form_of_gauge_eq
    hD₁_open hD₁_ne hD₁_bdd hD₁_bal hD₂_open hD₂_ne hD₂_bdd hD₂_bal
    hμ B₂ 1 (B₁.ne_zero 1) hB₁1 hB₂1 (hσ 1)
  have hX_decomp : ∀ X : E₁, X = (B₁.repr X 0) • B₁ 0 + (B₁.repr X 1) • B₁ 1 := fun X ↦ by
    conv_lhs => rw [← B₁.sum_repr X, Fin.sum_univ_two]
  obtain ⟨v, hv0, hv_span⟩ := exists_ne_zero_span_eq_of_finrank_one (hL₁_dim 2)
  have hv₁_ne : B₁.repr v 0 ≠ 0 := fun h0 ↦ by
    have hv_in : v ∈ L₁ 1 := by
      rw [hX_decomp v, h0, zero_smul, zero_add, ← hB₁1]
      exact Submodule.mem_span_singleton.mpr ⟨B₁.repr v 1, rfl⟩
    have hle : L₁ 2 ≤ L₁ 1 := by
      rw [← hv_span, Submodule.span_le, Set.singleton_subset_iff]; exact hv_in
    have hinf := inf_eq_bot_of_finrank_one_of_ne (hL₁_dim 2) (hL₁_dim 1) (hL₁_inj.ne (by decide))
    rw [inf_of_le_left hle, Submodule.eq_bot_iff] at hinf
    exact hv0 (hinf v (hv_span ▸ Submodule.mem_span_singleton_self v))
  have hv₂_ne : B₁.repr v 1 ≠ 0 := fun h0 ↦ by
    have hv_in : v ∈ L₁ 0 := by
      rw [hX_decomp v, h0, zero_smul, add_zero, ← hB₁0]
      exact Submodule.mem_span_singleton.mpr ⟨B₁.repr v 0, rfl⟩
    have hle : L₁ 2 ≤ L₁ 0 := by
      rw [← hv_span, Submodule.span_le, Set.singleton_subset_iff]; exact hv_in
    have hinf := inf_eq_bot_of_finrank_one_of_ne (hL₁_dim 2) (hL₁_dim 0) (hL₁_inj.ne (by decide))
    rw [inf_of_le_left hle, Submodule.eq_bot_iff] at hinf
    exact hv0 (hinf v (hv_span ▸ Submodule.mem_span_singleton_self v))
  have hv_mem : ∀ z : ℂ, T (z • v) ∈ L₂' 2 := fun z ↦ by
    rw [← SetLike.mem_coe, ← hσ 2]
    exact Set.mem_image_of_mem T (hv_span ▸ Submodule.mem_span_singleton.mpr ⟨z, rfl⟩)
  rcases hA₁_form with hA₁_lin | hA₁_anti <;> rcases hA₂_form with hA₂_lin | hA₂_anti
  · left; intro c X
    rw [hX_decomp X, smul_add, smul_smul, smul_smul, map_add, map_add,
      hA₁_lin, hA₂_lin, hA₁_lin, hA₂_lin, smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  · exfalso
    have hsum_mem : T (I • v) + I • T v ∈ L₂' 2 :=
      (L₂' 2).add_mem (hv_mem I) ((L₂' 2).smul_mem I (by simpa using hv_mem 1))
    have hcalc : T (I • v) + I • T v = (2 * I * c₁ * B₁.repr v 0) • B₂ 0 := by
      conv_lhs => rw [hX_decomp v]
      rw [smul_add, smul_smul, smul_smul, map_add, map_add, hA₁_lin, hA₂_anti, hA₁_lin, hA₂_anti,
        map_mul, conj_I, smul_add, smul_smul, smul_smul]
      rw [show c₁ * (I * B₁.repr v 0) = I * (c₁ * B₁.repr v 0) by ring,
        show c₂ * (-I * starRingEnd ℂ (B₁.repr v 1)) =
          -(I * (c₂ * starRingEnd ℂ (B₁.repr v 1))) by ring,
        neg_smul, add_add_add_comm, neg_add_cancel, add_zero, ← add_smul]
      congr 1; ring
    rw [hcalc] at hsum_mem
    have hinf_mem : (2 * I * c₁ * B₁.repr v 0) • B₂ 0 ∈ L₂' 0 ⊓ L₂' 2 :=
      ⟨hB₂0 ▸ Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, hsum_mem⟩
    rw [inf_eq_bot_of_finrank_one_of_ne (hL₂'_dim 0) (hL₂'_dim 2) (hL₂'_inj.ne (by decide)),
      Submodule.mem_bot] at hinf_mem
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hc₁_ne) hv₁_ne
      ((smul_eq_zero.mp hinf_mem).resolve_right (B₂.ne_zero 0))
  · exfalso
    have hsum_mem : T (I • v) + I • T v ∈ L₂' 2 :=
      (L₂' 2).add_mem (hv_mem I) ((L₂' 2).smul_mem I (by simpa using hv_mem 1))
    have hcalc : T (I • v) + I • T v = (2 * I * c₂ * B₁.repr v 1) • B₂ 1 := by
      conv_lhs => rw [hX_decomp v]
      rw [smul_add, smul_smul, smul_smul, map_add, map_add, hA₁_anti, hA₂_lin, hA₁_anti, hA₂_lin,
        map_mul, conj_I, smul_add, smul_smul, smul_smul]
      rw [show c₁ * (-I * starRingEnd ℂ (B₁.repr v 0)) =
          -(I * (c₁ * starRingEnd ℂ (B₁.repr v 0))) by ring,
        show c₂ * (I * B₁.repr v 1) = I * (c₂ * B₁.repr v 1) by ring,
        neg_smul, add_add_add_comm, neg_add_cancel, zero_add, ← add_smul]
      congr 1; ring
    rw [hcalc] at hsum_mem
    have hinf_mem : (2 * I * c₂ * B₁.repr v 1) • B₂ 1 ∈ L₂' 1 ⊓ L₂' 2 :=
      ⟨hB₂1 ▸ Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, hsum_mem⟩
    rw [inf_eq_bot_of_finrank_one_of_ne (hL₂'_dim 1) (hL₂'_dim 2) (hL₂'_inj.ne (by decide)),
      Submodule.mem_bot] at hinf_mem
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hc₂_ne) hv₂_ne
      ((smul_eq_zero.mp hinf_mem).resolve_right (B₂.ne_zero 1))
  · right; intro c X
    rw [hX_decomp X, smul_add, smul_smul, smul_smul, map_add, map_add,
      hA₁_anti, hA₂_anti, hA₁_anti, hA₂_anti, map_mul, map_mul, smul_add, smul_smul, smul_smul]
    congr 2 <;> ring

/-- Connected-domain form of `map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq`. -/
theorem map_smul_or_conj_of_isConnected_of_gauge_eq_of_image_three_lines_eq
    (hdim₁ : Module.finrank ℂ E₁ = 2) (hdim₂ : Module.finrank ℂ E₂ = 2)
    {D₁ : Set E₁} {D₂ : Set E₂}
    (hD₁_open : IsOpen D₁) (hD₁_conn : IsConnected D₁)
    (hD₁_bdd : Bornology.IsBounded D₁) (hD₁_bal : Balanced ℂ D₁)
    (hD₂_open : IsOpen D₂) (hD₂_conn : IsConnected D₂)
    (hD₂_bdd : Bornology.IsBounded D₂) (hD₂_bal : Balanced ℂ D₂)
    {T : E₁ →ₗ[ℝ] E₂} (hμ : ∀ X : E₁, gauge D₁ X = gauge D₂ (T X))
    {L₁ : Fin 3 → Submodule ℂ E₁} {L₂ : Fin 3 → Submodule ℂ E₂}
    (hL₁_dim : ∀ j : Fin 3, Module.finrank ℂ (L₁ j) = 1) (hL₁_inj : Function.Injective L₁)
    (hL₂_dim : ∀ j : Fin 3, Module.finrank ℂ (L₂ j) = 1) (hL₂_inj : Function.Injective L₂)
    (hTL : T '' (⋃ j : Fin 3, (L₁ j : Set E₁)) = ⋃ j : Fin 3, (L₂ j : Set E₂)) :
    (∀ (c : ℂ) (X : E₁), T (c • X) = c • T X) ∨
      (∀ (c : ℂ) (X : E₁), T (c • X) = starRingEnd ℂ c • T X) :=
  map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq hdim₁ hdim₂
    hD₁_open hD₁_conn.nonempty hD₁_bdd hD₁_bal hD₂_open hD₂_conn.nonempty hD₂_bdd hD₂_bal
    hμ hL₁_dim hL₁_inj hL₂_dim hL₂_inj hTL

end ThreeLineRigidity

/-- Specialization of `map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq` to `ℂ × ℂ`. -/
theorem map_smul_or_conj_prod_of_gauge_eq_of_image_three_lines_eq
    {D₁ D₂ : Set (ℂ × ℂ)}
    (hD₁_open : IsOpen D₁) (hD₁_ne : D₁.Nonempty)
    (hD₁_bdd : Bornology.IsBounded D₁) (hD₁_bal : Balanced ℂ D₁)
    (hD₂_open : IsOpen D₂) (hD₂_ne : D₂.Nonempty)
    (hD₂_bdd : Bornology.IsBounded D₂) (hD₂_bal : Balanced ℂ D₂)
    {T : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)} (hμ : ∀ X : ℂ × ℂ, gauge D₁ X = gauge D₂ (T X))
    {L₁ L₂ : Fin 3 → Submodule ℂ (ℂ × ℂ)}
    (hL₁_dim : ∀ j : Fin 3, Module.finrank ℂ (L₁ j) = 1) (hL₁_inj : Function.Injective L₁)
    (hL₂_dim : ∀ j : Fin 3, Module.finrank ℂ (L₂ j) = 1) (hL₂_inj : Function.Injective L₂)
    (hTL : T '' (⋃ j : Fin 3, (L₁ j : Set (ℂ × ℂ))) = ⋃ j : Fin 3, (L₂ j : Set (ℂ × ℂ))) :
    (∀ (c : ℂ) (X : ℂ × ℂ), T (c • X) = c • T X) ∨
      (∀ (c : ℂ) (X : ℂ × ℂ), T (c • X) = starRingEnd ℂ c • T X) :=
  map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq (by simp) (by simp)
    hD₁_open hD₁_ne hD₁_bdd hD₁_bal hD₂_open hD₂_ne hD₂_bdd hD₂_bal
    hμ hL₁_dim hL₁_inj hL₂_dim hL₂_inj hTL

/-- Specialization of `map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq` to `Fin 2 → ℂ`. -/
theorem map_smul_or_conj_finTwo_of_gauge_eq_of_image_three_lines_eq
    {D₁ D₂ : Set (Fin 2 → ℂ)}
    (hD₁_open : IsOpen D₁) (hD₁_ne : D₁.Nonempty)
    (hD₁_bdd : Bornology.IsBounded D₁) (hD₁_bal : Balanced ℂ D₁)
    (hD₂_open : IsOpen D₂) (hD₂_ne : D₂.Nonempty)
    (hD₂_bdd : Bornology.IsBounded D₂) (hD₂_bal : Balanced ℂ D₂)
    {T : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ)} (hμ : ∀ X : Fin 2 → ℂ, gauge D₁ X = gauge D₂ (T X))
    {L₁ L₂ : Fin 3 → Submodule ℂ (Fin 2 → ℂ)}
    (hL₁_dim : ∀ j : Fin 3, Module.finrank ℂ (L₁ j) = 1) (hL₁_inj : Function.Injective L₁)
    (hL₂_dim : ∀ j : Fin 3, Module.finrank ℂ (L₂ j) = 1) (hL₂_inj : Function.Injective L₂)
    (hTL : T '' (⋃ j : Fin 3, (L₁ j : Set (Fin 2 → ℂ))) =
      ⋃ j : Fin 3, (L₂ j : Set (Fin 2 → ℂ))) :
    (∀ (c : ℂ) (X : Fin 2 → ℂ), T (c • X) = c • T X) ∨
      (∀ (c : ℂ) (X : Fin 2 → ℂ), T (c • X) = starRingEnd ℂ c • T X) :=
  map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq (by simp) (by simp)
    hD₁_open hD₁_ne hD₁_bdd hD₁_bal hD₂_open hD₂_ne hD₂_bdd hD₂_bal
    hμ hL₁_dim hL₁_inj hL₂_dim hL₂_inj hTL

end Papers.arxiv_2509_05480
